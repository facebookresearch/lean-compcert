(*
   Derived from CompCert 3.17 (export/ExportDriver.ml):
   Copyright Institut National de Recherche en Informatique et en Automatique (INRIA)
   and AbsInt Angewandte Informatik GmbH.
   Modifications: Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Driver for csyntax2sexp: preprocess and parse a C file with CompCert's own
   front end, then print the resulting Csyntax program as an s-expression.

   This is CompCert's export/ExportDriver.ml with ExportCsyntax/ExportClight
   replaced by ExportSexp/ExportSexpClight, and -normalize (Clightnorm) left
   out, since clightgen does not run it by default either.  Identifiers
   default to *short*
   (sequential) numbers rather than canonical ones: the Lean side stores them
   in a radix tree and prints them in traces, so small numbers are better, and
   nothing downstream depends on the canonical encoding. *)

open Printf
open Commandline
open Clflags
open CommonOptions
open Driveraux
open Frontend
open Diagnostics

let tool_name = "CompCert Csyntax to s-expression exporter"

(* `-clight`: run the two front-end passes clightgen runs -- SimplExpr then
   SimplLocals, and *not* Clightnorm, which clightgen only runs under
   -normalize -- and print the resulting Clight program.  This is the oracle
   the Lean port's own SimplExpr/SimplLocals are compared against. *)
type export_mode = Mode_Csyntax | Mode_Clight
let option_mode = ref Mode_Csyntax

let export_sexp sourcename csyntax ofile fui =
  let oc = open_out ofile in
  ExportSexp.print_program (Format.formatter_of_out_channel oc) csyntax sourcename fui;
  close_out oc

let export_clight sourcename csyntax ofile fui =
  let loc = file_loc sourcename in
  let clight =
    match SimplExpr.transl_program csyntax with
    | Errors.OK p ->
        begin match SimplLocals.transf_program p with
        | Errors.OK p' -> p'
        | Errors.Error msg -> fatal_error loc "%a" print_error msg
        end
    | Errors.Error msg -> fatal_error loc "%a" print_error msg in
  let oc = open_out ofile in
  ExportSexpClight.print_program (Format.formatter_of_out_channel oc)
                                 clight sourcename fui;
  close_out oc

let compile_c_file sourcename ifile ofile =
  let set_dest dst opt ext =
    dst := if !opt then Some (output_filename sourcename ~suffix:ext) else None in
  set_dest Cprint.destination option_dparse ".parsed.c";
  set_dest PrintCsyntax.destination option_dcmedium ".compcert.c";
  let cs = parse_c_file sourcename ifile in
  (* Right after parsing: exactly where clightgen reads it, and where
     SimplExpr.initial_generator would read it. *)
  let fui = Camlcoq.first_unused_ident () in
  match !option_mode with
  | Mode_Csyntax -> export_sexp sourcename cs ofile fui
  | Mode_Clight ->
      if !ExportSexp.malloc_may_fail then
        fatal_error no_loc "-malloc-may-fail applies to the Csyntax output only";
      export_clight sourcename cs ofile fui

let output_filename sourcename =
  let prefixname = Filename.remove_extension sourcename in
  output_filename_default (prefixname ^ ".sexp")

let process_c_file sourcename =
  ensure_inputfile_exists sourcename;
  let ofile = output_filename sourcename in
  if !option_E then preprocess sourcename "-"
  else begin
    let preproname =
      if !option_dprepro then Driveraux.output_filename sourcename ~suffix:".i"
      else Driveraux.tmp_file ".i" in
    preprocess sourcename preproname;
    compile_c_file sourcename preproname ofile
  end

let process_i_file sourcename =
  ensure_inputfile_exists sourcename;
  compile_c_file sourcename sourcename (output_filename sourcename)

let usage_string =
  version_string tool_name ^
{|Usage: csyntax2sexp [options] <source files>
Recognized source files:
  .c             C source file
  .i or .p       C source file that should not be preprocessed
Processing options:
  -csyntax       Produce the CompCert C (Csyntax) AST  [default]
  -clight        Produce the Clight AST (SimplExpr then SimplLocals)
  -canonical-idents  Use canonical numbers to represent identifiers
  -short-idents  Use small, sequential numbers to represent identifiers  (default)
  -malloc-may-fail  Print the declaration of malloc as the ordinary external
                 function EF_external "malloc" (default: the builtin EF_malloc;
                 Csyntax output only)
  -E             Preprocess only, send result to standard output
  -o <file>      Generate output in <file>  (default: <source>.sexp)
|} ^
prepro_help ^
language_support_help ^
{|Tracing options:
  -dprepro       Save C file after preprocessing in <file>.i
  -dparse        Save C file after parsing and elaboration in <file>.parsed.c
  -dc            Save generated Compcert C in <file>.compcert.c
|} ^
  general_help ^ warning_help

let print_usage_and_exit () = printf "%s" usage_string; exit 0

let actions : ((string -> unit) * string) list ref = ref []
let push_action fn arg = actions := (fn, arg) :: !actions
let perform_actions () = List.iter (fun (fn, arg) -> fn arg) (List.rev !actions)

let num_input_files = ref 0

let cmdline_actions =
  [ Exact "-help", Unit print_usage_and_exit;
    Exact "--help", Unit print_usage_and_exit ]
  @ version_options tool_name
  @ [ Exact "-E", Set option_E;
      Exact "-csyntax", Unit (fun () -> option_mode := Mode_Csyntax);
      Exact "-clight", Unit (fun () -> option_mode := Mode_Clight);
      Exact "-canonical-idents", Set Camlcoq.use_canonical_atoms;
      Exact "-short-idents", Unset Camlcoq.use_canonical_atoms;
      Exact "-malloc-may-fail", Set ExportSexp.malloc_may_fail;
      Exact "-o", String (fun s -> option_o := Some s);
      Prefix "-o", Self (fun s -> option_o := Some (String.sub s 2 (String.length s - 2))) ]
  @ prepro_actions
  @ [ (* `-native-calls`: compile `printf` as an ordinary call and pass
         structs as `ccomp -S` does (no `option_interp`).  Used by the e2e
         assembly comparison (tools/e2e.sh, E2E_MODE=native); a plain call to
         a variadic function is stuck in CompCert C's semantics, so the
         end-to-end theorem says nothing about such calls. *)
      Exact "-native-calls", Unit (fun () -> Clflags.option_interp := false);
      Exact "-dprepro", Set option_dprepro;
      Exact "-dparse", Set option_dparse;
      Exact "-dc", Set option_dcmedium ]
  @ general_options
  @ warning_options
  @ language_support_options
  @ [ Prefix "-", Self (fun s -> fatal_error no_loc "Unknown option `%s'" s);
      Suffix ".c", Self (fun s -> incr num_input_files; push_action process_c_file s);
      Suffix ".i", Self (fun s -> incr num_input_files; push_action process_i_file s);
      Suffix ".p", Self (fun s -> incr num_input_files; push_action process_i_file s) ]

let _ =
  try
    Gc.set { (Gc.get ()) with Gc.minor_heap_size = 524288;
                              Gc.major_heap_increment = 4194304 };
    Printexc.record_backtrace true;
    Camlcoq.use_canonical_atoms := false;
    (* `printf` must become an Ebuiltin with the types of the actual arguments,
       exactly as in `ccomp -interp`: a plain Ecall to a variadic function is
       stuck in CompCert C's semantics. *)
    Clflags.option_interp := true;
    (* Structs and unions passed by value are on by default (`-fno-struct-passing`
       turns them off).  CompCert leaves this off only because its calling
       convention for them is not gcc's; the program is proved here, not linked
       with gcc-compiled code.  Struct results become a `_res` pointer before
       Csyntax; struct parameters stay by copy (Csem's own semantics). *)
    Clflags.option_fstruct_passing := true;
    Frontend.init ();
    parse_cmdline cmdline_actions;
    if !option_o <> None && !num_input_files >= 2 then
      fatal_error no_loc "Ambiguous '-o' option (multiple source files)";
    if !num_input_files = 0 then fatal_error no_loc "no input file";
    perform_actions ()
  with
  | Sys_error msg | CmdError msg -> error no_loc "%s" msg; exit 2
  | Abort -> exit 2
  | e -> crash e

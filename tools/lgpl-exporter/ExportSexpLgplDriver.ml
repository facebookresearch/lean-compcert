(* Driver of csyntax2sexp-lgpl: C file -> CompCert C (Csyntax) program -> s-expression.

   Part of the licence-clean exporter.

   Licence and origin.  The command-line part of this file (the `actions` /
   `push_action` / `num_input_files` machinery, the .c/.i/.p suffix actions and
   the `Unknown option` catch-all, the main function with its `Gc.set`
   settings, `Printexc.record_backtrace`, the "Ambiguous '-o' option" and "no
   input file" checks and the exception handler, and `process_c_file` /
   `process_i_file`) is adapted from CompCert 3.17's export/ExportDriver.ml,
   Copyright INRIA, distributed under the GNU Lesser General Public License
   version 2.1 or later (and the INRIA Non-Commercial License Agreement),
   through compcertlean's tools/ExportSexpDriver.ml.  This file, modified
   by compcertlean on 2026-11-04, is therefore distributed under the GNU LGPL
   version 2.1 or later.  The rest is compcertlean's own: the options and
   preprocessor command (calibrated on the behaviour of csyntax2sexp-x86,
   which runs CompCert's driver/ modules: INRIA non-commercial licence only,
   not used here), and `init` / `parse_c_file` (their provenance is recorded
   in the journal, "Provenance of the driver sequence").

   What it does: preprocess with the system C preprocessor, parse and
   elaborate (cparser/Parse, LGPL), convert to Csyntax (C2C, LGPL, patched
   copy), print (tools/ExportSexp.ml).  The -clight mode of csyntax2sexp-x86
   is not provided.  Command-line parsing is lib/Commandline.ml (LGPL), the
   warning options are cparser/Diagnostics.ml's (LGPL). *)

open Printf
open Commandline
open Diagnostics

let tool_name = "csyntax2sexp-lgpl (CompCert 3.17 front end, LGPL subset)"

(* ---------------------------------------------------------------------- *)
(* Options                                                                 *)

let option_o : string option ref = ref None
let option_E = ref false
let option_v = ref false
let option_dprepro = ref false
let option_std = ref "c99"

(* User preprocessor options, in command-line order (kept reversed). *)
let prepro_user : string list ref = ref []
let prepro_add l = prepro_user := List.rev_append l !prepro_user

(* The language support options and their -fall / -fnone group. *)
(* (in the order of `csyntax2sexp-x86 -help`) *)
let language_flags = [
  "longdouble", Clflags.option_flongdouble;
  "struct-passing", Clflags.option_fstruct_passing;
  "vararg-calls", Clflags.option_fvararg_calls;
  "unprototyped", Clflags.option_funprototyped;
  "unstructured-switch", Clflags.option_funstructured_switch;
  "packed-structs", Clflags.option_fpacked_structs;
  "inline-asm", Clflags.option_finline_asm;
]

let language_actions =
  List.concat_map
    (fun (name, r) ->
      [ Exact ("-f" ^ name), Set r; Exact ("-fno-" ^ name), Unset r ])
    language_flags
  @ [ Exact "-fall", Unit (fun () -> List.iter (fun (_, r) -> r := true) language_flags);
      Exact "-fnone", Unit (fun () -> List.iter (fun (_, r) -> r := false) language_flags);
      (* bit-fields are always supported (CompCert >= 3.10); kept as a no-op *)
      Exact "-fbitfields", Unit (fun () -> ()) ]

(* (in the order of `csyntax2sexp-x86 -help`) *)
let prepro_actions = [
  Exact "-I", String (fun s -> prepro_add ["-I"; s]);
  Prefix "-I", Self (fun s -> prepro_add [s]);
  Exact "-include", String (fun s -> prepro_add ["-include"; s]);
  Exact "-D", String (fun s -> prepro_add ["-D"; s]);
  Prefix "-D", Self (fun s -> prepro_add [s]);
  Exact "-U", String (fun s -> prepro_add ["-U"; s]);
  Prefix "-U", Self (fun s -> prepro_add [s]);
  Prefix "-Wp,", Self (fun s ->
    prepro_add (List.tl (String.split_on_char ',' s)));
  Exact "-imacros", String (fun s -> prepro_add ["-imacros"; s]);
  Exact "-idirafter", String (fun s -> prepro_add ["-idirafter"; s]);
  Exact "-isystem", String (fun s -> prepro_add ["-isystem"; s]);
  Exact "-iquote", String (fun s -> prepro_add ["-iquote"; s]);
]

(* ---------------------------------------------------------------------- *)
(* Preprocessing                                                           *)

(* The options CompCert's driver adds for its x86_64-linux configuration
   (observed with `csyntax2sexp-x86 -v`).  Its `-I<stdlib>/include` is left
   out: with compcert-port/.lake/compcert-x86/compcert.ini it names
   compcert-port/.lake/lib/compcert/include, which does not exist (the C
   preprocessor ignores it). *)
let compcert_prepro_options () =
  [ "-std=" ^ !option_std;
    "-D__COMPCERT__";
    "-D__COMPCERT_MAJOR__=3";
    "-D__COMPCERT_MINOR__=17";
    "-D__COMPCERT_VERSION__=317";
    "-U__STDC_IEC_559_COMPLEX__";
    "-D__STDC_NO_ATOMICS__";
    "-D__STDC_NO_COMPLEX__";
    "-D__STDC_NO_THREADS__";
    "-D__STDC_NO_VLA__";
    "-D__COMPCERT_WCHAR_TYPE__=int" ]

let prepro_command sourcename =
  Configuration.prepro @ Configuration.prepro_options
  @ compcert_prepro_options () @ List.rev !prepro_user @ [sourcename]

(* Run the preprocessor on [sourcename], its output to [dest] ("-": stdout). *)
let preprocess sourcename dest =
  let cmd = prepro_command sourcename in
  if !option_v then
    eprintf "+ %s%s\n%!" (String.concat " " (List.map Filename.quote cmd))
      (if dest = "-" then "" else " > " ^ Filename.quote dest);
  let out =
    if dest = "-" then Unix.stdout
    else Unix.openfile dest [Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC] 0o644 in
  let pid =
    try Unix.create_process (List.hd cmd) (Array.of_list cmd) Unix.stdin out Unix.stderr
    with Unix.Unix_error (e, _, _) ->
      fatal_error no_loc "cannot run the preprocessor %s: %s" (List.hd cmd) (Unix.error_message e) in
  if dest <> "-" then Unix.close out;
  match snd (Unix.waitpid [] pid) with
  | Unix.WEXITED 0 -> ()
  | Unix.WEXITED n -> fatal_error no_loc "preprocessor command failed with exit code %d (use -v to see invocation)" n
  | _ -> fatal_error no_loc "preprocessor command interrupted"

(* ---------------------------------------------------------------------- *)
(* Front end and output                                                    *)

let init () =
  Machine.config := Machine.x86_64;
  Env.set_builtins C2C.builtins;
  Cutil.declare_attributes C2C.attributes;
  CPragmas.initialize ()

(* Parse, elaborate and convert the preprocessed file [ifile]. *)
let parse_c_file sourcename ifile =
  Sections.initialize ();
  CPragmas.reset ();
  let switch_norm = if !Clflags.option_funstructured_switch then `Full else `Partial in
  let ast =
    Parse.preprocessed_file ~unblock:true ~switch_norm
      ~struct_passing:!Clflags.option_fstruct_passing
      ~packed_structs:!Clflags.option_fpacked_structs
      sourcename ifile in
  C2C.convertProgram ast

let output_file sourcename =
  match !option_o with
  | Some f -> f
  | None -> Filename.remove_extension sourcename ^ ".sexp"

let export sourcename ifile =
  let cs = parse_c_file sourcename ifile in
  (* right after the conversion, as csyntax2sexp-x86 *)
  let fui = Camlcoq.first_unused_ident () in
  let oc = open_out (output_file sourcename) in
  ExportSexp.print_program (Format.formatter_of_out_channel oc) cs sourcename fui;
  close_out oc

let check_input sourcename =
  if not (Sys.file_exists sourcename) then
    fatal_error no_loc "no input file %s" sourcename

let process_c_file sourcename =
  check_input sourcename;
  if !option_E then preprocess sourcename "-"
  else begin
    let ifile =
      if !option_dprepro then Filename.remove_extension sourcename ^ ".i"
      else Filename.temp_file "csyntax2sexp" ".i" in
    Fun.protect
      ~finally:(fun () -> if not !option_dprepro then (try Sys.remove ifile with Sys_error _ -> ()))
      (fun () -> preprocess sourcename ifile; export sourcename ifile)
  end

let process_i_file sourcename =
  check_input sourcename;
  export sourcename sourcename

(* ---------------------------------------------------------------------- *)
(* Command line                                                            *)

let usage_string =
  tool_name ^ "\n" ^
{|Usage: csyntax2sexp-lgpl [options] <source files>
Recognized source files:
  .c             C source file
  .i or .p       C source file that should not be preprocessed
Processing options:
  -csyntax       Produce the CompCert C (Csyntax) AST  [default, the only mode]
  -canonical-idents  Use canonical numbers to represent identifiers
  -short-idents  Use small, sequential numbers to represent identifiers  (default)
  -malloc-may-fail  Print the declaration of malloc as the ordinary external
                 function EF_external "malloc" (default: the builtin EF_malloc)
  -native-calls  Compile printf as an ordinary call, pass structs as ccomp -S
  -E             Preprocess only, send result to standard output
  -o <file>      Generate output in <file>  (default: <source>.sexp)
  -std=<c99|c11|c18>  Language standard passed to the preprocessor (default c99)
  -v             Print the preprocessor command
  -dprepro       Save C file after preprocessing in <source>.i
Preprocessing options (passed to the preprocessor, in order):
  -I<dir> -include <file> -D<symb>[=<val>] -U<symb> -Wp,<opt>[,<opt>...]
  -imacros <file> -idirafter <dir> -isystem <dir> -iquote <dir>
Language support options (-f<name> / -fno-<name>):
  longdouble struct-passing vararg-calls unprototyped unstructured-switch
  packed-structs inline-asm; -fall: all of them; -fnone: none of them
  (defaults: struct-passing, vararg-calls, unprototyped).  Inline assembly
  is rejected by this exporter even under -finline-asm.
|} ^ warning_help

let print_usage_and_exit () = printf "%s" usage_string; exit 0

let actions : ((string -> unit) * string) list ref = ref []
let push_action fn arg = actions := (fn, arg) :: !actions
let num_input_files = ref 0

let cmdline_actions =
  [ Exact "-help", Unit print_usage_and_exit;
    Exact "--help", Unit print_usage_and_exit;
    Exact "-version", Unit (fun () -> printf "%s\n" tool_name; exit 0);
    Exact "--version", Unit (fun () -> printf "%s\n" tool_name; exit 0);
    Exact "-E", Set option_E;
    Exact "-v", Set option_v;
    Exact "-dprepro", Set option_dprepro;
    Exact "-csyntax", Unit (fun () -> ());
    Exact "-canonical-idents", Set Camlcoq.use_canonical_atoms;
    Exact "-short-idents", Unset Camlcoq.use_canonical_atoms;
    Exact "-malloc-may-fail", Set ExportSexp.malloc_may_fail;
    Exact "-native-calls", Unit (fun () -> Clflags.option_interp := false);
    Exact "-o", String (fun s -> option_o := Some s);
    Prefix "-o", Self (fun s -> option_o := Some (String.sub s 2 (String.length s - 2)));
    Exact "-std=c99", Unit (fun () -> option_std := "c99");
    Exact "-std=c11", Unit (fun () -> option_std := "c11");
    Exact "-std=c18", Unit (fun () -> option_std := "c18");
    Prefix "-std=", Self (fun s -> fatal_error no_loc "-std=%s: not a supported C standard (c99, c11 or c18)"
                                     (String.sub s 5 (String.length s - 5))) ]
  @ prepro_actions
  @ language_actions
  @ warning_options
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
    init ();
    parse_cmdline cmdline_actions;
    if !option_o <> None && !num_input_files >= 2 then
      fatal_error no_loc "Ambiguous '-o' option (multiple source files)";
    if !num_input_files = 0 then fatal_error no_loc "no input file";
    List.iter (fun (fn, arg) -> fn arg) (List.rev !actions)
  with
  | Sys_error msg | CmdError msg -> error no_loc "%s" msg; exit 2
  | Abort -> exit 2
  | e -> crash e

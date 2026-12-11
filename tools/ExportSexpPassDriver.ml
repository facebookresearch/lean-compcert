(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Reference C front end plus lower-level compiler-pass AST exporter. *)
open Printf
open Commandline
open Clflags
open CommonOptions
open Driveraux
open Frontend
open Diagnostics

type mode =
  | Csharpminor
  | Cminor
  | CminorSel
  | RTL
  | RTLTailcall
  | InlineCandidates
  | RTLInlining
  | RTLRenumber
  | RTLConstprop
  | RTLConstpropRenumber
  | RTLCSE
  | RTLDeadcode
  | RTLUnusedglob
  | LTL
  | LTLTunneling
  | LinearizeDirect
  | Linear
  | LinearCleanup
  | LinearDebug
  | Mach
  | Asm
  | Atoms
let mode = ref Csharpminor
let tool_name = "CompCert low-level s-expression oracle"

(* `-atoms`: the part of C2C's atom table that CompCert's assembly printer
   (PrintAsm, TargetPrinter) consults and that the Csyntax AST does not carry:
   static or not, ISO C99 inline definition, alignment, sections.  Read by
   the port's untrusted printer (lean/exec/X86AsmPrintELF.lean, x86c's optional
   fifth argument); never by the verified pipeline. *)
let print_initialized fmt = function
  | Sections.Uninit -> Format.pp_print_string fmt "uninit"
  | Sections.Init -> Format.pp_print_string fmt "init"
  | Sections.Init_reloc -> Format.pp_print_string fmt "reloc"

let print_section fmt sec =
  let open ExportSexp in
  match sec with
  | Sections.Section_text -> Format.pp_print_string fmt "text"
  | Sections.Section_data i -> node fmt "data" (fun () -> sp fmt; print_initialized fmt i)
  | Sections.Section_small_data i -> node fmt "small-data" (fun () -> sp fmt; print_initialized fmt i)
  | Sections.Section_const i -> node fmt "const" (fun () -> sp fmt; print_initialized fmt i)
  | Sections.Section_small_const i -> node fmt "small-const" (fun () -> sp fmt; print_initialized fmt i)
  | Sections.Section_string n -> node fmt "string" (fun () -> sp fmt; Format.pp_print_int fmt n)
  | Sections.Section_literal n -> node fmt "literal" (fun () -> sp fmt; Format.pp_print_int fmt n)
  | Sections.Section_jumptable -> Format.pp_print_string fmt "jumptable"
  | Sections.Section_user (name, w, x) ->
      node fmt "user" (fun () -> sp fmt; str fmt name; sp fmt; bool fmt w; sp fmt; bool fmt x)
  | _ -> Format.pp_print_string fmt "other"

let print_atoms fmt (cs : Csyntax.program) =
  let open ExportSexp in
  let atom fmt (id, _) =
    node fmt "" (fun () ->
      pos fmt id; sp fmt; str fmt (Camlcoq.extern_atom id); sp fmt;
      bool fmt (C2C.atom_is_static id); sp fmt;
      bool fmt (C2C.atom_is_iso_inline_definition id); sp fmt;
      (match C2C.atom_alignof id with
       | Some a -> Format.pp_print_int fmt a
       | None -> Format.pp_print_string fmt "none"); sp fmt;
      list fmt print_section (C2C.atom_sections id)) in
  node fmt "atoms" (fun () -> sp fmt; list fmt atom cs.Ctypes.prog_defs);
  Format.fprintf fmt "@."

let bind loc = function Errors.OK x -> x | Errors.Error msg -> fatal_error loc "%a" print_error msg

let compile sourcename ifile ofile =
  let cs = parse_c_file sourcename ifile in
  let loc = file_loc sourcename in
  if !mode = Atoms then begin
    let oc = open_out ofile in
    print_atoms (Format.formatter_of_out_channel oc) cs;
    close_out oc
  end else
  let cl = bind loc (SimplExpr.transl_program cs) in
  let cl = bind loc (SimplLocals.transf_program cl) in
  let cshm = bind loc (Cshmgen.transl_program cl) in
  let cminor () = bind loc (Cminorgen.transl_program cshm) in
  let cminorsel () = bind loc (Selection.sel_program (cminor ())) in
  (* Compiler.transf_rtl_program snapshots.  All stages still inhabit the
     same RTL.program AST, so they deliberately share ExportSexpRTL.  Laziness
     prevents a later partial pass from rejecting a request for an earlier
     snapshot. *)
  let rtl = lazy (bind loc (RTLgen.transl_program (cminorsel ()))) in
  let rtl_tailcall = lazy (
    let p = Lazy.force rtl in
    if Compopts.optim_tailcalls () then Tailcall.transf_program p else p) in
  let rtl_inlining = lazy (
    bind loc (Inlining.transf_program (Lazy.force rtl_tailcall))) in
  let inline_candidates = lazy (
    let fenv = Inlining.funenv_program (Lazy.force rtl_tailcall) in
    List.map fst (Maps.PTree.elements fenv)) in
  let rtl_renumber = lazy (Renumber.transf_program (Lazy.force rtl_inlining)) in
  let rtl_constprop = lazy (
    let p = Lazy.force rtl_renumber in
    if Compopts.optim_constprop () then Constprop.transf_program p else p) in
  let rtl_constprop_renumber = lazy (
    let p = Lazy.force rtl_constprop in
    if Compopts.optim_constprop () then Renumber.transf_program p else p) in
  let rtl_cse = lazy (
    let p = Lazy.force rtl_constprop_renumber in
    if Compopts.optim_CSE () then bind loc (CSE.transf_program p) else p) in
  let rtl_deadcode = lazy (
    let p = Lazy.force rtl_cse in
    if Compopts.optim_redundancy () then bind loc (Deadcode.transf_program p) else p) in
  let rtl_unusedglob = lazy (bind loc (Unusedglob.transform_program (Lazy.force rtl_deadcode))) in
  let ltl = lazy (bind loc (Allocation.transf_program (Lazy.force rtl_unusedglob))) in
  let linearize_direct = lazy (bind loc (Linearize.transf_program (Lazy.force ltl))) in
  let tunneled = lazy (Tunneling.tunnel_program (Lazy.force ltl)) in
  let linear = lazy (bind loc (Linearize.transf_program (Lazy.force tunneled))) in
  let linear_cleanup = lazy (CleanupLabels.transf_program (Lazy.force linear)) in
  let linear_debug = lazy (bind loc (Debugvar.transf_program (Lazy.force linear_cleanup))) in
  let mach = lazy (bind loc (Stacking.transf_program (Lazy.force linear_debug))) in
  let asm = lazy (bind loc (Asmgen.transf_program (Lazy.force mach))) in
  let oc = open_out ofile in
  let fmt = Format.formatter_of_out_channel oc in
  (match !mode with
   | Csharpminor -> ExportSexpCsharpminor.print_program fmt cshm
   | Cminor -> ExportSexpCminor.print_program fmt (cminor ())
   | CminorSel -> ExportSexpCminorSel.print_program fmt (cminorsel ())
   | RTL -> ExportSexpRTL.print_program fmt (Lazy.force rtl)
   | RTLTailcall -> ExportSexpRTL.print_program fmt (Lazy.force rtl_tailcall)
   | InlineCandidates ->
       ExportSexp.node fmt "inline-candidates" (fun () ->
         ExportSexp.sp fmt;
         ExportSexp.list fmt ExportSexp.pos (Lazy.force inline_candidates));
       Format.fprintf fmt "@."
   | RTLInlining -> ExportSexpRTL.print_program fmt (Lazy.force rtl_inlining)
   | RTLRenumber -> ExportSexpRTL.print_program fmt (Lazy.force rtl_renumber)
   | RTLConstprop -> ExportSexpRTL.print_program fmt (Lazy.force rtl_constprop)
   | RTLConstpropRenumber ->
       ExportSexpRTL.print_program fmt (Lazy.force rtl_constprop_renumber)
   | RTLCSE -> ExportSexpRTL.print_program fmt (Lazy.force rtl_cse)
   | RTLDeadcode -> ExportSexpRTL.print_program fmt (Lazy.force rtl_deadcode)
   | RTLUnusedglob -> ExportSexpRTL.print_program fmt (Lazy.force rtl_unusedglob)
   | LTL -> ExportSexpLTL.print_program fmt (Lazy.force ltl)
   | LTLTunneling -> ExportSexpLTL.print_program fmt (Lazy.force tunneled)
   | LinearizeDirect -> ExportSexpLinear.print_program fmt (Lazy.force linearize_direct)
   | Linear -> ExportSexpLinear.print_program fmt (Lazy.force linear)
   | LinearCleanup -> ExportSexpLinear.print_program fmt (Lazy.force linear_cleanup)
   | LinearDebug -> ExportSexpLinear.print_program fmt (Lazy.force linear_debug)
   | Mach -> ExportSexpMach.print_program fmt (Lazy.force mach)
   | Asm -> ExportSexpAsm.print_program fmt (Lazy.force asm)
   | Atoms -> ());
  close_out oc

let output_filename source = Filename.remove_extension source ^ ".pass.sexp"
let actions = ref []
let push f x = actions := (f,x) :: !actions
let inputs = ref 0
let process source =
  ensure_inputfile_exists source;
  let out = match !option_o with Some x -> x | None -> output_filename source in
  if Filename.check_suffix source ".c" then begin
    let pp = Driveraux.tmp_file ".i" in preprocess source pp; compile source pp out
  end else compile source source out

let usage () =
  printf "Usage: cpass2sexp MODE [-o FILE] SOURCE.c\n\
MODE is one of:\n\
  -csharpminor -cminor -cminorsel -rtl\n\
  -rtl-tailcall -inline-candidates -rtl-inlining -rtl-renumber -rtl-constprop\n\
  -rtl-renumber2 -rtl-cse -rtl-deadcode -rtl-unusedglob\n\
  -ltl -ltl-tunneling -linearize -linear -linear-cleanup -linear-debug -mach -asm\n\
  -atoms (C2C atom table for the assembly printer)\n";
  exit 0
let f_opt name flag =
  [Exact ("-f" ^ name), Set flag; Exact ("-fno-" ^ name), Unset flag]
let cmdline_actions =
  [Exact "-help", Unit usage; Exact "--help", Unit usage;
   Exact "-csharpminor", Unit (fun () -> mode := Csharpminor);
   Exact "-cminor", Unit (fun () -> mode := Cminor);
   Exact "-cminorsel", Unit (fun () -> mode := CminorSel);
   Exact "-rtl", Unit (fun () -> mode := RTL);
   Exact "-rtl-tailcall", Unit (fun () -> mode := RTLTailcall);
   Exact "-inline-candidates", Unit (fun () -> mode := InlineCandidates);
   Exact "-rtl-inlining", Unit (fun () -> mode := RTLInlining);
   Exact "-rtl-renumber", Unit (fun () -> mode := RTLRenumber);
   Exact "-rtl-constprop", Unit (fun () -> mode := RTLConstprop);
   Exact "-rtl-renumber2", Unit (fun () -> mode := RTLConstpropRenumber);
   Exact "-rtl-cse", Unit (fun () -> mode := RTLCSE);
   Exact "-rtl-deadcode", Unit (fun () -> mode := RTLDeadcode);
   Exact "-rtl-unusedglob", Unit (fun () -> mode := RTLUnusedglob);
   Exact "-ltl", Unit (fun () -> mode := LTL);
   Exact "-ltl-tunneling", Unit (fun () -> mode := LTLTunneling);
   Exact "-linearize", Unit (fun () -> mode := LinearizeDirect);
   Exact "-linear", Unit (fun () -> mode := Linear);
   Exact "-linear-cleanup", Unit (fun () -> mode := LinearCleanup);
   Exact "-linear-debug", Unit (fun () -> mode := LinearDebug);
   Exact "-mach", Unit (fun () -> mode := Mach);
   Exact "-asm", Unit (fun () -> mode := Asm);
   Exact "-atoms", Unit (fun () -> mode := Atoms);
   Exact "-g", Set option_g;
   (* See ExportSexpDriver.ml: no `option_interp` (printf as a call). *)
   Exact "-native-calls", Unit (fun () -> Clflags.option_interp := false);
   Exact "-o", String (fun s -> option_o := Some s)]
  @ f_opt "tailcalls" option_ftailcalls
  @ f_opt "const-prop" option_fconstprop
  @ f_opt "cse" option_fcse
  @ f_opt "redundancy" option_fredundancy
  @ f_opt "inline" option_finline
  @ f_opt "inline-functions-called-once" option_finline_functions_called_once
  @ prepro_actions @ general_options @ warning_options @ language_support_options @
  [Prefix "-", Self (fun s -> fatal_error no_loc "Unknown option `%s'" s);
   Suffix ".c", Self (fun s -> incr inputs; push process s);
   Suffix ".i", Self (fun s -> incr inputs; push process s)]

let () =
  try
    Clflags.option_interp := true; Frontend.init (); parse_cmdline cmdline_actions;
    if !inputs <> 1 then fatal_error no_loc "exactly one input file is required";
    List.iter (fun (f,x) -> f x) (List.rev !actions)
  with Sys_error msg | CmdError msg -> error no_loc "%s" msg; exit 2
     | Abort -> exit 2 | e -> crash e

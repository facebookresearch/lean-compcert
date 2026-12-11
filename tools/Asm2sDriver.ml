(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* asm2s-x86: CompCert 3.17's own assembly printer for an Asm program produced
   by the Lean port's verified chain.

     asm2s-x86 [-native-calls] [front-end flags] -csyntax PORT.csyntax.sexp \
               -lean-asm PORT.asm.sexp -o OUT.s SOURCE.c
     asm2s-x86 -roundtrip FILE.asm.sexp...

   Untrusted, like the exporters it is linked with.  It runs CompCert's front
   end on SOURCE.c (which fills C2C's atom table: names, static, sections,
   alignment, the information PrintAsm consults), then:

   1. re-exports its own Csyntax with ExportSexp and requires it to be
      byte-identical to PORT.csyntax.sexp, the Csyntax x86c compiled: the atom
      table and the identifiers of the Lean Asm then belong to the same
      front-end invocation;
   2. requires PORT.asm.sexp to be an x86c dump `(lean-asm (csyntax-fnv1a64
      "HEX") (asm ...))` whose digest is the FNV-1a 64 of PORT.csyntax.sexp:
      the Asm was compiled from that Csyntax (a guard against miswiring of
      the files, not a cryptographic one);
      then imports the Asm (AsmDump format) into CompCert's `Asm.program`
      (ImportSexpAsm), re-exports it with ExportSexpAsm and requires the
      result to be structurally equal to the input;
   3. requires every identifier of the program to be a known atom;
   4. runs `Asmexpand.expand_program` and `PrintAsm.print_program`
      (TargetPrinter.ELF_System), exactly as `Driver.compile_c_file` does after
      `Compiler.transf_c_program`.

   Exit status 0 on success; 1 when a check fails (the files do not belong
   together, or the import is refused); 3 when CompCert's expansion or
   printer refuses the program (e.g. the interp-mode `printf` builtin
   `EF_external`, which Asmexpand does not handle); 2 on usage errors.

   `-roundtrip FILE...` (at least one file): for each file (CompCert's export,
   or an x86c dump, whose Asm part is used), import then re-export with
   ExportSexpAsm and compare with the input, both structurally and byte for
   byte (the byte comparison is meaningful for CompCert's exports). *)
open Printf
open Commandline
open Clflags
open CommonOptions
open Driveraux
open Frontend
open Diagnostics

let tool_name = "CompCert x86-64 assembly printer for imported Asm"

let csyntax_file = ref None
let lean_asm_file = ref None
let roundtrip_files = ref []
let roundtrip_mode = ref false
let source = ref None

let die fmt = ksprintf (fun s -> eprintf "asm2s-x86: %s\n" s; exit 1) fmt
(* CompCert's expansion or printer refuses the program: exit status 3. *)
let unsupported fmt = ksprintf (fun s -> eprintf "asm2s-x86: unsupported: %s\n" s; exit 3) fmt

(* FNV-1a, 64 bits (as x86c's `fnv1a64`), as 16 lowercase hex digits. *)
let fnv1a64 (text : string) : string =
  let h = ref 0xcbf29ce484222325L in
  String.iter (fun c ->
      h := Int64.mul (Int64.logxor !h (Int64.of_int (Char.code c))) 0x100000001b3L) text;
  sprintf "%016Lx" !h

(* An x86c dump gives (Some digest, asm); CompCert's export gives (None, asm). *)
let unwrap (e : ImportSexpAsm.sexp) =
  let open ImportSexpAsm in
  match e with
  | Node [Atom "lean-asm"; Node [Atom "csyntax-fnv1a64"; Str d]; asm] -> (Some d, asm)
  | Node (Atom "lean-asm" :: _) -> raise (Error "malformed lean-asm header")
  | _ -> (None, e)

let csyntax_text sourcename cs fui =
  let b = Buffer.create 65536 in
  let fmt = Format.formatter_of_buffer b in
  ExportSexp.print_program fmt cs sourcename fui;
  Format.pp_print_flush fmt ();
  Buffer.contents b

(* Every identifier the printer will look up. *)
let program_idents (p : Asm.program) : BinNums.positive list =
  let acc = ref [] in
  let add id = acc := id :: !acc in
  let addrmode (Asm.Addrmode (_, _, c)) =
    match c with Datatypes.Coq_inr (id, _) -> add id | Datatypes.Coq_inl _ -> () in
  let rec barg = function
    | AST.BA_loadglobal (_, id, _) | AST.BA_addrglobal (id, _) -> add id
    | AST.BA_splitlong (a, b) | AST.BA_addptr (a, b) -> barg a; barg b
    | _ -> () in
  let instr (i : Asm.instruction) =
    match i with
    | Asm.Pmov_rs (_, id) | Asm.Pjmp_s (id, _) | Asm.Pcall_s (id, _) -> add id
    | Asm.Pbuiltin (_, args, _) -> List.iter barg args
    | Asm.Pmovl_rm (_, a) | Asm.Pmovq_rm (_, a) | Asm.Pmovl_mr (a, _) | Asm.Pmovq_mr (a, _)
    | Asm.Pmovsd_fm (_, a) | Asm.Pmovsd_mf (a, _) | Asm.Pmovss_fm (_, a) | Asm.Pmovss_mf (a, _)
    | Asm.Pfldl_m a | Asm.Pfstpl_m a | Asm.Pflds_m a | Asm.Pfstps_m a
    | Asm.Pmovb_mr (a, _) | Asm.Pmovw_mr (a, _) | Asm.Pmovzb_rm (_, a) | Asm.Pmovsb_rm (_, a)
    | Asm.Pmovzw_rm (_, a) | Asm.Pmovsw_rm (_, a) | Asm.Pleal (_, a) | Asm.Pleaq (_, a)
    | Asm.Pmov_rm_a (_, a) | Asm.Pmov_mr_a (a, _) | Asm.Pmovsd_fm_a (_, a) | Asm.Pmovsd_mf_a (a, _)
    | Asm.Paddl_mi (a, _) | Asm.Pmovb_rm (_, a) | Asm.Pmovsq_mr (a, _) | Asm.Pmovsq_rm (_, a)
    | Asm.Pmovw_rm (_, a) -> addrmode a
    | _ -> () in
  List.iter (fun (id, gd) ->
      add id;
      match gd with
      | AST.Gfun (AST.Internal f) -> List.iter instr f.Asm.fn_code
      | AST.Gfun (AST.External _) -> ()
      | AST.Gvar v ->
          List.iter (function AST.Init_addrof (id, _) -> add id | _ -> ()) v.AST.gvar_init)
    p.AST.prog_defs;
  List.iter add p.AST.prog_public;
  add p.AST.prog_main;
  !acc

let print sourcename ifile ofile =
  let cs = parse_c_file sourcename ifile in
  let fui = Camlcoq.first_unused_ident () in
  (* 1. The Csyntax of this invocation is the one x86c compiled. *)
  let csyntax = match !csyntax_file with
   | None -> die "-csyntax is required"
   | Some path ->
       let text = ImportSexpAsm.read_file path in
       if text <> csyntax_text sourcename cs fui then
         die "the Csyntax of this front-end invocation differs from %s \
              (other file or flags): refusing to print with this atom table" path;
       text in
  (* 2. Import, with the per-run round trip. *)
  let path = match !lean_asm_file with Some p -> p | None -> die "-lean-asm is required" in
  let asm =
    try
      let (digest, input) = unwrap (ImportSexpAsm.parse_string (ImportSexpAsm.read_file path)) in
      (match digest with
       | None -> die "%s is not an x86c dump (no Csyntax digest)" path
       | Some d when d <> fnv1a64 csyntax ->
           die "%s was compiled from another Csyntax (digest %s, the Csyntax has %s)"
             path d (fnv1a64 csyntax)
       | Some _ -> ());
      let p = ImportSexpAsm.program input in
      ImportSexpAsm.roundtrip_check input p;
      p
    with ImportSexpAsm.Error m -> die "%s: import rejected: %s" path m in
  (* 3. Known atoms. *)
  List.iter (fun id ->
      if not (Hashtbl.mem Camlcoq.string_of_atom id) then
        die "%s: identifier %s is not an atom of this front-end invocation"
          path (Camlcoq.Z.to_string (BinNums.Zpos id)))
    (program_idents asm);
  (* 4. CompCert's expansion and printer, as Driver.compile_c_file. *)
  let expanded =
    try
      match Asmexpand.expand_program asm with
      | Errors.OK a -> a
      | Errors.Error msg ->
          unsupported "Asmexpand rejected the program: %s"
            (String.concat "" (List.map (function
               | Errors.MSG s -> s
               | Errors.CTX id | Errors.POS id -> Camlcoq.extern_atom id) msg))
    with
    | Exit -> exit 1
    | e -> unsupported "Asmexpand failed: %s" (Printexc.to_string e) in
  let oc = open_out ofile in
  (try PrintAsm.print_program oc expanded
   with e -> close_out oc; Sys.remove ofile;
     unsupported "PrintAsm failed: %s" (Printexc.to_string e));
  close_out oc

let roundtrip path =
  let text = ImportSexpAsm.read_file path in
  try
    let (digest, input) = unwrap (ImportSexpAsm.parse_string text) in
    let p = ImportSexpAsm.program input in
    ImportSexpAsm.roundtrip_check input p;
    let bytes = digest = None && ImportSexpAsm.export_to_string p = text in
    printf "ok   %s (%s)\n" path
      (if bytes then "byte-identical" else "structurally identical");
    true
  with ImportSexpAsm.Error m -> printf "FAIL %s: %s\n" path m; false

let usage () =
  printf "Usage: asm2s-x86 [-native-calls] [front-end flags] -csyntax PORT.csyntax.sexp \
-lean-asm PORT.asm.sexp -o OUT.s SOURCE.c\n       asm2s-x86 -roundtrip FILE.asm.sexp...\n";
  exit 0

let cmdline_actions =
  let f_opt name r = [Exact ("-f" ^ name), Set r; Exact ("-fno-" ^ name), Unset r] in
  [ Exact "-help", Unit usage; Exact "--help", Unit usage;
    Exact "-roundtrip", Unit (fun () -> roundtrip_mode := true);
    Exact "-csyntax", String (fun s -> csyntax_file := Some s);
    Exact "-lean-asm", String (fun s -> lean_asm_file := Some s);
    (* As the exporters: `option_interp` by default, cleared by -native-calls. *)
    Exact "-native-calls", Unit (fun () -> Clflags.option_interp := false);
    Exact "-o", String (fun s -> option_o := Some s);
    (* Printer options of ccomp (driver/Driver.ml). *)
    Exact "-falign-functions", Integer (fun n -> option_falignfunctions := Some n);
    Exact "-falign-branch-targets", Integer (fun n -> option_falignbranchtargets := n);
    Exact "-falign-cond-branches", Integer (fun n -> option_faligncondbranchs := n) ]
  @ f_opt "common" option_fcommon
  @ f_opt "tailcalls" option_ftailcalls
  @ f_opt "const-prop" option_fconstprop
  @ f_opt "cse" option_fcse
  @ f_opt "redundancy" option_fredundancy
  @ f_opt "inline" option_finline
  @ f_opt "inline-functions-called-once" option_finline_functions_called_once
  @ prepro_actions @ general_options @ warning_options @ language_support_options @
  [ Prefix "-", Self (fun s -> fatal_error no_loc "Unknown option `%s'" s);
    Suffix ".c", Self (fun s -> source := Some s);
    Suffix ".sexp", Self (fun s -> roundtrip_files := s :: !roundtrip_files) ]

let () =
  try
    Gc.set { (Gc.get ()) with Gc.minor_heap_size = 524288;
                              Gc.major_heap_increment = 4194304 };
    (* Same front-end defaults as ExportSexpDriver.ml (csyntax2sexp), whose
       output check 1 compares. *)
    Camlcoq.use_canonical_atoms := false;
    Clflags.option_interp := true;
    Clflags.option_fstruct_passing := true;
    Frontend.init ();
    parse_cmdline cmdline_actions;
    if !roundtrip_mode then begin
      if !roundtrip_files = [] then (eprintf "asm2s-x86: -roundtrip needs at least one file\n"; exit 2);
      let ok = List.fold_left (fun ok f -> roundtrip f && ok) true (List.rev !roundtrip_files) in
      exit (if ok then 0 else 1)
    end;
    let src = match !source with Some s -> s | None -> fatal_error no_loc "no source file" in
    let ofile = match !option_o with Some o -> o | None -> fatal_error no_loc "-o is required" in
    ensure_inputfile_exists src;
    let pp = Driveraux.tmp_file ".i" in
    preprocess src pp;
    print src pp ofile
  with Sys_error msg | CmdError msg -> error no_loc "%s" msg; exit 2
     | Abort -> exit 2

(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Export a CompCert C (Csyntax) program as an s-expression.

   This is the compcertlean counterpart of CompCert's export/ExportCsyntax.ml,
   which prints the same AST as Coq source.  We print an s-expression instead,
   so that the Lean interpreter can read programs at run time rather than
   having to be recompiled for each test input.

   Everything is printed exactly: machine integers as their unsigned
   representative (they are `Z` after extraction), floats as their IEEE bit
   pattern, so no value is lost in the round trip. *)

[@@@warning "-45"]  (* `open Ctypes` shadows AST's Tint/Tlong/Tfloat, which we qualify *)

open Format
open Camlcoq
open AST
open Ctypes
open Cop
open Csyntax

(* ------------------------------------------------------------------ *)
(* Atoms                                                               *)

let z p (n : BinNums.coq_Z) = pp_print_string p (Z.to_string n)

(* Arbitrary precision (`Z.to_string`): with `-canonical-idents` an identifier
   is the bit encoding of its name (`Camlcoq.pos_of_string`), beyond 63 bits.
   Same output as `string_of_int (P.to_int i)` below 2^62. *)
let pos p (i : BinNums.positive) = pp_print_string p (Z.to_string (BinNums.Zpos i))

let bool p b = pp_print_string p (if b then "t" else "f")

let nn p (n : BinNums.coq_N) =
  pp_print_string p
    (match n with BinNums.N0 -> "0" | BinNums.Npos q -> Z.to_string (BinNums.Zpos q))

let str p s =
  pp_print_char p '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> pp_print_string p "\\\""
      | '\\' -> pp_print_string p "\\\\"
      | '\n' -> pp_print_string p "\\n"
      | '\t' -> pp_print_string p "\\t"
      | '\r' -> pp_print_string p "\\r"
      | c when Char.code c < 32 || Char.code c > 126 ->
          pp_print_string p (sprintf "\\x%02x" (Char.code c))
      | c -> pp_print_char p c)
    s;
  pp_print_char p '"'

let node p tag body = fprintf p "@[<hv 1>(%s" tag; body (); fprintf p ")@]"

let list p elt l =
  fprintf p "@[<hv 1>(";
  List.iteri (fun i x -> if i > 0 then fprintf p "@ "; elt p x) l;
  fprintf p ")@]"

let sp p = pp_print_space p ()

(* ------------------------------------------------------------------ *)
(* Types                                                               *)

let signedness p = function
  | Signed -> pp_print_string p "signed"
  | Unsigned -> pp_print_string p "unsigned"

let intsize p = function
  | I8 -> pp_print_string p "I8"
  | I16 -> pp_print_string p "I16"
  | I32 -> pp_print_string p "I32"
  | IBool -> pp_print_string p "IBool"

let floatsize p = function
  | F32 -> pp_print_string p "F32"
  | F64 -> pp_print_string p "F64"

let attr p a =
  node p "attr" (fun () ->
      sp p; bool p a.attr_volatile;
      sp p;
      match a.attr_alignas with
      | None -> pp_print_string p "none"
      | Some n -> node p "some" (fun () -> sp p; nn p n))

let callconv p cc =
  node p "cc" (fun () ->
      sp p;
      (match cc.cc_vararg with
       | None -> pp_print_string p "none"
       | Some n -> node p "some" (fun () -> sp p; z p n));
      sp p; bool p cc.cc_unproto;
      sp p; bool p cc.cc_structret)

let rec typ p = function
  | Tvoid -> pp_print_string p "void"
  | Tint (sz, sg, a) ->
      node p "int" (fun () -> sp p; intsize p sz; sp p; signedness p sg; sp p; attr p a)
  | Tlong (sg, a) -> node p "long" (fun () -> sp p; signedness p sg; sp p; attr p a)
  | Tfloat (sz, a) -> node p "float" (fun () -> sp p; floatsize p sz; sp p; attr p a)
  | Tpointer (t, a) -> node p "ptr" (fun () -> sp p; typ p t; sp p; attr p a)
  | Tarray (t, n, a) ->
      node p "array" (fun () -> sp p; typ p t; sp p; z p n; sp p; attr p a)
  | Tfunction (args, res, cc) ->
      node p "fun" (fun () -> sp p; list p typ args; sp p; typ p res; sp p; callconv p cc)
  | Tstruct (id, a) -> node p "struct" (fun () -> sp p; pos p id; sp p; attr p a)
  | Tunion (id, a) -> node p "union" (fun () -> sp p; pos p id; sp p; attr p a)

let member p = function
  | Member_plain (id, t) ->
      node p "plain" (fun () -> sp p; pos p id; sp p; typ p t)
  | Member_bitfield (id, sz, sg, a, w, pad) ->
      node p "bitfield" (fun () ->
          sp p; pos p id; sp p; intsize p sz; sp p; signedness p sg;
          sp p; attr p a; sp p; z p w; sp p; bool p pad)

let composite_def p (Composite (id, su, ms, a)) =
  node p "composite" (fun () ->
      sp p; pos p id;
      sp p; pp_print_string p (match su with Struct -> "struct" | Union -> "union");
      sp p; list p member ms;
      sp p; attr p a)

(* ------------------------------------------------------------------ *)
(* Back-end types, signatures, external functions                      *)

let bty p = function
  | AST.Tint -> pp_print_string p "tint"
  | AST.Tfloat -> pp_print_string p "tfloat"
  | AST.Tlong -> pp_print_string p "tlong"
  | AST.Tsingle -> pp_print_string p "tsingle"
  | AST.Tany32 -> pp_print_string p "tany32"
  | AST.Tany64 -> pp_print_string p "tany64"

let xty p = function
  | Xbool -> pp_print_string p "xbool"
  | Xint8signed -> pp_print_string p "xint8s"
  | Xint8unsigned -> pp_print_string p "xint8u"
  | Xint16signed -> pp_print_string p "xint16s"
  | Xint16unsigned -> pp_print_string p "xint16u"
  | Xint -> pp_print_string p "xint"
  | Xfloat -> pp_print_string p "xfloat"
  | Xlong -> pp_print_string p "xlong"
  | Xsingle -> pp_print_string p "xsingle"
  | Xptr -> pp_print_string p "xptr"
  | Xany32 -> pp_print_string p "xany32"
  | Xany64 -> pp_print_string p "xany64"
  | Xvoid -> pp_print_string p "xvoid"

let signature p sg =
  node p "sig" (fun () ->
      sp p; list p xty sg.sig_args; sp p; xty p sg.sig_res; sp p; callconv p sg.sig_cc)

let chunk p = function
  | Mbool -> pp_print_string p "mbool"
  | Mint8signed -> pp_print_string p "mint8s"
  | Mint8unsigned -> pp_print_string p "mint8u"
  | Mint16signed -> pp_print_string p "mint16s"
  | Mint16unsigned -> pp_print_string p "mint16u"
  | Mint32 -> pp_print_string p "mint32"
  | Mint64 -> pp_print_string p "mint64"
  | Mfloat32 -> pp_print_string p "mfloat32"
  | Mfloat64 -> pp_print_string p "mfloat64"
  | Many32 -> pp_print_string p "many32"
  | Many64 -> pp_print_string p "many64"

(* `-malloc-may-fail` (off by default; exporter option of the same name,
   `ExportSexpDriver`).  CompCert's elaborator maps the external function
   named `malloc` to the builtin `EF_malloc`, by name (`C2C.convertFundecl`),
   whose semantics (`extcall_malloc_sem`) never fails.  With the option, the
   declaration of `malloc` is printed as the ordinary external function
   `EF_external "malloc" sg`, where `sg` is the signature C2C gives every
   other external declaration (`Ctypes.signature_of_type` of its declared
   parameter types, result type and calling convention); its semantics then
   comes from the external-call specification (in the verifier:
   `LibcSpecMay.libcMay`, where each call may return a null pointer).
   Nothing else changes: calls refer to `malloc` by its identifier, and `free`
   stays `EF_free`.  `EF_malloc` occurs nowhere else in an elaborated program
   (C2C never puts it in an `Ebuiltin`); `extfun` fails if it does, so that
   with the option no `EF_malloc` is ever printed. *)
let malloc_may_fail = ref false

let extfun p = function
  | EF_malloc when !malloc_may_fail ->
      failwith "-malloc-may-fail: EF_malloc outside the declaration of malloc"
  | EF_external (n, sg) -> node p "ef_external" (fun () -> sp p; str p n; sp p; signature p sg)
  | EF_builtin (n, sg) -> node p "ef_builtin" (fun () -> sp p; str p n; sp p; signature p sg)
  | EF_runtime (n, sg) -> node p "ef_runtime" (fun () -> sp p; str p n; sp p; signature p sg)
  | EF_vload c -> node p "ef_vload" (fun () -> sp p; chunk p c)
  | EF_vstore c -> node p "ef_vstore" (fun () -> sp p; chunk p c)
  | EF_malloc -> pp_print_string p "ef_malloc"
  | EF_free -> pp_print_string p "ef_free"
  | EF_memcpy (sz, al) -> node p "ef_memcpy" (fun () -> sp p; z p sz; sp p; z p al)
  | EF_annot (k, t, tys) ->
      node p "ef_annot" (fun () ->
          sp p; pos p k; sp p; str p t; sp p; list p bty tys)
  | EF_annot_val (k, t, ty) ->
      node p "ef_annot_val" (fun () ->
          sp p; pos p k; sp p; str p t; sp p; bty p ty)
  | EF_inline_asm (t, sg, clob) ->
      node p "ef_inline_asm" (fun () ->
          sp p; str p t; sp p; signature p sg;
          sp p; list p str clob)
  | EF_debug (k, t, tys) ->
      node p "ef_debug" (fun () -> sp p; pos p k; sp p; pos p t; sp p; list p bty tys)

(* ------------------------------------------------------------------ *)
(* Values and expressions                                              *)

let value p = function
  | Values.Vundef -> pp_print_string p "vundef"
  | Values.Vint n -> node p "vint" (fun () -> sp p; z p n)
  | Values.Vlong n -> node p "vlong" (fun () -> sp p; z p n)
  | Values.Vfloat f -> node p "vfloat" (fun () -> sp p; z p (Floats.Float.to_bits f))
  | Values.Vsingle f -> node p "vsingle" (fun () -> sp p; z p (Floats.Float32.to_bits f))
  | Values.Vptr (b, o) -> node p "vptr" (fun () -> sp p; pos p b; sp p; z p o)

let unop p = function
  | Onotbool -> pp_print_string p "notbool"
  | Onotint -> pp_print_string p "notint"
  | Oneg -> pp_print_string p "neg"
  | Oabsfloat -> pp_print_string p "absfloat"

let binop p o =
  pp_print_string p
    (match o with
     | Oadd -> "add" | Osub -> "sub" | Omul -> "mul" | Odiv -> "div" | Omod -> "mod"
     | Oand -> "and" | Oor -> "or" | Oxor -> "xor" | Oshl -> "shl" | Oshr -> "shr"
     | Oeq -> "eq" | One -> "ne" | Olt -> "lt" | Ogt -> "gt" | Ole -> "le" | Oge -> "ge")

let bitfield p = function
  | Full -> pp_print_string p "full"
  | Bits (sz, sg, po, w) ->
      node p "bits" (fun () ->
          sp p; intsize p sz; sp p; signedness p sg; sp p; z p po; sp p; z p w)

let rec expr p = function
  | Eval (v, t) -> node p "val" (fun () -> sp p; value p v; sp p; typ p t)
  | Evar (x, t) -> node p "var" (fun () -> sp p; pos p x; sp p; typ p t)
  | Efield (l, f, t) -> node p "field" (fun () -> sp p; expr p l; sp p; pos p f; sp p; typ p t)
  | Evalof (l, t) -> node p "valof" (fun () -> sp p; expr p l; sp p; typ p t)
  | Ederef (r, t) -> node p "deref" (fun () -> sp p; expr p r; sp p; typ p t)
  | Eaddrof (l, t) -> node p "addrof" (fun () -> sp p; expr p l; sp p; typ p t)
  | Eunop (o, r, t) -> node p "unop" (fun () -> sp p; unop p o; sp p; expr p r; sp p; typ p t)
  | Ebinop (o, r1, r2, t) ->
      node p "binop" (fun () -> sp p; binop p o; sp p; expr p r1; sp p; expr p r2; sp p; typ p t)
  | Ecast (r, t) -> node p "cast" (fun () -> sp p; expr p r; sp p; typ p t)
  | Eseqand (r1, r2, t) -> node p "seqand" (fun () -> sp p; expr p r1; sp p; expr p r2; sp p; typ p t)
  | Eseqor (r1, r2, t) -> node p "seqor" (fun () -> sp p; expr p r1; sp p; expr p r2; sp p; typ p t)
  | Econdition (r1, r2, r3, t) ->
      node p "cond" (fun () -> sp p; expr p r1; sp p; expr p r2; sp p; expr p r3; sp p; typ p t)
  | Esizeof (t1, t) -> node p "sizeof" (fun () -> sp p; typ p t1; sp p; typ p t)
  | Ealignof (t1, t) -> node p "alignof" (fun () -> sp p; typ p t1; sp p; typ p t)
  | Eassign (l, r, t) -> node p "assign" (fun () -> sp p; expr p l; sp p; expr p r; sp p; typ p t)
  | Eassignop (o, l, r, tres, t) ->
      node p "assignop" (fun () ->
          sp p; binop p o; sp p; expr p l; sp p; expr p r; sp p; typ p tres; sp p; typ p t)
  | Epostincr (d, l, t) ->
      node p "postincr" (fun () ->
          sp p; pp_print_string p (match d with Incr -> "incr" | Decr -> "decr");
          sp p; expr p l; sp p; typ p t)
  | Ecomma (r1, r2, t) -> node p "comma" (fun () -> sp p; expr p r1; sp p; expr p r2; sp p; typ p t)
  | Ecall (r1, args, t) ->
      node p "call" (fun () -> sp p; expr p r1; sp p; exprlist p args; sp p; typ p t)
  | Ebuiltin (ef, tys, args, t) ->
      node p "builtin" (fun () ->
          sp p; extfun p ef; sp p; list p typ tys; sp p; exprlist p args; sp p; typ p t)
  | Eloc (b, o, bf, t) ->
      node p "loc" (fun () -> sp p; pos p b; sp p; z p o; sp p; bitfield p bf; sp p; typ p t)
  | Eparen (r, tc, t) -> node p "paren" (fun () -> sp p; expr p r; sp p; typ p tc; sp p; typ p t)

and exprlist p el =
  let rec elems = function Enil -> [] | Econs (e, l) -> e :: elems l in
  list p expr (elems el)

(* ------------------------------------------------------------------ *)
(* Statements                                                          *)

let rec stmt p = function
  | Sskip -> pp_print_string p "skip"
  | Sdo e -> node p "do" (fun () -> sp p; expr p e)
  | Ssequence (s1, s2) -> node p "seq" (fun () -> sp p; stmt p s1; sp p; stmt p s2)
  | Sifthenelse (e, s1, s2) ->
      node p "if" (fun () -> sp p; expr p e; sp p; stmt p s1; sp p; stmt p s2)
  | Swhile (e, s) -> node p "while" (fun () -> sp p; expr p e; sp p; stmt p s)
  | Sdowhile (e, s) -> node p "dowhile" (fun () -> sp p; expr p e; sp p; stmt p s)
  | Sfor (s1, e, s2, s3) ->
      node p "for" (fun () -> sp p; stmt p s1; sp p; expr p e; sp p; stmt p s2; sp p; stmt p s3)
  | Sbreak -> pp_print_string p "break"
  | Scontinue -> pp_print_string p "continue"
  | Sreturn None -> pp_print_string p "return"
  | Sreturn (Some e) -> node p "return" (fun () -> sp p; expr p e)
  | Sswitch (e, ls) -> node p "switch" (fun () -> sp p; expr p e; sp p; lblstmts p ls)
  | Slabel (l, s) -> node p "label" (fun () -> sp p; pos p l; sp p; stmt p s)
  | Sgoto l -> node p "goto" (fun () -> sp p; pos p l)

and lblstmts p ls =
  let rec elems = function LSnil -> [] | LScons (c, s, l) -> (c, s) :: elems l in
  list p
    (fun p (c, s) ->
      match c with
      | None -> node p "default" (fun () -> sp p; stmt p s)
      | Some n -> node p "case" (fun () -> sp p; z p n; sp p; stmt p s))
    (elems ls)

(* ------------------------------------------------------------------ *)
(* Definitions and programs                                            *)

let init_data p = function
  | Init_int8 n -> node p "i8" (fun () -> sp p; z p n)
  | Init_int16 n -> node p "i16" (fun () -> sp p; z p n)
  | Init_int32 n -> node p "i32" (fun () -> sp p; z p n)
  | Init_int64 n -> node p "i64" (fun () -> sp p; z p n)
  | Init_float32 f -> node p "f32" (fun () -> sp p; z p (Floats.Float32.to_bits f))
  | Init_float64 f -> node p "f64" (fun () -> sp p; z p (Floats.Float.to_bits f))
  | Init_space n -> node p "space" (fun () -> sp p; z p n)
  | Init_addrof (id, o) -> node p "addrof" (fun () -> sp p; pos p id; sp p; z p o)

let param p (id, t) = fprintf p "@[<hv 1>("; pos p id; sp p; typ p t; fprintf p ")@]"

let func p (f : Csyntax.coq_function) =
  node p "fn" (fun () ->
      sp p; typ p f.fn_return;
      sp p; callconv p f.fn_callconv;
      sp p; list p param f.fn_params;
      sp p; list p param f.fn_vars;
      sp p; stmt p f.fn_body)

let fundef p = function
  | Internal f -> node p "internal" (fun () -> sp p; func p f)
  | External (EF_malloc, args, res, cc) when !malloc_may_fail ->
      let ef = EF_external ("malloc", signature_of_type args res cc) in
      node p "external" (fun () ->
          sp p; extfun p ef; sp p; list p typ args; sp p; typ p res; sp p; callconv p cc)
  | External (ef, args, res, cc) ->
      node p "external" (fun () ->
          sp p; extfun p ef; sp p; list p typ args; sp p; typ p res; sp p; callconv p cc)

let globvar p (v : coq_type globvar) =
  node p "globvar" (fun () ->
      sp p; typ p v.gvar_info;
      sp p; list p init_data v.gvar_init;
      sp p; bool p v.gvar_readonly;
      sp p; bool p v.gvar_volatile)

let globdef p (id, g) =
  match g with
  | Gfun f -> node p "gfun" (fun () -> sp p; pos p id; sp p; fundef p f)
  | Gvar v -> node p "gvar" (fun () -> sp p; pos p id; sp p; globvar p v)

(* Every identifier mentioned anywhere, with its source name.  Not needed to
   run the program, but it makes traces and diagnostics readable. *)
let name_table p (prog : Csyntax.program) =
  let seen = Hashtbl.create 97 in
  (* Keyed by the positive itself, not `P.to_int`: with `-canonical-idents`
     identifiers exceed 63 bits. *)
  let add id = if not (Hashtbl.mem seen id) then
                 Hashtbl.add seen id (extern_atom id) in
  List.iter (fun (id, _) -> add id) prog.prog_defs;
  List.iter add prog.prog_public;
  add prog.prog_main;
  List.iter
    (fun (Composite (id, _, ms, _)) ->
      add id; List.iter (fun m -> add (name_member m)) ms)
    prog.prog_types;
  (* Statement labels.  A `goto`/`Slabel` identifier is declared nowhere, so it
     appears in no list above -- but `print_stmt` prints it, so a trace without
     it reads `goto $40` where `ccomp` reads `goto again`. *)
  let rec add_labels s =
    match s with
    | Ssequence (s1, s2) | Sifthenelse (_, s1, s2) -> add_labels s1; add_labels s2
    | Swhile (_, s1) | Sdowhile (_, s1) -> add_labels s1
    | Sfor (s1, _, s2, s3) -> add_labels s1; add_labels s2; add_labels s3
    | Sswitch (_, ls) -> add_case_labels ls
    | Slabel (l, s1) -> add l; add_labels s1
    | Sgoto l -> add l
    | _ -> ()
  and add_case_labels = function
    | LSnil -> ()
    | LScons (_, s, rem) -> add_labels s; add_case_labels rem in
  List.iter
    (fun (_, g) ->
      match g with
      | Gfun (Internal f) ->
          List.iter (fun (id, _) -> add id) f.fn_params;
          List.iter (fun (id, _) -> add id) f.fn_vars;
          add_labels f.fn_body
      | _ -> ())
    prog.prog_defs;
  let l = Hashtbl.fold (fun k v acc -> (k, v) :: acc) seen [] in
  let l = List.sort (fun (a, _) (b, _) -> P.compare a b) l in
  list p (fun p (k, v) ->
      fprintf p "@[<hv 1>("; pos p k; sp p; str p v; fprintf p ")@]") l

(* The number `SimplExpr.initial_generator` would start from.  It is
   `Camlcoq.first_unused_ident ()`, the next free atom in the global atom
   table, so it is not computable from the AST: the Lean port cannot invent it
   and reads it from here instead.  The caller computes it right after parsing,
   which is where `clightgen` computes it too. *)
let first_unused p (fui : BinNums.positive) =
  node p "first-unused-ident" (fun () -> sp p; pos p fui)

let print_program p (prog : Csyntax.program) sourcename fui =
  pp_set_margin p 100;
  fprintf p "@[<hv 1>(program@ ";
  node p "source" (fun () -> sp p; str p sourcename);
  fprintf p "@ ";
  first_unused p fui;
  fprintf p "@ ";
  node p "names" (fun () -> sp p; name_table p prog);
  fprintf p "@ ";
  node p "types" (fun () -> sp p; list p composite_def prog.prog_types);
  fprintf p "@ ";
  node p "defs" (fun () -> sp p; list p globdef prog.prog_defs);
  fprintf p "@ ";
  node p "public" (fun () -> sp p; list p pos prog.prog_public);
  fprintf p "@ ";
  node p "main" (fun () -> sp p; pos p prog.prog_main);
  fprintf p ")@]@.";
  ()

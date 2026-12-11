(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Stable s-expression export of CompCert's Cminor AST. *)
[@@@warning "-45"]
open Format
open Camlcoq
open AST
open Datatypes
open Cminor

let z = ExportSexp.z
let pos = ExportSexp.pos
let node = ExportSexp.node
let list = ExportSexp.list
let sp = ExportSexp.sp
let opt p f = function None -> pp_print_string p "none" | Some x -> node p "some" (fun () -> sp p; f p x)
let nat p n =
  let rec loop a = function O -> a | S n -> loop (a + 1) n in
  pp_print_int p (loop 0 n)
let atom p s = pp_print_string p s
let cmp p = function
  | Integers.Ceq -> atom p "eq" | Integers.Cne -> atom p "ne"
  | Integers.Clt -> atom p "lt" | Integers.Cle -> atom p "le"
  | Integers.Cgt -> atom p "gt" | Integers.Cge -> atom p "ge"

let constant p = function
  | Ointconst n -> node p "int" (fun () -> sp p; z p n)
  | Ofloatconst n -> node p "float" (fun () -> sp p; z p (Floats.Float.to_bits n))
  | Osingleconst n -> node p "single" (fun () -> sp p; z p (Floats.Float32.to_bits n))
  | Olongconst n -> node p "long" (fun () -> sp p; z p n)
  | Oaddrsymbol (id, ofs) -> node p "symbol" (fun () -> sp p; pos p id; sp p; z p ofs)
  | Oaddrstack ofs -> node p "stack" (fun () -> sp p; z p ofs)

let unop p = function
  | Ocast8unsigned -> atom p "cast8u" | Ocast8signed -> atom p "cast8s"
  | Ocast16unsigned -> atom p "cast16u" | Ocast16signed -> atom p "cast16s"
  | Onegint -> atom p "negint" | Onotint -> atom p "notint"
  | Onegf -> atom p "negf" | Oabsf -> atom p "absf"
  | Onegfs -> atom p "negfs" | Oabsfs -> atom p "absfs"
  | Osingleoffloat -> atom p "singleoffloat" | Ofloatofsingle -> atom p "floatofsingle"
  | Ointoffloat -> atom p "intoffloat" | Ointuoffloat -> atom p "intuoffloat"
  | Ofloatofint -> atom p "floatofint" | Ofloatofintu -> atom p "floatofintu"
  | Ointofsingle -> atom p "intofsingle" | Ointuofsingle -> atom p "intuofsingle"
  | Osingleofint -> atom p "singleofint" | Osingleofintu -> atom p "singleofintu"
  | Onegl -> atom p "negl" | Onotl -> atom p "notl" | Ointoflong -> atom p "intoflong"
  | Olongofint -> atom p "longofint" | Olongofintu -> atom p "longofintu"
  | Olongoffloat -> atom p "longoffloat" | Olonguoffloat -> atom p "longuoffloat"
  | Ofloatoflong -> atom p "floatoflong" | Ofloatoflongu -> atom p "floatoflongu"
  | Olongofsingle -> atom p "longofsingle" | Olonguofsingle -> atom p "longuofsingle"
  | Osingleoflong -> atom p "singleoflong" | Osingleoflongu -> atom p "singleoflongu"

let binop p = function
  | Oadd -> atom p "add" | Osub -> atom p "sub" | Omul -> atom p "mul"
  | Odiv -> atom p "div" | Odivu -> atom p "divu" | Omod -> atom p "mod" | Omodu -> atom p "modu"
  | Oand -> atom p "and" | Oor -> atom p "or" | Oxor -> atom p "xor"
  | Oshl -> atom p "shl" | Oshr -> atom p "shr" | Oshru -> atom p "shru"
  | Oaddf -> atom p "addf" | Osubf -> atom p "subf" | Omulf -> atom p "mulf" | Odivf -> atom p "divf"
  | Oaddfs -> atom p "addfs" | Osubfs -> atom p "subfs" | Omulfs -> atom p "mulfs" | Odivfs -> atom p "divfs"
  | Oaddl -> atom p "addl" | Osubl -> atom p "subl" | Omull -> atom p "mull"
  | Odivl -> atom p "divl" | Odivlu -> atom p "divlu" | Omodl -> atom p "modl" | Omodlu -> atom p "modlu"
  | Oandl -> atom p "andl" | Oorl -> atom p "orl" | Oxorl -> atom p "xorl"
  | Oshll -> atom p "shll" | Oshrl -> atom p "shrl" | Oshrlu -> atom p "shrlu"
  | Ocmp c -> node p "cmp" (fun () -> sp p; cmp p c)
  | Ocmpu c -> node p "cmpu" (fun () -> sp p; cmp p c)
  | Ocmpf c -> node p "cmpf" (fun () -> sp p; cmp p c)
  | Ocmpfs c -> node p "cmpfs" (fun () -> sp p; cmp p c)
  | Ocmpl c -> node p "cmpl" (fun () -> sp p; cmp p c)
  | Ocmplu c -> node p "cmplu" (fun () -> sp p; cmp p c)

let rec expr p = function
  | Evar id -> node p "var" (fun () -> sp p; pos p id)
  | Econst c -> node p "const" (fun () -> sp p; constant p c)
  | Eunop (o, e) -> node p "unop" (fun () -> sp p; unop p o; sp p; expr p e)
  | Ebinop (o, a, b) -> node p "binop" (fun () -> sp p; binop p o; sp p; expr p a; sp p; expr p b)
  | Eload (c, e) -> node p "load" (fun () -> sp p; ExportSexp.chunk p c; sp p; expr p e)

let rec stmt p = function
  | Sskip -> atom p "skip"
  | Sassign (id, e) -> node p "assign" (fun () -> sp p; pos p id; sp p; expr p e)
  | Sstore (c, a, v) -> node p "store" (fun () -> sp p; ExportSexp.chunk p c; sp p; expr p a; sp p; expr p v)
  | Scall (id, sg, fn, args) -> node p "call" (fun () -> sp p; opt p pos id; sp p; ExportSexp.signature p sg; sp p; expr p fn; sp p; list p expr args)
  | Stailcall (sg, fn, args) -> node p "tailcall" (fun () -> sp p; ExportSexp.signature p sg; sp p; expr p fn; sp p; list p expr args)
  | Sbuiltin (id, ef, args) -> node p "builtin" (fun () -> sp p; opt p pos id; sp p; ExportSexp.extfun p ef; sp p; list p expr args)
  | Sseq (a, b) -> node p "seq" (fun () -> sp p; stmt p a; sp p; stmt p b)
  | Sifthenelse (e, a, b) -> node p "if" (fun () -> sp p; expr p e; sp p; stmt p a; sp p; stmt p b)
  | Sloop s -> node p "loop" (fun () -> sp p; stmt p s)
  | Sblock s -> node p "block" (fun () -> sp p; stmt p s)
  | Sexit n -> node p "exit" (fun () -> sp p; nat p n)
  | Sswitch (islong, e, cases, dflt) -> node p "switch" (fun () -> sp p; ExportSexp.bool p islong; sp p; expr p e; sp p; list p (fun p (zv,n) -> node p "case" (fun () -> sp p; z p zv; sp p; nat p n)) cases; sp p; nat p dflt)
  | Sreturn e -> node p "return" (fun () -> sp p; opt p expr e)
  | Slabel (id, s) -> node p "label" (fun () -> sp p; pos p id; sp p; stmt p s)
  | Sgoto id -> node p "goto" (fun () -> sp p; pos p id)

let func p f = node p "fn" (fun () -> sp p; ExportSexp.signature p f.fn_sig; sp p; list p pos f.fn_params; sp p; list p pos f.fn_vars; sp p; z p f.fn_stackspace; sp p; stmt p f.fn_body)
let fundef p = function Internal f -> node p "internal" (fun () -> sp p; func p f) | External ef -> node p "external" (fun () -> sp p; ExportSexp.extfun p ef)
let globvar p v = node p "globvar" (fun () -> sp p; list p ExportSexp.init_data v.gvar_init; sp p; ExportSexp.bool p v.gvar_readonly; sp p; ExportSexp.bool p v.gvar_volatile)
let globdef p (id,g) = match g with Gfun f -> node p "gfun" (fun () -> sp p; pos p id; sp p; fundef p f) | Gvar v -> node p "gvar" (fun () -> sp p; pos p id; sp p; globvar p v)
let print_program p prog =
  pp_set_margin p 100; fprintf p "@[<hv 1>(cminor@ ";
  node p "defs" (fun () -> sp p; list p globdef prog.prog_defs); fprintf p "@ ";
  node p "public" (fun () -> sp p; list p pos prog.prog_public); fprintf p "@ ";
  node p "main" (fun () -> sp p; pos p prog.prog_main); fprintf p ")@]@."

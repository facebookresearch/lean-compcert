(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Stable s-expression export of x86-64 selected operators. *)
[@@@warning "-45"]
open Format
open AST
open Op

let z = ExportSexp.z
let pos = ExportSexp.pos
let node = ExportSexp.node
let sp = ExportSexp.sp
let atom p s = pp_print_string p s

let comparison p = function
  | Integers.Ceq -> atom p "eq" | Integers.Cne -> atom p "ne"
  | Integers.Clt -> atom p "lt" | Integers.Cle -> atom p "le"
  | Integers.Cgt -> atom p "gt" | Integers.Cge -> atom p "ge"

let n1 p tag f x = node p tag (fun () -> sp p; f p x)
let n2 p tag f x g y = node p tag (fun () -> sp p; f p x; sp p; g p y)
let n3 p tag f x g y h z' =
  node p tag (fun () -> sp p; f p x; sp p; g p y; sp p; h p z')

let condition p = function
  | Ccomp c -> n1 p "comp" comparison c
  | Ccompu c -> n1 p "compu" comparison c
  | Ccompimm (c, n) -> n2 p "compimm" comparison c z n
  | Ccompuimm (c, n) -> n2 p "compuimm" comparison c z n
  | Ccompl c -> n1 p "compl" comparison c
  | Ccomplu c -> n1 p "complu" comparison c
  | Ccomplimm (c, n) -> n2 p "complimm" comparison c z n
  | Ccompluimm (c, n) -> n2 p "compluimm" comparison c z n
  | Ccompf c -> n1 p "compf" comparison c
  | Cnotcompf c -> n1 p "notcompf" comparison c
  | Ccompfs c -> n1 p "compfs" comparison c
  | Cnotcompfs c -> n1 p "notcompfs" comparison c
  | Cmaskzero n -> n1 p "maskzero" z n
  | Cmasknotzero n -> n1 p "masknotzero" z n

let addressing p = function
  | Aindexed ofs -> n1 p "indexed" z ofs
  | Aindexed2 ofs -> n1 p "indexed2" z ofs
  | Ascaled (scale, ofs) -> n2 p "scaled" z scale z ofs
  | Aindexed2scaled (scale, ofs) -> n2 p "indexed2scaled" z scale z ofs
  | Aglobal (id, ofs) -> n2 p "global" pos id z ofs
  | Abased (id, ofs) -> n2 p "based" pos id z ofs
  | Abasedscaled (scale, id, ofs) -> n3 p "basedscaled" z scale pos id z ofs
  | Ainstack ofs -> n1 p "instack" z ofs

let operation p = function
  | Omove -> atom p "move"
  | Ointconst n -> n1 p "intconst" z n
  | Olongconst n -> n1 p "longconst" z n
  | Ofloatconst n -> n1 p "floatconst" z (Floats.Float.to_bits n)
  | Osingleconst n -> n1 p "singleconst" z (Floats.Float32.to_bits n)
  | Oindirectsymbol id -> n1 p "indirectsymbol" pos id
  | Ocast8signed -> atom p "cast8signed"
  | Ocast8unsigned -> atom p "cast8unsigned"
  | Ocast16signed -> atom p "cast16signed"
  | Ocast16unsigned -> atom p "cast16unsigned"
  | Oneg -> atom p "neg"
  | Osub -> atom p "sub"
  | Omul -> atom p "mul"
  | Omulimm n -> n1 p "mulimm" z n
  | Omulhs -> atom p "mulhs"
  | Omulhu -> atom p "mulhu"
  | Odiv -> atom p "div"
  | Odivu -> atom p "divu"
  | Omod -> atom p "mod"
  | Omodu -> atom p "modu"
  | Oand -> atom p "and"
  | Oandimm n -> n1 p "andimm" z n
  | Oor -> atom p "or"
  | Oorimm n -> n1 p "orimm" z n
  | Oxor -> atom p "xor"
  | Oxorimm n -> n1 p "xorimm" z n
  | Onot -> atom p "not"
  | Oshl -> atom p "shl"
  | Oshlimm n -> n1 p "shlimm" z n
  | Oshr -> atom p "shr"
  | Oshrimm n -> n1 p "shrimm" z n
  | Oshrximm n -> n1 p "shrximm" z n
  | Oshru -> atom p "shru"
  | Oshruimm n -> n1 p "shruimm" z n
  | Ororimm n -> n1 p "rorimm" z n
  | Oshldimm n -> n1 p "shldimm" z n
  | Olea a -> n1 p "lea" addressing a
  | Omakelong -> atom p "makelong"
  | Olowlong -> atom p "lowlong"
  | Ohighlong -> atom p "highlong"
  | Ocast32signed -> atom p "cast32signed"
  | Ocast32unsigned -> atom p "cast32unsigned"
  | Onegl -> atom p "negl"
  | Oaddlimm n -> n1 p "addlimm" z n
  | Osubl -> atom p "subl"
  | Omull -> atom p "mull"
  | Omullimm n -> n1 p "mullimm" z n
  | Omullhs -> atom p "mullhs"
  | Omullhu -> atom p "mullhu"
  | Odivl -> atom p "divl"
  | Odivlu -> atom p "divlu"
  | Omodl -> atom p "modl"
  | Omodlu -> atom p "modlu"
  | Oandl -> atom p "andl"
  | Oandlimm n -> n1 p "andlimm" z n
  | Oorl -> atom p "orl"
  | Oorlimm n -> n1 p "orlimm" z n
  | Oxorl -> atom p "xorl"
  | Oxorlimm n -> n1 p "xorlimm" z n
  | Onotl -> atom p "notl"
  | Oshll -> atom p "shll"
  | Oshllimm n -> n1 p "shllimm" z n
  | Oshrl -> atom p "shrl"
  | Oshrlimm n -> n1 p "shrlimm" z n
  | Oshrxlimm n -> n1 p "shrxlimm" z n
  | Oshrlu -> atom p "shrlu"
  | Oshrluimm n -> n1 p "shrluimm" z n
  | Ororlimm n -> n1 p "rorlimm" z n
  | Oleal a -> n1 p "leal" addressing a
  | Onegf -> atom p "negf"
  | Oabsf -> atom p "absf"
  | Oaddf -> atom p "addf"
  | Osubf -> atom p "subf"
  | Omulf -> atom p "mulf"
  | Odivf -> atom p "divf"
  | Omaxf -> atom p "maxf"
  | Ominf -> atom p "minf"
  | Onegfs -> atom p "negfs"
  | Oabsfs -> atom p "absfs"
  | Oaddfs -> atom p "addfs"
  | Osubfs -> atom p "subfs"
  | Omulfs -> atom p "mulfs"
  | Odivfs -> atom p "divfs"
  | Osingleoffloat -> atom p "singleoffloat"
  | Ofloatofsingle -> atom p "floatofsingle"
  | Ointoffloat -> atom p "intoffloat"
  | Ofloatofint -> atom p "floatofint"
  | Ointofsingle -> atom p "intofsingle"
  | Osingleofint -> atom p "singleofint"
  | Olongoffloat -> atom p "longoffloat"
  | Ofloatoflong -> atom p "floatoflong"
  | Olongofsingle -> atom p "longofsingle"
  | Osingleoflong -> atom p "singleoflong"
  | Ocmp c -> n1 p "cmp" condition c
  | Osel (c, ty) -> n2 p "sel" condition c ExportSexp.bty ty

let rec builtin_arg f p = function
  | BA x -> n1 p "ba" f x
  | BA_int n -> n1 p "ba_int" z n
  | BA_long n -> n1 p "ba_long" z n
  | BA_float n -> n1 p "ba_float" z (Floats.Float.to_bits n)
  | BA_single n -> n1 p "ba_single" z (Floats.Float32.to_bits n)
  | BA_loadstack (c, o) -> n2 p "ba_loadstack" ExportSexp.chunk c z o
  | BA_addrstack o -> n1 p "ba_addrstack" z o
  | BA_loadglobal (c, id, o) ->
      node p "ba_loadglobal" (fun () -> sp p; ExportSexp.chunk p c; sp p; pos p id; sp p; z p o)
  | BA_addrglobal (id, o) -> n2 p "ba_addrglobal" pos id z o
  | BA_splitlong (hi, lo) -> n2 p "ba_splitlong" (builtin_arg f) hi (builtin_arg f) lo
  | BA_addptr (l, r) -> n2 p "ba_addptr" (builtin_arg f) l (builtin_arg f) r

let rec builtin_res f p = function
  | BR x -> n1 p "br" f x
  | BR_none -> atom p "br_none"
  | BR_splitlong (hi, lo) -> n2 p "br_splitlong" (builtin_res f) hi (builtin_res f) lo

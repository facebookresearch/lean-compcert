import CompCert.lean.exec.Dump
import CompCert.x86.Op

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Canonical s-expression encoder for x86-64 selected operators. -/

namespace CompCert.X86_64OpDump

open Dump

def comparison : Comparison → Sexp
  | .Ceq => a "eq" | .Cne => a "ne" | .Clt => a "lt"
  | .Cle => a "le" | .Cgt => a "gt" | .Cge => a "ge"

def condition : Op.condition → Sexp
  | .Ccomp c => node "comp" [comparison c]
  | .Ccompu c => node "compu" [comparison c]
  | .Ccompimm c n => node "compimm" [comparison c, zi (Wrd.unsigned n)]
  | .Ccompuimm c n => node "compuimm" [comparison c, zi (Wrd.unsigned n)]
  | .Ccompl c => node "compl" [comparison c]
  | .Ccomplu c => node "complu" [comparison c]
  | .Ccomplimm c n => node "complimm" [comparison c, zi (Wrd.unsigned n)]
  | .Ccompluimm c n => node "compluimm" [comparison c, zi (Wrd.unsigned n)]
  | .Ccompf c => node "compf" [comparison c]
  | .Cnotcompf c => node "notcompf" [comparison c]
  | .Ccompfs c => node "compfs" [comparison c]
  | .Cnotcompfs c => node "notcompfs" [comparison c]
  | .Cmaskzero n => node "maskzero" [zi (Wrd.unsigned n)]
  | .Cmasknotzero n => node "masknotzero" [zi (Wrd.unsigned n)]

def addressing : Op.addressing → Sexp
  | .Aindexed ofs => node "indexed" [zi ofs]
  | .Aindexed2 ofs => node "indexed2" [zi ofs]
  | .Ascaled scale ofs => node "scaled" [zi scale, zi ofs]
  | .Aindexed2scaled scale ofs => node "indexed2scaled" [zi scale, zi ofs]
  | .Aglobal id ofs => node "global" [pos id, zi (Ptrofs.unsigned ofs)]
  | .Abased id ofs => node "based" [pos id, zi (Ptrofs.unsigned ofs)]
  | .Abasedscaled scale id ofs => node "basedscaled" [zi scale, pos id, zi (Ptrofs.unsigned ofs)]
  | .Ainstack ofs => node "instack" [zi (Ptrofs.unsigned ofs)]

def operation : Op.operation → Sexp
  | .Omove => a "move"
  | .Ointconst n => node "intconst" [zi (Wrd.unsigned n)]
  | .Olongconst n => node "longconst" [zi (Wrd.unsigned n)]
  | .Ofloatconst n => node "floatconst" [zi (Wrd.unsigned (Float.to_bits n))]
  | .Osingleconst n => node "singleconst" [zi (Wrd.unsigned (Float32.to_bits n))]
  | .Oindirectsymbol id => node "indirectsymbol" [pos id]
  | .Ocast8signed => a "cast8signed" | .Ocast8unsigned => a "cast8unsigned"
  | .Ocast16signed => a "cast16signed" | .Ocast16unsigned => a "cast16unsigned"
  | .Oneg => a "neg" | .Osub => a "sub" | .Omul => a "mul"
  | .Omulimm n => node "mulimm" [zi (Wrd.unsigned n)]
  | .Omulhs => a "mulhs" | .Omulhu => a "mulhu"
  | .Odiv => a "div" | .Odivu => a "divu" | .Omod => a "mod" | .Omodu => a "modu"
  | .Oand => a "and" | .Oandimm n => node "andimm" [zi (Wrd.unsigned n)]
  | .Oor => a "or" | .Oorimm n => node "orimm" [zi (Wrd.unsigned n)]
  | .Oxor => a "xor" | .Oxorimm n => node "xorimm" [zi (Wrd.unsigned n)]
  | .Onot => a "not" | .Oshl => a "shl"
  | .Oshlimm n => node "shlimm" [zi (Wrd.unsigned n)]
  | .Oshr => a "shr" | .Oshrimm n => node "shrimm" [zi (Wrd.unsigned n)]
  | .Oshrximm n => node "shrximm" [zi (Wrd.unsigned n)]
  | .Oshru => a "shru" | .Oshruimm n => node "shruimm" [zi (Wrd.unsigned n)]
  | .Ororimm n => node "rorimm" [zi (Wrd.unsigned n)]
  | .Oshldimm n => node "shldimm" [zi (Wrd.unsigned n)]
  | .Olea addr => node "lea" [addressing addr]
  | .Omakelong => a "makelong" | .Olowlong => a "lowlong" | .Ohighlong => a "highlong"
  | .Ocast32signed => a "cast32signed" | .Ocast32unsigned => a "cast32unsigned"
  | .Onegl => a "negl" | .Oaddlimm n => node "addlimm" [zi (Wrd.unsigned n)]
  | .Osubl => a "subl" | .Omull => a "mull"
  | .Omullimm n => node "mullimm" [zi (Wrd.unsigned n)]
  | .Omullhs => a "mullhs" | .Omullhu => a "mullhu"
  | .Odivl => a "divl" | .Odivlu => a "divlu" | .Omodl => a "modl" | .Omodlu => a "modlu"
  | .Oandl => a "andl" | .Oandlimm n => node "andlimm" [zi (Wrd.unsigned n)]
  | .Oorl => a "orl" | .Oorlimm n => node "orlimm" [zi (Wrd.unsigned n)]
  | .Oxorl => a "xorl" | .Oxorlimm n => node "xorlimm" [zi (Wrd.unsigned n)]
  | .Onotl => a "notl" | .Oshll => a "shll"
  | .Oshllimm n => node "shllimm" [zi (Wrd.unsigned n)]
  | .Oshrl => a "shrl" | .Oshrlimm n => node "shrlimm" [zi (Wrd.unsigned n)]
  | .Oshrxlimm n => node "shrxlimm" [zi (Wrd.unsigned n)]
  | .Oshrlu => a "shrlu" | .Oshrluimm n => node "shrluimm" [zi (Wrd.unsigned n)]
  | .Ororlimm n => node "rorlimm" [zi (Wrd.unsigned n)]
  | .Oleal addr => node "leal" [addressing addr]
  | .Onegf => a "negf" | .Oabsf => a "absf" | .Oaddf => a "addf"
  | .Osubf => a "subf" | .Omulf => a "mulf" | .Odivf => a "divf"
  | .Omaxf => a "maxf" | .Ominf => a "minf"
  | .Onegfs => a "negfs" | .Oabsfs => a "absfs" | .Oaddfs => a "addfs"
  | .Osubfs => a "subfs" | .Omulfs => a "mulfs" | .Odivfs => a "divfs"
  | .Osingleoffloat => a "singleoffloat" | .Ofloatofsingle => a "floatofsingle"
  | .Ointoffloat => a "intoffloat" | .Ofloatofint => a "floatofint"
  | .Ointofsingle => a "intofsingle" | .Osingleofint => a "singleofint"
  | .Olongoffloat => a "longoffloat" | .Ofloatoflong => a "floatoflong"
  | .Olongofsingle => a "longofsingle" | .Osingleoflong => a "singleoflong"
  | .Ocmp c => node "cmp" [condition c]
  | .Osel c ty => node "sel" [condition c, Dump.typ ty]

partial def builtinArg (f : α → Sexp) : AST.builtin_arg α → Sexp
  | .BA x => node "ba" [f x]
  | .BA_int n => node "ba_int" [zi (Wrd.unsigned n)]
  | .BA_long n => node "ba_long" [zi (Wrd.unsigned n)]
  | .BA_float n => node "ba_float" [zi (Wrd.unsigned (Float.to_bits n))]
  | .BA_single n => node "ba_single" [zi (Wrd.unsigned (Float32.to_bits n))]
  | .BA_loadstack c ofs => node "ba_loadstack" [Dump.chunk c, zi (Ptrofs.unsigned ofs)]
  | .BA_addrstack ofs => node "ba_addrstack" [zi (Ptrofs.unsigned ofs)]
  | .BA_loadglobal c id ofs => node "ba_loadglobal" [Dump.chunk c, pos id, zi (Ptrofs.unsigned ofs)]
  | .BA_addrglobal id ofs => node "ba_addrglobal" [pos id, zi (Ptrofs.unsigned ofs)]
  | .BA_splitlong hi lo => node "ba_splitlong" [builtinArg f hi, builtinArg f lo]
  | .BA_addptr left right => node "ba_addptr" [builtinArg f left, builtinArg f right]

partial def builtinRes (f : α → Sexp) : AST.builtin_res α → Sexp
  | .BR x => node "br" [f x]
  | .BR_none => a "br_none"
  | .BR_splitlong hi lo => node "br_splitlong" [builtinRes f hi, builtinRes f lo]

end CompCert.X86_64OpDump

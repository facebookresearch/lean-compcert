import CompCert.lean.exec.Load
import CompCert.x86.Op

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Decoder paired with `tools/ExportSexpOpX86.ml`. -/

namespace CompCert.X86_64OpLoad

open Sexp Load
private abbrev M := Except String

def decComparison (e : Sexp) : M Comparison := do
  match ← expectAtom e with
  | "eq" => return .Ceq | "ne" => return .Cne | "lt" => return .Clt
  | "le" => return .Cle | "gt" => return .Cgt | "ge" => return .Cge
  | tag => .error s!"unknown comparison '{tag}'"

private def nthI32 (xs : Array Sexp) (n : Nat) : M I32 := do
  return Wrd.repr 32 (← toInt (← nth xs n))

private def nthI64 (xs : Array Sexp) (n : Nat) : M I64 := do
  return Wrd.repr 64 (← toInt (← nth xs n))

def decCondition (e : Sexp) : M Op.condition := do
  let xs := args e
  match ← head e with
  | "comp" => return .Ccomp (← decComparison (← nth xs 0))
  | "compu" => return .Ccompu (← decComparison (← nth xs 0))
  | "compimm" => return .Ccompimm (← decComparison (← nth xs 0)) (← nthI32 xs 1)
  | "compuimm" => return .Ccompuimm (← decComparison (← nth xs 0)) (← nthI32 xs 1)
  | "compl" => return .Ccompl (← decComparison (← nth xs 0))
  | "complu" => return .Ccomplu (← decComparison (← nth xs 0))
  | "complimm" => return .Ccomplimm (← decComparison (← nth xs 0)) (← nthI64 xs 1)
  | "compluimm" => return .Ccompluimm (← decComparison (← nth xs 0)) (← nthI64 xs 1)
  | "compf" => return .Ccompf (← decComparison (← nth xs 0))
  | "notcompf" => return .Cnotcompf (← decComparison (← nth xs 0))
  | "compfs" => return .Ccompfs (← decComparison (← nth xs 0))
  | "notcompfs" => return .Cnotcompfs (← decComparison (← nth xs 0))
  | "maskzero" => return .Cmaskzero (← nthI32 xs 0)
  | "masknotzero" => return .Cmasknotzero (← nthI32 xs 0)
  | tag => .error s!"unknown x86-64 condition '{tag}'"

def decAddressing (e : Sexp) : M Op.addressing := do
  let xs := args e
  match ← head e with
  | "indexed" => return .Aindexed (← toInt (← nth xs 0))
  | "indexed2" => return .Aindexed2 (← toInt (← nth xs 0))
  | "scaled" => return .Ascaled (← toInt (← nth xs 0)) (← toInt (← nth xs 1))
  | "indexed2scaled" =>
      return .Aindexed2scaled (← toInt (← nth xs 0)) (← toInt (← nth xs 1))
  | "global" => return .Aglobal (← decPos (← nth xs 0)) (Ptrofs.repr (← toInt (← nth xs 1)))
  | "based" => return .Abased (← decPos (← nth xs 0)) (Ptrofs.repr (← toInt (← nth xs 1)))
  | "basedscaled" => return (.Abasedscaled (← toInt (← nth xs 0))
      (← decPos (← nth xs 1)) (Ptrofs.repr (← toInt (← nth xs 2))))
  | "instack" => return .Ainstack (Ptrofs.repr (← toInt (← nth xs 0)))
  | tag => .error s!"unknown x86-64 addressing '{tag}'"

def decOperation (e : Sexp) : M Op.operation := do
  let xs := args e
  match ← head e with
  | "move" => return .Omove
  | "intconst" => return .Ointconst (← nthI32 xs 0)
  | "longconst" => return .Olongconst (← nthI64 xs 0)
  | "floatconst" => return .Ofloatconst (CFloat.ofBits (← nthI64 xs 0))
  | "singleconst" => return .Osingleconst (CFloat32.ofBits (← nthI32 xs 0))
  | "indirectsymbol" => return .Oindirectsymbol (← decPos (← nth xs 0))
  | "cast8signed" => return .Ocast8signed | "cast8unsigned" => return .Ocast8unsigned
  | "cast16signed" => return .Ocast16signed | "cast16unsigned" => return .Ocast16unsigned
  | "neg" => return .Oneg | "sub" => return .Osub | "mul" => return .Omul
  | "mulimm" => return .Omulimm (← nthI32 xs 0)
  | "mulhs" => return .Omulhs | "mulhu" => return .Omulhu
  | "div" => return .Odiv | "divu" => return .Odivu
  | "mod" => return .Omod | "modu" => return .Omodu
  | "and" => return .Oand | "andimm" => return .Oandimm (← nthI32 xs 0)
  | "or" => return .Oor | "orimm" => return .Oorimm (← nthI32 xs 0)
  | "xor" => return .Oxor | "xorimm" => return .Oxorimm (← nthI32 xs 0)
  | "not" => return .Onot | "shl" => return .Oshl
  | "shlimm" => return .Oshlimm (← nthI32 xs 0)
  | "shr" => return .Oshr | "shrimm" => return .Oshrimm (← nthI32 xs 0)
  | "shrximm" => return .Oshrximm (← nthI32 xs 0)
  | "shru" => return .Oshru | "shruimm" => return .Oshruimm (← nthI32 xs 0)
  | "rorimm" => return .Ororimm (← nthI32 xs 0)
  | "shldimm" => return .Oshldimm (← nthI32 xs 0)
  | "lea" => return .Olea (← decAddressing (← nth xs 0))
  | "makelong" => return .Omakelong | "lowlong" => return .Olowlong
  | "highlong" => return .Ohighlong | "cast32signed" => return .Ocast32signed
  | "cast32unsigned" => return .Ocast32unsigned | "negl" => return .Onegl
  | "addlimm" => return .Oaddlimm (← nthI64 xs 0) | "subl" => return .Osubl
  | "mull" => return .Omull | "mullimm" => return .Omullimm (← nthI64 xs 0)
  | "mullhs" => return .Omullhs | "mullhu" => return .Omullhu
  | "divl" => return .Odivl | "divlu" => return .Odivlu
  | "modl" => return .Omodl | "modlu" => return .Omodlu
  | "andl" => return .Oandl | "andlimm" => return .Oandlimm (← nthI64 xs 0)
  | "orl" => return .Oorl | "orlimm" => return .Oorlimm (← nthI64 xs 0)
  | "xorl" => return .Oxorl | "xorlimm" => return .Oxorlimm (← nthI64 xs 0)
  | "notl" => return .Onotl | "shll" => return .Oshll
  | "shllimm" => return .Oshllimm (← nthI32 xs 0)
  | "shrl" => return .Oshrl | "shrlimm" => return .Oshrlimm (← nthI32 xs 0)
  | "shrxlimm" => return .Oshrxlimm (← nthI32 xs 0)
  | "shrlu" => return .Oshrlu | "shrluimm" => return .Oshrluimm (← nthI32 xs 0)
  | "rorlimm" => return .Ororlimm (← nthI32 xs 0)
  | "leal" => return .Oleal (← decAddressing (← nth xs 0))
  | "negf" => return .Onegf | "absf" => return .Oabsf | "addf" => return .Oaddf
  | "subf" => return .Osubf | "mulf" => return .Omulf | "divf" => return .Odivf
  | "maxf" => return .Omaxf | "minf" => return .Ominf
  | "negfs" => return .Onegfs | "absfs" => return .Oabsfs | "addfs" => return .Oaddfs
  | "subfs" => return .Osubfs | "mulfs" => return .Omulfs | "divfs" => return .Odivfs
  | "singleoffloat" => return .Osingleoffloat | "floatofsingle" => return .Ofloatofsingle
  | "intoffloat" => return .Ointoffloat | "floatofint" => return .Ofloatofint
  | "intofsingle" => return .Ointofsingle | "singleofint" => return .Osingleofint
  | "longoffloat" => return .Olongoffloat | "floatoflong" => return .Ofloatoflong
  | "longofsingle" => return .Olongofsingle | "singleoflong" => return .Osingleoflong
  | "cmp" => return .Ocmp (← decCondition (← nth xs 0))
  | "sel" => return .Osel (← decCondition (← nth xs 0)) (← decTyp (← nth xs 1))
  | tag => .error s!"unknown x86-64 operation '{tag}'"

partial def decBuiltinArg (f : Sexp → M α) (e : Sexp) : M (AST.builtin_arg α) := do
  let xs := args e
  match ← head e with
  | "ba" => return .BA (← f (← nth xs 0))
  | "ba_int" => return .BA_int (← nthI32 xs 0)
  | "ba_long" => return .BA_long (← nthI64 xs 0)
  | "ba_float" => return .BA_float (CFloat.ofBits (← nthI64 xs 0))
  | "ba_single" => return .BA_single (CFloat32.ofBits (← nthI32 xs 0))
  | "ba_loadstack" => return .BA_loadstack (← decChunk (← nth xs 0)) (Ptrofs.repr (← toInt (← nth xs 1)))
  | "ba_addrstack" => return .BA_addrstack (Ptrofs.repr (← toInt (← nth xs 0)))
  | "ba_loadglobal" => return (.BA_loadglobal (← decChunk (← nth xs 0))
      (← decPos (← nth xs 1)) (Ptrofs.repr (← toInt (← nth xs 2))))
  | "ba_addrglobal" => return .BA_addrglobal (← decPos (← nth xs 0)) (Ptrofs.repr (← toInt (← nth xs 1)))
  | "ba_splitlong" => return .BA_splitlong (← decBuiltinArg f (← nth xs 0)) (← decBuiltinArg f (← nth xs 1))
  | "ba_addptr" => return .BA_addptr (← decBuiltinArg f (← nth xs 0)) (← decBuiltinArg f (← nth xs 1))
  | tag => .error s!"unknown builtin argument '{tag}'"

partial def decBuiltinRes (f : Sexp → M α) (e : Sexp) : M (AST.builtin_res α) := do
  let xs := args e
  match ← head e with
  | "br" => return .BR (← f (← nth xs 0))
  | "br_none" => return .BR_none
  | "br_splitlong" => return .BR_splitlong (← decBuiltinRes f (← nth xs 0)) (← decBuiltinRes f (← nth xs 1))
  | tag => .error s!"unknown builtin result '{tag}'"

end CompCert.X86_64OpLoad

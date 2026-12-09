import CompCert.lean.exec.Load
import CompCert.backend.Cminor

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Decoder for the canonical `ExportSexpCminor.ml` format. -/

namespace CompCert.CminorLoad

open Sexp Load
private abbrev M := Except String

def decComparison (e : Sexp) : M Comparison := do
  match ← expectAtom e with
  | "eq" => return .Ceq | "ne" => return .Cne | "lt" => return .Clt
  | "le" => return .Cle | "gt" => return .Cgt | "ge" => return .Cge
  | tag => .error s!"unknown Cminor comparison '{tag}'"

def decUnop (e : Sexp) : M Cminor.unary_operation := do
  match ← expectAtom e with
  | "cast8u" => return .Ocast8unsigned | "cast8s" => return .Ocast8signed
  | "cast16u" => return .Ocast16unsigned | "cast16s" => return .Ocast16signed
  | "negint" => return .Onegint | "notint" => return .Onotint
  | "negf" => return .Onegf | "absf" => return .Oabsf
  | "negfs" => return .Onegfs | "absfs" => return .Oabsfs
  | "singleoffloat" => return .Osingleoffloat | "floatofsingle" => return .Ofloatofsingle
  | "intoffloat" => return .Ointoffloat | "intuoffloat" => return .Ointuoffloat
  | "floatofint" => return .Ofloatofint | "floatofintu" => return .Ofloatofintu
  | "intofsingle" => return .Ointofsingle | "intuofsingle" => return .Ointuofsingle
  | "singleofint" => return .Osingleofint | "singleofintu" => return .Osingleofintu
  | "negl" => return .Onegl | "notl" => return .Onotl
  | "intoflong" => return .Ointoflong | "longofint" => return .Olongofint
  | "longofintu" => return .Olongofintu
  | "longoffloat" => return .Olongoffloat | "longuoffloat" => return .Olonguoffloat
  | "floatoflong" => return .Ofloatoflong | "floatoflongu" => return .Ofloatoflongu
  | "longofsingle" => return .Olongofsingle | "longuofsingle" => return .Olonguofsingle
  | "singleoflong" => return .Osingleoflong | "singleoflongu" => return .Osingleoflongu
  | tag => .error s!"unknown Cminor unary operator '{tag}'"

def decBinop (e : Sexp) : M Cminor.binary_operation := do
  let a := args e
  match ← head e with
  | "add" => return .Oadd | "sub" => return .Osub | "mul" => return .Omul
  | "div" => return .Odiv | "divu" => return .Odivu
  | "mod" => return .Omod | "modu" => return .Omodu
  | "and" => return .Oand | "or" => return .Oor | "xor" => return .Oxor
  | "shl" => return .Oshl | "shr" => return .Oshr | "shru" => return .Oshru
  | "addf" => return .Oaddf | "subf" => return .Osubf
  | "mulf" => return .Omulf | "divf" => return .Odivf
  | "addfs" => return .Oaddfs | "subfs" => return .Osubfs
  | "mulfs" => return .Omulfs | "divfs" => return .Odivfs
  | "addl" => return .Oaddl | "subl" => return .Osubl | "mull" => return .Omull
  | "divl" => return .Odivl | "divlu" => return .Odivlu
  | "modl" => return .Omodl | "modlu" => return .Omodlu
  | "andl" => return .Oandl | "orl" => return .Oorl | "xorl" => return .Oxorl
  | "shll" => return .Oshll | "shrl" => return .Oshrl | "shrlu" => return .Oshrlu
  | "cmp" => return .Ocmp (← decComparison (← nth a 0))
  | "cmpu" => return .Ocmpu (← decComparison (← nth a 0))
  | "cmpf" => return .Ocmpf (← decComparison (← nth a 0))
  | "cmpfs" => return .Ocmpfs (← decComparison (← nth a 0))
  | "cmpl" => return .Ocmpl (← decComparison (← nth a 0))
  | "cmplu" => return .Ocmplu (← decComparison (← nth a 0))
  | tag => .error s!"unknown Cminor binary operator '{tag}'"

def decConstant (e : Sexp) : M Cminor.constant := do
  let a := args e
  match ← head e with
  | "int" => return .Ointconst (Wrd.repr 32 (← toInt (← nth a 0)))
  | "float" => return .Ofloatconst (CFloat.ofBits (Wrd.repr 64 (← toInt (← nth a 0))))
  | "single" => return .Osingleconst (CFloat32.ofBits (Wrd.repr 32 (← toInt (← nth a 0))))
  | "long" => return .Olongconst (Wrd.repr 64 (← toInt (← nth a 0)))
  | "symbol" => return .Oaddrsymbol (← decPos (← nth a 0)) (Ptrofs.repr (← toInt (← nth a 1)))
  | "stack" => return .Oaddrstack (Ptrofs.repr (← toInt (← nth a 0)))
  | tag => .error s!"unknown Cminor constant '{tag}'"

partial def decExpr (e : Sexp) : M Cminor.expr := do
  let a := args e
  match ← head e with
  | "var" => return .Evar (← decPos (← nth a 0))
  | "const" => return .Econst (← decConstant (← nth a 0))
  | "unop" => return .Eunop (← decUnop (← nth a 0)) (← decExpr (← nth a 1))
  | "binop" =>
      let op ← decBinop (← nth a 0)
      let left ← decExpr (← nth a 1)
      return .Ebinop op left (← decExpr (← nth a 2))
  | "load" => return .Eload (← decChunk (← nth a 0)) (← decExpr (← nth a 1))
  | tag => .error s!"unknown Cminor expression '{tag}'"

def decCase (e : Sexp) : M (Int × Nat) := do
  let a ← tagged "case" e
  return (← toInt (← nth a 0), ← toNat (← nth a 1))

partial def decStmt (e : Sexp) : M Cminor.stmt := do
  let a := args e
  match ← head e with
  | "skip" => return .Sskip
  | "assign" => return .Sassign (← decPos (← nth a 0)) (← decExpr (← nth a 1))
  | "store" =>
      let addr ← decExpr (← nth a 1)
      let value ← decExpr (← nth a 2)
      return .Sstore (← decChunk (← nth a 0)) addr value
  | "call" =>
      let dst ← decOption decPos (← nth a 0)
      let sig ← decSignature (← nth a 1)
      let fn ← decExpr (← nth a 2)
      return .Scall dst sig fn (← mapList decExpr (← nth a 3))
  | "tailcall" =>
      let sig ← decSignature (← nth a 0)
      let fn ← decExpr (← nth a 1)
      return .Stailcall sig fn (← mapList decExpr (← nth a 2))
  | "builtin" =>
      let dst ← decOption decPos (← nth a 0)
      let ef ← decExtFun (← nth a 1)
      return .Sbuiltin dst ef (← mapList decExpr (← nth a 2))
  | "seq" => return .Sseq (← decStmt (← nth a 0)) (← decStmt (← nth a 1))
  | "if" =>
      let cond ← decExpr (← nth a 0)
      let yes ← decStmt (← nth a 1)
      return .Sifthenelse cond yes (← decStmt (← nth a 2))
  | "loop" => return .Sloop (← decStmt (← nth a 0))
  | "block" => return .Sblock (← decStmt (← nth a 0))
  | "exit" => return .Sexit (← toNat (← nth a 0))
  | "switch" =>
      let isLong ← toBool (← nth a 0)
      let arg ← decExpr (← nth a 1)
      let cases ← mapList decCase (← nth a 2)
      return .Sswitch isLong arg cases (← toNat (← nth a 3))
  | "return" => return .Sreturn (← decOption decExpr (← nth a 0))
  | "label" => return .Slabel (← decPos (← nth a 0)) (← decStmt (← nth a 1))
  | "goto" => return .Sgoto (← decPos (← nth a 0))
  | tag => .error s!"unknown Cminor statement '{tag}'"

def decFunction (e : Sexp) : M Cminor.function := do
  let a ← tagged "fn" e
  return { fn_sig := ← decSignature (← nth a 0)
           fn_params := ← mapList decPos (← nth a 1)
           fn_vars := ← mapList decPos (← nth a 2)
           fn_stackspace := ← toInt (← nth a 3)
           fn_body := ← decStmt (← nth a 4) }

def decFundef (e : Sexp) : M Cminor.fundef := do
  let a := args e
  match ← head e with
  | "internal" => return .Internal (← decFunction (← nth a 0))
  | "external" => return .External (← decExtFun (← nth a 0))
  | tag => .error s!"unknown Cminor fundef '{tag}'"

def decGlobvar (e : Sexp) : M (AST.globvar Unit) := do
  let a ← tagged "globvar" e
  return { gvar_info := ()
           gvar_init := ← mapList decInitData (← nth a 0)
           gvar_readonly := ← toBool (← nth a 1)
           gvar_volatile := ← toBool (← nth a 2) }

def decGlobdef (e : Sexp) : M (AST.ident × AST.globdef Cminor.fundef Unit) := do
  let a := args e
  match ← head e with
  | "gfun" => return (← decPos (← nth a 0), .Gfun (← decFundef (← nth a 1)))
  | "gvar" => return (← decPos (← nth a 0), .Gvar (← decGlobvar (← nth a 1)))
  | tag => .error s!"unknown Cminor global definition '{tag}'"

def decProgram (e : Sexp) : M Cminor.program := do
  let a ← tagged "cminor" e
  let defs ← mapList decGlobdef (← nth (← tagged "defs" (← nth a 0)) 0)
  let pub ← mapList decPos (← nth (← tagged "public" (← nth a 1)) 0)
  let main ← decPos (← nth (← tagged "main" (← nth a 2)) 0)
  return { prog_defs := defs, prog_public := pub, prog_main := main }

def loadString (text : String) : M Cminor.program := do
  decProgram (← Sexp.parse text)

end CompCert.CminorLoad

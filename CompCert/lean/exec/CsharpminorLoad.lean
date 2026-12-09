import CompCert.lean.exec.CminorLoad
import CompCert.cfrontend.Csharpminor

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Decoder for the canonical `ExportSexpCsharpminor.ml` format. -/

namespace CompCert.CsharpminorLoad

open Sexp Load
private abbrev M := Except String

def decConstant (e : Sexp) : M Csharpminor.constant := do
  let a := args e
  match ← head e with
  | "int" => return .Ointconst (Wrd.repr 32 (← toInt (← nth a 0)))
  | "float" => return .Ofloatconst (CFloat.ofBits (Wrd.repr 64 (← toInt (← nth a 0))))
  | "single" => return .Osingleconst (CFloat32.ofBits (Wrd.repr 32 (← toInt (← nth a 0))))
  | "long" => return .Olongconst (Wrd.repr 64 (← toInt (← nth a 0)))
  | tag => .error s!"unknown Csharpminor constant '{tag}'"

partial def decExpr (e : Sexp) : M Csharpminor.expr := do
  let a := args e
  match ← head e with
  | "var" => return .Evar (← decPos (← nth a 0))
  | "addrof" => return .Eaddrof (← decPos (← nth a 0))
  | "const" => return .Econst (← decConstant (← nth a 0))
  | "unop" => return .Eunop (← CminorLoad.decUnop (← nth a 0)) (← decExpr (← nth a 1))
  | "binop" =>
      let op ← CminorLoad.decBinop (← nth a 0)
      let left ← decExpr (← nth a 1)
      return .Ebinop op left (← decExpr (← nth a 2))
  | "load" => return .Eload (← decChunk (← nth a 0)) (← decExpr (← nth a 1))
  | tag => .error s!"unknown Csharpminor expression '{tag}'"

mutual

partial def decStmt (e : Sexp) : M Csharpminor.stmt := do
  let a := args e
  match ← head e with
  | "skip" => return .Sskip
  | "set" => return .Sset (← decPos (← nth a 0)) (← decExpr (← nth a 1))
  | "store" =>
      let addr ← decExpr (← nth a 1)
      let value ← decExpr (← nth a 2)
      return .Sstore (← decChunk (← nth a 0)) addr value
  | "call" =>
      let dst ← decOption decPos (← nth a 0)
      let sg ← decSignature (← nth a 1)
      let fn ← decExpr (← nth a 2)
      return .Scall dst sg fn (← mapList decExpr (← nth a 3))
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
      return .Sswitch isLong arg (← decLblStmt (← nth a 2))
  | "return" => return .Sreturn (← decOption decExpr (← nth a 0))
  | "label" => return .Slabel (← decPos (← nth a 0)) (← decStmt (← nth a 1))
  | "goto" => return .Sgoto (← decPos (← nth a 0))
  | tag => .error s!"unknown Csharpminor statement '{tag}'"

partial def decLblStmt (e : Sexp) : M Csharpminor.lbl_stmt := do
  let a := args e
  match ← head e with
  | "nil" => return .LSnil
  | "cons" =>
      let key ← decOption toInt (← nth a 0)
      let body ← decStmt (← nth a 1)
      return .LScons key body (← decLblStmt (← nth a 2))
  | tag => .error s!"unknown Csharpminor labeled statement '{tag}'"

end

def decVar (e : Sexp) : M (AST.ident × Int) := do
  let a ← tagged "var" e
  return (← decPos (← nth a 0), ← toInt (← nth a 1))

def decFunction (e : Sexp) : M Csharpminor.function := do
  let a ← tagged "fn" e
  return { fn_sig := ← decSignature (← nth a 0)
           fn_params := ← mapList decPos (← nth a 1)
           fn_vars := ← mapList decVar (← nth a 2)
           fn_temps := ← mapList decPos (← nth a 3)
           fn_body := ← decStmt (← nth a 4) }

def decFundef (e : Sexp) : M Csharpminor.fundef := do
  let a := args e
  match ← head e with
  | "internal" => return .Internal (← decFunction (← nth a 0))
  | "external" => return .External (← decExtFun (← nth a 0))
  | tag => .error s!"unknown Csharpminor fundef '{tag}'"

def decGlobvar (e : Sexp) : M (AST.globvar Unit) := CminorLoad.decGlobvar e

def decGlobdef (e : Sexp) : M (AST.ident × AST.globdef Csharpminor.fundef Unit) := do
  let a := args e
  match ← head e with
  | "gfun" => return (← decPos (← nth a 0), .Gfun (← decFundef (← nth a 1)))
  | "gvar" => return (← decPos (← nth a 0), .Gvar (← decGlobvar (← nth a 1)))
  | tag => .error s!"unknown Csharpminor global definition '{tag}'"

def decProgram (e : Sexp) : M Csharpminor.program := do
  let a ← tagged "csharpminor" e
  let defs ← mapList decGlobdef (← nth (← tagged "defs" (← nth a 0)) 0)
  let pub ← mapList decPos (← nth (← tagged "public" (← nth a 1)) 0)
  let main ← decPos (← nth (← tagged "main" (← nth a 2)) 0)
  return { prog_defs := defs, prog_public := pub, prog_main := main }

def loadString (text : String) : M Csharpminor.program := do
  decProgram (← Sexp.parse text)

end CompCert.CsharpminorLoad

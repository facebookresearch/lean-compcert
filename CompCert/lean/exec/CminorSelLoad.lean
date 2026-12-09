import CompCert.lean.exec.X86_64OpLoad
import CompCert.lean.exec.CminorLoad
import CompCert.backend.CminorSel

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Decoder for the canonical CminorSel format. -/

namespace CompCert.CminorSelLoad

open Sexp Load CminorSel
private abbrev M := Except String
private abbrev SelExpr := CminorSel.expr
private abbrev SelExprList := CminorSel.exprlist
private abbrev SelCondExpr := CminorSel.condexpr
private abbrev SelExitExpr := CminorSel.exitexpr
private abbrev SelStmt := CminorSel.stmt
private abbrev SelFunction := CminorSel.function
private abbrev SelFundef := CminorSel.fundef
private abbrev SelProgram := CminorSel.program

private def exprListOfList : List SelExpr → SelExprList :=
  List.foldr Econs .Enil

mutual
  partial def decExpr (e : Sexp) : M SelExpr := do
    let xs := args e
    match ← head e with
    | "var" => return .Evar (← decPos (← nth xs 0))
    | "op" => return (.Eop (← X86_64OpLoad.decOperation (← nth xs 0))
        (← decExprList (← nth xs 1)))
    | "load" => return (.Eload (← decChunk (← nth xs 0))
        (← X86_64OpLoad.decAddressing (← nth xs 1)) (← decExprList (← nth xs 2)))
    | "condition" => return (.Econdition (← decCondExpr (← nth xs 0))
        (← decExpr (← nth xs 1)) (← decExpr (← nth xs 2)))
    | "let" => return .Elet (← decExpr (← nth xs 0)) (← decExpr (← nth xs 1))
    | "letvar" => return .Eletvar (← toNat (← nth xs 0))
    | "builtin" => return .Ebuiltin (← decExtFun (← nth xs 0)) (← decExprList (← nth xs 1))
    | "external" => return (.Eexternal (← decPos (← nth xs 0))
        (← decSignature (← nth xs 1)) (← decExprList (← nth xs 2)))
    | t => .error s!"unknown CminorSel expression '{t}'"

  partial def decExprList (e : Sexp) : M SelExprList := do
    return exprListOfList (← mapList decExpr e)

  partial def decCondExpr (e : Sexp) : M SelCondExpr := do
    let xs := args e
    match ← head e with
    | "cond" => return (.CEcond (← X86_64OpLoad.decCondition (← nth xs 0))
        (← decExprList (← nth xs 1)))
    | "condif" => return (.CEcondition (← decCondExpr (← nth xs 0))
        (← decCondExpr (← nth xs 1)) (← decCondExpr (← nth xs 2)))
    | "condlet" => return (.CElet (← decExpr (← nth xs 0))
        (← decCondExpr (← nth xs 1)))
    | t => .error s!"unknown CminorSel condition '{t}'"
end

partial def decExitExpr (e : Sexp) : M SelExitExpr := do
  let xs := args e
  match ← head e with
  | "exit" => return .XEexit (← toNat (← nth xs 0))
  | "jumptable" => return (.XEjumptable (← decExpr (← nth xs 0))
      (← mapList toNat (← nth xs 1)))
  | "exitif" => return (.XEcondition (← decCondExpr (← nth xs 0))
      (← decExitExpr (← nth xs 1)) (← decExitExpr (← nth xs 2)))
  | "exitlet" => return (.XElet (← decExpr (← nth xs 0))
      (← decExitExpr (← nth xs 1)))
  | t => .error s!"unknown CminorSel exit expression '{t}'"

def decExprOrSymbol (e : Sexp) : M (Sum SelExpr AST.ident) := do
  let xs := args e
  match ← head e with
  | "expr" => return .inl (← decExpr (← nth xs 0))
  | "symbol" => return .inr (← decPos (← nth xs 0))
  | t => .error s!"unknown CminorSel call target '{t}'"

partial def decStmt (e : Sexp) : M SelStmt := do
  let xs := args e
  match ← head e with
  | "skip" => return .Sskip
  | "assign" => return .Sassign (← decPos (← nth xs 0)) (← decExpr (← nth xs 1))
  | "store" => return (.Sstore (← decChunk (← nth xs 0))
      (← X86_64OpLoad.decAddressing (← nth xs 1)) (← decExprList (← nth xs 2))
      (← decExpr (← nth xs 3)))
  | "call" => return (.Scall (← decOption decPos (← nth xs 0))
      (← decSignature (← nth xs 1)) (← decExprOrSymbol (← nth xs 2))
      (← decExprList (← nth xs 3)))
  | "tailcall" => return (.Stailcall (← decSignature (← nth xs 0))
      (← decExprOrSymbol (← nth xs 1)) (← decExprList (← nth xs 2)))
  | "builtin" => return (.Sbuiltin
      (← X86_64OpLoad.decBuiltinRes decPos (← nth xs 0))
      (← decExtFun (← nth xs 1))
      (← mapList (X86_64OpLoad.decBuiltinArg decExpr) (← nth xs 2)))
  | "seq" => return .Sseq (← decStmt (← nth xs 0)) (← decStmt (← nth xs 1))
  | "if" => return (.Sifthenelse (← decCondExpr (← nth xs 0))
      (← decStmt (← nth xs 1)) (← decStmt (← nth xs 2)))
  | "loop" => return .Sloop (← decStmt (← nth xs 0))
  | "block" => return .Sblock (← decStmt (← nth xs 0))
  | "exit" => return .Sexit (← toNat (← nth xs 0))
  | "switch" => return .Sswitch (← decExitExpr (← nth xs 0))
  | "return" => return .Sreturn (← decOption decExpr (← nth xs 0))
  | "label" => return .Slabel (← decPos (← nth xs 0)) (← decStmt (← nth xs 1))
  | "goto" => return .Sgoto (← decPos (← nth xs 0))
  | t => .error s!"unknown CminorSel statement '{t}'"

def decFunction (e : Sexp) : M SelFunction := do
  let xs ← tagged "fn" e
  return { fn_sig := ← decSignature (← nth xs 0)
           fn_params := ← mapList decPos (← nth xs 1)
           fn_vars := ← mapList decPos (← nth xs 2)
           fn_stackspace := ← toInt (← nth xs 3)
           fn_body := ← decStmt (← nth xs 4) }

def decFundef (e : Sexp) : M SelFundef := do
  let xs := args e
  match ← head e with
  | "internal" => return .Internal (← decFunction (← nth xs 0))
  | "external" => return .External (← decExtFun (← nth xs 0))
  | t => .error s!"unknown CminorSel fundef '{t}'"

def decGlobdef (e : Sexp) : M (AST.ident × AST.globdef SelFundef Unit) := do
  let xs := args e
  match ← head e with
  | "gfun" => return (← decPos (← nth xs 0), .Gfun (← decFundef (← nth xs 1)))
  | "gvar" => return (← decPos (← nth xs 0), .Gvar (← CminorLoad.decGlobvar (← nth xs 1)))
  | t => .error s!"unknown CminorSel global definition '{t}'"

def decProgram (e : Sexp) : M SelProgram := do
  let xs ← tagged "cminorsel" e
  let defs ← mapList decGlobdef (← nth (← tagged "defs" (← nth xs 0)) 0)
  let pubs ← mapList decPos (← nth (← tagged "public" (← nth xs 1)) 0)
  let main ← decPos (← nth (← tagged "main" (← nth xs 2)) 0)
  return { prog_defs := defs, prog_public := pubs, prog_main := main }

def loadString (text : String) : M SelProgram := do decProgram (← Sexp.parse text)

end CompCert.CminorSelLoad

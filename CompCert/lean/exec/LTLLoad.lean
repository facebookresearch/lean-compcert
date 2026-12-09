import CompCert.lean.exec.LinearLoad
import CompCert.lean.exec.CminorLoad
import CompCert.backend.LTL

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Decoder for the canonical x86-64 `LTL` s-expression format. -/

namespace CompCert.LTLLoad

open Sexp Load
private abbrev M := Except String

def decInstruction (e : Sexp) : M LTL.instruction := do
  let xs := args e
  match ← head e with
  | "op" => return (.Lop (← X86_64OpLoad.decOperation (← nth xs 0))
      (← mapList LinearLoad.decMReg (← nth xs 1)) (← LinearLoad.decMReg (← nth xs 2)))
  | "load" => return (.Lload (← decChunk (← nth xs 0))
      (← X86_64OpLoad.decAddressing (← nth xs 1))
      (← mapList LinearLoad.decMReg (← nth xs 2)) (← LinearLoad.decMReg (← nth xs 3)))
  | "getstack" => return (.Lgetstack (← LinearLoad.decSlot (← nth xs 0))
      (← toInt (← nth xs 1)) (← decTyp (← nth xs 2)) (← LinearLoad.decMReg (← nth xs 3)))
  | "setstack" => return (.Lsetstack (← LinearLoad.decMReg (← nth xs 0))
      (← LinearLoad.decSlot (← nth xs 1)) (← toInt (← nth xs 2)) (← decTyp (← nth xs 3)))
  | "store" => return (.Lstore (← decChunk (← nth xs 0))
      (← X86_64OpLoad.decAddressing (← nth xs 1))
      (← mapList LinearLoad.decMReg (← nth xs 2)) (← LinearLoad.decMReg (← nth xs 3)))
  | "call" => return (.Lcall (← decSignature (← nth xs 0))
      (← LinearLoad.decRegOrSymbol (← nth xs 1)))
  | "tailcall" => return (.Ltailcall (← decSignature (← nth xs 0))
      (← LinearLoad.decRegOrSymbol (← nth xs 1)))
  | "builtin" => return (.Lbuiltin (← decExtFun (← nth xs 0))
      (← mapList (X86_64OpLoad.decBuiltinArg LinearLoad.decLoc) (← nth xs 1))
      (← X86_64OpLoad.decBuiltinRes LinearLoad.decMReg (← nth xs 2)))
  | "branch" => return (.Lbranch (← decPos (← nth xs 0)))
  | "cond" => return (.Lcond (← X86_64OpLoad.decCondition (← nth xs 0))
      (← mapList LinearLoad.decMReg (← nth xs 1)) (← decPos (← nth xs 2))
      (← decPos (← nth xs 3)))
  | "jumptable" => return (.Ljumptable (← LinearLoad.decMReg (← nth xs 0))
      (← mapList decPos (← nth xs 1)))
  | "return" => return .Lreturn
  | tag => .error s!"unknown LTL instruction '{tag}'"

def decBlockEntry (e : Sexp) : M (LTL.node × LTL.bblock) := do
  let xs ← tagged "block" e
  return (← decPos (← nth xs 0), ← mapList decInstruction (← nth xs 1))

def decCode (e : Sexp) : M LTL.code := do
  let entries ← mapList decBlockEntry e
  return entries.foldl (fun code entry => code.set entry.1 entry.2) Maps.PTree.empty

def decFunction (e : Sexp) : M LTL.function := do
  let xs ← tagged "fn" e
  return { fn_sig := ← decSignature (← nth xs 0)
           fn_stacksize := ← toInt (← nth xs 1)
           fn_code := ← decCode (← nth xs 2)
           fn_entrypoint := ← decPos (← nth xs 3) }

def decFundef (e : Sexp) : M LTL.fundef := do
  let xs := args e
  match ← head e with
  | "internal" => return .Internal (← decFunction (← nth xs 0))
  | "external" => return .External (← decExtFun (← nth xs 0))
  | tag => .error s!"unknown LTL fundef '{tag}'"

def decGlobdef (e : Sexp) : M (AST.ident × AST.globdef LTL.fundef Unit) := do
  let xs := args e
  match ← head e with
  | "gfun" => return (← decPos (← nth xs 0), .Gfun (← decFundef (← nth xs 1)))
  | "gvar" => return (← decPos (← nth xs 0), .Gvar (← CminorLoad.decGlobvar (← nth xs 1)))
  | tag => .error s!"unknown LTL global definition '{tag}'"

def decProgram (e : Sexp) : M LTL.program := do
  let xs ← tagged "ltl" e
  let defs ← mapList decGlobdef (← nth (← tagged "defs" (← nth xs 0)) 0)
  let pubs ← mapList decPos (← nth (← tagged "public" (← nth xs 1)) 0)
  let main ← decPos (← nth (← tagged "main" (← nth xs 2)) 0)
  return { prog_defs := defs, prog_public := pubs, prog_main := main }

def loadString (text : String) : M LTL.program := do decProgram (← Sexp.parse text)

end CompCert.LTLLoad

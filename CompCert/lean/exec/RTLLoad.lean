import CompCert.lean.exec.X86_64OpLoad
import CompCert.lean.exec.CminorLoad
import CompCert.backend.RTL

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Decoder for the canonical post-RTLgen `RTL` format. -/

namespace CompCert.RTLLoad

open Sexp Load
private abbrev M := Except String

def decRegOrSymbol (e : Sexp) : M (Sum Registers.reg AST.ident) := do
  let xs := args e
  match ← head e with
  | "reg" => return .inl (← decPos (← nth xs 0))
  | "symbol" => return .inr (← decPos (← nth xs 0))
  | t => .error s!"unknown RTL call target '{t}'"

def decInstruction (e : Sexp) : M RTL.instruction := do
  let xs := args e
  match ← head e with
  | "nop" => return .Inop (← decPos (← nth xs 0))
  | "op" => return (.Iop (← X86_64OpLoad.decOperation (← nth xs 0))
      (← mapList decPos (← nth xs 1)) (← decPos (← nth xs 2))
      (← decPos (← nth xs 3)))
  | "load" => return (.Iload (← decChunk (← nth xs 0))
      (← X86_64OpLoad.decAddressing (← nth xs 1))
      (← mapList decPos (← nth xs 2)) (← decPos (← nth xs 3))
      (← decPos (← nth xs 4)))
  | "store" => return (.Istore (← decChunk (← nth xs 0))
      (← X86_64OpLoad.decAddressing (← nth xs 1))
      (← mapList decPos (← nth xs 2)) (← decPos (← nth xs 3))
      (← decPos (← nth xs 4)))
  | "call" => return (.Icall (← decSignature (← nth xs 0))
      (← decRegOrSymbol (← nth xs 1)) (← mapList decPos (← nth xs 2))
      (← decPos (← nth xs 3)) (← decPos (← nth xs 4)))
  | "tailcall" => return (.Itailcall (← decSignature (← nth xs 0))
      (← decRegOrSymbol (← nth xs 1)) (← mapList decPos (← nth xs 2)))
  | "builtin" => return (.Ibuiltin (← decExtFun (← nth xs 0))
      (← mapList (X86_64OpLoad.decBuiltinArg decPos) (← nth xs 1))
      (← X86_64OpLoad.decBuiltinRes decPos (← nth xs 2))
      (← decPos (← nth xs 3)))
  | "cond" => return (.Icond (← X86_64OpLoad.decCondition (← nth xs 0))
      (← mapList decPos (← nth xs 1)) (← decPos (← nth xs 2))
      (← decPos (← nth xs 3)))
  | "jumptable" => return (.Ijumptable (← decPos (← nth xs 0))
      (← mapList decPos (← nth xs 1)))
  | "return" => return .Ireturn (← decOption decPos (← nth xs 0))
  | t => .error s!"unknown RTL instruction '{t}'"

def decCodeEntry (e : Sexp) : M (positive × RTL.instruction) := do
  let xs ← tagged "instruction" e
  return (← decPos (← nth xs 0), ← decInstruction (← nth xs 1))

def decCode (e : Sexp) : M RTL.code := do
  let entries ← mapList decCodeEntry e
  return entries.foldl (fun code entry => code.set entry.1 entry.2) Maps.PTree.empty

def decFunction (e : Sexp) : M RTL.function := do
  let xs ← tagged "fn" e
  return { fn_sig := ← decSignature (← nth xs 0)
           fn_params := ← mapList decPos (← nth xs 1)
           fn_stacksize := ← toInt (← nth xs 2)
           fn_code := ← decCode (← nth xs 3)
           fn_entrypoint := ← decPos (← nth xs 4) }

def decFundef (e : Sexp) : M RTL.fundef := do
  let xs := args e
  match ← head e with
  | "internal" => return .Internal (← decFunction (← nth xs 0))
  | "external" => return .External (← decExtFun (← nth xs 0))
  | t => .error s!"unknown RTL fundef '{t}'"

def decGlobdef (e : Sexp) : M (AST.ident × AST.globdef RTL.fundef Unit) := do
  let xs := args e
  match ← head e with
  | "gfun" => return (← decPos (← nth xs 0), .Gfun (← decFundef (← nth xs 1)))
  | "gvar" => return (← decPos (← nth xs 0), .Gvar (← CminorLoad.decGlobvar (← nth xs 1)))
  | t => .error s!"unknown RTL global definition '{t}'"

def decProgram (e : Sexp) : M RTL.program := do
  let xs ← tagged "rtl" e
  let defs ← mapList decGlobdef (← nth (← tagged "defs" (← nth xs 0)) 0)
  let pubs ← mapList decPos (← nth (← tagged "public" (← nth xs 1)) 0)
  let main ← decPos (← nth (← tagged "main" (← nth xs 2)) 0)
  return { prog_defs := defs, prog_public := pubs, prog_main := main }

def loadString (text : String) : M RTL.program := do decProgram (← Sexp.parse text)

end CompCert.RTLLoad

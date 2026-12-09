import CompCert.lean.exec.X86_64OpLoad
import CompCert.lean.exec.CminorLoad
import CompCert.backend.Linear

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Decoder for the canonical x86-64 `Linear` s-expression format. -/

namespace CompCert.LinearLoad

open Sexp Load
private abbrev M := Except String

def decMReg (e : Sexp) : M Machregs.mreg := do
  let n ← toNat e
  match Machregs.all_mregs.find? (fun r => Machregs.IndexedMreg.index r == n) with
  | some r => return r
  | none => .error s!"invalid x86 machine-register index {n}"

def decSlot (e : Sexp) : M Locations.slot :=
  match e with
  | .atom "local" => return .Local
  | .atom "incoming" => return .Incoming
  | .atom "outgoing" => return .Outgoing
  | _ => .error "invalid Linear stack slot"

def decLoc (e : Sexp) : M Locations.loc := do
  let xs := args e
  match ← head e with
  | "reg" => return .R (← decMReg (← nth xs 0))
  | "stack" => return (.S (← decSlot (← nth xs 0)) (← toInt (← nth xs 1))
      (← decTyp (← nth xs 2)))
  | t => .error s!"unknown Linear location '{t}'"

def decRegOrSymbol (e : Sexp) : M (Sum Machregs.mreg AST.ident) := do
  let xs := args e
  match ← head e with
  | "reg" => return .inl (← decMReg (← nth xs 0))
  | "symbol" => return .inr (← decPos (← nth xs 0))
  | t => .error s!"unknown Linear call target '{t}'"

def decInstruction (e : Sexp) : M Linear.instruction := do
  let xs := args e
  match ← head e with
  | "getstack" => return (.Lgetstack (← decSlot (← nth xs 0))
      (← toInt (← nth xs 1)) (← decTyp (← nth xs 2)) (← decMReg (← nth xs 3)))
  | "setstack" => return (.Lsetstack (← decMReg (← nth xs 0))
      (← decSlot (← nth xs 1)) (← toInt (← nth xs 2)) (← decTyp (← nth xs 3)))
  | "op" => return (.Lop (← X86_64OpLoad.decOperation (← nth xs 0))
      (← mapList decMReg (← nth xs 1)) (← decMReg (← nth xs 2)))
  | "load" => return (.Lload (← decChunk (← nth xs 0))
      (← X86_64OpLoad.decAddressing (← nth xs 1))
      (← mapList decMReg (← nth xs 2)) (← decMReg (← nth xs 3)))
  | "store" => return (.Lstore (← decChunk (← nth xs 0))
      (← X86_64OpLoad.decAddressing (← nth xs 1))
      (← mapList decMReg (← nth xs 2)) (← decMReg (← nth xs 3)))
  | "call" => return (.Lcall (← decSignature (← nth xs 0))
      (← decRegOrSymbol (← nth xs 1)))
  | "tailcall" => return (.Ltailcall (← decSignature (← nth xs 0))
      (← decRegOrSymbol (← nth xs 1)))
  | "builtin" => return (.Lbuiltin (← decExtFun (← nth xs 0))
      (← mapList (X86_64OpLoad.decBuiltinArg decLoc) (← nth xs 1))
      (← X86_64OpLoad.decBuiltinRes decMReg (← nth xs 2)))
  | "label" => return .Llabel (← decPos (← nth xs 0))
  | "goto" => return .Lgoto (← decPos (← nth xs 0))
  | "cond" => return (.Lcond (← X86_64OpLoad.decCondition (← nth xs 0))
      (← mapList decMReg (← nth xs 1)) (← decPos (← nth xs 2)))
  | "jumptable" => return (.Ljumptable (← decMReg (← nth xs 0))
      (← mapList decPos (← nth xs 1)))
  | "return" => return .Lreturn
  | t => .error s!"unknown Linear instruction '{t}'"

def decFunction (e : Sexp) : M Linear.function := do
  let xs ← tagged "fn" e
  return { fn_sig := ← decSignature (← nth xs 0)
           fn_stacksize := ← toInt (← nth xs 1)
           fn_code := ← mapList decInstruction (← nth xs 2) }

def decFundef (e : Sexp) : M Linear.fundef := do
  let xs := args e
  match ← head e with
  | "internal" => return .Internal (← decFunction (← nth xs 0))
  | "external" => return .External (← decExtFun (← nth xs 0))
  | t => .error s!"unknown Linear fundef '{t}'"

def decGlobdef (e : Sexp) : M (AST.ident × AST.globdef Linear.fundef Unit) := do
  let xs := args e
  match ← head e with
  | "gfun" => return (← decPos (← nth xs 0), .Gfun (← decFundef (← nth xs 1)))
  | "gvar" => return (← decPos (← nth xs 0), .Gvar (← CminorLoad.decGlobvar (← nth xs 1)))
  | t => .error s!"unknown Linear global definition '{t}'"

def decProgram (e : Sexp) : M Linear.program := do
  let xs ← tagged "linear" e
  let defs ← mapList decGlobdef (← nth (← tagged "defs" (← nth xs 0)) 0)
  let pubs ← mapList decPos (← nth (← tagged "public" (← nth xs 1)) 0)
  let main ← decPos (← nth (← tagged "main" (← nth xs 2)) 0)
  return { prog_defs := defs, prog_public := pubs, prog_main := main }

def loadString (text : String) : M Linear.program := do decProgram (← Sexp.parse text)

end CompCert.LinearLoad

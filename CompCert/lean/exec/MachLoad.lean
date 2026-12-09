import CompCert.lean.exec.LinearLoad
import CompCert.lean.exec.CminorLoad
import CompCert.backend.Mach

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Decoder for the canonical x86-64 `Mach` s-expression format. -/

namespace CompCert.MachLoad

open Sexp Load
private abbrev M := Except String

def decInstruction (e : Sexp) : M Mach.instruction := do
  let xs := args e
  match ← head e with
  | "getstack" => return (.Mgetstack (Ptrofs.repr (← toInt (← nth xs 0)))
      (← decTyp (← nth xs 1)) (← LinearLoad.decMReg (← nth xs 2)))
  | "setstack" => return (.Msetstack (← LinearLoad.decMReg (← nth xs 0))
      (Ptrofs.repr (← toInt (← nth xs 1))) (← decTyp (← nth xs 2)))
  | "getparam" => return (.Mgetparam (Ptrofs.repr (← toInt (← nth xs 0)))
      (← decTyp (← nth xs 1)) (← LinearLoad.decMReg (← nth xs 2)))
  | "op" => return (.Mop (← X86_64OpLoad.decOperation (← nth xs 0))
      (← mapList LinearLoad.decMReg (← nth xs 1)) (← LinearLoad.decMReg (← nth xs 2)))
  | "load" => return (.Mload (← decChunk (← nth xs 0))
      (← X86_64OpLoad.decAddressing (← nth xs 1))
      (← mapList LinearLoad.decMReg (← nth xs 2)) (← LinearLoad.decMReg (← nth xs 3)))
  | "store" => return (.Mstore (← decChunk (← nth xs 0))
      (← X86_64OpLoad.decAddressing (← nth xs 1))
      (← mapList LinearLoad.decMReg (← nth xs 2)) (← LinearLoad.decMReg (← nth xs 3)))
  | "call" => return (.Mcall (← decSignature (← nth xs 0))
      (← LinearLoad.decRegOrSymbol (← nth xs 1)))
  | "tailcall" => return (.Mtailcall (← decSignature (← nth xs 0))
      (← LinearLoad.decRegOrSymbol (← nth xs 1)))
  | "builtin" => return (.Mbuiltin (← decExtFun (← nth xs 0))
      (← mapList (X86_64OpLoad.decBuiltinArg LinearLoad.decMReg) (← nth xs 1))
      (← X86_64OpLoad.decBuiltinRes LinearLoad.decMReg (← nth xs 2)))
  | "label" => return (.Mlabel (← decPos (← nth xs 0)))
  | "goto" => return (.Mgoto (← decPos (← nth xs 0)))
  | "cond" => return (.Mcond (← X86_64OpLoad.decCondition (← nth xs 0))
      (← mapList LinearLoad.decMReg (← nth xs 1)) (← decPos (← nth xs 2)))
  | "jumptable" => return (.Mjumptable (← LinearLoad.decMReg (← nth xs 0))
      (← mapList decPos (← nth xs 1)))
  | "return" => return .Mreturn
  | tag => .error s!"unknown Mach instruction '{tag}'"

def decFunction (e : Sexp) : M Mach.function := do
  let xs ← tagged "fn" e
  return { fn_sig := ← decSignature (← nth xs 0)
           fn_code := ← mapList decInstruction (← nth xs 1)
           fn_stacksize := ← toInt (← nth xs 2)
           fn_link_ofs := Ptrofs.repr (← toInt (← nth xs 3))
           fn_retaddr_ofs := Ptrofs.repr (← toInt (← nth xs 4)) }

def decFundef (e : Sexp) : M Mach.fundef := do
  let xs := args e
  match ← head e with
  | "internal" => return .Internal (← decFunction (← nth xs 0))
  | "external" => return .External (← decExtFun (← nth xs 0))
  | tag => .error s!"unknown Mach fundef '{tag}'"

def decGlobdef (e : Sexp) : M (AST.ident × AST.globdef Mach.fundef Unit) := do
  let xs := args e
  match ← head e with
  | "gfun" => return (← decPos (← nth xs 0), .Gfun (← decFundef (← nth xs 1)))
  | "gvar" => return (← decPos (← nth xs 0), .Gvar (← CminorLoad.decGlobvar (← nth xs 1)))
  | tag => .error s!"unknown Mach global definition '{tag}'"

def decProgram (e : Sexp) : M Mach.program := do
  let xs ← tagged "mach" e
  let defs ← mapList decGlobdef (← nth (← tagged "defs" (← nth xs 0)) 0)
  let pubs ← mapList decPos (← nth (← tagged "public" (← nth xs 1)) 0)
  let main ← decPos (← nth (← tagged "main" (← nth xs 2)) 0)
  return { prog_defs := defs, prog_public := pubs, prog_main := main }

def loadString (text : String) : M Mach.program := do decProgram (← Sexp.parse text)

end CompCert.MachLoad

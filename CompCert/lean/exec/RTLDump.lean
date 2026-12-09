import CompCert.lean.exec.X86_64OpDump
import CompCert.lean.exec.CminorDump
import CompCert.lean.exec.RTLLoad

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Canonical encoder for the post-RTLgen `RTL` AST. -/

namespace CompCert.RTLDump

open Dump

def regOrSymbol : Sum Registers.reg AST.ident → Sexp
  | .inl r => node "reg" [pos r]
  | .inr id => node "symbol" [pos id]

def instruction : RTL.instruction → Sexp
  | .Inop succ => node "nop" [pos succ]
  | .Iop op args dest succ =>
      node "op" [X86_64OpDump.operation op, lst (args.map pos), pos dest, pos succ]
  | .Iload chunk addr args dest succ =>
      node "load" [Dump.chunk chunk, X86_64OpDump.addressing addr,
        lst (args.map pos), pos dest, pos succ]
  | .Istore chunk addr args src succ =>
      node "store" [Dump.chunk chunk, X86_64OpDump.addressing addr,
        lst (args.map pos), pos src, pos succ]
  | .Icall sg fn args dest succ =>
      node "call" [Dump.signature sg, regOrSymbol fn, lst (args.map pos), pos dest, pos succ]
  | .Itailcall sg fn args =>
      node "tailcall" [Dump.signature sg, regOrSymbol fn, lst (args.map pos)]
  | .Ibuiltin ef args dest succ =>
      node "builtin" [Dump.extFun ef, lst (args.map (X86_64OpDump.builtinArg pos)),
        X86_64OpDump.builtinRes pos dest, pos succ]
  | .Icond cond args yes no =>
      node "cond" [X86_64OpDump.condition cond, lst (args.map pos), pos yes, pos no]
  | .Ijumptable arg table => node "jumptable" [pos arg, lst (table.map pos)]
  | .Ireturn arg => node "return" [opt pos arg]

def codeEntry (entry : positive × RTL.instruction) : Sexp :=
  node "instruction" [pos entry.1, instruction entry.2]

def func (f : RTL.function) : Sexp :=
  node "fn" [Dump.signature f.fn_sig, lst (f.fn_params.map pos), zi f.fn_stacksize,
    lst ((Maps.PTree.elements f.fn_code).map codeEntry), pos f.fn_entrypoint]

def fundef : RTL.fundef → Sexp
  | .Internal f => node "internal" [func f]
  | .External ef => node "external" [Dump.extFun ef]

def globdef : AST.ident × AST.globdef RTL.fundef Unit → Sexp
  | (id, .Gfun f) => node "gfun" [pos id, fundef f]
  | (id, .Gvar v) => node "gvar" [pos id, CminorDump.globvar v]

def program (p : RTL.program) : Sexp :=
  node "rtl"
    [node "defs" [lst (p.prog_defs.map globdef)],
     node "public" [lst (p.prog_public.map pos)], node "main" [pos p.prog_main]]

def roundTrip (text : String) : Except String Unit := do
  let parsed ← Sexp.parse text
  let decoded ← RTLLoad.decProgram parsed
  let expected := Dump.render parsed
  let actual := Dump.render (program decoded)
  if expected == actual then return () else .error (Dump.firstDifference expected actual)

end CompCert.RTLDump

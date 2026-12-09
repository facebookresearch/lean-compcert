import CompCert.lean.exec.LinearDump
import CompCert.lean.exec.MachLoad

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Canonical encoder for CompCert's x86-64 `Mach` AST. -/

namespace CompCert.MachDump

open Dump

def instruction : Mach.instruction → Sexp
  | .Mgetstack ofs ty dst => node "getstack"
      [zi (Ptrofs.unsigned ofs), Dump.typ ty, LinearDump.mreg dst]
  | .Msetstack src ofs ty => node "setstack"
      [LinearDump.mreg src, zi (Ptrofs.unsigned ofs), Dump.typ ty]
  | .Mgetparam ofs ty dst => node "getparam"
      [zi (Ptrofs.unsigned ofs), Dump.typ ty, LinearDump.mreg dst]
  | .Mop op args dst => node "op"
      [X86_64OpDump.operation op, lst (args.map LinearDump.mreg), LinearDump.mreg dst]
  | .Mload chunk addr args dst => node "load"
      [Dump.chunk chunk, X86_64OpDump.addressing addr,
       lst (args.map LinearDump.mreg), LinearDump.mreg dst]
  | .Mstore chunk addr args src => node "store"
      [Dump.chunk chunk, X86_64OpDump.addressing addr,
       lst (args.map LinearDump.mreg), LinearDump.mreg src]
  | .Mcall sig fn => node "call" [Dump.signature sig, LinearDump.regOrSymbol fn]
  | .Mtailcall sig fn => node "tailcall" [Dump.signature sig, LinearDump.regOrSymbol fn]
  | .Mbuiltin ef args dst => node "builtin"
      [Dump.extFun ef, lst (args.map (X86_64OpDump.builtinArg LinearDump.mreg)),
       X86_64OpDump.builtinRes LinearDump.mreg dst]
  | .Mlabel label => node "label" [pos label]
  | .Mgoto label => node "goto" [pos label]
  | .Mcond cond args label => node "cond"
      [X86_64OpDump.condition cond, lst (args.map LinearDump.mreg), pos label]
  | .Mjumptable arg table => node "jumptable" [LinearDump.mreg arg, lst (table.map pos)]
  | .Mreturn => a "return"

def func (f : Mach.function) : Sexp := node "fn"
  [Dump.signature f.fn_sig, lst (f.fn_code.map instruction), zi f.fn_stacksize,
   zi (Ptrofs.unsigned f.fn_link_ofs), zi (Ptrofs.unsigned f.fn_retaddr_ofs)]

def fundef : Mach.fundef → Sexp
  | .Internal f => node "internal" [func f]
  | .External ef => node "external" [Dump.extFun ef]

def globdef : AST.ident × AST.globdef Mach.fundef Unit → Sexp
  | (id, .Gfun f) => node "gfun" [pos id, fundef f]
  | (id, .Gvar v) => node "gvar" [pos id, CminorDump.globvar v]

def program (p : Mach.program) : Sexp := node "mach"
  [node "defs" [lst (p.prog_defs.map globdef)],
   node "public" [lst (p.prog_public.map pos)], node "main" [pos p.prog_main]]

def roundTrip (text : String) : Except String Unit := do
  let parsed ← Sexp.parse text
  let decoded ← MachLoad.decProgram parsed
  let expected := Dump.render parsed
  let actual := Dump.render (program decoded)
  if expected == actual then return () else .error (Dump.firstDifference expected actual)

end CompCert.MachDump

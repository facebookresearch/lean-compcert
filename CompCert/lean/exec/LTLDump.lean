import CompCert.lean.exec.LinearDump
import CompCert.lean.exec.LTLLoad

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Canonical encoder for the x86-64 `LTL` AST. -/

namespace CompCert.LTLDump

open Dump

def instruction : LTL.instruction → Sexp
  | .Lop op args dst =>
      node "op" [X86_64OpDump.operation op, lst (args.map LinearDump.mreg), LinearDump.mreg dst]
  | .Lload chunk addr args dst => node "load" [Dump.chunk chunk,
      X86_64OpDump.addressing addr, lst (args.map LinearDump.mreg), LinearDump.mreg dst]
  | .Lgetstack slot ofs ty dst => node "getstack"
      [LinearDump.slot slot, zi ofs, Dump.typ ty, LinearDump.mreg dst]
  | .Lsetstack src slot ofs ty => node "setstack"
      [LinearDump.mreg src, LinearDump.slot slot, zi ofs, Dump.typ ty]
  | .Lstore chunk addr args src => node "store" [Dump.chunk chunk,
      X86_64OpDump.addressing addr, lst (args.map LinearDump.mreg), LinearDump.mreg src]
  | .Lcall sig fn => node "call" [Dump.signature sig, LinearDump.regOrSymbol fn]
  | .Ltailcall sig fn => node "tailcall" [Dump.signature sig, LinearDump.regOrSymbol fn]
  | .Lbuiltin ef args res => node "builtin" [Dump.extFun ef,
      lst (args.map (X86_64OpDump.builtinArg LinearDump.loc)),
      X86_64OpDump.builtinRes LinearDump.mreg res]
  | .Lbranch label => node "branch" [pos label]
  | .Lcond cond args yes no => node "cond"
      [X86_64OpDump.condition cond, lst (args.map LinearDump.mreg), pos yes, pos no]
  | .Ljumptable arg table => node "jumptable" [LinearDump.mreg arg, lst (table.map pos)]
  | .Lreturn => a "return"

def blockEntry (entry : LTL.node × LTL.bblock) : Sexp :=
  node "block" [pos entry.1, lst (entry.2.map instruction)]

def func (f : LTL.function) : Sexp := node "fn"
  [Dump.signature f.fn_sig, zi f.fn_stacksize,
   lst ((Maps.PTree.elements f.fn_code).map blockEntry), pos f.fn_entrypoint]

def fundef : LTL.fundef → Sexp
  | .Internal f => node "internal" [func f]
  | .External ef => node "external" [Dump.extFun ef]

def globdef : AST.ident × AST.globdef LTL.fundef Unit → Sexp
  | (id, .Gfun f) => node "gfun" [pos id, fundef f]
  | (id, .Gvar v) => node "gvar" [pos id, CminorDump.globvar v]

def program (p : LTL.program) : Sexp := node "ltl"
  [node "defs" [lst (p.prog_defs.map globdef)],
   node "public" [lst (p.prog_public.map pos)], node "main" [pos p.prog_main]]

def roundTrip (text : String) : Except String Unit := do
  let parsed ← Sexp.parse text
  let decoded ← LTLLoad.decProgram parsed
  let expected := Dump.render parsed
  let actual := Dump.render (program decoded)
  if expected == actual then return () else .error (Dump.firstDifference expected actual)

end CompCert.LTLDump

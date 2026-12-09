import CompCert.lean.exec.X86_64OpDump
import CompCert.lean.exec.CminorDump
import CompCert.backend.Linear

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Canonical s-expression encoder for CompCert's x86-64 `Linear` AST. -/

namespace CompCert.LinearDump

open Dump

def mreg (r : Machregs.mreg) : Sexp := pos (Machregs.IndexedMreg.index r)

def slot : Locations.slot → Sexp
  | .Local => a "local"
  | .Incoming => a "incoming"
  | .Outgoing => a "outgoing"

def loc : Locations.loc → Sexp
  | .R r => node "reg" [mreg r]
  | .S sl ofs ty => node "stack" [slot sl, zi ofs, Dump.typ ty]

def regOrSymbol : Sum Machregs.mreg AST.ident → Sexp
  | .inl r => node "reg" [mreg r]
  | .inr id => node "symbol" [pos id]

def instruction : Linear.instruction → Sexp
  | .Lgetstack sl ofs ty dst =>
      node "getstack" [slot sl, zi ofs, Dump.typ ty, mreg dst]
  | .Lsetstack src sl ofs ty =>
      node "setstack" [mreg src, slot sl, zi ofs, Dump.typ ty]
  | .Lop op args dst =>
      node "op" [X86_64OpDump.operation op, lst (args.map mreg), mreg dst]
  | .Lload chunk addr args dst =>
      node "load" [Dump.chunk chunk, X86_64OpDump.addressing addr,
        lst (args.map mreg), mreg dst]
  | .Lstore chunk addr args src =>
      node "store" [Dump.chunk chunk, X86_64OpDump.addressing addr,
        lst (args.map mreg), mreg src]
  | .Lcall sg fn => node "call" [Dump.signature sg, regOrSymbol fn]
  | .Ltailcall sg fn => node "tailcall" [Dump.signature sg, regOrSymbol fn]
  | .Lbuiltin ef args dst =>
      node "builtin" [Dump.extFun ef, lst (args.map (X86_64OpDump.builtinArg loc)),
        X86_64OpDump.builtinRes mreg dst]
  | .Llabel label => node "label" [pos label]
  | .Lgoto label => node "goto" [pos label]
  | .Lcond cond args label =>
      node "cond" [X86_64OpDump.condition cond, lst (args.map mreg), pos label]
  | .Ljumptable arg table => node "jumptable" [mreg arg, lst (table.map pos)]
  | .Lreturn => a "return"

def func (f : Linear.function) : Sexp :=
  node "fn" [Dump.signature f.fn_sig, zi f.fn_stacksize,
    lst (f.fn_code.map instruction)]

def fundef : Linear.fundef → Sexp
  | .Internal f => node "internal" [func f]
  | .External ef => node "external" [Dump.extFun ef]

def globdef : AST.ident × AST.globdef Linear.fundef Unit → Sexp
  | (id, .Gfun f) => node "gfun" [pos id, fundef f]
  | (id, .Gvar v) => node "gvar" [pos id, CminorDump.globvar v]

def program (p : Linear.program) : Sexp :=
  node "linear"
    [node "defs" [lst (p.prog_defs.map globdef)],
     node "public" [lst (p.prog_public.map pos)], node "main" [pos p.prog_main]]

end CompCert.LinearDump

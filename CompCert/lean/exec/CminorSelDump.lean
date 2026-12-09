import CompCert.lean.exec.X86_64OpDump
import CompCert.lean.exec.CminorDump
import CompCert.lean.exec.CminorSelLoad
import CompCert.backend.CminorSel

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Canonical encoder for the post-Selection `CminorSel` AST. -/

namespace CompCert.CminorSelDump

open Dump CminorSel

private abbrev SelExpr := CminorSel.expr
private abbrev SelExprList := CminorSel.exprlist
private abbrev SelCondExpr := CminorSel.condexpr
private abbrev SelExitExpr := CminorSel.exitexpr
private abbrev SelStmt := CminorSel.stmt
private abbrev SelFunction := CminorSel.function
private abbrev SelFundef := CminorSel.fundef
private abbrev SelProgram := CminorSel.program

mutual
  partial def expr : SelExpr → Sexp
    | .Evar id => node "var" [pos id]
    | .Eop op args => node "op" [X86_64OpDump.operation op, exprList args]
    | .Eload chunk addr args =>
        node "load" [Dump.chunk chunk, X86_64OpDump.addressing addr, exprList args]
    | .Econdition cond yes no => node "condition" [condExpr cond, expr yes, expr no]
    | .Elet value body => node "let" [expr value, expr body]
    | .Eletvar index => node "letvar" [nat index]
    | .Ebuiltin ef args => node "builtin" [Dump.extFun ef, exprList args]
    | .Eexternal id sg args => node "external" [pos id, Dump.signature sg, exprList args]

  partial def exprList : SelExprList → Sexp
    | .Enil => lst []
    | .Econs head tail =>
        let rec elems : SelExprList → List Sexp
          | .Enil => []
          | .Econs h t => expr h :: elems t
        lst (expr head :: elems tail)

  partial def condExpr : SelCondExpr → Sexp
    | .CEcond cond args => node "cond" [X86_64OpDump.condition cond, exprList args]
    | .CEcondition cond yes no => node "condif" [condExpr cond, condExpr yes, condExpr no]
    | .CElet value body => node "condlet" [expr value, condExpr body]
end

partial def exitExpr : SelExitExpr → Sexp
  | .XEexit n => node "exit" [nat n]
  | .XEjumptable arg table => node "jumptable" [expr arg, lst (table.map nat)]
  | .XEcondition cond yes no => node "exitif" [condExpr cond, exitExpr yes, exitExpr no]
  | .XElet value body => node "exitlet" [expr value, exitExpr body]

def exprOrSymbol : Sum SelExpr AST.ident → Sexp
  | .inl e => node "expr" [expr e]
  | .inr id => node "symbol" [pos id]

partial def stmt : SelStmt → Sexp
  | .Sskip => a "skip"
  | .Sassign id rhs => node "assign" [pos id, expr rhs]
  | .Sstore chunk addr args rhs =>
      node "store" [Dump.chunk chunk, X86_64OpDump.addressing addr, exprList args, expr rhs]
  | .Scall dst sg fn args =>
      node "call" [opt pos dst, Dump.signature sg, exprOrSymbol fn, exprList args]
  | .Stailcall sg fn args => node "tailcall" [Dump.signature sg, exprOrSymbol fn, exprList args]
  | .Sbuiltin dst ef args =>
      node "builtin" [X86_64OpDump.builtinRes pos dst, Dump.extFun ef,
        lst (args.map (X86_64OpDump.builtinArg expr))]
  | .Sseq first second => node "seq" [stmt first, stmt second]
  | .Sifthenelse cond yes no => node "if" [condExpr cond, stmt yes, stmt no]
  | .Sloop body => node "loop" [stmt body]
  | .Sblock body => node "block" [stmt body]
  | .Sexit n => node "exit" [nat n]
  | .Sswitch arg => node "switch" [exitExpr arg]
  | .Sreturn arg => node "return" [opt expr arg]
  | .Slabel label body => node "label" [pos label, stmt body]
  | .Sgoto label => node "goto" [pos label]

def func (f : SelFunction) : Sexp :=
  node "fn" [Dump.signature f.fn_sig, lst (f.fn_params.map pos), lst (f.fn_vars.map pos),
    zi f.fn_stackspace, stmt f.fn_body]

def fundef : SelFundef → Sexp
  | .Internal f => node "internal" [func f]
  | .External ef => node "external" [Dump.extFun ef]

def globdef : AST.ident × AST.globdef SelFundef Unit → Sexp
  | (id, .Gfun f) => node "gfun" [pos id, fundef f]
  | (id, .Gvar v) => node "gvar" [pos id, CminorDump.globvar v]

def program (p : SelProgram) : Sexp :=
  node "cminorsel"
    [node "defs" [lst (p.prog_defs.map globdef)],
     node "public" [lst (p.prog_public.map pos)], node "main" [pos p.prog_main]]

def roundTrip (text : String) : Except String Unit := do
  let parsed ← Sexp.parse text
  let decoded ← CminorSelLoad.decProgram parsed
  let expected := Dump.render parsed
  let actual := Dump.render (program decoded)
  if expected == actual then return () else .error (Dump.firstDifference expected actual)

end CompCert.CminorSelDump

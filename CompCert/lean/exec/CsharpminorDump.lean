import CompCert.lean.exec.CsharpminorLoad
import CompCert.lean.exec.CminorDump

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Canonical encoder mirroring `tools/ExportSexpCsharpminor.ml`. -/

namespace CompCert.CsharpminorDump

open Dump

def constant : Csharpminor.constant → Sexp
  | .Ointconst n => node "int" [zi (Wrd.unsigned n)]
  | .Ofloatconst n => node "float" [zi (Wrd.unsigned (Float.to_bits n))]
  | .Osingleconst n => node "single" [zi (Wrd.unsigned (Float32.to_bits n))]
  | .Olongconst n => node "long" [zi (Wrd.unsigned n)]

partial def expr : Csharpminor.expr → Sexp
  | .Evar id => node "var" [pos id]
  | .Eaddrof id => node "addrof" [pos id]
  | .Econst c => node "const" [constant c]
  | .Eunop op e => node "unop" [CminorDump.unop op, expr e]
  | .Ebinop op left right => node "binop" [CminorDump.binop op, expr left, expr right]
  | .Eload chunk addr => node "load" [Dump.chunk chunk, expr addr]

mutual

partial def stmt : Csharpminor.stmt → Sexp
  | .Sskip => a "skip"
  | .Sset id rhs => node "set" [pos id, expr rhs]
  | .Sstore chunk addr rhs => node "store" [Dump.chunk chunk, expr addr, expr rhs]
  | .Scall dst sg fn args => node "call" [opt pos dst, signature sg, expr fn, lst (args.map expr)]
  | .Sbuiltin dst ef args => node "builtin" [opt pos dst, extFun ef, lst (args.map expr)]
  | .Sseq first second => node "seq" [stmt first, stmt second]
  | .Sifthenelse cond yes no => node "if" [expr cond, stmt yes, stmt no]
  | .Sloop body => node "loop" [stmt body]
  | .Sblock body => node "block" [stmt body]
  | .Sexit n => node "exit" [nat n]
  | .Sswitch isLong arg cases => node "switch" [bl isLong, expr arg, lblStmt cases]
  | .Sreturn arg => node "return" [opt expr arg]
  | .Slabel label body => node "label" [pos label, stmt body]
  | .Sgoto label => node "goto" [pos label]

partial def lblStmt : Csharpminor.lbl_stmt → Sexp
  | .LSnil => a "nil"
  | .LScons key body rest => node "cons" [opt zi key, stmt body, lblStmt rest]

end

def varDecl (entry : AST.ident × Int) : Sexp := node "var" [pos entry.1, zi entry.2]

def func (f : Csharpminor.function) : Sexp :=
  node "fn" [signature f.fn_sig, lst (f.fn_params.map pos), lst (f.fn_vars.map varDecl),
    lst (f.fn_temps.map pos), stmt f.fn_body]

def fundef : Csharpminor.fundef → Sexp
  | .Internal f => node "internal" [func f]
  | .External ef => node "external" [extFun ef]

def globvar (v : AST.globvar Unit) : Sexp := CminorDump.globvar v

def globdef : AST.ident × AST.globdef Csharpminor.fundef Unit → Sexp
  | (id, .Gfun f) => node "gfun" [pos id, fundef f]
  | (id, .Gvar v) => node "gvar" [pos id, globvar v]

def programCore (p : Csharpminor.program) : List Sexp :=
  [node "defs" [lst (p.prog_defs.map globdef)], node "public" [lst (p.prog_public.map pos)],
    node "main" [pos p.prog_main]]

def program (p : Csharpminor.program) : Sexp := node "csharpminor" (programCore p)

def roundTrip (text : String) : Except String Unit := do
  let parsed ← Sexp.parse text
  let decoded ← CsharpminorLoad.decProgram parsed
  let expected := Dump.render parsed
  let actual := Dump.render (program decoded)
  if expected == actual then return () else .error (Dump.firstDifference expected actual)

end CompCert.CsharpminorDump

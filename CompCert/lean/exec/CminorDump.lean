import CompCert.lean.exec.CminorLoad
import CompCert.lean.exec.Dump

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Canonical encoder mirroring `tools/ExportSexpCminor.ml`. -/

namespace CompCert.CminorDump

open Dump

def comparison : Comparison → Sexp
  | .Ceq => a "eq" | .Cne => a "ne" | .Clt => a "lt"
  | .Cle => a "le" | .Cgt => a "gt" | .Cge => a "ge"

def unop : Cminor.unary_operation → Sexp
  | .Ocast8unsigned => a "cast8u" | .Ocast8signed => a "cast8s"
  | .Ocast16unsigned => a "cast16u" | .Ocast16signed => a "cast16s"
  | .Onegint => a "negint" | .Onotint => a "notint"
  | .Onegf => a "negf" | .Oabsf => a "absf" | .Onegfs => a "negfs" | .Oabsfs => a "absfs"
  | .Osingleoffloat => a "singleoffloat" | .Ofloatofsingle => a "floatofsingle"
  | .Ointoffloat => a "intoffloat" | .Ointuoffloat => a "intuoffloat"
  | .Ofloatofint => a "floatofint" | .Ofloatofintu => a "floatofintu"
  | .Ointofsingle => a "intofsingle" | .Ointuofsingle => a "intuofsingle"
  | .Osingleofint => a "singleofint" | .Osingleofintu => a "singleofintu"
  | .Onegl => a "negl" | .Onotl => a "notl" | .Ointoflong => a "intoflong"
  | .Olongofint => a "longofint" | .Olongofintu => a "longofintu"
  | .Olongoffloat => a "longoffloat" | .Olonguoffloat => a "longuoffloat"
  | .Ofloatoflong => a "floatoflong" | .Ofloatoflongu => a "floatoflongu"
  | .Olongofsingle => a "longofsingle" | .Olonguofsingle => a "longuofsingle"
  | .Osingleoflong => a "singleoflong" | .Osingleoflongu => a "singleoflongu"

def binop : Cminor.binary_operation → Sexp
  | .Oadd => a "add" | .Osub => a "sub" | .Omul => a "mul"
  | .Odiv => a "div" | .Odivu => a "divu" | .Omod => a "mod" | .Omodu => a "modu"
  | .Oand => a "and" | .Oor => a "or" | .Oxor => a "xor"
  | .Oshl => a "shl" | .Oshr => a "shr" | .Oshru => a "shru"
  | .Oaddf => a "addf" | .Osubf => a "subf" | .Omulf => a "mulf" | .Odivf => a "divf"
  | .Oaddfs => a "addfs" | .Osubfs => a "subfs" | .Omulfs => a "mulfs" | .Odivfs => a "divfs"
  | .Oaddl => a "addl" | .Osubl => a "subl" | .Omull => a "mull"
  | .Odivl => a "divl" | .Odivlu => a "divlu" | .Omodl => a "modl" | .Omodlu => a "modlu"
  | .Oandl => a "andl" | .Oorl => a "orl" | .Oxorl => a "xorl"
  | .Oshll => a "shll" | .Oshrl => a "shrl" | .Oshrlu => a "shrlu"
  | .Ocmp c => node "cmp" [comparison c] | .Ocmpu c => node "cmpu" [comparison c]
  | .Ocmpf c => node "cmpf" [comparison c] | .Ocmpfs c => node "cmpfs" [comparison c]
  | .Ocmpl c => node "cmpl" [comparison c] | .Ocmplu c => node "cmplu" [comparison c]

def constant : Cminor.constant → Sexp
  | .Ointconst n => node "int" [zi (Wrd.unsigned n)]
  | .Ofloatconst n => node "float" [zi (Wrd.unsigned (Float.to_bits n))]
  | .Osingleconst n => node "single" [zi (Wrd.unsigned (Float32.to_bits n))]
  | .Olongconst n => node "long" [zi (Wrd.unsigned n)]
  | .Oaddrsymbol id ofs => node "symbol" [pos id, zi (Ptrofs.unsigned ofs)]
  | .Oaddrstack ofs => node "stack" [zi (Ptrofs.unsigned ofs)]

partial def expr : Cminor.expr → Sexp
  | .Evar id => node "var" [pos id]
  | .Econst c => node "const" [constant c]
  | .Eunop op e => node "unop" [unop op, expr e]
  | .Ebinop op left right => node "binop" [binop op, expr left, expr right]
  | .Eload chunk addr => node "load" [Dump.chunk chunk, expr addr]

def switchCase (entry : Int × Nat) : Sexp := node "case" [zi entry.1, nat entry.2]

partial def stmt : Cminor.stmt → Sexp
  | .Sskip => a "skip"
  | .Sassign id rhs => node "assign" [pos id, expr rhs]
  | .Sstore chunk addr rhs => node "store" [Dump.chunk chunk, expr addr, expr rhs]
  | .Scall dst sg fn args => node "call" [opt pos dst, signature sg, expr fn, lst (args.map expr)]
  | .Stailcall sg fn args => node "tailcall" [signature sg, expr fn, lst (args.map expr)]
  | .Sbuiltin dst ef args => node "builtin" [opt pos dst, extFun ef, lst (args.map expr)]
  | .Sseq first second => node "seq" [stmt first, stmt second]
  | .Sifthenelse cond yes no => node "if" [expr cond, stmt yes, stmt no]
  | .Sloop body => node "loop" [stmt body]
  | .Sblock body => node "block" [stmt body]
  | .Sexit n => node "exit" [nat n]
  | .Sswitch isLong arg cases default =>
      node "switch" [bl isLong, expr arg, lst (cases.map switchCase), nat default]
  | .Sreturn arg => node "return" [opt expr arg]
  | .Slabel label body => node "label" [pos label, stmt body]
  | .Sgoto label => node "goto" [pos label]

def func (f : Cminor.function) : Sexp :=
  node "fn" [signature f.fn_sig, lst (f.fn_params.map pos), lst (f.fn_vars.map pos),
    zi f.fn_stackspace, stmt f.fn_body]

def fundef : Cminor.fundef → Sexp
  | .Internal f => node "internal" [func f]
  | .External ef => node "external" [extFun ef]

def globvar (v : AST.globvar Unit) : Sexp :=
  node "globvar" [lst (v.gvar_init.map initData), bl v.gvar_readonly, bl v.gvar_volatile]

def globdef : AST.ident × AST.globdef Cminor.fundef Unit → Sexp
  | (id, .Gfun f) => node "gfun" [pos id, fundef f]
  | (id, .Gvar v) => node "gvar" [pos id, globvar v]

def programCore (p : Cminor.program) : List Sexp :=
  [node "defs" [lst (p.prog_defs.map globdef)], node "public" [lst (p.prog_public.map pos)],
    node "main" [pos p.prog_main]]

def program (p : Cminor.program) : Sexp := node "cminor" (programCore p)

def roundTrip (text : String) : Except String Unit := do
  let parsed ← Sexp.parse text
  let decoded ← CminorLoad.decProgram parsed
  let expected := Dump.render parsed
  let actual := Dump.render (program decoded)
  if expected == actual then return () else .error (Dump.firstDifference expected actual)

end CompCert.CminorDump

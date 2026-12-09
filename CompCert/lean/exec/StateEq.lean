import CompCert.cfrontend.Cexec

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: structural
equality checks on syntax and interpreter states, used by the round trips of the codecs and the
differential tests. Untrusted, outside the theorem. -/

/-!
# Structural equality on syntax and states

`driver/Interp.ml` compares states with `compare_state`, which it needs for two
things: `explore_all`'s map of already-seen states, and `name_of_function` /
`name_of_fundef`, which recover a name by looking a function up in the program.

OCaml gets this for free from its polymorphic `compare`, plus physical equality
`==` for functions and closures.  Lean has neither, so equality is spelled out
here.  Three points where the two differ:

* `name_of_function` uses *physical* equality; we use structural equality, so
  two syntactically identical functions would be confused.  They would print
  the same way anyway, apart from their name.
* `compare_cont` compares the evaluation context of a `Kcall` by applying it to
  the dummy expression `Eval (Vint 0) Tvoid` (`Interp.ml`'s `some_expr`); so do
  we.
* `compare_mem` compares only `mem_contents`, not the permissions -- which are
  a function in both ports and could not be compared anyway.  `compare_state`
  compares `nextblock` first, exactly as here.
-/

namespace CompCert

/-! ## Maps -/

def ptreeBeq {A : Type} [BEq A] : Maps.PTree A → Maps.PTree A → Bool
  | .Leaf, .Leaf => true
  | .Node l1 o1 r1, .Node l2 o2 r2 => o1 == o2 && ptreeBeq l1 l2 && ptreeBeq r1 r2
  | _, _ => false

instance {A : Type} [BEq A] : BEq (Maps.PTree A) := ⟨ptreeBeq⟩
instance {A : Type} [BEq A] : BEq (Maps.PMap A) := ⟨fun m1 m2 => m1.default == m2.default
                                                            && m1.tree == m2.tree⟩

/-! ## Memory -/

def memvalBeq : Memdata.memval → Memdata.memval → Bool
  | .Undef, .Undef => true
  | .Byte b1, .Byte b2 => b1 == b2
  | .Fragment v1 q1 n1, .Fragment v2 q2 n2 => v1 == v2 && q1 == q2 && n1 == n2
  | _, _ => false

instance : BEq Memdata.memval := ⟨memvalBeq⟩

/-- `Interp.ml`'s `compare_mem`. -/
def memBeq (m1 m2 : Mem.mem) : Bool := m1.mem_contents == m2.mem_contents

/-! ## Expressions and statements -/

mutual

def exprBeq : Csyntax.expr → Csyntax.expr → Bool
  | .Eval v1 t1, .Eval v2 t2 => v1 == v2 && t1 == t2
  | .Evar x1 t1, .Evar x2 t2 => x1 == x2 && t1 == t2
  | .Efield l1 f1 t1, .Efield l2 f2 t2 => exprBeq l1 l2 && f1 == f2 && t1 == t2
  | .Evalof l1 t1, .Evalof l2 t2 => exprBeq l1 l2 && t1 == t2
  | .Ederef r1 t1, .Ederef r2 t2 => exprBeq r1 r2 && t1 == t2
  | .Eaddrof l1 t1, .Eaddrof l2 t2 => exprBeq l1 l2 && t1 == t2
  | .Eunop o1 r1 t1, .Eunop o2 r2 t2 => o1 == o2 && exprBeq r1 r2 && t1 == t2
  | .Ebinop o1 a1 b1 t1, .Ebinop o2 a2 b2 t2 =>
      o1 == o2 && exprBeq a1 a2 && exprBeq b1 b2 && t1 == t2
  | .Ecast r1 t1, .Ecast r2 t2 => exprBeq r1 r2 && t1 == t2
  | .Eseqand a1 b1 t1, .Eseqand a2 b2 t2 => exprBeq a1 a2 && exprBeq b1 b2 && t1 == t2
  | .Eseqor a1 b1 t1, .Eseqor a2 b2 t2 => exprBeq a1 a2 && exprBeq b1 b2 && t1 == t2
  | .Econdition a1 b1 c1 t1, .Econdition a2 b2 c2 t2 =>
      exprBeq a1 a2 && exprBeq b1 b2 && exprBeq c1 c2 && t1 == t2
  | .Esizeof u1 t1, .Esizeof u2 t2 => u1 == u2 && t1 == t2
  | .Ealignof u1 t1, .Ealignof u2 t2 => u1 == u2 && t1 == t2
  | .Eassign a1 b1 t1, .Eassign a2 b2 t2 => exprBeq a1 a2 && exprBeq b1 b2 && t1 == t2
  | .Eassignop o1 a1 b1 r1 t1, .Eassignop o2 a2 b2 r2 t2 =>
      o1 == o2 && exprBeq a1 a2 && exprBeq b1 b2 && r1 == r2 && t1 == t2
  | .Epostincr i1 l1 t1, .Epostincr i2 l2 t2 => i1 == i2 && exprBeq l1 l2 && t1 == t2
  | .Ecomma a1 b1 t1, .Ecomma a2 b2 t2 => exprBeq a1 a2 && exprBeq b1 b2 && t1 == t2
  | .Ecall f1 a1 t1, .Ecall f2 a2 t2 => exprBeq f1 f2 && exprlistBeq a1 a2 && t1 == t2
  | .Ebuiltin e1 ta1 a1 t1, .Ebuiltin e2 ta2 a2 t2 =>
      e1 == e2 && Ctypes.type.beqList ta1 ta2 && exprlistBeq a1 a2 && t1 == t2
  | .Eloc b1 o1 bf1 t1, .Eloc b2 o2 bf2 t2 => b1 == b2 && o1 == o2 && bf1 == bf2 && t1 == t2
  | .Eparen r1 c1 t1, .Eparen r2 c2 t2 => exprBeq r1 r2 && c1 == c2 && t1 == t2
  | _, _ => false

def exprlistBeq : Csyntax.exprlist → Csyntax.exprlist → Bool
  | .Enil, .Enil => true
  | .Econs a1 l1, .Econs a2 l2 => exprBeq a1 a2 && exprlistBeq l1 l2
  | _, _ => false

end

instance : BEq Csyntax.expr := ⟨exprBeq⟩
instance : BEq Csyntax.exprlist := ⟨exprlistBeq⟩

mutual

def statementBeq : Csyntax.statement → Csyntax.statement → Bool
  | .Sskip, .Sskip => true
  | .Sdo r1, .Sdo r2 => r1 == r2
  | .Ssequence a1 b1, .Ssequence a2 b2 => statementBeq a1 a2 && statementBeq b1 b2
  | .Sifthenelse r1 a1 b1, .Sifthenelse r2 a2 b2 =>
      r1 == r2 && statementBeq a1 a2 && statementBeq b1 b2
  | .Swhile r1 s1, .Swhile r2 s2 => r1 == r2 && statementBeq s1 s2
  | .Sdowhile r1 s1, .Sdowhile r2 s2 => r1 == r2 && statementBeq s1 s2
  | .Sfor a1 r1 b1 c1, .Sfor a2 r2 b2 c2 =>
      statementBeq a1 a2 && r1 == r2 && statementBeq b1 b2 && statementBeq c1 c2
  | .Sbreak, .Sbreak => true
  | .Scontinue, .Scontinue => true
  | .Sreturn none, .Sreturn none => true
  | .Sreturn (some r1), .Sreturn (some r2) => r1 == r2
  | .Sswitch r1 l1, .Sswitch r2 l2 => r1 == r2 && lblStmtsBeq l1 l2
  | .Slabel l1 s1, .Slabel l2 s2 => l1 == l2 && statementBeq s1 s2
  | .Sgoto l1, .Sgoto l2 => l1 == l2
  | _, _ => false

def lblStmtsBeq : Csyntax.labeled_statements → Csyntax.labeled_statements → Bool
  | .LSnil, .LSnil => true
  | .LScons c1 s1 l1, .LScons c2 s2 l2 => c1 == c2 && statementBeq s1 s2 && lblStmtsBeq l1 l2
  | _, _ => false

end

instance : BEq Csyntax.statement := ⟨statementBeq⟩
instance : BEq Csyntax.labeled_statements := ⟨lblStmtsBeq⟩

/-! ## Functions -/

def functionBeq (f1 f2 : Csyntax.function) : Bool :=
  f1.fn_return == f2.fn_return && f1.fn_callconv == f2.fn_callconv
    && f1.fn_params == f2.fn_params && f1.fn_vars == f2.fn_vars && f1.fn_body == f2.fn_body

instance : BEq Csyntax.function := ⟨functionBeq⟩

def fundefBeq : Csyntax.fundef → Csyntax.fundef → Bool
  | .Internal f1, .Internal f2 => f1 == f2
  | .External e1 a1 r1 c1, .External e2 a2 r2 c2 =>
      e1 == e2 && Ctypes.type.beqList a1 a2 && r1 == r2 && c1 == c2
  | _, _ => false

instance : BEq Csyntax.fundef := ⟨fundefBeq⟩

/-! ## Continuations and states -/

/-- `Interp.ml`'s `some_expr`, the dummy argument a `Kcall` context is applied
    to before comparison. -/
def someExpr : Csyntax.expr := .Eval (.Vint 0) .Tvoid

/-- `Interp.ml`'s `compare_cont`, as an equality. -/
def contBeq : Csem.cont → Csem.cont → Bool
  | .Kstop, .Kstop => true
  | .Kdo k1, .Kdo k2 => contBeq k1 k2
  | .Kseq s1 k1, .Kseq s2 k2 => s1 == s2 && contBeq k1 k2
  | .Kifthenelse a1 b1 k1, .Kifthenelse a2 b2 k2 => a1 == a2 && b1 == b2 && contBeq k1 k2
  | .Kwhile1 r1 s1 k1, .Kwhile1 r2 s2 k2 => r1 == r2 && s1 == s2 && contBeq k1 k2
  | .Kwhile2 r1 s1 k1, .Kwhile2 r2 s2 k2 => r1 == r2 && s1 == s2 && contBeq k1 k2
  | .Kdowhile1 r1 s1 k1, .Kdowhile1 r2 s2 k2 => r1 == r2 && s1 == s2 && contBeq k1 k2
  | .Kdowhile2 r1 s1 k1, .Kdowhile2 r2 s2 k2 => r1 == r2 && s1 == s2 && contBeq k1 k2
  | .Kfor2 e1 s1 b1 k1, .Kfor2 e2 s2 b2 k2 =>
      e1 == e2 && s1 == s2 && b1 == b2 && contBeq k1 k2
  | .Kfor3 e1 s1 b1 k1, .Kfor3 e2 s2 b2 k2 =>
      e1 == e2 && s1 == s2 && b1 == b2 && contBeq k1 k2
  | .Kfor4 e1 s1 b1 k1, .Kfor4 e2 s2 b2 k2 =>
      e1 == e2 && s1 == s2 && b1 == b2 && contBeq k1 k2
  | .Kswitch1 l1 k1, .Kswitch1 l2 k2 => l1 == l2 && contBeq k1 k2
  | .Kswitch2 k1, .Kswitch2 k2 => contBeq k1 k2
  | .Kreturn k1, .Kreturn k2 => contBeq k1 k2
  | .Kcall f1 e1 c1 t1 k1, .Kcall f2 e2 c2 t2 k2 =>
      f1 == f2 && e1 == e2 && c1 someExpr == c2 someExpr && t1 == t2 && contBeq k1 k2
  | _, _ => false

instance : BEq Csem.cont := ⟨contBeq⟩

/-- `Interp.ml`'s `compare_state`, as an equality. -/
def stateBeq : Csem.state → Csem.state → Bool
  | .State f1 s1 k1 e1 m1, .State f2 s2 k2 e2 m2 =>
      m1.nextblock == m2.nextblock && f1 == f2 && s1 == s2 && e1 == e2
        && contBeq k1 k2 && memBeq m1 m2
  | .ExprState f1 r1 k1 e1 m1, .ExprState f2 r2 k2 e2 m2 =>
      m1.nextblock == m2.nextblock && f1 == f2 && r1 == r2 && e1 == e2
        && contBeq k1 k2 && memBeq m1 m2
  | .Callstate fd1 a1 k1 m1, .Callstate fd2 a2 k2 m2 =>
      m1.nextblock == m2.nextblock && fd1 == fd2 && a1 == a2
        && contBeq k1 k2 && memBeq m1 m2
  | .Returnstate v1 k1 m1, .Returnstate v2 k2 m2 =>
      m1.nextblock == m2.nextblock && v1 == v2 && contBeq k1 k2 && memBeq m1 m2
  | .Stuckstate, .Stuckstate => true
  | _, _ => false

instance : BEq Csem.state := ⟨stateBeq⟩

end CompCert

/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, Collège de France and Inria Paris            -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.
import CompCert.lib.Coqlib
import CompCert.lib.Maps
import CompCert.common.Errors
import CompCert.common.AST
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.common.Globalenvs
import CompCert.common.Unityping
import CompCert.common.Determinism
import CompCert.common.Smallstep
import CompCert.backend.Cminor
import CompCert.lean.support.ExtSpecProps

-- Lean port of CompCert 3.17 backend/Cminortyping.v; differences: see docs/mirror/ADAPTATIONS.md

-- Lean: Rocq's `external_call_well_typed` (an axiom consequence) is
-- `Events.external_call_well_typed_props S hS` under the port's hypotheses (lean/support/ExtSpecProps).

namespace CompCert.Cminortyping

-- Rocq: Require Import Coqlib Maps Errors.

-- Rocq: Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

-- Rocq: Require Import Cminor.

-- Rocq: Require Import Unityping.
open CompCert.Coqlib CompCert.Maps CompCert.Errors CompCert.AST CompCert.Integers CompCert.Floats
  CompCert.Values CompCert.Globalenvs CompCert.Events CompCert.Smallstep CompCert.Cminor
  CompCert.Unityping

-- Rocq: Local Open Scope string_scope.

-- Rocq: Local Open Scope error_monad_scope.

/-! # Type inference algorithm -/

def type_constant (c : Cminor.constant) : typ :=
  match c with
  | .Ointconst _ => Tint
  | .Ofloatconst _ => Tfloat
  | .Osingleconst _ => Tsingle
  | .Olongconst _ => Tlong
  | .Oaddrsymbol _ _ => Tptr
  | .Oaddrstack _ => Tptr

def type_unop (op : Cminor.unary_operation) : typ × typ :=
  match op with
  | .Ocast8unsigned | .Ocast8signed | .Ocast16unsigned | .Ocast16signed
  | .Onegint | .Onotint => (Tint, Tint)
  | .Onegf | .Oabsf => (Tfloat, Tfloat)
  | .Onegfs | .Oabsfs => (Tsingle, Tsingle)
  | .Osingleoffloat => (Tfloat, Tsingle)
  | .Ofloatofsingle => (Tsingle, Tfloat)
  | .Ointoffloat | .Ointuoffloat => (Tfloat, Tint)
  | .Ofloatofint | .Ofloatofintu => (Tint, Tfloat)
  | .Ointofsingle | .Ointuofsingle => (Tsingle, Tint)
  | .Osingleofint | .Osingleofintu => (Tint, Tsingle)
  | .Onegl | .Onotl => (Tlong, Tlong)
  | .Ointoflong => (Tlong, Tint)
  | .Olongofint | .Olongofintu => (Tint, Tlong)
  | .Olongoffloat | .Olonguoffloat => (Tfloat, Tlong)
  | .Ofloatoflong | .Ofloatoflongu => (Tlong, Tfloat)
  | .Olongofsingle | .Olonguofsingle => (Tsingle, Tlong)
  | .Osingleoflong | .Osingleoflongu => (Tlong, Tsingle)

/-- Lean: Rocq's `typ * typ * typ` is `(typ * typ) * typ` (Rocq's `*` and tuples associate to the
left), written with explicit parentheses (CONVENTIONS P12). -/
def type_binop (op : Cminor.binary_operation) : (typ × typ) × typ :=
  match op with
  | .Oadd  | .Osub  | .Omul  | .Odiv  | .Odivu  | .Omod  | .Omodu
  | .Oand  | .Oor   | .Oxor  | .Oshl  | .Oshr   | .Oshru => ((Tint, Tint), Tint)
  | .Oaddf | .Osubf | .Omulf | .Odivf  => ((Tfloat, Tfloat), Tfloat)
  | .Oaddfs| .Osubfs| .Omulfs| .Odivfs => ((Tsingle, Tsingle), Tsingle)
  | .Oaddl | .Osubl | .Omull | .Odivl | .Odivlu | .Omodl | .Omodlu
  | .Oandl | .Oorl  | .Oxorl => ((Tlong, Tlong), Tlong)
  | .Oshll | .Oshrl | .Oshrlu => ((Tlong, Tint), Tlong)
  | .Ocmp _ | .Ocmpu _ => ((Tint, Tint), Tint)
  | .Ocmpf _ => ((Tfloat, Tfloat), Tint)
  | .Ocmpfs _ => ((Tsingle, Tsingle), Tint)
  | .Ocmpl _ | .Ocmplu _ => ((Tlong, Tlong), Tint)

-- Rocq: Module RTLtypes <: TYPE_ALGEBRA.
/-! Lean: the module as a namespace, packaged as the `TYPE_ALGEBRA` instance `RTLtypes.instTYPE_ALGEBRA`
at Rocq's `End RTLtypes` (CONVENTIONS §5). -/
namespace RTLtypes

abbrev t := typ

/-- Rocq: `Definition eq := typ_eq.` -/
abbrev eq : ∀ (x y : t), Decidable (x = y) := AST.typ_eq

def default : t := Tint

-- Lean: Rocq's `Module RTLtypes <: TYPE_ALGEBRA` as a structure instance (CONVENTIONS §5).
abbrev instTYPE_ALGEBRA : Unityping.TYPE_ALGEBRA := ⟨t, eq, default⟩

end RTLtypes

-- Rocq: Module S := UniSolver(RTLtypes).
/-! Lean: the functor application `UniSolver(RTLtypes)` (common/Unityping.lean, at
`RTLtypes.instTYPE_ALGEBRA`) is not used here, for a positivity reason (`positive` is `Nat`,
CONVENTIONS P3). Rocq's `UniSolver.set`/`move` store the type of `x` with `PTree.set x`, which stores
nothing at the absent key `0`; so the Lean `UniSolver` soundness lemmas need `0 < x`
(`UniSolver.set_sound`, `set_list_sound`, `move_sound`, `solve_sound`), and over `UniSolver`
`type_function_sound` would be false for a function that uses the identifier `0` (two assignments
`x0 := 1` and `x0 := 1.0` are both accepted). It would then need the premise "every identifier of
`f` is positive", which `Selectionproof` (through `wt_program`) and the compiler theorem cannot
discharge. The port keeps its own executable solver, in the namespace `S` with the names of Rocq's
`UniSolver`: `typenv`, `initial`, `set`, `set_list`, `move`, `satisf`, `solve` and the soundness
lemmas `set_incr`, `set_sound`, `set_list_incr`, `set_list_sound`, `move_incr`, `move_sound`,
`solve_sound` (implicit binders, as the port's users apply them), whose soundness lemmas need no
positivity premise. The bodies differ from Rocq's (EXCEPTIONS.md, `BODY:` rows): `set` records each
constraint `T(x) = ty` in a list and fails on the absent key `0`, `move` records each equation
`T(x) = T(y)`, and `solve` propagates the known types along the equations a bounded number of times
then checks the candidate assignment against every recorded constraint, so that `solve_sound` does
not depend on the propagation. -/
namespace S

structure typenv where
  types : PTree typ
  typings : List (ident × typ)
  equations : List (ident × ident)

def initial : typenv := ⟨PTree.empty, [], []⟩

def set (e : typenv) (id : ident) (ty : typ) : res typenv :=
  if id = 0 then .Error [.MSG "invalid variable"]
  else .OK ⟨e.types.set id ty, (id, ty) :: e.typings, e.equations⟩

def set_list : typenv → List ident → List typ → res typenv
  | e, [], [] => .OK e
  | e, id :: ids, ty :: tys => do set_list (← set e id ty) ids tys
  | _, _, _ => .Error [.MSG "arity mismatch"]

def move (e : typenv) (dst src : ident) : res (Bool × typenv) :=
  if dst = 0 ∨ src = 0 then .Error [.MSG "invalid variable"]
  else if dst = src then .OK (false, e)
  else .OK (false, ⟨e.types, e.typings, (dst, src) :: e.equations⟩)

/-- Lean: one propagation step along an equation. -/
def propagateOne (e : typenv) (eqn : ident × ident) : res typenv :=
  match e.types.get eqn.1, e.types.get eqn.2 with
  | none, none => .OK e
  | some ty, none => .OK ⟨e.types.set eqn.2 ty, e.typings, e.equations⟩
  | none, some ty => .OK ⟨e.types.set eqn.1 ty, e.typings, e.equations⟩
  | some ty, some ty' =>
      if ty = ty' then .OK e else .Error [.MSG "type mismatch"]

/-- Lean: one propagation pass over the equations. -/
def propagatePass (orig : List (ident × ident)) : typenv → res typenv
  | e => orig.foldlM propagateOne e

/-- Lean: `n` propagation passes. -/
def propagate (orig : List (ident × ident)) : Nat → typenv → res typenv
  | 0, e => .OK e
  | n + 1, e => do propagate orig n (← propagatePass orig e)

/-- Lean: the candidate assignment (`Tint` where nothing is known, Rocq's `T.default`). -/
def makeAssignment (e : typenv) : ident → typ := fun id =>
  e.types.get id |>.getD .Tint

/-- Lean: the check of the candidate assignment against the recorded constraints. -/
def checkAssignment (te : ident → typ) (e : typenv) : Bool :=
  e.typings.all (fun p => te p.1 == p.2) &&
  e.equations.all (fun p => te p.1 == te p.2)

def satisf (te : ident → typ) (e : typenv) : Prop :=
  (∀ id ty, (id, ty) ∈ e.typings → te id = ty) ∧
  (∀ x y, (x, y) ∈ e.equations → te x = te y)

def solve (e : typenv) : res (ident → typ) := do
  let e' ← propagate e.equations (2 * e.equations.length + 1) e
  let te := makeAssignment e'
  if checkAssignment te e then .OK te else .Error [.MSG "inconsistent type constraints"]

-- Lean: soundness of the check (used by `solve_sound`).
private theorem checkAssignment_sound {te : ident → typ} {e : typenv}
    (h : checkAssignment te e = true) : satisf te e := by
  simp only [checkAssignment, Bool.and_eq_true, List.all_eq_true] at h
  constructor
  · intro id ty hm
    exact beq_iff_eq.mp (h.1 _ hm)
  · intro x y hm
    exact beq_iff_eq.mp (h.2 _ hm)

theorem solve_sound {e : typenv} {te : ident → typ} (h : solve e = .OK te) :
    satisf te e := by
  unfold solve at h
  change Errors.bind (propagate e.equations (2 * e.equations.length + 1) e)
    (fun e' => if hc : checkAssignment (makeAssignment e') e = true then
      .OK (makeAssignment e') else .Error [.MSG "inconsistent type constraints"]) = .OK te at h
  cases hp : propagate e.equations (2 * e.equations.length + 1) e with
  | Error msg => rw [hp] at h; cases h
  | OK e' =>
      rw [hp] at h
      change (if hc : checkAssignment (makeAssignment e') e = true then
        res.OK (makeAssignment e') else res.Error [.MSG "inconsistent type constraints"]) =
          res.OK te at h
      split at h
      · rename_i hcheck; cases h; exact checkAssignment_sound hcheck
      · contradiction

theorem set_incr {te : ident → typ} {e e' : typenv} {id : ident} {ty : typ}
    (hset : set e id ty = .OK e') (hsat : satisf te e') : satisf te e := by
  simp only [set] at hset
  split at hset
  · contradiction
  · cases hset
    exact ⟨fun x tx hx => hsat.1 x tx (by simp [hx]), hsat.2⟩

theorem set_sound {te : ident → typ} {e e' : typenv} {id : ident} {ty : typ}
    (hset : set e id ty = .OK e') (hsat : satisf te e') : te id = ty := by
  simp only [set] at hset
  split at hset
  · contradiction
  · cases hset
    exact hsat.1 id ty (by simp)

theorem set_list_incr {te : ident → typ} {e e' : typenv} {ids : List ident}
    {tys : List typ} (h : set_list e ids tys = .OK e') (hs : satisf te e') :
    satisf te e := by
  induction ids generalizing e tys with
  | nil => cases tys <;> simp_all [set_list]
  | cons id ids ih =>
      cases tys with
      | nil => simp [set_list] at h
      | cons ty tys =>
          change Errors.bind (set e id ty) (fun e1 => set_list e1 ids tys) = .OK e' at h
          generalize hset : set e id ty = r
          cases r with
          | Error msg => rw [hset] at h; cases h
          | OK e1 =>
              rw [hset] at h
              exact set_incr hset (ih h)

theorem set_list_sound {te : ident → typ} {e e' : typenv} {ids : List ident}
    {tys : List typ} (h : set_list e ids tys = .OK e') (hs : satisf te e') :
    ids.map te = tys := by
  induction ids generalizing e tys with
  | nil => cases tys <;> simp_all [set_list]
  | cons id ids ih =>
      cases tys with
      | nil => simp [set_list] at h
      | cons ty tys =>
          change Errors.bind (set e id ty) (fun e1 => set_list e1 ids tys) = .OK e' at h
          generalize hset : set e id ty = r at h
          cases r with
          | Error msg => cases h
          | OK e1 =>
              have hs1 : satisf te e1 := set_list_incr h hs
              simp [set_sound hset hs1, ih h]

theorem move_incr {te : ident → typ} {e e' : typenv} {x y : ident} {changed : Bool}
    (h : move e x y = .OK (changed, e')) (hs : satisf te e') : satisf te e := by
  simp only [move] at h
  split at h
  · contradiction
  · split at h
    · cases h; exact hs
    · cases h
      exact ⟨hs.1, fun a b hab => hs.2 a b (by simp [hab])⟩

theorem move_sound {te : ident → typ} {e e' : typenv} {x y : ident} {changed : Bool}
    (h : move e x y = .OK (changed, e')) (hs : satisf te e') : te x = te y := by
  simp only [move] at h
  split at h
  · contradiction
  · split at h
    · simp_all
    · cases h; exact hs.2 x y (by simp)

end S

def expect (e : S.typenv) (t1 t2 : typ) : res S.typenv :=
  if t1 = t2 then OK e else Error (msg "type mismatch")

def type_expr (e : S.typenv) (a : Cminor.expr) (t : typ) : res S.typenv :=
  match a with
  | .Evar id => S.set e id t
  | .Econst c => expect e (type_constant c) t
  | .Eunop op a1 =>
      let (targ1, tres) := type_unop op
      do let e1 ← type_expr e a1 targ1
         expect e1 tres t
  | .Ebinop op a1 a2 =>
      let ((targ1, targ2), tres) := type_binop op
      do let e1 ← type_expr e a1 targ1
         let e2 ← type_expr e1 a2 targ2
         expect e2 tres t
  | .Eload chunk a1 =>
      do let e1 ← type_expr e a1 Tptr
         expect e1 (type_of_chunk chunk) t

def type_exprlist (e : S.typenv) (al : List Cminor.expr) (tl : List typ) : res S.typenv :=
  match al, tl with
  | [], [] => OK e
  | a :: al, t :: tl => do let e1 ← type_expr e a t; type_exprlist e1 al tl
  | _, _ => Error (msg "arity mismatch")

def type_assign (e : S.typenv) (id : ident) (a : Cminor.expr) : res S.typenv :=
  match a with
  | .Evar id' =>
      do let (_changed, e1) ← S.move e id id'; OK e1
  | .Econst c =>
      S.set e id (type_constant c)
  | .Eunop op a1 =>
      let (targ1, tres) := type_unop op
      do let e1 ← type_expr e a1 targ1
         S.set e1 id tres
  | .Ebinop op a1 a2 =>
      let ((targ1, targ2), tres) := type_binop op
      do let e1 ← type_expr e a1 targ1
         let e2 ← type_expr e1 a2 targ2
         S.set e2 id tres
  | .Eload chunk a1 =>
      do let e1 ← type_expr e a1 Tptr
         S.set e1 id (type_of_chunk chunk)

def opt_set (e : S.typenv) (optid : Option ident) (ty : typ) : res S.typenv :=
  match optid with
  | none => OK e
  | some id => S.set e id ty

/-- Lean: Rocq's `assertion A; B` is `if A then B else assertion_failed` (common/Errors.lean). -/
def type_stmt (tret : xtype) (e : S.typenv) (s : Cminor.stmt) : res S.typenv :=
  match s with
  | .Sskip => OK e
  | .Sassign id a => type_assign e id a
  | .Sstore chunk a1 a2 =>
      do let e1 ← type_expr e a1 Tptr; type_expr e1 a2 (type_of_chunk chunk)
  | .Scall optid sg fn args =>
      do let e1 ← type_expr e fn Tptr
         let e2 ← type_exprlist e1 args (proj_sig_args sg)
         opt_set e2 optid (proj_sig_res sg)
  | .Stailcall sg fn args =>
      if sg.sig_res = tret then
        do let e1 ← type_expr e fn Tptr
           type_exprlist e1 args (proj_sig_args sg)
      else assertion_failed
  | .Sbuiltin optid ef args =>
      let sg := (ef_sig ef)
      do let e1 ← type_exprlist e args (proj_sig_args sg)
         opt_set e1 optid (proj_sig_res sg)
  | .Sseq s1 s2 =>
      do let e1 ← type_stmt tret e s1; type_stmt tret e1 s2
  | .Sifthenelse a s1 s2 =>
      do let e1 ← type_expr e a Tint
         let e2 ← type_stmt tret e1 s1
         type_stmt tret e2 s2
  | .Sloop s1 =>
      type_stmt tret e s1
  | .Sblock s1 =>
      type_stmt tret e s1
  | .Sexit _n =>
      OK e
  | .Sswitch sz a _tbl _dfl =>
      type_expr e a (if sz then Tlong else Tint)
  | .Sreturn opta =>
      match opta with
      | none => OK e
      | some a => type_expr e a (proj_xtype tret)
/-
          if xtype_eq tret Tvoid
          then Error (msg "inconsistent return")
          else type_expr e a (proj_xtype tret)
-/
  | .Slabel _lbl s1 =>
      type_stmt tret e s1
  | .Sgoto _lbl =>
      OK e

abbrev typenv := ident → typ

def type_function (f : Cminor.function) : res typenv :=
  do let e1 ← S.set_list S.initial f.fn_params (proj_sig_args f.fn_sig)
     let e2 ← type_stmt f.fn_sig.sig_res e1 f.fn_body
     S.solve e2

/-! # Relational specification of the type system -/

section SPEC

variable (env : ident → typ)

variable (tret : xtype)

inductive wt_expr : Cminor.expr → typ → Prop where
  | wt_Evar {id} :
      wt_expr (.Evar id) (env id)
  | wt_Econst {c} :
      wt_expr (.Econst c) (type_constant c)
  | wt_Eunop {op a1 targ1 tres} :
      type_unop op = (targ1, tres) →
      wt_expr a1 targ1 →
      wt_expr (.Eunop op a1) tres
  | wt_Ebinop {op a1 a2 targ1 targ2 tres} :
      type_binop op = ((targ1, targ2), tres) →
      wt_expr a1 targ1 → wt_expr a2 targ2 →
      wt_expr (.Ebinop op a1 a2) tres
  | wt_Eload {chunk a1} :
      wt_expr a1 Tptr →
      wt_expr (.Eload chunk a1) (type_of_chunk chunk)

def wt_opt_assign (optid : Option ident) (ty : xtype) : Prop :=
  match optid with
  | some id => (proj_xtype ty) = env id
  | _ => True

inductive wt_stmt : Cminor.stmt → Prop where
  | wt_Sskip :
      wt_stmt .Sskip
  | wt_Sassign {id a} :
      wt_expr env a (env id) →
      wt_stmt (.Sassign id a)
  | wt_Sstore {chunk a1 a2} :
      wt_expr env a1 Tptr → wt_expr env a2 (type_of_chunk chunk) →
      wt_stmt (.Sstore chunk a1 a2)
  | wt_Scall {optid sg a1 al} :
      wt_expr env a1 Tptr → list_forall2 (wt_expr env) al (proj_sig_args sg) →
      wt_opt_assign env optid sg.sig_res →
      wt_stmt (.Scall optid sg a1 al)
  | wt_Stailcall {sg a1 al} :
      wt_expr env a1 Tptr → list_forall2 (wt_expr env) al (proj_sig_args sg) →
      sg.sig_res = tret →
      wt_stmt (.Stailcall sg a1 al)
  | wt_Sbuiltin {optid ef al} :
      list_forall2 (wt_expr env) al (proj_sig_args (ef_sig ef)) →
      wt_opt_assign env optid (ef_sig ef).sig_res →
      wt_stmt (.Sbuiltin optid ef al)
  | wt_Sseq {s1 s2} :
      wt_stmt s1 → wt_stmt s2 →
      wt_stmt (.Sseq s1 s2)
  | wt_Sifthenelse {a s1 s2} :
      wt_expr env a Tint → wt_stmt s1 → wt_stmt s2 →
      wt_stmt (.Sifthenelse a s1 s2)
  | wt_Sloop {s1} :
      wt_stmt s1 →
      wt_stmt (.Sloop s1)
  | wt_Sblock {s1} :
      wt_stmt s1 →
      wt_stmt (.Sblock s1)
  | wt_Sexit {n} :
      wt_stmt (.Sexit n)
  | wt_Sswitch {sz : Bool} {a tbl dfl} :
      wt_expr env a (if sz then Tlong else Tint) →
      wt_stmt (.Sswitch sz a tbl dfl)
  | wt_Sreturn_none :
      wt_stmt (.Sreturn none)
  | wt_Sreturn_some {a} :
      wt_expr env a (proj_xtype tret) →
      wt_stmt (.Sreturn (some a))
  | wt_Slabel {lbl s1} :
      wt_stmt s1 →
      wt_stmt (.Slabel lbl s1)
  | wt_Sgoto {lbl} :
      wt_stmt (.Sgoto lbl)

end SPEC

inductive wt_function (env : typenv) (f : Cminor.function) : Prop where
  | wt_function_intro :
      type_function f = OK env →     -- to ensure uniqueness of `env`
      List.map env f.fn_params = (proj_sig_args f.fn_sig) →
      wt_stmt env f.fn_sig.sig_res f.fn_body →
      wt_function env f

inductive wt_fundef : Cminor.fundef → Prop where
  | wt_fundef_internal {env f} :
      wt_function env f →
      wt_fundef (.Internal f)
  | wt_fundef_external {ef} :
      wt_fundef (.External ef)

def wt_program (p : Cminor.program) : Prop :=
  ∀ i f, (i, Gfun f) ∈ p.prog_defs → wt_fundef f

/-! # Soundness of type inference -/

/-- Lean: inversion of `Errors.bind` (as `bind_inversion`, with implicit arguments). -/
private theorem bind_ok {A B : Type} {r : res A} {f : A → res B} {b : B}
    (h : Errors.bind r f = .OK b) : ∃ a, r = .OK a ∧ f a = .OK b := by
  cases r <;> simp_all [Errors.bind]

theorem expect_incr : ∀ te e t1 t2 e',
    expect e t1 t2 = OK e' → S.satisf te e' → S.satisf te e := by
  intro te e t1 t2 e' h hs
  unfold expect at h
  split at h <;> simp_all
-- Rocq: Global Hint Resolve expect_incr: ty.

theorem expect_sound : ∀ e t1 t2 e',
    expect e t1 t2 = OK e' → t1 = t2 := by
  intro e t1 t2 e' h
  unfold expect at h
  split at h <;> simp_all

theorem type_expr_incr : ∀ te a t e e',
    type_expr e a t = OK e' → S.satisf te e' → S.satisf te e := by
  intro te a
  induction a with
  | Evar id => intro t e e' h hs; exact S.set_incr h hs
  | Econst c => intro t e e' h hs; exact expect_incr _ _ _ _ _ h hs
  | Eunop op a ih =>
      intro t e e' h hs
      simp only [type_expr] at h
      generalize type_unop op = p at h
      obtain ⟨targ1, tres⟩ := p
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      exact ih _ _ _ h1 (expect_incr _ _ _ _ _ h2 hs)
  | Ebinop op a b iha ihb =>
      intro t e e' h hs
      simp only [type_expr] at h
      generalize type_binop op = p at h
      obtain ⟨⟨targ1, targ2⟩, tres⟩ := p
      obtain ⟨e1, h1, hr⟩ := bind_ok h
      obtain ⟨e2, h2, h3⟩ := bind_ok hr
      exact iha _ _ _ h1 (ihb _ _ _ h2 (expect_incr _ _ _ _ _ h3 hs))
  | Eload chunk a ih =>
      intro t e e' h hs
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      exact ih _ _ _ h1 (expect_incr _ _ _ _ _ h2 hs)
-- Rocq: Global Hint Resolve type_expr_incr: ty.

theorem type_expr_sound : ∀ te a t e e',
    type_expr e a t = OK e' → S.satisf te e' → wt_expr te a t := by
  intro te a
  induction a with
  | Evar id =>
      intro t e e' h hs
      have ht := S.set_sound h hs
      subst t
      exact .wt_Evar
  | Econst c =>
      intro t e e' h hs
      have ht := expect_sound _ _ _ _ h
      subst t
      exact .wt_Econst
  | Eunop op a ih =>
      intro t e e' h hs
      simp only [type_expr] at h
      generalize hu : type_unop op = p at h
      obtain ⟨targ1, tres⟩ := p
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      have ht := expect_sound _ _ _ _ h2
      subst t
      exact .wt_Eunop hu (ih _ _ _ h1 (expect_incr _ _ _ _ _ h2 hs))
  | Ebinop op a b iha ihb =>
      intro t e e' h hs
      simp only [type_expr] at h
      generalize hb : type_binop op = p at h
      obtain ⟨⟨targ1, targ2⟩, tres⟩ := p
      obtain ⟨e1, h1, hr⟩ := bind_ok h
      obtain ⟨e2, h2, h3⟩ := bind_ok hr
      have ht := expect_sound _ _ _ _ h3
      subst t
      exact .wt_Ebinop hb
        (iha _ _ _ h1 (type_expr_incr _ _ _ _ _ h2 (expect_incr _ _ _ _ _ h3 hs)))
        (ihb _ _ _ h2 (expect_incr _ _ _ _ _ h3 hs))
  | Eload chunk a ih =>
      intro t e e' h hs
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      have ht := expect_sound _ _ _ _ h2
      subst t
      exact .wt_Eload (ih _ _ _ h1 (expect_incr _ _ _ _ _ h2 hs))

theorem type_exprlist_incr : ∀ te al tl e e',
    type_exprlist e al tl = OK e' → S.satisf te e' → S.satisf te e := by
  intro te al
  induction al with
  | nil => intro tl e e' h hs; cases tl <;> simp_all [type_exprlist]
  | cons a al ih =>
      intro tl e e' h hs
      cases tl with
      | nil => simp [type_exprlist] at h
      | cons t tl =>
          obtain ⟨e1, h1, h2⟩ := bind_ok h
          exact type_expr_incr _ _ _ _ _ h1 (ih _ _ _ h2 hs)
-- Rocq: Global Hint Resolve type_exprlist_incr: ty.

theorem type_exprlist_sound : ∀ te al tl e e',
    type_exprlist e al tl = OK e' → S.satisf te e' → list_forall2 (wt_expr te) al tl := by
  intro te al
  induction al with
  | nil =>
      intro tl e e' h hs
      cases tl with
      | nil => exact .list_forall2_nil
      | cons t tl => simp [type_exprlist] at h
  | cons a al ih =>
      intro tl e e' h hs
      cases tl with
      | nil => simp [type_exprlist] at h
      | cons t tl =>
          obtain ⟨e1, h1, h2⟩ := bind_ok h
          exact .list_forall2_cons _ _ _ _
            (type_expr_sound _ _ _ _ _ h1 (type_exprlist_incr _ _ _ _ _ h2 hs)) (ih _ _ _ h2 hs)

theorem type_assign_incr : ∀ te id a e e',
    type_assign e id a = OK e' → S.satisf te e' → S.satisf te e := by
  intro te id a e e' h hs
  cases a with
  | Evar id' =>
      obtain ⟨r, h1, h2⟩ := bind_ok h
      rcases r with ⟨changed, e1⟩
      cases h2
      exact S.move_incr h1 hs
  | Econst c => exact S.set_incr h hs
  | Eunop op a =>
      simp only [type_assign] at h
      generalize type_unop op = p at h
      obtain ⟨targ1, tres⟩ := p
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      exact type_expr_incr _ _ _ _ _ h1 (S.set_incr h2 hs)
  | Ebinop op a b =>
      simp only [type_assign] at h
      generalize type_binop op = p at h
      obtain ⟨⟨targ1, targ2⟩, tres⟩ := p
      obtain ⟨e1, h1, hr⟩ := bind_ok h
      obtain ⟨e2, h2, h3⟩ := bind_ok hr
      exact type_expr_incr _ _ _ _ _ h1 (type_expr_incr _ _ _ _ _ h2 (S.set_incr h3 hs))
  | Eload chunk a =>
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      exact type_expr_incr _ _ _ _ _ h1 (S.set_incr h2 hs)
-- Rocq: Global Hint Resolve type_assign_incr: ty.

theorem type_assign_sound : ∀ te id a e e',
    type_assign e id a = OK e' → S.satisf te e' → wt_expr te a (te id) := by
  intro te id a e e' h hs
  cases a with
  | Evar id' =>
      obtain ⟨r, h1, h2⟩ := bind_ok h
      rcases r with ⟨changed, e1⟩
      cases h2
      rw [S.move_sound h1 hs]
      exact .wt_Evar
  | Econst c =>
      rw [S.set_sound h hs]
      exact .wt_Econst
  | Eunop op a =>
      simp only [type_assign] at h
      generalize hu : type_unop op = p at h
      obtain ⟨targ1, tres⟩ := p
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      rw [S.set_sound h2 hs]
      exact .wt_Eunop hu (type_expr_sound _ _ _ _ _ h1 (S.set_incr h2 hs))
  | Ebinop op a b =>
      simp only [type_assign] at h
      generalize hb : type_binop op = p at h
      obtain ⟨⟨targ1, targ2⟩, tres⟩ := p
      obtain ⟨e1, h1, hr⟩ := bind_ok h
      obtain ⟨e2, h2, h3⟩ := bind_ok hr
      rw [S.set_sound h3 hs]
      exact .wt_Ebinop hb
        (type_expr_sound _ _ _ _ _ h1 (type_expr_incr _ _ _ _ _ h2 (S.set_incr h3 hs)))
        (type_expr_sound _ _ _ _ _ h2 (S.set_incr h3 hs))
  | Eload chunk a =>
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      rw [S.set_sound h2 hs]
      exact .wt_Eload (type_expr_sound _ _ _ _ _ h1 (S.set_incr h2 hs))

theorem opt_set_incr : ∀ te optid optty e e',
    opt_set e optid optty = OK e' → S.satisf te e' → S.satisf te e := by
  intro te optid optty e e' h hs
  cases optid with
  | none => cases h; exact hs
  | some id => exact S.set_incr h hs
-- Rocq: Global Hint Resolve opt_set_incr: ty.

theorem opt_set_sound : ∀ te optid (sg : signature) e e',
    opt_set e optid (proj_sig_res sg) = OK e' → S.satisf te e' →
    wt_opt_assign te optid sg.sig_res := by
  intro te optid sg e e' h hs
  cases optid with
  | none => trivial
  | some id => exact (S.set_sound h hs).symm

theorem type_stmt_incr : ∀ te tret s e e',
    type_stmt tret e s = OK e' → S.satisf te e' → S.satisf te e := by
  intro te tret s
  induction s with
  | Sskip | Sexit | Sgoto => intro e e' h hs; cases h; exact hs
  | Sassign id a => intro e e' h hs; exact type_assign_incr _ _ _ _ _ h hs
  | Sstore chunk a b =>
      intro e e' h hs
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      exact type_expr_incr _ _ _ _ _ h1 (type_expr_incr _ _ _ _ _ h2 hs)
  | Scall dst sg fn args =>
      intro e e' h hs
      obtain ⟨e1, h1, hr⟩ := bind_ok h
      obtain ⟨e2, h2, h3⟩ := bind_ok hr
      exact type_expr_incr _ _ _ _ _ h1 (type_exprlist_incr _ _ _ _ _ h2 (opt_set_incr _ _ _ _ _ h3 hs))
  | Stailcall sg fn args =>
      intro e e' h hs
      simp only [type_stmt] at h
      split at h
      · obtain ⟨e1, h1, h2⟩ := bind_ok h
        exact type_expr_incr _ _ _ _ _ h1 (type_exprlist_incr _ _ _ _ _ h2 hs)
      · cases h
  | Sbuiltin dst ef args =>
      intro e e' h hs
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      exact type_exprlist_incr _ _ _ _ _ h1 (opt_set_incr _ _ _ _ _ h2 hs)
  | Sseq s1 s2 ih1 ih2 =>
      intro e e' h hs
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      exact ih1 _ _ h1 (ih2 _ _ h2 hs)
  | Sifthenelse a s1 s2 ih1 ih2 =>
      intro e e' h hs
      obtain ⟨e1, h1, hr⟩ := bind_ok h
      obtain ⟨e2, h2, h3⟩ := bind_ok hr
      exact type_expr_incr _ _ _ _ _ h1 (ih1 _ _ h2 (ih2 _ _ h3 hs))
  | Sloop s ih | Sblock s ih | Slabel _ s ih => intro e e' h hs; exact ih _ _ h hs
  | Sswitch isLong a tbl dfl => intro e e' h hs; exact type_expr_incr _ _ _ _ _ h hs
  | Sreturn arg =>
      intro e e' h hs
      cases arg with
      | none => cases h; exact hs
      | some a => exact type_expr_incr _ _ _ _ _ h hs
-- Rocq: Global Hint Resolve type_stmt_incr: ty.

theorem type_stmt_sound : ∀ te tret s e e',
    type_stmt tret e s = OK e' → S.satisf te e' → wt_stmt te tret s := by
  intro te tret s
  induction s with
  | Sskip => intro e e' h hs; exact .wt_Sskip
  | Sassign id a => intro e e' h hs; exact .wt_Sassign (type_assign_sound _ _ _ _ _ h hs)
  | Sstore chunk a b =>
      intro e e' h hs
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      exact .wt_Sstore (type_expr_sound _ _ _ _ _ h1 (type_expr_incr _ _ _ _ _ h2 hs))
        (type_expr_sound _ _ _ _ _ h2 hs)
  | Scall dst sg fn args =>
      intro e e' h hs
      obtain ⟨e1, h1, hr⟩ := bind_ok h
      obtain ⟨e2, h2, h3⟩ := bind_ok hr
      exact .wt_Scall
        (type_expr_sound _ _ _ _ _ h1
          (type_exprlist_incr _ _ _ _ _ h2 (opt_set_incr _ _ _ _ _ h3 hs)))
        (type_exprlist_sound _ _ _ _ _ h2 (opt_set_incr _ _ _ _ _ h3 hs))
        (opt_set_sound _ _ _ _ _ h3 hs)
  | Stailcall sg fn args =>
      intro e e' h hs
      simp only [type_stmt] at h
      split at h
      · rename_i heq
        obtain ⟨e1, h1, h2⟩ := bind_ok h
        exact .wt_Stailcall (type_expr_sound _ _ _ _ _ h1 (type_exprlist_incr _ _ _ _ _ h2 hs))
          (type_exprlist_sound _ _ _ _ _ h2 hs) heq
      · cases h
  | Sbuiltin dst ef args =>
      intro e e' h hs
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      exact .wt_Sbuiltin (type_exprlist_sound _ _ _ _ _ h1 (opt_set_incr _ _ _ _ _ h2 hs))
        (opt_set_sound _ _ _ _ _ h2 hs)
  | Sseq s1 s2 ih1 ih2 =>
      intro e e' h hs
      obtain ⟨e1, h1, h2⟩ := bind_ok h
      exact .wt_Sseq (ih1 _ _ h1 (type_stmt_incr _ _ _ _ _ h2 hs)) (ih2 _ _ h2 hs)
  | Sifthenelse a s1 s2 ih1 ih2 =>
      intro e e' h hs
      obtain ⟨e1, h1, hr⟩ := bind_ok h
      obtain ⟨e2, h2, h3⟩ := bind_ok hr
      exact .wt_Sifthenelse
        (type_expr_sound _ _ _ _ _ h1 (type_stmt_incr _ _ _ _ _ h2 (type_stmt_incr _ _ _ _ _ h3 hs)))
        (ih1 _ _ h2 (type_stmt_incr _ _ _ _ _ h3 hs)) (ih2 _ _ h3 hs)
  | Sloop s ih => intro e e' h hs; exact .wt_Sloop (ih _ _ h hs)
  | Sblock s ih => intro e e' h hs; exact .wt_Sblock (ih _ _ h hs)
  | Sexit n => intro e e' h hs; exact .wt_Sexit
  | Sswitch isLong a tbl dfl =>
      intro e e' h hs; exact .wt_Sswitch (type_expr_sound _ _ _ _ _ h hs)
  | Sreturn arg =>
      intro e e' h hs
      cases arg with
      | none => exact .wt_Sreturn_none
      | some a => exact .wt_Sreturn_some (type_expr_sound _ _ _ _ _ h hs)
  | Slabel lbl s ih => intro e e' h hs; exact .wt_Slabel (ih _ _ h hs)
  | Sgoto lbl => intro e e' h hs; exact .wt_Sgoto

theorem type_function_sound : ∀ f env,
    type_function f = OK env → wt_function env f := by
  intro f env h
  have T := h
  unfold type_function at T
  obtain ⟨e1, h1, hr⟩ := bind_ok T
  obtain ⟨e2, h2, h3⟩ := bind_ok hr
  have hs : S.satisf env e2 := S.solve_sound h3
  exact .wt_function_intro h (S.set_list_sound h1 (type_stmt_incr _ _ _ _ _ h2 hs))
    (type_stmt_sound _ _ _ _ _ h2 hs)

/-! # Semantic soundness of the type system -/

def wt_env (env : typenv) (e : Cminor.env) : Prop :=
  ∀ id v, PTree.get id e = some v → Val.has_type v (env id)

/-- Lean: positivity premise `0 < id` (P3: nothing is stored at the key `0`, so Rocq's statement
would fail for a function that lists the absent identifier `0`). -/
def def_env (f : Cminor.function) (e : Cminor.env) : Prop :=
  ∀ id, 0 < id → id ∈ f.fn_params ∨ id ∈ f.fn_vars → ∃ v, PTree.get id e = some v

mutual

inductive wt_cont_call : Cminor.cont → xtype → Prop where
  | wt_cont_Kstop :
      wt_cont_call .Kstop .Xint
  | wt_cont_Kcall {optid f sp e k tret env}
        (WT_FN : wt_function env f)
        (WT_CONT : wt_cont env f.fn_sig.sig_res k)
        (WT_ENV : wt_env env e)
        (DEF_ENV : def_env f e)
        (WT_DEST : wt_opt_assign env optid tret) :
      wt_cont_call (.Kcall optid f sp e k) tret

inductive wt_cont : typenv → xtype → Cminor.cont → Prop where
  | wt_cont_Kseq {env tret s k} :
      wt_stmt env tret s →
      wt_cont env tret k →
      wt_cont env tret (.Kseq s k)
  | wt_cont_Kblock {env tret k} :
      wt_cont env tret k →
      wt_cont env tret (.Kblock k)
  | wt_cont_other {env tret k} :
      wt_cont_call k tret →
      wt_cont env tret k

end

inductive wt_state : Cminor.state → Prop where
  | wt_normal_state {f s k sp e m env}
        (WT_FN : wt_function env f)
        (WT_STMT : wt_stmt env f.fn_sig.sig_res s)
        (WT_CONT : wt_cont env f.fn_sig.sig_res k)
        (WT_ENV : wt_env env e)
        (DEF_ENV : def_env f e) :
      wt_state (.State f s k sp e m)
  | wt_call_state {f args k m}
        (WT_FD : wt_fundef f)
        (WT_ARGS : Val.has_type_list args (proj_sig_args (Cminor.funsig f)))
        (WT_CONT : wt_cont_call k (Cminor.funsig f).sig_res) :
      wt_state (.Callstate f args k m)
  | wt_return_state {v k m tret}
        (WT_RES : Val.has_type v (proj_xtype tret))
        (WT_CONT : wt_cont_call k tret) :
      wt_state (.Returnstate v k m)

theorem wt_is_call_cont :
    ∀ env tret k, wt_cont env tret k → Cminor.is_call_cont k → wt_cont_call k tret := by
  intro env tret k h hc
  cases h <;> simp_all [Cminor.is_call_cont]

theorem call_cont_wt :
    ∀ env tret k, wt_cont env tret k → wt_cont_call (Cminor.call_cont k) tret := by
  intro env tret k h
  induction k with
  | Kstop => cases h; assumption
  | Kseq s k ih =>
      cases h with
      | wt_cont_Kseq _ hk => simpa [Cminor.call_cont] using ih hk
      | wt_cont_other hc => cases hc
  | Kblock k ih =>
      cases h with
      | wt_cont_Kblock hk => simpa [Cminor.call_cont] using ih hk
      | wt_cont_other hc => cases hc
  | Kcall dst f sp e k =>
      cases h; simpa [Cminor.call_cont] using ‹wt_cont_call (.Kcall dst f sp e k) tret›

theorem wt_env_assign : ∀ env id e v,
    wt_env env e → Val.has_type v (env id) → wt_env env (PTree.set id v e) := by
  intro env id e v he hv
  unfold wt_env at *
  intro id' v' hget
  by_cases h : id' = id
  · subst id'
    by_cases hz : id = 0
    · subst id; simp [PTree.get_zero] at hget
    rw [Maps.PTree.gss _ (Nat.pos_of_ne_zero hz) _ _] at hget
    cases hget
    exact hv
  · rw [Maps.PTree.gso _ _ _ _ h] at hget
    exact he id' v' hget

theorem def_env_assign : ∀ f e id v,
    def_env f e → def_env f (PTree.set id v e) := by
  intro f e id v he
  unfold def_env at *
  intro id' hpos hm
  by_cases h : id' = id
  · subst id'
    exact ⟨v, Maps.PTree.gss _ hpos _ _⟩
  · obtain ⟨v', hv'⟩ := he id' hpos hm
    exact ⟨v', by simpa [Maps.PTree.gso _ _ _ _ h] using hv'⟩

theorem wt_env_set_params : ∀ env il vl,
    Val.has_type_list vl (List.map env il) → wt_env env (Cminor.set_params vl il) := by
  intro env il
  induction il with
  | nil =>
      intro vl h
      unfold wt_env
      intro id v hv
      cases vl with
      | nil => simp [Cminor.set_params, PTree.get_zero, PTree.empty, PTree.get] at hv
      | cons v vl => simp [Val.has_type_list] at h
  | cons id il ih =>
      intro vl h
      cases vl with
      | nil => simp [Val.has_type_list] at h
      | cons v vl =>
          obtain ⟨hv, hrest⟩ := h
          exact wt_env_assign _ _ _ _ (ih vl hrest) hv

/-- Lean: positivity premise `0 < id` (P3). -/
theorem def_set_params : ∀ id, 0 < id → ∀ il vl,
    id ∈ il → ∃ v, PTree.get id (Cminor.set_params vl il) = some v := by
  intro id hpos il
  induction il with
  | nil => intro vl hmem; simp at hmem
  | cons hd il ih =>
      intro vl hmem
      cases vl with
      | nil =>
          simp only [Cminor.set_params]
          by_cases heq : id = hd
          · subst id; exact ⟨.Vundef, Maps.PTree.gss _ hpos _ _⟩
          · obtain ⟨v, hv⟩ := ih [] (by simpa [heq] using hmem)
            exact ⟨v, by simpa [Maps.PTree.gso _ _ _ _ heq] using hv⟩
      | cons v vl =>
          simp only [Cminor.set_params]
          by_cases heq : id = hd
          · subst id; exact ⟨v, Maps.PTree.gss _ hpos _ _⟩
          · obtain ⟨v', hv⟩ := ih vl (by simpa [heq] using hmem)
            exact ⟨v', by simpa [Maps.PTree.gso _ _ _ _ heq] using hv⟩

theorem wt_env_set_locals : ∀ env il e,
    wt_env env e → wt_env env (Cminor.set_locals il e) := by
  intro env il e h
  induction il with
  | nil => exact h
  | cons id il ih => exact wt_env_assign _ _ _ _ ih trivial

/-- Lean: positivity premise `0 < id` (P3). -/
theorem def_set_locals : ∀ id, 0 < id → ∀ il e,
    (∃ v, PTree.get id e = some v) ∨ id ∈ il →
    ∃ v, PTree.get id (Cminor.set_locals il e) = some v := by
  intro id hpos il e h
  induction il with
  | nil => simpa [Cminor.set_locals] using h.resolve_right (by simp)
  | cons hd il ih =>
      simp only [Cminor.set_locals]
      by_cases heq : id = hd
      · subst id; exact ⟨.Vundef, Maps.PTree.gss _ hpos _ _⟩
      · rw [Maps.PTree.gso _ _ _ _ heq]
        apply ih
        rcases h with h | h
        · exact .inl h
        · exact .inr (by simpa [heq] using h)

theorem wt_find_label : ∀ env tret lbl s k,
    wt_stmt env tret s → wt_cont env tret k →
    match Cminor.find_label lbl s k with
    | some (s', k') => wt_stmt env tret s' ∧ wt_cont env tret k'
    | none => True := by
  intro env tret lbl s
  induction s with
  | Sseq s1 s2 ih1 ih2 =>
      intro k hs hk
      cases hs with
      | wt_Sseq h1 h2 =>
          cases hfl : Cminor.find_label lbl s1 (.Kseq s2 k) with
          | none => simpa [Cminor.find_label, hfl] using ih2 k h2 hk
          | some sk =>
              rcases sk with ⟨s', k'⟩
              simpa [Cminor.find_label, hfl] using ih1 _ h1 (.wt_cont_Kseq h2 hk)
  | Sifthenelse a s1 s2 ih1 ih2 =>
      intro k hs hk
      cases hs with
      | wt_Sifthenelse _ h1 h2 =>
          cases hfl : Cminor.find_label lbl s1 k with
          | none => simpa [Cminor.find_label, hfl] using ih2 k h2 hk
          | some sk =>
              rcases sk with ⟨s', k'⟩
              simpa [Cminor.find_label, hfl] using ih1 k h1 hk
  | Sloop body ih =>
      intro k hs hk
      cases hs with
      | wt_Sloop hb => exact ih _ hb (.wt_cont_Kseq (.wt_Sloop hb) hk)
  | Sblock body ih =>
      intro k hs hk
      cases hs with
      | wt_Sblock hb => exact ih _ hb (.wt_cont_Kblock hk)
  | Slabel label body ih =>
      intro k hs hk
      cases hs with
      | wt_Slabel hb =>
          by_cases heq : lbl = label
          · simp [Cminor.find_label, heq, hb, hk]
          · simpa [Cminor.find_label, heq] using ih k hb hk
  | _ => intro k hs hk; simp [Cminor.find_label]

section SUBJECT_REDUCTION

variable {p : Cminor.program}

variable (wt_p : wt_program p)

local notation "ge" => Genv.globalenv p

-- Lean: the port's specification of external calls (Lean-only section variables, P9).
variable {S : ExtSpec} (hS : S.Properties)

-- Rocq: Ltac VHT := match goal with | [ |- Val.has_type (if Archi.ptr64 then _ else _) _] => unfold Val.has_type; destruct Archi.ptr64 eqn:?; VHT | [ |- Val.has_type (match ?v with _ => _ end) _] => destruct v; VHT | [ |- Val.has_type (Vptr _ _) Tptr ] => apply Val.Vptr_has_type | [ |- Val.has_type _ _ ] => exact I | [ |- Val.has_type (?f _ _ _ _ _) _ ] => unfold f; VHT | [ |- Val.has_type (?f _ _ _ _) _ ] => unfold f; VHT | [ |- Val.has_type (?f _ _) _ ] => unfold f; VHT | [ |- Val.has_type (?f _ _ _) _ ] => unfold f; VHT | [ |- Val.has_type (?f _) _ ] => unfold f; VHT | [ |- True ] => exact I | [ |- ?x = ?x ] => reflexivity | _ => idtac end.
-- Rocq: Ltac VHT' := match goal with | [ H: None = Some _ |- _ ] => discriminate | [ H: Some _ = Some _ |- _ ] => inv H; VHT | [ H: match ?x with _ => _ end = Some _ |- _ ] => destruct x; VHT' | [ H: ?f _ _ _ _ = Some _ |- _ ] => unfold f in H; VHT' | [ H: ?f _ _ _ = Some _ |- _ ] => unfold f in H; VHT' | [ H: ?f _ _ = Some _ |- _ ] => unfold f in H; VHT' | [ H: ?f _ = Some _ |- _ ] => unfold f in H; VHT' | _ => idtac end.

theorem type_constant_sound : ∀ sp cst v,
    Cminor.eval_constant ge sp cst = some v →
    Val.has_type v (type_constant cst) := by
  intro sp cst v EV
  cases cst <;> simp only [Cminor.eval_constant, Option.some.injEq] at EV
  all_goals try { subst v; trivial }
  · unfold Genv.symbol_address at EV
    split at EV <;> subst v <;> simp [type_constant, Tptr, Val.has_type, Archi.ptr64]
  · subst v
    cases sp <;> simp [type_constant, Val.offset_ptr, Tptr, Val.has_type, Archi.ptr64]

theorem type_unop_sound : ∀ op v1 v,
    Cminor.eval_unop op v1 = some v → Val.has_type v (type_unop op).2 := by
  intro op v1 v EV
  cases op <;> simp only [Cminor.eval_unop, Option.some.injEq] at EV <;>
    first
    | (subst EV; cases v1 <;>
        simp [Val.has_type, type_unop, Val.zero_ext, Val.sign_ext, Val.negint, Val.notint, Val.negf,
          Val.absf, Val.negfs, Val.absfs, Val.singleoffloat, Val.floatofsingle, Val.negl, Val.notl,
          Val.loword, Val.longofint, Val.longofintu])
    | (cases v1 <;>
        simp [Val.intoffloat, Val.intuoffloat, Val.floatofint, Val.floatofintu, Val.intofsingle,
          Val.intuofsingle, Val.singleofint, Val.singleofintu, Val.longoffloat, Val.longuoffloat,
          Val.floatoflong, Val.floatoflongu, Val.longofsingle, Val.longuofsingle, Val.singleoflong,
          Val.singleoflongu, option_map] at EV <;>
        (try split at EV) <;> first | (cases EV; simp [Val.has_type, type_unop]) | simp at EV)

-- Lean: `Val.of_optbool`, `Val.of_bool` are integers (Rocq: `VHT`, by unfolding).
private theorem of_optbool_type (ob : Option Bool) : Val.has_type (Val.of_optbool ob) Tint := by
  rcases ob with _ | _ | _ <;> trivial

private theorem of_bool_type (b : Bool) : Val.has_type (Val.of_bool b) Tint := by
  cases b <;> trivial

theorem type_binop_sound : ∀ op v1 v2 m v,
    Cminor.eval_binop op v1 v2 m = some v → Val.has_type v (type_binop op).2 := by
  intro op v1 v2 m v EV
  cases op <;> simp only [Cminor.eval_binop, type_binop, Option.some.injEq] at EV ⊢
  case Ocmp | Ocmpu | Ocmpf | Ocmpfs => subst EV; exact of_optbool_type _
  case Odiv | Odivu | Omod | Omodu | Odivl | Odivlu | Omodl | Omodlu =>
    cases v1 <;> cases v2 <;>
      simp only [Val.divs, Val.divu, Val.mods, Val.modu, Val.divls, Val.divlu, Val.modls, Val.modlu,
        reduceCtorEq] at EV <;>
      split at EV <;> cases EV <;> trivial
  case Ocmpl | Ocmplu =>
    simp only [Val.cmpl, Val.cmplu, option_map] at EV
    split at EV <;> cases EV <;> exact of_bool_type _
  case Oadd | Osub | Oaddl | Osubl =>
    subst EV
    cases v1 <;> cases v2 <;> simp only [Val.add, Val.sub, Val.addl, Val.subl] <;>
      (repeat' split) <;> first | trivial | simp_all [Val.has_type, Archi.ptr64]
  case Oshl | Oshr | Oshru | Oshll | Oshrl | Oshrlu =>
    subst EV
    cases v1 <;> cases v2 <;> simp only [Val.shl, Val.shr, Val.shru, Val.shll, Val.shrl, Val.shrlu] <;>
      (try split) <;> trivial
  all_goals subst EV; cases v1 <;> cases v2 <;> trivial

theorem wt_eval_expr : ∀ env sp e m a v,
    Cminor.eval_expr ge sp e m a v →
    ∀ t,
    wt_expr env a t →
    wt_env env e →
    Val.has_type v t := by
  intro env sp e m a v hev
  induction hev with
  | eval_Evar id v hget => intro t WT ENV; cases WT; exact ENV id v hget
  | eval_Econst c v hc => intro t WT ENV; cases WT; exact type_constant_sound _ _ _ hc
  | eval_Eunop op a v1 v ha hop ih =>
      intro t WT ENV
      cases WT with
      | wt_Eunop htypes harg =>
          have ht : (type_unop op).2 = t := by rw [htypes]
          rw [← ht]
          exact type_unop_sound _ _ _ hop
  | eval_Ebinop op a b v1 v2 v ha hb hop iha ihb =>
      intro t WT ENV
      cases WT with
      | wt_Ebinop htypes hwa hwb =>
          have ht : (type_binop op).2 = t := by rw [htypes]
          rw [← ht]
          exact type_binop_sound _ _ _ _ _ hop
  | eval_Eload chunk a vaddr v ha hload ih =>
      intro t WT ENV
      cases WT
      cases vaddr <;> simp only [Mem.loadv, reduceCtorEq] at hload
      exact Mem.load_type _ _ _ _ _ hload

theorem wt_eval_exprlist : ∀ env sp e m al vl,
    Cminor.eval_exprlist ge sp e m al vl →
    ∀ tl,
    list_forall2 (wt_expr env) al tl →
    wt_env env e →
    Val.has_type_list vl tl := by
  intro env sp e m al vl hev
  induction hev with
  | eval_Enil => intro tl WT ENV; cases WT; trivial
  | eval_Econs a al v vl ha hs ih =>
      intro tl WT ENV
      cases WT with
      | list_forall2_cons _ _ _ _ hwa hws =>
          exact ⟨wt_eval_expr _ _ _ _ _ _ ha _ hwa ENV, ih _ hws ENV⟩

include wt_p in
theorem wt_find_funct : ∀ v fd,
    Genv.find_funct ge v = some fd → wt_fundef fd := by
  intro v fd FIND
  exact Genv.find_funct_prop wt_fundef p v fd wt_p FIND

-- Lean: the two `destruct optid` steps of Rocq's proof, as lemmas.
private theorem wt_env_set_optvar {env : typenv} {e : Cminor.env} {dst : Option ident} {v : val}
    {ty : xtype} (henv : wt_env env e) (hdst : wt_opt_assign env dst ty)
    (hv : Val.has_type v (proj_xtype ty)) : wt_env env (Cminor.set_optvar dst v e) := by
  cases dst with
  | none => exact henv
  | some id =>
      apply wt_env_assign _ _ _ _ henv
      simp only [wt_opt_assign] at hdst
      rw [← hdst]; exact hv

private theorem def_env_set_optvar {f : Cminor.function} {e : Cminor.env} {dst : Option ident} {v : val}
    (h : def_env f e) : def_env f (Cminor.set_optvar dst v e) := by
  cases dst with
  | none => exact h
  | some id => exact def_env_assign _ _ _ _ h

include wt_p hS in
theorem subject_reduction :
    ∀ st1 t st2, Cminor.step S ge st1 t st2 →
    ∀ (WT : wt_state st1), wt_state st2 := by
  intro st1 t st2 hstep WT
  cases hstep with
  | step_skip_seq f s k sp e m =>
      cases WT with
      | wt_normal_state hfn _ hcont henv hdef =>
          cases hcont with
          | wt_cont_Kseq hs hk => exact .wt_normal_state hfn hs hk henv hdef
          | wt_cont_other hc => cases hc
  | step_skip_block f k sp e m =>
      cases WT with
      | wt_normal_state hfn hs hcont henv hdef =>
          cases hcont with
          | wt_cont_Kblock hk => exact .wt_normal_state hfn .wt_Sskip hk henv hdef
          | wt_cont_other hc => cases hc
  | step_skip_call f k b e m m' hc hfree =>
      cases WT with
      | wt_normal_state hfn hs hcont henv hdef =>
          exact .wt_return_state (by simp [Val.has_type]) (wt_is_call_cont _ _ _ hcont hc)
  | step_assign f id a k sp e m v hev =>
      cases WT with
      | wt_normal_state hfn hs hcont henv hdef =>
          cases hs with
          | wt_Sassign hwa =>
              exact .wt_normal_state hfn .wt_Sskip hcont
                (wt_env_assign _ _ _ _ henv (wt_eval_expr _ _ _ _ _ _ hev _ hwa henv))
                (def_env_assign _ _ _ _ hdef)
  | step_store f chunk addr a k sp e m vaddr v m' ha hv hs =>
      cases WT with
      | wt_normal_state hfn hstmt hcont henv hdef =>
          exact .wt_normal_state hfn .wt_Sskip hcont henv hdef
  | step_call f dst sg fn args k sp e m vf vargs fd hfn hargs hfind hsig =>
      cases WT with
      | wt_normal_state hcur hstmt hcont henv hdef =>
          cases hstmt with
          | wt_Scall hwfn hwargs hdst =>
              have hvals : Val.has_type_list vargs (proj_sig_args (Cminor.funsig fd)) := by
                rw [hsig]; exact wt_eval_exprlist _ _ _ _ _ _ hargs _ hwargs henv
              have hcc : wt_cont_call (.Kcall dst f sp e k) (Cminor.funsig fd).sig_res := by
                rw [hsig]; exact .wt_cont_Kcall hcur hcont henv hdef hdst
              exact .wt_call_state (wt_find_funct wt_p _ _ hfind) hvals hcc
  | step_tailcall f sg fn args k b e m vf vargs fd m' hfn hargs hfind hsig hfree =>
      cases WT with
      | wt_normal_state hcur hstmt hcont henv hdef =>
          cases hstmt with
          | wt_Stailcall hwfn hwargs hres =>
              have hvals : Val.has_type_list vargs (proj_sig_args (Cminor.funsig fd)) := by
                rw [hsig]; exact wt_eval_exprlist _ _ _ _ _ _ hargs _ hwargs henv
              have hcc : wt_cont_call (Cminor.call_cont k) (Cminor.funsig fd).sig_res := by
                rw [hsig, hres]; exact call_cont_wt _ _ _ hcont
              exact .wt_call_state (wt_find_funct wt_p _ _ hfind) hvals hcc
  | step_builtin f dst ef args k sp e m vargs t vres m' hargs hcall =>
      cases WT with
      | wt_normal_state hfn hstmt hcont henv hdef =>
          cases hstmt with
          | wt_Sbuiltin hwargs hdst =>
              have hret := Events.external_call_well_typed_props S hS ef _ _ _ _ _ _ hcall
              exact .wt_normal_state hfn .wt_Sskip hcont (wt_env_set_optvar henv hdst hret)
                (def_env_set_optvar hdef)
  | step_seq f s1 s2 k sp e m =>
      cases WT with
      | wt_normal_state hfn hstmt hcont henv hdef =>
          cases hstmt with
          | wt_Sseq h1 h2 => exact .wt_normal_state hfn h1 (.wt_cont_Kseq h2 hcont) henv hdef
  | step_ifthenelse f a s1 s2 k sp e m v b hev hb =>
      cases WT with
      | wt_normal_state hfn hstmt hcont henv hdef =>
          cases hstmt with
          | wt_Sifthenelse _ h1 h2 =>
              cases b
              · exact .wt_normal_state hfn h2 hcont henv hdef
              · exact .wt_normal_state hfn h1 hcont henv hdef
  | step_loop f body k sp e m =>
      cases WT with
      | wt_normal_state hfn hstmt hcont henv hdef =>
          cases hstmt with
          | wt_Sloop hb =>
              exact .wt_normal_state hfn hb (.wt_cont_Kseq (.wt_Sloop hb) hcont) henv hdef
  | step_block f body k sp e m =>
      cases WT with
      | wt_normal_state hfn hstmt hcont henv hdef =>
          cases hstmt with
          | wt_Sblock hb => exact .wt_normal_state hfn hb (.wt_cont_Kblock hcont) henv hdef
  | step_exit_seq f n s k sp e m =>
      cases WT with
      | wt_normal_state hfn hs hcont henv hdef =>
          cases hcont with
          | wt_cont_Kseq _ hk => exact .wt_normal_state hfn hs hk henv hdef
          | wt_cont_other hc => cases hc
  | step_exit_block_0 f k sp e m =>
      cases WT with
      | wt_normal_state hfn hs hcont henv hdef =>
          cases hcont with
          | wt_cont_Kblock hk => exact .wt_normal_state hfn .wt_Sskip hk henv hdef
          | wt_cont_other hc => cases hc
  | step_exit_block_S f n k sp e m =>
      cases WT with
      | wt_normal_state hfn hs hcont henv hdef =>
          cases hcont with
          | wt_cont_Kblock hk => exact .wt_normal_state hfn .wt_Sexit hk henv hdef
          | wt_cont_other hc => cases hc
  | step_switch f isLong a cases dfl k sp e m v n hev harg =>
      cases WT with
      | wt_normal_state hfn hs hcont henv hdef =>
          exact .wt_normal_state hfn .wt_Sexit hcont henv hdef
  | step_return_0 f k b e m m' hfree =>
      cases WT with
      | wt_normal_state hfn hs hcont henv hdef =>
          exact .wt_return_state (by simp [Val.has_type]) (call_cont_wt _ _ _ hcont)
  | step_return_1 f a k b e m v m' hev hfree =>
      cases WT with
      | wt_normal_state hfn hs hcont henv hdef =>
          cases hs with
          | wt_Sreturn_some hwa =>
              exact .wt_return_state (wt_eval_expr _ _ _ _ _ _ hev _ hwa henv)
                (call_cont_wt _ _ _ hcont)
  | step_label f lbl body k sp e m =>
      cases WT with
      | wt_normal_state hfn hs hcont henv hdef =>
          cases hs with
          | wt_Slabel hb => exact .wt_normal_state hfn hb hcont henv hdef
  | step_goto f lbl k sp e m body k' hfind =>
      cases WT with
      | wt_normal_state hfn hs hcont henv hdef =>
          have hfn' := hfn
          obtain ⟨_, _, hbody⟩ := hfn'
          have hw := wt_find_label _ _ lbl _ _ hbody (.wt_cont_other (call_cont_wt _ _ _ hcont))
          rw [hfind] at hw
          exact .wt_normal_state hfn hw.1 hw.2 henv hdef
  | step_internal_function f args k m m' b e harg halloc he =>
      cases WT with
      | wt_call_state hfd hargs hcont =>
          cases hfd with
          | wt_fundef_internal hfn =>
              subst e
              have hfn' := hfn
              obtain ⟨_, hparams, hbody⟩ := hfn'
              refine .wt_normal_state hfn hbody (.wt_cont_other hcont) ?_ ?_
              · apply wt_env_set_locals
                apply wt_env_set_params
                rw [hparams]
                exact hargs
              · intro id hpos hm
                apply def_set_locals id hpos
                rcases hm with hp | hv
                · exact .inl (def_set_params id hpos _ _ hp)
                · exact .inr hv
  | step_external_function ef args k m t vres m' hcall =>
      cases WT with
      | wt_call_state hfd hargs hcont =>
          exact .wt_return_state (Events.external_call_well_typed_props S hS ef _ _ _ _ _ _ hcall)
            hcont
  | step_return v dst f sp e k m =>
      cases WT with
      | wt_return_state hv hcont =>
          cases hcont with
          | wt_cont_Kcall hfn hk henv hdef hdst =>
              exact .wt_normal_state hfn .wt_Sskip hk (wt_env_set_optvar henv hdst hv)
                (def_env_set_optvar hdef)

include wt_p hS in
theorem subject_reduction_star :
    ∀ st1 t st2, star (Cminor.step S) ge st1 t st2 →
    ∀ (WT : wt_state st1), wt_state st2 := by
  intro st1 t st2 hstar
  induction hstar with
  | star_refl => exact id
  | star_step hs _ _ ih => exact fun WT => ih (subject_reduction wt_p hS _ _ _ hs WT)

include wt_p in
theorem wt_initial_state :
    ∀ S, Cminor.initial_state p S → wt_state S := by
  intro S h
  cases h with
  | initial_state_intro b fd m hmem hsym hfun hsig =>
      have hargs : (proj_sig_args (Cminor.funsig fd)) = [] := by rw [hsig]; rfl
      apply wt_state.wt_call_state (Genv.find_funct_ptr_prop wt_fundef p b fd wt_p hfun)
      · rw [hargs]; trivial
      · rw [hsig]; exact .wt_cont_Kstop

end SUBJECT_REDUCTION

/-! # Safe expressions -/

/-- Function parameters and declared local variables are always defined
  throughout the execution of a function.  The following `known_idents`
  data structure represents the set of those variables, with efficient membership. -/
abbrev known_idents := PTree.t Unit

def is_known (ki : known_idents) (id : ident) :=
  match PTree.get id ki with | some _ => true | none => false

def known_id (f : Cminor.function) : known_idents :=
  let add (ki : known_idents) (id : ident) := PTree.set id () ki
  List.foldl add (List.foldl add PTree.empty f.fn_params) f.fn_vars

/-- A Cminor expression is safe if it always evaluates to a value,
    never causing a run-time error. -/
def safe_unop (op : Cminor.unary_operation) : Bool :=
  match op with
  | .Ointoffloat | .Ointuoffloat | .Ofloatofint | .Ofloatofintu => false
  | .Ointofsingle | .Ointuofsingle | .Osingleofint | .Osingleofintu => false
  | .Olongoffloat | .Olonguoffloat | .Ofloatoflong | .Ofloatoflongu => false
  | .Olongofsingle | .Olonguofsingle | .Osingleoflong | .Osingleoflongu => false
  | _ => true

def safe_binop (op : Cminor.binary_operation) : Bool :=
  match op with
  | .Odiv | .Odivu | .Omod | .Omodu => false
  | .Odivl | .Odivlu | .Omodl | .Omodlu => false
  | .Ocmpl _ | .Ocmplu _ => false
  | _ => true

def safe_expr (ki : known_idents) (a : Cminor.expr) : Bool :=
  match a with
  | .Evar v => is_known ki v
  | .Econst _c => true
  | .Eunop op e1 => safe_unop op && safe_expr ki e1
  | .Ebinop op e1 e2 => safe_binop op && safe_expr ki e1 && safe_expr ki e2
  | .Eload _chunk _e => false

/-! Soundness of `known_id`. -/

theorem known_id_sound_1 :
    ∀ f id x, PTree.get id (known_id f) = some x → id ∈ f.fn_params ∨ id ∈ f.fn_vars := by
  intro f id x H
  have REC : ∀ (l : List ident) (ki : known_idents),
      PTree.get id (List.foldl (fun ki id => PTree.set id () ki) ki l) = some x →
      id ∈ l ∨ PTree.get id ki = some x := by
    intro l
    induction l with
    | nil => intro ki h; exact .inr h
    | cons i l ih =>
        intro ki h
        rcases ih (PTree.set i () ki) h with hm | hget
        · exact .inl (List.mem_cons_of_mem _ hm)
        · by_cases heq : id = i
          · exact .inl (by simp [heq])
          · exact .inr (by simpa [Maps.PTree.gso _ _ _ _ heq] using hget)
  rcases REC _ _ H with hv | hp
  · exact .inr hv
  · rcases REC _ _ hp with hp | hempty
    · exact .inl hp
    · simp [PTree.empty, PTree.get] at hempty

theorem known_id_sound_2 :
    ∀ f id, is_known (known_id f) id = true → id ∈ f.fn_params ∨ id ∈ f.fn_vars := by
  intro f id h
  unfold is_known at h
  cases hg : PTree.get id (known_id f) with
  | none => simp [hg] at h
  | some u => exact known_id_sound_1 _ _ _ hg

-- Lean: the case analyses of `safe_unop`/`safe_binop` (Rocq: `destruct u`, `destruct b` after
-- `InvBooleans`, inline in `eval_safe_expr`).
private theorem safeUnopEval {op : Cminor.unary_operation} (v : val) (h : safe_unop op = true) :
    ∃ v', Cminor.eval_unop op v = some v' := by
  cases op <;> simp [safe_unop] at h <;> exact ⟨_, rfl⟩

private theorem safeBinopEval {op : Cminor.binary_operation} (v1 v2 : val) (m : Mem.mem)
    (h : safe_binop op = true) : ∃ v, Cminor.eval_binop op v1 v2 m = some v := by
  cases op <;> simp [safe_binop] at h <;> exact ⟨_, rfl⟩

/-! Expressions that satisfy `safe_expr` always evaluate to a value. -/

theorem eval_safe_expr :
    ∀ ge f sp e m a,
    def_env f e →
    safe_expr (known_id f) a = true →
    ∃ v, Cminor.eval_expr ge sp e m a v := by
  intro ge f sp e m a hdef hsafe
  induction a with
  | Evar id =>
      have hk : is_known (known_id f) id = true := by simpa [safe_expr] using hsafe
      have hknown := known_id_sound_2 _ _ hk
      unfold is_known at hk
      cases hg : PTree.get id (known_id f) with
      | none => simp [hg] at hk
      | some u =>
          have hpos : 0 < id := PTree.get_pos hg
          obtain ⟨v, hv⟩ := hdef id hpos hknown
          exact ⟨v, .eval_Evar id v hv⟩
  | Econst c =>
      cases c <;> exact ⟨_, .eval_Econst _ _ rfl⟩
  | Eunop op a ih =>
      simp only [safe_expr, Bool.and_eq_true] at hsafe
      obtain ⟨v1, hv1⟩ := ih hsafe.2
      obtain ⟨v, hv⟩ := safeUnopEval v1 hsafe.1
      exact ⟨v, .eval_Eunop op a v1 v hv1 hv⟩
  | Ebinop op a b iha ihb =>
      simp only [safe_expr, Bool.and_eq_true] at hsafe
      obtain ⟨v1, hv1⟩ := iha hsafe.1.2
      obtain ⟨v2, hv2⟩ := ihb hsafe.2
      obtain ⟨v, hv⟩ := safeBinopEval v1 v2 m hsafe.1.1
      exact ⟨v, .eval_Ebinop op a b v1 v2 v hv1 hv2 hv⟩
  | Eload chunk a => simp [safe_expr] at hsafe

end CompCert.Cminortyping

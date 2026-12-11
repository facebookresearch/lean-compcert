/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the GNU Lesser General Public License as        -/
/-  published by the Free Software Foundation, either version 2.1 of   -/
/-  the License, or  (at your option) any later version.               -/
/-  This file is also distributed under the terms of the               -/
/-  INRIA Non-Commercial License Agreement.                            -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.lib.Coqlib
import CompCert.lib.Maps
import CompCert.common.Errors
import CompCert.lean.support.MapsPositive

-- Lean port of CompCert 3.17 common/Unityping.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Unityping

/- A solver for unification constraints. -/

-- Rocq: From Coq Require Import Recdef.
-- Rocq: Require Import Coqlib Maps Errors.
open CompCert.Coqlib CompCert.Maps CompCert.Errors

-- Rocq: Local Open Scope nat_scope.
-- Rocq: Local Open Scope error_monad_scope.

/-! This module provides a solver for sets of unification constraints of the
  following kinds: `T(x) = base-type` or `T(x) = T(y)`.
  The unknowns are the types `T(x)` of every identifier `x`. -/

/-- The interface for base types. -/
structure TYPE_ALGEBRA where
  t : Type
  eq : ∀ (x y : t), Decidable (x = y)
  default : t

/-! The constraint solver. -/

namespace UniSolver

section
variable {T : TYPE_ALGEBRA}

/- The current set of constraints is represented by a record with two components:
- `te_typ`: a partial map from variables to types
- `te_equ`: a list of pairs `(x,y)` of variables, indicating that
  the type of `x` must be equal to the type of `y`.
-/

abbrev constraint : Type := positive × positive

structure typenv (T : TYPE_ALGEBRA) : Type where
  Typenv ::
  te_typ : PTree.t T.t       /- mapping var -> typ -/
  te_equ : List constraint   /- additional equality constraints -/
export typenv (Typenv te_typ te_equ)

def initial : typenv T := { te_typ := PTree.empty, te_equ := [] }

/-- Add the constraint `T(x) = ty`. -/
def set (e : typenv T) (x : positive) (ty : T.t) : res (typenv T) :=
  match PTree.get x e.te_typ with
  | none =>
      OK { te_typ := PTree.set x ty e.te_typ,
           te_equ := e.te_equ }
  | some ty' =>
      match T.eq ty ty' with
      | isTrue _ => OK e
      | isFalse _ => Error (MSG "bad definition/use of variable " :: POS x :: [])

def set_list (e : typenv T) (rl : List positive) (tyl : List T.t) : res (typenv T) :=
  match rl, tyl with
  | [], [] => OK e
  | r1 :: rs, ty1 :: tys => Errors.bind (set e r1 ty1) fun e1 => set_list e1 rs tys
  | _, _ => Error (msg "arity mismatch")

/-- Add the constraint `T(x) = T(y)`.
    The boolean result is `true` if the types of `x` or `y` could be
    made more precise.  Otherwise, `te_typ` does not change and
    `false` is returned. -/
def move (e : typenv T) (r1 r2 : positive) : res (Bool × typenv T) :=
  if r1 = r2 then OK (false, e) else
  match PTree.get r1 e.te_typ, PTree.get r2 e.te_typ with
  | none, none =>
      OK (false, { te_typ := e.te_typ, te_equ := (r1, r2) :: e.te_equ })
  | some ty1, none =>
      OK (true, { te_typ := PTree.set r2 ty1 e.te_typ, te_equ := e.te_equ })
  | none, some ty2 =>
      OK (true, { te_typ := PTree.set r1 ty2 e.te_typ, te_equ := e.te_equ })
  | some ty1, some ty2 =>
      match T.eq ty1 ty2 with
      | isTrue _ => OK (false, e)
      | isFalse _ => Error (MSG "ill-typed move from " :: POS r1 :: MSG " to " :: POS r2 :: [])

/-- Solve the remaining subtyping constraints by iteration. -/
def solve_rec (e : typenv T) (changed : Bool) (q : List constraint) : res (typenv T × Bool) :=
  match q with
  | [] =>
      OK (e, changed)
  | (r1, r2) :: q' =>
      bind2 (move e r1 r2) fun changed1 e1 => solve_rec e1 (changed || changed1) q'

/-! Measuring the state -/

theorem move_shape :
    ∀ (e : typenv T) r1 r2 changed e',
    move e r1 r2 = OK (changed, e') →
    (e'.te_equ = e.te_equ ∨ e'.te_equ = (r1, r2) :: e.te_equ)
    ∧ (changed = true → e'.te_equ = e.te_equ) := by
  intro e r1 r2 changed e' H
  unfold move at H
  split at H
  · cases H; exact ⟨Or.inl rfl, fun _ => rfl⟩
  · split at H
    · cases H; exact ⟨Or.inr rfl, fun h => by cases h⟩
    · cases H; exact ⟨Or.inl rfl, fun _ => rfl⟩
    · cases H; exact ⟨Or.inl rfl, fun _ => rfl⟩
    · split at H
      · cases H; exact ⟨Or.inl rfl, fun _ => rfl⟩
      · cases H

theorem length_move :
    ∀ (e : typenv T) r1 r2 changed e',
    move e r1 r2 = OK (changed, e') →
    e'.te_equ.length + (if changed then 1 else 0) ≤ Nat.succ e.te_equ.length := by
  intro e r1 r2 changed e' H
  obtain ⟨A, B⟩ := move_shape e r1 r2 changed e' H
  cases changed with
  | true => rw [B rfl]; simp
  | false =>
    rcases A with A | A <;> rw [A] <;> simp

theorem length_solve_rec :
    ∀ (q : List constraint) (e : typenv T) ch e' ch',
    solve_rec e ch q = OK (e', ch') →
    e'.te_equ.length + (if ch' && !ch then 1 else 0) ≤ e.te_equ.length + q.length := by
  intro q
  induction q with
  | nil =>
    intro e ch e' ch' H
    simp only [solve_rec] at H; cases H
    cases ch <;> simp
  | cons a q ih =>
    intro e ch e' ch' H
    obtain ⟨r1, r2⟩ := a
    simp only [solve_rec] at H
    obtain ⟨ch0, e0, M, S⟩ := bind2_inversion _ _ _ H
    have A := ih _ _ _ _ S
    have B := length_move _ _ _ _ _ M
    simp only [List.length_cons]
    cases ch' <;> cases ch <;> cases ch0 <;> simp at A B ⊢ <;> omega

def weight_typenv (e : typenv T) : Nat := e.te_equ.length

-- Lean: `h` is used by the termination proof only.
set_option linter.unusedVariables false in
/-- Iterative solving of the remaining constraints -/
def solve_constraints (e : typenv T) : res (typenv T) :=
  match h : solve_rec { te_typ := e.te_typ, te_equ := [] } false e.te_equ with
  | OK (_e', false) => OK e                   /- no more changes, fixpoint reached -/
  | OK (e', true)  => solve_constraints e'    /- one more iteration -/
  | Error msg => Error msg
termination_by weight_typenv e
decreasing_by
  have := length_solve_rec _ _ _ _ _ h
  simp only [weight_typenv, Bool.not_false, Bool.and_self, if_true, List.length_nil] at this ⊢
  omega

/-- Lean: the unfolding equation of `solve_constraints` with a non-dependent `match` (Rocq's
`Function` generates `solve_constraints_equation`). -/
private theorem solve_constraints_eq (e : typenv T) :
    solve_constraints e =
      match solve_rec { te_typ := e.te_typ, te_equ := [] } false e.te_equ with
      | OK (_e', false) => OK e
      | OK (e', true) => solve_constraints e'
      | Error msg => Error msg := by
  rw [solve_constraints]; split <;> (rename_i heq; simp only [heq])

abbrev typassign (T : TYPE_ALGEBRA) := positive → T.t

def makeassign (e : typenv T) : typassign T :=
  fun x => match PTree.get x e.te_typ with | some ty => ty | none => T.default

def solve (e : typenv T) : res (typassign T) :=
  Errors.bind (solve_constraints e) fun e' => OK (makeassign e')

/-! What it means to be a solution -/

def satisf (te : typassign T) (e : typenv T) : Prop :=
   (∀ x ty, PTree.get x e.te_typ = some ty → te x = ty)
 ∧ (∀ x y, (x, y) ∈ e.te_equ → te x = te y)

theorem satisf_initial : ∀ (te : typassign T), satisf te initial := by
  intro te; constructor
  · intro x ty H; rw [initial, PTree.gempty] at H; cases H
  · intro x y H; cases H

/-! Soundness proof -/

theorem set_incr :
    ∀ (te : typassign T) x ty e e', set e x ty = OK e' → satisf te e' → satisf te e := by
  intro te x ty e e' H H0
  unfold set at H
  split at H
  · rename_i E
    cases H
    obtain ⟨A, B⟩ := H0
    refine ⟨?_, B⟩
    intro x0 ty0 h
    apply A
    have : x0 ≠ x := by intro hx; subst hx; rw [E] at h; cases h
    rw [PTree.gso _ _ _ _ this]; exact h
  · split at H
    · cases H; exact H0
    · cases H

-- Rocq: Global Hint Resolve set_incr: ty.

theorem set_sound :
    ∀ (te : typassign T) x ty e e', 0 < x → set e x ty = OK e' → satisf te e' → te x = ty := by
  intro te x ty e e' hx H H0
  obtain ⟨P, Q⟩ := H0
  unfold set at H
  split at H
  · cases H; apply P; exact PTree.gss _ hx _ _
  · rename_i ty' E
    split at H
    · rename_i h _; cases H; rw [P x ty' E, h]
    · cases H

theorem set_list_incr :
    ∀ (te : typassign T) xl tyl e e', set_list e xl tyl = OK e' → satisf te e' → satisf te e := by
  intro te xl
  induction xl with
  | nil =>
    intro tyl e e' H H0
    cases tyl with
    | nil => simp only [set_list] at H; cases H; exact H0
    | cons _ _ => simp only [set_list] at H; cases H
  | cons x xl ih =>
    intro tyl e e' H H0
    cases tyl with
    | nil => simp only [set_list] at H; cases H
    | cons ty tyl =>
      simp only [set_list] at H
      obtain ⟨e1, S, L⟩ := bind_inversion _ _ _ H
      exact set_incr te x ty e e1 S (ih tyl e1 e' L H0)

-- Rocq: Global Hint Resolve set_list_incr: ty.

theorem set_list_sound :
    ∀ (te : typassign T) xl tyl e e', (∀ x, x ∈ xl → 0 < x) →
    set_list e xl tyl = OK e' → satisf te e' → List.map te xl = tyl := by
  intro te xl
  induction xl with
  | nil =>
    intro tyl e e' _ H _
    cases tyl with
    | nil => rfl
    | cons _ _ => simp only [set_list] at H; cases H
  | cons x xl ih =>
    intro tyl e e' hpos H H0
    cases tyl with
    | nil => simp only [set_list] at H; cases H
    | cons ty tyl =>
      simp only [set_list] at H
      obtain ⟨e1, S, L⟩ := bind_inversion _ _ _ H
      simp only [List.map_cons]
      rw [set_sound te x ty e e1 (hpos x (List.mem_cons_self ..)) S
            (set_list_incr te xl tyl e1 e' L H0),
          ih tyl e1 e' (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) L H0]

theorem move_incr :
    ∀ (te : typassign T) e r1 r2 e' changed,
    move e r1 r2 = OK (changed, e') → satisf te e' → satisf te e := by
  intro te e r1 r2 e' changed H H0
  obtain ⟨P, Q⟩ := H0
  unfold move at H
  split at H
  · cases H; exact ⟨P, Q⟩
  · rename_i hne
    split at H
    · cases H
      exact ⟨P, fun x y h => Q x y (List.mem_cons_of_mem _ h)⟩
    · rename_i ty1 E1 E2
      cases H
      refine ⟨?_, Q⟩
      intro x ty h; apply P
      have : x ≠ r2 := by intro hx; subst hx; rw [E2] at h; cases h
      rw [PTree.gso _ _ _ _ this]; exact h
    · rename_i ty2 E1 E2
      cases H
      refine ⟨?_, Q⟩
      intro x ty h; apply P
      have : x ≠ r1 := by intro hx; subst hx; rw [E1] at h; cases h
      rw [PTree.gso _ _ _ _ this]; exact h
    · split at H
      · cases H; exact ⟨P, Q⟩
      · cases H

-- Rocq: Global Hint Resolve move_incr: ty.

theorem move_sound :
    ∀ (te : typassign T) e r1 r2 e' changed, 0 < r1 → 0 < r2 →
    move e r1 r2 = OK (changed, e') → satisf te e' → te r1 = te r2 := by
  intro te e r1 r2 e' changed h1 h2 H H0
  obtain ⟨P, Q⟩ := H0
  unfold move at H
  split at H
  · rename_i h; rw [h]
  · rename_i hne
    split at H
    · cases H; exact Q r1 r2 (List.mem_cons_self ..)
    · rename_i ty1 E1 E2
      cases H
      rw [P r1 ty1 (by simp only; rw [PTree.gso _ _ _ _ hne]; exact E1),
          P r2 ty1 (PTree.gss _ h2 _ _)]
    · rename_i ty2 E1 E2
      cases H
      rw [P r1 ty2 (PTree.gss _ h1 _ _),
          P r2 ty2 (by simp only; rw [PTree.gso _ _ _ _ (Ne.symm hne)]; exact E2)]
    · rename_i ty1 ty2 E1 E2
      split at H
      · rename_i h _; cases H; rw [P r1 ty1 E1, P r2 ty2 E2, h]
      · cases H

theorem solve_rec_incr :
    ∀ (te : typassign T) q e changed e' changed',
    solve_rec e changed q = OK (e', changed') → satisf te e' → satisf te e := by
  intro te q
  induction q with
  | nil => intro e changed e' changed' H H0; simp only [solve_rec] at H; cases H; exact H0
  | cons a q ih =>
    intro e changed e' changed' H H0
    obtain ⟨r1, r2⟩ := a
    simp only [solve_rec] at H
    obtain ⟨ch1, e1, M, S⟩ := bind2_inversion _ _ _ H
    exact move_incr te e r1 r2 e1 ch1 M (ih _ _ _ _ S H0)

theorem solve_rec_sound :
    ∀ (te : typassign T) r1 r2 q e changed e' changed',
    (∀ x y, (x, y) ∈ q → 0 < x ∧ 0 < y) →
    solve_rec e changed q = OK (e', changed') → (r1, r2) ∈ q → satisf te e' →
    te r1 = te r2 := by
  intro te r1 r2 q
  induction q with
  | nil => intro e changed e' changed' _ _ H0; cases H0
  | cons a q ih =>
    intro e changed e' changed' hpos H H0 H1
    obtain ⟨r3, r4⟩ := a
    simp only [solve_rec] at H
    obtain ⟨ch1, e1, M, S⟩ := bind2_inversion _ _ _ H
    cases H0 with
    | head =>
      have := hpos r1 r2 (List.mem_cons_self ..)
      exact move_sound te e r1 r2 e1 ch1 this.1 this.2 M (solve_rec_incr te q e1 _ e' changed' S H1)
    | tail _ h =>
      exact ih e1 _ e' changed' (fun x y hxy => hpos x y (List.mem_cons_of_mem _ hxy)) S h H1

theorem move_false :
    ∀ (e : typenv T) r1 r2 e',
    move e r1 r2 = OK (false, e') →
    e'.te_typ = e.te_typ ∧ makeassign e r1 = makeassign e r2 := by
  intro e r1 r2 e' H
  unfold move at H
  split at H
  · rename_i h; cases H; rw [h]; exact ⟨rfl, rfl⟩
  · unfold makeassign
    split at H
    · rename_i E1 E2; cases H; refine ⟨rfl, ?_⟩; simp only [E1, E2]
    · cases H
    · cases H
    · rename_i ty1 ty2 E1 E2
      split at H
      · rename_i h _; cases H; refine ⟨rfl, ?_⟩; simp only [E1, E2, h]
      · cases H

theorem solve_rec_false :
    ∀ r1 r2 (q : List constraint) (e : typenv T) changed e',
    solve_rec e changed q = OK (e', false) →
    changed = false ∧
    ((r1, r2) ∈ q → makeassign e r1 = makeassign e r2) := by
  intro r1 r2 q
  induction q with
  | nil =>
    intro e changed e' H
    simp only [solve_rec] at H; cases H
    exact ⟨rfl, fun h => by cases h⟩
  | cons a q ih =>
    intro e changed e' H
    obtain ⟨r3, r4⟩ := a
    simp only [solve_rec] at H
    obtain ⟨x, e0, M, S⟩ := bind2_inversion _ _ _ H
    obtain ⟨P, Q⟩ := ih _ _ _ S
    cases changed with
    | true => simp at P
    | false =>
    cases x with
    | true => simp at P
    | false =>
    obtain ⟨U, V⟩ := move_false e r3 r4 e0 M
    refine ⟨rfl, ?_⟩
    intro A
    cases A with
    | head => exact V
    | tail _ A =>
      have := Q A
      unfold makeassign at this ⊢
      rw [U] at this; exact this

/-- Lean: the equality constraints left by `solve_rec` come from its arguments (used for the
positivity premises, ADAPTATIONS D2). -/
private theorem solve_rec_equ :
    ∀ (q : List constraint) (e : typenv T) ch e' ch',
    solve_rec e ch q = OK (e', ch') → ∀ c, c ∈ e'.te_equ → c ∈ e.te_equ ∨ c ∈ q := by
  intro q
  induction q with
  | nil => intro e ch e' ch' H c h; simp only [solve_rec] at H; cases H; exact Or.inl h
  | cons a q ih =>
    intro e ch e' ch' H c h
    obtain ⟨r1, r2⟩ := a
    simp only [solve_rec] at H
    obtain ⟨ch1, e1, M, S⟩ := bind2_inversion _ _ _ H
    rcases ih _ _ _ _ S c h with h1 | h1
    · obtain ⟨A, _⟩ := move_shape e r1 r2 ch1 e1 M
      rcases A with A | A <;> rw [A] at h1
      · exact Or.inl h1
      · cases h1 with
        | head => exact Or.inr (List.mem_cons_self ..)
        | tail _ h1 => exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)

theorem solve_constraints_incr :
    ∀ (te : typassign T) (e : typenv T) e', (∀ x y, (x, y) ∈ e.te_equ → 0 < x ∧ 0 < y) →
    solve_constraints e = OK e' → satisf te e' → satisf te e := by
  intro te e
  induction e using solve_constraints.induct with
  | case1 e e₀ h =>
    intro e' _ H H0
    rw [solve_constraints_eq, h] at H; cases H; exact H0
  | case2 e e₁ h ih =>
    intro e' hpos H H0
    rw [solve_constraints_eq, h] at H
    have hpos' : ∀ x y, (x, y) ∈ e₁.te_equ → 0 < x ∧ 0 < y := by
      intro x y hxy
      rcases solve_rec_equ _ _ _ _ _ h _ hxy with h1 | h1
      · cases h1
      · exact hpos x y h1
    obtain ⟨A, B⟩ := solve_rec_incr te e.te_equ _ false e₁ true h (ih e' hpos' H H0)
    refine ⟨A, ?_⟩
    intro x y hxy
    exact solve_rec_sound te x y e.te_equ _ false e₁ true hpos h hxy (ih e' hpos' H H0)
  | case3 e msg h =>
    intro e' _ H _
    rw [solve_constraints_eq, h] at H; cases H

theorem solve_constraints_sound :
    ∀ (e : typenv T) e', solve_constraints e = OK e' → satisf (makeassign e') e' := by
  intro e
  induction e using solve_constraints.induct with
  | case1 e e₀ h =>
    intro e' H
    rw [solve_constraints_eq, h] at H; cases H
    constructor
    · intro x ty hx; unfold makeassign; rw [hx]
    · intro x y hxy
      exact (solve_rec_false x y _ _ _ _ h).2 hxy
  | case2 e e₁ h ih =>
    intro e' H
    rw [solve_constraints_eq, h] at H
    exact ih e' H
  | case3 e msg h =>
    intro e' H
    rw [solve_constraints_eq, h] at H; cases H

theorem solve_sound :
    ∀ (e : typenv T) te, (∀ x y, (x, y) ∈ e.te_equ → 0 < x ∧ 0 < y) →
    solve e = OK te → satisf te e := by
  intro e te hpos H
  unfold solve at H
  obtain ⟨e', S, E⟩ := bind_inversion _ _ _ H
  cases E
  exact solve_constraints_incr _ e e' hpos S (solve_constraints_sound e e' S)

/-! Completeness proof -/

theorem set_complete :
    ∀ (te : typassign T) e x ty,
    satisf te e → te x = ty → ∃ e', set e x ty = OK e' ∧ satisf te e' := by
  intro te e x ty H H0
  obtain ⟨P, Q⟩ := H
  unfold set
  split
  · rename_i E
    refine ⟨_, rfl, ?_, Q⟩
    intro x0 ty0 H1
    simp only at H1
    by_cases hx0 : x0 = 0
    · subst hx0; rw [PTree.get_zero] at H1; cases H1
    · rw [PTree.gsspec _ (Nat.pos_of_ne_zero hx0)] at H1
      split at H1
      · rename_i h; cases H1; rw [h, H0]
      · exact P x0 ty0 H1
  · rename_i ty1 E
    have : ty1 = ty := by rw [← P x ty1 E, H0]
    subst this
    refine ⟨e, ?_, P, Q⟩
    split
    · rfl
    · rename_i h _; exact absurd rfl h

theorem set_list_complete :
    ∀ (te : typassign T) xl tyl e,
    satisf te e → List.map te xl = tyl →
    ∃ e', set_list e xl tyl = OK e' ∧ satisf te e' := by
  intro te xl
  induction xl with
  | nil => intro tyl e H H0; subst H0; exact ⟨e, rfl, H⟩
  | cons a xl ih =>
    intro tyl e H H0
    subst H0
    obtain ⟨e1, P, Q⟩ := set_complete te e a (te a) H rfl
    obtain ⟨e2, U, V⟩ := ih (List.map te xl) e1 Q rfl
    refine ⟨e2, ?_, V⟩
    simp only [List.map_cons, set_list, P, Errors.bind]; exact U

theorem move_complete :
    ∀ (te : typassign T) e r1 r2,
    satisf te e → te r1 = te r2 →
    ∃ changed e', move e r1 r2 = OK (changed, e') ∧ satisf te e' := by
  intro te e r1 r2 H H0
  obtain ⟨P, Q⟩ := H
  have Q' : ∀ x y, (x, y) ∈ (r1, r2) :: e.te_equ → te x = te y := by
    intro x y h
    cases h with
    | head => exact H0
    | tail _ h => exact Q x y h
  unfold move
  split
  · exact ⟨_, _, rfl, P, Q⟩
  · split
    · exact ⟨_, _, rfl, P, Q'⟩
    · rename_i ty1 E1 E2
      refine ⟨_, _, rfl, ?_, Q⟩
      intro x ty h
      simp only at h
      by_cases hx : x = 0
      · subst hx; rw [PTree.get_zero] at h; cases h
      · rw [PTree.gsspec _ (Nat.pos_of_ne_zero hx)] at h
        split at h
        · rename_i hxr; cases h; rw [hxr, ← H0]; exact P r1 ty1 E1
        · exact P x ty h
    · rename_i ty2 E1 E2
      refine ⟨_, _, rfl, ?_, Q⟩
      intro x ty h
      simp only at h
      by_cases hx : x = 0
      · subst hx; rw [PTree.get_zero] at h; cases h
      · rw [PTree.gsspec _ (Nat.pos_of_ne_zero hx)] at h
        split at h
        · rename_i hxr; cases h; rw [hxr, H0]; exact P r2 ty2 E2
        · exact P x ty h
    · rename_i ty1 ty2 E1 E2
      have : ty1 = ty2 := by rw [← P r1 ty1 E1, ← P r2 ty2 E2, H0]
      subst this
      refine ⟨false, e, ?_, P, Q⟩
      split
      · rfl
      · rename_i h _; exact absurd rfl h

theorem solve_rec_complete :
    ∀ (te : typassign T) q e changed,
    satisf te e →
    (∀ r1 r2, (r1, r2) ∈ q → te r1 = te r2) →
    ∃ e' changed', solve_rec e changed q = OK (e', changed') ∧ satisf te e' := by
  intro te q
  induction q with
  | nil => intro e changed H _; exact ⟨e, changed, rfl, H⟩
  | cons a q ih =>
    intro e changed H H0
    obtain ⟨r1, r2⟩ := a
    obtain ⟨changed1, e1, A, B⟩ := move_complete te e r1 r2 H (H0 r1 r2 (List.mem_cons_self ..))
    obtain ⟨e', changed', C, D⟩ := ih e1 (changed || changed1) B
      (fun x y h => H0 x y (List.mem_cons_of_mem _ h))
    refine ⟨e', changed', ?_, D⟩
    simp only [solve_rec, A, bind2]; exact C

theorem solve_constraints_complete :
    ∀ (te : typassign T) e, satisf te e → ∃ e', solve_constraints e = OK e' ∧ satisf te e' := by
  intro te e
  induction e using solve_constraints.induct with
  | case1 e e₀ h =>
    intro H; refine ⟨e, ?_, H⟩
    rw [solve_constraints_eq, h]
  | case2 e e₁ h ih =>
    intro H
    obtain ⟨e1, changed1, P, Q⟩ := solve_rec_complete te e.te_equ
      { te_typ := e.te_typ, te_equ := [] } false ⟨H.1, fun _ _ h => by cases h⟩ H.2
    rw [h] at P; cases P
    obtain ⟨e', U, V⟩ := ih Q
    refine ⟨e', ?_, V⟩
    rw [solve_constraints_eq, h]; exact U
  | case3 e msg h =>
    intro H
    obtain ⟨e1, changed1, P, Q⟩ := solve_rec_complete te e.te_equ
      { te_typ := e.te_typ, te_equ := [] } false ⟨H.1, fun _ _ h => by cases h⟩ H.2
    rw [h] at P; cases P

theorem solve_complete :
    ∀ (te : typassign T) e, satisf te e → ∃ te', solve e = OK te' := by
  intro te e H
  obtain ⟨e', P, _⟩ := solve_constraints_complete te e H
  refine ⟨makeassign e', ?_⟩
  unfold solve; rw [P]; rfl

end

end UniSolver

end CompCert.Unityping

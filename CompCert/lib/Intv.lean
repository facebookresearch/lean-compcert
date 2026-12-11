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

-- Lean port of CompCert 3.17 lib/Intv.v; differences: see docs/mirror/ADAPTATIONS.md

/-! Definitions and theorems about semi-open integer intervals -/

namespace CompCert.Intv

-- Rocq: From Coq Require Import Zwf Program.Wf Recdef.
-- Rocq: Require Import Coqlib.
open CompCert.Coqlib

abbrev interv : Type := Int × Int

/-! # Membership -/

def In (x : Int) (i : interv) : Prop := i.1 ≤ x ∧ x < i.2

instance In_dec :
    ∀ x i, Decidable (In x i) := by
  intro x i
  unfold In
  exact inferInstance

theorem notin_range :
    ∀ x i,
    x < i.1 ∨ x ≥ i.2 → ¬In x i := by
  unfold In; intros; omega

theorem range_notin :
    ∀ x i,
    ¬In x i → i.1 < i.2 → x < i.1 ∨ x ≥ i.2 := by
  unfold In; intros; omega

/-! # Emptyness -/

def empty (i : interv) : Prop := i.1 ≥ i.2

instance empty_dec :
    ∀ i, Decidable (empty i) := by
  intro i
  unfold empty
  exact inferInstance

theorem is_notempty :
    ∀ i, i.1 < i.2 → ¬empty i := by
  unfold empty; intros; omega

theorem empty_notin :
    ∀ x i, empty i → ¬In x i := by
  unfold empty In; intros; omega

theorem in_notempty :
    ∀ x i, In x i → ¬empty i := by
  unfold empty In; intros; omega

/-! # Disjointness -/

def disjoint (i j : interv) : Prop :=
  ∀ x, In x i → ¬In x j

theorem disjoint_sym :
    ∀ i j, disjoint i j → disjoint j i := by
  intro i j H x h1 h2
  exact H x h2 h1

theorem empty_disjoint_r :
    ∀ i j, empty j → disjoint i j := by
  intro i j H x _
  exact empty_notin x j H

theorem empty_disjoint_l :
    ∀ i j, empty i → disjoint i j := by
  intro i j H
  apply disjoint_sym
  exact empty_disjoint_r j i H

theorem disjoint_range :
    ∀ i j,
    i.2 ≤ j.1 ∨ j.2 ≤ i.1 → disjoint i j := by
  unfold disjoint In; intros; omega

theorem range_disjoint :
    ∀ i j,
    disjoint i j →
    empty i ∨ empty j ∨ i.2 ≤ j.1 ∨ j.2 ≤ i.1 := by
  unfold disjoint empty
  intro i j H
  by_cases h1 : i.1 < i.2
  · by_cases h2 : j.1 < j.2
    · right; right
      by_cases h3 : i.1 < j.1
      /- Case 1: i starts to the left of j. -/
      · by_cases h4 : i.2 ≤ j.1
        /- Case 1.1: i ends to the left of j, OK -/
        · exact Or.inl h4
        /- Case 1.2: i ends to the right of j's start, not disjoint. -/
        · exact absurd ⟨by omega, by omega⟩ (H j.1 ⟨by omega, by omega⟩)
      /- Case 2: j starts to the left of i -/
      · by_cases h4 : j.2 ≤ i.1
        /- Case 2.1: j ends to the left of i, OK -/
        · exact Or.inr h4
        /- Case 2.2: j ends to the right of i's start, not disjoint. -/
        · exact absurd ⟨by omega, by omega⟩ (H i.1 ⟨by omega, by omega⟩)
    · right; left; omega
  · left; omega

theorem range_disjoint' :
    ∀ i j,
    disjoint i j → i.1 < i.2 → j.1 < j.2 →
    i.2 ≤ j.1 ∨ j.2 ≤ i.1 := by
  intro i j H h1 h2
  rcases range_disjoint i j H with h | h | h
  · unfold empty at h; omega
  · unfold empty at h; omega
  · exact h

instance disjoint_dec :
    ∀ i j, Decidable (disjoint i j) := by
  intro i j
  if h1 : empty i then exact isTrue (empty_disjoint_l i j h1)
  else if h2 : empty j then exact isTrue (empty_disjoint_r i j h2)
  else if h3 : i.2 ≤ j.1 then exact isTrue (disjoint_range i j (Or.inl h3))
  else if h4 : j.2 ≤ i.1 then exact isTrue (disjoint_range i j (Or.inr h4))
  else
    exact isFalse (fun H => by
      rcases range_disjoint i j H with h | h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
      · exact h4 h)

/-! # Shifting an interval by some amount -/

def shift (i : interv) (delta : Int) : interv := (i.1 + delta, i.2 + delta)

theorem in_shift :
    ∀ x i delta,
    In x i → In (x + delta) (shift i delta) := by
  unfold shift In; intros; simp only; omega

theorem in_shift_inv :
    ∀ x i delta,
    In x (shift i delta) → In (x - delta) i := by
  unfold shift In; intros; simp only at *; omega

/-! # Enumerating the elements of an interval -/

section ELEMENTS

variable (lo : Int)

-- Lean: Rocq's `Function ... {wf (Zwf lo) hi}` is a `def` with `termination_by` on the measure
-- `hi - lo` (Rocq's `Zwf lo`).
def elements_rec (hi : Int) : List Int :=
  if lo < hi then (hi-1) :: elements_rec (hi-1) else []
termination_by (hi - lo).toNat
decreasing_by omega

theorem In_elements_rec :
    ∀ hi x,
    x ∈ elements_rec lo hi ↔ lo ≤ x ∧ x < hi := by
  intro hi x
  induction hi using elements_rec.induct lo with
  | case1 hi h IHl =>
      rw [elements_rec, if_pos h, List.mem_cons, IHl]
      omega
  | case2 hi h =>
      rw [elements_rec, if_neg h]
      simp only [List.not_mem_nil, false_iff]
      omega

end ELEMENTS

def elements (i : interv) : List Int :=
  elements_rec i.1 i.2

theorem in_elements :
    ∀ x i,
    In x i → x ∈ elements i := by
  intro x i H
  unfold elements; rw [In_elements_rec]; exact H

theorem elements_in :
    ∀ x i,
    x ∈ elements i → In x i := by
  unfold elements; intro x i H
  rw [In_elements_rec] at H; exact H

/-! # Checking properties on all elements of an interval -/

section FORALL

variable (P Q : Int → Prop)
-- Lean: Rocq's `{P x} + {Q x}` is a `PSum`.
variable (f : ∀ (x : Int), PSum (P x) (Q x))
variable (lo : Int)

-- Lean: Rocq's `Program Fixpoint ... {wf (Zwf lo) hi}` is a `def` with `termination_by` on the
-- measure `hi - lo`; Rocq's `{A} + {B}` is a `PSum`, and the obligations are proved inline.
def forall_rec (hi : Int) :
    PSum (∀ x, lo ≤ x ∧ x < hi → P x)
         (∃ x, (lo ≤ x ∧ x < hi) ∧ Q x) :=
  if h : lo < hi then
    match f (hi - 1) with
    | .inl p =>
        match forall_rec (hi - 1) with
        | .inl a => .inl (fun x hx => by
            by_cases EITHER : x = hi - 1
            · subst EITHER; exact p
            · exact a x ⟨hx.1, by omega⟩)
        | .inr e => .inr (by
            obtain ⟨w, hw, q⟩ := e
            exact ⟨w, ⟨hw.1, by omega⟩, q⟩)
    | .inr q => .inr ⟨hi - 1, ⟨by omega, by omega⟩, q⟩
  else
    .inl (fun x hx => absurd hx (by omega))
termination_by (hi - lo).toNat
decreasing_by omega

end FORALL

def forall_dec
       (P Q : Int → Prop) (f : ∀ (x : Int), PSum (P x) (Q x)) (i : interv) :
       PSum (∀ x, In x i → P x) (∃ x, In x i ∧ Q x) :=
 forall_rec P Q f i.1 i.2

/-! # Folding a function over all elements of an interval -/

section FOLD

variable {A : Type}
variable (f : Int → A → A)
variable (lo : Int)
variable (a : A)

-- Lean: Rocq's `Function ... {wf (Zwf lo) hi}` is a `def` with `termination_by` on the measure
-- `hi - lo`.
def fold_rec (hi : Int) : A :=
  if lo < hi then f (hi - 1) (fold_rec (hi - 1)) else a
termination_by (hi - lo).toNat
decreasing_by omega

theorem fold_rec_elements :
    ∀ hi, fold_rec f lo a hi = List.foldr f a (elements_rec lo hi) := by
  intro hi
  induction hi using fold_rec.induct lo with
  | case1 hi h IH =>
      rw [fold_rec, elements_rec, if_pos h, if_pos h, List.foldr_cons, IH]
  | case2 hi h =>
      rw [fold_rec, elements_rec, if_neg h, if_neg h, List.foldr_nil]

end FOLD

def fold {A : Type} (f : Int → A → A) (a : A) (i : interv) : A :=
  fold_rec f i.1 a i.2

theorem fold_elements :
    ∀ {A : Type} (f : Int → A → A) a i,
    fold f a i = List.foldr f a (elements i) := by
  intro A f a i
  unfold fold elements; apply fold_rec_elements

/-! Hints -/

-- Rocq: Global Hint Resolve
-- Rocq:   notin_range range_notin
-- Rocq:   is_notempty empty_notin in_notempty
-- Rocq:   disjoint_sym empty_disjoint_r empty_disjoint_l
-- Rocq:   disjoint_range
-- Rocq:   in_shift in_shift_inv
-- Rocq:   in_elements elements_in : intv.

end CompCert.Intv

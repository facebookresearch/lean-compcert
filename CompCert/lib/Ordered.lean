/- *********************************************************************-/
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
/- *********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.lib.Coqlib
import CompCert.lib.Maps
import CompCert.lib.Integers

-- Lean port of CompCert 3.17 lib/Ordered.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Ordered

/-! Constructions of ordered types, for use with the `FSet` functors
  for finite sets and the `FMap` functors for finite maps. -/

-- Rocq: From Coq Require Import FSets.   (Lean: see the block below)
-- Rocq: Require Import Coqlib Maps Integers.
open CompCert.Coqlib CompCert.Maps CompCert.Integers

/-! Lean: the Rocq standard library's `OrderedType` interface (`Coq.Structures.OrderedType`,
which Rocq gets through `FSets`), used by this file's `<: OrderedType` modules. Lean-only
declarations (Lean core has no such interface); the `Module Type` is a structure
(CONVENTIONS §5). -/

/-- Lean: Rocq's `Compare lt eq x y` (standard library, `OrderedType`). -/
inductive Compare {X : Type} (lt eq : X → X → Prop) (x y : X) : Type where
  | LT : lt x y → Compare lt eq x y
  | EQ : eq x y → Compare lt eq x y
  | GT : lt y x → Compare lt eq x y

/-- Lean: Rocq's `Module Type OrderedType` (standard library). -/
structure OrderedType : Type 1 where
  t : Type
  eq : t → t → Prop
  lt : t → t → Prop
  eq_refl : ∀ x : t, eq x x
  eq_sym : ∀ x y : t, eq x y → eq y x
  eq_trans : ∀ x y z : t, eq x y → eq y z → eq x z
  lt_trans : ∀ x y z : t, lt x y → lt y z → lt x z
  lt_not_eq : ∀ x y : t, lt x y → ¬ eq x y
  compare : ∀ x y : t, Compare lt eq x y
  eq_dec : ∀ x y : t, Decidable (eq x y)

-- Rocq: Create HintDb ordered_type.

/-! The ordered type of positive numbers -/

namespace OrderedPositive

abbrev t := positive
def eq (x y : t) := x = y
abbrev lt := Plt

theorem eq_refl : ∀ x : t, eq x x := fun _ => rfl
theorem eq_sym : ∀ x y : t, eq x y → eq y x := fun _ _ h => Eq.symm h
theorem eq_trans : ∀ x y z : t, eq x y → eq y z → eq x z := fun _ _ _ h1 h2 => Eq.trans h1 h2
theorem lt_trans : ∀ x y z : t, lt x y → lt y z → lt x z := Plt_trans
theorem lt_not_eq : ∀ x y : t, lt x y → ¬ eq x y := Plt_ne
def compare (x y : t) : Compare lt eq x y :=
  if h1 : x < y then .LT h1
  else if h2 : x = y then .EQ h2
  else .GT (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2))

def eq_dec : ∀ x y, Decidable (eq x y) := peq

/-- Lean: Rocq's `OrderedPositive <: OrderedType`. -/
def instOrderedType : OrderedType :=
  { t, eq, lt, eq_refl, eq_sym, eq_trans, lt_trans, lt_not_eq, compare, eq_dec }

end OrderedPositive

/-! The ordered type of integers -/

namespace OrderedZ

abbrev t := _root_.Int
def eq (x y : t) := x = y
def lt (x y : t) : Prop := x < y

theorem eq_refl : ∀ x : t, eq x x := fun _ => rfl
theorem eq_sym : ∀ x y : t, eq x y → eq y x := fun _ _ h => Eq.symm h
theorem eq_trans : ∀ x y z : t, eq x y → eq y z → eq x z := fun _ _ _ h1 h2 => Eq.trans h1 h2
theorem lt_trans : ∀ x y z : t, lt x y → lt y z → lt x z := fun _ _ _ h1 h2 => Int.lt_trans h1 h2
theorem lt_not_eq : ∀ x y : t, lt x y → ¬ eq x y := by
  intro x y h e; unfold eq at e; subst e; exact Int.lt_irrefl _ h
def compare (x y : t) : Compare lt eq x y :=
  if h1 : x < y then .LT h1
  else if h2 : x = y then .EQ h2
  else .GT (_root_.Int.lt_iff_le_and_ne.mpr ⟨_root_.Int.not_lt.mp h1, Ne.symm h2⟩)

def eq_dec : ∀ x y, Decidable (eq x y) := zeq

/-- Lean: Rocq's `OrderedZ <: OrderedType`. -/
def instOrderedType : OrderedType :=
  { t, eq, lt, eq_refl, eq_sym, eq_trans, lt_trans, lt_not_eq, compare, eq_dec }

end OrderedZ

/-! The ordered type of machine integers -/

namespace OrderedInt

abbrev t := Int.int
def eq (x y : t) := x = y
def lt (x y : t) : Prop := Int.unsigned x < Int.unsigned y

theorem eq_refl : ∀ x : t, eq x x := fun _ => rfl
theorem eq_sym : ∀ x y : t, eq x y → eq y x := fun _ _ h => Eq.symm h
theorem eq_trans : ∀ x y z : t, eq x y → eq y z → eq x z := fun _ _ _ h1 h2 => Eq.trans h1 h2
theorem lt_trans : ∀ x y z : t, lt x y → lt y z → lt x z := by
  unfold lt; intros; omega
theorem lt_not_eq : ∀ x y : t, lt x y → ¬ eq x y := by
  unfold lt eq; intro x y h e; subst e; omega
def compare (x y : t) : Compare lt eq x y :=
  if h1 : Int.unsigned x < Int.unsigned y then .LT h1
  else if h2 : x = y then .EQ h2
  else .GT (by
    have : Int.unsigned x ≠ Int.unsigned y := by
      intro e
      apply h2
      simp only [Int.unsigned, Wrd.unsigned, Int.ofNat_inj] at e
      exact BitVec.eq_of_toNat_eq e
    unfold lt; omega)

def eq_dec : ∀ x y, Decidable (eq x y) := Int.eq_dec

/-- Lean: Rocq's `OrderedInt <: OrderedType`. -/
def instOrderedType : OrderedType :=
  { t, eq, lt, eq_refl, eq_sym, eq_trans, lt_trans, lt_not_eq, compare, eq_dec }

end OrderedInt

/-! Indexed types (those that inject into `positive`) are ordered. -/

namespace OrderedIndexed

/-! Lean: the functor `Module OrderedIndexed(A: INDEXED_TYPE)` is a section over
`A : INDEXED_TYPE` (CONVENTIONS §5). -/
section
variable (A : INDEXED_TYPE)

abbrev t := A.t
def eq (x y : t A) := x = y
def lt (x y : t A) : Prop := Plt (A.index x) (A.index y)

theorem eq_refl : ∀ x : t A, eq A x x := fun _ => rfl
theorem eq_sym : ∀ x y : t A, eq A x y → eq A y x := fun _ _ h => Eq.symm h
theorem eq_trans : ∀ x y z : t A, eq A x y → eq A y z → eq A x z :=
  fun _ _ _ h1 h2 => Eq.trans h1 h2

theorem lt_trans : ∀ x y z : t A, lt A x y → lt A y z → lt A x z := by
  unfold lt; intro x y z h1 h2; exact Plt_trans _ _ _ h1 h2

theorem lt_not_eq : ∀ x y : t A, lt A x y → ¬ eq A x y := by
  unfold lt eq; intro x y h e
  subst y; exact Plt_strict (A.index x) h

def compare (x y : t A) : Compare (lt A) (eq A) x y :=
  match OrderedPositive.compare (A.index x) (A.index y) with
  | .LT l => .LT l
  | .EQ e => .EQ (A.index_inj x y e)
  | .GT l => .GT l

def eq_dec (x y : t A) : Decidable (eq A x y) :=
  if h : A.index x = A.index y then isTrue (A.index_inj x y h)
  else isFalse (by unfold eq; intro e; subst e; exact h rfl)

/-- Lean: Rocq's `OrderedIndexed(A) <: OrderedType`. -/
def instOrderedType : OrderedType :=
  { t := t A, eq := eq A, lt := lt A, eq_refl := eq_refl A, eq_sym := eq_sym A,
    eq_trans := eq_trans A, lt_trans := lt_trans A, lt_not_eq := lt_not_eq A,
    compare := compare A, eq_dec := eq_dec A }

end

end OrderedIndexed

/-! The product of two ordered types is ordered. -/

namespace OrderedPair

/-! Lean: the functor `Module OrderedPair (A B: OrderedType)` is a section over
`A B : OrderedType` (CONVENTIONS §5). -/
section
variable (A B : OrderedType)

abbrev t := A.t × B.t

def eq (x y : t A B) :=
  A.eq x.1 y.1 ∧ B.eq x.2 y.2

theorem eq_refl : ∀ x : t A B, eq A B x x := by
  intro x; exact ⟨A.eq_refl _, B.eq_refl _⟩

theorem eq_sym : ∀ x y : t A B, eq A B x y → eq A B y x := by
  intro x y ⟨h1, h2⟩; exact ⟨A.eq_sym _ _ h1, B.eq_sym _ _ h2⟩

theorem eq_trans : ∀ x y z : t A B, eq A B x y → eq A B y z → eq A B x z := by
  intro x y z ⟨h1, h2⟩ ⟨h3, h4⟩; exact ⟨A.eq_trans _ _ _ h1 h3, B.eq_trans _ _ _ h2 h4⟩

def lt (x y : t A B) :=
  A.lt x.1 y.1 ∨
  (A.eq x.1 y.1 ∧ B.lt x.2 y.2)

-- Lean: `lt` is compatible with `A.eq` on the left and on the right (inline in Rocq's proof).
private theorem A_lt_eq_r {x y z : A.t} (h1 : A.lt x y) (h2 : A.eq y z) : A.lt x z := by
  cases A.compare x z with
  | LT l => exact l
  | EQ e => exact absurd (A.eq_trans _ _ _ e (A.eq_sym _ _ h2)) (A.lt_not_eq _ _ h1)
  | GT l =>
    exact absurd (A.eq_sym _ _ h2) (A.lt_not_eq _ _ (A.lt_trans _ _ _ l h1))

private theorem A_eq_lt_l {x y z : A.t} (h1 : A.eq x y) (h2 : A.lt y z) : A.lt x z := by
  cases A.compare x z with
  | LT l => exact l
  | EQ e => exact absurd (A.eq_trans _ _ _ (A.eq_sym _ _ h1) e) (A.lt_not_eq _ _ h2)
  | GT l =>
    exact absurd (A.eq_sym _ _ h1) (A.lt_not_eq _ _ (A.lt_trans _ _ _ h2 l))

theorem lt_trans : ∀ x y z : t A B, lt A B x y → lt A B y z → lt A B x z := by
  intro x y z H H0
  rcases H with H1 | ⟨H1, H2⟩ <;> rcases H0 with H3 | ⟨H3, H4⟩
  · exact Or.inl (A.lt_trans _ _ _ H1 H3)
  · exact Or.inl (A_lt_eq_r A H1 H3)
  · exact Or.inl (A_eq_lt_l A H1 H3)
  · exact Or.inr ⟨A.eq_trans _ _ _ H1 H3, B.lt_trans _ _ _ H2 H4⟩

theorem lt_not_eq : ∀ x y : t A B, lt A B x y → ¬ eq A B x y := by
  intro x y H ⟨H1, H2⟩
  rcases H with H3 | ⟨_, H5⟩
  · exact A.lt_not_eq _ _ H3 H1
  · exact B.lt_not_eq _ _ H5 H2

def compare (x y : t A B) : Compare (lt A B) (eq A B) x y :=
  match A.compare x.1 y.1 with
  | .LT l => .LT (Or.inl l)
  | .EQ e =>
    match B.compare x.2 y.2 with
    | .LT l => .LT (Or.inr ⟨e, l⟩)
    | .EQ e' => .EQ ⟨e, e'⟩
    | .GT l => .GT (Or.inr ⟨A.eq_sym _ _ e, l⟩)
  | .GT l => .GT (Or.inl l)

def eq_dec (x y : t A B) : Decidable (eq A B x y) :=
  match A.eq_dec x.1 y.1, B.eq_dec x.2 y.2 with
  | isTrue h1, isTrue h2 => isTrue ⟨h1, h2⟩
  | isTrue _, isFalse h2 => isFalse (fun h => h2 h.2)
  | isFalse h1, _ => isFalse (fun h => h1 h.1)

/-- Lean: Rocq's `OrderedPair(A)(B) <: OrderedType`. -/
def instOrderedType : OrderedType :=
  { t := t A B, eq := eq A B, lt := lt A B, eq_refl := eq_refl A B, eq_sym := eq_sym A B,
    eq_trans := eq_trans A B, lt_trans := lt_trans A B, lt_not_eq := lt_not_eq A B,
    compare := compare A B, eq_dec := eq_dec A B }

end

end OrderedPair

end CompCert.Ordered

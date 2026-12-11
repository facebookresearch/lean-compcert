-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

/-!
# Coinductive predicates as greatest fixed points (Lean-only)

No Rocq counterpart: the Lean kernel accepts no coinductive declarations, so Rocq's
`CoInductive` predicates (`forever`, `forever_N`, `forever_plus`, `forever_silent`,
`forever_silent_N`, `forever_reactive` in `common/Smallstep.v`; the `diverges`-style predicates of
`common/Behaviors.v`) are defined as the greatest fixed point of a monotone predicate transformer
(CONVENTIONS §4, ADAPTATIONS B1), with one constructor-like lemma per Rocq constructor, an
inversion lemma and a coinduction principle. This module provides the generic construction: the
union of all post-fixed predicates, entirely kernel-checked.
-/

namespace CompCert

universe u

def MonotonePred {A : Type u} (F : (A → Prop) → A → Prop) : Prop :=
  ∀ {P Q : A → Prop}, (∀ x, P x → Q x) → ∀ x, F P x → F Q x

/-- Greatest fixed point: the union of all post-fixed predicates. -/
def GreatestFixedPoint {A : Type u} (F : (A → Prop) → A → Prop) (x : A) : Prop :=
  ∃ R : A → Prop, R x ∧ ∀ y, R y → F R y

namespace GreatestFixedPoint

theorem coinduct {A : Type u} {F : (A → Prop) → A → Prop}
    (R : A → Prop) (hpost : ∀ x, R x → F R x) :
    ∀ x, R x → GreatestFixedPoint F x := by
  intro x hx
  exact ⟨R, hx, hpost⟩

theorem unfold {A : Type u} {F : (A → Prop) → A → Prop}
    (hmono : MonotonePred F) {x : A} :
    GreatestFixedPoint F x → F (GreatestFixedPoint F) x := by
  rintro ⟨R, hx, hpost⟩
  exact hmono (fun y hy => ⟨R, hy, hpost⟩) x (hpost x hx)

theorem fold {A : Type u} {F : (A → Prop) → A → Prop}
    (hmono : MonotonePred F) {x : A} :
    F (GreatestFixedPoint F) x → GreatestFixedPoint F x := by
  intro hx
  let R := fun y => GreatestFixedPoint F y ∨ F (GreatestFixedPoint F) y
  have hgfpR : ∀ y, GreatestFixedPoint F y → R y := fun y hy => .inl hy
  have hpost : ∀ y, R y → F R y := by
    intro y hy
    rcases hy with hy | hy
    · exact hmono hgfpR y (unfold hmono hy)
    · exact hmono hgfpR y hy
  exact ⟨R, .inr hx, hpost⟩

theorem fixedPoint {A : Type u} {F : (A → Prop) → A → Prop}
    (hmono : MonotonePred F) {x : A} :
    GreatestFixedPoint F x ↔ F (GreatestFixedPoint F) x :=
  ⟨unfold hmono, fold hmono⟩

end GreatestFixedPoint

end CompCert

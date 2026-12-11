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

-- Lean port of CompCert 3.17 lib/Axioms.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Axioms

universe u v

/-! This file collects some axioms used throughout the CompCert development. -/

-- Rocq: From Coq Require ClassicalFacts FunctionalExtensionality.

/-! # Extensionality axioms -/

/-! The `Require FunctionalExtensionality` gives us functional
    extensionality for dependent function types: -/

-- Lean: a theorem of Lean core (`funext`, proved from `Quot.sound`), not an axiom.
theorem functional_extensionality_dep :
    ∀ {A : Type u} {B : A → Type v} (f g : ∀ x : A, B x),
    (∀ x, f x = g x) → f = g :=
  fun _ _ h => funext h

/-! and, as a corollary, functional extensionality for non-dependent functions:
-/

theorem functional_extensionality :
    ∀ {A : Type u} {B : Type v} (f g : A → B), (∀ x, f x = g x) → f = g :=
  fun f g => functional_extensionality_dep f g

/-! For compatibility with earlier developments, `extensionality`
  is an alias for `functional_extensionality`. -/

theorem extensionality :
    ∀ {A : Type u} {B : Type v} (f g : A → B),  (∀ x, f x = g x) → f = g :=
  @functional_extensionality

/-! # Proof irrelevance -/

/-! We also use proof irrelevance. -/

-- Lean: Rocq's `Axiom proof_irr: ClassicalFacts.proof_irrelevance` (`forall (A: Prop) (a1 a2: A),
-- a1 = a2`) is a theorem: proof irrelevance is definitional in Lean (`proof_irrel`); no axiom.
theorem proof_irr : ∀ {A : Prop} (a1 a2 : A), a1 = a2 :=
  fun _ _ => rfl

-- Rocq: Arguments proof_irr [A].
-- Lean: `A` is implicit in the statement.

end CompCert.Axioms

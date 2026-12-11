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

import CompCert.lib.Axioms

-- Lean port of CompCert 3.17 lib/Wfsimpl.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Wfsimpl

/-! Defining recursive functions by Noetherian induction.  This is a simplified
  interface to the `Wf` module of Coq's standard library, where the functions
  to be defined have non-dependent types, and function extensionality is assumed. -/

-- Rocq: From Coq Require Import Wf_nat.
-- Rocq: Require Import Axioms.
open CompCert.Axioms

-- Rocq: Set Implicit Arguments.
-- Lean: the arguments that Rocq makes implicit (`A`, `B`, `R`) are implicit binders.

section FIX

variable {A B : Type}
variable {R : A → A → Prop}
variable (Rwf : WellFounded R)
variable (F : ∀ (x : A), (∀ (y : A), R y x → B) → B)

-- Lean: Rocq's `Wf.Fix` is Lean core's `WellFounded.fix` (compiled through Lean core's
-- `@[csimp]` equation `WellFounded.fix_eq_fixC`).
def Fix (x : A) : B := WellFounded.fix (C := fun (_ : A) => B) Rwf F x

theorem unroll_Fix :
    ∀ x, Fix Rwf F x = F x (fun (y : A) (_P : R y x) => Fix Rwf F y) := by
  intro x; unfold Fix; exact WellFounded.fix_eq Rwf F x

end FIX

/-! Same, with a nonnegative measure instead of a well-founded ordering -/

section FIXM

variable {A B : Type}
variable (measure : A → Nat)
variable (F : ∀ (x : A), (∀ (y : A), measure y < measure x → B) → B)

-- Lean: Rocq's `well_founded_ltof A measure` is `InvImage.wf measure Nat.lt_wfRel.wf`.
def Fixm (x : A) : B :=
  WellFounded.fix (C := fun (_ : A) => B) (InvImage.wf measure Nat.lt_wfRel.wf) F x

theorem unroll_Fixm :
    ∀ x, Fixm measure F x = F x (fun (y : A) (_P : measure y < measure x) => Fixm measure F y) := by
  intro x; unfold Fixm; exact WellFounded.fix_eq _ F x

end FIXM

end CompCert.Wfsimpl

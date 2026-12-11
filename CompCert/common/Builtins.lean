/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, Collège de France and Inria Paris            -/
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
import CompCert.common.AST
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.common.Values
import CompCert.common.Builtins0
import CompCert.x86.Builtins1

-- Lean port of CompCert 3.17 common/Builtins.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Builtins

/-! Known built-in functions -/

-- Rocq: From Coq Require Import String.

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import AST Integers Floats Values.
-- Rocq: Require Export Builtins0 Builtins1.
open CompCert.Coqlib CompCert.AST CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Builtins0 CompCert.Builtins1
-- Lean: Lean imports are transitive; importers write `open CompCert.Builtins0 CompCert.Builtins1`.

inductive builtin_function : Type where
  | BI_standard (b : standard_builtin)
  | BI_platform (b : platform_builtin)
  deriving Repr, DecidableEq, Inhabited
export builtin_function (BI_standard BI_platform)

-- Lean: `decide equality` is the derived instance (B4).
abbrev eq_builtin_function : ∀ (x y : builtin_function), Decidable (x = y) :=
  inferInstance
-- Rocq: Global Opaque eq_builtin_function.

def builtin_function_sig (b : builtin_function) : signature :=
  match b with
  | BI_standard b => standard_builtin_sig b
  | BI_platform b => platform_builtin_sig b

def builtin_function_sem (b : builtin_function) :
    builtin_sem (sig_res (builtin_function_sig b)) :=
  match b with
  | BI_standard b => standard_builtin_sem b
  | BI_platform b => platform_builtin_sem b

theorem builtin_function_sem_inject : ∀ b vargs vres f vargs',
    builtin_function_sem b vargs = some vres →
    Val.inject_list f vargs vargs' →
    ∃ vres', builtin_function_sem b vargs' = some vres' ∧ Val.inject f vres vres' := by
  intro b vargs vres f vargs' H H0
  have J := (builtin_function_sem b).bs_inject f vargs vargs' H0
  rw [H] at J
  revert J
  cases (builtin_function_sem b).bs_sem vargs' with
  | none => intro J; exact J.elim
  | some vres' => intro J; exact ⟨vres', rfl, J⟩

theorem builtin_function_sem_lessdef : ∀ b vargs vres vargs',
    builtin_function_sem b vargs = some vres →
    Val.lessdef_list vargs vargs' →
    ∃ vres', builtin_function_sem b vargs' = some vres' ∧ Val.lessdef vres vres' := by
  intro b vargs vres vargs' H H0
  have H0' := (val_inject_list_lessdef _ _).mp H0
  obtain ⟨vres', A, B⟩ := builtin_function_sem_inject _ _ _ _ _ H H0'
  exact ⟨vres', A, (val_inject_lessdef _ _).mpr B⟩

def lookup_builtin_function (name : String) (sg : signature) : Option builtin_function :=
  match lookup_builtin standard_builtin_sig name sg standard_builtin_table with
  | some b => some (BI_standard b)
  | none =>
  match lookup_builtin platform_builtin_sig name sg platform_builtin_table with
  | some b => some (BI_platform b)
  | none => none

theorem lookup_builtin_function_sig :
    ∀ name sg b, lookup_builtin_function name sg = some b → builtin_function_sig b = sg := by
  intro name sg b H
  unfold lookup_builtin_function at H
  cases E : lookup_builtin standard_builtin_sig name sg standard_builtin_table with
  | some bs =>
    rw [E] at H; cases H
    exact lookup_builtin_sig standard_builtin_sig _ _ _ _ E
  | none =>
    rw [E] at H
    cases E' : lookup_builtin platform_builtin_sig name sg platform_builtin_table with
    | some bp =>
      rw [E'] at H; cases H
      exact lookup_builtin_sig platform_builtin_sig _ _ _ _ E'
    | none => rw [E'] at H; cases H

end CompCert.Builtins

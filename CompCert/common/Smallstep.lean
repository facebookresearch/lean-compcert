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

import CompCert.common.Events
import CompCert.common.Globalenvs
import CompCert.lib.Integers
import CompCert.lean.support.Coinduction

-- Lean port of CompCert 3.17 common/Smallstep.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Smallstep

/-! Tools for small-step operational semantics -/

/-! This module defines generic operations and theorems over
  the one-step transition relations that are used to specify
  operational semantics in small-step style. -/

-- Rocq: From Coq Require Import Relations Wellfounded.
-- Rocq: Require Import Coqlib Events Globalenvs Integers.

open CompCert.Coqlib CompCert.Events CompCert.Globalenvs CompCert.Integers

-- Rocq: Set Implicit Arguments.

/-! # Closures of transitions relations -/

section CLOSURES

variable {genv : Type}

variable {state : Type}

/-! A one-step transition relation has the following signature.
  It is parameterized by a global environment, which does not
  change during the transition.  It relates the initial state
  of the transition with its final state.  The `trace` parameter
  captures the observable events possibly generated during the
  transition. -/
variable (step : genv → state → Events.trace → state → Prop)

/-- No transitions: stuck state -/
def nostep (ge : genv) (s : state) : Prop :=
  ∀ t s', ¬(step ge s t s')

/-- Zero, one or several transitions.  Also known as Kleene closure,
    or reflexive transitive closure. -/
inductive star (ge : genv) : state → Events.trace → state → Prop where
  | star_refl : ∀ s,
      star ge s Events.E0 s
  | star_step : ∀ {s1 t1 s2 t2 s3 t},
      step ge s1 t1 s2 → star ge s2 t2 s3 → t = t1 ** t2 →
      star ge s1 t s3
export star (star_refl star_step)

variable {step}

theorem star_one :
    ∀ ge s1 t s2, step ge s1 t s2 → star step ge s1 t s2 := by
  intro ge s1 t s2 h
  exact star_step h (star_refl _) (by simp)

theorem star_two :
    ∀ ge s1 t1 s2 t2 s3 t,
    step ge s1 t1 s2 → step ge s2 t2 s3 → t = t1 ** t2 →
    star step ge s1 t s3 := by
  intro ge s1 t1 s2 t2 s3 t h1 h2 ht
  exact star_step h1 (star_one ge _ _ _ h2) ht

theorem star_three :
    ∀ ge s1 t1 s2 t2 s3 t3 s4 t,
    step ge s1 t1 s2 → step ge s2 t2 s3 → step ge s3 t3 s4 → t = t1 ** t2 ** t3 →
    star step ge s1 t s4 := by
  intro ge s1 t1 s2 t2 s3 t3 s4 t h1 h2 h3 ht
  exact star_step h1 (star_two ge _ _ _ _ _ _ h2 h3 rfl) ht

theorem star_four :
    ∀ ge s1 t1 s2 t2 s3 t3 s4 t4 s5 t,
    step ge s1 t1 s2 → step ge s2 t2 s3 →
    step ge s3 t3 s4 → step ge s4 t4 s5 → t = t1 ** t2 ** t3 ** t4 →
    star step ge s1 t s5 := by
  intro ge s1 t1 s2 t2 s3 t3 s4 t4 s5 t h1 h2 h3 h4 ht
  exact star_step h1 (star_three ge _ _ _ _ _ _ _ _ h2 h3 h4 rfl) ht

theorem star_trans :
    ∀ ge s1 t1 s2, star step ge s1 t1 s2 →
    ∀ t2 s3 t, star step ge s2 t2 s3 → t = t1 ** t2 → star step ge s1 t s3 := by
  intro ge s1 t1 s2 h
  induction h with
  | star_refl s => intro t2 s3 t h2 ht; subst ht; simpa using h2
  | star_step hs _ ht ih =>
    intro t2' s3' t h2 ht'
    subst ht ht'
    exact star_step hs (ih _ _ _ h2 rfl) (by simp)

theorem star_left :
    ∀ ge s1 t1 s2 t2 s3 t,
    step ge s1 t1 s2 → star step ge s2 t2 s3 → t = t1 ** t2 →
    star step ge s1 t s3 := by
  intro ge s1 t1 s2 t2 s3 t h1 h2 ht
  exact star_step h1 h2 ht

theorem star_right :
    ∀ ge s1 t1 s2 t2 s3 t,
    star step ge s1 t1 s2 → step ge s2 t2 s3 → t = t1 ** t2 →
    star step ge s1 t s3 := by
  intro ge s1 t1 s2 t2 s3 t h1 h2 ht
  exact star_trans ge _ _ _ h1 _ _ _ (star_one ge _ _ _ h2) ht

theorem star_E0_ind :
    ∀ ge (P : state → state → Prop),
    (∀ s, P s s) →
    (∀ s1 s2 s3, step ge s1 Events.E0 s2 → P s2 s3 → P s1 s3) →
    ∀ s1 s2, star step ge s1 Events.E0 s2 → P s1 s2 := by
  intro ge P hbase hstep s1 s2 h
  generalize ht : (Events.E0 : Events.trace) = t at h
  induction h with
  | star_refl s => exact hbase s
  | @star_step s1 t1 s2 t2 s3 t hs _ heq ih =>
    subst heq
    have h12 : t1 = [] ∧ t2 = [] := List.append_eq_nil_iff.mp ht.symm
    obtain ⟨rfl, rfl⟩ := h12
    exact hstep _ _ _ hs (ih rfl)

/-- One or several transitions.  Also known as the transitive closure. -/
inductive plus (step : genv → state → Events.trace → state → Prop) (ge : genv) :
    state → Events.trace → state → Prop where
  | plus_left : ∀ {s1 t1 s2 t2 s3 t},
      step ge s1 t1 s2 → star step ge s2 t2 s3 → t = t1 ** t2 →
      plus step ge s1 t s3
export plus (plus_left)

theorem plus_one :
    ∀ ge s1 t s2,
    step ge s1 t s2 → plus step ge s1 t s2 := by
  intro ge s1 t s2 h
  exact plus_left h (star_refl _) (by simp)

theorem plus_two :
    ∀ ge s1 t1 s2 t2 s3 t,
    step ge s1 t1 s2 → step ge s2 t2 s3 → t = t1 ** t2 →
    plus step ge s1 t s3 := by
  intro ge s1 t1 s2 t2 s3 t h1 h2 ht
  exact plus_left h1 (star_one ge _ _ _ h2) ht

theorem plus_three :
    ∀ ge s1 t1 s2 t2 s3 t3 s4 t,
    step ge s1 t1 s2 → step ge s2 t2 s3 → step ge s3 t3 s4 → t = t1 ** t2 ** t3 →
    plus step ge s1 t s4 := by
  intro ge s1 t1 s2 t2 s3 t3 s4 t h1 h2 h3 ht
  exact plus_left h1 (star_two ge _ _ _ _ _ _ h2 h3 rfl) ht

theorem plus_four :
    ∀ ge s1 t1 s2 t2 s3 t3 s4 t4 s5 t,
    step ge s1 t1 s2 → step ge s2 t2 s3 →
    step ge s3 t3 s4 → step ge s4 t4 s5 → t = t1 ** t2 ** t3 ** t4 →
    plus step ge s1 t s5 := by
  intro ge s1 t1 s2 t2 s3 t3 s4 t4 s5 t h1 h2 h3 h4 ht
  exact plus_left h1 (star_three ge _ _ _ _ _ _ _ _ h2 h3 h4 rfl) ht

theorem plus_star :
    ∀ ge s1 t s2, plus step ge s1 t s2 → star step ge s1 t s2 := by
  intro ge s1 t s2 h
  cases h with
  | plus_left h1 h2 ht => exact star_step h1 h2 ht

theorem plus_right :
    ∀ ge s1 t1 s2 t2 s3 t,
    star step ge s1 t1 s2 → step ge s2 t2 s3 → t = t1 ** t2 →
    plus step ge s1 t s3 := by
  intro ge s1 t1 s2 t2 s3 t h1 h2 ht
  cases h1 with
  | star_refl => subst ht; exact plus_one ge _ _ _ (by simpa using h2)
  | star_step hs hrest heq =>
    subst ht heq
    exact plus_left hs (star_right ge _ _ _ _ _ _ hrest h2 rfl) (by simp)

theorem plus_left' :
    ∀ ge s1 t1 s2 t2 s3 t,
    step ge s1 t1 s2 → plus step ge s2 t2 s3 → t = t1 ** t2 →
    plus step ge s1 t s3 := by
  intro ge s1 t1 s2 t2 s3 t h1 h2 ht
  exact plus_left h1 (plus_star ge _ _ _ h2) ht

theorem plus_right' :
    ∀ ge s1 t1 s2 t2 s3 t,
    plus step ge s1 t1 s2 → step ge s2 t2 s3 → t = t1 ** t2 →
    plus step ge s1 t s3 := by
  intro ge s1 t1 s2 t2 s3 t h1 h2 ht
  exact plus_right ge _ _ _ _ _ _ (plus_star ge _ _ _ h1) h2 ht

theorem plus_star_trans :
    ∀ ge s1 t1 s2 t2 s3 t,
    plus step ge s1 t1 s2 → star step ge s2 t2 s3 → t = t1 ** t2 →
    plus step ge s1 t s3 := by
  intro ge s1 t1 s2 t2 s3 t h1 h2 ht
  cases h1 with
  | plus_left hs hrest heq =>
    subst ht heq
    exact plus_left hs (star_trans ge _ _ _ hrest _ _ _ h2 rfl) (by simp)

theorem star_plus_trans :
    ∀ ge s1 t1 s2 t2 s3 t,
    star step ge s1 t1 s2 → plus step ge s2 t2 s3 → t = t1 ** t2 →
    plus step ge s1 t s3 := by
  intro ge s1 t1 s2 t2 s3 t h1 h2 ht
  cases h1 with
  | star_refl => subst ht; simpa using h2
  | star_step hs hrest heq =>
    subst ht heq
    exact plus_left hs (star_trans ge _ _ _ hrest _ _ _ (plus_star ge _ _ _ h2) rfl) (by simp)

theorem plus_trans :
    ∀ ge s1 t1 s2 t2 s3 t,
    plus step ge s1 t1 s2 → plus step ge s2 t2 s3 → t = t1 ** t2 →
    plus step ge s1 t s3 := by
  intro ge s1 t1 s2 t2 s3 t h1 h2 ht
  exact plus_star_trans ge _ _ _ _ _ _ h1 (plus_star ge _ _ _ h2) ht

theorem plus_inv :
    ∀ ge s1 t s2,
    plus step ge s1 t s2 →
    step ge s1 t s2 ∨ ∃ s', ∃ t1, ∃ t2, step ge s1 t1 s' ∧ plus step ge s' t2 s2 ∧ t = t1 ** t2 := by
  intro ge s1 t s2 h
  cases h with
  | plus_left hs hrest heq =>
    cases hrest with
    | star_refl => subst heq; left; simpa using hs
    | star_step hs' hrest' heq' =>
      right
      exact ⟨_, _, _, hs, plus_left hs' hrest' heq', heq⟩

theorem star_inv :
    ∀ ge s1 t s2,
    star step ge s1 t s2 →
    (s2 = s1 ∧ t = Events.E0) ∨ plus step ge s1 t s2 := by
  intro ge s1 t s2 h
  cases h with
  | star_refl => left; exact ⟨rfl, rfl⟩
  | star_step hs hrest heq => right; exact plus_left hs hrest heq

theorem plus_ind2 :
    ∀ ge (P : state → Events.trace → state → Prop),
    (∀ s1 t s2, step ge s1 t s2 → P s1 t s2) →
    (∀ s1 t1 s2 t2 s3 t,
     step ge s1 t1 s2 → plus step ge s2 t2 s3 → P s2 t2 s3 → t = t1 ** t2 →
     P s1 t s3) →
    ∀ s1 t s2, plus step ge s1 t s2 → P s1 t s2 := by
  intro ge P hone hmore
  have key : ∀ s1 t s2, star step ge s1 t s2 →
      ∀ s0 t0, step ge s0 t0 s1 → P s0 (t0 ** t) s2 := by
    intro s1 t s2 h
    induction h with
    | star_refl s => intro s0 t0 hs; exact hone _ _ _ (by simpa using hs)
    | star_step hab hbc htt ih =>
      intro s0 t0 hs
      exact hmore _ _ _ _ _ _ hs (plus_left hab hbc htt) (htt ▸ ih _ _ hab) rfl
  intro s1 t s2 h
  cases h with
  | plus_left hs hrest heq => subst heq; exact key _ _ _ hrest _ _ hs

theorem plus_E0_ind :
    ∀ ge (P : state → state → Prop),
    (∀ s1 s2 s3, step ge s1 Events.E0 s2 → star step ge s2 Events.E0 s3 → P s1 s3) →
    ∀ s1 s2, plus step ge s1 Events.E0 s2 → P s1 s2 := by
  intro ge P h s1 s2 hp
  cases hp with
  | plus_left hs hrest heq =>
    rename_i t1 _ t2
    have h12 : t1 = [] ∧ t2 = [] := List.append_eq_nil_iff.mp heq.symm
    obtain ⟨rfl, rfl⟩ := h12
    exact h _ _ _ hs hrest

/-- Counted sequences of transitions -/
inductive starN (step : genv → state → Events.trace → state → Prop) (ge : genv) :
    Nat → state → Events.trace → state → Prop where
  | starN_refl : ∀ s,
      starN step ge 0 s Events.E0 s
  | starN_step : ∀ {n s t t1 s' t2 s''},
      step ge s t1 s' → starN step ge n s' t2 s'' → t = t1 ** t2 →
      starN step ge (n + 1) s t s''
export starN (starN_refl starN_step)

theorem starN_star :
    ∀ ge n s t s', starN step ge n s t s' → star step ge s t s' := by
  intro ge n s t s' h
  induction h with
  | starN_refl s => exact star_refl s
  | starN_step hs _ ht ih => exact star_step hs ih ht

theorem star_starN :
    ∀ ge s t s', star step ge s t s' → ∃ n, starN step ge n s t s' := by
  intro ge s t s' h
  induction h with
  | star_refl s => exact ⟨0, starN_refl s⟩
  | star_step hs _ ht ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, starN_step hs hn ht⟩

/-! Infinitely many transitions -/

/-! Lean: Rocq's `CoInductive` predicates are greatest fixed points (`lean/support/Coinduction`,
ADAPTATIONS B1): for each one, a private generating function, the definition, one lemma per Rocq
constructor (with the constructor's name), and the Lean-only inversion (`*_inv'`) and
coinduction (`*_coind`) principles. -/

-- Lean: generating function of `forever`.
private def forever_F (ge : genv) (X : state × Events.traceinf → Prop) : state × Events.traceinf → Prop
  | (s1, T) => ∃ t s2 T', step ge s1 t s2 ∧ X (s2, T') ∧ T = t *** T'

private theorem forever_F_mono (ge : genv) : MonotonePred (forever_F (step := step) ge) := by
  intro P Q hpq x h
  rcases x with ⟨s1, T⟩
  obtain ⟨t, s2, T', hs, hx, hT⟩ := h
  exact ⟨t, s2, T', hs, hpq _ hx, hT⟩

variable (step) in
def forever (ge : genv) (s : state) (T : Events.traceinf) : Prop :=
  GreatestFixedPoint (forever_F (step := step) ge) (s, T)

theorem forever_intro :
    ∀ {ge s1 t s2 T},
    step ge s1 t s2 → forever step ge s2 T →
    forever step ge s1 (t *** T) := by
  intro ge s1 t s2 T hs hf
  exact GreatestFixedPoint.fold (forever_F_mono ge) ⟨t, s2, T, hs, hf, rfl⟩

-- Lean: inversion of `forever` (Rocq: `inv`).
theorem forever_inv' {ge : genv} {s1 : state} {T : Events.traceinf} (h : forever step ge s1 T) :
    ∃ t s2 T', step ge s1 t s2 ∧ forever step ge s2 T' ∧ T = t *** T' :=
  GreatestFixedPoint.unfold (forever_F_mono ge) h

-- Lean: coinduction principle of `forever` (Rocq: `cofix`).
private theorem forever_coind {ge : genv} (R : state → Events.traceinf → Prop)
    (hR : ∀ s1 T, R s1 T → ∃ t s2 T', step ge s1 t s2 ∧ R s2 T' ∧ T = t *** T') :
    ∀ s T, R s T → forever step ge s T := by
  intro s T h
  apply GreatestFixedPoint.coinduct (fun p => R p.1 p.2) _ (s, T) h
  rintro ⟨s1, T⟩ hr
  exact hR s1 T hr

theorem star_forever :
    ∀ ge s1 t s2, star step ge s1 t s2 →
    ∀ T, forever step ge s2 T →
    forever step ge s1 (t *** T) := by
  intro ge s1 t s2 h
  induction h with
  | star_refl s => intro T hf; simpa using hf
  | star_step hs _ ht ih =>
    intro T hf
    subst ht
    rw [Events.Eappinf_assoc]
    exact forever_intro hs (ih T hf)

/-! An alternate, equivalent definition of `forever` that is useful
    for coinductive reasoning. -/

variable {A : Type}

variable {order : A → A → Prop}

-- Lean: generating function of `forever_N`.
private def forever_N_F (ge : genv) (X : A × state × Events.traceinf → Prop) :
    A × state × Events.traceinf → Prop
  | (a1, s1, T1) =>
      (∃ t s2 a2 T2, star step ge s1 t s2 ∧ order a2 a1 ∧ X (a2, s2, T2) ∧ T1 = t *** T2) ∨
      (∃ t s2 a2 T2, plus step ge s1 t s2 ∧ X (a2, s2, T2) ∧ T1 = t *** T2)

private theorem forever_N_F_mono (ge : genv) :
    MonotonePred (forever_N_F (step := step) (order := order) ge) := by
  intro P Q hpq x h
  rcases x with ⟨a1, s1, T1⟩
  rcases h with ⟨t, s2, a2, T2, h1, h2, h3, h4⟩ | ⟨t, s2, a2, T2, h1, h3, h4⟩
  · exact .inl ⟨t, s2, a2, T2, h1, h2, hpq _ h3, h4⟩
  · exact .inr ⟨t, s2, a2, T2, h1, hpq _ h3, h4⟩

variable (step order) in
def forever_N (ge : genv) (a : A) (s : state) (T : Events.traceinf) : Prop :=
  GreatestFixedPoint (forever_N_F (step := step) (order := order) ge) (a, s, T)

theorem forever_N_star :
    ∀ {ge s1 t s2 a1 a2 T1 T2},
    star step ge s1 t s2 →
    order a2 a1 →
    forever_N step order ge a2 s2 T2 →
    T1 = t *** T2 →
    forever_N step order ge a1 s1 T1 := by
  intro ge s1 t s2 a1 a2 T1 T2 h1 h2 h3 h4
  exact GreatestFixedPoint.fold (forever_N_F_mono ge) (.inl ⟨t, s2, a2, T2, h1, h2, h3, h4⟩)

theorem forever_N_plus :
    ∀ {ge s1 t s2 a1 a2 T1 T2},
    plus step ge s1 t s2 →
    forever_N step order ge a2 s2 T2 →
    T1 = t *** T2 →
    forever_N step order ge a1 s1 T1 := by
  intro ge s1 t s2 a1 a2 T1 T2 h1 h3 h4
  exact GreatestFixedPoint.fold (forever_N_F_mono ge) (.inr ⟨t, s2, a2, T2, h1, h3, h4⟩)

variable (order_wf : WellFounded order)

include order_wf in
theorem forever_N_inv :
    ∀ ge a s T,
    forever_N step order ge a s T →
    ∃ t, ∃ s', ∃ a', ∃ T',
    step ge s t s' ∧ forever_N step order ge a' s' T' ∧ T = t *** T' := by
  intro ge a
  induction a using order_wf.induction with
  | _ a ih =>
  intro s T h
  rcases GreatestFixedPoint.unfold (forever_N_F_mono ge) h with
    ⟨t, s2, a2, T2, hstar, hord, hf, hT⟩ | ⟨t, s2, a2, T2, hplus, hf, hT⟩
  · cases hstar with
    | star_refl => subst hT; exact ih a2 hord _ _ hf
    | star_step hs hrest ht =>
      subst hT ht
      exact ⟨_, _, a, _, hs, forever_N_star hrest hord hf rfl, Events.Eappinf_assoc _ _ _⟩
  · cases hplus with
    | plus_left hs hrest ht =>
      subst hT ht
      cases hrest with
      | star_refl => exact ⟨_, _, a2, _, hs, hf, by simp⟩
      | star_step hs' hrest' ht' =>
        exact ⟨_, _, a, _, hs, forever_N_plus (plus_left hs' hrest' ht') hf rfl,
          Events.Eappinf_assoc _ _ _⟩

include order_wf in
theorem forever_N_forever :
    ∀ ge a s T, forever_N step order ge a s T → forever step ge s T := by
  intro ge a s T h
  apply forever_coind (fun s T => ∃ a, forever_N step order ge a s T) _ s T ⟨a, h⟩
  rintro s1 T1 ⟨a1, h1⟩
  obtain ⟨t, s', a', T', hs, hf, hT⟩ := forever_N_inv order_wf ge a1 s1 T1 h1
  exact ⟨t, s', T', hs, ⟨a', hf⟩, hT⟩

/-! Yet another alternative definition of `forever`. -/

-- Lean: generating function of `forever_plus`.
private def forever_plus_F (ge : genv) (X : state × Events.traceinf → Prop) : state × Events.traceinf → Prop
  | (s1, T1) => ∃ t s2 T2, plus step ge s1 t s2 ∧ X (s2, T2) ∧ T1 = t *** T2

private theorem forever_plus_F_mono (ge : genv) :
    MonotonePred (forever_plus_F (step := step) ge) := by
  intro P Q hpq x h
  rcases x with ⟨s1, T1⟩
  obtain ⟨t, s2, T2, h1, h2, h3⟩ := h
  exact ⟨t, s2, T2, h1, hpq _ h2, h3⟩

variable (step) in
def forever_plus (ge : genv) (s : state) (T : Events.traceinf) : Prop :=
  GreatestFixedPoint (forever_plus_F (step := step) ge) (s, T)

theorem forever_plus_intro :
    ∀ {ge s1 t s2 T1 T2},
    plus step ge s1 t s2 →
    forever_plus step ge s2 T2 →
    T1 = t *** T2 →
    forever_plus step ge s1 T1 := by
  intro ge s1 t s2 T1 T2 h1 h2 h3
  exact GreatestFixedPoint.fold (forever_plus_F_mono ge) ⟨t, s2, T2, h1, h2, h3⟩

theorem forever_plus_inv :
    ∀ ge s T,
    forever_plus step ge s T →
    ∃ s', ∃ t, ∃ T',
    step ge s t s' ∧ forever_plus step ge s' T' ∧ T = t *** T' := by
  intro ge s T h
  obtain ⟨t, s2, T2, hplus, hf, hT⟩ := GreatestFixedPoint.unfold (forever_plus_F_mono ge) h
  cases hplus with
  | plus_left hs hrest ht =>
    subst hT ht
    cases hrest with
    | star_refl => exact ⟨_, _, _, hs, hf, by simp⟩
    | star_step hs' hrest' ht' =>
      exact ⟨_, _, _, hs, forever_plus_intro (plus_left hs' hrest' ht') hf rfl,
        Events.Eappinf_assoc _ _ _⟩

theorem forever_plus_forever :
    ∀ ge s T, forever_plus step ge s T → forever step ge s T := by
  intro ge s T h
  apply forever_coind (forever_plus step ge) _ s T h
  intro s1 T1 h1
  obtain ⟨s', t, T', hs, hf, hT⟩ := forever_plus_inv ge s1 T1 h1
  exact ⟨t, s', T', hs, hf, hT⟩

/-! Infinitely many silent transitions -/

-- Lean: generating function of `forever_silent`.
private def forever_silent_F (ge : genv) (X : state → Prop) (s1 : state) : Prop :=
  ∃ s2, step ge s1 Events.E0 s2 ∧ X s2

private theorem forever_silent_F_mono (ge : genv) :
    MonotonePred (forever_silent_F (step := step) ge) := by
  intro P Q hpq x h
  obtain ⟨s2, h1, h2⟩ := h
  exact ⟨s2, h1, hpq _ h2⟩

variable (step) in
def forever_silent (ge : genv) (s : state) : Prop :=
  GreatestFixedPoint (forever_silent_F (step := step) ge) s

theorem forever_silent_intro :
    ∀ {ge s1 s2},
    step ge s1 Events.E0 s2 → forever_silent step ge s2 →
    forever_silent step ge s1 := by
  intro ge s1 s2 h1 h2
  exact GreatestFixedPoint.fold (forever_silent_F_mono ge) ⟨s2, h1, h2⟩

-- Lean: inversion of `forever_silent` (Rocq: `inv`).
theorem forever_silent_inv' {ge : genv} {s1 : state} (h : forever_silent step ge s1) :
    ∃ s2, step ge s1 Events.E0 s2 ∧ forever_silent step ge s2 :=
  GreatestFixedPoint.unfold (forever_silent_F_mono ge) h

-- Lean: coinduction principle of `forever_silent` (Rocq: `cofix`).
theorem forever_silent_coind {ge : genv} (R : state → Prop)
    (hR : ∀ s1, R s1 → ∃ s2, step ge s1 Events.E0 s2 ∧ R s2) :
    ∀ s, R s → forever_silent step ge s :=
  GreatestFixedPoint.coinduct R hR

/-! An alternate definition. -/

-- Lean: generating function of `forever_silent_N`.
private def forever_silent_N_F (ge : genv) (X : A × state → Prop) : A × state → Prop
  | (a1, s1) =>
      (∃ s2 a2, star step ge s1 Events.E0 s2 ∧ order a2 a1 ∧ X (a2, s2)) ∨
      (∃ s2 a2, plus step ge s1 Events.E0 s2 ∧ X (a2, s2))

private theorem forever_silent_N_F_mono (ge : genv) :
    MonotonePred (forever_silent_N_F (step := step) (order := order) ge) := by
  intro P Q hpq x h
  rcases x with ⟨a1, s1⟩
  rcases h with ⟨s2, a2, h1, h2, h3⟩ | ⟨s2, a2, h1, h3⟩
  · exact .inl ⟨s2, a2, h1, h2, hpq _ h3⟩
  · exact .inr ⟨s2, a2, h1, hpq _ h3⟩

variable (step order) in
def forever_silent_N (ge : genv) (a : A) (s : state) : Prop :=
  GreatestFixedPoint (forever_silent_N_F (step := step) (order := order) ge) (a, s)

theorem forever_silent_N_star :
    ∀ {ge s1 s2 a1 a2},
    star step ge s1 Events.E0 s2 →
    order a2 a1 →
    forever_silent_N step order ge a2 s2 →
    forever_silent_N step order ge a1 s1 := by
  intro ge s1 s2 a1 a2 h1 h2 h3
  exact GreatestFixedPoint.fold (forever_silent_N_F_mono ge) (.inl ⟨s2, a2, h1, h2, h3⟩)

theorem forever_silent_N_plus :
    ∀ {ge s1 s2 a1 a2},
    plus step ge s1 Events.E0 s2 →
    forever_silent_N step order ge a2 s2 →
    forever_silent_N step order ge a1 s1 := by
  intro ge s1 s2 a1 a2 h1 h3
  exact GreatestFixedPoint.fold (forever_silent_N_F_mono ge) (.inr ⟨s2, a2, h1, h3⟩)

-- Lean: `t1 ** t2 = E0` splits (Rocq: `Eapp_E0_inv`, Events.v).
private theorem app_E0_inv {t1 t2 : Events.trace} (h : Events.E0 = t1 ** t2) : t1 = Events.E0 ∧ t2 = Events.E0 :=
  List.append_eq_nil_iff.mp h.symm

include order_wf in
theorem forever_silent_N_inv :
    ∀ ge a s,
    forever_silent_N step order ge a s →
    ∃ s', ∃ a',
    step ge s Events.E0 s' ∧ forever_silent_N step order ge a' s' := by
  intro ge a
  induction a using order_wf.induction with
  | _ a ih =>
  intro s h
  rcases GreatestFixedPoint.unfold (forever_silent_N_F_mono ge) h with
    ⟨s2, a2, hstar, hord, hf⟩ | ⟨s2, a2, hplus, hf⟩
  · cases hstar with
    | star_refl => exact ih a2 hord _ hf
    | star_step hs hrest ht =>
      obtain ⟨rfl, rfl⟩ := app_E0_inv ht
      exact ⟨_, a, hs, forever_silent_N_star hrest hord hf⟩
  · cases hplus with
    | plus_left hs hrest ht =>
      obtain ⟨rfl, rfl⟩ := app_E0_inv ht
      cases hrest with
      | star_refl => exact ⟨_, a2, hs, hf⟩
      | star_step hs' hrest' ht' =>
        exact ⟨_, a, hs, forever_silent_N_plus (plus_left hs' hrest' ht') hf⟩

include order_wf in
theorem forever_silent_N_forever :
    ∀ ge a s, forever_silent_N step order ge a s → forever_silent step ge s := by
  intro ge a s h
  apply forever_silent_coind (fun s => ∃ a, forever_silent_N step order ge a s) _ s ⟨a, h⟩
  rintro s1 ⟨a1, h1⟩
  obtain ⟨s', a', hs, hf⟩ := forever_silent_N_inv order_wf ge a1 s1 h1
  exact ⟨s', hs, a', hf⟩

/-! Infinitely many non-silent transitions -/

-- Lean: generating function of `forever_reactive`.
private def forever_reactive_F (ge : genv) (X : state × Events.traceinf → Prop) :
    state × Events.traceinf → Prop
  | (s1, T1) => ∃ s2 t T, star step ge s1 t s2 ∧ t ≠ Events.E0 ∧ X (s2, T) ∧ T1 = t *** T

private theorem forever_reactive_F_mono (ge : genv) :
    MonotonePred (forever_reactive_F (step := step) ge) := by
  intro P Q hpq x h
  rcases x with ⟨s1, T1⟩
  obtain ⟨s2, t, T, h1, h2, h3, h4⟩ := h
  exact ⟨s2, t, T, h1, h2, hpq _ h3, h4⟩

variable (step) in
def forever_reactive (ge : genv) (s : state) (T : Events.traceinf) : Prop :=
  GreatestFixedPoint (forever_reactive_F (step := step) ge) (s, T)

theorem forever_reactive_intro :
    ∀ {ge s1 s2 t T},
    star step ge s1 t s2 → t ≠ Events.E0 → forever_reactive step ge s2 T →
    forever_reactive step ge s1 (t *** T) := by
  intro ge s1 s2 t T h1 h2 h3
  exact GreatestFixedPoint.fold (forever_reactive_F_mono ge) ⟨s2, t, T, h1, h2, h3, rfl⟩

-- Lean: inversion of `forever_reactive` (Rocq: `inv`).
theorem forever_reactive_inv' {ge : genv} {s1 : state} {T1 : Events.traceinf}
    (h : forever_reactive step ge s1 T1) :
    ∃ s2 t T, star step ge s1 t s2 ∧ t ≠ Events.E0 ∧ forever_reactive step ge s2 T ∧ T1 = t *** T :=
  GreatestFixedPoint.unfold (forever_reactive_F_mono ge) h

-- Lean: coinduction principle of `forever_reactive` (Rocq: `cofix`).
theorem forever_reactive_coind {ge : genv} (R : state → Events.traceinf → Prop)
    (hR : ∀ s1 T1, R s1 T1 →
      ∃ s2 t T, star step ge s1 t s2 ∧ t ≠ Events.E0 ∧ R s2 T ∧ T1 = t *** T) :
    ∀ s T, R s T → forever_reactive step ge s T := by
  intro s T h
  apply GreatestFixedPoint.coinduct (fun p => R p.1 p.2) _ (s, T) h
  rintro ⟨s1, T1⟩ hr
  exact hR s1 T1 hr

theorem star_forever_reactive :
    ∀ ge s1 t s2 T,
    star step ge s1 t s2 → forever_reactive step ge s2 T →
    forever_reactive step ge s1 (t *** T) := by
  intro ge s1 t s2 T h1 h2
  obtain ⟨s3, t', T', h3, hne, hf, hT⟩ := forever_reactive_inv' h2
  subst hT
  rw [← Events.Eappinf_assoc]
  apply forever_reactive_intro (star_trans ge _ _ _ h1 _ _ _ h3 rfl) _ hf
  intro h
  exact hne (app_E0_inv h.symm).2

/-! `eventually n s P`: all transition sequences of length `n` starting from `s`
    are silent and lead to a state satisfying `P`.  However, some transitions can
    get stuck on non-final states. -/

variable (final_state : state → int → Prop)

/-- Lean: the premise `forall t s', step ge s t s' -> t = E0 /\ eventually ge n s' P` of
`eventually_later` is split in two (`t = E0`, then `eventually`): Lean rejects a recursive
occurrence nested in `And` whose other argument mentions a bound variable. The constructor-like
lemma `eventually_later'` below has Rocq's premise. -/
inductive eventually (step : genv → state → Events.trace → state → Prop) (final_state : state → int → Prop)
    (ge : genv) : Nat → state → (state → Prop) → Prop where
  | eventually_now : ∀ {s} {P : state → Prop},
      P s →
      eventually step final_state ge 0 s P
  | eventually_later : ∀ {n s} {P : state → Prop},
      (∀ r, ¬ final_state s r) →
      (∀ t s', step ge s t s' → t = Events.E0) →
      (∀ t s', step ge s t s' → eventually step final_state ge n s' P) →
      eventually step final_state ge (n + 1) s P
export eventually (eventually_now eventually_later)

-- Lean: `eventually_later` with Rocq's premise.
theorem eventually_later' {ge : genv} {n : Nat} {s : state} {P : state → Prop}
    (h1 : ∀ r, ¬ final_state s r)
    (h2 : ∀ t s', step ge s t s' → t = Events.E0 ∧ eventually step final_state ge n s' P) :
    eventually step final_state ge (n + 1) s P :=
  eventually_later h1 (fun t s' hs => (h2 t s' hs).1) (fun t s' hs => (h2 t s' hs).2)

theorem eventually_one : ∀ ge s (P : state → Prop),
    (∀ r, ¬ final_state s r) →
    (∀ t s', step ge s t s' → t = Events.E0 ∧ P s') →
    eventually step final_state ge 1 s P := by
  intro ge s P h1 h2
  refine eventually_later' final_state h1 ?_
  intro t s' hs
  obtain ⟨ht, hp⟩ := h2 t s' hs
  exact ⟨ht, eventually_now hp⟩

theorem eventually_trans : ∀ ge n1 s1 P1 n2 P2,
    eventually step final_state ge n1 s1 P1 →
    (∀ s2, P1 s2 → eventually step final_state ge n2 s2 P2) →
    eventually step final_state ge (n1 + n2) s1 P2 := by
  intro ge n1 s1 P1 n2 P2 h
  induction h with
  | eventually_now hp => intro h2; simpa using h2 _ hp
  | @eventually_later n s P hnf hE0 _ ih =>
    intro h2
    rw [show n + 1 + n2 = (n + n2) + 1 by omega]
    exact eventually_later hnf hE0 (fun t s' hs => ih t s' hs h2)

theorem eventually_implies : ∀ ge n s (P1 P2 : state → Prop),
    eventually step final_state ge n s P1 →
    (∀ s, P1 s → P2 s) →
    eventually step final_state ge n s P2 := by
  intro ge n s P1 P2 h himp
  have := eventually_trans final_state ge n s P1 0 P2 h (fun s2 hp => eventually_now (himp s2 hp))
  simpa using this

theorem eventually_and_invariant : ∀ ge (Inv : state → Prop) n s P,
    (∀ s t s', step ge s t s' → Inv s → Inv s') →
    eventually step final_state ge n s P → Inv s →
    eventually step final_state ge n s (fun s' => P s' ∧ Inv s') := by
  intro ge Inv n s P hinv h
  induction h with
  | eventually_now hp => intro hi; exact eventually_now ⟨hp, hi⟩
  | eventually_later hnf hE0 _ ih =>
    intro hi
    exact eventually_later hnf hE0 (fun t s' hs => ih t s' hs (hinv _ _ _ hs hi))

end CLOSURES

/-! # Transition semantics -/

/-- The general form of a transition semantics. -/
structure semantics : Type 1 where
  Semantics_gen ::
  state : Type
  genvtype : Type
  step : genvtype → state → Events.trace → state → Prop
  initial_state : state → Prop
  final_state : state → int → Prop
  globalenv : genvtype
  symbolenv : Globalenvs.Senv.t
export semantics (Semantics_gen state genvtype step initial_state final_state globalenv symbolenv)

/-- The form used in earlier CompCert versions, for backward compatibility. -/
abbrev Semantics {state funtype vartype : Type}
    (step : Globalenvs.Genv.t funtype vartype → state → Events.trace → state → Prop)
    (initial_state : state → Prop)
    (final_state : state → int → Prop)
    (globalenv : Globalenvs.Genv.t funtype vartype) : semantics :=
  { state := state,
    genvtype := Globalenvs.Genv.t funtype vartype,
    step := step,
    initial_state := initial_state,
    final_state := final_state,
    globalenv := globalenv,
    symbolenv := Globalenvs.Genv.to_senv globalenv }

/-! Handy notations. -/

-- Rocq: Declare Scope smallstep_scope.

/-! Lean: Rocq's notations `Step L` and `Nostep L` are reducible definitions with the same names
(in namespace `semantics`, exported, so that `L.Step` also works). The notations `Star L`,
`Plus L`, `Forever_silent L`, `Forever_reactive L` and `Eventually L` are written expanded
(`star (step L) (globalenv L)`, ...): the names `Star` and `Plus` belonged to the port's former
closures (`lean/support/SmallstepRecords`, deleted on 2026-12-08), and the expanded form was kept. -/

abbrev semantics.Step (L : semantics) := step L (globalenv L)

-- Rocq: Notation " 'Star' L " := (star (step L) (globalenv L)) (at level 1) : smallstep_scope.

-- Rocq: Notation " 'Plus' L " := (plus (step L) (globalenv L)) (at level 1) : smallstep_scope.

-- Rocq: Notation " 'Forever_silent' L " := (forever_silent (step L) (globalenv L)) (at level 1) : smallstep_scope.

-- Rocq: Notation " 'Forever_reactive' L " := (forever_reactive (step L) (globalenv L)) (at level 1) : smallstep_scope.

abbrev semantics.Nostep (L : semantics) := nostep (step L) (globalenv L)

-- Rocq: Notation " 'Eventually' L " := (eventually (step L) (final_state L) (globalenv L)) (at level 1) : smallstep_scope.

export semantics (Step Nostep)

-- Rocq: Open Scope smallstep_scope.

/-! # Forward simulations between two transition semantics. -/

/-- The general form of a forward simulation. -/
structure fsim_properties (L1 L2 : semantics) (index : Type) (order : index → index → Prop) (match_states : index → state L1 → state L2 → Prop) : Prop where
  fsim_order_wf : WellFounded order
  fsim_match_initial_states :
    ∀ s1, initial_state L1 s1 →
    ∃ i, ∃ s2, initial_state L2 s2 ∧ match_states i s1 s2
  fsim_match_final_states :
    ∀ i s1 s2 r,
    match_states i s1 s2 → final_state L1 s1 r → final_state L2 s2 r
  fsim_simulation :
    ∀ s1 t s1', Step L1 s1 t s1' →
    ∀ i s2, match_states i s1 s2 →
    ∃ i', ∃ s2',
       (plus (step L2) (globalenv L2) s2 t s2' ∨ (star (step L2) (globalenv L2) s2 t s2' ∧ order i' i))
    ∧ match_states i' s1' s2'
  fsim_public_preserved :
    ∀ id, Globalenvs.Senv.t.public_symbol (symbolenv L2) id = Globalenvs.Senv.t.public_symbol (symbolenv L1) id
export fsim_properties (fsim_order_wf fsim_match_initial_states fsim_match_final_states
  fsim_simulation fsim_public_preserved)

-- Rocq: Arguments fsim_properties: clear implicits.

inductive forward_simulation (L1 L2 : semantics) : Prop where
  | Forward_simulation {index : Type}
      (order : index → index → Prop)
      (match_states : index → state L1 → state L2 → Prop)
      (props : fsim_properties L1 L2 index order match_states)
export forward_simulation (Forward_simulation)

-- Rocq: Arguments Forward_simulation {L1 L2 index} order match_states props.

/-- An alternate form of the simulation diagram -/
theorem fsim_simulation' :
    ∀ {L1 L2 index order match_states}, fsim_properties L1 L2 index order match_states →
    ∀ i s1 t s1', Step L1 s1 t s1' →
    ∀ s2, match_states i s1 s2 →
    (∃ i', ∃ s2', plus (step L2) (globalenv L2) s2 t s2' ∧ match_states i' s1' s2')
    ∨ (∃ i', order i' i ∧ t = Events.E0 ∧ match_states i' s1' s2) := by
  intro L1 L2 index order match_states S i s1 t s1' hs s2 hm
  obtain ⟨i', s2', hp | ⟨hst, hord⟩, hm'⟩ := S.fsim_simulation s1 t s1' hs i s2 hm
  · exact .inl ⟨i', s2', hp, hm'⟩
  · rcases star_inv _ _ _ _ hst with ⟨rfl, rfl⟩ | hp
    · exact .inr ⟨i', hord, rfl, hm'⟩
    · exact .inl ⟨i', s2', hp, hm'⟩

/-! ## Forward simulation diagrams. -/

/-! Various simulation diagrams that imply forward simulation -/

section FORWARD_SIMU_DIAGRAMS

variable (L1 : semantics)

variable (L2 : semantics)

variable (public_preserved :
  ∀ id, Globalenvs.Senv.t.public_symbol (symbolenv L2) id = Globalenvs.Senv.t.public_symbol (symbolenv L1) id)

variable (match_states : state L1 → state L2 → Prop)

variable (match_initial_states :
  ∀ s1, initial_state L1 s1 →
  ∃ s2, initial_state L2 s2 ∧ match_states s1 s2)

variable (match_final_states :
  ∀ s1 s2 r,
  match_states s1 s2 →
  final_state L1 s1 r →
  final_state L2 s2 r)

/-! Simulation when one transition in the first program
    corresponds to zero, one or several transitions in the second program.
    However, there is no stuttering: infinitely many transitions
    in the source program must correspond to infinitely many
    transitions in the second program. -/

section SIMULATION_STAR_WF

/-! `order` is a well-founded ordering associated with states
  of the first semantics.  Stuttering steps must correspond
  to states that decrease w.r.t. `order`. -/

variable (order : state L1 → state L1 → Prop)

variable (order_wf : WellFounded order)

variable (simulation :
  ∀ s1 t s1', Step L1 s1 t s1' →
  ∀ s2, match_states s1 s2 →
  ∃ s2',
  (plus (step L2) (globalenv L2) s2 t s2' ∨ (star (step L2) (globalenv L2) s2 t s2' ∧ order s1' s1))
  ∧ match_states s1' s2')

include public_preserved match_initial_states match_final_states order_wf simulation in
theorem forward_simulation_star_wf : forward_simulation L1 L2 := by
  refine Forward_simulation order (fun idx s1 s2 => idx = s1 ∧ match_states s1 s2) ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact order_wf
  · intro s1 hi
    obtain ⟨s2, h2, hm⟩ := match_initial_states s1 hi
    exact ⟨s1, s2, h2, rfl, hm⟩
  · intro i s1 s2 r hm hf
    exact match_final_states s1 s2 r hm.2 hf
  · intro s1 t s1' hs i s2 hm
    obtain ⟨rfl, hm⟩ := hm
    obtain ⟨s2', hst, hm'⟩ := simulation _ t s1' hs s2 hm
    exact ⟨s1', s2', hst, rfl, hm'⟩
  · exact public_preserved

end SIMULATION_STAR_WF

section SIMULATION_STAR

/-! We now consider the case where we have a nonnegative integer measure
  associated with states of the first semantics.  It must decrease when we take
  a stuttering step. -/

variable (measure : state L1 → Nat)

variable (simulation :
  ∀ s1 t s1', Step L1 s1 t s1' →
  ∀ s2, match_states s1 s2 →
  (∃ s2', plus (step L2) (globalenv L2) s2 t s2' ∧ match_states s1' s2')
  ∨ (measure s1' < measure s1 ∧ t = Events.E0 ∧ match_states s1' s2))

include public_preserved match_initial_states match_final_states simulation in
theorem forward_simulation_star : forward_simulation L1 L2 := by
  apply forward_simulation_star_wf L1 L2 public_preserved match_states match_initial_states
    match_final_states (fun a b => measure a < measure b) (InvImage.wf measure Nat.lt_wfRel.wf)
  intro s1 t s1' hs s2 hm
  rcases simulation s1 t s1' hs s2 hm with ⟨s2', hp, hm'⟩ | ⟨hlt, rfl, hm'⟩
  · exact ⟨s2', .inl hp, hm'⟩
  · exact ⟨s2, .inr ⟨star_refl _, hlt⟩, hm'⟩

end SIMULATION_STAR

/-! Simulation when one transition in the first program corresponds
    to one or several transitions in the second program. -/

section SIMULATION_PLUS

variable (simulation :
  ∀ s1 t s1', Step L1 s1 t s1' →
  ∀ s2, match_states s1 s2 →
  ∃ s2', plus (step L2) (globalenv L2) s2 t s2' ∧ match_states s1' s2')

include public_preserved match_initial_states match_final_states simulation in
theorem forward_simulation_plus : forward_simulation L1 L2 := by
  apply forward_simulation_star L1 L2 public_preserved match_states match_initial_states
    match_final_states (fun _ => 0)
  intro s1 t s1' hs s2 hm
  exact .inl (simulation s1 t s1' hs s2 hm)

end SIMULATION_PLUS

/-! Lock-step simulation: each transition in the first semantics
    corresponds to exactly one transition in the second semantics. -/

section SIMULATION_STEP

variable (simulation :
  ∀ s1 t s1', Step L1 s1 t s1' →
  ∀ s2, match_states s1 s2 →
  ∃ s2', Step L2 s2 t s2' ∧ match_states s1' s2')

include public_preserved match_initial_states match_final_states simulation in
theorem forward_simulation_step : forward_simulation L1 L2 := by
  apply forward_simulation_plus L1 L2 public_preserved match_states match_initial_states
    match_final_states
  intro s1 t s1' hs s2 hm
  obtain ⟨s2', h, hm'⟩ := simulation s1 t s1' hs s2 hm
  exact ⟨s2', plus_one _ _ _ _ h, hm'⟩

end SIMULATION_STEP

/-! Simulation when one transition in the first program
    corresponds to zero or one transitions in the second program.
    However, there is no stuttering: infinitely many transitions
    in the source program must correspond to infinitely many
    transitions in the second program. -/

section SIMULATION_OPT

variable (measure : state L1 → Nat)

variable (simulation :
  ∀ s1 t s1', Step L1 s1 t s1' →
  ∀ s2, match_states s1 s2 →
  (∃ s2', Step L2 s2 t s2' ∧ match_states s1' s2')
  ∨ (measure s1' < measure s1 ∧ t = Events.E0 ∧ match_states s1' s2))

include public_preserved match_initial_states match_final_states simulation in
theorem forward_simulation_opt : forward_simulation L1 L2 := by
  apply forward_simulation_star L1 L2 public_preserved match_states match_initial_states
    match_final_states measure
  intro s1 t s1' hs s2 hm
  rcases simulation s1 t s1' hs s2 hm with ⟨s2', h, hm'⟩ | h
  · exact .inl ⟨s2', plus_one _ _ _ _ h, hm'⟩
  · exact .inr h

end SIMULATION_OPT

end FORWARD_SIMU_DIAGRAMS

/-! ## Forward simulation with the "eventually" modality -/

/-! A forward simulation diagram where the first semantics can take some extra steps
    before reaching a state that restores the simulation relation. -/

section FORWARD_SIMU_EVENTUALLY

variable (L1 : semantics)

variable (L2 : semantics)

variable {index : Type}

variable (order : index → index → Prop)

variable (match_states : index → state L1 → state L2 → Prop)

variable (order_wf : WellFounded order)

variable (initial_states :
  ∀ s1, initial_state L1 s1 →
  ∃ i, ∃ s2, initial_state L2 s2 ∧ match_states i s1 s2)

variable (final_states :
  ∀ i s1 s2 r,
  match_states i s1 s2 → final_state L1 s1 r → final_state L2 s2 r)

variable (simulation :
  ∀ s1 t s1', Step L1 s1 t s1' →
  ∀ i s2, match_states i s1 s2 →
  ∃ n i' s2',
     (plus (step L2) (globalenv L2) s2 t s2' ∨ (star (step L2) (globalenv L2) s2 t s2' ∧ order i' i))
  ∧ eventually (step L1) (final_state L1) (globalenv L1) n s1' (fun s1'' => match_states i' s1'' s2'))

variable (public_preserved :
  ∀ id, Globalenvs.Senv.t.public_symbol (symbolenv L2) id = Globalenvs.Senv.t.public_symbol (symbolenv L1) id)

include order_wf initial_states final_states simulation public_preserved in
theorem forward_simulation_eventually : forward_simulation L1 L2 := by
  refine Forward_simulation (index := index × Nat) (lex_ord order Nat.lt)
    (fun i s1 s2 => eventually (step L1) (final_state L1) (globalenv L1) i.2 s1 (fun s1'' => match_states i.1 s1'' s2))
    ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact wf_lex_ord _ _ order_wf Nat.lt_wfRel.wf
  · intro s1 hi
    obtain ⟨i, s2, h2, hm⟩ := initial_states s1 hi
    exact ⟨(i, 0), s2, h2, eventually_now hm⟩
  · rintro ⟨i, n⟩ s1 s2 r hev hf
    cases hev with
    | eventually_now hm => exact final_states i s1 s2 r hm hf
    | eventually_later hnf _ _ => exact absurd hf (hnf r)
  · rintro s1 t s1' hs ⟨i, n⟩ s2 hev
    cases hev with
    | eventually_now hm =>
      obtain ⟨n', i', s2', hst, hev'⟩ := simulation s1 t s1' hs i s2 hm
      refine ⟨(i', n'), s2', ?_, hev'⟩
      rcases hst with hp | ⟨hst, hord⟩
      · exact .inl hp
      · exact .inr ⟨hst, lex_ord_left _ _ _ _ hord⟩
    | @eventually_later n0 _ _ _ hE0 hnext =>
      have ht := hE0 t s1' hs
      subst ht
      exact ⟨(i, n0), s2, .inr ⟨star_refl _, lex_ord_right _ _ _ (Nat.lt_succ_self n0)⟩,
        hnext _ _ hs⟩
  · exact public_preserved

end FORWARD_SIMU_EVENTUALLY

/-! Two simplified diagrams. -/

section FORWARD_SIMU_EVENTUALLY_SIMPL

variable (L1 : semantics)

variable (L2 : semantics)

variable (match_states : state L1 → state L2 → Prop)

variable (public_preserved :
  ∀ id, Globalenvs.Senv.t.public_symbol (symbolenv L2) id = Globalenvs.Senv.t.public_symbol (symbolenv L1) id)

variable (initial_states :
  ∀ s1, initial_state L1 s1 →
  ∃ s2, initial_state L2 s2 ∧ match_states s1 s2)

variable (final_states :
  ∀ s1 s2 r,
  match_states s1 s2 → final_state L1 s1 r → final_state L2 s2 r)

/-! Simplified "plus" simulation diagram, when L2 always makes at least one transition. -/

section FORWARD_SIMU_EVENTUALLY_PLUS

variable (simulation :
  ∀ s1 t s1', Step L1 s1 t s1' →
  ∀ s2, match_states s1 s2 →
  ∃ n s2',
     plus (step L2) (globalenv L2) s2 t s2'
  ∧ eventually (step L1) (final_state L1) (globalenv L1) n s1' (fun s1'' => match_states s1'' s2'))

include public_preserved initial_states final_states simulation in
theorem forward_simulation_eventually_plus : forward_simulation L1 L2 := by
  apply forward_simulation_eventually L1 L2 (index := Unit) (fun _ _ => False)
    (fun _ => match_states) ⟨fun _ => .intro _ (fun _ h => h.elim)⟩
  · intro s1 hi
    obtain ⟨s2, h2, hm⟩ := initial_states s1 hi
    exact ⟨(), s2, h2, hm⟩
  · intro _ s1 s2 r hm hf
    exact final_states s1 s2 r hm hf
  · intro s1 t s1' hs _ s2 hm
    obtain ⟨n, s2', hp, hev⟩ := simulation s1 t s1' hs s2 hm
    exact ⟨n, (), s2', .inl hp, hev⟩
  · exact public_preserved

end FORWARD_SIMU_EVENTUALLY_PLUS

/-! Simplified "star" simulation diagram, with a decreasing, well-founded order on L1 states. -/

section FORWARD_SIMU_EVENTUALLY_STAR_WF

variable (order : state L1 → state L1 → Prop)

variable (order_wf : WellFounded order)

variable (simulation :
  ∀ s1 t s1', Step L1 s1 t s1' →
  ∀ s2, match_states s1 s2 →
     (∃ s2',
        (plus (step L2) (globalenv L2) s2 t s2' ∨ (star (step L2) (globalenv L2) s2 t s2' ∧ order s1' s1)) ∧ match_states s1' s2')
  ∨ (∃ n s2',
        plus (step L2) (globalenv L2) s2 t s2' ∧ eventually (step L1) (final_state L1) (globalenv L1) n s1' (fun s1'' => match_states s1'' s2')))

include public_preserved initial_states final_states order_wf simulation in
theorem forward_simulation_eventually_star_wf : forward_simulation L1 L2 := by
  refine Forward_simulation (index := Nat × state L1) (lex_ord Nat.lt order)
    (fun i s1 s2 => i.2 = s1 ∧ eventually (step L1) (final_state L1) (globalenv L1) i.1 s1 (fun s1'' => match_states s1'' s2))
    ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact wf_lex_ord _ _ Nat.lt_wfRel.wf order_wf
  · intro s1 hi
    obtain ⟨s2, h2, hm⟩ := initial_states s1 hi
    exact ⟨(0, s1), s2, h2, rfl, eventually_now hm⟩
  · rintro ⟨n, s11⟩ s1 s2 r ⟨hP, hQ⟩ hf
    cases hQ with
    | eventually_now hm => exact final_states s1 s2 r hm hf
    | eventually_later hnf _ _ => exact absurd hf (hnf r)
  · rintro s1 t s1' hs ⟨n, s11⟩ s2 ⟨hP, hQ⟩
    simp only at hP
    subst hP
    cases hQ with
    | eventually_now hm =>
      rcases simulation s11 t s1' hs s2 hm with ⟨s2', hA, hB⟩ | ⟨n, s2', hA, hB⟩
      · refine ⟨(0, s1'), s2', ?_, rfl, eventually_now hB⟩
        rcases hA with hA | ⟨hA1, hA2⟩
        · exact .inl hA
        · exact .inr ⟨hA1, lex_ord_right _ _ _ hA2⟩
      · exact ⟨(n, s1'), s2', .inl hA, rfl, hB⟩
    | @eventually_later n0 _ _ _ hE0 hnext =>
      have ht := hE0 t s1' hs
      subst ht
      exact ⟨(n0, s1'), s2, .inr ⟨star_refl _, lex_ord_left _ _ _ _ (Nat.lt_succ_self n0)⟩,
        rfl, hnext _ _ hs⟩
  · exact public_preserved

end FORWARD_SIMU_EVENTUALLY_STAR_WF

/-! Simplified "star" simulation diagram, with a decreasing measure on L1 states. -/

section FORWARD_SIMU_EVENTUALLY_STAR

variable (measure : state L1 → Nat)

variable (simulation :
  ∀ s1 t s1', Step L1 s1 t s1' →
  ∀ s2, match_states s1 s2 →
     (∃ s2',
        (plus (step L2) (globalenv L2) s2 t s2' ∨ (star (step L2) (globalenv L2) s2 t s2' ∧ measure s1' < measure s1))
        ∧ match_states s1' s2')
  ∨ (∃ n s2',
        plus (step L2) (globalenv L2) s2 t s2' ∧ eventually (step L1) (final_state L1) (globalenv L1) n s1' (fun s1'' => match_states s1'' s2')))

include public_preserved initial_states final_states simulation in
theorem forward_simulation_eventually_star : forward_simulation L1 L2 :=
  forward_simulation_eventually_star_wf L1 L2 match_states public_preserved initial_states
    final_states (fun a b => measure a < measure b) (InvImage.wf measure Nat.lt_wfRel.wf) simulation

end FORWARD_SIMU_EVENTUALLY_STAR

end FORWARD_SIMU_EVENTUALLY_SIMPL

/-! ## Forward simulation of transition sequences -/

section SIMULATION_SEQUENCES

variable {L1 L2 : semantics} {index : Type} {order : index → index → Prop}
  {match_states : index → state L1 → state L2 → Prop}
  (S : fsim_properties L1 L2 index order match_states)

include S in
theorem simulation_star :
    ∀ s1 t s1', star (step L1) (globalenv L1) s1 t s1' →
    ∀ i s2, match_states i s1 s2 →
    ∃ i', ∃ s2', star (step L2) (globalenv L2) s2 t s2' ∧ match_states i' s1' s2' := by
  intro s1 t s1' h
  induction h with
  | star_refl s => intro i s2 hm; exact ⟨i, s2, star_refl _, hm⟩
  | star_step hs _ ht ih =>
    intro i s2 hm
    obtain ⟨ix, s2x, hst, hmx⟩ := S.fsim_simulation _ _ _ hs i s2 hm
    obtain ⟨i', s2', hst', hm'⟩ := ih ix s2x hmx
    have hst1 : star (step L2) (globalenv L2) s2 _ s2x := hst.elim (plus_star _ _ _ _) And.left
    exact ⟨i', s2', star_trans _ _ _ _ hst1 _ _ _ hst' ht, hm'⟩

include S in
theorem simulation_plus :
    ∀ s1 t s1', plus (step L1) (globalenv L1) s1 t s1' →
    ∀ i s2, match_states i s1 s2 →
    (∃ i', ∃ s2', plus (step L2) (globalenv L2) s2 t s2' ∧ match_states i' s1' s2')
    ∨ (∃ i', Relation.TransGen order i' i ∧ t = Events.E0 ∧ match_states i' s1' s2) := by
  intro s1 t s1' h
  refine plus_ind2 (globalenv L1) (fun s1 t s1' => ∀ i s2, match_states i s1 s2 →
    (∃ i', ∃ s2', plus (step L2) (globalenv L2) s2 t s2' ∧ match_states i' s1' s2')
    ∨ (∃ i', Relation.TransGen order i' i ∧ t = Events.E0 ∧ match_states i' s1' s2)) ?_ ?_ s1 t s1' h
  · intro s1 t s2 hs i s2x hm
    rcases fsim_simulation' S i s1 t s2 hs s2x hm with h | ⟨i', h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨i', .single h1, h2, h3⟩
  · intro s1 t1 s2 t2 s3 t hs hp ih ht i sa hm
    rcases fsim_simulation' S i s1 t1 s2 hs sa hm with ⟨i', sb, hA, hB⟩ | ⟨i', hA, hB, hC⟩
    · obtain ⟨i2, sc, hP, hQ⟩ := simulation_star S _ _ _ (plus_star _ _ _ _ hp) i' sb hB
      exact .inl ⟨i2, sc, plus_star_trans _ _ _ _ _ _ _ hA hP ht, hQ⟩
    · subst hB
      rcases ih i' sa hC with ⟨i2, sb, hP, hQ⟩ | ⟨i2, hP, hQ, hR⟩
      · exact .inl ⟨i2, sb, by simpa [ht] using hP, hQ⟩
      · subst hQ
        exact .inr ⟨i2, hP.tail hA, by simp [ht], hR⟩

-- Lean: coinduction principle of `forever_silent_N` (Rocq: `cofix`).
private theorem forever_silent_N_coind {genv state A : Type}
    {step : genv → state → Events.trace → state → Prop} {order : A → A → Prop} {ge : genv}
    (R : A → state → Prop)
    (hR : ∀ a1 s1, R a1 s1 →
      (∃ s2 a2, star step ge s1 Events.E0 s2 ∧ order a2 a1 ∧ R a2 s2) ∨
      (∃ s2 a2, plus step ge s1 Events.E0 s2 ∧ R a2 s2)) :
    ∀ a s, R a s → forever_silent_N step order ge a s := by
  intro a s h
  apply GreatestFixedPoint.coinduct (fun p => R p.1 p.2) _ (a, s) h
  rintro ⟨a1, s1⟩ hr
  exact hR a1 s1 hr

include S in
theorem simulation_forever_silent :
    ∀ i s1 s2,
    forever_silent (step L1) (globalenv L1) s1 → match_states i s1 s2 →
    forever_silent (step L2) (globalenv L2) s2 := by
  have H : ∀ i s1 s2, forever_silent (step L1) (globalenv L1) s1 → match_states i s1 s2 →
      forever_silent_N (step L2) order (globalenv L2) i s2 := by
    intro i s1 s2 hf hm
    apply forever_silent_N_coind
      (fun i s2 => ∃ s1, forever_silent (step L1) (globalenv L1) s1 ∧ match_states i s1 s2) _ i s2 ⟨s1, hf, hm⟩
    rintro i s2 ⟨s1, hf, hm⟩
    obtain ⟨s1', hs, hf'⟩ := forever_silent_inv' hf
    obtain ⟨i', s2', hA, hB⟩ := S.fsim_simulation _ _ _ hs i s2 hm
    rcases hA with hC | ⟨hC, hD⟩
    · exact .inr ⟨s2', i', hC, s1', hf', hB⟩
    · exact .inl ⟨s2', i', hC, hD, s1', hf', hB⟩
  intro i s1 s2 hf hm
  exact forever_silent_N_forever S.fsim_order_wf _ _ _ (H i s1 s2 hf hm)

include S in
theorem simulation_forever_reactive :
    ∀ i s1 s2 T,
    forever_reactive (step L1) (globalenv L1) s1 T → match_states i s1 s2 →
    forever_reactive (step L2) (globalenv L2) s2 T := by
  intro i s1 s2 T hf hm
  apply forever_reactive_coind
    (fun s2 T => ∃ i s1, forever_reactive (step L1) (globalenv L1) s1 T ∧ match_states i s1 s2) _ s2 T ⟨i, s1, hf, hm⟩
  rintro s2 T ⟨i, s1, hf, hm⟩
  obtain ⟨s1', t, T', hst, hne, hf', hT⟩ := forever_reactive_inv' hf
  obtain ⟨i', s2', hst', hm'⟩ := simulation_star S _ _ _ hst i s2 hm
  exact ⟨s2', t, T', hst', hne, ⟨i', s1', hf', hm'⟩, hT⟩

end SIMULATION_SEQUENCES

/-! ## Composing two forward simulations -/

theorem compose_forward_simulations :
    ∀ L1 L2 L3, forward_simulation L1 L2 → forward_simulation L2 L3 → forward_simulation L1 L3 := by
  intro L1 L2 L3 S12 S23
  obtain ⟨order, match_states, props⟩ := S12
  obtain ⟨order', match_states', props'⟩ := S23
  rename_i index index'
  refine Forward_simulation (index := index' × index) (lex_ord (Relation.TransGen order') order)
    (fun i s1 s3 => ∃ s2, match_states i.2 s1 s2 ∧ match_states' i.1 s2 s3) ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact wf_lex_ord _ _ props'.fsim_order_wf.transGen props.fsim_order_wf
  · intro s1 hi1
    obtain ⟨i1, s2, hi2, hm12⟩ := props.fsim_match_initial_states s1 hi1
    obtain ⟨i2, s3, hi3, hm23⟩ := props'.fsim_match_initial_states s2 hi2
    exact ⟨(i2, i1), s3, hi3, s2, hm12, hm23⟩
  · rintro ⟨i2, i1⟩ s1 s3 r ⟨s2, hm12, hm23⟩ hf
    exact props'.fsim_match_final_states i2 s2 s3 r hm23
      (props.fsim_match_final_states i1 s1 s2 r hm12 hf)
  · rintro s1 t s1' hs ⟨i2, i1⟩ s3 ⟨s2, hm12, hm23⟩
    obtain ⟨i1', s2', hst, hm12'⟩ := props.fsim_simulation s1 t s1' hs i1 s2 hm12
    rcases hst with hp | ⟨hz, ho1⟩
    · rcases simulation_plus props' _ _ _ hp i2 s3 hm23 with
        ⟨i2', s3', hp3, hm23'⟩ | ⟨i2', ho2, rfl, hm23'⟩
      · exact ⟨(i2', i1'), s3', .inl hp3, s2', hm12', hm23'⟩
      · exact ⟨(i2', i1'), s3, .inr ⟨star_refl _, lex_ord_left _ _ _ _ ho2⟩, s2', hm12', hm23'⟩
    · rcases star_inv _ _ _ _ hz with ⟨rfl, rfl⟩ | hp
      · exact ⟨(i2, i1'), s3, .inr ⟨star_refl _, lex_ord_right _ _ _ ho1⟩, _, hm12', hm23⟩
      · rcases simulation_plus props' _ _ _ hp i2 s3 hm23 with
          ⟨i2', s3', hp3, hm23'⟩ | ⟨i2', ho2, rfl, hm23'⟩
        · exact ⟨(i2', i1'), s3', .inl hp3, s2', hm12', hm23'⟩
        · exact ⟨(i2', i1'), s3, .inr ⟨star_refl _, lex_ord_left _ _ _ _ ho2⟩,
            s2', hm12', hm23'⟩
  · intro id
    rw [props'.fsim_public_preserved, props.fsim_public_preserved]

/-! # Receptiveness and determinacy -/

def single_events (L : semantics) : Prop :=
  ∀ s t s', Step L s t s' → t.length ≤ 1

structure receptive (L : semantics) : Prop where
  Receptive ::
  sr_receptive : ∀ s t1 s1 t2,
    Step L s t1 s1 → Events.match_traces (symbolenv L) t1 t2 → ∃ s2, Step L s t2 s2
  sr_traces :
    single_events L
export receptive (sr_receptive sr_traces)

structure determinate (L : semantics) : Prop where
  Determinate ::
  sd_determ : ∀ s t1 s1 t2 s2,
    Step L s t1 s1 → Step L s t2 s2 →
    Events.match_traces (symbolenv L) t1 t2 ∧ (t1 = t2 → s1 = s2)
  sd_traces :
    single_events L
  sd_initial_determ : ∀ s1 s2,
    initial_state L s1 → initial_state L s2 → s1 = s2
  sd_final_nostep : ∀ s r,
    final_state L s r → Nostep L s
  sd_final_determ : ∀ s r1 r2,
    final_state L s r1 → final_state L s r2 → r1 = r2
export determinate (sd_determ sd_traces sd_initial_determ sd_final_nostep sd_final_determ)

section DETERMINACY

variable (L : semantics)

variable (DET : determinate L)

include DET in
theorem sd_determ_1 :
    ∀ s t1 s1 t2 s2,
    Step L s t1 s1 → Step L s t2 s2 → Events.match_traces (symbolenv L) t1 t2 := by
  intro s t1 s1 t2 s2 h1 h2
  exact (DET.sd_determ s t1 s1 t2 s2 h1 h2).1

include DET in
theorem sd_determ_2 :
    ∀ s t s1 s2,
    Step L s t s1 → Step L s t s2 → s1 = s2 := by
  intro s t s1 s2 h1 h2
  exact (DET.sd_determ s t s1 t s2 h1 h2).2 rfl

include DET in
theorem sd_determ_3 :
    ∀ s t s1 s2,
    Step L s t s1 → Step L s Events.E0 s2 → t = Events.E0 ∧ s1 = s2 := by
  intro s t s1 s2 h1 h2
  have ht : t = Events.E0 := by cases sd_determ_1 L DET _ _ _ _ _ h1 h2; rfl
  subst ht
  exact ⟨rfl, sd_determ_2 L DET _ _ _ _ h1 h2⟩

-- Lean: two single-event, matching traces whose concatenations agree have equal parts
-- (inline in Rocq's proof of `star_determinacy`).
private theorem match_traces_app_inv {ge : Globalenvs.Senv.t} {t1 t2 t0 t3 : Events.trace}
    (MT : Events.match_traces ge t1 t0) (hL1 : t1.length ≤ 1) (hL2 : t0.length ≤ 1)
    (h : t1 ** t2 = t0 ** t3) : t1 = t0 ∧ t2 = t3 := by
  cases t1 with
  | nil =>
    cases MT
    exact ⟨rfl, by simpa using h⟩
  | cons e1 r1 =>
    cases t0 with
    | nil => cases MT
    | cons e0 r0 =>
      cases r1 with
      | cons _ _ => simp at hL1
      | nil =>
        cases r0 with
        | cons _ _ => simp at hL2
        | nil =>
          simp only [Events.Eapp, List.cons_append, List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, rfl⟩

include DET in
theorem star_determinacy :
    ∀ s t s', star (step L) (globalenv L) s t s' →
    ∀ s'', star (step L) (globalenv L) s t s'' → star (step L) (globalenv L) s' Events.E0 s'' ∨ star (step L) (globalenv L) s'' Events.E0 s' := by
  intro s t s' h
  induction h with
  | star_refl s => intro s'' h; exact .inl h
  | star_step hs hrest ht ih =>
    intro s'' h'
    cases h' with
    | star_refl => exact .inr (star_step hs hrest ht)
    | star_step hs' hrest' ht' =>
      have MT := sd_determ_1 L DET _ _ _ _ _ hs hs'
      obtain ⟨rfl, rfl⟩ := match_traces_app_inv MT (DET.sd_traces _ _ _ hs)
        (DET.sd_traces _ _ _ hs') (ht.symm.trans ht')
      have := sd_determ_2 L DET _ _ _ _ hs hs'
      subst this
      exact ih _ hrest'

end DETERMINACY

/-! Extra simulation diagrams for determinate languages. -/

section FORWARD_SIMU_DETERM

variable (L1 : semantics)

variable (L2 : semantics)

variable (L1det : determinate L1)

variable {index : Type}

variable (order : index → index → Prop)

variable (wf_order : WellFounded order)

variable (match_states : index → state L1 → state L2 → Prop)

variable (match_initial_states :
  ∀ s1, initial_state L1 s1 →
  ∃ i s2, initial_state L2 s2 ∧ match_states i s1 s2)

variable (match_final_states :
  ∀ i s1 s2 r,
  match_states i s1 s2 →
  final_state L1 s1 r →
  final_state L2 s2 r)

variable (simulation :
  ∀ s1 t s1', Step L1 s1 t s1' →
  ∀ i s2, match_states i s1 s2 →
  ∃ s1'' i' s2',
      star (step L1) (globalenv L1) s1' Events.E0 s1''
   ∧ (plus (step L2) (globalenv L2) s2 t s2' ∨ (star (step L2) (globalenv L2) s2 t s2' ∧ order i' i))
   ∧ match_states i' s1'' s2')

variable (public_preserved :
  ∀ id, Globalenvs.Senv.t.public_symbol (symbolenv L2) id = Globalenvs.Senv.t.public_symbol (symbolenv L1) id)

include L1det in
theorem star_match_eventually :
    ∀ s1 s1', star (step L1) (globalenv L1) s1 Events.E0 s1' →
    ∀ i s2, match_states i s1' s2 →
    ∃ n, eventually (step L1) (final_state L1) (globalenv L1) n s1 (fun s1'' => match_states i s1'' s2) := by
  intro s10 s10' STAR0
  refine star_E0_ind (globalenv L1)
    (fun s10 s10' => ∀ i s2, match_states i s10' s2 →
      ∃ n, eventually (step L1) (final_state L1) (globalenv L1) n s10 (fun s1'' => match_states i s1'' s2)) ?_ ?_ s10 s10' STAR0
  · intro s1 i s2 M
    exact ⟨0, eventually_now M⟩
  · intro s1 s1' s1'' STEP IH i s2 M
    obtain ⟨n, MS⟩ := IH i s2 M
    refine ⟨n + 1, eventually_later ?_ ?_ ?_⟩
    · intro r hf
      exact L1det.sd_final_nostep _ _ hf _ _ STEP
    · intro t s' hs
      exact (sd_determ_3 L1 L1det _ _ _ _ hs STEP).1
    · intro t s' hs
      obtain ⟨rfl, rfl⟩ := sd_determ_3 L1 L1det _ _ _ _ hs STEP
      exact MS

include L1det wf_order match_initial_states match_final_states simulation public_preserved in
theorem forward_simulation_determ : forward_simulation L1 L2 := by
  apply forward_simulation_eventually L1 L2 order match_states wf_order match_initial_states
    match_final_states _ public_preserved
  intro s1 t s1' hs i s2 hm
  obtain ⟨s1'', i', s2', hA, hB, hC⟩ := simulation s1 t s1' hs i s2 hm
  obtain ⟨n, hD⟩ := star_match_eventually L1 L2 L1det match_states _ _ hA i' s2' hC
  exact ⟨n, i', s2', hB, hD⟩

end FORWARD_SIMU_DETERM

/-! A few useful special cases. -/

section FORWARD_SIMU_DETERM_DIAGRAMS

variable (L1 : semantics)

variable (L2 : semantics)

variable (L1det : determinate L1)

variable (match_states : state L1 → state L2 → Prop)

variable (public_preserved :
  ∀ id, Globalenvs.Senv.t.public_symbol (symbolenv L2) id = Globalenvs.Senv.t.public_symbol (symbolenv L1) id)

variable (match_initial_states :
  ∀ s1, initial_state L1 s1 →
  ∃ s2, initial_state L2 s2 ∧ match_states s1 s2)

variable (match_final_states :
  ∀ s1 s2 r,
  match_states s1 s2 →
  final_state L1 s1 r →
  final_state L2 s2 r)

section SIMU_DETERM_STAR

variable (measure : state L1 → Nat)

variable (simulation :
  ∀ s1 t s1', Step L1 s1 t s1' →
  ∀ s2, match_states s1 s2 →
  ∃ s1'' s2',
      star (step L1) (globalenv L1) s1' Events.E0 s1''
   ∧ (plus (step L2) (globalenv L2) s2 t s2' ∨ (star (step L2) (globalenv L2) s2 t s2' ∧ measure s1'' < measure s1))
   ∧ match_states s1'' s2')

include L1det public_preserved match_initial_states match_final_states simulation in
theorem forward_simulation_determ_star : forward_simulation L1 L2 := by
  apply forward_simulation_determ L1 L2 L1det (fun a b => measure a < measure b)
    (InvImage.wf measure Nat.lt_wfRel.wf) (fun i s1 s2 => i = s1 ∧ match_states s1 s2)
  · intro s1 hi
    obtain ⟨s2, hA, hB⟩ := match_initial_states s1 hi
    exact ⟨s1, s2, hA, rfl, hB⟩
  · intro i s1 s2 r hm hf
    exact match_final_states s1 s2 r hm.2 hf
  · intro s1 t s1' hs i s2 hm
    obtain ⟨rfl, hm⟩ := hm
    obtain ⟨s1'', s2', hA, hB, hC⟩ := simulation _ t s1' hs s2 hm
    exact ⟨s1'', s1'', s2', hA, hB, rfl, hC⟩
  · exact public_preserved

end SIMU_DETERM_STAR

section SIMU_DETERM_PLUS

variable (simulation :
  ∀ s1 t s1', Step L1 s1 t s1' →
  ∀ s2, match_states s1 s2 →
  ∃ s1'' s2', star (step L1) (globalenv L1) s1' Events.E0 s1'' ∧ plus (step L2) (globalenv L2) s2 t s2' ∧ match_states s1'' s2')

include L1det public_preserved match_initial_states match_final_states simulation in
theorem forward_simulation_determ_plus : forward_simulation L1 L2 := by
  apply forward_simulation_determ_star L1 L2 L1det match_states public_preserved
    match_initial_states match_final_states (fun _ => 0)
  intro s1 t s1' hs s2 hm
  obtain ⟨s1'', s2', hA, hB, hC⟩ := simulation s1 t s1' hs s2 hm
  exact ⟨s1'', s2', hA, .inl hB, hC⟩

end SIMU_DETERM_PLUS

section SIMU_DETERM_ONE

variable (simulation :
  ∀ s1 t s1', Step L1 s1 t s1' →
  ∀ s2, match_states s1 s2 →
  ∃ s1'' s2', star (step L1) (globalenv L1) s1' Events.E0 s1'' ∧ Step L2 s2 t s2' ∧ match_states s1'' s2')

include L1det public_preserved match_initial_states match_final_states simulation in
theorem forward_simulation_determ_one : forward_simulation L1 L2 := by
  apply forward_simulation_determ_plus L1 L2 L1det match_states public_preserved
    match_initial_states match_final_states
  intro s1 t s1' hs s2 hm
  obtain ⟨s1'', s2', hA, hB, hC⟩ := simulation s1 t s1' hs s2 hm
  exact ⟨s1'', s2', hA, plus_one _ _ _ _ hB, hC⟩

end SIMU_DETERM_ONE

end FORWARD_SIMU_DETERM_DIAGRAMS

/-! # Backward simulations between two transition semantics. -/

def safe (L : semantics) (s : state L) : Prop :=
  ∀ s',
  star (step L) (globalenv L) s Events.E0 s' →
  (∃ r, final_state L s' r)
  ∨ (∃ t, ∃ s'', Step L s' t s'')

theorem star_safe :
    ∀ (L : semantics) s s',
    star (step L) (globalenv L) s Events.E0 s' → safe L s → safe L s' := by
  intro L s s' h hs s'' h'
  exact hs s'' (star_trans _ _ _ _ h _ _ _ h' rfl)

/-- The general form of a backward simulation. -/
structure bsim_properties (L1 L2 : semantics) (index : Type) (order : index → index → Prop) (match_states : index → state L1 → state L2 → Prop) : Prop where
  bsim_order_wf : WellFounded order
  bsim_initial_states_exist :
    ∀ s1, initial_state L1 s1 → ∃ s2, initial_state L2 s2
  bsim_match_initial_states :
    ∀ s1 s2, initial_state L1 s1 → initial_state L2 s2 →
    ∃ i, ∃ s1', initial_state L1 s1' ∧ match_states i s1' s2
  bsim_match_final_states :
    ∀ i s1 s2 r,
    match_states i s1 s2 → safe L1 s1 → final_state L2 s2 r →
    ∃ s1', star (step L1) (globalenv L1) s1 Events.E0 s1' ∧ final_state L1 s1' r
  bsim_progress :
    ∀ i s1 s2,
    match_states i s1 s2 → safe L1 s1 →
    (∃ r, final_state L2 s2 r) ∨
    (∃ t, ∃ s2', Step L2 s2 t s2')
  bsim_simulation :
    ∀ s2 t s2', Step L2 s2 t s2' →
    ∀ i s1, match_states i s1 s2 → safe L1 s1 →
    ∃ i', ∃ s1',
       (plus (step L1) (globalenv L1) s1 t s1' ∨ (star (step L1) (globalenv L1) s1 t s1' ∧ order i' i))
    ∧ match_states i' s1' s2'
  bsim_public_preserved :
    ∀ id, Globalenvs.Senv.t.public_symbol (symbolenv L2) id = Globalenvs.Senv.t.public_symbol (symbolenv L1) id
export bsim_properties (bsim_order_wf bsim_initial_states_exist bsim_match_initial_states
  bsim_match_final_states bsim_progress bsim_simulation bsim_public_preserved)

-- Rocq: Arguments bsim_properties: clear implicits.

inductive backward_simulation (L1 L2 : semantics) : Prop where
  | Backward_simulation {index : Type}
      (order : index → index → Prop)
      (match_states : index → state L1 → state L2 → Prop)
      (props : bsim_properties L1 L2 index order match_states)
export backward_simulation (Backward_simulation)

-- Rocq: Arguments Backward_simulation {L1 L2 index} order match_states props.

/-- An alternate form of the simulation diagram -/
theorem bsim_simulation' :
    ∀ {L1 L2 index order match_states}, bsim_properties L1 L2 index order match_states →
    ∀ i s2 t s2', Step L2 s2 t s2' →
    ∀ s1, match_states i s1 s2 → safe L1 s1 →
    (∃ i', ∃ s1', plus (step L1) (globalenv L1) s1 t s1' ∧ match_states i' s1' s2')
    ∨ (∃ i', order i' i ∧ t = Events.E0 ∧ match_states i' s1 s2') := by
  intro L1 L2 index order match_states S i s2 t s2' hs s1 hm hsafe
  obtain ⟨i', s1', hp | ⟨hst, hord⟩, hm'⟩ := S.bsim_simulation s2 t s2' hs i s1 hm hsafe
  · exact .inl ⟨i', s1', hp, hm'⟩
  · rcases star_inv _ _ _ _ hst with ⟨rfl, rfl⟩ | hp
    · exact .inr ⟨i', hord, rfl, hm'⟩
    · exact .inl ⟨i', s1', hp, hm'⟩

/-! ## Backward simulation diagrams. -/

/-! Various simulation diagrams that imply backward simulation. -/

section BACKWARD_SIMU_DIAGRAMS

variable (L1 : semantics)

variable (L2 : semantics)

variable (public_preserved :
  ∀ id, Globalenvs.Senv.t.public_symbol (symbolenv L2) id = Globalenvs.Senv.t.public_symbol (symbolenv L1) id)

variable (match_states : state L1 → state L2 → Prop)

variable (initial_states_exist :
  ∀ s1, initial_state L1 s1 → ∃ s2, initial_state L2 s2)

variable (match_initial_states :
  ∀ s1 s2, initial_state L1 s1 → initial_state L2 s2 →
  ∃ s1', initial_state L1 s1' ∧ match_states s1' s2)

variable (match_final_states :
  ∀ s1 s2 r,
  match_states s1 s2 → final_state L2 s2 r → final_state L1 s1 r)

variable (progress :
  ∀ s1 s2,
  match_states s1 s2 → safe L1 s1 →
  (∃ r, final_state L2 s2 r) ∨
  (∃ t, ∃ s2', Step L2 s2 t s2'))

section BACKWARD_SIMULATION_PLUS

variable (simulation :
  ∀ s2 t s2', Step L2 s2 t s2' →
  ∀ s1, match_states s1 s2 → safe L1 s1 →
  ∃ s1', plus (step L1) (globalenv L1) s1 t s1' ∧ match_states s1' s2')

include public_preserved initial_states_exist match_initial_states match_final_states progress
  simulation in
theorem backward_simulation_plus : backward_simulation L1 L2 := by
  refine Backward_simulation (index := Unit) (fun _ _ => False) (fun _ s1 s2 => match_states s1 s2)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => .intro _ (fun _ h => h.elim)⟩
  · exact initial_states_exist
  · intro s1 s2 h1 h2
    obtain ⟨s1', hA, hB⟩ := match_initial_states s1 s2 h1 h2
    exact ⟨(), s1', hA, hB⟩
  · intro _ s1 s2 r hm _ hf
    exact ⟨s1, star_refl _, match_final_states s1 s2 r hm hf⟩
  · intro _ s1 s2 hm hsafe
    exact progress s1 s2 hm hsafe
  · intro s2 t s2' hs _ s1 hm hsafe
    obtain ⟨s1', hA, hB⟩ := simulation s2 t s2' hs s1 hm hsafe
    exact ⟨(), s1', .inl hA, hB⟩
  · exact public_preserved

end BACKWARD_SIMULATION_PLUS

end BACKWARD_SIMU_DIAGRAMS

/-! ## Backward simulation of transition sequences -/

section BACKWARD_SIMULATION_SEQUENCES

variable {L1 L2 : semantics} {index : Type} {order : index → index → Prop}
  {match_states : index → state L1 → state L2 → Prop}
  (S : bsim_properties L1 L2 index order match_states)

include S in
theorem bsim_E0_star :
    ∀ s2 s2', star (step L2) (globalenv L2) s2 Events.E0 s2' →
    ∀ i s1, match_states i s1 s2 → safe L1 s1 →
    ∃ i', ∃ s1', star (step L1) (globalenv L1) s1 Events.E0 s1' ∧ match_states i' s1' s2' := by
  intro s20 s20' STAR0
  refine star_E0_ind (globalenv L2)
    (fun s20 s20' => ∀ i s1, match_states i s1 s20 → safe L1 s1 →
      ∃ i', ∃ s1', star (step L1) (globalenv L1) s1 Events.E0 s1' ∧ match_states i' s1' s20') ?_ ?_ s20 s20' STAR0
  · intro s i s1 hm _
    exact ⟨i, s1, star_refl _, hm⟩
  · intro s1 s2 s3 hs IH i s0 hm hsafe
    obtain ⟨i', s1', hA, hB⟩ := S.bsim_simulation _ _ _ hs i s0 hm hsafe
    have hst : star (step L1) (globalenv L1) s0 Events.E0 s1' := hA.elim (plus_star _ _ _ _) And.left
    obtain ⟨i'', s1'', hC, hD⟩ := IH i' s1' hB (star_safe _ _ _ hst hsafe)
    exact ⟨i'', s1'', star_trans _ _ _ _ hst _ _ _ hC rfl, hD⟩

include S in
theorem bsim_safe :
    ∀ i s1 s2,
    match_states i s1 s2 → safe L1 s1 → safe L2 s2 := by
  intro i s1 s2 hm hsafe s2' hst
  obtain ⟨i', s1', hA, hB⟩ := bsim_E0_star S _ _ hst i s1 hm hsafe
  exact S.bsim_progress i' s1' s2' hB (star_safe _ _ _ hA hsafe)

include S in
theorem bsim_E0_plus :
    ∀ s2 t s2', plus (step L2) (globalenv L2) s2 t s2' → t = Events.E0 →
    ∀ i s1, match_states i s1 s2 → safe L1 s1 →
       (∃ i', ∃ s1', plus (step L1) (globalenv L1) s1 Events.E0 s1' ∧ match_states i' s1' s2')
    ∨ (∃ i', Relation.TransGen order i' i ∧ match_states i' s1 s2') := by
  intro s2 t s2' h
  refine plus_ind2 (globalenv L2) (fun s2 t s2' => t = Events.E0 →
    ∀ i s1, match_states i s1 s2 → safe L1 s1 →
       (∃ i', ∃ s1', plus (step L1) (globalenv L1) s1 Events.E0 s1' ∧ match_states i' s1' s2')
    ∨ (∃ i', Relation.TransGen order i' i ∧ match_states i' s1 s2')) ?_ ?_ s2 t s2' h
  · intro s2 t s2' hs ht i s1 hm hsafe
    subst ht
    rcases bsim_simulation' S i s2 Events.E0 s2' hs s1 hm hsafe with
      ⟨i', s1', hA, hB⟩ | ⟨i', hA, _, hC⟩
    · exact .inl ⟨i', s1', hA, hB⟩
    · exact .inr ⟨i', .single hA, hC⟩
  · intro s1x t1 s2x t2 s3 t hs hp IH ht hE i s1 hm hsafe
    subst hE
    obtain ⟨rfl, rfl⟩ := app_E0_inv ht
    rcases bsim_simulation' S i s1x Events.E0 s2x hs s1 hm hsafe with
      ⟨i', s1', hA, hB⟩ | ⟨i', hA, _, hC⟩
    · obtain ⟨i'', s1'', hP, hQ⟩ := bsim_E0_star S _ _ (plus_star _ _ _ _ hp) i' s1' hB
        (star_safe _ _ _ (plus_star _ _ _ _ hA) hsafe)
      exact .inl ⟨i'', s1'', plus_star_trans _ _ _ _ _ _ _ hA hP rfl, hQ⟩
    · rcases IH rfl i' s1 hC hsafe with hP | ⟨i'', hP, hQ⟩
      · exact .inl hP
      · exact .inr ⟨i'', hP.tail hA, hQ⟩

omit S in
theorem star_non_E0_split :
    ∀ s2 t s2', star (step L2) (globalenv L2) s2 t s2' → t.length = 1 →
    ∃ s2x, ∃ s2y, star (step L2) (globalenv L2) s2 Events.E0 s2x ∧ Step L2 s2x t s2y ∧ star (step L2) (globalenv L2) s2y Events.E0 s2' := by
  intro s2 t s2' h
  induction h with
  | star_refl s => intro hl; simp at hl
  | star_step hs hrest ht ih =>
    intro hl
    subst ht
    rename_i s1 t1 sa t2 sb
    have EITHER : t1 = Events.E0 ∨ t2 = Events.E0 := by
      simp only [Events.Eapp, List.length_append] at hl
      cases t1 with
      | nil => exact .inl rfl
      | cons _ _ => cases t2 with
        | nil => exact .inr rfl
        | cons _ _ => simp at hl; omega
    rcases EITHER with rfl | rfl
    · obtain ⟨s2x, s2y, hA, hB, hC⟩ := ih (by simpa using hl)
      exact ⟨s2x, s2y, star_left _ _ _ _ _ _ _ hs hA rfl, hB, hC⟩
    · exact ⟨s1, sa, star_refl _, by simpa using hs, hrest⟩

end BACKWARD_SIMULATION_SEQUENCES

/-! ## Composing two backward simulations -/

section COMPOSE_BACKWARD_SIMULATIONS

variable (L1 : semantics)

variable (L2 : semantics)

variable (L3 : semantics)

variable (L3_single_events : single_events L3)

variable {index : Type} {order : index → index → Prop}
  {match_states : index → state L1 → state L2 → Prop}
  (S12 : bsim_properties L1 L2 index order match_states)

variable {index' : Type} {order' : index' → index' → Prop}
  {match_states' : index' → state L2 → state L3 → Prop}
  (S23 : bsim_properties L2 L3 index' order' match_states')

local notation "bb_index" => (index × index')

variable (order order') in
def bb_order : bb_index → bb_index → Prop := lex_ord (Relation.TransGen order) order'

variable (match_states match_states') in
inductive bb_match_states : bb_index → state L1 → state L3 → Prop where
  | bb_match_later : ∀ {i1 i2 s1 s3 s2x s2y},
      match_states i1 s1 s2x → star (step L2) (globalenv L2) s2x Events.E0 s2y → match_states' i2 s2y s3 →
      bb_match_states (i1, i2) s1 s3
export bb_match_states (bb_match_later)

theorem bb_match_at : ∀ i1 i2 s1 s3 s2,
    match_states i1 s1 s2 → match_states' i2 s2 s3 →
    bb_match_states L1 L2 L3 match_states match_states' (i1, i2) s1 s3 := by
  intro i1 i2 s1 s3 s2 h1 h2
  exact bb_match_later h1 (star_refl _) h2

include L3_single_events S12 S23 in
theorem bb_simulation_base :
    ∀ s3 t s3', Step L3 s3 t s3' →
    ∀ i1 s1 i2 s2, match_states i1 s1 s2 → match_states' i2 s2 s3 → safe L1 s1 →
    ∃ i', ∃ s1',
      (plus (step L1) (globalenv L1) s1 t s1' ∨ (star (step L1) (globalenv L1) s1 t s1' ∧ bb_order order order' i' (i1, i2)))
      ∧ bb_match_states L1 L2 L3 match_states match_states' i' s1' s3' := by
  intro s3 t s3' hstep i1 s1 i2 s2 hm12 hm23 hsafe
  have hsafe2 : safe L2 s2 := bsim_safe S12 i1 s1 s2 hm12 hsafe
  rcases bsim_simulation' S23 i2 s3 t s3' hstep s2 hm23 hsafe2 with
    ⟨i2', s2', hp2, hm23'⟩ | ⟨i2', ho2, rfl, hm23'⟩
  · have ht : t = Events.E0 ∨ t.length = 1 := by
      have hlen := L3_single_events _ _ _ hstep
      cases t with
      | nil => exact .inl rfl
      | cons ev rest => right; simp only [List.length_cons] at hlen ⊢; omega
    rcases ht with rfl | ht
    · rcases bsim_E0_plus S12 _ _ _ hp2 rfl i1 s1 hm12 hsafe with
        ⟨i1', s1', hp1, hm12'⟩ | ⟨i1', ho1, hm12'⟩
      · exact ⟨(i1', i2'), s1', .inl hp1, bb_match_at L1 L2 L3 _ _ _ _ _ hm12' hm23'⟩
      · exact ⟨(i1', i2'), s1, .inr ⟨star_refl _, lex_ord_left _ _ _ _ ho1⟩,
          bb_match_at L1 L2 L3 _ _ _ _ _ hm12' hm23'⟩
    · obtain ⟨s2x, s2y, hpre, hone, hpost⟩ :=
        star_non_E0_split _ _ _ (plus_star _ _ _ _ hp2) ht
      obtain ⟨i1x, s1x, hpre1, hmx⟩ := bsim_E0_star S12 _ _ hpre i1 s1 hm12 hsafe
      have hsafex : safe L1 s1x := star_safe _ _ _ hpre1 hsafe
      rcases bsim_simulation' S12 i1x s2x t s2y hone s1x hmx hsafex with
        ⟨i1y, s1y, hp1, hmy⟩ | ⟨_, _, hnil, _⟩
      · exact ⟨(i1y, i2'), s1y, .inl (star_plus_trans _ _ _ _ _ _ _ hpre1 hp1 rfl),
          bb_match_later hmy hpost hm23'⟩
      · subst hnil; simp at ht
  · exact ⟨(i1, i2'), s1, .inr ⟨star_refl _, lex_ord_right _ _ _ ho2⟩,
      bb_match_at L1 L2 L3 _ _ _ _ _ hm12 hm23'⟩

include L3_single_events S12 S23 in
theorem bb_simulation :
    ∀ s3 t s3', Step L3 s3 t s3' →
    ∀ i s1, bb_match_states L1 L2 L3 match_states match_states' i s1 s3 → safe L1 s1 →
    ∃ i', ∃ s1',
      (plus (step L1) (globalenv L1) s1 t s1' ∨ (star (step L1) (globalenv L1) s1 t s1' ∧ bb_order order order' i' i))
      ∧ bb_match_states L1 L2 L3 match_states match_states' i' s1' s3' := by
  intro s3 t s3' hstep i s1 hm hsafe
  cases hm with
  | @bb_match_later i1 i2 _ _ s2x s2y hm12 hmiddle hm23 =>
    rcases star_inv _ _ _ _ hmiddle with ⟨rfl, _⟩ | hplus
    · exact bb_simulation_base L1 L2 L3 L3_single_events S12 S23 _ _ _ hstep _ _ _ _ hm12 hm23 hsafe
    · rcases bsim_E0_plus S12 _ _ _ hplus rfl i1 s1 hm12 hsafe with
        ⟨i1', s1', hp1, hm12'⟩ | ⟨i1', ho1, hm12'⟩
      · have hsafe' : safe L1 s1' := star_safe _ _ _ (plus_star _ _ _ _ hp1) hsafe
        obtain ⟨i', s1'', hrun, hm'⟩ :=
          bb_simulation_base L1 L2 L3 L3_single_events S12 S23 _ _ _ hstep _ _ _ _ hm12' hm23 hsafe'
        refine ⟨i', s1'', .inl ?_, hm'⟩
        rcases hrun with hpos | ⟨hstar, _⟩
        · exact plus_trans _ _ _ _ _ _ _ hp1 hpos (by simp)
        · exact plus_star_trans _ _ _ _ _ _ _ hp1 hstar (by simp)
      · obtain ⟨i', s1', hrun, hm'⟩ :=
          bb_simulation_base L1 L2 L3 L3_single_events S12 S23 _ _ _ hstep _ _ _ _ hm12' hm23 hsafe
        rcases hrun with hpos | ⟨hstar, horder⟩
        · exact ⟨i', s1', .inl hpos, hm'⟩
        · refine ⟨i', s1', .inr ⟨hstar, ?_⟩, hm'⟩
          cases horder with
          | lex_ord_left _ _ _ _ hfirst => exact lex_ord_left _ _ _ _ (hfirst.trans ho1)
          | lex_ord_right _ _ _ _ => exact lex_ord_left _ _ _ _ ho1

end COMPOSE_BACKWARD_SIMULATIONS

theorem compose_backward_simulation :
    ∀ L1 L2 L3,
    single_events L3 → backward_simulation L1 L2 → backward_simulation L2 L3 →
    backward_simulation L1 L3 := by
  intro L1 L2 L3 L3single S12 S23
  obtain ⟨order, match_states, props⟩ := S12
  obtain ⟨order', match_states', props'⟩ := S23
  refine Backward_simulation (bb_order order order')
    (bb_match_states L1 L2 L3 match_states match_states') ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wf_lex_ord _ _ props.bsim_order_wf.transGen props'.bsim_order_wf
  · intro s1 hi1
    obtain ⟨s2, hi2⟩ := props.bsim_initial_states_exist s1 hi1
    exact props'.bsim_initial_states_exist s2 hi2
  · intro s1 s3 hi1 hi3
    obtain ⟨s2, hi2⟩ := props.bsim_initial_states_exist s1 hi1
    obtain ⟨i2, s2', hi2', hm23⟩ := props'.bsim_match_initial_states s2 s3 hi2 hi3
    obtain ⟨i1, s1', hi1', hm12⟩ := props.bsim_match_initial_states s1 s2' hi1 hi2'
    exact ⟨(i1, i2), s1', hi1', bb_match_at L1 L2 L3 _ _ _ _ _ hm12 hm23⟩
  · intro i s1 s3 r hm hsafe hf3
    cases hm with
    | @bb_match_later i1 i2 _ _ s2x s2y hm12 hmiddle hm23 =>
      have hsafe2x : safe L2 s2x := bsim_safe props _ _ _ hm12 hsafe
      have hsafe2y : safe L2 s2y := star_safe _ _ _ hmiddle hsafe2x
      obtain ⟨s2z, hfinal2, hf2⟩ := props'.bsim_match_final_states i2 s2y s3 r hm23 hsafe2y hf3
      obtain ⟨i1', s1', hmiddle1, hm12'⟩ :=
        bsim_E0_star props _ _ (star_trans _ _ _ _ hmiddle _ _ _ hfinal2 rfl) _ _ hm12 hsafe
      obtain ⟨s1'', hfinal1, hf1⟩ :=
        props.bsim_match_final_states i1' s1' s2z r hm12' (star_safe _ _ _ hmiddle1 hsafe) hf2
      exact ⟨s1'', star_trans _ _ _ _ hmiddle1 _ _ _ hfinal1 rfl, hf1⟩
  · intro i s1 s3 hm hsafe
    cases hm with
    | @bb_match_later i1 i2 _ _ s2x s2y hm12 hmiddle hm23 =>
      have hsafe2x : safe L2 s2x := bsim_safe props _ _ _ hm12 hsafe
      exact props'.bsim_progress i2 s2y s3 hm23 (star_safe _ _ _ hmiddle hsafe2x)
  · intro s3 t s3' hs i s1 hm hsafe
    exact bb_simulation L1 L2 L3 L3single props props' s3 t s3' hs i s1 hm hsafe
  · intro id
    rw [props'.bsim_public_preserved, props.bsim_public_preserved]

/-! ## Converting a forward simulation to a backward simulation -/

section FORWARD_TO_BACKWARD

variable {L1 L2 : semantics} {index : Type} {order : index → index → Prop}
  {match_states : index → state L1 → state L2 → Prop}
  (FS : fsim_properties L1 L2 index order match_states)

variable (L1_receptive : receptive L1)

variable (L2_determinate : determinate L2)

/-! Exploiting forward simulation -/

inductive f2b_transitions (match_states : index → state L1 → state L2 → Prop) :
    state L1 → state L2 → Prop where
  | f2b_trans_final : ∀ {s1 s2 s1' r},
      star (step L1) (globalenv L1) s1 Events.E0 s1' →
      final_state L1 s1' r →
      final_state L2 s2 r →
      f2b_transitions match_states s1 s2
  | f2b_trans_step : ∀ {s1 s2 s1' t s1'' s2' i' i''},
      star (step L1) (globalenv L1) s1 Events.E0 s1' →
      Step L1 s1' t s1'' →
      plus (step L2) (globalenv L2) s2 t s2' →
      match_states i' s1' s2 →
      match_states i'' s1'' s2' →
      f2b_transitions match_states s1 s2
export f2b_transitions (f2b_trans_final f2b_trans_step)

include FS in
theorem f2b_progress :
    ∀ i s1 s2, match_states i s1 s2 → safe L1 s1 → f2b_transitions match_states s1 s2 := by
  intro i
  induction i using FS.fsim_order_wf.induction with
  | _ i ih =>
  intro s1 s2 hm hsafe
  rcases hsafe s1 (star_refl s1) with ⟨r, hf1⟩ | ⟨t, s1', hs1⟩
  · exact f2b_trans_final (star_refl _) hf1 (FS.fsim_match_final_states i s1 s2 r hm hf1)
  · obtain ⟨i', s2', hp | ⟨hz, hord⟩, hm'⟩ := FS.fsim_simulation s1 t s1' hs1 i s2 hm
    · exact f2b_trans_step (star_refl _) hs1 hp hm hm'
    · rcases star_inv _ _ _ _ hz with ⟨rfl, rfl⟩ | hp
      · have hsafe' : safe L1 s1' := star_safe _ _ _ (star_one _ _ _ _ hs1) hsafe
        cases ih i' hord s1' _ hm' hsafe' with
        | f2b_trans_final hpre hf1' hf2 =>
          exact f2b_trans_final (star_left _ _ _ _ _ _ _ hs1 hpre rfl) hf1' hf2
        | f2b_trans_step hpre hs hp hmPre hmPost =>
          exact f2b_trans_step (star_left _ _ _ _ _ _ _ hs1 hpre rfl) hs hp hmPre hmPost
      · exact f2b_trans_step (star_refl _) hs1 hp hm hm'

include FS in
theorem fsim_simulation_not_E0 :
    ∀ s1 t s1', Step L1 s1 t s1' → t ≠ Events.E0 →
    ∀ i s2, match_states i s1 s2 →
    ∃ i', ∃ s2', plus (step L2) (globalenv L2) s2 t s2' ∧ match_states i' s1' s2' := by
  intro s1 t s1' hs ht i s2 hm
  obtain ⟨i', s2', hp | ⟨hz, _⟩, hm'⟩ := FS.fsim_simulation s1 t s1' hs i s2 hm
  · exact ⟨i', s2', hp, hm'⟩
  · rcases star_inv _ _ _ _ hz with ⟨_, ht'⟩ | hp
    · exact absurd ht' ht
    · exact ⟨i', s2', hp, hm'⟩

/-! Exploiting determinacy -/

theorem silent_or_not_silent :
    ∀ t : Events.trace, t = Events.E0 ∨ t ≠ Events.E0 := by
  intro t
  cases t with
  | nil => exact .inl rfl
  | cons _ _ => exact .inr (by simp)

theorem not_silent_length :
    ∀ t1 t2 : Events.trace, (t1 ** t2).length ≤ 1 → t1 = Events.E0 ∨ t2 = Events.E0 := by
  intro t1 t2 h
  cases t1 with
  | nil => exact .inl rfl
  | cons _ _ =>
    right
    apply List.eq_nil_of_length_eq_zero
    simp only [Events.Eapp, List.length_append, List.length_cons] at h
    omega

include FS L2_determinate in
theorem f2b_determinacy_inv :
    ∀ s2 t' s2' t'' s2'',
    Step L2 s2 t' s2' → Step L2 s2 t'' s2'' →
    (t' = Events.E0 ∧ t'' = Events.E0 ∧ s2' = s2'')
    ∨ (t' ≠ Events.E0 ∧ t'' ≠ Events.E0 ∧ Events.match_traces (symbolenv L1) t' t'') := by
  intro s2 t' s2' t'' s2'' h' h''
  have hm := sd_determ_1 L2 L2_determinate _ _ _ _ _ h' h''
  rcases silent_or_not_silent t' with ht' | ht'
  · subst ht'
    cases hm
    exact .inl ⟨rfl, rfl, sd_determ_2 L2 L2_determinate _ _ _ _ h' h''⟩
  · have ht'' : t'' ≠ Events.E0 := fun h => by subst h; cases hm; exact ht' rfl
    exact .inr ⟨ht', ht'', Events.match_traces_preserved
      (fun id => (FS.fsim_public_preserved id).symm) _ _ hm⟩

omit FS in
include L2_determinate in
theorem f2b_determinacy_star :
    ∀ s s1, star (step L2) (globalenv L2) s Events.E0 s1 →
    ∀ t s2 s3,
    Step L2 s1 t s2 → t ≠ Events.E0 →
    star (step L2) (globalenv L2) s t s3 →
    star (step L2) (globalenv L2) s1 t s3 := by
  intro s s1 hsilent
  refine star_E0_ind (globalenv L2)
    (fun s s1 => ∀ t s2 s3, Step L2 s1 t s2 → t ≠ Events.E0 → star (step L2) (globalenv L2) s t s3 → star (step L2) (globalenv L2) s1 t s3)
    ?_ ?_ s s1 hsilent
  · intro s t s2 s3 _ _ h
    exact h
  · intro sa sb sc hsilentStep ih t s2 s3 hstep ht hstar
    cases hstar with
    | star_refl => exact absurd rfl ht
    | star_step hfirst htail heq =>
      obtain ⟨hta, hst⟩ := sd_determ_3 L2 L2_determinate _ _ _ _ hfirst hsilentStep
      subst hta hst
      exact ih t s2 s3 hstep ht (by simpa [heq] using htail)

/-! Orders -/

inductive f2b_index : Type where
  | F2BI_before (n : Nat)
  | F2BI_after (n : Nat)
export f2b_index (F2BI_before F2BI_after)

inductive f2b_order : f2b_index → f2b_index → Prop where
  | f2b_order_before : ∀ {n n'},
      n' < n →
      f2b_order (F2BI_before n') (F2BI_before n)
  | f2b_order_after : ∀ {n n'},
      n' < n →
      f2b_order (F2BI_after n') (F2BI_after n)
  | f2b_order_switch : ∀ n n',
      f2b_order (F2BI_before n') (F2BI_after n)
export f2b_order (f2b_order_before f2b_order_after f2b_order_switch)

theorem wf_f2b_order :
    WellFounded f2b_order := by
  have beforeAcc : ∀ n, Acc f2b_order (F2BI_before n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      constructor
      intro idx hidx
      cases hidx with
      | f2b_order_before hlt => exact ih _ hlt
  have afterAcc : ∀ n, Acc f2b_order (F2BI_after n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      constructor
      intro idx hidx
      cases hidx with
      | f2b_order_after hlt => exact ih _ hlt
      | f2b_order_switch => exact beforeAcc _
  exact ⟨fun idx => by cases idx with
    | F2BI_before n => exact beforeAcc n
    | F2BI_after n => exact afterAcc n⟩

/-! Constructing the backward simulation -/

inductive f2b_match_states (match_states : index → state L1 → state L2 → Prop) :
    f2b_index → state L1 → state L2 → Prop where
  | f2b_match_at : ∀ {i s1 s2},
      match_states i s1 s2 →
      f2b_match_states match_states (F2BI_after 0) s1 s2
  | f2b_match_before : ∀ {s1 t s1' s2b s2 n s2a i},
      Step L1 s1 t s1' → t ≠ Events.E0 →
      star (step L2) (globalenv L2) s2b Events.E0 s2 →
      starN (step L2) (globalenv L2) n s2 t s2a →
      match_states i s1 s2b →
      f2b_match_states match_states (F2BI_before n) s1 s2
  | f2b_match_after : ∀ {n s2 s2a s1 i},
      starN (step L2) (globalenv L2) (n + 1) s2 Events.E0 s2a →
      match_states i s1 s2a →
      f2b_match_states match_states (F2BI_after (n + 1)) s1 s2
export f2b_match_states (f2b_match_at f2b_match_before f2b_match_after)

theorem f2b_match_after' :
    ∀ n s2 s2a s1 i,
    starN (step L2) (globalenv L2) n s2 Events.E0 s2a →
    match_states i s1 s2a →
    f2b_match_states match_states (F2BI_after n) s1 s2 := by
  intro n s2 s2a s1 i h hm
  cases n with
  | zero => cases h; exact f2b_match_at hm
  | succ n => exact f2b_match_after h hm

-- Lean: the target, re-run along a source step replayed by receptiveness, takes the given
-- non-silent step first (inline in Rocq's proof of `f2b_simulation_step`).
omit FS in
include L2_determinate in
private theorem f2b_replay_first {s2 t s2' s2''} (hstep : Step L2 s2 t s2') (ht : t ≠ Events.E0)
    (hstar : star (step L2) (globalenv L2) s2 t s2'') : star (step L2) (globalenv L2) s2' Events.E0 s2'' := by
  cases hstar with
  | star_refl => exact absurd rfl ht
  | star_step hfirst htail heq =>
    rename_i tc _ td
    rcases silent_or_not_silent tc with htc | htc
    · subst htc
      exact absurd (sd_determ_3 L2 L2_determinate _ _ _ _ hstep hfirst).1 ht
    · have htd : td = Events.E0 := by
        have hl := L2_determinate.sd_traces _ _ _ hstep
        rw [heq] at hl
        rcases not_silent_length _ _ hl with h | h
        · exact absurd h htc
        · exact h
      subst htd
      simp only [Events.Eapp, List.append_nil] at heq
      subst heq
      rw [sd_determ_2 L2 L2_determinate _ _ _ _ hstep hfirst]
      exact htail

/-! Backward simulation of L2 steps -/

include FS L1_receptive L2_determinate in
theorem f2b_simulation_step :
    ∀ s2 t s2', Step L2 s2 t s2' →
    ∀ i s1, f2b_match_states match_states i s1 s2 → safe L1 s1 →
    ∃ i', ∃ s1',
      (plus (step L1) (globalenv L1) s1 t s1' ∨ (star (step L1) (globalenv L1) s1 t s1' ∧ f2b_order i' i))
       ∧ f2b_match_states match_states i' s1' s2' := by
  intro s2 t s2' hstep2 idx s1 hm hsafe
  cases hm with
  | f2b_match_at hm =>
    cases f2b_progress FS _ _ _ hm hsafe with
    | f2b_trans_final _ _ hf2 => exact absurd hstep2 (L2_determinate.sd_final_nostep _ _ hf2 _ _)
    | f2b_trans_step hpre hstep1 hplus hmPre hmPost =>
      cases hplus with
      | plus_left hfirst htail htrace =>
        subst htrace
        rename_i ta _ tb
        rcases f2b_determinacy_inv FS L2_determinate _ _ _ _ _ hfirst hstep2 with
          ⟨hta, ht, hsx⟩ | ⟨hta, ht, hmt⟩
        · subst hta ht hsx
          obtain ⟨n, hn⟩ := star_starN _ _ _ _ htail
          rcases silent_or_not_silent tb with htb | htb
          · subst htb
            refine ⟨F2BI_after n, _, .inl ?_, f2b_match_after' _ _ _ _ _ hn hmPost⟩
            exact star_plus_trans _ _ _ _ _ _ _ hpre (plus_one _ _ _ _ hstep1) rfl
          · refine ⟨F2BI_before n, _, .inr ⟨hpre, f2b_order_switch 0 n⟩, ?_⟩
            exact f2b_match_before (by simpa using hstep1) htb (star_one _ _ _ _ hfirst) hn hmPre
        · have htb : tb = Events.E0 := by
            rcases not_silent_length _ _ (L1_receptive.sr_traces _ _ _ hstep1) with h | h
            · exact absurd h hta
            · exact h
          subst htb
          simp only [Events.Eapp, List.append_nil] at hstep1
          obtain ⟨s1r, hstep1r⟩ := L1_receptive.sr_receptive _ _ _ _ hstep1 hmt
          obtain ⟨ir, s2r, hplusr, hmr⟩ := fsim_simulation_not_E0 FS _ _ _ hstep1r ht _ _ hmPre
          have hrest := f2b_replay_first L2_determinate hstep2 ht (plus_star _ _ _ _ hplusr)
          obtain ⟨n, hn⟩ := star_starN _ _ _ _ hrest
          refine ⟨F2BI_after n, s1r, .inl ?_, f2b_match_after' _ _ _ _ _ hn hmr⟩
          exact star_plus_trans _ _ _ _ _ _ _ hpre (plus_one _ _ _ _ hstep1r) rfl
  | @f2b_match_before _ t1 s1' s2b _ n s2a i hstep1 hne hprefix hrem hmBase =>
    cases n with
    | zero => cases hrem; exact absurd rfl hne
    | succ n =>
      cases hrem with
      | starN_step hfirst htail htrace =>
        subst htrace
        rename_i ta _ tb
        rcases f2b_determinacy_inv FS L2_determinate _ _ _ _ _ hfirst hstep2 with
          ⟨hta, ht, hsx⟩ | ⟨hta, ht, hmt⟩
        · subst hta ht hsx
          refine ⟨F2BI_before n, s1, .inr ⟨star_refl _, f2b_order_before (Nat.lt_succ_self n)⟩, ?_⟩
          exact f2b_match_before hstep1 hne (star_right _ _ _ _ _ _ _ hprefix hfirst rfl)
            (by simpa using htail) hmBase
        · have htb : tb = Events.E0 := by
            rcases not_silent_length _ _ (L1_receptive.sr_traces _ _ _ hstep1) with h | h
            · exact absurd h hta
            · exact h
          subst htb
          simp only [Events.Eapp, List.append_nil] at hstep1
          obtain ⟨s1r, hstep1r⟩ := L1_receptive.sr_receptive _ _ _ _ hstep1 hmt
          obtain ⟨ir, s2r, hplusr, hmr⟩ := fsim_simulation_not_E0 FS _ _ _ hstep1r ht _ _ hmBase
          have hfrom := f2b_determinacy_star L2_determinate _ _ hprefix _ _ _ hstep2 ht
            (plus_star _ _ _ _ hplusr)
          have hrest := f2b_replay_first L2_determinate hstep2 ht hfrom
          obtain ⟨m, hm⟩ := star_starN _ _ _ _ hrest
          exact ⟨F2BI_after m, s1r, .inl (plus_one _ _ _ _ hstep1r), f2b_match_after' _ _ _ _ _ hm hmr⟩
  | @f2b_match_after n _ s2a _ i hrem hmEnd =>
    cases hrem with
    | starN_step hfirst htail htrace =>
      obtain ⟨hta, htb⟩ := app_E0_inv htrace
      subst hta htb
      rcases f2b_determinacy_inv FS L2_determinate _ _ _ _ _ hfirst hstep2 with
        ⟨_, ht, hsx⟩ | ⟨hta, _, _⟩
      · subst ht hsx
        exact ⟨F2BI_after n, s1, .inr ⟨star_refl _, f2b_order_after (Nat.lt_succ_self n)⟩,
          f2b_match_after' _ _ _ _ _ htail hmEnd⟩
      · exact absurd rfl hta

end FORWARD_TO_BACKWARD

/-- The backward simulation -/
theorem forward_to_backward_simulation :
    ∀ L1 L2,
    forward_simulation L1 L2 → receptive L1 → determinate L2 →
    backward_simulation L1 L2 := by
  intro L1 L2 FS L1_receptive L2_determinate
  obtain ⟨order, match_states, FS⟩ := FS
  refine Backward_simulation f2b_order (f2b_match_states match_states) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wf_f2b_order
  · intro s1 hi1
    obtain ⟨_, s2, hi2, _⟩ := FS.fsim_match_initial_states s1 hi1
    exact ⟨s2, hi2⟩
  · intro s1 s2 hi1 hi2
    obtain ⟨i, s2', hi2', hm⟩ := FS.fsim_match_initial_states s1 hi1
    have heq := L2_determinate.sd_initial_determ s2' s2 hi2' hi2
    subst heq
    exact ⟨F2BI_after 0, s1, hi1, f2b_match_at hm⟩
  · intro idx s1 s2 r hm hsafe hf2
    cases hm with
    | f2b_match_at hm =>
      cases f2b_progress FS _ _ _ hm hsafe with
      | f2b_trans_final hpre hf1 hf2' =>
        have hr := L2_determinate.sd_final_determ s2 _ r hf2' hf2
        subst hr
        exact ⟨_, hpre, hf1⟩
      | f2b_trans_step _ _ hplus _ _ =>
        cases hplus with
        | plus_left hfirst _ _ => exact absurd hfirst (L2_determinate.sd_final_nostep s2 r hf2 _ _)
    | @f2b_match_before _ _ _ _ _ n _ _ _ hne _ hrem _ =>
      cases n with
      | zero => cases hrem; exact absurd rfl hne
      | succ n =>
        cases hrem with
        | starN_step hfirst _ _ => exact absurd hfirst (L2_determinate.sd_final_nostep s2 r hf2 _ _)
    | f2b_match_after hrem _ =>
      cases hrem with
      | starN_step hfirst _ _ => exact absurd hfirst (L2_determinate.sd_final_nostep s2 r hf2 _ _)
  · intro idx s1 s2 hm hsafe
    cases hm with
    | f2b_match_at hm =>
      cases f2b_progress FS _ _ _ hm hsafe with
      | f2b_trans_final _ _ hf2 => exact .inl ⟨_, hf2⟩
      | f2b_trans_step _ _ hplus _ _ =>
        cases hplus with
        | plus_left hfirst _ _ => exact .inr ⟨_, _, hfirst⟩
    | @f2b_match_before _ _ _ _ _ n _ _ _ hne _ hrem _ =>
      cases n with
      | zero => cases hrem; exact absurd rfl hne
      | succ n =>
        cases hrem with
        | starN_step hfirst _ _ => exact .inr ⟨_, _, hfirst⟩
    | f2b_match_after hrem _ =>
      cases hrem with
      | starN_step hfirst _ _ => exact .inr ⟨_, _, hfirst⟩
  · intro s2 t s2' hstep i s1 hm hsafe
    exact f2b_simulation_step FS L1_receptive L2_determinate s2 t s2' hstep i s1 hm hsafe
  · exact FS.fsim_public_preserved

/-! # Transforming a semantics into a single-event, equivalent semantics -/

def well_behaved_traces (L : semantics) : Prop :=
  ∀ s t s', Step L s t s' →
  match t with | [] => True | _ :: t' => Events.output_trace t'

section ATOMIC

variable (L : semantics)

variable (Lwb : well_behaved_traces L)

inductive atomic_step (ge : genvtype L) : (Events.trace × state L) → Events.trace → (Events.trace × state L) → Prop where
  | atomic_step_silent : ∀ {s s'},
      Step L s Events.E0 s' →
      atomic_step ge (Events.E0, s) Events.E0 (Events.E0, s')
  | atomic_step_start : ∀ {s ev t s'},
      Step L s (ev :: t) s' →
      atomic_step ge (Events.E0, s) (ev :: []) (t, s')
  | atomic_step_continue : ∀ {ev t s},
      Events.output_trace (ev :: t) →
      atomic_step ge (ev :: t, s) (ev :: []) (t, s)
export atomic_step (atomic_step_silent atomic_step_start atomic_step_continue)

def atomic : semantics := {
  state := (Events.trace × state L),
  genvtype := genvtype L,
  step := atomic_step L,
  initial_state := fun s => initial_state L s.2 ∧ s.1 = Events.E0,
  final_state := fun s r => final_state L s.2 r ∧ s.1 = Events.E0,
  globalenv := globalenv L,
  symbolenv := symbolenv L
}

end ATOMIC

/-! A forward simulation from a semantics `L1` to a single-event semantics `L2`
  can be "factored" into a forward simulation from `atomic L1` to `L2`. -/

section FACTOR_FORWARD_SIMULATION

variable (L1 : semantics)

variable (L2 : semantics)

variable {index : Type} {order : index → index → Prop}
  {match_states : index → state L1 → state L2 → Prop}
  (sim : fsim_properties L1 L2 index order match_states)

variable (L2single : single_events L2)

variable (match_states) in
inductive ffs_match : index → (Events.trace × state L1) → state L2 → Prop where
  | ffs_match_at : ∀ {i s1 s2},
      match_states i s1 s2 →
      ffs_match i (Events.E0, s1) s2
  | ffs_match_buffer : ∀ {i ev t s1 s2 s2'},
      star (step L2) (globalenv L2) s2 (ev :: t) s2' → match_states i s1 s2' →
      ffs_match i (ev :: t, s1) s2
export ffs_match (ffs_match_at ffs_match_buffer)

include L2single in
theorem star_non_E0_split' :
    ∀ s2 t s2', star (step L2) (globalenv L2) s2 t s2' →
    match t with
    | [] => True
    | ev :: t' => ∃ s2x, plus (step L2) (globalenv L2) s2 (ev :: []) s2x ∧ star (step L2) (globalenv L2) s2x t' s2' := by
  intro s2 t s2' h
  induction h with
  | star_refl s => trivial
  | star_step hs hrest ht ih =>
    rename_i s1 t1 sx t2 s3 t
    subst ht
    have hlen := L2single _ _ _ hs
    cases t1 with
    | nil =>
      cases t2 with
      | nil => trivial
      | cons ev t2' =>
        obtain ⟨sy, hp, htail⟩ := ih
        exact ⟨sy, plus_left hs (plus_star _ _ _ _ hp) rfl, htail⟩
    | cons ev1 rest1 =>
      cases rest1 with
      | cons _ _ => simp at hlen
      | nil => exact ⟨sx, plus_one _ _ _ _ hs, hrest⟩

include sim L2single in
theorem ffs_simulation :
    ∀ s1 t s1', Step (atomic L1) s1 t s1' →
    ∀ i s2, ffs_match L1 L2 match_states i s1 s2 →
    ∃ i', ∃ s2',
       (plus (step L2) (globalenv L2) s2 t s2' ∨ (star (step L2) (globalenv L2) s2 t s2') ∧ order i' i)
    ∧ ffs_match L1 L2 match_states i' s1' s2' := by
  intro s1 t s1' hstep i s2 hm
  cases hstep with
  | atomic_step_silent hs =>
    cases hm with
    | ffs_match_at hm =>
      obtain ⟨i', s2', hrun, hm'⟩ := sim.fsim_simulation _ _ _ hs i s2 hm
      exact ⟨i', s2', hrun, ffs_match_at hm'⟩
  | @atomic_step_start s ev tail s' hs =>
    cases hm with
    | ffs_match_at hm =>
      obtain ⟨i', s2', hrun, hm'⟩ := sim.fsim_simulation _ _ _ hs i s2 hm
      cases tail with
      | nil => exact ⟨i', s2', hrun, ffs_match_at hm'⟩
      | cons ev' rest =>
        have hstar : star (step L2) (globalenv L2) s2 (ev :: ev' :: rest) s2' := hrun.elim (plus_star _ _ _ _) And.left
        obtain ⟨s2x, hp, htail⟩ := star_non_E0_split' L2 L2single _ _ _ hstar
        exact ⟨i', s2x, .inl hp, ffs_match_buffer htail hm'⟩
  | @atomic_step_continue ev tail s hout =>
    cases hm with
    | ffs_match_buffer hstar hm' =>
      obtain ⟨s2x, hp, htail⟩ := star_non_E0_split' L2 L2single _ _ _ hstar
      cases tail with
      | nil => exact ⟨i, _, .inl (plus_star_trans _ _ _ _ _ _ _ hp htail rfl), ffs_match_at hm'⟩
      | cons ev' rest => exact ⟨i, s2x, .inl hp, ffs_match_buffer htail hm'⟩

end FACTOR_FORWARD_SIMULATION

theorem factor_forward_simulation :
    ∀ L1 L2,
    forward_simulation L1 L2 → single_events L2 →
    forward_simulation (atomic L1) L2 := by
  intro L1 L2 FS L2single
  obtain ⟨order, match_states, sim⟩ := FS
  refine Forward_simulation order (ffs_match L1 L2 match_states) ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sim.fsim_order_wf
  · rintro ⟨buffer, s1⟩ ⟨hi1, hbuffer⟩
    change buffer = Events.E0 at hbuffer
    subst hbuffer
    obtain ⟨i, s2, hi2, hm⟩ := sim.fsim_match_initial_states s1 hi1
    exact ⟨i, s2, hi2, ffs_match_at hm⟩
  · rintro i ⟨buffer, s1⟩ s2 r hm ⟨hf1, hbuffer⟩
    change buffer = Events.E0 at hbuffer
    subst hbuffer
    cases hm with
    | ffs_match_at hm => exact sim.fsim_match_final_states i s1 s2 r hm hf1
  · intro s1 t s1' hstep i s2 hm
    exact ffs_simulation L1 L2 sim L2single s1 t s1' hstep i s2 hm
  · exact sim.fsim_public_preserved

/-! Likewise, a backward simulation from a single-event semantics `L1` to a semantics `L2`
  can be "factored" as a backward simulation from `L1` to `atomic L2`. -/

section FACTOR_BACKWARD_SIMULATION

variable (L1 : semantics)

variable (L2 : semantics)

variable {index : Type} {order : index → index → Prop}
  {match_states : index → state L1 → state L2 → Prop}
  (sim : bsim_properties L1 L2 index order match_states)

variable (L1single : single_events L1)

variable (L2wb : well_behaved_traces L2)

variable (match_states) in
inductive fbs_match : index → state L1 → (Events.trace × state L2) → Prop where
  | fbs_match_intro : ∀ {i s1 t s2 s1'},
      star (step L1) (globalenv L1) s1 t s1' → match_states i s1' s2 →
      t = Events.E0 ∨ Events.output_trace t →
      fbs_match i s1 (t, s2)
export fbs_match (fbs_match_intro)

include sim L1single L2wb in
theorem fbs_simulation :
    ∀ s2 t s2', Step (atomic L2) s2 t s2' →
    ∀ i s1, fbs_match L1 L2 match_states i s1 s2 → safe L1 s1 →
    ∃ i', ∃ s1',
       (plus (step L1) (globalenv L1) s1 t s1' ∨ (star (step L1) (globalenv L1) s1 t s1' ∧ order i' i))
       ∧ fbs_match L1 L2 match_states i' s1' s2' := by
  intro s2 t s2' hstep i s1 hm hsafe
  cases hstep with
  | atomic_step_silent hstep2 =>
    cases hm with
    | fbs_match_intro hpre hmatch _ =>
      obtain ⟨i', s1'', hrun, hmatch'⟩ :=
        sim.bsim_simulation _ _ _ hstep2 i _ hmatch (star_safe _ _ _ hpre hsafe)
      refine ⟨i', s1'', ?_, fbs_match_intro (star_refl _) hmatch' (.inl rfl)⟩
      rcases hrun with hplus | ⟨hstar, horder⟩
      · exact .inl (star_plus_trans _ _ _ _ _ _ _ hpre hplus rfl)
      · exact .inr ⟨star_trans _ _ _ _ hpre _ _ _ hstar rfl, horder⟩
  | @atomic_step_start s ev tail s' hstep2 =>
    cases hm with
    | fbs_match_intro hpre hmatch _ =>
      obtain ⟨i', s1'', hrun, hmatch'⟩ :=
        sim.bsim_simulation _ _ _ hstep2 i _ hmatch (star_safe _ _ _ hpre hsafe)
      have hwhole : star (step L1) (globalenv L1) s1 (ev :: tail) s1'' := by
        rcases hrun with hplus | ⟨hstar, _⟩
        · exact star_trans _ _ _ _ hpre _ _ _ (plus_star _ _ _ _ hplus) rfl
        · exact star_trans _ _ _ _ hpre _ _ _ hstar rfl
      obtain ⟨s1x, hfirst, hrest⟩ := star_non_E0_split' L1 L1single _ _ _ hwhole
      exact ⟨i', s1x, .inl hfirst, fbs_match_intro hrest hmatch' (.inr (L2wb _ _ _ hstep2))⟩
  | @atomic_step_continue ev tail s hout =>
    cases hm with
    | fbs_match_intro hpre hmatch _ =>
      obtain ⟨s1x, hfirst, hrest⟩ := star_non_E0_split' L1 L1single _ _ _ hpre
      exact ⟨i, s1x, .inl hfirst, fbs_match_intro hrest hmatch (.inr hout.2)⟩

include sim in
theorem fbs_progress :
    ∀ i s1 s2,
    fbs_match L1 L2 match_states i s1 s2 → safe L1 s1 →
    (∃ r, final_state (atomic L2) s2 r) ∨
    (∃ t, ∃ s2', Step (atomic L2) s2 t s2') := by
  rintro i s1 ⟨buffer, s2⟩ hm hsafe
  cases hm with
  | fbs_match_intro hpre hmatch hshape =>
    cases buffer with
    | nil =>
      rcases sim.bsim_progress i _ s2 hmatch (star_safe _ _ _ hpre hsafe) with
        ⟨r, hf2⟩ | ⟨t, s2', hstep2⟩
      · exact .inl ⟨r, hf2, rfl⟩
      · cases t with
        | nil => exact .inr ⟨Events.E0, (Events.E0, s2'), atomic_step_silent hstep2⟩
        | cons ev tail => exact .inr ⟨[ev], (tail, s2'), atomic_step_start hstep2⟩
    | cons ev tail =>
      have hout : Events.output_trace (ev :: tail) := by
        rcases hshape with hnil | hout
        · exact absurd hnil (by simp)
        · exact hout
      exact .inr ⟨[ev], (tail, s2), atomic_step_continue hout⟩

end FACTOR_BACKWARD_SIMULATION

theorem factor_backward_simulation :
    ∀ L1 L2,
    backward_simulation L1 L2 → single_events L1 → well_behaved_traces L2 →
    backward_simulation L1 (atomic L2) := by
  intro L1 L2 BS L1single L2wb
  obtain ⟨order, match_states, sim⟩ := BS
  refine Backward_simulation order (fbs_match L1 L2 match_states) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sim.bsim_order_wf
  · intro s1 hi1
    obtain ⟨s2, hi2⟩ := sim.bsim_initial_states_exist s1 hi1
    exact ⟨(Events.E0, s2), hi2, rfl⟩
  · rintro s1 ⟨buffer, s2⟩ hi1 ⟨hi2, hbuffer⟩
    change buffer = Events.E0 at hbuffer
    subst hbuffer
    obtain ⟨i, s1', hi1', hm⟩ := sim.bsim_match_initial_states s1 s2 hi1 hi2
    exact ⟨i, s1', hi1', fbs_match_intro (star_refl _) hm (.inl rfl)⟩
  · rintro i s1 ⟨buffer, s2⟩ r hm hsafe ⟨hf2, hbuffer⟩
    change buffer = Events.E0 at hbuffer
    subst hbuffer
    cases hm with
    | fbs_match_intro hpre hmatch _ =>
      obtain ⟨s1'', hsilent, hf1⟩ :=
        sim.bsim_match_final_states i _ s2 r hmatch (star_safe _ _ _ hpre hsafe) hf2
      exact ⟨s1'', star_trans _ _ _ _ hpre _ _ _ hsilent rfl, hf1⟩
  · intro i s1 s2 hm hsafe
    exact fbs_progress L1 L2 sim i s1 s2 hm hsafe
  · intro s2 t s2' hstep i s1 hm hsafe
    exact fbs_simulation L1 L2 sim L1single L2wb s2 t s2' hstep i s1 hm hsafe
  · exact sim.bsim_public_preserved

/-- Receptiveness of `atomic L`. -/
structure strongly_receptive (L : semantics) : Prop where
  Strongly_receptive ::
  ssr_receptive : ∀ s ev1 t1 s1 ev2,
    Step L s (ev1 :: t1) s1 →
    Events.match_traces (symbolenv L) (ev1 :: []) (ev2 :: []) →
    ∃ s2, ∃ t2, Step L s (ev2 :: t2) s2
  ssr_well_behaved :
    well_behaved_traces L
export strongly_receptive (ssr_receptive ssr_well_behaved)

theorem atomic_receptive :
    ∀ L, strongly_receptive L → receptive (atomic L) := by
  intro L R
  constructor
  · intro s t1 s1 t2 hstep hm
    cases hstep with
    | atomic_step_silent hs =>
      cases hm
      exact ⟨_, atomic_step_silent hs⟩
    | @atomic_step_start s ev tail s' hs =>
      have hlen : [ev].length = t2.length := by
        have : ∀ {a b : Events.trace}, Events.match_traces (symbolenv (atomic L)) a b →
            a.length = b.length := by
          intro a b h; cases h <;> simp
        exact this hm
      cases t2 with
      | nil => simp at hlen
      | cons ev2 rest =>
        cases rest with
        | cons _ _ => simp at hlen
        | nil =>
          obtain ⟨s2, tail2, hs2⟩ := R.ssr_receptive s ev tail s' ev2 hs hm
          exact ⟨(tail2, s2), atomic_step_start hs2⟩
    | @atomic_step_continue ev tail s hout =>
      have hev : Events.output_event ev := hout.1
      have ht2 : t2 = [ev] := by
        cases hm with
        | match_traces_syscall => simp [Events.output_event] at hev
        | match_traces_vload => simp [Events.output_event] at hev
        | match_traces_vstore => rfl
        | match_traces_annot => rfl
      subst ht2
      exact ⟨_, atomic_step_continue hout⟩
  · intro s t s' hstep
    cases hstep <;> simp

/-! # Connections with big-step semantics -/

/-- The general form of a big-step semantics -/
structure bigstep_semantics : Type where
  Bigstep_semantics ::
  bigstep_terminates : Events.trace → int → Prop
  bigstep_diverges : Events.traceinf → Prop
export bigstep_semantics (bigstep_terminates bigstep_diverges)

/-- Soundness with respect to a small-step semantics -/
structure bigstep_sound (B : bigstep_semantics) (L : semantics) : Prop where
  Bigstep_sound ::
  bigstep_terminates_sound :
    ∀ t r,
    bigstep_terminates B t r →
    ∃ s1, ∃ s2, initial_state L s1 ∧ star (step L) (globalenv L) s1 t s2 ∧ final_state L s2 r
  bigstep_diverges_sound :
    ∀ T,
    bigstep_diverges B T →
    ∃ s1, initial_state L s1 ∧ forever (step L) (globalenv L) s1 T
export bigstep_sound (bigstep_terminates_sound bigstep_diverges_sound)

end CompCert.Smallstep

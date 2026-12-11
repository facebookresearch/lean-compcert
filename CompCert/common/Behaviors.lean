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
import CompCert.common.Events
import CompCert.common.Globalenvs
import CompCert.lib.Integers
import CompCert.common.Smallstep

-- Lean port of CompCert 3.17 common/Behaviors.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Behaviors

/-! Whole-program behaviors -/

-- Rocq: From Coq Require Import Classical ClassicalEpsilon.

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import Events Globalenvs Integers Smallstep.
open CompCert.Coqlib CompCert.Events CompCert.Globalenvs CompCert.Integers CompCert.Smallstep

-- Rocq: Set Implicit Arguments.

-- Rocq: Set Asymmetric Patterns.

/-! # Behaviors for program executions -/

/-- The four possible outcomes for the execution of a program:
- Termination, with a finite trace of observable events
  and an integer value that stands for the process exit code
  (the return value of the main function).
- Divergence with a finite trace of observable events.
  (At some point, the program runs forever without doing any I/O.)
- Reactive divergence with an infinite trace of observable events.
  (The program performs infinitely many I/O operations separated
   by finite amounts of internal computations.)
- Going wrong, with a finite trace of observable events
  performed before the program gets stuck. -/

inductive program_behavior : Type where
  | Terminates : trace → int → program_behavior
  | Diverges : trace → program_behavior
  | Reacts : traceinf → program_behavior
  | Goes_wrong : trace → program_behavior
export program_behavior (Terminates Diverges Reacts Goes_wrong)

/-! Operations and relations on behaviors -/

def not_wrong (beh : program_behavior) : Prop :=
  match beh with
  | Terminates _ _ => True
  | Diverges _ => True
  | Reacts _ => True
  | Goes_wrong _ => False

def behavior_app (t : trace) (beh : program_behavior) : program_behavior :=
  match beh with
  | Terminates t1 r => Terminates (t ** t1) r
  | Diverges t1 => Diverges (t ** t1)
  | Reacts T => Reacts (t *** T)
  | Goes_wrong t1 => Goes_wrong (t ** t1)

theorem behavior_app_assoc :
    ∀ t1 t2 beh,
    behavior_app (t1 ** t2) beh = behavior_app t1 (behavior_app t2 beh) := by
  intro t1 t2 beh
  cases beh <;> simp only [behavior_app, Eapp_assoc, Eappinf_assoc]

theorem behavior_app_E0 :
    ∀ beh, behavior_app E0 beh = beh := by
  intro beh; cases beh <;> rfl

def behavior_prefix (t : trace) (beh : program_behavior) : Prop :=
  ∃ beh', beh = behavior_app t beh'

def behavior_improves (beh1 beh2 : program_behavior) : Prop :=
  beh1 = beh2 ∨ ∃ t, beh1 = Goes_wrong t ∧ behavior_prefix t beh2

theorem behavior_improves_refl :
    ∀ beh, behavior_improves beh beh := by
  intro beh; exact .inl rfl

theorem behavior_improves_trans :
    ∀ beh1 beh2 beh3,
    behavior_improves beh1 beh2 → behavior_improves beh2 beh3 →
    behavior_improves beh1 beh3 := by
  intro beh1 beh2 beh3 H H0
  rcases H with rfl | ⟨t1, EQ1, beh2', EQ1'⟩
  · exact H0
  rcases H0 with rfl | ⟨t2, EQ2, beh3', EQ2'⟩
  · exact .inr ⟨t1, EQ1, beh2', EQ1'⟩
  subst EQ1 EQ1'
  cases beh2' with
  | Goes_wrong t =>
    simp only [behavior_app, program_behavior.Goes_wrong.injEq] at EQ2
    subst EQ2
    exact .inr ⟨t1, rfl, behavior_app t beh3', by rw [EQ2', behavior_app_assoc]⟩
  | _ => simp [behavior_app] at EQ2

theorem behavior_improves_bot :
    ∀ beh, behavior_improves (Goes_wrong E0) beh := by
  intro beh
  exact .inr ⟨E0, rfl, beh, (behavior_app_E0 beh).symm⟩

theorem behavior_improves_app :
    ∀ t beh1 beh2,
    behavior_improves beh1 beh2 →
    behavior_improves (behavior_app t beh1) (behavior_app t beh2) := by
  intro t beh1 beh2 H
  rcases H with rfl | ⟨t', A, beh', B⟩
  · exact .inl rfl
  subst A B
  exact .inr ⟨t ** t', rfl, beh', by rw [behavior_app_assoc]⟩

/-! Associating behaviors to programs. -/

section PROGRAM_BEHAVIORS

variable (L : semantics)

inductive state_behaves (s : state L) : program_behavior → Prop where
  | state_terminates : ∀ {t s' r},
      star (step L) (globalenv L) s t s' →
      final_state L s' r →
      state_behaves s (Terminates t r)
  | state_diverges : ∀ {t s'},
      star (step L) (globalenv L) s t s' → forever_silent (step L) (globalenv L) s' →
      state_behaves s (Diverges t)
  | state_reacts : ∀ {T},
      forever_reactive (step L) (globalenv L) s T →
      state_behaves s (Reacts T)
  | state_goes_wrong : ∀ {t s'},
      star (step L) (globalenv L) s t s' →
      Nostep L s' →
      (∀ r, ¬final_state L s' r) →
      state_behaves s (Goes_wrong t)
export state_behaves (state_terminates state_diverges state_reacts state_goes_wrong)

inductive program_behaves : program_behavior → Prop where
  | program_runs : ∀ {s beh},
      initial_state L s → state_behaves L s beh →
      program_behaves beh
  | program_goes_initially_wrong :
      (∀ s, ¬initial_state L s) →
      program_behaves (Goes_wrong E0)
export program_behaves (program_runs program_goes_initially_wrong)

variable {L}

theorem state_behaves_app :
    ∀ s1 t s2 beh,
    star (step L) (globalenv L) s1 t s2 → state_behaves L s2 beh →
    state_behaves L s1 (behavior_app t beh) := by
  intro s1 t s2 beh H H0
  cases H0 with
  | state_terminates A B => exact state_terminates (star_trans _ _ _ _ H _ _ _ A rfl) B
  | state_diverges A B => exact state_diverges (star_trans _ _ _ _ H _ _ _ A rfl) B
  | state_reacts A => exact state_reacts (star_forever_reactive _ _ _ _ _ H A)
  | state_goes_wrong A B C => exact state_goes_wrong (star_trans _ _ _ _ H _ _ _ A rfl) B C

/-! # Existence of behaviors -/

/-! We now show that any program admits at least one behavior.
  The proof requires classical logic: the axiom of excluded middle
  and an axiom of description. -/

/-! The most difficult part of the proof is to show the existence
  of an infinite trace in the case of reactive divergence. -/

section TRACEINF_REACTS

variable (s0 : state L)

variable (reacts :
  ∀ s1 t1, star (step L) (globalenv L) s0 t1 s1 →
  ∃ s2, ∃ t2, star (step L) (globalenv L) s1 t2 s2 ∧ t2 ≠ E0)

include reacts in
-- Lean: Rocq's `Lemma` with a `Type`-valued conclusion is a (noncomputable) definition.
noncomputable def reacts' :
    ∀ s1 t1, star (step L) (globalenv L) s0 t1 s1 →
    (s2 : state L) ×' { t2 : trace // star (step L) (globalenv L) s1 t2 s2 ∧ t2 ≠ E0 } := by
  intro s1 t1 H
  have A := Classical.indefiniteDescription _ (reacts s1 t1 H)
  have B := Classical.indefiniteDescription _ A.2
  exact ⟨A.1, B.1, B.2⟩

-- Lean: a point of the construction below: a state reached from `s0`, with its trace and proof.
private abbrev reached := (s1 : state L) ×' (t1 : trace) ×' star (step L) (globalenv L) s0 t1 s1

-- Lean: one step of the construction (Rocq's recursive call `build_traceinf' (star_trans ST A _)`).
private noncomputable def build_next (p : reached s0) : reached s0 :=
  let r := reacts' s0 reacts p.1 p.2.1 p.2.2
  ⟨r.1, p.2.1 ** r.2.1, star_trans _ _ _ _ p.2.2 _ _ _ r.2.2.1 rfl⟩

-- Lean: `n` steps of the construction.
private noncomputable def build_iter : Nat → reached s0 → reached s0
  | 0, p => p
  | n + 1, p => build_iter n (build_next s0 reacts p)

-- Lean: Rocq's `CoFixpoint`, position by position (ADAPTATIONS B1): position `n` is the
-- nonempty trace chosen at the `n`-th point of the construction.
noncomputable def build_traceinf' (s1 : state L) (t1 : trace)
    (ST : star (step L) (globalenv L) s0 t1 s1) : traceinf' := fun n =>
  let p := build_iter s0 reacts n ⟨s1, t1, ST⟩
  let r := reacts' s0 reacts p.1 p.2.1 p.2.2
  ⟨r.2.1, r.2.2.2⟩

-- Lean: the unfolding equation of Rocq's `CoFixpoint` (Rocq: `unroll_traceinf'` and `simpl`).
private theorem build_traceinf'_unfold (s1 : state L) (t1 : trace)
    (ST : star (step L) (globalenv L) s0 t1 s1) :
    build_traceinf' s0 reacts s1 t1 ST =
      Econsinf' (reacts' s0 reacts s1 t1 ST).2.1
        (build_traceinf' s0 reacts _ _
          (star_trans _ _ _ _ ST _ _ _ (reacts' s0 reacts s1 t1 ST).2.2.1 rfl))
        (reacts' s0 reacts s1 t1 ST).2.2.2 := by
  funext n; cases n <;> rfl

include reacts in
theorem reacts_forever_reactive_rec :
    ∀ s1 t1 (ST : star (step L) (globalenv L) s0 t1 s1),
    forever_reactive (step L) (globalenv L) s1
      (traceinf_of_traceinf' (build_traceinf' s0 reacts s1 t1 ST)) := by
  intro s1 t1 ST
  apply forever_reactive_coind
    (fun s1 T => ∃ t1 ST, T = traceinf_of_traceinf' (build_traceinf' s0 reacts s1 t1 ST))
    _ s1 _ ⟨t1, ST, rfl⟩
  rintro s1 _ ⟨t1, ST, rfl⟩
  rw [build_traceinf'_unfold, traceinf_traceinf'_app]
  exact ⟨_, _, _, (reacts' s0 reacts s1 t1 ST).2.2.1, (reacts' s0 reacts s1 t1 ST).2.2.2,
    ⟨_, _, rfl⟩, rfl⟩

include reacts in
theorem reacts_forever_reactive :
    ∃ T, forever_reactive (step L) (globalenv L) s0 T :=
  ⟨_, reacts_forever_reactive_rec s0 reacts s0 E0 (star_refl s0)⟩

end TRACEINF_REACTS

theorem diverges_forever_silent :
    ∀ s0,
    (∀ s1 t1, star (step L) (globalenv L) s0 t1 s1 → ∃ s2, Step L s1 E0 s2) →
    forever_silent (step L) (globalenv L) s0 := by
  intro s0 H
  apply forever_silent_coind
    (fun s => ∀ s1 t1, star (step L) (globalenv L) s t1 s1 → ∃ s2, Step L s1 E0 s2) _ s0 H
  intro s0 H
  obtain ⟨s1, ST⟩ := H s0 E0 (star_refl _)
  exact ⟨s1, ST, fun s2 t2 h => H s2 t2 (star_left _ _ _ _ _ _ _ ST h rfl)⟩

theorem state_behaves_exists :
    ∀ s, ∃ beh, state_behaves L s beh := by
  intro s0
  by_cases H : ∀ s1 t1, star (step L) (globalenv L) s0 t1 s1 → ∃ s2, ∃ t2, Step L s1 t2 s2
  /- 1 Divergence (silent or reactive) -/
  · by_cases H0 : ∃ s1, ∃ t1, star (step L) (globalenv L) s0 t1 s1 ∧
                       (∀ s2 t2, star (step L) (globalenv L) s1 t2 s2 →
                        ∃ s3, Step L s2 E0 s3)
    /- 1.1 Silent divergence -/
    · obtain ⟨s1, t1, A, B⟩ := H0
      exact ⟨Diverges t1, state_diverges A (diverges_forever_silent s1 B)⟩
    /- 1.2 Reactive divergence -/
    · obtain ⟨T, FR⟩ := reacts_forever_reactive s0 (by
        intro s1 t1 A
        have B : ¬ ∀ s2 t2, star (step L) (globalenv L) s1 t2 s2 → ∃ s3, Step L s2 E0 s3 :=
          fun h => H0 ⟨s1, t1, A, h⟩
        obtain ⟨s2, C⟩ := Classical.not_forall.mp B
        obtain ⟨t2, D⟩ := Classical.not_forall.mp C
        obtain ⟨E, F⟩ := Classical.not_imp_iff_and_not.mp D
        obtain ⟨s3, t3, G⟩ := H s2 (t1 ** t2) (star_trans _ _ _ _ A _ _ _ E rfl)
        refine ⟨s3, t2 ** t3, star_right _ _ _ _ _ _ _ E G rfl, ?_⟩
        intro H1
        obtain ⟨rfl, rfl⟩ := Eapp_E0_inv _ _ H1
        exact F ⟨s3, G⟩)
      exact ⟨Reacts T, state_reacts FR⟩
  /- 2 Termination (normal or by going wrong) -/
  · obtain ⟨s1, A⟩ := Classical.not_forall.mp H
    obtain ⟨t1, B⟩ := Classical.not_forall.mp A
    obtain ⟨C, D⟩ := Classical.not_imp_iff_and_not.mp B
    by_cases FINAL : ∃ r, final_state L s1 r
    /- 2.1 Normal termination -/
    · obtain ⟨r, FINAL⟩ := FINAL
      exact ⟨Terminates t1 r, state_terminates C FINAL⟩
    /- 2.2 Going wrong -/
    · refine ⟨Goes_wrong t1, state_goes_wrong C ?_ ?_⟩
      · intro t s' hs; exact D ⟨s', t, hs⟩
      · intro r hr; exact FINAL ⟨r, hr⟩

variable (L) in
theorem program_behaves_exists :
    ∃ beh, program_behaves L beh := by
  by_cases h : ∃ s, initial_state L s
  /- 1. Initial state is defined. -/
  · obtain ⟨s0, INIT⟩ := h
    obtain ⟨beh, SB⟩ := state_behaves_exists s0
    exact ⟨beh, program_runs INIT SB⟩
  /- 2. Initial state is undefined -/
  · exact ⟨Goes_wrong E0, program_goes_initially_wrong fun s hs => h ⟨s, hs⟩⟩

end PROGRAM_BEHAVIORS

/-! # Forward simulations and program behaviors -/

section FORWARD_SIMULATIONS

variable {L1 L2 : semantics} {index : Type} {order : index → index → Prop}
  {match_states : index → state L1 → state L2 → Prop}
  (S : fsim_properties L1 L2 index order match_states)

include S in
theorem forward_simulation_state_behaves :
    ∀ i s1 s2 beh1,
    match_states i s1 s2 → state_behaves L1 s1 beh1 →
    ∃ beh2, state_behaves L2 s2 beh2 ∧ behavior_improves beh1 beh2 := by
  intro i s1 s2 beh1 H H0
  cases H0 with
  /- termination -/
  | @state_terminates t s' r A0 B0 =>
    obtain ⟨i', s2', A, B⟩ := simulation_star S _ _ _ A0 i s2 H
    exact ⟨Terminates t r, state_terminates A (S.fsim_match_final_states _ _ _ _ B B0),
      behavior_improves_refl _⟩
  /- silent divergence -/
  | @state_diverges t s' A0 B0 =>
    obtain ⟨i', s2', A, B⟩ := simulation_star S _ _ _ A0 i s2 H
    exact ⟨Diverges t, state_diverges A (simulation_forever_silent S _ _ _ B0 B),
      behavior_improves_refl _⟩
  /- reactive divergence -/
  | @state_reacts T A0 =>
    exact ⟨Reacts T, state_reacts (simulation_forever_reactive S _ _ _ _ A0 H),
      behavior_improves_refl _⟩
  /- going wrong -/
  | @state_goes_wrong t s' A0 _ _ =>
    obtain ⟨i', s2', A, B⟩ := simulation_star S _ _ _ A0 i s2 H
    obtain ⟨beh', SB⟩ := state_behaves_exists s2'
    refine ⟨behavior_app t beh', state_behaves_app _ _ _ _ A SB, ?_⟩
    have h := behavior_improves_app t _ _ (behavior_improves_bot beh')
    simpa [behavior_app, E0_right] using h

end FORWARD_SIMULATIONS

theorem forward_simulation_behavior_improves :
    ∀ L1 L2, forward_simulation L1 L2 →
    ∀ beh1, program_behaves L1 beh1 →
    ∃ beh2, program_behaves L2 beh2 ∧ behavior_improves beh1 beh2 := by
  intro L1 L2 FS beh1 H
  obtain ⟨order, match_states, S⟩ := FS
  cases H with
  /- initial state defined -/
  | program_runs INIT0 SB0 =>
    obtain ⟨i, s', INIT, MATCH⟩ := S.fsim_match_initial_states _ INIT0
    obtain ⟨beh2, A, B⟩ := forward_simulation_state_behaves S _ _ _ _ MATCH SB0
    exact ⟨beh2, program_runs INIT A, B⟩
  /- initial state undefined -/
  | program_goes_initially_wrong _ =>
    by_cases H : ∃ s', initial_state L2 s'
    · obtain ⟨s', INIT⟩ := H
      obtain ⟨beh', SB⟩ := state_behaves_exists s'
      exact ⟨beh', program_runs INIT SB, behavior_improves_bot _⟩
    · exact ⟨Goes_wrong E0, program_goes_initially_wrong fun s hs => H ⟨s, hs⟩,
        behavior_improves_refl _⟩

theorem forward_simulation_same_safe_behavior :
    ∀ L1 L2, forward_simulation L1 L2 →
    ∀ beh,
    program_behaves L1 beh → not_wrong beh →
    program_behaves L2 beh := by
  intro L1 L2 H beh H0 H1
  obtain ⟨beh', A, B⟩ := forward_simulation_behavior_improves L1 L2 H beh H0
  rcases B with rfl | ⟨t, C, D⟩
  · exact A
  · subst C; exact H1.elim

/-! # Backward simulations and program behaviors -/

section BACKWARD_SIMULATIONS

variable {L1 L2 : semantics} {index : Type} {order : index → index → Prop}
  {match_states : index → state L1 → state L2 → Prop}
  (S : bsim_properties L1 L2 index order match_states)

variable (L1) in
def safe_along_behavior (s : state L1) (b : program_behavior) : Prop :=
  ∀ t1 s' b2, star (step L1) (globalenv L1) s t1 s' → b = behavior_app t1 b2 →
     (∃ r, final_state L1 s' r)
  ∨ (∃ t2, ∃ s'', Step L1 s' t2 s'')

theorem safe_along_safe :
    ∀ s b, safe_along_behavior L1 s b → safe L1 s := by
  intro s b H s' hs
  exact H E0 s' b hs (behavior_app_E0 b).symm

theorem star_safe_along :
    ∀ s b t1 s' b2,
    safe_along_behavior L1 s b →
    star (step L1) (globalenv L1) s t1 s' → b = behavior_app t1 b2 →
    safe_along_behavior L1 s' b2 := by
  intro s b t1 s' b2 H H0 H1 t2 s'' b3 H2 H3
  apply H (t1 ** t2) s'' b3 (star_trans _ _ _ _ H0 _ _ _ H2 rfl)
  subst H1 H3; rw [behavior_app_assoc]

theorem not_safe_along_behavior :
    ∀ s b,
    ¬ safe_along_behavior L1 s b →
    ∃ t, ∃ s',
       behavior_prefix t b
    ∧ star (step L1) (globalenv L1) s t s'
    ∧ Nostep L1 s'
    ∧ (∀ r, ¬(final_state L1 s' r)) := by
  intro s b H
  obtain ⟨t1, A⟩ := Classical.not_forall.mp H
  obtain ⟨s', B⟩ := Classical.not_forall.mp A
  obtain ⟨b2, C⟩ := Classical.not_forall.mp B
  obtain ⟨D, E⟩ := Classical.not_imp_iff_and_not.mp C
  obtain ⟨F, G⟩ := Classical.not_imp_iff_and_not.mp E
  obtain ⟨P, Q⟩ := not_or.mp G
  refine ⟨t1, s', ⟨b2, F⟩, D, ?_, ?_⟩
  · intro t s'0 hs; exact Q ⟨t, s'0, hs⟩
  · intro r hr; exact P ⟨r, hr⟩

include S in
theorem backward_simulation_star :
    ∀ s2 t s2', star (step L2) (globalenv L2) s2 t s2' →
    ∀ i s1 b, match_states i s1 s2 → safe_along_behavior L1 s1 (behavior_app t b) →
    ∃ i', ∃ s1', star (step L1) (globalenv L1) s1 t s1' ∧ match_states i' s1' s2' := by
  intro s2 t s2' H
  induction H with
  | star_refl s => intro i s1 b hm _; exact ⟨i, s1, star_refl _, hm⟩
  | @star_step s0 t1 s3 t2 s4 t hs _ ht IHstar =>
    intro i s1 b hm hsafe
    obtain ⟨i', s1', A, B⟩ := S.bsim_simulation _ _ _ hs i s1 hm (safe_along_safe _ _ hsafe)
    have H : star (step L1) (globalenv L1) s1 t1 s1' := A.elim (plus_star _ _ _ _) And.left
    obtain ⟨i'', s2'', C, D⟩ := IHstar i' s1' b B
      (star_safe_along _ _ _ _ _ hsafe H (by subst ht; exact behavior_app_assoc _ _ _))
    exact ⟨i'', s2'', star_trans _ _ _ _ H _ _ _ C ht, D⟩

include S in
theorem backward_simulation_forever_silent :
    ∀ i s1 s2,
    forever_silent (step L2) (globalenv L2) s2 → match_states i s1 s2 → safe L1 s1 →
    forever_silent (step L1) (globalenv L1) s1 := by
  have H : ∀ i s1 s2,
      forever_silent (step L2) (globalenv L2) s2 → match_states i s1 s2 → safe L1 s1 →
      forever_silent_N (step L1) order (globalenv L1) i s1 := by
    intro i s1 s2 hf hm hs
    -- Lean: Rocq's `cofix` is the coinduction principle of the greatest fixed point.
    refine GreatestFixedPoint.coinduct
      (fun p => ∃ s2, forever_silent (step L2) (globalenv L2) s2 ∧ match_states p.1 p.2 s2 ∧
        safe L1 p.2) ?_ (i, s1) ⟨s2, hf, hm, hs⟩
    rintro ⟨i, s1⟩ ⟨s2, hf, hm, hs⟩
    obtain ⟨s2', H2, hf'⟩ := forever_silent_inv' hf
    obtain ⟨i', s2'', A, B⟩ := S.bsim_simulation _ _ _ H2 _ _ hm hs
    rcases A with C | ⟨C, D⟩
    · exact .inr ⟨s2'', i', C, s2', hf', B, star_safe _ _ _ (plus_star _ _ _ _ C) hs⟩
    · exact .inl ⟨s2'', i', C, D, s2', hf', B, star_safe _ _ _ C hs⟩
  intro i s1 s2 hf hm hs
  exact forever_silent_N_forever S.bsim_order_wf _ _ _ (H i s1 s2 hf hm hs)

include S in
theorem backward_simulation_forever_reactive :
    ∀ i s1 s2 T,
    forever_reactive (step L2) (globalenv L2) s2 T → match_states i s1 s2 →
    safe_along_behavior L1 s1 (Reacts T) →
    forever_reactive (step L1) (globalenv L1) s1 T := by
  intro i s1 s2 T hf hm hs
  apply forever_reactive_coind
    (fun s1 T => ∃ i s2, forever_reactive (step L2) (globalenv L2) s2 T ∧ match_states i s1 s2 ∧
      safe_along_behavior L1 s1 (Reacts T)) _ s1 T ⟨i, s2, hf, hm, hs⟩
  rintro s1 _ ⟨i, s2, hf, hm, hs⟩
  obtain ⟨s3, t, T0, H2, hne, hf', rfl⟩ := forever_reactive_inv' hf
  obtain ⟨i', s1', A, B⟩ := backward_simulation_star S _ _ _ H2 i s1 (Reacts T0) hm hs
  exact ⟨s1', t, T0, A, hne, ⟨i', s3, hf', B, star_safe_along _ _ _ _ _ hs A rfl⟩, rfl⟩

include S in
theorem backward_simulation_state_behaves :
    ∀ i s1 s2 beh2,
    match_states i s1 s2 → state_behaves L2 s2 beh2 →
    ∃ beh1, state_behaves L1 s1 beh1 ∧ behavior_improves beh1 beh2 := by
  intro i s1 s2 beh2 H H0
  by_cases H1 : safe_along_behavior L1 s1 beh2
  /- 1. Safe along -/
  · refine ⟨beh2, ?_, behavior_improves_refl _⟩
    cases H0 with
    /- termination -/
    | @state_terminates t s' r H2 H3 =>
      have H0 : Terminates t r = behavior_app t (Terminates E0 r) := by
        simp [behavior_app]
      rw [H0] at H1
      obtain ⟨i', s1', A, B⟩ := backward_simulation_star S _ _ _ H2 i s1 _ H H1
      obtain ⟨s1'', C, D⟩ := S.bsim_match_final_states _ _ _ _ B
        (safe_along_safe _ _ (star_safe_along _ _ _ _ _ H1 A rfl)) H3
      exact state_terminates (star_trans _ _ _ _ A _ _ _ C (E0_right _).symm) D
    /- silent divergence -/
    | @state_diverges t s' H2 H3 =>
      have H0 : Diverges t = behavior_app t (Diverges E0) := by
        simp [behavior_app]
      rw [H0] at H1
      obtain ⟨i', s1', A, B⟩ := backward_simulation_star S _ _ _ H2 i s1 _ H H1
      exact state_diverges A (backward_simulation_forever_silent S _ _ _ H3 B
        (safe_along_safe _ _ (star_safe_along _ _ _ _ _ H1 A rfl)))
    /- reactive divergence -/
    | @state_reacts T H2 =>
      exact state_reacts (backward_simulation_forever_reactive S _ _ _ _ H2 H H1)
    /- goes wrong -/
    | @state_goes_wrong t s' H2 H3 H4 =>
      have H0 : Goes_wrong t = behavior_app t (Goes_wrong E0) := by
        simp [behavior_app]
      rw [H0] at H1
      obtain ⟨i', s1', A, B⟩ := backward_simulation_star S _ _ _ H2 i s1 _ H H1
      rcases S.bsim_progress _ _ _ B (safe_along_safe _ _ (star_safe_along _ _ _ _ _ H1 A rfl))
        with ⟨r, FIN⟩ | ⟨t', s2', STEP2⟩
      · exact (H4 _ FIN).elim
      · exact (H3 _ _ STEP2).elim
  /- 2. Not safe along -/
  · obtain ⟨t, s1', PREF, STEPS, NOSTEP, NOFIN⟩ := not_safe_along_behavior _ _ H1
    exact ⟨Goes_wrong t, state_goes_wrong STEPS NOSTEP NOFIN, .inr ⟨t, rfl, PREF⟩⟩

end BACKWARD_SIMULATIONS

theorem backward_simulation_behavior_improves :
    ∀ L1 L2, backward_simulation L1 L2 →
    ∀ beh2, program_behaves L2 beh2 →
    ∃ beh1, program_behaves L1 beh1 ∧ behavior_improves beh1 beh2 := by
  intro L1 L2 S beh2 H
  obtain ⟨order, match_states, S⟩ := S
  cases H with
  /- L2's initial state is defined. -/
  | @program_runs s beh INIT2 SB2 =>
    by_cases h : ∃ s1, initial_state L1 s1
    /- L1's initial state is defined too. -/
    · obtain ⟨s1, INIT⟩ := h
      obtain ⟨i, s1', INIT1', MATCH⟩ := S.bsim_match_initial_states _ _ INIT INIT2
      obtain ⟨beh1, A, B⟩ := backward_simulation_state_behaves S _ _ _ _ MATCH SB2
      exact ⟨beh1, program_runs INIT1' A, B⟩
    /- L1 has no initial state -/
    · exact ⟨Goes_wrong E0, program_goes_initially_wrong fun s0 hs => h ⟨s0, hs⟩,
        behavior_improves_bot _⟩
  /- L2 has no initial state -/
  | program_goes_initially_wrong H0 =>
    refine ⟨Goes_wrong E0, program_goes_initially_wrong ?_, behavior_improves_refl _⟩
    intro s hs
    obtain ⟨s2, INIT2⟩ := S.bsim_initial_states_exist _ hs
    exact H0 s2 INIT2

theorem backward_simulation_same_safe_behavior :
    ∀ L1 L2, backward_simulation L1 L2 →
    (∀ beh, program_behaves L1 beh → not_wrong beh) →
    (∀ beh, program_behaves L2 beh → program_behaves L1 beh) := by
  intro L1 L2 H H0 beh H1
  obtain ⟨beh', A, B⟩ := backward_simulation_behavior_improves L1 L2 H beh H1
  rcases B with rfl | ⟨t, C, D⟩
  · exact A
  · subst C; exact (H0 (Goes_wrong t) A).elim

/-! # Program behaviors for the "atomic" construction -/

section ATOMIC

variable (L : semantics)

variable (Lwb : well_behaved_traces L)

-- Lean: `Star (atomic L)` unfolds to the atomic steps over the environment of `L`.
theorem atomic_finish : ∀ s t, output_trace t →
    star (step (atomic L)) (globalenv (atomic L)) (t, s) t (E0, s) := by
  intro s t
  induction t with
  | nil => intro _; exact star_refl _
  | cons e t IH =>
    intro H
    exact star_left _ _ _ _ _ _ _ (atomic_step_continue (L := L) H) (IH H.2) rfl

variable {L}

include Lwb in
theorem step_atomic_plus :
    ∀ s1 t s2, Step L s1 t s2 →
    plus (step (atomic L)) (globalenv (atomic L)) (E0, s1) t (E0, s2) := by
  intro s1 t s2 H
  cases t with
  | nil => exact plus_one _ _ _ _ (atomic_step_silent (L := L) H)
  | cons e t =>
    have H1 : output_trace t := Lwb _ _ _ H
    exact plus_left (atomic_step_start (L := L) H) (atomic_finish L s2 t H1) rfl

include Lwb in
theorem star_atomic_star :
    ∀ s1 t s2, star (step L) (globalenv L) s1 t s2 →
    star (step (atomic L)) (globalenv (atomic L)) (E0, s1) t (E0, s2) := by
  intro s1 t s2 H
  induction H with
  | star_refl s => exact star_refl _
  | star_step hs _ ht IH =>
    exact star_trans _ _ _ _ (plus_star _ _ _ _ (step_atomic_plus Lwb _ _ _ hs)) _ _ _ IH ht

include Lwb in
theorem atomic_forward_simulation : forward_simulation L (atomic L) := by
  let ms := fun (s : state L) (ts : state (atomic L)) => ts = (E0, s)
  apply forward_simulation_plus L (atomic L) (fun _ => rfl) ms
  · intro s1 H; exact ⟨(E0, s1), ⟨H, rfl⟩, rfl⟩
  · intro s1 s2 r H H0; subst H; exact ⟨H0, rfl⟩
  · intro s1 t s1' H0 s2 H; subst H
    exact ⟨(E0, s1'), step_atomic_plus Lwb _ _ _ H0, rfl⟩

theorem atomic_star_star_gen :
    ∀ ts1 t ts2, star (step (atomic L)) (globalenv (atomic L)) ts1 t ts2 →
    ∃ t', star (step L) (globalenv L) ts1.2 t' ts2.2 ∧ ts1.1 ** t' = t ** ts2.1 := by
  intro ts1 t ts2 H
  induction H with
  | star_refl s => exact ⟨E0, star_refl _, by simp⟩
  | @star_step s1 t1 s2 t2 s3 t hs _ ht IH =>
    obtain ⟨t', A, B⟩ := IH
    subst ht
    cases hs with
    | atomic_step_silent h =>
      exact ⟨t', star_left _ _ _ _ _ _ _ h A rfl, by simpa using B⟩
    | @atomic_step_start s ev t0 s' h =>
      refine ⟨ev :: t0 ** t', star_left _ _ _ _ _ _ _ h A rfl, ?_⟩
      simp only [Eapp, List.nil_append, List.cons_append] at B ⊢
      rw [B]
    | atomic_step_continue h =>
      refine ⟨t', A, ?_⟩
      simp only [Eapp, List.cons_append, List.nil_append] at B ⊢
      rw [B]

theorem atomic_star_star :
    ∀ s1 t s2, star (step (atomic L)) (globalenv (atomic L)) (E0, s1) t (E0, s2) →
    star (step L) (globalenv L) s1 t s2 := by
  intro s1 t s2 H
  obtain ⟨t', A, B⟩ := atomic_star_star_gen _ _ _ H
  simp only [Eapp, E0, List.nil_append, List.append_nil] at B
  subst B; exact A

theorem atomic_forever_silent_forever_silent :
    ∀ s, forever_silent (step (atomic L)) (globalenv (atomic L)) s →
    forever_silent (step L) (globalenv L) s.2 := by
  intro s H
  apply forever_silent_coind
    (fun s2 => ∃ s, forever_silent (step (atomic L)) (globalenv (atomic L)) s ∧ s.2 = s2)
    _ _ ⟨s, H, rfl⟩
  rintro _ ⟨s, H, rfl⟩
  obtain ⟨s', H0, H1⟩ := forever_silent_inv' H
  cases H0 with
  | @atomic_step_silent s s' h => exact ⟨_, h, _, H1, rfl⟩

include Lwb in
theorem star_atomic_output_trace :
    ∀ s t t' s',
    star (step (atomic L)) (globalenv (atomic L)) (E0, s) t (t', s') → output_trace t' := by
  have H : ∀ ts1 t ts2, star (step (atomic L)) (globalenv (atomic L)) ts1 t ts2 →
      output_trace ts1.1 → output_trace ts2.1 := by
    intro ts1 t ts2 H
    induction H with
    | star_refl => exact id
    | star_step hs _ _ IH =>
      intro h
      cases hs with
      | atomic_step_silent => exact IH trivial
      | atomic_step_start h' => exact IH (Lwb _ _ _ h')
      | atomic_step_continue h' => exact IH h'.2
  intro s t t' s' H0
  exact H _ _ _ H0 trivial

include Lwb in
theorem atomic_forever_reactive_forever_reactive :
    ∀ s T, forever_reactive (step (atomic L)) (globalenv (atomic L)) (E0, s) T →
    forever_reactive (step L) (globalenv L) s T := by
  have H : ∀ t s T, forever_reactive (step (atomic L)) (globalenv (atomic L)) (t, s) T →
      ∃ T', forever_reactive (step (atomic L)) (globalenv (atomic L)) (E0, s) T' ∧
        T = t *** T' := by
    intro t
    induction t with
    | nil => intro s T H; exact ⟨T, H, rfl⟩
    | cons e t IHt =>
      intro s T H
      obtain ⟨s2, t0, T0, H0, H1, H2, H3⟩ := forever_reactive_inv' H
      cases H0 with
      | star_refl => exact (H1 rfl).elim
      | @star_step _ t1 s3 t2 _ _ hs hrest ht =>
        cases hs with
        | @atomic_step_continue ev t' s'' hout =>
          obtain ⟨T', A, B⟩ := IHt s (t2 *** T0)
            (star_forever_reactive _ _ _ _ _ hrest H2)
          refine ⟨T', A, ?_⟩
          rw [H3, ht]
          simp only [Eapp, List.cons_append, List.nil_append, Eappinf_cons]
          rw [B]
  intro s T H0
  apply forever_reactive_coind
    (fun s T => forever_reactive (step (atomic L)) (globalenv (atomic L)) (E0, s) T) _ s T H0
  intro s T H0
  obtain ⟨⟨t2, s2⟩, t, T0, H3, hne, H4, rfl⟩ := forever_reactive_inv' H0
  obtain ⟨T', A, B⟩ := H _ _ _ H4
  have H1 : star (step (atomic L)) (globalenv (atomic L)) (E0, s) (t ** t2) (E0, s2) :=
    star_trans _ _ _ _ H3 _ _ _
      (atomic_finish L s2 t2 (star_atomic_output_trace Lwb _ _ _ _ H3)) rfl
  refine ⟨s2, t ** t2, T', atomic_star_star _ _ _ H1, ?_, A, ?_⟩
  · intro h; exact hne (Eapp_E0_inv _ _ h).1
  · subst B; rw [Eappinf_assoc]

include Lwb in
theorem atomic_behaviors :
    ∀ beh, program_behaves L beh ↔ program_behaves (atomic L) beh := by
  intro beh
  constructor
  /- L -> atomic L -/
  · intro H
    obtain ⟨beh2, A, B⟩ := forward_simulation_behavior_improves _ _
      (atomic_forward_simulation Lwb) _ H
    rcases B with EQ | ⟨t, C, D⟩
    · subst EQ; exact A
    subst C
    cases H with
    | @program_runs s _ H0 H1 =>
      cases H1 with
      | @state_goes_wrong _ s' H1 H2 H3 =>
        refine program_runs (s := (E0, s)) ⟨H0, rfl⟩
          (state_goes_wrong (s' := (E0, s')) (star_atomic_star Lwb _ _ _ H1) ?_ ?_)
        · intro t0 s'0 H
          cases H with
          | atomic_step_silent h => exact H2 _ _ h
          | atomic_step_start h => exact H2 _ _ h
        · intro r H; exact H3 r H.1
    | program_goes_initially_wrong H0 =>
      exact program_goes_initially_wrong fun s H => H0 s.2 H.1
  /- atomic L -> L -/
  · intro H
    cases H with
    /- initial state defined -/
    | @program_runs s _ H0 H1 =>
      obtain ⟨t, s⟩ := s
      obtain ⟨H0, rfl⟩ := H0
      refine program_runs H0 ?_
      cases H1 with
      /- termination -/
      | @state_terminates t s' r H1 H2 =>
        obtain ⟨t', s'⟩ := s'
        obtain ⟨H2, rfl⟩ := H2
        exact state_terminates (atomic_star_star _ _ _ H1) H2
      /- silent divergence -/
      | @state_diverges t s' H1 H2 =>
        obtain ⟨t', s'⟩ := s'
        have : t' = E0 := by
          obtain ⟨_, H3, _⟩ := forever_silent_inv' H2
          cases H3 <;> rfl
        subst this
        exact state_diverges (atomic_star_star _ _ _ H1)
          (atomic_forever_silent_forever_silent (E0, s') H2)
      /- reactive divergence -/
      | state_reacts H1 =>
        exact state_reacts (atomic_forever_reactive_forever_reactive Lwb _ _ H1)
      /- going wrong -/
      | @state_goes_wrong t s' H1 H2 H3 =>
        obtain ⟨t', s'⟩ := s'
        have : t' = E0 := by
          cases t' with
          | nil => rfl
          | cons e t' =>
            exact (H2 _ _ (atomic_step_continue (L := L)
              (star_atomic_output_trace Lwb _ _ _ _ H1))).elim
        subst this
        refine state_goes_wrong (atomic_star_star _ _ _ H1) ?_ ?_
        · intro t0 s'0 H
          cases t0 with
          | nil => exact H2 E0 (E0, s'0) (atomic_step_silent (L := L) H)
          | cons e t0 => exact H2 [e] (t0, s'0) (atomic_step_start (L := L) H)
        · intro r H; exact H3 r ⟨H, rfl⟩
    /- initial state undefined -/
    | program_goes_initially_wrong H0 =>
      exact program_goes_initially_wrong fun s H => H0 (E0, s) ⟨H, rfl⟩

end ATOMIC

/-! # Additional results about infinite reduction sequences -/

/-! We now show that any infinite sequence of reductions is either of
  the "reactive" kind or of the "silent" kind (after a finite number
  of non-silent transitions).  The proof necessitates the axiom of
  excluded middle.  This result is used below to relate
  the coinductive big-step semantics for divergence with the
  small-step notions of divergence. -/

-- Rocq: Unset Implicit Arguments.

section INF_SEQ_DECOMP

variable {genv : Type}

variable {state : Type}

variable (step : genv → state → trace → state → Prop)

variable (ge : genv)

inductive tstate : Type where
  | ST : ∀ (s : state) (T : traceinf), forever step ge s T → tstate
export tstate (ST)

-- Lean: in the definitions over `tstate`, `step` and `ge` are implicit (determined by the type of
-- the `tstate` arguments, P8); the theorems keep them explicit (Rocq: `Unset Implicit Arguments`).
variable {step ge} in
def state_of_tstate (S : tstate step ge) : state :=
  match S with | ST s _ _ => s

variable {step ge} in
def traceinf_of_tstate (S : tstate step ge) : traceinf :=
  match S with | ST _ T _ => T

variable {step ge} in
inductive tstep : trace → tstate step ge → tstate step ge → Prop where
  | tstep_intro : ∀ s1 t T s2 S F,
      tstep t (ST s1 (t *** T) (@forever_intro genv state step ge s1 t s2 T S F))
              (ST s2 T F)
export tstep (tstep_intro)

variable {step ge} in
inductive tsteps : tstate step ge → tstate step ge → Prop where
  | tsteps_refl : ∀ S, tsteps S S
  | tsteps_left : ∀ t S1 S2 S3, tstep t S1 S2 → tsteps S2 S3 → tsteps S1 S3
export tsteps (tsteps_refl tsteps_left)

theorem tsteps_trans :
    ∀ S1 S2 : tstate step ge, tsteps S1 S2 → ∀ S3, tsteps S2 S3 → tsteps S1 S3 := by
  intro S1 S2 H
  induction H with
  | tsteps_refl => exact fun _ h => h
  | tsteps_left t S1 S2 S3 h _ ih => exact fun S4 h4 => tsteps_left t S1 S2 S4 h (ih S4 h4)

-- Rocq: `Let treactive`; a definition (Rocq's statements below use it).
variable {step ge} in
def treactive (S : tstate step ge) : Prop :=
  ∀ S1,
  tsteps S S1 →
  ∃ S2, ∃ S3, ∃ t, tsteps S1 S2 ∧ tstep t S2 S3 ∧ t ≠ E0

-- Rocq: `Let tsilent`; a definition (Rocq's statements below use it).
variable {step ge} in
def tsilent (S : tstate step ge) : Prop :=
  ∀ S1 t S2, tsteps S S1 → tstep t S1 S2 → t = E0

theorem treactive_or_tsilent :
    ∀ S : tstate step ge, treactive S ∨ (∃ S', tsteps S S' ∧ tsilent S') := by
  intro S
  by_cases H : ∃ S', tsteps S S' ∧ tsilent S'
  · exact .inr H
  left
  intro S1 H0
  have H2 : ¬ tsilent S1 := fun h => H ⟨S1, H0, h⟩
  obtain ⟨S2, A⟩ := Classical.not_forall.mp H2
  obtain ⟨t, B⟩ := Classical.not_forall.mp A
  obtain ⟨S3, C⟩ := Classical.not_forall.mp B
  obtain ⟨D, F⟩ := Classical.not_imp_iff_and_not.mp C
  obtain ⟨G, J⟩ := Classical.not_imp_iff_and_not.mp F
  exact ⟨S2, S3, t, D, G, J⟩

theorem tsteps_star :
    ∀ S1 S2 : tstate step ge, tsteps S1 S2 →
    ∃ t, star step ge (state_of_tstate S1) t (state_of_tstate S2)
           ∧ traceinf_of_tstate S1 = t *** traceinf_of_tstate S2 := by
  intro S1 S2 H
  induction H with
  | tsteps_refl S => exact ⟨E0, star_refl _, rfl⟩
  | tsteps_left t S1 S2 S3 h _ IH =>
    obtain ⟨t', A, B⟩ := IH
    cases h with
    | tstep_intro s1 t T s2 S F =>
      refine ⟨t ** t', star_left _ _ _ _ _ _ _ S A rfl, ?_⟩
      simp only [traceinf_of_tstate] at B ⊢
      rw [B, Eappinf_assoc]

theorem tsilent_forever_silent :
    ∀ S : tstate step ge,
    tsilent S → forever_silent step ge (state_of_tstate S) := by
  intro S H
  apply forever_silent_coind (fun s => ∃ S : tstate step ge, tsilent S ∧ state_of_tstate S = s)
    _ _ ⟨S, H, rfl⟩
  rintro _ ⟨⟨s1, T, f⟩, H, rfl⟩
  obtain ⟨t, s2, T0, f0, F, rfl⟩ := forever_inv' f
  have H0 : tstep t (ST s1 (t *** T0) (forever_intro f0 F)) (ST s2 T0 F) := tstep_intro _ _ _ _ f0 F
  have H1 : t = E0 := H _ _ _ (tsteps_refl _) H0
  subst H1
  refine ⟨state_of_tstate (ST s2 T0 F), f0, ST s2 T0 F, ?_, rfl⟩
  intro S1 t S2 h1 h2
  exact H S1 t S2 (tsteps_left _ _ _ _ H0 h1) h2

theorem treactive_forever_reactive :
    ∀ S : tstate step ge,
    treactive S → forever_reactive step ge (state_of_tstate S) (traceinf_of_tstate S) := by
  intro S H
  apply forever_reactive_coind
    (fun s T => ∃ S : tstate step ge,
      treactive S ∧ state_of_tstate S = s ∧ traceinf_of_tstate S = T) _ _ _ ⟨S, H, rfl, rfl⟩
  rintro _ _ ⟨S, H, rfl, rfl⟩
  obtain ⟨S1, S2, t, A, B, C⟩ := H S (tsteps_refl _)
  obtain ⟨t', P, Q⟩ := tsteps_star step ge _ _ A
  cases B with
  | tstep_intro s1 t T s2 S0 F =>
    refine ⟨s2, t' ** t, T, star_right _ _ _ _ _ _ _ P S0 rfl, ?_, ⟨ST s2 T F, ?_, rfl, rfl⟩, ?_⟩
    · intro H0; exact C (Eapp_E0_inv _ _ H0).2
    · intro S3 h
      apply H
      exact tsteps_trans _ _ _ _ A _ (tsteps_left _ _ _ _ (tstep_intro _ _ _ _ S0 F) h)
    · rw [Q]; simp only [traceinf_of_tstate]; rw [Eappinf_assoc]

theorem forever_silent_or_reactive :
    ∀ s T,
    forever step ge s T →
    forever_reactive step ge s T ∨
    ∃ t, ∃ s', ∃ T',
    star step ge s t s' ∧ forever_silent step ge s' ∧ T = t *** T' := by
  intro s T H
  rcases treactive_or_tsilent step ge (ST s T H) with H0 | ⟨S', A, B⟩
  · left
    exact treactive_forever_reactive step ge (ST s T H) H0
  · obtain ⟨t, C, D⟩ := tsteps_star step ge _ _ A
    right
    exact ⟨t, state_of_tstate S', traceinf_of_tstate S', C, tsilent_forever_silent step ge _ B, D⟩

end INF_SEQ_DECOMP

-- Rocq: Set Implicit Arguments.

/-! # Big-step semantics and program behaviors -/

section BIGSTEP_BEHAVIORS

variable (B : bigstep_semantics)

variable (L : semantics)

variable (sound : bigstep_sound B L)

variable {B L}

include sound in
theorem behavior_bigstep_terminates :
    ∀ t r,
    bigstep_terminates B t r → program_behaves L (Terminates t r) := by
  intro t r H
  obtain ⟨s1, s2, P, Q, R⟩ := sound.bigstep_terminates_sound t r H
  exact program_runs P (state_terminates Q R)

include sound in
theorem behavior_bigstep_diverges :
    ∀ T,
    bigstep_diverges B T →
    program_behaves L (Reacts T)
    ∨ ∃ t, program_behaves L (Diverges t) ∧ traceinf_prefix t T := by
  intro T H
  obtain ⟨s1, P, Q⟩ := sound.bigstep_diverges_sound T H
  rcases forever_silent_or_reactive _ _ _ _ Q with X | ⟨t, s', T', X, Y, Z⟩
  · exact .inl (program_runs P (state_reacts X))
  · exact .inr ⟨t, program_runs P (state_diverges X Y), T', Z⟩

end BIGSTEP_BEHAVIORS

end CompCert.Behaviors

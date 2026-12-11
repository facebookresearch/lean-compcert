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
import CompCert.common.AST
import CompCert.lib.Integers
import CompCert.common.Events
import CompCert.common.Globalenvs
import CompCert.common.Smallstep
import CompCert.common.Behaviors

-- Lean port of CompCert 3.17 common/Determinism.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Determinism

/-! Characterization and properties of deterministic external worlds
  and deterministic semantics -/

-- Rocq: From Coq Require Import String.

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import AST Integers Events Globalenvs Smallstep Behaviors.
open CompCert.Coqlib CompCert.AST CompCert.Integers CompCert.Events CompCert.Globalenvs
  CompCert.Smallstep CompCert.Behaviors

/-! # Deterministic worlds -/

/-! One source of possible nondeterminism is that our semantics leave
  unspecified the results of system calls.
  Different results to e.g. a "read" operation can of
  course lead to different behaviors for the program.
  We address this issue by modeling a notion of deterministic
  external world that uniquely determines the results of external calls. -/

/-- An external world is a function that, given the name of an
  external call and its arguments, returns either `None`, meaning
  that this external call gets stuck, or `Some(r,w)`, meaning
  that this external call succeeds, has result `r`, and changes
  the world to `w`. -/
-- Lean: Rocq's `CoInductive` is a strictly positive `inductive` (`world` occurs only in the
-- codomains of the fields); infinite worlds are built by `partial def` in the executable driver
-- (`lean/exec/Interp.lean`, Rocq: OCaml's `lazy` in `Interp.ml`) (ADAPTATIONS F12).
inductive world : Type where
  | World (io : String → List eventval → Option (eventval × world))
          (vload : memory_chunk → ident → ptrofs → Option (eventval × world))
          (vstore : memory_chunk → ident → ptrofs → eventval → Option world)
export world (World)

def nextworld_io (w : world) (evname : String) (evargs : List eventval) :
    Option (eventval × world) :=
  match w with | World io _ _ => io evname evargs

def nextworld_vload (w : world) (chunk : memory_chunk) (id : ident) (ofs : ptrofs) :
    Option (eventval × world) :=
  match w with | World _ vl _ => vl chunk id ofs

def nextworld_vstore (w : world) (chunk : memory_chunk) (id : ident) (ofs : ptrofs) (v : eventval) :
    Option world :=
  match w with | World _ _ vs => vs chunk id ofs v

/-- A trace is possible in a given world if all events correspond
  to non-stuck external calls according to the given world.
  Two predicates are defined, for finite and infinite traces respectively:
- `possible_trace w t w'`, where `w` is the initial state of the
  world, `t` the finite trace of interest, and `w'` the state of the
  world after performing trace `t`.
- `possible_traceinf w T`, where `w` is the initial state of the
  world and `T` the infinite trace of interest. -/

inductive possible_event : world → event → world → Prop where
  | possible_event_syscall (w1 : world) (evname : String) (evargs : List eventval)
      (evres : eventval) (w2 : world) :
      nextworld_io w1 evname evargs = some (evres, w2) →
      possible_event w1 (Event_syscall evname evargs evres) w2
  | possible_event_vload (w1 : world) (chunk : memory_chunk) (id : ident) (ofs : ptrofs)
      (evres : eventval) (w2 : world) :
      nextworld_vload w1 chunk id ofs = some (evres, w2) →
      possible_event w1 (Event_vload chunk id ofs evres) w2
  | possible_event_vstore (w1 : world) (chunk : memory_chunk) (id : ident) (ofs : ptrofs)
      (evarg : eventval) (w2 : world) :
      nextworld_vstore w1 chunk id ofs evarg = some w2 →
      possible_event w1 (Event_vstore chunk id ofs evarg) w2
  | possible_event_annot (w1 : world) (id : String) (args : List eventval) :
      possible_event w1 (Event_annot id args) w1
export possible_event (possible_event_syscall possible_event_vload possible_event_vstore
  possible_event_annot)

inductive possible_trace : world → trace → world → Prop where
  | possible_trace_nil (w : world) :
      possible_trace w E0 w
  | possible_trace_cons (w1 : world) (ev : event) (w2 : world) (t : trace) (w3 : world) :
      possible_event w1 ev w2 → possible_trace w2 t w3 →
      possible_trace w1 (ev :: t) w3
export possible_trace (possible_trace_nil possible_trace_cons)

theorem possible_trace_app :
    ∀ t2 w2 w0 t1 w1,
    possible_trace w0 t1 w1 → possible_trace w1 t2 w2 →
    possible_trace w0 (t1 ** t2) w2 := by
  intro t2 w2 w0 t1 w1 H
  induction H with
  | possible_trace_nil => exact id
  | possible_trace_cons w1 ev w2 t w3 h _ ih => exact fun h' => possible_trace_cons _ _ _ _ _ h (ih h')

theorem possible_trace_app_inv :
    ∀ t2 w2 t1 w0,
    possible_trace w0 (t1 ** t2) w2 →
    ∃ w1, possible_trace w0 t1 w1 ∧ possible_trace w1 t2 w2 := by
  intro t2 w2 t1
  induction t1 with
  | nil => intro w0 H; exact ⟨w0, possible_trace_nil _, H⟩
  | cons e t1 IHt1 =>
    intro w0 H
    cases H with
    | possible_trace_cons _ _ w' _ _ h1 h2 =>
      obtain ⟨w1, A, B⟩ := IHt1 _ h2
      exact ⟨w1, possible_trace_cons _ _ _ _ _ h1 A, B⟩

theorem match_possible_traces :
    ∀ ge t1 t2 w0 w1 w2,
    match_traces ge t1 t2 → possible_trace w0 t1 w1 → possible_trace w0 t2 w2 →
    t1 = t2 ∧ w1 = w2 := by
  intro ge t1 t2 w0 w1 w2 H H0 H1
  cases H with
  | match_traces_E0 =>
    cases H0; cases H1; exact ⟨rfl, rfl⟩
  | match_traces_syscall id args res1 res2 _ _ _ =>
    cases H0 with | possible_trace_cons _ _ _ _ _ e0 r0 =>
    cases H1 with | possible_trace_cons _ _ _ _ _ e1 r1 =>
    cases r0; cases r1
    cases e0 with | possible_event_syscall _ _ _ _ h0 =>
    cases e1 with | possible_event_syscall _ _ _ _ h1 =>
    rw [h0] at h1; cases h1; exact ⟨rfl, rfl⟩
  | match_traces_vload chunk id ofs res1 res2 _ _ _ =>
    cases H0 with | possible_trace_cons _ _ _ _ _ e0 r0 =>
    cases H1 with | possible_trace_cons _ _ _ _ _ e1 r1 =>
    cases r0; cases r1
    cases e0 with | possible_event_vload _ _ _ _ _ h0 =>
    cases e1 with | possible_event_vload _ _ _ _ _ h1 =>
    rw [h0] at h1; cases h1; exact ⟨rfl, rfl⟩
  | match_traces_vstore chunk id ofs arg =>
    cases H0 with | possible_trace_cons _ _ _ _ _ e0 r0 =>
    cases H1 with | possible_trace_cons _ _ _ _ _ e1 r1 =>
    cases r0; cases r1
    cases e0 with | possible_event_vstore _ _ _ _ _ h0 =>
    cases e1 with | possible_event_vstore _ _ _ _ _ h1 =>
    rw [h0] at h1; cases h1; exact ⟨rfl, rfl⟩
  | match_traces_annot id args =>
    cases H0 with | possible_trace_cons _ _ _ _ _ e0 r0 =>
    cases H1 with | possible_trace_cons _ _ _ _ _ e1 r1 =>
    cases r0; cases r1
    cases e0; cases e1; exact ⟨rfl, rfl⟩

-- Lean: Rocq's `CoInductive` predicates are greatest fixed points (`lean/support/Coinduction`,
-- ADAPTATIONS B1), with one lemma per Rocq constructor, named after it.
private def possible_traceinf_F (X : world × traceinf → Prop) : world × traceinf → Prop
  | (w1, T1) => ∃ ev w2 T, possible_event w1 ev w2 ∧ X (w2, T) ∧ T1 = Econsinf ev T

private theorem possible_traceinf_F_mono : MonotonePred possible_traceinf_F := by
  intro P Q hpq x h
  rcases x with ⟨w1, T1⟩
  obtain ⟨ev, w2, T, h1, h2, h3⟩ := h
  exact ⟨ev, w2, T, h1, hpq _ h2, h3⟩

def possible_traceinf (w : world) (T : traceinf) : Prop :=
  GreatestFixedPoint possible_traceinf_F (w, T)

theorem possible_traceinf_cons :
    ∀ w1 ev w2 T,
    possible_event w1 ev w2 →
    possible_traceinf w2 T →
    possible_traceinf w1 (Econsinf ev T) := by
  intro w1 ev w2 T h1 h2
  exact GreatestFixedPoint.fold possible_traceinf_F_mono ⟨ev, w2, T, h1, h2, rfl⟩

-- Lean: inversion of `possible_traceinf` (Rocq: `inv`).
private theorem possible_traceinf_inv' {w1 : world} {T1 : traceinf} (h : possible_traceinf w1 T1) :
    ∃ ev w2 T, possible_event w1 ev w2 ∧ possible_traceinf w2 T ∧ T1 = Econsinf ev T :=
  GreatestFixedPoint.unfold possible_traceinf_F_mono h

theorem possible_traceinf_app :
    ∀ t2 w0 t1 w1,
    possible_trace w0 t1 w1 → possible_traceinf w1 t2 →
    possible_traceinf w0 (t1 *** t2) := by
  intro t2 w0 t1 w1 H
  induction H with
  | possible_trace_nil => exact id
  | possible_trace_cons w1 ev w2 t w3 h _ ih =>
    exact fun h' => possible_traceinf_cons _ _ _ _ h (ih h')

theorem possible_traceinf_app_inv :
    ∀ t2 t1 w0,
    possible_traceinf w0 (t1 *** t2) →
    ∃ w1, possible_trace w0 t1 w1 ∧ possible_traceinf w1 t2 := by
  intro t2 t1
  induction t1 with
  | nil => intro w0 H; exact ⟨w0, possible_trace_nil _, H⟩
  | cons e t1 IHt1 =>
    intro w0 H
    obtain ⟨ev, w2, T, h1, h2, h3⟩ := possible_traceinf_inv' H
    have e1 : ev = e := (congrFun h3 0).symm
    have e2 : T = t1 *** t2 := by funext n; exact (congrFun h3 (n + 1)).symm
    subst e1 e2
    obtain ⟨w1, A, B⟩ := IHt1 _ h2
    exact ⟨w1, possible_trace_cons _ _ _ _ _ h1 A, B⟩

-- Rocq: Ltac possibleTraceInv := match goal with | [H: possible_trace _ E0 _ |- _] => inversion H; clear H; subst; possibleTraceInv | [H: possible_trace _ (_ ** _) _ |- _] => ... elim (possible_trace_app_inv _ _ _ _ H) ... | [H: possible_traceinf _ (_ *** _) |- _] => ... elim (possible_traceinf_app_inv _ _ _ H) ... | [H: exists w, possible_trace _ _ w |- _] => ... | _ => idtac end.

def possible_behavior (w : world) (b : program_behavior) : Prop :=
  match b with
  | Terminates t _ => ∃ w', possible_trace w t w'
  | Diverges t => ∃ w', possible_trace w t w'
  | Reacts T => possible_traceinf w T
  | Goes_wrong t => ∃ w', possible_trace w t w'

private def possible_traceinf'_F (X : world × traceinf → Prop) : world × traceinf → Prop
  | (w1, T1) => ∃ t w2 T, possible_trace w1 t w2 ∧ t ≠ E0 ∧ X (w2, T) ∧ T1 = t *** T

private theorem possible_traceinf'_F_mono : MonotonePred possible_traceinf'_F := by
  intro P Q hpq x h
  rcases x with ⟨w1, T1⟩
  obtain ⟨t, w2, T, h1, h2, h3, h4⟩ := h
  exact ⟨t, w2, T, h1, h2, hpq _ h3, h4⟩

def possible_traceinf' (w : world) (T : traceinf) : Prop :=
  GreatestFixedPoint possible_traceinf'_F (w, T)

theorem possible_traceinf'_app :
    ∀ w1 t w2 T,
    possible_trace w1 t w2 → t ≠ E0 →
    possible_traceinf' w2 T →
    possible_traceinf' w1 (t *** T) := by
  intro w1 t w2 T h1 h2 h3
  exact GreatestFixedPoint.fold possible_traceinf'_F_mono ⟨t, w2, T, h1, h2, h3, rfl⟩

theorem possible_traceinf'_traceinf :
    ∀ w T, possible_traceinf' w T → possible_traceinf w T := by
  intro w T H
  -- Lean: Rocq's `cofix`; the invariant is a nonempty possible prefix followed by a
  -- `possible_traceinf'` trace.
  apply GreatestFixedPoint.coinduct
    (fun p => ∃ t w2 T, possible_trace p.1 t w2 ∧ t ≠ E0 ∧ possible_traceinf' w2 T ∧
      p.2 = t *** T) _ (w, T)
  · obtain ⟨t, w2, T, h1, h2, h3, h4⟩ := GreatestFixedPoint.unfold possible_traceinf'_F_mono H
    exact ⟨t, w2, T, h1, h2, h3, h4⟩
  rintro ⟨w1, T1⟩ ⟨t, w2, T, h1, h2, h3, h4⟩
  simp only at h1 h4
  subst h4
  cases h1 with
  | possible_trace_nil => exact (h2 rfl).elim
  | possible_trace_cons _ ev w2' t' _ e1 r1 =>
    refine ⟨ev, w2', t' *** T, e1, ?_, rfl⟩
    cases t' with
    | nil =>
      cases r1
      obtain ⟨t'', w3, T', g1, g2, g3, g4⟩ := GreatestFixedPoint.unfold possible_traceinf'_F_mono h3
      exact ⟨t'', w3, T', g1, g2, g3, g4⟩
    | cons e t'' => exact ⟨e :: t'', w2, T, r1, List.cons_ne_nil _ _, h3, rfl⟩

/-! # Definition and properties of deterministic semantics -/

structure sem_deterministic (L : semantics) : Prop where
  mk_deterministic ::
  det_step : ∀ s0 t1 s1 t2 s2,
    Step L s0 t1 s1 → Step L s0 t2 s2 → s1 = s2 ∧ t1 = t2
  det_initial_state : ∀ s1 s2,
    initial_state L s1 → initial_state L s2 → s1 = s2
  det_final_state : ∀ s r1 r2,
    final_state L s r1 → final_state L s r2 → r1 = r2
  det_final_nostep : ∀ s r,
    final_state L s r → Nostep L s
export sem_deterministic (det_step det_initial_state det_final_state det_final_nostep)

section DETERM_SEM

variable (L : semantics)

variable (DET : sem_deterministic L)

-- Rocq: Ltac use_step_deterministic := match goal with | [ S1: Step L _ ?t1 _, S2: Step L _ ?t2 _ |- _ ] => destruct (det_step L DET _ _ _ _ _ S1 S2) as [EQ1 EQ2]; subst end.

variable {L}

/-! Determinism for finite transition sequences. -/

include DET in
theorem star_step_diamond :
    ∀ s0 t1 s1, star (step L) (globalenv L) s0 t1 s1 →
    ∀ t2 s2, star (step L) (globalenv L) s0 t2 s2 →
    ∃ t,
       (star (step L) (globalenv L) s1 t s2 ∧ t2 = t1 ** t)
    ∨ (star (step L) (globalenv L) s2 t s1 ∧ t1 = t2 ** t) := by
  intro s0 t1 s1 H
  induction H with
  | star_refl s => intro t2 s2 H0; exact ⟨t2, .inl ⟨H0, rfl⟩⟩
  | @star_step s1 t1 s2 t2 s3 t hs hrest ht IHstar =>
    intro t3 s4 H2
    cases H2 with
    | star_refl => exact ⟨t, .inr ⟨star_step hs hrest ht, by simp [ht]⟩⟩
    | @star_step _ t4 s5 t5 _ _ hs' hrest' ht' =>
      obtain ⟨rfl, rfl⟩ := DET.det_step _ _ _ _ _ hs hs'
      obtain ⟨t', A⟩ := IHstar _ _ hrest'
      refine ⟨t', ?_⟩
      rcases A with ⟨A1, A2⟩ | ⟨A1, A2⟩
      · left; exact ⟨A1, by subst ht ht' A2; simp [Eapp]⟩
      · right; exact ⟨A1, by subst ht ht' A2; simp [Eapp]⟩

-- Rocq: Ltac use_star_step_diamond := match goal with | [ S1: Star L _ ?t1 _, S2: Star L _ ?t2 _ |- _ ] => let t := fresh "t" in let P := fresh "P" in let EQ := fresh "EQ" in destruct (star_step_diamond _ _ _ S1 _ _ S2) as [t [ [P EQ] | [P EQ] ]]; subst end.

-- Rocq: Ltac use_nostep := match goal with | [ S: Step L ?s _ _, NO: Nostep L ?s |- _ ] => elim (NO _ _ S) end.

include DET in
theorem star_step_triangle :
    ∀ s0 t1 s1 t2 s2,
    star (step L) (globalenv L) s0 t1 s1 →
    star (step L) (globalenv L) s0 t2 s2 →
    Nostep L s2 →
    ∃ t,
    star (step L) (globalenv L) s1 t s2 ∧ t2 = t1 ** t := by
  intro s0 t1 s1 t2 s2 H H0 H1
  obtain ⟨t, ⟨P, EQ⟩ | ⟨P, EQ⟩⟩ := star_step_diamond DET _ _ _ H _ _ H0
  · exact ⟨t, P, EQ⟩
  · cases P with
    | star_refl => exact ⟨E0, star_refl _, by simp [EQ]⟩
    | star_step hs _ _ => exact (H1 _ _ hs).elim

-- Rocq: Ltac use_star_step_triangle := match goal with | [ S1: Star L _ ?t1 _, S2: Star L _ ?t2 ?s2, NO: Nostep L ?s2 |- _ ] => let t := fresh "t" in let P := fresh "P" in let EQ := fresh "EQ" in destruct (star_step_triangle _ _ _ _ _ S1 S2 NO) as [t [P EQ]]; subst end.

include DET in
theorem steps_deterministic :
    ∀ s0 t1 s1 t2 s2,
    star (step L) (globalenv L) s0 t1 s1 → star (step L) (globalenv L) s0 t2 s2 →
    Nostep L s1 → Nostep L s2 →
    t1 = t2 ∧ s1 = s2 := by
  intro s0 t1 s1 t2 s2 H H0 H1 H2
  obtain ⟨t, P, EQ⟩ := star_step_triangle DET _ _ _ _ _ H H0 H2
  cases P with
  | star_refl => exact ⟨by simp [EQ], rfl⟩
  | star_step hs _ _ => exact (H1 _ _ hs).elim

include DET in
theorem terminates_not_goes_wrong :
    ∀ s t1 s1 r t2 s2,
    star (step L) (globalenv L) s t1 s1 → final_state L s1 r →
    star (step L) (globalenv L) s t2 s2 → Nostep L s2 →
    (∀ r, ¬final_state L s2 r) → False := by
  intro s t1 s1 r t2 s2 H H0 H1 H2 H3
  obtain ⟨_, rfl⟩ := steps_deterministic DET _ _ _ _ _ H H1 (DET.det_final_nostep _ _ H0) H2
  exact H3 _ H0

/-! Determinism for infinite transition sequences. -/

include DET in
theorem star_final_not_forever_silent :
    ∀ s t s', star (step L) (globalenv L) s t s' →
    Nostep L s' →
    forever_silent (step L) (globalenv L) s → False := by
  intro s t s' H
  induction H with
  | star_refl s =>
    intro H0 H1
    obtain ⟨s2, h, _⟩ := forever_silent_inv' H1
    exact H0 _ _ h
  | star_step hs _ _ IH =>
    intro H0 H1
    obtain ⟨s2, h, H3⟩ := forever_silent_inv' H1
    obtain ⟨rfl, rfl⟩ := DET.det_step _ _ _ _ _ hs h
    exact IH H0 H3

include DET in
theorem star2_final_not_forever_silent :
    ∀ s t1 s1 t2 s2,
    star (step L) (globalenv L) s t1 s1 → Nostep L s1 →
    star (step L) (globalenv L) s t2 s2 → forever_silent (step L) (globalenv L) s2 →
    False := by
  intro s t1 s1 t2 s2 H H0 H1 H2
  obtain ⟨t, P, _⟩ := star_step_triangle DET _ _ _ _ _ H1 H H0
  exact star_final_not_forever_silent DET _ _ _ P H0 H2

include DET in
theorem star_final_not_forever_reactive :
    ∀ s t s', star (step L) (globalenv L) s t s' →
    ∀ T, Nostep L s' → forever_reactive (step L) (globalenv L) s T → False := by
  intro s t s' H
  induction H with
  | star_refl s =>
    intro T H0 H1
    obtain ⟨s2, t, T', H2, hne, _, _⟩ := forever_reactive_inv' H1
    cases H2 with
    | star_refl => exact hne rfl
    | star_step hs _ _ => exact H0 _ _ hs
  | @star_step s1 t1 s2 t2 s3 t hs _ _ IHstar =>
    intro T H0 H1
    obtain ⟨s4, t3, T0, H3, hne, H5, _⟩ := forever_reactive_inv' H1
    cases H3 with
    | star_refl => exact hne rfl
    | @star_step _ t4 s5 t5 _ _ hs' hrest' ht' =>
      obtain ⟨rfl, rfl⟩ := DET.det_step _ _ _ _ _ hs hs'
      exact IHstar (t5 *** T0) H0 (star_forever_reactive _ _ _ _ _ hrest' H5)

include DET in
theorem star_forever_silent_inv :
    ∀ s t s', star (step L) (globalenv L) s t s' →
    forever_silent (step L) (globalenv L) s →
    t = E0 ∧ forever_silent (step L) (globalenv L) s' := by
  intro s t s' H
  induction H with
  | star_refl s => intro h; exact ⟨rfl, h⟩
  | star_step hs _ ht IH =>
    intro h
    subst ht
    obtain ⟨s2, h2, H3⟩ := forever_silent_inv' h
    obtain ⟨rfl, rfl⟩ := DET.det_step _ _ _ _ _ hs h2
    obtain ⟨A, B⟩ := IH H3
    exact ⟨by simp [A], B⟩

include DET in
theorem forever_silent_reactive_exclusive :
    ∀ s T,
    forever_silent (step L) (globalenv L) s → forever_reactive (step L) (globalenv L) s T →
    False := by
  intro s T H H0
  obtain ⟨s2, t, T', H1, H2, _, _⟩ := forever_reactive_inv' H0
  exact H2 (star_forever_silent_inv DET _ _ _ H1 H).1

include DET in
theorem forever_reactive_inv2 :
    ∀ s t1 s1, star (step L) (globalenv L) s t1 s1 →
    ∀ t2 s2 T1 T2,
    star (step L) (globalenv L) s t2 s2 →
    t1 ≠ E0 → t2 ≠ E0 →
    forever_reactive (step L) (globalenv L) s1 T1 →
    forever_reactive (step L) (globalenv L) s2 T2 →
    ∃ s', ∃ t, ∃ T1', ∃ T2',
    t ≠ E0 ∧
    forever_reactive (step L) (globalenv L) s' T1' ∧
    forever_reactive (step L) (globalenv L) s' T2' ∧
    t1 *** T1 = t *** T1' ∧
    t2 *** T2 = t *** T2' := by
  intro s t1 s1 H
  induction H with
  | star_refl s => intro _ _ _ _ _ h; exact (h rfl).elim
  | @star_step s1 t1 s2 t2 s3 t hs hrest ht IHstar =>
    intro t3 s4 T1 T2 H2 hne1 hne2 F1 F2
    cases H2 with
    | star_refl => exact (hne2 rfl).elim
    | @star_step _ t4 s5 t5 _ _ hs' hrest' ht' =>
      obtain ⟨rfl, rfl⟩ := DET.det_step _ _ _ _ _ hs hs'
      subst ht ht'
      cases t1 with
      /- inductive case -/
      | nil =>
        exact IHstar _ _ _ _ hrest' hne1 hne2 F1 F2
      /- base case -/
      | cons e t1 =>
        refine ⟨s2, e :: t1, t2 *** T1, t5 *** T2, List.cons_ne_nil _ _,
          star_forever_reactive _ _ _ _ _ hrest F1, star_forever_reactive _ _ _ _ _ hrest' F2,
          ?_, ?_⟩ <;> rw [Eappinf_assoc]

include DET in
theorem forever_reactive_determ' :
    ∀ s T1 T2,
    forever_reactive (step L) (globalenv L) s T1 →
    forever_reactive (step L) (globalenv L) s T2 →
    traceinf_sim' T1 T2 := by
  intro s T1 T2 H H0
  -- Lean: Rocq's `cofix` is the coinduction principle of the greatest fixed point.
  apply GreatestFixedPoint.coinduct
    (fun p => ∃ s, forever_reactive (step L) (globalenv L) s p.1 ∧
      forever_reactive (step L) (globalenv L) s p.2) _ (T1, T2) ⟨s, H, H0⟩
  rintro ⟨T1, T2⟩ ⟨s, H, H0⟩
  obtain ⟨s2, t, T, H1, H2, H3, rfl⟩ := forever_reactive_inv' H
  obtain ⟨s2', t', T', H1', H2', H3', rfl⟩ := forever_reactive_inv' H0
  obtain ⟨s', t'', T1', T2', A, B, C, D, E⟩ :=
    forever_reactive_inv2 DET _ _ _ H1 _ _ _ _ H1' H2 H2' H3 H3'
  exact ⟨t'', T1', T2', A, ⟨s', B, C⟩, D, E⟩

include DET in
theorem forever_reactive_determ :
    ∀ s T1 T2,
    forever_reactive (step L) (globalenv L) s T1 →
    forever_reactive (step L) (globalenv L) s T2 →
    traceinf_sim T1 T2 := by
  intro s T1 T2 H H0
  exact traceinf_sim'_sim _ _ (forever_reactive_determ' DET _ _ _ H H0)

include DET in
theorem star_forever_reactive_inv :
    ∀ s t s', star (step L) (globalenv L) s t s' →
    ∀ T, forever_reactive (step L) (globalenv L) s T →
    ∃ T', forever_reactive (step L) (globalenv L) s' T' ∧ T = t *** T' := by
  intro s t s' H
  induction H with
  | star_refl s => intro T h; exact ⟨T, h, rfl⟩
  | @star_step s1 t1 s2 t2 s3 t hs hrest ht IHstar =>
    intro T H2
    obtain ⟨s4, t3, T0, H3, hne, H5, rfl⟩ := forever_reactive_inv' H2
    cases H3 with
    | star_refl => exact (hne rfl).elim
    | @star_step _ t4 s5 t5 _ _ hs' hrest' ht' =>
      obtain ⟨rfl, rfl⟩ := DET.det_step _ _ _ _ _ hs hs'
      obtain ⟨T', A, B⟩ := IHstar _ (star_forever_reactive _ _ _ _ _ hrest' H5)
      refine ⟨T', A, ?_⟩
      subst ht ht'
      rw [Eappinf_assoc, B, Eappinf_assoc]

include DET in
theorem forever_silent_reactive_exclusive2 :
    ∀ s t s' T,
    star (step L) (globalenv L) s t s' → forever_silent (step L) (globalenv L) s' →
    forever_reactive (step L) (globalenv L) s T →
    False := by
  intro s t s' T H H0 H1
  obtain ⟨T', A, _⟩ := star_forever_reactive_inv DET _ _ _ H _ H1
  exact forever_silent_reactive_exclusive DET _ _ H0 A

/-! Determinism for program executions -/

def same_behaviors (beh1 beh2 : program_behavior) : Prop :=
  match beh1, beh2 with
  | Terminates t1 r1, Terminates t2 r2 => t1 = t2 ∧ r1 = r2
  | Diverges t1, Diverges t2 => t1 = t2
  | Reacts t1, Reacts t2 => traceinf_sim t1 t2
  | Goes_wrong t1, Goes_wrong t2 => t1 = t2
  | _, _ => False

include DET in
theorem state_behaves_deterministic :
    ∀ s beh1 beh2,
    state_behaves L s beh1 → state_behaves L s beh2 → same_behaviors beh1 beh2 := by
  have dfns := DET.det_final_nostep
  intro s beh1 beh2 BEH1 BEH2
  cases BEH1 with
  | state_terminates H H0 =>
    cases BEH2 with
    /- terminates, terminates -/
    | state_terminates H1 H2 =>
      obtain ⟨rfl, rfl⟩ := steps_deterministic DET _ _ _ _ _ H H1 (dfns _ _ H0) (dfns _ _ H2)
      exact ⟨rfl, DET.det_final_state _ _ _ H0 H2⟩
    /- terminates, diverges -/
    | state_diverges H1 H2 => exact star2_final_not_forever_silent DET _ _ _ _ _ H (dfns _ _ H0) H1 H2
    /- terminates, reacts -/
    | state_reacts H1 => exact star_final_not_forever_reactive DET _ _ _ H _ (dfns _ _ H0) H1
    /- terminates, goes_wrong -/
    | state_goes_wrong H1 H2 H3 => exact terminates_not_goes_wrong DET _ _ _ _ _ _ H H0 H1 H2 H3
  | state_diverges H H0 =>
    cases BEH2 with
    /- diverges, terminates -/
    | state_terminates H1 H2 => exact star2_final_not_forever_silent DET _ _ _ _ _ H1 (dfns _ _ H2) H H0
    /- diverges, diverges -/
    | state_diverges H1 H2 =>
      obtain ⟨t, ⟨P, EQ⟩ | ⟨P, EQ⟩⟩ := star_step_diamond DET _ _ _ H _ _ H1
      · obtain ⟨A, _⟩ := star_forever_silent_inv DET _ _ _ P H0
        subst EQ A; exact (E0_right _).symm
      · obtain ⟨A, _⟩ := star_forever_silent_inv DET _ _ _ P H2
        subst EQ A; exact E0_right _
    /- diverges, reacts -/
    | state_reacts H1 => exact forever_silent_reactive_exclusive2 DET _ _ _ _ H H0 H1
    /- diverges, goes wrong -/
    | state_goes_wrong H1 H2 _ => exact star2_final_not_forever_silent DET _ _ _ _ _ H1 H2 H H0
  | state_reacts H =>
    cases BEH2 with
    /- reacts, terminates -/
    | state_terminates H1 H2 => exact star_final_not_forever_reactive DET _ _ _ H1 _ (dfns _ _ H2) H
    /- reacts, diverges -/
    | state_diverges H1 H2 => exact forever_silent_reactive_exclusive2 DET _ _ _ _ H1 H2 H
    /- reacts, reacts -/
    | state_reacts H1 => exact forever_reactive_determ DET _ _ _ H H1
    /- reacts, goes wrong -/
    | state_goes_wrong H1 H2 _ => exact star_final_not_forever_reactive DET _ _ _ H1 _ H2 H
  | state_goes_wrong H H0 H1 =>
    cases BEH2 with
    /- goes wrong, terminate -/
    | state_terminates H2 H3 => exact terminates_not_goes_wrong DET _ _ _ _ _ _ H2 H3 H H0 H1
    /- goes wrong, diverges -/
    | state_diverges H2 H3 => exact star2_final_not_forever_silent DET _ _ _ _ _ H H0 H2 H3
    /- goes wrong, reacts -/
    | state_reacts H2 => exact star_final_not_forever_reactive DET _ _ _ H _ H0 H2
    /- goes wrong, goes wrong -/
    | state_goes_wrong H2 H3 _ => exact (steps_deterministic DET _ _ _ _ _ H H2 H0 H3).1

include DET in
theorem program_behaves_deterministic :
    ∀ beh1 beh2,
    program_behaves L beh1 → program_behaves L beh2 →
    same_behaviors beh1 beh2 := by
  intro beh1 beh2 BEH1 BEH2
  cases BEH1 with
  | program_runs H H0 =>
    cases BEH2 with
    /- both initial states defined -/
    | program_runs H1 H2 =>
      obtain rfl := DET.det_initial_state _ _ H H1
      exact state_behaves_deterministic DET _ _ _ H0 H2
    /- one initial state defined, the other undefined -/
    | program_goes_initially_wrong H1 => exact (H1 _ H).elim
  | program_goes_initially_wrong H =>
    cases BEH2 with
    | program_runs H0 _ => exact (H _ H0).elim
    /- both initial states undefined -/
    | program_goes_initially_wrong _ => rfl

end DETERM_SEM

/-! # Integrating an external world in a semantics. -/

/-! Given a transition semantics, we can build another semantics that
  integrates an external world in its state and allows only world-possible
  transitions. -/

section WORLD_SEM

variable (L : semantics)

variable (initial_world : world)

-- Rocq: Notation "s #1" := (fst s) (at level 9, format "s '#1'") : pair_scope.

-- Rocq: Notation "s #2" := (snd s) (at level 9, format "s '#2'") : pair_scope.

-- Rocq: Local Open Scope pair_scope.

def world_sem : semantics := @Semantics_gen
  (state L × world)
  (genvtype L)
  (fun ge s t s' => step L ge s.1 t s'.1 ∧ possible_trace s.2 t s'.2)
  (fun s => initial_state L s.1 ∧ s.2 = initial_world)
  (fun s r => final_state L s.1 r)
  (globalenv L)
  (symbolenv L)

/-! If the original semantics is determinate, the world-aware semantics is deterministic. -/

variable (D : determinate L)

include D in
theorem world_sem_deterministic : sem_deterministic (world_sem L initial_world) := by
  constructor
  /- steps -/
  · intro s0 t1 s1 t2 s2 H H0
    obtain ⟨H, H'⟩ := H
    obtain ⟨H0, H0'⟩ := H0
    obtain ⟨A, B⟩ := D.sd_determ _ _ _ _ _ H H0
    obtain ⟨rfl, EQ2⟩ := match_possible_traces _ _ _ _ _ _ A H' H0'
    have := B rfl
    obtain ⟨s1a, s1b⟩ := s1
    obtain ⟨s2a, s2b⟩ := s2
    simp only at this EQ2
    subst this EQ2
    exact ⟨rfl, rfl⟩
  /- initial states -/
  · intro s1 s2 H H0
    obtain ⟨H, H'⟩ := H
    obtain ⟨H0, H0'⟩ := H0
    obtain ⟨s1a, s1b⟩ := s1
    obtain ⟨s2a, s2b⟩ := s2
    have e := D.sd_initial_determ _ _ H H0
    simp only at H' H0' e
    subst H' H0' e
    rfl
  /- final states -/
  · intro s r1 r2 H H0
    exact D.sd_final_determ _ _ _ H H0
  /- final no step -/
  · intro s r H t s' H0
    exact D.sd_final_nostep _ _ H _ _ H0.1

end WORLD_SEM

end CompCert.Determinism

/-! Lean-only: the default world needed by the executable driver's `partial def`s. -/

namespace CompCert.Determinism.world
/-- Lean: the world in which every external interaction is stuck (the former `World.stuck`; also
the witness that `world` is inhabited, needed by `partial def`s building worlds). -/
private def stuck : world :=
  World (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)

-- Lean: kept, used outside this file: the `partial def mkWorld` of lean/exec/Interp.lean needs it.
instance : Inhabited world := ⟨stuck⟩

end CompCert.Determinism.world

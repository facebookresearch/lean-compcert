/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.backend.Debugvar
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 backend/Debugvarproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Debugvarproof

/-! Correctness proof for the `Debugvar` pass. -/

-- Rocq: Require Import Axioms Coqlib Maps Iteration Errors.
-- Rocq: Require Import Integers Floats AST Linking.
-- Rocq: Require Import Values Memory Events Globalenvs Smallstep.
-- Rocq: Require Import Machregs Locations Conventions Op Linear.
-- Rocq: Require Import Debugvar.
open CompCert.Coqlib CompCert.Maps CompCert.Iteration CompCert.Errors CompCert.Integers
  CompCert.Floats CompCert.AST CompCert.Linking CompCert.Values CompCert.Events CompCert.Globalenvs
  CompCert.Smallstep CompCert.Machregs CompCert.Locations CompCert.Conventions CompCert.Op
  CompCert.Linear CompCert.Debugvar

/-! # Relational characterization of the transformation -/

def match_prog (p tp : Linear.program) :=
  Linking.match_program (fun _ f tf => Debugvar.transf_fundef f = .OK tf) Eq p tp

theorem transf_program_match :
    ∀ p tp, Debugvar.transf_program p = .OK tp → match_prog p tp := by
  intro p tp h
  exact Linking.match_transform_partial_program Debugvar.transf_fundef p tp h

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfPartialLink` (no declaration in
-- Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the instance is declared.
private instance TransfDebugvarLink : Linking.TransfLink match_prog :=
  Linking.TransfPartialLink Debugvar.transf_function

inductive match_code : code → code → Prop where
  | match_code_nil :
      match_code [] []
  | match_code_cons {i before after c c'} :
      match_code c c' →
      match_code (i :: c) (i :: add_delta_ranges before after c')

-- Lean: `eq_debuginfo` (a Rocq decision procedure) decides the equality, as the boolean `decide`
-- of the instance.
private theorem debugInfoEq_iff (a b : debuginfo) : (eq_debuginfo a b).decide = true ↔ a = b :=
  ⟨@of_decide_eq_true _ (eq_debuginfo a b), @decide_eq_true _ (eq_debuginfo a b)⟩

theorem diff_same :
    ∀ s, Debugvar.diff s s = [] := by
  intro s
  induction s with
  | nil => exact Debugvar.diff.eq_1 []
  | cons entry state ih =>
      rcases entry with ⟨var, info⟩
      rw [Debugvar.diff.eq_2, Debugvar.diff.diff2.eq_2]
      simp [(debugInfoEq_iff _ _).mpr rfl, ih]

theorem delta_state_same :
    ∀ s, delta_state s s = ([], []) := by
  intro s
  cases s with
  | none => rfl
  | some state => simp [delta_state, diff_same]

theorem transf_code_match :
    ∀ lm c before, match_code c (transf_code lm before c) := by
  intro lm c before
  cases c with
  | nil => exact .match_code_nil
  | cons instr code =>
      cases instr <;>
        try { exact .match_code_cons (transf_code_match lm code _) }
      case Lgoto label₁ =>
        cases code with
        | nil => exact .match_code_cons .match_code_nil
        | cons next tail =>
            cases next <;>
              try { exact .match_code_cons (transf_code_match lm (_ :: tail) _) }
            case Llabel label₂ =>
              let after := get_label label₂ lm
              have htail := transf_code_match lm tail after
              have hsecond : match_code (.Llabel label₂ :: tail)
                  (.Llabel label₂ :: add_delta_ranges before after
                    (transf_code lm after tail)) := .match_code_cons htail
              simpa [transf_code, add_delta_ranges, delta_state_same] using
                (match_code.match_code_cons (before := before) (after := before) hsecond)
termination_by _ c => c.length

inductive match_function : Linear.function → Linear.function → Prop where
  | match_function_intro {f c} :
      match_code f.fn_code c →
      match_function f { fn_sig := f.fn_sig, fn_stacksize := f.fn_stacksize, fn_code := c }

theorem transf_function_match :
    ∀ f tf, Debugvar.transf_function f = .OK tf → match_function f tf := by
  intro f tf h
  unfold Debugvar.transf_function at h
  cases ha : ana_function f with
  | none => simp [ha] at h
  | some labels =>
      simp [ha] at h
      subst tf
      exact .match_function_intro (transf_code_match labels f.fn_code (some top))

-- Lean: `find_label` skips the debug annotations (Rocq: inline in `find_label_add_delta_ranges`).
private theorem find_label_fold_start (lbl : label) (c : code) (born : avail) :
    find_label lbl (born.foldr add_start_range c) = find_label lbl c := by
  induction born with
  | nil => rfl
  | cons entry born ih =>
      simp only [List.foldr_cons, add_start_range, find_label, is_label,
        Bool.false_eq_true, if_false]
      exact ih

private theorem find_label_fold_end (lbl : label) (c : code) (killed : avail) :
    find_label lbl (killed.foldr add_end_range c) = find_label lbl c := by
  induction killed with
  | nil => rfl
  | cons entry killed ih =>
      simp only [List.foldr_cons, add_end_range, find_label, is_label,
        Bool.false_eq_true, if_false]
      exact ih

theorem find_label_add_delta_ranges :
    ∀ lbl c before after, find_label lbl (add_delta_ranges before after c) = find_label lbl c := by
  intro lbl c before after
  unfold add_delta_ranges
  cases hdelta : delta_state before after with
  | mk killed born =>
      rw [find_label_fold_end, find_label_fold_start]

theorem find_label_match_rec :
    ∀ lbl c' c tc,
    match_code c tc →
    find_label lbl c = some c' →
    ∃ before after tc', find_label lbl tc = some (add_delta_ranges before after tc') ∧ match_code c' tc' := by
  intro lbl c' c tc hmatch hfind
  induction hmatch with
  | match_code_nil => simp [find_label] at hfind
  | @match_code_cons instr before after code targetCode htail ih =>
      simp only [find_label] at hfind ⊢
      split at hfind <;> rename_i his
      · cases hfind
        exact ⟨before, after, targetCode, by simp [his], htail⟩
      · have hfalse : is_label lbl instr = false := Bool.eq_false_iff.mpr his
        simp only [hfalse, Bool.false_eq_true, if_false, find_label_add_delta_ranges]
        exact ih hfind

theorem find_label_match :
    ∀ f tf lbl c,
    match_function f tf →
    find_label lbl f.fn_code = some c →
    ∃ before after tc, find_label lbl tf.fn_code = some (add_delta_ranges before after tc) ∧ match_code c tc := by
  intro f tf lbl c hfn hfind
  cases hfn with
  | match_function_intro hcode => exact find_label_match_rec lbl c _ _ hcode hfind

/-! # Properties of availability sets -/

/-! These properties are not used in the semantic preservation proof,
    but establish some confidence in the availability analysis. -/

-- Lean: `extlia` after unfolding `AST.ident` (= `positive`).
local macro "ident_lia" : tactic => `(tactic| ((try simp only [AST.ident] at *) <;> extlia))

def avail_above (v : AST.ident) (s : avail) : Prop :=
  ∀ v' i', (v', i') ∈ s → Plt v v'

inductive wf_avail : avail → Prop where
  | wf_avail_nil :
      wf_avail []
  | wf_avail_cons {v i s} :
     avail_above v s →
     wf_avail s →
     wf_avail ((v, i) :: s)

theorem set_state_1 :
    ∀ v i s, (v, i) ∈ set_state v i s := by
  intro v i s
  induction s with
  | nil => simp [set_state]
  | cons e s ih =>
      obtain ⟨v', i'⟩ := e
      cases hc : compare v v' <;> simp [set_state, hc, ih]

theorem set_state_2 :
    ∀ v i v' i' s,
    v' ≠ v → (v', i') ∈ s → (v', i') ∈ set_state v i s := by
  intro v i v' i' s hne hin
  induction s with
  | nil => simp at hin
  | cons e s ih =>
      obtain ⟨v1, i1⟩ := e
      cases hc : compare v v1 <;> simp only [set_state, hc, List.mem_cons] at hin ⊢
      · exact .inr hin
      · have : v = v1 := Nat.compare_eq_eq.mp hc
        subst this
        rcases hin with h | h
        · cases h; exact absurd rfl hne
        · exact .inr h
      · rcases hin with h | h
        · exact .inl h
        · exact .inr (ih h)

theorem set_state_3 :
    ∀ v i v' i' s,
    wf_avail s →
    (v', i') ∈ set_state v i s →
    (v' = v ∧ i' = i) ∨ (v' ≠ v ∧ (v', i') ∈ s) := by
  intro v i v' i' s hwf
  induction hwf with
  | wf_avail_nil =>
      intro h; simp [set_state] at h; exact .inl h
  | @wf_avail_cons v0 i0 s habove hwf ih =>
      intro h
      cases hc : compare v v0 <;> simp only [set_state, hc, List.mem_cons] at h
      · have hlt : v < v0 := Nat.compare_eq_lt.mp hc
        rcases h with h | h | h
        · cases h; exact .inl ⟨rfl, rfl⟩
        · cases h; exact .inr ⟨by ident_lia, by simp⟩
        · have := habove _ _ h
          exact .inr ⟨by ident_lia, by simp [h]⟩
      · have : v = v0 := Nat.compare_eq_eq.mp hc
        subst this
        rcases h with h | h
        · cases h; exact .inl ⟨rfl, rfl⟩
        · have := habove _ _ h
          exact .inr ⟨by ident_lia, by simp [h]⟩
      · have hgt : v0 < v := Nat.compare_eq_gt.mp hc
        rcases h with h | h
        · cases h; exact .inr ⟨by ident_lia, by simp⟩
        · rcases ih h with h' | ⟨h1, h2⟩
          · exact .inl h'
          · exact .inr ⟨h1, by simp [h2]⟩

theorem wf_set_state :
    ∀ v i s, wf_avail s → wf_avail (set_state v i s) := by
  intro v i s hwf
  induction hwf with
  | wf_avail_nil =>
      exact .wf_avail_cons (by intro _ _ h; simp at h) .wf_avail_nil
  | @wf_avail_cons v0 i0 s habove hwf ih =>
      cases hc : compare v v0 <;> simp only [set_state, hc]
      · have hlt : v < v0 := Nat.compare_eq_lt.mp hc
        refine .wf_avail_cons ?_ (.wf_avail_cons habove hwf)
        intro v' i' h
        rcases List.mem_cons.mp h with h | h
        · cases h; exact hlt
        · have := habove _ _ h; ident_lia
      · have : v = v0 := Nat.compare_eq_eq.mp hc
        subst this
        exact .wf_avail_cons habove hwf
      · have hgt : v0 < v := Nat.compare_eq_gt.mp hc
        refine .wf_avail_cons ?_ ih
        intro v' i' h
        rcases set_state_3 v i v' i' s hwf h with ⟨h1, _⟩ | ⟨_, h2⟩
        · subst h1; exact hgt
        · exact habove _ _ h2

theorem remove_state_1 :
    ∀ v i s, wf_avail s → (v, i) ∉ remove_state v s := by
  intro v i s hwf
  induction hwf with
  | wf_avail_nil => simp [remove_state]
  | @wf_avail_cons v0 i0 s habove hwf ih =>
      intro h
      cases hc : compare v v0 <;> simp only [remove_state, hc, List.mem_cons] at h
      · have hlt : v < v0 := Nat.compare_eq_lt.mp hc
        rcases h with h | h
        · cases h; ident_lia
        · have := habove _ _ h; ident_lia
      · have : v = v0 := Nat.compare_eq_eq.mp hc
        subst this
        have := habove _ _ h; ident_lia
      · have hgt : v0 < v := Nat.compare_eq_gt.mp hc
        rcases h with h | h
        · cases h; ident_lia
        · exact ih h

theorem remove_state_2 :
    ∀ v v' i' s, v' ≠ v → (v', i') ∈ s → (v', i') ∈ remove_state v s := by
  intro v v' i' s hne hin
  induction s with
  | nil => simp at hin
  | cons e s ih =>
      obtain ⟨v1, i1⟩ := e
      cases hc : compare v v1 <;> simp only [remove_state, hc, List.mem_cons] at hin ⊢
      · exact hin
      · have : v = v1 := Nat.compare_eq_eq.mp hc
        subst this
        rcases hin with h | h
        · cases h; exact absurd rfl hne
        · exact h
      · rcases hin with h | h
        · exact .inl h
        · exact .inr (ih h)

theorem remove_state_3 :
    ∀ v v' i' s, wf_avail s → (v', i') ∈ remove_state v s → v' ≠ v ∧ (v', i') ∈ s := by
  intro v v' i' s hwf
  induction hwf with
  | wf_avail_nil => intro h; simp [remove_state] at h
  | @wf_avail_cons v0 i0 s habove hwf ih =>
      intro h
      cases hc : compare v v0 <;> simp only [remove_state, hc, List.mem_cons] at h
      · have hlt : v < v0 := Nat.compare_eq_lt.mp hc
        rcases h with h | h
        · cases h; exact ⟨by ident_lia, by simp⟩
        · have := habove _ _ h
          exact ⟨by ident_lia, by simp [h]⟩
      · have : v = v0 := Nat.compare_eq_eq.mp hc
        subst this
        have := habove _ _ h
        exact ⟨by ident_lia, by simp [h]⟩
      · have hgt : v0 < v := Nat.compare_eq_gt.mp hc
        rcases h with h | h
        · cases h; exact ⟨by ident_lia, by simp⟩
        · obtain ⟨h1, h2⟩ := ih h
          exact ⟨h1, by simp [h2]⟩

theorem wf_remove_state :
    ∀ v s, wf_avail s → wf_avail (remove_state v s) := by
  intro v s hwf
  induction hwf with
  | wf_avail_nil => exact .wf_avail_nil
  | @wf_avail_cons v0 i0 s habove hwf ih =>
      cases hc : compare v v0 <;> simp only [remove_state, hc]
      · exact .wf_avail_cons habove hwf
      · exact hwf
      · refine .wf_avail_cons ?_ ih
        intro v' i' h
        exact habove _ _ (remove_state_3 v v' i' s hwf h).2

theorem wf_filter :
    ∀ pred s, wf_avail s → wf_avail (List.filter pred s) := by
  intro pred s hwf
  induction hwf with
  | wf_avail_nil => exact .wf_avail_nil
  | @wf_avail_cons v0 i0 s habove hwf ih =>
      simp only [List.filter_cons]
      split
      · refine .wf_avail_cons ?_ ih
        intro v' i' h
        exact habove _ _ (List.mem_filter.mp h).1
      · exact ih


-- Lean: `join_2` without the well-formedness premises, by induction on `join`.
private theorem join_sound :
    ∀ v i s1 s2, (v, i) ∈ join s1 s2 → (v, i) ∈ s1 ∧ (v, i) ∈ s2 := by
  intro v i s1
  induction s1 with
  | nil => intro s2 h; simp [join] at h
  | cons e s1 ih =>
      obtain ⟨v1, i1⟩ := e
      intro s2 h
      rw [join.eq_2] at h
      suffices H : ∀ t, t ⊆ s2 → (v, i) ∈ join.join2 (v1, i1) v1 i1 s1 t →
          (v, i) ∈ (v1, i1) :: s1 ∧ (v, i) ∈ s2 from H s2 (fun _ h => h) h
      intro t
      induction t with
      | nil => intro _ h; simp [join.join2] at h
      | cons e2 t ih2 =>
          obtain ⟨v2, i2⟩ := e2
          intro hsub h
          rw [join.join2.eq_2] at h
          cases hc : compare v1 v2 <;> simp only [hc] at h
          · have := ih _ h
            exact ⟨List.mem_cons_of_mem _ this.1, hsub this.2⟩
          · split at h
            · rename_i heq
              rcases List.mem_cons.mp h with h | h
              · cases h
                have h12 : i = i2 := (debugInfoEq_iff _ _).mp heq
                have hv : v = v2 := Nat.compare_eq_eq.mp hc
                subst h12 hv
                exact ⟨by simp, hsub (by simp)⟩
              · have := ih t h
                exact ⟨List.mem_cons_of_mem _ this.1, hsub (List.mem_cons_of_mem _ this.2)⟩
            · have := ih t h
              exact ⟨List.mem_cons_of_mem _ this.1, hsub (List.mem_cons_of_mem _ this.2)⟩
          · exact ih2 (fun _ hm => hsub (List.mem_cons_of_mem _ hm)) h

theorem join_1 :
    ∀ v i s1, wf_avail s1 → ∀ s2, wf_avail s2 →
    (v, i) ∈ s1 → (v, i) ∈ s2 → (v, i) ∈ join s1 s2 := by
  intro v i s1 hwf1
  induction hwf1 with
  | wf_avail_nil => intro _ _ h; simp at h
  | @wf_avail_cons v1 i1 s1 habove hwf1 ih =>
      intro s2 hwf2 I1 I2
      rw [join.eq_2]
      suffices H : ∀ t, wf_avail t → (v, i) ∈ t → (v, i) ∈ join.join2 (v1, i1) v1 i1 s1 t from
        H s2 hwf2 I2
      intro t hwft
      induction hwft with
      | wf_avail_nil => intro h; simp at h
      | @wf_avail_cons v2 i2 t habove2 hwft ih2 =>
          intro It
          rw [join.join2.eq_2]
          cases hc : compare v1 v2 <;> simp only
          · have hlt : v1 < v2 := Nat.compare_eq_lt.mp hc
            rcases List.mem_cons.mp I1 with h | h
            · cases h
              rcases List.mem_cons.mp It with h' | h'
              · cases h'; ident_lia
              · have := habove2 _ _ h'; ident_lia
            · exact ih _ (.wf_avail_cons habove2 hwft) h It
          · have hv : v1 = v2 := Nat.compare_eq_eq.mp hc
            subst hv
            rcases List.mem_cons.mp I1 with h | h
            · cases h
              rcases List.mem_cons.mp It with h' | h'
              · cases h'
                simp [(debugInfoEq_iff _ _).mpr rfl]
              · have := habove2 _ _ h'; ident_lia
            · have := habove _ _ h
              rcases List.mem_cons.mp It with h' | h'
              · cases h'; ident_lia
              · split
                · exact List.mem_cons_of_mem _ (ih t hwft h h')
                · exact ih t hwft h h'
          · have hgt : v2 < v1 := Nat.compare_eq_gt.mp hc
            apply ih2
            rcases List.mem_cons.mp It with h' | h'
            · cases h'
              rcases List.mem_cons.mp I1 with h | h
              · cases h; ident_lia
              · have := habove _ _ h; ident_lia
            · exact h'

theorem join_2 :
    ∀ v i s1, wf_avail s1 → ∀ s2, wf_avail s2 →
    (v, i) ∈ join s1 s2 → (v, i) ∈ s1 ∧ (v, i) ∈ s2 := by
  intro v i s1 _ s2 _ h
  exact join_sound v i s1 s2 h

theorem wf_join :
    ∀ s1, wf_avail s1 → ∀ s2, wf_avail s2 → wf_avail (join s1 s2) := by
  intro s1 hwf1
  induction hwf1 with
  | wf_avail_nil => intro _ _; simp [join]; exact .wf_avail_nil
  | @wf_avail_cons v1 i1 s1 habove hwf1 ih =>
      intro s2 hwf2
      rw [join.eq_2]
      suffices H : ∀ t, wf_avail t → wf_avail (join.join2 (v1, i1) v1 i1 s1 t) from H s2 hwf2
      intro t hwft
      induction hwft with
      | wf_avail_nil => simp [join.join2]; exact .wf_avail_nil
      | @wf_avail_cons v2 i2 t habove2 hwft ih2 =>
          rw [join.join2.eq_2]
          cases hc : compare v1 v2 <;> simp only
          · exact ih _ (.wf_avail_cons habove2 hwft)
          · split
            · refine .wf_avail_cons ?_ (ih t hwft)
              intro v' i' h
              exact habove _ _ (join_sound v' i' s1 t h).1
            · exact ih t hwft
          · exact ih2


/-! # Semantic preservation -/

section PRESERVATION

variable {prog : Linear.program}
variable {tprog : Linear.program}
variable (TRANSF : match_prog prog tprog)

local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

-- Lean: the port's semantics take the external-call specification `S`.
variable (S : ExtSpec)

include TRANSF in
theorem symbols_preserved :
    ∀ (s : AST.ident), Genv.find_symbol tge s = Genv.find_symbol ge s :=
  Globalenvs.Genv.find_symbol_match TRANSF

include TRANSF in
theorem senv_preserved :
    Globalenvs.Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Globalenvs.Genv.senv_match TRANSF

include TRANSF in
private theorem senv_preserved_eq :
    Genv.to_senv tge = Genv.to_senv ge :=
  SenvEq.senv_eq_of_equiv (senv_preserved TRANSF) (Genv.globalenvs_match TRANSF).mge_next

include TRANSF in
theorem functions_translated :
    ∀ (v : Values.val) (f : Linear.fundef),
    Genv.find_funct ge v = some f →
    ∃ tf,
    Genv.find_funct tge v = some tf ∧ Debugvar.transf_fundef f = .OK tf :=
  Globalenvs.Genv.find_funct_transf_partial TRANSF

include TRANSF in
theorem function_ptr_translated :
    ∀ (b : Values.block) (f : Linear.fundef),
    Genv.find_funct_ptr ge b = some f →
    ∃ tf,
    Genv.find_funct_ptr tge b = some tf ∧ Debugvar.transf_fundef f = .OK tf :=
  Globalenvs.Genv.find_funct_ptr_transf_partial TRANSF

theorem sig_preserved :
    ∀ f tf,
    Debugvar.transf_fundef f = .OK tf →
    Linear.funsig tf = Linear.funsig f := by
  intro f tf h
  cases f with
  | External ef => simp [Debugvar.transf_fundef, AST.transf_partial_fundef] at h ⊢; cases h; rfl
  | Internal fn =>
      simp only [Debugvar.transf_fundef, AST.transf_partial_fundef, Errors.res.map, Errors.bind] at h
      cases ht : Debugvar.transf_function fn with
      | Error msg => simp [ht] at h
      | OK target =>
          simp [ht] at h
          subst tf
          have hm := transf_function_match _ _ ht
          cases hm
          rfl

include TRANSF in
theorem find_function_translated :
    ∀ ros ls f,
    find_function ge ros ls = some f →
    ∃ tf,
    find_function tge ros ls = some tf ∧ Debugvar.transf_fundef f = .OK tf := by
  intro ros ls f hfind
  cases ros with
  | inl reg => exact functions_translated TRANSF _ _ hfind
  | inr id =>
      simp only [find_function] at hfind ⊢
      rw [symbols_preserved TRANSF id]
      cases hs : Genv.find_symbol ge id with
      | none => simp [hs] at hfind
      | some block =>
          simp only [hs, Option.bind_some] at hfind ⊢
          exact function_ptr_translated TRANSF _ _ hfind

/-! Evaluation of the debug annotations introduced by the transformation. -/

theorem can_eval_safe_arg :
    ∀ (rs : locset) sp m (a : AST.builtin_arg Locations.loc),
    safe_builtin_arg a → ∃ v, Events.eval_builtin_arg (tge : Senv.t) rs sp m a v := by
  intro rs sp m a hsafe
  induction a with
  | BA loc => exact ⟨rs loc, .eval_BA loc⟩
  | BA_int n => exact ⟨.Vint n, .eval_BA_int n⟩
  | BA_long n => exact ⟨.Vlong n, .eval_BA_long n⟩
  | BA_float n => exact ⟨.Vfloat n, .eval_BA_float n⟩
  | BA_single n => exact ⟨.Vsingle n, .eval_BA_single n⟩
  | BA_loadstack | BA_addrstack | BA_loadglobal | BA_addrglobal | BA_addptr =>
      simp [safe_builtin_arg] at hsafe
  | BA_splitlong hi lo ihhi ihlo =>
      simp only [safe_builtin_arg] at hsafe
      obtain ⟨vhi, hevalHi⟩ := ihhi hsafe.1
      obtain ⟨vlo, hevalLo⟩ := ihlo hsafe.2
      exact ⟨Values.Val.longofwords vhi vlo,
        .eval_BA_splitlong hi lo vhi vlo hevalHi hevalLo⟩

-- Lean: one step over a start / end annotation (Rocq: inline in `eval_add_delta_ranges`).
private theorem debug_start_step
    {stack : List stackframe} {fn : Linear.function} {sp : Values.val} {locs : locset} {mem : Mem.mem}
    (entry : AST.ident × debuginfo) (code : code) :
    Linear.step S tge
      (.State stack fn sp (add_start_range entry code) locs mem)
      Events.E0 (.State stack fn sp code locs mem) := by
  rcases entry with ⟨var, ⟨arg, hsafe⟩⟩
  obtain ⟨value, heval⟩ := can_eval_safe_arg locs sp mem arg hsafe
  apply step.exec_Lbuiltin
  · exact .list_forall2_cons arg [] value [] heval .list_forall2_nil
  · exact Events.extcall_debug_sem.extcall_debug_sem_intro [value] mem
  · rfl

private theorem debug_end_step
    {stack : List stackframe} {fn : Linear.function} {sp : Values.val} {locs : locset} {mem : Mem.mem}
    (entry : AST.ident × debuginfo) (code : code) :
    Linear.step S tge
      (.State stack fn sp (add_end_range entry code) locs mem)
      Events.E0 (.State stack fn sp code locs mem) := by
  rcases entry with ⟨var, info⟩
  apply step.exec_Lbuiltin
  · exact .list_forall2_nil
  · exact Events.extcall_debug_sem.extcall_debug_sem_intro [] mem
  · rfl

theorem eval_add_delta_ranges :
    ∀ s f sp c rs m before after,
    Smallstep.star (Linear.step S) tge (.State s f sp (add_delta_ranges before after c) rs m)
               Events.E0 (.State s f sp c rs m) := by
  intro s f sp c rs m before after
  have hstart : ∀ (born : avail),
      Smallstep.star (Linear.step S) tge (.State s f sp (born.foldr add_start_range c) rs m)
        Events.E0 (.State s f sp c rs m) := by
    intro born
    induction born with
    | nil => exact Smallstep.star_refl _
    | cons entry born ih =>
        exact Smallstep.star_step (debug_start_step S entry _) ih rfl
  have hend : ∀ (killed : avail) (c' : code),
      Smallstep.star (Linear.step S) tge (.State s f sp (killed.foldr add_end_range c') rs m)
        Events.E0 (.State s f sp c' rs m) := by
    intro killed c'
    induction killed with
    | nil => exact Smallstep.star_refl _
    | cons entry killed ih =>
        exact Smallstep.star_step (debug_end_step S entry _) ih rfl
  unfold add_delta_ranges
  cases hdelta : delta_state before after with
  | mk killed born =>
      exact Smallstep.star_trans _ _ _ _ (hend killed _) _ _ _ (hstart born) rfl

/-! Matching between program states. -/

inductive match_stackframes : Linear.stackframe → Linear.stackframe → Prop where
  | match_stackframe_intro {f sp rs c tf tc before after} :
      match_function f tf →
      match_code c tc →
      match_stackframes
        ⟨f, sp, rs, c⟩
        ⟨tf, sp, rs, add_delta_ranges before after tc⟩

inductive match_states : Linear.state → Linear.state → Prop where
  | match_states_instr {s f sp c rs m tf ts tc}
        (STACKS : list_forall2 match_stackframes s ts)
        (TRF : match_function f tf)
        (TRC : match_code c tc) :
      match_states (.State s f sp c rs m)
                   (.State ts tf sp tc rs m)
  | match_states_call {s f rs m tf ts} :
      list_forall2 match_stackframes s ts →
      Debugvar.transf_fundef f = .OK tf →
      match_states (.Callstate s f rs m)
                   (.Callstate ts tf rs m)
  | match_states_return {s rs m ts} :
      list_forall2 match_stackframes s ts →
      match_states (.Returnstate s rs m)
                   (.Returnstate ts rs m)

theorem parent_locset_match :
    ∀ s ts,
    list_forall2 match_stackframes s ts →
    parent_locset ts = parent_locset s := by
  intro s ts h
  cases h with
  | list_forall2_nil => rfl
  | list_forall2_cons _ _ _ _ hframe _ => cases hframe; rfl

/-! The simulation diagram. -/

set_option maxHeartbeats 1000000 in
include TRANSF in
theorem transf_step_correct :
    ∀ s1 t s2, Linear.step S ge s1 t s2 →
    ∀ ts1 (_MS : match_states s1 ts1),
    ∃ ts2, Smallstep.plus (Linear.step S) tge ts1 t ts2 ∧ match_states s2 ts2 := by
  intro s1 t s2 hstep ts1 MS
  cases hstep with
  | exec_Lgetstack stack fn sp slot ofs ty dst code locs mem locs' hlocs =>
      cases MS with
      | @match_states_instr sourceStack sourceFn sourceSp sourceCode sourceLocs sourceMem targetFn targetStack
          targetCode0 hstacks hfn hcode =>
          cases hcode with
          | @match_code_cons instr before after sourceCode targetCode htail =>
              refine ⟨_, ?_, .match_states_instr hstacks hfn htail⟩
              have hs : Linear.step S tge
                  (.State targetStack targetFn sp
                    (.Lgetstack slot ofs ty dst :: add_delta_ranges before after targetCode)
                    locs mem) Events.E0
                  (.State targetStack targetFn sp
                    (add_delta_ranges before after targetCode) locs' mem) := by
                apply step.exec_Lgetstack
                exact hlocs
              exact Smallstep.plus_left hs
                (eval_add_delta_ranges S _ _ _ targetCode _ _ before after) (Events.E0_right _).symm
  | exec_Lsetstack stack fn sp src slot ofs ty code locs mem locs' hlocs =>
      cases MS with
      | @match_states_instr sourceStack sourceFn sourceSp sourceCode sourceLocs sourceMem targetFn targetStack
          targetCode0 hstacks hfn hcode =>
          cases hcode with
          | @match_code_cons instr before after sourceCode targetCode htail =>
              refine ⟨_, ?_, .match_states_instr hstacks hfn htail⟩
              have hs : Linear.step S tge
                  (.State targetStack targetFn sp
                    (.Lsetstack src slot ofs ty :: add_delta_ranges before after targetCode)
                    locs mem) Events.E0
                  (.State targetStack targetFn sp
                    (add_delta_ranges before after targetCode) locs' mem) := by
                apply step.exec_Lsetstack
                exact hlocs
              exact Smallstep.plus_left hs
                (eval_add_delta_ranges S _ _ _ targetCode _ _ before after) (Events.E0_right _).symm
  | exec_Lop stack fn sp op args result code locs mem value locs' heval hlocs =>
      cases MS with
      | @match_states_instr sourceStack sourceFn sourceSp sourceCode sourceLocs sourceMem targetFn targetStack
          targetCode0 hstacks hfn hcode =>
          cases hcode with
          | @match_code_cons instr before after sourceCode1 targetCode htail =>
              have hteval : Op.eval_operation tge sp op
                  (Linear.reglist locs args) mem = some value := by
                rw [Op.eval_operation_preserved (symbols_preserved TRANSF)]
                exact heval
              refine ⟨_, ?_, .match_states_instr hstacks hfn htail⟩
              exact Smallstep.plus_left (.exec_Lop _ _ _ _ _ _ _ _ _ _ _ hteval hlocs)
                (eval_add_delta_ranges S _ _ _ _ _ _ _ _) rfl
  | exec_Lload stack fn sp chunk addr args dst code locs mem address value locs'
      heval hload hlocs =>
      cases MS with
      | match_states_instr hstacks hfn hcode =>
          cases hcode with
          | match_code_cons htail =>
              have hteval : Op.eval_addressing tge sp addr
                  (Linear.reglist locs args) = some address := by
                rw [Op.eval_addressing_preserved (symbols_preserved TRANSF)]
                exact heval
              refine ⟨_, ?_, .match_states_instr hstacks hfn htail⟩
              exact Smallstep.plus_left (.exec_Lload _ _ _ _ _ _ _ _ _ _ _ _ _
                hteval hload hlocs) (eval_add_delta_ranges S _ _ _ _ _ _ _ _) rfl
  | exec_Lstore stack fn sp chunk addr args src code locs mem mem' address locs'
      heval hstore hlocs =>
      cases MS with
      | @match_states_instr sourceStack sourceFn sourceSp sourceCode sourceLocs sourceMem targetFn targetStack
          targetCode0 hstacks hfn hcode =>
          cases hcode with
          | @match_code_cons instr before after sourceCode1 targetCode htail =>
              have hteval : Op.eval_addressing tge sp addr
                  (Linear.reglist locs args) = some address := by
                rw [Op.eval_addressing_preserved (symbols_preserved TRANSF)]
                exact heval
              refine ⟨_, ?_, .match_states_instr hstacks hfn htail⟩
              have hs : Linear.step S tge
                  (.State targetStack targetFn sp
                    (.Lstore chunk addr args src :: add_delta_ranges before after targetCode)
                    locs mem) Events.E0
                  (.State targetStack targetFn sp
                    (add_delta_ranges before after targetCode) locs' mem') := by
                apply step.exec_Lstore <;> assumption
              exact Smallstep.plus_left hs
                (eval_add_delta_ranges S _ _ _ targetCode _ _ before after) (Events.E0_right _).symm
  | exec_Lcall stack fn sp sig callee code locs mem fd hfind hsig =>
      cases MS with
      | match_states_instr hstacks hfn hcode =>
          cases hcode with
          | @match_code_cons instr before after sourceCode targetCode htail =>
              obtain ⟨targetFd, htfind, htrans⟩ := find_function_translated TRANSF _ _ _ hfind
              have htsig : Linear.funsig targetFd = sig := by
                rw [sig_preserved _ _ htrans]
                exact hsig.symm
              refine ⟨_, Smallstep.plus_one _ _ _ _ (.exec_Lcall _ _ _ _ _ _ _ _ _ htfind htsig.symm), ?_⟩
              exact .match_states_call (list_forall2_cons _ _ _ _ (.match_stackframe_intro hfn htail) hstacks) htrans
  | exec_Ltailcall stack fn stk sig callee code locs mem locs' fd mem'
      hlocs hfind hsig hfree =>
      cases MS with
      | match_states_instr hstacks hfn hcode =>
          cases hcode with
          | match_code_cons htail =>
              obtain ⟨targetFd, htfind, htrans⟩ := find_function_translated TRANSF _ _ _ hfind
              have htsig : Linear.funsig targetFd = sig := by
                rw [sig_preserved _ _ htrans]
                exact hsig.symm
              refine ⟨_, Smallstep.plus_one _ _ _ _ ?_, .match_states_call hstacks htrans⟩
              apply step.exec_Ltailcall
              · rw [parent_locset_match _ _ hstacks]
                exact hlocs
              · exact htfind
              · exact htsig.symm
              · cases hfn
                exact hfree
  | exec_Lbuiltin stack fn sp locs mem ef args result code vargs t value locs' mem'
      hargs hcall hlocs =>
      cases MS with
      | @match_states_instr sourceStack sourceFn sourceSp sourceCode sourceLocs sourceMem targetFn targetStack
          targetCode0 hstacks hfn hcode =>
          cases hcode with
          | @match_code_cons instr before after sourceCode1 targetCode htail =>
              have htargs := Events.eval_builtin_args_preserved (symbols_preserved TRANSF) _ _ hargs
              have htcall : Events.external_call S ef tge vargs mem t value mem' := by
                rw [senv_preserved_eq TRANSF]
                exact hcall
              refine ⟨_, ?_, .match_states_instr hstacks hfn htail⟩
              have hs : Linear.step S tge
                  (.State targetStack targetFn sp
                    (.Lbuiltin ef args result :: add_delta_ranges before after targetCode)
                    locs mem) t
                  (.State targetStack targetFn sp
                    (add_delta_ranges before after targetCode) locs' mem') := by
                exact step.exec_Lbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ htargs htcall hlocs
              exact Smallstep.plus_left hs
                (eval_add_delta_ranges S _ _ _ targetCode _ _ before after) (Events.E0_right _).symm
  | exec_Llabel stack fn sp label code locs mem =>
      cases MS with
      | match_states_instr hstacks hfn hcode =>
          cases hcode with
          | match_code_cons htail =>
              refine ⟨_, ?_, .match_states_instr hstacks hfn htail⟩
              exact Smallstep.plus_left (.exec_Llabel _ _ _ _ _ _ _)
                (eval_add_delta_ranges S _ _ _ _ _ _ _ _) rfl
  | exec_Lgoto stack fn sp label code locs mem suffix hfind =>
      cases MS with
      | match_states_instr hstacks hfn hcode =>
          cases hcode with
          | match_code_cons htail =>
              obtain ⟨before, after, targetSuffix, htfind, htcode⟩ :=
                find_label_match _ _ _ _ hfn hfind
              refine ⟨_, ?_, .match_states_instr hstacks hfn htcode⟩
              exact Smallstep.plus_left (.exec_Lgoto _ _ _ _ _ _ _ _ htfind)
                (eval_add_delta_ranges S _ _ _ targetSuffix _ _ before after) rfl
  | exec_Lcond_true stack fn sp cond args label code locs mem locs' suffix
      heval hlocs hfind =>
      cases MS with
      | @match_states_instr sourceStack sourceFn sourceSp sourceCode sourceLocs sourceMem targetFn targetStack
          targetCode0 hstacks hfn hcode =>
          cases hcode with
          | @match_code_cons instr headBefore headAfter sourceCode1 headTargetCode htail =>
              obtain ⟨before, after, targetSuffix, htfind, htcode⟩ :=
                find_label_match _ _ _ _ hfn hfind
              refine ⟨_, ?_, .match_states_instr hstacks hfn htcode⟩
              have hs : Linear.step S tge
                  (.State targetStack targetFn sp
                    (.Lcond cond args label ::
                      add_delta_ranges headBefore headAfter headTargetCode)
                    locs mem) Events.E0
                  (.State targetStack targetFn sp
                    (add_delta_ranges before after targetSuffix) locs' mem) := by
                apply step.exec_Lcond_true <;> assumption
              exact Smallstep.plus_left hs
                (eval_add_delta_ranges S _ _ _ targetSuffix _ _ before after) (Events.E0_right _).symm
  | exec_Lcond_false stack fn sp cond args label code locs mem locs' heval hlocs =>
      cases MS with
      | match_states_instr hstacks hfn hcode =>
          cases hcode with
          | match_code_cons htail =>
              refine ⟨_, ?_, .match_states_instr hstacks hfn htail⟩
              exact Smallstep.plus_left (.exec_Lcond_false _ _ _ _ _ _ _ _ _ _ heval hlocs)
                (eval_add_delta_ranges S _ _ _ _ _ _ _ _) rfl
  | exec_Ljumptable stack fn sp arg table code locs mem n label suffix locs'
      harg hnth hfind hlocs =>
      cases MS with
      | @match_states_instr sourceStack sourceFn sourceSp sourceCode sourceLocs sourceMem targetFn targetStack
          targetCode0 hstacks hfn hcode =>
          cases hcode with
          | @match_code_cons instr headBefore headAfter sourceCode1 headTargetCode htail =>
              obtain ⟨before, after, targetSuffix, htfind, htcode⟩ :=
                find_label_match _ _ _ _ hfn hfind
              refine ⟨_, ?_, .match_states_instr hstacks hfn htcode⟩
              have hs : Linear.step S tge
                  (.State targetStack targetFn sp
                    (.Ljumptable arg table ::
                      add_delta_ranges headBefore headAfter headTargetCode)
                    locs mem) Events.E0
                  (.State targetStack targetFn sp
                    (add_delta_ranges before after targetSuffix) locs' mem) := by
                apply step.exec_Ljumptable <;> assumption
              exact Smallstep.plus_left hs
                (eval_add_delta_ranges S _ _ _ targetSuffix _ _ before after) (Events.E0_right _).symm
  | exec_Lreturn stack fn stk code locs mem mem' hfree =>
      cases MS with
      | @match_states_instr sourceStack sourceFn sourceSp sourceCode sourceLocs sourceMem targetFn targetStack
          targetCode0 hstacks hfn hcode =>
          cases hcode with
          | match_code_cons htail =>
              refine ⟨.Returnstate targetStack
                (LTL.return_regs (Linear.parent_locset targetStack) locs) mem',
                Smallstep.plus_one _ _ _ _ ?_, ?_⟩
              · apply step.exec_Lreturn
                cases hfn
                exact hfree
              · rw [parent_locset_match _ _ hstacks]
                exact .match_states_return hstacks
  | exec_function_internal stack fn locs mem mem' stk locs' halloc hlocs =>
      cases MS with
      | match_states_call hstacks htrans =>
          rename_i targetStack targetFd
          simp only [Debugvar.transf_fundef, AST.transf_partial_fundef, Errors.res.map, Errors.bind] at htrans
          cases ht : Debugvar.transf_function fn with
          | Error msg => simp [ht] at htrans
          | OK targetFn =>
              simp [ht] at htrans
              cases htrans
              have hfn := transf_function_match _ _ ht
              cases hfn with
              | match_function_intro hcode =>
                  refine ⟨_, Smallstep.plus_one _ _ _ _ ?_, .match_states_instr hstacks (.match_function_intro hcode) hcode⟩
                  apply step.exec_function_internal <;> assumption
  | exec_function_external stack ef args result locs locs' mem t mem'
      hargs hcall hlocs =>
      cases MS with
      | match_states_call hstacks htrans =>
          simp only [Debugvar.transf_fundef, AST.transf_partial_fundef] at htrans
          cases htrans
          have htcall : Events.external_call S ef tge args mem t result mem' := by
            rw [senv_preserved_eq TRANSF]
            exact hcall
          refine ⟨_, Smallstep.plus_one _ _ _ _ ?_, .match_states_return hstacks⟩
          apply step.exec_function_external <;> assumption
  | exec_return fn sp callerLocs code stack locs mem =>
      cases MS with
      | match_states_return hstacks =>
          cases hstacks with
          | list_forall2_cons _ _ _ _ hframe hstacks =>
              cases hframe with
              | @match_stackframe_intro sourceFn sourceSp sourceLocs sourceCode targetFn targetCode before after hfun hcode =>
                  refine ⟨_, ?_, .match_states_instr hstacks hfun hcode⟩
                  exact Smallstep.plus_left (.exec_return _ _ _ _ _ _ _)
                    (eval_add_delta_ranges S _ _ _ targetCode _ _ before after) rfl


include TRANSF in
theorem transf_initial_states :
    ∀ st1, initial_state prog st1 →
    ∃ st2, initial_state tprog st2 ∧ match_states st1 st2 := by
  intro st1 hsource
  cases hsource with
  | initial_state_intro block fd mem hmem hsym hfun hsig =>
      have htmem : Genv.init_mem tprog = some mem := Genv.init_mem_transf_partial TRANSF _ hmem
      have htsym : Genv.find_symbol tge tprog.prog_main = some block := by
        rw [Linking.match_program_main TRANSF, symbols_preserved TRANSF]
        exact hsym
      obtain ⟨targetFd, htfun, htrans⟩ := function_ptr_translated TRANSF _ _ hfun
      have htsig : Linear.funsig targetFd = AST.signature_main := by
        rw [sig_preserved _ _ htrans]
        exact hsig
      exact ⟨_, .initial_state_intro block targetFd mem htmem htsym htfun htsig,
        .match_states_call list_forall2_nil htrans⟩

theorem transf_final_states :
    ∀ st1 st2 r,
    match_states st1 st2 → final_state st1 r → final_state st2 r := by
  intro st1 st2 r hstates hfinal
  cases hfinal with
  | final_state_intro locs mem result hresult =>
      cases hstates with
      | match_states_return hstacks =>
          cases hstacks
          exact .final_state_intro _ _ _ hresult

include TRANSF in
theorem transf_program_correct :
    Smallstep.forward_simulation (Linear.semantics S prog) (Linear.semantics S tprog) := by
  apply Smallstep.forward_simulation_plus _ _ (senv_preserved TRANSF).2.1 match_states
  · exact transf_initial_states TRANSF
  · exact transf_final_states
  · intro s1 t s2 hstep ts1 hmatch
    obtain ⟨ts2, hplus, hmatch'⟩ := transf_step_correct TRANSF S s1 t s2 hstep ts1 hmatch
    exact ⟨ts2, hplus, hmatch'⟩

end PRESERVATION

end CompCert.Debugvarproof

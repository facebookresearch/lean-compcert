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

import CompCert.lib.Coqlib
import CompCert.lib.Maps
import CompCert.common.AST
import CompCert.common.Linking
import CompCert.lib.Integers
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.common.Events
import CompCert.common.Smallstep
import CompCert.common.Globalenvs
import CompCert.common.Switch
import CompCert.backend.Registers
import CompCert.backend.Cminor
import CompCert.x86.Op
import CompCert.backend.CminorSel
import CompCert.backend.RTL
import CompCert.backend.RTLgen
import CompCert.backend.RTLgenspec
import CompCert.lean.support.ExtSpecProps
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 backend/RTLgenproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.RTLgenproof

/-! Correctness proof for RTL generation. -/

-- Rocq: From Coq Require Import Wellfounded.
-- Rocq: Require Import Coqlib Maps AST Linking.
-- Rocq: Require Import Integers Values Memory Events Smallstep Globalenvs.
-- Rocq: Require Import Switch Registers Cminor Op CminorSel RTL.
-- Rocq: Require Import RTLgen RTLgenspec.
-- Lean: Rocq's later imports shadow the earlier ones (`RTLgen.state`, `RTL.state` over
-- `CminorSel.state`, ...); Lean reports the ambiguities, so the clashing names are qualified at the
-- use sites (`CminorSel.state`, `RTL.state`, `RTLgen.state`) and `bind` is `RTLgen.bind`.
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Linking CompCert.Integers CompCert.Values
  CompCert.Events CompCert.Smallstep CompCert.Globalenvs CompCert.Switch CompCert.Registers
  CompCert.Cminor CompCert.Op CompCert.CminorSel CompCert.RTL CompCert.RTLgen CompCert.RTLgenspec

/-! # Correspondence between Cminor environments and RTL register sets -/

/-- A compilation environment (mapping) is well-formed if
  the following properties hold:
- Two distinct Cminor local variables are mapped to distinct pseudo-registers.
- A Cminor local variable and a let-bound variable are mapped to
  distinct pseudo-registers. -/
-- Lean: the two last fields are Lean-only (positivity, CONVENTIONS P3): the registers of a mapping
-- are nonzero, which Rocq's type `positive` gives for free and `Regmap.gss` needs.
structure map_wf (m : mapping) : Prop where
  mk_map_wf ::
    map_wf_inj :
      (∀ id1 id2 r,
         (m.map_vars ! id1) = some r → (m.map_vars ! id2) = some r → id1 = id2)
    map_wf_disj :
      (∀ id r,
         (m.map_vars ! id) = some r → r ∈ m.map_letvars → False)
    map_wf_vars_pos :
      (∀ id r, (m.map_vars ! id) = some r → 0 < r)
    map_wf_letvars_pos :
      (∀ r, r ∈ m.map_letvars → 0 < r)

theorem init_mapping_wf :
    map_wf init_mapping := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id1 id2 r h; simp only [init_mapping] at h; rw [PTree.gempty] at h; cases h
  · intro id r h; simp only [init_mapping] at h; rw [PTree.gempty] at h; cases h
  · intro id r h; simp only [init_mapping] at h; rw [PTree.gempty] at h; cases h
  · intro r h; simp only [init_mapping] at h; cases h

-- Lean: a key bound in a tree is positive.
private theorem key_pos {A : Type} {m : PTree.t A} {i : positive} {x : A}
    (h : (m ! i) = some x) : 0 < i := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; rw [PTree.get_zero] at h; cases h
  · exact h0

-- Lean: Rocq's `monadInv` on `add_var`.
private theorem add_var_inv {map map' : mapping} {name : AST.ident} {s1 s2 : RTLgen.state}
    {r : reg} {i : state_incr s1 s2} (H : add_var map name s1 = .OK (r, map') s2 i) :
    ∃ i', new_reg s1 = .OK r s2 i' ∧
      map' = mapping.mkmapping (PTree.set name r map.map_vars) map.map_letvars := by
  unfold add_var at H
  obtain ⟨x, s, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ H
  unfold ret at EQ1
  cases EQ1
  exact ⟨INCR1, EQ, rfl⟩

-- Lean: `new_reg` returns the input counter and increments it.
private theorem new_reg_inv {s1 s2 : RTLgen.state} {r : reg} {i : state_incr s1 s2}
    (H : new_reg s1 = .OK r s2 i) : r = s1.st_nextreg ∧ s2.st_nextreg = s1.st_nextreg + 1 := by
  unfold new_reg at H; cases H; exact ⟨rfl, rfl⟩

theorem add_var_wf :
    ∀ s1 s2 map name r map' i,
    0 < s1.st_nextreg →
    add_var map name s1 = .OK (r, map') s2 i →
    map_wf map → map_valid map s1 → map_wf map' := by
  intro s1 s2 map name r map' i POS H H0 H1
  obtain ⟨i', EQ, rfl⟩ := add_var_inv H
  have FR := new_reg_fresh _ _ _ _ EQ
  have RP : 0 < r := by rw [(new_reg_inv EQ).1]; exact POS
  refine ⟨?_, ?_, ?_, H0.map_wf_letvars_pos⟩
  · intro id1 id2 r0 h1 h2
    simp only at h1 h2
    have p1 := key_pos h1
    have p2 := key_pos h2
    rw [PTree.gsspec _ p1] at h1
    rw [PTree.gsspec _ p2] at h2
    by_cases e1 : id1 = name <;> by_cases e2 : id2 = name
    · rw [e1, e2]
    · simp only [e1, if_true, e2, if_false] at h1 h2
      cases h1
      exact (valid_fresh_absurd _ _ (H1 _ (.inl ⟨id2, h2⟩)) FR).elim
    · simp only [e1, if_false, e2, if_true] at h1 h2
      cases h2
      exact (valid_fresh_absurd _ _ (H1 _ (.inl ⟨id1, h1⟩)) FR).elim
    · simp only [e1, if_false, e2] at h1 h2
      exact H0.map_wf_inj _ _ _ h1 h2
  · intro id r0 h1 h2
    simp only at h1 h2
    rw [PTree.gsspec _ (key_pos h1)] at h1
    by_cases e : id = name
    · simp only [e, if_true] at h1
      cases h1
      exact valid_fresh_absurd _ _ (H1 _ (.inr h2)) FR
    · simp only [e, if_false] at h1
      exact H0.map_wf_disj _ _ h1 h2
  · intro id r0 h1
    simp only at h1
    rw [PTree.gsspec _ (key_pos h1)] at h1
    by_cases e : id = name
    · simp only [e, if_true] at h1; cases h1; exact RP
    · simp only [e, if_false] at h1; exact H0.map_wf_vars_pos _ _ h1

theorem add_vars_wf :
    ∀ names s1 s2 map map' rl i,
    0 < s1.st_nextreg →
    add_vars map names s1 = .OK (rl, map') s2 i →
    map_wf map → map_valid map s1 → map_wf map' := by
  intro names
  induction names with
  | nil =>
    intro s1 s2 map map' rl i POS H H0 H1
    unfold add_vars ret at H
    cases H
    exact H0
  | cons a names IH =>
    intro s1 s2 map map' rl i POS H H0 H1
    unfold add_vars at H
    obtain ⟨rl1, map3, s, INCR1, INCR2, EQ, H⟩ := bind2_inversion _ _ _ _ _ _ H
    obtain ⟨r1, map4, s', INCR3, INCR4, EQ1, H⟩ := bind2_inversion _ _ _ _ _ _ H
    unfold ret at H
    cases H
    obtain ⟨A, B⟩ := add_vars_valid _ _ _ _ _ _ _ EQ H1
    have POS' : 0 < s.st_nextreg := by
      cases INCR1 with | state_incr_intro _ h _ => exact Nat.lt_of_lt_of_le POS h
    exact add_var_wf _ _ _ _ _ _ _ POS' EQ1 (IH _ _ _ _ _ _ POS EQ H0 H1) B

theorem add_letvar_wf :
    ∀ map r,
    0 < r →
    map_wf map → ¬reg_in_map map r → map_wf (add_letvar map r) := by
  intro map r POS H H0
  refine ⟨H.map_wf_inj, ?_, H.map_wf_vars_pos, ?_⟩
  · intro id r0 h1 h2
    rcases List.mem_cons.mp h2 with rfl | h
    · exact H0 (.inl ⟨id, h1⟩)
    · exact H.map_wf_disj _ _ h1 h
  · intro r0 h
    rcases List.mem_cons.mp h with rfl | h
    · exact POS
    · exact H.map_wf_letvars_pos _ h

/-- An RTL register environment matches a CminorSel local environment and
  let-environment if the value of every local or let-bound variable in
  the CminorSel environments is identical to the value of the
  corresponding pseudo-register in the RTL register environment. -/
structure match_env (map : mapping) (e : Cminor.env) (le : CminorSel.letenv) (rs : RTL.regset) :
    Prop where
  mk_match_env ::
    me_vars :
      (∀ id v,
         (e ! id) = some v → ∃ r, (map.map_vars ! id) = some r ∧ Val.lessdef v (rs # r))
    me_letvars :
      Val.lessdef_list le (rs ## map.map_letvars)

-- Lean: the pointwise `lessdef_list` lookup.
private theorem lessdef_list_nth {vl tvl : List val} (h : Val.lessdef_list vl tvl) :
    ∀ {idx : Nat} {v tv}, vl[idx]? = some v → tvl[idx]? = some tv → Val.lessdef v tv := by
  induction h with
  | lessdef_list_nil => intro idx v tv h; cases h
  | lessdef_list_cons hv _ ih =>
    intro idx v tv h1 h2
    cases idx with
    | zero => simp at h1 h2; subst h1; subst h2; exact hv
    | succ idx => simp only [List.getElem?_cons_succ] at h1 h2; exact ih h1 h2

theorem match_env_find_var :
    ∀ map e le rs id v r,
    match_env map e le rs →
    (e ! id) = some v →
    (map.map_vars ! id) = some r →
    Val.lessdef v (rs # r) := by
  intro map e le rs id v r H H0 H1
  obtain ⟨r', EQ, L⟩ := H.me_vars id v H0
  rw [H1] at EQ; cases EQ; exact L

theorem match_env_find_letvar :
    ∀ map e le rs (idx : Nat) v r,
    match_env map e le rs →
    le[idx]? = some v →
    map.map_letvars[idx]? = some r →
    Val.lessdef v (rs # r) := by
  intro map e le rs idx v r H H0 H1
  exact lessdef_list_nth H.me_letvars H0 (by simp [H1])

theorem match_env_invariant :
    ∀ map e le rs rs',
    match_env map e le rs →
    (∀ r, (reg_in_map map r) → rs' # r = rs # r) →
    match_env map e le rs' := by
  intro map e le rs rs' H H0
  refine ⟨?_, ?_⟩
  · intro id v h
    obtain ⟨r, A, B⟩ := H.me_vars id v h
    exact ⟨r, A, by rw [H0 r (.inl ⟨id, A⟩)]; exact B⟩
  · have : rs' ## map.map_letvars = rs ## map.map_letvars :=
      List.map_congr_left (fun r h => H0 r (.inr h))
    rw [this]; exact H.me_letvars

/-- Matching between environments is preserved when an unmapped register
  (not corresponding to any Cminor variable) is assigned in the RTL
  execution. -/
theorem match_env_update_temp :
    ∀ map e le rs r v,
    match_env map e le rs →
    ¬(reg_in_map map r) →
    match_env map e le (rs # r <- v) := by
  intro map e le rs r v H H0
  apply match_env_invariant _ _ _ _ _ H
  intro r' h
  exact Regmap.gso _ _ _ _ (fun e => H0 (e ▸ h))

-- Rocq: Global Hint Resolve match_env_update_temp: rtlg.

/-- Matching between environments is preserved by simultaneous
  assignment to a Cminor local variable (in the Cminor environments)
  and to the corresponding RTL pseudo-register (in the RTL register
  environment). -/
theorem match_env_update_var :
    ∀ map e le rs id r v tv,
    Val.lessdef v tv →
    map_wf map →
    (map.map_vars ! id) = some r →
    match_env map e le rs →
    match_env map (PTree.set id v e) le (rs # r <- tv) := by
  intro map e le rs id r v tv H H0 H1 H2
  have POSid := key_pos H1
  have POSr := H0.map_wf_vars_pos _ _ H1
  refine ⟨?_, ?_⟩
  · intro id' v' h
    rw [PTree.gsspec _ (key_pos h)] at h
    by_cases e1 : id' = id
    · simp only [e1, if_true] at h
      cases h
      exact ⟨r, e1 ▸ H1, by rw [Regmap.gss _ POSr]; exact H⟩
    · simp only [e1, if_false] at h
      obtain ⟨r', A, B⟩ := H2.me_vars _ _ h
      refine ⟨r', A, ?_⟩
      have NE : r' ≠ r := by
        intro h'; subst h'; exact e1 (H0.map_wf_inj _ _ _ A H1)
      rw [Regmap.gso _ _ _ _ NE]
      exact B
  · have : (rs # r <- tv) ## map.map_letvars = rs ## map.map_letvars :=
      List.map_congr_left (fun r' h => Regmap.gso _ _ _ _ (by
        intro h'; subst h'; exact H0.map_wf_disj _ _ H1 h))
    rw [this]; exact H2.me_letvars

/-- A variant of `match_env_update_var` where a variable is optionally
  assigned to, depending on the `dst` parameter. -/
theorem match_env_update_dest :
    ∀ map e le rs dst r v tv,
    Val.lessdef v tv →
    map_wf map →
    reg_map_ok map r dst →
    match_env map e le rs →
    match_env map (Cminor.set_optvar dst v e) le (rs # r <- tv) := by
  intro map e le rs dst r v tv H H0 H1 H2
  cases H1 with
  | reg_map_ok_novar h _ => exact match_env_update_temp _ _ _ _ _ _ H2 h
  | reg_map_ok_somevar h => exact match_env_update_var _ _ _ _ _ _ _ _ H H0 h H2

-- Rocq: Global Hint Resolve match_env_update_dest: rtlg.

/-- A variant of `match_env_update_var` corresponding to the assignment
  of the result of a builtin. -/
theorem match_env_update_res :
    ∀ map res v e le tres tv rs,
    Val.lessdef v tv →
    map_wf map →
    tr_builtin_res map res tres →
    match_env map e le rs →
    match_env map (CminorSel.set_builtin_res res v e) le (regmap_setres tres tv rs) := by
  intro map res v e le tres tv rs H H0 H1 H2
  cases H1 with
  | tr_builtin_res_var h => exact match_env_update_var _ _ _ _ _ _ _ _ H H0 h H2
  | tr_builtin_res_none => exact H2
  | tr_builtin_res_fresh h _ => exact match_env_update_temp _ _ _ _ _ _ H2 h

/-- Matching and `let`-bound variables. -/
theorem match_env_bind_letvar :
    ∀ map e le rs r v,
    match_env map e le rs →
    Val.lessdef v (rs # r) →
    match_env (add_letvar map r) e (v :: le) rs := by
  intro map e le rs r v H H0
  exact ⟨H.me_vars, .lessdef_list_cons H0 H.me_letvars⟩

theorem match_env_unbind_letvar :
    ∀ map e le rs r v,
    match_env (add_letvar map r) e (v :: le) rs →
    match_env map e le rs := by
  intro map e le rs r v H
  refine ⟨H.me_vars, ?_⟩
  have h := H.me_letvars
  cases h with
  | lessdef_list_cons _ h2 => exact h2

/-- Matching between initial environments. -/
theorem match_env_empty :
    ∀ map,
    map.map_letvars = [] →
    match_env map (PTree.empty : PTree.t val) [] (Regmap.init .Vundef) := by
  intro map H
  refine ⟨?_, ?_⟩
  · intro id v h; rw [PTree.gempty] at h; cases h
  · rw [H]; exact .lessdef_list_nil

-- Lean: matching after binding a fresh register to a new variable (common step of
-- `match_set_params_init_regs`, `match_set_locals`).
private theorem match_env_set_fresh {map : mapping} {e : Cminor.env} {le : CminorSel.letenv}
    {rs : RTL.regset} {a : AST.ident} {x1 : reg} {v tv : val}
    (ME : match_env map e le rs) (NOT : ¬ reg_in_map map x1) (POS : 0 < x1)
    (L : Val.lessdef v tv) :
    match_env (mapping.mkmapping (PTree.set a x1 map.map_vars) map.map_letvars)
      (PTree.set a v e) le (rs # x1 <- tv) := by
  refine ⟨?_, ?_⟩
  · intro id v' h
    have Pid := key_pos h
    rw [PTree.gsspec _ Pid] at h
    simp only
    by_cases e1 : id = a
    · simp only [e1, if_true] at h
      cases h
      subst e1
      exact ⟨x1, PTree.gss _ Pid _ _, by rw [Regmap.gss _ POS]; exact L⟩
    · simp only [e1, if_false] at h
      obtain ⟨r', A, B⟩ := ME.me_vars _ _ h
      refine ⟨r', by rw [PTree.gso _ _ _ _ e1]; exact A, ?_⟩
      have NE : r' ≠ x1 := by intro h'; subst h'; exact NOT (.inl ⟨id, A⟩)
      rw [Regmap.gso _ _ _ _ NE]
      exact B
  · have : (rs # x1 <- tv) ## map.map_letvars = rs ## map.map_letvars :=
      List.map_congr_left (fun r' h => Regmap.gso _ _ _ _ (by
        intro h'; subst h'; exact NOT (.inr h)))
    simp only
    rw [this]; exact ME.me_letvars

/-- The assignment of function arguments to local variables (on the Cminor
  side) and pseudo-registers (on the RTL side) preserves matching
  between environments. -/
theorem match_set_params_init_regs :
    ∀ il rl s1 map2 s2 vl tvl i,
    0 < s1.st_nextreg →
    add_vars init_mapping il s1 = .OK (rl, map2) s2 i →
    Val.lessdef_list vl tvl →
    match_env map2 (Cminor.set_params vl il) [] (RTL.init_regs tvl rl)
    ∧ (∀ r, reg_fresh r s2 → (RTL.init_regs tvl rl) # r = .Vundef) := by
  intro il
  induction il with
  | nil =>
    intro rl s1 map2 s2 vl tvl i POS H H0
    unfold add_vars ret at H
    cases H
    refine ⟨?_, ?_⟩
    · have := match_env_empty init_mapping rfl
      cases tvl <;> cases vl <;> exact this
    · intro r _
      cases tvl <;> exact Regmap.gi _ _
  | cons a il IHil =>
    intro rl s1 map2 s2 vl tvl i POS H H0
    unfold add_vars at H
    obtain ⟨x, x0, s, INCR1, INCR2, EQ, H⟩ := bind2_inversion _ _ _ _ _ _ H
    obtain ⟨x1, map3, s', INCR3, INCR4, EQ1, H⟩ := bind2_inversion _ _ _ _ _ _ H
    unfold ret at H
    have ⟨hrl, hs⟩ : (x1 :: x, map3) = (rl, map2) ∧ s' = s2 := by cases H; exact ⟨rfl, rfl⟩
    cases hrl
    subst hs
    obtain ⟨A, B⟩ := add_vars_valid _ _ _ _ _ _ _ EQ (init_mapping_valid _)
    obtain ⟨A', _⟩ := add_var_valid _ _ _ _ _ _ _ EQ1 B
    obtain ⟨i', EQ2, rfl⟩ := add_var_inv EQ1
    have FR := new_reg_fresh _ _ _ _ EQ2
    have NOT := new_reg_not_in_map _ _ _ _ _ EQ2 B
    have POSs : 0 < s.st_nextreg := by
      cases INCR1 with | state_incr_intro _ h _ => exact Nat.lt_of_lt_of_le POS h
    have POSx1 : 0 < x1 := by rw [(new_reg_inv EQ2).1]; exact POSs
    have UNDEF2 : ∀ r, reg_fresh r s' → r ≠ x1 := fun r h h' => h (h' ▸ A')
    cases H0 with
    | lessdef_list_nil =>
      obtain ⟨ME, UNDEF⟩ := IHil _ _ _ _ [] [] _ POS EQ .lessdef_list_nil
      have hinit : RTL.init_regs [] (x1 :: x) = RTL.init_regs [] x := by
        cases x <;> rfl
      refine ⟨?_, ?_⟩
      · simp only [Cminor.set_params]
        rw [hinit]
        have hx : RTL.init_regs [] x = Regmap.init .Vundef := by cases x <;> rfl
        have M := match_env_set_fresh (a := a) (v := .Vundef) (tv := (RTL.init_regs [] x) # x1)
          ME NOT POSx1 (.lessdef_undef _)
        refine match_env_invariant _ _ _ _ _ M ?_
        intro r _
        by_cases h : r = x1
        · subst h; rw [Regmap.gss _ POSx1]
        · rw [Regmap.gso _ _ _ _ h]
      · intro r _
        rw [hinit]; cases x <;> exact Regmap.gi _ _
    | @lessdef_list_cons v1 tv1 vs tvs hv hl =>
      obtain ⟨ME, UNDEF⟩ := IHil _ _ _ _ _ _ _ POS EQ hl
      refine ⟨?_, ?_⟩
      · simp only [Cminor.set_params, RTL.init_regs]
        exact match_env_set_fresh ME NOT POSx1 hv
      · intro r h
        simp only [RTL.init_regs]
        rw [Regmap.gso _ _ _ _ (UNDEF2 r h)]
        exact UNDEF r (reg_fresh_decr _ _ _ INCR3 h)

theorem match_set_locals :
    ∀ map1 s1,
    map_wf map1 →
    ∀ il rl map2 s2 e le rs i,
    match_env map1 e le rs →
    (∀ r, reg_fresh r s1 → rs # r = .Vundef) →
    add_vars map1 il s1 = .OK (rl, map2) s2 i →
    match_env map2 (Cminor.set_locals il e) le rs := by
  intro map1 s1 H il
  induction il with
  | nil =>
    intro rl map2 s2 e le rs i H0 H1 H2
    unfold add_vars ret at H2
    cases H2
    exact H0
  | cons a il IHil =>
    intro rl map2 s2 e le rs i H0 H1 H2
    unfold add_vars at H2
    obtain ⟨x, x0, s, INCR1, INCR2, EQ, H2⟩ := bind2_inversion _ _ _ _ _ _ H2
    obtain ⟨x1, map3, s', INCR3, INCR4, EQ1, H2⟩ := bind2_inversion _ _ _ _ _ _ H2
    unfold ret at H2
    cases H2
    have ME := IHil _ _ _ _ _ _ _ H0 H1 EQ
    obtain ⟨i', EQ2, rfl⟩ := add_var_inv EQ1
    refine ⟨?_, ME.me_letvars⟩
    intro id v h
    simp only [Cminor.set_locals] at h
    have Pid := key_pos h
    rw [PTree.gsspec _ Pid] at h
    simp only
    by_cases e1 : id = a
    · simp only [e1, if_true] at h
      cases h
      subst e1
      exact ⟨x1, PTree.gss _ Pid _ _, .lessdef_undef _⟩
    · simp only [e1, if_false] at h
      obtain ⟨r', A, B⟩ := ME.me_vars _ _ h
      exact ⟨r', by rw [PTree.gso _ _ _ _ e1]; exact A, B⟩

theorem match_init_env_init_reg :
    ∀ params s0 rparams map1 s1 i1 vars rvars map2 s2 i2 vparams tvparams,
    0 < s0.st_nextreg →
    add_vars init_mapping params s0 = .OK (rparams, map1) s1 i1 →
    add_vars map1 vars s1 = .OK (rvars, map2) s2 i2 →
    Val.lessdef_list vparams tvparams →
    match_env map2 (Cminor.set_locals vars (Cminor.set_params vparams params))
              [] (RTL.init_regs tvparams rparams) := by
  intro params s0 rparams map1 s1 i1 vars rvars map2 s2 i2 vparams tvparams POS H H0 H1
  obtain ⟨A, B⟩ := match_set_params_init_regs _ _ _ _ _ _ _ _ POS H H1
  exact match_set_locals _ _ (add_vars_wf _ _ _ _ _ _ _ POS H init_mapping_wf
    (init_mapping_valid _)) _ _ _ _ _ _ _ _ A B H0

/-! # The simulation argument -/

-- Rocq: Require Import Errors.

-- Lean: Rocq's extraction `Parameter more_likely` (backend/RTLgen.v) is an explicit argument of
-- `match_prog`, `transf_program_match` and the `TransfLink` instance, and an implicit variable of
-- section CORRECTNESS (CONVENTIONS §4): the proofs hold for every such parameter.
def match_prog (more_likely : CminorSel.condexpr → CminorSel.stmt → CminorSel.stmt → Bool)
    (p : CminorSel.program) (tp : RTL.program) :=
  Linking.match_program (fun _cu f tf => transl_fundef more_likely f = Errors.OK tf) Eq p tp

theorem transf_program_match (more_likely : CminorSel.condexpr → CminorSel.stmt → CminorSel.stmt → Bool) :
    ∀ p tp, transl_program more_likely p = Errors.OK tp → match_prog more_likely p tp := by
  intro p tp H
  exact Linking.match_transform_partial_program _ _ _ H

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfPartialLink` (no declaration in
-- Rocq's file; ADAPTATIONS LP1).
private instance TransfRTLgenLink (more_likely : CminorSel.condexpr → CminorSel.stmt → CminorSel.stmt → Bool) :
    Linking.TransfLink (match_prog more_likely) :=
  Linking.TransfPartialLink (RTLgen.transl_function more_likely)

-- Lean: the transitivity lemmas of Smallstep for silent (`E0`) traces.
private theorem star_trans0 {G St : Type} {st : G → St → Events.trace → St → Prop} {g : G} {s1 s2 s3 : St}
    (h1 : Smallstep.star st g s1 Events.E0 s2) (h2 : Smallstep.star st g s2 Events.E0 s3) :
    Smallstep.star st g s1 Events.E0 s3 :=
  Smallstep.star_trans _ _ _ _ h1 _ _ _ h2 rfl

private theorem star_right0 {G St : Type} {st : G → St → Events.trace → St → Prop} {g : G} {s1 s2 s3 : St}
    (h1 : Smallstep.star st g s1 Events.E0 s2) (h2 : st g s2 Events.E0 s3) : Smallstep.star st g s1 Events.E0 s3 :=
  Smallstep.star_right _ _ _ _ _ _ _ h1 h2 rfl

private theorem star_plus_trans0 {G St : Type} {st : G → St → Events.trace → St → Prop} {g : G}
    {s1 s2 s3 : St} (h1 : Smallstep.star st g s1 Events.E0 s2) (h2 : Smallstep.plus st g s2 Events.E0 s3) :
    Smallstep.plus st g s1 Events.E0 s3 :=
  Smallstep.star_plus_trans _ _ _ _ _ _ _ h1 h2 rfl

private theorem plus_trans0 {G St : Type} {st : G → St → Events.trace → St → Prop} {g : G}
    {s1 s2 s3 : St} (h1 : Smallstep.plus st g s1 Events.E0 s2) (h2 : Smallstep.plus st g s2 Events.E0 s3) :
    Smallstep.plus st g s1 Events.E0 s3 :=
  Smallstep.plus_trans _ _ _ _ _ _ _ h1 h2 rfl

section CORRECTNESS

variable {more_likely : CminorSel.condexpr → CminorSel.stmt → CminorSel.stmt → Bool}
variable {prog : CminorSel.program} {tprog : RTL.program}
variable (TRANSL : match_prog more_likely prog tprog)

local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

-- Lean: the port's semantics take the external-call specification `S` and its properties `hS`.
variable (S : ExtSpec) (hS : S.Properties)

include TRANSL in
/-- Relationship between the global environments for the original
  CminorSel program and the generated RTL program. -/
theorem symbols_preserved :
    ∀ (s : AST.ident), Genv.find_symbol tge s = Genv.find_symbol ge s :=
  Genv.find_symbol_transf_partial TRANSL

include TRANSL in
theorem function_ptr_translated :
    ∀ (b : block) (f : CminorSel.fundef),
    Genv.find_funct_ptr ge b = some f →
    ∃ tf,
    Genv.find_funct_ptr tge b = some tf ∧ transl_fundef more_likely f = Errors.OK tf :=
  Genv.find_funct_ptr_transf_partial TRANSL

include TRANSL in
theorem functions_translated :
    ∀ (v : val) (f : CminorSel.fundef),
    Genv.find_funct ge v = some f →
    ∃ tf,
    Genv.find_funct tge v = some tf ∧ transl_fundef more_likely f = Errors.OK tf :=
  Genv.find_funct_transf_partial TRANSL

theorem sig_transl_function :
    ∀ (f : CminorSel.fundef) (tf : RTL.fundef),
    transl_fundef more_likely f = Errors.OK tf →
    RTL.funsig tf = CminorSel.funsig f := by
  intro f tf H
  cases f with
  | Internal f0 =>
    simp only [transl_fundef, AST.transf_partial_fundef] at H
    unfold transl_function at H
    split at H
    · simp [Errors.bind] at H
    · simp only [Errors.bind] at H
      cases H
      rfl
  | External ef =>
    simp only [transl_fundef, AST.transf_partial_fundef] at H
    cases H
    rfl

include TRANSL in
theorem senv_preserved :
    Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Genv.senv_transf_partial TRANSL

-- Lean: the symbol environments are equal (stronger than Rocq's `Senv.equiv`): the port's
-- external-call specification has no symbol-preservation property (Rocq's `ec_symbols_preserved`),
-- so external calls are transported along this equality (lean/support/SenvEq).
include TRANSL in
private theorem senv_preserved_eq : Genv.to_senv tge = Genv.to_senv ge :=
  SenvEq.senv_eq_of_equiv (senv_preserved TRANSL) (Genv.globalenvs_match TRANSL).mge_next

/-- Correctness of the code generated by `add_move`. -/
-- Lean: `0 < r2` (P3): the move writes `r2`.
theorem tr_move_correct :
    ∀ r1 ns r2 nd cs f sp rs m,
    0 < r2 →
    tr_move f.fn_code ns r1 nd r2 →
    ∃ rs',
    Smallstep.star (RTL.step S) tge (.State cs f sp ns rs m) Events.E0 (.State cs f sp nd rs' m) ∧
    rs' # r2 = rs # r1 ∧
    (∀ r, r ≠ r2 → rs' # r = rs # r) := by
  intro r1 ns r2 nd cs f sp rs m POS H
  cases H with
  | tr_move_0 => exact ⟨rs, .star_refl _, rfl, fun _ _ => rfl⟩
  | tr_move_1 h =>
    refine ⟨rs # r2 <- (rs # r1), ?_, Regmap.gss _ POS _ _, fun r h' => Regmap.gso _ _ _ _ h'⟩
    exact Smallstep.star_one _ _ _ _ (.exec_Iop _ _ _ _ _ _ _ _ _ _ _ h rfl)

/-! ## Semantic preservation for the translation of expressions -/

section CORRECTNESS_EXPR

variable (sp : val)
variable (e : Cminor.env)
variable (m : Mem.mem)

variable (tprog) in
/-- The proof of semantic preservation for the translation of expressions
  is a simulation argument based on diagrams of the following form:
```
                    I /\ P
    e, le, m, a ------------- State cs code sp ns rs tm
         ||                      |
         ||                      |*
         ||                      |
         \/                      v
    e, le, m, v ------------ State cs code sp nd rs' tm'
                    I /\ Q
```
  where `tr_expr code map pr a ns nd rd` is assumed to hold.
  The left vertical arrow represents an evaluation of the expression `a`.
  The right vertical arrow represents the execution of zero, one or
  several instructions in the generated RTL flow graph `code`.

  The invariant `I` is the agreement between Cminor environments and
  RTL register environment, as captured by `match_envs`.

  The precondition `P` includes the well-formedness of the compilation
  environment `mut`.

  The postconditions `Q` state that in the final register environment
  `rs'`, register `rd` contains value `v`, and the registers in
  the set of preserved registers `pr` are unchanged, as are the registers
  in the codomain of `map`.

  We formalize this simulation property by the following predicate
  parameterized by the CminorSel evaluation (left arrow).  -/
def transl_expr_prop
     (le : CminorSel.letenv) (a : CminorSel.expr) (v : val) : Prop :=
  ∀ tm cs f map pr ns nd rd rs dst
    (_MWF : map_wf map)
    (_TE : tr_expr f.fn_code map pr a ns nd rd dst)
    (_ME : match_env map e le rs)
    (_EXT : Mem.«extends» m tm),
  ∃ rs', ∃ tm',
     Smallstep.star (RTL.step S) tge (.State cs f sp ns rs tm) Events.E0 (.State cs f sp nd rs' tm')
  ∧ match_env map (Cminor.set_optvar dst v e) le rs'
  ∧ Val.lessdef v (rs' # rd)
  ∧ (∀ r, r ∈ pr → rs' # r = rs # r)
  ∧ Mem.«extends» m tm'

variable (tprog) in
def transl_exprlist_prop
     (le : CminorSel.letenv) (al : CminorSel.exprlist) (vl : List val) : Prop :=
  ∀ tm cs f map pr ns nd rl rs
    (_MWF : map_wf map)
    (_TE : tr_exprlist f.fn_code map pr al ns nd rl)
    (_ME : match_env map e le rs)
    (_EXT : Mem.«extends» m tm),
  ∃ rs', ∃ tm',
     Smallstep.star (RTL.step S) tge (.State cs f sp ns rs tm) Events.E0 (.State cs f sp nd rs' tm')
  ∧ match_env map e le rs'
  ∧ Val.lessdef_list vl (rs' ## rl)
  ∧ (∀ r, r ∈ pr → rs' # r = rs # r)
  ∧ Mem.«extends» m tm'

variable (tprog) in
def transl_condexpr_prop
     (le : CminorSel.letenv) (a : CminorSel.condexpr) (v : Bool) : Prop :=
  ∀ tm cs f map pr ns ntrue nfalse rs
    (_MWF : map_wf map)
    (_TE : tr_condition f.fn_code map pr a ns ntrue nfalse)
    (_ME : match_env map e le rs)
    (_EXT : Mem.«extends» m tm),
  ∃ rs', ∃ tm',
     Smallstep.plus (RTL.step S) tge (.State cs f sp ns rs tm) Events.E0
       (.State cs f sp (if v then ntrue else nfalse) rs' tm')
  ∧ match_env map e le rs'
  ∧ (∀ r, r ∈ pr → rs' # r = rs # r)
  ∧ Mem.«extends» m tm'

/-! The correctness of the translation is a huge induction over
  the CminorSel evaluation derivation for the source program.  To keep
  the proof manageable, we put each case of the proof in a separate
  lemma.  There is one lemma for each CminorSel evaluation rule.
  It takes as hypotheses the premises of the CminorSel evaluation rule,
  plus the induction hypotheses, that is, the `transl_expr_prop`, etc,
  corresponding to the evaluations of sub-expressions or sub-statements. -/

-- Lean: the destination register of an expression is positive (P3).
private theorem reg_map_ok_pos {map : mapping} {r : reg} {dst : Option AST.ident}
    (H : reg_map_ok map r dst) (MWF : map_wf map) : 0 < r := by
  cases H with
  | reg_map_ok_novar _ h => exact h
  | reg_map_ok_somevar h => exact MWF.map_wf_vars_pos _ _ h

-- Lean: the common part of the `Evar` and `Eletvar` cases (a move from the register `r`
-- holding the variable).
private theorem transl_expr_move {le : CminorSel.letenv} {v : val} {map : mapping}
    {pr : List reg} {ns nd : RTL.node} {r rd : reg} {dst : Option AST.ident} {rs : RTL.regset}
    {cs : List RTL.stackframe} {f : RTL.function} {tm : Mem.mem}
    (MWF : map_wf map) (POSr : 0 < r) (ME : match_env map e le rs)
    (EXT : Mem.«extends» m tm) (L : Val.lessdef v (rs # r))
    (H : (rd = r ∧ dst = none) ∨ (reg_map_ok map rd dst ∧ ¬ rd ∈ pr))
    (MV : tr_move f.fn_code ns r nd rd) :
    ∃ rs', ∃ tm',
     Smallstep.star (RTL.step S) tge (.State cs f sp ns rs tm) Events.E0 (.State cs f sp nd rs' tm')
    ∧ match_env map (Cminor.set_optvar dst v e) le rs'
    ∧ Val.lessdef v (rs' # rd)
    ∧ (∀ r, r ∈ pr → rs' # r = rs # r)
    ∧ Mem.«extends» m tm' := by
  have POSrd : 0 < rd := by
    rcases H with ⟨rfl, _⟩ | ⟨h, _⟩
    · exact POSr
    · exact reg_map_ok_pos h MWF
  obtain ⟨rs', A, B, C⟩ := tr_move_correct (tprog := tprog) S _ _ _ _ cs f sp rs tm POSrd MV
  refine ⟨rs', tm, A, ?_, by rw [B]; exact L, ?_, EXT⟩
  · rcases H with ⟨rfl, rfl⟩ | ⟨h, _⟩
    · refine match_env_invariant _ _ _ _ _ ME ?_
      intro r' _
      by_cases h' : r' = rd
      · subst h'; exact B
      · exact C r' h'
    · refine match_env_invariant _ _ _ _ _ (match_env_update_dest _ _ _ _ _ _ _ _ L MWF h ME) ?_
      intro r' _
      by_cases h' : r' = rd
      · subst h'; rw [Regmap.gss _ POSrd, B]
      · rw [Regmap.gso _ _ _ _ h']; exact C r' h'
  · intro r' h
    by_cases h' : r' = rd
    · subst h'
      rcases H with ⟨rfl, _⟩ | ⟨_, h''⟩
      · exact B
      · exact absurd h h''
    · exact C r' h'

theorem transl_expr_Evar_correct :
    ∀ (le : CminorSel.letenv) (id : positive) (v : val),
    (e ! id) = some v →
    transl_expr_prop tprog S sp e m le (CminorSel.Evar id) v := by
  intro le id v H tm cs f map pr ns nd rd rs dst MWF TE ME EXT
  cases TE with
  | tr_Evar h1 h2 h3 =>
    exact transl_expr_move S sp e m MWF (MWF.map_wf_vars_pos _ _ h1) ME EXT
      (match_env_find_var _ _ _ _ _ _ _ ME H h1) h2 h3

include TRANSL in
theorem transl_expr_Eop_correct :
    ∀ (le : CminorSel.letenv) (op : Op.operation) (args : CminorSel.exprlist)
           (vargs : List val) (v : val),
    CminorSel.eval_exprlist S ge sp e m le args vargs →
    transl_exprlist_prop tprog S sp e m le args vargs →
    eval_operation ge sp op vargs m = some v →
    transl_expr_prop tprog S sp e m le (CminorSel.Eop op args) v := by
  intro le op args vargs v _ H0 H1 tm cs f map pr ns nd rd rs dst MWF TE ME EXT
  cases TE with
  | tr_Eop h1 h2 h3 h4 =>
    obtain ⟨rs1, tm1, EX1, ME1, RES1, OTHER1, EXT1⟩ := H0 _ cs f _ _ _ _ _ rs MWF h1 ME EXT
    obtain ⟨v', EVAL', LD'⟩ := eval_operation_lessdef _ _ _ _ _ _ _ _ RES1 EXT1 H1
    have POS := reg_map_ok_pos h3 MWF
    refine ⟨rs1 # rd <- v', tm1, ?_, match_env_update_dest _ _ _ _ _ _ _ _ LD' MWF h3 ME1,
      by rw [Regmap.gss _ POS]; exact LD', ?_, EXT1⟩
    · refine star_right0 EX1 (.exec_Iop _ _ _ _ _ _ _ _ _ _ _ h2 ?_)
      rw [eval_operation_preserved (symbols_preserved TRANSL)]; exact EVAL'
    · intro r h
      rw [Regmap.gso _ _ _ _ (by intro e'; subst e'; exact h4 h)]
      exact OTHER1 r h

include TRANSL in
theorem transl_expr_Eload_correct :
    ∀ (le : CminorSel.letenv) (chunk : AST.memory_chunk) (addr : Op.addressing)
           (args : CminorSel.exprlist) (vargs : List val) (vaddr v : val),
    CminorSel.eval_exprlist S ge sp e m le args vargs →
    transl_exprlist_prop tprog S sp e m le args vargs →
    eval_addressing ge sp addr vargs = some vaddr →
    Mem.loadv chunk m vaddr = some v →
    transl_expr_prop tprog S sp e m le (CminorSel.Eload chunk addr args) v := by
  intro le chunk addr args vargs vaddr v _ H0 H1 H2 tm cs f map pr ns nd rd rs dst MWF TE ME EXT
  cases TE with
  | tr_Eload h1 h2 h3 h4 =>
    obtain ⟨rs1, tm1, EX1, ME1, RES1, OTHER1, EXT1⟩ := H0 _ cs f _ _ _ _ _ rs MWF h1 ME EXT
    obtain ⟨vaddr', ADDR', LD'⟩ := eval_addressing_lessdef _ _ _ _ _ _ RES1 H1
    obtain ⟨v', LOAD', LDv⟩ := Mem.loadv_extends _ _ _ _ _ _ EXT1 H2 LD'
    have POS := reg_map_ok_pos h3 MWF
    refine ⟨rs1 # rd <- v', tm1, ?_, match_env_update_dest _ _ _ _ _ _ _ _ LDv MWF h3 ME1,
      by rw [Regmap.gss _ POS]; exact LDv, ?_, EXT1⟩
    · refine star_right0 EX1
        (.exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _ h2 ?_ LOAD')
      rw [eval_addressing_preserved (symbols_preserved TRANSL)]; exact ADDR'
    · intro r h
      rw [Regmap.gso _ _ _ _ (by intro e'; subst e'; exact h4 h)]
      exact OTHER1 r h

theorem transl_expr_Econdition_correct :
    ∀ (le : CminorSel.letenv) (a : CminorSel.condexpr) (ifso ifnot : CminorSel.expr)
           (va : Bool) (v : val),
    CminorSel.eval_condexpr S ge sp e m le a va →
    transl_condexpr_prop tprog S sp e m le a va →
    CminorSel.eval_expr S ge sp e m le (if va then ifso else ifnot) v →
    transl_expr_prop tprog S sp e m le (if va then ifso else ifnot) v →
    transl_expr_prop tprog S sp e m le (CminorSel.Econdition a ifso ifnot) v := by
  intro le a ifso ifnot va v _ H0 _ H2 tm cs f map pr ns nd rd rs dst MWF TE ME EXT
  cases TE with
  | tr_Econdition h1 h2 h3 =>
    obtain ⟨rs1, tm1, EX1, ME1, OTHER1, EXT1⟩ := H0 _ cs f _ _ _ _ _ rs MWF h1 ME EXT
    cases va with
    | true =>
      obtain ⟨rs2, tm2, EX2, ME2, RES2, OTHER2, EXT2⟩ := H2 _ cs f _ _ _ _ _ rs1 _ MWF h2 ME1 EXT1
      exact ⟨rs2, tm2, star_trans0 (Smallstep.plus_star _ _ _ _ EX1) EX2, ME2, RES2,
        by intro r h; rw [OTHER2 r h, OTHER1 r h], EXT2⟩
    | false =>
      obtain ⟨rs2, tm2, EX2, ME2, RES2, OTHER2, EXT2⟩ := H2 _ cs f _ _ _ _ _ rs1 _ MWF h3 ME1 EXT1
      exact ⟨rs2, tm2, star_trans0 (Smallstep.plus_star _ _ _ _ EX1) EX2, ME2, RES2,
        by intro r h; rw [OTHER2 r h, OTHER1 r h], EXT2⟩

theorem transl_expr_Elet_correct :
    ∀ (le : CminorSel.letenv) (a1 a2 : CminorSel.expr) (v1 v2 : val),
    CminorSel.eval_expr S ge sp e m le a1 v1 →
    transl_expr_prop tprog S sp e m le a1 v1 →
    CminorSel.eval_expr S ge sp e m (v1 :: le) a2 v2 →
    transl_expr_prop tprog S sp e m (v1 :: le) a2 v2 →
    transl_expr_prop tprog S sp e m le (CminorSel.Elet a1 a2) v2 := by
  intro le a1 a2 v1 v2 _ H0 _ H2 tm cs f map pr ns nd rd rs dst MWF TE ME EXT
  cases TE with
  | tr_Elet h1 h2 h3 h4 =>
    obtain ⟨rs1, tm1, EX1, ME1, RES1, OTHER1, EXT1⟩ := H0 _ cs f _ _ _ _ _ rs _ MWF h3 ME EXT
    have MWF' := add_letvar_wf _ _ h2 MWF h1
    have ME1' := match_env_bind_letvar _ _ _ _ _ _ ME1 RES1
    obtain ⟨rs2, tm2, EX2, ME2, RES2, OTHER2, EXT2⟩ := H2 _ cs f _ _ _ _ _ rs1 _ MWF' h4 ME1' EXT1
    refine ⟨rs2, tm2, star_trans0 EX1 EX2, ?_, RES2, ?_, EXT2⟩
    · cases dst with
      | none => exact match_env_unbind_letvar _ _ _ _ _ _ ME2
      | some id => exact match_env_unbind_letvar _ _ _ _ _ _ ME2
    · intro r h; rw [OTHER2 r h, OTHER1 r h]

theorem transl_expr_Eletvar_correct :
    ∀ (le : List val) (n : Nat) (v : val),
    le[n]? = some v →
    transl_expr_prop tprog S sp e m le (CminorSel.Eletvar n) v := by
  intro le n v H tm cs f map pr ns nd rd rs dst MWF TE ME EXT
  cases TE with
  | tr_Eletvar h1 h2 h3 =>
    exact transl_expr_move S sp e m MWF (MWF.map_wf_letvars_pos _ (nth_error_in _ _ _ h1)) ME EXT
      (match_env_find_letvar _ _ _ _ _ _ _ ME H h1) h2 h3

theorem eval_builtin_args_trivial :
    ∀ («ge» : RTL.genv) (rs : RTL.regset) sp m rl,
    Events.eval_builtin_args (Genv.to_senv «ge») (fun r => rs # r) sp m
      (List.map (@AST.builtin_arg.BA reg) rl) (rs ## rl) := by
  intro g rs sp m rl
  induction rl with
  | nil => exact .list_forall2_nil
  | cons r rl ih => exact .list_forall2_cons _ _ _ _ (.eval_BA _) ih

include TRANSL hS in
theorem transl_expr_Ebuiltin_correct :
    ∀ le ef al vl v,
    CminorSel.eval_exprlist S ge sp e m le al vl →
    transl_exprlist_prop tprog S sp e m le al vl →
    Events.external_call S ef ge vl m Events.E0 v m →
    transl_expr_prop tprog S sp e m le (CminorSel.Ebuiltin ef al) v := by
  intro le ef al vl v _ H0 H1 tm cs f map pr ns nd rd rs dst MWF TE ME EXT
  cases TE with
  | tr_Ebuiltin h1 h2 h3 h4 =>
    obtain ⟨rs1, tm1, EX1, ME1, RES1, OTHER1, EXT1⟩ := H0 _ cs f _ _ _ _ _ rs MWF h1 ME EXT
    obtain ⟨v', tm2, CALL', LD', EXT2⟩ := Events.external_call_mem_extends_props S hS _ _ _ _ _ _ _ _ _ H1 EXT1 RES1
    have POS := reg_map_ok_pos h3 MWF
    refine ⟨rs1 # rd <- v', tm2, ?_, match_env_update_dest _ _ _ _ _ _ _ _ LD' MWF h3 ME1,
      by rw [Regmap.gss _ POS]; exact LD', ?_, EXT2⟩
    · refine star_right0 EX1
        (.exec_Ibuiltin _ _ _ _ _ _ _ _ (.BR rd) _ _ _ _ _ h2
          (eval_builtin_args_trivial _ _ _ _ _) ?_)
      rw [senv_preserved_eq TRANSL]; exact CALL'
    · intro r h
      rw [Regmap.gso _ _ _ _ (by intro e'; subst e'; exact h4 h)]
      exact OTHER1 r h

include TRANSL hS in
theorem transl_expr_Eexternal_correct :
    ∀ le id sg al b ef vl v,
    Genv.find_symbol ge id = some b →
    Genv.find_funct_ptr ge b = some (AST.fundef.External ef) →
    (AST.ef_sig ef) = sg →
    CminorSel.eval_exprlist S ge sp e m le al vl →
    transl_exprlist_prop tprog S sp e m le al vl →
    Events.external_call S ef ge vl m Events.E0 v m →
    transl_expr_prop tprog S sp e m le (CminorSel.Eexternal id sg al) v := by
  intro le id sg al b ef vl v H H0 H1 _ H3 H4 tm cs f map pr ns nd rd rs dst MWF TE ME EXT
  cases TE with
  | tr_Eexternal h1 h2 h3 h4 =>
    obtain ⟨rs1, tm1, EX1, ME1, RES1, OTHER1, EXT1⟩ := H3 _ cs f _ _ _ _ _ rs MWF h1 ME EXT
    obtain ⟨v', tm2, CALL', LD', EXT2⟩ := Events.external_call_mem_extends_props S hS _ _ _ _ _ _ _ _ _ H4 EXT1 RES1
    obtain ⟨tf, TF, TR⟩ := function_ptr_translated TRANSL _ _ H0
    simp only [transl_fundef, AST.transf_partial_fundef] at TR
    cases TR
    have POS := reg_map_ok_pos h3 MWF
    have FN : RTL.find_function tge (.inr id) rs1 = some (AST.fundef.External ef) := by
      simp only [RTL.find_function]
      rw [symbols_preserved TRANSL, H]; exact TF
    refine ⟨rs1 # rd <- v', tm2, ?_, match_env_update_dest _ _ _ _ _ _ _ _ LD' MWF h3 ME1,
      by rw [Regmap.gss _ POS]; exact LD', ?_, EXT2⟩
    · have CALL'' := CALL'
      rw [← senv_preserved_eq TRANSL] at CALL''
      exact star_trans0 EX1 (Smallstep.star_step
        (.exec_Icall _ _ _ _ _ _ _ _ _ _ _ _ h2 FN (by subst H1; rfl))
        (Smallstep.star_step (.exec_function_external _ _ _ _ _ _ _ CALL'')
          (Smallstep.star_one _ _ _ _ (.exec_return _ _ _ _ _ _ _ _)) rfl) rfl)
    · intro r h
      rw [Regmap.gso _ _ _ _ (by intro e'; subst e'; exact h4 h)]
      exact OTHER1 r h

theorem transl_exprlist_Enil_correct :
    ∀ (le : CminorSel.letenv),
    transl_exprlist_prop tprog S sp e m le CminorSel.Enil [] := by
  intro le tm cs f map pr ns nd rl rs MWF TE ME EXT
  cases TE with
  | tr_Enil => exact ⟨rs, tm, .star_refl _, ME, .lessdef_list_nil, fun _ _ => rfl, EXT⟩

theorem transl_exprlist_Econs_correct :
    ∀ (le : CminorSel.letenv) (a1 : CminorSel.expr) (al : CminorSel.exprlist) (v1 : val)
           (vl : List val),
    CminorSel.eval_expr S ge sp e m le a1 v1 →
    transl_expr_prop tprog S sp e m le a1 v1 →
    CminorSel.eval_exprlist S ge sp e m le al vl →
    transl_exprlist_prop tprog S sp e m le al vl →
    transl_exprlist_prop tprog S sp e m le (CminorSel.Econs a1 al) (v1 :: vl) := by
  intro le a1 al v1 vl _ H0 _ H2 tm cs f map pr ns nd rl rs MWF TE ME EXT
  cases TE with
  | @tr_Econs _ _ _ _ _ _ r1 rl' _ h1 h2 =>
    obtain ⟨rs1, tm1, EX1, ME1, RES1, OTHER1, EXT1⟩ := H0 _ cs f _ _ _ _ _ rs _ MWF h1 ME EXT
    obtain ⟨rs2, tm2, EX2, ME2, RES2, OTHER2, EXT2⟩ := H2 _ cs f _ _ _ _ _ rs1 MWF h2 ME1 EXT1
    refine ⟨rs2, tm2, star_trans0 EX1 EX2, ME2, ?_, ?_, EXT2⟩
    · simp only [List.map_cons]
      exact .lessdef_list_cons (by rw [OTHER2 r1 (List.mem_cons_self ..)]; exact RES1) RES2
    · intro r h
      rw [OTHER2 r (List.mem_cons_of_mem _ h), OTHER1 r h]

theorem transl_condexpr_CEcond_correct :
    ∀ le cond al vl vb,
    CminorSel.eval_exprlist S ge sp e m le al vl →
    transl_exprlist_prop tprog S sp e m le al vl →
    eval_condition cond vl m = some vb →
    transl_condexpr_prop tprog S sp e m le (CminorSel.CEcond cond al) vb := by
  intro le cond al vl vb _ H0 H1 tm cs f map pr ns ntrue nfalse rs MWF TE ME EXT
  cases TE with
  | tr_CEcond h1 h2 =>
    obtain ⟨rs1, tm1, EX1, ME1, RES1, OTHER1, EXT1⟩ := H0 _ cs f _ _ _ _ _ rs MWF h1 ME EXT
    refine ⟨rs1, tm1, star_plus_trans0 EX1 (Smallstep.plus_one _ _ _ _
      (.exec_Icond _ _ _ _ _ _ _ _ _ _ _ _ h2 (eval_condition_lessdef _ _ _ _ _ _ RES1 EXT1 H1)
        rfl)), ME1, OTHER1, EXT1⟩

theorem transl_condexpr_CEcondition_correct :
    ∀ le a b c va v,
    CminorSel.eval_condexpr S ge sp e m le a va →
    transl_condexpr_prop tprog S sp e m le a va →
    CminorSel.eval_condexpr S ge sp e m le (if va then b else c) v →
    transl_condexpr_prop tprog S sp e m le (if va then b else c) v →
    transl_condexpr_prop tprog S sp e m le (CminorSel.CEcondition a b c) v := by
  intro le a b c va v _ H0 _ H2 tm cs f map pr ns ntrue nfalse rs MWF TE ME EXT
  cases TE with
  | tr_CEcondition h1 h2 h3 =>
    obtain ⟨rs1, tm1, EX1, ME1, OTHER1, EXT1⟩ := H0 _ cs f _ _ _ _ _ rs MWF h1 ME EXT
    cases va with
    | true =>
      obtain ⟨rs2, tm2, EX2, ME2, OTHER2, EXT2⟩ := H2 _ cs f _ _ _ _ _ rs1 MWF h2 ME1 EXT1
      exact ⟨rs2, tm2, plus_trans0 EX1 EX2, ME2, by intro r h; rw [OTHER2 r h, OTHER1 r h], EXT2⟩
    | false =>
      obtain ⟨rs2, tm2, EX2, ME2, OTHER2, EXT2⟩ := H2 _ cs f _ _ _ _ _ rs1 MWF h3 ME1 EXT1
      exact ⟨rs2, tm2, plus_trans0 EX1 EX2, ME2, by intro r h; rw [OTHER2 r h, OTHER1 r h], EXT2⟩

theorem transl_condexpr_CElet_correct :
    ∀ le a b v1 v2,
    CminorSel.eval_expr S ge sp e m le a v1 →
    transl_expr_prop tprog S sp e m le a v1 →
    CminorSel.eval_condexpr S ge sp e m (v1 :: le) b v2 →
    transl_condexpr_prop tprog S sp e m (v1 :: le) b v2 →
    transl_condexpr_prop tprog S sp e m le (CminorSel.CElet a b) v2 := by
  intro le a b v1 v2 _ H0 _ H2 tm cs f map pr ns ntrue nfalse rs MWF TE ME EXT
  cases TE with
  | tr_CElet h1 h2 h3 h4 =>
    obtain ⟨rs1, tm1, EX1, ME1, RES1, OTHER1, EXT1⟩ := H0 _ cs f _ _ _ _ _ rs _ MWF h3 ME EXT
    have MWF' := add_letvar_wf _ _ h2 MWF h1
    have ME1' := match_env_bind_letvar _ _ _ _ _ _ ME1 RES1
    obtain ⟨rs2, tm2, EX2, ME2, OTHER2, EXT2⟩ := H2 _ cs f _ _ _ _ _ rs1 MWF' h4 ME1' EXT1
    refine ⟨rs2, tm2, star_plus_trans0 EX1 EX2,
      match_env_unbind_letvar _ _ _ _ _ _ ME2, ?_, EXT2⟩
    intro r h; rw [OTHER2 r h, OTHER1 r h]

include TRANSL hS in
theorem transl_expr_correct :
    ∀ le a v,
    CminorSel.eval_expr S ge sp e m le a v →
    transl_expr_prop tprog S sp e m le a v := by
  intro le a v H
  exact CminorSel.eval_expr.rec
    (motive_1 := fun le a v _ => transl_expr_prop tprog S sp e m le a v)
    (motive_2 := fun le al vl _ => transl_exprlist_prop tprog S sp e m le al vl)
    (motive_3 := fun le a v _ => transl_condexpr_prop tprog S sp e m le a v)
    (fun le id v h => transl_expr_Evar_correct S sp e m le id v h)
    (fun le op al vl v h1 h2 ih => transl_expr_Eop_correct TRANSL S sp e m le op al vl v h1 ih h2)
    (fun le chunk addr al vl vaddr v h1 h2 h3 ih =>
      transl_expr_Eload_correct TRANSL S sp e m le chunk addr al vl vaddr v h1 ih h2 h3)
    (fun le a b c va v h1 h2 ih1 ih2 =>
      transl_expr_Econdition_correct S sp e m le a b c va v h1 ih1 h2 ih2)
    (fun le a b v1 v2 h1 h2 ih1 ih2 => transl_expr_Elet_correct S sp e m le a b v1 v2 h1 ih1 h2 ih2)
    (fun le n v h => transl_expr_Eletvar_correct S sp e m le n v h)
    (fun le ef al vl v h1 h2 ih =>
      transl_expr_Ebuiltin_correct TRANSL S hS sp e m le ef al vl v h1 ih h2)
    (fun le id sg al b ef vl v h1 h2 h3 h4 h5 ih =>
      transl_expr_Eexternal_correct TRANSL S hS sp e m le id sg al b ef vl v h1 h2 h3 h4 ih h5)
    (fun le => transl_exprlist_Enil_correct S sp e m le)
    (fun le a1 al v1 vl h1 h2 ih1 ih2 =>
      transl_exprlist_Econs_correct S sp e m le a1 al v1 vl h1 ih1 h2 ih2)
    (fun le cond al vl vb h1 h2 ih =>
      transl_condexpr_CEcond_correct S sp e m le cond al vl vb h1 ih h2)
    (fun le a b c va v h1 h2 ih1 ih2 =>
      transl_condexpr_CEcondition_correct S sp e m le a b c va v h1 ih1 h2 ih2)
    (fun le a b v1 v2 h1 h2 ih1 ih2 =>
      transl_condexpr_CElet_correct S sp e m le a b v1 v2 h1 ih1 h2 ih2)
    H

include TRANSL hS in
theorem transl_exprlist_correct :
    ∀ le a v,
    CminorSel.eval_exprlist S ge sp e m le a v →
    transl_exprlist_prop tprog S sp e m le a v := by
  intro le a v H
  exact CminorSel.eval_exprlist.rec
    (motive_1 := fun le a v _ => transl_expr_prop tprog S sp e m le a v)
    (motive_2 := fun le al vl _ => transl_exprlist_prop tprog S sp e m le al vl)
    (motive_3 := fun le a v _ => transl_condexpr_prop tprog S sp e m le a v)
    (fun le id v h => transl_expr_Evar_correct S sp e m le id v h)
    (fun le op al vl v h1 h2 ih => transl_expr_Eop_correct TRANSL S sp e m le op al vl v h1 ih h2)
    (fun le chunk addr al vl vaddr v h1 h2 h3 ih =>
      transl_expr_Eload_correct TRANSL S sp e m le chunk addr al vl vaddr v h1 ih h2 h3)
    (fun le a b c va v h1 h2 ih1 ih2 =>
      transl_expr_Econdition_correct S sp e m le a b c va v h1 ih1 h2 ih2)
    (fun le a b v1 v2 h1 h2 ih1 ih2 => transl_expr_Elet_correct S sp e m le a b v1 v2 h1 ih1 h2 ih2)
    (fun le n v h => transl_expr_Eletvar_correct S sp e m le n v h)
    (fun le ef al vl v h1 h2 ih =>
      transl_expr_Ebuiltin_correct TRANSL S hS sp e m le ef al vl v h1 ih h2)
    (fun le id sg al b ef vl v h1 h2 h3 h4 h5 ih =>
      transl_expr_Eexternal_correct TRANSL S hS sp e m le id sg al b ef vl v h1 h2 h3 h4 ih h5)
    (fun le => transl_exprlist_Enil_correct S sp e m le)
    (fun le a1 al v1 vl h1 h2 ih1 ih2 =>
      transl_exprlist_Econs_correct S sp e m le a1 al v1 vl h1 ih1 h2 ih2)
    (fun le cond al vl vb h1 h2 ih =>
      transl_condexpr_CEcond_correct S sp e m le cond al vl vb h1 ih h2)
    (fun le a b c va v h1 h2 ih1 ih2 =>
      transl_condexpr_CEcondition_correct S sp e m le a b c va v h1 ih1 h2 ih2)
    (fun le a b v1 v2 h1 h2 ih1 ih2 =>
      transl_condexpr_CElet_correct S sp e m le a b v1 v2 h1 ih1 h2 ih2)
    H

include TRANSL hS in
theorem transl_condexpr_correct :
    ∀ le a v,
    CminorSel.eval_condexpr S ge sp e m le a v →
    transl_condexpr_prop tprog S sp e m le a v := by
  intro le a v H
  exact CminorSel.eval_condexpr.rec
    (motive_1 := fun le a v _ => transl_expr_prop tprog S sp e m le a v)
    (motive_2 := fun le al vl _ => transl_exprlist_prop tprog S sp e m le al vl)
    (motive_3 := fun le a v _ => transl_condexpr_prop tprog S sp e m le a v)
    (fun le id v h => transl_expr_Evar_correct S sp e m le id v h)
    (fun le op al vl v h1 h2 ih => transl_expr_Eop_correct TRANSL S sp e m le op al vl v h1 ih h2)
    (fun le chunk addr al vl vaddr v h1 h2 h3 ih =>
      transl_expr_Eload_correct TRANSL S sp e m le chunk addr al vl vaddr v h1 ih h2 h3)
    (fun le a b c va v h1 h2 ih1 ih2 =>
      transl_expr_Econdition_correct S sp e m le a b c va v h1 ih1 h2 ih2)
    (fun le a b v1 v2 h1 h2 ih1 ih2 => transl_expr_Elet_correct S sp e m le a b v1 v2 h1 ih1 h2 ih2)
    (fun le n v h => transl_expr_Eletvar_correct S sp e m le n v h)
    (fun le ef al vl v h1 h2 ih =>
      transl_expr_Ebuiltin_correct TRANSL S hS sp e m le ef al vl v h1 ih h2)
    (fun le id sg al b ef vl v h1 h2 h3 h4 h5 ih =>
      transl_expr_Eexternal_correct TRANSL S hS sp e m le id sg al b ef vl v h1 h2 h3 h4 ih h5)
    (fun le => transl_exprlist_Enil_correct S sp e m le)
    (fun le a1 al v1 vl h1 h2 ih1 ih2 =>
      transl_exprlist_Econs_correct S sp e m le a1 al v1 vl h1 ih1 h2 ih2)
    (fun le cond al vl vb h1 h2 ih =>
      transl_condexpr_CEcond_correct S sp e m le cond al vl vb h1 ih h2)
    (fun le a b c va v h1 h2 ih1 ih2 =>
      transl_condexpr_CEcondition_correct S sp e m le a b c va v h1 ih1 h2 ih2)
    (fun le a b v1 v2 h1 h2 ih1 ih2 =>
      transl_condexpr_CElet_correct S sp e m le a b v1 v2 h1 ih1 h2 ih2)
    H

/-! Exit expressions. -/

variable (tprog) in
def transl_exitexpr_prop
     (le : CminorSel.letenv) (a : CminorSel.exitexpr) (x : Nat) : Prop :=
  ∀ tm cs f map ns nexits rs
    (_MWF : map_wf map)
    (_TE : tr_exitexpr f.fn_code map a ns nexits)
    (_ME : match_env map e le rs)
    (_EXT : Mem.«extends» m tm),
  ∃ nd, ∃ rs', ∃ tm',
     Smallstep.star (RTL.step S) tge (.State cs f sp ns rs tm) Events.E0 (.State cs f sp nd rs' tm')
  ∧ nexits[x]? = some nd
  ∧ match_env map e le rs'
  ∧ Mem.«extends» m tm'

-- Lean: Rocq's `inv RES1` on `Val.lessdef (Vint n) v`.
private theorem lessdef_vint {n : I32} {v : val} (H : Val.lessdef (.Vint n) v) : v = .Vint n := by
  cases H; rfl

include TRANSL hS in
theorem transl_exitexpr_correct :
    ∀ le a x,
    CminorSel.eval_exitexpr S ge sp e m le a x →
    transl_exitexpr_prop tprog S sp e m le a x := by
  intro le a x H
  induction H with
  | eval_XEexit le x =>
    intro tm cs f map ns nexits rs MWF TE ME EXT
    cases TE with
    | tr_XEcond h => exact ⟨ns, rs, tm, .star_refl _, h, ME, EXT⟩
  | eval_XEjumptable le a tbl n x h1 h2 =>
    intro tm cs f map ns nexits rs MWF TE ME EXT
    cases TE with
    | tr_XEjumptable h3 h4 h5 =>
      obtain ⟨nd, A, B⟩ := h3 _ _ h2
      obtain ⟨rs1, tm1, EXEC1, ME1, RES1, _, EXT1⟩ :=
        transl_expr_correct TRANSL S hS sp e m _ _ _ h1 tm cs f map [] ns _ _ rs none MWF h4 ME EXT
      exact ⟨nd, rs1, tm1, star_right0 EXEC1 (.exec_Ijumptable _ _ _ _ _ _ _ _ _ _ h5
        (lessdef_vint RES1) A), B,
        ME1, EXT1⟩
  | eval_XEcondition le a b c va x h1 _ IH =>
    intro tm cs f map ns nexits rs MWF TE ME EXT
    cases TE with
    | tr_XEcondition h3 h4 h5 =>
      obtain ⟨rs1, tm1, EXEC1, ME1, _, EXT1⟩ :=
        transl_condexpr_correct TRANSL S hS sp e m _ _ _ h1 tm cs f map [] ns _ _ rs MWF h3 ME EXT
      cases va with
      | true =>
        obtain ⟨nd, rs2, tm2, EXEC2, EXIT2, ME2, EXT2⟩ := IH tm1 cs f map _ nexits rs1 MWF h4 ME1 EXT1
        exact ⟨nd, rs2, tm2, star_trans0 (Smallstep.plus_star _ _ _ _ EXEC1) EXEC2, EXIT2, ME2, EXT2⟩
      | false =>
        obtain ⟨nd, rs2, tm2, EXEC2, EXIT2, ME2, EXT2⟩ := IH tm1 cs f map _ nexits rs1 MWF h5 ME1 EXT1
        exact ⟨nd, rs2, tm2, star_trans0 (Smallstep.plus_star _ _ _ _ EXEC1) EXEC2, EXIT2, ME2, EXT2⟩
  | eval_XElet le a b v x h1 _ IH =>
    intro tm cs f map ns nexits rs MWF TE ME EXT
    cases TE with
    | tr_XElet h3 h4 h5 h6 =>
      obtain ⟨rs1, tm1, EXEC1, ME1, RES1, _, EXT1⟩ :=
        transl_expr_correct TRANSL S hS sp e m _ _ _ h1 tm cs f map [] ns _ _ rs none MWF h5 ME EXT
      have MWF' := add_letvar_wf _ _ h4 MWF h3
      obtain ⟨nd, rs2, tm2, EXEC2, EXIT2, ME2, EXT2⟩ := IH tm1 cs f _ _ nexits rs1 MWF' h6
        (match_env_bind_letvar _ _ _ _ _ _ ME1 RES1) EXT1
      exact ⟨nd, rs2, tm2, star_trans0 EXEC1 EXEC2, EXIT2,
        match_env_unbind_letvar _ _ _ _ _ _ ME2, EXT2⟩

/-! Builtin arguments. -/

theorem eval_exprlist_append :
    ∀ le al1 vl1 al2 vl2,
    CminorSel.eval_exprlist S ge sp e m le (exprlist_of_expr_list al1) vl1 →
    CminorSel.eval_exprlist S ge sp e m le (exprlist_of_expr_list al2) vl2 →
    CminorSel.eval_exprlist S ge sp e m le (exprlist_of_expr_list (al1 ++ al2)) (vl1 ++ vl2) := by
  intro le al1
  induction al1 with
  | nil =>
    intro vl1 al2 vl2 E1 E2
    cases E1
    exact E2
  | cons a al1 IH =>
    intro vl1 al2 vl2 E1 E2
    cases E1 with
    | eval_Econs _ _ _ v1 vl h1 h2 =>
      exact .eval_Econs _ _ _ _ _ h1 (IH _ _ _ h2 E2)

theorem invert_eval_builtin_arg :
    ∀ a v,
    CminorSel.eval_builtin_arg S ge sp e m a v →
    ∃ vl,
       CminorSel.eval_exprlist S ge sp e m [] (exprlist_of_expr_list (AST.params_of_builtin_arg a)) vl
    ∧ Events.eval_builtin_arg (Genv.to_senv ge) (fun v => v) sp m (convert_builtin_arg a vl).1 v
    ∧ (∀ vl', convert_builtin_arg a (vl ++ vl') = ((convert_builtin_arg a vl).1, vl')) := by
  intro a v H
  induction H with
  | eval_BA a v h =>
    refine ⟨[v], .eval_Econs _ _ _ _ _ h (.eval_Enil _), .eval_BA _, fun vl' => rfl⟩
  | eval_BA_int n => exact ⟨[], .eval_Enil _, .eval_BA_int _, fun vl' => rfl⟩
  | eval_BA_long n => exact ⟨[], .eval_Enil _, .eval_BA_long _, fun vl' => rfl⟩
  | eval_BA_float n => exact ⟨[], .eval_Enil _, .eval_BA_float _, fun vl' => rfl⟩
  | eval_BA_single n => exact ⟨[], .eval_Enil _, .eval_BA_single _, fun vl' => rfl⟩
  | eval_BA_loadstack chunk ofs v h =>
    exact ⟨[], .eval_Enil _, .eval_BA_loadstack _ _ _ h, fun vl' => rfl⟩
  | eval_BA_addrstack ofs => exact ⟨[], .eval_Enil _, .eval_BA_addrstack _, fun vl' => rfl⟩
  | eval_BA_loadglobal chunk id ofs v h =>
    exact ⟨[], .eval_Enil _, .eval_BA_loadglobal _ _ _ _ h, fun vl' => rfl⟩
  | eval_BA_addrglobal id ofs => exact ⟨[], .eval_Enil _, .eval_BA_addrglobal _ _, fun vl' => rfl⟩
  | eval_BA_splitlong a1 a2 v1 v2 h1 h2 =>
    exact ⟨[v1, v2], .eval_Econs _ _ _ _ _ h1 (.eval_Econs _ _ _ _ _ h2 (.eval_Enil _)),
      .eval_BA_splitlong _ _ _ _ (.eval_BA _) (.eval_BA _), fun vl' => rfl⟩
  | eval_BA_addptr a1 v1 a2 v2 _ _ IH1 IH2 =>
    obtain ⟨vl1, A1, B1, C1⟩ := IH1
    obtain ⟨vl2, A2, B2, C2⟩ := IH2
    refine ⟨vl1 ++ vl2, eval_exprlist_append S sp e m _ _ _ _ _ A1 A2, ?_, ?_⟩
    · simp only [convert_builtin_arg]
      rw [C1 vl2]
      simp only
      rw [show convert_builtin_arg a2 vl2 = ((convert_builtin_arg a2 vl2).1, []) by
        simpa using C2 []]
      exact .eval_BA_addptr _ _ _ _ B1 B2
    · intro vl'
      simp only [convert_builtin_arg]
      rw [List.append_assoc, C1 (vl2 ++ vl'), C1 vl2]
      simp only
      rw [C2 vl']

theorem invert_eval_builtin_args :
    ∀ al vl,
    list_forall2 (CminorSel.eval_builtin_arg S ge sp e m) al vl →
    ∃ vl',
       CminorSel.eval_exprlist S ge sp e m [] (exprlist_of_expr_list (AST.params_of_builtin_args al)) vl'
    ∧ Events.eval_builtin_args (Genv.to_senv ge) (fun v => v) sp m (convert_builtin_args al vl') vl := by
  intro al vl H
  induction H with
  | list_forall2_nil => exact ⟨[], .eval_Enil _, .list_forall2_nil⟩
  | list_forall2_cons a1 al b1 bl h1 _ IH =>
    obtain ⟨vl1, A, B, C⟩ := invert_eval_builtin_arg S sp e m _ _ h1
    obtain ⟨vl2, D, E⟩ := IH
    refine ⟨vl1 ++ vl2, eval_exprlist_append S sp e m _ _ _ _ _ A D, ?_⟩
    simp only [convert_builtin_args]
    rw [C vl2]
    exact .list_forall2_cons _ _ _ _ B E

theorem transl_eval_builtin_arg :
    ∀ rs a vl rl v,
    Val.lessdef_list vl (rs ## rl) →
    Events.eval_builtin_arg (Genv.to_senv ge) (fun v => v) sp m (convert_builtin_arg a vl).1 v →
    ∃ v',
       Events.eval_builtin_arg (Genv.to_senv ge) (fun r => rs # r) sp m (convert_builtin_arg a rl).1 v'
    ∧ Val.lessdef v v'
    ∧ Val.lessdef_list (convert_builtin_arg a vl).2 (rs ## (convert_builtin_arg a rl).2) := by
  intro rs a
  induction a with
  | BA x =>
    intro vl rl v LD EV
    cases rl with
    | nil =>
      cases LD
      simp only [convert_builtin_arg] at EV ⊢
      cases EV
      exact ⟨_, .eval_BA_int _, .lessdef_refl _, .lessdef_list_nil⟩
    | cons r rl =>
      cases LD with
      | lessdef_list_cons h1 h2 =>
        simp only [convert_builtin_arg] at EV ⊢
        cases EV
        exact ⟨rs # r, .eval_BA _, h1, h2⟩
  | BA_splitlong hi lo IH1 IH2 =>
    intro vl rl v LD EV
    simp only [convert_builtin_arg] at EV ⊢
    cases EV with
    | eval_BA_splitlong _ _ v1 v2 E1 E2 =>
      obtain ⟨v1', A1, B1, C1⟩ := IH1 _ _ _ LD E1
      obtain ⟨v2', A2, B2, C2⟩ := IH2 _ _ _ C1 E2
      exact ⟨Val.longofwords v1' v2', .eval_BA_splitlong _ _ _ _ A1 A2,
        Val.longofwords_lessdef _ _ _ _ B1 B2, C2⟩
  | BA_addptr a1 a2 IH1 IH2 =>
    intro vl rl v LD EV
    simp only [convert_builtin_arg] at EV ⊢
    cases EV with
    | eval_BA_addptr _ _ v1 v2 E1 E2 =>
      obtain ⟨v1', A1, B1, C1⟩ := IH1 _ _ _ LD E1
      obtain ⟨v2', A2, B2, C2⟩ := IH2 _ _ _ C1 E2
      refine ⟨_, .eval_BA_addptr _ _ _ _ A1 A2, ?_, C2⟩
      cases Archi.ptr64
      · exact Val.add_lessdef _ _ _ _ B1 B2
      · exact Val.addl_lessdef _ _ _ _ B1 B2
  | _ =>
    intro vl rl v LD EV
    simp only [convert_builtin_arg] at EV ⊢
    cases EV <;> exact ⟨_, by constructor <;> assumption, .lessdef_refl _, LD⟩

theorem transl_eval_builtin_args :
    ∀ rs al vl1 rl vl,
    Val.lessdef_list vl1 (rs ## rl) →
    Events.eval_builtin_args (Genv.to_senv ge) (fun v => v) sp m (convert_builtin_args al vl1) vl →
    ∃ vl',
       Events.eval_builtin_args (Genv.to_senv ge) (fun r => rs # r) sp m (convert_builtin_args al rl) vl'
    ∧ Val.lessdef_list vl vl' := by
  intro rs al
  induction al with
  | nil =>
    intro vl1 rl vl LD EV
    cases EV
    exact ⟨[], .list_forall2_nil, .lessdef_list_nil⟩
  | cons a al IH =>
    intro vl1 rl vl LD EV
    simp only [convert_builtin_args] at EV ⊢
    cases EV with
    | list_forall2_cons _ _ v1 vl' h1 h2 =>
      obtain ⟨v1', A1, B1, C1⟩ := transl_eval_builtin_arg (prog := prog) sp m rs a _ _ _ LD h1
      obtain ⟨vl'', A2, B2⟩ := IH _ _ _ C1 h2
      exact ⟨v1' :: vl'', .list_forall2_cons _ _ _ _ A1 A2, .lessdef_list_cons B1 B2⟩

end CORRECTNESS_EXPR

/-! ## Measure over CminorSel states -/

-- Rocq: Local Open Scope nat_scope.

def size_stmt (s : CminorSel.stmt) : Nat :=
  match s with
  | .Sskip => 0
  | .Sseq s1 s2 => (size_stmt s1 + size_stmt s2 + 1)
  | .Sifthenelse _c s1 s2 => (size_stmt s1 + size_stmt s2 + 1)
  | .Sloop s1 => (size_stmt s1 + 1)
  | .Sblock s1 => (size_stmt s1 + 1)
  | .Sexit _n => 0
  | .Slabel _lbl s1 => (size_stmt s1 + 1)
  | _ => 1

def size_cont (k : CminorSel.cont) : Nat :=
  match k with
  | .Kseq s k1 => (size_stmt s + size_cont k1 + 1)
  | .Kblock k1 => (size_cont k1 + 1)
  | _ => 0

def measure_state (S : CminorSel.state) : Nat × Nat :=
  match S with
  | .State _ s k _ _ _ => (size_stmt s + size_cont k, size_stmt s)
  | _                  => (0, 0)

def lt_state (S1 S2 : CminorSel.state) : Prop :=
  lex_ord (· < ·) (· < ·) (measure_state S1) (measure_state S2)

theorem lt_state_intro :
    ∀ f1 s1 k1 sp1 e1 m1 f2 s2 k2 sp2 e2 m2,
    size_stmt s1 + size_cont k1 < size_stmt s2 + size_cont k2
    ∨ (size_stmt s1 + size_cont k1 = size_stmt s2 + size_cont k2
        ∧ size_stmt s1 < size_stmt s2) →
    lt_state (CminorSel.state.State f1 s1 k1 sp1 e1 m1)
             (CminorSel.state.State f2 s2 k2 sp2 e2 m2) := by
  intro f1 s1 k1 sp1 e1 m1 f2 s2 k2 sp2 e2 m2 H
  unfold lt_state
  simp only [measure_state]
  rcases H with A | ⟨A, B⟩
  · exact .lex_ord_left _ _ _ _ A
  · rw [A]; exact .lex_ord_right _ _ _ B

-- Rocq: Ltac Lt_state := apply lt_state_intro; simpl; try lia.

theorem lt_state_wf :
    WellFounded lt_state :=
  InvImage.wf measure_state (wf_lex_ord _ _ Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

/-! ## Semantic preservation for the translation of statements -/

/-- The simulation diagram for the translation of statements
  and functions is a "star" diagram of the form:
```
           I                         I
     S1 ------- R1             S1 ------- R1
     |          |              |          |
   t |        + | t      or  t |        * | t    and |S2| < |S1|
     v          v              v          |
     S2 ------- R2             S2 ------- R2
           I                         I
```
  where `I` is the `match_states` predicate defined below.  It includes:
- Agreement between the Cminor statement under consideration and
  the current program point in the RTL control-flow graph,
  as captured by the `tr_stmt` predicate.
- Agreement between the Cminor continuation and the RTL control-flow
  graph and call stack, as captured by the `tr_cont` predicate below.
- Agreement between Cminor environments and RTL register environments,
  as captured by `match_envs`. -/
inductive tr_fun (tf : RTL.function) (map : mapping) (f : CminorSel.function)
                     (ngoto : labelmap) (nret : RTL.node) (rret : Option reg) : Prop where
  | tr_fun_intro : ∀ {nentry r},
      rret = ret_reg f.fn_sig r →
      tr_stmt tf.fn_code map f.fn_body nentry nret [] ngoto nret rret →
      tf.fn_stacksize = f.fn_stackspace →
      tr_fun tf map f ngoto nret rret

export tr_fun (tr_fun_intro)

mutual

inductive tr_cont : RTL.code → mapping →
                   CminorSel.cont → RTL.node → List RTL.node → labelmap → RTL.node → Option reg →
                   List RTL.stackframe → Prop where
  | tr_Kseq : ∀ {c map s k nd nexits ngoto nret rret cs n},
      tr_stmt c map s nd n nexits ngoto nret rret →
      tr_cont c map k n nexits ngoto nret rret cs →
      tr_cont c map (.Kseq s k) nd nexits ngoto nret rret cs
  | tr_Kblock : ∀ {c map k nd nexits ngoto nret rret cs},
      tr_cont c map k nd nexits ngoto nret rret cs →
      tr_cont c map (.Kblock k) nd (nd :: nexits) ngoto nret rret cs
  | tr_Kstop : ∀ {c map ngoto nret rret cs},
      (c ! nret) = some (.Ireturn rret) →
      match_stacks .Kstop cs →
      tr_cont c map .Kstop nret [] ngoto nret rret cs
  | tr_Kcall : ∀ {c map optid f sp e k ngoto nret rret cs},
      (c ! nret) = some (.Ireturn rret) →
      match_stacks (.Kcall optid f sp e k) cs →
      tr_cont c map (.Kcall optid f sp e k) nret [] ngoto nret rret cs

inductive match_stacks : CminorSel.cont → List RTL.stackframe → Prop where
  | match_stacks_stop :
      match_stacks .Kstop []
  | match_stacks_call : ∀ {optid f sp e k r tf n rs cs map nexits ngoto nret rret},
      map_wf map →
      tr_fun tf map f ngoto nret rret →
      match_env map e [] rs →
      reg_map_ok map r optid →
      tr_cont tf.fn_code map k n nexits ngoto nret rret cs →
      match_stacks (.Kcall optid f sp e k) (.Stackframe r tf sp n rs :: cs)

end

export tr_cont (tr_Kseq tr_Kblock tr_Kstop tr_Kcall)
export match_stacks (match_stacks_stop match_stacks_call)

-- Lean: `more_likely` (Rocq's extraction parameter) is an explicit parameter of `match_states`
-- (its constructor `match_callstate` mentions `transl_fundef`).
variable (more_likely) in
inductive match_states : CminorSel.state → RTL.state → Prop where
  | match_state :
      ∀ {f s k sp e m tm cs tf ns rs map ncont nexits ngoto nret rret}
        (_MWF : map_wf map)
        (_TS : tr_stmt tf.fn_code map s ns ncont nexits ngoto nret rret)
        (_TF : tr_fun tf map f ngoto nret rret)
        (_TK : tr_cont tf.fn_code map k ncont nexits ngoto nret rret cs)
        (_ME : match_env map e [] rs)
        (_MEXT : Mem.«extends» m tm),
      match_states (.State f s k sp e m)
                   (.State cs tf sp ns rs tm)
  | match_callstate :
      ∀ {f args targs k m tm cs tf}
        (_TF : transl_fundef more_likely f = Errors.OK tf)
        (_MS : match_stacks k cs)
        (_LD : Val.lessdef_list args targs)
        (_MEXT : Mem.«extends» m tm),
      match_states (.Callstate f args k m)
                   (.Callstate cs tf targs tm)
  | match_returnstate :
      ∀ {v tv k m tm cs}
        (_MS : match_stacks k cs)
        (_LD : Val.lessdef v tv)
        (_MEXT : Mem.«extends» m tm),
      match_states (.Returnstate v k m)
                   (.Returnstate cs tv tm)

export match_states (match_state match_callstate match_returnstate)

theorem match_stacks_call_cont :
    ∀ c map k ncont nexits ngoto nret rret cs,
    tr_cont c map k ncont nexits ngoto nret rret cs →
    match_stacks (CminorSel.call_cont k) cs ∧ (c ! nret) = some (.Ireturn rret) := by
  intro c map k ncont nexits ngoto nret rret cs H
  exact tr_cont.rec
    (motive_1 := fun c _ k _ _ _ nret rret cs _ =>
      match_stacks (CminorSel.call_cont k) cs ∧ (c ! nret) = some (.Ireturn rret))
    (motive_2 := fun _ _ _ => True)
    (fun _ _ IH => IH) (fun _ IH => IH) (fun h1 h2 _ => ⟨h2, h1⟩) (fun h1 h2 _ => ⟨h2, h1⟩)
    trivial (fun _ _ _ _ _ _ => trivial) H

theorem tr_cont_call_cont :
    ∀ c map k ncont nexits ngoto nret rret cs,
    tr_cont c map k ncont nexits ngoto nret rret cs →
    tr_cont c map (CminorSel.call_cont k) nret [] ngoto nret rret cs := by
  intro c map k ncont nexits ngoto nret rret cs H
  exact tr_cont.rec
    (motive_1 := fun c map k _ _ ngoto nret rret cs _ =>
      tr_cont c map (CminorSel.call_cont k) nret [] ngoto nret rret cs)
    (motive_2 := fun _ _ _ => True)
    (fun _ _ IH => IH) (fun _ IH => IH) (fun h1 h2 _ => .tr_Kstop h1 h2)
    (fun h1 h2 _ => .tr_Kcall h1 h2)
    trivial (fun _ _ _ _ _ _ => trivial) H

theorem tr_find_label :
    ∀ c map lbl n (ngoto : labelmap) nret rret s' k' cs,
    (ngoto ! lbl) = some n →
    ∀ s k ns1 nd1 nexits1,
    CminorSel.find_label lbl s k = some (s', k') →
    tr_stmt c map s ns1 nd1 nexits1 ngoto nret rret →
    tr_cont c map k nd1 nexits1 ngoto nret rret cs →
    ∃ ns2, ∃ nd2, ∃ nexits2,
       (c ! n) = some (.Inop ns2)
    ∧ tr_stmt c map s' ns2 nd2 nexits2 ngoto nret rret
    ∧ tr_cont c map k' nd2 nexits2 ngoto nret rret cs := by
  intro c map lbl n ngoto nret rret s' k' cs H s
  induction s with
  | Sseq s1 s2 IHs1 IHs2 =>
    intro k ns1 nd1 nexits1 H0 H1 H2
    simp only [CminorSel.find_label] at H0
    cases H1 with
    | tr_Sseq h1 h2 =>
      revert H0
      cases E : CminorSel.find_label lbl s1 (.Kseq s2 k) with
      | some p => intro H0; cases H0; exact IHs1 _ _ _ _ E h2 (.tr_Kseq h1 H2)
      | none => intro H0; exact IHs2 _ _ _ _ H0 h1 H2
  | Sifthenelse c0 s1 s2 IHs1 IHs2 =>
    intro k ns1 nd1 nexits1 H0 H1 H2
    simp only [CminorSel.find_label] at H0
    cases H1 with
    | tr_Sifthenelse h1 h2 _ =>
      revert H0
      cases E : CminorSel.find_label lbl s1 k with
      | some p => intro H0; cases H0; exact IHs1 _ _ _ _ E h1 H2
      | none => intro H0; exact IHs2 _ _ _ _ H0 h2 H2
  | Sloop s1 IHs =>
    intro k ns1 nd1 nexits1 H0 H1 H2
    simp only [CminorSel.find_label] at H0
    cases H1 with
    | tr_Sloop h1 h2 h3 =>
      exact IHs _ _ _ _ H0 h1 (.tr_Kseq (.tr_Sloop h1 h3 h3) H2)
  | Sblock s1 IHs =>
    intro k ns1 nd1 nexits1 H0 H1 H2
    simp only [CminorSel.find_label] at H0
    cases H1 with
    | tr_Sblock h1 => exact IHs _ _ _ _ H0 h1 (.tr_Kblock H2)
  | Slabel l s1 IHs =>
    intro k ns1 nd1 nexits1 H0 H1 H2
    simp only [CminorSel.find_label] at H0
    cases H1 with
    | tr_Slabel h1 h2 h3 =>
      by_cases E : lbl = l
      · subst E
        simp only [if_true] at H0
        cases H0
        rw [H] at h1; cases h1
        exact ⟨ns1, nd1, nexits1, h2, h3, H2⟩
      · simp only [E, if_false] at H0
        exact IHs _ _ _ _ H0 h3 H2
  | _ =>
    intro k ns1 nd1 nexits1 H0
    simp [CminorSel.find_label] at H0

-- Lean: the stack size component of `tr_fun` (Rocq's `inv TF`).
private theorem tr_fun_stacksize {tf map f ngoto nret rret}
    (TF : tr_fun tf map f ngoto nret rret) : tf.fn_stacksize = f.fn_stackspace := by
  cases TF with | tr_fun_intro _ _ h => exact h

-- Lean: Rocq's `replace (rs'' ## rl) with (rs' ## rl)` by `list_map_exten`.
private theorem lessdef_list_exten {vl : List val} {rs rs' : RTL.regset} {rl : List reg}
    (C : Val.lessdef_list vl (rs ## rl)) (K : ∀ r, r ∈ rl → rs' # r = rs # r) :
    Val.lessdef_list vl (rs' ## rl) := by
  have : rs' ## rl = rs ## rl := List.map_congr_left (fun r h => K r h)
  rw [this]; exact C

-- Lean: the function called through a register (Rocq's `exploit functions_translated` and the
-- `inv` of `Val.lessdef` on the callee value).
include TRANSL in
private theorem find_function_translated_inl {rs : RTL.regset} {r : reg} {vf : val}
    {fd : CminorSel.fundef} (LD : Val.lessdef vf (rs # r)) (FF : Genv.find_funct ge vf = some fd) :
    ∃ tf, RTL.find_function tge (.inl r) rs = some tf ∧ transl_fundef more_likely fd = Errors.OK tf := by
  obtain ⟨tf, P, Q⟩ := functions_translated TRANSL _ _ FF
  refine ⟨tf, ?_, Q⟩
  simp only [RTL.find_function]
  cases LD with
  | lessdef_refl => exact P
  | lessdef_undef => simp [Genv.find_funct] at FF

-- Lean: the function called through a symbol.
include TRANSL in
private theorem find_function_translated_inr {rs : RTL.regset} {id : AST.ident} {b : block}
    {fd : CminorSel.fundef} (FS : Genv.find_symbol ge id = some b)
    (FF : Genv.find_funct ge (.Vptr b Ptrofs.zero) = some fd) :
    ∃ tf, RTL.find_function tge (.inr id) rs = some tf ∧ transl_fundef more_likely fd = Errors.OK tf := by
  obtain ⟨tf, P, Q⟩ := functions_translated TRANSL _ _ FF
  refine ⟨tf, ?_, Q⟩
  simp only [RTL.find_function]
  rw [symbols_preserved TRANSL, FS]
  rw [Genv.find_funct_find_funct_ptr] at P; exact P

-- Rocq: `Ltac Lt_state := apply lt_state_intro; simpl; try lia.`
local macro "Lt_state" : tactic =>
  `(tactic| (apply lt_state_intro; simp only [size_stmt, size_cont]; omega))

-- Lean: the external call of the target program (the symbol environments are equal).
include TRANSL in
private theorem external_call_tge {ef : AST.external_function} {vl : List val} {m1 : Mem.mem}
    {t : Events.trace} {v : val} {m2 : Mem.mem} (H : Events.external_call S ef (Genv.to_senv ge) vl m1 t v m2) :
    Events.external_call S ef (Genv.to_senv tge) vl m1 t v m2 := by
  rw [senv_preserved_eq TRANSL]; exact H

include TRANSL hS in
theorem transl_step_correct :
    ∀ S1 t S2, CminorSel.step S ge S1 t S2 →
    ∀ R1, match_states more_likely S1 R1 →
    ∃ R2,
    (Smallstep.plus (RTL.step S) tge R1 t R2 ∨
      (Smallstep.star (RTL.step S) tge R1 t R2 ∧ lt_state S2 S1))
    ∧ match_states more_likely S2 R2 := by
  intro S1 t S2 H R1 MSTATE
  cases H with
  | step_skip_seq f s k sp e m =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS
      cases TK with
      | tr_Kseq h1 h2 =>
        exact ⟨_, .inr ⟨.star_refl _, by Lt_state⟩, .match_state MWF h1 TF h2 ME MEXT⟩
  | step_skip_block f k sp e m =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS
      cases TK with
      | tr_Kblock h1 =>
        exact ⟨_, .inr ⟨.star_refl _, by Lt_state⟩, .match_state MWF .tr_Sskip TF h1 ME MEXT⟩
  | step_skip_call f k sp e m m' h1 h2 =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS
      have SZ := tr_fun_stacksize TF
      obtain ⟨tm', B1, B2⟩ := Mem.free_parallel_extends _ _ _ _ _ _ MEXT h2
      cases k with
      | Kstop =>
        cases TK with
        | tr_Kstop h3 h4 =>
          exact ⟨_, .inl (Smallstep.plus_one _ _ _ _
            (.exec_Ireturn _ _ _ _ _ _ _ _ h3 (by rw [SZ]; exact B1))),
            .match_returnstate h4 (.lessdef_undef _) B2⟩
      | Kcall =>
        cases TK with
        | tr_Kcall h3 h4 =>
          exact ⟨_, .inl (Smallstep.plus_one _ _ _ _
            (.exec_Ireturn _ _ _ _ _ _ _ _ h3 (by rw [SZ]; exact B1))),
            .match_returnstate h4 (.lessdef_undef _) B2⟩
      | Kseq => exact absurd h1 (by simp [CminorSel.is_call_cont])
      | Kblock => exact absurd h1 (by simp [CminorSel.is_call_cont])
  | step_assign f id a k sp e m v h =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Sassign h1 h2 =>
        obtain ⟨rs', tm', A, B, _, _, E⟩ :=
          transl_expr_correct TRANSL S hS sp e m _ _ _ h _ _ _ _ _ _ _ _ _ _ MWF h2 ME MEXT
        exact ⟨_, .inr ⟨A, by Lt_state⟩, .match_state MWF .tr_Sskip TF TK B E⟩
  | step_store f chunk addr al b k sp e m vl v vaddr m' h1 h2 h3 h4 =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Sstore h5 h6 h7 =>
        obtain ⟨rs', tm', A, B, C, _, E⟩ :=
          transl_exprlist_correct TRANSL S hS sp e m _ _ _ h1 _ _ _ _ _ _ _ _ _ MWF h5 ME MEXT
        obtain ⟨rs'', tm'', F, G, J, K, L⟩ :=
          transl_expr_correct TRANSL S hS sp e m _ _ _ h2 _ _ _ _ _ _ _ _ _ _ MWF h6 B E
        have X := lessdef_list_exten C K
        obtain ⟨vaddr', ADDR, LDa⟩ := eval_addressing_lessdef _ _ _ _ _ _ X h3
        obtain ⟨tm3, ST, EXT'⟩ := Mem.storev_extends _ _ _ _ _ _ _ _ L h4
          LDa J
        refine ⟨_, .inl (Smallstep.plus_right _ _ _ _ _ _ _ (star_trans0 A F)
          (.exec_Istore _ _ _ _ _ _ _ _ _ _ _ vaddr' _ h7 ?_ ST) rfl), ?_⟩
        · rw [eval_addressing_preserved (symbols_preserved TRANSL)]; exact ADDR
        · exact .match_state MWF .tr_Sskip TF TK G EXT'
  | step_call f optid sig a bl k sp e m vf vargs fd h1 h2 h3 h4 =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Scall h5 h6 h7 h8 =>
        cases h1 with
        | eval_eos_e _ _ hb =>
          obtain ⟨rs', tm', A, B, C, _, X⟩ :=
            transl_expr_correct TRANSL S hS sp e m _ _ _ hb _ _ _ _ _ _ _ _ _ _ MWF h5 ME MEXT
          obtain ⟨rs'', tm'', E, F, G, J, Y⟩ :=
            transl_exprlist_correct TRANSL S hS sp e m _ _ _ h2 _ _ _ _ _ _ _ _ _ MWF h6 B X
          obtain ⟨tf', FN, Q⟩ := find_function_translated_inl TRANSL
            ((J _ (List.mem_singleton_self _)).symm ▸ C) h3
          refine ⟨_, .inl (Smallstep.plus_right _ _ _ _ _ _ _ (star_trans0 A E)
            (.exec_Icall _ _ _ _ _ _ _ _ _ _ _ _ h7 FN (by rw [sig_transl_function _ _ Q]; exact h4))
            rfl), ?_⟩
          exact .match_callstate Q (.match_stacks_call MWF TF F h8 TK) G Y
      | tr_Scall_imm h5 h6 h7 =>
        cases h1 with
        | eval_eos_s _ b hs =>
          obtain ⟨rs'', tm'', E, F, G, J, Y⟩ :=
            transl_exprlist_correct TRANSL S hS sp e m _ _ _ h2 _ _ _ _ _ _ _ _ _ MWF h5 ME MEXT
          obtain ⟨tf', FN, Q⟩ := find_function_translated_inr TRANSL (rs := rs'') hs h3
          refine ⟨_, .inl (Smallstep.plus_right _ _ _ _ _ _ _ E
            (.exec_Icall _ _ _ _ _ _ _ _ _ _ _ _ h6 FN (by rw [sig_transl_function _ _ Q]; exact h4))
            rfl), ?_⟩
          exact .match_callstate Q (.match_stacks_call MWF TF F h7 TK) G Y
  | step_tailcall f sig a bl k sp e m vf vargs fd m' h1 h2 h3 h4 h5 =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      have SZ := tr_fun_stacksize TF
      obtain ⟨U, V⟩ := match_stacks_call_cont _ _ _ _ _ _ _ _ _ TK
      cases TS with
      | tr_Stailcall h6 h7 h8 =>
        cases h1 with
        | eval_eos_e _ _ hb =>
          obtain ⟨rs', tm', A, B, C, _, X⟩ :=
            transl_expr_correct TRANSL S hS _ e m _ _ _ hb _ _ _ _ _ _ _ _ _ _ MWF h6 ME MEXT
          obtain ⟨rs'', tm'', E, F, G, J, Y⟩ :=
            transl_exprlist_correct TRANSL S hS _ e m _ _ _ h2 _ _ _ _ _ _ _ _ _ MWF h7 B X
          obtain ⟨tf', FN, Q⟩ := find_function_translated_inl TRANSL
            ((J _ (List.mem_singleton_self _)).symm ▸ C) h3
          obtain ⟨tm3, FR, EXT'⟩ := Mem.free_parallel_extends _ _ _ _ _ _ Y h5
          refine ⟨_, .inl (Smallstep.plus_right _ _ _ _ _ _ _ (star_trans0 A E)
            (.exec_Itailcall _ _ _ _ _ _ _ _ _ _ _ h8 FN
              (by rw [sig_transl_function _ _ Q]; exact h4) (by rw [SZ]; exact FR)) rfl), ?_⟩
          exact .match_callstate Q U G EXT'
      | tr_Stailcall_imm h6 h7 =>
        cases h1 with
        | eval_eos_s _ b hs =>
          obtain ⟨rs'', tm'', E, F, G, J, Y⟩ :=
            transl_exprlist_correct TRANSL S hS _ e m _ _ _ h2 _ _ _ _ _ _ _ _ _ MWF h6 ME MEXT
          obtain ⟨tf', FN, Q⟩ := find_function_translated_inr TRANSL (rs := rs'') hs h3
          obtain ⟨tm3, FR, EXT'⟩ := Mem.free_parallel_extends _ _ _ _ _ _ Y h5
          refine ⟨_, .inl (Smallstep.plus_right _ _ _ _ _ _ _ E
            (.exec_Itailcall _ _ _ _ _ _ _ _ _ _ _ h7 FN
              (by rw [sig_transl_function _ _ Q]; exact h4) (by rw [SZ]; exact FR)) rfl), ?_⟩
          exact .match_callstate Q U G EXT'
  | step_builtin f res ef al k sp e m vl t v m' h1 h2 =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Sbuiltin h3 h4 h5 =>
        obtain ⟨vparams, P, Q⟩ := invert_eval_builtin_args S sp e m _ _ h1
        obtain ⟨rs', tm', E, F, G, _, K⟩ :=
          transl_exprlist_correct TRANSL S hS sp e m _ _ _ P _ _ _ _ _ _ _ _ _ MWF h3 ME MEXT
        obtain ⟨vargs', U, V⟩ := transl_eval_builtin_args (prog := prog) sp m _ _ _ _ _ G Q
        obtain ⟨vargs'', X, Y⟩ := Events.eval_builtin_args_lessdef
          (e1 := fun r => rs' # r) (e2 := fun r => rs' # r) (fun r => Val.lessdef_refl _) K _ _ U
        have Z : Val.lessdef_list vl vargs'' := Val.lessdef_list_trans _ _ V _ Y
        obtain ⟨tv, tm'', A, B, C⟩ := Events.external_call_mem_extends_props S hS _ _ _ _ _ _ _ _ _ h2 K Z
        refine ⟨_, .inl (Smallstep.plus_right _ _ _ _ _ _ _ E
          (.exec_Ibuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4
            (Events.eval_builtin_args_preserved (ge1 := ge) (ge2 := tge)
              (symbols_preserved TRANSL) _ _ X)
            (external_call_tge TRANSL S A)) (by simp [Events.E0])), ?_⟩
        exact .match_state MWF .tr_Sskip TF TK (match_env_update_res _ _ _ _ _ _ _ _ B MWF h5 F) C
  | step_seq f s1 s2 k sp e m =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Sseq h1 h2 =>
        exact ⟨_, .inr ⟨.star_refl _, by Lt_state⟩, .match_state MWF h2 TF (.tr_Kseq h1 TK) ME MEXT⟩
  | step_ifthenelse f c s1 s2 k sp e m b h =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Sifthenelse h1 h2 h3 =>
        obtain ⟨rs', tm', A, B, _, D⟩ :=
          transl_condexpr_correct TRANSL S hS sp e m _ _ _ h _ _ _ _ _ _ _ _ _ MWF h3 ME MEXT
        refine ⟨_, .inl A, ?_⟩
        cases b
        · exact .match_state MWF h2 TF TK B D
        · exact .match_state MWF h1 TF TK B D
  | step_loop f s k sp e m =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Sloop h1 h2 h3 =>
        exact ⟨_, .inl (Smallstep.plus_one _ _ _ _ (.exec_Inop _ _ _ _ _ _ _ h2)),
          .match_state MWF h1 TF (.tr_Kseq (.tr_Sloop h1 h3 h3) TK) ME MEXT⟩
  | step_block f s k sp e m =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Sblock h1 =>
        exact ⟨_, .inr ⟨.star_refl _, by Lt_state⟩, .match_state MWF h1 TF (.tr_Kblock TK) ME MEXT⟩
  | step_exit_seq f n s k sp e m =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Sexit h1 =>
        cases TK with
        | tr_Kseq h2 h3 =>
          exact ⟨_, .inr ⟨.star_refl _, by Lt_state⟩, .match_state MWF (.tr_Sexit h1) TF h3 ME MEXT⟩
  | step_exit_block_0 f k sp e m =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Sexit h1 =>
        cases TK with
        | tr_Kblock h2 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
          subst h1
          exact ⟨_, .inr ⟨.star_refl _, by Lt_state⟩, .match_state MWF .tr_Sskip TF h2 ME MEXT⟩
  | step_exit_block_S f n k sp e m =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Sexit h1 =>
        cases TK with
        | tr_Kblock h2 =>
          simp only [List.getElem?_cons_succ] at h1
          exact ⟨_, .inr ⟨.star_refl _, by Lt_state⟩, .match_state MWF (.tr_Sexit h1) TF h2 ME MEXT⟩
  | step_switch f a k sp e m n h =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Sswitch h1 =>
        obtain ⟨nd, rs', tm', A, B, C, D⟩ :=
          transl_exitexpr_correct TRANSL S hS sp e m _ _ _ h _ _ _ _ _ _ _ MWF h1 ME MEXT
        exact ⟨_, .inr ⟨A, by Lt_state⟩, .match_state MWF (.tr_Sexit B) TF TK C D⟩
  | step_return_0 f k sp e m m' h =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS
      obtain ⟨U, V⟩ := match_stacks_call_cont _ _ _ _ _ _ _ _ _ TK
      have SZ := tr_fun_stacksize TF
      obtain ⟨tm', A, B⟩ := Mem.free_parallel_extends _ _ _ _ _ _ MEXT h
      refine ⟨_, .inl (Smallstep.plus_one _ _ _ _ (.exec_Ireturn _ _ _ _ _ _ _ _ V ?_)),
        .match_returnstate U (.lessdef_undef _) B⟩
      rw [SZ]; exact A
  | step_return_1 f a k sp e m v m' h1 h2 =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Sreturn_some h3 =>
        obtain ⟨rs', tm', A, B, C, D, E⟩ :=
          transl_expr_correct TRANSL S hS _ e m _ _ _ h1 _ _ _ _ _ _ _ _ _ _ MWF h3 ME MEXT
        obtain ⟨U, V⟩ := match_stacks_call_cont _ _ _ _ _ _ _ _ _ TK
        have SZ := tr_fun_stacksize TF
        obtain ⟨tm'', F, G⟩ := Mem.free_parallel_extends _ _ _ _ _ _ E h2
        exact ⟨_, .inl (Smallstep.plus_right _ _ _ _ _ _ _ A
          (.exec_Ireturn _ _ _ _ _ _ _ _ V (by rw [SZ]; exact F)) rfl),
          .match_returnstate U C G⟩
  | step_label f lbl s k sp e m =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Slabel h1 h2 h3 =>
        exact ⟨_, .inr ⟨.star_refl _, by Lt_state⟩, .match_state MWF h3 TF TK ME MEXT⟩
  | step_goto f lbl k sp e m s' k' h =>
    cases MSTATE with
    | match_state MWF TS TF TK ME MEXT =>
      cases TS with
      | tr_Sgoto h1 =>
        cases TF with
        | tr_fun_intro h2 h3 h4 =>
          obtain ⟨ns2, nd2, nexits2, A, B, C⟩ := tr_find_label _ _ _ _ _ _ _ _ _ _ h1 _ _ _ _ _ h h3
            (tr_cont_call_cont _ _ _ _ _ _ _ _ _ TK)
          exact ⟨_, .inl (Smallstep.plus_one _ _ _ _ (.exec_Inop _ _ _ _ _ _ _ A)),
            .match_state MWF B (.tr_fun_intro h2 h3 h4) C ME MEXT⟩
  | step_internal_function f vargs k m m' sp e h1 h2 h3 =>
    cases MSTATE with
    | match_callstate TF MS LD MEXT =>
      simp only [transl_fundef, AST.transf_partial_fundef] at TF
      revert TF
      cases TRF : transl_function more_likely f with
      | Error msg => intro TF; simp [Errors.bind] at TF
      | OK tf0 =>
        intro TF
        simp only [Errors.bind] at TF
        cases TF
        have TR := transl_function_charact _ _ TRF
        cases TR with
        | @tr_function_intro code rparams map1 s0 s1 i1 rvars map2 s2 i2 nentry ngoto nret rret
            orret POS EQ1 EQ2 hret hbody hcode =>
          have ME := match_init_env_init_reg _ _ _ _ _ _ _ _ _ _ _ _ _ POS EQ1 EQ2 LD
          have MV := add_vars_valid _ _ _ _ _ _ _ EQ1 (init_mapping_valid _)
          have POS1 : 0 < s1.st_nextreg := by
            cases i1 with | state_incr_intro _ h _ => exact Nat.lt_of_lt_of_le POS h
          have MWF : map_wf map2 :=
            add_vars_wf _ _ _ _ _ _ _ POS1 EQ2
              (add_vars_wf _ _ _ _ _ _ _ POS EQ1 init_mapping_wf (init_mapping_valid _)) MV.2
          obtain ⟨tm', A, B⟩ := Mem.alloc_extends _ _ _ _ _ _ _ _ MEXT h2 (_root_.Int.le_refl _)
            (_root_.Int.le_refl _)
          subst h3
          refine ⟨_, .inl (Smallstep.plus_one _ _ _ _
            (.exec_function_internal _ _ _ _ _ _
              (Val.has_argtype_list_lessdef _ _ _ h1 LD)
              A)), ?_⟩
          refine .match_state MWF hbody (.tr_fun_intro hret hbody rfl) ?_ ME B
          cases MS with
          | match_stacks_stop => exact .tr_Kstop hcode .match_stacks_stop
          | match_stacks_call a1 a2 a3 a4 a5 => exact .tr_Kcall hcode (.match_stacks_call a1 a2 a3 a4 a5)
  | step_external_function ef vargs k m t vres m' h =>
    cases MSTATE with
    | match_callstate TF MS LD MEXT =>
      simp only [transl_fundef, AST.transf_partial_fundef] at TF
      cases TF
      obtain ⟨tvres, tm', A, B, C⟩ := Events.external_call_mem_extends_props S hS _ _ _ _ _ _ _ _ _ h MEXT LD
      exact ⟨_, .inl (Smallstep.plus_one _ _ _ _
        (.exec_function_external _ _ _ _ _ _ _ (external_call_tge TRANSL S A))),
        .match_returnstate MS B C⟩
  | step_return v optid f sp e k m =>
    cases MSTATE with
    | match_returnstate MS LD MEXT =>
      cases MS with
      | match_stacks_call h1 h2 h3 h4 h5 =>
        exact ⟨_, .inl (Smallstep.plus_one _ _ _ _ (.exec_return _ _ _ _ _ _ _ _)),
          .match_state h1 .tr_Sskip h2 h5 (match_env_update_dest _ _ _ _ _ _ _ _ LD h1 h4 h3) MEXT⟩

include TRANSL in
theorem transl_initial_states :
    ∀ S, CminorSel.initial_state prog S →
    ∃ R, RTL.initial_state tprog R ∧ match_states more_likely S R := by
  intro S1 H
  cases H with
  | initial_state_intro b f m0 h1 h2 h3 h4 =>
    obtain ⟨tf, A, B⟩ := function_ptr_translated TRANSL _ _ h3
    refine ⟨_, .initial_state_intro b tf m0 (Genv.init_mem_transf_partial TRANSL _ h1) ?_ A ?_,
      .match_callstate B .match_stacks_stop .lessdef_list_nil (Mem.extends_refl _)⟩
    · rw [Linking.match_program_main TRANSL, symbols_preserved TRANSL]; exact h2
    · rw [sig_transl_function _ _ B]; exact h4

theorem transl_final_states :
    ∀ S R r,
    match_states more_likely S R → CminorSel.final_state S r → RTL.final_state R r := by
  intro S1 R r H H0
  cases H0 with
  | final_state_intro r m =>
    cases H with
    | match_returnstate MS LD MEXT =>
      cases MS
      cases LD
      exact .final_state_intro _ _

include TRANSL hS in
theorem transf_program_correct :
    Smallstep.forward_simulation (CminorSel.semantics S prog) (RTL.semantics S tprog) :=
  Smallstep.forward_simulation_star_wf _ _ (fun id => (senv_preserved TRANSL).2.1 id)
    (match_states more_likely) (transl_initial_states TRANSL) transl_final_states lt_state lt_state_wf
    (transl_step_correct TRANSL S hS)

end CORRECTNESS

end CompCert.RTLgenproof

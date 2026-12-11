-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.ValueAnalysis
import CompCert.lean.support.ExtSpecProps

/-! Lean-only proof support, no Rocq counterpart: Rocq's `ValueAnalysis.sound_step` under the
    port's external-call hypotheses `hS : S.Properties` (those of `compileCorrect`) instead of
    Rocq's axioms `external_functions_properties`/`inline_assembly_properties` — the premises of
    `ValueAnalysis.sound_step_base_gen` from `lean/support/ExtSpecProps` (the symbol-injection
    argument is Rocq's proof of `Events.external_call_mem_inject`). The Rocq-named theorems keep
    Rocq's hypotheses; the passes (Constpropproof, CSEproof, Deadcodeproof) use this one, stated
    over Rocq's relations. -/

namespace CompCert.ValueAnalysis

open CompCert.Coqlib CompCert.Globalenvs CompCert.Values CompCert.ValueDomain

theorem sound_step_props (S : ExtSpec) (hS : S.Properties) (prog : RTL.program) :
    ∀ st t st', state_nodes_positive st →
    RTL.step S (Genv.globalenv prog) st t st' → sound_state prog st →
    sound_state prog st' := by
  intro st t st' POS H H0
  cases H0 with
  | sound_state_intro h =>
    refine sound_state_intro _ (fun cunit L => ?_)
    refine sound_step_base_gen S cunit (Genv.globalenv prog) ?_
      (fun ef ge' _ _ _ _ _ EC => Events.external_call_nextblock_props S hS ef ge' _ _ _ _ _ EC)
      st t st' POS H (h cunit L)
    intro ef ge vargs m t vres m' bc rm am EC GENV
    apply external_call_match_gen ge vargs m vres m' bc rm am _ _ _ _ GENV
    · intro PG IM ARGSI
      obtain ⟨A, B, C⟩ := PG
      have SI : Events.symbols_inject (ValueDomain.inj_of_bc bc) (ge : Senv.t) (ge : Senv.t) := by
        refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
        · intro id b1 b2 delta H H3
          have EQ := A _ _ H3
          rw [EQ] at H; cases H
          exact ⟨rfl, H3⟩
        · intro id b1 _ H3
          exact ⟨b1, A _ _ H3, H3⟩
        · intro b1 b2 delta H
          show Genv.block_is_volatile ge b2 = Genv.block_is_volatile ge b1
          unfold Genv.block_is_volatile
          cases V1 : Genv.find_var_info ge b1 with
          | some gv1 =>
            have EQ := B _ _ V1
            rw [EQ] at H; cases H
            rw [V1]
          | none =>
            cases V2 : Genv.find_var_info ge b2 with
            | none => rfl
            | some gv2 =>
              have EQ := C _ _ _ _ V2 H
              subst EQ
              rw [V1] at V2; cases V2
      obtain ⟨j', vres', m'', _, IRES, IMEM, UNCH1, _, IINCR, ISEP⟩ :=
        Events.external_call_mem_inject_gen_props S hS ef _ _ vargs m t vres m'
          (ValueDomain.inj_of_bc bc) m vargs SI EC IM ARGSI
      exact ⟨j', vres', m'', IRES, IMEM, UNCH1, IINCR, ISEP⟩
    · intro b ofs n bytes hv hl hp
      exact Events.external_call_readonly_props S hS ef _ _ _ _ _ _ _ _ _ _ EC hv hl hp
    · intro b ofs p hv hp
      exact Events.external_call_max_perm_props S hS ef _ _ _ _ _ _ _ _ _ EC hv hp
    · exact Events.external_call_nextblock_props S hS _ _ _ _ _ _ _ EC

end CompCert.ValueAnalysis

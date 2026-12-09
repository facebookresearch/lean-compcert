import CompCert.lean.support.ExtSpecHypotheses

/-! Lean-only (`CompCert/lean/support/`, CONVENTIONS §1), no Rocq counterpart: the trace properties
of `Events.external_call` derived from the hypotheses `S.SingleEvents` and
`S.ReceptiveDeterminate` of `compileCorrect` (`lean/support/ExtSpecHypotheses`), the counterparts
of Rocq's `Events.external_call_trace_length`, `external_call_receptive`, `external_call_determ`,
`external_call_match_traces` and `external_call_deterministic` (which Rocq derives from its axioms
`external_functions_properties`/`inline_assembly_properties`). Receptiveness and determinacy take
`Globalenvs.Senv.Wf ge` (`ExtcallReceptive`, `ExtcallDeterm`, the pinned hypotheses, are stated
for well-formed symbol environments; `Senv.Wf` holds for every `Senv.t`, `Senv.wf`).

Every external function other than an `EF_external`, an `EF_builtin`/`EF_runtime` that is not a
known builtin, or an `EF_inline_asm` has Rocq's `extcall_properties` (`common/Events.lean`:
`volatile_load_ok`, ..., `known_builtin_ok`), with no hypothesis: `external_call_builtin_or_spec`.
The remaining cases are the two opaque semantics of `S`, covered by the hypotheses. This module is
imported by the semantics (`backend/Cminor`, `backend/RTL`, `cfrontend/Clight`, `cfrontend/Csem`,
`cfrontend/Cstrategy`, `x86/Asm`) for `ExternalCallDetermAt` and `MatchTraces.e0` (formerly in
`lean/support/EventsDeterminacy`), and by `lean/support/ExtSpecProps`. -/

namespace CompCert.Events

open CompCert.Coqlib CompCert.Values CompCert.AST CompCert.Memtype CompCert.Globalenvs

variable (S : ExtSpec)

/-- Lean: an external call either has Rocq's `extcall_properties` at its signature (the builtins
of `common/Events.lean`, proved there without hypothesis), or is one of the two opaque semantics of
`S` at that signature (the case split of Rocq's `external_call_spec`). -/
theorem external_call_builtin_or_spec (ef : external_function) :
    extcall_properties (external_call S ef) (ef_sig ef) ∨
    (∃ name, external_call S ef = S.external_functions_sem name (ef_sig ef)) ∨
    (∃ text, external_call S ef = S.inline_assembly_sem text (ef_sig ef)) := by
  cases ef with
  | EF_external name sg => exact .inr (.inl ⟨name, rfl⟩)
  | EF_builtin name sg | EF_runtime name sg =>
    simp only [external_call, ef_sig, builtin_or_external_sem]
    cases L : Builtins.lookup_builtin_function name sg with
    | some bf =>
      have EQ := Builtins.lookup_builtin_function_sig _ _ _ L
      subst EQ
      exact .inl (known_builtin_ok bf)
    | none => exact .inr (.inl ⟨name, rfl⟩)
  | EF_vload chunk => exact .inl (volatile_load_ok chunk)
  | EF_vstore chunk => exact .inl (volatile_store_ok chunk)
  | EF_malloc => exact .inl extcall_malloc_ok
  | EF_free => exact .inl extcall_free_ok
  | EF_memcpy sz al => exact .inl (extcall_memcpy_ok sz al)
  | EF_annot kind txt targs => exact .inl (extcall_annot_ok txt targs)
  | EF_annot_val kind txt targ => exact .inl (extcall_annot_val_ok txt targ)
  | EF_inline_asm txt sg clb => exact .inr (.inr ⟨txt, rfl⟩)
  | EF_debug kind txt targs => exact .inl (extcall_debug_ok targs)

theorem external_call_trace_length_props (hS : S.SingleEvents) (ef : external_function) :
    ∀ ge vargs m t vres m',
    external_call S ef ge vargs m t vres m' → List.length t ≤ 1 := by
  intro ge vargs m t vres m' H
  rcases external_call_builtin_or_spec S ef with P | ⟨name, E⟩ | ⟨text, E⟩
  · exact P.ec_trace_length _ _ _ _ _ _ H
  · rw [E] at H; exact hS.1 _ _ _ _ _ _ _ _ H
  · rw [E] at H; exact hS.2 _ _ _ _ _ _ _ _ H

theorem external_call_receptive_props (hS : S.ReceptiveDeterminate) (ef : external_function) :
    ∀ ge vargs m t1 vres1 m1 t2, Senv.Wf ge →
    external_call S ef ge vargs m t1 vres1 m1 → match_traces ge t1 t2 →
    ∃ vres2, ∃ m2, external_call S ef ge vargs m t2 vres2 m2 := by
  intro ge vargs m t1 vres1 m1 t2 hW H hM
  rcases external_call_builtin_or_spec S ef with P | ⟨name, E⟩ | ⟨text, E⟩
  · exact P.ec_receptive _ _ _ _ _ _ _ H hM
  · rw [E] at H ⊢; exact hS.externalFunctionsReceptive _ _ _ _ _ _ _ _ _ hW H hM
  · rw [E] at H ⊢; exact hS.inlineAssemblyReceptive _ _ _ _ _ _ _ _ _ hW H hM

theorem external_call_determ_props (hS : S.ReceptiveDeterminate) (ef : external_function) :
    ∀ ge vargs m t1 vres1 m1 t2 vres2 m2, Senv.Wf ge →
    external_call S ef ge vargs m t1 vres1 m1 → external_call S ef ge vargs m t2 vres2 m2 →
    match_traces ge t1 t2 ∧ (t1 = t2 → vres1 = vres2 ∧ m1 = m2) := by
  intro ge vargs m t1 vres1 m1 t2 vres2 m2 hW H1 H2
  rcases external_call_builtin_or_spec S ef with P | ⟨name, E⟩ | ⟨text, E⟩
  · exact P.ec_determ _ _ _ _ _ _ _ _ _ H1 H2
  · rw [E] at H1 H2; exact hS.externalFunctionsDeterm _ _ _ _ _ _ _ _ _ _ _ hW H1 H2
  · rw [E] at H1 H2; exact hS.inlineAssemblyDeterm _ _ _ _ _ _ _ _ _ _ _ hW H1 H2

theorem external_call_match_traces_props (hS : S.ReceptiveDeterminate) :
    ∀ ef ge vargs m t1 vres1 m1 t2 vres2 m2, Senv.Wf ge →
    external_call S ef ge vargs m t1 vres1 m1 →
    external_call S ef ge vargs m t2 vres2 m2 →
    match_traces ge t1 t2 := by
  intro ef ge vargs m t1 vres1 m1 t2 vres2 m2 hW H H0
  exact (external_call_determ_props S hS ef _ _ _ _ _ _ _ _ _ hW H H0).1

theorem external_call_deterministic_props (hS : S.ReceptiveDeterminate) :
    ∀ ef ge vargs m t vres1 m1 vres2 m2, Senv.Wf ge →
    external_call S ef ge vargs m t vres1 m1 →
    external_call S ef ge vargs m t vres2 m2 →
    vres1 = vres2 ∧ m1 = m2 := by
  intro ef ge vargs m t vres1 m1 vres2 m2 hW H H0
  exact (external_call_determ_props S hS ef _ _ _ _ _ _ _ _ _ hW H H0).2 rfl

end CompCert.Events

namespace CompCert

/-- `external_call_determ` for every external function at one symbol
environment.  This is the form used by the determinacy proofs of the
languages, whose transitions call external functions at the environment of
their own program. (Lean-only; formerly in `lean/support/EventsDeterminacy`.) -/
def ExternalCallDetermAt (S : ExtSpec) (ge : Globalenvs.Senv.t) : Prop :=
  ∀ ef vargs m t₁ vres₁ m₁ t₂ vres₂ m₂,
    Events.external_call S ef ge vargs m t₁ vres₁ m₁ →
    Events.external_call S ef ge vargs m t₂ vres₂ m₂ →
    Events.match_traces ge t₁ t₂ ∧ (t₁ = t₂ → vres₁ = vres₂ ∧ m₁ = m₂)

theorem ExtSpec.ReceptiveDeterminate.determAt {S : ExtSpec} (hS : S.ReceptiveDeterminate)
    {ge : Globalenvs.Senv.t} (hwf : Globalenvs.Senv.Wf ge) : ExternalCallDetermAt S ge :=
  fun ef vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ h₁ h₂ =>
    Events.external_call_determ_props S hS ef ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ hwf h₁ h₂

theorem MatchTraces.e0 {ge : Globalenvs.Senv.t} : Events.match_traces ge Events.E0 Events.E0 := .match_traces_E0

end CompCert

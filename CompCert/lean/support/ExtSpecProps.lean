-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.support.ExtSpecHypotheses
import CompCert.lean.support.ExtSpecTraceProps

/-! Lean-only, no Rocq counterpart: the properties of `Events.external_call` that the passes
need, derived from the hypotheses of `compileCorrect` (`hS : S.Properties`, `S.SingleEvents`,
`S.ReceptiveDeterminate`, in `lean/support/ExtSpecHypotheses`) and stated over Rocq's relations
(`Mem.valid_block`, `Mem.perm`, `Mem.«extends»`, `Mem.inject`, `Mem.unchanged_on`, `Val.has_rettype`,
`Val.lessdef_list`, `Val.inject_list`, `symbols_inject`, `loc_unmapped`, `loc_out_of_reach`,
`inject_separated`).

Rocq derives the same facts from its axioms `external_functions_properties` and
`inline_assembly_properties` (`Events.external_call_well_typed_gen`, `…_valid_block`, `…_max_perm`,
`…_readonly`, `…_mem_extends`, `…_mem_inject_gen`, `…_trace_length`, `…_receptive`, `…_determ` and
their corollaries); those Rocq-named theorems keep Rocq's hypotheses, and the `_props` lemmas below
are their counterparts under the port's hypotheses. Two differ from Rocq's statements, because the
port's hypotheses are weaker than Rocq's axioms:

- `external_call_mem_extends_props` has no `Mem.unchanged_on (loc_out_of_bounds m1) m1' m2'`
  conjunct (`ExtcallMemExtends` does not provide it);
- `external_call_receptive_props`, `external_call_determ_props` and their corollaries (in
  `lean/support/ExtSpecTraceProps`, imported here) take `Globalenvs.Senv.Wf ge`
  (`ExtcallReceptive`, `ExtcallDeterm`).

The proofs split on `external_call_builtin_or_spec` (`lean/support/ExtSpecTraceProps`): the
builtins use the fields of Rocq's `extcall_properties` (`common/Events.lean`, `volatile_load_ok`, ...,
`known_builtin_ok`), the two opaque semantics of `S` the fields of `hS : S.Properties` through the
bridges of `ExtSpecHypotheses` (`Val.Lessdef_iff_lessdef`, `Mem.extends_iff_Extends`,
`Mem.inject_iff_Inject`, `Mem.unchanged_on_iff_UnchangedOn`, `Val.hasRettype_iff`,
`Senv.SymbolsInject_iff_symbols_inject`); every memory satisfies `Mem.Wf` (`Mem.wf_of_fields`). -/

namespace CompCert.Events

open CompCert.Coqlib CompCert.Values CompCert.AST CompCert.Memtype CompCert.Globalenvs

variable (S : ExtSpec)

/-- The pre-mirror `Mem.LocOutOfReach` (over `Mem.permb`) is Rocq's `loc_out_of_reach`. -/
private theorem LocOutOfReach_eq (f : meminj) (m : Mem.mem) :
    Mem.LocOutOfReach f m = loc_out_of_reach f m := by
  funext b ofs
  apply propext
  unfold Mem.LocOutOfReach loc_out_of_reach
  constructor
  · intro h b0 delta hf hp
    have := h b0 delta hf
    rw [(Mem.permb_iff _ _ _ _ _).mpr hp] at this
    cases this
  · intro h b0 delta hf
    cases E : Mem.permb m b0 (ofs - delta) .Max .Nonempty with
    | false => rfl
    | true => exact absurd ((Mem.permb_iff _ _ _ _ _).mp E) (h b0 delta hf)

/-- The fields of `ExtSpec.Properties` for one opaque semantics. -/
private structure OldProps (sem : extcall_sem) (sg : signature) : Prop where
  nextblock : ExtcallNextblock sem
  inject : ExtcallInjectWf sem
  well_typed : ExtcallWellTyped sem sg
  max_perm : ExtcallMaxPerm sem
  readonly : ExtcallReadonly sem
  mem_extends : ExtcallMemExtends sem

/-- Every external call has Rocq's `extcall_properties` (builtins) or the fields of
    `ExtSpec.Properties` (the two opaque semantics of `S`), at its signature. -/
private theorem external_call_props_cases (hS : S.Properties) (ef : external_function) :
    extcall_properties (external_call S ef) (ef_sig ef) ∨ OldProps (external_call S ef) (ef_sig ef) := by
  rcases external_call_builtin_or_spec S ef with P | ⟨name, E⟩ | ⟨text, E⟩
  · exact .inl P
  · rw [E]
    exact .inr ⟨hS.externalFunctionsNextblock _ _, hS.externalFunctionsInject _ _,
      hS.externalFunctionsWellTyped _ _, hS.externalFunctionsMaxPerm _ _,
      hS.externalFunctionsReadonly _ _, hS.externalFunctionsMemExtends _ _⟩
  · rw [E]
    exact .inr ⟨hS.inlineAssemblyNextblock _ _, hS.inlineAssemblyInject _ _,
      hS.inlineAssemblyWellTyped _ _, hS.inlineAssemblyMaxPerm _ _,
      hS.inlineAssemblyReadonly _ _, hS.inlineAssemblyMemExtends _ _⟩

theorem external_call_nextblock_props (hS : S.Properties) :
    ∀ ef ge vargs m1 t vres m2,
    external_call S ef ge vargs m1 t vres m2 →
    Ple (Mem.nextblock m1) (Mem.nextblock m2) := by
  intro ef ge vargs m1 t vres m2 H
  rcases external_call_props_cases S hS ef with P | P
  · by_cases h : Plt (Mem.nextblock m2) (Mem.nextblock m1)
    · have := P.ec_valid_block _ _ _ _ _ _ _ H h
      exact absurd this (Plt_strict _)
    · simp only [Plt, Ple, positive] at h ⊢; omega
  · have := P.nextblock _ _ _ _ _ _ H
    simp only [Ple, positive] at this ⊢
    exact this

theorem external_call_valid_block_props (hS : S.Properties) (ef : external_function) :
    ∀ ge vargs m1 t vres m2 b,
    external_call S ef ge vargs m1 t vres m2 →
    Mem.valid_block m1 b → Mem.valid_block m2 b := by
  intro ge vargs m1 t vres m2 b H hb
  have := external_call_nextblock_props S hS ef ge vargs m1 t vres m2 H
  unfold Mem.valid_block at hb ⊢
  simp only [Ple, Values.block, positive] at this hb ⊢
  omega

theorem external_call_max_perm_props (hS : S.Properties) (ef : external_function) :
    ∀ ge vargs m1 t vres m2 b ofs p,
    external_call S ef ge vargs m1 t vres m2 →
    Mem.valid_block m1 b → Mem.perm m2 b ofs perm_kind.Max p →
    Mem.perm m1 b ofs perm_kind.Max p := by
  intro ge vargs m1 t vres m2 b ofs p H hb hp
  rcases external_call_props_cases S hS ef with P | P
  · exact P.ec_max_perm _ _ _ _ _ _ _ _ _ H hb hp
  · exact (Mem.permb_iff _ _ _ _ _).mp (P.max_perm _ _ _ _ _ _ H b ofs p
      (by simpa [Mem.validBlock, Mem.valid_block] using hb) ((Mem.permb_iff _ _ _ _ _).mpr hp))

theorem external_call_readonly_props (hS : S.Properties) (ef : external_function) :
    ∀ ge vargs m1 t vres m2 b ofs n bytes,
    external_call S ef ge vargs m1 t vres m2 →
    Mem.valid_block m1 b →
    Mem.loadbytes m2 b ofs n = some bytes →
    (∀ i, ofs ≤ i ∧ i < ofs + n → ¬ Mem.perm m1 b i perm_kind.Max Writable) →
    Mem.loadbytes m1 b ofs n = some bytes := by
  intro ge vargs m1 t vres m2 b ofs n bytes H hb hl hp
  rcases external_call_props_cases S hS ef with P | P
  · exact P.ec_readonly _ _ _ _ _ _ _ _ _ _ H hb hl hp
  · exact P.readonly _ _ _ _ _ _ b ofs n bytes H (Mem.wf_of_fields _)
      (by simpa [Mem.validBlock, Mem.valid_block] using hb) hl
      (fun i h1 h2 => by
        cases E : Mem.permb m1 b i .Max .Writable with
        | false => rfl
        | true => exact absurd ((Mem.permb_iff _ _ _ _ _).mp E) (hp i ⟨h1, h2⟩))

theorem external_call_well_typed_gen_props (hS : S.Properties) (ef : external_function) :
    ∀ ge vargs m1 t vres m2,
    external_call S ef ge vargs m1 t vres m2 →
    Val.has_rettype vres (ef_sig ef).sig_res := by
  intro ge vargs m1 t vres m2 H
  rcases external_call_props_cases S hS ef with P | P
  · exact P.ec_well_typed _ _ _ _ _ _ H
  · exact (CompCert.Val.hasRettype_iff _ _).mp (P.well_typed _ _ _ _ _ _ H)

theorem external_call_well_typed_props (hS : S.Properties) :
    ∀ ef ge vargs m1 t vres m2,
    external_call S ef ge vargs m1 t vres m2 →
    Val.has_type vres (proj_sig_res (ef_sig ef)) := by
  intro ef ge vargs m1 t vres m2 H
  exact Val.has_proj_xtype _ _ (external_call_well_typed_gen_props S hS ef _ _ _ _ _ _ H)

theorem external_call_mem_extends_props (hS : S.Properties) (ef : external_function) :
    ∀ ge vargs m1 t vres m2 m1' vargs',
    external_call S ef ge vargs m1 t vres m2 →
    Mem.«extends» m1 m1' →
    Val.lessdef_list vargs vargs' →
    ∃ vres', ∃ m2',
       external_call S ef ge vargs' m1' t vres' m2'
    ∧ Val.lessdef vres vres'
    ∧ Mem.«extends» m2 m2' := by
  intro ge vargs m1 t vres m2 m1' vargs' H hE hL
  rcases external_call_props_cases S hS ef with P | P
  · obtain ⟨vres', m2', H', hR, hE', _⟩ := P.ec_mem_extends _ _ _ _ _ _ _ _ H hE hL
    exact ⟨vres', m2', H', hR, hE'⟩
  · obtain ⟨vres', m2', H', hR, hE'⟩ := P.mem_extends _ _ _ _ _ _ m1' vargs' H
      (Mem.Extends_of_extends hE) (CompCert.Val.LessdefList_iff_lessdef_list.mpr hL)
    exact ⟨vres', m2', H', CompCert.Val.Lessdef_iff_lessdef.mp hR, Mem.extends_of_Extends hE'⟩

theorem external_call_mem_inject_gen_props (hS : S.Properties) (ef : external_function) :
    ∀ ge1 ge2 vargs m1 t vres m2 f m1' vargs',
    symbols_inject f ge1 ge2 →
    external_call S ef ge1 vargs m1 t vres m2 →
    Mem.inject f m1 m1' →
    Val.inject_list f vargs vargs' →
    ∃ f', ∃ vres', ∃ m2',
       external_call S ef ge2 vargs' m1' t vres' m2'
    ∧ Val.inject f' vres vres'
    ∧ Mem.inject f' m2 m2'
    ∧ Mem.unchanged_on (loc_unmapped f) m1 m2
    ∧ Mem.unchanged_on (loc_out_of_reach f m1) m1' m2'
    ∧ inject_incr f f'
    ∧ inject_separated f f' m1 m1' := by
  intro ge1 ge2 vargs m1 t vres m2 f m1' vargs' hG H hI hL
  rcases external_call_props_cases S hS ef with P | P
  · exact P.ec_mem_inject _ _ _ _ _ _ _ _ _ _ hG H hI hL
  obtain ⟨f', vres', m2', H', hR, hI', hU1, hU2, hIncr, hSep, _, _⟩ :=
    P.inject ge1 ge2 vargs m1 t vres m2 f m1' vargs'
      (Senv.SymbolsInject_iff_symbols_inject.mpr hG) H (Mem.inject_iff_Inject.mp hI)
      (CompCert.Val.InjectList_iff_inject_list.mpr hL) (Mem.wf_of_fields _) (Mem.wf_of_fields _)
  refine ⟨f', vres', m2', H', CompCert.Val.Inject_iff_inject.mp hR, Mem.inject_iff_Inject.mpr hI',
    ?_, ?_, hIncr, ?_⟩
  · exact (Mem.unchanged_on_iff_UnchangedOn _ _ _).mpr hU1
  · rw [LocOutOfReach_eq] at hU2
    exact (Mem.unchanged_on_iff_UnchangedOn _ _ _).mpr hU2
  · intro b1 b2 delta h1 h2
    obtain ⟨A, B⟩ := hSep b1 b2 delta h1 h2
    constructor
    · intro h; unfold Mem.valid_block at h; simp [Mem.validBlock, h] at A
    · intro h; unfold Mem.valid_block at h; simp [Mem.validBlock, h] at B

end CompCert.Events

-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.support.ExtSpecHypotheses

/-! Lean-only proof support, no Rocq counterpart: Rocq's `extcall_properties`
    (`common/Events.lean`, over Rocq's memory relations) implies every component of the port's
    per-semantics hypotheses (the fields of `ExtSpec.Properties` assumed by `compileCorrect`,
    `lean/support/ExtSpecHypotheses`): `properties_of_extcall_properties`. The injection and
    extension components go through the equivalences between Rocq's `Mem.inject`, `Mem.extends`,
    `Mem.unchanged_on`, `Val.inject(_list)`, `Val.lessdef(_list)` and the pre-mirror relations,
    proved in `lean/support/ExtSpecHypotheses`; the `Mem.Wf` premises hold for every memory
    (`Mem.wf_of_fields`). -/

namespace CompCert.EventsPropertiesBridge

open CompCert.Events

variable {sem : extcall_sem} {sg : AST.signature}

theorem nextblock_of_extcall_properties (H : extcall_properties sem sg) :
    ExtcallNextblock sem := by
  intro ge vargs m₁ t vres m₂ hcall
  by_cases h : Mem.valid_block m₁ m₂.nextblock
  · have := H.ec_valid_block _ _ _ _ _ _ _ hcall h
    exact absurd this (Nat.lt_irrefl _)
  · unfold Mem.valid_block at h
    exact Nat.le_of_not_lt h

theorem wellTyped_of_extcall_properties (H : extcall_properties sem sg) :
    ExtcallWellTyped sem sg := by
  intro ge args m trace result m' hcall
  exact (Val.hasRettype_iff _ _).mpr (H.ec_well_typed _ _ _ _ _ _ hcall)

theorem maxPerm_of_extcall_properties (H : extcall_properties sem sg) :
    ExtcallMaxPerm sem := by
  intro ge args m trace result m' hcall b ofs p hv hp
  rw [Mem.permb_iff] at hp ⊢
  exact H.ec_max_perm _ _ _ _ _ _ _ _ _ hcall (by simpa [Mem.validBlock, Mem.valid_block] using hv) hp

theorem readonly_of_extcall_properties (H : extcall_properties sem sg) :
    ExtcallReadonly sem := by
  intro ge args m trace result m' b ofs size bytes hcall _ hv hl hnw
  refine H.ec_readonly _ _ _ _ _ _ _ _ _ _ hcall
    (by simpa [Mem.validBlock, Mem.valid_block] using hv) hl ?_
  intro i hi hp
  have := hnw i hi.1 hi.2
  rw [← Mem.permb_iff] at hp
  rw [hp] at this; cases this

theorem preservesWf_of_extcall_properties : ExtcallPreservesWf sem :=
  fun _ _ _ _ _ m₂ _ _ => Mem.wf_of_fields m₂

theorem memExtends_of_extcall_properties (H : extcall_properties sem sg) :
    ExtcallMemExtends sem := by
  intro ge args m₁ trace result m₂ m₁' targetArgs hcall hext hargs
  obtain ⟨vres', m₂', h1, h2, h3, _⟩ := H.ec_mem_extends _ _ _ _ _ _ _ _ hcall
    ((Mem.extends_iff_Extends _ _).2 hext) (Val.LessdefList_iff_lessdef_list.1 hargs)
  exact ⟨vres', m₂', h1, Val.Lessdef_iff_lessdef.2 h2, (Mem.extends_iff_Extends _ _).1 h3⟩

-- The compat location predicates are Rocq's (`Mem.permb … = false` is `¬ Mem.perm …`).
private theorem locUnmapped_eq (f : MemInj) : Mem.LocUnmapped f = loc_unmapped f := rfl

private theorem locOutOfReach_eq (f : MemInj) (m : Mem.mem) :
    Mem.LocOutOfReach f m = loc_out_of_reach f m := by
  funext b ofs
  apply propext
  unfold Mem.LocOutOfReach loc_out_of_reach
  constructor
  · intro h b0 delta hf hp
    have := h b0 delta hf
    rw [(Mem.permb_iff _ _ _ _ _).2 hp] at this
    cases this
  · intro h b0 delta hf
    cases e : Mem.permb m b0 (ofs - delta) .Max .Nonempty
    · rfl
    · exact absurd ((Mem.permb_iff _ _ _ _ _).1 e) (h b0 delta hf)

theorem injectWf_of_extcall_properties (H : extcall_properties sem sg) :
    ExtcallInjectWf sem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ hs hcall hm hargs _ _
  have hs' : symbols_inject f ge₁ ge₂ :=
    ⟨hs.publicSymbols, hs.mappedSymbols, hs.publicMapped, hs.volatileSymbols⟩
  obtain ⟨f', vres₂, m₂', h1, h2, h3, h4, h5, h6, h7⟩ :=
    H.ec_mem_inject _ _ _ _ _ _ _ _ _ _ hs' hcall (Mem.inject_iff_Inject.2 hm)
      (Val.InjectList_iff_inject_list.1 hargs)
  refine ⟨f', vres₂, m₂', h1, Val.Inject_iff_inject.2 h2, Mem.inject_iff_Inject.1 h3, ?_, ?_, h6,
    ?_, Mem.wf_of_fields _, Mem.wf_of_fields _⟩
  · rw [locUnmapped_eq]; exact (Mem.unchanged_on_iff_UnchangedOn _ _ _).1 h4
  · rw [locOutOfReach_eq]; exact (Mem.unchanged_on_iff_UnchangedOn _ _ _).1 h5
  · intro b₁ b₂ delta e₁ e₂
    obtain ⟨n₁, n₂⟩ := h7 b₁ b₂ delta e₁ e₂
    exact ⟨by simpa [Mem.validBlock, Mem.valid_block] using n₁,
      by simpa [Mem.validBlock, Mem.valid_block] using n₂⟩

/-- Rocq's section hypotheses of `EXTERNAL_CALL` give the port's `ExtSpec.Properties`. -/
theorem properties_of_extcall_properties (S : ExtSpec)
    (hext : ∀ id sg, extcall_properties (S.external_functions_sem id sg) sg)
    (hinl : ∀ id sg, extcall_properties (S.inline_assembly_sem id sg) sg) :
    S.Properties where
  externalFunctionsNextblock := fun n sg => nextblock_of_extcall_properties (hext n sg)
  inlineAssemblyNextblock := fun n sg => nextblock_of_extcall_properties (hinl n sg)
  externalFunctionsInject := fun n sg => injectWf_of_extcall_properties (hext n sg)
  inlineAssemblyInject := fun n sg => injectWf_of_extcall_properties (hinl n sg)
  externalFunctionsPreservesWf := fun _ _ => preservesWf_of_extcall_properties
  inlineAssemblyPreservesWf := fun _ _ => preservesWf_of_extcall_properties
  externalFunctionsWellTyped := fun n sg => wellTyped_of_extcall_properties (hext n sg)
  inlineAssemblyWellTyped := fun n sg => wellTyped_of_extcall_properties (hinl n sg)
  externalFunctionsMaxPerm := fun n sg => maxPerm_of_extcall_properties (hext n sg)
  inlineAssemblyMaxPerm := fun n sg => maxPerm_of_extcall_properties (hinl n sg)
  externalFunctionsReadonly := fun n sg => readonly_of_extcall_properties (hext n sg)
  inlineAssemblyReadonly := fun n sg => readonly_of_extcall_properties (hinl n sg)
  externalFunctionsMemExtends := fun n sg => memExtends_of_extcall_properties (hext n sg)
  inlineAssemblyMemExtends := fun n sg => memExtends_of_extcall_properties (hinl n sg)

/-- The section hypotheses of `EXTERNAL_CALL` (Rocq's `Axiom`s) are satisfiable: the
    specification with no behaviour satisfies them. -/
theorem extcall_properties_empty (sg : AST.signature) :
    extcall_properties (fun _ _ _ _ _ _ => False) sg := by
  constructor <;> intros <;> contradiction

def emptyExtSpec : ExtSpec := ⟨fun _ _ _ _ _ _ _ _ => False, fun _ _ _ _ _ _ _ _ => False⟩

theorem emptyExtSpec_properties :
    (∀ id sg, extcall_properties (emptyExtSpec.external_functions_sem id sg) sg) ∧
    (∀ id sg, extcall_properties (emptyExtSpec.inline_assembly_sem id sg) sg) :=
  ⟨fun _ sg => extcall_properties_empty sg, fun _ sg => extcall_properties_empty sg⟩

end CompCert.EventsPropertiesBridge

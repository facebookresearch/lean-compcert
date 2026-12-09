import CompCert.lean.support.ExtSpecHypotheses

/-! Lean-only proof support (`CompCert/lean/support/`, CONVENTIONS §1). It has no Rocq counterpart:
satisfiability witnesses for the `ExtSpec` hypotheses of the end-to-end theorem (`S.Properties`,
`S.SingleEvents`, `S.ReceptiveDeterminate`). Rocq states the external-call properties as axioms of
`common/Events.v` and builds no model of them. -/

/-!
# Satisfiability of the external-call hypotheses of the backward theorems

The backward theorems of the compiler (`driver/Compiler.lean`, `driver/Complements.lean`,
`lean/exec/X86Certificate.lean`) assume, about
the external-call specification `S`, exactly `S.Properties`,
`S.SingleEvents` and `S.ReceptiveDeterminate`.  This module shows that these
hypotheses are satisfiable, in two ways:

* `noExternals`, the specification in which no external function and no
  inline assembly can be called, satisfies all three
  (`noExternals_properties`, `noExternals_singleEvents`,
  `noExternals_receptiveDeterminate`, `hypotheses_satisfiable`);
* `inputExternal`, in which `getchar()` (with an `int` result) returns an
  arbitrary `int` chosen by the environment and records it in the trace,
  satisfies all three as well (`inputExternal_properties`,
  `inputExternal_singleEvents`, `inputExternal_receptiveDeterminate`,
  `hypotheses_satisfiable_with_input`).  Such an input external is exactly
  what the former hypothesis `ExternalCallDeterminate` excluded: two calls
  from the same state may produce different traces
  (`inputExternal_not_exact`).
-/

namespace CompCert
namespace EventsDeterminacyWitness

/-! ## No external function -/

/-- No external function or inline assembly can be called. -/
def noExternals : ExtSpec where
  external_functions_sem _ _ _ _ _ _ _ _ := False
  inline_assembly_sem _ _ _ _ _ _ _ _ := False

theorem noExternals_properties : noExternals.Properties where
  externalFunctionsNextblock _ _ := by intro _ _ _ _ _ _ h; exact h.elim
  inlineAssemblyNextblock _ _ := by intro _ _ _ _ _ _ h; exact h.elim
  externalFunctionsInject _ _ := by intro _ _ _ _ _ _ _ _ _ _ _ h; exact h.elim
  inlineAssemblyInject _ _ := by intro _ _ _ _ _ _ _ _ _ _ _ h; exact h.elim
  externalFunctionsPreservesWf _ _ := by intro _ _ _ _ _ _ h; exact h.elim
  inlineAssemblyPreservesWf _ _ := by intro _ _ _ _ _ _ h; exact h.elim
  externalFunctionsWellTyped _ _ := by intro _ _ _ _ _ _ h; exact h.elim
  inlineAssemblyWellTyped _ _ := by intro _ _ _ _ _ _ h; exact h.elim
  externalFunctionsMaxPerm _ _ := by intro _ _ _ _ _ _ h; exact h.elim
  inlineAssemblyMaxPerm _ _ := by intro _ _ _ _ _ _ h; exact h.elim
  externalFunctionsReadonly _ _ := by intro _ _ _ _ _ _ _ _ _ _ h; exact h.elim
  inlineAssemblyReadonly _ _ := by intro _ _ _ _ _ _ _ _ _ _ h; exact h.elim
  externalFunctionsMemExtends _ _ := by intro _ _ _ _ _ _ _ _ h; exact h.elim
  inlineAssemblyMemExtends _ _ := by intro _ _ _ _ _ _ _ _ h; exact h.elim

theorem noExternals_singleEvents : noExternals.SingleEvents :=
  ⟨fun _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ h => h.elim⟩

theorem noExternals_receptiveDeterminate : noExternals.ReceptiveDeterminate where
  externalFunctionsReceptive _ _ := fun _ _ _ _ _ _ _ _ h => h.elim
  inlineAssemblyReceptive _ _ := fun _ _ _ _ _ _ _ _ h => h.elim
  externalFunctionsDeterm _ _ := fun _ _ _ _ _ _ _ _ _ _ h => h.elim
  inlineAssemblyDeterm _ _ := fun _ _ _ _ _ _ _ _ _ _ h => h.elim

/-- **The external-call hypotheses of the backward theorems are jointly
satisfiable.** -/
theorem hypotheses_satisfiable :
    ∃ S : ExtSpec, S.Properties ∧ S.SingleEvents ∧ S.ReceptiveDeterminate :=
  ⟨noExternals, noExternals_properties, noExternals_singleEvents,
    noExternals_receptiveDeterminate⟩

/-! ## An input external -/

/-- `getchar()`: the environment chooses the returned `int`, which is
recorded in the trace; memory is unchanged. -/
inductive GetcharSem : Events.extcall_sem where
  | intro (ge : Globalenvs.Senv.t) (m : Mem.mem) (c : I32) :
      GetcharSem ge [] m [.Event_syscall "getchar" [] (.EVint c)] (.Vint c) m

/-- `getchar` (with an `int` result) is the only external function; no
inline assembly. -/
def inputExternal : ExtSpec where
  external_functions_sem name sg :=
    if name = "getchar" ∧ sg.sig_res = .Xint then GetcharSem else fun _ _ _ _ _ _ => False
  inline_assembly_sem _ _ _ _ _ _ _ _ := False

theorem getcharSem_receptive : ExtcallReceptive GetcharSem := by
  intro ge vargs m t₁ vres₁ m₁ t₂ _ h hm
  cases h with
  | intro _ _ c =>
      cases hm with
      | match_traces_syscall _ _ _ res₂ _ _ ht =>
          cases res₂ with
          | EVint c₂ => exact ⟨_, _, .intro ge m c₂⟩
          | _ => simp [Events.eventval_type, AST.Tptr, Archi.ptr64] at ht

theorem getcharSem_determ : ExtcallDeterm GetcharSem := by
  intro ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ _ h₁ h₂
  cases h₁ with
  | intro _ _ c₁ =>
      cases h₂ with
      | intro _ _ c₂ =>
          refine ⟨.match_traces_syscall _ _ _ _ trivial trivial rfl, ?_⟩
          intro ht
          simp only [List.cons.injEq, Events.event.Event_syscall.injEq, Events.eventval.EVint.injEq,
            true_and, and_true] at ht
          subst ht
          exact ⟨rfl, rfl⟩

private theorem injectSeparatedRefl (f : MemInj) (m₁ m₂ : Mem.mem) :
    Mem.InjectSeparated f f m₁ m₂ := by
  intro b₁ b₂ delta hnone hsome
  rw [hnone] at hsome
  contradiction

/-- `inputExternal` also satisfies the memory and typing properties, so the
three hypotheses of the backward theorems hold together for a specification
with an input external. -/
theorem inputExternal_properties : inputExternal.Properties := by
  have props : ∀ name sg, (name = "getchar" ∧ sg.sig_res = .Xint) →
      ExtcallNextblock GetcharSem ∧ ExtcallInjectWf GetcharSem ∧
      ExtcallPreservesWf GetcharSem ∧ ExtcallWellTyped GetcharSem sg ∧
      ExtcallMaxPerm GetcharSem ∧ ExtcallReadonly GetcharSem ∧
      ExtcallMemExtends GetcharSem := by
    intro name sg ⟨_, hres⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ hc; cases hc; exact Nat.le_refl _
    · intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf₁ hwf₁'
      cases hcall with
      | intro _ _ c =>
          cases hargs
          exact ⟨f, _, m₁', .intro ge₂ m₁' c, .int _, hm,
            Mem.UnchangedOn_of_unchanged_on (Mem.unchanged_on_refl _ _),
            Mem.UnchangedOn_of_unchanged_on (Mem.unchanged_on_refl _ _), Values.inject_incr_refl f,
            injectSeparatedRefl f m₁ m₁', hwf₁, hwf₁'⟩
    · intro _ _ _ _ _ _ hc hw; cases hc; exact hw
    · intro _ _ _ _ _ _ hc; cases hc; rw [hres]; rfl
    · intro _ _ _ _ _ _ hc _ _ _ _ hp; cases hc; exact hp
    · intro _ _ _ _ _ _ _ _ _ _ hc _ _ hl _; cases hc; exact hl
    · intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
      cases hcall with
      | intro _ _ c =>
          cases hargs
          exact ⟨_, m₁', .intro ge m₁' c, .refl _, hext⟩
  have none : ∀ (sg : AST.signature) (P : Events.extcall_sem → Prop),
      P (fun _ _ _ _ _ _ => False) → P (fun _ _ _ _ _ _ => False) := fun _ _ h => h
  refine
    { externalFunctionsNextblock := ?_, inlineAssemblyNextblock := ?_,
      externalFunctionsInject := ?_, inlineAssemblyInject := ?_,
      externalFunctionsPreservesWf := ?_, inlineAssemblyPreservesWf := ?_,
      externalFunctionsWellTyped := ?_, inlineAssemblyWellTyped := ?_,
      externalFunctionsMaxPerm := ?_, inlineAssemblyMaxPerm := ?_,
      externalFunctionsReadonly := ?_, inlineAssemblyReadonly := ?_,
      externalFunctionsMemExtends := ?_, inlineAssemblyMemExtends := ?_ } <;>
    intro name sg <;> simp only [inputExternal] <;>
    first
      | (split
         · rename_i h; have := props name sg h; simp_all
         · first
            | (intro _ _ _ _ _ _ h; exact h.elim)
            | (intro _ _ _ _ _ _ _ _ _ _ _ h; exact h.elim)
            | (intro _ _ _ _ _ _ _ _ _ _ h; exact h.elim)
            | (intro _ _ _ _ _ _ _ _ h; exact h.elim))
      | (intro _ _ _ _ _ _ h; exact h.elim)
      | (intro _ _ _ _ _ _ _ _ _ _ _ h; exact h.elim)
      | (intro _ _ _ _ _ _ _ _ _ _ h; exact h.elim)
      | (intro _ _ _ _ _ _ _ _ h; exact h.elim)

theorem inputExternal_singleEvents : inputExternal.SingleEvents := by
  refine ⟨?_, fun _ _ _ _ _ _ _ _ h => h.elim⟩
  intro name sg ge vargs m t vres m' h
  simp only [inputExternal] at h
  split at h
  · cases h; simp
  · exact h.elim

theorem inputExternal_receptiveDeterminate : inputExternal.ReceptiveDeterminate where
  externalFunctionsReceptive name sg := by
    simp only [inputExternal]
    split
    · exact getcharSem_receptive
    · exact fun _ _ _ _ _ _ _ _ h => h.elim
  inlineAssemblyReceptive _ _ := fun _ _ _ _ _ _ _ _ h => h.elim
  externalFunctionsDeterm name sg := by
    simp only [inputExternal]
    split
    · exact getcharSem_determ
    · exact fun _ _ _ _ _ _ _ _ _ _ h => h.elim
  inlineAssemblyDeterm _ _ := fun _ _ _ _ _ _ _ _ _ _ h => h.elim

/-- Two calls of `getchar` from the same state may emit different traces, so
`inputExternal` violates any exact-trace determinacy requirement. -/
theorem inputExternal_not_exact (sg : AST.signature) (hsg : sg.sig_res = .Xint) (ge : Globalenvs.Senv.t) (m : Mem.mem) :
    ∃ t₁ v₁ t₂ v₂,
      Events.external_call inputExternal (.EF_external "getchar" sg) ge [] m t₁ v₁ m ∧
      Events.external_call inputExternal (.EF_external "getchar" sg) ge [] m t₂ v₂ m ∧
      t₁ ≠ t₂ :=
  ⟨_, _, _, _, by simp only [Events.external_call, inputExternal, hsg, and_self, if_true]; exact .intro ge m 0,
    by simp only [Events.external_call, inputExternal, hsg, and_self, if_true]; exact .intro ge m 1,
    by simp⟩

/-- The three hypotheses hold together for a specification with an input
external. -/
theorem hypotheses_satisfiable_with_input :
    ∃ S : ExtSpec, S.Properties ∧ S.SingleEvents ∧ S.ReceptiveDeterminate ∧
      ∃ ef ge vargs m t₁ v₁ m₁ t₂ v₂ m₂, Events.external_call S ef ge vargs m t₁ v₁ m₁ ∧
        Events.external_call S ef ge vargs m t₂ v₂ m₂ ∧ t₁ ≠ t₂ :=
  ⟨inputExternal, inputExternal_properties, inputExternal_singleEvents,
    inputExternal_receptiveDeterminate,
    by
      obtain ⟨t₁, v₁, t₂, v₂, h₁, h₂, hne⟩ := inputExternal_not_exact ⟨[], .Xint, AST.cc_default⟩ rfl ⟨fun _ => none, fun _ => false, fun _ => none, fun _ => false, 1,
        by simp, by simp, by simp, by simp, by simp, by simp⟩ Mem.empty
      exact ⟨_, _, _, _, t₁, v₁, _, t₂, v₂, _, h₁, h₂, hne⟩⟩

end EventsDeterminacyWitness
end CompCert

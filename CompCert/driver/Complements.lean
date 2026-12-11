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

import CompCert.common.Behaviors
import CompCert.driver.Compiler

-- Lean port of CompCert 3.17 driver/Complements.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Complements

/-! Corollaries of the main semantic preservation theorem. -/

-- Rocq: From Coq Require Import Classical.
-- Rocq: Require Import Coqlib Errors.
-- Rocq: Require Import AST Linking Events Smallstep Behaviors.
-- Rocq: Require Import Csyntax Csem Cstrategy Asm.
-- Rocq: Require Import Compiler.
open CompCert.Coqlib CompCert.Errors CompCert.AST CompCert.Linking CompCert.Events
  CompCert.Smallstep CompCert.Behaviors CompCert.Csyntax CompCert.Csem CompCert.Cstrategy
  CompCert.Asm CompCert.Compiler

/-! # Preservation of whole-program behaviors -/

section BEHAVIORS

-- Lean: the oracles of `transf_c_program` and the port's external-call specification with its
-- hypotheses (`Compiler.lean`, section PRESERVATION), declared as Lean-only section variables.
variable (O : Oracles) (S : ExtSpec) (hS : S.Properties) (hSingle : S.SingleEvents)
  (hRD : S.ReceptiveDeterminate) (hfirst : 0 < O.first_unused_ident ())

include hS hSingle hRD hfirst in
/-- From the simulation diagrams proved in file `Compiler`. it follows that
  whole-program observable behaviors are preserved in the following sense.
  First, every behavior of the generated assembly code is matched by
  a behavior of the source C code.  The behavior `beh` of the assembly
  code is either identical to the behavior `beh'` of the source C code
  or ``improves upon'' `beh'`  by replacing a ``going wrong'' behavior
  with a more defined behavior. -/
theorem transf_c_program_preservation :
    ∀ p tp beh,
    transf_c_program O p = OK tp →
    program_behaves (Asm.semantics S tp) beh →
    ∃ beh', program_behaves (Csem.semantics S p) beh' ∧ behavior_improves beh' beh := by
  intro p tp beh H H0
  exact backward_simulation_behavior_improves _ _
    (transf_c_program_correct O S hS hSingle hRD hfirst p tp H) _ H0

include hS hSingle hRD hfirst in
/-- As a corollary, if the source C code cannot go wrong, i.e. is free of
  undefined behaviors, the behavior of the generated assembly code is
  one of the possible behaviors of the source C code. -/
theorem transf_c_program_is_refinement :
    ∀ p tp,
    transf_c_program O p = OK tp →
    (∀ beh, program_behaves (Csem.semantics S p) beh → not_wrong beh) →
    (∀ beh, program_behaves (Asm.semantics S tp) beh → program_behaves (Csem.semantics S p) beh) := by
  intro p tp H H0
  exact backward_simulation_same_safe_behavior _ _
    (transf_c_program_correct O S hS hSingle hRD hfirst p tp H) H0

include hS hSingle hRD hfirst in
/-- If we consider the C evaluation strategy implemented by the compiler,
  we get stronger preservation results. -/
theorem transf_cstrategy_program_preservation :
    ∀ p tp,
    transf_c_program O p = OK tp →
    (∀ beh, program_behaves (Cstrategy.semantics S p) beh →
       ∃ beh', program_behaves (Asm.semantics S tp) beh' ∧ behavior_improves beh beh')
  ∧ (∀ beh, program_behaves (Asm.semantics S tp) beh →
       ∃ beh', program_behaves (Cstrategy.semantics S p) beh' ∧ behavior_improves beh' beh)
  ∧ (∀ beh, not_wrong beh →
       program_behaves (Cstrategy.semantics S p) beh → program_behaves (Asm.semantics S tp) beh)
  ∧ (∀ beh,
       (∀ beh', program_behaves (Cstrategy.semantics S p) beh' → not_wrong beh') →
       program_behaves (Asm.semantics S tp) beh →
       program_behaves (Cstrategy.semantics S p) beh) := by
  have WBT : ∀ p, well_behaved_traces (Cstrategy.semantics S p) :=
    fun p => ssr_well_behaved (Cstrategy.semantics_strongly_receptive S hRD hSingle p)
  intro p tp H
  have MATCH : match_prog O p tp := transf_c_program_match O hfirst p tp H
  have PRES := cstrategy_semantic_preservation O S hS hSingle hRD p tp MATCH
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro beh H0
    exact forward_simulation_behavior_improves _ _ PRES.1 _ H0
  · intro beh H0
    obtain ⟨beh1, A, B⟩ := backward_simulation_behavior_improves _ _ PRES.2 _ H0
    exact ⟨beh1, (atomic_behaviors (WBT p) beh1).mpr A, B⟩
  · intro beh NW H0
    exact forward_simulation_same_safe_behavior _ _ PRES.1 beh H0 NW
  · intro beh H0 H1
    refine (atomic_behaviors (WBT p) beh).mpr ?_
    refine backward_simulation_same_safe_behavior _ _ PRES.2 ?_ beh H1
    intro beh' H2
    exact H0 beh' ((atomic_behaviors (WBT p) beh').mpr H2)

/-! We can also use the alternate big-step semantics for `Cstrategy`
  to establish behaviors of the generated assembly code. -/
include hS hSingle hRD hfirst in
theorem bigstep_cstrategy_preservation :
    ∀ p tp,
    transf_c_program O p = OK tp →
    (∀ t r,
       Cstrategy.bigstep_program_terminates S p t r →
       program_behaves (Asm.semantics S tp) (Terminates t r))
  ∧ (∀ T,
       Cstrategy.bigstep_program_diverges S p T →
         program_behaves (Asm.semantics S tp) (Reacts T)
       ∨ ∃ t, program_behaves (Asm.semantics S tp) (Diverges t) ∧ traceinf_prefix t T) := by
  intro p tp H
  have P := transf_cstrategy_program_preservation O S hS hSingle hRD hfirst p tp H
  refine ⟨?_, ?_⟩
  · intro t r H0
    apply P.2.2.1 _ (by simp [not_wrong])
    exact behavior_bigstep_terminates (Cstrategy.bigstep_semantics_sound S p) t r H0
  · intro T H0
    rcases behavior_bigstep_diverges (Cstrategy.bigstep_semantics_sound S p) T H0 with
      A | ⟨t, A, B⟩
    · exact .inl (P.2.2.1 _ (by simp [not_wrong]) A)
    · exact .inr ⟨t, P.2.2.1 _ (by simp [not_wrong]) A, B⟩

/-! # Satisfaction of specifications -/

/-! The second additional results shows that if all executions
  of the source C program satisfies a given specification,
  then all executions of the produced Asm program satisfy
  this specification as well.  -/

/-- The specifications we consider here are sets of observable
  behaviors, representing the good behaviors a program is expected
  to have.  A specification can be as simple as
  ``the program does not go wrong'' or as precise as
  ``the program prints a prime number then terminates with code 0''.
  As usual in Coq, sets of behaviors are represented as predicates
  `program_behavior -> Prop`. -/
def specification := program_behavior → Prop

/-- A program satisfies a specification if all its observable behaviors
  are in the specification. -/
def c_program_satisfies_spec (p : Csyntax.program) (spec : specification) : Prop :=
  ∀ beh, program_behaves (Csem.semantics S p) beh → spec beh
def asm_program_satisfies_spec (p : Asm.program) (spec : specification) : Prop :=
  ∀ beh, program_behaves (Asm.semantics S p) beh → spec beh

/-- It is not always the case that if the source program satisfies a
  specification, then the generated assembly code satisfies it as
  well.  For example, if the specification is ``the program goes wrong
  on an undefined behavior'', a C source that goes wrong satisfies
  this specification but can be compiled into Asm code that does not
  go wrong and therefore does not satisfy the specification.

  For this reason, we restrict ourselves to safety-enforcing specifications:
  specifications that exclude ``going wrong'' behaviors and are satisfied
  only by programs that execute safely. -/
def safety_enforcing_specification (spec : specification) : Prop :=
  ∀ beh, spec beh → not_wrong beh

include hS hSingle hRD hfirst in
/-- As the main result of this section, we show that CompCert
  compilation preserves safety-enforcing specifications:
  any such specification that is satisfied by the source C program is
  always satisfied by the generated assembly code. -/
theorem transf_c_program_preserves_spec :
    ∀ p tp spec,
    transf_c_program O p = OK tp →
    safety_enforcing_specification spec →
    c_program_satisfies_spec S p spec →
    asm_program_satisfies_spec S tp spec := by
  intro p tp spec TRANSF SES CSAT beh AEXEC
  obtain ⟨beh', CEXEC, IMPR⟩ :=
    transf_c_program_preservation O S hS hSingle hRD hfirst p tp beh TRANSF AEXEC
  have CEXEC' := CSAT _ CEXEC
  rcases IMPR with EQ | ⟨t, A, _⟩
  · subst EQ; exact CEXEC'
  · subst A; exact (SES _ CEXEC').elim

/-- Safety-enforcing specifications are not the only good properties
  of source programs that are preserved by compilation.  Another example
  of a property that is preserved is the ``initial trace'' property:
  all executions of the program start by producing an expected trace
  of I/O actions, representing the good behavior expected from the program.
  After that, the program may terminate, or continue running, or go wrong
  on an undefined behavior.  What matters is that the program produced
  the expected trace at the beginning of its execution.  This is a typical
  liveness property, and it is preserved by compilation. -/
def c_program_has_initial_trace (p : Csyntax.program) (t : trace) : Prop :=
  ∀ beh, program_behaves (Csem.semantics S p) beh → behavior_prefix t beh
def asm_program_has_initial_trace (p : Asm.program) (t : trace) : Prop :=
  ∀ beh, program_behaves (Asm.semantics S p) beh → behavior_prefix t beh

include hS hSingle hRD hfirst in
theorem transf_c_program_preserves_initial_trace :
    ∀ p tp t,
    transf_c_program O p = OK tp →
    c_program_has_initial_trace S p t →
    asm_program_has_initial_trace S tp t := by
  intro p tp t TRANSF CTRACE beh AEXEC
  obtain ⟨beh', CEXEC, IMPR⟩ :=
    transf_c_program_preservation O S hS hSingle hRD hfirst p tp beh TRANSF AEXEC
  have CEXEC' := CTRACE _ CEXEC
  rcases IMPR with EQ | ⟨t', A, B⟩
  · subst EQ; exact CEXEC'
  · obtain ⟨beh1', EQ'⟩ := CEXEC'
    obtain ⟨beh1, EQ⟩ := B
    subst A
    cases beh1' with
    | Goes_wrong t0 =>
        simp only [behavior_app, program_behavior.Goes_wrong.injEq] at EQ'
        subst EQ' EQ
        exact ⟨behavior_app t0 beh1, behavior_app_assoc t t0 beh1⟩
    | Terminates => simp [behavior_app] at EQ'
    | Diverges => simp [behavior_app] at EQ'
    | Reacts => simp [behavior_app] at EQ'

end BEHAVIORS

/-! # Extension to separate compilation -/

/-! The results above were given in terms of whole-program compilation.
    They also extend to separate compilation followed by linking. -/

section SEPARATE_COMPILATION

-- Lean: the oracles, the external-call specification and its hypotheses, as in section BEHAVIORS.
variable (O : Oracles) (S : ExtSpec) (hS : S.Properties) (hSingle : S.SingleEvents)
  (hRD : S.ReceptiveDeterminate) (hfirst : 0 < O.first_unused_ident ())

/-! The source: a list of C compilation units -/
variable (c_units : nlist Csyntax.program)

/-! The compiled code: a list of Asm compilation units, obtained by separate compilation -/
variable (asm_units : nlist Asm.program)
variable (separate_compilation_succeeds :
  nlist_forall2 (fun cu tcu => transf_c_program O cu = OK tcu) c_units asm_units)

/-! We assume that the source C compilation units can be linked together
    to obtain a monolithic C program `c_program`. -/
variable (c_program : Csyntax.program)
variable (source_linking : link_list c_units = some c_program)

include hS hSingle hRD hfirst separate_compilation_succeeds source_linking in
/-- Then, linking the Asm units obtained by separate compilation succeeds. -/
-- Lean: a `def` (Rocq's `Lemma` has a `sig` type).
def compiled_linking_succeeds :
    { asm_program // link_list asm_units = some asm_program } :=
  match E : link_list asm_units with
  | some p => ⟨p, rfl⟩
  | none => False.elim (by
      obtain ⟨a, P, _⟩ := separate_transf_c_program_correct O S hS hSingle hRD hfirst
        c_units asm_units c_program separate_compilation_succeeds source_linking
      rw [E] at P; cases P)

/-- Let asm_program be the result of linking the Asm units. -/
-- Lean: Rocq's section-local `Let`s are definitions over the section variables; inside the section,
-- the notations `asm_program` and `compiled_linking` stand for them applied to the variables.
def asm_program : Asm.program :=
  (compiled_linking_succeeds O S hS hSingle hRD hfirst c_units asm_units
    separate_compilation_succeeds c_program source_linking).1
theorem compiled_linking :
    link_list asm_units = some (asm_program O S hS hSingle hRD hfirst c_units asm_units
      separate_compilation_succeeds c_program source_linking) :=
  (compiled_linking_succeeds O S hS hSingle hRD hfirst c_units asm_units
    separate_compilation_succeeds c_program source_linking).2

local notation "asm_program" => asm_program O S hS hSingle hRD hfirst c_units asm_units
  separate_compilation_succeeds c_program source_linking
local notation "compiled_linking" => compiled_linking O S hS hSingle hRD hfirst c_units asm_units
  separate_compilation_succeeds c_program source_linking

/-- Then, `asm_program` preserves the semantics and the specifications of
  `c_program`, in the following sense.
  First, every behavior of `asm_program` improves upon one of the possible
  behaviors of `c_program`. -/
theorem separate_transf_c_program_preservation :
    ∀ beh,
    program_behaves (Asm.semantics S asm_program) beh →
    ∃ beh', program_behaves (Csem.semantics S c_program) beh' ∧ behavior_improves beh' beh := by
  intro beh H
  obtain ⟨a, P, Q⟩ := separate_transf_c_program_correct O S hS hSingle hRD hfirst
    c_units asm_units c_program separate_compilation_succeeds source_linking
  have : a = asm_program := by
    rw [compiled_linking] at P; cases P; rfl
  subst this
  exact backward_simulation_behavior_improves _ _ Q _ H

/-- As a corollary, if `c_program` is free of undefined behaviors,
  the behavior of `asm_program` is one of the possible behaviors of `c_program`. -/
theorem separate_transf_c_program_is_refinement :
    (∀ beh, program_behaves (Csem.semantics S c_program) beh → not_wrong beh) →
    (∀ beh, program_behaves (Asm.semantics S asm_program) beh →
      program_behaves (Csem.semantics S c_program) beh) := by
  intro H beh H0
  obtain ⟨beh', P, Q⟩ := separate_transf_c_program_preservation O S hS hSingle hRD hfirst
    c_units asm_units separate_compilation_succeeds c_program source_linking beh H0
  have H1 : not_wrong beh' := H _ P
  rcases Q with EQ | ⟨t, U, _⟩
  · subst EQ; exact P
  · subst U; exact H1.elim

/-- We now show that if all executions of `c_program` satisfy a specification,
  then all executions of `asm_program` also satisfy the specification, provided
  the specification is of the safety-enforcing kind. -/
theorem separate_transf_c_program_preserves_spec :
    ∀ spec,
    safety_enforcing_specification spec →
    c_program_satisfies_spec S c_program spec →
    asm_program_satisfies_spec S asm_program spec := by
  intro spec SES CSAT beh AEXEC
  obtain ⟨beh', CEXEC, IMPR⟩ := separate_transf_c_program_preservation O S hS hSingle hRD hfirst
    c_units asm_units separate_compilation_succeeds c_program source_linking beh AEXEC
  have CEXEC' := CSAT _ CEXEC
  rcases IMPR with EQ | ⟨t, A, _⟩
  · subst EQ; exact CEXEC'
  · subst A; exact (SES _ CEXEC').elim

/-- As another corollary of `separate_transf_c_program_preservation`,
  if all executions of `c_program` have a trace `t` as initial trace,
  so do all executions of `asm_program`. -/
theorem separate_transf_c_program_preserves_initial_trace :
    ∀ t,
    c_program_has_initial_trace S c_program t →
    asm_program_has_initial_trace S asm_program t := by
  intro t CTRACE beh AEXEC
  obtain ⟨beh', CEXEC, IMPR⟩ := separate_transf_c_program_preservation O S hS hSingle hRD hfirst
    c_units asm_units separate_compilation_succeeds c_program source_linking beh AEXEC
  have CEXEC' := CTRACE _ CEXEC
  rcases IMPR with EQ | ⟨t', A, B⟩
  · subst EQ; exact CEXEC'
  · obtain ⟨beh1', EQ'⟩ := CEXEC'
    obtain ⟨beh1, EQ⟩ := B
    subst A
    cases beh1' with
    | Goes_wrong t0 =>
        simp only [behavior_app, program_behavior.Goes_wrong.injEq] at EQ'
        subst EQ' EQ
        exact ⟨behavior_app t0 beh1, behavior_app_assoc t t0 beh1⟩
    | Terminates => simp [behavior_app] at EQ'
    | Diverges => simp [behavior_app] at EQ'
    | Reacts => simp [behavior_app] at EQ'

end SEPARATE_COMPILATION

end CompCert.Complements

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

import CompCert.backend.CleanupLabels
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 backend/CleanupLabelsproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.CleanupLabelsproof

/-! Correctness proof for clean-up of labels -/

-- Rocq: From Coq Require Import FSets.
-- Rocq: Require Import Coqlib Ordered Integers.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Values Memory Events Globalenvs Smallstep.
-- Rocq: Require Import Op Locations Linear.
-- Rocq: Require Import CleanupLabels.
open CompCert.Coqlib CompCert.Ordered CompCert.Integers CompCert.AST CompCert.Linking
  CompCert.Values CompCert.Events CompCert.Globalenvs CompCert.Smallstep CompCert.Op
  CompCert.Locations CompCert.Linear CompCert.CleanupLabels

-- Rocq: Module LabelsetFacts := FSetFacts.Facts(Labelset).
-- (omitted: label sets are lists in the port, EXCEPTIONS.md)

def match_prog (p tp : Linear.program) :=
  Linking.match_program (fun _ctx f tf => tf = CleanupLabels.transf_fundef f) Eq p tp

theorem transf_program_match :
    ∀ p, match_prog p (CleanupLabels.transf_program p) := by
  intro p; exact Linking.match_transform_program CleanupLabels.transf_fundef p

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfTotalLink` (no declaration in
-- Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the instance is declared.
private instance TransfCleanupLabelsLink : Linking.TransfLink match_prog :=
  Linking.TransfTotalLink CleanupLabels.transf_function

section CLEANUP

variable {prog tprog : Linear.program}
variable (TRANSL : match_prog prog tprog)

local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

-- Lean: the port's semantics take the external-call specification `S`.
variable (S : ExtSpec)

include TRANSL in
theorem symbols_preserved :
    ∀ id,
    Genv.find_symbol tge id = Genv.find_symbol ge id :=
  Globalenvs.Genv.find_symbol_transf TRANSL

include TRANSL in
theorem senv_preserved :
    Globalenvs.Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Globalenvs.Genv.senv_transf TRANSL

-- Lean: the symbol environments are equal (stronger than Rocq's `Senv.equiv`): the port's
-- external-call specification has no symbol-preservation property (Rocq's `ec_symbols_preserved`),
-- so external calls are transported along this equality (lean/support/SenvEq).
include TRANSL in
private theorem senv_preserved_eq :
    Genv.to_senv tge = Genv.to_senv ge :=
  SenvEq.senv_eq_of_equiv (senv_preserved TRANSL) (Genv.globalenvs_match TRANSL).mge_next

include TRANSL in
theorem functions_translated :
    ∀ v f,
    Genv.find_funct ge v = some f →
    Genv.find_funct tge v = some (CleanupLabels.transf_fundef f) :=
  Globalenvs.Genv.find_funct_transf TRANSL

include TRANSL in
theorem function_ptr_translated :
    ∀ v f,
    Genv.find_funct_ptr ge v = some f →
    Genv.find_funct_ptr tge v = some (CleanupLabels.transf_fundef f) :=
  Globalenvs.Genv.find_funct_ptr_transf TRANSL

theorem sig_function_translated :
    ∀ f,
    Linear.funsig (CleanupLabels.transf_fundef f) = Linear.funsig f := by
  intro f
  cases f <;> rfl

include TRANSL in
theorem find_function_translated :
    ∀ ros ls f,
    find_function ge ros ls = some f →
    find_function tge ros ls = some (CleanupLabels.transf_fundef f) := by
  intro ros ls f hfind
  cases ros with
  | inl reg => exact functions_translated TRANSL _ _ hfind
  | inr id =>
      simp only [find_function] at hfind ⊢
      rw [symbols_preserved TRANSL id]
      cases hs : Genv.find_symbol ge id with
      | none => simp [hs] at hfind
      | some block =>
          simp only [hs, Option.bind_some] at hfind ⊢
          exact function_ptr_translated TRANSL _ _ hfind

/-! Correctness of `labels_branched_to`. -/

def instr_branches_to (i : instruction) (lbl : label) : Prop :=
  match i with
  | .Lgoto lbl' => lbl = lbl'
  | .Lcond _cond _args lbl' => lbl = lbl'
  | .Ljumptable _arg tbl => lbl ∈ tbl
  | _ => False

theorem add_label_branched_to_incr :
    ∀ ls i, ls ⊆ add_label_branched_to ls i := by
  intro ls i label hmem
  cases i <;> simp [add_label_branched_to, hmem]

theorem add_label_branched_to_contains :
    ∀ ls i lbl,
    instr_branches_to i lbl →
    lbl ∈ add_label_branched_to ls i := by
  intro ls i lbl hbranch
  cases i <;> simp [instr_branches_to, add_label_branched_to] at hbranch ⊢
  · exact .inl hbranch
  · exact .inl hbranch
  · exact .inl hbranch

theorem labels_branched_to_correct :
    ∀ c i lbl,
    i ∈ c → instr_branches_to i lbl → lbl ∈ labels_branched_to c := by
  intro c i lbl hin hbranch
  have H1 : ∀ (c' : code) bto, bto ⊆ c'.foldl add_label_branched_to bto := by
    intro c'
    induction c' with
    | nil => exact fun _ _ h => h
    | cons a c' ih =>
        exact fun bto label h => ih _ (add_label_branched_to_incr bto a h)
  have H2 : ∀ (c' : code) bto, i ∈ c' → lbl ∈ c'.foldl add_label_branched_to bto := by
    intro c'
    induction c' with
    | nil => intro _ h; contradiction
    | cons a c' ih =>
        intro bto h
        rcases List.mem_cons.mp h with rfl | htail
        · exact H1 c' _ (add_label_branched_to_contains bto i lbl hbranch)
        · exact ih _ htail
  exact H2 c [] hin

/-! Commutation with `find_label`. -/

theorem remove_unused_labels_cons :
    ∀ bto i c,
    remove_unused_labels bto (i :: c) =
    match i with
    | .Llabel lbl =>
        if lbl ∈ bto then i :: remove_unused_labels bto c else remove_unused_labels bto c
    | _ =>
        i :: remove_unused_labels bto c := by
  intro bto i c
  simp only [remove_unused_labels]
  rw [Coqlib.list_fold_right_eq]
  cases i <;> simp only [remove_unused, Labelset.mem, decide_eq_true_eq]

theorem find_label_commut :
    ∀ lbl bto,
    lbl ∈ bto →
    ∀ c c',
    find_label lbl c = some c' →
    find_label lbl (remove_unused_labels bto c) = some (remove_unused_labels bto c') := by
  intro lbl bto hlabel c c' hfind
  induction c with
  | nil => simp [find_label] at hfind
  | cons instr code ih =>
      cases instr <;>
        simp only [remove_unused_labels_cons, find_label, is_label] at hfind ⊢
      case Llabel declared =>
        by_cases heq : lbl = declared
        · subst declared
          simp only [beq_self_eq_true, if_true] at hfind ⊢
          cases hfind
          simp [find_label, is_label, hlabel]
        · have hbeq : (lbl == declared) = false := by
            exact beq_eq_false_iff_ne.mpr heq
          simp only [heq, ↓reduceIte, Bool.false_eq_true] at hfind ⊢
          by_cases hdeclared : declared ∈ bto
          · simp only [hdeclared, if_true, find_label, is_label, heq, ↓reduceIte,
              hbeq, Bool.false_eq_true, if_false]
            exact ih hfind
          · simp [hdeclared, ih hfind]
      all_goals exact ih hfind

theorem find_label_translated :
    ∀ f i c' lbl c,
    i :: c' ⊆ f.fn_code →
    find_label lbl f.fn_code = some c →
    instr_branches_to i lbl →
    find_label lbl (CleanupLabels.transf_function f).fn_code =
       some (remove_unused_labels (labels_branched_to f.fn_code) c) := by
  intro f i c' lbl c hincl hfind hbranch
  apply find_label_commut
  · exact labels_branched_to_correct _ i lbl (hincl (by simp)) hbranch
  · exact hfind

theorem find_label_incl :
    ∀ lbl c c', find_label lbl c = some c' → c' ⊆ c := by
  intro lbl c c' hfind
  induction c with
  | nil => simp [find_label] at hfind
  | cons instr code ih =>
      intro item hitem
      simp only [find_label] at hfind
      split at hfind
      · cases hfind
        exact List.mem_cons_of_mem instr hitem
      · exact List.mem_cons_of_mem instr (ih hfind hitem)

/-! Correctness of clean-up -/

inductive match_stackframes : Linear.stackframe → Linear.stackframe → Prop where
  | match_stackframe_intro {f sp ls c} :
      c ⊆ f.fn_code →
      match_stackframes
        ⟨f, sp, ls, c⟩
        ⟨CleanupLabels.transf_function f, sp, ls,
          remove_unused_labels (labels_branched_to f.fn_code) c⟩

inductive match_states : Linear.state → Linear.state → Prop where
  | match_states_intro {s f sp c ls m ts}
        (STACKS : list_forall2 match_stackframes s ts)
        (INCL : c ⊆ f.fn_code) :
      match_states (.State s f sp c ls m)
                   (.State ts (CleanupLabels.transf_function f) sp
                     (remove_unused_labels (labels_branched_to f.fn_code) c) ls m)
  | match_states_call {s f ls m ts} :
      list_forall2 match_stackframes s ts →
      match_states (.Callstate s f ls m)
                   (.Callstate ts (CleanupLabels.transf_fundef f) ls m)
  | match_states_return {s ls m ts} :
      list_forall2 match_stackframes s ts →
      match_states (.Returnstate s ls m)
                   (.Returnstate ts ls m)

def measure (st : Linear.state) : Nat :=
  match st with
  | .State _s _f _sp c _ls _m => List.length c
  | _ => 0

theorem match_parent_locset :
    ∀ s ts,
    list_forall2 match_stackframes s ts →
    parent_locset ts = parent_locset s := by
  intro s ts h
  cases h with
  | list_forall2_nil => rfl
  | list_forall2_cons _ _ _ _ hframe _ => cases hframe; rfl

-- Lean: the tail of an included code is included (Rocq: `eauto with coqlib`).
private theorem incl_cons_inv (instr : instruction) (code whole : Linear.code)
    (h : instr :: code ⊆ whole) : code ⊆ whole :=
  fun _ hm => h (List.mem_cons_of_mem instr hm)

include TRANSL in
theorem transf_step_correct :
    ∀ s1 t s2, Linear.step S ge s1 t s2 →
    ∀ s1' (_MS : match_states s1 s1'),
    (∃ s2', Linear.step S tge s1' t s2' ∧ match_states s2 s2')
    ∨ (measure s2 < measure s1 ∧ t = Events.E0 ∧ match_states s2 s1') := by
  intro s1 t s2 hstep s1' MS
  cases hstep with
  | exec_Lgetstack stack fn sp slot ofs ty dst code locs m locs' hlocs =>
      cases MS with
      | match_states_intro STACKS INCL =>
          refine .inl ⟨_, ?_, .match_states_intro STACKS (incl_cons_inv _ _ _ INCL)⟩
          rw [remove_unused_labels_cons]
          apply step.exec_Lgetstack
          exact hlocs
  | exec_Lsetstack stack fn sp src slot ofs ty code locs m locs' hlocs =>
      cases MS with
      | match_states_intro STACKS INCL =>
          refine .inl ⟨_, ?_, .match_states_intro STACKS (incl_cons_inv _ _ _ INCL)⟩
          rw [remove_unused_labels_cons]
          apply step.exec_Lsetstack
          exact hlocs
  | exec_Lop stack fn sp op args res code locs m value locs' heval hlocs =>
      cases MS with
      | match_states_intro STACKS INCL =>
          have hteval : Op.eval_operation tge sp op (reglist locs args) m = some value := by
            rw [Op.eval_operation_preserved (symbols_preserved TRANSL)]
            exact heval
          refine .inl ⟨_, ?_, .match_states_intro STACKS (incl_cons_inv _ _ _ INCL)⟩
          rw [remove_unused_labels_cons]
          apply step.exec_Lop <;> assumption
  | exec_Lload stack fn sp chunk addr args dst code locs m address value locs'
      heval hload hlocs =>
      cases MS with
      | match_states_intro STACKS INCL =>
          have hteval : Op.eval_addressing tge sp addr (reglist locs args) = some address := by
            rw [Op.eval_addressing_preserved (symbols_preserved TRANSL)]
            exact heval
          refine .inl ⟨_, ?_, .match_states_intro STACKS (incl_cons_inv _ _ _ INCL)⟩
          rw [remove_unused_labels_cons]
          apply step.exec_Lload <;> assumption
  | exec_Lstore stack fn sp chunk addr args src code locs m m' address locs'
      heval hstore hlocs =>
      cases MS with
      | match_states_intro STACKS INCL =>
          have hteval : Op.eval_addressing tge sp addr (reglist locs args) = some address := by
            rw [Op.eval_addressing_preserved (symbols_preserved TRANSL)]
            exact heval
          refine .inl ⟨_, ?_, .match_states_intro STACKS (incl_cons_inv _ _ _ INCL)⟩
          rw [remove_unused_labels_cons]
          apply step.exec_Lstore <;> assumption
  | exec_Lcall stack fn sp sig callee code locs m fd hfind hsig =>
      cases MS with
      | match_states_intro STACKS INCL =>
          have htfind := find_function_translated TRANSL _ _ _ hfind
          have htsig : Linear.funsig (CleanupLabels.transf_fundef fd) = sig := by
            rw [sig_function_translated]
            exact hsig.symm
          refine .inl ⟨_, ?_, .match_states_call (list_forall2_cons _ _ _ _
            (.match_stackframe_intro (incl_cons_inv _ _ _ INCL)) STACKS)⟩
          rw [remove_unused_labels_cons]
          exact step.exec_Lcall _ _ _ _ _ _ _ _ _ htfind htsig.symm
  | exec_Ltailcall stack fn stk sig callee code locs m locs' fd m'
      hlocs hfind hsig hfree =>
      cases MS with
      | match_states_intro STACKS INCL =>
          have htfind : find_function tge callee locs' =
              some (CleanupLabels.transf_fundef fd) := find_function_translated TRANSL _ _ _ hfind
          have htsig : Linear.funsig (CleanupLabels.transf_fundef fd) = sig := by
            rw [sig_function_translated]
            exact hsig.symm
          refine .inl ⟨_, ?_, .match_states_call STACKS⟩
          rw [remove_unused_labels_cons]
          apply step.exec_Ltailcall
          · rw [match_parent_locset _ _ STACKS]
            exact hlocs
          · exact htfind
          · exact htsig.symm
          · exact hfree
  | exec_Lbuiltin stack fn sp locs m ef args res code vargs trace value locs' m'
      hargs hcall hlocs =>
      cases MS with
      | match_states_intro STACKS INCL =>
          have htargs := Events.eval_builtin_args_preserved (symbols_preserved TRANSL) _ _ hargs
          have htcall : Events.external_call S ef tge vargs m t value m' := by
            rw [senv_preserved_eq TRANSL]
            exact hcall
          refine .inl ⟨_, ?_, .match_states_intro STACKS (incl_cons_inv _ _ _ INCL)⟩
          rw [remove_unused_labels_cons]
          exact step.exec_Lbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ htargs htcall hlocs
  | exec_Llabel stack fn sp label code locs m =>
      cases MS with
      | match_states_intro STACKS INCL =>
          by_cases hkeep : label ∈ labels_branched_to fn.fn_code
          · refine .inl ⟨_, ?_, .match_states_intro STACKS (incl_cons_inv _ _ _ INCL)⟩
            simpa [remove_unused_labels_cons, hkeep] using
              (step.exec_Llabel (S := S) («ge» := tge)
                _ (CleanupLabels.transf_function fn) sp label
                (remove_unused_labels (labels_branched_to fn.fn_code) code) locs m)
          · exact .inr ⟨by simp [measure], rfl,
              by simpa [remove_unused_labels_cons, hkeep] using
                (match_states.match_states_intro STACKS (incl_cons_inv _ _ _ INCL))⟩
  | exec_Lgoto stack fn sp label code locs m suffix hfind =>
      cases MS with
      | match_states_intro STACKS INCL =>
          have htfind := find_label_translated fn _ _ _ _ INCL hfind
            (show instr_branches_to (.Lgoto label) label from rfl)
          refine .inl ⟨_, ?_, .match_states_intro STACKS (find_label_incl _ _ _ hfind)⟩
          rw [remove_unused_labels_cons]
          apply step.exec_Lgoto
          exact htfind
  | exec_Lcond_true stack fn sp cond args label code locs m locs' suffix
      heval hlocs hfind =>
      cases MS with
      | match_states_intro STACKS INCL =>
          have htfind := find_label_translated fn _ _ _ _ INCL hfind
            (show instr_branches_to (.Lcond cond args label) label from rfl)
          refine .inl ⟨_, ?_, .match_states_intro STACKS (find_label_incl _ _ _ hfind)⟩
          rw [remove_unused_labels_cons]
          apply step.exec_Lcond_true <;> assumption
  | exec_Lcond_false stack fn sp cond args label code locs m locs' heval hlocs =>
      cases MS with
      | match_states_intro STACKS INCL =>
          refine .inl ⟨_, ?_, .match_states_intro STACKS (incl_cons_inv _ _ _ INCL)⟩
          rw [remove_unused_labels_cons]
          apply step.exec_Lcond_false <;> assumption
  | exec_Ljumptable stack fn sp arg table code locs m n label suffix locs'
      harg hnth hfind hlocs =>
      cases MS with
      | match_states_intro STACKS INCL =>
          have hmem : label ∈ table := list_nth_z_in _ _ _ hnth
          have htfind := find_label_translated fn _ _ _ _ INCL hfind
            (show instr_branches_to (.Ljumptable arg table) label from hmem)
          refine .inl ⟨_, ?_, .match_states_intro STACKS (find_label_incl _ _ _ hfind)⟩
          rw [remove_unused_labels_cons]
          apply step.exec_Ljumptable <;> assumption
  | exec_Lreturn stack fn stk code locs m m' hfree =>
      cases MS with
      | match_states_intro STACKS INCL =>
          rename_i ts
          refine .inl ⟨state.Returnstate ts
            (LTL.return_regs (parent_locset ts) locs) m', ?_, ?_⟩
          · rw [remove_unused_labels_cons]
            apply step.exec_Lreturn
            exact hfree
          · rw [match_parent_locset _ _ STACKS]
            exact .match_states_return STACKS
  | exec_function_internal stack fn locs m m' stk locs' halloc hlocs =>
      cases MS with
      | match_states_call STACKS =>
          refine .inl ⟨_, ?_, .match_states_intro STACKS (fun _ h => h)⟩
          apply step.exec_function_internal <;> assumption
  | exec_function_external stack ef args result locs locs' m trace m'
      hargs hcall hlocs =>
      cases MS with
      | match_states_call STACKS =>
          have htcall : Events.external_call S ef tge args m t result m' := by
            rw [senv_preserved_eq TRANSL]
            exact hcall
          refine .inl ⟨_, ?_, .match_states_return STACKS⟩
          apply step.exec_function_external <;> assumption
  | exec_return fn sp callerLocs code stack locs m =>
      cases MS with
      | match_states_return STACKS =>
          cases STACKS with
          | list_forall2_cons _ _ _ _ hframe STACKS =>
              cases hframe with
              | match_stackframe_intro INCL =>
                  exact .inl ⟨_, .exec_return _ _ _ _ _ _ _, .match_states_intro STACKS INCL⟩

include TRANSL in
theorem transf_initial_states :
    ∀ st1, initial_state prog st1 →
    ∃ st2, initial_state tprog st2 ∧ match_states st1 st2 := by
  intro st1 hsource
  cases hsource with
  | initial_state_intro block fd m hmem hsym hfun hsig =>
      have htmem : Genv.init_mem tprog = some m := Genv.init_mem_transf TRANSL _ hmem
      have htsym : Genv.find_symbol tge tprog.prog_main = some block := by
        rw [Linking.match_program_main TRANSL, symbols_preserved TRANSL]
        exact hsym
      have htfun := function_ptr_translated TRANSL _ _ hfun
      have htsig : Linear.funsig (CleanupLabels.transf_fundef fd) = AST.signature_main := by
        rw [sig_function_translated]
        exact hsig
      exact ⟨_, .initial_state_intro block (CleanupLabels.transf_fundef fd) m htmem htsym htfun htsig,
        .match_states_call list_forall2_nil⟩

theorem transf_final_states :
    ∀ st1 st2 r,
    match_states st1 st2 → final_state st1 r → final_state st2 r := by
  intro st1 st2 r hstates hfinal
  cases hfinal with
  | final_state_intro locs m result hresult =>
      cases hstates with
      | match_states_return hstacks =>
          cases hstacks
          exact .final_state_intro _ _ _ hresult

include TRANSL in
theorem transf_program_correct :
    Smallstep.forward_simulation (Linear.semantics S prog) (Linear.semantics S tprog) := by
  apply Smallstep.forward_simulation_opt _ _ (senv_preserved TRANSL).2.1 match_states
  · exact transf_initial_states TRANSL
  · exact transf_final_states
  · exact transf_step_correct TRANSL S

end CLEANUP

end CompCert.CleanupLabelsproof

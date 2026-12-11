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

import CompCert.backend.CSE
import CompCert.x86.CombineOpproof
import CompCert.lean.support.RTLtypingPositiveProof
import CompCert.lean.support.CSEPositive
import CompCert.lean.support.ExtSpecProps
import CompCert.lean.support.SenvEq
import CompCert.lean.support.ValueAnalysisProps

-- Lean port of CompCert 3.17 backend/CSEproof.v; differences: see docs/mirror/ADAPTATIONS.md

-- Lean: the private helpers (the cases of Rocq's proofs, with explicit programs) are stated over
--   Rocq's relations, like the Rocq-named statements; external calls are transported along the
--   equality of the symbol environments `Genv.to_senv` (`senvPreserved`, stronger than
--   `Senv.equiv`).

namespace CompCert.CSEproof

/-! Correctness proof for common subexpression elimination. -/

-- Rocq: Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.
-- Rocq: Require Import AST CompCert.Linking.
-- Rocq: Require Import Values Memory Builtins Events Globalenvs Smallstep.
-- Rocq: Require Import Op Registers RTL.
-- Rocq: Require Import ValueDomain ValueAOp ValueAnalysis.
-- Rocq: Require Import CSEdomain CombineOp CombineOpproof CSE.
-- (Lean: CombineOp is not opened: its `valnum` clashes with CSEdomain's.)
open CompCert.Coqlib CompCert.Maps CompCert.Errors CompCert.Integers CompCert.Floats
  CompCert.Lattice CompCert.Kildall CompCert.AST CompCert.Linking CompCert.Values CompCert.Builtins
  CompCert.Events CompCert.Globalenvs CompCert.Smallstep CompCert.Op CompCert.Registers CompCert.RTL
  CompCert.ValueDomain CompCert.ValueAOp CompCert.ValueAnalysis CompCert.CSEdomain
  CompCert.CombineOpproof CompCert.CSE

def match_prog (prog tprog : RTL.program) :=
  CompCert.Linking.match_program
    (fun cu f tf => CSE.transf_fundef (prog_defmap cu) (ValueAnalysis.romem_for cu) f = .OK tf)
    Eq prog tprog

theorem transf_program_match :
    ∀ prog tprog, CSE.transf_program prog = .OK tprog → match_prog prog tprog := by
  intro prog tprog h
  exact CompCert.Linking.match_transform_partial_program_contextual _ _ _ _ h (fun _ _ h => h)

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfPartialContextualLink` (no
-- declaration in Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the
-- instance is declared (ADAPTATIONS LP1).
private instance TransfCSELink : CompCert.Linking.TransfLink match_prog :=
  CompCert.Linking.TransfPartialContextualLink2 CSE.transf_function prog_defmap ValueAnalysis.romem_for

-- Lean: a function definition translated in some compilation unit in `linkorder` with the
-- program (the per-instruction lemmas below).
private def TransfFd (p : RTL.program) (fd tfd : RTL.fundef) : Prop :=
  ∃ cu, CompCert.Linking.linkorder cu p ∧
    CSE.transf_fundef (prog_defmap cu) (ValueAnalysis.romem_for cu) fd = .OK tfd

/-! # Soundness of operations over value numberings -/

theorem wf_equation_incr :
    ∀ next1 next2 e,
    wf_equation next1 e → Ple next1 next2 → wf_equation next2 e := by
  intro next1 next2 e hwf hle
  rcases hwf with ⟨hlhs, hrhs⟩
  exact ⟨Nat.lt_of_lt_of_le hlhs hle,
    fun value hmem => Nat.lt_of_lt_of_le (hrhs value hmem) hle⟩

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem wfEquationMono {first next : valnum} {equation : equation}
    (hwf : wf_equation first equation) (hle : first ≤ next) :
    wf_equation next equation := by
  rcases hwf with ⟨hlhs, hrhs⟩
  exact ⟨Nat.lt_of_lt_of_le hlhs hle,
    fun value hmem => Nat.lt_of_lt_of_le (hrhs value hmem) hle⟩

/-! Extensionality with respect to valuations. -/

def valu_agree (valu1 valu2 : valuation) (upto : valnum) :=
  ∀ v, Plt v upto → valu2 v = valu1 v

theorem valu_agree_refl :
    ∀ valu upto, valu_agree valu valu upto := by
  intro valu upto v _
  rfl

-- Lean: the previous port's name of `valu_agree` is used by the private lemmas below.
private abbrev ValuAgree := valu_agree

section EXTEN

variable (valu1 : valuation)
variable (upto : valnum)
variable (valu2 : valuation)
variable (AGREE : valu_agree valu1 valu2 upto)
variable (ge : RTL.genv)
variable (sp : val)
variable (rs : RTL.regset)
variable (m : Mem.mem)

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem mapValuAgree {first second : valuation} {upto : valnum}
    (hagree : ValuAgree first second upto) {values : List valnum}
    (hbound : ∀ value ∈ values, value < upto) :
    values.map second = values.map first := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      simp only [List.map_cons]
      rw [hagree value (hbound value (by simp))]
      exact congrArg (List.cons (first value))
        (ih (fun v hv => hbound v (by simp [hv])))
include AGREE in
theorem valnums_val_exten :
    ∀ (vl : List valnum),
    (∀ v, v ∈ vl → Plt v upto) →
    vl.map valu2 = vl.map valu1 :=
  fun _ h => mapValuAgree AGREE h

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem evalBuiltinArgValuAgree {first second : valuation} {upto : valnum}
    (hagree : ValuAgree first second upto) {ge : Globalenvs.Senv.t} {sp : val} {mem : Mem.mem}
    {arg : builtin_arg valnum} {value : val}
    (heval : Events.eval_builtin_arg ge first sp mem arg value)
    (hbound : ∀ v ∈ params_of_builtin_arg arg, v < upto) :
    Events.eval_builtin_arg ge second sp mem arg value := by
  induction heval with
  | eval_BA x =>
      have hx := hagree x (hbound x (by simp [params_of_builtin_arg, params_of_builtin_arg]))
      simpa [hx] using (Events.eval_builtin_arg.eval_BA («ge» := ge) (e := second)
        (sp := sp) (m := mem) x)
  | eval_BA_int n => exact .eval_BA_int n
  | eval_BA_long n => exact .eval_BA_long n
  | eval_BA_float n => exact .eval_BA_float n
  | eval_BA_single n => exact .eval_BA_single n
  | eval_BA_loadstack chunk ofs value hload => exact .eval_BA_loadstack chunk ofs value hload
  | eval_BA_addrstack ofs => exact .eval_BA_addrstack ofs
  | eval_BA_loadglobal chunk id ofs value hload =>
      exact .eval_BA_loadglobal chunk id ofs value hload
  | eval_BA_addrglobal id ofs => exact .eval_BA_addrglobal id ofs
  | eval_BA_splitlong hi lo vhi vlo _ _ ihhi ihlo =>
      exact .eval_BA_splitlong hi lo vhi vlo
        (ihhi fun v hv => hbound v (by
          change v ∈ (params_of_builtin_arg hi) ++ (params_of_builtin_arg lo)
          exact List.mem_append.mpr (Or.inl hv)))
        (ihlo fun v hv => hbound v (by
          change v ∈ (params_of_builtin_arg hi) ++ (params_of_builtin_arg lo)
          exact List.mem_append.mpr (Or.inr hv)))
  | eval_BA_addptr left right vl vr _ _ ihl ihr =>
      exact .eval_BA_addptr left right vl vr
        (ihl fun v hv => hbound v (by
          change v ∈ (params_of_builtin_arg left) ++ (params_of_builtin_arg right)
          exact List.mem_append.mpr (Or.inl hv)))
        (ihr fun v hv => hbound v (by
          change v ∈ (params_of_builtin_arg left) ++ (params_of_builtin_arg right)
          exact List.mem_append.mpr (Or.inr hv)))
include AGREE in
theorem builtin_arg_val_exten :
    ∀ a v,
    Events.eval_builtin_arg ge valu1 sp m a v →
    (∀ vn, vn ∈ params_of_builtin_arg a → Plt vn upto) →
    Events.eval_builtin_arg ge valu2 sp m a v :=
  fun _ _ h1 h2 => evalBuiltinArgValuAgree AGREE h1 h2

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem evalBuiltinArgsValuAgree {first second : valuation} {upto : valnum}
    (hagree : ValuAgree first second upto) {ge : Globalenvs.Senv.t} {sp : val} {mem : Mem.mem}
    {args : List (builtin_arg valnum)} {values : List val}
    (heval : Events.eval_builtin_args ge first sp mem args values)
    (hbound : ∀ v ∈ params_of_builtin_args args, v < upto) :
    Events.eval_builtin_args ge second sp mem args values := by
  induction heval with
  | list_forall2_nil => exact .list_forall2_nil
  | list_forall2_cons arg args value values harg _ ih =>
      apply list_forall2.list_forall2_cons arg args value values
      · exact evalBuiltinArgValuAgree hagree harg (fun v hv => hbound v (by
          change v ∈ (params_of_builtin_arg arg) ++ args.foldr (fun item rest => (params_of_builtin_arg item) ++ rest) []
          exact List.mem_append.mpr (Or.inl hv)))
      · exact ih (fun v hv => hbound v (by
          change v ∈ (params_of_builtin_arg arg) ++ args.foldr (fun item rest => (params_of_builtin_arg item) ++ rest) []
          exact List.mem_append.mpr (Or.inr hv)))
include AGREE in
theorem builtin_args_val_exten :
    ∀ al vl,
    Events.eval_builtin_args ge valu1 sp m al vl →
    (∀ vn, vn ∈ params_of_builtin_args al → Plt vn upto) →
    Events.eval_builtin_args ge valu2 sp m al vl :=
  fun _ _ h1 h2 =>
    (evalBuiltinArgsValuAgree AGREE h1 h2)

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem rhsEvalToValuAgree {first second : valuation} {upto : valnum}
    (hagree : ValuAgree first second upto) {ge : RTL.genv} {sp : val}
    {mem : Mem.mem} {rhs : rhs} {value : val}
    (heval : rhs_eval_to first ge sp mem rhs value)
    (hbound : ∀ v ∈ valnums_rhs rhs, v < upto) :
    rhs_eval_to second ge sp mem rhs value := by
  cases heval with
  | op_eval_to hop =>
      constructor
      have hmap := mapValuAgree hagree (fun v hv => hbound v (by simpa [valnums_rhs] using hv))
      rw [hmap]
      exact hop
  | load_eval_to haddr hload =>
      apply rhs_eval_to.load_eval_to
      · have hmap := mapValuAgree hagree
            (fun v hv => hbound v (by simpa [valnums_rhs] using hv))
        rw [hmap]
        exact haddr
      · exact hload
  | builtin_eval_to hargs hsem =>
      exact .builtin_eval_to (evalBuiltinArgsValuAgree hagree (hargs) hbound) hsem
include AGREE in
theorem rhs_eval_to_exten :
    ∀ r v,
    rhs_eval_to valu1 ge sp m r v →
    (∀ v, v ∈ valnums_rhs r → Plt v upto) →
    rhs_eval_to valu2 ge sp m r v :=
  fun _ _ h1 h2 => rhsEvalToValuAgree AGREE h1 h2

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem rhsValidValuAgree {first second : valuation} {upto : valnum}
    (hagree : ValuAgree first second upto) {ge : RTL.genv} {sp : val}
    {rhs : rhs} (hvalid : rhs_valid first ge sp rhs)
    (hbound : ∀ v ∈ valnums_rhs rhs, v < upto) :
    rhs_valid second ge sp rhs := by
  cases hvalid with
  | op_valid sp op args => exact .op_valid sp op args
  | load_valid haddr hmatch hgenv hstack =>
      apply rhs_valid.load_valid
      · have hmap := mapValuAgree hagree
            (fun v hv => hbound v (by simpa [valnums_rhs] using hv))
        rw [hmap]
        exact haddr
      · exact hmatch
      · exact hgenv
      · exact hstack
  | builtin_valid sp fn args => exact .builtin_valid sp fn args
include AGREE in
theorem rhs_valid_exten :
    ∀ r,
    rhs_valid valu1 ge sp r →
    (∀ v, v ∈ valnums_rhs r → Plt v upto) →
    rhs_valid valu2 ge sp r :=
  fun _ h1 h2 => rhsValidValuAgree AGREE h1 h2

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem equationHoldsValuAgree {first second : valuation} {upto : valnum}
    (hagree : ValuAgree first second upto) {ge : RTL.genv} {sp : val}
    {mem : Mem.mem} {equation : equation}
    (hholds : equation_holds first ge sp mem equation)
    (hwf : wf_equation upto equation) :
    equation_holds second ge sp mem equation := by
  rcases equation with ⟨lhs, strict, rhs⟩
  rcases hwf with ⟨hlhs, hrhs⟩
  cases hholds with
  | eq_holds_strict heval hvalid =>
      exact .eq_holds_strict
        (by simpa [hagree lhs hlhs] using rhsEvalToValuAgree hagree heval hrhs)
        (rhsValidValuAgree hagree hvalid hrhs)
  | eq_holds_lessdef heval hless hvalid =>
      exact .eq_holds_lessdef (rhsEvalToValuAgree hagree heval hrhs)
        (by simpa [hagree lhs hlhs] using hless)
        (rhsValidValuAgree hagree hvalid hrhs)
include AGREE in
theorem equation_holds_exten :
    ∀ e,
    equation_holds valu1 ge sp m e →
    wf_equation upto e →
    equation_holds valu2 ge sp m e :=
  -- Lean: the previous port's lemma carries an unused register set.
  fun _ h1 h2 => equationHoldsValuAgree AGREE h1 h2

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem numberingHoldsValuAgree {first second : valuation} {upto : valnum}
    (hagree : ValuAgree first second upto) {ge : RTL.genv} {sp : val}
    {regs : RTL.regset} {mem : Mem.mem} {numbering : numbering}
    (hholds : numbering_holds first ge sp regs mem numbering)
    (hle : numbering.num_next ≤ upto) :
    numbering_holds second ge sp regs mem numbering := by
  refine ⟨hholds.num_holds_wf, ?_, ?_⟩
  · intro equation hmem
    exact equationHoldsValuAgree hagree (hholds.num_holds_eq equation hmem)
      (wfEquationMono (hholds.num_holds_wf.wf_num_eqs equation hmem) hle)
  · intro reg value hget
    rw [hagree value (Nat.lt_of_lt_of_le (hholds.num_holds_wf.wf_num_reg reg value hget) hle)]
    exact hholds.num_holds_reg reg value hget
include AGREE in
theorem numbering_holds_exten :
    ∀ n,
    numbering_holds valu1 ge sp rs m n →
    Ple n.num_next upto →
    numbering_holds valu2 ge sp rs m n :=
  fun _ h1 h2 => numberingHoldsValuAgree AGREE h1 h2

end EXTEN

-- Rocq: Ltac splitall := repeat (match goal with |- _ /\ _ => split end).

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem valnumRegHolds {first : valuation} {ge : RTL.genv} {sp : val}
    {regs : RTL.regset} {mem : Mem.mem} {numbering result : CSEdomain.numbering}
    {reg : reg} {value : valnum}
    (hreg : 0 < reg)
    (hholds : numbering_holds first ge sp regs mem numbering)
    (hrun : valnum_reg numbering reg = (result, value)) :
    ∃ second,
      numbering_holds second ge sp regs mem result ∧
      regs.get reg = second value ∧
      ValuAgree first second numbering.num_next ∧
      value < result.num_next ∧ numbering.num_next ≤ result.num_next := by
  unfold valnum_reg at hrun
  cases hget : numbering.num_reg.get reg with
  | some old =>
      simp [hget] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨first, hholds, hholds.num_holds_reg reg old hget,
        fun _ _ => rfl, hholds.num_holds_wf.wf_num_reg reg old hget, Nat.le_refl _⟩
  | none =>
      simp [hget] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      let second : valuation := fun candidate =>
        if candidate = numbering.num_next then regs.get reg else first candidate
      have hagree : ValuAgree first second numbering.num_next := by
        intro candidate hlt
        simp [second, Nat.ne_of_lt hlt]
      refine ⟨second, ?_, by simp [second], hagree,
        Nat.lt_succ_self _, Nat.le_succ _⟩
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨Nat.succ_pos _, ?_, ?_, ?_, ?_, ?_⟩
        · intro equation heq
          exact wfEquationMono (hholds.num_holds_wf.wf_num_eqs equation heq) (Nat.le_succ _)
        · intro equation heq
          exact hholds.num_holds_wf.equationsPositive equation heq
        · intro other mapped hmap
          by_cases heq : other = reg
          · subst other
            rw [Maps.PTree.gss _ hreg _ _] at hmap
            have hmapped : mapped = numbering.num_next := (Option.some.inj hmap).symm
            subst mapped
            exact Nat.lt_succ_self _
          · rw [Maps.PTree.gso _ _ _ _ heq] at hmap
            exact Nat.lt.step (hholds.num_holds_wf.wf_num_reg other mapped hmap)
        · intro other mapped hmap
          by_cases heq : other = reg
          · subst other
            rw [Maps.PTree.gss _ hreg _ _] at hmap
            cases hmap
            exact hholds.num_holds_wf.nextPositive
          · rw [Maps.PTree.gso _ _ _ _ heq] at hmap
            exact hholds.num_holds_wf.regsPositive other mapped hmap
        · intro other mapped hmem
          by_cases heq : mapped = numbering.num_next
          · subst mapped
            rw [PMap.get, PMap.set, Maps.PTree.gss _ hholds.num_holds_wf.nextPositive _ _] at hmem
            simp at hmem
            subst other
            exact Maps.PTree.gss _ hreg _ _
          · rw [PMap.get, PMap.set, Maps.PTree.gso _ _ _ _ heq] at hmem
            have hold := hholds.num_holds_wf.wf_num_val other mapped hmem
            by_cases hor : other = reg
            · subst other
              rw [hget] at hold
              contradiction
            · rw [Maps.PTree.gso _ _ _ _ hor]
              exact hold
      · intro equation heq
        exact equationHoldsValuAgree hagree (hholds.num_holds_eq equation heq)
          (hholds.num_holds_wf.wf_num_eqs equation heq)
      · intro other mapped hmap
        by_cases heq : other = reg
        · subst other
          rw [Maps.PTree.gss _ hreg _ _] at hmap
          cases hmap
          simp [second]
        · rw [Maps.PTree.gso _ _ _ _ heq] at hmap
          rw [hagree mapped (hholds.num_holds_wf.wf_num_reg other mapped hmap)]
          exact hholds.num_holds_reg other mapped hmap
theorem valnum_reg_holds :
    ∀ valu1 ge sp rs m n r n' v,
    0 < r →
    numbering_holds valu1 ge sp rs m n →
    valnum_reg n r = (n', v) →
    ∃ valu2,
       numbering_holds valu2 ge sp rs m n'
    ∧ rs#r = valu2 v
    ∧ valu_agree valu1 valu2 n.num_next
    ∧ Plt v n'.num_next
    ∧ Ple n.num_next n'.num_next :=
  fun _ _ _ _ _ _ _ _ _ hr h1 h2 => valnumRegHolds hr h1 h2

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem valnumRegsHolds {first : valuation} {ge : RTL.genv} {sp : val}
    {regs : RTL.regset} {mem : Mem.mem} :
    ∀ {input : List reg} {numbering result : CSEdomain.numbering} {values : List valnum},
      RegsPositive input →
      numbering_holds first ge sp regs mem numbering →
      valnum_regs numbering input = (result, values) →
      ∃ second,
        numbering_holds second ge sp regs mem result ∧
        RTL.regs regs input = values.map second ∧
        ValuAgree first second numbering.num_next ∧
        (∀ value ∈ values, value < result.num_next) ∧
        numbering.num_next ≤ result.num_next := by
  intro input
  induction input generalizing first with
  | nil =>
      intro numbering result values _ hholds hrun
      simp [valnum_regs] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨first, hholds, rfl, fun _ _ => rfl, by simp, Nat.le_refl _⟩
  | cons reg tail ih =>
      intro numbering result values hpositive hholds hrun
      simp only [valnum_regs] at hrun
      cases hr : valnum_reg numbering reg with
      | mk numbering₁ value =>
          cases hrs : valnum_regs numbering₁ tail with
          | mk numbering₂ values₂ =>
              simp [hr, hrs] at hrun
              rcases hrun with ⟨rfl, rfl⟩
              obtain ⟨second, hholds₁, hregValue, hagree₁, hvalue, hmono₁⟩ :=
                valnumRegHolds (hpositive reg (by simp)) hholds hr
              obtain ⟨third, hholds₂, htail, hagree₂, hvalues, hmono₂⟩ :=
                ih (fun r hrmem => hpositive r (by simp [hrmem])) hholds₁ hrs
              refine ⟨third, hholds₂, ?_, ?_, ?_, Nat.le_trans hmono₁ hmono₂⟩
              · simp only [RTL.regs, List.map_cons]
                rw [hregValue, hagree₂ value hvalue]
                exact congrArg (List.cons (second value)) htail
              · intro candidate hlt
                rw [hagree₂ candidate (Nat.lt_of_lt_of_le hlt hmono₁)]
                exact hagree₁ candidate hlt
              · intro candidate hmem
                simp only [List.mem_cons] at hmem
                rcases hmem with rfl | hmem
                · exact Nat.lt_of_lt_of_le hvalue hmono₂
                · exact hvalues candidate hmem
theorem valnum_regs_holds :
    ∀ rl valu1 ge sp rs m n n' vl,
    (∀ r, r ∈ rl → 0 < r) →
    numbering_holds valu1 ge sp rs m n →
    valnum_regs n rl = (n', vl) →
    ∃ valu2,
       numbering_holds valu2 ge sp rs m n'
    ∧ rs##rl = vl.map valu2
    ∧ valu_agree valu1 valu2 n.num_next
    ∧ (∀ v, v ∈ vl → Plt v n'.num_next)
    ∧ Ple n.num_next n'.num_next :=
  fun _ _ _ _ _ _ _ _ _ hr h1 h2 => valnumRegsHolds hr h1 h2

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem pmapGetSetSame {A : Type} {key : positive} (hkey : 1 ≤ key)
    (value : A) (map : PMap A) : PMap.get key (PMap.set key value map) = value := by
  simp only [PMap.get, PMap.set]
  rw [Maps.PTree.gss _ hkey _ _]
  rfl
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem pmapGetSetOther {A : Type} {left right : positive}
    (hne : left ≠ right) (value : A) (map : PMap A) :
    PMap.get left (PMap.set right value map) = PMap.get left map := by
  simp only [PMap.get, PMap.set]
  rw [Maps.PTree.gso _ _ _ _ hne]
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem valnumRegValuePositive {numbering result : CSEdomain.numbering}
    {reg : reg} {value : valnum} (hwf : wf_numbering numbering)
    (hrun : valnum_reg numbering reg = (result, value)) : 0 < value := by
  unfold valnum_reg at hrun
  cases hget : numbering.num_reg.get reg with
  | some old =>
      simp [hget] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact hwf.regsPositive reg old hget
  | none =>
      simp [hget] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact hwf.nextPositive
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem valnumRegWf {numbering result : CSEdomain.numbering}
    {reg : reg} {value : valnum} (hreg : 0 < reg)
    (hwf : wf_numbering numbering)
    (hrun : valnum_reg numbering reg = (result, value)) : wf_numbering result := by
  unfold valnum_reg at hrun
  cases hget : numbering.num_reg.get reg with
  | some old =>
      simp [hget] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact hwf
  | none =>
      simp [hget] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      refine ⟨Nat.succ_pos _, ?_, ?_, ?_, ?_, ?_⟩
      · intro equation heq
        exact wfEquationMono (hwf.wf_num_eqs equation heq) (Nat.le_succ _)
      · exact hwf.equationsPositive
      · intro other mapped hmap
        by_cases heq : other = reg
        · subst other
          rw [Maps.PTree.gss _ hreg _ _] at hmap
          cases hmap
          exact Nat.lt_succ_self _
        · rw [Maps.PTree.gso _ _ _ _ heq] at hmap
          exact Nat.lt.step (hwf.wf_num_reg other mapped hmap)
      · intro other mapped hmap
        by_cases heq : other = reg
        · subst other
          rw [Maps.PTree.gss _ hreg _ _] at hmap
          cases hmap
          exact hwf.nextPositive
        · rw [Maps.PTree.gso _ _ _ _ heq] at hmap
          exact hwf.regsPositive other mapped hmap
      · intro other mapped hmem
        by_cases heq : mapped = numbering.num_next
        · subst mapped
          rw [pmapGetSetSame hwf.nextPositive] at hmem
          simp at hmem
          subst other
          exact Maps.PTree.gss _ hreg _ _
        · rw [pmapGetSetOther heq] at hmem
          have hold := hwf.wf_num_val other mapped hmem
          by_cases hor : other = reg
          · subst other
            rw [hget] at hold
            contradiction
          · rw [Maps.PTree.gso _ _ _ _ hor]
            exact hold
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem valnumRegsValuesPositive :
    ∀ {input : List reg} {numbering result : CSEdomain.numbering} {values : List valnum},
      RegsPositive input →
      wf_numbering numbering →
      valnum_regs numbering input = (result, values) →
      ∀ value, value ∈ values → 0 < value := by
  intro input
  induction input with
  | nil =>
      intro numbering result values _ _ hrun value hmem
      simp [valnum_regs] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      simp at hmem
  | cons reg tail ih =>
      intro numbering result values hpositive hwf hrun value hmem
      simp only [valnum_regs] at hrun
      cases hr : valnum_reg numbering reg with
      | mk numbering₁ head =>
          cases hrs : valnum_regs numbering₁ tail with
          | mk numbering₂ rest =>
              simp [hr, hrs] at hrun
              rcases hrun with ⟨rfl, rfl⟩
              simp only [List.mem_cons] at hmem
              rcases hmem with rfl | hmem
              · exact valnumRegValuePositive hwf hr
              · exact ih (fun r hrmem => hpositive r (by simp [hrmem]))
                  (valnumRegWf (hpositive reg (by simp)) hwf hr) hrs value hmem
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem valnumBuiltinArgHolds {ge : RTL.genv} {sp : val}
    {regs : RTL.regset} {mem : Mem.mem} {arg : builtin_arg reg} {value : val}
    (hpositive : BuiltinArgRegsPositive arg)
    (heval : Events.eval_builtin_arg ge regs.get sp mem arg value) :
    ∀ {first : valuation} {numbering result : CSEdomain.numbering}
      {target : builtin_arg valnum},
      numbering_holds first ge sp regs mem numbering →
      valnum_builtin_arg numbering arg = (result, target) →
      ∃ second,
        numbering_holds second ge sp regs mem result ∧
        Events.eval_builtin_arg ge second sp mem target value ∧
        ValuAgree first second numbering.num_next ∧
        (∀ valnum, valnum ∈ params_of_builtin_arg target → valnum < result.num_next) ∧
        (∀ valnum, valnum ∈ params_of_builtin_arg target → 0 < valnum) ∧
        numbering.num_next ≤ result.num_next := by
  induction heval with
  | eval_BA reg =>
      intro first numbering result target hholds hrun
      simp only [valnum_builtin_arg] at hrun
      cases hv : valnum_reg numbering reg with
      | mk result' valnum =>
          simp [hv] at hrun
          rcases hrun with ⟨rfl, rfl⟩
          obtain ⟨second, hresult, hreg, hagree, hbound, hmono⟩ :=
            valnumRegHolds (hpositive reg (by simp [BuiltinArgRegsPositive,
              params_of_builtin_arg, params_of_builtin_arg])) hholds hv
          exact ⟨second, hresult, by simpa [hreg] using
              (Events.eval_builtin_arg.eval_BA («ge» := ge) (e := second) (sp := sp) (m := mem) valnum),
            hagree, (by
              intro candidate hc
              simp [params_of_builtin_arg, params_of_builtin_arg] at hc
              subst candidate
              exact hbound),
            (by
              intro candidate hc
              simp [params_of_builtin_arg, params_of_builtin_arg] at hc
              subst candidate
              exact valnumRegValuePositive hholds.num_holds_wf hv), hmono⟩
  | eval_BA_int n =>
      intro first numbering result target hholds hrun
      simp [valnum_builtin_arg] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨first, hholds, .eval_BA_int n, fun _ _ => rfl,
        by simp [params_of_builtin_arg, params_of_builtin_arg],
        by simp [params_of_builtin_arg, params_of_builtin_arg], Nat.le_refl _⟩
  | eval_BA_long n =>
      intro first numbering result target hholds hrun
      simp [valnum_builtin_arg] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨first, hholds, .eval_BA_long n, fun _ _ => rfl,
        by simp [params_of_builtin_arg, params_of_builtin_arg],
        by simp [params_of_builtin_arg, params_of_builtin_arg], Nat.le_refl _⟩
  | eval_BA_float n =>
      intro first numbering result target hholds hrun
      simp [valnum_builtin_arg] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨first, hholds, .eval_BA_float n, fun _ _ => rfl,
        by simp [params_of_builtin_arg, params_of_builtin_arg],
        by simp [params_of_builtin_arg, params_of_builtin_arg], Nat.le_refl _⟩
  | eval_BA_single n =>
      intro first numbering result target hholds hrun
      simp [valnum_builtin_arg] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨first, hholds, .eval_BA_single n, fun _ _ => rfl,
        by simp [params_of_builtin_arg, params_of_builtin_arg],
        by simp [params_of_builtin_arg, params_of_builtin_arg], Nat.le_refl _⟩
  | eval_BA_loadstack chunk ofs value hload =>
      intro first numbering result target hholds hrun
      simp [valnum_builtin_arg] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨first, hholds, .eval_BA_loadstack chunk ofs value hload,
        fun _ _ => rfl, by simp [params_of_builtin_arg, params_of_builtin_arg],
        by simp [params_of_builtin_arg, params_of_builtin_arg], Nat.le_refl _⟩
  | eval_BA_addrstack ofs =>
      intro first numbering result target hholds hrun
      simp [valnum_builtin_arg] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨first, hholds, .eval_BA_addrstack ofs, fun _ _ => rfl,
        by simp [params_of_builtin_arg, params_of_builtin_arg],
        by simp [params_of_builtin_arg, params_of_builtin_arg], Nat.le_refl _⟩
  | eval_BA_loadglobal chunk id ofs value hload =>
      intro first numbering result target hholds hrun
      simp [valnum_builtin_arg] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨first, hholds, .eval_BA_loadglobal chunk id ofs value hload,
        fun _ _ => rfl, by simp [params_of_builtin_arg, params_of_builtin_arg],
        by simp [params_of_builtin_arg, params_of_builtin_arg], Nat.le_refl _⟩
  | eval_BA_addrglobal id ofs =>
      intro first numbering result target hholds hrun
      simp [valnum_builtin_arg] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨first, hholds, .eval_BA_addrglobal id ofs, fun _ _ => rfl,
        by simp [params_of_builtin_arg, params_of_builtin_arg],
        by simp [params_of_builtin_arg, params_of_builtin_arg], Nat.le_refl _⟩
  | eval_BA_splitlong hi lo vhi vlo _ _ ihhi ihlo =>
      intro first numbering result target hholds hrun
      simp only [valnum_builtin_arg] at hrun
      cases hh : valnum_builtin_arg numbering hi with
      | mk numbering₁ hi' =>
          cases hl : valnum_builtin_arg numbering₁ lo with
          | mk numbering₂ lo' =>
              simp [hh, hl] at hrun
              rcases hrun with ⟨rfl, rfl⟩
              obtain ⟨second, hhld, hevhi, hagree, hhibound, hhipos, hmono⟩ :=
                ihhi (fun r hr => hpositive r (by
                  apply List.mem_append.mpr; exact .inl hr)) hholds hh
              obtain ⟨third, hlld, hevlo, hagree', hlobound, hlopos, hmono'⟩ :=
                ihlo (fun r hr => hpositive r (by
                  apply List.mem_append.mpr; exact .inr hr)) hhld hl
              refine ⟨third, hlld, .eval_BA_splitlong hi' lo' vhi vlo
                (evalBuiltinArgValuAgree hagree' hevhi hhibound) hevlo, ?_, ?_, ?_,
                Nat.le_trans hmono hmono'⟩
              · intro candidate hc
                rw [hagree' candidate (Nat.lt_of_lt_of_le hc hmono)]
                exact hagree candidate hc
              · intro candidate hc
                rcases List.mem_append.mp hc with hc | hc
                · exact Nat.lt_of_lt_of_le (hhibound candidate hc) hmono'
                · exact hlobound candidate hc
              · intro candidate hc
                rcases List.mem_append.mp hc with hc | hc
                · exact hhipos candidate hc
                · exact hlopos candidate hc
  | eval_BA_addptr left right vl vr _ _ ihl ihr =>
      intro first numbering result target hholds hrun
      simp only [valnum_builtin_arg] at hrun
      cases hh : valnum_builtin_arg numbering left with
      | mk numbering₁ left' =>
          cases hl : valnum_builtin_arg numbering₁ right with
          | mk numbering₂ right' =>
              simp [hh, hl] at hrun
              rcases hrun with ⟨rfl, rfl⟩
              obtain ⟨second, hhld, hevl, hagree, hlbound, hlpos, hmono⟩ :=
                ihl (fun r hr => hpositive r (by
                  apply List.mem_append.mpr; exact .inl hr)) hholds hh
              obtain ⟨third, hrld, hevr, hagree', hrbound, hrpos, hmono'⟩ :=
                ihr (fun r hr => hpositive r (by
                  apply List.mem_append.mpr; exact .inr hr)) hhld hl
              refine ⟨third, hrld, .eval_BA_addptr left' right' vl vr
                (evalBuiltinArgValuAgree hagree' hevl hlbound) hevr, ?_, ?_, ?_,
                Nat.le_trans hmono hmono'⟩
              · intro candidate hc
                rw [hagree' candidate (Nat.lt_of_lt_of_le hc hmono)]
                exact hagree candidate hc
              · intro candidate hc
                rcases List.mem_append.mp hc with hc | hc
                · exact Nat.lt_of_lt_of_le (hlbound candidate hc) hmono'
                · exact hrbound candidate hc
              · intro candidate hc
                rcases List.mem_append.mp hc with hc | hc
                · exact hlpos candidate hc
                · exact hrpos candidate hc
theorem valnum_builtin_arg_holds :
    ∀ (ge : RTL.genv) sp rs m a v,
    Events.eval_builtin_arg ge (fun r => rs#r) sp m a v →
    ∀ valu1 n n' a',
    (∀ r, r ∈ params_of_builtin_arg a → 0 < r) →
    numbering_holds valu1 ge sp rs m n →
    valnum_builtin_arg n a = (n', a') →
    ∃ valu2,
       numbering_holds valu2 ge sp rs m n'
    ∧ Events.eval_builtin_arg ge valu2 sp m a' v
    ∧ valu_agree valu1 valu2 n.num_next
    ∧ (∀ vn, vn ∈ params_of_builtin_arg a' → Plt vn n'.num_next)
    ∧ Ple n.num_next n'.num_next := by
  intro ge sp rs m a v hev valu1 n n' a' hpos h1 h2
  obtain ⟨valu2, A, B, C, D, _, F⟩ := valnumBuiltinArgHolds hpos hev h1 h2
  exact ⟨valu2, A, B, C, D, F⟩

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem valnumBuiltinArgsHolds {ge : RTL.genv} {sp : val}
    {regs : RTL.regset} {mem : Mem.mem} {args : List (builtin_arg reg)}
    {values : List val} (hpositive : BuiltinArgsRegsPositive args)
    (heval : Events.eval_builtin_args ge regs.get sp mem args values) :
    ∀ {first : valuation} {numbering result : CSEdomain.numbering}
      {target : List (builtin_arg valnum)},
      numbering_holds first ge sp regs mem numbering →
      valnum_builtin_args numbering args = (result, target) →
      ∃ second,
        numbering_holds second ge sp regs mem result ∧
        Events.eval_builtin_args ge second sp mem target values ∧
        ValuAgree first second numbering.num_next ∧
        (∀ valnum, valnum ∈ params_of_builtin_args target → valnum < result.num_next) ∧
        (∀ valnum, valnum ∈ params_of_builtin_args target → 0 < valnum) ∧
        numbering.num_next ≤ result.num_next := by
  induction heval with
  | list_forall2_nil =>
      intro first numbering result target hholds hrun
      simp [valnum_builtin_args] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨first, hholds, .list_forall2_nil, fun _ _ => rfl,
        by simp [params_of_builtin_args], by simp [params_of_builtin_args], Nat.le_refl _⟩
  | list_forall2_cons arg args value values harg _ ih =>
      intro first numbering result target hholds hrun
      simp only [valnum_builtin_args] at hrun
      cases ha : valnum_builtin_arg numbering arg with
      | mk numbering₁ arg' =>
          cases has : valnum_builtin_args numbering₁ args with
          | mk numbering₂ args' =>
              simp [ha, has] at hrun
              rcases hrun with ⟨rfl, rfl⟩
              obtain ⟨second, hhld, hearg, hagree, habound, hapos, hmono⟩ :=
                valnumBuiltinArgHolds
                  (fun r hr => hpositive r (by
                    change r ∈ (params_of_builtin_arg arg) ++
                      args.foldr (fun item rest => (params_of_builtin_arg item) ++ rest) []
                    exact List.mem_append.mpr (.inl hr))) harg hholds ha
              obtain ⟨third, hthld, heargs, hagree', hasbound, haspos, hmono'⟩ :=
                ih (fun r hr => hpositive r (by
                  change r ∈ (params_of_builtin_arg arg) ++
                    args.foldr (fun item rest => (params_of_builtin_arg item) ++ rest) []
                  exact List.mem_append.mpr (.inr hr))) hhld has
              refine ⟨third, hthld, .list_forall2_cons arg' args' value values
                (evalBuiltinArgValuAgree hagree' hearg habound) heargs, ?_, ?_, ?_,
                Nat.le_trans hmono hmono'⟩
              · intro candidate hc
                rw [hagree' candidate (Nat.lt_of_lt_of_le hc hmono)]
                exact hagree candidate hc
              · intro candidate hc
                rcases List.mem_append.mp hc with hc | hc
                · exact Nat.lt_of_lt_of_le (habound candidate hc) hmono'
                · exact hasbound candidate hc
              · intro candidate hc
                rcases List.mem_append.mp hc with hc | hc
                · exact hapos candidate hc
                · exact haspos candidate hc
theorem valnum_builtin_args_holds :
    ∀ (ge : RTL.genv) sp rs m al vl,
    Events.eval_builtin_args ge (fun r => rs#r) sp m al vl →
    ∀ valu1 n n' al',
    (∀ r, r ∈ params_of_builtin_args al → 0 < r) →
    numbering_holds valu1 ge sp rs m n →
    valnum_builtin_args n al = (n', al') →
    ∃ valu2,
       numbering_holds valu2 ge sp rs m n'
    ∧ Events.eval_builtin_args ge valu2 sp m al' vl
    ∧ valu_agree valu1 valu2 n.num_next
    ∧ (∀ vn, vn ∈ params_of_builtin_args al' → Plt vn n'.num_next)
    ∧ Ple n.num_next n'.num_next := by
  intro ge sp rs m al vl hev valu1 n n' al' hpos h1 h2
  obtain ⟨valu2, A, B, C, D, _, F⟩ := valnumBuiltinArgsHolds hpos hev h1 h2
  exact ⟨valu2, A, B, C, D, F⟩

theorem eval_builtin_args_trivial :
    ∀ (ge : RTL.genv) sp rs m rl,
    Events.eval_builtin_args ge (fun r => rs#r) sp m (rl.map BA) rs##rl := by
  intro ge sp rs m rl
  refine ?_
  induction rl with
  | nil => exact .list_forall2_nil
  | cons reg args ih => exact .list_forall2_cons _ _ _ _ (.eval_BA reg) ih

-- Lean: the previous port's name of `eval_builtin_args_trivial` (implicit arguments).
private theorem evalBuiltinArgsTrivial {ge : Globalenvs.Senv.t} {regs : RTL.regset}
    {sp : val} {mem : Mem.mem} (args : List reg) :
    Events.eval_builtin_args ge regs.get sp mem (args.map .BA) (RTL.regs regs args) := by
  induction args with
  | nil => exact .list_forall2_nil
  | cons reg args ih => exact .list_forall2_cons _ _ _ _ (.eval_BA reg) ih

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem findValnumRhsCharacterization {rhs : rhs} {value : valnum}
    {equations : List equation} (hfind : find_valnum_rhs rhs equations = some value) :
    ∃ rhs', ⟨value, true, rhs'⟩ ∈ equations ∧ rhs_compat rhs rhs' := by
  induction equations with
  | nil => simp [find_valnum_rhs] at hfind
  | cons equation equations ih =>
      rcases equation with ⟨lhs, strict, rhs'⟩
      simp only [find_valnum_rhs] at hfind
      split at hfind
      · rename_i hyes
        have hs : strict = true := by simp_all
        have hcbool : compat_rhs rhs rhs' = true := by simp_all
        have hc := compat_rhs_sound _ _ hcbool
        subst strict
        cases hfind
        exact ⟨rhs', by simp, hc⟩
      · obtain ⟨found, hmem, hcompat⟩ := ih hfind
        exact ⟨found, by simp [hmem], hcompat⟩
theorem find_valnum_rhs_charact :
    ∀ rh v eqs,
      find_valnum_rhs rh eqs = some v →
      ∃ rh', (⟨v, true, rh'⟩ : equation) ∈ eqs ∧ rhs_compat rh rh' :=
  fun _ _ _ h => findValnumRhsCharacterization h

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem findValnumRhs'Characterization {rhs : rhs} {value : valnum}
    {equations : List equation} (hfind : find_valnum_rhs' rhs equations = some value) :
    ∃ strict rhs', ⟨value, strict, rhs'⟩ ∈ equations ∧ rhs_compat rhs rhs' := by
  induction equations with
  | nil => simp [find_valnum_rhs'] at hfind
  | cons equation equations ih =>
      rcases equation with ⟨lhs, strict, rhs'⟩
      simp only [find_valnum_rhs'] at hfind
      split at hfind
      · rename_i hcompat
        cases hfind
        exact ⟨strict, rhs', by simp, compat_rhs_sound _ _ hcompat⟩
      · obtain ⟨foundStrict, found, hmem, hcompat⟩ := ih hfind
        exact ⟨foundStrict, found, by simp [hmem], hcompat⟩
theorem find_valnum_rhs'_charact :
    ∀ rh v eqs,
      find_valnum_rhs' rh eqs = some v →
      ∃ strict rh', (⟨v, strict, rh'⟩ : equation) ∈ eqs ∧ rhs_compat rh rh' :=
  fun _ _ _ h => findValnumRhs'Characterization h

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem findValnumNumCharacterization {value : valnum} {rhs : rhs}
    {equations : List equation} (hfind : find_valnum_num value equations = some rhs) :
    ⟨value, true, rhs⟩ ∈ equations := by
  induction equations with
  | nil => simp [find_valnum_num] at hfind
  | cons equation equations ih =>
      rcases equation with ⟨lhs, strict, rhs'⟩
      simp only [find_valnum_num] at hfind
      split at hfind
      · rename_i hyes
        have hs : strict = true := by simp_all
        have hv : value = lhs := by simpa only [beq_iff_eq] using (show value == lhs from by simp_all)
        subst strict
        cases hfind
        simp [hv]
      · exact by simp [ih hfind]
theorem find_valnum_num_charact :
    ∀ v r eqs, find_valnum_num v eqs = some r → (⟨v, true, r⟩ : equation) ∈ eqs :=
  fun _ _ _ h => findValnumNumCharacterization h

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem regValnumSound {numbering : numbering} {value : valnum} {reg : reg}
    {valuation : valuation} {ge : RTL.genv} {sp : val}
    {regs : RTL.regset} {mem : Mem.mem}
    (hfind : reg_valnum numbering value = some reg)
    (hholds : numbering_holds valuation ge sp regs mem numbering) :
    regs.get reg = valuation value := by
  unfold reg_valnum at hfind
  cases hlist : numbering.num_val.get value with
  | nil => simp [hlist] at hfind
  | cons head tail =>
      simp [hlist] at hfind
      subst head
      apply hholds.num_holds_reg reg value
      exact hholds.num_holds_wf.wf_num_val reg value (by simp [hlist])
theorem reg_valnum_sound :
    ∀ n v r valu ge sp rs m,
    reg_valnum n v = some r →
    numbering_holds valu ge sp rs m n →
    rs#r = valu v :=
  fun _ _ _ _ _ _ _ _ h1 h2 => regValnumSound h1 h2

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem regsValnumsSound {numbering : numbering} {valuation : valuation}
    {ge : RTL.genv} {sp : val} {regs : RTL.regset} {mem : Mem.mem}
    (hholds : numbering_holds valuation ge sp regs mem numbering) :
    ∀ {values result}, regs_valnums numbering values = some result →
      RTL.regs regs result = values.map valuation := by
  intro values
  induction values with
  | nil => intro result h; simp [regs_valnums] at h; subst result; rfl
  | cons value values ih =>
      intro result h
      simp only [regs_valnums] at h
      cases hr : reg_valnum numbering value with
      | none => simp [hr] at h
      | some reg =>
          cases hrs : regs_valnums numbering values with
          | none => simp [hr, hrs] at h
          | some result' =>
              simp [hr, hrs] at h
              subst result
              simp only [RTL.regs, List.map_cons]
              rw [regValnumSound hr hholds]
              exact congrArg (List.cons (valuation value)) (ih hrs)
theorem regs_valnums_sound :
    ∀ n valu ge sp rs m,
    numbering_holds valu ge sp rs m n →
    ∀ vl rl,
    regs_valnums n vl = some rl →
    rs##rl = vl.map valu :=
  fun _ _ _ _ _ _ h _ _ h' => regsValnumsSound h h'

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem findRhsSound {numbering : numbering} {rhs : rhs} {reg : reg}
    {valuation : valuation} {ge : RTL.genv} {sp : val}
    {regs : RTL.regset} {mem : Mem.mem}
    (hfind : find_rhs numbering rhs = some reg)
    (hholds : numbering_holds valuation ge sp regs mem numbering) :
    ∃ value, rhs_eval_to valuation ge sp mem rhs value ∧
      Val.lessdef value (regs.get reg) := by
  unfold find_rhs at hfind
  cases hv : find_valnum_rhs' rhs numbering.num_eqs with
  | none => simp [hv] at hfind
  | some value =>
      simp [hv] at hfind
      obtain ⟨strict, rhs', hmem, hcompat⟩ := findValnumRhs'Characterization hv
      have hreg := regValnumSound hfind hholds
      have heq := hholds.num_holds_eq ⟨value, strict, rhs'⟩ hmem
      cases heq with
      | eq_holds_strict heval _ =>
          exact ⟨valuation value, rhs_eval_to_compat _ _ _ _ _ _ _ heval (rhs_compat_sym _ _ hcompat), by rw [hreg]; exact .lessdef_refl _⟩
      | eq_holds_lessdef heval hless _ =>
          exact ⟨_, rhs_eval_to_compat _ _ _ _ _ _ _ heval (rhs_compat_sym _ _ hcompat), by simpa [hreg] using hless⟩
theorem find_rhs_sound :
    ∀ n rh r valu ge sp rs m,
    find_rhs n rh = some r →
    numbering_holds valu ge sp rs m n →
    ∃ v, rhs_eval_to valu ge sp m rh v ∧ Val.lessdef v (rs#r) := by
  intro _ _ _ _ _ _ _ _ h1 h2
  obtain ⟨v, A, B⟩ := findRhsSound h1 h2
  exact ⟨v, A, B⟩

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem findValnumNumSound {numbering : numbering} {value : valnum} {rhs : rhs}
    {valuation : valuation} {ge : RTL.genv} {sp : val}
    {regs : RTL.regset} {mem : Mem.mem}
    (hfind : find_valnum_num value numbering.num_eqs = some rhs)
    (hholds : numbering_holds valuation ge sp regs mem numbering) :
    rhs_eval_to valuation ge sp mem rhs (valuation value) := by
  have hmem := findValnumNumCharacterization hfind
  cases hholds.num_holds_eq ⟨value, true, rhs⟩ hmem with
  | eq_holds_strict heval _ => exact heval
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem forgetRegCharacterization {numbering : numbering}
    {removed reg : reg} {value : valnum}
    (hwf : wf_numbering numbering)
    (hmem : reg ∈ (forget_reg numbering removed).get value) :
    reg ≠ removed ∧ reg ∈ numbering.num_val.get value := by
  unfold forget_reg at hmem
  cases hget : numbering.num_reg.get removed with
  | none =>
      simp [hget] at hmem
      refine ⟨?_, hmem⟩
      intro heq
      subst reg
      have hbad := hwf.wf_num_val removed value hmem
      rw [hget] at hbad
      contradiction
  | some old =>
      simp only [hget] at hmem
      by_cases heq : value = old
      · subst old
        rw [pmapGetSetSame (hwf.regsPositive removed value hget)] at hmem
        simp only [List.mem_filter, bne_iff_ne] at hmem
        exact ⟨hmem.2, hmem.1⟩
      · rw [pmapGetSetOther heq] at hmem
        refine ⟨?_, hmem⟩
        intro hre
        subst reg
        have hbad := hwf.wf_num_val removed value hmem
        rw [hget] at hbad
        exact heq (Option.some.inj hbad).symm
theorem forget_reg_charact :
    ∀ n rd r v,
    wf_numbering n →
    r ∈ PMap.get v (forget_reg n rd) → r ≠ rd ∧ r ∈ PMap.get v n.num_val :=
  fun _ _ _ _ h1 h2 => forgetRegCharacterization h1 h2

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem updateRegCharacterization {numbering : numbering}
    {dst reg : reg} {dstValue value : valnum}
    (hdst : 0 < dst) (hwf : wf_numbering numbering)
    (hdstValue : 0 < dstValue)
    (hmem : reg ∈ (update_reg numbering dst dstValue).get value) :
    (numbering.num_reg.set dst dstValue).get reg = some value := by
  unfold update_reg at hmem
  dsimp only at hmem
  by_cases heq : value = dstValue
  · subst value
    rw [pmapGetSetSame hdstValue] at hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact Maps.PTree.gss _ hdst _ _
    · obtain ⟨hne, hold⟩ := forgetRegCharacterization hwf hmem
      rw [Maps.PTree.gso _ _ _ _ hne]
      exact hwf.wf_num_val reg dstValue hold
  · rw [pmapGetSetOther heq] at hmem
    obtain ⟨hne, hold⟩ := forgetRegCharacterization hwf hmem
    rw [Maps.PTree.gso _ _ _ _ hne]
    exact hwf.wf_num_val reg value hold
-- Lean: `0 < rd` and `0 < vd` (P3): `PTree.set 0` and `PMap.set 0` are no-ops in the port.
theorem update_reg_charact :
    ∀ n rd vd r v,
    0 < rd → 0 < vd →
    wf_numbering n →
    r ∈ PMap.get v (update_reg n rd vd) →
    PTree.get r (PTree.set rd vd n.num_reg) = some v :=
  fun _ _ _ _ _ hrd hvd h1 h2 => updateRegCharacterization hrd h1 hvd h2

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem rhsEvalToUnique {valuation : valuation} {ge : RTL.genv}
    {sp : val} {mem : Mem.mem} {rhs : rhs} {first second : val}
    (hfirst : rhs_eval_to valuation ge sp mem rhs first)
    (hsecond : rhs_eval_to valuation ge sp mem rhs second) : first = second := by
  induction hfirst generalizing second with
  | op_eval_to hop =>
      cases hsecond with
      | op_eval_to hop' => exact Option.some.inj (hop.symm.trans hop')
  | load_eval_to haddr hload =>
      cases hsecond with
      | load_eval_to haddr' hload' =>
          have ha := Option.some.inj (haddr.symm.trans haddr')
          cases ha
          exact Option.some.inj (hload.symm.trans hload')
  | builtin_eval_to hargs hsem =>
      cases hsecond with
      | builtin_eval_to hargs' hsem' =>
          have hv := Events.eval_builtin_args_determ _ _ hargs _ hargs'
          cases hv
          exact Option.some.inj (hsem.symm.trans hsem')
theorem rhs_eval_to_inj :
    ∀ valu ge sp m rh v1 v2,
    rhs_eval_to valu ge sp m rh v1 → rhs_eval_to valu ge sp m rh v2 → v1 = v2 :=
  fun _ _ _ _ _ _ _ h1 h2 => rhsEvalToUnique h1 h2

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem addRhsHolds {first : valuation} {ge : RTL.genv} {sp : val}
    {regs regs' : RTL.regset} {mem : Mem.mem} {numbering : numbering}
    {dst : reg} {rhs : rhs}
    (hdst : 0 < dst)
    (hholds : numbering_holds first ge sp regs mem numbering)
    (hvalid : rhs_valid first ge sp rhs)
    (heval : rhs_eval_to first ge sp mem rhs (regs'.get dst))
    (hwf : wf_rhs numbering.num_next rhs)
    (hwfPositive : ∀ value, value ∈ valnums_rhs rhs → 0 < value)
    (hregs : ∀ reg, reg ≠ dst → regs'.get reg = regs.get reg) :
    ∃ second, numbering_holds second ge sp regs' mem (add_rhs numbering dst rhs) := by
  unfold add_rhs
  cases hfind : find_valnum_rhs rhs numbering.num_eqs with
  | some value =>
      simp only [hfind]
      obtain ⟨rhs', hmember, hcompat⟩ := findValnumRhsCharacterization hfind
      have hequation := hholds.num_holds_eq ⟨value, true, rhs'⟩ hmember
      cases hequation with
      | eq_holds_strict hknown hknownValid =>
          have hdstValue : regs'.get dst = first value :=
            rhsEvalToUnique heval (rhs_eval_to_compat _ _ _ _ _ _ _ hknown (rhs_compat_sym _ _ hcompat))
          refine ⟨first, ?_⟩
          refine ⟨?_, (fun equation hmem =>
            (hholds.num_holds_eq equation hmem)), ?_⟩
          · refine ⟨hholds.num_holds_wf.nextPositive, hholds.num_holds_wf.wf_num_eqs,
              hholds.num_holds_wf.equationsPositive, ?_, ?_, ?_⟩
            · intro reg mapped hget
              by_cases heq : reg = dst
              · subst reg
                rw [Maps.PTree.gss _ hdst _ _] at hget
                cases hget
                exact hholds.num_holds_wf.wf_num_eqs _ hmember |>.1
              · rw [Maps.PTree.gso _ _ _ _ heq] at hget
                exact hholds.num_holds_wf.wf_num_reg reg mapped hget
            · intro reg mapped hget
              by_cases heq : reg = dst
              · subst reg
                rw [Maps.PTree.gss _ hdst _ _] at hget
                cases hget
                exact (hholds.num_holds_wf.equationsPositive _ hmember).1
              · rw [Maps.PTree.gso _ _ _ _ heq] at hget
                exact hholds.num_holds_wf.regsPositive reg mapped hget
            · intro reg mapped hmem
              exact updateRegCharacterization hdst hholds.num_holds_wf
                (hholds.num_holds_wf.equationsPositive _ hmember).1 hmem
          · intro reg mapped hget
            by_cases heq : reg = dst
            · subst reg
              rw [Maps.PTree.gss _ hdst _ _] at hget
              cases hget
              exact hdstValue
            · rw [Maps.PTree.gso _ _ _ _ heq] at hget
              rw [hregs reg heq]
              exact hholds.num_holds_reg reg mapped hget
  | none =>
      simp only [hfind]
      let second : valuation := fun value =>
        if value = numbering.num_next then regs'.get dst else first value
      have hagree : ValuAgree first second numbering.num_next := by
        intro value hlt
        simp [second, Nat.ne_of_lt hlt]
      refine ⟨second, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨Nat.succ_pos _, ?_, ?_, ?_, ?_, ?_⟩
        · intro equation hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact ⟨Nat.lt_succ_self _, fun value hv =>
                Nat.lt.step (hwf value hv)⟩
          · exact wfEquationMono (hholds.num_holds_wf.wf_num_eqs equation hmem) (Nat.le_succ _)
        · intro equation hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact ⟨hholds.num_holds_wf.nextPositive, hwfPositive⟩
          · exact hholds.num_holds_wf.equationsPositive equation hmem
        · intro reg mapped hget
          change (numbering.num_reg.set dst numbering.num_next).get reg = some mapped at hget
          by_cases heq : reg = dst
          · subst reg
            rw [Maps.PTree.gss _ hdst _ _] at hget
            cases hget
            exact Nat.lt_succ_self _
          · rw [Maps.PTree.gso _ _ _ _ heq] at hget
            change mapped < numbering.num_next + 1
            exact Nat.lt.step (hholds.num_holds_wf.wf_num_reg reg mapped hget)
        · intro reg mapped hget
          change (numbering.num_reg.set dst numbering.num_next).get reg = some mapped at hget
          by_cases heq : reg = dst
          · subst reg
            rw [Maps.PTree.gss _ hdst _ _] at hget
            cases hget
            exact hholds.num_holds_wf.nextPositive
          · rw [Maps.PTree.gso _ _ _ _ heq] at hget
            exact hholds.num_holds_wf.regsPositive reg mapped hget
        · intro reg mapped hmem
          change reg ∈ (update_reg numbering dst numbering.num_next).get mapped at hmem
          exact updateRegCharacterization hdst hholds.num_holds_wf hholds.num_holds_wf.nextPositive hmem
      · intro equation hmem
        change equation ∈
          (⟨numbering.num_next, true, rhs⟩ :: numbering.num_eqs) at hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact .eq_holds_strict
            (by simpa [second] using rhsEvalToValuAgree hagree heval hwf)
            (rhsValidValuAgree hagree hvalid hwf)
        · exact (equationHoldsValuAgree hagree
            (hholds.num_holds_eq equation hmem)
            (hholds.num_holds_wf.wf_num_eqs equation hmem))
      · intro reg mapped hget
        change (numbering.num_reg.set dst numbering.num_next).get reg = some mapped at hget
        by_cases heq : reg = dst
        · subst reg
          rw [Maps.PTree.gss _ hdst _ _] at hget
          cases hget
          simp [second]
        · rw [Maps.PTree.gso _ _ _ _ heq] at hget
          rw [hregs reg heq, hagree mapped (hholds.num_holds_wf.wf_num_reg reg mapped hget)]
          exact hholds.num_holds_reg reg mapped hget
theorem add_rhs_holds :
    ∀ valu1 ge sp rs m n rd rh rs',
    0 < rd → (∀ v, v ∈ valnums_rhs rh → 0 < v) →
    numbering_holds valu1 ge sp rs m n →
    rhs_valid valu1 ge sp rh →
    rhs_eval_to valu1 ge sp m rh (rs'#rd) →
    wf_rhs n.num_next rh →
    (∀ r, r ≠ rd → rs'#r = rs#r) →
    ∃ valu2, numbering_holds valu2 ge sp rs' m (add_rhs n rd rh) :=
  fun _ _ _ _ _ _ _ _ _ hrd hpos h1 h2 h3 h4 h5 => addRhsHolds hrd h1 h2 h3 h4 hpos h5

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem addOpHolds {first : valuation} {ge : RTL.genv} {sp : val}
    {regs : RTL.regset} {mem : Mem.mem} {numbering : numbering}
    {dst : reg} {op : operation} {args : List reg} {value : val}
    (hdst : 0 < dst) (hargs : RegsPositive args)
    (hholds : numbering_holds first ge sp regs mem numbering)
    (heval : eval_operation ge sp op (RTL.regs regs args) mem = some value) :
    ∃ second, numbering_holds second ge sp (regs.set dst value) mem
      (add_op numbering dst op args) := by
  unfold add_op
  cases hmove : is_move_operation op args with
  | some src =>
      obtain ⟨rfl, rfl⟩ := is_move_operation_correct _ _ _ hmove
      simp only [RTL.regs, eval_operation] at heval
      cases heval
      cases hv : valnum_reg numbering src with
      | mk result sourceValue =>
          simp only [hmove, hv]
          obtain ⟨second, hresult, hsource, hagree, hvalueBound, hmono⟩ :=
            valnumRegHolds (hargs src (by simp)) hholds hv
          have hsourcePositive : 0 < sourceValue :=
            valnumRegValuePositive hholds.num_holds_wf hv
          refine ⟨second, ?_⟩
          refine ⟨?_, (fun equation hmem =>
            (hresult.num_holds_eq equation hmem)), ?_⟩
          · refine ⟨hresult.num_holds_wf.nextPositive, hresult.num_holds_wf.wf_num_eqs,
              hresult.num_holds_wf.equationsPositive, ?_, ?_, ?_⟩
            · intro reg mapped hget
              by_cases heq : reg = dst
              · subst reg
                rw [Maps.PTree.gss _ hdst _ _] at hget
                cases hget
                exact hvalueBound
              · rw [Maps.PTree.gso _ _ _ _ heq] at hget
                exact hresult.num_holds_wf.wf_num_reg reg mapped hget
            · intro reg mapped hget
              by_cases heq : reg = dst
              · subst reg
                rw [Maps.PTree.gss _ hdst _ _] at hget
                cases hget
                exact hsourcePositive
              · rw [Maps.PTree.gso _ _ _ _ heq] at hget
                exact hresult.num_holds_wf.regsPositive reg mapped hget
            · intro reg mapped hmem
              exact updateRegCharacterization hdst hresult.num_holds_wf
                hsourcePositive hmem
          · intro reg mapped hget
            by_cases heq : reg = dst
            · subst reg
              rw [Maps.PTree.gss _ hdst _ _] at hget
              cases hget
              rw [pmapGetSetSame hdst]
              exact hsource
            · rw [Maps.PTree.gso _ _ _ _ heq] at hget
              rw [pmapGetSetOther heq]
              exact hresult.num_holds_reg reg mapped hget
  | none =>
      cases hv : valnum_regs numbering args with
      | mk result values =>
          simp only [hmove, hv]
          obtain ⟨second, hresult, hvalues, hagree, hvaluesBound, hmono⟩ :=
            valnumRegsHolds hargs hholds hv
          apply addRhsHolds hdst hresult
          · exact .op_valid sp op values
          · exact .op_eval_to (by
              rw [pmapGetSetSame hdst]
              simpa [hvalues] using heval)
          · intro candidate hmem
            exact hvaluesBound candidate hmem
          · intro candidate hmem
            exact valnumRegsValuesPositive hargs hholds.num_holds_wf hv candidate hmem
          · intro reg hne
            exact pmapGetSetOther hne value regs
theorem add_op_holds :
    ∀ valu1 ge sp rs m n op (args : List reg) v dst,
    0 < dst → (∀ r, r ∈ args → 0 < r) →
    numbering_holds valu1 ge sp rs m n →
    eval_operation ge sp op rs##args m = some v →
    ∃ valu2, numbering_holds valu2 ge sp (rs#dst <- v) m (add_op n dst op args) :=
  fun _ _ _ _ _ _ _ _ _ _ hdst hargs h1 h2 => addOpHolds hdst hargs h1 h2

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem addLoadHolds {first : valuation} {ge : RTL.genv}
    {stack b : block} {ofs : Ptrofs} {regs : RTL.regset} {mem : Mem.mem}
    {numbering : numbering} {dst : reg} {chunk : memory_chunk}
    {addr : addressing} {args : List reg} {region : aptr} {value : val}
    {bc : block_classification}
    (hdst : 0 < dst) (hargs : RegsPositive args)
    (hholds : numbering_holds first ge (.Vptr stack Ptrofs.zero) regs mem numbering)
    (haddr : eval_addressing ge (.Vptr stack Ptrofs.zero) addr (RTL.regs regs args) =
      some (.Vptr b ofs))
    (hload : Mem.loadv chunk mem (.Vptr b ofs) = some value)
    (hmatch : pmatch bc b ofs region) (hgenv : CSEdomain.GenvMatch bc ge)
    (hstack : bc stack = .BCstack) :
    ∃ second, numbering_holds second ge (.Vptr stack Ptrofs.zero)
      (regs.set dst value) mem (add_load numbering dst chunk addr args region) := by
  unfold add_load
  cases hv : valnum_regs numbering args with
  | mk result values =>
      simp only [hv]
      obtain ⟨second, hresult, hvalues, hagree, hvaluesBound, hmono⟩ :=
        valnumRegsHolds hargs hholds hv
      apply addRhsHolds hdst hresult
      · exact .load_valid (by simpa [hvalues] using haddr) hmatch hgenv hstack
      · apply rhs_eval_to.load_eval_to (a := .Vptr b ofs)
        · simpa [hvalues] using haddr
        · rw [pmapGetSetSame hdst]
          exact hload
      · exact hvaluesBound
      · exact valnumRegsValuesPositive hargs hholds.num_holds_wf hv
      · intro reg hne
        exact pmapGetSetOther hne value regs
theorem add_load_holds :
    ∀ valu1 ge sp rs m n addr (args : List reg) ap b ofs chunk v dst bc,
    0 < dst → (∀ r, r ∈ args → 0 < r) →
    numbering_holds valu1 ge (.Vptr sp Ptrofs.zero) rs m n →
    eval_addressing ge (.Vptr sp Ptrofs.zero) addr rs##args = some (.Vptr b ofs) →
    Mem.loadv chunk m (.Vptr b ofs) = some v →
    pmatch bc b ofs ap → genv_match bc ge → bc sp = .BCstack →
    ∃ valu2, numbering_holds valu2 ge (.Vptr sp Ptrofs.zero) (rs#dst <- v) m
      (add_load n dst chunk addr args ap) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdst hargs h1 h2 h3 h4 h5 h6 =>
    addLoadHolds hdst hargs h1 h2 h3 h4 h5 h6

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem killEqsCharacterization {predicate : rhs → Bool}
    {equation : equation} {equations : List CSEdomain.equation}
    (hmem : equation ∈ kill_eqs predicate equations) :
    predicate equation.r = false ∧ equation ∈ equations := by
  induction equations with
  | nil => simp [kill_eqs] at hmem
  | cons head tail ih =>
      simp only [kill_eqs] at hmem
      split at hmem
      · obtain ⟨hfalse, htail⟩ := ih hmem
        exact ⟨hfalse, by simp [htail]⟩
      · rename_i hkeep
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact ⟨by simpa using hkeep, by simp⟩
        · obtain ⟨hfalse, htail⟩ := ih hmem
          exact ⟨hfalse, by simp [htail]⟩
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem killEquationsHolds {valuation : valuation} {ge : RTL.genv}
    {sp : val} {regs : RTL.regset} {mem mem' : Mem.mem} {numbering : numbering}
    {predicate : rhs → Bool}
    (hholds : numbering_holds valuation ge sp regs mem numbering)
    (hpreserve : ∀ rhs value, predicate rhs = false →
      rhs_valid valuation ge sp rhs →
      rhs_eval_to valuation ge sp mem rhs value →
      rhs_eval_to valuation ge sp mem' rhs value) :
    numbering_holds valuation ge sp regs mem' (kill_equations predicate numbering) := by
  refine ⟨?_, ?_, hholds.num_holds_reg⟩
  · refine ⟨hholds.num_holds_wf.nextPositive, ?_, ?_, hholds.num_holds_wf.wf_num_reg,
      hholds.num_holds_wf.regsPositive, hholds.num_holds_wf.wf_num_val⟩
    · intro equation hmem
      exact hholds.num_holds_wf.wf_num_eqs equation (killEqsCharacterization hmem).2
    · intro equation hmem
      exact hholds.num_holds_wf.equationsPositive equation (killEqsCharacterization hmem).2
  · intro equation hmem
    obtain ⟨hfalse, hold⟩ := killEqsCharacterization hmem
    cases hholds.num_holds_eq equation hold with
    | eq_holds_strict heval hvalid => exact .eq_holds_strict (hpreserve _ _ hfalse hvalid heval) hvalid
    | eq_holds_lessdef heval hless hvalid =>
        exact .eq_holds_lessdef (hpreserve _ _ hfalse hvalid heval) hless hvalid
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem killCheapComputationsHolds {valuation : valuation} {ge : RTL.genv}
    {sp : val} {regs : RTL.regset} {mem : Mem.mem} {numbering : numbering}
    (hholds : numbering_holds valuation ge sp regs mem numbering) :
    numbering_holds valuation ge sp regs mem (kill_cheap_computations numbering) := by
  apply killEquationsHolds hholds
  intro rhs value _ _ heval
  exact heval
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem killAllLoadsHolds {valuation : valuation} {ge : RTL.genv}
    {sp : val} {regs : RTL.regset} {mem mem' : Mem.mem} {numbering : numbering}
    (hholds : numbering_holds valuation ge sp regs mem numbering) :
    numbering_holds valuation ge sp regs mem' (kill_all_loads numbering) := by
  apply killEquationsHolds hholds
  intro rhs value hkeep _ heval
  cases heval with
  | op_eval_to hop =>
      apply rhs_eval_to.op_eval_to
      rw [op_depends_on_memory_correct ge sp _ _ mem mem' (by
        simpa [filter_loads] using hkeep)] at hop
      exact hop
  | load_eval_to => simp [filter_loads] at hkeep
  | builtin_eval_to hargs hsem =>
      exact .builtin_eval_to
        (Events.builtin_args_depends_on_memory_correct _ _ _ _ _ _ _ _ hargs (by simpa [filter_loads] using hkeep))
        hsem
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem addBuiltinHolds {first : valuation} {ge : RTL.genv} {sp : val}
    {regs : RTL.regset} {mem : Mem.mem} {numbering : numbering}
    {fn : Builtins.builtin_function} {args : List (builtin_arg reg)}
    {result : builtin_res reg} {argValues : List val} {value : val}
    (hargsPositive : BuiltinArgsRegsPositive args)
    (hresultPositive : ∀ reg, reg ∈ params_of_builtin_res result → 0 < reg)
    (hholds : numbering_holds first ge sp regs mem numbering)
    (hargs : Events.eval_builtin_args ge regs.get sp mem args argValues)
    (hsem : Builtins.builtin_function_sem fn argValues = some value) :
    ∃ second, numbering_holds second ge sp (regmap_setres result value regs) mem
      (add_builtin numbering result fn args) := by
  cases result with
  | BR_none =>
      simp [add_builtin, regmap_setres]
      exact ⟨first, hholds⟩
  | BR_splitlong hi lo =>
      simp [add_builtin, regmap_setres]
      exact ⟨first, hholds⟩
  | BR dst =>
      simp only [add_builtin, regmap_setres]
      cases ha : valnum_builtin_args numbering args with
      | mk result args' =>
          simp only [ha]
          obtain ⟨second, hresult, hargs', hagree, hbound, hpositive, hmono⟩ :=
            valnumBuiltinArgsHolds hargsPositive hargs hholds ha
          apply addRhsHolds
            (hresultPositive dst (by simp [params_of_builtin_res, params_of_builtin_res])) hresult
          · exact .builtin_valid sp fn args'
          · apply rhs_eval_to.builtin_eval_to hargs'
            rw [pmapGetSetSame
              (hresultPositive dst (by simp [params_of_builtin_res, params_of_builtin_res]))]
            exact hsem
          · exact hbound
          · exact hpositive
          · intro reg hne
            exact pmapGetSetOther hne value regs
theorem add_builtin_holds :
    ∀ valu1 ge sp rs m n bf args res vargs vres,
    (∀ r, r ∈ params_of_builtin_args args → 0 < r) → (∀ r, r ∈ params_of_builtin_res res → 0 < r) →
    numbering_holds valu1 ge sp rs m n →
    Events.eval_builtin_args ge (fun r => rs#r) sp m args vargs →
    Builtins.builtin_function_sem bf vargs = some vres →
    ∃ valu2, numbering_holds valu2 ge sp (regmap_setres res vres rs) m (add_builtin n res bf args) :=
  fun _ _ _ _ _ _ _ _ _ _ _ hargs hres h1 h2 h3 =>
    addBuiltinHolds hargs hres h1 h2 h3

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem setUnknownHolds {valuation : valuation} {ge : RTL.genv}
    {sp : val} {regs : RTL.regset} {mem : Mem.mem} {numbering : numbering}
    {reg : reg} {value : val}
    (hholds : numbering_holds valuation ge sp regs mem numbering) :
    numbering_holds valuation ge sp (regs.set reg value) mem
      (set_unknown numbering reg) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hholds.num_holds_wf.nextPositive, hholds.num_holds_wf.wf_num_eqs,
      hholds.num_holds_wf.equationsPositive, ?_, ?_, ?_⟩
    · intro other mapped hget
      change PTree.get other (numbering.num_reg.remove reg) = some mapped at hget
      by_cases heq : other = reg
      · subst other
        rw [Maps.PTree.grs] at hget
        contradiction
      · rw [Maps.PTree.gro _ _ _ heq] at hget
        exact hholds.num_holds_wf.wf_num_reg other mapped hget
    · intro other mapped hget
      change PTree.get other (numbering.num_reg.remove reg) = some mapped at hget
      by_cases heq : other = reg
      · subst other
        rw [Maps.PTree.grs] at hget
        contradiction
      · rw [Maps.PTree.gro _ _ _ heq] at hget
        exact hholds.num_holds_wf.regsPositive other mapped hget
    · intro other mapped hmem
      change other ∈ (forget_reg numbering reg).get mapped at hmem
      obtain ⟨hne, hold⟩ := forgetRegCharacterization hholds.num_holds_wf hmem
      change PTree.get other (numbering.num_reg.remove reg) = some mapped
      rw [Maps.PTree.gro _ _ _ hne]
      exact hholds.num_holds_wf.wf_num_val other mapped hold
  · intro equation hmem
    exact (hholds.num_holds_eq equation hmem)
  · intro other mapped hget
    change PTree.get other (numbering.num_reg.remove reg) = some mapped at hget
    by_cases heq : other = reg
    · subst other
      rw [Maps.PTree.grs] at hget
      contradiction
    · rw [Maps.PTree.gro _ _ _ heq] at hget
      rw [pmapGetSetOther heq]
      exact hholds.num_holds_reg other mapped hget
theorem set_unknown_holds :
    ∀ valu ge sp rs m n r v,
    numbering_holds valu ge sp rs m n →
    numbering_holds valu ge sp (rs#r <- v) m (set_unknown n r) :=
  fun _ _ _ _ _ _ _ _ h => setUnknownHolds h

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem setResUnknownHolds {valuation : valuation} {ge : RTL.genv}
    {sp : val} {regs : RTL.regset} {mem : Mem.mem} {numbering : numbering}
    {result : builtin_res reg} {value : val}
    (hholds : numbering_holds valuation ge sp regs mem numbering) :
    numbering_holds valuation ge sp (regmap_setres result value regs) mem
      (set_res_unknown numbering result) := by
  cases result <;> simp [set_res_unknown, regmap_setres]
  case BR reg => exact setUnknownHolds hholds
  all_goals exact hholds
theorem set_res_unknown_holds :
    ∀ valu ge sp rs m n r v,
    numbering_holds valu ge sp rs m n →
    numbering_holds valu ge sp (regmap_setres r v rs) m (set_res_unknown n r) :=
  fun _ _ _ _ _ _ _ _ h => setResUnknownHolds h

theorem kill_eqs_charact :
    ∀ pred l strict r eqs,
    (⟨l, strict, r⟩ : equation) ∈ kill_eqs pred eqs →
    pred r = false ∧ (⟨l, strict, r⟩ : equation) ∈ eqs :=
  fun _ _ _ _ _ h => killEqsCharacterization h

theorem kill_equations_hold :
    ∀ valu ge sp rs m n pred m',
    numbering_holds valu ge sp rs m n →
    (∀ r v,
        pred r = false →
        rhs_valid valu ge sp r →
        rhs_eval_to valu ge sp m r v →
        rhs_eval_to valu ge sp m' r v) →
    numbering_holds valu ge sp rs m' (kill_equations pred n) :=
  fun _ _ _ _ _ _ _ _ h1 h2 => killEquationsHolds h1 h2

theorem kill_all_loads_hold :
    ∀ valu ge sp rs m n m',
    numbering_holds valu ge sp rs m n →
    numbering_holds valu ge sp rs m' (kill_all_loads n) :=
  fun _ _ _ _ _ _ _ h => killAllLoadsHolds h

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem killLoadsAfterStoreHoldsOf {valuation : valuation} {ge : RTL.genv}
    {stack storeBlock : block} {storeOfs : Ptrofs} {regs : RTL.regset}
    {mem mem' : Mem.mem} {numbering : numbering} {chunk : memory_chunk}
    {addr : addressing} {args : List reg} {approx : VA.t} {stored : val}
    (hholds : numbering_holds valuation ge (.Vptr stack Ptrofs.zero) regs mem numbering)
    (hstore : Mem.storev chunk mem (.Vptr storeBlock storeOfs) stored = some mem')
    (hseparate : ∀ {loadBc : block_classification}
      {loadBlock : block} {loadOfs : Ptrofs}
      {loadRegion : aptr} {loadChunk : memory_chunk},
      CSEdomain.GenvMatch loadBc ge → loadBc stack = .BCstack →
      pmatch loadBc loadBlock loadOfs loadRegion →
      pdisjoint loadRegion (Memdata.size_chunk loadChunk)
        (ValueAnalysis.aaddressing approx addr args) (Memdata.size_chunk chunk) = true →
      loadBlock ≠ storeBlock ∨
        Ptrofs.unsigned loadOfs + (Memdata.size_chunk loadChunk) ≤ Ptrofs.unsigned storeOfs ∨
        Ptrofs.unsigned storeOfs + (Memdata.size_chunk chunk) ≤ Ptrofs.unsigned loadOfs) :
    numbering_holds valuation ge (.Vptr stack Ptrofs.zero) regs mem'
      (kill_loads_after_store approx numbering chunk addr args) := by
  apply killEquationsHolds hholds
  intro rhs value hkeep hvalid heval
  cases rhs with
  | Op operation values =>
    cases heval with
    | op_eval_to hop =>
      apply rhs_eval_to.op_eval_to
      rw [op_depends_on_memory_correct ge (.Vptr stack Ptrofs.zero)
        _ _ mem mem' (by simpa [filter_after_store] using hkeep)] at hop
      exact hop
  | Load loadChunk loadAddr loadArgs loadRegion =>
    cases heval with
    | load_eval_to haddr hload =>
      cases hvalid with
      | load_valid haddrValid hmatch hgenv hstack =>
          have haddress := Option.some.inj (haddr.symm.trans haddrValid)
          cases haddress
          have hpdisjoint : pdisjoint loadRegion (Memdata.size_chunk loadChunk)
              (ValueAnalysis.aaddressing approx addr args) (Memdata.size_chunk chunk) = true := by
            simpa [filter_after_store] using hkeep
          apply rhs_eval_to.load_eval_to haddr
          exact (Mem.load_store_other hstore _ _ _ (hseparate hgenv hstack hmatch hpdisjoint)).trans
            hload
  | Builtin fn builtinArgs =>
    cases heval with
    | builtin_eval_to hargs hsem =>
      exact .builtin_eval_to
        (Events.builtin_args_depends_on_memory_correct _ _ _ _ _ _ _ _ hargs (by simpa [filter_after_store] using hkeep))
        hsem
-- Lean: `aaddressing` is sound for a register environment that matches `ae` (Rocq:
-- `match_aptr_of_aval` and `eval_static_addressing_sound`, inline in the proofs below).
private theorem aaddressing_ematch_sound {bc : block_classification} {ge : RTL.genv}
    {regs : RTL.regset} {ae : aenv} {am : amem} {stackBlock b : block}
    {addr : addressing} {args : List reg} {ofs : Ptrofs}
    (henv : ematch bc regs ae)
    (hgenv : genv_match bc ge) (hstack : bc stackBlock = .BCstack)
    (heval : eval_addressing ge (.Vptr stackBlock Ptrofs.zero) addr (RTL.regs regs args) =
      some (.Vptr b ofs)) :
    pmatch bc b ofs (ValueAnalysis.aaddressing (.State ae am) addr args) := by
  apply match_aptr_of_aval
  refine ValueAOp.eval_static_addressing_sound hgenv hstack addr
    (RTL.regs regs args) (.Vptr b ofs) (ValueAnalysis.aregs ae args) heval
    (ValueAnalysis.aregs_sound _ _ _ args henv)
theorem kill_loads_after_store_holds :
    ∀ valu ge sp rs m n addr args a chunk v m' bc approx ae am,
    numbering_holds valu ge (.Vptr sp Ptrofs.zero) rs m n →
    eval_addressing ge (.Vptr sp Ptrofs.zero) addr rs##args = some a →
    Mem.storev chunk m a v = some m' →
    genv_match bc ge →
    bc sp = .BCstack →
    ematch bc rs ae →
    approx = VA.t'.State ae am →
    numbering_holds valu ge (.Vptr sp Ptrofs.zero) rs m'
                             (kill_loads_after_store approx n chunk addr args) := by
  intro valu ge sp rs m n addr args a chunk v m' bc approx ae am hholds haddr hstore hgenv
    hstack henv happrox
  cases a with
  | Vptr storeBlock storeOfs =>
      have hregion : pmatch bc storeBlock storeOfs (ValueAnalysis.aaddressing approx addr args) := by
        subst approx
        exact aaddressing_ematch_sound henv hgenv hstack haddr
      apply killLoadsAfterStoreHoldsOf
        hholds hstore
      intro loadBc loadBlock loadOfs loadRegion loadChunk hloadGenv hloadStack hload hp
      exact pdisjoint_sound_strong _ _ _ _ _ _ _ _ _ _ _ _ hp hload hregion hloadGenv hloadStack hgenv hstack
  | _ => simp [Mem.storev] at hstore

theorem kill_cheap_computations_hold :
    ∀ valu ge sp rs m n,
    numbering_holds valu ge sp rs m n →
    numbering_holds valu ge sp rs m (kill_cheap_computations n) :=
  fun _ _ _ _ _ _ h => killCheapComputationsHolds h

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem storeNormalizedRangeSound {bc : block_classification}
    {chunk : memory_chunk} {value : val}
    (hmatch : vmatch bc value (store_normalized_range chunk)) :
    Val.lessdef (Val.load_result chunk value) value := by
  cases chunk <;> cases hmatch <;>
    simp only [store_normalized_range, Vtop, Val.load_result, Int.zero_ext, Int.sign_ext] at *
  case Mbool.vmatch_Uns i _ hi =>
    have h := (ValueDomain.is_uns_zero_ext 8 i).1 (ValueDomain.is_uns_mon 1 8 i hi (by omega))
    simp only [Int.zero_ext] at h
    rw [h]
    rcases ValueDomain.is_uns_1 i hi with rfl | rfl <;>
      simp [Val.norm_bool, Val.is_bool, Val.eq, Vtrue, Vfalse] <;>
      exact .lessdef_refl _
  case Mint8signed.vmatch_Sgn i _ hi =>
    have h := (ValueDomain.is_sgn_sign_ext 8 i (by decide)).1 hi
    simp only [Int.sign_ext] at h
    rw [h]
    exact .lessdef_refl _
  case Mint8unsigned.vmatch_Uns i _ hi =>
    have h := (ValueDomain.is_uns_zero_ext 8 i).1 hi
    simp only [Int.zero_ext] at h
    rw [h]
    exact .lessdef_refl _
  case Mint16signed.vmatch_Sgn i _ hi =>
    have h := (ValueDomain.is_sgn_sign_ext 16 i (by decide)).1 hi
    simp only [Int.sign_ext] at h
    rw [h]
    exact .lessdef_refl _
  case Mint16unsigned.vmatch_Uns i _ hi =>
    have h := (ValueDomain.is_uns_zero_ext 16 i).1 hi
    simp only [Int.zero_ext] at h
    rw [h]
    exact .lessdef_refl _
  all_goals try simp [Archi.ptr64]
  all_goals constructor
theorem store_normalized_range_sound :
    ∀ bc chunk v,
    vmatch bc v (store_normalized_range chunk) →
    Val.lessdef (Val.load_result chunk v) v :=
  fun _ _ _ h => (storeNormalizedRangeSound h)

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem addStoreResultHoldsOf {first : valuation} {ge : RTL.genv}
    {stack storeBlock : block} {storeOfs : Ptrofs} {regs : RTL.regset}
    {mem mem' : Mem.mem} {numbering : numbering} {chunk : memory_chunk}
    {addr : addressing} {args : List reg} {approx : VA.t} {source : reg}
    {bc : block_classification}
    (hsourcePositive : 0 < source) (hargsPositive : RegsPositive args)
    (hholds : numbering_holds first ge (.Vptr stack Ptrofs.zero) regs mem' numbering)
    (haddr : eval_addressing ge (.Vptr stack Ptrofs.zero) addr (RTL.regs regs args) =
      some (.Vptr storeBlock storeOfs))
    (hstore : Mem.storev chunk mem (.Vptr storeBlock storeOfs)
      (regs.get source) = some mem')
    (hgenv : CSEdomain.GenvMatch bc ge) (hstack : bc stack = .BCstack)
    (hsourceMatch : vincl (ValueAnalysis.avalue approx source)
        (store_normalized_range chunk) = true →
      vmatch bc (regs.get source) (store_normalized_range chunk))
    (hregionMatch : vincl (ValueAnalysis.avalue approx source)
        (store_normalized_range chunk) = true →
      pmatch bc storeBlock storeOfs (ValueAnalysis.aaddressing approx addr args)) :
    ∃ second, numbering_holds second ge (.Vptr stack Ptrofs.zero) regs mem'
      (add_store_result approx numbering chunk addr args source) := by
  unfold add_store_result
  split
  · rename_i hincl
    cases hv : valnum_reg numbering source with
    | mk numbering₁ sourceValue =>
        cases hvs : valnum_regs numbering₁ args with
        | mk numbering₂ argValues =>
            simp only [hv, hvs]
            obtain ⟨second, hhld, hsource, hagree, hsourceBound, hmono⟩ :=
              valnumRegHolds hsourcePositive hholds hv
            obtain ⟨third, hthld, hargs, hagree', hargsBound, hmono'⟩ :=
              valnumRegsHolds hargsPositive hhld hvs
            refine ⟨third, ?_⟩
            refine ⟨?_, ?_, hthld.num_holds_reg⟩
            · refine ⟨hthld.num_holds_wf.nextPositive, ?_, ?_, hthld.num_holds_wf.wf_num_reg,
                hthld.num_holds_wf.regsPositive, hthld.num_holds_wf.wf_num_val⟩
              · intro equation hmemEq
                simp only [List.mem_cons] at hmemEq
                rcases hmemEq with rfl | hmemEq
                · exact ⟨Nat.lt_of_lt_of_le hsourceBound hmono', hargsBound⟩
                · exact hthld.num_holds_wf.wf_num_eqs equation hmemEq
              · intro equation hmemEq
                simp only [List.mem_cons] at hmemEq
                rcases hmemEq with rfl | hmemEq
                · exact ⟨valnumRegValuePositive hholds.num_holds_wf hv,
                    valnumRegsValuesPositive hargsPositive hhld.num_holds_wf hvs⟩
                · exact hthld.num_holds_wf.equationsPositive equation hmemEq
            · intro equation hmemEq
              simp only [List.mem_cons] at hmemEq
              rcases hmemEq with rfl | hmemEq
              · apply equation_holds.eq_holds_lessdef
                · apply rhs_eval_to.load_eval_to (a := .Vptr storeBlock storeOfs)
                  · simpa [hargs] using haddr
                  · exact Mem.load_store_same hstore
                · have hsource' : regs.get source = third sourceValue :=
                    hsource.trans (hagree' sourceValue hsourceBound).symm
                  rw [← hsource']
                  exact (storeNormalizedRangeSound (hsourceMatch hincl))
                · exact .load_valid (by simpa [hargs] using haddr)
                    (hregionMatch hincl) hgenv hstack
              · exact hthld.num_holds_eq equation hmemEq
  · exact ⟨first, hholds⟩
theorem add_store_result_hold :
    ∀ valu1 ge sp rs m' n addr args a chunk m src bc ae approx am,
    0 < src → (∀ r, r ∈ args → 0 < r) →
    numbering_holds valu1 ge (.Vptr sp Ptrofs.zero) rs m' n →
    eval_addressing ge (.Vptr sp Ptrofs.zero) addr rs##args = some a →
    Mem.storev chunk m a (rs#src) = some m' →
    genv_match bc ge →
    bc sp = .BCstack →
    ematch bc rs ae →
    approx = VA.t'.State ae am →
    ∃ valu2, numbering_holds valu2 ge (.Vptr sp Ptrofs.zero) rs m'
      (add_store_result approx n chunk addr args src) := by
  intro valu1 ge sp rs m' n addr args a chunk m src bc ae approx am hsrc hargs hholds haddr
    hstore hgenv hstack henv happrox
  cases a with
  | Vptr storeBlock storeOfs =>
      subst approx
      exact addStoreResultHoldsOf hsrc hargs
        hholds haddr hstore hgenv hstack
        (fun hincl => vmatch_ge _ _ _ _ (vincl_ge _ _ hincl) (henv src))
        (fun _ => aaddressing_ematch_sound henv hgenv hstack haddr)
  | _ => simp [Mem.storev] at hstore

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem pmapGetSetSameMemcpy {A : Type} {key : positive} (hkey : 1 ≤ key)
    (value : A) (map : PMap A) : PMap.get key (PMap.set key value map) = value := by
  simp only [PMap.get, PMap.set]
  rw [Maps.PTree.gss _ hkey _ _]
  rfl
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem pmapGetSetOtherMemcpy {A : Type} {left right : positive}
    (hne : left ≠ right) (value : A) (map : PMap A) :
    PMap.get left (PMap.set right value map) = PMap.get left map := by
  simp only [PMap.get, PMap.set]
  rw [Maps.PTree.gso _ _ _ _ hne]
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem ptrofsUnsignedRepr {z : Int} (hlo : 0 ≤ z)
    (hhi : z ≤ Ptrofs.max_unsigned) :
    Ptrofs.unsigned (Ptrofs.repr z) = z := by
  simp only [Ptrofs.unsigned, Wrd.unsigned, Ptrofs.repr, Wrd.repr,
    BitVec.toNat_ofInt]
  have hzlt : z < ((2 ^ 64 : Nat) : Int) := by
    simp only [Ptrofs.max_unsigned, Wrd.max_unsigned, Wrd.modulus, two_power_nat] at hhi
    omega
  rw [Int.emod_eq_of_lt hlo hzlt]
  exact Int.toNat_of_nonneg hlo
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem loadStorebytesOther {m m' : Mem.mem} {stored loadBlock : block}
    {storeOfs : Int} {bytes : List Memdata.memval} {chunk : memory_chunk}
    {loadOfs : Int} {value : val}
    (hstore : Mem.storebytes m stored storeOfs bytes = some m')
    (hload : Mem.load chunk m loadBlock loadOfs = some value)
    (hsep : loadBlock ≠ stored ∨
      loadOfs + (Memdata.size_chunk chunk) ≤ storeOfs ∨
      storeOfs + (bytes.length : Int) ≤ loadOfs) :
    Mem.load chunk m' loadBlock loadOfs = some value := by
  rw [Mem.load_storebytes_other hstore _ _ _ hsep]
  exact hload
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem killLoadsAfterStorebytesHolds {valuation : valuation}
    {ge : RTL.genv} {stack stored : block} {storeOfs : Ptrofs}
    {regs : RTL.regset} {mem mem' : Mem.mem} {numbering : numbering}
    {dst : aptr} {size : Int} {bytes : List Memdata.memval}
    (hholds : numbering_holds valuation ge (.Vptr stack Ptrofs.zero)
      regs mem numbering)
    (hstore : Mem.storebytes mem stored (Ptrofs.unsigned storeOfs) bytes = some mem')
    (hlength : (bytes.length : Int) = size)
    (hseparate : ∀ {loadBc : block_classification} {loadBlock : block}
      {loadOfs : Ptrofs} {loadRegion : aptr} {loadChunk : memory_chunk},
      CSEdomain.GenvMatch loadBc ge → loadBc stack = .BCstack →
      pmatch loadBc loadBlock loadOfs loadRegion →
      pdisjoint loadRegion (Memdata.size_chunk loadChunk) dst size = true →
      loadBlock ≠ stored ∨
        Ptrofs.unsigned loadOfs + (Memdata.size_chunk loadChunk) ≤ Ptrofs.unsigned storeOfs ∨
        Ptrofs.unsigned storeOfs + size ≤ Ptrofs.unsigned loadOfs) :
    numbering_holds valuation ge (.Vptr stack Ptrofs.zero) regs mem'
      (kill_loads_after_storebytes numbering dst size) := by
  apply killEquationsHolds hholds
  intro rhs value hkeep hvalid heval
  cases rhs with
  | Op operation values =>
      cases heval with
      | op_eval_to hop =>
          apply rhs_eval_to.op_eval_to
          rw [op_depends_on_memory_correct ge (.Vptr stack Ptrofs.zero)
            _ _ mem mem' (by simpa [kill_loads_after_storebytes, filter_after_store] using hkeep)] at hop
          exact hop
  | Load loadChunk loadAddr loadArgs loadRegion =>
      cases heval with
      | load_eval_to haddr hload =>
          cases hvalid with
          | load_valid haddrValid hloadMatch hloadGenv hloadStack =>
              have ha := Option.some.inj (haddr.symm.trans haddrValid)
              cases ha
              have hdisjoint : pdisjoint loadRegion (Memdata.size_chunk loadChunk) dst size = true := by
                simpa [kill_loads_after_storebytes, filter_after_store] using hkeep
              apply rhs_eval_to.load_eval_to haddr
              apply loadStorebytesOther hstore hload
              simpa [hlength] using hseparate hloadGenv hloadStack hloadMatch hdisjoint
  | Builtin fn args =>
      cases heval with
      | builtin_eval_to hargs hsem =>
          exact .builtin_eval_to
            (Events.builtin_args_depends_on_memory_correct _ _ _ _ _ _ _ _ hargs
              (by simpa [kill_loads_after_storebytes, filter_after_store] using hkeep))
            hsem
theorem kill_loads_after_storebytes_holds :
    ∀ valu ge sp rs m n dst b ofs bytes m' bc sz,
    numbering_holds valu ge (.Vptr sp Ptrofs.zero) rs m n →
    pmatch bc b ofs dst →
    Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = some m' →
    genv_match bc ge →
    bc sp = .BCstack →
    bytes.length = sz.toNat → sz ≥ 0 →
    numbering_holds valu ge (.Vptr sp Ptrofs.zero) rs m'
                             (kill_loads_after_storebytes n dst sz) := by
  intro valu ge sp rs m n dst b ofs bytes m' bc sz hholds hdst hstore hgenv hstack hlen hsz
  apply killLoadsAfterStorebytesHolds hholds hstore
    (by rw [hlen, Int.toNat_of_nonneg (by omega)])
  intro loadBc loadBlock loadOfs loadRegion loadChunk hloadGenv hloadStack hloadMatch hdisjoint
  exact pdisjoint_sound_strong _ _ _ _ _ _ _ _ _ _ _ _ hdisjoint hloadMatch hdst
    hloadGenv hloadStack hgenv hstack

theorem load_memcpy :
    ∀ m b1 ofs1 sz bytes b2 ofs2 m' chunk i v,
    Mem.loadbytes m b1 ofs1 sz = some bytes →
    Mem.storebytes m b2 ofs2 bytes = some m' →
    Mem.load chunk m b1 i = some v →
    ofs1 ≤ i → i + (Memdata.size_chunk chunk) ≤ ofs1 + sz →
    (Memdata.align_chunk chunk) ∣ ofs2 - ofs1 →
    Mem.load chunk m' b2 (i + (ofs2 - ofs1)) = some v := by
  intro m b1 ofs1 sz bytes b2 ofs2 m' chunk i v hbytes hstore hload hlo hhi halign
  have hchunk : 0 < (Memdata.size_chunk chunk) := by cases chunk <;> decide
  let n₁ := i - ofs1
  let n₂ := (Memdata.size_chunk chunk)
  let n₃ := sz - (n₁ + n₂)
  have hn₁ : 0 ≤ n₁ := by dsimp [n₁]; omega
  have hn₂ : 0 ≤ n₂ := by dsimp [n₂]; omega
  have hn₃ : 0 ≤ n₃ := by dsimp [n₃, n₂, n₁]; omega
  have hsize : sz = n₁ + (n₂ + n₃) := by
    dsimp [n₃, n₂, n₁]
    omega
  rw [hsize] at hbytes
  obtain ⟨bytes₁, bytes₂₃, hbytes₁, hbytes₂₃, hcat₁⟩ :=
    Mem.loadbytes_split _ _ _ _ _ _ hbytes hn₁ (by omega)
  obtain ⟨bytes₂, bytes₃, hbytes₂, hbytes₃, hcat₂⟩ :=
    Mem.loadbytes_split _ _ _ _ _ _ hbytes₂₃ hn₂ hn₃
  obtain ⟨loaded, hloadedBytes, hv⟩ := Mem.load_loadbytes _ _ _ _ _ hload
  have hi : ofs1 + n₁ = i := by dsimp [n₁]; omega
  have hmid : loaded = bytes₂ := by
    rw [hi] at hbytes₂
    dsimp [n₂] at hbytes₂
    rw [hloadedBytes] at hbytes₂
    exact Option.some.inj hbytes₂
  subst loaded
  rw [hcat₁, hcat₂] at hstore
  have htargetAll := Mem.loadbytes_storebytes_same hstore
  have hlen₁ := Mem.loadbytes_length _ _ _ _ _ hbytes₁
  have hlen₂ := Mem.loadbytes_length _ _ _ _ _ hbytes₂
  have htargetSize : ((bytes₁ ++ (bytes₂ ++ bytes₃)).length : Int) =
      n₁ + (n₂ + n₃) := by
    simp [hlen₁, hlen₂, Mem.loadbytes_length _ _ _ _ _ hbytes₃,
      Int.toNat_of_nonneg hn₁, Int.toNat_of_nonneg hn₂,
      Int.toNat_of_nonneg hn₃]
  have htarget : Mem.loadbytes m' b2 (ofs2 + n₁) n₂ = some bytes₂ := by
    have htargetAll' : Mem.loadbytes m' b2 ofs2 (n₁ + (n₂ + n₃)) =
        some (bytes₁ ++ (bytes₂ ++ bytes₃)) := by
      rw [← htargetSize]
      exact htargetAll
    obtain ⟨target₁, target₂₃, ht₁, ht₂₃, htc₁⟩ :=
      Mem.loadbytes_split _ _ _ n₁ (n₂ + n₃) _ htargetAll' hn₁ (by omega)
    obtain ⟨target₂, target₃, ht₂, ht₃, htc₂⟩ :=
      Mem.loadbytes_split _ _ _ n₂ n₃ _ ht₂₃ hn₂ hn₃
    rw [htc₂] at htc₁
    have hall : target₁ ++ (target₂ ++ target₃) =
        bytes₁ ++ (bytes₂ ++ bytes₃) := htc₁.symm
    have hlenT₁ := Mem.loadbytes_length _ _ _ _ _ ht₁
    have hlenT₂ := Mem.loadbytes_length _ _ _ _ _ ht₂
    have heq₁ : target₁ = bytes₁ := by
      calc
        target₁ = (target₁ ++ (target₂ ++ target₃)).take n₁.toNat := by
          simp [hlenT₁]
        _ = (bytes₁ ++ (bytes₂ ++ bytes₃)).take n₁.toNat :=
          congrArg (List.take n₁.toNat) hall
        _ = bytes₁ := by simp [hlen₁]
    subst target₁
    have heq₂ : target₂ = bytes₂ := by
      have := congrArg (fun xs => (xs.drop n₁.toNat).take n₂.toNat) hall
      simpa [hlenT₁, hlenT₂, hlen₁, hlen₂] using this
    subst target₂
    exact ht₂
  rw [hv]
  apply Mem.loadbytes_load
  · have hdst : i + (ofs2 - ofs1) = ofs2 + n₁ := by
      dsimp [n₁]
      omega
    have hn₂eq : n₂ = (Memdata.size_chunk chunk) := rfl
    simpa [hdst, hn₂eq] using htarget
  · exact Int.dvd_add (Mem.load_valid_access _ _ _ _ _ hload).2 halign

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem shiftMemcpyEqWf {src size delta : Int} {equation equation' : CSEdomain.equation}
    {next : valnum} (hshift : shift_memcpy_eq src size delta equation = some equation')
    (hwf : wf_equation next equation) : wf_equation next equation' := by
  rcases equation with ⟨lhs, strict, rhs⟩
  cases rhs <;> try simp [shift_memcpy_eq] at hshift
  case Load chunk addr args region =>
    cases addr <;> try simp [shift_memcpy_eq] at hshift
    rename_i ofs
    rcases hshift with ⟨_, rfl⟩
    refine ⟨hwf.1, ?_⟩
    intro value hmem
    simp [valnums_rhs] at hmem
theorem shift_memcpy_eq_wf :
    ∀ src sz delta e e' next,
    shift_memcpy_eq src sz delta e = some e' →
    wf_equation next e →
    wf_equation next e' :=
  fun _ _ _ _ _ _ h1 h2 => shiftMemcpyEqWf h1 h2

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem shiftMemcpyEqPositive {src size delta : Int} {equation equation' : CSEdomain.equation}
    (hshift : shift_memcpy_eq src size delta equation = some equation')
    (hpositive : 0 < equation.v ∧
      ∀ value, value ∈ valnums_rhs equation.r → 0 < value) :
    0 < equation'.v ∧
      ∀ value, value ∈ valnums_rhs equation'.r → 0 < value := by
  rcases equation with ⟨lhs, strict, rhs⟩
  cases rhs <;> try simp [shift_memcpy_eq] at hshift
  case Load chunk addr args region =>
    cases addr <;> try simp [shift_memcpy_eq] at hshift
    rename_i ofs
    rcases hshift with ⟨_, rfl⟩
    refine ⟨hpositive.1, ?_⟩
    intro value hmem
    simp [valnums_rhs] at hmem
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem shiftMemcpyEqHolds {valuation : valuation} {ge : RTL.genv}
    {stack : block} {src dst : Int}
    {size : Int} {bytes : List Memdata.memval} {mem mem' : Mem.mem}
    (hbytes : Mem.loadbytes mem stack (src) size = some bytes)
    (hstore : Mem.storebytes mem stack (dst) bytes = some mem')
    {equation equation' : CSEdomain.equation}
    (hshift : shift_memcpy_eq (src) size
        (dst - src)
        equation = some equation')
    (hholds : equation_holds valuation ge (.Vptr stack Ptrofs.zero)
      mem equation) :
    equation_holds valuation ge (.Vptr stack Ptrofs.zero)
      mem' equation' := by
  rcases equation with ⟨lhs, strict, rhs⟩
  cases rhs <;> try simp [shift_memcpy_eq] at hshift
  case Load chunk addr args region =>
    cases addr <;> try simp [shift_memcpy_eq] at hshift
    rename_i ofs
    rcases hshift with ⟨⟨⟨⟨⟨hlo, hhi⟩, hmod⟩, hjlo⟩, hjhi⟩, rfl⟩
    have hargsNil : args = [] := by
      cases hholds with
      | eq_holds_strict heval _ =>
          cases heval with
          | load_eval_to haddr _ =>
              cases args with
              | nil => rfl
              | cons head tail =>
                  simp [eval_addressing, eval_addressing64,
                    Archi.ptr64, CompCert.Archi.ptr64] at haddr
      | eq_holds_lessdef heval _ _ =>
          cases heval with
          | load_eval_to haddr _ =>
              cases args with
              | nil => rfl
              | cons head tail =>
                  simp [eval_addressing, eval_addressing64,
                    Archi.ptr64, CompCert.Archi.ptr64] at haddr
    subst args
    cases hholds with
    | eq_holds_strict heval hvalid =>
        cases heval with
        | load_eval_to haddr hload =>
            simp [eval_addressing, eval_addressing64,
              Archi.ptr64, CompCert.Archi.ptr64, Val.offset_ptr] at haddr
            rcases haddr with rfl
            have hzero : Ptrofs.add Ptrofs.zero ofs = ofs := by
              simp [Ptrofs.zero, Ptrofs.add, Wrd.add]
            rw [hzero] at hload
            have hload' : Mem.load chunk mem stack (Ptrofs.unsigned ofs) =
                some (valuation lhs) := by
              exact hload
            have hcopied := load_memcpy _ _ _ _ _ _ _ _ _ _ _ hbytes hstore hload'
              hlo hhi (Int.dvd_of_emod_eq_zero hmod)
            apply equation_holds.eq_holds_strict
            · apply rhs_eval_to.load_eval_to
                (a := .Vptr stack (Ptrofs.repr
                  (Ptrofs.unsigned ofs +
                    (dst - src))))
              · simp [eval_addressing, eval_addressing64,
                  Archi.ptr64, CompCert.Archi.ptr64, Val.offset_ptr, Ptrofs.zero, Ptrofs.add,
                  Wrd.add, BitVec.zero_add]
              · have hu := ptrofsUnsignedRepr hjlo hjhi
                simpa [Mem.loadv, hu] using hcopied
            · cases hvalid with
              | load_valid _ _ hgenv hstack =>
                  exact .load_valid
                    (by simp [eval_addressing, eval_addressing64,
                      Archi.ptr64, CompCert.Archi.ptr64, Val.offset_ptr, Ptrofs.zero, Ptrofs.add,
                      Wrd.add, BitVec.zero_add])
                    (.pmatch_stk hstack) hgenv hstack
    | eq_holds_lessdef heval hless hvalid =>
        rename_i sourceValue
        cases heval with
        | load_eval_to haddr hload =>
            simp [eval_addressing, eval_addressing64,
              Archi.ptr64, CompCert.Archi.ptr64, Val.offset_ptr] at haddr
            rcases haddr with rfl
            have hzero : Ptrofs.add Ptrofs.zero ofs = ofs := by
              simp [Ptrofs.zero, Ptrofs.add, Wrd.add]
            rw [hzero] at hload
            have hload' : Mem.load chunk mem stack (Ptrofs.unsigned ofs) =
                some sourceValue := by
              exact hload
            have hcopied := load_memcpy _ _ _ _ _ _ _ _ _ _ _ hbytes hstore hload'
              hlo hhi (Int.dvd_of_emod_eq_zero hmod)
            apply equation_holds.eq_holds_lessdef
            · apply rhs_eval_to.load_eval_to
                (a := .Vptr stack (Ptrofs.repr
                  (Ptrofs.unsigned ofs +
                    (dst - src))))
              · simp [eval_addressing, eval_addressing64,
                  Archi.ptr64, CompCert.Archi.ptr64, Val.offset_ptr, Ptrofs.zero, Ptrofs.add,
                  Wrd.add, BitVec.zero_add]
              · have hu := ptrofsUnsignedRepr hjlo hjhi
                simpa [Mem.loadv, hu] using hcopied
            · exact hless
            · cases hvalid with
              | load_valid _ _ hgenv hstack =>
                  exact .load_valid
                    (by simp [eval_addressing, eval_addressing64,
                      Archi.ptr64, CompCert.Archi.ptr64, Val.offset_ptr, Ptrofs.zero, Ptrofs.add,
                      Wrd.add, BitVec.zero_add])
                    (.pmatch_stk hstack) hgenv hstack
-- Lean: a shifted equation describes a load of positive size inside the copied range.
private theorem shiftMemcpyEqSizePos {src size delta : Int} {e e' : equation}
    (h : shift_memcpy_eq src size delta e = some e') : 0 < size := by
  rcases e with ⟨lhs, strict, rhs⟩
  cases rhs <;> try simp [shift_memcpy_eq] at h
  case Load chunk addr args region =>
    cases addr <;> try simp [shift_memcpy_eq] at h
    rename_i ofs
    rcases h with ⟨⟨⟨⟨⟨hlo, hhi⟩, _⟩, _⟩, _⟩, _⟩
    have hchunk : 0 < (Memdata.size_chunk chunk) := by cases chunk <;> decide
    omega

theorem shift_memcpy_eq_holds :
    ∀ src dst sz e e' m sp bytes m' valu ge,
    shift_memcpy_eq src sz (dst - src) e = some e' →
    Mem.loadbytes m sp src sz = some bytes →
    Mem.storebytes m sp dst bytes = some m' →
    equation_holds valu ge (Vptr sp Ptrofs.zero) m e →
    equation_holds valu ge (Vptr sp Ptrofs.zero) m' e' := by
  intro src dst sz e e' m sp bytes m' valu ge hshift hbytes hstore hholds
  -- Lean: the private lemma carries an unused register set.
  exact shiftMemcpyEqHolds hbytes hstore hshift hholds

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem addMemcpyEqsCharacterization {equation' : equation}
    {src size delta : Int} {before after : List equation}
    (hmem : equation' ∈ add_memcpy_eqs src size delta before after) :
    equation' ∈ after ∨
      ∃ equation, equation ∈ before ∧
        shift_memcpy_eq src size delta equation = some equation' := by
  induction before with
  | nil => exact .inl hmem
  | cons equation before ih =>
      simp only [add_memcpy_eqs] at hmem
      cases hshift : shift_memcpy_eq src size delta equation with
      | none =>
          simp only [hshift] at hmem
          rcases ih hmem with hafter | ⟨found, hfound, hfoundShift⟩
          · exact .inl hafter
          · exact .inr ⟨found, by simp [hfound], hfoundShift⟩
      | some shifted =>
          simp only [hshift, List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact .inr ⟨equation, by simp, hshift⟩
          · rcases ih hmem with hafter | ⟨found, hfound, hfoundShift⟩
            · exact .inl hafter
            · exact .inr ⟨found, by simp [hfound], hfoundShift⟩
theorem add_memcpy_eqs_charact :
    ∀ e' src sz delta eqs2 eqs1,
    e' ∈ add_memcpy_eqs src sz delta eqs1 eqs2 →
    e' ∈ eqs2 ∨ ∃ e, e ∈ eqs1 ∧ shift_memcpy_eq src sz delta e = some e' :=
  fun _ _ _ _ _ _ h => addMemcpyEqsCharacterization h

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem shiftMemcpyEqZero (src delta : Int) (equation : equation) :
    shift_memcpy_eq src 0 delta equation = none := by
  rcases equation with ⟨lhs, strict, rhs⟩
  cases rhs <;> try rfl
  case Load chunk addr args region =>
    cases addr <;> try rfl
    rename_i ofs
    simp only [shift_memcpy_eq]
    split
    · rename_i h
      simp only [decide_eq_true_eq, Bool.and_eq_true] at h
      have hchunk : 0 < (Memdata.size_chunk chunk) := by cases chunk <;> decide
      omega
    · rfl
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem addMemcpyHoldsOf {valuation : valuation} {ge : RTL.genv}
    {stack : block} {regs : RTL.regset} {mem mem' : Mem.mem}
    {before after : numbering} {src dst : aptr} {size : Int}
    (hbefore : numbering_holds valuation ge (.Vptr stack Ptrofs.zero)
      regs mem before)
    (hafter : numbering_holds valuation ge (.Vptr stack Ptrofs.zero)
      regs mem' after)
    (hnext : before.num_next ≤ after.num_next)
    (hshiftSound : ∀ {srcOfs dstOfs : Ptrofs} {equation equation' : CSEdomain.equation},
      shift_memcpy_eq (Ptrofs.unsigned srcOfs) size
          (Ptrofs.unsigned dstOfs - Ptrofs.unsigned srcOfs) equation = some equation' →
      equation_holds valuation ge (.Vptr stack Ptrofs.zero) mem equation →
      equation_holds valuation ge (.Vptr stack Ptrofs.zero) mem' equation') :
    numbering_holds valuation ge (.Vptr stack Ptrofs.zero) regs mem'
      (add_memcpy before after src dst size) := by
  cases src <;> try exact hafter
  case Stk srcOfs =>
    cases dst <;> try exact hafter
    case Stk dstOfs =>
      refine ⟨?_, ?_, hafter.num_holds_reg⟩
      · refine ⟨hafter.num_holds_wf.nextPositive, ?_, ?_, hafter.num_holds_wf.wf_num_reg,
          hafter.num_holds_wf.regsPositive, hafter.num_holds_wf.wf_num_val⟩
        · intro equation hmemEq
          rcases addMemcpyEqsCharacterization hmemEq with hnew | ⟨old, hold, hshift⟩
          · exact hafter.num_holds_wf.wf_num_eqs equation hnew
          · exact wfEquationMono (shiftMemcpyEqWf hshift
              (hbefore.num_holds_wf.wf_num_eqs old hold)) hnext
        · intro equation hmemEq
          rcases addMemcpyEqsCharacterization hmemEq with hnew | ⟨old, hold, hshift⟩
          · exact hafter.num_holds_wf.equationsPositive equation hnew
          · exact shiftMemcpyEqPositive hshift
              (hbefore.num_holds_wf.equationsPositive old hold)
      · intro equation hmemEq
        rcases addMemcpyEqsCharacterization hmemEq with hnew | ⟨old, hold, hshift⟩
        · exact hafter.num_holds_eq equation hnew
        · exact hshiftSound hshift (hbefore.num_holds_eq old hold)
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem addMemcpyHolds {valuation : valuation} {ge : RTL.genv}
    {stack : block} {regs : RTL.regset} {mem mem' : Mem.mem}
    {before after : numbering} {size : Int}
    {sourceOfs targetOfs : Ptrofs} {bytes : List Memdata.memval}
    (hbytes : Mem.loadbytes mem stack (Ptrofs.unsigned sourceOfs) size = some bytes)
    (hstore : Mem.storebytes mem stack (Ptrofs.unsigned targetOfs) bytes = some mem')
    (hbefore : numbering_holds valuation ge (.Vptr stack Ptrofs.zero)
      regs mem before)
    (hafter : numbering_holds valuation ge (.Vptr stack Ptrofs.zero)
      regs mem' after)
    (hnext : before.num_next ≤ after.num_next) :
    numbering_holds valuation ge (.Vptr stack Ptrofs.zero) regs mem'
      (add_memcpy before after (.Stk sourceOfs) (.Stk targetOfs) size) := by
  refine ⟨?_, ?_, hafter.num_holds_reg⟩
  · refine ⟨hafter.num_holds_wf.nextPositive, ?_, ?_, hafter.num_holds_wf.wf_num_reg,
      hafter.num_holds_wf.regsPositive, hafter.num_holds_wf.wf_num_val⟩
    · intro equation hmemEq
      rcases addMemcpyEqsCharacterization hmemEq with hnew | ⟨old, hold, hshift⟩
      · exact hafter.num_holds_wf.wf_num_eqs equation hnew
      · exact wfEquationMono (shiftMemcpyEqWf hshift
          (hbefore.num_holds_wf.wf_num_eqs old hold)) hnext
    · intro equation hmemEq
      rcases addMemcpyEqsCharacterization hmemEq with hnew | ⟨old, hold, hshift⟩
      · exact hafter.num_holds_wf.equationsPositive equation hnew
      · exact shiftMemcpyEqPositive hshift
          (hbefore.num_holds_wf.equationsPositive old hold)
  · intro equation hmemEq
    rcases addMemcpyEqsCharacterization hmemEq with hnew | ⟨old, hold, hshift⟩
    · exact hafter.num_holds_eq equation hnew
    · exact shiftMemcpyEqHolds hbytes hstore hshift
        (hbefore.num_holds_eq old hold)
theorem add_memcpy_holds :
    ∀ m bsrc osrc sz bytes bdst odst m' valu ge sp rs n1 n2 bc asrc adst,
    Mem.loadbytes m bsrc (Ptrofs.unsigned osrc) sz = some bytes →
    Mem.storebytes m bdst (Ptrofs.unsigned odst) bytes = some m' →
    numbering_holds valu ge (.Vptr sp Ptrofs.zero) rs m n1 →
    numbering_holds valu ge (.Vptr sp Ptrofs.zero) rs m' n2 →
    pmatch bc bsrc osrc asrc →
    pmatch bc bdst odst adst →
    bc sp = .BCstack →
    Ple n1.num_next n2.num_next →
    numbering_holds valu ge (.Vptr sp Ptrofs.zero) rs m' (add_memcpy n1 n2 asrc adst sz) := by
  intro m bsrc osrc sz bytes bdst odst m' valu ge sp rs n1 n2 bc asrc adst hbytes hstore
    h1 h2 hsrc hdst hstack hnext
  by_cases hne : bytes = []
  · apply addMemcpyHoldsOf h1 h2 hnext
    intro srcOfs dstOfs e e' hshift _
    have hsz := shiftMemcpyEqSizePos hshift
    subst bytes
    have hlen := Mem.loadbytes_length _ _ _ _ _ hbytes
    simp at hlen
    omega
  · cases asrc <;> try exact h2
    case Stk srcOfs =>
      cases adst <;> try exact h2
      case Stk dstOfs =>
        cases hsrc with
        | pmatch_stk hsrcStack =>
          cases hdst with
          | pmatch_stk hdstStack =>
            have hsrcBlock : bsrc = sp := bc.bc_stack _ _ hsrcStack hstack
            have hdstBlock : bdst = sp := bc.bc_stack _ _ hdstStack hstack
            subst bsrc
            subst bdst
            exact addMemcpyHolds hbytes hstore h1 h2 hnext

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem transferMemcpyHoldsOf {first : valuation} {ge : RTL.genv}
    {fn : RTL.function} {definitions : defmap} {approx : PMap VA.t}
    {pc succ : RTL.node} {size align : Int}
    {dstArg srcArg : builtin_arg reg} {result : builtin_res reg}
    {regs : RTL.regset} {stack srcBlock dstBlock : block}
    {srcOfs dstOfs : Ptrofs} {mem mem' : Mem.mem} {bytes : List Memdata.memval}
    {dst : aptr} {src : aptr}
    (hresultPositive : ∀ reg, reg ∈ params_of_builtin_res result → 0 < reg)
    (hcode : fn.fn_code.get pc = some
      (.Ibuiltin (.EF_memcpy size align) [dstArg, srcArg] result succ))
    (hholds : numbering_holds first ge (.Vptr stack Ptrofs.zero) regs mem before)
    (hdstEq : ValueAnalysis.aaddr_arg (approx.get pc) dstArg = dst)
    (hsrcEq : ValueAnalysis.aaddr_arg (approx.get pc) srcArg = src)
    (hdstMatch : pmatch bcDst dstBlock dstOfs dst)
    (hsrcMatch : pmatch bcSrc srcBlock srcOfs src)
    (hgenvDst : CSEdomain.GenvMatch bcDst ge)
    (hgenvSrc : CSEdomain.GenvMatch bcSrc ge)
    (hstackDst : bcDst stack = .BCstack)
    (hstackSrc : bcSrc stack = .BCstack)
    (hsizeNonneg : 0 ≤ size)
    (hbytes : Mem.loadbytes mem srcBlock (Ptrofs.unsigned srcOfs) size = some bytes)
    (hstore : Mem.storebytes mem dstBlock (Ptrofs.unsigned dstOfs) bytes = some mem') :
    ∃ second, numbering_holds second ge (.Vptr stack Ptrofs.zero)
      (regmap_setres result .Vundef regs) mem'
      (CSE.transfer fn definitions approx pc before) := by
  have hlength : (bytes.length : Int) = size := by
    have hlen := Mem.loadbytes_length _ _ _ _ _ hbytes
    rw [hlen, Int.toNat_of_nonneg hsizeNonneg]
  by_cases hsize : size = 0
  · have hbytesNil : bytes = [] := by
      apply List.eq_nil_of_length_eq_zero
      have hlen := Mem.loadbytes_length _ _ _ _ _ hbytes
      rw [hsize] at hlen
      exact hlen
    subst bytes
    have hkilled : numbering_holds first ge (.Vptr stack Ptrofs.zero) regs mem'
        (kill_loads_after_storebytes before dst size) := by
      apply killLoadsAfterStorebytesHolds hholds hstore hlength
      intro loadBc loadBlock loadOfs loadRegion loadChunk hloadGenv
        hloadStack hloadMatch hdisjoint
      exact pdisjoint_sound_strong _ _ _ _ _ _ _ _ _ _ _ _ hdisjoint hloadMatch hdstMatch
        hloadGenv hloadStack hgenvDst hstackDst
    have hcopied : numbering_holds first ge (.Vptr stack Ptrofs.zero) regs mem'
        (add_memcpy before (kill_loads_after_storebytes before dst size) src dst size) := by
      apply addMemcpyHoldsOf hholds hkilled (Nat.le_refl _)
      intro srcOffset dstOffset equation equation' hshift _
      rw [hsize, shiftMemcpyEqZero] at hshift
      contradiction
    refine ⟨first, ?_⟩
    simpa [CSE.transfer, hcode, hdstEq, hsrcEq] using
      setResUnknownHolds (value := Vundef) hcopied
  · have hkilled : numbering_holds first ge (.Vptr stack Ptrofs.zero) regs mem'
        (kill_loads_after_storebytes before dst size) := by
      apply killLoadsAfterStorebytesHolds hholds hstore hlength
      intro loadBc loadBlock loadOfs loadRegion loadChunk hloadGenv
        hloadStack hloadMatch hdisjoint
      exact pdisjoint_sound_strong _ _ _ _ _ _ _ _ _ _ _ _ hdisjoint hloadMatch hdstMatch
        hloadGenv hloadStack hgenvDst hstackDst
    have hcopied : ∃ second, numbering_holds second ge (.Vptr stack Ptrofs.zero)
        regs mem' (add_memcpy before (kill_loads_after_storebytes before dst size)
          src dst size) := by
      cases src <;> try exact ⟨first, hkilled⟩
      case Stk abstractSrcOfs =>
        cases dst <;> try exact ⟨first, hkilled⟩
        case Stk abstractDstOfs =>
          cases hsrcMatch with
          | pmatch_stk hsrcStack =>
            cases hdstMatch with
            | pmatch_stk hdstStack =>
              have hsrcBlock : srcBlock = stack := bcSrc.bc_stack _ _ hsrcStack hstackSrc
              have hdstBlock : dstBlock = stack := bcDst.bc_stack _ _ hdstStack hstackDst
              subst srcBlock
              subst dstBlock
              exact ⟨first, addMemcpyHolds hbytes hstore hholds
                hkilled (Nat.le_refl _)⟩
    obtain ⟨second, hcopied⟩ := hcopied
    refine ⟨second, ?_⟩
    simpa [CSE.transfer, hcode, hdstEq, hsrcEq] using
      setResUnknownHolds (value := Vundef) hcopied
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem transferBuiltinKnownHolds {first : valuation} {ge : RTL.genv}
    {fn : RTL.function} {definitions : defmap} {approx : PMap VA.t}
    {pc succ : RTL.node} {name : String} {sig : signature}
    {args : List (builtin_arg reg)} {result : builtin_res reg}
    {regs : RTL.regset} {sp : val} {mem : Mem.mem}
    {argValues : List val} {value : val} {builtin : Builtins.builtin_function}
    (hargsPositive : BuiltinArgsRegsPositive args)
    (hresultPositive : ∀ reg, reg ∈ params_of_builtin_res result → 0 < reg)
    (hcode : fn.fn_code.get pc = some (.Ibuiltin (.EF_builtin name sig) args result succ))
    (hlookup : Builtins.lookup_builtin_function name sig = some builtin)
    (hargs : Events.eval_builtin_args ge regs.get sp mem args argValues)
    (hsem : Builtins.builtin_function_sem builtin argValues = some value)
    (hholds : numbering_holds first ge sp regs mem (before : numbering)) :
    ∃ second, numbering_holds second ge sp (regmap_setres result value regs) mem
      (CSE.transfer fn definitions approx pc before) := by
  unfold CSE.transfer
  rw [hcode]
  simp only [hlookup]
  exact addBuiltinHolds hargsPositive hresultPositive hholds hargs hsem
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem transferEmptyHolds {ge : RTL.genv} {sp : val}
    {regs : RTL.regset} {mem : Mem.mem} :
    ∃ valuation, numbering_holds valuation ge sp regs mem empty_numbering :=
  ⟨fun _ => .Vundef, empty_numbering_holds _ ge sp regs mem⟩
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem transferSetResUnknownHolds {valuation : valuation} {ge : RTL.genv}
    {sp : val} {regs : RTL.regset} {mem : Mem.mem} {numbering : numbering}
    {result : builtin_res reg} {value : val}
    (hholds : numbering_holds valuation ge sp regs mem numbering) :
    ∃ second, numbering_holds second ge sp (regmap_setres result value regs) mem
      (set_res_unknown numbering result) :=
  ⟨valuation, setResUnknownHolds hholds⟩
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem transferKillAllHolds {valuation : valuation} {ge : RTL.genv}
    {sp : val} {regs : RTL.regset} {mem mem' : Mem.mem} {numbering : numbering}
    {result : builtin_res reg} {value : val}
    (hholds : numbering_holds valuation ge sp regs mem numbering) :
    ∃ second, numbering_holds second ge sp (regmap_setres result value regs) mem'
      (set_res_unknown (kill_all_loads numbering) result) :=
  ⟨valuation, setResUnknownHolds (killAllLoadsHolds hholds)⟩
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem transferBuiltinHolds {S : ExtSpec} {first : valuation}
    {ge : RTL.genv} {fn : RTL.function} {definitions : defmap}
    {approx : PMap VA.t} {pc succ : RTL.node} {ef : external_function}
    {args : List (builtin_arg reg)} {result : builtin_res reg}
    {regs : RTL.regset} {sp : val} {mem mem' : Mem.mem}
    {argValues : List val} {trace : Events.trace} {value : val}
    (hargsPositive : BuiltinArgsRegsPositive args)
    (hresultPositive : ∀ reg, reg ∈ params_of_builtin_res result → 0 < reg)
    (hcode : fn.fn_code.get pc = some (.Ibuiltin ef args result succ))
    (hargs : Events.eval_builtin_args ge regs.get sp mem args argValues)
    (hcall : Events.external_call S ef ge argValues mem trace value mem')
    (hholds : numbering_holds first ge sp regs mem before)
    (hmemcpy : ∀ size align, ef = .EF_memcpy size align →
      ∃ second, numbering_holds second ge sp (regmap_setres result value regs) mem'
        (CSE.transfer fn definitions approx pc before)) :
    ∃ second, numbering_holds second ge sp (regmap_setres result value regs) mem'
      (CSE.transfer fn definitions approx pc before) := by
  cases ef with
  | EF_external name sig =>
      unfold CSE.transfer
      rw [hcode]
      exact transferEmptyHolds
  | EF_runtime name sig =>
      unfold CSE.transfer
      rw [hcode]
      exact transferEmptyHolds
  | EF_malloc =>
      unfold CSE.transfer
      rw [hcode]
      exact transferEmptyHolds
  | EF_free =>
      unfold CSE.transfer
      rw [hcode]
      exact transferEmptyHolds
  | EF_inline_asm text sig clobbers =>
      unfold CSE.transfer
      rw [hcode]
      exact transferEmptyHolds
  | EF_vstore chunk =>
      unfold CSE.transfer
      rw [hcode]
      exact transferKillAllHolds hholds
  | EF_builtin name sig =>
      cases hb : Builtins.lookup_builtin_function name sig with
      | some builtin =>
          simp only [Events.external_call, Events.builtin_or_external_sem, hb] at hcall
          cases hcall with
          | known_builtin_sem_intro _ _ hsem =>
              exact transferBuiltinKnownHolds hargsPositive hresultPositive
                hcode hb hargs hsem hholds
      | none =>
          unfold CSE.transfer
          rw [hcode]
          simp only [hb]
          exact transferKillAllHolds hholds
  | EF_memcpy size align => exact hmemcpy size align rfl
  | EF_vload chunk =>
      cases hcall
      unfold CSE.transfer
      rw [hcode]
      exact transferSetResUnknownHolds hholds
  | EF_annot kind text targs =>
      cases hcall
      unfold CSE.transfer
      rw [hcode]
      exact transferSetResUnknownHolds hholds
  | EF_annot_val kind text targ =>
      cases hcall
      unfold CSE.transfer
      rw [hcode]
      exact transferSetResUnknownHolds hholds
  | EF_debug kind text targs =>
      cases hcall
      unfold CSE.transfer
      rw [hcode]
      exact transferSetResUnknownHolds hholds
-- Lean: `S` is the port's external-call specification (`external_call` is a parameter of
-- Events.v); the register positivity premises are P3.
theorem transfer_builtin_holds {S : ExtSpec} :
    ∀ (ge : RTL.genv) f pc ef args res pc' rs sp m vargs t vres m' valu n dm vapprox ae am bc
      (rm : romem),
    (∀ r, r ∈ params_of_builtin_args args → 0 < r) → (∀ r, r ∈ params_of_builtin_res res → 0 < r) →
    (f.fn_code ! pc) = some (.Ibuiltin ef args res pc') →
    Events.eval_builtin_args ge (fun r => rs#r) (.Vptr sp Ptrofs.zero) m args vargs →
    Events.external_call S ef ge vargs m t vres m' →
    numbering_holds valu ge (.Vptr sp Ptrofs.zero) rs m n →
    (vapprox !! pc) = VA.t'.State ae am →
    ematch bc rs ae → romatch bc m rm → mmatch bc m am →
    genv_match bc ge → bc sp = .BCstack →
    ∃ valu',
       numbering_holds valu' ge (.Vptr sp Ptrofs.zero) (regmap_setres res vres rs) m'
                             (CSE.transfer f dm vapprox pc n) := by
  intro ge f pc ef args res pc' rs sp m vargs t vres m' valu n dm vapprox ae am bc rm
    hargsPos hresPos hcode hargs hcall hholds happrox henv hro hmm hgenv hstack
  replace hargs := hargs
  apply transferBuiltinHolds hargsPos hresPos hcode hargs hcall hholds
  intro size align hef
  subst hef
  simp only [Events.external_call] at hcall
  cases hcall with
  | extcall_memcpy_sem_intro dstBlock dstOfs srcBlock srcOfs _ bytes _
      halign hsize hdiv hsrcAlign hdstAlign hdisjoint hbytes hstore =>
      cases hargs with
      | list_forall2_cons dstArg rest _ _ hdstEval hrest =>
          cases hrest with
          | list_forall2_cons srcArg tail _ _ hsrcEval htail =>
              cases htail
              have hdstMatch := ValueAnalysis.aaddr_arg_sound_1
                _ _ _ _ _ _ _ _ _ _ _ henv hro hmm hgenv hstack hdstEval
              have hsrcMatch := ValueAnalysis.aaddr_arg_sound_1
                _ _ _ _ _ _ _ _ _ _ _ henv hro hmm hgenv hstack hsrcEval
              rw [← happrox] at hdstMatch hsrcMatch
              exact transferMemcpyHoldsOf hresPos hcode hholds
                rfl rfl hdstMatch hsrcMatch hgenv hgenv hstack hstack hsize hbytes hstore

/-! Correctness of operator reduction -/

section REDUCE

variable {A : Type}
variable (f : (valnum → Option rhs) → A → List valnum → Option (A × List valnum))
variable {V : Type}
variable (ge : RTL.genv)
variable (sp : val)
variable (rs : RTL.regset)
variable (m : Mem.mem)
variable (sem : A → List val → Option V)
variable (f_sound :
  ∀ eqs valu op args op' args',
  (∀ v rhs, eqs v = some rhs → rhs_eval_to valu ge sp m rhs (valu v)) →
  f eqs op args = some (op', args') →
  sem op' (args'.map valu) = sem op (args.map valu))
variable (n : numbering)
variable (valu : valnum → val)
variable (n_holds : numbering_holds valu ge sp rs m n)

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem reduceRecSound {A B : Type}
    (combine : (valnum → Option rhs) → A → List valnum → Option (A × List valnum))
    (sem : A → List val → B)
    {numbering : numbering} {valuation : valuation} {ge : RTL.genv}
    {sp : val} {regs : RTL.regset} {mem : Mem.mem}
    (hcombine : ∀ {get op args op' args'},
      (∀ value rhs, get value = some rhs →
        rhs_eval_to valuation ge sp mem rhs (valuation value)) →
      combine get op args = some (op', args') →
      sem op' (args'.map valuation) = sem op (args.map valuation))
    (hholds : numbering_holds valuation ge sp regs mem numbering) :
    ∀ {fuel op args op' resultRegs},
      reduce_rec _ combine numbering fuel op args = some (op', resultRegs) →
      sem op' (RTL.regs regs resultRegs) = sem op (args.map valuation) := by
  intro fuel
  induction fuel with
  | zero => intro; simp [reduce_rec]
  | succ fuel ih =>
      intro op args op' resultRegs hreduce
      simp only [reduce_rec] at hreduce
      cases hc : combine (fun value => find_valnum_num value numbering.num_eqs) op args with
      | none => simp [hc] at hreduce
      | some combined =>
          rcases combined with ⟨nextOp, nextArgs⟩
          have hsound := hcombine
            (fun value rhs hfind => findValnumNumSound hfind hholds) hc
          cases hr : reduce_rec _ combine numbering fuel nextOp nextArgs with
          | some recursive =>
              rcases recursive with ⟨finalOp, finalRegs⟩
              simp [hc, hr] at hreduce
              rcases hreduce with ⟨rfl, rfl⟩
              exact (ih hr).trans hsound
          | none =>
              cases hregs : regs_valnums numbering nextArgs with
              | none => simp [hc, hr, hregs] at hreduce
              | some regs' =>
                  simp [hc, hr, hregs] at hreduce
                  rcases hreduce with ⟨rfl, rfl⟩
                  rw [regsValnumsSound hholds hregs]
                  exact hsound
include f_sound n_holds in
theorem reduce_rec_sound :
    ∀ niter op args op' rl' res,
    reduce_rec _ f n niter op args = some (op', rl') →
    sem op (args.map valu) = some res →
    sem op' (rs##rl') = some res := by
  intro niter op args op' rl' res hred hsem
  rw [← hsem]
  exact reduceRecSound f sem (fun hget hf => f_sound _ _ _ _ _ _ hget hf) n_holds hred

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem reduceSound {A B : Type}
    (combine : (valnum → Option rhs) → A → List valnum → Option (A × List valnum))
    (sem : A → List val → B)
    {numbering : numbering} {valuation : valuation} {ge : RTL.genv}
    {sp : val} {regs : RTL.regset} {mem : Mem.mem}
    (hcombine : ∀ {get op args op' args'},
      (∀ value rhs, get value = some rhs →
        rhs_eval_to valuation ge sp mem rhs (valuation value)) →
      combine get op args = some (op', args') →
      sem op' (args'.map valuation) = sem op (args.map valuation))
    (hholds : numbering_holds valuation ge sp regs mem numbering)
    {op : A} {sourceRegs : List reg} {values : List valnum}
    {op' : A} {targetRegs : List reg}
    (hreduce : reduce _ combine numbering op sourceRegs values = (op', targetRegs))
    (hvalues : values.map valuation = RTL.regs regs sourceRegs) :
    sem op' (RTL.regs regs targetRegs) = sem op (RTL.regs regs sourceRegs) := by
  unfold reduce at hreduce
  cases hr : reduce_rec _ combine numbering 4 op values with
  | none =>
      simp [hr] at hreduce
      rcases hreduce with ⟨rfl, rfl⟩
      rfl
  | some reduced =>
      rcases reduced with ⟨finalOp, finalRegs⟩
      simp [hr] at hreduce
      rcases hreduce with ⟨rfl, rfl⟩
      exact (reduceRecSound combine sem hcombine hholds hr).trans (congrArg (sem op) hvalues)
include f_sound n_holds in
theorem reduce_sound :
    ∀ op rl vl op' rl' res,
    reduce _ f n op rl vl = (op', rl') →
    vl.map valu = rs##rl →
    sem op rs##rl = some res →
    sem op' rs##rl' = some res := by
  intro op rl vl op' rl' res hred hvl hsem
  rw [← hsem]
  exact reduceSound f sem (fun hget hf => f_sound _ _ _ _ _ _ hget hf) n_holds hred hvl

end REDUCE

section REDUCELD

variable {A : Type}
variable (f : (valnum → Option rhs) → A → List valnum → Option (A × List valnum))
variable (ge : RTL.genv)
variable (sp : val)
variable (rs : RTL.regset)
variable (m : Mem.mem)
variable (sem : A → List val → Option val)
variable (f_sound :
  ∀ eqs valu op args op' args' r,
  (∀ v rhs, eqs v = some rhs → rhs_eval_to valu ge sp m rhs (valu v)) →
  f eqs op args = some (op', args') →
  sem op (args.map valu) = some r →
  ∃ r',
  sem op' (args'.map valu) = some r' ∧ Val.lessdef r r')
variable (n : numbering)
variable (valu : valnum → val)
variable (n_holds : numbering_holds valu ge sp rs m n)

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem reduceRecLessdefSound {A : Type}
    (combine : (valnum → Option rhs) → A → List valnum → Option (A × List valnum))
    (sem : A → List val → Option val)
    {numbering : numbering} {valuation : valuation} {ge : RTL.genv}
    {sp : val} {regs : RTL.regset} {mem : Mem.mem}
    (hcombine : ∀ {get op args op' args' result},
      (∀ value rhs, get value = some rhs →
        rhs_eval_to valuation ge sp mem rhs (valuation value)) →
      combine get op args = some (op', args') →
      sem op (args.map valuation) = some result →
      ∃ result', sem op' (args'.map valuation) = some result' ∧
        Val.lessdef result result')
    (hholds : numbering_holds valuation ge sp regs mem numbering) :
    ∀ {fuel op args op' resultRegs result},
      reduce_rec _ combine numbering fuel op args = some (op', resultRegs) →
      sem op (args.map valuation) = some result →
      ∃ result', sem op' (RTL.regs regs resultRegs) = some result' ∧
        Val.lessdef result result' := by
  intro fuel
  induction fuel with
  | zero => intro; simp [reduce_rec]
  | succ fuel ih =>
      intro op args op' resultRegs result hreduce heval
      simp only [reduce_rec] at hreduce
      cases hc : combine (fun value => find_valnum_num value numbering.num_eqs) op args with
      | none => simp [hc] at hreduce
      | some combined =>
          rcases combined with ⟨nextOp, nextArgs⟩
          have hsound := hcombine
            (fun value rhs hfind => findValnumNumSound hfind hholds) hc heval
          obtain ⟨nextResult, hnextEval, hless⟩ := hsound
          cases hr : reduce_rec _ combine numbering fuel nextOp nextArgs with
          | some recursive =>
              rcases recursive with ⟨finalOp, finalRegs⟩
              simp [hc, hr] at hreduce
              rcases hreduce with ⟨rfl, rfl⟩
              obtain ⟨finalResult, hfinal, hless'⟩ := ih hr hnextEval
              exact ⟨finalResult, hfinal, (Val.lessdef_trans _ _ _ hless hless')⟩
          | none =>
              cases hregs : regs_valnums numbering nextArgs with
              | none => simp [hc, hr, hregs] at hreduce
              | some regs' =>
                  simp [hc, hr, hregs] at hreduce
                  rcases hreduce with ⟨rfl, rfl⟩
                  rw [regsValnumsSound hholds hregs]
                  exact ⟨nextResult, hnextEval, hless⟩
include f_sound n_holds in
theorem reduce_rec_lessdef_sound :
    ∀ niter op args op' rl' r,
    reduce_rec _ f n niter op args = some (op', rl') →
    sem op (args.map valu) = some r →
    ∃ r',
    sem op' (rs##rl') = some r' ∧ Val.lessdef r r' := by
  intro _ _ _ _ _ _ hred hsem
  obtain ⟨r', A, B⟩ := reduceRecLessdefSound f sem (fun hget hf hs =>
      let ⟨r', A, B⟩ := f_sound _ _ _ _ _ _ _ hget hf hs
      ⟨r', A, B⟩) n_holds hred hsem
  exact ⟨r', A, B⟩

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem reduceLessdefSound {A : Type}
    (combine : (valnum → Option rhs) → A → List valnum → Option (A × List valnum))
    (sem : A → List val → Option val)
    {numbering : numbering} {valuation : valuation} {ge : RTL.genv}
    {sp : val} {regs : RTL.regset} {mem : Mem.mem}
    (hcombine : ∀ {get op args op' args' result},
      (∀ value rhs, get value = some rhs →
        rhs_eval_to valuation ge sp mem rhs (valuation value)) →
      combine get op args = some (op', args') →
      sem op (args.map valuation) = some result →
      ∃ result', sem op' (args'.map valuation) = some result' ∧
        Val.lessdef result result')
    (hholds : numbering_holds valuation ge sp regs mem numbering)
    {op : A} {sourceRegs : List reg} {values : List valnum}
    {op' : A} {targetRegs : List reg} {result : val}
    (hreduce : reduce _ combine numbering op sourceRegs values = (op', targetRegs))
    (hvalues : values.map valuation = RTL.regs regs sourceRegs)
    (heval : sem op (RTL.regs regs sourceRegs) = some result) :
    ∃ result', sem op' (RTL.regs regs targetRegs) = some result' ∧
      Val.lessdef result result' := by
  unfold reduce at hreduce
  cases hr : reduce_rec _ combine numbering 4 op values with
  | none =>
      simp [hr] at hreduce
      rcases hreduce with ⟨rfl, rfl⟩
      exact ⟨result, heval, .lessdef_refl _⟩
  | some reduced =>
      rcases reduced with ⟨finalOp, finalRegs⟩
      simp [hr] at hreduce
      rcases hreduce with ⟨rfl, rfl⟩
      apply reduceRecLessdefSound combine sem hcombine hholds hr
      simpa [hvalues] using heval
include f_sound n_holds in
theorem reduce_lessdef_sound :
    ∀ op rl vl op' rl' r,
    reduce _ f n op rl vl = (op', rl') →
    vl.map valu = rs##rl →
    sem op rs##rl = some r →
    ∃ r', sem op' rs##rl' = some r' ∧ Val.lessdef r r' := by
  intro _ _ _ _ _ _ hred hvl hsem
  obtain ⟨r', A, B⟩ := reduceLessdefSound f sem (fun hget hf hs =>
      let ⟨r', A, B⟩ := f_sound _ _ _ _ _ _ _ hget hf hs
      ⟨r', A, B⟩) n_holds hred hvl hsem
  exact ⟨r', A, B⟩

end REDUCELD

-- Lean: the instances of the reduction lemmas for `combine_op`, `combine_addr`, `combine_cond`
-- (Rocq: inline in `transf_step_correct`).
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem reduceOpSound {numbering : numbering} {valuation : valuation}
    {ge : RTL.genv} {sp : val} {regs : RTL.regset} {mem : Mem.mem}
    (hholds : numbering_holds valuation ge sp regs mem numbering)
    {op op' : operation} {sourceRegs targetRegs : List reg} {values : List valnum}
    {result : val}
    (hreduce : reduce _ CombineOp.combine_op numbering op sourceRegs values = (op', targetRegs))
    (hvalues : values.map valuation = RTL.regs regs sourceRegs)
    (heval : eval_operation ge sp op (RTL.regs regs sourceRegs) mem = some result) :
    ∃ result', eval_operation ge sp op' (RTL.regs regs targetRegs) mem = some result' ∧
      Val.lessdef result result' :=
  reduceLessdefSound CombineOp.combine_op
    (fun op args => eval_operation ge sp op args mem)
    (fun getSound hcombine heval => by
      obtain ⟨r', A, B⟩ := CombineOpproof.combine_op_sound getSound _ _ _ _ _ hcombine heval
      exact ⟨r', A, B⟩)
    hholds hreduce hvalues heval
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem reduceAddrSound {numbering : numbering} {valuation : valuation}
    {ge : RTL.genv} {sp : val} {regs : RTL.regset} {mem : Mem.mem}
    (hholds : numbering_holds valuation ge sp regs mem numbering)
    {addr addr' : addressing} {sourceRegs targetRegs : List reg} {values : List valnum}
    (hreduce : reduce _ CombineOp.combine_addr numbering addr sourceRegs values =
      (addr', targetRegs))
    (hvalues : values.map valuation = RTL.regs regs sourceRegs) :
    eval_addressing ge sp addr' (RTL.regs regs targetRegs) =
      eval_addressing ge sp addr (RTL.regs regs sourceRegs) :=
  reduceSound CombineOp.combine_addr
    (fun addr args => eval_addressing ge sp addr args)
    (fun getSound hcombine =>
      CombineOpproof.combine_addr_sound (m := mem) getSound _ _ _ _ hcombine)
    hholds hreduce hvalues
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem reduceCondSound {numbering : numbering} {valuation : valuation}
    {ge : RTL.genv} {sp : val} {regs : RTL.regset} {mem : Mem.mem}
    (hholds : numbering_holds valuation ge sp regs mem numbering)
    {cond cond' : condition} {sourceRegs targetRegs : List reg} {values : List valnum}
    (hreduce : reduce _ CombineOp.combine_cond numbering cond sourceRegs values =
      (cond', targetRegs))
    (hvalues : values.map valuation = RTL.regs regs sourceRegs) :
    eval_condition cond' (RTL.regs regs targetRegs) mem =
      eval_condition cond (RTL.regs regs sourceRegs) mem :=
  reduceSound CombineOp.combine_cond
    (fun cond args => eval_condition cond args mem)
    (fun getSound hcombine => CombineOpproof.combine_cond_sound getSound _ _ _ _ hcombine)
    hholds hreduce hvalues
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem numberingGeHolds {upper lower : numbering} {ge : RTL.genv}
    {sp : val} {regs : RTL.regset} {mem : Mem.mem}
    (hge : Numbering.ge upper lower)
    (hlower : ∃ valuation, numbering_holds valuation ge sp regs mem lower) :
    ∃ valuation, numbering_holds valuation ge sp regs mem upper := by
  rcases hlower with ⟨valuation, hholds⟩
  exact ⟨valuation, hge valuation ge sp regs mem hholds⟩
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem analyzeEdge {fn : RTL.function} {definitions : defmap}
    {approx : PMap VA.t} {solution : PMap numbering}
    (hanalyze : CSE.analyze fn definitions approx = some solution)
    {pc succ : RTL.node} {instr : RTL.instruction}
    (hcode : fn.fn_code.get pc = some instr)
    (hsucc : succ ∈ RTL.successors_instr instr) :
    Numbering.ge (solution.get succ)
      (CSE.transfer fn definitions approx pc (solution.get pc)) :=
  Kildall.BBlock_solver.fixpoint_solution Numbering.LAT fn.fn_code
    RTL.successors_instr (CSE.transfer fn definitions approx) fn.fn_entrypoint
    solution pc instr succ hanalyze hcode hsucc
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem analyzeEntry {fn : RTL.function} {definitions : defmap}
    {approx : PMap VA.t} {solution : PMap numbering}
    (hanalyze : CSE.analyze fn definitions approx = some solution) :
    solution.get fn.fn_entrypoint = empty_numbering :=
  Kildall.BBlock_solver.fixpoint_entry Numbering.LAT fn.fn_code
    RTL.successors_instr (CSE.transfer fn definitions approx) fn.fn_entrypoint solution hanalyze
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem analysisCorrect1 {fn : RTL.function} {definitions : defmap}
    {approx : PMap VA.t} {solution : PMap numbering}
    (hanalyze : CSE.analyze fn definitions approx = some solution)
    {ge : RTL.genv} {sp : val} {regs : RTL.regset} {mem : Mem.mem}
    {pc succ : RTL.node} {instr : RTL.instruction}
    (hcode : fn.fn_code.get pc = some instr)
    (hsucc : succ ∈ RTL.successors_instr instr)
    (htransfer : ∃ valuation,
      numbering_holds valuation ge sp regs mem
        (CSE.transfer fn definitions approx pc (solution.get pc))) :
    ∃ valuation, numbering_holds valuation ge sp regs mem (solution.get succ) :=
  numberingGeHolds (analyzeEdge hanalyze hcode hsucc) htransfer
/-- The numberings associated to each instruction by the static analysis
  are inductively satisfiable, in the following sense: the numbering
  at the function entry point is satisfiable, and for any RTL execution
  from `pc` to `pc'`, satisfiability at `pc` implies
  satisfiability at `pc'`. -/
theorem analysis_correct_1 :
    ∀ ge sp rs m f dm vapprox approx pc pc' i,
    CSE.analyze f dm vapprox = some approx →
    (f.fn_code ! pc) = some i → pc' ∈ successors_instr i →
    (∃ valu, numbering_holds valu ge sp rs m (CSE.transfer f dm vapprox pc (approx !! pc))) →
    (∃ valu, numbering_holds valu ge sp rs m (approx !! pc')) :=
  fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => analysisCorrect1 h1 h2 h3 h4

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem analysisCorrectEntry {fn : RTL.function} {definitions : defmap}
    {approx : PMap VA.t} {solution : PMap numbering}
    (hanalyze : CSE.analyze fn definitions approx = some solution)
    (ge : RTL.genv) (sp : val) (regs : RTL.regset) (mem : Mem.mem) :
    ∃ valuation,
      numbering_holds valuation ge sp regs mem (solution.get fn.fn_entrypoint) := by
  have hentry := analyzeEntry hanalyze
  rw [hentry]
  exact ⟨fun _ => .Vundef, empty_numbering_holds _ ge sp regs mem⟩
theorem analysis_correct_entry :
    ∀ ge sp rs m f dm vapprox approx,
    CSE.analyze f dm vapprox = some approx →
    ∃ valu, numbering_holds valu ge sp rs m (approx !! f.fn_entrypoint) :=
  fun ge sp rs m _ _ _ _ h => analysisCorrectEntry h ge sp rs m

/-! # Semantic preservation -/

section PRESERVATION

variable {prog tprog : RTL.program}
variable (TRANSF : match_prog prog tprog)

local notation "ge" => Globalenvs.Genv.globalenv prog
local notation "tge" => Globalenvs.Genv.globalenv tprog

-- Lean: the port's RTL semantics takes the external-call specification `S`; the register
-- positivity of the source program (P3) is the hypothesis `hpositive`.
variable (S : ExtSpec) (hS : S.Properties)
variable (hpositive : ProgramPositive prog)
-- Lean: node positivity of the program (P3 premise of `ValueAnalysis.sound_step_base`).
variable (POS : ValueAnalysis.genv_nodes_positive (Globalenvs.Genv.globalenv prog))

include TRANSF in
theorem symbols_preserved :
    ∀ (s : ident), Globalenvs.Genv.find_symbol tge s = Globalenvs.Genv.find_symbol ge s :=
  Globalenvs.Genv.find_symbol_match TRANSF

include TRANSF in
theorem senv_preserved :
    Globalenvs.Senv.equiv (Globalenvs.Genv.to_senv ge) (Globalenvs.Genv.to_senv tge) :=
  Globalenvs.Genv.senv_match TRANSF

include TRANSF in
theorem functions_translated :
    ∀ (v : val) (f : RTL.fundef),
    Globalenvs.Genv.find_funct ge v = some f →
    ∃ cu tf, Globalenvs.Genv.find_funct tge v = some tf
               ∧ CSE.transf_fundef (prog_defmap cu) (ValueAnalysis.romem_for cu) f = .OK tf
               ∧ CompCert.Linking.linkorder cu prog :=
  Globalenvs.Genv.find_funct_match TRANSF

include TRANSF in
theorem funct_ptr_translated :
    ∀ (b : block) (f : RTL.fundef),
    Globalenvs.Genv.find_funct_ptr ge b = some f →
    ∃ cu tf, Globalenvs.Genv.find_funct_ptr tge b = some tf
               ∧ CSE.transf_fundef (prog_defmap cu) (ValueAnalysis.romem_for cu) f = .OK tf
               ∧ CompCert.Linking.linkorder cu prog :=
  Globalenvs.Genv.find_funct_ptr_match TRANSF

-- Lean: the symbol environments are equal (stronger than Rocq's `Senv.equiv`): the port's
-- external-call hypothesis `S.Properties` has no symbol-preservation property (Rocq's
-- `ec_symbols_preserved`), so external calls are transported along this equality.
private theorem senvPreserved {program target : RTL.program}
    (hprog : match_prog program target) :
    Globalenvs.Genv.to_senv (Globalenvs.Genv.globalenv target) =
      Globalenvs.Genv.to_senv (Globalenvs.Genv.globalenv program) := by
  obtain ⟨hs, hn⟩ := SenvEq.add_globals_symb (fun a b h => h.1) _ _ hprog.1
    (Globalenvs.Genv.empty_genv program.prog_public)
    (Globalenvs.Genv.empty_genv target.prog_public) rfl rfl
  have E := senv_preserved hprog
  refine SenvEq.senv_ext (funext E.1) (funext E.2.1) ?_ (funext E.2.2) hn.symm
  funext b
  show Globalenvs.Genv.invert_symbol (Globalenvs.Genv.globalenv target) b =
    Globalenvs.Genv.invert_symbol (Globalenvs.Genv.globalenv program) b
  unfold Globalenvs.Genv.invert_symbol
  rw [show (Globalenvs.Genv.globalenv target).genv_symb =
    (Globalenvs.Genv.globalenv program).genv_symb from hs.symm]

-- Lean: `funct_ptr_translated` and `functions_translated` for explicit programs, with the
-- translation relation `TransfFd`.
private theorem functionPtrTranslated {program target : RTL.program}
    (hprog : match_prog program target) {block : block} {fd : RTL.fundef}
    (hfind : Globalenvs.Genv.find_funct_ptr (Globalenvs.Genv.globalenv program) block = some fd) :
    ∃ targetFd,
      Globalenvs.Genv.find_funct_ptr (Globalenvs.Genv.globalenv target) block = some targetFd ∧
      TransfFd program fd targetFd := by
  obtain ⟨cu, tf, A, B, C⟩ := funct_ptr_translated hprog _ _ hfind
  exact ⟨tf, A, cu, C, B⟩

private theorem functionsTranslated {program target : RTL.program}
    (hprog : match_prog program target) {value : val} {fd : RTL.fundef}
    (hfind : Globalenvs.Genv.find_funct (Globalenvs.Genv.globalenv program) value = some fd) :
    ∃ targetFd,
      Globalenvs.Genv.find_funct (Globalenvs.Genv.globalenv target) value = some targetFd ∧
      TransfFd program fd targetFd := by
  obtain ⟨cu, tf, A, B, C⟩ := functions_translated hprog _ _ hfind
  exact ⟨tf, A, cu, C, B⟩

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem transfFunctionFields {definitions : defmap} {romem : romem}
    {fn target : RTL.function} (htrans : CSE.transf_function definitions romem fn = .OK target) :
    target.fn_sig = fn.fn_sig ∧ target.fn_params = fn.fn_params ∧
      target.fn_stacksize = fn.fn_stacksize ∧ target.fn_entrypoint = fn.fn_entrypoint ∧
      ∃ approxs, CSE.analyze fn definitions (vanalyze romem fn) = some approxs ∧
        target.fn_code = CSE.transf_code definitions approxs fn.fn_code := by
  unfold CSE.transf_function at htrans
  cases ha : CSE.analyze fn definitions (vanalyze romem fn) with
  | none => simp [ha] at htrans
  | some approxs =>
      simp [ha] at htrans
      subst target
      exact ⟨rfl, rfl, rfl, rfl, approxs, rfl, rfl⟩
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem sigPreserved {definitions : defmap} {romem : romem}
    {fd target : RTL.fundef} (htrans : CSE.transf_fundef definitions romem fd = .OK target) :
    RTL.funsig target = RTL.funsig fd := by
  cases fd with
  | External ef =>
      simp only [CSE.transf_fundef, transf_partial_fundef] at htrans
      cases htrans
      rfl
  | Internal fn =>
      simp only [CSE.transf_fundef, transf_partial_fundef] at htrans
      cases ht : CSE.transf_function definitions romem fn with
      | Error message => rw [ht] at htrans; contradiction
      | OK targetFn =>
          rw [ht] at htrans
          cases htrans
          exact (transfFunctionFields ht).1
-- Lean: `sig_preserved` for the translation in some compilation unit.
private theorem sigTransfFd {p : RTL.program} {fd tfd : RTL.fundef} (h : TransfFd p fd tfd) :
    RTL.funsig tfd = RTL.funsig fd := by
  obtain ⟨_, _, h⟩ := h
  exact sigPreserved h
theorem sig_preserved :
    ∀ dm rm f tf, CSE.transf_fundef dm rm f = .OK tf → funsig tf = funsig f :=
  fun _ _ _ _ h => sigPreserved h

def transf_function' (f : RTL.function) (cu : RTL.program) (approxs : PMap.t numbering) :
    RTL.function :=
  function.mkfunction
    f.fn_sig
    f.fn_params
    f.fn_stacksize
    (CSE.transf_code (prog_defmap cu) approxs f.fn_code)
    f.fn_entrypoint

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem transfCodeAt {definitions : defmap} {approxs : PMap numbering}
    {code : RTL.code} {pc : RTL.node} {instr : RTL.instruction}
    (hcode : code.get pc = some instr) :
    (CSE.transf_code definitions approxs code).get pc =
      some (CSE.transf_instr definitions (approxs.get pc) instr) := by
  unfold CSE.transf_code
  rw [Maps.PTree.gmap, hcode]
  rfl
-- Lean: `transf_function'` at a node (Rocq: the `TransfInstr` tactic).
private theorem transfFunctionAt {fn : RTL.function} {cu : RTL.program}
    {approxs : PMap numbering} {pc : RTL.node} {instr : RTL.instruction}
    (hcode : fn.fn_code.get pc = some instr) :
    (transf_function' fn cu approxs).fn_code.get pc =
      some (CSE.transf_instr (prog_defmap cu) (approxs.get pc) instr) := by
  unfold transf_function'
  exact transfCodeAt hcode

-- Lean: the successful `transf_function` is `transf_function'` of the analysis.
private theorem transfFunctionSuccess {cu : RTL.program}
    {fn target : RTL.function}
    (htrans : CSE.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn = .OK target) :
    ∃ approxs, CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs ∧
      target = transf_function' fn cu approxs := by
  unfold CSE.transf_function at htrans
  cases hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) with
  | none => simp [hanalyze] at htrans
  | some approxs =>
      simp [hanalyze] at htrans
      subst target
      exact ⟨approxs, rfl, rfl⟩

def regs_lessdef (rs1 rs2 : RTL.regset) : Prop :=
  ∀ r, Val.lessdef (rs1#r) (rs2#r)

-- Lean: the previous port's relation (over the port's `Val.lessdef`, Registers.lean's
-- `regs_lessdef`), used by the private lemmas below; `regs_lessdef_iff` relates the two.
private abbrev RegsLessdef := Registers.regs_lessdef

-- Lean: Rocq's `regs_lessdef` is the previous port's relation.
private theorem regs_lessdef_iff {rs1 rs2 : RTL.regset} :
    regs_lessdef rs1 rs2 ↔ RegsLessdef rs1 rs2 :=
  Iff.rfl

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem regsLessdefRefl (regs : RTL.regset) : RegsLessdef regs regs :=
  fun _ => .lessdef_refl _
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem regsLessdefRegs {source target : RTL.regset}
    (h : RegsLessdef source target) (regs : List reg) :
    Val.lessdef_list (RTL.regs source regs) (RTL.regs target regs) :=
  (Registers.regs_lessdef_regs _ _ h regs)
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem setRegLessdef {source target : RTL.regset} {reg : reg}
    {value targetValue : val} (hregs : RegsLessdef source target)
    (hvalue : Val.lessdef value targetValue) :
    RegsLessdef (source.set reg value) (target.set reg targetValue) :=
  Registers.set_reg_lessdef _ _ _ _ _ (hvalue) hregs
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem setResLessdef {source target : RTL.regset} {res : builtin_res reg}
    {value targetValue : val} (hregs : RegsLessdef source target)
    (hvalue : Val.lessdef value targetValue) :
    RegsLessdef (regmap_setres res value source)
      (regmap_setres res targetValue target) :=
  Registers.set_res_lessdef _ _ _ _ _ (hvalue) hregs
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem initRegsLessdef (params : List reg) {values targetValues : List val}
    (hvalues : Val.lessdef_list values targetValues) :
    RegsLessdef (RTL.init_regs values params) (RTL.init_regs targetValues params) := by
  induction params generalizing values targetValues with
  | nil => simpa [RTL.init_regs] using regsLessdefRefl (PMap.init Vundef)
  | cons param params ih =>
      cases values with
      | nil => cases targetValues <;> cases hvalues; exact regsLessdefRefl _
      | cons value values =>
          cases targetValues with
          | nil => cases hvalues
          | cons targetValue targetValues =>
              cases hvalues with
              | lessdef_list_cons hvalue htail => exact setRegLessdef (ih htail) hvalue
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem regmapOptgetLessdef {source target : RTL.regset}
    (hregs : RegsLessdef source target) (reg : Option reg) (default : val) :
    Val.lessdef (regmap_optget reg default source)
      (regmap_optget reg default target) := by
  cases reg with
  | none => exact .lessdef_refl _
  | some reg => exact (hregs reg)
theorem regs_lessdef_regs :
    ∀ rs1 rs2, regs_lessdef rs1 rs2 →
    ∀ rl, Val.lessdef_list rs1##rl rs2##rl :=
  fun _ _ h rl => regsLessdefRegs (regs_lessdef_iff.mp h) rl

theorem set_reg_lessdef :
    ∀ r v1 v2 rs1 rs2,
    Val.lessdef v1 v2 → regs_lessdef rs1 rs2 → regs_lessdef (rs1#r <- v1) (rs2#r <- v2) :=
  fun _ _ _ _ _ hv hrs => regs_lessdef_iff.mpr
    (setRegLessdef (regs_lessdef_iff.mp hrs) hv)

theorem init_regs_lessdef :
    ∀ rl vl1 vl2,
    Val.lessdef_list vl1 vl2 →
    regs_lessdef (init_regs vl1 rl) (init_regs vl2 rl) :=
  fun rl _ _ h => regs_lessdef_iff.mpr
    (initRegsLessdef rl (h))

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem lessdefEqOfNeUndef {source target : val}
    (h : Val.lessdef source target) (hne : source ≠ .Vundef) : source = target := by
  cases h with
  | lessdef_refl => rfl
  | lessdef_undef => contradiction
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem findFunctionTranslated {program target : RTL.program}
    (hprog : match_prog program target)
    {fn : Sum reg ident} {regs targetRegs : RTL.regset} {fd : RTL.fundef}
    (hfind : RTL.find_function (Globalenvs.Genv.globalenv program) fn regs = some fd)
    (hregs : RegsLessdef regs targetRegs) :
    ∃ targetFd,
      RTL.find_function (Globalenvs.Genv.globalenv target) fn targetRegs = some targetFd ∧
      TransfFd program fd targetFd := by
  cases fn with
  | inr id =>
      simp only [RTL.find_function] at hfind ⊢
      rw [symbols_preserved hprog id]
      cases hs : Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv program) id with
      | none => simp [hs] at hfind
      | some block =>
          rw [hs] at hfind
          exact functionPtrTranslated hprog hfind
  | inl reg =>
      simp only [RTL.find_function] at hfind ⊢
      have hsourceNe : regs.get reg ≠ .Vundef := by
        intro heq
        rw [heq] at hfind
        simp [Globalenvs.Genv.find_funct] at hfind
      have heq : targetRegs.get reg = regs.get reg :=
        (lessdefEqOfNeUndef ((hregs reg)) hsourceNe).symm
      rw [heq]
      exact functionsTranslated hprog hfind
include TRANSF in
theorem find_function_translated :
    ∀ ros rs fd rs',
    find_function ge ros rs = some fd →
    regs_lessdef rs rs' →
    ∃ cu tfd, find_function tge ros rs' = some tfd
                ∧ CSE.transf_fundef (prog_defmap cu) (ValueAnalysis.romem_for cu) fd = .OK tfd
                ∧ CompCert.Linking.linkorder cu prog := by
  intro ros rs fd rs' h1 h2
  obtain ⟨tfd, A, cu, B, C⟩ := findFunctionTranslated TRANSF h1 (regs_lessdef_iff.mp h2)
  exact ⟨cu, tfd, A, C, B⟩

/-- The proof of semantic preservation is a simulation argument using
  diagrams of the following form:
<<
           st1 --------------- st2
            |                   |
           t|                   |t
            |                   |
            v                   v
           st1'--------------- st2'
>>
  Left: RTL execution in the original program.  Right: RTL execution in
  the optimized program.  Precondition (top) and postcondition (bottom):
  agreement between the states, including the fact that
  the numbering at `pc` (returned by the static analysis) is satisfiable. -/
def analyze (cu : RTL.program) (f : RTL.function) :=
  CSE.analyze f (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) f)

-- Lean: the source program is an explicit parameter (a local notation cannot appear in the
-- parameters of an inductive); the positivity premises `FunctionPositive f`, `StackPtrPositive sp`
-- (P3) come first.
inductive match_stackframes (prog : RTL.program) : List RTL.stackframe → List RTL.stackframe → Prop where
  | match_stackframes_nil :
      match_stackframes prog [] []
  | match_stackframes_cons {res sp pc rs f s rs' s' cu approx} :
      FunctionPositive f → StackPtrPositive sp →
      CompCert.Linking.linkorder cu prog →
      analyze cu f = some approx →
      (∀ v m, ∃ valu, numbering_holds valu (Globalenvs.Genv.globalenv prog) sp (rs#res <- v) m (approx !! pc)) →
      regs_lessdef rs rs' →
      match_stackframes prog s s' →
    match_stackframes prog
      (.Stackframe res f sp pc rs :: s)
      (.Stackframe res (transf_function' f cu approx) sp pc rs' :: s')

inductive match_states (prog : RTL.program) : RTL.state → RTL.state → Prop where
  | match_states_intro {s sp pc rs m s' rs' m' f cu approx} :
      FunctionPositive f → StackPtrPositive sp →
      CompCert.Linking.linkorder cu prog →
      analyze cu f = some approx →
      (∃ valu, numbering_holds valu (Globalenvs.Genv.globalenv prog) sp rs m (approx !! pc)) →
      regs_lessdef rs rs' →
      Mem.extends m m' →
      match_stackframes prog s s' →
      match_states prog (.State s f sp pc rs m)
                   (.State s' (transf_function' f cu approx) sp pc rs' m')
  | match_states_call {s f tf args m s' args' m' cu} :
      FundefPositive f →
      CompCert.Linking.linkorder cu prog →
      match_stackframes prog s s' →
      CSE.transf_fundef (prog_defmap cu) (ValueAnalysis.romem_for cu) f = .OK tf →
      Val.lessdef_list args args' →
      Mem.extends m m' →
      match_states prog (.Callstate s f args m)
                   (.Callstate s' tf args' m')
  | match_states_return {s s' v v' m m'} :
      match_stackframes prog s s' →
      Val.lessdef v v' →
      Mem.extends m m' →
      match_states prog (.Returnstate s v m)
                   (.Returnstate s' v' m')

-- Lean: constructors of `match_states` taking the register agreement as the private `RegsLessdef`
-- (`regs_lessdef_iff`) and the `TransfFd` witness, the forms the proofs below produce.
private theorem ms_state {prog : RTL.program} {s sp pc rs m s' rs' m' f cu approx}
    (h1 : FunctionPositive f) (h2 : StackPtrPositive sp) (hl : CompCert.Linking.linkorder cu prog)
    (h3 : analyze cu f = some approx)
    (h4 : ∃ valu, numbering_holds valu (Globalenvs.Genv.globalenv prog) sp rs m (approx !! pc))
    (h5 : RegsLessdef rs rs') (h6 : Mem.«extends» m m') (h7 : match_stackframes prog s s') :
    match_states prog (.State s f sp pc rs m) (.State s' (transf_function' f cu approx) sp pc rs' m') :=
  .match_states_intro h1 h2 hl h3 h4 (regs_lessdef_iff.mpr h5) h6 h7

private theorem ms_call {prog : RTL.program} {s f tf args m s' args' m'}
    (h1 : FundefPositive f) (h2 : match_stackframes prog s s')
    (h3 : TransfFd prog f tf)
    (h4 : Val.lessdef_list args args') (h5 : Mem.«extends» m m') :
    match_states prog (.Callstate s f args m) (.Callstate s' tf args' m') :=
  .match_states_call h1 h3.choose_spec.1 h2 h3.choose_spec.2 (h4)
    h5

private theorem ms_return {prog : RTL.program} {s s' v v' m m'}
    (h1 : match_stackframes prog s s') (h2 : Val.lessdef v v') (h3 : Mem.«extends» m m') :
    match_states prog (.Returnstate s v m) (.Returnstate s' v' m') :=
  .match_states_return h1 h2 h3

-- Lean: the components of `sound_state_base` at a regular state (Rocq: `inv SOUND`), for any
-- compilation unit `cu` and environment `ge`.
private theorem soundRegularInv {cu : RTL.program} {g : RTL.genv} {stack : List RTL.stackframe}
    {fn : RTL.function} {stackBlock : block} {pc : RTL.node} {regs : RTL.regset} {m : Mem.mem}
    (hsound : ValueAnalysis.sound_state_base cu g
      (RTL.state.State stack fn (Vptr stackBlock Ptrofs.zero) pc regs m)) :
    ∃ bc ae am,
      (ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn) !! pc = VA.State ae am ∧
      ematch bc regs ae ∧ mmatch bc m am ∧
      genv_match bc g ∧ bc stackBlock = BCstack := by
  cases hsound with
  | sound_regular_state _ AN EM _ MM GE SP => exact ⟨_, _, _, AN, EM, MM, GE, SP⟩

-- Lean: Rocq's `aaddr_arg_sound` from `sound_state_base` at the compilation unit `cu`.
private theorem aaddrArgSoundBase {cu : RTL.program} {g : RTL.genv}
    {stack : List RTL.stackframe} {fn : RTL.function} {stackBlock : block} {pc : RTL.node}
    {regs : RTL.regset} {m : Mem.mem} {arg : AST.builtin_arg reg} {b : block} {ofs : Ptrofs}
    (hsound : ValueAnalysis.sound_state_base cu g
      (RTL.state.State stack fn (Vptr stackBlock Ptrofs.zero) pc regs m))
    (heval : Events.eval_builtin_arg (g : Globalenvs.Senv.t)
      (fun r => regs # r) (Vptr stackBlock Ptrofs.zero) m arg (Vptr b ofs)) :
    ∃ bc,
      pmatch bc b ofs (ValueAnalysis.aaddr_arg
        ((ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn) !! pc) arg) ∧
      genv_match bc g ∧ bc stackBlock = BCstack := by
  cases hsound with
  | sound_regular_state _ AN EM RO MM GE SP =>
    rw [AN]
    exact ⟨_, ValueAnalysis.aaddr_arg_sound_1 _ _ _ _ _ _ _ _ _ _ _ EM RO MM GE SP heval, GE, SP⟩

-- Rocq: Ltac TransfInstr := ... (Lean: `transfFunctionAt`).

/-- The proof of simulation is a case analysis over the transition
  in the source code. -/
def eventually := Smallstep.eventually (step S) final_state ge

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateInop (S : ExtSpec) {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset} {mem targetMem : Mem.mem}
    {approxs : PMap numbering}
    (hpositive : FunctionPositive fn) (hsp : StackPtrPositive sp)
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program) sp
      regs mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Inop succ)) :
    ∃ targetState,
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          sp pc targetRegs targetMem) Events.E0 targetState ∧
      match_states program (.State stack fn sp succ regs mem) targetState := by
  have htcode := transfFunctionAt
    (cu := cu) (approxs := approxs) hcode
  have hsatSucc : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program)
      sp regs mem (approxs.get succ) := by
    apply analysisCorrect1 hanalyze hcode (by simp [RTL.successors_instr])
    simpa [CSE.transfer, hcode] using hsat
  refine ⟨.State targetStack (transf_function' fn cu approxs)
      sp succ targetRegs targetMem, ?_, ?_⟩
  · exact .exec_Inop _ _ _ _ _ _ _ (by simpa [CSE.transf_instr] using htcode)
  · exact ms_state hpositive hsp hlink hanalyze hsatSucc hregs hmem hstacks
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem listNthZMem {A : Type} {xs : List A} {index : Int} {value : A}
    (h : list_nth_z xs index = some value) : value ∈ xs := by
  induction xs generalizing index with
  | nil => simp [list_nth_z] at h
  | cons head tail ih =>
      simp only [list_nth_z] at h
      split at h
      · simp_all
      · exact List.mem_cons_of_mem head (ih h)
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateJumptable (S : ExtSpec) {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset} {mem targetMem : Mem.mem}
    {arg : reg} {table : List RTL.node} {index : I32} {approxs : PMap numbering}
    (hpositive : FunctionPositive fn) (hsp : StackPtrPositive sp)
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program) sp
      regs mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Ijumptable arg table))
    (harg : regs.get arg = .Vint index)
    (hnth : list_nth_z table (Wrd.unsigned index) = some succ) :
    ∃ targetState,
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          sp pc targetRegs targetMem) Events.E0 targetState ∧
      match_states program (.State stack fn sp succ regs mem) targetState := by
  have htcode := transfFunctionAt
    (cu := cu) (approxs := approxs) hcode
  have hargTarget : targetRegs.get arg = .Vint index := by
    have hne : regs.get arg ≠ .Vundef := by simp [harg]
    rw [← harg]
    exact (lessdefEqOfNeUndef ((hregs arg)) hne).symm
  have hsatSucc : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program)
      sp regs mem (approxs.get succ) := by
    apply analysisCorrect1 hanalyze hcode (by
      simpa [RTL.successors_instr] using listNthZMem hnth)
    simpa [CSE.transfer, hcode] using hsat
  refine ⟨.State targetStack (transf_function' fn cu approxs)
      sp succ targetRegs targetMem, ?_, ?_⟩
  · exact .exec_Ijumptable _ _ _ _ _ _ _ _ _ _
      (by simpa [CSE.transf_instr] using htcode) hargTarget hnth
  · exact ms_state hpositive hsp hlink hanalyze hsatSucc hregs hmem hstacks
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateIop (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset} {mem targetMem : Mem.mem}
    {op : operation} {args : List reg} {dst : reg} {value : val}
    {approxs : PMap numbering}
    (hpositive : FunctionPositive fn)
    (hsp : StackPtrPositive sp)
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program) sp
      regs mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs)
    (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Iop op args dst succ))
    (heval : eval_operation (Globalenvs.Genv.globalenv program) sp op
      (RTL.regs regs args) mem = some value) :
    ∃ targetValue,
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          sp pc targetRegs targetMem) Events.E0
        (.State targetStack (transf_function' fn cu approxs)
          sp succ (targetRegs.set dst targetValue) targetMem) ∧
      match_states program
        (.State stack fn sp succ (regs.set dst value) mem)
        (.State targetStack (transf_function' fn cu approxs)
          sp succ (targetRegs.set dst targetValue) targetMem) := by
  have hargsPositive : RegsPositive args := by
    have hu := hpositive.uses hcode
    simpa [RTL.instr_uses] using hu
  have hdstPositive : 0 < dst := by
    have hr := hpositive.results hcode
    exact hr dst (by simp [instrResults])
  obtain ⟨valuation, hholds⟩ := hsat
  have hsatSucc : ∃ nextValuation,
      numbering_holds nextValuation (Globalenvs.Genv.globalenv program) sp
        (regs.set dst value) mem (approxs.get succ) := by
    apply analysisCorrect1 hanalyze hcode (by simp [RTL.successors_instr])
    simpa [CSE.transfer, hcode] using
      (addOpHolds hdstPositive hargsPositive hholds heval)
  have htcode := transfFunctionAt
    (cu := cu) (approxs := approxs) hcode
  by_cases htrivial : is_trivial_op op = true
  · obtain ⟨targetValue, htargetEval, hvalue⟩ :=
      eval_operation_lessdef _ _ _ _ _ _ _ _ (regsLessdefRegs hregs args) hmem heval
    have htargetEval' : eval_operation (Globalenvs.Genv.globalenv targetProgram) sp op
        (RTL.regs targetRegs args) targetMem = some targetValue := by
      rw [eval_operation_preserved (symbols_preserved hprog)]
      exact htargetEval
    refine ⟨targetValue, ?_, ?_⟩
    · apply step.exec_Iop
      · simpa [CSE.transf_instr, htrivial] using htcode
      · exact htargetEval'
    · exact ms_state hpositive hsp hlink hanalyze hsatSucc
        (setRegLessdef hregs hvalue) hmem hstacks
  · cases hvalnums : valnum_regs (approxs.get pc) args with
    | mk numbering values =>
      obtain ⟨valuation', hholds', hvalues, _, _, _⟩ :=
        valnumRegsHolds hargsPositive hholds hvalnums
      cases hfind : find_rhs numbering (.Op op values) with
      | some reg =>
          obtain ⟨found, hfoundEval, hfoundLess⟩ := findRhsSound hfind hholds'
          have hfoundEq : found = value := by
            cases hfoundEval with
            | op_eval_to hop =>
                rw [← hvalues] at hop
                rw [heval] at hop
                exact (Option.some.inj hop).symm
          subst found
          have hmoveEval : eval_operation (Globalenvs.Genv.globalenv targetProgram) sp
              .Omove (RTL.regs targetRegs [reg]) targetMem =
                some (targetRegs.get reg) := by
            simp [RTL.regs, eval_operation]
          refine ⟨targetRegs.get reg, ?_, ?_⟩
          · apply step.exec_Iop
            · simpa [CSE.transf_instr, htrivial, hvalnums, hfind] using htcode
            · exact hmoveEval
          · exact ms_state hpositive hsp hlink hanalyze hsatSucc
              (setRegLessdef hregs ((Val.lessdef_trans _ _ _ hfoundLess ((hregs reg))))) hmem hstacks
      | none =>
          cases hreduce : reduce _ CombineOp.combine_op numbering op args values with
          | mk targetOp targetArgs =>
            obtain ⟨reducedValue, hreducedEval, hreducedLess⟩ :=
              reduceOpSound hholds' hreduce hvalues.symm heval
            obtain ⟨targetValue, htargetEval, htargetLess⟩ :=
              eval_operation_lessdef _ _ _ _ _ _ _ _ (regsLessdefRegs hregs targetArgs)
                hmem hreducedEval
            have htargetEval' :
                eval_operation (Globalenvs.Genv.globalenv targetProgram) sp targetOp
                  (RTL.regs targetRegs targetArgs) targetMem = some targetValue := by
              rw [eval_operation_preserved (symbols_preserved hprog)]
              exact htargetEval
            refine ⟨targetValue, ?_, ?_⟩
            · apply step.exec_Iop
              · simpa [CSE.transf_instr, htrivial, hvalnums, hfind, hreduce] using htcode
              · exact htargetEval'
            · exact ms_state hpositive hsp hlink hanalyze hsatSucc
                (setRegLessdef hregs ((Val.lessdef_trans _ _ _ hreducedLess htargetLess))) hmem hstacks
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateIloadOf (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function}
    {stackBlock addressBlock : block} {addressOfs : Ptrofs}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset} {mem targetMem : Mem.mem}
    {chunk : memory_chunk} {addr : addressing} {args : List reg}
    {dst : reg} {value : val} {approxs : PMap numbering}
    {bc : block_classification}
    (hpositive : FunctionPositive fn)
    (hsp : StackPtrPositive (.Vptr stackBlock Ptrofs.zero))
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program)
      (.Vptr stackBlock Ptrofs.zero) regs mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Iload chunk addr args dst succ))
    (haddr : eval_addressing (Globalenvs.Genv.globalenv program)
      (.Vptr stackBlock Ptrofs.zero) addr (RTL.regs regs args) =
      some (.Vptr addressBlock addressOfs))
    (hload : Mem.loadv chunk mem (.Vptr addressBlock addressOfs) = some value)
    (hmatch : pmatch bc addressBlock addressOfs
      (ValueAnalysis.aaddressing
        (vanalyze (ValueAnalysis.romem_for cu) fn |>.get pc) addr args))
    (hgenv : CSEdomain.GenvMatch bc (Globalenvs.Genv.globalenv program))
    (hstack : bc stackBlock = .BCstack) :
    ∃ targetState,
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          (.Vptr stackBlock Ptrofs.zero) pc targetRegs targetMem) Events.E0 targetState ∧
      match_states program (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
        (regs.set dst value) mem) targetState := by
  have hargsPositive : RegsPositive args := by
    have hu := hpositive.uses hcode
    simpa [RTL.instr_uses] using hu
  have hdstPositive : 0 < dst := by
    have hr := hpositive.results hcode
    exact hr dst (by simp [instrResults])
  obtain ⟨valuation, hholds⟩ := hsat
  have hsatSucc : ∃ nextValuation,
      numbering_holds nextValuation (Globalenvs.Genv.globalenv program)
        (.Vptr stackBlock Ptrofs.zero) (regs.set dst value) mem
        (approxs.get succ) := by
    apply analysisCorrect1 hanalyze hcode (by simp [RTL.successors_instr])
    simpa [CSE.transfer, hcode] using
      (addLoadHolds hdstPositive hargsPositive hholds haddr hload
        hmatch hgenv hstack)
  have htcode := transfFunctionAt
    (cu := cu) (approxs := approxs) hcode
  cases hvalnums : valnum_regs (approxs.get pc) args with
  | mk numbering values =>
      obtain ⟨valuation', hholds', hvalues, _, _, _⟩ :=
        valnumRegsHolds hargsPositive hholds hvalnums
      cases hfind : find_rhs numbering (.Load chunk addr values .Ptop) with
      | some reg =>
          obtain ⟨found, hfoundEval, hfoundLess⟩ := findRhsSound hfind hholds'
          have hfoundEq : found = value := by
            cases hfoundEval with
            | load_eval_to hevalAddr hevalLoad =>
                rw [← hvalues] at hevalAddr
                have ha := Option.some.inj (hevalAddr.symm.trans haddr)
                cases ha
                rw [hload] at hevalLoad
                exact (Option.some.inj hevalLoad).symm
          subst found
          have hmoveEval : eval_operation (Globalenvs.Genv.globalenv targetProgram)
              (.Vptr stackBlock Ptrofs.zero) .Omove
              (RTL.regs targetRegs [reg]) targetMem = some (targetRegs.get reg) := by
            simp [RTL.regs, eval_operation]
          refine ⟨.State targetStack (transf_function' fn cu approxs)
              (.Vptr stackBlock Ptrofs.zero) succ
              (targetRegs.set dst (targetRegs.get reg)) targetMem, ?_, ?_⟩
          · exact .exec_Iop _ _ _ _ _ _ _ _ _ _ _
              (by simpa [CSE.transf_instr, hvalnums, hfind] using htcode) hmoveEval
          · exact ms_state hpositive hsp hlink hanalyze hsatSucc
              (setRegLessdef hregs ((Val.lessdef_trans _ _ _ hfoundLess ((hregs reg))))) hmem hstacks
      | none =>
          cases hreduce : reduce _ CombineOp.combine_addr numbering addr args values with
          | mk targetAddr targetArgs =>
              have hreduced : eval_addressing (Globalenvs.Genv.globalenv program)
                  (.Vptr stackBlock Ptrofs.zero) targetAddr
                  (RTL.regs regs targetArgs) = some (.Vptr addressBlock addressOfs) := by
                rw [reduceAddrSound hholds' hreduce hvalues.symm]
                exact haddr
              obtain ⟨targetAddress, htargetAddress, haddressLess⟩ :=
                eval_addressing_lessdef _ _ _ _ _ _ (regsLessdefRegs hregs targetArgs) hreduced
              have htargetAddress' : eval_addressing
                  (Globalenvs.Genv.globalenv targetProgram) (.Vptr stackBlock Ptrofs.zero)
                  targetAddr (RTL.regs targetRegs targetArgs) = some targetAddress := by
                rw [eval_addressing_preserved (symbols_preserved hprog)]
                exact htargetAddress
              obtain ⟨targetValue, htargetLoad, hvalueLess⟩ :=
                Mem.loadv_extends _ _ _ _ _ _ hmem hload haddressLess
              refine ⟨.State targetStack
                  (transf_function' fn cu approxs)
                  (.Vptr stackBlock Ptrofs.zero) succ
                  (targetRegs.set dst targetValue) targetMem, ?_, ?_⟩
              · exact .exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _
                  (by simpa [CSE.transf_instr, hvalnums, hfind, hreduce] using htcode)
                  htargetAddress' htargetLoad
              · exact ms_state hpositive hsp hlink hanalyze hsatSucc
                  (setRegLessdef hregs hvalueLess) hmem hstacks
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateIload (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function}
    {stackBlock addressBlock : block} {addressOfs : Ptrofs}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset} {mem targetMem : Mem.mem}
    {chunk : memory_chunk} {addr : addressing} {args : List reg}
    {dst : reg} {value : val} {approxs : PMap numbering}
    (hpositive : FunctionPositive fn)
    (hsp : StackPtrPositive (.Vptr stackBlock Ptrofs.zero))
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program)
      (.Vptr stackBlock Ptrofs.zero) regs mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Iload chunk addr args dst succ))
    (haddr : eval_addressing (Globalenvs.Genv.globalenv program)
      (.Vptr stackBlock Ptrofs.zero) addr (RTL.regs regs args) =
      some (.Vptr addressBlock addressOfs))
    (hload : Mem.loadv chunk mem (.Vptr addressBlock addressOfs) = some value)
    (hsound : ValueAnalysis.sound_state_base cu (Globalenvs.Genv.globalenv program)
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs mem)) :
    ∃ targetState,
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          (.Vptr stackBlock Ptrofs.zero) pc targetRegs targetMem) Events.E0 targetState ∧
      match_states program (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
        (regs.set dst value) mem) targetState := by
  obtain ⟨bc, ae, am, hanalysis, henv, hmemory, hgenv, hstack⟩ :=
    soundRegularInv hsound
  have hregion := aaddressing_ematch_sound (am := am) henv hgenv hstack haddr
  have hregion' : pmatch bc addressBlock addressOfs
      (ValueAnalysis.aaddressing
        (vanalyze (ValueAnalysis.romem_for cu) fn |>.get pc) addr args) := by
    simpa [vanalyze, hanalysis] using hregion
  exact simulateIloadOf S hprog hpositive hsp hlink hanalyze hsat hregs hmem hstacks
    hcode haddr hload hregion' hgenv hstack
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateIstoreOf (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function}
    {stackBlock storeBlock : block} {storeOfs : Ptrofs}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {mem sourceMem targetMem : Mem.mem} {chunk : memory_chunk}
    {addr : addressing} {args : List reg} {source : reg}
    {approxs : PMap numbering} {bc : block_classification}
    (hpositive : FunctionPositive fn)
    (hsp : StackPtrPositive (.Vptr stackBlock Ptrofs.zero))
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program)
      (.Vptr stackBlock Ptrofs.zero) regs mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Istore chunk addr args source succ))
    (haddr : eval_addressing (Globalenvs.Genv.globalenv program)
      (.Vptr stackBlock Ptrofs.zero) addr (RTL.regs regs args) =
      some (.Vptr storeBlock storeOfs))
    (hstore : Mem.storev chunk mem (.Vptr storeBlock storeOfs)
      (regs.get source) = some sourceMem)
    (hgenv : CSEdomain.GenvMatch bc (Globalenvs.Genv.globalenv program))
    (hstack : bc stackBlock = .BCstack)
    (hsourceMatch : vincl (ValueAnalysis.avalue
        (vanalyze (ValueAnalysis.romem_for cu) fn |>.get pc) source)
        (store_normalized_range chunk) = true →
      vmatch bc (regs.get source) (store_normalized_range chunk))
    (hregionMatch : vincl (ValueAnalysis.avalue
        (vanalyze (ValueAnalysis.romem_for cu) fn |>.get pc) source)
        (store_normalized_range chunk) = true →
      pmatch bc storeBlock storeOfs (ValueAnalysis.aaddressing
        (vanalyze (ValueAnalysis.romem_for cu) fn |>.get pc) addr args))
    (hseparate : ∀ {loadBc : block_classification}
      {loadBlock : block} {loadOfs : Ptrofs} {loadRegion : aptr}
      {loadChunk : memory_chunk},
      CSEdomain.GenvMatch loadBc (Globalenvs.Genv.globalenv program) →
      loadBc stackBlock = .BCstack →
      pmatch loadBc loadBlock loadOfs loadRegion →
      pdisjoint loadRegion (Memdata.size_chunk loadChunk)
        (ValueAnalysis.aaddressing
          (vanalyze (ValueAnalysis.romem_for cu) fn |>.get pc) addr args)
          (Memdata.size_chunk chunk) = true →
      loadBlock ≠ storeBlock ∨
        Ptrofs.unsigned loadOfs + (Memdata.size_chunk loadChunk) ≤ Ptrofs.unsigned storeOfs ∨
        Ptrofs.unsigned storeOfs + (Memdata.size_chunk chunk) ≤ Ptrofs.unsigned loadOfs) :
    ∃ targetMem',
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          (.Vptr stackBlock Ptrofs.zero) pc targetRegs targetMem) Events.E0
        (.State targetStack (transf_function' fn cu approxs)
          (.Vptr stackBlock Ptrofs.zero) succ targetRegs targetMem') ∧
      match_states program (.State stack fn (.Vptr stackBlock Ptrofs.zero)
        succ regs sourceMem)
        (.State targetStack (transf_function' fn cu approxs)
          (.Vptr stackBlock Ptrofs.zero) succ targetRegs targetMem') := by
  have hargsPositive : RegsPositive args := by
    have hu := hpositive.uses hcode
    intro reg hreg
    exact hu reg (by simp [RTL.instr_uses, hreg])
  have hsourcePositive : 0 < source := by
    have hu := hpositive.uses hcode
    exact hu source (by simp [RTL.instr_uses])
  obtain ⟨valuation, hholds⟩ := hsat
  have hkilled := killLoadsAfterStoreHoldsOf hholds hstore hseparate
  have hupdated := addStoreResultHoldsOf hsourcePositive hargsPositive
    hkilled haddr hstore hgenv hstack hsourceMatch hregionMatch
  have hsatSucc : ∃ nextValuation,
      numbering_holds nextValuation (Globalenvs.Genv.globalenv program)
        (.Vptr stackBlock Ptrofs.zero) regs sourceMem (approxs.get succ) := by
    apply analysisCorrect1 hanalyze hcode (by simp [RTL.successors_instr])
    simpa [CSE.transfer, hcode] using hupdated
  have htcode := transfFunctionAt
    (cu := cu) (approxs := approxs) hcode
  cases hvalnums : valnum_regs (approxs.get pc) args with
  | mk numbering values =>
      obtain ⟨valuation', hholds', hvalues, _, _, _⟩ :=
        valnumRegsHolds hargsPositive hholds hvalnums
      cases hreduce : reduce _ CombineOp.combine_addr numbering addr args values with
      | mk targetAddr targetArgs =>
          have hreduced : eval_addressing (Globalenvs.Genv.globalenv program)
              (.Vptr stackBlock Ptrofs.zero) targetAddr
              (RTL.regs regs targetArgs) = some (.Vptr storeBlock storeOfs) := by
            rw [reduceAddrSound hholds' hreduce hvalues.symm]
            exact haddr
          obtain ⟨targetAddress, htargetAddress, haddressLess⟩ :=
            eval_addressing_lessdef _ _ _ _ _ _ (regsLessdefRegs hregs targetArgs) hreduced
          have htargetAddress' : eval_addressing
              (Globalenvs.Genv.globalenv targetProgram) (.Vptr stackBlock Ptrofs.zero)
              targetAddr (RTL.regs targetRegs targetArgs) = some targetAddress := by
            rw [eval_addressing_preserved (symbols_preserved hprog)]
            exact htargetAddress
          obtain ⟨targetMem', htargetStore, hmem'⟩ :=
            Mem.storev_extends _ _ _ _ _ _ _ _ hmem hstore haddressLess ((hregs source))
          refine ⟨targetMem', ?_, ?_⟩
          · exact .exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simpa [CSE.transf_instr, hvalnums, hreduce] using htcode)
              htargetAddress' htargetStore
          · exact ms_state hpositive hsp hlink hanalyze hsatSucc hregs hmem' hstacks
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateIcond (S : ExtSpec) {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc yes no succ : RTL.node} {regs targetRegs : RTL.regset}
    {mem targetMem : Mem.mem} {cond : condition} {args : List reg}
    {branch : Bool} {approxs : PMap numbering}
    (hpositive : FunctionPositive fn) (hsp : StackPtrPositive sp)
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program) sp
      regs mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Icond cond args yes no))
    (heval : eval_condition cond (RTL.regs regs args) mem = some branch)
    (hsucc : succ = if branch then yes else no) :
    ∃ targetState,
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          sp pc targetRegs targetMem) Events.E0 targetState ∧
      match_states program (.State stack fn sp succ regs mem) targetState := by
  have hargsPositive : RegsPositive args := by
    have hu := hpositive.uses hcode
    simpa [RTL.instr_uses] using hu
  obtain ⟨valuation, hholds⟩ := hsat
  cases hvalnums : valnum_regs (approxs.get pc) args with
  | mk numbering values =>
    obtain ⟨valuation', hholds', hvalues, _, _, _⟩ :=
      valnumRegsHolds hargsPositive hholds hvalnums
    have htcode := transfFunctionAt
      (cu := cu) (approxs := approxs) hcode
    have hsatSucc : ∃ nextValuation,
        numbering_holds nextValuation (Globalenvs.Genv.globalenv program) sp
          regs mem (approxs.get succ) := by
      apply analysisCorrect1 hanalyze hcode
      · subst succ
        cases branch <;> simp [RTL.successors_instr]
      · simpa [CSE.transfer, hcode] using ⟨valuation, hholds⟩
    cases hstatic : CombineOp.combine_cond' cond values with
    | some expected =>
        have hbranch : branch = expected := by
          apply CombineOpproof.combine_cond'_sound (valu := valuation') _ _ _ _ hstatic
          rw [← hvalues]
          exact heval
        subst expected
        subst succ
        refine ⟨.State targetStack (transf_function' fn cu approxs)
            sp (if branch then yes else no) targetRegs targetMem, ?_, ?_⟩
        · exact .exec_Inop _ _ _ _ _ _ _
            (by simpa [CSE.transf_instr, hvalnums, hstatic] using htcode)
        · exact ms_state hpositive hsp hlink hanalyze hsatSucc hregs hmem hstacks
    | none =>
        cases hreduce : reduce _ CombineOp.combine_cond numbering cond args values with
        | mk targetCond targetArgs =>
            have hreduced : eval_condition targetCond
                (RTL.regs regs targetArgs) mem = some branch := by
              rw [reduceCondSound hholds' hreduce hvalues.symm]
              exact heval
            have htargetEval : eval_condition targetCond
                (RTL.regs targetRegs targetArgs) targetMem = some branch :=
              eval_condition_lessdef _ _ _ _ _ _ (regsLessdefRegs hregs targetArgs) hmem hreduced
            refine ⟨.State targetStack (transf_function' fn cu approxs)
                sp succ targetRegs targetMem, ?_, ?_⟩
            · exact .exec_Icond _ _ _ _ _ _ _ _ _ _ _ _
                (by simpa [CSE.transf_instr, hvalnums, hstatic, hreduce] using htcode)
                htargetEval hsucc
            · exact ms_state hpositive hsp hlink hanalyze hsatSucc hregs hmem hstacks
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateIreturn (S : ExtSpec) {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn : RTL.function}
    {block : block} {pc : RTL.node} {regs targetRegs : RTL.regset}
    {mem sourceMem targetMem : Mem.mem} {arg : Option reg}
    {approxs : PMap numbering}
    (hpositive : FunctionPositive fn)
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Ireturn arg))
    (hfree : Mem.free mem block 0 fn.fn_stacksize = some sourceMem) :
    ∃ targetMem',
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          (.Vptr block Ptrofs.zero) pc targetRegs targetMem) Events.E0
        (.Returnstate targetStack
          (regmap_optget arg .Vundef targetRegs) targetMem') ∧
      match_states program
        (.Returnstate stack (regmap_optget arg .Vundef regs) sourceMem)
        (.Returnstate targetStack
          (regmap_optget arg .Vundef targetRegs) targetMem') := by
  obtain ⟨targetMem', htargetFree, hmem'⟩ :=
    Mem.free_parallel_extends _ _ _ _ _ _ hmem hfree
  have htcode := transfFunctionAt
    (cu := cu) (approxs := approxs) hcode
  refine ⟨targetMem', ?_, ?_⟩
  · exact .exec_Ireturn _ _ _ _ _ _ _ _
      (by simpa [CSE.transf_instr] using htcode) htargetFree
  · exact ms_return hstacks (regmapOptgetLessdef hregs arg .Vundef) hmem'
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateItailcall (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    (hprogramPositive : ProgramPositive program)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function}
    {block : block} {pc : RTL.node} {regs targetRegs : RTL.regset}
    {mem sourceMem targetMem : Mem.mem} {sig : signature} {callee : Sum reg ident}
    {args : List reg} {fd : RTL.fundef} {approxs : PMap numbering}
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Itailcall sig callee args))
    (hfind : RTL.find_function (Globalenvs.Genv.globalenv program) callee regs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hfree : Mem.free mem block 0 fn.fn_stacksize = some sourceMem) :
    ∃ targetFd targetMem',
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          (.Vptr block Ptrofs.zero) pc targetRegs targetMem) Events.E0
        (.Callstate targetStack targetFd (RTL.regs targetRegs args) targetMem') ∧
      match_states program (.Callstate stack fd (RTL.regs regs args) sourceMem)
        (.Callstate targetStack targetFd (RTL.regs targetRegs args) targetMem') := by
  obtain ⟨targetFd, htargetFind, htrans⟩ :=
    findFunctionTranslated hprog hfind hregs
  obtain ⟨targetMem', htargetFree, hmem'⟩ :=
    Mem.free_parallel_extends _ _ _ _ _ _ hmem hfree
  have htcode := transfFunctionAt
    (cu := cu) (approxs := approxs) hcode
  refine ⟨targetFd, targetMem', ?_, ?_⟩
  · apply step.exec_Itailcall
    · simpa [CSE.transf_instr] using htcode
    · exact htargetFind
    · rw [sigTransfFd htrans]
      exact hsig
    · exact htargetFree
  · exact ms_call (findFunctionPositive hprogramPositive hfind) hstacks htrans
      (regsLessdefRegs hregs args) hmem'
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateIcallOrdinary (S : ExtSpec)
    {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    (hprogramPositive : ProgramPositive program)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset} {mem targetMem : Mem.mem}
    {sig : signature} {callee : Sum reg ident} {args : List reg} {dst : reg}
    {fd : RTL.fundef} {approxs : PMap numbering}
    (hpositive : FunctionPositive fn) (hsp : StackPtrPositive sp)
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Icall sig callee args dst succ))
    (hfind : RTL.find_function (Globalenvs.Genv.globalenv program) callee regs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hknown : is_known_runtime_function (prog_defmap cu) callee = none) :
    ∃ targetFd,
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          sp pc targetRegs targetMem) Events.E0
        (.Callstate (⟨dst, transf_function' fn cu approxs,
          sp, succ, targetRegs⟩ :: targetStack)
          targetFd (RTL.regs targetRegs args) targetMem) ∧
      match_states program
        (.Callstate (⟨dst, fn, sp, succ, regs⟩ :: stack)
          fd (RTL.regs regs args) mem)
        (.Callstate (⟨dst, transf_function' fn cu approxs,
          sp, succ, targetRegs⟩ :: targetStack)
          targetFd (RTL.regs targetRegs args) targetMem) := by
  obtain ⟨targetFd, htargetFind, htrans⟩ :=
    findFunctionTranslated hprog hfind hregs
  have htcode := transfFunctionAt
    (cu := cu) (approxs := approxs) hcode
  have hargsPositive : RegsPositive args := by
    have hu := hpositive.uses hcode
    intro reg hreg
    apply hu reg
    cases callee <;> simp [RTL.instr_uses, hreg]
  have hdstPositive : 0 < dst := by
    have hr := hpositive.results hcode
    exact hr dst (by simp [instrResults])
  have hsatSucc : ∀ value nextMem, ∃ valuation,
      numbering_holds valuation (Globalenvs.Genv.globalenv program) sp
        (regs.set dst value) nextMem (approxs.get succ) := by
    intro value nextMem
    apply analysisCorrect1 hanalyze hcode (by simp [RTL.successors_instr])
    simpa [CSE.transfer, hcode, hknown] using
      (⟨fun _ => .Vundef,
        empty_numbering_holds (fun _ => .Vundef) (Globalenvs.Genv.globalenv program) sp
          (regs.set dst value) nextMem⟩ :
        ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program) sp
          (regs.set dst value) nextMem empty_numbering)
  refine ⟨targetFd, ?_, ?_⟩
  · apply step.exec_Icall
    · simpa [CSE.transf_instr, hknown] using htcode
    · exact htargetFind
    · rw [sigTransfFd htrans]
      exact hsig
  · exact ms_call (findFunctionPositive hprogramPositive hfind)
      (.match_stackframes_cons hpositive hsp hlink hanalyze hsatSucc (regs_lessdef_iff.mpr hregs) hstacks) htrans
      (regsLessdefRegs hregs args) hmem
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateInternal (S : ExtSpec) {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {args targetArgs : List val} {mem sourceMem targetMem : Mem.mem} {block : block}
    (hpositive : FunctionPositive fn)
    (hstacks : match_stackframes program stack targetStack)
    (htrans : TransfFd program (.Internal fn) (.Internal targetFn))
    (hvalues : Val.lessdef_list args targetArgs)
    (hmem : Mem.«extends» mem targetMem)
    (htypes : Val.has_argtype_list args fn.fn_sig.sig_args)
    (halloc : Mem.alloc mem 0 fn.fn_stacksize = (sourceMem, block)) :
    ∃ targetMem',
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.Callstate targetStack (.Internal targetFn) targetArgs targetMem) Events.E0
        (.State targetStack targetFn (.Vptr block Ptrofs.zero) targetFn.fn_entrypoint
          (RTL.init_regs targetArgs targetFn.fn_params) targetMem') ∧
      match_states program
        (.State stack fn (.Vptr block Ptrofs.zero) fn.fn_entrypoint
          (RTL.init_regs args fn.fn_params) sourceMem)
        (.State targetStack targetFn (.Vptr block Ptrofs.zero) targetFn.fn_entrypoint
          (RTL.init_regs targetArgs targetFn.fn_params) targetMem') := by
  obtain ⟨cu, hlink, htrans⟩ := htrans
  simp only [CSE.transf_fundef, transf_partial_fundef] at htrans
  cases htf : CSE.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn with
  | Error message => rw [htf] at htrans; contradiction
  | OK transformed =>
      rw [htf] at htrans
      cases htrans
      obtain ⟨approxs, hanalyze, rfl⟩ := transfFunctionSuccess htf
      obtain ⟨targetMem', htargetAlloc, hmem'⟩ :=
        Mem.alloc_extends _ _ _ _ _ _ _ _ hmem halloc (Int.le_refl _) (Int.le_refl _)
      have hsp : StackPtrPositive (.Vptr block Ptrofs.zero) := by
        intro found ofs heq
        cases heq
        have hblock : block = mem.nextblock := by
          have := congrArg Prod.snd halloc
          simpa only [Mem.alloc] using this.symm
        rw [hblock]
        exact mem.nextblock_pos
      have hentry := analysisCorrectEntry hanalyze (Globalenvs.Genv.globalenv program)
        (.Vptr block Ptrofs.zero) (RTL.init_regs args fn.fn_params) sourceMem
      refine ⟨targetMem', ?_, ?_⟩
      · exact .exec_function_internal _ _ _ _ _ _
          (Val.has_argtype_list_lessdef _ _ _ htypes hvalues)
          (by simpa [transf_function'] using htargetAlloc)
      · exact ms_state hpositive hsp hlink hanalyze hentry
          (initRegsLessdef fn.fn_params hvalues) hmem' hstacks
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateExternal (S : ExtSpec) (hS : S.Properties)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {ef : external_function}
    {args targetArgs : List val} {mem sourceMem targetMem : Mem.mem}
    {trace : Events.trace} {result : val}
    (hstacks : match_stackframes program stack targetStack)
    (hvalues : Val.lessdef_list args targetArgs)
    (hmem : Mem.«extends» mem targetMem)
    (hcall : Events.external_call S ef (Globalenvs.Genv.globalenv program)
      args mem trace result sourceMem) :
    ∃ targetResult targetMem',
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.Callstate targetStack (.External ef) targetArgs targetMem) trace
        (.Returnstate targetStack targetResult targetMem') ∧
      match_states program (.Returnstate stack result sourceMem)
        (.Returnstate targetStack targetResult targetMem') := by
  obtain ⟨targetResult, targetMem', htargetCall, hresult, hmem'⟩ :=
    Events.external_call_mem_extends_props S hS ef _ _ _ _ _ _ _ _ hcall hmem hvalues
  have htargetCall' : Events.external_call S ef (Globalenvs.Genv.globalenv targetProgram)
      targetArgs targetMem trace targetResult targetMem' := by
    rw [senvPreserved hprog]
    exact htargetCall
  exact ⟨targetResult, targetMem',
    .exec_function_external _ _ _ _ _ _ _ htargetCall',
    ms_return hstacks hresult hmem'⟩
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateIbuiltinDefault (S : ExtSpec) (hS : S.Properties)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset} {mem sourceMem targetMem : Mem.mem}
    {ef : external_function} {args : List (builtin_arg reg)} {res : builtin_res reg}
    {values : List val} {trace : Events.trace} {result : val} {approxs : PMap numbering}
    (hpositive : FunctionPositive fn) (hsp : StackPtrPositive sp)
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Ibuiltin ef args res succ))
    (hargs : Events.eval_builtin_args (Globalenvs.Genv.globalenv program : Globalenvs.Senv.t) regs.get sp mem args values)
    (hcall : Events.external_call S ef (Globalenvs.Genv.globalenv program)
      values mem trace result sourceMem)
    (hunchanged : CSE.transf_instr (prog_defmap cu) (approxs.get pc)
      (.Ibuiltin ef args res succ) = .Ibuiltin ef args res succ)
    (hsatSucc : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program)
      sp (regmap_setres res result regs) sourceMem (approxs.get succ)) :
    ∃ targetResult targetMem',
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          sp pc targetRegs targetMem) trace
        (.State targetStack (transf_function' fn cu approxs)
          sp succ (regmap_setres res targetResult targetRegs) targetMem') ∧
      match_states program (.State stack fn sp succ
        (regmap_setres res result regs) sourceMem)
        (.State targetStack (transf_function' fn cu approxs)
          sp succ (regmap_setres res targetResult targetRegs) targetMem') := by
  obtain ⟨targetValues, htargetArgs, hvalues⟩ :=
    Events.eval_builtin_args_lessdef hregs hmem _ _ hargs
  obtain ⟨targetResult, targetMem', htargetCall, hresult, hmem'⟩ :=
    Events.external_call_mem_extends_props S hS ef _ _ _ _ _ _ _ _ hcall hmem hvalues
  have htargetArgs' : Events.eval_builtin_args (Globalenvs.Genv.globalenv targetProgram : Globalenvs.Senv.t)
      targetRegs.get sp targetMem args targetValues := by
    rw [senvPreserved hprog]
    exact htargetArgs
  have htargetCall' : Events.external_call S ef (Globalenvs.Genv.globalenv targetProgram)
      targetValues targetMem trace targetResult targetMem' := by
    rw [senvPreserved hprog]
    exact htargetCall
  have htcode := transfFunctionAt
    (cu := cu) (approxs := approxs) hcode
  refine ⟨targetResult, targetMem', ?_, ?_⟩
  · apply step.exec_Ibuiltin
    · simpa [hunchanged] using htcode
    · exact htargetArgs'
    · exact htargetCall'
  · exact ms_state hpositive hsp hlink hanalyze hsatSucc
      (setResLessdef hregs hresult) hmem' hstacks
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateReturn (S : ExtSpec) {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc : RTL.node} {regs targetRegs : RTL.regset} {dst : reg}
    {value targetValue : val} {mem targetMem : Mem.mem} {approxs : PMap numbering}
    (hpositive : FunctionPositive fn) (hsp : StackPtrPositive sp)
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∀ value mem, ∃ valuation,
      numbering_holds valuation (Globalenvs.Genv.globalenv program) sp
        (regs.set dst value) mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs)
    (hstacks : match_stackframes program stack targetStack)
    (hvalue : Val.lessdef value targetValue)
    (hmem : Mem.«extends» mem targetMem) :
    RTL.step S (Globalenvs.Genv.globalenv targetProgram)
      (.Returnstate (⟨dst, transf_function' fn cu approxs,
        sp, pc, targetRegs⟩ :: targetStack) targetValue targetMem) Events.E0
      (.State targetStack (transf_function' fn cu approxs)
        sp pc (targetRegs.set dst targetValue) targetMem) ∧
    match_states program (.State stack fn sp pc (regs.set dst value) mem)
      (.State targetStack (transf_function' fn cu approxs)
        sp pc (targetRegs.set dst targetValue) targetMem) := by
  exact ⟨.exec_return _ _ _ _ _ _ _ _,
    ms_state hpositive hsp hlink hanalyze (hsat value mem)
      (setRegLessdef hregs hvalue) hmem hstacks⟩
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem isKnownRuntimeFunctionSound {program : RTL.program}
    {callee : Sum reg ident} {regs : RTL.regset} {fd : RTL.fundef}
    {builtin : Builtins.builtin_function} {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hfind : RTL.find_function (Globalenvs.Genv.globalenv program) callee regs = some fd)
    (hknown : is_known_runtime_function (prog_defmap cu) callee = some builtin) :
    ∃ name sig, fd = .External (.EF_runtime name sig) ∧
      Builtins.lookup_builtin_function name sig = some builtin :=
  RTL.is_known_runtime_function_sound cu program callee builtin regs fd hknown hlink hfind
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem paramsMapBA (args : List reg) :
    params_of_builtin_args (args.map .BA) = args := by
  induction args with
  | nil => rfl
  | cons arg args ih =>
      change [arg] ++ params_of_builtin_args (args.map .BA) = arg :: args
      rw [ih]
      rfl
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateIcallKnown (S : ExtSpec)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset} {mem targetMem : Mem.mem}
    {sig : signature} {callee : Sum reg ident} {args : List reg} {dst foundReg : reg}
    {fd : RTL.fundef} {builtin : Builtins.builtin_function} {approxs : PMap numbering}
    {numbering : numbering} {abstractArgs : List (builtin_arg valnum)}
    (hpositive : FunctionPositive fn) (hsp : StackPtrPositive sp)
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program)
      sp regs mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Icall sig callee args dst succ))
    (hfind : RTL.find_function (Globalenvs.Genv.globalenv program) callee regs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hknown : is_known_runtime_function (prog_defmap cu) callee = some builtin)
    (hvalnums : valnum_builtin_args (approxs.get pc) (args.map .BA) =
      (numbering, abstractArgs))
    (hfindRhs : find_rhs numbering (.Builtin builtin abstractArgs) = some foundReg) :
    ∃ targetState,
      Smallstep.plus (RTL.step S) (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          sp pc targetRegs targetMem) Events.E0 targetState ∧
      Smallstep.eventually (RTL.step S) RTL.final_state (Globalenvs.Genv.globalenv program) 2
        (.Callstate (⟨dst, fn, sp, succ, regs⟩ :: stack)
          fd (RTL.regs regs args) mem)
        (fun sourceState => match_states program sourceState targetState) := by
  obtain ⟨name, runtimeSig, rfl, hlookup⟩ :=
    isKnownRuntimeFunctionSound hlink hfind hknown
  have hargsPositive : BuiltinArgsRegsPositive (args.map .BA) := by
    have hu := hpositive.uses hcode
    intro reg hreg
    rw [paramsMapBA] at hreg
    apply hu reg
    cases callee <;> simp [RTL.instr_uses, hreg]
  have hdstPositive : 0 < dst := by
    have hr := hpositive.results hcode
    exact hr dst (by simp [instrResults])
  obtain ⟨first, hholds⟩ := hsat
  have hsourceArgs := evalBuiltinArgsTrivial
    («ge» := (Globalenvs.Genv.globalenv program : Globalenvs.Senv.t)) (regs := regs) (sp := sp) (mem := mem) args
  obtain ⟨second, hholds', habstractArgs, _, _, _, _⟩ :=
    valnumBuiltinArgsHolds hargsPositive hsourceArgs hholds hvalnums
  obtain ⟨resultValue, hknownEval, hfoundLess⟩ := findRhsSound hfindRhs hholds'
  cases hknownEval with
  | @builtin_eval_to fn' args' values result hargsEval hsem =>
      have hvalues : values = RTL.regs regs args :=
        Events.eval_builtin_args_determ _ _ habstractArgs _ hargsEval
      rw [hvalues] at hsem
      have hsatSucc : ∃ valuation, numbering_holds valuation
          (Globalenvs.Genv.globalenv program) sp (regs.set dst resultValue) mem
          (approxs.get succ) := by
        apply analysisCorrect1 hanalyze hcode (by simp [RTL.successors_instr])
        unfold CSE.transfer
        rw [hcode]
        simp only [hknown]
        apply addBuiltinHolds (fn := builtin) (result := .BR dst)
          (args := args.map .BA) (value := resultValue) hargsPositive
          (fun reg hmem => by
            simp [params_of_builtin_res, params_of_builtin_res] at hmem
            subst reg
            exact hdstPositive)
          (killCheapComputationsHolds hholds) hsourceArgs hsem
      have htcode := transfFunctionAt
        (cu := cu) (approxs := approxs) hcode
      have hmove : eval_operation (Globalenvs.Genv.globalenv targetProgram) sp
          .Omove (RTL.regs targetRegs [foundReg]) targetMem =
            some (targetRegs.get foundReg) := by
        simp [RTL.regs, eval_operation]
      let targetState := state.State targetStack
        (transf_function' fn cu approxs) sp succ
        (targetRegs.set dst (targetRegs.get foundReg)) targetMem
      refine ⟨targetState, ?_, ?_⟩
      · apply Smallstep.plus_one
        exact .exec_Iop _ _ _ _ _ _ _ _ _ _ _
          (by simpa [CSE.transf_instr, hknown, hvalnums, hfindRhs] using htcode) hmove
      · apply Smallstep.eventually_later
        · intro result hfinal
          cases hfinal
        · intro trace state hstep
          cases hstep with
          | @exec_function_external callStack ef callArgs callResult callTrace
              callMem callMem' hcall =>
              simp only [Events.external_call, Events.builtin_or_external_sem, hlookup] at hcall
              cases hcall
              rfl
        · intro trace state hstep
          cases hstep with
          | @exec_function_external callStack ef callArgs callResult callTrace
              callMem callMem' hcall =>
              simp only [Events.external_call, Events.builtin_or_external_sem, hlookup] at hcall
              cases hcall with
              | known_builtin_sem_intro value sourceMem hsem' =>
                  rw [hsem] at hsem'
                  cases hsem'
                  apply Smallstep.eventually_later
                  · intro result hfinal
                    cases hfinal
                  · intro trace state hreturn
                    cases hreturn
                    rfl
                  · intro trace state hreturn
                    cases hreturn with
                    | exec_return =>
                        apply Smallstep.eventually_now
                        exact ms_state hpositive hsp hlink hanalyze hsatSucc
                          (setRegLessdef hregs ((Val.lessdef_trans _ _ _ hfoundLess ((hregs foundReg)))))
                          hmem hstacks
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateIcallKnownNoRhs (S : ExtSpec)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset} {mem targetMem : Mem.mem}
    {sig : signature} {callee : Sum reg ident} {args : List reg} {dst : reg}
    {fd : RTL.fundef} {builtin : Builtins.builtin_function} {approxs : PMap numbering}
    {numbering : numbering} {abstractArgs : List (builtin_arg valnum)}
    (hpositive : FunctionPositive fn) (hsp : StackPtrPositive sp)
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program)
      sp regs mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Icall sig callee args dst succ))
    (hfind : RTL.find_function (Globalenvs.Genv.globalenv program) callee regs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hknown : is_known_runtime_function (prog_defmap cu) callee = some builtin)
    (hvalnums : valnum_builtin_args (approxs.get pc) (args.map .BA) =
      (numbering, abstractArgs))
    (hfindRhs : find_rhs numbering (.Builtin builtin abstractArgs) = none) :
    ∃ n targetState,
      Smallstep.plus (RTL.step S) (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          sp pc targetRegs targetMem) Events.E0 targetState ∧
      Smallstep.eventually (RTL.step S) RTL.final_state (Globalenvs.Genv.globalenv program) n
        (.Callstate (⟨dst, fn, sp, succ, regs⟩ :: stack)
          fd (RTL.regs regs args) mem)
        (fun sourceState => match_states program sourceState targetState) := by
  obtain ⟨name, runtimeSig, rfl, hlookup⟩ :=
    isKnownRuntimeFunctionSound hlink hfind hknown
  obtain ⟨targetFd, htargetFind, htrans⟩ :=
    findFunctionTranslated hprog hfind hregs
  have htargetFd : targetFd = .External (.EF_runtime name runtimeSig) := by
    obtain ⟨_, _, htrans⟩ := htrans
    simpa [CSE.transf_fundef, transf_partial_fundef] using htrans.symm
  subst targetFd
  have htcode := transfFunctionAt
    (cu := cu) (approxs := approxs) hcode
  have hargsPositive : BuiltinArgsRegsPositive (args.map .BA) := by
    have hu := hpositive.uses hcode
    intro reg hreg
    rw [paramsMapBA] at hreg
    apply hu reg
    cases callee <;> simp [RTL.instr_uses, hreg]
  have hdstPositive : 0 < dst := by
    have hr := hpositive.results hcode
    exact hr dst (by simp [instrResults])
  obtain ⟨first, hholds⟩ := hsat
  have hsourceArgs := evalBuiltinArgsTrivial
    («ge» := (Globalenvs.Genv.globalenv program : Globalenvs.Senv.t)) (regs := regs) (sp := sp) (mem := mem) args
  obtain ⟨_, _, _, _, _, _, _⟩ :=
    valnumBuiltinArgsHolds hargsPositive hsourceArgs hholds hvalnums
  have hargsLess := regsLessdefRegs hregs args
  have heventually (targetState : RTL.state)
      (hfinish : ∀ resultValue,
        Builtins.builtin_function_sem builtin (RTL.regs regs args) = some resultValue →
        match_states program
          (.State stack fn sp succ (regs.set dst resultValue) mem) targetState) :
      Smallstep.eventually (RTL.step S) RTL.final_state (Globalenvs.Genv.globalenv program) 2
        (.Callstate (⟨dst, fn, sp, succ, regs⟩ :: stack)
          (.External (.EF_runtime name runtimeSig)) (RTL.regs regs args) mem)
        (fun sourceState => match_states program sourceState targetState) := by
    apply Smallstep.eventually_later
    · intro result hfinal; cases hfinal
    · intro trace state hstep
      cases hstep with
      | @exec_function_external callStack ef callArgs callResult callTrace
          callMem callMem' hcall =>
          simp only [Events.external_call, Events.builtin_or_external_sem, hlookup] at hcall
          cases hcall
          rfl
    · intro trace state hstep
      cases hstep with
      | @exec_function_external callStack ef callArgs callResult callTrace
          callMem callMem' hcall =>
          simp only [Events.external_call, Events.builtin_or_external_sem, hlookup] at hcall
          cases hcall with
          | known_builtin_sem_intro value sourceMem hsem' =>
              apply Smallstep.eventually_later
              · intro result hfinal; cases hfinal
              · intro trace state hreturn; cases hreturn; rfl
              · intro trace state hreturn
                cases hreturn with
                | exec_return => exact .eventually_now (hfinish callResult hsem')
  cases hsem : Builtins.builtin_function_sem builtin (RTL.regs regs args) with
  | none =>
      let targetCall := state.Callstate
        (⟨dst, transf_function' fn cu approxs, sp, succ, targetRegs⟩ ::
          targetStack)
        (.External (.EF_runtime name runtimeSig)) (RTL.regs targetRegs args) targetMem
      have hstepCall : RTL.step S (Globalenvs.Genv.globalenv targetProgram)
          (.State targetStack (transf_function' fn cu approxs)
            sp pc targetRegs targetMem) Events.E0 targetCall := by
        exact .exec_Icall _ _ _ _ _ _ _ _ _ _ _ _
          (by simpa [CSE.transf_instr, hknown, hvalnums, hfindRhs] using htcode)
          htargetFind (by simpa [sigTransfFd htrans] using hsig)
      refine ⟨2, targetCall, Smallstep.plus_one _ _ _ _ hstepCall, ?_⟩
      apply heventually targetCall
      intro resultValue hresult
      rw [hsem] at hresult
      contradiction
  | some resultValue =>
      obtain ⟨targetValue, htargetSem, hvalueInject⟩ :=
        Builtins.builtin_function_sem_lessdef builtin _ _ _ hsem hargsLess
      have hsatSucc : ∃ valuation, numbering_holds valuation
          (Globalenvs.Genv.globalenv program) sp (regs.set dst resultValue) mem
          (approxs.get succ) := by
        apply analysisCorrect1 hanalyze hcode (by simp [RTL.successors_instr])
        unfold CSE.transfer
        rw [hcode]
        simp only [hknown]
        apply addBuiltinHolds (fn := builtin) (result := .BR dst)
          (args := args.map .BA) (value := resultValue) hargsPositive
          (fun reg hreg => by
            simp [params_of_builtin_res, params_of_builtin_res] at hreg
            subst reg
            exact hdstPositive)
          (killCheapComputationsHolds hholds) hsourceArgs hsem
      let targetState := state.State targetStack
        (transf_function' fn cu approxs) sp succ
        (targetRegs.set dst targetValue) targetMem
      let targetFrame : RTL.stackframe :=
        ⟨dst, transf_function' fn cu approxs, sp, succ, targetRegs⟩
      have hstepCall : RTL.step S (Globalenvs.Genv.globalenv targetProgram)
          (.State targetStack (transf_function' fn cu approxs)
            sp pc targetRegs targetMem) Events.E0
          (.Callstate (targetFrame :: targetStack)
            (.External (.EF_runtime name runtimeSig))
            (RTL.regs targetRegs args) targetMem) := by
        exact .exec_Icall _ _ _ _ _ _ _ _ _ _ _ _
          (by simpa [CSE.transf_instr, hknown, hvalnums, hfindRhs] using htcode)
          htargetFind (by simpa [sigTransfFd htrans] using hsig)
      have hstepBuiltin : RTL.step S (Globalenvs.Genv.globalenv targetProgram)
          (.Callstate (targetFrame :: targetStack)
            (.External (.EF_runtime name runtimeSig))
            (RTL.regs targetRegs args) targetMem) Events.E0
          (.Returnstate (targetFrame :: targetStack) targetValue targetMem) := by
        apply step.exec_function_external
        simp only [Events.external_call, Events.builtin_or_external_sem, hlookup]
        exact .known_builtin_sem_intro _ _ _ htargetSem
      have hstepReturn : RTL.step S (Globalenvs.Genv.globalenv targetProgram)
          (.Returnstate (targetFrame :: targetStack) targetValue targetMem)
          Events.E0 targetState := by
        exact .exec_return _ _ _ _ _ _ _ _
      refine ⟨2, targetState, Smallstep.plus_three _ _ _ _ _ _ _ _ _ hstepCall hstepBuiltin hstepReturn rfl, ?_⟩
      apply heventually targetState
      intro sourceValue hsourceSem
      rw [hsem] at hsourceSem
      cases hsourceSem
      exact ms_state hpositive hsp hlink hanalyze hsatSucc
        (setRegLessdef hregs hvalueInject) hmem hstacks
-- Lean: proof step of the previous port.
/-- Complete known-runtime-call split used by the CSE step dispatcher. -/
private theorem simulateIcallKnownCase (S : ExtSpec)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset} {mem targetMem : Mem.mem}
    {sig : signature} {callee : Sum reg ident} {args : List reg} {dst : reg}
    {fd : RTL.fundef} {builtin : Builtins.builtin_function} {approxs : PMap numbering}
    {numbering : numbering} {abstractArgs : List (builtin_arg valnum)}
    (hpositive : FunctionPositive fn) (hsp : StackPtrPositive sp)
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program)
      sp regs mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Icall sig callee args dst succ))
    (hfind : RTL.find_function (Globalenvs.Genv.globalenv program) callee regs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hknown : is_known_runtime_function (prog_defmap cu) callee = some builtin)
    (hvalnums : valnum_builtin_args (approxs.get pc) (args.map .BA) =
      (numbering, abstractArgs)) :
    (exists target',
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          sp pc targetRegs targetMem) Events.E0 target' /\
      match_states program
        (.Callstate (⟨dst, fn, sp, succ, regs⟩ :: stack)
          fd (RTL.regs regs args) mem) target') \/
    (exists n target',
      Smallstep.plus (RTL.step S) (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          sp pc targetRegs targetMem) Events.E0 target' /\
      Smallstep.eventually (RTL.step S) RTL.final_state (Globalenvs.Genv.globalenv program) n
        (.Callstate (⟨dst, fn, sp, succ, regs⟩ :: stack)
          fd (RTL.regs regs args) mem)
        (fun sourceState => match_states program sourceState target')) := by
  cases hfindRhs : find_rhs numbering (.Builtin builtin abstractArgs) with
  | none =>
      obtain ⟨n, targetState, hsteps, heventually⟩ :=
        simulateIcallKnownNoRhs S hprog hpositive hsp hlink hanalyze hsat hregs hmem
          hstacks hcode hfind hsig hknown hvalnums hfindRhs
      exact .inr ⟨n, targetState, hsteps, heventually⟩
  | some foundReg =>
      obtain ⟨targetState, hsteps, heventually⟩ := simulateIcallKnown S hprog
        hpositive hsp hlink hanalyze hsat hregs hmem hstacks hcode hfind hsig hknown
        hvalnums hfindRhs
      exact .inr ⟨2, targetState, hsteps, heventually⟩
-- Lean: proof step of the previous port, used by the lemmas below.
private def StepSimulationResult (S : ExtSpec) (program targetProgram : RTL.program)
    (source target : RTL.state) (trace : Events.trace) (source' : RTL.state) : Prop :=
  (exists target',
    RTL.step S (Globalenvs.Genv.globalenv targetProgram) target trace target' /\
      match_states program source' target') \/
  (exists n target',
    Smallstep.plus (RTL.step S) (Globalenvs.Genv.globalenv targetProgram) target trace target' /\
      Smallstep.eventually (RTL.step S) RTL.final_state (Globalenvs.Genv.globalenv program) n source'
        (fun source'' => match_states program source'' target'))
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateIstore (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function}
    {stackBlock storeBlock : block} {storeOfs : Ptrofs}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {mem sourceMem targetMem : Mem.mem} {chunk : memory_chunk}
    {addr : addressing} {args : List reg} {source : reg}
    {approxs : PMap numbering}
    (hpositive : FunctionPositive fn)
    (hsp : StackPtrPositive (.Vptr stackBlock Ptrofs.zero))
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program)
      (.Vptr stackBlock Ptrofs.zero) regs mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Istore chunk addr args source succ))
    (haddr : eval_addressing (Globalenvs.Genv.globalenv program)
      (.Vptr stackBlock Ptrofs.zero) addr (RTL.regs regs args) =
      some (.Vptr storeBlock storeOfs))
    (hstore : Mem.storev chunk mem (.Vptr storeBlock storeOfs)
      (regs.get source) = some sourceMem)
    (hsound : ValueAnalysis.sound_state_base cu (Globalenvs.Genv.globalenv program)
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs mem)) :
    ∃ targetMem',
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          (.Vptr stackBlock Ptrofs.zero) pc targetRegs targetMem) Events.E0
        (.State targetStack (transf_function' fn cu approxs)
          (.Vptr stackBlock Ptrofs.zero) succ targetRegs targetMem') ∧
      match_states program (.State stack fn (.Vptr stackBlock Ptrofs.zero)
        succ regs sourceMem)
        (.State targetStack (transf_function' fn cu approxs)
          (.Vptr stackBlock Ptrofs.zero) succ targetRegs targetMem') := by
  obtain ⟨bc, ae, am, hanalysis, henv, hmemory, hgenv, hstack⟩ :=
    soundRegularInv hsound
  have hregion := aaddressing_ematch_sound (am := am) henv hgenv hstack haddr
  have hregion' : pmatch bc storeBlock storeOfs
      (ValueAnalysis.aaddressing
        (vanalyze (ValueAnalysis.romem_for cu) fn |>.get pc) addr args) := by
    simpa [vanalyze, hanalysis] using hregion
  have hsourceValue : vmatch bc (regs.get source)
      (ValueAnalysis.avalue
        (vanalyze (ValueAnalysis.romem_for cu) fn |>.get pc) source) := by
    simpa [vanalyze, hanalysis] using
      (show vmatch bc (regs # source) (ValueAnalysis.avalue (.State ae am) source) from henv source)
  have hsourceMatch : vincl (ValueAnalysis.avalue
        (vanalyze (ValueAnalysis.romem_for cu) fn |>.get pc) source)
        (store_normalized_range chunk) = true →
      vmatch bc (regs.get source) (store_normalized_range chunk) := by
    intro hincl
    exact vmatch_ge _ _ _ _ (vincl_ge _ _ hincl) hsourceValue
  exact simulateIstoreOf S hprog hpositive hsp hlink hanalyze hsat hregs hmem hstacks
    hcode haddr hstore hgenv hstack hsourceMatch
    (fun _ => hregion')
    (fun hloadGenv hloadStack hloadMatch hdisjoint =>
      pdisjoint_sound_strong _ _ _ _ _ _ _ _ _ _ _ _ hdisjoint hloadMatch hregion'
        hloadGenv hloadStack hgenv hstack)
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem transferMemcpyHolds {S : ExtSpec} {first : valuation}
    {program : RTL.program} {fn : RTL.function}
    {pc succ : RTL.node} {size align : Int}
    {args : List (builtin_arg reg)} {result : builtin_res reg}
    {regs : RTL.regset} {stack : block} {mem mem' : Mem.mem}
    {argValues : List val} {trace : Events.trace} {value : val}
    (hpositive : FunctionPositive fn)
    (hcode : fn.fn_code.get pc = some
      (.Ibuiltin (.EF_memcpy size align) args result succ))
    (hargs : Events.eval_builtin_args (Globalenvs.Genv.globalenv program : Globalenvs.Senv.t) regs.get
      (.Vptr stack Ptrofs.zero) mem args argValues)
    (hcall : Events.external_call S (.EF_memcpy size align) (Globalenvs.Genv.globalenv program)
      argValues mem trace value mem')
    (hholds : numbering_holds first (Globalenvs.Genv.globalenv program)
      (.Vptr stack Ptrofs.zero) regs mem before)
    (hsound : ValueAnalysis.sound_state_base cu (Globalenvs.Genv.globalenv program)
      (.State sourceStack fn (.Vptr stack Ptrofs.zero) pc regs mem)) :
    ∃ second, numbering_holds second (Globalenvs.Genv.globalenv program)
      (.Vptr stack Ptrofs.zero) (regmap_setres result value regs) mem'
      (CSE.transfer fn (prog_defmap cu)
        (vanalyze (ValueAnalysis.romem_for cu) fn) pc before) := by
  simp only [Events.external_call] at hcall
  cases hcall with
  | extcall_memcpy_sem_intro dstBlock dstOfs srcBlock srcOfs _ bytes _
      halign hsize hdiv hsrcAlign hdstAlign hdisjoint hbytes hstore =>
      cases hargs with
      | list_forall2_cons dstArg rest _ _ hdstEval hrest =>
          cases hrest with
          | list_forall2_cons srcArg tail _ _ hsrcEval htail =>
              cases htail
              have hdstSound := aaddrArgSoundBase hsound hdstEval
              have hsrcSound := aaddrArgSoundBase hsound hsrcEval
              obtain ⟨bcDst, hdstMatch, hgenvDst, hstackDst⟩ := hdstSound
              obtain ⟨bcSrc, hsrcMatch, hgenvSrc, hstackSrc⟩ := hsrcSound
              have hresultPositive : ∀ reg,
                  reg ∈ params_of_builtin_res result → 0 < reg := by
                have hr := hpositive.results hcode
                intro reg hreg
                exact hr reg (by simpa [instrResults] using hreg)
              exact transferMemcpyHoldsOf hresultPositive hcode hholds
                rfl rfl hdstMatch hsrcMatch hgenvDst hgenvSrc hstackDst
                hstackSrc hsize hbytes hstore
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateIbuiltinKnown (S : ExtSpec) (hS : S.Properties)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset} {mem targetMem : Mem.mem}
    {name : String} {sig : signature} {args : List (builtin_arg reg)}
    {dst : reg} {values : List val} {trace : Events.trace} {sourceMem : Mem.mem}
    {resultValue : val} {builtin : Builtins.builtin_function} {approxs : PMap numbering}
    (hpositive : FunctionPositive fn) (hsp : StackPtrPositive sp)
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program)
      sp regs mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some
      (.Ibuiltin (.EF_builtin name sig) args (.BR dst) succ))
    (hlookup : Builtins.lookup_builtin_function name sig = some builtin)
    (hargs : Events.eval_builtin_args (Globalenvs.Genv.globalenv program : Globalenvs.Senv.t) regs.get sp mem args values)
    (hsem : Builtins.builtin_function_sem builtin values = some resultValue)
    (htrace : trace = Events.E0)
    (hsourceMem : sourceMem = mem)
    (hsatSucc : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program)
      sp (regs.set dst resultValue) sourceMem (approxs.get succ)) :
    ∃ targetState,
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          sp pc targetRegs targetMem) trace targetState ∧
      match_states program (.State stack fn sp succ
        (regs.set dst resultValue) sourceMem) targetState := by
  subst trace
  subst sourceMem
  have hargsPositive : BuiltinArgsRegsPositive args := by
    have hu := hpositive.uses hcode
    intro reg hreg
    exact hu reg (by simpa [RTL.instr_uses] using hreg)
  have hdstPositive : 0 < dst := by
    have hr := hpositive.results hcode
    exact hr dst (by simp [instrResults, params_of_builtin_res, params_of_builtin_res])
  have htcode := transfFunctionAt
    (cu := cu) (approxs := approxs) hcode
  cases hvalnums : valnum_builtin_args (approxs.get pc) args with
  | mk numbering abstractArgs =>
      obtain ⟨valuation, hholds⟩ := hsat
      obtain ⟨valuation', hholds', hargs', _, _, _, _⟩ :=
        valnumBuiltinArgsHolds hargsPositive hargs hholds hvalnums
      cases hfind : find_rhs numbering (.Builtin builtin abstractArgs) with
      | some reg =>
          obtain ⟨found, hfound, hfoundLess⟩ := findRhsSound hfind hholds'
          cases hfound with
          | builtin_eval_to hknownArgs hknownSem =>
              have hvalues : values = _ :=
                Events.eval_builtin_args_determ _ _ hknownArgs _ hargs'
              subst_vars
              have hresult : found = resultValue := by
                rw [hsem] at hknownSem
                exact (Option.some.inj hknownSem).symm
              subst found
              have hmove : eval_operation (Globalenvs.Genv.globalenv targetProgram) sp
                  .Omove (RTL.regs targetRegs [reg]) targetMem =
                    some (targetRegs.get reg) := by
                simp [RTL.regs, eval_operation]
              refine ⟨.State targetStack
                  (transf_function' fn cu approxs) sp succ
                  (targetRegs.set dst (targetRegs.get reg)) targetMem, ?_, ?_⟩
              · exact .exec_Iop _ _ _ _ _ _ _ _ _ _ _
                  (by simpa [CSE.transf_instr, hlookup, hvalnums, hfind] using htcode) hmove
              · exact ms_state hpositive hsp hlink hanalyze hsatSucc
                  (setRegLessdef hregs ((Val.lessdef_trans _ _ _ hfoundLess ((hregs reg))))) hmem hstacks
      | none =>
          obtain ⟨targetValue, targetMem', hstep, hmatch⟩ := simulateIbuiltinDefault S hS
            hprog hpositive hsp hlink hanalyze hregs hmem hstacks hcode hargs
            (by
              simpa [Events.external_call, Events.builtin_or_external_sem, hlookup] using
                (Events.known_builtin_sem.known_builtin_sem_intro values resultValue mem hsem))
            (by simp [CSE.transf_instr, hlookup, hvalnums, hfind]) hsatSucc
          exact ⟨_, hstep, by simpa [regmap_setres] using hmatch⟩
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateIbuiltin (S : ExtSpec) (hS : S.Properties)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function}
    {stackBlock : block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {mem sourceMem targetMem : Mem.mem} {ef : external_function}
    {args : List (builtin_arg reg)} {result : builtin_res reg}
    {values : List val} {trace : Events.trace} {value : val}
    {approxs : PMap numbering}
    (hpositive : FunctionPositive fn)
    (hsp : StackPtrPositive (.Vptr stackBlock Ptrofs.zero))
    {cu : RTL.program} (hlink : CompCert.Linking.linkorder cu program)
    (hanalyze : CSE.analyze fn (prog_defmap cu) (vanalyze (ValueAnalysis.romem_for cu) fn) = some approxs)
    (hsat : ∃ valuation, numbering_holds valuation (Globalenvs.Genv.globalenv program)
      (.Vptr stackBlock Ptrofs.zero) regs mem (approxs.get pc))
    (hregs : RegsLessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hstacks : match_stackframes program stack targetStack)
    (hcode : fn.fn_code.get pc = some (.Ibuiltin ef args result succ))
    (hargs : Events.eval_builtin_args (Globalenvs.Genv.globalenv program : Globalenvs.Senv.t) regs.get
      (.Vptr stackBlock Ptrofs.zero) mem args values)
    (hcall : Events.external_call S ef (Globalenvs.Genv.globalenv program)
      values mem trace value sourceMem)
    (hsound : ValueAnalysis.sound_state_base cu (Globalenvs.Genv.globalenv program)
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs mem)) :
    ∃ targetState,
      RTL.step S (Globalenvs.Genv.globalenv targetProgram)
        (.State targetStack (transf_function' fn cu approxs)
          (.Vptr stackBlock Ptrofs.zero) pc targetRegs targetMem) trace targetState ∧
      match_states program (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
        (regmap_setres result value regs) sourceMem) targetState := by
  have hargsPositive : BuiltinArgsRegsPositive args := by
    have hu := hpositive.uses hcode
    intro reg hreg
    exact hu reg (by simpa [RTL.instr_uses] using hreg)
  have hresultPositive : ∀ reg, reg ∈ params_of_builtin_res result → 0 < reg := by
    have hr := hpositive.results hcode
    intro reg hreg
    exact hr reg (by simpa [instrResults] using hreg)
  obtain ⟨valuation, hholds⟩ := hsat
  have hsatSucc : ∃ nextValuation,
      numbering_holds nextValuation (Globalenvs.Genv.globalenv program)
        (.Vptr stackBlock Ptrofs.zero) (regmap_setres result value regs)
        sourceMem (approxs.get succ) := by
    apply analysisCorrect1 hanalyze hcode (by simp [RTL.successors_instr])
    apply transferBuiltinHolds hargsPositive hresultPositive hcode hargs hcall hholds
    intro size align hef
    subst ef
    exact transferMemcpyHolds hpositive hcode hargs hcall hholds hsound
  let sourceInstr := instruction.Ibuiltin ef args result succ
  by_cases hunchanged :
      CSE.transf_instr (prog_defmap cu) (approxs.get pc) sourceInstr = sourceInstr
  · obtain ⟨targetValue, targetMem', hstep, hmatch⟩ :=
      simulateIbuiltinDefault S hS hprog hpositive hsp hlink hanalyze hregs hmem
        hstacks hcode hargs hcall hunchanged hsatSucc
    exact ⟨_, hstep, hmatch⟩
  · cases ef <;> try simp [sourceInstr, CSE.transf_instr] at hunchanged
    case EF_builtin name sig =>
      cases result <;> try simp [sourceInstr, CSE.transf_instr] at hunchanged
      case BR dst =>
        cases hlookup : Builtins.lookup_builtin_function name sig with
        | none => simp [sourceInstr, CSE.transf_instr, hlookup] at hunchanged
        | some builtin =>
            cases hvalnums : valnum_builtin_args (approxs.get pc) args with
            | mk numbering abstractArgs =>
                cases hfind : find_rhs numbering (.Builtin builtin abstractArgs) with
                | none =>
                    simp [sourceInstr, CSE.transf_instr, hlookup, hvalnums, hfind] at hunchanged
                | some reg =>
                    simp only [Events.external_call, Events.builtin_or_external_sem, hlookup] at hcall
                    cases hcall with
                    | known_builtin_sem_intro _ _ hsem =>
                        exact simulateIbuiltinKnown S hS hprog hpositive hsp hlink hanalyze
                          ⟨valuation, hholds⟩ hregs hmem hstacks hcode hlookup hargs
                          hsem rfl rfl hsatSucc
-- Lean: proof step of the previous port, used by the lemmas below.
private theorem simulateStep (S : ExtSpec) (hS : S.Properties)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    (hprogramPositive : ProgramPositive program)
    {source source' target : RTL.state} {trace : Events.trace}
    (hstep : RTL.step S (Globalenvs.Genv.globalenv program) source trace source')
    (hmatch : match_states program source target)
    (hsound : ValueAnalysis.sound_state program source) :
    StepSimulationResult S program targetProgram source target trace source' := by
  cases hstep with
  | exec_Inop stack fn sp pc regs mem succ hcode =>
      cases hmatch with
      | match_states_intro hpositive hsp hlink hanalyze hsat hregs hmem hstacks =>
          replace hregs := regs_lessdef_iff.mp hregs
          obtain ⟨targetState, htarget, hmatch'⟩ :=
            simulateInop S hpositive hsp hlink hanalyze hsat hregs hmem hstacks hcode
          exact .inl ⟨targetState, htarget, hmatch'⟩
  | exec_Iop stack fn sp pc regs mem op args dst succ value hcode heval =>
      cases hmatch with
      | match_states_intro hpositive hsp hlink hanalyze hsat hregs hmem hstacks =>
          replace hregs := regs_lessdef_iff.mp hregs
          obtain ⟨targetValue, htarget, hmatch'⟩ :=
            simulateIop S hprog hpositive hsp hlink hanalyze hsat hregs hmem hstacks
              hcode heval
          exact .inl ⟨_, htarget, hmatch'⟩
  | exec_Iload stack fn sp pc regs mem chunk addr args dst succ address value
      hcode haddr hload =>
      cases hmatch with
      | match_states_intro hpositive hsp hlink hanalyze hsat hregs hmem hstacks =>
          replace hregs := regs_lessdef_iff.mp hregs
          have hsound := ValueAnalysis.sound_state_inv program _ _ hsound hlink
          cases hsound with
          | @sound_regular_state _ _ _ stackBlock _ _ _ _ _ stackSound analysis env romem
              memory genv stackClass =>
              cases address with
              | Vptr addressBlock addressOfs =>
                  obtain ⟨targetState, htarget, hmatch'⟩ :=
                    simulateIload S hprog hpositive hsp hlink hanalyze hsat hregs hmem
                      hstacks hcode haddr hload
                      (.sound_regular_state stackSound analysis env romem memory genv stackClass)
                  exact .inl ⟨targetState, htarget, hmatch'⟩
              | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
                  simp [Mem.loadv] at hload
  | exec_Istore stack fn sp pc regs mem chunk addr args src succ address mem'
      hcode haddr hstore =>
      cases hmatch with
      | match_states_intro hpositive hsp hlink hanalyze hsat hregs hmem hstacks =>
          replace hregs := regs_lessdef_iff.mp hregs
          have hsound := ValueAnalysis.sound_state_inv program _ _ hsound hlink
          cases hsound with
          | @sound_regular_state _ _ _ stackBlock _ _ _ _ _ stackSound analysis env romem
              memory genv stackClass =>
              cases address with
              | Vptr storeBlock storeOfs =>
                  obtain ⟨targetMem, htarget, hmatch'⟩ :=
                    simulateIstore S hprog hpositive hsp hlink hanalyze hsat hregs hmem
                      hstacks hcode haddr hstore
                      (.sound_regular_state stackSound analysis env romem memory genv stackClass)
                  exact .inl ⟨_, htarget, hmatch'⟩
              | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
                  simp [Mem.storev] at hstore
  | exec_Icall stack fn sp pc regs mem sig callee args dst succ fd
      hcode hfind hsig =>
      cases hmatch with
      | @match_states_intro _ _ _ _ _ _ _ _ _ cu approxs hpositive hsp hlink hanalyze hsat hregs
          hmem hstacks =>
          replace hregs := regs_lessdef_iff.mp hregs
          cases hknown : is_known_runtime_function (prog_defmap cu) callee with
          | none =>
              obtain ⟨targetFd, htarget, hmatch'⟩ :=
                simulateIcallOrdinary S hprog hprogramPositive hpositive hsp
                  hlink hanalyze hregs hmem hstacks hcode hfind hsig hknown
              exact .inl ⟨_, htarget, hmatch'⟩
          | some builtin =>
              cases hvalnums : valnum_builtin_args (approxs.get pc) (args.map .BA) with
              | mk numbering abstractArgs =>
                  exact simulateIcallKnownCase S hprog hpositive hsp hlink hanalyze hsat
                    hregs hmem hstacks hcode hfind hsig hknown hvalnums
  | exec_Itailcall stack fn block pc regs mem sig callee args fd mem'
      hcode hfind hsig hfree =>
      cases hmatch with
      | match_states_intro hpositive hsp hlink hanalyze hsat hregs hmem hstacks =>
          replace hregs := regs_lessdef_iff.mp hregs
          obtain ⟨targetFd, targetMem, htarget, hmatch'⟩ :=
            simulateItailcall S hprog hprogramPositive hlink hanalyze hregs hmem hstacks
              hcode hfind hsig hfree
          exact .inl ⟨_, htarget, hmatch'⟩
  | exec_Ibuiltin stack fn sp pc regs mem ef args result succ values trace value mem'
      hcode hargs hcall =>
      cases hmatch with
      | match_states_intro hpositive hsp hlink hanalyze hsat hregs hmem hstacks =>
          replace hregs := regs_lessdef_iff.mp hregs
          have hsound := ValueAnalysis.sound_state_inv program _ _ hsound hlink
          cases hsound with
          | @sound_regular_state _ _ _ stackBlock _ _ _ _ _ stackSound analysis env romem
              memory genv stackClass =>
              obtain ⟨targetState, htarget, hmatch'⟩ :=
                simulateIbuiltin S hS hprog hpositive hsp hlink hanalyze hsat hregs hmem
                  hstacks hcode hargs hcall
                  (.sound_regular_state stackSound analysis env romem memory genv stackClass)
                 
              exact .inl ⟨_, htarget, hmatch'⟩
  | exec_Icond stack fn sp pc regs mem cond args yes no branch succ
      hcode heval hsucc =>
      cases hmatch with
      | match_states_intro hpositive hsp hlink hanalyze hsat hregs hmem hstacks =>
          replace hregs := regs_lessdef_iff.mp hregs
          obtain ⟨targetState, htarget, hmatch'⟩ :=
            simulateIcond S hpositive hsp hlink hanalyze hsat hregs hmem hstacks hcode
              heval hsucc
          exact .inl ⟨_, htarget, hmatch'⟩
  | exec_Ijumptable stack fn sp pc regs mem arg table index succ hcode harg hnth =>
      cases hmatch with
      | match_states_intro hpositive hsp hlink hanalyze hsat hregs hmem hstacks =>
          replace hregs := regs_lessdef_iff.mp hregs
          obtain ⟨targetState, htarget, hmatch'⟩ :=
            simulateJumptable S hpositive hsp hlink hanalyze hsat hregs hmem hstacks
              hcode harg hnth
          exact .inl ⟨_, htarget, hmatch'⟩
  | exec_Ireturn stack fn block pc regs mem arg mem' hcode hfree =>
      cases hmatch with
      | match_states_intro hpositive hsp hlink hanalyze hsat hregs hmem hstacks =>
          replace hregs := regs_lessdef_iff.mp hregs
          obtain ⟨targetMem, htarget, hmatch'⟩ :=
            simulateIreturn S hpositive hlink hanalyze hregs hmem hstacks hcode hfree
          exact .inl ⟨_, htarget, hmatch'⟩
  | exec_function_internal stack fn args mem mem' block htypes halloc =>
      cases hmatch with
      | @match_states_call _ _ targetFd _ _ targetStack targetArgs targetMem cu hpositive
          hlink hstacks htrans hvalues hmem =>
          cases targetFd with
          | External ef =>
              simp only [CSE.transf_fundef, transf_partial_fundef] at htrans
              cases htf : CSE.transf_function (prog_defmap cu)
                  (ValueAnalysis.romem_for cu) fn with
              | OK targetFn => simp [Errors.res.map, Errors.bind, htf] at htrans
              | Error message => simp [Errors.res.map, Errors.bind, htf] at htrans
          | Internal targetFn =>
              obtain ⟨targetMem, htarget, hmatch'⟩ :=
                simulateInternal S hpositive hstacks ⟨cu, hlink, htrans⟩ hvalues hmem (htypes) halloc
              exact .inl ⟨_, htarget, hmatch'⟩
  | exec_function_external stack ef args result trace mem mem' hcall =>
      cases hmatch with
      | match_states_call hpositive _ hstacks htrans hvalues hmem =>
          simp only [CSE.transf_fundef, transf_partial_fundef] at htrans
          cases htrans
          obtain ⟨targetResult, targetMem, htarget, hmatch'⟩ :=
            simulateExternal S hS hprog hstacks hvalues hmem hcall
          exact .inl ⟨_, htarget, hmatch'⟩
  | exec_return dst fn sp pc regs stack value mem =>
      cases hmatch with
      | match_states_return hstacks hvalue hmem =>
          replace hvalue := hvalue
          cases hstacks with
          | match_stackframes_cons hpositive hsp hlink hanalyze hsat hregs hstacks =>
              replace hregs := regs_lessdef_iff.mp hregs
              obtain ⟨htarget, hmatch'⟩ :=
                simulateReturn S hpositive hsp hlink hanalyze hsat hregs hstacks
                  hvalue hmem
              exact .inl ⟨_, htarget, hmatch'⟩
include TRANSF hS hpositive in
theorem transf_step_correct :
    ∀ s1 t s2, step S ge s1 t s2 →
    ∀ s1' (_MS : match_states prog s1 s1') (_SOUND : ValueAnalysis.sound_state prog s1),
       (∃ s2', step S tge s1' t s2' ∧ match_states prog s2 s2')
    ∨ (∃ s2' n, Smallstep.plus (step S) tge s1' t s2' ∧
        eventually (prog := prog) S n s2 (fun s3 => match_states prog s3 s2')) := by
  intro s1 t s2 hstep s1' hmatch hsound
  rcases simulateStep S hS TRANSF hpositive hstep hmatch hsound with
    h | ⟨n, s2', hplus, hev⟩
  · exact .inl h
  · exact .inr ⟨s2', n, hplus, hev⟩

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem initialStates {program target : RTL.program}
    (hprog : match_prog program target) (hpositive : ProgramPositive program)
    {source : RTL.state} (hsource : RTL.initial_state program source) :
    ∃ targetState, RTL.initial_state target targetState ∧
      match_states program source targetState := by
  cases hsource with
  | initial_state_intro block fd mem hmem hsymbol hfun hsig =>
      obtain ⟨targetFd, htfun, htrans⟩ := functionPtrTranslated hprog hfun
      have htmem : Globalenvs.Genv.init_mem target = some mem := by
        exact Globalenvs.Genv.init_mem_match hprog _ hmem
      have htsymbol : Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv target) target.prog_main = some block := by
        rw [CompCert.Linking.match_program_main hprog, symbols_preserved hprog]
        exact hsymbol
      refine ⟨.Callstate [] targetFd [] mem,
        .initial_state_intro block targetFd mem htmem htsymbol htfun ?_, ?_⟩
      · rw [sigTransfFd htrans]
        exact hsig
      · exact ms_call (hpositive block fd hfun) .match_stackframes_nil htrans .lessdef_list_nil
          (Mem.extends_refl _)
include TRANSF hpositive in
theorem transf_initial_states :
    ∀ st1, initial_state prog st1 →
    ∃ st2, initial_state tprog st2 ∧ match_states prog st1 st2 :=
  fun _ h => initialStates TRANSF hpositive h

-- Lean: proof step of the previous port, used by the lemmas below.
private theorem finalStates {program : RTL.program} {source target : RTL.state} {result : I32}
    (hmatch : match_states program source target)
    (hfinal : RTL.final_state source result) : RTL.final_state target result := by
  cases hfinal with
  | final_state_intro result mem =>
      cases hmatch with
      | match_states_return hstacks hvalue _ =>
          cases hstacks
          cases hvalue
          exact .final_state_intro result _
theorem transf_final_states :
    ∀ st1 st2 r,
    match_states prog st1 st2 → final_state st1 r → final_state st2 r :=
  fun _ _ _ h1 h2 => finalStates h1 h2

include TRANSF hS hpositive POS in
theorem transf_program_correct :
    Smallstep.forward_simulation (RTL.semantics S prog) (RTL.semantics S tprog) := by
  apply Smallstep.forward_simulation_eventually_plus (RTL.semantics S prog)
    (RTL.semantics S tprog)
    (fun s1 s2 => match_states prog s1 s2 ∧ ValueAnalysis.sound_state prog s1 ∧
      ValueAnalysis.nodes_positive_inv s1)
  · intro id
    exact (senv_preserved TRANSF).2.1 id
  · intro s1 h
    obtain ⟨s2, A, B⟩ := transf_initial_states TRANSF hpositive s1 h
    exact ⟨s2, A, B, ValueAnalysis.sound_initial prog s1 h,
      ValueAnalysis.nodes_positive_inv_initial prog s1 POS h⟩
  · intro s1 s2 r h hf
    exact transf_final_states s1 s2 r h.1 hf
  · intro s1 t s1' hstep s2 h
    rcases h with ⟨hmatch, hsound, hpos⟩
    have hinv : ∀ st t st', RTL.step S (Globalenvs.Genv.globalenv prog) st t st' →
        ValueAnalysis.sound_state prog st ∧ ValueAnalysis.nodes_positive_inv st →
        ValueAnalysis.sound_state prog st' ∧ ValueAnalysis.nodes_positive_inv st' :=
      fun st t st' hs hi => ⟨ValueAnalysis.sound_step_props S hS prog st t st' hi.2.1 hs hi.1,
        ValueAnalysis.nodes_positive_inv_step _ POS S st t st' hs hi.2⟩
    have hsound' := hinv s1 t s1' hstep ⟨hsound, hpos⟩
    rcases transf_step_correct TRANSF S hS hpositive s1 t s1' hstep s2 hmatch hsound with
      ⟨s2', A, B⟩ | ⟨s2', n, A, B⟩
    · exact ⟨0, s2', Smallstep.plus_one _ _ _ _ A, Smallstep.eventually_now ⟨B, hsound'⟩⟩
    · refine ⟨n, s2', A, ?_⟩
      exact Smallstep.eventually_and_invariant _ _
        (fun st => ValueAnalysis.sound_state prog st ∧ ValueAnalysis.nodes_positive_inv st) n s1' _
        (fun st _ st' hs hi => hinv st _ st' hs hi) B hsound'

end PRESERVATION

end CompCert.CSEproof

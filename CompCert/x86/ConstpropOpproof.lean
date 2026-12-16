/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-                 Xavier Leroy, INRIA Paris                           -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.x86.ConstpropOp
import CompCert.x86.ValueAOp
import CompCert.common.Values
import CompCert.backend.ValueAnalysis

-- Lean port of CompCert 3.17 x86/ConstpropOpproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.ConstpropOpproof

/-! Correctness proof for operator strength reduction. -/

-- Rocq: Require Import Coqlib Compopts.
-- Rocq: Require Import Integers Floats Values Memory Globalenvs Events.
-- Rocq: Require Import Op Registers RTL ValueDomain ValueAOp ValueAnalysis.
-- Rocq: Require Import ConstpropOp.
open CompCert.Coqlib CompCert.Compopts CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Globalenvs CompCert.Events CompCert.Op CompCert.Registers CompCert.RTL
  CompCert.ValueDomain CompCert.ValueAOp CompCert.ValueAnalysis CompCert.ConstpropOp

-- Lean: Rocq's `let (x, y) := p in P` is a `match` on the pair `p`; `pair_let p` restates the goal
-- as `P p.1 p.2` (the form of the proof steps below).
local macro "pair_let " p:term : tactic => `(tactic| (rw [← Prod.eta $p]; dsimp only))

-- Lean: the private proof steps below are stated with `RTL.regs` and projections; `from_step h`
-- concludes a Rocq statement `∃ w, P w ∧ Val.lessdef x w` from such a step.
-- Lean: unfolds the `Int`/`Int64` abbreviations of Rocq's bodies (`Int.eq n Int.zero`, `Int.is_power2`,
-- `Int.iwordsize`, ...) to the BitVec layer of lib/Integers on which the proofs reason.
local macro "int_unfold" : tactic =>
  `(tactic| (
    (try delta Int.eq)
    (try delta Int64.eq)
    (try delta Int.zero)
    (try delta Int.one)
    (try delta Int64.zero)
    (try delta Int64.one)
    (try delta Int.mone)
    (try delta Int64.mone)
    (try delta Int.is_power2)
    (try delta Int64.is_power2)
    (try delta Int.ltu)
    (try delta Int.iwordsize)
    (try delta Int.repr)
    (try delta Int.sub)
    (try delta Int64.sub)
    (try delta Int.signed)
    (try delta Int64.signed)
    (try delta Int.zero_ext)
    (try delta Int.not)
    (try delta Int.neg)
    (try delta Int64.neg)
    (try unfold Wrd.eq)
    (try unfold Wrd.zero)
    (try unfold Wrd.one)))

local macro "from_step " h:term : tactic =>
  `(tactic| (obtain ⟨w, h1, h2⟩ := $h; exact ⟨w, h1, by simpa [RTL.regs] using h2⟩))

-- Lean: the proofs reason on the BitVec layer of lib/Integers (`Int.add` is `Wrd.add x y = x + y`, ...);
-- these equations are `simp` lemmas in this file only.
attribute [local simp] Wrd.add Wrd.sub Wrd.zero Wrd.one Wrd.eq

-- Lean: evidence for the executable output (no use in the proofs): Rocq's `Int64.is_power2'` (via
-- `Z_one_bits`), now in ConstpropOp's bodies, computes what the previous port's bodies computed from
-- the executable `Int64.is_power2`, converted to a 32-bit shift amount.
private theorem is_power2'_eq (n : Int64.int) :
    Int64.is_power2' n = (Wrd.is_power2 n).map (fun l => Wrd.repr 32 (Wrd.unsigned l)) := by
  cases h : Wrd.is_power2 n with
  | some logn =>
      have hc := Wrd.is_power2_correct n logn h
      have hr := Wrd.is_power2_rng n logn h
      unfold Int64.is_power2'
      rw [show Int64.unsigned n = Wrd.unsigned n from rfl, hc,
        Zbits.Z_one_bits_two_p _ _ _ ⟨hr.1, by simpa [Wrd.zwordsize, Int64.wordsize, Wrd.wordsize] using hr.2⟩]
      simp
  | none =>
      cases h' : Int64.is_power2' n with
      | none => rfl
      | some l =>
          exfalso
          have hc := Int64.is_power2'_correct n l h'
          have hr := Int64.is_power2'_rng n l h'
          rw [Wrd.is_power2_rocq_body, show Wrd.unsigned n = Int64.unsigned n from rfl, hc,
            Zbits.Z_is_power2_complete _ hr.1] at h
          cases h

section STRENGTH_REDUCTION

variable {bc : block_classification}
variable {ge : RTL.genv}
variable (GENV : genv_match bc ge)
variable {sp : block}
variable (STACK : bc sp = .BCstack)
variable {ae : AE.t}
variable {e : RTL.regset}
variable (m : Mem.mem)
variable (MATCH : ematch bc e ae)

include GENV MATCH in
theorem match_G :
    ∀ r id ofs,
    AE.get r ae = .Ptr (.Gl id ofs) → Val.lessdef e#r (Genv.symbol_address ge id ofs) := by
  intro r id ofs h
  have hm := MATCH r
  rw [h] at hm
  exact (vmatch_ptr_gl bc ge _ id ofs GENV hm)

include STACK MATCH in
theorem match_S :
    ∀ r ofs,
    AE.get r ae = .Ptr (.Stk ofs) → Val.lessdef e#r (Vptr sp ofs) := by
  intro r ofs h
  have hm := MATCH r
  rw [h] at hm
  exact (vmatch_ptr_stk bc _ ofs sp hm STACK)

-- Rocq: Ltac InvApproxRegs := (proof automation; the Lean proofs case on the abstract values)
-- Rocq: Ltac SimplVM := (proof automation; the Lean proofs case on `vmatch`)

theorem eval_Olea_ptr :
    ∀ a el,
    eval_operation ge (Vptr sp Ptrofs.zero) (Olea_ptr a) el m =
      eval_addressing ge (Vptr sp Ptrofs.zero) a el := by
  intro a el
  rfl

-- Lean: Rocq's extraction parameter `SelectOp.symbol_is_relocatable` is an explicit argument of
-- `const_for_result` (ADAPTATIONS X9); the lemma holds for any relocation predicate.
include GENV STACK in
theorem const_for_result_correct (symbol_is_relocatable : AST.ident → Bool) :
    ∀ a op v,
    const_for_result symbol_is_relocatable a = some op →
    vmatch bc v a →
    ∃ v', eval_operation ge (Vptr sp Ptrofs.zero) op [] m = some v' ∧ Val.lessdef v v' := by
  intro a op v H H0
  cases H0 with
  | @vmatch_i n => cases H; exact ⟨Vint n, rfl, .lessdef_refl _⟩
  | @vmatch_iu n => cases H; exact ⟨Vint n, rfl, .lessdef_refl _⟩
  | @vmatch_iu_undef n => cases H; exact ⟨Vint n, rfl, .lessdef_undef _⟩
  | @vmatch_l n => cases H; exact ⟨Vlong n, rfl, .lessdef_refl _⟩
  | @vmatch_f f => cases H; exact ⟨Vfloat f, rfl, .lessdef_refl _⟩
  | @vmatch_s f => cases H; exact ⟨Vsingle f, rfl, .lessdef_refl _⟩
  | @vmatch_ptr b ofs p hp =>
      have LD : ∀ id ofs', p = .Gl id ofs' → Val.lessdef (Vptr b ofs) (Genv.symbol_address ge id ofs') :=
        fun id ofs' hp' => vmatch_ptr_gl bc ge _ id ofs' GENV (hp' ▸ vmatch_ptr hp)
      cases hp with
      | @pmatch_gl id hglob =>
          simp only [const_for_result] at H
          cases hrel : symbol_is_relocatable id <;>
            simp only [hrel, Bool.false_eq_true, ↓reduceIte] at H
          · cases H
            exact ⟨_, by rw [eval_Olea_ptr]; exact eval_addressing_Aglobal _ _ _ _, LD id ofs rfl⟩
          · split at H
            · rename_i heq
              have EQ : ofs = Ptrofs.zero := by simpa [heq] using Ptrofs.eq_spec ofs Ptrofs.zero
              subst EQ; cases H
              exact ⟨_, rfl, LD id _ rfl⟩
            · cases H
      | pmatch_stk hbc =>
          cases H
          have hb : b = sp := bc.bc_stack _ _ hbc STACK
          subst b
          refine ⟨Vptr sp ofs, ?_, .lessdef_refl _⟩
          rw [eval_Olea_ptr, eval_addressing_Ainstack]
          simp only [Val.offset_ptr, Ptrofs.add_zero_l]
      | @pmatch_glo _ _ | @pmatch_glob _ _ | pmatch_stack _ | pmatch_nonstack _ _ | pmatch_top _ =>
          cases H
  | @vmatch_ptr_undef p =>
      cases p with
      | Gl id ofs =>
          simp only [const_for_result] at H
          split at H
          · split at H
            · cases H; exact ⟨_, rfl, .lessdef_undef _⟩
            · cases H
          · cases H
            exact ⟨_, by rw [eval_Olea_ptr]; exact eval_addressing_Aglobal _ _ _ _, .lessdef_undef _⟩
      | Stk ofs =>
          cases H
          exact ⟨_, by rw [eval_Olea_ptr]; exact eval_addressing_Ainstack _ _ _, .lessdef_undef _⟩
      | _ => cases H
  | @vmatch_Uns _ _ _ _ _ | @vmatch_Uns_undef _ _ | @vmatch_Sgn _ _ _ _ _ | @vmatch_Sgn_undef _ _
  | @vmatch_num_undef _ | @vmatch_num_i _ _ | @vmatch_num_l _ _ | @vmatch_num_f _ _ | @vmatch_num_s _ _
  | @vmatch_ifptr_undef _ | @vmatch_ifptr_i _ _ | @vmatch_ifptr_l _ _ | @vmatch_ifptr_f _ _ | @vmatch_ifptr_s _ _
  | @vmatch_ifptr_p _ _ _ _ =>
      cases H

-- Lean: proof step for `cond_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem wrdEqComm {w : Nat} (x y : Wrd w) : (x == y) = (y == x) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)

-- Lean: proof step for `cond_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem wrdCmpSwap {w : Nat} (c : Comparison) (x y : Wrd w) :
    Wrd.cmp (Integers.swap_comparison c) x y = Wrd.cmp c y x := by
  cases c with
  | Ceq => exact wrdEqComm x y
  | Cne => exact congrArg (fun b : Bool => !b) (wrdEqComm x y)
  | Clt | Cle | Cgt | Cge => rfl

-- Lean: proof step for `cond_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem wrdCmpuSwap {w : Nat} (c : Comparison) (x y : Wrd w) :
    Wrd.cmpu (Integers.swap_comparison c) x y = Wrd.cmpu c y x := by
  cases c with
  | Ceq => exact wrdEqComm x y
  | Cne => exact congrArg (fun b : Bool => !b) (wrdEqComm x y)
  | Clt | Cle | Cgt | Cge => rfl

-- Lean: proof step for `cond_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem cmpDifferentBlocksSwap (c : Comparison) :
    Val.cmp_different_blocks (Integers.swap_comparison c) = Val.cmp_different_blocks c := by
  cases c <;> rfl

-- Lean: proof step for `cond_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem cmpuBoolSwap (valid : block → Int → Bool)
    (c : Comparison) (x y : val) :
    Val.cmpu_bool valid (Integers.swap_comparison c) x y = Val.cmpu_bool valid c y x := by
  cases x <;> cases y <;>
    simp [Val.cmpu_bool, wrdCmpuSwap, cmpDifferentBlocksSwap,
      CompCert.Archi.ptr64, and_comm]

-- Lean: proof step for `cond_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem cmpBoolSwap (c : Comparison) (x y : val) :
    Val.cmp_bool (Integers.swap_comparison c) x y = Val.cmp_bool c y x := by
  cases x <;> cases y <;> simp [Val.cmp_bool, wrdCmpSwap]

-- Lean: proof step for `cond_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem cmplBoolSwap (c : Comparison) (x y : val) :
    Val.cmpl_bool (Integers.swap_comparison c) x y = Val.cmpl_bool c y x := by
  cases x <;> cases y <;> simp [Val.cmpl_bool, wrdCmpSwap]

-- Lean: proof step for `cond_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem vmatchIeq {bc : block_classification} {v : val} {n : I32}
    (h : vmatch bc v (.I n)) : v = .Vint n := by
  cases v <;> cases h <;> rfl

-- Lean: proof step for `cond_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem vmatchLeq {bc : block_classification} {v : val} {n : I64}
    (h : vmatch bc v (.L n)) : v = .Vlong n := by
  cases v <;> cases h <;> rfl

-- Lean: proof step for `cond_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem ematchIeq {bc : block_classification} {regs : RTL.regset}
    {ae : aenv} (hmatch : ematch bc regs ae) {r : reg} {n : I32}
    (h : AE.get r ae = .I n) : regs.get r = .Vint n := by
  have hm := hmatch r
  rw [h] at hm
  exact vmatchIeq hm

-- Lean: proof step for `cond_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem ematchLeq {bc : block_classification} {regs : RTL.regset}
    {ae : aenv} (hmatch : ematch bc regs ae) {r : reg} {n : I64}
    (h : AE.get r ae = .L n) : regs.get r = .Vlong n := by
  have hm := hmatch r
  rw [h] at hm
  exact vmatchLeq hm

-- Lean: proof step for `cond_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem cmpluBoolSwap (valid : block → Int → Bool)
    (c : Comparison) (x y : val) :
    Val.cmplu_bool valid (Integers.swap_comparison c) x y = Val.cmplu_bool valid c y x := by
  cases x <;> cases y <;>
    simp [Val.cmplu_bool, wrdCmpuSwap, cmpDifferentBlocksSwap,
      CompCert.Archi.ptr64]
  case Vptr.Vptr b₁ ofs₁ b₂ ofs₂ =>
    by_cases heq : b₁ = b₂
    · subst b₂
      simp only [Val.cmplu_bool, CompCert.Archi.ptr64, Bool.not_true,
        Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
      by_cases h₁ : valid b₁ ofs₁.unsigned = true ∨
          valid b₁ (ofs₁.unsigned - 1) = true
      · by_cases h₂ : valid b₁ ofs₂.unsigned = true ∨
            valid b₁ (ofs₂.unsigned - 1) = true
        · simp [h₁, h₂, wrdCmpuSwap]
          exact wrdCmpuSwap c ofs₁ ofs₂
        · simp [h₁, h₂]
      · simp [h₁]
    · have hne : b₂ ≠ b₁ := Ne.symm heq
      simp [Val.cmplu_bool, heq, hne, cmpDifferentBlocksSwap, and_comm]

-- Lean: proof step for `cond_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem condStrengthReductionCorrect {bc : block_classification}
    {regs : RTL.regset} {ae : aenv}
    (hmatch : ematch bc regs ae) (cond : condition)
    (args : List reg) (m : Mem.mem) :
    let answer := cond_strength_reduction cond args (aregs ae args)
    eval_condition answer.1 (RTL.regs regs answer.2) m =
      eval_condition cond (RTL.regs regs args) m := by
  unfold cond_strength_reduction
  split <;> simp_all [aregs, areg, RTL.regs,
    eval_condition]
  all_goals
    rcases ‹_ ∧ _› with ⟨h₁, h₂⟩
    first
    | rw [ematchIeq hmatch h₁]
      exact cmpBoolSwap _ _ _
    | rw [ematchIeq hmatch h₂]
    | rw [ematchIeq hmatch h₁]
      exact cmpuBoolSwap _ _ _ _
    | rw [ematchLeq hmatch h₁]
      exact cmplBoolSwap _ _ _
    | rw [ematchLeq hmatch h₂]
    | rw [ematchLeq hmatch h₁]
      exact cmpluBoolSwap _ _ _ _


include MATCH in
theorem cond_strength_reduction_correct :
    ∀ cond args vl,
    vl = List.map (fun r => AE.get r ae) args →
    let (cond', args') := cond_strength_reduction cond args vl
    eval_condition cond' e##args' m = eval_condition cond e##args m := by
  intro cond args vl hvl
  subst hvl
  pair_let (cond_strength_reduction cond args (List.map (fun r => AE.get r ae) args))
  exact condStrengthReductionCorrect MATCH cond args m

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem vmatchLeq' {bc : block_classification} {value : val} {n : I64}
    (h : vmatch bc value (.L n)) : value = .Vlong n := by cases h; rfl

-- Lean: proof step for `addr_strength_reduction_32_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem ematchLeq' {bc : block_classification} {regs : RTL.regset}
    {ae : aenv} (hmatch : ematch bc regs ae) {r : reg} {n : I64}
    (h : AE.get r ae = .L n) : regs.get r = .Vlong n := by
  have hm := hmatch r
  rw [h] at hm
  exact vmatchLeq' hm

-- Lean: proof step for `addr_strength_reduction_32_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem vmatchIeq' {bc : block_classification} {value : val} {n : I32}
    (h : vmatch bc value (.I n)) : value = .Vint n := by cases h; rfl

-- Lean: proof step for `addr_strength_reduction_32_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem ematchIeq' {bc : block_classification} {regs : RTL.regset}
    {ae : aenv} (hmatch : ematch bc regs ae) {r : reg} {n : I32}
    (h : AE.get r ae = .I n) : regs.get r = .Vint n := by
  have hm := hmatch r
  rw [h] at hm
  exact vmatchIeq' hm

-- Lean: proof step for `addr_strength_reduction_32_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem reprSignedAdd32 (n : I32) (ofs : Int) :
    Wrd.repr 32 (Wrd.signed n + ofs) = n + Wrd.repr 32 ofs := by
  change BitVec.ofInt 32 (n.toInt + ofs) = n + BitVec.ofInt 32 ofs
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt]

-- Lean: proof step for `addr_strength_reduction_32_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem reprSignedMulAdd32 (n : I32) (scale ofs : Int) :
    Wrd.repr 32 (Wrd.signed n * scale + ofs) =
      n * Wrd.repr 32 scale + Wrd.repr 32 ofs := by
  change BitVec.ofInt 32 (n.toInt * scale + ofs) =
    n * BitVec.ofInt 32 scale + BitVec.ofInt 32 ofs
  rw [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt]

-- Lean: proof step for `addr_strength_reduction_32_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem generic32IndexedLeft (n : I32) (v : val) (ofs : Int) :
    Val.add (Val.add (.Vint n) v) (.Vint (Wrd.repr 32 ofs)) =
      Val.add v (.Vint (Wrd.repr 32 (Wrd.signed n + ofs))) := by
  cases v <;> simp [Val.add, CompCert.Archi.ptr64, Wrd.add,
    reprSignedAdd32]
  all_goals try ac_rfl

-- Lean: proof step for `addr_strength_reduction_32_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem generic32IndexedRight (v : val) (n : I32) (ofs : Int) :
    Val.add (Val.add v (.Vint n)) (.Vint (Wrd.repr 32 ofs)) =
      Val.add v (.Vint (Wrd.repr 32 (Wrd.signed n + ofs))) := by
  cases v <;> simp [Val.add, CompCert.Archi.ptr64, Wrd.add,
    reprSignedAdd32]
  all_goals try ac_rfl

-- Lean: proof step for `addr_strength_reduction_32_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem generic32ScaledRight (v : val) (n : I32) (scale ofs : Int) :
    Val.add v
        (Val.add (Values.Val.mul (.Vint n) (.Vint (Wrd.repr 32 scale)))
          (.Vint (Wrd.repr 32 ofs))) =
      Val.add v (.Vint (Wrd.repr 32 (Wrd.signed n * scale + ofs))) := by
  cases v <;> simp [Values.Val.mul, Int.mul, Val.add, CompCert.Archi.ptr64, Wrd.add,
    Wrd.mul, reprSignedMulAdd32]
  all_goals try ac_rfl

-- Lean: proof step for `addr_strength_reduction_32_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem generic32ScaledLeft (n : I32) (v : val) (scale ofs : Int) :
    Val.add (.Vint n)
        (Val.add (Values.Val.mul v (.Vint (Wrd.repr 32 scale)))
          (.Vint (Wrd.repr 32 ofs))) =
      Val.add (Values.Val.mul v (.Vint (Wrd.repr 32 scale)))
        (.Vint (Wrd.repr 32 (Wrd.signed n + ofs))) := by
  cases v <;> simp [Values.Val.mul, Int.mul, Val.add, CompCert.Archi.ptr64, Wrd.add,
    reprSignedAdd32]
  all_goals try ac_rfl

-- Lean: proof step for `addr_strength_reduction_32_generic_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxHeartbeats 1000000 in
private theorem addrStrengthReduction32GenericCorrect {ge : RTL.genv}
    {bc : block_classification} {regs : RTL.regset} {ae : aenv} {sp : block}
    (hmatch : ematch bc regs ae)
    (addr : addressing) (args : List reg) {value : val}
    (heval : eval_addressing32 ge (.Vptr sp Ptrofs.zero) addr
      (RTL.regs regs args) = some value) :
    let answer := addr_strength_reduction_32_generic addr args (aregs ae args)
    ∃ targetValue,
      eval_addressing32 ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) = some targetValue ∧
      Val.lessdef value targetValue := by
  generalize hvals : aregs ae args = vals
  fun_cases addr_strength_reduction_32_generic addr args vals
  all_goals simp only [aregs, areg, RTL.regs] at *
  all_goals try exact ⟨value, heval, .lessdef_refl _⟩
  case case1 =>
    rename_i ofs r₁ r₂ n av
    have ha : AE.get r₁ ae = .I n := by
      simpa [areg] using (List.cons.inj hvals).1
    have hr := ematchIeq' hmatch ha
    simp [eval_addressing32] at heval ⊢
    subst value
    rw [hr, generic32IndexedLeft]
    exact .lessdef_refl _
  case case2 =>
    rename_i ofs r₁ r₂ av n hne
    have ht := (List.cons.inj hvals).2
    have ha : AE.get r₂ ae = .I n := by
      simpa [areg] using (List.cons.inj ht).1
    have hr := ematchIeq' hmatch ha
    simp [eval_addressing32] at heval ⊢
    subst value
    rw [hr, generic32IndexedRight]
    exact .lessdef_refl _
  case case3 =>
    rename_i scale ofs r₁ r₂ av n
    have ht := (List.cons.inj hvals).2
    have ha : AE.get r₂ ae = .I n := by
      simpa [areg] using (List.cons.inj ht).1
    have hr := ematchIeq' hmatch ha
    simp [eval_addressing32] at heval ⊢
    subst value
    rw [hr, generic32ScaledRight]
    exact .lessdef_refl _
  case case4 =>
    rename_i scale ofs r₁ r₂ n av hne
    have ha : AE.get r₁ ae = .I n := by
      simpa [areg] using (List.cons.inj hvals).1
    have hr := ematchIeq' hmatch ha
    simp [eval_addressing32] at heval ⊢
    subst value
    rw [hr, generic32ScaledLeft]
    exact .lessdef_refl _

include MATCH in
theorem addr_strength_reduction_32_generic_correct :
    ∀ addr args vl res,
    vl = List.map (fun r => AE.get r ae) args →
    eval_addressing32 ge (Vptr sp Ptrofs.zero) addr e##args = some res →
    let (addr', args') := addr_strength_reduction_32_generic addr args vl
    ∃ res', eval_addressing32 ge (Vptr sp Ptrofs.zero) addr' e##args' = some res' ∧
      Val.lessdef res res' := by
  intro addr args vl res hvl h
  subst hvl
  pair_let (addr_strength_reduction_32_generic addr args (List.map (fun r => AE.get r ae) args))
  from_step (addrStrengthReduction32GenericCorrect MATCH addr args h)

-- Lean: proof step for `addr_strength_reduction_32_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem addrStrengthReduction32Correct {ge : RTL.genv}
    {bc : block_classification} {regs : RTL.regset} {ae : aenv} {sp : block}
    (hmatch : ematch bc regs ae)
    (addr : addressing) (args : List reg) {value : val}
    (heval : eval_addressing32 ge (.Vptr sp Ptrofs.zero) addr
      (RTL.regs regs args) = some value) :
    let answer := addr_strength_reduction_32 addr args (aregs ae args)
    ∃ targetValue,
      eval_addressing32 ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) = some targetValue ∧
      Val.lessdef value targetValue := by
  unfold addr_strength_reduction_32
  simp only [Archi.ptr64, CompCert.Archi.ptr64, if_true]
  exact addrStrengthReduction32GenericCorrect hmatch addr args heval


include MATCH in
theorem addr_strength_reduction_32_correct :
    ∀ addr args vl res,
    vl = List.map (fun r => AE.get r ae) args →
    eval_addressing32 ge (Vptr sp Ptrofs.zero) addr e##args = some res →
    let (addr', args') := addr_strength_reduction_32 addr args vl
    ∃ res', eval_addressing32 ge (Vptr sp Ptrofs.zero) addr' e##args' = some res' ∧
      Val.lessdef res res' := by
  intro addr args vl res hvl h
  subst hvl
  pair_let (addr_strength_reduction_32 addr args (List.map (fun r => AE.get r ae) args))
  from_step (addrStrengthReduction32Correct MATCH addr args h)

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem ptrofsOfInt64Eq (n : I64) : Ptrofs.of_int64 n = n := by
  simp [Ptrofs.of_int64, Wrd.repr, Wrd.unsigned]

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem reprSigned64 (n : I64) : Wrd.repr 64 (Wrd.signed n) = n := by
  apply BitVec.eq_of_toNat_eq
  simp [Wrd.repr, Wrd.signed]

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem reprAdd64 (a b : Int) :
    Wrd.repr 64 (a + b) = Wrd.repr 64 a + Wrd.repr 64 b :=
  BitVec.ofInt_add a b

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem reprMul64 (a b : Int) :
    Wrd.repr 64 (a * b) = Wrd.repr 64 a * Wrd.repr 64 b :=
  BitVec.ofInt_mul a b

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem genericIndexedLeft (n : I64) (v : val) (ofs : Int) :
    Val.addl (Val.addl (.Vlong n) v) (.Vlong (Wrd.repr 64 ofs)) =
      Val.addl v (.Vlong (Wrd.repr 64 (Wrd.signed n + ofs))) := by
  cases v <;>
    simp [Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64Eq, Ptrofs.add,
      Wrd.add, reprAdd64, reprSigned64]
  all_goals try ac_rfl

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem genericIndexedRight (v : val) (n : I64) (ofs : Int) :
    Val.addl (Val.addl v (.Vlong n)) (.Vlong (Wrd.repr 64 ofs)) =
      Val.addl v (.Vlong (Wrd.repr 64 (Wrd.signed n + ofs))) := by
  cases v <;>
    simp [Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64Eq, Ptrofs.add,
      Wrd.add, reprAdd64, reprSigned64]
  all_goals try ac_rfl

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem genericScaledRight (v : val) (n : I64) (scale ofs : Int) :
    Val.addl v
        (Val.addl (Values.Val.mull (.Vlong n) (.Vlong (Wrd.repr 64 scale)))
          (.Vlong (Wrd.repr 64 ofs))) =
      Val.addl v (.Vlong (Wrd.repr 64 (Wrd.signed n * scale + ofs))) := by
  cases v <;>
    simp [Values.Val.mull, Int64.mul, Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64Eq,
      Ptrofs.add, Wrd.add, reprAdd64, reprMul64, reprSigned64, Wrd.mul]
  all_goals try ac_rfl

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem genericScaledLeft (n : I64) (v : val) (scale ofs : Int) :
    Val.addl (.Vlong n)
        (Val.addl (Values.Val.mull v (.Vlong (Wrd.repr 64 scale)))
          (.Vlong (Wrd.repr 64 ofs))) =
      Val.addl (Values.Val.mull v (.Vlong (Wrd.repr 64 scale)))
        (.Vlong (Wrd.repr 64 (Wrd.signed n + ofs))) := by
  cases v <;>
    simp [Values.Val.mull, Int64.mul, Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64Eq,
      Ptrofs.add, Wrd.add, reprAdd64, reprSigned64]
  all_goals try ac_rfl

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem addlConstLessdef {left right : val}
    (h : Val.lessdef left right) (n : I64) :
    Val.lessdef (Val.addl left (.Vlong n)) (Val.addl right (.Vlong n)) := by
  cases h <;> simp [Val.addl] <;> constructor

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem valAddlComm (left right : val) :
    Val.addl left right = Val.addl right left := by
  cases left <;> cases right <;>
    simp [Val.addl, CompCert.Archi.ptr64, BitVec.add_comm]

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem shiftSymbolAddress64 {F V : Type} (ge : Genv.t F V)
    (id : AST.ident) (ofs : Ptrofs) (delta : Int) :
    Genv.symbol_address ge id (Ptrofs.add ofs (Ptrofs.repr delta)) =
      Val.addl (Genv.symbol_address ge id ofs) (.Vlong (Wrd.repr 64 delta)) := by
  unfold Genv.symbol_address
  split <;> simp [Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64Eq,
    Ptrofs.repr, Ptrofs.add, Wrd.add]

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem shiftStackAddress64 (sp : block) (ofs : Ptrofs) (delta : Int) :
    Val.offset_ptr (.Vptr sp Ptrofs.zero)
        (Ptrofs.add ofs (Ptrofs.repr delta)) =
      Val.addl (.Vptr sp ofs) (.Vlong (Wrd.repr 64 delta)) := by
  simp [Val.offset_ptr, Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64Eq,
    Ptrofs.add, Wrd.add]
  ac_rfl

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem shiftSymbolAddress64Long {F V : Type} (ge : Genv.t F V)
    (id : AST.ident) (ofs : Ptrofs) (n : I64) :
    Genv.symbol_address ge id (Ptrofs.add ofs (Ptrofs.of_int64 n)) =
      Val.addl (Genv.symbol_address ge id ofs) (.Vlong n) := by
  unfold Genv.symbol_address
  split <;> simp [Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64Eq,
    Ptrofs.add, Wrd.add]

-- Lean: proof step used by the lemmas below (ADAPTATIONS O3).
private theorem shiftStackAddress64Long (sp : block) (ofs : Ptrofs) (n : I64) :
    .Vptr sp (Ptrofs.add ofs (Ptrofs.of_int64 n)) =
      Val.addl (.Vptr sp ofs) (.Vlong n) := by
  simp [Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64Eq]

-- Lean: proof step for `addr_strength_reduction_64_generic_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxHeartbeats 1000000 in
private theorem addrStrengthReduction64GenericCorrect {ge : RTL.genv}
    {bc : block_classification} {regs : RTL.regset} {ae : aenv}
    (hmatch : ematch bc regs ae) (sp : block)
    (addr : addressing) (args : List reg) {value : val}
    (heval : eval_addressing64 ge (.Vptr sp Ptrofs.zero) addr
      (RTL.regs regs args) = some value) :
    let answer := addr_strength_reduction_64_generic addr args (aregs ae args)
    ∃ targetValue,
      eval_addressing64 ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) = some targetValue ∧
      Val.lessdef value targetValue := by
  generalize hvals : aregs ae args = vals
  fun_cases addr_strength_reduction_64_generic addr args vals
  all_goals simp only [aregs, areg, RTL.regs] at *
  all_goals try exact ⟨value, heval, .lessdef_refl _⟩
  case case1 =>
    rename_i ofs r₁ r₂ n av
    have hr : regs.get r₁ = .Vlong n := by
      apply ematchLeq' hmatch
      simpa [areg] using (List.cons.inj hvals).1
    simp [eval_addressing64] at heval ⊢
    subst value
    rw [hr, genericIndexedLeft]
    exact .lessdef_refl _
  case case2 =>
    rename_i ofs r₁ r₂ av n hne
    have hr : regs.get r₂ = .Vlong n := by
      apply ematchLeq' hmatch
      have ht := (List.cons.inj hvals).2
      simpa [areg] using (List.cons.inj ht).1
    simp [eval_addressing64] at heval ⊢
    subst value
    rw [hr, genericIndexedRight]
    exact .lessdef_refl _
  case case3 =>
    rename_i scale ofs r₁ r₂ av n
    have hr : regs.get r₂ = .Vlong n := by
      apply ematchLeq' hmatch
      have ht := (List.cons.inj hvals).2
      simpa [areg] using (List.cons.inj ht).1
    simp [eval_addressing64] at heval ⊢
    subst value
    rw [hr, genericScaledRight]
    exact .lessdef_refl _
  case case4 =>
    rename_i scale ofs r₁ r₂ n av hne
    have hr : regs.get r₁ = .Vlong n := by
      apply ematchLeq' hmatch
      simpa [areg] using (List.cons.inj hvals).1
    simp [eval_addressing64] at heval ⊢
    subst value
    rw [hr, genericScaledLeft]
    exact .lessdef_refl _


include MATCH in
theorem addr_strength_reduction_64_generic_correct :
    ∀ addr args vl res,
    vl = List.map (fun r => AE.get r ae) args →
    eval_addressing64 ge (Vptr sp Ptrofs.zero) addr e##args = some res →
    let (addr', args') := addr_strength_reduction_64_generic addr args vl
    ∃ res', eval_addressing64 ge (Vptr sp Ptrofs.zero) addr' e##args' = some res' ∧
      Val.lessdef res res' := by
  intro addr args vl res hvl h
  subst hvl
  pair_let (addr_strength_reduction_64_generic addr args (List.map (fun r => AE.get r ae) args))
  from_step (addrStrengthReduction64GenericCorrect MATCH sp addr args h)

-- Lean: proof step for `addr_strength_reduction_64_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxHeartbeats 1000000 in
private theorem addrStrengthReduction64Correct {ge : RTL.genv}
    {bc : block_classification} {regs : RTL.regset} {ae : aenv} {sp : block}
    (hmatch : ematch bc regs ae)
    (hgenv : genv_match bc ge) (hstack : bc sp = .BCstack)
    (addr : addressing) (args : List reg) {value : val}
    (heval : eval_addressing64 ge (.Vptr sp Ptrofs.zero) addr
      (RTL.regs regs args) = some value) :
    let answer := addr_strength_reduction_64 addr args (aregs ae args)
    ∃ targetValue,
      eval_addressing64 ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) = some targetValue ∧
      Val.lessdef value targetValue := by
  unfold addr_strength_reduction_64
  simp only [Archi.ptr64, CompCert.Archi.ptr64, Bool.not_true, if_false]
  generalize hvals : aregs ae args = vals
  fun_cases addr_strength_reduction_64 addr args vals
  all_goals simp only [CompCert.Archi.ptr64, Archi.ptr64, CompCert.Archi.ptr64,
    Bool.false_eq_true, if_false,
    eq_self, true_and, if_true] at *
  all_goals simp only [aregs, areg, RTL.regs] at *
  all_goals try exact addrStrengthReduction64GenericCorrect hmatch sp addr args heval
  case case1 =>
    simp [Archi.ptr64, CompCert.Archi.ptr64] at *
  case case2 =>
    rename_i hptr ofs r id n
    have ha : AE.get r ae = .Ptr (.Gl id n) := by
      simpa [areg] using (List.cons.inj hvals).1
    have hm := hmatch r
    rw [ha] at hm
    have hld := vmatch_ptr_gl _ _ _ _ _ hgenv hm
    simp [eval_addressing64] at heval ⊢
    subst value
    rw [shiftSymbolAddress64 ge]
    refine ⟨_, ⟨rfl, rfl⟩, ?_⟩
    exact addlConstLessdef hld _
  case case3 =>
    rename_i hptr ofs r n
    have ha : AE.get r ae = .Ptr (.Stk n) := by
      simpa [areg] using (List.cons.inj hvals).1
    have hm := hmatch r
    rw [ha] at hm
    have hld := vmatch_ptr_stk _ _ _ _ hm hstack
    simp [eval_addressing64] at heval ⊢
    subst value
    rw [shiftStackAddress64]
    refine ⟨_, ⟨rfl, rfl⟩, ?_⟩
    exact addlConstLessdef hld _
  case case4 =>
    rename_i hptr ofs r₁ r₂ id n₁ n₂
    have hv := List.cons.inj hvals
    have ha₁ : AE.get r₁ ae = .Ptr (.Gl id n₁) := by
      simpa [areg] using hv.1
    have ha₂ : AE.get r₂ ae = .L n₂ := by
      simpa [areg] using (List.cons.inj hv.2).1
    have hm₁ := hmatch r₁
    rw [ha₁] at hm₁
    have hld := vmatch_ptr_gl _ _ _ _ _ hgenv hm₁
    have hr₂ := ematchLeq' hmatch ha₂
    simp [eval_addressing64] at heval ⊢
    subst value
    rw [hr₂, shiftSymbolAddress64 ge, shiftSymbolAddress64Long ge]
    refine ⟨_, ⟨rfl, rfl⟩, ?_⟩
    exact addlConstLessdef (addlConstLessdef hld n₂) _
  case case5 =>
    rename_i hptr ofs r₁ r₂ n₁ id n₂
    have hv := List.cons.inj hvals
    have ha₁ : AE.get r₁ ae = .L n₁ := by
      simpa [areg] using hv.1
    have ha₂ : AE.get r₂ ae = .Ptr (.Gl id n₂) := by
      simpa [areg] using (List.cons.inj hv.2).1
    have hm₂ := hmatch r₂
    rw [ha₂] at hm₂
    have hld := vmatch_ptr_gl _ _ _ _ _ hgenv hm₂
    have hr₁ := ematchLeq' hmatch ha₁
    simp [eval_addressing64] at heval ⊢
    subst value
    rw [hr₁, valAddlComm (.Vlong n₁), shiftSymbolAddress64 ge,
      shiftSymbolAddress64Long ge]
    refine ⟨_, ⟨rfl, rfl⟩, ?_⟩
    exact addlConstLessdef (addlConstLessdef hld n₁) _
  case case6 =>
    rename_i hptr ofs r₁ r₂ n₁ n₂
    have hv := List.cons.inj hvals
    have ha₁ : AE.get r₁ ae = .Ptr (.Stk n₁) := by
      simpa [areg] using hv.1
    have ha₂ : AE.get r₂ ae = .L n₂ := by
      simpa [areg] using (List.cons.inj hv.2).1
    have hm₁ := hmatch r₁
    rw [ha₁] at hm₁
    have hld := vmatch_ptr_stk _ _ _ _ hm₁ hstack
    have hr₂ := ematchLeq' hmatch ha₂
    simp [eval_addressing64] at heval ⊢
    subst value
    rw [hr₂]
    refine ⟨Val.addl (Val.addl (.Vptr sp n₁) (.Vlong n₂))
      (.Vlong (Wrd.repr 64 ofs)), ?_, ?_⟩
    · constructor
      · rfl
      · simp [Val.offset_ptr, Val.addl, CompCert.Archi.ptr64,
          ptrofsOfInt64Eq, Ptrofs.repr, Ptrofs.add, Wrd.add]
        ac_rfl
    · exact addlConstLessdef (addlConstLessdef hld n₂) _
  case case7 =>
    rename_i hptr ofs r₁ r₂ n₁ n₂
    have hv := List.cons.inj hvals
    have ha₁ : AE.get r₁ ae = .L n₁ := by
      simpa [areg] using hv.1
    have ha₂ : AE.get r₂ ae = .Ptr (.Stk n₂) := by
      simpa [areg] using (List.cons.inj hv.2).1
    have hm₂ := hmatch r₂
    rw [ha₂] at hm₂
    have hld := vmatch_ptr_stk _ _ _ _ hm₂ hstack
    have hr₁ := ematchLeq' hmatch ha₁
    simp [eval_addressing64] at heval ⊢
    subst value
    rw [hr₁, valAddlComm (.Vlong n₁)]
    refine ⟨Val.addl (Val.addl (.Vptr sp n₂) (.Vlong n₁))
      (.Vlong (Wrd.repr 64 ofs)), ?_, ?_⟩
    · constructor
      · rfl
      · simp [Val.offset_ptr, Val.addl, CompCert.Archi.ptr64,
          ptrofsOfInt64Eq, Ptrofs.repr, Ptrofs.add, Wrd.add]
        ac_rfl
    · exact addlConstLessdef (addlConstLessdef hld n₁) _
  case case8 =>
    rename_i hptr scale ofs r₁ r₂ id n₁ n₂
    have hv := List.cons.inj hvals
    have ha₁ : AE.get r₁ ae = .Ptr (.Gl id n₁) := by
      simpa [areg] using hv.1
    have ha₂ : AE.get r₂ ae = .L n₂ := by
      simpa [areg] using (List.cons.inj hv.2).1
    have hm₁ := hmatch r₁
    rw [ha₁] at hm₁
    have hld := vmatch_ptr_gl _ _ _ _ _ hgenv hm₁
    have hr₂ := ematchLeq' hmatch ha₂
    simp [eval_addressing64] at heval ⊢
    subst value
    rw [hr₂]
    rw [← Val.addl_assoc, shiftSymbolAddress64 ge,
      shiftSymbolAddress64Long ge]
    refine ⟨_, ⟨rfl, rfl⟩, ?_⟩
    exact addlConstLessdef
      (addlConstLessdef hld (Wrd.mul n₂ (Wrd.repr 64 scale))) _
  case case9 =>
    subst vals
    exact addrStrengthReduction64GenericCorrect hmatch sp addr args heval


include GENV STACK MATCH in
theorem addr_strength_reduction_64_correct :
    ∀ addr args vl res,
    vl = List.map (fun r => AE.get r ae) args →
    eval_addressing64 ge (Vptr sp Ptrofs.zero) addr e##args = some res →
    let (addr', args') := addr_strength_reduction_64 addr args vl
    ∃ res', eval_addressing64 ge (Vptr sp Ptrofs.zero) addr' e##args' = some res' ∧
      Val.lessdef res res' := by
  intro addr args vl res hvl h
  subst hvl
  pair_let (addr_strength_reduction_64 addr args (List.map (fun r => AE.get r ae) args))
  from_step (addrStrengthReduction64Correct MATCH GENV STACK addr args h)

-- Lean: proof step for `addr_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem addrStrengthReductionCorrect {ge : RTL.genv}
    {bc : block_classification} {regs : RTL.regset} {ae : aenv} {sp : block}
    (hmatch : ematch bc regs ae)
    (hgenv : genv_match bc ge) (hstack : bc sp = .BCstack)
    (addr : addressing) (args : List reg) {value : val}
    (heval : eval_addressing ge (.Vptr sp Ptrofs.zero) addr
      (RTL.regs regs args) = some value) :
    let answer := addr_strength_reduction addr args (aregs ae args)
    ∃ targetValue,
      eval_addressing ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) = some targetValue ∧
      Val.lessdef value targetValue := by
  simp only [eval_addressing, Archi.ptr64, CompCert.Archi.ptr64, if_true] at heval ⊢
  unfold addr_strength_reduction
  simp only [Archi.ptr64, CompCert.Archi.ptr64, if_true]
  generalize hanswer : addr_strength_reduction_64 addr args
      (aregs ae args) = answer
  rcases answer with ⟨addr', args'⟩
  have hs := addrStrengthReduction64Correct hmatch hgenv hstack addr args heval
  rw [hanswer] at hs
  cases hv : addressing_valid addr'
  · simp only [hv, Bool.false_eq_true, if_false]
    exact ⟨value, heval, .lessdef_refl _⟩
  · simp only [hv, if_true]
    exact hs


include GENV STACK MATCH in
theorem addr_strength_reduction_correct :
    ∀ addr args vl res,
    vl = List.map (fun r => AE.get r ae) args →
    eval_addressing ge (Vptr sp Ptrofs.zero) addr e##args = some res →
    let (addr', args') := addr_strength_reduction addr args vl
    ∃ res', eval_addressing ge (Vptr sp Ptrofs.zero) addr' e##args' = some res' ∧
      Val.lessdef res res' := by
  intro addr args vl res hvl h
  subst hvl
  pair_let (addr_strength_reduction addr args (List.map (fun r => AE.get r ae) args))
  from_step (addrStrengthReductionCorrect MATCH GENV STACK addr args h)

-- Lean: proof step for `make_cmp_base_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeCmpBaseCorrect {ge : RTL.genv}
    {bc : block_classification} {regs : RTL.regset} {ae : aenv}
    (hmatch : ematch bc regs ae) (cond : condition)
    (args : List reg) (m : Mem.mem) (sp : val) :
    let answer := make_cmp_base cond args (aregs ae args)
    ∃ value,
      eval_operation ge sp answer.1 (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.of_optbool (eval_condition cond (RTL.regs regs args) m)) value := by
  unfold make_cmp_base
  generalize hanswer : cond_strength_reduction cond args
      (aregs ae args) = answer
  rcases answer with ⟨cond', args'⟩
  have heq := condStrengthReductionCorrect hmatch cond args m
  rw [hanswer] at heq
  refine ⟨Val.of_optbool (eval_condition cond' (RTL.regs regs args') m), ?_, ?_⟩
  · rfl
  · rw [heq]
    exact .lessdef_refl _


include MATCH in
theorem make_cmp_base_correct :
    ∀ c args vl,
    vl = List.map (fun r => AE.get r ae) args →
    let (op', args') := make_cmp_base c args vl
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op' e##args' m = some v ∧
      Val.lessdef (Val.of_optbool (eval_condition c e##args m)) v := by
  intro c args vl hvl
  subst hvl
  pair_let (make_cmp_base c args (List.map (fun r => AE.get r ae) args))
  from_step (makeCmpBaseCorrect (ge := ge) MATCH c args m (Vptr sp Ptrofs.zero))

-- Lean: proof step for `make_cast16unsigned_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem aregOne {ae : aenv} {r : reg} {v : aval}
    (h : [areg ae r] = [v]) : AE.get r ae = v := by
  simpa [areg] using (List.cons.inj h).1

-- Lean: proof step for `make_cast16unsigned_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem aregTwoLeft {ae : aenv} {r₁ r₂ : reg} {v₁ v₂ : aval}
    (h : [areg ae r₁, areg ae r₂] = [v₁, v₂]) :
    AE.get r₁ ae = v₁ := by
  simpa [areg] using (List.cons.inj h).1

-- Lean: proof step for `make_cast16unsigned_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem aregTwoRight {ae : aenv} {r₁ r₂ : reg} {v₁ v₂ : aval}
    (h : [areg ae r₁, areg ae r₂] = [v₁, v₂]) :
    AE.get r₂ ae = v₂ := by
  have ht := (List.cons.inj h).2
  simpa [areg] using (List.cons.inj ht).1

-- Lean: proof step for `make_cast16unsigned_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem ematchI {bc : block_classification} {regs : RTL.regset} {ae : aenv}
    (hm : ematch bc regs ae) {r : reg} {n : I32}
    (h : AE.get r ae = .I n) : regs.get r = .Vint n := by
  have hv := hm r
  rw [h] at hv
  have heq : ∀ {v : val}, vmatch bc v (.I n) → v = .Vint n := by
    intro v hv
    cases v <;> cases hv <;> rfl
  exact heq hv

-- Lean: proof step for `make_cast16unsigned_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem ematchL {bc : block_classification} {regs : RTL.regset} {ae : aenv}
    (hm : ematch bc regs ae) {r : reg} {n : I64}
    (h : AE.get r ae = .L n) : regs.get r = .Vlong n := by
  have hv := hm r
  rw [h] at hv
  have heq : ∀ {v : val}, vmatch bc v (.L n) → v = .Vlong n := by
    intro v hv
    cases v <;> cases hv <;> rfl
  exact heq hv

-- Lean: proof step for `make_cast16unsigned_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem ematchF {bc : block_classification} {regs : RTL.regset} {ae : aenv}
    (hm : ematch bc regs ae) {r : reg} {n : CFloat}
    (h : AE.get r ae = .F n) : regs.get r = .Vfloat n := by
  have hv := hm r
  rw [h] at hv
  have heq : ∀ {v : val}, vmatch bc v (.F n) → v = .Vfloat n := by
    intro v hv
    cases v <;> cases hv <;> rfl
  exact heq hv

-- Lean: proof step for `make_cast16unsigned_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem ematchFS {bc : block_classification} {regs : RTL.regset} {ae : aenv}
    (hm : ematch bc regs ae) {r : reg} {n : CFloat32}
    (h : AE.get r ae = .FS n) : regs.get r = .Vsingle n := by
  have hv := hm r
  rw [h] at hv
  have heq : ∀ {v : val}, vmatch bc v (.FS n) → v = .Vsingle n := by
    intro v hv
    cases v <;> cases hv <;> rfl
  exact heq hv

-- Lean: proof step for `make_cast16unsigned_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem subAsAddNeg (value : val) (n : I32) :
    Val.sub value (.Vint n) = Val.add value (.Vint (Wrd.neg n)) := by
  cases value <;> simp [Val.sub, Val.add, Wrd.neg, CompCert.Archi.ptr64,
    Archi.ptr64, BitVec.sub_eq_add_neg]

-- Lean: proof step for `make_cast16unsigned_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem sublAsAddlNeg (value : val) (n : I64) :
    Val.subl value (.Vlong n) = Val.addl value (.Vlong (Wrd.neg n)) := by
  have hof : ∀ x : I64, Ptrofs.of_int64 x = x := by
    intro x
    simp [Ptrofs.of_int64, Wrd.repr, Wrd.unsigned]
  cases value <;> simp [Val.subl, Val.addl, Wrd.neg, CompCert.Archi.ptr64,
    Ptrofs.sub, Ptrofs.add, hof, Wrd.sub, Wrd.add, BitVec.sub_eq_add_neg]

-- Lean: proof step for `make_andimm_correct`, over Rocq's `is_uns`.
private theorem andEqZeroOfIsUns {n : _root_.Int} {i mask : I32}
    (_hn : 0 ≤ n) (hi : is_uns n i) (hz : Int.zero_ext n mask = Int.zero) :
    Int.and i mask = Int.zero := by
  apply Int.same_bits_eq; intro m hm
  rw [Int.bits_and _ _ _ hm, Int.bits_zero]
  by_cases h : m < n
  · have H := congrArg (fun x => Int.testbit x m) hz
    simp only [Int.bits_zero_ext _ _ _ hm.1, if_pos h, Int.bits_zero] at H
    rw [H]; simp
  · rw [hi m hm (by omega)]; simp

-- Lean: proof step for `make_cmp_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem vmatchUnsOne {bc : block_classification} {value : val}
    (h : vmatch bc value (.Uns .Ptop 1)) :
    value = .Vundef ∨ value = .Vint 0 ∨ value = .Vint 1 := by
  cases h with
  | @vmatch_Uns _ i _ _ hi =>
      right
      rcases is_uns_1 i hi with h0 | h1
      · left; rw [h0]; rfl
      · right; rw [h1]; rfl
  | vmatch_Uns_undef => exact Or.inl rfl

-- Lean: proof step for `make_cmp_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeCmpCorrect {ge : RTL.genv}
    {bc : block_classification} {regs : RTL.regset} {ae : aenv} {sp : block}
    (hmatch : ematch bc regs ae) (cond : condition)
    (args : List reg) (mem : Mem.mem) :
    let answer := make_cmp cond args (aregs ae args)
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) mem = some value ∧
      Val.lessdef (Val.of_optbool (eval_condition cond (RTL.regs regs args) mem)) value := by
  generalize hvals : aregs ae args = vals
  unfold make_cmp
  fun_cases make_cmp cond args vals
  all_goals simp only [make_cmp]
  case case1 =>
    rename_i n r abstract
    unfold make_cmp_imm_eq
    split
    · rename_i ht
      simp only [Bool.and_eq_true, proj_sumbool, decide_eq_true_eq] at ht
      rcases ht with ⟨rfl, hincl⟩
      have hm := hmatch r
      rw [aregOne hvals] at hm
      rcases vmatchUnsOne (vmatch_ge _ _ _ _ (vincl_ge _ _ hincl) hm) with hv | hv | hv <;>
        simp [eval_operation, eval_condition, RTL.regs, hv,
          Val.of_optbool, Val.of_bool, Vfalse, Vtrue, Val.cmp_bool,
          Wrd.cmp, Wrd.eq, Wrd.xor] <;> constructor
    · split
      · rename_i ht
        simp only [Bool.and_eq_true, proj_sumbool, decide_eq_true_eq] at ht
        rcases ht with ⟨rfl, hincl⟩
        have hm := hmatch r
        rw [aregOne hvals] at hm
        rcases vmatchUnsOne (vmatch_ge _ _ _ _ (vincl_ge _ _ hincl) hm) with hv | hv | hv <;>
          simp [eval_operation, eval_condition, RTL.regs, hv,
            Val.of_optbool, Val.of_bool, Vfalse, Vtrue, Val.cmp_bool, 
            Wrd.cmp, Wrd.eq, Wrd.xor] <;> constructor
      · rw [← hvals]
        exact
          (makeCmpBaseCorrect hmatch (.Ccompimm .Ceq n) [r] mem
            (.Vptr sp Ptrofs.zero))
  case case2 =>
    rename_i n r abstract
    unfold make_cmp_imm_ne
    split
    · rename_i ht
      simp only [Bool.and_eq_true, proj_sumbool, decide_eq_true_eq] at ht
      rcases ht with ⟨rfl, hincl⟩
      have hm := hmatch r
      rw [aregOne hvals] at hm
      rcases vmatchUnsOne (vmatch_ge _ _ _ _ (vincl_ge _ _ hincl) hm) with hv | hv | hv <;>
        simp [eval_operation, eval_condition, RTL.regs, hv,
          Val.of_optbool, Val.of_bool, Vfalse, Vtrue, Val.cmp_bool,
          Wrd.cmp, Wrd.eq, Wrd.xor] <;> constructor
    · split
      · rename_i ht
        simp only [Bool.and_eq_true, proj_sumbool, decide_eq_true_eq] at ht
        rcases ht with ⟨rfl, hincl⟩
        have hm := hmatch r
        rw [aregOne hvals] at hm
        rcases vmatchUnsOne (vmatch_ge _ _ _ _ (vincl_ge _ _ hincl) hm) with hv | hv | hv <;>
          simp [eval_operation, eval_condition, RTL.regs, hv,
            Val.of_optbool, Val.of_bool, Vfalse, Vtrue, Val.cmp_bool, 
            Wrd.cmp, Wrd.eq, Wrd.xor] <;> constructor
      · rw [← hvals]
        exact
          (makeCmpBaseCorrect hmatch (.Ccompimm .Cne n) [r] mem
            (.Vptr sp Ptrofs.zero))
  case case3 =>
    rename_i n r abstract
    unfold make_cmp_imm_eq
    split
    · rename_i ht
      simp only [Bool.and_eq_true, proj_sumbool, decide_eq_true_eq] at ht
      rcases ht with ⟨rfl, hincl⟩
      have hm := hmatch r
      rw [aregOne hvals] at hm
      rcases vmatchUnsOne (vmatch_ge _ _ _ _ (vincl_ge _ _ hincl) hm) with hv | hv | hv <;>
        simp [eval_operation, eval_condition, RTL.regs, hv,
          Val.of_optbool, Val.of_bool, Vfalse, Vtrue, Val.cmpu_bool,
          Wrd.cmpu, Wrd.eq, Wrd.xor] <;> constructor
    · split
      · rename_i ht
        simp only [Bool.and_eq_true, proj_sumbool, decide_eq_true_eq] at ht
        rcases ht with ⟨rfl, hincl⟩
        have hm := hmatch r
        rw [aregOne hvals] at hm
        rcases vmatchUnsOne (vmatch_ge _ _ _ _ (vincl_ge _ _ hincl) hm) with hv | hv | hv <;>
          simp [eval_operation, eval_condition, RTL.regs, hv,
            Val.of_optbool, Val.of_bool, Vfalse, Vtrue, Val.cmpu_bool, 
            Wrd.cmpu, Wrd.eq, Wrd.xor] <;> constructor
      · rw [← hvals]
        exact
          (makeCmpBaseCorrect hmatch (.Ccompuimm .Ceq n) [r] mem
            (.Vptr sp Ptrofs.zero))
  case case4 =>
    rename_i n r abstract
    unfold make_cmp_imm_ne
    split
    · rename_i ht
      simp only [Bool.and_eq_true, proj_sumbool, decide_eq_true_eq] at ht
      rcases ht with ⟨rfl, hincl⟩
      have hm := hmatch r
      rw [aregOne hvals] at hm
      rcases vmatchUnsOne (vmatch_ge _ _ _ _ (vincl_ge _ _ hincl) hm) with hv | hv | hv <;>
        simp [eval_operation, eval_condition, RTL.regs, hv,
          Val.of_optbool, Val.of_bool, Vfalse, Vtrue, Val.cmpu_bool,
          Wrd.cmpu, Wrd.eq, Wrd.xor] <;> constructor
    · split
      · rename_i ht
        simp only [Bool.and_eq_true, proj_sumbool, decide_eq_true_eq] at ht
        rcases ht with ⟨rfl, hincl⟩
        have hm := hmatch r
        rw [aregOne hvals] at hm
        rcases vmatchUnsOne (vmatch_ge _ _ _ _ (vincl_ge _ _ hincl) hm) with hv | hv | hv <;>
          simp [eval_operation, eval_condition, RTL.regs, hv,
            Val.of_optbool, Val.of_bool, Vfalse, Vtrue, Val.cmpu_bool, 
            Wrd.cmpu, Wrd.eq, Wrd.xor] <;> constructor
      · rw [← hvals]
        exact
          (makeCmpBaseCorrect hmatch (.Ccompuimm .Cne n) [r] mem
            (.Vptr sp Ptrofs.zero))
  case case5 =>
    subst vals
    exact makeCmpBaseCorrect hmatch cond args mem (.Vptr sp Ptrofs.zero)
  all_goals decide


include MATCH in
theorem make_cmp_correct :
    ∀ c args vl,
    vl = List.map (fun r => AE.get r ae) args →
    let (op', args') := make_cmp c args vl
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op' e##args' m = some v ∧
      Val.lessdef (Val.of_optbool (eval_condition c e##args m)) v := by
  intro c args vl hvl
  subst hvl
  pair_let (make_cmp c args (List.map (fun r => AE.get r ae) args))
  from_step (makeCmpCorrect (ge := ge) (sp := sp) MATCH c args m)

-- Lean: proof step for `make_select_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem aregsMatch {bc : block_classification} {regs : RTL.regset}
    {ae : aenv} (hmatch : ematch bc regs ae) (args : List reg) :
    list_forall2 (vmatch bc) (RTL.regs regs args)
      (aregs ae args) := by
  induction args with
  | nil => exact .list_forall2_nil
  | cons reg args ih => exact .list_forall2_cons _ _ _ _ (hmatch reg) ih

-- Lean: proof step for `make_select_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem resolveBranchEq {actual : Option Bool} {abstract : abool}
    {expected observed : Bool} (hmatch : cmatch actual abstract)
    (hresolve : resolve_branch abstract = some expected)
    (hactual : actual = some observed) : observed = expected := by
  cases hmatch <;> simp [resolve_branch] at hresolve hactual
  all_goals simp_all

-- Lean: proof step for `make_select_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem normalizeLessdefSelf (value : val) (ty : AST.typ) :
    Val.lessdef (Val.normalize value ty) value := by
  cases value <;> cases ty <;> simp [Val.normalize, CompCert.Archi.ptr64] <;>
    constructor

-- Lean: proof step for `make_select_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeSelectCorrect {ge : RTL.genv}
    {bc : block_classification} {regs : RTL.regset} {ae : aenv}
    (hmatch : ematch bc regs ae) (sp : block) (m : Mem.mem)
    (cond : condition) (ty : AST.typ) (r₁ r₂ : reg) (args : List reg) :
    let answer := make_select cond ty r₁ r₂ args (aregs ae args)
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef
        (match eval_condition cond (RTL.regs regs args) m with
         | some b => Val.normalize (if b then regs.get r₁ else regs.get r₂) ty
         | none => .Vundef)
        value := by
  unfold make_select
  cases hresolve : resolve_branch
      (ValueAOp.eval_static_condition cond (aregs ae args)) with
  | some expected =>
      refine ⟨if expected then regs.get r₁ else regs.get r₂, ?_, ?_⟩
      · cases expected <;> simp [eval_operation, RTL.regs]
      · cases hactual : eval_condition cond (RTL.regs regs args) m with
        | none => exact .lessdef_undef _
        | some observed =>
            have heq := resolveBranchEq
              (ValueAOp.eval_static_condition_sound cond _ m _ (aregsMatch hmatch args))
              hresolve hactual
            subst observed
            cases expected <;> exact normalizeLessdefSelf _ ty
  | none =>
      generalize hanswer : cond_strength_reduction cond args
          (aregs ae args) = answer
      rcases answer with ⟨cond', args'⟩
      have heq := condStrengthReductionCorrect hmatch cond args m
      rw [hanswer] at heq
      refine ⟨match eval_condition cond' (RTL.regs regs args') m with
        | some b => Val.normalize (if b then regs.get r₁ else regs.get r₂) ty
        | none => .Vundef, ?_, ?_⟩
      · rfl
      · rw [heq]
        exact .lessdef_refl _


include MATCH in
theorem make_select_correct :
    ∀ c ty r1 r2 args vl,
    vl = List.map (fun r => AE.get r ae) args →
    let (op', args') := make_select c ty r1 r2 args vl
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op' e##args' m = some v ∧
      Val.lessdef (Val.select (eval_condition c e##args m) e#r1 e#r2 ty) v := by
  intro c ty r1 r2 args vl hvl
  subst hvl
  pair_let (make_select c ty r1 r2 args (List.map (fun r => AE.get r ae) args))
  obtain ⟨w, h1, h2⟩ := makeSelectCorrect (ge := ge) MATCH sp m c ty r1 r2 args
  exact ⟨w, h1, h2⟩

-- Lean: proof step for `make_addimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeAddimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I32) (r : reg) :
    let answer := make_addimm n r
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.add (regs.get r) (.Vint n)) value := by
  unfold make_addimm
  int_unfold
  by_cases hz : n = (0 : I32)
  · subst n
    refine ⟨regs.get r, ?_, ?_⟩
    · simp [eval_operation, RTL.regs]
    · cases regs.get r <;> simp [Val.add, BitVec.add_zero] <;> constructor
  · have hzb : (n == (0 : I32)) = false := beq_eq_false_iff_ne.mpr hz
    rw [hzb]
    refine ⟨Val.add (regs.get r) (.Vint n), ?_, .lessdef_refl _⟩
    have hrepr : Wrd.repr 32 (Wrd.signed n) = n := BitVec.ofInt_toInt
    simp [hz, eval_operation, eval_addressing, eval_addressing32, RTL.regs, hrepr]


theorem make_addimm_correct :
    ∀ n r,
    let (op, args) := make_addimm n r
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.add e#r (Vint n)) v := by
  intro n r
  pair_let (make_addimm n r)
  from_step (makeAddimmCorrect (ge := ge) sp m e n r)

-- Lean: proof step for `make_shlimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeShlimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I32) (r₁ r₂ : reg)
    (hr₂ : regs.get r₂ = .Vint n) :
    let answer := make_shlimm n r₁ r₂
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.shl (regs.get r₁) (.Vint n)) value := by
  unfold make_shlimm
  int_unfold
  by_cases hz : n = (0 : I32)
  · subst n
    refine ⟨regs.get r₁, ?_, ?_⟩
    · simp [eval_operation, RTL.regs]
    · cases regs.get r₁ <;> simp [Val.shl, Wrd.shl] <;> constructor
  · have hzb : (n == (0 : I32)) = false := beq_eq_false_iff_ne.mpr hz
    rw [hzb]
    cases hs : Wrd.ltu n (Wrd.iwordsize 32) with
    | false =>
        refine ⟨Val.shl (regs.get r₁) (.Vint n), ?_, .lessdef_refl _⟩
        simp [eval_operation, RTL.regs, hr₂]
    | true =>
        refine ⟨Val.shl (regs.get r₁) (.Vint n), ?_, .lessdef_refl _⟩
        simp [eval_operation, RTL.regs, hs]


theorem make_shlimm_correct :
    ∀ n r1 r2,
    e#r2 = Vint n →
    let (op, args) := make_shlimm n r1 r2
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.shl e#r1 (Vint n)) v := by
  intro n r1 r2 h
  pair_let (make_shlimm n r1 r2)
  from_step (makeShlimmCorrect (ge := ge) sp m e n r1 r2 h)

-- Lean: proof step for `make_shrimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeShrimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I32) (r₁ r₂ : reg)
    (hr₂ : regs.get r₂ = .Vint n) :
    let answer := make_shrimm n r₁ r₂
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.shr (regs.get r₁) (.Vint n)) value := by
  unfold make_shrimm
  int_unfold
  by_cases hz : n = (0 : I32)
  · subst n
    refine ⟨regs.get r₁, ?_, ?_⟩
    · simp [eval_operation, RTL.regs]
    · cases regs.get r₁ <;> simp [Val.shr, Wrd.shr] <;> constructor
  · have hzb : (n == (0 : I32)) = false := beq_eq_false_iff_ne.mpr hz
    rw [hzb]
    cases hs : Wrd.ltu n (Wrd.iwordsize 32) with
    | false =>
        refine ⟨Val.shr (regs.get r₁) (.Vint n), ?_, .lessdef_refl _⟩
        simp [eval_operation, RTL.regs, hr₂]
    | true =>
        refine ⟨Val.shr (regs.get r₁) (.Vint n), ?_, .lessdef_refl _⟩
        simp [eval_operation, RTL.regs, hs]


theorem make_shrimm_correct :
    ∀ n r1 r2,
    e#r2 = Vint n →
    let (op, args) := make_shrimm n r1 r2
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.shr e#r1 (Vint n)) v := by
  intro n r1 r2 h
  pair_let (make_shrimm n r1 r2)
  from_step (makeShrimmCorrect (ge := ge) sp m e n r1 r2 h)

-- Lean: proof step for `make_shruimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeShruimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I32) (r₁ r₂ : reg)
    (hr₂ : regs.get r₂ = .Vint n) :
    let answer := make_shruimm n r₁ r₂
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.shru (regs.get r₁) (.Vint n)) value := by
  unfold make_shruimm
  int_unfold
  by_cases hz : n = (0 : I32)
  · subst n
    refine ⟨regs.get r₁, ?_, ?_⟩
    · simp [eval_operation, RTL.regs]
    · cases regs.get r₁ <;> simp [Val.shru, Wrd.shru] <;> constructor
  · have hzb : (n == (0 : I32)) = false := beq_eq_false_iff_ne.mpr hz
    rw [hzb]
    cases hs : Wrd.ltu n (Wrd.iwordsize 32) with
    | false =>
        refine ⟨Val.shru (regs.get r₁) (.Vint n), ?_, .lessdef_refl _⟩
        simp [eval_operation, RTL.regs, hr₂]
    | true =>
        refine ⟨Val.shru (regs.get r₁) (.Vint n), ?_, .lessdef_refl _⟩
        simp [eval_operation, RTL.regs, hs]


theorem make_shruimm_correct :
    ∀ n r1 r2,
    e#r2 = Vint n →
    let (op, args) := make_shruimm n r1 r2
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.shru e#r1 (Vint n)) v := by
  intro n r1 r2 h
  pair_let (make_shruimm n r1 r2)
  from_step (makeShruimmCorrect (ge := ge) sp m e n r1 r2 h)

-- Lean: proof step used by the lemmas below (ADAPTATIONS O3).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem mulShiftOne32 (x n : I32)
    (hn : Wrd.ltu n (Wrd.iwordsize 32) = true) :
    Wrd.mul x (Wrd.repr 32 (Wrd.unsigned (Wrd.shl (1 : I32) n))) =
      Wrd.shl x n := by
  have hk : n.toNat < 32 := by
    simp [Wrd.ltu, Wrd.iwordsize, Wrd.zwordsize, Wrd.repr,
      Wrd.unsigned] at hn
    omega
  have hr : Wrd.repr 32 (Wrd.unsigned (Wrd.shl 1 n)) = Wrd.shl 1 n := by
    apply BitVec.eq_of_toNat_eq
    simp [Wrd.repr, Wrd.unsigned]
  rw [hr]
  unfold Wrd.mul Wrd.shl
  rw [if_neg (by omega), if_neg (by omega)]
  exact BitVec.mul_twoPow_eq_shiftLeft x _

-- Lean: proof step for `make_mulimm_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem makeMulimmCorrect {ge : RTL.genv}
    {sp : block} {regs : RTL.regset} {mem : Mem.mem} (n : I32) (r : reg) :
    let answer := make_mulimm n r
    ∃ value, eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
      (RTL.regs regs answer.2) mem = some value ∧
      Val.lessdef (Val.mul (regs.get r) (.Vint n)) value := by
  unfold make_mulimm
  int_unfold
  by_cases hz : n = (0 : I32)
  · subst n
    refine ⟨.Vint 0, by simp [eval_operation, RTL.regs], ?_⟩
    cases regs.get r <;> simp [Values.Val.and, Values.Val.mul, Int.and, Int.mul, Wrd.mul] <;> constructor
  · rw [beq_eq_false_iff_ne.mpr hz]
    by_cases ho : n = (1 : I32)
    · subst n
      refine ⟨regs.get r, by simp [eval_operation, RTL.regs], ?_⟩
      cases regs.get r <;> simp [Values.Val.and, Values.Val.mul, Int.and, Int.mul, Wrd.mul] <;> constructor
    · rw [beq_eq_false_iff_ne.mpr ho]
      cases hp : Wrd.is_power2 n with
      | none =>
          exact ⟨Val.mul (regs.get r) (.Vint n),
            by simp [eval_operation, RTL.regs], .lessdef_refl _⟩
      | some logn =>
          have hlt : Wrd.ltu logn (Wrd.iwordsize 32) = true := Wrd.is_power2_range n logn hp
          have hn : n = Wrd.shl 1 logn := by
            rw [show (1 : I32) = Wrd.one from rfl, Wrd.shl_mul_two_p, Wrd.mul_commut, Wrd.mul_one, ← Wrd.is_power2_correct n logn hp,
              Wrd.repr_unsigned]
          refine ⟨Val.shl (regs.get r) (.Vint logn), ?_, ?_⟩
          · simp [eval_operation, RTL.regs]
          · cases hv : regs.get r <;> simp [Values.Val.and, Values.Val.mul, Int.and, Int.mul]
            case Vint x =>
              rw [hn]
              have hre : Wrd.repr 32 (Wrd.unsigned (Wrd.shl 1 logn)) =
                  Wrd.shl 1 logn := by
                apply BitVec.eq_of_toNat_eq
                simp [Wrd.repr, Wrd.unsigned]
              rw [← hre, mulShiftOne32 x logn hlt]
              simpa [Values.Val.shl, Values.Val.shru, Int.shl, Int.shru, hlt] using
                Val.lessdef.lessdef_refl (.Vint (Wrd.shl x logn))
            all_goals exact .lessdef_undef _


theorem make_mulimm_correct :
    ∀ n r1,
    let (op, args) := make_mulimm n r1
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.mul e#r1 (Vint n)) v := by
  intro n r1
  pair_let (make_mulimm n r1)
  from_step (makeMulimmCorrect (ge := ge) (sp := sp) (regs := e) (mem := m) n r1)

-- Lean: proof step for `make_divimm_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem makeDivimmCorrect {ge : RTL.genv}
    {sp : block} {regs : RTL.regset} {mem : Mem.mem} {n : I32} {r₁ r₂ : reg}
    {value : val} (heval : Val.divs (regs.get r₁) (regs.get r₂) = some value)
    (hconst : regs.get r₂ = .Vint n) :
    let answer := make_divimm n r₁ r₂
    ∃ target, eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
      (RTL.regs regs answer.2) mem = some target ∧ Val.lessdef value target := by
  unfold make_divimm
  int_unfold
  by_cases hone : n = (1 : I32)
  · subst n
    simp only [beq_self_eq_true, if_true]
    rw [hconst] at heval
    cases hv : regs.get r₁ <;> simp [Val.divs, hv] at heval
    case Vint x =>
      rcases heval with ⟨_, hvalue⟩
      have hvalue' : Vint x = value := by
        simpa [Wrd.divs, Wrd.repr, Wrd.signed, zquot] using hvalue
      rw [← hvalue']
      exact ⟨.Vint x, by simpa [eval_operation, RTL.regs] using hv,
        .lessdef_refl _⟩
  · rw [beq_eq_false_iff_ne.mpr hone]
    simp only [Bool.false_eq_true, if_false]
    cases hp : Wrd.is_power2 n with
    | none =>
        simp only [hp]
        refine ⟨value, ?_, .lessdef_refl _⟩
        simpa [eval_operation, RTL.regs, hconst] using heval
    | some logn =>
        simp only [hp]
        by_cases hlt : Wrd.ltu logn (Wrd.repr 32 31) = true
        · rw [if_pos hlt]
          rw [hconst] at heval
          cases hv : regs.get r₁ <;> simp [Val.divs, hv] at heval
          case Vint x =>
            rcases heval with ⟨_, hvalue⟩
            subst value
            refine ⟨.Vint (Wrd.shrx x logn), ?_, ?_⟩
            · simp [eval_operation, RTL.regs, Val.shrx, hlt, hv]
            · rw [show Int.divs x n = Wrd.divs x n from rfl, Wrd.divs_pow2 _ _ _ hp]
              exact .lessdef_refl _
        · have hlt' : Wrd.ltu logn (Wrd.repr 32 31) = false := by
            cases hh : Wrd.ltu logn (Wrd.repr 32 31) <;> simp_all
          rw [if_neg (by simpa using hlt')]
          refine ⟨value, ?_, .lessdef_refl _⟩
          simpa [eval_operation, RTL.regs, hconst] using heval


theorem make_divimm_correct :
    ∀ n r1 r2 v,
    Val.divs e#r1 e#r2 = some v →
    e#r2 = Vint n →
    let (op, args) := make_divimm n r1 r2
    ∃ w, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some w ∧ Val.lessdef v w := by
  intro n r1 r2 v h1 h2
  pair_let (make_divimm n r1 r2)
  from_step (makeDivimmCorrect (ge := ge) (sp := sp) (mem := m) h1 h2)

-- Lean: proof step for `make_divuimm_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem makeDivuimmCorrect {ge : RTL.genv}
    {sp : block} {regs : RTL.regset} {mem : Mem.mem} {n : I32} {r₁ r₂ : reg}
    {value : val} (heval : Val.divu (regs.get r₁) (regs.get r₂) = some value)
    (hconst : regs.get r₂ = .Vint n) :
    let answer := make_divuimm n r₁ r₂
    ∃ target, eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
      (RTL.regs regs answer.2) mem = some target ∧ Val.lessdef value target := by
  unfold make_divuimm
  int_unfold
  by_cases hone : n = (1 : I32)
  · subst n
    simp only [beq_self_eq_true, if_true]
    rw [hconst] at heval
    cases hv : regs.get r₁ <;> simp [Val.divu, hv] at heval
    case Vint x =>
      have hvalue' : Vint x = value := by
        simpa [Wrd.divu, Wrd.repr, Wrd.unsigned, zdiv] using heval
      rw [← hvalue']
      exact ⟨.Vint x, by simpa [eval_operation, RTL.regs] using hv,
        .lessdef_refl _⟩
  · rw [beq_eq_false_iff_ne.mpr hone]
    simp only [Bool.false_eq_true, if_false]
    cases hp : Wrd.is_power2 n with
    | none =>
        simp only [hp]
        refine ⟨value, ?_, .lessdef_refl _⟩
        simpa [eval_operation, RTL.regs, hconst] using heval
    | some logn =>
        simp only [hp]
        rw [hconst] at heval
        cases hv : regs.get r₁ <;> simp [Val.divu, hv] at heval
        case Vint x =>
          rcases heval with ⟨_, hvalue⟩
          subst value
          have hlt : Wrd.ltu logn (Wrd.iwordsize 32) = true := Wrd.is_power2_range n logn hp
          refine ⟨.Vint (Wrd.shru x logn), ?_, ?_⟩
          · simp [eval_operation, RTL.regs, Values.Val.shl, Values.Val.shru, Int.shl, Int.shru, hlt, hv]
          · rw [show Int.divu x n = Wrd.divu x n from rfl, Wrd.divu_pow2 _ _ _ hp]
            exact .lessdef_refl _


theorem make_divuimm_correct :
    ∀ n r1 r2 v,
    Val.divu e#r1 e#r2 = some v →
    e#r2 = Vint n →
    let (op, args) := make_divuimm n r1 r2
    ∃ w, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some w ∧ Val.lessdef v w := by
  intro n r1 r2 v h1 h2
  pair_let (make_divuimm n r1 r2)
  from_step (makeDivuimmCorrect (ge := ge) (sp := sp) (mem := m) h1 h2)

-- Lean: proof step for `make_moduimm_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem makeModuimmCorrect {ge : RTL.genv}
    {sp : block} {regs : RTL.regset} {mem : Mem.mem} {n : I32} {r₁ r₂ : reg}
    {value : val} (heval : Val.modu (regs.get r₁) (regs.get r₂) = some value)
    (hconst : regs.get r₂ = .Vint n) :
    let answer := make_moduimm n r₁ r₂
    ∃ target, eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
      (RTL.regs regs answer.2) mem = some target ∧ Val.lessdef value target := by
  unfold make_moduimm
  int_unfold
  cases hp : Wrd.is_power2 n with
  | none =>
      simp only [hp]
      refine ⟨value, ?_, .lessdef_refl _⟩
      simpa [eval_operation, RTL.regs, hconst] using heval
  | some logn =>
      simp only [hp]
      rw [hconst] at heval
      cases hv : regs.get r₁ <;> simp [Val.modu, hv] at heval
      case Vint x =>
        rcases heval with ⟨_, hvalue⟩
        subst value
        refine ⟨.Vint (Wrd.and x (n - 1)), ?_, ?_⟩
        · simp [eval_operation, RTL.regs, Values.Val.and, Values.Val.mul, Int.and, Int.mul, hv]
        · rw [show Int.modu x n = Wrd.modu x n from rfl, Wrd.modu_and _ _ _ hp]
          exact .lessdef_refl _


theorem make_moduimm_correct :
    ∀ n r1 r2 v,
    Val.modu e#r1 e#r2 = some v →
    e#r2 = Vint n →
    let (op, args) := make_moduimm n r1 r2
    ∃ w, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some w ∧ Val.lessdef v w := by
  intro n r1 r2 v h1 h2
  pair_let (make_moduimm n r1 r2)
  from_step (makeModuimmCorrect (ge := ge) (sp := sp) (mem := m) h1 h2)

-- Lean: proof step used by the lemmas below (ADAPTATIONS O3).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem andEqSelfOfAndNotEqZero (x n : I32)
    (h : Wrd.and x (Wrd.not n) = 0) : Wrd.and x n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := congrArg (fun z : I32 => z.getLsbD i) h
  simp only [Wrd.and, Wrd.not, Wrd.xor, Wrd.mone, BitVec.xor_allOnes,
    BitVec.getLsbD_and, BitVec.getLsbD_not] at hb
  have hi' : decide (i < 32) = true := decide_eq_true hi
  rw [hi'] at hb
  unfold Wrd.and
  rw [BitVec.getLsbD_and]
  cases hx : x.getLsbD i <;> cases hn : n.getLsbD i <;> simp_all

-- Lean: proof step for `make_andimm_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem makeAndimmCorrect {ge : RTL.genv}
    {bc : block_classification} {sp : block} {regs : RTL.regset} {mem : Mem.mem}
    {n : I32} {r : reg} {a : aval} (hmatch : vmatch bc (regs.get r) a) :
    let answer := make_andimm n r a
    ∃ value, eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
      (RTL.regs regs answer.2) mem = some value ∧
      Val.lessdef (Val.and (regs.get r) (.Vint n)) value := by
  unfold make_andimm
  int_unfold
  by_cases hz : n = (0 : I32)
  · subst n
    simp only [beq_self_eq_true, if_true]
    refine ⟨.Vint 0, by simp [eval_operation, RTL.regs], ?_⟩
    cases hv : regs.get r with
    | Vint i => simpa [Values.Val.and, Values.Val.mul, Int.and, Int.mul, Wrd.and] using Val.lessdef.lessdef_refl (.Vint (0 : I32))
    | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ => exact .lessdef_undef _
  · rw [beq_eq_false_iff_ne.mpr hz]
    simp only [Bool.false_eq_true, if_false]
    by_cases hmone : n = Wrd.mone
    · subst n
      simp only [beq_self_eq_true, if_true]
      refine ⟨regs.get r, by simp [eval_operation, RTL.regs], ?_⟩
      cases hv : regs.get r with
      | Vint i =>
          change (Val.lessdef (Vint (i &&& BitVec.allOnes 32))) (.Vint i)
          rw [BitVec.and_allOnes]
          exact .lessdef_refl _
      | Vundef => exact .lessdef_undef _
      | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ => exact .lessdef_undef _
    · rw [beq_eq_false_iff_ne.mpr hmone]
      simp only [Bool.false_eq_true, if_false]
      cases a with
      | Uns p bits =>
          cases hzero : Wrd.zero_ext bits (Wrd.not n) == 0 with
          | true =>
            simp only [hzero, if_true]
            refine ⟨regs.get r, by simp [eval_operation, RTL.regs], ?_⟩
            generalize hv : regs.get r = v at hmatch ⊢
            cases hmatch with
            | @vmatch_Uns p i bits hn hi =>
                have handnot : Wrd.and i (Wrd.not n) = 0 :=
                  andEqZeroOfIsUns hn hi (by simpa using hzero)
                simpa [Values.Val.and, Values.Val.mul, Int.and, Int.mul, andEqSelfOfAndNotEqZero i n handnot] using
                  Val.lessdef.lessdef_refl (.Vint i)
            | vmatch_Uns_undef => exact .lessdef_undef _
          | false =>
            simp only [hzero, if_false]
            exact ⟨Val.and (regs.get r) (.Vint n),
              by simp [eval_operation, RTL.regs], .lessdef_refl _⟩
      | Vbot | I _ | IU _ | Sgn _ _ | L _ | F _ | FS _ | Num _ | Ptr _ | Ifptr _ =>
          exact ⟨Val.and (regs.get r) (.Vint n),
            by simp [eval_operation, RTL.regs], .lessdef_refl _⟩


theorem make_andimm_correct :
    ∀ n r x,
    vmatch bc e#r x →
    let (op, args) := make_andimm n r x
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.and e#r (Vint n)) v := by
  intro n r x h
  pair_let (make_andimm n r x)
  from_step (makeAndimmCorrect (ge := ge) (sp := sp) (mem := m) (n := n) h)

-- Lean: proof step for `make_orimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeOrimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I32) (r : reg) :
    let answer := make_orimm n r
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.or (regs.get r) (.Vint n)) value := by
  unfold make_orimm
  int_unfold
  by_cases hz : n = (0 : I32)
  · subst n
    refine ⟨regs.get r, ?_, ?_⟩
    · simp [eval_operation, RTL.regs]
    · cases regs.get r <;> simp [Val.or, Val.orl, Wrd.or] <;> constructor
  · have hzb : (n == (0 : I32)) = false := beq_eq_false_iff_ne.mpr hz
    rw [hzb]
    by_cases hm : n = (Wrd.mone : I32)
    · subst n
      refine ⟨.Vint Wrd.mone, ?_, ?_⟩
      · simp [eval_operation, RTL.regs]
      · cases regs.get r <;> try { exact .lessdef_undef _ }
        case Vint x =>
          change Val.lessdef (.Vint (x ||| BitVec.allOnes 32))
            (.Vint (BitVec.allOnes 32))
          rw [BitVec.or_allOnes]
          exact .lessdef_refl _
    · have hmb : (n == (Wrd.mone : I32)) = false := beq_eq_false_iff_ne.mpr hm
      rw [hmb]
      refine ⟨Val.or (regs.get r) (.Vint n), ?_, .lessdef_refl _⟩
      simp [eval_operation, RTL.regs]


theorem make_orimm_correct :
    ∀ n r,
    let (op, args) := make_orimm n r
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.or e#r (Vint n)) v := by
  intro n r
  pair_let (make_orimm n r)
  from_step (makeOrimmCorrect (ge := ge) sp m e n r)

-- Lean: proof step for `make_xorimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeXorimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I32) (r : reg) :
    let answer := make_xorimm n r
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.xor (regs.get r) (.Vint n)) value := by
  unfold make_xorimm
  int_unfold
  by_cases hz : n = (0 : I32)
  · subst n
    refine ⟨regs.get r, ?_, ?_⟩
    · simp [eval_operation, RTL.regs]
    · cases regs.get r <;> simp [Val.xor, Val.xorl, Wrd.xor] <;> constructor
  · have hzb : (n == (0 : I32)) = false := beq_eq_false_iff_ne.mpr hz
    rw [hzb]
    by_cases hm : n = (Wrd.mone : I32)
    · subst n
      refine ⟨Val.notint (regs.get r), ?_, ?_⟩
      · simp [eval_operation, RTL.regs]
      · cases regs.get r <;> simp [Val.xor, Val.xorl, Wrd.xor, Wrd.not,
          Wrd.mone] <;> constructor
    · have hmb : (n == (Wrd.mone : I32)) = false := beq_eq_false_iff_ne.mpr hm
      rw [hmb]
      refine ⟨Val.xor (regs.get r) (.Vint n), ?_, .lessdef_refl _⟩
      simp [eval_operation, RTL.regs]


theorem make_xorimm_correct :
    ∀ n r,
    let (op, args) := make_xorimm n r
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.xor e#r (Vint n)) v := by
  intro n r
  pair_let (make_xorimm n r)
  from_step (makeXorimmCorrect (ge := ge) sp m e n r)

-- Lean: proof step for `make_addlimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeAddlimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I64) (r : reg) :
    let answer := make_addlimm n r
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.addl (regs.get r) (.Vlong n)) value := by
  unfold make_addlimm
  int_unfold
  by_cases hz : n = (0 : I64)
  · subst n
    refine ⟨regs.get r, ?_, ?_⟩
    · simp [eval_operation, RTL.regs]
    · cases regs.get r <;>
        simp [Val.addl, CompCert.Archi.ptr64, Ptrofs.of_int64,
          Ptrofs.add, Wrd.add, Wrd.zero, Wrd.repr, Wrd.unsigned,
          BitVec.add_zero] <;> constructor
  · have hzb : (n == (0 : I64)) = false := beq_eq_false_iff_ne.mpr hz
    rw [hzb]
    refine ⟨Val.addl (regs.get r) (.Vlong n), ?_, .lessdef_refl _⟩
    have hrepr : Wrd.repr 64 (Wrd.signed n) = n := BitVec.ofInt_toInt
    simp [eval_operation, eval_addressing, eval_addressing64, RTL.regs, hrepr]


theorem make_addlimm_correct :
    ∀ n r,
    let (op, args) := make_addlimm n r
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.addl e#r (Vlong n)) v := by
  intro n r
  pair_let (make_addlimm n r)
  from_step (makeAddlimmCorrect (ge := ge) sp m e n r)

-- Lean: proof step for `make_shllimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem shllZeroLessdef (value : val) :
    Val.lessdef (Val.shll value (.Vint 0)) value := by
  cases value <;> try exact .lessdef_undef _
  case Vlong n =>
    simp only [Val.shll]
    rw [if_pos (by decide), show (0 : I32) = Int.zero from rfl, Int64.shl'_zero]
    exact .lessdef_refl _

-- Lean: proof step for `make_shllimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem shrlZeroLessdef (value : val) :
    Val.lessdef (Val.shrl value (.Vint 0)) value := by
  cases value <;> try exact .lessdef_undef _
  case Vlong n =>
    simp only [Val.shrl]
    rw [if_pos (by decide), show (0 : I32) = Int.zero from rfl, Int64.shr'_zero]
    exact .lessdef_refl _

-- Lean: proof step for `make_shrlimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem shrluZeroLessdef (value : val) :
    Val.lessdef (Val.shrlu value (.Vint 0)) value := by
  cases value <;> try exact .lessdef_undef _
  case Vlong n =>
    simp only [Val.shrlu]
    rw [if_pos (by decide), show (0 : I32) = Int.zero from rfl, Int64.shru'_zero]
    exact .lessdef_refl _

-- Lean: proof step for `make_shllimm_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxHeartbeats 1000000 in
private theorem makeShllimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I32) (r₁ r₂ : reg)
    (hr₂ : regs.get r₂ = .Vint n) :
    let answer := make_shllimm n r₁ r₂
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.shll (regs.get r₁) (.Vint n)) value := by
  unfold make_shllimm
  int_unfold
  by_cases hz : n = (0 : I32)
  · subst n
    refine ⟨regs.get r₁, ?_, ?_⟩
    · simp [eval_operation, RTL.regs]
    · exact shllZeroLessdef _
  · rw [beq_eq_false_iff_ne.mpr hz]
    cases hs : Wrd.ltu n Int64.iwordsize'
    · refine ⟨Val.shll (regs.get r₁) (.Vint n), ?_, .lessdef_refl _⟩
      simp [eval_operation, RTL.regs, hr₂]
    · refine ⟨Val.shll (regs.get r₁) (.Vint n), ?_, .lessdef_refl _⟩
      simp [eval_operation, RTL.regs, hs]


theorem make_shllimm_correct :
    ∀ n r1 r2,
    e#r2 = Vint n →
    let (op, args) := make_shllimm n r1 r2
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.shll e#r1 (Vint n)) v := by
  intro n r1 r2 h
  pair_let (make_shllimm n r1 r2)
  from_step (makeShllimmCorrect (ge := ge) sp m e n r1 r2 h)

-- Lean: proof step for `make_shrlimm_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxHeartbeats 1000000 in
private theorem makeShrlimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I32) (r₁ r₂ : reg)
    (hr₂ : regs.get r₂ = .Vint n) :
    let answer := make_shrlimm n r₁ r₂
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.shrl (regs.get r₁) (.Vint n)) value := by
  unfold make_shrlimm
  int_unfold
  by_cases hz : n = (0 : I32)
  · subst n
    refine ⟨regs.get r₁, ?_, ?_⟩
    · simp [eval_operation, RTL.regs]
    · exact shrlZeroLessdef _
  · rw [beq_eq_false_iff_ne.mpr hz]
    cases hs : Wrd.ltu n Int64.iwordsize'
    · refine ⟨Val.shrl (regs.get r₁) (.Vint n), ?_, .lessdef_refl _⟩
      simp [eval_operation, RTL.regs, hr₂]
    · refine ⟨Val.shrl (regs.get r₁) (.Vint n), ?_, .lessdef_refl _⟩
      simp [eval_operation, RTL.regs, hs]


theorem make_shrlimm_correct :
    ∀ n r1 r2,
    e#r2 = Vint n →
    let (op, args) := make_shrlimm n r1 r2
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.shrl e#r1 (Vint n)) v := by
  intro n r1 r2 h
  pair_let (make_shrlimm n r1 r2)
  from_step (makeShrlimmCorrect (ge := ge) sp m e n r1 r2 h)

-- Lean: proof step for `make_shrluimm_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxHeartbeats 1000000 in
private theorem makeShrluimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I32) (r₁ r₂ : reg)
    (hr₂ : regs.get r₂ = .Vint n) :
    let answer := make_shrluimm n r₁ r₂
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.shrlu (regs.get r₁) (.Vint n)) value := by
  unfold make_shrluimm
  int_unfold
  by_cases hz : n = (0 : I32)
  · subst n
    refine ⟨regs.get r₁, ?_, ?_⟩
    · simp [eval_operation, RTL.regs]
    · exact shrluZeroLessdef _
  · rw [beq_eq_false_iff_ne.mpr hz]
    cases hs : Wrd.ltu n Int64.iwordsize'
    · refine ⟨Val.shrlu (regs.get r₁) (.Vint n), ?_, .lessdef_refl _⟩
      simp [eval_operation, RTL.regs, hr₂]
    · refine ⟨Val.shrlu (regs.get r₁) (.Vint n), ?_, .lessdef_refl _⟩
      simp [eval_operation, RTL.regs, hs]


theorem make_shrluimm_correct :
    ∀ n r1 r2,
    e#r2 = Vint n →
    let (op, args) := make_shrluimm n r1 r2
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.shrlu e#r1 (Vint n)) v := by
  intro n r1 r2 h
  pair_let (make_shrluimm n r1 r2)
  from_step (makeShrluimmCorrect (ge := ge) sp m e n r1 r2 h)

theorem make_mullimm_correct :
    ∀ n r1,
    let (op, args) := make_mullimm n r1
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.mull e#r1 (Vlong n)) v := by
  intro n r1
  unfold make_mullimm
  by_cases h0 : n = Int64.zero
  · subst n
    simp only [Int64.eq_true, ↓reduceIte]
    refine ⟨Vlong Int64.zero, rfl, ?_⟩
    cases e#r1 <;> simp only [Val.mull, Int64.mul_zero] <;> constructor
  simp only [Int64.eq_false _ _ h0, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : n = Int64.one
  · subst n
    simp only [Int64.eq_true, ↓reduceIte]
    refine ⟨e#r1, rfl, ?_⟩
    cases e#r1 <;> simp only [Val.mull, Int64.mul_one] <;> constructor
  simp only [Int64.eq_false _ _ h1, Bool.false_eq_true, ↓reduceIte]
  cases H : Int64.is_power2' n with
  | some i =>
      refine ⟨Val.shll e#r1 (Vint i), rfl, ?_⟩
      cases e#r1 <;> simp only [Val.mull, Val.shll] <;> try constructor
      rw [Int64.is_power2'_range _ _ H, if_pos rfl, Int64.mul_pow2' _ _ _ H]
      constructor
  | none => exact ⟨_, rfl, .lessdef_refl _⟩

theorem make_divlimm_correct :
    ∀ n r1 r2 v,
    Val.divls e#r1 e#r2 = some v →
    e#r2 = Vlong n →
    let (op, args) := make_divlimm n r1 r2
    ∃ w, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some w ∧ Val.lessdef v w := by
  intro n r1 r2 v H H0
  unfold make_divlimm
  cases H1 : Int64.is_power2' n with
  | some i =>
      dsimp only
      by_cases H2 : Int.ltu i (Int.repr 63) = true
      · rw [if_pos H2]
        rw [H0] at H
        exact ⟨v, Val.divls_pow2 _ _ _ _ H1 H2 H, .lessdef_refl _⟩
      · rw [if_neg H2]
        exact ⟨v, by simpa [eval_operation, RTL.regs] using H, .lessdef_refl _⟩
  | none => exact ⟨v, by simpa [eval_operation, RTL.regs] using H, .lessdef_refl _⟩

theorem make_divluimm_correct :
    ∀ n r1 r2 v,
    Val.divlu e#r1 e#r2 = some v →
    e#r2 = Vlong n →
    let (op, args) := make_divluimm n r1 r2
    ∃ w, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some w ∧ Val.lessdef v w := by
  intro n r1 r2 v H H0
  unfold make_divluimm
  cases H1 : Int64.is_power2' n with
  | some i =>
      rw [H0] at H
      exact ⟨_, rfl, by rw [Val.divlu_pow2 _ _ _ _ H1 H]; exact .lessdef_refl _⟩
  | none => exact ⟨v, by simpa [eval_operation, RTL.regs] using H, .lessdef_refl _⟩

-- Lean: the three lemmas above in the shape of the per-operation steps of `op_strength_reduction_correct`
-- below (generic environment, projections instead of Rocq's `let (op, args) := ...`).
private theorem makeMullimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I64) (r : reg) :
    let answer := make_mullimm n r
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.mull (regs.get r) (.Vlong n)) value := by
  have h := make_mullimm_correct (ge := ge) (sp := sp) (e := regs) m n r
  rw [← Prod.eta (make_mullimm n r)] at h
  exact h

private theorem makeDivlimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I64) (r₁ r₂ : reg)
    {value : val} (heval : Val.divls (regs.get r₁) (regs.get r₂) = some value)
    (hr₂ : regs.get r₂ = .Vlong n) :
    let answer := make_divlimm n r₁ r₂
    ∃ target,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some target ∧
      Val.lessdef value target := by
  have h := make_divlimm_correct (ge := ge) (sp := sp) (e := regs) m n r₁ r₂ value heval hr₂
  rw [← Prod.eta (make_divlimm n r₁ r₂)] at h
  exact h

private theorem makeDivluimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I64) (r₁ r₂ : reg)
    {value : val} (heval : Val.divlu (regs.get r₁) (regs.get r₂) = some value)
    (hr₂ : regs.get r₂ = .Vlong n) :
    let answer := make_divluimm n r₁ r₂
    ∃ target,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some target ∧
      Val.lessdef value target := by
  have h := make_divluimm_correct (ge := ge) (sp := sp) (e := regs) m n r₁ r₂ value heval hr₂
  rw [← Prod.eta (make_divluimm n r₁ r₂)] at h
  exact h

-- Lean: proof step for `make_modluimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeModluimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I64) (r₁ r₂ : reg)
    {value : val} (heval : Val.modlu (regs.get r₁) (regs.get r₂) = some value)
    (hr₂ : regs.get r₂ = .Vlong n) :
    let answer := make_modluimm n r₁ r₂
    ∃ target,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some target ∧
      Val.lessdef value target := by
  unfold make_modluimm
  int_unfold
  cases hp : Wrd.is_power2 n with
  | none =>
      exact ⟨value, by simpa [eval_operation, RTL.regs]
        using heval, .lessdef_refl _⟩
  | some logn =>
      cases hv : regs.get r₁ <;> simp [hr₂, hv, Val.modlu] at heval
      case Vlong x =>
        rcases heval with ⟨hnz, rfl⟩
        refine ⟨.Vlong (Wrd.modu x n), ?_, .lessdef_refl _⟩
        change some (Val.andl (regs.get r₁) (.Vlong (n - 1))) =
          some (.Vlong (Wrd.modu x n))
        rw [hv]
        simp only [Option.some.injEq]
        change Vlong (Wrd.and x (Wrd.sub n Wrd.one)) =
          Vlong (Wrd.modu x n)
        exact congrArg Vlong (Wrd.modu_and x n logn hp).symm


theorem make_modluimm_correct :
    ∀ n r1 r2 v,
    Val.modlu e#r1 e#r2 = some v →
    e#r2 = Vlong n →
    let (op, args) := make_modluimm n r1 r2
    ∃ w, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some w ∧ Val.lessdef v w := by
  intro n r1 r2 v h1 h2
  pair_let (make_modluimm n r1 r2)
  from_step (makeModluimmCorrect (ge := ge) sp m e n r1 r2 h1 h2)

-- Lean: proof step for `make_andlimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeAndlimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I64) (r : reg)
    (abstract : aval) :
    let answer := make_andlimm n r abstract
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.andl (regs.get r) (.Vlong n)) value := by
  unfold make_andlimm
  int_unfold
  by_cases hz : n = (0 : I64)
  · subst n
    refine ⟨.Vlong 0, ?_, ?_⟩
    · simp [eval_operation, RTL.regs]
    · cases regs.get r <;> simp [Val.and, Val.andl, Wrd.and] <;> constructor
  · have hzb : (n == (0 : I64)) = false := beq_eq_false_iff_ne.mpr hz
    rw [hzb]
    by_cases hm : n = (Wrd.mone : I64)
    · subst n
      refine ⟨regs.get r, ?_, ?_⟩
      · simp [eval_operation, RTL.regs]
      · cases regs.get r <;> try { exact .lessdef_undef _ }
        case Vlong x =>
          change Val.lessdef (.Vlong (x &&& BitVec.allOnes 64)) (.Vlong x)
          rw [BitVec.and_allOnes]
          exact .lessdef_refl _
    · have hmb : (n == (Wrd.mone : I64)) = false := beq_eq_false_iff_ne.mpr hm
      rw [hmb]
      refine ⟨Val.andl (regs.get r) (.Vlong n), ?_, .lessdef_refl _⟩
      simp [eval_operation, RTL.regs]


theorem make_andlimm_correct :
    ∀ n r x,
    let (op, args) := make_andlimm n r x
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.andl e#r (Vlong n)) v := by
  intro n r x
  pair_let (make_andlimm n r x)
  from_step (makeAndlimmCorrect (ge := ge) sp m e n r x)

-- Lean: proof step for `make_orlimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeOrlimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I64) (r : reg) :
    let answer := make_orlimm n r
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.orl (regs.get r) (.Vlong n)) value := by
  unfold make_orlimm
  int_unfold
  by_cases hz : n = (0 : I64)
  · subst n
    refine ⟨regs.get r, ?_, ?_⟩
    · simp [eval_operation, RTL.regs]
    · cases regs.get r <;> simp [Val.or, Val.orl, Wrd.or] <;> constructor
  · have hzb : (n == (0 : I64)) = false := beq_eq_false_iff_ne.mpr hz
    rw [hzb]
    by_cases hm : n = (Wrd.mone : I64)
    · subst n
      refine ⟨.Vlong Wrd.mone, ?_, ?_⟩
      · simp [eval_operation, RTL.regs]
      · cases regs.get r <;> try { exact .lessdef_undef _ }
        case Vlong x =>
          change Val.lessdef (.Vlong (x ||| BitVec.allOnes 64))
            (.Vlong (BitVec.allOnes 64))
          rw [BitVec.or_allOnes]
          exact .lessdef_refl _
    · have hmb : (n == (Wrd.mone : I64)) = false := beq_eq_false_iff_ne.mpr hm
      rw [hmb]
      refine ⟨Val.orl (regs.get r) (.Vlong n), ?_, .lessdef_refl _⟩
      simp [eval_operation, RTL.regs]


theorem make_orlimm_correct :
    ∀ n r,
    let (op, args) := make_orlimm n r
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.orl e#r (Vlong n)) v := by
  intro n r
  pair_let (make_orlimm n r)
  from_step (makeOrlimmCorrect (ge := ge) sp m e n r)

-- Lean: proof step for `make_xorlimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeXorlimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : I64) (r : reg) :
    let answer := make_xorlimm n r
    ∃ value,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.xorl (regs.get r) (.Vlong n)) value := by
  unfold make_xorlimm
  int_unfold
  by_cases hz : n = (0 : I64)
  · subst n
    refine ⟨regs.get r, ?_, ?_⟩
    · simp [eval_operation, RTL.regs]
    · cases regs.get r <;> simp [Val.xor, Val.xorl, Wrd.xor] <;> constructor
  · have hzb : (n == (0 : I64)) = false := beq_eq_false_iff_ne.mpr hz
    rw [hzb]
    by_cases hm : n = (Wrd.mone : I64)
    · subst n
      refine ⟨Val.notl (regs.get r), ?_, ?_⟩
      · simp [eval_operation, RTL.regs]
      · cases regs.get r <;> simp [Val.xor, Val.xorl, Wrd.xor, Wrd.not,
          Wrd.mone] <;> constructor
    · have hmb : (n == (Wrd.mone : I64)) = false := beq_eq_false_iff_ne.mpr hm
      rw [hmb]
      refine ⟨Val.xorl (regs.get r) (.Vlong n), ?_, .lessdef_refl _⟩
      simp [eval_operation, RTL.regs]


theorem make_xorlimm_correct :
    ∀ n r,
    let (op, args) := make_xorlimm n r
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.xorl e#r (Vlong n)) v := by
  intro n r
  pair_let (make_xorlimm n r)
  from_step (makeXorlimmCorrect (ge := ge) sp m e n r)

-- Lean: proof step for `make_mulfimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeMulfimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : CFloat) (r₁ r₂ : reg)
    (hr₂ : regs.get r₂ = .Vfloat n) :
    let answer := make_mulfimm n r₁ r₁ r₂
    ∃ value, eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
      (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.mulf (regs.get r₁) (regs.get r₂)) value := by
  unfold make_mulfimm
  int_unfold
  rw [show Wrd.repr 32 2 = (2 : I32) from rfl]
  by_cases hn : n = Float.of_int 2
  · subst n
    rw [if_pos rfl]
    refine ⟨Val.addf (regs.get r₁) (regs.get r₁),
      by simp [eval_operation, RTL.regs], ?_⟩
    rw [hr₂]
    cases regs.get r₁ <;>
      simp [Float.of_int, Float.two, Float.eqDec, Val.mulf, Val.addf, Float.mul] <;> constructor
  · rw [if_neg hn]
    exact ⟨Val.mulf (regs.get r₁) (regs.get r₂),
      by simp [eval_operation, RTL.regs], .lessdef_refl _⟩


theorem make_mulfimm_correct :
    ∀ n r1 r2,
    e#r2 = Vfloat n →
    let (op, args) := make_mulfimm n r1 r1 r2
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.mulf e#r1 e#r2) v := by
  intro n r1 r2 h
  pair_let (make_mulfimm n r1 r1 r2)
  from_step (makeMulfimmCorrect (ge := ge) sp m e n r1 r2 h)

-- Lean: proof step for `make_mulfimm_correct_2` (generic environment, projections; ADAPTATIONS O3).
private theorem makeMulfimmCorrect2 {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : CFloat) (r₁ r₂ : reg)
    (hr₁ : regs.get r₁ = .Vfloat n) :
    let answer := make_mulfimm n r₂ r₁ r₂
    ∃ value, eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
      (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.mulf (regs.get r₁) (regs.get r₂)) value := by
  unfold make_mulfimm
  int_unfold
  rw [show Wrd.repr 32 2 = (2 : I32) from rfl]
  by_cases hn : n = Float.of_int 2
  · subst n
    rw [if_pos rfl]
    refine ⟨Val.addf (regs.get r₂) (regs.get r₂),
      by simp [eval_operation, RTL.regs], ?_⟩
    rw [hr₁]
    cases regs.get r₂ <;>
      simp [Float.of_int, Float.two, Float.eqDec, Val.mulf, Val.addf, Float.mul]
    case Vfloat f =>
      by_cases hf : f.bits = (0x4000000000000000 : I64)
      · have heq : f = Float.two := by cases f; simp [Float.two] at hf ⊢; exact hf
        subst f
        simp [Float.two]
        exact .lessdef_refl _
      · cases f
        simp_all [Float.two]
        exact .lessdef_refl _
    all_goals exact .lessdef_undef _
  · rw [if_neg hn]
    exact ⟨Val.mulf (regs.get r₁) (regs.get r₂),
      by simp [eval_operation, RTL.regs], .lessdef_refl _⟩


theorem make_mulfimm_correct_2 :
    ∀ n r1 r2,
    e#r1 = Vfloat n →
    let (op, args) := make_mulfimm n r2 r1 r2
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.mulf e#r1 e#r2) v := by
  intro n r1 r2 h
  pair_let (make_mulfimm n r2 r1 r2)
  from_step (makeMulfimmCorrect2 (ge := ge) sp m e n r1 r2 h)

-- Lean: proof step for `make_mulfsimm_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem makeMulfsimmCorrect {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : CFloat32) (r₁ r₂ : reg)
    (hr₂ : regs.get r₂ = .Vsingle n) :
    let answer := make_mulfsimm n r₁ r₁ r₂
    ∃ value, eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
      (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.mulfs (regs.get r₁) (regs.get r₂)) value := by
  unfold make_mulfsimm
  int_unfold
  rw [show Wrd.repr 32 2 = (2 : I32) from rfl]
  by_cases hn : n = Float32.of_int 2
  · subst n
    rw [if_pos rfl]
    refine ⟨Val.addfs (regs.get r₁) (regs.get r₁),
      by simp [eval_operation, RTL.regs], ?_⟩
    rw [hr₂]
    cases regs.get r₁ <;>
      simp [Float32.of_int, Float32.two, Float32.eqDec, Val.mulfs, Val.addfs, Float32.mul] <;> constructor
  · rw [if_neg hn]
    exact ⟨Val.mulfs (regs.get r₁) (regs.get r₂),
      by simp [eval_operation, RTL.regs], .lessdef_refl _⟩


theorem make_mulfsimm_correct :
    ∀ n r1 r2,
    e#r2 = Vsingle n →
    let (op, args) := make_mulfsimm n r1 r1 r2
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.mulfs e#r1 e#r2) v := by
  intro n r1 r2 h
  pair_let (make_mulfsimm n r1 r1 r2)
  from_step (makeMulfsimmCorrect (ge := ge) sp m e n r1 r2 h)

-- Lean: proof step for `make_mulfsimm_correct_2` (generic environment, projections; ADAPTATIONS O3).
private theorem makeMulfsimmCorrect2 {ge : RTL.genv}
    (sp : block) (m : Mem.mem) (regs : RTL.regset) (n : CFloat32) (r₁ r₂ : reg)
    (hr₁ : regs.get r₁ = .Vsingle n) :
    let answer := make_mulfsimm n r₂ r₁ r₂
    ∃ value, eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
      (RTL.regs regs answer.2) m = some value ∧
      Val.lessdef (Val.mulfs (regs.get r₁) (regs.get r₂)) value := by
  unfold make_mulfsimm
  int_unfold
  rw [show Wrd.repr 32 2 = (2 : I32) from rfl]
  by_cases hn : n = Float32.of_int 2
  · subst n
    rw [if_pos rfl]
    refine ⟨Val.addfs (regs.get r₂) (regs.get r₂),
      by simp [eval_operation, RTL.regs], ?_⟩
    rw [hr₁]
    cases regs.get r₂ <;>
      simp [Float32.of_int, Float32.two, Val.mulfs, Val.addfs, Float32.mul,
        Float32.eqDec]
    case Vsingle f =>
      by_cases hf : f.bits = (0x40000000 : I32)
      · have heq : f = Float32.two := by cases f; simp [Float32.two] at hf ⊢; exact hf
        subst f
        simp [Float32.two]
        exact .lessdef_refl _
      · cases f
        simp_all [Float32.two]
        exact .lessdef_refl _
    all_goals exact .lessdef_undef _
  · rw [if_neg hn]
    exact ⟨Val.mulfs (regs.get r₁) (regs.get r₂),
      by simp [eval_operation, RTL.regs], .lessdef_refl _⟩


theorem make_mulfsimm_correct_2 :
    ∀ n r1 r2,
    e#r1 = Vsingle n →
    let (op, args) := make_mulfsimm n r2 r1 r2
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.mulfs e#r1 e#r2) v := by
  intro n r1 r2 h
  pair_let (make_mulfsimm n r2 r1 r2)
  from_step (makeMulfsimmCorrect2 (ge := ge) sp m e n r1 r2 h)

-- Lean: proof step for `make_cast8signed_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem zeroExtEqOfIsUns {n : Int} {i : I32}
    (_hn : 0 < n) (_hn32 : n ≤ 32) (hi : is_uns n i) : Int.zero_ext n i = i :=
  (is_uns_zero_ext n i).1 hi

-- Lean: proof step for `make_cast8signed_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem makeCast8signedCorrect {ge : RTL.genv}
    {bc : block_classification} {sp : block} {regs : RTL.regset} {mem : Mem.mem}
    {r : reg} {x : aval} (hmatch : vmatch bc (regs.get r) x) :
    let answer := make_cast8signed r x
    ∃ value, eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
      (RTL.regs regs answer.2) mem = some value ∧
      Val.lessdef (Val.sign_ext 8 (regs.get r)) value := by
  unfold make_cast8signed
  split
  · rename_i hin
    have hm := vmatch_ge _ _ _ _ (vincl_ge _ _ hin) hmatch
    refine ⟨regs.get r, by simp [eval_operation, RTL.regs], ?_⟩
    generalize hv : regs.get r = value at hm ⊢
    cases hm with
    | @vmatch_Sgn p i n hn hi =>
        rw [Val.sign_ext, (is_sgn_sign_ext 8 i (by decide)).1 hi]
        exact .lessdef_refl _
    | vmatch_Sgn_undef => exact .lessdef_undef _
  · exact ⟨Val.sign_ext 8 (regs.get r), by simp [eval_operation, RTL.regs], .lessdef_refl _⟩


theorem make_cast8signed_correct :
    ∀ r x,
    vmatch bc e#r x →
    let (op, args) := make_cast8signed r x
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.sign_ext 8 e#r) v := by
  intro r x h
  pair_let (make_cast8signed r x)
  from_step (makeCast8signedCorrect (ge := ge) (sp := sp) (mem := m) h)

-- Lean: proof step for `make_cast8unsigned_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem makeCast8unsignedCorrect {ge : RTL.genv}
    {bc : block_classification} {sp : block} {regs : RTL.regset} {mem : Mem.mem}
    {r : reg} {x : aval} (hmatch : vmatch bc (regs.get r) x) :
    let answer := make_cast8unsigned r x
    ∃ value, eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
      (RTL.regs regs answer.2) mem = some value ∧
      Val.lessdef (Val.zero_ext 8 (regs.get r)) value := by
  unfold make_cast8unsigned
  split
  · rename_i hin
    have hm := vmatch_ge _ _ _ _ (vincl_ge _ _ hin) hmatch
    refine ⟨regs.get r, by simp [eval_operation, RTL.regs], ?_⟩
    generalize hv : regs.get r = value at hm ⊢
    cases hm with
    | @vmatch_Uns p i n hn hi =>
        rw [Val.zero_ext, zeroExtEqOfIsUns (by omega) (by omega) hi]
        exact .lessdef_refl _
    | vmatch_Uns_undef => exact .lessdef_undef _
  · exact ⟨Val.zero_ext 8 (regs.get r), by simp [eval_operation, RTL.regs], .lessdef_refl _⟩


theorem make_cast8unsigned_correct :
    ∀ r x,
    vmatch bc e#r x →
    let (op, args) := make_cast8unsigned r x
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.zero_ext 8 e#r) v := by
  intro r x h
  pair_let (make_cast8unsigned r x)
  from_step (makeCast8unsignedCorrect (ge := ge) (sp := sp) (mem := m) h)

-- Lean: proof step for `make_cast16signed_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem makeCast16signedCorrect {ge : RTL.genv}
    {bc : block_classification} {sp : block} {regs : RTL.regset} {mem : Mem.mem}
    {r : reg} {x : aval} (hmatch : vmatch bc (regs.get r) x) :
    let answer := make_cast16signed r x
    ∃ value, eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
      (RTL.regs regs answer.2) mem = some value ∧
      Val.lessdef (Val.sign_ext 16 (regs.get r)) value := by
  unfold make_cast16signed
  split
  · rename_i hin
    have hm := vmatch_ge _ _ _ _ (vincl_ge _ _ hin) hmatch
    refine ⟨regs.get r, by simp [eval_operation, RTL.regs], ?_⟩
    generalize hv : regs.get r = value at hm ⊢
    cases hm with
    | @vmatch_Sgn p i n hn hi =>
        rw [Val.sign_ext, (is_sgn_sign_ext 16 i (by decide)).1 hi]
        exact .lessdef_refl _
    | vmatch_Sgn_undef => exact .lessdef_undef _
  · exact ⟨Val.sign_ext 16 (regs.get r), by simp [eval_operation, RTL.regs], .lessdef_refl _⟩


theorem make_cast16signed_correct :
    ∀ r x,
    vmatch bc e#r x →
    let (op, args) := make_cast16signed r x
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.sign_ext 16 e#r) v := by
  intro r x h
  pair_let (make_cast16signed r x)
  from_step (makeCast16signedCorrect (ge := ge) (sp := sp) (mem := m) h)

-- Lean: proof step for `make_cast16unsigned_correct` (generic environment, projections; ADAPTATIONS O3).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem makeCast16unsignedCorrect {ge : RTL.genv}
    {bc : block_classification} {sp : block} {regs : RTL.regset} {mem : Mem.mem}
    {r : reg} {x : aval} (hmatch : vmatch bc (regs.get r) x) :
    let answer := make_cast16unsigned r x
    ∃ value, eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
      (RTL.regs regs answer.2) mem = some value ∧
      Val.lessdef (Val.zero_ext 16 (regs.get r)) value := by
  unfold make_cast16unsigned
  split
  · rename_i hin
    have hm := vmatch_ge _ _ _ _ (vincl_ge _ _ hin) hmatch
    refine ⟨regs.get r, by simp [eval_operation, RTL.regs], ?_⟩
    generalize hv : regs.get r = value at hm ⊢
    cases hm with
    | @vmatch_Uns p i n hn hi =>
        rw [Val.zero_ext, zeroExtEqOfIsUns (by omega) (by omega) hi]
        exact .lessdef_refl _
    | vmatch_Uns_undef => exact .lessdef_undef _
  · exact ⟨Val.zero_ext 16 (regs.get r), by simp [eval_operation, RTL.regs], .lessdef_refl _⟩


theorem make_cast16unsigned_correct :
    ∀ r x,
    vmatch bc e#r x →
    let (op, args) := make_cast16unsigned r x
    ∃ v, eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v ∧
      Val.lessdef (Val.zero_ext 16 e#r) v := by
  intro r x h
  pair_let (make_cast16unsigned r x)
  from_step (makeCast16unsignedCorrect (ge := ge) (sp := sp) (mem := m) h)

-- Lean: proof step for `op_strength_reduction_correct` (generic environment, projections; ADAPTATIONS O3).
private theorem opStrengthReductionCorrect {ge : RTL.genv}
    {bc : block_classification} {regs : RTL.regset} {ae : aenv} {sp : block}
    (hmatch : ematch bc regs ae)
    (hgenv : genv_match bc ge) (hstack : bc sp = .BCstack)
    (mem : Mem.mem) (op : operation) (args : List reg) {value : val}
    (heval : eval_operation ge (.Vptr sp Ptrofs.zero) op
      (RTL.regs regs args) mem = some value) :
    let answer := op_strength_reduction op args (aregs ae args)
    ∃ target,
      eval_operation ge (.Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) mem = some target ∧
      Val.lessdef value target := by
  generalize hvals : aregs ae args = vals
  fun_cases op_strength_reduction op args vals
  all_goals simp only [aregs, areg, RTL.regs] at *
  all_goals try exact ⟨value, heval, .lessdef_refl _⟩
  case case1 =>
    rename_i r _
    have hm := hmatch r
    rw [aregOne hvals] at hm
    simp [eval_operation, RTL.regs] at heval
    subst value
    exact makeCast8signedCorrect hm
  case case2 =>
    rename_i r _
    have hm := hmatch r
    rw [aregOne hvals] at hm
    simp [eval_operation, RTL.regs] at heval
    subst value
    exact makeCast8unsignedCorrect hm
  case case3 =>
    rename_i r _
    have hm := hmatch r
    rw [aregOne hvals] at hm
    simp [eval_operation, RTL.regs] at heval
    subst value
    exact makeCast16signedCorrect hm
  case case4 =>
    rename_i r _
    have hm := hmatch r
    rw [aregOne hvals] at hm
    simp [eval_operation, RTL.regs] at heval
    subst value
    exact makeCast16unsignedCorrect hm
  case case5 =>
    have hv := ematchI hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    simpa [subAsAddNeg, RTL.regs] using
      (makeAddimmCorrect (ge := ge) sp mem regs (Wrd.neg _) _)
  case case6 =>
    have hv := ematchI hmatch (aregTwoLeft hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    rw [Val.mul_commut]
    exact makeMulimmCorrect _ _
  case case7 =>
    have hv := ematchI hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    exact makeMulimmCorrect _ _
  case case8 =>
    have hv := ematchI hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs] at heval
    exact makeDivimmCorrect heval hv
  case case9 =>
    have hv := ematchI hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs] at heval
    exact makeDivuimmCorrect heval hv
  case case10 =>
    have hv := ematchI hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs] at heval
    exact makeModuimmCorrect heval hv
  case case11 =>
    rename_i rLeft rRight n abstract
    have hv := ematchI hmatch (aregTwoLeft hvals)
    have hm : vmatch bc (regs.get rRight) abstract := by
      simpa [aregTwoRight hvals] using hmatch rRight
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    rw [Val.and_commut]
    exact makeAndimmCorrect hm
  case case12 =>
    rename_i rLeft rRight abstract n _
    have hv := ematchI hmatch (aregTwoRight hvals)
    have hm : vmatch bc (regs.get rLeft) abstract := by
      simpa [aregTwoLeft hvals] using hmatch rLeft
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    exact makeAndimmCorrect hm
  case case13 =>
    rename_i n r abstract
    have hm : vmatch bc (regs.get r) abstract := by
      simpa [aregOne hvals] using hmatch r
    simp [eval_operation, RTL.regs] at heval
    subst value
    exact makeAndimmCorrect hm
  case case14 =>
    have hv := ematchI hmatch (aregTwoLeft hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    rw [Val.or_commut]
    exact makeOrimmCorrect sp mem regs _ _
  case case15 =>
    have hv := ematchI hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    exact makeOrimmCorrect sp mem regs _ _
  case case16 =>
    have hv := ematchI hmatch (aregTwoLeft hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    rw [Val.xor_commut]
    exact makeXorimmCorrect sp mem regs _ _
  case case17 =>
    have hv := ematchI hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    exact makeXorimmCorrect sp mem regs _ _
  case case18 =>
    have hv := ematchI hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    exact makeShlimmCorrect sp mem regs _ _ _ hv
  case case19 =>
    have hv := ematchI hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    exact makeShrimmCorrect sp mem regs _ _ _ hv
  case case20 =>
    have hv := ematchI hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    exact makeShruimmCorrect sp mem regs _ _ _ hv
  case case21 =>
    rename_i addr _ _ _
    subst vals
    exact addrStrengthReduction32Correct hmatch addr args
      (by simpa [eval_operation, RTL.regs] using heval)
  case case22 =>
    have hv := ematchL hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    simpa [sublAsAddlNeg, RTL.regs] using
      (makeAddlimmCorrect (ge := ge) sp mem regs (Wrd.neg _) _)
  case case23 =>
    have hv := ematchL hmatch (aregTwoLeft hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    rw [Val.mull_commut]
    exact makeMullimmCorrect sp mem regs _ _
  case case24 =>
    have hv := ematchL hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    exact makeMullimmCorrect sp mem regs _ _
  case case25 =>
    have hv := ematchL hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs] at heval
    exact makeDivlimmCorrect sp mem regs _ _ _ heval hv
  case case26 =>
    have hv := ematchL hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs] at heval
    exact makeDivluimmCorrect sp mem regs _ _ _ heval hv
  case case27 =>
    have hv := ematchL hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs] at heval
    exact makeModluimmCorrect sp mem regs _ _ _ heval hv
  case case28 =>
    simp [eval_operation, RTL.regs,
      ematchL hmatch (aregTwoLeft hvals)] at heval
    subst value
    rw [Val.andl_commut]
    exact makeAndlimmCorrect sp mem regs _ _ _
  case case29 =>
    simp [eval_operation, RTL.regs,
      ematchL hmatch (aregTwoRight hvals)] at heval
    subst value
    exact makeAndlimmCorrect sp mem regs _ _ _
  case case30 =>
    simp [eval_operation, RTL.regs] at heval
    subst value
    exact makeAndlimmCorrect sp mem regs _ _ _
  case case31 =>
    simp [eval_operation, RTL.regs,
      ematchL hmatch (aregTwoLeft hvals)] at heval
    subst value
    rw [Val.orl_commut]
    exact makeOrlimmCorrect sp mem regs _ _
  case case32 =>
    simp [eval_operation, RTL.regs,
      ematchL hmatch (aregTwoRight hvals)] at heval
    subst value
    exact makeOrlimmCorrect sp mem regs _ _
  case case33 =>
    simp [eval_operation, RTL.regs,
      ematchL hmatch (aregTwoLeft hvals)] at heval
    subst value
    rw [Val.xorl_commut]
    exact makeXorlimmCorrect sp mem regs _ _
  case case34 =>
    simp [eval_operation, RTL.regs,
      ematchL hmatch (aregTwoRight hvals)] at heval
    subst value
    exact makeXorlimmCorrect sp mem regs _ _
  case case35 =>
    have hv := ematchI hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    exact makeShllimmCorrect sp mem regs _ _ _ hv
  case case36 =>
    have hv := ematchI hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    exact makeShrlimmCorrect sp mem regs _ _ _ hv
  case case37 =>
    have hv := ematchI hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    exact makeShrluimmCorrect sp mem regs _ _ _ hv
  case case38 =>
    rename_i addr _ _ _
    subst vals
    exact addrStrengthReduction64Correct hmatch hgenv hstack addr args
      (by simpa [eval_operation, RTL.regs] using heval)
  case case39 =>
    subst vals
    simp [eval_operation] at heval
    subst value
    exact makeCmpCorrect hmatch _ _ mem
  case case40 =>
    rename_i cond ty r₁ r₂ args' _ _ values'
    have htail : List.map (areg ae) args' = values' := by
      simpa using (List.cons.inj (List.cons.inj hvals).2).2
    rw [← htail]
    simp [eval_operation, RTL.regs] at heval
    subst value
    exact makeSelectCorrect hmatch sp mem cond ty r₁ r₂ args'
  case case41 =>
    rename_i r₁ r₂ _ n
    have hv := ematchF hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    simpa [RTL.regs, hv] using
      (makeMulfimmCorrect (ge := ge) sp mem regs n r₁ r₂ hv)
  case case42 =>
    rename_i r₁ r₂ n _ _
    have hv := ematchF hmatch (aregTwoLeft hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    simpa [RTL.regs, hv] using
      (makeMulfimmCorrect2 (ge := ge) sp mem regs n r₁ r₂ hv)
  case case43 =>
    rename_i r₁ r₂ _ n
    have hv := ematchFS hmatch (aregTwoRight hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    simpa [RTL.regs, hv] using
      (makeMulfsimmCorrect (ge := ge) sp mem regs n r₁ r₂ hv)
  case case44 =>
    rename_i r₁ r₂ n _ _
    have hv := ematchFS hmatch (aregTwoLeft hvals)
    simp [eval_operation, RTL.regs, hv] at heval
    subst value
    simpa [RTL.regs, hv] using
      (makeMulfsimmCorrect2 (ge := ge) sp mem regs n r₁ r₂ hv)


include GENV STACK MATCH in
theorem op_strength_reduction_correct :
    ∀ op args vl v,
    vl = List.map (fun r => AE.get r ae) args →
    eval_operation ge (Vptr sp Ptrofs.zero) op e##args m = some v →
    let (op', args') := op_strength_reduction op args vl
    ∃ w, eval_operation ge (Vptr sp Ptrofs.zero) op' e##args' m = some w ∧ Val.lessdef v w := by
  intro op args vl v hvl h
  subst hvl
  pair_let (op_strength_reduction op args (List.map (fun r => AE.get r ae) args))
  from_step (opStrengthReductionCorrect MATCH GENV STACK m op args h)

end STRENGTH_REDUCTION

end CompCert.ConstpropOpproof

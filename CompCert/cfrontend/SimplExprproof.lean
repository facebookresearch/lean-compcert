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
import CompCert.cfrontend.Csem
import CompCert.cfrontend.Clight
import CompCert.cfrontend.Cstrategy
import CompCert.common.Linking
import CompCert.common.Globalenvs
import CompCert.cfrontend.SimplExpr
import CompCert.cfrontend.SimplExprspec
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 cfrontend/SimplExprproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.SimplExprproof

-- Lean: the proofs below unfold `Val.add`, `Vtrue`, ... and rely on `simp` rewriting the
-- machine-integer operations `Int.add`, `Int.zero`, ... to their `BitVec` forms.
attribute [local simp] Wrd.add Wrd.sub Wrd.zero Wrd.one Wrd.eq

/-! Correctness proof for expression simplification. -/

-- Rocq: Require Import FunInd.
-- Rocq: Require Import Coqlib Maps Errors Integers.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Values Memory Events Globalenvs Smallstep.
-- Rocq: Require Import Ctypes Cop Csyntax Csem Cstrategy Clight.
-- Rocq: Require Import SimplExpr SimplExprspec.
-- (Lean: not opened: Csyntax and Csem (their `expr`, `genv`, ... clash with Clight's, which Rocq
-- lets shadow them); their names are written qualified.)
open CompCert.Coqlib CompCert.Maps CompCert.Errors CompCert.Integers CompCert.AST CompCert.Linking
  CompCert.Values CompCert.Events CompCert.Globalenvs CompCert.Smallstep CompCert.Ctypes
  CompCert.Cop CompCert.Cstrategy CompCert.Clight CompCert.SimplExpr CompCert.SimplExprspec

/-! ## Relational specification of the translation. -/

def match_prog (p : Csyntax.program) (tp : Clight.program) :=
    match_program_gen tr_fundef Eq p (program_of_program p) (program_of_program tp)
 ∧ prog_types tp = prog_types p

/- Lean: Rocq's global `first_unused_ident` is the file variable of SimplExpr.lean, with the
positivity premise `0 < first_unused_ident ()` (CONVENTIONS P3). -/
theorem transf_program_match (first_unused_ident : Unit → AST.ident) :
  ∀ p tp, 0 < first_unused_ident () → transl_program first_unused_ident p = .OK tp →
  match_prog p tp := by
  intro p tp hpos H
  unfold transl_program at H
  obtain ⟨x, EQ, H⟩ := Errors.bind_inversion _ _ _ H
  cases H
  refine ⟨?_, rfl⟩
  obtain ⟨defs, pub, main⟩ := x
  exact match_transform_partial_program2 tr_fundef Eq _ _ p _ _ EQ
    (fun _ f tf h => transl_fundef_spec first_unused_ident p f tf hpos h)
    (fun _ v tv h => by cases h; rfl)

/-! ## Semantic preservation -/

/- Lean: the composite environment of a compilation unit is included in the one of any program
it links into (the second conjunct of Ctypes' `linkorder_program`). -/
private theorem linkorder_cenv {cu p : Csyntax.program} (h : linkorder cu p) :
    ∀ id co, PTree.get id cu.prog_comp_env = some co → PTree.get id p.prog_comp_env = some co :=
  h.2

/- Lean: the symbol environments of two programs related by `match_program_gen` are equal
(stronger than Rocq's `Senv.equiv`, `Globalenvs.Genv.senv_match`; used by the proofs below, where the
external-call and volatile semantics are stated over the symbol environment). -/
private theorem senv_eq_of_match {C F1 V1 F2 V2 : Type} [Linker C]
    {mf : C → F1 → F2 → Prop} {mv : V1 → V2 → Prop} {ctx : C}
    {p : AST.program F1 V1} {tp : AST.program F2 V2}
    (h : match_program_gen mf mv ctx p tp) :
    Globalenvs.Genv.to_senv (Globalenvs.Genv.globalenv tp) = Globalenvs.Genv.to_senv (Globalenvs.Genv.globalenv p) :=
  SenvEq.senv_eq_of_equiv (Globalenvs.Genv.senv_match h) (Globalenvs.Genv.globalenvs_match h).mge_next

section PRESERVATION

variable {prog : Csyntax.program} {tprog : Clight.program}
variable (TRANSL : match_prog prog tprog)
/- Lean: the external-call specification of the port's semantics, a Lean-only section variable
declared after Rocq's (CONVENTIONS P9). -/
variable (S : ExtSpec)

-- Rocq: Let ge := Csem.globalenv prog.
-- Rocq: Let tge := Clight.globalenv tprog.
/- Lean: `ge` and `tge` are written out (`Csem.globalenv prog`, `Clight.globalenv tprog`) in the
statements of this section: a local notation would capture the identifiers `ge`/`tge` that the
proofs (and the generic helpers they reuse) bind. ADAPTATIONS.md. -/

/-! Invariance properties. -/

include TRANSL in
theorem comp_env_preserved :
  (Clight.globalenv tprog).genv_cenv = (Csem.globalenv prog).genv_cenv := by
  show tprog.prog_comp_env = prog.prog_comp_env
  have h1 := prog_comp_env_eq tprog
  have h2 := prog_comp_env_eq prog
  rw [TRANSL.2] at h1
  rw [h1] at h2
  exact Errors.res.OK.inj h2

include TRANSL in
theorem symbols_preserved :
  ∀ (s : AST.ident), Globalenvs.Genv.find_symbol (Clight.globalenv tprog).genv_genv s =
    Globalenvs.Genv.find_symbol (Csem.globalenv prog).genv_genv s :=
  Globalenvs.Genv.find_symbol_match TRANSL.1

include TRANSL in
theorem senv_preserved :
  Globalenvs.Senv.equiv (Csem.globalenv prog) (Clight.globalenv tprog) :=
  Globalenvs.Genv.senv_match TRANSL.1

-- Lean: `senv_preserved` as an equality (`senv_eq_of_match`).
include TRANSL in
private theorem senv_preserved_eq :
  Globalenvs.Genv.to_senv (Csem.globalenv prog).genv_genv = Globalenvs.Genv.to_senv (Clight.globalenv tprog).genv_genv :=
  (senv_eq_of_match TRANSL.1).symm

include TRANSL in
theorem function_ptr_translated :
  ∀ b f,
  Globalenvs.Genv.find_funct_ptr (Csem.globalenv prog).genv_genv b = some f →
  ∃ cu tf,
  Globalenvs.Genv.find_funct_ptr (Clight.globalenv tprog).genv_genv b = some tf ∧ tr_fundef cu f tf ∧
    linkorder cu prog :=
  Globalenvs.Genv.find_funct_ptr_match TRANSL.1

include TRANSL in
theorem functions_translated :
  ∀ v f,
  Globalenvs.Genv.find_funct (Csem.globalenv prog).genv_genv v = some f →
  ∃ cu tf,
  Globalenvs.Genv.find_funct (Clight.globalenv tprog).genv_genv v = some tf ∧ tr_fundef cu f tf ∧
    linkorder cu prog :=
  Globalenvs.Genv.find_funct_match TRANSL.1

theorem type_of_fundef_preserved :
  ∀ cu f tf, tr_fundef cu f tf →
  Clight.type_of_fundef tf = Csyntax.type_of_fundef f := by
  intro cu f tf h
  cases h with
  | tr_internal f tf hf =>
      cases hf with
      | tr_function_intro _ hr hc hp _ =>
          simp only [Clight.type_of_fundef, Csyntax.type_of_fundef, Clight.type_of_function,
            Csyntax.type_of_function, hr, hc, hp]
  | tr_external => rfl

theorem function_return_preserved :
  ∀ ce f tf, tr_function ce f tf →
  fn_return tf = Csyntax.fn_return f := by
  intro ce f tf h
  cases h with
  | tr_function_intro _ hr _ _ _ => exact hr

/- Lean: Rocq's `LINKORDER` in the form used by the proofs: the composite environment of the
compilation unit is consistent and included in the one of the target program. -/
private theorem ceIncl_of_linkorder {cu p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp) (h : linkorder cu p) :
    ∀ id co, (cu.prog_comp_env ! id) = some co →
      ((Clight.globalenv tp).genv_cenv ! id) = some co := by
  intro id co hco
  rw [comp_env_preserved hprog]
  exact linkorder_cenv h id co hco

-- Lean: see `ceIncl_of_linkorder`.
private theorem ceCons (cu : Csyntax.program) : composite_env_consistent cu.prog_comp_env :=
  build_composite_env_consistent _ _ (prog_comp_env_eq cu)

/-! Properties of smart constructors. -/

section TRANSLATION

variable {cunit : Csyntax.program}
variable (LINKORDER : linkorder cunit prog)
-- Rocq: Let ce := cunit.(prog_comp_env).
/- Lean: Rocq's `ce` is written out (`cunit.prog_comp_env`) in the statements of this section, as
`ge`/`tge` in the enclosing section (a local notation would capture the binders `ce` of the
helpers). -/

/- Lean: small inversion lemmas for Clight expression evaluation. -/
private theorem eval_Eaddrof_inv {ge : genv} {e : env} {le : temp_env} {m : Mem.mem}
    {a : expr} {ty : type} {l : block} {ofs : Ptrofs}
    (h : eval_expr ge e le m (Eaddrof a ty) (Vptr l ofs)) :
    eval_lvalue ge e le m a l ofs Full := by
  cases h with
  | eval_Eaddrof _ _ _ _ h => exact h
  | eval_Elvalue _ _ _ _ _ hl _ => cases hl

private theorem eval_Ederef_inv {ge : genv} {e : env} {le : temp_env} {m : Mem.mem}
    {a : expr} {ty : type} {l : block} {ofs : Ptrofs} {bf : bitfield}
    (h : eval_lvalue ge e le m (Ederef a ty) l ofs bf) :
    bf = Full ∧ eval_expr ge e le m a (Vptr l ofs) := by
  cases h with
  | eval_Ederef _ _ _ _ h => exact ⟨rfl, h⟩

theorem eval_Ederef' :
  ∀ ge e le m a t l ofs,
  eval_expr ge e le m a (Vptr l ofs) →
  eval_lvalue ge e le m (Ederef' a t) l ofs Full := by
  intro ge e le m a t l ofs h
  cases a with
  | Eaddrof a' ty =>
      simp only [Ederef']
      split
      · exact eval_Eaddrof_inv h
      · exact .eval_Ederef _ _ _ _ h
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _
  | Evar _ _ | Etempvar _ _ | Ederef _ _ | Eunop _ _ _ | Ebinop _ _ _ _
  | Ecast _ _ | Efield _ _ _ | Esizeof _ _ | Ealignof _ _ =>
      exact .eval_Ederef _ _ _ _ h

theorem typeof_Ederef' :
  ∀ a t, typeof (Ederef' a t) = t := by
  intro a t
  cases a <;> simp only [Ederef'] <;> try rfl
  case Eaddrof a' ty =>
    split
    · next h => exact h.symm
    · rfl

theorem eval_Eaddrof' :
  ∀ ge e le m a t l ofs,
  eval_lvalue ge e le m a l ofs Full →
  eval_expr ge e le m (Eaddrof' a t) (Vptr l ofs) := by
  intro ge e le m a t l ofs h
  cases a with
  | Ederef a' ty =>
      simp only [Eaddrof']
      split
      · exact (eval_Ederef_inv h).2
      · exact .eval_Eaddrof _ _ _ _ h
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _
  | Evar _ _ | Etempvar _ _ | Eaddrof _ _ | Eunop _ _ _ | Ebinop _ _ _ _
  | Ecast _ _ | Efield _ _ _ | Esizeof _ _ | Ealignof _ _ =>
      exact .eval_Eaddrof _ _ _ _ h

theorem typeof_Eaddrof' :
  ∀ a t, typeof (Eaddrof' a t) = t := by
  intro a t
  cases a <;> simp only [Eaddrof'] <;> try rfl
  case Ederef a' ty =>
    split
    · next h => exact h.symm
    · rfl

/- Lean: arithmetic helpers of `eval_make_normalize`. -/
private theorem and_mask_eq_zeroExt (n : I32) (width : Int)
    (hwidth : 0 < width) (hbound : width ≤ 32) :
    Wrd.and n (Wrd.repr 32 ((2 : Int) ^ width.toNat - 1)) =
      Wrd.zero_ext width n := by
  let k := width.toNat
  have hkpos : 0 < k := by simp only [k]; omega
  have hk : k ≤ 32 := by simp only [k]; omega
  have hp_le : (2 : Nat) ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have hp_pos : 0 < (2 : Nat) ^ k := Nat.two_pow_pos k
  have hmask_lt : (2 : Nat) ^ k - 1 < 2 ^ 32 := by omega
  have hcast : (2 : Int) ^ k - 1 = (((2 : Nat) ^ k - 1 : Nat) : Int) := by
    symm
    simpa using (Int.natCast_sub (m := (2 : Nat) ^ k) (n := 1) (by omega))
  have hmask : (Wrd.repr 32 ((2 : Int) ^ k - 1)).toNat = (2 : Nat) ^ k - 1 := by
    rw [hcast]
    simp [Wrd.repr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmask_lt]
  have hrem_lt : n.toNat % (2 : Nat) ^ k < 2 ^ 32 := by
    have hr := Nat.mod_lt n.toNat hp_pos
    omega
  have hzero : (Wrd.zero_ext width n).toNat = n.toNat % (2 : Nat) ^ k := by
    simp only [k] at hrem_lt ⊢
    have hnle : ¬ width ≤ 0 := by omega
    rw [Wrd.zero_ext, if_neg hnle]
    simp only [Wrd.unsigned, two_power_nat, zmod]
    rw [Int.fmod_eq_emod_of_nonneg _ (Int.pow_nonneg (by decide : (0 : Int) ≤ 2))]
    have hpowcast : (2 : Int) ^ width.toNat = ((2 : Nat) ^ width.toNat : Nat) := by
      simp
    rw [hpowcast, ← Int.natCast_emod]
    simp only [Wrd.repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hrem_lt]
  change Wrd.and n (Wrd.repr 32 ((2 : Int) ^ k - 1)) = Wrd.zero_ext width n
  apply BitVec.eq_of_toNat_eq
  simp only [Wrd.and, BitVec.toNat_and]
  rw [hmask, hzero, Nat.and_two_pow_sub_one_eq_mod]

private theorem signExt_eq_bmod (n : I32) (width : Int)
    (hwidth : 0 < width) :
    Wrd.sign_ext width n =
      Wrd.repr 32 (Int.bmod (Wrd.unsigned n) ((2 : Nat) ^ width.toNat)) := by
  have hnle : ¬ width ≤ 0 := by omega
  have hkne : width.toNat ≠ 0 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hkne
  have hpnonneg : 0 ≤ (2 : Int) ^ width.toNat := Int.pow_nonneg (by decide)
  have hf : (Wrd.unsigned n).fmod ((2 : Int) ^ width.toNat) =
      Wrd.unsigned n % ((2 : Int) ^ width.toNat) :=
    Int.fmod_eq_emod_of_nonneg _ hpnonneg
  simp only [Wrd.sign_ext, if_neg hnle, Wrd.repr]
  change BitVec.ofInt 32
      (if (Wrd.unsigned n).fmod ((2 : Int) ^ width.toNat) ≥
          zdiv ((2 : Int) ^ width.toNat) 2 then
        (Wrd.unsigned n).fmod ((2 : Int) ^ width.toNat) -
          ((2 : Int) ^ width.toNat)
      else (Wrd.unsigned n).fmod ((2 : Int) ^ width.toNat)) = _
  rw [hf]
  have hpowcast : (2 : Int) ^ width.toNat =
      (((2 : Nat) ^ width.toNat : Nat) : Int) := by
    exact (Int.natCast_pow 2 width.toNat).symm
  rw [hpowcast]
  simp only [hk, zdiv, Int.bmod_def, Nat.pow_succ,
    Int.natCast_mul, Int.natCast_pow]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  split <;> split <;> congr 1 <;> omega

private theorem signExt_eq_native (n : I32) (width : Int)
    (hwidth : 0 < width) :
    Wrd.sign_ext width n = (n.setWidth width.toNat).signExtend 32 := by
  rw [signExt_eq_bmod n width hwidth]
  change BitVec.ofInt 32
      (Int.bmod (↑n.toNat) ((2 : Nat) ^ width.toNat)) =
    BitVec.ofInt 32 (n.setWidth width.toNat).toInt
  rw [BitVec.toInt_setWidth]

private theorem shift_sign_native (n : BitVec 32) (k : Nat)
    (hkpos : 0 < k) (hk : k ≤ 32) :
    (n <<< (32 - k)).sshiftRight (32 - k) =
      (n.setWidth k).signExtend 32 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_sshiftRight, BitVec.getElem_signExtend]
  split
  · rename_i hs
    have hik : i < k := by omega
    have hnot : ¬ 32 - k + i < 32 - k := by omega
    simp [BitVec.getElem_shiftLeft, hnot, hik]
    rw [BitVec.getLsbD_eq_getElem hi]
  · rename_i hs
    have hik : ¬ i < k := by omega
    simp only [hik, ↓reduceDIte]
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_setWidth]
    simp only [hkpos, decide_true, Bool.true_and, BitVec.getLsbD_shiftLeft]
    have hlast : 32 - 1 < 32 := by omega
    have hshift : ¬ 32 - 1 < 32 - k := by omega
    simp only [hlast, decide_true, hshift, decide_false, Bool.not_false,
      Bool.true_and]
    congr 1
    omega

private theorem shift_pair_eq_signExt (n : I32) (width : Int)
    (hwidth : 0 < width) (hbound : width ≤ 32) :
    Wrd.shr
        (Wrd.shl n (Wrd.repr 32 (Wrd.zwordsize 32 - width)))
        (Wrd.repr 32 (Wrd.zwordsize 32 - width)) =
      Wrd.sign_ext width n := by
  rw [signExt_eq_native n width hwidth]
  have hk : width.toNat ≤ 32 := by omega
  have hkpos : 0 < width.toNat := by omega
  have hshift :
      (Wrd.repr 32 (Wrd.zwordsize 32 - width)).toNat =
        32 - width.toNat := by
    unfold Wrd.repr Wrd.zwordsize
    rw [BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have hslt : 32 - width.toNat < 32 := by omega
  simp only [Wrd.shr, Wrd.shl, hshift]
  rw [if_neg (by omega), if_neg (by omega)]
  exact shift_sign_native n width.toNat hkpos hk

theorem eval_make_normalize :
  ∀ ge e le m a n sz sg sg1 attr width,
  0 < width → width ≤ bitsize_intsize sz →
  typeof a = Tint sz sg1 attr →
  eval_expr ge e le m a (Vint n) →
  eval_expr ge e le m (make_normalize sz sg width a) (Vint (bitfield_normalize sz sg width n)) := by
  intro ge e le m a n sz sg sg1 attr width hwidth hbound htype heval
  have hbound32 : width ≤ 32 := by
    cases sz <;> simp [bitsize_intsize] at hbound ⊢ <;> omega
  unfold make_normalize bitfield_normalize
  rw [show two_p width = (2 : Int) ^ width.toNat by simp only [two_p]; rw [if_neg (by omega)]]
  rw [show (decide (sz = .IBool) || decide (sg = .Unsigned)) =
      (sz == .IBool || sg == .Unsigned) by cases sz <;> cases sg <;> rfl]
  split <;> rename_i hc
  · apply eval_expr.eval_Ebinop .Oand a _ a.typeof (.Vint n)
      (.Vint (Wrd.repr 32 ((2 : Int) ^ width.toNat - 1)))
    · exact heval
    · exact .eval_Econst_int _ _
    · rw [htype]
      cases sz <;> cases sg1 <;>
        simp [typeof, sem_binary_operation, sem_and, sem_binarith,
          classify_binarith, binarith_type, sem_cast, classify_cast, type_int32s,
          Archi.ptr64, cast_int_int,
          and_mask_eq_zeroExt n width hwidth hbound32]
  · let amount := Wrd.repr 32 (Wrd.zwordsize 32 - width)
    have hlt : Wrd.ltu amount (Wrd.iwordsize 32) = true := by
      dsimp [amount]
      simp [Wrd.ltu, Wrd.unsigned, Wrd.iwordsize, Wrd.repr, Wrd.zwordsize]
      omega
    have hshl : Clight.eval_expr ge e le m
        (.Ebinop .Oshl a (.Econst_int amount type_int32s) type_int32s)
        (.Vint (Wrd.shl n amount)) := by
      apply eval_expr.eval_Ebinop .Oshl a _ type_int32s (.Vint n) (.Vint amount)
      · exact heval
      · exact .eval_Econst_int _ _
      · rw [htype]
        cases sz <;> cases sg1 <;>
          simp [typeof, sem_binary_operation, sem_shl, sem_shift,
            classify_shift, typeconv, remove_attributes, change_attributes,
            type_int32s, hlt]
    apply eval_expr.eval_Ebinop .Oshr _ _ a.typeof
      (.Vint (Wrd.shl n amount)) (.Vint amount)
    · exact hshl
    · exact .eval_Econst_int _ _
    · simp [typeof, sem_binary_operation, sem_shr, sem_shift,
        classify_shift, typeconv, remove_attributes, change_attributes,
        type_int32s, hlt, shift_pair_eq_signExt n width hwidth hbound32, amount]

private theorem typeofContext {kfrom kto : Csem.kind} {C : Csyntax.expr → Csyntax.expr}
    (hC : leftcontext kfrom kto C) {e₁ e₂ : Csyntax.expr}
    (hty : e₁.typeof = e₂.typeof) :
    (C e₁).typeof = (C e₂).typeof := by
  induction hC using leftcontext.rec
    (motive_2 := fun _ _ => True) <;> simp_all [Csyntax.typeof]

private theorem trSimpleExprNil {ce : composite_env} {le : temp_env}
    {dst : destination} {r : Csyntax.expr} {sl : List Clight.statement}
    {a : Clight.expr} {tmps : List AST.ident}
    (h : tr_expr ce le dst r sl a tmps)
    (hdst : dst = .For_val ∨ dst = .For_effects)
    (hsimple : simple r = true) : sl = [] := by
  induction h using tr_expr.rec
    (motive_2 := fun rl sl _ _ _ => simplelist rl = true → sl = []) <;>
    simp_all [simple, simplelist, final]
  all_goals
    try rcases ‹_ = destination.For_val ∨ _ = destination.For_effects› with rfl | rfl <;>
      simp_all
  all_goals cases ‹tr_rvalof _ _ _ _ _ _› <;> simp_all


private theorem trSimpleExprlistNil {ce : composite_env} {le : temp_env}
    {rl : Csyntax.exprlist} {sl : List Clight.statement} {al : List Clight.expr}
    {tmps : List AST.ident} (h : tr_exprlist ce le rl sl al tmps)
    (hsimple : simplelist rl = true) : sl = [] := by
  induction h using tr_exprlist.rec
    (motive_1 := fun dst r sl _ _ _ =>
      (dst = .For_val ∨ dst = .For_effects) → simple r = true → sl = []) <;>
    simp_all [simple, simplelist, final]
  all_goals
    try rcases ‹_ = destination.For_val ∨ _ = destination.For_effects› with rfl | rfl <;>
      simp_all
  all_goals cases ‹tr_rvalof _ _ _ _ _ _› <;> simp_all

/- Lean: `SimplExprproof.deref_loc_translated`.  A volatile scalar access is emitted
as a builtin statement by `SimplExpr`; all other accesses become a Clight
location read.  In the volatile branch the original `volatile_load` derivation
is retained, ready for the external-call preservation lemma. -/
private theorem derefLocTranslated {ge : Csem.genv} {ty : type} {m : Mem.mem} {b : block}
    {ofs : Ptrofs} {bf : bitfield} {t : Events.trace} {v : val}
    (h : Csem.deref_loc ge ty m b ofs bf t v) :
    match chunk_for_volatile_type ty bf with
    | none => t = Events.E0 ∧ deref_loc ty m b ofs bf v
    | some chunk => bf = .Full ∧ Events.volatile_load ge chunk m b ofs t v := by
  cases h with
  | deref_loc_value chunk v hmode hvol hload =>
      simp [chunk_for_volatile_type, hvol]
      exact .deref_loc_value chunk v hmode hload
  | deref_loc_volatile chunk t v hmode hvol hvload =>
      simp [chunk_for_volatile_type, hvol, hmode]
      exact hvload
  | deref_loc_reference hmode =>
      simp [chunk_for_volatile_type, hmode]
      exact .deref_loc_reference hmode
  | deref_loc_copy hmode =>
      simp [chunk_for_volatile_type, hmode]
      exact .deref_loc_copy hmode
  | deref_loc_bitfield sz sg pos width v hbit =>
      have hd : deref_loc ty m b ofs (.Bits sz sg pos width) v :=
        .deref_loc_bitfield sz sg pos width v hbit
      unfold chunk_for_volatile_type
      by_cases hv : type_is_volatile ty = true
      · rw [if_pos hv]
        cases hm : access_mode ty <;> simp <;> exact hd
      · rw [if_neg hv]
        exact ⟨rfl, hd⟩

/- Lean: `SimplExprproof.assign_loc_translated`. -/
private theorem assignLocTranslated {ge : Csem.genv} {tge : genv}
    (hce : tge.genv_cenv = ge.genv_cenv) {ty : type} {m : Mem.mem} {b : block}
    {ofs : Ptrofs} {bf : bitfield} {v : val} {t : Events.trace} {m' : Mem.mem} {v' : val}
    (h : Csem.assign_loc ge ty m b ofs bf v t m' v') :
    match chunk_for_volatile_type ty bf with
    | none => t = Events.E0 ∧ assign_loc tge.genv_cenv ty m b ofs bf v m'
    | some chunk => bf = .Full ∧ Events.volatile_store ge chunk m b ofs v t m' := by
  cases h with
  | assign_loc_value v chunk m' hmode hvol hstore =>
      simp [chunk_for_volatile_type, hvol]
      exact .assign_loc_value v chunk m' hmode hstore
  | assign_loc_volatile v chunk t m' hmode hvol hvstore =>
      simp [chunk_for_volatile_type, hvol, hmode]
      exact hvstore
  | assign_loc_copy b' ofs' bytes m' hmode hal1 hal2 hsep hload hstore =>
      simp [chunk_for_volatile_type, hmode]
      rw [hce]
      exact .assign_loc_copy b' ofs' bytes m' hmode
        (fun _ => hal1)
        (fun _ => hal2) hsep hload hstore
  | assign_loc_bitfield sz sg pos width v m' v' hbit =>
      have ha : assign_loc ge.genv_cenv ty m b ofs
          (.Bits sz sg pos width) v m' :=
        .assign_loc_bitfield sz sg pos width v m' v' hbit
      have ha' : assign_loc tge.genv_cenv ty m b ofs
          (.Bits sz sg pos width) v m' := by simpa [hce] using ha
      unfold chunk_for_volatile_type
      by_cases hv : type_is_volatile ty = true
      · rw [if_pos hv]
        cases hm : access_mode ty <;> simp <;> exact ha'
      · rw [if_neg hv]
        exact ⟨rfl, ha'⟩


private def TrSimpleRvalueResult (tge : genv) (e : env) (m : Mem.mem)
    (r : Csyntax.expr) (v : val) (le : temp_env) (dst : destination)
    (sl : List Clight.statement) (a : Clight.expr) : Prop :=
  match dst with
  | .For_val => sl = [] ∧ r.typeof = a.typeof ∧ Clight.eval_expr tge e le m a v
  | .For_effects => sl = []
  | .For_set sd => ∃ b, sl = do_set sd b ∧ r.typeof = b.typeof ∧ Clight.eval_expr tge e le m b v

private def TrSimpleLvalueResult (tge : genv) (e : env) (m : Mem.mem)
    (l : Csyntax.expr) (b : block) (ofs : Ptrofs) (bf : bitfield)
    (le : temp_env) (sl : List Clight.statement) (a : Clight.expr) : Prop :=
  sl = [] ∧ l.typeof = a.typeof ∧ eval_lvalue tge e le m a b ofs bf

mutual
private def exprDepth : Csyntax.expr → Nat
  | .Eval .. | .Evar .. | .Esizeof .. | .Ealignof .. | .Eloc .. => 1
  | .Efield a .. | .Evalof a _ | .Ederef a _ | .Eaddrof a _ | .Eunop _ a _
  | .Ecast a _ | .Epostincr _ a _ | .Eparen a _ _ => exprDepth a + 1
  | .Ebinop _ a b _ | .Eseqand a b _ | .Eseqor a b _ | .Eassign a b _
  | .Ecomma a b _ => max (exprDepth a) (exprDepth b) + 1
  | .Eassignop _ a b _ _ => max (exprDepth a) (exprDepth b) + 1
  | .Econdition a b c _ => max (exprDepth a) (max (exprDepth b) (exprDepth c)) + 1
  | .Ecall a args _ => max (exprDepth a) (exprlistDepth args) + 1
  | .Ebuiltin _ _ args _ => exprlistDepth args + 1

private def exprlistDepth : Csyntax.exprlist → Nat
  | .Enil => 1
  | .Econs a rest => max (exprDepth a) (exprlistDepth rest) + 1
end

/- Lean: generalised to the composite environment `ce` of a compilation unit, consistent and
included in `ge`'s (Rocq's section hypothesis `LINKORDER`, proof of `is_bitfield_access_sound`). -/
private theorem isBitfieldAccessSound {ge : genv} {ce : composite_env}
    (hceIncl : ∀ id co, (ce ! id) = some co → (ge.genv_cenv ! id) = some co)
    (hceCons : composite_env_consistent ce)
    {e : env} {le : temp_env} {m : Mem.mem}
    {a : Clight.expr} {b : block} {ofs : Ptrofs} {bf bf' : bitfield}
    (heval : eval_lvalue ge e le m a b ofs bf)
    (htr : tr_is_bitfield_access ce a bf') : bf' = bf := by
  cases heval with
  | eval_Evar_local id l ty h => simpa [tr_is_bitfield_access] using htr
  | eval_Evar_global id l ty hnone hsym => simpa [tr_is_bitfield_access] using htr
  | eval_Ederef a ty l ofs h => simpa [tr_is_bitfield_access] using htr
  | eval_Efield_struct a i ty l ofs id co att delta bf he hty hco hoff =>
      simp only [tr_is_bitfield_access] at htr
      rw [hty] at htr
      rcases htr with ⟨co', delta', hco', hoff'⟩
      have hco'' := hceIncl id co' hco'
      rw [hco] at hco''
      cases hco''
      rw [field_offset_stable ce ge.genv_cenv hceIncl i (co_members co)
        (hceCons id co hco').co_consistent_complete] at hoff
      rw [hoff] at hoff'
      cases hoff'
      rfl
  | eval_Efield_union a i ty l ofs id co att delta bf he hty hco hoff =>
      simp only [tr_is_bitfield_access] at htr
      rw [hty] at htr
      rcases htr with ⟨co', delta', hco', hoff'⟩
      have hco'' := hceIncl id co' hco'
      rw [hco] at hco''
      cases hco''
      rw [union_field_offset_stable ce ge.genv_cenv hceIncl i (co_members co)
        (hceCons id co hco').co_consistent_complete] at hoff
      rw [hoff] at hoff'
      cases hoff'
      rfl

private theorem makeAssignValueSound
    {sge : Csem.genv} {ty : type} {m : Mem.mem} {b : block} {ofs : Ptrofs}
    {bf : bitfield} {v : val} {t : Events.trace} {m' : Mem.mem} {v' : val}
    (hassign : Csem.assign_loc sge ty m b ofs bf v t m' v')
    {tge : genv} {e : env} {le : temp_env} {m'' : Mem.mem} {r : Clight.expr}
    (hty : r.typeof = ty) (heval : Clight.eval_expr tge e le m'' r v) :
    Clight.eval_expr tge e le m'' (make_assign_value bf r) v' := by
  cases hassign with
  | assign_loc_value => simpa [make_assign_value] using heval
  | assign_loc_volatile => simpa [make_assign_value] using heval
  | assign_loc_copy => simpa [make_assign_value] using heval
  | assign_loc_bitfield sz sg pos width v m' v' hstore =>
      cases hstore with
      | store_bitfield_intro sz sg1 attr sg pos width m addr c n m' hpos hwc
          hbound hsg hload hstore =>
          obtain ⟨hwidth, hcarrier⟩ := hwc
          simp only [make_assign_value]
          exact eval_make_normalize tge e le m'' r n sz sg sg1 attr width hwidth hcarrier hty heval

private theorem typeofMakeAssignValue (bf : bitfield) (r : Clight.expr) :
    (make_assign_value bf r).typeof = r.typeof := by
  cases bf with
  | Full => rfl
  | Bits sz sg pos width =>
      simp only [make_assign_value]
      unfold make_normalize
      split <;> rfl

-- Lean: private helpers of `tr_simple` (translation of simple expressions).

set_option maxHeartbeats 1000000 in
mutual

private theorem trSimpleRvalue {sge : Csem.genv} {tge : genv} {ce : composite_env}
    (hce : tge.genv_cenv = sge.genv_cenv)
    (hsym : ∀ id, Globalenvs.Genv.find_symbol tge.genv_genv id = Globalenvs.Genv.find_symbol sge.genv_genv id)
    {e : Csem.env} {m : Mem.mem} {r : Csyntax.expr} {v : val}
    (heval : eval_simple_rvalue sge e m r v) {le : temp_env} {dst : destination}
    {sl : List Clight.statement} {a : Clight.expr} {tmps : List AST.ident}
    (htr : tr_expr ce le dst r sl a tmps) :
    TrSimpleRvalueResult tge e m r v le dst sl a := by
  cases heval with
  | esr_val v ty =>
      cases htr with
      | tr_val_effect => rfl
      | tr_val_value v ty a tmps hty hev =>
          exact ⟨rfl, hty.symm, hev tge e le m (fun _ _ => rfl)⟩
      | tr_val_set sd v ty a any tmps hty hev =>
          exact ⟨a, rfl, hty.symm, hev tge e le m (fun _ _ => rfl)⟩
  | esr_rvalof b ofs bf l ty v hl hty hvol hderef =>
      cases htr with
      | tr_valof dst e1 ty tmps sl1 a1 tmps1 sl2 a2 tmps2 hinner hrval _ _ _ =>
          have hi := trSimpleLvalue hce hsym hl hinner
          rcases hi with ⟨rfl, htype, hlval⟩
          cases hrval with
          | tr_rvalof_nonvol tmps hnonvol =>
              have hd := derefLocTranslated hderef
              have hchunk : chunk_for_volatile_type ty bf = none := by
                simp [chunk_for_volatile_type, hvol]
              rw [hchunk] at hd
              rcases hd with ⟨_, hd⟩
              rw [hty, htype] at hd
              have hev : Clight.eval_expr tge e le m a v :=
                .eval_Elvalue a b ofs bf v hlval hd
              cases dst with
              | For_val => exact ⟨by simp [final], hty.trans htype, hev⟩
              | For_effects => simp [TrSimpleRvalueResult, final]
              | For_set sd => exact ⟨a, by simp [final], hty.trans htype, hev⟩
          | tr_rvalof_vol => simp_all
  | esr_addrof b ofs l ty hl =>
      cases htr with
      | tr_addrof dst e1 ty tmps sl1 a1 hinner =>
          rcases trSimpleLvalue hce hsym hl hinner with ⟨rfl, htype, hlval⟩
          have hev := eval_Eaddrof' _ _ _ _ a1 ty b ofs hlval
          have hout := typeof_Eaddrof' a1 ty
          cases dst with
          | For_val => exact ⟨by simp [final], hout.symm, hev⟩
          | For_effects => simp [TrSimpleRvalueResult, final]
          | For_set sd => exact ⟨Eaddrof' a1 ty, by simp [final], hout.symm, hev⟩
  | esr_unop op r ty v1 v hr hop =>
      cases htr with
      | tr_unop dst op e1 ty tmps sl1 a1 hinner =>
          have hi := trSimpleRvalue hce hsym hr hinner
          rcases hi with ⟨rfl, htype, he⟩
          have hev : Clight.eval_expr tge e le m (.Eunop op a1 ty) v :=
            .eval_Eunop op a1 ty v1 v he (by simpa [hce, htype] using hop)
          cases dst with
          | For_val => exact ⟨by simp [final], rfl, hev⟩
          | For_effects => simp [TrSimpleRvalueResult, final]
          | For_set sd => exact ⟨.Eunop op a1 ty, by simp [final], rfl, hev⟩
  | esr_binop op r1 r2 ty v1 v2 v hr1 hr2 hop =>
      cases htr with
      | tr_binop dst op e1 e2 ty sl1 a1 tmps1 sl2 a2 tmps2 tmps htr1 htr2 _ _ _ =>
          rcases trSimpleRvalue hce hsym hr1 htr1 with ⟨rfl, ht1, he1⟩
          rcases trSimpleRvalue hce hsym hr2 htr2 with ⟨rfl, ht2, he2⟩
          have hev : Clight.eval_expr tge e le m (.Ebinop op a1 a2 ty) v :=
            .eval_Ebinop op a1 a2 ty v1 v2 v he1 he2 (by simpa [hce, ht1, ht2] using hop)
          cases dst with
          | For_val => exact ⟨by simp [final], rfl, hev⟩
          | For_effects => simp [TrSimpleRvalueResult, final]
          | For_set sd => exact ⟨.Ebinop op a1 a2 ty, by simp [final], rfl, hev⟩
  | esr_cast ty r v1 v hr hcast =>
      cases htr with
      | tr_cast_val dst e1 ty sl1 a1 tmps hinner =>
          rcases trSimpleRvalue hce hsym hr hinner with ⟨rfl, htype, he⟩
          have hev : Clight.eval_expr tge e le m (.Ecast a1 ty) v :=
            .eval_Ecast a1 ty v1 v he (by simpa [htype] using hcast)
          cases dst with
          | For_val => exact ⟨by simp [final], rfl, hev⟩
          | For_effects => simp [TrSimpleRvalueResult, final]
          | For_set sd => exact ⟨.Ecast a1 ty, by simp [final], rfl, hev⟩
      | tr_cast_effects e1 ty sl1 a1 any tmps hinner =>
          exact trSimpleRvalue hce hsym hr hinner
  | esr_sizeof ty1 ty =>
      cases htr with
      | tr_sizeof dst ty1 ty tmps =>
          have hev : Clight.eval_expr tge e le m (.Esizeof ty1 ty)
              (Values.Vptrofs (Ptrofs.repr (sizeof sge.genv_cenv ty1))) := by
            rw [← hce]
            exact .eval_Esizeof ty1 ty
          cases dst with
          | For_val => exact ⟨by simp [final], rfl, hev⟩
          | For_effects => simp [TrSimpleRvalueResult, final]
          | For_set sd => exact ⟨.Esizeof ty1 ty, by simp [final], rfl, hev⟩
  | esr_alignof ty1 ty =>
      cases htr with
      | tr_alignof dst ty1 ty tmps =>
          have hev : Clight.eval_expr tge e le m (.Ealignof ty1 ty)
              (Values.Vptrofs (Ptrofs.repr (alignof sge.genv_cenv ty1))) := by
            rw [← hce]
            exact .eval_Ealignof ty1 ty
          cases dst with
          | For_val => exact ⟨by simp [final], rfl, hev⟩
          | For_effects => simp [TrSimpleRvalueResult, final]
          | For_set sd => exact ⟨.Ealignof ty1 ty, by simp [final], rfl, hev⟩
termination_by exprDepth r
decreasing_by all_goals simp_all only [exprDepth]; omega

private theorem trSimpleLvalue {sge : Csem.genv} {tge : genv} {ce : composite_env}
    (hce : tge.genv_cenv = sge.genv_cenv)
    (hsym : ∀ id, Globalenvs.Genv.find_symbol tge.genv_genv id = Globalenvs.Genv.find_symbol sge.genv_genv id)
    {e : Csem.env} {m : Mem.mem} {l : Csyntax.expr} {b : block} {ofs : Ptrofs}
    {bf : bitfield} (heval : eval_simple_lvalue sge e m l b ofs bf)
    {le : temp_env} {sl : List Clight.statement} {a : Clight.expr} {tmps : List AST.ident}
    (htr : tr_expr ce le .For_val l sl a tmps) :
    TrSimpleLvalueResult tge e m l b ofs bf le sl a := by
  cases heval with
  | esl_loc => cases htr
  | esl_var_local x ty b hget =>
      cases htr with
      | tr_var => exact ⟨rfl, rfl, .eval_Evar_local x b ty hget⟩
  | esl_var_global x ty b hnone hfind =>
      cases htr with
      | tr_var => exact ⟨rfl, rfl, .eval_Evar_global x b ty hnone (by simpa [hsym x] using hfind)⟩
  | esl_deref r ty b ofs hr =>
      cases htr with
      | tr_deref dst e1 ty sl1 a1 tmps hinner =>
          rcases trSimpleRvalue hce hsym hr hinner with ⟨rfl, htype, he⟩
          exact ⟨rfl, (typeof_Ederef' a1 ty).symm,
            eval_Ederef' _ _ _ _ a1 ty b ofs he⟩
  | esl_field_struct r fld ty b ofs id co att delta bf hr htype hco hoff =>
      cases htr with
      | tr_field dst e1 fld ty sl1 a1 tmps hinner =>
          rcases trSimpleRvalue hce hsym hr hinner with ⟨rfl, ht, he⟩
          refine ⟨rfl, rfl, .eval_Efield_struct a1 fld ty b ofs id co att delta bf he ?_ ?_ ?_⟩
          · simpa [ht] using htype
          · simpa [hce] using hco
          · simpa [hce] using hoff
  | esl_field_union r fld ty b ofs id co att delta bf hr htype hoff hco =>
      cases htr with
      | tr_field dst e1 fld ty sl1 a1 tmps hinner =>
          rcases trSimpleRvalue hce hsym hr hinner with ⟨rfl, ht, he⟩
          refine ⟨rfl, rfl, .eval_Efield_union a1 fld ty b ofs id co att delta bf he ?_ ?_ ?_⟩
          · simpa [ht] using htype
          · simpa [hce] using hco
          · simpa [hce] using hoff
termination_by exprDepth l
decreasing_by all_goals simp_all only [exprDepth]; omega

end

private theorem trSimpleExprlist {sge : Csem.genv} {tge : genv} {ce : composite_env}
    (hce : tge.genv_cenv = sge.genv_cenv)
    (hsym : ∀ id, Globalenvs.Genv.find_symbol tge.genv_genv id = Globalenvs.Genv.find_symbol sge.genv_genv id)
    {e : Csem.env} {m : Mem.mem} {le : temp_env} {rl : Csyntax.exprlist}
    {sl : List Clight.statement} {al : List Clight.expr} {tmps : List AST.ident}
    (htr : tr_exprlist ce le rl sl al tmps)
    {tyl : List type} {vl : List val} (heval : eval_simple_list sge e m rl tyl vl) :
    sl = [] ∧ Clight.eval_exprlist tge e le m al tyl vl := by
  induction heval generalizing sl al tmps with
  | esrl_nil =>
      cases htr
      exact ⟨rfl, .eval_Enil⟩
  | esrl_cons r rl ty tyl v vl vhead hr hcast hlist ih =>
      cases htr with
      | tr_cons _ _ sl1 a1 tmps1 sl2 al2 tmps2 _ htr1 htr2 hd _ _ =>
          rcases trSimpleRvalue hce hsym hr htr1 with ⟨hsl1, hty, he1⟩
          rcases ih htr2 with ⟨hsl2, hel⟩
          subst sl1
          subst sl2
          refine ⟨rfl, .eval_Econs a1 al2 ty tyl vhead v vl he1 ?_ hel⟩
          simpa [hty] using hcast

-- Lean: private helpers of `eval_simpl_expr_sound`, `step_makeif`, `step_make_set`,
-- `step_make_assign` (semantics of smart constructors).

-- Lean: a successful cast has a result independent of the memory used to validate
-- pointer-to-boolean casts (Cop.v does not state it; formerly `lean/support/CopFacts`).
private theorem semCast_deterministic {v : val} {ty ty' : type} {m₁ m₂ : Mem.mem}
    {v₁ v₂ : val}
    (h₁ : sem_cast v ty ty' m₁ = some v₁)
    (h₂ : sem_cast v ty ty' m₂ = some v₂) :
    v₁ = v₂ := by
  unfold sem_cast at h₁ h₂
  generalize classify_cast ty ty' = c at h₁ h₂
  cases c <;> cases v <;> simp only [reduceCtorEq] at h₁ h₂ <;>
    (repeat' split at h₁) <;> (repeat' split at h₂) <;>
    simp only [reduceCtorEq, Option.some.injEq] at h₁ h₂ <;> (try subst h₁) <;> (try subst h₂) <;>
    simp_all

private theorem evalSimplExprSound {ge : genv} {e : env} {le : temp_env} {m : Mem.mem}
    {a : Clight.expr} {v : val} (h : Clight.eval_expr ge e le m a v) :
    match eval_simpl_expr a with
    | some v' => v' = v
    | none => True := by
  induction h using Clight.eval_expr.rec (motive_2 := fun _ _ _ _ _ => True) with
  | eval_Econst_int | eval_Econst_float | eval_Econst_single | eval_Econst_long =>
      simp [eval_simpl_expr]
  | eval_Etempvar | eval_Eaddrof | eval_Eunop | eval_Ebinop | eval_Esizeof
  | eval_Ealignof => simp [eval_simpl_expr]
  | eval_Ecast a ty v1 v ha hcast ih =>
      simp only [eval_simpl_expr]
      cases hs : eval_simpl_expr a with
      | none => simp
      | some vs =>
          have hvs : vs = v1 := by simpa [hs] using ih
          subst vs
          change match sem_cast v1 a.typeof ty Mem.empty with
            | some v' => v' = v
            | none => True
          cases hc : sem_cast v1 a.typeof ty Mem.empty with
          | none => trivial
          | some v' =>
              exact semCast_deterministic hc hcast
  | eval_Elvalue a loc ofs bf v hl hd =>
      cases hl <;> simp [eval_simpl_expr]
  | eval_Evar_local | eval_Evar_global | eval_Ederef | eval_Efield_struct
  | eval_Efield_union => trivial

/- Lean: `SimplExprproof.static_bool_val_sound`: evaluation in empty memory can
only succeed through a memory-independent branch. -/
private theorem staticBoolValSound {v : val} {ty : type} {m : Mem.mem} {b : Bool}
    (h : bool_val v ty Mem.empty = some b) : bool_val v ty m = some b := by
  cases hc : classify_bool ty <;> cases v <;>
    simp_all [bool_val, Archi.ptr64, Mem.empty, Mem.weak_valid_pointer,
      Mem.valid_pointer, Mem.permb, PMap.get, PMap.init, PTree.empty, PTree.get,
      Option.getD, permOrder']

-- Lean: the closure lemmas of common/Smallstep.lean in the shape used by the proofs below
-- (implicit arguments, the trace computed as a concatenation), for Clight's `step1`.
section CLOSURE_HELPERS
variable {S : ExtSpec} {ge : genv}

private theorem star_one' {s1 s2 : Clight.state} {t : Events.trace} (h : step1 ge S s1 t s2) :
    star (fun g => step1 g S) ge s1 t s2 := star_one _ _ _ _ h
private theorem star_two' {s1 s2 s3 : Clight.state} {t1 t2 : Events.trace}
    (h1 : step1 ge S s1 t1 s2) (h2 : step1 ge S s2 t2 s3) : star (fun g => step1 g S) ge s1 (t1 ++ t2) s3 :=
  star_two _ _ _ _ _ _ _ h1 h2 rfl
private theorem star_step' {s1 s2 s3 : Clight.state} {t1 t2 : Events.trace}
    (h1 : step1 ge S s1 t1 s2) (h2 : star (fun g => step1 g S) ge s2 t2 s3) : star (fun g => step1 g S) ge s1 (t1 ++ t2) s3 :=
  star_step h1 h2 rfl
private theorem star_right' {s1 s2 s3 : Clight.state} {t1 t2 : Events.trace}
    (h1 : star (fun g => step1 g S) ge s1 t1 s2) (h2 : step1 ge S s2 t2 s3) : star (fun g => step1 g S) ge s1 (t1 ++ t2) s3 :=
  star_right _ _ _ _ _ _ _ h1 h2 rfl
private theorem plus_one' {s1 s2 : Clight.state} {t : Events.trace} (h : step1 ge S s1 t s2) :
    plus (fun g => step1 g S) ge s1 t s2 := plus_one _ _ _ _ h
private theorem plus_left_app {s1 s2 s3 : Clight.state} {t1 t2 : Events.trace}
    (h1 : step1 ge S s1 t1 s2) (h2 : star (fun g => step1 g S) ge s2 t2 s3) : plus (fun g => step1 g S) ge s1 (t1 ++ t2) s3 :=
  plus_left h1 h2 rfl
private theorem plus_two' {s1 s2 s3 : Clight.state} {t1 t2 : Events.trace}
    (h1 : step1 ge S s1 t1 s2) (h2 : step1 ge S s2 t2 s3) : plus (fun g => step1 g S) ge s1 (t1 ++ t2) s3 :=
  plus_two _ _ _ _ _ _ _ h1 h2 rfl
private theorem plus_four' {s1 s2 s3 s4 s5 : Clight.state} {t1 t2 t3 t4 : Events.trace}
    (h1 : step1 ge S s1 t1 s2) (h2 : step1 ge S s2 t2 s3) (h3 : step1 ge S s3 t3 s4)
    (h4 : step1 ge S s4 t4 s5) : plus (fun g => step1 g S) ge s1 (t1 ++ t2 ++ t3 ++ t4) s5 := by
  exact plus_four _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 (by simp [List.append_assoc])
private theorem plus_star_trans' {s1 s2 s3 : Clight.state} {t1 t2 : Events.trace}
    (h1 : plus (fun g => step1 g S) ge s1 t1 s2) (h2 : star (fun g => step1 g S) ge s2 t2 s3) : plus (fun g => step1 g S) ge s1 (t1 ++ t2) s3 :=
  plus_star_trans _ _ _ _ _ _ _ h1 h2 rfl
private theorem star_plus_trans' {s1 s2 s3 : Clight.state} {t1 t2 : Events.trace}
    (h1 : star (fun g => step1 g S) ge s1 t1 s2) (h2 : plus (fun g => step1 g S) ge s2 t2 s3) : plus (fun g => step1 g S) ge s1 (t1 ++ t2) s3 :=
  star_plus_trans _ _ _ _ _ _ _ h1 h2 rfl
private theorem star_trans' {s1 s2 s3 : Clight.state} {t1 t2 : Events.trace}
    (h1 : star (fun g => step1 g S) ge s1 t1 s2) (h2 : star (fun g => step1 g S) ge s2 t2 s3) : star (fun g => step1 g S) ge s1 (t1 ++ t2) s3 :=
  star_trans _ _ _ _ h1 _ _ _ h2 rfl

end CLOSURE_HELPERS

private theorem stepMakeif (S : ExtSpec) (ge : genv) (f : Clight.function)
    (a : Clight.expr) (s1 s2 : Clight.statement) (k : cont)
    (e : env) (le : temp_env) (m : Mem.mem) (v : val) (b : Bool)
    (heval : Clight.eval_expr ge e le m a v) (hbool : bool_val v a.typeof m = some b) :
    star (fun g => step1 g S) ge
      (.State f (makeif a s1 s2) k e le m) Events.E0
      (.State f (if b then s1 else s2) k e le m) := by
  unfold makeif
  cases hs : eval_simpl_expr a with
  | none =>
      apply star_one'
      exact .step_ifthenelse f a s1 s2 k e le m v b heval hbool
  | some vs =>
      have hvs : vs = v := by simpa [hs] using evalSimplExprSound heval
      subst vs
      cases hb : bool_val v a.typeof Mem.empty with
      | none =>
          simp only [hb]
          apply star_one'
          exact .step_ifthenelse f a s1 s2 k e le m v b heval hbool
      | some b' =>
          have hb' := staticBoolValSound (m := m) hb
          rw [hbool] at hb'
          cases hb'
          simp only [hb]
          exact .star_refl _

private theorem volatileLoad_iff_of_senv_eq {ge₁ ge₂ : Globalenvs.Senv.t} (hge : ge₁ = ge₂)
    {chunk : AST.memory_chunk} {m : Mem.mem} {b : block} {ofs : Ptrofs}
    {t : Events.trace} {v : val} :
    Events.volatile_load ge₁ chunk m b ofs t v ↔ Events.volatile_load ge₂ chunk m b ofs t v := by
  subst ge₂
  rfl

private theorem volatileStore_iff_of_senv_eq {ge₁ ge₂ : Globalenvs.Senv.t} (hge : ge₁ = ge₂)
    {chunk : AST.memory_chunk} {m : Mem.mem} {b : block} {ofs : Ptrofs} {v : val}
    {t : Events.trace} {m' : Mem.mem} :
    Events.volatile_store ge₁ chunk m b ofs v t m' ↔
      Events.volatile_store ge₂ chunk m b ofs v t m' := by
  subst ge₂
  rfl

private theorem externalCall_iff_of_senv_eq {ge₁ ge₂ : Globalenvs.Senv.t} (hge : ge₁ = ge₂)
    {S : ExtSpec} {ef : AST.external_function} {vargs : List val} {m : Mem.mem}
    {t : Events.trace} {vres : val} {m' : Mem.mem} :
    Events.external_call S ef ge₁ vargs m t vres m' ↔
      Events.external_call S ef ge₂ vargs m t vres m' := by
  subst ge₂
  rfl



private theorem stepMakeSet (S : ExtSpec) {sge : Csem.genv} {tge : genv}
    (hsenv : (tge : Globalenvs.Senv.t) = (sge : Globalenvs.Senv.t))
    (id : AST.ident) (a : Clight.expr) (ty : type) (m : Mem.mem) (b : block)
    (ofs : Ptrofs) (bf : bitfield) (t : Events.trace) (v : val) (e : env)
    (le : temp_env) (f : Clight.function) (k : cont)
    (hderef : Csem.deref_loc sge ty m b ofs bf t v)
    (hlval : eval_lvalue tge e le m a b ofs bf) (htype : a.typeof = ty) :
    step1 tge S
      (.State f (make_set bf id a) k e le m) t
      (.State f .Sskip k e (le.set id v) m) := by
  have hd := derefLocTranslated hderef
  rw [← htype] at hd
  generalize hc : chunk_for_volatile_type a.typeof bf = ochunk at hd
  cases ochunk with
  | none =>
      rcases hd with ⟨rfl, hd⟩
      unfold make_set
      rw [hc]
      exact .step_set f id a k e le m v (.eval_Elvalue a b ofs bf v hlval hd)
  | some chunk =>
      rcases hd with ⟨rfl, hvload⟩
      unfold make_set
      rw [hc]
      apply step.step_builtin
      · let typtr := Tpointer a.typeof noattr
        refine eval_exprlist.eval_Econs (.Eaddrof a typtr) [] typtr []
          (.Vptr b ofs) (.Vptr b ofs) [] ?_ ?_ .eval_Enil
        · exact .eval_Eaddrof a typtr b ofs hlval
        · rfl
      · apply Events.volatile_load_sem.volatile_load_sem_intro
        exact (volatileLoad_iff_of_senv_eq hsenv.symm).mp hvload

private theorem stepMakeAssign (S : ExtSpec) {sge : Csem.genv} {tge : genv}
    (hce : tge.genv_cenv = sge.genv_cenv)
    (hsenv : (tge : Globalenvs.Senv.t) = (sge : Globalenvs.Senv.t))
    (a1 a2 : Clight.expr) (ty : type) (m : Mem.mem) (b : block) (ofs : Ptrofs)
    (bf : bitfield) (t : Events.trace) (v : val) (m' : Mem.mem) (v' v2 : val)
    (e : env) (le : temp_env) (f : Clight.function) (k : cont)
    (hassign : Csem.assign_loc sge ty m b ofs bf v t m' v')
    (hlval : eval_lvalue tge e le m a1 b ofs bf)
    (heval : Clight.eval_expr tge e le m a2 v2)
    (hcast : sem_cast v2 a2.typeof ty m = some v)
    (htype : a1.typeof = ty) :
    step1 tge S
      (.State f (make_assign bf a1 a2) k e le m) t
      (.State f .Sskip k e le m') := by
  have ha := assignLocTranslated (tge := tge) hce hassign
  rw [← htype] at ha
  generalize hc : chunk_for_volatile_type a1.typeof bf = ochunk at ha
  cases ochunk with
  | none =>
      rcases ha with ⟨rfl, ha⟩
      unfold make_assign
      rw [hc]
      exact .step_assign f a1 a2 k e le m b ofs bf v2 v m' hlval heval
        (by simpa [htype] using hcast) ha
  | some chunk =>
      rcases ha with ⟨rfl, hvstore⟩
      unfold make_assign
      rw [hc]
      apply step.step_builtin
      · let typtr := Tpointer a1.typeof noattr
        refine eval_exprlist.eval_Econs (.Eaddrof a1 typtr) [a2] typtr [a1.typeof]
          (.Vptr b ofs) (.Vptr b ofs) [v] ?_ rfl ?_
        · exact .eval_Eaddrof a1 typtr b ofs hlval
        · refine eval_exprlist.eval_Econs a2 [] a1.typeof [] v2 v [] heval ?_ .eval_Enil
          simpa [htype] using hcast
      · apply Events.volatile_store_sem.volatile_store_sem_intro
        exact (volatileStore_iff_of_senv_eq hsenv.symm).mp hvstore

-- Lean: private helpers on sequences of translated statements (`tr_expr_leftcontext_rec`,
-- `push_seq`).

/- Lean: the previous port's implicit-argument forms of `tr_expr_invariant`. -/
private theorem trExprInvariant {ce : composite_env} {le le' : temp_env}
    {dst : destination} {r : Csyntax.expr} {sl : List statement}
    {a : expr} {tmps : List AST.ident}
    (h : tr_expr ce le dst r sl a tmps)
    (henv : ∀ id, id ∈ tmps → (le' ! id) = (le ! id)) :
    tr_expr ce le' dst r sl a tmps :=
  tr_expr_invariant ce le dst r sl a tmps h le' henv

private theorem trExprlistInvariant {ce : composite_env} {le le' : temp_env}
    {rl : Csyntax.exprlist} {sl : List statement}
    {al : List expr} {tmps : List AST.ident}
    (h : tr_exprlist ce le rl sl al tmps)
    (henv : ∀ id, id ∈ tmps → (le' ! id) = (le ! id)) :
    tr_exprlist ce le' rl sl al tmps :=
  tr_exprlist_invariant ce le rl sl al tmps h le' henv

private def TrExprContextResult (ce : composite_env) (le : temp_env)
    (C : Csyntax.expr → Csyntax.expr) (e : Csyntax.expr) (dst : destination)
    (sl : List Clight.statement) (a : Clight.expr) (tmps : List AST.ident) : Prop :=
  ∃ dst' sl₁ sl₂ a' tmps',
    tr_expr ce le dst' e sl₁ a' tmps' ∧
    sl = sl₁ ++ sl₂ ∧ tmps' ⊆ tmps ∧
    ∀ le' e' sl₃,
      tr_expr ce le' dst' e' sl₃ a' tmps' →
      (∀ id, id ∉ tmps' → le'.get id = le.get id) →
      e'.typeof = e.typeof →
      tr_expr ce le' dst (C e') (sl₃ ++ sl₂) a tmps

private def TrExprlistContextResult (ce : composite_env) (le : temp_env)
    (C : Csyntax.expr → Csyntax.exprlist) (e : Csyntax.expr)
    (sl : List Clight.statement) (a : List Clight.expr) (tmps : List AST.ident) : Prop :=
  ∃ dst' sl₁ sl₂ a' tmps',
    tr_expr ce le dst' e sl₁ a' tmps' ∧
    sl = sl₁ ++ sl₂ ∧ tmps' ⊆ tmps ∧
    ∀ le' e' sl₃,
      tr_expr ce le' dst' e' sl₃ a' tmps' →
      (∀ id, id ∉ tmps' → le'.get id = le.get id) →
      e'.typeof = e.typeof →
      tr_exprlist ce le' (C e') (sl₃ ++ sl₂) a tmps

private theorem agreeRight {le le' : temp_env}
    {inner outer other : List AST.ident}
    (henv : ∀ id, id ∉ inner → le'.get id = le.get id)
    (hincl : inner ⊆ outer) (hdis : list_disjoint outer other) :
    ∀ id, id ∈ other → le'.get id = le.get id := by
  intro id hid
  apply henv id
  intro hi
  exact hdis id id (hincl hi) hid rfl

private theorem agreeLeft {le le' : temp_env}
    {inner outer other : List AST.ident}
    (henv : ∀ id, id ∉ inner → le'.get id = le.get id)
    (hincl : inner ⊆ other) (hdis : list_disjoint outer other) :
    ∀ id, id ∈ outer → le'.get id = le.get id := by
  intro id hid
  apply henv id
  intro hi
  exact hdis id id hid (hincl hi) rfl

set_option maxHeartbeats 1000000 in
private theorem trExprLeftcontextRec {ce : composite_env} {kfrom kto : Csem.kind}
    {C : Csyntax.expr → Csyntax.expr} (hC : leftcontext kfrom kto C) :
    ∀ {le e dst sl a tmps}, tr_expr ce le dst (C e) sl a tmps →
      TrExprContextResult ce le C e dst sl a tmps := by
  induction hC using leftcontext.rec
    (motive_2 := fun C _ => ∀ {le e sl a tmps},
      tr_exprlist ce le (C e) sl a tmps →
      TrExprlistContextResult ce le C e sl a tmps)
  case lctx_top =>
    intro le e dst sl a tmps h
    exact ⟨dst, sl, [], a, tmps, h, by simp, fun _ hx => hx,
      fun _ _ _ h' _ _ => by simpa using h'⟩
  case lctx_deref C ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_deref sl1 a1 hinner =>
      rcases ih hinner with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      refine ⟨d, p, q ++ final dst (Ederef' a1 ty), b, u, hb, ?_,
        fun x hx => hu hx, ?_⟩
      · simp [hs, List.append_assoc]
      · intro le' e' sl' he henv hty
        simpa [List.append_assoc] using
          tr_expr.tr_deref le' dst (C e') ty (sl' ++ q) a1 tmps
            (hp le' e' sl' he henv hty)
  case lctx_field C f ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_field =>
      specialize ih (by assumption)
      rcases ih with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      simp [TrExprContextResult] at ⊢
      grind [tr_expr.tr_field, List.append_assoc]
  case lctx_rvalof C ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_valof sl1 a1 tmps1 sl2 tmps2 hdis hinner hrval hi1 hi2 =>
      rcases ih hinner with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      refine ⟨d, p, q ++ sl2 ++ final dst a, b, u, hb, ?_,
        fun x hx => hi1 (hu hx), ?_⟩
      · simp [hs, List.append_assoc]
      · intro le' e' sl' he henv hty
        have hc : (C e').typeof = (C e).typeof := typeofContext hC hty
        have hrval' : tr_rvalof ce (C e').typeof a1 sl2 a tmps2 := by
          simpa [hc] using hrval
        simpa [List.append_assoc] using
          tr_expr.tr_valof le' dst (C e') ty tmps (sl' ++ q) a1 tmps1 sl2 a tmps2
            (hp le' e' sl' he henv hty) hrval' hdis hi1 hi2
  case lctx_addrof C ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_addrof =>
      specialize ih (by assumption)
      rcases ih with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      simp [TrExprContextResult] at ⊢
      grind [tr_expr.tr_addrof, List.append_assoc]
  case lctx_unop C op ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_unop =>
      specialize ih (by assumption)
      rcases ih with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      simp [TrExprContextResult] at ⊢
      grind [tr_expr.tr_unop, List.append_assoc]
  case lctx_binop_left C op e2 ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_binop sl1 a1 tmps1 sl2 a2 tmps2 hdis hleft hright hi1 hi2 =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      refine ⟨d, p, q ++ sl2 ++ final dst (.Ebinop op a1 a2 ty), b, u, hb,
        by simp [hs, List.append_assoc], fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hright' := trExprInvariant hright (agreeRight henv hu hdis)
      simpa [List.append_assoc] using
        tr_expr.tr_binop le' dst op (C e') e2 ty (sl' ++ q) a1 tmps1 sl2 a2 tmps2 tmps
          (hp le' e' sl' he henv hty) hright' hdis hi1 hi2
  case lctx_binop_right C op e1 ty hsimple hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_binop sl1 a1 tmps1 sl2 a2 tmps2 hdis hleft hright hi1 hi2 =>
      have hnil : sl1 = [] := trSimpleExprNil hleft (Or.inl rfl) hsimple
      subst sl1
      rcases ih hright with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      refine ⟨d, p, q ++ final dst (.Ebinop op a1 a2 ty), b, u, hb,
        by simp [hs, List.append_assoc], fun x hx => hi2 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hleft' := trExprInvariant hleft (agreeLeft henv hu hdis)
      simpa [List.append_assoc] using
        tr_expr.tr_binop le' dst op e1 (C e') ty [] a1 tmps1 (sl' ++ q) a2 tmps2 tmps
          hleft' (hp le' e' sl' he henv hty) hdis hi1 hi2
  case lctx_cast C ty hC ih =>
    intro le e dst sl a tmps h
    cases h <;>
      specialize ih (by assumption) <;>
      rcases ih with ⟨d, p, q, b, u, hb, hs, hu, hp⟩ <;>
      simp [TrExprContextResult] at ⊢ <;>
      grind [tr_expr.tr_cast_effects, tr_expr.tr_cast_val, List.append_assoc]
  case lctx_seqand C r2 ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_seqand_val sl1 a1 tmps1 t sl2 a2 tmps2 hdis hleft hright hi1 hi2 ht =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := [makeif a1 (makeseq sl2) (.Sset t (.Econst_int 0 ty))]
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hright' := trExprInvariant hright (agreeRight henv hu hdis)
      simpa [tail, List.append_assoc] using
        tr_expr.tr_seqand_val le' (C e') r2 ty (sl' ++ q) a1 tmps1 t sl2 a2 tmps2 tmps
          (hp le' e' sl' he henv hty) hright' hdis hi1 hi2 ht
    case tr_seqand_effects sl1 a1 tmps1 sl2 a2 tmps2 hdis hleft hright hi1 hi2 =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := [makeif a1 (makeseq sl2) .Sskip]
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hright' := trExprInvariant hright (agreeRight henv hu hdis)
      simpa [tail, List.append_assoc] using
        tr_expr.tr_seqand_effects le' (C e') r2 ty (sl' ++ q) a1 tmps1 sl2 a2 tmps2 a tmps
          (hp le' e' sl' he henv hty) hright' hdis hi1 hi2
    case tr_seqand_set sd sl1 a1 tmps1 t sl2 a2 tmps2 hdis hleft hright hi1 hi2 ht =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := [makeif a1 (makeseq sl2) (makeseq (do_set sd (.Econst_int 0 ty)))]
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hright' := trExprInvariant hright (agreeRight henv hu hdis)
      simpa [tail, List.append_assoc] using
        tr_expr.tr_seqand_set le' sd (C e') r2 ty (sl' ++ q) a1 tmps1 t sl2 a2 tmps2 a tmps
          (hp le' e' sl' he henv hty) hright' hdis hi1 hi2 ht
  case lctx_seqor C r2 ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_seqor_val sl1 a1 tmps1 t sl2 a2 tmps2 hdis hleft hright hi1 hi2 ht =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := [makeif a1 (.Sset t (.Econst_int 1 ty)) (makeseq sl2)]
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hright' := trExprInvariant hright (agreeRight henv hu hdis)
      simpa [tail, List.append_assoc] using
        tr_expr.tr_seqor_val le' (C e') r2 ty (sl' ++ q) a1 tmps1 t sl2 a2 tmps2 tmps
          (hp le' e' sl' he henv hty) hright' hdis hi1 hi2 ht
    case tr_seqor_effects sl1 a1 tmps1 sl2 a2 tmps2 hdis hleft hright hi1 hi2 =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := [makeif a1 .Sskip (makeseq sl2)]
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hright' := trExprInvariant hright (agreeRight henv hu hdis)
      simpa [tail, List.append_assoc] using
        tr_expr.tr_seqor_effects le' (C e') r2 ty (sl' ++ q) a1 tmps1 sl2 a2 tmps2 a tmps
          (hp le' e' sl' he henv hty) hright' hdis hi1 hi2
    case tr_seqor_set sd sl1 a1 tmps1 t sl2 a2 tmps2 hdis hleft hright hi1 hi2 ht =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := [makeif a1 (makeseq (do_set sd (.Econst_int 1 ty))) (makeseq sl2)]
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hright' := trExprInvariant hright (agreeRight henv hu hdis)
      simpa [tail, List.append_assoc] using
        tr_expr.tr_seqor_set le' sd (C e') r2 ty (sl' ++ q) a1 tmps1 t sl2 a2 tmps2 a tmps
          (hp le' e' sl' he henv hty) hright' hdis hi1 hi2 ht
  case lctx_condition C r2 r3 ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_condition_val sl1 a1 tmps1 sl2 a2 tmps2 sl3 a3 tmps3 t
        hd12 hd13 hleft hr2 hr3 hi1 hi2 hi3 ht =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := [makeif a1 (makeseq sl2) (makeseq sl3)]
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hr2' := trExprInvariant hr2 (agreeRight henv hu hd12)
      have hr3' := trExprInvariant hr3 (agreeRight henv hu hd13)
      simpa [tail, List.append_assoc] using
        tr_expr.tr_condition_val le' (C e') r2 r3 ty (sl' ++ q) a1 tmps1
          sl2 a2 tmps2 sl3 a3 tmps3 t tmps (hp le' e' sl' he henv hty)
          hr2' hr3' hd12 hd13 hi1 hi2 hi3 ht
    case tr_condition_effects sl1 a1 tmps1 sl2 a2 tmps2 sl3 a3 tmps3
        hd12 hd13 hleft hr2 hr3 hi1 hi2 hi3 =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := [makeif a1 (makeseq sl2) (makeseq sl3)]
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hr2' := trExprInvariant hr2 (agreeRight henv hu hd12)
      have hr3' := trExprInvariant hr3 (agreeRight henv hu hd13)
      simpa [tail, List.append_assoc] using
        tr_expr.tr_condition_effects le' (C e') r2 r3 ty (sl' ++ q) a1 tmps1
          sl2 a2 tmps2 sl3 a3 tmps3 a tmps (hp le' e' sl' he henv hty)
          hr2' hr3' hd12 hd13 hi1 hi2 hi3
    case tr_condition_set sd t sl1 a1 tmps1 sl2 a2 tmps2 sl3 a3 tmps3
        hd12 hd13 hleft hr2 hr3 hi1 hi2 hi3 ht =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := [makeif a1 (makeseq sl2) (makeseq sl3)]
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hr2' := trExprInvariant hr2 (agreeRight henv hu hd12)
      have hr3' := trExprInvariant hr3 (agreeRight henv hu hd13)
      simpa [tail, List.append_assoc] using
        tr_expr.tr_condition_set le' sd t (C e') r2 r3 ty (sl' ++ q) a1 tmps1
          sl2 a2 tmps2 sl3 a3 tmps3 a tmps (hp le' e' sl' he henv hty)
          hr2' hr3' hd12 hd13 hi1 hi2 hi3 ht
  case lctx_assign_left C e2 ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_assign_effects sl1 a1 tmps1 sl2 a2 tmps2 bf hdis hbf hleft hright hi1 hi2 =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      refine ⟨d, p, q ++ sl2 ++ [make_assign bf a1 a2], b, u, hb,
        by simp [hs, List.append_assoc], fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hright' := trExprInvariant hright (agreeRight henv hu hdis)
      simpa [List.append_assoc] using
        tr_expr.tr_assign_effects le' (C e') e2 ty (sl' ++ q) a1 tmps1 sl2 a2 tmps2 bf a tmps
          (hp le' e' sl' he henv hty) hright' hdis hi1 hi2 hbf
    case tr_assign_val sl1 a1 tmps1 sl2 a2 tmps2 t ty1 ty2 bf
        hdis hnot1 hnot2 hbf hleft hty1 hright hty2 hi1 hi2 ht =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := sl2 ++ [.Sset t (.Ecast a2 ty1),
        make_assign bf a1 (.Etempvar t ty1)] ++
        final dst (make_assign_value bf (.Etempvar t ty1))
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hright' := trExprInvariant hright (agreeRight henv hu hdis)
      have hty1' : ty1 = (C e').typeof := by
        rw [hty1, typeofContext hC hty]
      simpa [tail, List.append_assoc] using
        tr_expr.tr_assign_val le' dst (C e') e2 ty (sl' ++ q) a1 tmps1 sl2 a2 tmps2
          t tmps ty1 ty2 bf (hp le' e' sl' he henv hty) hright' hi1 hi2 hdis
          ht hnot1 hnot2 hty1' hty2 hbf
  case lctx_assign_right C e1 ty hsimple hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_assign_effects sl1 a1 tmps1 sl2 a2 tmps2 bf hdis hbf hleft hright hi1 hi2 =>
      have hnil : sl1 = [] := trSimpleExprNil hleft (Or.inl rfl) hsimple
      subst sl1
      rcases ih hright with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      refine ⟨d, p, q ++ [make_assign bf a1 a2], b, u, hb,
        by simp [hs, List.append_assoc], fun x hx => hi2 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hleft' := trExprInvariant hleft (agreeLeft henv hu hdis)
      simpa [List.append_assoc] using
        tr_expr.tr_assign_effects le' e1 (C e') ty [] a1 tmps1 (sl' ++ q) a2 tmps2 bf a tmps
          hleft' (hp le' e' sl' he henv hty) hdis hi1 hi2 hbf
    case tr_assign_val sl1 a1 tmps1 sl2 a2 tmps2 t ty1 ty2 bf
        hdis hnot1 hnot2 hbf hleft hty1 hright hty2 hi1 hi2 ht =>
      have hnil : sl1 = [] := trSimpleExprNil hleft (Or.inl rfl) hsimple
      subst sl1
      rcases ih hright with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := [.Sset t (.Ecast a2 ty1), make_assign bf a1 (.Etempvar t ty1)] ++
        final dst (make_assign_value bf (.Etempvar t ty1))
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi2 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hleft' := trExprInvariant hleft (agreeLeft henv hu hdis)
      have hty2' : ty2 = (C e').typeof := by
        rw [hty2, typeofContext hC hty]
      simpa [tail, List.append_assoc] using
        tr_expr.tr_assign_val le' dst e1 (C e') ty [] a1 tmps1 (sl' ++ q) a2 tmps2
          t tmps ty1 ty2 bf hleft' (hp le' e' sl' he henv hty) hi1 hi2 hdis
          ht hnot1 hnot2 hty1 hty2' hbf
  case lctx_assignop_left C op e2 tyres ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_assignop_effects ty1 sl1 a1 tmps1 sl2 a2 tmps2 bf sl3 a3 tmps3
        hrval hd12 hd13 hd23 hbf hleft hty1 hright hi1 hi2 hi3 =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := sl2 ++ sl3 ++ [make_assign bf a1 (.Ebinop op a3 a2 tyres)]
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hright' := trExprInvariant hright (agreeRight henv hu hd12)
      have hty1' : ty1 = (C e').typeof := by rw [hty1, typeofContext hC hty]
      have hrval' : tr_rvalof ce ty1 a1 sl3 a3 tmps3 := hrval
      simpa [tail, List.append_assoc] using
        tr_expr.tr_assignop_effects le' op (C e') e2 tyres ty ty1 (sl' ++ q) a1 tmps1
          sl2 a2 tmps2 bf sl3 a3 tmps3 a tmps (hp le' e' sl' he henv hty)
          hright' hty1' hrval' hd12 hd13 hd23 hi1 hi2 hi3 hbf
    case tr_assignop_val sl1 a1 tmps1 sl2 a2 tmps2 sl3 a3 tmps3 t bf ty1
        hrval hd12 hd13 hd23 hnot1 hnot2 hnot3 hbf hleft hty1 hright hi1 hi2 hi3 ht =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := sl2 ++ sl3 ++ [.Sset t (.Ecast (.Ebinop op a3 a2 tyres) ty1),
        make_assign bf a1 (.Etempvar t ty1)] ++ final dst (make_assign_value bf (.Etempvar t ty1))
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hright' := trExprInvariant hright (agreeRight henv hu hd12)
      have hty1' : ty1 = (C e').typeof := by rw [hty1, typeofContext hC hty]
      simpa [tail, List.append_assoc] using
        tr_expr.tr_assignop_val le' dst op (C e') e2 tyres ty (sl' ++ q) a1 tmps1
          sl2 a2 tmps2 sl3 a3 tmps3 t bf tmps ty1 (hp le' e' sl' he henv hty)
          hright' hrval hd12 hd13 hd23 hi1 hi2 hi3 ht hnot1 hnot2 hnot3 hty1' hbf
  case lctx_assignop_right C op e1 tyres ty hsimple hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_assignop_effects ty1 sl1 a1 tmps1 sl2 a2 tmps2 bf sl3 a3 tmps3
        hrval hd12 hd13 hd23 hbf hleft hty1 hright hi1 hi2 hi3 =>
      have hnil : sl1 = [] := trSimpleExprNil hleft (Or.inl rfl) hsimple
      subst sl1
      rcases ih hright with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := sl3 ++ [make_assign bf a1 (.Ebinop op a3 a2 tyres)]
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi2 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hleft' := trExprInvariant hleft (agreeLeft henv hu hd12)
      simpa [tail, List.append_assoc] using
        tr_expr.tr_assignop_effects le' op e1 (C e') tyres ty ty1 [] a1 tmps1
          (sl' ++ q) a2 tmps2 bf sl3 a3 tmps3 a tmps hleft'
          (hp le' e' sl' he henv hty) hty1 hrval hd12 hd13 hd23 hi1 hi2 hi3 hbf
    case tr_assignop_val sl1 a1 tmps1 sl2 a2 tmps2 sl3 a3 tmps3 t bf ty1
        hrval hd12 hd13 hd23 hnot1 hnot2 hnot3 hbf hleft hty1 hright hi1 hi2 hi3 ht =>
      have hnil : sl1 = [] := trSimpleExprNil hleft (Or.inl rfl) hsimple
      subst sl1
      rcases ih hright with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := sl3 ++ [.Sset t (.Ecast (.Ebinop op a3 a2 tyres) ty1),
        make_assign bf a1 (.Etempvar t ty1)] ++ final dst (make_assign_value bf (.Etempvar t ty1))
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi2 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hleft' := trExprInvariant hleft (agreeLeft henv hu hd12)
      simpa [tail, List.append_assoc] using
        tr_expr.tr_assignop_val le' dst op e1 (C e') tyres ty [] a1 tmps1
          (sl' ++ q) a2 tmps2 sl3 a3 tmps3 t bf tmps ty1 hleft'
          (hp le' e' sl' he henv hty) hrval hd12 hd13 hd23 hi1 hi2 hi3 ht
          hnot1 hnot2 hnot3 hty1 hbf
  case lctx_postincr C id ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_postincr_effects ty1 sl1 a1 tmps1 sl2 a2 tmps2 bf
        hrval hdis hbf hleft hty1 hi1 hi2 =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := sl2 ++ [make_assign bf a1 (transl_incrdecr id a2 ty1)]
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hty1' : ty1 = (C e').typeof := by rw [hty1, typeofContext hC hty]
      simpa [tail, List.append_assoc] using
        tr_expr.tr_postincr_effects le' id (C e') ty ty1 (sl' ++ q) a1 tmps1
          sl2 a2 tmps2 bf a tmps (hp le' e' sl' he henv hty) hrval hty1'
          hi1 hi2 hdis hbf
    case tr_postincr_val sl1 a1 tmps1 bf t ty1 hnot hbf hleft hty1 hi1 ht =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := [make_set bf t a1,
        make_assign bf a1 (transl_incrdecr id (.Etempvar t ty1) ty1)] ++
        final dst (.Etempvar t ty1)
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hty1' : ty1 = (C e').typeof := by rw [hty1, typeofContext hC hty]
      simpa [tail, List.append_assoc] using
        tr_expr.tr_postincr_val le' dst id (C e') ty (sl' ++ q) a1 tmps1 bf t ty1 tmps
          (hp le' e' sl' he henv hty) hi1 ht hnot hty1' hbf
  case lctx_call_left C el ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_call_effects sl1 a1 tmps1 sl2 al2 tmps2 hdis hleft hargs hi1 hi2 =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := sl2 ++ [.Scall none a1 al2]
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hargs' := trExprlistInvariant hargs (agreeRight henv hu hdis)
      simpa [tail, List.append_assoc] using
        tr_expr.tr_call_effects le' (C e') el ty (sl' ++ q) a1 tmps1 sl2 al2 tmps2 a tmps
          (hp le' e' sl' he henv hty) hargs' hdis hi1 hi2
    case tr_call_val sl1 a1 tmps1 sl2 al2 tmps2 t hdis hne hleft hargs ht hi1 hi2 =>
      rcases ih hleft with ⟨d, p, q, b, u, hb, hs, hu, hp⟩
      let tail := sl2 ++ [.Scall (some t) a1 al2] ++ final dst (.Etempvar t ty)
      refine ⟨d, p, q ++ tail, b, u, hb, by simp [tail, hs, List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hargs' := trExprlistInvariant hargs (agreeRight henv hu hdis)
      simpa [tail, List.append_assoc] using
        tr_expr.tr_call_val le' dst (C e') el ty (sl' ++ q) a1 tmps1 sl2 al2 tmps2 t tmps
          hne (hp le' e' sl' he henv hty) hargs' hdis ht hi1 hi2
  case lctx_call_right C e1 ty hsimple hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_call_effects sl1 a1 tmps1 sl2 al2 tmps2 hdis hfun hargs hi1 hi2 =>
      have hnil : sl1 = [] := trSimpleExprNil hfun (Or.inl rfl) hsimple
      subst sl1
      rcases ih hargs with ⟨d,p,q,b,u,hb,hs,hu,hp⟩
      refine ⟨d,p,q ++ [.Scall none a1 al2],b,u,hb,
        by simp [hs,List.append_assoc], fun x hx => hi2 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hfun' := trExprInvariant hfun (agreeLeft henv hu hdis)
      simpa [List.append_assoc] using
        tr_expr.tr_call_effects le' e1 (C e') ty [] a1 tmps1 (sl' ++ q) al2 tmps2 a tmps
          hfun' (hp le' e' sl' he henv hty) hdis hi1 hi2
    case tr_call_val sl1 a1 tmps1 sl2 al2 tmps2 t hdis hdst hfun hargs ht hi1 hi2 =>
      have hnil : sl1 = [] := trSimpleExprNil hfun (Or.inl rfl) hsimple
      subst sl1
      rcases ih hargs with ⟨d,p,q,b,u,hb,hs,hu,hp⟩
      refine ⟨d,p,q ++ [.Scall (some t) a1 al2] ++ final dst (.Etempvar t ty),
        b,u,hb, by simp [hs,List.append_assoc], fun x hx => hi2 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hfun' := trExprInvariant hfun (agreeLeft henv hu hdis)
      simpa [List.append_assoc] using
        tr_expr.tr_call_val le' dst e1 (C e') ty [] a1 tmps1 (sl' ++ q) al2 tmps2 t tmps
          hdst hfun' (hp le' e' sl' he henv hty) hdis ht hi1 hi2
  case lctx_builtin C ef tyargs ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_builtin_effects sl al tmps1 hargs hi =>
      rcases ih hargs with ⟨d,p,q,b,u,hb,hs,hu,hp⟩
      refine ⟨d,p,q ++ [.Sbuiltin none ef tyargs al],b,u,hb,
        by simp [hs,List.append_assoc], fun x hx => hi (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      simpa [List.append_assoc] using
        tr_expr.tr_builtin_effects le' ef tyargs (C e') ty (sl' ++ q) al tmps1 a tmps
          (hp le' e' sl' he henv hty) hi
    case tr_builtin_val sl al tmps1 t hdst hargs ht hi =>
      rcases ih hargs with ⟨d,p,q,b,u,hb,hs,hu,hp⟩
      refine ⟨d,p,q ++ [.Sbuiltin (some t) ef tyargs al] ++ final dst (.Etempvar t ty),
        b,u,hb, by simp [hs,List.append_assoc], fun x hx => hi (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      simpa [List.append_assoc] using
        tr_expr.tr_builtin_val le' dst ef tyargs (C e') ty (sl' ++ q) al tmps1 t tmps
          hdst (hp le' e' sl' he henv hty) ht hi
  case lctx_comma C e2 ty hC ih =>
    intro le e dst sl a tmps h
    cases h
    case tr_comma sl1 a1 tmps1 sl2 tmps2 hdis hleft hright hi1 hi2 =>
      rcases ih hleft with ⟨d,p,q,b,u,hb,hs,hu,hp⟩
      refine ⟨d,p,q ++ sl2,b,u,hb, by simp [hs,List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hright' := trExprInvariant hright (agreeRight henv hu hdis)
      simpa [List.append_assoc] using
        tr_expr.tr_comma le' dst (C e') e2 ty (sl' ++ q) a1 tmps1 sl2 a tmps2 tmps
          (hp le' e' sl' he henv hty) hright' hdis hi1 hi2
  case lctx_paren C tycast ty hC ih =>
    intro le e dst sl a tmps h
    cases h <;>
      specialize ih (by assumption) <;>
      rcases ih with ⟨d,p,q,b,u,hb,hs,hu,hp⟩ <;>
      simp [TrExprContextResult] at ⊢ <;>
      grind [tr_expr.tr_paren_val, tr_expr.tr_paren_effects, tr_expr.tr_paren_set]
  case lctx_list_head C el hC ih le e sl a tmps h =>
    cases h
    case tr_cons sl1 a1 tmps1 sl2 al2 tmps2 hdis hhead htail hi1 hi2 =>
      rcases ih hhead with ⟨d,p,q,b,u,hb,hs,hu,hp⟩
      refine ⟨d,p,q ++ sl2,b,u,hb, by simp [hs,List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have htail' := trExprlistInvariant htail (agreeRight henv hu hdis)
      simpa [List.append_assoc] using
        tr_exprlist.tr_cons le' (C e') el (sl' ++ q) a1 tmps1 sl2 al2 tmps2 tmps
          (hp le' e' sl' he henv hty) htail' hdis hi1 hi2
  case lctx_list_tail C e1 hsimple hC ih le e sl a tmps h =>
    cases h
    case tr_cons sl1 a1 tmps1 sl2 al2 tmps2 hdis hhead htail hi1 hi2 =>
      have hnil : sl1 = [] := trSimpleExprNil hhead (Or.inl rfl) hsimple
      subst sl1
      rcases ih htail with ⟨d,p,q,b,u,hb,hs,hu,hp⟩
      refine ⟨d,p,q,b,u,hb, by simpa using hs,
        fun x hx => hi2 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hhead' := trExprInvariant hhead (agreeLeft henv hu hdis)
      simpa [List.append_assoc] using
        tr_exprlist.tr_cons le' e1 (C e') [] a1 tmps1 (sl' ++ q) al2 tmps2 tmps
          hhead' (hp le' e' sl' he henv hty) hdis hi1 hi2
  all_goals
    intros <;>
    first | cases ‹tr_expr _ _ _ _ _ _ _› | cases ‹tr_exprlist _ _ _ _ _ _› <;>
    simp_all [TrExprContextResult, TrExprlistContextResult, Included,
      list_disjoint, List.append_assoc] <;>
    try grind

private theorem trExprLeftcontext {ce : composite_env} {C : Csyntax.expr → Csyntax.expr}
    {le : temp_env} {r : Csyntax.expr} {dst : destination}
    {sl : List Clight.statement} {a : Clight.expr} {tmps : List AST.ident}
    (hC : leftcontext .RV .RV C)
    (h : tr_expr ce le dst (C r) sl a tmps) :
    TrExprContextResult ce le C r dst sl a tmps :=
  trExprLeftcontextRec hC h

private theorem trTopLeftcontext {ce : composite_env} {ge : genv}
    {env : env} {le : temp_env} {m : Mem.mem}
    {dst : destination} {rtop : Csyntax.expr} {sl : List Clight.statement}
    {a : Clight.expr} {tmps : List AST.ident}
    (h : tr_top ce ge env le m dst rtop sl a tmps)
    {r : Csyntax.expr} {C : Csyntax.expr → Csyntax.expr} (hr : rtop = C r)
    (hC : leftcontext .RV .RV C) :
    ∃ dst' sl₁ sl₂ a' tmps',
      tr_top ce ge env le m dst' r sl₁ a' tmps' ∧
      sl = sl₁ ++ sl₂ ∧ tmps' ⊆ tmps ∧
      ∀ le' m' r' sl₃,
        tr_expr ce le' dst' r' sl₃ a' tmps' →
        (∀ id, id ∉ tmps' → le'.get id = le.get id) →
        r'.typeof = r.typeof →
        tr_top ce ge env le' m' dst (C r') (sl₃ ++ sl₂) a tmps := by
  cases h
  case tr_top_val_val v ty htype heval =>
    cases hC <;> simp at hr
    case lctx_top =>
      rw [← hr]
      refine ⟨.For_val, [], [], a, tmps, ?_, by simp, fun _ hx => hx, ?_⟩
      · exact tr_top.tr_top_val_val v ty a tmps htype heval
      · intro le' m' r' sl₃ htr _ _
        simpa using tr_top.tr_top_base .For_val r' sl₃ a tmps htr
  case tr_top_base hbase =>
    rw [hr] at hbase
    rcases trExprLeftcontext hC hbase with
      ⟨d, p, q, b, u, hb, hs, hu, hp⟩
    exact ⟨d, p, q, b, u, tr_top.tr_top_base d r p b u hb, hs, hu,
      fun le' m' r' sl₃ he henv hty =>
        tr_top.tr_top_base dst (C r') (sl₃ ++ q) a tmps (hp le' r' sl₃ he henv hty)⟩




/- Lean: the list-wise half of `trExprLeftcontextRec` (Rocq proves both by one mutual
induction, `tr_expr_leftcontext_rec`). -/
private theorem trExprlistLeftcontextRec {ce : composite_env} {kfrom : Csem.kind}
    {C : Csyntax.expr → Csyntax.exprlist} (hC : leftcontextlist kfrom C) :
    ∀ {le e sl a tmps}, tr_exprlist ce le (C e) sl a tmps →
      TrExprlistContextResult ce le C e sl a tmps := by
  induction hC using leftcontextlist.rec (motive_1 := fun _ _ _ => True)
  case lctx_list_head C el hC _ =>
    intro le e sl a tmps h
    cases h
    case tr_cons sl1 a1 tmps1 sl2 al2 tmps2 hdis hhead htail hi1 hi2 =>
      rcases trExprLeftcontextRec hC hhead with ⟨d,p,q,b,u,hb,hs,hu,hp⟩
      refine ⟨d,p,q ++ sl2,b,u,hb, by simp [hs,List.append_assoc],
        fun x hx => hi1 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have htail' := trExprlistInvariant htail (agreeRight henv hu hdis)
      simpa [List.append_assoc] using
        tr_exprlist.tr_cons le' (C e') el (sl' ++ q) a1 tmps1 sl2 al2 tmps2 tmps
          (hp le' e' sl' he henv hty) htail' hdis hi1 hi2
  case lctx_list_tail C e1 hsimple hC ih =>
    intro le e sl a tmps h
    cases h
    case tr_cons sl1 a1 tmps1 sl2 al2 tmps2 hdis hhead htail hi1 hi2 =>
      have hnil : sl1 = [] := trSimpleExprNil hhead (Or.inl rfl) hsimple
      subst sl1
      rcases ih htail with ⟨d,p,q,b,u,hb,hs,hu,hp⟩
      refine ⟨d,p,q,b,u,hb, by simpa using hs,
        fun x hx => hi2 (hu hx), ?_⟩
      intro le' e' sl' he henv hty
      have hhead' := trExprInvariant hhead (agreeLeft henv hu hdis)
      simpa [List.append_assoc] using
        tr_exprlist.tr_cons le' e1 (C e') [] a1 tmps1 (sl' ++ q) al2 tmps2 tmps
          hhead' (hp le' e' sl' he henv hty) hdis hi1 hi2
  all_goals trivial

/- Lean: in the statements below, Rocq's section-local `ge`, `tge` and `ce` are written
`Csem.globalenv prog`, `Clight.globalenv tprog` and `cunit.prog_comp_env`. -/

/-! Translation of simple expressions. -/

theorem tr_simple_nil :
  (∀ le dst r sl a tmps, tr_expr cunit.prog_comp_env le dst r sl a tmps →
   dst = For_val ∨ dst = For_effects → simple r = true → sl = [])
  ∧ (∀ le rl sl al tmps, tr_exprlist cunit.prog_comp_env le rl sl al tmps →
   simplelist rl = true → sl = []) :=
  ⟨fun _ _ _ _ _ _ h h1 h2 => trSimpleExprNil h h1 h2,
   fun _ _ _ _ _ h h1 => trSimpleExprlistNil h h1⟩

theorem tr_simple_expr_nil :
  ∀ le dst r sl a tmps, tr_expr cunit.prog_comp_env le dst r sl a tmps →
  dst = For_val ∨ dst = For_effects → simple r = true → sl = [] :=
  (tr_simple_nil (cunit := cunit)).1

theorem tr_simple_exprlist_nil :
  ∀ le rl sl al tmps, tr_exprlist cunit.prog_comp_env le rl sl al tmps →
  simplelist rl = true → sl = [] :=
  (tr_simple_nil (cunit := cunit)).2

/-! Translation of `deref_loc` and `assign_loc` operations. -/

include TRANSL in
theorem deref_loc_translated :
  ∀ ty m b ofs bf t v,
  Csem.deref_loc (Csem.globalenv prog) ty m b ofs bf t v →
  match chunk_for_volatile_type ty bf with
  | none => t = Events.E0 ∧ Clight.deref_loc ty m b ofs bf v
  | some chunk => bf = Full ∧
      Events.volatile_load (Globalenvs.Genv.to_senv (Clight.globalenv tprog).genv_genv) chunk m b ofs t v := by
  intro ty m b ofs bf t v h
  have := derefLocTranslated h
  rw [← senv_preserved_eq TRANSL]
  exact this

include TRANSL in
theorem assign_loc_translated :
  ∀ ty m b ofs bf v t m' v',
  Csem.assign_loc (Csem.globalenv prog) ty m b ofs bf v t m' v' →
  match chunk_for_volatile_type ty bf with
  | none => t = Events.E0 ∧ Clight.assign_loc (Clight.globalenv tprog).genv_cenv ty m b ofs bf v m'
  | some chunk => bf = Full ∧
      Events.volatile_store (Globalenvs.Genv.to_senv (Clight.globalenv tprog).genv_genv) chunk m b ofs v t m' := by
  intro ty m b ofs bf v t m' v' h
  have := assignLocTranslated (comp_env_preserved TRANSL) h
  rw [← senv_preserved_eq TRANSL]
  exact this

/-! Bitfield accesses -/

include TRANSL LINKORDER in
theorem is_bitfield_access_sound : ∀ e le m a b ofs bf bf',
  eval_lvalue (Clight.globalenv tprog) e le m a b ofs bf →
  tr_is_bitfield_access cunit.prog_comp_env a bf' →
  bf' = bf := by
  intro e le m a b ofs bf bf' h1 h2
  exact isBitfieldAccessSound (ceIncl_of_linkorder TRANSL LINKORDER) (ceCons cunit) h1 h2

theorem make_assign_value_sound :
  ∀ ty m b ofs bf v t m' v',
  Csem.assign_loc (Csem.globalenv prog) ty m b ofs bf v t m' v' →
  ∀ tge e le m'' r,
  typeof r = ty →
  eval_expr tge e le m'' r v →
  eval_expr tge e le m'' (make_assign_value bf r) v' :=
  fun _ _ _ _ _ _ _ _ _ h _ _ _ _ _ h1 h2 => makeAssignValueSound h h1 h2

theorem typeof_make_assign_value : ∀ bf r,
  typeof (make_assign_value bf r) = typeof r :=
  fun bf r => typeofMakeAssignValue bf r

/-! Evaluation of simple expressions and of their translation -/

include TRANSL in
theorem tr_simple :
 ∀ e m,
 (∀ r v,
  eval_simple_rvalue (Csem.globalenv prog) e m r v →
  ∀ le dst sl a tmps,
  tr_expr cunit.prog_comp_env le dst r sl a tmps →
  match dst with
  | For_val => sl = [] ∧ Csyntax.typeof r = typeof a ∧
      eval_expr (Clight.globalenv tprog) e le m a v
  | For_effects => sl = []
  | For_set sd =>
      ∃ b, sl = do_set sd b
             ∧ Csyntax.typeof r = typeof b
             ∧ eval_expr (Clight.globalenv tprog) e le m b v)
 ∧
 (∀ l b ofs bf,
  eval_simple_lvalue (Csem.globalenv prog) e m l b ofs bf →
  ∀ le sl a tmps,
  tr_expr cunit.prog_comp_env le For_val l sl a tmps →
  sl = [] ∧ Csyntax.typeof l = typeof a ∧
    eval_lvalue (Clight.globalenv tprog) e le m a b ofs bf) :=
  fun _ _ =>
    ⟨fun _ _ h _ _ _ _ _ htr =>
      trSimpleRvalue (comp_env_preserved TRANSL) (symbols_preserved TRANSL) h htr,
     fun _ _ _ _ h _ _ _ _ htr =>
      trSimpleLvalue (comp_env_preserved TRANSL) (symbols_preserved TRANSL) h htr⟩

include TRANSL in
theorem tr_simple_rvalue :
  ∀ e m r v,
  eval_simple_rvalue (Csem.globalenv prog) e m r v →
  ∀ le dst sl a tmps,
  tr_expr cunit.prog_comp_env le dst r sl a tmps →
  match dst with
  | For_val => sl = [] ∧ Csyntax.typeof r = typeof a ∧
      eval_expr (Clight.globalenv tprog) e le m a v
  | For_effects => sl = []
  | For_set sd =>
      ∃ b, sl = do_set sd b
             ∧ Csyntax.typeof r = typeof b
             ∧ eval_expr (Clight.globalenv tprog) e le m b v :=
  fun e m => (tr_simple TRANSL e m).1

include TRANSL in
theorem tr_simple_lvalue :
  ∀ e m l b ofs bf,
  eval_simple_lvalue (Csem.globalenv prog) e m l b ofs bf →
  ∀ le sl a tmps,
  tr_expr cunit.prog_comp_env le For_val l sl a tmps →
  sl = [] ∧ Csyntax.typeof l = typeof a ∧
    eval_lvalue (Clight.globalenv tprog) e le m a b ofs bf :=
  fun e m => (tr_simple TRANSL e m).2

include TRANSL in
theorem tr_simple_exprlist :
  ∀ le rl sl al tmps,
  tr_exprlist cunit.prog_comp_env le rl sl al tmps →
  ∀ e m tyl vl,
  eval_simple_list (Csem.globalenv prog) e m rl tyl vl →
  sl = [] ∧ eval_exprlist (Clight.globalenv tprog) e le m al tyl vl :=
  fun _ _ _ _ _ htr _ _ _ _ h =>
    trSimpleExprlist (comp_env_preserved TRANSL) (symbols_preserved TRANSL) htr h

/-! Commutation between the translation of expressions and left contexts. -/

theorem typeof_context :
  ∀ k1 k2 C, leftcontext k1 k2 C →
  ∀ e1 e2, Csyntax.typeof e1 = Csyntax.typeof e2 →
  Csyntax.typeof (C e1) = Csyntax.typeof (C e2) :=
  fun _ _ _ hC _ _ h => typeofContext hC h

abbrev leftcontext_ind2 := @leftcontext.rec
abbrev leftcontextlist_ind2 := @leftcontextlist.rec

theorem tr_expr_leftcontext_rec :
 (
  ∀ from_ to C, leftcontext from_ to C →
  ∀ le e dst sl a tmps,
  tr_expr cunit.prog_comp_env le dst (C e) sl a tmps →
  ∃ dst', ∃ sl1, ∃ sl2, ∃ a', ∃ tmp',
  tr_expr cunit.prog_comp_env le dst' e sl1 a' tmp'
  ∧ sl = sl1 ++ sl2
  ∧ tmp' ⊆ tmps
  ∧ (∀ le' e' sl3,
        tr_expr cunit.prog_comp_env le' dst' e' sl3 a' tmp' →
        (∀ id, id ∉ tmp' → (le' ! id) = (le ! id)) →
        Csyntax.typeof e' = Csyntax.typeof e →
        tr_expr cunit.prog_comp_env le' dst (C e') (sl3 ++ sl2) a tmps)
 ) ∧ (
  ∀ from_ C, leftcontextlist from_ C →
  ∀ le e sl a tmps,
  tr_exprlist cunit.prog_comp_env le (C e) sl a tmps →
  ∃ dst', ∃ sl1, ∃ sl2, ∃ a', ∃ tmp',
  tr_expr cunit.prog_comp_env le dst' e sl1 a' tmp'
  ∧ sl = sl1 ++ sl2
  ∧ tmp' ⊆ tmps
  ∧ (∀ le' e' sl3,
        tr_expr cunit.prog_comp_env le' dst' e' sl3 a' tmp' →
        (∀ id, id ∉ tmp' → (le' ! id) = (le ! id)) →
        Csyntax.typeof e' = Csyntax.typeof e →
        tr_exprlist cunit.prog_comp_env le' (C e') (sl3 ++ sl2) a tmps)
) :=
  ⟨fun _ _ _ hC _ _ _ _ _ _ h => trExprLeftcontextRec hC h,
   fun _ _ hC _ _ _ _ _ h => trExprlistLeftcontextRec hC h⟩

theorem tr_expr_leftcontext :
  ∀ C le r dst sl a tmps,
  leftcontext .RV .RV C →
  tr_expr cunit.prog_comp_env le dst (C r) sl a tmps →
  ∃ dst', ∃ sl1, ∃ sl2, ∃ a', ∃ tmp',
  tr_expr cunit.prog_comp_env le dst' r sl1 a' tmp'
  ∧ sl = sl1 ++ sl2
  ∧ tmp' ⊆ tmps
  ∧ (∀ le' r' sl3,
        tr_expr cunit.prog_comp_env le' dst' r' sl3 a' tmp' →
        (∀ id, id ∉ tmp' → (le' ! id) = (le ! id)) →
        Csyntax.typeof r' = Csyntax.typeof r →
        tr_expr cunit.prog_comp_env le' dst (C r') (sl3 ++ sl2) a tmps) :=
  fun _ _ _ _ _ _ _ hC h => trExprLeftcontext hC h

/- Lean: Rocq's `tge` is generalized (any global environment, P16). -/
theorem tr_top_leftcontext {tge : genv} :
  ∀ e le m dst rtop sl a tmps,
  tr_top cunit.prog_comp_env tge e le m dst rtop sl a tmps →
  ∀ r C,
  rtop = C r →
  leftcontext .RV .RV C →
  ∃ dst', ∃ sl1, ∃ sl2, ∃ a', ∃ tmp',
  tr_top cunit.prog_comp_env tge e le m dst' r sl1 a' tmp'
  ∧ sl = sl1 ++ sl2
  ∧ tmp' ⊆ tmps
  ∧ (∀ le' m' r' sl3,
        tr_expr cunit.prog_comp_env le' dst' r' sl3 a' tmp' →
        (∀ id, id ∉ tmp' → (le' ! id) = (le ! id)) →
        Csyntax.typeof r' = Csyntax.typeof r →
        tr_top cunit.prog_comp_env tge e le' m' dst (C r') (sl3 ++ sl2) a tmps) :=
  fun _ _ _ _ _ _ _ _ h _ _ hr hC => trTopLeftcontext h hr hC

/-! Semantics of smart constructors -/

theorem sem_cast_deterministic :
  ∀ v ty ty' m1 v1 m2 v2,
  sem_cast v ty ty' m1 = some v1 →
  sem_cast v ty ty' m2 = some v2 →
  v1 = v2 := by
  intro v ty ty' m1 v1 m2 v2 h1 h2
  exact semCast_deterministic h1 h2

theorem eval_simpl_expr_sound :
  ∀ e le m a v, eval_expr (Clight.globalenv tprog) e le m a v →
  match eval_simpl_expr a with | some v' => v' = v | none => True :=
  fun _ _ _ _ _ h => evalSimplExprSound h

theorem static_bool_val_sound :
  ∀ v t m b, bool_val v t Mem.empty = some b → bool_val v t m = some b :=
  fun _ _ _ _ h => staticBoolValSound h

theorem step_makeif :
  ∀ f a s1 s2 k e le m v1 b,
  eval_expr (Clight.globalenv tprog) e le m a v1 →
  bool_val v1 (typeof a) m = some b →
  star (fun g => step1 g S) (Clight.globalenv tprog) (State f (makeif a s1 s2) k e le m)
             Events.E0 (State f (if b then s1 else s2) k e le m) :=
  fun f a s1 s2 k e le m v1 b h1 h2 =>
    (stepMakeif S _ f a s1 s2 k e le m v1 b h1 h2)

include TRANSL in
theorem step_make_set :
  ∀ id a ty m b ofs bf t v e le f k,
  Csem.deref_loc (Csem.globalenv prog) ty m b ofs bf t v →
  eval_lvalue (Clight.globalenv tprog) e le m a b ofs bf →
  typeof a = ty →
  step1 (Clight.globalenv tprog) S (State f (make_set bf id a) k e le m)
          t (State f Sskip k e (PTree.set id v le) m) :=
  fun id a ty m b ofs bf t v e le f k h1 h2 h3 =>
    stepMakeSet S (senv_preserved_eq TRANSL).symm id a ty m b ofs bf t v e le f k h1 h2 h3

include TRANSL in
theorem step_make_assign :
  ∀ a1 a2 ty m b ofs bf t v m' v' v2 e le f k,
  Csem.assign_loc (Csem.globalenv prog) ty m b ofs bf v t m' v' →
  eval_lvalue (Clight.globalenv tprog) e le m a1 b ofs bf →
  eval_expr (Clight.globalenv tprog) e le m a2 v2 →
  sem_cast v2 (typeof a2) ty m = some v →
  typeof a1 = ty →
  step1 (Clight.globalenv tprog) S (State f (make_assign bf a1 a2) k e le m)
          t (State f Sskip k e le m') :=
  fun a1 a2 ty m b ofs bf t v m' v' v2 e le f k h1 h2 h3 h4 h5 =>
    stepMakeAssign S (comp_env_preserved TRANSL) (senv_preserved_eq TRANSL).symm
      a1 a2 ty m b ofs bf t v m' v' v2 e le f k h1 h2 h3 h4 h5


def Kseqlist (sl : List statement) (k : cont) : cont :=
  match sl with
  | [] => k
  | s :: l => Kseq s (Kseqlist l k)

theorem Kseqlist_app :
  ∀ sl1 sl2 k,
  Kseqlist (sl1 ++ sl2) k = Kseqlist sl1 (Kseqlist sl2 k) := by
  intro sl1 sl2 k
  induction sl1 with
  | nil => rfl
  | cons s sl ih => simp [Kseqlist, ih]

private theorem pushSeqRec (S : ExtSpec) (ge : genv) (f : Clight.function)
    (s : Clight.statement) (sl : List Clight.statement) (k : cont)
    (e : env) (le : temp_env) (m : Mem.mem) :
    star (fun g => step1 g S) ge
      (State f (makeseq_rec s sl) k e le m) Events.E0
      (State f s (Kseqlist sl k) e le m) := by
  induction sl generalizing s k with
  | nil => exact .star_refl _
  | cons s' sl ih =>
      apply star_right' (ih (.Ssequence s s') k)
      exact step.step_seq f s s' (Kseqlist sl k) e le m

private theorem pushSeq (S : ExtSpec) (ge : genv) (f : Clight.function)
    (sl : List Clight.statement) (k : cont) (e : env) (le : temp_env) (m : Mem.mem) :
    star (fun g => step1 g S) ge
      (State f (makeseq sl) k e le m) Events.E0
      (State f .Sskip (Kseqlist sl k) e le m) :=
  pushSeqRec S ge f .Sskip sl k e le m

private theorem stepTrRvalof (S : ExtSpec) {sge : Csem.genv} {tge : genv} {ce : composite_env}
    (hceIncl : ∀ id co, (ce ! id) = some co → (tge.genv_cenv ! id) = some co)
    (hceCons : composite_env_consistent ce)
    (hsenv : (tge : Globalenvs.Senv.t) = (sge : Globalenvs.Senv.t))
    (ty : type) (m : Mem.mem) (b : block) (ofs : Ptrofs) (bf : bitfield)
    (t : Events.trace) (v : val) (e : env) (le : temp_env) (a : Clight.expr)
    (sl : List Clight.statement) (a' : Clight.expr) (tmps : List AST.ident)
    (f : Clight.function) (k : cont)
    (hderef : Csem.deref_loc sge ty m b ofs bf t v)
    (hlval : eval_lvalue tge e le m a b ofs bf)
    (htr : tr_rvalof ce ty a sl a' tmps)
    (htype : a.typeof = ty)
    (htmpsPos : ∀ x, x ∈ tmps → 1 ≤ x) :
    ∃ le',
      star (fun g => step1 g S) tge
        (.State f .Sskip (Kseqlist sl k) e le m) t
        (.State f .Sskip k e le' m) ∧
      Clight.eval_expr tge e le' m a' v ∧ a'.typeof = a.typeof ∧
      ∀ x, x ∉ tmps → le'.get x = le.get x := by
  cases htr with
  | tr_rvalof_nonvol tmps hnonvol =>
      have hc : chunk_for_volatile_type ty bf = none := by
        simp [chunk_for_volatile_type, hnonvol]
      have hd := derefLocTranslated hderef
      rw [hc] at hd
      rcases hd with ⟨rfl, hd⟩
      refine ⟨le, .star_refl _, .eval_Elvalue a b ofs bf v hlval ?_, rfl, ?_⟩
      · simpa [htype] using hd
      · intro x _
        rfl
  | tr_rvalof_vol tmp bf' _ hvol htmp hbit =>
      have hbf : bf' = bf := isBitfieldAccessSound hceIncl hceCons hlval hbit
      subst bf'
      let le' := le.set tmp v
      refine ⟨le', ?_, ?_, ?_, ?_⟩
      · have hs1 : step1 tge S
            (.State f .Sskip (.Kseq (make_set bf tmp a) k) e le m) Events.E0
            (.State f (make_set bf tmp a) k e le m) :=
          .step_skip_seq f (make_set bf tmp a) k e le m
        have hs2 := stepMakeSet S hsenv tmp a ty m b ofs bf t v e le f k
          hderef hlval htype
        simpa [Kseqlist, Events.E0, le'] using star_two' hs1 hs2
      · apply eval_expr.eval_Etempvar
        exact Maps.PTree.gss _ (htmpsPos tmp htmp) v le
      · exact htype.symm
      · intro x hx
        apply Maps.PTree.gso
        intro heq
        subst x
        exact hx htmp



theorem push_seq :
  ∀ f sl k e le m,
  star (fun g => step1 g S) (Clight.globalenv tprog) (State f (makeseq sl) k e le m)
              Events.E0 (State f Sskip (Kseqlist sl k) e le m) :=
  fun f sl k e le m => (pushSeq S _ f sl k e le m)

/- Lean: one more premise, the positivity of the temporaries `tmp` (CONVENTIONS P3: `PTree`
ignores the key 0, so `PTree.set 0 v le ! 0 = None`). -/
include TRANSL LINKORDER in
theorem step_tr_rvalof :
  ∀ ty m b ofs bf t v e le a sl a' tmp f k,
  Csem.deref_loc (Csem.globalenv prog) ty m b ofs bf t v →
  eval_lvalue (Clight.globalenv tprog) e le m a b ofs bf →
  tr_rvalof cunit.prog_comp_env ty a sl a' tmp →
  typeof a = ty →
  (∀ x, x ∈ tmp → 0 < x) →
  ∃ le',
    star (fun g => step1 g S) (Clight.globalenv tprog) (State f Sskip (Kseqlist sl k) e le m)
                 t (State f Sskip k e le' m)
  ∧ eval_expr (Clight.globalenv tprog) e le' m a' v
  ∧ typeof a' = typeof a
  ∧ ∀ x, x ∉ tmp → (le' ! x) = (le ! x) := by
  intro ty m b ofs bf t v e le a sl a' tmp f k h1 h2 h3 h4 h5
  obtain ⟨le', hs, h6, h7, h8⟩ := stepTrRvalof S (ceIncl_of_linkorder TRANSL LINKORDER)
    (ceCons cunit) (senv_preserved_eq TRANSL).symm ty m b ofs bf t v e le a sl a' tmp f k h1 h2 h3 h4 h5
  exact ⟨le', hs, h6, h7, h8⟩

end TRANSLATION

/- Lean: a `tr_top` derivation together with the positivity of its temporaries (CONVENTIONS P3):
`match_Kcall` and `match_exprstates` carry it, as `tr_expression_intro`, `tr_expr_stmt_intro` and
`tr_if_intro` do in SimplExprspec (the generated temporaries are positive, `gensym` starts at
`first_unused_ident () > 0`). ADAPTATIONS.md. -/
structure TrTopPos (ce : composite_env) (ge : genv) (e : env) (le : temp_env) (m : Mem.mem)
    (dst : destination) (r : Csyntax.expr) (sl : List statement) (a : expr)
    (tmps : List AST.ident) : Prop where
  tr : tr_top ce ge e le m dst r sl a tmps
  pos : ∀ id, id ∈ tmps → 0 < id

/-! Matching between continuations -/

/- Lean: `match_cont`, `match_cont_exp` and `match_states` take the source program `p` and the
target global environment `tge` as explicit parameters (Rocq: the section's `prog` and `tge`), so
that the generic simulation lemmas below can be stated for any `tge` with the same composite
environment and symbols; `transl_program_correct` instantiates them with `prog` and
`Clight.globalenv tprog`. The constructors take their arguments explicitly, in Rocq's order
(the compilation unit `cu` included, with Rocq's premise `linkorder cu p`). ADAPTATIONS.md. -/
mutual

inductive match_cont (p : Csyntax.program) (tge : genv) :
    composite_env → Csem.cont → cont → Prop where
  | match_Kstop (ce) : match_cont p tge ce .Kstop .Kstop
  | match_Kseq (ce s k ts tk) :
      tr_stmt ce s ts → match_cont p tge ce k tk →
      match_cont p tge ce (.Kseq s k) (.Kseq ts tk)
  | match_Kwhile2 (ce r s k s' ts tk) :
      tr_if ce r .Sskip .Sbreak s' → tr_stmt ce s ts →
      match_cont p tge ce k tk →
      match_cont p tge ce (.Kwhile2 r s k)
        (.Kloop1 (.Ssequence s' ts) .Sskip tk)
  | match_Kdowhile1 (ce r s k s' ts tk) :
      tr_if ce r .Sskip .Sbreak s' → tr_stmt ce s ts →
      match_cont p tge ce k tk →
      match_cont p tge ce (.Kdowhile1 r s k) (.Kloop1 ts s' tk)
  | match_Kfor3 (ce r s3 s k ts3 s' ts tk) :
      tr_if ce r .Sskip .Sbreak s' → tr_stmt ce s3 ts3 → tr_stmt ce s ts →
      match_cont p tge ce k tk →
      match_cont p tge ce (.Kfor3 r s3 s k)
        (.Kloop1 (.Ssequence s' ts) ts3 tk)
  | match_Kfor4 (ce r s3 s k ts3 s' ts tk) :
      tr_if ce r .Sskip .Sbreak s' → tr_stmt ce s3 ts3 → tr_stmt ce s ts →
      match_cont p tge ce k tk →
      match_cont p tge ce (.Kfor4 r s3 s k)
        (.Kloop2 (.Ssequence s' ts) ts3 tk)
  | match_Kswitch2 (ce k tk) : match_cont p tge ce k tk →
      match_cont p tge ce (.Kswitch2 k) (.Kswitch tk)
  | match_Kcall (f : Csyntax.function) (e : Csem.env) (C : Csyntax.expr → Csyntax.expr)
      (ty : type) (k : Csem.cont) (optid : Option AST.ident)
      (tf : Clight.function) (le : temp_env) (sl : List Clight.statement)
      (tk : cont) (a : Clight.expr) (dest : destination)
      (tmps : List AST.ident) (cu : Csyntax.program) (ce : composite_env) :
      linkorder cu p →
      tr_function cu.prog_comp_env f tf → leftcontext .RV .RV C →
      (∀ v m, TrTopPos cu.prog_comp_env tge e (set_opttemp optid v le) m
        dest (C (.Eval v ty)) sl a tmps) →
      match_cont_exp p tge cu.prog_comp_env dest a k tk →
      match_cont p tge ce (.Kcall f e C ty k)
        (.Kcall optid tf e le (Kseqlist sl tk))

inductive match_cont_exp (p : Csyntax.program) (tge : genv) :
    composite_env → destination → Clight.expr →
      Csem.cont → cont → Prop where
  | match_Kdo (ce k a tk) : match_cont p tge ce k tk →
      match_cont_exp p tge ce .For_effects a (.Kdo k) tk
  | match_Kifthenelse_empty (ce a k tk) : match_cont p tge ce k tk →
      match_cont_exp p tge ce .For_val a (.Kifthenelse .Sskip .Sskip k)
        (.Kseq .Sskip tk)
  | match_Kifthenelse_1 (ce a s1 s2 k ts1 ts2 tk) :
      tr_stmt ce s1 ts1 → tr_stmt ce s2 ts2 → match_cont p tge ce k tk →
      match_cont_exp p tge ce .For_val a (.Kifthenelse s1 s2 k)
        (.Kseq (.Sifthenelse a ts1 ts2) tk)
  | match_Kwhile1 (ce r s k s' a ts tk) :
      tr_if ce r .Sskip .Sbreak s' → tr_stmt ce s ts → match_cont p tge ce k tk →
      match_cont_exp p tge ce .For_val a (.Kwhile1 r s k)
        (.Kseq (makeif a .Sskip .Sbreak)
          (.Kseq ts (.Kloop1 (.Ssequence s' ts) .Sskip tk)))
  | match_Kdowhile2 (ce r s k s' a ts tk) :
      tr_if ce r .Sskip .Sbreak s' → tr_stmt ce s ts → match_cont p tge ce k tk →
      match_cont_exp p tge ce .For_val a (.Kdowhile2 r s k)
        (.Kseq (makeif a .Sskip .Sbreak) (.Kloop2 ts s' tk))
  | match_Kfor2 (ce r s3 s k s' a ts3 ts tk) :
      tr_if ce r .Sskip .Sbreak s' → tr_stmt ce s3 ts3 → tr_stmt ce s ts →
      match_cont p tge ce k tk →
      match_cont_exp p tge ce .For_val a (.Kfor2 r s3 s k)
        (.Kseq (makeif a .Sskip .Sbreak)
          (.Kseq ts (.Kloop1 (.Ssequence s' ts) ts3 tk)))
  | match_Kswitch1 (ce ls k a tls tk) : tr_lblstmts ce ls tls →
      match_cont p tge ce k tk →
      match_cont_exp p tge ce .For_val a (.Kswitch1 ls k)
        (.Kseq (.Sswitch a tls) tk)
  | match_Kreturn (ce k a tk) : match_cont p tge ce k tk →
      match_cont_exp p tge ce .For_val a (.Kreturn k)
        (.Kseq (.Sreturn (some a)) tk)

end



theorem match_cont_is_call_cont {p : Csyntax.program} {tge : genv} :
  ∀ ce k tk,
  match_cont p tge ce k tk → Csem.is_call_cont k →
  ∀ ce', match_cont p tge ce' k tk := by
  intro ce k tk h hc ce'
  cases h <;> simp [Csem.is_call_cont] at hc
  case match_Kstop => exact .match_Kstop ce'
  case match_Kcall => apply match_cont.match_Kcall <;> assumption

theorem match_cont_call_cont {p : Csyntax.program} {tge : genv} :
  ∀ ce k tk,
  match_cont p tge ce k tk →
  ∀ ce', match_cont p tge ce' (Csem.call_cont k) (call_cont tk) := by
  intro ce k tk h ce'
  induction h using match_cont.rec (motive_2 := fun _ _ _ _ _ _ => True) <;>
    simp only [Csem.call_cont, Clight.call_cont] <;>
    first | assumption | apply match_cont.match_Kstop | (apply match_cont.match_Kcall <;> assumption) | trivial

/- Lean: the boolean `Csem.isCallCont` form of `match_cont_is_call_cont` and the `Clight`
counterpart of `Csem.is_call_cont`, used by the generic simulation proofs below. -/
private theorem match_cont_isCallCont {p : Csyntax.program} {tge : genv}
    {ce : composite_env} {k : Csem.cont} {tk : cont}
    (h : match_cont p tge ce k tk) (hc : Csem.isCallCont k = true) :
    is_call_cont tk := by
  cases h <;> simp [Csem.isCallCont, is_call_cont] at hc ⊢

private theorem match_cont_atAnyCenv {p : Csyntax.program} {tge : genv} {ce ce' : composite_env}
    {k : Csem.cont} {tk : cont}
    (h : match_cont p tge ce k tk) (hc : Csem.isCallCont k = true) :
    match_cont p tge ce' k tk :=
  match_cont_is_call_cont ce k tk h ((Csem.isCallCont_iff k).1 hc) ce'


/-! Matching between states -/

inductive match_states (p : Csyntax.program) (tge : genv) :
    Csem.state → Clight.state → Prop where
  | match_exprstates (f : Csyntax.function) (r : Csyntax.expr) (k : Csem.cont) (e : Csem.env) (m : Mem.mem)
      (tf : Clight.function) (sl : List Clight.statement) (tk : cont)
      (le : temp_env) (dest : destination) (a : Clight.expr)
      (tmps : List AST.ident) (cu : Csyntax.program) :
      linkorder cu p →
      tr_function cu.prog_comp_env f tf →
      TrTopPos cu.prog_comp_env tge e le m dest r sl a tmps →
      match_cont_exp p tge cu.prog_comp_env dest a k tk →
      match_states p tge (.ExprState f r k e m)
        (.State tf .Sskip (Kseqlist sl tk) e le m)
  | match_regularstates (f : Csyntax.function) (s : Csyntax.statement) (k : Csem.cont) (e : Csem.env) (m : Mem.mem)
      (tf : Clight.function) (ts : Clight.statement) (tk : cont)
      (le : temp_env) (cu : Csyntax.program) :
      linkorder cu p →
      tr_function cu.prog_comp_env f tf → tr_stmt cu.prog_comp_env s ts →
      match_cont p tge cu.prog_comp_env k tk →
      match_states p tge (.State f s k e m) (.State tf ts tk e le m)
  | match_callstates (fd : Csyntax.fundef) (args : List val) (k : Csem.cont) (m : Mem.mem)
      (tfd : Clight.fundef) (tk : cont) (cu : Csyntax.program) :
      linkorder cu p →
      tr_fundef cu fd tfd → (∀ ce, match_cont p tge ce k tk) →
      match_states p tge (.Callstate fd args k m) (.Callstate tfd args tk m)
  | match_returnstates (res : val) (k : Csem.cont) (m : Mem.mem) (tk : cont) :
      (∀ ce, match_cont p tge ce k tk) →
      match_states p tge (.Returnstate res k m) (.Returnstate res tk m)
  | match_stuckstate (s : Clight.state) : match_states p tge .Stuckstate s



/-! Additional results on translation of statements -/

theorem tr_select_switch :
  ∀ ce n ls tls,
  tr_lblstmts ce ls tls →
  tr_lblstmts ce (Csem.select_switch n ls) (select_switch n tls) := by
  intro ce
  have DFL : ∀ ls tls,
      tr_lblstmts ce ls tls →
      tr_lblstmts ce (Csem.select_switch_default ls) (select_switch_default tls) := by
    intro ls tls h
    induction h using tr_lblstmts.rec (motive_1 := fun _ _ _ => True) <;> try trivial
    case tr_ls_nil => exact .tr_ls_nil
    case tr_ls_cons c s ls ts tls hs hls _ ih =>
      cases c <;> simp [Csem.select_switch_default, select_switch_default]
      · exact .tr_ls_cons none s ls ts tls hs hls
      · exact ih
  have CASE : ∀ n ls tls,
      tr_lblstmts ce ls tls →
      match Csem.select_switch_case n ls with
      | none =>
          select_switch_case n tls = none
      | some ls' =>
          ∃ tls', select_switch_case n tls = some tls' ∧ tr_lblstmts ce ls' tls' := by
    intro n ls tls h
    induction h using tr_lblstmts.rec (motive_1 := fun _ _ _ => True) <;> try trivial
    case tr_ls_cons c s ls ts tls hs hls _ ih =>
      cases c with
      | none => simpa [Csem.select_switch_case, select_switch_case] using ih
      | some z =>
          by_cases hz : z = n
          · simp [Csem.select_switch_case, select_switch_case, hz]
            exact tr_lblstmts.tr_ls_cons _ s ls ts tls hs hls
          · simpa [Csem.select_switch_case, select_switch_case, hz] using ih
  intro n ls tls H
  unfold Csem.select_switch select_switch
  have hc := CASE n ls tls H
  cases hs : Csem.select_switch_case n ls with
  | none =>
      rw [hs] at hc
      rw [hc]
      exact DFL ls tls H
  | some rest =>
      rw [hs] at hc
      obtain ⟨trest, ht, hrel⟩ := hc
      rw [ht]
      exact hrel

theorem tr_seq_of_labeled_statement :
  ∀ ce ls tls,
  tr_lblstmts ce ls tls →
  tr_stmt ce (Csem.seq_of_labeled_statement ls) (seq_of_labeled_statement tls) := by
  intro ce ls tls h
  induction h using tr_lblstmts.rec (motive_1 := fun _ _ _ => True) <;> try trivial
  case tr_ls_nil => exact .tr_skip
  case tr_ls_cons c s ls ts tls hs hls _ ih => exact .tr_seq s _ ts _ hs ih


/- Lean: a syntactic "contains no label `lbl`" predicate on Clight statements, from which the
Rocq-named `nolabel` facts of section FIND_LABEL are derived (`NoLabel.findLabel`). -/

mutual

private def NoLabel (lbl : Csyntax.label) : Clight.statement → Prop
  | .Ssequence s1 s2 | .Sifthenelse _ s1 s2 | .Sloop s1 s2 =>
      NoLabel lbl s1 ∧ NoLabel lbl s2
  | .Sswitch _ ls => NoLabelLs lbl ls
  | .Slabel lbl' s => lbl ≠ lbl' ∧ NoLabel lbl s
  | _ => True

private def NoLabelLs (lbl : Csyntax.label) : Clight.labeled_statements → Prop
  | .LSnil => True
  | .LScons _ s ls => NoLabel lbl s ∧ NoLabelLs lbl ls

end

private def NoLabelList (lbl : Csyntax.label) : List Clight.statement → Prop
  | [] => True
  | s :: sl => NoLabel lbl s ∧ NoLabelList lbl sl

private theorem noLabelList_append {lbl : Csyntax.label} {sl1 sl2 : List Clight.statement}
    (h1 : NoLabelList lbl sl1) (h2 : NoLabelList lbl sl2) :
    NoLabelList lbl (sl1 ++ sl2) := by
  induction sl1 with
  | nil => exact h2
  | cons s sl ih =>
      rcases h1 with ⟨hs, hsl⟩
      exact ⟨hs, ih hsl⟩

private theorem noLabel_sequence {lbl : Csyntax.label} {s1 s2 : Clight.statement}
    (h1 : NoLabel lbl s1) (h2 : NoLabel lbl s2) :
    NoLabel lbl (.Ssequence s1 s2) := ⟨h1, h2⟩

private theorem noLabel_ifthenelse {lbl : Csyntax.label} {a : Clight.expr}
    {s1 s2 : Clight.statement} (h1 : NoLabel lbl s1) (h2 : NoLabel lbl s2) :
    NoLabel lbl (.Sifthenelse a s1 s2) := ⟨h1, h2⟩

private theorem noLabel_makeseqRec {lbl : Csyntax.label} {base : Clight.statement}
    {sl : List Clight.statement} (hb : NoLabel lbl base) (hl : NoLabelList lbl sl) :
    NoLabel lbl (makeseq_rec base sl) := by
  induction sl generalizing base with
  | nil => exact hb
  | cons s sl ih =>
      exact ih (noLabel_sequence hb hl.1) hl.2

private theorem noLabel_makeseq {lbl : Csyntax.label} {sl : List Clight.statement}
    (h : NoLabelList lbl sl) : NoLabel lbl (makeseq sl) :=
  noLabel_makeseqRec (by simp [NoLabel]) h

private theorem noLabel_makeif {lbl : Csyntax.label} (a : Clight.expr) {s1 s2 : Clight.statement}
    (h1 : NoLabel lbl s1) (h2 : NoLabel lbl s2) :
    NoLabel lbl (makeif a s1 s2) := by
  unfold makeif
  split
  · split
    · rename_i v hv b hb
      cases b <;> simp_all
    · exact noLabel_ifthenelse h1 h2
  · exact noLabel_ifthenelse h1 h2

private theorem noLabel_makeSet {lbl : Csyntax.label} (bf : bitfield) (id : AST.ident)
    (a : Clight.expr) : NoLabel lbl (make_set bf id a) := by
  unfold make_set
  split <;> simp [NoLabel]

private theorem noLabel_makeAssign {lbl : Csyntax.label} (bf : bitfield)
    (l r : Clight.expr) : NoLabel lbl (make_assign bf l r) := by
  unfold make_assign
  split <;> simp [NoLabel]

private theorem noLabel_doSet {lbl : Csyntax.label} (sd : set_destination) (a : Clight.expr) :
    NoLabelList lbl (do_set sd a) := by
  induction sd generalizing a with
  | SDbase => simp [do_set, NoLabelList, NoLabel]
  | SDcons tycast ty tmp sd ih =>
      exact ⟨by simp [NoLabel], ih (.Etempvar tmp ty)⟩

private theorem noLabel_final {lbl : Csyntax.label} (dst : destination) (a : Clight.expr) :
    NoLabelList lbl (final dst a) := by
  cases dst with
  | For_val | For_effects => trivial
  | For_set sd => exact noLabel_doSet sd a

private theorem trRvalof_noLabel {ce : composite_env} {lbl : Csyntax.label} {ty : type}
    {a a' : Clight.expr} {sl : List Clight.statement} {tmps : List AST.ident}
    (h : tr_rvalof ce ty a sl a' tmps) : NoLabelList lbl sl := by
  cases h with
  | tr_rvalof_nonvol => trivial
  | tr_rvalof_vol => exact ⟨noLabel_makeSet _ _ _, trivial⟩

set_option maxHeartbeats 2000000 in
mutual

private theorem trExpr_noLabel {ce : composite_env} {lbl : Csyntax.label} {le : temp_env}
    {dst : destination} {r : Csyntax.expr} {sl : List Clight.statement}
    {a : Clight.expr} {tmps : List AST.ident} (h : tr_expr ce le dst r sl a tmps) :
    NoLabelList lbl sl := by
  induction h using tr_expr.rec
    (motive_2 := fun _ sl _ _ _ => NoLabelList lbl sl)
  all_goals grind [NoLabel, NoLabelList, noLabelList_append, noLabel_final, noLabel_doSet,
    trRvalof_noLabel, noLabel_makeif, noLabel_makeseq,
    noLabel_makeSet, noLabel_makeAssign]

private theorem trExprlist_noLabel {ce : composite_env} {lbl : Csyntax.label} {le : temp_env}
    {rl : Csyntax.exprlist} {sl : List Clight.statement} {al : List Clight.expr}
    {tmps : List AST.ident} (h : tr_exprlist ce le rl sl al tmps) :
    NoLabelList lbl sl := by
  induction h using tr_exprlist.rec
    (motive_1 := fun _ _ sl _ _ _ => NoLabelList lbl sl)
  all_goals grind [NoLabel, NoLabelList, noLabelList_append, noLabel_final, noLabel_doSet,
    trRvalof_noLabel, noLabel_makeif, noLabel_makeseq,
    noLabel_makeSet, noLabel_makeAssign]

end

private theorem trTop_noLabel {ce : composite_env} {tge : genv}
    {lbl : Csyntax.label} {e : Csem.env} {le : temp_env} {m : Mem.mem}
    {dst : destination} {r : Csyntax.expr} {sl : List Clight.statement}
    {a : Clight.expr} {tmps : List AST.ident} (h : tr_top ce tge e le m dst r sl a tmps) :
    NoLabelList lbl sl := by
  cases h with
  | tr_top_val_val => trivial
  | tr_top_base _ _ _ _ _ h => exact trExpr_noLabel h

private theorem trExpression_noLabel {ce : composite_env} {lbl : Csyntax.label}
    {r : Csyntax.expr} {s : Clight.statement} {a : Clight.expr}
    (h : tr_expression ce r s a) : NoLabel lbl s := by
  cases h with
  | tr_expression_intro sl a tmps htop _ =>
      let ge0 : genv :=
        { genv_genv := Globalenvs.Genv.empty_genv [], genv_cenv := ce }
      exact noLabel_makeseq (trTop_noLabel (htop ge0 empty_env PTree.empty Mem.empty))

private theorem trExprStmt_noLabel {ce : composite_env} {lbl : Csyntax.label}
    {r : Csyntax.expr} {s : Clight.statement} (h : tr_expr_stmt ce r s) : NoLabel lbl s := by
  cases h with
  | tr_expr_stmt_intro sl a tmps htop _ =>
      let ge0 : genv :=
        { genv_genv := Globalenvs.Genv.empty_genv [], genv_cenv := ce }
      exact noLabel_makeseq (trTop_noLabel (htop ge0 empty_env PTree.empty Mem.empty))

private theorem trIf_noLabel {ce : composite_env} {lbl : Csyntax.label} {r : Csyntax.expr}
    {s : Clight.statement} (h : tr_if ce r .Sskip .Sbreak s) : NoLabel lbl s := by
  cases h with
  | tr_if_intro sl a tmps htop _ =>
      apply noLabel_makeseq
      let ge0 : genv :=
        { genv_genv := Globalenvs.Genv.empty_genv [], genv_cenv := ce }
      apply noLabelList_append (trTop_noLabel (htop ge0 empty_env PTree.empty Mem.empty))
      exact ⟨noLabel_makeif a (by simp [NoLabel]) (by simp [NoLabel]), True.intro⟩

mutual

private theorem NoLabel.findLabel {lbl : Csyntax.label} {s : Clight.statement}
    (h : NoLabel lbl s) (k : cont) :
    find_label lbl s k = none := by
  revert k
  induction s using statement.rec
    (motive_2 := fun ls => NoLabelLs lbl ls → ∀ k, find_label_ls lbl ls k = none) <;>
    simp_all [NoLabel, NoLabelLs, find_label, find_label_ls]

end


private def FindLabelResult (p : Csyntax.program) (tge : genv)
    (ce : composite_env) (lbl : Csyntax.label) (s : Csyntax.statement) (k : Csem.cont)
    (ts : Clight.statement) (tk : cont) : Prop :=
  match Csem.find_label lbl s k with
  | none => find_label lbl ts tk = none
  | some (s', k') => ∃ ts' tk', find_label lbl ts tk = some (ts', tk') ∧
      tr_stmt ce s' ts' ∧ match_cont p tge ce k' tk'

private def FindLabelLsResult (p : Csyntax.program) (tge : genv)
    (ce : composite_env) (lbl : Csyntax.label) (ls : Csyntax.labeled_statements) (k : Csem.cont)
    (tls : Clight.labeled_statements) (tk : cont) : Prop :=
  match Csem.find_label_ls lbl ls k with
  | none => find_label_ls lbl tls tk = none
  | some (s', k') => ∃ ts' tk', find_label_ls lbl tls tk = some (ts', tk') ∧
      tr_stmt ce s' ts' ∧ match_cont p tge ce k' tk'

private theorem optionIdentity {A : Type} (x : Option A) :
    (match x with | none => none | some y => some y) = x := by
  cases x <;> rfl


private theorem trFindLabel {p : Csyntax.program} {tge : genv}
    {ce : composite_env} {lbl : Csyntax.label} {s : Csyntax.statement} {ts : Clight.statement}
    (htr : tr_stmt ce s ts) : ∀ k tk, match_cont p tge ce k tk →
      FindLabelResult p tge ce lbl s k ts tk := by
  induction htr using tr_stmt.rec
    (motive_2 := fun ls tls _ => ∀ k tk, match_cont p tge ce k tk →
      FindLabelLsResult p tge ce lbl ls k tls tk) with
  | tr_skip =>
      intro k tk hm
      rfl
  | tr_do r out h =>
      intro k tk hm
      exact trExprStmt_noLabel h |>.findLabel tk
  | tr_seq s1 s2 ts1 ts2 h1 h2 ih1 ih2 =>
      intro k tk hm
      have hx := ih1 (.Kseq s2 k) (.Kseq ts2 tk) (.match_Kseq ce s2 k ts2 tk h2 hm)
      unfold FindLabelResult at hx ⊢
      simp only [Csem.find_label, find_label]
      cases hf : Csem.find_label lbl s1 (.Kseq s2 k) with
      | some sk =>
          rw [hf] at hx
          obtain ⟨ts', tk', ht, htr, hmc⟩ := hx
          simp only [hf, ht]
          exact ⟨ts', tk', rfl, htr, hmc⟩
      | none =>
          rw [hf] at hx
          simp only [hf, hx]
          exact ih2 k tk hm
  | tr_ifthenelse_empty r out a h =>
      intro k tk hm
      unfold FindLabelResult
      simp only [Csem.find_label, find_label]
      rw [(trExpression_noLabel h).findLabel]
  | tr_ifthenelse r s1 s2 out a ts1 ts2 hex h1 h2 ih1 ih2 =>
      intro k tk hm
      unfold FindLabelResult
      simp only [Csem.find_label, find_label]
      rw [(trExpression_noLabel hex).findLabel]
      have hx := ih1 k tk hm
      unfold FindLabelResult at hx
      cases hf : Csem.find_label lbl s1 k with
      | some sk =>
          rw [hf] at hx
          obtain ⟨ts', tk', ht, htr, hmc⟩ := hx
          simp only [hf, ht]
          exact ⟨ts', tk', rfl, htr, hmc⟩
      | none => rw [hf] at hx; simp only [hf, hx]; exact ih2 k tk hm
  | tr_while r s out ts hif hs ih =>
      intro k tk hm
      unfold FindLabelResult
      simp only [Csem.find_label, find_label]
      rw [(trIf_noLabel hif).findLabel]
      have hx := ih (.Kwhile2 r s k)
        (.Kloop1 (.Ssequence out ts) .Sskip tk) (.match_Kwhile2 ce r s k out ts tk hif hs hm)
      unfold FindLabelResult at hx
      cases hf : Csem.find_label lbl s (.Kwhile2 r s k) with
      | none =>
          rw [hf] at hx
          rw [hx]
      | some sk =>
          rw [hf] at hx
          obtain ⟨ts', tk', ht, htr, hmc⟩ := hx
          rw [ht]
          exact ⟨ts', tk', rfl, htr, hmc⟩
  | tr_dowhile r s out ts hif hs ih =>
      intro k tk hm
      unfold FindLabelResult
      simp only [Csem.find_label, find_label]
      rw [(trIf_noLabel hif).findLabel]
      have hx := ih (.Kdowhile1 r s k) (.Kloop1 ts out tk)
        (.match_Kdowhile1 ce r s k out ts tk hif hs hm)
      unfold FindLabelResult at hx
      cases hf : Csem.find_label lbl s (.Kdowhile1 r s k) with
      | none =>
          rw [hf] at hx
          rw [hx]
      | some sk =>
          rw [hf] at hx
          obtain ⟨ts', tk', ht, htr, hmc⟩ := hx
          rw [ht]
          exact ⟨ts', tk', rfl, htr, hmc⟩
  | tr_for_1 r s3 body out ts3 tbody hif hs3 hbody ih3 ihbody =>
      intro k tk hm
      unfold FindLabelResult
      simp only [Csem.find_label, find_label]
      rw [(trIf_noLabel hif).findLabel]
      have hx := ihbody (.Kfor3 r s3 body k)
        (.Kloop1 (.Ssequence out tbody) ts3 tk)
        (.match_Kfor3 ce r s3 body k ts3 out tbody tk hif hs3 hbody hm)
      unfold FindLabelResult at hx
      cases hf : Csem.find_label lbl body (.Kfor3 r s3 body k) with
      | some sk =>
          rw [hf] at hx
          obtain ⟨ts', tk', ht, htr, hmc⟩ := hx
          simp only [hf, ht]
          exact ⟨ts', tk', rfl, htr, hmc⟩
      | none =>
          rw [hf] at hx
          have hy := ih3 (.Kfor4 r s3 body k)
            (.Kloop2 (.Ssequence out tbody) ts3 tk)
            (.match_Kfor4 ce r s3 body k ts3 out tbody tk hif hs3 hbody hm)
          simpa [FindLabelResult, hf, hx, optionIdentity] using hy
  | tr_for_2 s1 r s3 body out ts1 ts3 tbody hif hne hs1 hs3 hbody ih1 ih3 ihbody =>
      intro k tk hm
      unfold FindLabelResult
      simp only [Csem.find_label, find_label]
      have hloop : tr_stmt ce (.Sfor .Sskip r s3 body)
          (.Sloop (.Ssequence out tbody) ts3) := .tr_for_1 r s3 body out ts3 tbody hif hs3 hbody
      have hx1 := ih1 (.Kseq (.Sfor .Sskip r s3 body) k)
        (.Kseq (.Sloop (.Ssequence out tbody) ts3) tk) (.match_Kseq ce _ k _ tk hloop hm)
      unfold FindLabelResult at hx1
      cases hf1 : Csem.find_label lbl s1 (.Kseq (.Sfor .Sskip r s3 body) k) with
      | some sk =>
          rw [hf1] at hx1
          obtain ⟨ts', tk', ht, htr, hmc⟩ := hx1
          simp only [hf1, ht]
          exact ⟨ts', tk', rfl, htr, hmc⟩
      | none =>
          rw [hf1] at hx1
          simp only [hf1, hx1]
          rw [(trIf_noLabel hif).findLabel]
          have hxb := ihbody (.Kfor3 r s3 body k)
            (.Kloop1 (.Ssequence out tbody) ts3 tk)
            (.match_Kfor3 ce r s3 body k ts3 out tbody tk hif hs3 hbody hm)
          unfold FindLabelResult at hxb
          cases hfb : Csem.find_label lbl body (.Kfor3 r s3 body k) with
          | some sk =>
              rw [hfb] at hxb
              obtain ⟨ts', tk', ht, htr, hmc⟩ := hxb
              simp only [hfb, ht]
              exact ⟨ts', tk', rfl, htr, hmc⟩
          | none =>
              rw [hfb] at hxb
              have hy := ih3 (.Kfor4 r s3 body k)
                (.Kloop2 (.Ssequence out tbody) ts3 tk)
                (.match_Kfor4 ce r s3 body k ts3 out tbody tk hif hs3 hbody hm)
              simpa [FindLabelResult, hfb, hxb, optionIdentity] using hy
  | tr_break | tr_continue | tr_return_none | tr_goto =>
      intros
      rfl
  | tr_return_some r out a hex =>
      intro k tk hm
      unfold FindLabelResult
      simp only [Csem.find_label, find_label]
      rw [(trExpression_noLabel hex).findLabel]
  | tr_switch r ls out a tls hex hls ih =>
      intro k tk hm
      unfold FindLabelResult
      simp only [Csem.find_label, find_label]
      rw [(trExpression_noLabel hex).findLabel]
      exact ih (.Kswitch2 k) (.Kswitch tk) (.match_Kswitch2 ce k tk hm)
  | tr_label lab s ts hs ih =>
      intro k tk hm
      unfold FindLabelResult
      simp only [Csem.find_label, find_label]
      by_cases heq : lbl = lab
      · simp only [heq, if_true, beq_self_eq_true, ↓reduceIte]
        exact ⟨ts, tk, rfl, hs, hm⟩
      · simp only [heq, if_false, ↓reduceIte, beq_iff_eq]
        exact ih k tk hm
  | tr_ls_nil =>
      rfl
  | tr_ls_cons c s ls ts tls hs hls ihs ihls k tk hm =>
      unfold FindLabelLsResult
      simp only [Csem.find_label_ls, find_label_ls]
      have hseq := tr_seq_of_labeled_statement _ _ _ hls
      have hx := ihs (.Kseq (Csem.seq_of_labeled_statement ls) k)
        (.Kseq (seq_of_labeled_statement tls) tk) (.match_Kseq ce _ k _ tk hseq hm)
      unfold FindLabelResult at hx
      cases hf : Csem.find_label lbl s (.Kseq (Csem.seq_of_labeled_statement ls) k) with
      | some sk =>
          rw [hf] at hx
          obtain ⟨ts', tk', ht, htr, hmc⟩ := hx
          simp only [hf, ht]
          exact ⟨ts', tk', rfl, htr, hmc⟩
      | none => rw [hf] at hx; simp only [hf, hx]; exact ihls k tk hm



/-! Commutation between translation and the "find label" operation. -/

section FIND_LABEL

variable (ce : composite_env)
variable (lbl : label)

def nolabel (s : statement) : Prop :=
  ∀ k, find_label lbl s k = none

def nolabel_list (sl : List statement) : Prop :=
  match sl with
  | [] => True
  | s1 :: sl' => nolabel lbl s1 ∧ nolabel_list sl'

theorem nolabel_list_app :
  ∀ sl2 sl1, nolabel_list lbl sl1 → nolabel_list lbl sl2 → nolabel_list lbl (sl1 ++ sl2) := by
  intro sl2 sl1
  induction sl1 with
  | nil => intro _ h; exact h
  | cons s sl ih => intro ⟨h1, h2⟩ h3; exact ⟨h1, ih h2 h3⟩

theorem makeseq_nolabel :
  ∀ sl, nolabel_list lbl sl → nolabel lbl (makeseq sl) := by
  have H : ∀ sl s, nolabel lbl s → nolabel_list lbl sl → nolabel lbl (makeseq_rec s sl) := by
    intro sl
    induction sl with
    | nil => intro s h _; exact h
    | cons s1 sl ih =>
        intro s h ⟨h1, h2⟩
        apply ih _ _ h2
        intro k
        simp only [find_label]
        rw [h (Kseq s1 k)]
        exact h1 k
  intro sl h
  exact H sl _ (fun k => by simp [find_label]) h

theorem makeif_nolabel :
  ∀ a s1 s2, nolabel lbl s1 → nolabel lbl s2 → nolabel lbl (makeif a s1 s2) := by
  intro a s1 s2 h1 h2 k
  unfold makeif
  split
  · split
    · rename_i b _
      cases b
      · exact h2 k
      · exact h1 k
    · simp only [find_label]; rw [h1 k]; exact h2 k
  · simp only [find_label]; rw [h1 k]; exact h2 k

theorem make_set_nolabel :
  ∀ bf t a, nolabel lbl (make_set bf t a) := by
  intro bf t a k
  unfold make_set
  split <;> rfl

theorem make_assign_nolabel :
  ∀ bf l r, nolabel lbl (make_assign bf l r) := by
  intro bf l r k
  unfold make_assign
  split <;> rfl

theorem tr_rvalof_nolabel :
  ∀ ce ty a sl a' tmp, tr_rvalof ce ty a sl a' tmp → nolabel_list lbl sl := by
  intro ce ty a sl a' tmp h
  cases h with
  | tr_rvalof_nonvol => trivial
  | tr_rvalof_vol => exact ⟨make_set_nolabel lbl _ _ _, trivial⟩

theorem nolabel_do_set :
  ∀ sd a, nolabel_list lbl (do_set sd a) := by
  intro sd
  induction sd with
  | SDbase => intro a; exact ⟨fun _ => rfl, trivial⟩
  | SDcons tycast ty tmp sd ih => intro a; exact ⟨fun _ => rfl, ih _⟩

theorem nolabel_final :
  ∀ dst a, nolabel_list lbl (final dst a) := by
  intro dst a
  cases dst with
  | For_val | For_effects => trivial
  | For_set sd => exact nolabel_do_set lbl sd a

-- Rocq: Ltac NoLabelTac (the proofs below go through the syntactic `NoLabelList` instead).

/- Lean: `NoLabelList` implies `nolabel_list`. -/
private theorem nolabel_list_of {sl : List statement} (h : NoLabelList lbl sl) :
    nolabel_list lbl sl := by
  induction sl with
  | nil => trivial
  | cons s sl ih => exact ⟨fun k => NoLabel.findLabel h.1 k, ih h.2⟩

theorem tr_find_label_expr :
  (∀ le dst r sl a tmps, tr_expr ce le dst r sl a tmps → nolabel_list lbl sl)
  ∧ (∀ le rl sl al tmps, tr_exprlist ce le rl sl al tmps → nolabel_list lbl sl) :=
  ⟨fun _ _ _ _ _ _ h => nolabel_list_of lbl (trExpr_noLabel h),
   fun _ _ _ _ _ h => nolabel_list_of lbl (trExprlist_noLabel h)⟩

/- Lean: Rocq's `tge` (section PRESERVATION) is generalized: the statement holds for every
global environment (P16). -/
theorem tr_find_label_top {tge : genv} :
  ∀ e le m dst r sl a tmps,
  tr_top ce tge e le m dst r sl a tmps → nolabel_list lbl sl := by
  intro e le m dst r sl a tmps h
  cases h with
  | tr_top_val_val => trivial
  | tr_top_base _ _ _ _ _ h => exact (tr_find_label_expr ce lbl).1 _ _ _ _ _ _ h

/- Lean: the empty global environment used to instantiate the `∀ ge` premises below. -/
private def ge0 (ce : composite_env) : genv :=
  { genv_genv := Globalenvs.Genv.empty_genv [], genv_cenv := ce }

theorem tr_find_label_expression :
  ∀ r s a, tr_expression ce r s a → ∀ k, find_label lbl s k = none := by
  intro r s a H
  cases H with
  | tr_expression_intro sl a tmps htop _ =>
      have : nolabel lbl (makeseq sl) := by
        apply makeseq_nolabel
        exact tr_find_label_top ce lbl (tge := ge0 ce) empty_env PTree.empty Mem.empty _ _ _ _ _
          (htop _ _ _ _)
      exact this

theorem tr_find_label_expr_stmt :
  ∀ r s, tr_expr_stmt ce r s → ∀ k, find_label lbl s k = none := by
  intro r s H
  cases H with
  | tr_expr_stmt_intro sl a tmps htop _ =>
      have : nolabel lbl (makeseq sl) := by
        apply makeseq_nolabel
        exact tr_find_label_top ce lbl (tge := ge0 ce) empty_env PTree.empty Mem.empty _ _ _ _ _
          (htop _ _ _ _)
      exact this

theorem tr_find_label_if :
  ∀ r s,
  tr_if ce r Sskip Sbreak s →
  ∀ k, find_label lbl s k = none := by
  intro r s H
  cases H with
  | tr_if_intro sl a tmps htop _ =>
      have : nolabel lbl (makeseq (sl ++ makeif a Sskip Sbreak :: [])) := by
        apply makeseq_nolabel
        apply nolabel_list_app
        · exact tr_find_label_top ce lbl (tge := ge0 ce) empty_env PTree.empty Mem.empty _ _ _ _ _
            (htop _ _ _ _)
        · exact ⟨makeif_nolabel lbl _ _ _ (fun _ => rfl) (fun _ => rfl), trivial⟩
      exact this



/- Lean: Rocq's `match_cont` is the one of the section (`prog`, `tge`); here it is stated for
every `p` and `tge` (P16). -/
theorem tr_find_label {p : Csyntax.program} {tge : genv} :
  ∀ s k ts tk
    (_TR : tr_stmt ce s ts)
    (_MC : match_cont p tge ce k tk),
  match Csem.find_label lbl s k with
  | none =>
      find_label lbl ts tk = none
  | some (s', k') =>
      ∃ ts', ∃ tk',
          find_label lbl ts tk = some (ts', tk')
       ∧ tr_stmt ce s' ts'
       ∧ match_cont p tge ce k' tk' :=
  fun _ k _ tk TR MC => trFindLabel TR k tk MC

theorem tr_find_label_ls {p : Csyntax.program} {tge : genv} :
  ∀ s k ts tk
    (_TR : tr_lblstmts ce s ts)
    (_MC : match_cont p tge ce k tk),
  match Csem.find_label_ls lbl s k with
  | none =>
      find_label_ls lbl ts tk = none
  | some (s', k') =>
      ∃ ts', ∃ tk',
          find_label_ls lbl ts tk = some (ts', tk')
       ∧ tr_stmt ce s' ts'
       ∧ match_cont p tge ce k' tk' := by
  intro s k ts tk TR MC
  induction TR using tr_lblstmts.rec (motive_1 := fun _ _ _ => True) generalizing k tk with
  | tr_ls_nil => rfl
  | tr_ls_cons c s ls ts tls hs hls _ ihls =>
      simp only [Csem.find_label_ls, find_label_ls]
      have hx := tr_find_label ce lbl s (Csem.Kseq (Csem.seq_of_labeled_statement ls) k) ts
        (Kseq (seq_of_labeled_statement tls) tk) hs
        (.match_Kseq ce _ k _ tk (tr_seq_of_labeled_statement _ _ _ hls) MC)
      cases hf : Csem.find_label lbl s (Csem.Kseq (Csem.seq_of_labeled_statement ls) k) with
      | some sk =>
          obtain ⟨s', k'⟩ := sk
          rw [hf] at hx
          obtain ⟨ts', tk', ht, htr, hmc⟩ := hx
          simp only [ht]
          exact ⟨ts', tk', rfl, htr, hmc⟩
      | none =>
          rw [hf] at hx
          simp only [hx]
          exact ihls k tk MC
  | _ => trivial

end FIND_LABEL

/-! Anti-stuttering measure -/

/-! There are some stuttering steps in the translation:
- The execution of [Sdo a] where [a] is side-effect free,
  which is three transitions in the source:
<<
    Sdo a, k  --->  a, Kdo k ---> rval v, Kdo k ---> Sskip, k
>>
  but the translation, which is [Sskip], makes no transitions.
- The reduction [Ecomma (Eval v) r2 --> r2].
- The reduction [Eparen (Eval v) --> Eval v] in a [For_effects] context.

The following measure decreases for these stuttering steps. -/

mutual

def esize (a : Csyntax.expr) : Nat :=
  match a with
  | Csyntax.Eloc _ _ _ _ => 1
  | Csyntax.Evar _ _ => 1
  | Csyntax.Ederef r1 _ => (esize r1) + 1
  | Csyntax.Efield l1 _ _ => (esize l1) + 1
  | Csyntax.Eval _ _ => 0
  | Csyntax.Evalof l1 _ => (esize l1) + 1
  | Csyntax.Eaddrof l1 _ => (esize l1) + 1
  | Csyntax.Eunop _ r1 _ => (esize r1) + 1
  | Csyntax.Ebinop _ r1 r2 _ => (esize r1 + esize r2) + 1
  | Csyntax.Ecast r1 _ => (esize r1) + 1
  | Csyntax.Eseqand r1 _ _ => (esize r1) + 1
  | Csyntax.Eseqor r1 _ _ => (esize r1) + 1
  | Csyntax.Econdition r1 _ _ _ => (esize r1) + 1
  | Csyntax.Esizeof _ _ => 1
  | Csyntax.Ealignof _ _ => 1
  | Csyntax.Eassign l1 r2 _ => (esize l1 + esize r2) + 1
  | Csyntax.Eassignop _ l1 r2 _ _ => (esize l1 + esize r2) + 1
  | Csyntax.Epostincr _ l1 _ => (esize l1) + 1
  | Csyntax.Ecomma r1 r2 _ => (esize r1 + esize r2) + 1
  | Csyntax.Ecall r1 rl2 _ => (esize r1 + esizelist rl2) + 1
  | Csyntax.Ebuiltin _ef _ rl _ => (esizelist rl) + 1
  | Csyntax.Eparen r1 _ _ => (esize r1) + 1

def esizelist (el : Csyntax.exprlist) : Nat :=
  match el with
  | Csyntax.Enil => 0
  | Csyntax.Econs r1 rl2 => (esize r1 + esizelist rl2)

end

def measure (st : Csem.state) : Nat :=
  match st with
  | Csem.ExprState _ r _ _ _ => (esize r + 1)
  | Csem.State _ Csyntax.Sskip _ _ _ => 0
  | Csem.State _ (Csyntax.Sdo r) _ _ _ => (esize r + 2)
  | Csem.State _ (Csyntax.Sifthenelse r _ _) _ _ _ => (esize r + 2)
  | _ => 0

theorem leftcontext_size :
  ∀ from_ to C,
  leftcontext from_ to C →
  ∀ e1 e2,
  esize e1 < esize e2 →
  esize (C e1) < esize (C e2) := by
  intro from_ to C hC
  induction hC using leftcontext.rec
    (motive_2 := fun C _ => ∀ e1 e2,
      esize e1 < esize e2 → esizelist (C e1) < esizelist (C e2)) <;>
    (try intro e1 e2 h) <;> simp_all [esize, esizelist] <;> omega

theorem leftcontextlist_size :
  ∀ from_ C,
  leftcontextlist from_ C →
  ∀ e1 e2,
  esize e1 < esize e2 →
  esizelist (C e1) < esizelist (C e2) := by
  intro from_ C hC
  induction hC using leftcontextlist.rec
    (motive_1 := fun _ C _ => ∀ e1 e2,
      esize e1 < esize e2 → esize (C e1) < esize (C e2)) <;>
    (try intro e1 e2 h) <;> simp_all [esize, esizelist] <;> omega

/-! Forward simulation for expressions. -/

theorem tr_val_gen :
  ∀ ce le dst v ty a tmp,
  typeof a = ty →
  (∀ tge e le' m,
      (∀ id, id ∈ tmp → (le' ! id) = (le ! id)) →
      eval_expr tge e le' m a v) →
  tr_expr ce le dst (Csyntax.Eval v ty) (final dst a) a tmp := by
  intro ce le dst v ty a tmp h1 h2
  cases dst with
  | For_val => exact .tr_val_value le v ty a tmp h1 h2
  | For_effects => exact .tr_val_effect le v ty a tmp
  | For_set sd => exact .tr_val_set le sd v ty a a tmp h1 h2



/- Lean: the facts of section PRESERVATION in the form used by the generic simulation proofs
below (stated for any `p`, `tp` related by `match_prog`). -/
private theorem compEnvPreserved {p : Csyntax.program} {tp : Clight.program}
    (h : match_prog p tp) : tp.prog_comp_env = p.prog_comp_env :=
  comp_env_preserved h

private theorem symbolsPreserved {p : Csyntax.program} {tp : Clight.program}
    (h : match_prog p tp) (id : AST.ident) :
    Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
      Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id :=
  symbols_preserved h id

private theorem programSenvEq {p : Csyntax.program} {tp : Clight.program}
    (h : match_prog p tp) :
    (Clight.globalenv tp : Globalenvs.Senv.t) = (Csem.globalenv p : Globalenvs.Senv.t) :=
  (senv_preserved_eq h).symm

private theorem externalCall_preserved {p : Csyntax.program} {tp : Clight.program}
    (h : match_prog p tp)
    {S : ExtSpec} {ef : AST.external_function} {vargs : List val} {m : Mem.mem}
    {t : Events.trace} {vres : val} {m' : Mem.mem} :
    Events.external_call S ef (Csem.globalenv p) vargs m t vres m' ↔
      Events.external_call S ef (Clight.globalenv tp) vargs m t vres m' :=
  externalCall_iff_of_senv_eq (programSenvEq h).symm

private theorem findFunctPreserved {p : Csyntax.program} {tp : Clight.program}
    (h : match_prog p tp) {v : val} {fd : Csyntax.fundef}
    (hfind : Globalenvs.Genv.find_funct (Csem.globalenv p).genv_genv v = some fd) :
    ∃ cu tfd, Globalenvs.Genv.find_funct (Clight.globalenv tp).genv_genv v = some tfd ∧ tr_fundef cu fd tfd ∧
      linkorder cu p :=
  functions_translated h v fd hfind

private theorem typeOfFundefPreserved {p : Csyntax.program} {fd : Csyntax.fundef}
    {tfd : Clight.fundef} (h : tr_fundef p fd tfd) :
    Clight.type_of_fundef tfd = Csyntax.type_of_fundef fd :=
  type_of_fundef_preserved p fd tfd h

private theorem leftcontextSize {kfrom kto : Csem.kind} {C : Csyntax.expr → Csyntax.expr}
    (hC : leftcontext kfrom kto C) : ∀ {e₁ e₂ : Csyntax.expr},
    esize e₁ < esize e₂ → esize (C e₁) < esize (C e₂) :=
  fun h => leftcontext_size _ _ _ hC _ _ h

private theorem trExpr_monotone {ce le dst r sl a tmps}
    (h : tr_expr ce le dst r sl a tmps) :
    ∀ tmps', tmps ⊆ tmps' → tr_expr ce le dst r sl a tmps' :=
  tr_expr_monotone ce _ _ _ _ _ _ h

/- Lean: `list_disjoint` in the pointwise form used below. -/
private theorem ldj {l1 l2 : List AST.ident} (h : list_disjoint l1 l2) :
    ∀ x, x ∈ l1 → x ∉ l2 :=
  fun x hx hy => h x x hx hy rfl


private theorem kseqlistEq (sl : List Clight.statement) (k : cont) :
    Kseqlist sl k =
      Kseqlist sl k := by
  induction sl with
  | nil => rfl
  | cons s sl ih => simp [Kseqlist,
      Kseqlist, ih]

private theorem stateKseqlistAppend (sl₁ sl₂ : List Clight.statement)
    (k : cont) :
    Kseqlist (sl₁ ++ sl₂) k =
      Kseqlist sl₁
        (Kseqlist sl₂ k) := by
  induction sl₁ with
  | nil => rfl
  | cons s sl ih => simp [Kseqlist, ih]

/- Lean: Translation of an already computed source value to any destination. -/
private theorem trValGen {ce : composite_env} {le : temp_env} {dst : destination}
    {v : val} {ty : type} {a : Clight.expr} {tmps : List AST.ident}
    (hty : a.typeof = ty)
    (heval : ∀ tge e le' m,
      (∀ id, id ∈ tmps → le'.get id = le.get id) →
      Clight.eval_expr tge e le' m a v) :
    tr_expr ce le dst (.Eval v ty) (final dst a) a tmps := by
  cases dst with
  | For_val => exact .tr_val_value le v ty a tmps hty heval
  | For_effects => exact .tr_val_effect le v ty a tmps
  | For_set sd => exact .tr_val_set le sd v ty a a tmps hty heval

/- Lean: The disjunction required by the expression fragment of the forward
simulation: either the target performs at least one step, or the source
measure strictly decreases while the target stutters. -/
private def EstepSimulationResult (S : ExtSpec) (tge : genv)
    (p : Csyntax.program) (source source' : Csem.state)
    (target : Clight.state) (trace : Events.trace) : Prop :=
  ∃ target',
    (plus (fun g => step1 g S) tge target trace target' ∨
      (star (fun g => step1 g S) tge target trace target' ∧
        measure source' < measure source)) ∧
    match_states p tge source' target'

/- Lean: The `step_expr` family of `estepSimulation`.  It is the stuttering case:
the target state is unchanged while the non-value source expression becomes a
value, strictly decreasing `measure`. -/
private theorem estepSimulationExpr {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {r : Csyntax.expr} {k : Csem.cont} {e : Csem.env} {m : Mem.mem}
    {v : val} {ty : type}
    (heval : eval_simple_rvalue (Csem.globalenv p) e m r v)
    (hnotval : match r with | .Eval _ _ => False | _ => True)
    (hty : ty = r.typeof)
    {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f r k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f r k e m) (.ExprState f (.Eval v ty) k e m)
      target Events.E0 := by
  cases hmatch with
  | match_exprstates f r k e m tf sl tk le dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      have htop := htop.tr
      cases htop with
      | tr_top_val_val => exact False.elim hnotval
      | tr_top_base dst r sl a tmps htr =>
          have hce : (Clight.globalenv tp).genv_cenv =
              (Csem.globalenv p).genv_cenv := by
            simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
          have hsym : ∀ id,
              Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
                Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
            intro id
            exact symbolsPreserved hprog id
          have hs := trSimpleRvalue hce hsym heval htr
          cases dst with
          | For_val =>
              rcases hs with ⟨rfl, haty, haeval⟩
              refine ⟨.State tf .Sskip tk e le m, Or.inr ⟨?_, ?_⟩, ?_⟩
              · exact .star_refl _
              · cases r <;> simp_all [measure, esize] <;> omega
              · exact .match_exprstates f (.Eval v ty) k e m tf [] tk le .For_val a tmps cu hlink hfun
                  ⟨.tr_top_val_val v ty a tmps (haty.symm.trans hty.symm) haeval, hpos⟩ hcont
          | For_effects =>
              have hsl : sl = [] := hs
              subst sl
              refine ⟨.State tf .Sskip tk e le m, Or.inr ⟨?_, ?_⟩, ?_⟩
              · exact .star_refl _
              · cases r <;> simp_all [measure, esize] <;> omega
              · exact .match_exprstates f (.Eval v ty) k e m tf [] tk le .For_effects a tmps cu hlink hfun
                  ⟨.tr_top_base .For_effects (.Eval v ty) [] a tmps
                    (.tr_val_effect le v ty a tmps), hpos⟩ hcont
          | For_set sd => cases hcont

/- Lean: The `step_comma` family: the translated left operand emits no statements,
so the target can stutter while the source discards it. -/
private theorem estepSimulationComma {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {r1 r2 : Csyntax.expr} {ty : type}
    {k : Csem.cont} {e : Csem.env} {m : Mem.mem} {v : val}
    (hC : leftcontext .RV .RV C)
    (heval : eval_simple_rvalue (Csem.globalenv p) e m r1 v)
    (hty : ty = r2.typeof) {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Ecomma r1 r2 ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Ecomma r1 r2 ty)) k e m)
      (.ExprState f (C r2) k e m) target Events.E0 := by
  cases hmatch with
  | match_exprstates f source k e m tf sl tk le dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner
          case tr_comma sl1 a1 tmps1 sl2 tmps2 hdis hleft hright hi1 hi2 =>
            have hce : (Clight.globalenv tp).genv_cenv =
                (Csem.globalenv p).genv_cenv := by
              simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
            have hsym : ∀ id,
                Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
                  Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
              intro id
              exact symbolsPreserved hprog id
            have hnil : sl1 = [] :=
              trSimpleRvalue hce hsym heval hleft
            subst sl1
            have hrightFull := trExpr_monotone hright innerTmps hi2
            have hnext := hplug le m r2 sl2
              hrightFull (fun _ _ => rfl) (by simpa [Csyntax.typeof] using hty.symm)
            refine ⟨.State tf .Sskip (Kseqlist sl tk) e le m,
              Or.inr ⟨.star_refl _, ?_⟩, ?_⟩
            · have hsiz := leftcontextSize hC (e₁ := r2)
                  (e₂ := .Ecomma r1 r2 ty) (by simp [esize]; omega)
              simpa [measure] using Nat.add_lt_add_right hsiz 1
            · simpa [hsl, List.append_assoc] using
                match_states.match_exprstates f (C r2) k e m tf (sl2 ++ suffix) tk le dst a tmps cu hlink
                  hfun ⟨hnext, hpos⟩ hcont

/- Lean: The `step_paren` family.  Value-producing destinations execute the
temporary assignment introduced by translation; an effects-only destination
stutters and strictly decreases the source expression measure. -/
private theorem estepSimulationParen {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {r : Csyntax.expr} {tycast ty : type}
    {k : Csem.cont} {e : Csem.env} {m : Mem.mem} {v1 v : val}
    (hC : leftcontext .RV .RV C)
    (heval : eval_simple_rvalue (Csem.globalenv p) e m r v1)
    (hcast : sem_cast v1 r.typeof tycast m = some v)
    {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Eparen r tycast ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Eparen r tycast ty)) k e m)
      (.ExprState f (C (.Eval v ty)) k e m) target Events.E0 := by
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      have hce : (Clight.globalenv tp).genv_cenv =
          (Csem.globalenv p).genv_cenv := by
        simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
      have hsym : ∀ id,
          Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
            Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
        intro id
        exact symbolsPreserved hprog id
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner with
          | tr_paren_val _ _ _ _ a1 t _ hbody ht =>
              rcases trSimpleRvalue hce hsym heval hbody with
                ⟨b, rfl, haty, haeval⟩
              have htpos : 0 < t := hpos t (hincl ht)
              have hval : tr_expr cu.prog_comp_env (baseLe.set t v) .For_val
                  (.Eval v ty) [] (.Etempvar t ty) innerTmps :=
                trValGen rfl (fun _ _ le' _ hagree =>
                  .eval_Etempvar t ty v (by
                    rw [hagree t ht]
                    exact Maps.PTree.gss _ htpos v baseLe))
              have hnext := hplug (baseLe.set t v) m (.Eval v ty) [] hval
                (by
                  intro id hid
                  apply Maps.PTree.gso
                  intro heq
                  subst id
                  exact hid ht)
                rfl
              refine ⟨.State tf .Sskip
                  (Kseqlist suffix tk) e (baseLe.set t v) m,
                Or.inl ?_, ?_⟩
              · have hs1 : step1 (Clight.globalenv tp) S
                    (.State tf .Sskip
                      (.Kseq (.Sset t (.Ecast b tycast))
                        (Kseqlist suffix tk)) e baseLe m) Events.E0
                    (.State tf (.Sset t (.Ecast b tycast))
                      (Kseqlist suffix tk) e baseLe m) :=
                  step.step_skip_seq tf
                    (.Sset t (.Ecast b tycast))
                    (Kseqlist suffix tk) e baseLe m
                have hs2 : step1 (Clight.globalenv tp) S
                    (.State tf (.Sset t (.Ecast b tycast))
                      (Kseqlist suffix tk) e baseLe m) Events.E0
                    (.State tf .Sskip (Kseqlist suffix tk)
                      e (baseLe.set t v) m) :=
                  step.step_set tf t (.Ecast b tycast)
                    (Kseqlist suffix tk) e baseLe m v
                    (.eval_Ecast b tycast v1 v
                      haeval (by rw [← haty]; exact hcast))
                simpa [hsl, do_set, Events.E0, Kseqlist] using
                  plus_two' hs1 hs2
              · exact match_states.match_exprstates f (C (.Eval v ty)) k e m tf suffix tk
                  (baseLe.set t v) dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont
          | tr_paren_effects _ _ _ _ _ _ any hbody =>
              have hnil : pfx = [] := trSimpleRvalue hce hsym heval hbody
              subst pfx
              have hsuffix : sl = suffix := by simpa using hsl
              subst sl
              have hval : tr_expr cu.prog_comp_env baseLe .For_effects
                  (.Eval v ty) [] innerA innerTmps :=
                .tr_val_effect baseLe v ty innerA innerTmps
              have hnext := hplug baseLe m (.Eval v ty) [] hval
                (fun _ _ => rfl) rfl
              refine ⟨.State tf .Sskip
                  (Kseqlist suffix tk) e baseLe m,
                Or.inr ⟨.star_refl _, ?_⟩, ?_⟩
              · have hsiz := leftcontextSize hC (e₁ := .Eval v ty)
                    (e₂ := .Eparen r tycast ty) (by simp [esize])
                simpa [measure] using Nat.add_lt_add_right hsiz 1
              · exact match_states.match_exprstates f (C (.Eval v ty)) k e m tf suffix tk baseLe
                  dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont
          | tr_paren_set temp sd _ _ _ _ _ _ any hbody ht =>
              rcases trSimpleRvalue hce hsym heval hbody with
                ⟨b, rfl, haty, haeval⟩
              have htpos : 0 < temp := hpos temp (hincl ht)
              have hval : tr_expr cu.prog_comp_env (baseLe.set temp v) (.For_set sd)
                  (.Eval v ty) (do_set sd (.Etempvar temp ty)) innerA innerTmps :=
                .tr_val_set (baseLe.set temp v) sd v ty (.Etempvar temp ty)
                  innerA innerTmps rfl (fun _ _ le' _ hagree =>
                    .eval_Etempvar temp ty v (by
                      rw [hagree temp ht]
                      exact Maps.PTree.gss _ htpos v baseLe))
              have hnext := hplug (baseLe.set temp v) m (.Eval v ty)
                (do_set sd (.Etempvar temp ty)) hval
                (by
                  intro id hid
                  apply Maps.PTree.gso
                  intro heq
                  subst id
                  exact hid ht)
                rfl
              refine ⟨.State tf .Sskip
                  (Kseqlist
                    (do_set sd (.Etempvar temp ty) ++ suffix) tk)
                  e (baseLe.set temp v) m, Or.inl ?_, ?_⟩
              · have hs1 : step1 (Clight.globalenv tp) S
                    (.State tf .Sskip
                      (.Kseq (.Sset temp (.Ecast b tycast))
                        (Kseqlist
                          (do_set sd (.Etempvar temp ty) ++ suffix) tk))
                      e baseLe m) Events.E0
                    (.State tf (.Sset temp (.Ecast b tycast))
                      (Kseqlist
                        (do_set sd (.Etempvar temp ty) ++ suffix) tk)
                      e baseLe m) :=
                  step.step_skip_seq tf
                    (.Sset temp (.Ecast b tycast))
                    (Kseqlist
                      (do_set sd (.Etempvar temp ty) ++ suffix) tk)
                    e baseLe m
                have hs2 : step1 (Clight.globalenv tp) S
                    (.State tf (.Sset temp (.Ecast b tycast))
                      (Kseqlist
                        (do_set sd (.Etempvar temp ty) ++ suffix) tk)
                      e baseLe m) Events.E0
                    (.State tf .Sskip
                      (Kseqlist
                        (do_set sd (.Etempvar temp ty) ++ suffix) tk)
                      e (baseLe.set temp v) m) :=
                  step.step_set tf temp (.Ecast b tycast)
                    (Kseqlist
                      (do_set sd (.Etempvar temp ty) ++ suffix) tk)
                    e baseLe m v
                    (.eval_Ecast b tycast v1 v
                      haeval (by rw [← haty]; exact hcast))
                simpa [hsl, do_set, Events.E0, Kseqlist] using
                  plus_two' hs1 hs2
              · simpa using match_states.match_exprstates f (C (.Eval v ty)) k e m tf
                  (do_set sd (.Etempvar temp ty) ++ suffix) tk (baseLe.set temp v)
                  dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont

private theorem estepSimulationSeqandTrue {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {r1 r2 : Csyntax.expr} {ty : type}
    {k : Csem.cont} {e : Csem.env} {m : Mem.mem} {v : val}
    (hC : leftcontext .RV .RV C)
    (heval : eval_simple_rvalue (Csem.globalenv p) e m r1 v)
    (hbool : bool_val v r1.typeof m = some true)
    {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Eseqand r1 r2 ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Eseqand r1 r2 ty)) k e m)
      (.ExprState f (C (.Eparen r2 type_bool ty)) k e m) target Events.E0 := by
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      have hce : (Clight.globalenv tp).genv_cenv =
          (Csem.globalenv p).genv_cenv := by
        simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
      have hsym : ∀ id,
          Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
            Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
        intro id
        exact symbolsPreserved hprog id
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner with
          | tr_seqand_val _ _ _ _ a1 tmps1 t sl2 a2 tmps2 _ hleft hright
              hdis hi1 hi2 ht =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hskip : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (makeif a1 (makeseq sl2)
                      (.Sset t (.Econst_int 0 ty)))
                      (Kseqlist suffix tk)) e baseLe m) Events.E0
                  (.State tf (makeif a1 (makeseq sl2)
                    (.Sset t (.Econst_int 0 ty)))
                    (Kseqlist suffix tk) e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hif := stepMakeif S (Clight.globalenv tp) tf a1
                (makeseq sl2) (.Sset t (.Econst_int 0 ty))
                (Kseqlist suffix tk) e baseLe m v true
                heval1 (by rw [← hty1]; exact hbool)
              have hpush := pushSeq S (Clight.globalenv tp) tf sl2
                (Kseqlist suffix tk) e baseLe m
              rw [kseqlistEq] at hpush
              rw [← stateKseqlistAppend sl2 suffix tk] at hpush
              have hsteps : plus (fun g => step1 g S) (Clight.globalenv tp)
                  (.State tf .Sskip (Kseqlist sl tk)
                    e baseLe m) Events.E0
                  (.State tf .Sskip
                    (Kseqlist (sl2 ++ suffix) tk)
                    e baseLe m) := by
                simpa [hsl, Events.E0, Kseqlist] using
                  plus_star_trans' (plus_left_app hskip hif) hpush
              have hright' := trExpr_monotone hright innerTmps hi2
              have hparen : tr_expr cu.prog_comp_env baseLe .For_val
                  (.Eparen r2 type_bool ty) sl2 (.Etempvar t ty) innerTmps :=
                .tr_paren_val baseLe r2 type_bool ty sl2 a2 t innerTmps hright' ht
              have hnext := hplug baseLe m (.Eparen r2 type_bool ty) sl2
                hparen (fun _ _ => rfl) rfl
              exact ⟨_, Or.inl hsteps,
                match_states.match_exprstates f (C (.Eparen r2 type_bool ty)) k e m tf
                  (sl2 ++ suffix) tk baseLe dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont⟩
          | tr_seqand_effects _ _ _ _ a1 tmps1 sl2 a2 tmps2 _ _ hleft hright
              hdis hi1 hi2 =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hskip : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (makeif a1 (makeseq sl2) .Sskip)
                      (Kseqlist suffix tk)) e baseLe m) Events.E0
                  (.State tf (makeif a1 (makeseq sl2) .Sskip)
                    (Kseqlist suffix tk) e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hif := stepMakeif S (Clight.globalenv tp) tf a1
                (makeseq sl2) .Sskip
                (Kseqlist suffix tk) e baseLe m v true
                heval1 (by rw [← hty1]; exact hbool)
              have hpush := pushSeq S (Clight.globalenv tp) tf sl2
                (Kseqlist suffix tk) e baseLe m
              rw [kseqlistEq] at hpush
              rw [← stateKseqlistAppend sl2 suffix tk] at hpush
              have hsteps : plus (fun g => step1 g S) (Clight.globalenv tp)
                  (.State tf .Sskip (Kseqlist sl tk)
                    e baseLe m) Events.E0
                  (.State tf .Sskip
                    (Kseqlist (sl2 ++ suffix) tk)
                    e baseLe m) := by
                simpa [hsl, Events.E0, Kseqlist] using
                  plus_star_trans' (plus_left_app hskip hif) hpush
              have hright' := trExpr_monotone hright innerTmps hi2
              have hparen : tr_expr cu.prog_comp_env baseLe .For_effects
                  (.Eparen r2 type_bool ty) sl2 innerA innerTmps :=
                .tr_paren_effects baseLe r2 type_bool ty sl2 a2 innerTmps innerA hright'
              have hnext := hplug baseLe m (.Eparen r2 type_bool ty) sl2
                hparen (fun _ _ => rfl) rfl
              exact ⟨_, Or.inl hsteps,
                match_states.match_exprstates f (C (.Eparen r2 type_bool ty)) k e m tf
                  (sl2 ++ suffix) tk baseLe dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont⟩
          | tr_seqand_set sd _ _ _ _ a1 tmps1 t sl2 a2 tmps2 _ _ hleft hright
              hdis hi1 hi2 ht =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hskip : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (makeif a1 (makeseq sl2)
                      (makeseq (do_set sd (.Econst_int 0 ty))))
                      (Kseqlist suffix tk)) e baseLe m) Events.E0
                  (.State tf (makeif a1 (makeseq sl2)
                    (makeseq (do_set sd (.Econst_int 0 ty))))
                    (Kseqlist suffix tk) e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hif := stepMakeif S (Clight.globalenv tp) tf a1
                (makeseq sl2) (makeseq (do_set sd (.Econst_int 0 ty)))
                (Kseqlist suffix tk) e baseLe m v true
                heval1 (by rw [← hty1]; exact hbool)
              have hpush := pushSeq S (Clight.globalenv tp) tf sl2
                (Kseqlist suffix tk) e baseLe m
              rw [kseqlistEq] at hpush
              rw [← stateKseqlistAppend sl2 suffix tk] at hpush
              have hsteps : plus (fun g => step1 g S) (Clight.globalenv tp)
                  (.State tf .Sskip (Kseqlist sl tk)
                    e baseLe m) Events.E0
                  (.State tf .Sskip
                    (Kseqlist (sl2 ++ suffix) tk)
                    e baseLe m) := by
                simpa [hsl, Events.E0, Kseqlist] using
                  plus_star_trans' (plus_left_app hskip hif) hpush
              have hright' := trExpr_monotone hright innerTmps hi2
              have hparen : tr_expr cu.prog_comp_env baseLe (.For_set sd)
                  (.Eparen r2 type_bool ty) sl2 innerA innerTmps :=
                .tr_paren_set baseLe t sd r2 type_bool ty sl2 a2 innerTmps innerA
                  hright' ht
              have hnext := hplug baseLe m (.Eparen r2 type_bool ty) sl2
                hparen (fun _ _ => rfl) rfl
              exact ⟨_, Or.inl hsteps,
                match_states.match_exprstates f (C (.Eparen r2 type_bool ty)) k e m tf
                  (sl2 ++ suffix) tk baseLe dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont⟩


private theorem estepSimulationSeqandFalse {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {r1 r2 : Csyntax.expr} {ty : type}
    {k : Csem.cont} {e : Csem.env} {m : Mem.mem} {v : val}
    (hC : leftcontext .RV .RV C)
    (heval : eval_simple_rvalue (Csem.globalenv p) e m r1 v)
    (hbool : bool_val v r1.typeof m = some false)
    {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Eseqand r1 r2 ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Eseqand r1 r2 ty)) k e m)
      (.ExprState f (C (.Eval (.Vint 0) ty)) k e m) target Events.E0 := by
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      have hce : (Clight.globalenv tp).genv_cenv =
          (Csem.globalenv p).genv_cenv := by
        simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
      have hsym : ∀ id,
          Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
            Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
        intro id
        exact symbolsPreserved hprog id
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner with
          | tr_seqand_val _ _ _ _ a1 tmps1 t sl2 a2 tmps2 _ hleft hright
              hdis hi1 hi2 ht =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hskip : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (makeif a1 (makeseq sl2)
                      (.Sset t (.Econst_int 0 ty)))
                      (Kseqlist suffix tk)) e baseLe m) Events.E0
                  (.State tf (makeif a1 (makeseq sl2)
                    (.Sset t (.Econst_int 0 ty)))
                    (Kseqlist suffix tk) e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hif := stepMakeif S (Clight.globalenv tp) tf a1
                (makeseq sl2) (.Sset t (.Econst_int 0 ty))
                (Kseqlist suffix tk) e baseLe m v false
                heval1 (by rw [← hty1]; exact hbool)
              have hset : step1 (Clight.globalenv tp) S
                  (.State tf (.Sset t (.Econst_int 0 ty))
                    (Kseqlist suffix tk) e baseLe m) Events.E0
                  (.State tf .Sskip (Kseqlist suffix tk)
                    e (baseLe.set t (.Vint 0)) m) :=
                .step_set tf t (.Econst_int 0 ty) _ e baseLe m (.Vint 0)
                  (.eval_Econst_int 0 ty)
              have hsteps : plus (fun g => step1 g S) (Clight.globalenv tp)
                  (.State tf .Sskip (Kseqlist sl tk)
                    e baseLe m) Events.E0
                  (.State tf .Sskip (Kseqlist suffix tk)
                    e (baseLe.set t (.Vint 0)) m) := by
                simpa [hsl, Events.E0, Kseqlist] using
                  plus_star_trans' (plus_left_app hskip hif) (star_one' hset)
              have htpos := hpos t (hincl ht)
              have hval : tr_expr cu.prog_comp_env (baseLe.set t (.Vint 0))
                  .For_val (.Eval (.Vint 0) ty) [] (.Etempvar t ty)
                  innerTmps :=
                trValGen rfl (fun _ _ le' _ hagree =>
                  .eval_Etempvar t ty (.Vint 0) (by
                    rw [hagree t ht]
                    exact Maps.PTree.gss _ htpos (.Vint 0) baseLe))
              have hnext := hplug (baseLe.set t (.Vint 0)) m
                (.Eval (.Vint 0) ty) [] hval
                (by
                  intro id hid
                  apply Maps.PTree.gso
                  intro heq
                  subst id
                  exact hid ht)
                rfl
              exact ⟨_, Or.inl hsteps,
                match_states.match_exprstates f (C (.Eval (.Vint 0) ty)) k e m tf suffix tk
                  (baseLe.set t (.Vint 0)) dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont⟩
          | tr_seqand_effects _ _ _ _ a1 tmps1 sl2 a2 tmps2 _ _ hleft hright
              hdis hi1 hi2 =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hskip : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (makeif a1 (makeseq sl2) .Sskip)
                      (Kseqlist suffix tk)) e baseLe m) Events.E0
                  (.State tf (makeif a1 (makeseq sl2) .Sskip)
                    (Kseqlist suffix tk) e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hif := stepMakeif S (Clight.globalenv tp) tf a1
                (makeseq sl2) .Sskip
                (Kseqlist suffix tk) e baseLe m v false
                heval1 (by rw [← hty1]; exact hbool)
              have hsteps : plus (fun g => step1 g S) (Clight.globalenv tp)
                  (.State tf .Sskip (Kseqlist sl tk)
                    e baseLe m) Events.E0
                  (.State tf .Sskip (Kseqlist suffix tk)
                    e baseLe m) := by
                simpa [hsl, Events.E0, Kseqlist] using
                  plus_left_app hskip hif
              have hval : tr_expr cu.prog_comp_env baseLe .For_effects
                  (.Eval (.Vint 0) ty) [] innerA innerTmps :=
                .tr_val_effect baseLe (.Vint 0) ty innerA innerTmps
              have hnext := hplug baseLe m (.Eval (.Vint 0) ty) [] hval
                (fun _ _ => rfl) rfl
              exact ⟨_, Or.inl hsteps,
                match_states.match_exprstates f (C (.Eval (.Vint 0) ty)) k e m tf suffix tk
                  baseLe dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont⟩
          | tr_seqand_set sd _ _ _ _ a1 tmps1 t sl2 a2 tmps2 _ _ hleft hright
              hdis hi1 hi2 ht =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hskip : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (makeif a1 (makeseq sl2)
                      (makeseq (do_set sd (.Econst_int 0 ty))))
                      (Kseqlist suffix tk)) e baseLe m) Events.E0
                  (.State tf (makeif a1 (makeseq sl2)
                    (makeseq (do_set sd (.Econst_int 0 ty))))
                    (Kseqlist suffix tk) e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hif := stepMakeif S (Clight.globalenv tp) tf a1
                (makeseq sl2) (makeseq (do_set sd (.Econst_int 0 ty)))
                (Kseqlist suffix tk) e baseLe m v false
                heval1 (by rw [← hty1]; exact hbool)
              have hpush := pushSeq S (Clight.globalenv tp) tf
                (do_set sd (.Econst_int 0 ty))
                (Kseqlist suffix tk) e baseLe m
              rw [kseqlistEq] at hpush
              rw [← stateKseqlistAppend
                (do_set sd (.Econst_int 0 ty)) suffix tk] at hpush
              have hsteps : plus (fun g => step1 g S) (Clight.globalenv tp)
                  (.State tf .Sskip (Kseqlist sl tk)
                    e baseLe m) Events.E0
                  (.State tf .Sskip
                    (Kseqlist
                      (do_set sd (.Econst_int 0 ty) ++ suffix) tk)
                    e baseLe m) := by
                simpa [hsl, Events.E0, Kseqlist] using
                  plus_star_trans' (plus_left_app hskip hif) hpush
              have hval : tr_expr cu.prog_comp_env baseLe (.For_set sd)
                  (.Eval (.Vint 0) ty) (do_set sd (.Econst_int 0 ty))
                  innerA innerTmps :=
                .tr_val_set baseLe sd (.Vint 0) ty (.Econst_int 0 ty) innerA
                  innerTmps rfl (fun _ _ _ _ _ => .eval_Econst_int 0 ty)
              have hnext := hplug baseLe m (.Eval (.Vint 0) ty)
                (do_set sd (.Econst_int 0 ty)) hval (fun _ _ => rfl) rfl
              exact ⟨_, Or.inl hsteps,
                match_states.match_exprstates f (C (.Eval (.Vint 0) ty)) k e m tf
                  (do_set sd (.Econst_int 0 ty) ++ suffix) tk baseLe
                  dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont⟩


private theorem estepSimulationSeqorTrue {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {r1 r2 : Csyntax.expr} {ty : type}
    {k : Csem.cont} {e : Csem.env} {m : Mem.mem} {v : val}
    (hC : leftcontext .RV .RV C)
    (heval : eval_simple_rvalue (Csem.globalenv p) e m r1 v)
    (hbool : bool_val v r1.typeof m = some true)
    {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Eseqor r1 r2 ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Eseqor r1 r2 ty)) k e m)
      (.ExprState f (C (.Eval (.Vint 1) ty)) k e m) target Events.E0 := by
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      have hce : (Clight.globalenv tp).genv_cenv =
          (Csem.globalenv p).genv_cenv := by
        simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
      have hsym : ∀ id,
          Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
            Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
        intro id
        exact symbolsPreserved hprog id
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner with
          | tr_seqor_val _ _ _ _ a1 tmps1 t sl2 a2 tmps2 _ hleft hright
              hdis hi1 hi2 ht =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hskip : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (makeif a1 (.Sset t (.Econst_int 1 ty))
                      (makeseq sl2))
                      (Kseqlist suffix tk)) e baseLe m) Events.E0
                  (.State tf (makeif a1 (.Sset t (.Econst_int 1 ty))
                    (makeseq sl2))
                    (Kseqlist suffix tk) e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hif := stepMakeif S (Clight.globalenv tp) tf a1
                (.Sset t (.Econst_int 1 ty)) (makeseq sl2)
                (Kseqlist suffix tk) e baseLe m v true
                heval1 (by rw [← hty1]; exact hbool)
              have hset : step1 (Clight.globalenv tp) S
                  (.State tf (.Sset t (.Econst_int 1 ty))
                    (Kseqlist suffix tk) e baseLe m) Events.E0
                  (.State tf .Sskip (Kseqlist suffix tk)
                    e (baseLe.set t (.Vint 1)) m) :=
                .step_set tf t (.Econst_int 1 ty) _ e baseLe m (.Vint 1)
                  (.eval_Econst_int 1 ty)
              have hsteps : plus (fun g => step1 g S) (Clight.globalenv tp)
                  (.State tf .Sskip (Kseqlist sl tk)
                    e baseLe m) Events.E0
                  (.State tf .Sskip (Kseqlist suffix tk)
                    e (baseLe.set t (.Vint 1)) m) := by
                simpa [hsl, Events.E0, Kseqlist] using
                  plus_star_trans' (plus_left_app hskip hif) (star_one' hset)
              have htpos := hpos t (hincl ht)
              have hval : tr_expr cu.prog_comp_env (baseLe.set t (.Vint 1))
                  .For_val (.Eval (.Vint 1) ty) [] (.Etempvar t ty)
                  innerTmps :=
                trValGen rfl (fun _ _ le' _ hagree =>
                  .eval_Etempvar t ty (.Vint 1) (by
                    rw [hagree t ht]
                    exact Maps.PTree.gss _ htpos (.Vint 1) baseLe))
              have hnext := hplug (baseLe.set t (.Vint 1)) m
                (.Eval (.Vint 1) ty) [] hval
                (by
                  intro id hid
                  apply Maps.PTree.gso
                  intro heq
                  subst id
                  exact hid ht)
                rfl
              exact ⟨_, Or.inl hsteps,
                match_states.match_exprstates f (C (.Eval (.Vint 1) ty)) k e m tf suffix tk
                  (baseLe.set t (.Vint 1)) dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont⟩
          | tr_seqor_effects _ _ _ _ a1 tmps1 sl2 a2 tmps2 _ _ hleft hright
              hdis hi1 hi2 =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hskip : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (makeif a1 .Sskip (makeseq sl2))
                      (Kseqlist suffix tk)) e baseLe m) Events.E0
                  (.State tf (makeif a1 .Sskip (makeseq sl2))
                    (Kseqlist suffix tk) e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hif := stepMakeif S (Clight.globalenv tp) tf a1
                .Sskip (makeseq sl2)
                (Kseqlist suffix tk) e baseLe m v true
                heval1 (by rw [← hty1]; exact hbool)
              have hsteps : plus (fun g => step1 g S) (Clight.globalenv tp)
                  (.State tf .Sskip (Kseqlist sl tk)
                    e baseLe m) Events.E0
                  (.State tf .Sskip (Kseqlist suffix tk)
                    e baseLe m) := by
                simpa [hsl, Events.E0, Kseqlist] using
                  plus_left_app hskip hif
              have hval : tr_expr cu.prog_comp_env baseLe .For_effects
                  (.Eval (.Vint 1) ty) [] innerA innerTmps :=
                .tr_val_effect baseLe (.Vint 1) ty innerA innerTmps
              have hnext := hplug baseLe m (.Eval (.Vint 1) ty) [] hval
                (fun _ _ => rfl) rfl
              exact ⟨_, Or.inl hsteps,
                match_states.match_exprstates f (C (.Eval (.Vint 1) ty)) k e m tf suffix tk
                  baseLe dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont⟩
          | tr_seqor_set sd _ _ _ _ a1 tmps1 t sl2 a2 tmps2 _ _ hleft hright
              hdis hi1 hi2 ht =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hskip : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (makeif a1 (makeseq (do_set sd (.Econst_int 1 ty)))
                      (makeseq sl2))
                      (Kseqlist suffix tk)) e baseLe m) Events.E0
                  (.State tf (makeif a1 (makeseq (do_set sd (.Econst_int 1 ty)))
                    (makeseq sl2))
                    (Kseqlist suffix tk) e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hif := stepMakeif S (Clight.globalenv tp) tf a1
                (makeseq (do_set sd (.Econst_int 1 ty))) (makeseq sl2)
                (Kseqlist suffix tk) e baseLe m v true
                heval1 (by rw [← hty1]; exact hbool)
              have hpush := pushSeq S (Clight.globalenv tp) tf
                (do_set sd (.Econst_int 1 ty))
                (Kseqlist suffix tk) e baseLe m
              rw [kseqlistEq] at hpush
              rw [← stateKseqlistAppend
                (do_set sd (.Econst_int 1 ty)) suffix tk] at hpush
              have hsteps : plus (fun g => step1 g S) (Clight.globalenv tp)
                  (.State tf .Sskip (Kseqlist sl tk)
                    e baseLe m) Events.E0
                  (.State tf .Sskip
                    (Kseqlist
                      (do_set sd (.Econst_int 1 ty) ++ suffix) tk)
                    e baseLe m) := by
                simpa [hsl, Events.E0, Kseqlist] using
                  plus_star_trans' (plus_left_app hskip hif) hpush
              have hval : tr_expr cu.prog_comp_env baseLe (.For_set sd)
                  (.Eval (.Vint 1) ty) (do_set sd (.Econst_int 1 ty))
                  innerA innerTmps :=
                .tr_val_set baseLe sd (.Vint 1) ty (.Econst_int 1 ty) innerA
                  innerTmps rfl (fun _ _ _ _ _ => .eval_Econst_int 1 ty)
              have hnext := hplug baseLe m (.Eval (.Vint 1) ty)
                (do_set sd (.Econst_int 1 ty)) hval (fun _ _ => rfl) rfl
              exact ⟨_, Or.inl hsteps,
                match_states.match_exprstates f (C (.Eval (.Vint 1) ty)) k e m tf
                  (do_set sd (.Econst_int 1 ty) ++ suffix) tk baseLe
                  dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont⟩


private theorem estepSimulationSeqorFalse {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {r1 r2 : Csyntax.expr} {ty : type}
    {k : Csem.cont} {e : Csem.env} {m : Mem.mem} {v : val}
    (hC : leftcontext .RV .RV C)
    (heval : eval_simple_rvalue (Csem.globalenv p) e m r1 v)
    (hbool : bool_val v r1.typeof m = some false)
    {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Eseqor r1 r2 ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Eseqor r1 r2 ty)) k e m)
      (.ExprState f (C (.Eparen r2 type_bool ty)) k e m) target Events.E0 := by
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      have hce : (Clight.globalenv tp).genv_cenv =
          (Csem.globalenv p).genv_cenv := by
        simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
      have hsym : ∀ id,
          Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
            Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
        intro id
        exact symbolsPreserved hprog id
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner with
          | tr_seqor_val _ _ _ _ a1 tmps1 t sl2 a2 tmps2 _ hleft hright
              hdis hi1 hi2 ht =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hskip : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (makeif a1 (.Sset t (.Econst_int 1 ty))
                      (makeseq sl2))
                      (Kseqlist suffix tk)) e baseLe m) Events.E0
                  (.State tf (makeif a1 (.Sset t (.Econst_int 1 ty))
                    (makeseq sl2))
                    (Kseqlist suffix tk) e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hif := stepMakeif S (Clight.globalenv tp) tf a1
                (.Sset t (.Econst_int 1 ty)) (makeseq sl2)
                (Kseqlist suffix tk) e baseLe m v false
                heval1 (by rw [← hty1]; exact hbool)
              have hpush := pushSeq S (Clight.globalenv tp) tf sl2
                (Kseqlist suffix tk) e baseLe m
              rw [kseqlistEq] at hpush
              rw [← stateKseqlistAppend sl2 suffix tk] at hpush
              have hsteps : plus (fun g => step1 g S) (Clight.globalenv tp)
                  (.State tf .Sskip (Kseqlist sl tk)
                    e baseLe m) Events.E0
                  (.State tf .Sskip
                    (Kseqlist (sl2 ++ suffix) tk)
                    e baseLe m) := by
                simpa [hsl, Events.E0, Kseqlist] using
                  plus_star_trans' (plus_left_app hskip hif) hpush
              have hright' := trExpr_monotone hright innerTmps hi2
              have hparen : tr_expr cu.prog_comp_env baseLe .For_val
                  (.Eparen r2 type_bool ty) sl2 (.Etempvar t ty) innerTmps :=
                .tr_paren_val baseLe r2 type_bool ty sl2 a2 t innerTmps hright' ht
              have hnext := hplug baseLe m (.Eparen r2 type_bool ty) sl2
                hparen (fun _ _ => rfl) rfl
              exact ⟨_, Or.inl hsteps,
                match_states.match_exprstates f (C (.Eparen r2 type_bool ty)) k e m tf
                  (sl2 ++ suffix) tk baseLe dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont⟩
          | tr_seqor_effects _ _ _ _ a1 tmps1 sl2 a2 tmps2 _ _ hleft hright
              hdis hi1 hi2 =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hskip : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (makeif a1 .Sskip (makeseq sl2))
                      (Kseqlist suffix tk)) e baseLe m) Events.E0
                  (.State tf (makeif a1 .Sskip (makeseq sl2))
                    (Kseqlist suffix tk) e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hif := stepMakeif S (Clight.globalenv tp) tf a1
                .Sskip (makeseq sl2)
                (Kseqlist suffix tk) e baseLe m v false
                heval1 (by rw [← hty1]; exact hbool)
              have hpush := pushSeq S (Clight.globalenv tp) tf sl2
                (Kseqlist suffix tk) e baseLe m
              rw [kseqlistEq] at hpush
              rw [← stateKseqlistAppend sl2 suffix tk] at hpush
              have hsteps : plus (fun g => step1 g S) (Clight.globalenv tp)
                  (.State tf .Sskip (Kseqlist sl tk)
                    e baseLe m) Events.E0
                  (.State tf .Sskip
                    (Kseqlist (sl2 ++ suffix) tk)
                    e baseLe m) := by
                simpa [hsl, Events.E0, Kseqlist] using
                  plus_star_trans' (plus_left_app hskip hif) hpush
              have hright' := trExpr_monotone hright innerTmps hi2
              have hparen : tr_expr cu.prog_comp_env baseLe .For_effects
                  (.Eparen r2 type_bool ty) sl2 innerA innerTmps :=
                .tr_paren_effects baseLe r2 type_bool ty sl2 a2 innerTmps innerA hright'
              have hnext := hplug baseLe m (.Eparen r2 type_bool ty) sl2
                hparen (fun _ _ => rfl) rfl
              exact ⟨_, Or.inl hsteps,
                match_states.match_exprstates f (C (.Eparen r2 type_bool ty)) k e m tf
                  (sl2 ++ suffix) tk baseLe dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont⟩
          | tr_seqor_set sd _ _ _ _ a1 tmps1 t sl2 a2 tmps2 _ _ hleft hright
              hdis hi1 hi2 ht =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hskip : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (makeif a1 (makeseq (do_set sd (.Econst_int 1 ty)))
                      (makeseq sl2))
                      (Kseqlist suffix tk)) e baseLe m) Events.E0
                  (.State tf (makeif a1 (makeseq (do_set sd (.Econst_int 1 ty)))
                    (makeseq sl2))
                    (Kseqlist suffix tk) e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hif := stepMakeif S (Clight.globalenv tp) tf a1
                (makeseq (do_set sd (.Econst_int 1 ty))) (makeseq sl2)
                (Kseqlist suffix tk) e baseLe m v false
                heval1 (by rw [← hty1]; exact hbool)
              have hpush := pushSeq S (Clight.globalenv tp) tf sl2
                (Kseqlist suffix tk) e baseLe m
              rw [kseqlistEq] at hpush
              rw [← stateKseqlistAppend sl2 suffix tk] at hpush
              have hsteps : plus (fun g => step1 g S) (Clight.globalenv tp)
                  (.State tf .Sskip (Kseqlist sl tk)
                    e baseLe m) Events.E0
                  (.State tf .Sskip
                    (Kseqlist (sl2 ++ suffix) tk)
                    e baseLe m) := by
                simpa [hsl, Events.E0, Kseqlist] using
                  plus_star_trans' (plus_left_app hskip hif) hpush
              have hright' := trExpr_monotone hright innerTmps hi2
              have hparen : tr_expr cu.prog_comp_env baseLe (.For_set sd)
                  (.Eparen r2 type_bool ty) sl2 innerA innerTmps :=
                .tr_paren_set baseLe t sd r2 type_bool ty sl2 a2 innerTmps innerA
                  hright' ht
              have hnext := hplug baseLe m (.Eparen r2 type_bool ty) sl2
                hparen (fun _ _ => rfl) rfl
              exact ⟨_, Or.inl hsteps,
                match_states.match_exprstates f (C (.Eparen r2 type_bool ty)) k e m tf
                  (sl2 ++ suffix) tk baseLe dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont⟩


private theorem runCondition (S : ExtSpec) (ge : genv)
    (tf : Clight.function) (a1 : Clight.expr)
    (sl2 sl3 suffix : List Clight.statement) (tk : cont)
    (e : Csem.env) (le : temp_env) (m : Mem.mem) (v : val) (b : Bool)
    (heval : Clight.eval_expr ge e le m a1 v)
    (hbool : bool_val v a1.typeof m = some b) :
    plus (fun g => step1 g S) ge
      (.State tf .Sskip
        (Kseqlist
          ([makeif a1 (makeseq sl2) (makeseq sl3)] ++ suffix) tk)
        e le m) Events.E0
      (.State tf .Sskip
        (Kseqlist ((if b then sl2 else sl3) ++ suffix) tk)
        e le m) := by
  have hskip : step1 ge S
      (.State tf .Sskip
        (.Kseq (makeif a1 (makeseq sl2) (makeseq sl3))
          (Kseqlist suffix tk)) e le m) Events.E0
      (.State tf (makeif a1 (makeseq sl2) (makeseq sl3))
        (Kseqlist suffix tk) e le m) :=
    .step_skip_seq tf _ _ e le m
  have hif := stepMakeif S ge tf a1 (makeseq sl2) (makeseq sl3)
    (Kseqlist suffix tk) e le m v b heval hbool
  cases b with
  | false =>
      have hpush := pushSeq S ge tf sl3
        (Kseqlist suffix tk) e le m
      rw [kseqlistEq] at hpush
      rw [← stateKseqlistAppend sl3 suffix tk] at hpush
      simpa [Events.E0, Kseqlist] using
        plus_star_trans' (plus_left_app hskip hif) hpush
  | true =>
      have hpush := pushSeq S ge tf sl2
        (Kseqlist suffix tk) e le m
      rw [kseqlistEq] at hpush
      rw [← stateKseqlistAppend sl2 suffix tk] at hpush
      simpa [Events.E0, Kseqlist] using
        plus_star_trans' (plus_left_app hskip hif) hpush

private theorem estepSimulationCondition {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {r1 r2 r3 : Csyntax.expr} {ty : type}
    {k : Csem.cont} {e : Csem.env} {m : Mem.mem} {v : val} {b : Bool}
    (hC : leftcontext .RV .RV C)
    (heval : eval_simple_rvalue (Csem.globalenv p) e m r1 v)
    (hbool : bool_val v r1.typeof m = some b)
    {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Econdition r1 r2 r3 ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Econdition r1 r2 r3 ty)) k e m)
      (.ExprState f (C (.Eparen (if b then r2 else r3) ty ty)) k e m)
      target Events.E0 := by
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      have hce : (Clight.globalenv tp).genv_cenv =
          (Csem.globalenv p).genv_cenv := by
        simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
      have hsym : ∀ id,
          Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
            Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
        intro id
        exact symbolsPreserved hprog id
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner with
          | tr_condition_val _ _ _ _ _ a1 tmps1 sl2 a2 tmps2 sl3 a3 tmps3
              t _ hleft htrue hfalse hdis12 hdis13 hi1 hi2 hi3 ht =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hstart : sl =
                  [makeif a1 (makeseq sl2) (makeseq sl3)] ++ suffix := by
                simpa using hsl
              have hsteps := runCondition S (Clight.globalenv tp) tf a1
                sl2 sl3 suffix tk e baseLe m v b heval1
                (by rw [← hty1]; exact hbool)
              rw [← hstart] at hsteps
              cases b with
              | false =>
                  have hchosen := trExpr_monotone hfalse innerTmps hi3
                  have hparen : tr_expr cu.prog_comp_env baseLe .For_val
                      (.Eparen r3 ty ty) sl3 (.Etempvar t ty) innerTmps :=
                    .tr_paren_val baseLe r3 ty ty sl3 a3 t innerTmps hchosen ht
                  have hnext := hplug baseLe m (.Eparen r3 ty ty) sl3
                    hparen (fun _ _ => rfl) rfl
                  exact ⟨_, Or.inl hsteps,
                    match_states.match_exprstates f (C (.Eparen r3 ty ty)) k e m tf
                      (sl3 ++ suffix) tk baseLe dst a tmps cu hlink
                      hfun ⟨hnext, hpos⟩ hcont⟩
              | true =>
                  have hchosen := trExpr_monotone htrue innerTmps hi2
                  have hparen : tr_expr cu.prog_comp_env baseLe .For_val
                      (.Eparen r2 ty ty) sl2 (.Etempvar t ty) innerTmps :=
                    .tr_paren_val baseLe r2 ty ty sl2 a2 t innerTmps hchosen ht
                  have hnext := hplug baseLe m (.Eparen r2 ty ty) sl2
                    hparen (fun _ _ => rfl) rfl
                  exact ⟨_, Or.inl hsteps,
                    match_states.match_exprstates f (C (.Eparen r2 ty ty)) k e m tf
                      (sl2 ++ suffix) tk baseLe dst a tmps cu hlink
                      hfun ⟨hnext, hpos⟩ hcont⟩
          | tr_condition_effects _ _ _ _ _ a1 tmps1 sl2 a2 tmps2 sl3 a3 tmps3
              _ _ hleft htrue hfalse hdis12 hdis13 hi1 hi2 hi3 =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hstart : sl =
                  [makeif a1 (makeseq sl2) (makeseq sl3)] ++ suffix := by
                simpa using hsl
              have hsteps := runCondition S (Clight.globalenv tp) tf a1
                sl2 sl3 suffix tk e baseLe m v b heval1
                (by rw [← hty1]; exact hbool)
              rw [← hstart] at hsteps
              cases b with
              | false =>
                  have hchosen := trExpr_monotone hfalse innerTmps hi3
                  have hparen : tr_expr cu.prog_comp_env baseLe .For_effects
                      (.Eparen r3 ty ty) sl3 innerA innerTmps :=
                    .tr_paren_effects baseLe r3 ty ty sl3 a3 innerTmps innerA hchosen
                  have hnext := hplug baseLe m (.Eparen r3 ty ty) sl3
                    hparen (fun _ _ => rfl) rfl
                  exact ⟨_, Or.inl hsteps,
                    match_states.match_exprstates f (C (.Eparen r3 ty ty)) k e m tf
                      (sl3 ++ suffix) tk baseLe dst a tmps cu hlink
                      hfun ⟨hnext, hpos⟩ hcont⟩
              | true =>
                  have hchosen := trExpr_monotone htrue innerTmps hi2
                  have hparen : tr_expr cu.prog_comp_env baseLe .For_effects
                      (.Eparen r2 ty ty) sl2 innerA innerTmps :=
                    .tr_paren_effects baseLe r2 ty ty sl2 a2 innerTmps innerA hchosen
                  have hnext := hplug baseLe m (.Eparen r2 ty ty) sl2
                    hparen (fun _ _ => rfl) rfl
                  exact ⟨_, Or.inl hsteps,
                    match_states.match_exprstates f (C (.Eparen r2 ty ty)) k e m tf
                      (sl2 ++ suffix) tk baseLe dst a tmps cu hlink
                      hfun ⟨hnext, hpos⟩ hcont⟩
          | tr_condition_set sd t _ _ _ _ _ a1 tmps1 sl2 a2 tmps2 sl3 a3 tmps3
              _ _ hleft htrue hfalse hdis12 hdis13 hi1 hi2 hi3 ht =>
              rcases trSimpleRvalue hce hsym heval hleft with
                ⟨rfl, hty1, heval1⟩
              have hstart : sl =
                  [makeif a1 (makeseq sl2) (makeseq sl3)] ++ suffix := by
                simpa using hsl
              have hsteps := runCondition S (Clight.globalenv tp) tf a1
                sl2 sl3 suffix tk e baseLe m v b heval1
                (by rw [← hty1]; exact hbool)
              rw [← hstart] at hsteps
              cases b with
              | false =>
                  have hchosen := trExpr_monotone hfalse innerTmps hi3
                  have hparen : tr_expr cu.prog_comp_env baseLe (.For_set sd)
                      (.Eparen r3 ty ty) sl3 innerA innerTmps :=
                    .tr_paren_set baseLe t sd r3 ty ty sl3 a3 innerTmps innerA
                      hchosen ht
                  have hnext := hplug baseLe m (.Eparen r3 ty ty) sl3
                    hparen (fun _ _ => rfl) rfl
                  exact ⟨_, Or.inl hsteps,
                    match_states.match_exprstates f (C (.Eparen r3 ty ty)) k e m tf
                      (sl3 ++ suffix) tk baseLe dst a tmps cu hlink
                      hfun ⟨hnext, hpos⟩ hcont⟩
              | true =>
                  have hchosen := trExpr_monotone htrue innerTmps hi2
                  have hparen : tr_expr cu.prog_comp_env baseLe (.For_set sd)
                      (.Eparen r2 ty ty) sl2 innerA innerTmps :=
                    .tr_paren_set baseLe t sd r2 ty ty sl2 a2 innerTmps innerA
                      hchosen ht
                  have hnext := hplug baseLe m (.Eparen r2 ty ty) sl2
                    hparen (fun _ _ => rfl) rfl
                  exact ⟨_, Or.inl hsteps,
                    match_states.match_exprstates f (C (.Eparen r2 ty ty)) k e m tf
                      (sl2 ++ suffix) tk baseLe dst a tmps cu hlink
                      hfun ⟨hnext, hpos⟩ hcont⟩


private theorem estepSimulationRvalofVolatile {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {l : Csyntax.expr} {ty : type}
    {k : Csem.cont} {e : Csem.env} {m : Mem.mem} {b : block} {ofs : Ptrofs}
    {bf : bitfield} {trace : Events.trace} {v : val}
    (hC : leftcontext .RV .RV C)
    (heval : eval_simple_lvalue (Csem.globalenv p) e m l b ofs bf)
    (hderef : Csem.deref_loc (Csem.globalenv p) ty m b ofs bf trace v)
    (hty : ty = l.typeof) (hvolatile : type_is_volatile ty = true)
    {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Evalof l ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Evalof l ty)) k e m)
      (.ExprState f (C (.Eval v ty)) k e m) target trace := by
  subst ty
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      have hce : (Clight.globalenv tp).genv_cenv =
          (Csem.globalenv p).genv_cenv := by
        simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
      have hsym : ∀ id,
          Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
            Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
        intro id
        exact symbolsPreserved hprog id
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner with
          | tr_valof _ _ _ _ sl1 a1 tmps1 sl2 a2 tmps2 hleft hrval hdis hi1 hi2 =>
              cases hrval with
              | tr_rvalof_nonvol tmps2 hnonvol => simp_all
              | tr_rvalof_vol temp bf' tmps2 hvol ht hbit =>
                  rcases trSimpleLvalue hce hsym heval hleft with
                    ⟨rfl, haty, haleval⟩
                  have hbit' := hbit
                  have hbf : bf' = bf := isBitfieldAccessSound (ceIncl_of_linkorder hprog hlink) (ceCons cu) haleval hbit'
                  subst bf'
                  have hused : temp ∈ innerTmps := hi2 ht
                  have htpos := hpos temp (hincl hused)
                  have hval : tr_expr cu.prog_comp_env (baseLe.set temp v) innerDst
                      (.Eval v l.typeof) (final innerDst (.Etempvar temp l.typeof))
                      (.Etempvar temp l.typeof) innerTmps :=
                    trValGen rfl (fun _ _ le' _ hagree =>
                      .eval_Etempvar temp l.typeof v (by
                        rw [hagree temp hused]
                        exact Maps.PTree.gss _ htpos v baseLe))
                  have hnext := hplug (baseLe.set temp v) m (.Eval v l.typeof)
                    (final innerDst (.Etempvar temp l.typeof)) hval
                    (by
                      intro id hid
                      apply Maps.PTree.gso
                      intro heq
                      subst id
                      exact hid hused)
                    rfl
                  let tail := Kseqlist
                    (final innerDst (.Etempvar temp l.typeof) ++ suffix) tk
                  have hs1 : step1 (Clight.globalenv tp) S
                      (.State tf .Sskip (.Kseq (make_set bf temp a1) tail)
                        e baseLe m) Events.E0
                      (.State tf (make_set bf temp a1) tail e baseLe m) :=
                    .step_skip_seq tf _ _ e baseLe m
                  have hs2 := stepMakeSet S
                    (programSenvEq hprog) temp a1
                    l.typeof m
                    b ofs bf trace v e baseLe tf tail hderef haleval
                    haty.symm
                  refine ⟨.State tf .Sskip tail e (baseLe.set temp v) m,
                    Or.inl ?_, ?_⟩
                  · simpa [tail, hsl, do_set, final, Events.E0,
                        Kseqlist] using plus_two' hs1 hs2
                  · simpa [tail] using match_states.match_exprstates f (C (.Eval v l.typeof))
                      k e m tf (final innerDst (.Etempvar temp l.typeof) ++ suffix)
                      tk (baseLe.set temp v) dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont


private theorem estepSimulationAssign {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {l r : Csyntax.expr} {ty : type}
    {k : Csem.cont} {e : Csem.env} {m : Mem.mem} {b : block} {ofs : Ptrofs}
    {bf : bitfield} {v v1 v' : val} {trace : Events.trace} {m' : Mem.mem}
    (hC : leftcontext .RV .RV C)
    (hlval : eval_simple_lvalue (Csem.globalenv p) e m l b ofs bf)
    (hrval : eval_simple_rvalue (Csem.globalenv p) e m r v)
    (hcast : sem_cast v r.typeof l.typeof m = some v1)
    (hassign : Csem.assign_loc (Csem.globalenv p) l.typeof m b ofs bf v1 trace m' v')
    (hty : ty = l.typeof) {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Eassign l r ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Eassign l r ty)) k e m)
      (.ExprState f (C (.Eval v' ty)) k e m') target trace := by
  subst ty
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      have hce : (Clight.globalenv tp).genv_cenv =
          (Csem.globalenv p).genv_cenv := by
        simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
      have hsym : ∀ id,
          Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
            Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
        intro id
        exact symbolsPreserved hprog id
      have hsenv : ((Clight.globalenv tp) : Globalenvs.Senv.t) =
          (Csem.globalenv p : Globalenvs.Senv.t) :=
        programSenvEq hprog
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner with
          | tr_assign_effects _ _ _ _ a1 tmps1 sl2 a2 tmps2 bf' _ _
              hleft hright hdis hi1 hi2 hbit =>
              rcases trSimpleLvalue hce hsym hlval hleft with
                ⟨rfl, htype1, heval1⟩
              rcases trSimpleRvalue hce hsym hrval hright with
                ⟨rfl, htype2, heval2⟩
              have hbit' := hbit
              have hbf : bf' = bf := isBitfieldAccessSound (ceIncl_of_linkorder hprog hlink) (ceCons cu) heval1 hbit'
              subst bf'
              let tail := Kseqlist suffix tk
              have hs1 : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip (.Kseq (make_assign bf a1 a2) tail)
                    e baseLe m) Events.E0
                  (.State tf (make_assign bf a1 a2) tail e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hs2 := stepMakeAssign S hce hsenv a1 a2 l.typeof m b ofs bf
                trace v1 m' v' v e baseLe tf tail hassign heval1 heval2
                (by rw [← htype2]; exact hcast) htype1.symm
              have hval : tr_expr cu.prog_comp_env baseLe .For_effects
                  (.Eval v' l.typeof) [] innerA innerTmps :=
                .tr_val_effect baseLe v' l.typeof innerA innerTmps
              have hnext := hplug baseLe m' (.Eval v' l.typeof) [] hval
                (fun _ _ => rfl) rfl
              refine ⟨.State tf .Sskip tail e baseLe m', Or.inl ?_, ?_⟩
              · simpa [tail, hsl, Events.E0, Kseqlist] using
                  plus_two' hs1 hs2
              · simpa [tail] using match_states.match_exprstates f (C (.Eval v' l.typeof))
                  k e m' tf suffix tk baseLe dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont
          | tr_assign_val innerDst _ _ _ _ a1 tmps1 sl2 a2 tmps2 temp _ ty1 ty2
              bf' hleft hright hi1 hi2 hdis ht hnot1 hnot2 hty1 hty2 hbit =>
              rcases trSimpleRvalue hce hsym hrval hright with
                ⟨rfl, htype2, heval2⟩
              have hleft' := trExprInvariant hleft (le' := baseLe.set temp v1)
                (by
                  intro id hid
                  apply Maps.PTree.gso
                  intro heq
                  subst id
                  exact hnot1 hid)
              rcases trSimpleLvalue hce hsym hlval hleft' with
                ⟨rfl, htype1, heval1⟩
              subst ty1
              subst ty2
              have hbit' := hbit
              have hbf : bf' = bf := isBitfieldAccessSound (ceIncl_of_linkorder hprog hlink) (ceCons cu) heval1 hbit'
              subst bf'
              have htpos := hpos temp (hincl ht)
              let result := make_assign_value bf (.Etempvar temp l.typeof)
              let tail := Kseqlist
                (final innerDst result ++ suffix) tk
              have hs1 : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (.Sset temp (.Ecast a2 l.typeof))
                      (.Kseq (make_assign bf a1 (.Etempvar temp l.typeof)) tail))
                    e baseLe m) Events.E0
                  (.State tf (.Sset temp (.Ecast a2 l.typeof))
                    (.Kseq (make_assign bf a1 (.Etempvar temp l.typeof)) tail)
                    e baseLe m) := .step_skip_seq tf _ _ e baseLe m
              have hs2 : step1 (Clight.globalenv tp) S
                  (.State tf (.Sset temp (.Ecast a2 l.typeof))
                    (.Kseq (make_assign bf a1 (.Etempvar temp l.typeof)) tail)
                    e baseLe m) Events.E0
                  (.State tf .Sskip
                    (.Kseq (make_assign bf a1 (.Etempvar temp l.typeof)) tail)
                    e (baseLe.set temp v1) m) :=
                .step_set tf temp (.Ecast a2 l.typeof) _ e baseLe m v1
                  (.eval_Ecast a2 l.typeof v v1 heval2
                    (by rw [← htype2]; exact hcast))
              have hs3 : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (make_assign bf a1 (.Etempvar temp l.typeof)) tail)
                    e (baseLe.set temp v1) m) Events.E0
                  (.State tf (make_assign bf a1 (.Etempvar temp l.typeof)) tail
                    e (baseLe.set temp v1) m) := .step_skip_seq tf _ _ _ _ _
              have htemp : Clight.eval_expr (Clight.globalenv tp) e
                  (baseLe.set temp v1) m (.Etempvar temp l.typeof) v1 :=
                .eval_Etempvar temp l.typeof v1
                  (Maps.PTree.gss _ htpos v1 baseLe)
              have hs4 := stepMakeAssign S hce hsenv a1 (.Etempvar temp l.typeof)
                l.typeof m b ofs bf trace v1 m' v' v1 e
                (baseLe.set temp v1) tf tail hassign heval1 htemp
                (Cop.cast_idempotent _ _ _ _ _ hcast) htype1.symm
              have hval : tr_expr cu.prog_comp_env (baseLe.set temp v1) innerDst
                  (.Eval v' l.typeof) (final innerDst result) result innerTmps := by
                apply trValGen
                · exact typeofMakeAssignValue bf (.Etempvar temp l.typeof)
                · intro tge' e' le' m'' hagree
                  apply makeAssignValueSound hassign rfl
                  exact .eval_Etempvar temp l.typeof v1 (by
                    rw [hagree temp ht]
                    exact Maps.PTree.gss _ htpos v1 baseLe)
              have hnext := hplug (baseLe.set temp v1) m' (.Eval v' l.typeof)
                (final innerDst result) hval
                (by
                  intro id hid
                  apply Maps.PTree.gso
                  intro heq
                  subst id
                  exact hid ht)
                rfl
              refine ⟨.State tf .Sskip tail e (baseLe.set temp v1) m',
                Or.inl ?_, ?_⟩
              · simpa [tail, result, hsl, Events.E0, Kseqlist]
                  using plus_four' hs1 hs2 hs3 hs4
              · simpa [tail, result] using
                  match_states.match_exprstates f (C (.Eval v' l.typeof)) k e m' tf
                    (final innerDst result ++ suffix) tk (baseLe.set temp v1)
                    dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont


private theorem estepSimulationBuiltin {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {ef : AST.external_function}
    {tyargs : List type} {rargs : Csyntax.exprlist} {ty : type}
    {k : Csem.cont} {e : Csem.env} {m : Mem.mem} {vargs : List val}
    {trace : Events.trace} {vres : val} {m' : Mem.mem}
    (hC : leftcontext .RV .RV C)
    (heval : eval_simple_list (Csem.globalenv p) e m rargs tyargs vargs)
    (hext : Events.external_call S ef (Csem.globalenv p) vargs m trace vres m')
    {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Ebuiltin ef tyargs rargs ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Ebuiltin ef tyargs rargs ty)) k e m)
      (.ExprState f (C (.Eval vres ty)) k e m') target trace := by
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      have hce : (Clight.globalenv tp).genv_cenv =
          (Csem.globalenv p).genv_cenv := by
        simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
      have hsym : ∀ id,
          Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
            Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
        intro id
        exact symbolsPreserved hprog id
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner with
          | tr_builtin_effects _ _ _ _ slArgs args tmpsArgs _ _ hargs hi =>
              rcases trSimpleExprlist hce hsym hargs heval with
                ⟨rfl, hevalArgs⟩
              let tail := Kseqlist suffix tk
              have hs1 : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip (.Kseq (.Sbuiltin none ef tyargs args) tail)
                    e baseLe m) Events.E0
                  (.State tf (.Sbuiltin none ef tyargs args) tail e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hs2 : step1 (Clight.globalenv tp) S
                  (.State tf (.Sbuiltin none ef tyargs args) tail e baseLe m)
                    trace
                  (.State tf .Sskip tail e baseLe m') :=
                .step_builtin tf none ef tyargs args tail e baseLe m vargs trace
                  vres m' hevalArgs
                  ((externalCall_preserved hprog).mp hext)
              have hval : tr_expr cu.prog_comp_env baseLe .For_effects
                  (.Eval vres ty) [] innerA innerTmps :=
                .tr_val_effect baseLe vres ty innerA innerTmps
              have hnext := hplug baseLe m' (.Eval vres ty) [] hval
                (fun _ _ => rfl) rfl
              refine ⟨.State tf .Sskip tail e baseLe m', Or.inl ?_, ?_⟩
              · simpa [tail, hsl, Events.E0, Kseqlist] using
                  plus_two' hs1 hs2
              · simpa [tail] using match_states.match_exprstates f (C (.Eval vres ty))
                  k e m' tf suffix tk baseLe dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont
          | tr_builtin_val innerDst _ _ _ _ slArgs args tmpsArgs temp _ hne hargs
              ht hi =>
              rcases trSimpleExprlist hce hsym hargs heval with
                ⟨rfl, hevalArgs⟩
              have htpos := hpos temp (hincl ht)
              let tail := Kseqlist
                (final innerDst (.Etempvar temp ty) ++ suffix) tk
              have hs1 : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (.Sbuiltin (some temp) ef tyargs args) tail)
                    e baseLe m) Events.E0
                  (.State tf (.Sbuiltin (some temp) ef tyargs args) tail
                    e baseLe m) := .step_skip_seq tf _ _ e baseLe m
              have hs2 : step1 (Clight.globalenv tp) S
                  (.State tf (.Sbuiltin (some temp) ef tyargs args) tail
                    e baseLe m) trace
                  (.State tf .Sskip tail e (baseLe.set temp vres) m') :=
                .step_builtin tf (some temp) ef tyargs args tail e baseLe m
                  vargs trace vres m' hevalArgs
                  ((externalCall_preserved hprog).mp hext)
              have hval : tr_expr cu.prog_comp_env (baseLe.set temp vres) innerDst
                  (.Eval vres ty) (final innerDst (.Etempvar temp ty))
                  (.Etempvar temp ty) innerTmps :=
                trValGen rfl (fun _ _ le' _ hagree =>
                  .eval_Etempvar temp ty vres (by
                    rw [hagree temp ht]
                    exact Maps.PTree.gss _ htpos vres baseLe))
              have hnext := hplug (baseLe.set temp vres) m' (.Eval vres ty)
                (final innerDst (.Etempvar temp ty)) hval
                (by
                  intro id hid
                  apply Maps.PTree.gso
                  intro heq
                  subst id
                  exact hid ht)
                rfl
              refine ⟨.State tf .Sskip tail e (baseLe.set temp vres) m',
                Or.inl ?_, ?_⟩
              · simpa [tail, hsl, Events.E0, Kseqlist] using
                  plus_two' hs1 hs2
              · simpa [tail] using match_states.match_exprstates f (C (.Eval vres ty))
                  k e m' tf (final innerDst (.Etempvar temp ty) ++ suffix) tk
                  (baseLe.set temp vres) dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont


private theorem estepSimulationCall {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {rf : Csyntax.expr} {rargs : Csyntax.exprlist}
    {ty : type} {k : Csem.cont} {e : Csem.env} {m : Mem.mem}
    {targs : List type} {tres : type} {cconv : AST.calling_convention}
    {vf : val} {vargs : List val} {fd : Csyntax.fundef}
    (hC : leftcontext .RV .RV C)
    (hclass : classify_fun rf.typeof = .fun_case_f targs tres cconv)
    (hfunEval : eval_simple_rvalue (Csem.globalenv p) e m rf vf)
    (hargsEval : eval_simple_list (Csem.globalenv p) e m rargs targs vargs)
    (hfind : Globalenvs.Genv.find_funct (Csem.globalenv p).genv_genv vf = some fd)
    (hfdType : Csyntax.type_of_fundef fd = .Tfunction targs tres cconv)
    {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Ecall rf rargs ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Ecall rf rargs ty)) k e m)
      (.Callstate fd vargs (.Kcall f e C ty k) m) target Events.E0 := by
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      have hce : (Clight.globalenv tp).genv_cenv =
          (Csem.globalenv p).genv_cenv := by
        simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
      have hsym : ∀ id,
          Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
            Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
        intro id
        exact symbolsPreserved hprog id
      obtain ⟨cuf, tfd, hfindT, hmfd, hlinkf⟩ := findFunctPreserved hprog (by
        simpa [Csem.globalenv] using hfind)
      have htfdType : Clight.type_of_fundef tfd = .Tfunction targs tres cconv :=
        (typeOfFundefPreserved hmfd).trans hfdType
      have htfdPos := hmfd
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner with
          | tr_call_effects _ _ _ sl1 a1 tmps1 sl2 al2 tmps2 _ _
              htrFun htrArgs hdis hi1 hi2 =>
              rcases trSimpleRvalue hce hsym hfunEval htrFun with
                ⟨rfl, htypeFun, hevalFun⟩
              rcases trSimpleExprlist hce hsym htrArgs hargsEval with
                ⟨rfl, hevalArgs⟩
              let tail := Kseqlist suffix tk
              have hs1 : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip (.Kseq (.Scall none a1 al2) tail)
                    e baseLe m) Events.E0
                  (.State tf (.Scall none a1 al2) tail e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hs2 : step1 (Clight.globalenv tp) S
                  (.State tf (.Scall none a1 al2) tail e baseLe m) Events.E0
                  (.Callstate tfd vargs (.Kcall none tf e baseLe tail) m) :=
                .step_call tf none a1 al2 tail e baseLe m targs tres cconv vf
                  vargs tfd (by rw [← htypeFun]; exact hclass)
                  hevalFun hevalArgs hfindT htfdType
              have hresume : ∀ vret mret,
                  TrTopPos cu.prog_comp_env (Clight.globalenv tp) e
                    (set_opttemp none vret baseLe) mret dst
                    (C (.Eval vret ty)) suffix a tmps := by
                intro vret mret
                have hval : tr_expr cu.prog_comp_env baseLe .For_effects
                    (.Eval vret ty) [] innerA innerTmps :=
                  .tr_val_effect baseLe vret ty innerA innerTmps
                exact ⟨hplug baseLe mret (.Eval vret ty) [] hval
                  (fun _ _ => rfl) rfl, hpos⟩
              refine ⟨.Callstate tfd vargs (.Kcall none tf e baseLe tail) m,
                Or.inl ?_, ?_⟩
              · simpa [tail, hsl, Events.E0, Kseqlist] using
                  plus_two' hs1 hs2
              · apply match_states.match_callstates fd vargs (.Kcall f e C ty k) m tfd
                  (.Kcall none tf e baseLe tail) cuf hlinkf htfdPos
                intro ce
                exact match_cont.match_Kcall f e C ty k none tf baseLe suffix tk a
                  dst tmps cu ce hlink hfun hC hresume hcont
          | tr_call_val innerDst _ _ _ sl1 a1 tmps1 sl2 al2 tmps2 temp _
              hne htrFun htrArgs hdis ht hi1 hi2 =>
              rcases trSimpleRvalue hce hsym hfunEval htrFun with
                ⟨rfl, htypeFun, hevalFun⟩
              rcases trSimpleExprlist hce hsym htrArgs hargsEval with
                ⟨rfl, hevalArgs⟩
              have htpos := hpos temp (hincl ht)
              let resumeSl := final innerDst (.Etempvar temp ty) ++ suffix
              let tail := Kseqlist resumeSl tk
              have hs1 : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip (.Kseq (.Scall (some temp) a1 al2) tail)
                    e baseLe m) Events.E0
                  (.State tf (.Scall (some temp) a1 al2) tail e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hs2 : step1 (Clight.globalenv tp) S
                  (.State tf (.Scall (some temp) a1 al2) tail e baseLe m) Events.E0
                  (.Callstate tfd vargs (.Kcall (some temp) tf e baseLe tail) m) :=
                .step_call tf (some temp) a1 al2 tail e baseLe m targs tres
                  cconv vf vargs tfd (by rw [← htypeFun]; exact hclass)
                  hevalFun hevalArgs hfindT htfdType
              have hresume : ∀ vret mret,
                  TrTopPos cu.prog_comp_env (Clight.globalenv tp) e
                    (set_opttemp (some temp) vret baseLe) mret dst
                    (C (.Eval vret ty)) resumeSl a tmps := by
                intro vret mret
                have hval : tr_expr cu.prog_comp_env (baseLe.set temp vret) innerDst
                    (.Eval vret ty) (final innerDst (.Etempvar temp ty))
                    (.Etempvar temp ty) innerTmps :=
                  trValGen rfl (fun _ _ le' _ hagree =>
                    .eval_Etempvar temp ty vret (by
                      rw [hagree temp ht]
                      exact Maps.PTree.gss _ htpos vret baseLe))
                refine ⟨?_, hpos⟩
                simpa [resumeSl, set_opttemp] using
                  hplug (baseLe.set temp vret) mret (.Eval vret ty)
                    (final innerDst (.Etempvar temp ty)) hval
                    (by
                      intro id hid
                      apply Maps.PTree.gso
                      intro heq
                      subst id
                      exact hid ht)
                    rfl
              refine ⟨.Callstate tfd vargs
                  (.Kcall (some temp) tf e baseLe tail) m, Or.inl ?_, ?_⟩
              · simpa [tail, resumeSl, hsl, Events.E0,
                    Kseqlist] using plus_two' hs1 hs2
              · apply match_states.match_callstates fd vargs (.Kcall f e C ty k) m tfd
                  (.Kcall (some temp) tf e baseLe tail) cuf hlinkf htfdPos
                intro ce
                exact match_cont.match_Kcall f e C ty k (some temp) tf baseLe
                  resumeSl tk a dst tmps cu ce hlink hfun hC hresume hcont


private theorem estepSimulationAssignopStuck {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {op : binary_operation}
    {l r : Csyntax.expr} {tyres ty : type} {k : Csem.cont} {e : Csem.env} {m : Mem.mem}
    {b : block} {ofs : Ptrofs} {bf : bitfield} {v1 v2 : val} {trace : Events.trace}
    (hC : leftcontext .RV .RV C)
    (hlval : eval_simple_lvalue (Csem.globalenv p) e m l b ofs bf)
    (hderef : Csem.deref_loc (Csem.globalenv p) l.typeof m b ofs bf trace v1)
    (hrval : eval_simple_rvalue (Csem.globalenv p) e m r v2)
    (_hstuck : match sem_binary_operation (Csem.globalenv p).genv_cenv op
        v1 l.typeof v2 r.typeof m with
      | none => True
      | some v3 => match sem_cast v3 tyres l.typeof m with
        | none => True
        | some v4 => ∀ t2 m' v', ¬ Csem.assign_loc (Csem.globalenv p)
            l.typeof m b ofs bf v4 t2 m' v')
    (hty : ty = l.typeof) {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Eassignop op l r tyres ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Eassignop op l r tyres ty)) k e m)
      .Stuckstate target trace := by
  subst ty
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      have hce : (Clight.globalenv tp).genv_cenv =
          (Csem.globalenv p).genv_cenv := by
        simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
      have hsym : ∀ id,
          Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
            Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
        intro id
        exact symbolsPreserved hprog id
      have hsenv : ((Clight.globalenv tp) : Globalenvs.Senv.t) =
          (Csem.globalenv p : Globalenvs.Senv.t) :=
        programSenvEq hprog
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner with
          | tr_assignop_effects _ _ _ _ _ ty1 _ a1 tmps1 _ a2 tmps2 bf'
              sl3 a3 tmps3 _ _ hleft hright hty1 hrvo hd12 hd13 hd23
              hi1 hi2 hi3 hbit =>
              rcases trSimpleLvalue hce hsym hlval hleft with
                ⟨rfl, htype1, heval1⟩
              rcases trSimpleRvalue hce hsym hrval hright with
                ⟨rfl, htype2, heval2⟩
              have hpos3 : ∀ x, x ∈ tmps3 → 1 ≤ x := fun x hx =>
                hpos x (hincl (hi3 hx))
              let tail := Kseqlist
                ([make_assign bf' a1 (.Ebinop op a3 a2 tyres)] ++ suffix) tk
              rcases stepTrRvalof S (ceIncl_of_linkorder hprog hlink) (ceCons cu) hsenv ty1 m b ofs bf trace v1 e baseLe
                a1 sl3 a3 tmps3 tf tail (by rw [hty1]; exact hderef) heval1 hrvo
                (by rw [hty1]; exact htype1.symm) hpos3 with
                ⟨le', hexec, heval3, htype3, hinv⟩
              rw [kseqlistEq] at hexec
              rw [← stateKseqlistAppend sl3
                ([make_assign bf' a1 (.Ebinop op a3 a2 tyres)] ++ suffix) tk]
                at hexec
              refine ⟨.State tf .Sskip tail e le' m, Or.inr ⟨?_, ?_⟩,
                .match_stuckstate _⟩
              · simpa [tail, hsl] using hexec
              · simp [measure]
          | tr_assignop_val innerDst _ _ _ _ _ _ a1 tmps1 _ a2 tmps2 sl3 a3
              tmps3 temp bf' _ ty1 hleft hright hrvo hd12 hd13 hd23 hi1 hi2
              hi3 ht hn1 hn2 hn3 hty1 hbit =>
              rcases trSimpleLvalue hce hsym hlval hleft with
                ⟨rfl, htype1, heval1⟩
              rcases trSimpleRvalue hce hsym hrval hright with
                ⟨rfl, htype2, heval2⟩
              have hpos3 : ∀ x, x ∈ tmps3 → 1 ≤ x := fun x hx =>
                hpos x (hincl (hi3 hx))
              let rest := [
                .Sset temp (.Ecast (.Ebinop op a3 a2 tyres) ty1),
                make_assign bf' a1 (.Etempvar temp ty1)] ++
                final innerDst (make_assign_value bf' (.Etempvar temp ty1)) ++
                suffix
              let tail := Kseqlist rest tk
              rcases stepTrRvalof S (ceIncl_of_linkorder hprog hlink) (ceCons cu) hsenv ty1 m b ofs bf trace v1 e baseLe
                a1 sl3 a3 tmps3 tf tail (by rw [hty1]; exact hderef) heval1 hrvo
                (by rw [hty1]; exact htype1.symm) hpos3 with
                ⟨le', hexec, heval3, htype3, hinv⟩
              rw [kseqlistEq] at hexec
              rw [← stateKseqlistAppend sl3 rest tk] at hexec
              refine ⟨.State tf .Sskip tail e le' m, Or.inr ⟨?_, ?_⟩,
                .match_stuckstate _⟩
              · simpa [tail, rest, hsl] using hexec
              · simp [measure]


private theorem estepSimulationAssignop {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {op : binary_operation}
    {l r : Csyntax.expr} {tyres ty : type} {k : Csem.cont} {e : Csem.env} {m : Mem.mem}
    {b : block} {ofs : Ptrofs} {bf : bitfield} {v1 v2 v3 v4 : val}
    {t1 t2 : Events.trace} {m' : Mem.mem} {v' : val} {trace : Events.trace}
    (hC : leftcontext .RV .RV C)
    (hlval : eval_simple_lvalue (Csem.globalenv p) e m l b ofs bf)
    (hderef : Csem.deref_loc (Csem.globalenv p) l.typeof m b ofs bf t1 v1)
    (hrval : eval_simple_rvalue (Csem.globalenv p) e m r v2)
    (hbin : sem_binary_operation (Csem.globalenv p).genv_cenv op
      v1 l.typeof v2 r.typeof m = some v3)
    (hcast : sem_cast v3 tyres l.typeof m = some v4)
    (hassign : Csem.assign_loc (Csem.globalenv p) l.typeof m b ofs bf v4 t2 m' v')
    (hty : ty = l.typeof) (htrace : trace = t1 ++ t2)
    {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Eassignop op l r tyres ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Eassignop op l r tyres ty)) k e m)
      (.ExprState f (C (.Eval v' ty)) k e m') target trace := by
  subst ty
  subst trace
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      have hce : (Clight.globalenv tp).genv_cenv =
          (Csem.globalenv p).genv_cenv := by
        simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
      have hsym : ∀ id,
          Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
            Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
        intro id
        exact symbolsPreserved hprog id
      have hsenv : ((Clight.globalenv tp) : Globalenvs.Senv.t) =
          (Csem.globalenv p : Globalenvs.Senv.t) :=
        programSenvEq hprog
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner with
          | tr_assignop_effects _ _ _ _ _ ty1 _ a1 tmps1 _ a2 tmps2 bf'
              sl3 a3 tmps3 _ _ hleft hright hty1 hrvo hd12 hd13 hd23
              hi1 hi2 hi3 hbit =>
              rcases trSimpleLvalue hce hsym hlval hleft with
                ⟨rfl, htype1, heval1⟩
              rcases trSimpleRvalue hce hsym hrval hright with
                ⟨rfl, htype2, heval2⟩
              have hpos3 : ∀ x, x ∈ tmps3 → 1 ≤ x := fun x hx =>
                hpos x (hincl (hi3 hx))
              let tail := Kseqlist
                ([make_assign bf' a1 (.Ebinop op a3 a2 tyres)] ++ suffix) tk
              rcases stepTrRvalof S (ceIncl_of_linkorder hprog hlink) (ceCons cu) hsenv ty1 m b ofs bf t1 v1 e baseLe
                a1 sl3 a3 tmps3 tf tail (by rw [hty1]; exact hderef)
                heval1 hrvo (by rw [hty1]; exact htype1.symm) hpos3 with
                ⟨le', hexec, heval3, htype3, hinv⟩
              rw [kseqlistEq] at hexec
              rw [← stateKseqlistAppend sl3
                ([make_assign bf' a1 (.Ebinop op a3 a2 tyres)] ++ suffix) tk]
                at hexec
              have hleft' := trExprInvariant hleft (le' := le') (fun x hx =>
                hinv x (ldj hd13 x hx))
              rcases trSimpleLvalue hce hsym hlval hleft' with
                ⟨_, _, heval1'⟩
              have hright' := trExprInvariant hright (le' := le') (fun x hx =>
                hinv x (ldj hd23 x hx))
              rcases trSimpleRvalue hce hsym hrval hright' with
                ⟨_, _, heval2'⟩
              have hbit' := hbit
              have hbf : bf' = bf := isBitfieldAccessSound (ceIncl_of_linkorder hprog hlink) (ceCons cu) heval1' hbit'
              subst bf'
              have hevalBin : Clight.eval_expr (Clight.globalenv tp) e le' m
                  (.Ebinop op a3 a2 tyres) v3 :=
                .eval_Ebinop op a3 a2 tyres v1 v2 v3 heval3 heval2' (by
                  rw [hce, htype3, ← htype1, ← htype2]
                  exact hbin)
              have hs1 : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (make_assign bf a1 (.Ebinop op a3 a2 tyres))
                      (Kseqlist suffix tk)) e le' m) Events.E0
                  (.State tf (make_assign bf a1 (.Ebinop op a3 a2 tyres))
                    (Kseqlist suffix tk) e le' m) :=
                .step_skip_seq tf _ _ e le' m
              have hs2 := stepMakeAssign S hce hsenv a1
                (.Ebinop op a3 a2 tyres) l.typeof m b ofs bf t2 v4 m' v' v3
                e le' tf (Kseqlist suffix tk) hassign
                heval1' hevalBin hcast htype1.symm
              have hval : tr_expr cu.prog_comp_env le' .For_effects
                  (.Eval v' l.typeof) [] innerA innerTmps :=
                .tr_val_effect le' v' l.typeof innerA innerTmps
              have hnext := hplug le' m' (.Eval v' l.typeof) [] hval
                (fun x hx => hinv x (fun h3 => hx (hi3 h3))) rfl
              refine ⟨.State tf .Sskip
                  (Kseqlist suffix tk) e le' m',
                Or.inl ?_, ?_⟩
              · simpa [tail, hsl, Events.E0, Kseqlist,
                    List.append_assoc] using
                  star_plus_trans' hexec (plus_two' hs1 hs2)
              · exact match_states.match_exprstates f (C (.Eval v' l.typeof)) k e m' tf
                  suffix tk le' dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont
          | tr_assignop_val innerDst _ _ _ _ _ _ a1 tmps1 _ a2 tmps2 sl3 a3
              tmps3 temp bf' _ ty1 hleft hright hrvo hd12 hd13 hd23 hi1 hi2
              hi3 ht hn1 hn2 hn3 hty1 hbit =>
              rcases trSimpleLvalue hce hsym hlval hleft with
                ⟨rfl, htype1, heval1⟩
              rcases trSimpleRvalue hce hsym hrval hright with
                ⟨rfl, htype2, heval2⟩
              have hpos3 : ∀ x, x ∈ tmps3 → 1 ≤ x := fun x hx =>
                hpos x (hincl (hi3 hx))
              let result := make_assign_value bf' (.Etempvar temp ty1)
              let rest := [
                .Sset temp (.Ecast (.Ebinop op a3 a2 tyres) ty1),
                make_assign bf' a1 (.Etempvar temp ty1)] ++
                final innerDst result ++ suffix
              let tail := Kseqlist rest tk
              rcases stepTrRvalof S (ceIncl_of_linkorder hprog hlink) (ceCons cu) hsenv ty1 m b ofs bf t1 v1 e baseLe
                a1 sl3 a3 tmps3 tf tail (by rw [hty1]; exact hderef)
                heval1 hrvo (by rw [hty1]; exact htype1.symm) hpos3 with
                ⟨le', hexec, heval3, htype3, hinv⟩
              rw [kseqlistEq] at hexec
              rw [← stateKseqlistAppend sl3 rest tk] at hexec
              have hright' := trExprInvariant hright (le' := le') (fun x hx =>
                hinv x (ldj hd23 x hx))
              rcases trSimpleRvalue hce hsym hrval hright' with
                ⟨_, _, heval2'⟩
              have hevalBin : Clight.eval_expr (Clight.globalenv tp) e le' m
                  (.Ebinop op a3 a2 tyres) v3 :=
                .eval_Ebinop op a3 a2 tyres v1 v2 v3 heval3 heval2' (by
                  rw [hce, htype3, ← htype1, ← htype2]
                  exact hbin)
              have htpos := hpos temp (hincl ht)
              let le'' := le'.set temp v4
              have hleft'' := trExprInvariant hleft (le' := le'') (by
                intro x hx
                rw [Maps.PTree.gso _ _ _ _ (by intro heq; subst x; exact hn1 hx)]
                exact hinv x (ldj hd13 x hx))
              rcases trSimpleLvalue hce hsym hlval hleft'' with
                ⟨_, _, heval1''⟩
              have hbit' := hbit
              have hbf : bf' = bf := isBitfieldAccessSound (ceIncl_of_linkorder hprog hlink) (ceCons cu) heval1'' hbit'
              subst bf'
              have hs1 : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (.Sset temp (.Ecast (.Ebinop op a3 a2 tyres) ty1))
                      (.Kseq (make_assign bf a1 (.Etempvar temp ty1))
                        (Kseqlist
                          (final innerDst (make_assign_value bf (.Etempvar temp ty1)) ++ suffix) tk)))
                    e le' m) Events.E0
                  (.State tf (.Sset temp (.Ecast (.Ebinop op a3 a2 tyres) ty1))
                    (.Kseq (make_assign bf a1 (.Etempvar temp ty1))
                      (Kseqlist
                        (final innerDst (make_assign_value bf (.Etempvar temp ty1)) ++ suffix) tk))
                    e le' m) := .step_skip_seq tf _ _ e le' m
              have hs2 : step1 (Clight.globalenv tp) S
                  (.State tf (.Sset temp (.Ecast (.Ebinop op a3 a2 tyres) ty1))
                    (.Kseq (make_assign bf a1 (.Etempvar temp ty1))
                      (Kseqlist
                        (final innerDst (make_assign_value bf (.Etempvar temp ty1)) ++ suffix) tk))
                    e le' m) Events.E0
                  (.State tf .Sskip
                    (.Kseq (make_assign bf a1 (.Etempvar temp ty1))
                      (Kseqlist
                        (final innerDst (make_assign_value bf (.Etempvar temp ty1)) ++ suffix) tk))
                    e le'' m) :=
                .step_set tf temp _ _ e le' m v4
                  (.eval_Ecast _ ty1 v3 v4 hevalBin (by rw [hty1]; exact hcast))
              have hs3 : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip
                    (.Kseq (make_assign bf a1 (.Etempvar temp ty1))
                      (Kseqlist
                        (final innerDst (make_assign_value bf (.Etempvar temp ty1)) ++ suffix) tk))
                    e le'' m) Events.E0
                  (.State tf (make_assign bf a1 (.Etempvar temp ty1))
                    (Kseqlist
                      (final innerDst (make_assign_value bf (.Etempvar temp ty1)) ++ suffix) tk)
                    e le'' m) := .step_skip_seq tf _ _ e le'' m
              have htemp : Clight.eval_expr (Clight.globalenv tp) e le'' m
                  (.Etempvar temp ty1) v4 :=
                .eval_Etempvar temp ty1 v4 (Maps.PTree.gss _ htpos v4 le')
              have hs4 := stepMakeAssign S hce hsenv a1 (.Etempvar temp ty1)
                l.typeof m b ofs bf t2 v4 m' v' v4 e le'' tf
                (Kseqlist
                  (final innerDst (make_assign_value bf (.Etempvar temp ty1)) ++ suffix) tk)
                hassign heval1'' htemp (by rw [hty1]; exact Cop.cast_idempotent _ _ _ _ _ hcast)
                htype1.symm
              have hval : tr_expr cu.prog_comp_env le'' innerDst
                  (.Eval v' l.typeof)
                  (final innerDst (make_assign_value bf (.Etempvar temp ty1)))
                  (make_assign_value bf (.Etempvar temp ty1)) innerTmps := by
                apply trValGen
                · exact (typeofMakeAssignValue bf (.Etempvar temp ty1)).trans hty1
                · intro tge' e' leFinal m'' hagree
                  apply makeAssignValueSound hassign
                  · exact hty1
                  · exact .eval_Etempvar temp ty1 v4 (by
                      rw [hagree temp ht]
                      exact Maps.PTree.gss _ htpos v4 le')
              have hnext := hplug le'' m' (.Eval v' l.typeof)
                (final innerDst (make_assign_value bf (.Etempvar temp ty1))) hval
                (by
                  intro x hx
                  rw [Maps.PTree.gso _ _ _ _ (by intro heq; subst x; exact hx ht)]
                  exact hinv x (fun h3 => hx (hi3 h3)))
                rfl
              refine ⟨.State tf .Sskip
                  (Kseqlist
                    (final innerDst (make_assign_value bf (.Etempvar temp ty1)) ++ suffix) tk)
                  e le'' m', Or.inl ?_, ?_⟩
              · simpa [tail, rest, le'', result, hsl, Events.E0,
                    Kseqlist, List.append_assoc] using
                  star_plus_trans' hexec (plus_four' hs1 hs2 hs3 hs4)
              · exact match_states.match_exprstates f (C (.Eval v' l.typeof)) k e m' tf
                  (final innerDst (make_assign_value bf (.Etempvar temp ty1)) ++ suffix)
                  tk le'' dst a tmps cu hlink hfun ⟨hnext, hpos⟩ hcont


private theorem estepSimulationPostincrStuck {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {inc : incr_or_decr}
    {l : Csyntax.expr} {ty : type} {k : Csem.cont} {e : Csem.env} {m : Mem.mem}
    {b : block} {ofs : Ptrofs} {bf : bitfield} {v1 : val} {trace : Events.trace}
    (hC : leftcontext .RV .RV C)
    (hlval : eval_simple_lvalue (Csem.globalenv p) e m l b ofs bf)
    (hderef : Csem.deref_loc (Csem.globalenv p) ty m b ofs bf trace v1)
    (hstuck : match sem_incrdecr (Csem.globalenv p).genv_cenv inc v1 ty m with
      | none => True
      | some v2 => match sem_cast v2 (incrdecr_type ty) ty m with
        | none => True
        | some v3 => ∀ t2 m' v',
            ¬ Csem.assign_loc (Csem.globalenv p) l.typeof m b ofs bf v3 t2 m' v')
    (hty : ty = l.typeof) {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Epostincr inc l ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Epostincr inc l ty)) k e m) .Stuckstate target trace := by
  subst ty
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
      have hpos := htop.pos
      rcases trTopLeftcontext htop.tr rfl hC with
        ⟨innerDst, pfx, suffix, innerA, innerTmps, hinnerTop, hsl,
          hincl, hplug⟩
      have hce : (Clight.globalenv tp).genv_cenv =
          (Csem.globalenv p).genv_cenv := by
        simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
      have hsym : ∀ id,
          Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id =
            Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := by
        intro id
        exact symbolsPreserved hprog id
      have hsenv : ((Clight.globalenv tp) : Globalenvs.Senv.t) =
          (Csem.globalenv p : Globalenvs.Senv.t) :=
        programSenvEq hprog
      cases hinnerTop with
      | tr_top_base innerDst source pfx innerA innerTmps hinner =>
          cases hinner with
          | tr_postincr_effects _ _ _ ty1 _ a1 tmps1 sl2 a2 tmps2 bf' _ _
              hleft hrvo hty1 hi1 hi2 hdis hbit =>
              rcases trSimpleLvalue hce hsym hlval hleft with
                ⟨rfl, htype1, heval1⟩
              have hpos2 : ∀ x, x ∈ tmps2 → 1 ≤ x := fun x hx =>
                hpos x (hincl (hi2 hx))
              let tail := Kseqlist
                ([make_assign bf' a1 (transl_incrdecr inc a2 ty1)] ++ suffix) tk
              rcases stepTrRvalof S (ceIncl_of_linkorder hprog hlink) (ceCons cu) hsenv ty1 m b ofs bf trace v1 e baseLe
                a1 sl2 a2 tmps2 tf tail (by rw [hty1]; exact hderef)
                heval1 hrvo (by rw [hty1]; exact htype1.symm) hpos2 with
                ⟨le', hexec, heval2, htype2, hinv⟩
              rw [kseqlistEq] at hexec
              rw [← stateKseqlistAppend sl2
                ([make_assign bf' a1 (transl_incrdecr inc a2 ty1)] ++ suffix) tk]
                at hexec
              refine ⟨.State tf .Sskip tail e le' m, Or.inr ⟨?_, ?_⟩,
                .match_stuckstate _⟩
              · simpa [tail, hsl] using hexec
              · simp [measure]
          | tr_postincr_val innerDst _ _ _ _ a1 tmps1 bf' temp ty1 _ hleft hi
              ht hn hty1 hbit =>
              rcases trSimpleLvalue hce hsym hlval hleft with
                ⟨rfl, htype1, heval1⟩
              have hbit' := hbit
              have hbf : bf' = bf := isBitfieldAccessSound (ceIncl_of_linkorder hprog hlink) (ceCons cu) heval1 hbit'
              subst bf'
              let rest := [make_assign bf a1
                  (transl_incrdecr inc (.Etempvar temp ty1) ty1)] ++
                final innerDst (.Etempvar temp ty1) ++ suffix
              let tail := Kseqlist rest tk
              have hs1 : step1 (Clight.globalenv tp) S
                  (.State tf .Sskip (.Kseq (make_set bf temp a1) tail)
                    e baseLe m) Events.E0
                  (.State tf (make_set bf temp a1) tail e baseLe m) :=
                .step_skip_seq tf _ _ e baseLe m
              have hs2 := stepMakeSet S hsenv temp a1 ty1 m b ofs bf trace v1
                e baseLe tf tail (by rw [hty1]; exact hderef) heval1
                (by rw [hty1]; exact htype1.symm)
              refine ⟨.State tf .Sskip tail e (baseLe.set temp v1) m,
                Or.inl ?_, .match_stuckstate _⟩
              simpa [tail, rest, hsl, Events.E0, Kseqlist] using
                plus_two' hs1 hs2


private theorem estepSimulationPostincr {S : ExtSpec} {p : Csyntax.program}
    {tp : Clight.program} (hprog : match_prog p tp)
    {f : Csyntax.function} {C : Csyntax.expr → Csyntax.expr} {inc : incr_or_decr} {l : Csyntax.expr} {ty : type}
    {k : Csem.cont} {e : Csem.env} {m : Mem.mem} {b : block} {ofs : Ptrofs}
    {bf : bitfield} {v1 v2 v3 v' : val} {t1 t2 : Events.trace} {m' : Mem.mem} {trace : Events.trace}
    (hC : leftcontext .RV .RV C)
    (hlval : eval_simple_lvalue (Csem.globalenv p) e m l b ofs bf)
    (hderef : Csem.deref_loc (Csem.globalenv p) ty m b ofs bf t1 v1)
    (hincr : sem_incrdecr (Csem.globalenv p).genv_cenv inc v1 ty m = some v2)
    (hcast : sem_cast v2 (incrdecr_type ty) ty m = some v3)
    (hassign : Csem.assign_loc (Csem.globalenv p) ty m b ofs bf v3 t2 m' v')
    (hty : ty = l.typeof) (htrace : trace = t1 ++ t2) {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp)
      (.ExprState f (C (.Epostincr inc l ty)) k e m) target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      (.ExprState f (C (.Epostincr inc l ty)) k e m)
      (.ExprState f (C (.Eval v1 ty)) k e m') target trace := by
  subst ty; subst trace
  cases hmatch with
  | match_exprstates f source k e m tf sl tk baseLe dst a tmps cu hlink hfun htop hcont =>
    have hpos := htop.pos
    rcases trTopLeftcontext htop.tr rfl hC with ⟨innerDst,pfx,suffix,innerA,innerTmps,hinnerTop,hsl,hincl,hplug⟩
    have hce : (Clight.globalenv tp).genv_cenv = (Csem.globalenv p).genv_cenv := by simpa [Clight.globalenv, Csem.globalenv] using compEnvPreserved hprog
    have hsym : ∀ id, Globalenvs.Genv.find_symbol (Clight.globalenv tp).genv_genv id = Globalenvs.Genv.find_symbol (Csem.globalenv p).genv_genv id := symbolsPreserved hprog
    have hsenv : ((Clight.globalenv tp) : Globalenvs.Senv.t) = (Csem.globalenv p : Globalenvs.Senv.t) := programSenvEq hprog
    cases hinnerTop with
    | tr_top_base innerDst source pfx innerA innerTmps hinner =>
      cases hinner with
      | tr_postincr_effects _ _ _ ty1 _ a1 tmps1 sl2 a2 tmps2 bf' _ _ hleft hrvo hty1 hi1 hi2 hdis hbit =>
        rcases trSimpleLvalue hce hsym hlval hleft with ⟨rfl,htype1,heval1⟩
        have hpos2 : ∀ x, x ∈ tmps2 → 1 ≤ x := fun x hx => hpos x (hincl (hi2 hx))
        let tail := Kseqlist ([make_assign bf' a1 (transl_incrdecr inc a2 ty1)] ++ suffix) tk
        rcases stepTrRvalof S (ceIncl_of_linkorder hprog hlink) (ceCons cu) hsenv ty1 m b ofs bf t1 v1 e baseLe a1 sl2 a2 tmps2 tf tail
          (by rw [hty1]; exact hderef) heval1 hrvo (by rw [hty1]; exact htype1.symm) hpos2 with ⟨le',hexec,heval2,htype2,hinv⟩
        rw [kseqlistEq] at hexec
        rw [← stateKseqlistAppend sl2 ([make_assign bf' a1 (transl_incrdecr inc a2 ty1)] ++ suffix) tk] at hexec
        have hleft' := trExprInvariant hleft (le' := le') (fun x hx => hinv x (ldj hdis x hx))
        rcases trSimpleLvalue hce hsym hlval hleft' with ⟨_,_,heval1'⟩
        have hbit' := hbit
        have hbf : bf' = bf := isBitfieldAccessSound (ceIncl_of_linkorder hprog hlink) (ceCons cu) heval1' hbit'; subst bf'
        have ha2ty : a2.typeof = ty1 :=
          htype2.trans (htype1.symm.trans hty1.symm)
        have heincr : Clight.eval_expr (Clight.globalenv tp) e le' m (transl_incrdecr inc a2 ty1) v2 := by
          cases inc with
          | Incr => simpa [transl_incrdecr] using
              (eval_expr.eval_Ebinop .Oadd a2 (.Econst_int 1 type_int32s)
                (incrdecr_type ty1) v1 (.Vint 1) v2 heval2
                (.eval_Econst_int 1 type_int32s) (by
                  rw [hce, ha2ty, hty1]
                  simpa [sem_incrdecr, sem_binary_operation, Int.one, Wrd.one,
                    typeof] using hincr))
          | Decr => simpa [transl_incrdecr] using
              (eval_expr.eval_Ebinop .Osub a2 (.Econst_int 1 type_int32s)
                (incrdecr_type ty1) v1 (.Vint 1) v2 heval2
                (.eval_Econst_int 1 type_int32s) (by
                  rw [hce, ha2ty, hty1]
                  simpa [sem_incrdecr, sem_binary_operation, Int.one, Wrd.one,
                    typeof] using hincr))
        have hcast' : sem_cast v2 (transl_incrdecr inc a2 ty1).typeof
            l.typeof m = some v3 := by
          cases inc <;> simpa [transl_incrdecr, typeof, hty1] using hcast
        have hs1 : step1 (Clight.globalenv tp) S (.State tf .Sskip (.Kseq (make_assign bf a1 (transl_incrdecr inc a2 ty1)) (Kseqlist suffix tk)) e le' m) Events.E0 (.State tf (make_assign bf a1 (transl_incrdecr inc a2 ty1)) (Kseqlist suffix tk) e le' m) := .step_skip_seq tf _ _ e le' m
        have hs2 := stepMakeAssign S hce hsenv a1 (transl_incrdecr inc a2 ty1) l.typeof m b ofs bf t2 v3 m' v' v2 e le' tf (Kseqlist suffix tk) hassign heval1' heincr hcast' htype1.symm
        have hval : tr_expr cu.prog_comp_env le' .For_effects (.Eval v1 l.typeof) [] innerA innerTmps := .tr_val_effect le' v1 l.typeof innerA innerTmps
        have hnext := hplug le' m' (.Eval v1 l.typeof) [] hval (fun x hx => hinv x (fun h2 => hx (hi2 h2))) rfl
        refine ⟨.State tf .Sskip (Kseqlist suffix tk) e le' m', Or.inl ?_, ?_⟩
        · simpa [tail,hsl,Events.E0,Kseqlist,List.append_assoc] using star_plus_trans' hexec (plus_two' hs1 hs2)
        · exact match_states.match_exprstates f (C (.Eval v1 l.typeof)) k e m' tf suffix tk le' dst a tmps cu hlink hfun ⟨hnext,hpos⟩ hcont
      | tr_postincr_val innerDst _ _ _ _ a1 tmps1 bf' temp ty1 _ hleft hi ht hn hty1 hbit =>
        rcases trSimpleLvalue hce hsym hlval hleft with ⟨rfl,htype1,heval1⟩
        have hbit' := hbit
        have hbf : bf' = bf := isBitfieldAccessSound (ceIncl_of_linkorder hprog hlink) (ceCons cu) heval1 hbit'; subst bf'
        have htpos := hpos temp (hincl ht)
        let rest := [make_assign bf a1 (transl_incrdecr inc (.Etempvar temp ty1) ty1)] ++ final innerDst (.Etempvar temp ty1) ++ suffix
        let tail := Kseqlist rest tk
        have hs1 : step1 (Clight.globalenv tp) S (.State tf .Sskip (.Kseq (make_set bf temp a1) tail) e baseLe m) Events.E0 (.State tf (make_set bf temp a1) tail e baseLe m) := .step_skip_seq tf _ _ e baseLe m
        have hs2 := stepMakeSet S hsenv temp a1 ty1 m b ofs bf t1 v1 e baseLe tf tail (by rw [hty1]; exact hderef) heval1 (by rw [hty1]; exact htype1.symm)
        let le' := baseLe.set temp v1
        have hleft' := trExprInvariant hleft (le' := le') (by intro x hx; exact Maps.PTree.gso _ _ v1 baseLe (by intro heq; subst x; exact hn hx))
        rcases trSimpleLvalue hce hsym hlval hleft' with ⟨_,_,heval1'⟩
        have htemp : Clight.eval_expr (Clight.globalenv tp) e le' m (.Etempvar temp ty1) v1 := .eval_Etempvar temp ty1 v1 (Maps.PTree.gss _ htpos v1 baseLe)
        have heincr : Clight.eval_expr (Clight.globalenv tp) e le' m (transl_incrdecr inc (.Etempvar temp ty1) ty1) v2 := by
          cases inc with
          | Incr => simpa [transl_incrdecr] using
              (eval_expr.eval_Ebinop .Oadd (.Etempvar temp ty1)
                (.Econst_int 1 type_int32s) (incrdecr_type ty1) v1 (.Vint 1) v2
                htemp (.eval_Econst_int 1 type_int32s) (by
                  simpa [sem_incrdecr, sem_binary_operation, Int.one, Wrd.one, typeof,
                    hce, ← hty1] using hincr))
          | Decr => simpa [transl_incrdecr] using
              (eval_expr.eval_Ebinop .Osub (.Etempvar temp ty1)
                (.Econst_int 1 type_int32s) (incrdecr_type ty1) v1 (.Vint 1) v2
                htemp (.eval_Econst_int 1 type_int32s) (by
                  simpa [sem_incrdecr, sem_binary_operation, Int.one, Wrd.one, typeof,
                    hce, ← hty1] using hincr))
        have hcast' : sem_cast v2
            (transl_incrdecr inc (.Etempvar temp ty1) ty1).typeof
            l.typeof m = some v3 := by
          cases inc <;> simpa [transl_incrdecr, typeof, hty1] using hcast
        have hs3 : step1 (Clight.globalenv tp) S (.State tf .Sskip (.Kseq (make_assign bf a1 (transl_incrdecr inc (.Etempvar temp ty1) ty1)) (Kseqlist (final innerDst (.Etempvar temp ty1) ++ suffix) tk)) e le' m) Events.E0 (.State tf (make_assign bf a1 (transl_incrdecr inc (.Etempvar temp ty1) ty1)) (Kseqlist (final innerDst (.Etempvar temp ty1) ++ suffix) tk) e le' m) := .step_skip_seq tf _ _ e le' m
        have hs4 := stepMakeAssign S hce hsenv a1 (transl_incrdecr inc (.Etempvar temp ty1) ty1) l.typeof m b ofs bf t2 v3 m' v' v2 e le' tf (Kseqlist (final innerDst (.Etempvar temp ty1) ++ suffix) tk) hassign heval1' heincr hcast' htype1.symm
        have hval : tr_expr cu.prog_comp_env le' innerDst (.Eval v1 l.typeof) (final innerDst (.Etempvar temp ty1)) (.Etempvar temp ty1) innerTmps := trValGen hty1 (fun _ _ leFinal _ hagree => .eval_Etempvar temp ty1 v1 (by rw [hagree temp ht]; exact Maps.PTree.gss _ htpos v1 baseLe))
        have hnext := hplug le' m' (.Eval v1 l.typeof) (final innerDst (.Etempvar temp ty1)) hval (by intro x hx; exact Maps.PTree.gso _ _ v1 baseLe (by intro heq; subst x; exact hx ht)) rfl
        refine ⟨.State tf .Sskip (Kseqlist (final innerDst (.Etempvar temp ty1) ++ suffix) tk) e le' m', Or.inl ?_, ?_⟩
        · simpa [tail,rest,le',hsl,Events.E0,Kseqlist] using plus_four' hs1 hs2 hs3 hs4
        · exact match_states.match_exprstates f (C (.Eval v1 l.typeof)) k e m' tf (final innerDst (.Etempvar temp ty1) ++ suffix) tk le' dst a tmps cu hlink hfun ⟨hnext,hpos⟩ hcont


private theorem estepSimulation {S : ExtSpec}
    {p : Csyntax.program} {tp : Clight.program}
    (hprog : match_prog p tp)
    {source source' : Csem.state} {trace : Events.trace}
    (hstep : Cstrategy.estep (Csem.globalenv p) S source trace source')
    {target : Clight.state}
    (hmatch : match_states p (Clight.globalenv tp) source target) :
    EstepSimulationResult S (Clight.globalenv tp) p
      source source' target trace := by
  cases hstep with
  | step_expr f r k e m v ty heval hnot hty =>
      apply estepSimulationExpr (r := r) (v := v) (ty := ty) hprog heval
      · cases r <;> simp_all
      · exact hty
      · exact hmatch
  | step_rvalof_volatile => apply estepSimulationRvalofVolatile hprog <;> assumption
  | step_seqand_true => apply estepSimulationSeqandTrue hprog <;> assumption
  | step_seqand_false => apply estepSimulationSeqandFalse hprog <;> assumption
  | step_seqor_true => apply estepSimulationSeqorTrue hprog <;> assumption
  | step_seqor_false => apply estepSimulationSeqorFalse hprog <;> assumption
  | step_condition => apply estepSimulationCondition hprog <;> assumption
  | step_assign => apply estepSimulationAssign hprog <;> assumption
  | step_assignop => apply estepSimulationAssignop hprog <;> assumption
  | step_assignop_stuck => apply estepSimulationAssignopStuck hprog <;> assumption
  | step_postincr => apply estepSimulationPostincr hprog <;> assumption
  | step_postincr_stuck => apply estepSimulationPostincrStuck hprog <;> assumption
  | step_comma => apply estepSimulationComma hprog <;> assumption
  | step_paren => apply estepSimulationParen hprog <;> assumption
  | step_call => apply estepSimulationCall hprog <;> assumption
  | step_builtin => apply estepSimulationBuiltin hprog <;> assumption





/- Lean: generic forms (any `tge` with the same composite environment) of the three lemmas
below. -/
private theorem allocVariablesPreserved {ge : Csem.genv} {tge : genv}
    (hce : tge.genv_cenv = ge.genv_cenv) {e : Csem.env} {m : Mem.mem}
    {vars : List (AST.ident × type)} {e' : Csem.env} {m' : Mem.mem}
    (h : Csem.alloc_variables ge e m vars e' m') :
    alloc_variables tge e m vars e' m' := by
  induction h with
  | alloc_variables_nil e m => exact .alloc_variables_nil e m
  | alloc_variables_cons e m id ty vars m1 b1 m2 e2 halloc _ ih =>
      exact alloc_variables.alloc_variables_cons e m id ty vars m1 b1 m2 e2
        (by rw [hce]; exact halloc) ih

/- Lean:  `SimplExprproof.bind_parameters_preserved`.  A volatile-qualified scalar
parameter still uses an ordinary memory store: the source derivation has an
empty trace, forcing the non-observable constructor of `volatile_store`. -/
private theorem bindParametersPreserved {ge : Csem.genv} {tge : genv}
    (hce : tge.genv_cenv = ge.genv_cenv) {e : Csem.env} {m : Mem.mem}
    {params : List (AST.ident × type)} {args : List val} {m' : Mem.mem}
    (h : Csem.bind_parameters ge e m params args m') :
    bind_parameters tge e m params args m' := by
  induction h with
  | bind_parameters_nil m => exact .bind_parameters_nil m
  | bind_parameters_cons m id ty params v1 vl v1' b m1 m2 hget hassign _ ih =>
      apply bind_parameters.bind_parameters_cons m id ty params v1 vl b m1 m2
      · exact hget
      · cases hassign with
        | assign_loc_value v chunk m' hmode _ hstore =>
            exact .assign_loc_value v1 chunk m1 hmode hstore
        | assign_loc_volatile v chunk t m' hmode _ hvstore =>
            cases hvstore with
            | volatile_store_nonvol hblock hstore =>
                apply assign_loc.assign_loc_value v1 chunk m1 hmode
                assumption
        | assign_loc_copy b' ofs' bytes m' hmode hal1 hal2 hsep hload hstore =>
            rw [hce]
            exact .assign_loc_copy b' ofs' bytes m1 hmode
              (fun _ => hal1)
              (fun _ => hal2) hsep hload hstore
      · exact ih

/- Lean:  `SimplExprproof.blocks_of_env_preserved`. -/
private theorem blocksOfEnvPreserved (ge : Csem.genv) (tge : genv)
    (hce : tge.genv_cenv = ge.genv_cenv) (e : Csem.env) :
    blocks_of_env tge e = Csem.blocks_of_env ge e := by
  unfold blocks_of_env Csem.blocks_of_env block_of_binding Csem.block_of_binding
  rw [hce]



include TRANSL in
theorem estep_simulation :
  ∀ S1 t S2, Cstrategy.estep (Csem.globalenv prog) S S1 t S2 →
  ∀ S1' (_MS : match_states prog (Clight.globalenv tprog) S1 S1'),
  ∃ S2',
     (plus (fun g => step1 g S) (Clight.globalenv tprog) S1' t S2' ∨
       (star (fun g => step1 g S) (Clight.globalenv tprog) S1' t S2' ∧ measure S2 < measure S1))
  ∧ match_states prog (Clight.globalenv tprog) S2 S2' := by
  intro S1 t S2 h S1' MS
  exact estepSimulation TRANSL h MS

/-! Forward simulation for statements. -/

theorem tr_top_val_for_val_inv {tge : genv} :
  ∀ ce e le m v ty sl a tmps,
  tr_top ce tge e le m For_val (Csyntax.Eval v ty) sl a tmps →
  sl = [] ∧ typeof a = ty ∧ eval_expr tge e le m a v := by
  intro ce e le m v ty sl a tmps H
  cases H with
  | tr_top_val_val _ _ _ _ hty heval => exact ⟨rfl, hty, heval⟩
  | tr_top_base _ _ _ _ _ htr => cases htr <;> simp_all

include TRANSL in
theorem alloc_variables_preserved :
  ∀ e m params e' m',
  Csem.alloc_variables (Csem.globalenv prog) e m params e' m' →
  alloc_variables (Clight.globalenv tprog) e m params e' m' :=
  fun _ _ _ _ _ h => allocVariablesPreserved (comp_env_preserved TRANSL) h

include TRANSL in
theorem bind_parameters_preserved :
  ∀ e m params args m',
  Csem.bind_parameters (Csem.globalenv prog) e m params args m' →
  bind_parameters (Clight.globalenv tprog) e m params args m' :=
  fun _ _ _ _ _ h => bindParametersPreserved (comp_env_preserved TRANSL) h

include TRANSL in
theorem blocks_of_env_preserved :
  ∀ e, blocks_of_env (Clight.globalenv tprog) e = Csem.blocks_of_env (Csem.globalenv prog) e :=
  fun e => blocksOfEnvPreserved _ _ (comp_env_preserved TRANSL) e


private def SstepSimulationResult (S : ExtSpec) (p : Csyntax.program)
    (tge : genv) (source source' : Csem.state)
    (target : Clight.state) (trace : Events.trace) : Prop :=
  ∃ target',
    (plus (fun g => step1 g S) tge target trace target' ∨
      (star (fun g => step1 g S) tge target trace target' ∧
        measure source' < measure source)) ∧
    match_states p tge source' target'

private theorem trTopValForValInv {ce : composite_env} {tge : genv}
    {e : Csem.env} {le : temp_env} {m : Mem.mem} {v : val} {ty : type}
    {sl : List Clight.statement} {a : Clight.expr} {tmps : List AST.ident}
    (h : tr_top ce tge e le m .For_val (.Eval v ty) sl a tmps) :
    sl = [] ∧ a.typeof = ty ∧ Clight.eval_expr tge e le m a v := by
  cases h with
  | tr_top_val_val _ _ _ _ hty heval => exact ⟨rfl, hty, heval⟩
  | tr_top_base _ _ _ _ _ htr => cases htr <;> simp_all

private theorem trTopValForEffectsInv {ce : composite_env} {tge : genv}
    {e : Csem.env} {le : temp_env} {m : Mem.mem} {v : val} {ty : type}
    {sl : List Clight.statement} {a : Clight.expr} {tmps : List AST.ident}
    (h : tr_top ce tge e le m .For_effects (.Eval v ty) sl a tmps) : sl = [] := by
  cases h with
  | tr_top_base _ _ _ _ _ htr => cases htr <;> rfl

private theorem tr_function.body {ce : composite_env} {f : Csyntax.function}
    {tf : Clight.function} (h : tr_function ce f tf) :
    tr_stmt ce f.fn_body tf.fn_body := by
  cases h
  assumption

private theorem tr_function.returnType {ce : composite_env} {f : Csyntax.function}
    {tf : Clight.function} (h : tr_function ce f tf) :
    tf.fn_return = f.fn_return := by
  cases h
  assumption

private theorem sstepSimulation {S : ExtSpec} {p : Csyntax.program}
    {tge : genv}
    (hce : tge.genv_cenv = (Csem.globalenv p).genv_cenv)
    (hsenv : (tge : Globalenvs.Senv.t) = (Csem.globalenv p : Globalenvs.Senv.t))
    {source trace source'} (hstep : Csem.sstep (Csem.globalenv p) S source trace source')
    {target} (hmatch : match_states p tge source target) :
    SstepSimulationResult S p tge source source' target trace := by
  cases hstep with
  | step_do_1 f x k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr with
          | tr_do _ _ hex =>
              cases hex with
              | tr_expr_stmt_intro sl a tmps htop hpos =>
                  refine ⟨.State tf .Sskip (Kseqlist sl tk) e le m,
                    .inr ⟨?_, by simp [measure]⟩, ?_⟩
                  · exact pushSeq S tge tf sl tk e le m
                  · exact .match_exprstates f x (.Kdo k) e m tf sl tk le .For_effects a tmps cu hlink
                      hfun ⟨htop tge e le m, hpos⟩
                      (.match_Kdo cu.prog_comp_env k a tk hcont)
  | step_do_2 f v ty k e m =>
      cases hmatch with
      | match_exprstates _ _ _ _ _ tf sl tk le dest a tmps cu hlink hpos hfun hcont =>
          cases hcont with
          | match_Kdo _ _ _ hcont =>
              have hsl := trTopValForEffectsInv hfun.tr
              subst sl
              refine ⟨.State tf .Sskip tk e le m,
                .inr ⟨star_refl _, by simp [measure]⟩, ?_⟩
              apply match_states.match_regularstates f .Sskip k e m tf .Sskip tk le cu hlink hpos .tr_skip
              assumption
  | step_seq f s1 s2 k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr with
          | tr_seq _ _ ts1 ts2 htr1 htr2 =>
              refine ⟨.State tf ts1 (.Kseq ts2 tk) e le m,
                .inl (plus_one' (.step_seq tf ts1 ts2 tk e le m)), ?_⟩
              exact .match_regularstates f s1 (.Kseq s2 k) e m tf ts1 (.Kseq ts2 tk) le cu hlink
                hfun htr1 (.match_Kseq cu.prog_comp_env s2 k ts2 tk htr2 hcont)
  | step_skip_seq f s k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr
          cases hcont with
          | match_Kseq _ _ _ ts tk htrs hcont =>
              refine ⟨.State tf ts tk e le m,
                .inl (plus_one' (.step_skip_seq tf ts tk e le m)), ?_⟩
              exact .match_regularstates f s k e m tf ts tk le cu hlink hfun htrs hcont
  | step_continue_seq f s k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr
          cases hcont with
          | match_Kseq _ _ _ ts tk htrs hcont =>
              refine ⟨.State tf .Scontinue tk e le m,
                .inl (plus_one' (.step_continue_seq tf ts tk e le m)), ?_⟩
              exact .match_regularstates f .Scontinue k e m tf .Scontinue tk le cu hlink
                hfun .tr_continue hcont
  | step_break_seq f s k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr
          cases hcont with
          | match_Kseq _ _ _ ts tk htrs hcont =>
              refine ⟨.State tf .Sbreak tk e le m,
                .inl (plus_one' (.step_break_seq tf ts tk e le m)), ?_⟩
              exact .match_regularstates f .Sbreak k e m tf .Sbreak tk le cu hlink hfun .tr_break hcont
  | step_ifthenelse_1 f a s1 s2 k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr with
          | tr_ifthenelse_empty _ out ta hex =>
              cases hex with
              | tr_expression_intro sl ta tmps htop hpos =>
                  refine ⟨.State tf .Sskip
                    (Kseqlist sl (.Kseq .Sskip tk)) e le m,
                    .inl ?_, ?_⟩
                  · exact plus_left_app (.step_seq tf (makeseq sl) .Sskip tk e le m)
                      (pushSeq S tge tf sl (.Kseq .Sskip tk) e le m)
                  · exact .match_exprstates f a (.Kifthenelse .Sskip .Sskip k) e m tf sl
                      (.Kseq .Sskip tk) le .For_val ta tmps cu hlink hfun ⟨htop tge e le m, hpos⟩
                      (.match_Kifthenelse_empty cu.prog_comp_env ta k tk hcont)
          | tr_ifthenelse _ _ _ out ta ts1 ts2 hex htr1 htr2 =>
              cases hex with
              | tr_expression_intro sl ta tmps htop hpos =>
                  refine ⟨.State tf .Sskip
                    (Kseqlist sl (.Kseq (.Sifthenelse ta ts1 ts2) tk))
                    e le m, .inl ?_, ?_⟩
                  · exact plus_left_app (.step_seq tf (makeseq sl) (.Sifthenelse ta ts1 ts2)
                      tk e le m)
                      (pushSeq S tge tf sl (.Kseq (.Sifthenelse ta ts1 ts2) tk) e le m)
                  · exact .match_exprstates f a (.Kifthenelse s1 s2 k) e m tf sl
                      (.Kseq (.Sifthenelse ta ts1 ts2) tk) le .For_val ta tmps cu hlink hfun
                      ⟨htop tge e le m, hpos⟩
                      (.match_Kifthenelse_1 cu.prog_comp_env ta s1 s2 k ts1 ts2 tk htr1 htr2 hcont)
  | step_ifthenelse_2 f v ty s1 s2 k e m b hb =>
      cases hmatch with
      | match_exprstates _ _ _ _ _ tf sl tk le dest a tmps cu hlink hpos hfun hmc =>
          cases hmc with
          | match_Kifthenelse_empty _ a _ tk hcont =>
              obtain ⟨rfl, hty, heval⟩ := trTopValForValInv hfun.tr
              cases b <;>
                refine ⟨.State tf .Sskip tk e le m,
                  .inr ⟨star_one' (step.step_skip_seq tf .Sskip tk e le m),
                    by simp [measure]⟩, ?_⟩ <;>
                exact .match_regularstates f .Sskip k e m tf .Sskip tk le cu hlink hpos .tr_skip hcont
          | match_Kifthenelse_1 _ a _ _ _ ts1 ts2 tk htr1 htr2 hcont =>
              obtain ⟨rfl, hty, heval⟩ := trTopValForValInv hfun.tr
              have hb' : bool_val v a.typeof m = some b := by simpa [hty] using hb
              cases b
              · refine ⟨.State tf ts2 tk e le m, .inl (plus_two'
                    (step.step_skip_seq tf (.Sifthenelse a ts1 ts2) tk e le m)
                    (step.step_ifthenelse tf a ts1 ts2 tk e le m v false heval hb')), ?_⟩
                exact .match_regularstates f s2 k e m tf ts2 tk le cu hlink hpos htr2 hcont
              · refine ⟨.State tf ts1 tk e le m, .inl (plus_two'
                    (step.step_skip_seq tf (.Sifthenelse a ts1 ts2) tk e le m)
                    (step.step_ifthenelse tf a ts1 ts2 tk e le m v true heval hb')), ?_⟩
                exact .match_regularstates f s1 k e m tf ts1 tk le cu hlink hpos htr1 hcont
  | step_while f x s k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr with
          | tr_while =>
              rename_i sout tbody hif hbody
              cases hif with
              | tr_if_intro sl a tmps htop hpos =>
                  let out := makeseq (sl ++ [makeif a .Sskip .Sbreak])
                  let kk := Kloop1 (.Ssequence out tbody) .Sskip tk
                  have hrun : plus (fun g => step1 g S) tge
                      (.State tf (.Sloop (.Ssequence out tbody) .Sskip) tk e le m) Events.E0
                      (.State tf .Sskip
                        (Kseqlist (sl ++ [makeif a .Sskip .Sbreak])
                          (.Kseq tbody kk)) e le m) := by
                    apply plus_left_app (step.step_loop tf
                      (.Ssequence out tbody) .Sskip tk e le m)
                    apply star_step' (step.step_seq tf out tbody kk e le m)
                    exact pushSeq S tge tf (sl ++ [makeif a .Sskip .Sbreak])
                      (.Kseq tbody kk) e le m
                  refine ⟨.State tf .Sskip
                      (Kseqlist sl
                        (.Kseq (makeif a .Sskip .Sbreak)
                          (.Kseq tbody (.Kloop1 (.Ssequence out tbody) .Sskip tk)))) e le m,
                    .inl ?_, ?_⟩
                  · simpa [out, kk, Kseqlist_app, Kseqlist] using hrun
                  · exact .match_exprstates f x (.Kwhile1 x s k) e m tf sl
                      (.Kseq (makeif a .Sskip .Sbreak)
                        (.Kseq tbody (.Kloop1 (.Ssequence out tbody) .Sskip tk)))
                      le .For_val a tmps cu hlink hfun ⟨htop tge e le m, hpos⟩
                      (.match_Kwhile1 cu.prog_comp_env x s k out a tbody tk
                        (.tr_if_intro x .Sskip .Sbreak sl a tmps htop hpos) hbody hcont)
  | step_while_false f v ty x s k e m hbool =>
      cases hmatch with
      | match_exprstates _ _ _ _ _ tf sl tk le dest a tmps cu hlink hpos hfun hmc =>
          cases hmc with
          | match_Kwhile1 =>
              rename_i out tbody tk' hif hbody hbase
              obtain ⟨rfl, hty, heval⟩ := trTopValForValInv hfun.tr
              let kk := Kloop1 (.Ssequence out tbody) .Sskip tk'
              have hb : bool_val v a.typeof m = some false := by
                simpa [hty] using hbool
              have htail : star (fun g => step1 g S) tge
                  (.State tf (makeif a .Sskip .Sbreak) (.Kseq tbody kk) e le m) Events.E0
                  (.State tf .Sskip tk' e le m) := by
                apply star_trans' (stepMakeif S tge tf a .Sskip .Sbreak (.Kseq tbody kk)
                  e le m v false heval hb)
                exact star_two'
                  (step.step_break_seq tf tbody kk e le m)
                  (step.step_break_loop1 tf
                    (.Ssequence out tbody) .Sskip tk' e le m)
              refine ⟨.State tf .Sskip tk' e le m,
                .inl (plus_left_app (step.step_skip_seq tf
                  (makeif a .Sskip .Sbreak) (.Kseq tbody kk) e le m) htail), ?_⟩
              exact .match_regularstates f .Sskip k e m tf .Sskip tk' le cu hlink hpos .tr_skip hbase
  | step_while_true f v ty x s k e m hbool =>
      cases hmatch with
      | match_exprstates _ _ _ _ _ tf sl tk le dest a tmps cu hlink hpos hfun hmc =>
          cases hmc with
          | match_Kwhile1 =>
              rename_i out tbody tk' hif hbody hbase
              obtain ⟨rfl, hty, heval⟩ := trTopValForValInv hfun.tr
              let kk := Kloop1 (.Ssequence out tbody) .Sskip tk'
              have hb : bool_val v a.typeof m = some true := by
                simpa [hty] using hbool
              have htail : star (fun g => step1 g S) tge
                  (.State tf (makeif a .Sskip .Sbreak) (.Kseq tbody kk) e le m) Events.E0
                  (.State tf tbody kk e le m) := by
                apply star_trans' (stepMakeif S tge tf a .Sskip .Sbreak (.Kseq tbody kk)
                  e le m v true heval hb)
                exact star_one' (.step_skip_seq tf tbody kk e le m)
              refine ⟨.State tf tbody kk e le m,
                .inl (plus_left_app (step.step_skip_seq tf
                  (makeif a .Sskip .Sbreak) (.Kseq tbody kk) e le m) htail), ?_⟩
              exact .match_regularstates f s (.Kwhile2 x s k) e m tf tbody kk le cu hlink hpos hbody
                (.match_Kwhile2 cu.prog_comp_env x s k out tbody tk' hif hbody hbase)
  | step_dowhile f x s k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr with
          | tr_dowhile =>
              rename_i sout tbody hif hbody
              refine ⟨.State tf tbody (.Kloop1 tbody sout tk) e le m,
                .inl (plus_one' (.step_loop tf tbody sout tk e le m)), ?_⟩
              exact .match_regularstates f s (.Kdowhile1 x s k) e m tf tbody
                (.Kloop1 tbody sout tk) le cu hlink hfun hbody
                (.match_Kdowhile1 cu.prog_comp_env x s k sout tbody tk hif hbody hcont)
  | step_skip_or_continue_dowhile f s0 x s k e m hs0 =>
      rcases hs0 with rfl | rfl
      · cases hmatch with
        | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
            cases htr
            cases hcont with
            | match_Kdowhile1 =>
                rename_i sout tbody tk' hif hbody hbase
                cases hif with
                | tr_if_intro sl a tmps htop hpos =>
                    let out := makeseq (sl ++ [makeif a .Sskip .Sbreak])
                    let kk := Kloop2 tbody out tk'
                    refine ⟨.State tf .Sskip
                      (Kseqlist sl
                        (.Kseq (makeif a .Sskip .Sbreak) kk)) e le m,
                      .inl ?_, ?_⟩
                    · apply plus_left_app
                        (step.step_skip_or_continue_loop1 tf tbody out
                          tk' e le m .Sskip (.inl rfl))
                      simpa [Events.E0, out, kk, Kseqlist_app,
                        Kseqlist] using
                        pushSeq S tge tf (sl ++ [makeif a .Sskip .Sbreak]) kk e le m
                    · exact .match_exprstates f x (.Kdowhile2 x s k) e m tf sl
                        (.Kseq (makeif a .Sskip .Sbreak) kk) le .For_val a tmps cu hlink
                        hfun ⟨htop tge e le m, hpos⟩
                        (.match_Kdowhile2 cu.prog_comp_env x s k out a tbody tk'
                          (.tr_if_intro x .Sskip .Sbreak sl a tmps htop hpos) hbody hbase)
      · cases hmatch with
        | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
            cases htr
            cases hcont with
            | match_Kdowhile1 =>
                rename_i sout tbody tk' hif hbody hbase
                cases hif with
                | tr_if_intro sl a tmps htop hpos =>
                    let out := makeseq (sl ++ [makeif a .Sskip .Sbreak])
                    let kk := Kloop2 tbody out tk'
                    refine ⟨.State tf .Sskip
                      (Kseqlist sl
                        (.Kseq (makeif a .Sskip .Sbreak) kk)) e le m,
                      .inl ?_, ?_⟩
                    · apply plus_left_app
                        (step.step_skip_or_continue_loop1 tf tbody out
                          tk' e le m .Scontinue (.inr rfl))
                      simpa [Events.E0, out, kk, Kseqlist_app,
                        Kseqlist] using
                        pushSeq S tge tf (sl ++ [makeif a .Sskip .Sbreak]) kk e le m
                    · exact .match_exprstates f x (.Kdowhile2 x s k) e m tf sl
                        (.Kseq (makeif a .Sskip .Sbreak) kk) le .For_val a tmps cu hlink
                        hfun ⟨htop tge e le m, hpos⟩
                        (.match_Kdowhile2 cu.prog_comp_env x s k out a tbody tk'
                          (.tr_if_intro x .Sskip .Sbreak sl a tmps htop hpos) hbody hbase)
  | step_dowhile_false f v ty x s k e m hbool =>
      cases hmatch with
      | match_exprstates _ _ _ _ _ tf sl tk le dest a tmps cu hlink hpos hfun hmc =>
          cases hmc with
          | match_Kdowhile2 =>
              rename_i out tbody tk' hif hbody hbase
              obtain ⟨rfl, hty, heval⟩ := trTopValForValInv hfun.tr
              let kk := Kloop2 tbody out tk'
              have hb : bool_val v a.typeof m = some false := by
                simpa [hty] using hbool
              have htail : star (fun g => step1 g S) tge
                  (.State tf (makeif a .Sskip .Sbreak) kk e le m) Events.E0
                  (.State tf .Sskip tk' e le m) := by
                apply star_trans' (stepMakeif S tge tf a .Sskip .Sbreak kk
                  e le m v false heval hb)
                exact star_one' (step.step_break_loop2 tf tbody out tk' e le m)
              refine ⟨.State tf .Sskip tk' e le m,
                .inl (plus_left_app (step.step_skip_seq tf
                  (makeif a .Sskip .Sbreak) kk e le m) htail), ?_⟩
              exact .match_regularstates f .Sskip k e m tf .Sskip tk' le cu hlink hpos .tr_skip hbase
  | step_dowhile_true f v ty x s k e m hbool =>
      cases hmatch with
      | match_exprstates _ _ _ _ _ tf sl tk le dest a tmps cu hlink hpos hfun hmc =>
          cases hmc with
          | match_Kdowhile2 =>
              rename_i out tbody tk' hif hbody hbase
              obtain ⟨rfl, hty, heval⟩ := trTopValForValInv hfun.tr
              let kk := Kloop2 tbody out tk'
              have hb : bool_val v a.typeof m = some true := by
                simpa [hty] using hbool
              have htail : star (fun g => step1 g S) tge
                  (.State tf (makeif a .Sskip .Sbreak) kk e le m) Events.E0
                  (.State tf (.Sloop tbody out) tk' e le m) := by
                apply star_trans' (stepMakeif S tge tf a .Sskip .Sbreak kk
                  e le m v true heval hb)
                exact star_one' (step.step_skip_loop2 tf tbody out tk' e le m)
              refine ⟨.State tf (.Sloop tbody out) tk' e le m,
                .inl (plus_left_app (step.step_skip_seq tf
                  (makeif a .Sskip .Sbreak) kk e le m) htail), ?_⟩
              exact .match_regularstates f (.Sdowhile x s) k e m tf (.Sloop tbody out) tk'
                le cu hlink hpos (.tr_dowhile x s out tbody hif hbody) hbase
  | step_break_while f x s k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr
          cases hcont with
          | match_Kwhile2 _ _ _ _ sout tbody tk hif hbody hcont =>
              refine ⟨.State tf .Sskip tk e le m,
                .inl (plus_one' (.step_break_loop1 tf (.Ssequence sout tbody) .Sskip tk e le m)), ?_⟩
              exact .match_regularstates f .Sskip k e m tf .Sskip tk le cu hlink hfun .tr_skip hcont
  | step_skip_or_continue_while f s0 x s k e m hs0 =>
      rcases hs0 with rfl | rfl
      · cases hmatch with
        | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
            cases htr
            cases hcont with
            | match_Kwhile2 =>
                rename_i sout tbody tk' hif hbody hbase
                refine ⟨.State tf (.Sloop (.Ssequence sout tbody) .Sskip) tk' e le m,
                  .inl (plus_two'
                    (step.step_skip_or_continue_loop1 tf (.Ssequence sout tbody) .Sskip
                      tk' e le m .Sskip (.inl rfl))
                    (step.step_skip_loop2 tf (.Ssequence sout tbody) .Sskip tk' e le m)), ?_⟩
                exact .match_regularstates f (.Swhile x s) k e m tf
                  (.Sloop (.Ssequence sout tbody) .Sskip) tk' le cu hlink hfun
                  (.tr_while x s sout tbody hif hbody) hbase
      · cases hmatch with
        | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
            cases htr
            cases hcont with
            | match_Kwhile2 =>
                rename_i sout tbody tk' hif hbody hbase
                refine ⟨.State tf (.Sloop (.Ssequence sout tbody) .Sskip) tk' e le m,
                  .inl (plus_two'
                    (step.step_skip_or_continue_loop1 tf (.Ssequence sout tbody) .Sskip
                      tk' e le m .Scontinue (.inr rfl))
                    (step.step_skip_loop2 tf (.Ssequence sout tbody) .Sskip tk' e le m)), ?_⟩
                exact .match_regularstates f (.Swhile x s) k e m tf
                  (.Sloop (.Ssequence sout tbody) .Sskip) tk' le cu hlink hfun
                  (.tr_while x s sout tbody hif hbody) hbase
  | step_break_dowhile f x s k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr
          cases hcont with
          | match_Kdowhile1 _ _ _ _ sout tbody tk hif hbody hcont =>
              refine ⟨.State tf .Sskip tk e le m,
                .inl (plus_one' (.step_break_loop1 tf tbody sout tk e le m)), ?_⟩
              exact .match_regularstates f .Sskip k e m tf .Sskip tk le cu hlink hfun .tr_skip hcont
  | step_for_start f a1 a2 a3 s k e m hne =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr with
          | tr_for_1 => exact (hne rfl).elim
          | tr_for_2 =>
              rename_i sout ta1 ta3 tbody _ htra1 hif htra3 hbody
              let loop := Sloop (.Ssequence sout tbody) ta3
              refine ⟨.State tf ta1 (.Kseq loop tk) e le m,
                .inl (plus_one' (.step_seq tf ta1 loop tk e le m)), ?_⟩
              exact .match_regularstates f a1 (.Kseq (.Sfor .Sskip a2 a3 s) k) e m
                tf ta1 (.Kseq loop tk) le cu hlink hfun htra1
                (.match_Kseq cu.prog_comp_env (.Sfor .Sskip a2 a3 s) k loop tk
                  (.tr_for_1 a2 a3 s sout ta3 tbody hif htra3 hbody) hcont)
  | step_for f a2 a3 s k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr with
          | tr_for_1 =>
              rename_i sout ta3 tbody hif htra3 hbody
              cases hif with
              | tr_if_intro sl a tmps htop hpos =>
                  let out := makeseq (sl ++ [makeif a .Sskip .Sbreak])
                  let kk := Kloop1 (.Ssequence out tbody) ta3 tk
                  have hrun : plus (fun g => step1 g S) tge
                      (.State tf (.Sloop (.Ssequence out tbody) ta3) tk e le m) Events.E0
                      (.State tf .Sskip
                        (Kseqlist (sl ++ [makeif a .Sskip .Sbreak])
                          (.Kseq tbody kk)) e le m) := by
                    apply plus_left_app (step.step_loop tf
                      (.Ssequence out tbody) ta3 tk e le m)
                    apply star_step'
                      (step.step_seq tf out tbody kk e le m)
                    exact pushSeq S tge tf (sl ++ [makeif a .Sskip .Sbreak])
                      (.Kseq tbody kk) e le m
                  refine ⟨.State tf .Sskip
                    (Kseqlist sl
                      (.Kseq (makeif a .Sskip .Sbreak)
                        (.Kseq tbody (.Kloop1 (.Ssequence out tbody) ta3 tk)))) e le m,
                    .inl ?_, ?_⟩
                  · simpa [out, kk, Kseqlist_app,
                      Kseqlist] using hrun
                  · exact .match_exprstates f a2 (.Kfor2 a2 a3 s k) e m tf sl
                      (.Kseq (makeif a .Sskip .Sbreak)
                        (.Kseq tbody (.Kloop1 (.Ssequence out tbody) ta3 tk)))
                      le .For_val a tmps cu hlink hfun ⟨htop tge e le m, hpos⟩
                      (.match_Kfor2 cu.prog_comp_env a2 a3 s k out a ta3 tbody tk
                        (.tr_if_intro a2 .Sskip .Sbreak sl a tmps htop hpos)
                        htra3 hbody hcont)
          | tr_for_2 =>
              rename_i _ _ _ _ hne _ _ _ _
              exact (hne rfl).elim
  | step_for_false f v ty a2 a3 s k e m hbool =>
      cases hmatch with
      | match_exprstates _ _ _ _ _ tf sl tk le dest a tmps cu hlink hpos hfun hmc =>
          cases hmc with
          | match_Kfor2 =>
              rename_i out ta3 tbody tk' hif htra3 hbody hbase
              obtain ⟨rfl, hty, heval⟩ := trTopValForValInv hfun.tr
              let kk := Kloop1 (.Ssequence out tbody) ta3 tk'
              have hb : bool_val v a.typeof m = some false := by
                simpa [hty] using hbool
              have htail : star (fun g => step1 g S) tge
                  (.State tf (makeif a .Sskip .Sbreak) (.Kseq tbody kk) e le m) Events.E0
                  (.State tf .Sskip tk' e le m) := by
                apply star_trans' (stepMakeif S tge tf a .Sskip .Sbreak (.Kseq tbody kk)
                  e le m v false heval hb)
                exact star_two'
                  (step.step_break_seq tf tbody kk e le m)
                  (step.step_break_loop1 tf
                    (.Ssequence out tbody) ta3 tk' e le m)
              refine ⟨.State tf .Sskip tk' e le m,
                .inl (plus_left_app (step.step_skip_seq tf
                  (makeif a .Sskip .Sbreak) (.Kseq tbody kk) e le m) htail), ?_⟩
              exact .match_regularstates f .Sskip k e m tf .Sskip tk' le cu hlink hpos .tr_skip hbase
  | step_for_true f v ty a2 a3 s k e m hbool =>
      cases hmatch with
      | match_exprstates _ _ _ _ _ tf sl tk le dest a tmps cu hlink hpos hfun hmc =>
          cases hmc with
          | match_Kfor2 =>
              rename_i out ta3 tbody tk' hif htra3 hbody hbase
              obtain ⟨rfl, hty, heval⟩ := trTopValForValInv hfun.tr
              let kk := Kloop1 (.Ssequence out tbody) ta3 tk'
              have hb : bool_val v a.typeof m = some true := by
                simpa [hty] using hbool
              have htail : star (fun g => step1 g S) tge
                  (.State tf (makeif a .Sskip .Sbreak) (.Kseq tbody kk) e le m) Events.E0
                  (.State tf tbody kk e le m) := by
                apply star_trans' (stepMakeif S tge tf a .Sskip .Sbreak (.Kseq tbody kk)
                  e le m v true heval hb)
                exact star_one' (step.step_skip_seq tf tbody kk e le m)
              refine ⟨.State tf tbody kk e le m,
                .inl (plus_left_app (step.step_skip_seq tf
                  (makeif a .Sskip .Sbreak) (.Kseq tbody kk) e le m) htail), ?_⟩
              exact .match_regularstates f s (.Kfor3 a2 a3 s k) e m tf tbody kk le cu hlink hpos hbody
                (.match_Kfor3 cu.prog_comp_env a2 a3 s k ta3 out tbody tk'
                  hif htra3 hbody hbase)
  | step_skip_or_continue_for3 f x a2 a3 s k e m hx =>
      rcases hx with rfl | rfl
      · cases hmatch with
        | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
            cases htr
            cases hcont with
            | match_Kfor3 =>
                rename_i ta3 sout tbody tk' hif htra3 hbody hbase
                refine ⟨.State tf ta3
                  (.Kloop2 (.Ssequence sout tbody) ta3 tk') e le m,
                  .inl (plus_one' (step.step_skip_or_continue_loop1 tf
                    (.Ssequence sout tbody) ta3 tk' e le m .Sskip (.inl rfl))), ?_⟩
                exact .match_regularstates f a3 (.Kfor4 a2 a3 s k) e m tf ta3
                  (.Kloop2 (.Ssequence sout tbody) ta3 tk') le cu hlink hfun htra3
                  (.match_Kfor4 cu.prog_comp_env a2 a3 s k ta3 sout tbody tk'
                    hif htra3 hbody hbase)
      · cases hmatch with
        | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
            cases htr
            cases hcont with
            | match_Kfor3 =>
                rename_i ta3 sout tbody tk' hif htra3 hbody hbase
                refine ⟨.State tf ta3
                  (.Kloop2 (.Ssequence sout tbody) ta3 tk') e le m,
                  .inl (plus_one' (step.step_skip_or_continue_loop1 tf
                    (.Ssequence sout tbody) ta3 tk' e le m .Scontinue (.inr rfl))), ?_⟩
                exact .match_regularstates f a3 (.Kfor4 a2 a3 s k) e m tf ta3
                  (.Kloop2 (.Ssequence sout tbody) ta3 tk') le cu hlink hfun htra3
                  (.match_Kfor4 cu.prog_comp_env a2 a3 s k ta3 sout tbody tk'
                    hif htra3 hbody hbase)
  | step_break_for3 f a2 a3 s k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr
          cases hcont with
          | match_Kfor3 =>
              rename_i ta3 sout tbody tk' hif htra3 hbody hbase
              refine ⟨.State tf .Sskip tk' e le m,
                .inl (plus_one' (.step_break_loop1 tf (.Ssequence sout tbody) ta3 tk' e le m)), ?_⟩
              exact .match_regularstates f .Sskip k e m tf .Sskip tk' le cu hlink hfun .tr_skip hbase
  | step_skip_for4 f a2 a3 s k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr
          cases hcont with
          | match_Kfor4 =>
              rename_i ta3 sout tbody tk' hif htra3 hbody hbase
              refine ⟨.State tf (.Sloop (.Ssequence sout tbody) ta3) tk' e le m,
                .inl (plus_one' (.step_skip_loop2 tf (.Ssequence sout tbody) ta3 tk' e le m)), ?_⟩
              exact .match_regularstates f (.Sfor .Sskip a2 a3 s) k e m tf
                (.Sloop (.Ssequence sout tbody) ta3) tk' le cu hlink hfun
                (.tr_for_1 a2 a3 s sout ta3 tbody hif htra3 hbody) hbase
  | step_return_0 f k e m m' hfree =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr
          have hfree' : Mem.free_list m (blocks_of_env tge e) = some m' := by
            rw [blocksOfEnvPreserved (Csem.globalenv p) tge hce e]
            exact hfree
          refine ⟨.Returnstate .Vundef (call_cont tk) m',
            .inl (plus_one' (.step_return_0 tf tk e le m m' hfree')), ?_⟩
          exact .match_returnstates .Vundef (Csem.call_cont k) m' (call_cont tk)
            (fun ce => match_cont_call_cont _ _ _ hcont ce)
  | step_return_1 f x k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr with
          | tr_return_some _ out a hex =>
              cases hex with
              | tr_expression_intro sl a tmps htop hpos =>
                  refine ⟨.State tf .Sskip
                    (Kseqlist sl (.Kseq (.Sreturn (some a)) tk)) e le m,
                    .inl ?_, ?_⟩
                  · exact plus_left_app (.step_seq tf (makeseq sl) (.Sreturn (some a)) tk e le m)
                      (pushSeq S tge tf sl (.Kseq (.Sreturn (some a)) tk) e le m)
                  · exact .match_exprstates f x (.Kreturn k) e m tf sl
                      (.Kseq (.Sreturn (some a)) tk) le .For_val a tmps cu hlink hfun
                      ⟨htop tge e le m, hpos⟩
                      (.match_Kreturn cu.prog_comp_env k a tk hcont)
  | step_return_2 f v1 ty k e m v2 m' hcast hfree =>
      cases hmatch with
      | match_exprstates _ _ _ _ _ tf sl tk le dest a tmps cu hlink hpos hfun hmc =>
          cases hmc with
          | match_Kreturn _ _ a tk' hbase =>
              obtain ⟨rfl, hty, heval⟩ := trTopValForValInv hfun.tr
              have hcast' : sem_cast v1 a.typeof tf.fn_return m = some v2 := by
                rw [hty, tr_function.returnType hpos]
                exact hcast
              have hfree' : Mem.free_list m (blocks_of_env tge e) = some m' := by
                rw [blocksOfEnvPreserved (Csem.globalenv p) tge hce e]
                exact hfree
              refine ⟨.Returnstate v2 (call_cont tk') m',
                .inl (plus_two'
                  (step.step_skip_seq tf (.Sreturn (some a)) tk' e le m)
                  (step.step_return_1 tf a tk' e le m v1 v2 m'
                    heval hcast' hfree')), ?_⟩
              exact .match_returnstates v2 (Csem.call_cont k) m' (call_cont tk')
                (fun ce => match_cont_call_cont _ _ _ hbase ce)
  | step_skip_call f k e m m' hcall hfree =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr
          have hfree' : Mem.free_list m (blocks_of_env tge e) = some m' := by
            rw [blocksOfEnvPreserved (Csem.globalenv p) tge hce e]
            exact hfree
          refine ⟨.Returnstate .Vundef tk m',
            .inl (plus_one' (.step_skip_call tf tk e le m m'
              (match_cont_isCallCont hcont ((Csem.isCallCont_iff _).2 hcall)) hfree')), ?_⟩
          exact .match_returnstates .Vundef k m' tk
            (fun ce => match_cont_atAnyCenv hcont ((Csem.isCallCont_iff _).2 hcall))
  | step_switch f x ls k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr with
          | tr_switch _ tls out a tlbl hex hlbl =>
              cases hex with
              | tr_expression_intro sl a tmps htop hpos =>
                  refine ⟨.State tf .Sskip
                    (Kseqlist sl (.Kseq (.Sswitch a tlbl) tk)) e le m,
                    .inl ?_, ?_⟩
                  · exact plus_left_app (.step_seq tf (makeseq sl) (.Sswitch a tlbl) tk e le m)
                      (pushSeq S tge tf sl (.Kseq (.Sswitch a tlbl) tk) e le m)
                  · exact .match_exprstates f x (.Kswitch1 ls k) e m tf sl
                      (.Kseq (.Sswitch a tlbl) tk) le .For_val a tmps cu hlink hfun
                      ⟨htop tge e le m, hpos⟩
                      (.match_Kswitch1 cu.prog_comp_env ls k a tlbl tk hlbl hcont)
  | step_expr_switch f ty ls k e m v n hswitch =>
      cases hmatch with
      | match_exprstates _ _ _ _ _ tf sl tk le dest a tmps cu hlink hpos hfun hmc =>
          cases hmc with
          | match_Kswitch1 _ _ _ a tls tk' hlbl hbase =>
              obtain ⟨rfl, hty, heval⟩ := trTopValForValInv hfun.tr
              have hswitch' : sem_switch_arg v a.typeof = some n := by
                simpa [hty] using hswitch
              refine ⟨.State tf
                  (seq_of_labeled_statement (select_switch n tls))
                  (.Kswitch tk') e le m,
                .inl (plus_two'
                  (step.step_skip_seq tf (.Sswitch a tls) tk' e le m)
                  (step.step_switch tf a tls tk' e le m v n
                    heval hswitch')), ?_⟩
              exact .match_regularstates f (Csem.seq_of_labeled_statement (Csem.select_switch n ls))
                (.Kswitch2 k) e m tf
                (seq_of_labeled_statement (select_switch n tls))
                (.Kswitch tk') le cu hlink hpos
                (tr_seq_of_labeled_statement _ _ _ (tr_select_switch _ n _ _ hlbl))
                (.match_Kswitch2 cu.prog_comp_env k tk' hbase)
  | step_skip_break_switch f x k e m hx =>
      rcases hx with rfl | rfl
      · cases hmatch with
        | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
            cases htr
            cases hcont with
            | match_Kswitch2 _ _ tk' hbase =>
                refine ⟨.State tf .Sskip tk' e le m,
                  .inl (plus_one' (.step_skip_break_switch tf .Sskip tk' e le m (.inl rfl))), ?_⟩
                exact .match_regularstates f .Sskip k e m tf .Sskip tk' le cu hlink hfun .tr_skip hbase
      · cases hmatch with
        | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
            cases htr
            cases hcont with
            | match_Kswitch2 _ _ tk' hbase =>
                refine ⟨.State tf .Sskip tk' e le m,
                  .inl (plus_one' (.step_skip_break_switch tf .Sbreak tk' e le m (.inr rfl))), ?_⟩
                exact .match_regularstates f .Sskip k e m tf .Sskip tk' le cu hlink hfun .tr_skip hbase
  | step_continue_switch f k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr
          cases hcont with
          | match_Kswitch2 _ _ tk' hbase =>
              refine ⟨.State tf .Scontinue tk' e le m,
                .inl (plus_one' (.step_continue_switch tf tk' e le m)), ?_⟩
              exact .match_regularstates f .Scontinue k e m tf .Scontinue tk' le cu hlink
                hfun .tr_continue hbase
  | step_label f lbl s k e m =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr with
          | tr_label _ _ tbody hbody =>
              refine ⟨.State tf tbody tk e le m,
                .inl (plus_one' (.step_label tf lbl tbody tk e le m)), ?_⟩
              exact .match_regularstates f s k e m tf tbody tk le cu hlink hfun hbody hcont
  | step_goto f lbl k e m s' k' hfind =>
      cases hmatch with
      | match_regularstates _ _ _ _ _ tf ts tk le cu hlink hfun htr hcont =>
          cases htr
          have hf := trFindLabel (p := p) (tge := tge) (lbl := lbl)
            (tr_function.body hfun)
            (Csem.call_cont k) (call_cont tk)
            (match_cont_call_cont _ _ _ hcont cu.prog_comp_env)
          unfold FindLabelResult at hf
          rw [hfind] at hf
          obtain ⟨ts', tk', hfind', htr', hcont'⟩ := hf
          refine ⟨.State tf ts' tk' e le m,
            .inl (plus_one' (.step_goto tf lbl tk e le m ts' tk' hfind')), ?_⟩
          exact .match_regularstates f s' k' e m tf ts' tk' le cu hlink hfun htr' hcont'
  | step_external_function ef targs tres cc vargs k m vres trace m' hext =>
      cases hmatch with
      | match_callstates _ _ _ _ tfd tk cu hlink htr hcont =>
          cases htr
          have hext' : Events.external_call S ef tge vargs m trace vres m' := by
            rw [hsenv]
            exact hext
          refine ⟨.Returnstate vres tk m',
            .inl (plus_one' (.step_external_function ef targs tres cc vargs tk m
              vres trace m' hext')), ?_⟩
          exact .match_returnstates vres k m' tk hcont
  | step_internal_function f vargs k m e m1 m2 hnorep halloc hbind =>
      cases hmatch with
      | match_callstates _ _ _ _ tfd tk cu hlink htr hcont =>
          cases htr with
          | tr_internal _ tf hfun =>
              cases hfun with
              | tr_function_intro hbody hret hcc hparams hvars =>
                  let tle := create_undef_temps tf.fn_temps
                  have hentry : function_entry1 tge tf vargs m e tle m2 := by
                    apply function_entry1.function_entry1_intro m1
                    · simpa only [Csyntax.var_names, Clight.var_names,
                        hparams, hvars] using hnorep
                    · simpa only [Csem.empty_env, empty_env,
                        hparams, hvars] using
                        (allocVariablesPreserved hce halloc)
                    · simpa [hparams] using bindParametersPreserved hce hbind
                    · rfl
                  refine ⟨.State tf tf.fn_body tk e tle m2,
                    .inl (plus_one' (.step_internal_function tf vargs tk m e tle m2 hentry)), ?_⟩
                  exact .match_regularstates f f.fn_body k e m2 tf tf.fn_body tk tle cu hlink
                    (.tr_function_intro f tf hbody hret hcc hparams hvars) hbody
                    (hcont cu.prog_comp_env)
  | step_returnstate v f e C ty k m =>
      cases hmatch with
      | match_returnstates _ _ _ tk hcont =>
          have hc := hcont p.prog_comp_env
          cases hc with
          | match_Kcall =>
              rename_i optid tf le sl tk' a dest tmps cu hlink hfun hleft htop hmc
              refine ⟨.State tf .Sskip (Kseqlist sl tk') e
                  (set_opttemp optid v le) m,
                .inl (plus_one' (.step_returnstate v optid tf e le
                  (Kseqlist sl tk') m)), ?_⟩
              exact .match_exprstates f (C (.Eval v ty)) k e m tf sl tk'
                (set_opttemp optid v le) dest a tmps cu hlink hfun (htop v m) hmc




include TRANSL in
theorem sstep_simulation :
  ∀ S1 t S2, Csem.sstep (Csem.globalenv prog) S S1 t S2 →
  ∀ S1' (_MS : match_states prog (Clight.globalenv tprog) S1 S1'),
  ∃ S2',
     (plus (fun g => step1 g S) (Clight.globalenv tprog) S1' t S2' ∨
       (star (fun g => step1 g S) (Clight.globalenv tprog) S1' t S2' ∧ measure S2 < measure S1))
  ∧ match_states prog (Clight.globalenv tprog) S2 S2' := by
  intro S1 t S2 h S1' MS
  exact sstepSimulation (comp_env_preserved TRANSL) (programSenvEq TRANSL) h MS

/-! Semantic preservation -/

include TRANSL in
theorem simulation :
  ∀ S1 t S2, Cstrategy.step (Csem.globalenv prog) S S1 t S2 →
  ∀ S1' (_MS : match_states prog (Clight.globalenv tprog) S1 S1'),
  ∃ S2',
     (plus (fun g => step1 g S) (Clight.globalenv tprog) S1' t S2' ∨
       (star (fun g => step1 g S) (Clight.globalenv tprog) S1' t S2' ∧ measure S2 < measure S1))
  ∧ match_states prog (Clight.globalenv tprog) S2 S2' := by
  intro S1 t S2 STEP
  rcases STEP with STEP | STEP
  · exact estep_simulation TRANSL S S1 t S2 STEP
  · exact sstep_simulation TRANSL S S1 t S2 STEP

include TRANSL in
theorem transl_initial_states :
  ∀ S,
  Csem.initial_state prog S →
  ∃ S', Clight.initial_state tprog S' ∧ match_states prog (Clight.globalenv tprog) S S' := by
  intro S0 H
  cases H with
  | initial_state_intro b f m0 hmem hsymbol hfun htype =>
      obtain ⟨cu, tf, FIND, TR, hlink⟩ := function_ptr_translated TRANSL b f hfun
      refine ⟨Callstate tf [] Kstop m0, ?_, ?_⟩
      · refine .initial_state_intro b tf m0 ?_ ?_ FIND ?_
        · exact Globalenvs.Genv.init_mem_match TRANSL.1 _ hmem
        · rw [show tprog.prog_main = prog.prog_main from TRANSL.1.2.1]
          exact (symbols_preserved TRANSL _).trans hsymbol
        · rw [type_of_fundef_preserved _ _ _ TR]; exact htype
      · exact .match_callstates f [] .Kstop m0 tf .Kstop cu hlink TR (fun ce => .match_Kstop ce)

theorem transl_final_states :
  ∀ S S' r,
  match_states prog (Clight.globalenv tprog) S S' → Csem.final_state S r →
    Clight.final_state S' r := by
  intro S S' r H H0
  cases H0 with
  | final_state_intro r m =>
      cases H with
      | match_returnstates _ _ _ tk MK =>
          have hc := MK prog.prog_comp_env
          cases hc
          exact .final_state_intro r m

include TRANSL in
theorem transl_program_correct :
  forward_simulation (Cstrategy.semantics S prog) (Clight.semantics1 S tprog) := by
  -- Lean: Rocq's order `ltof _ measure` is `fun a b => measure a < measure b`.
  refine forward_simulation_star_wf _ _ ?_ (match_states prog (Clight.globalenv tprog))
    (transl_initial_states TRANSL) transl_final_states (fun a b => measure a < measure b)
    (InvImage.wf measure Nat.lt_wfRel.wf) (simulation TRANSL S)
  intro id
  exact congrArg (Globalenvs.Senv.t.public_symbol · id) (senv_preserved_eq TRANSL).symm

end PRESERVATION

/-! ## Commutation with linking -/

instance TransfSimplExprLink : TransfLink match_prog where
  transf_link := by
    intro p1 p2 tp1 tp2 p L H1 H2
    refine Ctypes.link_match_program_gen tr_fundef ?_ p1 p2 tp1 tp2 p L H1 H2
    -- Rocq: Local Transparent Linker_fundef.
    intro ctx1 ctx2 f1 tf1 f2 tf2 f hl hm1 hm2
    change Ctypes.link_fundef f1 f2 = some f at hl
    show ∃ tf, Ctypes.link_fundef tf1 tf2 = some tf ∧ _
    cases hm1 with
    | tr_internal fi tfi htf1 =>
        cases hm2 with
        | tr_internal => simp [Ctypes.link_fundef] at hl
        | tr_external ef targs tres cconv =>
            cases ef <;> simp [Ctypes.link_fundef] at hl
            subst hl
            exact ⟨.Internal tfi, rfl, .inl (.tr_internal _ _ htf1)⟩
    | tr_external ef targs tres cconv =>
        cases hm2 with
        | tr_internal fi tfi htf2 =>
            cases ef <;> simp [Ctypes.link_fundef] at hl
            subst hl
            exact ⟨.Internal tfi, rfl, .inr (.tr_internal _ _ htf2)⟩
        | tr_external ef' targs' tres' cconv' =>
            simp only [Ctypes.link_fundef] at hl
            split at hl
            · rename_i hc
              cases hl
              exact ⟨.External ef targs tres cconv, by simp only [Ctypes.link_fundef, if_pos hc],
                .inl (.tr_external _ _ _ _)⟩
            · cases hl

end CompCert.SimplExprproof

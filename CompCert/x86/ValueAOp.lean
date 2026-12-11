/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-                Xavier Leroy, INRIA Paris                            -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.lib.Coqlib
import CompCert.driver.Compopts
import CompCert.common.Values
import CompCert.x86.Op
import CompCert.backend.RTL
import CompCert.backend.ValueDomain

-- Lean port of CompCert 3.17 x86/ValueAOp.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.ValueAOp

-- Rocq: Require Import Coqlib Compopts.
-- Rocq: Require Import AST Integers Floats Values Memory Globalenvs.
-- Rocq: Require Import Op RTL ValueDomain.
-- Lean: `tt` is `()`.
open CompCert.Coqlib CompCert.Compopts CompCert.AST CompCert.Integers CompCert.Floats
  CompCert.Values CompCert.Globalenvs CompCert.Op CompCert.RTL CompCert.ValueDomain

/-! Value analysis for x86_64 operators -/

def eval_static_condition (cond : condition) (vl : List aval) : abool :=
  match cond, vl with
  | Ccomp c, [v1, v2] => cmp_bool c v1 v2
  | Ccompu c, [v1, v2] => cmpu_bool c v1 v2
  | Ccompimm c n, [v1] => cmp_bool c v1 (I n)
  | Ccompuimm c n, [v1] => cmpu_bool c v1 (I n)
  | Ccompl c, [v1, v2] => cmpl_bool c v1 v2
  | Ccomplu c, [v1, v2] => cmplu_bool c v1 v2
  | Ccomplimm c n, [v1] => cmpl_bool c v1 (L n)
  | Ccompluimm c n, [v1] => cmplu_bool c v1 (L n)
  | Ccompf c, [v1, v2] => cmpf_bool c v1 v2
  | Cnotcompf c, [v1, v2] => cnot (cmpf_bool c v1 v2)
  | Ccompfs c, [v1, v2] => cmpfs_bool c v1 v2
  | Cnotcompfs c, [v1, v2] => cnot (cmpfs_bool c v1 v2)
  | Cmaskzero n, [v1] => maskzero v1 n
  | Cmasknotzero n, [v1] => cnot (maskzero v1 n)
  | _, _ => Bnone

def eval_static_addressing_32 (addr : addressing) (vl : List aval) : aval :=
  match addr, vl with
  | Aindexed n, [v1] => add v1 (I (Int.repr n))
  | Aindexed2 n, [v1, v2] => add (add v1 v2) (I (Int.repr n))
  | Ascaled sc ofs, [v1] => add (mul v1 (I (Int.repr sc))) (I (Int.repr ofs))
  | Aindexed2scaled sc ofs, [v1, v2] => add v1 (add (mul v2 (I (Int.repr sc))) (I (Int.repr ofs)))
  | Aglobal s ofs, [] => Ptr (Gl s ofs)
  | Abased s ofs, [v1] => add (Ptr (Gl s ofs)) v1
  | Abasedscaled sc s ofs, [v1] => add (Ptr (Gl s ofs)) (mul v1 (I (Int.repr sc)))
  | Ainstack ofs, [] => Ptr (Stk ofs)
  | _, _ => Vbot

def eval_static_addressing_64 (addr : addressing) (vl : List aval) : aval :=
  match addr, vl with
  | Aindexed n, [v1] => addl v1 (L (Int64.repr n))
  | Aindexed2 n, [v1, v2] => addl (addl v1 v2) (L (Int64.repr n))
  | Ascaled sc ofs, [v1] => addl (mull v1 (L (Int64.repr sc))) (L (Int64.repr ofs))
  | Aindexed2scaled sc ofs, [v1, v2] =>
      addl v1 (addl (mull v2 (L (Int64.repr sc))) (L (Int64.repr ofs)))
  | Aglobal s ofs, [] => Ptr (Gl s ofs)
  | Abased s ofs, [v1] => addl (Ptr (Gl s ofs)) v1
  | Abasedscaled sc s ofs, [v1] => addl (Ptr (Gl s ofs)) (mull v1 (L (Int64.repr sc)))
  | Ainstack ofs, [] => Ptr (Stk ofs)
  | _, _ => Vbot

def eval_static_addressing (addr : addressing) (vl : List aval) : aval :=
  if Archi.ptr64
  then eval_static_addressing_64 addr vl
  else eval_static_addressing_32 addr vl

def eval_static_operation (op : operation) (vl : List aval) : aval :=
  match op, vl with
  | Omove, [v1] => v1
  | Ointconst n, [] => I n
  | Olongconst n, [] => L n
  | Ofloatconst n, [] => if propagate_float_constants () then F n else ntop
  | Osingleconst n, [] => if propagate_float_constants () then FS n else ntop
  | Oindirectsymbol id, [] => Ifptr (Gl id Ptrofs.zero)
  | Ocast8signed, [v1] => sign_ext 8 v1
  | Ocast8unsigned, [v1] => zero_ext 8 v1
  | Ocast16signed, [v1] => sign_ext 16 v1
  | Ocast16unsigned, [v1] => zero_ext 16 v1
  | Oneg, [v1] => neg v1
  | Osub, [v1, v2] => sub v1 v2
  | Omul, [v1, v2] => mul v1 v2
  | Omulimm n, [v1] => mul v1 (I n)
  | Omulhs, [v1, v2] => mulhs v1 v2
  | Omulhu, [v1, v2] => mulhu v1 v2
  | Odiv, [v1, v2] => divs v1 v2
  | Odivu, [v1, v2] => divu v1 v2
  | Omod, [v1, v2] => mods v1 v2
  | Omodu, [v1, v2] => modu v1 v2
  | Oand, [v1, v2] => and v1 v2
  | Oandimm n, [v1] => and v1 (I n)
  | Oor, [v1, v2] => or v1 v2
  | Oorimm n, [v1] => or v1 (I n)
  | Oxor, [v1, v2] => xor v1 v2
  | Oxorimm n, [v1] => xor v1 (I n)
  | Onot, [v1] => notint v1
  | Oshl, [v1, v2] => shl v1 v2
  | Oshlimm n, [v1] => shl v1 (I n)
  | Oshr, [v1, v2] => shr v1 v2
  | Oshrimm n, [v1] => shr v1 (I n)
  | Oshrximm n, [v1] => shrx v1 (I n)
  | Oshru, [v1, v2] => shru v1 v2
  | Oshruimm n, [v1] => shru v1 (I n)
  | Ororimm n, [v1] => ror v1 (I n)
  | Oshldimm n, [v1, v2] => or (shl v1 (I n)) (shru v2 (I (Int.sub Int.iwordsize n)))
  | Olea addr, _ => eval_static_addressing_32 addr vl
  | Omakelong, [v1, v2] => longofwords v1 v2
  | Olowlong, [v1] => loword v1
  | Ohighlong, [v1] => hiword v1
  | Ocast32signed, [v1] => longofint v1
  | Ocast32unsigned, [v1] => longofintu v1
  | Onegl, [v1] => negl v1
  | Oaddlimm n, [v1] => addl v1 (L n)
  | Osubl, [v1, v2] => subl v1 v2
  | Omull, [v1, v2] => mull v1 v2
  | Omullimm n, [v1] => mull v1 (L n)
  | Omullhs, [v1, v2] => mullhs v1 v2
  | Omullhu, [v1, v2] => mullhu v1 v2
  | Odivl, [v1, v2] => divls v1 v2
  | Odivlu, [v1, v2] => divlu v1 v2
  | Omodl, [v1, v2] => modls v1 v2
  | Omodlu, [v1, v2] => modlu v1 v2
  | Oandl, [v1, v2] => andl v1 v2
  | Oandlimm n, [v1] => andl v1 (L n)
  | Oorl, [v1, v2] => orl v1 v2
  | Oorlimm n, [v1] => orl v1 (L n)
  | Oxorl, [v1, v2] => xorl v1 v2
  | Oxorlimm n, [v1] => xorl v1 (L n)
  | Onotl, [v1] => notl v1
  | Oshll, [v1, v2] => shll v1 v2
  | Oshllimm n, [v1] => shll v1 (I n)
  | Oshrl, [v1, v2] => shrl v1 v2
  | Oshrlimm n, [v1] => shrl v1 (I n)
  | Oshrxlimm n, [v1] => shrxl v1 (I n)
  | Oshrlu, [v1, v2] => shrlu v1 v2
  | Oshrluimm n, [v1] => shrlu v1 (I n)
  | Ororlimm n, [v1] => rorl v1 (I n)
  | Oleal addr, _ => eval_static_addressing_64 addr vl
  | Onegf, [v1] => negf v1
  | Oabsf, [v1] => absf v1
  | Oaddf, [v1, v2] => addf v1 v2
  | Osubf, [v1, v2] => subf v1 v2
  | Omulf, [v1, v2] => mulf v1 v2
  | Odivf, [v1, v2] => divf v1 v2
  | Omaxf, [v1, v2] => binop_float float_max v1 v2
  | Ominf, [v1, v2] => binop_float float_min v1 v2
  | Onegfs, [v1] => negfs v1
  | Oabsfs, [v1] => absfs v1
  | Oaddfs, [v1, v2] => addfs v1 v2
  | Osubfs, [v1, v2] => subfs v1 v2
  | Omulfs, [v1, v2] => mulfs v1 v2
  | Odivfs, [v1, v2] => divfs v1 v2
  | Osingleoffloat, [v1] => singleoffloat v1
  | Ofloatofsingle, [v1] => floatofsingle v1
  | Ointoffloat, [v1] => intoffloat v1
  | Ofloatofint, [v1] => floatofint v1
  | Ointofsingle, [v1] => intofsingle v1
  | Osingleofint, [v1] => singleofint v1
  | Olongoffloat, [v1] => longoffloat v1
  | Ofloatoflong, [v1] => floatoflong v1
  | Olongofsingle, [v1] => longofsingle v1
  | Osingleoflong, [v1] => singleoflong v1
  | Ocmp c, _ => of_optbool (eval_static_condition c vl)
  | Osel c ty, v1 :: v2 :: vl => select (eval_static_condition c vl) v1 v2 ty
  | _, _ => Vbot

section SOUNDNESS

variable {bc : block_classification}
variable {ge : genv}
variable (GENV : genv_match bc ge)
variable {sp : block}
variable (STACK : bc sp = BCstack)

theorem eval_static_condition_sound :
    ∀ cond vargs m aargs,
    list_forall2 (vmatch bc) vargs aargs →
    cmatch (eval_condition cond vargs m) (eval_static_condition cond aargs) := by
  intro cond vargs m aargs VM
  cases VM with
  | list_forall2_nil => cases cond <;> exact cmatch_none
  | list_forall2_cons v1 vl x1 al H1 VM =>
    cases VM with
    | list_forall2_nil =>
      cases cond <;> dsimp only [eval_condition, eval_static_condition]
      case Ccompimm c n => exact cmp_bool_sound bc c _ _ _ _ H1 vmatch_i
      case Ccompuimm c n => exact cmpu_bool_sound bc _ c _ _ _ _ H1 vmatch_i
      case Ccomplimm c n => exact cmpl_bool_sound bc c _ _ _ _ H1 vmatch_l
      case Ccompluimm c n => exact cmplu_bool_sound bc _ c _ _ _ _ H1 vmatch_l
      case Cmaskzero n => exact maskzero_sound bc n _ _ H1
      case Cmasknotzero n => exact cnot_sound _ _ (maskzero_sound bc n _ _ H1)
      all_goals exact cmatch_none
    | list_forall2_cons v2 vl x2 al H2 VM =>
      cases VM with
      | list_forall2_nil =>
        cases cond <;> dsimp only [eval_condition, eval_static_condition]
        case Ccomp c => exact cmp_bool_sound bc c _ _ _ _ H1 H2
        case Ccompu c => exact cmpu_bool_sound bc _ c _ _ _ _ H1 H2
        case Ccompl c => exact cmpl_bool_sound bc c _ _ _ _ H1 H2
        case Ccomplu c => exact cmplu_bool_sound bc _ c _ _ _ _ H1 H2
        case Ccompf c => exact cmpf_bool_sound bc c _ _ _ _ H1 H2
        case Cnotcompf c => exact cnot_sound _ _ (cmpf_bool_sound bc c _ _ _ _ H1 H2)
        case Ccompfs c => exact cmpfs_bool_sound bc c _ _ _ _ H1 H2
        case Cnotcompfs c => exact cnot_sound _ _ (cmpfs_bool_sound bc c _ _ _ _ H1 H2)
        all_goals exact cmatch_none
      | list_forall2_cons => cases cond <;> exact cmatch_none


include GENV in
theorem symbol_address_sound :
    ∀ id ofs,
    vmatch bc (Genv.symbol_address ge id ofs) (Ptr (Gl id ofs)) := by
  intro id ofs; exact ValueDomain.symbol_address_sound bc ge id ofs GENV


include GENV in
theorem symbol_address_sound_2 :
    ∀ id ofs,
    vmatch bc (Genv.symbol_address ge id ofs) (Ifptr (Gl id ofs)) := by
  intro id ofs
  unfold Genv.symbol_address
  cases F : Genv.find_symbol ge id with
  | some b => exact vmatch_ifptr_p (pmatch_gl ((GENV.1 id b).1 F))
  | none => exact vmatch_ifptr_undef

-- Rocq: Hint Resolve symbol_address_sound symbol_address_sound_2: va.

-- Rocq: Ltac InvHyps :=
--   match goal with
--   | [H: None = Some _ |- _ ] => discriminate
--   | [H: Some _ = Some _ |- _] => inv H
--   | [H1: match ?vl with nil => _ | _ :: _ => _ end = Some _ ,
--      H2: list_forall2 _ ?vl _ |- _ ] => inv H2; InvHyps
--   | [H: (if Archi.ptr64 then _ else _) = Some _ |- _] => destruct Archi.ptr64 eqn:?; InvHyps
--   | _ => idtac
--   end.

include GENV STACK in
theorem eval_static_addressing_32_sound :
    ∀ addr vargs vres aargs,
    eval_addressing32 ge (Vptr sp Ptrofs.zero) addr vargs = some vres →
    list_forall2 (vmatch bc) vargs aargs →
    vmatch bc vres (eval_static_addressing_32 addr aargs) := by
  intro addr vargs vres aargs H VM
  cases VM with
  | list_forall2_nil =>
    cases addr <;> dsimp only [eval_addressing32] at H
    case Aglobal s ofs =>
      split at H
      · cases H
      · cases H; exact symbol_address_sound GENV s ofs
    case Ainstack ofs =>
      split at H
      · cases H
      · cases H
        show vmatch bc (Vptr sp (Ptrofs.add Ptrofs.zero ofs)) (Ptr (Stk ofs))
        rw [Ptrofs.add_zero_l]; exact vmatch_ptr (pmatch_stk STACK)
    all_goals cases H
  | list_forall2_cons v1 vl x1 al H1 VM =>
    cases VM with
    | list_forall2_nil =>
      cases addr <;> dsimp only [eval_addressing32] at H
      case Aindexed n => cases H; exact add_sound bc _ _ _ _ H1 vmatch_i
      case Ascaled sc ofs =>
        cases H; exact add_sound bc _ _ _ _ (mul_sound bc _ _ _ _ H1 vmatch_i) vmatch_i
      case Abased s ofs =>
        split at H
        · cases H
        · cases H; exact add_sound bc _ _ _ _ (symbol_address_sound GENV s ofs) H1
      case Abasedscaled sc s ofs =>
        split at H
        · cases H
        · cases H
          exact add_sound bc _ _ _ _ (symbol_address_sound GENV s ofs)
            (mul_sound bc _ _ _ _ H1 vmatch_i)
      all_goals cases H
    | list_forall2_cons v2 vl x2 al H2 VM =>
      cases VM with
      | list_forall2_nil =>
        cases addr <;> dsimp only [eval_addressing32] at H
        case Aindexed2 n =>
          cases H; exact add_sound bc _ _ _ _ (add_sound bc _ _ _ _ H1 H2) vmatch_i
        case Aindexed2scaled sc ofs =>
          cases H
          exact add_sound bc _ _ _ _ H1
            (add_sound bc _ _ _ _ (mul_sound bc _ _ _ _ H2 vmatch_i) vmatch_i)
        all_goals cases H
      | list_forall2_cons => cases addr <;> cases H

include GENV STACK in
theorem eval_static_addressing_64_sound :
    ∀ addr vargs vres aargs,
    eval_addressing64 ge (Vptr sp Ptrofs.zero) addr vargs = some vres →
    list_forall2 (vmatch bc) vargs aargs →
    vmatch bc vres (eval_static_addressing_64 addr aargs) := by
  intro addr vargs vres aargs H VM
  cases VM with
  | list_forall2_nil =>
    cases addr <;> dsimp only [eval_addressing64] at H
    case Aglobal s ofs =>
      split at H
      · cases H; exact symbol_address_sound GENV s ofs
      · cases H
    case Ainstack ofs =>
      split at H
      · cases H
        show vmatch bc (Vptr sp (Ptrofs.add Ptrofs.zero ofs)) (Ptr (Stk ofs))
        rw [Ptrofs.add_zero_l]; exact vmatch_ptr (pmatch_stk STACK)
      · cases H
    all_goals cases H
  | list_forall2_cons v1 vl x1 al H1 VM =>
    cases VM with
    | list_forall2_nil =>
      cases addr <;> dsimp only [eval_addressing64] at H
      case Aindexed n => cases H; exact addl_sound bc _ _ _ _ H1 vmatch_l
      case Ascaled sc ofs =>
        cases H; exact addl_sound bc _ _ _ _ (mull_sound bc _ _ _ _ H1 vmatch_l) vmatch_l
      all_goals cases H
    | list_forall2_cons v2 vl x2 al H2 VM =>
      cases VM with
      | list_forall2_nil =>
        cases addr <;> dsimp only [eval_addressing64] at H
        case Aindexed2 n =>
          cases H; exact addl_sound bc _ _ _ _ (addl_sound bc _ _ _ _ H1 H2) vmatch_l
        case Aindexed2scaled sc ofs =>
          cases H
          exact addl_sound bc _ _ _ _ H1
            (addl_sound bc _ _ _ _ (mull_sound bc _ _ _ _ H2 vmatch_l) vmatch_l)
        all_goals cases H
      | list_forall2_cons => cases addr <;> cases H

include GENV STACK in
theorem eval_static_addressing_sound :
    ∀ addr vargs vres aargs,
    eval_addressing ge (Vptr sp Ptrofs.zero) addr vargs = some vres →
    list_forall2 (vmatch bc) vargs aargs →
    vmatch bc vres (eval_static_addressing addr aargs) := by
  intro addr vargs vres aargs H VM
  unfold eval_addressing at H; unfold eval_static_addressing
  revert H; cases Archi.ptr64 <;> intro H
  · exact eval_static_addressing_32_sound GENV STACK addr vargs vres aargs H VM
  · exact eval_static_addressing_64_sound GENV STACK addr vargs vres aargs H VM

-- Lean: Rocq's `InvHyps` on the argument list of `eval_static_operation_sound`: splits
-- `list_forall2 (vmatch bc) vargs aargs` into the arities 0, 1, 2 and 3 or more, reduces
-- `eval_operation` in `H`, discards the arities where it is `None` and substitutes `vres` where it
-- is `Some _`; the goal left for an operator is the one of its arity.
set_option hygiene false in
local macro "inv_hyps" : tactic => `(tactic| (
  rcases VM with _ | ⟨v1, vl1, x1, al1, H1, _ | ⟨v2, vl2, x2, al2, H2, _ | ⟨v3, vl, x3, al, H3, VM⟩⟩⟩
  <;> dsimp only [eval_operation] at H
  <;> try cases H))

include GENV STACK in
theorem eval_static_operation_sound :
    ∀ op vargs m vres aargs,
    eval_operation ge (Vptr sp Ptrofs.zero) op vargs m = some vres →
    list_forall2 (vmatch bc) vargs aargs →
    vmatch bc vres (eval_static_operation op aargs) := by
  intro op vargs m vres aargs H VM
  cases op
  case Olea addr => exact eval_static_addressing_32_sound GENV STACK addr vargs vres aargs H VM
  case Oleal addr => exact eval_static_addressing_64_sound GENV STACK addr vargs vres aargs H VM
  case Ocmp c =>
    dsimp only [eval_operation] at H; cases H
    exact of_optbool_sound bc _ _ (eval_static_condition_sound c vargs m aargs VM)
  case Osel c ty =>
    cases VM with
    | list_forall2_nil => cases H
    | list_forall2_cons v1 vl x1 al H1 VM =>
      cases VM with
      | list_forall2_nil => cases H
      | list_forall2_cons v2 vl x2 al H2 VM =>
        dsimp only [eval_operation] at H; cases H
        exact select_sound bc _ _ _ _ _ _ ty (eval_static_condition_sound c vl m al VM) H1 H2
  all_goals inv_hyps
  case Omove => exact H1
  case Ointconst => exact vmatch_i
  case Olongconst => exact vmatch_l
  case Ofloatconst =>
    show vmatch bc _ (if propagate_float_constants () then F _ else ntop)
    split
    · exact vmatch_f
    · exact vmatch_num_f
  case Osingleconst =>
    show vmatch bc _ (if propagate_float_constants () then FS _ else ntop)
    split
    · exact vmatch_s
    · exact vmatch_num_s
  case Oindirectsymbol id => exact symbol_address_sound_2 GENV id Ptrofs.zero
  case Ocast8signed => exact sign_ext_sound bc 8 _ _ H1
  case Ocast8unsigned => exact zero_ext_sound bc 8 _ _ H1
  case Ocast16signed => exact sign_ext_sound bc 16 _ _ H1
  case Ocast16unsigned => exact zero_ext_sound bc 16 _ _ H1
  case Oneg => exact neg_sound bc _ _ H1
  case Osub => exact sub_sound bc _ _ _ _ H1 H2
  case Omul => exact mul_sound bc _ _ _ _ H1 H2
  case Omulimm => exact mul_sound bc _ _ _ _ H1 vmatch_i
  case Omulhs => exact mulhs_sound bc _ _ _ _ H1 H2
  case Omulhu => exact mulhu_sound bc _ _ _ _ H1 H2
  case Odiv => exact divs_sound bc _ _ _ _ _ H1 H2 H
  case Odivu => exact divu_sound bc _ _ _ _ _ H1 H2 H
  case Omod => exact mods_sound bc _ _ _ _ _ H1 H2 H
  case Omodu => exact modu_sound bc _ _ _ _ _ H1 H2 H
  case Oand => exact and_sound bc _ _ _ _ H1 H2
  case Oandimm => exact and_sound bc _ _ _ _ H1 vmatch_i
  case Oor => exact or_sound bc _ _ _ _ H1 H2
  case Oorimm => exact or_sound bc _ _ _ _ H1 vmatch_i
  case Oxor => exact xor_sound bc _ _ _ _ H1 H2
  case Oxorimm => exact xor_sound bc _ _ _ _ H1 vmatch_i
  case Onot => exact notint_sound bc _ _ H1
  case Oshl => exact shl_sound bc _ _ _ _ H1 H2
  case Oshlimm => exact shl_sound bc _ _ _ _ H1 vmatch_i
  case Oshr => exact shr_sound bc _ _ _ _ H1 H2
  case Oshrimm => exact shr_sound bc _ _ _ _ H1 vmatch_i
  case Oshrximm => exact shrx_sound bc _ _ _ _ _ H1 vmatch_i H
  case Oshru => exact shru_sound bc _ _ _ _ H1 H2
  case Oshruimm => exact shru_sound bc _ _ _ _ H1 vmatch_i
  case Ororimm => exact ror_sound bc _ _ _ _ H1 vmatch_i
  case Oshldimm =>
    exact or_sound bc _ _ _ _ (shl_sound bc _ _ _ _ H1 vmatch_i) (shru_sound bc _ _ _ _ H2 vmatch_i)
  case Omakelong => exact longofwords_sound bc _ _ _ _ H1 H2
  case Olowlong => exact loword_sound bc _ _ H1
  case Ohighlong => exact hiword_sound bc _ _ H1
  case Ocast32signed => exact longofint_sound bc _ _ H1
  case Ocast32unsigned => exact longofintu_sound bc _ _ H1
  case Onegl => exact negl_sound bc _ _ H1
  case Oaddlimm => exact addl_sound bc _ _ _ _ H1 vmatch_l
  case Osubl => exact subl_sound bc _ _ _ _ H1 H2
  case Omull => exact mull_sound bc _ _ _ _ H1 H2
  case Omullimm => exact mull_sound bc _ _ _ _ H1 vmatch_l
  case Omullhs => exact mullhs_sound bc _ _ _ _ H1 H2
  case Omullhu => exact mullhu_sound bc _ _ _ _ H1 H2
  case Odivl => exact divls_sound bc _ _ _ _ _ H1 H2 H
  case Odivlu => exact divlu_sound bc _ _ _ _ _ H1 H2 H
  case Omodl => exact modls_sound bc _ _ _ _ _ H1 H2 H
  case Omodlu => exact modlu_sound bc _ _ _ _ _ H1 H2 H
  case Oandl => exact andl_sound bc _ _ _ _ H1 H2
  case Oandlimm => exact andl_sound bc _ _ _ _ H1 vmatch_l
  case Oorl => exact orl_sound bc _ _ _ _ H1 H2
  case Oorlimm => exact orl_sound bc _ _ _ _ H1 vmatch_l
  case Oxorl => exact xorl_sound bc _ _ _ _ H1 H2
  case Oxorlimm => exact xorl_sound bc _ _ _ _ H1 vmatch_l
  case Onotl => exact notl_sound bc _ _ H1
  case Oshll => exact shll_sound bc _ _ _ _ H1 H2
  case Oshllimm => exact shll_sound bc _ _ _ _ H1 vmatch_i
  case Oshrl => exact shrl_sound bc _ _ _ _ H1 H2
  case Oshrlimm => exact shrl_sound bc _ _ _ _ H1 vmatch_i
  case Oshrxlimm => exact shrxl_sound bc _ _ _ _ _ H1 vmatch_i H
  case Oshrlu => exact shrlu_sound bc _ _ _ _ H1 H2
  case Oshrluimm => exact shrlu_sound bc _ _ _ _ H1 vmatch_i
  case Ororlimm => exact rorl_sound bc _ _ _ _ H1 vmatch_i
  case Onegf => exact negf_sound bc _ _ H1
  case Oabsf => exact absf_sound bc _ _ H1
  case Oaddf => exact addf_sound bc _ _ _ _ H1 H2
  case Osubf => exact subf_sound bc _ _ _ _ H1 H2
  case Omulf => exact mulf_sound bc _ _ _ _ H1 H2
  case Odivf => exact divf_sound bc _ _ _ _ H1 H2
  case Omaxf => exact binop_float_sound bc float_max _ _ _ _ H1 H2
  case Ominf => exact binop_float_sound bc float_min _ _ _ _ H1 H2
  case Onegfs => exact negfs_sound bc _ _ H1
  case Oabsfs => exact absfs_sound bc _ _ H1
  case Oaddfs => exact addfs_sound bc _ _ _ _ H1 H2
  case Osubfs => exact subfs_sound bc _ _ _ _ H1 H2
  case Omulfs => exact mulfs_sound bc _ _ _ _ H1 H2
  case Odivfs => exact divfs_sound bc _ _ _ _ H1 H2
  case Osingleoffloat => exact singleoffloat_sound bc _ _ H1
  case Ofloatofsingle => exact floatofsingle_sound bc _ _ H1
  case Ointoffloat => exact intoffloat_sound bc _ _ _ H1 H
  case Ofloatofint => exact floatofint_sound bc _ _ _ H1 H
  case Ointofsingle => exact intofsingle_sound bc _ _ _ H1 H
  case Osingleofint => exact singleofint_sound bc _ _ _ H1 H
  case Olongoffloat => exact longoffloat_sound bc _ _ _ H1 H
  case Ofloatoflong => exact floatoflong_sound bc _ _ _ H1 H
  case Olongofsingle => exact longofsingle_sound bc _ _ _ H1 H
  case Osingleoflong => exact singleoflong_sound bc _ _ _ H1 H

end SOUNDNESS

end CompCert.ValueAOp

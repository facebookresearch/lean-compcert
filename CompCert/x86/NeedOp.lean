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

import CompCert.lib.Coqlib
import CompCert.backend.NeedDomain

-- Lean port of CompCert 3.17 x86/NeedOp.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.NeedOp

/-! Neededness analysis for x86_64 operators -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import AST Integers Floats Values Memory Globalenvs.
-- Rocq: Require Import Op NeedDomain RTL.
open CompCert.Coqlib CompCert.AST CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Globalenvs CompCert.Op CompCert.NeedDomain CompCert.RTL

def op1 (nv : nval) := nv :: []
def op2 (nv : nval) := nv :: nv :: []

def needs_of_condition (cond : Op.condition) : List nval :=
  match cond with
  | .Cmaskzero n | .Cmasknotzero n => op1 (maskzero n)
  | _ => []

def needs_of_addressing (addr : Op.addressing) (nv : nval) : List nval :=
  match addr with
  | .Aindexed _n => op1 (modarith nv)
  | .Aindexed2 _n => op2 (modarith nv)
  | .Ascaled _sc _ofs => op1 (modarith (modarith nv))
  | .Aindexed2scaled _sc _ofs => op2 (modarith nv)
  | .Aglobal _s _ofs => []
  | .Abased _s _ofs => op1 (modarith nv)
  | .Abasedscaled _sc _s _ofs => op1 (modarith (modarith nv))
  | .Ainstack _ofs => []

def needs_of_operation (op : Op.operation) (nv : nval) : List nval :=
  match op with
  | .Omove => op1 nv
  | .Ointconst _ => []
  | .Olongconst _ => []
  | .Ofloatconst _ => []
  | .Osingleconst _ => []
  | .Oindirectsymbol _ => []
  | .Ocast8signed => op1 (sign_ext 8 nv)
  | .Ocast8unsigned => op1 (zero_ext 8 nv)
  | .Ocast16signed => op1 (sign_ext 16 nv)
  | .Ocast16unsigned => op1 (zero_ext 16 nv)
  | .Oneg => op1 (modarith nv)
  | .Osub => op2 (default nv)
  | .Omul => op2 (modarith nv)
  | .Omulimm _ => op1 (modarith nv)
  | .Omulhs | .Omulhu | .Odiv | .Odivu | .Omod | .Omodu => op2 (default nv)
  | .Oand => op2 (bitwise nv)
  | .Oandimm n => op1 (andimm nv n)
  | .Oor => op2 (bitwise nv)
  | .Oorimm n => op1 (orimm nv n)
  | .Oxor => op2 (bitwise nv)
  | .Oxorimm _ => op1 (bitwise nv)
  | .Onot => op1 (bitwise nv)
  | .Oshl => op2 (default nv)
  | .Oshlimm n => op1 (shlimm nv n)
  | .Oshr => op2 (default nv)
  | .Oshrimm n => op1 (shrimm nv n)
  | .Oshrximm _ => op1 (default nv)
  | .Oshru => op2 (default nv)
  | .Oshruimm n => op1 (shruimm nv n)
  | .Ororimm n => op1 (ror nv n)
  | .Oshldimm _ => op1 (default nv)
  | .Olea addr => needs_of_addressing addr nv
  | .Omakelong => makelong_hi nv :: makelong_lo nv :: []
  | .Olowlong => op1 (loword nv)
  | .Ohighlong => op1 (hiword nv)
  | .Ocast32signed => op1 (longofint nv)
  | .Ocast32unsigned => op1 (longofintu nv)
  | .Onegl => op1 (modarith nv)
  | .Oaddlimm _ => op1 (modarith nv)
  | .Osubl => op2 (default nv)
  | .Omull => op2 (modarith nv)
  | .Omullimm _ => op1 (modarith nv)
  | .Omullhs | .Omullhu | .Odivl | .Odivlu | .Omodl | .Omodlu => op2 (default nv)
  | .Oandl => op2 (bitwise nv)
  | .Oandlimm n => op1 (andlimm nv n)
  | .Oorl => op2 (bitwise nv)
  | .Oorlimm n => op1 (orlimm nv n)
  | .Oxorl => op2 (bitwise nv)
  | .Oxorlimm _ => op1 (bitwise nv)
  | .Onotl => op1 (bitwise nv)
  | .Oshll => op2 (default nv)
  | .Oshllimm n => op1 (shllimm nv n)
  | .Oshrl => op2 (default nv)
  | .Oshrlimm n => op1 (shrlimm nv n)
  | .Oshrxlimm _ => op1 (default nv)
  | .Oshrlu => op2 (default nv)
  | .Oshrluimm n => op1 (shrluimm nv n)
  | .Ororlimm n => op1 (rorl nv n)
  | .Oleal addr => needs_of_addressing addr nv
  | .Onegf | .Oabsf => op1 (default nv)
  | .Oaddf | .Osubf | .Omulf | .Odivf | .Omaxf | .Ominf => op2 (default nv)
  | .Onegfs | .Oabsfs => op1 (default nv)
  | .Oaddfs | .Osubfs | .Omulfs | .Odivfs => op2 (default nv)
  | .Osingleoffloat | .Ofloatofsingle => op1 (default nv)
  | .Ointoffloat | .Ofloatofint | .Ointofsingle | .Osingleofint => op1 (default nv)
  | .Olongoffloat | .Ofloatoflong | .Olongofsingle | .Osingleoflong => op1 (default nv)
  | .Ocmp c => needs_of_condition c
  | .Osel c _ => nv :: nv :: needs_of_condition c

def operation_is_redundant (op : Op.operation) (nv : nval) : Bool :=
  match op with
  | .Ocast8signed => sign_ext_redundant 8 nv
  | .Ocast8unsigned => zero_ext_redundant 8 nv
  | .Ocast16signed => sign_ext_redundant 16 nv
  | .Ocast16unsigned => zero_ext_redundant 16 nv
  | .Oandimm n => andimm_redundant nv n
  | .Oorimm n => orimm_redundant nv n
  | .Oandlimm n => andlimm_redundant nv n
  | .Oorlimm n => orlimm_redundant nv n
  | _ => false

-- Rocq: Ltac InvAgree :=
--   match goal with
--   | [H: vagree_list nil _ _ |- _ ] => inv H; InvAgree
--   | [H: vagree_list (_::_) _ _ |- _ ] => inv H; InvAgree
--   | _ => idtac
--   end.

-- Rocq: Ltac TrivialExists :=
--   match goal with
--   | [ |- exists v, Some ?x = Some v /\ _ ] => exists x; split; auto
--   | _ => idtac
--   end.

/-! Lean: private soundness theorems, stated for any global environment `Genv F V` and any stack
pointer value `sp : Val` (Rocq: `Vptr sp Ptrofs.zero`), with implicit arguments and the boolean
`Mem.permb` hypothesis (Deadcodeproof uses the Rocq lemmas of section `SOUNDNESS`). They are proved here as
Rocq proves the lemmas of section `SOUNDNESS` (NeedDomain's `*_sound` lemmas over Rocq's operations,
and Op's `eval_condition_inj`/`eval_operation_inj` at `inject_id` for the default cases), and the
Rocq lemmas below are their instances. -/

-- Lean: `Mem.permb` (the boolean permission of the executable semantics) to `Mem.perm`.
private theorem perm_of_permb {m m' : Mem.mem}
    (hperm : ∀ b ofs kind permission,
      Mem.permb m b ofs kind permission = true → Mem.permb m' b ofs kind permission = true) :
    ∀ b ofs k p, Mem.perm m b ofs k p → Mem.perm m' b ofs k p := by
  intro b ofs k p h
  exact (Mem.permb_iff _ _ _ _ _).1 (hperm b ofs k p ((Mem.permb_iff _ _ _ _ _).2 h))

private theorem masknotzeroSound {v w : Values.val} {n : I32} {b : Bool} {m : Mem.mem}
    (hag : vagree v w (NeedDomain.maskzero n))
    (heval : Op.eval_condition (.Cmasknotzero n) [v] m = some b) :
    Op.eval_condition (.Cmasknotzero n) [w] m = some b := by
  cases v <;> cases w <;>
    simp [NeedDomain.maskzero, vagree, Op.eval_condition, Values.Val.maskzero_bool, option_map] at hag heval ⊢
  rw [iagree_and_eq] at hag
  rw [← heval]
  simp only [hag]

-- Lean: the proof of Rocq's `needs_of_condition_sound` (section SOUNDNESS below), with its `PERM`
-- premise over the Boolean `Mem.permb`.
private theorem needsOfConditionSound {condition : Op.condition}
    {args targetArgs : List Values.val} {sourceMem targetMem : Mem.mem} {result : Bool}
    (hperm : ∀ b ofs kind permission,
      Mem.permb sourceMem b ofs kind permission = true →
      Mem.permb targetMem b ofs kind permission = true)
    (heval : Op.eval_condition condition args sourceMem = some result)
    (hargs : vagree_list args targetArgs (needs_of_condition condition)) :
    Op.eval_condition condition targetArgs targetMem = some result := by
  cases condition <;> first
    | exact default_needs_of_condition_sound sourceMem targetMem (perm_of_permb hperm) _ _ _ _
        heval hargs
    | (simp only [needs_of_condition, op1] at hargs
       cases hargs with
       | vagree_list_nil => simp [Op.eval_condition] at heval
       | vagree_list_cons hag hnil =>
         cases hnil with
         | vagree_list_nil =>
           first | exact maskzero_sound _ _ _ _ hag heval | exact masknotzeroSound hag heval
         | vagree_list_default _ _ => simp [Op.eval_condition] at heval)

private theorem agreeListNil {target : List Values.val}
    (h : vagree_list [] target []) : target = [] := by cases h; rfl

private theorem agreeListOne {source : Values.val} {target : List Values.val} {need : nval}
    (h : vagree_list [source] target [need]) :
    ∃ value, target = [value] ∧ vagree source value need := by
  cases h with
  | vagree_list_cons hag htail => cases htail with
    | vagree_list_nil => exact ⟨_, rfl, hag⟩

private theorem agreeListTwo {source₁ source₂ : Values.val} {target : List Values.val}
    {need₁ need₂ : nval} (h : vagree_list [source₁, source₂] target [need₁, need₂]) :
    ∃ target₁ target₂, target = [target₁, target₂] ∧
      vagree source₁ target₁ need₁ ∧ vagree source₂ target₂ need₂ := by
  cases h with
  | vagree_list_cons hag₁ htail => cases htail with
    | vagree_list_cons hag₂ hnil => cases hnil with
      | vagree_list_nil => exact ⟨_, _, rfl, hag₁, hag₂⟩

private theorem needsOfAddressing32Sound {F V : Type} {ge : Globalenvs.Genv.t F V} {sp : Values.val}
    {addr : Op.addressing} {args targetArgs : List Values.val} {value : Values.val} {need : nval}
    (heval : Op.eval_addressing32 ge sp addr args = some value)
    (hargs : vagree_list args targetArgs (needs_of_addressing addr need)) :
    ∃ targetValue,
      Op.eval_addressing32 ge sp addr targetArgs = some targetValue ∧
      vagree value targetValue need := by
  fun_cases Op.eval_addressing32 ge sp addr args
  all_goals simp only [needs_of_addressing, op1, op2] at hargs
  case case1 =>
    rcases agreeListOne hargs with ⟨target, rfl, hag⟩
    simp [Op.eval_addressing32] at heval
    subst value
    exact ⟨_, rfl, NeedDomain.add_sound _ _ _ _ _ hag (vagree_same _ _)⟩
  case case2 =>
    rcases agreeListTwo hargs with ⟨target₁, target₂, rfl, hag₁, hag₂⟩
    simp [Op.eval_addressing32] at heval
    subst value
    have hag₁' := hag₁
    have hag₂' := hag₂
    rw [← NeedDomain.modarith_idem need] at hag₁' hag₂'
    exact ⟨_, rfl,
      NeedDomain.add_sound _ _ _ _ _ (NeedDomain.add_sound _ _ _ _ _ hag₁' hag₂') (vagree_same _ _)⟩
  case case3 =>
    rcases agreeListOne hargs with ⟨target, rfl, hag⟩
    simp [Op.eval_addressing32] at heval
    subst value
    exact ⟨_, rfl, NeedDomain.add_sound _ _ _ _ _
      (NeedDomain.mul_sound _ _ _ _ _ hag (vagree_same _ _)) (vagree_same _ _)⟩
  case case4 =>
    rcases agreeListTwo hargs with ⟨target₁, target₂, rfl, hag₁, hag₂⟩
    simp [Op.eval_addressing32] at heval
    subst value
    have hag₂' := hag₂
    rw [← NeedDomain.modarith_idem need,
      ← NeedDomain.modarith_idem (modarith need)] at hag₂'
    exact ⟨_, rfl, NeedDomain.add_sound _ _ _ _ _ hag₁
      (NeedDomain.add_sound _ _ _ _ _ (NeedDomain.mul_sound _ _ _ _ _ hag₂' (vagree_same _ _))
        (vagree_same _ _))⟩
  all_goals try {simp [Op.eval_addressing32, CompCert.Archi.ptr64, *] at heval}
  all_goals contradiction

private theorem needsOfAddressing64Sound {F V : Type} {ge : Globalenvs.Genv.t F V} {sp : Values.val}
    {addr : Op.addressing} {args targetArgs : List Values.val} {value : Values.val} {need : nval}
    (heval : Op.eval_addressing64 ge sp addr args = some value)
    (hargs : vagree_list args targetArgs (needs_of_addressing addr need)) :
    ∃ targetValue,
      Op.eval_addressing64 ge sp addr targetArgs = some targetValue ∧
      vagree value targetValue need := by
  fun_cases Op.eval_addressing64 ge sp addr args
  all_goals simp only [needs_of_addressing, op1, op2] at hargs
  case case1 =>
    rcases agreeListOne hargs with ⟨target, rfl, hag⟩
    simp [Op.eval_addressing64] at heval
    subst value
    exact ⟨_, rfl, NeedDomain.addl_sound _ _ _ _ _ hag (vagree_same _ _)⟩
  case case2 =>
    rcases agreeListTwo hargs with ⟨target₁, target₂, rfl, hag₁, hag₂⟩
    simp [Op.eval_addressing64] at heval
    subst value
    have hag₁' := hag₁
    have hag₂' := hag₂
    rw [← NeedDomain.modarith_idem need] at hag₁' hag₂'
    exact ⟨_, rfl,
      NeedDomain.addl_sound _ _ _ _ _ (NeedDomain.addl_sound _ _ _ _ _ hag₁' hag₂') (vagree_same _ _)⟩
  case case3 =>
    rcases agreeListOne hargs with ⟨target, rfl, hag⟩
    simp [Op.eval_addressing64] at heval
    subst value
    exact ⟨_, rfl, NeedDomain.addl_sound _ _ _ _ _
      (NeedDomain.mull_sound _ _ _ _ _ hag (vagree_same _ _)) (vagree_same _ _)⟩
  case case4 =>
    rcases agreeListTwo hargs with ⟨target₁, target₂, rfl, hag₁, hag₂⟩
    simp [Op.eval_addressing64] at heval
    subst value
    have hag₂' := hag₂
    rw [← NeedDomain.modarith_idem need,
      ← NeedDomain.modarith_idem (modarith need)] at hag₂'
    exact ⟨_, rfl, NeedDomain.addl_sound _ _ _ _ _ hag₁
      (NeedDomain.addl_sound _ _ _ _ _ (NeedDomain.mull_sound _ _ _ _ _ hag₂' (vagree_same _ _))
        (vagree_same _ _))⟩
  case case5 =>
    have ht := agreeListNil hargs
    subst targetArgs
    exact ⟨value, heval, vagree_same _ _⟩
  case case7 =>
    have ht := agreeListNil hargs
    subst targetArgs
    exact ⟨value, heval, vagree_same _ _⟩
  all_goals try {simp [Op.eval_addressing64, CompCert.Archi.ptr64, *] at heval}
  all_goals contradiction

-- Lean: the four section hypotheses of Op's `EVAL_COMPAT` at `inject_id` for a memory with more
-- permissions (copies of NeedDomain's section-local `valid_pointer_inj` ... (Rocq `Let`s), here
-- for the general stack pointer of the theorems above).
section DEFAULT_GEN

variable {m1 m2 : Mem.mem}
variable (PERM : ∀ b ofs k p, Mem.perm m1 b ofs k p → Mem.perm m2 b ofs k p)

include PERM in
private theorem valid_pointer_inj_gen :
    ∀ b1 ofs b2 delta,
    Values.inject_id b1 = some (b2, delta) →
    Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
    Mem.valid_pointer m2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true := by
  unfold Values.inject_id; intro b1 ofs b2 delta H H0
  cases H
  rw [show Ptrofs.repr 0 = Ptrofs.zero from rfl, Ptrofs.add_zero]
  rw [Mem.valid_pointer_nonempty_perm] at *; exact PERM _ _ _ _ H0

include PERM in
private theorem weak_valid_pointer_inj_gen :
    ∀ b1 ofs b2 delta,
    Values.inject_id b1 = some (b2, delta) →
    Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
    Mem.weak_valid_pointer m2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true := by
  unfold Values.inject_id; intro b1 ofs b2 delta H H0
  cases H
  rw [show Ptrofs.repr 0 = Ptrofs.zero from rfl, Ptrofs.add_zero]
  rw [Mem.weak_valid_pointer_spec] at *
  rw [Mem.valid_pointer_nonempty_perm, Mem.valid_pointer_nonempty_perm] at *
  rcases H0 with H0 | H0
  · exact Or.inl (PERM _ _ _ _ H0)
  · exact Or.inr (PERM _ _ _ _ H0)

private theorem weak_valid_pointer_no_overflow_gen :
    ∀ b1 ofs b2 delta,
    Values.inject_id b1 = some (b2, delta) →
    Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
    0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
      Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤ Ptrofs.max_unsigned := by
  unfold Values.inject_id; intro b1 ofs b2 delta H _
  cases H
  rw [show Ptrofs.unsigned (Ptrofs.repr 0) = 0 from rfl, _root_.Int.add_zero]
  exact Ptrofs.unsigned_range_2 _

private theorem valid_different_pointers_inj_gen :
    ∀ b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
    b1 ≠ b2 →
    Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs1) = true →
    Mem.valid_pointer m1 b2 (Ptrofs.unsigned ofs2) = true →
    Values.inject_id b1 = some (b1', delta1) →
    Values.inject_id b2 = some (b2', delta2) →
    b1' ≠ b2' ∨
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠
      Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2)) := by
  unfold Values.inject_id; intro b1 ofs1 b2 ofs2 b1' delta1 b2' delta2 H _ _ H2 H3
  cases H2; cases H3; exact Or.inl H

-- Lean: Rocq's proof of `default_needs_of_operation_sound` (Op's `eval_operation_inj` at
-- `inject_id`), for any stack pointer value.
include PERM in
private theorem eval_operation_lessdef_perm {F V : Type} {ge : Globalenvs.Genv.t F V}
    {sp : Values.val} {op : Op.operation} {args1 args2 : List Values.val} {v1 : Values.val}
    (H3 : Values.Val.lessdef_list args1 args2)
    (H : Op.eval_operation ge sp op args1 m1 = some v1) :
    ∃ v2, Op.eval_operation ge sp op args2 m2 = some v2 ∧ Values.Val.lessdef v1 v2 := by
  obtain ⟨v2, A, B⟩ := Op.eval_operation_inj (ge1 := ge) (ge2 := ge) (f := Values.inject_id)
    (valid_pointer_inj_gen PERM) (weak_valid_pointer_inj_gen PERM)
    weak_valid_pointer_no_overflow_gen valid_different_pointers_inj_gen
    op sp args1 sp args2 v1
    (fun _ _ _ => (Values.val_inject_lessdef _ _).1 (Values.Val.lessdef_refl _))
    ((Values.val_inject_lessdef _ _).1 (Values.Val.lessdef_refl _))
    ((Values.val_inject_list_lessdef _ _).1 H3) H
  exact ⟨v2, A, (Values.val_inject_lessdef _ _).2 B⟩

end DEFAULT_GEN

private theorem vagreeListAllLessdef {source target : List Values.val} {needs : List nval}
    (hall : ∀ need, need ∈ needs → need = .All)
    (hargs : vagree_list source target needs) : Values.Val.lessdef_list source target := by
  induction hargs with
  | vagree_list_nil => exact .lessdef_list_nil
  | vagree_list_default hhead htail ih =>
      exact .lessdef_list_cons (lessdef_vagree _ _ hhead) (ih (by simp))
  | @vagree_list_cons source sources target targets need needs hhead htail ih =>
      have hn := hall need (by simp)
      subst need
      exact .lessdef_list_cons (lessdef_vagree _ _ hhead) (ih (fun n hn => hall n (by simp [hn])))

private theorem defaultOperationSound {F V : Type} {ge : Globalenvs.Genv.t F V} {sp : Values.val}
    {op : Op.operation} {source target : List Values.val} {value : Values.val} {need : nval}
    {m tm : Mem.mem}
    (hperm : ∀ b ofs kind permission,
      Mem.permb m b ofs kind permission = true → Mem.permb tm b ofs kind permission = true)
    (heval : Op.eval_operation ge sp op source m = some value)
    (hargs : vagree_list source target (needs_of_operation op need))
    (hne : need ≠ .Nothing)
    (hshape : ∀ item, item ∈ needs_of_operation op need → item = default need) :
    ∃ targetValue, Op.eval_operation ge sp op target tm = some targetValue ∧
      vagree value targetValue need := by
  have hd : NeedDomain.default need = .All := by
    cases need <;> simp_all [NeedDomain.default]
  have hall : ∀ item, item ∈ needs_of_operation op need → item = .All := by
    intro item hmem
    exact (hshape item hmem).trans hd
  obtain ⟨targetValue, heval', hless⟩ :=
    eval_operation_lessdef_perm (perm_of_permb hperm) (vagreeListAllLessdef hall hargs) heval
  exact ⟨targetValue, heval', vagree_lessdef _ _ _ hless⟩

-- Lean: the evaluation of a unary (binary) operation, the shape of the clauses of Op's
-- `eval_operation` (Rocq: `FuncInv; InvAgree; TrivialExists`).
private theorem unaryNeedSound (fn : Values.val → Values.val) (transfer : nval → nval)
    (sound : ∀ {source target need}, vagree source target (transfer need) →
      vagree (fn source) (fn target) need)
    {source target : List Values.val} {value : Values.val} {need : nval}
    (heval : (match source with | [v1] => some (fn v1) | _ => none) = some value)
    (hargs : vagree_list source target [transfer need]) :
    ∃ targetValue, (match target with | [v1] => some (fn v1) | _ => none) = some targetValue ∧
      vagree value targetValue need := by
  cases hargs with
  | vagree_list_nil => simp at heval
  | vagree_list_cons hag htail => cases htail with
    | vagree_list_default _ _ => simp at heval
    | vagree_list_nil =>
      simp only [Option.some.injEq] at heval ⊢
      subst value
      exact ⟨_, rfl, sound hag⟩

private theorem binaryNeedSound (fn : Values.val → Values.val → Values.val)
    (transfer₁ transfer₂ : nval → nval)
    (sound : ∀ {source₁ target₁ source₂ target₂ need},
      vagree source₁ target₁ (transfer₁ need) →
      vagree source₂ target₂ (transfer₂ need) →
      vagree (fn source₁ source₂) (fn target₁ target₂) need)
    {source target : List Values.val} {value : Values.val} {need : nval}
    (heval : (match source with | [v1, v2] => some (fn v1 v2) | _ => none) = some value)
    (hargs : vagree_list source target [transfer₁ need, transfer₂ need]) :
    ∃ targetValue, (match target with | [v1, v2] => some (fn v1 v2) | _ => none) = some targetValue ∧
      vagree value targetValue need := by
  cases hargs with
  | vagree_list_nil => simp at heval
  | vagree_list_cons hag₁ htail => cases htail with
    | vagree_list_nil => simp at heval
    | vagree_list_cons hag₂ hnil => cases hnil with
      | vagree_list_default _ _ => simp at heval
      | vagree_list_nil =>
        simp only [Option.some.injEq] at heval ⊢
        subst value
        exact ⟨_, rfl, sound hag₁ hag₂⟩

-- Lean: the proof of Rocq's `needs_of_operation_sound` (below), for any stack pointer value.
private theorem needsOfOperationSound {F V : Type} {ge : Globalenvs.Genv.t F V} {sp : Values.val}
    {op : Op.operation} {args targetArgs : List Values.val} {value : Values.val} {need : nval}
    {sourceMem targetMem : Mem.mem}
    (hperm : ∀ b ofs kind permission,
      Mem.permb sourceMem b ofs kind permission = true →
      Mem.permb targetMem b ofs kind permission = true)
    (heval : Op.eval_operation ge sp op args sourceMem = some value)
    (hargs : vagree_list args targetArgs (needs_of_operation op need))
    (hne : need ≠ .Nothing) :
    ∃ targetValue, Op.eval_operation ge sp op targetArgs targetMem = some targetValue ∧
      vagree value targetValue need := by
  cases op
  all_goals first
    | (apply defaultOperationSound hperm heval hargs hne
       intro item hitem
       simp_all [needs_of_operation, op1, op2]
       done)
    | skip
  case Omove =>
    exact
      unaryNeedSound id id (fun h => h) heval hargs
  case Ocast8signed =>
    exact
      unaryNeedSound (Values.Val.sign_ext 8) (NeedDomain.sign_ext 8)
        (fun h => NeedDomain.sign_ext_sound _ _ _ _ h (by decide)) heval hargs
  case Ocast8unsigned =>
    exact
      unaryNeedSound (Values.Val.zero_ext 8) (NeedDomain.zero_ext 8)
        (fun h => NeedDomain.zero_ext_sound _ _ _ _ h (by omega)) heval hargs
  case Ocast16signed =>
    exact
      unaryNeedSound (Values.Val.sign_ext 16) (NeedDomain.sign_ext 16)
        (fun h => NeedDomain.sign_ext_sound _ _ _ _ h (by decide)) heval hargs
  case Ocast16unsigned =>
    exact
      unaryNeedSound (Values.Val.zero_ext 16) (NeedDomain.zero_ext 16)
        (fun h => NeedDomain.zero_ext_sound _ _ _ _ h (by omega)) heval hargs
  case Oneg =>
    exact
      unaryNeedSound (Values.Val.neg) NeedDomain.modarith
        (fun h => NeedDomain.neg_sound _ _ _ h) heval hargs
  case Omul =>
    exact
      binaryNeedSound (Values.Val.mul) NeedDomain.modarith NeedDomain.modarith
        (fun h₁ h₂ => NeedDomain.mul_sound _ _ _ _ _ h₁ h₂) heval hargs
  case Omulimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.mul v (.Vint n)) NeedDomain.modarith
        (fun h => NeedDomain.mul_sound _ _ _ _ _ h (vagree_same _ _)) heval hargs
  case Oand =>
    exact
      binaryNeedSound (Values.Val.and) NeedDomain.bitwise NeedDomain.bitwise
        (fun h₁ h₂ => NeedDomain.and_sound _ _ _ _ _ h₁ h₂) heval hargs
  case Oandimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.and v (.Vint n))
        (fun need => NeedDomain.andimm need n)
        (fun h => NeedDomain.andimm_sound _ _ _ _ h) heval hargs
  case Oor =>
    exact
      binaryNeedSound (Values.Val.or) NeedDomain.bitwise NeedDomain.bitwise
        (fun h₁ h₂ => NeedDomain.or_sound _ _ _ _ _ h₁ h₂) heval hargs
  case Oorimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.or v (.Vint n))
        (fun need => NeedDomain.orimm need n)
        (fun h => NeedDomain.orimm_sound _ _ _ _ h) heval hargs
  case Oxor =>
    exact
      binaryNeedSound (Values.Val.xor) NeedDomain.bitwise NeedDomain.bitwise
        (fun h₁ h₂ => NeedDomain.xor_sound _ _ _ _ _ h₁ h₂) heval hargs
  case Oxorimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.xor v (.Vint n)) NeedDomain.bitwise
        (fun h => NeedDomain.xor_sound _ _ _ _ _ h (vagree_same _ _)) heval hargs
  case Onot =>
    exact
      unaryNeedSound (Values.Val.notint) NeedDomain.bitwise
        (fun h => NeedDomain.notint_sound _ _ _ h) heval hargs
  case Oshlimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.shl v (.Vint n))
        (fun need => NeedDomain.shlimm need n)
        (fun h => NeedDomain.shlimm_sound _ _ _ _ h) heval hargs
  case Oshrimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.shr v (.Vint n))
        (fun need => NeedDomain.shrimm need n)
        (fun h => NeedDomain.shrimm_sound _ _ _ _ h) heval hargs
  case Oshruimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.shru v (.Vint n))
        (fun need => NeedDomain.shruimm need n)
        (fun h => NeedDomain.shruimm_sound _ _ _ _ h) heval hargs
  case Ororimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.ror v (.Vint n))
        (fun need => NeedDomain.ror need n)
        (fun h => NeedDomain.ror_sound _ _ _ _ h) heval hargs
  case Olea addr =>
    change Op.eval_addressing32 ge sp addr args = some value at heval
    change ∃ targetValue, Op.eval_addressing32 ge sp addr targetArgs = some targetValue ∧
      vagree value targetValue need
    exact needsOfAddressing32Sound heval hargs
  case Omakelong =>
    exact
      binaryNeedSound Values.Val.longofwords NeedDomain.makelong_hi NeedDomain.makelong_lo
        (fun hhi hlo => NeedDomain.makelong_sound _ _ _ _ _ hhi hlo) heval hargs
  case Olowlong =>
    exact
      unaryNeedSound Values.Val.loword NeedDomain.loword
        (fun h => NeedDomain.loword_sound _ _ _ h) heval hargs
  case Ohighlong =>
    exact
      unaryNeedSound Values.Val.hiword NeedDomain.hiword
        (fun h => NeedDomain.hiword_sound _ _ _ h) heval hargs
  case Ocast32signed =>
    exact
      unaryNeedSound Values.Val.longofint NeedDomain.longofint
        (fun h => NeedDomain.longofint_sound _ _ _ h) heval hargs
  case Ocast32unsigned =>
    exact
      unaryNeedSound Values.Val.longofintu NeedDomain.longofintu
        (fun h => NeedDomain.longofintu_sound _ _ _ h) heval hargs
  case Onegl =>
    exact
      unaryNeedSound (Values.Val.negl) NeedDomain.modarith
        (fun h => NeedDomain.negl_sound _ _ _ h) heval hargs
  case Oaddlimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.addl v (.Vlong n)) NeedDomain.modarith
        (fun h => NeedDomain.addl_sound _ _ _ _ _ h (vagree_same _ _)) heval hargs
  case Omull =>
    exact
      binaryNeedSound (Values.Val.mull) NeedDomain.modarith NeedDomain.modarith
        (fun h₁ h₂ => NeedDomain.mull_sound _ _ _ _ _ h₁ h₂) heval hargs
  case Omullimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.mull v (.Vlong n)) NeedDomain.modarith
        (fun h => NeedDomain.mull_sound _ _ _ _ _ h (vagree_same _ _)) heval hargs
  case Oandl =>
    exact
      binaryNeedSound (Values.Val.andl) NeedDomain.bitwise NeedDomain.bitwise
        (fun h₁ h₂ => NeedDomain.andl_sound _ _ _ _ _ h₁ h₂) heval hargs
  case Oandlimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.andl v (.Vlong n))
        (fun need => NeedDomain.andlimm need n)
        (fun h => NeedDomain.andlimm_sound _ _ _ _ h) heval hargs
  case Oorl =>
    exact
      binaryNeedSound (Values.Val.orl) NeedDomain.bitwise NeedDomain.bitwise
        (fun h₁ h₂ => NeedDomain.orl_sound _ _ _ _ _ h₁ h₂) heval hargs
  case Oorlimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.orl v (.Vlong n))
        (fun need => NeedDomain.orlimm need n)
        (fun h => NeedDomain.orlimm_sound _ _ _ _ h) heval hargs
  case Oxorl =>
    exact
      binaryNeedSound (Values.Val.xorl) NeedDomain.bitwise NeedDomain.bitwise
        (fun h₁ h₂ => NeedDomain.xorl_sound _ _ _ _ _ h₁ h₂) heval hargs
  case Oxorlimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.xorl v (.Vlong n)) NeedDomain.bitwise
        (fun h => NeedDomain.xorl_sound _ _ _ _ _ h (vagree_same _ _)) heval hargs
  case Onotl =>
    exact
      unaryNeedSound (Values.Val.notl) NeedDomain.bitwise
        (fun h => NeedDomain.notl_sound _ _ _ h) heval hargs
  case Oshllimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.shll v (.Vint n))
        (fun need => NeedDomain.shllimm need n)
        (fun h => NeedDomain.shllimm_sound _ _ _ _ h) heval hargs
  case Oshrlimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.shrl v (.Vint n))
        (fun need => NeedDomain.shrlimm need n)
        (fun h => NeedDomain.shrlimm_sound _ _ _ _ h) heval hargs
  case Oshrluimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.shrlu v (.Vint n))
        (fun need => NeedDomain.shrluimm need n)
        (fun h => NeedDomain.shrluimm_sound _ _ _ _ h) heval hargs
  case Ororlimm n =>
    exact
      unaryNeedSound (fun v => Values.Val.rorl v (.Vint n))
        (fun need => NeedDomain.rorl need n)
        (fun h => NeedDomain.rorl_sound _ _ _ _ h) heval hargs
  case Oleal addr =>
    change Op.eval_addressing64 ge sp addr args = some value at heval
    change ∃ targetValue, Op.eval_addressing64 ge sp addr targetArgs = some targetValue ∧
      vagree value targetValue need
    exact needsOfAddressing64Sound heval hargs
  case Ocmp cond =>
    change some (Values.Val.of_optbool (Op.eval_condition cond args sourceMem)) = some value at heval
    cases heval
    refine ⟨_, rfl, ?_⟩
    cases hc : Op.eval_condition cond args sourceMem with
    | none => exact vagree_lessdef _ _ _ (Values.Val.lessdef_undef _)
    | some b => rw [needsOfConditionSound hperm hc hargs]; exact vagree_same _ _
  case Osel cond ty =>
    cases hargs with
    | vagree_list_nil => exact absurd heval (by simp [Op.eval_operation])
    | vagree_list_cons h₁ ht => cases ht with
      | vagree_list_nil => exact absurd heval (by simp [Op.eval_operation])
      | vagree_list_cons h₂ hrest =>
        change some (Values.Val.select (Op.eval_condition cond _ sourceMem) _ _ ty) = some value
          at heval
        cases heval
        refine ⟨_, rfl, ?_⟩
        cases hc : Op.eval_condition cond _ sourceMem with
        | none => exact vagree_lessdef _ _ _ (Values.Val.lessdef_undef _)
        | some b =>
          rw [needsOfConditionSound hperm hc hrest]
          exact select_sound _ _ _ _ _ _ _ h₁ h₂

private theorem unaryRedundantSound (fn : Values.val → Values.val) (transfer : nval → nval)
    (check : nval → Bool)
    (sound : ∀ {source target need}, check need = true →
      vagree source target (transfer need) → vagree (fn source) target need)
    {sourceHead targetHead value : Values.val} {sourceTail targetTail : List Values.val}
    {need : nval}
    (hr : check need = true)
    (heval : (match sourceHead :: sourceTail with | [v1] => some (fn v1) | _ => none) = some value)
    (hargs : vagree_list (sourceHead :: sourceTail) (targetHead :: targetTail)
      [transfer need]) :
    vagree value targetHead need := by
  cases sourceTail with
  | cons second rest => simp at heval
  | nil =>
      simp only [Option.some.injEq] at heval
      subst value
      cases hargs with
      | vagree_list_cons hag htail => cases htail with
        | vagree_list_nil => exact sound hr hag

-- Lean: the proof of Rocq's `operation_is_redundant_sound` (below), for any stack pointer value.
private theorem operationIsRedundantSound {F V : Type} {ge : Globalenvs.Genv.t F V} {sp : Values.val}
    {op : Op.operation} {sourceHead targetHead value : Values.val}
    {sourceTail targetTail : List Values.val} {sourceMem : Mem.mem} {need : nval}
    (hr : operation_is_redundant op need = true)
    (heval : Op.eval_operation ge sp op (sourceHead :: sourceTail) sourceMem = some value)
    (hargs : vagree_list (sourceHead :: sourceTail) (targetHead :: targetTail)
      (needs_of_operation op need)) :
    vagree value targetHead need := by
  cases op <;> simp only [operation_is_redundant] at hr
  all_goals try contradiction
  case Ocast8signed =>
    exact
      unaryRedundantSound (Values.Val.sign_ext 8) (NeedDomain.sign_ext 8)
        (NeedDomain.sign_ext_redundant 8)
        (fun hc ha => NeedDomain.sign_ext_redundant_sound _ _ _ _ hc ha (by omega))
        hr heval hargs
  case Ocast8unsigned =>
    exact
      unaryRedundantSound (Values.Val.zero_ext 8) (NeedDomain.zero_ext 8)
        (NeedDomain.zero_ext_redundant 8)
        (fun hc ha => NeedDomain.zero_ext_redundant_sound _ _ _ _ hc ha (by omega))
        hr heval hargs
  case Ocast16signed =>
    exact
      unaryRedundantSound (Values.Val.sign_ext 16) (NeedDomain.sign_ext 16)
        (NeedDomain.sign_ext_redundant 16)
        (fun hc ha => NeedDomain.sign_ext_redundant_sound _ _ _ _ hc ha (by omega))
        hr heval hargs
  case Ocast16unsigned =>
    exact
      unaryRedundantSound (Values.Val.zero_ext 16) (NeedDomain.zero_ext 16)
        (NeedDomain.zero_ext_redundant 16)
        (fun hc ha => NeedDomain.zero_ext_redundant_sound _ _ _ _ hc ha (by omega))
        hr heval hargs
  case Oandimm n =>
    exact
      unaryRedundantSound (fun v => Values.Val.and v (.Vint n))
        (fun need => NeedDomain.andimm need n)
        (fun need => NeedDomain.andimm_redundant need n)
        (fun hc ha => NeedDomain.andimm_redundant_sound _ _ _ _ hc ha)
        hr heval hargs
  case Oorimm n =>
    exact
      unaryRedundantSound (fun v => Values.Val.or v (.Vint n))
        (fun need => NeedDomain.orimm need n)
        (fun need => NeedDomain.orimm_redundant need n)
        (fun hc ha => NeedDomain.orimm_redundant_sound _ _ _ _ hc ha)
        hr heval hargs
  case Oandlimm n =>
    exact
      unaryRedundantSound (fun v => Values.Val.andl v (.Vlong n))
        (fun need => NeedDomain.andlimm need n)
        (fun need => NeedDomain.andlimm_redundant need n)
        (fun hc ha => NeedDomain.andlimm_redundant_sound _ _ _ _ hc ha)
        hr heval hargs
  case Oorlimm n =>
    exact
      unaryRedundantSound (fun v => Values.Val.orl v (.Vlong n))
        (fun need => NeedDomain.orlimm need n)
        (fun need => NeedDomain.orlimm_redundant need n)
        (fun hc ha => NeedDomain.orlimm_redundant_sound _ _ _ _ hc ha)
        hr heval hargs

section SOUNDNESS

-- Lean: Rocq's `genv` (RTL) generalised to any `Genv F V`.
variable {F V : Type} (ge : Globalenvs.Genv.t F V)
variable (sp : Values.block)
variable {m m' : Mem.mem}
variable (PERM : ∀ b ofs k p, Mem.perm m b ofs k p → Mem.perm m' b ofs k p)

-- Lean: `PERM` on the boolean `Mem.permb` used by the executable `evalCondition`.
include PERM in
private theorem permb_of_PERM :
    ∀ b ofs k p, Mem.permb m b ofs k p = true → Mem.permb m' b ofs k p = true := by
  intro b ofs k p h
  exact (Mem.permb_iff _ _ _ _ _).2 (PERM b ofs k p ((Mem.permb_iff _ _ _ _ _).1 h))

include PERM in
theorem needs_of_condition_sound :
    ∀ cond args b args',
    Op.eval_condition cond args m = some b →
    vagree_list args args' (needs_of_condition cond) →
    Op.eval_condition cond args' m' = some b := by
  intro cond args b args' h1 h2
  exact needsOfConditionSound (permb_of_PERM PERM) h1 h2

theorem needs_of_addressing_32_sound :
    ∀ sp addr args v nv args',
    Op.eval_addressing32 ge (.Vptr sp Ptrofs.zero) addr args = some v →
    vagree_list args args' (needs_of_addressing addr nv) →
    ∃ v',
       Op.eval_addressing32 ge (.Vptr sp Ptrofs.zero) addr args' = some v'
    ∧ vagree v v' nv := by
  intro sp addr args v nv args' h1 h2
  exact needsOfAddressing32Sound h1 h2

theorem needs_of_addressing_64_sound :
    ∀ sp addr args v nv args',
    Op.eval_addressing64 ge (.Vptr sp Ptrofs.zero) addr args = some v →
    vagree_list args args' (needs_of_addressing addr nv) →
    ∃ v',
       Op.eval_addressing64 ge (.Vptr sp Ptrofs.zero) addr args' = some v'
    ∧ vagree v v' nv := by
  intro sp addr args v nv args' h1 h2
  exact needsOfAddressing64Sound h1 h2

include PERM in
theorem needs_of_operation_sound :
    ∀ op args v nv args',
    Op.eval_operation ge (.Vptr sp Ptrofs.zero) op args m = some v →
    vagree_list args args' (needs_of_operation op nv) →
    nv ≠ .Nothing →
    ∃ v',
       Op.eval_operation ge (.Vptr sp Ptrofs.zero) op args' m' = some v'
    ∧ vagree v v' nv := by
  intro op args v nv args' h1 h2 h3
  exact needsOfOperationSound (permb_of_PERM PERM) h1 h2 h3

theorem operation_is_redundant_sound :
    ∀ op nv arg1 args v arg1' args',
    operation_is_redundant op nv = true →
    Op.eval_operation ge (.Vptr sp Ptrofs.zero) op (arg1 :: args) m = some v →
    vagree_list (arg1 :: args) (arg1' :: args') (needs_of_operation op nv) →
    vagree v arg1' nv := by
  intro op nv arg1 args v arg1' args' h1 h2 h3
  exact operationIsRedundantSound h1 h2 h3

end SOUNDNESS

end CompCert.NeedOp

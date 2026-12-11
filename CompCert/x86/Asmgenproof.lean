/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-                  Xavier Leroy, INRIA Paris                          -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.x86.Asmgenproof1
import CompCert.lean.support.ExtSpecProps
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 x86/Asmgenproof.v; differences: see docs/mirror/ADAPTATIONS.md

/-! Correctness proof for x86-64 generation: main proof. -/

namespace CompCert.Asmgenproof

-- Rocq: Require Import Coqlib Errors.
-- Rocq: Require Import Integers Floats AST Linking.
-- Rocq: Require Import Values Memory Events Globalenvs Smallstep.
-- Rocq: Require Import Op Locations Mach Conventions Asm.
-- Rocq: Require Import Asmgen Asmgenproof0 Asmgenproof1.
-- (Lean: Mach is not opened: its `find_label`, `code`, ... clash with Asmgenproof0's and Asm's.)
open CompCert.Coqlib CompCert.Errors CompCert.Integers CompCert.Floats CompCert.AST CompCert.Linking
  CompCert.Values CompCert.Events CompCert.Globalenvs CompCert.Smallstep CompCert.Op
  CompCert.Locations CompCert.Conventions CompCert.Asm CompCert.Asmgen CompCert.Asmgenproof0
  CompCert.Asmgenproof1

def match_prog (p : Mach.program) (tp : Asm.program) :=
  Linking.match_program (fun _ f tf => Asmgen.transf_fundef f = .OK tf) Eq p tp

theorem transf_program_match :
    ∀ p tp, Asmgen.transf_program p = .OK tp → match_prog p tp := by
  intro p tp h
  exact Linking.match_transform_partial_program Asmgen.transf_fundef p tp h

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfPartialLink` (no declaration in
-- Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the instance is declared.
private instance TransfAsmgenLink : Linking.TransfLink match_prog :=
  Linking.TransfPartialLink Asmgen.transf_function

section PRESERVATION

variable {prog : Mach.program} {tprog : Asm.program}
variable (TRANSF : match_prog prog tprog)

local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

-- Lean: the port's semantics take the external-call specification `S`; `hS` are its properties.
variable {S : ExtSpec} (hS : S.Properties)

include TRANSF in
theorem symbols_preserved :
    ∀ (s : AST.ident), Genv.find_symbol tge s = Genv.find_symbol ge s :=
  Globalenvs.Genv.find_symbol_match TRANSF

include TRANSF in
theorem senv_preserved :
    Globalenvs.Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Globalenvs.Genv.senv_match TRANSF

-- Lean: the symbol environments are equal (stronger than Rocq's `Senv.equiv`): the port's
-- external-call specification `S.Properties` has no symbol-preservation property (Rocq's
-- `ec_symbols_preserved`), so external calls are transported along this equality
-- (helpers in lean/support/SenvEq).
include TRANSF in
private theorem senv_preserved_eq :
    Genv.to_senv tge = Genv.to_senv ge := by
  obtain ⟨hs, hn⟩ := SenvEq.add_globals_symb (fun a b h => h.1) _ _ TRANSF.1
    (Genv.empty_genv prog.prog_public) (Genv.empty_genv tprog.prog_public) rfl rfl
  have E := senv_preserved TRANSF
  refine SenvEq.senv_ext (funext E.1) (funext E.2.1) ?_ (funext E.2.2) hn.symm
  funext b
  show Genv.invert_symbol (Genv.globalenv tprog) b = Genv.invert_symbol (Genv.globalenv prog) b
  unfold Genv.invert_symbol
  rw [show (Genv.globalenv tprog).genv_symb = (Genv.globalenv prog).genv_symb from hs.symm]

include TRANSF in
theorem functions_translated :
    ∀ b f,
    Genv.find_funct_ptr ge b = some f →
    ∃ tf,
    Genv.find_funct_ptr tge b = some tf ∧ Asmgen.transf_fundef f = .OK tf :=
  Globalenvs.Genv.find_funct_ptr_transf_partial TRANSF

include TRANSF in
theorem functions_transl :
    ∀ fb f tf,
    Genv.find_funct_ptr ge fb = some (.Internal f) →
    Asmgen.transf_function f = .OK tf →
    Genv.find_funct_ptr tge fb = some (.Internal tf) := by
  intro fb f tf hfind htrans
  obtain ⟨tfd, htfind, hfd⟩ := functions_translated TRANSF _ _ hfind
  simp only [Asmgen.transf_fundef, AST.transf_partial_fundef, Errors.res.map, Errors.bind] at hfd
  rw [htrans] at hfd
  cases hfd
  exact htfind

/-! # Properties of control flow -/

-- Lean: `list_length_z` (Coqlib) is the length.
-- Lean: `Coqlib.list_length_z` (Coqlib) is the length.
private theorem list_length_z_eq {A : Type} (l : List A) : Coqlib.list_length_z l = l.length := by
  induction l with
  | nil => rfl
  | cons _ tl ih => rw [Coqlib.list_length_z_cons, ih]; simp

theorem transf_function_no_overflow :
    ∀ (f : Mach.function) (tf : Asm.function),
    Asmgen.transf_function f = .OK tf →
    Coqlib.list_length_z tf.fn_code ≤ Ptrofs.max_unsigned := by
  intro f tf h
  rw [list_length_z_eq]
  change Errors.bind (Asmgen.transl_function f) (fun function =>
    if Ptrofs.max_unsigned < (function.fn_code.length : Int)
    then (.Error (Errors.msg "code size exceeded") : Errors.res Asm.function) else .OK function) = .OK tf at h
  cases ht : Asmgen.transl_function f with
  | Error msg =>
      rw [ht] at h
      contradiction
  | OK function =>
      rw [ht] at h
      change (if Ptrofs.max_unsigned < (function.fn_code.length : Int)
        then (.Error (Errors.msg "code size exceeded") : Errors.res Asm.function) else .OK function) = .OK tf at h
      split at h
      · simp [Asmgen.error] at h
      · cases h
        change _ ≤ Ptrofs.max_unsigned
        omega

-- Lean: inversion of `transl_code_at_pc` (Rocq's `inv`).
private theorem translCodeAtPcInv {«ge» pc block function code parent target targetCode}
    (h : transl_code_at_pc «ge» pc block function code parent target targetCode) :
    ∃ offset,
      pc = .Vptr block offset ∧
      Genv.find_funct_ptr «ge» block = some (.Internal function) ∧
      Asmgen.transf_function function = .OK target ∧
      Asmgen.transl_code function code parent = .OK targetCode ∧
      code_tail (Ptrofs.unsigned offset) target.fn_code targetCode := by
  cases h with
  | transl_code_at_pc_intro hfind hfunction hcode htail =>
      exact ⟨_, rfl, hfind, hfunction, hcode, htail⟩

include TRANSF in
theorem exec_straight_exec :
    ∀ block function code parent target targetCode tail rs m rs' m',
    transl_code_at_pc ge (rs .PC) block function code parent
      target targetCode →
    exec_straight tge target targetCode rs m
      tail rs' m' →
    Smallstep.plus (Asm.step S) tge
      (.State rs m) [] (.State rs' m') := by
  intro block function code parent target targetCode tail rs m rs' m' hat hstraight
  obtain ⟨offset, hpc, hfind, htrans, hcode, htail⟩ := translCodeAtPcInv hat
  exact exec_straight_steps_1 _ _ _ _ _ _ hstraight (transf_function_no_overflow _ _ htrans) _ _
    hpc (functions_transl TRANSF _ _ _ hfind htrans) htail

-- Lean: `exec_straight_at` for any Mach global environment and without `TRANSF`, as the previous
-- port stated it (`execStraightAt`).
private theorem exec_straight_at_gen {«ge» : Mach.genv}
    {block function code parent target targetCode}
    {tail tailParent tailCode rs m rs' m'}
    (hat : transl_code_at_pc «ge» (rs .PC) block function code parent target targetCode)
    (htransTail : Asmgen.transl_code function tail tailParent = .OK tailCode)
    (hstraight : exec_straight tge target targetCode rs m
      tailCode rs' m') :
    transl_code_at_pc «ge» (rs' .PC) block function tail tailParent target tailCode := by
  obtain ⟨offset, hpc, hfind, htrans, hcode, hcodeTail⟩ := translCodeAtPcInv hat
  obtain ⟨offset', hpc', htail⟩ :=
    exec_straight_steps_2' hstraight (transf_function_no_overflow _ _ htrans) hpc hcodeTail
  rw [hpc']
  exact transl_code_at_pc_intro hfind htrans htransTail htail

theorem exec_straight_at :
    ∀ block function code parent target targetCode tail tailParent tailCode rs m rs' m',
    transl_code_at_pc ge (rs .PC) block function code parent target targetCode →
    Asmgen.transl_code function tail tailParent = .OK tailCode →
    exec_straight tge target targetCode rs m
      tailCode rs' m' →
    transl_code_at_pc ge (rs' .PC) block function tail tailParent target tailCode := fun block function code parent target targetCode tail tailParent tailCode rs m rs' m' hat htransTail hstraight =>
  exec_straight_at_gen hat htransTail hstraight

/-! The following lemmas show that the translation from Mach to Asm
  preserves labels, in the sense that the following diagram commutes:
<<
                          translation
        Mach code ------------------------ Asm instr sequence
            |                                          |
            | Mach.find_label lbl       find_label lbl |
            |                                          |
            v                                          v
        Mach code tail ------------------- Asm instr seq tail
                          translation
>>
  The proof demands many boring lemmas showing that Asm constructor
  functions do not introduce new labels.

  In passing, we also prove a "is tail" property of the generated Asm code. -/

section TRANSL_LABEL

-- Lean: `tail_nolabel` for one or several label-free instructions and binds (Rocq's `TailNoLabel`).
private theorem resBindOk {A B : Type} {x : Errors.res A} {f : A → Errors.res B} {b : B}
    (h : x.bind f = .OK b) : ∃ a, x = .OK a ∧ f a = .OK b := by
  cases x with
  | Error msg => contradiction
  | OK a => exact ⟨a, rfl, h⟩

-- Lean: `nolabel` from the Boolean test `is_label` (Rocq's `exact I` hint).
private theorem nolabel_of_isLabel {instr : Asm.instruction}
    (h : ∀ label, Asm.is_label label instr = false) : nolabel instr := by
  cases instr with
  | Plabel l => simp [Asm.is_label] at h
  | _ => trivial

private theorem oneNoLabel (instr : Asm.instruction)
    (h : ∀ label, Asm.is_label label instr = false) (tail : Asm.code) :
    tail_nolabel tail (instr :: tail) :=
  tail_nolabel_cons _ _ _ (nolabel_of_isLabel h) (tail_nolabel_refl tail)

private theorem appendNoLabel (pre tail : Asm.code)
    (h : ∀ instr, instr ∈ pre → ∀ label, Asm.is_label label instr = false) :
    tail_nolabel tail (pre ++ tail) := by
  induction pre with
  | nil => exact tail_nolabel_refl tail
  | cons instr rest ih =>
      exact tail_nolabel_cons _ _ _ (nolabel_of_isLabel (h instr (by simp)))
        (ih (fun i hi => h i (by simp [hi])))

private theorem bindOneLabel {A : Type} {x : Errors.res A} {mk : A → Asm.instruction}
    {tail code : Asm.code} (hlabel : ∀ a label, Asm.is_label label (mk a) = false)
    (h : x.bind (fun a => .OK (mk a :: tail)) = .OK code) :
    tail_nolabel tail code := by
  cases x with
  | Error msg => contradiction
  | OK a =>
      cases h
      exact oneNoLabel _ (hlabel a) _

private theorem bindTwoLabel {A B : Type} {x : Errors.res A} {y : A → Errors.res B}
    {mk : A → B → Asm.instruction} {tail code : Asm.code}
    (hlabel : ∀ a b label, Asm.is_label label (mk a b) = false)
    (h : x.bind (fun a => (y a).bind (fun b => .OK (mk a b :: tail))) = .OK code) :
    tail_nolabel tail code := by
  cases x with
  | Error msg => contradiction
  | OK a =>
      change (y a).bind (fun b => .OK (mk a b :: tail)) = .OK code at h
      cases hy : y a with
      | Error msg => rw [hy] at h; contradiction
      | OK b =>
          rw [hy] at h
          cases h
          exact oneNoLabel _ (hlabel a b) _

theorem mk_mov_label :
    ∀ dst src tail code,
    Asmgen.mk_mov dst src tail = .OK code →
    tail_nolabel tail code := by
  intro dst src tail code h
  cases dst <;> cases src <;> simp [Asmgen.mk_mov, Asmgen.error] at h
  all_goals cases h; apply oneNoLabel; intro; rfl

-- Rocq: Hint Resolve mk_mov_label: labels.

theorem mk_shrximm_label :
    ∀ amount tail code,
    Asmgen.mk_shrximm amount tail = .OK code →
    tail_nolabel tail code := by
  intro amount tail code h
  simp only [Asmgen.mk_shrximm] at h
  cases h
  apply appendNoLabel
  intro instr hin label
  simp at hin
  rcases hin with rfl | rfl | rfl | rfl <;> rfl

-- Rocq: Hint Resolve mk_shrximm_label: labels.

theorem mk_shrxlimm_label :
    ∀ amount tail code,
    Asmgen.mk_shrxlimm amount tail = .OK code →
    tail_nolabel tail code := by
  intro amount tail code h
  simp only [Asmgen.mk_shrxlimm] at h
  split at h
  · cases h
    exact oneNoLabel _ (fun _ => rfl) _
  · cases h
    apply appendNoLabel
    intro instr hin label
    simp at hin
    rcases hin with rfl | rfl | rfl | rfl <;> rfl

-- Rocq: Hint Resolve mk_shrxlimm_label: labels.

private theorem mkIntconvLabel {mk dst src tail code}
    (hnolabel : ∀ r r' label, Asm.is_label label (mk r r') = false)
    (h : Asmgen.mk_intconv mk dst src tail = .OK code) : tail_nolabel tail code := by
  simp only [Asmgen.mk_intconv] at h
  split at h
  · cases h
    exact oneNoLabel _ (hnolabel _ _) _
  · cases h
    apply tail_nolabel_cons _ _ _ (by simp [nolabel])
    exact oneNoLabel _ (hnolabel _ _) _

theorem mk_intconv_label :
    ∀ (f : Asm.ireg → Asm.ireg → Asm.instruction) (r1 r2 : Asm.ireg) (k c : Asm.code),
    Asmgen.mk_intconv f r1 r2 k = .OK c →
    (∀ r r', nolabel (f r r')) →
    tail_nolabel k c := by
  intro f r1 r2 k c h hf
  refine mkIntconvLabel ?_ h
  intro r r' lbl
  have := hf r r'
  revert this
  cases f r r' with
  | Plabel l => intro h; exact h.elim
  | _ => intro _; rfl

-- Rocq: Hint Resolve mk_intconv_label: labels.

theorem mk_storebyte_label :
    ∀ addr src tail code,
    Asmgen.mk_storebyte addr src tail = .OK code →
    tail_nolabel tail code := by
  intro addr src tail code h
  simp [Asmgen.mk_storebyte, Archi.ptr64] at h
  cases h
  exact oneNoLabel _ (fun _ => rfl) _

-- Rocq: Hint Resolve mk_storebyte_label: labels.

theorem loadind_label :
    ∀ base offset ty dst tail code,
    Asmgen.loadind base offset ty dst tail = .OK code →
    tail_nolabel tail code := by
  intro base offset ty dst tail code h
  cases ty <;> cases dst <;>
    simp [Asmgen.loadind, Asm.preg_of, Asmgen.error, Archi.ptr64] at h
  all_goals cases h; apply oneNoLabel; intro; rfl

theorem storeind_label :
    ∀ base offset ty src tail code,
    Asmgen.storeind src base offset ty tail = .OK code →
    tail_nolabel tail code := by
  intro base offset ty src tail code h
  cases ty <;> cases src <;>
    simp [Asmgen.storeind, Asm.preg_of, Asmgen.error, Archi.ptr64] at h
  all_goals cases h; apply oneNoLabel; intro; rfl

theorem mk_setcc_base_label :
    ∀ (cond : Asmgen.extcond) (dst : Asm.ireg) (tail : Asm.code),
    tail_nolabel tail (Asmgen.mk_setcc_base cond dst tail) := by
  intro cond dst tail
  cases cond with
  | base => exact oneNoLabel _ (fun _ => rfl) _
  | or c1 c2 =>
    by_cases hdst : dst = .RAX <;> simp only [Asmgen.mk_setcc_base, hdst, ↓reduceIte]
    all_goals
      apply tail_nolabel_cons _ _ _ (by trivial)
      apply tail_nolabel_cons _ _ _ (by trivial)
      exact oneNoLabel _ (fun _ => rfl) _
  | and c1 c2 =>
    by_cases hdst : dst = .RAX <;> simp only [Asmgen.mk_setcc_base, hdst, ↓reduceIte]
    all_goals
      apply tail_nolabel_cons _ _ _ (by trivial)
      apply tail_nolabel_cons _ _ _ (by trivial)
      exact oneNoLabel _ (fun _ => rfl) _

theorem mk_setcc_label :
    ∀ (cond : Asmgen.extcond) (dst : Asm.ireg) (tail : Asm.code),
    tail_nolabel tail (Asmgen.mk_setcc cond dst tail) := by
  intro cond dst tail
  simp only [Asmgen.mk_setcc]
  split
  · exact mk_setcc_base_label cond dst tail
  · exact tail_nolabel_trans _ _ _
      (mk_setcc_base_label cond .RAX (.Pmov_rr dst .RAX :: tail))
      (oneNoLabel _ (fun _ => rfl) _)

theorem mk_jcc_label :
    ∀ (cond : Asmgen.extcond) (label : Asm.label) (tail : Asm.code),
    tail_nolabel tail (Asmgen.mk_jcc cond label tail) := by
  intro cond label tail
  cases cond with
  | base => exact oneNoLabel _ (fun _ => rfl) _
  | or =>
    apply tail_nolabel_cons _ _ _ (by trivial)
    exact oneNoLabel _ (fun _ => rfl) _
  | and => exact oneNoLabel _ (fun _ => rfl) _

theorem mk_sel_label :
    ∀ cond dst src tail code,
    Asmgen.mk_sel cond dst src tail = .OK code →
    tail_nolabel tail code := by
  intro cond dst src tail code h
  cases cond with
  | base =>
    simp [Asmgen.mk_sel] at h
    cases h
    exact oneNoLabel _ (fun _ => rfl) _
  | or => simp [Asmgen.mk_sel, Asmgen.error] at h
  | and =>
    simp [Asmgen.mk_sel] at h
    cases h
    apply tail_nolabel_cons _ _ _ (by trivial)
    exact oneNoLabel _ (fun _ => rfl) _

theorem transl_cond_label :
    ∀ cond args tail code,
    Asmgen.transl_cond cond args tail = .OK code →
    tail_nolabel tail code := by
  intro cond args tail code h
  fun_cases Asmgen.transl_cond cond args tail <;> simp only [Asmgen.transl_cond] at h
  all_goals try exact bindTwoLabel (fun _ _ _ => rfl) h
  all_goals try exact bindOneLabel (fun _ _ => by split <;> rfl) h
  all_goals try exact bindOneLabel (fun _ _ => rfl) h
  all_goals try contradiction
  case case9 cmp a1 a2 =>
    exact bindTwoLabel (x := Asmgen.freg_of a1) (y := fun _ => Asmgen.freg_of a2)
      (mk := fun r₁ r₂ => Asmgen.floatcomp cmp r₁ r₂)
      (fun _ _ _ => by cases cmp <;> rfl) h
  case case10 cmp a1 a2 =>
    exact bindTwoLabel (x := Asmgen.freg_of a1) (y := fun _ => Asmgen.freg_of a2)
      (mk := fun r₁ r₂ => Asmgen.floatcomp cmp r₁ r₂)
      (fun _ _ _ => by cases cmp <;> rfl) h
  case case11 cmp a1 a2 =>
    exact bindTwoLabel (x := Asmgen.freg_of a1) (y := fun _ => Asmgen.freg_of a2)
      (mk := fun r₁ r₂ => Asmgen.floatcomp32 cmp r₁ r₂)
      (fun _ _ _ => by cases cmp <;> rfl) h
  case case12 cmp a1 a2 =>
    exact bindTwoLabel (x := Asmgen.freg_of a1) (y := fun _ => Asmgen.freg_of a2)
      (mk := fun r₁ r₂ => Asmgen.floatcomp32 cmp r₁ r₂)
      (fun _ _ _ => by cases cmp <;> rfl) h

-- Lean: the label lemmas of `transl_sel` and of the comparison operation (inlined in Rocq).
private theorem translSelLabel {cond args dst src tail code}
    (h : Asmgen.transl_sel cond args dst src tail = .OK code) : tail_nolabel tail code := by
  simp only [Asmgen.transl_sel] at h
  split at h
  · cases h
    exact oneNoLabel _ (fun _ => rfl) _
  · obtain ⟨selected, hselect, hcond⟩ := resBindOk h
    exact tail_nolabel_trans _ _ _ (transl_cond_label _ _ _ _ hcond) (mk_sel_label _ _ _ _ _ hselect)

private theorem translCmpLabel {cond args dst tail code}
    (h : Asmgen.transl_cond cond args (Asmgen.mk_setcc (Asmgen.testcond_for_condition cond) dst tail) =
      .OK code) : tail_nolabel tail code :=
  tail_nolabel_trans _ _ _ (transl_cond_label _ _ _ _ h)
    (mk_setcc_label (Asmgen.testcond_for_condition cond) dst tail)

-- Lean: `tail_nolabel` of the results of `transl_op` (Rocq: `TailNoLabel` on each case).
private inductive LabelRes (tail : Asm.code) : Errors.res Asm.code → Prop where
  | error message : LabelRes tail (.Error message)
  | ok {code} : tail_nolabel tail code → LabelRes tail (.OK code)

private theorem labelResBind {A : Type} (tail : Asm.code) (value : Errors.res A)
    (next : A → Errors.res Asm.code)
    (hnext : ∀ a, LabelRes tail (next a)) :
    LabelRes tail (value.bind next) := by
  cases value with
  | Error message => exact .error message
  | OK value => exact hnext value

private theorem resBindOk' {A B : Type} {value : Errors.res A} {next : A → Errors.res B} {result : B}
    (h : value.bind next = .OK result) :
    ∃ intermediate, value = .OK intermediate ∧ next intermediate = .OK result := by
  cases value with
  | Error message => contradiction
  | OK intermediate => exact ⟨intermediate, rfl, h⟩

private theorem labelResSound (tail : Asm.code) (value : Errors.res Asm.code)
    (hsound : ∀ {code}, value = .OK code → tail_nolabel tail code) :
    LabelRes tail value := by
  cases h : value with
  | Error message => exact .error message
  | OK code => exact .ok (hsound h)

private theorem labelResBindOk (tail : Asm.code) (value : Errors.res Asm.code)
    (hvalue : LabelRes tail value) : LabelRes tail (value.bind .OK) := by
  cases hvalue with
  | error message => exact .error message
  | ok htail => exact .ok htail

private theorem labelResOne (tail : Asm.code) (instr : Asm.instruction)
    (hnolabel : ∀ label, Asm.is_label label instr = false) :
    LabelRes tail (.OK (instr :: tail)) :=
  .ok (tail_nolabel_cons _ _ _ (nolabel_of_isLabel hnolabel) (tail_nolabel_refl tail))

private theorem labelResPureOne (tail : Asm.code) (instr : Asm.instruction)
    (hnolabel : ∀ label, Asm.is_label label instr = false) :
    LabelRes tail (pure (instr :: tail)) := by
  exact .ok (tail_nolabel_cons _ _ _ (nolabel_of_isLabel hnolabel) (tail_nolabel_refl tail))

private theorem labelResCons {tail code : Asm.code} (instr : Asm.instruction)
    (hnolabel : ∀ label, Asm.is_label label instr = false)
    (h : LabelRes tail (.OK code)) : LabelRes tail (.OK (instr :: code)) := by
  cases h with
  | ok htail => exact .ok (tail_nolabel_cons _ _ _ (nolabel_of_isLabel hnolabel) htail)

private theorem labelResAppend {tail : Asm.code} (pre : List Asm.instruction)
    (hnolabel : ∀ instr, instr ∈ pre → ∀ label, Asm.is_label label instr = false) :
    LabelRes tail (.OK (pre ++ tail)) := by
  induction pre with
  | nil => exact .ok (tail_nolabel_refl tail)
  | cons instr rest ih =>
      exact labelResCons instr (hnolabel instr (by simp))
        (ih (fun item hm => hnolabel item (by simp [hm])))

private theorem labelResPureAppend {tail : Asm.code} (pre : List Asm.instruction)
    (hnolabel : ∀ instr, instr ∈ pre → ∀ label, Asm.is_label label instr = false) :
    LabelRes tail (pure (pre ++ tail)) :=
  labelResAppend pre hnolabel

private theorem labelResOk {tail code : Asm.code} {result : Errors.res Asm.code}
    (hresult : LabelRes tail result) (h : result = .OK code) :
    tail_nolabel tail code := by
  rw [h] at hresult
  cases hresult with
  | ok htail => exact htail

private theorem translOpMoveEq (arg result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Omove [arg] result tail =
      (Asmgen.mk_mov (Asm.preg_of result) (Asm.preg_of arg) tail).bind .OK := rfl

private theorem translOpCast8signedEq (src result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Ocast8signed [src] result tail =
      (Asmgen.ireg_of result).bind fun rd =>
      (Asmgen.ireg_of src).bind fun rs =>
      (Asmgen.mk_intconv .Pmovsb_rr rd rs tail).bind .OK := rfl

private theorem translOpCast8unsignedEq (src result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Ocast8unsigned [src] result tail =
      (Asmgen.ireg_of result).bind fun rd =>
      (Asmgen.ireg_of src).bind fun rs =>
      (Asmgen.mk_intconv .Pmovzb_rr rd rs tail).bind .OK := rfl

private theorem translOpMulhsEq (a b result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Omulhs [a, b] result tail = do
      Asmgen.checkEq a .AX; Asmgen.checkEq result .DX
      return .Pimull_r (← Asmgen.ireg_of b) :: tail := rfl

private theorem translOpMulhuEq (a b result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Omulhu [a, b] result tail = do
      Asmgen.checkEq a .AX; Asmgen.checkEq result .DX
      return .Pmull_r (← Asmgen.ireg_of b) :: tail := rfl

private theorem translOpDivEq (a b result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Odiv [a, b] result tail = do
      Asmgen.checkEq a .AX; Asmgen.checkEq b .CX; Asmgen.checkEq result .AX
      return [.Pcltd, .Pidivl .RCX] ++ tail := rfl

private theorem translOpDivuEq (a b result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Odivu [a, b] result tail = do
      Asmgen.checkEq a .AX; Asmgen.checkEq b .CX; Asmgen.checkEq result .AX
      return [.Pxorl_r .RDX, .Pdivl .RCX] ++ tail := rfl

private theorem translOpModEq (a b result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Omod [a, b] result tail = do
      Asmgen.checkEq a .AX; Asmgen.checkEq b .CX; Asmgen.checkEq result .DX
      return [.Pcltd, .Pidivl .RCX] ++ tail := rfl

private theorem translOpModuEq (a b result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Omodu [a, b] result tail = do
      Asmgen.checkEq a .AX; Asmgen.checkEq b .CX; Asmgen.checkEq result .DX
      return [.Pxorl_r .RDX, .Pdivl .RCX] ++ tail := rfl

private theorem translOpShrxEq (n : I32) (src result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op (.Oshrximm n) [src] result tail =
      (Asmgen.checkEq src .AX).bind fun _ =>
      (Asmgen.checkEq result .AX).bind fun _ =>
      (Asmgen.mk_shrximm n tail).bind .OK := rfl

private theorem translOpLeaEq (addr : Op.addressing) (args : List Machregs.mreg)
    (result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op (.Olea addr) args result tail = do
      return .Pleal (← Asmgen.ireg_of result)
        (Asmgen.normalize_addrmode_32 (← Asmgen.transl_addressing addr args)) :: tail := rfl

private theorem translOpNoMakelongEq (args : List Machregs.mreg) (result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Omakelong args result tail = Asmgen.error "transl_op" := rfl

private theorem translOpNoHighlongEq (args : List Machregs.mreg) (result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Ohighlong args result tail = Asmgen.error "transl_op" := rfl

private theorem translOpMullhsEq (a b result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Omullhs [a, b] result tail = do
      Asmgen.checkEq a .AX; Asmgen.checkEq result .DX
      return .Pimulq_r (← Asmgen.ireg_of b) :: tail := rfl

private theorem translOpMullhuEq (a b result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Omullhu [a, b] result tail = do
      Asmgen.checkEq a .AX; Asmgen.checkEq result .DX
      return .Pmulq_r (← Asmgen.ireg_of b) :: tail := rfl

private theorem translOpDivlEq (a b result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Odivl [a, b] result tail = do
      Asmgen.checkEq a .AX; Asmgen.checkEq b .CX; Asmgen.checkEq result .AX
      return [.Pcqto, .Pidivq .RCX] ++ tail := rfl

private theorem translOpDivluEq (a b result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Odivlu [a, b] result tail = do
      Asmgen.checkEq a .AX; Asmgen.checkEq b .CX; Asmgen.checkEq result .AX
      return [.Pxorq_r .RDX, .Pdivq .RCX] ++ tail := rfl

private theorem translOpModlEq (a b result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Omodl [a, b] result tail = do
      Asmgen.checkEq a .AX; Asmgen.checkEq b .CX; Asmgen.checkEq result .DX
      return [.Pcqto, .Pidivq .RCX] ++ tail := rfl

private theorem translOpModluEq (a b result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op .Omodlu [a, b] result tail = do
      Asmgen.checkEq a .AX; Asmgen.checkEq b .CX; Asmgen.checkEq result .DX
      return [.Pxorq_r .RDX, .Pdivq .RCX] ++ tail := rfl

private theorem translOpShrxlEq (n : I32) (src result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op (.Oshrxlimm n) [src] result tail =
      (Asmgen.checkEq src .AX).bind fun _ =>
      (Asmgen.checkEq result .AX).bind fun _ =>
      (Asmgen.mk_shrxlimm n tail).bind .OK := rfl

private theorem translOpLealEq (addr : Op.addressing) (args : List Machregs.mreg)
    (result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op (.Oleal addr) args result tail =
      (Asmgen.transl_addressing addr args).bind fun am =>
      (Asmgen.ireg_of result).bind fun r =>
      match Asmgen.normalize_addrmode_64 am with
      | (am', none) => .OK (.Pleaq r am' :: tail)
      | (am', some delta) => .OK ([.Pleaq r am', .Paddq_ri r delta] ++ tail) := rfl

private theorem translOpCmpEq (cond : Op.condition) (args : List Machregs.mreg)
    (result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op (.Ocmp cond) args result tail =
      (Asmgen.ireg_of result).bind fun r =>
      (Asmgen.transl_cond cond args (Asmgen.mk_setcc (Asmgen.testcond_for_condition cond) r tail)).bind .OK := rfl

private theorem translOpSelEq (cond : Op.condition) (ty : AST.typ)
    (a b : Machregs.mreg) (rest : List Machregs.mreg) (result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op (.Osel cond ty) (a :: b :: rest) result tail =
      (Asmgen.checkEq a result).bind fun _ =>
      (Asmgen.ireg_of result).bind fun rd =>
      (Asmgen.ireg_of b).bind fun rs =>
      (Asmgen.transl_sel cond rest rd rs tail).bind .OK := rfl

private theorem labelResIteOne (tail : Asm.code) (test : Bool)
    (yes no : Asm.instruction)
    (hyes : ∀ label, Asm.is_label label yes = false)
    (hno : ∀ label, Asm.is_label label no = false) :
    LabelRes tail (pure ((if test then yes else no) :: tail)) := by
  cases test <;> exact labelResPureOne tail _ (by assumption)

private theorem labelResIfOne (tail : Asm.code) (test : Prop) [Decidable test]
    (yes no : Asm.instruction)
    (hyes : ∀ label, Asm.is_label label yes = false)
    (hno : ∀ label, Asm.is_label label no = false) :
    LabelRes tail (pure ((if test then yes else no) :: tail)) := by
  by_cases htest : test
  · simp only [if_pos htest]
    exact labelResPureOne tail yes hyes
  · simp only [if_neg htest]
    exact labelResPureOne tail no hno

macro "finishLabelRes" t:ident : tactic => `(tactic|
  repeat' first
    | exact .error _
    | exact labelResSound $t:term _ (mk_mov_label _ _ _ _)
    | exact labelResSound $t:term _ (mk_shrximm_label _ _ _)
    | exact labelResSound $t:term _ (mk_shrxlimm_label _ _ _)
    | exact labelResSound $t:term _ (mkIntconvLabel (fun _ _ _ => rfl))
    | exact labelResBindOk $t:term _
        (labelResSound $t:term _ (mk_shrximm_label _ _ _))
    | exact labelResBindOk $t:term _
        (labelResSound $t:term _ (mk_shrxlimm_label _ _ _))
    | exact labelResBindOk $t:term _
        (labelResSound $t:term _ (mkIntconvLabel (fun _ _ _ => rfl)))
    | exact labelResBindOk $t:term _
        (labelResSound $t:term _ translCmpLabel)
    | exact labelResBindOk $t:term _
        (labelResSound $t:term _ translSelLabel)
    | exact labelResSound $t:term _ translCmpLabel
    | exact labelResSound $t:term _ translSelLabel
    | exact labelResIteOne $t:term _ _ _ (fun _ => rfl) (fun _ => rfl)
    | exact labelResIfOne $t:term _ _ _ (fun _ => rfl) (fun _ => rfl)
    | exact labelResPureOne $t:term _ (fun _ => by simp [isLabel])
    | (split <;> exact labelResPureOne $t:term _ (fun _ => rfl))
    | exact labelResPureOne $t:term _ (fun _ => rfl)
    | exact .ok (tail_nolabel_cons _ _ _ (by trivial)
        (tail_nolabel_refl $t:term))
    | (change LabelRes $t:term (.OK (_ :: $t:term));
       exact labelResOne $t:term _ (fun _ => rfl))
    | exact labelResAppend _ _ (by
        intro instr hin label
        simp at hin
        rcases hin with hin | hin
        · rw [hin]; rfl
        · rw [hin]; rfl)
    | exact labelResPureAppend _ (by
        intro instr hin label
        simp at hin
        rcases hin with hin | hin
        · rw [hin]; rfl
        · rw [hin]; rfl)
    | (apply labelResBind $t:term; intro _))

macro "nullaryLabel" xs:ident t:ident th:ident : tactic => `(tactic|
  cases $xs:term with
  | nil => rw [show _ from $th:term]; finishLabelRes $t
  | cons _ _ => exact .error _)

macro "unaryLabel" xs:ident t:ident th:ident : tactic => `(tactic|
  cases $xs:term with
  | nil => exact .error _
  | cons first rest =>
      cases rest with
      | nil => rw [show _ from $th:term]; finishLabelRes $t
      | cons _ _ => exact .error _)

macro "binaryLabel" xs:ident t:ident th:ident : tactic => `(tactic|
  cases $xs:term with
  | nil => exact .error _
  | cons first rest =>
      cases rest with
      | nil => exact .error _
      | cons second rest =>
          cases rest with
          | nil => rw [show _ from $th:term]; finishLabelRes $t
          | cons _ _ => exact .error _)

macro "rawUnaryLabel" xs:ident t:ident : tactic => `(tactic|
  cases $xs:term with
  | nil => exact .error _
  | cons first rest =>
      cases rest with
      | nil => unfold translOp; finishLabelRes $t
      | cons _ _ => exact .error _)

macro "rawBinaryLabel" xs:ident t:ident : tactic => `(tactic|
  cases $xs:term with
  | nil => exact .error _
  | cons first rest =>
      cases rest with
      | nil => exact .error _
      | cons second rest =>
          cases rest with
          | nil => unfold translOp; finishLabelRes $t
          | cons _ _ => exact .error _)

set_option maxHeartbeats 0 in
theorem transl_op_label :
    ∀ (op : Op.operation) (args : List Machregs.mreg) (result : Machregs.mreg) (tail code : Asm.code),
    Asmgen.transl_op op args result tail = .OK code →
    tail_nolabel tail code := by
  intro op args result tail code h
  have hall : LabelRes tail (Asmgen.transl_op op args result tail) := by
    cases op
    case Omove =>
      cases args with
      | nil => exact .error _
      | cons arg rest =>
          cases rest with
          | nil =>
              rw [translOpMoveEq]
              cases hm : Asmgen.mk_mov (Asm.preg_of result) (Asm.preg_of arg) tail with
              | Error message => exact .error message
              | OK generated => exact .ok (mk_mov_label _ _ _ _ hm)
          | cons second rest => exact .error _
    case Ointconst n =>
      cases args with
      | nil =>
          rw [Asmgen.translOp_intconst]
          apply labelResBind tail
          intro reg
          exact labelResOne tail _ (fun _ => by split <;> rfl)
      | cons first rest => exact .error _
    case Olongconst => nullaryLabel args tail Asmgen.translOp_longconst
    case Ofloatconst => nullaryLabel args tail Asmgen.translOp_floatconst
    case Osingleconst => nullaryLabel args tail Asmgen.translOp_singleconst
    case Oindirectsymbol => nullaryLabel args tail Asmgen.translOp_indirectsymbol
    case Ocast16signed => unaryLabel args tail Asmgen.translOp_cast16signed
    case Ocast16unsigned => unaryLabel args tail Asmgen.translOp_cast16unsigned
    case Oneg => unaryLabel args tail Asmgen.translOp_neg
    case Osub => binaryLabel args tail Asmgen.translOp_sub
    case Omul => binaryLabel args tail Asmgen.translOp_mul
    case Omulimm => unaryLabel args tail Asmgen.translOp_mulimm
    case Oand => binaryLabel args tail Asmgen.translOp_and
    case Oandimm => unaryLabel args tail Asmgen.translOp_andimm
    case Oor => binaryLabel args tail Asmgen.translOp_or
    case Oorimm => unaryLabel args tail Asmgen.translOp_orimm
    case Oxor => binaryLabel args tail Asmgen.translOp_xor
    case Oxorimm => unaryLabel args tail Asmgen.translOp_xorimm
    case Onot => unaryLabel args tail Asmgen.translOp_not
    case Oshl => binaryLabel args tail Asmgen.translOp_shl
    case Oshlimm => unaryLabel args tail Asmgen.translOp_shlimm
    case Oshr => binaryLabel args tail Asmgen.translOp_shr
    case Oshrimm => unaryLabel args tail Asmgen.translOp_shrimm
    case Oshru => binaryLabel args tail Asmgen.translOp_shru
    case Oshruimm => unaryLabel args tail Asmgen.translOp_shruimm
    case Ororimm => unaryLabel args tail Asmgen.translOp_rorimm
    case Oshldimm => binaryLabel args tail Asmgen.translOp_shldimm
    case Olowlong => unaryLabel args tail Asmgen.translOp_lowlong
    case Ocast32signed => unaryLabel args tail Asmgen.translOp_cast32signed
    case Ocast32unsigned => unaryLabel args tail Asmgen.translOp_cast32unsigned
    case Onegl => unaryLabel args tail Asmgen.translOp_negl
    case Oaddlimm => unaryLabel args tail Asmgen.translOp_addlimm
    case Osubl => binaryLabel args tail Asmgen.translOp_subl
    case Omull => binaryLabel args tail Asmgen.translOp_mull
    case Omullimm => unaryLabel args tail Asmgen.translOp_mullimm
    case Oandl => binaryLabel args tail Asmgen.translOp_andl
    case Oandlimm => unaryLabel args tail Asmgen.translOp_andlimm
    case Oorl => binaryLabel args tail Asmgen.translOp_orl
    case Oorlimm => unaryLabel args tail Asmgen.translOp_orlimm
    case Oxorl => binaryLabel args tail Asmgen.translOp_xorl
    case Oxorlimm => unaryLabel args tail Asmgen.translOp_xorlimm
    case Onotl => unaryLabel args tail Asmgen.translOp_notl
    case Oshll => binaryLabel args tail Asmgen.translOp_shll
    case Oshllimm => unaryLabel args tail Asmgen.translOp_shllimm
    case Oshrl => binaryLabel args tail Asmgen.translOp_shrl
    case Oshrlimm => unaryLabel args tail Asmgen.translOp_shrlimm
    case Oshrlu => binaryLabel args tail Asmgen.translOp_shrlu
    case Oshrluimm => unaryLabel args tail Asmgen.translOp_shrluimm
    case Ororlimm => unaryLabel args tail Asmgen.translOp_rorlimm
    case Onegf => unaryLabel args tail Asmgen.translOp_negf
    case Oabsf => unaryLabel args tail Asmgen.translOp_absf
    case Oaddf => binaryLabel args tail Asmgen.translOp_addf
    case Osubf => binaryLabel args tail Asmgen.translOp_subf
    case Omulf => binaryLabel args tail Asmgen.translOp_mulf
    case Odivf => binaryLabel args tail Asmgen.translOp_divf
    case Omaxf => binaryLabel args tail Asmgen.translOp_maxf
    case Ominf => binaryLabel args tail Asmgen.translOp_minf
    case Onegfs => unaryLabel args tail Asmgen.translOp_negfs
    case Oabsfs => unaryLabel args tail Asmgen.translOp_absfs
    case Oaddfs => binaryLabel args tail Asmgen.translOp_addfs
    case Osubfs => binaryLabel args tail Asmgen.translOp_subfs
    case Omulfs => binaryLabel args tail Asmgen.translOp_mulfs
    case Odivfs => binaryLabel args tail Asmgen.translOp_divfs
    case Osingleoffloat => unaryLabel args tail Asmgen.translOp_singleoffloat
    case Ofloatofsingle => unaryLabel args tail Asmgen.translOp_floatofsingle
    case Ointoffloat => unaryLabel args tail Asmgen.translOp_intoffloat
    case Ofloatofint => unaryLabel args tail Asmgen.translOp_floatofint
    case Ointofsingle => unaryLabel args tail Asmgen.translOp_intofsingle
    case Osingleofint => unaryLabel args tail Asmgen.translOp_singleofint
    case Olongoffloat => unaryLabel args tail Asmgen.translOp_longoffloat
    case Ofloatoflong => unaryLabel args tail Asmgen.translOp_floatoflong
    case Olongofsingle => unaryLabel args tail Asmgen.translOp_longofsingle
    case Osingleoflong => unaryLabel args tail Asmgen.translOp_singleoflong
    case Ocast8signed => unaryLabel args tail translOpCast8signedEq
    case Ocast8unsigned => unaryLabel args tail translOpCast8unsignedEq
    case Omulhs => binaryLabel args tail translOpMulhsEq
    case Omulhu => binaryLabel args tail translOpMulhuEq
    case Odiv => binaryLabel args tail translOpDivEq
    case Odivu => binaryLabel args tail translOpDivuEq
    case Omod => binaryLabel args tail translOpModEq
    case Omodu => binaryLabel args tail translOpModuEq
    case Oshrximm => unaryLabel args tail translOpShrxEq
    case Olea => rw [translOpLeaEq]; finishLabelRes tail
    case Omakelong => rw [translOpNoMakelongEq]; exact .error _
    case Ohighlong => rw [translOpNoHighlongEq]; exact .error _
    case Omullhs => binaryLabel args tail translOpMullhsEq
    case Omullhu => binaryLabel args tail translOpMullhuEq
    case Odivl => binaryLabel args tail translOpDivlEq
    case Odivlu => binaryLabel args tail translOpDivluEq
    case Omodl => binaryLabel args tail translOpModlEq
    case Omodlu => binaryLabel args tail translOpModluEq
    case Oshrxlimm => unaryLabel args tail translOpShrxlEq
    case Oleal =>
      rw [translOpLealEq]
      apply labelResBind tail; intro am
      apply labelResBind tail; intro reg
      cases hnorm : Asmgen.normalize_addrmode_64 am with
      | mk addr extra =>
          cases extra <;> finishLabelRes tail
    case Ocmp => rw [translOpCmpEq]; finishLabelRes tail
    case Osel =>
      cases args with
      | nil => exact .error _
      | cons first rest =>
          cases rest with
          | nil => exact .error _
          | cons second rest => rw [translOpSelEq]; finishLabelRes tail
  exact labelResOk hall h

theorem transl_load_label :
    ∀ chunk addr args dst tail code,
    Asmgen.transl_load chunk addr args dst tail = .OK code →
    tail_nolabel tail code := by
  intro chunk addr args dst tail code h
  obtain ⟨am, haddr, hchunk⟩ := resBindOk h
  cases chunk with
  | Mbool | Many32 | Many64 => simp [Asmgen.transl_load, haddr, Asmgen.error] at hchunk
  | Mint8signed =>
      exact bindOneLabel (x := Asmgen.ireg_of dst)
        (mk := fun r => .Pmovsb_rm r am) (fun _ _ => rfl) hchunk
  | Mint8unsigned =>
      exact bindOneLabel (x := Asmgen.ireg_of dst)
        (mk := fun r => .Pmovzb_rm r am) (fun _ _ => rfl) hchunk
  | Mint16signed =>
      exact bindOneLabel (x := Asmgen.ireg_of dst)
        (mk := fun r => .Pmovsw_rm r am) (fun _ _ => rfl) hchunk
  | Mint16unsigned =>
      exact bindOneLabel (x := Asmgen.ireg_of dst)
        (mk := fun r => .Pmovzw_rm r am) (fun _ _ => rfl) hchunk
  | Mint32 =>
      exact bindOneLabel (x := Asmgen.ireg_of dst)
        (mk := fun r => .Pmovl_rm r am) (fun _ _ => rfl) hchunk
  | Mint64 =>
      exact bindOneLabel (x := Asmgen.ireg_of dst)
        (mk := fun r => .Pmovq_rm r am) (fun _ _ => rfl) hchunk
  | Mfloat32 =>
      exact bindOneLabel (x := Asmgen.freg_of dst)
        (mk := fun r => .Pmovss_fm r am) (fun _ _ => rfl) hchunk
  | Mfloat64 =>
      exact bindOneLabel (x := Asmgen.freg_of dst)
        (mk := fun r => .Pmovsd_fm r am) (fun _ _ => rfl) hchunk

theorem transl_store_label :
    ∀ chunk addr args src tail code,
    Asmgen.transl_store chunk addr args src tail = .OK code →
    tail_nolabel tail code := by
  intro chunk addr args src tail code h
  obtain ⟨am, haddr, hchunk⟩ := resBindOk h
  cases chunk with
  | Mbool | Mint8signed | Mint16signed | Many32 | Many64 =>
      simp [Asmgen.transl_store, haddr, Asmgen.error] at hchunk
  | Mint8unsigned =>
      obtain ⟨r, hr, hstore⟩ := resBindOk hchunk
      exact mk_storebyte_label _ _ _ _ hstore
  | Mint16unsigned =>
      exact bindOneLabel (x := Asmgen.ireg_of src)
        (mk := fun r => .Pmovw_mr am r) (fun _ _ => rfl) hchunk
  | Mint32 =>
      exact bindOneLabel (x := Asmgen.ireg_of src)
        (mk := fun r => .Pmovl_mr am r) (fun _ _ => rfl) hchunk
  | Mint64 =>
      exact bindOneLabel (x := Asmgen.ireg_of src)
        (mk := fun r => .Pmovq_mr am r) (fun _ _ => rfl) hchunk
  | Mfloat32 =>
      exact bindOneLabel (x := Asmgen.freg_of src)
        (mk := fun r => .Pmovss_mf am r) (fun _ _ => rfl) hchunk
  | Mfloat64 =>
      exact bindOneLabel (x := Asmgen.freg_of src)
        (mk := fun r => .Pmovsd_mf am r) (fun _ _ => rfl) hchunk

theorem transl_instr_label :
    ∀ (function : Mach.function) (instr : Mach.instruction) (parent : Bool) (tail code : Asm.code),
    Asmgen.transl_instr function instr parent tail = .OK code →
    match instr with
    | .Mlabel label => code = .Plabel label :: tail
    | _ => tail_nolabel tail code := by
  intro function instr parent tail code h
  cases instr with
  | Mgetstack offset ty dst => exact loadind_label _ _ _ _ _ _ h
  | Msetstack src offset ty => exact storeind_label _ _ _ _ _ _ h
  | Mgetparam offset ty dst =>
      simp only [Asmgen.transl_instr] at h
      split at h
      · exact loadind_label _ _ _ _ _ _ h
      · obtain ⟨middle, hfirst, hsecond⟩ := resBindOk' h
        exact tail_nolabel_trans _ _ _ (loadind_label _ _ _ _ _ _ hsecond) (loadind_label _ _ _ _ _ _ hfirst)
  | Mop op args result => exact transl_op_label _ _ _ _ _ h
  | Mload chunk addr args dst => exact transl_load_label _ _ _ _ _ _ h
  | Mstore chunk addr args src => exact transl_store_label _ _ _ _ _ _ h
  | Mcall signature callee =>
      apply labelResOk (result := Asmgen.transl_instr function (.Mcall signature callee) parent tail) ?_ h
      cases callee <;> simp only [Asmgen.transl_instr] <;> finishLabelRes tail
  | Mtailcall signature callee =>
      apply labelResOk (result := Asmgen.transl_instr function (.Mtailcall signature callee) parent tail) ?_ h
      cases callee <;> simp only [Asmgen.transl_instr] <;> finishLabelRes tail <;>
        exact .ok (tail_nolabel_cons _ _ _ (by trivial)
          (tail_nolabel_cons _ _ _ (by trivial) (tail_nolabel_refl tail)))
  | Mbuiltin ef args result =>
      cases h
      exact tail_nolabel_cons _ _ _ (by trivial) (tail_nolabel_refl tail)
  | Mlabel label => cases h; rfl
  | Mgoto label =>
      cases h
      exact tail_nolabel_cons _ _ _ (by trivial) (tail_nolabel_refl tail)
  | Mcond cond args label =>
      exact tail_nolabel_trans _ _ _ (transl_cond_label _ _ _ _ h)
        (mk_jcc_label (Asmgen.testcond_for_condition cond) label tail)
  | Mjumptable arg table =>
      apply labelResOk (result := Asmgen.transl_instr function (.Mjumptable arg table) parent tail) ?_ h
      simp only [Asmgen.transl_instr]
      finishLabelRes tail
  | Mreturn =>
      cases h
      change tail_nolabel tail
        ([.Pfreeframe function.fn_stacksize function.fn_retaddr_ofs function.fn_link_ofs,
          .Pret] ++ tail)
      exact labelResOk (labelResAppend _ (by
        intro emitted hemitted target
        simp at hemitted
        rcases hemitted with hemitted | hemitted
        · rw [hemitted]; rfl
        · rw [hemitted]; rfl)) rfl

theorem transl_instr_label' (label : Asm.label) {function : Mach.function}
    {instr : Mach.instruction} {parent : Bool} {tail code : Asm.code}
    (h : Asmgen.transl_instr function instr parent tail = .OK code) :
    find_label label code =
      if Mach.is_label label instr then some tail else find_label label tail := by
  cases instr <;> simp only [Mach.is_label]
  case Mlabel declared =>
    have hcode : code = .Plabel declared :: tail := transl_instr_label _ _ _ _ _ h
    subst code
    by_cases heq : label = declared <;> simp [find_label, Asm.is_label, heq]
  all_goals
    exact tail_nolabel_find_label label _ _ (transl_instr_label _ _ _ _ _ h)

theorem transl_code_label :
    ∀ (label : Asm.label) (function : Mach.function) (source : Mach.code) (parent : Bool) (target : Asm.code),
    Asmgen.transl_code function source parent = .OK target →
    match Mach.find_label label source with
    | none => find_label label target = none
    | some rest => ∃ targetRest,
        find_label label target = some targetRest ∧
        Asmgen.transl_code function rest false = .OK targetRest := by
  intro label function source parent target h
  induction source generalizing parent target with
  | nil =>
      simp only [Asmgen.transl_code] at h
      cases h
      rfl
  | cons instr rest ih =>
      simp only [Asmgen.transl_code] at h
      obtain ⟨tailCode, htail, hinstr⟩ := resBindOk' h
      simp only [Mach.find_label]
      rw [transl_instr_label' label hinstr]
      by_cases his : Mach.is_label label instr = true
      · have heq : instr = .Mlabel label := by
          simpa [his] using Mach.is_label_correct label instr
        subst instr
        simp only [Mach.is_label, beq_self_eq_true, if_true]
        have htarget : target = .Plabel label :: tailCode := transl_instr_label _ _ _ _ _ hinstr
        subst target
        refine ⟨tailCode, ?_, ?_⟩
        · simp [find_label]
        · simpa [Asmgen.it1_is_parent] using htail
      · have hisFalse : Mach.is_label label instr = false := Bool.eq_false_iff.mpr his
        simp only [hisFalse, if_false]
        exact ih _ _ htail

theorem transl_find_label :
    ∀ (label : Asm.label) (function : Mach.function) (target : Asm.function),
    Asmgen.transf_function function = .OK target →
    match Mach.find_label label function.fn_code with
    | none => find_label label target.fn_code = none
    | some rest => ∃ targetRest,
        find_label label target.fn_code = some targetRest ∧
        Asmgen.transl_code function rest false = .OK targetRest := by
  intro label function target h
  simp only [Asmgen.transf_function, Asmgen.transl_function] at h
  obtain ⟨generated, hgenerated, hfinal⟩ := resBindOk' h
  obtain ⟨body, hbody, hfunction⟩ := resBindOk' hgenerated
  cases hfunction
  split at hfinal
  · contradiction
  · cases hfinal
    simp only [Asm.function.fn_code, find_label, Asm.is_label, Bool.false_eq_true, if_false]
    apply transl_code_label label function
    simpa only [transl_code'_transl_code] using hbody

end TRANSL_LABEL

/-- A valid branch in a piece of Mach code translates to a valid ``go to''
  transition in the generated PPC code. -/
theorem find_label_goto_label {«ge» : Mach.genv} :
    ∀ (function : Mach.function) (targetFunction : Asm.function) (label : Asm.label) (regs : Asm.regset) (mem : Mem.mem) (sourceCode : Mach.code) (block : Values.block) (offset : Ptrofs),
    Genv.find_funct_ptr «ge» block = some (.Internal function) →
    Asmgen.transf_function function = .OK targetFunction →
    regs .PC = .Vptr block offset →
    Mach.find_label label function.fn_code = some sourceCode →
    ∃ targetCode finalRegs,
      Asm.goto_label targetFunction label regs mem = .Next finalRegs mem ∧
      transl_code_at_pc «ge» (finalRegs .PC) block function sourceCode false
        targetFunction targetCode ∧
      ∀ reg, reg ≠ .PC → finalRegs reg = regs reg := by
  intro function targetFunction label regs mem sourceCode block offset hfindFunction hfunction hpc hfindLabel
  have htranslated := transl_find_label label _ _ hfunction
  rw [hfindLabel] at htranslated
  obtain ⟨targetCode, hfindTarget, htransTarget⟩ := htranslated
  obtain ⟨position, hposition, htail, _, hle⟩ := label_pos_code_tail label _ 0 _ hfindTarget
  rw [Int.sub_zero] at htail
  have hnonneg : 0 ≤ position := code_tail_pos _ _ _ htail
  have hmax := transf_function_no_overflow _ _ hfunction
  have hbound : position ≤ Ptrofs.max_unsigned := by omega
  have hunsigned : Ptrofs.unsigned (Ptrofs.repr position) = position := by
    have hmaxConst : Ptrofs.max_unsigned = 18446744073709551615 := by decide
    rw [hmaxConst] at hbound
    simp only [Ptrofs.unsigned, Ptrofs.repr, Wrd.unsigned, Wrd.repr,
      BitVec.toNat_ofInt]
    have hlt : position < (18446744073709551616 : Int) := by omega
    have hmod : position % (18446744073709551616 : Int) = position :=
      Int.emod_eq_of_lt hnonneg hlt
    have hpow : ((↑((2 : Nat) ^ 64) : Int)) = 18446744073709551616 := by decide
    rw [hpow, hmod]
    exact Int.toNat_of_nonneg hnonneg
  let finalRegs := Asm.Regset.set .PC (.Vptr block (Ptrofs.repr position)) regs
  refine ⟨targetCode, finalRegs, ?_, ?_, ?_⟩
  · simp [Asm.goto_label, hposition, hpc, finalRegs]
  · have hpc' : finalRegs .PC = .Vptr block (Ptrofs.repr position) := by
      simp [finalRegs]
    rw [hpc']
    apply transl_code_at_pc_intro hfindFunction hfunction htransTarget
    simpa [hunsigned] using htail
  · intro reg hreg
    exact Asm.Regset.getSetOther hreg _ regs

/-! Existence of return addresses -/

-- Lean: the hypotheses of `Asmgenproof0.return_address_exists`.
private theorem translInstrIsTail (function : Mach.function)
    (instr : Mach.instruction) (parent : Bool) (tail code : Asm.code)
    (h : Asmgen.transl_instr function instr parent tail = .OK code) :
    is_tail tail code := by
  have hlabel := transl_instr_label _ _ _ _ _ h
  cases instr <;> try exact hlabel.1
  case Mlabel label =>
    rw [hlabel]
    exact is_tail_cons _ _ _ (is_tail_refl tail)

private theorem transfFunctionBody {function : Mach.function} {target : Asm.function}
    (h : Asmgen.transf_function function = .OK target) :
    ∃ body,
      Asmgen.transl_code function function.fn_code true = .OK body ∧
      target.fn_code =
        .Pallocframe function.fn_stacksize function.fn_retaddr_ofs function.fn_link_ofs :: body := by
  simp only [Asmgen.transf_function, Asmgen.transl_function] at h
  obtain ⟨generated, hgenerated, hfinal⟩ := resBindOk' h
  obtain ⟨body, hbody, hfunction⟩ := resBindOk' hgenerated
  cases hfunction
  split at hfinal
  · contradiction
  · cases hfinal
    exact ⟨body, by simpa only [transl_code'_transl_code] using hbody, rfl⟩

theorem return_address_exists :
    ∀ (f : Mach.function) (sg : AST.signature) (ros : Sum Machregs.mreg AST.ident) (c : Mach.code),
    is_tail (.Mcall sg ros :: c) f.fn_code →
    ∃ ra, return_address_offset f c ra := by
  intro f sg ros c h
  refine Asmgenproof0.return_address_exists translInstrIsTail ?_
    (fun _ _ h => transf_function_no_overflow _ _ h) _ _ _ _ h
  intro f tf htf
  obtain ⟨body, hbody, hcode⟩ := transfFunctionBody htf
  exact ⟨body, true, hbody, by rw [hcode]; exact is_tail_cons _ _ _ (is_tail_refl _)⟩

/-! # Proof of semantic preservation -/

/-! Semantic preservation is proved using simulation diagrams
  of the following form.
<<
           st1 --------------- st2
            |                   |
           t|                  *|t
            |                   |
            v                   v
           st1'--------------- st2'
>>
  The invariant is the `match_states` predicate below, which includes:
- The PPC code pointed by the PC register is the translation of
  the current Mach code sequence.
- Mach register values and PPC register values agree. -/

-- Lean: `match_states` takes the source program explicitly (Rocq: the section variable `prog`,
-- through `ge`).
inductive match_states (p : Mach.program) : Mach.state → Asm.state → Prop where
  | match_states_intro {s fb sp c ep ms m m' rs f tf tc}
      (STACKS : match_stack (Genv.globalenv p) s)
      (FIND : Genv.find_funct_ptr (Genv.globalenv p) fb = some (.Internal f))
      (MEXT : Mem.extends m m')
      (AT : transl_code_at_pc (Genv.globalenv p) (rs .PC) fb f c ep tf tc)
      (AG : agree ms sp rs)
      (AXP : ep = true → rs .RAX = Mach.parent_sp s) :
      match_states p (.State s fb sp c ms m)
                     (.State rs m')
  | match_states_call {s fb ms m m' rs}
      (STACKS : match_stack (Genv.globalenv p) s)
      (MEXT : Mem.extends m m')
      (AG : agree ms (Mach.parent_sp s) rs)
      (ATPC : rs .PC = .Vptr fb Ptrofs.zero)
      (ATLR : rs .RA = Mach.parent_ra s) :
      match_states p (.Callstate s fb ms m)
                     (.State rs m')
  | match_states_return {s ms m m' rs}
      (STACKS : match_stack (Genv.globalenv p) s)
      (MEXT : Mem.extends m m')
      (AG : agree ms (Mach.parent_sp s) rs)
      (ATPC : rs .PC = Mach.parent_ra s) :
      match_states p (.Returnstate s ms m)
                     (.State rs m')

-- Lean: inversion of the translation of a cons (Rocq's `monadInv`), and the port's form of
-- `exec_straight_steps` (its last hypothesis for the given code only).
private theorem translCodeConsInv {function : Mach.function} {instr : Mach.instruction}
    {code : Mach.code} {parent : Bool} {targetCode : Asm.code}
    (h : Asmgen.transl_code function (instr :: code) parent = .OK targetCode) :
    ∃ tailCode,
      Asmgen.transl_code function code (Asmgen.it1_is_parent parent instr) = .OK tailCode ∧
      Asmgen.transl_instr function instr parent tailCode = .OK targetCode := by
  simp only [Asmgen.transl_code] at h
  cases htail : Asmgen.transl_code function code (Asmgen.it1_is_parent parent instr) with
  | Error message => rw [htail] at h; contradiction
  | OK tailCode =>
      rw [htail] at h
      exact ⟨tailCode, rfl, h⟩

include TRANSF in
/-- Control-flow wrapper used by all Mach instructions translated to a
straight-line x86 instruction sequence. -/
private theorem matchAfterStraight {stack : List Mach.stackframe} {block : Values.block} {sp : Values.val}
    {instr : Mach.instruction} {code : Mach.code} {parent : Bool}
    {regs nextRegs : Mach.regset} {sourceMem targetMem nextSourceMem nextTargetMem : Mem.mem}
    {targetRegs : Asm.regset} {function : Mach.function} {target : Asm.function}
    {targetCode : Asm.code}
    (hstack : match_stack ge stack)
    (hfind : Genv.find_funct_ptr ge block = some (.Internal function))
    (hext : Mem.extends nextSourceMem nextTargetMem)
    (hat : transl_code_at_pc ge (targetRegs .PC) block function
      (instr :: code) parent target targetCode)
    (hbody : ∀ {tailCode},
      Asmgen.transl_instr function instr parent tailCode = .OK targetCode →
      ∃ finalRegs,
        exec_straight tge target targetCode targetRegs targetMem
          tailCode finalRegs nextTargetMem ∧
        agree nextRegs sp finalRegs ∧
        (Asmgen.it1_is_parent parent instr = true →
          finalRegs .RAX = Mach.parent_sp stack)) :
    ∃ targetState,
      Smallstep.plus (Asm.step S) tge
        (.State targetRegs targetMem) [] targetState ∧
      match_states prog
        (.State stack block sp code nextRegs nextSourceMem) targetState := by
  obtain ⟨offset, hpc, hfind', hfunction, hcode, htailAt⟩ :=
    translCodeAtPcInv hat
  obtain ⟨tailCode, htail, hinstr⟩ := translCodeConsInv hcode
  obtain ⟨finalRegs, hstraight, hagree, hparent⟩ := hbody hinstr
  refine ⟨.State finalRegs nextTargetMem,
    exec_straight_exec TRANSF _ _ _ _ _ _ _ _ _ _ _ hat hstraight, ?_⟩
  exact .match_states_intro hstack hfind hext
    (exec_straight_at _ _ _ _ _ _ _ _ _ _ _ _ _ hat htail hstraight) hagree hparent

include TRANSF in
theorem exec_straight_steps :
    ∀ s fb f rs1 i c ep tf tc m1' m2 m2' sp ms2,
    match_stack ge s →
    Mem.extends m2 m2' →
    Genv.find_funct_ptr ge fb = some (.Internal f) →
    transl_code_at_pc ge (rs1 .PC) fb f (i :: c) ep tf tc →
    (∀ k c, Asmgen.transl_instr f i ep k = .OK c →
      ∃ rs2, exec_straight tge tf c rs1 m1' k rs2 m2' ∧ agree ms2 sp rs2 ∧
        (Asmgen.it1_is_parent ep i = true → rs2 .RAX = Mach.parent_sp s)) →
    ∃ st', Smallstep.plus (Asm.step S) tge (.State rs1 m1') Events.E0 st' ∧
      match_states prog (.State s fb sp c ms2 m2) st' := fun s fb f rs1 i c ep tf tc m1' m2 m2' sp ms2 hs hm hf hat hstep =>
  matchAfterStraight TRANSF (regs := ms2) (sourceMem := m2) hs hf hm hat (fun h => hstep _ _ h)

include TRANSF in
theorem exec_straight_steps_goto :
    ∀ s fb f rs1 i c ep tf tc m1' m2 m2' sp ms2 lbl c',
    match_stack ge s →
    Mem.extends m2 m2' →
    Genv.find_funct_ptr ge fb = some (.Internal f) →
    Mach.find_label lbl f.fn_code = some c' →
    transl_code_at_pc ge (rs1 .PC) fb f (i :: c) ep tf tc →
    Asmgen.it1_is_parent ep i = false →
    (∀ k c, Asmgen.transl_instr f i ep k = .OK c →
      ∃ jmp, ∃ k', ∃ rs2, exec_straight tge tf c rs1 m1' (jmp :: k') rs2 m2' ∧
        agree ms2 sp rs2 ∧ Asm.exec_instr tge tf jmp rs2 m2' = Asm.goto_label tf lbl rs2 m2') →
    ∃ st', Smallstep.plus (Asm.step S) tge (.State rs1 m1') Events.E0 st' ∧
      match_states prog (.State s fb sp c' ms2 m2) st' := by
  intro s fb f rs1 i c ep tf tc m1' m2 m2' sp ms2 lbl c' hs hm hf hlbl hat hep hstep
  obtain ⟨ofs, hpc, hfind, htf, hcode, htail⟩ := translCodeAtPcInv hat
  obtain ⟨tc1, htc1, hinstr⟩ := translCodeConsInv hcode
  obtain ⟨jmp, k', rs2, A, B, C⟩ := hstep _ _ hinstr
  have FN := functions_transl TRANSF _ _ _ hfind htf
  have NOOV := transf_function_no_overflow _ _ htf
  obtain ⟨ofs', PC2, CT2⟩ := exec_straight_steps_2 _ _ _ _ _ _ A NOOV _ _ hpc FN htail
  obtain ⟨tc', rs3, GOTO, AT', OTH⟩ := find_label_goto_label _ _ _ _ _ _ _ _ hfind htf PC2 hlbl
  refine ⟨.State rs3 m2', ?_, ?_⟩
  · have hjmp : Asm.step S tge (.State rs2 m2') Events.E0 (.State rs3 m2') :=
      .exec_step_internal _ _ tf jmp rs2 rs3 m2' m2' PC2 FN (find_instr_tail _ _ _ _ CT2) (C.trans GOTO)
    exact Smallstep.plus_trans _ _ _ _ _ _ _ (exec_straight_steps_1 _ _ _ _ _ _ A NOOV _ _ hpc FN htail) (Smallstep.plus_one _ _ _ _ hjmp) rfl
  · refine match_states.match_states_intro hs hf hm AT' ?_ ?_
    · exact agree_exten _ _ _ _ B (fun r hr => OTH r (data_diff _ _ hr rfl))
    · intro h; simp at h

/-- We need to show that, in the simulation diagram, we cannot
  take infinitely many Mach transitions that correspond to zero
  transitions on the PPC side.  Actually, all Mach transitions
  correspond to at least one Asm transition, except the
  transition from `Mach.Returnstate` to `Mach.State`.
  So, the following integer measure will suffice to rule out
  the unwanted behaviour. -/
def measure : Mach.state → Nat
  | .State .. => 0
  | .Callstate .. => 0
  | .Returnstate .. => 1

/-! This is the simulation diagram.  We prove it by case analysis on the Mach transition. -/

-- Lean: the cases of `step_simulation`, one lemma per Mach instruction (Rocq: one case analysis).
-- Lean: a defined value is only less defined than itself.
private theorem lessdefEqOfDefined {value target : Values.val}
    (hdefined : value ≠ .Vundef) (h : Values.Val.lessdef value target) :
    target = value := by
  cases h with
  | lessdef_refl => rfl
  | lessdef_undef => exact (hdefined rfl).elim

private theorem raxNePregOfOfNeAx {dst : Machregs.mreg} (h : (dst != .AX) = true) :
    Asm.preg.RAX ≠ Asm.preg_of dst := by
  have hne : dst ≠ .AX := by
    intro heq
    subst dst
    change false = true at h
    contradiction
  intro hp
  have hp' : Asm.preg_of .AX = Asm.preg_of dst := by simpa [Asm.preg_of] using hp
  exact hne (preg_of_injective _ _ hp').symm

private theorem agreeSetUndefMreg {source : Mach.regset} {sp : Values.val}
    {target next : Asm.regset} {destroyed : List Machregs.mreg} {res : Machregs.mreg}
    {value targetValue : Values.val}
    (hagree : agree source sp target)
    (hvalue : Values.Val.lessdef value targetValue)
    (hresult : next (Asm.preg_of res) = targetValue)
    (hpreserve : ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
      preg_notin r destroyed → next r = target r) :
    agree (Mach.Regmap.set res value (Mach.undef_regs destroyed source)) sp next := by
  refine ⟨?_, hagree.agree_sp_def, ?_⟩
  · rw [hpreserve .RSP rfl (preg_of_not_SP res).symm]
    · exact hagree.agree_sp
    · exact (preg_notin_charact _ _).mpr fun mr _ => (preg_of_not_SP mr).symm
  · intro reg
    by_cases heq : reg = res
    · subst reg
      simp only [Mach.Regmap.gss, hresult]
      exact hvalue
    · rw [Mach.Regset.getSetOther heq]
      by_cases hmem : reg ∈ destroyed
      · rw [Mach.undef_regs_same reg destroyed source hmem]
        exact .lessdef_undef _
      · rw [Mach.undef_regs_other reg destroyed source hmem,
          hpreserve (Asm.preg_of reg) (preg_of_data reg)
            (fun hp => heq (preg_of_injective _ _ hp))
            ((preg_notin_charact _ _).mpr fun mr hmr hp =>
              hmem (preg_of_injective _ _ hp ▸ hmr))]
        exact hagree.agree_mregs reg

include TRANSF in
private theorem stepLabel {stack block sp label code regs mem target}
    (hmatch : match_states prog
      (.State stack block sp (.Mlabel label :: code) regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.State stack block sp code regs mem) target' := by
  cases target with
  | State targetRegs targetMem =>
  cases hmatch with
  | match_states_intro hstack hfind hext hat hagree hparent =>
      apply matchAfterStraight (regs := regs) (nextRegs := regs)
        (sourceMem := mem) (nextSourceMem := mem)
        (nextTargetMem := targetMem) TRANSF hstack hfind hext hat
      intro tailCode htrans
      simp only [Asmgen.transl_instr] at htrans
      cases htrans
      refine ⟨Asm.nextinstr targetRegs, exec_straight_one (by rfl) (nextinstr_pc _),
        agree_nextinstr _ _ _ hagree, ?_⟩
      simp [Asmgen.it1_is_parent]

include TRANSF in
private theorem stepGetstack {stack block sp ofs ty dst code regs mem value target}
    (hload : Mach.load_stack mem sp ty ofs = some value)
    (hmatch : match_states prog
      (.State stack block sp (.Mgetstack ofs ty dst :: code) regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog
        (.State stack block sp code (Mach.Regmap.set dst value regs) mem)
        target' := by
  cases target with
  | State targetRegs targetMem =>
  cases hmatch with
  | match_states_intro hstack hfind hext hat hagree hparent =>
      unfold Mach.load_stack at hload
      obtain ⟨targetValue, htargetLoad, hvalue⟩ := Mem.loadv_extends _ _ _ _ _ _ hext hload
        (by rw [sp_val _ _ _ hagree]; exact .lessdef_refl _)
      apply matchAfterStraight (regs := regs)
        (nextRegs := Mach.Regmap.set dst value regs)
        (sourceMem := mem) (nextSourceMem := mem)
        (nextTargetMem := targetMem) TRANSF hstack hfind hext hat
      intro tailCode htrans
      simp only [Asmgen.transl_instr] at htrans
      obtain ⟨finalRegs, hstraight, hresult, hpreserve⟩ :=
        loadind_correct tge _ _ _ _ _ _ _ _ _ _ htrans htargetLoad
      refine ⟨finalRegs, hstraight,
        agreeSetUndefMreg (destroyed := []) hagree hvalue hresult
          (by intro r hd hne _; exact hpreserve r hd hne), ?_⟩
      simp [Asmgen.it1_is_parent]

include TRANSF in
private theorem stepSetstack {stack block sp src ofs ty code regs mem nextMem target}
    (hstore : Mach.store_stack mem sp ty ofs (regs src) = some nextMem)
    (hmatch : match_states prog
      (.State stack block sp (.Msetstack src ofs ty :: code) regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.State stack block sp code
        (Mach.undef_regs (Machregs.destroyed_by_setstack ty) regs) nextMem) target' := by
  cases target with
  | State targetRegs targetMem =>
  cases hmatch with
  | match_states_intro hstack hfind hext hat hagree hparent =>
      unfold Mach.store_stack at hstore
      obtain ⟨nextTargetMem, htargetStore, hext'⟩ :=
        Mem.storev_extends _ _ _ _ _ _ _ _ hext hstore
          (by rw [sp_val _ _ _ hagree]; exact .lessdef_refl _)
          (preg_val _ _ _ src hagree)
      apply matchAfterStraight (regs := regs)
        (nextRegs := Mach.undef_regs (Machregs.destroyed_by_setstack ty) regs)
        (sourceMem := mem) (nextSourceMem := nextMem)
        (nextTargetMem := nextTargetMem) TRANSF hstack hfind hext' hat
      intro tailCode htrans
      simp only [Asmgen.transl_instr] at htrans
      obtain ⟨finalRegs, hstraight, hpreserve⟩ :=
        storeind_correct tge _ _ _ _ _ _ _ _ _ _ htrans htargetStore
      refine ⟨finalRegs, hstraight,
        agree_undef_regs _ _ _ _ _ hagree (by
          intro r hd hn
          exact hpreserve r hd hn), ?_⟩
      intro hparentNow
      rw [hpreserve .RAX rfl]
      · exact hparent hparentNow
      · cases ty <;> simp [Machregs.destroyed_by_setstack, preg_notin, Asm.preg_of]

include TRANSF in
private theorem stepGetparam {stack block function sp ofs ty dst code regs mem value target}
    (hfindSource : Genv.find_funct_ptr ge block =
      some (.Internal function))
    (hlink : Mach.load_stack mem sp .Tptr function.fn_link_ofs =
      some (Mach.parent_sp stack))
    (hload : Mach.load_stack mem (Mach.parent_sp stack) ty ofs = some value)
    (hmatch : match_states prog
      (.State stack block sp (.Mgetparam ofs ty dst :: code) regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.State stack block sp code
        (Mach.Regmap.set dst value
          (Mach.Regmap.set Machregs.temp_for_parent_frame .Vundef regs)) mem) target' := by
  cases target with
  | State targetRegs targetMem =>
  cases hmatch with
  | match_states_intro hstack hfind hext hat hagree hparent =>
      rename_i parent matchedFunction targetFunction targetCode
      rw [hfindSource] at hfind
      cases hfind
      unfold Mach.load_stack at hlink hload
      obtain ⟨targetParent, htargetLink, hparentValue⟩ :=
        Mem.loadv_extends _ _ _ _ _ _ hext hlink (by rw [sp_val _ _ _ hagree]; exact .lessdef_refl _)
      have htargetParent : targetParent = Mach.parent_sp stack :=
        lessdef_parent_sp _ _ hstack hparentValue
      subst targetParent
      obtain ⟨targetValue, htargetLoad, hvalue⟩ :=
        Mem.loadv_extends _ _ _ _ _ _ hext hload (.lessdef_refl _)
      apply matchAfterStraight (regs := regs)
        (nextRegs := Mach.Regmap.set dst value
          (Mach.Regmap.set Machregs.temp_for_parent_frame .Vundef regs))
        (sourceMem := mem) (nextSourceMem := mem)
        (nextTargetMem := targetMem) TRANSF hstack hfindSource hext hat
      intro tailCode htrans
      simp only [Asmgen.transl_instr] at htrans
      cases parent with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at htrans
          cases hinner : Asmgen.loadind .RAX ofs ty dst tailCode with
          | Error message => rw [hinner] at htrans; contradiction
          | OK innerCode =>
          rw [hinner] at htrans
          change Asmgen.loadind .RSP function.fn_link_ofs .Tptr .AX innerCode =
            .OK targetCode at htrans
          obtain ⟨regsOne, hstraightOne, hrax, hpreserveOne⟩ :=
            loadind_correct tge targetFunction _ _ _ _ _ _ _ _ _ htrans htargetLink
          have hloadOne : Mem.loadv (AST.chunk_of_type ty) targetMem
              (Values.Val.offset_ptr (regsOne .RAX) ofs) = some targetValue := by
            have hrax' : regsOne .RAX = Mach.parent_sp stack := by
              simpa [Asm.preg_of] using hrax
            rw [hrax']
            exact htargetLoad
          obtain ⟨finalRegs, hstraightTwo, hresult, hpreserveTwo⟩ :=
            loadind_correct tge targetFunction _ _ _ _ _ _ _ _ _ hinner hloadOne
          refine ⟨finalRegs, exec_straight_trans _ _ _ _ _ _ _ _ _ hstraightOne hstraightTwo,
            agreeSetUndefMreg (destroyed := [Machregs.temp_for_parent_frame]) hagree
              hvalue hresult ?_, ?_⟩
          · intro r hd hdst hnot
            rw [hpreserveTwo r hd hdst, hpreserveOne r hd]
            simpa [preg_notin, Machregs.temp_for_parent_frame] using hnot
          · intro hnewParent
            have hdst := raxNePregOfOfNeAx hnewParent
            rw [hpreserveTwo .RAX rfl hdst]
            simpa [Asm.preg_of] using hrax
      | true =>
          simp only [↓reduceIte] at htrans
          have hrax : targetRegs .RAX = Mach.parent_sp stack := hparent rfl
          have hloadAtRax : Mem.loadv (AST.chunk_of_type ty) targetMem
              (Values.Val.offset_ptr (targetRegs .RAX) ofs) = some targetValue := by
            rw [hrax]
            exact htargetLoad
          obtain ⟨finalRegs, hstraight, hresult, hpreserve⟩ :=
            loadind_correct tge targetFunction _ _ _ _ _ _ _ _ _ htrans hloadAtRax
          refine ⟨finalRegs, hstraight,
            agreeSetUndefMreg (destroyed := [Machregs.temp_for_parent_frame]) hagree
              hvalue hresult ?_, ?_⟩
          · intro r hd hdst hnot
            exact hpreserve r hd hdst
          · intro hnewParent
            have hdst := raxNePregOfOfNeAx hnewParent
            rw [hpreserve .RAX rfl hdst, hrax]

include TRANSF in
private theorem stepLoad {stack block sp chunk addr args dst code regs mem address value target}
    (heval : Op.eval_addressing ge sp addr
      (Mach.reglist regs args) = some address)
    (hload : Mem.loadv chunk mem address = some value)
    (hmatch : match_states prog
      (.State stack block sp (.Mload chunk addr args dst :: code) regs mem)
      target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.State stack block sp code
        (Mach.Regmap.set dst value
          (Mach.undef_regs (Machregs.destroyed_by_load chunk addr) regs)) mem) target' := by
  cases target with
  | State targetRegs targetMem =>
  cases hmatch with
  | match_states_intro hstack hfind hext hat hagree hparent =>
      have heval' : Op.eval_addressing tge sp addr
          (Mach.reglist regs args) = some address := by
        rw [Op.eval_addressing_preserved (symbols_preserved TRANSF)]
        exact heval
      obtain ⟨targetAddress, htargetAddress, haddress⟩ :=
        Op.eval_addressing_lessdef _ _ _ _ _ _ (preg_vals _ _ _ hagree args) heval'
      rw [sp_val _ _ _ hagree] at htargetAddress
      obtain ⟨targetValue, htargetLoad, hvalue⟩ :=
        Mem.loadv_extends _ _ _ _ _ _ hext hload haddress
      apply matchAfterStraight (regs := regs)
        (nextRegs := Mach.Regmap.set dst value
          (Mach.undef_regs (Machregs.destroyed_by_load chunk addr) regs))
        (sourceMem := mem) (nextSourceMem := mem)
        (nextTargetMem := targetMem) TRANSF hstack hfind hext hat
      intro tailCode htrans
      simp only [Asmgen.transl_instr] at htrans
      obtain ⟨finalRegs, hstraight, hresult, hpreserve⟩ :=
        transl_load_correct tge _ _ _ _ _ _ _ _ _ _ _ htrans htargetAddress htargetLoad
      refine ⟨finalRegs, hstraight,
        agreeSetUndefMreg hagree hvalue hresult
          (by intro r hd hne _; exact hpreserve r hd hne), ?_⟩
      simp [Asmgen.it1_is_parent]

include TRANSF in
private theorem stepStore {stack block sp chunk addr args src code regs mem nextMem address target}
    (heval : Op.eval_addressing ge sp addr
      (Mach.reglist regs args) = some address)
    (hstore : Mem.storev chunk mem address (regs src) = some nextMem)
    (hmatch : match_states prog
      (.State stack block sp (.Mstore chunk addr args src :: code) regs mem)
      target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.State stack block sp code
        (Mach.undef_regs (Machregs.destroyed_by_store chunk addr) regs) nextMem) target' := by
  cases target with
  | State targetRegs targetMem =>
  cases hmatch with
  | match_states_intro hstack hfind hext hat hagree hparent =>
      have heval' : Op.eval_addressing tge sp addr
          (Mach.reglist regs args) = some address := by
        rw [Op.eval_addressing_preserved (symbols_preserved TRANSF)]
        exact heval
      obtain ⟨targetAddress, htargetAddress, haddress⟩ :=
        Op.eval_addressing_lessdef _ _ _ _ _ _ (preg_vals _ _ _ hagree args) heval'
      rw [sp_val _ _ _ hagree] at htargetAddress
      obtain ⟨nextTargetMem, htargetStore, hext'⟩ :=
        Mem.storev_extends _ _ _ _ _ _ _ _ hext hstore haddress (preg_val _ _ _ src hagree)
      apply matchAfterStraight (regs := regs)
        (nextRegs := Mach.undef_regs (Machregs.destroyed_by_store chunk addr) regs)
        (sourceMem := mem) (nextSourceMem := nextMem)
        (nextTargetMem := nextTargetMem) TRANSF hstack hfind hext' hat
      intro tailCode htrans
      simp only [Asmgen.transl_instr] at htrans
      obtain ⟨finalRegs, hstraight, hpreserve⟩ :=
        transl_store_correct tge _ _ _ _ _ _ _ _ _ _ _ htrans htargetAddress htargetStore
      refine ⟨finalRegs, hstraight,
        agree_undef_regs _ _ _ _ _ hagree (by
          intro r hd hn
          exact hpreserve r hd hn), ?_⟩
      simp [Asmgen.it1_is_parent]

include TRANSF in
private theorem stepOp {stack block sp op args res code regs mem value target}
    (heval : Op.eval_operation ge sp op
      (Mach.reglist regs args) mem = some value)
    (hmatch : match_states prog
      (.State stack block sp (.Mop op args res :: code) regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.State stack block sp code
        (Mach.Regmap.set res value
          (Mach.undef_regs (Machregs.destroyed_by_op op) regs)) mem) target' := by
  cases target with
  | State targetRegs targetMem =>
  cases hmatch with
  | match_states_intro hstack hfind hext hat hagree hparent =>
      have heval' : Op.eval_operation tge sp op
          (Mach.reglist regs args) mem = some value := by
        rw [Op.eval_operation_preserved (symbols_preserved TRANSF)]
        exact heval
      obtain ⟨targetValue, htargetEval, hvalue⟩ :=
        Op.eval_operation_lessdef _ _ _ _ _ _ _ _ (preg_vals _ _ _ hagree args) hext heval'
      rw [sp_val _ _ _ hagree] at htargetEval
      apply matchAfterStraight (regs := regs)
        (nextRegs := Mach.Regmap.set res value
          (Mach.undef_regs (Machregs.destroyed_by_op op) regs))
        (sourceMem := mem) (nextSourceMem := mem)
        (nextTargetMem := targetMem) TRANSF hstack hfind hext hat
      intro tailCode htrans
      simp only [Asmgen.transl_instr] at htrans
      obtain ⟨finalRegs, hstraight, hresult, hpreserve⟩ :=
        transl_op_correct tge _ _ _ _ _ _ _ _ _ htrans htargetEval
      refine ⟨finalRegs, hstraight,
        agreeSetUndefMreg hagree (Values.Val.lessdef_trans _ _ _ hvalue hresult) rfl hpreserve, ?_⟩
      simp [Asmgen.it1_is_parent]

include TRANSF in
private theorem stepCall {stack block sp sig callee code regs mem current calleeBlock ra target}
    (hcallee : Mach.find_function_ptr ge callee regs =
      some calleeBlock)
    (hfindSource : Genv.find_funct_ptr ge block =
      some (.Internal current))
    (hreturn : return_address_offset current code ra)
    (hmatch : match_states prog
      (.State stack block sp (.Mcall sig callee :: code) regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.Callstate
        (⟨block, sp, .Vptr block ra, code⟩ :: stack) calleeBlock regs mem)
        target' := by
  cases target with
  | State targetRegs targetMem =>
  cases hmatch with
  | match_states_intro hstack hfind hext hat hagree hparent =>
      rw [hfindSource] at hfind
      cases hfind
      rename_i parent targetFunction targetCode
      obtain ⟨offset, hpc, hfind, hfunction, hcode, htail⟩ :=
        translCodeAtPcInv hat
      obtain ⟨tailCode, htailTrans, hinstr⟩ := translCodeConsInv hcode
      have htailTransFalse : Asmgen.transl_code current code false = .OK tailCode := by
        simpa [Asmgen.it1_is_parent] using htailTrans
      cases callee with
      | inl reg =>
          simp only [Asmgen.transl_instr] at hinstr
          cases hreg : Asmgen.ireg_of reg with
          | Error message => rw [hreg] at hinstr; contradiction
          | OK ireg =>
              rw [hreg] at hinstr
              cases hinstr
              have hsourceCallee : regs reg = .Vptr calleeBlock Ptrofs.zero := by
                unfold Mach.find_function_ptr at hcallee
                cases hvalue : regs reg <;> simp [hvalue, Ptrofs.eq, Wrd.eq] at hcallee
                rename_i foundBlock foundOffset
                rcases hcallee with ⟨hoffset, hblock⟩
                subst foundBlock
                subst foundOffset
                rfl
              have htargetCallee : targetRegs (.IR ireg) =
                  .Vptr calleeBlock Ptrofs.zero := by
                have hv := preg_val _ _ _ reg hagree
                rw [hsourceCallee, ireg_of_eq _ _ hreg] at hv
                exact lessdefEqOfDefined (by simp) hv
              have htailCode : code_tail
                  (Ptrofs.unsigned (Ptrofs.add offset Ptrofs.one))
                  targetFunction.fn_code tailCode :=
                code_tail_next_int _ _ _ _ (transf_function_no_overflow _ _ hfunction) htail
              have hatTail : transl_code_at_pc ge
                  (.Vptr block (Ptrofs.add offset Ptrofs.one)) block current code
                  false targetFunction tailCode :=
                transl_code_at_pc_intro hfindSource hfunction htailTransFalse htailCode
              have hra : ra = Ptrofs.add offset Ptrofs.one :=
                return_address_offset_correct _ _ _ _ _ _ _ _ _ hatTail hreturn
              subst ra
              let finalRegs := Asm.Regset.set .PC (targetRegs (.IR ireg))
                (Asm.Regset.set .RA (Values.Val.offset_ptr (targetRegs .PC) Ptrofs.one)
                  targetRegs)
              have hstep : Asm.step S tge
                  (.State targetRegs targetMem) [] (.State finalRegs targetMem) := by
                apply Asm.step.exec_step_internal block offset targetFunction
                  (.Pcall_r ireg sig) targetRegs finalRegs targetMem targetMem
                · exact hpc
                · exact functions_transl TRANSF _ _ _ hfindSource hfunction
                · exact find_instr_tail _ _ _ _ htail
                · simp [finalRegs, Asm.exec_instr, htargetCallee]
              refine ⟨.State finalRegs targetMem, Smallstep.plus_one _ _ _ _ hstep,
                .match_states_call (match_stack_cons hfindSource hatTail hagree.agree_sp_def hstack)
                  hext ?_ ?_ ?_⟩
              · exact agree_set_other _ _ _ _ _ (agree_set_other _ _ _ _ _ hagree rfl) rfl
              · simp [finalRegs, htargetCallee]
              · simp [finalRegs, hpc, Mach.parent_ra, Values.Val.offset_ptr]
      | inr symbol =>
          simp only [Asmgen.transl_instr] at hinstr
          cases hinstr
          have htailCode : code_tail
              (Ptrofs.unsigned (Ptrofs.add offset Ptrofs.one))
              targetFunction.fn_code tailCode :=
            code_tail_next_int _ _ _ _ (transf_function_no_overflow _ _ hfunction) htail
          have hatTail : transl_code_at_pc ge
              (.Vptr block (Ptrofs.add offset Ptrofs.one)) block current code
              false targetFunction tailCode :=
            transl_code_at_pc_intro hfindSource hfunction htailTransFalse htailCode
          have hra : ra = Ptrofs.add offset Ptrofs.one :=
            return_address_offset_correct _ _ _ _ _ _ _ _ _ hatTail hreturn
          subst ra
          have hsymbol : Genv.find_symbol ge symbol =
              some calleeBlock := by simpa [Mach.find_function_ptr] using hcallee
          let finalRegs := Asm.Regset.set .PC
            (Genv.symbol_address tge symbol Ptrofs.zero)
            (Asm.Regset.set .RA (Values.Val.offset_ptr (targetRegs .PC) Ptrofs.one)
              targetRegs)
          have hstep : Asm.step S tge
              (.State targetRegs targetMem) [] (.State finalRegs targetMem) := by
            apply Asm.step.exec_step_internal block offset targetFunction
              (.Pcall_s symbol sig) targetRegs finalRegs targetMem targetMem
            · exact hpc
            · exact functions_transl TRANSF _ _ _ hfindSource hfunction
            · exact find_instr_tail _ _ _ _ htail
            · rfl
          refine ⟨.State finalRegs targetMem, Smallstep.plus_one _ _ _ _ hstep,
            .match_states_call (match_stack_cons hfindSource hatTail hagree.agree_sp_def hstack)
              hext ?_ ?_ ?_⟩
          · exact agree_set_other _ _ _ _ _ (agree_set_other _ _ _ _ _ hagree rfl) rfl
          · simp [finalRegs, Genv.symbol_address, symbols_preserved TRANSF,
              hsymbol]
          · simp [finalRegs, hpc, Mach.parent_ra, Values.Val.offset_ptr]

include TRANSF in
private theorem stepTailcall {stack fb stk soff sig callee code regs mem current calleeBlock nextMem target}
    (hcallee : Mach.find_function_ptr ge callee regs =
      some calleeBlock)
    (hfindSource : Genv.find_funct_ptr ge fb =
      some (.Internal current))
    (hlink : Mach.load_stack mem (.Vptr stk soff) .Tptr current.fn_link_ofs =
      some (Mach.parent_sp stack))
    (hreturnAddress : Mach.load_stack mem (.Vptr stk soff) .Tptr
      current.fn_retaddr_ofs = some (Mach.parent_ra stack))
    (hfree : Mem.free mem stk 0 current.fn_stacksize = some nextMem)
    (hmatch : match_states prog
      (.State stack fb (.Vptr stk soff) (.Mtailcall sig callee :: code) regs mem)
      target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.Callstate stack calleeBlock regs nextMem) target' := by
  cases target with
  | State targetRegs targetMem =>
  cases hmatch with
  | match_states_intro hstack hfind hext hat hagree hparent =>
      rw [hfindSource] at hfind
      cases hfind
      rename_i parent targetFunction targetCode
      unfold Mach.load_stack at hlink hreturnAddress
      obtain ⟨targetParent, htargetLink, hparentValue⟩ :=
        Mem.loadv_extends _ _ _ _ _ _ hext hlink (by rw [sp_val _ _ _ hagree]; exact .lessdef_refl _)
      have htargetParent : targetParent = Mach.parent_sp stack :=
        lessdef_parent_sp _ _ hstack hparentValue
      subst targetParent
      obtain ⟨targetRa, htargetRa, hraValue⟩ :=
        Mem.loadv_extends _ _ _ _ _ _ hext hreturnAddress
          (by rw [sp_val _ _ _ hagree]; exact .lessdef_refl _)
      have htargetRa : targetRa = Mach.parent_ra stack :=
        lessdef_parent_ra _ _ hstack hraValue
      subst targetRa
      change Mem.loadv .Mptr targetMem
        (Values.Val.offset_ptr (targetRegs .RSP) current.fn_link_ofs) =
          some (Mach.parent_sp stack) at htargetLink
      change Mem.loadv .Mptr targetMem
        (Values.Val.offset_ptr (targetRegs .RSP) current.fn_retaddr_ofs) =
          some (Mach.parent_ra stack) at htargetRa
      obtain ⟨targetMem', htargetFree, hext'⟩ :=
        Mem.free_parallel_extends _ _ _ _ _ _ hext hfree
      obtain ⟨offset, hpc, hfind, hfunction, hcode, htail⟩ :=
        translCodeAtPcInv hat
      obtain ⟨tailCode, htailTrans, hinstr⟩ := translCodeConsInv hcode
      have htargetSp : targetRegs .RSP = .Vptr stk soff := hagree.agree_sp
      rw [htargetSp] at htargetLink htargetRa
      cases callee with
      | inl reg =>
          simp only [Asmgen.transl_instr, List.cons_append, List.nil_append] at hinstr
          cases hreg : Asmgen.ireg_of reg with
          | Error message => rw [hreg] at hinstr; contradiction
          | OK ireg =>
              rw [hreg] at hinstr
              cases hinstr
              let freeRegs := Asm.nextinstr
                (Asm.Regset.set .RA (Mach.parent_ra stack)
                  (Asm.Regset.set .RSP (Mach.parent_sp stack) targetRegs))
              have hfreeStep : Asm.step S tge
                  (.State targetRegs targetMem) []
                  (.State freeRegs targetMem') := by
                apply Asm.step.exec_step_internal fb offset targetFunction
                  (.Pfreeframe current.fn_stacksize current.fn_retaddr_ofs
                    current.fn_link_ofs) targetRegs freeRegs targetMem targetMem'
                · exact hpc
                · exact functions_transl TRANSF _ _ _ hfindSource hfunction
                · exact find_instr_tail _ _ _ _ htail
                · simp [freeRegs, Asm.exec_instr, htargetRa, htargetLink,
                    htargetSp, htargetFree]
              have htailOne := code_tail_next_int _ _ _ _
                (transf_function_no_overflow _ _ hfunction) htail
              have hfreePc : freeRegs .PC =
                  .Vptr fb (Ptrofs.add offset Ptrofs.one) := by
                simp [freeRegs, Asm.nextinstr, hpc, Values.Val.offset_ptr]
              have hsourceCallee : regs reg = .Vptr calleeBlock Ptrofs.zero := by
                unfold Mach.find_function_ptr at hcallee
                cases hvalue : regs reg <;> simp [hvalue, Ptrofs.eq, Wrd.eq] at hcallee
                rename_i foundBlock foundOffset
                rcases hcallee with ⟨hoffset, hblock⟩
                subst foundBlock
                subst foundOffset
                rfl
              have htargetCallee : targetRegs (.IR ireg) =
                  .Vptr calleeBlock Ptrofs.zero := by
                have hv := preg_val _ _ _ reg hagree
                rw [hsourceCallee, ireg_of_eq _ _ hreg] at hv
                exact lessdefEqOfDefined (by simp) hv
              have hir : ireg ≠ .RSP := by
                intro heq
                subst ireg
                have hpreg := ireg_of_eq _ _ hreg
                cases reg <;> simp [Asm.preg_of] at hpreg
              let finalRegs := Asm.Regset.set .PC (freeRegs (.IR ireg)) freeRegs
              have hjump : Asm.step S tge
                  (.State freeRegs targetMem') [] (.State finalRegs targetMem') := by
                apply Asm.step.exec_step_internal fb
                  (Ptrofs.add offset Ptrofs.one) targetFunction
                  (.Pjmp_r ireg sig) freeRegs finalRegs targetMem' targetMem'
                · exact hfreePc
                · exact functions_transl TRANSF _ _ _ hfindSource hfunction
                · exact find_instr_tail _ _ _ _ htailOne
                · simp [finalRegs, Asm.exec_instr]
              refine ⟨.State finalRegs targetMem',
                Smallstep.plus_two _ _ _ _ _ _ _ hfreeStep hjump rfl,
                .match_states_call hstack hext' ?_ ?_ ?_⟩
              · apply agree_set_other
                apply agree_nextinstr
                apply agree_set_other
                apply agree_change_sp _ _ _ _ hagree (parent_sp_def _ hstack)
                rfl
                rfl
              · simp only [finalRegs, Asm.Regset.getSetSame]
                change Asm.Regset.set .RSP (Mach.parent_sp stack) targetRegs (.IR ireg) =
                  .Vptr calleeBlock Ptrofs.zero
                rw [Asm.Regset.getSetOther (by simpa using hir)]
                exact htargetCallee
              · simp [finalRegs, freeRegs, Asm.nextinstr, Mach.parent_ra]
      | inr symbol =>
          simp only [Asmgen.transl_instr, List.cons_append, List.nil_append] at hinstr
          cases hinstr
          let freeRegs := Asm.nextinstr
            (Asm.Regset.set .RA (Mach.parent_ra stack)
              (Asm.Regset.set .RSP (Mach.parent_sp stack) targetRegs))
          have hfreeStep : Asm.step S tge
              (.State targetRegs targetMem) [] (.State freeRegs targetMem') := by
            apply Asm.step.exec_step_internal fb offset targetFunction
              (.Pfreeframe current.fn_stacksize current.fn_retaddr_ofs
                current.fn_link_ofs) targetRegs freeRegs targetMem targetMem'
            · exact hpc
            · exact functions_transl TRANSF _ _ _ hfindSource hfunction
            · exact find_instr_tail _ _ _ _ htail
            · simp [freeRegs, Asm.exec_instr, htargetRa, htargetLink,
                htargetSp, htargetFree]
          have htailOne := code_tail_next_int _ _ _ _
            (transf_function_no_overflow _ _ hfunction) htail
          have hfreePc : freeRegs .PC =
              .Vptr fb (Ptrofs.add offset Ptrofs.one) := by
            simp [freeRegs, Asm.nextinstr, hpc, Values.Val.offset_ptr]
          have hsymbol : Genv.find_symbol ge symbol =
              some calleeBlock := by
            simpa [Mach.find_function_ptr] using hcallee
          let finalRegs := Asm.Regset.set .PC
            (Genv.symbol_address tge symbol Ptrofs.zero) freeRegs
          have hjump : Asm.step S tge
              (.State freeRegs targetMem') [] (.State finalRegs targetMem') := by
            apply Asm.step.exec_step_internal fb
              (Ptrofs.add offset Ptrofs.one) targetFunction
              (.Pjmp_s symbol sig) freeRegs finalRegs targetMem' targetMem'
            · exact hfreePc
            · exact functions_transl TRANSF _ _ _ hfindSource hfunction
            · exact find_instr_tail _ _ _ _ htailOne
            · rfl
          refine ⟨.State finalRegs targetMem',
            Smallstep.plus_two _ _ _ _ _ _ _ hfreeStep hjump rfl,
            .match_states_call hstack hext' ?_ ?_ ?_⟩
          · apply agree_set_other
            apply agree_nextinstr
            apply agree_set_other
            apply agree_change_sp _ _ _ _ hagree (parent_sp_def _ hstack)
            rfl
            rfl
          · simp [finalRegs, Genv.symbol_address, symbols_preserved TRANSF,
              hsymbol]
          · simp [finalRegs, freeRegs, Asm.nextinstr, Mach.parent_ra]

include TRANSF in
private theorem stepMreturn {stack block stk soff code regs mem function nextMem target}
    (hfindSource : Genv.find_funct_ptr ge block =
      some (.Internal function))
    (hlink : Mach.load_stack mem (.Vptr stk soff) .Tptr function.fn_link_ofs =
      some (Mach.parent_sp stack))
    (hreturnAddress : Mach.load_stack mem (.Vptr stk soff) .Tptr
      function.fn_retaddr_ofs = some (Mach.parent_ra stack))
    (hfree : Mem.free mem stk 0 function.fn_stacksize = some nextMem)
    (hmatch : match_states prog
      (.State stack block (.Vptr stk soff) (.Mreturn :: code) regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.Returnstate stack regs nextMem) target' := by
  cases target with
  | State targetRegs targetMem =>
  cases hmatch with
  | match_states_intro hstack hfind hext hat hagree hparent =>
      rw [hfindSource] at hfind
      cases hfind
      rename_i parent targetFunction targetCode
      unfold Mach.load_stack at hlink hreturnAddress
      obtain ⟨targetParent, htargetLink, hparentValue⟩ :=
        Mem.loadv_extends _ _ _ _ _ _ hext hlink (by rw [sp_val _ _ _ hagree]; exact .lessdef_refl _)
      have htargetParent : targetParent = Mach.parent_sp stack :=
        lessdef_parent_sp _ _ hstack hparentValue
      subst targetParent
      obtain ⟨targetRa, htargetRa, hraValue⟩ :=
        Mem.loadv_extends _ _ _ _ _ _ hext hreturnAddress
          (by rw [sp_val _ _ _ hagree]; exact .lessdef_refl _)
      have htargetRa : targetRa = Mach.parent_ra stack :=
        lessdef_parent_ra _ _ hstack hraValue
      subst targetRa
      change Mem.loadv .Mptr targetMem
        (Values.Val.offset_ptr (targetRegs .RSP) function.fn_link_ofs) =
          some (Mach.parent_sp stack) at htargetLink
      change Mem.loadv .Mptr targetMem
        (Values.Val.offset_ptr (targetRegs .RSP) function.fn_retaddr_ofs) =
          some (Mach.parent_ra stack) at htargetRa
      obtain ⟨targetMem', htargetFree, hext'⟩ :=
        Mem.free_parallel_extends _ _ _ _ _ _ hext hfree
      obtain ⟨offset, hpc, hfind, hfunction, hcode, htail⟩ :=
        translCodeAtPcInv hat
      obtain ⟨tailCode, htailTrans, hinstr⟩ := translCodeConsInv hcode
      simp only [Asmgen.transl_instr, List.cons_append, List.nil_append] at hinstr
      cases hinstr
      let freeRegs := Asm.nextinstr
        (Asm.Regset.set .RA (Mach.parent_ra stack)
          (Asm.Regset.set .RSP (Mach.parent_sp stack) targetRegs))
      let finalRegs := Asm.Regset.set .PC (freeRegs .RA) freeRegs
      have htargetSp : targetRegs .RSP = .Vptr stk soff := hagree.agree_sp
      rw [htargetSp] at htargetLink htargetRa
      have hfreeStep : Asm.step S tge
          (.State targetRegs targetMem) [] (.State freeRegs targetMem') := by
        apply Asm.step.exec_step_internal block offset targetFunction
          (.Pfreeframe function.fn_stacksize function.fn_retaddr_ofs
            function.fn_link_ofs) targetRegs freeRegs targetMem targetMem'
        · exact hpc
        · exact functions_transl TRANSF _ _ _ hfindSource hfunction
        · exact find_instr_tail _ _ _ _ htail
        · simp [freeRegs, Asm.exec_instr, htargetRa, htargetLink, htargetSp,
            htargetFree]
      have htailOne := code_tail_next_int _ _ _ _
        (transf_function_no_overflow _ _ hfunction) htail
      have hfreePc : freeRegs .PC =
          .Vptr block (Ptrofs.add offset Ptrofs.one) := by
        simp [freeRegs, Asm.nextinstr, hpc, Values.Val.offset_ptr]
      have hretStep : Asm.step S tge
          (.State freeRegs targetMem') [] (.State finalRegs targetMem') := by
        apply Asm.step.exec_step_internal block (Ptrofs.add offset Ptrofs.one)
          targetFunction .Pret freeRegs finalRegs targetMem' targetMem'
        · exact hfreePc
        · exact functions_transl TRANSF _ _ _ hfindSource hfunction
        · exact find_instr_tail _ _ _ _ htailOne
        · rfl
      refine ⟨.State finalRegs targetMem',
        Smallstep.plus_two _ _ _ _ _ _ _ hfreeStep hretStep rfl,
        .match_states_return hstack hext' ?_ ?_⟩
      · apply agree_set_other
        apply agree_nextinstr
        apply agree_set_other
        apply agree_change_sp _ _ _ _ hagree (parent_sp_def _ hstack)
        rfl
        rfl
      · simp [finalRegs, freeRegs, Asm.nextinstr, Mach.parent_ra]

include TRANSF in
private theorem stepBuiltin (hS : S.Properties) {stack block sp regs mem ef args res code values trace value
      nextRegs nextMem target}
    (hargs : Events.eval_builtin_args (ge : Senv.t) regs sp mem args values)
    (hcall : Events.external_call S ef ge values mem trace value nextMem)
    (hnextRegs : nextRegs = Mach.set_res res value
      (Mach.undef_regs (Machregs.destroyed_by_builtin ef) regs))
    (hmatch : match_states prog
      (.State stack block sp (.Mbuiltin ef args res :: code) regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target trace target' ∧
      match_states prog (.State stack block sp code nextRegs nextMem) target' := by
  subst nextRegs
  cases target with
  | State targetRegs targetMem =>
  cases hmatch with
  | match_states_intro hstack hfind hext hat hagree hparent =>
      rename_i parent sourceFunction targetFunction targetCode
      obtain ⟨offset, hpc, hfind', hfunction, hcode, htail⟩ :=
        translCodeAtPcInv hat
      obtain ⟨tailCode, htailTrans, hinstr⟩ := translCodeConsInv hcode
      have htailTransFalse : Asmgen.transl_code sourceFunction code false = .OK tailCode := by
        simpa [Asmgen.it1_is_parent] using htailTrans
      simp only [Asmgen.transl_instr] at hinstr
      cases hinstr
      obtain ⟨targetValues, htargetArgs, hvalues⟩ :=
        builtin_args_match _ _ _ _ _ _ hagree hext _ _ hargs
      obtain ⟨targetValue, targetMem', htargetCall, hvalue, hext'⟩ :=
        Events.external_call_mem_extends_props S hS ef (ge : Senv.t) values mem
          trace value nextMem targetMem targetValues hcall hext hvalues
      let finalRegs := Asm.nextinstr_nf
        (Asm.set_res ((AST.map_builtin_res Asm.preg_of res)) targetValue
          (Asm.undef_regs ((Machregs.destroyed_by_builtin ef).map Asm.preg_of) targetRegs))
      have hstep : Asm.step S tge
          (.State targetRegs targetMem) trace (.State finalRegs targetMem') := by
        apply Asm.step.exec_step_builtin block offset targetFunction ef
          (args.map (AST.map_builtin_arg Asm.preg_of)) ((AST.map_builtin_res Asm.preg_of res))
          targetRegs finalRegs targetMem targetMem' targetValues trace targetValue
        · exact hpc
        · exact functions_transl TRANSF _ _ _ hfind hfunction
        · exact find_instr_tail _ _ _ _ htail
        · rw [senv_preserved_eq TRANSF, ← sp_val _ _ _ hagree]
          exact htargetArgs
        · rw [senv_preserved_eq TRANSF]
          exact htargetCall
        · rfl
      have htailCode : code_tail
          (Ptrofs.unsigned (Ptrofs.add offset Ptrofs.one))
          targetFunction.fn_code tailCode :=
        code_tail_next_int _ _ _ _ (transf_function_no_overflow _ _ hfunction) htail
      have hbasePc : Asm.set_res ((AST.map_builtin_res Asm.preg_of res)) targetValue
          (Asm.undef_regs ((Machregs.destroyed_by_builtin ef).map Asm.preg_of) targetRegs) .PC =
          targetRegs .PC := by
        rw [set_res_other _ res targetValue _ (by rfl)]
        exact undef_regs_other_2 .PC (Machregs.destroyed_by_builtin ef) targetRegs
          ((preg_notin_charact _ _).mpr fun mr _ => (preg_of_not_PC mr).symm)
      have hfinalPc : finalRegs .PC =
          .Vptr block (Ptrofs.add offset Ptrofs.one) := by
        change Values.Val.offset_ptr
          (Asm.set_res ((AST.map_builtin_res Asm.preg_of res)) targetValue
            (Asm.undef_regs ((Machregs.destroyed_by_builtin ef).map Asm.preg_of) targetRegs) .PC)
          Ptrofs.one = _
        rw [hbasePc, hpc]
        rfl
      have hatTail : transl_code_at_pc ge (finalRegs .PC)
          block sourceFunction code false targetFunction tailCode := by
        rw [hfinalPc]
        exact transl_code_at_pc_intro hfind hfunction htailTransFalse htailCode
      refine ⟨.State finalRegs targetMem', Smallstep.plus_one _ _ _ _ hstep, ?_⟩
      apply match_states.match_states_intro (f := sourceFunction)
        (tf := targetFunction) (tc := tailCode) (ep := false)
        hstack hfind hext'
      · exact hatTail
      · apply agree_nextinstr_nf
        apply agree_set_res res
        · apply agree_undef_regs _ _ _ _ _ hagree
          intro r hd hn
          exact undef_regs_other_2 r (Machregs.destroyed_by_builtin ef) targetRegs hn
        · exact hvalue
      · simp [Asmgen.it1_is_parent]

include TRANSF in
private theorem stepExternalFunction (hS : S.Properties) {stack block regs mem ef args trace result nextRegs nextMem target}
    (hfind : Genv.find_funct_ptr ge block = some (.External ef))
    (hargs : Mach.extcall_arguments regs mem (Mach.parent_sp stack) (AST.ef_sig ef) args)
    (hcall : Events.external_call S ef ge args mem trace result nextMem)
    (hnextRegs : nextRegs = Mach.set_pair (Conventions1.loc_result (AST.ef_sig ef))
      result (Mach.undef_caller_save_regs regs))
    (hmatch : match_states prog (.Callstate stack block regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target trace target' ∧
      match_states prog (.Returnstate stack nextRegs nextMem) target' := by
  subst nextRegs
  cases target with
  | State targetRegs targetMem =>
  cases hmatch with
  | match_states_call hstack hext hagree hpc hra =>
      obtain ⟨targetFd, htargetFind, htrans⟩ := functions_translated TRANSF _ _ hfind
      simp only [Asmgen.transf_fundef, AST.transf_partial_fundef] at htrans
      cases htrans
      obtain ⟨targetArgs, htargetArgs, hvalues⟩ :=
        extcall_arguments_match _ _ _ _ _ _ _ hagree hext hargs
      obtain ⟨targetResult, targetMem', htargetCall, hresult, hext'⟩ :=
        Events.external_call_mem_extends_props S hS ef (ge : Senv.t) args mem
          trace result nextMem targetMem targetArgs hcall hext hvalues
      let finalRegs := Asm.Regset.set .PC (targetRegs .RA)
        (Asm.set_pair (Asm.loc_external_result (AST.ef_sig ef)) targetResult
          (Asm.undef_caller_save_regs targetRegs))
      have hstep : Asm.step S tge
          (.State targetRegs targetMem) trace (.State finalRegs targetMem') := by
        apply Asm.step.exec_step_external block ef targetArgs targetResult
          targetRegs finalRegs targetMem targetMem' trace
        · exact hpc
        · exact htargetFind
        · exact htargetArgs
        · rw [senv_preserved_eq TRANSF]
          exact htargetCall
        · rfl
      refine ⟨.State finalRegs targetMem', Smallstep.plus_one _ _ _ _ hstep,
        .match_states_return hstack hext' ?_ ?_⟩
      · apply agree_set_other
        apply agree_set_pair _ _ _ _ _ _ (agree_undef_caller_save_regs _ _ _ hagree) hresult
        rfl
      · simp [finalRegs, hra]

private theorem resBindOkEntry {A B : Type} {x : Errors.res A} {f : A → Errors.res B}
    {b : B} (h : x.bind f = .OK b) : ∃ a, x = .OK a ∧ f a = .OK b := by
  cases x with
  | Error message => contradiction
  | OK value => exact ⟨value, rfl, h⟩

private theorem transfFunctionBodyForEntry {function : Mach.function}
    {target : Asm.function} (h : Asmgen.transf_function function = .OK target) :
    ∃ body,
      Asmgen.transl_code function function.fn_code true = .OK body ∧
      target.fn_code = .Pallocframe function.fn_stacksize function.fn_retaddr_ofs
        function.fn_link_ofs :: body := by
  simp only [Asmgen.transf_function, Asmgen.transl_function] at h
  obtain ⟨generated, hgenerated, hfinal⟩ := resBindOkEntry h
  obtain ⟨body, hbody, hfunction⟩ := resBindOkEntry hgenerated
  cases hfunction
  split at hfinal
  · contradiction
  · cases hfinal
    exact ⟨body, by simpa only [transl_code'_transl_code] using hbody, rfl⟩

include TRANSF in
private theorem stepInternalFunction {stack block regs mem function memOne memTwo memThree stackBlock nextRegs target}
    (hfind : Genv.find_funct_ptr ge block = some (.Internal function))
    (halloc : Mem.alloc mem 0 function.fn_stacksize = (memOne, stackBlock))
    (hlink : Mach.store_stack memOne (.Vptr stackBlock Ptrofs.zero) .Tptr
      function.fn_link_ofs (Mach.parent_sp stack) = some memTwo)
    (hreturn : Mach.store_stack memTwo (.Vptr stackBlock Ptrofs.zero) .Tptr
      function.fn_retaddr_ofs (Mach.parent_ra stack) = some memThree)
    (hnextRegs : nextRegs = Mach.undef_regs Machregs.destroyed_at_function_entry regs)
    (hmatch : match_states prog (.Callstate stack block regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.State stack block (.Vptr stackBlock Ptrofs.zero)
        function.fn_code nextRegs memThree) target' := by
  subst nextRegs
  cases target with
  | State targetRegs targetMem =>
  cases hmatch with
  | match_states_call hstack hext hagree hpc hra =>
      obtain ⟨targetFd, htargetFind, htransFd⟩ := functions_translated TRANSF _ _ hfind
      simp only [Asmgen.transf_fundef, AST.transf_partial_fundef, Errors.res.map, Errors.bind] at htransFd
      cases htarget : Asmgen.transf_function function with
      | Error message => rw [htarget] at htransFd; contradiction
      | OK targetFunction =>
          rw [htarget] at htransFd
          cases htransFd
          obtain ⟨body, hbody, htargetCode⟩ :=
            transfFunctionBodyForEntry htarget
          obtain ⟨targetMemOne, htargetAlloc, hextOne⟩ :=
            Mem.alloc_extends _ _ 0 function.fn_stacksize _ _ 0 function.fn_stacksize
              hext halloc (by omega) (by omega)
          unfold Mach.store_stack at hlink hreturn
          obtain ⟨targetMemTwo, htargetLink, hextTwo⟩ :=
            Mem.storev_extends _ _ _ _ _ _ _ _ hextOne hlink (.lessdef_refl _)
              (by rw [← hagree.agree_sp]; exact .lessdef_refl _)
          obtain ⟨targetMemThree, htargetReturn, hextThree⟩ :=
            Mem.storev_extends _ _ _ _ _ _ _ _ hextTwo hreturn (.lessdef_refl _)
              (by rw [← hra]; exact .lessdef_refl _)
          change Mem.storev .Mptr targetMemOne
            (Values.Val.offset_ptr (.Vptr stackBlock Ptrofs.zero) function.fn_link_ofs)
            (targetRegs .RSP) = some targetMemTwo at htargetLink
          change Mem.storev .Mptr targetMemTwo
            (Values.Val.offset_ptr (.Vptr stackBlock Ptrofs.zero) function.fn_retaddr_ofs)
            (targetRegs .RA) = some targetMemThree at htargetReturn
          let enteredRegs := Asm.nextinstr
            (Asm.Regset.set .RSP (.Vptr stackBlock Ptrofs.zero)
              (Asm.Regset.set .RAX (targetRegs .RSP) targetRegs))
          have hstep : Asm.step S tge
              (.State targetRegs targetMem) []
              (.State enteredRegs targetMemThree) := by
            apply Asm.step.exec_step_internal block Ptrofs.zero targetFunction
              (.Pallocframe function.fn_stacksize function.fn_retaddr_ofs
                function.fn_link_ofs) targetRegs enteredRegs targetMem targetMemThree
            · exact hpc
            · exact htargetFind
            · rw [htargetCode]
              rfl
            · simp [enteredRegs, Asm.exec_instr, htargetAlloc, htargetLink,
                htargetReturn]
          have henteredPc : enteredRegs .PC = .Vptr block Ptrofs.one := by
            unfold enteredRegs Asm.nextinstr
            rw [Asm.Regset.getSetOther (by decide : Asm.preg.PC ≠ Asm.preg.RSP),
              Asm.Regset.getSetOther (by decide : Asm.preg.PC ≠ Asm.preg.RAX), hpc]
            rw [Asm.Regset.getSetSame]
            simp only [Values.Val.offset_ptr]
            congr 1
          have hatBody : transl_code_at_pc ge (enteredRegs .PC)
              block function function.fn_code true targetFunction body := by
            rw [henteredPc]
            apply transl_code_at_pc_intro hfind htarget hbody
            rw [htargetCode]
            exact code_tail_S code_tail_0
          refine ⟨.State enteredRegs targetMemThree, Smallstep.plus_one _ _ _ _ hstep,
            .match_states_intro hstack hfind hextThree hatBody ?_ ?_⟩
          · apply agree_nextinstr
            apply agree_change_sp
            · apply agree_undef_regs _ _ _ _ _ hagree
              intro r hd hn
              apply Asm.Regset.getSetOther
              intro heq
              subst r
              have : preg_notin (Asm.preg_of .AX) Machregs.destroyed_at_function_entry := hn
              simp [Machregs.destroyed_at_function_entry, preg_notin] at this
            · simp
          · intro _
            simp [enteredRegs, Asm.nextinstr, hagree.agree_sp]

private theorem stepReturn
    {stack : List Mach.stackframe} {block : Values.block} {sp : Values.val}
    {returnAddress : Values.val} {code : Mach.code} {regs : Mach.regset} {mem : Mem.mem}
    {target : Asm.state}
    (hmatch : match_states prog
      (.Returnstate (⟨block, sp, returnAddress, code⟩ :: stack) regs mem) target) :
    measure (.State stack block sp code regs mem) <
        measure (.Returnstate (⟨block, sp, returnAddress, code⟩ :: stack) regs mem) ∧
      match_states prog (.State stack block sp code regs mem) target := by
  cases target with
  | State targetRegs targetMem =>
      cases hmatch with
      | match_states_return hstack hext hagree hpc =>
          cases hstack with
          | match_stack_cons hfind hat hsp hrest =>
              rename_i function targetFunction targetCode
              refine ⟨by simp [measure], ?_⟩
              have hpc' : targetRegs .PC = returnAddress := by
                simpa [Mach.parent_ra] using hpc
              have hat' : transl_code_at_pc ge (targetRegs .PC)
                  block function code false targetFunction targetCode := by
                rw [hpc']
                exact hat
              have hagree' : agree regs sp targetRegs := by
                simpa [Mach.parent_sp] using hagree
              exact match_states.match_states_intro hrest hfind hext hat' hagree' (by simp)

include TRANSF in
private theorem stepGoto {stack block sp label code regs mem function sourceCode target}
    (hfindFunction : Genv.find_funct_ptr ge block =
      some (.Internal function))
    (hfindLabel : Mach.find_label label function.fn_code = some sourceCode)
    (hmatch : match_states prog
      (.State stack block sp (.Mgoto label :: code) regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.State stack block sp sourceCode regs mem) target' := by
  cases target with
  | State targetRegs targetMem =>
    cases hmatch with
    | match_states_intro hstack hfind hext hat hagree hparent =>
      rw [hfindFunction] at hfind
      cases hfind
      rename_i parent targetFunction targetCode
      obtain ⟨offset, hpc, _, hfunction, hcode, htail⟩ :=
        translCodeAtPcInv hat
      obtain ⟨tailCode, _, hinstr⟩ := translCodeConsInv hcode
      simp only [Asmgen.transl_instr] at hinstr
      cases hinstr
      obtain ⟨labelCode, finalRegs, hgoto, hatLabel, hsame⟩ :=
        find_label_goto_label _ _ _ _ _ _ _ _ hfindFunction hfunction hpc hfindLabel
      have hstep : Asm.step S tge
          (.State targetRegs targetMem) [] (.State finalRegs targetMem) := by
        apply Asm.step.exec_step_internal block offset targetFunction
          (.Pjmp_l label) targetRegs finalRegs targetMem targetMem
        · exact hpc
        · exact functions_transl TRANSF _ _ _ hfindFunction hfunction
        · exact find_instr_tail _ _ _ _ htail
        · exact hgoto
      refine ⟨.State finalRegs targetMem, Smallstep.plus_one _ _ _ _ hstep,
        .match_states_intro hstack hfindFunction hext hatLabel ?_ ?_⟩
      · refine ⟨?_, hagree.agree_sp_def, ?_⟩
        · rw [hsame .RSP (by decide)]
          exact hagree.agree_sp
        · intro reg
          rw [hsame (Asm.preg_of reg) (preg_of_not_PC reg)]
          exact hagree.agree_mregs reg
      · simp

include TRANSF in
private theorem stepJumptable {stack block sp arg table code regs mem function index label sourceCode regs' target}
    (harg : regs arg = .Vint index)
    (hnth : list_nth_z table (Wrd.unsigned index) = some label)
    (hfindFunction : Genv.find_funct_ptr ge block =
      some (.Internal function))
    (hfindLabel : Mach.find_label label function.fn_code = some sourceCode)
    (hregs' : regs' = Mach.undef_regs Machregs.destroyed_by_jumptable regs)
    (hmatch : match_states prog
      (.State stack block sp (.Mjumptable arg table :: code) regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.State stack block sp sourceCode regs' mem) target' := by
  cases target with
  | State targetRegs targetMem =>
    cases hmatch with
    | match_states_intro hstack hfind hext hat hagree hparent =>
      rw [hfindFunction] at hfind
      cases hfind
      rename_i parent targetFunction targetCode
      obtain ⟨offset, hpc, _, hfunction, hcode, htail⟩ :=
        translCodeAtPcInv hat
      obtain ⟨tailCode, _, hinstr⟩ := translCodeConsInv hcode
      simp only [Asmgen.transl_instr] at hinstr
      cases hreg : Asmgen.ireg_of arg with
      | Error message => rw [hreg] at hinstr; contradiction
      | OK ireg =>
        rw [hreg] at hinstr
        cases hinstr
        have htargetArg : targetRegs (.IR ireg) = .Vint index := by
          have hv := preg_val _ _ _ arg hagree
          rw [harg, ireg_of_eq _ _ hreg] at hv
          exact lessdefEqOfDefined (by simp) hv
        let jumpRegs := Asm.Regset.set .RDX .Vundef
          (Asm.Regset.set .RAX .Vundef targetRegs)
        have hjumpPc : jumpRegs .PC = .Vptr block offset := by
          simp [jumpRegs, hpc]
        obtain ⟨labelCode, finalRegs, hgoto, hatLabel, hsame⟩ :=
          find_label_goto_label _ _ _ _ _ _ _ _ hfindFunction hfunction hjumpPc hfindLabel
        have hstep : Asm.step S tge
            (.State targetRegs targetMem) [] (.State finalRegs targetMem) := by
          apply Asm.step.exec_step_internal block offset targetFunction
            (.Pjmptbl ireg table) targetRegs finalRegs targetMem targetMem
          · exact hpc
          · exact functions_transl TRANSF _ _ _ hfindFunction hfunction
          · exact find_instr_tail _ _ _ _ htail
          · simp [Asm.exec_instr, htargetArg, hnth, jumpRegs] at hgoto ⊢
            exact hgoto
        subst regs'
        refine ⟨.State finalRegs targetMem, Smallstep.plus_one _ _ _ _ hstep,
          .match_states_intro hstack hfindFunction hext hatLabel ?_ ?_⟩
        · apply agree_undef_regs _ _ _ _ _ hagree
          intro reg hdata hnotin
          rw [hsame reg]
          · simp only [Machregs.destroyed_by_jumptable] at hnotin
            have hnotin' :=
              (preg_notin_charact reg [Machregs.mreg.AX, Machregs.mreg.DX]).mp hnotin
            have hrax : reg ≠ .IR .RAX := by
              intro heq
              apply hnotin' .AX (by simp)
              simpa [Asm.preg_of] using heq
            have hrdx : reg ≠ .IR .RDX := by
              intro heq
              apply hnotin' .DX (by simp)
              simpa [Asm.preg_of] using heq
            simp [jumpRegs, hrax, hrdx]
          · intro heq
            subst reg
            simp [Asm.data_preg] at hdata
        · simp

@[simp] private theorem evalTestcondNextinstrControl (cond : Asm.testcond)
    (regs : Asm.regset) :
    Asm.eval_testcond cond (Asm.nextinstr regs) = Asm.eval_testcond cond regs :=
  eval_testcond_nextinstr cond regs

private theorem nextinstrDataControl (regs : Asm.regset) :
    ∀ r, Asm.data_preg r = true → Asm.nextinstr regs r = regs r := by
  intro r hdata
  exact nextinstr_inv _ regs (by cases r <;> simp_all [Asm.data_preg])

private theorem optionAndFalse {left right : Option Bool}
    (h : (do return (← left) && (← right)) = some false) :
    (left = some false ∧ ∃ b, right = some b) ∨
      (left = some true ∧ right = some false) := by
  cases left <;> cases right <;> simp at h
  rename_i b₁ b₂
  cases b₁ <;> cases b₂ <;> simp_all

private theorem optionOrFalse {left right : Option Bool}
    (h : (do return (← left) || (← right)) = some false) :
    left = some false ∧ right = some false := by
  cases left <;> cases right <;> simp at h
  rename_i b₁ b₂
  cases b₁ <;> cases b₂ <;> simp_all

private theorem optionAndTrue {left right : Option Bool}
    (h : (do return (← left) && (← right)) = some true) :
    left = some true ∧ right = some true := by
  cases left <;> cases right <;> simp at h
  rename_i b₁ b₂
  cases b₁ <;> cases b₂ <;> simp_all

private theorem optionOrTrue {left right : Option Bool}
    (h : (do return (← left) || (← right)) = some true) :
    left = some true ∨ (left = some false ∧ right = some true) := by
  cases left <;> cases right <;> simp at h
  rename_i b₁ b₂
  cases b₁ <;> cases b₂ <;> simp_all

private theorem execMkJccFalse {«ge» : Asm.genv} {fn : Asm.function}
    (cond : Asmgen.extcond) (label : Asm.label) (tail : Asm.code) (regs : Asm.regset) (mem : Mem.mem)
    (hcond : eval_extcond cond regs = some false) :
    ∃ regs', exec_straight «ge» fn (Asmgen.mk_jcc cond label tail) regs mem tail regs' mem ∧
      ∀ r, Asm.data_preg r = true → regs' r = regs r := by
  cases cond with
  | base test =>
      have htest : Asm.eval_testcond test regs = some false := by
        simpa [eval_extcond] using hcond
      refine ⟨Asm.nextinstr regs, ?_, nextinstrDataControl regs⟩
      apply exec_straight_one
      · simp [Asm.exec_instr, htest]
      · exact nextinstr_pc regs
  | and test₁ test₂ =>
      have hflags : (do return (← Asm.eval_testcond test₁ regs) &&
          (← Asm.eval_testcond test₂ regs)) = some false := by
        simpa [eval_extcond] using hcond
      rcases optionAndFalse hflags with ⟨h₁, b₂, h₂⟩ | ⟨h₁, h₂⟩
      · refine ⟨Asm.nextinstr regs, ?_, nextinstrDataControl regs⟩
        apply exec_straight_one
        · simp [Asm.exec_instr, h₁, h₂]
        · exact nextinstr_pc regs
      · refine ⟨Asm.nextinstr regs, ?_, nextinstrDataControl regs⟩
        apply exec_straight_one
        · simp [Asm.exec_instr, h₁, h₂]
        · exact nextinstr_pc regs
  | or test₁ test₂ =>
      have hflags : (do return (← Asm.eval_testcond test₁ regs) ||
          (← Asm.eval_testcond test₂ regs)) = some false := by
        simpa [eval_extcond] using hcond
      obtain ⟨h₁, h₂⟩ := optionOrFalse hflags
      refine ⟨Asm.nextinstr (Asm.nextinstr regs), ?_, ?_⟩
      · apply exec_straight_two
          (rs2 := Asm.nextinstr regs) (m2 := mem) (m3 := mem)
        · simp [Asm.exec_instr, h₁]
        · simp [Asm.exec_instr, evalTestcondNextinstrControl, h₂]
        · exact nextinstr_pc regs
        · exact nextinstr_pc (Asm.nextinstr regs)
      · intro r hdata
        rw [nextinstrDataControl _ r hdata, nextinstrDataControl _ r hdata]

include TRANSF in
private theorem execMkJccTrue {block : Values.block} {function : Mach.function} {sourceCode : Mach.code}
    {targetFunction : Asm.function} {cond : Asmgen.extcond} {label : Asm.label}
    {tail : Asm.code} {regs : Asm.regset} {mem : Mem.mem} {offset : Ptrofs}
    (hfindFunction : Genv.find_funct_ptr ge block =
      some (.Internal function))
    (hfunction : Asmgen.transf_function function = .OK targetFunction)
    (hpc : regs .PC = .Vptr block offset)
    (hcode : code_tail (Ptrofs.unsigned offset) targetFunction.fn_code
      (Asmgen.mk_jcc cond label tail))
    (hfindLabel : Mach.find_label label function.fn_code = some sourceCode)
    (hcond : eval_extcond cond regs = some true) :
    ∃ labelCode finalRegs,
      Smallstep.plus (Asm.step S) tge (.State regs mem) []
        (.State finalRegs mem) ∧
      transl_code_at_pc ge (finalRegs .PC) block function
        sourceCode false targetFunction labelCode ∧
      ∀ r, Asm.data_preg r = true → finalRegs r = regs r := by
  have htargetFunction : Genv.find_funct_ptr tge block =
      some (.Internal targetFunction) :=
    functions_transl TRANSF _ _ _ hfindFunction hfunction
  cases cond with
  | base test =>
      have htest : Asm.eval_testcond test regs = some true := by
        simpa [eval_extcond] using hcond
      obtain ⟨labelCode, finalRegs, hgoto, hatLabel, hsame⟩ :=
        find_label_goto_label _ _ _ _ _ _ _ (mem := mem) hfindFunction hfunction hpc hfindLabel
      refine ⟨labelCode, finalRegs, Smallstep.plus_one _ _ _ _ ?_, hatLabel, ?_⟩
      · apply Asm.step.exec_step_internal block offset targetFunction
          (.Pjcc test label) regs finalRegs mem mem
        · exact hpc
        · exact htargetFunction
        · exact find_instr_tail _ _ _ _ hcode
        · simpa [Asmgen.mk_jcc, Asm.exec_instr, htest] using hgoto
      · intro r hdata
        exact hsame r (by cases r <;> simp_all [Asm.data_preg])
  | and test₁ test₂ =>
      have hflags : (do return (← Asm.eval_testcond test₁ regs) &&
          (← Asm.eval_testcond test₂ regs)) = some true := by
        simpa [eval_extcond] using hcond
      obtain ⟨h₁, h₂⟩ := optionAndTrue hflags
      obtain ⟨labelCode, finalRegs, hgoto, hatLabel, hsame⟩ :=
        find_label_goto_label _ _ _ _ _ _ _ (mem := mem) hfindFunction hfunction hpc hfindLabel
      refine ⟨labelCode, finalRegs, Smallstep.plus_one _ _ _ _ ?_, hatLabel, ?_⟩
      · apply Asm.step.exec_step_internal block offset targetFunction
          (.Pjcc2 test₁ test₂ label) regs finalRegs mem mem
        · exact hpc
        · exact htargetFunction
        · exact find_instr_tail _ _ _ _ hcode
        · simpa [Asmgen.mk_jcc, Asm.exec_instr, h₁, h₂] using hgoto
      · intro r hdata
        exact hsame r (by cases r <;> simp_all [Asm.data_preg])
  | or test₁ test₂ =>
      have hflags : (do return (← Asm.eval_testcond test₁ regs) ||
          (← Asm.eval_testcond test₂ regs)) = some true := by
        simpa [eval_extcond] using hcond
      rcases optionOrTrue hflags with h₁ | ⟨h₁, h₂⟩
      · obtain ⟨labelCode, finalRegs, hgoto, hatLabel, hsame⟩ :=
          find_label_goto_label _ _ _ _ _ _ _ (mem := mem) hfindFunction hfunction hpc hfindLabel
        refine ⟨labelCode, finalRegs, Smallstep.plus_one _ _ _ _ ?_, hatLabel, ?_⟩
        · apply Asm.step.exec_step_internal block offset targetFunction
              (.Pjcc test₁ label) regs finalRegs mem mem
            hpc htargetFunction (find_instr_tail _ _ _ _ hcode)
          simpa [Asmgen.mk_jcc, Asm.exec_instr, h₁] using hgoto
        · intro r hdata
          exact hsame r (by cases r <;> simp_all [Asm.data_preg])
      · let regs₁ := Asm.nextinstr regs
        have hpc₁ : regs₁ .PC = .Vptr block
            (Ptrofs.add offset Ptrofs.one) := by
          simp [regs₁, Asm.nextinstr, hpc, Values.Val.offset_ptr]
        have hcode₁ : code_tail
            (Ptrofs.unsigned (Ptrofs.add offset Ptrofs.one))
            targetFunction.fn_code (.Pjcc test₂ label :: tail) :=
          code_tail_next_int _ _ _ _ (transf_function_no_overflow _ _ hfunction) hcode
        obtain ⟨labelCode, finalRegs, hgoto, hatLabel, hsame⟩ :=
          find_label_goto_label _ _ _ _ _ _ _ (mem := mem) hfindFunction hfunction hpc₁ hfindLabel
        have hstep₁ : Asm.step S tge (.State regs mem) []
            (.State regs₁ mem) := by
          apply Asm.step.exec_step_internal block offset targetFunction
              (.Pjcc test₁ label) regs regs₁ mem mem
            hpc htargetFunction (find_instr_tail _ _ _ _ hcode)
          simp [Asm.exec_instr, h₁, regs₁]
        have h₂' : Asm.eval_testcond test₂ regs₁ = some true := by
          simpa [regs₁] using h₂
        have hstep₂ : Asm.step S tge (.State regs₁ mem) []
            (.State finalRegs mem) := by
          apply Asm.step.exec_step_internal block
              (Ptrofs.add offset Ptrofs.one) targetFunction
              (.Pjcc test₂ label) regs₁ finalRegs mem mem
            hpc₁ htargetFunction (find_instr_tail _ _ _ _ hcode₁)
          simpa [Asm.exec_instr, h₂'] using hgoto
        refine ⟨labelCode, finalRegs,
          Smallstep.plus_two _ _ _ _ _ _ _ hstep₁ hstep₂ rfl, hatLabel, ?_⟩
        intro r hdata
        rw [hsame r (by cases r <;> simp_all [Asm.data_preg])]
        exact nextinstrDataControl regs r hdata

include TRANSF in
private theorem stepCondTrue {stack block sp cond args label code regs mem function sourceCode regs' target}
    (heval : Op.eval_condition cond (Mach.reglist regs args) mem = some true)
    (hfindFunction : Genv.find_funct_ptr ge block =
      some (.Internal function))
    (hfindLabel : Mach.find_label label function.fn_code = some sourceCode)
    (hregs' : regs' = Mach.undef_regs (Machregs.destroyed_by_cond cond) regs)
    (hmatch : match_states prog
      (.State stack block sp (.Mcond cond args label :: code) regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.State stack block sp sourceCode regs' mem) target' := by
  cases target with
  | State targetRegs targetMem =>
    cases hmatch with
    | match_states_intro hstack hfind hext hat hagree hparent =>
      have hfindSource := hfindFunction
      rw [hfindFunction] at hfind
      cases hfind
      rename_i parent targetFunction targetCode
      obtain ⟨offset, hpc, _, hfunction, hcode, hcodeAt⟩ :=
        translCodeAtPcInv hat
      obtain ⟨tailCode, _, hinstr⟩ := translCodeConsInv hcode
      simp only [Asmgen.transl_instr] at hinstr
      have htargetEval : Op.eval_condition cond
          ((args.map Asm.preg_of).map targetRegs) targetMem = some true :=
        Op.eval_condition_lessdef _ _ _ _ _ _ (preg_vals _ _ _ hagree args) hext
          (by simpa [Mach.reglist] using heval)
      obtain ⟨condRegs, hcondRun, hflags, hcondSame⟩ :=
        transl_cond_correct («ge» := tge) (fn := targetFunction) _ _ _ _ _ _ hinstr
      rw [htargetEval] at hflags
      obtain ⟨_, hbranchPc, hbranchCode⟩ :=
        exec_straight_steps_2 _ _ _ _ _ _ hcondRun (transf_function_no_overflow _ _ hfunction) _ _
          hpc (functions_transl TRANSF _ _ _ hfindSource hfunction) hcodeAt
      obtain ⟨labelCode, finalRegs, hbranchRun, hatLabel, hbranchSame⟩ :=
        execMkJccTrue (S := S) (mem := targetMem) TRANSF hfindSource hfunction
          hbranchPc hbranchCode hfindLabel hflags.1
      subst regs'
      have hprefix := exec_straight_exec (S := S) TRANSF _ _ _ _ _ _ _ _ _ _ _ hat hcondRun
      refine ⟨.State finalRegs targetMem, Smallstep.plus_trans _ _ _ _ _ _ _ hprefix hbranchRun rfl,
        .match_states_intro hstack hfindSource hext hatLabel ?_ ?_⟩
      · apply agree_undef_regs _ _ _ _ _ hagree
        intro r hdata _
        rw [hbranchSame r hdata]
        exact hcondSame r hdata
      · simp

include TRANSF in
private theorem stepCondFalse {stack block sp cond args label code regs mem regs' target}
    (heval : Op.eval_condition cond (Mach.reglist regs args) mem = some false)
    (hregs' : regs' = Mach.undef_regs (Machregs.destroyed_by_cond cond) regs)
    (hmatch : match_states prog
      (.State stack block sp (.Mcond cond args label :: code) regs mem) target) :
    ∃ target',
      Smallstep.plus (Asm.step S) tge target [] target' ∧
      match_states prog (.State stack block sp code regs' mem) target' := by
  cases target with
  | State targetRegs targetMem =>
    cases hmatch with
    | match_states_intro hstack hfind hext hat hagree hparent =>
      rename_i parent targetFunction targetCode
      have htargetEval : Op.eval_condition cond
          ((args.map Asm.preg_of).map targetRegs) targetMem = some false :=
        Op.eval_condition_lessdef _ _ _ _ _ _ (preg_vals _ _ _ hagree args) hext
          (by simpa [Mach.reglist] using heval)
      subst regs'
      apply matchAfterStraight (regs := regs)
        (nextRegs := Mach.undef_regs (Machregs.destroyed_by_cond cond) regs)
        (sourceMem := mem) (nextSourceMem := mem)
        (nextTargetMem := targetMem) TRANSF hstack hfind hext hat
      intro actualTail htrans
      simp only [Asmgen.transl_instr] at htrans
      obtain ⟨condRegs, hcondRun, hflags, hcondSame⟩ :=
        transl_cond_correct («ge» := tge) (fn := targetFunction) _ _ _ _ _ _ htrans
      rw [htargetEval] at hflags
      obtain ⟨finalRegs, hjccRun, hjccSame⟩ :=
        execMkJccFalse («ge» := tge) (fn := targetFunction)
          (Asmgen.testcond_for_condition cond) label actualTail condRegs targetMem hflags.1
      refine ⟨finalRegs, exec_straight_trans _ _ _ _ _ _ _ _ _ hcondRun hjccRun, ?_, ?_⟩
      · apply agree_undef_regs _ _ _ _ _ hagree
        intro r hdata _
        rw [hjccSame r hdata]
        exact hcondSame r hdata
      · simp [Asmgen.it1_is_parent]

include TRANSF hS in
theorem step_simulation :
    ∀ S1 t S2, Mach.step S return_address_offset ge S1 t S2 →
    ∀ S1' (_MS : match_states prog S1 S1'),
    (∃ S2', Smallstep.plus (Asm.step S) tge S1' t S2' ∧ match_states prog S2 S2')
    ∨ (measure S2 < measure S1 ∧ t = Events.E0 ∧ match_states prog S2 S1') := by
  intro source trace source' hstep target hmatch
  cases hstep
  case exec_Mlabel =>
      exact .inl (stepLabel TRANSF hmatch)
  case exec_Mgetstack =>
      exact .inl (stepGetstack TRANSF (by assumption) hmatch)
  case exec_Msetstack =>
      subst_vars
      exact .inl (stepSetstack TRANSF (by assumption) hmatch)
  case exec_Mgetparam =>
      subst_vars
      exact .inl (stepGetparam TRANSF (by assumption) (by assumption)
        (by assumption) hmatch)
  case exec_Mop =>
      subst_vars
      exact .inl (stepOp TRANSF (by assumption) hmatch)
  case exec_Mload =>
      subst_vars
      exact .inl (stepLoad TRANSF (by assumption) (by assumption) hmatch)
  case exec_Mstore =>
      subst_vars
      exact .inl (stepStore TRANSF (by assumption) (by assumption) hmatch)
  case exec_Mcall =>
      exact .inl (stepCall TRANSF (by assumption) (by assumption)
        (by assumption) hmatch)
  case exec_Mtailcall =>
      exact .inl (stepTailcall TRANSF (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) hmatch)
  case exec_Mbuiltin =>
      exact .inl (stepBuiltin TRANSF hS (by assumption) (by assumption)
        (by assumption) hmatch)
  case exec_Mgoto =>
      exact .inl (stepGoto TRANSF (by assumption) (by assumption) hmatch)
  case exec_Mcond_true =>
      exact .inl (stepCondTrue TRANSF (by assumption) (by assumption)
        (by assumption) (by assumption) hmatch)
  case exec_Mcond_false =>
      exact .inl (stepCondFalse TRANSF (by assumption) (by assumption) hmatch)
  case exec_Mjumptable =>
      exact .inl (stepJumptable TRANSF (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) hmatch)
  case exec_Mreturn =>
      exact .inl (stepMreturn TRANSF (by assumption) (by assumption)
        (by assumption) (by assumption) hmatch)
  case exec_function_internal =>
      exact .inl (stepInternalFunction TRANSF (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) hmatch)
  case exec_function_external =>
      exact .inl (stepExternalFunction TRANSF hS (by assumption)
        (by assumption) (by assumption) (by assumption) hmatch)
  case exec_return =>
      obtain ⟨hlt, hm⟩ := stepReturn hmatch
      exact .inr ⟨hlt, rfl, hm⟩

include TRANSF in
theorem transf_initial_states :
    ∀ (source : Mach.state),
    Mach.initial_state prog source →
    ∃ target, Asm.initial_state tprog target ∧ match_states prog source target := by
  intro source hinit
  cases hinit with
  | initial_state_intro block memory hmem hsymbol =>
      let target : Asm.state := .State
        (Asm.Regset.set .RSP Values.Vnullptr
          (Asm.Regset.set .RA Values.Vnullptr
            (Asm.Regset.set .PC (Genv.symbol_address tge tprog.prog_main Ptrofs.zero)
              (Asm.Regset.init .Vundef)))) memory
      refine ⟨target, ?_, ?_⟩
      · exact .initial_state_intro memory (Genv.init_mem_transf_partial TRANSF _ hmem)
      · apply match_states.match_states_call
        · exact match_stack_nil
        · exact Mem.extends_refl _
        · refine ⟨?_, ?_, ?_⟩
          · change Values.Vnullptr = Mach.parent_sp []
            rfl
          · simp only [Mach.parent_sp]
            unfold Values.Vnullptr
            change Values.val.Vlong _ ≠ .Vundef
            simp
          · intro reg
            exact .lessdef_undef _
        · have htargetSymbol :
              Genv.find_symbol tge tprog.prog_main = some block := by
            rw [Linking.match_program_main TRANSF, symbols_preserved TRANSF]
            exact hsymbol
          simp [target, Asm.Regset.set,
            Genv.symbol_address, htargetSymbol]
        · change Values.Vnullptr = Mach.parent_ra []
          rfl

theorem transf_final_states :
    ∀ (source : Mach.state) (target : Asm.state) (result : I32),
    match_states prog source target →
    Mach.final_state source result →
    Asm.final_state target result := by
  intro source target result hmatch hfinal
  cases hfinal with
  | final_state_intro regs memory reg result hloc hresult =>
      cases hmatch with
      | match_states_return hstack hext hagree hpc =>
          apply Asm.final_state.final_state_intro
          · exact hpc
          · have hreg : reg = .AX := by
              change (if Archi.ptr64 then Conventions1.loc_result_64
                AST.signature_main else Conventions1.loc_result_32 AST.signature_main) =
                .One reg at hloc
              change (.One .AX : AST.rpair Machregs.mreg) = .One reg at hloc
              cases hloc
              rfl
            subst reg
            have hvalue := hagree.agree_mregs .AX
            rw [hresult] at hvalue
            exact lessdefEqOfDefined (by simp) hvalue

include TRANSF hS in
theorem transf_program_correct :
    Smallstep.forward_simulation (Mach.semantics S return_address_offset prog)
      (Asm.semantics S tprog) := by
  apply Smallstep.forward_simulation_star _ _ (fun id => by rw [show Smallstep.symbolenv
    (Asm.semantics S tprog) = Smallstep.symbolenv (Mach.semantics S return_address_offset prog) from senv_preserved_eq TRANSF])
    (match_states prog)
  · exact fun s h => transf_initial_states TRANSF _ h
  · exact fun s1 s2 r h hf => transf_final_states _ _ _ h hf
  · intro s1 t s2 hstep s1' hmatch
    rcases step_simulation TRANSF hS s1 t s2 hstep s1' hmatch with
      ⟨s2', hplus, hmatch'⟩ | h
    · exact .inl ⟨s2', hplus, hmatch'⟩
    · exact .inr h

end PRESERVATION

end CompCert.Asmgenproof

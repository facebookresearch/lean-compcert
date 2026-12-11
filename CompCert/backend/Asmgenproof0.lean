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

import CompCert.x86.Asmgen
import CompCert.common.Values
import CompCert.backend.Mach

-- Lean port of CompCert 3.17 backend/Asmgenproof0.v; differences: see docs/mirror/ADAPTATIONS.md

/-! Correctness proof for Asm generation: machine-independent framework -/

namespace CompCert.Asmgenproof0

-- Rocq: Require Import Coqlib.
-- Rocq: Require Intv.
-- Rocq: Require Import AST.
-- Rocq: Require Import Errors.
-- Rocq: Require Import Integers.
-- Rocq: Require Import Floats.
-- Rocq: Require Import Values.
-- Rocq: Require Import Memory.
-- Rocq: Require Import Globalenvs.
-- Rocq: Require Import Events.
-- Rocq: Require Import Smallstep.
-- Rocq: Require Import Locations.
-- Rocq: Require Import Mach.
-- Rocq: Require Import Asm.
-- Rocq: Require Import Asmgen.
-- Rocq: Require Import Conventions.
open CompCert.Coqlib CompCert.AST CompCert.Errors CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Globalenvs CompCert.Events CompCert.Smallstep CompCert.Locations CompCert.Mach
  CompCert.Asm CompCert.Asmgen CompCert.Conventions

/-! # Processor registers and register states -/

-- Rocq: Global Hint Extern 2 (_ <> _) => congruence: asmgen.

theorem ireg_of_eq :
    ∀ r r', Asmgen.ireg_of r = .OK r' → Asm.preg_of r = .IR r' := by
  intro r r' h
  cases r <;> simp_all [Asmgen.ireg_of, Asm.preg_of, Asmgen.error]

theorem freg_of_eq :
    ∀ r r', Asmgen.freg_of r = .OK r' → Asm.preg_of r = .FR r' := by
  intro r r' h
  cases r <;> simp_all [Asmgen.freg_of, Asm.preg_of, Asmgen.error]

theorem preg_of_injective :
    ∀ r1 r2, Asm.preg_of r1 = Asm.preg_of r2 → r1 = r2 := by
  intro r1 r2 h
  cases r1 <;> cases r2 <;> simp [Asm.preg_of] at h ⊢

@[simp] theorem preg_of_data : ∀ r, Asm.data_preg (Asm.preg_of r) = true := by
  intro r
  cases r <;> rfl
-- Rocq: Global Hint Resolve preg_of_data: asmgen.

theorem data_diff :
    ∀ r r',
    Asm.data_preg r = true → Asm.data_preg r' = false → r ≠ r' := by
  intro r r' h h' heq
  subst heq
  simp_all
-- Rocq: Global Hint Resolve data_diff: asmgen.

theorem preg_of_not_SP : ∀ r, Asm.preg_of r ≠ .RSP := by
  intro r
  cases r <;> simp [Asm.preg_of, Asm.preg.RSP]

theorem preg_of_not_PC : ∀ r, Asm.preg_of r ≠ .PC := fun r =>
  data_diff _ _ (preg_of_data r) rfl

-- Rocq: Global Hint Resolve preg_of_not_SP preg_of_not_PC: asmgen.

@[simp] theorem nextinstr_pc :
    ∀ rs, Asm.nextinstr rs .PC = Values.Val.offset_ptr (rs .PC) Ptrofs.one := by
  intro rs
  simp [Asm.nextinstr]

theorem nextinstr_inv :
    ∀ r rs, r ≠ .PC → Asm.nextinstr rs r = rs r := by
  intro r rs h
  simp [Asm.nextinstr, h]

theorem nextinstr_inv1 :
    ∀ r rs, Asm.data_preg r = true → Asm.nextinstr rs r = rs r := fun _r rs h =>
  nextinstr_inv _ rs (data_diff _ _ h rfl)

theorem nextinstr_set_preg :
    ∀ rs m v,
    Asm.nextinstr (Asm.Regset.set (Asm.preg_of m) v rs) .PC = Values.Val.offset_ptr (rs .PC) Ptrofs.one := by
  intro rs m v
  rw [nextinstr_pc, Asm.Regset.getSetOther (preg_of_not_PC m).symm]

theorem undef_regs_other :
    ∀ (r : Asm.preg) (rl : List Asm.preg) rs,
    (∀ r', r' ∈ rl → r ≠ r') →
    Asm.undef_regs rl rs r = rs r := by
  intro r rl rs h
  induction rl generalizing rs with
  | nil => rfl
  | cons head tail ih =>
      rw [Asm.undef_regs, ih]
      · exact Asm.Regset.getSetOther (h head (by simp)) _ _
      · intro r' hr'
        exact h r' (by simp [hr'])

def preg_notin (r : Asm.preg) : List Machregs.mreg → Prop
  | [] => True
  | [r1] => r ≠ Asm.preg_of r1
  | r1 :: rl => r ≠ Asm.preg_of r1 ∧ preg_notin r rl

theorem preg_notin_charact :
    ∀ r rl,
    preg_notin r rl ↔ (∀ mr, mr ∈ rl → r ≠ Asm.preg_of mr) := by
  intro r rl
  induction rl with
  | nil => simp [preg_notin]
  | cons head tail ih =>
      cases tail with
      | nil => simp [preg_notin]
      | cons next tail => simp [preg_notin, ih]

theorem undef_regs_other_2 :
    ∀ r rl rs,
    preg_notin r rl →
    Asm.undef_regs (List.map Asm.preg_of rl) rs r = rs r := by
  intro r rl rs h
  apply undef_regs_other
  intro r' hr'
  obtain ⟨mr, hmr, rfl⟩ := List.mem_map.mp hr'
  exact (preg_notin_charact r rl).mp h mr hmr

/-! # Agreement between Mach registers and processor registers -/

structure agree (ms : Mach.regset) (sp : Values.val) (rs : Asm.regset) : Prop where
  mkagree ::
  agree_sp : rs .RSP = sp
  agree_sp_def : sp ≠ .Vundef
  agree_mregs : ∀ r : Machregs.mreg, Values.Val.lessdef (ms r) (rs (Asm.preg_of r))

theorem preg_val :
    ∀ ms sp rs r, agree ms sp rs → Values.Val.lessdef (ms r) (rs (Asm.preg_of r)) :=
  fun _ _ _ r h => h.agree_mregs r

theorem preg_vals :
    ∀ ms sp rs, agree ms sp rs →
    ∀ l, Values.Val.lessdef_list (List.map ms l) (List.map rs (List.map Asm.preg_of l)) := by
  intro ms sp rs h l
  induction l with
  | nil => exact .lessdef_list_nil
  | cons head tail ih => exact .lessdef_list_cons (h.agree_mregs head) ih

theorem sp_val : ∀ ms sp rs, agree ms sp rs → sp = rs .RSP := fun _ _ _ h => h.agree_sp.symm

theorem ireg_val :
    ∀ ms sp rs r r',
    agree ms sp rs →
    Asmgen.ireg_of r = .OK r' →
    Values.Val.lessdef (ms r) (rs (.IR r')) := by
  intro ms sp rs r r' h h'
  rw [← ireg_of_eq _ _ h']
  exact preg_val _ _ _ r h

theorem freg_val :
    ∀ ms sp rs r r',
    agree ms sp rs →
    Asmgen.freg_of r = .OK r' →
    Values.Val.lessdef (ms r) (rs (.FR r')) := by
  intro ms sp rs r r' h h'
  rw [← freg_of_eq _ _ h']
  exact preg_val _ _ _ r h

theorem agree_exten :
    ∀ ms sp rs rs',
    agree ms sp rs →
    (∀ r, Asm.data_preg r = true → rs' r = rs r) →
    agree ms sp rs' := by
  intro ms sp rs rs' h h'
  refine ⟨?_, h.agree_sp_def, ?_⟩
  · rw [h' _ rfl]
    exact h.agree_sp
  · intro r
    rw [h' _ (preg_of_data r)]
    exact h.agree_mregs r

/-- Preservation of register agreement under various assignments. -/
theorem agree_set_mreg :
    ∀ ms sp rs r v rs',
    agree ms sp rs →
    Values.Val.lessdef v (rs' (Asm.preg_of r)) →
    (∀ r', Asm.data_preg r' = true → r' ≠ Asm.preg_of r → rs' r' = rs r') →
    agree (Mach.Regmap.set r v ms) sp rs' := by
  intro ms sp rs r v rs' h hv hother
  refine ⟨?_, h.agree_sp_def, ?_⟩
  · rw [hother _ rfl (preg_of_not_SP r).symm]
    exact h.agree_sp
  · intro r0
    by_cases heq : r0 = r
    · subst r0
      simpa using hv
    · rw [Mach.Regset.getSetOther heq, hother _ (preg_of_data r0)
        (fun hp => heq (preg_of_injective _ _ hp))]
      exact h.agree_mregs r0

theorem agree_set_mreg_parallel :
    ∀ ms sp rs r v v',
    agree ms sp rs →
    Values.Val.lessdef v v' →
    agree (Mach.Regmap.set r v ms) sp (Asm.Regset.set (Asm.preg_of r) v' rs) :=
  fun _ _ _ _ _ _ h hv =>
  agree_set_mreg _ _ _ _ _ _ h (by simpa using hv) (fun _ _ hne => Asm.Regset.getSetOther hne _ _)

theorem agree_set_other :
    ∀ ms sp rs r v,
    agree ms sp rs →
    Asm.data_preg r = false →
    agree ms sp (Asm.Regset.set r v rs) := fun _ _ _ _ _ h hdata =>
  agree_exten _ _ _ _ h (fun _ hr => Asm.Regset.getSetOther (data_diff _ _ hr hdata) _ _)

theorem agree_nextinstr :
    ∀ ms sp rs,
    agree ms sp rs → agree ms sp (Asm.nextinstr rs) := fun _ _ _ h => agree_set_other _ _ _ _ _ h rfl

theorem agree_set_pair :
    ∀ sp (p : AST.rpair Machregs.mreg) v v' ms rs,
    agree ms sp rs →
    Values.Val.lessdef v v' →
    agree (Mach.set_pair p v ms) sp (Asm.set_pair ((AST.map_rpair Asm.preg_of p)) v' rs) := by
  intro sp p v v' ms rs h hv
  cases p with
  | One reg => exact agree_set_mreg_parallel _ _ _ _ _ _ h hv
  | Twolong hi lo =>
      exact agree_set_mreg_parallel _ _ _ _ _ _
        (agree_set_mreg_parallel _ _ _ _ _ _ h (by cases hv <;> simp [Values.Val.hiword] <;> constructor))
        (by cases hv <;> simp [Values.Val.loword] <;> constructor)

theorem agree_undef_nondata_regs :
    ∀ ms sp (rl : List Asm.preg) rs,
    agree ms sp rs →
    (∀ r, r ∈ rl → Asm.data_preg r = false) →
    agree ms sp (Asm.undef_regs rl rs) := by
  intro ms sp rl rs h hnondata
  induction rl generalizing rs with
  | nil => exact h
  | cons head tail ih =>
      apply ih
      · exact agree_set_other _ _ _ _ _ h (hnondata head (by simp))
      · intro r hr
        exact hnondata r (by simp [hr])

theorem agree_undef_regs :
    ∀ ms sp rl rs rs',
    agree ms sp rs →
    (∀ r', Asm.data_preg r' = true → preg_notin r' rl → rs' r' = rs r') →
    agree (Mach.undef_regs rl ms) sp rs' := by
  intro ms sp rl rs rs' h hpreserve
  refine ⟨?_, h.agree_sp_def, ?_⟩
  · rw [hpreserve]
    · exact h.agree_sp
    · rfl
    · exact (preg_notin_charact _ _).mpr fun mr _ => (preg_of_not_SP mr).symm
  · intro r
    by_cases hmem : r ∈ rl
    · rw [Mach.undef_regs_same r rl ms hmem]
      exact .lessdef_undef _
    · rw [Mach.undef_regs_other r rl ms hmem, hpreserve]
      · exact h.agree_mregs r
      · exact preg_of_data r
      · exact (preg_notin_charact _ _).mpr fun mr hmr heq =>
          hmem (preg_of_injective _ _ heq ▸ hmr)

theorem agree_undef_regs2 :
    ∀ ms sp rl rs rs',
    agree (Mach.undef_regs rl ms) sp rs →
    (∀ r', Asm.data_preg r' = true → preg_notin r' rl → rs' r' = rs r') →
    agree (Mach.undef_regs rl ms) sp rs' := by
  intro ms sp rl rs rs' h hpreserve
  refine ⟨?_, h.agree_sp_def, ?_⟩
  · rw [hpreserve]
    · exact h.agree_sp
    · rfl
    · exact (preg_notin_charact _ _).mpr fun mr _ => (preg_of_not_SP mr).symm
  · intro r
    by_cases hmem : r ∈ rl
    · rw [Mach.undef_regs_same r rl ms hmem]
      exact .lessdef_undef _
    · rw [hpreserve]
      · exact h.agree_mregs r
      · exact preg_of_data r
      · exact (preg_notin_charact _ _).mpr fun mr hmr heq =>
          hmem (preg_of_injective _ _ heq ▸ hmr)

theorem agree_set_undef_mreg :
    ∀ ms sp rs r v rl rs',
    agree ms sp rs →
    Values.Val.lessdef v (rs' (Asm.preg_of r)) →
    (∀ r', Asm.data_preg r' = true → r' ≠ Asm.preg_of r → preg_notin r' rl → rs' r' = rs r') →
    agree (Mach.Regmap.set r v (Mach.undef_regs rl ms)) sp rs' := by
  intro ms sp rs r v rl rs' h hv hother
  apply agree_set_mreg _ _ (Asm.Regset.set (Asm.preg_of r) (rs (Asm.preg_of r)) rs') _ _ _ _ hv
  · intro r' _ hne
    exact (Asm.Regset.getSetOther hne _ _).symm
  · apply agree_undef_regs _ _ _ _ _ h
    intro r' hdata hnotin
    by_cases heq : r' = Asm.preg_of r
    · subst r'
      simp
    · rw [Asm.Regset.getSetOther heq]
      exact hother r' hdata heq hnotin

theorem agree_undef_caller_save_regs :
    ∀ ms sp rs,
    agree ms sp rs →
    agree (Mach.undef_caller_save_regs ms) sp (Asm.undef_caller_save_regs rs) := by
  intro ms sp rs h
  refine ⟨?_, h.agree_sp_def, ?_⟩
  · simp [Asm.undef_caller_save_regs]
    exact h.agree_sp
  · intro reg
    cases reg <;>
      simp [Mach.undef_caller_save_regs, Asm.undef_caller_save_regs,
        Machregs.all_mregs, Conventions1.is_callee_save, Asm.preg_of] <;>
      first | exact h.agree_mregs _ | exact .lessdef_undef _

theorem agree_change_sp :
    ∀ ms sp rs sp',
    agree ms sp rs → sp' ≠ .Vundef →
    agree ms sp' (Asm.Regset.set .RSP sp' rs) := by
  intro ms sp rs sp' h hsp'
  refine ⟨by simp, hsp', ?_⟩
  intro r
  rw [Asm.Regset.getSetOther (preg_of_not_SP r)]
  exact h.agree_mregs r

/-- Connection between Mach and Asm calling conventions for external
    functions. -/
theorem extcall_arg_match :
    ∀ ms sp rs m m' l v,
    agree ms sp rs →
    Mem.extends m m' →
    Mach.extcall_arg ms m sp l v →
    ∃ v', Asm.extcall_arg rs m' l v' ∧ Values.Val.lessdef v v' := by
  intro ms sp rs m m' l v h hext harg
  cases harg with
  | extcall_arg_reg r => exact ⟨_, .extcall_arg_reg r, preg_val _ _ _ r h⟩
  | extcall_arg_stack ofs ty value hload =>
      obtain ⟨v', hload', hv⟩ :=
        Mem.loadv_extends _ _ _ _ _ _ hext hload (by rw [sp_val _ _ _ h]; exact .lessdef_refl _)
      exact ⟨v', .extcall_arg_stack ofs ty _ v' rfl hload', hv⟩

theorem extcall_arg_pair_match :
    ∀ ms sp rs m m' p v,
    agree ms sp rs →
    Mem.extends m m' →
    Mach.extcall_arg_pair ms m sp p v →
    ∃ v', Asm.extcall_arg_pair rs m' p v' ∧ Values.Val.lessdef v v' := by
  intro ms sp rs m m' p v h hext harg
  cases harg with
  | extcall_arg_one loc value harg =>
      obtain ⟨v', hv', hv⟩ := extcall_arg_match _ _ _ _ _ _ _ h hext harg
      exact ⟨v', .extcall_arg_one _ _ hv', hv⟩
  | extcall_arg_twolong hi lo vhi vlo hhi hlo =>
      obtain ⟨v1, A1, B1⟩ := extcall_arg_match _ _ _ _ _ _ _ h hext hhi
      obtain ⟨v2, A2, B2⟩ := extcall_arg_match _ _ _ _ _ _ _ h hext hlo
      exact ⟨_, .extcall_arg_twolong _ _ _ _ A1 A2, Values.Val.longofwords_lessdef _ _ _ _ B1 B2⟩

theorem extcall_args_match :
    ∀ ms sp rs m m', agree ms sp rs → Mem.extends m m' →
    ∀ ll vl,
    list_forall2 (Mach.extcall_arg_pair ms m sp) ll vl →
    ∃ vl', list_forall2 (Asm.extcall_arg_pair rs m') ll vl' ∧ Values.Val.lessdef_list vl vl' := by
  intro ms sp rs m m' h hext ll vl hargs
  induction hargs with
  | list_forall2_nil => exact ⟨[], .list_forall2_nil, .lessdef_list_nil⟩
  | list_forall2_cons _ _ _ _ harg _ ih =>
      obtain ⟨v1', A, B⟩ := extcall_arg_pair_match _ _ _ _ _ _ _ h hext harg
      obtain ⟨vl', C, D⟩ := ih
      exact ⟨v1' :: vl', .list_forall2_cons _ _ _ _ A C, .lessdef_list_cons B D⟩

theorem extcall_arguments_match :
    ∀ ms m m' sp rs sg args,
    agree ms sp rs → Mem.extends m m' →
    Mach.extcall_arguments ms m sp sg args →
    ∃ args', Asm.extcall_arguments rs m' sg args' ∧ Values.Val.lessdef_list args args' :=
  fun _ _ _ _ _ _ _ h hext hargs =>
  extcall_args_match _ _ _ _ _ h hext _ _ hargs

/-- Translation of arguments and results to builtins. -/
theorem builtin_arg_match :
    ∀ ge (rs : Asm.regset) sp m a v,
    Events.eval_builtin_arg ge (fun r => rs (Asm.preg_of r)) sp m a v →
    Events.eval_builtin_arg ge rs sp m (AST.map_builtin_arg Asm.preg_of a) v := by
  intro ge rs sp m a v h
  induction h with
  | eval_BA x => exact .eval_BA _
  | eval_BA_int n => exact .eval_BA_int n
  | eval_BA_long n => exact .eval_BA_long n
  | eval_BA_float n => exact .eval_BA_float n
  | eval_BA_single n => exact .eval_BA_single n
  | eval_BA_loadstack chunk ofs v hload => exact .eval_BA_loadstack _ _ _ hload
  | eval_BA_addrstack ofs => exact .eval_BA_addrstack _
  | eval_BA_loadglobal chunk id ofs v hload => exact .eval_BA_loadglobal _ _ _ _ hload
  | eval_BA_addrglobal id ofs => exact .eval_BA_addrglobal _ _
  | eval_BA_splitlong hi lo vhi vlo _ _ ihHi ihLo =>
      exact .eval_BA_splitlong _ _ _ _ ihHi ihLo
  | eval_BA_addptr left right vl vr _ _ ihl ihr =>
      exact .eval_BA_addptr _ _ _ _ ihl ihr

theorem builtin_args_match :
    ∀ ge ms sp rs m m', agree ms sp rs → Mem.extends m m' →
    ∀ al vl, Events.eval_builtin_args ge ms sp m al vl →
    ∃ vl', Events.eval_builtin_args ge rs sp m' (List.map (AST.map_builtin_arg Asm.preg_of) al) vl'
           ∧ Values.Val.lessdef_list vl vl' := by
  intro ge ms sp rs m m' h hext al vl hargs
  induction hargs with
  | list_forall2_nil => exact ⟨[], .list_forall2_nil, .lessdef_list_nil⟩
  | list_forall2_cons a v al vl harg _ ih =>
      obtain ⟨v1', A, B⟩ := Events.eval_builtin_arg_lessdef (e2 := fun r => rs (Asm.preg_of r))
        (fun r => preg_val _ _ _ r h) hext _ _ harg
      obtain ⟨vl', C, D⟩ := ih
      exact ⟨v1' :: vl', .list_forall2_cons _ _ _ _ (builtin_arg_match _ _ _ _ _ _ A) C, .lessdef_list_cons B D⟩

theorem agree_set_res :
    ∀ res ms sp rs v v',
    agree ms sp rs →
    Values.Val.lessdef v v' →
    agree (Mach.set_res res v ms) sp (Asm.set_res ((AST.map_builtin_res Asm.preg_of res)) v' rs) := by
  intro res ms sp rs v v' h hv
  induction res generalizing ms rs v v' with
  | BR reg => exact agree_set_mreg_parallel _ _ _ _ _ _ h hv
  | BR_none => exact h
  | BR_splitlong hi lo ihHi ihLo =>
      apply ihLo
      · apply ihHi _ _ _ _ h
        cases hv <;> simp [Values.Val.hiword] <;> constructor
      · cases hv <;> simp [Values.Val.loword] <;> constructor

theorem set_res_other :
    ∀ r (res : AST.builtin_res Machregs.mreg) v rs,
    Asm.data_preg r = false →
    Asm.set_res ((AST.map_builtin_res Asm.preg_of res)) v rs r = rs r := by
  intro r res v rs h
  induction res generalizing rs v with
  | BR reg =>
      apply Asm.Regset.getSetOther
      intro heq
      subst r
      simp at h
  | BR_none => rfl
  | BR_splitlong hi lo ihHi ihLo =>
      simp only [AST.map_builtin_res, Asm.set_res]
      rw [ihLo, ihHi]

/-! # Correspondence between Mach code and Asm code -/

theorem find_instr_in :
    ∀ c pos i,
    Asm.find_instr pos c = some i → i ∈ c := by
  intro c pos i
  induction c generalizing pos with
  | nil => simp [Asm.find_instr]
  | cons head tail ih =>
      intro h
      simp only [Asm.find_instr] at h
      split at h
      · cases h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ h)

/-- The ``code tail'' of an instruction list `c` is the list of instructions
  starting at PC `pos`. -/
inductive code_tail : Int → Asm.code → Asm.code → Prop where
  | code_tail_0 {c} :
      code_tail 0 c c
  | code_tail_S {pos i c1 c2} :
      code_tail pos c1 c2 →
      code_tail (pos + 1) (i :: c1) c2

export code_tail (code_tail_0 code_tail_S)

theorem code_tail_pos : ∀ pos c1 c2, code_tail pos c1 c2 → pos ≥ 0 := by
  intro pos c1 c2 h
  induction h <;> omega

theorem find_instr_tail :
    ∀ c1 i c2 pos,
    code_tail pos c1 (i :: c2) →
    Asm.find_instr pos c1 = some i := by
  intro c1 i c2 pos h
  generalize heq : i :: c2 = suffix at h
  induction h with
  | code_tail_0 =>
      cases heq
      simp [Asm.find_instr]
  | @code_tail_S pos head code suffix h ih =>
      simp only [Asm.find_instr]
      have hpos := code_tail_pos _ _ _ h
      rw [if_neg (by omega : pos + 1 ≠ 0)]
      rw [show pos + 1 - 1 = pos by omega]
      exact ih heq

-- Lean: `list_length_z` (Coqlib) is the length; Rocq proves the facts below by `lia` over
-- `list_length_z_cons`.
private theorem list_length_z_eq {A : Type} (l : List A) : list_length_z l = l.length := by
  induction l with
  | nil => rfl
  | cons _ tl ih => rw [list_length_z_cons, ih]; simp

-- Lean: the exact length of a code tail, used by the bounds below and `code_tail_unique`.
private theorem code_tail_length {pos c1 c2} (h : code_tail pos c1 c2) :
    (c1.length : Int) = pos + c2.length := by
  induction h with
  | code_tail_0 => simp
  | code_tail_S _ ih => simp at ih ⊢; omega

theorem code_tail_bounds_1 :
    ∀ fn ofs c,
    code_tail ofs fn c → 0 ≤ ofs ∧ ofs ≤ list_length_z fn := by
  intro fn ofs c h
  have := code_tail_length h
  have := code_tail_pos _ _ _ h
  rw [list_length_z_eq]
  omega

theorem code_tail_bounds_2 :
    ∀ fn ofs i c,
    code_tail ofs fn (i :: c) → 0 ≤ ofs ∧ ofs < list_length_z fn := by
  intro fn ofs i c h
  have := code_tail_length h
  have := code_tail_pos _ _ _ h
  rw [list_length_z_eq]
  simp at *
  omega

theorem code_tail_next :
    ∀ fn ofs i c,
    code_tail ofs fn (i :: c) →
    code_tail (ofs + 1) fn c := by
  intro fn ofs i c h
  generalize hsuffix : i :: c = suffix at h
  induction h with
  | code_tail_0 =>
      cases hsuffix
      exact code_tail_S code_tail_0
  | code_tail_S _ ih =>
      exact code_tail_S (ih hsuffix)

theorem code_tail_next_int :
    ∀ fn ofs i c,
    list_length_z fn ≤ Ptrofs.max_unsigned →
    code_tail (Ptrofs.unsigned ofs) fn (i :: c) →
    code_tail (Ptrofs.unsigned (Ptrofs.add ofs Ptrofs.one)) fn c := by
  intro fn ofs i c hlen h
  have hbounds := code_tail_bounds_2 _ _ _ _ h
  rw [Ptrofs.add_unsigned, Ptrofs.unsigned_one, Ptrofs.unsigned_repr]
  · exact code_tail_next _ _ _ _ h
  · omega

/-- `transl_code_at_pc pc fb f c ep tf tc` holds if the code pointer `pc` points
  within the Asm code generated by translating Mach function `f`,
  and `tc` is the tail of the generated code at the position corresponding
  to the code pointer `pc`. -/
inductive transl_code_at_pc (ge : Mach.genv) :
    Values.val → Values.block → Mach.function → Mach.code → Bool → Asm.function → Asm.code → Prop where
  | transl_code_at_pc_intro {b ofs f c ep tf tc} :
      Globalenvs.Genv.find_funct_ptr ge b = some (.Internal f) →
      Asmgen.transf_function f = .OK tf →
      Asmgen.transl_code f c ep = .OK tc →
      code_tail (Ptrofs.unsigned ofs) tf.fn_code tc →
      transl_code_at_pc ge (.Vptr b ofs) b f c ep tf tc

export transl_code_at_pc (transl_code_at_pc_intro)

/-! Equivalence between `transl_code` and `transl_code'`. -/

-- Rocq: Local Open Scope error_monad_scope.

theorem transl_code_rec_transl_code :
    ∀ f il ep (k : Asm.code → Errors.res Asm.code),
    Asmgen.transl_code_rec f il ep k = (do let c ← Asmgen.transl_code f il ep; k c) := by
  intro f il ep k
  induction il generalizing ep k with
  | nil => rfl
  | cons instr tail ih =>
      rw [Asmgen.transl_code_rec, ih]
      cases htail : Asmgen.transl_code f tail (Asmgen.it1_is_parent ep instr) with
      | Error msg =>
          simp only [Asmgen.transl_code, htail]
          rfl
      | OK tailCode =>
          cases hinstr : Asmgen.transl_instr f instr ep tailCode <;>
            simp only [Asmgen.transl_code, htail] <;> rfl

theorem transl_code'_transl_code :
    ∀ f il ep,
    Asmgen.transl_code' f il ep = Asmgen.transl_code f il ep := by
  intro f il ep
  rw [Asmgen.transl_code', transl_code_rec_transl_code]
  cases Asmgen.transl_code f il ep <;> rfl

/-! Predictor for return addresses in generated Asm code.

  The `return_address_offset` predicate defined here is used in the
  semantics for Mach to determine the return addresses that are
  stored in activation records. -/

/-- Consider a Mach function `f` and a sequence `c` of Mach instructions
  representing the Mach code that remains to be executed after a
  function call returns.  The predicate `return_address_offset f c ofs`
  holds if `ofs` is the integer offset of the PPC instruction
  following the call in the Asm code obtained by translating the
  code of `f`. Graphically:
<<
     Mach function f    |--------- Mcall ---------|
         Mach code c    |                |--------|
                        |                 \        \
                        |                  \        \
                        |                   \        \
     Asm code           |                    |--------|
     Asm function       |------------- Pcall ---------|

                        <-------- ofs ------->
>>
-/
def return_address_offset (f : Mach.function) (c : Mach.code) (ofs : Ptrofs) : Prop :=
  ∀ tf tc,
    Asmgen.transf_function f = .OK tf →
    Asmgen.transl_code f c false = .OK tc →
    code_tail (Ptrofs.unsigned ofs) tf.fn_code tc

/-- We now show that such an offset always exists if the Mach code `c`
  is a suffix of `f.(fn_code)`.  This holds because the translation
  from Mach to PPC is compositional: each Mach instruction becomes
  zero, one or several PPC instructions, but the order of instructions
  is preserved. -/
theorem is_tail_code_tail : ∀ (c1 c2 : Asm.code), is_tail c1 c2 → ∃ ofs, code_tail ofs c2 c1 := by
  intro c1 c2 h
  induction h with
  | is_tail_refl => exact ⟨0, code_tail_0⟩
  | is_tail_cons i c1 c2 _ ih =>
      obtain ⟨ofs, CT⟩ := ih
      exact ⟨ofs + 1, code_tail_S CT⟩

section RETADDR_EXISTS

variable (transl_instr_tail :
  ∀ f i ep k c, Asmgen.transl_instr f i ep k = .OK c → is_tail k c)
variable (transf_function_inv :
  ∀ f tf, Asmgen.transf_function f = .OK tf →
  ∃ tc, ∃ ep, Asmgen.transl_code f f.fn_code ep = .OK tc ∧ is_tail tc tf.fn_code)
variable (transf_function_len :
  ∀ f tf, Asmgen.transf_function f = .OK tf → list_length_z tf.fn_code ≤ Ptrofs.max_unsigned)

-- Lean: inversion of the monadic `transl_code` of a cons (Rocq's `monadInv`).
private theorem transl_code_cons_inv {f : Mach.function} {i : Mach.instruction}
    {il : Mach.code} {ep : Bool} {tc : Asm.code}
    (h : Asmgen.transl_code f (i :: il) ep = .OK tc) :
    ∃ tc1, Asmgen.transl_code f il (Asmgen.it1_is_parent ep i) = .OK tc1 ∧
      Asmgen.transl_instr f i ep tc1 = .OK tc := by
  simp only [Asmgen.transl_code] at h
  cases h1 : Asmgen.transl_code f il (Asmgen.it1_is_parent ep i) with
  | Error msg => rw [h1] at h; cases h
  | OK tc1 => rw [h1] at h; exact ⟨tc1, rfl, h⟩

include transl_instr_tail in
theorem transl_code_tail :
    ∀ f (c1 c2 : Mach.code), is_tail c1 c2 →
    ∀ tc2 ep2, Asmgen.transl_code f c2 ep2 = .OK tc2 →
    ∃ tc1, ∃ ep1, Asmgen.transl_code f c1 ep1 = .OK tc1 ∧ is_tail tc1 tc2 := by
  intro f c1 c2 h
  induction h with
  | is_tail_refl => intro tc2 ep2 h; exact ⟨tc2, ep2, h, is_tail_refl _⟩
  | is_tail_cons i c1 c2 _ ih =>
      intro tc2 ep2 htr
      obtain ⟨x, hx, hi⟩ := transl_code_cons_inv htr
      obtain ⟨tc1, ep1, A, B⟩ := ih x _ hx
      exact ⟨tc1, ep1, A, is_tail_trans _ _ B _ (transl_instr_tail _ _ _ _ _ hi)⟩

include transl_instr_tail transf_function_inv transf_function_len in
theorem return_address_exists :
    ∀ f sg ros (c : Mach.code), is_tail (.Mcall sg ros :: c) f.fn_code →
    ∃ ra, return_address_offset f c ra := by
  intro f sg ros c h
  cases TF : Asmgen.transf_function f with
  | OK tf =>
      obtain ⟨tc1, ep1, TR1, TL1⟩ := transf_function_inv _ _ TF
      obtain ⟨tc2, ep2, TR2, TL2⟩ :=
        transl_code_tail transl_instr_tail _ _ _ h _ _ TR1
      obtain ⟨x, hx, hi⟩ := transl_code_cons_inv TR2
      have TL3 : is_tail x tf.fn_code :=
        is_tail_trans _ _ (is_tail_trans _ _ (transl_instr_tail _ _ _ _ _ hi) _ TL2) _ TL1
      obtain ⟨ofs, CT⟩ := is_tail_code_tail _ _ TL3
      refine ⟨Ptrofs.repr ofs, ?_⟩
      intro tf' tc' htf' htc'
      rw [TF] at htf'
      cases htf'
      simp only [Asmgen.it1_is_parent] at hx
      rw [hx] at htc'
      cases htc'
      have hb := code_tail_bounds_1 _ _ _ CT
      have hlen := transf_function_len _ _ TF
      have hunsigned : Ptrofs.unsigned (Ptrofs.repr ofs) = ofs := by
        have hmaxConst : Ptrofs.max_unsigned = 18446744073709551615 := by decide
        have hbound : ofs ≤ 18446744073709551615 := by omega
        simp only [Ptrofs.unsigned, Ptrofs.repr, Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt]
        have hmod : ofs % (18446744073709551616 : Int) = ofs :=
          Int.emod_eq_of_lt hb.1 (by omega)
        have hpow : ((↑((2 : Nat) ^ 64) : Int)) = 18446744073709551616 := by decide
        rw [hpow, hmod]
        omega
      rw [hunsigned]
      exact CT
  | Error msg =>
      refine ⟨Ptrofs.zero, ?_⟩
      intro tf tc htf _
      rw [TF] at htf
      cases htf

end RETADDR_EXISTS

theorem code_tail_no_bigger :
    ∀ pos c1 c2, code_tail pos c1 c2 → c2.length ≤ c1.length := by
  intro pos c1 c2 h
  induction h with
  | code_tail_0 => exact Nat.le_refl _
  | code_tail_S _ ih => simp; omega

theorem code_tail_unique :
    ∀ fn c pos pos',
    code_tail pos fn c → code_tail pos' fn c → pos = pos' := by
  intro fn c pos pos' h h'
  have hlen := code_tail_length h
  have hlen' := code_tail_length h'
  omega

theorem return_address_offset_correct :
    ∀ ge b ofs fb f c tf tc ofs',
    transl_code_at_pc ge (.Vptr b ofs) fb f c false tf tc →
    return_address_offset f c ofs' →
    ofs' = ofs := by
  intro ge b ofs fb f c tf tc ofs' h h'
  cases h with
  | transl_code_at_pc_intro hfind htrans hcode htail =>
      have heq := code_tail_unique _ _ _ _ htail (h' tf tc htrans hcode)
      apply BitVec.eq_of_toNat_eq
      change (ofs.toNat : Int) = (ofs'.toNat : Int) at heq
      exact Int.ofNat_inj.mp heq.symm

/-- The `find_label` function returns the code tail starting at the
  given label.  A connection with `code_tail` is then established. -/
def find_label (lbl : Asm.label) : Asm.code → Option Asm.code
  | [] => none
  | instr :: c' => if Asm.is_label lbl instr then some c' else find_label lbl c'

theorem label_pos_code_tail :
    ∀ lbl c pos c',
    find_label lbl c = some c' →
    ∃ pos',
       Asm.label_pos lbl pos c = some pos'
    ∧ code_tail (pos' - pos) c c'
    ∧ pos < pos' ∧ pos' ≤ pos + list_length_z c := by
  intro lbl c pos c' h
  induction c generalizing pos c' with
  | nil => simp [find_label] at h
  | cons a c ih =>
      simp only [find_label] at h
      by_cases hlabel : Asm.is_label lbl a = true
      · rw [hlabel] at h
        cases h
        refine ⟨pos + 1, by simp [Asm.label_pos, hlabel], ?_, by omega, ?_⟩
        · rw [show pos + 1 - pos = 0 + 1 by omega]
          exact code_tail_S code_tail_0
        · rw [list_length_z_cons]
          have := list_length_z_pos c
          omega
      · have hlabel' : Asm.is_label lbl a = false := Bool.eq_false_iff.mpr hlabel
        rw [hlabel'] at h
        obtain ⟨pos', A, B, C⟩ := ih (pos + 1) _ h
        refine ⟨pos', by simpa [Asm.label_pos, hlabel'] using A, ?_, by omega, ?_⟩
        · rw [show pos' - pos = (pos' - (pos + 1)) + 1 by omega]
          exact code_tail_S B
        · rw [list_length_z_cons]
          omega

/-- Helper lemmas to reason about
- the "code is tail of" property
- correct translation of labels. -/
def tail_nolabel (k c : Asm.code) : Prop :=
  is_tail k c ∧ ∀ lbl, find_label lbl c = find_label lbl k

theorem tail_nolabel_refl : ∀ c, tail_nolabel c c := fun c =>
  ⟨is_tail_refl c, fun _ => rfl⟩

theorem tail_nolabel_trans :
    ∀ c1 c2 c3, tail_nolabel c2 c3 → tail_nolabel c1 c2 → tail_nolabel c1 c3 := by
  intro c1 c2 c3 h h'
  refine ⟨is_tail_trans _ _ h'.1 _ h.1, ?_⟩
  intro lbl
  rw [h.2, h'.2]

def nolabel (i : Asm.instruction) : Prop :=
  match i with
  | .Plabel _ => False
  | _ => True

-- Rocq: Global Hint Extern 1 (nolabel _) => exact I : labels.

theorem tail_nolabel_cons :
    ∀ i c k,
    nolabel i → tail_nolabel k c → tail_nolabel k (i :: c) := by
  intro i c k hi h
  refine ⟨is_tail_cons i _ _ h.1, ?_⟩
  intro lbl
  have hl : Asm.is_label lbl i = false := by
    cases i with
    | Plabel l => exact hi.elim
    | _ => rfl
  simp only [find_label, hl, Bool.false_eq_true, if_false]
  exact h.2 lbl

-- Rocq: Global Hint Resolve tail_nolabel_refl: labels.

-- Rocq: Ltac TailNoLabel := eauto with labels; match goal with | [ |- tail_nolabel _ (_ :: _) ] => apply tail_nolabel_cons; [auto; exact I | TailNoLabel] | [ H: Error _ = OK _ |- _ ] => discriminate | [ H: assertion_failed = OK _ |- _ ] => discriminate | [ H: OK _ = OK _ |- _ ] => inv H; TailNoLabel | [ H: bind _ _ = OK _ |- _ ] => monadInv H; TailNoLabel | [ H: (if ?x then _ else _) = OK _ |- _ ] => destruct x; TailNoLabel | [ H: match ?x with nil => _ | _ :: _ => _ end = OK _ |- _ ] => destruct x; TailNoLabel | _ => idtac end.

theorem tail_nolabel_find_label :
    ∀ lbl k c, tail_nolabel k c → find_label lbl c = find_label lbl k :=
  fun lbl _ _ h => h.2 lbl

theorem tail_nolabel_is_tail : ∀ k c, tail_nolabel k c → is_tail k c := fun _ _ h => h.1

/-! # Execution of straight-line code -/

section STRAIGHTLINE

-- Lean: `ge` and `fn` are implicit in the lemmas below (Lean infers them from the
-- `exec_straight` hypotheses); the inductive takes them as explicit parameters.
variable {ge : Asm.genv} {fn : Asm.function}

/-- Straight-line code is composed of processor instructions that execute
  in sequence (no branches, no function calls and returns).
  The following inductive predicate relates the machine states
  before and after executing a straight-line sequence of instructions.
  Instructions are taken from the first list instead of being fetched
  from memory. -/
inductive exec_straight (ge : Asm.genv) (fn : Asm.function) :
    Asm.code → Asm.regset → Mem.mem → Asm.code → Asm.regset → Mem.mem → Prop where
  | exec_straight_one {i1 c rs1 m1 rs2 m2} :
      Asm.exec_instr ge fn i1 rs1 m1 = .Next rs2 m2 →
      rs2 .PC = Values.Val.offset_ptr (rs1 .PC) Ptrofs.one →
      exec_straight ge fn (i1 :: c) rs1 m1 c rs2 m2
  | exec_straight_step {i c rs1 m1 rs2 m2 c' rs3 m3} :
      Asm.exec_instr ge fn i rs1 m1 = .Next rs2 m2 →
      rs2 .PC = Values.Val.offset_ptr (rs1 .PC) Ptrofs.one →
      exec_straight ge fn c rs2 m2 c' rs3 m3 →
      exec_straight ge fn (i :: c) rs1 m1 c' rs3 m3

export exec_straight (exec_straight_one exec_straight_step)

theorem exec_straight_trans :
    ∀ c1 rs1 m1 c2 rs2 m2 c3 rs3 m3,
    exec_straight ge fn c1 rs1 m1 c2 rs2 m2 →
    exec_straight ge fn c2 rs2 m2 c3 rs3 m3 →
    exec_straight ge fn c1 rs1 m1 c3 rs3 m3 := by
  intro c1 rs1 m1 c2 rs2 m2 c3 rs3 m3 h1 h2
  induction h1 with
  | exec_straight_one hexec hpc => exact exec_straight_step hexec hpc h2
  | exec_straight_step hexec hpc _ ih => exact exec_straight_step hexec hpc (ih h2)

theorem exec_straight_two :
    ∀ i1 i2 c rs1 m1 rs2 m2 rs3 m3,
    Asm.exec_instr ge fn i1 rs1 m1 = .Next rs2 m2 →
    Asm.exec_instr ge fn i2 rs2 m2 = .Next rs3 m3 →
    rs2 .PC = Values.Val.offset_ptr (rs1 .PC) Ptrofs.one →
    rs3 .PC = Values.Val.offset_ptr (rs2 .PC) Ptrofs.one →
    exec_straight ge fn (i1 :: i2 :: c) rs1 m1 c rs3 m3 :=
  fun _ _ _ _ _ _ _ _ _ h1 h2 hpc1 hpc2 =>
  exec_straight_step h1 hpc1 (exec_straight_one h2 hpc2)

theorem exec_straight_three :
    ∀ i1 i2 i3 c rs1 m1 rs2 m2 rs3 m3 rs4 m4,
    Asm.exec_instr ge fn i1 rs1 m1 = .Next rs2 m2 →
    Asm.exec_instr ge fn i2 rs2 m2 = .Next rs3 m3 →
    Asm.exec_instr ge fn i3 rs3 m3 = .Next rs4 m4 →
    rs2 .PC = Values.Val.offset_ptr (rs1 .PC) Ptrofs.one →
    rs3 .PC = Values.Val.offset_ptr (rs2 .PC) Ptrofs.one →
    rs4 .PC = Values.Val.offset_ptr (rs3 .PC) Ptrofs.one →
    exec_straight ge fn (i1 :: i2 :: i3 :: c) rs1 m1 c rs4 m4 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 hpc1 hpc2 hpc3 =>
  exec_straight_step h1 hpc1 (exec_straight_two _ _ _ _ _ _ _ _ _ h2 h3 hpc2 hpc3)

/-- The following lemmas show that straight-line executions
  (predicate `exec_straight`) correspond to correct Asm executions. -/
-- Lean: `S` is the port's external-call specification, an argument of `Asm.Step`.
theorem exec_straight_steps_1 {S : ExtSpec} :
    ∀ c rs m c' rs' m',
    exec_straight ge fn c rs m c' rs' m' →
    list_length_z fn.fn_code ≤ Ptrofs.max_unsigned →
    ∀ b ofs,
    rs .PC = .Vptr b ofs →
    Globalenvs.Genv.find_funct_ptr ge b = some (.Internal fn) →
    code_tail (Ptrofs.unsigned ofs) fn.fn_code c →
    Smallstep.plus (Asm.step S) ge (.State rs m) Events.E0 (.State rs' m') := by
  intro c rs m c' rs' m' h hlen b ofs hpc hfind hcode
  induction h generalizing b ofs with
  | exec_straight_one hexec _ =>
      apply Smallstep.plus_one
      exact .exec_step_internal b ofs fn _ _ _ _ _ hpc hfind (find_instr_tail _ _ _ _ hcode) hexec
  | @exec_straight_step i c rs1 m1 rs2 m2 c' rs3 m3 hexec hnext _ ih =>
      have hone : Asm.step S ge (.State rs1 m1) Events.E0 (.State rs2 m2) :=
        .exec_step_internal b ofs fn i rs1 rs2 m1 m2 hpc hfind (find_instr_tail _ _ _ _ hcode) hexec
      have hnextPc : rs2 .PC = .Vptr b (Ptrofs.add ofs Ptrofs.one) := by
        rw [hnext, hpc]
        rfl
      have hrest := ih _ _ hnextPc hfind (code_tail_next_int _ _ _ _ hlen hcode)
      exact Smallstep.plus_left hone (Smallstep.plus_star _ _ _ _ hrest) rfl

-- Lean: the form of `exec_straight_steps_2` without its `find_funct_ptr` hypothesis (unused by the
-- proof), as the previous port stated it (`execStraightEndPc`); `exec_straight_at` uses it.
theorem exec_straight_steps_2' {c rs m c' rs' m'}
    (h : exec_straight ge fn c rs m c' rs' m')
    (hlen : list_length_z fn.fn_code ≤ Ptrofs.max_unsigned)
    {b ofs} (hpc : rs .PC = .Vptr b ofs)
    (hcode : code_tail (Ptrofs.unsigned ofs) fn.fn_code c) :
    ∃ ofs', rs' .PC = .Vptr b ofs' ∧ code_tail (Ptrofs.unsigned ofs') fn.fn_code c' := by
  induction h generalizing b ofs with
  | exec_straight_one _ hnext =>
      refine ⟨Ptrofs.add ofs Ptrofs.one, ?_, code_tail_next_int _ _ _ _ hlen hcode⟩
      rw [hnext, hpc]
      rfl
  | @exec_straight_step i c rs1 m1 rs2 m2 c' rs3 m3 _ hnext _ ih =>
      have hnextPc : rs2 .PC = Values.val.Vptr b (Ptrofs.add ofs Ptrofs.one) := by
        rw [hnext, hpc]
        rfl
      exact ih hnextPc (code_tail_next_int _ _ _ _ hlen hcode)

theorem exec_straight_steps_2 :
    ∀ c rs m c' rs' m',
    exec_straight ge fn c rs m c' rs' m' →
    list_length_z fn.fn_code ≤ Ptrofs.max_unsigned →
    ∀ b ofs,
    rs .PC = .Vptr b ofs →
    Globalenvs.Genv.find_funct_ptr ge b = some (.Internal fn) →
    code_tail (Ptrofs.unsigned ofs) fn.fn_code c →
    ∃ ofs',
       rs' .PC = .Vptr b ofs'
    ∧ code_tail (Ptrofs.unsigned ofs') fn.fn_code c' :=
  fun _ _ _ _ _ _ h hlen _ _ hpc _hfind hcode =>
  exec_straight_steps_2' h hlen hpc hcode

/-- A variant that supports zero steps of execution -/
inductive exec_straight_opt (ge : Asm.genv) (fn : Asm.function) :
    Asm.code → Asm.regset → Mem.mem → Asm.code → Asm.regset → Mem.mem → Prop where
  | exec_straight_opt_refl {c rs m} :
      exec_straight_opt ge fn c rs m c rs m
  | exec_straight_opt_intro {c1 rs1 m1 c2 rs2 m2} :
      exec_straight ge fn c1 rs1 m1 c2 rs2 m2 →
      exec_straight_opt ge fn c1 rs1 m1 c2 rs2 m2

export exec_straight_opt (exec_straight_opt_refl exec_straight_opt_intro)

theorem exec_straight_opt_left :
    ∀ c3 rs3 m3 c1 rs1 m1 c2 rs2 m2,
    exec_straight ge fn c1 rs1 m1 c2 rs2 m2 →
    exec_straight_opt ge fn c2 rs2 m2 c3 rs3 m3 →
    exec_straight ge fn c1 rs1 m1 c3 rs3 m3 := by
  intro c3 rs3 m3 c1 rs1 m1 c2 rs2 m2 h1 h2
  cases h2 with
  | exec_straight_opt_refl => exact h1
  | exec_straight_opt_intro h => exact exec_straight_trans _ _ _ _ _ _ _ _ _ h1 h

theorem exec_straight_opt_right :
    ∀ c3 rs3 m3 c1 rs1 m1 c2 rs2 m2,
    exec_straight_opt ge fn c1 rs1 m1 c2 rs2 m2 →
    exec_straight ge fn c2 rs2 m2 c3 rs3 m3 →
    exec_straight ge fn c1 rs1 m1 c3 rs3 m3 := by
  intro c3 rs3 m3 c1 rs1 m1 c2 rs2 m2 h1 h2
  cases h1 with
  | exec_straight_opt_refl => exact h2
  | exec_straight_opt_intro h => exact exec_straight_trans _ _ _ _ _ _ _ _ _ h h2

theorem exec_straight_opt_step :
    ∀ i c rs1 m1 rs2 m2 c' rs3 m3,
    Asm.exec_instr ge fn i rs1 m1 = .Next rs2 m2 →
    rs2 .PC = Values.Val.offset_ptr (rs1 .PC) Ptrofs.one →
    exec_straight_opt ge fn c rs2 m2 c' rs3 m3 →
    exec_straight ge fn (i :: c) rs1 m1 c' rs3 m3 := by
  intro i c rs1 m1 rs2 m2 c' rs3 m3 hexec hpc h
  cases h with
  | exec_straight_opt_refl => exact exec_straight_one hexec hpc
  | exec_straight_opt_intro h => exact exec_straight_step hexec hpc h

theorem exec_straight_opt_step_opt :
    ∀ i c rs1 m1 rs2 m2 c' rs3 m3,
    Asm.exec_instr ge fn i rs1 m1 = .Next rs2 m2 →
    rs2 .PC = Values.Val.offset_ptr (rs1 .PC) Ptrofs.one →
    exec_straight_opt ge fn c rs2 m2 c' rs3 m3 →
    exec_straight_opt ge fn (i :: c) rs1 m1 c' rs3 m3 :=
  fun _ _ _ _ _ _ _ _ _ hexec hpc h =>
  exec_straight_opt_intro (exec_straight_opt_step _ _ _ _ _ _ _ _ _ hexec hpc h)

end STRAIGHTLINE

/-! # Properties of the Mach call stack -/

section MATCH_STACK

-- Lean: `ge` is implicit in the lemmas below (inferred from the `match_stack` hypotheses);
-- the inductive takes it as an explicit parameter.
variable {ge : Mach.genv}

inductive match_stack (ge : Mach.genv) : List Mach.stackframe → Prop where
  | match_stack_nil :
      match_stack ge []
  | match_stack_cons {fb sp ra c s f tf tc} :
      Globalenvs.Genv.find_funct_ptr ge fb = some (.Internal f) →
      transl_code_at_pc ge ra fb f c false tf tc →
      sp ≠ .Vundef →
      match_stack ge s →
      match_stack ge (.Stackframe fb sp ra c :: s)

export match_stack (match_stack_nil match_stack_cons)

theorem parent_sp_def : ∀ s, match_stack ge s → Mach.parent_sp s ≠ .Vundef := by
  intro s h
  cases h with
  | match_stack_nil =>
      simp only [Mach.parent_sp]
      unfold Values.Vnullptr
      change Values.val.Vlong _ ≠ .Vundef
      simp
  | match_stack_cons _ _ hsp _ => simpa [Mach.parent_sp] using hsp

theorem parent_ra_def : ∀ s, match_stack ge s → Mach.parent_ra s ≠ .Vundef := by
  intro s h
  cases h with
  | match_stack_nil =>
      simp only [Mach.parent_ra]
      unfold Values.Vnullptr
      change Values.val.Vlong _ ≠ .Vundef
      simp
  | match_stack_cons _ hat _ _ =>
      cases hat
      simp [Mach.parent_ra]

theorem lessdef_parent_sp :
    ∀ s v,
    match_stack ge s → Values.Val.lessdef (Mach.parent_sp s) v → v = Mach.parent_sp s := by
  intro s v hs h
  have hdef := parent_sp_def _ hs
  generalize Mach.parent_sp s = parent at hdef h ⊢
  cases parent <;> cases h <;> simp_all

theorem lessdef_parent_ra :
    ∀ s v,
    match_stack ge s → Values.Val.lessdef (Mach.parent_ra s) v → v = Mach.parent_ra s := by
  intro s v hs h
  have hdef := parent_ra_def _ hs
  generalize Mach.parent_ra s = parent at hdef h ⊢
  cases parent <;> cases h <;> simp_all

end MATCH_STACK

end CompCert.Asmgenproof0

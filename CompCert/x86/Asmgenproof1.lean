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

import CompCert.backend.Asmgenproof0
import CompCert.lean.support.AsmgenTranslOp
import CompCert.common.Values
import CompCert.lean.support.IntegersPort
import CompCert.lib.Floats

-- Lean port of CompCert 3.17 x86/Asmgenproof1.v; differences: see docs/mirror/ADAPTATIONS.md

/-! Correctness proof for x86-64 generation: auxiliary results. -/

namespace CompCert.Asmgenproof1

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import AST Errors Integers Floats Values Memory Globalenvs.
-- Rocq: Require Import Op Locations Conventions Mach Asm.
-- Rocq: Require Import Asmgen Asmgenproof0.
open CompCert.Coqlib CompCert.AST CompCert.Errors CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Globalenvs CompCert.Op CompCert.Locations CompCert.Conventions CompCert.Mach CompCert.Asm
  CompCert.Asmgen CompCert.Asmgenproof0

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

-- Lean: `Asm.eval_addrmode32`/`64` unfolded with `0` and `Wrd.repr` for Rocq's `Int.zero` and
-- `Int.repr` (the form the scripts below compute with).
private theorem evalAddrmode32_unfold (ge : Asm.genv) (a : Asm.addrmode) (rs : Asm.regset) :
    Asm.eval_addrmode32 ge a rs =
      Values.Val.add
        (match a.base with | none => .Vint 0 | some r => rs r)
        (Values.Val.add
          (match a.ofs with
           | none => .Vint 0
           | some (r, scale) =>
               if scale = 1 then rs r
               else Values.Val.mul (rs r) (.Vint (Wrd.repr 32 scale)))
          (match a.const with
           | .inl ofs => .Vint (Wrd.repr 32 ofs)
           | .inr (id, ofs) => Globalenvs.Genv.symbol_address ge id ofs)) := by
  unfold Asm.eval_addrmode32
  congr 2

private theorem evalAddrmode64_unfold (ge : Asm.genv) (a : Asm.addrmode) (rs : Asm.regset) :
    Asm.eval_addrmode64 ge a rs =
      Values.Val.addl
        (match a.base with | none => .Vlong 0 | some r => rs r)
        (Values.Val.addl
          (match a.ofs with
           | none => .Vlong 0
           | some (r, scale) =>
               if scale = 1 then rs r
               else Values.Val.mull (rs r) (.Vlong (Wrd.repr 64 scale)))
          (match a.const with
           | .inl ofs => .Vlong (Wrd.repr 64 ofs)
           | .inr (id, ofs) => Globalenvs.Genv.symbol_address ge id ofs)) := by
  unfold Asm.eval_addrmode64
  congr 2

-- Rocq: Local Open Scope error_monad_scope.

/-! # Correspondence between Mach registers and x86 registers -/

theorem agree_nextinstr_nf :
    ∀ ms sp rs,
    agree ms sp rs →
    agree ms sp (Asm.nextinstr_nf rs) := by
  intro ms sp rs h
  apply agree_nextinstr
  apply agree_undef_nondata_regs _ _ _ _ h
  intro r hr
  simp at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

/-! Useful properties of the PC register. -/

theorem nextinstr_nf_inv :
    ∀ (r : Asm.preg) (rs : Asm.regset),
    (match r with | .PC | .CR _ => False | _ => True) →
    Asm.nextinstr_nf rs r = rs r := by
  intro r rs h
  cases r <;> simp_all [Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]

theorem nextinstr_nf_inv1 :
    ∀ (r : Asm.preg) (rs : Asm.regset),
    Asm.data_preg r = true →
    Asm.nextinstr_nf rs r = rs r := by
  intro r rs h
  cases r <;> simp_all [Asm.data_preg, Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]

theorem nextinstr_nf_set_preg :
    ∀ (rs : Asm.regset) (m : Machregs.mreg) (v : Values.val),
    Asm.nextinstr_nf (Asm.Regset.set (Asm.preg_of m) v rs) .PC =
      Values.Val.offset_ptr (rs .PC) Ptrofs.one := by
  intro rs m v
  have hpc : Asm.preg.PC ≠ Asm.preg_of m := (preg_of_not_PC m).symm
  simp [Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set, hpc]

-- Lean: the scripts below compute with the `BitVec` representation of `Int`/`Int64` (`n1 + n2`,
-- `0`, `1`, `==` for Rocq's `Int.add n1 n2`, `Int.zero`, `Int.one`, `Int.eq`).
attribute [local simp] Wrd.add Wrd.sub Wrd.zero Wrd.one Wrd.eq

-- Lean: Coqlib's `option_map` on a constructor (Rocq's `simpl`).
@[local simp] private theorem option_map_some {A B : Type} (f : A → B) (a : A) :
    Coqlib.option_map f (some a) = some (f a) := rfl

@[local simp] private theorem option_map_none {A B : Type} (f : A → B) :
    Coqlib.option_map f none = none := rfl

-- Lean: `Val.of_optbool (Some b) = Val.of_bool b` (by computation in Rocq's scripts).
@[local simp] private theorem of_optbool_some (b : Bool) :
    Values.Val.of_optbool (some b) = Values.Val.of_bool b := by
  cases b <;> rfl

/-! Useful simplification tactic -/

-- Rocq: Ltac Simplif := match goal with | [ |- nextinstr_nf _ _ = _ ] => ((rewrite nextinstr_nf_inv by auto with asmgen) || (rewrite nextinstr_nf_inv1 by auto with asmgen)); auto | [ |- nextinstr _ _ = _ ] => ((rewrite nextinstr_inv by auto with asmgen) || (rewrite nextinstr_inv1 by auto with asmgen)); auto | [ |- Pregmap.get ?x (Pregmap.set ?x _ _) = _ ] => rewrite Pregmap.gss; auto | [ |- Pregmap.set ?x _ _ ?x = _ ] => rewrite Pregmap.gss; auto | [ |- Pregmap.get _ (Pregmap.set _ _ _) = _ ] => rewrite Pregmap.gso by (auto with asmgen); auto | [ |- Pregmap.set _ _ _ _ = _ ] => rewrite Pregmap.gso by (auto with asmgen); auto end.

-- Rocq: Ltac Simplifs := repeat Simplif.

/-! # Correctness of x86-64 constructor functions -/

section CONSTRUCTORS

-- Rocq: Variable ge: genv.
-- Rocq: Variable fn: function.
-- Lean: `ge` and `fn` are explicit arguments of each lemma, as Rocq's section variables are after
-- `End CONSTRUCTORS`.

-- Lean: inversion of a successful monadic bind (Rocq's `monadInv`).
private theorem resBindOk {A B : Type} {x : Errors.res A} {f : A → Errors.res B} {b : B}
    (h : x.bind f = .OK b) : ∃ a, x = .OK a ∧ f a = .OK b := by
  cases x with
  | Error msg => contradiction
  | OK a => exact ⟨a, rfl, h⟩

/-! Smart constructor for moves. -/

theorem mk_mov_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (dst src : Asm.preg) (tail code : Asm.code) (rs : Asm.regset) (mem : Mem.mem),
    Asmgen.mk_mov dst src tail = .OK code →
    ∃ rs', exec_straight ge fn code rs mem tail rs' mem ∧
      rs' dst = rs src ∧
      ∀ r, Asm.data_preg r = true → r ≠ dst → rs' r = rs r := by
  intro dst src tail code rs mem htrans
  fun_cases Asmgen.mk_mov dst src tail <;> simp [Asmgen.mk_mov, Asmgen.error] at htrans
  case case1 rd src =>
    cases htrans
    refine ⟨Asm.nextinstr (Asm.Regset.set (.IR rd) (rs (.IR src)) rs), ?_, ?_, ?_⟩
    · exact exec_straight_one (by simp [Asm.exec_instr]) (by simp [Asm.nextinstr])
    · simp [Asm.nextinstr, Asm.Regset.set]
    · intro r hdata hne
      rw [nextinstr_inv _ _ (by cases r <;> simp_all [Asm.data_preg])]
      exact Asm.Regset.getSetOther hne _ _
  case case2 rd src =>
    cases htrans
    refine ⟨Asm.nextinstr (Asm.Regset.set (.FR rd) (rs (.FR src)) rs), ?_, ?_, ?_⟩
    · exact exec_straight_one (by simp [Asm.exec_instr]) (by simp [Asm.nextinstr])
    · simp [Asm.nextinstr, Asm.Regset.set]
    · intro r hdata hne
      rw [nextinstr_inv _ _ (by cases r <;> simp_all [Asm.data_preg])]
      exact Asm.Regset.getSetOther hne _ _

/-! Properties of division -/

theorem divu_modu_exists :
    ∀ (v1 v2 : Values.val),
    Values.Val.divu v1 v2 ≠ none ∨ Values.Val.modu v1 v2 ≠ none →
    ∃ n d q r, v1 = .Vint n ∧ v2 = .Vint d ∧
      Int.divmodu2 Int.zero n d = some (q, r) ∧
      Values.Val.divu v1 v2 = some (.Vint q) ∧ Values.Val.modu v1 v2 = some (.Vint r) := by
  intro v1 v2 h
  cases v1 <;> cases v2 <;> simp [Values.Val.divu, Values.Val.modu] at h ⊢
  rename_i n d
  exact ⟨Wrd.divu n d, Wrd.modu n d, Wrd.divmodu2_divu_modu n d h, by simp [h], by simp [h]⟩

-- Lean: `divmods2` of a sign-extended dividend (Rocq: `Int.shr_lt_zero`, `Int.divmods2_divs_mods`).
private theorem divmods2Signed32 (x y : I32) (hy : y ≠ 0)
    (hover : ¬ (x = Wrd.repr 32 (Wrd.min_signed 32) ∧ y = Wrd.mone)) :
    Wrd.divmods2 (Wrd.shr x (Wrd.repr 32 31)) x y =
      some (Wrd.divs x y, Wrd.mods x y) := by
  have h := Wrd.divmods2_divs_mods x y hy (Classical.not_and_iff_not_or_not.mp hover)
  rw [← Wrd.shr_lt_zero] at h
  exact h

private theorem divmods2Signed64 (x y : I64) (hy : y ≠ 0)
    (hover : ¬ (x = Wrd.repr 64 (Wrd.min_signed 64) ∧ y = Wrd.mone)) :
    Wrd.divmods2 (Wrd.shr x (Wrd.repr 64 63)) x y =
      some (Wrd.divs x y, Wrd.mods x y) := by
  have h := Wrd.divmods2_divs_mods x y hy (Classical.not_and_iff_not_or_not.mp hover)
  rw [← Wrd.shr_lt_zero] at h
  exact h

theorem divs_mods_exists :
    ∀ (v1 v2 : Values.val),
    Values.Val.divs v1 v2 ≠ none ∨ Values.Val.mods v1 v2 ≠ none →
    ∃ nh nl d q r,
      Values.Val.shr v1 (.Vint (Int.repr 31)) = .Vint nh ∧ v1 = .Vint nl ∧
      v2 = .Vint d ∧ Int.divmods2 nh nl d = some (q, r) ∧
      Values.Val.divs v1 v2 = some (.Vint q) ∧ Values.Val.mods v1 v2 = some (.Vint r) := by
  intro v1 v2 h
  cases v1 <;> cases v2 <;> simp [Values.Val.divs, Values.Val.mods] at h
  rename_i x y
  have hy : y ≠ 0 := by
    intro hy; subst y; simp at h
  have hover : ¬ (x = Wrd.repr 32 (Wrd.min_signed 32) ∧ y = Wrd.mone) := by
    intro hxy; rcases hxy with ⟨rfl, rfl⟩; simp at h
  have hlt : Wrd.ltu (Wrd.repr 32 31) (Wrd.iwordsize 32) = true := by decide
  refine ⟨Wrd.shr x (Wrd.repr 32 31), x, y, Wrd.divs x y, Wrd.mods x y, ?_, rfl, rfl,
    divmods2Signed32 x y hy hover, ?_, ?_⟩
  · simp [Values.Val.shr, hlt]
  · simp_all [Values.Val.divs]
  · simp_all [Values.Val.mods]

theorem divlu_modlu_exists :
    ∀ (v1 v2 : Values.val),
    Values.Val.divlu v1 v2 ≠ none ∨ Values.Val.modlu v1 v2 ≠ none →
    ∃ n d q r, v1 = .Vlong n ∧ v2 = .Vlong d ∧
      Int64.divmodu2 Int64.zero n d = some (q, r) ∧
      Values.Val.divlu v1 v2 = some (.Vlong q) ∧ Values.Val.modlu v1 v2 = some (.Vlong r) := by
  intro v1 v2 h
  cases v1 <;> cases v2 <;> simp [Values.Val.divlu, Values.Val.modlu] at h ⊢
  rename_i n d
  exact ⟨Wrd.divu n d, Wrd.modu n d, Wrd.divmodu2_divu_modu n d h, by simp [h], by simp [h]⟩

-- Lean: Rocq's 64-bit shifts by a 32-bit amount below 64 (`Int64.shr'`, `Int64.shru'`), with the
-- amount converted to a 64-bit integer (Rocq's `simpl` and `Int64.shr'_shr`-style rewrites).
private theorem shift_amount_toNat (n : I32) :
    (Wrd.repr 64 (Wrd.unsigned n)).toNat = n.toNat := by
  have h := n.isLt
  simp only [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt]
  omega

private theorem shrlLongOf (x : I64) (n : I32) (k : I64)
    (hlt : Wrd.ltu n (Wrd.repr 32 64) = true) (hk : Wrd.repr 64 (Wrd.unsigned n) = k) :
    Values.Val.shrl (.Vlong x) (.Vint n) = .Vlong (Wrd.shr x k) := by
  subst hk
  have hi : Int64.iwordsize' = Wrd.repr 32 64 := rfl
  simp [Values.Val.shrl, hi, hlt, Int64.shr', Wrd.shr, shift_amount_toNat]

private theorem shrluLongOf (x : I64) (n : I32) (k : I64)
    (hlt : Wrd.ltu n (Wrd.repr 32 64) = true) (hk : Wrd.repr 64 (Wrd.unsigned n) = k) :
    Values.Val.shrlu (.Vlong x) (.Vint n) = .Vlong (Wrd.shru x k) := by
  subst hk
  have hi : Int64.iwordsize' = Wrd.repr 32 64 := rfl
  simp [Values.Val.shrlu, hi, hlt, Int64.shru', Wrd.shru, shift_amount_toNat]

-- Lean: the sign-extension shift as a `Vlong` (Rocq's `simpl`).
private theorem shrlSignBit (x : I64) :
    Values.Val.shrl (.Vlong x) (.Vint (Wrd.repr 32 63)) =
      .Vlong (Wrd.shr x (Wrd.repr 64 63)) :=
  shrlLongOf x _ _ (by decide) (by congr 1)

theorem divls_modls_exists :
    ∀ (v1 v2 : Values.val),
    Values.Val.divls v1 v2 ≠ none ∨ Values.Val.modls v1 v2 ≠ none →
    ∃ nh nl d q r,
      Values.Val.shrl v1 (.Vint (Int.repr 63)) = .Vlong nh ∧ v1 = .Vlong nl ∧ v2 = .Vlong d ∧
      Int64.divmods2 nh nl d = some (q, r) ∧
      Values.Val.divls v1 v2 = some (.Vlong q) ∧ Values.Val.modls v1 v2 = some (.Vlong r) := by
  intro v1 v2 h
  cases v1 <;> cases v2 <;> simp [Values.Val.divls, Values.Val.modls] at h
  rename_i x y
  have hy : y ≠ 0 := by
    intro hy; subst y; simp at h
  have hover : ¬ (x = Wrd.repr 64 (Wrd.min_signed 64) ∧ y = Wrd.mone) := by
    intro hxy; rcases hxy with ⟨rfl, rfl⟩; simp at h
  refine ⟨Wrd.shr x (Wrd.repr 64 63), x, y, Wrd.divs x y, Wrd.mods x y, shrlSignBit x, rfl,
    rfl, divmods2Signed64 x y hy hover, ?_, ?_⟩
  · simp_all [Values.Val.divls]
  · simp_all [Values.Val.modls]

/-! Smart constructor for `shrx` -/

-- Lean: the port's `mk_shrximm` proof, parameterised by the word-level algorithm, and two
-- `eval_testcond` facts it uses (stated again with their Rocq names below).
private theorem evalTestcondNextinstr (c : Asm.testcond) (rs : Asm.regset) :
    Asm.eval_testcond c (Asm.nextinstr rs) = Asm.eval_testcond c rs := by
  cases c <;> simp [Asm.eval_testcond, Asm.nextinstr, Asm.Regset.set]

private theorem evalTestcondSetIreg (c : Asm.testcond) (rs : Asm.regset)
    (r : Asm.ireg) (v : Values.val) :
    Asm.eval_testcond c (Asm.Regset.set (.IR r) v rs) = Asm.eval_testcond c rs := by
  cases c <;> simp [Asm.eval_testcond, Asm.Regset.set]

/-- Operational core of the 32-bit signed division-by-power-of-two sequence.
The flag and arithmetic facts are parameters so this module does not depend on
the word-arithmetic proof layer. -/
private theorem mkShrximmCorrectOf (ge : Asm.genv) (fn : Asm.function)
    (n : I32) {tail code : Asm.code} {rs : Asm.regset} {mem : Mem.mem} {value : Values.val}
    (htrans : Asmgen.mk_shrximm n tail = .OK code)
    (heval : Values.Val.shrx (rs .RAX) (.Vint n) = some value)
    (halgo : ∀ x : I32, rs .RAX = .Vint x →
      value = Values.Val.shr
        (if Wrd.lt x (0#32) then
          .Vint (x + (Wrd.shl (1 : I32) n - 1)) else .Vint x) (.Vint n)) :
    ∃ rs', exec_straight ge fn code rs mem tail rs' mem ∧
      rs' .RAX = value ∧
      ∀ r, Asm.data_preg r = true → r ≠ .RAX → r ≠ .RCX → rs' r = rs r := by
  have hrsax : ∃ x : I32, rs .RAX = .Vint x := by
    cases hx : rs .RAX <;> simp [Values.Val.shrx, hx] at heval
    exact ⟨_, rfl⟩
  obtain ⟨x, hrsax⟩ := hrsax
  have htest : ∀ x : I32,
      Asm.eval_testcond .Cond_l (Asm.nextinstr (Asm.compare_ints
        (.Vint x) (.Vint (0#32)) rs mem)) = some (Wrd.lt x (0#32)) := by
    intro y
    have h : Int.xor (Int.sub_overflow y 0#32 0#32) (Int.negative y) =
        if Wrd.lt y 0#32 then 1#32 else 0#32 := by
      have := Wrd.lt_sub_overflow y Wrd.zero
      rw [Wrd.sub_zero_l] at this
      exact this
    simp [Asm.eval_testcond, Asm.nextinstr, Asm.compare_ints, Asm.Regset.set,
      Values.Val.sub_overflow, Values.Val.negative, Values.Val.sub]
    rw [h]; cases Wrd.lt y 0#32 <;> rfl
  simp only [Asmgen.mk_shrximm] at htrans
  cases htrans
  let pad := Wrd.shl (1 : I32) n - 1
  let rs₁ := Asm.nextinstr (Asm.compare_ints (.Vint x) (.Vint (0#32)) rs mem)
  let rs₂ := Asm.nextinstr (Asm.Regset.set .RCX (.Vint (x + pad)) rs₁)
  let picked := if Wrd.lt x (0#32) then rs₂ .RCX else rs₂ .RAX
  let rs₃ := Asm.nextinstr (Asm.Regset.set .RAX picked rs₂)
  let shifted := Values.Val.shr (rs₃ .RAX) (.Vint n)
  let rs₄ := Asm.nextinstr_nf (Asm.Regset.set .RAX shifted rs₃)
  have hrs₁ax : rs₁ .RAX = .Vint x := by
    simp [rs₁, Asm.nextinstr, Asm.compare_ints, Asm.Regset.set, hrsax]
  have hrs₂ax : rs₂ .RAX = .Vint x := by
    simp [rs₂, Asm.nextinstr, Asm.Regset.set, hrs₁ax]
  have hrs₂cx : rs₂ .RCX = .Vint (x + pad) := by
    simp [rs₂, Asm.nextinstr, Asm.Regset.set]
  have hpicked : picked = if Wrd.lt x (0#32) then .Vint (x + pad) else .Vint x := by
    simp [picked, hrs₂ax, hrs₂cx]
  have hrs₃ax : rs₃ .RAX = picked := by
    simp [rs₃, Asm.nextinstr, Asm.Regset.set]
  have hpad : Wrd.repr 32 (Wrd.unsigned pad) = pad := by
    simp [Wrd.repr, Wrd.unsigned]
  have hevaladdr : Asm.eval_addrmode32 ge
      ⟨some .RAX, none, .inl (Wrd.unsigned pad)⟩ rs₁ = .Vint (x + pad) := by
    simp only [evalAddrmode32_unfold, hrs₁ax]
    rw [hpad]
    simp [Values.Val.add]
  refine ⟨rs₄, ?_, ?_, ?_⟩
  · apply exec_straight_step (rs2 := rs₁) (m2 := mem)
    · simp [Asm.exec_instr, rs₁, hrsax, Values.Val.and, Wrd.and, Values.Vzero]
    · simp [rs₁, Asm.nextinstr, Asm.compare_ints, Asm.Regset.set]
    · apply exec_straight_step (rs2 := rs₂) (m2 := mem)
      · simp only [Asm.exec_instr]
        change Asm.outcome.Next
          (Asm.nextinstr (Asm.Regset.set .RCX
            (Asm.eval_addrmode32 ge ⟨some .RAX, none, .inl (Wrd.unsigned pad)⟩ rs₁) rs₁)) mem =
          Asm.outcome.Next rs₂ mem
        rw [hevaladdr]
      · simp [rs₂, Asm.nextinstr, Asm.Regset.set]
      · apply exec_straight_step (rs2 := rs₃) (m2 := mem)
        · have hflag : Asm.eval_testcond .Cond_l rs₂ =
              some (Wrd.lt x (0#32)) := by
            dsimp [rs₂]
            rw [evalTestcondNextinstr, evalTestcondSetIreg]
            exact htest x
          simp only [Asm.exec_instr, hflag]
          cases hlt : Wrd.lt x (0#32)
          · dsimp [rs₃, picked]
            rw [hlt]
            rfl
          · dsimp [rs₃, picked]
            rw [hlt]
            rfl
        · simp [rs₃, Asm.nextinstr, Asm.Regset.set]
        · apply exec_straight_one
          · simp [Asm.exec_instr, rs₄, shifted]
          · simp [rs₄, Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]
  · dsimp [rs₄]
    rw [nextinstr_nf_inv1 .RAX _ (by simp [Asm.data_preg]), Asm.Regset.getSetSame]
    dsimp [shifted]
    rw [hrs₃ax, hpicked]
    exact (halgo x hrsax).symm
  · intro r hdata hrax hrcx
    dsimp [rs₄]
    rw [nextinstr_nf_inv1 r _ hdata, Asm.Regset.getSetOther hrax]
    dsimp [rs₃]
    rw [nextinstr_inv _ _ (by cases r <;> simp_all [Asm.data_preg]), Asm.Regset.getSetOther hrax]
    dsimp [rs₂]
    rw [nextinstr_inv _ _ (by cases r <;> simp_all [Asm.data_preg]), Asm.Regset.getSetOther hrcx]
    dsimp [rs₁]
    rw [nextinstr_inv _ _ (by cases r <;> simp_all [Asm.data_preg])]
    cases r <;> simp_all [Asm.data_preg, Asm.compare_ints, Asm.Regset.set]

theorem mk_shrximm_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (n : I32) (k c : Asm.code) (rs1 : Asm.regset) (v : Values.val) (m : Mem.mem),
    Asmgen.mk_shrximm n k = .OK c →
    Values.Val.shrx (rs1 .RAX) (.Vint n) = some v →
    ∃ rs2, exec_straight ge fn c rs1 m k rs2 m ∧ rs2 .RAX = v ∧
      ∀ r, Asm.data_preg r = true → r ≠ .RAX → r ≠ .RCX → rs2 r = rs1 r := by
  intro n k c rs1 v m h hv
  refine mkShrximmCorrectOf ge fn n h hv ?_
  intro x hx
  rw [hx] at hv
  simp only [Values.Val.shrx] at hv
  split at hv
  next hlt =>
    cases hv
    have hlt32 : Wrd.ltu n (Wrd.iwordsize 32) = true := by
      simp [Wrd.ltu, Wrd.unsigned, Wrd.repr, Wrd.iwordsize, Wrd.zwordsize] at hlt ⊢
      omega
    rw [show Int.shrx x n = _ from Wrd.shrxShr32 x n hlt]
    split <;> simp_all [Values.Val.shr]
  next hlt => contradiction

/-! Smart constructor for `shrxl` -/

-- Lean: the port's `mk_shrxlimm` proof, parameterised by the word-level algorithm, and
-- shift/add facts.
/-- Operational core of the 64-bit signed division-by-power-of-two sequence.
The two arithmetic premises are factored out so that the x86 instruction
simulation stays independent from the word-arithmetic library. -/
private theorem mkShrxlimmCorrectOf (ge : Asm.genv) (fn : Asm.function)
    (n : I32) {tail code : Asm.code} {rs : Asm.regset} {mem : Mem.mem} {value : Values.val}
    (htrans : Asmgen.mk_shrxlimm n tail = .OK code)
    (heval : Values.Val.shrxl (rs .RAX) (.Vint n) = some value)
    (halgo : value = if n == 0 then rs .RAX else
      Values.Val.shrl (Values.Val.addl (rs .RAX)
        (Values.Val.shrlu (Values.Val.shrl (rs .RAX) (.Vint (Wrd.repr 32 63)))
          (.Vint (Wrd.repr 32 64 - n)))) (.Vint n))
    (hzero : ∀ x : I64, Wrd.ltu n (Wrd.repr 32 63) = true →
      Values.Val.addl
        (Values.Val.shrlu (Values.Val.shrl (.Vlong x) (.Vint (Wrd.repr 32 63)))
          (.Vint (Wrd.repr 32 64 - n)))
        (.Vlong (Wrd.zero : I64)) =
      Values.Val.shrlu (Values.Val.shrl (.Vlong x) (.Vint (Wrd.repr 32 63)))
        (.Vint (Wrd.repr 32 64 - n))) :
    ∃ rs', exec_straight ge fn code rs mem tail rs' mem ∧
      rs' .RAX = value ∧
      ∀ r, Asm.data_preg r = true → r ≠ .RAX → r ≠ .RDX → rs' r = rs r := by
  have hrsax : ∃ x : I64, rs .RAX = .Vlong x := by
    cases hx : rs .RAX <;> simp [Values.Val.shrxl, hx] at heval
    exact ⟨_, rfl⟩
  obtain ⟨x, hrsax⟩ := hrsax
  have hrange : Wrd.ltu n (Wrd.repr 32 63) = true := by
    rw [hrsax] at heval
    simp only [Values.Val.shrxl] at heval
    split at heval
    · assumption
    · contradiction
  simp only [Asmgen.mk_shrxlimm] at htrans
  split at htrans
  next hn =>
    rw [if_pos hn] at halgo
    cases htrans
    let rs' := Asm.nextinstr (Asm.Regset.set .RAX (rs .RAX) rs)
    refine ⟨rs', exec_straight_one (by simp [Asm.exec_instr, rs']) ?_, ?_, ?_⟩
    · simp [rs', Asm.nextinstr, Asm.Regset.set]
    · simpa [rs', Asm.nextinstr, Asm.Regset.set] using halgo.symm
    · intro r hdata hrax hrdx
      simp [rs', Asm.nextinstr, Asm.Regset.set, hrax]
      cases r <;> simp_all [Asm.data_preg]
  next hn =>
    rw [if_neg hn] at halgo
    cases htrans
    let v₁ := Values.Val.shrl (rs .RAX) (.Vint (Wrd.repr 32 63))
    let rs₁ := Asm.nextinstr_nf (Asm.Regset.set .RDX v₁ rs)
    let v₂ := Values.Val.shrlu v₁ (.Vint (Wrd.repr 32 64 - n))
    let rs₂ := Asm.nextinstr_nf (Asm.Regset.set .RDX v₂ rs₁)
    let v₃ := Values.Val.addl (rs .RAX) v₂
    let rs₃ := Asm.nextinstr (Asm.Regset.set .RAX v₃ rs₂)
    let v₄ := Values.Val.shrl v₃ (.Vint n)
    let rs₄ := Asm.nextinstr_nf (Asm.Regset.set .RAX v₄ rs₃)
    have hrs₁dx : rs₁ .RDX = v₁ := by
      simp [rs₁, Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]
    have hrs₁ax : rs₁ .RAX = rs .RAX := by
      simp [rs₁, Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]
    have hrs₂dx : rs₂ .RDX = v₂ := by
      simp [rs₂, Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]
    have hrs₂ax : rs₂ .RAX = rs .RAX := by
      simp [rs₂, Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set, hrs₁ax]
    have hv₂zero : Values.Val.addl v₂ (.Vlong (Wrd.zero : I64)) = v₂ := by
      dsimp [v₂, v₁]
      rw [hrsax]
      exact hzero x hrange
    have hevaladdr : Asm.eval_addrmode64 ge
        ⟨some .RAX, some (.RDX, 1), .inl 0⟩ rs₂ = v₃ := by
      simp only [evalAddrmode64_unfold, hrs₂ax, hrs₂dx]
      change Values.Val.addl (rs .RAX) (Values.Val.addl v₂ (.Vlong (Wrd.repr 64 0))) = v₃
      rw [show Wrd.repr 64 (0 : Int) = (Wrd.zero : I64) by rfl, hv₂zero]
    refine ⟨rs₄, ?_, ?_, ?_⟩
    · apply exec_straight_step (rs2 := rs₁) (m2 := mem)
      · simp [Asm.exec_instr, rs₁, v₁]
      · simp [rs₁, Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]
      · apply exec_straight_step (rs2 := rs₂) (m2 := mem)
        · simp [Asm.exec_instr, rs₂, v₂, hrs₁dx]
        · simp [rs₂, Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]
        · apply exec_straight_step (rs2 := rs₃) (m2 := mem)
          · simp only [Asm.exec_instr, hevaladdr]
            rfl
          · simp [rs₃, Asm.nextinstr, Asm.Regset.set]
          · apply exec_straight_one
            · simp [Asm.exec_instr, rs₄, v₄, rs₃, nextinstr_inv,
                Asm.Regset.set]
            · simp [rs₄, Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]
    · dsimp [rs₄]
      rw [nextinstr_nf_inv1 .RAX _ (by simp [Asm.data_preg]), Asm.Regset.getSetSame]
      dsimp [v₄, v₃, v₂, v₁]
      exact halgo.symm
    · intro r hdata hrax hrdx
      dsimp [rs₄]
      rw [nextinstr_nf_inv1 r _ hdata, Asm.Regset.getSetOther hrax]
      dsimp [rs₃]
      rw [nextinstr_inv _ _ (by cases r <;> simp_all [Asm.data_preg]),
        Asm.Regset.getSetOther hrax]
      dsimp [rs₂]
      rw [nextinstr_nf_inv1 r _ hdata, Asm.Regset.getSetOther hrdx]
      dsimp [rs₁]
      rw [nextinstr_nf_inv1 r _ hdata, Asm.Regset.getSetOther hrdx]

private theorem addlLongZero (x : I64) :
    Values.Val.addl (.Vlong x) (.Vlong (Wrd.zero : I64)) = .Vlong x := by
  change Values.val.Vlong (x + Wrd.zero) = Values.val.Vlong x
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Wrd.zero]

-- Lean: the word-level algorithm of `mk_shrxlimm` and the neutrality of its `lea` (Rocq proves them
-- inline with `Int64.shrx'_shr_2`).
-- Lean: Rocq's `Int64.shrx'` (shift amount an `Int`) is the 64-bit `shrx` of the converted amount.
private theorem int64_shrx'_eq (x : I64) (y : I32) :
    Int64.shrx' x y = Wrd.shrx x (Wrd.repr 64 (Wrd.unsigned y)) := by
  have h : (Wrd.repr 64 (Wrd.unsigned y)).toNat = y.toNat := by
    simp only [Wrd.repr, Wrd.unsigned]
    have := y.isLt
    rw [BitVec.toNat_ofInt]; omega
  simp only [Int64.shrx', Int64.shl', Wrd.shrx, Wrd.shl, h]

private theorem shrxl_algo (n : I32) : ∀ x : I64, Wrd.ltu n (Wrd.repr 32 63) = true →
      (.Vlong (Wrd.shrx x (Wrd.repr 64 (Wrd.unsigned n))) : Values.val) =
        if n == 0 then .Vlong x else
          Values.Val.shrl (Values.Val.addl (.Vlong x)
            (Values.Val.shrlu (Values.Val.shrl (.Vlong x) (.Vint (Wrd.repr 32 63)))
              (.Vint (Wrd.repr 32 64 - n)))) (.Vint n) := by
  intro x hlt
  have hn63 : n.toNat < 63 := by
    simp [Wrd.ltu, Wrd.unsigned, Wrd.repr] at hlt
    omega
  have hn64 : Wrd.ltu n (Wrd.repr 32 64) = true := by
    simp [Wrd.ltu, Wrd.unsigned, Wrd.repr]
    omega
  by_cases hn0 : n == 0
  · have hn : n = 0 := beq_iff_eq.mp hn0
    subst n
    rw [if_pos (by decide)]
    change Values.val.Vlong (Wrd.shrx x (Wrd.repr 64 (Wrd.unsigned (0 : I32)))) = .Vlong x
    exact congrArg Values.val.Vlong (Wrd.shrxZero64 x)
  · apply Eq.trans (congrArg Values.val.Vlong (Wrd.shrxShr64 x n hlt))
    rw [if_neg hn0]
    have h63 : Wrd.ltu (Wrd.repr 32 63) (Wrd.repr 32 64) = true := by decide
    have hdiff : Wrd.ltu (Wrd.repr 32 64 - n) (Wrd.repr 32 64) = true := by
      have hnpos : 0 < n.toNat := by
        have : n ≠ 0 := by simpa using hn0
        exact Nat.pos_of_ne_zero (by
          intro hz
          apply this
          apply BitVec.eq_of_toNat_eq
          simpa using hz)
      have hsub : (Wrd.repr 32 64 - n).toNat = 64 - n.toNat := by
        apply BitVec.toNat_sub_of_le
        simp [BitVec.le_def, Wrd.repr]
        omega
      unfold Wrd.ltu Wrd.unsigned
      rw [hsub]
      simp [Wrd.repr]
      omega
    have hs1 := shrlLongOf x (Wrd.repr 32 63) (Wrd.repr 64 63) h63 (by congr 1)
    have hs2 : Values.Val.shrlu (.Vlong (Wrd.shr x (Wrd.repr 64 63)))
        (.Vint (Wrd.repr 32 64 - n)) =
        .Vlong (Wrd.shru (Wrd.shr x (Wrd.repr 64 63))
          (Wrd.repr 64 (Wrd.unsigned (Wrd.repr 32 64 - n)))) := by
      exact shrluLongOf _ _ _ hdiff rfl
    rw [hs1, hs2]
    let adjusted := x + Wrd.shru (Wrd.shr x (Wrd.repr 64 63))
      (Wrd.repr 64 (Wrd.unsigned (Wrd.repr 32 64 - n)))
    have hadd : Values.Val.addl (.Vlong x)
        (.Vlong (Wrd.shru (Wrd.shr x (Wrd.repr 64 63))
          (Wrd.repr 64 (Wrd.unsigned (Wrd.repr 32 64 - n))))) =
        .Vlong adjusted := rfl
    rw [hadd, shrlLongOf adjusted n _ hn64 rfl]

private theorem shrxl_zero (n : I32) : ∀ x : I64, Wrd.ltu n (Wrd.repr 32 63) = true →
      Values.Val.addl
        (Values.Val.shrlu (Values.Val.shrl (.Vlong x) (.Vint (Wrd.repr 32 63)))
          (.Vint (Wrd.repr 32 64 - n)))
        (.Vlong (Wrd.zero : I64)) =
      Values.Val.shrlu (Values.Val.shrl (.Vlong x) (.Vint (Wrd.repr 32 63)))
        (.Vint (Wrd.repr 32 64 - n)) := by
  intro x hlt
  have h63 : Wrd.ltu (Wrd.repr 32 63) (Wrd.repr 32 64) = true := by decide
  by_cases hn0 : n == 0
  · have hn : n = 0 := beq_iff_eq.mp hn0
    subst n
    rfl
  · have hdiff : Wrd.ltu (Wrd.repr 32 64 - n) (Wrd.repr 32 64) = true := by
      have hnlt : n.toNat < 63 := by
        simp [Wrd.ltu, Wrd.unsigned, Wrd.repr] at hlt
        omega
      have hnpos : 0 < n.toNat := by
        have : n ≠ 0 := by simpa using hn0
        exact Nat.pos_of_ne_zero (by
          intro hz
          apply this
          apply BitVec.eq_of_toNat_eq
          simpa using hz)
      have hsub : (Wrd.repr 32 64 - n).toNat = 64 - n.toNat := by
        apply BitVec.toNat_sub_of_le
        simp [BitVec.le_def, Wrd.repr]
        omega
      unfold Wrd.ltu Wrd.unsigned
      rw [hsub]
      simp [Wrd.repr]
      omega
    have hs1 := shrlLongOf x (Wrd.repr 32 63) (Wrd.repr 64 63) h63 (by congr 1)
    have hs2 : Values.Val.shrlu (.Vlong (Wrd.shr x (Wrd.repr 64 63)))
        (.Vint (Wrd.repr 32 64 - n)) =
        .Vlong (Wrd.shru (Wrd.shr x (Wrd.repr 64 63))
          (Wrd.repr 64 (Wrd.unsigned (Wrd.repr 32 64 - n)))) := by
      exact shrluLongOf _ _ _ hdiff rfl
    rw [hs1, hs2]
    exact addlLongZero _

theorem mk_shrxlimm_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (n : I32) (k c : Asm.code) (rs1 : Asm.regset) (v : Values.val) (m : Mem.mem),
    Asmgen.mk_shrxlimm n k = .OK c →
    Values.Val.shrxl (rs1 .RAX) (.Vint n) = some v →
    ∃ rs2, exec_straight ge fn c rs1 m k rs2 m ∧ rs2 .RAX = v ∧
      ∀ r, Asm.data_preg r = true → r ≠ .RAX → r ≠ .RDX → rs2 r = rs1 r := by
  intro n k c rs1 v m h hv
  refine mkShrxlimmCorrectOf ge fn n h hv ?_ (shrxl_zero n)
  cases hx : rs1 .RAX with
  | Vlong x =>
    simp only [Values.Val.shrxl, hx] at hv
    split at hv
    next hlt =>
      cases hv
      rw [int64_shrx'_eq]
      exact shrxl_algo n x hlt
    next hlt => contradiction
  | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
    simp [Values.Val.shrxl, hx] at hv

/-! Smart constructor for integer conversions -/

theorem mk_intconv_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (mk : Asm.ireg → Asm.ireg → Asm.instruction) (sem : Values.val → Values.val) (dst src : Asm.ireg) (tail code : Asm.code) (rs : Asm.regset) (mem : Mem.mem),
    Asmgen.mk_intconv mk dst src tail = .OK code →
    (∀ c rd sr regs m,
      Asm.exec_instr ge c (mk rd sr) regs m =
        .Next (Asm.nextinstr (Asm.Regset.set (.IR rd) (sem (regs (.IR sr))) regs)) m) →
    ∃ rs', exec_straight ge fn code rs mem tail rs' mem ∧
      rs' (.IR dst) = sem (rs (.IR src)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR dst → r ≠ .IR .RAX → rs' r = rs r := by
  intro mk sem dst src tail code rs mem htrans hexec
  simp only [Asmgen.mk_intconv, CompCert.Archi.ptr64] at htrans
  cases htrans
  let rs' := Asm.nextinstr (Asm.Regset.set (.IR dst) (sem (rs (.IR src))) rs)
  refine ⟨rs', exec_straight_one (hexec fn dst src rs mem) ?_, ?_, ?_⟩
  · simp [rs', Asm.nextinstr, Asm.Regset.set]
  · simp [rs', Asm.nextinstr, Asm.Regset.set]
  · intro r hdata hdst _
    dsimp [rs']
    rw [nextinstr_inv _ _ (by cases r <;> simp_all [Asm.data_preg])]
    exact Asm.Regset.getSetOther hdst _ _

/-! Smart constructor for small stores -/

theorem addressing_mentions_correct (ge : Asm.genv) :
    ∀ (addr : Asm.addrmode) (reg : Asm.ireg) (rs₁ rs₂ : Asm.regset),
    (∀ r : Asm.ireg, r ≠ reg → rs₁ (.IR r) = rs₂ (.IR r)) →
    Asmgen.addressing_mentions addr reg = false →
    Asm.eval_addrmode32 ge addr rs₁ = Asm.eval_addrmode32 ge addr rs₂ := by
  intro addr reg rs₁ rs₂ hagree hmentions
  rcases addr with ⟨base, ofs, const⟩
  simp only [Asmgen.addressing_mentions, Bool.or_eq_false_iff] at hmentions
  rcases hmentions with ⟨hbase, hofs⟩
  simp only [evalAddrmode32_unfold]
  congr 1
  · cases base with
    | none => rfl
    | some r =>
        simp only at hbase
        apply hagree
        intro heq
        subst r
        cases reg <;> change true = false at hbase <;> contradiction
  · congr 1
    cases ofs with
    | none => rfl
    | some pair =>
        rcases pair with ⟨r, scale⟩
        simp only at hofs
        have hr : r ≠ reg := by
          intro heq
          subst r
          cases reg <;> change true = false at hofs <;> contradiction
        change (if scale = 1 then rs₁ (.IR r)
          else Values.Val.mul (rs₁ (.IR r)) (.Vint (Wrd.repr 32 scale))) =
          (if scale = 1 then rs₂ (.IR r)
          else Values.Val.mul (rs₂ (.IR r)) (.Vint (Wrd.repr 32 scale)))
        rw [hagree r hr]

theorem mk_storebyte_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (addr : Asm.addrmode) (src : Asm.ireg) (tail code : Asm.code) (rs : Asm.regset) (mem mem' : Mem.mem),
    Asmgen.mk_storebyte addr src tail = .OK code →
    Mem.storev .Mint8unsigned mem (Asm.eval_addrmode ge addr rs) (rs (.IR src)) =
      some mem' →
    ∃ rs', exec_straight ge fn code rs mem tail rs' mem' ∧
      ∀ r, Asm.data_preg r = true →
        preg_notin r (if Archi.ptr64 then [] else [.AX, .CX]) → rs' r = rs r := by
  intro addr src tail code rs mem mem' htrans hstore
  simp [Asmgen.mk_storebyte, Archi.ptr64] at htrans
  cases htrans
  let rs' := Asm.nextinstr_nf rs
  refine ⟨rs', ?_, ?_⟩
  · apply exec_straight_one
    · simp [Asm.exec_instr, Asm.exec_store, hstore, rs', Asm.undef_regs]
    · simp [rs', Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]
  · intro r hdata _
    exact nextinstr_nf_inv1 r rs hdata

/-! Accessing slots in the stack frame -/

theorem eval_addrmode_indexed (ge : Asm.genv) :
    ∀ (base : Asm.ireg) (ofs : Ptrofs) (rs : Asm.regset),
    (match rs (.IR base) with | .Vptr _ _ => True | _ => False) →
    Asm.eval_addrmode ge ⟨some base, none, .inl (Ptrofs.unsigned ofs)⟩ rs =
      Values.Val.offset_ptr (rs (.IR base)) ofs := by
  intro base ofs rs hptr
  generalize hbase : rs (.IR base) = value at hptr ⊢
  cases value <;> try contradiction
  simp only [Asm.eval_addrmode, evalAddrmode64_unfold, hbase, Values.Val.addl, Values.Val.offset_ptr, Int64.add, Wrd.add]
  rw [show CompCert.Archi.ptr64 = true by rfl]
  simp only [if_true]
  rw [show (0 : I64) + Wrd.repr 64 (Ptrofs.unsigned ofs) =
      Ptrofs.to_int64 ofs by simp [Ptrofs.to_int64]]
  rw [Ptrofs.of_int64_to_int64]

-- Rocq: Ltac loadind_correct_solve := match goal with | H: Error _ = OK _ |- _ => discriminate H | H: OK _ = OK _ |- _ => inv H | H: match ?x with _ => _ end = OK _ |- _ => destruct x eqn:?; loadind_correct_solve | _ => idtac end.

-- Lean: one instruction that sets one register (and the flags), as Rocq's `Simplifs`.
private theorem execSetNfOne (ge : Asm.genv) (fn : Asm.function)
    (rs : Asm.regset) (m : Mem.mem) (tail : Asm.code) (dst : Asm.preg) (value : Values.val)
    (instr : Asm.instruction)
    (hdataDst : Asm.data_preg dst = true)
    (hexec : Asm.exec_instr ge fn instr rs m =
      .Next (Asm.nextinstr_nf (Asm.Regset.set dst value rs)) m) :
    ∃ rs', exec_straight ge fn (instr :: tail) rs m tail rs' m ∧
      rs' dst = value ∧
      ∀ r, Asm.data_preg r = true → r ≠ dst → rs' r = rs r := by
  refine ⟨Asm.nextinstr_nf (Asm.Regset.set dst value rs),
    exec_straight_one hexec ?_, ?_, ?_⟩
  · have hdst : dst ≠ .PC := by cases dst <;> simp_all [Asm.data_preg]
    simp [Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set, hdst.symm]
  · rw [nextinstr_nf_inv1 _ _ hdataDst]
    simp [Asm.Regset.set]
  · intro r hdata hne
    rw [nextinstr_nf_inv1 r _ hdata]
    exact Asm.Regset.getSetOther hne _ _

private theorem execSetOne (ge : Asm.genv) (fn : Asm.function)
    (rs : Asm.regset) (m : Mem.mem) (tail : Asm.code) (dst : Asm.preg) (value : Values.val)
    (instr : Asm.instruction)
    (hdataDst : Asm.data_preg dst = true)
    (hexec : Asm.exec_instr ge fn instr rs m =
      .Next (Asm.nextinstr (Asm.Regset.set dst value rs)) m) :
    ∃ rs', exec_straight ge fn (instr :: tail) rs m tail rs' m ∧
      rs' dst = value ∧
      ∀ r, Asm.data_preg r = true → r ≠ dst → rs' r = rs r := by
  refine ⟨Asm.nextinstr (Asm.Regset.set dst value rs),
    exec_straight_one hexec ?_, ?_, ?_⟩
  · have hdst : dst ≠ .PC := by cases dst <;> simp_all [Asm.data_preg]
    simpa [Asm.Regset.set, hdst.symm] using
      (nextinstr_pc (Regset.set dst value rs))
  · have hdst : dst ≠ .PC := by cases dst <;> simp_all [Asm.data_preg]
    rw [nextinstr_inv _ _ hdst]
    simp [Asm.Regset.set]
  · intro r hdata hne
    rw [nextinstr_inv _ _ (by cases r <;> simp_all [Asm.data_preg])]
    exact Asm.Regset.getSetOther hne _ _

-- Lean: `finishStoreOne` packages one store instruction (Rocq's `Simplifs`).
theorem loadind_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (base : Asm.ireg) (ofs : Ptrofs) (ty : AST.typ) (dst : Machregs.mreg) (tail : Asm.code) (rs : Asm.regset) (code : Asm.code) (m : Mem.mem) (value : Values.val),
    Asmgen.loadind base ofs ty dst tail = .OK code →
    Mem.loadv (AST.chunk_of_type ty) m
      (Values.Val.offset_ptr (rs (.IR base)) ofs) = some value →
    ∃ rs', exec_straight ge fn code rs m tail rs' m ∧
      rs' (Asm.preg_of dst) = value ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of dst → rs' r = rs r := by
  intro base ofs ty dst tail rs code m value htrans hload
  have hptr : match rs (.IR base) with | .Vptr _ _ => True | _ => False := by
    cases hbase : rs (.IR base) <;>
      simp [Values.Val.offset_ptr, Mem.loadv, hbase] at hload ⊢
  have haddr := eval_addrmode_indexed ge base ofs rs hptr
  unfold Asmgen.loadind at htrans
  cases ty <;> cases hd : Asm.preg_of dst <;>
    simp only [hd, Archi.ptr64, if_true, Asmgen.error] at htrans
  all_goals try contradiction
  all_goals cases htrans
  all_goals simp only [AST.chunk_of_type, CompCert.Archi.ptr64, if_true] at hload
  all_goals refine execSetNfOne ge fn rs m tail _ value _ (by simp [Asm.data_preg]) ?_
  all_goals simp [Asm.exec_instr, Asm.exec_load, haddr, hload, hd,
    CompCert.Archi.ptr64, Archi.ptr64]

private theorem finishStoreOne (ge : Asm.genv) (fn : Asm.function)
    (instr : Asm.instruction) (asmDestroyed : List Asm.preg)
    {tail : Asm.code} {rs : Asm.regset} {m m' : Mem.mem} {sourceDestroyed : List Machregs.mreg}
    (hexec : Asm.exec_instr ge fn instr rs m =
      .Next (Asm.nextinstr_nf (Asm.undef_regs asmDestroyed rs)) m')
    (hpc : Asm.undef_regs asmDestroyed rs .PC = rs .PC)
    (hpreserve : ∀ r, Asm.data_preg r = true → preg_notin r sourceDestroyed →
      Asm.undef_regs asmDestroyed rs r = rs r) :
    ∃ rs', exec_straight ge fn (instr :: tail) rs m tail rs' m' ∧
      ∀ r, Asm.data_preg r = true → preg_notin r sourceDestroyed → rs' r = rs r := by
  refine ⟨Asm.nextinstr_nf (Asm.undef_regs asmDestroyed rs),
    exec_straight_one hexec ?_, ?_⟩
  · simp only [Asm.nextinstr_nf, Asm.nextinstr, Asm.Regset.getSetSame]
    rw [undef_regs_other .PC _ _ (by
      intro r hr
      intro heq
      subst r
      simp at hr), hpc]
  · intro r hdata hp
    rw [nextinstr_nf_inv1 r _ hdata]
    exact hpreserve r hdata hp

theorem storeind_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (base : Asm.ireg) (ofs : Ptrofs) (ty : AST.typ) (src : Machregs.mreg) (tail : Asm.code) (rs : Asm.regset) (code : Asm.code) (m m' : Mem.mem),
    Asmgen.storeind src base ofs ty tail = .OK code →
    Mem.storev (AST.chunk_of_type ty) m
      (Values.Val.offset_ptr (rs (.IR base)) ofs) (rs (Asm.preg_of src)) = some m' →
    ∃ rs', exec_straight ge fn code rs m tail rs' m' ∧
      ∀ r, Asm.data_preg r = true →
        preg_notin r (Machregs.destroyed_by_setstack ty) → rs' r = rs r := by
  intro base ofs ty src tail rs code m m' htrans hstore
  have hptr : match rs (.IR base) with | .Vptr _ _ => True | _ => False := by
    cases hbase : rs (.IR base) <;>
      simp [Values.Val.offset_ptr, Mem.storev, hbase] at hstore ⊢
  have haddr := eval_addrmode_indexed ge base ofs rs hptr
  unfold Asmgen.storeind at htrans
  cases ty <;> cases hs : Asm.preg_of src <;>
    simp only [hs, Archi.ptr64, if_true, Asmgen.error] at htrans
  all_goals try contradiction
  all_goals cases htrans
  all_goals simp only [AST.chunk_of_type, CompCert.Archi.ptr64, if_true] at hstore
  all_goals rw [hs] at hstore
  case Tint.IR.refl reg =>
    refine finishStoreOne ge fn (.Pmovl_mr ⟨some base, none, .inl ofs.unsigned⟩ reg) []
      (sourceDestroyed := Machregs.destroyed_by_setstack .Tint) ?_ ?_ ?_
    all_goals simp [Asm.exec_instr, Asm.exec_store, haddr, hstore, Asm.undef_regs,
      Machregs.destroyed_by_setstack, preg_notin]
  case Tlong.IR.refl reg =>
    refine finishStoreOne ge fn (.Pmovq_mr ⟨some base, none, .inl ofs.unsigned⟩ reg) []
      (sourceDestroyed := Machregs.destroyed_by_setstack .Tlong) ?_ ?_ ?_
    all_goals simp [Asm.exec_instr, Asm.exec_store, haddr, hstore, Asm.undef_regs,
      Machregs.destroyed_by_setstack, preg_notin]
  case Tsingle.FR.refl reg =>
    refine finishStoreOne ge fn (.Pmovss_mf ⟨some base, none, .inl ofs.unsigned⟩ reg) []
      (sourceDestroyed := Machregs.destroyed_by_setstack .Tsingle) ?_ ?_ ?_
    all_goals simp [Asm.exec_instr, Asm.exec_store, haddr, hstore, Asm.undef_regs,
      Machregs.destroyed_by_setstack, preg_notin, Asm.preg_of]
  case Tsingle.ST0.refl =>
    refine finishStoreOne ge fn (.Pfstps_m ⟨some base, none, .inl ofs.unsigned⟩) [.ST0]
      (sourceDestroyed := Machregs.destroyed_by_setstack .Tsingle) ?_ ?_ ?_
    · simp [Asm.exec_instr, Asm.exec_store, haddr, hstore, Asm.undef_regs, Asm.Regset.set]
    · simp [Asm.undef_regs, Asm.Regset.set]
    · intro r _ hne
      change r ≠ .ST0 at hne
      exact Asm.Regset.getSetOther hne _ _
  case Tfloat.FR.refl reg =>
    refine finishStoreOne ge fn (.Pmovsd_mf ⟨some base, none, .inl ofs.unsigned⟩ reg) []
      (sourceDestroyed := Machregs.destroyed_by_setstack .Tfloat) ?_ ?_ ?_
    all_goals simp [Asm.exec_instr, Asm.exec_store, haddr, hstore, Asm.undef_regs,
      Machregs.destroyed_by_setstack, preg_notin, Asm.preg_of]
  case Tfloat.ST0.refl =>
    refine finishStoreOne ge fn (.Pfstpl_m ⟨some base, none, .inl ofs.unsigned⟩) [.ST0]
      (sourceDestroyed := Machregs.destroyed_by_setstack .Tfloat) ?_ ?_ ?_
    · simp [Asm.exec_instr, Asm.exec_store, haddr, hstore, Asm.undef_regs, Asm.Regset.set]
    · simp [Asm.undef_regs, Asm.Regset.set]
    · intro r _ hne
      change r ≠ .ST0 at hne
      exact Asm.Regset.getSetOther hne _ _
  case Tany64.IR.refl reg =>
    refine finishStoreOne ge fn (.Pmov_mr_a ⟨some base, none, .inl ofs.unsigned⟩ reg) []
      (sourceDestroyed := Machregs.destroyed_by_setstack .Tany64) ?_ ?_ ?_
    all_goals simp [Asm.exec_instr, Asm.exec_store, haddr, hstore, Asm.undef_regs,
      Machregs.destroyed_by_setstack, preg_notin, Archi.ptr64]
  case Tany64.FR.refl reg =>
    refine finishStoreOne ge fn (.Pmovsd_mf_a ⟨some base, none, .inl ofs.unsigned⟩ reg) []
      (sourceDestroyed := Machregs.destroyed_by_setstack .Tany64) ?_ ?_ ?_
    all_goals simp [Asm.exec_instr, Asm.exec_store, haddr, hstore, Asm.undef_regs,
      Machregs.destroyed_by_setstack, preg_notin]

/-! Translation of addressing modes -/

-- Lean: the shape of a translated addressing mode (Rocq's `monadInv` case analysis).
private inductive AddressingMatch : Op.addressing → List Machregs.mreg → Asm.addrmode → Prop where
  | indexed (n a ir) : Asmgen.ireg_of a = .OK ir →
      AddressingMatch (.Aindexed n) [a] ⟨some ir, none, .inl n⟩
  | indexed2 (n a b ia ib) : Asmgen.ireg_of a = .OK ia → Asmgen.ireg_of b = .OK ib →
      AddressingMatch (.Aindexed2 n) [a, b] ⟨some ia, some (ib, 1), .inl n⟩
  | scaled (scale n a ir) : Asmgen.ireg_of a = .OK ir →
      AddressingMatch (.Ascaled scale n) [a] ⟨none, some (ir, scale), .inl n⟩
  | indexed2scaled (scale n a b ia ib) :
      Asmgen.ireg_of a = .OK ia → Asmgen.ireg_of b = .OK ib →
      AddressingMatch (.Aindexed2scaled scale n) [a, b]
        ⟨some ia, some (ib, scale), .inl n⟩
  | global (id ofs) :
      AddressingMatch (.Aglobal id ofs) [] ⟨none, none, .inr (id, ofs)⟩
  | based (id ofs a ir) : Asmgen.ireg_of a = .OK ir →
      AddressingMatch (.Abased id ofs) [a] ⟨some ir, none, .inr (id, ofs)⟩
  | basedscaled (scale id ofs a ir) : Asmgen.ireg_of a = .OK ir →
      AddressingMatch (.Abasedscaled scale id ofs) [a]
        ⟨none, some (ir, scale), .inr (id, ofs)⟩
  | instack (ofs) : AddressingMatch (.Ainstack ofs) []
      ⟨some .RSP, none, .inl (Ptrofs.signed ofs)⟩

private theorem translAddressingMatch {addr args asmAddr}
    (h : Asmgen.transl_addressing addr args = .OK asmAddr) :
    AddressingMatch addr args asmAddr := by
  cases addr with
  | Aindexed n =>
      cases args with
      | nil => simp [Asmgen.transl_addressing, Asmgen.error] at h
      | cons a rest =>
          cases rest with
          | nil =>
              obtain ⟨ir, hir, hout⟩ := resBindOk h
              cases hout
              exact .indexed n a ir hir
          | cons b rest => cases rest <;> simp [Asmgen.transl_addressing, Asmgen.error] at h
  | Aindexed2 n =>
      cases args with
      | nil => simp [Asmgen.transl_addressing, Asmgen.error] at h
      | cons a rest => cases rest with
        | nil => simp [Asmgen.transl_addressing, Asmgen.error] at h
        | cons b rest => cases rest with
          | nil =>
              obtain ⟨ia, hia, hrest⟩ := resBindOk h
              obtain ⟨ib, hib, hout⟩ := resBindOk hrest
              cases hout
              exact .indexed2 n a b ia ib hia hib
          | cons c rest => simp [Asmgen.transl_addressing, Asmgen.error] at h
  | Ascaled scale n =>
      cases args with
      | nil => simp [Asmgen.transl_addressing, Asmgen.error] at h
      | cons a rest => cases rest with
        | nil =>
            obtain ⟨ir, hir, hout⟩ := resBindOk h
            cases hout
            exact .scaled scale n a ir hir
        | cons b rest => simp [Asmgen.transl_addressing, Asmgen.error] at h
  | Aindexed2scaled scale n =>
      cases args with
      | nil => simp [Asmgen.transl_addressing, Asmgen.error] at h
      | cons a rest => cases rest with
        | nil => simp [Asmgen.transl_addressing, Asmgen.error] at h
        | cons b rest => cases rest with
          | nil =>
              obtain ⟨ia, hia, hrest⟩ := resBindOk h
              obtain ⟨ib, hib, hout⟩ := resBindOk hrest
              cases hout
              exact .indexed2scaled scale n a b ia ib hia hib
          | cons c rest => simp [Asmgen.transl_addressing, Asmgen.error] at h
  | Aglobal id ofs =>
      cases args with
      | nil => cases h; exact .global id ofs
      | cons a rest => simp [Asmgen.transl_addressing, Asmgen.error] at h
  | Abased id ofs =>
      cases args with
      | nil => simp [Asmgen.transl_addressing, Asmgen.error] at h
      | cons a rest => cases rest with
        | nil =>
            obtain ⟨ir, hir, hout⟩ := resBindOk h
            cases hout
            exact .based id ofs a ir hir
        | cons b rest => simp [Asmgen.transl_addressing, Asmgen.error] at h
  | Abasedscaled scale id ofs =>
      cases args with
      | nil => simp [Asmgen.transl_addressing, Asmgen.error] at h
      | cons a rest => cases rest with
        | nil =>
            obtain ⟨ir, hir, hout⟩ := resBindOk h
            cases hout
            exact .basedscaled scale id ofs a ir hir
        | cons b rest => simp [Asmgen.transl_addressing, Asmgen.error] at h
  | Ainstack ofs =>
      cases args with
      | nil => cases h; exact .instack ofs
      | cons a rest => simp [Asmgen.transl_addressing, Asmgen.error] at h

-- Lean: the 32-bit addressing proof of the port (`Val.lessdef` arithmetic facts).
private theorem bindOk {A B : Type} {x : Errors.res A} {f : A → Errors.res B} {b : B}
    (h : x.bind f = .OK b) : ∃ a, x = .OK a ∧ f a = .OK b := by
  cases x with
  | Error msg => contradiction
  | OK a => exact ⟨a, rfl, h⟩

private theorem intScaleLessdef (v : Values.val) (scale : Int) :
    Values.Val.lessdef
      (Values.Val.mul v (.Vint (Wrd.repr 32 scale)))
      (if scale = 1 then v else
        Values.Val.mul v (.Vint (Wrd.repr 32 scale))) := by
  by_cases h : scale = 1
  · subst scale
    cases v with
    | Vundef => exact .lessdef_undef _
    | Vint n =>
      have hone : Wrd.repr 32 1 = (1 : I32) := by decide
      have hmul : Int.mul n (Wrd.repr 32 1) = n := by rw [hone]; exact BitVec.mul_one n
      simp only [Values.Val.mul, if_true, hmul]
      exact .lessdef_refl _
    | Vlong n => exact .lessdef_undef _
    | Vfloat f => exact .lessdef_undef _
    | Vsingle f => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · rw [if_neg h]
    exact .lessdef_refl _

private theorem addIntConstLessdef {v v' : Values.val} (h : Values.Val.lessdef v v') (n : I32) :
    Values.Val.lessdef (Values.Val.add v (.Vint n)) (Values.Val.add v' (.Vint n)) := by
  cases h with
  | lessdef_refl => exact .lessdef_refl _
  | lessdef_undef => exact .lessdef_undef _

private theorem addIntLeftLessdef (x : Values.val) {v v' : Values.val}
    (h : Values.Val.lessdef v v') : Values.Val.lessdef (Values.Val.add x v) (Values.Val.add x v') := by
  cases h with
  | lessdef_refl => exact .lessdef_refl _
  | lessdef_undef => cases x <;> exact .lessdef_undef _

private theorem zeroAddInt (n : I32) : Values.Val.add (.Vint 0) (.Vint n) = .Vint n := by
  simp [Values.Val.add]

private theorem zeroAddAddInt (v : Values.val) (n : I32) :
    Values.Val.add (.Vint 0) (Values.Val.add v (.Vint n)) = Values.Val.add v (.Vint n) := by
  cases v <;> simp [Values.Val.add, CompCert.Archi.ptr64, Ptrofs.of_int,
    Ptrofs.add, Wrd.add, Wrd.unsigned, Wrd.repr]

private theorem addAssocIntConst (x y : Values.val) (n : I32) :
    Values.Val.add (Values.Val.add x y) (.Vint n) = Values.Val.add x (Values.Val.add y (.Vint n)) := by
  cases x <;> cases y <;>
    simp [Values.Val.add, CompCert.Archi.ptr64, Ptrofs.of_int,
      Ptrofs.add, Wrd.add, Wrd.unsigned, Wrd.repr]
  all_goals ac_rfl

private def TranslAddressing32CorrectHyp (ge : Asm.genv) : Prop :=
  ∀ {addr : Op.addressing} {args : List Machregs.mreg} {asmAddr : Asm.addrmode}
    {rs : Asm.regset} {value : Values.val},
    Asmgen.transl_addressing addr args = .OK asmAddr →
    Op.eval_addressing32 ge (rs .RSP) addr (args.map fun r => rs (Asm.preg_of r)) =
      some value →
    Values.Val.lessdef value (Asm.eval_addrmode32 ge asmAddr rs)

private theorem translAddressing32Correct (ge : Asm.genv) :
    TranslAddressing32CorrectHyp ge := by
  intro addr args asmAddr rs value htrans heval
  have hmatch := translAddressingMatch htrans
  cases hmatch with
  | indexed n a ir hir =>
      simp [Op.eval_addressing32] at heval
      cases heval
      rw [ireg_of_eq _ _ hir]
      simp only [evalAddrmode32_unfold, zeroAddInt]
      exact .lessdef_refl _
  | indexed2 n a b ia ib hia hib =>
      simp [Op.eval_addressing32] at heval
      cases heval
      rw [ireg_of_eq _ _ hia, ireg_of_eq _ _ hib]
      simp only [evalAddrmode32_unfold, zeroAddInt]
      rw [addAssocIntConst]
      exact .lessdef_refl _
  | scaled scale n a ir hir =>
      simp [Op.eval_addressing32] at heval
      cases heval
      rw [ireg_of_eq _ _ hir]
      simp only [evalAddrmode32_unfold, zeroAddAddInt]
      exact addIntConstLessdef (intScaleLessdef (rs (.IR ir)) scale) _
  | indexed2scaled scale n a b ia ib hia hib =>
      simp [Op.eval_addressing32] at heval
      cases heval
      rw [ireg_of_eq _ _ hia, ireg_of_eq _ _ hib]
      simp only [evalAddrmode32_unfold]
      exact addIntLeftLessdef _
        (addIntConstLessdef (intScaleLessdef (rs (.IR ib)) scale) _)
  | global id ofs => simp [Op.eval_addressing32, Archi.ptr64, CompCert.Archi.ptr64] at heval
  | based id ofs a ir hir =>
      simp [Op.eval_addressing32, Archi.ptr64, CompCert.Archi.ptr64] at heval
  | basedscaled scale id ofs a ir hir =>
      simp [Op.eval_addressing32, Archi.ptr64, CompCert.Archi.ptr64] at heval
  | instack ofs => simp [Op.eval_addressing32, Archi.ptr64] at heval

theorem transl_addressing_mode_32_correct (ge : Asm.genv) :
    ∀ (addr : Op.addressing) (args : List Machregs.mreg) (am : Asm.addrmode) (rs : Asm.regset) (v : Values.val),
    Asmgen.transl_addressing addr args = .OK am →
    Op.eval_addressing32 ge (rs .RSP) addr (List.map rs (List.map Asm.preg_of args)) = some v →
    Values.Val.lessdef v (Asm.eval_addrmode32 ge am rs) := by
  intro addr args am rs v h hv
  rw [List.map_map] at hv
  exact translAddressing32Correct ge h hv

-- Lean: the 64-bit addressing proof of the port.
private def TranslAddressingCorrectHyp (ge : Asm.genv) : Prop :=
  ∀ {addr : Op.addressing} {args : List Machregs.mreg} {asmAddr : Asm.addrmode}
    {rs : Asm.regset} {value : Values.val},
    Asmgen.transl_addressing addr args = .OK asmAddr →
    Op.eval_addressing ge (rs .RSP) addr (args.map fun r => rs (Asm.preg_of r)) = some value →
    Values.Val.lessdef value (Asm.eval_addrmode ge asmAddr rs)

private theorem mulScaleLessdef (v : Values.val) (scale : Int) :
    Values.Val.lessdef
      (Values.Val.mull v (.Vlong (Wrd.repr 64 scale)))
      (if scale = 1 then v else
        Values.Val.mull v (.Vlong (Wrd.repr 64 scale))) := by
  by_cases h : scale = 1
  · subst scale
    cases v with
    | Vundef => exact .lessdef_undef _
    | Vint n => exact .lessdef_undef _
    | Vlong n =>
      have hmul : Int64.mul n (Wrd.repr 64 1) = n := by
        have hone : Wrd.repr 64 1 = (1 : I64) := by decide
        rw [hone]
        exact BitVec.mul_one n
      simp only [Values.Val.mull, if_true, hmul]
      exact .lessdef_refl _
    | Vfloat f => exact .lessdef_undef _
    | Vsingle f => exact .lessdef_undef _
    | Vptr b ofs => exact .lessdef_undef _
  · rw [if_neg h]
    exact .lessdef_refl _

private theorem zeroAddlSymbol (ge : Asm.genv) (id : AST.ident) (ofs : Ptrofs) :
    Values.Val.addl (.Vlong 0) (Globalenvs.Genv.symbol_address ge id ofs) =
      Globalenvs.Genv.symbol_address ge id ofs := by
  simp [Globalenvs.Genv.symbol_address]
  split <;> simp [Values.Val.addl, CompCert.Archi.ptr64, Ptrofs.of_int64,
    Wrd.unsigned, Wrd.repr, Ptrofs.add, Wrd.add]

private theorem addlConstLessdef {v v' : Values.val} (h : Values.Val.lessdef v v') (n : I64) :
    Values.Val.lessdef (Values.Val.addl v (.Vlong n)) (Values.Val.addl v' (.Vlong n)) := by
  cases h with
  | lessdef_refl => exact .lessdef_refl _
  | lessdef_undef => exact .lessdef_undef _

private theorem addlLeftLessdef (x : Values.val) {v v' : Values.val} (h : Values.Val.lessdef v v') :
    Values.Val.lessdef (Values.Val.addl x v) (Values.Val.addl x v') := by
  cases h with
  | lessdef_refl => exact .lessdef_refl _
  | lessdef_undef => cases x <;> exact .lessdef_undef _

private theorem zeroAddlLong (n : I64) :
    Values.Val.addl (.Vlong 0) (.Vlong n) = .Vlong n := by
  simp [Values.Val.addl]

private theorem zeroAddlAddlLong (v : Values.val) (n : I64) :
    Values.Val.addl (.Vlong 0) (Values.Val.addl v (.Vlong n)) = Values.Val.addl v (.Vlong n) := by
  cases v <;> simp [Values.Val.addl, CompCert.Archi.ptr64, Ptrofs.of_int64,
    Ptrofs.add, Wrd.add, Wrd.unsigned, Wrd.repr]

private theorem offsetPtrLessdefSigned (sp : Values.val) (ofs : Ptrofs) :
    Values.Val.lessdef (Values.Val.offset_ptr sp ofs)
      (Values.Val.addl sp (.Vlong (Wrd.repr 64 (Ptrofs.signed ofs)))) := by
  have hrepr : Wrd.repr 64 (Ptrofs.signed ofs) = ofs := BitVec.ofInt_toInt
  have hof : Ptrofs.of_int64 (Wrd.repr 64 (Ptrofs.signed ofs)) = ofs := by
    rw [hrepr]
    simp [Ptrofs.of_int64, Wrd.unsigned, Wrd.repr]
  cases sp <;>
    simp [Values.Val.offset_ptr, Values.Val.addl, CompCert.Archi.ptr64, hof] <;>
    first | exact .lessdef_undef _ | exact .lessdef_refl _

private theorem translAddressingCorrect (ge : Asm.genv) :
    TranslAddressingCorrectHyp ge := by
  intro addr args asmAddr rs value htrans heval
  have hmatch := translAddressingMatch htrans
  cases hmatch with
  | indexed n a ir hir =>
      simp [Op.eval_addressing, Op.eval_addressing64, Archi.ptr64] at heval
      cases heval
      rw [ireg_of_eq _ _ hir]
      simp only [Asm.eval_addrmode, Archi.ptr64, CompCert.Archi.ptr64, if_true, evalAddrmode64_unfold,
        zeroAddlLong]
      exact .lessdef_refl _
  | indexed2 n a b ia ib hia hib =>
      simp [Op.eval_addressing, Op.eval_addressing64, Archi.ptr64] at heval
      cases heval
      rw [ireg_of_eq _ _ hia, ireg_of_eq _ _ hib]
      simp only [Asm.eval_addrmode, Archi.ptr64, CompCert.Archi.ptr64, if_true, evalAddrmode64_unfold,
        zeroAddlLong]
      rw [← Values.Val.addl_assoc]
      exact .lessdef_refl _
  | scaled scale n a ir hir =>
      simp [Op.eval_addressing, Op.eval_addressing64, Archi.ptr64] at heval
      cases heval
      rw [ireg_of_eq _ _ hir]
      simp only [Asm.eval_addrmode, Archi.ptr64, CompCert.Archi.ptr64, if_true, evalAddrmode64_unfold,
        zeroAddlAddlLong]
      exact addlConstLessdef (mulScaleLessdef (rs (.IR ir)) scale) _
  | indexed2scaled scale n a b ia ib hia hib =>
      simp [Op.eval_addressing, Op.eval_addressing64, Archi.ptr64] at heval
      cases heval
      rw [ireg_of_eq _ _ hia, ireg_of_eq _ _ hib]
      simp only [Asm.eval_addrmode, Archi.ptr64, CompCert.Archi.ptr64, if_true, evalAddrmode64_unfold]
      exact addlLeftLessdef _
        (addlConstLessdef (mulScaleLessdef (rs (.IR ib)) scale) _)
  | global id ofs =>
      simp [Op.eval_addressing, Op.eval_addressing64, Archi.ptr64] at heval
      cases heval
      simp only [Asm.eval_addrmode, Archi.ptr64, CompCert.Archi.ptr64, if_true, evalAddrmode64_unfold]
      rw [zeroAddlSymbol, zeroAddlSymbol]
      exact .lessdef_refl _
  | based id ofs a ir hir =>
      simp [Op.eval_addressing, Op.eval_addressing64, Archi.ptr64] at heval
  | basedscaled scale id ofs a ir hir =>
      simp [Op.eval_addressing, Op.eval_addressing64, Archi.ptr64] at heval
  | instack ofs =>
      simp [Op.eval_addressing, Op.eval_addressing64, Archi.ptr64] at heval
      subst value
      simp only [Asm.eval_addrmode, Archi.ptr64, CompCert.Archi.ptr64, if_true, evalAddrmode64_unfold,
        zeroAddlLong]
      exact offsetPtrLessdefSigned _ _

theorem transl_addressing_mode_64_correct (ge : Asm.genv) :
    ∀ (addr : Op.addressing) (args : List Machregs.mreg) (am : Asm.addrmode) (rs : Asm.regset) (v : Values.val),
    Asmgen.transl_addressing addr args = .OK am →
    Op.eval_addressing64 ge (rs .RSP) addr (List.map rs (List.map Asm.preg_of args)) = some v →
    Values.Val.lessdef v (Asm.eval_addrmode64 ge am rs) := by
  intro addr args am rs v h hv
  rw [List.map_map] at hv
  exact translAddressingCorrect ge h hv

theorem transl_addressing_mode_correct (ge : Asm.genv) :
    ∀ (addr : Op.addressing) (args : List Machregs.mreg) (am : Asm.addrmode) (rs : Asm.regset) (v : Values.val),
    Asmgen.transl_addressing addr args = .OK am →
    Op.eval_addressing ge (rs .RSP) addr (List.map rs (List.map Asm.preg_of args)) = some v →
    Values.Val.lessdef v (Asm.eval_addrmode ge am rs) := fun addr args am rs v h hv =>
  transl_addressing_mode_64_correct ge _ _ _ _ _ h hv

-- Lean: helpers of `normalize_addrmode_64_correct`.
theorem normalize_addrmode_32_correct (ge : Asm.genv) :
    ∀ (addr : Asm.addrmode) (rs : Asm.regset),
    Asm.eval_addrmode32 ge (Asmgen.normalize_addrmode_32 addr) rs = Asm.eval_addrmode32 ge addr rs := by
  intro addr rs
  rcases addr with ⟨base, index, const⟩
  cases const with
  | inr symbol => rfl
  | inl n =>
      simp only [Asmgen.normalize_addrmode_32, evalAddrmode32_unfold]
      have hrepr : Wrd.repr 32 (Wrd.signed (Wrd.repr 32 n)) = Wrd.repr 32 n :=
        BitVec.ofInt_toInt
      rw [hrepr]

private theorem addlZeroThenConst (value : Values.val) (n : I64) :
    Values.Val.addl value (.Vlong n) =
      Values.Val.addl (Values.Val.addl value (.Vlong 0)) (.Vlong n) := by
  cases value <;> simp [Values.Val.addl, CompCert.Archi.ptr64, Ptrofs.of_int64,
    Ptrofs.add, Wrd.add, Wrd.unsigned, Wrd.repr]

private theorem shiftSymbolAddressToInt64 (ge : Asm.genv) (id : AST.ident)
    (ofs : Ptrofs) :
    Globalenvs.Genv.symbol_address ge id ofs =
      Values.Val.addl (Globalenvs.Genv.symbol_address ge id Ptrofs.zero)
        (.Vlong (Ptrofs.to_int64 ofs)) := by
  unfold Globalenvs.Genv.symbol_address
  split
  · simp only [Values.Val.addl]
    rw [show CompCert.Archi.ptr64 = true by rfl]
    simp [Ptrofs.of_int64_to_int64]
    exact (BitVec.zero_add ofs).symm
  · rfl

theorem normalize_addrmode_64_correct (ge : Asm.genv) :
    ∀ (addr : Asm.addrmode) (rs : Asm.regset),
    Asm.eval_addrmode64 ge addr rs =
      match Asmgen.normalize_addrmode_64 addr with
      | (addr', none) => Asm.eval_addrmode64 ge addr' rs
      | (addr', some delta) =>
          Values.Val.addl (Asm.eval_addrmode64 ge addr' rs) (.Vlong delta) := by
  intro addr rs
  rcases addr with ⟨base, index, const⟩
  cases const with
  | inl n =>
      by_cases h : Op.offset_in_range n = true
      · simp [Asmgen.normalize_addrmode_64, h]
      · simp only [Asmgen.normalize_addrmode_64, if_neg h, evalAddrmode64_unfold]
        have hz : Wrd.repr 64 0 = (0 : I64) := by decide
        rw [hz]
        let indexValue := match index with
          | none => Values.val.Vlong 0
          | some (r, scale) => if scale = 1 then rs (.IR r)
              else Values.Val.mull (rs (.IR r)) (.Vlong (Wrd.repr 64 scale))
        let baseValue := match base with
          | none => Values.val.Vlong 0
          | some r => rs (.IR r)
        change Values.Val.addl baseValue (Values.Val.addl indexValue (.Vlong (Wrd.repr 64 n))) =
          Values.Val.addl (Values.Val.addl baseValue (Values.Val.addl indexValue (.Vlong 0)))
            (.Vlong (Wrd.repr 64 n))
        rw [addlZeroThenConst indexValue (Wrd.repr 64 n)]
        exact (Values.Val.addl_assoc _ _ _).symm
  | inr symbol =>
      rcases symbol with ⟨id, ofs⟩
      by_cases h : Op.ptroffset_in_range ofs = true
      · simp [Asmgen.normalize_addrmode_64, Archi.ptr64, CompCert.Archi.ptr64, h]
      · simp only [Asmgen.normalize_addrmode_64, Archi.ptr64, CompCert.Archi.ptr64, Bool.not_true,
          Bool.or_false, if_neg h, Asm.eval_addrmode64]
        rw [shiftSymbolAddressToInt64]
        let indexValue := match index with
          | none => Values.val.Vlong 0
          | some (r, scale) => if scale = 1 then rs (.IR r)
              else Values.Val.mull (rs (.IR r)) (.Vlong (Wrd.repr 64 scale))
        let baseValue := match base with
          | none => Values.val.Vlong 0
          | some r => rs (.IR r)
        change Values.Val.addl baseValue
            (Values.Val.addl indexValue
              (Values.Val.addl (Globalenvs.Genv.symbol_address ge id Ptrofs.zero) (.Vlong _))) =
          Values.Val.addl (Values.Val.addl baseValue
            (Values.Val.addl indexValue (Globalenvs.Genv.symbol_address ge id Ptrofs.zero))) (.Vlong _)
        rw [← Values.Val.addl_assoc indexValue]
        exact (Values.Val.addl_assoc _ _ _).symm

/-- Processor conditions and comparisons -/
theorem compare_ints_spec :
    ∀ (rs : Asm.regset) (v1 v2 : Values.val) (m : Mem.mem),
    let rs' := Asm.nextinstr (Asm.compare_ints v1 v2 rs m)
    rs' (.CR .ZF) = Values.Val.cmpu (Mem.valid_pointer m) .Ceq v1 v2 ∧
    rs' (.CR .CF) = Values.Val.cmpu (Mem.valid_pointer m) .Clt v1 v2 ∧
    rs' (.CR .SF) = Values.Val.negative (Values.Val.sub v1 v2) ∧
    rs' (.CR .OF) = Values.Val.sub_overflow v1 v2 ∧
    (∀ r, Asm.data_preg r = true → rs' r = rs r) := by
  intro rs v1 v2 m rs'
  refine ⟨by simp [rs', Asm.nextinstr, Asm.compare_ints, Asm.Regset.set],
    by simp [rs', Asm.nextinstr, Asm.compare_ints, Asm.Regset.set],
    by simp [rs', Asm.nextinstr, Asm.compare_ints, Asm.Regset.set],
    by simp [rs', Asm.nextinstr, Asm.compare_ints, Asm.Regset.set], ?_⟩
  intro r hdata
  cases r <;> simp_all [rs', Asm.data_preg, Asm.nextinstr, Asm.compare_ints, Asm.Regset.set]

-- Lean: the simplification lemmas of the condition proofs are local to this section (and to
-- section `OPCOND` below), as they were local to the port's condition modules.
section FLAGS

-- Lean: the flags of Rocq's `compare_ints`/`compare_longs` (`Val.cmpu`, `Val.cmplu`, `Int.negative`,
-- `Int.sub_overflow`) in the form computed by the scripts of this section (`Val.cmpu_bool`,
-- `Int.signed`); Rocq's proofs use `Int.lt_sub_overflow` and `simpl`.
private theorem signed_sub_overflow {w : Nat} [Integers.WORDSIZE w] (x y : Wrd w) :
    Wrd.sub_overflow x y Wrd.zero =
      (if Wrd.signed (x - y) ≠ Wrd.signed x - Wrd.signed y then Wrd.one else Wrd.zero) := by
  unfold Wrd.sub_overflow
  have h0 : Wrd.signed (Wrd.zero : Wrd w) = 0 := Wrd.signed_zero
  simp only [h0, Int.sub_zero]
  have hsub : x - y = Wrd.sub x y := rfl
  by_cases hr : Wrd.min_signed w ≤ Wrd.signed x - Wrd.signed y ∧
      Wrd.signed x - Wrd.signed y ≤ Wrd.max_signed w
  · rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hr), if_neg]
    rw [hsub, Wrd.sub_signed]
    exact fun h => h (Wrd.signed_repr _ hr)
  · rw [if_neg (by simpa [Bool.and_eq_true, decide_eq_true_eq] using hr), if_pos]
    intro h
    apply hr
    rw [← h]
    exact Wrd.signed_range _

@[local simp high] private theorem sub_overflow_vint (x y : I32) :
    Values.Val.sub_overflow (.Vint x) (.Vint y) =
      Values.Val.of_bool (Wrd.signed (x - y) ≠ Wrd.signed x - Wrd.signed y) := by
  simp only [Values.Val.sub_overflow, signed_sub_overflow]
  by_cases h : Wrd.signed (x - y) ≠ Wrd.signed x - Wrd.signed y <;> simp [h, Values.Val.of_bool] <;> rfl

@[local simp high] private theorem subl_overflow_vlong (x y : I64) :
    Values.Val.subl_overflow (.Vlong x) (.Vlong y) =
      Values.Val.of_bool (Wrd.signed (x - y) ≠ Wrd.signed x - Wrd.signed y) := by
  simp only [Values.Val.subl_overflow, signed_sub_overflow]
  by_cases h : Wrd.signed (x - y) ≠ Wrd.signed x - Wrd.signed y <;> simp [h, Values.Val.of_bool] <;> rfl

@[local simp high] private theorem negative_vint (x : I32) :
    Values.Val.negative (.Vint x) = Values.Val.of_bool (Wrd.signed x < 0) := by
  simp only [Values.Val.negative, Wrd.negative, Wrd.lt, Wrd.signed_zero]
  by_cases h : Wrd.signed x < 0 <;> simp [h, Values.Val.of_bool] <;> rfl

@[local simp high] private theorem negativel_vlong (x : I64) :
    Values.Val.negativel (.Vlong x) = Values.Val.of_bool (Wrd.signed x < 0) := by
  simp only [Values.Val.negativel, Wrd.negative, Wrd.lt, Wrd.signed_zero]
  by_cases h : Wrd.signed x < 0 <;> simp [h, Values.Val.of_bool] <;> rfl

@[local simp high] private theorem maketotal_cmplu (f : Values.block → Int → Bool) (c : Comparison)
    (x y : Values.val) :
    Values.Val.maketotal (Values.Val.cmplu f c x y) = Values.Val.of_optbool (Values.Val.cmplu_bool f c x y) := by
  unfold Values.Val.maketotal Values.Val.cmplu
  cases Values.Val.cmplu_bool f c x y <;> try rfl
  rename_i b; cases b <;> rfl

attribute [local simp] Values.Val.cmpu

-- Lean: flag computations (Rocq: `Int.sub_overflow`/`Int.negative` lemmas and `simpl`).
private theorem signedSubFlag32 (x y : I32) :
    Bool.xor
      (!decide ((x - y).toInt = x.toInt - y.toInt))
      (decide ((x - y).toInt < 0)) =
    decide (x.toInt < y.toInt) := by
  classical
  have hxlo := BitVec.le_toInt (x := x)
  have hxhi := BitVec.toInt_lt (x := x)
  have hylo := BitVec.le_toInt (x := y)
  have hyhi := BitVec.toInt_lt (x := y)
  have hsub := BitVec.toInt_sub (x := x) (y := y)
  have hlo := BitVec.toInt_sub_toInt_lt_twoPow_iff (x := x) (y := y)
  have hhi := BitVec.twoPow_le_toInt_sub_toInt_iff (x := x) (y := y)
  by_cases heq : (x - y).toInt = x.toInt - y.toInt
  · simp [heq]
    omega
  · simp [heq]
    have hp31 : (2 : Int) ^ 31 = 2147483648 := by decide
    have hp32 : (2 : Int) ^ 32 = 4294967296 := by decide
    simp only [hp31, hp32] at hxlo hxhi hylo hyhi hlo hhi hsub
    have hout : x.toInt - y.toInt < -2147483648 ∨
        2147483648 ≤ x.toInt - y.toInt := by
      by_cases hl : x.toInt - y.toInt < -2147483648
      · exact .inl hl
      · right
        apply Classical.byContradiction
        intro hh
        have hbmod : (x.toInt - y.toInt).bmod 4294967296 =
            x.toInt - y.toInt := Int.bmod_eq_of_le (by omega) (by omega)
        exact heq (hsub.trans hbmod)
    rcases hout with hlo' | hhi'
    · have hsign := hlo.mp hlo'
      have hbne : (x.toInt - y.toInt).bmod 4294967296 ≠
          x.toInt - y.toInt := by
        intro hb
        exact heq (hsub.trans hb)
      have hsign' : 0 ≤ (x.toInt - y.toInt).bmod 4294967296 := by
        simpa [hp32] using hsign.2.2
      have hbnonneg : ¬((x.toInt - y.toInt).bmod 4294967296 < 0) := by omega
      have hxy : x.toInt < y.toInt := by omega
      simp [hbne, hbnonneg, hxy]
    · have hsign := hhi.mp hhi'
      have hbne : (x.toInt - y.toInt).bmod 4294967296 ≠
          x.toInt - y.toInt := by
        intro hb
        exact heq (hsub.trans hb)
      have hbneg : (x.toInt - y.toInt).bmod 4294967296 < 0 := by
        simpa [hp32] using hsign.2.2
      have hnxy : ¬(x.toInt < y.toInt) := by omega
      simp [hbne, hbneg, hnxy]

private theorem flagEqOne (b : Bool) :
    (match Values.Val.of_bool b with | .Vint z => some (z == (1 : I32)) | _ => none) =
      some b := by cases b <;> decide

private theorem flagEqZero (b : Bool) :
    (match Values.Val.of_bool b with | .Vint z => some (z == (0 : I32)) | _ => none) =
      some (!b) := by cases b <;> decide

private theorem zero32NeOne32 : ¬((0 : I32) = (1 : I32)) := by decide

private theorem one32NeZero32 : ¬((1 : I32) = (0 : I32)) := by decide

private theorem eqZero32NeOne32 {n : I32} (h : (0 : I32) = n) : n ≠ 1 := by
  subst n
  decide

private theorem eqOne32NeZero32 {n : I32} (h : (1 : I32) = n) : n ≠ 0 := by
  subst n
  decide

private theorem flagOfOptBoolOne (ob : Option Bool) :
    (match Values.Val.of_optbool ob with
      | .Vint value => some (value == Wrd.one)
      | _ => none) = ob := by
  cases ob with
  | none => rfl
  | some b => cases b <;> decide

private theorem flagOfOptBoolZero (ob : Option Bool) :
    (match Values.Val.of_optbool ob with
      | .Vint value => some (value == Wrd.zero)
      | _ => none) = ob.map (!·) := by
  cases ob with
  | none => rfl
  | some b => cases b <;> decide

private theorem flagOfSomeBoolOne (b : Bool) :
    (match Values.Val.of_optbool (some b) with
      | .Vint value => some (value == (1 : I32))
      | _ => none) = some b := by
  cases b <;> decide

private theorem flagOfSomeBoolZero (b : Bool) :
    (match Values.Val.of_optbool (some b) with
      | .Vint value => some (value == (0 : I32))
      | _ => none) = some (!b) := by
  cases b <;> decide

attribute [local simp] zero32NeOne32 one32NeZero32 eqZero32NeOne32 eqOne32NeZero32
  flagOfSomeBoolOne flagOfSomeBoolZero

private theorem flagXorOne (a b : Bool) :
    (match Values.Val.of_bool a, Values.Val.of_bool b with
     | .Vint x, .Vint y => some (Wrd.xor x y == (1 : I32))
     | _, _ => none) = some (a != b) := by cases a <;> cases b <;> decide

private theorem flagXorOr (a b e : Bool) :
    (match Values.Val.of_bool a, Values.Val.of_bool b, Values.Val.of_bool e with
     | .Vint x, .Vint y, .Vint z => some (Wrd.xor x y == (1 : I32) || z == (1 : I32))
     | _, _, _ => none) = some ((a != b) || e) := by
  cases a <;> cases b <;> cases e <;> decide

private theorem flagXorZeroAnd (a b e : Bool) :
    (match Values.Val.of_bool a, Values.Val.of_bool b, Values.Val.of_bool e with
     | .Vint x, .Vint y, .Vint z => some (Wrd.xor x y == (0 : I32) && z == (0 : I32))
     | _, _, _ => none) = some (!(a != b) && !e) := by
  cases a <;> cases b <;> cases e <;> decide

private theorem flagXorZero (a b : Bool) :
    (match Values.Val.of_bool a, Values.Val.of_bool b with
     | .Vint x, .Vint y => some (Wrd.xor x y == (0 : I32))
     | _, _ => none) = some (!(a != b)) := by cases a <;> cases b <;> decide

private theorem signedGtFlag32 (x y : I32) (zero : I32) (hzero : zero = 0) :
    (match
      Values.Val.of_bool (!decide ((x - y).toInt = x.toInt - y.toInt)),
      Values.Val.of_bool (decide ((x - y).toInt < 0)), Values.Val.of_bool (x == y) with
     | .Vint o, .Vint s, .Vint z =>
        some (Wrd.xor o s == zero && z == zero)
     | _, _, _ => none) = some (decide (y.toInt < x.toInt)) := by
  subst zero
  refine (flagXorZeroAnd _ _ _).trans (congrArg some ?_)
  have hf := signedSubFlag32 x y
  have heqb : (x == y) = decide (x.toInt = y.toInt) := by
    by_cases hxy : x = y <;> simp [hxy, BitVec.toInt_inj]
  have horder : (!decide (x.toInt < y.toInt) &&
      !decide (x.toInt = y.toInt)) = decide (y.toInt < x.toInt) := by
    by_cases hxy : x.toInt < y.toInt <;>
      by_cases heq : x.toInt = y.toInt <;>
      by_cases hyx : y.toInt < x.toInt <;> simp [hxy, heq, hyx] <;> omega
  cases ha : decide ((x - y).toInt = x.toInt - y.toInt) <;>
    cases hb : decide ((x - y).toInt < 0) <;>
    cases hc : decide (x.toInt < y.toInt) <;>
    cases he : decide (x.toInt = y.toInt) <;>
    cases hd : decide (y.toInt < x.toInt) <;>
    simp only [ha, hb, hc, he, hd, heqb, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
      Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true,
      Bool.xor] at hf horder ⊢
  all_goals simp_all

private theorem evalExtcondSigned32 (c : Comparison) (x y : I32)
    (rs : Asm.regset) (m : Mem.mem) :
    Asm.eval_testcond (Asmgen.testcond_for_signed_comparison c)
      (Asm.nextinstr (Asm.compare_ints (.Vint x) (.Vint y) rs m)) =
    some (Wrd.cmp c x y) := by
  cases c <;> simp [Asmgen.testcond_for_signed_comparison, Asm.eval_testcond, Asm.compare_ints,
    Values.Val.sub, Values.Val.cmpu_bool, Values.Val.cmp_different_blocks,
    Wrd.cmp, Wrd.cmpu, Wrd.lt, Wrd.ltu, Wrd.eq, Asm.nextinstr,
    Asm.Regset.set]
  · exact flagEqOne _
  · exact flagEqZero _
  · exact (flagXorOne _ _).trans (congrArg some (signedSubFlag32 x y))
  · refine (flagXorOr _ _ _).trans (congrArg some ?_)
    have hf : ((!decide ((x - y).toInt = x.toInt - y.toInt)) !=
        decide ((x - y).toInt < 0)) = decide (x.toInt < y.toInt) := by
      simpa [Bool.xor] using signedSubFlag32 x y
    have heqb : (x == y) = decide (x.toInt = y.toInt) := by
      by_cases hxy : x = y <;> simp [hxy, BitVec.toInt_inj]
    change (((!decide ((x - y).toInt = x.toInt - y.toInt)) !=
      decide ((x - y).toInt < 0)) || x == y) = !decide (y.toInt < x.toInt)
    rw [hf, heqb]
    by_cases hxy : x.toInt < y.toInt <;>
      by_cases heq : x.toInt = y.toInt <;>
      by_cases hyx : y.toInt < x.toInt <;> simp [hxy, heq, hyx] <;> omega
  · exact signedGtFlag32 x y _ rfl
  · exact (flagXorZero _ _).trans
      (congrArg some (congrArg (fun b => !b) (signedSubFlag32 x y)))

private theorem evalExtcondUnsigned32 (c : Comparison) (v₁ v₂ : Values.val)
    (rs : Asm.regset) (m : Mem.mem) (b : Bool)
    (heval : Values.Val.cmpu_bool (Mem.valid_pointer m) c v₁ v₂ = some b) :
    Asm.eval_testcond (Asmgen.testcond_for_unsigned_comparison c)
      (Asm.nextinstr (Asm.compare_ints v₁ v₂ rs m)) = some b := by
  cases v₁ <;> cases v₂ <;> cases c <;>
    simp [Asmgen.testcond_for_unsigned_comparison, Asm.eval_testcond, Asm.compare_ints,
      Asm.nextinstr, Asm.Regset.set, Values.Val.cmpu_bool, Values.Val.cmp_different_blocks,
      Wrd.cmpu, Wrd.ltu, Wrd.eq,
      CompCert.Archi.ptr64, Ptrofs.cmpu] at heval ⊢
  all_goals try { split at heval ⊢ <;> simp_all [flagEqOne, flagEqZero] }
  all_goals try { split <;> simp_all [flagEqOne, flagEqZero] }
  case Vint.Vint.Ceq x y =>
    exact (flagEqOne _).trans (congrArg some heval)
  case Vint.Vint.Cne x y =>
    cases hxy : x == y <;> cases b <;>
      simp [Values.Val.of_bool, Values.Vtrue, Values.Vfalse, hxy] at heval ⊢
  case Vint.Vint.Clt x y =>
    exact (flagEqOne _).trans (congrArg some heval)
  case Vint.Vint.Cle x y =>
    rcases Nat.lt_trichotomy x.toNat y.toNat with hxy | heq | hyx
    · have hne : x ≠ y := by intro h; subst y; omega
      cases b <;> simp [Values.Val.of_bool, Values.Vtrue, Values.Vfalse,
        Wrd.ltu, Wrd.unsigned, Wrd.eq, hxy, hne] at heval ⊢ <;> omega
    · have hxy : x = y := BitVec.toNat_inj.mp heq
      subst y
      cases b <;> simp [Values.Val.of_bool, Values.Vtrue, Values.Vfalse,
        Wrd.ltu, Wrd.unsigned, Wrd.eq] at heval ⊢
    · have hne : x ≠ y := by intro h; subst y; omega
      cases b <;> simp [Values.Val.of_bool, Values.Vtrue, Values.Vfalse,
        Wrd.ltu, Wrd.unsigned, Wrd.eq, hyx, hne,
        Nat.not_lt_of_ge (Nat.le_of_lt hyx)] at heval ⊢
  case Vint.Vint.Cgt x y =>
    rcases Nat.lt_trichotomy x.toNat y.toNat with hxy | heq | hyx
    · have hne : x ≠ y := by intro h; subst y; omega
      cases b <;> simp [Values.Val.of_bool, Values.Vtrue, Values.Vfalse,
        Wrd.ltu, Wrd.unsigned, Wrd.eq, hxy, hne,
        Nat.not_lt_of_ge (Nat.le_of_lt hxy)] at heval ⊢
    · have hxy : x = y := BitVec.toNat_inj.mp heq
      subst y
      cases b <;> simp [Values.Val.of_bool, Values.Vtrue, Values.Vfalse,
        Wrd.ltu, Wrd.unsigned, Wrd.eq] at heval ⊢
    · have hne : x ≠ y := by intro h; subst y; omega
      have hnlt : ¬ x.toNat < y.toNat := Nat.not_lt_of_ge (Nat.le_of_lt hyx)
      cases b <;> simp [Values.Val.of_bool, Values.Vtrue, Values.Vfalse,
        Wrd.ltu, Wrd.unsigned, Wrd.eq, hyx, hne, hnlt] at heval ⊢
  case Vint.Vint.Cge x y =>
    by_cases hxy : x.toNat < y.toNat <;> cases b <;>
      simp [Values.Val.of_bool, Values.Vtrue, Values.Vfalse,
        Wrd.ltu, Wrd.unsigned, hxy] at heval ⊢

theorem testcond_for_signed_comparison_32_correct :
    ∀ (c : Comparison) (v1 v2 : Values.val) (rs : Asm.regset) (m : Mem.mem) (b : Bool),
    Values.Val.cmp_bool c v1 v2 = some b →
    Asm.eval_testcond (Asmgen.testcond_for_signed_comparison c) (Asm.nextinstr (Asm.compare_ints v1 v2 rs m)) = some b := by
  intro c v1 v2 rs m b h
  cases v1 <;> cases v2 <;> simp [Values.Val.cmp_bool] at h
  rename_i x y
  simpa [h] using evalExtcondSigned32 c x y rs m

theorem testcond_for_unsigned_comparison_32_correct :
    ∀ (c : Comparison) (v1 v2 : Values.val) (rs : Asm.regset) (m : Mem.mem) (b : Bool),
    Values.Val.cmpu_bool (Mem.valid_pointer m) c v1 v2 = some b →
    Asm.eval_testcond (Asmgen.testcond_for_unsigned_comparison c) (Asm.nextinstr (Asm.compare_ints v1 v2 rs m)) = some b := fun c v1 v2 rs m b h =>
  evalExtcondUnsigned32 c v1 v2 rs m b h

theorem compare_longs_spec :
    ∀ (rs : Asm.regset) (v1 v2 : Values.val) (m : Mem.mem),
    let rs' := Asm.nextinstr (Asm.compare_longs v1 v2 rs m)
    rs' (.CR .ZF) = Values.Val.maketotal (Values.Val.cmplu (Mem.valid_pointer m) .Ceq v1 v2) ∧
    rs' (.CR .CF) = Values.Val.maketotal (Values.Val.cmplu (Mem.valid_pointer m) .Clt v1 v2) ∧
    rs' (.CR .SF) = Values.Val.negativel (Values.Val.subl v1 v2) ∧
    rs' (.CR .OF) = Values.Val.subl_overflow v1 v2 ∧
    (∀ r, Asm.data_preg r = true → rs' r = rs r) := by
  intro rs v1 v2 m rs'
  refine ⟨by simp [rs', Asm.nextinstr, Asm.compare_longs, Asm.Regset.set],
    by simp [rs', Asm.nextinstr, Asm.compare_longs, Asm.Regset.set],
    by simp [rs', Asm.nextinstr, Asm.compare_longs, Asm.Regset.set],
    by simp [rs', Asm.nextinstr, Asm.compare_longs, Asm.Regset.set], ?_⟩
  intro r hdata
  cases r <;> simp_all [rs', Asm.data_preg, Asm.nextinstr, Asm.compare_longs, Asm.Regset.set]

-- Lean: signed 64-bit subtraction flags.
private theorem signedSubFlag64 (x y : I64) :
    Bool.xor
      (!decide ((x - y).toInt = x.toInt - y.toInt))
      (decide ((x - y).toInt < 0)) =
    decide (x.toInt < y.toInt) := by
  classical
  have hxlo := BitVec.le_toInt (x := x)
  have hxhi := BitVec.toInt_lt (x := x)
  have hylo := BitVec.le_toInt (x := y)
  have hyhi := BitVec.toInt_lt (x := y)
  have hsub := BitVec.toInt_sub (x := x) (y := y)
  have hlo := BitVec.toInt_sub_toInt_lt_twoPow_iff (x := x) (y := y)
  have hhi := BitVec.twoPow_le_toInt_sub_toInt_iff (x := x) (y := y)
  by_cases heq : (x - y).toInt = x.toInt - y.toInt
  · simp [heq]
    omega
  · simp [heq]
    have hp63 : (2 : Int) ^ 63 = 9223372036854775808 := by decide
    have hp64 : (2 : Int) ^ 64 = 18446744073709551616 := by decide
    simp only [hp63, hp64] at hxlo hxhi hylo hyhi hlo hhi hsub
    have hout : x.toInt - y.toInt < -9223372036854775808 ∨
        9223372036854775808 ≤ x.toInt - y.toInt := by
      by_cases hl : x.toInt - y.toInt < -9223372036854775808
      · exact .inl hl
      · right
        apply Classical.byContradiction
        intro hh
        have hbmod : (x.toInt - y.toInt).bmod 18446744073709551616 =
            x.toInt - y.toInt := Int.bmod_eq_of_le (by omega) (by omega)
        exact heq (hsub.trans hbmod)
    rcases hout with hlo' | hhi'
    · have hsign := hlo.mp hlo'
      have hbne : (x.toInt - y.toInt).bmod 18446744073709551616 ≠
          x.toInt - y.toInt := by intro hb; exact heq (hsub.trans hb)
      have hsign' : 0 ≤ (x.toInt - y.toInt).bmod 18446744073709551616 := by
        simpa [hp64] using hsign.2.2
      have hbnonneg : ¬((x.toInt - y.toInt).bmod 18446744073709551616 < 0) := by omega
      have hxy : x.toInt < y.toInt := by omega
      simp [hbne, hbnonneg, hxy]
    · have hsign := hhi.mp hhi'
      have hbne : (x.toInt - y.toInt).bmod 18446744073709551616 ≠
          x.toInt - y.toInt := by intro hb; exact heq (hsub.trans hb)
      have hbneg : (x.toInt - y.toInt).bmod 18446744073709551616 < 0 := by
        simpa [hp64] using hsign.2.2
      have hnxy : ¬(x.toInt < y.toInt) := by omega
      simp [hbne, hbneg, hnxy]

theorem int64_sub_overflow :
    ∀ (x y : Int64.int),
    Int.xor (Int.repr (Int64.unsigned (Int64.sub_overflow x y Int64.zero)))
      (Int.repr (Int64.unsigned (Int64.negative (Int64.sub x y)))) =
    (if Int64.lt x y then Int.one else Int.zero) := by
  intro x y
  have hxlo := BitVec.le_toInt (x := x)
  have hxhi := BitVec.toInt_lt (x := x)
  have hylo := BitVec.le_toInt (x := y)
  have hyhi := BitVec.toInt_lt (x := y)
  have h63 : (2 : Int) ^ (64 - 1) = 9223372036854775808 := by decide
  rw [h63] at hxlo hxhi hylo hyhi
  have hz : (0 : BitVec 64).toInt = 0 := by decide
  have hmin : Wrd.min_signed 64 = -9223372036854775808 := by decide
  have hmax : Wrd.max_signed 64 = 9223372036854775807 := by decide
  have hsub : (x - y).toInt = (x.toInt - y.toInt).bmod 18446744073709551616 :=
    BitVec.toInt_sub (x := x) (y := y)
  simp only [Int64.sub_overflow, Wrd.sub_overflow, Int64.negative, Wrd.negative, Int64.lt,
    Wrd.lt, Int64.sub, Wrd.sub, Wrd.signed, Int64.zero, Wrd.zero, hmin, hmax, hz, Int.sub_zero,
    hsub, Int.bmod_def]
  have hm : ((18446744073709551616 : Nat) : Int) = 18446744073709551616 := rfl
  simp only [hm]
  generalize hs : x.toInt - y.toInt = s at *
  by_cases hlt : x.toInt < y.toInt
  · have hs0 : s < 0 := by omega
    by_cases hlo : -9223372036854775808 ≤ s
    · have hmod : s % 18446744073709551616 = s + 18446744073709551616 := by omega
      simp [hlt, hlo, hmod, show s ≤ 9223372036854775807 by omega,
        show ¬ (s + 18446744073709551616 < (18446744073709551616 + 1) / 2) by omega,
        show s + 18446744073709551616 - 18446744073709551616 < 0 by omega]
      repeat' split
      all_goals first | decide | omega
    · have hmod : s % 18446744073709551616 = s + 18446744073709551616 := by omega
      simp [hlt, hlo, hmod, show s + 18446744073709551616 < (18446744073709551616 + 1) / 2 by omega,
        show ¬ (s + 18446744073709551616 < 0) by omega]
      repeat' split
      all_goals first | decide | omega
  · have hs0 : 0 ≤ s := by omega
    by_cases hhi : s ≤ 9223372036854775807
    · have hmod : s % 18446744073709551616 = s := by omega
      simp [hlt, hhi, hmod, show -9223372036854775808 ≤ s by omega,
        show s < (18446744073709551616 + 1) / 2 by omega, show ¬ s < 0 by omega]
      repeat' split
      all_goals first | decide | omega
    · have hmod : s % 18446744073709551616 = s := by omega
      simp [hlt, hhi, hmod, show ¬ (s < (18446744073709551616 + 1) / 2) by omega,
        show s - 18446744073709551616 < 0 by omega]
      repeat' split
      all_goals first | decide | omega

-- Lean: the signed 64-bit comparison through `eval_testcond`.
private theorem signedGtFlag64 (x y : I64) :
    (match
      Values.Val.of_bool (!decide ((x - y).toInt = x.toInt - y.toInt)),
      Values.Val.of_bool (decide ((x - y).toInt < 0)), Values.Val.of_bool (x == y) with
     | .Vint o, .Vint s, .Vint z =>
        some (Wrd.xor o s == (0 : I32) && z == (0 : I32))
     | _, _, _ => none) = some (decide (y.toInt < x.toInt)) := by
  refine (flagXorZeroAnd _ _ _).trans (congrArg some ?_)
  have hf := signedSubFlag64 x y
  have heqb : (x == y) = decide (x.toInt = y.toInt) := by
    by_cases hxy : x = y <;> simp [hxy, BitVec.toInt_inj]
  have horder : (!decide (x.toInt < y.toInt) &&
      !decide (x.toInt = y.toInt)) = decide (y.toInt < x.toInt) := by
    by_cases hxy : x.toInt < y.toInt <;>
      by_cases heq : x.toInt = y.toInt <;>
      by_cases hyx : y.toInt < x.toInt <;> simp [hxy, heq, hyx] <;> omega
  cases ha : decide ((x - y).toInt = x.toInt - y.toInt) <;>
    cases hb : decide ((x - y).toInt < 0) <;>
    cases hc : decide (x.toInt < y.toInt) <;>
    cases he : decide (x.toInt = y.toInt) <;>
    cases hd : decide (y.toInt < x.toInt) <;>
    simp only [ha, hb, hc, he, hd, heqb, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
      Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true,
      Bool.xor] at hf horder ⊢
  all_goals simp_all

private theorem evalExtcondSigned64 (c : Comparison) (x y : I64)
    (rs : Asm.regset) (m : Mem.mem) :
    Asm.eval_testcond (Asmgen.testcond_for_signed_comparison c)
      (Asm.nextinstr (Asm.compare_longs (.Vlong x) (.Vlong y) rs m)) =
    some (Wrd.cmp c x y) := by
  cases c <;> simp [Asmgen.testcond_for_signed_comparison, Asm.eval_testcond, Asm.compare_longs,
    Values.Val.sub, Values.Val.cmpu_bool, Values.Val.cmp_different_blocks, Values.Val.cmplu_bool, Values.Val.subl,
    CompCert.Archi.ptr64, Int64.cmpu, Int64.sub,
    Wrd.cmp, Wrd.cmpu, Wrd.lt, Wrd.ltu, Wrd.eq, Asm.nextinstr,
    Asm.Regset.set]
  · exact flagEqOne _
  · exact flagEqZero _
  · exact (flagXorOne _ _).trans (congrArg some (signedSubFlag64 x y))
  · refine (flagXorOr _ _ _).trans (congrArg some ?_)
    have hf : ((!decide ((x - y).toInt = x.toInt - y.toInt)) !=
        decide ((x - y).toInt < 0)) = decide (x.toInt < y.toInt) := by
      simpa [Bool.xor] using signedSubFlag64 x y
    have heqb : (x == y) = decide (x.toInt = y.toInt) := by
      by_cases hxy : x = y <;> simp [hxy, BitVec.toInt_inj]
    change (((!decide ((x - y).toInt = x.toInt - y.toInt)) !=
      decide ((x - y).toInt < 0)) || x == y) = !decide (y.toInt < x.toInt)
    rw [hf, heqb]
    by_cases hxy : x.toInt < y.toInt <;>
      by_cases heq : x.toInt = y.toInt <;>
      by_cases hyx : y.toInt < x.toInt <;> simp [hxy, heq, hyx] <;> omega
  · exact signedGtFlag64 x y
  · exact (flagXorZero _ _).trans
      (congrArg some (congrArg (fun b => !b) (signedSubFlag64 x y)))

theorem testcond_for_signed_comparison_64_correct :
    ∀ (c : Comparison) (v1 v2 : Values.val) (rs : Asm.regset) (m : Mem.mem) (b : Bool),
    Values.Val.cmpl_bool c v1 v2 = some b →
    Asm.eval_testcond (Asmgen.testcond_for_signed_comparison c) (Asm.nextinstr (Asm.compare_longs v1 v2 rs m)) = some b := by
  intro c v1 v2 rs m b h
  cases v1 <;> cases v2 <;> simp [Values.Val.cmpl_bool] at h
  rename_i x y
  simpa [h] using evalExtcondSigned64 c x y rs m

-- Lean: the unsigned 64-bit comparison through `eval_testcond`.
private def unsignedFlags (c : Comparison) (zf cf : Option Bool) : Option Bool :=
  match c with
  | .Ceq => zf
  | .Cne => zf.map (!·)
  | .Clt => cf
  | .Cle => do return (← cf) || (← zf)
  | .Cgt => do return !(← cf) && !(← zf)
  | .Cge => cf.map (!·)

private theorem unsignedLeFlags {w : Nat} (x y : Wrd w) :
    (decide (x.toNat < y.toNat) || x == y) =
      !decide (y.toNat < x.toNat) := by
  by_cases hxy : x.toNat < y.toNat
  · have hnyx : ¬y.toNat < x.toNat := by omega
    simp [hxy, hnyx]
  · by_cases heq : x = y
    · subst y; simp
    · have hyx : y.toNat < x.toNat := by
        have hnat : x.toNat ≠ y.toNat := by
          intro h; exact heq (BitVec.toNat_inj.mp h)
        omega
      simp [hxy, heq, hyx]

private theorem unsignedGtFlags {w : Nat} (x y : Wrd w) :
    (!decide (x.toNat < y.toNat) && !(x == y)) =
      decide (y.toNat < x.toNat) := by
  by_cases hxy : x.toNat < y.toNat
  · have hnyx : ¬y.toNat < x.toNat := by omega
    simp [hxy, hnyx]
  · by_cases heq : x = y
    · subst y; simp
    · have hyx : y.toNat < x.toNat := by
        have hnat : x.toNat ≠ y.toNat := by
          intro h; exact heq (BitVec.toNat_inj.mp h)
        omega
      simp [hxy, heq, hyx]

private theorem unsignedLeFlagsInt {w : Nat} (x y : Wrd w) :
    (decide (Wrd.unsigned x < Wrd.unsigned y) || x == y) =
      !decide (Wrd.unsigned y < Wrd.unsigned x) := by
  simpa [Wrd.unsigned] using unsignedLeFlags x y

private theorem unsignedGtFlagsInt {w : Nat} (x y : Wrd w) :
    (!decide (Wrd.unsigned x < Wrd.unsigned y) && !(x == y)) =
      decide (Wrd.unsigned y < Wrd.unsigned x) := by
  simpa [Wrd.unsigned] using unsignedGtFlags x y

private theorem cmpluBoolFlags (valid : Values.block → Int → Bool)
    (c : Comparison) (x y : Values.val) :
    unsignedFlags c (Values.Val.cmplu_bool valid .Ceq x y)
      (Values.Val.cmplu_bool valid .Clt x y) = Values.Val.cmplu_bool valid c x y := by
  cases x <;> cases y <;> cases c <;>
    simp [unsignedFlags, Values.Val.cmplu_bool, Values.Val.cmp_different_blocks,
      CompCert.Archi.ptr64, Ptrofs.cmpu, Wrd.cmpu, Wrd.eq, Wrd.ltu]
  all_goals repeat' split
  all_goals try simp_all [Values.Val.cmp_different_blocks, Ptrofs.cmpu, Wrd.cmpu,
    Wrd.eq, Wrd.ltu, unsignedLeFlagsInt, unsignedGtFlagsInt]
  all_goals try omega

private theorem evalExtcondUnsigned64 (c : Comparison) (v₁ v₂ : Values.val)
    (rs : Asm.regset) (m : Mem.mem) (b : Bool)
    (heval : Values.Val.cmplu_bool (Mem.valid_pointer m) c v₁ v₂ = some b) :
    Asm.eval_testcond (Asmgen.testcond_for_unsigned_comparison c)
      (Asm.nextinstr (Asm.compare_longs v₁ v₂ rs m)) = some b := by
  rw [← cmpluBoolFlags (Mem.valid_pointer m) c v₁ v₂] at heval
  cases c <;>
    simp [unsignedFlags, Asmgen.testcond_for_unsigned_comparison, Asm.eval_testcond,
      Asm.compare_longs, Asm.nextinstr, Asm.Regset.set]
  case Ceq =>
    change (match Values.Val.of_optbool _ with
      | .Vint z => some (z == Wrd.one) | _ => none) = _
    rw [flagOfOptBoolOne]
    simpa [unsignedFlags] using heval
  case Cne =>
    change (match Values.Val.of_optbool _ with
      | .Vint z => some (z == Wrd.zero) | _ => none) = _
    rw [flagOfOptBoolZero]
    simpa [unsignedFlags] using heval
  case Clt =>
    change (match Values.Val.of_optbool _ with
      | .Vint z => some (z == Wrd.one) | _ => none) = _
    rw [flagOfOptBoolOne]
    simpa [unsignedFlags] using heval
  case Cle =>
    revert heval
    generalize Values.Val.cmplu_bool (Mem.valid_pointer m) .Clt v₁ v₂ = cf
    generalize Values.Val.cmplu_bool (Mem.valid_pointer m) .Ceq v₁ v₂ = zf
    intro heval
    rcases cf with _ | _ | _ <;> rcases zf with _ | _ | _ <;>
      simp_all [unsignedFlags, Values.Val.of_bool, Values.Vtrue, Values.Vfalse]
  case Cgt =>
    revert heval
    generalize Values.Val.cmplu_bool (Mem.valid_pointer m) .Clt v₁ v₂ = cf
    generalize Values.Val.cmplu_bool (Mem.valid_pointer m) .Ceq v₁ v₂ = zf
    intro heval
    rcases cf with _ | _ | _ <;> rcases zf with _ | _ | _ <;>
      simp_all [unsignedFlags, Values.Val.of_bool, Values.Vtrue, Values.Vfalse]
  case Cge =>
    change (match Values.Val.of_optbool _ with
      | .Vint z => some (z == Wrd.zero) | _ => none) = _
    rw [flagOfOptBoolZero]
    simpa [unsignedFlags] using heval

theorem testcond_for_unsigned_comparison_64_correct :
    ∀ (c : Comparison) (v1 v2 : Values.val) (rs : Asm.regset) (m : Mem.mem) (b : Bool),
    Values.Val.cmplu_bool (Mem.valid_pointer m) c v1 v2 = some b →
    Asm.eval_testcond (Asmgen.testcond_for_unsigned_comparison c) (Asm.nextinstr (Asm.compare_longs v1 v2 rs m)) = some b := fun c v1 v2 rs m b h =>
  evalExtcondUnsigned64 c v1 v2 rs m b h

theorem compare_floats_spec :
    ∀ (rs : Asm.regset) (n1 n2 : CFloat),
    let rs' := Asm.nextinstr (Asm.compare_floats (.Vfloat n1) (.Vfloat n2) rs)
    rs' (.CR .ZF) = Values.Val.of_bool (Float.cmp .Ceq n1 n2 || !Float.ordered n1 n2) ∧
    rs' (.CR .CF) = Values.Val.of_bool (!Float.cmp .Cge n1 n2) ∧
    rs' (.CR .PF) = Values.Val.of_bool (!Float.ordered n1 n2) ∧
    (∀ r, Asm.data_preg r = true → rs' r = rs r) := by
  intro rs n1 n2 rs'
  refine ⟨by simp [rs', Asm.nextinstr, Asm.compare_floats, Asm.Regset.set],
    by simp [rs', Asm.nextinstr, Asm.compare_floats, Asm.Regset.set],
    by simp [rs', Asm.nextinstr, Asm.compare_floats, Asm.Regset.set], ?_⟩
  intro r hdata
  cases r <;> simp_all [rs', Asm.data_preg, Asm.nextinstr, Asm.compare_floats, Asm.Regset.set]

theorem compare_floats32_spec :
    ∀ (rs : Asm.regset) (n1 n2 : CFloat32),
    let rs' := Asm.nextinstr (Asm.compare_floats32 (.Vsingle n1) (.Vsingle n2) rs)
    rs' (.CR .ZF) = Values.Val.of_bool (Float32.cmp .Ceq n1 n2 || !Float32.ordered n1 n2) ∧
    rs' (.CR .CF) = Values.Val.of_bool (!Float32.cmp .Cge n1 n2) ∧
    rs' (.CR .PF) = Values.Val.of_bool (!Float32.ordered n1 n2) ∧
    (∀ r, Asm.data_preg r = true → rs' r = rs r) := by
  intro rs n1 n2 rs'
  refine ⟨by simp [rs', Asm.nextinstr, Asm.compare_floats32, Asm.Regset.set],
    by simp [rs', Asm.nextinstr, Asm.compare_floats32, Asm.Regset.set],
    by simp [rs', Asm.nextinstr, Asm.compare_floats32, Asm.Regset.set], ?_⟩
  intro r hdata
  cases r <;> simp_all [rs', Asm.data_preg, Asm.nextinstr, Asm.compare_floats32, Asm.Regset.set]

def eval_extcond : Asmgen.extcond → Asm.regset → Option Bool
  | .base c, rs => Asm.eval_testcond c rs
  | .and c₁ c₂, rs => return (← Asm.eval_testcond c₁ rs) && (← Asm.eval_testcond c₂ rs)
  | .or c₁ c₂, rs => return (← Asm.eval_testcond c₁ rs) || (← Asm.eval_testcond c₂ rs)

-- Lean: `eval_extcond` on a base condition (Rocq's `simpl`).
private theorem eval_extcond_base (c : Asm.testcond) (rs : Asm.regset) :
    eval_extcond (.base c) rs = Asm.eval_testcond c rs := rfl

attribute [local simp] eval_extcond_base

def swap_floats {A : Type} (c : Comparison) (x y : A) : A :=
  match c with | .Clt | .Cle => y | _ => x

theorem testcond_for_float_comparison_correct :
    ∀ (c : Comparison) (x y : CFloat) (rs : Asm.regset),
    eval_extcond (Asmgen.testcond_for_condition (.Ccompf c))
      (Asm.nextinstr (Asm.compare_floats (.Vfloat (swap_floats c x y))
        (.Vfloat (swap_floats c y x)) rs)) = some (Float.cmp c x y) := by
  intro c x y rs
  cases c
  case Ceq =>
    cases h : Float.compare x y <;>
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h]
    case some o => cases o <;> simp_all [Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq]
  case Cne =>
    cases h : Float.compare x y <;>
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h]
    case some o => cases o <;> simp_all [Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq]
  case Clt =>
    have hs := Float.compareSwap x y
    cases h : Float.compare x y
    · rw [h] at hs
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs]
    · rename_i o
      rw [h] at hs
      cases o <;> simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition,
        Asm.eval_testcond, Asm.compare_floats, Asm.nextinstr, Asm.Regset.set,
        Values.Val.of_bool, Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs] at hs ⊢
  case Cle =>
    have hs := Float.compareSwap x y
    cases h : Float.compare x y
    · rw [h] at hs
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs]
    · rename_i o
      rw [h] at hs
      cases o <;> simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition,
        Asm.eval_testcond, Asm.compare_floats, Asm.nextinstr, Asm.Regset.set,
        Values.Val.of_bool, Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs] at hs ⊢
  case Cgt =>
    cases h : Float.compare x y <;>
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h]
    case some o => cases o <;> simp_all [Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq]
  case Cge =>
    cases h : Float.compare x y <;>
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h]
    case some o => cases o <;> simp_all [Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq]

theorem testcond_for_neg_float_comparison_correct :
    ∀ (c : Comparison) (x y : CFloat) (rs : Asm.regset),
    eval_extcond (Asmgen.testcond_for_condition (.Cnotcompf c))
      (Asm.nextinstr (Asm.compare_floats (.Vfloat (swap_floats c x y))
        (.Vfloat (swap_floats c y x)) rs)) = some (!Float.cmp c x y) := by
  intro c x y rs
  cases c
  case Ceq =>
    cases h : Float.compare x y <;>
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h]
    case some o => cases o <;> simp_all [Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq]

  case Cne =>
    cases h : Float.compare x y <;>
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h]
    case some o => cases o <;> simp_all [Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq]
  case Clt =>
    have hs := Float.compareSwap x y
    cases h : Float.compare x y
    · rw [h] at hs
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs]
    · rename_i o
      rw [h] at hs
      cases o <;> simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition,
        Asm.eval_testcond, Asm.compare_floats, Asm.nextinstr, Asm.Regset.set,
        Values.Val.of_bool, Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs] at hs ⊢
  case Cle =>
    have hs := Float.compareSwap x y
    cases h : Float.compare x y
    · rw [h] at hs
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs]
    · rename_i o
      rw [h] at hs
      cases o <;> simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition,
        Asm.eval_testcond, Asm.compare_floats, Asm.nextinstr, Asm.Regset.set,
        Values.Val.of_bool, Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs] at hs ⊢
  case Cgt =>
    cases h : Float.compare x y <;>
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h]
    case some o => cases o <;> simp_all [Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq]
  case Cge =>
    cases h : Float.compare x y <;>
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float.cmp, Float.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h]
    case some o => cases o <;> simp_all [Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq]

theorem testcond_for_float32_comparison_correct :
    ∀ (c : Comparison) (x y : CFloat32) (rs : Asm.regset),
    eval_extcond (Asmgen.testcond_for_condition (.Ccompfs c))
      (Asm.nextinstr (Asm.compare_floats32 (.Vsingle (swap_floats c x y))
        (.Vsingle (swap_floats c y x)) rs)) = some (Float32.cmp c x y) := by
  intro c x y rs
  cases c
  case Ceq =>
    cases h : Float32.compare x y <;>
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats32, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float32.cmp, Float32.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h]
    case some o => cases o <;> simp_all [Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq]
  case Cne =>
    cases h : Float32.compare x y <;>
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats32, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float32.cmp, Float32.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h]
    case some o => cases o <;> simp_all [Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq]
  case Clt =>
    have hs := Float32.compareSwap x y
    cases h : Float32.compare x y
    · rw [h] at hs
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats32, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float32.cmp, Float32.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs]
    · rename_i o
      rw [h] at hs
      cases o <;> simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition,
        Asm.eval_testcond, Asm.compare_floats32, Asm.nextinstr, Asm.Regset.set,
        Values.Val.of_bool, Values.Vtrue, Values.Vfalse, Float32.cmp, Float32.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs] at hs ⊢
  case Cle =>
    have hs := Float32.compareSwap x y
    cases h : Float32.compare x y
    · rw [h] at hs
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats32, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float32.cmp, Float32.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs]
    · rename_i o
      rw [h] at hs
      cases o <;> simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition,
        Asm.eval_testcond, Asm.compare_floats32, Asm.nextinstr, Asm.Regset.set,
        Values.Val.of_bool, Values.Vtrue, Values.Vfalse, Float32.cmp, Float32.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs] at hs ⊢
  case Cgt =>
    cases h : Float32.compare x y <;>
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats32, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float32.cmp, Float32.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h]
    case some o => cases o <;> simp_all [Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq]
  case Cge =>
    cases h : Float32.compare x y <;>
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats32, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float32.cmp, Float32.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h]
    case some o => cases o <;> simp_all [Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq]

theorem testcond_for_neg_float32_comparison_correct :
    ∀ (c : Comparison) (x y : CFloat32) (rs : Asm.regset),
    eval_extcond (Asmgen.testcond_for_condition (.Cnotcompfs c))
      (Asm.nextinstr (Asm.compare_floats32 (.Vsingle (swap_floats c x y))
        (.Vsingle (swap_floats c y x)) rs)) = some (!Float32.cmp c x y) := by
  intro c x y rs
  cases c
  case Clt =>
    have hs := Float32.compareSwap x y
    cases h : Float32.compare x y
    · rw [h] at hs
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats32, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float32.cmp, Float32.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs]
    · rename_i o
      rw [h] at hs
      cases o <;> simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition,
        Asm.eval_testcond, Asm.compare_floats32, Asm.nextinstr, Asm.Regset.set,
        Values.Val.of_bool, Values.Vtrue, Values.Vfalse, Float32.cmp, Float32.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs] at hs ⊢
  case Cle =>
    have hs := Float32.compareSwap x y
    cases h : Float32.compare x y
    · rw [h] at hs
      simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
        Asm.compare_floats32, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
        Values.Vtrue, Values.Vfalse, Float32.cmp, Float32.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs]
    · rename_i o
      rw [h] at hs
      cases o <;> simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition,
        Asm.eval_testcond, Asm.compare_floats32, Asm.nextinstr, Asm.Regset.set,
        Values.Val.of_bool, Values.Vtrue, Values.Vfalse, Float32.cmp, Float32.ordered,
        Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h, hs] at hs ⊢
  all_goals cases h : Float32.compare x y <;>
    simp [swap_floats, eval_extcond, Asmgen.testcond_for_condition, Asm.eval_testcond,
      Asm.compare_floats32, Asm.nextinstr, Asm.Regset.set, Values.Val.of_bool,
      Values.Vtrue, Values.Vfalse, Float32.cmp, Float32.ordered,
      Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq, h]
  all_goals rename_i o
  all_goals cases o <;> simp_all [Floats.cmp_of_comparison_eq, Floats.ordered_of_comparison_eq]

theorem swap_floats_commut :
    ∀ (A B : Type) (c : Comparison) (f : A → B) (x y : A),
    swap_floats c (f x) (f y) = f (swap_floats c x y) := by
  intro A B c f x y
  cases c <;> rfl

theorem compare_floats_inv :
    ∀ (vx vy : Values.val) (rs : Asm.regset) (r : Asm.preg),
    r ≠ .CR .ZF →
    r ≠ .CR .CF →
    r ≠ .CR .PF →
    r ≠ .CR .SF →
    r ≠ .CR .OF →
    Asm.compare_floats vx vy rs r = rs r := by
  intro vx vy rs r h1 h2 h3 h4 h5
  cases vx <;> cases vy <;>
    simp [Asm.compare_floats, Asm.Regset.set, Asm.undef_regs, h1, h2, h3, h4, h5]

theorem compare_floats32_inv :
    ∀ (vx vy : Values.val) (rs : Asm.regset) (r : Asm.preg),
    r ≠ .CR .ZF →
    r ≠ .CR .CF →
    r ≠ .CR .PF →
    r ≠ .CR .SF →
    r ≠ .CR .OF →
    Asm.compare_floats32 vx vy rs r = rs r := by
  intro vx vy rs r h1 h2 h3 h4 h5
  cases vx <;> cases vy <;>
    simp [Asm.compare_floats32, Asm.Regset.set, Asm.undef_regs, h1, h2, h3, h4, h5]

-- Lean: the cases of `transl_cond_correct` (Rocq: one case analysis), floats, masks, integers.
private theorem compareFloatsData (x y : Values.val) (rs : Asm.regset) :
    ∀ r, Asm.data_preg r = true → Asm.nextinstr (Asm.compare_floats x y rs) r = rs r := by
  intro r hdata
  cases x <;> cases y <;> cases r <;>
    simp_all [Asm.data_preg, Asm.nextinstr, Asm.compare_floats, Asm.Regset.set, Asm.undef_regs]

private theorem compareFloats32Data (x y : Values.val) (rs : Asm.regset) :
    ∀ r, Asm.data_preg r = true → Asm.nextinstr (Asm.compare_floats32 x y rs) r = rs r := by
  intro r hdata
  cases x <;> cases y <;> cases r <;>
    simp_all [Asm.data_preg, Asm.nextinstr, Asm.compare_floats32, Asm.Regset.set, Asm.undef_regs]

private theorem compareFloatsPc (x y : Values.val) (rs : Asm.regset) :
    Asm.compare_floats x y rs .PC = rs .PC := by
  cases x <;> cases y <;> simp [Asm.compare_floats, Asm.Regset.set, Asm.undef_regs]

private theorem compareFloats32Pc (x y : Values.val) (rs : Asm.regset) :
    Asm.compare_floats32 x y rs .PC = rs .PC := by
  cases x <;> cases y <;> simp [Asm.compare_floats32, Asm.Regset.set, Asm.undef_regs]

private theorem execFloatComp {ge : Asm.genv} {fn : Asm.function}
    (c : Comparison) (r₁ r₂ : Asm.freg) (tail : Asm.code) (rs : Asm.regset) (m : Mem.mem) :
    exec_straight ge fn (Asmgen.floatcomp c r₁ r₂ :: tail) rs m tail
      (Asm.nextinstr (Asm.compare_floats (rs (.FR (swap_floats c r₁ r₂)))
        (rs (.FR (swap_floats c r₂ r₁))) rs)) m := by
  cases c <;> apply exec_straight_one
  all_goals simp [Asmgen.floatcomp, swap_floats, Asm.exec_instr]
  all_goals simp [compareFloatsPc]

private theorem execFloat32Comp {ge : Asm.genv} {fn : Asm.function}
    (c : Comparison) (r₁ r₂ : Asm.freg) (tail : Asm.code) (rs : Asm.regset) (m : Mem.mem) :
    exec_straight ge fn (Asmgen.floatcomp32 c r₁ r₂ :: tail) rs m tail
      (Asm.nextinstr (Asm.compare_floats32 (rs (.FR (swap_floats c r₁ r₂)))
        (rs (.FR (swap_floats c r₂ r₁))) rs)) m := by
  cases c <;> apply exec_straight_one
  all_goals simp [Asmgen.floatcomp32, swap_floats, Asm.exec_instr]
  all_goals simp [compareFloats32Pc]

private theorem translCompfCorrect {ge : Asm.genv} {fn : Asm.function}
    {c : Comparison} {a₁ a₂ : Machregs.mreg} {tail code : Asm.code}
    {rs : Asm.regset} {m : Mem.mem}
    (htrans : Asmgen.transl_cond (.Ccompf c) [a₁, a₂] tail = .OK code) :
    ∃ rs', exec_straight ge fn code rs m tail rs' m ∧
      (match Op.eval_condition (.Ccompf c) ([a₁, a₂].map fun r => rs (Asm.preg_of r)) m with
       | none => True
       | some b => eval_extcond (Asmgen.testcond_for_condition (.Ccompf c)) rs' = some b ∧
           eval_extcond (Asmgen.testcond_for_condition (Op.negate_condition (.Ccompf c))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  simp only [Asmgen.transl_cond] at htrans
  cases h₁ : Asmgen.freg_of a₁ with
  | Error e => rw [h₁] at htrans; contradiction
  | OK r₁ =>
    cases h₂ : Asmgen.freg_of a₂ with
    | Error e => rw [h₁, h₂] at htrans; contradiction
    | OK r₂ =>
      rw [h₁, h₂] at htrans
      cases htrans
      have hp₁ := freg_of_eq _ _ h₁
      have hp₂ := freg_of_eq _ _ h₂
      refine ⟨Asm.nextinstr (Asm.compare_floats (rs (.FR (swap_floats c r₁ r₂)))
        (rs (.FR (swap_floats c r₂ r₁))) rs), execFloatComp c r₁ r₂ tail rs m, ?_,
        compareFloatsData _ _ rs⟩
      simp only [List.map, Op.eval_condition, hp₁, hp₂]
      cases c <;> cases hx : rs (.FR r₁) <;> cases hy : rs (.FR r₂) <;>
        simp [hx, hy, swap_floats, Values.Val.cmpf_bool]
      all_goals rename_i x y
      all_goals simpa [hx, hy, swap_floats] using
        ⟨testcond_for_float_comparison_correct _ x y rs, testcond_for_neg_float_comparison_correct _ x y rs⟩

private theorem translNotcompfCorrect {ge : Asm.genv} {fn : Asm.function}
    {c : Comparison} {a₁ a₂ : Machregs.mreg} {tail code : Asm.code}
    {rs : Asm.regset} {m : Mem.mem}
    (htrans : Asmgen.transl_cond (.Cnotcompf c) [a₁, a₂] tail = .OK code) :
    ∃ rs', exec_straight ge fn code rs m tail rs' m ∧
      (match Op.eval_condition (.Cnotcompf c) ([a₁, a₂].map fun r => rs (Asm.preg_of r)) m with
       | none => True
       | some b => eval_extcond (Asmgen.testcond_for_condition (.Cnotcompf c)) rs' = some b ∧
           eval_extcond (Asmgen.testcond_for_condition (Op.negate_condition (.Cnotcompf c))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  simp only [Asmgen.transl_cond] at htrans
  cases h₁ : Asmgen.freg_of a₁ with
  | Error e => rw [h₁] at htrans; contradiction
  | OK r₁ =>
    cases h₂ : Asmgen.freg_of a₂ with
    | Error e => rw [h₁, h₂] at htrans; contradiction
    | OK r₂ =>
      rw [h₁, h₂] at htrans
      cases htrans
      have hp₁ := freg_of_eq _ _ h₁
      have hp₂ := freg_of_eq _ _ h₂
      refine ⟨Asm.nextinstr (Asm.compare_floats (rs (.FR (swap_floats c r₁ r₂)))
        (rs (.FR (swap_floats c r₂ r₁))) rs), execFloatComp c r₁ r₂ tail rs m, ?_,
        compareFloatsData _ _ rs⟩
      simp only [List.map, Op.eval_condition, hp₁, hp₂]
      cases c <;> cases hx : rs (.FR r₁) <;> cases hy : rs (.FR r₂) <;>
        simp [hx, hy, swap_floats, Values.Val.cmpf_bool]
      all_goals rename_i x y
      all_goals simpa [hx, hy, swap_floats, Bool.not_not] using
        ⟨testcond_for_neg_float_comparison_correct _ x y rs, testcond_for_float_comparison_correct _ x y rs⟩

private theorem translCompfsCorrect {ge : Asm.genv} {fn : Asm.function}
    {c : Comparison} {a₁ a₂ : Machregs.mreg} {tail code : Asm.code}
    {rs : Asm.regset} {m : Mem.mem}
    (htrans : Asmgen.transl_cond (.Ccompfs c) [a₁, a₂] tail = .OK code) :
    ∃ rs', exec_straight ge fn code rs m tail rs' m ∧
      (match Op.eval_condition (.Ccompfs c) ([a₁, a₂].map fun r => rs (Asm.preg_of r)) m with
       | none => True
       | some b => eval_extcond (Asmgen.testcond_for_condition (.Ccompfs c)) rs' = some b ∧
           eval_extcond (Asmgen.testcond_for_condition (Op.negate_condition (.Ccompfs c))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  simp only [Asmgen.transl_cond] at htrans
  cases h₁ : Asmgen.freg_of a₁ with
  | Error e => rw [h₁] at htrans; contradiction
  | OK r₁ =>
    cases h₂ : Asmgen.freg_of a₂ with
    | Error e => rw [h₁, h₂] at htrans; contradiction
    | OK r₂ =>
      rw [h₁, h₂] at htrans
      cases htrans
      have hp₁ := freg_of_eq _ _ h₁
      have hp₂ := freg_of_eq _ _ h₂
      refine ⟨Asm.nextinstr (Asm.compare_floats32 (rs (.FR (swap_floats c r₁ r₂)))
        (rs (.FR (swap_floats c r₂ r₁))) rs), execFloat32Comp c r₁ r₂ tail rs m, ?_,
        compareFloats32Data _ _ rs⟩
      simp only [List.map, Op.eval_condition, hp₁, hp₂]
      cases c <;> cases hx : rs (.FR r₁) <;> cases hy : rs (.FR r₂) <;>
        simp [hx, hy, swap_floats, Values.Val.cmpfs_bool]
      all_goals rename_i x y
      all_goals simpa [hx, hy, swap_floats] using
        ⟨testcond_for_float32_comparison_correct _ x y rs, testcond_for_neg_float32_comparison_correct _ x y rs⟩

private theorem translNotcompfsCorrect {ge : Asm.genv} {fn : Asm.function}
    {c : Comparison} {a₁ a₂ : Machregs.mreg} {tail code : Asm.code}
    {rs : Asm.regset} {m : Mem.mem}
    (htrans : Asmgen.transl_cond (.Cnotcompfs c) [a₁, a₂] tail = .OK code) :
    ∃ rs', exec_straight ge fn code rs m tail rs' m ∧
      (match Op.eval_condition (.Cnotcompfs c) ([a₁, a₂].map fun r => rs (Asm.preg_of r)) m with
       | none => True
       | some b => eval_extcond (Asmgen.testcond_for_condition (.Cnotcompfs c)) rs' = some b ∧
           eval_extcond (Asmgen.testcond_for_condition (Op.negate_condition (.Cnotcompfs c))) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  simp only [Asmgen.transl_cond] at htrans
  cases h₁ : Asmgen.freg_of a₁ with
  | Error e => rw [h₁] at htrans; contradiction
  | OK r₁ =>
    cases h₂ : Asmgen.freg_of a₂ with
    | Error e => rw [h₁, h₂] at htrans; contradiction
    | OK r₂ =>
      rw [h₁, h₂] at htrans
      cases htrans
      have hp₁ := freg_of_eq _ _ h₁
      have hp₂ := freg_of_eq _ _ h₂
      refine ⟨Asm.nextinstr (Asm.compare_floats32 (rs (.FR (swap_floats c r₁ r₂)))
        (rs (.FR (swap_floats c r₂ r₁))) rs), execFloat32Comp c r₁ r₂ tail rs m, ?_,
        compareFloats32Data _ _ rs⟩
      simp only [List.map, Op.eval_condition, hp₁, hp₂]
      cases c <;> cases hx : rs (.FR r₁) <;> cases hy : rs (.FR r₂) <;>
        simp [hx, hy, swap_floats, Values.Val.cmpfs_bool]
      all_goals rename_i x y
      all_goals simpa [hx, hy, swap_floats, Bool.not_not] using
        ⟨testcond_for_neg_float32_comparison_correct _ x y rs, testcond_for_float32_comparison_correct _ x y rs⟩

private theorem bindOkMask {A B : Type} {x : Errors.res A} {f : A → Errors.res B} {b : B}
    (h : x.bind f = .OK b) : ∃ a, x = .OK a ∧ f a = .OK b := by
  cases x with
  | Error msg => contradiction
  | OK a => exact ⟨a, rfl, h⟩

private def MaskCondResult (cond : Op.condition) (args : List Machregs.mreg)
    (regs : Asm.regset) (mem : Mem.mem) (regs' : Asm.regset) : Prop :=
  match Op.eval_condition cond (args.map fun r => regs (Asm.preg_of r)) mem with
  | none => True
  | some b => eval_extcond (Asmgen.testcond_for_condition cond) regs' = some b ∧
      eval_extcond (Asmgen.testcond_for_condition (Op.negate_condition cond)) regs' = some (!b)

private theorem maskCorrect (ge : Asm.genv) (fn : Asm.function)
    (negated : Bool) (n : I32) (arg : Machregs.mreg) (tail code : Asm.code)
    (regs : Asm.regset) (mem : Mem.mem)
    (htrans : Asmgen.transl_cond (if negated then .Cmasknotzero n else .Cmaskzero n)
      [arg] tail = .OK code) :
    ∃ regs', exec_straight ge fn code regs mem tail regs' mem ∧
      MaskCondResult (if negated then .Cmasknotzero n else .Cmaskzero n)
        [arg] regs mem regs' ∧
      ∀ r, Asm.data_preg r = true → regs' r = regs r := by
  cases negated with
  | false =>
    simp only [Bool.false_eq_true, if_false] at htrans ⊢
    change ((Asmgen.ireg_of arg).bind fun r => .OK (.Ptestl_ri r n :: tail)) = .OK code at htrans
    obtain ⟨r, hr, hcode⟩ := bindOkMask htrans
    cases hcode
    have hpreg := ireg_of_eq _ _ hr
    let final := Asm.nextinstr (Asm.compare_ints
      (Values.Val.and (regs (.IR r)) (.Vint n)) (.Vint 0) regs mem)
    refine ⟨final, ?_, ?_, ?_⟩
    · apply exec_straight_one (by simp [Asm.exec_instr, final, Values.Vzero])
      dsimp [final]
      rw [nextinstr_pc]
      congr 1
    · unfold MaskCondResult
      simp only [List.map]
      rw [hpreg]
      cases hv : regs (.IR r) with
      | Vint x =>
        have hand : Values.Val.and (regs (.IR r)) (.Vint n) =
            .Vint (Wrd.and x n) := by rw [hv]; rfl
        simp only [Op.eval_condition, List.map, hand, Values.Val.cmp_bool, Values.Val.maskzero_bool, hv]
        constructor
        · simpa [final, hand, Asmgen.testcond_for_condition, Asmgen.testcond_for_signed_comparison, Wrd.cmp, Wrd.eq] using
            evalExtcondSigned32 .Ceq (Wrd.and x n) 0 regs mem
        · simpa [final, hand, Wrd.cmp, Wrd.eq, Asmgen.testcond_for_condition,
              Asmgen.testcond_for_signed_comparison,
              Op.negate_condition] using
            evalExtcondSigned32 .Cne (Wrd.and x n) 0 regs mem
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
        simp [Op.eval_condition, final, hv, Values.Val.and, Values.Val.cmp_bool, Values.Val.maskzero_bool]
    · intro preg hdata
      dsimp [final]
      rw [nextinstr_inv _ _ (by cases preg <;> simp_all [Asm.data_preg])]
      cases preg <;> simp_all [Asm.data_preg, Asm.compare_ints, Asm.Regset.set]
  | true =>
    simp only [if_true] at htrans ⊢
    change ((Asmgen.ireg_of arg).bind fun r => .OK (.Ptestl_ri r n :: tail)) = .OK code at htrans
    obtain ⟨r, hr, hcode⟩ := bindOkMask htrans
    cases hcode
    have hpreg := ireg_of_eq _ _ hr
    let final := Asm.nextinstr (Asm.compare_ints
      (Values.Val.and (regs (.IR r)) (.Vint n)) (.Vint 0) regs mem)
    refine ⟨final, ?_, ?_, ?_⟩
    · apply exec_straight_one (by simp [Asm.exec_instr, final, Values.Vzero])
      dsimp [final]
      rw [nextinstr_pc]
      congr 1
    · unfold MaskCondResult
      simp only [List.map]
      rw [hpreg]
      cases hv : regs (.IR r) with
      | Vint x =>
        have hand : Values.Val.and (regs (.IR r)) (.Vint n) =
            .Vint (Wrd.and x n) := by rw [hv]; rfl
        simp only [Op.eval_condition, List.map, hand, Values.Val.cmp_bool, Values.Val.maskzero_bool, hv]
        constructor
        · simpa [final, hand, Wrd.cmp, Wrd.eq, Asmgen.testcond_for_condition,
              Asmgen.testcond_for_signed_comparison] using
            evalExtcondSigned32 .Cne (Wrd.and x n) 0 regs mem
        · simpa [final, hand, Wrd.cmp, Wrd.eq, Asmgen.testcond_for_condition,
              Asmgen.testcond_for_signed_comparison,
              Op.negate_condition] using
            evalExtcondSigned32 .Ceq (Wrd.and x n) 0 regs mem
      | Vundef | Vlong _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
        simp [Op.eval_condition, final, hv, Values.Val.and, Values.Val.cmp_bool, Values.Val.maskzero_bool]
    · intro preg hdata
      dsimp [final]
      rw [nextinstr_inv _ _ (by cases preg <;> simp_all [Asm.data_preg])]
      cases preg <;> simp_all [Asm.data_preg, Asm.compare_ints, Asm.Regset.set]

private theorem translMaskzeroCorrect (ge : Asm.genv) (fn : Asm.function)
    (n : I32) (arg : Machregs.mreg) (tail code : Asm.code) (regs : Asm.regset) (mem : Mem.mem)
    (htrans : Asmgen.transl_cond (.Cmaskzero n) [arg] tail = .OK code) :
    ∃ regs', exec_straight ge fn code regs mem tail regs' mem ∧
      MaskCondResult (.Cmaskzero n) [arg] regs mem regs' ∧
      ∀ r, Asm.data_preg r = true → regs' r = regs r :=
  maskCorrect ge fn false n arg tail code regs mem htrans

private theorem translMasknotzeroCorrect (ge : Asm.genv) (fn : Asm.function)
    (n : I32) (arg : Machregs.mreg) (tail code : Asm.code) (regs : Asm.regset) (mem : Mem.mem)
    (htrans : Asmgen.transl_cond (.Cmasknotzero n) [arg] tail = .OK code) :
    ∃ regs', exec_straight ge fn code regs mem tail regs' mem ∧
      MaskCondResult (.Cmasknotzero n) [arg] regs mem regs' ∧
      ∀ r, Asm.data_preg r = true → regs' r = regs r :=
  maskCorrect ge fn true n arg tail code regs mem htrans

private theorem compareIntsData (x y : Values.val) (rs : Asm.regset) (m : Mem.mem) :
    ∀ r, Asm.data_preg r = true → Asm.nextinstr (Asm.compare_ints x y rs m) r = rs r := by
  intro r hdata
  cases r <;> simp_all [Asm.data_preg, Asm.nextinstr, Asm.compare_ints, Asm.Regset.set]

private theorem compareLongsData (x y : Values.val) (rs : Asm.regset) (m : Mem.mem) :
    ∀ r, Asm.data_preg r = true → Asm.nextinstr (Asm.compare_longs x y rs m) r = rs r := by
  intro r hdata
  cases r <;> simp_all [Asm.data_preg, Asm.nextinstr, Asm.compare_longs, Asm.Regset.set]

private theorem evalSigned32Pair (c : Comparison) (x y : Values.val)
    (rs : Asm.regset) (m : Mem.mem) (b : Bool)
    (h : Values.Val.cmp_bool c x y = some b) :
    eval_extcond (.base (Asmgen.testcond_for_signed_comparison c))
        (Asm.nextinstr (Asm.compare_ints x y rs m)) = some b ∧
      eval_extcond (.base (Asmgen.testcond_for_signed_comparison (Integers.negate_comparison c)))
        (Asm.nextinstr (Asm.compare_ints x y rs m)) = some (!b) := by
  cases x <;> cases y <;> simp [Values.Val.cmp_bool] at h
  rename_i x y
  constructor
  · simpa [h] using evalExtcondSigned32 c x y rs m
  · rw [eval_extcond_base, evalExtcondSigned32, Wrd.negate_cmp]
    simp [h]

private theorem evalUnsigned32Pair (c : Comparison) (x y : Values.val)
    (rs : Asm.regset) (m : Mem.mem) (b : Bool)
    (h : Values.Val.cmpu_bool (Mem.valid_pointer m) c x y = some b) :
    eval_extcond (.base (Asmgen.testcond_for_unsigned_comparison c))
        (Asm.nextinstr (Asm.compare_ints x y rs m)) = some b ∧
      eval_extcond (.base (Asmgen.testcond_for_unsigned_comparison (Integers.negate_comparison c)))
        (Asm.nextinstr (Asm.compare_ints x y rs m)) = some (!b) := by
  constructor
  · exact evalExtcondUnsigned32 c x y rs m b h
  · apply evalExtcondUnsigned32 (Integers.negate_comparison c) x y rs m (!b)
    rw [Values.Val.negate_cmpu_bool, h]
    rfl

private theorem evalSigned64Pair (c : Comparison) (x y : Values.val)
    (rs : Asm.regset) (m : Mem.mem) (b : Bool)
    (h : Values.Val.cmpl_bool c x y = some b) :
    eval_extcond (.base (Asmgen.testcond_for_signed_comparison c))
        (Asm.nextinstr (Asm.compare_longs x y rs m)) = some b ∧
      eval_extcond (.base (Asmgen.testcond_for_signed_comparison (Integers.negate_comparison c)))
        (Asm.nextinstr (Asm.compare_longs x y rs m)) = some (!b) := by
  cases x <;> cases y <;> simp [Values.Val.cmpl_bool] at h
  rename_i x y
  constructor
  · simpa [h] using evalExtcondSigned64 c x y rs m
  · rw [eval_extcond_base, evalExtcondSigned64, Wrd.negate_cmp]
    simp [h]

private theorem evalUnsigned64Pair (c : Comparison) (x y : Values.val)
    (rs : Asm.regset) (m : Mem.mem) (b : Bool)
    (h : Values.Val.cmplu_bool (Mem.valid_pointer m) c x y = some b) :
    eval_extcond (.base (Asmgen.testcond_for_unsigned_comparison c))
        (Asm.nextinstr (Asm.compare_longs x y rs m)) = some b ∧
      eval_extcond (.base (Asmgen.testcond_for_unsigned_comparison (Integers.negate_comparison c)))
        (Asm.nextinstr (Asm.compare_longs x y rs m)) = some (!b) := by
  constructor
  · exact evalExtcondUnsigned64 c x y rs m b h
  · apply evalExtcondUnsigned64 (Integers.negate_comparison c) x y rs m (!b)
    rw [Values.Val.negate_cmplu_bool, h]
    rfl

private theorem evalSigned32TestPair (c : Comparison) (x : Values.val)
    (rs : Asm.regset) (m : Mem.mem) (b : Bool)
    (h : Values.Val.cmp_bool c x (.Vint 0) = some b) :
    eval_extcond (.base (Asmgen.testcond_for_signed_comparison c))
        (Asm.nextinstr (Asm.compare_ints (Values.Val.and x x) (.Vint 0) rs m)) = some b ∧
      eval_extcond (.base (Asmgen.testcond_for_signed_comparison (Integers.negate_comparison c)))
        (Asm.nextinstr (Asm.compare_ints (Values.Val.and x x) (.Vint 0) rs m)) = some (!b) := by
  cases x <;> simp [Values.Val.cmp_bool] at h
  rename_i x
  subst b
  simpa [Values.Val.and, Wrd.and, BitVec.and_self] using
    evalSigned32Pair c (.Vint x) (.Vint 0) rs m (Wrd.cmp c x 0) (by rfl)

private theorem evalSigned64TestPair (c : Comparison) (x : Values.val)
    (rs : Asm.regset) (m : Mem.mem) (b : Bool)
    (h : Values.Val.cmpl_bool c x (.Vlong 0) = some b) :
    eval_extcond (.base (Asmgen.testcond_for_signed_comparison c))
        (Asm.nextinstr (Asm.compare_longs (Values.Val.andl x x) (.Vlong 0) rs m)) = some b ∧
      eval_extcond (.base (Asmgen.testcond_for_signed_comparison (Integers.negate_comparison c)))
        (Asm.nextinstr (Asm.compare_longs (Values.Val.andl x x) (.Vlong 0) rs m)) = some (!b) := by
  cases x <;> simp [Values.Val.cmpl_bool] at h
  rename_i x
  subst b
  simpa [Values.Val.andl, Wrd.and, BitVec.and_self] using
    evalSigned64Pair c (.Vlong x) (.Vlong 0) rs m (Wrd.cmp c x 0) (by rfl)

private theorem translCondCorrect {ge : Asm.genv} {fn : Asm.function}
    {cond : Op.condition} {args : List Machregs.mreg} {tail code : Asm.code}
    {rs : Asm.regset} {m : Mem.mem}
    (htrans : Asmgen.transl_cond cond args tail = .OK code) :
    ∃ rs', exec_straight ge fn code rs m tail rs' m ∧
      (match Op.eval_condition cond (args.map fun r => rs (Asm.preg_of r)) m with
       | none => True
       | some b => eval_extcond (Asmgen.testcond_for_condition cond) rs' = some b ∧
           eval_extcond (Asmgen.testcond_for_condition (Op.negate_condition cond)) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  fun_cases Asmgen.transl_cond cond args tail <;> simp only [Asmgen.transl_cond] at htrans
  case case1 c a1 a2 =>
    cases h1 : Asmgen.ireg_of a1 with
    | Error e => rw [h1] at htrans; contradiction
    | OK r1 =>
      cases h2 : Asmgen.ireg_of a2 with
      | Error e => rw [h1, h2] at htrans; contradiction
      | OK r2 =>
        rw [h1, h2] at htrans
        cases htrans
        have hp1 := ireg_of_eq _ _ h1
        have hp2 := ireg_of_eq _ _ h2
        let rs' := Asm.nextinstr (Asm.compare_ints (rs (.IR r1)) (rs (.IR r2)) rs m)
        refine ⟨rs', ?_, ?_, compareIntsData _ _ _ _⟩
        · apply exec_straight_one
          · simp [Asm.exec_instr, rs', Values.Vzero]
          · simp [rs', Asm.nextinstr, Asm.compare_ints, Asm.Regset.set]
        · simp [Op.eval_condition, hp1, hp2]
          cases h : Values.Val.cmp_bool c (rs (.IR r1)) (rs (.IR r2)) with
          | none => trivial
          | some b => exact evalSigned32Pair c _ _ rs m b h
  case case2 c a1 a2 =>
    cases h1 : Asmgen.ireg_of a1 with
    | Error e => rw [h1] at htrans; contradiction
    | OK r1 =>
      cases h2 : Asmgen.ireg_of a2 with
      | Error e => rw [h1, h2] at htrans; contradiction
      | OK r2 =>
        rw [h1, h2] at htrans
        cases htrans
        have hp1 := ireg_of_eq _ _ h1
        have hp2 := ireg_of_eq _ _ h2
        let rs' := Asm.nextinstr (Asm.compare_ints (rs (.IR r1)) (rs (.IR r2)) rs m)
        refine ⟨rs', ?_, ?_, compareIntsData _ _ _ _⟩
        · apply exec_straight_one
          · simp [Asm.exec_instr, rs', Values.Vzero]
          · simp [rs', Asm.nextinstr, Asm.compare_ints, Asm.Regset.set]
        · simp [Op.eval_condition, hp1, hp2]
          cases h : Values.Val.cmpu_bool (Mem.valid_pointer m) c
              (rs (.IR r1)) (rs (.IR r2)) with
          | none => trivial
          | some b => exact evalUnsigned32Pair c _ _ rs m b h
  case case3 c n a1 =>
    cases h1 : Asmgen.ireg_of a1 with
    | Error e => rw [h1] at htrans; contradiction
    | OK r1 =>
      rw [h1] at htrans
      have hp1 := ireg_of_eq _ _ h1
      split at htrans
      next hzero =>
        have hn0 : n = (0 : I32) := by simpa using hzero
        subst n
        cases htrans
        let rs' := Asm.nextinstr
          (Asm.compare_ints (Values.Val.and (rs (.IR r1)) (rs (.IR r1)))
            (.Vint 0) rs m)
        refine ⟨rs', ?_, ?_, compareIntsData _ _ _ _⟩
        · apply exec_straight_one
          · simp [Asm.exec_instr, rs', Values.Vzero]
          · simp [rs', Asm.nextinstr, Asm.compare_ints, Asm.Regset.set]
        · simp [Op.eval_condition, hp1]
          cases h : Values.Val.cmp_bool c (rs (.IR r1)) (.Vint 0) with
          | none => trivial
          | some b => exact evalSigned32TestPair c _ rs m b h
      next _ =>
        cases htrans
        let rs' := Asm.nextinstr (Asm.compare_ints (rs (.IR r1)) (.Vint n) rs m)
        refine ⟨rs', ?_, ?_, compareIntsData _ _ _ _⟩
        · apply exec_straight_one
          · rfl
          · simp [rs', Asm.nextinstr, Asm.compare_ints, Asm.Regset.set]
        · simp [Op.eval_condition, hp1]
          cases h : Values.Val.cmp_bool c (rs (.IR r1)) (.Vint n) with
          | none => trivial
          | some b => exact evalSigned32Pair c _ _ rs m b h
  case case4 c n a1 =>
    cases h1 : Asmgen.ireg_of a1 with
    | Error e => rw [h1] at htrans; contradiction
    | OK r1 =>
      rw [h1] at htrans
      cases htrans
      have hp1 := ireg_of_eq _ _ h1
      let rs' := Asm.nextinstr (Asm.compare_ints (rs (.IR r1)) (.Vint n) rs m)
      refine ⟨rs', ?_, ?_, compareIntsData _ _ _ _⟩
      · apply exec_straight_one
        · simp [Asm.exec_instr, rs']
        · simp [rs', Asm.nextinstr, Asm.compare_ints, Asm.Regset.set]
      · simp [Op.eval_condition, hp1]
        cases h : Values.Val.cmpu_bool (Mem.valid_pointer m) c (rs (.IR r1)) (.Vint n) with
        | none => trivial
        | some b => exact evalUnsigned32Pair c _ _ rs m b h
  case case5 c a1 a2 =>
    cases h1 : Asmgen.ireg_of a1 with
    | Error e => rw [h1] at htrans; contradiction
    | OK r1 =>
      cases h2 : Asmgen.ireg_of a2 with
      | Error e => rw [h1, h2] at htrans; contradiction
      | OK r2 =>
        rw [h1, h2] at htrans
        cases htrans
        have hp1 := ireg_of_eq _ _ h1
        have hp2 := ireg_of_eq _ _ h2
        let rs' := Asm.nextinstr (Asm.compare_longs (rs (.IR r1)) (rs (.IR r2)) rs m)
        refine ⟨rs', ?_, ?_, compareLongsData _ _ _ _⟩
        · apply exec_straight_one
          · simp [Asm.exec_instr, rs']
          · simp [rs', Asm.nextinstr, Asm.compare_longs, Asm.Regset.set]
        · simp [Op.eval_condition, hp1, hp2]
          cases h : Values.Val.cmpl_bool c (rs (.IR r1)) (rs (.IR r2)) with
          | none => trivial
          | some b => exact evalSigned64Pair c _ _ rs m b h
  case case6 c a1 a2 =>
    cases h1 : Asmgen.ireg_of a1 with
    | Error e => rw [h1] at htrans; contradiction
    | OK r1 =>
      cases h2 : Asmgen.ireg_of a2 with
      | Error e => rw [h1, h2] at htrans; contradiction
      | OK r2 =>
        rw [h1, h2] at htrans
        cases htrans
        have hp1 := ireg_of_eq _ _ h1
        have hp2 := ireg_of_eq _ _ h2
        let rs' := Asm.nextinstr (Asm.compare_longs (rs (.IR r1)) (rs (.IR r2)) rs m)
        refine ⟨rs', ?_, ?_, compareLongsData _ _ _ _⟩
        · apply exec_straight_one
          · simp [Asm.exec_instr, rs']
          · simp [rs', Asm.nextinstr, Asm.compare_longs, Asm.Regset.set]
        · simp [Op.eval_condition, hp1, hp2]
          cases h : Values.Val.cmplu_bool (Mem.valid_pointer m) c
              (rs (.IR r1)) (rs (.IR r2)) with
          | none => trivial
          | some b => exact evalUnsigned64Pair c _ _ rs m b h
  case case7 c n a1 =>
    cases h1 : Asmgen.ireg_of a1 with
    | Error e => rw [h1] at htrans; contradiction
    | OK r1 =>
      rw [h1] at htrans
      have hp1 := ireg_of_eq _ _ h1
      split at htrans
      next hzero =>
        have hn0 : n = (0 : I64) := by simpa using hzero
        subst n
        cases htrans
        let rs' := Asm.nextinstr
          (Asm.compare_longs (Values.Val.andl (rs (.IR r1)) (rs (.IR r1)))
            (.Vlong 0) rs m)
        refine ⟨rs', ?_, ?_, compareLongsData _ _ _ _⟩
        · apply exec_straight_one
          · simp [Asm.exec_instr, rs']
          · simp [rs', Asm.nextinstr, Asm.compare_longs, Asm.Regset.set]
        · simp [Op.eval_condition, hp1]
          cases h : Values.Val.cmpl_bool c (rs (.IR r1)) (.Vlong 0) with
          | none => trivial
          | some b => exact evalSigned64TestPair c _ rs m b h
      next _ =>
        cases htrans
        let rs' := Asm.nextinstr (Asm.compare_longs (rs (.IR r1)) (.Vlong n) rs m)
        refine ⟨rs', ?_, ?_, compareLongsData _ _ _ _⟩
        · apply exec_straight_one
          · rfl
          · simp [rs', Asm.nextinstr, Asm.compare_longs, Asm.Regset.set]
        · simp [Op.eval_condition, hp1]
          cases h : Values.Val.cmpl_bool c (rs (.IR r1)) (.Vlong n) with
          | none => trivial
          | some b => exact evalSigned64Pair c _ _ rs m b h
  case case8 c n a1 =>
    cases h1 : Asmgen.ireg_of a1 with
    | Error e => rw [h1] at htrans; contradiction
    | OK r1 =>
      rw [h1] at htrans
      cases htrans
      have hp1 := ireg_of_eq _ _ h1
      let rs' := Asm.nextinstr (Asm.compare_longs (rs (.IR r1)) (.Vlong n) rs m)
      refine ⟨rs', ?_, ?_, compareLongsData _ _ _ _⟩
      · apply exec_straight_one
        · simp [Asm.exec_instr, rs']
        · simp [rs', Asm.nextinstr, Asm.compare_longs, Asm.Regset.set]
      · simp [Op.eval_condition, hp1]
        cases h : Values.Val.cmplu_bool (Mem.valid_pointer m) c (rs (.IR r1)) (.Vlong n) with
        | none => trivial
        | some b => exact evalUnsigned64Pair c _ _ rs m b h
  case case9 => exact translCompfCorrect htrans
  case case10 => exact translNotcompfCorrect htrans
  case case11 => exact translCompfsCorrect htrans
  case case12 => exact translNotcompfsCorrect htrans
  case case13 n a1 => exact translMaskzeroCorrect ge fn n a1 tail code rs m htrans
  case case14 n a1 => exact translMasknotzeroCorrect ge fn n a1 tail code rs m htrans
  case case15 => simp [Asmgen.error] at htrans

theorem transl_cond_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (cond : Op.condition) (args : List Machregs.mreg) (k c : Asm.code) (rs : Asm.regset) (m : Mem.mem),
    Asmgen.transl_cond cond args k = .OK c →
    ∃ rs', exec_straight ge fn c rs m k rs' m ∧
      (match Op.eval_condition cond (List.map rs (List.map Asm.preg_of args)) m with
       | none => True
       | some b => eval_extcond (Asmgen.testcond_for_condition cond) rs' = some b ∧
           eval_extcond (Asmgen.testcond_for_condition (Op.negate_condition cond)) rs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  intro cond args k c rs m h
  rw [List.map_map]
  exact translCondCorrect (ge := ge) (fn := fn) h

theorem eval_testcond_nextinstr :
    ∀ (c : Asm.testcond) (rs : Asm.regset),
    Asm.eval_testcond c (Asm.nextinstr rs) = Asm.eval_testcond c rs := fun c rs =>
  evalTestcondNextinstr c rs

theorem eval_testcond_set_ireg :
    ∀ (c : Asm.testcond) (rs : Asm.regset) (r : Asm.ireg) (v : Values.val),
    Asm.eval_testcond c (Asm.Regset.set (.IR r) v rs) = Asm.eval_testcond c rs := fun c rs r v =>
  evalTestcondSetIreg c rs r v

-- Lean: register and flag facts used by the `setcc`/`cmov` proofs.
private theorem nextinstrIreg (regs : Asm.regset) (reg : Asm.ireg) :
    Asm.nextinstr regs (.IR reg) = regs (.IR reg) :=
  nextinstr_inv _ regs (by simp)

private theorem nextinstrNfIreg (regs : Asm.regset) (reg : Asm.ireg) :
    Asm.nextinstr_nf regs (.IR reg) = regs (.IR reg) :=
  nextinstr_nf_inv _ _ (by trivial)

private theorem nextinstrNfSetIregPc (regs : Asm.regset) (reg : Asm.ireg) (value : Values.val) :
    Asm.nextinstr_nf (Asm.Regset.set (.IR reg) value regs) .PC =
      Values.Val.offset_ptr (regs .PC) Ptrofs.one := by
  simp [Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]

private theorem ofOptBoolAnd (left right : Option Bool) :
    Values.Val.and (Values.Val.of_optbool left) (Values.Val.of_optbool right) =
      Values.Val.of_optbool (do return (← left) && (← right)) := by
  cases left with
  | none => cases right <;> rfl
  | some left =>
      cases right with
      | none => cases left <;> rfl
      | some right => cases left <;> cases right <;> rfl

private theorem ofOptBoolOr (left right : Option Bool) :
    Values.Val.or (Values.Val.of_optbool left) (Values.Val.of_optbool right) =
      Values.Val.of_optbool (do return (← left) || (← right)) := by
  cases left with
  | none => cases right <;> rfl
  | some left =>
      cases right with
      | none => cases left <;> rfl
      | some right => cases left <;> cases right <;> rfl

private theorem optionBoolAndComm (left right : Option Bool) :
    (do return (← left) && (← right)) =
      (do return (← right) && (← left)) := by
  cases left with
  | none => cases right <;> rfl
  | some left =>
      cases right with
      | none => rfl
      | some right => cases left <;> cases right <;> rfl

private theorem optionBoolOrComm (left right : Option Bool) :
    (do return (← left) || (← right)) =
      (do return (← right) || (← left)) := by
  cases left with
  | none => cases right <;> rfl
  | some left =>
      cases right with
      | none => rfl
      | some right => cases left <;> cases right <;> rfl

attribute [local simp] eval_testcond_nextinstr eval_testcond_set_ireg nextinstrIreg
  nextinstrNfIreg optionBoolAndComm optionBoolOrComm

theorem mk_setcc_base_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (cond : Asmgen.extcond) (rd : Asm.ireg) (tail : Asm.code) (regs : Asm.regset) (mem : Mem.mem),
    ∃ regs',
      exec_straight ge fn (Asmgen.mk_setcc_base cond rd tail) regs mem tail regs' mem ∧
      regs' (.IR rd) = Values.Val.of_optbool (eval_extcond cond regs) ∧
      ∀ reg, Asm.data_preg reg = true →
        reg ≠ .IR .RAX ∧ reg ≠ .IR .RCX → reg ≠ .IR rd →
        regs' reg = regs reg := by
  intro cond rd tail regs mem
  cases cond with
  | base c =>
      let final := Asm.nextinstr
        (Asm.Regset.set (.IR rd) (Values.Val.of_optbool (Asm.eval_testcond c regs)) regs)
      refine ⟨final, ?_, ?_, ?_⟩
      · exact exec_straight_one (by simp [Asm.exec_instr, final]) (by simp [final, Asm.nextinstr])
      · simp [final, Asm.nextinstr, eval_extcond, Asm.Regset.set]
      · intro reg hdata _ hrd
        simp [final, Asm.nextinstr, Asm.Regset.set, hrd,
          show reg ≠ .PC by cases reg <;> simp_all [Asm.data_preg]]
  | and c1 c2 =>
      by_cases hrd : rd = .RAX
      · subst rd
        let regs1 := Asm.nextinstr
          (Asm.Regset.set (.IR .RAX) (Values.Val.of_optbool (Asm.eval_testcond c1 regs)) regs)
        let regs2 := Asm.nextinstr
          (Asm.Regset.set (.IR .RCX) (Values.Val.of_optbool (Asm.eval_testcond c2 regs1)) regs1)
        let final := Asm.nextinstr_nf (Asm.Regset.set (.IR .RAX)
          (Values.Val.and (regs2 (.IR .RAX)) (regs2 (.IR .RCX))) regs2)
        refine ⟨final, ?_, ?_, ?_⟩
        · simp only [Asmgen.mk_setcc_base, if_pos rfl]
          apply exec_straight_three (rs2 := regs1) (m2 := mem)
            (rs3 := regs2) (m3 := mem) (m4 := mem)
          · simp [Asm.exec_instr, regs1]
          · simp [Asm.exec_instr, regs2, evalTestcondNextinstr,
              evalTestcondSetIreg]
          · simp [Asm.exec_instr, final]
          · simp [regs1, Asm.nextinstr]
          · simp [regs2, Asm.nextinstr]
          · exact nextinstrNfSetIregPc regs2 .RAX _
        · simp [final, regs2, regs1, eval_extcond, ofOptBoolAnd]
        · intro reg hdata hscratch hrd
          rcases hscratch with ⟨hrax, hrcx⟩
          cases reg <;> simp_all [final, regs2, regs1, Asm.nextinstr_nf,
            Asm.nextinstr, Asm.undef_regs, Asm.Regset.set, Asm.data_preg]
      · let regs1 := Asm.nextinstr
          (Asm.Regset.set (.IR .RAX) (Values.Val.of_optbool (Asm.eval_testcond c1 regs)) regs)
        let regs2 := Asm.nextinstr
          (Asm.Regset.set (.IR rd) (Values.Val.of_optbool (Asm.eval_testcond c2 regs1)) regs1)
        let final := Asm.nextinstr_nf (Asm.Regset.set (.IR rd)
          (Values.Val.and (regs2 (.IR rd)) (regs2 (.IR .RAX))) regs2)
        refine ⟨final, ?_, ?_, ?_⟩
        · simp only [Asmgen.mk_setcc_base, if_neg hrd]
          apply exec_straight_three (rs2 := regs1) (m2 := mem)
            (rs3 := regs2) (m3 := mem) (m4 := mem)
          · simp [Asm.exec_instr, regs1]
          · simp [Asm.exec_instr, regs2, evalTestcondNextinstr,
              evalTestcondSetIreg]
          · simp [Asm.exec_instr, final]
          · simp [regs1, Asm.nextinstr]
          · simp [regs2, Asm.nextinstr]
          · exact nextinstrNfSetIregPc regs2 rd _
        · simp [final, regs2, regs1, eval_extcond, hrd, Ne.symm hrd,
            ofOptBoolAnd, BitVec.and_comm]
          exact congrArg Values.Val.of_optbool
            (optionBoolAndComm (Asm.eval_testcond c2 regs) (Asm.eval_testcond c1 regs))
        · intro reg hdata hscratch hreg
          rcases hscratch with ⟨hrax, hrcx⟩
          cases reg <;> simp_all [final, regs2, regs1, Asm.nextinstr_nf,
            Asm.nextinstr, Asm.undef_regs, Asm.Regset.set, Asm.data_preg]
  | or c1 c2 =>
      by_cases hrd : rd = .RAX
      · subst rd
        let regs1 := Asm.nextinstr
          (Asm.Regset.set (.IR .RAX) (Values.Val.of_optbool (Asm.eval_testcond c1 regs)) regs)
        let regs2 := Asm.nextinstr
          (Asm.Regset.set (.IR .RCX) (Values.Val.of_optbool (Asm.eval_testcond c2 regs1)) regs1)
        let final := Asm.nextinstr_nf (Asm.Regset.set (.IR .RAX)
          (Values.Val.or (regs2 (.IR .RAX)) (regs2 (.IR .RCX))) regs2)
        refine ⟨final, ?_, ?_, ?_⟩
        · simp only [Asmgen.mk_setcc_base, if_pos rfl]
          apply exec_straight_three (rs2 := regs1) (m2 := mem)
            (rs3 := regs2) (m3 := mem) (m4 := mem)
          · simp [Asm.exec_instr, regs1]
          · simp [Asm.exec_instr, regs2, evalTestcondNextinstr,
              evalTestcondSetIreg]
          · simp [Asm.exec_instr, final]
          · simp [regs1, Asm.nextinstr]
          · simp [regs2, Asm.nextinstr]
          · exact nextinstrNfSetIregPc regs2 .RAX _
        · simp [final, regs2, regs1, eval_extcond, ofOptBoolOr]
        · intro reg hdata hscratch hrd
          rcases hscratch with ⟨hrax, hrcx⟩
          cases reg <;> simp_all [final, regs2, regs1, Asm.nextinstr_nf,
            Asm.nextinstr, Asm.undef_regs, Asm.Regset.set, Asm.data_preg]
      · let regs1 := Asm.nextinstr
          (Asm.Regset.set (.IR .RAX) (Values.Val.of_optbool (Asm.eval_testcond c1 regs)) regs)
        let regs2 := Asm.nextinstr
          (Asm.Regset.set (.IR rd) (Values.Val.of_optbool (Asm.eval_testcond c2 regs1)) regs1)
        let final := Asm.nextinstr_nf (Asm.Regset.set (.IR rd)
          (Values.Val.or (regs2 (.IR rd)) (regs2 (.IR .RAX))) regs2)
        refine ⟨final, ?_, ?_, ?_⟩
        · simp only [Asmgen.mk_setcc_base, if_neg hrd]
          apply exec_straight_three (rs2 := regs1) (m2 := mem)
            (rs3 := regs2) (m3 := mem) (m4 := mem)
          · simp [Asm.exec_instr, regs1]
          · simp [Asm.exec_instr, regs2, evalTestcondNextinstr,
              evalTestcondSetIreg]
          · simp [Asm.exec_instr, final]
          · simp [regs1, Asm.nextinstr]
          · simp [regs2, Asm.nextinstr]
          · exact nextinstrNfSetIregPc regs2 rd _
        · simp [final, regs2, regs1, eval_extcond, hrd, Ne.symm hrd,
            ofOptBoolOr, BitVec.or_comm]
          exact congrArg Values.Val.of_optbool
            (optionBoolOrComm (Asm.eval_testcond c2 regs) (Asm.eval_testcond c1 regs))
        · intro reg hdata hscratch hreg
          rcases hscratch with ⟨hrax, hrcx⟩
          cases reg <;> simp_all [final, regs2, regs1, Asm.nextinstr_nf,
            Asm.nextinstr, Asm.undef_regs, Asm.Regset.set, Asm.data_preg]

theorem mk_setcc_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (cond : Asmgen.extcond) (rd : Asm.ireg) (tail : Asm.code) (regs : Asm.regset) (mem : Mem.mem),
    ∃ regs',
      exec_straight ge fn (Asmgen.mk_setcc cond rd tail) regs mem tail regs' mem ∧
      regs' (.IR rd) = Values.Val.of_optbool (eval_extcond cond regs) ∧
      ∀ reg, Asm.data_preg reg = true →
        reg ≠ .IR .RAX ∧ reg ≠ .IR .RCX → reg ≠ .IR rd →
        regs' reg = regs reg := by
  intro cond rd tail regs mem
  simpa [Asmgen.mk_setcc, Archi.ptr64] using
    mk_setcc_base_correct ge fn cond rd tail regs mem

def negate_extcond : Asmgen.extcond → Asmgen.extcond
  | .base cond => .base (Asmgen.negate_testcond cond)
  | .and left right => .or (Asmgen.negate_testcond left) (Asmgen.negate_testcond right)
  | .or left right => .and (Asmgen.negate_testcond left) (Asmgen.negate_testcond right)

theorem negate_testcond_for_condition :
    ∀ (cond : Op.condition),
    negate_extcond (Asmgen.testcond_for_condition cond) =
      Asmgen.testcond_for_condition (Op.negate_condition cond) := by
  intro cond
  cases cond <;> first
    | (rename_i cmp imm; cases cmp <;> rfl)
    | (rename_i cmp; cases cmp <;> rfl)

private def cmovValue (test : Option Bool) (current alternate : Values.val) : Values.val :=
  match test with
  | some true => alternate
  | some false => current
  | none => .Vundef

private theorem exec_Pcmov (ge : Asm.genv) (fn : Asm.function) (c : Asm.testcond) (rd r1 : Asm.ireg)
    (rs : Asm.regset) (m : Mem.mem) :
    Asm.exec_instr ge fn (.Pcmov c rd r1) rs m =
      .Next (Asm.nextinstr (Asm.Regset.set (.IR rd)
        (cmovValue (Asm.eval_testcond c rs) (rs (.IR rd)) (rs (.IR r1))) rs)) m := by
  simp only [Asm.exec_instr]
  rcases Asm.eval_testcond c rs with _ | _ | _ <;> rfl

private theorem normalizeLessdefSelf (value : Values.val) (ty : AST.typ) :
    Values.Val.lessdef (Values.Val.normalize value ty) value := by
  cases value <;> cases ty <;> simp [Values.Val.normalize, CompCert.Archi.ptr64] <;>
    constructor

private theorem cmovNegLessdef (b : Bool) (negative : Option Bool)
    (ifso ifnot : Values.val) (ty : AST.typ) (hnegative : negative = some (!b)) :
    Values.Val.lessdef (Values.Val.select (some b) ifso ifnot ty)
      (cmovValue negative ifso ifnot) := by
  subst negative
  cases b <;> exact normalizeLessdefSelf _ ty

private theorem cmovNegOrLessdef (ob negative₁ negative₂ : Option Bool)
    (ifso ifnot : Values.val) (ty : AST.typ)
    (hnegative : match ob with
      | some b => (do return (← negative₁) || (← negative₂)) = some (!b)
      | none => True) :
    Values.Val.lessdef (Values.Val.select ob ifso ifnot ty)
      (cmovValue negative₂ (cmovValue negative₁ ifso ifnot) ifnot) := by
  cases ob with
  | none => exact .lessdef_undef _
  | some b =>
      cases negative₁ with
      | none => simp at hnegative
      | some b₁ =>
          cases negative₂ with
          | none => simp at hnegative
          | some b₂ =>
              cases b <;> cases b₁ <;> cases b₂ <;>
                simp_all [Values.Val.select, cmovValue]
              all_goals exact normalizeLessdefSelf _ ty

theorem mk_sel_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (cond : Asmgen.extcond) (ty : AST.typ) (rd r2 : Asm.ireg) (tail code : Asm.code) (ob : Option Bool) (regs : Asm.regset) (mem : Mem.mem),
    Asmgen.mk_sel cond rd r2 tail = .OK code →
    rd ≠ r2 →
    (match ob with
      | some b => eval_extcond cond regs = some b ∧
          eval_extcond (negate_extcond cond) regs = some (!b)
      | none => True) →
    ∃ regs',
      exec_straight ge fn code regs mem tail regs' mem ∧
      Values.Val.lessdef
        (Values.Val.select ob (regs (.IR rd)) (regs (.IR r2)) ty)
        (regs' (.IR rd)) ∧
      ∀ reg, Asm.data_preg reg = true → reg ≠ .IR rd → regs' reg = regs reg := by
  intro cond ty rd r2 tail code ob regs mem hcode hne hcond
  cases cond with
  | base test =>
      simp [Asmgen.mk_sel] at hcode
      subst code
      let value := cmovValue (Asm.eval_testcond (Asmgen.negate_testcond test) regs)
        (regs (.IR rd)) (regs (.IR r2))
      let final := Asm.nextinstr (Asm.Regset.set (.IR rd) value regs)
      refine ⟨final, ?_, ?_, ?_⟩
      · exact exec_straight_one (exec_Pcmov _ _ _ _ _ _ _)
          (by simp [final, Asm.nextinstr])
      · cases ob with
        | none => exact .lessdef_undef _
        | some b =>
            have hn := hcond.2
            have hv := cmovNegLessdef b
              (Asm.eval_testcond (Asmgen.negate_testcond test) regs)
              (regs (.IR rd)) (regs (.IR r2)) ty (by simpa [eval_extcond,
                negate_extcond] using hn)
            simpa [final, value] using hv
      · intro reg hdata hreg
        simp [final, value, Asm.nextinstr, Asm.Regset.set, hreg,
          show reg ≠ .PC by cases reg <;> simp_all [Asm.data_preg]]
  | and test₁ test₂ =>
      simp [Asmgen.mk_sel] at hcode
      subst code
      let value₁ := cmovValue (Asm.eval_testcond (Asmgen.negate_testcond test₁) regs)
        (regs (.IR rd)) (regs (.IR r2))
      let regs₁ := Asm.nextinstr (Asm.Regset.set (.IR rd) value₁ regs)
      let value₂ := cmovValue (Asm.eval_testcond (Asmgen.negate_testcond test₂) regs₁)
        (regs₁ (.IR rd)) (regs₁ (.IR r2))
      let final := Asm.nextinstr (Asm.Regset.set (.IR rd) value₂ regs₁)
      refine ⟨final, ?_, ?_, ?_⟩
      · apply exec_straight_two (rs2 := regs₁) (m2 := mem) (m3 := mem)
        · exact exec_Pcmov _ _ _ _ _ _ _
        · exact exec_Pcmov _ _ _ _ _ _ _
        · simp [regs₁, Asm.nextinstr]
        · simp [final, Asm.nextinstr]
      · cases ob with
        | none => exact .lessdef_undef _
        | some b =>
            have hn := hcond.2
            have hv := cmovNegOrLessdef (some b)
              (Asm.eval_testcond (Asmgen.negate_testcond test₁) regs)
              (Asm.eval_testcond (Asmgen.negate_testcond test₂) regs)
              (regs (.IR rd)) (regs (.IR r2)) ty (by
                simpa [negate_extcond, eval_extcond] using hn)
            simpa [final, value₂, regs₁, value₁, Ne.symm hne] using hv
      · intro reg hdata hreg
        simp [final, value₂, regs₁, value₁, Asm.nextinstr, Asm.Regset.set, hreg,
          show reg ≠ .PC by cases reg <;> simp_all [Asm.data_preg]]
  | or test₁ test₂ =>
      simp [Asmgen.mk_sel, Asmgen.error] at hcode

private theorem translSelCorrectWith (ge : Asm.genv) (fn : Asm.function)
    (htransCond : ∀ (cond : Op.condition) (args : List Machregs.mreg) (tail code : Asm.code)
      (regs : Asm.regset) (mem : Mem.mem),
      Asmgen.transl_cond cond args tail = .OK code →
      ∃ regs',
        exec_straight ge fn code regs mem tail regs' mem ∧
        (match Op.eval_condition cond (args.map fun r => regs (Asm.preg_of r)) mem with
        | none => True
        | some b => eval_extcond (Asmgen.testcond_for_condition cond) regs' = some b ∧
            eval_extcond (Asmgen.testcond_for_condition (Op.negate_condition cond)) regs' =
              some (!b)) ∧
        ∀ reg, Asm.data_preg reg = true → regs' reg = regs reg)
    (ty : AST.typ) (cond : Op.condition) (args : List Machregs.mreg) (rd r2 : Asm.ireg)
    (tail code : Asm.code) (regs : Asm.regset) (mem : Mem.mem)
    (hcode : Asmgen.transl_sel cond args rd r2 tail = .OK code) :
    ∃ regs',
      exec_straight ge fn code regs mem tail regs' mem ∧
      Values.Val.lessdef
        (Values.Val.select (Op.eval_condition cond (args.map fun r => regs (Asm.preg_of r)) mem)
          (regs (.IR rd)) (regs (.IR r2)) ty)
        (regs' (.IR rd)) ∧
      ∀ reg, Asm.data_preg reg = true → reg ≠ .IR rd → regs' reg = regs reg := by
  by_cases heq : rd = r2
  · subst r2
    simp only [Asmgen.transl_sel, if_pos rfl] at hcode
    simp at hcode
    subst code
    let final := Asm.nextinstr (Asm.Regset.set (.IR rd) (regs (.IR rd)) regs)
    refine ⟨final, ?_, ?_, ?_⟩
    · exact exec_straight_one (by rfl) (by simp [final, Asm.nextinstr])
    · cases hcondition : Op.eval_condition cond (args.map fun r => regs (Asm.preg_of r)) mem with
      | none => exact .lessdef_undef _
      | some b =>
          simpa [Values.Val.select, hcondition, final] using
            normalizeLessdefSelf (regs (.IR rd)) ty
    · intro reg hdata hreg
      simp [final, Asm.nextinstr, Asm.Regset.set, hreg,
        show reg ≠ .PC by cases reg <;> simp_all [Asm.data_preg]]
  · simp only [Asmgen.transl_sel, if_neg heq] at hcode
    cases hmk : Asmgen.mk_sel (Asmgen.testcond_for_condition cond) rd r2 tail with
    | Error msg =>
        rw [hmk] at hcode
        change Errors.res.Error msg = Errors.res.OK code at hcode
        contradiction
    | OK inner =>
        simp [hmk] at hcode
        obtain ⟨regs₁, hsteps₁, hcondition, hpreserve₁⟩ :=
          htransCond cond args inner code regs mem hcode
        have hcondition' :
            match Op.eval_condition cond (args.map fun r => regs (Asm.preg_of r)) mem with
            | some b =>
                eval_extcond (Asmgen.testcond_for_condition cond) regs₁ = some b ∧
                eval_extcond (negate_extcond (Asmgen.testcond_for_condition cond)) regs₁ =
                  some (!b)
            | none => True := by
          cases hvalue : Op.eval_condition cond (args.map fun r => regs (Asm.preg_of r)) mem with
          | none => trivial
          | some b =>
              rw [hvalue] at hcondition
              exact ⟨hcondition.1, by
                rw [negate_testcond_for_condition]
                exact hcondition.2⟩
        obtain ⟨regs₂, hsteps₂, hvalue, hpreserve₂⟩ :=
          mk_sel_correct ge fn (Asmgen.testcond_for_condition cond) ty rd r2 tail inner
            (Op.eval_condition cond (args.map fun r => regs (Asm.preg_of r)) mem) regs₁ mem hmk
            heq hcondition'
        refine ⟨regs₂, exec_straight_trans _ _ _ _ _ _ _ _ _ hsteps₁ hsteps₂, ?_, ?_⟩
        · rw [hpreserve₁ (.IR rd) (by rfl), hpreserve₁ (.IR r2) (by rfl)] at hvalue
          exact hvalue
        · intro reg hdata hreg
          rw [hpreserve₂ reg hdata hreg, hpreserve₁ reg hdata]

private theorem translSelCorrect (ge : Asm.genv) (fn : Asm.function)
    (ty : AST.typ) (cond : Op.condition) (args : List Machregs.mreg) (rd r2 : Asm.ireg)
    (tail code : Asm.code) (regs : Asm.regset) (mem : Mem.mem)
    (hcode : Asmgen.transl_sel cond args rd r2 tail = .OK code) :
    ∃ regs',
      exec_straight ge fn code regs mem tail regs' mem ∧
      Values.Val.lessdef
        (Values.Val.select (Op.eval_condition cond (args.map fun r => regs (Asm.preg_of r)) mem)
          (regs (.IR rd)) (regs (.IR r2)) ty)
        (regs' (.IR rd)) ∧
      ∀ reg, Asm.data_preg reg = true → reg ≠ .IR rd → regs' reg = regs reg :=
  translSelCorrectWith ge fn
    (fun cond args tail code regs mem h =>
      translCondCorrect (ge := ge) (fn := fn) (cond := cond) (args := args)
        (tail := tail) (code := code) (rs := regs) (m := mem) h)
    ty cond args rd r2 tail code regs mem hcode

theorem transl_sel_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (ty : AST.typ) (cond : Op.condition) (args : List Machregs.mreg) (rd r2 : Asm.ireg) (k c : Asm.code) (rs : Asm.regset) (m : Mem.mem),
    Asmgen.transl_sel cond args rd r2 k = .OK c →
    ∃ rs', exec_straight ge fn c rs m k rs' m ∧
      Values.Val.lessdef (Values.Val.select (Op.eval_condition cond (List.map rs (List.map Asm.preg_of args)) m)
        (rs (.IR rd)) (rs (.IR r2)) ty) (rs' (.IR rd)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR rd → rs' r = rs r := by
  intro ty cond args rd r2 k c rs m h
  rw [List.map_map]
  exact translSelCorrect ge fn ty cond args rd r2 k c rs m h

end FLAGS

/-! Translation of arithmetic operations. -/

-- Rocq: Ltac ArgsInv := match goal with | [ H: Error _ = OK _ |- _ ] => discriminate | [ H: match ?args with nil => _ | _ :: _ => _ end = OK _ |- _ ] => destruct args; ArgsInv | [ H: bind _ _ = OK _ |- _ ] => monadInv H; ArgsInv | [ H: match _ with left _ => _ | right _ => assertion_failed end = OK _ |- _ ] => monadInv H; ArgsInv | [ H: match _ with true => _ | false => assertion_failed end = OK _ |- _ ] => monadInv H; ArgsInv | [ H: ireg_of _ = OK _ |- _ ] => simpl in *; rewrite (ireg_of_eq _ _ H) in *; let X := fresh "EQ" in generalize (ireg_of_eq _ _ H); intros X; clear H; ArgsInv | [ H: freg_of _ = OK _ |- _ ] => simpl in *; rewrite (freg_of_eq _ _ H) in *; clear H; ArgsInv | _ => idtac end.

-- Rocq: Ltac TranslOp := econstructor; split; [ apply exec_straight_one; [ simpl; eauto | auto ] | split; [ Simplifs | intros; Simplifs ]].

-- Lean: the proof of `transl_op_correct` is split per operation (Rocq does one case analysis with
-- the `TranslOp`/`ArgsInv` tactics); `OpCorrect` is the per-operation statement.
/-- Per-operation contract used to assemble `translOpCorrect` from the simple
and multi-instruction x86 constructor families. -/
private def OpCorrect (ge : Asm.genv) (fn : Asm.function) (op : Op.operation) : Prop :=
  ∀ {args : List Machregs.mreg} {res : Machregs.mreg} {tail code : Asm.code}
    {rs : Asm.regset} {mem : Mem.mem} {value : Values.val},
    Asmgen.transl_op op args res tail = .OK code →
    Op.eval_operation ge (rs .RSP) op (args.map fun r => rs (Asm.preg_of r)) mem =
      some value →
    ∃ rs', exec_straight ge fn code rs mem tail rs' mem ∧
      Values.Val.lessdef value (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res →
        preg_notin r (Machregs.destroyed_by_op op) → rs' r = rs r

-- Lean: the operations translated to one or two instructions.
/-- Generic proof rule for operations translated to one flag-clobbering
instruction, with the first source register constrained to be the destination. -/
private theorem unarySameNfCorrect (ge : Asm.genv) (fn : Asm.function)
    (op : Op.operation) (sem : Values.val → Values.val) (instr : Asm.ireg → Asm.instruction)
    (heval : ∀ (sp : Values.val) (x : Values.val) (m : Mem.mem),
      Op.eval_operation ge sp op [x] m = some (sem x))
    (hevalInv : ∀ (sp : Values.val) (values : List Values.val) (m : Mem.mem) (v : Values.val),
      Op.eval_operation ge sp op values m = some v →
        ∃ x, values = [x] ∧ v = sem x)
    (htrans : ∀ (src dst : Machregs.mreg) (tail : Asm.code),
      Asmgen.transl_op op [src] dst tail = do
        Asmgen.checkEq src dst
        return instr (← Asmgen.ireg_of dst) :: tail)
    (hexec : ∀ (rd : Asm.ireg) (rs : Asm.regset) (m : Mem.mem),
      Asm.exec_instr ge fn (instr rd) rs m =
        .Next (Asm.nextinstr_nf (Asm.Regset.set (.IR rd) (sem (rs (.IR rd))) rs)) m) :
    OpCorrect ge fn op := by
  intro args dst tail code rs m v ht hev
  obtain ⟨x, hargs, hv⟩ := hevalInv (rs .RSP) (args.map fun r => rs (Asm.preg_of r)) m v hev
  cases args with
  | nil => simp at hargs
  | cons src rest =>
    cases rest with
    | cons next rest => simp at hargs
    | nil =>
      simp only [List.map, List.cons.injEq, true_and] at hargs
      rw [← hargs.1] at hv
      subst v
      rw [htrans] at ht
      cases hc : Asmgen.checkEq src dst with
      | Error msg =>
        rw [hc] at ht
        contradiction
      | OK unit =>
        cases unit
        have hsrc : src = dst := Asmgen.checkEq_ok hc
        subst src
        cases hr : Asmgen.ireg_of dst with
        | Error msg =>
          rw [hc, hr] at ht
          contradiction
        | OK rd =>
          have hpreg : Asm.preg_of dst = .IR rd := ireg_of_eq _ _ hr
          rw [hc, hr] at ht
          change Errors.res.OK (instr rd :: tail) = .OK code at ht
          cases ht
          obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetNfOne ge fn rs m tail
            (Asm.preg_of dst) (sem (rs (Asm.preg_of dst))) (instr rd)
            (preg_of_data dst) (by rw [hpreg]; exact hexec rd rs m)
          refine ⟨rs', hrun, ?_, ?_⟩
          · rw [hvalue]
            exact .lessdef_refl _
          · intro r hdata hne _
            exact hsame r hdata hne

-- Lean: shapes of `eval_operation` on one or two arguments, used by the per-operation lemmas of
-- `transl_op_correct` (Rocq's proof does a single case analysis with its `TranslOp` tactic).
private def evalOpNullary (v : Values.val) : List Values.val → Option Values.val
  | [] => some v
  | _ => none

private def evalOpUnary (f : Values.val → Values.val) : List Values.val → Option Values.val
  | [v] => some (f v)
  | _ => none

private def evalOpUnaryPartial (f : Values.val → Option Values.val) : List Values.val → Option Values.val
  | [v] => f v
  | _ => none

private def evalOpBinary (f : Values.val → Values.val → Values.val) : List Values.val → Option Values.val
  | [v₁, v₂] => some (f v₁ v₂)
  | _ => none

private theorem evalUnaryInvOf (ge : Asm.genv) (op : Op.operation)
    (sem : Values.val → Values.val)
    (heq : ∀ (sp : Values.val) (values : List Values.val) (m : Mem.mem),
      Op.eval_operation ge sp op values m = evalOpUnary sem values)
    (sp : Values.val) (values : List Values.val) (m : Mem.mem) (v : Values.val)
    (h : Op.eval_operation ge sp op values m = some v) :
    ∃ x, values = [x] ∧ v = sem x := by
  rw [heq] at h
  cases values with
  | nil => simp [evalOpUnary] at h
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [evalOpUnary, Option.some.injEq] at h
      exact ⟨x, rfl, h.symm⟩
    | cons y rest => simp [evalOpUnary] at h

private theorem unarySameNfCorrectEq (ge : Asm.genv) (fn : Asm.function)
    (op : Op.operation) (sem : Values.val → Values.val) (instr : Asm.ireg → Asm.instruction)
    (hevalEq : ∀ (sp : Values.val) (values : List Values.val) (m : Mem.mem),
      Op.eval_operation ge sp op values m = evalOpUnary sem values)
    (htrans : ∀ (src dst : Machregs.mreg) (tail : Asm.code),
      Asmgen.transl_op op [src] dst tail = do
        Asmgen.checkEq src dst
        return instr (← Asmgen.ireg_of dst) :: tail)
    (hexec : ∀ (rd : Asm.ireg) (rs : Asm.regset) (m : Mem.mem),
      Asm.exec_instr ge fn (instr rd) rs m =
        .Next (Asm.nextinstr_nf (Asm.Regset.set (.IR rd) (sem (rs (.IR rd))) rs)) m) :
    OpCorrect ge fn op :=
  unarySameNfCorrect ge fn op sem instr
    (fun sp x m => hevalEq sp [x] m)
    (evalUnaryInvOf ge op sem hevalEq) htrans hexec

/-- Variant of `unarySameNfCorrectEq` for instructions that preserve flags. -/
private theorem unarySameCorrectEq (ge : Asm.genv) (fn : Asm.function)
    (op : Op.operation) (sem : Values.val → Values.val) (instr : Asm.ireg → Asm.instruction)
    (hevalEq : ∀ (sp : Values.val) (values : List Values.val) (m : Mem.mem),
      Op.eval_operation ge sp op values m = evalOpUnary sem values)
    (htrans : ∀ (src dst : Machregs.mreg) (tail : Asm.code),
      Asmgen.transl_op op [src] dst tail = do
        Asmgen.checkEq src dst
        return instr (← Asmgen.ireg_of dst) :: tail)
    (hexec : ∀ (rd : Asm.ireg) (rs : Asm.regset) (m : Mem.mem),
      Asm.exec_instr ge fn (instr rd) rs m =
        .Next (Asm.nextinstr (Asm.Regset.set (.IR rd) (sem (rs (.IR rd))) rs)) m) :
    OpCorrect ge fn op := by
  intro args dst tail code rs m v ht hev
  obtain ⟨x, hargs, hv⟩ := evalUnaryInvOf ge op sem hevalEq
    (rs .RSP) (args.map fun r => rs (Asm.preg_of r)) m v hev
  cases args with
  | nil => simp at hargs
  | cons src rest =>
    cases rest with
    | cons next rest => simp at hargs
    | nil =>
      simp only [List.map, List.cons.injEq] at hargs
      rw [← hargs.1] at hv
      subst v
      rw [htrans] at ht
      cases hc : Asmgen.checkEq src dst with
      | Error msg => rw [hc] at ht; contradiction
      | OK unit =>
        cases unit
        have hsrc : src = dst := Asmgen.checkEq_ok hc
        subst src
        cases hr : Asmgen.ireg_of dst with
        | Error msg => rw [hc, hr] at ht; contradiction
        | OK rd =>
          have hpreg : Asm.preg_of dst = .IR rd := ireg_of_eq _ _ hr
          rw [hc, hr] at ht
          change Errors.res.OK (instr rd :: tail) = .OK code at ht
          cases ht
          obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetOne ge fn rs m tail
            (Asm.preg_of dst) (sem (rs (Asm.preg_of dst))) (instr rd)
            (preg_of_data dst) (by rw [hpreg]; exact hexec rd rs m)
          exact ⟨rs', hrun, by rw [hvalue]; exact .lessdef_refl _,
            fun r hd hn _ => hsame r hd hn⟩

private theorem unaryCorrectCore (useNf : Bool)
    (ge : Asm.genv) (fn : Asm.function)
    (op : Op.operation) (sem : Values.val → Values.val)
    (instr : Asm.ireg → Asm.ireg → Asm.instruction)
    (hevalEq : ∀ (sp : Values.val) (values : List Values.val) (m : Mem.mem),
      Op.eval_operation ge sp op values m = evalOpUnary sem values)
    (htrans : ∀ (src dst : Machregs.mreg) (tail : Asm.code),
      Asmgen.transl_op op [src] dst tail = do
        return instr (← Asmgen.ireg_of dst) (← Asmgen.ireg_of src) :: tail)
    (hexec : ∀ (rd rs' : Asm.ireg) (regs : Asm.regset) (m : Mem.mem),
      Asm.exec_instr ge fn (instr rd rs') regs m =
        .Next ((if useNf then Asm.nextinstr_nf else Asm.nextinstr) (Asm.Regset.set (.IR rd)
          (sem (regs (.IR rs'))) regs)) m) :
    OpCorrect ge fn op := by
  intro args dst tail code regs m v ht hev
  obtain ⟨x, hargs, hv⟩ := evalUnaryInvOf ge op sem hevalEq
    (regs .RSP) (args.map fun r => regs (Asm.preg_of r)) m v hev
  cases args with
  | nil => simp at hargs
  | cons src rest =>
    cases rest with
    | cons next rest => simp at hargs
    | nil =>
      simp only [List.map, List.cons.injEq, true_and] at hargs
      rw [← hargs.1] at hv
      subst v
      rw [htrans] at ht
      cases hd : Asmgen.ireg_of dst with
      | Error msg => rw [hd] at ht; contradiction
      | OK rd =>
        cases hs : Asmgen.ireg_of src with
        | Error msg => rw [hd, hs] at ht; contradiction
        | OK sr =>
          have hpd : Asm.preg_of dst = .IR rd := ireg_of_eq _ _ hd
          have hps : Asm.preg_of src = .IR sr := ireg_of_eq _ _ hs
          rw [hd, hs] at ht
          change Errors.res.OK (instr rd sr :: tail) = .OK code at ht
          cases ht
          cases useNf
          · obtain ⟨regs', hrun, hvalue, hsame⟩ := execSetOne ge fn regs m tail
              (Asm.preg_of dst) (sem (regs (Asm.preg_of src))) (instr rd sr)
              (preg_of_data dst) (by rw [hpd, hps]; exact hexec _ _ regs m)
            exact ⟨regs', hrun, by rw [hvalue]; exact .lessdef_refl _,
              fun r hd hn _ => hsame r hd hn⟩
          · obtain ⟨regs', hrun, hvalue, hsame⟩ := execSetNfOne ge fn regs m tail
              (Asm.preg_of dst) (sem (regs (Asm.preg_of src))) (instr rd sr)
              (preg_of_data dst) (by rw [hpd, hps]; exact hexec _ _ regs m)
            exact ⟨regs', hrun, by rw [hvalue]; exact .lessdef_refl _,
              fun r hd hn _ => hsame r hd hn⟩

private theorem evalBinaryInvOf (ge : Asm.genv) (op : Op.operation)
    (sem : Values.val → Values.val → Values.val)
    (heq : ∀ (sp : Values.val) (values : List Values.val) (m : Mem.mem),
      Op.eval_operation ge sp op values m = evalOpBinary sem values)
    (sp : Values.val) (values : List Values.val) (m : Mem.mem) (v : Values.val)
    (h : Op.eval_operation ge sp op values m = some v) :
    ∃ x y, values = [x, y] ∧ v = sem x y := by
  rw [heq] at h
  cases values with
  | nil => simp [evalOpBinary] at h
  | cons x rest =>
    cases rest with
    | nil => simp [evalOpBinary] at h
    | cons y rest =>
      cases rest with
      | nil =>
        simp only [evalOpBinary, Option.some.injEq] at h
        exact ⟨x, y, rfl, h.symm⟩
      | cons z rest => simp [evalOpBinary] at h

/-- Generic proof rule for binary flag-clobbering operations whose first
operand is constrained to be the destination register. -/
private theorem binarySameNfCorrect (ge : Asm.genv) (fn : Asm.function)
    (op : Op.operation) (sem : Values.val → Values.val → Values.val)
    (instr : Asm.ireg → Asm.ireg → Asm.instruction)
    (hevalEq : ∀ (sp : Values.val) (values : List Values.val) (m : Mem.mem),
      Op.eval_operation ge sp op values m = evalOpBinary sem values)
    (htrans : ∀ (src₁ src₂ dst : Machregs.mreg) (tail : Asm.code),
      Asmgen.transl_op op [src₁, src₂] dst tail = do
        Asmgen.checkEq src₁ dst
        return instr (← Asmgen.ireg_of dst) (← Asmgen.ireg_of src₂) :: tail)
    (hexec : ∀ (rd r₂ : Asm.ireg) (rs : Asm.regset) (m : Mem.mem),
      Asm.exec_instr ge fn (instr rd r₂) rs m =
        .Next (Asm.nextinstr_nf
          (Asm.Regset.set (.IR rd) (sem (rs (.IR rd)) (rs (.IR r₂))) rs)) m) :
    OpCorrect ge fn op := by
  intro args dst tail code rs m v ht hev
  obtain ⟨x, y, hargs, hv⟩ := evalBinaryInvOf ge op sem hevalEq
    (rs .RSP) (args.map fun r => rs (Asm.preg_of r)) m v hev
  cases args with
  | nil => simp at hargs
  | cons src₁ rest =>
    cases rest with
    | nil => simp at hargs
    | cons src₂ rest =>
      cases rest with
      | cons third rest => simp at hargs
      | nil =>
        simp only [List.map, List.cons.injEq, true_and] at hargs
        rw [← hargs.1, ← hargs.2.1] at hv
        subst v
        rw [htrans] at ht
        cases hc : Asmgen.checkEq src₁ dst with
        | Error msg => rw [hc] at ht; contradiction
        | OK unit =>
          cases unit
          have hsrc : src₁ = dst := Asmgen.checkEq_ok hc
          subst src₁
          cases hd : Asmgen.ireg_of dst with
          | Error msg => rw [hc, hd] at ht; contradiction
          | OK rd =>
            cases hs : Asmgen.ireg_of src₂ with
            | Error msg => rw [hc, hd, hs] at ht; contradiction
            | OK r₂ =>
              have hpd : Asm.preg_of dst = .IR rd := ireg_of_eq _ _ hd
              have hps : Asm.preg_of src₂ = .IR r₂ := ireg_of_eq _ _ hs
              rw [hc, hd, hs] at ht
              change Errors.res.OK (instr rd r₂ :: tail) = .OK code at ht
              cases ht
              obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetNfOne ge fn rs m tail
                (Asm.preg_of dst) (sem (rs (Asm.preg_of dst)) (rs (Asm.preg_of src₂)))
                (instr rd r₂) (preg_of_data dst) (by
                  rw [hpd, hps]
                  exact hexec rd r₂ rs m)
              refine ⟨rs', hrun, ?_, ?_⟩
              · rw [hvalue]
                exact .lessdef_refl _
              · intro r hdata hne _
                exact hsame r hdata hne

private theorem binarySameCxNfCorrect (ge : Asm.genv) (fn : Asm.function)
    (op : Op.operation) (sem : Values.val → Values.val → Values.val) (instr : Asm.ireg → Asm.instruction)
    (hevalEq : ∀ (sp : Values.val) (values : List Values.val) (m : Mem.mem),
      Op.eval_operation ge sp op values m = evalOpBinary sem values)
    (htrans : ∀ (src₁ src₂ dst : Machregs.mreg) (tail : Asm.code),
      Asmgen.transl_op op [src₁, src₂] dst tail = do
        Asmgen.checkEq src₁ dst
        Asmgen.checkEq src₂ .CX
        return instr (← Asmgen.ireg_of dst) :: tail)
    (hexec : ∀ (rd : Asm.ireg) (rs : Asm.regset) (m : Mem.mem),
      Asm.exec_instr ge fn (instr rd) rs m =
        .Next (Asm.nextinstr_nf
          (Asm.Regset.set (.IR rd) (sem (rs (.IR rd)) (rs (.IR .RCX))) rs)) m) :
    OpCorrect ge fn op := by
  intro args dst tail code rs m v ht hev
  obtain ⟨x, y, hargs, hv⟩ := evalBinaryInvOf ge op sem hevalEq
    (rs .RSP) (args.map fun r => rs (Asm.preg_of r)) m v hev
  cases args with
  | nil => simp at hargs
  | cons src₁ rest =>
    cases rest with
    | nil => simp at hargs
    | cons src₂ rest =>
      cases rest with
      | cons third rest => simp at hargs
      | nil =>
        simp only [List.map, List.cons.injEq, true_and] at hargs
        rw [← hargs.1, ← hargs.2.1] at hv
        subst v
        rw [htrans] at ht
        cases hc₁ : Asmgen.checkEq src₁ dst with
        | Error msg => rw [hc₁] at ht; contradiction
        | OK unit₁ =>
          cases unit₁
          have hsrc₁ : src₁ = dst := Asmgen.checkEq_ok hc₁
          subst src₁
          cases hc₂ : Asmgen.checkEq src₂ .CX with
          | Error msg => rw [hc₁, hc₂] at ht; contradiction
          | OK unit₂ =>
            cases unit₂
            have hsrc₂ : src₂ = .CX := Asmgen.checkEq_ok hc₂
            subst src₂
            cases hd : Asmgen.ireg_of dst with
            | Error msg => rw [hc₁, hc₂, hd] at ht; contradiction
            | OK rd =>
              have hpd : Asm.preg_of dst = .IR rd := ireg_of_eq _ _ hd
              rw [hc₁, hc₂, hd] at ht
              change Errors.res.OK (instr rd :: tail) = .OK code at ht
              cases ht
              obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetNfOne ge fn rs m tail
                (Asm.preg_of dst) (sem (rs (Asm.preg_of dst)) (rs (.IR .RCX))) (instr rd)
                (preg_of_data dst) (by rw [hpd]; exact hexec rd rs m)
              refine ⟨rs', hrun, ?_, ?_⟩
              · rw [hvalue]
                exact .lessdef_refl _
              · intro r hdata hne _
                exact hsame r hdata hne

private theorem unarySameFloatCorrect (ge : Asm.genv) (fn : Asm.function)
    (op : Op.operation) (sem : Values.val → Values.val) (instr : Asm.freg → Asm.instruction)
    (hevalEq : ∀ (sp : Values.val) (values : List Values.val) (m : Mem.mem),
      Op.eval_operation ge sp op values m = evalOpUnary sem values)
    (htrans : ∀ (src dst : Machregs.mreg) (tail : Asm.code),
      Asmgen.transl_op op [src] dst tail = do
        Asmgen.checkEq src dst; return instr (← Asmgen.freg_of dst) :: tail)
    (hexec : ∀ (rd : Asm.freg) (rs : Asm.regset) (m : Mem.mem),
      Asm.exec_instr ge fn (instr rd) rs m =
        .Next (Asm.nextinstr (Asm.Regset.set (.FR rd) (sem (rs (.FR rd))) rs)) m) :
    OpCorrect ge fn op := by
  intro args dst tail code rs m v ht hev
  obtain ⟨x, hargs, hv⟩ := evalUnaryInvOf ge op sem hevalEq
    (rs .RSP) (args.map fun r => rs (Asm.preg_of r)) m v hev
  cases args with
  | nil => simp at hargs
  | cons src rest =>
    cases rest with
    | cons next rest => simp at hargs
    | nil =>
      simp only [List.map, List.cons.injEq] at hargs
      rw [← hargs.1] at hv
      subst v
      rw [htrans] at ht
      cases hc : Asmgen.checkEq src dst with
      | Error msg => rw [hc] at ht; contradiction
      | OK unit =>
        cases unit
        have hsrc : src = dst := Asmgen.checkEq_ok hc
        subst src
        cases hd : Asmgen.freg_of dst with
        | Error msg => rw [hc, hd] at ht; contradiction
        | OK rd =>
          have hpd : Asm.preg_of dst = .FR rd := freg_of_eq _ _ hd
          rw [hc, hd] at ht
          change Errors.res.OK (instr rd :: tail) = .OK code at ht
          cases ht
          obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetOne ge fn rs m tail
            (Asm.preg_of dst) (sem (rs (Asm.preg_of dst))) (instr rd)
            (preg_of_data dst) (by rw [hpd]; exact hexec rd rs m)
          exact ⟨rs', hrun, by rw [hvalue]; exact .lessdef_refl _,
            fun r hd hn _ => hsame r hd hn⟩

private theorem binarySameFloatCorrect (ge : Asm.genv) (fn : Asm.function)
    (op : Op.operation) (sem : Values.val → Values.val → Values.val) (instr : Asm.freg → Asm.freg → Asm.instruction)
    (hevalEq : ∀ (sp : Values.val) (values : List Values.val) (m : Mem.mem),
      Op.eval_operation ge sp op values m = evalOpBinary sem values)
    (htrans : ∀ (src₁ src₂ dst : Machregs.mreg) (tail : Asm.code),
      Asmgen.transl_op op [src₁, src₂] dst tail = do
        Asmgen.checkEq src₁ dst; return instr (← Asmgen.freg_of dst) (← Asmgen.freg_of src₂) :: tail)
    (hexec : ∀ (rd r₂ : Asm.freg) (rs : Asm.regset) (m : Mem.mem),
      Asm.exec_instr ge fn (instr rd r₂) rs m = .Next (Asm.nextinstr
        (Asm.Regset.set (.FR rd) (sem (rs (.FR rd)) (rs (.FR r₂))) rs)) m) :
    OpCorrect ge fn op := by
  intro args dst tail code rs m v ht hev
  obtain ⟨x, y, hargs, hv⟩ := evalBinaryInvOf ge op sem hevalEq
    (rs .RSP) (args.map fun r => rs (Asm.preg_of r)) m v hev
  cases args with
  | nil => simp at hargs
  | cons src₁ rest =>
    cases rest with
    | nil => simp at hargs
    | cons src₂ rest =>
      cases rest with
      | cons third rest => simp at hargs
      | nil =>
        simp only [List.map, List.cons.injEq] at hargs
        rw [← hargs.1, ← hargs.2.1] at hv
        subst v
        rw [htrans] at ht
        cases hc : Asmgen.checkEq src₁ dst with
        | Error msg => rw [hc] at ht; contradiction
        | OK unit =>
          cases unit
          have hsrc : src₁ = dst := Asmgen.checkEq_ok hc
          subst src₁
          cases hd : Asmgen.freg_of dst with
          | Error msg => rw [hc, hd] at ht; contradiction
          | OK rd =>
            cases hs : Asmgen.freg_of src₂ with
            | Error msg => rw [hc, hd, hs] at ht; contradiction
            | OK r₂ =>
              have hpd : Asm.preg_of dst = .FR rd := freg_of_eq _ _ hd
              have hps : Asm.preg_of src₂ = .FR r₂ := freg_of_eq _ _ hs
              rw [hc, hd, hs] at ht
              change Errors.res.OK (instr rd r₂ :: tail) = .OK code at ht
              cases ht
              obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetOne ge fn rs m tail
                (Asm.preg_of dst) (sem (rs (Asm.preg_of dst)) (rs (Asm.preg_of src₂)))
                (instr rd r₂) (preg_of_data dst) (by
                  rw [hpd, hps]; exact hexec rd r₂ rs m)
              exact ⟨rs', hrun, by rw [hvalue]; exact .lessdef_refl _,
                fun r hd hn _ => hsame r hd hn⟩

private theorem unaryRegsCorrect {Dst Src : Type}
    (ge : Asm.genv) (fn : Asm.function)
    (op : Op.operation) (sem : Values.val → Values.val)
    (dstOf : Machregs.mreg → Errors.res Dst) (srcOf : Machregs.mreg → Errors.res Src)
    (dstPreg : Dst → Asm.preg) (srcPreg : Src → Asm.preg)
    (instr : Dst → Src → Asm.instruction)
    (hdst : ∀ {r d}, dstOf r = .OK d → Asm.preg_of r = dstPreg d)
    (hsrc : ∀ {r s}, srcOf r = .OK s → Asm.preg_of r = srcPreg s)
    (hevalEq : ∀ (sp : Values.val) (values : List Values.val) (m : Mem.mem),
      Op.eval_operation ge sp op values m = evalOpUnary sem values)
    (htrans : ∀ (src dst : Machregs.mreg) (tail : Asm.code),
      Asmgen.transl_op op [src] dst tail = do
        return instr (← dstOf dst) (← srcOf src) :: tail)
    (hexec : ∀ (rd : Dst) (sr : Src) (rs : Asm.regset) (m : Mem.mem),
      Asm.exec_instr ge fn (instr rd sr) rs m = .Next (Asm.nextinstr
        (Asm.Regset.set (dstPreg rd) (sem (rs (srcPreg sr))) rs)) m) :
    OpCorrect ge fn op := by
  intro args dst tail code rs m v ht hev
  obtain ⟨x, hargs, hv⟩ := evalUnaryInvOf ge op sem hevalEq
    (rs .RSP) (args.map fun r => rs (Asm.preg_of r)) m v hev
  cases args with
  | nil => simp at hargs
  | cons src rest =>
    cases rest with
    | cons next rest => simp at hargs
    | nil =>
      simp only [List.map, List.cons.injEq] at hargs
      rw [← hargs.1] at hv
      subst v
      rw [htrans] at ht
      cases hd : dstOf dst with
      | Error msg => rw [hd] at ht; contradiction
      | OK rd =>
        cases hs : srcOf src with
        | Error msg => rw [hd, hs] at ht; contradiction
        | OK sr =>
          have hpd : Asm.preg_of dst = dstPreg rd := hdst hd
          have hps : Asm.preg_of src = srcPreg sr := hsrc hs
          rw [hd, hs] at ht
          change Errors.res.OK (instr rd sr :: tail) = .OK code at ht
          cases ht
          obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetOne ge fn rs m tail
            (Asm.preg_of dst) (sem (rs (Asm.preg_of src))) (instr rd sr)
            (preg_of_data dst) (by rw [hpd, hps]; exact hexec rd sr rs m)
          exact ⟨rs', hrun, by rw [hvalue]; exact .lessdef_refl _,
            fun r hd hn _ => hsame r hd hn⟩

private theorem unaryRegsPartialCorrect {Dst Src : Type}
    (ge : Asm.genv) (fn : Asm.function)
    (op : Op.operation) (sem : Values.val → Option Values.val)
    (dstOf : Machregs.mreg → Errors.res Dst) (srcOf : Machregs.mreg → Errors.res Src)
    (dstPreg : Dst → Asm.preg) (srcPreg : Src → Asm.preg)
    (instr : Dst → Src → Asm.instruction)
    (hdst : ∀ {r d}, dstOf r = .OK d → Asm.preg_of r = dstPreg d)
    (hsrc : ∀ {r s}, srcOf r = .OK s → Asm.preg_of r = srcPreg s)
    (hevalEq : ∀ (sp : Values.val) (values : List Values.val) (m : Mem.mem),
      Op.eval_operation ge sp op values m = evalOpUnaryPartial sem values)
    (htrans : ∀ (src dst : Machregs.mreg) (tail : Asm.code),
      Asmgen.transl_op op [src] dst tail = do
        return instr (← dstOf dst) (← srcOf src) :: tail)
    (hexec : ∀ (rd : Dst) (sr : Src) (rs : Asm.regset) (m : Mem.mem),
      Asm.exec_instr ge fn (instr rd sr) rs m = .Next (Asm.nextinstr
        (Asm.Regset.set (dstPreg rd) (Values.Val.maketotal (sem (rs (srcPreg sr)))) rs)) m) :
    OpCorrect ge fn op := by
  intro args dst tail code rs m v ht hev
  cases args with
  | nil => rw [hevalEq] at hev; simp [evalOpUnaryPartial] at hev
  | cons src rest =>
    cases rest with
    | cons next rest => rw [hevalEq] at hev; simp [evalOpUnaryPartial] at hev
    | nil =>
      simp only [List.map] at hev
      rw [hevalEq] at hev
      change sem (rs (Asm.preg_of src)) = some v at hev
      rw [htrans] at ht
      cases hd : dstOf dst with
      | Error msg => rw [hd] at ht; contradiction
      | OK rd =>
        cases hs : srcOf src with
        | Error msg => rw [hd, hs] at ht; contradiction
        | OK sr =>
          have hpd : Asm.preg_of dst = dstPreg rd := hdst hd
          have hps : Asm.preg_of src = srcPreg sr := hsrc hs
          rw [hd, hs] at ht
          change Errors.res.OK (instr rd sr :: tail) = .OK code at ht
          cases ht
          obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetOne ge fn rs m tail
            (Asm.preg_of dst) (Values.Val.maketotal (sem (rs (Asm.preg_of src)))) (instr rd sr)
            (preg_of_data dst) (by rw [hpd, hps]; exact hexec rd sr rs m)
          refine ⟨rs', hrun, ?_, ?_⟩
          · rw [hvalue, hev]
            exact .lessdef_refl _
          · intro r hdata hne _
            exact hsame r hdata hne


private theorem cfloatEqDecTrue {x y : CFloat}
    (h : Float.eqDec x y = true) : x = y := by
  cases x with
  | ofBits xb =>
    cases y with
    | ofBits yb =>
      simp only [Float.eqDec, beq_iff_eq] at h
      cases h
      rfl

private theorem cfloat32EqDecTrue {x y : CFloat32}
    (h : Float32.eqDec x y = true) : x = y := by
  cases x with
  | ofBits xb =>
    cases y with
    | ofBits yb =>
      simp only [Float32.eqDec, beq_iff_eq] at h
      cases h
      rfl

set_option maxHeartbeats 0 in
private theorem translOpIntconstCorrect (ge : Asm.genv) (fn : Asm.function)
    (n : I32) : OpCorrect ge fn (.Ointconst n) := by
  intro args res tail code rs m v htrans heval
  cases args with
  | cons a rest =>
    simp only [List.map, Op.eval_operation, evalOpNullary] at heval
    contradiction
  | nil =>
    simp only [List.map, Op.eval_operation, evalOpNullary, Option.some.injEq] at heval
    subst v
    rw [Asmgen.translOp_intconst] at htrans
    set_option maxHeartbeats 0 in cases hz : n == 0
    case false =>
      cases hr : Asmgen.ireg_of res with
      | Error msg =>
        rw [hr] at htrans
        change Errors.res.Error msg = .OK code at htrans
        contradiction
      | OK rd =>
        have hpreg : Asm.preg_of res = .IR rd := ireg_of_eq _ _ hr
        rw [hr, hz] at htrans
        change Errors.res.OK (.Pmovl_ri rd n :: tail) = .OK code at htrans
        cases htrans
        obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetNfOne ge fn rs m tail
          (Asm.preg_of res) (.Vint n) (.Pmovl_ri rd n) (preg_of_data res) (by
            rw [hpreg]
            rfl)
        refine ⟨rs', hrun, ?_, ?_⟩
        · rw [hvalue]; exact .lessdef_refl _
        · intro r hdata hne _; exact hsame r hdata hne
    case true =>
      have hn : n = 0 := beq_iff_eq.mp hz
      subst n
      cases hr : Asmgen.ireg_of res with
      | Error msg =>
        rw [hr] at htrans
        change Errors.res.Error msg = .OK code at htrans
        contradiction
      | OK rd =>
        have hpreg : Asm.preg_of res = .IR rd := ireg_of_eq _ _ hr
        rw [hr, hz] at htrans
        change Errors.res.OK (.Pxorl_r rd :: tail) = .OK code at htrans
        cases htrans
        obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetNfOne ge fn rs m tail
          (Asm.preg_of res) (.Vint 0) (.Pxorl_r rd) (preg_of_data res) (by
            rw [hpreg]
            rfl)
        refine ⟨rs', hrun, ?_, ?_⟩
        · rw [hvalue]; exact .lessdef_refl _
        · intro r hdata hne _; exact hsame r hdata hne

set_option maxHeartbeats 0 in
private theorem translOpLongconstCorrect (ge : Asm.genv) (fn : Asm.function)
    (n : I64) : OpCorrect ge fn (.Olongconst n) := by
  intro args res tail code rs m v htrans heval
  cases args with
  | cons a rest =>
    simp only [List.map, Op.eval_operation, evalOpNullary] at heval
    contradiction
  | nil =>
    simp only [List.map, Op.eval_operation, evalOpNullary, Option.some.injEq] at heval
    subst v
    rw [Asmgen.translOp_longconst] at htrans
    set_option maxHeartbeats 0 in cases hz : n == 0
    case false =>
      cases hr : Asmgen.ireg_of res with
      | Error msg =>
        rw [hr] at htrans
        change Errors.res.Error msg = .OK code at htrans
        contradiction
      | OK rd =>
        have hpreg : Asm.preg_of res = .IR rd := ireg_of_eq _ _ hr
        rw [hr, hz] at htrans
        change Errors.res.OK (.Pmovq_ri rd n :: tail) = .OK code at htrans
        cases htrans
        obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetNfOne ge fn rs m tail
          (Asm.preg_of res) (.Vlong n) (.Pmovq_ri rd n) (preg_of_data res) (by
            rw [hpreg]
            rfl)
        refine ⟨rs', hrun, ?_, ?_⟩
        · rw [hvalue]; exact .lessdef_refl _
        · intro r hdata hne _; exact hsame r hdata hne
    case true =>
      have hn : n = 0 := beq_iff_eq.mp hz
      subst n
      cases hr : Asmgen.ireg_of res with
      | Error msg =>
        rw [hr] at htrans
        change Errors.res.Error msg = .OK code at htrans
        contradiction
      | OK rd =>
        have hpreg : Asm.preg_of res = .IR rd := ireg_of_eq _ _ hr
        rw [hr, hz] at htrans
        change Errors.res.OK (.Pxorq_r rd :: tail) = .OK code at htrans
        cases htrans
        obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetNfOne ge fn rs m tail
          (Asm.preg_of res) (.Vlong 0) (.Pxorq_r rd) (preg_of_data res) (by
            rw [hpreg]
            rfl)
        refine ⟨rs', hrun, ?_, ?_⟩
        · rw [hvalue]; exact .lessdef_refl _
        · intro r hdata hne _; exact hsame r hdata hne

set_option maxHeartbeats 0 in
private theorem translOpFloatconstCorrect (ge : Asm.genv) (fn : Asm.function)
    (n : CFloat) : OpCorrect ge fn (.Ofloatconst n) := by
  intro args res tail code rs m v htrans heval
  cases args with
  | cons a rest =>
    simp only [List.map, Op.eval_operation, evalOpNullary] at heval
    contradiction
  | nil =>
    simp only [List.map, Op.eval_operation, evalOpNullary, Option.some.injEq] at heval
    subst v
    rw [Asmgen.translOp_floatconst] at htrans
    set_option maxHeartbeats 0 in cases hz : Float.eqDec n Float.zero
    case false =>
      cases hr : Asmgen.freg_of res with
      | Error msg =>
        rw [hr] at htrans
        change Errors.res.Error msg = .OK code at htrans
        contradiction
      | OK rd =>
        have hpreg : Asm.preg_of res = .FR rd := freg_of_eq _ _ hr
        rw [hr, hz] at htrans
        change Errors.res.OK (.Pmovsd_fi rd n :: tail) = .OK code at htrans
        cases htrans
        obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetOne ge fn rs m tail
          (Asm.preg_of res) (.Vfloat n) (.Pmovsd_fi rd n) (preg_of_data res) (by
            rw [hpreg]
            rfl)
        refine ⟨rs', hrun, ?_, ?_⟩
        · rw [hvalue]; exact .lessdef_refl _
        · intro r hdata hne _; exact hsame r hdata hne
    case true =>
      have hn : n = Float.zero := cfloatEqDecTrue hz
      subst n
      cases hr : Asmgen.freg_of res with
      | Error msg =>
        rw [hr] at htrans
        change Errors.res.Error msg = .OK code at htrans
        contradiction
      | OK rd =>
        have hpreg : Asm.preg_of res = .FR rd := freg_of_eq _ _ hr
        rw [hr, hz] at htrans
        change Errors.res.OK (.Pxorpd_f rd :: tail) = .OK code at htrans
        cases htrans
        obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetNfOne ge fn rs m tail
          (Asm.preg_of res) (.Vfloat Float.zero) (.Pxorpd_f rd)
          (preg_of_data res) (by rw [hpreg]; rfl)
        refine ⟨rs', hrun, ?_, ?_⟩
        · rw [hvalue]; exact .lessdef_refl _
        · intro r hdata hne _; exact hsame r hdata hne

set_option maxHeartbeats 0 in
private theorem translOpSingleconstCorrect (ge : Asm.genv) (fn : Asm.function)
    (n : CFloat32) : OpCorrect ge fn (.Osingleconst n) := by
  intro args res tail code rs m v htrans heval
  cases args with
  | cons a rest =>
    simp only [List.map, Op.eval_operation, evalOpNullary] at heval
    contradiction
  | nil =>
    simp only [List.map, Op.eval_operation, evalOpNullary, Option.some.injEq] at heval
    subst v
    rw [Asmgen.translOp_singleconst] at htrans
    set_option maxHeartbeats 0 in cases hz : Float32.eqDec n Float32.zero
    case false =>
      cases hr : Asmgen.freg_of res with
      | Error msg =>
        rw [hr] at htrans
        change Errors.res.Error msg = .OK code at htrans
        contradiction
      | OK rd =>
        have hpreg : Asm.preg_of res = .FR rd := freg_of_eq _ _ hr
        rw [hr, hz] at htrans
        change Errors.res.OK (.Pmovss_fi rd n :: tail) = .OK code at htrans
        cases htrans
        obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetOne ge fn rs m tail
          (Asm.preg_of res) (.Vsingle n) (.Pmovss_fi rd n) (preg_of_data res) (by
            rw [hpreg]
            rfl)
        refine ⟨rs', hrun, ?_, ?_⟩
        · rw [hvalue]; exact .lessdef_refl _
        · intro r hdata hne _; exact hsame r hdata hne

    case true =>
      have hn : n = Float32.zero := cfloat32EqDecTrue hz
      subst n
      cases hr : Asmgen.freg_of res with
      | Error msg =>
        rw [hr] at htrans
        change Errors.res.Error msg = .OK code at htrans
        contradiction
      | OK rd =>
        have hpreg : Asm.preg_of res = .FR rd := freg_of_eq _ _ hr
        rw [hr, hz] at htrans
        change Errors.res.OK (.Pxorps_f rd :: tail) = .OK code at htrans
        cases htrans
        obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetNfOne ge fn rs m tail
          (Asm.preg_of res) (.Vsingle Float32.zero) (.Pxorps_f rd)
          (preg_of_data res) (by rw [hpreg]; rfl)
        refine ⟨rs', hrun, ?_, ?_⟩
        · rw [hvalue]; exact .lessdef_refl _
        · intro r hdata hne _; exact hsame r hdata hne

private theorem evalNegInv (ge : Asm.genv) (sp : Values.val)
    (values : List Values.val) (m : Mem.mem) (v : Values.val)
    (h : Op.eval_operation ge sp .Oneg values m = some v) :
    ∃ x, values = [x] ∧ v = Values.Val.neg x := by
  cases values with
  | nil => simp [Op.eval_operation, evalOpUnary] at h
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [Op.eval_operation, evalOpUnary, Option.some.injEq] at h
      exact ⟨x, rfl, h.symm⟩
    | cons y rest => simp [Op.eval_operation, evalOpUnary] at h

private theorem evalNeglInv (ge : Asm.genv) (sp : Values.val)
    (values : List Values.val) (m : Mem.mem) (v : Values.val)
    (h : Op.eval_operation ge sp .Onegl values m = some v) :
    ∃ x, values = [x] ∧ v = Values.Val.negl x := by
  cases values with
  | nil => simp [Op.eval_operation, evalOpUnary] at h
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [Op.eval_operation, evalOpUnary, Option.some.injEq] at h
      exact ⟨x, rfl, h.symm⟩
    | cons y rest => simp [Op.eval_operation, evalOpUnary] at h

private theorem evalNotInv (ge : Asm.genv) (sp : Values.val)
    (values : List Values.val) (m : Mem.mem) (v : Values.val)
    (h : Op.eval_operation ge sp .Onot values m = some v) :
    ∃ x, values = [x] ∧ v = Values.Val.notint x := by
  cases values with
  | nil => simp [Op.eval_operation, evalOpUnary] at h
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [Op.eval_operation, evalOpUnary, Option.some.injEq] at h
      exact ⟨x, rfl, h.symm⟩
    | cons y rest => simp [Op.eval_operation, evalOpUnary] at h

private theorem evalNotlInv (ge : Asm.genv) (sp : Values.val)
    (values : List Values.val) (m : Mem.mem) (v : Values.val)
    (h : Op.eval_operation ge sp .Onotl values m = some v) :
    ∃ x, values = [x] ∧ v = Values.Val.notl x := by
  cases values with
  | nil => simp [Op.eval_operation, evalOpUnary] at h
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [Op.eval_operation, evalOpUnary, Option.some.injEq] at h
      exact ⟨x, rfl, h.symm⟩
    | cons y rest => simp [Op.eval_operation, evalOpUnary] at h

private theorem translOpNegCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oneg :=
  unarySameNfCorrect ge fn .Oneg (Values.Val.neg) .Pnegl
    (fun _ _ _ => rfl) (evalNegInv ge) Asmgen.translOp_neg (fun _ _ _ => rfl)

private theorem translOpNeglCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Onegl :=
  unarySameNfCorrect ge fn .Onegl (Values.Val.negl) .Pnegq
    (fun _ _ _ => rfl) (evalNeglInv ge) Asmgen.translOp_negl (fun _ _ _ => rfl)

private theorem translOpNotCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Onot :=
  unarySameNfCorrect ge fn .Onot (Values.Val.notint) .Pnotl
    (fun _ _ _ => rfl) (evalNotInv ge) Asmgen.translOp_not (fun _ _ _ => rfl)

private theorem translOpNotlCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Onotl :=
  unarySameNfCorrect ge fn .Onotl (Values.Val.notl) .Pnotq
    (fun _ _ _ => rfl) (evalNotlInv ge) Asmgen.translOp_notl (fun _ _ _ => rfl)

private theorem translOpSubCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Osub :=
  binarySameNfCorrect ge fn .Osub Values.Val.sub .Psubl_rr
    (fun _ _ _ => rfl) Asmgen.translOp_sub (fun _ _ _ _ => rfl)

private theorem translOpMulCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omul :=
  binarySameNfCorrect ge fn .Omul (Values.Val.mul) .Pimull_rr
    (fun _ _ _ => rfl) Asmgen.translOp_mul (fun _ _ _ _ => rfl)

private theorem translOpAndCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oand :=
  binarySameNfCorrect ge fn .Oand (Values.Val.and) .Pandl_rr
    (fun _ _ _ => rfl) Asmgen.translOp_and (fun _ _ _ _ => rfl)

private theorem translOpOrCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oor :=
  binarySameNfCorrect ge fn .Oor (Values.Val.or) .Porl_rr
    (fun _ _ _ => rfl) Asmgen.translOp_or (fun _ _ _ _ => rfl)

private theorem translOpXorCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oxor :=
  binarySameNfCorrect ge fn .Oxor (Values.Val.xor) .Pxorl_rr
    (fun _ _ _ => rfl) Asmgen.translOp_xor (fun _ _ _ _ => rfl)

private theorem translOpSublCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Osubl :=
  binarySameNfCorrect ge fn .Osubl Values.Val.subl .Psubq_rr
    (fun _ _ _ => rfl) Asmgen.translOp_subl (fun _ _ _ _ => rfl)

private theorem translOpMullCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omull :=
  binarySameNfCorrect ge fn .Omull (Values.Val.mull) .Pimulq_rr
    (fun _ _ _ => rfl) Asmgen.translOp_mull (fun _ _ _ _ => rfl)

private theorem translOpAndlCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oandl :=
  binarySameNfCorrect ge fn .Oandl (Values.Val.andl) .Pandq_rr
    (fun _ _ _ => rfl) Asmgen.translOp_andl (fun _ _ _ _ => rfl)

private theorem translOpOrlCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oorl :=
  binarySameNfCorrect ge fn .Oorl (Values.Val.orl) .Porq_rr
    (fun _ _ _ => rfl) Asmgen.translOp_orl (fun _ _ _ _ => rfl)

private theorem translOpXorlCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oxorl :=
  binarySameNfCorrect ge fn .Oxorl (Values.Val.xorl) .Pxorq_rr
    (fun _ _ _ => rfl) Asmgen.translOp_xorl (fun _ _ _ _ => rfl)

private theorem translOpMulimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Omulimm n) :=
  unarySameNfCorrectEq ge fn (.Omulimm n)
    (fun v => Values.Val.mul v (.Vint n)) (fun r => .Pimull_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_mulimm n) (fun _ _ _ => rfl)

private theorem translOpAndimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Oandimm n) :=
  unarySameNfCorrectEq ge fn (.Oandimm n)
    (fun v => Values.Val.and v (.Vint n)) (fun r => .Pandl_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_andimm n) (fun _ _ _ => rfl)

private theorem translOpOrimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Oorimm n) :=
  unarySameNfCorrectEq ge fn (.Oorimm n)
    (fun v => Values.Val.or v (.Vint n)) (fun r => .Porl_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_orimm n) (fun _ _ _ => rfl)

private theorem translOpXorimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Oxorimm n) :=
  unarySameNfCorrectEq ge fn (.Oxorimm n)
    (fun v => Values.Val.xor v (.Vint n)) (fun r => .Pxorl_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_xorimm n) (fun _ _ _ => rfl)

private theorem translOpShlimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Oshlimm n) :=
  unarySameNfCorrectEq ge fn (.Oshlimm n)
    (fun v => Values.Val.shl v (.Vint n)) (fun r => .Psall_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_shlimm n) (fun _ _ _ => rfl)

private theorem translOpShrimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Oshrimm n) :=
  unarySameNfCorrectEq ge fn (.Oshrimm n)
    (fun v => Values.Val.shr v (.Vint n)) (fun r => .Psarl_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_shrimm n) (fun _ _ _ => rfl)

private theorem translOpShruimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Oshruimm n) :=
  unarySameNfCorrectEq ge fn (.Oshruimm n)
    (fun v => Values.Val.shru v (.Vint n)) (fun r => .Pshrl_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_shruimm n) (fun _ _ _ => rfl)

private theorem translOpRorimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Ororimm n) :=
  unarySameNfCorrectEq ge fn (.Ororimm n)
    (fun v => Values.Val.ror v (.Vint n)) (fun r => .Prorl_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_rorimm n) (fun _ _ _ => rfl)

private theorem translOpShldimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Oshldimm n) :=
  binarySameNfCorrect ge fn (.Oshldimm n)
    (fun v₁ v₂ => Values.Val.or
      (Values.Val.shl v₁ (.Vint n))
      (Values.Val.shru v₂ (.Vint (Wrd.sub (Wrd.iwordsize 32) n))))
    (fun rd r₂ => .Pshld_ri rd r₂ n)
    (fun _ _ _ => rfl) (Asmgen.translOp_shldimm n) (fun _ _ _ _ => rfl)

private theorem translOpMullimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I64) :
    OpCorrect ge fn (.Omullimm n) :=
  unarySameNfCorrectEq ge fn (.Omullimm n)
    (fun v => Values.Val.mull v (.Vlong n)) (fun r => .Pimulq_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_mullimm n) (fun _ _ _ => rfl)

private theorem translOpAddlimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I64) :
    OpCorrect ge fn (.Oaddlimm n) :=
  unarySameNfCorrectEq ge fn (.Oaddlimm n)
    (fun v => Values.Val.addl v (.Vlong n)) (fun r => .Paddq_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_addlimm n) (fun _ _ _ => rfl)

private theorem translOpAndlimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I64) :
    OpCorrect ge fn (.Oandlimm n) :=
  unarySameNfCorrectEq ge fn (.Oandlimm n)
    (fun v => Values.Val.andl v (.Vlong n)) (fun r => .Pandq_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_andlimm n) (fun _ _ _ => rfl)

private theorem translOpOrlimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I64) :
    OpCorrect ge fn (.Oorlimm n) :=
  unarySameNfCorrectEq ge fn (.Oorlimm n)
    (fun v => Values.Val.orl v (.Vlong n)) (fun r => .Porq_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_orlimm n) (fun _ _ _ => rfl)

private theorem translOpXorlimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I64) :
    OpCorrect ge fn (.Oxorlimm n) :=
  unarySameNfCorrectEq ge fn (.Oxorlimm n)
    (fun v => Values.Val.xorl v (.Vlong n)) (fun r => .Pxorq_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_xorlimm n) (fun _ _ _ => rfl)

private theorem translOpShllimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Oshllimm n) :=
  unarySameNfCorrectEq ge fn (.Oshllimm n)
    (fun v => Values.Val.shll v (.Vint n)) (fun r => .Psalq_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_shllimm n) (fun _ _ _ => rfl)

private theorem translOpShrlimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Oshrlimm n) :=
  unarySameNfCorrectEq ge fn (.Oshrlimm n)
    (fun v => Values.Val.shrl v (.Vint n)) (fun r => .Psarq_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_shrlimm n) (fun _ _ _ => rfl)

private theorem translOpShrluimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Oshrluimm n) :=
  unarySameNfCorrectEq ge fn (.Oshrluimm n)
    (fun v => Values.Val.shrlu v (.Vint n)) (fun r => .Pshrq_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_shrluimm n) (fun _ _ _ => rfl)

private theorem translOpRorlimmCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Ororlimm n) :=
  unarySameNfCorrectEq ge fn (.Ororlimm n)
    (fun v => Values.Val.rorl v (.Vint n)) (fun r => .Prorq_ri r n)
    (fun _ _ _ => rfl) (Asmgen.translOp_rorlimm n) (fun _ _ _ => rfl)

private theorem translOpLowlongCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Olowlong :=
  unarySameCorrectEq ge fn .Olowlong Values.Val.loword .Pmovls_rr
    (fun _ _ _ => rfl) Asmgen.translOp_lowlong (fun _ _ _ => rfl)

private theorem translOpMakelongCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omakelong := by
  intro args res tail code rs m v htrans heval
  change Asmgen.error "transl_op" = .OK code at htrans
  contradiction

private theorem translOpHighlongCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Ohighlong := by
  intro args res tail code rs m v htrans heval
  change Asmgen.error "transl_op" = .OK code at htrans
  contradiction

private theorem translOpCast16signedCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Ocast16signed :=
  unaryCorrectCore false ge fn .Ocast16signed (Values.Val.sign_ext 16) .Pmovsw_rr
    (fun _ _ _ => rfl) Asmgen.translOp_cast16signed (fun _ _ _ _ => rfl)

private theorem translOpCast16unsignedCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Ocast16unsigned :=
  unaryCorrectCore false ge fn .Ocast16unsigned (Values.Val.zero_ext 16) .Pmovzw_rr
    (fun _ _ _ => rfl) Asmgen.translOp_cast16unsigned (fun _ _ _ _ => rfl)

private theorem translOpCast32signedCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Ocast32signed :=
  unaryCorrectCore false ge fn .Ocast32signed Values.Val.longofint .Pmovsl_rr
    (fun _ _ _ => rfl) Asmgen.translOp_cast32signed (fun _ _ _ _ => rfl)

private theorem translOpCast32unsignedCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Ocast32unsigned :=
  unaryCorrectCore false ge fn .Ocast32unsigned Values.Val.longofintu .Pmovzl_rr
    (fun _ _ _ => rfl) Asmgen.translOp_cast32unsigned (fun _ _ _ _ => rfl)

private theorem translOpShlCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oshl :=
  binarySameCxNfCorrect ge fn .Oshl (Values.Val.shl) .Psall_rcl
    (fun _ _ _ => rfl) Asmgen.translOp_shl (fun _ _ _ => rfl)

private theorem translOpShrCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oshr :=
  binarySameCxNfCorrect ge fn .Oshr (Values.Val.shr) .Psarl_rcl
    (fun _ _ _ => rfl) Asmgen.translOp_shr (fun _ _ _ => rfl)

private theorem translOpShruCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oshru :=
  binarySameCxNfCorrect ge fn .Oshru (Values.Val.shru) .Pshrl_rcl
    (fun _ _ _ => rfl) Asmgen.translOp_shru (fun _ _ _ => rfl)

private theorem translOpShllCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oshll :=
  binarySameCxNfCorrect ge fn .Oshll Values.Val.shll .Psalq_rcl
    (fun _ _ _ => rfl) Asmgen.translOp_shll (fun _ _ _ => rfl)

private theorem translOpShrlCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oshrl :=
  binarySameCxNfCorrect ge fn .Oshrl Values.Val.shrl .Psarq_rcl
    (fun _ _ _ => rfl) Asmgen.translOp_shrl (fun _ _ _ => rfl)

private theorem translOpShrluCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oshrlu :=
  binarySameCxNfCorrect ge fn .Oshrlu Values.Val.shrlu .Pshrq_rcl
    (fun _ _ _ => rfl) Asmgen.translOp_shrlu (fun _ _ _ => rfl)

private theorem translOpNegfCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Onegf :=
  unarySameFloatCorrect ge fn .Onegf (Values.Val.negf) .Pnegd
    (fun _ _ _ => rfl) Asmgen.translOp_negf (fun _ _ _ => rfl)

private theorem translOpAbsfCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oabsf :=
  unarySameFloatCorrect ge fn .Oabsf (Values.Val.absf) .Pabsd
    (fun _ _ _ => rfl) Asmgen.translOp_absf (fun _ _ _ => rfl)

private theorem translOpAddfCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oaddf :=
  binarySameFloatCorrect ge fn .Oaddf (Values.Val.addf) .Paddd_ff
    (fun _ vs _ => by
      rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [Op.eval_operation, evalOpBinary]) Asmgen.translOp_addf (fun _ _ _ _ => rfl)

private theorem translOpSubfCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Osubf :=
  binarySameFloatCorrect ge fn .Osubf (Values.Val.subf) .Psubd_ff
    (fun _ vs _ => by
      rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [Op.eval_operation, evalOpBinary]) Asmgen.translOp_subf (fun _ _ _ _ => rfl)

private theorem translOpMulfCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omulf :=
  binarySameFloatCorrect ge fn .Omulf (Values.Val.mulf) .Pmuld_ff
    (fun _ vs _ => by
      rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [Op.eval_operation, evalOpBinary]) Asmgen.translOp_mulf (fun _ _ _ _ => rfl)

private theorem translOpDivfCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Odivf :=
  binarySameFloatCorrect ge fn .Odivf (Values.Val.divf) .Pdivd_ff
    (fun _ vs _ => by
      rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [Op.eval_operation, evalOpBinary]) Asmgen.translOp_divf (fun _ _ _ _ => rfl)

private theorem translOpMaxfCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omaxf :=
  binarySameFloatCorrect ge fn .Omaxf Op.maxf .Pmaxsd
    (fun _ _ _ => rfl) Asmgen.translOp_maxf (fun _ _ _ _ => rfl)

private theorem translOpMinfCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Ominf :=
  binarySameFloatCorrect ge fn .Ominf Op.minf .Pminsd
    (fun _ _ _ => rfl) Asmgen.translOp_minf (fun _ _ _ _ => rfl)

private theorem translOpNegfsCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Onegfs :=
  unarySameFloatCorrect ge fn .Onegfs (Values.Val.negfs) .Pnegs
    (fun _ _ _ => rfl) Asmgen.translOp_negfs (fun _ _ _ => rfl)

private theorem translOpAbsfsCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oabsfs :=
  unarySameFloatCorrect ge fn .Oabsfs (Values.Val.absfs) .Pabss
    (fun _ _ _ => rfl) Asmgen.translOp_absfs (fun _ _ _ => rfl)

private theorem translOpAddfsCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Oaddfs :=
  binarySameFloatCorrect ge fn .Oaddfs (Values.Val.addfs) .Padds_ff
    (fun _ vs _ => by
      rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [Op.eval_operation, evalOpBinary]) Asmgen.translOp_addfs (fun _ _ _ _ => rfl)

private theorem translOpSubfsCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Osubfs :=
  binarySameFloatCorrect ge fn .Osubfs (Values.Val.subfs) .Psubs_ff
    (fun _ vs _ => by
      rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [Op.eval_operation, evalOpBinary]) Asmgen.translOp_subfs (fun _ _ _ _ => rfl)

private theorem translOpMulfsCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omulfs :=
  binarySameFloatCorrect ge fn .Omulfs (Values.Val.mulfs) .Pmuls_ff
    (fun _ vs _ => by
      rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [Op.eval_operation, evalOpBinary]) Asmgen.translOp_mulfs (fun _ _ _ _ => rfl)

private theorem translOpDivfsCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Odivfs :=
  binarySameFloatCorrect ge fn .Odivfs (Values.Val.divfs) .Pdivs_ff
    (fun _ vs _ => by
      rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [Op.eval_operation, evalOpBinary]) Asmgen.translOp_divfs (fun _ _ _ _ => rfl)

private theorem translOpSingleOfFloatCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Osingleoffloat :=
  unaryRegsCorrect ge fn .Osingleoffloat Values.Val.singleoffloat
    Asmgen.freg_of Asmgen.freg_of Asm.preg.FR Asm.preg.FR .Pcvtsd2ss_ff
    (freg_of_eq _ _) (freg_of_eq _ _) (fun _ _ _ => rfl) Asmgen.translOp_singleoffloat
    (fun _ _ _ _ => rfl)

private theorem translOpFloatOfSingleCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Ofloatofsingle :=
  unaryRegsCorrect ge fn .Ofloatofsingle Values.Val.floatofsingle
    Asmgen.freg_of Asmgen.freg_of Asm.preg.FR Asm.preg.FR .Pcvtss2sd_ff
    (freg_of_eq _ _) (freg_of_eq _ _) (fun _ _ _ => rfl) Asmgen.translOp_floatofsingle
    (fun _ _ _ _ => rfl)

private theorem translOpFloatOfIntCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Ofloatofint :=
  unaryRegsPartialCorrect ge fn .Ofloatofint Values.Val.floatofint
    Asmgen.freg_of Asmgen.ireg_of Asm.preg.FR Asm.preg.IR .Pcvtsi2sd_fr
    (freg_of_eq _ _) (ireg_of_eq _ _) (fun _ _ _ => rfl) Asmgen.translOp_floatofint
    (fun _ _ _ _ => rfl)

private theorem translOpSingleOfIntCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Osingleofint :=
  unaryRegsPartialCorrect ge fn .Osingleofint Values.Val.singleofint
    Asmgen.freg_of Asmgen.ireg_of Asm.preg.FR Asm.preg.IR .Pcvtsi2ss_fr
    (freg_of_eq _ _) (ireg_of_eq _ _) (fun _ _ _ => rfl) Asmgen.translOp_singleofint
    (fun _ _ _ _ => rfl)

private theorem translOpFloatOfLongCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Ofloatoflong :=
  unaryRegsPartialCorrect ge fn .Ofloatoflong Values.Val.floatoflong
    Asmgen.freg_of Asmgen.ireg_of Asm.preg.FR Asm.preg.IR .Pcvtsl2sd_fr
    (freg_of_eq _ _) (ireg_of_eq _ _) (fun _ _ _ => rfl) Asmgen.translOp_floatoflong
    (fun _ _ _ _ => rfl)

private theorem translOpSingleOfLongCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Osingleoflong :=
  unaryRegsPartialCorrect ge fn .Osingleoflong Values.Val.singleoflong
    Asmgen.freg_of Asmgen.ireg_of Asm.preg.FR Asm.preg.IR .Pcvtsl2ss_fr
    (freg_of_eq _ _) (ireg_of_eq _ _) (fun _ _ _ => rfl) Asmgen.translOp_singleoflong
    (fun _ _ _ _ => rfl)

private theorem translOpIntOfFloatCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Ointoffloat :=
  unaryRegsPartialCorrect ge fn .Ointoffloat Values.Val.intoffloat
    Asmgen.ireg_of Asmgen.freg_of Asm.preg.IR Asm.preg.FR .Pcvttsd2si_rf
    (ireg_of_eq _ _) (freg_of_eq _ _) (fun _ _ _ => rfl) Asmgen.translOp_intoffloat
    (fun _ _ _ _ => rfl)

private theorem translOpIntOfSingleCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Ointofsingle :=
  unaryRegsPartialCorrect ge fn .Ointofsingle Values.Val.intofsingle
    Asmgen.ireg_of Asmgen.freg_of Asm.preg.IR Asm.preg.FR .Pcvttss2si_rf
    (ireg_of_eq _ _) (freg_of_eq _ _) (fun _ _ _ => rfl) Asmgen.translOp_intofsingle
    (fun _ _ _ _ => rfl)

private theorem translOpLongOfFloatCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Olongoffloat :=
  unaryRegsPartialCorrect ge fn .Olongoffloat Values.Val.longoffloat
    Asmgen.ireg_of Asmgen.freg_of Asm.preg.IR Asm.preg.FR .Pcvttsd2sl_rf
    (ireg_of_eq _ _) (freg_of_eq _ _) (fun _ _ _ => rfl) Asmgen.translOp_longoffloat
    (fun _ _ _ _ => rfl)

private theorem translOpLongOfSingleCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Olongofsingle :=
  unaryRegsPartialCorrect ge fn .Olongofsingle Values.Val.longofsingle
    Asmgen.ireg_of Asmgen.freg_of Asm.preg.IR Asm.preg.FR .Pcvttss2sl_rf
    (ireg_of_eq _ _) (freg_of_eq _ _) (fun _ _ _ => rfl) Asmgen.translOp_longofsingle
    (fun _ _ _ _ => rfl)

private theorem translOpIndirectSymbolCorrect (ge : Asm.genv) (fn : Asm.function)
    (id : AST.ident) : OpCorrect ge fn (.Oindirectsymbol id) := by
  intro args res tail code rs m v htrans heval
  cases args with
  | cons arg rest =>
      simp only [List.map, Op.eval_operation, evalOpNullary] at heval
      contradiction
  | nil =>
      simp only [List.map, Op.eval_operation, evalOpNullary, Option.some.injEq] at heval
      subst v
      rw [Asmgen.translOp_indirectsymbol] at htrans
      cases hr : Asmgen.ireg_of res with
      | Error msg => rw [hr] at htrans; contradiction
      | OK rd =>
        have hpreg : Asm.preg_of res = .IR rd := ireg_of_eq _ _ hr
        rw [hr] at htrans
        change Errors.res.OK (.Pmov_rs rd id :: tail) = .OK code at htrans
        cases htrans
        obtain ⟨rs', hrun, hvalue, hsame⟩ := execSetNfOne ge fn rs m tail
          (Asm.preg_of res) (Globalenvs.Genv.symbol_address ge id Ptrofs.zero) (.Pmov_rs rd id)
          (preg_of_data res) (by rw [hpreg]; rfl)
        refine ⟨rs', hrun, ?_, ?_⟩
        · rw [hvalue]
          exact .lessdef_refl _
        · intro r hdata hne _
          exact hsame r hdata hne

-- Lean: `lea`, moves, 8-bit casts, high multiplications, `shrx`.
private theorem translOpLeaEq (addr : Op.addressing) (args : List Machregs.mreg)
    (res : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op (.Olea addr) args res tail = do
      return .Pleal (← Asmgen.ireg_of res)
        (Asmgen.normalize_addrmode_32 (← Asmgen.transl_addressing addr args)) :: tail := by
  rfl

private theorem leaOpCorrect (ge : Asm.genv) (fn : Asm.function)
    (addr : Op.addressing) : OpCorrect ge fn (.Olea addr) := by
  intro args res tail code rs mem value htrans heval
  rw [translOpLeaEq] at htrans
  obtain ⟨dst, hdst, hafterDst⟩ := bindOk htrans
  obtain ⟨asmAddr, haddr, hcode⟩ := bindOk hafterDst
  cases hcode
  change Op.eval_addressing32 ge (rs .RSP) addr
    (args.map fun r => rs (Asm.preg_of r)) = some value at heval
  have hvalue := translAddressing32Correct ge haddr heval
  rw [← normalize_addrmode_32_correct ge asmAddr rs] at hvalue
  have hpreg := ireg_of_eq _ _ hdst
  let rs' := Asm.nextinstr (Asm.Regset.set (.IR dst)
    (Asm.eval_addrmode32 ge (Asmgen.normalize_addrmode_32 asmAddr) rs) rs)
  refine ⟨rs', exec_straight_one ?_ ?_, ?_, ?_⟩
  · simp [Asm.exec_instr, rs']
  · simp [rs', Asm.nextinstr, Asm.Regset.set]
  · dsimp [rs']
    rw [hpreg, nextinstr_inv _ _ (by simp), Asm.Regset.getSetSame]
    exact hvalue
  · intro r hdata hne _
    dsimp [rs']
    rw [nextinstr_inv _ _ (by cases r <;> simp_all [Asm.data_preg])]
    apply Asm.Regset.getSetOther
    simpa [hpreg] using hne

private theorem translOpLealEq (addr : Op.addressing) (args : List Machregs.mreg)
    (res : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op (.Oleal addr) args res tail = do
      let asmAddr ← Asmgen.transl_addressing addr args
      let dst ← Asmgen.ireg_of res
      match Asmgen.normalize_addrmode_64 asmAddr with
      | (normalized, none) => return .Pleaq dst normalized :: tail
      | (normalized, some delta) =>
          return [.Pleaq dst normalized, .Paddq_ri dst delta] ++ tail := by
  rfl

private theorem lealOpCorrect (ge : Asm.genv) (fn : Asm.function)
    (addr : Op.addressing) : OpCorrect ge fn (.Oleal addr) := by
  intro args res tail code rs mem value htrans heval
  rw [translOpLealEq] at htrans
  obtain ⟨asmAddr, haddr, hafterAddr⟩ := bindOk htrans
  obtain ⟨dst, hdst, hbody⟩ := bindOk hafterAddr
  change Op.eval_addressing64 ge (rs .RSP) addr
    (args.map fun r => rs (Asm.preg_of r)) = some value at heval
  have heval' : Op.eval_addressing ge (rs .RSP) addr
      (args.map fun r => rs (Asm.preg_of r)) = some value := by
    simpa [Op.eval_addressing, Archi.ptr64, CompCert.Archi.ptr64] using heval
  have hvalueGeneric := translAddressingCorrect ge haddr heval'
  have hvalue : Values.Val.lessdef value (Asm.eval_addrmode64 ge asmAddr rs) := by
    simpa [Asm.eval_addrmode, Archi.ptr64, CompCert.Archi.ptr64] using hvalueGeneric
  have hnorm := normalize_addrmode_64_correct ge asmAddr rs
  have hpreg := ireg_of_eq _ _ hdst
  rcases hn : Asmgen.normalize_addrmode_64 asmAddr with ⟨normalized, delta⟩
  cases delta with
  | none =>
      simp only [hn] at hbody hnorm
      cases hbody
      rw [hnorm] at hvalue
      let rs' := Asm.nextinstr (Asm.Regset.set (.IR dst)
        (Asm.eval_addrmode64 ge normalized rs) rs)
      refine ⟨rs', exec_straight_one ?_ ?_, ?_, ?_⟩
      · simp [Asm.exec_instr, rs']
      · simp [rs', Asm.nextinstr, Asm.Regset.set]
      · dsimp [rs']
        rw [hpreg, nextinstr_inv _ _ (by simp), Asm.Regset.getSetSame]
        exact hvalue
      · intro r hdata hne _
        dsimp [rs']
        rw [nextinstr_inv _ _ (by cases r <;> simp_all [Asm.data_preg])]
        apply Asm.Regset.getSetOther
        simpa [hpreg] using hne
  | some delta =>
      simp only [hn] at hbody hnorm
      cases hbody
      rw [hnorm] at hvalue
      let rs₁ := Asm.nextinstr (Asm.Regset.set (.IR dst)
        (Asm.eval_addrmode64 ge normalized rs) rs)
      let rs₂ := Asm.nextinstr_nf (Asm.Regset.set (.IR dst)
        (Values.Val.addl (rs₁ (.IR dst)) (.Vlong delta)) rs₁)
      refine ⟨rs₂, exec_straight_two _ _ _ _ _ _ _ (rs2 := rs₁) (m2 := mem) ?_ ?_ ?_ ?_, ?_, ?_⟩
      · simp [Asm.exec_instr, rs₁]
      · simp [Asm.exec_instr, rs₁, rs₂, Asm.nextinstr, Asm.nextinstr_nf,
          Asm.undef_regs, Asm.Regset.set]
      · dsimp [rs₁]
        rw [nextinstr_pc, Asm.Regset.getSetOther (by simp)]
      · change Asm.nextinstr_nf (Asm.Regset.set (.IR dst)
          (Values.Val.addl (rs₁ (.IR dst)) (.Vlong delta)) rs₁) .PC = _
        rw [← hpreg, nextinstr_nf_set_preg]
      · dsimp [rs₂]
        rw [hpreg, nextinstr_nf_inv1 (.IR dst) _ (by simp [Asm.data_preg])]
        rw [Asm.Regset.getSetSame]
        dsimp [rs₁]
        rw [nextinstr_inv _ _ (by simp), Asm.Regset.getSetSame]
        simpa [hpreg] using hvalue
      · intro r hdata hne _
        dsimp [rs₂]
        rw [nextinstr_nf_inv1 r _ hdata]
        rw [Asm.Regset.getSetOther (by simpa [hpreg] using hne)]
        dsimp [rs₁]
        rw [nextinstr_inv _ _ (by cases r <;> simp_all [Asm.data_preg])]
        exact Asm.Regset.getSetOther (by simpa [hpreg] using hne) _ _

private theorem moveOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omove := by
  intro args res tail code rs mem value htrans heval
  cases args with
  | nil =>
      change Asmgen.error "transl_op" = .OK code at htrans
      contradiction
  | cons source rest =>
      cases rest with
      | cons extra rest =>
          change Asmgen.error "transl_op" = .OK code at htrans
          contradiction
      | nil =>
          change some (rs (Asm.preg_of source)) = some value at heval
          cases heval
          change (Asmgen.mk_mov (Asm.preg_of res) (Asm.preg_of source) tail).bind
            (fun x => pure x) = .OK code at htrans
          cases hm : Asmgen.mk_mov (Asm.preg_of res) (Asm.preg_of source) tail with
          | Error msg => rw [hm] at htrans; contradiction
          | OK moved =>
            rw [hm] at htrans
            cases htrans
            obtain ⟨rs', hstraight, hresult, hsame⟩ := mk_mov_correct ge fn _ _ _ _ _ _ hm
            exact ⟨rs', hstraight, by rw [hresult]; exact .lessdef_refl _, by
              intro r hdata hne _
              exact hsame r hdata hne⟩

private theorem cast8OpCorrect (ge : Asm.genv) (fn : Asm.function)
    (op : Op.operation) (mk : Asm.ireg → Asm.ireg → Asm.instruction) (sem : Values.val → Values.val)
    (hop : op = .Ocast8signed ∨ op = .Ocast8unsigned)
    (htransEq : ∀ src res tail,
      Asmgen.transl_op op [src] res tail = do
        let dst ← Asmgen.ireg_of res
        let sr ← Asmgen.ireg_of src
        Asmgen.mk_intconv mk dst sr tail)
    (hevalEq : ∀ (ge : Asm.genv) sp value m,
      Op.eval_operation ge sp op [value] m = some (sem value))
    (hexec : ∀ c rd sr regs m,
      Asm.exec_instr ge c (mk rd sr) regs m =
        .Next (Asm.nextinstr (Asm.Regset.set (.IR rd) (sem (regs (.IR sr))) regs)) m) :
    OpCorrect ge fn op := by
  intro args res tail code rs mem value htrans heval
  cases args with
  | nil => cases hop <;> subst op <;> simp [Op.eval_operation, evalOpUnary] at heval
  | cons src rest =>
    cases rest with
    | cons extra rest =>
        cases hop <;> subst op <;> simp [Op.eval_operation, evalOpUnary] at heval
    | nil =>
      simp only [List.map] at heval
      rw [hevalEq] at heval
      cases heval
      rw [htransEq] at htrans
      obtain ⟨dst, hdst, hrest⟩ := bindOk htrans
      obtain ⟨sr, hsrc, hmk⟩ := bindOk hrest
      obtain ⟨rs', hrun, hvalue, hsame⟩ := mk_intconv_correct ge fn mk sem _ _ _ _
        _ _ hmk hexec
      refine ⟨rs', hrun, ?_, ?_⟩
      · rw [ireg_of_eq _ _ hdst, ireg_of_eq _ _ hsrc]
        rw [hvalue]
        exact .lessdef_refl _
      · intro r hdata hne hnotin
        apply hsame r hdata
        · simpa [ireg_of_eq _ _ hdst] using hne
        · intro hr
          subst r
          cases hop with
          | inl hs =>
              subst op
              change (.IR .RAX) ≠ Asm.preg_of (.AX : Machregs.mreg) at hnotin
              exact hnotin rfl
          | inr hu =>
              subst op
              change (.IR .RAX) ≠ Asm.preg_of (.AX : Machregs.mreg) at hnotin
              exact hnotin rfl

private theorem cast8signedOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Ocast8signed := by
  apply cast8OpCorrect ge fn .Ocast8signed .Pmovsb_rr (Values.Val.sign_ext 8) (.inl rfl)
  · intro src res tail
    rfl
  · intro genv sp value mem
    rfl
  · intro c rd sr regs mem
    simp [Asm.exec_instr]

private theorem cast8unsignedOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Ocast8unsigned := by
  apply cast8OpCorrect ge fn .Ocast8unsigned .Pmovzb_rr (Values.Val.zero_ext 8) (.inr rfl)
  · intro src res tail
    rfl
  · intro genv sp value mem
    rfl
  · intro c rd sr regs mem
    simp [Asm.exec_instr]

private theorem mulHighOpCorrect (ge : Asm.genv) (fn : Asm.function)
    (op : Op.operation) (instr : Asm.ireg → Asm.instruction) (sem low : Values.val → Values.val → Values.val)
    (htransEq : ∀ a b res tail,
      Asmgen.transl_op op [a,b] res tail = do
        Asmgen.checkEq a .AX
        Asmgen.checkEq res .DX
        return instr (← Asmgen.ireg_of b) :: tail)
    (hevalEq : ∀ (ge : Asm.genv) sp a b m,
      Op.eval_operation ge sp op [a,b] m = some (sem a b))
    (hexec : ∀ sr regs m,
      Asm.exec_instr ge fn (instr sr) regs m = .Next
        (Asm.nextinstr_nf (Asm.Regset.set .RDX (sem (regs .RAX) (regs (.IR sr)))
          (Asm.Regset.set .RAX (low (regs .RAX) (regs (.IR sr))) regs))) m)
    (hdestroy : Machregs.destroyed_by_op op = [.AX, .DX])
    (hshape : ∀ {args res tail code}, Asmgen.transl_op op args res tail = .OK code →
      ∃ a b, args = [a, b]) : OpCorrect ge fn op := by
  intro args res tail code rs mem value htrans heval
  obtain ⟨a, b, rfl⟩ := hshape htrans
  simp only [List.map] at heval
  rw [hevalEq] at heval
  cases heval
  rw [htransEq] at htrans
  obtain ⟨_, ha, hrest⟩ := bindOk htrans
  have haeq := Asmgen.checkEq_ok ha
  obtain ⟨_, hr, hrest⟩ := bindOk hrest
  have hreq := Asmgen.checkEq_ok hr
  obtain ⟨sr, hsrc, hcode⟩ := bindOk hrest
  cases hcode
  subst a
  subst res
  have hpb := ireg_of_eq _ _ hsrc
  let rs' := Asm.nextinstr_nf (Asm.Regset.set .RDX
    (sem (rs .RAX) (rs (.IR sr)))
    (Asm.Regset.set .RAX (low (rs .RAX) (rs (.IR sr))) rs))
  refine ⟨rs', exec_straight_one (hexec sr rs mem) ?_, ?_, ?_⟩
  · simp [rs', Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]
  · dsimp [rs']
    change (Values.Val.lessdef (sem (rs .RAX) (rs (Asm.preg_of b)))) (Asm.nextinstr_nf _ .RDX)
    rw [nextinstr_nf_inv1 .RDX _ (by simp [Asm.data_preg]), Asm.Regset.getSetSame]
    rw [hpb]
    exact .lessdef_refl _
  · intro r hdata _ hnotin
    dsimp [rs']
    rw [nextinstr_nf_inv1 r _ hdata]
    rw [hdestroy] at hnotin
    have hrax : r ≠ .RAX :=
      (preg_notin_charact r _).mp hnotin .AX (by simp)
    have hrdx : r ≠ .RDX :=
      (preg_notin_charact r _).mp hnotin .DX (by simp)
    rw [Asm.Regset.getSetOther hrdx, Asm.Regset.getSetOther hrax]

private theorem mulhsOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omulhs := by
  apply mulHighOpCorrect ge fn .Omulhs .Pimull_r
    (Values.Val.mulhs) (Values.Val.mul)
  · intro a b res tail; rfl
  · intro genv sp a b mem; rfl
  · intro sr regs mem; rfl
  · rfl
  · intro args res tail code ht
    cases args with
    | nil => change Asmgen.error "transl_op" = .OK code at ht; contradiction
    | cons a rest => cases rest with
      | nil => change Asmgen.error "transl_op" = .OK code at ht; contradiction
      | cons b rest => cases rest with
        | nil => exact ⟨a, b, rfl⟩
        | cons c rest => change Asmgen.error "transl_op" = .OK code at ht; contradiction

private theorem mulhuOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omulhu := by
  apply mulHighOpCorrect ge fn .Omulhu .Pmull_r
    (Values.Val.mulhu) (Values.Val.mul)
  · intro a b res tail; rfl
  · intro genv sp a b mem; rfl
  · intro sr regs mem; rfl
  · rfl
  · intro args res tail code ht
    cases args with
    | nil => change Asmgen.error "transl_op" = .OK code at ht; contradiction
    | cons a rest => cases rest with
      | nil => change Asmgen.error "transl_op" = .OK code at ht; contradiction
      | cons b rest => cases rest with
        | nil => exact ⟨a, b, rfl⟩
        | cons c rest => change Asmgen.error "transl_op" = .OK code at ht; contradiction

private theorem mullhsOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omullhs := by
  apply mulHighOpCorrect ge fn .Omullhs .Pimulq_r
    (Values.Val.mullhs) (Values.Val.mull)
  · intro a b res tail; rfl
  · intro genv sp a b mem; rfl
  · intro sr regs mem; rfl
  · rfl
  · intro args res tail code ht
    cases args with
    | nil => change Asmgen.error "transl_op" = .OK code at ht; contradiction
    | cons a rest => cases rest with
      | nil => change Asmgen.error "transl_op" = .OK code at ht; contradiction
      | cons b rest => cases rest with
        | nil => exact ⟨a, b, rfl⟩
        | cons c rest => change Asmgen.error "transl_op" = .OK code at ht; contradiction

private theorem mullhuOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omullhu := by
  apply mulHighOpCorrect ge fn .Omullhu .Pmulq_r
    (Values.Val.mullhu) (Values.Val.mull)
  · intro a b res tail; rfl
  · intro genv sp a b mem; rfl
  · intro sr regs mem; rfl
  · rfl
  · intro args res tail code ht
    cases args with
    | nil => change Asmgen.error "transl_op" = .OK code at ht; contradiction
    | cons a rest => cases rest with
      | nil => change Asmgen.error "transl_op" = .OK code at ht; contradiction
      | cons b rest => cases rest with
        | nil => exact ⟨a, b, rfl⟩
        | cons c rest => change Asmgen.error "transl_op" = .OK code at ht; contradiction

/-- The `Oshrximm` contract, factored over the sole word-arithmetic identity
used by CompCert's smart-constructor proof. -/
private theorem shrxOpCorrectOf (ge : Asm.genv) (fn : Asm.function) (n : I32)
    (hmath : ∀ x : I32, Wrd.ltu n (Wrd.repr 32 31) = true →
      Wrd.shrx x n = Wrd.shr
        (if Wrd.lt x (0#32) then x + (Wrd.shl (1 : I32) n - 1) else x) n) :
    OpCorrect ge fn (.Oshrximm n) := by
  intro args res tail code rs mem value htrans heval
  cases args with
  | nil => simp [Op.eval_operation, evalOpUnaryPartial] at heval
  | cons src rest =>
    cases rest with
    | cons extra rest => simp [Op.eval_operation, evalOpUnaryPartial] at heval
    | nil =>
      change ((Asmgen.checkEq src .AX).bind fun _ =>
        (Asmgen.checkEq res .AX).bind fun _ => (Asmgen.mk_shrximm n tail).bind .OK) = .OK code at htrans
      obtain ⟨_, hsrc, hrest⟩ := bindOk htrans
      obtain ⟨_, hres, hrest⟩ := bindOk hrest
      obtain ⟨_, hmk, hcode⟩ := bindOk hrest
      cases hcode
      have hsrceq := Asmgen.checkEq_ok hsrc
      have hreseq := Asmgen.checkEq_ok hres
      subst src
      subst res
      simp only [List.map, Asm.preg_of] at heval
      have halgo : ∀ x : I32, rs .RAX = .Vint x →
          value = Values.Val.shr
            (if Wrd.lt x (0#32) then
              .Vint (x + (Wrd.shl (1 : I32) n - 1)) else .Vint x) (.Vint n) := by
        intro x hx
        rw [hx] at heval
        simp only [Op.eval_operation, evalOpUnaryPartial, Values.Val.shrx] at heval
        split at heval
        next hlt =>
          cases heval
          have hlt32 : Wrd.ltu n (Wrd.iwordsize 32) = true := by
            simp [Wrd.ltu, Wrd.unsigned, Wrd.repr, Wrd.iwordsize,
              Wrd.zwordsize] at hlt ⊢
            omega
          rw [show Int.shrx x n = Wrd.shrx x n from rfl, hmath x hlt]
          split <;> simp_all [Values.Val.shr]
        next hlt => contradiction
      obtain ⟨rs', hrun, hvalue, hsame⟩ :=
        mkShrximmCorrectOf ge fn n hmk heval halgo
      refine ⟨rs', hrun, ?_, ?_⟩
      · change (Values.Val.lessdef value) (rs' .RAX)
        rw [hvalue]
        exact .lessdef_refl _
      · intro r hdata hrax hnotin
        apply hsame r hdata hrax
        rw [show Machregs.destroyed_by_op (.Oshrximm n) = [.CX] by rfl] at hnotin
        exact (preg_notin_charact r _).mp hnotin .CX (by simp)

private theorem shrxOpCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Oshrximm n) :=
  shrxOpCorrectOf ge fn n (fun x hlt => Wrd.shrxShr32 x n hlt)

/-- The `Oshrxlimm` contract, factored over the word-level algorithm and the
neutrality fact used by the generated LEA instruction. -/
private theorem shrxlOpCorrectOf (ge : Asm.genv) (fn : Asm.function) (n : I32)
    (hmath : ∀ x : I64, Wrd.ltu n (Wrd.repr 32 63) = true →
      (.Vlong (Wrd.shrx x (Wrd.repr 64 (Wrd.unsigned n))) : Values.val) =
        if n == 0 then .Vlong x else
          Values.Val.shrl (Values.Val.addl (.Vlong x)
            (Values.Val.shrlu (Values.Val.shrl (.Vlong x) (.Vint (Wrd.repr 32 63)))
              (.Vint (Wrd.repr 32 64 - n)))) (.Vint n))
    (hzero : ∀ x : I64, Wrd.ltu n (Wrd.repr 32 63) = true →
      Values.Val.addl
        (Values.Val.shrlu (Values.Val.shrl (.Vlong x) (.Vint (Wrd.repr 32 63)))
          (.Vint (Wrd.repr 32 64 - n)))
        (.Vlong (Wrd.zero : I64)) =
      Values.Val.shrlu (Values.Val.shrl (.Vlong x) (.Vint (Wrd.repr 32 63)))
        (.Vint (Wrd.repr 32 64 - n))) :
    OpCorrect ge fn (.Oshrxlimm n) := by
  intro args res tail code rs mem value htrans heval
  cases args with
  | nil => simp [Op.eval_operation, evalOpUnaryPartial] at heval
  | cons src rest =>
    cases rest with
    | cons extra rest => simp [Op.eval_operation, evalOpUnaryPartial] at heval
    | nil =>
      change ((Asmgen.checkEq src .AX).bind fun _ =>
        (Asmgen.checkEq res .AX).bind fun _ => (Asmgen.mk_shrxlimm n tail).bind .OK) = .OK code at htrans
      obtain ⟨_, hsrc, hrest⟩ := bindOk htrans
      obtain ⟨_, hres, hrest⟩ := bindOk hrest
      obtain ⟨_, hmk, hcode⟩ := bindOk hrest
      cases hcode
      have hsrceq := Asmgen.checkEq_ok hsrc
      have hreseq := Asmgen.checkEq_ok hres
      subst src
      subst res
      simp only [List.map, Asm.preg_of] at heval
      have halgo : value = if n == 0 then rs .RAX else
          Values.Val.shrl (Values.Val.addl (rs .RAX)
            (Values.Val.shrlu (Values.Val.shrl (rs .RAX) (.Vint (Wrd.repr 32 63)))
              (.Vint (Wrd.repr 32 64 - n)))) (.Vint n) := by
        cases hx : rs .RAX with
        | Vlong x =>
          simp only [Op.eval_operation, evalOpUnaryPartial, Values.Val.shrxl, hx] at heval
          split at heval
          next hlt =>
            cases heval
            rw [int64_shrx'_eq]
            exact hmath x hlt
          next hlt => contradiction
        | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          simp [Op.eval_operation, evalOpUnaryPartial, Values.Val.shrxl, hx] at heval
      obtain ⟨rs', hrun, hvalue, hsame⟩ :=
        mkShrxlimmCorrectOf ge fn n hmk heval halgo hzero
      refine ⟨rs', hrun, ?_, ?_⟩
      · change (Values.Val.lessdef value) (rs' .RAX)
        rw [hvalue]
        exact .lessdef_refl _
      · intro r hdata hrax hnotin
        apply hsame r hdata hrax
        rw [show Machregs.destroyed_by_op (.Oshrxlimm n) = [.DX] by rfl] at hnotin
        exact (preg_notin_charact r _).mp hnotin .DX (by simp)

private theorem shrxlOpCorrect (ge : Asm.genv) (fn : Asm.function) (n : I32) :
    OpCorrect ge fn (.Oshrxlimm n) :=
  shrxlOpCorrectOf ge fn n (shrxl_algo n) (shrxl_zero n)

-- Lean: divisions and moduli.
private theorem divOpCorrect {w : Nat} (ge : Asm.genv) (fn : Asm.function)
    (op : Op.operation) (wrap : Wrd w → Values.val) (high : Values.val → Values.val)
    (pair : Wrd w → Wrd w → Wrd w → Option (Wrd w × Wrd w))
    (prep divi : Asm.instruction) (quotient : Bool)
    (htransEq : ∀ a b res tail,
      Asmgen.transl_op op [a,b] res tail = do
        Asmgen.checkEq a .AX; Asmgen.checkEq b .CX
        Asmgen.checkEq res (if quotient then .AX else .DX)
        pure ([prep, divi] ++ tail))
    (hshape : ∀ {args res tail code}, Asmgen.transl_op op args res tail = .OK code →
      ∃ a b, args = [a,b])
    (hwitness : ∀ {rs : Asm.regset} {mem value},
      Op.eval_operation ge (rs .RSP) op [rs .RAX, rs .RCX] mem = some value →
      ∃ hi lo d q r, rs .RAX = wrap lo ∧ rs .RCX = wrap d ∧
        high (wrap lo) = wrap hi ∧ pair hi lo d = some (q,r) ∧
        value = wrap (if quotient then q else r))
    (hprep : ∀ regs m, Asm.exec_instr ge fn prep regs m = .Next
      (Asm.nextinstr_nf (Asm.Regset.set .RDX (high (regs .RAX)) regs)) m)
    (hdiv : ∀ regs m hi lo d q r,
      regs .RDX = wrap hi → regs .RAX = wrap lo → regs .RCX = wrap d →
      pair hi lo d = some (q,r) →
      Asm.exec_instr ge fn divi regs m = .Next
        (Asm.nextinstr_nf (Asm.Regset.set .RDX (wrap r)
          (Asm.Regset.set .RAX (wrap q) regs))) m)
    (hdestroy : Machregs.destroyed_by_op op = [.AX,.DX]) : OpCorrect ge fn op := by
  intro args res tail code rs mem value htrans heval
  obtain ⟨a,b,rfl⟩ := hshape htrans
  rw [htransEq] at htrans
  obtain ⟨_,ha,hrest⟩ := bindOk htrans
  obtain ⟨_,hb,hrest⟩ := bindOk hrest
  obtain ⟨_,hr,hcode⟩ := bindOk hrest
  have haeq := Asmgen.checkEq_ok ha
  have hbeq := Asmgen.checkEq_ok hb
  have hreq := Asmgen.checkEq_ok hr
  cases hcode
  subst a; subst b; subst res
  simp only [List.map, Asm.preg_of] at heval
  obtain ⟨hi,lo,d,q,r,hax,hcx,hhigh,hpair,hvalue⟩ := hwitness heval
  let rs₁ := Asm.nextinstr_nf (Asm.Regset.set .RDX (high (rs .RAX)) rs)
  let rs₂ := Asm.nextinstr_nf (Asm.Regset.set .RDX (wrap r) (Asm.Regset.set .RAX (wrap q) rs₁))
  have hrs₁dx : rs₁ .RDX = wrap hi := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 .RDX _ (by simp [Asm.data_preg]), Asm.Regset.getSetSame, hax, hhigh]
  have hrs₁ax : rs₁ .RAX = wrap lo := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 .RAX _ (by simp [Asm.data_preg]), Asm.Regset.getSetOther (by simp), hax]
  have hrs₁cx : rs₁ .RCX = wrap d := by
    dsimp [rs₁]
    rw [nextinstr_nf_inv1 .RCX _ (by simp [Asm.data_preg]), Asm.Regset.getSetOther (by simp), hcx]
  refine ⟨rs₂, exec_straight_two _ _ _ _ _ _ _ (rs2:=rs₁) (m2:=mem) (hprep rs mem) (hdiv rs₁ mem hi lo d q r hrs₁dx hrs₁ax hrs₁cx hpair) ?_ ?_, ?_, ?_⟩
  · simp [rs₁, Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]
  · simp [rs₂, rs₁, Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]
  · rw [hvalue]
    dsimp [rs₂]
    cases quotient
    · simp only [Bool.false_eq_true, if_false, Asm.preg_of]
      rw [nextinstr_nf_inv1 .RDX _ (by simp [Asm.data_preg]), Asm.Regset.getSetSame]
      exact .lessdef_refl _
    · simp only [if_true, Asm.preg_of]
      rw [nextinstr_nf_inv1 .RAX _ (by simp [Asm.data_preg]),
        Asm.Regset.getSetOther (by simp), Asm.Regset.getSetSame]
      exact .lessdef_refl _
  · intro preg hdata hne hnotin
    dsimp [rs₂, rs₁]
    rw [nextinstr_nf_inv1 preg _ hdata]
    rw [hdestroy] at hnotin
    have hrax : preg ≠ .RAX := (preg_notin_charact preg _).mp hnotin .AX (by simp)
    have hrdx : preg ≠ .RDX := (preg_notin_charact preg _).mp hnotin .DX (by simp)
    rw [Asm.Regset.getSetOther hrdx, Asm.Regset.getSetOther hrax,
      nextinstr_nf_inv1 preg _ hdata, Asm.Regset.getSetOther hrdx]

private theorem divuShape {args res tail code}
    (h : Asmgen.transl_op .Odivu args res tail = .OK code) : ∃ a b, args = [a,b] := by
  cases args with
  | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
  | cons a rest => cases rest with
    | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
    | cons b rest => cases rest with
      | nil => exact ⟨a,b,rfl⟩
      | cons c rest => change Asmgen.error "transl_op" = .OK code at h; contradiction

private theorem divuOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Odivu := by
  apply divOpCorrect (w:=32) ge fn .Odivu Values.val.Vint (fun _ => .Vint 0)
    Wrd.divmodu2
    (.Pxorl_r .RDX) (.Pdivl .RCX) true
  · intro a b res tail; rfl
  · exact divuShape
  · intro rs mem value heval
    cases hax : rs .RAX <;> simp [Op.eval_operation, Values.Val.divu, hax] at heval
    case Vint x =>
      cases hcx : rs .RCX <;> simp [Op.eval_operation, Values.Val.divu, hax, hcx] at heval
      case Vint y =>
        by_cases hy : y = 0
        · subst y; simp [Op.eval_operation, Values.Val.divu, hax, hcx] at heval
        · rcases heval with ⟨_, rfl⟩
          exact ⟨0, x, y, Wrd.divu x y, Wrd.modu x y,
            rfl, rfl, rfl, Wrd.divmodu2_divu_modu x y hy, rfl⟩
  · intro regs mem; rfl
  · intro regs mem hi lo d q r hdx hax hcx hpair
    simp only [Asm.exec_instr]
    rw [hdx, hax, hcx]
    change (match Wrd.divmodu2 hi lo d with
      | some (q', r') => Asm.outcome.Next (Asm.nextinstr_nf
          (Asm.Regset.set .RDX (.Vint r') (Asm.Regset.set .RAX (.Vint q') regs))) mem
      | none => Asm.outcome.Stuck) = _
    rw [hpair]
  · rfl

private theorem moduShape {args res tail code}
    (h : Asmgen.transl_op .Omodu args res tail = .OK code) : ∃ a b, args = [a,b] := by
  cases args with
  | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
  | cons a rest => cases rest with
    | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
    | cons b rest => cases rest with
      | nil => exact ⟨a,b,rfl⟩
      | cons c rest => change Asmgen.error "transl_op" = .OK code at h; contradiction

private theorem moduOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omodu := by
  apply divOpCorrect (w:=32) ge fn .Omodu Values.val.Vint (fun _ => .Vint 0)
    Wrd.divmodu2
    (.Pxorl_r .RDX) (.Pdivl .RCX) false
  · intro a b res tail; rfl
  · exact moduShape
  · intro rs mem value heval
    cases hax : rs .RAX <;> simp [Op.eval_operation, Values.Val.modu, hax] at heval
    case Vint x =>
      cases hcx : rs .RCX <;> simp [Op.eval_operation, Values.Val.modu, hax, hcx] at heval
      case Vint y =>
        by_cases hy : y = 0
        · subst y; simp [Op.eval_operation, Values.Val.modu, hax, hcx] at heval
        · rcases heval with ⟨_, rfl⟩
          exact ⟨0, x, y, Wrd.divu x y, Wrd.modu x y,
            rfl, rfl, rfl, Wrd.divmodu2_divu_modu x y hy, rfl⟩
  · intro regs mem; rfl
  · intro regs mem hi lo d q r hdx hax hcx hpair
    simp only [Asm.exec_instr]
    rw [hdx, hax, hcx]
    change (match Wrd.divmodu2 hi lo d with
      | some (q', r') => Asm.outcome.Next (Asm.nextinstr_nf
          (Asm.Regset.set .RDX (.Vint r') (Asm.Regset.set .RAX (.Vint q') regs))) mem
      | none => Asm.outcome.Stuck) = _
    rw [hpair]
  · rfl

private theorem divluShape {args res tail code}
    (h : Asmgen.transl_op .Odivlu args res tail = .OK code) : ∃ a b, args = [a,b] := by
  cases args with
  | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
  | cons a rest => cases rest with
    | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
    | cons b rest => cases rest with
      | nil => exact ⟨a,b,rfl⟩
      | cons c rest => change Asmgen.error "transl_op" = .OK code at h; contradiction

private theorem divluOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Odivlu := by
  apply divOpCorrect (w:=64) ge fn .Odivlu Values.val.Vlong (fun _ => .Vlong 0)
    Wrd.divmodu2
    (.Pxorq_r .RDX) (.Pdivq .RCX) true
  · intro a b res tail; rfl
  · exact divluShape
  · intro rs mem value heval
    cases hax : rs .RAX <;> simp [Op.eval_operation, Values.Val.divlu, hax] at heval
    case Vlong x =>
      cases hcx : rs .RCX <;> simp [Op.eval_operation, Values.Val.divlu, hax, hcx] at heval
      case Vlong y =>
        by_cases hy : y = 0
        · subst y; simp [Op.eval_operation, Values.Val.divlu, hax, hcx] at heval
        · rcases heval with ⟨_, rfl⟩
          exact ⟨0, x, y, Wrd.divu x y, Wrd.modu x y,
            rfl, rfl, rfl, Wrd.divmodu2_divu_modu x y hy, rfl⟩
  · intro regs mem; rfl
  · intro regs mem hi lo d q r hdx hax hcx hpair
    simp only [Asm.exec_instr]
    rw [hdx, hax, hcx]
    change (match Wrd.divmodu2 hi lo d with
      | some (q', r') => Asm.outcome.Next (Asm.nextinstr_nf
          (Asm.Regset.set .RDX (.Vlong r') (Asm.Regset.set .RAX (.Vlong q') regs))) mem
      | none => Asm.outcome.Stuck) = _
    rw [hpair]
  · rfl

private theorem modluShape {args res tail code}
    (h : Asmgen.transl_op .Omodlu args res tail = .OK code) : ∃ a b, args = [a,b] := by
  cases args with
  | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
  | cons a rest => cases rest with
    | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
    | cons b rest => cases rest with
      | nil => exact ⟨a,b,rfl⟩
      | cons c rest => change Asmgen.error "transl_op" = .OK code at h; contradiction

private theorem modluOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omodlu := by
  apply divOpCorrect (w:=64) ge fn .Omodlu Values.val.Vlong (fun _ => .Vlong 0)
    Wrd.divmodu2
    (.Pxorq_r .RDX) (.Pdivq .RCX) false
  · intro a b res tail; rfl
  · exact modluShape
  · intro rs mem value heval
    cases hax : rs .RAX <;> simp [Op.eval_operation, Values.Val.modlu, hax] at heval
    case Vlong x =>
      cases hcx : rs .RCX <;> simp [Op.eval_operation, Values.Val.modlu, hax, hcx] at heval
      case Vlong y =>
        by_cases hy : y = 0
        · subst y; simp [Op.eval_operation, Values.Val.modlu, hax, hcx] at heval
        · rcases heval with ⟨_, rfl⟩
          exact ⟨0, x, y, Wrd.divu x y, Wrd.modu x y,
            rfl, rfl, rfl, Wrd.divmodu2_divu_modu x y hy, rfl⟩
  · intro regs mem; rfl
  · intro regs mem hi lo d q r hdx hax hcx hpair
    simp only [Asm.exec_instr]
    rw [hdx, hax, hcx]
    change (match Wrd.divmodu2 hi lo d with
      | some (q', r') => Asm.outcome.Next (Asm.nextinstr_nf
          (Asm.Regset.set .RDX (.Vlong r') (Asm.Regset.set .RAX (.Vlong q') regs))) mem
      | none => Asm.outcome.Stuck) = _
    rw [hpair]
  · rfl

private theorem divsShape {args res tail code}
    (h : Asmgen.transl_op .Odiv args res tail = .OK code) : ∃ a b, args = [a,b] := by
  cases args with
  | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
  | cons a rest => cases rest with
    | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
    | cons b rest => cases rest with
      | nil => exact ⟨a,b,rfl⟩
      | cons c rest => change Asmgen.error "transl_op" = .OK code at h; contradiction

private theorem divsOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Odiv := by
  apply divOpCorrect (w:=32) ge fn .Odiv Values.val.Vint
    (fun v => Values.Val.shr v (.Vint (Wrd.repr 32 31)))
    Wrd.divmods2 .Pcltd (.Pidivl .RCX) true
  · intro a b res tail; rfl
  · exact divsShape
  · intro rs mem value heval
    cases hax : rs .RAX <;> simp [Op.eval_operation, Values.Val.divs, hax] at heval
    case Vint x =>
      cases hcx : rs .RCX <;> simp [Op.eval_operation, Values.Val.divs, hax, hcx] at heval
      case Vint y =>
        have hy : y ≠ 0 := by
          intro h; subst y; simp at heval
        have hover : ¬ (x = Wrd.repr 32 (Wrd.min_signed 32) ∧ y = Wrd.mone) := by
          intro h; rcases h with ⟨rfl,rfl⟩; simp at heval
        rcases heval with ⟨_, rfl⟩
        refine ⟨Wrd.shr x (Wrd.repr 32 31), x, y, Wrd.divs x y,
          Wrd.mods x y, rfl, rfl, ?_, divmods2Signed32 x y hy hover, rfl⟩
        have hlt : Wrd.ltu (Wrd.repr 32 31) (Wrd.iwordsize 32) = true := by
          decide
        simp [Values.Val.shr, hlt]
  · intro regs mem; rfl
  · intro regs mem hi lo d q r hdx hax hcx hpair
    simp only [Asm.exec_instr]
    rw [hdx, hax, hcx]
    change (match Wrd.divmods2 hi lo d with
      | some (q', r') => Asm.outcome.Next (Asm.nextinstr_nf
          (Asm.Regset.set .RDX (.Vint r') (Asm.Regset.set .RAX (.Vint q') regs))) mem
      | none => Asm.outcome.Stuck) = _
    rw [hpair]
  · rfl

private theorem modsShape {args res tail code}
    (h : Asmgen.transl_op .Omod args res tail = .OK code) : ∃ a b, args = [a,b] := by
  cases args with
  | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
  | cons a rest => cases rest with
    | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
    | cons b rest => cases rest with
      | nil => exact ⟨a,b,rfl⟩
      | cons c rest => change Asmgen.error "transl_op" = .OK code at h; contradiction

private theorem modsOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omod := by
  apply divOpCorrect (w:=32) ge fn .Omod Values.val.Vint
    (fun v => Values.Val.shr v (.Vint (Wrd.repr 32 31)))
    Wrd.divmods2 .Pcltd (.Pidivl .RCX) false
  · intro a b res tail; rfl
  · exact modsShape
  · intro rs mem value heval
    cases hax : rs .RAX <;> simp [Op.eval_operation, Values.Val.mods, hax] at heval
    case Vint x =>
      cases hcx : rs .RCX <;> simp [Op.eval_operation, Values.Val.mods, hax, hcx] at heval
      case Vint y =>
        have hy : y ≠ 0 := by intro h; subst y; simp at heval
        have hover : ¬ (x = Wrd.repr 32 (Wrd.min_signed 32) ∧ y = Wrd.mone) := by
          intro h; rcases h with ⟨rfl,rfl⟩; simp at heval
        rcases heval with ⟨_, rfl⟩
        refine ⟨Wrd.shr x (Wrd.repr 32 31), x, y, Wrd.divs x y,
          Wrd.mods x y, rfl, rfl, ?_, divmods2Signed32 x y hy hover, rfl⟩
        have hlt : Wrd.ltu (Wrd.repr 32 31) (Wrd.iwordsize 32) = true := by decide
        simp [Values.Val.shr, hlt]
  · intro regs mem; rfl
  · intro regs mem hi lo d q r hdx hax hcx hpair
    simp only [Asm.exec_instr]
    rw [hdx, hax, hcx]
    change (match Wrd.divmods2 hi lo d with
      | some (q', r') => Asm.outcome.Next (Asm.nextinstr_nf
          (Asm.Regset.set .RDX (.Vint r') (Asm.Regset.set .RAX (.Vint q') regs))) mem
      | none => Asm.outcome.Stuck) = _
    rw [hpair]
  · rfl

private theorem divlsSome {v₁ v₂ value : Values.val}
    (h : Values.Val.divls v₁ v₂ = some value) :
    ∃ x y : I64, v₁ = .Vlong x ∧ v₂ = .Vlong y ∧ y ≠ 0 ∧
      ¬ (x = Wrd.repr 64 (Wrd.min_signed 64) ∧ y = Wrd.mone) ∧
      value = .Vlong (Wrd.divs x y) := by
  cases v₁ <;> cases v₂ <;> simp [Values.Val.divls] at h
  rename_i x y
  rcases h with ⟨hvalid, rfl⟩
  exact ⟨x, y, rfl, rfl, by simpa using hvalid.1,
    (fun h => hvalid.2 h.1 h.2), rfl⟩

private theorem modlsSome {v₁ v₂ value : Values.val}
    (h : Values.Val.modls v₁ v₂ = some value) :
    ∃ x y : I64, v₁ = .Vlong x ∧ v₂ = .Vlong y ∧ y ≠ 0 ∧
      ¬ (x = Wrd.repr 64 (Wrd.min_signed 64) ∧ y = Wrd.mone) ∧
      value = .Vlong (Wrd.mods x y) := by
  cases v₁ <;> cases v₂ <;> simp [Values.Val.modls] at h
  rename_i x y
  rcases h with ⟨hvalid, rfl⟩
  exact ⟨x, y, rfl, rfl, by simpa using hvalid.1,
    (fun h => hvalid.2 h.1 h.2), rfl⟩

private theorem divlsWitness (ge : Asm.genv) {rs : Asm.regset} {mem value}
    (heval : Op.eval_operation ge (rs .RSP) .Odivl [rs .RAX, rs .RCX] mem =
      some value) :
    ∃ hi lo d q r : I64, rs .RAX = .Vlong lo ∧ rs .RCX = .Vlong d ∧
      Values.Val.shrl (.Vlong lo) (.Vint (Wrd.repr 32 63)) = .Vlong hi ∧
      Wrd.divmods2 hi lo d = some (q, r) ∧ value = .Vlong q := by
  change Values.Val.divls (rs .RAX) (rs .RCX) = some value at heval
  rcases divlsSome heval with ⟨x, y, hax, hcx, hy, hover, rfl⟩
  exact ⟨Wrd.shr x (Wrd.repr 64 63), x, y, Wrd.divs x y,
    Wrd.mods x y, hax, hcx, shrlSignBit x,
    divmods2Signed64 x y hy hover, rfl⟩

private theorem modlsWitness (ge : Asm.genv) {rs : Asm.regset} {mem value}
    (heval : Op.eval_operation ge (rs .RSP) .Omodl [rs .RAX, rs .RCX] mem =
      some value) :
    ∃ hi lo d q r : I64, rs .RAX = .Vlong lo ∧ rs .RCX = .Vlong d ∧
      Values.Val.shrl (.Vlong lo) (.Vint (Wrd.repr 32 63)) = .Vlong hi ∧
      Wrd.divmods2 hi lo d = some (q, r) ∧ value = .Vlong r := by
  change Values.Val.modls (rs .RAX) (rs .RCX) = some value at heval
  rcases modlsSome heval with ⟨x, y, hax, hcx, hy, hover, rfl⟩
  exact ⟨Wrd.shr x (Wrd.repr 64 63), x, y, Wrd.divs x y,
    Wrd.mods x y, hax, hcx, shrlSignBit x,
    divmods2Signed64 x y hy hover, rfl⟩

private theorem divlsShape {args res tail code}
    (h : Asmgen.transl_op .Odivl args res tail = .OK code) : ∃ a b, args = [a,b] := by
  cases args with
  | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
  | cons a rest => cases rest with
    | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
    | cons b rest => cases rest with
      | nil => exact ⟨a,b,rfl⟩
      | cons c rest => change Asmgen.error "transl_op" = .OK code at h; contradiction

private theorem divlsOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Odivl := by
  apply divOpCorrect (w:=64) ge fn .Odivl Values.val.Vlong
    (fun v => Values.Val.shrl v (.Vint (Wrd.repr 32 63)))
    Wrd.divmods2 .Pcqto (.Pidivq .RCX) true
  · intro a b res tail; rfl
  · exact divlsShape
  · exact divlsWitness ge
  · intro regs mem; rfl
  · intro regs mem hi lo d q r hdx hax hcx hpair
    simp only [Asm.exec_instr]
    rw [hdx, hax, hcx]
    change (match Wrd.divmods2 hi lo d with
      | some (q', r') => Asm.outcome.Next (Asm.nextinstr_nf
          (Asm.Regset.set .RDX (.Vlong r') (Asm.Regset.set .RAX (.Vlong q') regs))) mem
      | none => Asm.outcome.Stuck) = _
    rw [hpair]
  · rfl

private theorem modlsShape {args res tail code}
    (h : Asmgen.transl_op .Omodl args res tail = .OK code) : ∃ a b, args = [a,b] := by
  cases args with
  | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
  | cons a rest => cases rest with
    | nil => change Asmgen.error "transl_op" = .OK code at h; contradiction
    | cons b rest => cases rest with
      | nil => exact ⟨a,b,rfl⟩
      | cons c rest => change Asmgen.error "transl_op" = .OK code at h; contradiction

private theorem modlsOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    OpCorrect ge fn .Omodl := by
  apply divOpCorrect (w:=64) ge fn .Omodl Values.val.Vlong
    (fun v => Values.Val.shrl v (.Vint (Wrd.repr 32 63)))
    Wrd.divmods2 .Pcqto (.Pidivq .RCX) false
  · intro a b res tail; rfl
  · exact modlsShape
  · exact modlsWitness ge
  · intro regs mem; rfl
  · intro regs mem hi lo d q r hdx hax hcx hpair
    simp only [Asm.exec_instr]
    rw [hdx, hax, hcx]
    change (match Wrd.divmods2 hi lo d with
      | some (q', r') => Asm.outcome.Next (Asm.nextinstr_nf
          (Asm.Regset.set .RDX (.Vlong r') (Asm.Regset.set .RAX (.Vlong q') regs))) mem
      | none => Asm.outcome.Stuck) = _
    rw [hpair]
  · rfl

section OPCOND

attribute [local simp] zero32NeOne32 one32NeZero32 eqZero32NeOne32 eqOne32NeZero32
  flagOfSomeBoolOne flagOfSomeBoolZero eval_testcond_nextinstr eval_testcond_set_ireg
  nextinstrIreg nextinstrNfIreg optionBoolAndComm optionBoolOrComm eval_extcond_base

private theorem bindOkCondition {A B : Type} {x : Errors.res A} {f : A → Errors.res B} {b : B}
    (h : x.bind f = .OK b) : ∃ a, x = .OK a ∧ f a = .OK b := by
  cases x with
  | Error msg => contradiction
  | OK a => exact ⟨a, rfl, h⟩

private theorem translOpSelEq (cond : Op.condition) (ty : AST.typ)
    (a b : Machregs.mreg) (rest : List Machregs.mreg) (result : Machregs.mreg) (tail : Asm.code) :
    Asmgen.transl_op (.Osel cond ty) (a :: b :: rest) result tail =
      (Asmgen.checkEq a result).bind fun _ =>
      (Asmgen.ireg_of result).bind fun rd =>
      (Asmgen.ireg_of b).bind fun rs =>
      (Asmgen.transl_sel cond rest rd rs tail).bind .OK := rfl

private def TranslCondCorrectHyp (ge : Asm.genv) (fn : Asm.function) : Prop :=
  ∀ cond args tail code regs mem,
    Asmgen.transl_cond cond args tail = .OK code →
    ∃ regs', exec_straight ge fn code regs mem tail regs' mem ∧
      (match Op.eval_condition cond (args.map fun r => regs (Asm.preg_of r)) mem with
       | none => True
       | some b => eval_extcond (Asmgen.testcond_for_condition cond) regs' = some b ∧
         eval_extcond (Asmgen.testcond_for_condition (Op.negate_condition cond)) regs' = some (!b)) ∧
      ∀ r, Asm.data_preg r = true → regs' r = regs r

private def SetccCorrectHyp (ge : Asm.genv) (fn : Asm.function) : Prop :=
  ∀ cond rd tail regs mem, ∃ regs',
    exec_straight ge fn (Asmgen.mk_setcc cond rd tail) regs mem tail regs' mem ∧
    regs' (.IR rd) = Values.Val.of_optbool (eval_extcond cond regs) ∧
    ∀ r, Asm.data_preg r = true →
      r ≠ .IR .RAX ∧ r ≠ .IR .RCX → r ≠ .IR rd → regs' r = regs r

private def TranslSelCorrectHyp (ge : Asm.genv) (fn : Asm.function) : Prop :=
  ∀ ty cond args rd r2 tail code regs mem,
    Asmgen.transl_sel cond args rd r2 tail = .OK code →
    ∃ regs',
      exec_straight ge fn code regs mem tail regs' mem ∧
      Values.Val.lessdef
        (Values.Val.select
          (Op.eval_condition cond (args.map fun r => regs (Asm.preg_of r)) mem)
          (regs (.IR rd)) (regs (.IR r2)) ty)
        (regs' (.IR rd)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ .IR rd → regs' r = regs r

private theorem cmpOpCorrectOf (ge : Asm.genv) (fn : Asm.function)
    (hc : TranslCondCorrectHyp ge fn) (hs : SetccCorrectHyp ge fn)
    (cond : Op.condition) : OpCorrect ge fn (.Ocmp cond) := by
  intro args res tail code regs mem value htrans heval
  change ((Asmgen.ireg_of res).bind fun rd =>
    (Asmgen.transl_cond cond args (Asmgen.mk_setcc (Asmgen.testcond_for_condition cond) rd tail)).bind .OK) =
      .OK code at htrans
  obtain ⟨rd, hrd, hrest⟩ := bindOkCondition htrans
  obtain ⟨condCode, hcondCode, hcode⟩ := bindOkCondition hrest
  cases hcode
  have hrdEq := ireg_of_eq _ _ hrd
  obtain ⟨regs₁, hrun₁, hcond, hsame₁⟩ := hc cond args _ _ regs mem hcondCode
  obtain ⟨regs₂, hrun₂, hresult, hsame₂⟩ :=
    hs (Asmgen.testcond_for_condition cond) rd tail regs₁ mem
  refine ⟨regs₂, exec_straight_trans _ _ _ _ _ _ _ _ _ hrun₁ hrun₂, ?_, ?_⟩
  · cases he : Op.eval_condition cond (args.map fun r => regs (Asm.preg_of r)) mem with
    | none =>
      simp [Op.eval_operation, he, Values.Val.of_optbool] at heval
      subst value
      exact .lessdef_undef _
    | some b =>
      simp [Op.eval_operation, he] at heval
      subst value
      simp only [he] at hcond
      rw [hrdEq, hresult, hcond.1, of_optbool_some]
      exact .lessdef_refl _
  · intro r hdata hresultReg hnotin
    rw [hrdEq] at hresultReg
    rw [show Machregs.destroyed_by_op (.Ocmp cond) = [.AX, .CX] by rfl] at hnotin
    have hrax : r ≠ .RAX := (preg_notin_charact r _).mp hnotin .AX (by simp)
    have hrcx : r ≠ .RCX := (preg_notin_charact r _).mp hnotin .CX (by simp)
    rw [hsame₂ r hdata ⟨hrax, hrcx⟩ (by simpa [hrdEq] using hresultReg)]
    exact hsame₁ r hdata

private theorem selOpCorrectOf (ge : Asm.genv) (fn : Asm.function)
    (hs : TranslSelCorrectHyp ge fn) (cond : Op.condition) (ty : AST.typ) :
    OpCorrect ge fn (.Osel cond ty) := by
  intro args res tail code regs mem value htrans heval
  cases args with
  | nil =>
    change none = some value at heval
    contradiction
  | cons a₁ args =>
    cases args with
    | nil =>
      change none = some value at heval
      contradiction
    | cons a₂ rest =>
      rw [translOpSelEq] at htrans
      obtain ⟨_, heq, hrest⟩ := bindOkCondition htrans
      have ha₁ : a₁ = res := Asmgen.checkEq_ok heq
      subst a₁
      obtain ⟨rd, hrd, hrest⟩ := bindOkCondition hrest
      obtain ⟨r₂, hr₂, hsel⟩ := bindOkCondition hrest
      have hrdEq := ireg_of_eq _ _ hrd
      have hr₂Eq := ireg_of_eq _ _ hr₂
      have hsel' : Asmgen.transl_sel cond rest rd r₂ tail = .OK code := by
        cases hx : Asmgen.transl_sel cond rest rd r₂ tail with
        | Error msg => rw [hx] at hsel; contradiction
        | OK inner =>
          rw [hx] at hsel
          simp only [Errors.bind] at hsel
          cases hsel
          rfl
      obtain ⟨regs', hrun, hvalue, hsame⟩ :=
        hs ty cond rest rd r₂ tail code regs mem hsel'
      refine ⟨regs', hrun, ?_, ?_⟩
      · change some (match Op.eval_condition cond
            (rest.map fun r => regs (Asm.preg_of r)) mem with
          | some b => Values.Val.normalize (if b then regs (Asm.preg_of res)
              else regs (Asm.preg_of a₂)) ty
          | none => .Vundef) = some value at heval
        have hvalueEq := Option.some.inj heval
        rw [← hvalueEq]
        unfold Values.Val.select at hvalue
        rw [← hrdEq, ← hr₂Eq] at hvalue
        exact hvalue
      · intro r hdata hresult _
        apply hsame r hdata
        intro h
        apply hresult
        exact h.trans hrdEq.symm

private theorem cmpOpCorrect (ge : Asm.genv) (fn : Asm.function)
    (cond : Op.condition) : OpCorrect ge fn (.Ocmp cond) :=
  cmpOpCorrectOf ge fn
    (by
      intro c args tail code regs mem htrans
      exact translCondCorrect (ge := ge) (fn := fn) htrans)
    (by
      intro c rd tail regs mem
      exact mk_setcc_correct ge fn c rd tail regs mem)
    cond

private theorem selOpCorrect (ge : Asm.genv) (fn : Asm.function)
    (cond : Op.condition) (ty : AST.typ) : OpCorrect ge fn (.Osel cond ty) :=
  selOpCorrectOf ge fn
    (by
      intro selectTy c args rd r₂ tail code regs mem htrans
      exact translSelCorrect ge fn selectTy c args rd r₂ tail code regs mem htrans)
    cond ty

end OPCOND

-- Lean: the dispatch over the operations.
private theorem translOpCorrectWith (ge : Asm.genv) (fn : Asm.function)
    (hmulhs : OpCorrect ge fn .Omulhs)
    (hmulhu : OpCorrect ge fn .Omulhu)
    (hdiv : OpCorrect ge fn .Odiv)
    (hdivu : OpCorrect ge fn .Odivu)
    (hmod : OpCorrect ge fn .Omod)
    (hmodu : OpCorrect ge fn .Omodu)
    (hshrx : ∀ n, OpCorrect ge fn (.Oshrximm n))
    (hmullhs : OpCorrect ge fn .Omullhs)
    (hmullhu : OpCorrect ge fn .Omullhu)
    (hdivl : OpCorrect ge fn .Odivl)
    (hdivlu : OpCorrect ge fn .Odivlu)
    (hmodl : OpCorrect ge fn .Omodl)
    (hmodlu : OpCorrect ge fn .Omodlu)
    (hshrxl : ∀ n, OpCorrect ge fn (.Oshrxlimm n))
    (hcmp : ∀ cond, OpCorrect ge fn (.Ocmp cond))
    (hsel : ∀ cond ty, OpCorrect ge fn (.Osel cond ty)) :
    ∀ op, OpCorrect ge fn op := by
  intro op
  cases op with
  | Omove => exact moveOpCorrect ge fn
  | Ointconst n => exact translOpIntconstCorrect ge fn n
  | Olongconst n => exact translOpLongconstCorrect ge fn n
  | Ofloatconst n => exact translOpFloatconstCorrect ge fn n
  | Osingleconst n => exact translOpSingleconstCorrect ge fn n
  | Oindirectsymbol id => exact translOpIndirectSymbolCorrect ge fn id
  | Ocast8signed => exact cast8signedOpCorrect ge fn
  | Ocast8unsigned => exact cast8unsignedOpCorrect ge fn
  | Ocast16signed => exact translOpCast16signedCorrect ge fn
  | Ocast16unsigned => exact translOpCast16unsignedCorrect ge fn
  | Oneg => exact translOpNegCorrect ge fn
  | Osub => exact translOpSubCorrect ge fn
  | Omul => exact translOpMulCorrect ge fn
  | Omulimm n => exact translOpMulimmCorrect ge fn n
  | Omulhs => exact hmulhs
  | Omulhu => exact hmulhu
  | Odiv => exact hdiv
  | Odivu => exact hdivu
  | Omod => exact hmod
  | Omodu => exact hmodu
  | Oand => exact translOpAndCorrect ge fn
  | Oandimm n => exact translOpAndimmCorrect ge fn n
  | Oor => exact translOpOrCorrect ge fn
  | Oorimm n => exact translOpOrimmCorrect ge fn n
  | Oxor => exact translOpXorCorrect ge fn
  | Oxorimm n => exact translOpXorimmCorrect ge fn n
  | Onot => exact translOpNotCorrect ge fn
  | Oshl => exact translOpShlCorrect ge fn
  | Oshlimm n => exact translOpShlimmCorrect ge fn n
  | Oshr => exact translOpShrCorrect ge fn
  | Oshrimm n => exact translOpShrimmCorrect ge fn n
  | Oshrximm n => exact hshrx n
  | Oshru => exact translOpShruCorrect ge fn
  | Oshruimm n => exact translOpShruimmCorrect ge fn n
  | Ororimm n => exact translOpRorimmCorrect ge fn n
  | Oshldimm n => exact translOpShldimmCorrect ge fn n
  | Olea addr => exact leaOpCorrect ge fn addr
  | Omakelong => exact translOpMakelongCorrect ge fn
  | Olowlong => exact translOpLowlongCorrect ge fn
  | Ohighlong => exact translOpHighlongCorrect ge fn
  | Ocast32signed => exact translOpCast32signedCorrect ge fn
  | Ocast32unsigned => exact translOpCast32unsignedCorrect ge fn
  | Onegl => exact translOpNeglCorrect ge fn
  | Oaddlimm n => exact translOpAddlimmCorrect ge fn n
  | Osubl => exact translOpSublCorrect ge fn
  | Omull => exact translOpMullCorrect ge fn
  | Omullimm n => exact translOpMullimmCorrect ge fn n
  | Omullhs => exact hmullhs
  | Omullhu => exact hmullhu
  | Odivl => exact hdivl
  | Odivlu => exact hdivlu
  | Omodl => exact hmodl
  | Omodlu => exact hmodlu
  | Oandl => exact translOpAndlCorrect ge fn
  | Oandlimm n => exact translOpAndlimmCorrect ge fn n
  | Oorl => exact translOpOrlCorrect ge fn
  | Oorlimm n => exact translOpOrlimmCorrect ge fn n
  | Oxorl => exact translOpXorlCorrect ge fn
  | Oxorlimm n => exact translOpXorlimmCorrect ge fn n
  | Onotl => exact translOpNotlCorrect ge fn
  | Oshll => exact translOpShllCorrect ge fn
  | Oshllimm n => exact translOpShllimmCorrect ge fn n
  | Oshrl => exact translOpShrlCorrect ge fn
  | Oshrlimm n => exact translOpShrlimmCorrect ge fn n
  | Oshrxlimm n => exact hshrxl n
  | Oshrlu => exact translOpShrluCorrect ge fn
  | Oshrluimm n => exact translOpShrluimmCorrect ge fn n
  | Ororlimm n => exact translOpRorlimmCorrect ge fn n
  | Oleal addr => exact lealOpCorrect ge fn addr
  | Onegf => exact translOpNegfCorrect ge fn
  | Oabsf => exact translOpAbsfCorrect ge fn
  | Oaddf => exact translOpAddfCorrect ge fn
  | Osubf => exact translOpSubfCorrect ge fn
  | Omulf => exact translOpMulfCorrect ge fn
  | Odivf => exact translOpDivfCorrect ge fn
  | Omaxf => exact translOpMaxfCorrect ge fn
  | Ominf => exact translOpMinfCorrect ge fn
  | Onegfs => exact translOpNegfsCorrect ge fn
  | Oabsfs => exact translOpAbsfsCorrect ge fn
  | Oaddfs => exact translOpAddfsCorrect ge fn
  | Osubfs => exact translOpSubfsCorrect ge fn
  | Omulfs => exact translOpMulfsCorrect ge fn
  | Odivfs => exact translOpDivfsCorrect ge fn
  | Osingleoffloat => exact translOpSingleOfFloatCorrect ge fn
  | Ofloatofsingle => exact translOpFloatOfSingleCorrect ge fn
  | Ointoffloat => exact translOpIntOfFloatCorrect ge fn
  | Ofloatofint => exact translOpFloatOfIntCorrect ge fn
  | Ointofsingle => exact translOpIntOfSingleCorrect ge fn
  | Osingleofint => exact translOpSingleOfIntCorrect ge fn
  | Olongoffloat => exact translOpLongOfFloatCorrect ge fn
  | Ofloatoflong => exact translOpFloatOfLongCorrect ge fn
  | Olongofsingle => exact translOpLongOfSingleCorrect ge fn
  | Osingleoflong => exact translOpSingleOfLongCorrect ge fn
  | Ocmp cond => exact hcmp cond
  | Osel cond ty => exact hsel cond ty

/-- The exhaustive operation dispatcher after discharging all multiplication
and division families.  Only the two specialized shift-right constructors and
condition materialization remain abstract here; their proofs live with the
condition-code machinery. -/
private theorem translOpCorrectOf (ge : Asm.genv) (fn : Asm.function)
    (hcmp : ∀ cond, OpCorrect ge fn (.Ocmp cond))
    (hsel : ∀ cond ty, OpCorrect ge fn (.Osel cond ty)) :
    ∀ op, OpCorrect ge fn op := by
  exact translOpCorrectWith ge fn
    (mulhsOpCorrect ge fn) (mulhuOpCorrect ge fn)
    (divsOpCorrect ge fn) (divuOpCorrect ge fn)
    (modsOpCorrect ge fn) (moduOpCorrect ge fn) (shrxOpCorrect ge fn)
    (mullhsOpCorrect ge fn) (mullhuOpCorrect ge fn)
    (divlsOpCorrect ge fn) (divluOpCorrect ge fn)
    (modlsOpCorrect ge fn) (modluOpCorrect ge fn) (shrxlOpCorrect ge fn) hcmp hsel

/-- Correctness of the complete x86 operation translator. -/
private theorem translOpCorrect (ge : Asm.genv) (fn : Asm.function) :
    ∀ op, OpCorrect ge fn op :=
  translOpCorrectOf ge fn (cmpOpCorrect ge fn) (selOpCorrect ge fn)

theorem transl_op_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (op : Op.operation) (args : List Machregs.mreg) (res : Machregs.mreg) (k c : Asm.code) (rs : Asm.regset) (m : Mem.mem) (v : Values.val),
    Asmgen.transl_op op args res k = .OK c →
    Op.eval_operation ge (rs .RSP) op (List.map rs (List.map Asm.preg_of args)) m = some v →
    ∃ rs', exec_straight ge fn c rs m k rs' m ∧ Values.Val.lessdef v (rs' (Asm.preg_of res)) ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of res → preg_notin r (Machregs.destroyed_by_op op) →
        rs' r = rs r := by
  intro op args res k c rs m v h hv
  rw [List.map_map] at hv
  exact translOpCorrect ge fn op h hv

/-! Translation of memory loads. -/

-- Lean: one load instruction (as Rocq's `Simplifs`) and the load case analysis.
private theorem execLoadOne (ge : Asm.genv) (fn : Asm.function)
    {instr : Asm.instruction} {dst : Asm.preg} {tail : Asm.code} {rs : Asm.regset}
    {mem : Mem.mem} {value : Values.val}
    (hexec : Asm.exec_instr ge fn instr rs mem =
      .Next (Asm.nextinstr_nf (Asm.Regset.set dst value rs)) mem)
    (hdataDst : Asm.data_preg dst = true) :
    ∃ rs', exec_straight ge fn (instr :: tail) rs mem tail rs' mem ∧
      rs' dst = value ∧
      ∀ r, Asm.data_preg r = true → r ≠ dst → rs' r = rs r := by
  let rs' := Asm.nextinstr_nf (Asm.Regset.set dst value rs)
  refine ⟨rs', exec_straight_one hexec ?_, ?_, ?_⟩
  · have hpc : Asm.preg.PC ≠ dst := by
      intro heq
      subst dst
      simp [Asm.data_preg] at hdataDst
    simp [rs', Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set, hpc]
  · dsimp [rs']
    rw [nextinstr_nf_inv1 dst _ hdataDst]
    exact Asm.Regset.getSetSame _ _ _
  · intro r hdata hne
    dsimp [rs']
    rw [nextinstr_nf_inv1 r _ hdata]
    exact Asm.Regset.getSetOther hne _ _

private theorem translLoadCorrectOf (ge : Asm.genv) (fn : Asm.function)
    (haddress : TranslAddressingCorrectHyp ge)
    {chunk : AST.memory_chunk} {addr : Op.addressing} {args : List Machregs.mreg} {dest : Machregs.mreg}
    {tail code : Asm.code} {rs : Asm.regset} {mem : Mem.mem} {address value : Values.val}
    (htrans : Asmgen.transl_load chunk addr args dest tail = .OK code)
    (heval : Op.eval_addressing ge (rs .RSP) addr
      (args.map fun r => rs (Asm.preg_of r)) = some address)
    (hload : Mem.loadv chunk mem address = some value) :
    ∃ rs', exec_straight ge fn code rs mem tail rs' mem ∧
      rs' (Asm.preg_of dest) = value ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of dest → rs' r = rs r := by
  unfold Asmgen.transl_load at htrans
  cases ham : Asmgen.transl_addressing addr args with
  | Error msg =>
      rw [ham] at htrans
      change Errors.res.Error msg = Errors.res.OK code at htrans
      contradiction
  | OK asmAddr =>
      rw [ham] at htrans
      have haddr := haddress ham heval
      have haddrEq : Asm.eval_addrmode ge asmAddr rs = address := by
        cases haddr with
        | lessdef_refl => rfl
        | lessdef_undef => simp [Mem.loadv] at hload
      cases chunk <;> dsimp only [Errors.bind] at htrans
      all_goals try {simp [Asmgen.error] at htrans}
      all_goals
        obtain ⟨translatedAddr, htranslatedAddr, hinner⟩ := resBindOk htrans
        cases htranslatedAddr
      all_goals try {simp [Asmgen.error] at hinner}
      all_goals
        obtain ⟨targetReg, hreg, hout⟩ := resBindOk hinner
        cases hout
      all_goals
        first
        | have hpreg := ireg_of_eq _ _ hreg
        | have hpreg := freg_of_eq _ _ hreg
      all_goals
        apply execLoadOne
        · simp [Asm.exec_instr, Asm.exec_load, haddrEq, hload, hpreg]
        · exact preg_of_data dest

private theorem translLoadCorrect (ge : Asm.genv) (fn : Asm.function)
    {chunk : AST.memory_chunk} {addr : Op.addressing} {args : List Machregs.mreg} {dest : Machregs.mreg}
    {tail code : Asm.code} {rs : Asm.regset} {mem : Mem.mem} {address value : Values.val}
    (htrans : Asmgen.transl_load chunk addr args dest tail = .OK code)
    (heval : Op.eval_addressing ge (rs .RSP) addr
      (args.map fun r => rs (Asm.preg_of r)) = some address)
    (hload : Mem.loadv chunk mem address = some value) :
    ∃ rs', exec_straight ge fn code rs mem tail rs' mem ∧
      rs' (Asm.preg_of dest) = value ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of dest → rs' r = rs r :=
  translLoadCorrectOf ge fn (translAddressingCorrect ge) htrans heval hload

theorem transl_load_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (chunk : AST.memory_chunk) (addr : Op.addressing) (args : List Machregs.mreg) (dest : Machregs.mreg) (k c : Asm.code) (rs : Asm.regset) (m : Mem.mem) (a v : Values.val),
    Asmgen.transl_load chunk addr args dest k = .OK c →
    Op.eval_addressing ge (rs .RSP) addr (List.map rs (List.map Asm.preg_of args)) = some a →
    Mem.loadv chunk m a = some v →
    ∃ rs', exec_straight ge fn c rs m k rs' m ∧ rs' (Asm.preg_of dest) = v ∧
      ∀ r, Asm.data_preg r = true → r ≠ Asm.preg_of dest → rs' r = rs r := by
  intro chunk addr args dest k c rs m a v h ha hv
  rw [List.map_map] at ha
  exact translLoadCorrect ge fn h ha hv

-- Lean: one store instruction (as Rocq's `Simplifs`) and the store case analysis.
private theorem execStoreOne (ge : Asm.genv) (fn : Asm.function)
    {instr : Asm.instruction} {tail : Asm.code} {rs : Asm.regset} {mem mem' : Mem.mem}
    (hexec : Asm.exec_instr ge fn instr rs mem = .Next (Asm.nextinstr_nf rs) mem') :
    ∃ rs', exec_straight ge fn (instr :: tail) rs mem tail rs' mem' ∧
      ∀ r, Asm.data_preg r = true → rs' r = rs r := by
  refine ⟨Asm.nextinstr_nf rs, exec_straight_one hexec ?_, ?_⟩
  · simp [Asm.nextinstr_nf, Asm.nextinstr, Asm.undef_regs, Asm.Regset.set]
  · intro r hdata
    exact nextinstr_nf_inv1 r rs hdata

private theorem translStoreCorrectOf (ge : Asm.genv) (fn : Asm.function)
    (haddress : TranslAddressingCorrectHyp ge)
    {chunk : AST.memory_chunk} {addr : Op.addressing} {args : List Machregs.mreg} {src : Machregs.mreg}
    {tail code : Asm.code} {rs : Asm.regset} {mem mem' : Mem.mem} {address : Values.val}
    (htrans : Asmgen.transl_store chunk addr args src tail = .OK code)
    (heval : Op.eval_addressing ge (rs .RSP) addr
      (args.map fun r => rs (Asm.preg_of r)) = some address)
    (hstore : Mem.storev chunk mem address (rs (Asm.preg_of src)) = some mem') :
    ∃ rs', exec_straight ge fn code rs mem tail rs' mem' ∧
      ∀ r, Asm.data_preg r = true →
        preg_notin r (Machregs.destroyed_by_store chunk addr) → rs' r = rs r := by
  unfold Asmgen.transl_store at htrans
  obtain ⟨asmAddr, ham, hbody⟩ := resBindOk htrans
  have haddr := haddress ham heval
  have haddrEq : Asm.eval_addrmode ge asmAddr rs = address := by
    cases haddr with
    | lessdef_refl => rfl
    | lessdef_undef => simp [Mem.storev] at hstore
  cases chunk with
  | Mint8unsigned =>
      obtain ⟨sourceReg, hreg, hmk⟩ := resBindOk hbody
      have hpreg := ireg_of_eq _ _ hreg
      apply mk_storebyte_correct ge fn _ _ _ _ _ _ _ hmk
      simpa [haddrEq, hpreg] using hstore
  | Mint16unsigned =>
      obtain ⟨sourceReg, hreg, hout⟩ := resBindOk hbody
      cases hout
      have hpreg := ireg_of_eq _ _ hreg
      have hstoreTarget : Mem.storev .Mint16unsigned mem address
          (rs (.IR sourceReg)) = some mem' := by rw [← hpreg]; exact hstore
      obtain ⟨rs', hstraight, hsame⟩ := execStoreOne ge fn (rs := rs)
        (mem := mem) (mem' := mem') (instr := .Pmovw_mr asmAddr sourceReg) (by
          simp [Asm.exec_instr, Asm.exec_store, haddrEq, hstoreTarget, Asm.undef_regs])
      exact ⟨rs', hstraight, by
        intro r hdata _
        exact hsame r hdata⟩
  | Mint32 =>
      obtain ⟨sourceReg, hreg, hout⟩ := resBindOk hbody
      cases hout
      have hpreg := ireg_of_eq _ _ hreg
      have hstoreTarget : Mem.storev .Mint32 mem address
          (rs (.IR sourceReg)) = some mem' := by rw [← hpreg]; exact hstore
      obtain ⟨rs', hstraight, hsame⟩ := execStoreOne ge fn (rs := rs)
        (mem := mem) (mem' := mem') (instr := .Pmovl_mr asmAddr sourceReg) (by
          simp [Asm.exec_instr, Asm.exec_store, haddrEq, hstoreTarget, Asm.undef_regs])
      exact ⟨rs', hstraight, by intro r hdata _; exact hsame r hdata⟩
  | Mint64 =>
      obtain ⟨sourceReg, hreg, hout⟩ := resBindOk hbody
      cases hout
      have hpreg := ireg_of_eq _ _ hreg
      have hstoreTarget : Mem.storev .Mint64 mem address
          (rs (.IR sourceReg)) = some mem' := by rw [← hpreg]; exact hstore
      obtain ⟨rs', hstraight, hsame⟩ := execStoreOne ge fn (rs := rs)
        (mem := mem) (mem' := mem') (instr := .Pmovq_mr asmAddr sourceReg) (by
          simp [Asm.exec_instr, Asm.exec_store, haddrEq, hstoreTarget, Asm.undef_regs])
      exact ⟨rs', hstraight, by intro r hdata _; exact hsame r hdata⟩
  | Mfloat32 =>
      obtain ⟨sourceReg, hreg, hout⟩ := resBindOk hbody
      cases hout
      have hpreg := freg_of_eq _ _ hreg
      have hstoreTarget : Mem.storev .Mfloat32 mem address
          (rs (.FR sourceReg)) = some mem' := by rw [← hpreg]; exact hstore
      obtain ⟨rs', hstraight, hsame⟩ := execStoreOne ge fn (rs := rs)
        (mem := mem) (mem' := mem') (instr := .Pmovss_mf asmAddr sourceReg) (by
          simp [Asm.exec_instr, Asm.exec_store, haddrEq, hstoreTarget, Asm.undef_regs])
      exact ⟨rs', hstraight, by intro r hdata _; exact hsame r hdata⟩
  | Mfloat64 =>
      obtain ⟨sourceReg, hreg, hout⟩ := resBindOk hbody
      cases hout
      have hpreg := freg_of_eq _ _ hreg
      have hstoreTarget : Mem.storev .Mfloat64 mem address
          (rs (.FR sourceReg)) = some mem' := by rw [← hpreg]; exact hstore
      obtain ⟨rs', hstraight, hsame⟩ := execStoreOne ge fn (rs := rs)
        (mem := mem) (mem' := mem') (instr := .Pmovsd_mf asmAddr sourceReg) (by
          simp [Asm.exec_instr, Asm.exec_store, haddrEq, hstoreTarget, Asm.undef_regs])
      exact ⟨rs', hstraight, by intro r hdata _; exact hsame r hdata⟩
  | Mbool => simp [Asmgen.error] at hbody
  | Mint8signed => simp [Asmgen.error] at hbody
  | Mint16signed => simp [Asmgen.error] at hbody
  | Many32 => simp [Asmgen.error] at hbody
  | Many64 => simp [Asmgen.error] at hbody

private theorem translStoreCorrect (ge : Asm.genv) (fn : Asm.function)
    {chunk : AST.memory_chunk} {addr : Op.addressing} {args : List Machregs.mreg} {src : Machregs.mreg}
    {tail code : Asm.code} {rs : Asm.regset} {mem mem' : Mem.mem} {address : Values.val}
    (htrans : Asmgen.transl_store chunk addr args src tail = .OK code)
    (heval : Op.eval_addressing ge (rs .RSP) addr
      (args.map fun r => rs (Asm.preg_of r)) = some address)
    (hstore : Mem.storev chunk mem address (rs (Asm.preg_of src)) = some mem') :
    ∃ rs', exec_straight ge fn code rs mem tail rs' mem' ∧
      ∀ r, Asm.data_preg r = true →
        preg_notin r (Machregs.destroyed_by_store chunk addr) → rs' r = rs r :=
  translStoreCorrectOf ge fn (translAddressingCorrect ge) htrans heval hstore

theorem transl_store_correct (ge : Asm.genv) (fn : Asm.function) :
    ∀ (chunk : AST.memory_chunk) (addr : Op.addressing) (args : List Machregs.mreg) (src : Machregs.mreg) (k c : Asm.code) (rs : Asm.regset) (m : Mem.mem) (a : Values.val) (m' : Mem.mem),
    Asmgen.transl_store chunk addr args src k = .OK c →
    Op.eval_addressing ge (rs .RSP) addr (List.map rs (List.map Asm.preg_of args)) = some a →
    Mem.storev chunk m a (rs (Asm.preg_of src)) = some m' →
    ∃ rs', exec_straight ge fn c rs m k rs' m' ∧
      ∀ r, Asm.data_preg r = true → preg_notin r (Machregs.destroyed_by_store chunk addr) → rs' r = rs r := by
  intro chunk addr args src k c rs m a m' h ha hm
  rw [List.map_map] at ha
  exact translStoreCorrect ge fn h ha hm

end CONSTRUCTORS

end CompCert.Asmgenproof1

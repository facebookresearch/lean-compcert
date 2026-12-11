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

import CompCert.backend.Deadcode
import CompCert.backend.NeedDomain
import CompCert.lean.support.RTLtypingPositiveProof
import CompCert.x86.NeedOp
import CompCert.lean.support.DeadcodePositive
import CompCert.lean.support.ExtSpecProps
import CompCert.lean.support.SenvEq
import CompCert.lean.support.ValueAnalysisProps

-- Lean port of CompCert 3.17 backend/Deadcodeproof.v; differences: see docs/mirror/ADAPTATIONS.md

-- Lean: the private per-instruction lemmas below (the cases of Rocq's proof of
-- `step_simulation`) are stated over Rocq's definitions and relations, like the Rocq-named ones.

namespace CompCert.Deadcodeproof

/-! Elimination of unneeded computations over RTL: correctness proof. -/

-- Rocq: From Coq Require Import FunInd.
-- Rocq: Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Values Memory Builtins Globalenvs Events Smallstep.
-- Rocq: Require Import Registers Op RTL.
-- Rocq: Require Import ValueDomain ValueAnalysis NeedDomain NeedOp Deadcode.
-- (Lean: AST is opened only for `prog_defmap` (its `transf_fundef` clashes with Deadcode's) and
-- ValueAnalysis is not opened (its `transfer`, `analyze` clash with Deadcode's).)
open CompCert.Coqlib CompCert.Maps CompCert.Errors CompCert.Integers CompCert.Floats
  CompCert.Lattice CompCert.Kildall CompCert.Linking CompCert.Values CompCert.Builtins
  CompCert.Globalenvs CompCert.Events CompCert.Smallstep CompCert.Registers CompCert.Op CompCert.RTL
  CompCert.ValueDomain CompCert.NeedDomain CompCert.NeedOp CompCert.Deadcode
open CompCert.Memdata CompCert.Memtype
open CompCert.AST (prog_defmap)

def match_prog (prog tprog : RTL.program) :=
  Linking.match_program
    (fun cu f tf => transf_fundef (prog_defmap cu) (ValueAnalysis.romem_for cu) f = Errors.OK tf)
    Eq prog tprog

theorem transf_program_match :
    ∀ prog tprog, transf_program prog = Errors.OK tprog → match_prog prog tprog := by
  intro prog tprog h
  exact Linking.match_transform_partial_program_contextual _ _ _ _ h (fun _ _ h => h)

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfPartialContextualLink2` (no
-- declaration in Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the
-- instance is declared.
private instance TransfDeadcodeLink : Linking.TransfLink match_prog :=
  Linking.TransfPartialContextualLink2 transf_function prog_defmap ValueAnalysis.romem_for

/-! # Relating the memory states -/

/-- The `magree` predicate is a variant of `Mem.extends` where we
  allow the contents of the two memory states to differ arbitrarily
  on some locations.  The predicate `P` is true on the locations whose
  contents must be in the `lessdef` relation. -/
def locset := Values.block → Int → Prop

structure magree (m1 m2 : Mem.mem) (P : locset) : Prop where
  mk_magree ::
  ma_perm :
    ∀ b ofs k p,
    Mem.perm m1 b ofs k p → Mem.perm m2 b ofs k p
  ma_perm_inv :
    ∀ b ofs k p,
    Mem.perm m2 b ofs k p → Mem.perm m1 b ofs k p ∨ ¬ Mem.perm m1 b ofs perm_kind.Max permission.Nonempty
  ma_memval :
    ∀ b ofs,
    Mem.perm m1 b ofs Cur Readable →
    P b ofs →
    memval_lessdef (ZMap.get ofs (PMap.get b (Mem.mem_contents m1)))
                   (ZMap.get ofs (PMap.get b (Mem.mem_contents m2)))
  ma_nextblock :
    Mem.nextblock m2 = Mem.nextblock m1

theorem magree_monotone :
    ∀ m1 m2 (P Q : locset),
    magree m1 m2 P →
    (∀ b ofs, Q b ofs → P b ofs) →
    magree m1 m2 Q := by
  intro m1 m2 P Q H H1
  exact ⟨H.ma_perm, H.ma_perm_inv, fun b ofs hp hq => H.ma_memval b ofs hp (H1 b ofs hq),
    H.ma_nextblock⟩

theorem mextends_agree :
    ∀ m1 m2 P, Mem.extends m1 m2 → magree m1 m2 P := by
  intro m1 m2 P H
  refine ⟨?_, H.mext_perm_inv, ?_, H.mext_next.symm⟩
  · intro b ofs k p h
    have := H.mext_inj.mi_perm b b 0 ofs k p rfl h
    rwa [_root_.Int.add_zero] at this
  · intro b ofs h _
    have := H.mext_inj.mi_memval b ofs b 0 rfl h
    rwa [_root_.Int.add_zero] at this

theorem magree_extends :
    ∀ m1 m2 (P : locset),
    (∀ b ofs, P b ofs) →
    magree m1 m2 P → Mem.extends m1 m2 := by
  intro m1 m2 P H H0
  refine ⟨H0.ma_nextblock.symm, ⟨?_, ?_, ?_⟩, H0.ma_perm_inv⟩
  · intro b1 b2 delta ofs k p hf h
    cases hf
    rw [_root_.Int.add_zero]
    exact H0.ma_perm _ _ _ _ h
  · intro b1 b2 delta chunk ofs p hf _
    cases hf
    exact ⟨0, by simp⟩
  · intro b1 ofs b2 delta hf h
    cases hf
    rw [_root_.Int.add_zero]
    exact H0.ma_memval _ _ h (H _ _)

theorem magree_loadbytes :
    ∀ m1 m2 P b ofs n bytes,
    magree m1 m2 P →
    Mem.loadbytes m1 b ofs n = some bytes →
    (∀ i, ofs ≤ i ∧ i < ofs + n → P b i) →
    ∃ bytes', Mem.loadbytes m2 b ofs n = some bytes' ∧ list_forall2 memval_lessdef bytes bytes' := by
  have GETN : ∀ c1 c2 (n : Nat) ofs,
      (∀ i, ofs ≤ i ∧ i < ofs + (n : Int) → memval_lessdef (ZMap.get i c1) (ZMap.get i c2)) →
      list_forall2 memval_lessdef (Mem.getN n ofs c1) (Mem.getN n ofs c2) := by
    intro c1 c2 n
    induction n with
    | zero => intro ofs _; exact .list_forall2_nil
    | succ n IHn =>
        intro ofs H
        exact .list_forall2_cons _ _ _ _ (H ofs (by omega))
          (IHn (ofs + 1) (fun i hi => H i (by omega)))
  intro m1 m2 P b ofs n bytes H H0 H1
  unfold Mem.loadbytes at H0 ⊢
  split at H0
  · rename_i hr
    cases H0
    have hr' := (Mem.rangePerm_iff _ _ _ _ _ _).1 hr
    rw [if_pos ((Mem.rangePerm_iff _ _ _ _ _ _).2
      (fun i hi => H.ma_perm _ _ _ _ (hr' i hi)))]
    refine ⟨_, rfl, GETN _ _ _ _ ?_⟩
    intro i hi
    have : ofs ≤ i ∧ i < ofs + n := by omega
    exact H.ma_memval _ _ (hr' i this) (H1 i this)
  · cases H0

theorem magree_load :
    ∀ m1 m2 P chunk b ofs v,
    magree m1 m2 P →
    Mem.load chunk m1 b ofs = some v →
    (∀ i, ofs ≤ i ∧ i < ofs + size_chunk chunk → P b i) →
    ∃ v', Mem.load chunk m2 b ofs = some v' ∧ Values.Val.lessdef v v' := by
  intro m1 m2 P chunk b ofs v H H0 H1
  obtain ⟨_, B⟩ := Mem.load_valid_access _ _ _ _ _ H0
  obtain ⟨bytes, C, D⟩ := Mem.load_loadbytes _ _ _ _ _ H0
  obtain ⟨bytes', E, F⟩ := magree_loadbytes _ _ _ _ _ _ _ H C H1
  refine ⟨decode_val chunk bytes', Mem.loadbytes_load _ _ _ _ _ E B, ?_⟩
  subst v
  exact (Values.val_inject_id _ _).1 (decode_val_inject _ _ _ _ F)

theorem magree_storebytes_parallel :
    ∀ m1 m2 (P Q : locset) b ofs bytes1 m1' bytes2,
    magree m1 m2 P →
    Mem.storebytes m1 b ofs bytes1 = some m1' →
    (∀ b' i, Q b' i →
                b' ≠ b ∨ i < ofs ∨ ofs + (bytes1.length : Int) ≤ i →
                P b' i) →
    list_forall2 memval_lessdef bytes1 bytes2 →
    ∃ m2', Mem.storebytes m2 b ofs bytes2 = some m2' ∧ magree m1' m2' Q := by
  have SETN : ∀ (access : Int → Prop) bytes1 bytes2,
      list_forall2 memval_lessdef bytes1 bytes2 →
      ∀ p c1 c2,
      (∀ i, access i → i < p ∨ p + (bytes1.length : Int) ≤ i →
        memval_lessdef (ZMap.get i c1) (ZMap.get i c2)) →
      ∀ q, access q →
      memval_lessdef (ZMap.get q (Mem.setN bytes1 p c1))
                     (ZMap.get q (Mem.setN bytes2 p c2)) := by
    intro access bytes1 bytes2 h
    induction h with
    | list_forall2_nil =>
        intro p c1 c2 H q hq
        exact H q hq (by simp; omega)
    | list_forall2_cons a1 al b1 bl hab _ IH =>
        intro p c1 c2 H1 q hq
        simp only [Mem.setN]
        apply IH (p + 1) _ _ _ q hq
        intro i hi hout
        rw [ZMap.gsspec, ZMap.gsspec]
        by_cases hip : i = p
        · simp only [hip, if_pos]; exact hab
        · simp only [hip, if_false]
          apply H1 i hi
          simp at hout ⊢
          omega
  intro m1 m2 P Q b ofs bytes1 m1' bytes2 H H0 H1 H2
  obtain ⟨m2', ST2⟩ := Mem.range_perm_storebytes m2 b ofs bytes2 (by
    rw [← list_forall2_length _ _ _ H2]
    intro i hi
    exact H.ma_perm _ _ _ _ (Mem.storebytes_range_perm H0 i hi))
  refine ⟨m2', ST2, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro b' ofs' k p h
    exact Mem.perm_storebytes_1 ST2 _ _ _ _
      (H.ma_perm _ _ _ _ (Mem.perm_storebytes_2 H0 _ _ _ _ h))
  · intro b' ofs' k p h
    rcases H.ma_perm_inv _ _ _ _ (Mem.perm_storebytes_2 ST2 _ _ _ _ h) with h1 | h1
    · exact .inl (Mem.perm_storebytes_1 H0 _ _ _ _ h1)
    · exact .inr (fun h2 => h1 (Mem.perm_storebytes_2 H0 _ _ _ _ h2))
  · intro b0 ofs0 h hq
    have hb0 : 0 < b0 := Mem.perm_block_pos _ _ _ _ _ h
    rw [Mem.storebytes_mem_contents H0, Mem.storebytes_mem_contents ST2,
      PMap.gsspec _ hb0, PMap.gsspec _ hb0]
    by_cases hb : b0 = b
    · subst b0
      simp only [if_pos]
      apply SETN (fun ofs => Mem.perm m1' b ofs Cur Readable ∧ Q b ofs) _ _ H2 _ _ _ _ _ ⟨h, hq⟩
      intro i ⟨hi1, hi2⟩ hout
      exact H.ma_memval _ _ (Mem.perm_storebytes_2 H0 _ _ _ _ hi1)
        (H1 _ _ hi2 (.inr hout))
    · simp only [hb, if_false]
      exact H.ma_memval _ _ (Mem.perm_storebytes_2 H0 _ _ _ _ h) (H1 _ _ hq (.inl hb))
  · rw [Mem.nextblock_storebytes H0, Mem.nextblock_storebytes ST2]
    exact H.ma_nextblock

theorem magree_store_parallel :
    ∀ m1 m2 (P Q : locset) chunk b ofs v1 m1' v2,
    magree m1 m2 P →
    Mem.store chunk m1 b ofs v1 = some m1' →
    vagree v1 v2 (store_argument chunk) →
    (∀ b' i, Q b' i →
                b' ≠ b ∨ i < ofs ∨ ofs + size_chunk chunk ≤ i →
                P b' i) →
    ∃ m2', Mem.store chunk m2 b ofs v2 = some m2' ∧ magree m1' m2' Q := by
  intro m1 m2 P Q chunk b ofs v1 m1' v2 H H0 H1 H2
  obtain ⟨_, B⟩ := Mem.store_valid_access_3 H0
  have SB1 := Mem.store_storebytes _ _ _ _ _ _ H0
  obtain ⟨m2', SB2, AG⟩ := magree_storebytes_parallel _ _ _ Q _ _ _ _ _ H SB1
    (fun b' i hq hout => H2 b' i hq (by
      rw [encode_val_length, ← size_chunk_conv] at hout; exact hout))
    (store_argument_sound _ _ _ H1)
  exact ⟨m2', Mem.storebytes_store _ _ _ _ _ _ SB2 B, AG⟩

theorem magree_storebytes_left :
    ∀ m1 m2 P b ofs bytes1 m1',
    magree m1 m2 P →
    Mem.storebytes m1 b ofs bytes1 = some m1' →
    (∀ i, ofs ≤ i ∧ i < ofs + (bytes1.length : Int) → ¬ (P b i)) →
    magree m1' m2 P := by
  intro m1 m2 P b ofs bytes1 m1' H H0 H1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b' ofs' k p h
    exact H.ma_perm _ _ _ _ (Mem.perm_storebytes_2 H0 _ _ _ _ h)
  · intro b' ofs' k p h
    rcases H.ma_perm_inv _ _ _ _ h with h1 | h1
    · exact .inl (Mem.perm_storebytes_1 H0 _ _ _ _ h1)
    · exact .inr (fun h2 => h1 (Mem.perm_storebytes_2 H0 _ _ _ _ h2))
  · intro b0 ofs0 h hp
    have hb0 : 0 < b0 := Mem.perm_block_pos _ _ _ _ _ h
    rw [Mem.storebytes_mem_contents H0, PMap.gsspec _ hb0]
    by_cases hb : b0 = b
    · subst b0
      simp only [if_pos]
      rw [Mem.setN_outside]
      · exact H.ma_memval _ _ (Mem.perm_storebytes_2 H0 _ _ _ _ h) hp
      · by_cases hlt : ofs0 < ofs
        · exact .inl hlt
        · by_cases hle : ofs + (bytes1.length : Int) ≤ ofs0
          · exact .inr hle
          · exact absurd hp (H1 ofs0 (by omega))
    · simp only [hb, if_false]
      exact H.ma_memval _ _ (Mem.perm_storebytes_2 H0 _ _ _ _ h) hp
  · rw [Mem.nextblock_storebytes H0]
    exact H.ma_nextblock

theorem magree_store_left :
    ∀ m1 m2 P chunk b ofs v1 m1',
    magree m1 m2 P →
    Mem.store chunk m1 b ofs v1 = some m1' →
    (∀ i, ofs ≤ i ∧ i < ofs + size_chunk chunk → ¬ (P b i)) →
    magree m1' m2 P := by
  intro m1 m2 P chunk b ofs v1 m1' H H0 H1
  apply magree_storebytes_left _ _ _ _ _ _ _ H (Mem.store_storebytes _ _ _ _ _ _ H0)
  intro i hi
  rw [encode_val_length, ← size_chunk_conv] at hi
  exact H1 i hi

theorem magree_free :
    ∀ m1 m2 (P Q : locset) b lo hi m1',
    magree m1 m2 P →
    Mem.free m1 b lo hi = some m1' →
    (∀ b' i, Q b' i →
                b' ≠ b ∨ ¬ (lo ≤ i ∧ i < hi) →
                P b' i) →
    ∃ m2', Mem.free m2 b lo hi = some m2' ∧ magree m1' m2' Q := by
  intro m1 m2 P Q b lo hi m1' H H0 H1
  obtain ⟨m2', FREE⟩ := Mem.range_perm_free m2 b lo hi
    (fun i hi' => H.ma_perm _ _ _ _ (Mem.free_range_perm H0 i hi'))
  refine ⟨m2', FREE, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- permissions
    intro b0 ofs k p h
    have h2 : Mem.perm m2 b0 ofs k p := H.ma_perm _ _ _ _ (Mem.perm_free_3 H0 _ _ _ _ h)
    rcases Mem.perm_free_inv FREE _ _ _ _ h2 with ⟨A, B⟩ | A
    · subst b0
      exact absurd h (Mem.perm_free_2 H0 _ _ _ B)
    · exact A
  · -- inverse permissions
    intro b0 ofs k p h
    rcases H.ma_perm_inv _ _ _ _ (Mem.perm_free_3 FREE _ _ _ _ h) with A | A
    · rcases Mem.perm_free_inv H0 _ _ _ _ A with ⟨A, B⟩ | A
      · subst b0
        exact .inr (Mem.perm_free_2 H0 _ _ _ B)
      · exact .inl A
    · exact .inr (fun h' => A (Mem.perm_free_3 H0 _ _ _ _ h'))
  · -- contents
    intro b0 ofs h hq
    have hc : ∀ m m' (F : Mem.free m b lo hi = some m'), Mem.mem_contents m' = Mem.mem_contents m :=
      fun m m' F => by rw [Mem.free_result F]; rfl
    rw [hc _ _ H0, hc _ _ FREE]
    apply H.ma_memval _ _ (Mem.perm_free_3 H0 _ _ _ _ h)
    apply H1 _ _ hq
    by_cases hb : b0 = b
    · subst b0
      exact .inr (fun hr => Mem.perm_free_2 H0 _ _ _ hr h)
    · exact .inl hb
  · -- nextblock
    rw [Mem.nextblock_free H0, Mem.nextblock_free FREE]
    exact H.ma_nextblock

theorem magree_valid_access :
    ∀ m1 m2 (P : locset) chunk b ofs p,
    magree m1 m2 P →
    Mem.valid_access m1 chunk b ofs p →
    Mem.valid_access m2 chunk b ofs p := by
  intro m1 m2 P chunk b ofs p H H0
  exact ⟨fun i hi => H.ma_perm _ _ _ _ (H0.1 i hi), H0.2⟩

/-! # Properties of the need environment -/

-- Lean: `NE.get r (NE.set r v ne) = v` and its other-register counterpart (Rocq: `NE.gsspec`
-- unfolded by `simpl`/`rewrite` in the proofs below).
private theorem ne_get_set_same (r : reg) (v : nval) (ne : nenv) :
    NE.get r (NE.set r v ne) = v := by
  have E := NE.gsspec r v ne r
  unfold NVal.eq at E
  rw [E, if_pos rfl]

private theorem ne_get_set_other {r r' : reg} (hne : r ≠ r') (v : nval) (ne : nenv) :
    NE.get r (NE.set r' v ne) = NE.get r ne := by
  have E := NE.gsspec r' v ne r
  unfold NVal.eq at E
  rw [E, if_neg hne]

theorem add_need_all_eagree :
    ∀ e e' r ne,
    eagree e e' (add_need_all r ne) → eagree e e' ne := by
  intro e e' r ne H other
  by_cases heq : other = r
  · subst other
    have hv := H r
    rw [show NE.get r (add_need_all r ne) = .All by
      simp [add_need_all, ne_get_set_same]] at hv
    exact vagree_lessdef _ _ _ hv
  · simpa [add_need_all, ne_get_set_other heq] using H other

theorem add_need_all_lessdef :
    ∀ e e' r ne,
    eagree e e' (add_need_all r ne) → Values.Val.lessdef (e.get r) (e'.get r) := by
  intro e e' r ne H
  have hv := H r
  rw [show NE.get r (add_need_all r ne) = .All by
    simp [add_need_all, ne_get_set_same]] at hv
  exact hv

theorem add_need_eagree :
    ∀ e e' r nv ne,
    eagree e e' (add_need r nv ne) → eagree e e' ne := by
  intro e e' r nv ne H other
  by_cases heq : other = r
  · subst other
    have hv := H r
    rw [show NE.get r (add_need r nv ne) =
      nlub nv (NE.get r ne) by simp [add_need, ne_get_set_same]] at hv
    exact nge_agree _ _ _ _ (NVal.ge_lub_right _ _) hv
  · simpa [add_need, ne_get_set_other heq] using H other

theorem add_need_vagree :
    ∀ e e' r nv ne,
    eagree e e' (add_need r nv ne) → vagree (e.get r) (e'.get r) nv := by
  intro e e' r nv ne H
  have hv := H r
  rw [show NE.get r (add_need r nv ne) =
    nlub nv (NE.get r ne) by simp [add_need, ne_get_set_same]] at hv
  exact nge_agree _ _ _ _ (NVal.ge_lub_left _ _) hv

theorem add_needs_all_eagree :
    ∀ rl e e' ne,
    eagree e e' (add_needs_all rl ne) → eagree e e' ne := by
  intro rl
  induction rl with
  | nil => intro e e' ne h; exact h
  | cons r rl IHrl => intro e e' ne h; exact IHrl _ _ _ (add_need_all_eagree _ _ _ _ h)

theorem add_needs_all_lessdef :
    ∀ rl e e' ne,
    eagree e e' (add_needs_all rl ne) →
      Values.Val.lessdef_list (rl.map e.get) (rl.map e'.get) := by
  intro rl
  induction rl with
  | nil => intro e e' ne _; exact .lessdef_list_nil
  | cons r rl IHrl =>
      intro e e' ne h
      exact .lessdef_list_cons (add_need_all_lessdef _ _ _ _ h)
        (IHrl _ _ _ (add_need_all_eagree _ _ _ _ h))

theorem add_needs_eagree :
    ∀ rl nvl e e' ne,
    eagree e e' (add_needs rl nvl ne) → eagree e e' ne := by
  intro rl
  induction rl with
  | nil => intro nvl e e' ne h; exact h
  | cons r rl IHrl =>
      intro nvl e e' ne h
      cases nvl with
      | nil => exact add_needs_all_eagree (r :: rl) _ _ _ h
      | cons nv nvl => exact IHrl _ _ _ _ (add_need_eagree _ _ _ _ _ h)

theorem add_needs_vagree :
    ∀ rl nvl e e' ne,
    eagree e e' (add_needs rl nvl ne) → vagree_list (rl.map e.get) (rl.map e'.get) nvl := by
  intro rl
  induction rl with
  | nil => intro nvl e e' ne _; exact vagree_list_nil
  | cons r rl IHrl =>
      intro nvl e e' ne h
      cases nvl with
      | nil => exact vagree_lessdef_list _ _ (add_needs_all_lessdef (r :: rl) _ _ _ h) []
      | cons nv nvl =>
          exact vagree_list_cons (add_need_vagree _ _ _ _ _ h) (IHrl _ _ _ _ (add_need_eagree _ _ _ _ _ h))

theorem add_ros_need_eagree :
    ∀ e e' ros ne, eagree e e' (add_ros_need_all ros ne) → eagree e e' ne := by
  intro e e' ros ne h
  cases ros with
  | inl r => exact add_need_all_eagree _ _ _ _ h
  | inr id => exact h

-- Rocq: Global Hint Resolve add_need_all_eagree add_need_all_lessdef
-- Rocq:              add_need_eagree add_need_vagree
-- Rocq:              add_needs_all_eagree add_needs_all_lessdef
-- Rocq:              add_needs_eagree add_needs_vagree
-- Rocq:              add_ros_need_eagree: na.

-- Lean: `Regmap.set 0` is a no-op (`positive = Nat`, PMap keys are positive).
private theorem regmap_set_zero (v : Values.val) (rs : RTL.regset) : Regmap.set 0 v rs = rs := by
  cases rs with
  | mk d t =>
      simp only [Regmap.set, PMap.set]
      rw [PTree.set.eq_def]
      simp

theorem eagree_init_regs :
    ∀ rl vl1 vl2 ne,
    Values.Val.lessdef_list vl1 vl2 →
    eagree (init_regs vl1 rl) (init_regs vl2 rl) ne := by
  intro rl
  induction rl with
  | nil => intro vl1 vl2 ne _; simpa [init_regs] using eagree_same _ ne
  | cons r rl IHrl =>
      intro vl1 vl2 ne LD
      cases LD with
      | lessdef_list_nil => simpa [init_regs] using eagree_same _ ne
      | lessdef_list_cons hv htl =>
          simp only [init_regs]
          by_cases hr : r = 0
          · subst r
            rw [regmap_set_zero, regmap_set_zero]
            exact IHrl _ _ ne htl
          · exact eagree_update _ _ _ _ _ _ (Nat.pos_of_ne_zero hr) (vagree_lessdef _ _ _ hv)
              (IHrl _ _ (NE.set r .Nothing ne) htl)

/-! # Basic properties of the translation -/

section PRESERVATION

variable {prog tprog : RTL.program}
variable (TRANSF : match_prog prog tprog)

local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

-- Lean: the port's semantics take the external-call specification `S`; `hS` gives the properties
-- that Rocq states as axioms of `external_call` (Events.v).
variable (S : ExtSpec) (hS : S.Properties)
-- Lean: node positivity of the program (P3 premise of `ValueAnalysis.sound_step_base`).
variable (POS : ValueAnalysis.genv_nodes_positive (Genv.globalenv prog))

include TRANSF in
theorem symbols_preserved :
    ∀ (s : AST.ident), Genv.find_symbol tge s = Genv.find_symbol ge s :=
  Genv.find_symbol_match TRANSF

include TRANSF in
theorem senv_preserved :
    Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Genv.senv_match TRANSF

-- Lean: the symbol environments are equal (stronger than Rocq's `Senv.equiv`): the port's
-- external-call hypothesis `S.Properties` has no symbol-preservation property (Rocq's
-- `ec_symbols_preserved`), so external calls are transported along this equality.
include TRANSF in
private theorem senv_preserved_eq : Genv.to_senv tge = Genv.to_senv ge := by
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
    ∀ (v : Values.val) (f : RTL.fundef),
    Genv.find_funct ge v = some f →
    ∃ cu tf,
    Genv.find_funct tge v = some tf ∧
      transf_fundef (prog_defmap cu) (ValueAnalysis.romem_for cu) f = Errors.OK tf ∧ linkorder cu prog :=
  Genv.find_funct_match TRANSF

include TRANSF in
theorem function_ptr_translated :
    ∀ (b : Values.block) (f : RTL.fundef),
    Genv.find_funct_ptr ge b = some f →
    ∃ cu tf,
    Genv.find_funct_ptr tge b = some tf ∧
      transf_fundef (prog_defmap cu) (ValueAnalysis.romem_for cu) f = Errors.OK tf ∧ linkorder cu prog :=
  Genv.find_funct_ptr_match TRANSF

theorem sig_function_translated :
    ∀ dm rm f tf,
    transf_fundef dm rm f = .OK tf →
    funsig tf = funsig f := by
  intro dm rm f tf htrans
  cases f with
  | External ef =>
      simp [transf_fundef, AST.transf_partial_fundef] at htrans ⊢; cases htrans; rfl
  | Internal fn =>
      unfold transf_fundef AST.transf_partial_fundef at htrans
      simp only [Errors.res.map] at htrans
      unfold Deadcode.transf_function at htrans
      dsimp only at htrans
      cases ha : analyze fn dm (ValueAnalysis.analyze rm fn) with
      | some analysis =>
        rw [ha] at htrans
        cases htrans
        rfl
      | none => simp [ha, Errors.bind] at htrans

theorem stacksize_translated :
    ∀ dm rm f tf,
    transf_function dm rm f = .OK tf → tf.fn_stacksize = f.fn_stacksize := by
  intro dm rm f tf htrans
  unfold Deadcode.transf_function at htrans
  dsimp only at htrans
  cases ha : analyze f dm (ValueAnalysis.analyze rm f) with
  | some analysis =>
    rw [ha] at htrans
    cases htrans
    rfl
  | none => simp [ha] at htrans

def vanalyze (cu : program) (f : function) :=
  ValueAnalysis.analyze (ValueAnalysis.romem_for cu) f

theorem transf_function_at :
    ∀ cu f tf an pc instr,
    Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) f = Errors.OK tf →
    analyze f (prog_defmap cu) (vanalyze cu f) = some an →
    (f.fn_code ! pc) = some instr →
    (tf.fn_code ! pc) = some (transf_instr (prog_defmap cu) (vanalyze cu f) an pc instr) := by
  intro cu f tf an pc instr H H0 H1
  unfold Deadcode.transf_function at H
  unfold vanalyze at H0
  simp only at H
  rw [H0] at H
  simp at H
  subst tf
  simp [Maps.PTree.gmap, Coqlib.option_map, H1, vanalyze]

theorem is_dead_sound_1 :
    ∀ nv, is_dead nv = true → nv = .Nothing := by
  intro nv h
  cases nv <;> simp [is_dead] at h ⊢

theorem is_dead_sound_2 :
    ∀ nv, is_dead nv = false → nv ≠ .Nothing := by
  intro nv h heq
  subst nv
  simp [is_dead] at h

-- Rocq: Hint Resolve is_dead_sound_1 is_dead_sound_2: na.

theorem is_int_zero_sound :
    ∀ nv, is_int_zero nv = true → nv = .I Int.zero := by
  intro nv h
  cases nv <;> simp [is_int_zero, Int.eq, Wrd.eq] at h ⊢
  exact h

-- Lean: `Values.Val.lessdef v w` with `v` defined forces `v = w`.
private theorem lessdefEqOfNeUndef {source target : Values.val}
    (h : Values.Val.lessdef source target) (hne : source ≠ .Vundef) : source = target := by
  cases h with
  | lessdef_refl => rfl
  | lessdef_undef => contradiction

include TRANSF in
theorem find_function_translated :
    ∀ ros rs fd trs ne,
    find_function ge ros rs = some fd →
    eagree rs trs (add_ros_need_all ros ne) →
    ∃ cu tfd,
       find_function tge ros trs = some tfd
    ∧ transf_fundef (prog_defmap cu) (ValueAnalysis.romem_for cu) fd = Errors.OK tfd
    ∧ linkorder cu prog := by
  intro ros rs fd trs ne hfind hagree
  cases ros with
  | inr id =>
      simp only [find_function] at hfind ⊢
      rw [symbols_preserved TRANSF id]
      cases hs : Genv.find_symbol ge id with
      | none => simp [hs] at hfind
      | some block =>
          rw [hs] at hfind
          exact function_ptr_translated TRANSF _ _ hfind
  | inl reg =>
      have hless : Values.Val.lessdef (rs.get reg) (trs.get reg) :=
        (add_need_all_lessdef _ _ _ _ hagree)
      have hfind' : Genv.find_funct ge (rs # reg) = some fd := hfind
      have hsourceNe : rs # reg ≠ .Vundef := by
        intro heq
        rw [heq] at hfind'
        simp [Genv.find_funct] at hfind'
      have heq : trs # reg = rs # reg :=
        (lessdefEqOfNeUndef hless hsourceNe).symm
      show ∃ cu tfd, Genv.find_funct tge (trs # reg) = some tfd ∧ _
      rw [heq]
      exact functions_translated TRANSF _ _ hfind'

/-! # Semantic invariant -/

-- Lean: the inductives take the source program explicitly (a local notation cannot appear in an
-- inductive's parameters); constructor binders implicit (P8).
inductive match_stackframes (prog : RTL.program) : stackframe → stackframe → Prop where
  | match_stackframes_intro {res f sp pc e tf te cu an}
        (LINK : linkorder cu prog)
        (FUN : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) f = Errors.OK tf)
        (ANL : analyze f (prog_defmap cu) (vanalyze cu f) = some an)
        (RES : ∀ v tv,
              Values.Val.lessdef v tv →
              eagree (e#res <- v) (te#res <- tv)
                     (transfer f (prog_defmap cu) (vanalyze cu f) pc (an !! pc)).1) :
      match_stackframes prog (.Stackframe res f (.Vptr sp Ptrofs.zero) pc e)
                        (.Stackframe res tf (.Vptr sp Ptrofs.zero) pc te)

inductive match_states (prog : RTL.program) : state → state → Prop where
  | match_regular_states {s f sp pc e m ts tf te tm cu an}
        (STACKS : list_forall2 (match_stackframes prog) s ts)
        (LINK : linkorder cu prog)
        (FUN : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) f = Errors.OK tf)
        (ANL : analyze f (prog_defmap cu) (vanalyze cu f) = some an)
        (ENV : eagree e te (transfer f (prog_defmap cu) (vanalyze cu f) pc (an !! pc)).1)
        (MEM : magree m tm (nlive (Genv.globalenv prog) sp
          (transfer f (prog_defmap cu) (vanalyze cu f) pc (an !! pc)).2)) :
      match_states prog (.State s f (.Vptr sp Ptrofs.zero) pc e m)
                   (.State ts tf (.Vptr sp Ptrofs.zero) pc te tm)
  | match_call_states {s f args m ts tf targs tm cu}
        (STACKS : list_forall2 (match_stackframes prog) s ts)
        (LINK : linkorder cu prog)
        (FUN : transf_fundef (prog_defmap cu) (ValueAnalysis.romem_for cu) f = Errors.OK tf)
        (ARGS : Values.Val.lessdef_list args targs)
        (MEM : Mem.extends m tm) :
      match_states prog (.Callstate s f args m)
                   (.Callstate ts tf targs tm)
  | match_return_states {s v m ts tv tm}
        (STACKS : list_forall2 (match_stackframes prog) s ts)
        (RES : Values.Val.lessdef v tv)
        (MEM : Mem.extends m tm) :
      match_states prog (.Returnstate s v m)
                   (.Returnstate ts tv tm)

/-! `match_states` and CFG successors -/

theorem analyze_successors :
    ∀ cu f an pc instr pc',
    analyze f (prog_defmap cu) (vanalyze cu f) = some an →
    (f.fn_code ! pc) = some instr →
    pc' ∈ successors_instr instr →
    NA.ge (an !! pc) (transfer f (prog_defmap cu) (vanalyze cu f) pc' (an !! pc')) := by
  intro cu f an pc instr pc' H H0 H1
  refine DS.fixpoint_solution f.fn_code successors_instr _ an pc instr pc' H H0 H1 ?_
  intro n ⟨ne, nm⟩ H2
  simp only [transfer, H2]
  exact NA.eq_refl _

-- Lean: Rocq's named premises are kept (unused-variable linter off).
set_option linter.unusedVariables false in
theorem match_succ_states :
    ∀ s f sp pc e m ts tf te tm an pc' cu instr ne nm
    (LINK : linkorder cu prog)
    (STACKS : list_forall2 (match_stackframes prog) s ts)
    (FUN : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) f = Errors.OK tf)
    (ANL : analyze f (prog_defmap cu) (vanalyze cu f) = some an)
    (INSTR : (f.fn_code ! pc) = some instr)
    (SUCC : pc' ∈ successors_instr instr)
    (ANPC : an !! pc = (ne, nm))
    (ENV : eagree e te ne)
    (MEM : magree m tm (nlive ge sp nm)),
    match_states prog (.State s f (.Vptr sp Ptrofs.zero) pc' e m)
                 (.State ts tf (.Vptr sp Ptrofs.zero) pc' te tm) := by
  intro s f sp pc e m ts tf te tm an pc' cu instr ne nm LINK STACKS FUN ANL INSTR SUCC ANPC ENV MEM
  have hge := analyze_successors cu f an pc instr pc' ANL INSTR SUCC
  rw [ANPC] at hge
  exact .match_regular_states STACKS LINK FUN ANL (eagree_ge _ _ _ _ ENV hge.1)
    (magree_monotone _ _ _ _ MEM (fun b ofs hlive => hge.2 _ _ b ofs hlive))

/-! Builtin arguments and results -/

-- Lean: `res = BR r` with `r = 0` would be a no-op update (`positive = Nat`): positivity premise
-- (P3; Rocq's statement is false at the register `0`, whose need is reset by `kill_builtin_res`).
theorem eagree_set_res :
    ∀ e1 e2 v1 v2 res ne,
    (∀ r, res = .BR r → 0 < r) →
    Values.Val.lessdef v1 v2 →
    eagree e1 e2 (kill_builtin_res res ne) →
    eagree (regmap_setres res v1 e1) (regmap_setres res v2 e2) ne := by
  intro e1 e2 v1 v2 res ne hpos H H0
  cases res with
  | BR r => exact eagree_update _ _ _ _ _ _ (hpos r rfl) (vagree_lessdef _ _ _ H) H0
  | BR_none | BR_splitlong => simpa [regmap_setres, kill_builtin_res] using H0

-- Lean: generalised over the environment of the target evaluation.
private theorem transfer_builtin_arg_sound_gen {tse : Senv.t} (hsenv : tse = Genv.to_senv ge)
    {sourceRegs targetRegs : RTL.regset} {sourceMem targetMem : Mem.mem}
    {stackBlock : Values.block} {bc : block_classification}
    {arg : AST.builtin_arg reg} {value : Values.val} {need : nval}
    {before after : NA.t}
    (harg : eval_builtin_arg (ge : Senv.t) (fun r => sourceRegs#r)
      (.Vptr stackBlock Ptrofs.zero) sourceMem arg value)
    (htransfer : transfer_builtin_arg need before arg = after)
    (henv : eagree sourceRegs targetRegs after.1)
    (hmem : magree sourceMem targetMem (nlive ge stackBlock after.2))
    (hgenv : genv_match bc ge)
    (hstack : bc stackBlock = .BCstack) :
    ∃ targetValue,
      eval_builtin_arg tse (fun r => targetRegs#r)
        (.Vptr stackBlock Ptrofs.zero) targetMem arg targetValue ∧
      vagree value targetValue need ∧
      eagree sourceRegs targetRegs before.1 ∧
      magree sourceMem targetMem (nlive ge stackBlock before.2) := by
  subst tse
  induction harg generalizing need before after with
  | eval_BA reg =>
      rcases before with ⟨env, memory⟩
      simp [transfer_builtin_arg] at htransfer
      subst after
      exact ⟨_, .eval_BA reg, add_need_vagree _ _ _ _ _ henv,
        add_need_eagree _ _ _ _ _ henv, hmem⟩
  | eval_BA_int n =>
      rcases before with ⟨env, memory⟩
      simp [transfer_builtin_arg] at htransfer
      subst after
      exact ⟨_, .eval_BA_int n, vagree_same _ _, henv, hmem⟩
  | eval_BA_long n =>
      rcases before with ⟨env, memory⟩
      simp [transfer_builtin_arg] at htransfer
      subst after
      exact ⟨_, .eval_BA_long n, vagree_same _ _, henv, hmem⟩
  | eval_BA_float n =>
      rcases before with ⟨env, memory⟩
      simp [transfer_builtin_arg] at htransfer
      subst after
      exact ⟨_, .eval_BA_float n, vagree_same _ _, henv, hmem⟩
  | eval_BA_single n =>
      rcases before with ⟨env, memory⟩
      simp [transfer_builtin_arg] at htransfer
      subst after
      exact ⟨_, .eval_BA_single n, vagree_same _ _, henv, hmem⟩
  | eval_BA_addrstack ofs =>
      rcases before with ⟨env, memory⟩
      simp [transfer_builtin_arg] at htransfer
      subst after
      exact ⟨_, .eval_BA_addrstack ofs, vagree_same _ _, henv, hmem⟩
  | eval_BA_addrglobal id ofs =>
      rcases before with ⟨env, memory⟩
      simp [transfer_builtin_arg] at htransfer
      subst after
      exact ⟨_, .eval_BA_addrglobal id ofs, vagree_same _ _, henv, hmem⟩
  | eval_BA_loadstack chunk ofs value hload =>
      rcases before with ⟨env, memory⟩
      simp only [transfer_builtin_arg] at htransfer
      cases htransfer
      simp [Values.Val.offset_ptr, Mem.loadv, Ptrofs.add, Wrd.add, Ptrofs.zero] at hload
      obtain ⟨targetValue, htargetLoad, hvalue⟩ := magree_load _ _ _ _ _ _ _ hmem hload (by
        intro index ⟨hlo, hhi⟩
        exact nlive_add _ _ _ _ _ _ _ _ _ hgenv hstack
          (pmatch_stk hstack) ⟨hlo, hhi⟩)
      refine ⟨targetValue, .eval_BA_loadstack chunk ofs targetValue ?_,
        vagree_lessdef _ _ _ hvalue, henv, ?_⟩
      · simpa [Values.Val.offset_ptr, Mem.loadv, Ptrofs.add, Wrd.add, Ptrofs.zero] using htargetLoad
      · exact magree_monotone _ _ _ _ hmem (fun b i hlive => incl_nmem_add _ _ _ _ _ (aptr.Stk ofs) (size_chunk chunk) hlive)
  | eval_BA_loadglobal chunk id ofs value hload =>
      rcases before with ⟨env, memory⟩
      simp only [transfer_builtin_arg] at htransfer
      cases htransfer
      cases hs : Genv.find_symbol ge id with
      | none => simp [Senv.symbol_address, Genv.toSenv_findSymbol, hs, Mem.loadv] at hload
      | some block =>
          simp [Senv.symbol_address, Genv.toSenv_findSymbol, hs, Mem.loadv] at hload
          obtain ⟨targetValue, htargetLoad, hvalue⟩ := magree_load _ _ _ _ _ _ _ hmem hload (by
            intro index ⟨hlo, hhi⟩
            exact nlive_add _ _ _ _ _ _ _ _ _ hgenv hstack
              (pmatch_gl ((hgenv.1 id block).1 hs)) ⟨hlo, hhi⟩)
          refine ⟨targetValue, ?_, vagree_lessdef _ _ _ hvalue, henv, ?_⟩
          · apply eval_builtin_arg.eval_BA_loadglobal chunk id ofs targetValue
            simpa [Senv.symbol_address, Genv.toSenv_findSymbol, hs, Mem.loadv] using htargetLoad
          · exact magree_monotone _ _ _ _ hmem (fun b i hlive => incl_nmem_add _ _ _ _ _ (aptr.Gl id ofs) (size_chunk chunk) hlive)
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihHi ihLo =>
      rcases before with ⟨env, memory⟩
      simp only [transfer_builtin_arg] at htransfer
      cases middle : transfer_builtin_arg .All (env, memory) hi with
      | mk middleEnv middleMem =>
          rw [middle] at htransfer
          obtain ⟨targetLo, htargetLo, hvLo, henvMiddle, hmemMiddle⟩ :=
            ihLo htransfer henv hmem
          obtain ⟨targetHi, htargetHi, hvHi, henvBefore, hmemBefore⟩ :=
            ihHi middle henvMiddle hmemMiddle
          refine ⟨Values.Val.longofwords targetHi targetLo,
            .eval_BA_splitlong hi lo targetHi targetLo htargetHi htargetLo,
            ?_, henvBefore, hmemBefore⟩
          exact vagree_lessdef _ _ need (by
            cases (lessdef_vagree _ _ hvHi) <;> cases (lessdef_vagree _ _ hvLo) <;>
              simp [Values.Val.longofwords] <;> first | exact .lessdef_refl _ | exact .lessdef_undef _)
  | eval_BA_addptr left right vleft vright hleft hright ihLeft ihRight =>
      rcases before with ⟨env, memory⟩
      simp only [transfer_builtin_arg] at htransfer
      cases middle : transfer_builtin_arg .All (env, memory) left with
      | mk middleEnv middleMem =>
          rw [middle] at htransfer
          obtain ⟨targetRight, htargetRight, hvRight, henvMiddle, hmemMiddle⟩ :=
            ihRight htransfer henv hmem
          obtain ⟨targetLeft, htargetLeft, hvLeft, henvBefore, hmemBefore⟩ :=
            ihLeft middle henvMiddle hmemMiddle
          refine ⟨_, .eval_BA_addptr left right targetLeft targetRight
            htargetLeft htargetRight, ?_, henvBefore, hmemBefore⟩
          exact vagree_lessdef _ _ need (by
            cases (lessdef_vagree _ _ hvLeft) <;> cases (lessdef_vagree _ _ hvRight) <;>
              simp [Values.Val.add, Values.Val.addl, Archi.ptr64] <;>
                first | exact .lessdef_refl _ | exact .lessdef_undef _)

theorem transfer_builtin_arg_sound :
    ∀ bc e e' sp m m' a v,
    eval_builtin_arg (ge : Senv.t) (fun r => e#r) (.Vptr sp Ptrofs.zero) m a v →
    ∀ nv ne1 nm1 ne2 nm2,
    transfer_builtin_arg nv (ne1, nm1) a = (ne2, nm2) →
    eagree e e' ne2 →
    magree m m' (nlive ge sp nm2) →
    genv_match bc ge →
    bc sp = .BCstack →
    ∃ v',
       eval_builtin_arg (ge : Senv.t) (fun r => e'#r) (.Vptr sp Ptrofs.zero) m' a v'
    ∧ vagree v v' nv
    ∧ eagree e e' ne1
    ∧ magree m m' (nlive ge sp nm1) := by
  intro bc e e' sp m m' a v H nv ne1 nm1 ne2 nm2 TR EA MA GM SPM
  exact transfer_builtin_arg_sound_gen rfl H TR EA MA GM SPM

-- Lean: generalised over the environment of the target evaluation.
private theorem transfer_builtin_args_sound_gen {tse : Senv.t} (hsenv : tse = Genv.to_senv ge)
    {sourceRegs targetRegs : RTL.regset} {sourceMem targetMem : Mem.mem}
    {stackBlock : Values.block} {bc : block_classification}
    {args : List (AST.builtin_arg reg)} {values : List Values.val} {before after : NA.t}
    (hargs : Events.eval_builtin_args (ge : Senv.t) (fun r => sourceRegs#r)
      (.Vptr stackBlock Ptrofs.zero) sourceMem args values)
    (htransfer : transfer_builtin_args before args = after)
    (henv : eagree sourceRegs targetRegs after.1)
    (hmem : magree sourceMem targetMem (nlive ge stackBlock after.2))
    (hgenv : genv_match bc ge)
    (hstack : bc stackBlock = .BCstack) :
    ∃ targetValues,
      Events.eval_builtin_args tse (fun r => targetRegs#r)
        (.Vptr stackBlock Ptrofs.zero) targetMem args targetValues ∧
      Values.Val.lessdef_list values targetValues ∧
      eagree sourceRegs targetRegs before.1 ∧
      magree sourceMem targetMem (nlive ge stackBlock before.2) := by
  induction hargs generalizing before after with
  | list_forall2_nil =>
      simp [transfer_builtin_args] at htransfer
      subst after
      exact ⟨[], .list_forall2_nil, .lessdef_list_nil, henv, hmem⟩
  | list_forall2_cons arg args value values harg hargs ih =>
      rcases before with ⟨env, memory⟩
      simp only [transfer_builtin_args, List.foldl_cons] at htransfer
      cases middle : transfer_builtin_arg .All (env, memory) arg with
      | mk middleEnv middleMem =>
          rw [middle] at htransfer
          obtain ⟨targetValues, htargetArgs, hvalues, henvMiddle, hmemMiddle⟩ :=
            ih htransfer henv hmem
          obtain ⟨targetValue, htargetArg, hvalue, henvBefore, hmemBefore⟩ :=
            transfer_builtin_arg_sound_gen hsenv harg middle henvMiddle hmemMiddle hgenv hstack
          exact ⟨targetValue :: targetValues,
            .list_forall2_cons arg args targetValue targetValues htargetArg htargetArgs,
            .lessdef_list_cons (lessdef_vagree _ _ hvalue) hvalues, henvBefore, hmemBefore⟩

theorem transfer_builtin_args_sound :
    ∀ e sp m e' m' bc al vl,
    eval_builtin_args (ge : Senv.t) (fun r => e#r) (.Vptr sp Ptrofs.zero) m al vl →
    ∀ ne1 nm1 ne2 nm2,
    transfer_builtin_args (ne1, nm1) al = (ne2, nm2) →
    eagree e e' ne2 →
    magree m m' (nlive ge sp nm2) →
    genv_match bc ge →
    bc sp = .BCstack →
    ∃ vl',
       eval_builtin_args (ge : Senv.t) (fun r => e'#r) (.Vptr sp Ptrofs.zero) m' al vl'
    ∧ Values.Val.lessdef_list vl vl'
    ∧ eagree e e' ne1
    ∧ magree m m' (nlive ge sp nm1) := by
  intro e sp m e' m' bc al vl H ne1 nm1 ne2 nm2 TR EA MA GM SPM
  obtain ⟨vl', A, B, C, D⟩ :=
    transfer_builtin_args_sound_gen rfl H TR EA MA GM SPM
  exact ⟨vl', A, B, C, D⟩

-- Lean: loads succeed in the target when they succeed in the source (Rocq: the local `LD`).
private theorem magree_loadv_exists {m m' : Mem.mem} {P : locset} (MA : magree m m' P)
    {chunk : AST.memory_chunk} {addr v : Values.val} (H : Mem.loadv chunk m addr = some v) :
    ∃ v', Mem.loadv chunk m' addr = some v' := by
  cases addr with
  | Vptr b ofs =>
      exact Mem.valid_access_load _ _ _ _
        (magree_valid_access _ _ _ _ _ _ _ MA (Mem.load_valid_access _ _ _ _ _ H))
  | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ => simp [Mem.loadv] at H

include TRANSF in
theorem can_eval_builtin_arg :
    ∀ sp e m e' m' P,
    magree m m' P →
    ∀ a v,
    eval_builtin_arg (ge : Senv.t) (fun r => e#r) (.Vptr sp Ptrofs.zero) m a v →
    ∃ v', eval_builtin_arg (tge : Senv.t) (fun r => e'#r) (.Vptr sp Ptrofs.zero) m' a v' := by
  intro sp e m e' m' P MA a v H
  rw [senv_preserved_eq TRANSF]
  induction H with
  | eval_BA reg => exact ⟨_, .eval_BA reg⟩
  | eval_BA_int n => exact ⟨_, .eval_BA_int n⟩
  | eval_BA_long n => exact ⟨_, .eval_BA_long n⟩
  | eval_BA_float n => exact ⟨_, .eval_BA_float n⟩
  | eval_BA_single n => exact ⟨_, .eval_BA_single n⟩
  | eval_BA_loadstack chunk ofs value hload =>
      obtain ⟨targetValue, htarget⟩ := magree_loadv_exists MA hload
      exact ⟨targetValue, .eval_BA_loadstack chunk ofs targetValue htarget⟩
  | eval_BA_addrstack ofs => exact ⟨_, .eval_BA_addrstack ofs⟩
  | eval_BA_loadglobal chunk id ofs value hload =>
      obtain ⟨targetValue, htarget⟩ := magree_loadv_exists MA hload
      exact ⟨targetValue, .eval_BA_loadglobal chunk id ofs targetValue htarget⟩
  | eval_BA_addrglobal id ofs => exact ⟨_, .eval_BA_addrglobal id ofs⟩
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihHi ihLo =>
      obtain ⟨targetHi, htargetHi⟩ := ihHi
      obtain ⟨targetLo, htargetLo⟩ := ihLo
      exact ⟨_, .eval_BA_splitlong hi lo targetHi targetLo htargetHi htargetLo⟩
  | eval_BA_addptr left right vleft vright hleft hright ihLeft ihRight =>
      obtain ⟨targetLeft, htargetLeft⟩ := ihLeft
      obtain ⟨targetRight, htargetRight⟩ := ihRight
      exact ⟨_, .eval_BA_addptr left right targetLeft targetRight
        htargetLeft htargetRight⟩

include TRANSF in
theorem can_eval_builtin_args :
    ∀ sp e m e' m' P,
    magree m m' P →
    ∀ al vl,
    eval_builtin_args (ge : Senv.t) (fun r => e#r) (.Vptr sp Ptrofs.zero) m al vl →
    ∃ vl', eval_builtin_args (tge : Senv.t) (fun r => e'#r) (.Vptr sp Ptrofs.zero) m' al vl' := by
  intro sp e m e' m' P MA al vl H
  replace H := H
  suffices ∃ vl', Events.eval_builtin_args (tge : Senv.t) (fun r => e'#r) (.Vptr sp Ptrofs.zero) m' al vl' by
    obtain ⟨vl', h⟩ := this
    exact ⟨vl', h⟩
  induction H with
  | list_forall2_nil => exact ⟨[], .list_forall2_nil⟩
  | list_forall2_cons arg args value values harg hargs ih =>
      obtain ⟨targetValue, htargetArg⟩ := can_eval_builtin_arg TRANSF sp e m e' m' P MA _ _ harg
      obtain ⟨targetValues, htargetArgs⟩ := ih
      exact ⟨_, .list_forall2_cons arg args targetValue targetValues htargetArg htargetArgs⟩

/-! Properties of volatile memory accesses -/

theorem transf_volatile_store :
    ∀ v1 v2 v1' v2' m tm chunk sp nm t v m',
    Events.volatile_store_sem chunk (ge : Senv.t) [v1, v2] m t v m' →
    Values.Val.lessdef v1 v1' →
    vagree v2 v2' (store_argument chunk) →
    magree m tm (nlive ge sp nm) →
    v = .Vundef ∧
    ∃ tm', Events.volatile_store_sem chunk (ge : Senv.t) [v1', v2'] tm t .Vundef tm'
         ∧ magree m' tm' (nlive ge sp nm) := by
  intro v1 v2 v1' v2' m tm chunk sp nm t v m' H H0 H1 H2
  cases H with
  | volatile_store_sem_intro b ofs _ _ _ _ hvs =>
    refine ⟨rfl, ?_⟩
    cases H0
    cases hvs with
    | volatile_store_vol id ev _ hvis hsymbol hevent =>
        -- volatile
        have hloadResult : Values.Val.lessdef (Values.Val.load_result chunk v2) (Values.Val.load_result chunk v2') := by
          apply (Values.val_inject_id _ _).mp
          rw [← decodeVal_encodeVal chunk v2, ← decodeVal_encodeVal chunk v2']
          exact decode_val_inject _ _ _ chunk (store_argument_sound _ _ _ H1)
        exact ⟨tm, .volatile_store_sem_intro b ofs tm v2' _ tm
          (.volatile_store_vol chunk tm b ofs id ev v2' hvis hsymbol
            (Events.eventval_match_lessdef _ _ _ _ hevent hloadResult)), H2⟩
    | volatile_store_nonvol _ _ hvis hstore =>
        -- not volatile
        obtain ⟨tm', P, Q⟩ := magree_store_parallel _ _ _ (nlive ge sp nm) _ _ _ _ _ _
          H2 hstore H1 (fun _ _ hq _ => hq)
        exact ⟨tm', .volatile_store_sem_intro b ofs tm v2' _ tm'
          (.volatile_store_nonvol chunk tm b ofs v2' tm' hvis P), Q⟩

theorem eagree_set_undef :
    ∀ e1 e2 ne r, eagree e1 e2 ne → eagree (e1#r <- .Vundef) e2 ne := by
  intro e1 e2 ne r h
  by_cases hr : r = 0
  · subst r
    rw [regmap_set_zero]
    exact h
  · intro other
    by_cases heq : other = r
    · subst other
      simp only [Regmap.get, Regmap.set, PMap.get, PMap.set]
      rw [PTree.gss _ (Nat.pos_of_ne_zero hr)]
      simp
      exact vagree_lessdef _ _ _ (.lessdef_undef _)
    · simp only [Regmap.get, Regmap.set, PMap.get, PMap.set]
      rw [PTree.gso _ _ _ _ heq]
      exact h other

/-! Preservation of external calls -/

-- Lean: positivity premise on the result register (P3), as in `eagree_set_res`.
include TRANSF hS in
theorem transf_external_call :
    ∀ e sp m args vargs ef t vres m' res ne2 nm2 ne1 nm1 bc te tm,
    (∀ r, res = .BR r → 0 < r) →
    eval_builtin_args (ge : Senv.t) (fun r => e#r) (.Vptr sp Ptrofs.zero) m args vargs →
    Events.external_call S ef ge vargs m t vres m' →
    transfer_builtin_args (kill_builtin_res res ne2, nmem_all) args = (ne1, nm1) →
    eagree e te ne1 →
    magree m tm (nlive ge sp nm1) →
    genv_match bc ge →
    bc sp = .BCstack →
    ∃ tvargs tvres tm',
       eval_builtin_args (tge : Senv.t) (fun r => te#r) (.Vptr sp Ptrofs.zero) tm args tvargs
    ∧ Events.external_call S ef tge tvargs tm t tvres tm'
    ∧ eagree (regmap_setres res vres e) (regmap_setres res tvres te) ne2
    ∧ magree m' tm' (nlive ge sp nm2) := by
  intro e sp m args vargs ef t vres m' res ne2 nm2 ne1 nm1 bc te tm hpos H H0 H1 H2 H3 H4 H5
  obtain ⟨tvargs, A, B, C, D⟩ :=
    transfer_builtin_args_sound_gen (senv_preserved_eq TRANSF) H H1 H2 H3 H4 H5
  obtain ⟨vres', tm', P, Q, R⟩ := Events.external_call_mem_extends_props S hS ef _ _ _ _ _ _ _ _ H0
    (magree_extends _ _ _ (fun b ofs => nlive_all _ _ b ofs) D) B
  refine ⟨tvargs, vres', tm', A, ?_,
    eagree_set_res _ _ _ _ _ _ hpos Q C,
    mextends_agree _ _ _ R⟩
  have hse : (Genv.to_senv tge) = Genv.to_senv ge := senv_preserved_eq TRANSF
  show Events.external_call S ef (Genv.to_senv tge) tvargs tm t vres' tm'
  rw [hse]
  exact P

/-! Lean: the cases of Rocq's single induction in `step_simulation` are the per-instruction lemmas
below (private), dispatched by `step_simulation`; the adapters first give the Rocq-named lemmas
above the argument shapes those proofs use. -/

-- Lean: Rocq's `sound_state_inv` at a regular state, destructed (used by the per-instruction lemmas).
private theorem sound_regular_inv {program cu : RTL.program} {stack : List stackframe}
    {fn : function} {sp : Values.block} {pc : node} {regs : RTL.regset} {m : Mem.mem}
    (hsound : ValueAnalysis.sound_state program (.State stack fn (.Vptr sp Ptrofs.zero) pc regs m))
    (hlink : linkorder cu program) :
    ∃ bc ae am,
      (ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn) !! pc = VA.State ae am ∧
      ematch bc regs ae ∧ mmatch bc m am ∧
      genv_match bc (Genv.globalenv program) ∧ bc sp = BCstack := by
  cases ValueAnalysis.sound_state_inv program _ cu hsound hlink with
  | sound_regular_state _ AN EM _ MM GE SP => exact ⟨_, _, _, AN, EM, MM, GE, SP⟩

-- Lean: adapters of the `magree` lemmas (dot notation, implicit arguments).
private theorem magree.monotone {m1 m2 : Mem.mem} {P Q : locset} (h : magree m1 m2 P)
    (himp : ∀ b ofs, Q b ofs → P b ofs) : magree m1 m2 Q :=
  magree_monotone _ _ _ _ h himp

private theorem magree.perm {m1 m2 : Mem.mem} {P : locset} (h : magree m1 m2 P) :
    ∀ b ofs k p, Mem.permb m1 b ofs k p = true → Mem.permb m2 b ofs k p = true :=
  fun b ofs k p hp => (Mem.permb_iff _ _ _ _ _).2 (h.ma_perm _ _ _ _ ((Mem.permb_iff _ _ _ _ _).1 hp))

private theorem magree.load {m1 m2 : Mem.mem} {P : locset} (h : magree m1 m2 P)
    {chunk : AST.memory_chunk} {b : Values.block} {ofs : Int} {v : Values.val}
    (hload : Mem.load chunk m1 b ofs = some v)
    (hlive : ∀ i, ofs ≤ i → i < ofs + (size_chunk chunk) → P b i) :
    ∃ v', Mem.load chunk m2 b ofs = some v' ∧ Values.Val.lessdef v v' :=
  (magree_load _ _ _ _ _ _ _ h hload (fun i hi => hlive i hi.1 hi.2)).imp
    (fun _ h => ⟨h.1, h.2⟩)

private theorem magree.loadbytes {m1 m2 : Mem.mem} {P : locset} (h : magree m1 m2 P)
    {b : Values.block} {ofs n : Int} {bytes : List memval} (_hnonneg : 0 ≤ n)
    (hload : Mem.loadbytes m1 b ofs n = some bytes)
    (hlive : ∀ i, ofs ≤ i → i < ofs + n → P b i) :
    ∃ bytes', Mem.loadbytes m2 b ofs n = some bytes' ∧ list_forall2 (memval_inject Values.inject_id) bytes bytes' := by
  obtain ⟨bytes', h1, h2⟩ := magree_loadbytes _ _ _ _ _ _ _ h hload (fun i hi => hlive i hi.1 hi.2)
  exact ⟨bytes', h1, h2⟩

private theorem magree.storebytesParallel {m1 m2 m1' : Mem.mem} {P Q : locset} {b : Values.block}
    {ofs : Int} {bytes1 bytes2 : List memval} (h : magree m1 m2 P)
    (hstore : Mem.storebytes m1 b ofs bytes1 = some m1')
    (hout : ∀ b' i, Q b' i → b' ≠ b ∨ i < ofs ∨ ofs + (bytes1.length : Int) ≤ i → P b' i)
    (hvalues : list_forall2 (memval_inject Values.inject_id) bytes1 bytes2) :
    ∃ m2', Mem.storebytes m2 b ofs bytes2 = some m2' ∧ magree m1' m2' Q :=
  magree_storebytes_parallel _ _ _ _ _ _ _ _ _ h hstore hout
    hvalues

private theorem magree.storeParallelOfEncode {m1 m2 m1' : Mem.mem} {P Q : locset}
    {chunk : AST.memory_chunk} {b : Values.block} {ofs : Int} {v tv : Values.val} (h : magree m1 m2 P)
    (hstore : Mem.store chunk m1 b ofs v = some m1')
    (hvalues : list_forall2 (memval_inject Values.inject_id) (encode_val chunk v) (encode_val chunk tv))
    (hout : ∀ b' i, Q b' i → b' ≠ b ∨ i < ofs ∨ ofs + (size_chunk chunk) ≤ i → P b' i) :
    ∃ m2', Mem.store chunk m2 b ofs tv = some m2' ∧ magree m1' m2' Q := by
  obtain ⟨_, B⟩ := Mem.store_valid_access_3 hstore
  obtain ⟨m2', SB2, AG⟩ := magree_storebytes_parallel _ _ _ Q _ _ _ _ _ h
    (Mem.store_storebytes _ _ _ _ _ _ hstore)
    (fun b' i hq hor => hout b' i hq (by
      rw [encode_val_length, ← size_chunk_conv] at hor; exact hor))
    hvalues
  exact ⟨m2', Mem.storebytes_store _ _ _ _ _ _ SB2 B, AG⟩

private theorem magree.free {m1 m2 m1' : Mem.mem} {before after : locset} {b : Values.block}
    {lo hi : Int}
    (h : magree m1 m2 before) (hfree : Mem.free m1 b lo hi = some m1')
    (hout : ∀ b' i, after b' i → b' ≠ b ∨ i < lo ∨ hi ≤ i → before b' i) :
    ∃ m2', Mem.free m2 b lo hi = some m2' ∧ magree m1' m2' after :=
  magree_free _ _ _ _ _ _ _ _ h hfree (fun b' i hq hor => hout b' i hq (by
    rcases hor with hor | hor
    · exact .inl hor
    · right; omega))

private theorem magree.storebytesLeft {m1 m2 m1' : Mem.mem} {P : locset} {b : Values.block}
    {ofs : Int} {bytes : List memval} (h : magree m1 m2 P)
    (hstore : Mem.storebytes m1 b ofs bytes = some m1')
    (hdead : ∀ i, ofs ≤ i → i < ofs + (bytes.length : Int) → ¬ P b i) :
    magree m1' m2 P :=
  magree_storebytes_left _ _ _ _ _ _ _ h hstore (fun i hi => hdead i hi.1 hi.2)

private theorem magree.storeLeft {m1 m2 m1' : Mem.mem} {P : locset} {chunk : AST.memory_chunk}
    {b : Values.block} {ofs : Int} {v : Values.val} (h : magree m1 m2 P)
    (hstore : Mem.store chunk m1 b ofs v = some m1')
    (hdead : ∀ i, ofs ≤ i → i < ofs + (size_chunk chunk) → ¬ P b i) :
    magree m1' m2 P :=
  magree_store_left _ _ _ _ _ _ _ _ h hstore (fun i hi => hdead i hi.1 hi.2)

-- Lean: adapters with implicit arguments.
private theorem transfFunctionAt {cu : RTL.program} {f tf : function} {an : PMap NA.t}
    {pc : node} {instr : instruction}
    (H : Deadcode.transf_function ((prog_defmap cu)) (ValueAnalysis.romem_for cu) f = .OK tf)
    (H0 : analyze f ((prog_defmap cu)) (ValueAnalysis.analyze (ValueAnalysis.romem_for cu) f) = some an)
    (H1 : (f.fn_code ! pc) = some instr) :
    (tf.fn_code ! pc) = some (transf_instr ((prog_defmap cu))
      (ValueAnalysis.analyze (ValueAnalysis.romem_for cu) f) an pc instr) :=
  transf_function_at _ _ _ _ _ _ H H0 H1

private theorem matchSuccStates {program : RTL.program}
    {stack targetStack : List stackframe} {fn targetFn : function}
    {stackBlock : Values.block} {pc pc' : node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {instr : instruction} {needs : nenv} {memory : nmem}
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu)
      (ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn) = some analysis)
    (hcode : (fn.fn_code ! pc) = some instr)
    (hsucc : pc' ∈ successors_instr instr)
    (hat : analysis.get pc = (needs, memory))
    (henv : eagree regs targetRegs needs)
    (hmem : magree sourceMem targetMem (nlive (Genv.globalenv program) stackBlock memory)) :
    match_states program
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc' regs sourceMem)
      (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc' targetRegs targetMem) :=
  match_succ_states (prog := program) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hlink hstacks htrans hanalyze hcode hsucc hat henv hmem

private theorem transferBuiltinArgSound {program targetProgram : RTL.program}
    {sourceRegs targetRegs : RTL.regset} {sourceMem targetMem : Mem.mem}
    {stackBlock : Values.block} {bc : block_classification}
    {arg : AST.builtin_arg reg} {value : Values.val} {need : nval}
    {before after : NA.t}
    (hsenv : Genv.to_senv (Genv.globalenv targetProgram) = Genv.to_senv (Genv.globalenv program))
    (harg : eval_builtin_arg (Genv.globalenv program : Senv.t) (fun r => sourceRegs#r)
      (.Vptr stackBlock Ptrofs.zero) sourceMem arg value)
    (htransfer : transferBuiltinArg need arg before = after)
    (henv : eagree sourceRegs targetRegs after.1)
    (hmem : magree sourceMem targetMem (nlive (Genv.globalenv program) stackBlock after.2))
    (hgenv : genv_match bc (Genv.globalenv program))
    (hstack : bc stackBlock = .BCstack) :
    ∃ targetValue,
      eval_builtin_arg (Genv.globalenv targetProgram : Senv.t) (fun r => targetRegs#r)
        (.Vptr stackBlock Ptrofs.zero) targetMem arg targetValue ∧
      vagree value targetValue need ∧
      eagree sourceRegs targetRegs before.1 ∧
      magree sourceMem targetMem (nlive (Genv.globalenv program) stackBlock before.2) :=
  transfer_builtin_arg_sound_gen (prog := program) hsenv harg htransfer henv hmem hgenv hstack

private theorem transferBuiltinArgsSound {program targetProgram : RTL.program}
    {sourceRegs targetRegs : RTL.regset} {sourceMem targetMem : Mem.mem}
    {stackBlock : Values.block} {bc : block_classification}
    {args : List (AST.builtin_arg reg)} {values : List Values.val} {before after : NA.t}
    (hsenv : Genv.to_senv (Genv.globalenv targetProgram) = Genv.to_senv (Genv.globalenv program))
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) (fun r => sourceRegs#r)
      (.Vptr stackBlock Ptrofs.zero) sourceMem args values)
    (htransfer : transfer_builtin_args before args = after)
    (henv : eagree sourceRegs targetRegs after.1)
    (hmem : magree sourceMem targetMem (nlive (Genv.globalenv program) stackBlock after.2))
    (hgenv : genv_match bc (Genv.globalenv program))
    (hstack : bc stackBlock = .BCstack) :
    ∃ targetValues,
      Events.eval_builtin_args (Genv.globalenv targetProgram : Senv.t) (fun r => targetRegs#r)
        (.Vptr stackBlock Ptrofs.zero) targetMem args targetValues ∧
      Values.Val.lessdef_list values targetValues ∧
      eagree sourceRegs targetRegs before.1 ∧
      magree sourceMem targetMem (nlive (Genv.globalenv program) stackBlock before.2) :=
  transfer_builtin_args_sound_gen (prog := program) hsenv hargs htransfer henv hmem hgenv hstack

private theorem canEvalBuiltinArgs {sourceGe targetGe : Senv.t}
    (hsenv : targetGe = sourceGe) {sourceRegs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {live : locset} {sp : Values.val}
    (hmem : magree sourceMem targetMem live)
    {args : List (AST.builtin_arg reg)} {values : List Values.val}
    (hargs : Events.eval_builtin_args sourceGe (fun r => sourceRegs#r) sp sourceMem args values) :
    ∃ targetValues,
      Events.eval_builtin_args targetGe (fun r => targetRegs#r) sp targetMem args targetValues := by
  subst targetGe
  induction hargs with
  | list_forall2_nil => exact ⟨[], .list_forall2_nil⟩
  | list_forall2_cons arg args value values harg hargs ih =>
      obtain ⟨targetValues, htargetArgs⟩ := ih
      have : ∃ v', eval_builtin_arg sourceGe (fun r => targetRegs#r) sp targetMem arg v' := by
        clear htargetArgs hargs
        induction harg with
        | eval_BA reg => exact ⟨_, .eval_BA reg⟩
        | eval_BA_int n => exact ⟨_, .eval_BA_int n⟩
        | eval_BA_long n => exact ⟨_, .eval_BA_long n⟩
        | eval_BA_float n => exact ⟨_, .eval_BA_float n⟩
        | eval_BA_single n => exact ⟨_, .eval_BA_single n⟩
        | eval_BA_loadstack chunk ofs value hload =>
            obtain ⟨targetValue, htarget⟩ := magree_loadv_exists hmem hload
            exact ⟨targetValue, .eval_BA_loadstack chunk ofs targetValue htarget⟩
        | eval_BA_addrstack ofs => exact ⟨_, .eval_BA_addrstack ofs⟩
        | eval_BA_loadglobal chunk id ofs value hload =>
            obtain ⟨targetValue, htarget⟩ := magree_loadv_exists hmem hload
            exact ⟨targetValue, .eval_BA_loadglobal chunk id ofs targetValue htarget⟩
        | eval_BA_addrglobal id ofs => exact ⟨_, .eval_BA_addrglobal id ofs⟩
        | eval_BA_splitlong hi lo vhi vlo hhi hlo ihHi ihLo =>
            obtain ⟨targetHi, htargetHi⟩ := ihHi
            obtain ⟨targetLo, htargetLo⟩ := ihLo
            exact ⟨_, .eval_BA_splitlong hi lo targetHi targetLo htargetHi htargetLo⟩
        | eval_BA_addptr left right vleft vright hleft hright ihLeft ihRight =>
            obtain ⟨targetLeft, htargetLeft⟩ := ihLeft
            obtain ⟨targetRight, htargetRight⟩ := ihRight
            exact ⟨_, .eval_BA_addptr left right targetLeft targetRight
              htargetLeft htargetRight⟩
      obtain ⟨targetValue, htargetArg⟩ := this
      exact ⟨_, .list_forall2_cons arg args targetValue targetValues htargetArg htargetArgs⟩

-- Lean: the register `0` (`positive = Nat`): `rs#0 <- v` is a no-op on both sides, and the value
-- of the source register set at `0` is its default value; either the updated register is positive
-- (P3) or that default value is `Vundef` (reachable states, see `StateDefault` below).
private theorem eagreeUpdateOr {source target : RTL.regset} {needs : nenv}
    {sourceValue targetValue : Values.val} {reg : reg}
    (hreg : 0 < reg ∨ source.default = .Vundef)
    (hvalue : vagree sourceValue targetValue (nreg needs reg))
    (henv : eagree source target (NE.set reg .Nothing needs)) :
    eagree (source.set reg sourceValue) (target.set reg targetValue) needs := by
  rcases Nat.eq_zero_or_pos reg with h0 | hpos
  · subst reg
    rcases hreg with h | hdef
    · exact absurd h (Nat.lt_irrefl 0)
    have hz : ∀ (v : Values.val) (rs : RTL.regset), rs.set 0 v = rs := by
      intro v rs
      have h0 : PTree.set 0 v rs.tree = rs.tree := by rw [PTree.set.eq_def]; simp
      simp [PMap.set, h0]
    rw [hz, hz]
    intro other
    by_cases heq : other = 0
    · subst other
      have e0 : source.get 0 = .Vundef := by
        have hz0 : PTree.get 0 source.tree = none := by cases source.tree <;> simp [PTree.get]
        simp [PMap.get, hz0, hdef]
      rw [e0]
      have hundef : ∀ w nv, vagree .Vundef w nv := by
        intro w nv; cases nv <;> simp [vagree]; exact .lessdef_undef _
      exact hundef _ _
    · simpa [ne_get_set_other heq] using henv other
  · exact eagree_update _ _ _ _ _ _ hpos hvalue henv

private theorem eagreeSetResult {source target : RTL.regset} {needs : nenv}
    {result : AST.builtin_res reg} {value targetValue : Values.val}
    (hpositive : (∀ r, result = .BR r → 0 < r) ∨ source.default = .Vundef)
    (hvalue : Values.Val.lessdef value targetValue)
    (h : eagree source target (kill_builtin_res result needs)) :
    eagree (regmap_setres result value source) (regmap_setres result targetValue target) needs := by
  cases result with
  | BR r => exact eagreeUpdateOr (hpositive.imp_left (· r rfl)) (vagree_lessdef _ _ _ hvalue) h
  | BR_none | BR_splitlong => simpa [regmap_setres, kill_builtin_res] using h

private theorem eagreeSetResultDead {source target : RTL.regset} {needs : nenv}
    {result : AST.builtin_res reg} {value : Values.val}
    (hdead : builtin_res_dead result needs = true)
    (h : eagree source target needs) :
    eagree (regmap_setres result value source) target needs := by
  cases result with
  | BR r =>
      simp only [builtin_res_dead] at hdead
      exact eagree_update_dead _ _ _ _ _ (is_dead_sound_1 _ hdead) h
  | BR_none | BR_splitlong => simp [builtin_res_dead] at hdead

private theorem eagreeSetResultUndef {source target : RTL.regset} {needs : nenv}
    {result : AST.builtin_res reg}
    (_hpositive : (∀ r, result = .BR r → 0 < r) ∨ source.default = .Vundef)
    (h : eagree source target needs) :
    eagree (regmap_setres result .Vundef source) target needs := by
  cases result with
  | BR r => exact eagree_set_undef _ _ _ _ h
  | BR_none | BR_splitlong => simpa [regmap_setres] using h

private theorem knownBuiltinCallLessdef {S : ExtSpec} {sourceGe targetGe : Senv.t}
    {name : String} {sig : AST.signature} {builtin : Builtins.builtin_function}
    {values targetValues : List Values.val} {sourceMem targetMem : Mem.mem}
    {trace : Events.trace} {value : Values.val}
    (hlookup : Builtins.lookup_builtin_function name sig = some builtin)
    (hcall : Events.external_call S (.EF_builtin name sig) sourceGe values sourceMem
      trace value sourceMem)
    (hvalues : Values.Val.lessdef_list values targetValues) :
    ∃ targetValue,
      Events.external_call S (.EF_builtin name sig) targetGe targetValues targetMem
        trace targetValue targetMem ∧ Values.Val.lessdef value targetValue := by
  simp only [Events.external_call, Events.builtin_or_external_sem, hlookup] at hcall ⊢
  cases hcall with
  | known_builtin_sem_intro _ _ hsem =>
      obtain ⟨targetValue, htargetSem, hvalue⟩ :=
        Builtins.builtin_function_sem_lessdef builtin _ _ _ hsem hvalues
      exact ⟨targetValue, .known_builtin_sem_intro _ _ _ htargetSem, hvalue⟩

private theorem annotCallLessdef {S : ExtSpec} {sourceGe targetGe : Senv.t}
    {kind : positive} {text : String} {types : List AST.typ}
    {values targetValues : List Values.val} {sourceMem targetMem : Mem.mem}
    {trace : Events.trace} {value : Values.val}
    (hsenv : targetGe = sourceGe)
    (hcall : Events.external_call S (.EF_annot kind text types) sourceGe values sourceMem
      trace value sourceMem)
    (hvalues : Values.Val.lessdef_list values targetValues) :
    ∃ targetValue,
      Events.external_call S (.EF_annot kind text types) targetGe targetValues targetMem
        trace targetValue targetMem ∧ Values.Val.lessdef value targetValue := by
  simp only [Events.external_call] at hcall ⊢
  cases hcall with
  | extcall_annot_sem_intro events hevents =>
      subst targetGe
      exact ⟨.Vundef, .extcall_annot_sem_intro targetValues targetMem events
        (Events.eventval_list_match_lessdef _ _ _ hevents _ hvalues), .lessdef_refl _⟩

private theorem annotValCallLessdef {S : ExtSpec} {sourceGe targetGe : Senv.t}
    {kind : positive} {text : String} {ty : AST.typ}
    {values targetValues : List Values.val} {sourceMem targetMem : Mem.mem}
    {trace : Events.trace} {value : Values.val}
    (hsenv : targetGe = sourceGe)
    (hcall : Events.external_call S (.EF_annot_val kind text ty) sourceGe values sourceMem
      trace value sourceMem)
    (hvalues : Values.Val.lessdef_list values targetValues) :
    ∃ targetValue,
      Events.external_call S (.EF_annot_val kind text ty) targetGe targetValues targetMem
        trace targetValue targetMem ∧ Values.Val.lessdef value targetValue := by
  simp only [Events.external_call] at hcall ⊢
  cases hcall with
  | extcall_annot_val_sem_intro value _ event hevent =>
      cases hvalues with
      | lessdef_list_cons hv htail =>
          cases htail
          subst targetGe
          exact ⟨_, .extcall_annot_val_sem_intro _ _ event
            (Events.eventval_match_lessdef _ _ _ _ hevent hv), hv⟩

private theorem debugCallLessdef {S : ExtSpec} {sourceGe targetGe : Senv.t}
    {kind : positive} {text : AST.ident} {types : List AST.typ}
    {values targetValues : List Values.val} {sourceMem targetMem : Mem.mem}
    {trace : Events.trace} {value : Values.val}
    (hcall : Events.external_call S (.EF_debug kind text types) sourceGe values sourceMem
      trace value sourceMem) :
    ∃ targetValue,
      Events.external_call S (.EF_debug kind text types) targetGe targetValues targetMem
        trace targetValue targetMem ∧ Values.Val.lessdef value targetValue := by
  simp only [Events.external_call] at hcall ⊢
  cases hcall
  exact ⟨.Vundef, .extcall_debug_sem_intro targetValues targetMem, .lessdef_refl _⟩

private theorem functionResultPositive {fn : RTL.function} (h : FunctionPositive fn)
    {pc : RTL.node} {instr : RTL.instruction}
    (hcode : fn.fn_code.get pc = some instr) {reg : reg}
    (hresult : RTL.instr_defs instr = some reg) : 0 < reg :=
  h.2 pc instr hcode reg hresult

private def transfFunction' (definitions : defmap) (approx : PMap VA.t)
    (analysis : PMap NA.t) (fn : RTL.function) : RTL.function :=
  { fn_sig := fn.fn_sig
    fn_params := fn.fn_params
    fn_stacksize := fn.fn_stacksize
    fn_code := fn.fn_code.map (transf_instr definitions approx analysis)
    fn_entrypoint := fn.fn_entrypoint }

private theorem transfFunctionSuccess {definitions : defmap} {romem : romem}
    {fn target : RTL.function}
    (htrans : Deadcode.transf_function definitions romem fn = .OK target) :
    ∃ analysis, analyze fn definitions (ValueAnalysis.analyze romem fn) = some analysis ∧
      target = transfFunction' definitions (ValueAnalysis.analyze romem fn) analysis fn := by
  unfold Deadcode.transf_function at htrans
  cases ha : analyze fn definitions (ValueAnalysis.analyze romem fn) with
  | none => simp [ha] at htrans
  | some analysis =>
      simp [ha] at htrans
      subst target
      exact ⟨analysis, rfl, rfl⟩


private theorem simulateInop (S : ExtSpec) {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hcode : fn.fn_code.get pc = some (.Inop succ)) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) Events.E0 targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ regs sourceMem)
        targetState := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  have henv' : eagree regs targetRegs needs := by
    simpa [transfer, hcode, hat] using henv
  have hmem' : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock memory) := by
    simpa [transfer, hcode, hat] using hmem
  have htcode := transfFunctionAt htrans hanalyze hcode
  refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
      targetRegs targetMem, ?_, ?_⟩
  · exact .exec_Inop _ _ _ _ _ _ _ (by simpa [transf_instr, hat] using htcode)
  · exact matchSuccStates hstacks hlink htrans hanalyze hcode
      (by simp [RTL.successors_instr]) hat henv' hmem'

private theorem listNthZMem {A : Type} {values : List A} {index : Int} {value : A}
    (h : list_nth_z values index = some value) : value ∈ values := by
  induction values generalizing index with
  | nil => simp [list_nth_z] at h
  | cons head tail ih =>
      simp only [list_nth_z] at h
      split at h
      · simp_all
      · exact List.mem_cons_of_mem head (ih h)

private theorem simulateJumptable (S : ExtSpec) {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {arg : reg} {table : List RTL.node} {index : I32}
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hcode : fn.fn_code.get pc = some (.Ijumptable arg table))
    (harg : regs.get arg = .Vint index)
    (hnth : list_nth_z table (Wrd.unsigned index) = some succ) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) Events.E0 targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ regs sourceMem)
        targetState := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  have henvTransfer : eagree regs targetRegs (add_need_all arg needs) := by
    simpa [transfer, hcode, hat] using henv
  have hmem' : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock memory) := by
    simpa [transfer, hcode, hat] using hmem
  have hargLess := (add_need_all_lessdef _ _ _ _ henvTransfer)
  have htargetArg : targetRegs.get arg = .Vint index := by
    exact (lessdefEqOfNeUndef hargLess (by simp [harg])).symm.trans harg
  have htcode := transfFunctionAt htrans hanalyze hcode
  refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
      targetRegs targetMem, ?_, ?_⟩
  · exact .exec_Ijumptable _ _ _ _ _ _ _ _ _ _
      (by simpa [transf_instr, hat] using htcode) htargetArg hnth
  · exact matchSuccStates hstacks hlink htrans hanalyze hcode
      (listNthZMem hnth) hat (add_need_all_eagree _ _ _ _ henvTransfer) hmem'

private def ConditionSoundHyp : Prop :=
  ∀ {condition : Op.condition} {args targetArgs : List Values.val} {sourceMem targetMem : Mem.mem}
    {result : Bool},
    (∀ b ofs kind permission, Mem.permb sourceMem b ofs kind permission = true →
      Mem.permb targetMem b ofs kind permission = true) →
    Op.eval_condition condition args sourceMem = some result →
    vagree_list args targetArgs (NeedOp.needs_of_condition condition) →
    Op.eval_condition condition targetArgs targetMem = some result

private theorem simulateCond (hcondSound : ConditionSoundHyp) (S : ExtSpec)
    {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc pc' yes no : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {condition : Op.condition} {args : List reg} {result : Bool}
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hcode : fn.fn_code.get pc = some (.Icond condition args yes no))
    (heval : Op.eval_condition condition (RTL.regs regs args) sourceMem = some result)
    (hnext : pc' = if result then yes else no) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) Events.E0 targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc' regs sourceMem)
        targetState := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  have htcode := transfFunctionAt htrans hanalyze hcode
  by_cases heq : yes = no
  · subst no
    have henv' : eagree regs targetRegs needs := by
      simpa [transfer, hcode, hat] using henv
    have hmem' : magree sourceMem targetMem
        (nlive (Genv.globalenv program) stackBlock memory) := by
      simpa [transfer, hcode, hat] using hmem
    have hpc : pc' = yes := by cases result <;> simpa using hnext
    refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) yes
        targetRegs targetMem, ?_, ?_⟩
    · exact .exec_Inop _ _ _ _ _ _ _
        (by simpa [transf_instr, hat] using htcode)
    · rw [hpc]
      exact matchSuccStates (pc' := yes) hstacks hlink htrans hanalyze hcode
        (by simp [RTL.successors_instr]) hat henv' hmem'
  · have henvTransfer : eagree regs targetRegs
        (add_needs args (NeedOp.needs_of_condition condition) needs) := by
      simpa [transfer, hcode, hat, heq] using henv
    have hmem' : magree sourceMem targetMem
        (nlive (Genv.globalenv program) stackBlock memory) := by
      simpa [transfer, hcode, hat, heq] using hmem
    have htargetEval : Op.eval_condition condition (RTL.regs targetRegs args) targetMem =
        some result :=
      hcondSound hmem'.perm heval (add_needs_vagree _ _ _ _ _ henvTransfer)
    refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc'
        targetRegs targetMem, ?_, ?_⟩
    · exact .exec_Icond _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa [transf_instr, hat, heq] using htcode) htargetEval hnext
    · have hsucc : pc' ∈ RTL.successors_instr (.Icond condition args yes no) := by
        rw [hnext]
        cases result <;> simp [RTL.successors_instr]
      exact matchSuccStates (pc' := pc') hstacks hlink htrans hanalyze
        hcode hsucc hat (add_needs_eagree _ _ _ _ _ henvTransfer) hmem'

private theorem simulateLoad (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {chunk : AST.memory_chunk} {addr : Op.addressing} {args : List reg} {dst : reg}
    {address value : Values.val}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hsound : ValueAnalysis.sound_state program
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs sourceMem))
    (hcode : fn.fn_code.get pc = some (.Iload chunk addr args dst succ))
    (heval : Op.eval_addressing (Genv.globalenv program) (.Vptr stackBlock Ptrofs.zero)
      addr (RTL.regs regs args) = some address)
    (hload : Mem.loadv chunk sourceMem address = some value) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) Events.E0 targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
          (regs.set dst value) sourceMem) targetState := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  let need := nreg needs dst
  have htcode := transfFunctionAt htrans hanalyze hcode
  have hdst : 0 < dst ∨ regs.default = .Vundef := by
    exact hpositive.imp_left fun h => functionResultPositive h hcode (by simp [RTL.instr_defs])
  by_cases hdead : is_dead need = true
  · have henv' : eagree regs targetRegs needs := by
      simpa [transfer, hcode, hat, need, hdead] using henv
    have hmem' : magree sourceMem targetMem
        (nlive (Genv.globalenv program) stackBlock memory) := by
      simpa [transfer, hcode, hat, need, hdead] using hmem
    refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
        targetRegs targetMem, ?_, ?_⟩
    · exact .exec_Inop _ _ _ _ _ _ _
        (by simpa [transf_instr, hat, need, hdead] using htcode)
    · apply matchSuccStates hstacks hlink htrans hanalyze hcode
        (by simp [RTL.successors_instr]) hat
      · apply eagree_update_dead _ _ _ _ _ (is_dead_sound_1 _ hdead)
        exact henv'
      · exact hmem'
  · by_cases hzero : is_int_zero need = true
    · have henvKilled : eagree regs targetRegs (kill dst needs) := by
        simpa [transfer, hcode, hat, need, hdead, hzero] using henv
      have hmem' : magree sourceMem targetMem
          (nlive (Genv.globalenv program) stackBlock memory) := by
        simpa [transfer, hcode, hat, need, hdead, hzero] using hmem
      let zeroValue : Values.val := .Vint 0
      refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
          (targetRegs.set dst zeroValue) targetMem, ?_, ?_⟩
      · apply step.exec_Iop
        · simpa [transf_instr, hat, need, hdead, hzero] using htcode
        · simp [zeroValue, Op.eval_operation, Int.zero, Wrd.zero]
      · apply matchSuccStates hstacks hlink htrans hanalyze hcode
          (by simp [RTL.successors_instr]) hat
        · apply eagreeUpdateOr hdst
          · have hneed := is_int_zero_sound _ hzero
            change vagree value zeroValue need
            rw [hneed]
            cases value <;> first | exact iagree_zero _ _ | simp [vagree, iagree, zeroValue]
          · exact henvKilled
        · exact hmem'
    · have henvTransfer : eagree regs targetRegs
          (add_needs_all args (kill dst needs)) := by
        simpa [transfer, hcode, hat, need, hdead, hzero] using henv
      have hmemTransfer : magree sourceMem targetMem
          (nlive (Genv.globalenv program) stackBlock
            (nmem_add memory (ValueAnalysis.aaddressing
              ((ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn).get pc)
              addr args) (size_chunk chunk))) := by
        simpa [transfer, hcode, hat, need, hdead, hzero] using hmem
      obtain ⟨targetAddress, htargetAddressSource, haddressLess⟩ :=
        Op.eval_addressing_lessdef _ _ _ _ _ _ (((add_needs_all_lessdef _ _ _ _ henvTransfer))) heval
      have htargetAddress : Op.eval_addressing (Genv.globalenv targetProgram)
          (.Vptr stackBlock Ptrofs.zero) addr (RTL.regs targetRegs args) =
          some targetAddress := by
        rw [Op.eval_addressing_preserved (symbols_preserved hprog)]
        exact htargetAddressSource
      cases address with
      | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
          simp [Mem.loadv] at hload
      | Vptr block ofs =>
          have htargetAddressEq : targetAddress = .Vptr block ofs :=
            (lessdefEqOfNeUndef haddressLess (by simp)).symm
          subst targetAddress
          obtain ⟨bc, hpointer, hgenv, hstack⟩ :=
            ValueAnalysis.aaddressing_sound cu program _ _ _ _ _ _ _ _ _ _ hsound hlink heval
          obtain ⟨targetValue, htargetLoad, hvalueLess⟩ :=
            hmemTransfer.load hload (by
              intro i hlo hhi
              exact nlive_add _ _ _ _ _ _ _ _ _ hgenv hstack
                hpointer ⟨hlo, hhi⟩)
          refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
              (targetRegs.set dst targetValue) targetMem, ?_, ?_⟩
          · exact .exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simpa [transf_instr, hat, need, hdead, hzero] using htcode)
              htargetAddress htargetLoad
          · apply matchSuccStates hstacks hlink htrans hanalyze hcode
              (by simp [RTL.successors_instr]) hat
            · apply eagreeUpdateOr hdst
              · exact vagree_lessdef _ _ _ hvalueLess
              · exact add_needs_all_eagree _ _ _ _ henvTransfer
            · exact hmemTransfer.monotone (fun b i hlive => incl_nmem_add _ _ _ _ _ _ _ hlive)

private def OperationSoundHyp : Prop :=
  ∀ {F V : Type} {g : Genv.t F V} {sp : Values.block} {op : Op.operation}
    {args targetArgs : List Values.val} {sourceMem targetMem : Mem.mem}
    {value : Values.val} {need : nval},
    (∀ b ofs kind permission, Mem.permb sourceMem b ofs kind permission = true →
      Mem.permb targetMem b ofs kind permission = true) →
    Op.eval_operation g (.Vptr sp Ptrofs.zero) op args sourceMem = some value →
    vagree_list args targetArgs (NeedOp.needs_of_operation op need) →
    need ≠ .Nothing →
    ∃ targetValue, Op.eval_operation g (.Vptr sp Ptrofs.zero) op targetArgs targetMem = some targetValue ∧
      vagree value targetValue need

private def RedundantSoundHyp : Prop :=
  ∀ {F V : Type} {g : Genv.t F V} {sp : Values.block} {op : Op.operation}
    {sourceHead targetHead value : Values.val} {sourceTail targetTail : List Values.val}
    {sourceMem : Mem.mem} {need : nval},
    NeedOp.operation_is_redundant op need = true →
    Op.eval_operation g (.Vptr sp Ptrofs.zero) op (sourceHead :: sourceTail) sourceMem = some value →
    vagree_list (sourceHead :: sourceTail) (targetHead :: targetTail)
      (NeedOp.needs_of_operation op need) →
    vagree value targetHead need

private theorem simulateOp (hopSound : OperationSoundHyp)
    (hredundantSound : RedundantSoundHyp) (S : ExtSpec)
    {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {op : Op.operation} {args : List reg} {dst : reg} {value : Values.val}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hcode : fn.fn_code.get pc = some (.Iop op args dst succ))
    (heval : Op.eval_operation (Genv.globalenv program) (.Vptr stackBlock Ptrofs.zero)
      op (RTL.regs regs args) sourceMem = some value) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) Events.E0 targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
          (regs.set dst value) sourceMem) targetState := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  let need := nreg needs dst
  have htcode := transfFunctionAt htrans hanalyze hcode
  have hdst : 0 < dst ∨ regs.default = .Vundef := by
    exact hpositive.imp_left fun h => functionResultPositive h hcode (by simp [RTL.instr_defs])
  by_cases hdead : is_dead need = true
  · have henv' : eagree regs targetRegs needs := by
      simpa [transfer, hcode, hat, need, hdead] using henv
    have hmem' : magree sourceMem targetMem
        (nlive (Genv.globalenv program) stackBlock memory) := by
      simpa [transfer, hcode, hat, need, hdead] using hmem
    refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
        targetRegs targetMem, ?_, ?_⟩
    · exact .exec_Inop _ _ _ _ _ _ _
        (by simpa [transf_instr, hat, need, hdead] using htcode)
    · apply matchSuccStates hstacks hlink htrans hanalyze hcode
          (by simp [RTL.successors_instr]) hat
      · exact eagree_update_dead _ _ _ _ _ (is_dead_sound_1 _ hdead) henv'
      · exact hmem'
  · by_cases hzero : is_int_zero need = true
    · have henvKilled : eagree regs targetRegs (kill dst needs) := by
        simpa [transfer, hcode, hat, need, hdead, hzero] using henv
      have hmem' : magree sourceMem targetMem
          (nlive (Genv.globalenv program) stackBlock memory) := by
        simpa [transfer, hcode, hat, need, hdead, hzero] using hmem
      refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
          (targetRegs.set dst (.Vint 0)) targetMem, ?_, ?_⟩
      · apply step.exec_Iop
        · simpa [transf_instr, hat, need, hdead, hzero] using htcode
        · simp [Op.eval_operation, Int.zero, Wrd.zero]
      · apply matchSuccStates hstacks hlink htrans hanalyze hcode
            (by simp [RTL.successors_instr]) hat
        · apply eagreeUpdateOr hdst
          · have hneed := is_int_zero_sound _ hzero
            change vagree value (.Vint 0) need
            rw [hneed]
            cases value <;> first | exact iagree_zero _ _ | simp [vagree, iagree]
          · exact henvKilled
        · exact hmem'
    · have henvTransfer : eagree regs targetRegs
          (add_needs args (NeedOp.needs_of_operation op need) (kill dst needs)) := by
        simpa [transfer, hcode, hat, need, hdead, hzero] using henv
      have hmem' : magree sourceMem targetMem
          (nlive (Genv.globalenv program) stackBlock memory) := by
        simpa [transfer, hcode, hat, need, hdead, hzero] using hmem
      have hargsAgree := add_needs_vagree _ _ _ _ _ henvTransfer
      have hne : need ≠ .Nothing := is_dead_sound_2 _ (by simpa using hdead)
      by_cases hredundant : NeedOp.operation_is_redundant op need = true
      · cases args with
        | nil =>
            obtain ⟨targetValue, htargetEvalSource, hvalueAgree⟩ :=
              hopSound hmem'.perm heval hargsAgree hne
            have htargetEval : Op.eval_operation (Genv.globalenv targetProgram)
                (.Vptr stackBlock Ptrofs.zero) op (RTL.regs targetRegs []) targetMem =
                some targetValue := by
              rw [Op.eval_operation_preserved (symbols_preserved hprog)]
              exact htargetEvalSource
            refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
                (targetRegs.set dst targetValue) targetMem, ?_, ?_⟩
            · exact .exec_Iop _ _ _ _ _ _ _ _ _ _ _
                (by simpa [transf_instr, hat, need, hdead, hzero, hredundant]
                  using htcode) htargetEval
            · apply matchSuccStates hstacks hlink htrans hanalyze hcode
                  (by simp [RTL.successors_instr]) hat
              · exact eagreeUpdateOr hdst hvalueAgree (add_needs_eagree _ _ _ _ _ henvTransfer)
              · exact hmem'
        | cons arg tail =>
            have hvalueAgree : vagree value (targetRegs.get arg) need := by
              exact hredundantSound hredundant heval hargsAgree
            refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
                (targetRegs.set dst (targetRegs.get arg)) targetMem, ?_, ?_⟩
            · apply step.exec_Iop
              · simpa [transf_instr, hat, need, hdead, hzero, hredundant] using htcode
              · simp [Op.eval_operation, RTL.regs]
            · apply matchSuccStates hstacks hlink htrans hanalyze hcode
                  (by simp [RTL.successors_instr]) hat
              · exact eagreeUpdateOr hdst hvalueAgree (add_needs_eagree _ _ _ _ _ henvTransfer)
              · exact hmem'
      · obtain ⟨targetValue, htargetEvalSource, hvalueAgree⟩ :=
            hopSound hmem'.perm heval hargsAgree hne
        have htargetEval : Op.eval_operation (Genv.globalenv targetProgram)
            (.Vptr stackBlock Ptrofs.zero) op (RTL.regs targetRegs args) targetMem =
            some targetValue := by
          rw [Op.eval_operation_preserved (symbols_preserved hprog)]
          exact htargetEvalSource
        refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
            (targetRegs.set dst targetValue) targetMem, ?_, ?_⟩
        · exact .exec_Iop _ _ _ _ _ _ _ _ _ _ _
            (by simpa [transf_instr, hat, need, hdead, hzero, hredundant] using htcode)
            htargetEval
        · apply matchSuccStates hstacks hlink htrans hanalyze hcode
              (by simp [RTL.successors_instr]) hat
          · exact eagreeUpdateOr hdst hvalueAgree (add_needs_eagree _ _ _ _ _ henvTransfer)
          · exact hmem'

private theorem simulateStore (S : ExtSpec)
    {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem sourceMem' : Mem.mem} {analysis : PMap NA.t}
    {chunk : AST.memory_chunk} {addr : Op.addressing} {args : List reg} {src : reg}
    {address : Values.val}
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hsound : ValueAnalysis.sound_state program
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs sourceMem))
    (hcode : fn.fn_code.get pc = some (.Istore chunk addr args src succ))
    (heval : Op.eval_addressing (Genv.globalenv program) (.Vptr stackBlock Ptrofs.zero)
      addr (RTL.regs regs args) = some address)
    (hstore : Mem.storev chunk sourceMem address (regs.get src) = some sourceMem') :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) Events.E0 targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ regs sourceMem')
        targetState := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  let pointer := ValueAnalysis.aaddressing
    ((ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn).get pc) addr args
  have htcode := transfFunctionAt htrans hanalyze hcode
  cases address with
  | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
      simp [Mem.storev] at hstore
  | Vptr block ofs =>
      obtain ⟨bc, hpointer, hgenv, hstack⟩ :=
        ValueAnalysis.aaddressing_sound cu program _ _ _ _ _ _ _ _ _ _ hsound hlink heval
      have hpointer' : pmatch bc block ofs pointer := by
        simpa [pointer] using hpointer
      by_cases hcontains : nmem_contains memory pointer (size_chunk chunk) = true
      · have henvTransfer : eagree regs targetRegs
            (add_needs_all args (add_need src (store_argument chunk) needs)) := by
          simpa [transfer, hcode, hat, pointer, hcontains] using henv
        have hmemTransfer : magree sourceMem targetMem
            (nlive (Genv.globalenv program) stackBlock
              (nmem_remove memory pointer (size_chunk chunk))) := by
          simpa [transfer, hcode, hat, pointer, hcontains] using hmem
        obtain ⟨targetAddress, htargetAddressSource, haddressLess⟩ :=
          Op.eval_addressing_lessdef _ _ _ _ _ _ (((add_needs_all_lessdef _ _ _ _ henvTransfer))) heval
        have htargetAddressEq : targetAddress = .Vptr block ofs :=
          (lessdefEqOfNeUndef haddressLess (by simp)).symm
        subst targetAddress
        have htargetAddress : Op.eval_addressing (Genv.globalenv targetProgram)
            (.Vptr stackBlock Ptrofs.zero) addr (RTL.regs targetRegs args) =
            some (.Vptr block ofs) := by
          rw [Op.eval_addressing_preserved (symbols_preserved hprog)]
          exact htargetAddressSource
        have hsrcAgree : vagree (regs.get src) (targetRegs.get src)
            (store_argument chunk) := by
          exact add_need_vagree _ _ _ _ _ (add_needs_all_eagree _ _ _ _ henvTransfer)
        obtain ⟨targetMem', htargetStore, hmem'⟩ :=
          hmemTransfer.storeParallelOfEncode hstore
            (store_argument_sound _ _ _ hsrcAgree) (by
              intro liveBlock index hlive houtside
              exact nlive_remove _ _ _ _ _ _ _ _ _ _ hgenv hstack hpointer' hlive houtside)
        refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
            targetRegs targetMem', ?_, ?_⟩
        · exact .exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simpa [transf_instr, hat, pointer, hcontains] using htcode)
            htargetAddress htargetStore
        · exact matchSuccStates hstacks hlink htrans hanalyze hcode
            (by simp [RTL.successors_instr]) hat
            (add_need_eagree _ _ _ _ _ (add_needs_all_eagree _ _ _ _ henvTransfer)) hmem'
      · have hcontainsFalse : nmem_contains memory pointer (size_chunk chunk) = false := by
          cases hc : nmem_contains memory pointer (size_chunk chunk) <;> simp_all
        have henv' : eagree regs targetRegs needs := by
          simpa [transfer, hcode, hat, pointer, hcontainsFalse] using henv
        have hmem' : magree sourceMem targetMem
            (nlive (Genv.globalenv program) stackBlock memory) := by
          simpa [transfer, hcode, hat, pointer, hcontainsFalse] using hmem
        have hmemAfter : magree sourceMem' targetMem
            (nlive (Genv.globalenv program) stackBlock memory) := by
          apply hmem'.storeLeft hstore
          intro index hlo hhi
          exact nlive_contains _ _ _ _ _ _ _ _ _ hgenv hstack hpointer' hcontainsFalse ⟨hlo, hhi⟩
        refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
            targetRegs targetMem, ?_, ?_⟩
        · exact .exec_Inop _ _ _ _ _ _ _
            (by simpa [transf_instr, hat, pointer, hcontainsFalse] using htcode)
        · exact matchSuccStates hstacks hlink htrans hanalyze hcode
            (by simp [RTL.successors_instr]) hat henv' hmemAfter

private theorem simulateTailcall (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem sourceMem' : Mem.mem} {analysis : PMap NA.t}
    {sig : AST.signature} {callee : Sum reg AST.ident} {args : List reg} {fd : RTL.fundef}
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hcode : fn.fn_code.get pc = some (.Itailcall sig callee args))
    (hfind : RTL.find_function (Genv.globalenv program) callee regs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hfree : Mem.free sourceMem stackBlock 0 fn.fn_stacksize = some sourceMem') :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) Events.E0 targetState ∧
      match_states program (.Callstate stack fd (RTL.regs regs args) sourceMem')
        targetState := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  have henvTransfer : eagree regs targetRegs
      (add_needs_all args (add_ros_need_all callee NE.bot)) := by
    simpa [transfer, hcode, hat] using henv
  have hmemTransfer : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (nmem_dead_stack fn.fn_stacksize)) := by
    simpa [transfer, hcode, hat] using hmem
  have hcalleeAgree : eagree regs targetRegs (add_ros_need_all callee NE.bot) :=
    add_needs_all_eagree _ _ _ _ henvTransfer
  obtain ⟨cu', targetFd, htargetFind, htargetTrans, hlink'⟩ :=
    find_function_translated hprog _ _ _ _ _ hfind hcalleeAgree
  obtain ⟨targetMem', htargetFree, hmemAfter⟩ :=
    hmemTransfer.free (after := nlive (Genv.globalenv program) stackBlock nmem_all)
      hfree (by
      intro block index _ houtside
      apply nlive_dead_stack (Genv.globalenv program) stackBlock fn.fn_stacksize block index
      rcases houtside with hne | hlo | hhi
      · exact Or.inl hne
      · exact Or.inr (by omega)
      · exact Or.inr (by omega))
  have htcode := transfFunctionAt htrans hanalyze hcode
  refine ⟨.Callstate targetStack targetFd (RTL.regs targetRegs args) targetMem', ?_, ?_⟩
  · apply step.exec_Itailcall
    · simpa [transf_instr, hat] using htcode
    · exact htargetFind
    · rw [sig_function_translated _ _ _ _ htargetTrans]
      exact hsig
    · rw [stacksize_translated _ _ _ _ htrans]
      exact htargetFree
  · exact match_states.match_call_states
      hstacks hlink' htargetTrans (((add_needs_all_lessdef _ _ _ _ henvTransfer)))
      (magree_extends _ _ _ (nlive_all _ _) hmemAfter)

private theorem simulateReturn (S : ExtSpec) {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem sourceMem' : Mem.mem} {analysis : PMap NA.t}
    {result : Option reg}
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hcode : fn.fn_code.get pc = some (.Ireturn result))
    (hfree : Mem.free sourceMem stackBlock 0 fn.fn_stacksize = some sourceMem') :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) Events.E0 targetState ∧
      match_states program
        (.Returnstate stack (regmap_optget result .Vundef regs) sourceMem')
        targetState := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  have henvTransfer : eagree regs targetRegs (add_opt_need_all result needs) := by
    simpa [transfer, hcode, hat] using henv
  have hmemTransfer : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (nmem_dead_stack fn.fn_stacksize)) := by
    simpa [transfer, hcode, hat] using hmem
  obtain ⟨targetMem', htargetFree, hmemAfter⟩ :=
    hmemTransfer.free (after := nlive (Genv.globalenv program) stackBlock nmem_all)
      hfree (by
        intro block index _ houtside
        apply nlive_dead_stack (Genv.globalenv program) stackBlock fn.fn_stacksize block index
        rcases houtside with hne | hlo | hhi
        · exact Or.inl hne
        · exact Or.inr (by omega)
        · exact Or.inr (by omega))
  have hresult : Values.Val.lessdef (regmap_optget result .Vundef regs)
      (regmap_optget result .Vundef targetRegs) := by
    cases result with
    | none => exact .lessdef_refl _
    | some reg => exact (add_need_all_lessdef _ _ _ _ henvTransfer)
  have htcode := transfFunctionAt htrans hanalyze hcode
  refine ⟨.Returnstate targetStack (regmap_optget result .Vundef targetRegs)
      targetMem', ?_, ?_⟩
  · apply step.exec_Ireturn
    · simpa [transf_instr, hat] using htcode
    · rw [stacksize_translated _ _ _ _ htrans]
      exact htargetFree
  · exact match_states.match_return_states hstacks hresult
      (magree_extends _ _ _ (nlive_all _ _) hmemAfter)

private theorem simulateCallDefault (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {sig : AST.signature} {callee : Sum reg AST.ident} {args : List reg} {dst : reg}
    {fd : RTL.fundef}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hcode : fn.fn_code.get pc = some (.Icall sig callee args dst succ))
    (hfind : RTL.find_function (Genv.globalenv program) callee regs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hknown : is_known_runtime_function (prog_defmap cu) callee = none) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) Events.E0 targetState ∧
      match_states program
        (.Callstate (⟨dst, fn, .Vptr stackBlock Ptrofs.zero, succ, regs⟩ :: stack)
          fd (RTL.regs regs args) sourceMem) targetState := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  have henvTransfer : eagree regs targetRegs
      (add_needs_all args (add_ros_need_all callee (kill dst needs))) := by
    simpa [transfer, hcode, hat, hknown] using henv
  have hmemTransfer : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock nmem_all) := by
    simpa [transfer, hcode, hat, hknown] using hmem
  have hcalleeAgree : eagree regs targetRegs
      (add_ros_need_all callee (kill dst needs)) := add_needs_all_eagree _ _ _ _ henvTransfer
  obtain ⟨cu', targetFd, htargetFind, htargetTrans, hlink'⟩ :=
    find_function_translated hprog _ _ _ _ _ hfind hcalleeAgree
  have hdst : 0 < dst ∨ regs.default = .Vundef := by
    exact hpositive.imp_left fun h => functionResultPositive h hcode (by simp [RTL.instr_defs])
  have htcode := transfFunctionAt htrans hanalyze hcode
  refine ⟨.Callstate (⟨dst, targetFn, .Vptr stackBlock Ptrofs.zero, succ,
      targetRegs⟩ :: targetStack) targetFd (RTL.regs targetRegs args) targetMem, ?_, ?_⟩
  · exact .exec_Icall _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa [transf_instr, hat, hknown] using htcode) htargetFind
      (by rw [sig_function_translated _ _ _ _ htargetTrans]; exact hsig)
  · apply match_states.match_call_states
    · exact .list_forall2_cons _ _ _ _ (match_stackframes.match_stackframes_intro (pc := succ) hlink htrans hanalyze (by
          intro value targetValue hvalue
          have hafter : eagree (regs.set dst value) (targetRegs.set dst targetValue)
              needs := eagreeUpdateOr hdst (vagree_lessdef _ _ _ hvalue) (by
                exact add_ros_need_eagree _ _ _ _ (add_needs_all_eagree _ _ _ _ henvTransfer))
          have hge : NA.ge (analysis.get pc)
              (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
                (ValueAnalysis.romem_for cu) fn) succ (analysis.get succ)) :=
            analyze_successors cu fn _ pc _ succ hanalyze hcode
              (by simp [RTL.successors_instr])
          rw [hat] at hge
          exact eagree_ge _ _ _ _ hafter hge.1)) hstacks
    · exact hlink'
    · exact htargetTrans
    · exact ((add_needs_all_lessdef _ _ _ _ henvTransfer))
    · exact (magree_extends _ _ _ (nlive_all _ _) hmemTransfer)

private theorem simulateCallKnown (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {sig : AST.signature} {callee : Sum reg AST.ident} {args : List reg} {dst : reg}
    {fd : RTL.fundef} {builtin : Builtins.builtin_function}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hcode : fn.fn_code.get pc = some (.Icall sig callee args dst succ))
    (hfind : RTL.find_function (Genv.globalenv program) callee regs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hknown : is_known_runtime_function (prog_defmap cu) callee = some builtin) :
    ∃ targetState,
      Smallstep.plus (RTL.step S) (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) Events.E0 targetState ∧
      Smallstep.eventually (RTL.step S) final_state (Genv.globalenv program) 2
        (.Callstate (⟨dst, fn, .Vptr stackBlock Ptrofs.zero, succ, regs⟩ :: stack)
          fd (RTL.regs regs args) sourceMem)
        (fun sourceState => match_states program sourceState targetState) := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  obtain ⟨name, runtimeSig, rfl, hlookup⟩ :=
    RTL.is_known_runtime_function_sound cu program _ _ _ _ hknown hlink hfind
  have hknown' : is_known_runtime_function (prog_defmap cu) callee = some builtin := hknown
  have hdst : 0 < dst ∨ regs.default = .Vundef := by
    exact hpositive.imp_left fun h => functionResultPositive h hcode (by simp [RTL.instr_defs])
  have htcode := transfFunctionAt htrans hanalyze hcode
  have heventually (targetState : RTL.state)
      (hfinish : ∀ resultValue,
        Builtins.builtin_function_sem builtin (RTL.regs regs args) = some resultValue →
        match_states program
          (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
            (regs.set dst resultValue) sourceMem) targetState) :
      Smallstep.eventually (RTL.step S) final_state (Genv.globalenv program) 2
        (.Callstate (⟨dst, fn, .Vptr stackBlock Ptrofs.zero, succ, regs⟩ :: stack)
          (.External (.EF_runtime name runtimeSig)) (RTL.regs regs args) sourceMem)
        (fun sourceState => match_states program sourceState targetState) := by
    apply Smallstep.eventually_later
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
          | known_builtin_sem_intro resultValue callMem hsem =>
              apply Smallstep.eventually_later
              · intro result hfinal
                cases hfinal
              · intro trace state hreturn
                cases hreturn
                rfl
              · intro trace state hreturn
                cases hreturn with
                | exec_return => exact .eventually_now (hfinish callResult hsem)
  by_cases hdead : is_dead (nreg needs dst) = true
  · have henv' : eagree regs targetRegs needs := by
      simpa [transfer, hcode, hat, hknown', hdead] using henv
    have hmem' : magree sourceMem targetMem
        (nlive (Genv.globalenv program) stackBlock memory) := by
      simpa [transfer, hcode, hat, hknown', hdead] using hmem
    let targetState := state.State targetStack targetFn
      (.Vptr stackBlock Ptrofs.zero) succ targetRegs targetMem
    refine ⟨targetState, Smallstep.plus_one _ _ _ _ (.exec_Inop _ _ _ _ _ _ _
      (by simpa [transf_instr, hat, hknown', hdead] using htcode)), ?_⟩
    apply heventually targetState
    intro resultValue _
    apply matchSuccStates hstacks hlink htrans hanalyze hcode
      (by simp [RTL.successors_instr]) hat
    · exact eagree_update_dead _ _ _ _ _ (is_dead_sound_1 _ hdead) henv'
    · exact hmem'
  · have henvTransfer : eagree regs targetRegs
        (add_needs_all args (add_ros_need_all callee (kill dst needs))) := by
      simpa [transfer, hcode, hat, hknown', hdead] using henv
    have hmem' : magree sourceMem targetMem
        (nlive (Genv.globalenv program) stackBlock memory) := by
      simpa [transfer, hcode, hat, hknown', hdead] using hmem
    have hcalleeAgree := add_needs_all_eagree _ _ _ _ henvTransfer
    obtain ⟨cu', targetFd, htargetFind, htargetTrans, hlink'⟩ :=
      find_function_translated hprog _ _ _ _ _ hfind hcalleeAgree
    have htargetFd : targetFd = .External (.EF_runtime name runtimeSig) := by
      simpa [Deadcode.transf_fundef, AST.transf_partial_fundef] using htargetTrans.symm
    subst targetFd
    have hargsLess := ((add_needs_all_lessdef _ _ _ _ henvTransfer))
    cases hsem : Builtins.builtin_function_sem builtin (RTL.regs regs args) with
    | none =>
        let targetCall := state.Callstate
          (⟨dst, targetFn, .Vptr stackBlock Ptrofs.zero, succ, targetRegs⟩ :: targetStack)
          (.External (.EF_runtime name runtimeSig)) (RTL.regs targetRegs args) targetMem
        refine ⟨targetCall, Smallstep.plus_one _ _ _ _ (.exec_Icall _ _ _ _ _ _ _ _ _ _ _ _
          (by simpa [transf_instr, hat, hknown', hdead] using htcode) htargetFind
          (by simpa [sig_function_translated _ _ _ _ htargetTrans] using hsig)), ?_⟩
        apply heventually targetCall
        intro resultValue hresult
        rw [hsem] at hresult
        contradiction
    | some resultValue =>
        obtain ⟨targetValue, htargetSem, hvalueInject⟩ :=
          Builtins.builtin_function_sem_lessdef builtin _ _ _ hsem hargsLess
        let targetState := state.State targetStack targetFn
          (.Vptr stackBlock Ptrofs.zero) succ (targetRegs.set dst targetValue) targetMem
        let targetFrame : RTL.stackframe :=
          ⟨dst, targetFn, .Vptr stackBlock Ptrofs.zero, succ, targetRegs⟩
        have hstepCall : RTL.step S (Genv.globalenv targetProgram)
            (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
              targetRegs targetMem) Events.E0
            (.Callstate (targetFrame :: targetStack)
              (.External (.EF_runtime name runtimeSig))
              (RTL.regs targetRegs args) targetMem) := by
          exact .exec_Icall _ _ _ _ _ _ _ _ _ _ _ _
            (by simpa [transf_instr, hat, hknown', hdead] using htcode) htargetFind
            (by simpa [sig_function_translated _ _ _ _ htargetTrans] using hsig)
        have hstepBuiltin : RTL.step S (Genv.globalenv targetProgram)
            (.Callstate (targetFrame :: targetStack)
              (.External (.EF_runtime name runtimeSig))
              (RTL.regs targetRegs args) targetMem) Events.E0
            (.Returnstate (targetFrame :: targetStack) targetValue targetMem) := by
          apply step.exec_function_external
          simp only [Events.external_call, Events.builtin_or_external_sem, hlookup]
          exact .known_builtin_sem_intro _ _ _ htargetSem
        have hstepReturn : RTL.step S (Genv.globalenv targetProgram)
            (.Returnstate (targetFrame :: targetStack) targetValue targetMem)
            Events.E0 targetState := by
          exact .exec_return _ _ _ _ _ _ _ _
        refine ⟨targetState, Smallstep.plus_three _ _ _ _ _ _ _ _ _ hstepCall hstepBuiltin hstepReturn rfl, ?_⟩
        apply heventually targetState
        intro sourceValue hsourceSem
        rw [hsem] at hsourceSem
        cases hsourceSem
        apply matchSuccStates hstacks hlink htrans hanalyze hcode
          (by simp [RTL.successors_instr]) hat
        · exact eagreeUpdateOr hdst (vagree_lessdef _ _ _ hvalueInject)
            (add_ros_need_eagree _ _ _ _ (add_needs_all_eagree _ _ _ _ henvTransfer))
        · exact hmem'

private theorem simulateInternal (S : ExtSpec) {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {args targetArgs : List Values.val} {sourceMem sourceMem' targetMem : Mem.mem}
    {stackBlock : Values.block}
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_fundef (prog_defmap cu) (ValueAnalysis.romem_for cu)
      (.Internal fn) = .OK (.Internal targetFn))
    (hvalues : Values.Val.lessdef_list args targetArgs)
    (hmem : Mem.«extends» sourceMem targetMem)
    (htypes : Values.Val.has_argtype_list args fn.fn_sig.sig_args)
    (halloc : Mem.alloc sourceMem 0 fn.fn_stacksize = (sourceMem', stackBlock)) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.Callstate targetStack (.Internal targetFn) targetArgs targetMem) Events.E0 targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) fn.fn_entrypoint
          (RTL.init_regs args fn.fn_params) sourceMem') targetState := by
  simp only [Deadcode.transf_fundef, AST.transf_partial_fundef, Errors.res.map, Errors.bind] at htrans
  cases ht : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn with
  | Error message => simp [ht] at htrans
  | OK transformed =>
      rw [ht] at htrans
      simp at htrans
      subst targetFn
      obtain ⟨analysis, hanalyze, htarget⟩ := transfFunctionSuccess ht
      subst transformed
      obtain ⟨targetMem', htargetAlloc, hmem'⟩ :=
        Mem.alloc_extends _ _ _ _ _ _ _ _ hmem halloc (Int.le_refl _) (Int.le_refl _)
      have hblock : stackBlock = sourceMem.nextblock := by
        have hb := congrArg Prod.snd halloc
        simpa only [Mem.alloc] using hb.symm
      have : 0 < stackBlock := by
        rw [hblock]
        exact sourceMem.nextblock_pos
      refine ⟨.State targetStack
          (transfFunction' (prog_defmap cu)
            (ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn) analysis fn)
          (.Vptr stackBlock Ptrofs.zero) fn.fn_entrypoint
          (RTL.init_regs targetArgs fn.fn_params) targetMem', ?_, ?_⟩
      · exact .exec_function_internal _ _ _ _ _ _
          (Values.Val.has_argtype_list_lessdef _ _ _ htypes hvalues) (by simpa [transfFunction'] using htargetAlloc)
      · exact .match_regular_states hstacks hlink ht hanalyze
          (eagree_init_regs _ _ _ _ (hvalues))
          (mextends_agree _ _ _ hmem')

/-- Common case for builtins whose transfer requests all argument values and
all memory.  The specialized volatile and memcpy cases refine this lemma's
memory reasoning. -/
private theorem simulateBuiltinDefault (S : ExtSpec) (hS : S.Properties)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem sourceMem' : Mem.mem} {analysis : PMap NA.t}
    {ef : AST.external_function} {args : List (AST.builtin_arg reg)} {result : AST.builtin_res reg}
    {values : List Values.val} {trace : Events.trace} {value : Values.val}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hsound : ValueAnalysis.sound_state program
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs sourceMem))
    (hcode : fn.fn_code.get pc = some (.Ibuiltin ef args result succ))
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get
      (.Vptr stackBlock Ptrofs.zero) sourceMem args values)
    (hcall : Events.external_call S ef (Genv.globalenv program)
      values sourceMem trace value sourceMem')
    (htransferArgs : transfer_builtin_args (kill_builtin_res result
      (analysis.get pc).1, nmem_all) args =
        transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc))
    (hunchanged : transf_instr (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) analysis pc
        (.Ibuiltin ef args result succ) = .Ibuiltin ef args result succ) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) trace targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
          (regmap_setres result value regs) sourceMem') targetState := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  rcases sound_regular_inv hsound hlink with
    ⟨bc, ae, am, han, hva, hma, hgenv, hstack⟩
  obtain ⟨targetValues, htargetArgs, hvalues, henvKilled, hmemAll⟩ :=
    transferBuiltinArgsSound (senv_preserved_eq hprog) hargs htransferArgs henv hmem
      hgenv hstack
  have henvKilled' : eagree regs targetRegs (kill_builtin_res result needs) := by
    simpa [hat] using henvKilled
  obtain ⟨targetValue, targetMem', htargetCall, hvalue, hmem'⟩ :=
    Events.external_call_mem_extends_props S hS ef _ _ _ _ _ _ _ _ hcall
      (magree_extends _ _ _ (nlive_all _ _) hmemAll) hvalues
  have htargetCall' : Events.external_call S ef (Genv.globalenv targetProgram)
      targetValues targetMem trace targetValue targetMem' := by
    rw [senv_preserved_eq hprog]
    exact htargetCall
  have hresultPositive : (∀ reg, result = .BR reg → 0 < reg) ∨ regs.default = .Vundef := by
    refine hpositive.imp_left fun hpositive => ?_
    intro reg hres
    apply functionResultPositive hpositive hcode
    subst result
    simp [RTL.instr_defs]
  have htcode := transfFunctionAt htrans hanalyze hcode
  refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
      (regmap_setres result targetValue targetRegs) targetMem', ?_, ?_⟩
  · apply step.exec_Ibuiltin
    · simpa [hunchanged] using htcode
    · exact htargetArgs
    · exact htargetCall'
  · apply matchSuccStates hstacks hlink htrans hanalyze hcode
        (by simp [RTL.successors_instr]) hat
    · exact eagreeSetResult hresultPositive hvalue henvKilled'
    · exact mextends_agree _ _ _ hmem'

private theorem simulateBuiltinPure (S : ExtSpec)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {ef : AST.external_function} {args : List (AST.builtin_arg reg)} {result : AST.builtin_res reg}
    {values : List Values.val} {trace : Events.trace} {value : Values.val}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hsound : ValueAnalysis.sound_state program
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs sourceMem))
    (hcode : fn.fn_code.get pc = some (.Ibuiltin ef args result succ))
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get
      (.Vptr stackBlock Ptrofs.zero) sourceMem args values)
    (htransferArgs : transfer_builtin_args
      (kill_builtin_res result (analysis.get pc).1, (analysis.get pc).2) args =
        transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc))
    (hunchanged : transf_instr (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) analysis pc
        (.Ibuiltin ef args result succ) = .Ibuiltin ef args result succ)
    (hpure : ∀ targetValues, Values.Val.lessdef_list values targetValues →
      ∃ targetValue,
        Events.external_call S ef (Genv.globalenv targetProgram) targetValues targetMem
          trace targetValue targetMem ∧ Values.Val.lessdef value targetValue) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) trace targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
          (regmap_setres result value regs) sourceMem) targetState := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  rcases sound_regular_inv hsound hlink with
    ⟨bc, ae, am, han, hva, hma, hgenv, hstack⟩
  obtain ⟨targetValues, htargetArgs, hvalues, henvKilled, hmem'⟩ :=
    transferBuiltinArgsSound (senv_preserved_eq hprog) hargs htransferArgs henv hmem
      hgenv hstack
  obtain ⟨targetValue, htargetCall, hvalue⟩ := hpure targetValues hvalues
  have hresultPositive : (∀ reg, result = .BR reg → 0 < reg) ∨ regs.default = .Vundef := by
    refine hpositive.imp_left fun hpositive => ?_
    intro reg hres
    apply functionResultPositive hpositive hcode
    subst result
    simp [RTL.instr_defs]
  have henvKilled' : eagree regs targetRegs (kill_builtin_res result needs) := by
    simpa [hat] using henvKilled
  have hmem'' : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock memory) := by
    simpa [hat] using hmem'
  have htcode := transfFunctionAt htrans hanalyze hcode
  refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
      (regmap_setres result targetValue targetRegs) targetMem, ?_, ?_⟩
  · exact .exec_Ibuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa [hunchanged] using htcode) htargetArgs htargetCall
  · apply matchSuccStates hstacks hlink htrans hanalyze hcode
        (by simp [RTL.successors_instr]) hat
    · exact eagreeSetResult hresultPositive hvalue henvKilled'
    · exact hmem''

private theorem simulateBuiltinDead (S : ExtSpec)
    {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {name : String} {sig : AST.signature} {args : List (AST.builtin_arg reg)}
    {result : AST.builtin_res reg} {values : List Values.val} {value : Values.val}
    {builtin : Builtins.builtin_function}
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hcode : fn.fn_code.get pc = some (.Ibuiltin (.EF_builtin name sig)
      args result succ))
    (hlookup : Builtins.lookup_builtin_function name sig = some builtin)
    (hdead : builtin_res_dead result (analysis.get pc).1 = true)
    (hcall : Events.external_call S (.EF_builtin name sig) (Genv.globalenv program)
      values sourceMem Events.E0 value sourceMem) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) Events.E0 targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
          (regmap_setres result value regs) sourceMem) targetState := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  have hdead' : builtin_res_dead result needs = true := by
    simpa [hat] using hdead
  have henv' : eagree regs targetRegs needs := by
    simpa [transfer, transfer_builtin, hcode, hat, hlookup, hdead'] using henv
  have hmem' : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock memory) := by
    simpa [transfer, transfer_builtin, hcode, hat, hlookup, hdead'] using hmem
  have htcode := transfFunctionAt htrans hanalyze hcode
  refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
      targetRegs targetMem, ?_, ?_⟩
  · exact .exec_Inop _ _ _ _ _ _ _
      (by simpa [transf_instr, hat, hlookup, hdead'] using htcode)
  · apply matchSuccStates hstacks hlink htrans hanalyze hcode
        (by simp [RTL.successors_instr]) hat
    · exact eagreeSetResultDead hdead' henv'
    · exact hmem'

private theorem simulateBuiltinKnownLive (S : ExtSpec)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {name : String} {sig : AST.signature} {args : List (AST.builtin_arg reg)}
    {result : AST.builtin_res reg} {values : List Values.val} {value : Values.val}
    {builtin : Builtins.builtin_function}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hsound : ValueAnalysis.sound_state program
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs sourceMem))
    (hcode : fn.fn_code.get pc = some (.Ibuiltin (.EF_builtin name sig)
      args result succ))
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get
      (.Vptr stackBlock Ptrofs.zero) sourceMem args values)
    (hlookup : Builtins.lookup_builtin_function name sig = some builtin)
    (hdead : builtin_res_dead result (analysis.get pc).1 = false)
    (hcall : Events.external_call S (.EF_builtin name sig) (Genv.globalenv program)
      values sourceMem Events.E0 value sourceMem) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) Events.E0 targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
          (regmap_setres result value regs) sourceMem) targetState := by
  apply simulateBuiltinPure S hprog hpositive hstacks hlink htrans hanalyze
    henv hmem hsound hcode hargs
  · simp [transfer, hcode, transfer_builtin, hlookup, hdead]
  · simp [transf_instr, hlookup, hdead]
  · intro targetValues hvalues
    exact knownBuiltinCallLessdef hlookup hcall hvalues

private theorem simulateBuiltinAnnot (S : ExtSpec)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {kind : positive} {text : String} {types : List AST.typ}
    {args : List (AST.builtin_arg reg)} {result : AST.builtin_res reg}
    {values : List Values.val} {trace : Events.trace} {value : Values.val}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hsound : ValueAnalysis.sound_state program
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs sourceMem))
    (hcode : fn.fn_code.get pc = some
      (.Ibuiltin (.EF_annot kind text types) args result succ))
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get
      (.Vptr stackBlock Ptrofs.zero) sourceMem args values)
    (hcall : Events.external_call S (.EF_annot kind text types) (Genv.globalenv program)
      values sourceMem trace value sourceMem) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) trace targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
          (regmap_setres result value regs) sourceMem) targetState := by
  apply simulateBuiltinPure S hprog hpositive hstacks hlink htrans hanalyze
    henv hmem hsound hcode hargs
  · simp [transfer, hcode, transfer_builtin]
  · simp [transf_instr]
  · intro targetValues hvalues
    exact annotCallLessdef (senv_preserved_eq hprog) hcall hvalues

private theorem simulateBuiltinAnnotVal (S : ExtSpec)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {kind : positive} {text : String} {ty : AST.typ}
    {args : List (AST.builtin_arg reg)} {result : AST.builtin_res reg}
    {values : List Values.val} {trace : Events.trace} {value : Values.val}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hsound : ValueAnalysis.sound_state program
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs sourceMem))
    (hcode : fn.fn_code.get pc = some
      (.Ibuiltin (.EF_annot_val kind text ty) args result succ))
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get
      (.Vptr stackBlock Ptrofs.zero) sourceMem args values)
    (hcall : Events.external_call S (.EF_annot_val kind text ty) (Genv.globalenv program)
      values sourceMem trace value sourceMem) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) trace targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
          (regmap_setres result value regs) sourceMem) targetState := by
  apply simulateBuiltinPure S hprog hpositive hstacks hlink htrans hanalyze
    henv hmem hsound hcode hargs
  · simp [transfer, hcode, transfer_builtin]
  · simp [transf_instr]
  · intro targetValues hvalues
    exact annotValCallLessdef (senv_preserved_eq hprog) hcall hvalues

private theorem simulateBuiltinDebug (S : ExtSpec)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {kind : positive} {text : AST.ident} {types : List AST.typ}
    {args : List (AST.builtin_arg reg)} {result : AST.builtin_res reg}
    {values : List Values.val} {trace : Events.trace} {value : Values.val}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hcode : fn.fn_code.get pc = some
      (.Ibuiltin (.EF_debug kind text types) args result succ))
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get
      (.Vptr stackBlock Ptrofs.zero) sourceMem args values)
    (hcall : Events.external_call S (.EF_debug kind text types) (Genv.globalenv program)
      values sourceMem trace value sourceMem) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) trace targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
          (regmap_setres result value regs) sourceMem) targetState := by
  rcases hat : analysis.get pc with ⟨needs, memory⟩
  have henv' : eagree regs targetRegs (kill_builtin_res result needs) := by
    simpa [transfer, hcode, transfer_builtin, hat] using henv
  have hmem' : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock memory) := by
    simpa [transfer, hcode, transfer_builtin, hat] using hmem
  obtain ⟨targetValues, htargetArgs⟩ :=
    canEvalBuiltinArgs (targetGe := Genv.globalenv targetProgram)
      (sourceGe := Genv.globalenv program) (senv_preserved_eq hprog) hmem' hargs
  obtain ⟨targetValue, htargetCall, hvalue⟩ :=
    debugCallLessdef (targetValues := targetValues) (targetMem := targetMem) hcall
  have hresultPositive : (∀ reg, result = .BR reg → 0 < reg) ∨ regs.default = .Vundef := by
    refine hpositive.imp_left fun hpositive => ?_
    intro reg hres
    apply functionResultPositive hpositive hcode
    subst result
    simp [RTL.instr_defs]
  have htcode := transfFunctionAt htrans hanalyze hcode
  refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
      (regmap_setres result targetValue targetRegs) targetMem, ?_, ?_⟩
  · exact .exec_Ibuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa [transf_instr] using htcode) htargetArgs htargetCall
  · apply matchSuccStates hstacks hlink htrans hanalyze hcode
        (by simp [RTL.successors_instr]) hat
    · exact eagreeSetResult hresultPositive hvalue henv'
    · exact hmem'

private theorem simulateBuiltinVload (S : ExtSpec)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem targetMem : Mem.mem} {analysis : PMap NA.t}
    {chunk : AST.memory_chunk} {arg : AST.builtin_arg reg} {result : AST.builtin_res reg}
    {values : List Values.val} {trace : Events.trace} {value : Values.val}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hsound : ValueAnalysis.sound_state program
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs sourceMem))
    (hcode : fn.fn_code.get pc = some
      (.Ibuiltin (.EF_vload chunk) [arg] result succ))
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get
      (.Vptr stackBlock Ptrofs.zero) sourceMem [arg] values)
    (hcall : Events.external_call S (.EF_vload chunk) (Genv.globalenv program)
      values sourceMem trace value sourceMem) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) trace targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
          (regmap_setres result value regs) sourceMem) targetState := by
  simp only [Events.external_call] at hcall
  cases hcall with
  | volatile_load_sem_intro block ofs _ _ _ hvolatile =>
    cases hargs
    rename_i harg hnil
    cases hnil
    case list_forall2_nil =>
      rcases hat : analysis.get pc with ⟨needs, memory⟩
      rcases sound_regular_inv hsound hlink with
        ⟨bc, ae, am, han, hva, hma, hgenv, hstack⟩
      obtain ⟨targetAddress, htargetArg, haddressAgree, henvKilled, hmemAdded⟩ :=
        transferBuiltinArgSound (need := .All) (senv_preserved_eq hprog) harg
          (before := (kill_builtin_res result needs,
            nmem_add memory (ValueAnalysis.aaddr_arg
              ((ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn).get pc)
              arg) (size_chunk chunk)))
          (after := transfer fn (prog_defmap cu) (ValueAnalysis.analyze
            (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc))
          (by simp [transfer, hcode, transfer_builtin, hat]) henv hmem hgenv hstack
      have htargetAddressEq : targetAddress = .Vptr block ofs := by
        have hless := lessdef_vagree _ _ haddressAgree
        exact (lessdefEqOfNeUndef hless (by simp)).symm
      subst targetAddress
      obtain ⟨bc', hpointer, hgenv', hstack'⟩ :=
        ValueAnalysis.aaddr_arg_sound cu program _ _ _ _ _ _ _ _ _ hsound hlink harg
      have hmemAfter : magree sourceMem targetMem
          (nlive (Genv.globalenv program) stackBlock memory) :=
        hmemAdded.monotone (fun _ _ hlive => incl_nmem_add _ _ _ _ _ _ _ hlive)
      have hresultPositive : (∀ reg, result = .BR reg → 0 < reg) ∨ regs.default = .Vundef := by
        refine hpositive.imp_left fun hpositive => ?_
        intro reg hres
        apply functionResultPositive hpositive hcode
        subst result
        simp [RTL.instr_defs]
      have htcode := transfFunctionAt htrans hanalyze hcode
      cases hvolatile with
      | volatile_load_vol id event sourceValue hvis hsymbol hevent =>
          have htargetVolatile : Events.volatile_load (Genv.globalenv targetProgram)
              chunk targetMem block ofs [.Event_vload chunk id ofs event]
                (Values.Val.load_result chunk sourceValue) := by
            rw [senv_preserved_eq hprog]
            exact .volatile_load_vol chunk targetMem block ofs id event sourceValue
              hvis hsymbol hevent
          refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
              (regmap_setres result (Values.Val.load_result chunk sourceValue) targetRegs)
              targetMem, ?_, ?_⟩
          · apply step.exec_Ibuiltin
            · simpa [transf_instr] using htcode
            · exact .list_forall2_cons arg [] (.Vptr block ofs) [] htargetArg .list_forall2_nil
            · simp only [Events.external_call]
              exact .volatile_load_sem_intro block ofs targetMem
                [.Event_vload chunk id ofs event] (Values.Val.load_result chunk sourceValue)
                htargetVolatile
          · apply matchSuccStates hstacks hlink htrans hanalyze hcode
                (by simp [RTL.successors_instr]) hat
            · exact eagreeSetResult hresultPositive (.lessdef_refl _) henvKilled
            · exact hmemAfter
      | volatile_load_nonvol sourceValue hvis hload =>
          obtain ⟨targetValue, htargetLoad, hvalue⟩ :=
            hmemAdded.load hload (by
              intro index hlo hhi
              exact nlive_add _ _ _ _ _ _ _ _ _ hgenv' hstack' hpointer ⟨hlo, hhi⟩)
          have htargetVolatile : Events.volatile_load (Genv.globalenv targetProgram)
              chunk targetMem block ofs Events.E0 targetValue := by
            apply Events.volatile_load.volatile_load_nonvol
            · rw [senv_preserved_eq hprog]
              exact hvis
            · exact htargetLoad
          refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
              (regmap_setres result targetValue targetRegs) targetMem, ?_, ?_⟩
          · apply step.exec_Ibuiltin
            · simpa [transf_instr] using htcode
            · exact .list_forall2_cons arg [] (.Vptr block ofs) [] htargetArg .list_forall2_nil
            · simp only [Events.external_call]
              exact .volatile_load_sem_intro block ofs targetMem Events.E0 targetValue
                htargetVolatile
          · apply matchSuccStates hstacks hlink htrans hanalyze hcode
                (by simp [RTL.successors_instr]) hat
            · exact eagreeSetResult hresultPositive hvalue henvKilled
            · exact hmemAfter

private theorem simulateBuiltinVstore (S : ExtSpec)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem sourceMem' targetMem : Mem.mem} {analysis : PMap NA.t}
    {chunk : AST.memory_chunk} {addressArg valueArg : AST.builtin_arg reg}
    {result : AST.builtin_res reg} {values : List Values.val} {trace : Events.trace} {value : Values.val}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hsound : ValueAnalysis.sound_state program
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs sourceMem))
    (hcode : fn.fn_code.get pc = some
      (.Ibuiltin (.EF_vstore chunk) [addressArg, valueArg] result succ))
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get
      (.Vptr stackBlock Ptrofs.zero) sourceMem [addressArg, valueArg] values)
    (hcall : Events.external_call S (.EF_vstore chunk) (Genv.globalenv program)
      values sourceMem trace value sourceMem') :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) trace targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
          (regmap_setres result value regs) sourceMem') targetState := by
  simp only [Events.external_call] at hcall
  cases hcall with
  | volatile_store_sem_intro block ofs _ sourceValue _ _ hvolatile =>
    cases hargs
    rename_i haddress htail
    cases htail
    rename_i hvalue hnil
    cases hnil
    case list_forall2_nil =>
      rcases hat : analysis.get pc with ⟨needs, memory⟩
      rcases sound_regular_inv hsound hlink with
        ⟨bc, ae, am, han, hva, hma, hgenv, hstack⟩
      let middle := transferBuiltinArg (store_argument chunk) valueArg
        (kill_builtin_res result needs, memory)
      obtain ⟨targetAddress, htargetAddress, haddressAgree, henvMiddle,
          hmemMiddle⟩ :=
        transferBuiltinArgSound (need := .All) (senv_preserved_eq hprog) haddress
          (before := middle)
          (after := transfer fn (prog_defmap cu) (ValueAnalysis.analyze
            (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc))
          (by simp [transfer, hcode, transfer_builtin, hat, middle])
          henv hmem hgenv hstack
      obtain ⟨targetValue, htargetValue, hvalueAgree, henvKilled, hmemBase⟩ :=
        transferBuiltinArgSound (need := store_argument chunk) (senv_preserved_eq hprog)
          hvalue (before := (kill_builtin_res result needs, memory))
          (after := middle) (by rfl) henvMiddle hmemMiddle hgenv hstack
      have htargetAddressEq : targetAddress = .Vptr block ofs := by
        exact (lessdefEqOfNeUndef (lessdef_vagree _ _ haddressAgree) (by simp)).symm
      subst targetAddress
      have hloadResult : Values.Val.lessdef (Values.Val.load_result chunk sourceValue)
          (Values.Val.load_result chunk targetValue) := by
        apply (Values.val_inject_id _ _).mp
        rw [← decodeVal_encodeVal chunk sourceValue,
          ← decodeVal_encodeVal chunk targetValue]
        exact decode_val_inject _ _ _ chunk (store_argument_sound _ _ _ hvalueAgree)
      have hresultPositive : (∀ reg, result = .BR reg → 0 < reg) ∨ regs.default = .Vundef := by
        refine hpositive.imp_left fun hpositive => ?_
        intro reg hres
        apply functionResultPositive hpositive hcode
        subst result
        simp [RTL.instr_defs]
      have htcode := transfFunctionAt htrans hanalyze hcode
      cases hvolatile with
      | volatile_store_vol id event stored hvis hsymbol hevent =>
          have htargetVolatile : Events.volatile_store (Genv.globalenv targetProgram)
              chunk targetMem block ofs targetValue
                [.Event_vstore chunk id ofs event] targetMem := by
            rw [senv_preserved_eq hprog]
            exact .volatile_store_vol chunk targetMem block ofs id event targetValue
              hvis hsymbol (Events.eventval_match_lessdef _ _ _ _ hevent hloadResult)
          refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
              (regmap_setres result .Vundef targetRegs) targetMem, ?_, ?_⟩
          · apply step.exec_Ibuiltin
            · simpa [transf_instr] using htcode
            · exact .list_forall2_cons addressArg _ (.Vptr block ofs) _ htargetAddress
                (.list_forall2_cons valueArg [] targetValue [] htargetValue .list_forall2_nil)
            · simp only [Events.external_call]
              exact .volatile_store_sem_intro block ofs targetMem targetValue
                [.Event_vstore chunk id ofs event] targetMem htargetVolatile
          · apply matchSuccStates hstacks hlink htrans hanalyze hcode
                (by simp [RTL.successors_instr]) hat
            · exact eagreeSetResult hresultPositive (.lessdef_refl _) henvKilled
            · exact hmemBase
      | volatile_store_nonvol stored targetSourceMem hvis hstore =>
          obtain ⟨targetMem', htargetStore, hmemAfter⟩ :=
            hmemBase.storeParallelOfEncode hstore (store_argument_sound _ _ _ hvalueAgree)
              (fun _ _ hlive _ => hlive)
          have htargetVolatile : Events.volatile_store (Genv.globalenv targetProgram)
              chunk targetMem block ofs targetValue Events.E0 targetMem' := by
            apply Events.volatile_store.volatile_store_nonvol
            · rw [senv_preserved_eq hprog]
              exact hvis
            · exact htargetStore
          refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
              (regmap_setres result .Vundef targetRegs) targetMem', ?_, ?_⟩
          · apply step.exec_Ibuiltin
            · simpa [transf_instr] using htcode
            · exact .list_forall2_cons addressArg _ (.Vptr block ofs) _ htargetAddress
                (.list_forall2_cons valueArg [] targetValue [] htargetValue .list_forall2_nil)
            · simp only [Events.external_call]
              exact .volatile_store_sem_intro block ofs targetMem targetValue Events.E0
                targetMem' htargetVolatile
          · apply matchSuccStates hstacks hlink htrans hanalyze hcode
                (by simp [RTL.successors_instr]) hat
            · exact eagreeSetResult hresultPositive (.lessdef_refl _) henvKilled
            · exact hmemAfter

private theorem simulateBuiltinMemcpy (S : ExtSpec)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem sourceMem' targetMem : Mem.mem} {analysis : PMap NA.t}
    {size align : Int} {dst src : AST.builtin_arg reg} {result : AST.builtin_res reg}
    {values : List Values.val} {trace : Events.trace} {value : Values.val}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hsound : ValueAnalysis.sound_state program
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs sourceMem))
    (hcode : fn.fn_code.get pc = some
      (.Ibuiltin (.EF_memcpy size align) [dst, src] result succ))
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get
      (.Vptr stackBlock Ptrofs.zero) sourceMem [dst, src] values)
    (hcall : Events.external_call S (.EF_memcpy size align) (Genv.globalenv program)
      values sourceMem trace value sourceMem') :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) trace targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
          (regmap_setres result value regs) sourceMem') targetState := by
  simp only [Events.external_call] at hcall
  cases hcall with
  | extcall_memcpy_sem_intro bdst odst bsrc osrc _ bytes _ hal hsize hdiv
      hsrcAlign hdstAlign hdisjoint hload hstore =>
    cases hargs
    rename_i hdst htail
    cases htail
    rename_i hsrc hnil
    cases hnil
    case list_forall2_nil =>
      rcases hat : analysis.get pc with ⟨needs, memory⟩
      let adst := ValueAnalysis.aaddr_arg
        ((ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn).get pc) dst
      let asrc := ValueAnalysis.aaddr_arg
        ((ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn).get pc) src
      have hresultPositive : (∀ reg, result = .BR reg → 0 < reg) ∨ regs.default = .Vundef := by
        refine hpositive.imp_left fun hpositive => ?_
        intro reg hres
        apply functionResultPositive hpositive hcode
        subst result
        simp [RTL.instr_defs]
      have htcode := transfFunctionAt htrans hanalyze hcode
      obtain ⟨bcd, hdstMatch, hgenvDst, hstackDst⟩ :=
        ValueAnalysis.aaddr_arg_sound cu program _ _ _ _ _ _ _ _ _ hsound hlink hdst
      by_cases hcontains : nmem_contains memory adst size = true
      · rcases sound_regular_inv hsound hlink with
          ⟨bc, ae, am, han, hva, hma, hgenv, hstack⟩
        let base : NA.t := (kill_builtin_res result needs,
          nmem_add (nmem_remove memory adst size) asrc size)
        let middle := transferBuiltinArg .All dst base
        obtain ⟨targetSrc, htargetSrc, hsrcAgree, henvMiddle, hmemMiddle⟩ :=
          transferBuiltinArgSound (need := .All) (senv_preserved_eq hprog) hsrc
            (before := middle)
            (after := transfer fn (prog_defmap cu) (ValueAnalysis.analyze
              (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc))
            (by simp [transfer, hcode, transfer_builtin, hat, hcontains, middle,
              base, adst, asrc, transfer_builtin_args]) henv hmem hgenv hstack
        obtain ⟨targetDst, htargetDst, hdstAgree, henvKilled, hmemBase⟩ :=
          transferBuiltinArgSound (need := .All) (senv_preserved_eq hprog) hdst
            (before := base) (after := middle) (by rfl)
            henvMiddle hmemMiddle hgenv hstack
        have htargetDstEq : targetDst = .Vptr bdst odst :=
          (lessdefEqOfNeUndef (lessdef_vagree _ _ hdstAgree) (by simp)).symm
        have htargetSrcEq : targetSrc = .Vptr bsrc osrc :=
          (lessdefEqOfNeUndef (lessdef_vagree _ _ hsrcAgree) (by simp)).symm
        subst targetDst
        subst targetSrc
        obtain ⟨bcs, hsrcMatch, hgenvSrc, hstackSrc⟩ :=
          ValueAnalysis.aaddr_arg_sound cu program _ _ _ _ _ _ _ _ _ hsound hlink hsrc
        have hmemAdded : magree sourceMem targetMem
            (nlive (Genv.globalenv program) stackBlock
              (nmem_add (nmem_remove memory adst size) asrc size)) := by
          simpa [base] using hmemBase
        obtain ⟨targetBytes, htargetLoad, hbytes⟩ :=
          hmemAdded.loadbytes hsize hload (by
            intro index hlo hhi
            exact nlive_add _ _ _ _ _ _ _ _ _ hgenvSrc hstackSrc
              (by simpa [asrc] using hsrcMatch) ⟨hlo, hhi⟩)
        have hmemRemoved : magree sourceMem targetMem
            (nlive (Genv.globalenv program) stackBlock
              (nmem_remove memory adst size)) :=
          hmemAdded.monotone (fun _ _ hlive => incl_nmem_add _ _ _ _ _ _ _ hlive)
        have hlen : (bytes.length : Int) = size := by
          rw [Mem.loadbytes_length _ _ _ _ _ hload]
          exact Int.toNat_of_nonneg hsize
        obtain ⟨targetMem', htargetStore, hmemAfter⟩ :=
          hmemRemoved.storebytesParallel hstore (by
            intro block index hlive houtside
            apply nlive_remove _ _ _ _ _ _ _ _ _ _ hgenvDst hstackDst (by simpa [adst] using hdstMatch)
              hlive
            rcases houtside with hb | hlo | hhi
            · exact Or.inl hb
            · exact Or.inr (Or.inl hlo)
            · right; right
              simpa [hlen] using hhi) hbytes
        have htargetCall : Events.external_call S (.EF_memcpy size align)
            (Genv.globalenv targetProgram) [.Vptr bdst odst, .Vptr bsrc osrc]
            targetMem Events.E0 .Vundef targetMem' := by
          simp only [Events.external_call]
          exact .extcall_memcpy_sem_intro bdst odst bsrc osrc targetMem
            targetBytes targetMem' hal hsize hdiv hsrcAlign hdstAlign hdisjoint
            htargetLoad htargetStore
        refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
            (regmap_setres result .Vundef targetRegs) targetMem', ?_, ?_⟩
        · exact .exec_Ibuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simpa [transf_instr, hat, hcontains, adst] using htcode)
            (.list_forall2_cons dst _ (.Vptr bdst odst) _ htargetDst
              (.list_forall2_cons src [] (.Vptr bsrc osrc) [] htargetSrc .list_forall2_nil)) htargetCall
        · apply matchSuccStates hstacks hlink htrans hanalyze hcode
              (by simp [RTL.successors_instr]) hat
          · exact eagreeSetResult hresultPositive (.lessdef_refl _)
              (by simpa [base] using henvKilled)
          · exact hmemAfter
      · have hcontainsFalse : nmem_contains memory adst size = false := by
          cases hc : nmem_contains memory adst size <;> simp_all
        have henv' : eagree regs targetRegs needs := by
          simpa [transfer, hcode, transfer_builtin, hat, adst, hcontainsFalse] using henv
        have hmem' : magree sourceMem targetMem
            (nlive (Genv.globalenv program) stackBlock memory) := by
          simpa [transfer, hcode, transfer_builtin, hat, adst, hcontainsFalse] using hmem
        have hlen : (bytes.length : Int) = size := by
          rw [Mem.loadbytes_length _ _ _ _ _ hload]
          exact Int.toNat_of_nonneg hsize
        have hmemAfter : magree sourceMem' targetMem
            (nlive (Genv.globalenv program) stackBlock memory) := by
          apply hmem'.storebytesLeft hstore
          intro index hlo hhi
          apply nlive_contains _ _ _ _ _ _ _ _ _ hgenvDst hstackDst (by simpa [adst] using hdstMatch)
            hcontainsFalse
          exact ⟨hlo, by simpa [hlen] using hhi⟩
        refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) succ
            targetRegs targetMem, ?_, ?_⟩
        · exact .exec_Inop _ _ _ _ _ _ _
            (by simpa [transf_instr, hat, hcontainsFalse, adst] using htcode)
        · apply matchSuccStates hstacks hlink htrans hanalyze hcode
              (by simp [RTL.successors_instr]) hat
          · exact eagreeSetResultUndef hresultPositive henv'
          · exact hmemAfter

private theorem simulateExternal (S : ExtSpec) (hS : S.Properties)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {ef : AST.external_function}
    {targetFd : RTL.fundef} {args targetArgs : List Values.val}
    {sourceMem sourceMem' targetMem : Mem.mem} {trace : Events.trace} {result : Values.val}
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_fundef (prog_defmap cu) (ValueAnalysis.romem_for cu)
      (.External ef) = .OK targetFd)
    (hvalues : Values.Val.lessdef_list args targetArgs)
    (hmem : Mem.«extends» sourceMem targetMem)
    (hcall : Events.external_call S ef (Genv.globalenv program)
      args sourceMem trace result sourceMem') :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.Callstate targetStack targetFd targetArgs targetMem) trace targetState ∧
      match_states program (.Returnstate stack result sourceMem') targetState := by
  have htargetFd : targetFd = .External ef := by
    simpa [Deadcode.transf_fundef, AST.transf_partial_fundef] using htrans.symm
  subst targetFd
  obtain ⟨targetResult, targetMem', htargetCall, hresult, hmem'⟩ :=
    Events.external_call_mem_extends_props S hS ef _ _ _ _ _ _ _ _ hcall hmem hvalues
  have htargetCall' : Events.external_call S ef (Genv.globalenv targetProgram)
      targetArgs targetMem trace targetResult targetMem' := by
    rw [senv_preserved_eq hprog]
    exact htargetCall
  exact ⟨.Returnstate targetStack targetResult targetMem',
    .exec_function_external _ _ _ _ _ _ _ htargetCall',
    match_states.match_return_states hstacks hresult hmem'⟩

private theorem simulateReturnstate (S : ExtSpec) {program targetProgram : RTL.program}
    {result : reg} {fn targetFn : RTL.function} {stackBlock : Values.block}
    {pc : RTL.node} {regs targetRegs : RTL.regset}
    {stack targetStack : List RTL.stackframe} {value targetValue : Values.val}
    {sourceMem targetMem : Mem.mem}
    (hmatch : match_states program
      (.Returnstate (⟨result, fn, .Vptr stackBlock Ptrofs.zero, pc, regs⟩ :: stack)
        value sourceMem)
      (.Returnstate (⟨result, targetFn, .Vptr stackBlock Ptrofs.zero, pc,
        targetRegs⟩ :: targetStack) targetValue targetMem)) :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.Returnstate (⟨result, targetFn, .Vptr stackBlock Ptrofs.zero, pc,
          targetRegs⟩ :: targetStack) targetValue targetMem) Events.E0 targetState ∧
      match_states program (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc
        (regs.set result value) sourceMem) targetState := by
  cases hmatch with
  | match_return_states hstacks hvalue hmem =>
      cases hstacks with
      | list_forall2_cons _ _ _ _ hframe hrest =>
          cases hframe with
          | match_stackframes_intro hlink htrans hanalyze hresume =>
              refine ⟨.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
                  (targetRegs.set result targetValue) targetMem, ?_, ?_⟩
              · exact .exec_return _ _ _ _ _ _ _ _
              · exact .match_regular_states hrest hlink htrans hanalyze
                  (hresume value targetValue hvalue)
                  (mextends_agree _ _ _ hmem)



private theorem simulateBuiltin (S : ExtSpec) (hS : S.Properties)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn targetFn : RTL.function}
    {stackBlock : Values.block} {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {sourceMem sourceMem' targetMem : Mem.mem} {analysis : PMap NA.t}
    {ef : AST.external_function} {args : List (AST.builtin_arg reg)}
    {result : AST.builtin_res reg} {values : List Values.val} {trace : Events.trace} {value : Values.val}
    (hpositive : FunctionPositive fn ∨ regs.default = .Vundef)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    {cu : RTL.program} (hlink : linkorder cu program)
    (htrans : Deadcode.transf_function (prog_defmap cu) (ValueAnalysis.romem_for cu) fn =
      .OK targetFn)
    (hanalyze : analyze fn (prog_defmap cu) (ValueAnalysis.analyze
      (ValueAnalysis.romem_for cu) fn) = some analysis)
    (henv : eagree regs targetRegs
      (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
        (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).1)
    (hmem : magree sourceMem targetMem
      (nlive (Genv.globalenv program) stackBlock
        (transfer fn (prog_defmap cu) (ValueAnalysis.analyze
          (ValueAnalysis.romem_for cu) fn) pc (analysis.get pc)).2))
    (hsound : ValueAnalysis.sound_state program
      (.State stack fn (.Vptr stackBlock Ptrofs.zero) pc regs sourceMem))
    (hcode : fn.fn_code.get pc = some (.Ibuiltin ef args result succ))
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get
      (.Vptr stackBlock Ptrofs.zero) sourceMem args values)
    (hcall : Events.external_call S ef (Genv.globalenv program)
      values sourceMem trace value sourceMem') :
    ∃ targetState,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack targetFn (.Vptr stackBlock Ptrofs.zero) pc
          targetRegs targetMem) trace targetState ∧
      match_states program
        (.State stack fn (.Vptr stackBlock Ptrofs.zero) succ
          (regmap_setres result value regs) sourceMem') targetState := by
  cases ef with
  | EF_vload chunk =>
      cases args with
      | nil =>
          apply simulateBuiltinDefault S hS hprog hpositive hstacks hlink
            htrans hanalyze henv hmem hsound hcode hargs hcall
          · simp [transfer, hcode, transfer_builtin]
          · simp [transf_instr]
      | cons arg rest =>
          cases rest with
          | nil =>
              simp only [Events.external_call] at hcall
              cases hcall
              exact simulateBuiltinVload S hprog hpositive hstacks hlink
                htrans hanalyze henv hmem hsound hcode hargs
                (by simp only [Events.external_call]; constructor <;> assumption)
          | cons arg2 tail =>
              apply simulateBuiltinDefault S hS hprog hpositive hstacks hlink
                htrans hanalyze henv hmem hsound hcode hargs hcall
              · simp [transfer, hcode, transfer_builtin]
              · simp [transf_instr]
  | EF_vstore chunk =>
      cases args with
      | nil =>
          apply simulateBuiltinDefault S hS hprog hpositive hstacks hlink
            htrans hanalyze henv hmem hsound hcode hargs hcall
          · simp [transfer, hcode, transfer_builtin]
          · simp [transf_instr]
      | cons address rest =>
          cases rest with
          | nil =>
              apply simulateBuiltinDefault S hS hprog hpositive hstacks hlink
                htrans hanalyze henv hmem hsound hcode hargs hcall
              · simp [transfer, hcode, transfer_builtin]
              · simp [transf_instr]
          | cons stored tail =>
              cases tail with
              | nil =>
                  simp only [Events.external_call] at hcall
                  cases hcall
                  exact simulateBuiltinVstore S hprog hpositive hstacks hlink
                    htrans hanalyze henv hmem hsound hcode hargs
                      (by simp only [Events.external_call]; constructor <;> assumption)
              | cons third tail =>
                  apply simulateBuiltinDefault S hS hprog hpositive
                    hstacks hlink htrans hanalyze henv hmem hsound hcode hargs hcall
                  · simp [transfer, hcode, transfer_builtin]
                  · simp [transf_instr]
  | EF_memcpy size align =>
      cases args with
      | nil =>
          apply simulateBuiltinDefault S hS hprog hpositive hstacks hlink
            htrans hanalyze henv hmem hsound hcode hargs hcall
          · simp [transfer, hcode, transfer_builtin]
          · simp [transf_instr]
      | cons dst rest =>
          cases rest with
          | nil =>
              apply simulateBuiltinDefault S hS hprog hpositive hstacks hlink
                htrans hanalyze henv hmem hsound hcode hargs hcall
              · simp [transfer, hcode, transfer_builtin]
              · simp [transf_instr]
          | cons src tail =>
              cases tail with
              | nil =>
                  simp only [Events.external_call] at hcall
                  cases hcall
                  exact simulateBuiltinMemcpy S hprog hpositive hstacks hlink
                    htrans hanalyze henv hmem hsound hcode hargs
                      (by simp only [Events.external_call]; constructor <;> assumption)
              | cons third tail =>
                  apply simulateBuiltinDefault S hS hprog hpositive
                    hstacks hlink htrans hanalyze henv hmem hsound hcode hargs hcall
                  · simp [transfer, hcode, transfer_builtin]
                  · simp [transf_instr]
  | EF_annot kind text types =>
      simp only [Events.external_call] at hcall
      cases hcall
      exact simulateBuiltinAnnot S hprog hpositive hstacks hlink htrans
        hanalyze henv hmem hsound hcode hargs
          (by simp only [Events.external_call]; constructor <;> assumption)
  | EF_annot_val kind text ty =>
      simp only [Events.external_call] at hcall
      cases hcall
      exact simulateBuiltinAnnotVal S hprog hpositive hstacks hlink htrans
        hanalyze henv hmem hsound hcode hargs
          (by simp only [Events.external_call]; constructor <;> assumption)
  | EF_debug kind text types =>
      simp only [Events.external_call] at hcall
      cases hcall
      exact simulateBuiltinDebug S hprog hpositive hstacks hlink htrans
        hanalyze henv hmem hcode hargs
          (by simp only [Events.external_call]; constructor <;> assumption)
  | EF_builtin name sig =>
      cases hlookup : Builtins.lookup_builtin_function name sig with
      | none =>
          apply simulateBuiltinDefault S hS hprog hpositive hstacks hlink
            htrans hanalyze henv hmem hsound hcode hargs hcall
          · simp [transfer, hcode, transfer_builtin, hlookup]
          · simp [transf_instr, hlookup]
      | some builtin =>
          by_cases hdead : builtin_res_dead result (analysis.get pc).1 = true
          · simp only [Events.external_call, Events.builtin_or_external_sem, hlookup] at hcall
            cases hcall
            exact simulateBuiltinDead S hstacks hlink htrans hanalyze henv
              hmem hcode hlookup hdead (by
                simp only [Events.external_call, Events.builtin_or_external_sem, hlookup]
                constructor
                assumption)
          · have hdeadFalse : builtin_res_dead result (analysis.get pc).1 = false := by
              cases hd : builtin_res_dead result (analysis.get pc).1 <;> simp_all
            simp only [Events.external_call, Events.builtin_or_external_sem, hlookup] at hcall
            cases hcall
            exact simulateBuiltinKnownLive S hprog hpositive hstacks hlink
              htrans hanalyze henv hmem hsound hcode hargs hlookup hdeadFalse (by
                simp only [Events.external_call, Events.builtin_or_external_sem, hlookup]
                constructor
                assumption)
  | EF_external name sig =>
      apply simulateBuiltinDefault S hS hprog hpositive hstacks hlink
        htrans hanalyze henv hmem hsound hcode hargs hcall
      · simp [transfer, hcode, transfer_builtin]
      · simp [transf_instr]
  | EF_runtime name sig =>
      apply simulateBuiltinDefault S hS hprog hpositive hstacks hlink
        htrans hanalyze henv hmem hsound hcode hargs hcall
      · simp [transfer, hcode, transfer_builtin]
      · simp [transf_instr]
  | EF_malloc =>
      apply simulateBuiltinDefault S hS hprog hpositive hstacks hlink
        htrans hanalyze henv hmem hsound hcode hargs hcall
      · simp [transfer, hcode, transfer_builtin]
      · simp [transf_instr]
  | EF_free =>
      apply simulateBuiltinDefault S hS hprog hpositive hstacks hlink
        htrans hanalyze henv hmem hsound hcode hargs hcall
      · simp [transfer, hcode, transfer_builtin]
      · simp [transf_instr]
  | EF_inline_asm text sig clobbers =>
      apply simulateBuiltinDefault S hS hprog hpositive hstacks hlink
        htrans hanalyze henv hmem hsound hcode hargs hcall
      · simp [transfer, hcode, transfer_builtin]
      · simp [transf_instr]


/-! # The simulation diagram -/

-- Lean: the program and the external-call specification are explicit (Rocq: section variables).
def eventually (prog : RTL.program) (S : ExtSpec) :=
  Smallstep.eventually (step S) final_state (Genv.globalenv prog)

-- Lean: the register `0` (`positive = Nat`, P3): in a regular state, either the function defines
-- positive registers, or the default value of the source register set (its value at `0`) is `Vundef`.
private def RegsOk : state → Prop
  | .State _ fn _ _ regs _ => FunctionPositive fn ∨ regs.default = .Vundef
  | _ => True

-- Lean: `step_simulation` under `RegsOk S1` (the body of Rocq's proof).
include TRANSF hS in
private theorem step_simulation_gen :
    ∀ S1 t S2, step S ge S1 t S2 →
    ∀ S1', match_states prog S1 S1' → ValueAnalysis.sound_state prog S1 → RegsOk S1 →
       (∃ S2', step S tge S1' t S2' ∧ match_states prog S2 S2')
    ∨ (∃ S2' n, plus (step S) tge S1' t S2' ∧
        eventually prog S n S2 (fun S3 => match_states prog S3 S2')) := by
  intro S1 t S2 hstep S1' hmatch hsound hsourcePositive
  have hprog := TRANSF
  -- Lean: Rocq's `needs_of_condition_sound`, `needs_of_operation_sound` and
  -- `operation_is_redundant_sound`, with their `PERM` premise over the Boolean `Mem.permb`.
  have hcondSound : ConditionSoundHyp := fun hperm heval hargs =>
    NeedOp.needs_of_condition_sound (fun b ofs k p h =>
      (Mem.permb_iff _ _ _ _ _).1 (hperm b ofs k p ((Mem.permb_iff _ _ _ _ _).2 h))) _ _ _ _ heval hargs
  have hopSound : OperationSoundHyp := by
    intro _ _ g sp _ _ _ _ _ _ _ hperm heval hargs hne
    exact NeedOp.needs_of_operation_sound g sp (fun b ofs k p h =>
      (Mem.permb_iff _ _ _ _ _).1 (hperm b ofs k p ((Mem.permb_iff _ _ _ _ _).2 h)))
      _ _ _ _ _ heval hargs hne
  have hredundantSound : RedundantSoundHyp := by
    intro _ _ g sp _ _ _ _ _ _ _ _ hr heval hargs
    exact NeedOp.operation_is_redundant_sound g sp _ _ _ _ _ _ _ hr heval hargs
  cases hstep with
  | exec_Inop stack fn sp pc regs mem succ hcode =>
      -- nop
      cases hmatch with
      | match_regular_states hstacks hlink htrans hanalyze henv hmem =>
          obtain ⟨targetState, htarget, hmatch'⟩ :=
            simulateInop S hstacks hlink htrans hanalyze henv hmem hcode
          exact .inl ⟨targetState, htarget, hmatch'⟩
  | exec_Iop stack fn sp pc regs mem op args dst succ value hcode heval =>
      -- op
      cases hmatch with
      | match_regular_states hstacks hlink htrans hanalyze henv hmem =>
          have hpositive := hsourcePositive
          obtain ⟨targetState, htarget, hmatch'⟩ :=
            simulateOp hopSound hredundantSound S hprog hpositive
              hstacks hlink htrans hanalyze henv hmem hcode heval
          exact .inl ⟨targetState, htarget, hmatch'⟩
  | exec_Iload stack fn sp pc regs mem chunk addr args dst succ address value
      hcode haddr hload =>
      -- load
      cases hmatch with
      | match_regular_states hstacks hlink htrans hanalyze henv hmem =>
          have hpositive := hsourcePositive
          obtain ⟨targetState, htarget, hmatch'⟩ :=
            simulateLoad S hprog hpositive hstacks hlink htrans hanalyze
              henv hmem hsound hcode haddr hload
          exact .inl ⟨targetState, htarget, hmatch'⟩
  | exec_Istore stack fn sp pc regs mem chunk addr args src succ address mem'
      hcode haddr hstore =>
      -- store
      cases hmatch with
      | match_regular_states hstacks hlink htrans hanalyze henv hmem =>
          obtain ⟨targetState, htarget, hmatch'⟩ :=
            simulateStore S hprog hstacks hlink htrans hanalyze henv hmem
              hsound hcode haddr hstore
          exact .inl ⟨targetState, htarget, hmatch'⟩
  | exec_Icall stack fn sp pc regs mem sig callee args dst succ fd hcode hfind hsig =>
      -- call
      cases hmatch with
      | @match_regular_states _ _ _ _ _ _ _ _ _ _ cu _ hstacks hlink htrans hanalyze henv hmem =>
          have hpositive := hsourcePositive
          cases hknown : is_known_runtime_function (prog_defmap cu) callee with
          | none =>
              obtain ⟨targetState, htarget, hmatch'⟩ :=
                simulateCallDefault S hprog hpositive
                  hstacks hlink htrans hanalyze henv hmem hcode hfind hsig hknown
              exact .inl ⟨targetState, htarget, hmatch'⟩
          | some builtin =>
              obtain ⟨targetState, htarget, hevent⟩ :=
                simulateCallKnown S hprog hpositive hstacks hlink htrans
                  hanalyze henv hmem hcode hfind hsig hknown
              exact .inr ⟨targetState, 2, htarget, hevent⟩
  | exec_Itailcall stack fn block pc regs mem sig callee args fd mem'
      hcode hfind hsig hfree =>
      -- tailcall
      cases hmatch with
      | match_regular_states hstacks hlink htrans hanalyze henv hmem =>
          obtain ⟨targetState, htarget, hmatch'⟩ :=
            simulateTailcall S hprog hstacks hlink htrans
              hanalyze henv hmem hcode hfind hsig hfree
          exact .inl ⟨targetState, htarget, hmatch'⟩
  | exec_Ibuiltin stack fn sp pc regs mem ef args result succ values trace value mem'
      hcode hargs hcall =>
      -- builtin
      cases hmatch with
      | match_regular_states hstacks hlink htrans hanalyze henv hmem =>
          have hpositive := hsourcePositive
          obtain ⟨targetState, htarget, hmatch'⟩ :=
            simulateBuiltin S hS hprog hpositive hstacks hlink htrans
              hanalyze henv hmem hsound hcode hargs hcall
          exact .inl ⟨targetState, htarget, hmatch'⟩
  | exec_Icond stack fn sp pc regs mem cond args yes no branch succ
      hcode heval hsucc =>
      -- conditional
      cases hmatch with
      | match_regular_states hstacks hlink htrans hanalyze henv hmem =>
          obtain ⟨targetState, htarget, hmatch'⟩ :=
            simulateCond hcondSound S hstacks hlink htrans hanalyze henv
              hmem hcode heval hsucc
          exact .inl ⟨targetState, htarget, hmatch'⟩
  | exec_Ijumptable stack fn sp pc regs mem arg table index succ hcode harg hnth =>
      -- jumptable
      cases hmatch with
      | match_regular_states hstacks hlink htrans hanalyze henv hmem =>
          obtain ⟨targetState, htarget, hmatch'⟩ :=
            simulateJumptable S hstacks hlink htrans hanalyze henv hmem
              hcode harg hnth
          exact .inl ⟨targetState, htarget, hmatch'⟩
  | exec_Ireturn stack fn block pc regs mem result mem' hcode hfree =>
      -- return
      cases hmatch with
      | match_regular_states hstacks hlink htrans hanalyze henv hmem =>
          obtain ⟨targetState, htarget, hmatch'⟩ :=
            simulateReturn S hstacks hlink htrans hanalyze henv hmem hcode hfree
          exact .inl ⟨targetState, htarget, hmatch'⟩
  | exec_function_internal stack fn args mem mem' block htypes halloc =>
      -- internal function
      cases hmatch with
      | @match_call_states _ _ _ _ targetStack targetFd targetArgs targetMem cu hstacks hlink htrans
          hvalues hmem =>
          cases targetFd with
          | External ef =>
              simp only [Deadcode.transf_fundef, AST.transf_partial_fundef] at htrans
              cases ht : Deadcode.transf_function (prog_defmap cu)
                  (ValueAnalysis.romem_for cu) fn <;> simp [Errors.res.map, Errors.bind, ht] at htrans
          | Internal targetFn =>
              obtain ⟨targetState, htarget, hmatch'⟩ :=
                simulateInternal S hstacks hlink htrans (hvalues)
                  hmem (htypes) halloc
              exact .inl ⟨targetState, htarget, hmatch'⟩
  | exec_function_external stack ef args result trace mem mem' hcall =>
      -- external function
      cases hmatch with
      | match_call_states hstacks hlink htrans hvalues hmem =>
          obtain ⟨targetState, htarget, hmatch'⟩ :=
            simulateExternal S hS hprog hstacks hlink htrans (hvalues)
              hmem hcall
          exact .inl ⟨targetState, htarget, hmatch'⟩
  | exec_return dst fn sp pc regs stack value mem =>
      -- return
      cases hmatch with
      | match_return_states hstacks hvalue hmem =>
          cases hstacks with
          | list_forall2_cons _ _ _ _ hframe hrest =>
              cases hframe with
              | match_stackframes_intro hlink htrans hanalyze hresume =>
                  refine .inl ⟨.State _ _ _ _ _ _, .exec_return _ _ _ _ _ _ _ _, ?_⟩
                  exact .match_regular_states hrest hlink htrans hanalyze
                    (hresume value _ hvalue) (mextends_agree _ _ _ hmem)

include TRANSF hS in
-- Lean: `StatePositive S1` is a positivity premise (P3): Rocq's statement is false at the register
-- `0` for an arbitrary pair of matching states (ADAPTATIONS O1). `transf_program_correct` does not
-- need it: the register sets of the reachable states have the default value `Vundef`.
theorem step_simulation :
    ∀ S1 t S2, step S ge S1 t S2 →
    ∀ S1', match_states prog S1 S1' → ValueAnalysis.sound_state prog S1 →
    StatePositive S1 →
       (∃ S2', step S tge S1' t S2' ∧ match_states prog S2 S2')
    ∨ (∃ S2' n, plus (step S) tge S1' t S2' ∧
        eventually prog S n S2 (fun S3 => match_states prog S3 S2')) := by
  intro S1 t S2 hstep S1' hmatch hsound hpos
  apply step_simulation_gen TRANSF S hS S1 t S2 hstep S1' hmatch hsound
  cases hpos with
  | state hfn _ => exact .inl hfn
  | call _ _ => trivial
  | «return» _ => trivial

include TRANSF in
theorem transf_initial_states :
    ∀ st1, initial_state prog st1 →
    ∃ st2, initial_state tprog st2 ∧ match_states prog st1 st2 := by
  intro st1 H
  cases H with
  | initial_state_intro b f m0 hmem hsymbol hfun hsig =>
      obtain ⟨cu, tf, A, B, C⟩ := function_ptr_translated TRANSF _ _ hfun
      refine ⟨.Callstate [] tf [] m0, ?_, ?_⟩
      · refine .initial_state_intro b tf m0 ?_ ?_ A ?_
        · exact Genv.init_mem_match TRANSF _ hmem
        · rw [Linking.match_program_main TRANSF, symbols_preserved TRANSF]; exact hsymbol
        · rw [sig_function_translated _ _ _ _ B]; exact hsig
      · exact .match_call_states .list_forall2_nil C B .lessdef_list_nil (Mem.extends_refl _)

theorem transf_final_states :
    ∀ st1 st2 r,
    match_states prog st1 st2 → final_state st1 r → final_state st2 r := by
  intro st1 st2 r H H0
  cases H0 with
  | final_state_intro r m =>
      cases H with
      | match_return_states STACKS RES _ =>
          cases STACKS
          cases RES
          exact .final_state_intro r _

/-! # Semantic preservation -/

-- Lean: Rocq's `sound_step` (from the port's `S.Properties`), with the node positivity of the
-- reachable states (P3 premise of `ValueAnalysis.sound_step_base`).
private theorem sound_step' (S : ExtSpec) (hS : S.Properties) {program : RTL.program}
    (POS : ValueAnalysis.genv_nodes_positive (Genv.globalenv program))
    {s t s'} (hstep : step S (Genv.globalenv program) s t s')
    (hsound : ValueAnalysis.sound_state program s ∧ ValueAnalysis.nodes_positive_inv s) :
    ValueAnalysis.sound_state program s' ∧ ValueAnalysis.nodes_positive_inv s' :=
  ⟨ValueAnalysis.sound_step_props S hS program s t s' hsound.2.1 hstep hsound.1,
    ValueAnalysis.nodes_positive_inv_step _ POS S s t s' hstep hsound.2⟩

-- Lean: the register sets of a reachable source state, and of its call stack, have the default
-- value `Vundef` (RTL builds them with `init_regs` and `#r <-`), so that their value at the
-- register `0` is `Vundef` (`positive = Nat`): the invariant replaces the positivity premise of
-- `step_simulation` in `transf_program_correct`.
private def StackDefault (stack : List stackframe) : Prop :=
  ∀ frame ∈ stack, (match frame with | .Stackframe _ _ _ _ rs => rs.default) = .Vundef

-- Lean: see `StackDefault`.
private def StateDefault : state → Prop
  | .State stack _ _ _ regs _ => regs.default = .Vundef ∧ StackDefault stack
  | .Callstate stack _ _ _ => StackDefault stack
  | .Returnstate stack _ _ => StackDefault stack

-- Lean: see `StackDefault`.
private theorem init_regs_default :
    ∀ (vl : List Values.val) (rl : List reg), (init_regs vl rl).default = .Vundef
  | v :: vl, r :: rl => init_regs_default vl rl
  | [], _ => by cases ‹List reg› <;> rfl
  | _ :: _, [] => rfl

-- Lean: see `StackDefault`.
private theorem stateDefaultInitial {program : RTL.program} {st : state}
    (hi : initial_state program st) : StateDefault st := by
  cases hi with
  | initial_state_intro => intro frame hframe; cases hframe

-- Lean: see `StackDefault`.
private theorem stateDefaultStep (S : ExtSpec) {ge' : RTL.genv} {s t s'}
    (hs : step S ge' s t s') (h : StateDefault s) : StateDefault s' := by
  cases hs with
  | exec_Inop | exec_Iop | exec_Iload | exec_Istore | exec_Icond | exec_Ijumptable => exact h
  | exec_Ibuiltin stack fn sp pc regs mem ef args res succ values trace value mem' =>
      exact ⟨by cases res <;> exact h.1, h.2⟩
  | exec_Icall =>
      intro frame hmem
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact h.1
      · exact h.2 frame htail
  | exec_Itailcall => exact h.2
  | exec_Ireturn => exact h.2
  | exec_function_internal => exact ⟨init_regs_default _ _, h⟩
  | exec_function_external => exact h
  | exec_return =>
      exact ⟨h _ List.mem_cons_self, fun frame hframe => h frame (List.mem_cons_of_mem _ hframe)⟩

-- Lean: see `StackDefault`.
private theorem regsOkOfDefault {s : state} (h : StateDefault s) : RegsOk s := by
  cases s with
  | State => exact .inr h.1
  | Callstate => trivial
  | Returnstate => trivial

include TRANSF hS POS in
theorem transf_program_correct :
    Smallstep.forward_simulation (RTL.semantics S prog) (RTL.semantics S tprog) := by
  -- Lean: Rocq's relation `match_states s1 s2 ∧ sound_state prog s1`, with the Lean-only
  -- invariant `StateDefault s1` (the register `0`, see `StackDefault`).
  apply Smallstep.forward_simulation_eventually_plus _ _
    (fun s1 s2 => match_states prog s1 s2 ∧
      (ValueAnalysis.sound_state prog s1 ∧ ValueAnalysis.nodes_positive_inv s1) ∧ StateDefault s1)
  · exact (senv_preserved TRANSF).2.1
  · intro s1 hinitial
    obtain ⟨s2, A, B⟩ := transf_initial_states TRANSF s1 hinitial
    exact ⟨s2, A, B, ⟨ValueAnalysis.sound_initial prog s1 hinitial,
      ValueAnalysis.nodes_positive_inv_initial prog s1 POS hinitial⟩, stateDefaultInitial hinitial⟩
  · intro s1 s2 r H hfinal
    exact transf_final_states s1 s2 r H.1 hfinal
  · intro s1 t s1' hstep s2 H
    rcases H with ⟨H, hsound, hdef⟩
    have hsound' := sound_step' S hS POS hstep hsound
    have hdef' := stateDefaultStep S hstep hdef
    rcases step_simulation_gen TRANSF S hS s1 t s1' hstep s2 H hsound.1 (regsOkOfDefault hdef) with
      ⟨s2', A, B⟩ | ⟨s2', n, A, B⟩
    · exact ⟨0, s2', Smallstep.plus_one _ _ _ _ A, Smallstep.eventually_now ⟨B, hsound', hdef'⟩⟩
    · refine ⟨n, s2', A, ?_⟩
      exact Smallstep.eventually_implies _ _ _ _ _ _
        (Smallstep.eventually_and_invariant _ _
          (fun st => (ValueAnalysis.sound_state prog st ∧ ValueAnalysis.nodes_positive_inv st) ∧
            StateDefault st) n s1' _
          (fun _ _ _ hs inv => ⟨sound_step' S hS POS hs inv.1, stateDefaultStep S hs inv.2⟩)
          B ⟨hsound', hdef'⟩)
        (fun _ h => ⟨h.1, h.2.1, h.2.2⟩)

end PRESERVATION

end CompCert.Deadcodeproof

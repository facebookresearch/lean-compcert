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
import CompCert.backend.Bounds
import CompCert.common.Separation
import CompCert.x86_64.Archi

-- Lean port of CompCert 3.17 x86/Stacklayout.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Stacklayout

/-! Machine- and ABI-dependent layout information for activation records. -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import AST Memory Separation.
-- Rocq: Require Import Bounds.
-- Rocq: Require Archi.
open CompCert.Coqlib CompCert.AST CompCert.Separation CompCert.Bounds

-- Rocq: Local Open Scope sep_scope.
open scoped CompCert.Separation

/-! The general shape of activation records is as follows,
  from bottom (lowest offsets) to top:
- For the Win64 ABI: 32 reserved bytes
- Space for outgoing arguments to function calls.
- Back link to parent frame
- Saved values of integer callee-save registers used by the function.
- Saved values of float callee-save registers used by the function.
- Local stack slots.
- Space for the stack-allocated data declared in Cminor
- Return address.
-/

def fe_ofs_arg : Int := if Archi.win64 then 32 else 0

def make_env (b : bounds) : frame_env :=
  let w := if Archi.ptr64 then 8 else 4
  let olink := align (fe_ofs_arg + 4 * b.bound_outgoing) w  /- back link -/
  let ocs := olink + w                            /- callee-saves -/
  let ol :=  align (size_callee_save_area b ocs) 8   /- locals -/
  let ostkdata := align (ol + 4 * b.bound_local) 8 /- stack data -/
  let oretaddr := align (ostkdata + b.bound_stack_data) w /- return address -/
  let sz := oretaddr + w /- total size -/
  { fe_size := sz
    fe_ofs_link := olink
    fe_ofs_retaddr := oretaddr
    fe_ofs_local := ol
    fe_ofs_callee_save := ocs
    fe_stack_data := ostkdata
    fe_used_callee_save := b.used_callee_save }

-- Lean: a sub-range of a `range` assertion (Rocq: `range_split`/`range_drop_*` inline).
private theorem range_narrow {sp : Values.block} {lo hi lo' hi' : Int} {m : Mem.mem}
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) (h : m |= range sp lo hi) : m |= range sp lo' hi' :=
  ⟨Int.le_trans h.1 hlo, Int.le_trans hhi h.2.1,
    fun i k p hi => h.2.2 i k p ⟨Int.le_trans hlo hi.1, Int.lt_of_lt_of_le hi.2 hhi⟩⟩

-- Lean: disjointness of two ranges of the same block (Rocq: by `lia` on the footprints).
private theorem ranges_disjoint {sp : Values.block} {lo1 hi1 lo2 hi2 : Int}
    (hsep : hi1 ≤ lo2) : disjoint_footprint (range sp lo1 hi1) (range sp lo2 hi2) := by
  intro b o h1 h2
  rcases h1 with ⟨_, _, hlt⟩
  rcases h2 with ⟨_, hle, _⟩
  omega

-- Lean: as `ranges_disjoint`, the second range below the first.
private theorem ranges_disjoint_rev {sp : Values.block} {lo1 hi1 lo2 hi2 : Int}
    (hsep : hi2 ≤ lo1) : disjoint_footprint (range sp lo1 hi1) (range sp lo2 hi2) := by
  intro b o h1 h2
  rcases h1 with ⟨_, hle, _⟩
  rcases h2 with ⟨_, _, hlt⟩
  omega

theorem frame_env_separated :
    ∀ b sp m P,
    let fe := make_env b
    m |= range sp 0 (fe_stack_data fe) ** range sp (fe_stack_data fe + bound_stack_data b) (fe_size fe) ** P →
    m |= range sp (fe_ofs_local fe) (fe_ofs_local fe + 4 * bound_local b)
       ** range sp fe_ofs_arg (fe_ofs_arg + 4 * bound_outgoing b)
       ** range sp (fe_ofs_link fe) (fe_ofs_link fe + Memdata.size_chunk .Mptr)
       ** range sp (fe_ofs_retaddr fe) (fe_ofs_retaddr fe + Memdata.size_chunk .Mptr)
       ** range sp (fe_ofs_callee_save fe) (size_callee_save_area b (fe_ofs_callee_save fe))
       ** P := by
  intro b sp m P _ h

  let argEnd := fe_ofs_arg + 4 * b.bound_outgoing
  let link := align argEnd 8
  let calleeSave := link + 8
  let calleeEnd := size_callee_save_area b calleeSave
  let localOfs := align calleeEnd 8
  let localEnd := localOfs + 4 * b.bound_local
  let stackData := align localEnd 8
  let upperStart := stackData + b.bound_stack_data
  let ret := align upperStart 8
  change m |= range sp 0 stackData **
    range sp upperStart (ret + 8) ** P at h
  change m |= range sp localOfs localEnd **
    range sp fe_ofs_arg argEnd **
    range sp link (link + 8) **
    range sp ret (ret + 8) **
    range sp calleeSave calleeEnd ** P
  have harg0 : 0 ≤ fe_ofs_arg := by simp [fe_ofs_arg, Archi.win64]
  have hout : 0 ≤ b.bound_outgoing := b.bound_outgoing_pos
  have hargLink : argEnd ≤ link := Coqlib.align_le _ _ (by omega)
  have hlinkCallee : link + 8 = calleeSave := rfl
  have hcalleeEnd : calleeSave ≤ calleeEnd := size_callee_save_area_incr _ _
  have hcalleeLocal : calleeEnd ≤ localOfs := Coqlib.align_le _ _ (by omega)
  have hlocalStack : localEnd ≤ stackData := Coqlib.align_le _ _ (by omega)
  have hstackUpper : stackData ≤ upperStart := by
    have := b.bound_stack_data_pos
    omega
  have hupperRet : upperStart ≤ ret := Coqlib.align_le _ _ (by omega)
  have hlocalNonneg : 0 ≤ b.bound_local := b.bound_local_pos
  have hlocal0 : 0 ≤ localOfs := by
    omega
  have harg : m |= range sp fe_ofs_arg argEnd :=
    range_narrow harg0 (Int.le_trans hargLink
      (Int.le_trans (by omega : link ≤ calleeEnd)
        (Int.le_trans hcalleeLocal (Int.le_trans (by omega : localOfs ≤ localEnd) hlocalStack)))) h.1
  have hlink : m |= range sp link (link + 8) :=
    range_narrow (by omega) (Int.le_trans (by omega : link + 8 ≤ calleeEnd)
      (Int.le_trans hcalleeLocal (Int.le_trans (by omega : localOfs ≤ localEnd) hlocalStack))) h.1
  have hcallee : m |= range sp calleeSave calleeEnd :=
    range_narrow (by omega) (Int.le_trans hcalleeLocal
      (Int.le_trans (by omega : localOfs ≤ localEnd) hlocalStack)) h.1
  have hlocal : m |= range sp localOfs localEnd :=
    range_narrow hlocal0 hlocalStack h.1
  have hret : m |= range sp ret (ret + 8) :=
    range_narrow hupperRet (Int.le_refl _) h.2.1.1
  have hstackRet : stackData ≤ ret := Int.le_trans hstackUpper hupperRet
  have hcalleeRet : calleeEnd ≤ ret :=
    Int.le_trans hcalleeLocal
      (Int.le_trans (by omega : localOfs ≤ localEnd)
        (Int.le_trans hlocalStack hstackRet))
  have lowerTail : ∀ {lo hi}, 0 ≤ lo → hi ≤ stackData →
      disjoint_footprint (range sp lo hi) P := by
    intro lo hi hlo hhi b o hr ht
    exact h.2.2 b o
      ⟨hr.1, Int.le_trans hlo hr.2.1, Int.lt_of_lt_of_le hr.2.2 hhi⟩
      (Or.inr ht)
  have retTail : disjoint_footprint (range sp ret (ret + 8)) P := by
    intro b o hr ht
    exact h.2.1.2.2 b o
      ⟨hr.1, Int.le_trans hupperRet hr.2.1, hr.2.2⟩ ht
  refine ⟨hlocal, ?_, ?_⟩
  · refine ⟨harg, ?_, ?_⟩
    · refine ⟨hlink, ?_, ?_⟩
      · refine ⟨hret, ?_, ?_⟩
        · exact ⟨hcallee, h.2.1.2.1,
            lowerTail (by omega)
              (Int.le_trans hcalleeLocal
                (Int.le_trans (by omega : localOfs ≤ localEnd) hlocalStack))⟩
        · intro b o hr hrest
          rcases hrest with hc | ht
          · exact ranges_disjoint_rev (sp := sp) hcalleeRet b o hr hc
          · exact retTail b o hr ht
      · intro b o hl hrest
        rcases hrest with hr | hrest
        · exact ranges_disjoint
              (Int.le_trans (by omega : link + 8 ≤ stackData) hstackRet) b o hl hr
        rcases hrest with hc | ht
        · exact ranges_disjoint (by omega : link + 8 ≤ calleeSave) b o hl hc
        · exact lowerTail (by omega) (by omega) b o hl ht
    · intro b o ha hrest
      rcases hrest with hl | hrest
      · exact ranges_disjoint hargLink b o ha hl
      rcases hrest with hr | hrest
      · exact ranges_disjoint (Int.le_trans hargLink
            (Int.le_trans (by omega : link ≤ stackData) hstackRet)) b o ha hr
      rcases hrest with hc | ht
      · exact ranges_disjoint (by omega : argEnd ≤ calleeSave) b o ha hc
      · exact lowerTail harg0 (by omega) b o ha ht
  · intro b o hl hrest
    rcases hrest with ha | hrest
    · exact ranges_disjoint_rev (Int.le_trans hargLink
          (Int.le_trans (by omega : link ≤ calleeEnd) hcalleeLocal)) b o hl ha
    rcases hrest with hlink' | hrest
    · exact ranges_disjoint_rev (Int.le_trans (by omega : link + 8 ≤ calleeEnd) hcalleeLocal)
          b o hl hlink'
    rcases hrest with hr | hrest
    · exact ranges_disjoint (Int.le_trans hlocalStack hstackRet) b o hl hr
    rcases hrest with hc | ht
    · exact ranges_disjoint_rev hcalleeLocal b o hl hc
    · exact lowerTail hlocal0 hlocalStack b o hl ht

theorem frame_env_range (b : bounds) :
    let fe := make_env b
    0 ≤ fe.fe_stack_data ∧ fe.fe_stack_data + b.bound_stack_data ≤ fe.fe_size := by

  let link := align (fe_ofs_arg + 4 * b.bound_outgoing) 8
  let calleeSave := link + 8
  let localOfs := align (size_callee_save_area b calleeSave) 8
  let stackData := align (localOfs + 4 * b.bound_local) 8
  let returnAddress := align (stackData + b.bound_stack_data) 8
  change 0 ≤ stackData ∧ stackData + b.bound_stack_data ≤ returnAddress + 8
  have harg : 0 ≤ fe_ofs_arg := by simp [fe_ofs_arg, Archi.win64]
  have hout : 0 ≤ b.bound_outgoing := b.bound_outgoing_pos
  have hlink : fe_ofs_arg + 4 * b.bound_outgoing ≤ link := by
    exact Coqlib.align_le _ _ (by omega)
  have hcallee : calleeSave ≤ size_callee_save_area b calleeSave :=
    size_callee_save_area_incr _ _
  have hlocal : size_callee_save_area b calleeSave ≤ localOfs := by
    exact Coqlib.align_le _ _ (by omega)
  have hstack : localOfs + 4 * b.bound_local ≤ stackData := by
    exact Coqlib.align_le _ _ (by omega)
  have hret : stackData + b.bound_stack_data ≤ returnAddress := by
    exact Coqlib.align_le _ _ (by omega)
  have hlocalNonneg : 0 ≤ b.bound_local := b.bound_local_pos
  exact ⟨by omega, by omega⟩

theorem frame_env_aligned (b : bounds) :
    let fe := make_env b
    (8 ∣ fe_ofs_arg)
    ∧ (8 ∣ fe.fe_ofs_local)
    ∧ (8 ∣ fe.fe_stack_data)
    ∧ (Memdata.align_chunk .Mptr ∣ fe.fe_ofs_link)
    ∧ (Memdata.align_chunk .Mptr ∣ fe.fe_ofs_retaddr) := by
  simp only [make_env, fe_ofs_arg, Archi.win64, Archi.ptr64,
    Memdata.align_chunk]
  constructor
  · exact ⟨0, by decide⟩
  constructor
  · exact Coqlib.align_divides _ 8 (by decide)
  constructor
  · exact Coqlib.align_divides _ 8 (by decide)
  constructor
  · exact Coqlib.align_divides _ 8 (by decide)
  · exact Coqlib.align_divides _ 8 (by decide)

end CompCert.Stacklayout

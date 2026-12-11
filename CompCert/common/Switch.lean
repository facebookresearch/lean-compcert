/- *********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the GNU Lesser General Public License as        -/
/-  published by the Free Software Foundation, either version 2.1 of   -/
/-  the License, or  (at your option) any later version.               -/
/-  This file is also distributed under the terms of the               -/
/-  INRIA Non-Commercial License Agreement.                            -/
/-                                                                     -/
/- *********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.lib.Maps
import CompCert.lib.Integers
import CompCert.common.Values

-- Lean port of CompCert 3.17 common/Switch.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Switch

/-! Multi-way branches (``switch'' statements) and their compilation
    to comparison trees. -/

-- Rocq: From Coq Require Import EqNat.
-- Rocq: Require Import Coqlib Maps Integers Values.

open CompCert.Coqlib CompCert.Maps CompCert.Integers CompCert.Values

/-- A multi-way branch is composed of a list of (key, action) pairs,
  plus a default action. -/
abbrev table : Type := List (Int × Nat)

def switch_target (n : Int) (dfl : Nat) (cases : table) : Nat :=
  match cases with
  | [] => dfl
  | (key, action) :: rem =>
      if n = key then action else switch_target n dfl rem

inductive switch_argument : Bool → Values.val → Int → Prop where
  | switch_argument_32 : ∀ i,
      switch_argument false (.Vint i) (Int.unsigned i)
  | switch_argument_64 : ∀ i,
      switch_argument true (.Vlong i) (Int64.unsigned i)
export switch_argument (switch_argument_32 switch_argument_64)

/-- Multi-way branches are translated to comparison trees.
    Each node of the tree performs either
- an equality against one of the keys;
- or a "less than" test against one of the keys;
- or a computed branch (jump table) against a range of key values. -/
inductive comptree : Type where
  | CTaction (act : Nat)
  | CTifeq (key : Int) (act : Nat) (cne : comptree)
  | CTiflt (key : Int) (clt : comptree) (cge : comptree)
  | CTjumptable (ofs : Int) (sz : Int) (acts : List Nat) (cother : comptree)
  deriving Repr, DecidableEq
export comptree (CTaction CTifeq CTiflt CTjumptable)

section COMPTREE

variable (modulus : Int)
variable (modulus_pos : modulus > 0)

def comptree_match (n : Int) (t : comptree) : Option Nat :=
  match t with
  | CTaction act => some act
  | CTifeq key act t' =>
      if n = key then some act else comptree_match n t'
  | CTiflt key t1 t2 =>
      if n < key then comptree_match n t1 else comptree_match n t2
  | CTjumptable ofs sz tbl t' =>
      let delta := zmod (n - ofs) modulus
      if delta < sz
      then list_nth_z tbl (zmod delta Int.modulus)
      else comptree_match n t'

/-- The translation from a table to a comparison tree is performed
  by untrusted Caml code (function `compile_switch` in
  file `Switchaux.ml`).  In Coq, we validate a posteriori the
  result of this function.  In other terms, we now develop
  and prove correct Coq functions that take a table and a comparison
  tree, and check that their semantics are equivalent. -/
def split_lt (pivot : Int) (cases : table) : table × table :=
  match cases with
  | [] => ([], [])
  | (key, act) :: rem =>
      let (l, r) := split_lt pivot rem
      if key < pivot
      then ((key, act) :: l, r)
      else (l, (key, act) :: r)

def split_eq (pivot : Int) (cases : table) : Option Nat × table :=
  match cases with
  | [] => (none, [])
  | (key, act) :: rem =>
      let (same, others) := split_eq pivot rem
      if key = pivot
      then (some act, others)
      else (same, (key, act) :: others)

def split_between (dfl : Nat) (ofs sz : Int) (cases : table) : ZMap.t Nat × table :=
  match cases with
  | [] => (ZMap.init dfl, [])
  | (key, act) :: rem =>
      let (inside, outside) := split_between dfl ofs sz rem
      if zmod (key - ofs) modulus < sz
      then (ZMap.set key act inside, outside)
      else (inside, (key, act) :: outside)

@[inline] def refine_low_bound (v lo : Int) :=
  if v = lo then lo + 1 else lo

@[inline] def refine_high_bound (v hi : Int) :=
  if v = hi then hi - 1 else hi

def validate_jumptable (cases : ZMap.t Nat) (tbl : List Nat) (n : Int) : Bool :=
  match tbl with
  | [] => true
  | act :: rem =>
      Nat.beq act (ZMap.get n cases)
      && validate_jumptable cases rem (n + 1)

def validate (default : Nat) (cases : table) (t : comptree) (lo hi : Int) : Bool :=
  match t with
  | CTaction act =>
      match cases with
      | [] =>
          Nat.beq act default
      | (key1, act1) :: _ =>
          decide (key1 = lo) && decide (lo = hi) && Nat.beq act act1
  | CTifeq pivot act t' =>
      decide (0 ≤ pivot) && decide (pivot < modulus) &&
      match split_eq pivot cases with
      | (none, _) =>
          false
      | (some act', others) =>
          Nat.beq act act'
          && validate default others t'
                      (refine_low_bound pivot lo)
                      (refine_high_bound pivot hi)
  | CTiflt pivot t1 t2 =>
      decide (0 ≤ pivot) && decide (pivot < modulus) &&
      match split_lt pivot cases with
      | (lcases, rcases) =>
          validate default lcases t1 lo (pivot - 1)
          && validate default rcases t2 pivot hi
  | CTjumptable ofs sz tbl t' =>
      let tbl_len := list_length_z tbl
      decide (0 ≤ ofs) && decide (ofs < modulus) &&
      decide (0 ≤ sz) && decide (sz < modulus) &&
      decide (ofs + sz ≤ modulus) && decide (sz ≤ tbl_len) && decide (sz < Int.modulus) &&
      match split_between modulus default ofs sz cases with
      | (inside, outside) =>
          validate_jumptable inside tbl ofs
          && validate default outside t' lo hi

def validate_switch (default : Nat) (cases : table) (t : comptree) :=
  validate modulus default cases t 0 (modulus - 1)

/-! Structural properties checked by validation -/

inductive wf_comptree : comptree → Prop where
  | wf_action : ∀ {act},
      wf_comptree (CTaction act)
  | wf_ifeq : ∀ {key act cne},
      0 ≤ key ∧ key < modulus → wf_comptree cne → wf_comptree (CTifeq key act cne)
  | wf_iflt : ∀ {key clt cge},
      0 ≤ key ∧ key < modulus → wf_comptree clt → wf_comptree cge →
      wf_comptree (CTiflt key clt cge)
  | wf_jumptable : ∀ {ofs sz acts cother},
      0 ≤ ofs ∧ ofs < modulus → 0 ≤ sz ∧ sz < modulus →
      wf_comptree cother →
      wf_comptree (CTjumptable ofs sz acts cother)

theorem validate_wf :
    ∀ default t cases lo hi,
    validate modulus default cases t lo hi = true →
    wf_comptree modulus t := by
  intro default t
  induction t with
  | CTaction act => intro _ _ _ _; exact .wf_action
  | CTifeq pivot action ifNe ih =>
      intro cases lo hi h
      cases hs : split_eq pivot cases with
      | mk same others =>
      cases same with
      | none => simp [validate, hs] at h
      | some expected =>
        simp only [validate, hs, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hp, _, hrest⟩ := h
        exact .wf_ifeq hp (ih _ _ _ hrest)
  | CTiflt pivot ifLt ifGe ihLt ihGe =>
      intro cases lo hi h
      simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hp, hleft, hright⟩ := h
      exact .wf_iflt hp (ihLt _ _ _ hleft) (ihGe _ _ _ hright)
  | CTjumptable offset size actions otherwise ih =>
      intro cases lo hi h
      cases hs : split_between modulus default offset size cases with
      | mk inside outside =>
      simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [hs] at h
      obtain ⟨⟨⟨⟨⟨⟨hoff, hsize0⟩, hsizeM⟩, _⟩, _⟩, _⟩, _, hrest⟩ := h
      exact .wf_jumptable hoff ⟨hsize0, hsizeM⟩ (ih _ _ _ hrest)

/-! Semantic correctness proof for validation. -/

theorem split_eq_prop :
    ∀ v default n cases optact cases',
    split_eq n cases = (optact, cases') →
    switch_target v default cases =
     (if v = n
      then match optact with | some act => act | none => default
      else switch_target v default cases') := by
  intro value default pivot cases
  induction cases with
  | nil =>
      intro found others hsplit
      simp only [split_eq, Prod.mk.injEq] at hsplit
      rcases hsplit with ⟨rfl, rfl⟩
      simp [switch_target]
  | cons entry rest ih =>
      intro found others hsplit
      rcases entry with ⟨key, action⟩
      cases hs : split_eq pivot rest with
      | mk same tail =>
        by_cases hkey : key = pivot
        · simp [split_eq, hs, hkey] at hsplit
          rcases hsplit with ⟨rfl, rfl⟩
          simp only [switch_target]
          rw [ih same tail hs]
          by_cases hv : value = pivot
          · subst value; simp [hkey]
          · simp [hv, hkey]
        · simp [split_eq, hs, hkey] at hsplit
          rcases hsplit with ⟨rfl, rfl⟩
          simp only [switch_target]
          rw [ih same tail hs]
          by_cases hv : value = pivot
          · subst value
            have hpk : pivot ≠ key := Ne.symm hkey
            simp [hpk]
          · simp [hv]

theorem split_lt_prop :
    ∀ v default n cases lcases rcases,
    split_lt n cases = (lcases, rcases) →
    switch_target v default cases =
      (if v < n
       then switch_target v default lcases
       else switch_target v default rcases) := by
  intro value default pivot cases
  induction cases with
  | nil =>
      intro left right hsplit
      simp only [split_lt, Prod.mk.injEq] at hsplit
      rcases hsplit with ⟨rfl, rfl⟩
      simp [switch_target]
  | cons entry rest ih =>
      intro left right hsplit
      rcases entry with ⟨key, action⟩
      cases hs : split_lt pivot rest with
      | mk l r =>
        by_cases hk : key < pivot
        · simp [split_lt, hs, hk] at hsplit
          rcases hsplit with ⟨rfl, rfl⟩
          simp only [switch_target]
          rw [ih l r hs]
          by_cases hvk : value = key
          · subst value; simp [hk]
          · by_cases hv : value < pivot <;> simp [hvk, hv]
        · simp [split_lt, hs, hk] at hsplit
          rcases hsplit with ⟨rfl, rfl⟩
          simp only [switch_target]
          rw [ih l r hs]
          by_cases hvk : value = key
          · subst value; simp [hk]
          · by_cases hv : value < pivot <;> simp [hvk, hv]

theorem split_between_prop :
    ∀ v default ofs sz cases inside outside,
    split_between modulus default ofs sz cases = (inside, outside) →
    switch_target v default cases =
      (if zmod (v - ofs) modulus < sz
       then ZMap.get v inside
       else switch_target v default outside) := by
  intro value default offset size cases
  induction cases with
  | nil =>
      intro inside outside hsplit
      simp only [split_between, Prod.mk.injEq] at hsplit
      rcases hsplit with ⟨rfl, rfl⟩
      simp [switch_target, ZMap.gi]
  | cons entry rest ih =>
      intro inside outside hsplit
      rcases entry with ⟨key, action⟩
      cases hs : split_between modulus default offset size rest with
      | mk ins outs =>
        by_cases hk : zmod (key - offset) modulus < size
        · simp [split_between, hs, hk] at hsplit
          rcases hsplit with ⟨rfl, rfl⟩
          simp only [switch_target]
          rw [ih ins outs hs, ZMap.gsspec]
          by_cases hvk : value = key
          · subst value; simp [hk]
          · by_cases hv : zmod (value - offset) modulus < size <;>
              simp [hvk, hv]
        · simp [split_between, hs, hk] at hsplit
          rcases hsplit with ⟨rfl, rfl⟩
          simp only [switch_target]
          rw [ih ins outs hs]
          by_cases hvk : value = key
          · subst value; simp [hk]
          · by_cases hv : zmod (value - offset) modulus < size <;>
              simp [hvk, hv]

-- Lean: `list_length_z` of the empty list (by computation in Rocq's proof).
private theorem list_length_z_nil {A : Type} : list_length_z ([] : List A) = 0 := rfl

theorem validate_jumptable_correct_rec :
    ∀ cases tbl base v,
    validate_jumptable cases tbl base = true →
    0 ≤ v ∧ v < list_length_z tbl →
    list_nth_z tbl v = some (ZMap.get (base + v) cases) := by
  intro cases tbl
  induction tbl with
  | nil =>
      intro base value _ hv
      rw [list_length_z_nil] at hv
      omega
  | cons action rest ih =>
      intro base value hvalid hv
      rw [list_length_z_cons] at hv
      simp only [validate_jumptable, Bool.and_eq_true] at hvalid
      obtain ⟨haction, hrest⟩ := hvalid
      have haction' : action = ZMap.get base cases := Nat.eq_of_beq_eq_true haction
      by_cases hv0 : value = 0
      · subst value
        simp [list_nth_z, haction']
      · simp only [list_nth_z]
        rw [if_neg hv0]
        rw [ih (base + 1) (value - 1) hrest (by omega)]
        rw [show base + 1 + (value - 1) = base + value by omega]

-- Lean: arithmetic of the jump-table index (inline in Rocq's proof).
private theorem zmod_range (value modulus : Int) (hmodulus : 0 < modulus) :
    0 ≤ zmod value modulus ∧ zmod value modulus < modulus :=
  ⟨Int.fmod_nonneg_of_pos value hmodulus, Int.fmod_lt_of_pos value hmodulus⟩

-- Lean: arithmetic of the jump-table index (inline in Rocq's proof).
private theorem zmod_sub_eq (value offset modulus : Int)
    (_hmodulus : 0 < modulus) (hvalue0 : 0 ≤ value) (hvalueM : value < modulus)
    (hoffset0 : 0 ≤ offset) (hoffsetM : offset < modulus)
    (hdelta : zmod (value - offset) modulus < modulus - offset) :
    offset + zmod (value - offset) modulus = value := by
  by_cases hvo : offset ≤ value
  · have h0 : 0 ≤ value - offset := by omega
    have hM : value - offset < modulus := by omega
    rw [zmod, Int.fmod_eq_of_lt h0 hM]
    omega
  · have h0 : 0 ≤ value - offset + modulus := by omega
    have hM : value - offset + modulus < modulus := by omega
    have hreduce : zmod (value - offset) modulus = value - offset + modulus := by
      unfold zmod
      rw [← Int.add_fmod_right (value - offset) modulus]
      exact Int.fmod_eq_of_lt h0 hM
    rw [hreduce] at hdelta
    omega

include modulus_pos in
theorem validate_jumptable_correct :
    ∀ cases tbl ofs v sz,
    validate_jumptable cases tbl ofs = true →
    zmod (v - ofs) modulus < sz →
    0 ≤ sz → 0 ≤ ofs → ofs + sz ≤ modulus →
    0 ≤ v ∧ v < modulus →
    sz ≤ list_length_z tbl →
    list_nth_z tbl (zmod (v - ofs) modulus) = some (ZMap.get v cases) := by
  intro cases actions offset value size hvalid hdeltaSize hsize0 hoffset0 hrange hv hsizeLen
  have hdelta := zmod_range (value - offset) modulus modulus_pos
  rw [validate_jumptable_correct_rec cases actions offset _ hvalid ⟨hdelta.1, by omega⟩]
  congr 2
  apply zmod_sub_eq value offset modulus modulus_pos hv.1 hv.2 hoffset0 (by omega)
  omega

include modulus_pos in
theorem validate_correct_rec :
    ∀ default v,
    0 ≤ v ∧ v < modulus →
    ∀ t cases lo hi,
    validate modulus default cases t lo hi = true →
    lo ≤ v ∧ v ≤ hi →
    comptree_match modulus v t = some (switch_target v default cases) := by
  intro default value hv tree
  induction tree with
  | CTaction action =>
      intro cases low high hvalid hlh
      cases cases with
      | nil =>
          simp only [validate] at hvalid
          have := Nat.eq_of_beq_eq_true hvalid
          subst action
          rfl
      | cons entry rest =>
          rcases entry with ⟨key, expected⟩
          simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at hvalid
          obtain ⟨⟨hkeyLow, hlowHigh⟩, haction⟩ := hvalid
          have hkey : key = value := by omega
          have := Nat.eq_of_beq_eq_true haction
          subst action
          simp [comptree_match, switch_target, hkey]
  | CTifeq pivot action ifNe ih =>
      intro cases low high hvalid hlh
      cases hs : split_eq pivot cases with
      | mk found others =>
        cases found with
        | none => simp [validate, hs] at hvalid
        | some expected =>
          simp only [validate, hs, Bool.and_eq_true] at hvalid
          obtain ⟨hp, haction, hrest⟩ := hvalid
          have := Nat.eq_of_beq_eq_true haction
          subst action
          rw [split_eq_prop value default pivot cases (some expected) others hs]
          simp only [comptree_match]
          by_cases hv' : value = pivot
          · simp [hv']
          · simp only [if_neg hv']
            apply ih others (refine_low_bound pivot low) (refine_high_bound pivot high) hrest
            constructor
            · unfold refine_low_bound
              split <;> omega
            · unfold refine_high_bound
              split <;> omega
  | CTiflt pivot ifLt ifGe ihLt ihGe =>
      intro cases low high hvalid hlh
      cases hs : split_lt pivot cases with
      | mk left right =>
        simp only [validate, hs, Bool.and_eq_true] at hvalid
        obtain ⟨hp, hleft, hright⟩ := hvalid
        rw [split_lt_prop value default pivot cases left right hs]
        simp only [comptree_match]
        by_cases hv' : value < pivot
        · simp only [if_pos hv']
          exact ihLt left low (pivot - 1) hleft ⟨hlh.1, by omega⟩
        · simp only [if_neg hv']
          exact ihGe right pivot high hright ⟨by omega, hlh.2⟩
  | CTjumptable offset size actions otherwise ih =>
      intro cases low high hvalid hlh
      cases hs : split_between modulus default offset size cases with
      | mk inside outside =>
        simp only [validate, hs, Bool.and_eq_true, decide_eq_true_eq] at hvalid
        obtain ⟨⟨⟨⟨⟨⟨hoff, hsize0⟩, hsizeM⟩, hrange⟩, hsizeLen⟩, hword⟩,
          hjump, hother⟩ := hvalid
        rw [split_between_prop modulus value default offset size cases inside outside hs]
        simp only [comptree_match]
        have hdelta := zmod_range (value - offset) modulus modulus_pos
        by_cases hd : zmod (value - offset) modulus < size
        · simp only [if_pos hd]
          rw [zmod, Int.fmod_eq_of_lt hdelta.1 (by omega)]
          exact validate_jumptable_correct modulus modulus_pos inside actions offset value size
            hjump hd hsize0 hoff.1 hrange hv hsizeLen
        · simp only [if_neg hd]
          exact ih outside low high hother hlh

def table_tree_agree
    (default : Nat) (cases : table) (t : comptree) : Prop :=
  ∀ v, 0 ≤ v ∧ v < modulus → comptree_match modulus v t = some (switch_target v default cases)

include modulus_pos in
theorem validate_switch_correct :
    ∀ default t cases,
    validate_switch modulus default cases t = true →
    wf_comptree modulus t ∧ table_tree_agree modulus default cases t := by
  intro default tree cases hvalid
  constructor
  · exact validate_wf modulus default tree cases _ _ hvalid
  · intro value hv
    exact validate_correct_rec modulus modulus_pos default value hv tree cases
      0 (modulus - 1) hvalid ⟨hv.1, by omega⟩

end COMPTREE

end CompCert.Switch

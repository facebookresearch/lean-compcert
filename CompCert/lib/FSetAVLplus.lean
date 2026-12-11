/- ********************************************************************-/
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
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.
import CompCert.lib.Coqlib
import CompCert.lib.Ordered
import CompCert.lean.support.FSetAVL

-- Lean port of CompCert 3.17 lib/FSetAVLplus.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.FSetAVLplus

/-! An extension of `FSetAVL` (finite sets as balanced binary search trees)
  with extra interval-based operations, more efficient than standard
  operations. -/

-- Rocq: From Coq Require Import FSetInterface.

-- Rocq: From Coq Require FSetAVL.
-- (Lean: the Rocq standard library's `FSetInterface`/`FSetAVL` are the Lean-only
-- `CompCert/lean/support/FSetAVL.lean`; `OrderedType` is `lib/Ordered.lean`'s.)

-- Rocq: Require Import Coqlib.
open CompCert.Coqlib
open CompCert.Ordered (OrderedType)

-- Rocq: Module Make(X: OrderedType).
/-! Lean: the functor `Module Make(X: OrderedType)` is the namespace `Make` with sections over
`X : OrderedType` (CONVENTIONS §5); `X` is implicit, determined by the type of the sets. -/
namespace Make

-- Rocq: Include FSetAVL.Make(X).
export CompCert.FSetAVL (t elt In Equal Subset Empty For_all empty mem add remove union equal fold
  for_all elements In_1 empty_1 mem_1 mem_2 add_1 add_2 add_3 remove_1 remove_2 remove_3 union_1
  union_2 union_3 equal_1 equal_2 fold_1 elements_1 elements_2 elements_3 for_all_1 for_all_2)

-- Rocq: Module Raw := MSet.Raw.
open CompCert.FSetAVL

section MEM_BETWEEN

/-! `mem_between above below s` is `true` iff there exists an element of `s`
  that belongs to the interval described by the predicates `above` and `below`.
  Using the monotonicity of `above` and `below`, the implementation of
  `mem_between` avoids traversing the subtrees of `s` that
  lie entirely outside the interval of interest. -/

variable {X : OrderedType}

variable (above_low_bound : elt X → Bool)

variable (below_high_bound : elt X → Bool)

def raw_mem_between (m : Raw.tree X) : Bool :=
  match m with
  | Raw.Leaf => false
  | Raw.Node _ l x r =>
      if above_low_bound x
      then if below_high_bound x
           then true
           else raw_mem_between l
      else raw_mem_between r

def mem_between (m : t X) : Bool := raw_mem_between above_low_bound below_high_bound m.this

variable (above_monotone :
  ∀ x1 x2, X.eq x1 x2 ∨ X.lt x1 x2 → above_low_bound x1 = true → above_low_bound x2 = true)

variable (below_monotone :
  ∀ x1 x2, X.eq x1 x2 ∨ X.lt x2 x1 → below_high_bound x1 = true → below_high_bound x2 = true)

theorem raw_mem_between_1 :
  ∀ m,
  raw_mem_between above_low_bound below_high_bound m = true →
  ∃ x, Raw.In x m ∧ above_low_bound x = true ∧ below_high_bound x = true := by
  intro m
  induction m with
  | Leaf => intro h; simp [raw_mem_between] at h
  | Node c l x r ihl ihr =>
    intro h
    simp only [raw_mem_between] at h
    cases LB : above_low_bound x <;> cases HB : below_high_bound x <;> simp only [LB, HB] at h
    · obtain ⟨x', A, B⟩ := ihr h; exact ⟨x', .InRight A, B⟩
    · obtain ⟨x', A, B⟩ := ihr h; exact ⟨x', .InRight A, B⟩
    · obtain ⟨x', A, B⟩ := ihl h; exact ⟨x', .InLeft A, B⟩
    · exact ⟨x, .IsRoot (X.eq_refl x), LB, HB⟩

include above_monotone below_monotone in
theorem raw_mem_between_2 :
  ∀ x m,
  Raw.bst m →
  Raw.In x m → above_low_bound x = true → below_high_bound x = true →
  raw_mem_between above_low_bound below_high_bound m = true := by
  intro x m hm
  induction hm with
  | BSLeaf => intro h; exact absurd h Raw.not_In_Leaf
  | @BSNode c x0 l r _ _ hlt hgt ihl ihr =>
    intro hin ha hb
    simp only [raw_mem_between]
    rcases Raw.In_node_iff.mp hin with h | e | h
    · cases LB : above_low_bound x0
      · exact absurd (above_monotone x x0 (Or.inr (hlt x h)) ha) (by simp [LB])
      · cases HB : below_high_bound x0
        · exact ihl h ha hb
        · rfl
    · have LB := above_monotone x x0 (Or.inl e) ha
      have HB := below_monotone x x0 (Or.inl e) hb
      simp [LB, HB]
    · cases LB : above_low_bound x0
      · exact ihr h ha hb
      · cases HB : below_high_bound x0
        · exact absurd (below_monotone x x0 (Or.inr (hgt x h)) hb) (by simp [HB])
        · rfl

theorem mem_between_1 :
  ∀ s,
  mem_between above_low_bound below_high_bound s = true →
  ∃ x, In x s ∧ above_low_bound x = true ∧ below_high_bound x = true := by
  intro s h; exact raw_mem_between_1 above_low_bound below_high_bound s.this h

include above_monotone below_monotone in
theorem mem_between_2 :
  ∀ x s,
  In x s → above_low_bound x = true → below_high_bound x = true →
  mem_between above_low_bound below_high_bound s = true := by
  intro x s h1 h2 h3
  exact raw_mem_between_2 above_low_bound below_high_bound above_monotone below_monotone x s.this
    s.is_ok h1 h2 h3

end MEM_BETWEEN

section ELEMENTS_BETWEEN

/-! `elements_between above below s` returns the set of elements of `s`
  that belong to the interval `above,below`. -/

variable {X : OrderedType}

variable (above_low_bound : elt X → Bool)

variable (below_high_bound : elt X → Bool)

def raw_elements_between (m : Raw.tree X) : Raw.tree X :=
  match m with
  | Raw.Leaf => Raw.Leaf
  | Raw.Node _ l x r =>
      if above_low_bound x then
        if below_high_bound x then
          Raw.join (raw_elements_between l) x (raw_elements_between r)
        else
          raw_elements_between l
      else
        raw_elements_between r

theorem In_raw_elements_between_1 :
  ∀ x m,
  Raw.In x (raw_elements_between above_low_bound below_high_bound m) → Raw.In x m := by
  intro x m
  induction m with
  | Leaf => intro h; exact h
  | Node c l y r ihl ihr =>
    intro h
    simp only [raw_elements_between] at h
    rw [Raw.In_node_iff]
    cases LB : above_low_bound y <;> cases RB : below_high_bound y <;> simp only [LB, RB] at h
    · exact Or.inr (Or.inr (ihr h))
    · exact Or.inr (Or.inr (ihr h))
    · exact Or.inl (ihl h)
    · rcases Raw.join_spec.mp h with e | h | h
      · exact Or.inr (Or.inl e)
      · exact Or.inl (ihl h)
      · exact Or.inr (Or.inr (ihr h))

theorem raw_elements_between_ok :
  ∀ m, Raw.bst m → Raw.bst (raw_elements_between above_low_bound below_high_bound m) := by
  intro m hm
  induction hm with
  | BSLeaf => exact .BSLeaf
  | @BSNode c x l r _ _ hlt hgt ihl ihr =>
    simp only [raw_elements_between]
    cases LB : above_low_bound x <;> cases RB : below_high_bound x
    · exact ihr
    · exact ihr
    · exact ihl
    · apply Raw.join_ok ihl ihr
      · intro y hy; exact hlt y (In_raw_elements_between_1 above_low_bound below_high_bound y l hy)
      · intro y hy; exact hgt y (In_raw_elements_between_1 above_low_bound below_high_bound y r hy)

def elements_between (s : t X) : t X :=
  MSet.Mkt (raw_elements_between above_low_bound below_high_bound s.this)
    (raw_elements_between_ok above_low_bound below_high_bound s.this s.is_ok)

variable (above_monotone :
  ∀ x1 x2, X.eq x1 x2 ∨ X.lt x1 x2 → above_low_bound x1 = true → above_low_bound x2 = true)

variable (below_monotone :
  ∀ x1 x2, X.eq x1 x2 ∨ X.lt x2 x1 → below_high_bound x1 = true → below_high_bound x2 = true)

include above_monotone below_monotone in
theorem In_raw_elements_between_2 :
  ∀ x m,
  Raw.In x (raw_elements_between above_low_bound below_high_bound m) →
  above_low_bound x = true ∧ below_high_bound x = true := by
  intro x m
  induction m with
  | Leaf => intro h; exact absurd h Raw.not_In_Leaf
  | Node c l y r ihl ihr =>
    intro h
    simp only [raw_elements_between] at h
    cases LB : above_low_bound y <;> cases RB : below_high_bound y <;> simp only [LB, RB] at h
    · exact ihr h
    · exact ihr h
    · exact ihl h
    · rcases Raw.join_spec.mp h with e | h | h
      · exact ⟨above_monotone y x (Or.inl (X.eq_sym _ _ e)) LB,
          below_monotone y x (Or.inl (X.eq_sym _ _ e)) RB⟩
      · exact ihl h
      · exact ihr h

include above_monotone below_monotone in
theorem In_raw_elements_between_3 :
  ∀ x m,
  Raw.bst m →
  Raw.In x m → above_low_bound x = true → below_high_bound x = true →
  Raw.In x (raw_elements_between above_low_bound below_high_bound m) := by
  intro x m hm
  induction hm with
  | BSLeaf => intro h; exact absurd h Raw.not_In_Leaf
  | @BSNode c x0 l r _ _ hlt hgt ihl ihr =>
    intro hin ha hb
    simp only [raw_elements_between]
    rcases Raw.In_node_iff.mp hin with h | e | h
    · cases LB : above_low_bound x0
      · exact absurd (above_monotone x x0 (Or.inr (hlt x h)) ha) (by simp [LB])
      · cases RB : below_high_bound x0
        · exact ihl h ha hb
        · exact Raw.join_spec.mpr (Or.inr (Or.inl (ihl h ha hb)))
    · have LB := above_monotone x x0 (Or.inl e) ha
      have RB := below_monotone x x0 (Or.inl e) hb
      simp only [LB, RB, if_true]
      exact Raw.join_spec.mpr (Or.inl e)
    · cases LB : above_low_bound x0
      · exact ihr h ha hb
      · cases RB : below_high_bound x0
        · exact absurd (below_monotone x x0 (Or.inr (hgt x h)) hb) (by simp [RB])
        · exact Raw.join_spec.mpr (Or.inr (Or.inr (ihr h ha hb)))

include above_monotone below_monotone in
theorem elements_between_iff :
  ∀ x s,
  In x (elements_between above_low_bound below_high_bound s) ↔
    In x s ∧ above_low_bound x = true ∧ below_high_bound x = true := by
  intro x s
  constructor
  · intro h
    exact ⟨In_raw_elements_between_1 above_low_bound below_high_bound x s.this h,
      In_raw_elements_between_2 above_low_bound below_high_bound above_monotone below_monotone
        x s.this h⟩
  · rintro ⟨A, B, C⟩
    exact In_raw_elements_between_3 above_low_bound below_high_bound above_monotone
      below_monotone x s.this s.is_ok A B C

end ELEMENTS_BETWEEN

section FOR_ALL_BETWEEN

/-! `for_all_between pred above below s` is `true` iff all elements of `s`
  in a given variation interval satisfy predicate `pred`.
  The variation interval is given by two predicates `above` and `below`
  which must both hold if the element is part of the interval.
  Using the monotonicity of `above` and `below`, the implementation of
  `for_all_between` avoids traversing the subtrees of `s` that
  lie entirely outside the interval of interest. -/

variable {X : OrderedType}

variable (pred : elt X → Bool)

variable (above_low_bound : elt X → Bool)

variable (below_high_bound : elt X → Bool)

def raw_for_all_between (m : Raw.tree X) : Bool :=
  match m with
  | Raw.Leaf => true
  | Raw.Node _ l x r =>
      if above_low_bound x
      then if below_high_bound x
           then raw_for_all_between l && pred x && raw_for_all_between r
           else raw_for_all_between l
      else raw_for_all_between r

def for_all_between (m : t X) : Bool :=
  raw_for_all_between pred above_low_bound below_high_bound m.this

variable (pred_compat :
  ∀ x1 x2, X.eq x1 x2 → pred x1 = pred x2)

variable (above_monotone :
  ∀ x1 x2, X.eq x1 x2 ∨ X.lt x1 x2 → above_low_bound x1 = true → above_low_bound x2 = true)

variable (below_monotone :
  ∀ x1 x2, X.eq x1 x2 ∨ X.lt x2 x1 → below_high_bound x1 = true → below_high_bound x2 = true)

include pred_compat above_monotone below_monotone in
theorem raw_for_all_between_1 :
  ∀ x m,
  Raw.bst m →
  raw_for_all_between pred above_low_bound below_high_bound m = true →
  Raw.In x m →
  above_low_bound x = true →
  below_high_bound x = true →
  pred x = true := by
  intro x m hm
  induction hm with
  | BSLeaf => intro _ h; exact absurd h Raw.not_In_Leaf
  | @BSNode c x0 l r _ _ hlt hgt ihl ihr =>
    intro H1 H2 ha hb
    simp only [raw_for_all_between] at H1
    cases LB : above_low_bound x0 <;> cases HB : below_high_bound x0 <;>
      simp only [LB, HB, if_true, Bool.false_eq_true, if_false, Bool.and_eq_true] at H1
    · -- below interval
      rcases Raw.In_node_iff.mp H2 with h | e | h
      · exact absurd (above_monotone x x0 (Or.inr (hlt x h)) ha) (by simp [LB])
      · exact absurd (above_monotone x x0 (Or.inl e) ha) (by simp [LB])
      · exact ihr H1 h ha hb
    · rcases Raw.In_node_iff.mp H2 with h | e | h
      · exact absurd (above_monotone x x0 (Or.inr (hlt x h)) ha) (by simp [LB])
      · exact absurd (above_monotone x x0 (Or.inl e) ha) (by simp [LB])
      · exact ihr H1 h ha hb
    · -- above interval
      rcases Raw.In_node_iff.mp H2 with h | e | h
      · exact ihl H1 h ha hb
      · exact absurd (below_monotone x x0 (Or.inl e) hb) (by simp [HB])
      · exact absurd (below_monotone x x0 (Or.inr (hgt x h)) hb) (by simp [HB])
    · -- in interval
      obtain ⟨⟨A, B⟩, C⟩ := H1
      rcases Raw.In_node_iff.mp H2 with h | e | h
      · exact ihl A h ha hb
      · rw [pred_compat x x0 e]; exact B
      · exact ihr C h ha hb

theorem raw_for_all_between_2 :
  ∀ m,
  Raw.bst m →
  (∀ x, Raw.In x m → above_low_bound x = true → below_high_bound x = true → pred x = true) →
  raw_for_all_between pred above_low_bound below_high_bound m = true := by
  intro m hm
  induction hm with
  | BSLeaf => intro _; rfl
  | @BSNode c x l r _ _ _ _ ihl ihr =>
    intro H1
    simp only [raw_for_all_between]
    cases LB : above_low_bound x <;> cases HB : below_high_bound x <;>
      simp only [if_true, Bool.false_eq_true, if_false, Bool.and_eq_true]
    · exact ihr (fun y hy => H1 y (.InRight hy))
    · exact ihr (fun y hy => H1 y (.InRight hy))
    · exact ihl (fun y hy => H1 y (.InLeft hy))
    · exact ⟨⟨ihl (fun y hy => H1 y (.InLeft hy)), H1 x (.IsRoot (X.eq_refl x)) LB HB⟩,
        ihr (fun y hy => H1 y (.InRight hy))⟩

include pred_compat above_monotone below_monotone in
theorem for_all_between_iff :
  ∀ s,
  for_all_between pred above_low_bound below_high_bound s = true ↔
    (∀ x, In x s → above_low_bound x = true → below_high_bound x = true → pred x = true) := by
  intro s
  constructor
  · intro h x hx ha hb
    exact raw_for_all_between_1 pred above_low_bound below_high_bound pred_compat above_monotone
      below_monotone x s.this s.is_ok h hx ha hb
  · intro h
    exact raw_for_all_between_2 pred above_low_bound below_high_bound s.this s.is_ok h

end FOR_ALL_BETWEEN

section PARTITION_BETWEEN

variable {X : OrderedType}

variable (above_low_bound : elt X → Bool)

variable (below_high_bound : elt X → Bool)

def raw_partition_between (m : Raw.tree X) : Raw.tree X × Raw.tree X :=
  match m with
  | Raw.Leaf => (Raw.Leaf, Raw.Leaf)
  | Raw.Node _ l x r =>
      if above_low_bound x then
        if below_high_bound x then
          (let (l1, l2) := raw_partition_between l
           let (r1, r2) := raw_partition_between r
           (Raw.join l1 x r1, Raw.concat l2 r2))
        else
          (let (l1, l2) := raw_partition_between l
           (l1, Raw.join l2 x r))
      else
        (let (r1, r2) := raw_partition_between r
         (r1, Raw.join l x r2))

theorem In_raw_partition_between_1 :
  ∀ x m,
  Raw.In x (raw_partition_between above_low_bound below_high_bound m).1 → Raw.In x m := by
  intro x m
  induction m with
  | Leaf => intro h; exact h
  | Node c l y r ihl ihr =>
    intro h
    simp only [raw_partition_between] at h
    rw [Raw.In_node_iff]
    cases LB : above_low_bound y <;> cases RB : below_high_bound y <;>
      simp only [LB, RB, if_true, Bool.false_eq_true, if_false] at h
    · exact Or.inr (Or.inr (ihr h))
    · exact Or.inr (Or.inr (ihr h))
    · exact Or.inl (ihl h)
    · rcases Raw.join_spec.mp h with e | h | h
      · exact Or.inr (Or.inl e)
      · exact Or.inl (ihl h)
      · exact Or.inr (Or.inr (ihr h))

theorem In_raw_partition_between_2 :
  ∀ x m,
  Raw.In x (raw_partition_between above_low_bound below_high_bound m).2 → Raw.In x m := by
  intro x m
  induction m with
  | Leaf => intro h; exact h
  | Node c l y r ihl ihr =>
    intro h
    simp only [raw_partition_between] at h
    rw [Raw.In_node_iff]
    cases LB : above_low_bound y <;> cases RB : below_high_bound y <;>
      simp only [LB, RB, if_true, Bool.false_eq_true, if_false] at h
    · rcases Raw.join_spec.mp h with e | h | h
      · exact Or.inr (Or.inl e)
      · exact Or.inl h
      · exact Or.inr (Or.inr (ihr h))
    · rcases Raw.join_spec.mp h with e | h | h
      · exact Or.inr (Or.inl e)
      · exact Or.inl h
      · exact Or.inr (Or.inr (ihr h))
    · rcases Raw.join_spec.mp h with e | h | h
      · exact Or.inr (Or.inl e)
      · exact Or.inl (ihl h)
      · exact Or.inr (Or.inr h)
    · rcases Raw.concat_spec.mp h with h | h
      · exact Or.inl (ihl h)
      · exact Or.inr (Or.inr (ihr h))

theorem raw_partition_between_ok :
  ∀ m, Raw.bst m →
    Raw.bst (raw_partition_between above_low_bound below_high_bound m).1 ∧
    Raw.bst (raw_partition_between above_low_bound below_high_bound m).2 := by
  intro m hm
  induction hm with
  | BSLeaf => exact ⟨.BSLeaf, .BSLeaf⟩
  | @BSNode c x l r hl hr hlt hgt ihl ihr =>
    obtain ⟨L1, L2⟩ := ihl
    obtain ⟨R1, R2⟩ := ihr
    have i1l := In_raw_partition_between_1 above_low_bound below_high_bound (m := l)
    have i1r := In_raw_partition_between_1 above_low_bound below_high_bound (m := r)
    have i2l := In_raw_partition_between_2 above_low_bound below_high_bound (m := l)
    have i2r := In_raw_partition_between_2 above_low_bound below_high_bound (m := r)
    simp only [raw_partition_between]
    cases LB : above_low_bound x <;> cases RB : below_high_bound x <;>
      simp only [if_true, Bool.false_eq_true, if_false]
    · exact ⟨R1, Raw.join_ok hl R2 hlt (fun y hy => hgt y (i2r y hy))⟩
    · exact ⟨R1, Raw.join_ok hl R2 hlt (fun y hy => hgt y (i2r y hy))⟩
    · exact ⟨L1, Raw.join_ok L2 hr (fun y hy => hlt y (i2l y hy)) hgt⟩
    · refine ⟨Raw.join_ok L1 R1 (fun y hy => hlt y (i1l y hy)) (fun y hy => hgt y (i1r y hy)),
        Raw.concat_ok L2 R2 ?_⟩
      intro y1 y2 h1 h2
      exact X.lt_trans _ _ _ (hlt y1 (i2l y1 h1)) (hgt y2 (i2r y2 h2))

variable (above_monotone :
  ∀ x1 x2, X.eq x1 x2 ∨ X.lt x1 x2 → above_low_bound x1 = true → above_low_bound x2 = true)

variable (below_monotone :
  ∀ x1 x2, X.eq x1 x2 ∨ X.lt x2 x1 → below_high_bound x1 = true → below_high_bound x2 = true)

include above_monotone below_monotone in
theorem In_raw_partition_between_3 :
  ∀ x m,
  Raw.In x (raw_partition_between above_low_bound below_high_bound m).1 →
  above_low_bound x = true ∧ below_high_bound x = true := by
  intro x m
  induction m with
  | Leaf => intro h; exact absurd h Raw.not_In_Leaf
  | Node c l y r ihl ihr =>
    intro h
    simp only [raw_partition_between] at h
    cases LB : above_low_bound y <;> cases RB : below_high_bound y <;>
      simp only [LB, RB, if_true, Bool.false_eq_true, if_false] at h
    · exact ihr h
    · exact ihr h
    · exact ihl h
    · rcases Raw.join_spec.mp h with e | h | h
      · exact ⟨above_monotone y x (Or.inl (X.eq_sym _ _ e)) LB,
          below_monotone y x (Or.inl (X.eq_sym _ _ e)) RB⟩
      · exact ihl h
      · exact ihr h

include above_monotone below_monotone in
theorem In_raw_partition_between_4 :
  ∀ x m,
  Raw.bst m →
  Raw.In x (raw_partition_between above_low_bound below_high_bound m).2 →
  above_low_bound x = false ∨ below_high_bound x = false := by
  intro x m hm
  induction hm with
  | BSLeaf => intro h; exact absurd h Raw.not_In_Leaf
  | @BSNode c x0 l r _ _ hlt hgt ihl ihr =>
    intro h
    simp only [raw_partition_between] at h
    cases LB : above_low_bound x0 <;> cases RB : below_high_bound x0 <;>
      simp only [LB, RB, if_true, Bool.false_eq_true, if_false] at h
    · -- below interval
      rcases Raw.join_spec.mp h with e | h | h
      · left; cases A : above_low_bound x
        · rfl
        · exact absurd (above_monotone x x0 (Or.inl e) A) (by simp [LB])
      · left; cases A : above_low_bound x
        · rfl
        · exact absurd (above_monotone x x0 (Or.inr (hlt x h)) A) (by simp [LB])
      · exact ihr h
    · rcases Raw.join_spec.mp h with e | h | h
      · left; cases A : above_low_bound x
        · rfl
        · exact absurd (above_monotone x x0 (Or.inl e) A) (by simp [LB])
      · left; cases A : above_low_bound x
        · rfl
        · exact absurd (above_monotone x x0 (Or.inr (hlt x h)) A) (by simp [LB])
      · exact ihr h
    · -- above interval
      rcases Raw.join_spec.mp h with e | h | h
      · right; cases B : below_high_bound x
        · rfl
        · exact absurd (below_monotone x x0 (Or.inl e) B) (by simp [RB])
      · exact ihl h
      · right; cases B : below_high_bound x
        · rfl
        · exact absurd (below_monotone x x0 (Or.inr (hgt x h)) B) (by simp [RB])
    · rcases Raw.concat_spec.mp h with h | h
      · exact ihl h
      · exact ihr h

include above_monotone below_monotone in
theorem In_raw_partition_between_5 :
  ∀ x m,
  Raw.bst m →
  Raw.In x m → above_low_bound x = true → below_high_bound x = true →
  Raw.In x (raw_partition_between above_low_bound below_high_bound m).1 := by
  intro x m hm
  induction hm with
  | BSLeaf => intro h; exact absurd h Raw.not_In_Leaf
  | @BSNode c x0 l r _ _ hlt hgt ihl ihr =>
    intro hin ha hb
    simp only [raw_partition_between]
    rcases Raw.In_node_iff.mp hin with h | e | h
    · cases LB : above_low_bound x0
      · exact absurd (above_monotone x x0 (Or.inr (hlt x h)) ha) (by simp [LB])
      · cases RB : below_high_bound x0
        · exact ihl h ha hb
        · exact Raw.join_spec.mpr (Or.inr (Or.inl (ihl h ha hb)))
    · have LB := above_monotone x x0 (Or.inl e) ha
      have RB := below_monotone x x0 (Or.inl e) hb
      simp only [LB, RB, if_true]
      exact Raw.join_spec.mpr (Or.inl e)
    · cases LB : above_low_bound x0
      · exact ihr h ha hb
      · cases RB : below_high_bound x0
        · exact absurd (below_monotone x x0 (Or.inr (hgt x h)) hb) (by simp [RB])
        · exact Raw.join_spec.mpr (Or.inr (Or.inr (ihr h ha hb)))

include above_monotone below_monotone in
theorem In_raw_partition_between_6 :
  ∀ x m,
  Raw.bst m →
  Raw.In x m → above_low_bound x = false ∨ below_high_bound x = false →
  Raw.In x (raw_partition_between above_low_bound below_high_bound m).2 := by
  intro x m hm
  induction hm with
  | BSLeaf => intro h; exact absurd h Raw.not_In_Leaf
  | @BSNode c x0 l r _ _ hlt hgt ihl ihr =>
    intro hin hout
    simp only [raw_partition_between]
    cases LB : above_low_bound x0 <;> cases RB : below_high_bound x0 <;>
      simp only [if_true, Bool.false_eq_true, if_false]
    · rcases Raw.In_node_iff.mp hin with h | e | h
      · exact Raw.join_spec.mpr (Or.inr (Or.inl h))
      · exact Raw.join_spec.mpr (Or.inl e)
      · exact Raw.join_spec.mpr (Or.inr (Or.inr (ihr h hout)))
    · rcases Raw.In_node_iff.mp hin with h | e | h
      · exact Raw.join_spec.mpr (Or.inr (Or.inl h))
      · exact Raw.join_spec.mpr (Or.inl e)
      · exact Raw.join_spec.mpr (Or.inr (Or.inr (ihr h hout)))
    · rcases Raw.In_node_iff.mp hin with h | e | h
      · exact Raw.join_spec.mpr (Or.inr (Or.inl (ihl h hout)))
      · exact Raw.join_spec.mpr (Or.inl e)
      · exact Raw.join_spec.mpr (Or.inr (Or.inr h))
    · rcases Raw.In_node_iff.mp hin with h | e | h
      · exact Raw.concat_spec.mpr (Or.inl (ihl h hout))
      · have A := above_monotone x0 x (Or.inl (X.eq_sym _ _ e)) LB
        have B := below_monotone x0 x (Or.inl (X.eq_sym _ _ e)) RB
        rcases hout with h | h <;> simp [h] at A B
      · exact Raw.concat_spec.mpr (Or.inr (ihr h hout))

def partition_between (s : t X) : t X × t X :=
  let p := raw_partition_between above_low_bound below_high_bound s.this
  (MSet.Mkt p.1 (raw_partition_between_ok above_low_bound below_high_bound s.this s.is_ok).1,
   MSet.Mkt p.2 (raw_partition_between_ok above_low_bound below_high_bound s.this s.is_ok).2)

include above_monotone below_monotone in
theorem partition_between_iff_1 :
  ∀ x s,
  In x (partition_between above_low_bound below_high_bound s).1 ↔
  In x s ∧ above_low_bound x = true ∧ below_high_bound x = true := by
  intro x s
  constructor
  · intro h
    exact ⟨In_raw_partition_between_1 above_low_bound below_high_bound x s.this h,
      In_raw_partition_between_3 above_low_bound below_high_bound above_monotone below_monotone
        x s.this h⟩
  · rintro ⟨A, B, C⟩
    exact In_raw_partition_between_5 above_low_bound below_high_bound above_monotone
      below_monotone x s.this s.is_ok A B C

include above_monotone below_monotone in
theorem partition_between_iff_2 :
  ∀ x s,
  In x (partition_between above_low_bound below_high_bound s).2 ↔
  In x s ∧ (above_low_bound x = false ∨ below_high_bound x = false) := by
  intro x s
  constructor
  · intro h
    exact ⟨In_raw_partition_between_2 above_low_bound below_high_bound x s.this h,
      In_raw_partition_between_4 above_low_bound below_high_bound above_monotone below_monotone
        x s.this s.is_ok h⟩
  · rintro ⟨A, B⟩
    exact In_raw_partition_between_6 above_low_bound below_high_bound above_monotone
      below_monotone x s.this s.is_ok A B

end PARTITION_BETWEEN

end Make

end CompCert.FSetAVLplus

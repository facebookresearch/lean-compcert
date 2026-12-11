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

-- Lean port of CompCert 3.17 lib/Heaps.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Heaps

/-! A heap data structure. -/

/-! The implementation uses splay heaps, following C. Okasaki,
    "Purely functional data structures", section 5.4.
    One difference: we eliminate duplicate elements.
    (If an element is already in a heap, inserting it again does nothing.) -/

-- Rocq: From Coq Require Import FunInd FSets.
-- Rocq: Require Import Coqlib Ordered.
open CompCert.Coqlib CompCert.Ordered

/- To avoid useless definitions of inductors in extracted code. -/
-- Rocq: Local Unset Elimination Schemes.
-- Rocq: Local Unset Case Analysis Schemes.

/-! Lean: the functor `Module SplayHeapSet(E: OrderedType)` is the namespace `SplayHeapSet` with a
section over `E : OrderedType` (CONVENTIONS §5); `E` is implicit after the declarations of the
types `R.heap` and `t`. -/
namespace SplayHeapSet

section
variable (E : OrderedType)

/-! "Raw" implementation.  The "is a binary search tree" invariant
    is proved separately. -/

namespace R

inductive heap : Type where
  | Empty
  | Node (l : heap) (x : E.t) (r : heap)

export heap (Empty Node)

variable {E}

def partition (pivot : E.t) (h : heap E) : heap E × heap E :=
  match h with
  | Empty => (Empty, Empty)
  | Node a x b =>
      match E.compare x pivot with
      | .EQ _ => (a, b)
      | .LT _ =>
        match b with
        | Empty => (h, Empty)
        | Node b1 y b2 =>
            match E.compare y pivot with
            | .EQ _ => (Node a x b1, b2)
            | .LT _ =>
              let (small, big) := partition pivot b2
              (Node (Node a x b1) y small, big)
            | .GT _ =>
              let (small, big) := partition pivot b1
              (Node a x small, Node big y b2)
      | .GT _ =>
        match a with
        | Empty => (Empty, h)
        | Node a1 y a2 =>
            match E.compare y pivot with
            | .EQ _ => (a1, Node a2 x b)
            | .LT _ =>
              let (small, big) := partition pivot a2
              (Node a1 y small, Node big x b)
            | .GT _ =>
              let (small, big) := partition pivot a1
              (small, Node big y (Node a2 x b))

def insert (x : E.t) (h : heap E) : heap E :=
  let (a, b) := partition x h
  Node a x b

def findMin (h : heap E) : Option E.t :=
  match h with
  | Empty => none
  | Node Empty x _b => some x
  | Node a _x _b => findMin a

def deleteMin (h : heap E) : heap E :=
  match h with
  | Empty => Empty
  | Node Empty _x b => b
  | Node (Node Empty _x b) y c => Node b y c
  | Node (Node a x b) y c => Node (deleteMin a) x (Node b y c)

def findMax (h : heap E) : Option E.t :=
  match h with
  | Empty => none
  | Node _a x Empty => some x
  | Node _a _x b => findMax b

def deleteMax (h : heap E) : heap E :=
  match h with
  | Empty => Empty
  | Node b _x Empty => b
  | Node b x (Node c _y Empty) => Node b x c
  | Node a x (Node b y c) => Node (Node a x b) y (deleteMax c)

/-! Induction principles for some of the operators. -/

/-- Lean: Rocq's `Scheme heap_ind := Induction for heap Sort Prop`, from the recursor. -/
theorem heap_ind {motive : heap E → Prop}
    (f : motive Empty)
    (f0 : ∀ l x r, motive l → motive r → motive (Node l x r)) :
    ∀ h, motive h :=
  fun h => @heap.rec E motive f f0 h

-- Rocq: Functional Scheme partition_ind := Induction for partition Sort Prop.
-- Rocq: Functional Scheme deleteMin_ind := Induction for deleteMin Sort Prop.
-- Rocq: Functional Scheme deleteMax_ind := Induction for deleteMax Sort Prop.
-- Lean: these are Lean's functional induction principles `partition.induct`, `deleteMin.induct`,
-- `deleteMax.induct`, generated with the definitions (used through `fun_induction`).

/-! Specification -/

def In (x : E.t) (h : heap E) : Prop :=
  match h with
  | Empty => False
  | Node a y b => In x a ∨ E.eq x y ∨ In x b

/-! Invariants -/

def lt_heap (h : heap E) (x : E.t) : Prop :=
  match h with
  | Empty => True
  | Node a y b => lt_heap a x ∧ E.lt y x ∧ lt_heap b x

def gt_heap (h : heap E) (x : E.t) : Prop :=
  match h with
  | Empty => True
  | Node a y b => gt_heap a x ∧ E.lt x y ∧ gt_heap b x

def bst (h : heap E) : Prop :=
  match h with
  | Empty => True
  | Node a x b => bst a ∧ bst b ∧ lt_heap a x ∧ gt_heap b x

def le (x y : E.t) := E.eq x y ∨ E.lt x y

theorem le_lt_trans :
    ∀ x1 x2 x3 : E.t, le x1 x2 → E.lt x2 x3 → E.lt x1 x3 := by
  intro x1 x2 x3 h1 h2
  rcases h1 with h1 | h1
  · cases E.compare x1 x3 with
    | LT l => exact l
    | EQ e => exact absurd (E.eq_trans _ _ _ (E.eq_sym _ _ h1) e) (E.lt_not_eq _ _ h2)
    | GT l => exact absurd (E.eq_sym _ _ h1) (E.lt_not_eq _ _ (E.lt_trans _ _ _ h2 l))
  · exact E.lt_trans _ _ _ h1 h2

theorem lt_le_trans :
    ∀ x1 x2 x3 : E.t, E.lt x1 x2 → le x2 x3 → E.lt x1 x3 := by
  intro x1 x2 x3 h1 h2
  rcases h2 with h2 | h2
  · cases E.compare x1 x3 with
    | LT l => exact l
    | EQ e => exact absurd (E.eq_trans _ _ _ e (E.eq_sym _ _ h2)) (E.lt_not_eq _ _ h1)
    | GT l => exact absurd (E.eq_sym _ _ h2) (E.lt_not_eq _ _ (E.lt_trans _ _ _ l h1))
  · exact E.lt_trans _ _ _ h1 h2

theorem le_trans :
    ∀ x1 x2 x3 : E.t, le x1 x2 → le x2 x3 → le x1 x3 := by
  intro x1 x2 x3 h1 h2
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact Or.inl (E.eq_trans _ _ _ h1 h2)
    · exact Or.inr (le_lt_trans _ _ _ (Or.inl h1) h2)
  · exact Or.inr (lt_le_trans _ _ _ h1 h2)

theorem lt_heap_trans :
    ∀ x y : E.t, le x y →
    ∀ h, lt_heap h x → lt_heap h y := by
  intro x y H h
  induction h with
  | Empty => intro; trivial
  | Node a z b iha ihb =>
    intro ⟨h1, h2, h3⟩
    exact ⟨iha h1, lt_le_trans _ _ _ h2 H, ihb h3⟩

theorem gt_heap_trans :
    ∀ x y : E.t, le y x →
    ∀ h, gt_heap h x → gt_heap h y := by
  intro x y H h
  induction h with
  | Empty => intro; trivial
  | Node a z b iha ihb =>
    intro ⟨h1, h2, h3⟩
    exact ⟨iha h1, le_lt_trans _ _ _ H h2, ihb h3⟩

/-! Properties of `partition` -/

theorem In_partition :
    ∀ x pivot, ¬E.eq x pivot →
    ∀ h, bst h → (In x h ↔ In x (partition pivot h).fst ∨ In x (partition pivot h).snd) := by
  intro x pivot NEQ h0
  have := E.eq_trans
  fun_induction partition pivot h0 <;> simp only [In, bst] at * <;> grind

theorem partition_lt :
    ∀ x pivot (h : heap E),
    lt_heap h x → lt_heap (partition pivot h).fst x ∧ lt_heap (partition pivot h).snd x := by
  intro x pivot h0
  fun_induction partition pivot h0 <;> simp only [lt_heap] at * <;> grind

theorem partition_gt :
    ∀ x pivot (h : heap E),
    gt_heap h x → gt_heap (partition pivot h).fst x ∧ gt_heap (partition pivot h).snd x := by
  intro x pivot h0
  fun_induction partition pivot h0 <;> simp only [gt_heap] at * <;> grind

theorem partition_split :
    ∀ pivot (h : heap E),
    bst h → lt_heap (partition pivot h).fst pivot ∧ gt_heap (partition pivot h).snd pivot := by
  intro pivot h0
  have ltt := @lt_heap_trans E
  have gtt := @gt_heap_trans E
  have esym := E.eq_sym
  fun_induction partition pivot h0 <;> simp only [lt_heap, gt_heap, bst, le] at * <;> grind

theorem partition_bst :
    ∀ pivot (h : heap E),
    bst h →
    bst (partition pivot h).fst ∧ bst (partition pivot h).snd := by
  intro pivot h0
  have ltt := @lt_heap_trans E
  have gtt := @gt_heap_trans E
  have plt := @partition_lt E
  have pgt := @partition_gt E
  fun_induction partition pivot h0 <;> simp only [lt_heap, gt_heap, bst, le] at * <;> grind

/-! Properties of `insert` -/

theorem insert_bst :
    ∀ x (h : heap E), bst h → bst (insert x h) := by
  intro x h H
  have h1 := partition_bst x h H
  have h2 := partition_split x h H
  simp only [insert, bst]
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

theorem In_insert :
    ∀ x h y, bst h → (In y (insert x h) ↔ E.eq y x ∨ In y h) := by
  intro x h y H
  simp only [insert, In]
  by_cases H0 : E.eq y x
  · simp only [H0, true_or, or_true]
  · rw [In_partition y x H0 h H]
    simp only [H0, false_or]

/-! Properties of `findMin` and `deleteMin` -/

theorem deleteMin_lt :
    ∀ x (h : heap E), lt_heap h x → lt_heap (deleteMin h) x := by
  intro x h0
  fun_induction deleteMin h0 <;> simp only [lt_heap] at * <;> grind

theorem deleteMin_bst :
    ∀ h : heap E, bst h → bst (deleteMin h) := by
  intro h0
  have dlt := @deleteMin_lt E
  have gtt := @gt_heap_trans E
  fun_induction deleteMin h0 <;> simp only [lt_heap, gt_heap, bst, le] at * <;> grind

theorem In_deleteMin :
    ∀ y x (h : heap E),
    findMin h = some x →
    (In y h ↔ E.eq y x ∨ In y (deleteMin h)) := by
  intro y x h0
  fun_induction deleteMin h0 <;> simp only [findMin, In] at * <;> grind [findMin]

theorem gt_heap_In :
    ∀ x y h, gt_heap h x → In y h → E.lt x y := by
  intro x y h
  induction h with
  | Empty => intro _ H; exact H.elim
  | Node a z b iha ihb =>
    intro ⟨h1, h2, h3⟩ H
    rcases H with H | H | H
    · exact iha h1 H
    · exact lt_le_trans _ _ _ h2 (Or.inl (E.eq_sym _ _ H))
    · exact ihb h3 H

theorem findMin_min :
    ∀ x (h : heap E), findMin h = some x → bst h → ∀ y, In y h → le x y := by
  intro x h
  induction h with
  | Empty => intro H; simp [findMin] at H
  | Node a z b iha _ =>
    intro H B y Hy
    obtain ⟨B1, B2, B3, B4⟩ := B
    cases a with
    | Empty =>
      simp only [findMin, Option.some.injEq] at H
      subst H
      rcases Hy with Hy | Hy | Hy
      · exact Hy.elim
      · exact Or.inl (E.eq_sym _ _ Hy)
      · exact Or.inr (gt_heap_In _ _ _ B4 Hy)
    | Node a1 x1 a2 =>
      have H' : findMin (Node a1 x1 a2) = some x := by simpa only [findMin] using H
      have Hxx1 : le x x1 := iha H' B1 x1 (Or.inr (Or.inl (E.eq_refl _)))
      have Hx1z : le x1 z := Or.inr B3.2.1
      rcases Hy with Hy | Hy | Hy
      · exact iha H' B1 y Hy
      · exact le_trans _ _ _ Hxx1 (le_trans _ _ _ Hx1z (Or.inl (E.eq_sym _ _ Hy)))
      · exact le_trans _ _ _ Hxx1 (le_trans _ _ _ Hx1z (Or.inr (gt_heap_In _ _ _ B4 Hy)))

theorem findMin_empty :
    ∀ h : heap E, h ≠ Empty → findMin h ≠ none := by
  intro h
  induction h with
  | Empty => intro H; exact absurd rfl H
  | Node a _ _ iha _ =>
    intro _
    cases a with
    | Empty => simp [findMin]
    | Node a1 x1 a2 => simpa only [findMin] using iha (by simp)

/-! Properties of `findMax` and `deleteMax`. -/

theorem deleteMax_gt :
    ∀ x (h : heap E), gt_heap h x → gt_heap (deleteMax h) x := by
  intro x h0
  fun_induction deleteMax h0 <;> simp only [gt_heap] at * <;> grind

theorem deleteMax_bst :
    ∀ h : heap E, bst h → bst (deleteMax h) := by
  intro h0
  have dgt := @deleteMax_gt E
  have ltt := @lt_heap_trans E
  fun_induction deleteMax h0 <;> simp only [lt_heap, gt_heap, bst, le] at * <;> grind

theorem In_deleteMax :
    ∀ y x (h : heap E),
    findMax h = some x →
    (In y h ↔ E.eq y x ∨ In y (deleteMax h)) := by
  intro y x h0
  fun_induction deleteMax h0 <;> simp only [findMax, In] at * <;> grind [findMax]

theorem lt_heap_In :
    ∀ x y h, lt_heap h x → In y h → E.lt y x := by
  intro x y h
  induction h with
  | Empty => intro _ H; exact H.elim
  | Node a z b iha ihb =>
    intro ⟨h1, h2, h3⟩ H
    rcases H with H | H | H
    · exact iha h1 H
    · exact le_lt_trans _ _ _ (Or.inl H) h2
    · exact ihb h3 H

theorem findMax_max :
    ∀ x (h : heap E), findMax h = some x → bst h → ∀ y, In y h → le y x := by
  intro x h
  induction h with
  | Empty => intro H; simp [findMax] at H
  | Node a z b _ ihb =>
    intro H B y Hy
    obtain ⟨B1, B2, B3, B4⟩ := B
    cases b with
    | Empty =>
      simp only [findMax, Option.some.injEq] at H
      subst H
      rcases Hy with Hy | Hy | Hy
      · exact Or.inr (lt_heap_In _ _ _ B3 Hy)
      · exact Or.inl Hy
      · exact Hy.elim
    | Node b1 x1 b2 =>
      have H' : findMax (Node b1 x1 b2) = some x := by simpa only [findMax] using H
      have Hx1x : le x1 x := ihb H' B2 x1 (Or.inr (Or.inl (E.eq_refl _)))
      have Hzx1 : le z x1 := Or.inr B4.2.1
      rcases Hy with Hy | Hy | Hy
      · exact le_trans _ _ _ (le_trans _ _ _ (Or.inr (lt_heap_In _ _ _ B3 Hy)) Hzx1) Hx1x
      · exact le_trans _ _ _ (le_trans _ _ _ (Or.inl Hy) Hzx1) Hx1x
      · exact ihb H' B2 y Hy

theorem findMax_empty :
    ∀ h : heap E, h ≠ Empty → findMax h ≠ none := by
  intro h
  induction h with
  | Empty => intro H; exact absurd rfl H
  | Node _ _ b _ ihb =>
    intro _
    cases b with
    | Empty => simp [findMax]
    | Node b1 x1 b2 => simpa only [findMax] using ihb (by simp)

end R

/-! Wrapping in a dependent type -/

abbrev t := { h : R.heap E // R.bst h }

variable {E}

/-! Operations -/

def empty : t E := ⟨R.Empty, trivial⟩

def insert (x : E.t) (h : t E) : t E := ⟨R.insert x h.1, R.insert_bst x h.1 h.2⟩

def findMin (h : t E) : Option E.t := R.findMin h.1

def deleteMin (h : t E) : t E := ⟨R.deleteMin h.1, R.deleteMin_bst h.1 h.2⟩

def findMax (h : t E) : Option E.t := R.findMax h.1

def deleteMax (h : t E) : t E := ⟨R.deleteMax h.1, R.deleteMax_bst h.1 h.2⟩

/-! Membership (for specification) -/

def In (x : E.t) (h : t E) : Prop := R.In x h.1

/-! Properties of `empty` -/

theorem In_empty : ∀ x, ¬In x (empty : t E) := by
  intro x H
  exact H

/-! Properties of `insert` -/

theorem In_insert :
    ∀ x h y,
    In y (insert x h) ↔ E.eq y x ∨ In y h := by
  intro x h y
  exact R.In_insert x h.1 y h.2

/-! Properties of `findMin` -/

theorem findMin_empty :
    ∀ (h : t E) y, findMin h = none → ¬In y h := by
  intro ⟨h, B⟩ y H
  cases h with
  | Empty => intro H'; exact H'
  | Node a x b => exact absurd H (R.findMin_empty _ (by simp))

theorem findMin_min :
    ∀ (h : t E) x y, findMin h = some x → In y h → E.eq x y ∨ E.lt x y := by
  intro h x y H H'
  exact R.findMin_min x h.1 H h.2 y H'

/-! Properties of `deleteMin`. -/

theorem In_deleteMin :
    ∀ (h : t E) x y,
    findMin h = some x →
    (In y h ↔ E.eq y x ∨ In y (deleteMin h)) := by
  intro h x y H
  exact R.In_deleteMin y x h.1 H

/-! Properties of `findMax` -/

theorem findMax_empty :
    ∀ (h : t E) y, findMax h = none → ¬In y h := by
  intro ⟨h, B⟩ y H
  cases h with
  | Empty => intro H'; exact H'
  | Node a x b => exact absurd H (R.findMax_empty _ (by simp))

theorem findMax_max :
    ∀ (h : t E) x y, findMax h = some x → In y h → E.eq y x ∨ E.lt y x := by
  intro h x y H H'
  exact R.findMax_max x h.1 H h.2 y H'

/-! Properties of `deleteMax`. -/

theorem In_deleteMax :
    ∀ (h : t E) x y,
    findMax h = some x →
    (In y h ↔ E.eq y x ∨ In y (deleteMax h)) := by
  intro h x y H
  exact R.In_deleteMax y x h.1 H

end

end SplayHeapSet

/-! Instantiation over type `positive` -/

-- Rocq: Module PHeap := SplayHeapSet(OrderedPositive).
/-! Lean: the namespace `PHeap` of `SplayHeapSet`'s declarations at `OrderedPositive` that the Rocq
text uses (`backend/Kildall.v`; CONVENTIONS §5). -/
namespace PHeap
abbrev t := SplayHeapSet.t OrderedPositive.instOrderedType
abbrev empty : t := @SplayHeapSet.empty OrderedPositive.instOrderedType
abbrev insert : positive → t → t := @SplayHeapSet.insert OrderedPositive.instOrderedType
abbrev findMin : t → Option positive := @SplayHeapSet.findMin OrderedPositive.instOrderedType
abbrev deleteMin : t → t := @SplayHeapSet.deleteMin OrderedPositive.instOrderedType
abbrev findMax : t → Option positive := @SplayHeapSet.findMax OrderedPositive.instOrderedType
abbrev deleteMax : t → t := @SplayHeapSet.deleteMax OrderedPositive.instOrderedType
abbrev In : positive → t → Prop := @SplayHeapSet.In OrderedPositive.instOrderedType
abbrev In_empty := @SplayHeapSet.In_empty OrderedPositive.instOrderedType
abbrev In_insert := @SplayHeapSet.In_insert OrderedPositive.instOrderedType
abbrev findMin_empty := @SplayHeapSet.findMin_empty OrderedPositive.instOrderedType
abbrev findMin_min := @SplayHeapSet.findMin_min OrderedPositive.instOrderedType
abbrev In_deleteMin := @SplayHeapSet.In_deleteMin OrderedPositive.instOrderedType
abbrev findMax_empty := @SplayHeapSet.findMax_empty OrderedPositive.instOrderedType
abbrev findMax_max := @SplayHeapSet.findMax_max OrderedPositive.instOrderedType
abbrev In_deleteMax := @SplayHeapSet.In_deleteMax OrderedPositive.instOrderedType
end PHeap

end CompCert.Heaps

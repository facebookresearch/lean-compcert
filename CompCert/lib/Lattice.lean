/- *********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-          Andrew W. Appel, Princeton University                      -/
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

import CompCert.lib.Coqlib
import CompCert.lib.Maps

-- Lean port of CompCert 3.17 lib/Lattice.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Lattice

/-! Constructions of semi-lattices. -/

-- Rocq: From Coq Require Import FSets.   (Lean: see `FSetInterface_WS` before `LFSet`)
-- Rocq: Require Import Coqlib Maps.
open CompCert.Coqlib CompCert.Maps

/- To avoid useless definitions of inductors in extracted code. -/
-- Rocq: Local Unset Elimination Schemes.
-- Rocq: Local Unset Case Analysis Schemes.

/-! # Signatures of semi-lattices -/

/-- A semi-lattice is a type `t` equipped with an equivalence relation `eq`,
  a boolean equivalence test `beq`, a partial order `ge`, a smallest element
  `bot`, and an upper bound operation `lub`.
  Note that we do not demand that `lub` computes the least upper bound. -/
structure SEMILATTICE : Type 1 where
  t : Type
  eq : t → t → Prop
  eq_refl : ∀ x, eq x x
  eq_sym : ∀ x y, eq x y → eq y x
  eq_trans : ∀ x y z, eq x y → eq y z → eq x z
  beq : t → t → Bool
  beq_correct : ∀ x y, beq x y = true → eq x y
  ge : t → t → Prop
  ge_refl : ∀ x y, eq x y → ge x y
  ge_trans : ∀ x y z, ge x y → ge y z → ge x z
  bot : t
  ge_bot : ∀ x, ge x bot
  lub : t → t → t
  ge_lub_left : ∀ x y, ge (lub x y) x
  ge_lub_right : ∀ x y, ge (lub x y) y

/-- A semi-lattice ``with top'' is similar, but also has a greatest
  element `top`. -/
structure SEMILATTICE_WITH_TOP : Type 1 extends SEMILATTICE where
  top : t
  ge_top : ∀ x, ge top x

/-! # Semi-lattice over maps -/

-- Rocq: Set Implicit Arguments.

/-! Given a semi-lattice (without top) `L`, the following functor implements
  a semi-lattice structure over finite maps from positive numbers to `L.t`.
  The default value for these maps is `L.bot`.  Bottom elements are not smashed. -/

namespace LPMap1

section
variable (L : SEMILATTICE)

abbrev t := PTree.t L.t

def get (p : positive) (x : t L) : L.t :=
  match x ! p with | none => L.bot | some x => x

def set (p : positive) (v : L.t) (x : t L) : t L :=
  if L.beq v L.bot
  then PTree.remove p x
  else PTree.set p v x

/-- Lean: `0 < q` (positivity, ADAPTATIONS.md). -/
theorem gsspec :
    ∀ p v x q, 0 < q →
    L.eq (get L q (set L p v x)) (if q = p then v else get L q x) := by
  intro p v x q hq
  simp only [set, get]
  cases EBOT : L.beq v L.bot with
  | true =>
    simp only [if_true]
    rw [PTree.grspec]
    by_cases e : q = p
    · simp only [e, if_true]; exact L.eq_sym _ _ (L.beq_correct _ _ EBOT)
    · simp only [e, if_false]; exact L.eq_refl _
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [PTree.gsspec q hq]
    by_cases e : q = p
    · simp only [e, if_true]; exact L.eq_refl _
    · simp only [e, if_false]; exact L.eq_refl _

def eq (x y : t L) : Prop :=
  ∀ p, L.eq (get L p x) (get L p y)

theorem eq_refl : ∀ x, eq L x x := by
  intro x p; exact L.eq_refl _

theorem eq_sym : ∀ x y, eq L x y → eq L y x := by
  intro x y h p; exact L.eq_sym _ _ (h p)

theorem eq_trans : ∀ x y z, eq L x y → eq L y z → eq L x z := by
  intro x y z h1 h2 p; exact L.eq_trans _ _ _ (h1 p) (h2 p)

def beq (x y : t L) : Bool := PTree.beq L.beq x y

theorem beq_correct : ∀ x y, beq L x y = true → eq L x y := by
  intro x y h p
  have := (PTree.beq_correct L.beq x y).mp h p
  simp only [get]
  revert this
  cases PTree.get p x <;> cases PTree.get p y <;> intro this
  · exact L.eq_refl _
  · exact this.elim
  · exact this.elim
  · exact L.beq_correct _ _ this

def ge (x y : t L) : Prop :=
  ∀ p, L.ge (get L p x) (get L p y)

theorem ge_refl : ∀ x y, eq L x y → ge L x y := by
  intro x y h p; exact L.ge_refl _ _ (h p)

theorem ge_trans : ∀ x y z, ge L x y → ge L y z → ge L x z := by
  intro x y z h1 h2 p; exact L.ge_trans _ _ _ (h1 p) (h2 p)

def bot : t L := PTree.empty

theorem get_bot : ∀ p, get L p (bot L) = L.bot := by
  intros; rfl

theorem ge_bot : ∀ x, ge L x (bot L) := by
  intro x p; rw [get_bot]; exact L.ge_bot _

/-! Equivalence modulo L.eq -/

def opt_eq (ox oy : Option L.t) : Prop :=
  match ox, oy with
  | none, none => True
  | some x, some y => L.eq x y
  | _, _ => False

theorem opt_eq_refl : ∀ ox, opt_eq L ox ox := by
  intro ox; cases ox
  · trivial
  · exact L.eq_refl _

theorem opt_eq_sym : ∀ ox oy, opt_eq L ox oy → opt_eq L oy ox := by
  intro ox oy; cases ox <;> cases oy <;> simp only [opt_eq, imp_self]
  exact L.eq_sym _ _

theorem opt_eq_trans : ∀ ox oy oz, opt_eq L ox oy → opt_eq L oy oz → opt_eq L ox oz := by
  intro ox oy oz; cases ox <;> cases oy <;> cases oz <;> simp [opt_eq]
  exact L.eq_trans _ _ _

def opt_beq (ox oy : Option L.t) : Bool :=
  match ox, oy with
  | none, none => true
  | some x, some y => L.beq x y
  | _, _ => false

theorem opt_beq_correct :
    ∀ ox oy, opt_beq L ox oy = true → opt_eq L ox oy := by
  intro ox oy; cases ox <;> cases oy <;> simp [opt_beq, opt_eq]
  exact L.beq_correct _ _

-- Rocq: Local Hint Resolve opt_beq_correct opt_eq_refl opt_eq_sym : combine.

/-! A `combine` operation over the type `PTree.t L.t` that attempts
  to share its result with its arguments. -/

section COMBINE

variable (f : Option L.t → Option L.t → Option L.t)
variable (f_none_none : f none none = none)

inductive changed : Type
  | Same
  | Same1
  | Same2
  | Changed (m : PTree.t L.t)
open changed

private def Node_combine_l (l1 : PTree.t L.t) (lres : changed L) (o1 : Option L.t)
    (r1 : PTree.t L.t) (rres : changed L) : changed L :=
  let o' := f o1 none
  match lres, rres with
  | Same1, Same1 =>
      if opt_beq L o' o1 then Same1 else Changed (.Node l1 o' r1)
  | Same1, Changed r' => Changed (.Node l1 o' r')
  | Changed l', Same1 => Changed (.Node l' o' r1)
  | Changed l', Changed r' => Changed (.Node l' o' r')
  | _, _ => Same /- impossible cases -/

private def xcombine_l (m : PTree.t L.t) : changed L :=
  PTree.tree_rec Same1 (Node_combine_l L f) m

private def Node_combine_r (l1 : PTree.t L.t) (lres : changed L) (o1 : Option L.t)
    (r1 : PTree.t L.t) (rres : changed L) : changed L :=
  let o' := f none o1
  match lres, rres with
  | Same2, Same2 =>
      if opt_beq L o' o1 then Same2 else Changed (.Node l1 o' r1)
  | Same2, Changed r' => Changed (.Node l1 o' r')
  | Changed l', Same2 => Changed (.Node l' o' r1)
  | Changed l', Changed r' => Changed (.Node l' o' r')
  | _, _ => Same /- impossible cases -/

private def xcombine_r (m : PTree.t L.t) : changed L :=
  PTree.tree_rec Same2 (Node_combine_r L f) m

private def Node_combine_2
    (l1 : PTree.t L.t) (o1 : Option L.t) (r1 : PTree.t L.t)
    (l2 : PTree.t L.t) (o2 : Option L.t) (r2 : PTree.t L.t)
    (lres : changed L) (rres : changed L) : changed L :=
  let o := f o1 o2
  match lres, rres with
  | Same, Same =>
      match opt_beq L o o1, opt_beq L o o2 with
      | true, true => Same
      | true, false => Same1
      | false, true => Same2
      | false, false => Changed (.Node l1 o r1)
  | Same, Same1
  | Same1, Same
  | Same1, Same1 =>
      if opt_beq L o o1 then Same1 else Changed (.Node l1 o r1)
  | Same, Same2
  | Same2, Same
  | Same2, Same2 =>
      if opt_beq L o o2 then Same2 else Changed (.Node l2 o r2)
  | Same, Changed m2 => Changed (.Node l1 o m2)
  | Same1, Same2 => Changed (.Node l1 o r2)
  | Same1, Changed m2 => Changed (.Node l1 o m2)
  | Same2, Same1 => Changed (.Node l2 o r1)
  | Same2, Changed m2 => Changed (.Node l2 o m2)
  | Changed m1, Same | Changed m1, Same1 => Changed (.Node m1 o r1)
  | Changed m1, Same2 => Changed (.Node m1 o r2)
  | Changed m1, Changed m2 => Changed (.Node m1 o m2)

def xcombine :=
  PTree.tree_rec2
    Same
    (xcombine_r L f)
    (xcombine_l L f)
    (Node_combine_2 L f)

def tree_agree (m1 m2 m : PTree.t L.t) : Prop :=
  ∀ i, opt_eq L (m ! i) (f (m1 ! i) (m2 ! i))

theorem tree_agree_node : ∀ l1 o1 r1 l2 o2 r2 l o r,
    tree_agree L f l1 l2 l → tree_agree L f r1 r2 r → opt_eq L (f o1 o2) o →
    tree_agree L f (.Node l1 o1 r1) (.Node l2 o2 r2) (.Node l o r) := by
  intro l1 o1 r1 l2 o2 r2 l o r hl hr ho i
  rw [PTree.gNode, PTree.gNode, PTree.gNode]
  by_cases h1 : i = 1
  · simp only [h1, if_true]; exact opt_eq_sym L _ _ ho
  · simp only [h1, if_false]
    split
    · exact hl _
    · exact hr _

-- Rocq: Local Hint Resolve tree_agree_node : combine.

include f_none_none in
theorem gxcombine_l : ∀ m,
    match xcombine_l L f m with
    | Same1 => ∀ i, opt_eq L (m ! i) (f (m ! i) none)
    | Changed m' => ∀ i, opt_eq L (m' ! i) (f (m ! i) none)
    | _ => False := by
  intro m
  induction m with
  | Leaf => intro i; simp [xcombine_l, PTree.tree_rec, PTree.get, f_none_none, opt_eq]
  | Node l o r ihl ihr =>
    simp only [xcombine_l, PTree.tree_rec] at ihl ihr ⊢
    revert ihl ihr
    generalize PTree.tree_rec Same1 (Node_combine_l L f) l = cl
    generalize PTree.tree_rec Same1 (Node_combine_l L f) r = cr
    intro ihl ihr
    have key : ∀ (o' : Option L.t) (l' r' : PTree.t L.t), opt_eq L o' (f o none) →
        (∀ i, opt_eq L (l' ! i) (f (l ! i) none)) →
        (∀ i, opt_eq L (r' ! i) (f (r ! i) none)) →
        ∀ i, opt_eq L ((.Node l' o' r') ! i)
          (f ((.Node l o r) ! i) none) := by
      intro o' l' r' ho hl hr i
      rw [PTree.gNode, PTree.gNode]
      by_cases h1 : i = 1
      · simp only [h1, if_true]; exact ho
      · simp only [h1, if_false]; split
        · exact hl _
        · exact hr _
    cases cl <;> cases cr <;> simp only at ihl ihr <;> (try contradiction) <;>
      simp only [Node_combine_l]
    · by_cases hb : opt_beq L (f o none) o = true
      · simp only [hb, if_true]
        exact key o l r (opt_eq_sym L _ _ (opt_beq_correct L _ _ hb)) ihl ihr
      · simp only [hb, Bool.false_eq_true, if_false]
        exact key _ l r (opt_eq_refl L _) ihl ihr
    · exact key _ l _ (opt_eq_refl L _) ihl ihr
    · exact key _ _ r (opt_eq_refl L _) ihl ihr
    · exact key _ _ _ (opt_eq_refl L _) ihl ihr

include f_none_none in
theorem gxcombine_r : ∀ m,
    match xcombine_r L f m with
    | Same2 => ∀ i, opt_eq L (m ! i) (f none (m ! i))
    | Changed m' => ∀ i, opt_eq L (m' ! i) (f none (m ! i))
    | _ => False := by
  intro m
  induction m with
  | Leaf => intro i; simp [xcombine_r, PTree.tree_rec, PTree.get, f_none_none, opt_eq]
  | Node l o r ihl ihr =>
    simp only [xcombine_r, PTree.tree_rec] at ihl ihr ⊢
    revert ihl ihr
    generalize PTree.tree_rec Same2 (Node_combine_r L f) l = cl
    generalize PTree.tree_rec Same2 (Node_combine_r L f) r = cr
    intro ihl ihr
    have key : ∀ (o' : Option L.t) (l' r' : PTree.t L.t), opt_eq L o' (f none o) →
        (∀ i, opt_eq L (l' ! i) (f none (l ! i))) →
        (∀ i, opt_eq L (r' ! i) (f none (r ! i))) →
        ∀ i, opt_eq L ((.Node l' o' r') ! i)
          (f none ((.Node l o r) ! i)) := by
      intro o' l' r' ho hl hr i
      rw [PTree.gNode, PTree.gNode]
      by_cases h1 : i = 1
      · simp only [h1, if_true]; exact ho
      · simp only [h1, if_false]; split
        · exact hl _
        · exact hr _
    cases cl <;> cases cr <;> simp only at ihl ihr <;> (try contradiction) <;>
      simp only [Node_combine_r]
    · by_cases hb : opt_beq L (f none o) o = true
      · simp only [hb, if_true]
        exact key o l r (opt_eq_sym L _ _ (opt_beq_correct L _ _ hb)) ihl ihr
      · simp only [hb, Bool.false_eq_true, if_false]
        exact key _ l r (opt_eq_refl L _) ihl ihr
    · exact key _ l _ (opt_eq_refl L _) ihl ihr
    · exact key _ _ r (opt_eq_refl L _) ihl ihr
    · exact key _ _ _ (opt_eq_refl L _) ihl ihr

inductive xcombine_spec (m1 m2 : PTree.t L.t) : changed L → Prop
  | XCS_Same :
      tree_agree L f m1 m2 m1 → tree_agree L f m1 m2 m2 → xcombine_spec m1 m2 Same
  | XCS_Same1 :
      tree_agree L f m1 m2 m1 → xcombine_spec m1 m2 Same1
  | XCS_Same2 :
      tree_agree L f m1 m2 m2 → xcombine_spec m1 m2 Same2
  | XCS_Changed : ∀ m',
      tree_agree L f m1 m2 m' → xcombine_spec m1 m2 (Changed m')

-- Rocq: Local Hint Constructors xcombine_spec : combine.

include f_none_none in
theorem gxcombine : ∀ m1 m2, xcombine_spec L f m1 m2 (xcombine L f m1 m2) := by
  intro m1
  induction m1 with
  | Leaf =>
    intro m2
    cases m2 with
    | Leaf =>
      simp only [xcombine, PTree.tree_rec2]
      exact .XCS_Same (fun i => by simp [PTree.get, f_none_none, opt_eq])
        (fun i => by simp [PTree.get, f_none_none, opt_eq])
    | Node l o r =>
      simp only [xcombine, PTree.tree_rec2]
      have H := gxcombine_r L f f_none_none (.Node l o r)
      revert H
      cases xcombine_r L f (.Node l o r) <;> simp only <;> intro H
      · exact H.elim
      · exact H.elim
      · exact .XCS_Same2 (fun i => by
          have := H i; simp only [PTree.get] at this ⊢; exact this)
      · exact .XCS_Changed _ (fun i => by
          have := H i; simp only [PTree.get] at this ⊢; exact this)
  | Node l1 o1 r1 ihl ihr =>
    intro m2
    cases m2 with
    | Leaf =>
      simp only [xcombine, PTree.tree_rec2]
      have H := gxcombine_l L f f_none_none (.Node l1 o1 r1)
      revert H
      cases xcombine_l L f (.Node l1 o1 r1) <;> simp only <;> intro H
      · exact H.elim
      · exact .XCS_Same1 (fun i => by
          have := H i; simp only [PTree.get] at this ⊢; exact this)
      · exact H.elim
      · exact .XCS_Changed _ (fun i => by
          have := H i; simp only [PTree.get] at this ⊢; exact this)
    | Node l2 o2 r2 =>
      have IL := ihl l2
      have IR := ihr r2
      simp only [xcombine, PTree.tree_rec2] at IL IR ⊢
      revert IL IR
      generalize PTree.tree_rec2 Same (xcombine_r L f) (xcombine_l L f) (Node_combine_2 L f) l1 l2 = cl
      generalize PTree.tree_rec2 Same (xcombine_r L f) (xcombine_l L f) (Node_combine_2 L f) r1 r2 = cr
      intro IL IR
      -- the four ways of building the result, from the agreements of the subtrees
      have TN := tree_agree_node L f
      have mkC : ∀ a b, tree_agree L f l1 l2 a → tree_agree L f r1 r2 b →
          xcombine_spec L f (.Node l1 o1 r1) (.Node l2 o2 r2) (Changed (.Node a (f o1 o2) b)) :=
        fun a b ha hb => .XCS_Changed _ (TN _ _ _ _ _ _ _ _ _ ha hb (opt_eq_refl L _))
      have ag1 : tree_agree L f l1 l2 l1 → tree_agree L f r1 r2 r1 →
          opt_beq L (f o1 o2) o1 = true →
          tree_agree L f (.Node l1 o1 r1) (.Node l2 o2 r2) (.Node l1 o1 r1) :=
        fun ha hb ho => TN _ _ _ _ _ _ _ _ _ ha hb (opt_beq_correct L _ _ ho)
      have ag2 : tree_agree L f l1 l2 l2 → tree_agree L f r1 r2 r2 →
          opt_beq L (f o1 o2) o2 = true →
          tree_agree L f (.Node l1 o1 r1) (.Node l2 o2 r2) (.Node l2 o2 r2) :=
        fun ha hb ho => TN _ _ _ _ _ _ _ _ _ ha hb (opt_beq_correct L _ _ ho)
      cases IL with
      | XCS_Same hl1 hl2 =>
        cases IR with
        | XCS_Same hr1 hr2 =>
          simp only [Node_combine_2]
          cases h1 : opt_beq L (f o1 o2) o1 <;> cases h2 : opt_beq L (f o1 o2) o2 <;> simp only
          · exact mkC _ _ hl1 hr1
          · exact .XCS_Same2 (ag2 hl2 hr2 h2)
          · exact .XCS_Same1 (ag1 hl1 hr1 h1)
          · exact .XCS_Same (ag1 hl1 hr1 h1) (ag2 hl2 hr2 h2)
        | XCS_Same1 hr1 =>
          simp only [Node_combine_2]
          cases h1 : opt_beq L (f o1 o2) o1 <;> simp only [Bool.false_eq_true, if_false, if_true]
          · exact mkC _ _ hl1 hr1
          · exact .XCS_Same1 (ag1 hl1 hr1 h1)
        | XCS_Same2 hr2 =>
          simp only [Node_combine_2]
          cases h2 : opt_beq L (f o1 o2) o2 <;> simp only [Bool.false_eq_true, if_false, if_true]
          · exact mkC _ _ hl2 hr2
          · exact .XCS_Same2 (ag2 hl2 hr2 h2)
        | XCS_Changed m hm => exact mkC _ _ hl1 hm
      | XCS_Same1 hl1 =>
        cases IR with
        | XCS_Same hr1 hr2 =>
          simp only [Node_combine_2]
          cases h1 : opt_beq L (f o1 o2) o1 <;> simp only [Bool.false_eq_true, if_false, if_true]
          · exact mkC _ _ hl1 hr1
          · exact .XCS_Same1 (ag1 hl1 hr1 h1)
        | XCS_Same1 hr1 =>
          simp only [Node_combine_2]
          cases h1 : opt_beq L (f o1 o2) o1 <;> simp only [Bool.false_eq_true, if_false, if_true]
          · exact mkC _ _ hl1 hr1
          · exact .XCS_Same1 (ag1 hl1 hr1 h1)
        | XCS_Same2 hr2 => exact mkC _ _ hl1 hr2
        | XCS_Changed m hm => exact mkC _ _ hl1 hm
      | XCS_Same2 hl2 =>
        cases IR with
        | XCS_Same hr1 hr2 =>
          simp only [Node_combine_2]
          cases h2 : opt_beq L (f o1 o2) o2 <;> simp only [Bool.false_eq_true, if_false, if_true]
          · exact mkC _ _ hl2 hr2
          · exact .XCS_Same2 (ag2 hl2 hr2 h2)
        | XCS_Same1 hr1 => exact mkC _ _ hl2 hr1
        | XCS_Same2 hr2 =>
          simp only [Node_combine_2]
          cases h2 : opt_beq L (f o1 o2) o2 <;> simp only [Bool.false_eq_true, if_false, if_true]
          · exact mkC _ _ hl2 hr2
          · exact .XCS_Same2 (ag2 hl2 hr2 h2)
        | XCS_Changed m hm => exact mkC _ _ hl2 hm
      | XCS_Changed ml hml =>
        cases IR with
        | XCS_Same hr1 _ => exact mkC _ _ hml hr1
        | XCS_Same1 hr1 => exact mkC _ _ hml hr1
        | XCS_Same2 hr2 => exact mkC _ _ hml hr2
        | XCS_Changed m hm => exact mkC _ _ hml hm

def combine (m1 m2 : PTree.t L.t) : PTree.t L.t :=
  match xcombine L f m1 m2 with
  | Same | Same1 => m1
  | Same2 => m2
  | Changed m => m

include f_none_none in
theorem gcombine :
    ∀ m1 m2 i, opt_eq L ((combine L f m1 m2) ! i) (f (m1 ! i) (m2 ! i)) := by
  intro m1 m2 i
  simp only [combine]
  have XS := gxcombine L f f_none_none m1 m2
  revert XS
  generalize xcombine L f m1 m2 = c
  intro XS
  cases XS with
  | XCS_Same h1 _ => exact h1 i
  | XCS_Same1 h => exact h i
  | XCS_Same2 h => exact h i
  | XCS_Changed m' h => exact h i

end COMBINE

def lub (x y : t L) : t L :=
  combine L
    (fun a b =>
       match a, b with
       | some u, some v => some (L.lub u v)
       | none, _ => b
       | _, none => a)
    x y

theorem gcombine_bot :
    ∀ f t1 t2 p,
    f none none = none →
    L.eq (get L p (combine L f t1 t2))
         (match f (t1 ! p) (t2 ! p) with | some x => x | none => L.bot) := by
  intro f t1 t2 p H
  simp only [get]
  have := gcombine L f H t1 t2 p
  revert this
  cases PTree.get p (combine L f t1 t2) <;> cases f (PTree.get p t1) (PTree.get p t2) <;>
    simp [opt_eq]
  · exact L.eq_refl _

theorem ge_lub_left :
    ∀ x y, ge L (lub L x y) x := by
  intro x y p
  refine L.ge_trans _ _ _ (L.ge_refl _ _ (gcombine_bot L _ x y p rfl)) ?_
  simp only [get]
  cases PTree.get p x <;> cases PTree.get p y <;> simp only
  · exact L.ge_bot _
  · exact L.ge_bot _
  · exact L.ge_refl _ _ (L.eq_refl _)
  · exact L.ge_lub_left _ _

theorem ge_lub_right :
    ∀ x y, ge L (lub L x y) y := by
  intro x y p
  refine L.ge_trans _ _ _ (L.ge_refl _ _ (gcombine_bot L _ x y p rfl)) ?_
  simp only [get]
  cases PTree.get p x <;> cases PTree.get p y <;> simp only
  · exact L.ge_bot _
  · exact L.ge_refl _ _ (L.eq_refl _)
  · exact L.ge_bot _
  · exact L.ge_lub_right _ _

/-- Lean: `Module LPMap1(L) <: SEMILATTICE` (CONVENTIONS §5). -/
def instSEMILATTICE : SEMILATTICE where
  t := t L
  eq := eq L
  eq_refl := eq_refl L
  eq_sym := eq_sym L
  eq_trans := eq_trans L
  beq := beq L
  beq_correct := beq_correct L
  ge := ge L
  ge_refl := ge_refl L
  ge_trans := ge_trans L
  bot := bot L
  ge_bot := ge_bot L
  lub := lub L
  ge_lub_left := ge_lub_left L
  ge_lub_right := ge_lub_right L

end
end LPMap1

/-! Given a semi-lattice with top `L`, the following functor implements
  a semi-lattice-with-top structure over finite maps from positive numbers to `L.t`.
  The default value for these maps is `L.top`.  Bottom elements are smashed. -/

namespace LPMap

section
variable (L : SEMILATTICE_WITH_TOP)

inductive t' : Type
  | Bot : t'
  | Top_except : PTree.t L.t → t'
open t'

abbrev t : Type := t' L

def get (p : positive) (x : t L) : L.t :=
  match x with
  | Bot => L.bot
  | Top_except m => match m ! p with | none => L.top | some x => x

def set (p : positive) (v : L.t) (x : t L) : t L :=
  match x with
  | Bot => Bot
  | Top_except m =>
      if L.beq v L.bot
      then Bot
      else Top_except (if L.beq v L.top then PTree.remove p m else PTree.set p v m)

/-- Lean: `0 < q` (positivity, ADAPTATIONS.md). -/
theorem gsspec :
    ∀ p v x q, 0 < q →
    x ≠ Bot → ¬ L.eq v L.bot →
    L.eq (get L q (set L p v x)) (if q = p then v else get L q x) := by
  intro p v x q hq H H0
  cases x with
  | Bot => exact absurd rfl H
  | Top_except m =>
    simp only [set]
    cases EBOT : L.beq v L.bot with
    | true => exact absurd (L.beq_correct _ _ EBOT) H0
    | false =>
      simp only [Bool.false_eq_true, if_false]
      cases ETOP : L.beq v L.top with
      | true =>
        simp only [if_true]
        show L.eq (match PTree.get q (PTree.remove p m) with | none => L.top | some x => x) _
        rw [PTree.grspec]
        by_cases e : q = p
        · simp only [e, if_true]; exact L.eq_sym _ _ (L.beq_correct _ _ ETOP)
        · simp only [e, if_false]; exact L.eq_refl _
      | false =>
        simp only [Bool.false_eq_true, if_false]
        show L.eq (match PTree.get q (PTree.set p v m) with | none => L.top | some x => x) _
        rw [PTree.gsspec q hq]
        by_cases e : q = p
        · simp only [e, if_true]; exact L.eq_refl _
        · simp only [e, if_false]; exact L.eq_refl _

def eq (x y : t L) : Prop :=
  ∀ p, L.eq (get L p x) (get L p y)

theorem eq_refl : ∀ x, eq L x x := by
  intro x p; exact L.eq_refl _

theorem eq_sym : ∀ x y, eq L x y → eq L y x := by
  intro x y h p; exact L.eq_sym _ _ (h p)

theorem eq_trans : ∀ x y z, eq L x y → eq L y z → eq L x z := by
  intro x y z h1 h2 p; exact L.eq_trans _ _ _ (h1 p) (h2 p)

def beq (x y : t L) : Bool :=
  match x, y with
  | Bot, Bot => true
  | Top_except m, Top_except n => PTree.beq L.beq m n
  | _, _ => false

theorem beq_correct : ∀ x y, beq L x y = true → eq L x y := by
  intro x y h
  cases x with
  | Bot =>
    cases y with
    | Bot => exact eq_refl L _
    | Top_except n => simp [beq] at h
  | Top_except m =>
    cases y with
    | Bot => simp [beq] at h
    | Top_except n =>
      intro p
      have := (PTree.beq_correct L.beq m n).mp h p
      simp only [get]
      revert this
      cases PTree.get p m <;> cases PTree.get p n <;> intro this
      · exact L.eq_refl _
      · exact this.elim
      · exact this.elim
      · exact L.beq_correct _ _ this

def ge (x y : t L) : Prop :=
  ∀ p, L.ge (get L p x) (get L p y)

theorem ge_refl : ∀ x y, eq L x y → ge L x y := by
  intro x y h p; exact L.ge_refl _ _ (h p)

theorem ge_trans : ∀ x y z, ge L x y → ge L y z → ge L x z := by
  intro x y z h1 h2 p; exact L.ge_trans _ _ _ (h1 p) (h2 p)

def bot : t L := Bot

theorem get_bot : ∀ p, get L p (bot L) = L.bot := by
  intros; rfl

theorem ge_bot : ∀ x, ge L x (bot L) := by
  intro x p; rw [get_bot]; exact L.ge_bot _

def top : t L := Top_except PTree.empty

theorem get_top : ∀ p, get L p (top L) = L.top := by
  intros; rfl

theorem ge_top : ∀ x, ge L (top L) x := by
  intro x p; rw [get_top]; exact L.ge_top _

/-- Lean: `Module LM := LPMap1(L)`: `LPMap1`'s declarations at `L.toSEMILATTICE`. -/
abbrev LM.combine := LPMap1.combine L.toSEMILATTICE
abbrev LM.gcombine := @LPMap1.gcombine L.toSEMILATTICE
abbrev LM.opt_eq := LPMap1.opt_eq L.toSEMILATTICE

def opt_lub (x y : L.t) : Option L.t :=
  let z := L.lub x y
  if L.beq z L.top then none else some z

def lub (x y : t L) : t L :=
  match x, y with
  | Bot, _ => y
  | _, Bot => x
  | Top_except m, Top_except n =>
      Top_except
        (LM.combine L
           (fun a b =>
              match a, b with
              | some u, some v => opt_lub L u v
              | _, _ => none)
           m n)

theorem gcombine_top :
    ∀ f t1 t2 p,
    f none none = none →
    L.eq (get L p (Top_except (LM.combine L f t1 t2)))
         (match f (t1 ! p) (t2 ! p) with | some x => x | none => L.top) := by
  intro f t1 t2 p H
  simp only [get]
  have := LM.gcombine L f H t1 t2 p
  revert this
  cases PTree.get p (LM.combine L f t1 t2) <;> cases f (PTree.get p t1) (PTree.get p t2) <;>
    simp [LPMap1.opt_eq]
  · exact L.eq_refl _

theorem ge_lub_left :
    ∀ x y, ge L (lub L x y) x := by
  intro x y p
  cases x <;> cases y
  · exact L.ge_bot _
  · exact L.ge_bot _
  · exact L.ge_refl _ _ (L.eq_refl _)
  · rename_i m n
    refine L.ge_trans _ _ _ (L.ge_refl _ _ (gcombine_top L _ m n p rfl)) ?_
    simp only [get]
    cases PTree.get p m <;> cases PTree.get p n <;> simp only
    · exact L.ge_top _
    · exact L.ge_top _
    · exact L.ge_top _
    · rename_i u v
      cases hb : L.beq (L.lub u v) L.top
      · simp only [opt_lub, hb, Bool.false_eq_true, if_false]; exact L.ge_lub_left _ _
      · simp only [opt_lub, hb, if_true]; exact L.ge_top _

theorem ge_lub_right :
    ∀ x y, ge L (lub L x y) y := by
  intro x y p
  cases x <;> cases y
  · exact L.ge_bot _
  · exact L.ge_refl _ _ (L.eq_refl _)
  · exact L.ge_bot _
  · rename_i m n
    refine L.ge_trans _ _ _ (L.ge_refl _ _ (gcombine_top L _ m n p rfl)) ?_
    simp only [get]
    cases PTree.get p m <;> cases PTree.get p n <;> simp only
    · exact L.ge_top _
    · exact L.ge_top _
    · exact L.ge_top _
    · rename_i u v
      cases hb : L.beq (L.lub u v) L.top
      · simp only [opt_lub, hb, Bool.false_eq_true, if_false]; exact L.ge_lub_right _ _
      · simp only [opt_lub, hb, if_true]; exact L.ge_top _

/-- Lean: `Module LPMap(L) <: SEMILATTICE_WITH_TOP`. -/
def instSEMILATTICE_WITH_TOP : SEMILATTICE_WITH_TOP where
  t := t L
  eq := eq L
  eq_refl := eq_refl L
  eq_sym := eq_sym L
  eq_trans := eq_trans L
  beq := beq L
  beq_correct := beq_correct L
  ge := ge L
  ge_refl := ge_refl L
  ge_trans := ge_trans L
  bot := bot L
  ge_bot := ge_bot L
  lub := lub L
  ge_lub_left := ge_lub_left L
  ge_lub_right := ge_lub_right L
  top := top L
  ge_top := ge_top L

end
end LPMap

/-! # Semi-lattice over a set. -/

/-! Given a set `S: FSetInterface.S`, the following functor
    implements a semi-lattice over these sets, ordered by inclusion. -/

/-- Lean: the part of Rocq's standard-library `FSetInterface.WS` that `LFSet` uses (Lean core has no
finite-set module type): `Equal s s' := ∀ a, In a s ↔ In a s'`, `Subset s s' := ∀ a, In a s → In a s'`. -/
structure FSetInterface_WS : Type 1 where
  elt : Type
  t : Type
  In : elt → t → Prop
  empty : t
  union : t → t → t
  equal : t → t → Bool
  equal_2 : ∀ s s', equal s s' = true → ∀ a, In a s ↔ In a s'
  empty_1 : ∀ a, ¬ In a empty
  union_2 : ∀ s s' x, In x s → In x (union s s')
  union_3 : ∀ s s' x, In x s' → In x (union s s')

namespace LFSet

section
variable (S : FSetInterface_WS)

abbrev t := S.t

def eq (x y : t S) := ∀ a, S.In a x ↔ S.In a y
theorem eq_refl : ∀ x, eq S x x := fun _ _ => Iff.rfl
theorem eq_sym : ∀ x y, eq S x y → eq S y x := fun _ _ h a => (h a).symm
theorem eq_trans : ∀ x y z, eq S x y → eq S y z → eq S x z := fun _ _ _ h1 h2 a => (h1 a).trans (h2 a)
def beq : t S → t S → Bool := S.equal
theorem beq_correct : ∀ x y, beq S x y = true → eq S x y := S.equal_2

def ge (x y : t S) := ∀ a, S.In a y → S.In a x
theorem ge_refl : ∀ x y, eq S x y → ge S x y := by
  intro x y h a hy; exact (h a).mpr hy
theorem ge_trans : ∀ x y z, ge S x y → ge S y z → ge S x z := by
  intro x y z h1 h2 a hz; exact h1 a (h2 a hz)

def bot : t S := S.empty
theorem ge_bot : ∀ x, ge S x (bot S) := by
  intro x a h; exact absurd h (S.empty_1 a)

def lub : t S → t S → t S := S.union

theorem ge_lub_left : ∀ x y, ge S (lub S x y) x := by
  intro x y a h; exact S.union_2 _ _ _ h

theorem ge_lub_right : ∀ x y, ge S (lub S x y) y := by
  intro x y a h; exact S.union_3 _ _ _ h

/-- Lean: `Module LFSet(S) <: SEMILATTICE`. -/
def instSEMILATTICE : SEMILATTICE where
  t := t S
  eq := eq S
  eq_refl := eq_refl S
  eq_sym := eq_sym S
  eq_trans := eq_trans S
  beq := beq S
  beq_correct := beq_correct S
  ge := ge S
  ge_refl := ge_refl S
  ge_trans := ge_trans S
  bot := bot S
  ge_bot := ge_bot S
  lub := lub S
  ge_lub_left := ge_lub_left S
  ge_lub_right := ge_lub_right S

end
end LFSet

/-! # Flat semi-lattice -/

/-! Given a type with decidable equality `X`, the following functor
  returns a semi-lattice structure over `X.t` complemented with
  a top and a bottom element.  The ordering is the flat ordering
  `Bot < Inj x < Top`. -/

namespace LFlat

section
variable (X : EQUALITY_TYPE)

inductive t' : Type
  | Bot : t'
  | Inj : X.t → t'
  | Top : t'
open t'

abbrev t : Type := t' X

def eq (x y : t X) := (x = y)
theorem eq_refl : ∀ x, eq X x x := fun _ => rfl
theorem eq_sym : ∀ x y, eq X x y → eq X y x := fun _ _ h => h.symm
theorem eq_trans : ∀ x y z, eq X x y → eq X y z → eq X x z := fun _ _ _ h1 h2 => h1.trans h2

def beq (x y : t X) : Bool :=
  match x, y with
  | Bot, Bot => true
  | Inj u, Inj v => @decide _ (X.eq u v)
  | Top, Top => true
  | _, _ => false

theorem beq_correct : ∀ x y, beq X x y = true → eq X x y := by
  intro x y h
  cases x <;> cases y <;> simp only [beq, Bool.false_eq_true] at h <;> try rfl
  rename_i u v
  have := @of_decide_eq_true _ (X.eq u v) h
  rw [this]; rfl

def ge (x y : t X) : Prop :=
  match x, y with
  | Top, _ => True
  | _, Bot => True
  | Inj a, Inj b => a = b
  | _, _ => False

theorem ge_refl : ∀ x y, eq X x y → ge X x y := by
  intro x y h; subst h; cases x <;> simp [ge]

theorem ge_trans : ∀ x y z, ge X x y → ge X y z → ge X x z := by
  intro x y z h1 h2
  cases x <;> cases y <;> cases z <;> simp only [ge] at h1 h2 ⊢ <;>
    first | trivial | exact h1.elim | exact h2.elim | exact h1.trans h2

def bot : t X := Bot

theorem ge_bot : ∀ x, ge X x (bot X) := by
  intro x; cases x <;> simp [ge, bot]

def top : t X := Top

theorem ge_top : ∀ x, ge X (top X) x := by
  intro x; cases x <;> simp [ge, top]

def lub (x y : t X) : t X :=
  match x, y with
  | Bot, _ => y
  | _, Bot => x
  | Top, _ => Top
  | _, Top => Top
  | Inj a, Inj b => @ite _ (a = b) (X.eq a b) (Inj a) Top

theorem ge_lub_left : ∀ x y, ge X (lub X x y) x := by
  intro x y
  cases x <;> cases y <;> simp only [lub, ge] <;> try trivial
  rename_i a b
  by_cases h : a = b
  · rw [@if_pos _ (X.eq a b) h]
  · rw [@if_neg _ (X.eq a b) h]; trivial

theorem ge_lub_right : ∀ x y, ge X (lub X x y) y := by
  intro x y
  cases x <;> cases y <;> simp only [lub, ge] <;> try trivial
  rename_i a b
  by_cases h : a = b
  · rw [@if_pos _ (X.eq a b) h]; exact h
  · rw [@if_neg _ (X.eq a b) h]; trivial

/-- Lean: `Module LFlat(X) <: SEMILATTICE_WITH_TOP`. -/
def instSEMILATTICE_WITH_TOP : SEMILATTICE_WITH_TOP where
  t := t X
  eq := eq X
  eq_refl := eq_refl X
  eq_sym := eq_sym X
  eq_trans := eq_trans X
  beq := beq X
  beq_correct := beq_correct X
  ge := ge X
  ge_refl := ge_refl X
  ge_trans := ge_trans X
  bot := bot X
  ge_bot := ge_bot X
  lub := lub X
  ge_lub_left := ge_lub_left X
  ge_lub_right := ge_lub_right X
  top := top X
  ge_top := ge_top X

end
end LFlat

/-! # Boolean semi-lattice -/

/-! This semi-lattice has only two elements, `bot` and `top`, trivially
  ordered. -/

namespace LBoolean

abbrev t := Bool

def eq (x y : t) := (x = y)
theorem eq_refl : ∀ x, eq x x := fun _ => rfl
theorem eq_sym : ∀ x y, eq x y → eq y x := fun _ _ h => h.symm
theorem eq_trans : ∀ x y z, eq x y → eq y z → eq x z := fun _ _ _ h1 h2 => h1.trans h2

def beq : t → t → Bool := fun x y => x == y

theorem beq_correct : ∀ x y, beq x y = true → eq x y := by
  intro x y h; simpa [beq, eq] using h

def ge (x y : t) : Prop := x = y ∨ x = true

theorem ge_refl : ∀ x y, eq x y → ge x y := fun _ _ h => Or.inl h

theorem ge_trans : ∀ x y z, ge x y → ge y z → ge x z := by
  intro x y z; simp only [ge]; cases x <;> cases y <;> cases z <;> simp

def bot : t := false

theorem ge_bot : ∀ x, ge x bot := by
  intro x; cases x <;> simp [ge, bot]

def top : t := true

theorem ge_top : ∀ x, ge top x := fun _ => Or.inr rfl

def lub (x y : t) : t := x || y

theorem ge_lub_left : ∀ x y, ge (lub x y) x := by
  intro x y; cases x <;> cases y <;> simp [ge, lub]

theorem ge_lub_right : ∀ x y, ge (lub x y) y := by
  intro x y; cases x <;> cases y <;> simp [ge, lub]

/-- Lean: `Module LBoolean <: SEMILATTICE_WITH_TOP`. -/
def instSEMILATTICE_WITH_TOP : SEMILATTICE_WITH_TOP where
  t := t
  eq := eq
  eq_refl := eq_refl
  eq_sym := eq_sym
  eq_trans := eq_trans
  beq := beq
  beq_correct := beq_correct
  ge := ge
  ge_refl := ge_refl
  ge_trans := ge_trans
  bot := bot
  ge_bot := ge_bot
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right
  top := top
  ge_top := ge_top

end LBoolean

/-! # Option semi-lattice -/

/-! This lattice adds a top element (represented by `None`) to a given
  semi-lattice (whose elements are injected via `Some`). -/

namespace LOption

section
variable (L : SEMILATTICE)

abbrev t : Type := Option L.t

def eq (x y : t L) : Prop :=
  match x, y with
  | none, none => True
  | some x1, some y1 => L.eq x1 y1
  | _, _ => False

theorem eq_refl : ∀ x, eq L x x := by
  intro x; cases x
  · trivial
  · exact L.eq_refl _

theorem eq_sym : ∀ x y, eq L x y → eq L y x := by
  intro x y; cases x <;> cases y <;> simp only [eq, imp_self]
  exact L.eq_sym _ _

theorem eq_trans : ∀ x y z, eq L x y → eq L y z → eq L x z := by
  intro x y z; cases x <;> cases y <;> cases z <;> simp [eq]
  exact L.eq_trans _ _ _

def beq (x y : t L) : Bool :=
  match x, y with
  | none, none => true
  | some x1, some y1 => L.beq x1 y1
  | _, _ => false

theorem beq_correct : ∀ x y, beq L x y = true → eq L x y := by
  intro x y; cases x <;> cases y <;> simp [beq, eq]
  exact L.beq_correct _ _

def ge (x y : t L) : Prop :=
  match x, y with
  | none, _ => True
  | _, none => False
  | some x1, some y1 => L.ge x1 y1

theorem ge_refl : ∀ x y, eq L x y → ge L x y := by
  intro x y; cases x <;> cases y <;> simp [eq, ge]
  exact L.ge_refl _ _

theorem ge_trans : ∀ x y z, ge L x y → ge L y z → ge L x z := by
  intro x y z; cases x <;> cases y <;> cases z <;> simp [ge]
  exact L.ge_trans _ _ _

def bot : t L := some L.bot

theorem ge_bot : ∀ x, ge L x (bot L) := by
  intro x; cases x
  · trivial
  · exact L.ge_bot _

def lub (x y : t L) : t L :=
  match x, y with
  | none, _ => none
  | _, none => none
  | some x1, some y1 => some (L.lub x1 y1)

theorem ge_lub_left : ∀ x y, ge L (lub L x y) x := by
  intro x y; cases x <;> cases y <;> simp only [lub, ge] <;> try trivial
  exact L.ge_lub_left _ _

theorem ge_lub_right : ∀ x y, ge L (lub L x y) y := by
  intro x y; cases x <;> cases y <;> simp only [lub, ge] <;> try trivial
  exact L.ge_lub_right _ _

def top : t L := none

theorem ge_top : ∀ x, ge L (top L) x := by
  intro x; trivial

/-- Lean: `Module LOption(L) <: SEMILATTICE_WITH_TOP`. -/
def instSEMILATTICE_WITH_TOP : SEMILATTICE_WITH_TOP where
  t := t L
  eq := eq L
  eq_refl := eq_refl L
  eq_sym := eq_sym L
  eq_trans := eq_trans L
  beq := beq L
  beq_correct := beq_correct L
  ge := ge L
  ge_refl := ge_refl L
  ge_trans := ge_trans L
  bot := bot L
  ge_bot := ge_bot L
  lub := lub L
  ge_lub_left := ge_lub_left L
  ge_lub_right := ge_lub_right L
  top := top L
  ge_top := ge_top L

end
end LOption

end CompCert.Lattice

import CompCert.lib.Ordered

/-!
# Finite sets as AVL trees (Lean-only substitute for Rocq's standard library)

No CompCert counterpart. `lib/FSetAVLplus.v` starts with

    From Coq Require Import FSetInterface.
    From Coq Require FSetAVL.
    Module Make(X: OrderedType).
    Include FSetAVL.Make(X).
    Module Raw := MSet.Raw.

and `FSetInterface`, `FSetAVL`, `MSetAVL` (its `Raw` trees) and `FSetFacts`/`FSetProperties` are
the Rocq standard library, not CompCert, so they are not mirrored (CONVENTIONS §1, P7). This module
provides the minimal part of them that `lib/FSetAVLplus.lean`, `backend/Allocation.lean` and
`backend/Allocproof.lean` use, with the Rocq names (Lean core only, no Mathlib):

- `Raw`: the trees of `MSetAVL.Raw` (`Leaf`, `Node h l x r`, `h` the height), membership `In`
  (`IsRoot`, `InLeft`, `InRight`, up to `X.eq`), the search-tree invariant `bst` (`BSLeaf`,
  `BSNode`, with `lt_tree`/`gt_tree`), and the operations of `MSetAVL.Raw` with MSetAVL's
  algorithms: `height`, `create`, `bal` (rotations), `add`, `join`, `remove_min`, `merge`,
  `remove`, `concat`, `split`, `union`, `mem`, `elements`, `fold`, `for_all`; `equal` compares the
  two sorted element lists (Rocq's MSetAVL walks both trees with enumerations: same result, also
  linear). Heights are `Nat` (MSetAVL: `Int.t`). Specifications: `In_node_iff`, `join_spec`,
  `join_ok`, `concat_spec`, `concat_ok`, ... The proofs go through the in-order list `toList`
  (Lean-only proof device): `bst s` iff `toList s` is strictly sorted, and the rotations of `bal`
  do not change `toList`.
- `MSet.t`: the record `Mkt { this; is_ok }` of a tree and its invariant (Rocq's `MSet.t` of
  `FSetAVL.Make`); `t := MSet.t`, `elt := X.t`.
- The `FSetInterface.S` operations and specifications used by CompCert (`empty`, `mem`, `add`,
  `remove`, `union`, `equal`, `fold`, `for_all`, `elements`; `In`, `Equal`, `Subset`, `Empty`,
  `For_all`; `empty_1`, `add_1`…`add_3`, `remove_1`…`remove_3`, `union_1`…`union_3`, `equal_1`,
  `equal_2`, `mem_1`, `mem_2`, `for_all_1`, `for_all_2`, `fold_1`, `elements_1`…`elements_3`, `In_1`),
  and the facts of `FSetFacts`/`FSetProperties` that Allocproof uses (`add_iff`, `remove_iff`,
  `union_iff`, `In_dec`, `Add`, `fold_rec` with a `Prop`-valued motive).

The functor argument `X : OrderedType` (`lib/Ordered.lean`) is implicit: it is determined by the
type of the trees and sets.
-/

namespace CompCert.FSetAVL

open CompCert.Ordered

/-! ## Facts about ordered types (Rocq: `OrderedTypeFacts`) -/

section OrderedFacts
variable {X : OrderedType}

theorem lt_irrefl (x : X.t) : ¬ X.lt x x := fun h => X.lt_not_eq x x h (X.eq_refl x)

theorem lt_eq {x y z : X.t} (h1 : X.lt x y) (h2 : X.eq y z) : X.lt x z := by
  cases X.compare x z with
  | LT l => exact l
  | EQ e => exact absurd (X.eq_trans _ _ _ e (X.eq_sym _ _ h2)) (X.lt_not_eq _ _ h1)
  | GT l => exact absurd (X.eq_sym _ _ h2) (X.lt_not_eq _ _ (X.lt_trans _ _ _ l h1))

theorem eq_lt {x y z : X.t} (h1 : X.eq x y) (h2 : X.lt y z) : X.lt x z := by
  cases X.compare x z with
  | LT l => exact l
  | EQ e => exact absurd (X.eq_trans _ _ _ (X.eq_sym _ _ h1) e) (X.lt_not_eq _ _ h2)
  | GT l => exact absurd (X.eq_sym _ _ h1) (X.lt_not_eq _ _ (X.lt_trans _ _ _ h2 l))

theorem lt_not_gt {x y : X.t} (h1 : X.lt x y) (h2 : X.lt y x) : False :=
  lt_irrefl x (X.lt_trans _ _ _ h1 h2)

theorem eq_not_lt {x y : X.t} (h1 : X.eq x y) (h2 : X.lt x y) : False :=
  X.lt_not_eq _ _ h2 h1

theorem eq_not_gt {x y : X.t} (h1 : X.eq x y) (h2 : X.lt y x) : False :=
  X.lt_not_eq _ _ h2 (X.eq_sym _ _ h1)

/-- Lean: trichotomy, from `X.compare`. -/
theorem lt_total (x y : X.t) : X.lt x y ∨ X.eq x y ∨ X.lt y x := by
  cases X.compare x y with
  | LT l => exact Or.inl l
  | EQ e => exact Or.inr (Or.inl e)
  | GT l => exact Or.inr (Or.inr l)

end OrderedFacts

/-- Lean: Rocq's `InA eqA x l` (`SetoidList`), membership up to `eqA`. -/
def InA {A : Type} (eqA : A → A → Prop) (x : A) (l : List A) : Prop := ∃ y ∈ l, eqA x y

/-- Lean: Rocq's `compat_bool eqA f` (`SetoidList`). -/
def compat_bool {A : Type} (eqA : A → A → Prop) (f : A → Bool) : Prop :=
  ∀ x y, eqA x y → f x = f y

namespace Raw

/-! ## Trees (Rocq: `MSetGenTree`, `MSetAVL.Raw`) -/

inductive tree (X : OrderedType) : Type where
  | Leaf : tree X
  | Node : Nat → tree X → X.t → tree X → tree X

export tree (Leaf Node)

section
variable {X : OrderedType}

/-- Lean: the in-order list of the elements (proof device, no Rocq counterpart). -/
def toList : tree X → List X.t
  | Leaf => []
  | Node _ l x r => toList l ++ x :: toList r

inductive In (x : X.t) : tree X → Prop where
  | IsRoot {c : Nat} {l r : tree X} {y : X.t} : X.eq x y → In x (Node c l y r)
  | InLeft {c : Nat} {l r : tree X} {y : X.t} : In x l → In x (Node c l y r)
  | InRight {c : Nat} {l r : tree X} {y : X.t} : In x r → In x (Node c l y r)

def lt_tree (x : X.t) (s : tree X) : Prop := ∀ y, In y s → X.lt y x
def gt_tree (x : X.t) (s : tree X) : Prop := ∀ y, In y s → X.lt x y

inductive bst : tree X → Prop where
  | BSLeaf : bst Leaf
  | BSNode {c : Nat} {x : X.t} {l r : tree X} :
      bst l → bst r → lt_tree x l → gt_tree x r → bst (Node c l x r)

theorem In_node_iff {c : Nat} {l : tree X} {x : X.t} {r : tree X} {y : X.t} :
    In y (Node c l x r) ↔ In y l ∨ X.eq y x ∨ In y r := by
  constructor
  · intro h
    cases h with
    | IsRoot e => exact Or.inr (Or.inl e)
    | InLeft h => exact Or.inl h
    | InRight h => exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact .InLeft h
    · exact .IsRoot h
    · exact .InRight h

theorem not_In_Leaf {y : X.t} : ¬ In y (Leaf : tree X) := fun h => nomatch h

theorem In_toList {s : tree X} {y : X.t} : In y s ↔ InA X.eq y (toList s) := by
  induction s with
  | Leaf => simp only [InA, toList, List.not_mem_nil, false_and, exists_false, iff_false]; exact not_In_Leaf
  | Node c l x r ihl ihr =>
    rw [In_node_iff, ihl, ihr]
    simp only [InA, toList, List.mem_append, List.mem_cons]
    constructor
    · rintro (⟨z, hz, e⟩ | e | ⟨z, hz, e⟩)
      · exact ⟨z, Or.inl hz, e⟩
      · exact ⟨x, Or.inr (Or.inl rfl), e⟩
      · exact ⟨z, Or.inr (Or.inr hz), e⟩
    · rintro ⟨z, (hz | rfl | hz), e⟩
      · exact Or.inl ⟨z, hz, e⟩
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨z, hz, e⟩)

/-- Lean: membership depends only on the in-order list. -/
theorem In_of_toList_eq {s s' : tree X} (h : toList s = toList s') {y : X.t} :
    In y s ↔ In y s' := by
  rw [In_toList, In_toList, h]

theorem In_1 {s : tree X} {x y : X.t} (e : X.eq x y) (h : In x s) : In y s := by
  induction h with
  | IsRoot e' => exact .IsRoot (X.eq_trans _ _ _ (X.eq_sym _ _ e) e')
  | InLeft _ ih => exact .InLeft ih
  | InRight _ ih => exact .InRight ih

/-! ### `bst` is the strict sortedness of the in-order list -/

theorem lt_tree_iff {x : X.t} {s : tree X} : lt_tree x s ↔ ∀ y ∈ toList s, X.lt y x := by
  constructor
  · intro h y hy; exact h y (In_toList.mpr ⟨y, hy, X.eq_refl y⟩)
  · intro h y hy
    obtain ⟨z, hz, e⟩ := In_toList.mp hy
    exact eq_lt e (h z hz)

theorem gt_tree_iff {x : X.t} {s : tree X} : gt_tree x s ↔ ∀ y ∈ toList s, X.lt x y := by
  constructor
  · intro h y hy; exact h y (In_toList.mpr ⟨y, hy, X.eq_refl y⟩)
  · intro h y hy
    obtain ⟨z, hz, e⟩ := In_toList.mp hy
    exact lt_eq (h z hz) (X.eq_sym _ _ e)

/-- Lean: strict sortedness of `L ++ x :: R`. -/
theorem pairwise_node_iff {L R : List X.t} {x : X.t} :
    List.Pairwise X.lt (L ++ x :: R) ↔
      List.Pairwise X.lt L ∧ List.Pairwise X.lt R ∧ (∀ y ∈ L, X.lt y x) ∧ (∀ y ∈ R, X.lt x y) := by
  rw [List.pairwise_append, List.pairwise_cons]
  constructor
  · rintro ⟨hL, ⟨hx, hR⟩, hLR⟩
    exact ⟨hL, hR, fun y hy => hLR y hy x (List.mem_cons_self ..), hx⟩
  · rintro ⟨hL, hR, hlt, hgt⟩
    refine ⟨hL, ⟨hgt, hR⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hlt a ha
    · exact X.lt_trans _ _ _ (hlt a ha) (hgt b hb)

theorem bst_iff {s : tree X} : bst s ↔ List.Pairwise X.lt (toList s) := by
  induction s with
  | Leaf => exact ⟨fun _ => List.Pairwise.nil, fun _ => .BSLeaf⟩
  | Node c l x r ihl ihr =>
    simp only [toList]
    rw [pairwise_node_iff, ← ihl, ← ihr, ← lt_tree_iff, ← gt_tree_iff]
    constructor
    · intro h; cases h with | BSNode a b c d => exact ⟨a, b, c, d⟩
    · rintro ⟨a, b, c, d⟩; exact .BSNode a b c d

/-- Lean: `bst` of a tree whose in-order list is `toList l ++ x :: toList r`. -/
theorem bst_of_toList {s l r : tree X} {x : X.t} (h : toList s = toList l ++ x :: toList r)
    (hl : bst l) (hr : bst r) (hlt : lt_tree x l) (hgt : gt_tree x r) : bst s := by
  rw [bst_iff, h, pairwise_node_iff]
  rw [bst_iff] at hl hr
  exact ⟨hl, hr, lt_tree_iff.mp hlt, gt_tree_iff.mp hgt⟩

theorem bst_node_inv {c : Nat} {l r : tree X} {x : X.t} (h : bst (Node c l x r)) :
    bst l ∧ bst r ∧ lt_tree x l ∧ gt_tree x r := by
  cases h with | BSNode a b c d => exact ⟨a, b, c, d⟩

/-! ## Operations (Rocq: `MSetAVL.Raw`) -/

def height : tree X → Nat
  | Leaf => 0
  | Node h _ _ _ => h

def create (l : tree X) (x : X.t) (r : tree X) : tree X :=
  Node (max (height l) (height r) + 1) l x r

def assert_false (l : tree X) (x : X.t) (r : tree X) : tree X := create l x r

def bal (l : tree X) (x : X.t) (r : tree X) : tree X :=
  let hl := height l
  let hr := height r
  if hl > hr + 2 then
    match l with
    | Leaf => assert_false l x r
    | Node _ ll lx lr =>
      if height ll ≥ height lr then
        create ll lx (create lr x r)
      else
        match lr with
        | Leaf => assert_false l x r
        | Node _ lrl lrx lrr =>
            create (create ll lx lrl) lrx (create lrr x r)
  else
    if hr > hl + 2 then
      match r with
      | Leaf => assert_false l x r
      | Node _ rl rx rr =>
        if height rr ≥ height rl then
          create (create l x rl) rx rr
        else
          match rl with
          | Leaf => assert_false l x r
          | Node _ rll rlx rlr =>
              create (create l x rll) rlx (create rlr rx rr)
    else
      create l x r

def add (x : X.t) : tree X → tree X
  | Leaf => Node 1 Leaf x Leaf
  | Node h l y r =>
    match X.compare x y with
    | .LT _ => bal (add x l) y r
    | .EQ _ => Node h l y r
    | .GT _ => bal l y (add x r)

def join : tree X → X.t → tree X → tree X
  | Leaf, x, r => add x r
  | l@(Node _ _ _ _), x, Leaf => add x l
  | l@(Node lh ll lx lr), x, r@(Node rh rl rx rr) =>
    if lh > rh + 2 then bal ll lx (join lr x r)
    else if rh > lh + 2 then bal (join l x rl) rx rr
    else create l x r
termination_by l _ r => sizeOf l + sizeOf r
decreasing_by all_goals (subst_vars; simp only [tree.Node.sizeOf_spec]; omega)

def remove_min : tree X → X.t → tree X → tree X × X.t
  | Leaf, x, r => (r, x)
  | Node _ ll lx lr, x, r =>
    let p := remove_min ll lx lr
    (bal p.1 x r, p.2)

def merge (s1 s2 : tree X) : tree X :=
  match s1, s2 with
  | Leaf, _ => s2
  | _, Leaf => s1
  | _, Node _ l2 x2 r2 =>
    let p := remove_min l2 x2 r2
    bal s1 p.2 p.1

def remove (x : X.t) : tree X → tree X
  | Leaf => Leaf
  | Node _ l y r =>
    match X.compare x y with
    | .LT _ => bal (remove x l) y r
    | .EQ _ => merge l r
    | .GT _ => bal l y (remove x r)

def concat (s1 s2 : tree X) : tree X :=
  match s1, s2 with
  | Leaf, _ => s2
  | _, Leaf => s1
  | _, Node _ l2 x2 r2 =>
    let p := remove_min l2 x2 r2
    join s1 p.2 p.1

structure triple (X : OrderedType) where
  t_left : tree X
  t_in : Bool
  t_right : tree X

def split (x : X.t) : tree X → triple X
  | Leaf => ⟨Leaf, false, Leaf⟩
  | Node _ l y r =>
    match X.compare x y with
    | .LT _ => let p := split x l; ⟨p.t_left, p.t_in, join p.t_right y r⟩
    | .EQ _ => ⟨l, true, r⟩
    | .GT _ => let p := split x r; ⟨join l y p.t_left, p.t_in, p.t_right⟩

def union : tree X → tree X → tree X
  | Leaf, s2 => s2
  | s1@(Node _ _ _ _), Leaf => s1
  | Node _ l1 x1 r1, s2@(Node _ _ _ _) =>
    let p := split x1 s2
    join (union l1 p.t_left) x1 (union r1 p.t_right)

def mem (x : X.t) : tree X → Bool
  | Leaf => false
  | Node _ l y r =>
    match X.compare x y with
    | .LT _ => mem x l
    | .EQ _ => true
    | .GT _ => mem x r

def elements_aux (acc : List X.t) : tree X → List X.t
  | Leaf => acc
  | Node _ l x r => elements_aux (x :: elements_aux acc r) l

def elements (s : tree X) : List X.t := elements_aux [] s

def fold {A : Type} (f : X.t → A → A) : tree X → A → A
  | Leaf, a => a
  | Node _ l x r, a => fold f r (f x (fold f l a))

def for_all (f : X.t → Bool) : tree X → Bool
  | Leaf => true
  | Node _ l x r => f x && for_all f l && for_all f r

/-- Lean: pointwise `X.eq` test of two lists, with `X.compare`. -/
def eqb_list : List X.t → List X.t → Bool
  | [], [] => true
  | a :: l, b :: m =>
    (match X.compare a b with | .EQ _ => true | _ => false) && eqb_list l m
  | _, _ => false

def equal (s1 s2 : tree X) : Bool := eqb_list (elements s1) (elements s2)

/-! ## Specifications -/

/-! ### `create`, `bal` -/

theorem toList_create (l : tree X) (x : X.t) (r : tree X) :
    toList (create l x r) = toList l ++ x :: toList r := rfl

theorem toList_bal (l : tree X) (x : X.t) (r : tree X) :
    toList (bal l x r) = toList l ++ x :: toList r := by
  unfold bal
  dsimp only
  split
  · split
    · rfl
    · split
      · simp [create, toList, List.append_assoc]
      · split
        · rfl
        · simp [create, toList, List.append_assoc]
  · split
    · split
      · rfl
      · split
        · simp [create, toList, List.append_assoc]
        · split
          · rfl
          · simp [create, toList, List.append_assoc]
    · rfl

theorem bal_spec {l : tree X} {x : X.t} {r : tree X} {y : X.t} :
    In y (bal l x r) ↔ In y l ∨ X.eq y x ∨ In y r := by
  rw [In_of_toList_eq (s' := Node 0 l x r) (toList_bal l x r), In_node_iff]

theorem bal_ok {l : tree X} {x : X.t} {r : tree X} (hl : bst l) (hr : bst r)
    (hlt : lt_tree x l) (hgt : gt_tree x r) : bst (bal l x r) :=
  bst_of_toList (toList_bal l x r) hl hr hlt hgt

theorem create_spec {l : tree X} {x : X.t} {r : tree X} {y : X.t} :
    In y (create l x r) ↔ In y l ∨ X.eq y x ∨ In y r := In_node_iff

theorem create_ok {l : tree X} {x : X.t} {r : tree X} (hl : bst l) (hr : bst r)
    (hlt : lt_tree x l) (hgt : gt_tree x r) : bst (create l x r) := .BSNode hl hr hlt hgt

/-! ### `add` -/

theorem add_spec' {s : tree X} {x y : X.t} : In y (add x s) ↔ X.eq y x ∨ In y s := by
  induction s with
  | Leaf => simp only [add, In_node_iff, not_In_Leaf, false_or, or_false]
  | Node c l z r ihl ihr =>
    simp only [add]
    split
    · rw [bal_spec, ihl, In_node_iff]; simp only [or_assoc, or_comm, or_left_comm]
    · rename_i e _
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · exact .IsRoot (X.eq_trans _ _ _ h e)
        · exact h
    · rw [bal_spec, ihr, In_node_iff]; simp only [or_assoc, or_comm, or_left_comm]

theorem add_ok {s : tree X} {x : X.t} (hs : bst s) : bst (add x s) := by
  induction s with
  | Leaf =>
    exact .BSNode .BSLeaf .BSLeaf (fun _ h => absurd h not_In_Leaf)
      (fun _ h => absurd h not_In_Leaf)
  | Node c l z r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := bst_node_inv hs
    simp only [add]
    split
    · rename_i lt _
      refine bal_ok (ihl hl) hr ?_ hgt
      intro y hy
      rcases add_spec'.mp hy with e | h
      · exact eq_lt e lt
      · exact hlt y h
    · exact hs
    · rename_i lt _
      refine bal_ok hl (ihr hr) hlt ?_
      intro y hy
      rcases add_spec'.mp hy with e | h
      · exact lt_eq lt (X.eq_sym _ _ e)
      · exact hgt y h

/-! ### `join` -/

theorem join_spec {l : tree X} {x : X.t} {r : tree X} {y : X.t} :
    In y (join l x r) ↔ X.eq y x ∨ In y l ∨ In y r := by
  induction l, x, r using join.induct with
  | case1 x r =>
    rw [join, add_spec']; simp only [not_In_Leaf, false_or]
  | case2 l x _ =>
    rw [join, add_spec']; simp only [not_In_Leaf, or_false]
  | case3 lh ll lx lr x rh rl rx rr hgt ih =>
    rw [join, if_pos hgt, bal_spec, ih]
    simp only [In_node_iff, or_assoc, or_comm, or_left_comm]
  | case4 lh ll lx lr x rh rl rx rr hgt hgt' ih =>
    rw [join, if_neg hgt, if_pos hgt', bal_spec, ih]
    simp only [In_node_iff, or_assoc, or_comm, or_left_comm]
  | case5 lh ll lx lr x rh rl rx rr hgt hgt' =>
    rw [join, if_neg hgt, if_neg hgt', create_spec]
    simp only [In_node_iff, or_assoc, or_comm, or_left_comm]

theorem join_ok {l : tree X} {x : X.t} {r : tree X} (hl : bst l) (hr : bst r)
    (hlt : lt_tree x l) (hgt : gt_tree x r) : bst (join l x r) := by
  induction l, x, r using join.induct with
  | case1 x r => rw [join]; exact add_ok hr
  | case2 l x _ => rw [join]; exact add_ok hl
  | case3 lh ll lx lr x rh rl rx rr hh ih =>
    rw [join, if_pos hh]
    obtain ⟨hll, hlr, hltl, hgtl⟩ := bst_node_inv hl
    have hlx : X.lt lx x := hlt lx (.IsRoot (X.eq_refl _))
    refine bal_ok hll (ih hlr hr (fun y hy => hlt y (.InRight hy)) hgt) hltl ?_
    intro y hy
    rcases join_spec.mp hy with e | h | h
    · exact lt_eq hlx (X.eq_sym _ _ e)
    · exact hgtl y h
    · exact X.lt_trans _ _ _ hlx (hgt y h)
  | case4 lh ll lx lr x rh rl rx rr hh hh' ih =>
    rw [join, if_neg hh, if_pos hh']
    obtain ⟨hrl, hrr, hltr, hgtr⟩ := bst_node_inv hr
    have hxr : X.lt x rx := hgt rx (.IsRoot (X.eq_refl _))
    refine bal_ok (ih hl hrl hlt (fun y hy => hgt y (.InLeft hy))) hrr ?_ hgtr
    intro y hy
    rcases join_spec.mp hy with e | h | h
    · exact eq_lt e hxr
    · exact X.lt_trans _ _ _ (hlt y h) hxr
    · exact hltr y h
  | case5 lh ll lx lr x rh rl rx rr hh hh' =>
    rw [join, if_neg hh, if_neg hh']
    exact create_ok hl hr hlt hgt

/-! ### `remove_min`, `merge`, `remove` -/

theorem toList_remove_min (l : tree X) (x : X.t) (r : tree X) :
    toList l ++ x :: toList r =
      (remove_min l x r).2 :: toList (remove_min l x r).1 := by
  induction l generalizing x r with
  | Leaf => rfl
  | Node c ll lx lr ihl _ =>
    simp only [remove_min, toList_bal, toList]
    rw [show toList ll ++ lx :: toList lr ++ x :: toList r =
      (toList ll ++ lx :: toList lr) ++ x :: toList r by simp, ihl lx lr]
    simp

theorem toList_merge (s1 s2 : tree X) : toList (merge s1 s2) = toList s1 ++ toList s2 := by
  unfold merge
  split
  · rfl
  · simp [toList]
  · rename_i c l2 x2 r2 _
    rw [toList_bal]
    simp only [toList]
    rw [toList_remove_min l2 x2 r2]

theorem merge_spec {s1 s2 : tree X} {y : X.t} : In y (merge s1 s2) ↔ In y s1 ∨ In y s2 := by
  rw [In_toList, In_toList, In_toList, toList_merge]
  simp only [InA, List.mem_append]
  constructor
  · rintro ⟨z, hz | hz, e⟩
    · exact Or.inl ⟨z, hz, e⟩
    · exact Or.inr ⟨z, hz, e⟩
  · rintro (⟨z, hz, e⟩ | ⟨z, hz, e⟩)
    · exact ⟨z, Or.inl hz, e⟩
    · exact ⟨z, Or.inr hz, e⟩

theorem merge_ok {s1 s2 : tree X} (h1 : bst s1) (h2 : bst s2)
    (h : ∀ y1 y2, In y1 s1 → In y2 s2 → X.lt y1 y2) : bst (merge s1 s2) := by
  rw [bst_iff, toList_merge, List.pairwise_append]
  rw [bst_iff] at h1 h2
  refine ⟨h1, h2, fun a ha b hb => h a b ?_ ?_⟩
  · exact In_toList.mpr ⟨a, ha, X.eq_refl a⟩
  · exact In_toList.mpr ⟨b, hb, X.eq_refl b⟩

theorem remove_spec {s : tree X} {x y : X.t} (hs : bst s) :
    In y (remove x s) ↔ In y s ∧ ¬ X.eq y x := by
  induction s with
  | Leaf => simp only [remove, not_In_Leaf, false_and]
  | Node c l z r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := bst_node_inv hs
    simp only [remove]
    split
    · rename_i lt _
      rw [bal_spec, ihl hl, In_node_iff]
      constructor
      · rintro (⟨h, ne⟩ | e | h)
        · exact ⟨Or.inl h, ne⟩
        · exact ⟨Or.inr (Or.inl e), fun e' => eq_not_lt (X.eq_trans _ _ _ (X.eq_sym _ _ e') e) lt⟩
        · exact ⟨Or.inr (Or.inr h), fun e' => eq_not_gt e' (X.lt_trans _ _ _ lt (hgt y h))⟩
      · rintro ⟨h | e | h, ne⟩
        · exact Or.inl ⟨h, ne⟩
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr h)
    · rename_i e _
      rw [merge_spec]
      constructor
      · rintro (h | h)
        · exact ⟨.InLeft h, fun e' => eq_not_lt (X.eq_trans _ _ _ e' e) (hlt y h)⟩
        · exact ⟨.InRight h, fun e' => eq_not_gt (X.eq_trans _ _ _ e' e) (hgt y h)⟩
      · rintro ⟨h, ne⟩
        rcases In_node_iff.mp h with h | e' | h
        · exact Or.inl h
        · exact absurd (X.eq_trans _ _ _ e' (X.eq_sym _ _ e)) ne
        · exact Or.inr h
    · rename_i gt _
      rw [bal_spec, ihr hr, In_node_iff]
      constructor
      · rintro (h | e | ⟨h, ne⟩)
        · exact ⟨Or.inl h, fun e' => eq_not_lt e' (X.lt_trans _ _ _ (hlt y h) gt)⟩
        · exact ⟨Or.inr (Or.inl e), fun e' => eq_not_gt (X.eq_trans _ _ _ (X.eq_sym _ _ e') e) gt⟩
        · exact ⟨Or.inr (Or.inr h), ne⟩
      · rintro ⟨h | e | h, ne⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr ⟨h, ne⟩)

theorem remove_ok {s : tree X} {x : X.t} (hs : bst s) : bst (remove x s) := by
  induction s with
  | Leaf => exact .BSLeaf
  | Node c l z r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := bst_node_inv hs
    simp only [remove]
    split
    · exact bal_ok (ihl hl) hr (fun y hy => hlt y ((remove_spec hl).mp hy).1) hgt
    · exact merge_ok hl hr (fun y1 y2 h1 h2 => X.lt_trans _ _ _ (hlt y1 h1) (hgt y2 h2))
    · exact bal_ok hl (ihr hr) hlt (fun y hy => hgt y ((remove_spec hr).mp hy).1)

/-! ### `concat` -/

theorem concat_spec {s1 s2 : tree X} {y : X.t} : In y (concat s1 s2) ↔ In y s1 ∨ In y s2 := by
  unfold concat
  split
  · simp only [not_In_Leaf, false_or]
  · simp only [not_In_Leaf, or_false]
  · rename_i c l2 x2 r2 _
    rw [join_spec, In_of_toList_eq (s := Node c l2 x2 r2) (s' := Node 0 Leaf (remove_min l2 x2 r2).2
      (remove_min l2 x2 r2).1) (by simp only [toList]; rw [toList_remove_min]; rfl)]
    simp only [In_node_iff, not_In_Leaf, false_or, or_assoc, or_comm]

theorem concat_ok {s1 s2 : tree X} (h1 : bst s1) (h2 : bst s2)
    (h : ∀ y1 y2, In y1 s1 → In y2 s2 → X.lt y1 y2) : bst (concat s1 s2) := by
  unfold concat
  split
  · exact h2
  · exact h1
  · rename_i c l2 x2 r2 _
    have heq : toList (Node c l2 x2 r2) = toList (Node 0 Leaf (remove_min l2 x2 r2).2
        (remove_min l2 x2 r2).1) := by simp only [toList]; rw [toList_remove_min]; rfl
    have h2' : bst (Node 0 Leaf (remove_min l2 x2 r2).2 (remove_min l2 x2 r2).1) := by
      rw [bst_iff, ← heq, ← bst_iff]; exact h2
    obtain ⟨_, hr, _, hgt⟩ := bst_node_inv h2'
    refine join_ok h1 hr ?_ hgt
    intro y hy
    exact h y _ hy ((In_of_toList_eq heq).mpr (.IsRoot (X.eq_refl _)))

/-! ### `split` -/

theorem split_spec {s : tree X} {x : X.t} (hs : bst s) :
    (∀ y, In y (split x s).t_left ↔ In y s ∧ X.lt y x) ∧
    ((split x s).t_in = true ↔ In x s) ∧
    (∀ y, In y (split x s).t_right ↔ In y s ∧ X.lt x y) ∧
    bst (split x s).t_left ∧ bst (split x s).t_right := by
  induction s with
  | Leaf =>
    simp only [split, not_In_Leaf, false_and, Bool.false_eq_true, implies_true, true_and]
    exact ⟨.BSLeaf, .BSLeaf⟩
  | Node c l z r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := bst_node_inv hs
    simp only [split]
    split
    · rename_i lt _
      obtain ⟨hL, hB, hR, okL, okR⟩ := ihl hl
      refine ⟨fun y => ?_, ?_, fun y => ?_, okL, ?_⟩
      · rw [hL, In_node_iff]
        constructor
        · rintro ⟨h, h'⟩; exact ⟨Or.inl h, h'⟩
        · rintro ⟨h | e | h, h'⟩
          · exact ⟨h, h'⟩
          · exact absurd (X.lt_trans _ _ _ (eq_lt (X.eq_sym _ _ e) h') lt) (lt_irrefl _)
          · exact absurd (X.lt_trans _ _ _ (X.lt_trans _ _ _ (hgt y h) h') lt) (lt_irrefl _)
      · rw [hB, In_node_iff]
        constructor
        · exact fun h => Or.inl h
        · rintro (h | e | h)
          · exact h
          · exact absurd e (X.lt_not_eq _ _ lt)
          · exact absurd (X.lt_trans _ _ _ lt (hgt x h)) (lt_irrefl _)
      · rw [join_spec, hR, In_node_iff]
        constructor
        · rintro (e | ⟨h, h'⟩ | h)
          · exact ⟨Or.inr (Or.inl e), lt_eq lt (X.eq_sym _ _ e)⟩
          · exact ⟨Or.inl h, h'⟩
          · exact ⟨Or.inr (Or.inr h), X.lt_trans _ _ _ lt (hgt y h)⟩
        · rintro ⟨h | e | h, h'⟩
          · exact Or.inr (Or.inl ⟨h, h'⟩)
          · exact Or.inl e
          · exact Or.inr (Or.inr h)
      · refine join_ok okR hr ?_ hgt
        intro y hy; exact hlt y ((hR y).mp hy).1
    · rename_i e _
      refine ⟨fun y => ?_, ?_, fun y => ?_, hl, hr⟩
      · rw [In_node_iff]
        constructor
        · intro h; exact ⟨Or.inl h, lt_eq (hlt y h) (X.eq_sym _ _ e)⟩
        · rintro ⟨h | e' | h, h'⟩
          · exact h
          · exact absurd (lt_eq h' e) (fun h'' => eq_not_lt e' h'')
          · exact absurd (X.lt_trans _ _ _ (hgt y h) (lt_eq h' e)) (lt_irrefl _)
      · simp only [true_iff]; exact .IsRoot e
      · rw [In_node_iff]
        constructor
        · intro h; exact ⟨Or.inr (Or.inr h), eq_lt e (hgt y h)⟩
        · rintro ⟨h | e' | h, h'⟩
          · exact absurd (X.lt_trans _ _ _ (eq_lt (X.eq_sym _ _ e) h') (hlt y h)) (lt_irrefl _)
          · exact absurd (eq_lt (X.eq_sym _ _ e) h') (fun h'' => eq_not_gt e' h'' |>.elim)
          · exact h
    · rename_i gt _
      obtain ⟨hL, hB, hR, okL, okR⟩ := ihr hr
      refine ⟨fun y => ?_, ?_, fun y => ?_, ?_, okR⟩
      · rw [join_spec, hL, In_node_iff]
        constructor
        · rintro (e | h | ⟨h, h'⟩)
          · exact ⟨Or.inr (Or.inl e), eq_lt e gt⟩
          · exact ⟨Or.inl h, X.lt_trans _ _ _ (hlt y h) gt⟩
          · exact ⟨Or.inr (Or.inr h), h'⟩
        · rintro ⟨h | e | h, h'⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inl e
          · exact Or.inr (Or.inr ⟨h, h'⟩)
      · rw [hB, In_node_iff]
        constructor
        · exact fun h => Or.inr (Or.inr h)
        · rintro (h | e | h)
          · exact absurd (X.lt_trans _ _ _ (hlt x h) gt) (lt_irrefl _)
          · exact absurd (X.eq_sym _ _ e) (X.lt_not_eq _ _ gt)
          · exact h
      · rw [hR, In_node_iff]
        constructor
        · rintro ⟨h, h'⟩; exact ⟨Or.inr (Or.inr h), h'⟩
        · rintro ⟨h | e | h, h'⟩
          · exact absurd (X.lt_trans _ _ _ (X.lt_trans _ _ _ gt h') (hlt y h)) (lt_irrefl _)
          · exact absurd (X.lt_trans _ _ _ gt (lt_eq h' e)) (lt_irrefl _)
          · exact ⟨h, h'⟩
      · refine join_ok hl okL hlt ?_
        intro y hy; exact hgt y ((hL y).mp hy).1

/-! ### `union` -/

theorem union_spec_ok {s1 s2 : tree X} (h1 : bst s1) (h2 : bst s2) :
    (∀ y, In y (union s1 s2) ↔ In y s1 ∨ In y s2) ∧ bst (union s1 s2) := by
  induction s1 generalizing s2 with
  | Leaf =>
    cases s2 <;> simp only [union, not_In_Leaf, false_or, implies_true, true_and] <;> exact h2
  | Node c l1 x1 r1 ihl ihr =>
    cases s2 with
    | Leaf => simp only [union, not_In_Leaf, or_false, implies_true, true_and]; exact h1
    | Node c2 l2 x2 r2 =>
      obtain ⟨hl, hr, hlt, hgt⟩ := bst_node_inv h1
      obtain ⟨hL, _, hR, okL, okR⟩ := split_spec (x := x1) h2
      obtain ⟨uL, okUL⟩ := ihl hl okL
      obtain ⟨uR, okUR⟩ := ihr hr okR
      simp only [union]
      refine ⟨fun y => ?_, ?_⟩
      · rw [join_spec, uL, uR, hL, hR, In_node_iff (l := l1)]
        constructor
        · rintro (e | (h | ⟨h, _⟩) | (h | ⟨h, _⟩))
          · exact Or.inl (Or.inr (Or.inl e))
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr (Or.inr h))
          · exact Or.inr h
        · rintro ((h | e | h) | h)
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inl e
          · exact Or.inr (Or.inr (Or.inl h))
          · rcases lt_total y x1 with lt | e | gt
            · exact Or.inr (Or.inl (Or.inr ⟨h, lt⟩))
            · exact Or.inl e
            · exact Or.inr (Or.inr (Or.inr ⟨h, gt⟩))
      · refine join_ok okUL okUR ?_ ?_
        · intro y hy
          rcases (uL y).mp hy with h | h
          · exact hlt y h
          · exact ((hL y).mp h).2
        · intro y hy
          rcases (uR y).mp hy with h | h
          · exact hgt y h
          · exact ((hR y).mp h).2

/-! ### `mem`, `elements`, `fold`, `for_all`, `equal` -/

theorem mem_spec {s : tree X} {x : X.t} (hs : bst s) : mem x s = true ↔ In x s := by
  induction s with
  | Leaf => simp only [mem, Bool.false_eq_true, not_In_Leaf]
  | Node c l y r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := bst_node_inv hs
    simp only [mem]
    split
    · rename_i lt _
      rw [ihl hl, In_node_iff]
      constructor
      · exact fun h => Or.inl h
      · rintro (h | e | h)
        · exact h
        · exact absurd e (X.lt_not_eq _ _ lt)
        · exact absurd (X.lt_trans _ _ _ lt (hgt x h)) (lt_irrefl _)
    · rename_i e _
      simp only [true_iff]; exact .IsRoot e
    · rename_i gt _
      rw [ihr hr, In_node_iff]
      constructor
      · exact fun h => Or.inr (Or.inr h)
      · rintro (h | e | h)
        · exact absurd (X.lt_trans _ _ _ (hlt x h) gt) (lt_irrefl _)
        · exact absurd (X.eq_sym _ _ e) (X.lt_not_eq _ _ gt)
        · exact h

theorem elements_aux_eq (acc : List X.t) (s : tree X) :
    elements_aux acc s = toList s ++ acc := by
  induction s generalizing acc with
  | Leaf => rfl
  | Node c l x r ihl ihr => simp [elements_aux, toList, ihl, ihr]

theorem elements_eq (s : tree X) : elements s = toList s := by
  simp [elements, elements_aux_eq]

theorem fold_eq {A : Type} (f : X.t → A → A) (s : tree X) (a : A) :
    fold f s a = (toList s).foldl (fun a e => f e a) a := by
  induction s generalizing a with
  | Leaf => rfl
  | Node c l x r ihl ihr => simp [fold, toList, ihl, ihr]

theorem for_all_eq (f : X.t → Bool) (s : tree X) : for_all f s = (toList s).all f := by
  induction s with
  | Leaf => rfl
  | Node c l x r ihl ihr =>
    simp only [for_all, toList, List.all_append, List.all_cons, ihl, ihr]
    cases f x <;> simp

/-- Lean: pointwise `X.eq` of two lists. -/
def eq_list : List X.t → List X.t → Prop
  | [], [] => True
  | a :: l, b :: m => X.eq a b ∧ eq_list l m
  | _, _ => False

theorem eqb_list_spec {L M : List X.t} : eqb_list L M = true ↔ eq_list L M := by
  induction L generalizing M with
  | nil => cases M <;> simp [eqb_list, eq_list]
  | cons a L ih =>
    cases M with
    | nil => simp [eqb_list, eq_list]
    | cons b M =>
      simp only [eqb_list, eq_list, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h, h'⟩
        refine ⟨?_, h'⟩
        revert h; cases X.compare a b <;> simp_all
      · rintro ⟨h, h'⟩
        refine ⟨?_, h'⟩
        cases X.compare a b with
        | LT l => exact absurd h (X.lt_not_eq _ _ l)
        | EQ _ => rfl
        | GT l => exact absurd (X.eq_sym _ _ h) (X.lt_not_eq _ _ l)

/-- Lean: two strictly sorted lists with the same elements (up to `X.eq`) are pointwise
equivalent. -/
theorem sorted_eq_list {L M : List X.t} (hL : List.Pairwise X.lt L)
    (hM : List.Pairwise X.lt M) (h : ∀ y, InA X.eq y L ↔ InA X.eq y M) : eq_list L M := by
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => trivial
    | cons b M =>
      exact absurd ((h b).mpr ⟨b, List.mem_cons_self .., X.eq_refl b⟩) (by simp [InA])
  | cons a L ih =>
    cases M with
    | nil =>
      exact absurd ((h a).mp ⟨a, List.mem_cons_self .., X.eq_refl a⟩) (by simp [InA])
    | cons b M =>
      rw [List.pairwise_cons] at hL hM
      have ha := (h a).mp ⟨a, List.mem_cons_self .., X.eq_refl a⟩
      have hb := (h b).mpr ⟨b, List.mem_cons_self .., X.eq_refl b⟩
      have eab : X.eq a b := by
        obtain ⟨b', hb', eb⟩ := ha
        obtain ⟨a', ha', ea⟩ := hb
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact eb
        rcases List.mem_cons.mp ha' with rfl | ha'
        · exact X.eq_sym _ _ ea
        exact (lt_not_gt (lt_eq (hM.1 b' hb') (X.eq_sym _ _ eb))
          (lt_eq (hL.1 a' ha') (X.eq_sym _ _ ea))).elim
      refine ⟨eab, ih hL.2 hM.2 fun y => ?_⟩
      constructor
      · rintro ⟨z, hz, e⟩
        obtain ⟨w, hw, e'⟩ := (h y).mp ⟨z, List.mem_cons_of_mem _ hz, e⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact (eq_not_lt (X.eq_trans _ _ _ (X.eq_trans _ _ _ eab (X.eq_sym _ _ e')) e)
            (hL.1 z hz)).elim
        · exact ⟨w, hw, e'⟩
      · rintro ⟨z, hz, e⟩
        obtain ⟨w, hw, e'⟩ := (h y).mpr ⟨z, List.mem_cons_of_mem _ hz, e⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact (eq_not_lt (X.eq_trans _ _ _ (X.eq_trans _ _ _ (X.eq_sym _ _ eab)
            (X.eq_sym _ _ e')) e) (hM.1 z hz)).elim
        · exact ⟨w, hw, e'⟩

/-- Lean: pointwise equivalent lists have the same elements up to `X.eq`. -/
theorem eq_list_InA {L M : List X.t} (h : eq_list L M) (y : X.t) :
    InA X.eq y L ↔ InA X.eq y M := by
  induction L generalizing M with
  | nil => cases M <;> simp_all [eq_list]
  | cons a L ih =>
    cases M with
    | nil => simp [eq_list] at h
    | cons b M =>
      obtain ⟨e, h⟩ := h
      have ih := ih h
      simp only [InA, List.mem_cons] at ih ⊢
      constructor
      · rintro ⟨z, rfl | hz, e'⟩
        · exact ⟨b, Or.inl rfl, X.eq_trans _ _ _ e' e⟩
        · obtain ⟨w, hw, e''⟩ := ih.mp ⟨z, hz, e'⟩; exact ⟨w, Or.inr hw, e''⟩
      · rintro ⟨z, rfl | hz, e'⟩
        · exact ⟨a, Or.inl rfl, X.eq_trans _ _ _ e' (X.eq_sym _ _ e)⟩
        · obtain ⟨w, hw, e''⟩ := ih.mpr ⟨z, hz, e'⟩; exact ⟨w, Or.inr hw, e''⟩

theorem equal_spec {s1 s2 : tree X} (h1 : bst s1) (h2 : bst s2) :
    equal s1 s2 = true ↔ ∀ y, In y s1 ↔ In y s2 := by
  rw [equal, eqb_list_spec, elements_eq, elements_eq]
  constructor
  · intro h y
    rw [In_toList, In_toList]
    exact eq_list_InA h y
  · intro h
    exact sorted_eq_list (bst_iff.mp h1) (bst_iff.mp h2)
      (fun y => by rw [← In_toList, ← In_toList]; exact h y)

end

end Raw

/-! ## Finite sets (Rocq: `FSetAVL.Make`, `FSetInterface.S`) -/

namespace MSet

/-- Rocq's `MSet.t` (`MSetAVL.Make`): a tree with its invariant. -/
structure t (X : OrderedType) : Type where
  Mkt ::
  this : Raw.tree X
  is_ok : Raw.bst this

export t (Mkt this is_ok)

end MSet

abbrev t (X : OrderedType) := MSet.t X
abbrev elt (X : OrderedType) := X.t

section
variable {X : OrderedType}

def In (x : X.t) (s : t X) : Prop := Raw.In x s.this
def Equal (s s' : t X) : Prop := ∀ a, In a s ↔ In a s'
def Subset (s s' : t X) : Prop := ∀ a, In a s → In a s'
def Empty (s : t X) : Prop := ∀ a, ¬ In a s
def For_all (P : X.t → Prop) (s : t X) : Prop := ∀ x, In x s → P x
/-- Rocq's `FSetProperties.Add x s s'`. -/
def Add (x : X.t) (s s' : t X) : Prop := ∀ y, In y s' ↔ X.eq x y ∨ In y s

def empty : t X := ⟨Raw.Leaf, .BSLeaf⟩
def mem (x : X.t) (s : t X) : Bool := Raw.mem x s.this
def add (x : X.t) (s : t X) : t X := ⟨Raw.add x s.this, Raw.add_ok s.is_ok⟩
def remove (x : X.t) (s : t X) : t X := ⟨Raw.remove x s.this, Raw.remove_ok s.is_ok⟩
def union (s s' : t X) : t X :=
  ⟨Raw.union s.this s'.this, (Raw.union_spec_ok s.is_ok s'.is_ok).2⟩
def equal (s s' : t X) : Bool := Raw.equal s.this s'.this
def fold {A : Type} (f : X.t → A → A) (s : t X) (a : A) : A := Raw.fold f s.this a
def for_all (f : X.t → Bool) (s : t X) : Bool := Raw.for_all f s.this
def elements (s : t X) : List X.t := Raw.elements s.this

theorem In_1 {s : t X} {x y : X.t} : X.eq x y → In x s → In y s := Raw.In_1

theorem empty_1 : Empty (empty : t X) := fun _ h => Raw.not_In_Leaf h

theorem mem_1 {s : t X} {x : X.t} : In x s → mem x s = true := (Raw.mem_spec s.is_ok).mpr
theorem mem_2 {s : t X} {x : X.t} : mem x s = true → In x s := (Raw.mem_spec s.is_ok).mp

theorem add_1 {s : t X} {x y : X.t} : X.eq x y → In y (add x s) :=
  fun e => Raw.add_spec'.mpr (Or.inl (X.eq_sym _ _ e))
theorem add_2 {s : t X} {x y : X.t} : In y s → In y (add x s) :=
  fun h => Raw.add_spec'.mpr (Or.inr h)
theorem add_3 {s : t X} {x y : X.t} : ¬ X.eq x y → In y (add x s) → In y s := by
  intro ne h
  rcases Raw.add_spec'.mp h with e | h
  · exact absurd (X.eq_sym _ _ e) ne
  · exact h

theorem remove_1 {s : t X} {x y : X.t} : X.eq x y → ¬ In y (remove x s) :=
  fun e h => ((Raw.remove_spec s.is_ok).mp h).2 (X.eq_sym _ _ e)
theorem remove_2 {s : t X} {x y : X.t} : ¬ X.eq x y → In y s → In y (remove x s) :=
  fun ne h => (Raw.remove_spec s.is_ok).mpr ⟨h, fun e => ne (X.eq_sym _ _ e)⟩
theorem remove_3 {s : t X} {x y : X.t} : In y (remove x s) → In y s :=
  fun h => ((Raw.remove_spec s.is_ok).mp h).1

theorem union_1 {s s' : t X} {x : X.t} : In x (union s s') → In x s ∨ In x s' :=
  ((Raw.union_spec_ok s.is_ok s'.is_ok).1 x).mp
theorem union_2 {s s' : t X} {x : X.t} : In x s → In x (union s s') :=
  fun h => ((Raw.union_spec_ok s.is_ok s'.is_ok).1 x).mpr (Or.inl h)
theorem union_3 {s s' : t X} {x : X.t} : In x s' → In x (union s s') :=
  fun h => ((Raw.union_spec_ok s.is_ok s'.is_ok).1 x).mpr (Or.inr h)

theorem equal_1 {s s' : t X} : Equal s s' → equal s s' = true :=
  (Raw.equal_spec s.is_ok s'.is_ok).mpr
theorem equal_2 {s s' : t X} : equal s s' = true → Equal s s' :=
  (Raw.equal_spec s.is_ok s'.is_ok).mp

theorem fold_1 {A : Type} (s : t X) (i : A) (f : X.t → A → A) :
    fold f s i = (elements s).foldl (fun a e => f e a) i := by
  rw [fold, elements, Raw.fold_eq, Raw.elements_eq]

theorem elements_1 {s : t X} {x : X.t} : In x s → InA X.eq x (elements s) := by
  intro h; rw [elements, Raw.elements_eq]; exact Raw.In_toList.mp h
theorem elements_2 {s : t X} {x : X.t} : InA X.eq x (elements s) → In x s := by
  intro h; rw [elements, Raw.elements_eq] at h; exact Raw.In_toList.mpr h
theorem elements_3 (s : t X) : List.Pairwise X.lt (elements s) := by
  rw [elements, Raw.elements_eq]; exact Raw.bst_iff.mp s.is_ok

theorem for_all_1 {s : t X} {f : X.t → Bool} :
    compat_bool X.eq f → For_all (fun x => f x = true) s → for_all f s = true := by
  intro _ h
  rw [for_all, Raw.for_all_eq, List.all_eq_true]
  intro x hx
  exact h x (Raw.In_toList.mpr ⟨x, hx, X.eq_refl x⟩)
theorem for_all_2 {s : t X} {f : X.t → Bool} :
    compat_bool X.eq f → for_all f s = true → For_all (fun x => f x = true) s := by
  intro hc h x hx
  rw [for_all, Raw.for_all_eq, List.all_eq_true] at h
  obtain ⟨y, hy, e⟩ := Raw.In_toList.mp hx
  rw [hc x y e]; exact h y hy

/-! ### Facts (Rocq: `FSetFacts.Facts`, `FSetProperties.Properties`) -/

theorem add_iff {s : t X} {x y : X.t} : In y (add x s) ↔ X.eq x y ∨ In y s := by
  rw [In, add, Raw.add_spec']
  exact ⟨fun h => h.elim (fun e => Or.inl (X.eq_sym _ _ e)) Or.inr,
    fun h => h.elim (fun e => Or.inl (X.eq_sym _ _ e)) Or.inr⟩
theorem remove_iff {s : t X} {x y : X.t} : In y (remove x s) ↔ In y s ∧ ¬ X.eq x y := by
  rw [In, remove, Raw.remove_spec s.is_ok]
  exact ⟨fun ⟨h, ne⟩ => ⟨h, fun e => ne (X.eq_sym _ _ e)⟩,
    fun ⟨h, ne⟩ => ⟨h, fun e => ne (X.eq_sym _ _ e)⟩⟩
theorem union_iff {s s' : t X} {x : X.t} : In x (union s s') ↔ In x s ∨ In x s' :=
  (Raw.union_spec_ok s.is_ok s'.is_ok).1 x
theorem mem_iff {s : t X} {x : X.t} : In x s ↔ mem x s = true := ⟨mem_1, mem_2⟩

instance In_dec (x : X.t) (s : t X) : Decidable (In x s) :=
  decidable_of_iff _ mem_iff.symm

/-- Lean: the induction step of `fold_rec` along the sorted element list `L1 ++ L2`. -/
private theorem fold_rec_aux {A : Type} (P : t X → A → Prop) (f : X.t → A → A) (s : t X)
    (Pstep : ∀ x a s' s'', In x s → ¬ In x s' → Add x s' s'' → P s' a → P s'' (f x a)) :
    ∀ (L2 L1 : List X.t) (a : A) (s' : t X), L1 ++ L2 = elements s → L2 ≠ [] →
      (∀ y, In y s' ↔ InA X.eq y L1) → P s' a →
      P s (L2.foldl (fun a e => f e a) a) := by
  intro L2
  induction L2 with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons x L2' ih =>
    intro L1 a s' hL _ hs' hP
    have hsort := elements_3 s
    rw [← hL, Raw.pairwise_node_iff] at hsort
    have hxs : In x s := elements_2 ⟨x, by rw [← hL]; simp, X.eq_refl x⟩
    have hxs' : ¬ In x s' := by
      intro h
      obtain ⟨z, hz, e⟩ := (hs' x).mp h
      exact X.lt_not_eq _ _ (hsort.2.2.1 z hz) (X.eq_sym _ _ e)
    have hmem : ∀ y, In y s ↔ InA X.eq y (L1 ++ x :: L2') := by
      intro y; rw [hL]; exact ⟨elements_1, elements_2⟩
    cases L2' with
    | nil =>
      refine Pstep x a s' s hxs hxs' ?_ hP
      intro y
      rw [hmem y, hs' y]
      simp only [InA, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨z, hz | rfl, e⟩
        · exact Or.inr ⟨z, hz, e⟩
        · exact Or.inl (X.eq_sym _ _ e)
      · rintro (e | ⟨z, hz, e⟩)
        · exact ⟨x, Or.inr rfl, X.eq_sym _ _ e⟩
        · exact ⟨z, Or.inl hz, e⟩
    | cons x' L2'' =>
      refine ih (L1 ++ [x]) (f x a) (add x s') (by rw [← hL]; simp) (by simp) ?_
        (Pstep x a s' (add x s') hxs hxs' (fun y => add_iff) hP)
      intro y
      rw [add_iff, hs' y]
      simp only [InA, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (e | ⟨z, hz, e⟩)
        · exact ⟨x, Or.inr rfl, X.eq_sym _ _ e⟩
        · exact ⟨z, Or.inl hz, e⟩
      · rintro ⟨z, hz | rfl, e⟩
        · exact Or.inr ⟨z, hz, e⟩
        · exact Or.inl (X.eq_sym _ _ e)

/-- Rocq's `FSetProperties.fold_rec` (with a `Prop`-valued `P`). -/
theorem fold_rec {A : Type} (P : t X → A → Prop) (f : X.t → A → A) (i : A) (s : t X)
    (Pempty : ∀ s', Empty s' → P s' i)
    (Pstep : ∀ x a s' s'', In x s → ¬ In x s' → Add x s' s'' → P s' a → P s'' (f x a)) :
    P s (fold f s i) := by
  rw [fold_1]
  cases hL : elements s with
  | nil =>
    refine Pempty s (fun y hy => ?_)
    have := elements_1 hy
    rw [hL] at this
    obtain ⟨_, h, _⟩ := this
    exact absurd h (List.not_mem_nil)
  | cons x L =>
    exact fold_rec_aux P f s Pstep (x :: L) [] i empty (by simp [hL]) (by simp)
      (fun y => ⟨fun h => absurd h (empty_1 y), fun ⟨_, h, _⟩ => absurd h (List.not_mem_nil)⟩)
      (Pempty empty empty_1)

end

end CompCert.FSetAVL

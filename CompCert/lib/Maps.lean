/- *********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-     Xavier Leroy and Damien Doligez, INRIA Paris-Rocquencourt       -/
/-     Andrew W. Appel, Princeton University                           -/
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

-- Lean port of CompCert 3.17 lib/Maps.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Maps

/-! Applicative finite maps are the main data structure used in this
  project.  A finite map associates data to keys.  The two main operations
  are `set k d m`, which returns a map identical to `m` except that `d`
  is associated to `k`, and `get k m` which returns the data associated
  to key `k` in map `m`.  In this library, we distinguish two kinds of maps:
- Trees: the `get` operation returns an option type, either `None`
  if no data is associated to the key, or `Some d` otherwise.
- Maps: the `get` operation always returns a data.  If no data was explicitly
  associated with the key, a default data provided at map initialization time
  is returned.

  In this library, we provide efficient implementations of trees and
  maps whose keys range over the type `positive` of binary positive
  integers or any type that can be injected into `positive`.  The
  implementation is based on radix-2 search trees (uncompressed
  Patricia trees) and guarantees logarithmic-time operations.  An
  inefficient implementation of maps as functions is also provided. -/

-- Rocq: Require Import Coqlib.
open CompCert.Coqlib

/- To avoid useless definitions of inductors in extracted code. -/
-- Rocq: Local Unset Elimination Schemes.
-- Rocq: Local Unset Case Analysis Schemes.
-- Rocq: Set Implicit Arguments.

/-! # The abstract signatures of trees -/

/-- Lean: Rocq's `Module Type TREE` (CONVENTIONS §5). The field `elt_ok` and the axiom `get_ok` are
Lean-only: `positive = Nat`, so the instance `PTree` needs the keys to be `0 < i` for `gss` and
`gsspec` (ADAPTATIONS.md, positivity); `elt_ok := fun _ => True` for the other key types. -/
structure TREE : Type 1 where
  elt : Type
  elt_eq : ∀ (a b : elt), Decidable (a = b)
  elt_ok : elt → Prop
  t : Type → Type
  empty : ∀ {A : Type}, t A
  get : ∀ {A : Type}, elt → t A → Option A
  set : ∀ {A : Type}, elt → A → t A → t A
  remove : ∀ {A : Type}, elt → t A → t A
  /-- The ``good variables'' properties for trees, expressing
    commutations between `get`, `set` and `remove`. -/
  gempty :
    ∀ {A : Type} (i : elt), get i (empty : t A) = none
  gss :
    ∀ {A : Type} (i : elt), elt_ok i → ∀ (x : A) (m : t A), get i (set i x m) = some x
  gso :
    ∀ {A : Type} (i j : elt) (x : A) (m : t A),
    i ≠ j → get i (set j x m) = get i m
  gsspec :
    ∀ {A : Type} (i : elt), elt_ok i → ∀ (j : elt) (x : A) (m : t A),
    get i (set j x m) = @ite _ (i = j) (elt_eq i j) (some x) (get i m)
  grs :
    ∀ {A : Type} (i : elt) (m : t A), get i (remove i m) = none
  gro :
    ∀ {A : Type} (i j : elt) (m : t A),
    i ≠ j → get i (remove j m) = get i m
  grspec :
    ∀ {A : Type} (i j : elt) (m : t A),
    get i (remove j m) = @ite _ (i = j) (elt_eq i j) none (get i m)
  /-- Extensional equality between trees. -/
  beq : ∀ {A : Type}, (A → A → Bool) → t A → t A → Bool
  beq_correct :
    ∀ {A : Type} (eqA : A → A → Bool) (t1 t2 : t A),
    beq eqA t1 t2 = true ↔
    (∀ (x : elt),
     match get x t1, get x t2 with
     | none, none => True
     | some y1, some y2 => eqA y1 y2 = true
     | _, _ => False)
  /-- Applying a function to all data of a tree. -/
  map :
    ∀ {A B : Type}, (elt → A → B) → t A → t B
  gmap :
    ∀ {A B : Type} (f : elt → A → B) (i : elt) (m : t A),
    get i (map f m) = option_map (f i) (get i m)
  /-- Same as `map`, but the function does not receive the `elt` argument. -/
  map1 :
    ∀ {A B : Type}, (A → B) → t A → t B
  gmap1 :
    ∀ {A B : Type} (f : A → B) (i : elt) (m : t A),
    get i (map1 f m) = option_map f (get i m)
  /-- Applying a function pairwise to all data of two trees. -/
  combine :
    ∀ {A B C : Type}, (Option A → Option B → Option C) → t A → t B → t C
  gcombine :
    ∀ {A B C : Type} (f : Option A → Option B → Option C),
    f none none = none →
    ∀ (m1 : t A) (m2 : t B) (i : elt),
    get i (combine f m1 m2) = f (get i m1) (get i m2)
  /-- Enumerating the bindings of a tree. -/
  elements :
    ∀ {A : Type}, t A → List (elt × A)
  elements_correct :
    ∀ {A : Type} (m : t A) (i : elt) (v : A),
    get i m = some v → (i, v) ∈ elements m
  elements_complete :
    ∀ {A : Type} (m : t A) (i : elt) (v : A),
    (i, v) ∈ elements m → get i m = some v
  elements_keys_norepet :
    ∀ {A : Type} (m : t A),
    list_norepet ((elements m).map Prod.fst)
  elements_extensional :
    ∀ {A : Type} (m n : t A),
    (∀ i, get i m = get i n) →
    elements m = elements n
  elements_remove :
    ∀ {A : Type} i v (m : t A),
    get i m = some v →
    ∃ l1 l2, elements m = l1 ++ (i, v) :: l2 ∧ elements (remove i m) = l1 ++ l2
  /-- Folding a function over all bindings of a tree. -/
  fold :
    ∀ {A B : Type}, (B → elt → A → B) → t A → B → B
  fold_spec :
    ∀ {A B : Type} (f : B → elt → A → B) (v : B) (m : t A),
    fold f m v =
    List.foldl (fun a p => f a p.1 p.2) v (elements m)
  /-- Same as `fold`, but the function does not receive the `elt` argument. -/
  fold1 :
    ∀ {A B : Type}, (B → A → B) → t A → B → B
  fold1_spec :
    ∀ {A B : Type} (f : B → A → B) (v : B) (m : t A),
    fold1 f m v =
    List.foldl (fun a p => f a p.2) v (elements m)
  /-- Lean: only keys admitted by the key type are bound. -/
  get_ok :
    ∀ {A : Type} (i : elt) (m : t A) (x : A), get i m = some x → elt_ok i

/-! # The abstract signatures of maps -/

/-- Lean: Rocq's `Module Type MAP`; `elt_ok` as in `TREE`. -/
structure MAP : Type 1 where
  elt : Type
  elt_eq : ∀ (a b : elt), Decidable (a = b)
  elt_ok : elt → Prop
  t : Type → Type
  init : ∀ {A : Type}, A → t A
  get : ∀ {A : Type}, elt → t A → A
  set : ∀ {A : Type}, elt → A → t A → t A
  gi :
    ∀ {A : Type} (i : elt) (x : A), get i (init x) = x
  gss :
    ∀ {A : Type} (i : elt), elt_ok i → ∀ (x : A) (m : t A), get i (set i x m) = x
  gso :
    ∀ {A : Type} (i j : elt) (x : A) (m : t A),
    i ≠ j → get i (set j x m) = get i m
  gsspec :
    ∀ {A : Type} (i : elt), elt_ok i → ∀ (j : elt) (x : A) (m : t A),
    get i (set j x m) = @ite _ (i = j) (elt_eq i j) x (get i m)
  gsident :
    ∀ {A : Type} (i j : elt) (m : t A), get j (set i (get i m) m) = get j m
  map : ∀ {A B : Type}, (A → B) → t A → t B
  gmap :
    ∀ {A B : Type} (f : A → B) (i : elt) (m : t A),
    get i (map f m) = f (get i m)

/-! # An implementation of trees over type `positive` -/

namespace PTree

abbrev elt := positive
abbrev elt_eq := peq

/-! ## Representation of trees -/

/-! The type `tree'` of nonempty trees.  Each constructor is of the form
    `NodeXYZ`, where the bit `X` says whether there is a left subtree,
    `Y` whether there is a value at this node, and `Z` whether there is
    a right subtree. -/

-- Lean: Rocq 3.17's canonical trees (`tree'` with its seven constructors `Node001` ... `Node111`,
-- and `tree` with `Empty | Nodes`) are not ported: the port keeps the three-constructor radix tree
-- of CompCert up to 3.8, `Leaf | Node l o r` (maintainer decision: representations are kept). The
-- constructor `Node` plays the role of Rocq's smart constructor `Node`, and `Leaf` of `Empty`
-- (alias below). Consequence: `extensionality` does not hold (EXCEPTIONS.md).
inductive _root_.CompCert.Maps.PTree (A : Type) : Type where
  | Leaf : PTree A
  | Node : PTree A → Option A → PTree A → PTree A
  deriving Inhabited

abbrev tree := PTree

-- Rocq: Arguments Node001 {A} _. ... Arguments Nodes {A} _.
-- Rocq: Scheme tree'_ind := Induction for tree' Sort Prop.

abbrev t := PTree

/-! A smart constructor for type `tree`: given a (possibly empty)
      left subtree, a (possibly absent) value, and a (possibly empty)
      right subtree, it builds the corresponding tree. -/
-- Lean: Rocq's `Definition Node` is the constructor `Node` above.

/-! ## Basic operations: `empty`, `get`, `set`, `remove` -/

@[inline] def empty {A : Type} : t A := .Leaf

/-- Lean: Rocq's `get'` (on `tree'`) is merged into `get`. Structural recursion on the tree.

    The key `0` is *not* a `positive` and is treated as absent: Rocq's `positive`
    starts at `1`, so without the guard the keys `0` and `1` would land in the
    same slot (the root). -/
def get {A : Type} (p : positive) (m : tree A) : Option A :=
  match m with
  | .Leaf => none
  | .Node l o r =>
      if p ≤ 1 then (if p == 0 then none else o)
      else if p % 2 == 0 then get (p / 2) l else get (p / 2) r

/-! `set0 p x` constructs the singleton tree that maps `p` to `x`
      and has no other bindings. -/
-- Lean: `set0` and `set'` (on `tree'`) are merged into `set`.

-- `h` is unused in the body but is what discharges the termination obligation.
set_option linter.unusedVariables false in
def set {A : Type} (p : positive) (v : A) (m : tree A) : tree A :=
  if h : p ≤ 1 then
    if p == 0 then m
    else match m with
      | .Leaf => .Node .Leaf (some v) .Leaf
      | .Node l _ r => .Node l (some v) r
  else
    match m with
    | .Leaf =>
        if p % 2 == 0 then .Node (set (p / 2) v .Leaf) none .Leaf
        else .Node .Leaf none (set (p / 2) v .Leaf)
    | .Node l o r =>
        if p % 2 == 0 then .Node (set (p / 2) v l) o r
        else .Node l o (set (p / 2) v r)
termination_by p
decreasing_by all_goals extlia

/-! Removal in a nonempty tree produces a possibly empty tree.
      To simplify the code, we use the `Node` smart constructor in the
      cases where the result can be empty or nonempty, depending on the
      results of the recursive calls. -/

/-! This use of `Node` causes some run-time overhead, which we eliminate
      by partial evaluation within Coq. -/
-- Lean: `rem'` and `remove'` (on `tree'`) are merged into `remove`.

def remove {A : Type} (p : positive) (m : tree A) : tree A :=
  match m with
  | .Leaf => .Leaf
  | .Node l o r =>
      if p ≤ 1 then (if p == 0 then .Node l o r else .Node l none r)
      else if p % 2 == 0 then .Node (remove (p / 2) l) o r
      else .Node l o (remove (p / 2) r)

/-! ## Good variable properties for the basic operations -/

theorem gempty :
    ∀ {A : Type} (i : positive), get i (empty : t A) = none := by
  intros; rfl

theorem gEmpty :
    ∀ {A : Type} (i : positive), get i (@Leaf A) = none := by
  intros; rfl

-- Lean: `gss0`, `gso0` (about `set0`) have no counterpart (EXCEPTIONS.md).

theorem gss :
    ∀ {A : Type} (i : positive), 0 < i → ∀ (x : A) (m : tree A), get i (set i x m) = some x := by
  intro A p hp v
  induction p using Nat.strongRecOn with
  | _ p ih =>
    intro m
    rw [set.eq_def]
    by_cases h : p ≤ 1
    · have hp1 : p = 1 := by extlia
      subst hp1
      cases m with
      | Leaf => simp [get]
      | Node l o r => simp [get]
    · have h2 : p / 2 < p := by extlia
      have h3 : 0 < p / 2 := by extlia
      cases m with
      | Leaf => by_cases he : p % 2 == 0 <;> simp [h, he, get, ih _ h2 h3]
      | Node l o r => by_cases he : p % 2 == 0 <;> simp [h, he, get, ih _ h2 h3]

private theorem gso_aux {A : Type} (v : A) (q : Nat) :
    ∀ (p : Nat) (m : tree A), p ≠ q → get p (set q v m) = get p m := by
  induction q using Nat.strongRecOn with
  | _ q ih =>
    intro p m h
    rw [set.eq_def]
    by_cases hq0 : q = 0
    · subst hq0; simp
    · by_cases hq1 : q ≤ 1
      · -- `q = 1`: only the root is touched, and `p` is not the root
        have hq1' : q = 1 := by extlia
        subst hq1'
        by_cases hp1 : p ≤ 1
        · have hp0 : p = 0 := by extlia
          subst hp0
          cases m <;> simp [get]
        · cases m <;> simp [hp1, get]
      · -- `q ≥ 2`: the root is untouched
        have hqq : q / 2 < q := by extlia
        by_cases hp1 : p ≤ 1
        · cases m <;> by_cases he : q % 2 == 0 <;>
            simp only [beq_iff_eq] at he <;> simp [hq1, hp1, he, get]
        · have hd : ∀ (t : tree A), p % 2 = q % 2 →
              get (p / 2) (set (q / 2) v t) = get (p / 2) t :=
            fun t hpar => ih (q / 2) hqq (p / 2) t (by extlia)
          cases m with
          | Leaf =>
            by_cases he : q % 2 == 0 <;> by_cases hf : p % 2 == 0 <;>
              simp only [beq_iff_eq] at he hf <;> simp [hq1, hp1, he, hf, get] <;>
              rw [hd _ (by extlia)] <;> simp [get]
          | Node l o r =>
            by_cases he : q % 2 == 0 <;> by_cases hf : p % 2 == 0 <;>
              simp only [beq_iff_eq] at he hf <;> simp [hq1, hp1, he, hf, get] <;>
              rw [hd _ (by extlia)] <;> simp [get]

theorem gso :
    ∀ {A : Type} (i j : positive) (x : A) (m : tree A),
    i ≠ j → get i (set j x m) = get i m := by
  intro A i j x m h; exact gso_aux x j i m h

theorem gsspec :
    ∀ {A : Type} (i : positive), 0 < i → ∀ (j : positive) (x : A) (m : t A),
    get i (set j x m) = if i = j then some x else get i m := by
  intro A i hi j x m
  by_cases h : i = j
  · subst h; rw [if_pos rfl]; exact gss i hi x m
  · rw [if_neg h]; exact gso i j x m h

theorem gNode :
    ∀ {A : Type} (i : positive) (l : tree A) (x : Option A) (r : tree A),
    get i (.Node l x r) =
      if i = 1 then x else if i % 2 = 0 then get (i / 2) l else get (i / 2) r := by
  intro A i l x r
  by_cases h0 : i = 0
  · subst h0; cases l <;> simp [get]
  · by_cases h1 : i = 1
    · subst h1; simp [get]
    · have : ¬ i ≤ 1 := by extlia
      by_cases he : i % 2 = 0 <;> simp [get, this, h1, he]

private theorem grs_aux {A : Type} : ∀ (p : Nat) (m : tree A),
    get p (remove p m) = none := by
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
      intro m
      cases m with
      | Leaf => simp [remove, get]
      | Node left value right =>
          by_cases hp : p ≤ 1
          · by_cases hz : p = 0 <;> simp [remove, get, hp, hz]
          · have hlt : p / 2 < p := Nat.div_lt_self (by extlia) (by extlia)
            by_cases heven : p % 2 = 0 <;>
              simp [remove, get, hp, heven, ih (p / 2) hlt]

theorem grs :
    ∀ {A : Type} (i : positive) (m : tree A), get i (remove i m) = none := by
  intro A i m; exact grs_aux i m

private theorem gro_aux {A : Type} (q : Nat) : ∀ (p : Nat) (m : tree A),
    p ≠ q → get p (remove q m) = get p m := by
  induction q using Nat.strongRecOn with
  | _ q ih =>
      intro p m hne
      cases m with
      | Leaf => simp [remove, get]
      | Node left value right =>
          by_cases hq : q ≤ 1
          · by_cases hq0 : q = 0
            · subst q; simp [remove]
            · have hq1 : q = 1 := by extlia
              subst q
              by_cases hp : p ≤ 1
              · have hp0 : p = 0 := by extlia
                subst p
                simp [remove, get]
              · simp [remove, get, hp]
          · by_cases hp : p ≤ 1
            · by_cases heven : q % 2 = 0 <;> simp [remove, get, hq, hp, heven]
            · have hlt : q / 2 < q := Nat.div_lt_self (by extlia) (by extlia)
              by_cases hqe : q % 2 = 0 <;> by_cases hpe : p % 2 = 0 <;>
                simp [remove, get, hq, hp, hqe, hpe] <;>
                rw [ih (q / 2) hlt (p / 2) _ (by extlia)]

theorem gro :
    ∀ {A : Type} (i j : positive) (m : tree A),
    i ≠ j → get i (remove j m) = get i m := by
  intro A i j m h; exact gro_aux j i m h

theorem grspec :
    ∀ {A : Type} (i j : elt) (m : t A),
    get i (remove j m) = if i = j then none else get i m := by
  intro A i j m
  by_cases h : i = j
  · subst h; rw [if_pos rfl]; exact grs i m
  · rw [if_neg h]; exact gro i j m h

/-! ## Custom case analysis principles and induction principles -/

/-! We can view trees as being of one of two (non-exclusive)
    cases: either `Empty` for an empty tree, or `Node l o r` for a
    nonempty tree, with `l` and `r` the left and right subtrees
    and `o` an optional value.  The `Empty` constructor and the `Node`
    smart function defined above provide one half of the view: the one
    that lets us construct values of type `tree A`.

    We now define the other half of the view: the one that lets us
    inspect and recurse over values of type `tree A`.  This is achieved
    by defining appropriate principles for case analysis and induction. -/

def not_trivially_empty {A : Type} (l : tree A) (o : Option A) (r : tree A) : Prop :=
  match l, o, r with
  | .Leaf, none, .Leaf => False
  | _, _, _ => True

/-! A case analysis principle -/

section TREE_CASE

variable {A B : Type}
         (empty : B)
         (node : tree A → Option A → tree A → B)

def tree_case (m : tree A) : B :=
  match m with
  | .Leaf => empty
  | .Node l o r => node l o r

theorem unroll_tree_case : ∀ l o r,
    not_trivially_empty l o r →
    tree_case empty node (.Node l o r) = node l o r := by
  intros; rfl

-- Lean: the `unroll_*` equations without their `not_trivially_empty` premise, which hold by `rfl`
-- for the three-constructor trees; for the clients that recurse with `tree_ind`, whose node case
-- has no such premise here (see `tree_ind` below; Rocq: Lattice.v's `combine` proofs).
private theorem tree_case_Node : ∀ l o r,
    tree_case empty node (.Node l o r) = node l o r := by
  intros; rfl

end TREE_CASE

/-! A recursion principle -/

section TREE_REC

variable {A B : Type}
         (empty : B)
         (node : tree A → B → Option A → tree A → B → B)

-- Lean: `tree_rec'` (on `tree'`) is merged into `tree_rec`.

def tree_rec (m : tree A) : B :=
  match m with
  | .Leaf => empty
  | .Node l o r => node l (tree_rec l) o r (tree_rec r)

theorem unroll_tree_rec : ∀ l o r,
    not_trivially_empty l o r →
    tree_rec empty node (.Node l o r) = node l (tree_rec empty node l) o r (tree_rec empty node r) := by
  intros; rfl

-- Lean: `unroll_tree_rec` without its premise (see `tree_case_Node`).
private theorem tree_rec_Node : ∀ l o r,
    tree_rec empty node (.Node l o r) = node l (tree_rec empty node l) o r (tree_rec empty node r) := by
  intros; rfl

end TREE_REC

/-! A double recursion principle -/

section TREE_REC2

-- Lean: the binder names of `nodes`' type are Rocq's (unused in Lean).
set_option linter.unusedVariables false

variable {A B C : Type}
         (base : C)
         (base1 : tree B → C)
         (base2 : tree A → C)
         (nodes : ∀ (l1 : tree A) (o1 : Option A) (r1 : tree A)
                    (l2 : tree B) (o2 : Option B) (r2 : tree B)
                    (lrec : C) (rrec : C), C)

-- Lean: `tree_rec2'` (on `tree'`) is merged into `tree_rec2`.

def tree_rec2 (a : tree A) (b : tree B) : C :=
  match a, b with
  | .Leaf, .Leaf => base
  | .Leaf, _ => base1 b
  | _, .Leaf => base2 a
  | .Node l1 o1 r1, .Node l2 o2 r2 =>
      nodes l1 o1 r1 l2 o2 r2 (tree_rec2 l1 l2) (tree_rec2 r1 r2)

theorem unroll_tree_rec2_NE :
    ∀ l1 o1 r1,
    not_trivially_empty l1 o1 r1 →
    tree_rec2 base base1 base2 nodes (.Node l1 o1 r1) .Leaf = base2 (.Node l1 o1 r1) := by
  intros; simp [tree_rec2]

theorem unroll_tree_rec2_EN :
    ∀ l2 o2 r2,
    not_trivially_empty l2 o2 r2 →
    tree_rec2 base base1 base2 nodes .Leaf (.Node l2 o2 r2) = base1 (.Node l2 o2 r2) := by
  intros; simp [tree_rec2]

theorem unroll_tree_rec2_NN :
    ∀ l1 o1 r1 l2 o2 r2,
    not_trivially_empty l1 o1 r1 → not_trivially_empty l2 o2 r2 →
    tree_rec2 base base1 base2 nodes (.Node l1 o1 r1) (.Node l2 o2 r2) =
    nodes l1 o1 r1 l2 o2 r2 (tree_rec2 base base1 base2 nodes l1 l2)
      (tree_rec2 base base1 base2 nodes r1 r2) := by
  intros; simp [tree_rec2]

-- Lean: the `unroll_tree_rec2_*` equations without their premises (see `tree_case_Node`).
private theorem tree_rec2_Node_Leaf : ∀ l1 o1 r1,
    tree_rec2 base base1 base2 nodes (.Node l1 o1 r1) .Leaf = base2 (.Node l1 o1 r1) := by
  intros; rfl

private theorem tree_rec2_Leaf_Node : ∀ l2 o2 r2,
    tree_rec2 base base1 base2 nodes .Leaf (.Node l2 o2 r2) = base1 (.Node l2 o2 r2) := by
  intros; rfl

private theorem tree_rec2_Node_Node : ∀ l1 o1 r1 l2 o2 r2,
    tree_rec2 base base1 base2 nodes (.Node l1 o1 r1) (.Node l2 o2 r2) =
    nodes l1 o1 r1 l2 o2 r2 (tree_rec2 base base1 base2 nodes l1 l2)
      (tree_rec2 base base1 base2 nodes r1 r2) := by
  intros; rfl

end TREE_REC2

/-! An induction principle -/

section TREE_IND

-- Lean: the node case has no `not_trivially_empty l o r` premise: the three-constructor trees
-- have trivially empty nodes (`Node Leaf none Leaf`), so Rocq's principle is not derivable
-- (EXCEPTIONS.md).
variable {A : Type} (P : tree A → Sort _)
         (empty : P .Leaf)
         (node : ∀ l, P l → ∀ o r, P r → P (.Node l o r))

-- Lean: `tree_ind'` (on `tree'`) is merged into `tree_ind`.

def tree_ind (m : tree A) : P m :=
  match m with
  | .Leaf => empty
  | .Node l o r => node l (tree_ind l) o r (tree_ind r)

end TREE_IND

/-! ## Extensionality property -/

-- Lean: `tree'_not_empty`, `extensionality_empty` and `extensionality` do not hold for the
-- three-constructor trees (`Node Leaf none Leaf` and `Leaf` have the same bindings), see
-- EXCEPTIONS.md. Their consequences below are proved directly.

/-! Some consequences of extensionality -/

theorem gsident :
    ∀ {A : Type} (i : positive) (m : t A) (v : A),
    get i m = some v → set i v m = m := by
  intro A i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro m v h
    rw [set.eq_def]
    cases m with
    | Leaf => simp [get] at h
    | Node l o r =>
      by_cases h1 : i ≤ 1
      · by_cases h0 : i = 0
        · subst h0; simp
        · have : i = 1 := by extlia
          subst this
          simp [get] at h; simp [h]
      · have hlt : i / 2 < i := by extlia
        by_cases he : i % 2 = 0
        · have hg : get (i / 2) l = some v := by simpa [get, h1, he] using h
          simp [h1, he, ih _ hlt l v hg]
        · have hg : get (i / 2) r = some v := by simpa [get, h1, he] using h
          simp [h1, he, ih _ hlt r v hg]

theorem set2 :
    ∀ {A : Type} (i : elt) (m : t A) (v1 v2 : A),
    set i v2 (set i v1 m) = set i v2 m := by
  intro A i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro m v1 v2
    by_cases h1 : i ≤ 1
    · by_cases h0 : i = 0
      · subst h0
        have h0 : ∀ (v : A) (m' : t A), set 0 v m' = m' := fun v m' => by rw [set.eq_def]; simp
        rw [h0, h0, h0]
      · have : i = 1 := by extlia
        subst this
        cases m <;> simp [set]
    · have hlt : i / 2 < i := by extlia
      rw [set.eq_def i v1, set.eq_def i v2, set.eq_def i v2]
      by_cases he : i % 2 = 0
      · cases m <;> simp [h1, he, ih _ hlt]
      · cases m <;> simp [h1, he, ih _ hlt]

/-! ## Boolean equality -/

section BOOLEAN_EQUALITY

variable {A : Type}
variable (beqA : A → A → Bool)

-- Lean: `beq'` (on `tree'`) is merged into `beq`; `is_empty` decides that a tree has no binding
-- (a three-constructor tree can be empty without being `Leaf`).
private def is_empty : tree A → Bool
  | .Leaf => true
  | .Node l o r => o.isNone && is_empty l && is_empty r

def beq (m1 m2 : t A) : Bool :=
  match m1, m2 with
  | .Leaf, _ => is_empty m2
  | _, .Leaf => is_empty m1
  | .Node l1 o1 r1, .Node l2 o2 r2 =>
      (match o1, o2 with
       | none, none => true
       | some a1, some a2 => beqA a1 a2
       | _, _ => false) && beq l1 l2 && beq r1 r2

private def beq_optA (o1 o2 : Option A) : Bool :=
  match o1, o2 with
  | none, none => true
  | some a1, some a2 => beqA a1 a2
  | _, _ => false

/-- Lean: an empty tree is a tree with no binding. -/
private theorem is_empty_correct (m : tree A) : is_empty m = true ↔ ∀ x, get x m = none := by
  induction m with
  | Leaf => simp [is_empty, get]
  | Node l o r ihl ihr =>
    simp only [is_empty, Bool.and_eq_true, Option.isNone_iff_eq_none, ihl, ihr]
    constructor
    · rintro ⟨⟨ho, hl⟩, hr⟩ x
      rw [gNode]; split
      · exact ho
      · split
        · exact hl _
        · exact hr _
    · intro h
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have := h 1; rwa [gNode, if_pos rfl] at this
      · intro x
        by_cases hx : x = 0
        · subst hx; cases l <;> simp [get]
        · have := h (2 * x); rwa [gNode, if_neg (by extlia), if_pos (by extlia),
            show 2 * x / 2 = x by extlia] at this
      · intro x
        by_cases hx : x = 0
        · subst hx; cases r <;> simp [get]
        · have := h (2 * x + 1); rwa [gNode, if_neg (by extlia), if_neg (by extlia),
            show (2 * x + 1) / 2 = x by extlia] at this

/-- Lean: a property of all keys of a node splits into the root, the even and the odd keys. -/
private theorem forall_node {A B : Type} (Q : Option A → Option B → Prop) (hQ : Q none none)
    (l1 : tree A) (o1 : Option A) (r1 : tree A) (l2 : tree B) (o2 : Option B) (r2 : tree B) :
    (∀ x, Q (get x (.Node l1 o1 r1)) (get x (.Node l2 o2 r2))) ↔
    (Q o1 o2 ∧ (∀ x, Q (get x l1) (get x l2)) ∧ (∀ x, Q (get x r1) (get x r2))) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := h 1; simpa [gNode] using this
    · intro x
      by_cases hx : x = 0
      · subst hx; cases l1 <;> cases l2 <;> simpa [get] using hQ
      · have := h (2 * x); rwa [gNode, gNode, if_neg (by extlia), if_pos (by extlia),
          if_neg (by extlia), if_pos (by extlia), show 2 * x / 2 = x by extlia] at this
    · intro x
      by_cases hx : x = 0
      · subst hx; cases r1 <;> cases r2 <;> simpa [get] using hQ
      · have := h (2 * x + 1); rwa [gNode, gNode, if_neg (by extlia), if_neg (by extlia),
          if_neg (by extlia), if_neg (by extlia), show (2 * x + 1) / 2 = x by extlia] at this
  · rintro ⟨ho, hl, hr⟩ x
    rw [gNode, gNode]
    by_cases h1 : x = 1
    · simp [h1, ho]
    · by_cases he : x % 2 = 0 <;> simp [h1, he, hl, hr]

theorem beq_correct_bool :
    ∀ m1 m2,
    beq beqA m1 m2 = true ↔ (∀ x, beq_optA beqA (get x m1) (get x m2) = true) := by
  have hnone : beq_optA beqA (none : Option A) none = true := rfl
  have hE : ∀ m : tree A, is_empty m = true ↔ ∀ x, beq_optA beqA (get x .Leaf) (get x m) = true := by
    intro m; rw [is_empty_correct]
    refine forall_congr' fun x => ?_
    cases get x m <;> simp [get, beq_optA]
  have hE' : ∀ m : tree A, is_empty m = true ↔ ∀ x, beq_optA beqA (get x m) (get x .Leaf) = true := by
    intro m; rw [is_empty_correct]
    refine forall_congr' fun x => ?_
    cases get x m <;> simp [get, beq_optA]
  intro m1
  induction m1 with
  | Leaf => intro m2; cases m2 <;> simp only [beq] <;> exact hE _
  | Node l1 o1 r1 ihl ihr =>
    intro m2
    cases m2 with
    | Leaf => simp only [beq]; exact hE' _
    | Node l2 o2 r2 =>
      rw [forall_node (fun a b => beq_optA beqA a b = true) hnone]
      simp only [beq, Bool.and_eq_true, ihl, ihr]
      have : (match o1, o2 with
          | none, none => true
          | some a1, some a2 => beqA a1 a2
          | _, _ => false) = beq_optA beqA o1 o2 := rfl
      rw [this]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem beq_correct :
    ∀ m1 m2,
    beq beqA m1 m2 = true ↔
    (∀ (x : elt),
     match get x m1, get x m2 with
     | none, none => True
     | some y1, some y2 => beqA y1 y2 = true
     | _, _ => False) := by
  intro m1 m2
  rw [beq_correct_bool]
  refine forall_congr' fun x => ?_
  cases get x m1 <;> cases get x m2 <;> simp [beq_optA]

end BOOLEAN_EQUALITY

/-! ## Collective operations -/

/-- Lean: Rocq's recursion on the bits of `i` (`xH`, `xI i'`, `xO i'`): `1`, `2 * i' + 1`, `2 * i'`;
the non-key `0` behaves as `xH`. -/
def prev_append (i j : positive) : positive :=
  if i ≤ 1 then j
  else if i % 2 = 0 then prev_append (i / 2) (2 * j)
  else prev_append (i / 2) (2 * j + 1)
termination_by i
decreasing_by all_goals extlia

def prev (i : positive) : positive :=
  prev_append i 1

theorem prev_append_prev (i j : positive) :
    0 < i → 0 < j → prev (prev_append i j) = prev_append j i := by
  induction i using Nat.strongRecOn generalizing j with
  | _ i ih =>
    intro hi hj
    unfold prev
    by_cases h1 : i ≤ 1
    · have : i = 1 := by extlia
      subst this
      rw [prev_append.eq_def 1 j]; simp
    · have hlt : i / 2 < i := by extlia
      have hpos : 0 < i / 2 := by extlia
      rw [prev_append.eq_def i j, if_neg h1]
      by_cases he : i % 2 = 0
      · rw [if_pos he]
        have := ih (i / 2) hlt (2 * j) hpos (by extlia)
        unfold prev at this; rw [this]
        rw [prev_append.eq_def (2 * j), if_neg (by extlia), if_pos (by extlia),
          show 2 * j / 2 = j by extlia, show 2 * (i / 2) = i by extlia]
      · rw [if_neg he]
        have := ih (i / 2) hlt (2 * j + 1) hpos (by extlia)
        unfold prev at this; rw [this]
        rw [prev_append.eq_def (2 * j + 1), if_neg (by extlia), if_neg (by extlia),
          show (2 * j + 1) / 2 = j by extlia, show 2 * (i / 2) + 1 = i by extlia]

theorem prev_involutive (i : positive) (hi : 0 < i) :
    prev (prev i) = i := by
  show prev (prev_append i 1) = i
  rw [prev_append_prev i 1 hi (by decide)]
  rw [prev_append.eq_def]; simp

theorem prev_append_inj (i j j' : positive) :
    prev_append i j = prev_append i j' → j = j' := by
  induction i using Nat.strongRecOn generalizing j j' with
  | _ i ih =>
    intro h
    rw [prev_append.eq_def i j, prev_append.eq_def i j'] at h
    by_cases h1 : i ≤ 1
    · simpa [h1] using h
    · have hlt : i / 2 < i := by extlia
      simp only [h1, if_false] at h
      by_cases he : i % 2 = 0
      · simp only [he, if_true] at h; have := ih _ hlt _ _ h; extlia
      · simp only [he, if_false] at h; have := ih _ hlt _ _ h; extlia

/-- Lean: Rocq's `map'` with the path prefix `i` represented by `(mask, acc)`: the node at depth `k`
reached by the bits `b0..b(k-1)` has `mask = 2^k` and `acc = Σ bᵢ 2^i`, and its key is
`mask + acc` (Rocq's `prev i`). -/
def map' {A B : Type} (f : positive → A → B) (m : tree A) (mask acc : Nat) : tree B :=
  match m with
  | .Leaf => .Leaf
  | .Node l o r =>
      .Node (map' f l (2 * mask) acc) (o.map (f (mask + acc)))
            (map' f r (2 * mask) (acc + mask))

def map {A B : Type} (f : positive → A → B) (m : tree A) : tree B := map' f m 1 0

/-- Lean: `option_map` is Lean's `Option.map`. -/
private theorem option_map_eq {A B : Type} (f : A → B) (o : Option A) :
    option_map f o = o.map f := by cases o <;> rfl

theorem gmap' :
    ∀ {A B : Type} (f : positive → A → B) (i : positive) (mask acc : Nat) (m : tree A),
    get i (map' f m mask acc) = option_map (f (mask * i + acc)) (get i m) := by
  intro A B f key
  simp only [option_map_eq]
  induction key using Nat.strongRecOn with
  | ind key ih =>
      intro mask acc m
      cases m with
      | Leaf => simp [map', get]
      | Node left value right =>
          by_cases hsmall : key ≤ 1
          · by_cases hzero : key = 0
            · subst key
              simp [map', get]
            · have hone : key = 1 := by extlia
              subst key
              simp [map', get]
          · have hlt : key / 2 < key := Nat.div_lt_self (by extlia) (by extlia)
            by_cases heven : key % 2 = 0
            · rw [show get key (map' f (.Node left value right) mask acc) =
                  get (key / 2) (map' f left (2 * mask) acc) by
                    simp [map', get, hsmall, heven]]
              rw [ih (key / 2) hlt]
              rw [show get key (.Node left value right) = get (key / 2) left by
                    simp [get, hsmall, heven]]
              congr 2
              have hkeyeq : key = 2 * (key / 2) := by extlia
              conv => rhs; rw [hkeyeq]
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            · rw [show get key (map' f (.Node left value right) mask acc) =
                  get (key / 2) (map' f right (2 * mask) (acc + mask)) by
                    simp [map', get, hsmall, heven]]
              rw [ih (key / 2) hlt]
              rw [show get key (.Node left value right) = get (key / 2) right by
                    simp [get, hsmall, heven]]
              congr 2
              have hkeyeq : key = 2 * (key / 2) + 1 := by extlia
              calc
                2 * mask * (key / 2) + (acc + mask) =
                    mask * (2 * (key / 2) + 1) + acc := by
                      simp only [Nat.mul_add, Nat.mul_one]
                      ac_rfl
                _ = mask * key + acc := by
                      congr 2
                      exact hkeyeq.symm

theorem gmap :
    ∀ {A B : Type} (f : positive → A → B) (i : positive) (m : t A),
    get i (map f m) = option_map (f i) (get i m) := by
  intro A B f i m
  simpa [map] using gmap' f i 1 0 m

-- Lean: `map1'` (on `tree'`) is merged into `map1`.

def map1 {A B : Type} (f : A → B) : t A → t B
  | .Leaf => .Leaf
  | .Node l o r => .Node (map1 f l) (o.map f) (map1 f r)

theorem gmap1 :
    ∀ {A B : Type} (f : A → B) (i : elt) (m : t A),
    get i (map1 f m) = option_map f (get i m) := by
  intro A B f i m
  rw [option_map_eq]
  induction m generalizing i with
  | Leaf => simp [map1, get]
  | Node l o r ihl ihr =>
    simp only [map1]
    rw [gNode, gNode]
    split
    · rfl
    · split
      · exact ihl _
      · exact ihr _

def map_filter1_nonopt {A B : Type} (f : A → Option B) (m : tree A) : tree B :=
  tree_rec
    .Leaf
    (fun _ lrec o _ rrec => .Node lrec (match o with | none => none | some a => f a) rrec)
    m

-- Rocq: Local Transparent Node.

/-- Lean: Rocq computes `map_filter1` by partial evaluation of `map_filter1_nonopt`; here it is
the same function. -/
def map_filter1 {A B : Type} (f : A → Option B) (m : tree A) : tree B :=
  map_filter1_nonopt f m

theorem gmap_filter1 :
    ∀ {A B : Type} (f : A → Option B) (m : tree A) (i : positive),
    get i (map_filter1 f m) = match get i m with | none => none | some a => f a := by
  intro A B f m
  induction m with
  | Leaf => intro i; simp [map_filter1, map_filter1_nonopt, tree_rec, get]
  | Node l o r ihl ihr =>
    intro i
    simp only [map_filter1, map_filter1_nonopt, tree_rec] at ihl ihr ⊢
    rw [gNode, gNode]
    split
    · rfl
    · split
      · exact ihl _
      · exact ihr _

def filter1 {A : Type} (pred : A → Bool) (m : t A) : t A :=
  map_filter1 (fun a => if pred a then some a else none) m

theorem gfilter1 :
    ∀ {A : Type} (pred : A → Bool) (i : elt) (m : t A),
    get i (filter1 pred m) =
    match get i m with | none => none | some x => if pred x then some x else none := by
  intros; apply gmap_filter1

section COMBINE

variable {A B C : Type}
variable (f : Option A → Option B → Option C)
variable (f_none_none : f none none = none)

-- Lean: Rocq's `Let`s, which the statements of `gcombine_l`/`gcombine_r` use (CONVENTIONS P9).
local notation "combine_l" => map_filter1 (fun a => f (some a) none)
local notation "combine_r" => map_filter1 (fun b => f none (some b))

private def combine_nonopt (m1 : tree A) (m2 : tree B) : tree C :=
  tree_rec2
    .Leaf
    combine_r
    combine_l
    (fun _ o1 _ _ o2 _ lrec rrec =>
      .Node lrec
            (match o1, o2 with | none, none => none | _, _ => f o1 o2)
            rrec)
    m1 m2

/-- Lean: Rocq computes `combine` by partial evaluation of `combine_nonopt`. -/
def combine (m1 : t A) (m2 : t B) : t C := combine_nonopt f m1 m2

include f_none_none in
theorem gcombine_l : ∀ m i, get i (combine_l m) = f (get i m) none := by
  intro m i; rw [gmap_filter1]; cases get i m <;> simp [f_none_none]

include f_none_none in
theorem gcombine_r : ∀ m i, get i (combine_r m) = f none (get i m) := by
  intro m i; rw [gmap_filter1]; cases get i m <;> simp [f_none_none]

include f_none_none in
theorem gcombine :
    ∀ (m1 : t A) (m2 : t B) (i : positive),
    get i (combine f m1 m2) = f (get i m1) (get i m2) := by
  intro m1
  simp only [combine]
  induction m1 with
  | Leaf =>
    intro m2 i
    cases m2 with
    | Leaf => simp [combine_nonopt, tree_rec2, get, f_none_none]
    | Node l o r =>
      simp only [combine_nonopt, tree_rec2]
      rw [gcombine_r f f_none_none]; simp [get]
  | Node l1 o1 r1 ihl ihr =>
    intro m2 i
    cases m2 with
    | Leaf =>
      simp only [combine_nonopt, tree_rec2]
      rw [gcombine_l f f_none_none]; simp [get]
    | Node l2 o2 r2 =>
      simp only [combine_nonopt, tree_rec2] at ihl ihr ⊢
      rw [gNode, gNode, gNode]
      split
      · cases o1 <;> cases o2 <;> simp [f_none_none]
      · split
        · exact ihl _ _
        · exact ihr _ _

end COMBINE

theorem combine_commut :
    ∀ {A B : Type} (f g : Option A → Option A → Option B),
    f none none = none → g none none = none →
    (∀ (i j : Option A), f i j = g j i) →
    ∀ (m1 m2 : t A),
    combine f m1 m2 = combine g m2 m1 := by
  intro A B f g _ _ hfg m1
  induction m1 with
  | Leaf =>
    intro m2
    cases m2 with
    | Leaf => rfl
    | Node l o r =>
      simp only [combine, combine_nonopt, tree_rec2, hfg]
  | Node l1 o1 r1 ihl ihr =>
    intro m2
    cases m2 with
    | Leaf => simp only [combine, combine_nonopt, tree_rec2, hfg]
    | Node l2 o2 r2 =>
      have hl := ihl l2
      have hr := ihr r2
      simp only [combine, combine_nonopt, tree_rec2] at hl hr ⊢
      rw [hl, hr]
      cases o1 <;> cases o2 <;> simp [hfg]

/-! ## List of all bindings -/

/-- Lean: Rocq's accumulator traversal `xelements'`, with the path prefix represented by
`(mask, acc)` as in `map'`: the key of a node is `mask + acc` (Rocq's `prev i`). -/
def xelements' {A : Type} (m : tree A) (mask acc : Nat) (k : List (positive × A)) :
    List (positive × A) :=
  match m with
  | .Leaf => k
  | .Node l o r =>
      let tail := xelements' r (2 * mask) (acc + mask) k
      let mid := match o with | none => tail | some x => (mask + acc, x) :: tail
      xelements' l (2 * mask) acc mid

/-- CompCert's `PTree.elements`. -/
@[inline] def elements {A : Type} (m : t A) : List (positive × A) := xelements' m 1 0 []

def xelements {A : Type} (m : t A) (mask acc : Nat) : List (positive × A) :=
  xelements' m mask acc []

theorem xelements'_append :
    ∀ {A : Type} (m : tree A) mask acc k1 k2,
    xelements' m mask acc (k1 ++ k2) = xelements' m mask acc k1 ++ k2 := by
  intro A m
  induction m with
  | Leaf => intros; rfl
  | Node l o r ihl ihr =>
    intro mask acc k1 k2
    cases o with
    | none => simp only [xelements']; rw [ihr, ihl]
    | some x => simp only [xelements']; rw [ihr, ← List.cons_append, ihl]

private theorem xelements'_nil_append {A : Type} (m : tree A) mask acc k :
    xelements' m mask acc k = xelements' m mask acc [] ++ k := by
  simpa using xelements'_append m mask acc [] k

theorem xelements_Node :
    ∀ {A : Type} (l : tree A) (o : Option A) (r : tree A) mask acc,
    xelements (.Node l o r) mask acc =
       xelements l (2 * mask) acc
    ++ ((match o with | none => [] | some v => [(mask + acc, v)])
    ++ xelements r (2 * mask) (acc + mask)) := by
  intro A l o r mask acc
  simp only [xelements, xelements']
  cases o with
  | none => rw [xelements'_nil_append l]; simp
  | some v => rw [xelements'_nil_append l]; simp

/-- Lean: only positive keys are bound. -/
private theorem get_pos' {A : Type} {j : positive} {m : tree A} {v : A} (h : get j m = some v) :
    0 < j := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; cases m <;> simp [get] at h
  · exact h0

private theorem mem_xelements_iff {A : Type} (m : tree A) (k : positive) (v : A) :
    ∀ (mask acc : Nat),
    (k, v) ∈ xelements m mask acc ↔ ∃ j, k = mask * j + acc ∧ get j m = some v := by
  induction m with
  | Leaf => intros; simp [xelements, xelements', get]
  | Node l o r ihl ihr =>
    intro mask acc
    rw [xelements_Node, List.mem_append, List.mem_append, ihl, ihr]
    constructor
    · intro h
      rcases h with ⟨j, hk, hj⟩ | h | ⟨j, hk, hj⟩
      · have hj0 : 0 < j := get_pos' hj
        refine ⟨2 * j, ?_, ?_⟩
        · rw [hk]; ac_rfl
        · rw [gNode, if_neg (by extlia), if_pos (by extlia), show 2 * j / 2 = j by extlia]
          exact hj
      · cases o with
        | none => simp at h
        | some x =>
          simp at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨1, by simp, by simp [get]⟩
      · have hj0 : 0 < j := get_pos' hj
        refine ⟨2 * j + 1, ?_, ?_⟩
        · rw [hk]; simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
        · rw [gNode, if_neg (by extlia), if_neg (by extlia),
            show (2 * j + 1) / 2 = j by extlia]
          exact hj
    · rintro ⟨j, hk, hj⟩
      subst hk
      have hj0 : 0 < j := get_pos' hj
      rw [gNode] at hj
      by_cases h1 : j = 1
      · subst h1; simp at hj; subst hj; right; left; simp
      · by_cases he : j % 2 = 0
        · rw [if_neg h1, if_pos he] at hj
          left
          refine ⟨j / 2, ?_, hj⟩
          have hj2 : j = 2 * (j / 2) := by extlia
          conv => lhs; rw [hj2]
          ac_rfl
        · rw [if_neg h1, if_neg he] at hj
          right; right
          refine ⟨j / 2, ?_, hj⟩
          have hj2 : j = 2 * (j / 2) + 1 := by extlia
          conv => lhs; rw [hj2]
          simp only [Nat.mul_add, Nat.mul_one]; ac_rfl

theorem xelements_correct :
    ∀ {A : Type} (m : tree A) i mask acc v,
    get i m = some v → (mask * i + acc, v) ∈ xelements m mask acc := by
  intro A m i mask acc v h
  exact (mem_xelements_iff m _ v mask acc).mpr ⟨i, rfl, h⟩

theorem elements_correct :
    ∀ {A : Type} (m : t A) (i : positive) (v : A),
    get i m = some v → (i, v) ∈ elements m := by
  intro A m i v h
  have := xelements_correct m i 1 0 v h
  simpa [xelements, elements] using this

theorem in_xelements :
    ∀ {A : Type} (m : tree A) (mask : Nat) (acc k : positive) (v : A),
    (k, v) ∈ xelements m mask acc →
    ∃ j, k = mask * j + acc ∧ get j m = some v := by
  intro A m mask acc k v h
  exact (mem_xelements_iff m k v mask acc).mp h

theorem elements_complete :
    ∀ {A : Type} (m : t A) (i : positive) (v : A),
    (i, v) ∈ elements m → get i m = some v := by
  intro A m i v h
  obtain ⟨j, hj, hg⟩ := in_xelements m 1 0 i v (by simpa [xelements, elements] using h)
  simp at hj; subst hj; exact hg

def xkeys {A : Type} (m : t A) (mask acc : Nat) := (xelements m mask acc).map Prod.fst

theorem xkeys_Node :
    ∀ {A : Type} (m1 : t A) o (m2 : t A) mask acc,
    xkeys (.Node m1 o m2) mask acc =
       xkeys m1 (2 * mask) acc
    ++ ((match o with | none => [] | some _ => [mask + acc])
    ++ xkeys m2 (2 * mask) (acc + mask)) := by
  intros A m1 o m2 mask acc
  simp only [xkeys]; rw [xelements_Node, List.map_append, List.map_append]
  cases o <;> rfl

theorem in_xkeys :
    ∀ {A : Type} (m : t A) (mask acc k : Nat),
    k ∈ xkeys m mask acc →
    (∃ j, k = mask * j + acc ∧ 0 < j) := by
  intro A m mask acc k h
  simp only [xkeys] at h
  obtain ⟨⟨k', v⟩, hin, rfl⟩ := List.mem_map.mp h
  obtain ⟨j, hj, hg⟩ := in_xelements m mask acc k' v hin
  refine ⟨j, hj, ?_⟩
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; induction m <;> simp [get] at hg
  · exact h0

theorem xelements_keys_norepet :
    ∀ {A : Type} (m : t A) (mask acc : Nat), 0 < mask → acc < mask →
    list_norepet (xkeys m mask acc) := by
  intro A m
  induction m with
  | Leaf => intros; exact list_norepet_nil
  | Node l o r ihl ihr =>
    intro mask acc hm ha
    rw [xkeys_Node]
    have NOTIN1 : ¬ (mask + acc) ∈ xkeys l (2 * mask) acc := by
      intro h; obtain ⟨j, hj, hj0⟩ := in_xkeys l _ _ _ h
      have : 2 * mask * j ≥ 2 * mask * 1 := Nat.mul_le_mul_left _ hj0
      omega
    have NOTIN2 : ¬ (mask + acc) ∈ xkeys r (2 * mask) (acc + mask) := by
      intro h; obtain ⟨j, hj, hj0⟩ := in_xkeys r _ _ _ h
      have : 2 * mask * j ≥ 2 * mask * 1 := Nat.mul_le_mul_left _ hj0
      omega
    have DISJ : list_disjoint (xkeys l (2 * mask) acc) (xkeys r (2 * mask) (acc + mask)) := by
      intro x y hx hy hxy
      subst hxy
      obtain ⟨j1, h1, _⟩ := in_xkeys l _ _ _ hx
      obtain ⟨j2, h2, _⟩ := in_xkeys r _ _ _ hy
      -- `2 * mask * j1 + acc = 2 * mask * j2 + acc + mask` is impossible
      rcases Nat.lt_or_ge j2 j1 with hlt | hge
      · have : 2 * mask * j1 ≥ 2 * mask * (j2 + 1) := Nat.mul_le_mul_left _ hlt
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      · have : 2 * mask * j2 ≥ 2 * mask * j1 := Nat.mul_le_mul_left _ hge
        omega
    apply list_norepet_append
    · exact ihl _ _ (by extlia) (by extlia)
    · apply list_norepet_append
      · cases o with
        | none => exact list_norepet_nil
        | some _ => exact list_norepet_cons _ _ (by simp) list_norepet_nil
      · exact ihr _ _ (by extlia) (by extlia)
      · cases o with
        | none => intro x y hx; simp at hx
        | some _ =>
          intro x y hx hy hxy; simp at hx; subst hx hxy; exact NOTIN2 hy
    · intro x y hx hy hxy
      subst hxy
      rcases List.mem_append.mp hy with hy | hy
      · cases o with
        | none => simp at hy
        | some _ => simp at hy; subst hy; exact NOTIN1 hx
      · exact DISJ x x hx hy rfl

theorem elements_keys_norepet :
    ∀ {A : Type} (m : t A),
    list_norepet ((elements m).map (@Prod.fst elt A)) := by
  intro A m
  exact xelements_keys_norepet m 1 0 (by decide) (by decide)

theorem xelements_empty :
    ∀ {A : Type} (m : t A) mask acc, (∀ i, get i m = none) → xelements m mask acc = [] := by
  intro A m mask acc h
  match hx : xelements m mask acc with
  | [] => rfl
  | (k, v) :: _ =>
    have hin : (k, v) ∈ xelements m mask acc := by rw [hx]; exact List.mem_cons_self
    obtain ⟨j, _, hg⟩ := in_xelements m mask acc k v hin
    rw [h j] at hg; cases hg

private theorem option_rel_none_l {A B : Type} {R : A → B → Prop} {o : Option B}
    (h : option_rel R none o) : o = none := by cases h; rfl
private theorem option_rel_none_r {A B : Type} {R : A → B → Prop} {o : Option A}
    (h : option_rel R o none) : o = none := by cases h; rfl

theorem elements_canonical_order' :
    ∀ {A B : Type} (R : A → B → Prop) (m : t A) (n : t B),
    (∀ i, option_rel R (get i m) (get i n)) →
    list_forall2
      (fun i_x i_y => i_x.1 = i_y.1 ∧ R i_x.2 i_y.2)
      (elements m) (elements n) := by
  intro A B R m n
  show _ → list_forall2 _ (xelements m 1 0) (xelements n 1 0)
  generalize (1 : Nat) = mask
  generalize (0 : Nat) = acc
  induction m generalizing n mask acc with
  | Leaf =>
    intro REL
    rw [xelements_empty .Leaf mask acc (fun _ => rfl),
      xelements_empty n mask acc (fun i => option_rel_none_l (REL i))]
    exact list_forall2_nil
  | Node l o r ihl ihr =>
    intro REL
    cases n with
    | Leaf =>
      rw [xelements_empty .Leaf mask acc (fun _ => rfl),
        xelements_empty (.Node l o r) mask acc (fun i => option_rel_none_r (REL i))]
      exact list_forall2_nil
    | Node l2 o2 r2 =>
      have hREL := (forall_node (fun a b => option_rel R a b) option_rel_none l o r l2 o2 r2).mp REL
      rw [xelements_Node, xelements_Node]
      refine list_forall2_app _ _ _ _ _ (ihl l2 _ _ hREL.2.1) ?_
      refine list_forall2_app _ _ _ _ _ ?_ (ihr r2 _ _ hREL.2.2)
      cases hREL.1 with
      | option_rel_none => exact list_forall2_nil
      | option_rel_some x y hxy => exact list_forall2_cons _ _ _ _ ⟨rfl, hxy⟩ list_forall2_nil

theorem elements_canonical_order :
    ∀ {A B : Type} (R : A → B → Prop) (m : t A) (n : t B),
    (∀ i x, get i m = some x → ∃ y, get i n = some y ∧ R x y) →
    (∀ i y, get i n = some y → ∃ x, get i m = some x ∧ R x y) →
    list_forall2
      (fun i_x i_y => i_x.1 = i_y.1 ∧ R i_x.2 i_y.2)
      (elements m) (elements n) := by
  intro A B R m n H H0
  apply elements_canonical_order'
  intro i
  cases GM : get i m with
  | some x =>
    obtain ⟨y, P, Q⟩ := H i x GM
    rw [P]; exact option_rel_some _ _ Q
  | none =>
    cases GN : get i n with
    | some y =>
      obtain ⟨x, P, _⟩ := H0 i y GN
      rw [GM] at P; cases P
    | none => exact option_rel_none

theorem elements_extensional :
    ∀ {A : Type} (m n : t A),
    (∀ i, get i m = get i n) →
    elements m = elements n := by
  intro A m n h
  have := elements_canonical_order' (fun a b => a = b) m n (fun i => by
    rw [h i]; cases get i n
    · exact option_rel_none
    · exact option_rel_some _ _ rfl)
  generalize elements m = l1 at this
  generalize elements n = l2 at this
  induction this with
  | list_forall2_nil => rfl
  | list_forall2_cons a1 al b1 bl hab _ ih =>
    obtain ⟨h1, h2⟩ := hab
    rw [ih, Prod.ext h1 h2]

theorem xelements_remove :
    ∀ {A : Type} v (m : t A) i mask acc,
    get i m = some v →
    ∃ l1 l2,
    xelements m mask acc = l1 ++ (mask * i + acc, v) :: l2
    ∧ xelements (remove i m) mask acc = l1 ++ l2 := by
  intro A v m
  induction m with
  | Leaf => intro i mask acc h; simp [get] at h
  | Node l o r ihl ihr =>
    intro i mask acc h
    have hi : 0 < i := get_pos' h
    rw [gNode] at h
    let mid := match o with | none => [] | some x => [(mask + acc, x)]
    by_cases h1 : i = 1
    · subst h1
      simp at h; subst h
      have R : remove 1 (.Node l (some v) r) = .Node l none r := by simp [remove]
      refine ⟨xelements l (2 * mask) acc, xelements r (2 * mask) (acc + mask), ?_, ?_⟩
      · rw [xelements_Node]; simp
      · rw [R, xelements_Node]; simp
    · have hr2 : ¬ i ≤ 1 := by extlia
      by_cases he : i % 2 = 0
      · rw [if_neg h1, if_pos he] at h
        obtain ⟨l1, l2, E, E'⟩ := ihl (i / 2) (2 * mask) acc h
        have K : 2 * mask * (i / 2) + acc = mask * i + acc := by
          have hi2 : i = 2 * (i / 2) := by extlia
          conv => rhs; rw [hi2]
          ac_rfl
        have R : remove i (.Node l o r) = .Node (remove (i / 2) l) o r := by
          simp [remove, hr2, he]
        refine ⟨l1, l2 ++ (mid ++ xelements r (2 * mask) (acc + mask)), ?_, ?_⟩
        · rw [xelements_Node, E, K]; simp [mid]
        · rw [R, xelements_Node, E']; simp [mid]
      · rw [if_neg h1, if_neg he] at h
        obtain ⟨l1, l2, E, E'⟩ := ihr (i / 2) (2 * mask) (acc + mask) h
        have K : 2 * mask * (i / 2) + (acc + mask) = mask * i + acc := by
          have hi2 : i = 2 * (i / 2) + 1 := by extlia
          conv => rhs; rw [hi2]
          simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
        have R : remove i (.Node l o r) = .Node l o (remove (i / 2) r) := by
          simp [remove, hr2, he]
        refine ⟨xelements l (2 * mask) acc ++ (mid ++ l1), l2, ?_, ?_⟩
        · rw [xelements_Node, E, K]; simp [mid]
        · rw [R, xelements_Node, E']; simp [mid]

theorem elements_remove :
    ∀ {A : Type} i v (m : t A),
    get i m = some v →
    ∃ l1 l2, elements m = l1 ++ (i, v) :: l2 ∧ elements (remove i m) = l1 ++ l2 := by
  intro A i v m h
  obtain ⟨l1, l2, E, E'⟩ := xelements_remove v m i 1 0 h
  exact ⟨l1, l2, by simpa [xelements, elements] using E, by simpa [xelements, elements] using E'⟩

/-! ## Folding over a tree -/

-- Lean: `fold'` and `fold'_xelements'` (a traversal of `tree'`) have no counterpart: `fold` is the
-- port's definition through `elements` (EXCEPTIONS.md).

/-- CompCert's `PTree.fold`, over `elements` in the same order. -/
@[inline] def fold {A B : Type} (f : B → positive → A → B) (m : t A) (v : B) : B :=
  (elements m).foldl (fun acc (k, x) => f acc k x) v

theorem fold_spec :
    ∀ {A B : Type} (f : B → positive → A → B) (v : B) (m : t A),
    fold f m v =
    List.foldl (fun a p => f a p.1 p.2) v (elements m) := by
  intros; rfl

-- Lean: `fold1'` and `fold1'_xelements'` have no counterpart either.

/-- CompCert's `PTree.fold1` (fold ignoring keys). -/
@[inline] def fold1 {A B : Type} (f : B → A → B) (m : t A) (v : B) : B :=
  (elements m).foldl (fun acc (_, x) => f acc x) v

theorem fold1_spec :
    ∀ {A B : Type} (f : B → A → B) (v : B) (m : t A),
    fold1 f m v =
    List.foldl (fun a p => f a p.2) v (elements m) := by
  intros; rfl

-- Rocq: Arguments empty A : simpl never.
-- Rocq: Arguments get {A} p m : simpl never.
-- Rocq: Arguments set {A} p x m : simpl never.
-- Rocq: Arguments remove {A} p m : simpl never.

/-- Lean: `instance : EmptyCollection` (`∅` notation), used by the port's executable code. -/
instance {A : Type} : EmptyCollection (t A) := ⟨empty⟩

/-- Lean: `Module PTree <: TREE` (CONVENTIONS §5): the package of the declarations above. -/
def instTREE : TREE where
  elt := positive
  elt_eq := peq
  elt_ok := fun i => 0 < i
  t := tree
  empty := empty
  get := get
  set := set
  remove := remove
  gempty := gempty
  gss := gss
  gso := gso
  gsspec := fun i hi j x m => gsspec i hi j x m
  grs := grs
  gro := gro
  grspec := grspec
  beq := beq
  beq_correct := beq_correct
  map := map
  gmap := gmap
  map1 := map1
  gmap1 := gmap1
  combine := combine
  gcombine := fun f h m1 m2 i => gcombine f h m1 m2 i
  elements := elements
  elements_correct := elements_correct
  elements_complete := elements_complete
  elements_keys_norepet := elements_keys_norepet
  elements_extensional := elements_extensional
  elements_remove := elements_remove
  fold := fold
  fold_spec := fold_spec
  fold1 := fold1
  fold1_spec := fold1_spec
  get_ok := fun i m x h => by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; cases m <;> simp [get] at h
    · exact h0

end PTree

/-! # An implementation of maps over type `positive` -/

namespace PMap

abbrev elt := positive
abbrev elt_eq := peq

-- Lean: Rocq's `Definition t (A : Type) : Type := (A * PTree.t A)%type`. The port keeps a
-- structure with the fields `default` (Rocq's `fst m`) and `tree` (Rocq's `snd m`) (ADAPTATIONS.md).
structure _root_.CompCert.Maps.PMap (A : Type) where
  default : A
  tree : PTree.t A
  deriving Inhabited

abbrev t := PMap

@[inline] def init {A : Type} (x : A) : t A :=
  ⟨x, PTree.empty⟩

-- Lean: Rocq's `match PTree.get i (snd m) with Some x => x | None => fst m`, written with `getD`.
@[inline] def get {A : Type} (i : positive) (m : t A) : A :=
  (PTree.get i m.tree).getD m.default

@[inline] def set {A : Type} (i : positive) (x : A) (m : t A) : t A :=
  ⟨m.default, PTree.set i x m.tree⟩

theorem gi :
    ∀ {A : Type} (i : positive) (x : A), get i (init x) = x := by
  intros; rfl

theorem gss :
    ∀ {A : Type} (i : positive), 0 < i → ∀ (x : A) (m : t A), get i (set i x m) = x := by
  intro A i hi x m; simp [get, set, PTree.gss i hi]

theorem gso :
    ∀ {A : Type} (i j : positive) (x : A) (m : t A),
    i ≠ j → get i (set j x m) = get i m := by
  intro A i j x m h; simp [get, set, PTree.gso i j x m.tree h]

theorem gsspec :
    ∀ {A : Type} (i : positive), 0 < i → ∀ (j : positive) (x : A) (m : t A),
    get i (set j x m) = if i = j then x else get i m := by
  intro A i hi j x m
  by_cases h : i = j
  · subst h; rw [if_pos rfl]; exact gss i hi x m
  · rw [if_neg h]; exact gso i j x m h

theorem gsident :
    ∀ {A : Type} (i j : positive) (m : t A),
    get j (set i (get i m) m) = get j m := by
  intro A i j m
  by_cases h : j = i
  · subst h
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      have h0 : ∀ (v : A) (t : PTree.t A), PTree.set 0 v t = t := fun v t => by
        rw [PTree.set.eq_def]; simp
      simp [get, set, h0]
    · exact gss j h0 _ m
  · exact gso j i _ m h

@[inline] def map {A B : Type} (f : A → B) (m : t A) : t B :=
  ⟨f m.default, PTree.map1 f m.tree⟩

theorem gmap :
    ∀ {A B : Type} (f : A → B) (i : positive) (m : t A),
    get i (map f m) = f (get i m) := by
  intro A B f i m
  simp only [map, get]; rw [PTree.gmap1]
  cases PTree.get i m.tree <;> rfl

theorem set2 :
    ∀ {A : Type} (i : elt) (x y : A) (m : t A),
    set i y (set i x m) = set i y m := by
  intro A i x y m; simp [set, PTree.set2]

/-- Lean: `Module PMap <: MAP` (CONVENTIONS §5). -/
def instMAP : MAP where
  elt := positive
  elt_eq := peq
  elt_ok := fun i => 0 < i
  t := PMap
  init := init
  get := get
  set := set
  gi := gi
  gss := gss
  gso := gso
  gsspec := fun i hi j x m => gsspec i hi j x m
  gsident := gsident
  map := map
  gmap := gmap

end PMap

/-! # An implementation of maps over any type that injects into type `positive` -/

/-- Lean: Rocq's `Module Type INDEXED_TYPE`; the field `index_pos` is Lean-only
(`positive = Nat`: the index is a genuine `positive`). -/
structure INDEXED_TYPE : Type 1 where
  t : Type
  index : t → positive
  index_inj : ∀ (x y : t), index x = index y → x = y
  eq : ∀ (x y : t), Decidable (x = y)
  index_pos : ∀ (x : t), 0 < index x

namespace IMap

/-! Lean: the functor `Module IMap(X: INDEXED_TYPE)` is a section over `X : INDEXED_TYPE`
(CONVENTIONS §5). -/
section
variable (X : INDEXED_TYPE)

abbrev elt := X.t
abbrev elt_eq := X.eq
abbrev t : Type → Type := PMap.t
@[inline] def init {A : Type} (x : A) : t A := PMap.init x
@[inline] def get {A : Type} (i : X.t) (m : t A) : A := PMap.get (X.index i) m
@[inline] def set {A : Type} (i : X.t) (v : A) (m : t A) : t A := PMap.set (X.index i) v m
@[inline] def map {A B : Type} (f : A → B) (m : t A) : t B := PMap.map f m

theorem gi :
    ∀ {A : Type} (x : A) (i : X.t), get X i (init x) = x := by
  intros; simp only [get, init]; apply PMap.gi

theorem gss :
    ∀ {A : Type} (i : X.t) (x : A) (m : t A), get X i (set X i x m) = x := by
  intros; simp only [get, set]; exact PMap.gss _ (X.index_pos _) _ _

theorem gso :
    ∀ {A : Type} (i j : X.t) (x : A) (m : t A),
    i ≠ j → get X i (set X j x m) = get X i m := by
  intro A i j x m h; simp only [get, set]; apply PMap.gso
  intro e; exact h (X.index_inj _ _ e)

theorem gsspec :
    ∀ {A : Type} (i j : X.t) (x : A) (m : t A),
    get X i (set X j x m) = @ite _ (i = j) (X.eq i j) x (get X i m) := by
  intro A i j x m
  by_cases h : i = j
  · subst h; rw [@if_pos _ (X.eq i i) rfl]; exact gss X i x m
  · rw [@if_neg _ (X.eq i j) h]; exact gso X i j x m h

theorem gmap :
    ∀ {A B : Type} (f : A → B) (i : X.t) (m : t A),
    get X i (map f m) = f (get X i m) := by
  intros; simp only [get, map]; apply PMap.gmap

theorem set2 :
    ∀ {A : Type} (i : elt X) (x y : A) (m : t A),
    set X i y (set X i x m) = set X i y m := by
  intros; simp only [set]; apply PMap.set2

end
end IMap

namespace ZIndexed
abbrev t := Int
def index (z : Int) : positive :=
  if z == 0 then 1
  else if z > 0 then 2 * z.toNat
  else 2 * (-z).toNat + 1
theorem index_inj : ∀ (x y : Int), index x = index y → x = y := by
  intro x y h
  simp only [index, beq_iff_eq] at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> extlia
abbrev eq := zeq
/-- Lean: Rocq's index is a `positive`. -/
private theorem index_pos : ∀ (x : Int), 0 < index x := by
  intro x; simp only [index]; split
  · decide
  · split <;> extlia
/-- Lean: `ZIndexed` as an `INDEXED_TYPE`, the argument of `IMap` and `ITree`. -/
def instINDEXED_TYPE : INDEXED_TYPE := ⟨t, index, index_inj, eq, index_pos⟩
end ZIndexed

/-! Lean: `Module ZMap := IMap(ZIndexed)` (CONVENTIONS §5). The operations are the bodies of `IMap`'s
specialised to `ZIndexed` (they unfold to `PMap`, as the port's proofs expect); the theorems are
`IMap`'s, by definitional unfolding. -/
namespace ZMap
abbrev t := PMap.t
@[inline, reducible] def init {A : Type} (x : A) : t A := PMap.init x
@[inline, reducible] def get {A : Type} (i : ZIndexed.t) (m : t A) : A :=
  PMap.get (ZIndexed.index i) m
@[inline, reducible] def set {A : Type} (i : ZIndexed.t) (v : A) (m : t A) : t A :=
  PMap.set (ZIndexed.index i) v m
@[inline, reducible] def map {A B : Type} (f : A → B) (m : t A) : t B := PMap.map f m
theorem gi : ∀ {A : Type} (x : A) (i : ZIndexed.t), get i (init x) = x :=
  IMap.gi ZIndexed.instINDEXED_TYPE
theorem gss : ∀ {A : Type} (i : ZIndexed.t) (x : A) (m : t A), get i (set i x m) = x :=
  IMap.gss ZIndexed.instINDEXED_TYPE
theorem gso : ∀ {A : Type} (i j : ZIndexed.t) (x : A) (m : t A),
    i ≠ j → get i (set j x m) = get i m :=
  IMap.gso ZIndexed.instINDEXED_TYPE
theorem gsspec : ∀ {A : Type} (i j : ZIndexed.t) (x : A) (m : t A),
    get i (set j x m) = if i = j then x else get i m :=
  IMap.gsspec ZIndexed.instINDEXED_TYPE
theorem gmap : ∀ {A B : Type} (f : A → B) (i : ZIndexed.t) (m : t A),
    get i (map f m) = f (get i m) :=
  IMap.gmap ZIndexed.instINDEXED_TYPE
theorem set2 : ∀ {A : Type} (i : ZIndexed.t) (x y : A) (m : t A),
    set i y (set i x m) = set i y m :=
  IMap.set2 ZIndexed.instINDEXED_TYPE
end ZMap

namespace NIndexed
abbrev t := Nat
/-- Lean: Rocq's `N` is `Nat`; `N0 ↦ xH`, `Npos p ↦ xO p`. -/
def index (n : Nat) : positive :=
  if n = 0 then 1 else 2 * n
theorem index_inj : ∀ (x y : Nat), index x = index y → x = y := by
  intro x y h; simp only [index] at h; split at h <;> split at h <;> extlia
def eq : ∀ (x y : Nat), Decidable (x = y) := Nat.decEq
/-- Lean: Rocq's index is a `positive`. -/
private theorem index_pos : ∀ (x : Nat), 0 < index x := by
  intro x; simp only [index]; split <;> extlia
/-- Lean: `NIndexed` as an `INDEXED_TYPE`. -/
def instINDEXED_TYPE : INDEXED_TYPE := ⟨t, index, index_inj, eq, index_pos⟩
end NIndexed

/-! Lean: `Module NMap := IMap(NIndexed)`. -/
namespace NMap
abbrev t := PMap.t
abbrev get {A : Type} := @IMap.get NIndexed.instINDEXED_TYPE A
abbrev set {A : Type} := @IMap.set NIndexed.instINDEXED_TYPE A
abbrev init {A : Type} := @IMap.init A
end NMap

/-! # An implementation of maps over any type with decidable equality -/

structure EQUALITY_TYPE : Type 1 where
  t : Type
  eq : ∀ (x y : t), Decidable (x = y)

namespace EMap

/-! Lean: the functor `Module EMap(X: EQUALITY_TYPE) <: MAP`. -/
section
variable (X : EQUALITY_TYPE)

abbrev elt := X.t
abbrev elt_eq := X.eq
abbrev t (A : Type) := X.t → A
def init {A : Type} (v : A) : t X A := fun (_ : X.t) => v
def get {A : Type} (x : X.t) (m : t X A) : A := m x
def set {A : Type} (x : X.t) (v : A) (m : t X A) : t X A :=
  fun (y : X.t) => @ite _ (y = x) (X.eq y x) v (m y)
theorem gi :
    ∀ {A : Type} (i : elt X) (x : A), init X x i = x := by
  intros; rfl
theorem gss :
    ∀ {A : Type} (i : elt X) (x : A) (m : t X A), (set X i x m) i = x := by
  intro A i x m; exact @if_pos _ (X.eq i i) rfl _ _ _
theorem gso :
    ∀ {A : Type} (i j : elt X) (x : A) (m : t X A),
    i ≠ j → (set X j x m) i = m i := by
  intro A i j x m h; exact @if_neg _ (X.eq i j) h _ _ _
theorem gsspec :
    ∀ {A : Type} (i j : elt X) (x : A) (m : t X A),
    get X i (set X j x m) = @ite _ (i = j) (elt_eq X i j) x (get X i m) := by
  intros; rfl
theorem gsident :
    ∀ {A : Type} (i j : elt X) (m : t X A), get X j (set X i (get X i m) m) = get X j m := by
  intro A i j m
  simp only [get, set]
  by_cases h : j = i
  · subst h; exact @if_pos _ (X.eq j j) rfl _ _ _
  · exact @if_neg _ (X.eq j i) h _ _ _
def map {A B : Type} (f : A → B) (m : t X A) : t X B :=
  fun (x : X.t) => f (m x)
theorem gmap :
    ∀ {A B : Type} (f : A → B) (i : elt X) (m : t X A),
    get X i (map X f m) = f (get X i m) := by
  intros; rfl

/-- Lean: `Module EMap(X) <: MAP` (CONVENTIONS §5). -/
def instMAP : MAP where
  elt := X.t
  elt_eq := X.eq
  elt_ok := fun _ => True
  t := t X
  init := init X
  get := get X
  set := set X
  gi := gi X
  gss := fun i _ x m => gss X i x m
  gso := gso X
  gsspec := fun i _ j x m => gsspec X i j x m
  gsident := gsident X
  map := map X
  gmap := gmap X

end
end EMap

/-! # A partial implementation of trees over any type that injects into type `positive` -/

namespace ITree

/-! Lean: the functor `Module ITree(X: INDEXED_TYPE)`. -/
section
variable (X : INDEXED_TYPE)

abbrev elt := X.t
abbrev elt_eq := X.eq
abbrev t : Type → Type := PTree.t

def empty {A : Type} : t A := PTree.empty
def get {A : Type} (k : elt X) (m : t A) : Option A := PTree.get (X.index k) m
def set {A : Type} (k : elt X) (v : A) (m : t A) : t A := PTree.set (X.index k) v m
def remove {A : Type} (k : elt X) (m : t A) : t A := PTree.remove (X.index k) m

theorem gempty :
    ∀ {A : Type} (i : elt X), get X i (empty : t A) = none := by
  intros; apply PTree.gempty
theorem gss :
    ∀ {A : Type} (i : elt X) (x : A) (m : t A), get X i (set X i x m) = some x := by
  intros; exact PTree.gss _ (X.index_pos _) _ _
theorem gso :
    ∀ {A : Type} (i j : elt X) (x : A) (m : t A),
    i ≠ j → get X i (set X j x m) = get X i m := by
  intro A i j x m h; apply PTree.gso; intro e; exact h (X.index_inj _ _ e)
theorem gsspec :
    ∀ {A : Type} (i j : elt X) (x : A) (m : t A),
    get X i (set X j x m) = @ite _ (i = j) (elt_eq X i j) (some x) (get X i m) := by
  intro A i j x m
  by_cases h : i = j
  · subst h; simp [gss X i x m]
  · simp [h, gso X i j x m h]
theorem grs :
    ∀ {A : Type} (i : elt X) (m : t A), get X i (remove X i m) = none := by
  intros; apply PTree.grs
theorem gro :
    ∀ {A : Type} (i j : elt X) (m : t A),
    i ≠ j → get X i (remove X j m) = get X i m := by
  intro A i j m h; apply PTree.gro; intro e; exact h (X.index_inj _ _ e)
theorem grspec :
    ∀ {A : Type} (i j : elt X) (m : t A),
    get X i (remove X j m) = @ite _ (i = j) (elt_eq X i j) none (get X i m) := by
  intro A i j m
  by_cases h : i = j
  · subst h; simp [grs X i m]
  · simp [h, gro X i j m h]

def beq : ∀ {A : Type}, (A → A → Bool) → t A → t A → Bool := @PTree.beq
theorem beq_sound :
    ∀ {A : Type} (eqA : A → A → Bool) (t1 t2 : t A),
    beq eqA t1 t2 = true →
    ∀ (x : elt X),
     match get X x t1, get X x t2 with
     | none, none => True
     | some y1, some y2 => eqA y1 y2 = true
     | _, _ => False := by
  intro A eqA t1 t2 h x
  exact (PTree.beq_correct eqA t1 t2).mp h _

def combine : ∀ {A B C : Type}, (Option A → Option B → Option C) → t A → t B → t C :=
  @PTree.combine
theorem gcombine :
    ∀ {A B C : Type} (f : Option A → Option B → Option C),
    f none none = none →
    ∀ (m1 : t A) (m2 : t B) (i : elt X),
    get X i (combine f m1 m2) = f (get X i m1) (get X i m2) := by
  intro A B C f h m1 m2 i; exact PTree.gcombine f h m1 m2 _

end
end ITree

/-! Lean: `Module ZTree := ITree(ZIndexed)`. -/
namespace ZTree
abbrev t := ITree.t
abbrev get {A : Type} (i : ZIndexed.t) (m : t A) : Option A := ITree.get ZIndexed.instINDEXED_TYPE i m
abbrev set {A : Type} (i : ZIndexed.t) (v : A) (m : t A) : t A := ITree.set ZIndexed.instINDEXED_TYPE i v m
-- Lean: the rest of the `ITree` interface that backend/ValueDomain uses. The keys are
-- typed `ZIndexed.t` (= `Int`) so that order and arithmetic instances apply to them.
abbrev elt := ZIndexed.t
abbrev empty {A : Type} : t A := ITree.empty
abbrev remove {A : Type} (i : ZIndexed.t) (m : t A) : t A := ITree.remove ZIndexed.instINDEXED_TYPE i m
abbrev beq {A : Type} := @ITree.beq A
abbrev combine {A B C : Type} := @ITree.combine A B C
theorem gempty : ∀ {A : Type} (i : elt), get i (empty : t A) = none :=
  ITree.gempty ZIndexed.instINDEXED_TYPE
theorem gss : ∀ {A : Type} (i : elt) (x : A) (m : t A), get i (set i x m) = some x :=
  ITree.gss ZIndexed.instINDEXED_TYPE
theorem gso : ∀ {A : Type} (i j : elt) (x : A) (m : t A), i ≠ j → get i (set j x m) = get i m :=
  ITree.gso ZIndexed.instINDEXED_TYPE
theorem grs : ∀ {A : Type} (i : elt) (m : t A), get i (remove i m) = none :=
  ITree.grs ZIndexed.instINDEXED_TYPE
theorem gro : ∀ {A : Type} (i j : elt) (m : t A), i ≠ j → get i (remove j m) = get i m :=
  ITree.gro ZIndexed.instINDEXED_TYPE
theorem beq_sound :
    ∀ {A : Type} (eqA : A → A → Bool) (t1 t2 : t A),
    beq eqA t1 t2 = true →
    ∀ (x : elt),
     match get x t1, get x t2 with
     | none, none => True
     | some y1, some y2 => eqA y1 y2 = true
     | _, _ => False :=
  ITree.beq_sound ZIndexed.instINDEXED_TYPE
theorem gcombine :
    ∀ {A B C : Type} (f : Option A → Option B → Option C),
    f none none = none →
    ∀ (m1 : t A) (m2 : t B) (i : elt),
    get i (combine f m1 m2) = f (get i m1) (get i m2) :=
  ITree.gcombine ZIndexed.instINDEXED_TYPE
end ZTree

/-! # Additional properties over trees -/

-- Rocq: From Coq Require Import Equivalence EquivDec.

namespace Tree_Properties

/-! Lean: the functor `Module Tree_Properties(T: TREE)` is a section over `T : TREE`. -/
section
variable (T : TREE)

/-! Two induction principles over `fold`. -/

section TREE_FOLD_IND

universe u
variable {V A : Type}
variable (f : A → T.elt → V → A)
variable (P : T.t V → A → Sort u)
variable (init : A)
variable (m_final : T.t V)

variable (H_base :
  ∀ m,
  (∀ k, T.get k m = none) →
  P m init)

variable (H_rec :
  ∀ m a k v,
  T.get k m = some v → T.get k m_final = some v →
  P (T.remove k m) a → P m (f a k v))

private def f' (p : T.elt × V) (a : A) := f a p.1 p.2

private def P' (l : List (T.elt × V)) (a : A) : Sort (imax 1 u) :=
  ∀ m, (∀ k v, (k, v) ∈ l ↔ T.get k m = some v) → P m a

include H_base in
private def H_base' :
    P' T P [] init := by
  intro m EQV; apply H_base
  intro k
  cases G : T.get k m with
  | none => rfl
  | some v => exact absurd ((EQV k v).mpr G) (by simp)

include H_rec in
private def H_rec' :
    ∀ k v l a,
    ¬ k ∈ l.map Prod.fst →
    T.get k m_final = some v →
    P' T P l a →
    P' T P ((k, v) :: l) (f a k v) := by
  intro k v l a NOTIN FINAL HR m EQV
  apply H_rec
  · exact (EQV k v).mp (by simp)
  · exact FINAL
  · apply HR
    intro k' v'
    rw [T.grspec]
    by_cases e : k' = k
    · subst e
      rw [@if_pos _ (T.elt_eq k' k') rfl]
      constructor
      · intro h; exact absurd (List.mem_map_of_mem (f := Prod.fst) h) NOTIN
      · intro h; cases h
    · rw [@if_neg _ (T.elt_eq k' k) e]
      rw [← EQV k' v']
      simp [e]

private theorem list_norepet_cons_inv {B : Type} {a : B} {l : List B} (h : list_norepet (a :: l)) :
    ¬ a ∈ l ∧ list_norepet l := by
  cases h with
  | list_norepet_cons _ _ h1 h2 => exact ⟨h1, h2⟩

include H_base H_rec in
/-- Lean: a `def` (Rocq's `P` lives in `Type`, so the result is data). -/
noncomputable def fold_ind_aux :
    ∀ l,
    (∀ k v, (k, v) ∈ l → T.get k m_final = some v) →
    list_norepet (l.map Prod.fst) →
    P' T P l (List.foldr (f' T f) init l)
  | [], _, _ => H_base' T P init H_base
  | (k, v) :: l, FINAL, NOREPET =>
    H_rec' T f P m_final H_rec k v l _ (list_norepet_cons_inv NOREPET).1 (FINAL k v (by simp))
      (fold_ind_aux l (fun k v h => FINAL k v (List.mem_cons_of_mem _ h))
        (list_norepet_cons_inv NOREPET).2)

include H_base H_rec in
/-- Lean: a `def` (Rocq's `P` lives in `Type`, so the result is data). -/
noncomputable def fold_ind :
    P m_final (T.fold f m_final init) := by
  have X := fold_ind_aux (T := T) (f := f) (P := P) (init := init) (m_final := m_final)
    (H_base := H_base) (H_rec := H_rec) (T.elements m_final).reverse
    (fun k v h => T.elements_complete _ _ _ (List.mem_reverse.mp h))
    (by rw [List.map_reverse]; exact list_norepet_rev _ (T.elements_keys_norepet _))
  rw [List.foldr_reverse] at X
  rw [T.fold_spec]
  apply X
  intro k v
  rw [List.mem_reverse]
  exact ⟨T.elements_complete _ _ _, T.elements_correct _ _ _⟩

end TREE_FOLD_IND

section TREE_FOLD_REC

variable {V A : Type}
variable (f : A → T.elt → V → A)
variable (P : T.t V → A → Prop)
variable (init : A)
variable (m_final : T.t V)

variable (P_compat :
  ∀ m m' a,
  (∀ x, T.get x m = T.get x m') →
  P m a → P m' a)

variable (H_base :
  P T.empty init)

variable (H_rec :
  ∀ m a k v,
  T.get k m = none → T.get k m_final = some v → P m a → P (T.set k v m) (f a k v))

include P_compat H_base H_rec in
theorem fold_rec :
    P m_final (T.fold f m_final init) := by
  apply fold_ind T f P init m_final
  · intro m H
    apply P_compat T.empty
    · intro x; rw [T.gempty, H]
    · exact H_base
  · intro m a k v G FINAL HP
    apply P_compat (T.set k v (T.remove k m))
    · intro x
      by_cases e : x = k
      · subst e; rw [T.gss _ (T.get_ok _ _ _ G), G]
      · rw [T.gso _ _ _ _ e, T.gro _ _ _ e]
    · exact H_rec _ _ _ _ (T.grs _ _) FINAL HP

end TREE_FOLD_REC

/-! A nonnegative measure over trees -/

section MEASURE

variable {V : Type}

def cardinal (x : T.t V) : Nat := (T.elements x).length

theorem cardinal_remove :
    ∀ x (m : T.t V) (y : V), T.get x m = some y → cardinal T (T.remove x m) < cardinal T m := by
  intro x m y h
  obtain ⟨l1, l2, P, Q⟩ := T.elements_remove _ _ _ h
  simp only [cardinal]; rw [P, Q]; simp

/-- Lean: `T.elt_ok x` (positivity, see `TREE`). -/
theorem cardinal_set :
    ∀ x, T.elt_ok x → ∀ (m : T.t V) (y : V), T.get x m = none →
    cardinal T m < cardinal T (T.set x y m) := by
  intro x hx m y h
  have hrem : cardinal T m = cardinal T (T.remove x (T.set x y m)) := by
    simp only [cardinal]; congr 1
    apply T.elements_extensional
    intro i
    by_cases e : i = x
    · subst e; rw [T.grs, h]
    · rw [T.gro _ _ _ e, T.gso _ _ _ _ e]
  rw [hrem]
  exact cardinal_remove T x _ y (T.gss _ hx _ _)

end MEASURE

/-! Forall and exists -/

section FORALL_EXISTS

variable {A : Type}

def for_all (m : T.t A) (f : T.elt → A → Bool) : Bool :=
  T.fold (fun b x a => b && f x a) m true

theorem for_all_correct :
    ∀ (m : T.t A) (f : T.elt → A → Bool),
    for_all T m f = true ↔ (∀ x a, T.get x m = some a → f x a = true) := by
  intro m0 f
  unfold for_all
  apply fold_rec T _ (fun m b => b = true ↔ ∀ x a, T.get x m = some a → f x a = true)
  · -- Extensionality
    intro m m' a H H1
    rw [H1]
    constructor
    · intro H2 x a' H3; rw [← H] at H3; exact H2 x a' H3
    · intro H2 x a' H3; rw [H] at H3; exact H2 x a' H3
  · -- Base case
    constructor
    · intro _ x a H; rw [T.gempty] at H; cases H
    · intro _; rfl
  · -- Inductive case
    intro m a k v G FINAL H1
    rw [Bool.and_eq_true, H1]
    constructor
    · rintro ⟨H2, H3⟩ x a' H4
      by_cases e : x = k
      · subst e; rw [T.gss _ (T.get_ok _ _ _ FINAL)] at H4; cases H4; exact H3
      · rw [T.gso _ _ _ _ e] at H4; exact H2 x a' H4
    · intro H2
      refine ⟨fun x a' H4 => ?_, H2 k v (T.gss _ (T.get_ok _ _ _ FINAL) _ _)⟩
      have e : x ≠ k := by intro e; subst e; rw [G] at H4; cases H4
      exact H2 x a' (by rw [T.gso _ _ _ _ e]; exact H4)

def exists_ (m : T.t A) (f : T.elt → A → Bool) : Bool :=
  T.fold (fun b x a => b || f x a) m false

theorem exists_correct :
    ∀ (m : T.t A) (f : T.elt → A → Bool),
    exists_ T m f = true ↔ (∃ x a, T.get x m = some a ∧ f x a = true) := by
  intro m0 f
  unfold exists_
  apply fold_rec T _ (fun m b => b = true ↔ ∃ x a, T.get x m = some a ∧ f x a = true)
  · -- Extensionality
    intro m m' a H H1
    rw [H1]
    constructor
    · rintro ⟨x0, a0, P, Q⟩; exact ⟨x0, a0, by rw [← H]; exact P, Q⟩
    · rintro ⟨x0, a0, P, Q⟩; exact ⟨x0, a0, by rw [H]; exact P, Q⟩
  · -- Base case
    constructor
    · intro H; cases H
    · rintro ⟨x, a, P, _⟩; rw [T.gempty] at P; cases P
  · -- Inductive case
    intro m a k v G FINAL H1
    rw [Bool.or_eq_true, H1]
    constructor
    · rintro (⟨x1, a1, P, Q⟩ | H2)
      · have e : x1 ≠ k := by intro e; subst e; rw [G] at P; cases P
        exact ⟨x1, a1, by rw [T.gso _ _ _ _ e]; exact P, Q⟩
      · exact ⟨k, v, T.gss _ (T.get_ok _ _ _ FINAL) _ _, H2⟩
    · rintro ⟨x1, a1, P, Q⟩
      by_cases e : x1 = k
      · subst e; rw [T.gss _ (T.get_ok _ _ _ FINAL)] at P; cases P; exact Or.inr Q
      · rw [T.gso _ _ _ _ e] at P; exact Or.inl ⟨x1, a1, P, Q⟩

theorem exists_for_all :
    ∀ (m : T.t A) (f : T.elt → A → Bool),
    exists_ T m f = !(for_all T m (fun x a => !(f x a))) := by
  intro m f
  unfold exists_ for_all
  rw [T.fold_spec, T.fold_spec]
  suffices ∀ (l : List (T.elt × A)) (b : Bool),
      List.foldl (fun a p => a || f p.1 p.2) (!b) l =
      !(List.foldl (fun a p => a && !(f p.1 p.2)) b l) by
    simpa using this (T.elements m) true
  intro l
  induction l with
  | nil => intro b; simp
  | cons a l ih =>
    intro b; simp only [List.foldl]; rw [← ih]; congr 1
    cases b <;> cases f a.1 a.2 <;> rfl

theorem for_all_exists :
    ∀ (m : T.t A) (f : T.elt → A → Bool),
    for_all T m f = !(exists_ T m (fun x a => !(f x a))) := by
  intro m f
  unfold exists_ for_all
  rw [T.fold_spec, T.fold_spec]
  suffices ∀ (l : List (T.elt × A)) (b : Bool),
      List.foldl (fun a p => a && f p.1 p.2) (!b) l =
      !(List.foldl (fun a p => a || !(f p.1 p.2)) b l) by
    simpa using this (T.elements m) false
  intro l
  induction l with
  | nil => intro b; simp
  | cons a l ih =>
    intro b; simp only [List.foldl]; rw [← ih]; congr 1
    cases b <;> cases f a.1 a.2 <;> rfl

theorem for_all_false :
    ∀ (m : T.t A) (f : T.elt → A → Bool),
    for_all T m f = false ↔ (∃ x a, T.get x m = some a ∧ f x a = false) := by
  intro m f
  rw [for_all_exists, Bool.not_eq_false', exists_correct]
  constructor
  · rintro ⟨x, a, P, Q⟩; exact ⟨x, a, P, by simpa using Q⟩
  · rintro ⟨x, a, P, Q⟩; exact ⟨x, a, P, by simp [Q]⟩

theorem exists_false :
    ∀ (m : T.t A) (f : T.elt → A → Bool),
    exists_ T m f = false ↔ (∀ x a, T.get x m = some a → f x a = false) := by
  intro m f
  rw [exists_for_all, Bool.not_eq_false', for_all_correct]
  constructor
  · intro H x a h; simpa using H x a h
  · intro H x a h; simp [H x a h]

end FORALL_EXISTS

/-! More about `beq` -/

section BOOLEAN_EQUALITY

variable {A : Type}
variable (beqA : A → A → Bool)

theorem beq_false :
    ∀ (m1 m2 : T.t A),
    T.beq beqA m1 m2 = false ↔
    ∃ x, match T.get x m1, T.get x m2 with
              | none, none => False
              | some a1, some a2 => beqA a1 a2 = false
              | _, _ => True := by
  intro m1 m2
  constructor
  · -- beq = false -> existence
    intro H
    let p1 := fun x a1 => match T.get x m2 with | none => false | some a2 => beqA a1 a2
    let p2 := fun x a2 => match T.get x m1 with | none => false | some a1 => beqA a1 a2
    cases F1 : for_all T m1 p1 with
    | true =>
      cases F2 : for_all T m2 p2 with
      | true =>
        exfalso
        rw [for_all_correct] at F1 F2
        have : T.beq beqA m1 m2 = true := by
          rw [T.beq_correct]; intro x
          cases X1 : T.get x m1 with
          | some a1 =>
            have := F1 _ _ X1; simp only [p1] at this
            cases X2 : T.get x m2 with
            | none => rw [X2] at this; cases this
            | some a2 => rw [X2] at this; exact this
          | none =>
            cases X2 : T.get x m2 with
            | none => trivial
            | some a2 => have := F2 _ _ X2; simp only [p2] at this; rw [X1] at this; cases this
        rw [H] at this; cases this
      | false =>
        rw [for_all_false] at F2
        obtain ⟨x, a, P, Q⟩ := F2
        refine ⟨x, ?_⟩
        rw [P]; simp only [p2] at Q
        cases h : T.get x m1 with
        | none => trivial
        | some a1 => rw [h] at Q; exact Q
    | false =>
      rw [for_all_false] at F1
      obtain ⟨x, a, P, Q⟩ := F1
      refine ⟨x, ?_⟩
      rw [P]; simp only [p1] at Q
      cases h : T.get x m2 with
      | none => trivial
      | some a2 => rw [h] at Q; exact Q
  · -- existence -> beq = false
    rintro ⟨x, P⟩
    cases E : T.beq beqA m1 m2 with
    | false => rfl
    | true =>
      rw [T.beq_correct] at E
      have := E x
      revert P this
      cases T.get x m1 <;> cases T.get x m2 <;> simp_all

end BOOLEAN_EQUALITY

/-! Extensional equality between trees -/

section EXTENSIONAL_EQUALITY

variable {A : Type}
variable (eqA : A → A → Prop)
variable (eqAeq : Equivalence eqA)

/-- Lean: Rocq's `a1 === a2` is `eqA a1 a2`. -/
def Equal (m1 m2 : T.t A) : Prop :=
  ∀ x, match T.get x m1, T.get x m2 with
              | none, none => True
              | some a1, some a2 => eqA a1 a2
              | _, _ => False

include eqAeq in
theorem Equal_refl : ∀ m, Equal T eqA m m := by
  intro m x; cases T.get x m
  · trivial
  · exact eqAeq.refl _

include eqAeq in
theorem Equal_sym : ∀ m1 m2, Equal T eqA m1 m2 → Equal T eqA m2 m1 := by
  intro m1 m2 H x
  have := H x
  revert this
  cases T.get x m1 <;> cases T.get x m2 <;> simp only [imp_self]
  exact eqAeq.symm

include eqAeq in
theorem Equal_trans :
    ∀ m1 m2 m3, Equal T eqA m1 m2 → Equal T eqA m2 m3 → Equal T eqA m1 m3 := by
  intro m1 m2 m3 H H0 x
  have h1 := H x
  have h2 := H0 x
  revert h1 h2
  cases T.get x m1 <;> cases T.get x m2 <;> cases T.get x m3 <;> simp
  exact eqAeq.trans

include eqAeq in
/-- Lean: Rocq's `Global Instance Equal_Equivalence : Equivalence Equal`; Lean core's `Equivalence`
is a structure. -/
theorem Equal_Equivalence : Equivalence (Equal T eqA) where
  refl := Equal_refl T eqA eqAeq
  symm := Equal_sym T eqA eqAeq _ _
  trans := Equal_trans T eqA eqAeq _ _ _

variable (eqAdec : ∀ (a b : A), Decidable (eqA a b))

/-- Lean: Rocq's `{ m1 === m2 } + { m1 =/= m2 }` is `Decidable (Equal m1 m2)`. -/
def Equal_dec (m1 m2 : T.t A) : Decidable (Equal T eqA m1 m2) :=
  match B : T.beq (fun a1 a2 => @decide _ (eqAdec a1 a2)) m1 m2 with
  | true => isTrue (by
      have := (T.beq_correct _ m1 m2).mp B
      intro x
      have h := this x
      revert h
      cases T.get x m1 <;> cases T.get x m2 <;> simp)
  | false => isFalse (by
      intro H
      have : T.beq (fun a1 a2 => @decide _ (eqAdec a1 a2)) m1 m2 = true := by
        rw [T.beq_correct]; intro x
        have h := H x
        revert h
        cases T.get x m1 <;> cases T.get x m2 <;> simp
      rw [B] at this; cases this)

/-- Lean: Rocq's `Global Instance Equal_EqDec : EqDec (T.t A) Equal`. -/
def Equal_EqDec : ∀ (m1 m2 : T.t A), Decidable (Equal T eqA m1 m2) := Equal_dec T eqA eqAdec

end EXTENSIONAL_EQUALITY

/-! Creating a tree from a list of (key, value) pairs. -/

section OF_LIST

variable {A : Type}

private def f := fun (m : T.t A) (k_v : T.elt × A) => T.set k_v.1 k_v.2 m

def of_list (l : List (T.elt × A)) : T.t A :=
  List.foldl (f T) T.empty l

theorem in_of_list :
    ∀ (l : List (T.elt × A)) k (v : A), T.get k (of_list T l) = some v → (k, v) ∈ l := by
  have REC : ∀ (k : T.elt) (v : A) l m,
      T.get k (List.foldl (f T) m l) = some v → (k, v) ∈ l ∨ T.get k m = some v := by
    intro k v l
    induction l with
    | nil => intro m h; exact Or.inr h
    | cons kv l ih =>
      obtain ⟨k1, v1⟩ := kv
      intro m h
      rcases ih _ h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · simp only [f] at h
        by_cases e : k = k1
        · subst e; rw [T.gss _ (T.get_ok _ _ _ h)] at h; cases h; exact Or.inl (by simp)
        · rw [T.gso _ _ _ _ e] at h; exact Or.inr h
  intro l k v h
  rcases REC k v l _ h with h | h
  · exact h
  · rw [T.gempty] at h; cases h

/-- Lean: `T.elt_ok k` (positivity, see `TREE`). -/
theorem of_list_dom :
    ∀ (l : List (T.elt × A)) k, T.elt_ok k → k ∈ l.map Prod.fst →
    ∃ v, T.get k (of_list T l) = some v := by
  have REC : ∀ k, T.elt_ok k → ∀ (l : List (T.elt × A)) m,
      k ∈ l.map Prod.fst ∨ (∃ v, T.get k m = some v) →
      ∃ v, T.get k (List.foldl (f T) m l) = some v := by
    intro k hk l
    induction l with
    | nil => intro m h; simpa using h
    | cons kv l ih =>
      obtain ⟨k1, v1⟩ := kv
      intro m h
      apply ih
      simp only [f]
      by_cases e : k = k1
      · subst e; exact Or.inr ⟨v1, T.gss _ hk _ _⟩
      · rw [T.gso _ _ _ _ e]
        rcases h with h | h
        · simp at h; rcases h with h | h
          · exact absurd h e
          · exact Or.inl (by simpa using h)
        · exact Or.inr h
  intro l k hk h
  exact REC k hk l _ (Or.inl h)

theorem of_list_unchanged :
    ∀ k (l : List (T.elt × A)) m, ¬ k ∈ l.map Prod.fst →
    T.get k (List.foldl (f T) m l) = T.get k m := by
  intro k l
  induction l with
  | nil => intros; rfl
  | cons kv l ih =>
    obtain ⟨k1, v1⟩ := kv
    intro m h
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.foldl]
    rw [ih _ h.2]
    simp only [f]; exact T.gso _ _ _ _ h.1

/-- Lean: `T.elt_ok k` (positivity, see `TREE`). -/
theorem of_list_unique :
    ∀ k (v : A) l1 l2, T.elt_ok k →
    ¬ k ∈ l2.map Prod.fst → T.get k (of_list T (l1 ++ (k, v) :: l2)) = some v := by
  intro k v l1 l2 hk h
  unfold of_list; rw [List.foldl_append]; simp only [List.foldl]
  rw [of_list_unchanged T _ _ _ h]; simp only [f]; exact T.gss _ hk _ _

/-- Lean: `T.elt_ok k` (positivity, see `TREE`). -/
theorem of_list_norepet :
    ∀ (l : List (T.elt × A)) k (v : A), T.elt_ok k →
    list_norepet (l.map Prod.fst) → (k, v) ∈ l → T.get k (of_list T l) = some v := by
  have REC : ∀ k (v : A), T.elt_ok k → ∀ l m,
      list_norepet (l.map Prod.fst) →
      (k, v) ∈ l →
      T.get k (List.foldl (f T) m l) = some v := by
    intro k v hk l
    induction l with
    | nil => intro m _ h; cases h
    | cons kv l ih =>
      obtain ⟨k1, v1⟩ := kv
      intro m H H0
      cases H with
      | list_norepet_cons _ _ hnot hrep =>
        rcases List.mem_cons.mp H0 with H0 | H0
        · cases H0
          simp only [List.foldl]; rw [of_list_unchanged T _ _ _ hnot]
          simp only [f]; exact T.gss _ hk _ _
        · exact ih _ hrep H0
  intro l k v hk H H0
  exact REC k v hk l _ H H0

theorem of_list_elements :
    ∀ m k, T.get k (of_list T (T.elements m)) = T.get k (m : T.t A) := by
  intro m k
  cases M : T.get k m with
  | some v =>
    exact of_list_norepet T _ _ _ (T.get_ok _ _ _ M) (T.elements_keys_norepet _)
      (T.elements_correct _ _ _ M)
  | none =>
    cases M' : T.get k (of_list T (T.elements m)) with
    | none => rfl
    | some v =>
      have := T.elements_complete _ _ _ (in_of_list T _ _ _ M')
      rw [M] at this; cases this

end OF_LIST

theorem of_list_related :
    ∀ {A B : Type} (R : A → B → Prop) k l1 l2,
    list_forall2 (fun ka kb => ka.1 = kb.1 ∧ R ka.2 kb.2) l1 l2 →
    option_rel R (T.get k (of_list T l1)) (T.get k (of_list T l2)) := by
  intro A B R k l1 l2 H
  -- Lean: a key with `¬ T.elt_ok k` (the key `0` of `PTree`) is bound in no tree (`T.get_ok`).
  by_cases hk : T.elt_ok k
  case neg =>
    have hnone : ∀ {C : Type} (m : T.t C), T.get k m = none := by
      intro C m
      cases h : T.get k m with
      | none => rfl
      | some x => exact absurd (T.get_ok _ _ _ h) hk
    rw [hnone, hnone]; exact option_rel_none
  unfold of_list
  have REC : ∀ (l1 : List (T.elt × A)) (l2 : List (T.elt × B)),
      list_forall2 (fun ka kb => ka.1 = kb.1 ∧ R ka.2 kb.2) l1 l2 →
      ∀ m1 m2, option_rel R (T.get k m1) (T.get k m2) →
      option_rel R (T.get k (List.foldl (f T) m1 l1)) (T.get k (List.foldl (f T) m2 l2)) := by
    intro l1 l2 H
    induction H with
    | list_forall2_nil => intro m1 m2 h; exact h
    | list_forall2_cons a1 al b1 bl hab _ ih =>
      intro m1 m2 h
      apply ih
      simp only [f]
      obtain ⟨E, F⟩ := hab
      by_cases e : k = b1.1
      · rw [e, E, T.gss _ (e ▸ hk), T.gss _ (e ▸ hk)]; exact option_rel_some _ _ F
      · rw [E, T.gso _ _ _ _ e, T.gso _ _ _ _ e]; exact h
  apply REC _ _ H
  rw [T.gempty, T.gempty]; exact option_rel_none

end
end Tree_Properties

/-! Lean: `Module PTree_Properties := Tree_Properties(PTree)` (CONVENTIONS §5): the names that the
Rocq text uses as `PTree_Properties.x`, stated over `PTree` (the proofs are `Tree_Properties`', by
definitional unfolding of `PTree.instTREE`). -/
namespace PTree_Properties

abbrev cardinal {V : Type} (x : PTree.t V) : Nat := Tree_Properties.cardinal PTree.instTREE x

abbrev for_all {A : Type} (m : PTree.t A) (f : positive → A → Bool) : Bool :=
  Tree_Properties.for_all PTree.instTREE m f

abbrev of_list {A : Type} (l : List (positive × A)) : PTree.t A :=
  Tree_Properties.of_list PTree.instTREE l

noncomputable def fold_ind {V A : Type} (f : A → positive → V → A) (P : PTree.t V → A → Sort _)
    (init : A) (m_final : PTree.t V)
    (H_base : ∀ m, (∀ k, PTree.get k m = none) → P m init)
    (H_rec : ∀ m a k v, PTree.get k m = some v → PTree.get k m_final = some v →
      P (PTree.remove k m) a → P m (f a k v)) :
    P m_final (PTree.fold f m_final init) :=
  Tree_Properties.fold_ind PTree.instTREE f P init m_final H_base H_rec

theorem fold_rec {V A : Type} (f : A → positive → V → A) (P : PTree.t V → A → Prop)
    (init : A) (m_final : PTree.t V)
    (P_compat : ∀ m m' a, (∀ x, PTree.get x m = PTree.get x m') → P m a → P m' a)
    (H_base : P PTree.empty init)
    (H_rec : ∀ m a k v, PTree.get k m = none → PTree.get k m_final = some v → P m a →
      P (PTree.set k v m) (f a k v)) :
    P m_final (PTree.fold f m_final init) :=
  Tree_Properties.fold_rec PTree.instTREE f P init m_final P_compat H_base H_rec

theorem cardinal_remove {V : Type} :
    ∀ x m (y : V), PTree.get x m = some y → cardinal (PTree.remove x m) < cardinal m :=
  Tree_Properties.cardinal_remove PTree.instTREE

theorem for_all_correct {A : Type} :
    ∀ (m : PTree.t A) f,
    for_all m f = true ↔ (∀ x a, PTree.get x m = some a → f x a = true) :=
  Tree_Properties.for_all_correct PTree.instTREE

theorem in_of_list {A : Type} :
    ∀ l k (v : A), PTree.get k (of_list l) = some v → (k, v) ∈ l :=
  Tree_Properties.in_of_list PTree.instTREE

theorem of_list_dom {A : Type} :
    ∀ (l : List (positive × A)) k, 0 < k → k ∈ l.map Prod.fst →
    ∃ v, PTree.get k (of_list l) = some v :=
  Tree_Properties.of_list_dom PTree.instTREE

theorem of_list_unique {A : Type} :
    ∀ k (v : A) l1 l2, 0 < k →
    ¬ k ∈ l2.map Prod.fst → PTree.get k (of_list (l1 ++ (k, v) :: l2)) = some v :=
  Tree_Properties.of_list_unique PTree.instTREE

theorem of_list_norepet {A : Type} :
    ∀ l k (v : A), 0 < k →
    list_norepet (l.map Prod.fst) → (k, v) ∈ l → PTree.get k (of_list l) = some v :=
  Tree_Properties.of_list_norepet PTree.instTREE

theorem of_list_elements {A : Type} :
    ∀ (m : PTree.t A) k, PTree.get k (of_list (PTree.elements m)) = PTree.get k m :=
  Tree_Properties.of_list_elements PTree.instTREE

theorem of_list_related {A B : Type} (R : A → B → Prop) :
    ∀ k l1 l2,
    list_forall2 (fun ka kb => ka.1 = kb.1 ∧ R ka.2 kb.2) l1 l2 →
    option_rel R (PTree.get k (of_list l1)) (PTree.get k (of_list l2)) :=
  Tree_Properties.of_list_related PTree.instTREE R

end PTree_Properties

/-! # Useful notations -/

/-- Lean: scoped, so that `!` keeps its Lean meaning (boolean negation) outside the mirror files
that `open CompCert.Maps`. -/
scoped notation:max a:max " ! " b:max => PTree.get b a
scoped notation:max a:max " !! " b:max => PMap.get b a

end CompCert.Maps

/-! Lean: the kept alias `CompCert.ZMap A` of Rocq's `ZMap.t A` (ADAPTATIONS §2.5): the trusted
common/Memory.lean writes the type of `mem_contents` with it (`Maps.PMap (ZMap memval)`, Rocq:
`PMap.t (ZMap.t memval)`), and its definition texts stay as they are. -/
namespace CompCert
/-- Lean: Rocq's `ZMap.t A`. -/
abbrev ZMap (A : Type) := Maps.ZMap.t A
end CompCert

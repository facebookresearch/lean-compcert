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

import CompCert.lib.Coqlib

-- Lean port of CompCert 3.17 lib/UnionFind.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.UnionFind

/-! A persistent union-find data structure. -/

-- Rocq: From Coq Require Program.Wf.
-- Rocq: Require Import Coqlib.
open CompCert.Coqlib

-- Rocq: Open Scope nat_scope.
-- Rocq: Set Implicit Arguments.
-- Rocq: Set Asymmetric Patterns.

/- To avoid useless definitions of inductors in extracted code. -/
-- Rocq: Local Unset Elimination Schemes.
-- Rocq: Local Unset Case Analysis Schemes.

/-- Lean: `Module Type MAP` (CONVENTIONS §5); `elt_eq` is `Decidable (x = y)` (D3). -/
structure MAP : Type 1 where
  elt : Type
  elt_eq : ∀ (x y : elt), Decidable (x = y)
  t : Type → Type
  empty : ∀ (A : Type), t A
  get : ∀ {A : Type}, elt → t A → Option A
  set : ∀ {A : Type}, elt → A → t A → t A
  gempty : ∀ (A : Type) (x : elt), get x (empty A) = none
  gsspec : ∀ (A : Type) (x y : elt) (v : A) (m : t A),
    get x (set y v m) = @ite _ (x = y) (elt_eq x y) (some v) (get x m)

-- Rocq: Unset Implicit Arguments.

/-- Lean: `Module Type UNIONFIND`. Rocq's `Definition sameclass` inside the module type is the
field `sameclass` with the Lean-only field `sameclass_def` giving its body (a structure field
cannot carry a definition). -/
structure UNIONFIND : Type 1 where
  elt : Type
  elt_eq : ∀ (x y : elt), Decidable (x = y)
  t : Type

  repr : t → elt → elt
  repr_canonical : ∀ uf a, repr uf (repr uf a) = repr uf a

  sameclass : t → elt → elt → Prop
  sameclass_def : ∀ uf a b, sameclass uf a b ↔ repr uf a = repr uf b
  sameclass_refl :
    ∀ uf a, sameclass uf a a
  sameclass_sym :
    ∀ uf a b, sameclass uf a b → sameclass uf b a
  sameclass_trans :
    ∀ uf a b c,
    sameclass uf a b → sameclass uf b c → sameclass uf a c
  sameclass_repr :
    ∀ uf a, sameclass uf a (repr uf a)

  empty : t
  repr_empty :
    ∀ a, repr empty a = a
  sameclass_empty :
    ∀ a b, sameclass empty a b → a = b

  find : t → elt → elt × t
  find_repr :
    ∀ uf a, (find uf a).1 = repr uf a
  find_unchanged :
    ∀ uf a x, repr (find uf a).2 x = repr uf x
  sameclass_find_1 :
    ∀ uf a x y, sameclass (find uf a).2 x y ↔ sameclass uf x y
  sameclass_find_2 :
    ∀ uf a, sameclass uf a (find uf a).1
  sameclass_find_3 :
    ∀ uf a, sameclass (find uf a).2 a (find uf a).1

  union : t → elt → elt → t
  repr_union_1 :
    ∀ uf a b x, repr uf x ≠ repr uf a → repr (union uf a b) x = repr uf x
  repr_union_2 :
    ∀ uf a b x, repr uf x = repr uf a → repr (union uf a b) x = repr uf b
  repr_union_3 :
    ∀ uf a b, repr (union uf a b) b = repr uf b
  sameclass_union_1 :
    ∀ uf a b, sameclass (union uf a b) a b
  sameclass_union_2 :
    ∀ uf a b x y, sameclass uf x y → sameclass (union uf a b) x y
  sameclass_union_3 :
    ∀ uf a b x y,
    sameclass (union uf a b) x y →
       sameclass uf x y
    ∨ sameclass uf x a ∧ sameclass uf y b
    ∨ sameclass uf x b ∧ sameclass uf y a

  merge : t → elt → elt → t
  repr_merge :
    ∀ uf a b x, repr (merge uf a b) x = repr (union uf a b) x
  sameclass_merge :
    ∀ uf a b x y, sameclass (merge uf a b) x y ↔ sameclass (union uf a b) x y

  path_ord : t → elt → elt → Prop
  path_ord_wellfounded :
    ∀ uf, WellFounded (path_ord uf)
  path_ord_canonical :
    ∀ uf x y, repr uf x = x → ¬path_ord uf y x
  path_ord_merge_1 :
    ∀ uf a b x y,
    path_ord uf x y → path_ord (merge uf a b) x y
  path_ord_merge_2 :
    ∀ uf a b,
    repr uf a ≠ repr uf b → path_ord (merge uf a b) b (repr uf a)

  pathlen : t → elt → Nat
  pathlen_zero :
    ∀ uf a, repr uf a = a ↔ pathlen uf a = 0
  pathlen_merge :
    ∀ uf a b x,
    pathlen (merge uf a b) x =
      @ite _ (repr uf a = repr uf b) (elt_eq (repr uf a) (repr uf b))
        (pathlen uf x)
      (@ite _ (repr uf x = repr uf a) (elt_eq (repr uf x) (repr uf a))
        (pathlen uf x + pathlen uf b + 1)
        (pathlen uf x))
  pathlen_gt_merge :
    ∀ uf a b x y,
    repr uf x = repr uf y →
    pathlen uf x > pathlen uf y →
    pathlen (merge uf a b) x > pathlen (merge uf a b) y

namespace UF

/-! Lean: the functor `Module UF (M: MAP) : UNIONFIND` is a section over `M : MAP`
(CONVENTIONS §5). -/
section
variable (M : MAP)

abbrev elt := M.elt
abbrev elt_eq := M.elt_eq

/- A set of equivalence classes over elt is represented by a map m.
   M.get a m = Some a' means that a is in the same class as a'.
   M.get a m = None means that a is the canonical representative
     for its equivalence class. -/

/- The ordering over elt induced by such a map.
   repr_order m a a' iff M.get a' m = Some a.
   This ordering must be well founded. -/

def order (m : M.t (elt M)) (a a' : elt M) : Prop :=
  M.get a' m = some a

structure unionfind : Type where
  mk ::
  m : M.t (elt M)
  mwf : WellFounded (order M m)

abbrev t := unionfind M

def getlink (m : M.t (elt M)) (a : elt M) : PSum {a' // M.get a m = some a'} (M.get a m = none) :=
  if h : (M.get a m).isSome then .inl ⟨(M.get a m).get h, (Option.some_get h).symm⟩
  else .inr (Option.not_isSome_iff_eq_none.mp h)

/- The canonical representative of an element -/

section REPR

variable (uf : t M)

def F_repr (a : elt M) (rec : ∀ b, order M uf.m b a → elt M) : elt M :=
  match getlink M uf.m a with
  | .inl ⟨a', P⟩ => rec a' P
  | .inr _ => a

def repr (a : elt M) : elt M := WellFounded.fix uf.mwf (F_repr M uf) a

theorem repr_unroll :
    ∀ a, repr M uf a = match M.get a uf.m with | some a' => repr M uf a' | none => a := by
  intro a
  unfold repr
  rw [WellFounded.fix_eq]
  unfold F_repr
  rcases e : getlink M uf.m a with ⟨a', P⟩ | Q
  · simp only [P]
  · simp only [Q]

theorem repr_none :
    ∀ a,
    M.get a uf.m = none →
    repr M uf a = a := by
  intro a H
  rw [repr_unroll, H]

theorem repr_some :
    ∀ a a',
    M.get a uf.m = some a' →
    repr M uf a = repr M uf a' := by
  intro a a' H
  rw [repr_unroll, H]

theorem repr_res_none :
    ∀ (a : elt M), M.get (repr M uf a) uf.m = none := by
  intro a
  induction a using uf.mwf.induction with
  | h x H =>
    rw [repr_unroll]
    cases X : M.get x uf.m with
    | some y => exact H y X
    | none => exact X

theorem repr_canonical :
    ∀ (a : elt M), repr M uf (repr M uf a) = repr M uf a := by
  intro a
  exact repr_none M uf _ (repr_res_none M uf a)

theorem repr_some_diff :
    ∀ a a', M.get a uf.m = some a' → a ≠ repr M uf a' := by
  intro a a' H H1
  have H2 : repr M uf a = a := by rw [repr_some M uf a a' H]; exact H1.symm
  have H3 : M.get a uf.m = none := by rw [← H2]; exact repr_res_none M uf a
  rw [H] at H3; cases H3

end REPR

def sameclass (uf : t M) (a b : elt M) : Prop :=
  repr M uf a = repr M uf b

theorem sameclass_refl :
    ∀ uf a, sameclass M uf a a := by
  intro uf a; rfl

theorem sameclass_sym :
    ∀ uf a b, sameclass M uf a b → sameclass M uf b a := by
  intro uf a b H; exact H.symm

theorem sameclass_trans :
    ∀ uf a b c,
    sameclass M uf a b → sameclass M uf b c → sameclass M uf a c := by
  intro uf a b c H H0; exact H.trans H0

theorem sameclass_repr :
    ∀ uf a, sameclass M uf a (repr M uf a) := by
  intro uf a; exact (repr_canonical M uf a).symm

/- The empty unionfind structure (each element in its own class) -/

theorem wf_empty :
    WellFounded (order M (M.empty (elt M))) := by
  refine ⟨fun a => Acc.intro a (fun b RO => ?_)⟩
  unfold order at RO
  rw [M.gempty] at RO; cases RO

def empty : t M := unionfind.mk (M.empty (elt M)) (wf_empty M)

theorem repr_empty :
    ∀ a, repr M (empty M) a = a := by
  intro a; exact repr_none M _ a (M.gempty _ a)

theorem sameclass_empty :
    ∀ a b, sameclass M (empty M) a b → a = b := by
  intro a b H
  unfold sameclass at H
  rw [repr_empty, repr_empty] at H; exact H

/- Merging two equivalence classes -/

section IDENTIFY

variable (uf : t M)
variable (a b : elt M)
variable (a_canon : M.get a uf.m = none)
variable (not_same_class : repr M uf b ≠ a)

-- Lean: `M.gsspec` with the decision of `x = y` taken.
private theorem gsspec_eq {A : Type} (x : elt M) (v : A) (m : M.t A) :
    M.get x (M.set x v m) = some v := by
  rw [M.gsspec]; exact @if_pos _ (M.elt_eq x x) rfl _ _ _

private theorem gsspec_ne {A : Type} (x y : elt M) (v : A) (m : M.t A) (h : x ≠ y) :
    M.get x (M.set y v m) = M.get x m := by
  rw [M.gsspec]; exact @if_neg _ (M.elt_eq x y) h _ _ _

include a_canon in
theorem identify_order :
    ∀ x y,
    order M (M.set a b uf.m) y x ↔
    order M uf.m y x ∨ (x = a ∧ y = b) := by
  intro x y
  unfold order
  by_cases e : x = a
  · subst e
    rw [gsspec_eq]
    constructor
    · intro h; cases h; exact Or.inr ⟨rfl, rfl⟩
    · rintro (h | ⟨_, h⟩)
      · rw [a_canon] at h; cases h
      · rw [h]
  · rw [gsspec_ne M x a b uf.m e]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h, _⟩)
      · exact h
      · exact absurd h e

include a_canon in
theorem identify_Acc_b :
    ∀ x,
    Acc (order M uf.m) x → repr M uf x ≠ a → Acc (order M (M.set a b uf.m)) x := by
  intro x H
  induction H with
  | intro x _ H0 =>
    intro H1
    refine Acc.intro x (fun y H2 => ?_)
    rcases (identify_order M uf a b a_canon x y).mp H2 with A | ⟨A, _⟩
    · apply H0 y A
      rw [← repr_some M uf x y A]; exact H1
    · subst A
      exact absurd (repr_none M uf x a_canon) H1

include a_canon not_same_class in
theorem identify_Acc :
    ∀ x,
    Acc (order M uf.m) x → Acc (order M (M.set a b uf.m)) x := by
  intro x H
  induction H with
  | intro x _ H0 =>
    refine Acc.intro x (fun y H1 => ?_)
    rcases (identify_order M uf a b a_canon x y).mp H1 with A | ⟨_, B⟩
    · exact H0 y A
    · subst B
      exact identify_Acc_b M uf a y a_canon y (uf.mwf.apply y) not_same_class

include a_canon not_same_class in
theorem identify_wf :
    WellFounded (order M (M.set a b uf.m)) :=
  ⟨fun x => identify_Acc M uf a b a_canon not_same_class x (uf.mwf.apply x)⟩

def identify : t M :=
  unionfind.mk (M.set a b uf.m) (identify_wf M uf a b a_canon not_same_class)

theorem repr_identify_1 :
    ∀ x, repr M uf x ≠ a → repr M (identify M uf a b a_canon not_same_class) x = repr M uf x := by
  intro x0
  induction x0 using uf.mwf.induction with
  | h x H =>
    intro H0
    cases X : M.get x uf.m with
    | some a' =>
      have E := repr_some M uf x a' X
      rw [E] at H0 ⊢
      rw [← H a' X H0]
      apply repr_some
      show M.get x (M.set a b uf.m) = some a'
      rw [gsspec_ne M x a b uf.m (by intro e; subst e; rw [a_canon] at X; cases X)]
      exact X
    | none =>
      have E := repr_none M uf x X
      rw [E] at H0 ⊢
      apply repr_none
      show M.get x (M.set a b uf.m) = none
      rw [gsspec_ne M x a b uf.m H0]
      exact X

theorem repr_identify_2 :
    ∀ x, repr M uf x = a → repr M (identify M uf a b a_canon not_same_class) x = repr M uf b := by
  intro x0
  induction x0 using uf.mwf.induction with
  | h x H =>
    intro H0
    cases X : M.get x uf.m with
    | some a' =>
      have E := repr_some M uf x a' X
      rw [E] at H0
      rw [← H a' X H0]
      apply repr_some
      show M.get x (M.set a b uf.m) = some a'
      rw [gsspec_ne M x a b uf.m (by intro e; subst e; rw [a_canon] at X; cases X)]
      exact X
    | none =>
      have E := repr_none M uf x X
      rw [E] at H0
      subst H0
      rw [repr_some M (identify M uf x b a_canon not_same_class) x b
        (by show M.get x (M.set x b uf.m) = some b; exact gsspec_eq M x b uf.m)]
      exact repr_identify_1 M uf x b a_canon not_same_class b not_same_class

end IDENTIFY

/- Union -/

theorem union_not_same_class :
    ∀ uf a b, repr M uf a ≠ repr M uf b → repr M uf (repr M uf b) ≠ repr M uf a := by
  intro uf a b H
  rw [repr_canonical]; exact Ne.symm H

def union (uf : t M) (a b : elt M) : t M :=
  let a' := repr M uf a
  let b' := repr M uf b
  @dite _ (a' = b') (M.elt_eq a' b') (fun _ => uf)
    (fun NEQ => identify M uf a' b' (repr_res_none M uf a) (union_not_same_class M uf a b NEQ))

theorem repr_union_1 :
    ∀ uf a b x, repr M uf x ≠ repr M uf a → repr M (union M uf a b) x = repr M uf x := by
  intro uf a b x H
  unfold union
  by_cases e : repr M uf a = repr M uf b
  · rw [@dif_pos _ (M.elt_eq _ _) e]
  · rw [@dif_neg _ (M.elt_eq _ _) e]
    exact repr_identify_1 M _ _ _ _ _ x H

theorem repr_union_2 :
    ∀ uf a b x, repr M uf x = repr M uf a → repr M (union M uf a b) x = repr M uf b := by
  intro uf a b x H
  unfold union
  by_cases e : repr M uf a = repr M uf b
  · rw [@dif_pos _ (M.elt_eq _ _) e]; rw [H, e]
  · rw [@dif_neg _ (M.elt_eq _ _) e]
    rw [repr_identify_2 M _ _ _ _ _ x H, repr_canonical]

theorem repr_union_3 :
    ∀ uf a b, repr M (union M uf a b) b = repr M uf b := by
  intro uf a b
  unfold union
  by_cases e : repr M uf a = repr M uf b
  · rw [@dif_pos _ (M.elt_eq _ _) e]
  · rw [@dif_neg _ (M.elt_eq _ _) e]
    exact repr_identify_1 M _ _ _ _ _ b (Ne.symm e)

theorem sameclass_union_1 :
    ∀ uf a b, sameclass M (union M uf a b) a b := by
  intro uf a b
  unfold sameclass
  rw [repr_union_2 M uf a b a rfl, repr_union_3]

theorem sameclass_union_2 :
    ∀ uf a b x y, sameclass M uf x y → sameclass M (union M uf a b) x y := by
  unfold sameclass
  intro uf a b x y H
  by_cases e1 : repr M uf x = repr M uf a <;> by_cases e2 : repr M uf y = repr M uf a
  · rw [repr_union_2 M uf a b x e1, repr_union_2 M uf a b y e2]
  · exact absurd (H ▸ e1) e2
  · exact absurd (H.symm ▸ e2) e1
  · rw [repr_union_1 M uf a b x e1, repr_union_1 M uf a b y e2]; exact H

theorem sameclass_union_3 :
    ∀ uf a b x y,
    sameclass M (union M uf a b) x y →
       sameclass M uf x y
    ∨ sameclass M uf x a ∧ sameclass M uf y b
    ∨ sameclass M uf x b ∧ sameclass M uf y a := by
  intro uf a b x y
  unfold sameclass
  by_cases e1 : repr M uf x = repr M uf a <;> by_cases e2 : repr M uf y = repr M uf a
  · intro _; exact Or.inl (e1.trans e2.symm)
  · rw [repr_union_2 M uf a b x e1, repr_union_1 M uf a b y e2]
    intro H; exact Or.inr (Or.inl ⟨e1, H.symm⟩)
  · rw [repr_union_1 M uf a b x e1, repr_union_2 M uf a b y e2]
    intro H; exact Or.inr (Or.inr ⟨H, e2⟩)
  · rw [repr_union_1 M uf a b x e1, repr_union_1 M uf a b y e2]
    exact Or.inl

/- Merge -/

def merge (uf : t M) (a b : elt M) : t M :=
  let a' := repr M uf a
  let b' := repr M uf b
  @dite _ (a' = b') (M.elt_eq a' b') (fun _ => uf)
    (fun NEQ => identify M uf a' b (repr_res_none M uf a) (Ne.symm NEQ))

theorem repr_merge :
    ∀ uf a b x, repr M (merge M uf a b) x = repr M (union M uf a b) x := by
  intro uf a b x
  unfold merge union
  by_cases e : repr M uf a = repr M uf b
  · rw [@dif_pos _ (M.elt_eq _ _) e, @dif_pos _ (M.elt_eq _ _) e]
  · rw [@dif_neg _ (M.elt_eq _ _) e, @dif_neg _ (M.elt_eq _ _) e]
    by_cases e2 : repr M uf x = repr M uf a
    · rw [repr_identify_2 M _ _ _ _ _ x e2, repr_identify_2 M _ _ _ _ _ x e2, repr_canonical]
    · rw [repr_identify_1 M _ _ _ _ _ x e2, repr_identify_1 M _ _ _ _ _ x e2]

theorem sameclass_merge :
    ∀ uf a b x y, sameclass M (merge M uf a b) x y ↔ sameclass M (union M uf a b) x y := by
  intro uf a b x y
  unfold sameclass
  rw [repr_merge, repr_merge]

/- Path order and merge -/

def path_ord (uf : t M) : elt M → elt M → Prop := order M uf.m

theorem path_ord_wellfounded :
    ∀ uf, WellFounded (path_ord M uf) := by
  intro uf; exact uf.mwf

theorem path_ord_canonical :
    ∀ uf x y, repr M uf x = x → ¬path_ord M uf y x := by
  intro uf x y H H0
  have H1 : M.get x uf.m = none := by rw [← H]; exact repr_res_none M uf x
  unfold path_ord order at H0
  rw [H1] at H0; cases H0

theorem path_ord_merge_1 :
    ∀ uf a b x y,
    path_ord M uf x y → path_ord M (merge M uf a b) x y := by
  intro uf a b x y H
  unfold merge
  by_cases e : repr M uf a = repr M uf b
  · rw [@dif_pos _ (M.elt_eq _ _) e]; exact H
  · rw [@dif_neg _ (M.elt_eq _ _) e]
    show M.get y (M.set (repr M uf a) b uf.m) = some x
    rw [gsspec_ne]
    · exact H
    · intro e2
      have := repr_res_none M uf a
      unfold path_ord order at H
      rw [← e2, H] at this; cases this

theorem path_ord_merge_2 :
    ∀ uf a b,
    repr M uf a ≠ repr M uf b → path_ord M (merge M uf a b) b (repr M uf a) := by
  intro uf a b H
  unfold merge
  rw [@dif_neg _ (M.elt_eq _ _) H]
  show M.get (repr M uf a) (M.set (repr M uf a) b uf.m) = some b
  rw [gsspec_eq]

/- Path length and merge -/

section PATHLEN

variable (uf : t M)

def F_pathlen (a : elt M) (rec : ∀ b, order M uf.m b a → Nat) : Nat :=
  match getlink M uf.m a with
  | .inl ⟨a', P⟩ => (rec a' P) + 1
  | .inr _ => 0

def pathlen (a : elt M) : Nat := WellFounded.fix uf.mwf (F_pathlen M uf) a

theorem pathlen_unroll :
    ∀ a, pathlen M uf a = match M.get a uf.m with | some a' => (pathlen M uf a') + 1 | none => 0 := by
  intro a
  unfold pathlen
  rw [WellFounded.fix_eq]
  unfold F_pathlen
  rcases e : getlink M uf.m a with ⟨a', P⟩ | Q
  · simp only [P]
  · simp only [Q]

theorem pathlen_none :
    ∀ a,
    M.get a uf.m = none →
    pathlen M uf a = 0 := by
  intro a H
  rw [pathlen_unroll, H]

theorem pathlen_some :
    ∀ a a',
    M.get a uf.m = some a' →
    pathlen M uf a = (pathlen M uf a') + 1 := by
  intro a a' H
  rw [pathlen_unroll, H]

theorem pathlen_zero :
    ∀ a, repr M uf a = a ↔ pathlen M uf a = 0 := by
  intro a
  constructor
  · intro H
    apply pathlen_none
    rw [← H]; exact repr_res_none M uf a
  · intro H
    apply repr_none
    rw [pathlen_unroll] at H
    cases e : M.get a uf.m with
    | none => rfl
    | some _ => rw [e] at H; cases H

end PATHLEN

/- Path length and merge -/

theorem pathlen_merge :
    ∀ uf a b x,
    pathlen M (merge M uf a b) x =
      @ite _ (repr M uf a = repr M uf b) (M.elt_eq (repr M uf a) (repr M uf b))
        (pathlen M uf x)
      (@ite _ (repr M uf x = repr M uf a) (M.elt_eq (repr M uf x) (repr M uf a))
        (pathlen M uf x + pathlen M uf b + 1)
        (pathlen M uf x)) := by
  intro uf a b x
  unfold merge
  by_cases n : repr M uf a = repr M uf b
  · rw [@dif_pos _ (M.elt_eq _ _) n, @if_pos _ (M.elt_eq _ _) n]
  · rw [@dif_neg _ (M.elt_eq _ _) n, @if_neg _ (M.elt_eq _ _) n]
    generalize hu : identify M uf (repr M uf a) b (repr_res_none M uf a) (Ne.symm n) = uf'
    have hm : uf'.m = M.set (repr M uf a) b uf.m := by rw [← hu]; rfl
    induction x using uf'.mwf.induction with
    | h x0 H =>
      rw [pathlen_unroll M uf']
      cases G : M.get x0 uf'.m with
      | some x' =>
        simp only
        rw [H x' G]
        rw [hm] at G
        by_cases e : x0 = repr M uf a
        · subst e
          rw [gsspec_eq] at G
          cases G
          rw [repr_canonical]
          rw [@if_pos _ (M.elt_eq _ _) rfl]
          rw [@if_neg _ (M.elt_eq _ _) (Ne.symm n)]
          have : pathlen M uf (repr M uf a) = 0 :=
            pathlen_none M uf _ (repr_res_none M uf a)
          omega
        · rw [gsspec_ne M x0 _ b uf.m e] at G
          rw [repr_unroll M uf x0, pathlen_unroll M uf x0, G]
          simp only
          by_cases e2 : repr M uf x' = repr M uf a
          · rw [@if_pos _ (M.elt_eq _ _) e2, @if_pos _ (M.elt_eq _ _) e2]; omega
          · rw [@if_neg _ (M.elt_eq _ _) e2, @if_neg _ (M.elt_eq _ _) e2]
      | none =>
        simp only
        rw [hm] at G
        by_cases e : x0 = repr M uf a
        · subst e; rw [gsspec_eq] at G; cases G
        · rw [gsspec_ne M x0 _ b uf.m e] at G
          rw [repr_none M uf x0 G]
          rw [@if_neg _ (M.elt_eq _ _) e]
          exact ((pathlen_zero M uf x0).mp (repr_none M uf x0 G)).symm

theorem pathlen_gt_merge :
    ∀ uf a b x y,
    repr M uf x = repr M uf y →
    pathlen M uf x > pathlen M uf y →
    pathlen M (merge M uf a b) x > pathlen M (merge M uf a b) y := by
  intro uf a b x y H H0
  rw [pathlen_merge, pathlen_merge]
  by_cases n : repr M uf a = repr M uf b
  · rw [@if_pos _ (M.elt_eq _ _) n, @if_pos _ (M.elt_eq _ _) n]; exact H0
  · rw [@if_neg _ (M.elt_eq _ _) n, @if_neg _ (M.elt_eq _ _) n]
    rw [H]
    by_cases e : repr M uf y = repr M uf a
    · rw [@if_pos _ (M.elt_eq _ _) e, @if_pos _ (M.elt_eq _ _) e]; omega
    · rw [@if_neg _ (M.elt_eq _ _) e, @if_neg _ (M.elt_eq _ _) e]; exact H0

/- Path compression -/

section COMPRESS

variable (uf : t M)
variable (a b : elt M)
variable (a_diff_b : a ≠ b)
variable (a_repr_b : repr M uf a = b)

theorem compress_order :
    ∀ x y,
    order M (M.set a b uf.m) y x →
    order M uf.m y x ∨ (x = a ∧ y = b) := by
  intro x y
  unfold order
  by_cases e : x = a
  · subst e; rw [gsspec_eq]; intro h; cases h; exact Or.inr ⟨rfl, rfl⟩
  · rw [gsspec_ne M x a b uf.m e]; exact Or.inl

include a_diff_b a_repr_b in
theorem compress_Acc :
    ∀ x,
    Acc (order M uf.m) x → Acc (order M (M.set a b uf.m)) x := by
  intro x H
  induction H with
  | intro x _ H0 =>
    refine Acc.intro x (fun y H1 => ?_)
    rcases compress_order M uf a b x y H1 with A | ⟨A, B⟩
    · exact H0 y A
    · subst A B
      refine Acc.intro _ (fun z H2 => ?_)
      rcases compress_order M uf x _ _ z H2 with A | ⟨A, _⟩
      · have := repr_res_none M uf x
        rw [a_repr_b] at this
        unfold order at A
        rw [A] at this; cases this
      · exact absurd A.symm a_diff_b

include a_diff_b a_repr_b in
theorem compress_wf :
    WellFounded (order M (M.set a b uf.m)) :=
  ⟨fun x => compress_Acc M uf a b a_diff_b a_repr_b x (uf.mwf.apply x)⟩

def compress : t M := unionfind.mk (M.set a b uf.m) (compress_wf M uf a b a_diff_b a_repr_b)

theorem repr_compress :
    ∀ x, repr M (compress M uf a b a_diff_b a_repr_b) x = repr M uf x := by
  intro x
  induction x using (compress M uf a b a_diff_b a_repr_b).mwf.induction with
  | h x H =>
    rw [repr_unroll M (compress M uf a b a_diff_b a_repr_b)]
    cases G : M.get x (compress M uf a b a_diff_b a_repr_b).m with
    | some y =>
      simp only
      rw [H y G]
      change M.get x (M.set a b uf.m) = some y at G
      by_cases e : x = a
      · subst e; rw [gsspec_eq] at G; cases G
        rw [← a_repr_b]; exact repr_canonical M uf x
      · rw [gsspec_ne M x a b uf.m e] at G
        exact (repr_some M uf x y G).symm
    | none =>
      simp only
      change M.get x (M.set a b uf.m) = none at G
      by_cases e : x = a
      · subst e; rw [gsspec_eq] at G; cases G
      · rw [gsspec_ne M x a b uf.m e] at G
        exact (repr_none M uf x G).symm

end COMPRESS

/- Find with path compression -/

section FIND

variable (uf : t M)

/-- Lean: Rocq's `Program Fixpoint find_x {wf (order uf.(m)) a}` is a `WellFounded.fix` over
`uf.mwf`, the obligations proved inline. -/
def find_x (a : elt M) :
    { r : elt M × t M // r.1 = repr M uf a ∧ ∀ x, repr M r.2 x = repr M uf x } :=
  WellFounded.fix uf.mwf (C := fun a =>
      { r : elt M × t M // r.1 = repr M uf a ∧ ∀ x, repr M r.2 x = repr M uf x })
    (fun a find_x =>
      match h : M.get a uf.m with
      | some a' =>
        match find_x a' h with
        | ⟨(b, uf'), A, B⟩ =>
          have A : b = repr M uf a' := A
          have B : ∀ x, repr M uf' x = repr M uf x := B
          have D : a ≠ b := by
            have := repr_some_diff M uf a a' h; rw [← A] at this; exact this
          have R : repr M uf' a = b := by
            rw [B a, A]; exact repr_some M uf a a' h
          ⟨(b, compress M uf' a b D R),
            by
              refine ⟨?_, fun x => ?_⟩
              · show b = repr M uf a
                rw [A]; exact (repr_some M uf a a' h).symm
              · show repr M (compress M uf' a b D R) x = repr M uf x
                rw [repr_compress]; exact B x⟩
      | none => ⟨(a, uf), (repr_none M uf a h).symm, fun _ => rfl⟩)
    a

def find (a : elt M) : elt M × t M := (find_x M uf a).1

theorem find_repr :
    ∀ a, (find M uf a).1 = repr M uf a := by
  intro a; exact (find_x M uf a).2.1

theorem find_unchanged :
    ∀ a x, repr M (find M uf a).2 x = repr M uf x := by
  intro a x; exact (find_x M uf a).2.2 x

theorem sameclass_find_1 :
    ∀ a x y, sameclass M (find M uf a).2 x y ↔ sameclass M uf x y := by
  intro a x y
  unfold sameclass
  rw [find_unchanged, find_unchanged]

theorem sameclass_find_2 :
    ∀ a, sameclass M uf a (find M uf a).1 := by
  intro a
  rw [find_repr]; exact sameclass_repr M uf a

theorem sameclass_find_3 :
    ∀ a, sameclass M (find M uf a).2 a (find M uf a).1 := by
  intro a
  rw [sameclass_find_1]; exact sameclass_find_2 M uf a

end FIND

/-- Lean: Rocq's `UF(M) : UNIONFIND` (CONVENTIONS §5). -/
def instUNIONFIND : UNIONFIND where
  elt := elt M
  elt_eq := elt_eq M
  t := t M
  repr := repr M
  repr_canonical := repr_canonical M
  sameclass := sameclass M
  sameclass_def := fun _ _ _ => Iff.rfl
  sameclass_refl := sameclass_refl M
  sameclass_sym := sameclass_sym M
  sameclass_trans := sameclass_trans M
  sameclass_repr := sameclass_repr M
  empty := empty M
  repr_empty := repr_empty M
  sameclass_empty := sameclass_empty M
  find := find M
  find_repr := find_repr M
  find_unchanged := find_unchanged M
  sameclass_find_1 := sameclass_find_1 M
  sameclass_find_2 := sameclass_find_2 M
  sameclass_find_3 := sameclass_find_3 M
  union := union M
  repr_union_1 := repr_union_1 M
  repr_union_2 := repr_union_2 M
  repr_union_3 := repr_union_3 M
  sameclass_union_1 := sameclass_union_1 M
  sameclass_union_2 := sameclass_union_2 M
  sameclass_union_3 := sameclass_union_3 M
  merge := merge M
  repr_merge := repr_merge M
  sameclass_merge := sameclass_merge M
  path_ord := path_ord M
  path_ord_wellfounded := path_ord_wellfounded M
  path_ord_canonical := path_ord_canonical M
  path_ord_merge_1 := path_ord_merge_1 M
  path_ord_merge_2 := path_ord_merge_2 M
  pathlen := pathlen M
  pathlen_zero := pathlen_zero M
  pathlen_merge := pathlen_merge M
  pathlen_gt_merge := pathlen_gt_merge M

end

end UF

end CompCert.UnionFind

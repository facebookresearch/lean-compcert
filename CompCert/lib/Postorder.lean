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
import CompCert.lib.Maps
import CompCert.lib.Iteration
import CompCert.lean.support.MapsPositive

-- Lean port of CompCert 3.17 lib/Postorder.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Postorder

/-! Postorder numbering of a directed graph. -/

-- Rocq: From Coq Require Import Wellfounded Permutation Mergesort.
-- Rocq: Require Import Coqlib Maps Iteration.
open CompCert.Coqlib CompCert.Maps CompCert.Iteration

/-! The graph is presented as a finite map from nodes (of type `positive`)
  to the lists of their successors. -/

abbrev node : Type := positive

abbrev graph : Type := PTree.t (List node)

/-! A sorting function over lists of positives.  While not necessary for
  correctness, we process the successors of a node in increasing order.
  This preserves more of the shape of the original graph and is good for
  our CFG linearization heuristic. -/

namespace PositiveOrd
  abbrev t := positive
  def leb (x y : t) : Bool := if y < x then false else true
/-  Infix "<=?" := leb (at level 35). -/
  theorem leb_total : ∀ x y, leb x y = true ∨ leb y x = true := by
    intro x y
    unfold leb
    by_cases h : y < x
    · right; rw [if_neg (by intro h'; exact Nat.lt_asymm h h')]
    · left; rw [if_neg h]
end PositiveOrd

/-! Lean: `Module Sort := Mergesort.Sort(PositiveOrd)` (Rocq standard library). The Rocq text uses
only `Sort.sort`, here `Sort_.sort` (`Sort` is a Lean keyword), an insertion sort for the order
`PositiveOrd.leb`: both sort the list for a total order, so both return the same list (the
sorted permutation is unique), and the insertion sort is the port's executable code
(ADAPTATIONS.md). -/
namespace Sort_

-- Lean: inserts `x` before the first element `y` with `PositiveOrd.leb x y`.
private def insert (x : positive) : List positive → List positive
  | [] => [x]
  | y :: ys => if PositiveOrd.leb x y then x :: y :: ys else y :: insert x ys

def sort : List positive → List positive
  | [] => []
  | x :: xs => insert x (sort xs)

-- Lean: the part of `Sort.Permuted_sort` used by `In_sort`.
private theorem mem_sort (x : positive) (l : List positive) : x ∈ sort l ↔ x ∈ l := by
  have hins : ∀ (a y : positive) (ys : List positive), y ∈ insert a ys ↔ y = a ∨ y ∈ ys := by
    intro a y ys
    induction ys with
    | nil => simp [insert]
    | cons z zs ih =>
      simp only [insert]
      split <;> simp [ih, or_left_comm]
  induction l with
  | nil => simp [sort]
  | cons y ys ih => simp [sort, hins, ih]

end Sort_

/-! The traversal is presented as an iteration that modifies the following state. -/

structure state : Type where
  mkstate ::
  gr : graph                    /- current graph, without already-visited nodes -/
  wrk : List (node × List node) /- worklist -/
  map : PTree.t positive        /- current mapping node -> postorder number -/
  next : positive               /- number to use for next numbering -/

def init_state (g : graph) (root : node) : state :=
  match PTree.get root g with
  | some succs =>
     { gr := PTree.remove root g,
       wrk := [(root, Sort_.sort succs)],
       map := PTree.empty,
       next := 1 }
  | none =>
     { gr := g,
       wrk := [],
       map := PTree.empty,
       next := 1 }

def transition (s : state) : PTree.t positive ⊕ state :=
  match s.wrk with
  | [] =>                               /- empty worklist, we are done -/
      .inl s.map
  | (x, []) :: l =>                     /- all successors of `x` are numbered; number `x` itself -/
      .inr { gr := s.gr,
             wrk := l,
             map := PTree.set x s.next s.map,
             next := s.next + 1 }
  | (x, y :: succs_x) :: l =>           /- consider `y`, the next unnumbered successor of `x` -/
      match PTree.get y s.gr with
      | none =>                         /- `y` is already numbered: discard from worklist -/
          .inr { gr := s.gr,
                 wrk := (x, succs_x) :: l,
                 map := s.map,
                 next := s.next }
      | some succs_y =>                 /- push `y` on the worklist -/
          .inr { gr := PTree.remove y s.gr,
                 wrk := (y, Sort_.sort succs_y) :: (x, succs_x) :: l,
                 map := s.map,
                 next := s.next }

section POSTORDER

variable (ginit : graph)
variable (root : node)

inductive invariant (s : state) : Prop where
  | Invariant
    /- current graph is a subset of ginit -/
    (SUB : ∀ x y, PTree.get x s.gr = some y → PTree.get x ginit = some y)
    /- root is not in current graph -/
    (ROOT : PTree.get root s.gr = none)
    /- mapped nodes have their numbers below next -/
    (BELOW : ∀ x y, PTree.get x s.map = some y → Plt y s.next)
    /- mapping is injective -/
    (INJ : ∀ x1 x2 y, PTree.get x1 s.map = some y → PTree.get x2 s.map = some y → x1 = x2)
    /- nodes not yet visited have no number -/
    (REM : ∀ x y, PTree.get x s.gr = some y → PTree.get x s.map = none)
    /- black nodes have no white son -/
    (COLOR : ∀ x succs n y,
            PTree.get x ginit = some succs → PTree.get x s.map = some n →
            y ∈ succs → PTree.get y s.gr = none)
    /- worklist is well-formed -/
    (WKLIST : ∀ x l, (x, l) ∈ s.wrk →
             PTree.get x s.gr = none ∧
             ∃ l', PTree.get x ginit = some l'
                    ∧ ∀ y, y ∈ l' → ¬ y ∈ l → PTree.get y s.gr = none)
    /- all grey nodes are on the worklist -/
    (GREY : ∀ x, PTree.get x ginit ≠ none → PTree.get x s.gr = none → PTree.get x s.map = none →
           ∃ l, (x, l) ∈ s.wrk) :
    invariant s

inductive postcondition (map : PTree.t positive) : Prop where
  | Postcondition
    (INJ : ∀ x1 x2 y, PTree.get x1 map = some y → PTree.get x2 map = some y → x1 = x2)
    (ROOT : PTree.get root ginit ≠ none → PTree.get root map ≠ none)
    (SUCCS : ∀ x succs y, PTree.get x ginit = some succs → PTree.get x map ≠ none → y ∈ succs →
      PTree.get y ginit ≠ none → PTree.get y map ≠ none) :
    postcondition map

theorem In_sort :
    ∀ x l, x ∈ l ↔ x ∈ Sort_.sort l := by
  intro x l; exact (Sort_.mem_sort x l).symm

theorem transition_spec :
    ∀ s, invariant ginit root s →
    match transition s with | .inr s' => invariant ginit root s' | .inl m => postcondition ginit root m := by
  intro s H
  obtain ⟨SUB, ROOT, BELOW, INJ, REM, COLOR, WKLIST, GREY⟩ := H
  unfold transition
  match hw : s.wrk with
  | [] =>
    /- finished -/
    simp only
    refine ⟨INJ, fun h1 h2 => ?_, fun x succs y h1 h2 h3 h4 h5 => ?_⟩
    · obtain ⟨l, hl⟩ := GREY root h1 ROOT h2
      rw [hw] at hl; cases hl
    · cases hx : PTree.get x s.map with
      | none => exact h2 hx
      | some n =>
        obtain ⟨l, hl⟩ := GREY y h4 (COLOR x succs n y h1 hx h3) h5
        rw [hw] at hl; cases hl
  | (x, []) :: l =>
    /- all children of x were traversed -/
    simp only
    have hxw : (x, []) ∈ s.wrk := by rw [hw]; exact List.mem_cons_self
    obtain ⟨A, l', B, C⟩ := WKLIST x [] hxw
    have hxpos : 0 < x := PTree.get_pos B
    refine ⟨SUB, ROOT, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · /- below -/
      intro x0 y h
      simp only at h ⊢
      by_cases e : x0 = x
      · subst e; rw [PTree.gss _ hxpos] at h; cases h; extlia
      · rw [PTree.gso _ _ _ _ e] at h; have := BELOW x0 y h
        extlia
    · /- inj -/
      intro x1 x2 y h1 h2
      simp only at h1 h2
      by_cases e1 : x1 = x <;> by_cases e2 : x2 = x
      · rw [e1, e2]
      · subst e1; rw [PTree.gss _ hxpos] at h1; cases h1
        rw [PTree.gso _ _ _ _ e2] at h2
        exact absurd (BELOW x2 _ h2) (Plt_strict _)
      · subst e2; rw [PTree.gss _ hxpos] at h2; cases h2
        rw [PTree.gso _ _ _ _ e1] at h1
        exact absurd (BELOW x1 _ h1) (Plt_strict _)
      · rw [PTree.gso _ _ _ _ e1] at h1; rw [PTree.gso _ _ _ _ e2] at h2
        exact INJ x1 x2 y h1 h2
    · /- rem -/
      intro x0 y h
      simp only at h ⊢
      have e : x0 ≠ x := by intro e; subst e; rw [A] at h; cases h
      rw [PTree.gso _ _ _ _ e]; exact REM x0 y h
    · /- color -/
      intro x0 succs n y h1 h2 h3
      simp only at h2 ⊢
      by_cases e : x0 = x
      · subst e
        rw [B] at h1; cases h1
        exact C y h3 (List.not_mem_nil)
      · rw [PTree.gso _ _ _ _ e] at h2; exact COLOR x0 succs n y h1 h2 h3
    · /- wklist -/
      intro x0 l0 h
      exact WKLIST x0 l0 (by rw [hw]; exact List.mem_cons_of_mem _ h)
    · /- grey -/
      intro x0 h1 h2 h3
      simp only at h2 h3
      have e : x0 ≠ x := by intro e; subst e; rw [PTree.gss _ hxpos] at h3; cases h3
      rw [PTree.gso _ _ _ _ e] at h3
      obtain ⟨l1, hl1⟩ := GREY x0 h1 h2 h3
      rw [hw] at hl1
      rcases List.mem_cons.mp hl1 with h4 | h4
      · cases h4; exact absurd rfl e
      · exact ⟨l1, h4⟩
  | (x, y :: succ_x) :: l =>
    /- children y needs traversing -/
    simp only
    have hxw : (x, y :: succ_x) ∈ s.wrk := by rw [hw]; exact List.mem_cons_self
    match hy : PTree.get y s.gr with
    | some succs_y =>
      /- y has children -/
      simp only
      have hyinit := SUB y succs_y hy
      refine ⟨?_, ?_, BELOW, INJ, ?_, ?_, ?_, ?_⟩
      · /- sub -/
        intro x0 y0 h
        simp only at h
        rw [PTree.grspec] at h
        by_cases e : x0 = y
        · rw [if_pos e] at h; cases h
        · rw [if_neg e] at h; exact SUB x0 y0 h
      · /- root -/
        simp only
        rw [PTree.gro _ _ _ (by intro e; subst e; rw [ROOT] at hy; cases hy)]; exact ROOT
      · /- rem -/
        intro x0 y0 h
        simp only at h
        rw [PTree.grspec] at h
        by_cases e : x0 = y
        · rw [if_pos e] at h; cases h
        · rw [if_neg e] at h; exact REM x0 y0 h
      · /- color -/
        intro x0 succs n y0 h1 h2 h3
        simp only
        rw [PTree.grspec]
        by_cases e : y0 = y
        · rw [if_pos e]
        · rw [if_neg e]; exact COLOR x0 succs n y0 h1 h2 h3
      · /- wklist -/
        intro x0 l0 h
        simp only at h ⊢
        rcases List.mem_cons.mp h with h | h
        · cases h
          refine ⟨PTree.grs _ _, succs_y, hyinit, fun y0 h1 h2 => ?_⟩
          exact absurd ((In_sort y0 succs_y).mp h1) h2
        rcases List.mem_cons.mp h with h | h
        · cases h
          obtain ⟨A, l', B, C⟩ := WKLIST x (y :: succ_x) hxw
          refine ⟨?_, l', B, fun y0 h1 h2 => ?_⟩
          · rw [PTree.grspec]; split
            · rfl
            · exact A
          · rw [PTree.grspec]
            by_cases e : y0 = y
            · rw [if_pos e]
            · rw [if_neg e]
              exact C y0 h1 (by
                intro h3; rcases List.mem_cons.mp h3 with h3 | h3
                · exact e h3
                · exact h2 h3)
        · obtain ⟨A, l', B, C⟩ := WKLIST x0 l0 (by rw [hw]; exact List.mem_cons_of_mem _ h)
          refine ⟨?_, l', B, fun y0 h1 h2 => ?_⟩
          · rw [PTree.grspec]; split
            · rfl
            · exact A
          · rw [PTree.grspec]; split
            · rfl
            · exact C y0 h1 h2
      · /- grey -/
        intro x0 h1 h2 h3
        simp only at h2 h3 ⊢
        rw [PTree.grspec] at h2
        by_cases e : x0 = y
        · subst e
          exact ⟨Sort_.sort succs_y, List.mem_cons_self⟩
        · rw [if_neg e] at h2
          obtain ⟨l1, A⟩ := GREY x0 h1 h2 h3
          rw [hw] at A
          rcases List.mem_cons.mp A with A | A
          · cases A; exact ⟨succ_x, List.mem_cons_of_mem _ List.mem_cons_self⟩
          · exact ⟨l1, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ A)⟩
    | none =>
      /- y has no children -/
      simp only
      refine ⟨SUB, ROOT, BELOW, INJ, REM, COLOR, ?_, ?_⟩
      · /- wklist -/
        intro x0 l0 h
        simp only at h
        rcases List.mem_cons.mp h with h | h
        · cases h
          obtain ⟨A, l', B, C⟩ := WKLIST x (y :: succ_x) hxw
          refine ⟨A, l', B, fun y0 h1 h2 => ?_⟩
          by_cases e : y = y0
          · subst e; exact hy
          · exact C y0 h1 (by
              intro h3; rcases List.mem_cons.mp h3 with h3 | h3
              · exact e h3.symm
              · exact h2 h3)
        · exact WKLIST x0 l0 (by rw [hw]; exact List.mem_cons_of_mem _ h)
      · /- grey -/
        intro x0 h1 h2 h3
        obtain ⟨l1, A⟩ := GREY x0 h1 h2 h3
        rw [hw] at A
        simp only
        rcases List.mem_cons.mp A with A | A
        · cases A; exact ⟨succ_x, List.mem_cons_self⟩
        · exact ⟨l1, List.mem_cons_of_mem _ A⟩

theorem initial_state_spec :
    invariant ginit root (init_state ginit root) := by
  unfold init_state
  match h : PTree.get root ginit with
  | some succs =>
    /- root has succs -/
    simp only
    refine ⟨?_, PTree.grs _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · /- sub -/
      intro x y H
      simp only at H
      rw [PTree.grspec] at H
      by_cases e : x = root
      · rw [if_pos e] at H; cases H
      · rw [if_neg e] at H; exact H
    · /- below -/
      intro x y H; simp only [PTree.gempty] at H; cases H
    · /- inj -/
      intro x1 x2 y H; simp only [PTree.gempty] at H; cases H
    · /- rem -/
      intro x y _; exact PTree.gempty _
    · /- color -/
      intro x succs0 n y _ H0; simp only [PTree.gempty] at H0; cases H0
    · /- wklist -/
      intro x l H
      simp only [List.mem_singleton, Prod.mk.injEq] at H
      obtain ⟨rfl, rfl⟩ := H
      refine ⟨PTree.grs _ _, succs, h, fun y H1 H2 => ?_⟩
      exact absurd ((In_sort y succs).mp H1) H2
    · /- grey -/
      intro x H H0 _
      simp only at H0
      rw [PTree.grspec] at H0
      by_cases e : x = root
      · subst e; exact ⟨Sort_.sort succs, List.mem_singleton.mpr rfl⟩
      · rw [if_neg e] at H0; exact absurd H0 H
  | none =>
    /- root has no succs -/
    simp only
    refine ⟨fun x y H => H, h, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · /- below -/
      intro x y H; simp only [PTree.gempty] at H; cases H
    · /- inj -/
      intro x1 x2 y H; simp only [PTree.gempty] at H; cases H
    · /- rem -/
      intro x y _; exact PTree.gempty _
    · /- color -/
      intro x succs0 n y _ H0; simp only [PTree.gempty] at H0; cases H0
    · /- wklist -/
      intro x l H; cases H
    · /- grey -/
      intro x H H0 _; exact absurd H0 H

/-! Termination criterion. -/

def size_worklist : List (positive × List positive) → Nat
  | [] => 0
  | (_, succs) :: w' => (succs.length + 1) + size_worklist w'

def lt_state (s1 s2 : state) : Prop :=
  lex_ord (· < ·) (· < ·) (PTree_Properties.cardinal s1.gr, size_worklist s1.wrk)
                          (PTree_Properties.cardinal s2.gr, size_worklist s2.wrk)

theorem lt_state_wf : WellFounded lt_state := by
  have := wf_lex_ord (ordA := ((· < ·) : Nat → Nat → Prop)) (ordB := ((· < ·) : Nat → Nat → Prop))
    Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  exact InvImage.wf (fun s : state => (PTree_Properties.cardinal s.gr, size_worklist s.wrk)) this

theorem transition_decreases :
    ∀ s s', transition s = .inr s' → lt_state s' s := by
  intro s s' H
  unfold transition at H
  unfold lt_state
  match hw : s.wrk with
  | [] => rw [hw] at H; cases H
  | (x, []) :: l =>
    rw [hw] at H; cases H
    exact lex_ord_right _ _ _ (by simp only [size_worklist, List.length_nil]; omega)
  | (x, y :: succs) :: l =>
    rw [hw] at H
    simp only at H
    match hy : PTree.get y s.gr with
    | some succs' =>
      rw [hy] at H; cases H
      exact lex_ord_left _ _ _ _ (PTree_Properties.cardinal_remove y s.gr succs' hy)
    | none =>
      rw [hy] at H; cases H
      exact lex_ord_right _ _ _ (by simp only [size_worklist, List.length_cons]; omega)

end POSTORDER

def postorder (g : graph) (root : node) : PTree.t positive :=
  WfIter.iterate transition lt_state lt_state_wf transition_decreases (init_state g root)

-- Lean: `lex_ord` on `Nat × Nat` is Lean's lexicographic order (for `termination_by`).
private theorem lex_ord_prod_lex (p q : Nat × Nat) :
    lex_ord (· < ·) (· < ·) p q → Prod.Lex (· < ·) (· < ·) p q := by
  intro h
  cases h with
  | lex_ord_left _ _ _ _ h1 => exact Prod.Lex.left _ _ h1
  | lex_ord_right _ _ _ h1 => exact Prod.Lex.right _ h1

-- Lean: the executable loop of `postorder` (a tail-recursive iteration of `transition`), used by
-- the compiler instead of `WellFounded.fix` through the `@[csimp]` equation
-- `postorder_eq_postorder_loop` (the port's previous `Postorder.iterate`).
private def iterate_loop (s : state) : PTree.t positive :=
  match h : transition s with
  | .inl m => m
  | .inr s' => iterate_loop s'
termination_by (PTree_Properties.cardinal s.gr, size_worklist s.wrk)
decreasing_by
  exact lex_ord_prod_lex _ _ (transition_decreases s s' h)

private def postorder_loop (g : graph) (root : node) : PTree.t positive :=
  iterate_loop (init_state g root)

-- Lean: one unfolding of `WfIter.iterate` (Rocq's `unroll_Fix`).
private theorem wfiter_unroll {A B : Type} (step : A → B ⊕ A) (ord : A → A → Prop)
    (ord_wf : WellFounded ord) (step_decr : ∀ a a', step a = .inr a' → ord a' a) (a : A) :
    WfIter.iterate step ord ord_wf step_decr a =
      match step a with
      | .inl b => b
      | .inr a' => WfIter.iterate step ord ord_wf step_decr a' := by
  unfold WfIter.iterate
  rw [Wfsimpl.unroll_Fix]
  unfold WfIter.iterate_F
  rcases hs : WfIter.step_info step ord step_decr a with ⟨b, U⟩ | ⟨a', U, V⟩
  · simp only [U]
  · simp only [U]

private theorem iterate_eq_iterate_loop (s : state) :
    WfIter.iterate transition lt_state lt_state_wf transition_decreases s = iterate_loop s := by
  induction s using lt_state_wf.induction with
  | h s ih =>
    rw [wfiter_unroll, iterate_loop]
    split
    · next b h =>
      split
      · next m h' => rw [h] at h'; cases h'; rfl
      · next s'' h' => rw [h] at h'; cases h'
    · next s' h =>
      split
      · next m h' => rw [h] at h'; cases h'
      · next s'' h' =>
        rw [h] at h'; cases h'
        exact ih s' (transition_decreases s s' h)

@[csimp] private theorem postorder_eq_postorder_loop : @postorder = @postorder_loop := by
  funext g root
  exact iterate_eq_iterate_loop (init_state g root)

inductive reachable (g : graph) (root : positive) : positive → Prop where
  | reachable_root :
      reachable g root root
  | reachable_succ {x succs y} :
      reachable g root x → PTree.get x g = some succs → y ∈ succs →
      reachable g root y

theorem postorder_correct :
    ∀ g root,
    let m := postorder g root
    (∀ x1 x2 y, PTree.get x1 m = some y → PTree.get x2 m = some y → x1 = x2)
    ∧ (∀ x, reachable g root x → PTree.get x g ≠ none → PTree.get x m ≠ none) := by
  intro g root m
  have H : postcondition g root m := by
    show postcondition g root (postorder g root)
    unfold postorder
    refine WfIter.iterate_prop _ _ _ _ (invariant g root) (postcondition g root)
      (fun s hs => ?_) _ (initial_state_spec g root)
    have h := transition_spec g root s hs
    revert h
    cases transition s <;> exact id
  obtain ⟨INJ, ROOT, SUCCS⟩ := H
  refine ⟨INJ, fun x hr => ?_⟩
  induction hr with
  | reachable_root =>
    /- root case -/
    exact ROOT
  | reachable_succ _ hx hy IH =>
    /- succ case -/
    intro h
    exact SUCCS _ _ _ hx (IH (by rw [hx]; simp)) hy h

end CompCert.Postorder

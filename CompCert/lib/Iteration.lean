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

import CompCert.lib.Axioms
import CompCert.lib.Coqlib
import CompCert.lib.Wfsimpl

-- Lean port of CompCert 3.17 lib/Iteration.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Iteration

/-! Bounded and unbounded iterators -/

-- Rocq: Require Import Axioms.
-- Rocq: Require Import Coqlib.
-- Rocq: Require Import Wfsimpl.
open CompCert.Axioms CompCert.Coqlib CompCert.Wfsimpl

-- Rocq: Set Asymmetric Patterns.

/-! This modules defines several Coq encodings of a general "while" loop.
  The loop is presented in functional style as the iteration
  of a `step` function of type `A -> B + A`:
<<
        let rec iterate step a =
          match step a with
          | inl b -> b
          | inr a' -> iterate step a'
>>
  This iteration cannot be defined directly in Coq using `Fixpoint`,
  because Coq is a logic of total functions, and therefore we must
  guarantee termination of the loop. -/

/-! # Terminating iteration -/

/-! We first implement the case where termination is guaranteed because
  the current state `a` decreases at each iteration. -/

namespace WfIter

section ITERATION

variable {A B : Type}
variable (step : A → B ⊕ A)
variable (ord : A → A → Prop)
variable (ord_wf : WellFounded ord)
variable (step_decr : ∀ a a', step a = .inr a' → ord a' a)

include step_decr in
def step_info (a : A) : {b // step a = .inl b} ⊕ {a' // step a = .inr a' ∧ ord a' a} :=
  match h : step a with
  | .inl b => .inl ⟨b, rfl⟩
  | .inr a' => .inr ⟨a', rfl, step_decr a a' h⟩

def iterate_F (a : A) (rec : ∀ a', ord a' a → B) : B :=
  match step_info step ord step_decr a with
  | .inl ⟨b, _⟩ => b
  | .inr ⟨a', _, Q⟩ => rec a' Q

def iterate (a : A) : B := Fix ord_wf (iterate_F step ord step_decr) a

/-! We now prove an invariance property `iterate_prop`, similar to the Hoare
  logic rule for "while" loops. -/

variable (P : A → Prop)
variable (Q : B → Prop)

variable (step_prop :
  ∀ a : A, P a →
  match step a with | .inl b => Q b | .inr a' => P a')

include step_prop in
theorem iterate_prop :
    ∀ a, P a → Q (iterate step ord ord_wf step_decr a) := by
  intro a0
  induction a0 using ord_wf.induction with
  | h x ih =>
    intro hx
    unfold iterate; rw [unroll_Fix]
    unfold iterate_F
    have hp := step_prop x hx
    rcases hs : step_info step ord step_decr x with ⟨b, U⟩ | ⟨a', U, V⟩
    · simp only
      rw [U] at hp; exact hp
    · simp only
      rw [U] at hp
      exact ih a' V hp

end ITERATION

end WfIter

/-! # Bounded iteration -/

/-! The presentation of iteration shown above is predicated on the existence
  of a well-founded ordering that decreases at each step of the iteration.
  In several parts of the CompCert development, it is very painful to define
  such a well-founded ordering and to prove decrease, even though we know our
  iterations always terminate.

  In the presentation below, we choose instead to bound the number of iterations
  by an arbitrary constant.  `iterate` then becomes a function that can fail,
  of type `A -> option B`.  The `None` result denotes failure to reach
  a result in the number of iterations prescribed, or, in other terms,
  failure to find a solution to the dataflow problem.  The compiler
  passes that exploit dataflow analysis (the `Constprop`, `CSE` and
  `Allocation` passes) will, in this case, either fail (`Allocation`)
  or turn off the optimization pass (`Constprop` and `CSE`).

  Since we know (informally) that our computations terminate, we can
  take a very large constant as the maximal number of iterations.
  Failure will therefore never happen in practice, but of
  course our proofs also cover the failure case and show that
  nothing bad happens in this hypothetical case either. -/

namespace PrimIter

section ITERATION

variable {A B : Type}
variable (step : A → B ⊕ A)

def num_iterations : positive := 1000000000000

/-- The simple definition of bounded iteration is:
<<
Fixpoint iterate (niter: nat) (a: A) {struct niter} : option B :=
  match niter with
  | O => None
  | S niter' =>
      match step a with
      | inl b => b
      | inr a' => iterate niter' a'
      end
  end.
>>
  This function is structural recursive over the parameter `niter`
  (number of iterations), represented here as a Peano integer (type `nat`).
  However, we want to use very large values of `niter`.  As Peano integers,
  these values would be much too large to fit in memory.  Therefore,
  we must express iteration counts as a binary integer (type `positive`).
  However, Peano induction over type `positive` is not structural recursion,
  so we cannot define `iterate` as a Coq fixpoint and must use
  Noetherian recursion instead. -/
-- Lean: Rocq's `match peq x xH with left EQ => None | right NOTEQ => ...` and `Pos.pred x` are
-- `if x ≤ 1` and `x - 1` (`positive = Nat`): the key `0`, which is not a `positive`, also gives
-- `None`, as in Coqlib's `positive_rec`.
def iter_step (x : positive)
    (next : ∀ y, Plt y x → A → Option B)
    (s : A) : Option B :=
  if EQ : x ≤ 1 then none
  else
    match step s with
    | .inl res => some res
    | .inr s' => next (x - 1) (Ppred_Plt x (by extlia) (by extlia)) s'

def iter : positive → A → Option B := Fix Plt_wf (iter_step step)

-- Lean: the executable loop for `iter` (tail recursive, no closure per step), used by the
-- compiler instead of `Fix` through the `@[csimp]` equation `iter_eq_iter_loop`.
private def iter_loop : positive → A → Option B
  | 0, _ => none
  | 1, _ => none
  | n + 2, s =>
    match step s with
    | .inl res => some res
    | .inr s' => iter_loop (n + 1) s'

-- Lean: `iter` computes as the loop `iter_loop` (compiler replacement, proved).
@[csimp] private theorem iter_eq_iter_loop : @iter = @iter_loop := by
  funext A B step x s
  induction x generalizing s with
  | zero => rw [iter, unroll_Fix]; simp [iter_step, iter_loop]
  | succ n ih =>
    rw [iter, unroll_Fix]
    cases n with
    | zero => simp [iter_step, iter_loop]
    | succ m =>
      simp only [iter_step, iter_loop, show ¬ (m + 1 + 1 ≤ 1) by omega, dite_false]
      cases step s with
      | inl res => rfl
      | inr s' => exact ih s'

/-- The `iterate` function is defined as `iter` up to
    `num_iterations` through the loop. -/
def iterate : A → Option B := iter step num_iterations

/-! We now prove the invariance property `iterate_prop`. -/

variable (P : A → Prop)
variable (Q : B → Prop)

variable (step_prop :
  ∀ a : A, P a →
  match step a with | .inl b => Q b | .inr a' => P a')

include step_prop in
theorem iter_prop :
    ∀ n a b, P a → iter step n a = some b → Q b := by
  intro n
  induction n using Plt_wf.induction with
  | h x H =>
    intro a b H0 H1
    rw [iter, unroll_Fix] at H1
    unfold iter_step at H1
    by_cases hx : x ≤ 1
    · simp [hx] at H1
    · simp only [hx, dite_false] at H1
      have hp := step_prop a H0
      cases e : step a with
      | inl b' =>
        rw [e] at H1 hp; simp only [Option.some.injEq] at H1; subst H1; exact hp
      | inr a' =>
        rw [e] at H1 hp
        exact H (x - 1) (Ppred_Plt x (by extlia) (by extlia)) a' b hp H1

include step_prop in
theorem iterate_prop :
    ∀ a b, iterate step a = some b → P a → Q b := by
  intro a b H H0
  exact iter_prop step P Q step_prop num_iterations a b H0 H

end ITERATION

end PrimIter

/-! # General iteration -/

/- An implementation using classical logic and unbounded iteration,
  in the style of Yves Bertot's paper, "Extending the Calculus
  of Constructions with Tarski's fix-point theorem".

  As in the bounded case, the `iterate` function returns an option type.
  `None` means that iteration does not terminate.
  `Some b` means that iteration terminates with the result `b`. -/

-- Rocq: From Coq Require Import Classical ClassicalDescription.

namespace GenIter

section ITERATION

variable {A B : Type}
variable (step : A → B ⊕ A)

def B_le (x y : Option B) : Prop := x = none ∨ y = x
def F_le (x y : A → Option B) : Prop := ∀ a, B_le (x a) (y a)

def F_iter (next : A → Option B) (a : A) : Option B :=
  match step a with
  | .inl b => some b
  | .inr a' => next a'

theorem F_iter_monot :
    ∀ f g, F_le f g → F_le (F_iter step f) (F_iter step g) := by
  intro f g H a
  unfold F_iter
  cases step a with
  | inl b => exact Or.inr rfl
  | inr a' => exact H a'

def iter : Nat → A → Option B
  | 0 => (fun _ => none)
  | m + 1 => F_iter step (iter m)

theorem iter_monot :
    ∀ p q, p ≤ q → F_le (iter step p) (iter step q) := by
  intro p
  induction p with
  | zero => intro q _ a; exact Or.inl rfl
  | succ p IHp =>
    intro q h
    cases q with
    | zero => omega
    | succ q => exact F_iter_monot step _ _ (IHp q (by omega))

theorem iter_either :
    ∀ a,
    (∃ n, ∃ b, iter step n a = some b) ∨
    (∀ n, iter step n a = none) := by
  intro a
  by_cases H : ∀ n, iter step n a = none
  · exact Or.inr H
  · refine Or.inl ?_
    have ⟨n, D⟩ := Classical.not_forall.mp H
    refine ⟨n, ?_⟩
    cases e : iter step n a with
    | none => exact absurd e D
    | some b => exact ⟨b, rfl⟩

def converges_to (a : A) (b : Option B) : Prop :=
  ∃ n, ∀ m, n ≤ m → iter step m a = b

theorem converges_to_Some :
    ∀ a n b, iter step n a = some b → converges_to step a (some b) := by
  intro a n b H
  refine ⟨n, fun m hm => ?_⟩
  have H1 : B_le (iter step n a) (iter step m a) := iter_monot step n m hm a
  rcases H1 with H1 | H1
  · rw [H] at H1; cases H1
  · rw [H1, H]

theorem converges_to_exists :
    ∀ a, ∃ b, converges_to step a b := by
  intro a
  rcases iter_either step a with ⟨n, b, EQ⟩ | H
  · exact ⟨some b, converges_to_Some step a n b EQ⟩
  · exact ⟨none, 0, fun m _ => H m⟩

theorem converges_to_unique :
    ∀ a b, converges_to step a b → ∀ b', converges_to step a b' → b = b' := by
  intro a b ⟨n, C⟩ b' ⟨n', C'⟩
  rw [← C (max n n') (Nat.le_max_left _ _), ← C' (max n n') (Nat.le_max_right _ _)]

/-- Lean: Rocq's `exists! b, P b` is written out (Lean core has no `∃!`). -/
theorem converges_to_exists_uniquely :
    ∀ a, ∃ b, converges_to step a b ∧ ∀ b', converges_to step a b' → b' = b := by
  intro a
  have ⟨b, CT⟩ := converges_to_exists step a
  exact ⟨b, CT, fun b' h => (converges_to_unique step a b CT b' h).symm⟩

/-- Lean: Rocq's `constructive_definite_description` is `Classical.choose` (hence
`noncomputable`, as Rocq's definition is not executable either). -/
noncomputable def iterate (a : A) : Option B :=
  Classical.choose (converges_to_exists_uniquely step a)

theorem converges_to_iterate :
    ∀ a b, converges_to step a b → iterate step a = b := by
  intro a b H
  unfold iterate
  have P := Classical.choose_spec (converges_to_exists_uniquely step a)
  exact converges_to_unique step a _ P.1 b H

theorem iterate_converges_to :
    ∀ a, converges_to step a (iterate step a) := by
  intro a
  exact (Classical.choose_spec (converges_to_exists_uniquely step a)).1

/-! Invariance property. -/

variable (P : A → Prop)
variable (Q : B → Prop)

variable (step_prop :
  ∀ a : A, P a →
  match step a with | .inl b => Q b | .inr a' => P a')

include step_prop in
theorem iter_prop :
    ∀ n a b, P a → iter step n a = some b → Q b := by
  intro n
  induction n with
  | zero => intro a b _ H1; cases H1
  | succ n IHn =>
    intro a b H H1
    simp only [iter, F_iter] at H1
    have hp := step_prop a H
    cases e : step a with
    | inl b' => rw [e] at H1 hp; cases H1; exact hp
    | inr a0 => rw [e] at H1 hp; exact IHn a0 b hp H1

include step_prop in
theorem iterate_prop :
    ∀ a b, iterate step a = some b → P a → Q b := by
  intro a b H H0
  have ⟨n, IT⟩ := iterate_converges_to step a
  rw [H] at IT
  exact iter_prop step P Q step_prop n a b H0 (IT n (Nat.le_refl _))

end ITERATION

end GenIter

end CompCert.Iteration

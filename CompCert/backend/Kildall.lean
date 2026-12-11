/- *********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- *********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.lib.Coqlib
import CompCert.lib.Iteration
import CompCert.lib.Maps
import CompCert.lib.Lattice
import CompCert.lib.Heaps
import CompCert.lean.support.MapsPositive

-- Lean port of CompCert 3.17 backend/Kildall.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Kildall

/-! Solvers for dataflow inequations. -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import Iteration.
-- Rocq: Require Import Maps.
-- Rocq: Require Import Lattice.
open CompCert.Coqlib CompCert.Iteration CompCert.Maps CompCert.Lattice

/- To avoid useless definitions of inductors in extracted code. -/
-- Rocq: Local Unset Elimination Schemes.
-- Rocq: Local Unset Case Analysis Schemes.

/-! A forward dataflow problem is a set of inequations of the form
- `X(s) >= transf n X(n)`
  if program point `s` is a successor of program point `n`
- `X(n) >= a`
  if `n` is an entry point and `a` its minimal approximation.

The unknowns are the `X(n)`, indexed by program points (e.g. nodes in the
CFG graph of a RTL function).  They range over a given ordered set that
represents static approximations of the program state at each point.
The `transf` function is the abstract transfer function: it computes an
approximation `transf n X(n)` of the program state after executing instruction
at point `n`, as a function of the approximation `X(n)` of the program state
before executing that instruction.

Symmetrically, a backward dataflow problem is a set of inequations of the form
- `X(n) >= transf s X(s)`
  if program point `s` is a successor of program point `n`
- `X(n) >= a`
  if `n` is an entry point and `a` its minimal approximation.

The only difference with a forward dataflow problem is that the transfer
function `transf` now computes the approximation before a program point `s`
from the approximation `X(s)` after point `s`.

This file defines three solvers for dataflow problems.  The first two
solve (optimally) forward and backward problems using Kildall's worklist
algorithm.  They assume that the unknowns range over a semi-lattice, that is,
an ordered type equipped with a least upper bound operation.

The last solver corresponds to propagation over extended basic blocks:
it returns approximate solutions of forward problems where the unknowns
range over any ordered type having a greatest element `top`.  It simply
sets `X(n) = top` for all merge points `n`, that is, program points having
several predecessors.  This solver is useful when least upper bounds of
approximations do not exist or are too expensive to compute. -/

/-! # Solving forward dataflow problems using Kildall's algorithm -/

/-! A forward dataflow solver has the following generic interface.
  Unknowns range over the type `L.t`, which is equipped with
  semi-lattice operations (see file `Lattice`). -/

set_option linter.unusedVariables false in
/-- Lean: `Module Type DATAFLOW_SOLVER` (CONVENTIONS §5); `Declare Module L: SEMILATTICE` is
the field `L`. Positivity premises (P3): `0 < s` in `fixpoint_solution`, `0 < ep` in
`fixpoint_entry` (the key `0` is never stored, ADAPTATIONS.md). -/
structure DATAFLOW_SOLVER : Type 1 where
  L : SEMILATTICE

  /-- `fixpoint successors transf ep ev` is the solver.
    It returns either an error or a mapping from program points to
    values of type `L.t` representing the solution.  `successors`
    is a finite map returning the list of successors of the given program
    point. `transf` is the transfer function, `ep` the entry point,
    and `ev` the minimal abstract value for `ep`. -/
  fixpoint :
    ∀ {A : Type} (code : PTree.t A) (successors : A → List positive)
           (transf : positive → L.t → L.t)
           (ep : positive) (ev : L.t),
    Option (PMap.t L.t)

  /-- The `fixpoint_solution` theorem shows that the returned solution,
    if any, satisfies the dataflow inequations. -/
  fixpoint_solution :
    ∀ {A : Type} (code : PTree.t A) successors transf ep ev res n instr s, 0 < s →
    fixpoint code successors transf ep ev = some res →
    (code ! n) = some instr → s ∈ successors instr →
    (∀ n, L.eq (transf n L.bot) L.bot) →
    L.ge (res !! s) (transf n (res !! n))

  /-- The `fixpoint_entry` theorem shows that the returned solution,
    if any, satisfies the additional constraint over the entry point. -/
  fixpoint_entry :
    ∀ {A : Type} (code : PTree.t A) successors transf ep ev res, 0 < ep →
    fixpoint code successors transf ep ev = some res →
    L.ge (res !! ep) ev

  /-- Finally, any property that is preserved by `L.lub` and `transf`
      and that holds for `L.bot` also holds for the results of
      the analysis. -/
  fixpoint_invariant :
    ∀ {A : Type} (code : PTree.t A) successors transf ep ev
           (P : L.t → Prop),
    P L.bot →
    (∀ x y, P x → P y → P (L.lub x y)) →
    (∀ pc instr x, (code ! pc) = some instr → P x → P (transf pc x)) →
    P ev →
    ∀ res pc,
    fixpoint code successors transf ep ev = some res →
    P (res !! pc)

/-! Kildall's algorithm manipulates worklists, which are sets of CFG nodes
  equipped with a ``pick next node to examine'' operation.
  The algorithm converges faster if the nodes are chosen in an order
  consistent with a reverse postorder traversal of the CFG.
  For now, we parameterize the dataflow solver over a module
  that implements sets of CFG nodes. -/

/-- Lean: `Module Type NODE_SET`. -/
structure NODE_SET : Type 1 where
  t : Type
  empty : t
  add : positive → t → t
  pick : t → Option (positive × t)
  all_nodes : ∀ {A : Type}, PTree.t A → t

  In : positive → t → Prop
  empty_spec :
    ∀ n, ¬In n empty
  add_spec :
    ∀ n n' s, In n' (add n s) ↔ n = n' ∨ In n' s
  pick_none :
    ∀ s n, pick s = none → ¬In n s
  pick_some :
    ∀ s n s', pick s = some (n, s') →
    ∀ n', In n' s ↔ n = n' ∨ In n' s'
  all_nodes_spec :
    ∀ {A : Type} (code : PTree.t A) n instr,
    (code ! n) = some instr → In n (all_nodes code)

/-! Reachability in a control-flow graph. -/

section REACHABLE

variable {A : Type} (code : PTree.t A) (successors : A → List positive)

/-- Lean: `reachable_left` has the positivity premise `0 < n2` (P3: the intermediate node is a
`positive` in Rocq; the solver never stores the key `0`). -/
inductive reachable : positive → positive → Prop where
  | reachable_refl {n} : reachable n n
  | reachable_left {n1 n2 n3 i} : 0 < n2 →
      (code ! n1) = some i → n2 ∈ successors i → reachable n2 n3 →
      reachable n1 n3

theorem reachable_ind
    {motive : ∀ (a b : positive), reachable code successors a b → Prop}
    (reachable_refl : ∀ {n}, motive n n .reachable_refl)
    (reachable_left : ∀ {n1 n2 n3 i} (h0 : 0 < n2) (h1 : (code ! n1) = some i)
      (h2 : n2 ∈ successors i) (h3 : reachable code successors n2 n3),
      motive n2 n3 h3 → motive n1 n3 (.reachable_left h0 h1 h2 h3)) :
    ∀ {a b} (h : reachable code successors a b), motive a b h :=
  fun h => @reachable.rec A code successors motive @reachable_refl @reachable_left _ _ h

theorem reachable_trans :
    ∀ n1 n2, reachable code successors n1 n2 → ∀ n3, reachable code successors n2 n3 →
      reachable code successors n1 n3 := by
  intro n1 n2 H
  induction H with
  | reachable_refl => intro n3 h; exact h
  | reachable_left h0 h1 h2 _ ih => intro n3 h; exact .reachable_left h0 h1 h2 (ih n3 h)

theorem reachable_right :
    ∀ n1 n2 n3 i, 0 < n3 →
    reachable code successors n1 n2 → (code ! n2) = some i → n3 ∈ successors i →
    reachable code successors n1 n3 := by
  intro n1 n2 n3 i h0 H H1 H2
  exact reachable_trans code successors n1 n2 H n3 (.reachable_left h0 H1 H2 .reachable_refl)

end REACHABLE

/-! We now define a generic solver for forward dataflow inequations
  that works over any semi-lattice structure. -/

namespace Dataflow_Solver

/-! Lean: the functor `Module Dataflow_Solver (LAT: SEMILATTICE) (NS: NODE_SET)` is a section
over `L : SEMILATTICE` (the functor argument `LAT`, named after Rocq's `Module L := LAT` so that
the text reads `L.ge`, `L.bot`) and `NS : NODE_SET` (CONVENTIONS §5). -/
section
variable (L : SEMILATTICE) (NS : NODE_SET)

-- Rocq: Module L := LAT.

section Kildall

variable {A : Type}
variable (code : PTree.t A)
variable (successors : A → List positive)
variable (transf : positive → L.t → L.t)

/-- The state of the iteration has three components:
- `aval`: A mapping from program points to values of type `L.t` representing
  the candidate solution found so far.
- `worklist`: A worklist of program points that remain to be considered.
- `visited`: A set of program points that were visited already
  (i.e. put on the worklist at some point in the past).

Only the first two components are computationally relevant.  The third
is a ghost variable used only for stating and proving invariants.
For this reason, `visited` is defined at sort `Prop` so that it is
erased during program extraction. -/
structure state : Type where
  mkstate ::
  aval : PTree.t L.t
  worklist : NS.t
  visited : positive → Prop

def abstr_value (n : positive) (s : state L NS) : L.t :=
  match PTree.get n s.aval with
  | none => L.bot
  | some v => v

/-! Kildall's algorithm, in pseudo-code, is as follows:
<<
    while worklist is not empty, do
        extract a node n from worklist
        compute out = transf n aval[n]
        for each successor s of n:
            compute in = lub aval[s] out
            if in <> aval[s]:
                aval[s] := in
                worklist := worklist union {s}
                visited := visited union {s}
            end if
        end for
    end while
    return aval
>> -/

/-- `propagate_succ` corresponds, in the pseudocode,
  to the body of the `for` loop iterating over all successors. -/
def propagate_succ (s : state L NS) (out : L.t) (n : positive) : state L NS :=
  match PTree.get n s.aval with
  | none =>
      { aval := PTree.set n out s.aval,
        worklist := NS.add n s.worklist,
        visited := fun p => p = n ∨ s.visited p }
  | some oldl =>
      let newl := L.lub oldl out
      if L.beq oldl newl
      then s
      else { aval := PTree.set n newl s.aval,
             worklist := NS.add n s.worklist,
             visited := fun p => p = n ∨ s.visited p }

/-- `propagate_succ_list` corresponds, in the pseudocode,
  to the `for` loop iterating over all successors. -/
def propagate_succ_list (s : state L NS) (out : L.t) : List positive → state L NS
  | [] => s
  | n :: rem => propagate_succ_list (propagate_succ L NS s out n) out rem

/-- `step` corresponds to the body of the outer `while` loop in the
  pseudocode. -/
def step (s : state L NS) : PMap.t L.t ⊕ state L NS :=
  match NS.pick s.worklist with
  | none =>
      .inl ⟨L.bot, s.aval⟩
  | some (n, rem) =>
      match (code ! n) with
      | none =>
          .inr { aval := s.aval, worklist := rem, visited := s.visited }
      | some instr =>
          .inr (propagate_succ_list L NS
                  { aval := s.aval, worklist := rem, visited := s.visited }
                  (transf n (abstr_value L NS n s))
                  (successors instr))

/-- The whole fixpoint computation is the iteration of `step` from
  an initial state. -/
def fixpoint_from (start : state L NS) : Option (PMap.t L.t) :=
  PrimIter.iterate (step L NS code successors transf) start

/-- There are several ways to build the initial state.  For forward
  dataflow analyses, the initial worklist is the function entry point,
  and the initial mapping sets the function entry point to the given
  abstract value, and leaves unset all other program points, which
  corresponds to `L.bot` initial abstract values. -/
def start_state (enode : positive) (eval : L.t) : state L NS :=
  { aval := PTree.set enode eval (PTree.empty : PTree.t L.t),
    worklist := NS.add enode NS.empty,
    visited := fun n => n = enode }

def fixpoint (enode : positive) (eval : L.t) :=
  fixpoint_from L NS code successors transf (start_state L NS enode eval)

/-- For backward analyses (viewed as forward analyses on the reversed CFG),
  the following two variants are more useful.  Both start with an
  empty initial mapping, where all program points start at `L.bot`.
  The first initializes the worklist with a given set of entry points
  in the reversed CFG.  (See the backward dataflow solver below for
  how this list is computed.)  The second start state construction
  initializes the worklist with all program points of the given CFG. -/
def start_state_nodeset (enodes : NS.t) : state L NS :=
  { aval := (PTree.empty : PTree.t L.t),
    worklist := enodes,
    visited := fun n => NS.In n enodes }

def fixpoint_nodeset (enodes : NS.t) :=
  fixpoint_from L NS code successors transf (start_state_nodeset L NS enodes)

def start_state_allnodes : state L NS :=
  { aval := (PTree.empty : PTree.t L.t),
    worklist := NS.all_nodes code,
    visited := fun n => ∃ instr, (code ! n) = some instr }

def fixpoint_allnodes :=
  fixpoint_from L NS code successors transf (start_state_allnodes L NS code)

/-! ## Characterization of the propagation functions -/

inductive optge : Option L.t → Option L.t → Prop where
  | optge_some {l l'} :
      L.ge l l' → optge (some l) (some l')
  | optge_none {ol} :
      optge ol none

theorem optge_refl : ∀ ol, optge L ol ol := by
  intro ol; cases ol with
  | none => exact .optge_none
  | some l => exact .optge_some (L.ge_refl _ _ (L.eq_refl _))

theorem optge_trans : ∀ ol1 ol2 ol3, optge L ol1 ol2 → optge L ol2 ol3 → optge L ol1 ol3 := by
  intro ol1 ol2 ol3 H H0
  cases H0 with
  | optge_none => exact .optge_none
  | optge_some h2 =>
    cases H with
    | optge_some h1 => exact .optge_some (L.ge_trans _ _ _ h1 h2)

theorem optge_abstr_value :
    ∀ (st st' : state L NS) n,
    optge L (PTree.get n st.aval) (PTree.get n st'.aval) →
    L.ge (abstr_value L NS n st) (abstr_value L NS n st') := by
  intro st st' n H
  unfold abstr_value
  cases h1 : PTree.get n st.aval <;> cases h2 : PTree.get n st'.aval <;> rw [h1, h2] at H
  · exact L.ge_bot _
  · cases H
  · exact L.ge_bot _
  · cases H with | optge_some h => exact h

-- Lean: `PTree.gsspec` for the solver's maps, also at the key `0` (never stored).
private theorem get_set_cases {B : Type} (s n : positive) (v : B) (m : PTree.t B) :
    PTree.get s (PTree.set n v m) = (if s = n ∧ 0 < n then some v else PTree.get s m) := by
  by_cases e : s = n
  · subst e
    by_cases h : 0 < s
    · rw [if_pos ⟨rfl, h⟩, PTree.gss _ h]
    · have : s = 0 := Nat.eq_zero_of_not_pos h
      subst this
      rw [if_neg (fun h' => h h'.2), CompCert.PTree.get_zero, CompCert.PTree.get_zero]
  · rw [if_neg (fun h => e h.1), PTree.gso _ _ _ _ e]

/-- Lean: `0 < n` (P3: at `n = 0` nothing is stored, the first conjunct fails). -/
theorem propagate_succ_charact :
    ∀ st out n, 0 < n →
    let st' := propagate_succ L NS st out n;
       optge L (PTree.get n st'.aval) (some out)
    ∧ (∀ s, n ≠ s → PTree.get s st'.aval = PTree.get s st.aval)
    ∧ (∀ s, optge L (PTree.get s st'.aval) (PTree.get s st.aval))
    ∧ (NS.In n st'.worklist ∨ PTree.get n st'.aval = PTree.get n st.aval)
    ∧ (∀ n', NS.In n' st.worklist → NS.In n' st'.worklist)
    ∧ (∀ n', NS.In n' st'.worklist → n' = n ∨ NS.In n' st.worklist)
    ∧ (∀ n', st.visited n' → st'.visited n')
    ∧ (∀ n', st'.visited n' → NS.In n' st'.worklist ∨ st.visited n')
    ∧ (∀ n', PTree.get n' st.aval = none → PTree.get n' st'.aval ≠ none → st'.visited n') := by
  intro st out n hn
  dsimp only
  unfold propagate_succ
  cases E : PTree.get n st.aval with
  | some v =>
    simp only
    by_cases B : L.beq v (L.lub v out) = true
    · /- already there, unchanged -/
      rw [if_pos B]
      refine ⟨?_, fun _ _ => rfl, fun s => optge_refl L _, Or.inr E, fun _ h => h,
        fun _ h => Or.inr h, fun _ h => h, fun _ h => Or.inr h, fun n' h1 h2 => absurd h1 h2⟩
      rw [E]
      exact .optge_some (L.ge_trans _ _ _ (L.ge_refl _ _ (L.beq_correct _ _ B))
        (L.ge_lub_right _ _))
    · /- already there, updated -/
      rw [if_neg B]
      refine ⟨?_, fun s h => ?_, fun s => ?_, ?_, fun n' h => ?_, fun n' h => ?_,
        fun n' h => Or.inr h, fun n' h => ?_, fun n' h1 h2 => ?_⟩
      · simp only; rw [PTree.gss _ hn]; exact .optge_some (L.ge_lub_right _ _)
      · simp only; rw [PTree.gso _ _ _ _ (Ne.symm h)]
      · simp only; rw [get_set_cases]
        by_cases e : s = n ∧ 0 < n
        · rw [if_pos e, e.1, E]; exact .optge_some (L.ge_lub_left _ _)
        · rw [if_neg e]; exact optge_refl L _
      · left; exact (NS.add_spec _ _ _).mpr (Or.inl rfl)
      · exact (NS.add_spec _ _ _).mpr (Or.inr h)
      · rcases (NS.add_spec _ _ _).mp h with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      · rcases h with h | h
        · subst h; exact Or.inl ((NS.add_spec _ _ _).mpr (Or.inl rfl))
        · exact Or.inr h
      · simp only at h2
        rw [get_set_cases] at h2
        by_cases e : n' = n ∧ 0 < n
        · exact Or.inl e.1
        · rw [if_neg e] at h2; exact absurd h1 h2
  | none =>
    /- not previously there, updated -/
    simp only
    refine ⟨?_, fun s h => ?_, fun s => ?_, ?_, fun n' h => ?_, fun n' h => ?_,
      fun n' h => Or.inr h, fun n' h => ?_, fun n' h1 h2 => ?_⟩
    · rw [PTree.gss _ hn]; exact optge_refl L _
    · rw [PTree.gso _ _ _ _ (Ne.symm h)]
    · rw [get_set_cases]
      by_cases e : s = n ∧ 0 < n
      · rw [if_pos e, e.1, E]; exact .optge_none
      · rw [if_neg e]; exact optge_refl L _
    · left; exact (NS.add_spec _ _ _).mpr (Or.inl rfl)
    · exact (NS.add_spec _ _ _).mpr (Or.inr h)
    · rcases (NS.add_spec _ _ _).mp h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · rcases h with h | h
      · subst h; exact Or.inl ((NS.add_spec _ _ _).mpr (Or.inl rfl))
      · exact Or.inr h
    · rw [get_set_cases] at h2
      by_cases e : n' = n ∧ 0 < n
      · exact Or.inl e.1
      · rw [if_neg e] at h2; exact absurd h1 h2

/-- Lean: `0 < n` in the first conjunct (P3). -/
theorem propagate_succ_list_charact :
    ∀ out l st,
    let st' := propagate_succ_list L NS st out l;
       (∀ n, n ∈ l → 0 < n → optge L (PTree.get n st'.aval) (some out))
    ∧ (∀ n, ¬ n ∈ l → PTree.get n st'.aval = PTree.get n st.aval)
    ∧ (∀ n, optge L (PTree.get n st'.aval) (PTree.get n st.aval))
    ∧ (∀ n, NS.In n st'.worklist ∨ PTree.get n st'.aval = PTree.get n st.aval)
    ∧ (∀ n', NS.In n' st.worklist → NS.In n' st'.worklist)
    ∧ (∀ n', NS.In n' st'.worklist → n' ∈ l ∨ NS.In n' st.worklist)
    ∧ (∀ n', st.visited n' → st'.visited n')
    ∧ (∀ n', st'.visited n' → NS.In n' st'.worklist ∨ st.visited n')
    ∧ (∀ n', PTree.get n' st.aval = none → PTree.get n' st'.aval ≠ none → st'.visited n') := by
  intro out l
  induction l with
  | nil =>
    intro st
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, fun _ => optge_refl L _,
      fun _ => Or.inr rfl, fun _ h => h, fun _ h => Or.inr h, fun _ h => h, fun _ h => Or.inr h,
      fun _ h1 h2 => absurd h1 h2⟩
  | cons a l IHl =>
    intro st
    simp only [propagate_succ_list]
    -- the positivity of `a` decides whether `propagate_succ` stores anything
    have A : ∀ s, optge L (PTree.get s (propagate_succ L NS st out a).aval)
        (PTree.get s st.aval) ∧
        (a ≠ s → PTree.get s (propagate_succ L NS st out a).aval = PTree.get s st.aval) ∧
        (NS.In a (propagate_succ L NS st out a).worklist ∨
          PTree.get a (propagate_succ L NS st out a).aval = PTree.get a st.aval) ∧
        (∀ n', NS.In n' st.worklist → NS.In n' (propagate_succ L NS st out a).worklist) ∧
        (∀ n', NS.In n' (propagate_succ L NS st out a).worklist → n' = a ∨ NS.In n' st.worklist) ∧
        (∀ n', st.visited n' → (propagate_succ L NS st out a).visited n') ∧
        (∀ n', (propagate_succ L NS st out a).visited n' →
          NS.In n' (propagate_succ L NS st out a).worklist ∨ st.visited n') ∧
        (∀ n', PTree.get n' st.aval = none →
          PTree.get n' (propagate_succ L NS st out a).aval ≠ none →
          (propagate_succ L NS st out a).visited n') := by
      intro s
      by_cases ha : 0 < a
      · obtain ⟨_, A2, A3, A4, A5, A6, A7, A8, A9⟩ := propagate_succ_charact L NS st out a ha
        exact ⟨A3 s, A2 s, A4, A5, A6, A7, A8, A9⟩
      · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
        subst ha0
        -- at the key 0 nothing is stored: only the worklist and `visited` change
        unfold propagate_succ
        rw [CompCert.PTree.get_zero]
        simp only
        refine ⟨?_, fun _ => ?_, Or.inl ((NS.add_spec _ _ _).mpr (Or.inl rfl)),
          fun n' h => (NS.add_spec _ _ _).mpr (Or.inr h), fun n' h => ?_, fun n' h => Or.inr h,
          fun n' h => ?_, fun n' h1 h2 => ?_⟩
        · rw [get_set_cases, if_neg (fun h => Nat.lt_irrefl 0 h.2)]; exact optge_refl L _
        · rw [get_set_cases, if_neg (fun h => Nat.lt_irrefl 0 h.2)]
        · rcases (NS.add_spec _ _ _).mp h with h | h
          · exact Or.inl h.symm
          · exact Or.inr h
        · rcases h with h | h
          · subst h; exact Or.inl ((NS.add_spec _ _ _).mpr (Or.inl rfl))
          · exact Or.inr h
        · rw [get_set_cases, if_neg (fun h => Nat.lt_irrefl 0 h.2)] at h2; exact absurd h1 h2
    have A1 : 0 < a → optge L (PTree.get a (propagate_succ L NS st out a).aval) (some out) :=
      fun ha => (propagate_succ_charact L NS st out a ha).1
    generalize hst1 : propagate_succ L NS st out a = st1 at A A1
    obtain ⟨B1, B2, B3, B4, B5, B6, B7, B8, B9⟩ := IHl st1
    refine ⟨fun n hn h0 => ?_, fun n hn => ?_, fun n => ?_, fun n => ?_, fun n' h => ?_,
      fun n' h => ?_, fun n' h => ?_, fun n' h => ?_, fun n' h1 h2 => ?_⟩
    · rcases List.mem_cons.mp hn with hn | hn
      · subst hn; exact optge_trans L _ _ _ (B3 n) (A1 h0)
      · exact B1 n hn h0
    · rw [B2 n (fun h => hn (List.mem_cons_of_mem _ h))]
      exact (A n).2.1 (fun h => hn (h ▸ List.mem_cons_self))
    · exact optge_trans L _ _ _ (B3 n) (A n).1
    · rcases B4 n with h | h
      · exact Or.inl h
      · by_cases e : n = a
        · subst e
          rcases (A n).2.2.1 with h' | h'
          · left; exact B5 n h'
          · right; rw [h, h']
        · right; rw [h, (A n).2.1 (Ne.symm e)]
    · exact B5 n' ((A n').2.2.2.1 n' h)
    · rcases B6 n' h with P | P
      · exact Or.inl (List.mem_cons_of_mem _ P)
      · rcases (A n').2.2.2.2.1 n' P with Q | Q
        · exact Or.inl (Q ▸ List.mem_cons_self)
        · exact Or.inr Q
    · exact B7 n' ((A n').2.2.2.2.2.1 n' h)
    · rcases B8 n' h with h | h
      · exact Or.inl h
      · rcases (A n').2.2.2.2.2.2.1 n' h with h | h
        · exact Or.inl (B5 n' h)
        · exact Or.inr h
    · cases ST1 : PTree.get n' st1.aval with
      | some v => exact B7 n' ((A n').2.2.2.2.2.2.2 n' h1 (by rw [ST1]; simp))
      | none => exact B9 n' ST1 h2

/-! Characterization of `fixpoint_from`. -/

inductive steps : state L NS → state L NS → Prop where
  | steps_base {s} : steps s s
  | steps_right {s1 s2 s3} : steps s1 s2 → step L NS code successors transf s2 = .inr s3 →
      steps s1 s3

theorem steps_ind
    {motive : ∀ (a b : state L NS), steps L NS code successors transf a b → Prop}
    (steps_base : ∀ {s}, motive s s .steps_base)
    (steps_right : ∀ {s1 s2 s3} (h1 : steps L NS code successors transf s1 s2)
      (h2 : step L NS code successors transf s2 = .inr s3),
      motive s1 s2 h1 → motive s1 s3 (.steps_right h1 h2)) :
    ∀ {a b} (h : steps L NS code successors transf a b), motive a b h :=
  fun h => by
    induction h with
    | steps_base => exact steps_base
    | steps_right h1 h2 ih => exact steps_right h1 h2 ih

theorem fixpoint_from_charact :
    ∀ start res,
    fixpoint_from L NS code successors transf start = some res →
    ∃ st, steps L NS code successors transf start st ∧ NS.pick st.worklist = none ∧
      res = ⟨L.bot, st.aval⟩ := by
  intro start res H
  refine PrimIter.iterate_prop (step L NS code successors transf)
    (fun st => steps L NS code successors transf start st)
    (fun res => ∃ st, steps L NS code successors transf start st ∧ NS.pick st.worklist = none ∧
      res = ⟨L.bot, st.aval⟩) (fun a Ha => ?_) start res H .steps_base
  cases E : step L NS code successors transf a with
  | inl b =>
    simp only
    refine ⟨a, Ha, ?_⟩
    unfold step at E
    cases P : NS.pick a.worklist with
    | none => rw [P] at E; cases E; exact ⟨rfl, rfl⟩
    | some p =>
      obtain ⟨n, rem⟩ := p
      rw [P] at E
      simp only at E
      cases h : PTree.get n code <;> rw [h] at E <;> cases E
  | inr s' => exact .steps_right Ha E

/-! ## Monotonicity properties -/

/-! We first show that the `aval` and `visited` parts of the state
evolve monotonically:
- at each step, the values of the `aval[n]` either remain the same or
  increase with respect to the `optge` ordering;
- every node visited in the past remains visited in the future. -/

theorem step_incr :
    ∀ n s1 s2, step L NS code successors transf s1 = .inr s2 →
    optge L (PTree.get n s2.aval) (PTree.get n s1.aval) ∧ (s1.visited n → s2.visited n) := by
  intro n s1 s2 H
  unfold step at H
  cases P : NS.pick s1.worklist with
  | none => rw [P] at H; cases H
  | some p =>
    obtain ⟨p, rem⟩ := p
    rw [P] at H
    simp only at H
    cases C : PTree.get p code with
    | some instr =>
      rw [C] at H; cases H
      obtain ⟨_, _, A3, _, _, _, A7, _, _⟩ := propagate_succ_list_charact L NS
        (transf p (abstr_value L NS p s1)) (successors instr)
        { aval := s1.aval, worklist := rem, visited := s1.visited }
      exact ⟨A3 n, A7 n⟩
    | none =>
      rw [C] at H; cases H
      exact ⟨optge_refl L _, id⟩

theorem steps_incr :
    ∀ n s1 s2, steps L NS code successors transf s1 s2 →
    optge L (PTree.get n s2.aval) (PTree.get n s1.aval) ∧ (s1.visited n → s2.visited n) := by
  intro n s1 s2 H
  induction H with
  | steps_base => exact ⟨optge_refl L _, id⟩
  | steps_right _ e IH =>
    obtain ⟨P, Q⟩ := step_incr L NS code successors transf n _ _ e
    exact ⟨optge_trans L _ _ _ P IH.1, fun h => Q (IH.2 h)⟩

/-! ## Correctness invariant -/

/-- The following invariant is preserved at each iteration of Kildall's
  algorithm: for all visited program point `n`, either
  `n` is in the worklist, or the inequations associated with `n`
  (`aval[s] >= transf n aval[n]` for all successors `s` of `n`)
  hold.  In other terms, the worklist contains all nodes that were
  visited but do not yet satisfy their inequations.

  The second part of the invariant shows that nodes that already have
  an abstract value associated with them have been visited.

  Lean: `gs_stable` has the positivity premise `0 < s` (P3). -/
structure good_state (st : state L NS) : Prop where
  gs_stable : ∀ n,
    st.visited n →
    NS.In n st.worklist ∨
    (∀ i s,
     (code ! n) = some i → s ∈ successors i → 0 < s →
     optge L (PTree.get s st.aval) (some (transf n (abstr_value L NS n st))))
  gs_defined : ∀ n v,
    PTree.get n st.aval = some v → st.visited n

/-! We show that the `step` function preserves this invariant. -/

theorem step_state_good :
    ∀ st pc rem instr,
    NS.pick st.worklist = some (pc, rem) →
    (code ! pc) = some instr →
    good_state L NS code successors transf st →
    good_state L NS code successors transf
      (propagate_succ_list L NS (state.mkstate st.aval rem st.visited)
                                  (transf pc (abstr_value L NS pc st))
                                  (successors instr)) := by
  intro st pc rem instr PICK CODEAT ⟨GOOD1, GOOD2⟩
  have PICK2 := NS.pick_some _ _ _ PICK
  generalize hout : transf pc (abstr_value L NS pc st) = out
  obtain ⟨A1, A2, A3, A4, A5, A6, A7, A8, A9⟩ := propagate_succ_list_charact L NS out
    (successors instr) (state.mkstate st.aval rem st.visited)
  generalize hst' : propagate_succ_list L NS (state.mkstate st.aval rem st.visited) out
    (successors instr) = st' at A1 A2 A3 A4 A5 A6 A7 A8 A9
  simp only at A1 A2 A3 A4 A5 A6 A7 A8 A9
  constructor
  · /- stable -/
    intro n H
    rcases A8 n H with H0 | H0
    · exact Or.inl H0
    rcases A4 n with H1 | H1
    · exact Or.inl H1
    have E : abstr_value L NS n st' = abstr_value L NS n st := by
      unfold abstr_value; rw [H1]
    rw [E]
    rcases GOOD1 n H0 with P | P
    · /- n was on the worklist -/
      rcases (PICK2 n).mp P with P | P
      · /- node n is our node pc -/
        subst P
        right; intro i s H2 H3 H4
        rw [CODEAT] at H2; cases H2
        rw [hout]
        exact A1 s H3 H4
      · /- n was already on the worklist -/
        left; exact A5 n P
    · /- n was stable before, still is -/
      right; intro i s H2 H3 H4
      exact optge_trans L _ _ _ (A3 s) (P i s H2 H3 H4)
  · /- defined -/
    intro n v H
    cases ST : PTree.get n st.aval with
    | some v' => exact A7 n (GOOD2 n v' ST)
    | none => exact A9 n ST (by rw [H]; simp)

theorem step_state_good_2 :
    ∀ st pc rem,
    good_state L NS code successors transf st →
    NS.pick st.worklist = some (pc, rem) →
    (code ! pc) = none →
    good_state L NS code successors transf (state.mkstate st.aval rem st.visited) := by
  intro st pc rem ⟨GOOD1, GOOD2⟩ PICK CODE
  have PICK2 := NS.pick_some _ _ _ PICK
  constructor
  · /- stable -/
    intro n H
    rcases GOOD1 n H with P | P
    · rcases (PICK2 n).mp P with P | P
      · subst P; right; intro i s H2; rw [CODE] at H2; cases H2
      · exact Or.inl P
    · exact Or.inr P
  · /- defined -/
    exact GOOD2

theorem steps_state_good :
    ∀ st1 st2, steps L NS code successors transf st1 st2 →
      good_state L NS code successors transf st1 → good_state L NS code successors transf st2 := by
  intro st1 st2 H
  induction H with
  | steps_base => exact id
  | @steps_right s2 s3 _ e IH =>
    intro H0
    unfold step at e
    cases PICK : NS.pick s2.worklist with
    | none => rw [PICK] at e; cases e
    | some p =>
      obtain ⟨n, rem⟩ := p
      rw [PICK] at e
      simp only at e
      cases CODE : PTree.get n code with
      | some instr =>
        rw [CODE] at e; cases e
        exact step_state_good L NS code successors transf _ _ _ _ PICK CODE (IH H0)
      | none =>
        rw [CODE] at e; cases e
        exact step_state_good_2 L NS code successors transf _ _ _ (IH H0) PICK CODE

/-! We show that initial states satisfy the invariant. -/

theorem start_state_good :
    ∀ enode eval, good_state L NS code successors transf (start_state L NS enode eval) := by
  intro enode eval
  unfold start_state
  constructor
  · intro n H; simp only at H; subst H
    exact Or.inl ((NS.add_spec _ _ _).mpr (Or.inl rfl))
  · intro n v H
    simp only at H ⊢
    rw [get_set_cases, PTree.gempty] at H
    by_cases e : n = enode ∧ 0 < enode
    · exact e.1
    · rw [if_neg e] at H; cases H

theorem start_state_nodeset_good :
    ∀ enodes, good_state L NS code successors transf (start_state_nodeset L NS enodes) := by
  intro enodes
  unfold start_state_nodeset
  constructor
  · intro n H; exact Or.inl H
  · intro n v H; simp only [PTree.gempty] at H; cases H

theorem start_state_allnodes_good :
    good_state L NS code successors transf (start_state_allnodes L NS code) := by
  unfold start_state_allnodes
  constructor
  · intro n H
    obtain ⟨instr, CODE⟩ := H
    exact Or.inl (NS.all_nodes_spec _ _ _ CODE)
  · intro n v H; simp only [PTree.gempty] at H; cases H

/-! Reachability in final states. -/

theorem reachable_visited :
    ∀ st, good_state L NS code successors transf st → NS.pick st.worklist = none →
    ∀ p q, reachable code successors p q → st.visited p → st.visited q := by
  intro st ⟨GOOD1, GOOD2⟩ PICK p q H
  induction H with
  | reachable_refl => exact id
  | reachable_left h0 h1 h2 _ IH =>
    intro H
    apply IH
    rcases GOOD1 _ H with P | P
    · exact absurd P (NS.pick_none _ _ PICK)
    · have OGE := P _ _ h1 h2 h0
      cases E : PTree.get _ st.aval with
      | some v => exact GOOD2 _ v E
      | none => rw [E] at OGE; cases OGE

/-! ## Correctness of the solution returned by `fixpoint`. -/

/-- As a consequence of the `good_state` invariant, the result of
  `fixpoint`, if defined, is a solution of the dataflow inequations.
  This assumes that the transfer function maps `L.bot` to `L.bot`.

  Lean: `0 < s` (P3). -/
theorem fixpoint_solution :
    ∀ ep ev res n instr s, 0 < s →
    fixpoint L NS code successors transf ep ev = some res →
    (code ! n) = some instr →
    s ∈ successors instr →
    (∀ n, L.eq (transf n L.bot) L.bot) →
    L.ge (res !! s) (transf n (res !! n)) := by
  intro ep ev res n instr s hs H H0 H1 H2
  unfold fixpoint at H
  obtain ⟨st, STEPS, PICK, RES⟩ := fixpoint_from_charact L NS code successors transf _ _ H
  obtain ⟨GOOD1, GOOD2⟩ := steps_state_good L NS code successors transf _ _ STEPS
    (start_state_good L NS code successors transf ep ev)
  subst RES
  unfold PMap.get
  simp only
  cases STN : PTree.get n st.aval with
  | some v =>
    rcases GOOD1 n (GOOD2 n v STN) with P | P
    · exact absurd P (NS.pick_none _ _ PICK)
    · have OGE := P instr s H0 H1 hs
      unfold abstr_value at OGE
      rw [STN] at OGE
      cases e : PTree.get s st.aval with
      | some w => rw [e] at OGE; cases OGE with | optge_some h => exact h
      | none => rw [e] at OGE; cases OGE
  | none =>
    exact L.ge_trans _ _ _ (L.ge_bot _) (L.ge_refl _ _ (L.eq_sym _ _ (H2 n)))

/-- Moreover, the result of `fixpoint`, if defined, satisfies the additional
  constraint given on the entry point.

  Lean: `0 < ep` (P3). -/
theorem fixpoint_entry :
    ∀ ep ev res, 0 < ep →
    fixpoint L NS code successors transf ep ev = some res →
    L.ge (res !! ep) ev := by
  intro ep ev res hep H
  unfold fixpoint at H
  obtain ⟨st, STEPS, PICK, RES⟩ := fixpoint_from_charact L NS code successors transf _ _ H
  obtain ⟨P, _⟩ := steps_incr L NS code successors transf ep _ _ STEPS
  simp only [start_state] at P
  rw [PTree.gss _ hep] at P
  subst RES
  show L.ge ((PTree.get ep st.aval).getD L.bot) ev
  cases h : PTree.get ep st.aval with
  | none => rw [h] at P; cases P
  | some l => rw [h] at P; cases P with | optge_some h' => exact h'

/-- For `fixpoint_allnodes`, we show that the result is a solution
  without assuming `transf n L.bot = L.bot`.

  Lean: `0 < s` (P3). -/
theorem fixpoint_allnodes_solution :
    ∀ res n instr s, 0 < s →
    fixpoint_allnodes L NS code successors transf = some res →
    (code ! n) = some instr →
    s ∈ successors instr →
    L.ge (res !! s) (transf n (res !! n)) := by
  intro res n instr s hs H H0 H1
  unfold fixpoint_allnodes at H
  obtain ⟨st, STEPS, PICK, RES⟩ := fixpoint_from_charact L NS code successors transf _ _ H
  obtain ⟨GOOD1, _⟩ := steps_state_good L NS code successors transf _ _ STEPS
    (start_state_allnodes_good L NS code successors transf)
  obtain ⟨_, V⟩ := steps_incr L NS code successors transf n _ _ STEPS
  rcases GOOD1 n (V ⟨instr, H0⟩) with P | P
  · exact absurd P (NS.pick_none _ _ PICK)
  · have OGE := P instr s H0 H1 hs
    subst RES
    show L.ge ((PTree.get s st.aval).getD L.bot) (transf n ((PTree.get n st.aval).getD L.bot))
    have e2 : (PTree.get n st.aval).getD L.bot = abstr_value L NS n st := by
      unfold abstr_value; cases PTree.get n st.aval <;> rfl
    rw [e2]
    cases e : PTree.get s st.aval with
    | some w => rw [e] at OGE; cases OGE with | optge_some h => exact h
    | none => rw [e] at OGE; cases OGE

/-- For `fixpoint_nodeset`, we show that the result is a solution
  at all program points that are reachable from the given entry points.

  Lean: `0 < s` (P3). -/
theorem fixpoint_nodeset_solution :
    ∀ enodes res e n instr s, 0 < s →
    fixpoint_nodeset L NS code successors transf enodes = some res →
    NS.In e enodes →
    reachable code successors e n →
    (code ! n) = some instr →
    s ∈ successors instr →
    L.ge (res !! s) (transf n (res !! n)) := by
  intro enodes res e n instr s hs H H0 H1 H2 H3
  unfold fixpoint_nodeset at H
  obtain ⟨st, STEPS, PICK, RES⟩ := fixpoint_from_charact L NS code successors transf _ _ H
  have GOOD := steps_state_good L NS code successors transf _ _ STEPS
    (start_state_nodeset_good L NS code successors transf enodes)
  obtain ⟨_, V⟩ := steps_incr L NS code successors transf e _ _ STEPS
  have H4 : st.visited n :=
    reachable_visited L NS code successors transf st GOOD PICK e n H1 (V H0)
  obtain ⟨GOOD1, _⟩ := GOOD
  rcases GOOD1 n H4 with P | P
  · exact absurd P (NS.pick_none _ _ PICK)
  · have OGE := P instr s H2 H3 hs
    subst RES
    show L.ge ((PTree.get s st.aval).getD L.bot) (transf n ((PTree.get n st.aval).getD L.bot))
    have e2 : (PTree.get n st.aval).getD L.bot = abstr_value L NS n st := by
      unfold abstr_value; cases PTree.get n st.aval <;> rfl
    rw [e2]
    cases e : PTree.get s st.aval with
    | some w => rw [e] at OGE; cases OGE with | optge_some h => exact h
    | none => rw [e] at OGE; cases OGE

/-! ## Preservation of a property over solutions -/

theorem fixpoint_invariant :
    ∀ ep ev
      (P : L.t → Prop)
      (_P_bot : P L.bot)
      (_P_lub : ∀ x y, P x → P y → P (L.lub x y))
      (_P_transf : ∀ pc instr x, (code ! pc) = some instr → P x → P (transf pc x))
      (_P_entrypoint : P ev)
      res pc,
    fixpoint L NS code successors transf ep ev = some res →
    P (res !! pc) := by
  intro ep ev P P_bot P_lub P_transf P_entrypoint res pc H
  let inv := fun (st : state L NS) => ∀ x, P (abstr_value L NS x st)
  have H0 : inv (start_state L NS ep ev) := by
    intro x
    unfold abstr_value start_state
    simp only
    rw [get_set_cases, PTree.gempty]
    by_cases e : x = ep ∧ 0 < ep
    · rw [if_pos e]; exact P_entrypoint
    · rw [if_neg e]; exact P_bot
  have H1 : ∀ st v n, inv st → P v → inv (propagate_succ L NS st v n) := by
    intro st v n H1 H2 x
    unfold propagate_succ
    cases E : PTree.get n st.aval with
    | some oldl =>
      simp only
      split
      · exact H1 x
      · unfold abstr_value
        simp only
        rw [get_set_cases]
        by_cases e : x = n ∧ 0 < n
        · rw [if_pos e]
          apply P_lub _ _ _ H2
          have := H1 n
          unfold abstr_value at this
          rw [E] at this
          exact this
        · rw [if_neg e]; exact H1 x
    | none =>
      unfold abstr_value
      simp only
      rw [get_set_cases]
      by_cases e : x = n ∧ 0 < n
      · rw [if_pos e]; exact H2
      · rw [if_neg e]; exact H1 x
  have H2 : ∀ l st v, inv st → P v → inv (propagate_succ_list L NS st v l) := by
    intro l
    induction l with
    | nil => intro st v h _; exact h
    | cons a l IHl => intro st v h1 h2; exact IHl _ v (H1 st v a h1 h2) h2
  have H3 : ∀ st1 st2, steps L NS code successors transf st1 st2 → inv st1 → inv st2 := by
    intro st1 st2 H
    induction H with
    | steps_base => exact id
    | @steps_right s2 s3 _ e IH =>
      intro h
      unfold step at e
      cases PICK : NS.pick s2.worklist with
      | none => rw [PICK] at e; cases e
      | some p =>
        obtain ⟨n, rem⟩ := p
        rw [PICK] at e
        simp only at e
        cases INSTR : PTree.get n code with
        | some instr =>
          rw [INSTR] at e; cases e
          exact H2 _ _ _ (IH h) (P_transf _ _ _ INSTR (IH h n))
        | none =>
          rw [INSTR] at e; cases e
          exact IH h
  unfold fixpoint at H
  obtain ⟨st, STEPS, PICK, RES⟩ := fixpoint_from_charact L NS code successors transf _ _ H
  have : res !! pc = abstr_value L NS pc st := by
    subst RES; unfold PMap.get abstr_value; cases PTree.get pc st.aval <;> rfl
  rw [this]
  exact H3 _ _ STEPS H0 pc

end Kildall

/-- Lean: Rocq's `Dataflow_Solver(LAT)(NS) <: DATAFLOW_SOLVER` (CONVENTIONS §5). -/
def instDATAFLOW_SOLVER : DATAFLOW_SOLVER where
  L := L
  fixpoint := fun code successors transf ep ev => fixpoint L NS code successors transf ep ev
  fixpoint_solution := fun code successors transf =>
    fixpoint_solution L NS code successors transf
  fixpoint_entry := fun code successors transf => fixpoint_entry L NS code successors transf
  fixpoint_invariant := fun code successors transf =>
    fixpoint_invariant L NS code successors transf

end

end Dataflow_Solver

/-! # Solving backward dataflow problems using Kildall's algorithm -/

/-! A backward dataflow problem on a given flow graph is a forward
  dataflow program on the reversed flow graph, where predecessors replace
  successors.  We exploit this observation to cheaply derive a backward
  solver from the forward solver. -/

/-! ## Construction of the reversed flow graph (the predecessor relation) -/

def successors_list (successors : PTree.t (List positive)) (pc : positive) : List positive :=
  match PTree.get pc successors with | none => [] | some l => l

scoped notation:max a:max " !!! " b:max => successors_list a b

section Predecessor

variable {A : Type}
variable (code : PTree.t A)
variable (successors : A → List positive)

/-- Lean: the parameter `from` is `from_` (Lean keyword, ADAPTATIONS.md A8). -/
def add_successors (pred : PTree.t (List positive))
    (from_ : positive) : (tolist : List positive) → PTree.t (List positive)
  | [] => pred
  | to :: rem => add_successors (PTree.set to (from_ :: pred !!! to) pred) from_ rem

/-- Lean: `0 < s` (P3: nothing is stored at the key `0`). -/
theorem add_successors_correct :
    ∀ tolist from_ pred n s, 0 < s →
    n ∈ pred !!! s ∨ (n = from_ ∧ s ∈ tolist) →
    n ∈ (add_successors pred from_ tolist) !!! s := by
  intro tolist
  induction tolist with
  | nil =>
    intro from_ pred n s _ H
    rcases H with H | ⟨_, H⟩
    · exact H
    · exact absurd H List.not_mem_nil
  | cons a tolist IHtolist =>
    intro from_ pred n s hs H
    apply IHtolist _ _ _ _ hs
    unfold successors_list
    rw [PTree.gsspec s hs]
    by_cases e : s = a
    · subst e
      rw [if_pos rfl]
      simp only
      rcases H with H | ⟨H, _⟩
      · exact Or.inl (List.mem_cons_of_mem _ H)
      · subst H; exact Or.inl List.mem_cons_self
    · rw [if_neg e]
      rcases H with H | ⟨H, H'⟩
      · exact Or.inl H
      · rcases List.mem_cons.mp H' with H' | H'
        · exact absurd H' e
        · exact Or.inr ⟨H, H'⟩

def make_predecessors : PTree.t (List positive) :=
  PTree.fold (fun pred pc instr => add_successors pred pc (successors instr))
             code (PTree.empty : PTree.t (List positive))

/-- Lean: `0 < s` (P3). -/
theorem make_predecessors_correct_1 :
    ∀ n instr s, 0 < s →
    (code ! n) = some instr → s ∈ successors instr →
    n ∈ (make_predecessors code successors) !!! s := by
  intro n instr s hs
  unfold make_predecessors
  refine PTree_Properties.fold_rec _
    (fun m p => PTree.get n m = some instr → s ∈ successors instr → n ∈ p !!! s) _ _
    ?_ ?_ ?_
  · /- extensionality -/
    intro m m' a H H0 H1 H2
    exact H0 (by rw [H]; exact H1) H2
  · /- base case -/
    intro H; rw [PTree.gempty] at H; cases H
  · /- inductive case -/
    intro m a k v H H0 H1 H2 H3
    apply add_successors_correct _ _ _ _ _ hs
    have hn : 0 < n := CompCert.PTree.get_pos H2
    rw [PTree.gsspec n hn] at H2
    by_cases e : n = k
    · subst e; rw [if_pos rfl] at H2; cases H2; exact Or.inr ⟨rfl, H3⟩
    · rw [if_neg e] at H2; exact Or.inl (H1 H2 H3)

/-- Lean: `0 < s` (P3). -/
theorem make_predecessors_correct_2 :
    ∀ n instr s, 0 < s →
    (code ! n) = some instr → s ∈ successors instr →
    ∃ l, PTree.get s (make_predecessors code successors) = some l ∧ n ∈ l := by
  intro n instr s hs H H0
  have := make_predecessors_correct_1 code successors n instr s hs H H0
  unfold successors_list at this
  cases e : PTree.get s (make_predecessors code successors) with
  | some l => rw [e] at this; exact ⟨l, rfl, this⟩
  | none => rw [e] at this; exact absurd this List.not_mem_nil

theorem reachable_predecessors :
    ∀ p q,
    reachable code successors p q →
    reachable (make_predecessors code successors) (fun l => l) q p := by
  intro p q H
  induction H with
  | reachable_refl => exact .reachable_refl
  | @reachable_left n1 n2 n3 i h0 h1 h2 _ IH =>
    obtain ⟨l, P, Q⟩ := make_predecessors_correct_2 code successors n1 i n2 h0 h1 h2
    exact reachable_right _ _ n3 n2 n1 l (CompCert.PTree.get_pos h1) IH P Q

end Predecessor

/-! ## Solving backward dataflow problems -/

/-! The interface to a backward dataflow solver is as follows. -/

set_option linter.unusedVariables false in
/-- Lean: `Module Type BACKWARD_DATAFLOW_SOLVER`; `Declare Module L: SEMILATTICE` is the field
`L`. Positivity premise (P3): `0 < s` in `fixpoint_allnodes_solution`. -/
structure BACKWARD_DATAFLOW_SOLVER : Type 1 where
  L : SEMILATTICE

  /-- `fixpoint successors transf` is the solver.
    It returns either an error or a mapping from program points to
    values of type `L.t` representing the solution.  `successors`
    is a finite map returning the list of successors of the given program
    point. `transf` is the transfer function. -/
  fixpoint :
    ∀ {A : Type} (code : PTree.t A) (successors : A → List positive)
           (transf : positive → L.t → L.t),
    Option (PMap.t L.t)

  /-- The `fixpoint_solution` theorem shows that the returned solution,
    if any, satisfies the backward dataflow inequations. -/
  fixpoint_solution :
    ∀ {A : Type} (code : PTree.t A) successors transf res n instr s,
    fixpoint code successors transf = some res →
    (code ! n) = some instr → s ∈ successors instr →
    (∀ n a, (code ! n) = none → L.eq (transf n a) L.bot) →
    L.ge (res !! n) (transf s (res !! s))

  /-- `fixpoint_allnodes` is a variant of `fixpoint`, less algorithmically
    efficient, but correct without any hypothesis on the transfer function. -/
  fixpoint_allnodes :
    ∀ {A : Type} (code : PTree.t A) (successors : A → List positive)
           (transf : positive → L.t → L.t),
    Option (PMap.t L.t)

  fixpoint_allnodes_solution :
    ∀ {A : Type} (code : PTree.t A) successors transf res n instr s, 0 < s →
    fixpoint_allnodes code successors transf = some res →
    (code ! n) = some instr → s ∈ successors instr →
    L.ge (res !! n) (transf s (res !! s))

/-! We construct a generic backward dataflow solver, working over any
  semi-lattice structure, by applying the forward dataflow solver
  with the predecessor relation instead of the successor relation. -/

namespace Backward_Dataflow_Solver

/-! Lean: the functor `Module Backward_Dataflow_Solver (LAT: SEMILATTICE) (NS: NODE_SET)` is a
section over `L : SEMILATTICE` (Rocq's `LAT`, see `Dataflow_Solver`) and `NS : NODE_SET`;
Rocq's `DS.x` (`Module DS := Dataflow_Solver L NS`) is `Dataflow_Solver.x L NS`. -/
section
variable (L : SEMILATTICE) (NS : NODE_SET)

-- Rocq: Module L := LAT.
-- Rocq: Module DS := Dataflow_Solver L NS.

section Kildall

variable {A : Type}
variable (code : PTree.t A)
variable (successors : A → List positive)
variable (transf : positive → L.t → L.t)

/-! Finding entry points for the reverse control-flow graph. -/

section Exit_points

/-- Assuming that the nodes of the CFG `code` are numbered in reverse
  postorder (cf. pass `Renumber`), an edge from `n` to `s` is a
  normal edge if `s < n` and a back-edge otherwise.
  `sequential_node` returns `true` if the given node has at least one
  normal outgoing edge.  It returns `false` if the given node is an exit
  node (no outgoing edges) or the final node of a loop body
  (all outgoing edges are back-edges).  As we prove later, the set
  of all non-sequential node is an appropriate set of entry points
  for exploring the reverse CFG. -/
def sequential_node (pc : positive) (instr : A) : Bool :=
  (successors instr).any
    (fun s => match (code ! s) with | none => false | some _ => decide (Plt s pc))

def exit_points : NS.t :=
  PTree.fold
    (fun ep pc instr =>
       if sequential_node code successors pc instr
       then ep
       else NS.add pc ep)
    code NS.empty

theorem exit_points_charact :
    ∀ n,
    NS.In n (exit_points NS code successors) ↔
      ∃ i, PTree.get n code = some i ∧ sequential_node code successors n i = false := by
  intro n
  unfold exit_points
  refine PTree_Properties.fold_rec _
    (fun m ep => NS.In n ep ↔ ∃ i, PTree.get n m = some i ∧ sequential_node code successors n i = false)
    _ _ ?_ ?_ ?_
  · /- extensionality -/
    intro m m' a H H0
    rw [H0]; simp only [H]
  · /- base case -/
    constructor
    · intro H; exact absurd H (NS.empty_spec n)
    · rintro ⟨i, P, _⟩; rw [PTree.gempty] at P; cases P
  · /- inductive case -/
    intro m a k v H H0 H1
    have hk : 0 < k := CompCert.PTree.get_pos H0
    by_cases SN : sequential_node code successors k v = true
    · rw [if_pos SN, H1]
      by_cases e : n = k
      · subst e
        rw [PTree.gss _ hk, H]
        constructor
        · rintro ⟨i, P, _⟩; cases P
        · rintro ⟨i, P, Q⟩; cases P; rw [SN] at Q; cases Q
      · rw [PTree.gso _ _ _ _ e]
    · rw [if_neg SN, NS.add_spec, H1]
      by_cases e : n = k
      · subst e
        rw [PTree.gss _ hk, H]
        constructor
        · intro _; exact ⟨v, rfl, by simpa using SN⟩
        · intro _; exact Or.inl rfl
      · rw [PTree.gso _ _ _ _ e]
        constructor
        · rintro (P | P)
          · exact absurd P.symm e
          · exact P
        · intro P; exact Or.inr P

theorem reachable_exit_points :
    ∀ pc i,
    (code ! pc) = some i →
      ∃ x, NS.In x (exit_points NS code successors) ∧ reachable code successors pc x := by
  intro pc0
  induction pc0 using Plt_wf.induction with
  | h pc HR =>
    intro i CODE
    by_cases SN : sequential_node code successors pc i = true
    · /- at least one successor that decreases the pc -/
      unfold sequential_node at SN
      obtain ⟨s, P, Q⟩ := List.any_eq_true.mp SN
      cases CS : PTree.get s code with
      | none => rw [CS] at Q; cases Q
      | some i' =>
        rw [CS] at Q
        have Q : Plt s pc := of_decide_eq_true Q
        obtain ⟨x, U, V⟩ := HR s Q i' CS
        exact ⟨x, U, .reachable_left (CompCert.PTree.get_pos CS) CODE P V⟩
    · /- otherwise we are an exit point -/
      refine ⟨pc, ?_, .reachable_refl⟩
      rw [exit_points_charact]
      exact ⟨i, CODE, by simpa using SN⟩

/-- The crucial property of exit points is that any nonempty node in the
  CFG is reverse-reachable from an exit point. -/
theorem reachable_exit_points_predecessor :
    ∀ pc i,
    (code ! pc) = some i →
    ∃ x, NS.In x (exit_points NS code successors) ∧
      reachable (make_predecessors code successors) (fun l => l) x pc := by
  intro pc i H
  obtain ⟨x, P, Q⟩ := reachable_exit_points NS code successors pc i H
  exact ⟨x, P, reachable_predecessors code successors _ _ Q⟩

end Exit_points

/-- The efficient backward solver. -/
def fixpoint :=
  Dataflow_Solver.fixpoint_nodeset L NS
    (make_predecessors code successors) (fun l => l)
    transf (exit_points NS code successors)

theorem fixpoint_solution :
    ∀ res n instr s,
    fixpoint L NS code successors transf = some res →
    (code ! n) = some instr → s ∈ successors instr →
    (∀ n a, (code ! n) = none → L.eq (transf n a) L.bot) →
    L.ge (res !! n) (transf s (res !! s)) := by
  intro res n instr s H H0 H1 H2
  cases CS : PTree.get s code with
  | some instr' =>
    obtain ⟨l, P, Q⟩ := make_predecessors_correct_2 code successors n instr s
      (CompCert.PTree.get_pos CS) H0 H1
    obtain ⟨ep, U, V⟩ := reachable_exit_points_predecessor NS code successors s instr' CS
    unfold fixpoint at H
    exact Dataflow_Solver.fixpoint_nodeset_solution L NS _ _ transf _ res ep s l n
      (CompCert.PTree.get_pos H0) H U V P Q
  | none =>
    exact L.ge_trans _ _ _ (L.ge_bot _) (L.ge_refl _ _ (L.eq_sym _ _ (H2 s _ CS)))

/-- The alternate solver that starts with all nodes of the CFG instead
  of just the exit points. -/
def fixpoint_allnodes :=
  Dataflow_Solver.fixpoint_allnodes L NS
    (make_predecessors code successors) (fun l => l)
    transf

/-- Lean: `0 < s` (P3). -/
theorem fixpoint_allnodes_solution :
    ∀ res n instr s, 0 < s →
    fixpoint_allnodes L NS code successors transf = some res →
    (code ! n) = some instr → s ∈ successors instr →
    L.ge (res !! n) (transf s (res !! s)) := by
  intro res n instr s hs H H0 H1
  obtain ⟨l, P, Q⟩ := make_predecessors_correct_2 code successors n instr s hs H0 H1
  unfold fixpoint_allnodes at H
  exact Dataflow_Solver.fixpoint_allnodes_solution L NS _ _ transf res s l n
    (CompCert.PTree.get_pos H0) H P Q

end Kildall

/-- Lean: Rocq's `Backward_Dataflow_Solver(LAT)(NS) <: BACKWARD_DATAFLOW_SOLVER`. -/
def instBACKWARD_DATAFLOW_SOLVER : BACKWARD_DATAFLOW_SOLVER where
  L := L
  fixpoint := fun code successors transf => fixpoint L NS code successors transf
  fixpoint_solution := fun code successors transf =>
    fixpoint_solution L NS code successors transf
  fixpoint_allnodes := fun code successors transf =>
    fixpoint_allnodes L NS code successors transf
  fixpoint_allnodes_solution := fun code successors transf =>
    fixpoint_allnodes_solution L NS code successors transf

end

end Backward_Dataflow_Solver

/-! # Analysis on extended basic blocks -/

/-! We now define an approximate solver for forward dataflow problems
  that proceeds by forward propagation over extended basic blocks.
  In other terms, program points with multiple predecessors are mapped
  to `L.top` (the greatest, or coarsest, approximation) and the other
  program points are mapped to `transf p X[p]` where `p` is their unique
  predecessor.

  This analysis applies to any type of approximations equipped with
  an ordering and a greatest element. -/

/-- Lean: `Module Type ORDERED_TYPE_WITH_TOP`. -/
structure ORDERED_TYPE_WITH_TOP : Type 1 where
  t : Type
  ge : t → t → Prop
  top : t
  top_ge : ∀ x, ge top x
  refl_ge : ∀ x, ge x x

/-! The interface of the solver is similar to that of Kildall's forward
  solver, with a slightly different statement of the invariant
  preservation property `fixpoint_invariant`. -/

set_option linter.unusedVariables false in
/-- Lean: `Module Type BBLOCK_SOLVER`; `Declare Module L: ORDERED_TYPE_WITH_TOP` is the field
`L`. -/
structure BBLOCK_SOLVER : Type 1 where
  L : ORDERED_TYPE_WITH_TOP

  fixpoint :
    ∀ {A : Type} (code : PTree.t A) (successors : A → List positive)
           (transf : positive → L.t → L.t)
           (entrypoint : positive),
    Option (PMap.t L.t)

  fixpoint_solution :
    ∀ {A : Type} (code : PTree.t A) successors transf entrypoint res n instr s,
    fixpoint code successors transf entrypoint = some res →
    (code ! n) = some instr → s ∈ successors instr →
    L.ge (res !! s) (transf n (res !! n))

  fixpoint_entry :
    ∀ {A : Type} (code : PTree.t A) successors transf entrypoint res,
    fixpoint code successors transf entrypoint = some res →
    res !! entrypoint = L.top

  fixpoint_invariant :
    ∀ {A : Type} (code : PTree.t A) successors transf entrypoint
           (P : L.t → Prop),
    P L.top →
    (∀ pc instr x, (code ! pc) = some instr → P x → P (transf pc x)) →
    ∀ res pc,
    fixpoint code successors transf entrypoint = some res →
    P (res !! pc)

/-! The implementation of the ``extended basic block'' solver is a
  functor parameterized by any ordered type with a top element. -/

namespace BBlock_solver

/-! Lean: the functor `Module BBlock_solver(LAT: ORDERED_TYPE_WITH_TOP)` is a section over
`L : ORDERED_TYPE_WITH_TOP` (Rocq's `LAT`, see `Dataflow_Solver`). -/
section
variable (L : ORDERED_TYPE_WITH_TOP)

-- Rocq: Module L := LAT.

section Solver

variable {A : Type}
variable (code : PTree.t A)
variable (successors : A → List positive)
variable (transf : positive → L.t → L.t)
variable (entrypoint : positive)
variable (P : L.t → Prop)
variable (Ptop : P L.top)
variable (Ptransf : ∀ pc instr x, (code ! pc) = some instr → P x → P (transf pc x))

abbrev bbmap := positive → Bool
abbrev result := PMap.t L.t

/-- As in Kildall's solver, the state of the iteration has two components:
- A mapping from program points to values of type `L.t` representing
  the candidate solution found so far.
- A worklist of program points that remain to be considered. -/
structure state : Type where
  mkstate ::
  aval : result L
  worklist : List positive

/-- The ``extended basic block'' algorithm, in pseudo-code, is as follows:
<<
    worklist := the set of all points n having multiple predecessors
    aval  := the mapping n -> L.top

    while worklist is not empty, do
        extract a node n from worklist
        compute out = transf n aval[n]
        for each successor s of n:
            if s has only one predecessor (namely, n):
                aval[s] := out
                worklist := worklist union {s}
            end if
        end for
    end while
    return aval
>>
-/
def propagate_successors
    (bb : bbmap) : (succs : List positive) → (l : L.t) → (st : state L) → state L
  | [], _, st => st
  | s1 :: sl, l, st =>
      if bb s1 then
        propagate_successors bb sl l st
      else
        propagate_successors bb sl l
          (state.mkstate (PMap.set s1 l st.aval)
                   (s1 :: st.worklist))

def step (bb : bbmap) (st : state L) : result L ⊕ state L :=
  match st.worklist with
  | [] => .inl st.aval
  | pc :: rem =>
      match (code ! pc) with
      | none =>
          .inr (state.mkstate st.aval rem)
      | some instr =>
          .inr (propagate_successors L
                   bb (successors instr)
                   (transf pc (st.aval !! pc))
                   (state.mkstate st.aval rem))

/-- Recognition of program points that have more than one predecessor. -/
def is_basic_block_head
    (preds : PTree.t (List positive)) (pc : positive) : Bool :=
  if pc = entrypoint then true else
    match preds !!! pc with
    | [] => false
    | [s] => decide (s = pc)
    | _ :: _ :: _ => true

def basic_block_map : bbmap :=
  is_basic_block_head entrypoint (make_predecessors code successors)

def basic_block_list (bb : bbmap) : List positive :=
  PTree.fold (fun l pc _ => if bb pc then pc :: l else l)
             code []

/-- The computation of the approximate solution. -/
def fixpoint : Option (result L) :=
  let bb := basic_block_map code successors entrypoint
  PrimIter.iterate (step L code successors transf bb)
    (state.mkstate (PMap.init L.top) (basic_block_list code bb))

/-! ## Properties of predecessors and multiple-predecessors nodes -/

abbrev predecessors := make_predecessors code successors

/-- Lean: `0 < s` (P3). -/
theorem predecessors_correct :
    ∀ n instr s, 0 < s →
    (code ! n) = some instr → s ∈ successors instr →
      n ∈ (predecessors code successors) !!! s := by
  intro n instr s hs H H0
  exact make_predecessors_correct_1 code successors n instr s hs H H0

/-- Lean: `0 < s` (P3). -/
theorem multiple_predecessors :
    ∀ s n1 instr1 n2 instr2, 0 < s →
    (code ! n1) = some instr1 → s ∈ successors instr1 →
    (code ! n2) = some instr2 → s ∈ successors instr2 →
    n1 ≠ n2 →
    basic_block_map code successors entrypoint s = true := by
  intro s n1 instr1 n2 instr2 hs H H0 H1 H2 H3
  have H4 := predecessors_correct code successors n1 instr1 s hs H H0
  have H5 := predecessors_correct code successors n2 instr2 s hs H1 H2
  unfold basic_block_map is_basic_block_head
  by_cases e : s = entrypoint
  · rw [if_pos e]
  · rw [if_neg e]
    revert H4 H5
    generalize (make_predecessors code successors) !!! s = l
    intro H4 H5
    match l with
    | [] => exact absurd H4 List.not_mem_nil
    | [x] =>
      simp only [List.mem_singleton] at H4 H5
      exact absurd (H4.trans H5.symm) H3
    | _ :: _ :: _ => rfl

theorem no_self_loop :
    ∀ n instr,
    (code ! n) = some instr → n ∈ successors instr →
      basic_block_map code successors entrypoint n = true := by
  intro n instr H H0
  unfold basic_block_map is_basic_block_head
  by_cases e : n = entrypoint
  · rw [if_pos e]
  · rw [if_neg e]
    have H1 := predecessors_correct code successors n instr n
      (CompCert.PTree.get_pos H) H H0
    revert H1
    generalize (make_predecessors code successors) !!! n = l
    intro H1
    match l with
    | [] => exact absurd H1 List.not_mem_nil
    | [x] =>
      simp only [List.mem_singleton] at H1
      simp [H1]
    | _ :: _ :: _ => rfl

/-! ## Correctness invariant -/

/-- The invariant over the state is as follows:
- Points with several predecessors are mapped to `L.top`
- Points not in the worklist satisfy their inequations
  (as in Kildall's algorithm).

  Lean: the positivity premise `0 < s` (P3; at the key `0` the map holds its default, see
  `fixpoint_default`). -/
def state_invariant (st : state L) : Prop :=
  (∀ n, basic_block_map code successors entrypoint n = true → st.aval !! n = L.top)
∧
  (∀ n,
   n ∈ st.worklist ∨
   (∀ instr s, (code ! n) = some instr → s ∈ successors instr → 0 < s →
               L.ge (st.aval !! s) (transf n (st.aval !! n))))

theorem propagate_successors_charact1 :
    ∀ bb succs l st,
    st.worklist ⊆
         (propagate_successors L bb succs l st).worklist := by
  intro bb succs
  induction succs with
  | nil => intro l st; exact fun _ h => h
  | cons a succs IH =>
    intro l st
    simp only [propagate_successors]
    split
    · exact IH l st
    · intro x hx
      exact IH l _ (List.mem_cons_of_mem _ hx)

/-- Lean: `0 < n` in the first conjunct (P3). -/
theorem propagate_successors_charact2 :
    ∀ bb succs l st n,
    let st' := propagate_successors L bb succs l st;
    (n ∈ succs → bb n = false → 0 < n → n ∈ st'.worklist ∧ st'.aval !! n = l)
  ∧ (¬ n ∈ succs ∨ bb n = true → st'.aval !! n = st.aval !! n) := by
  intro bb succs
  induction succs with
  | nil =>
    intro l st n
    exact ⟨fun h => absurd h List.not_mem_nil, fun _ => rfl⟩
  | cons a succs IHsuccs =>
    intro l st n
    simp only [propagate_successors]
    by_cases ba : bb a = true
    · rw [if_pos ba]
      obtain ⟨U, V⟩ := IHsuccs l st n
      refine ⟨fun H H0 H1 => U ?_ H0 H1, fun H => V ?_⟩
      · rcases List.mem_cons.mp H with H | H
        · subst H; rw [ba] at H0; cases H0
        · exact H
      · rcases H with H | H
        · exact Or.inl (fun h => H (List.mem_cons_of_mem _ h))
        · exact Or.inr H
    · rw [if_neg ba]
      obtain ⟨U, V⟩ := IHsuccs l (state.mkstate (PMap.set a l st.aval) (a :: st.worklist)) n
      refine ⟨fun H H0 H1 => ?_, fun H => ?_⟩
      · rcases List.mem_cons.mp H with H | H
        · subst H
          refine ⟨propagate_successors_charact1 L bb succs l _ List.mem_cons_self, ?_⟩
          by_cases i : n ∈ succs
          · exact (U i H0 H1).2
          · rw [V (Or.inl i)]; exact PMap.gss _ H1 _ _
        · exact U H H0 H1
      · rw [V (by
          rcases H with H | H
          · exact Or.inl (fun h => H (List.mem_cons_of_mem _ h))
          · exact Or.inr H)]
        refine PMap.gso _ _ _ _ ?_
        intro e; subst e
        rcases H with H | H
        · exact H List.mem_cons_self
        · exact ba H

theorem propagate_successors_invariant :
    ∀ pc instr res rem,
    (code ! pc) = some instr →
    state_invariant L code successors transf entrypoint (state.mkstate res (pc :: rem)) →
    state_invariant L code successors transf entrypoint
      (propagate_successors L (basic_block_map code successors entrypoint) (successors instr)
                          (transf pc (res !! pc))
                          (state.mkstate res rem)) := by
  intro pc instr res rem CODE ⟨INV1, INV2⟩
  simp only at INV1 INV2
  generalize hl : transf pc (res !! pc) = l
  have V := propagate_successors_charact1 L (basic_block_map code successors entrypoint)
    (successors instr) l (state.mkstate res rem)
  have U := propagate_successors_charact2 L (basic_block_map code successors entrypoint)
    (successors instr) l (state.mkstate res rem)
  generalize hst1 : propagate_successors L (basic_block_map code successors entrypoint)
    (successors instr) l (state.mkstate res rem) = st1 at U V
  simp only at U V
  /- First part: BB entries remain at top -/
  refine ⟨fun n H => ?_, fun n => ?_⟩
  · rw [(U n).2 (Or.inr H)]; exact INV1 n H
  /- Second part: monotonicity -/
  by_cases e : pc = n
  · /- Case 1: n = pc -/
    subst e
    right; intro instr0 s H H0 hs
    rw [CODE] at H; cases H
    have E : st1.aval !! pc = res !! pc := by
      by_cases i : pc ∈ successors instr
      · exact (U pc).2 (Or.inr (no_self_loop code successors entrypoint pc instr CODE i))
      · exact (U pc).2 (Or.inl i)
    rw [E, hl]
    by_cases BB : basic_block_map code successors entrypoint s = true
    · rw [(U s).2 (Or.inr BB), INV1 s BB]; exact L.top_ge _
    · rw [((U s).1 H0 (by simpa using BB) hs).2]; exact L.refl_ge _
  · /- Case 2: n <> pc -/
    rcases INV2 n with H | H
    · /- Case 2.1: n was already in worklist, still is -/
      rcases List.mem_cons.mp H with H | H
      · exact absurd H.symm e
      · left; exact V H
    · /- Case 2.2: n was not in worklist -/
      have INV3 : ∀ s instr', (code ! n) = some instr' → s ∈ successors instr' → 0 < s →
          st1.aval !! s = res !! s := by
        /- Amazingly, successors of n do not change.  The only way
           they could change is if they were successors of pc as well,
           but that gives them two different predecessors, so
           they are basic block heads, and thus do not change! -/
        intro s instr' H1 H2 hs
        apply (U s).2
        by_cases i : s ∈ successors instr
        · exact Or.inr (multiple_predecessors code successors entrypoint s pc instr n instr' hs
            CODE i H1 H2 e)
        · exact Or.inl i
      by_cases i : n ∈ successors instr
      · /- Case 2.2.1: n is a successor of pc. Either it is in the
           worklist or it did not change -/
        by_cases BB : basic_block_map code successors entrypoint n = true
        · right; intro instr' s H1 H2 hs
          rw [(U n).2 (Or.inr BB), INV3 s instr' H1 H2 hs]
          exact H instr' s H1 H2 hs
        · by_cases hn : 0 < n
          · left; exact ((U n).1 i (by simpa using BB) hn).1
          · right; intro instr' s H1
            rw [Nat.eq_zero_of_not_pos hn, CompCert.PTree.get_zero] at H1; cases H1
      · /- Case 2.2.2: n is not a successor of pc. It did not change. -/
        right; intro instr' s H1 H2 hs
        rw [(U n).2 (Or.inl i), INV3 s instr' H1 H2 hs]
        exact H instr' s H1 H2 hs

theorem propagate_successors_invariant_2 :
    ∀ pc res rem,
    (code ! pc) = none →
    state_invariant L code successors transf entrypoint (state.mkstate res (pc :: rem)) →
    state_invariant L code successors transf entrypoint (state.mkstate res rem) := by
  intro pc res rem CODE ⟨INV1, INV2⟩
  simp only at INV1 INV2
  refine ⟨INV1, fun n => ?_⟩
  rcases INV2 n with U | U
  · rcases List.mem_cons.mp U with U | U
    · subst U; right; intro instr s H; rw [CODE] at H; cases H
    · exact Or.inl U
  · exact Or.inr U

theorem initial_state_invariant :
    state_invariant L code successors transf entrypoint
      (state.mkstate (PMap.init L.top)
        (basic_block_list code (basic_block_map code successors entrypoint))) := by
  refine ⟨fun n _ => PMap.gi _ _, fun n => Or.inr (fun instr s _ _ _ => ?_)⟩
  simp only [PMap.gi]
  exact L.top_ge _

theorem analyze_invariant :
    ∀ res,
    fixpoint L code successors transf entrypoint = some res →
    state_invariant L code successors transf entrypoint (state.mkstate res []) := by
  intro res H
  unfold fixpoint at H
  refine PrimIter.iterate_prop (step L code successors transf (basic_block_map code successors entrypoint))
    (state_invariant L code successors transf entrypoint)
    (fun res => state_invariant L code successors transf entrypoint (state.mkstate res []))
    (fun st INV => ?_) _ res H (initial_state_invariant L code successors transf entrypoint)
  obtain ⟨stin, stwrk⟩ := st
  unfold step
  simp only
  match stwrk with
  | [] => exact INV
  | pc :: rem =>
    simp only
    cases CODE : PTree.get pc code with
    | some instr =>
      exact propagate_successors_invariant L code successors transf entrypoint
        pc instr stin rem CODE INV
    | none =>
      exact propagate_successors_invariant_2 L code successors transf entrypoint
        pc stin rem CODE INV

-- Lean: `propagate_successors` keeps the default of the map.
private theorem propagate_successors_default :
    ∀ (bb : bbmap) succs (l : L.t) (st : state L),
      (propagate_successors L bb succs l st).aval.default = st.aval.default := by
  intro bb succs
  induction succs with
  | nil => intro l st; rfl
  | cons a succs IH =>
    intro l st
    simp only [propagate_successors]
    split
    · exact IH l st
    · exact IH l _

-- Lean: the result maps the key `0` (never stored) to its default `L.top`.
private theorem fixpoint_default :
    ∀ res,
    fixpoint L code successors transf entrypoint = some res → res.default = L.top := by
  intro res H
  unfold fixpoint at H
  refine PrimIter.iterate_prop (step L code successors transf (basic_block_map code successors entrypoint))
    (fun st => st.aval.default = L.top) (fun res => res.default = L.top)
    (fun st INV => ?_) _ res H rfl
  obtain ⟨stin, stwrk⟩ := st
  unfold step
  simp only at INV ⊢
  match stwrk with
  | [] => exact INV
  | pc :: rem =>
    simp only
    cases CODE : PTree.get pc code with
    | some instr => simp only; rw [propagate_successors_default]; exact INV
    | none => exact INV

/-! ## Correctness of the returned solution -/

theorem fixpoint_solution :
    ∀ res n instr s,
    fixpoint L code successors transf entrypoint = some res →
    (code ! n) = some instr → s ∈ successors instr →
    L.ge (res !! s) (transf n (res !! n)) := by
  intro res n instr s H H0 H1
  by_cases hs : 0 < s
  · obtain ⟨_, H4⟩ := analyze_invariant L code successors transf entrypoint res H
    rcases H4 n with H5 | H5
    · exact absurd H5 List.not_mem_nil
    · exact H5 instr s H0 H1 hs
  · rw [Nat.eq_zero_of_not_pos hs]
    have : res !! 0 = L.top := by
      unfold PMap.get; rw [CompCert.PTree.get_zero]
      exact fixpoint_default L code successors transf entrypoint res H
    rw [this]; exact L.top_ge _

theorem fixpoint_entry :
    ∀ res,
    fixpoint L code successors transf entrypoint = some res →
    res !! entrypoint = L.top := by
  intro res H
  obtain ⟨H1, _⟩ := analyze_invariant L code successors transf entrypoint res H
  apply H1
  unfold basic_block_map is_basic_block_head
  rw [if_pos rfl]

/-! ## Preservation of a property over solutions -/

def Pstate (st : state L) : Prop :=
  ∀ pc, P (st.aval !! pc)

theorem propagate_successors_P :
    ∀ bb l,
    P l →
    ∀ succs st,
    Pstate L P st →
    Pstate L P (propagate_successors L bb succs l st) := by
  intro bb l H succs
  induction succs with
  | nil => intro st H0; exact H0
  | cons a succs IHsuccs =>
    intro st H0
    simp only [propagate_successors]
    split
    · exact IHsuccs st H0
    · apply IHsuccs
      intro pc
      simp only
      by_cases e : pc = a ∧ 0 < a
      · rw [e.1, PMap.gss _ e.2]; exact H
      · by_cases e2 : pc = a
        · subst e2
          have : pc = 0 := Nat.eq_zero_of_not_pos (fun h => e ⟨rfl, h⟩)
          subst this
          have h0 := H0 0
          simp only [PMap.get, PMap.set, CompCert.PTree.get_zero] at h0 ⊢
          exact h0
        · rw [PMap.gso _ _ _ _ e2]; exact H0 pc

include Ptop Ptransf in
theorem fixpoint_invariant :
    ∀ res pc, fixpoint L code successors transf entrypoint = some res → P (res !! pc) := by
  intro res pc H
  unfold fixpoint at H
  refine PrimIter.iterate_prop (step L code successors transf (basic_block_map code successors entrypoint))
    (Pstate L P) (fun res => P (res !! pc))
    (fun st PS => ?_) _ res H (fun pc => by simp only [PMap.gi]; exact Ptop)
  obtain ⟨stin, stwrk⟩ := st
  unfold step
  simp only
  match stwrk with
  | [] => exact PS pc
  | p :: l =>
    simp only
    have PS2 : Pstate L P (state.mkstate stin l) := fun pc => PS pc
    cases CODE : PTree.get p code with
    | some instr =>
      simp only
      exact propagate_successors_P L P _ _ (Ptransf _ _ _ CODE (PS p)) _ _ PS2
    | none => exact PS2

end Solver

end

end BBlock_solver

/-! ## Node sets -/

/-! We now define implementations of the `NODE_SET` interface
  appropriate for forward and backward dataflow analysis.
  As mentioned earlier, we aim for a traversal of the CFG nodes
  in reverse postorder (for forward analysis) or postorder
  (for backward analysis).  We take advantage of the following
  fact, valid for all CFG generated by translation from Cminor:
  the enumeration `n-1`, `n-2`, ..., 3, 2, 1 where `n` is the
  top CFG node is a reverse postorder traversal.
  Therefore, for forward analysis, we will use an implementation
  of `NODE_SET` where the `pick` operation selects the
  greatest node in the working list.  For backward analysis,
  we will similarly pick the smallest node in the working list. -/

-- Rocq: Require Import Heaps.
open CompCert.Heaps

namespace NodeSetForward
  abbrev t := PHeap.t
  abbrev empty := PHeap.empty
  def add (n : positive) (s : t) : t := PHeap.insert n s
  def pick (s : t) :=
    match PHeap.findMax s with
    | some n => some (n, PHeap.deleteMax s)
    | none => none
  def all_nodes {A : Type} (code : PTree.t A) :=
    PTree.fold (fun s pc _instr => PHeap.insert pc s) code PHeap.empty
  abbrev In := PHeap.In

  theorem empty_spec :
    ∀ n, ¬In n empty := by
    intro n; exact PHeap.In_empty n

  theorem add_spec :
    ∀ n n' s, In n' (add n s) ↔ n = n' ∨ In n' s := by
    intro n n' s
    exact (PHeap.In_insert n s n').trans
      ⟨fun h => h.elim (fun e => Or.inl e.symm) Or.inr,
       fun h => h.elim (fun e => Or.inl e.symm) Or.inr⟩

  theorem pick_none :
    ∀ s n, pick s = none → ¬In n s := by
    intro s n
    unfold pick
    cases H : PHeap.findMax s with
    | some _ => intro H0; cases H0
    | none => intro _; exact PHeap.findMax_empty s n H

  theorem pick_some :
    ∀ s n s', pick s = some (n, s') →
    ∀ n', In n' s ↔ n = n' ∨ In n' s' := by
    intro s n s'
    unfold pick
    cases H : PHeap.findMax s with
    | some m =>
      intro H0 n'
      cases H0
      exact (PHeap.In_deleteMax s _ n' H).trans
        ⟨fun h => h.elim (fun e => Or.inl e.symm) Or.inr,
         fun h => h.elim (fun e => Or.inl e.symm) Or.inr⟩
    | none => intro H0; cases H0

  theorem all_nodes_spec :
    ∀ {A : Type} (code : PTree.t A) n instr,
    (code ! n) = some instr → In n (all_nodes code) := by
    intro A code n instr
    unfold all_nodes
    refine PTree_Properties.fold_rec _ (fun m set => (m ! n) = some instr → In n set)
      _ _ ?_ ?_ ?_
    · /- extensionality -/
      intro m m' a H H0 H1; exact H0 (by rw [H]; exact H1)
    · /- base case -/
      intro H; rw [PTree.gempty] at H; cases H
    · /- inductive case -/
      intro m a k v H H0 H1 H2
      have hn : 0 < n := CompCert.PTree.get_pos H2
      rw [PTree.gsspec n hn] at H2
      refine (add_spec k n a).2 ?_
      by_cases e : n = k
      · exact Or.inl e.symm
      · rw [if_neg e] at H2; exact Or.inr (H1 H2)

  /-- Lean: Rocq's `NodeSetForward <: NODE_SET`. -/
  def instNODE_SET : NODE_SET where
    t := t
    empty := empty
    add := add
    pick := pick
    all_nodes := all_nodes
    In := In
    empty_spec := empty_spec
    add_spec := add_spec
    pick_none := pick_none
    pick_some := pick_some
    all_nodes_spec := all_nodes_spec
end NodeSetForward

namespace NodeSetBackward
  abbrev t := PHeap.t
  abbrev empty := PHeap.empty
  def add (n : positive) (s : t) : t := PHeap.insert n s
  def pick (s : t) :=
    match PHeap.findMin s with
    | some n => some (n, PHeap.deleteMin s)
    | none => none
  def all_nodes {A : Type} (code : PTree.t A) :=
    PTree.fold (fun s pc _instr => PHeap.insert pc s) code PHeap.empty
  abbrev In := PHeap.In

  theorem empty_spec :
    ∀ n, ¬In n empty := NodeSetForward.empty_spec

  theorem add_spec :
    ∀ n n' s, In n' (add n s) ↔ n = n' ∨ In n' s := NodeSetForward.add_spec

  theorem pick_none :
    ∀ s n, pick s = none → ¬In n s := by
    intro s n
    unfold pick
    cases H : PHeap.findMin s with
    | some _ => intro H0; cases H0
    | none => intro _; exact PHeap.findMin_empty s n H

  theorem pick_some :
    ∀ s n s', pick s = some (n, s') →
    ∀ n', In n' s ↔ n = n' ∨ In n' s' := by
    intro s n s'
    unfold pick
    cases H : PHeap.findMin s with
    | some m =>
      intro H0 n'
      cases H0
      exact (PHeap.In_deleteMin s _ n' H).trans
        ⟨fun h => h.elim (fun e => Or.inl e.symm) Or.inr,
         fun h => h.elim (fun e => Or.inl e.symm) Or.inr⟩
    | none => intro H0; cases H0

  theorem all_nodes_spec :
    ∀ {A : Type} (code : PTree.t A) n instr,
    (code ! n) = some instr → In n (all_nodes code) := NodeSetForward.all_nodes_spec

  /-- Lean: Rocq's `NodeSetBackward <: NODE_SET`. -/
  def instNODE_SET : NODE_SET where
    t := t
    empty := empty
    add := add
    pick := pick
    all_nodes := all_nodes
    In := In
    empty_spec := empty_spec
    add_spec := add_spec
    pick_none := pick_none
    pick_some := pick_some
    all_nodes_spec := all_nodes_spec
end NodeSetBackward

end CompCert.Kildall

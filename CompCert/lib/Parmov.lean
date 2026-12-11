/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-      Laurence Rideau, INRIA Sophia-Antipolis-Méditerranée           -/
/-      Bernard Paul Serpette, INRIA Sophia-Antipolis-Méditerranée     -/
/-      Xavier Leroy, INRIA Paris-Rocquencourt                         -/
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

-- Lean port of CompCert 3.17 lib/Parmov.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Parmov


/-! Translation of parallel moves into sequences of individual moves -/

/-! The ``parallel move'' problem, also known as ``parallel assignment'',
  is the following.  We are given a list of (source, destination) pairs
  of locations.  The goal is to find a sequence of elementary
  moves (`loc <- loc` assignments) such that, at the end of the sequence,
  location `dst` contains the value of location `src` at the beginning of
  the sequence, for each (`src`, `dst`) pairs in the given problem.
  Moreover, other locations should keep their values, except one register
  of each type, which can be used as temporaries in the generated sequences.

  The parallel move problem is trivial if the sources and destinations do
  not overlap.  For instance,
<<
  (R1, R2) <- (R3, R4)     becomes    R1 <- R3; R2 <- R4
>>
  However, arbitrary overlap is allowed between sources and destinations.
  This requires some care in ordering the individual moves, as in
<<
  (R1, R2) <- (R3, R1)     becomes    R2 <- R1; R1 <- R3
>>
  Worse, cycles (permutations) can require the use of temporaries, as in
<<
  (R1, R2, R3) <- (R2, R3, R1)   becomes   T <- R1; R1 <- R2; R2 <- R3; R3 <- T;
>>
  An amazing fact is that for any parallel move problem, at most one temporary
  (or in our case one integer temporary and one float temporary) is needed.

  The development in this section was designed by Laurence Rideau and
  Bernard Serpette.  It is described in the paper
  ``Tilting at windmills with Coq: Formal verification of
  a compilation algorithm for parallel moves'',
  #<A HREF="http://hal.inria.fr/inria-00176007">#
  http://hal.inria.fr/inria-00176007
  #</A># -/

-- Rocq: From Coq Require Import Relations Recdef.
-- Rocq: Require Import Axioms Coqlib.
open CompCert.Coqlib

section PARMOV

/-! # Registers, moves, and their semantics -/

/-! The development is parameterized by the type of registers,
    equipped with a decidable equality. -/

variable {reg : Type}
variable (reg_eq : ∀ (r1 r2 : reg), Decidable (r1 = r2))

/-! The `temp` function maps every register `r` to the register that
    should be used to save the value of `r` temporarily while performing
    a cyclic assignment involving `r`.  In the simplest case, there is
    only one such temporary register `rtemp` and `temp` is the constant
    function `fun r => rtemp`.  In more realistic cases, different temporary
    registers can be used to hold different values.  In the case of Compcert,
    we have two temporary registers, one for integer values and the other
    for floating-point values, and `temp` returns the appropriate temporary
    depending on the type of its argument. -/

variable (temp : reg → reg)

def is_temp (r : reg) : Prop := ∃ s, r = temp s

-- Lean: the type formers `moves`, `env` and `state` take the section's types `reg` (and `val`)
-- explicitly (they cannot be inferred from the other arguments, P4): `moves reg`, `env reg val`.
/-- A set of moves is a list of pairs of registers, of the form
    (source, destination). -/
abbrev moves (reg : Type) := List (reg × reg)  /- src -> dst -/

def srcs (m : moves reg) := List.map (@Prod.fst reg reg) m
def dests (m : moves reg) := List.map (@Prod.snd reg reg) m

/-! ## Semantics of moves -/

/-! The dynamic  semantics of moves is given in terms of environments.
    An environment is a mapping of registers to their current values. -/

variable {val : Type}
abbrev env (reg val : Type) := reg → val

theorem env_ext :
    ∀ (e1 e2 : env reg val),
    (∀ r, e1 r = e2 r) → e1 = e2 :=
  fun _ _ h => funext h

-- Lean: Rocq's `if reg_eq r' r then a else b` is `@ite _ (r' = r) (reg_eq r' r) a b` (the decider
-- is a section variable, P2), here and in `split_move`, `is_last_source` and `parmove_step`.
/-- The main operation over environments is update: it assigns
  a value `v` to a register `r` and preserves the values of other
  registers. -/
def update (r : reg) (v : val) (e : env reg val) : env reg val :=
  fun r' => @ite _ (r' = r) (reg_eq r' r) v (e r')

theorem update_s :
    ∀ r v (e : env reg val), update reg_eq r v e r = v := by
  intro r v e; exact if_pos rfl

theorem update_o :
    ∀ r v (e : env reg val) r', r' ≠ r → update reg_eq r v e r' = e r' := by
  intro r v e r' h; exact if_neg h

theorem update_ident :
    ∀ r (e : env reg val), update reg_eq r (e r) e = e := by
  intro r e; apply env_ext; intro r0; unfold update
  split
  · next h => subst h; rfl
  · rfl

theorem update_commut :
    ∀ r1 (v1 : val) r2 v2 e,
    r1 ≠ r2 →
    update reg_eq r1 v1 (update reg_eq r2 v2 e) = update reg_eq r2 v2 (update reg_eq r1 v1 e) := by
  intro r1 v1 r2 v2 e h; apply env_ext; intro r; unfold update
  split <;> split <;> simp_all

theorem update_twice :
    ∀ r (v : val) e,
    update reg_eq r v (update reg_eq r v e) = update reg_eq r v e := by
  intro r v e; apply env_ext; intro r0; unfold update
  split <;> rfl

/-- A list of moves `(src1, dst1), ..., (srcN, dstN)` can be given
  three different semantics, as environment transformers.
  The first semantics corresponds to a parallel assignment:
  `dst1, ..., dstN` are set to the initial values of `src1, ..., srcN`. -/
def exec_par (m : moves reg) (e : env reg val) : env reg val :=
  match m with
  | [] => e
  | (s, d) :: m' => update reg_eq d (e s) (exec_par m' e)

/-- The second semantics corresponds to a sequence of individual
  assignments: first, `dst1` is set to the initial value of `src1`;
  then, `dst2` is set to the current value of `src2` after the first
  assignment; etc. -/
def exec_seq (m : moves reg) (e : env reg val) : env reg val :=
  match m with
  | [] => e
  | (s, d) :: m' => exec_seq m' (update reg_eq d (e s) e)

/-- The third semantics is also sequential, but executes the moves
  in reverse order, starting with `srcN, dstN` and finishing with
  `src1, dst1`. -/
def exec_seq_rev (m : moves reg) (e : env reg val) : env reg val :=
  match m with
  | [] => e
  | (s, d) :: m' =>
      let e' := exec_seq_rev m' e
      update reg_eq d (e' s) e'

/-! # Specification of the non-deterministic algorithm -/

/-! Rideau and Serpette's parallel move compilation algorithm is first
   specified as a non-deterministic set of rewriting rules operating
   over triples `(mu, sigma, tau)` of moves.  We define these rules
   as an inductive predicate `transition` relating triples of moves,
   and its reflexive transitive closure `transitions`. -/

inductive state (reg : Type) : Type where
  | State (mu : moves reg) (sigma : moves reg) (tau : moves reg) : state reg
export state (State)

def no_read (mu : moves reg) (d : reg) : Prop :=
  ¬ d ∈ srcs mu

inductive transition : state reg → state reg → Prop where
  | tr_nop {mu1 r mu2 sigma tau} :
      transition (State (mu1 ++ (r, r) :: mu2) sigma tau)
                 (State (mu1 ++ mu2) sigma tau)
  | tr_start {mu1 s d mu2 tau} :
      transition (State (mu1 ++ (s, d) :: mu2) [] tau)
                 (State (mu1 ++ mu2) ((s, d) :: []) tau)
  | tr_push {mu1 d r mu2 s sigma tau} :
      transition (State (mu1 ++ (d, r) :: mu2) ((s, d) :: sigma) tau)
                 (State (mu1 ++ mu2) ((d, r) :: (s, d) :: sigma) tau)
  | tr_loop {mu sigma s d tau} :
      transition (State mu (sigma ++ (s, d) :: []) tau)
                 (State mu (sigma ++ (temp s, d) :: []) ((s, temp s) :: tau))
  | tr_pop {mu s0 d0 s1 d1 sigma tau} :
      no_read mu d1 → d1 ≠ s0 →
      transition (State mu ((s1, d1) :: (sigma ++ (s0, d0) :: [])) tau)
                 (State mu (sigma ++ (s0, d0) :: []) ((s1, d1) :: tau))
  | tr_last {mu s d tau} :
      no_read mu d →
      transition (State mu ((s, d) :: []) tau)
                 (State mu [] ((s, d) :: tau))
export transition (tr_nop tr_start tr_push tr_loop tr_pop tr_last)

-- Lean: Rocq's `clos_refl_trans` (standard library `Relations`, required above) has no Lean core
-- counterpart; it is defined here, with the constructors of Rocq's definition, for `transitions`
-- and `dtransitions` (no other mirror file uses it; P7 would move it to Coqlib's prelude block).
private inductive clos_refl_trans {A : Type} (R : A → A → Prop) : A → A → Prop where
  | rt_step {x y : A} : R x y → clos_refl_trans R x y
  | rt_refl (x : A) : clos_refl_trans R x x
  | rt_trans {x y z : A} : clos_refl_trans R x y → clos_refl_trans R y z → clos_refl_trans R x z
export clos_refl_trans (rt_step rt_refl rt_trans)

def transitions : state reg → state reg → Prop :=
  clos_refl_trans (transition temp)

/-! ## Well-formedness properties of states -/

/-! A state `mu, sigma, tau` is well-formed if the following properties hold:

- `mu` concatenated with `sigma` is a ``mill'', that is, no destination
  appears twice (predicate `is_mill` below).
- No temporary register appears in `mu` (predicate `move_no_temp`).
- No temporary register appears in `sigma` except perhaps as the source
  of the last move in `sigma` (predicate `temp_last`).
- `sigma` is a ``path'', that is, the source of a move is the destination
  of the following move.
-/

def is_mill (m : moves reg) : Prop :=
  list_norepet (dests m)

def is_not_temp (r : reg) : Prop :=
  ∀ d, r ≠ temp d

def move_no_temp (m : moves reg) : Prop :=
  ∀ s d, (s, d) ∈ m → is_not_temp temp s ∧ is_not_temp temp d

-- Lean: `s` is unused, as in Rocq.
set_option linter.unusedVariables false in
def temp_last (m : moves reg) : Prop :=
  match List.reverse m with
  | [] => True
  | (s, d) :: m' => is_not_temp temp d ∧ move_no_temp temp m'

-- Lean: `s0` is unused, as in Rocq.
set_option linter.unusedVariables false in
def is_first_dest (m : moves reg) (d : reg) : Prop :=
  match m with
  | [] => True
  | (s0, d0) :: _ => d = d0

inductive is_path : moves reg → Prop where
  | is_path_nil :
      is_path []
  | is_path_cons {s d m} :
      is_first_dest m s →
      is_path m →
      is_path ((s, d) :: m)
export is_path (is_path_nil is_path_cons)

inductive state_wf : state reg → Prop where
  | state_wf_intro {mu sigma tau} :
      is_mill (mu ++ sigma) →
      move_no_temp temp mu →
      temp_last temp sigma →
      is_path sigma →
      state_wf (State mu sigma tau)
export state_wf (state_wf_intro)

/-! Some trivial properties of srcs and dests. -/

theorem dests_append :
    ∀ (m1 m2 : moves reg), dests (m1 ++ m2) = dests m1 ++ dests m2 := by
  intro m1 m2; unfold dests; exact List.map_append

theorem dests_decomp :
    ∀ (m1 : moves reg) s d m2, dests (m1 ++ (s, d) :: m2) = dests m1 ++ d :: dests m2 := by
  intro m1 s d m2; unfold dests; simp

theorem srcs_append :
    ∀ (m1 m2 : moves reg), srcs (m1 ++ m2) = srcs m1 ++ srcs m2 := by
  intro m1 m2; unfold srcs; exact List.map_append

theorem srcs_decomp :
    ∀ (m1 : moves reg) s d m2, srcs (m1 ++ (s, d) :: m2) = srcs m1 ++ s :: srcs m2 := by
  intro m1 s d m2; unfold srcs; simp

-- Lean: Rocq's `List.combine` is Lean's `List.zip` (same truncation to the shorter list).
theorem srcs_dests_combine :
    ∀ (s d : List reg),
    List.length s = List.length d →
    srcs (List.zip s d) = s ∧
    dests (List.zip s d) = d := by
  intro s d h
  exact ⟨List.map_fst_zip (Nat.le_of_eq h), List.map_snd_zip (Nat.le_of_eq h.symm)⟩

/-! Some properties of `is_mill` and `dests_disjoint`. -/

def dests_disjoint (m1 m2 : moves reg) : Prop :=
  list_disjoint (dests m1) (dests m2)

theorem dests_disjoint_sym :
    ∀ (m1 m2 : moves reg),
    dests_disjoint m1 m2 ↔ dests_disjoint m2 m1 := by
  unfold dests_disjoint; intro m1 m2
  exact ⟨list_disjoint_sym _ _, list_disjoint_sym _ _⟩

theorem dests_disjoint_cons_left :
    ∀ (m1 : moves reg) s d m2,
    dests_disjoint ((s, d) :: m1) m2 ↔
    dests_disjoint m1 m2 ∧ ¬ d ∈ dests m2 := by
  unfold dests_disjoint list_disjoint dests; intro m1 s d m2
  simp only [List.map_cons, List.mem_cons]
  constructor
  · intro H; exact ⟨fun x y hx hy => H x y (Or.inr hx) hy, fun hd => H d d (Or.inl rfl) hd rfl⟩
  · intro ⟨H, H0⟩ x y hx hy
    rcases hx with hx | hx
    · intro e; subst hx e; exact H0 hy
    · exact H x y hx hy

theorem dests_disjoint_cons_right :
    ∀ (m1 : moves reg) s d m2,
    dests_disjoint m1 ((s, d) :: m2) ↔
    dests_disjoint m1 m2 ∧ ¬ d ∈ dests m1 := by
  intro m1 s d m2
  rw [dests_disjoint_sym, dests_disjoint_cons_left, dests_disjoint_sym]

theorem dests_disjoint_append_left :
    ∀ (m1 m2 m3 : moves reg),
    dests_disjoint (m1 ++ m2) m3 ↔
    dests_disjoint m1 m3 ∧ dests_disjoint m2 m3 := by
  unfold dests_disjoint list_disjoint; intro m1 m2 m3
  rw [dests_append]; simp only [List.mem_append]
  constructor
  · intro H; exact ⟨fun x y hx hy => H x y (Or.inl hx) hy, fun x y hx hy => H x y (Or.inr hx) hy⟩
  · intro ⟨H1, H2⟩ x y hx hy
    rcases hx with hx | hx
    · exact H1 x y hx hy
    · exact H2 x y hx hy

theorem dests_disjoint_append_right :
    ∀ (m1 m2 m3 : moves reg),
    dests_disjoint m1 (m2 ++ m3) ↔
    dests_disjoint m1 m2 ∧ dests_disjoint m1 m3 := by
  intro m1 m2 m3
  rw [dests_disjoint_sym, dests_disjoint_append_left, dests_disjoint_sym m2, dests_disjoint_sym m3]

theorem is_mill_cons :
    ∀ s d (m : moves reg),
    is_mill ((s, d) :: m) ↔
    is_mill m ∧ ¬ d ∈ dests m := by
  unfold is_mill; intro s d m
  simp only [dests, List.map_cons]
  constructor
  · intro H; cases H with | list_norepet_cons _ _ h1 h2 => exact ⟨h2, h1⟩
  · intro ⟨h1, h2⟩; exact list_norepet_cons _ _ h2 h1

theorem is_mill_append :
    ∀ (m1 m2 : moves reg),
    is_mill (m1 ++ m2) ↔
    is_mill m1 ∧ is_mill m2 ∧ dests_disjoint m1 m2 := by
  unfold is_mill dests_disjoint; intro m1 m2; rw [dests_append]
  apply list_norepet_app

/-! Some properties of `move_no_temp`. -/

theorem move_no_temp_append :
    ∀ (m1 m2 : moves reg),
    move_no_temp temp m1 → move_no_temp temp m2 → move_no_temp temp (m1 ++ m2) := by
  intro m1 m2 H H0 s d H1
  rcases List.mem_append.mp H1 with h | h
  · exact H s d h
  · exact H0 s d h

theorem move_no_temp_rev :
    ∀ (m : moves reg), move_no_temp temp (List.reverse m) → move_no_temp temp m := by
  intro m H s d H1; apply H; exact List.mem_reverse.mpr H1

/-! Some properties of `temp_last`. -/

theorem temp_last_change_last_source :
    ∀ s d s' (sigma : moves reg),
    temp_last temp (sigma ++ (s, d) :: []) →
    temp_last temp (sigma ++ (s', d) :: []) := by
  intro s d s' sigma; unfold temp_last
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]
  exact id

theorem temp_last_push :
    ∀ s1 d1 s2 d2 (sigma : moves reg),
    temp_last temp ((s2, d2) :: sigma) →
    is_not_temp temp s1 → is_not_temp temp d1 →
    temp_last temp ((s1, d1) :: (s2, d2) :: sigma) := by
  intro s1 d1 s2 d2 sigma H H0 H1; unfold temp_last at *
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at *
  cases hr : List.reverse sigma with
  | nil =>
    rw [hr] at H; simp only [List.nil_append] at H ⊢
    refine ⟨H.1, ?_⟩
    intro s d h; simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨H0, H1⟩
  | cons p m' =>
    obtain ⟨sN, dN⟩ := p
    rw [hr] at H; simp only [List.cons_append] at H ⊢
    refine ⟨H.1, ?_⟩
    intro s d h
    simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with h | h | ⟨rfl, rfl⟩
    · exact H.2 s d (List.mem_append_left _ h)
    · obtain ⟨rfl, rfl⟩ := h; exact H.2 _ _ (List.mem_append_right _ List.mem_cons_self)
    · exact ⟨H0, H1⟩

theorem temp_last_pop :
    ∀ s1 d1 (sigma : moves reg) s2 d2,
    temp_last temp ((s1, d1) :: (sigma ++ (s2, d2) :: [])) →
    temp_last temp (sigma ++ (s2, d2) :: []) := by
  intro s1 d1 sigma s2 d2
  unfold temp_last
  simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
    List.cons_append]
  intro ⟨H0, H1⟩
  exact ⟨H0, fun s d h => H1 s d (List.mem_append_left _ h)⟩

/-! Some properties of `is_path`. -/

theorem is_path_pop :
    ∀ s d (m : moves reg),
    is_path ((s, d) :: m) → is_path m := by
  intro s d m H; cases H with | is_path_cons _ h => exact h

theorem is_path_change_last_source :
    ∀ (s s' d : reg) sigma,
    is_path (sigma ++ (s, d) :: []) →
    is_path (sigma ++ (s', d) :: []) := by
  intro s s' d sigma
  induction sigma with
  | nil => intro _; exact is_path_cons trivial is_path_nil
  | cons a sigma IH =>
    obtain ⟨s1, d1⟩ := a
    intro H; cases H with
    | is_path_cons H2 H3 =>
      refine is_path_cons ?_ (IH H3)
      cases sigma with
      | nil => exact H2
      | cons b sigma' => obtain ⟨_, _⟩ := b; exact H2

theorem path_sources_dests :
    ∀ (s0 d0 : reg) sigma,
    is_path (sigma ++ (s0, d0) :: []) →
    srcs (sigma ++ (s0, d0) :: []) ⊆
              (s0 :: dests (sigma ++ (s0, d0) :: [])) := by
  intro s0 d0 sigma
  induction sigma with
  | nil => intro _ x hx; simp [srcs] at hx; exact List.mem_cons.mpr (Or.inl hx)
  | cons a sigma IH =>
    obtain ⟨s, d⟩ := a
    intro H; cases H with
    | is_path_cons H2 H3 =>
      change is_first_dest (sigma ++ (s0, d0) :: []) s at H2
      change is_path (sigma ++ (s0, d0) :: []) at H3
      have hs : s ∈ dests (sigma ++ (s0, d0) :: []) := by
        generalize hm : sigma ++ (s0, d0) :: [] = m at H2 ⊢
        cases m with
        | nil => simp at hm
        | cons b m' => obtain ⟨_, _⟩ := b; simp only [is_first_dest] at H2; simp [dests, H2]
      have IH' := IH H3
      intro x hx
      simp only [srcs, List.cons_append, List.map_cons, List.mem_cons] at hx
      simp only [dests, List.cons_append, List.map_cons, List.mem_cons]
      rcases hx with rfl | hx
      · exact Or.inr (Or.inr hs)
      · rcases List.mem_cons.mp (IH' hx) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem no_read_path :
    ∀ d1 (sigma : moves reg) s0 d0,
    d1 ≠ s0 →
    is_path (sigma ++ (s0, d0) :: []) →
    ¬ d1 ∈ dests (sigma ++ (s0, d0) :: []) →
    no_read (sigma ++ (s0, d0) :: []) d1 := by
  intro d1 sigma s0 d0 H H0 H1
  have H2 := path_sources_dests _ _ _ H0
  intro H3
  rcases List.mem_cons.mp (H2 H3) with h | h
  · exact H h
  · exact H1 h

/-! To benefit from some proof automation, we populate a rewrite database
  with some of the properties above. -/

theorem notin_dests_cons :
    ∀ x s d (m : moves reg),
    ¬ x ∈ dests ((s, d) :: m) ↔ x ≠ d ∧ ¬ x ∈ dests m := by
  intro x s d m; simp [dests]

theorem notin_dests_append :
    ∀ d (m1 m2 : moves reg),
    ¬ d ∈ dests (m1 ++ m2) ↔ ¬ d ∈ dests m1 ∧ ¬ d ∈ dests m2 := by
  intro d m1 m2; rw [dests_append, List.mem_append]; exact not_or

-- Rocq: Hint Rewrite is_mill_cons is_mill_append
-- Rocq:   dests_disjoint_cons_left dests_disjoint_cons_right
-- Rocq:   dests_disjoint_append_left dests_disjoint_append_right
-- Rocq:   notin_dests_cons notin_dests_append: pmov.
-- Lean: Rocq's `autorewrite with pmov` is this `simp only` with the lemmas of the database.
local syntax "autorewrite_pmov" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| autorewrite_pmov $[$loc]?) =>
    `(tactic| simp only [is_mill_cons, is_mill_append,
        dests_disjoint_cons_left, dests_disjoint_cons_right,
        dests_disjoint_append_left, dests_disjoint_append_right,
        notin_dests_cons, notin_dests_append] $[$loc]?)

/-! ## Transitions preserve well-formedness -/

theorem transition_preserves_wf :
    ∀ st st',
    transition temp st st' → state_wf temp st → state_wf temp st' := by
  intro st st' h WF
  cases h with
  | tr_nop =>
    cases WF with
    | state_wf_intro A B C D =>
    autorewrite_pmov at A
    refine state_wf_intro ?_ ?_ C D
    · autorewrite_pmov; grind
    · intro s d h; exact B s d (list_in_insert _ _ _ _ h)
  | @tr_start mu1 s d mu2 tau =>
    cases WF with
    | state_wf_intro A B C D =>
    autorewrite_pmov at A
    refine state_wf_intro ?_ ?_ ?_ ?_
    · autorewrite_pmov; grind
    · intro s d h; exact B s d (list_in_insert _ _ _ _ h)
    · refine ⟨(B s d (List.mem_append_right _ List.mem_cons_self)).2, ?_⟩
      intro s d h; cases h
    · exact is_path_cons trivial is_path_nil
  | @tr_push mu1 d r mu2 s sigma tau =>
    cases WF with
    | state_wf_intro A B C D =>
    autorewrite_pmov at A
    refine state_wf_intro ?_ ?_ ?_ ?_
    · autorewrite_pmov; grind
    · intro s d h; exact B s d (list_in_insert _ _ _ _ h)
    · have := B d r (List.mem_append_right _ List.mem_cons_self)
      exact temp_last_push temp _ _ _ _ _ C this.1 this.2
    · exact is_path_cons rfl D
  | tr_loop =>
    cases WF with
    | state_wf_intro A B C D =>
    refine state_wf_intro ?_ B ?_ ?_
    · simpa [is_mill, dests] using A
    · exact temp_last_change_last_source temp _ _ _ _ C
    · exact is_path_change_last_source _ _ _ _ D
  | tr_pop =>
    cases WF with
    | state_wf_intro A B C D =>
    autorewrite_pmov at A
    refine state_wf_intro ?_ B ?_ ?_
    · autorewrite_pmov; grind
    · exact temp_last_pop temp _ _ _ _ _ C
    · exact is_path_pop _ _ _ D
  | tr_last =>
    cases WF with
    | state_wf_intro A B C D =>
    autorewrite_pmov at A
    refine state_wf_intro ?_ B trivial is_path_nil
    · rw [List.append_nil]; exact A.1

theorem transitions_preserve_wf :
    ∀ st st', transitions temp st st' → state_wf temp st → state_wf temp st' := by
  intro st st' h
  induction h with
  | rt_step h => exact transition_preserves_wf temp _ _ h
  | rt_refl => exact id
  | rt_trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

/-! ## Transitions preserve semantics -/

/-- We define the semantics of states as follows.
  For a triple `mu, sigma, tau`, we perform the moves `tau` in
  reverse sequential order, then the moves `mu ++ sigma` in parallel. -/
def statemove (st : state reg) (e : env reg val) :=
  match st with
  | State mu sigma tau => exec_par reg_eq (mu ++ sigma) (exec_seq_rev reg_eq tau e)

/-! In preparation to showing that transitions preserve semantics,
  we prove various properties of the parallel and sequential interpretations
  of moves. -/

theorem exec_par_outside :
    ∀ m (e : env reg val) r, ¬ r ∈ dests m → exec_par reg_eq m e r = e r := by
  intro m e r
  induction m with
  | nil => intro _; rfl
  | cons a m IHm =>
    obtain ⟨s, d⟩ := a
    intro H
    rw [notin_dests_cons] at H
    simp only [exec_par]
    rw [update_o _ _ _ _ _ H.1]; exact IHm H.2

theorem exec_par_lift :
    ∀ m1 s d m2 (e : env reg val),
    ¬ d ∈ dests m1 →
    exec_par reg_eq (m1 ++ (s, d) :: m2) e = exec_par reg_eq ((s, d) :: (m1 ++ m2)) e := by
  intro m1 s d m2 e
  induction m1 with
  | nil => intro _; rfl
  | cons a m1 IHm1 =>
    obtain ⟨s0, d0⟩ := a
    intro H
    rw [notin_dests_cons] at H
    simp only [List.cons_append, exec_par]
    rw [IHm1 H.2]; simp only [exec_par]
    exact update_commut _ _ _ _ _ _ (Ne.symm H.1)

theorem exec_par_ident :
    ∀ m1 r m2 (e : env reg val),
    is_mill (m1 ++ (r, r) :: m2) →
    exec_par reg_eq (m1 ++ (r, r) :: m2) e = exec_par reg_eq (m1 ++ m2) e := by
  intro m1 r m2 e H
  autorewrite_pmov at H
  rw [exec_par_lift _ _ _ _ _ _ H.2.2.2]; simp only [exec_par]
  conv => rhs; rw [← update_ident reg_eq r (exec_par reg_eq (m1 ++ m2) e)]
  rw [exec_par_outside]
  autorewrite_pmov; exact ⟨H.2.2.2, H.2.1.2⟩

theorem exec_seq_app :
    ∀ m1 m2 (e : env reg val),
    exec_seq reg_eq (m1 ++ m2) e = exec_seq reg_eq m2 (exec_seq reg_eq m1 e) := by
  intro m1
  induction m1 with
  | nil => intro _ _; rfl
  | cons a m1 IHm1 =>
    obtain ⟨s, d⟩ := a
    intro m2 e; simp only [List.cons_append, exec_seq]; rw [IHm1]

theorem exec_seq_rev_app :
    ∀ m1 m2 (e : env reg val),
    exec_seq_rev reg_eq (m1 ++ m2) e = exec_seq_rev reg_eq m1 (exec_seq_rev reg_eq m2 e) := by
  intro m1
  induction m1 with
  | nil => intro _ _; rfl
  | cons a m1 IHm1 =>
    obtain ⟨s, d⟩ := a
    intro m2 e; simp only [List.cons_append, exec_seq_rev]; rw [IHm1]

theorem exec_seq_exec_seq_rev :
    ∀ m (e : env reg val),
    exec_seq_rev reg_eq m e = exec_seq reg_eq (List.reverse m) e := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons a m IHm =>
    obtain ⟨s, d⟩ := a
    intro e; rw [List.reverse_cons, exec_seq_app]; simp only [exec_seq, exec_seq_rev]; rw [IHm]

theorem exec_seq_rev_exec_seq :
    ∀ m (e : env reg val),
    exec_seq reg_eq m e = exec_seq_rev reg_eq (List.reverse m) e := by
  intro m e
  have := exec_seq_exec_seq_rev reg_eq (List.reverse m) e
  rw [List.reverse_reverse] at this; exact this.symm

theorem exec_par_update_no_read :
    ∀ s d m (e : env reg val),
    no_read m d →
    ¬ d ∈ dests m →
    exec_par reg_eq m (update reg_eq d (e s) e) =
    update reg_eq d (e s) (exec_par reg_eq m e) := by
  unfold no_read; intro s d m e
  induction m with
  | nil => intro _ _; rfl
  | cons a m IHm =>
    obtain ⟨s0, d0⟩ := a
    intro H H0
    simp only [srcs, List.map_cons, List.mem_cons, not_or] at H
    rw [notin_dests_cons] at H0
    simp only [exec_par]
    rw [IHm H.2 H0.2, update_o _ _ _ _ _ (Ne.symm H.1), update_commut _ _ _ _ _ _ (Ne.symm H0.1)]

theorem exec_par_append_eq :
    ∀ m1 m2 m3 (e2 e3 : env reg val),
    exec_par reg_eq m2 e2 = exec_par reg_eq m3 e3 →
    (∀ r, r ∈ srcs m1 → e2 r = e3 r) →
    exec_par reg_eq (m1 ++ m2) e2 = exec_par reg_eq (m1 ++ m3) e3 := by
  intro m1
  induction m1 with
  | nil => intro _ _ _ _ H _; exact H
  | cons a m1 IHm1 =>
    obtain ⟨s, d⟩ := a
    intro m2 m3 e2 e3 H H0
    simp only [srcs, List.map_cons, List.mem_cons] at H0
    simp only [List.cons_append, exec_par]
    rw [H0 s (Or.inl rfl), IHm1 m2 m3 e2 e3 H (fun r h => H0 r (Or.inr h))]

theorem exec_par_combine :
    ∀ (e : env reg val) sl dl,
    List.length sl = List.length dl →
    list_norepet dl →
    let e' := exec_par reg_eq (List.zip sl dl) e
    List.map e' dl = List.map e sl ∧
    (∀ l, ¬ l ∈ dl → e' l = e l) := by
  intro e sl
  induction sl with
  | nil =>
    intro dl H _
    cases dl with
    | nil => exact ⟨rfl, fun _ _ => rfl⟩
    | cons _ _ => simp at H
  | cons a sl IHsl =>
    intro dl H H0
    cases dl with
    | nil => simp at H
    | cons b dl =>
    cases H0 with
    | list_norepet_cons _ _ H3 H4 =>
    have H' : List.length sl = List.length dl := by simpa using H
    obtain ⟨A, B⟩ := IHsl dl H' H4
    simp only [List.zip_cons_cons, exec_par, List.map_cons]
    refine ⟨?_, ?_⟩
    · rw [update_s, ← A]
      congr 1
      apply List.map_congr_left; intro x hx
      rw [update_o]; intro hxb; subst hxb; exact H3 hx
    · intro l hl
      simp only [List.mem_cons, not_or] at hl
      rw [update_o _ _ _ _ _ hl.1]; exact B l hl.2

/-- `env_equiv` is an equivalence relation between environments
  capturing the fact that two environments assign the same values to
  non-temporary registers, but can disagree on the values of temporary
  registers. -/
def env_equiv (e1 e2 : env reg val) : Prop :=
  ∀ r, is_not_temp temp r → e1 r = e2 r

theorem env_equiv_refl :
    ∀ (e : env reg val), env_equiv temp e e := by
  unfold env_equiv; intros; rfl

theorem env_equiv_refl' :
    ∀ (e1 e2 : env reg val), e1 = e2 → env_equiv temp e1 e2 := by
  unfold env_equiv; intro e1 e2 H _ _; rw [H]

theorem env_equiv_sym :
    ∀ (e1 e2 : env reg val), env_equiv temp e1 e2 → env_equiv temp e2 e1 := by
  unfold env_equiv; intro e1 e2 H r h; exact (H r h).symm

theorem env_equiv_trans :
    ∀ (e1 e2 e3 : env reg val),
    env_equiv temp e1 e2 → env_equiv temp e2 e3 → env_equiv temp e1 e3 := by
  unfold env_equiv; intro e1 e2 e3 H H0 r h; exact (H r h).trans (H0 r h)

theorem exec_par_env_equiv :
    ∀ m (e1 e2 : env reg val),
    move_no_temp temp m →
    env_equiv temp e1 e2 →
    env_equiv temp (exec_par reg_eq m e1) (exec_par reg_eq m e2) := by
  unfold move_no_temp; intro m
  induction m with
  | nil => intro _ _ _ H0; exact H0
  | cons a m IHm =>
    obtain ⟨s, d⟩ := a
    intro e1 e2 H H0 r hr
    simp only [exec_par, update]
    split
    · exact H0 s (H s d List.mem_cons_self).1
    · exact IHm e1 e2 (fun s d h => H s d (List.mem_cons_of_mem _ h)) H0 r hr

/-! The proof that transitions preserve semantics (up to the values of
  temporary registers) follows. -/

theorem transition_preserves_semantics :
    ∀ st st' (e : env reg val),
    transition temp st st' → state_wf temp st →
    env_equiv temp (statemove reg_eq st' e) (statemove reg_eq st e) := by
  intro st st' e h WF
  cases h with
  | @tr_nop mu1 r mu2 sigma tau =>
    cases WF with
    | state_wf_intro A B C D =>
    apply env_equiv_refl'; simp only [statemove]
    simp only [List.append_assoc, List.cons_append]
    symm; apply exec_par_ident
    rw [List.append_assoc] at A; exact A
  | @tr_start mu1 s d mu2 tau =>
    cases WF with
    | state_wf_intro A B C D =>
    apply env_equiv_refl'; simp only [statemove]
    autorewrite_pmov at A
    have h1 : ¬ d ∈ dests (mu1 ++ mu2) := by autorewrite_pmov; grind
    have h2 : ¬ d ∈ dests mu1 := by grind
    rw [exec_par_lift reg_eq (mu1 ++ mu2) s d _ _ h1]
    simp only [List.append_nil]
    rw [exec_par_lift reg_eq mu1 s d _ _ h2]
  | @tr_push mu1 d r mu2 s sigma tau =>
    cases WF with
    | state_wf_intro A B C D =>
    apply env_equiv_refl'; simp only [statemove]
    autorewrite_pmov at A
    have h1 : ¬ r ∈ dests (mu1 ++ mu2) := by autorewrite_pmov; grind
    have h3 : ¬ r ∈ dests mu1 := by grind
    rw [exec_par_lift reg_eq (mu1 ++ mu2) d r _ _ h1]
    simp only [List.append_assoc, List.cons_append]
    rw [exec_par_lift reg_eq mu1 d r _ _ h3]
  | @tr_loop mu sigma s d tau =>
    cases WF with
    | state_wf_intro A B C D =>
    simp only [statemove]; simp only [exec_seq_rev]
    generalize exec_seq_rev reg_eq tau e = e1
    autorewrite_pmov at A
    simp only [← List.append_assoc]
    have H : ¬ d ∈ dests (mu ++ sigma) := by autorewrite_pmov; grind
    rw [exec_par_lift _ _ _ _ _ _ H, exec_par_lift _ _ _ _ _ _ H]
    simp only [exec_par, List.append_nil]
    have H0 : move_no_temp temp (mu ++ sigma) := by
      unfold temp_last at C
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append] at C
      exact move_no_temp_append temp _ _ B (move_no_temp_rev temp _ C.2)
    have H1 : env_equiv temp (update reg_eq (temp s) (e1 s) e1) e1 := by
      intro r hr; exact update_o _ _ _ _ _ (hr s)
    have H2 : env_equiv temp (exec_par reg_eq (mu ++ sigma) (update reg_eq (temp s) (e1 s) e1))
        (exec_par reg_eq (mu ++ sigma) e1) := exec_par_env_equiv reg_eq temp _ _ _ H0 H1
    intro r hr; unfold update; split
    · exact update_s reg_eq (temp s) (e1 s) e1
    · exact H2 r hr
  | @tr_pop mu s0 d0 s1 d1 sigma tau H H0 =>
    cases WF with
    | state_wf_intro A B C D =>
    apply env_equiv_refl'; simp only [statemove]; simp only [exec_seq_rev]
    generalize exec_seq_rev reg_eq tau e = e1
    autorewrite_pmov at A
    apply exec_par_append_eq
    · simp only [exec_par]
      apply exec_par_update_no_read
      · apply no_read_path _ _ _ _ H0 (is_path_pop _ _ _ D)
        autorewrite_pmov; grind
      · autorewrite_pmov; grind
    · intro r hr; apply update_o; intro e; subst e; exact H hr
  | @tr_last mu s d tau H =>
    cases WF with
    | state_wf_intro A B C D =>
    apply env_equiv_refl'; simp only [statemove]; simp only [exec_seq_rev]
    generalize exec_seq_rev reg_eq tau e = e1
    apply exec_par_append_eq
    · rfl
    · intro r hr; apply update_o; intro e; subst e; exact H hr

theorem transitions_preserve_semantics :
    ∀ st st' (e : env reg val),
    transitions temp st st' → state_wf temp st →
    env_equiv temp (statemove reg_eq st' e) (statemove reg_eq st e) := by
  intro st st' e h
  induction h with
  | rt_step h => exact transition_preserves_semantics reg_eq temp _ _ e h
  | rt_refl => intro _; exact env_equiv_refl temp _
  | @rt_trans x y z h1 _ ih1 ih2 =>
    intro WF
    exact env_equiv_trans temp _ (statemove reg_eq y e) _
      (ih2 (transitions_preserve_wf temp _ _ h1 WF)) (ih1 WF)

theorem state_wf_start :
    ∀ (mu : moves reg),
    move_no_temp temp mu →
    is_mill mu →
    state_wf temp (State mu [] []) := by
  intro mu H H0
  refine state_wf_intro ?_ H trivial is_path_nil
  rw [List.append_nil]; exact H0

/-- The main correctness result in this section is the following:
  if we can transition repeatedly from an initial state `mu, nil, nil`
  to a final state `nil, nil, tau`, then the sequential execution
  of the moves `rev tau` is semantically equivalent to the parallel
  execution of the moves `mu`. -/
theorem transitions_correctness :
    ∀ mu tau,
    move_no_temp temp mu →
    is_mill mu →
    transitions temp (State mu [] []) (State [] [] tau) →
    ∀ (e : env reg val), env_equiv temp (exec_seq reg_eq (List.reverse tau) e) (exec_par reg_eq mu e) := by
  intro mu tau H H0 H1 e
  have := transitions_preserve_semantics reg_eq temp _ _ e H1 (state_wf_start temp _ H H0)
  simp only [statemove, List.append_nil] at this
  rw [exec_seq_exec_seq_rev] at this; exact this

/-! # Determinisation of the transition relation -/

/-- We now define a deterministic variant `dtransition` of the
  transition relation `transition`.  `dtransition` is deterministic
  in the sense that at most one transition applies to a given state. -/
inductive dtransition : state reg → state reg → Prop where
  | dtr_nop {r mu tau} :
      dtransition (State ((r, r) :: mu) [] tau)
                  (State mu [] tau)
  | dtr_start {s d mu tau} :
      s ≠ d →
      dtransition (State ((s, d) :: mu) [] tau)
                  (State mu ((s, d) :: []) tau)
  | dtr_push {mu1 d r mu2 s sigma tau} :
      no_read mu1 d →
      dtransition (State (mu1 ++ (d, r) :: mu2) ((s, d) :: sigma) tau)
                  (State (mu1 ++ mu2) ((d, r) :: (s, d) :: sigma) tau)
  | dtr_loop_pop {mu s r0 d sigma tau} :
      no_read mu r0 →
      dtransition (State mu ((s, r0) :: (sigma ++ (r0, d) :: [])) tau)
                  (State mu (sigma ++ (temp r0, d) :: []) ((s, r0) :: (r0, temp r0) :: tau))
  | dtr_pop {mu s0 d0 s1 d1 sigma tau} :
      no_read mu d1 → d1 ≠ s0 →
      dtransition (State mu ((s1, d1) :: (sigma ++ (s0, d0) :: [])) tau)
                  (State mu (sigma ++ (s0, d0) :: []) ((s1, d1) :: tau))
  | dtr_last {mu s d tau} :
      no_read mu d →
      dtransition (State mu ((s, d) :: []) tau)
                  (State mu [] ((s, d) :: tau))
export dtransition (dtr_nop dtr_start dtr_push dtr_loop_pop dtr_pop dtr_last)

def dtransitions : state reg → state reg → Prop :=
  clos_refl_trans (dtransition temp)

/-- Every deterministic transition corresponds to a sequence of
  non-deterministic transitions. -/
theorem transition_determ :
    ∀ st st',
    dtransition temp st st' →
    state_wf temp st →
    transitions temp st st' := by
  intro st st' h WF; unfold transitions
  cases h with
  | @dtr_nop r mu tau => exact rt_step (@tr_nop _ temp [] r mu [] tau)
  | @dtr_start s d mu tau => exact rt_step (@tr_start _ temp [] s d mu tau)
  | dtr_push => exact rt_step tr_push
  | @dtr_loop_pop mu s r0 d sigma tau H =>
    refine rt_trans
      (rt_step (@tr_loop _ temp mu ((s, r0) :: sigma) r0 d tau))
      (rt_step (tr_pop H ?_))
    cases WF with
    | state_wf_intro _ _ C _ =>
    unfold temp_last at C
    simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
      List.cons_append] at C
    exact (C.2 s r0 (List.mem_append_right _ List.mem_cons_self)).2 r0
  | dtr_pop H H0 => exact rt_step (tr_pop H H0)
  | dtr_last H => exact rt_step (tr_last H)

theorem transitions_determ :
    ∀ st st',
    dtransitions temp st st' →
    state_wf temp st →
    transitions temp st st' := by
  unfold transitions; intro st st' h
  induction h with
  | rt_step h => exact transition_determ temp _ _ h
  | rt_refl => intro _; exact rt_refl _
  | @rt_trans x y z h1 _ ih1 ih2 =>
    intro WF
    exact rt_trans (ih1 WF) (ih2 (transitions_preserve_wf temp x y (ih1 WF) WF))

/-- The semantic correctness of deterministic transitions follows. -/
theorem dtransitions_correctness :
    ∀ mu tau,
    move_no_temp temp mu →
    is_mill mu →
    dtransitions temp (State mu [] []) (State [] [] tau) →
    ∀ (e : env reg val), env_equiv temp (exec_seq reg_eq (List.reverse tau) e) (exec_par reg_eq mu e) := by
  intro mu tau H H0 H1
  apply transitions_correctness reg_eq temp _ _ H H0
  exact transitions_determ temp _ _ H1 (state_wf_start temp _ H H0)

/-! # The compilation function -/

/-! We now define a function that takes a well-formed parallel move `mu`
  and returns a sequence of elementary moves `tau` that is semantically
  equivalent.  We start by defining a number of auxiliary functions. -/

def split_move (m : moves reg) (r : reg) : Option (moves reg × reg × moves reg) :=
  match m with
  | [] => none
  | (s, d) :: tl =>
      @ite _ (s = r) (reg_eq s r)
        (some ([], d, tl))
        (match split_move tl r with
         | none => none
         | some (before, d', after) => some ((s, d) :: before, d', after))

-- Lean: `s` and `d` are unused in some cases, as in Rocq.
set_option linter.unusedVariables false in
def is_last_source (r : reg) (m : moves reg) : Bool :=
  match m with
  | [] => false
  | (s, d) :: [] =>
      @ite _ (s = r) (reg_eq s r) true false
  | (s, d) :: tl =>
      is_last_source r tl

-- Lean: `s` is unused, as in Rocq.
set_option linter.unusedVariables false in
def replace_last_source (r : reg) (m : moves reg) : moves reg :=
  match m with
  | [] => []
  | (s, d) :: [] => (r, d) :: []
  | s_d :: tl => s_d :: replace_last_source r tl

def final_state (st : state reg) : Bool :=
  match st with
  | State [] [] _ => true
  | _ => false

def parmove_step (st : state reg) : state reg :=
  match st with
  | State [] [] _ => st
  | State ((s, d) :: tl) [] l =>
      @ite _ (s = d) (reg_eq s d)
        (State tl [] l)
        (State tl ((s, d) :: []) l)
  | State t ((s, d) :: b) l =>
      match split_move reg_eq t d with
      | some (t1, r, t2) =>
          State (t1 ++ t2) ((d, r) :: (s, d) :: b) l
      | none =>
          match b with
          | [] => State t [] ((s, d) :: l)
          | _ =>
              if is_last_source reg_eq d b
              then State t (replace_last_source (temp d) b) ((s, d) :: (d, temp d) :: l)
              else State t b ((s, d) :: l)

/-! Here are the main correctness properties of these functions. -/

theorem split_move_charact :
    ∀ (m : moves reg) r,
    match split_move reg_eq m r with
    | some (before, d, after) => m = before ++ (r, d) :: after ∧ no_read before r
    | none => no_read m r := by
  unfold no_read; intro m
  induction m with
  | nil => intro r; simp [split_move, srcs]
  | cons a m IHm =>
    obtain ⟨s, d⟩ := a
    intro r
    simp only [split_move]
    by_cases h : s = r
    · rw [if_pos h]; subst h; simp [srcs]
    · rw [if_neg h]
      have IH := IHm r
      revert IH
      cases split_move reg_eq m r with
      | some p =>
        obtain ⟨before, d', after⟩ := p
        intro ⟨IH1, IH2⟩
        subst IH1
        simp only [srcs, List.map_cons, List.mem_cons, not_or] at IH2 ⊢
        exact ⟨rfl, Ne.symm h, IH2⟩
      | none =>
        intro IH
        simp only [srcs, List.map_cons, List.mem_cons, not_or] at IH ⊢
        exact ⟨Ne.symm h, IH⟩

theorem is_last_source_charact :
    ∀ r s d (m : moves reg),
    if is_last_source reg_eq r (m ++ (s, d) :: [])
    then s = r
    else s ≠ r := by
  intro r s d m
  induction m with
  | nil =>
    simp only [List.nil_append, is_last_source]
    by_cases h : s = r
    · rw [if_pos h]; simp [h]
    · rw [if_neg h]; simp [h]
  | cons a m IHm =>
    obtain ⟨s0, d0⟩ := a
    cases hm : m ++ (s, d) :: [] with
    | nil => simp at hm
    | cons b t =>
      rw [hm] at IHm
      simp only [List.cons_append, hm, is_last_source]
      exact IHm

theorem replace_last_source_charact :
    ∀ s d s' (m : moves reg),
    replace_last_source s' (m ++ (s, d) :: []) =
    m ++ (s', d) :: [] := by
  intro s d s' m
  induction m with
  | nil => rfl
  | cons a m IHm =>
    obtain ⟨s0, d0⟩ := a
    cases hm : m ++ (s, d) :: [] with
    | nil => simp at hm
    | cons b t =>
      rw [hm] at IHm
      simp only [List.cons_append, hm, replace_last_source, IHm]

-- Lean: the common last part of the two branches of Rocq's proof of `parmove_step_compatible`
-- where `split_move` fails and `sigma` has at least two moves.
private theorem parmove_step_compatible_last (mu : moves reg) (ss sd : reg) (stl tau : moves reg)
    (hne : stl ≠ []) (NOREAD : no_read mu sd) :
    dtransition temp (State mu ((ss, sd) :: stl) tau)
      (if is_last_source reg_eq sd stl
       then State mu (replace_last_source (temp sd) stl) ((ss, sd) :: (sd, temp sd) :: tau)
       else State mu stl ((ss, sd) :: tau)) := by
  obtain ⟨sigma1, p, SEQ2⟩ : ∃ sigma1 p, stl = sigma1 ++ p :: [] :=
    ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
  obtain ⟨ss1, sd1⟩ := p
  subst SEQ2
  have H := is_last_source_charact reg_eq sd ss1 sd1 sigma1
  split
  · next h =>
    rw [if_pos h] at H; subst H
    rw [replace_last_source_charact]; exact dtr_loop_pop NOREAD
  · next h =>
    rw [if_neg h] at H
    exact dtr_pop NOREAD (Ne.symm H)

theorem parmove_step_compatible :
    ∀ st,
    final_state st = false →
    dtransition temp st (parmove_step reg_eq temp st) := by
  intro st NOTFINAL
  obtain ⟨mu, sigma, tau⟩ := st
  cases mu with
  | nil =>
    cases sigma with
    | nil => simp [final_state] at NOTFINAL
    | cons p stl =>
      obtain ⟨ss, sd⟩ := p
      simp only [parmove_step, split_move]
      have NOREAD : no_read [] sd := by simp [no_read, srcs]
      cases stl with
      | nil => exact dtr_last NOREAD
      | cons x xs =>
        exact parmove_step_compatible_last reg_eq temp _ _ _ _ _ (List.cons_ne_nil _ _) NOREAD
  | cons p mtl =>
    obtain ⟨ms, md⟩ := p
    cases sigma with
    | nil =>
      simp only [parmove_step]
      split
      · next h => subst h; exact dtr_nop
      · next h => exact dtr_start h
    | cons q stl =>
      obtain ⟨ss, sd⟩ := q
      simp only [parmove_step]
      have SM := split_move_charact reg_eq ((ms, md) :: mtl) sd
      revert SM
      cases split_move reg_eq ((ms, md) :: mtl) sd with
      | some p =>
        obtain ⟨before, r, after⟩ := p
        intro ⟨MEQ2, NOREAD⟩
        rw [MEQ2]; exact dtr_push NOREAD
      | none =>
        intro NOREAD
        cases stl with
        | nil => exact dtr_last NOREAD
        | cons x xs =>
          exact parmove_step_compatible_last reg_eq temp _ _ _ _ _ (List.cons_ne_nil _ _) NOREAD

/-! The compilation function is obtained by iterating the `parmov_step`
  function.  To show that this iteration always terminates, we introduce
  the following measure over states. -/

-- Rocq: Open Scope nat_scope.

-- Lean: `tau` is unused, as in Rocq.
set_option linter.unusedVariables false in
def measure (st : state reg) : Nat :=
  match st with
  | State mu sigma tau => 2 * List.length mu + List.length sigma

theorem measure_decreasing_1 :
    ∀ st st',
    dtransition temp st st' → measure st' < measure st := by
  intro st st' h
  cases h <;> simp only [measure, List.length_append, List.length_cons, List.length_nil] <;> omega

theorem measure_decreasing_2 :
    ∀ st,
    final_state st = false →
    measure (parmove_step reg_eq temp st) < measure st := by
  intro st H; exact measure_decreasing_1 temp _ _ (parmove_step_compatible reg_eq temp st H)

-- Lean: Rocq's `Function parmove_aux (st: state) {measure measure st}` is a well-founded
-- definition by `termination_by measure st`, with Rocq's proof obligation (`measure_decreasing_2`).
/-- Compilation function for parallel moves. -/
def parmove_aux (st : state reg) : moves reg :=
  if final_state st
  then match st with | State _ _ tau => tau
  else parmove_aux (parmove_step reg_eq temp st)
termination_by measure st
decreasing_by exact measure_decreasing_2 reg_eq temp st (Bool.eq_false_iff.mpr ‹_›)

theorem parmove_aux_transitions :
    ∀ st,
    dtransitions temp st (State [] [] (parmove_aux reg_eq temp st)) := by
  unfold dtransitions; intro st
  induction st using parmove_aux.induct reg_eq temp with
  | case1 mu sigma tau h =>
    rw [parmove_aux, if_pos h]
    cases mu <;> cases sigma <;> simp [final_state] at h
    exact rt_refl _
  | case2 st h ih =>
    rw [parmove_aux, if_neg h]
    exact rt_trans (rt_step (parmove_step_compatible reg_eq temp st (Bool.eq_false_iff.mpr h))) ih

def parmove (mu : moves reg) : moves reg :=
  List.reverse (parmove_aux reg_eq temp (State mu [] []))

/-- This is the main correctness theorem: the sequence of elementary
  moves `parmove mu` is semantically equivalent to the parallel move
  `mu` if the latter is well-formed. -/
theorem parmove_correctness :
    ∀ mu,
    move_no_temp temp mu → is_mill mu →
    ∀ (e : env reg val),
    env_equiv temp (exec_seq reg_eq (parmove reg_eq temp mu) e) (exec_par reg_eq mu e) := by
  intro mu H H0; unfold parmove; apply dtransitions_correctness reg_eq temp _ _ H H0
  apply parmove_aux_transitions

/-- Here is an alternate formulation of `parmove`, where the
  parallel move problem is given as two separate lists of sources
  and destinations. -/
def parmove2 (sl dl : List reg) : moves reg :=
  parmove reg_eq temp (List.zip sl dl)

theorem parmove2_correctness :
    ∀ sl dl,
    List.length sl = List.length dl →
    list_norepet dl →
    (∀ r, r ∈ sl → is_not_temp temp r) →
    (∀ r, r ∈ dl → is_not_temp temp r) →
    ∀ (e : env reg val),
    let e' := exec_seq reg_eq (parmove2 reg_eq temp sl dl) e
    List.map e' dl = List.map e sl ∧
    ∀ r, ¬ r ∈ dl → is_not_temp temp r → e' r = e r := by
  intro sl dl H H0 H1 H2 e e'
  obtain ⟨A, B⟩ := srcs_dests_combine sl dl H
  have H3 : env_equiv temp e' (exec_par reg_eq (List.zip sl dl) e) := by
    apply parmove_correctness
    · intro s d h
      exact ⟨H1 s (List.of_mem_zip h).1, H2 d (List.of_mem_zip h).2⟩
    · unfold is_mill; rw [B]; exact H0
  obtain ⟨C, D⟩ := exec_par_combine reg_eq e sl dl H H0
  refine ⟨?_, ?_⟩
  · rw [← C]; apply list_map_exten; intro x hx
    exact (H3 x (H2 x hx)).symm
  · intro r hr hr'
    exact (H3 r hr').trans (D r hr)

/-! # Additional syntactic properties -/

/-! We now show an additional property of the sequence of moves
  generated by `parmove mu`: any such move `s -> d` is either
  already present in `mu`, or of the form `temp s -> d` or `s -> temp s`
  for some `s -> d` in `mu`.  This syntactic property is useful
  to show that `parmove` preserves register classes, for instance. -/

section PROPERTIES

variable (initial_move : moves reg)

inductive wf_move : reg → reg → Prop where
  | wf_move_same {s d} :
      (s, d) ∈ initial_move → wf_move s d
  | wf_move_temp_left {s d} :
      wf_move s d → wf_move (temp s) d
  | wf_move_temp_right {s d} :
      wf_move s d → wf_move s (temp s)
export wf_move (wf_move_same wf_move_temp_left wf_move_temp_right)

def wf_moves (m : moves reg) : Prop :=
  ∀ s d, (s, d) ∈ m → wf_move temp initial_move s d

theorem wf_moves_cons : ∀ s d m,
    wf_moves temp initial_move ((s, d) :: m) ↔ wf_move temp initial_move s d ∧ wf_moves temp initial_move m := by
  unfold wf_moves; intro s d m
  simp only [List.mem_cons, Prod.mk.injEq]
  constructor
  · intro H; exact ⟨H s d (Or.inl ⟨rfl, rfl⟩), fun s' d' h => H s' d' (Or.inr h)⟩
  · intro ⟨H1, H2⟩ s' d' h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact H1
    · exact H2 s' d' h

theorem wf_moves_append : ∀ m1 m2,
    wf_moves temp initial_move (m1 ++ m2) ↔ wf_moves temp initial_move m1 ∧ wf_moves temp initial_move m2 := by
  unfold wf_moves; intro m1 m2
  simp only [List.mem_append]
  constructor
  · intro H; exact ⟨fun s d h => H s d (Or.inl h), fun s d h => H s d (Or.inr h)⟩
  · intro ⟨H1, H2⟩ s d h
    rcases h with h | h
    · exact H1 s d h
    · exact H2 s d h

-- Rocq: Hint Rewrite wf_moves_cons wf_moves_append: pmov.

inductive wf_state : state reg → Prop where
  | wf_state_intro {mu sigma tau} :
      wf_moves temp initial_move mu → wf_moves temp initial_move sigma →
      wf_moves temp initial_move tau →
      wf_state (State mu sigma tau)
export wf_state (wf_state_intro)

theorem dtransition_preserves_wf_state :
    ∀ st st',
    dtransition temp st st' → wf_state temp initial_move st → wf_state temp initial_move st' := by
  intro st st' h WF
  cases WF with
  | wf_state_intro A B C =>
  cases h <;> refine wf_state_intro ?_ ?_ ?_ <;>
    (try simp only [wf_moves_cons, wf_moves_append] at A B C ⊢) <;>
    grind [wf_move_temp_left, wf_move_temp_right]

theorem dtransitions_preserve_wf_state :
    ∀ st st',
    dtransitions temp st st' → wf_state temp initial_move st → wf_state temp initial_move st' := by
  unfold dtransitions; intro st st' h
  induction h with
  | rt_step h => exact dtransition_preserves_wf_state temp initial_move _ _ h
  | rt_refl => exact id
  | rt_trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

end PROPERTIES

theorem parmove_wf_moves :
    ∀ mu, wf_moves temp mu (parmove reg_eq temp mu) := by
  intro mu
  have H : wf_state temp mu (State mu [] []) := by
    refine wf_state_intro ?_ ?_ ?_
    · intro s d h; exact wf_move_same h
    · intro s d h; cases h
    · intro s d h; cases h
  have WFS := dtransitions_preserve_wf_state temp mu _ _
    (parmove_aux_transitions reg_eq temp (State mu [] [])) H
  cases WFS with
  | wf_state_intro _ _ H5 =>
  unfold parmove; intro s d h; apply H5
  exact List.mem_reverse.mp h

theorem parmove2_wf_moves :
    ∀ sl dl, wf_moves temp (List.zip sl dl) (parmove2 reg_eq temp sl dl) := by
  intro sl dl; unfold parmove2; apply parmove_wf_moves

/-! As a corollary, we show that all sources of `parmove mu`
    are sources of `mu` or temporaries,
    and likewise all destinations of `parmove mu` are destinations of `mu`
    or temporaries. -/

theorem wf_move_initial_reg_or_temp :
    ∀ mu s d,
    wf_move temp mu s d →
    (s ∈ srcs mu ∨ is_temp temp s) ∧ (d ∈ dests mu ∨ is_temp temp d) := by
  intro mu s d h
  induction h with
  | @wf_move_same s d h =>
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · exact List.mem_map.mpr ⟨(s, d), h, rfl⟩
    · exact List.mem_map.mpr ⟨(s, d), h, rfl⟩
  | @wf_move_temp_left s d _ ih => exact ⟨Or.inr ⟨s, rfl⟩, ih.2⟩
  | @wf_move_temp_right s d _ ih => exact ⟨ih.1, Or.inr ⟨s, rfl⟩⟩

theorem parmove_initial_reg_or_temp :
    ∀ mu s d,
    (s, d) ∈ parmove reg_eq temp mu →
    (s ∈ srcs mu ∨ is_temp temp s) ∧ (d ∈ dests mu ∨ is_temp temp d) := by
  intro mu s d H
  apply wf_move_initial_reg_or_temp; apply parmove_wf_moves; exact H

theorem in_srcs :
    ∀ (mu : moves reg) s, s ∈ srcs mu → ∃ d, (s, d) ∈ mu := by
  intro mu s H
  obtain ⟨⟨s', d'⟩, A, B⟩ := list_in_map_inv (@Prod.fst reg reg) _ _ H
  simp only at A; exact ⟨d', A ▸ B⟩

theorem in_dests :
    ∀ (mu : moves reg) d, d ∈ dests mu → ∃ s, (s, d) ∈ mu := by
  intro mu d H
  obtain ⟨⟨s', d'⟩, A, B⟩ := list_in_map_inv (@Prod.snd reg reg) _ _ H
  simp only at A; exact ⟨s', A ▸ B⟩

theorem parmove_srcs_initial_reg_or_temp :
    ∀ mu s,
    s ∈ srcs (parmove reg_eq temp mu) → s ∈ srcs mu ∨ is_temp temp s := by
  intro mu s H
  obtain ⟨d, A⟩ := in_srcs _ _ H
  exact (parmove_initial_reg_or_temp reg_eq temp _ _ _ A).1

theorem parmove_dests_initial_reg_or_temp :
    ∀ mu d,
    d ∈ dests (parmove reg_eq temp mu) → d ∈ dests mu ∨ is_temp temp d := by
  intro mu d H
  obtain ⟨s, A⟩ := in_dests _ _ H
  exact (parmove_initial_reg_or_temp reg_eq temp _ _ _ A).2

/-! As a second corollary, we show that `parmov` preserves register
    classes, in the sense made precise below. -/

section REGISTER_CLASSES

-- Lean: Rocq's `class` is a Lean keyword (ADAPTATIONS, trailing `_`).
variable {class_ : Type}
variable (regclass : reg → class_)
variable (temp_preserves_class : ∀ r, regclass (temp r) = regclass r)

def is_class_compatible (mu : moves reg) : Prop :=
  ∀ s d, (s, d) ∈ mu → regclass s = regclass d

include temp_preserves_class in
theorem parmove_preserves_register_classes :
    ∀ mu,
    is_class_compatible regclass mu →
    is_class_compatible regclass (parmove reg_eq temp mu) := by
  intro mu H
  have H0 : ∀ s d, wf_move temp mu s d → regclass s = regclass d := by
    intro s d h
    induction h with
    | wf_move_same h => exact H _ _ h
    | wf_move_temp_left _ ih => rw [temp_preserves_class]; exact ih
    | @wf_move_temp_right s _ _ _ => exact (temp_preserves_class s).symm
  intro s d h; apply H0; apply parmove_wf_moves; exact h

end REGISTER_CLASSES

/-! # Extension to partially overlapping registers -/

/-! We now extend the previous results to the case where distinct
  registers can partially overlap, so that assigning to one register
  changes the value of the other.  We asuume given a disjointness relation
  `disjoint` between registers. -/

variable (disjoint : reg → reg → Prop)

variable (disjoint_sym :
  ∀ r1 r2, disjoint r1 r2 → disjoint r2 r1)

variable (disjoint_not_equal :
  ∀ r1 r2, disjoint r1 r2 → r1 ≠ r2)

/-- Two registers partially overlap if they are different and not disjoint.
    For the Coq development, it is easier to define the complement:
    two registers do not partially overlap if they are identical or disjoint. -/
def no_overlap (r1 r2 : reg) : Prop :=
  r1 = r2 ∨ disjoint r1 r2

include disjoint_sym in
theorem no_overlap_sym :
    ∀ r1 r2, no_overlap disjoint r1 r2 → no_overlap disjoint r2 r1 := by
  intro r1 r2 H
  rcases H with H | H
  · exact Or.inl H.symm
  · exact Or.inr (disjoint_sym _ _ H)

/-! We axiomatize the effect of assigning a value to a register over an
  execution environment.  The target register is set to the given value
  (property `weak_update_s`), and registers disjoint from the target
  keep their previous values (property `weak_update_d`).  The values of
  other registers are undefined after the assignment. -/

variable (weak_update : reg → val → env reg val → env reg val)

variable (weak_update_s :
  ∀ r v e, weak_update r v e r = v)

variable (weak_update_d :
  ∀ r1 v e r2, disjoint r1 r2 → weak_update r1 v e r2 = e r2)

def weak_exec_seq (m : moves reg) (e : env reg val) : env reg val :=
  match m with
  | [] => e
  | (s, d) :: m' => weak_exec_seq m' (weak_update d (e s) e)

def disjoint_list (r : reg) (l : List reg) : Prop :=
  ∀ r', r' ∈ l → disjoint r r'

inductive pairwise_disjoint : List reg → Prop where
  | pairwise_disjoint_nil :
      pairwise_disjoint []
  | pairwise_disjoint_cons {r l} :
      disjoint_list disjoint r l →
      pairwise_disjoint l →
      pairwise_disjoint (r :: l)
export pairwise_disjoint (pairwise_disjoint_nil pairwise_disjoint_cons)

def disjoint_temps (r : reg) : Prop :=
  ∀ t, is_temp temp t → disjoint r t

section OVERLAP

/-! We consider a parallel move problem `mu` that satisfies the following
  conditions, which are stronger, overlap-aware variants of the
  `move_no_temp mu` and `is_mill mu` conditions used previously. -/

variable (mu : moves reg)

/-! Sources and destinations are disjoint from all temporary registers. -/

variable (mu_no_temporaries_src :
  ∀ s, s ∈ srcs mu → disjoint_temps temp disjoint s)

variable (mu_no_temporaries_dst :
  ∀ d, d ∈ dests mu → disjoint_temps temp disjoint d)

/-! Destinations are pairwise disjoint. -/

variable (mu_dest_pairwise_disjoint :
  pairwise_disjoint disjoint (dests mu))

/-! Sources and destinations do not partially overlap. -/

variable (mu_src_dst_no_overlap :
  ∀ s d, s ∈ srcs mu → d ∈ dests mu → no_overlap disjoint s d)

/-! Distinct temporaries do not partially overlap. -/

variable (temps_no_overlap :
  ∀ t1 t2, is_temp temp t1 → is_temp temp t2 → no_overlap disjoint t1 t2)

/-! The following lemmas show that `mu` is a windmill and does not
  contain temporary registers. -/

include disjoint_not_equal in
theorem disjoint_list_notin :
    ∀ r l, disjoint_list disjoint r l → ¬ r ∈ l := by
  intro r l H H0
  exact disjoint_not_equal r r (H r H0) rfl

include disjoint_not_equal in
theorem pairwise_disjoint_norepet :
    ∀ l, pairwise_disjoint disjoint l → list_norepet l := by
  intro l h
  induction h with
  | pairwise_disjoint_nil => exact list_norepet_nil
  | pairwise_disjoint_cons H _ ih =>
    exact list_norepet_cons _ _ (disjoint_list_notin disjoint disjoint_not_equal _ _ H) ih

include disjoint_not_equal in
theorem disjoint_temps_not_temp :
    ∀ r, disjoint_temps temp disjoint r → is_not_temp temp r := by
  intro r H d
  exact disjoint_not_equal _ _ (H (temp d) ⟨d, rfl⟩)

include disjoint_not_equal mu_dest_pairwise_disjoint in
theorem mu_is_mill :
    is_mill mu := by
  unfold is_mill
  exact pairwise_disjoint_norepet disjoint disjoint_not_equal _ mu_dest_pairwise_disjoint

include disjoint_not_equal mu_no_temporaries_src mu_no_temporaries_dst in
theorem mu_move_no_temp :
    move_no_temp temp mu := by
  intro s d H
  refine ⟨?_, ?_⟩
  · apply disjoint_temps_not_temp temp disjoint disjoint_not_equal
    apply mu_no_temporaries_src
    exact List.mem_map.mpr ⟨(s, d), H, rfl⟩
  · apply disjoint_temps_not_temp temp disjoint disjoint_not_equal
    apply mu_no_temporaries_dst
    exact List.mem_map.mpr ⟨(s, d), H, rfl⟩

/-- We define the ``adherence'' of the problem `mu` as the set of
  registers that partially overlap with one of the registers
  possibly assigned by the parallel move: destinations and temporaries.
  Again, we define the complement of the ``adherence'' set, which is
  more convenient for Coq reasoning. -/
def no_adherence (r : reg) : Prop :=
  ∀ x, x ∈ dests mu ∨ is_temp temp x → no_overlap disjoint x r

/-! As a consequence of the hypotheses on `mu`, none of the destination
  registers, source registers, and temporaries belong to the adherence. -/

include disjoint_sym in
theorem no_overlap_pairwise :
    ∀ r1 r2 m, pairwise_disjoint disjoint m → r1 ∈ m → r2 ∈ m → no_overlap disjoint r1 r2 := by
  intro r1 r2 m h
  induction h with
  | pairwise_disjoint_nil => intro H; cases H
  | @pairwise_disjoint_cons r l H _ ih =>
    intro H1 H2
    rcases List.mem_cons.mp H1 with H1 | H1 <;> rcases List.mem_cons.mp H2 with H2 | H2
    · left; rw [H1, H2]
    · right; rw [H1]; exact H _ H2
    · right; rw [H2]; exact disjoint_sym _ _ (H _ H1)
    · exact ih H1 H2

include disjoint_sym mu_no_temporaries_dst mu_dest_pairwise_disjoint in
theorem no_adherence_dst :
    ∀ d, d ∈ dests mu → no_adherence temp disjoint mu d := by
  intro d H x H0
  rcases H0 with H0 | H0
  · exact no_overlap_pairwise disjoint disjoint_sym _ _ (dests mu) mu_dest_pairwise_disjoint H0 H
  · right; apply disjoint_sym; exact mu_no_temporaries_dst _ H _ H0

include disjoint_sym mu_no_temporaries_src mu_src_dst_no_overlap in
theorem no_adherence_src :
    ∀ s, s ∈ srcs mu → no_adherence temp disjoint mu s := by
  intro s H x H0
  rcases H0 with H0 | H0
  · apply no_overlap_sym disjoint disjoint_sym; exact mu_src_dst_no_overlap _ _ H H0
  · right; apply disjoint_sym; exact mu_no_temporaries_src _ H _ H0

include mu_no_temporaries_dst temps_no_overlap in
theorem no_adherence_tmp :
    ∀ t, is_temp temp t → no_adherence temp disjoint mu t := by
  intro t H x H0
  rcases H0 with H0 | H0
  · right; exact mu_no_temporaries_dst _ H0 _ H
  · exact temps_no_overlap _ _ H0 H

/-- The relation `env_match` holds between two environments `e1` and `e2`
    if they assign the same values to all registers not in the adherence set. -/
def env_match (e1 e2 : env reg val) : Prop :=
  ∀ r, no_adherence temp disjoint mu r → e1 r = e2 r

/-! The following lemmas relate the effect of executing moves
  using normal, overlap-unaware update and weak, overlap-aware update. -/

include disjoint_sym disjoint_not_equal weak_update_s weak_update_d mu_no_temporaries_src
  mu_no_temporaries_dst mu_src_dst_no_overlap temps_no_overlap in
theorem weak_update_match :
    ∀ (e1 e2 : env reg val) s d,
    (s ∈ srcs mu ∨ is_temp temp s) →
    (d ∈ dests mu ∨ is_temp temp d) →
    env_match temp disjoint mu e1 e2 →
    env_match temp disjoint mu (update reg_eq d (e1 s) e1)
              (weak_update d (e2 s) e2) := by
  intro e1 e2 s d H H0 H1 r H2
  have H3 : no_overlap disjoint d r := H2 d H0
  rcases H3 with H3 | H3
  · subst H3; rw [update_s, weak_update_s]; apply H1
    rcases H with H | H
    · exact no_adherence_src temp disjoint disjoint_sym mu mu_no_temporaries_src
        mu_src_dst_no_overlap _ H
    · exact no_adherence_tmp temp disjoint mu mu_no_temporaries_dst temps_no_overlap _ H
  · rw [update_o, weak_update_d _ _ _ _ H3]
    · exact H1 r H2
    · exact Ne.symm (disjoint_not_equal _ _ H3)

include disjoint_sym disjoint_not_equal weak_update_s weak_update_d mu_no_temporaries_src
  mu_no_temporaries_dst mu_src_dst_no_overlap temps_no_overlap in
theorem weak_exec_seq_match :
    ∀ m (e1 e2 : env reg val),
    (∀ s, s ∈ srcs m → s ∈ srcs mu ∨ is_temp temp s) →
    (∀ d, d ∈ dests m → d ∈ dests mu ∨ is_temp temp d) →
    env_match temp disjoint mu e1 e2 →
    env_match temp disjoint mu (exec_seq reg_eq m e1) (weak_exec_seq weak_update m e2) := by
  intro m
  induction m with
  | nil => intro e1 e2 _ _ H1; exact H1
  | cons a m IHm =>
    obtain ⟨s, d⟩ := a
    intro e1 e2 H H0 H1
    simp only [srcs, dests, List.map_cons, List.mem_cons] at H H0
    simp only [exec_seq, weak_exec_seq]
    apply IHm
    · intro s' h; exact H s' (Or.inr h)
    · intro d' h; exact H0 d' (Or.inr h)
    · exact weak_update_match reg_eq temp disjoint disjoint_sym disjoint_not_equal weak_update
        weak_update_s weak_update_d mu mu_no_temporaries_src mu_no_temporaries_dst
        mu_src_dst_no_overlap temps_no_overlap _ _ _ _ (H s (Or.inl rfl)) (H0 d (Or.inl rfl)) H1

end OVERLAP

/-! These lemmas imply the following correctness theorem for the `parmove2`
  function, taking partial register overlap into account. -/

include disjoint_sym disjoint_not_equal weak_update_s weak_update_d in
theorem parmove2_correctness_with_overlap :
    ∀ sl dl,
    List.length sl = List.length dl →
    (∀ r, r ∈ sl → disjoint_temps temp disjoint r) →
    (∀ r, r ∈ dl → disjoint_temps temp disjoint r) →
    pairwise_disjoint disjoint dl →
    (∀ s d, s ∈ sl → d ∈ dl → no_overlap disjoint s d) →
    (∀ t1 t2, is_temp temp t1 → is_temp temp t2 → no_overlap disjoint t1 t2) →
    ∀ e,
    let e' := weak_exec_seq weak_update (parmove2 reg_eq temp sl dl) e
    List.map e' dl = List.map e sl ∧
    ∀ r, disjoint_list disjoint r dl → disjoint_temps temp disjoint r → e' r = e r := by
  intro sl dl H H0 H1 H2 H3 H4 e e'
  have H5 : list_norepet dl := pairwise_disjoint_norepet disjoint disjoint_not_equal _ H2
  have H6 : ∀ r, r ∈ sl → is_not_temp temp r :=
    fun r h => disjoint_temps_not_temp temp disjoint disjoint_not_equal _ (H0 r h)
  have H7 : ∀ r, r ∈ dl → is_not_temp temp r :=
    fun r h => disjoint_temps_not_temp temp disjoint disjoint_not_equal _ (H1 r h)
  obtain ⟨A, B⟩ := parmove2_correctness reg_eq temp sl dl H H5 H6 H7 e
  generalize hE1 : exec_seq reg_eq (parmove2 reg_eq temp sl dl) e = e1 at A B
  obtain ⟨C, D⟩ := srcs_dests_combine sl dl H
  have H8 : env_match temp disjoint (List.zip sl dl) e1 e' := by
    rw [← hE1]; unfold parmove2
    apply weak_exec_seq_match reg_eq temp disjoint disjoint_sym disjoint_not_equal weak_update
      weak_update_s weak_update_d
    · rw [C]; exact H0
    · rw [D]; exact H1
    · intro s d hs hd; rw [C] at hs; rw [D] at hd; exact H3 s d hs hd
    · exact H4
    · intro s h; exact parmove_srcs_initial_reg_or_temp reg_eq temp _ _ h
    · intro d h; exact parmove_dests_initial_reg_or_temp reg_eq temp _ _ h
    · intro _ _; rfl
  refine ⟨?_, ?_⟩
  · rw [← A]
    apply list_map_exten; intro x hx; apply H8
    apply no_adherence_dst temp disjoint disjoint_sym
    · rw [D]; exact H1
    · rw [D]; exact H2
    · rw [D]; exact hx
  · intro r H9 H10
    refine (H8 r ?_).symm.trans ?_
    · intro x hx; rw [D] at hx
      rcases hx with hx | hx
      · right; apply disjoint_sym; exact H9 x hx
      · right; apply disjoint_sym; exact H10 x hx
    · exact B r (disjoint_list_notin disjoint disjoint_not_equal _ _ H9)
        (disjoint_temps_not_temp temp disjoint disjoint_not_equal _ H10)

end PARMOV

end CompCert.Parmov

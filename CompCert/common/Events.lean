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
import CompCert.lib.Intv
import CompCert.common.AST
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.common.Globalenvs
import CompCert.common.Builtins
import CompCert.lean.support.Coinduction

-- Lean port of CompCert 3.17 common/Events.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Events

/-! Observable events, execution traces, and semantics of external calls. -/

-- Rocq: From Coq Require Import String.

-- Rocq: Require Import Coqlib.
-- Rocq: Require Intv.
-- Rocq: Require Import AST Integers Floats Values Memory Globalenvs Builtins.
open CompCert.Coqlib CompCert.AST CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Globalenvs CompCert.Builtins
open CompCert.Memdata CompCert.Memtype CompCert.Builtins0 CompCert.Builtins1
open CompCert.Mem (mem)

-- Rocq: Local Open Scope asttyp_scope.

/-! Backwards compatibility for Hint Rewrite locality attributes. -/

-- Rocq: Set Warnings "-unsupported-attributes".

/-! # Events and traces -/

/-- The observable behaviour of programs is stated in terms of
  input/output events, which represent the actions of the program
  that the external world can observe.  CompCert leaves much flexibility as to
  the exact content of events: the only requirement is that they
  do not expose memory states nor pointer values
  (other than pointers to global variables), because these
  are not preserved literally during compilation.  For concreteness,
  we use the following type for events.  Each event represents either:

- A system call (e.g. an input/output operation), recording the
  name of the system call, its parameters, and its result.

- A volatile load from a global memory location, recording the chunk
  and address being read and the value just read.

- A volatile store to a global memory location, recording the chunk
  and address being written and the value stored there.

- An annotation, recording the text of the annotation and the values
  of the arguments.

  The values attached to these events are of the following form.
  As mentioned above, we do not expose pointer values directly.
  Pointers relative to a global variable are shown with the name
  of the variable instead of the block identifier. -/

inductive eventval : Type where
  | EVint : int → eventval
  | EVlong : int64 → eventval
  | EVfloat : float → eventval
  | EVsingle : float32 → eventval
  | EVptr_global : ident → ptrofs → eventval
  deriving Inhabited
export eventval (EVint EVlong EVfloat EVsingle EVptr_global)

inductive event : Type where
  | Event_syscall : String → List eventval → eventval → event
  | Event_vload : memory_chunk → ident → ptrofs → eventval → event
  | Event_vstore : memory_chunk → ident → ptrofs → eventval → event
  | Event_annot : String → List eventval → event
  deriving Inhabited
export event (Event_syscall Event_vload Event_vstore Event_annot)

/-- The dynamic semantics for programs collect traces of events.
  Traces are of two kinds: finite (type `trace`) or infinite (type `traceinf`). -/

abbrev trace := List event

abbrev E0 : trace := []

abbrev Eapp (t1 t2 : trace) : trace := t1 ++ t2

-- Lean: Rocq's coinductive stream of events, as a function `Nat → event` (ADAPTATIONS B1);
-- `Econsinf` is a function.
abbrev traceinf := Nat → event

def Econsinf (ev : event) (T : traceinf) : traceinf
  | 0 => ev
  | n + 1 => T n

def Eappinf (t : trace) (T : traceinf) : traceinf :=
  match t with
  | [] => T
  | ev :: t' => Econsinf ev (Eappinf t' T)

/-! Concatenation of traces is written `**` in the finite case
  or `***` in the infinite case. -/

infixr:60 " ** " => Eapp

infixr:60 " *** " => Eappinf

-- Lean: the unfolding equations of `Econsinf`/`Eappinf`, as simp lemmas.
@[simp] theorem Eappinf_nil (T : traceinf) : Eappinf [] T = T := rfl
@[simp] theorem Eappinf_cons (ev : event) (t : trace) (T : traceinf) :
    Eappinf (ev :: t) T = Econsinf ev (Eappinf t T) := rfl
@[simp] theorem Econsinf_zero (ev : event) (T : traceinf) : Econsinf ev T 0 = ev := rfl
@[simp] theorem Econsinf_succ (ev : event) (T : traceinf) (n : Nat) :
    Econsinf ev T (n + 1) = T n := rfl

theorem E0_left : ∀ t, E0 ** t = t := by intro t; rfl

theorem E0_right : ∀ t, t ** E0 = t := by intro t; exact List.append_nil t

theorem Eapp_assoc : ∀ t1 t2 t3, (t1 ** t2) ** t3 = t1 ** (t2 ** t3) := by
  intro t1 t2 t3; exact List.append_assoc t1 t2 t3

theorem Eapp_E0_inv : ∀ t1 t2, t1 ** t2 = E0 → t1 = E0 ∧ t2 = E0 := by
  intro t1 t2 h; exact List.append_eq_nil_iff.mp h

theorem E0_left_inf : ∀ T, E0 *** T = T := by intro T; rfl

theorem Eappinf_assoc : ∀ t1 t2 T, (t1 ** t2) *** T = t1 *** (t2 *** T) := by
  intro t1 t2 T
  induction t1 with
  | nil => rfl
  | cons ev t1 ih => simp only [Eapp, List.cons_append, Eappinf_cons] at ih ⊢; rw [ih]

-- Rocq: #[global] Hint Rewrite E0_left E0_right Eapp_assoc E0_left_inf Eappinf_assoc: trace_rewrite.

-- Rocq: Opaque trace E0 Eapp Eappinf.

/-! The following `traceEq` tactic proves equalities between traces
  or infinite traces. -/

-- Rocq: Ltac substTraceHyp := match goal with | [ H: (@eq trace ?x ?y) |- _ ] => subst x || clear H end.

-- Rocq: Ltac decomposeTraceEq := match goal with | [ |- (_ ** _) = (_ ** _) ] => apply (f_equal2 Eapp); auto; decomposeTraceEq | _ => auto end.

-- Rocq: Ltac traceEq := repeat substTraceHyp; autorewrite with trace_rewrite; decomposeTraceEq.

/-! Bisimilarity between infinite traces. -/

-- Lean: on the function representation (ADAPTATIONS B1), bisimilarity is pointwise equality;
-- Rocq's constructor is the lemma `traceinf_sim_cons`.
def traceinf_sim (T1 T2 : traceinf) : Prop := ∀ n, T1 n = T2 n

theorem traceinf_sim_cons : ∀ e T1 T2,
    traceinf_sim T1 T2 →
    traceinf_sim (Econsinf e T1) (Econsinf e T2) := by
  intro e T1 T2 h n
  cases n with
  | zero => rfl
  | succ n => exact h n

theorem traceinf_sim_refl :
    ∀ T, traceinf_sim T T := by
  intro T n; rfl

theorem traceinf_sim_sym :
    ∀ T1 T2, traceinf_sim T1 T2 → traceinf_sim T2 T1 := by
  intro T1 T2 h n; exact (h n).symm

theorem traceinf_sim_trans :
    ∀ T1 T2 T3,
    traceinf_sim T1 T2 → traceinf_sim T2 T3 → traceinf_sim T1 T3 := by
  intro T1 T2 T3 h1 h2 n; exact (h1 n).trans (h2 n)

-- Lean: the greatest fixed point of the constructor (ADAPTATIONS B1, `lean/support/Coinduction`).
def traceinf_sim'_F (R : traceinf × traceinf → Prop) : traceinf × traceinf → Prop :=
  fun p => ∃ t T1 T2, t ≠ E0 ∧ R (T1, T2) ∧ p.1 = t *** T1 ∧ p.2 = t *** T2

private theorem traceinf_sim'_F_mono : MonotonePred traceinf_sim'_F := by
  intro R S h p ⟨t, T1, T2, hne, hr, h1, h2⟩
  exact ⟨t, T1, T2, hne, h _ hr, h1, h2⟩

def traceinf_sim' (T1 T2 : traceinf) : Prop := GreatestFixedPoint traceinf_sim'_F (T1, T2)

theorem traceinf_sim'_cons : ∀ t T1 T2,
    t ≠ E0 → traceinf_sim' T1 T2 → traceinf_sim' (t *** T1) (t *** T2) := by
  intro t T1 T2 hne h
  exact GreatestFixedPoint.fold traceinf_sim'_F_mono ⟨t, T1, T2, hne, h, rfl, rfl⟩

-- Lean: the positions of `t *** T` below `t.length` come from `t`, the others from `T`.
private theorem Eappinf_at (t : trace) (T : traceinf) (n : Nat) :
    (t *** T) n = if h : n < t.length then t[n] else T (n - t.length) := by
  induction t generalizing n with
  | nil => simp
  | cons ev t ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [Eappinf_cons, Econsinf_succ, ih, List.length_cons, List.getElem_cons_succ]
      by_cases h : n < t.length
      · simp [h]
      · have h' : ¬ n + 1 < t.length + 1 := by omega
        simp [h, h', Nat.add_sub_add_right]

theorem traceinf_sim'_sim :
    ∀ T1 T2, traceinf_sim' T1 T2 → traceinf_sim T1 T2 := by
  intro T1 T2 h n
  induction n using Nat.strongRecOn generalizing T1 T2 with
  | _ n ih =>
    obtain ⟨t, T1', T2', hne, hr, e1, e2⟩ := GreatestFixedPoint.unfold traceinf_sim'_F_mono h
    simp only at e1 e2
    subst e1; subst e2
    rw [Eappinf_at, Eappinf_at]
    by_cases hn : n < t.length
    · simp [hn]
    · simp only [hn, dite_false]
      have hpos : 0 < t.length := List.length_pos_iff.mpr hne
      exact ih (n - t.length) (by omega) T1' T2' hr

/-! An alternate presentation of infinite traces as
  infinite concatenations of nonempty finite traces. -/

-- Lean: Rocq's coinductive stream of nonempty traces, as a function from positions to nonempty
-- traces (ADAPTATIONS B1); Rocq's constructor `Econsinf'` is a function.
abbrev traceinf' : Type := Nat → { t : trace // t ≠ E0 }

def Econsinf' (t : trace) (T : traceinf') (NE : t ≠ E0) : traceinf'
  | 0 => ⟨t, NE⟩
  | n + 1 => T n

def split_traceinf' (t : trace) (T : traceinf') (NE : t ≠ E0) : event × traceinf' :=
  match t, NE with
  | [], NE => absurd rfl NE
  | [e], _ => (e, T)
  | e :: e' :: t'', _ => (e, Econsinf' (e' :: t'') T (List.cons_ne_nil _ _))

-- Rocq: Next Obligation.

-- Rocq: Next Obligation.

-- Lean: Rocq's `CoFixpoint`, position by position (ADAPTATIONS B1): the head of the stream is
-- split as in Rocq, position `0` is the first event, position `n + 1` is position `n` of the
-- stream that remains.
def traceinf_of_traceinf' (T' : traceinf') : traceinf := fun n =>
  match n with
  | 0 => (split_traceinf' (T' 0).1 (fun k => T' (k + 1)) (T' 0).2).1
  | n + 1 => traceinf_of_traceinf' (split_traceinf' (T' 0).1 (fun k => T' (k + 1)) (T' 0).2).2 n

-- Lean: Rocq's `match T with Econsinf' t T' NE => Econsinf' t T' NE end` destructs the stream into
-- its head and its tail; on the function representation these are `T 0` and `fun k => T (k + 1)`.
theorem unroll_traceinf' :
    ∀ T : traceinf', T = Econsinf' (T 0).1 (fun k => T (k + 1)) (T 0).2 := by
  intro T; funext n; cases n <;> rfl

theorem unroll_traceinf :
    ∀ T : traceinf, T = Econsinf (T 0) (fun k => T (k + 1)) := by
  intro T; funext n; cases n <;> rfl

theorem traceinf_traceinf'_app :
    ∀ t T NE,
    traceinf_of_traceinf' (Econsinf' t T NE) = t *** traceinf_of_traceinf' T := by
  intro t
  induction t with
  | nil => intro T NE; exact absurd rfl NE
  | cons e t ih =>
    intro T NE
    funext n
    cases t with
    | nil => cases n <;> rfl
    | cons e' t' =>
      cases n with
      | zero => rfl
      | succ n =>
        show traceinf_of_traceinf' (Econsinf' (e' :: t') T (List.cons_ne_nil _ _)) n = _
        rw [ih]; rfl

/-- Prefixes of traces. -/

def trace_prefix (t1 t2 : trace) :=
  ∃ t3, t2 = t1 ** t3

def traceinf_prefix (t1 : trace) (T2 : traceinf) :=
  ∃ T3, T2 = t1 *** T3

theorem trace_prefix_app :
    ∀ t1 t2 t,
    trace_prefix t1 t2 →
    trace_prefix (t ** t1) (t ** t2) := by
  intro t1 t2 t ⟨t3, EQ⟩
  exact ⟨t3, by subst EQ; exact (Eapp_assoc _ _ _).symm⟩

theorem traceinf_prefix_app :
    ∀ t1 T2 t,
    traceinf_prefix t1 T2 →
    traceinf_prefix (t ** t1) (t *** T2) := by
  intro t1 T2 t ⟨T3, EQ⟩
  exact ⟨T3, by subst EQ; exact (Eappinf_assoc _ _ _).symm⟩

/-! # Relating values and event values -/

-- Rocq: Set Implicit Arguments.

section EVENTVAL

/-! Symbol environment used to translate between global variable names and their block identifiers. -/

variable {ge : Senv.t}

/-- Translation between values and event values. -/

inductive eventval_match (ge : Senv.t) : eventval → typ → val → Prop where
  | ev_match_int (i : int) :
      eventval_match ge (EVint i) Tint (Vint i)
  | ev_match_long (i : int64) :
      eventval_match ge (EVlong i) Tlong (Vlong i)
  | ev_match_float (f : float) :
      eventval_match ge (EVfloat f) Tfloat (Vfloat f)
  | ev_match_single (f : float32) :
      eventval_match ge (EVsingle f) Tsingle (Vsingle f)
  | ev_match_ptr (id : ident) (b : block) (ofs : ptrofs) :
      Senv.public_symbol ge id = true →
      Senv.find_symbol ge id = some b →
      eventval_match ge (EVptr_global id ofs) Tptr (Vptr b ofs)

inductive eventval_list_match (ge : Senv.t) : List eventval → List typ → List val → Prop where
  | evl_match_nil :
      eventval_list_match ge [] [] []
  | evl_match_cons (ev1 : eventval) (evl : List eventval) (ty1 : typ) (tyl : List typ)
      (v1 : val) (vl : List val) :
      eventval_match ge ev1 ty1 v1 →
      eventval_list_match ge evl tyl vl →
      eventval_list_match ge (ev1 :: evl) (ty1 :: tyl) (v1 :: vl)

/-- Some properties of these translation predicates. -/

theorem eventval_match_type :
    ∀ ev ty v,
    eventval_match ge ev ty v → Val.has_type v ty := by
  intro ev ty v H
  cases H <;> simp [Val.has_type, Tptr, Archi.ptr64]

theorem eventval_list_match_length :
    ∀ evl tyl vl, eventval_list_match ge evl tyl vl → List.length vl = List.length tyl := by
  intro evl tyl vl H
  induction H with
  | evl_match_nil => rfl
  | evl_match_cons _ _ _ _ _ _ _ _ ih => simp [ih]

theorem eventval_match_lessdef :
    ∀ ev ty v1 v2,
    eventval_match ge ev ty v1 → Val.lessdef v1 v2 → eventval_match ge ev ty v2 := by
  intro ev ty v1 v2 H H0
  cases H <;> cases H0 <;> first | assumption | constructor <;> assumption

theorem eventval_list_match_lessdef :
    ∀ evl tyl vl1, eventval_list_match ge evl tyl vl1 →
    ∀ vl2, Val.lessdef_list vl1 vl2 → eventval_list_match ge evl tyl vl2 := by
  intro evl tyl vl1 H
  induction H with
  | evl_match_nil => intro vl2 H; cases H; exact .evl_match_nil
  | evl_match_cons _ _ _ _ _ _ h _ ih =>
    intro vl2 H1
    cases H1 with
    | lessdef_list_cons h1 h2 => exact .evl_match_cons _ _ _ _ _ _ (eventval_match_lessdef _ _ _ _ h h1) (ih _ h2)

/-- Determinism -/

theorem eventval_match_determ_1 :
    ∀ ev ty v1 v2, eventval_match ge ev ty v1 → eventval_match ge ev ty v2 → v1 = v2 := by
  intro ev ty v1 v2 H H0
  cases H with
  | ev_match_ptr id b ofs _ hf =>
      cases H0 with
      | ev_match_ptr _ b₂ _ _ hf₂ => rw [hf] at hf₂; cases hf₂; rfl
  | _ => cases H0 <;> rfl

theorem eventval_match_determ_2 :
    ∀ ev1 ev2 ty v, eventval_match ge ev1 ty v → eventval_match ge ev2 ty v → ev1 = ev2 := by
  intro ev1 ev2 ty v H H0
  cases H with
  | ev_match_int => cases H0; rfl
  | ev_match_long => cases H0; rfl
  | ev_match_float => cases H0; rfl
  | ev_match_single => cases H0; rfl
  | ev_match_ptr id b ofs _ hf =>
      cases H0 with
      | ev_match_ptr id₂ _ _ _ hf₂ => rw [Senv.find_symbol_injective ge id id₂ b hf hf₂]

theorem eventval_list_match_determ_2 :
    ∀ evl1 tyl vl, eventval_list_match ge evl1 tyl vl →
    ∀ evl2, eventval_list_match ge evl2 tyl vl → evl1 = evl2 := by
  intro evl1 tyl vl H
  induction H with
  | evl_match_nil => intro evl2 H; cases H; rfl
  | evl_match_cons _ _ _ _ _ _ he _ ih =>
      intro evl2 H1
      cases H1 with
      | evl_match_cons _ _ _ _ _ _ he₂ hl₂ =>
          rw [eventval_match_determ_2 _ _ _ _ he he₂, ih _ hl₂]

/-- Validity -/

def eventval_valid (ge : Senv.t) (ev : eventval) : Prop :=
  match ev with
  | EVint _ => True
  | EVlong _ => True
  | EVfloat _ => True
  | EVsingle _ => True
  | EVptr_global id _ofs => Senv.public_symbol ge id = true

def eventval_type (ev : eventval) : typ :=
  match ev with
  | EVint _ => Tint
  | EVlong _ => Tlong
  | EVfloat _ => Tfloat
  | EVsingle _ => Tsingle
  | EVptr_global _id _ofs => Tptr

theorem eventval_match_receptive :
    ∀ ev1 ty v1 ev2,
    eventval_match ge ev1 ty v1 →
    eventval_valid ge ev1 → eventval_valid ge ev2 → eventval_type ev1 = eventval_type ev2 →
    ∃ v2, eventval_match ge ev2 ty v2 := by
  intro ev1 ty v1 ev2 H _ hv₂ ht
  have hptr : ∀ id ofs, Senv.public_symbol ge id = true →
      ∃ v₂, eventval_match ge (EVptr_global id ofs) Tptr v₂ := by
    intro id ofs hpub
    obtain ⟨b, hb⟩ := Senv.public_symbol_exists ge id hpub
    exact ⟨Vptr b ofs, .ev_match_ptr id b ofs hpub hb⟩
  cases H with
  | ev_match_int =>
      cases ev2 with
      | EVint n => exact ⟨_, .ev_match_int n⟩
      | _ => simp [eventval_type, Tptr, Archi.ptr64] at ht
  | ev_match_long =>
      cases ev2 with
      | EVlong n => exact ⟨_, .ev_match_long n⟩
      | EVptr_global id ofs =>
          have := hptr id ofs hv₂
          simpa [Tptr, Archi.ptr64] using this
      | _ => simp [eventval_type] at ht
  | ev_match_float =>
      cases ev2 with
      | EVfloat f => exact ⟨_, .ev_match_float f⟩
      | _ => simp [eventval_type, Tptr, Archi.ptr64] at ht
  | ev_match_single =>
      cases ev2 with
      | EVsingle f => exact ⟨_, .ev_match_single f⟩
      | _ => simp [eventval_type, Tptr, Archi.ptr64] at ht
  | ev_match_ptr =>
      cases ev2 with
      | EVptr_global id ofs => exact hptr id ofs hv₂
      | EVlong n =>
          have : eventval_match ge (EVlong n) Tlong (Vlong n) := .ev_match_long n
          exact ⟨_, by simpa [Tptr, Archi.ptr64] using this⟩
      | _ => simp [eventval_type, Tptr, Archi.ptr64] at ht

theorem eventval_match_valid :
    ∀ ev ty v, eventval_match ge ev ty v → eventval_valid ge ev := by
  intro ev ty v H
  cases H <;> simp_all [eventval_valid]

theorem eventval_match_same_type :
    ∀ ev1 ty v1 ev2 v2,
    eventval_match ge ev1 ty v1 → eventval_match ge ev2 ty v2 →
    eventval_type ev1 = eventval_type ev2 := by
  intro ev1 ty v1 ev2 v2 H EV
  cases H <;> cases EV <;> first | rfl | simp_all [eventval_type, Tptr, Archi.ptr64]

end EVENTVAL

/-! Invariance under changes to the global environment -/

section EVENTVAL_INV

variable {ge1 ge2 : Senv.t}

variable (public_preserved :
  ∀ id, Senv.public_symbol ge2 id = Senv.public_symbol ge1 id)

include public_preserved in
theorem eventval_valid_preserved :
    ∀ ev, eventval_valid ge1 ev → eventval_valid ge2 ev := by
  intro ev H
  cases ev <;> simp only [eventval_valid] at * <;> first | trivial | rw [public_preserved]; exact H

variable (symbols_preserved :
  ∀ id, Senv.find_symbol ge2 id = Senv.find_symbol ge1 id)

include public_preserved symbols_preserved in
theorem eventval_match_preserved :
    ∀ ev ty v,
    eventval_match ge1 ev ty v → eventval_match ge2 ev ty v := by
  intro ev ty v H
  cases H with
  | ev_match_ptr id b ofs h1 h2 =>
    exact .ev_match_ptr id b ofs (by rw [public_preserved]; exact h1)
      (by rw [symbols_preserved]; exact h2)
  | _ => constructor

include public_preserved symbols_preserved in
theorem eventval_list_match_preserved :
    ∀ evl tyl vl,
    eventval_list_match ge1 evl tyl vl → eventval_list_match ge2 evl tyl vl := by
  intro evl tyl vl H
  induction H with
  | evl_match_nil => exact .evl_match_nil
  | evl_match_cons _ _ _ _ _ _ h _ ih =>
    exact .evl_match_cons _ _ _ _ _ _
      (eventval_match_preserved public_preserved symbols_preserved _ _ _ h) ih

end EVENTVAL_INV

/-! Compatibility with memory injections -/

section EVENTVAL_INJECT

variable (f : block → Option (block × Int))

variable (ge1 ge2 : Senv.t)

def symbols_inject : Prop :=
   (∀ id, Senv.public_symbol ge2 id = Senv.public_symbol ge1 id)
 ∧ (∀ id b1 b2 delta,
     f b1 = some (b2, delta) → Senv.find_symbol ge1 id = some b1 →
     delta = 0 ∧ Senv.find_symbol ge2 id = some b2)
 ∧ (∀ id b1,
     Senv.public_symbol ge1 id = true → Senv.find_symbol ge1 id = some b1 →
     ∃ b2, f b1 = some (b2, 0) ∧ Senv.find_symbol ge2 id = some b2)
 ∧ (∀ b1 b2 delta,
     f b1 = some (b2, delta) →
     Senv.block_is_volatile ge2 b2 = Senv.block_is_volatile ge1 b1)

variable {f ge1 ge2}
variable (symb_inj : symbols_inject f ge1 ge2)

include symb_inj in
theorem eventval_match_inject :
    ∀ ev ty v1 v2,
    eventval_match ge1 ev ty v1 → Val.inject f v1 v2 → eventval_match ge2 ev ty v2 := by
  intro ev ty v1 v2 H H0
  obtain ⟨A, B, C, _⟩ := symb_inj
  cases H with
  | ev_match_ptr id b ofs hpub hfind =>
    cases H0 with
    | inject_ptr _ _ b₂ ofs₂ delta hm ho =>
      obtain ⟨b3, EQ, FS⟩ := C id b hpub hfind
      rw [hm] at EQ; cases EQ
      subst ho; rw [show Ptrofs.repr 0 = Ptrofs.zero from rfl, Ptrofs.add_zero]
      exact .ev_match_ptr id _ ofs (by rw [A]; exact hpub) FS
  | _ => cases H0; constructor

include symb_inj in
theorem eventval_match_inject_2 :
    ∀ ev ty v1,
    eventval_match ge1 ev ty v1 →
    ∃ v2, eventval_match ge2 ev ty v2 ∧ Val.inject f v1 v2 := by
  intro ev ty v1 H
  obtain ⟨A, B, C, _⟩ := symb_inj
  cases H with
  | ev_match_int i => exact ⟨_, .ev_match_int i, .inject_int i⟩
  | ev_match_long i => exact ⟨_, .ev_match_long i, .inject_long i⟩
  | ev_match_float x => exact ⟨_, .ev_match_float x, .inject_float x⟩
  | ev_match_single x => exact ⟨_, .ev_match_single x, .inject_single x⟩
  | ev_match_ptr id b ofs hpub hfind =>
    obtain ⟨b2, EQ, FS⟩ := C id b hpub hfind
    exact ⟨Vptr b2 ofs, .ev_match_ptr id b2 ofs (by rw [A]; exact hpub) FS,
      .inject_ptr b ofs b2 ofs 0 EQ (by rw [show Ptrofs.repr 0 = Ptrofs.zero from rfl, Ptrofs.add_zero])⟩

include symb_inj in
theorem eventval_list_match_inject :
    ∀ evl tyl vl1, eventval_list_match ge1 evl tyl vl1 →
    ∀ vl2, Val.inject_list f vl1 vl2 → eventval_list_match ge2 evl tyl vl2 := by
  intro evl tyl vl1 H
  induction H with
  | evl_match_nil => intro vl2 H; cases H; exact .evl_match_nil
  | evl_match_cons _ _ _ _ _ _ h _ ih =>
    intro vl2 H1
    cases H1 with
    | inject_list_cons h1 h2 =>
      exact .evl_match_cons _ _ _ _ _ _ (eventval_match_inject symb_inj _ _ _ _ h h1) (ih _ h2)

end EVENTVAL_INJECT

/-! # Matching traces. -/

section MATCH_TRACES

-- Lean: `match_traces` takes `ge` as its parameter.

/-- Matching between traces corresponding to single transitions.
  Arguments (provided by the program) must be equal.
  Results (provided by the outside world) can vary as long as they
  can be converted safely to values. -/

inductive match_traces (ge : Senv.t) : trace → trace → Prop where
  | match_traces_E0 :
      match_traces ge [] []
  | match_traces_syscall (id : String) (args : List eventval) (res1 res2 : eventval) :
      eventval_valid ge res1 → eventval_valid ge res2 → eventval_type res1 = eventval_type res2 →
      match_traces ge [Event_syscall id args res1] [Event_syscall id args res2]
  | match_traces_vload (chunk : memory_chunk) (id : ident) (ofs : ptrofs) (res1 res2 : eventval) :
      eventval_valid ge res1 → eventval_valid ge res2 → eventval_type res1 = eventval_type res2 →
      match_traces ge [Event_vload chunk id ofs res1] [Event_vload chunk id ofs res2]
  | match_traces_vstore (chunk : memory_chunk) (id : ident) (ofs : ptrofs) (arg : eventval) :
      match_traces ge [Event_vstore chunk id ofs arg] [Event_vstore chunk id ofs arg]
  | match_traces_annot (id : String) (args : List eventval) :
      match_traces ge [Event_annot id args] [Event_annot id args]

end MATCH_TRACES

/-! Invariance by change of global environment -/

section MATCH_TRACES_INV

variable {ge1 ge2 : Senv.t}

variable (public_preserved :
  ∀ id, Senv.public_symbol ge2 id = Senv.public_symbol ge1 id)

include public_preserved in
theorem match_traces_preserved :
    ∀ t1 t2, match_traces ge1 t1 t2 → match_traces ge2 t1 t2 := by
  intro t1 t2 H
  have hv := eventval_valid_preserved public_preserved
  cases H with
  | match_traces_E0 => exact .match_traces_E0
  | match_traces_syscall _ _ _ _ h1 h2 ht => exact .match_traces_syscall _ _ _ _ (hv _ h1) (hv _ h2) ht
  | match_traces_vload _ _ _ _ _ h1 h2 ht => exact .match_traces_vload _ _ _ _ _ (hv _ h1) (hv _ h2) ht
  | match_traces_vstore => exact .match_traces_vstore _ _ _ _
  | match_traces_annot => exact .match_traces_annot _ _

end MATCH_TRACES_INV

/-- An output trace is a trace composed only of output events,
  that is, events that do not take any result from the outside world. -/

def output_event (ev : event) : Prop :=
  match ev with
  | Event_syscall _ _ _ => False
  | Event_vload _ _ _ _ => False
  | Event_vstore _ _ _ _ => True
  | Event_annot _ _ => True

def output_trace (t : trace) : Prop :=
  match t with
  | [] => True
  | ev :: t' => output_event ev ∧ output_trace t'

/-! # Semantics of volatile memory accesses -/

inductive volatile_load (ge : Senv.t) :
    memory_chunk → mem → block → ptrofs → trace → val → Prop where
  | volatile_load_vol (chunk : memory_chunk) (m : mem) (b : block) (ofs : ptrofs) (id : ident)
      (ev : eventval) (v : val) :
      Senv.block_is_volatile ge b = true →
      Senv.find_symbol ge id = some b →
      eventval_match ge ev (type_of_chunk chunk) v →
      volatile_load ge chunk m b ofs
                      [Event_vload chunk id ofs ev]
                      (Val.load_result chunk v)
  | volatile_load_nonvol (chunk : memory_chunk) (m : mem) (b : block) (ofs : ptrofs) (v : val) :
      Senv.block_is_volatile ge b = false →
      Mem.load chunk m b (Ptrofs.unsigned ofs) = some v →
      volatile_load ge chunk m b ofs E0 v

inductive volatile_store (ge : Senv.t) :
    memory_chunk → mem → block → ptrofs → val → trace → mem → Prop where
  | volatile_store_vol (chunk : memory_chunk) (m : mem) (b : block) (ofs : ptrofs) (id : ident)
      (ev : eventval) (v : val) :
      Senv.block_is_volatile ge b = true →
      Senv.find_symbol ge id = some b →
      eventval_match ge ev (type_of_chunk chunk) (Val.load_result chunk v) →
      volatile_store ge chunk m b ofs v
                      [Event_vstore chunk id ofs ev]
                      m
  | volatile_store_nonvol (chunk : memory_chunk) (m : mem) (b : block) (ofs : ptrofs) (v : val)
      (m' : mem) :
      Senv.block_is_volatile ge b = false →
      Mem.store chunk m b (Ptrofs.unsigned ofs) v = some m' →
      volatile_store ge chunk m b ofs v E0 m'

/-! # Semantics of external functions -/

/-- For each external function, its behavior is defined by a predicate relating:
- the global symbol environment
- the values of the arguments passed to this function
- the memory state before the call
- the result value of the call
- the memory state after the call
- the trace generated by the call (can be empty). -/

abbrev extcall_sem : Type :=
  Senv.t → List val → mem → trace → val → mem → Prop

/-- We now specify the expected properties of this predicate. -/

def loc_out_of_bounds (m : mem) (b : block) (ofs : Int) : Prop :=
  ¬ Mem.perm m b ofs perm_kind.Max permission.Nonempty

def loc_not_writable (m : mem) (b : block) (ofs : Int) : Prop :=
  ¬ Mem.perm m b ofs perm_kind.Max Writable

def loc_unmapped (f : meminj) (b : block) (_ofs : Int) : Prop :=
  f b = none

def loc_out_of_reach (f : meminj) (m : mem) (b : block) (ofs : Int) : Prop :=
  ∀ b0 delta,
  f b0 = some (b, delta) → ¬ Mem.perm m b0 (ofs - delta) perm_kind.Max permission.Nonempty

def inject_separated (f f' : meminj) (m1 m2 : mem) : Prop :=
  ∀ b1 b2 delta,
  f b1 = none → f' b1 = some (b2, delta) →
  ¬ Mem.valid_block m1 b1 ∧ ¬ Mem.valid_block m2 b2

structure extcall_properties (sem : extcall_sem) (sg : signature) : Prop where
  mk_extcall_properties ::
  /-- The return value of an external call must agree with its signature. -/
  ec_well_typed :
    ∀ ge vargs m1 t vres m2,
    sem ge vargs m1 t vres m2 →
    Val.has_rettype vres sg.sig_res
  /-- The semantics is invariant under change of global environment that preserves symbols. -/
  ec_symbols_preserved :
    ∀ ge1 ge2 vargs m1 t vres m2,
    Senv.equiv ge1 ge2 →
    sem ge1 vargs m1 t vres m2 →
    sem ge2 vargs m1 t vres m2
  /-- External calls cannot invalidate memory blocks.  (Remember that
  freeing a block does not invalidate its block identifier.) -/
  ec_valid_block :
    ∀ ge vargs m1 t vres m2 b,
    sem ge vargs m1 t vres m2 →
    Mem.valid_block m1 b → Mem.valid_block m2 b
  /-- External calls cannot increase the max permissions of a valid block.
    They can decrease the max permissions, e.g. by freeing. -/
  ec_max_perm :
    ∀ ge vargs m1 t vres m2 b ofs p,
    sem ge vargs m1 t vres m2 →
    Mem.valid_block m1 b → Mem.perm m2 b ofs perm_kind.Max p → Mem.perm m1 b ofs perm_kind.Max p
  /-- External call cannot modify memory unless they have `Max, Writable`
   permissions. -/
  ec_readonly :
    ∀ ge vargs m1 t vres m2 b ofs n bytes,
    sem ge vargs m1 t vres m2 →
    Mem.valid_block m1 b →
    Mem.loadbytes m2 b ofs n = some bytes →
    (∀ i, ofs ≤ i ∧ i < ofs + n → ¬ Mem.perm m1 b i perm_kind.Max Writable) →
    Mem.loadbytes m1 b ofs n = some bytes
  /-- External calls must commute with memory extensions, in the
  following sense. -/
  ec_mem_extends :
    ∀ ge vargs m1 t vres m2 m1' vargs',
    sem ge vargs m1 t vres m2 →
    Mem.«extends» m1 m1' →
    Val.lessdef_list vargs vargs' →
    ∃ vres', ∃ m2',
       sem ge vargs' m1' t vres' m2'
    ∧ Val.lessdef vres vres'
    ∧ Mem.«extends» m2 m2'
    ∧ Mem.unchanged_on (loc_out_of_bounds m1) m1' m2'
  /-- External calls must commute with memory injections,
  in the following sense. -/
  ec_mem_inject :
    ∀ ge1 ge2 vargs m1 t vres m2 f m1' vargs',
    symbols_inject f ge1 ge2 →
    sem ge1 vargs m1 t vres m2 →
    Mem.inject f m1 m1' →
    Val.inject_list f vargs vargs' →
    ∃ f', ∃ vres', ∃ m2',
       sem ge2 vargs' m1' t vres' m2'
    ∧ Val.inject f' vres vres'
    ∧ Mem.inject f' m2 m2'
    ∧ Mem.unchanged_on (loc_unmapped f) m1 m2
    ∧ Mem.unchanged_on (loc_out_of_reach f m1) m1' m2'
    ∧ inject_incr f f'
    ∧ inject_separated f f' m1 m1'
  /-- External calls produce at most one event. -/
  ec_trace_length :
    ∀ ge vargs m t vres m',
    sem ge vargs m t vres m' → List.length t ≤ 1
  /-- External calls must be receptive to changes of traces by another, matching trace. -/
  ec_receptive :
    ∀ ge vargs m t1 vres1 m1 t2,
    sem ge vargs m t1 vres1 m1 → match_traces ge t1 t2 →
    ∃ vres2, ∃ m2, sem ge vargs m t2 vres2 m2
  /-- External calls must be deterministic up to matching between traces. -/
  ec_determ :
    ∀ ge vargs m t1 vres1 m1 t2 vres2 m2,
    sem ge vargs m t1 vres1 m1 → sem ge vargs m t2 vres2 m2 →
    match_traces ge t1 t2 ∧ (t1 = t2 → vres1 = vres2 ∧ m1 = m2)

/-! ## Semantics of volatile loads -/

inductive volatile_load_sem (chunk : memory_chunk) (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | volatile_load_sem_intro (b : block) (ofs : ptrofs) (m : mem) (t : trace) (v : val) :
      volatile_load ge chunk m b ofs t v →
      volatile_load_sem chunk ge [Vptr b ofs] m t v m

theorem volatile_load_preserved :
    ∀ ge1 ge2 chunk m b ofs t v,
    Senv.equiv ge1 ge2 →
    volatile_load ge1 chunk m b ofs t v →
    volatile_load ge2 chunk m b ofs t v := by
  intro ge1 ge2 chunk m b ofs t v ⟨A, B, C⟩ H0
  cases H0 with
  | volatile_load_vol id ev v h1 h2 h3 =>
    exact .volatile_load_vol _ _ _ _ id ev v (by rw [C]; exact h1) (by rw [A]; exact h2)
      (eventval_match_preserved B A _ _ _ h3)
  | volatile_load_nonvol _ h1 h2 =>
    exact .volatile_load_nonvol _ _ _ _ _ (by rw [C]; exact h1) h2

theorem volatile_load_extends :
    ∀ ge chunk m b ofs t v m',
    volatile_load ge chunk m b ofs t v →
    Mem.«extends» m m' →
    ∃ v', volatile_load ge chunk m' b ofs t v' ∧ Val.lessdef v v' := by
  intro ge chunk m b ofs t v m' H H0
  cases H with
  | volatile_load_vol id ev v h1 h2 h3 =>
    exact ⟨_, .volatile_load_vol _ _ _ _ id ev v h1 h2 h3, Val.lessdef_refl _⟩
  | volatile_load_nonvol _ h1 h2 =>
    obtain ⟨v', A, B⟩ := Mem.load_extends _ _ _ _ _ _ H0 h2
    exact ⟨v', .volatile_load_nonvol _ _ _ _ _ h1 A, B⟩

theorem volatile_load_inject :
    ∀ ge1 ge2 f chunk m b ofs t v b' ofs' m',
    symbols_inject f ge1 ge2 →
    volatile_load ge1 chunk m b ofs t v →
    Val.inject f (Vptr b ofs) (Vptr b' ofs') →
    Mem.inject f m m' →
    ∃ v', volatile_load ge2 chunk m' b' ofs' t v' ∧ Val.inject f v v' := by
  intro ge1 ge2 f chunk m b ofs t v b' ofs' m' SI VL VI MI
  have SI' := SI
  obtain ⟨A, B, C, D⟩ := SI'
  cases VL with
  | volatile_load_vol id ev v h1 h2 h3 =>
    cases VI with
    | inject_ptr _ _ _ _ delta hm ho =>
      obtain ⟨U, V⟩ := B id b b' delta hm h2
      subst U
      obtain ⟨v2, X, Y⟩ := eventval_match_inject_2 SI _ _ _ h3
      subst ho
      rw [show Ptrofs.repr 0 = Ptrofs.zero from rfl, Ptrofs.add_zero]
      refine ⟨Val.load_result chunk v2, .volatile_load_vol _ _ _ _ id ev v2 ?_ V X,
        Val.load_result_inject f _ _ _ Y⟩
      rw [D _ _ _ hm]; exact h1
  | volatile_load_nonvol _ h1 h2 =>
    obtain ⟨v2, X, Y⟩ := Mem.loadv_inject _ _ _ _ _ _ _ MI (show Mem.loadv chunk m (Vptr b ofs) = some v from h2)
      VI
    refine ⟨v2, .volatile_load_nonvol _ _ _ _ _ ?_ X, Y⟩
    cases VI with
    | inject_ptr _ _ _ _ delta hm ho => rw [D _ _ _ hm]; exact h1

theorem volatile_load_receptive :
    ∀ ge chunk m b ofs t1 t2 v1,
    volatile_load ge chunk m b ofs t1 v1 → match_traces ge t1 t2 →
    ∃ v2, volatile_load ge chunk m b ofs t2 v2 := by
  intro ge chunk m b ofs t1 t2 v1 H H0
  cases H with
  | volatile_load_vol id ev v h1 h2 h3 =>
    cases H0 with
    | match_traces_vload _ _ _ _ res2 hv1 hv2 ht =>
      obtain ⟨v', EM⟩ := eventval_match_receptive _ _ _ _ h3 hv1 hv2 ht
      exact ⟨Val.load_result chunk v', .volatile_load_vol _ _ _ _ id _ _ h1 h2 EM⟩
  | volatile_load_nonvol _ h1 h2 =>
    cases H0 with
    | match_traces_E0 => exact ⟨v1, .volatile_load_nonvol _ _ _ _ _ h1 h2⟩

theorem volatile_load_ok :
    ∀ chunk,
    extcall_properties (volatile_load_sem chunk)
                       (mksignature [Xptr] (xtype_of_chunk chunk) cc_default) := by
  intro chunk
  constructor
  -- well typed
  · intro ge vargs m1 t vres m2 H
    cases H with
    | volatile_load_sem_intro b ofs m t v H0 =>
      cases H0 with
      | volatile_load_vol => exact Val.load_result_xtype _ _
      | volatile_load_nonvol _ _ h => exact Mem.load_xtype _ _ _ _ _ h
  -- symbols
  · intro ge1 ge2 vargs m1 t vres m2 H H0
    cases H0 with
    | volatile_load_sem_intro b ofs m t v H1 =>
      exact .volatile_load_sem_intro _ _ _ _ _ (volatile_load_preserved _ _ _ _ _ _ _ _ H H1)
  -- valid blocks
  · intro ge vargs m1 t vres m2 b H h; cases H; exact h
  -- max perms
  · intro ge vargs m1 t vres m2 b ofs p H _ h; cases H; exact h
  -- readonly
  · intro ge vargs m1 t vres m2 b ofs n bytes H _ h _; cases H; exact h
  -- mem extends
  · intro ge vargs m1 t vres m2 m1' vargs' H H0 H1
    cases H with
    | volatile_load_sem_intro b ofs m t v H2 =>
      cases H1 with
      | lessdef_list_cons h1 h2 =>
        cases h2
        cases h1
        obtain ⟨v', A, B⟩ := volatile_load_extends _ _ _ _ _ _ _ _ H2 H0
        exact ⟨v', m1', .volatile_load_sem_intro _ _ _ _ _ A, B, H0, Mem.unchanged_on_refl _ _⟩
  -- mem injects
  · intro ge1 ge2 vargs m1 t vres m2 f m1' vargs' SI H H0 H1
    cases H with
    | volatile_load_sem_intro b ofs m t v H2 =>
      cases H1 with
      | inject_list_cons h1 h2 =>
        cases h2
        cases h1 with
        | inject_ptr _ _ b' _ delta hm ho =>
          obtain ⟨v', A, B⟩ := volatile_load_inject _ _ _ _ _ _ _ _ _ _ _ _ SI H2
            (.inject_ptr _ _ _ _ _ hm ho) H0
          exact ⟨f, v', m1', .volatile_load_sem_intro _ _ _ _ _ A, B, H0,
            Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _, inject_incr_refl _,
            fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2⟩
  -- trace length
  · intro ge vargs m t vres m' H
    cases H with
    | volatile_load_sem_intro b ofs m t v H0 => cases H0 <;> simp
  -- receptive
  · intro ge vargs m t1 vres1 m1 t2 H H0
    cases H with
    | volatile_load_sem_intro b ofs m t v H1 =>
      obtain ⟨v2, A⟩ := volatile_load_receptive _ _ _ _ _ _ _ _ H1 H0
      exact ⟨v2, m, .volatile_load_sem_intro _ _ _ _ _ A⟩
  -- determ
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 H H0
    cases H with
    | volatile_load_sem_intro b ofs m t v H1 =>
      cases H0 with
      | volatile_load_sem_intro _ _ _ t' v' H2 =>
        cases H1 with
        | volatile_load_vol id ev v h1 h2 h3 =>
          cases H2 with
          | volatile_load_vol id0 ev0 v0 h1' h2' h3' =>
            have : id = id0 := Senv.find_symbol_injective _ _ _ _ h2 h2'
            subst this
            refine ⟨.match_traces_vload _ _ _ _ _ (eventval_match_valid _ _ _ h3)
              (eventval_match_valid _ _ _ h3') (eventval_match_same_type _ _ _ _ _ h3 h3'), ?_⟩
            intro EQ
            simp only [List.cons.injEq, event.Event_vload.injEq, and_true, true_and] at EQ
            subst EQ
            rw [eventval_match_determ_1 _ _ _ _ h3 h3']
            exact ⟨rfl, rfl⟩
          | volatile_load_nonvol _ h1' _ => rw [h1] at h1'; cases h1'
        | volatile_load_nonvol _ h1 h2 =>
          cases H2 with
          | volatile_load_vol _ _ _ h1' => rw [h1] at h1'; cases h1'
          | volatile_load_nonvol _ _ h2' =>
            rw [h2] at h2'; cases h2'
            exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩

/-! ## Semantics of volatile stores -/

inductive volatile_store_sem (chunk : memory_chunk) (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | volatile_store_sem_intro (b : block) (ofs : ptrofs) (m1 : mem) (v : val) (t : trace)
      (m2 : mem) :
      volatile_store ge chunk m1 b ofs v t m2 →
      volatile_store_sem chunk ge [Vptr b ofs, v] m1 t Vundef m2

theorem volatile_store_preserved :
    ∀ ge1 ge2 chunk m1 b ofs v t m2,
    Senv.equiv ge1 ge2 →
    volatile_store ge1 chunk m1 b ofs v t m2 →
    volatile_store ge2 chunk m1 b ofs v t m2 := by
  intro ge1 ge2 chunk m1 b ofs v t m2 ⟨A, B, C⟩ H0
  cases H0 with
  | volatile_store_vol id ev v h1 h2 h3 =>
    exact .volatile_store_vol _ _ _ _ id ev v (by rw [C]; exact h1) (by rw [A]; exact h2)
      (eventval_match_preserved B A _ _ _ h3)
  | volatile_store_nonvol _ _ h1 h2 =>
    exact .volatile_store_nonvol _ _ _ _ _ _ (by rw [C]; exact h1) h2

theorem unchanged_on_readonly :
    ∀ m1 m2 b ofs n bytes,
    Mem.unchanged_on (loc_not_writable m1) m1 m2 →
    Mem.valid_block m1 b →
    Mem.loadbytes m2 b ofs n = some bytes →
    (∀ i, ofs ≤ i ∧ i < ofs + n → ¬ Mem.perm m1 b i perm_kind.Max Writable) →
    Mem.loadbytes m1 b ofs n = some bytes := by
  intro m1 m2 b ofs n bytes H H0 H1 H2
  rw [← H1]; symm
  exact Mem.loadbytes_unchanged_on_1 (loc_not_writable m1) _ _ _ _ _ H H0 H2

theorem volatile_store_readonly :
    ∀ ge chunk1 m1 b1 ofs1 v t m2,
    volatile_store ge chunk1 m1 b1 ofs1 v t m2 →
    Mem.unchanged_on (loc_not_writable m1) m1 m2 := by
  intro ge chunk1 m1 b1 ofs1 v t m2 H
  cases H with
  | volatile_store_vol => exact Mem.unchanged_on_refl _ _
  | volatile_store_nonvol _ _ _ h =>
    apply Mem.store_unchanged_on _ _ _ _ _ _ _ h
    obtain ⟨P, _⟩ := Mem.store_valid_access_3 h
    intro i hi H2
    exact H2 (Mem.perm_cur_max _ _ _ _ (P i hi))

theorem volatile_store_extends :
    ∀ ge chunk m1 b ofs v t m2 m1' v',
    volatile_store ge chunk m1 b ofs v t m2 →
    Mem.«extends» m1 m1' →
    Val.lessdef v v' →
    ∃ m2',
       volatile_store ge chunk m1' b ofs v' t m2'
    ∧ Mem.«extends» m2 m2'
    ∧ Mem.unchanged_on (loc_out_of_bounds m1) m1' m2' := by
  intro ge chunk m1 b ofs v t m2 m1' v' H H0 H1
  cases H with
  | volatile_store_vol id ev v h1 h2 h3 =>
    exact ⟨m1', .volatile_store_vol _ _ _ _ id ev _ h1 h2
      (eventval_match_lessdef _ _ _ _ h3 (Val.load_result_lessdef _ _ _ H1)), H0,
      Mem.unchanged_on_refl _ _⟩
  | volatile_store_nonvol _ m' h1 h2 =>
    obtain ⟨m2', A, B⟩ := Mem.store_within_extends _ _ _ _ _ _ _ _ H0 h2
      H1
    refine ⟨m2', .volatile_store_nonvol _ _ _ _ _ _ h1 A, B, ?_⟩
    apply Mem.store_unchanged_on _ _ _ _ _ _ _ A
    intro i hi H3
    obtain ⟨P, _⟩ := Mem.store_valid_access_3 h2
    exact H3 (Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ (P i hi) (.perm_any_N _)))

theorem volatile_store_inject :
    ∀ ge1 ge2 f chunk m1 b ofs v t m2 m1' b' ofs' v',
    symbols_inject f ge1 ge2 →
    volatile_store ge1 chunk m1 b ofs v t m2 →
    Val.inject f (Vptr b ofs) (Vptr b' ofs') →
    Val.inject f v v' →
    Mem.inject f m1 m1' →
    ∃ m2',
         volatile_store ge2 chunk m1' b' ofs' v' t m2'
      ∧ Mem.inject f m2 m2'
      ∧ Mem.unchanged_on (loc_unmapped f) m1 m2
      ∧ Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' := by
  intro ge1 ge2 f chunk m1 b ofs v t m2 m1' b' ofs' v' SI VS AI VI MI
  have SI' := SI
  obtain ⟨P, Q, R, S⟩ := SI'
  cases VS with
  | volatile_store_vol id ev v h1 h2 h3 =>
    cases AI with
    | inject_ptr _ _ _ _ delta hm ho =>
      obtain ⟨A, B⟩ := Q id b b' delta hm h2
      subst A; subst ho
      rw [show Ptrofs.repr 0 = Ptrofs.zero from rfl, Ptrofs.add_zero]
      refine ⟨m1', .volatile_store_vol _ _ _ _ id ev _ (by rw [S _ _ _ hm]; exact h1) B
        (eventval_match_inject SI _ _ _ _ h3 (Val.load_result_inject f _ _ _ VI)), MI,
        Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _⟩
  | volatile_store_nonvol _ m' h1 h2 =>
    have AI' := AI
    cases AI' with
    | inject_ptr _ _ _ _ delta hm ho =>
      have ST : Mem.storev chunk m1 (Vptr b ofs) v = some _ := h2
      obtain ⟨m2', A, B⟩ := Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ MI ST
        AI VI
      refine ⟨m2', .volatile_store_nonvol _ _ _ _ _ _ (by rw [S _ _ _ hm]; exact h1) A, B, ?_, ?_⟩
      · apply Mem.store_unchanged_on _ _ _ _ _ _ _ h2
        intro i _ H3
        unfold loc_unmapped at H3; rw [hm] at H3; cases H3
      · apply Mem.store_unchanged_on _ _ _ _ _ _ _ A
        intro i hi H3
        subst ho
        have EQ : Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta)) = Ptrofs.unsigned ofs + delta :=
          Mem.address_inject _ _ _ _ _ _ _ _ MI
            ((Mem.store_valid_access_3 h2).1 _ ⟨Int.le_refl _, by have := size_chunk_pos chunk; omega⟩) hm
        rw [EQ] at hi
        apply H3 b delta hm
        obtain ⟨X, _⟩ := Mem.store_valid_access_3 h2
        exact Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ (X _ ⟨by omega, by omega⟩) (.perm_any_N _))

theorem volatile_store_receptive :
    ∀ ge chunk m b ofs v t1 m1 t2,
    volatile_store ge chunk m b ofs v t1 m1 → match_traces ge t1 t2 → t1 = t2 := by
  intro ge chunk m b ofs v t1 m1 t2 H H0
  cases H <;> cases H0 <;> rfl

theorem volatile_store_ok :
    ∀ chunk,
    extcall_properties (volatile_store_sem chunk)
                       (mksignature [Xptr, xtype_of_chunk chunk] Xvoid cc_default) := by
  intro chunk
  constructor
  -- well typed
  · intro ge vargs m1 t vres m2 H; cases H; trivial
  -- symbols preserved
  · intro ge1 ge2 vargs m1 t vres m2 H H0
    cases H0 with
    | volatile_store_sem_intro b ofs m1 v t m2 H1 =>
      exact .volatile_store_sem_intro _ _ _ _ _ _ (volatile_store_preserved _ _ _ _ _ _ _ _ _ H H1)
  -- valid block
  · intro ge vargs m1 t vres m2 b H h
    cases H with
    | volatile_store_sem_intro _ _ _ _ _ _ H1 =>
      cases H1 with
      | volatile_store_vol => exact h
      | volatile_store_nonvol _ _ _ h2 => exact Mem.store_valid_block_1 h2 _ h
  -- perms
  · intro ge vargs m1 t vres m2 b ofs p H _ h
    cases H with
    | volatile_store_sem_intro _ _ _ _ _ _ H1 =>
      cases H1 with
      | volatile_store_vol => exact h
      | volatile_store_nonvol _ _ _ h2 => exact Mem.perm_store_2 h2 _ _ _ _ h
  -- readonly
  · intro ge vargs m1 t vres m2 b ofs n bytes H h1 h2 h3
    cases H with
    | volatile_store_sem_intro _ _ _ _ _ _ H1 =>
      exact unchanged_on_readonly _ _ _ _ _ _ (volatile_store_readonly _ _ _ _ _ _ _ _ H1) h1 h2 h3
  -- mem extends
  · intro ge vargs m1 t vres m2 m1' vargs' H H0 H1
    cases H with
    | volatile_store_sem_intro b ofs m1 v t m2 H2 =>
      cases H1 with
      | lessdef_list_cons h1 h2 =>
        cases h2 with
        | lessdef_list_cons h3 h4 =>
          cases h4
          cases h1
          obtain ⟨m2', A, B, C⟩ := volatile_store_extends _ _ _ _ _ _ _ _ _ _ H2 H0 h3
          exact ⟨Vundef, m2', .volatile_store_sem_intro _ _ _ _ _ _ A, Val.lessdef_refl _, B, C⟩
  -- mem inject
  · intro ge1 ge2 vargs m1 t vres m2 f m1' vargs' SI H H0 H1
    cases H with
    | volatile_store_sem_intro b ofs m1 v t m2 H2 =>
      cases H1 with
      | inject_list_cons h1 h2 =>
        cases h2 with
        | inject_list_cons h3 h4 =>
          cases h4
          cases h1 with
          | inject_ptr _ _ b' _ delta hm ho =>
            obtain ⟨m2', A, B, C, D⟩ := volatile_store_inject _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI H2
              (.inject_ptr _ _ _ _ _ hm ho) h3 H0
            exact ⟨f, Vundef, m2', .volatile_store_sem_intro _ _ _ _ _ _ A, .val_inject_undef _, B,
              C, D, inject_incr_refl _, fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2⟩
  -- trace length
  · intro ge vargs m t vres m' H
    cases H with
    | volatile_store_sem_intro _ _ _ _ _ _ H0 => cases H0 <;> simp
  -- receptive
  · intro ge vargs m t1 vres1 m1 t2 H H0
    have : t1 = t2 := by
      cases H with
      | volatile_store_sem_intro _ _ _ _ _ _ H1 => exact volatile_store_receptive _ _ _ _ _ _ _ _ _ H1 H0
    subst this
    exact ⟨vres1, m1, H⟩
  -- determ
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 H H0
    cases H with
    | volatile_store_sem_intro b ofs m v t m1 H1 =>
      cases H0 with
      | volatile_store_sem_intro _ _ _ _ t' m2 H2 =>
        cases H1 with
        | volatile_store_vol id ev v h1 h2 h3 =>
          cases H2 with
          | volatile_store_vol id0 ev0 v0 h1' h2' h3' =>
            have : id = id0 := Senv.find_symbol_injective _ _ _ _ h2 h2'
            subst this
            have : ev = ev0 := eventval_match_determ_2 _ _ _ _ h3 h3'
            subst this
            exact ⟨.match_traces_vstore _ _ _ _, fun _ => ⟨rfl, rfl⟩⟩
          | volatile_store_nonvol _ _ h1' _ => rw [h1] at h1'; cases h1'
        | volatile_store_nonvol _ _ h1 h2 =>
          cases H2 with
          | volatile_store_vol _ _ _ h1' => rw [h1] at h1'; cases h1'
          | volatile_store_nonvol _ _ _ h2' =>
            rw [h2] at h2'; cases h2'
            exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩

/-! ## Semantics of dynamic memory allocation (malloc) -/

inductive extcall_malloc_sem (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | extcall_malloc_sem_intro (sz : ptrofs) (m m' : mem) (b : block) (m'' : mem) :
      Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned sz) = (m', b) →
      Mem.store Mptr m' b (- size_chunk Mptr) (Vptrofs sz) = some m'' →
      extcall_malloc_sem ge [Vptrofs sz] m E0 (Vptr b Ptrofs.zero) m''

-- Lean: `Vptrofs` is injective (Rocq's inline argument through `Ptrofs.of_int64_to_int64`).
private theorem Vptrofs_inj {sz sz0 : ptrofs} (h : Vptrofs sz0 = Vptrofs sz) : sz0 = sz := by
  simp only [Vptrofs, Archi.ptr64, if_true, val.Vlong.injEq] at h
  rw [← Ptrofs.of_int64_to_int64 sz0, ← Ptrofs.of_int64_to_int64 sz, h]

theorem extcall_malloc_ok :
    extcall_properties extcall_malloc_sem
                       (mksignature [Xsize_t] Xptr cc_default) := by
  have UNCHANGED :
      ∀ (P : block → Int → Prop) m lo hi v m' b m'',
      Mem.alloc m lo hi = (m', b) →
      Mem.store Mptr m' b lo v = some m'' →
      Mem.unchanged_on P m m'' := by
    intro P m lo hi v m' b m'' H H0
    apply Mem.unchanged_on_implies (fun b1 _ => b1 ≠ b)
    · apply Mem.unchanged_on_trans _ _ m'
      · exact Mem.alloc_unchanged_on _ _ _ _ _ _ H
      · apply Mem.store_unchanged_on _ _ _ _ _ _ _ H0
        intro i _ h; exact h rfl
    · intro b0 ofs _ hv
      exact Mem.valid_not_valid_diff _ _ _ hv (Mem.fresh_block_alloc H)
  constructor
  -- well typed
  · intro ge vargs m1 t vres m2 H; cases H; trivial
  -- symbols preserved
  · intro ge1 ge2 vargs m1 t vres m2 _ H0
    cases H0 with
    | extcall_malloc_sem_intro sz m m' b m'' h1 h2 => exact .extcall_malloc_sem_intro _ _ _ _ _ h1 h2
  -- valid block
  · intro ge vargs m1 t vres m2 b H h
    cases H with
    | extcall_malloc_sem_intro sz m m' b' m'' h1 h2 =>
      exact Mem.store_valid_block_1 h2 _ (Mem.valid_block_alloc h1 _ h)
  -- perms
  · intro ge vargs m1 t vres m2 b ofs p H hv h
    cases H with
    | extcall_malloc_sem_intro sz m m' b' m'' h1 h2 =>
      have := Mem.perm_alloc_inv h1 _ _ _ _ (Mem.perm_store_2 h2 _ _ _ _ h)
      rw [if_neg (Mem.valid_not_valid_diff _ _ _ hv (Mem.fresh_block_alloc h1))] at this
      exact this
  -- readonly
  · intro ge vargs m1 t vres m2 b ofs n bytes H h1 h2 h3
    cases H with
    | extcall_malloc_sem_intro sz m m' b' m'' A B =>
      exact unchanged_on_readonly _ _ _ _ _ _ (UNCHANGED _ _ _ _ _ _ _ _ A B) h1 h2
        h3
  -- mem extends
  · intro ge vargs m1 t vres m2 m1' vargs' H H0 H1
    cases H with
    | extcall_malloc_sem_intro sz m m' b m'' h1 h2 =>
      cases H1 with
      | lessdef_list_cons h3 h4 =>
        cases h4
        rename_i v2
        have SZ : v2 = Vptrofs sz := by
          simp only [Vptrofs, Archi.ptr64, if_true] at h3 ⊢
          cases h3; rfl
        subst SZ
        obtain ⟨m3', A, B⟩ := Mem.alloc_extends _ _ _ _ _ _ _ _ H0 h1 (Int.le_refl _) (Int.le_refl _)
        obtain ⟨m2', C, D⟩ := Mem.store_within_extends _ _ _ _ _ _ _ _ B h2
          ((Val.lessdef_refl _))
        exact ⟨Vptr b Ptrofs.zero, m2', .extcall_malloc_sem_intro _ _ _ _ _ A C, Val.lessdef_refl _,
          D, UNCHANGED _ _ _ _ _ _ _ _ A C⟩
  -- mem injects
  · intro ge1 ge2 vargs m1 t vres m2 f m1' vargs' _ H H0 H1
    cases H with
    | extcall_malloc_sem_intro sz m m' b m'' h1 h2 =>
      cases H1 with
      | inject_list_cons h3 h4 =>
        cases h4
        rename_i v'
        have SZ : v' = Vptrofs sz := by
          simp only [Vptrofs, Archi.ptr64, if_true] at h3 ⊢
          cases h3; rfl
        subst SZ
        obtain ⟨f', m3', b', ALLOC, A, B, C, D⟩ :=
          Mem.alloc_parallel_inject _ _ _ _ _ _ _ _ _ H0 h1 (Int.le_refl _) (Int.le_refl _)
        obtain ⟨m2', E, G⟩ := Mem.store_mapped_inject _ _ _ _ _ _ _ _ _ _ (Vptrofs sz) A h2 C
          (by simp only [Vptrofs, Archi.ptr64, if_true]; exact .inject_long _)
        rw [_root_.Int.add_zero] at E
        refine ⟨f', Vptr b' Ptrofs.zero, m2', .extcall_malloc_sem_intro _ _ _ _ _ ALLOC E,
          .inject_ptr _ _ _ _ _ C rfl, G, UNCHANGED _ _ _ _ _ _ _ _ h1 h2,
          UNCHANGED _ _ _ _ _ _ _ _ ALLOC E, B, ?_⟩
        intro b1 b2 delta hf hf'
        by_cases hb : b1 = b
        · subst hb
          rw [C] at hf'; cases hf'
          exact ⟨Mem.fresh_block_alloc h1, Mem.fresh_block_alloc ALLOC⟩
        · rw [D _ hb] at hf'; rw [hf] at hf'; cases hf'
  -- trace length
  · intro ge vargs m t vres m' H; cases H; simp
  -- receptive
  · intro ge vargs m t1 vres1 m1 t2 H H0
    have : t1 = t2 := by cases H; cases H0; rfl
    subst this
    exact ⟨vres1, m1, H⟩
  -- determ
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 H H0
    cases H with
    | extcall_malloc_sem_intro sz m m' b m'' h1 h2 =>
      generalize hv : [Vptrofs sz] = vl at H0
      cases H0 with
      | extcall_malloc_sem_intro sz0 _ m'0 b0 m''0 h1' h2' =>
        simp only [List.cons.injEq, and_true] at hv
        have := Vptrofs_inj hv
        subst this
        rw [h1] at h1'; cases h1'
        rw [h2] at h2'; cases h2'
        exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩

/-! ## Semantics of dynamic memory deallocation (free) -/

inductive extcall_free_sem (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | extcall_free_sem_ptr (b : block) (lo : ptrofs) (sz : ptrofs) (m m' : mem) :
      Mem.load Mptr m b (Ptrofs.unsigned lo - size_chunk Mptr) = some (Vptrofs sz) →
      Mem.free m b (Ptrofs.unsigned lo - size_chunk Mptr) (Ptrofs.unsigned lo + Ptrofs.unsigned sz) = some m' →
      extcall_free_sem ge [Vptr b lo] m E0 Vundef m'
  | extcall_free_sem_null (m : mem) :
      extcall_free_sem ge [Vnullptr] m E0 Vundef m

theorem extcall_free_ok :
    extcall_properties extcall_free_sem
                       (mksignature [Xptr] Xvoid cc_default) := by
  constructor
  -- well typed
  · intro ge vargs m1 t vres m2 H; cases H <;> trivial
  -- symbols preserved
  · intro ge1 ge2 vargs m1 t vres m2 _ H0
    cases H0 with
    | extcall_free_sem_ptr b lo sz m m' h1 h2 => exact .extcall_free_sem_ptr _ _ _ _ _ h1 h2
    | extcall_free_sem_null m => exact .extcall_free_sem_null _
  -- valid block
  · intro ge vargs m1 t vres m2 b H h
    cases H with
    | extcall_free_sem_ptr _ _ _ _ _ _ h2 => exact Mem.valid_block_free_1 h2 _ h
    | extcall_free_sem_null => exact h
  -- perms
  · intro ge vargs m1 t vres m2 b ofs p H _ h
    cases H with
    | extcall_free_sem_ptr _ _ _ _ _ _ h2 => exact Mem.perm_free_3 h2 _ _ _ _ h
    | extcall_free_sem_null => exact h
  -- readonly
  · intro ge vargs m1 t vres m2 b ofs n bytes H h1 h2 h3
    refine unchanged_on_readonly _ _ _ _ _ _ ?_ h1 h2 h3
    cases H with
    | extcall_free_sem_ptr _ _ _ _ _ _ h =>
      apply Mem.free_unchanged_on _ _ _ _ _ _ h
      intro i hi H5
      exact H5 (Mem.perm_cur_max _ _ _ _
        (Mem.perm_implies _ _ _ _ _ _ (Mem.free_range_perm h i hi) (.perm_F_any _)))
    | extcall_free_sem_null => exact Mem.unchanged_on_refl _ _
  -- mem extends
  · intro ge vargs m1 t vres m2 m1' vargs' H H0 H1
    cases H with
    | extcall_free_sem_ptr b lo sz m m' h1 h2 =>
      cases H1 with
      | lessdef_list_cons h3 h4 =>
        cases h4
        cases h3
        obtain ⟨v', A, B⟩ := Mem.load_extends _ _ _ _ _ _ H0 h1
        have : v' = Vptrofs sz := by
          simp only [Vptrofs, Archi.ptr64, if_true] at B ⊢
          cases B; rfl
        subst this
        obtain ⟨m2', C, D⟩ := Mem.free_parallel_extends _ _ _ _ _ _ H0 h2
        refine ⟨Vundef, m2', .extcall_free_sem_ptr _ _ _ _ _ A C, Val.lessdef_refl _, D, ?_⟩
        apply Mem.free_unchanged_on _ _ _ _ _ _ C
        intro i hi H5
        exact H5 (Mem.perm_cur_max _ _ _ _
          (Mem.perm_implies _ _ _ _ _ _ (Mem.free_range_perm h2 i hi) (.perm_F_any _)))
    | extcall_free_sem_null m =>
      cases H1 with
      | lessdef_list_cons h3 h4 =>
        cases h4
        rename_i v2
        have : v2 = Vnullptr := by
          simp only [Vnullptr, Archi.ptr64, if_true] at h3 ⊢
          cases h3; rfl
        subst this
        exact ⟨Vundef, m1', .extcall_free_sem_null _, Val.lessdef_refl _, H0,
          Mem.unchanged_on_refl _ _⟩
  -- mem inject
  · intro ge1 ge2 vargs m1 t vres m2 f m1' vargs' _ H H0 H1
    cases H with
    | extcall_free_sem_ptr b lo sz m m' h1 h2 =>
      cases H1 with
      | inject_list_cons h3 h4 =>
        cases h4
        cases h3 with
        | inject_ptr _ _ b' _ delta hm ho =>
          subst ho
          obtain ⟨v', A, B⟩ := Mem.load_inject _ _ _ _ _ _ _ _ _ H0 h1 hm
          have : v' = Vptrofs sz := by
            simp only [Vptrofs, Archi.ptr64, if_true] at B ⊢
            cases B; rfl
          subst this
          have P : Mem.range_perm m1 b (Ptrofs.unsigned lo - size_chunk Mptr)
              (Ptrofs.unsigned lo + Ptrofs.unsigned sz) Cur Freeable := Mem.free_range_perm h2
          have EQ : Ptrofs.unsigned (Ptrofs.add lo (Ptrofs.repr delta)) = Ptrofs.unsigned lo + delta := by
            apply Mem.address_inject_gen _ _ _ _ _ _ _ Freeable H0 _ hm
            right; apply P
            have := size_chunk_pos Mptr
            have := Ptrofs.unsigned_range sz
            omega
          obtain ⟨m2', C, D⟩ := Mem.free_parallel_inject _ _ _ _ _ _ _ _ _ H0 h2 hm
          refine ⟨f, Vundef, m2', .extcall_free_sem_ptr _ _ sz _ m2' ?_ ?_, .val_inject_undef _, D,
            ?_, ?_, inject_incr_refl _, fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2⟩
          · rw [EQ, ← A]; congr 1; omega
          · rw [EQ, ← C]; congr 1 <;> omega
          · apply Mem.free_unchanged_on _ _ _ _ _ _ h2
            intro i _ H5; unfold loc_unmapped at H5; rw [hm] at H5; cases H5
          · apply Mem.free_unchanged_on _ _ _ _ _ _ C
            intro i hi H5
            apply H5 b delta hm
            exact Mem.perm_cur_max _ _ _ _
              (Mem.perm_implies _ _ _ _ _ _ (P _ ⟨by omega, by omega⟩) (.perm_F_any _))
    | extcall_free_sem_null m =>
      cases H1 with
      | inject_list_cons h3 h4 =>
        cases h4
        rename_i v'
        have : v' = Vnullptr := by
          simp only [Vnullptr, Archi.ptr64, if_true] at h3 ⊢
          cases h3; rfl
        subst this
        exact ⟨f, Vundef, m1', .extcall_free_sem_null _, .val_inject_undef _, H0,
          Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _, inject_incr_refl _,
          fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2⟩
  -- trace length
  · intro ge vargs m t vres m' H; cases H <;> simp
  -- receptive
  · intro ge vargs m t1 vres1 m1 t2 H H0
    have : t1 = t2 := by cases H <;> cases H0 <;> rfl
    subst this
    exact ⟨vres1, m1, H⟩
  -- determ
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 H H0
    cases H with
    | extcall_free_sem_ptr b lo sz m m' h1 h2 =>
      generalize hv : [Vptr b lo] = vl at H0
      cases H0 with
      | extcall_free_sem_ptr b0 lo0 sz0 _ m'0 h1' h2' =>
        simp only [List.cons.injEq, and_true, val.Vptr.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        rw [h1] at h1'
        have := Vptrofs_inj (Option.some.inj h1').symm
        subst this
        rw [h2] at h2'; cases h2'
        exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩
      | extcall_free_sem_null =>
        simp [Vnullptr, Archi.ptr64] at hv
    | extcall_free_sem_null m =>
      generalize hv : [Vnullptr] = vl at H0
      cases H0 with
      | extcall_free_sem_ptr => simp [Vnullptr, Archi.ptr64] at hv
      | extcall_free_sem_null => exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩

/-! ## Semantics of `memcpy` operations. -/

-- Lean: Rocq's divisibility premises `(al | sz)`, `(al | Ptrofs.unsigned osrc)` and
-- `(al | Ptrofs.unsigned odst)` are the Boolean `zdivides al _ = true` (the same propositions:
-- `Coqlib.zdivides_iff_dvd`).
inductive extcall_memcpy_sem (sz al : Int) (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | extcall_memcpy_sem_intro (bdst : block) (odst : ptrofs) (bsrc : block) (osrc : ptrofs)
      (m : mem) (bytes : List memval) (m' : mem) :
      (al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8) → sz ≥ 0 → zdivides al sz = true →
      (sz > 0 → zdivides al (Ptrofs.unsigned osrc) = true) →
      (sz > 0 → zdivides al (Ptrofs.unsigned odst) = true) →
      (bsrc ≠ bdst ∨ Ptrofs.unsigned osrc = Ptrofs.unsigned odst
                   ∨ Ptrofs.unsigned osrc + sz ≤ Ptrofs.unsigned odst
                   ∨ Ptrofs.unsigned odst + sz ≤ Ptrofs.unsigned osrc) →
      Mem.loadbytes m bsrc (Ptrofs.unsigned osrc) sz = some bytes →
      Mem.storebytes m bdst (Ptrofs.unsigned odst) bytes = some m' →
      extcall_memcpy_sem sz al ge [Vptr bdst odst, Vptr bsrc osrc] m E0 Vundef m'

theorem extcall_memcpy_ok :
    ∀ sz al,
    extcall_properties (extcall_memcpy_sem sz al)
                       (mksignature [Xptr, Xptr] Xvoid cc_default) := by
  intro sz al
  constructor
  -- return type
  · intro ge vargs m1 t vres m2 H; cases H; trivial
  -- change of globalenv
  · intro ge1 ge2 vargs m1 t vres m2 _ H0
    cases H0 with
    | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' a b c d e f g h =>
      exact .extcall_memcpy_sem_intro _ _ _ _ _ _ _ a b c d e f g h
  -- valid blocks
  · intro ge vargs m1 t vres m2 b H h
    cases H with
    | extcall_memcpy_sem_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h8 => exact Mem.storebytes_valid_block_1 h8 _ h
  -- perms
  · intro ge vargs m1 t vres m2 b ofs p H _ h
    cases H with
    | extcall_memcpy_sem_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h8 => exact Mem.perm_storebytes_2 h8 _ _ _ _ h
  -- readonly
  · intro ge vargs m1 t vres m2 b ofs n bytes H h1 h2 h3
    cases H with
    | extcall_memcpy_sem_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h8 =>
      refine unchanged_on_readonly _ _ _ _ _ _ ?_ h1 h2 h3
      apply Mem.storebytes_unchanged_on _ _ _ _ _ _ h8
      intro i hi H11
      exact H11 (Mem.perm_cur_max _ _ _ _ (Mem.storebytes_range_perm h8 i hi))
  -- extensions
  · intro ge vargs m1 t vres m2 m1' vargs' H H0 H1
    cases H with
    | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' a b c d e f g h =>
      cases H1 with
      | lessdef_list_cons h1 h2 =>
        cases h2 with
        | lessdef_list_cons h3 h4 =>
          cases h4; cases h1; cases h3
          obtain ⟨bytes2, A, B⟩ := Mem.loadbytes_extends _ _ _ _ _ _ H0 g
          obtain ⟨m2', C, D⟩ := Mem.storebytes_within_extends _ _ _ _ _ _ _ H0 h B
          refine ⟨Vundef, m2', .extcall_memcpy_sem_intro _ _ _ _ _ _ _ a b c d e f A C,
            Val.lessdef_refl _, D, ?_⟩
          apply Mem.storebytes_unchanged_on _ _ _ _ _ _ C
          intro i hi H5
          rw [← list_forall2_length _ _ _ B] at hi
          exact H5 (Mem.perm_cur_max _ _ _ _
            (Mem.perm_implies _ _ _ _ _ _ (Mem.storebytes_range_perm h i hi) (.perm_any_N _)))
  -- injections
  · intro ge1 ge2 vargs m1 t vres m2 f m1' vargs' _ H H0 H1
    cases H with
    | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' a b c d e f' g h =>
      cases H1 with
      | inject_list_cons h1 h2 =>
        cases h2 with
        | inject_list_cons h3 h4 =>
          cases h4
          cases h1 with
          | inject_ptr _ _ b0 _ delta0 hm0 ho0 =>
          cases h3 with
          | inject_ptr _ _ b1 _ delta1 hm1 ho1 =>
          subst ho0; subst ho1
          by_cases hz : sz = 0
          · -- special case sz = 0
            subst hz
            have : bytes = [] := by
              rw [Mem.loadbytes_empty _ _ _ _ (Int.le_refl _)] at g; cases g; rfl
            subst this
            obtain ⟨m2', SB⟩ := Mem.range_perm_storebytes m1' b0
              (Ptrofs.unsigned (Ptrofs.add odst (Ptrofs.repr delta0))) []
              (by intro ofs hofs; simp at hofs; omega)
            refine ⟨f, Vundef, m2', .extcall_memcpy_sem_intro _ _ _ _ _ _ _ a b c
              (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) (Or.inr (by omega))
              (Mem.loadbytes_empty _ _ _ _ (Int.le_refl _)) SB, .val_inject_undef _,
              Mem.storebytes_empty_inject _ _ _ _ _ _ _ _ _ H0 h SB, ?_, ?_, inject_incr_refl _,
              fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2⟩
            · apply Mem.storebytes_unchanged_on _ _ _ _ _ _ h
              intro i _ H5; unfold loc_unmapped at H5; rw [hm0] at H5; cases H5
            · apply Mem.storebytes_unchanged_on _ _ _ _ _ _ SB
              intro i hi; simp at hi; omega
          · -- general case sz > 0
            have LEN := Mem.loadbytes_length _ _ _ _ _ g
            have hsz : sz > 0 := by omega
            have RPSRC : Mem.range_perm m1 bsrc (Ptrofs.unsigned osrc) (Ptrofs.unsigned osrc + sz) Cur permission.Nonempty :=
              Mem.range_perm_implies _ _ _ _ _ _ _ (Mem.loadbytes_range_perm _ _ _ _ _ g) (.perm_any_N _)
            have hlen : ((bytes.length : Nat) : Int) = sz := by rw [LEN]; omega
            have RPDST : Mem.range_perm m1 bdst (Ptrofs.unsigned odst) (Ptrofs.unsigned odst + sz) Cur permission.Nonempty := by
              rw [← hlen]
              exact Mem.range_perm_implies _ _ _ _ _ _ _ (Mem.storebytes_range_perm h) (.perm_any_N _)
            have PSRC : Mem.perm m1 bsrc (Ptrofs.unsigned osrc) Cur permission.Nonempty := RPSRC _ ⟨Int.le_refl _, by omega⟩
            have PDST : Mem.perm m1 bdst (Ptrofs.unsigned odst) Cur permission.Nonempty := RPDST _ ⟨Int.le_refl _, by omega⟩
            have EQ1 := Mem.address_inject _ _ _ _ _ _ _ _ H0 PSRC hm1
            have EQ2 := Mem.address_inject _ _ _ _ _ _ _ _ H0 PDST hm0
            obtain ⟨bytes2, A, B⟩ := Mem.loadbytes_inject _ _ _ _ _ _ _ _ _ H0 g hm1
            obtain ⟨m2', C, D⟩ := Mem.storebytes_mapped_inject _ _ _ _ _ _ _ _ _ _ H0 h hm0 B
            have hal : ∀ x, zdivides al x = true ↔ al ∣ x := fun x => Coqlib.zdivides_iff_dvd al x
            refine ⟨f, Vundef, m2', .extcall_memcpy_sem_intro _ _ _ _ _ _ _ a b c ?_ ?_ ?_
              (by rw [EQ1]; exact A) (by rw [EQ2]; exact C), .val_inject_undef _, D, ?_, ?_,
              inject_incr_refl _, fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2⟩
            · intro hp; rw [EQ1, hal]
              exact Mem.aligned_area_inject _ _ _ _ _ _ _ _ _ H0 a hsz ((hal _).mp c) RPSRC
                ((hal _).mp (d hp)) hm1
            · intro hp; rw [EQ2, hal]
              exact Mem.aligned_area_inject _ _ _ _ _ _ _ _ _ H0 a hsz ((hal _).mp c) RPDST
                ((hal _).mp (e hp)) hm0
            · rw [EQ1, EQ2]
              exact Mem.disjoint_or_equal_inject _ _ _ _ _ _ _ _ _ _ _ _ H0 hm1 hm0
                (Mem.range_perm_max _ _ _ _ _ _ RPSRC) (Mem.range_perm_max _ _ _ _ _ _ RPDST) hsz f'
            · apply Mem.storebytes_unchanged_on _ _ _ _ _ _ h
              intro i _ H5; unfold loc_unmapped at H5; rw [hm0] at H5; cases H5
            · apply Mem.storebytes_unchanged_on _ _ _ _ _ _ C
              intro i hi H5
              rw [← list_forall2_length _ _ _ B] at hi
              apply H5 bdst delta0 hm0
              exact Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _
                (Mem.storebytes_range_perm h _ ⟨by omega, by omega⟩) (.perm_any_N _))
  -- trace length
  · intro ge vargs m t vres m' H; cases H; simp
  -- receptive
  · intro ge vargs m t1 vres1 m1 t2 H H0
    have : t1 = t2 := by cases H; cases H0; rfl
    subst this
    exact ⟨vres1, m1, H⟩
  -- determ
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 H H0
    cases H with
    | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' _ _ _ _ _ _ g h =>
      cases H0 with
      | extcall_memcpy_sem_intro _ _ _ _ _ bytes' m'' _ _ _ _ _ _ g' h' =>
        rw [g] at g'; cases g'
        rw [h] at h'; cases h'
        exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩

/-! ## Semantics of annotations. -/

inductive extcall_annot_sem (text : String) (targs : List typ) (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | extcall_annot_sem_intro (vargs : List val) (m : mem) (args : List eventval) :
      eventval_list_match ge args targs vargs →
      extcall_annot_sem text targs ge vargs m [Event_annot text args] Vundef m

theorem extcall_annot_ok :
    ∀ text targs,
    extcall_properties (extcall_annot_sem text targs)
                       (mksignature (List.map inj_type targs) Xvoid cc_default) := by
  intro text targs
  constructor
  -- well typed
  · intro ge vargs m1 t vres m2 H; cases H; trivial
  -- symbols
  · intro ge1 ge2 vargs m1 t vres m2 H H0
    obtain ⟨A, B, _⟩ := H
    cases H0 with
    | extcall_annot_sem_intro args h =>
      exact .extcall_annot_sem_intro _ _ _ (eventval_list_match_preserved B A _ _ _ h)
  -- valid blocks
  · intro ge vargs m1 t vres m2 b H h; cases H; exact h
  -- perms
  · intro ge vargs m1 t vres m2 b ofs p H _ h; cases H; exact h
  -- readonly
  · intro ge vargs m1 t vres m2 b ofs n bytes H _ h _; cases H; exact h
  -- mem extends
  · intro ge vargs m1 t vres m2 m1' vargs' H H0 H1
    cases H with
    | extcall_annot_sem_intro args h =>
      exact ⟨Vundef, m1', .extcall_annot_sem_intro _ _ _ (eventval_list_match_lessdef _ _ _ h _ H1),
        Val.lessdef_refl _, H0, Mem.unchanged_on_refl _ _⟩
  -- mem injects
  · intro ge1 ge2 vargs m1 t vres m2 f m1' vargs' SI H H0 H1
    cases H with
    | extcall_annot_sem_intro args h =>
      exact ⟨f, Vundef, m1', .extcall_annot_sem_intro _ _ _ (eventval_list_match_inject SI _ _ _ h _ H1),
        .val_inject_undef _, H0, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
        inject_incr_refl _, fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2⟩
  -- trace length
  · intro ge vargs m t vres m' H; cases H; simp
  -- receptive
  · intro ge vargs m t1 vres1 m1 t2 H H0
    have : t1 = t2 := by cases H; cases H0; rfl
    subst this
    exact ⟨vres1, m1, H⟩
  -- determ
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 H H0
    cases H with
    | extcall_annot_sem_intro args h =>
      cases H0 with
      | extcall_annot_sem_intro args0 h' =>
        have : args = args0 := eventval_list_match_determ_2 _ _ _ h _ h'
        subst this
        exact ⟨.match_traces_annot _ _, fun _ => ⟨rfl, rfl⟩⟩

inductive extcall_annot_val_sem (text : String) (targ : typ) (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | extcall_annot_val_sem_intro (varg : val) (m : mem) (arg : eventval) :
      eventval_match ge arg targ varg →
      extcall_annot_val_sem text targ ge [varg] m [Event_annot text [arg]] varg m

theorem extcall_annot_val_ok :
    ∀ text targ,
    extcall_properties (extcall_annot_val_sem text targ)
                       (mksignature [inj_type targ] (inj_type targ) cc_default) := by
  intro text targ
  constructor
  -- well typed
  · intro ge vargs m1 t vres m2 H
    cases H with
    | extcall_annot_val_sem_intro varg m arg h => exact Val.has_inj_type _ _ (eventval_match_type _ _ _ h)
  -- symbols
  · intro ge1 ge2 vargs m1 t vres m2 H H0
    obtain ⟨A, B, _⟩ := H
    cases H0 with
    | extcall_annot_val_sem_intro varg m arg h =>
      exact .extcall_annot_val_sem_intro _ _ _ (eventval_match_preserved B A _ _ _ h)
  -- valid blocks
  · intro ge vargs m1 t vres m2 b H h; cases H; exact h
  -- perms
  · intro ge vargs m1 t vres m2 b ofs p H _ h; cases H; exact h
  -- readonly
  · intro ge vargs m1 t vres m2 b ofs n bytes H _ h _; cases H; exact h
  -- mem extends
  · intro ge vargs m1 t vres m2 m1' vargs' H H0 H1
    cases H with
    | extcall_annot_val_sem_intro varg m arg h =>
      cases H1 with
      | lessdef_list_cons h1 h2 =>
        cases h2
        exact ⟨_, m1', .extcall_annot_val_sem_intro _ _ _ (eventval_match_lessdef _ _ _ _ h h1),
          h1, H0, Mem.unchanged_on_refl _ _⟩
  -- mem inject
  · intro ge1 ge2 vargs m1 t vres m2 f m1' vargs' SI H H0 H1
    cases H with
    | extcall_annot_val_sem_intro varg m arg h =>
      cases H1 with
      | inject_list_cons h1 h2 =>
        cases h2
        exact ⟨f, _, m1', .extcall_annot_val_sem_intro _ _ _ (eventval_match_inject SI _ _ _ _ h h1),
          h1, H0, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
          inject_incr_refl _, fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2⟩
  -- trace length
  · intro ge vargs m t vres m' H; cases H; simp
  -- receptive
  · intro ge vargs m t1 vres1 m1 t2 H H0
    have : t1 = t2 := by cases H; cases H0; rfl
    subst this
    exact ⟨vres1, m1, H⟩
  -- determ
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 H H0
    cases H with
    | extcall_annot_val_sem_intro varg m arg h =>
      cases H0 with
      | extcall_annot_val_sem_intro _ _ arg0 h' =>
        have : arg = arg0 := eventval_match_determ_2 _ _ _ _ h h'
        subst this
        exact ⟨.match_traces_annot _ _, fun _ => ⟨rfl, rfl⟩⟩

inductive extcall_debug_sem (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | extcall_debug_sem_intro (vargs : List val) (m : mem) :
      extcall_debug_sem ge vargs m E0 Vundef m

theorem extcall_debug_ok :
    ∀ targs,
    extcall_properties extcall_debug_sem
                       (mksignature (List.map inj_type targs) Xvoid cc_default) := by
  intro targs
  constructor
  -- well typed
  · intro ge vargs m1 t vres m2 H; cases H; trivial
  -- symbols
  · intro ge1 ge2 vargs m1 t vres m2 _ H0; cases H0; exact .extcall_debug_sem_intro _ _
  -- valid blocks
  · intro ge vargs m1 t vres m2 b H h; cases H; exact h
  -- perms
  · intro ge vargs m1 t vres m2 b ofs p H _ h; cases H; exact h
  -- readonly
  · intro ge vargs m1 t vres m2 b ofs n bytes H _ h _; cases H; exact h
  -- mem extends
  · intro ge vargs m1 t vres m2 m1' vargs' H H0 _
    cases H
    exact ⟨Vundef, m1', .extcall_debug_sem_intro _ _, Val.lessdef_refl _, H0, Mem.unchanged_on_refl _ _⟩
  -- mem injects
  · intro ge1 ge2 vargs m1 t vres m2 f m1' vargs' _ H H0 _
    cases H
    exact ⟨f, Vundef, m1', .extcall_debug_sem_intro _ _, .val_inject_undef _, H0,
      Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
      inject_incr_refl _, fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2⟩
  -- trace length
  · intro ge vargs m t vres m' H; cases H; simp
  -- receptive
  · intro ge vargs m t1 vres1 m1 t2 H H0
    cases H; cases H0
    exact ⟨Vundef, _, .extcall_debug_sem_intro _ _⟩
  -- determ
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 H H0
    cases H; cases H0
    exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩

/-! ## Semantics of known built-in functions. -/

/-! Some built-in functions and runtime support functions have known semantics
  as defined in the `Builtin` modules.
  These built-in functions have no observable effects and do not access memory. -/

inductive known_builtin_sem (bf : builtin_function) (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | known_builtin_sem_intro (vargs : List val) (vres : val) (m : mem) :
      builtin_function_sem bf vargs = some vres →
      known_builtin_sem bf ge vargs m E0 vres m

theorem known_builtin_sem_inject : ∀ bf ge vargs m1 t vres m2 f ge' vargs' m',
    known_builtin_sem bf ge vargs m1 t vres m2 →
    Val.inject_list f vargs vargs' →
    ∃ vres', known_builtin_sem bf ge' vargs' m' t vres' m' ∧ Val.inject f vres vres' := by
  intro bf ge vargs m1 t vres m2 f ge' vargs' m' H H0
  cases H with
  | known_builtin_sem_intro _ _ h =>
    obtain ⟨vres', A, B⟩ := builtin_function_sem_inject _ _ _ _ _ h H0
    exact ⟨vres', .known_builtin_sem_intro _ _ _ A, B⟩

theorem known_builtin_sem_lessdef : ∀ bf ge vargs m1 t vres m2 ge' vargs' m',
    known_builtin_sem bf ge vargs m1 t vres m2 →
    Val.lessdef_list vargs vargs' →
    ∃ vres', known_builtin_sem bf ge' vargs' m' t vres' m' ∧ Val.lessdef vres vres' := by
  intro bf ge vargs m1 t vres m2 ge' vargs' m' H H0
  cases H with
  | known_builtin_sem_intro _ _ h =>
    obtain ⟨vres', A, B⟩ := builtin_function_sem_lessdef _ _ _ _ h H0
    exact ⟨vres', .known_builtin_sem_intro _ _ _ A, B⟩

theorem known_builtin_ok : ∀ bf,
    extcall_properties (known_builtin_sem bf) (builtin_function_sig bf) := by
  intro bf
  constructor
  -- well typed
  · intro ge vargs m1 t vres m2 H
    cases H with
    | known_builtin_sem_intro _ _ h =>
      have := (builtin_function_sem bf).bs_well_typed vargs
      unfold val_opt_has_rettype at this
      rw [h] at this
      exact this
  -- symbols
  · intro ge1 ge2 vargs m1 t vres m2 _ H0
    cases H0 with
    | known_builtin_sem_intro _ _ h => exact .known_builtin_sem_intro _ _ _ h
  -- valid blocks
  · intro ge vargs m1 t vres m2 b H h; cases H; exact h
  -- perms
  · intro ge vargs m1 t vres m2 b ofs p H _ h; cases H; exact h
  -- readonly
  · intro ge vargs m1 t vres m2 b ofs n bytes H _ h _; cases H; exact h
  -- mem extends
  · intro ge vargs m1 t vres m2 m1' vargs' H H0 H1
    have : m2 = m1 := by cases H; rfl
    subst this
    obtain ⟨vres', A, B⟩ := known_builtin_sem_lessdef _ _ _ _ _ _ _ ge _ m1' H H1
    exact ⟨vres', m1', A, B, H0, Mem.unchanged_on_refl _ _⟩
  -- mem inject
  · intro ge1 ge2 vargs m1 t vres m2 f m1' vargs' _ H H0 H1
    have : m2 = m1 := by cases H; rfl
    subst this
    obtain ⟨vres', A, B⟩ := known_builtin_sem_inject _ _ _ _ _ _ _ _ ge2 _ m1' H H1
    exact ⟨f, vres', m1', A, B, H0, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
      inject_incr_refl _, fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2⟩
  -- trace length
  · intro ge vargs m t vres m' H; cases H; simp
  -- receptive
  · intro ge vargs m t1 vres1 m1 t2 H H0
    cases H with
    | known_builtin_sem_intro _ _ h =>
      cases H0
      exact ⟨vres1, _, .known_builtin_sem_intro _ _ _ h⟩
  -- determ
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 H H0
    cases H with
    | known_builtin_sem_intro _ _ h =>
      cases H0 with
      | known_builtin_sem_intro _ _ h' =>
        rw [h] at h'; cases h'
        exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩

/-! ## Semantics of external functions. -/

/-! For functions defined outside the program (`EF_external`),
  we do not define their semantics, but only assume that it satisfies
  `extcall_properties`.
  We do the same for built-in functions and runtime support functions that
  are not described in `Builtins`. -/

/-- Lean: Rocq's `Parameter`s `external_functions_sem` and `inline_assembly_sem` are the fields
of the Lean-only structure `ExtSpec` (CONVENTIONS §4), declared at `CompCert.ExtSpec` (the name
the port's theorems quantify over); the language semantics take it as an argument. -/
structure _root_.CompCert.ExtSpec where
  external_functions_sem : String → signature → extcall_sem
  inline_assembly_sem : String → signature → extcall_sem

section EXTERNAL_CALL

-- Lean: the external specification (Rocq's `Parameter`s).
variable (S : ExtSpec)

-- Lean: Rocq's `Axiom`, a section hypothesis (CONVENTIONS §4). `compileCorrect` assumes instead
-- the port's `ExtSpec.Properties`/`SingleEvents`/`ReceptiveDeterminate` (compat memory relations);
-- these hypotheses give `ExtSpec.Properties`:
-- `EventsPropertiesBridge.properties_of_extcall_properties` (lean/support/EventsPropertiesBridge).
variable (external_functions_properties :
  ∀ id sg, extcall_properties (S.external_functions_sem id sg) sg)

/-! We treat inline assembly similarly. -/

-- Lean: `inline_assembly_sem` is the second field of `ExtSpec` (above).

-- Lean: Rocq's `Axiom`, a section hypothesis (CONVENTIONS §4).
variable (inline_assembly_properties :
  ∀ id sg, extcall_properties (S.inline_assembly_sem id sg) sg)

/-! ## Combined semantics of external calls -/

def builtin_or_external_sem (name : String) (sg : signature) : extcall_sem :=
  match lookup_builtin_function name sg with
  | some bf => known_builtin_sem bf
  | none => S.external_functions_sem name sg

include external_functions_properties in
theorem builtin_or_external_sem_ok : ∀ name sg,
    extcall_properties (builtin_or_external_sem S name sg) sg := by
  intro name sg
  unfold builtin_or_external_sem
  cases L : lookup_builtin_function name sg with
  | some bf =>
    have EQ := lookup_builtin_function_sig _ _ _ L
    subst EQ
    exact known_builtin_ok bf
  | none => exact external_functions_properties name sg

/-- Combining the semantics given above for the various kinds of external calls,
  we define the predicate `external_call` that relates:
- the external function being invoked
- the values of the arguments passed to this function
- the memory state before the call
- the result value of the call
- the memory state after the call
- the trace generated by the call (can be empty).

This predicate is used in the semantics of all CompCert languages. -/

def external_call (ef : external_function) : extcall_sem :=
  match ef with
  | EF_external name sg  => S.external_functions_sem name sg
  | EF_builtin name sg   => builtin_or_external_sem S name sg
  | EF_runtime name sg   => builtin_or_external_sem S name sg
  | EF_vload chunk       => volatile_load_sem chunk
  | EF_vstore chunk      => volatile_store_sem chunk
  | EF_malloc            => extcall_malloc_sem
  | EF_free              => extcall_free_sem
  | EF_memcpy sz al      => extcall_memcpy_sem sz al
  | EF_annot _kind txt targs   => extcall_annot_sem txt targs
  | EF_annot_val _kind txt targ => extcall_annot_val_sem txt targ
  | EF_inline_asm txt sg _clb => S.inline_assembly_sem txt sg
  | EF_debug _kind _txt _targs => extcall_debug_sem

include external_functions_properties inline_assembly_properties in
theorem external_call_spec :
    ∀ ef,
    extcall_properties (external_call S ef) (ef_sig ef) := by
  intro ef
  cases ef with
  | EF_external name sg => exact external_functions_properties name sg
  | EF_builtin name sg => exact builtin_or_external_sem_ok S external_functions_properties name sg
  | EF_runtime name sg => exact builtin_or_external_sem_ok S external_functions_properties name sg
  | EF_vload chunk => exact volatile_load_ok chunk
  | EF_vstore chunk => exact volatile_store_ok chunk
  | EF_malloc => exact extcall_malloc_ok
  | EF_free => exact extcall_free_ok
  | EF_memcpy sz al => exact extcall_memcpy_ok sz al
  | EF_annot kind txt targs => exact extcall_annot_ok txt targs
  | EF_annot_val kind txt targ => exact extcall_annot_val_ok txt targ
  | EF_inline_asm txt sg clb => exact inline_assembly_properties txt sg
  | EF_debug kind txt targs => exact extcall_debug_ok targs

include external_functions_properties inline_assembly_properties in
theorem external_call_well_typed_gen (ef : external_function) :
    ∀ ge vargs m1 t vres m2,
    external_call S ef ge vargs m1 t vres m2 →
    Val.has_rettype vres (ef_sig ef).sig_res :=
  (external_call_spec S external_functions_properties inline_assembly_properties ef).ec_well_typed

include external_functions_properties inline_assembly_properties in
theorem external_call_symbols_preserved (ef : external_function) :
    ∀ ge1 ge2 vargs m1 t vres m2,
    Senv.equiv ge1 ge2 →
    external_call S ef ge1 vargs m1 t vres m2 →
    external_call S ef ge2 vargs m1 t vres m2 :=
  (external_call_spec S external_functions_properties inline_assembly_properties ef).ec_symbols_preserved

include external_functions_properties inline_assembly_properties in
theorem external_call_valid_block (ef : external_function) :
    ∀ ge vargs m1 t vres m2 b,
    external_call S ef ge vargs m1 t vres m2 →
    Mem.valid_block m1 b → Mem.valid_block m2 b :=
  (external_call_spec S external_functions_properties inline_assembly_properties ef).ec_valid_block

include external_functions_properties inline_assembly_properties in
theorem external_call_max_perm (ef : external_function) :
    ∀ ge vargs m1 t vres m2 b ofs p,
    external_call S ef ge vargs m1 t vres m2 →
    Mem.valid_block m1 b → Mem.perm m2 b ofs perm_kind.Max p → Mem.perm m1 b ofs perm_kind.Max p :=
  (external_call_spec S external_functions_properties inline_assembly_properties ef).ec_max_perm

include external_functions_properties inline_assembly_properties in
theorem external_call_readonly (ef : external_function) :
    ∀ ge vargs m1 t vres m2 b ofs n bytes,
    external_call S ef ge vargs m1 t vres m2 →
    Mem.valid_block m1 b →
    Mem.loadbytes m2 b ofs n = some bytes →
    (∀ i, ofs ≤ i ∧ i < ofs + n → ¬ Mem.perm m1 b i perm_kind.Max Writable) →
    Mem.loadbytes m1 b ofs n = some bytes :=
  (external_call_spec S external_functions_properties inline_assembly_properties ef).ec_readonly

include external_functions_properties inline_assembly_properties in
theorem external_call_mem_extends (ef : external_function) :
    ∀ ge vargs m1 t vres m2 m1' vargs',
    external_call S ef ge vargs m1 t vres m2 →
    Mem.«extends» m1 m1' →
    Val.lessdef_list vargs vargs' →
    ∃ vres', ∃ m2',
       external_call S ef ge vargs' m1' t vres' m2'
    ∧ Val.lessdef vres vres'
    ∧ Mem.«extends» m2 m2'
    ∧ Mem.unchanged_on (loc_out_of_bounds m1) m1' m2' :=
  (external_call_spec S external_functions_properties inline_assembly_properties ef).ec_mem_extends

include external_functions_properties inline_assembly_properties in
theorem external_call_mem_inject_gen (ef : external_function) :
    ∀ ge1 ge2 vargs m1 t vres m2 f m1' vargs',
    symbols_inject f ge1 ge2 →
    external_call S ef ge1 vargs m1 t vres m2 →
    Mem.inject f m1 m1' →
    Val.inject_list f vargs vargs' →
    ∃ f', ∃ vres', ∃ m2',
       external_call S ef ge2 vargs' m1' t vres' m2'
    ∧ Val.inject f' vres vres'
    ∧ Mem.inject f' m2 m2'
    ∧ Mem.unchanged_on (loc_unmapped f) m1 m2
    ∧ Mem.unchanged_on (loc_out_of_reach f m1) m1' m2'
    ∧ inject_incr f f'
    ∧ inject_separated f f' m1 m1' :=
  (external_call_spec S external_functions_properties inline_assembly_properties ef).ec_mem_inject

include external_functions_properties inline_assembly_properties in
theorem external_call_trace_length (ef : external_function) :
    ∀ ge vargs m t vres m',
    external_call S ef ge vargs m t vres m' → List.length t ≤ 1 :=
  (external_call_spec S external_functions_properties inline_assembly_properties ef).ec_trace_length

include external_functions_properties inline_assembly_properties in
theorem external_call_receptive (ef : external_function) :
    ∀ ge vargs m t1 vres1 m1 t2,
    external_call S ef ge vargs m t1 vres1 m1 → match_traces ge t1 t2 →
    ∃ vres2, ∃ m2, external_call S ef ge vargs m t2 vres2 m2 :=
  (external_call_spec S external_functions_properties inline_assembly_properties ef).ec_receptive

include external_functions_properties inline_assembly_properties in
theorem external_call_determ (ef : external_function) :
    ∀ ge vargs m t1 vres1 m1 t2 vres2 m2,
    external_call S ef ge vargs m t1 vres1 m1 → external_call S ef ge vargs m t2 vres2 m2 →
    match_traces ge t1 t2 ∧ (t1 = t2 → vres1 = vres2 ∧ m1 = m2) :=
  (external_call_spec S external_functions_properties inline_assembly_properties ef).ec_determ

/-! Corollary of `external_call_well_typed_gen`. -/

include external_functions_properties inline_assembly_properties in
theorem external_call_well_typed :
    ∀ ef ge vargs m1 t vres m2,
    external_call S ef ge vargs m1 t vres m2 →
    Val.has_type vres (proj_sig_res (ef_sig ef)) := by
  intro ef ge vargs m1 t vres m2 H
  exact Val.has_proj_xtype _ _ (external_call_well_typed_gen S external_functions_properties inline_assembly_properties ef _ _ _ _ _ _ H)

/-! Corollary of `external_call_valid_block`. -/

include external_functions_properties inline_assembly_properties in
theorem external_call_nextblock :
    ∀ ef ge vargs m1 t vres m2,
    external_call S ef ge vargs m1 t vres m2 →
    Ple (Mem.nextblock m1) (Mem.nextblock m2) := by
  intro ef ge vargs m1 t vres m2 H
  by_cases h : Plt (Mem.nextblock m2) (Mem.nextblock m1)
  · have := external_call_valid_block S external_functions_properties inline_assembly_properties ef _ _ _ _ _ _ _ H h
    exact absurd this (Plt_strict _)
  · simp only [Plt, Ple, positive] at h ⊢; omega

/-! Special case of `external_call_mem_inject_gen` (for backward compatibility) -/

def meminj_preserves_globals {F V : Type} (ge : Genv.t F V) (f : block → Option (block × Int)) : Prop :=
     (∀ id b, Genv.find_symbol ge id = some b → f b = some (b, 0))
  ∧ (∀ b gv, Genv.find_var_info ge b = some gv → f b = some (b, 0))
  ∧ (∀ b1 b2 delta gv, Genv.find_var_info ge b2 = some gv → f b1 = some (b2, delta) → b2 = b1)

include external_functions_properties inline_assembly_properties in
theorem external_call_mem_inject :
    ∀ ef F V (ge : Genv.t F V) vargs m1 t vres m2 f m1' vargs',
    meminj_preserves_globals ge f →
    external_call S ef ge vargs m1 t vres m2 →
    Mem.inject f m1 m1' →
    Val.inject_list f vargs vargs' →
    ∃ f', ∃ vres', ∃ m2',
       external_call S ef ge vargs' m1' t vres' m2'
      ∧ Val.inject f' vres vres'
      ∧ Mem.inject f' m2 m2'
      ∧ Mem.unchanged_on (loc_unmapped f) m1 m2
      ∧ Mem.unchanged_on (loc_out_of_reach f m1) m1' m2'
      ∧ inject_incr f f'
      ∧ inject_separated f f' m1 m1' := by
  intro ef F V ge vargs m1 t vres m2 f m1' vargs' H H0 H1 H2
  obtain ⟨A, B, C⟩ := H
  refine external_call_mem_inject_gen S external_functions_properties inline_assembly_properties ef ge ge _ _ _ _ _ _ _ _ ?_ H0 H1 H2
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · intro id b1 b2 delta H H3
    have EQ := A _ _ H3
    rw [EQ] at H; cases H
    exact ⟨rfl, H3⟩
  · intro id b1 _ H3
    exact ⟨b1, A _ _ H3, H3⟩
  · intro b1 b2 delta H
    show Genv.block_is_volatile ge b2 = Genv.block_is_volatile ge b1
    unfold Genv.block_is_volatile
    cases V1 : Genv.find_var_info ge b1 with
    | some gv1 =>
      have EQ := B _ _ V1
      rw [EQ] at H; cases H
      rw [V1]
    | none =>
      cases V2 : Genv.find_var_info ge b2 with
      | none => rfl
      | some gv2 =>
        have EQ := C _ _ _ _ V2 H
        subst EQ
        rw [V1] at V2; cases V2

/-! Corollaries of `external_call_determ`. -/

include external_functions_properties inline_assembly_properties in
theorem external_call_match_traces :
    ∀ ef ge vargs m t1 vres1 m1 t2 vres2 m2,
    external_call S ef ge vargs m t1 vres1 m1 →
    external_call S ef ge vargs m t2 vres2 m2 →
    match_traces ge t1 t2 := by
  intro ef ge vargs m t1 vres1 m1 t2 vres2 m2 H H0
  exact (external_call_determ S external_functions_properties inline_assembly_properties ef _ _ _ _ _ _ _ _ _ H H0).1

include external_functions_properties inline_assembly_properties in
theorem external_call_deterministic :
    ∀ ef ge vargs m t vres1 m1 vres2 m2,
    external_call S ef ge vargs m t vres1 m1 →
    external_call S ef ge vargs m t vres2 m2 →
    vres1 = vres2 ∧ m1 = m2 := by
  intro ef ge vargs m t vres1 m1 vres2 m2 H H0
  exact (external_call_determ S external_functions_properties inline_assembly_properties ef _ _ _ _ _ _ _ _ _ H H0).2 rfl

end EXTERNAL_CALL

/-! # Evaluation of builtin arguments -/

section EVAL_BUILTIN_ARG

variable {A : Type}

variable (ge : Senv.t)

variable (e : A → val)

variable (sp : val)

variable (m : mem)

inductive eval_builtin_arg {A : Type} (ge : Senv.t) (e : A → val) (sp : val) (m : mem) :
    builtin_arg A → val → Prop where
  | eval_BA (x : A) :
      eval_builtin_arg ge e sp m (BA x) (e x)
  | eval_BA_int (n : int) :
      eval_builtin_arg ge e sp m (BA_int n) (Vint n)
  | eval_BA_long (n : int64) :
      eval_builtin_arg ge e sp m (BA_long n) (Vlong n)
  | eval_BA_float (n : float) :
      eval_builtin_arg ge e sp m (BA_float n) (Vfloat n)
  | eval_BA_single (n : float32) :
      eval_builtin_arg ge e sp m (BA_single n) (Vsingle n)
  | eval_BA_loadstack (chunk : memory_chunk) (ofs : ptrofs) (v : val) :
      Mem.loadv chunk m (Val.offset_ptr sp ofs) = some v →
      eval_builtin_arg ge e sp m (BA_loadstack chunk ofs) v
  | eval_BA_addrstack (ofs : ptrofs) :
      eval_builtin_arg ge e sp m (BA_addrstack ofs) (Val.offset_ptr sp ofs)
  | eval_BA_loadglobal (chunk : memory_chunk) (id : ident) (ofs : ptrofs) (v : val) :
      Mem.loadv chunk m (Senv.symbol_address ge id ofs) = some v →
      eval_builtin_arg ge e sp m (BA_loadglobal chunk id ofs) v
  | eval_BA_addrglobal (id : ident) (ofs : ptrofs) :
      eval_builtin_arg ge e sp m (BA_addrglobal id ofs) (Senv.symbol_address ge id ofs)
  | eval_BA_splitlong (hi lo : builtin_arg A) (vhi vlo : val) :
      eval_builtin_arg ge e sp m hi vhi → eval_builtin_arg ge e sp m lo vlo →
      eval_builtin_arg ge e sp m (BA_splitlong hi lo) (Val.longofwords vhi vlo)
  | eval_BA_addptr (a1 a2 : builtin_arg A) (v1 v2 : val) :
      eval_builtin_arg ge e sp m a1 v1 → eval_builtin_arg ge e sp m a2 v2 →
      eval_builtin_arg ge e sp m (BA_addptr a1 a2)
                       (if Archi.ptr64 then Val.addl v1 v2 else Val.add v1 v2)

def eval_builtin_args (al : List (builtin_arg A)) (vl : List val) : Prop :=
  list_forall2 (eval_builtin_arg ge e sp m) al vl

variable {ge e sp m}

theorem eval_builtin_arg_determ :
    ∀ a v, eval_builtin_arg ge e sp m a v → ∀ v', eval_builtin_arg ge e sp m a v' → v' = v := by
  intro a v H
  induction H with
  | eval_BA_splitlong _ _ _ _ _ _ ih1 ih2 =>
    intro v' H'; cases H' with
    | eval_BA_splitlong _ _ _ _ h1 h2 => rw [ih1 _ h1, ih2 _ h2]
  | eval_BA_addptr _ _ _ _ _ _ ih1 ih2 =>
    intro v' H'; cases H' with
    | eval_BA_addptr _ _ _ _ h1 h2 => rw [ih1 _ h1, ih2 _ h2]
  | eval_BA_loadstack _ _ _ h =>
    intro v' H'; cases H' with
    | eval_BA_loadstack _ _ _ h' => rw [h] at h'; cases h'; rfl
  | eval_BA_loadglobal _ _ _ _ h =>
    intro v' H'; cases H' with
    | eval_BA_loadglobal _ _ _ _ h' => rw [h] at h'; cases h'; rfl
  | _ => intro v' H'; cases H'; rfl

theorem eval_builtin_args_determ :
    ∀ al vl, eval_builtin_args ge e sp m al vl →
    ∀ vl', eval_builtin_args ge e sp m al vl' → vl' = vl := by
  intro al vl H
  induction H with
  | list_forall2_nil => intro vl' H'; cases H'; rfl
  | list_forall2_cons _ _ _ _ h _ ih =>
    intro vl' H'; cases H' with
    | list_forall2_cons _ _ _ _ h' t' => rw [eval_builtin_arg_determ _ _ h _ h', ih _ t']

end EVAL_BUILTIN_ARG

-- Rocq: Global Hint Constructors eval_builtin_arg: barg.

def builtin_arg_depends_on_memory {A : Type} (ba : builtin_arg A) : Bool :=
  match ba with
  | BA_loadstack _ _ | BA_loadglobal _ _ _ => true
  | BA_splitlong a1 a2 | BA_addptr a1 a2 =>
      builtin_arg_depends_on_memory a1 || builtin_arg_depends_on_memory a2
  | _ => false

theorem builtin_arg_depends_on_memory_correct :
    ∀ (A : Type) m' ge e sp m (ba : builtin_arg A) v,
    eval_builtin_arg ge e sp m ba v →
    builtin_arg_depends_on_memory ba = false →
    eval_builtin_arg ge e sp m' ba v := by
  intro A m' ge e sp m ba v H
  induction H with
  | eval_BA_loadstack => intro h; simp [builtin_arg_depends_on_memory] at h
  | eval_BA_loadglobal => intro h; simp [builtin_arg_depends_on_memory] at h
  | eval_BA_splitlong _ _ _ _ _ _ ih1 ih2 =>
    intro h; simp only [builtin_arg_depends_on_memory, Bool.or_eq_false_iff] at h
    exact .eval_BA_splitlong _ _ _ _ (ih1 h.1) (ih2 h.2)
  | eval_BA_addptr _ _ _ _ _ _ ih1 ih2 =>
    intro h; simp only [builtin_arg_depends_on_memory, Bool.or_eq_false_iff] at h
    exact .eval_BA_addptr _ _ _ _ (ih1 h.1) (ih2 h.2)
  | _ => intro _; constructor

def builtin_args_depends_on_memory {A : Type} (bal : List (builtin_arg A)) : Bool :=
  List.any bal builtin_arg_depends_on_memory

theorem builtin_args_depends_on_memory_correct :
    ∀ (A : Type) m' ge e sp m (bal : List (builtin_arg A)) vl,
    eval_builtin_args ge e sp m bal vl →
    builtin_args_depends_on_memory bal = false →
    eval_builtin_args ge e sp m' bal vl := by
  intro A m' ge e sp m bal vl H
  induction H with
  | list_forall2_nil => intro _; exact .list_forall2_nil
  | list_forall2_cons _ _ _ _ h _ ih =>
    intro h'
    simp only [builtin_args_depends_on_memory, List.any_cons, Bool.or_eq_false_iff] at h'
    exact .list_forall2_cons _ _ _ _ (builtin_arg_depends_on_memory_correct _ _ _ _ _ _ _ _ h h'.1) (ih h'.2)

/-! Invariance by change of global environment. -/

section EVAL_BUILTIN_ARG_PRESERVED

variable {A F1 V1 F2 V2 : Type}

variable {ge1 : Genv.t F1 V1}

variable {ge2 : Genv.t F2 V2}

variable {e : A → val}

variable {sp : val}

variable {m : mem}

variable (symbols_preserved :
  ∀ id, Genv.find_symbol ge2 id = Genv.find_symbol ge1 id)

include symbols_preserved in
theorem eval_builtin_arg_preserved :
    ∀ a v, eval_builtin_arg ge1 e sp m a v → eval_builtin_arg ge2 e sp m a v := by
  have hsa : ∀ id ofs, Senv.symbol_address ge2 id ofs = Senv.symbol_address ge1 id ofs := by
    intro id ofs
    show Genv.symbol_address ge2 id ofs = Genv.symbol_address ge1 id ofs
    unfold Genv.symbol_address; rw [symbols_preserved]
  intro a v H
  induction H with
  | eval_BA_loadglobal _ _ _ _ h => exact .eval_BA_loadglobal _ _ _ _ (by rw [hsa]; exact h)
  | eval_BA_addrglobal id ofs => rw [← hsa]; exact .eval_BA_addrglobal _ _
  | eval_BA_splitlong _ _ _ _ _ _ ih1 ih2 => exact .eval_BA_splitlong _ _ _ _ ih1 ih2
  | eval_BA_addptr _ _ _ _ _ _ ih1 ih2 => exact .eval_BA_addptr _ _ _ _ ih1 ih2
  | eval_BA_loadstack _ _ _ h => exact .eval_BA_loadstack _ _ _ h
  | _ => constructor

include symbols_preserved in
theorem eval_builtin_args_preserved :
    ∀ al vl, eval_builtin_args ge1 e sp m al vl → eval_builtin_args ge2 e sp m al vl := by
  intro al vl H
  induction H with
  | list_forall2_nil => exact .list_forall2_nil
  | list_forall2_cons _ _ _ _ h _ ih =>
    exact .list_forall2_cons _ _ _ _ (eval_builtin_arg_preserved symbols_preserved _ _ h) ih

end EVAL_BUILTIN_ARG_PRESERVED

/-! Compatibility with the "is less defined than" relation. -/

section EVAL_BUILTIN_ARG_LESSDEF

variable {A : Type}

variable {ge : Senv.t}

variable {e1 e2 : A → val}

variable {sp : val}

variable {m1 m2 : mem}

variable (env_lessdef : ∀ x, Val.lessdef (e1 x) (e2 x))

variable (mem_extends : Mem.«extends» m1 m2)

include env_lessdef mem_extends in
theorem eval_builtin_arg_lessdef :
    ∀ a v1, eval_builtin_arg ge e1 sp m1 a v1 →
    ∃ v2, eval_builtin_arg ge e2 sp m2 a v2 ∧ Val.lessdef v1 v2 := by
  intro a v1 H
  induction H with
  | eval_BA x => exact ⟨_, .eval_BA x, env_lessdef x⟩
  | eval_BA_int n => exact ⟨_, .eval_BA_int n, Val.lessdef_refl _⟩
  | eval_BA_long n => exact ⟨_, .eval_BA_long n, Val.lessdef_refl _⟩
  | eval_BA_float n => exact ⟨_, .eval_BA_float n, Val.lessdef_refl _⟩
  | eval_BA_single n => exact ⟨_, .eval_BA_single n, Val.lessdef_refl _⟩
  | eval_BA_loadstack chunk ofs v h =>
    obtain ⟨v', A, B⟩ := Mem.loadv_extends _ _ _ _ _ _ mem_extends h
      ((Val.lessdef_refl _))
    exact ⟨v', .eval_BA_loadstack _ _ _ A, B⟩
  | eval_BA_addrstack ofs => exact ⟨_, .eval_BA_addrstack ofs, Val.lessdef_refl _⟩
  | eval_BA_loadglobal chunk id ofs v h =>
    obtain ⟨v', A, B⟩ := Mem.loadv_extends _ _ _ _ _ _ mem_extends h
      ((Val.lessdef_refl _))
    exact ⟨v', .eval_BA_loadglobal _ _ _ _ A, B⟩
  | eval_BA_addrglobal id ofs => exact ⟨_, .eval_BA_addrglobal id ofs, Val.lessdef_refl _⟩
  | eval_BA_splitlong _ _ _ _ _ _ ih1 ih2 =>
    obtain ⟨v1', A1, B1⟩ := ih1
    obtain ⟨v2', A2, B2⟩ := ih2
    exact ⟨_, .eval_BA_splitlong _ _ _ _ A1 A2, Val.longofwords_lessdef _ _ _ _ B1 B2⟩
  | eval_BA_addptr _ _ _ _ _ _ ih1 ih2 =>
    obtain ⟨v1', A1, B1⟩ := ih1
    obtain ⟨v2', A2, B2⟩ := ih2
    refine ⟨_, .eval_BA_addptr _ _ _ _ A1 A2, ?_⟩
    simp only [Archi.ptr64, if_true]
    exact Val.addl_lessdef _ _ _ _ B1 B2

include env_lessdef mem_extends in
theorem eval_builtin_args_lessdef :
    ∀ al vl1, eval_builtin_args ge e1 sp m1 al vl1 →
    ∃ vl2, eval_builtin_args ge e2 sp m2 al vl2 ∧ Val.lessdef_list vl1 vl2 := by
  intro al vl1 H
  induction H with
  | list_forall2_nil => exact ⟨[], .list_forall2_nil, .lessdef_list_nil⟩
  | list_forall2_cons _ _ _ _ h _ ih =>
    obtain ⟨v2, A, B⟩ := eval_builtin_arg_lessdef env_lessdef mem_extends _ _ h
    obtain ⟨vl2, C, D⟩ := ih
    exact ⟨v2 :: vl2, .list_forall2_cons _ _ _ _ A C, .lessdef_list_cons B D⟩

end EVAL_BUILTIN_ARG_LESSDEF

end CompCert.Events

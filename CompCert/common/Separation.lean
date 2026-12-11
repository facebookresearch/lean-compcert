/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris                                  -/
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
import CompCert.lib.Decidableplus
import CompCert.common.AST
import CompCert.lib.Integers
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.common.Events
import CompCert.common.Globalenvs

-- Lean port of CompCert 3.17 common/Separation.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Separation

/-! Assertions on memory states, in the style of separation logic -/

/-! This library defines a number of useful logical assertions about
  CompCert memory states, such as "block `b` at offset `ofs` contains
  value `v`".  Assertions can be grouped using a separating conjunction
  operator in the style of separation logic.

  Currently, this library is used only in module `Stackingproof`
  to reason about the shapes of stack frames generated during the
  `Stacking` pass.

  This is not a full-fledged separation logic because there is no
  program logic (Hoare triples) to speak of.  Also, there is no general
  frame rule; instead, a weak form of the frame rule is provided
  by the lemmas that help us reason about the logical assertions. -/

-- Rocq: From Coq Require Import Setoid Program.Basics.

-- Rocq: Require Import Coqlib Decidableplus.
-- Rocq: Require Import AST Integers Values Memory Events Globalenvs.
open CompCert.Coqlib CompCert.AST CompCert.Integers CompCert.Values CompCert.Events
  CompCert.Globalenvs
open CompCert.Memdata CompCert.Memtype
open CompCert.Mem (mem)

/-! # Assertions about memory -/

/-- An assertion is composed of:
- a predicate over memory states (of type `mem -> Prop`)
- a set of (block, offset) memory locations that represents the memory footprint of the assertion
- a proof that the predicate is invariant by changes of memory outside of the footprint
- a proof that the footprint contains only valid memory blocks.

This presentation (where the footprint is part of the assertion) makes
it possible to define separating conjunction without explicitly
defining a separation algebra over CompCert memory states (i.e. the
notion of splitting a memory state into two disjoint halves). -/

structure massert : Type where
  m_pred : mem → Prop
  m_footprint : block → Int → Prop
  m_invar : ∀ m m', m_pred m → Mem.unchanged_on m_footprint m m' → m_pred m'
  m_valid : ∀ m b ofs, m_pred m → m_footprint b ofs → Mem.valid_block m b

export massert (m_pred m_footprint m_invar m_valid)

-- Rocq: Declare Scope sep_scope.

-- Lean: Rocq's level 74 (below `**`, level 60) is Lean precedence 50 (above `**`, 60).
scoped notation:50 m:51 " |= " p:51 => m_pred p m

/-- Implication and logical equivalence between memory predicates -/

def massert_imp (P Q : massert) : Prop :=
  (∀ m, m_pred P m → m_pred Q m) ∧ (∀ b ofs, m_footprint Q b ofs → m_footprint P b ofs)

def massert_eqv (P Q : massert) : Prop :=
  massert_imp P Q ∧ massert_imp Q P

theorem massert_imp_refl : ∀ p, massert_imp p p := by
  intro p; exact ⟨fun _ h => h, fun _ _ h => h⟩

theorem massert_imp_trans : ∀ p q r, massert_imp p q → massert_imp q r → massert_imp p r := by
  intro p q r h1 h2
  exact ⟨fun m h => h2.1 m (h1.1 m h), fun b ofs h => h1.2 b ofs (h2.2 b ofs h)⟩

theorem massert_eqv_refl : ∀ p, massert_eqv p p := by
  intro p; exact ⟨massert_imp_refl p, massert_imp_refl p⟩

theorem massert_eqv_sym : ∀ p q, massert_eqv p q → massert_eqv q p := by
  intro p q h; exact ⟨h.2, h.1⟩

theorem massert_eqv_trans : ∀ p q r, massert_eqv p q → massert_eqv q r → massert_eqv p r := by
  intro p q r h1 h2
  exact ⟨massert_imp_trans _ _ _ h1.1 h2.1, massert_imp_trans _ _ _ h2.2 h1.2⟩

/-! Record `massert_eqv` and `massert_imp` as relations so that they can be used by rewriting tactics. -/

-- Rocq: Add Relation massert massert_imp
--   reflexivity proved by massert_imp_refl
--   transitivity proved by massert_imp_trans
-- as massert_imp_prel.
-- Lean: no setoid rewriting; the proofs below chain `massert_eqv_trans` and the morphism lemmas.

-- Rocq: Add Relation massert massert_eqv
--   reflexivity proved by massert_eqv_refl
--   symmetry proved by massert_eqv_sym
--   transitivity proved by massert_eqv_trans
-- as massert_eqv_prel.

-- Rocq: Add Morphism m_pred with signature massert_imp ==> eq ==> impl as m_pred_morph_1.
private theorem m_pred_morph_1 :
    ∀ P Q, massert_imp P Q → ∀ m, m_pred P m → m_pred Q m := by
  intro P Q ⟨A, _⟩; exact A

-- Rocq: Add Morphism m_pred with signature massert_eqv ==> eq ==> iff as m_pred_morph_2.
private theorem m_pred_morph_2 :
    ∀ P Q, massert_eqv P Q → ∀ m, m_pred P m ↔ m_pred Q m := by
  intro P Q ⟨⟨A, _⟩, ⟨C, _⟩⟩ m; exact ⟨A m, C m⟩

-- Rocq: Global Hint Resolve massert_imp_refl massert_eqv_refl : core.

/-! # Separating conjunction -/

def disjoint_footprint (P Q : massert) : Prop :=
  ∀ b ofs, m_footprint P b ofs → m_footprint Q b ofs → False

def sepconj (P Q : massert) : massert where
  m_pred := fun m => m_pred P m ∧ m_pred Q m ∧ disjoint_footprint P Q
  m_footprint := fun b ofs => m_footprint P b ofs ∨ m_footprint Q b ofs
  m_invar := by
    intro m m' ⟨hP, hQ, hD⟩ hU
    refine ⟨P.m_invar m m' hP ?_, Q.m_invar m m' hQ ?_, hD⟩
    · exact Mem.unchanged_on_implies _ _ _ _ hU (fun _ _ h _ => Or.inl h)
    · exact Mem.unchanged_on_implies _ _ _ _ hU (fun _ _ h _ => Or.inr h)
  m_valid := by
    intro m b ofs ⟨hP, hQ, _⟩ hF
    rcases hF with hF | hF
    · exact P.m_valid m b ofs hP hF
    · exact Q.m_valid m b ofs hQ hF

-- Rocq: Add Morphism sepconj with signature massert_imp ==> massert_imp ==> massert_imp
--   as sepconj_morph_1.
theorem sepconj_morph_1 :
    ∀ P1 P2 Q1 Q2, massert_imp P1 P2 → massert_imp Q1 Q2 →
    massert_imp (sepconj P1 Q1) (sepconj P2 Q2) := by
  intro P1 P2 Q1 Q2 ⟨A, B⟩ ⟨C, D⟩
  refine ⟨?_, ?_⟩
  · intro m ⟨h1, h2, h3⟩
    exact ⟨A m h1, C m h2, fun b ofs hp hq => h3 b ofs (B b ofs hp) (D b ofs hq)⟩
  · intro b ofs h
    rcases h with h | h
    · exact Or.inl (B b ofs h)
    · exact Or.inr (D b ofs h)

-- Rocq: Add Morphism sepconj with signature massert_eqv ==> massert_eqv ==> massert_eqv
--   as sepconj_morph_2.
theorem sepconj_morph_2 :
    ∀ P1 P2 Q1 Q2, massert_eqv P1 P2 → massert_eqv Q1 Q2 →
    massert_eqv (sepconj P1 Q1) (sepconj P2 Q2) := by
  intro P1 P2 Q1 Q2 H H0
  exact ⟨sepconj_morph_1 _ _ _ _ H.1 H0.1, sepconj_morph_1 _ _ _ _ H.2 H0.2⟩

scoped infixr:60 " ** " => sepconj

-- Rocq: Local Open Scope sep_scope.

theorem sep_imp :
    ∀ P P' Q Q' m,
    m |= P ** Q → massert_imp P P' → massert_imp Q Q' → m |= P' ** Q' := by
  intro P P' Q Q' m H H0 H1
  exact (sepconj_morph_1 _ _ _ _ H0 H1).1 m H

theorem sep_comm_1 :
    ∀ P Q, massert_imp (P ** Q) (Q ** P) := by
  intro P Q
  refine ⟨?_, ?_⟩
  · intro m ⟨h1, h2, h3⟩
    exact ⟨h2, h1, fun b ofs hq hp => h3 b ofs hp hq⟩
  · intro b ofs h; exact h.symm

theorem sep_comm :
    ∀ P Q, massert_eqv (P ** Q) (Q ** P) := by
  intro P Q; exact ⟨sep_comm_1 P Q, sep_comm_1 Q P⟩

theorem sep_assoc_1 :
    ∀ P Q R, massert_imp ((P ** Q) ** R) (P ** (Q ** R)) := by
  intro P Q R
  refine ⟨?_, ?_⟩
  · intro m ⟨⟨hP, hQ, hPQ⟩, hR, hPQR⟩
    exact ⟨hP, ⟨hQ, hR, fun b ofs hq hr => hPQR b ofs (Or.inr hq) hr⟩,
      fun b ofs hp hqr => hqr.elim (hPQ b ofs hp) (hPQR b ofs (Or.inl hp))⟩
  · intro b ofs h
    change _ ∨ _ ∨ _ at h
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem sep_assoc_2 :
    ∀ P Q R, massert_imp (P ** (Q ** R)) ((P ** Q) ** R) := by
  intro P Q R
  refine ⟨?_, ?_⟩
  · intro m ⟨hP, ⟨hQ, hR, hQR⟩, hPQR⟩
    exact ⟨⟨hP, hQ, fun b ofs hp hq => hPQR b ofs hp (Or.inl hq)⟩, hR,
      fun b ofs hpq hr => hpq.elim (fun hp => hPQR b ofs hp (Or.inr hr))
        (fun hq => hQR b ofs hq hr)⟩
  · intro b ofs h
    change (_ ∨ _) ∨ _ at h
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem sep_assoc :
    ∀ P Q R, massert_eqv ((P ** Q) ** R) (P ** (Q ** R)) := by
  intro P Q R; exact ⟨sep_assoc_1 P Q R, sep_assoc_2 P Q R⟩

theorem sep_swap :
    ∀ P Q R, massert_eqv (P ** Q ** R) (Q ** P ** R) := by
  intro P Q R
  refine massert_eqv_trans _ _ _ (massert_eqv_sym _ _ (sep_assoc P Q R)) ?_
  refine massert_eqv_trans _ _ _
    (sepconj_morph_2 _ _ _ _ (sep_comm P Q) (massert_eqv_refl R)) ?_
  exact sep_assoc Q P R

abbrev sep_swap12 := @sep_swap

theorem sep_swap23 :
    ∀ P Q R S, massert_eqv (P ** Q ** R ** S) (P ** R ** Q ** S) := by
  intro P Q R S
  exact sepconj_morph_2 _ _ _ _ (massert_eqv_refl P) (sep_swap Q R S)

theorem sep_swap34 :
    ∀ P Q R S T, massert_eqv (P ** Q ** R ** S ** T) (P ** Q ** S ** R ** T) := by
  intro P Q R S T
  exact sepconj_morph_2 _ _ _ _ (massert_eqv_refl P)
    (sepconj_morph_2 _ _ _ _ (massert_eqv_refl Q) (sep_swap R S T))

theorem sep_swap45 :
    ∀ P Q R S T U, massert_eqv (P ** Q ** R ** S ** T ** U) (P ** Q ** R ** T ** S ** U) := by
  intro P Q R S T U
  exact sepconj_morph_2 _ _ _ _ (massert_eqv_refl P)
    (sepconj_morph_2 _ _ _ _ (massert_eqv_refl Q)
      (sepconj_morph_2 _ _ _ _ (massert_eqv_refl R) (sep_swap S T U)))

abbrev sep_swap2 := @sep_swap

theorem sep_swap3 :
    ∀ P Q R S, massert_eqv (P ** Q ** R ** S) (R ** Q ** P ** S) := by
  intro P Q R S
  refine massert_eqv_trans _ _ _ (sep_swap P Q (R ** S)) ?_
  refine massert_eqv_trans _ _ _
    (sepconj_morph_2 _ _ _ _ (massert_eqv_refl Q) (sep_swap P R S)) ?_
  exact sep_swap Q R (P ** S)

theorem sep_swap4 :
    ∀ P Q R S T, massert_eqv (P ** Q ** R ** S ** T) (S ** Q ** R ** P ** T) := by
  intro P Q R S T
  refine massert_eqv_trans _ _ _ (sep_swap P Q (R ** S ** T)) ?_
  refine massert_eqv_trans _ _ _
    (sepconj_morph_2 _ _ _ _ (massert_eqv_refl Q) (sep_swap3 P R S T)) ?_
  exact sep_swap Q S (R ** P ** T)

theorem sep_swap5 :
    ∀ P Q R S T U, massert_eqv (P ** Q ** R ** S ** T ** U) (T ** Q ** R ** S ** P ** U) := by
  intro P Q R S T U
  refine massert_eqv_trans _ _ _ (sep_swap P Q (R ** S ** T ** U)) ?_
  refine massert_eqv_trans _ _ _
    (sepconj_morph_2 _ _ _ _ (massert_eqv_refl Q) (sep_swap4 P R S T U)) ?_
  exact sep_swap Q T (R ** S ** P ** U)

theorem sep_drop :
    ∀ P Q m, m |= P ** Q → m |= Q := by
  intro P Q m H; exact H.2.1

theorem sep_drop2 :
    ∀ P Q R m, m |= P ** Q ** R → m |= P ** R := by
  intro P Q R m H
  exact sep_drop Q (P ** R) m ((sep_swap P Q R).1.1 m H)

theorem sep_proj1 :
    ∀ Q P m, m |= P ** Q → m |= P := by
  intro Q P m H; exact H.1

theorem sep_proj2 :
    ∀ P Q m, m |= P ** Q → m |= Q :=
  sep_drop

abbrev sep_pick1 := @sep_proj1

theorem sep_pick2 :
    ∀ P Q R m, m |= P ** Q ** R → m |= Q := by
  intro P Q R m H; exact sep_proj1 _ _ _ (sep_proj2 _ _ _ H)

theorem sep_pick3 :
    ∀ P Q R S m, m |= P ** Q ** R ** S → m |= R := by
  intro P Q R S m H; exact sep_pick2 _ _ _ _ (sep_proj2 _ _ _ H)

theorem sep_pick4 :
    ∀ P Q R S T m, m |= P ** Q ** R ** S ** T → m |= S := by
  intro P Q R S T m H; exact sep_pick3 _ _ _ _ _ (sep_proj2 _ _ _ H)

theorem sep_pick5 :
    ∀ P Q R S T U m, m |= P ** Q ** R ** S ** T ** U → m |= T := by
  intro P Q R S T U m H; exact sep_pick4 _ _ _ _ _ _ (sep_proj2 _ _ _ H)

theorem sep_preserved :
    ∀ m m' P Q,
    m |= P ** Q →
    (m |= P → m' |= P) →
    (m |= Q → m' |= Q) →
    m' |= P ** Q := by
  intro m m' P Q H H0 H1
  exact ⟨H0 H.1, H1 H.2.1, H.2.2⟩

/-! # Basic memory assertions. -/

/-- Pure logical assertion -/

def pure (P : Prop) : massert where
  m_pred := fun _ => P
  m_footprint := fun _ _ => False
  m_invar := by intro _ _ h _; exact h
  m_valid := by intro _ _ _ _ h; exact h.elim

theorem sep_pure :
    ∀ P Q m, m |= pure P ** Q ↔ P ∧ m |= Q := by
  intro P Q m
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ _ h' _ => h'⟩⟩

/-- A range of bytes, with full permissions and unspecified contents. -/

def range (b : block) (lo hi : Int) : massert where
  m_pred := fun m =>
       0 ≤ lo ∧ hi ≤ Ptrofs.modulus
    ∧ (∀ i k p, lo ≤ i ∧ i < hi → Mem.perm m b i k p)
  m_footprint := fun b' ofs' => b' = b ∧ lo ≤ ofs' ∧ ofs' < hi
  m_invar := by
    intro m m' ⟨h1, h2, h3⟩ hU
    exact ⟨h1, h2, fun i k p hi =>
      Mem.perm_unchanged_on _ _ _ _ _ _ _ hU ⟨rfl, hi⟩ (h3 i k p hi)⟩
  m_valid := by
    intro m b' ofs ⟨_, _, h3⟩ ⟨e, hi⟩
    subst e
    exact Mem.perm_valid_block _ _ ofs Cur Freeable (h3 ofs Cur Freeable hi)

theorem alloc_rule :
    ∀ m lo hi b m' P,
    Mem.alloc m lo hi = (m', b) →
    0 ≤ lo → hi ≤ Ptrofs.modulus →
    m |= P →
    m' |= range b lo hi ** P := by
  intro m lo hi b m' P H H0 H1 H2
  refine ⟨⟨H0, H1, ?_⟩, ?_, ?_⟩
  · intro i k p hi
    exact Mem.perm_implies _ _ _ _ _ _ (Mem.perm_alloc_2 H i k hi) (perm_F_any p)
  · exact P.m_invar m m' H2 (Mem.alloc_unchanged_on _ _ _ _ _ _ H)
  · intro b0 ofs ⟨e, _⟩ hP
    subst e
    exact Mem.fresh_block_alloc H (P.m_valid m _ ofs H2 hP)

theorem range_split :
    ∀ b lo hi P mid m,
    lo ≤ mid ∧ mid ≤ hi →
    m |= range b lo hi ** P →
    m |= range b lo mid ** range b mid hi ** P := by
  intro b lo hi P mid m H H0
  apply (sep_assoc _ _ _).1.1
  refine sep_imp _ _ _ _ m H0 ⟨?_, ?_⟩ (massert_imp_refl P)
  · intro m ⟨h1, h2, h3⟩
    refine ⟨⟨h1, by omega, fun i k p hi => h3 i k p ⟨hi.1, by omega⟩⟩,
      ⟨by omega, h2, fun i k p hi => h3 i k p ⟨by omega, hi.2⟩⟩, ?_⟩
    intro b' ofs ⟨_, _, h⟩ ⟨_, h', _⟩
    omega
  · intro b' ofs h
    rcases h with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · exact ⟨e, h1, by omega⟩
    · exact ⟨e, by omega, h2⟩

theorem range_drop_left :
    ∀ b lo hi P mid m,
    lo ≤ mid ∧ mid ≤ hi →
    m |= range b lo hi ** P →
    m |= range b mid hi ** P := by
  intro b lo hi P mid m H H0
  exact sep_drop (range b lo mid) _ m (range_split _ _ _ _ _ _ H H0)

theorem range_drop_right :
    ∀ b lo hi P mid m,
    lo ≤ mid ∧ mid ≤ hi →
    m |= range b lo hi ** P →
    m |= range b lo mid ** P := by
  intro b lo hi P mid m H H0
  exact sep_drop2 _ (range b mid hi) _ m (range_split _ _ _ _ _ _ H H0)

theorem range_split_2 :
    ∀ b lo hi P mid al m,
    lo ≤ align mid al ∧ align mid al ≤ hi →
    al > 0 →
    m |= range b lo hi ** P →
    m |= range b lo mid ** range b (align mid al) hi ** P := by
  intro b lo hi P mid al m H H0 H1
  apply (sep_assoc _ _ _).1.1
  have H2 : mid ≤ align mid al := align_le _ _ H0
  refine sep_imp _ _ _ _ m H1 ⟨?_, ?_⟩ (massert_imp_refl P)
  · intro m ⟨h1, h2, h3⟩
    refine ⟨⟨h1, by omega, fun i k p hi => h3 i k p ⟨hi.1, by omega⟩⟩,
      ⟨by omega, h2, fun i k p hi => h3 i k p ⟨by omega, hi.2⟩⟩, ?_⟩
    intro b' ofs ⟨_, _, h⟩ ⟨_, h', _⟩
    omega
  · intro b' ofs h
    rcases h with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · exact ⟨e, h1, by omega⟩
    · exact ⟨e, by omega, h2⟩

theorem range_preserved :
    ∀ m m' b lo hi,
    m |= range b lo hi →
    (∀ i k p, lo ≤ i ∧ i < hi → Mem.perm m b i k p → Mem.perm m' b i k p) →
    m' |= range b lo hi := by
  intro m m' b lo hi ⟨A, B, C⟩ H0
  exact ⟨A, B, fun i k p hi => H0 i k p hi (C i k p hi)⟩

/-- A memory area that contains a value sastifying a given predicate -/

def contains (chunk : memory_chunk) (b : block) (ofs : Int) (spec : val → Prop) : massert where
  m_pred := fun m =>
       (0 ≤ ofs ∧ ofs ≤ Ptrofs.max_unsigned)
    ∧ Mem.valid_access m chunk b ofs Freeable
    ∧ ∃ v, Mem.load chunk m b ofs = some v ∧ spec v
  m_footprint := fun b' ofs' => b' = b ∧ ofs ≤ ofs' ∧ ofs' < ofs + size_chunk chunk
  m_invar := by
    intro m m' ⟨h1, ⟨h2, h3⟩, v, h4, h5⟩ hU
    refine ⟨h1, ⟨fun i hi => Mem.perm_unchanged_on _ _ _ _ _ _ _ hU ⟨rfl, hi⟩ (h2 i hi), h3⟩,
      v, ?_, h5⟩
    exact Mem.load_unchanged_on _ _ _ _ _ _ _ hU (fun i hi => ⟨rfl, hi⟩) h4
  m_valid := by
    intro m b' ofs' ⟨_, h2, _⟩ ⟨e, hi⟩
    subst e
    exact Mem.perm_valid_block _ _ ofs' Cur Freeable (h2.1 ofs' hi)

theorem contains_no_overflow :
    ∀ spec m chunk b ofs,
    m |= contains chunk b ofs spec →
    0 ≤ ofs ∧ ofs ≤ Ptrofs.max_unsigned := by
  intro spec m chunk b ofs H; exact H.1

theorem load_rule :
    ∀ spec m chunk b ofs,
    m |= contains chunk b ofs spec →
    ∃ v, Mem.load chunk m b ofs = some v ∧ spec v := by
  intro spec m chunk b ofs ⟨_, _, v, F, G⟩
  exact ⟨v, F, G⟩

theorem loadv_rule :
    ∀ spec m chunk b ofs,
    m |= contains chunk b ofs spec →
    ∃ v, Mem.loadv chunk m (Vptr b (Ptrofs.repr ofs)) = some v ∧ spec v := by
  intro spec m chunk b ofs H
  obtain ⟨v, A, B⟩ := load_rule _ _ _ _ _ H
  refine ⟨v, ?_, B⟩
  simp only [Mem.loadv]
  rw [Ptrofs.unsigned_repr _ (contains_no_overflow _ _ _ _ _ H)]
  exact A

theorem store_rule :
    ∀ chunk m b ofs v (spec1 spec : val → Prop) P,
    m |= contains chunk b ofs spec1 ** P →
    spec (Val.load_result chunk v) →
    ∃ m',
    Mem.store chunk m b ofs v = some m' ∧ m' |= contains chunk b ofs spec ** P := by
  intro chunk m b ofs v spec1 spec P ⟨⟨D, E, _v0, _F, _G⟩, B, C⟩ H0
  have H : Mem.valid_access m chunk b ofs Writable :=
    Mem.valid_access_implies _ _ _ _ _ _ E (perm_F_any _)
  obtain ⟨m', STORE⟩ := Mem.valid_access_store _ _ _ _ v H
  refine ⟨m', STORE, ⟨D, Mem.store_valid_access_1 STORE _ _ _ _ E,
    Val.load_result chunk v, Mem.load_store_same STORE, H0⟩, ?_, C⟩
  apply P.m_invar m m' B
  exact Mem.store_unchanged_on _ _ _ _ _ _ _ STORE (fun i hi hP => C b i ⟨rfl, hi⟩ hP)

theorem storev_rule :
    ∀ chunk m b ofs v (spec1 spec : val → Prop) P,
    m |= contains chunk b ofs spec1 ** P →
    spec (Val.load_result chunk v) →
    ∃ m',
    Mem.storev chunk m (Vptr b (Ptrofs.repr ofs)) v = some m'
    ∧ m' |= contains chunk b ofs spec ** P := by
  intro chunk m b ofs v spec1 spec P H H0
  obtain ⟨m', A, B⟩ := store_rule _ _ _ _ _ _ _ _ H H0
  refine ⟨m', ?_, B⟩
  simp only [Mem.storev]
  rw [Ptrofs.unsigned_repr _ (contains_no_overflow _ _ _ _ _ (sep_pick1 _ _ _ H))]
  exact A

theorem range_contains :
    ∀ chunk b ofs P m,
    m |= range b ofs (ofs + size_chunk chunk) ** P →
    (align_chunk chunk ∣ ofs) →
    m |= contains chunk b ofs (fun _ => True) ** P := by
  intro chunk b ofs P m ⟨⟨D, E, F⟩, B, C⟩ H0
  have VA : Mem.valid_access m chunk b ofs Freeable := ⟨fun i hi => F i Cur Freeable hi, H0⟩
  refine ⟨⟨?_, VA, ?_⟩, B, C⟩
  · have := size_chunk_pos chunk
    simp only [Ptrofs.max_unsigned, Wrd.max_unsigned, Ptrofs.modulus] at E ⊢
    omega
  · obtain ⟨v, LOAD⟩ :=
      Mem.valid_access_load _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ VA (perm_F_any _))
    exact ⟨v, LOAD, trivial⟩

theorem contains_imp :
    ∀ (spec1 spec2 : val → Prop) chunk b ofs,
    (∀ v, spec1 v → spec2 v) →
    massert_imp (contains chunk b ofs spec1) (contains chunk b ofs spec2) := by
  intro spec1 spec2 chunk b ofs H
  refine ⟨?_, fun _ _ h => h⟩
  intro m ⟨h1, h2, v, A, B⟩
  exact ⟨h1, h2, v, A, H v B⟩

/-- A memory area that contains a given value -/

def hasvalue (chunk : memory_chunk) (b : block) (ofs : Int) (v : val) : massert :=
  contains chunk b ofs (fun v' => v' = v)

theorem store_rule' :
    ∀ chunk m b ofs v (spec1 : val → Prop) P,
    m |= contains chunk b ofs spec1 ** P →
    ∃ m',
    Mem.store chunk m b ofs v = some m'
    ∧ m' |= hasvalue chunk b ofs (Val.load_result chunk v) ** P := by
  intro chunk m b ofs v spec1 P H
  exact store_rule _ _ _ _ _ _ _ _ H rfl

theorem storev_rule' :
    ∀ chunk m b ofs v (spec1 : val → Prop) P,
    m |= contains chunk b ofs spec1 ** P →
    ∃ m',
    Mem.storev chunk m (Vptr b (Ptrofs.repr ofs)) v = some m'
    ∧ m' |= hasvalue chunk b ofs (Val.load_result chunk v) ** P := by
  intro chunk m b ofs v spec1 P H
  exact storev_rule _ _ _ _ _ _ _ _ H rfl

/-- Non-separating conjunction -/

def mconj (P Q : massert) : massert where
  m_pred := fun m => m_pred P m ∧ m_pred Q m
  m_footprint := fun b ofs => m_footprint P b ofs ∨ m_footprint Q b ofs
  m_invar := by
    intro m m' ⟨hP, hQ⟩ hU
    refine ⟨P.m_invar m m' hP ?_, Q.m_invar m m' hQ ?_⟩
    · exact Mem.unchanged_on_implies _ _ _ _ hU (fun _ _ h _ => Or.inl h)
    · exact Mem.unchanged_on_implies _ _ _ _ hU (fun _ _ h _ => Or.inr h)
  m_valid := by
    intro m b ofs ⟨hP, hQ⟩ hF
    rcases hF with hF | hF
    · exact P.m_valid m b ofs hP hF
    · exact Q.m_valid m b ofs hQ hF

theorem mconj_intro :
    ∀ P Q R m,
    m |= P ** R → m |= Q ** R → m |= mconj P Q ** R := by
  intro P Q R m ⟨A, B, C⟩ ⟨D, _E, F⟩
  refine ⟨⟨A, D⟩, B, ?_⟩
  intro b ofs h hR
  rcases h with h | h
  · exact C b ofs h hR
  · exact F b ofs h hR

theorem mconj_proj1 :
    ∀ P Q R m, m |= mconj P Q ** R → m |= P ** R := by
  intro P Q R m ⟨A, B, C⟩
  exact ⟨A.1, B, fun b ofs h hR => C b ofs (Or.inl h) hR⟩

theorem mconj_proj2 :
    ∀ P Q R m, m |= mconj P Q ** R → m |= Q ** R := by
  intro P Q R m ⟨A, B, C⟩
  exact ⟨A.2, B, fun b ofs h hR => C b ofs (Or.inr h) hR⟩

theorem frame_mconj :
    ∀ P P' Q R m m',
    m |= mconj P Q ** R →
    m' |= P' ** R →
    m' |= Q →
    m' |= mconj P' Q ** R := by
  intro P P' Q R m m' ⟨_A, _B, C⟩ ⟨D, E, F⟩ H1
  refine ⟨⟨D, H1⟩, E, ?_⟩
  intro b ofs h hR
  rcases h with h | h
  · exact F b ofs h hR
  · exact C b ofs (Or.inr h) hR

-- Rocq: Add Morphism mconj with signature massert_imp ==> massert_imp ==> massert_imp
--   as mconj_morph_1.
theorem mconj_morph_1 :
    ∀ P1 P2 Q1 Q2, massert_imp P1 P2 → massert_imp Q1 Q2 →
    massert_imp (mconj P1 Q1) (mconj P2 Q2) := by
  intro P1 P2 Q1 Q2 ⟨A, B⟩ ⟨C, D⟩
  refine ⟨fun m h => ⟨A m h.1, C m h.2⟩, ?_⟩
  intro b ofs h
  rcases h with h | h
  · exact Or.inl (B b ofs h)
  · exact Or.inr (D b ofs h)

-- Rocq: Add Morphism mconj with signature massert_eqv ==> massert_eqv ==> massert_eqv
--   as mconj_morph_2.
private theorem mconj_morph_2 :
    ∀ P1 P2 Q1 Q2, massert_eqv P1 P2 → massert_eqv Q1 Q2 →
    massert_eqv (mconj P1 Q1) (mconj P2 Q2) := by
  intro P1 P2 Q1 Q2 H H0
  exact ⟨mconj_morph_1 _ _ _ _ H.1 H0.1, mconj_morph_1 _ _ _ _ H.2 H0.2⟩

/-- The image of a memory injection -/

def minjection (j : meminj) (m0 : mem) : massert where
  m_pred := fun m => Mem.inject j m0 m
  m_footprint := fun b ofs =>
    ∃ b0 delta, j b0 = some (b, delta) ∧ Mem.perm m0 b0 (ofs - delta) perm_kind.Max permission.Nonempty
  m_invar := by
    intro m m' H H0
    have IMG : ∀ b1 b2 delta ofs k p,
        j b1 = some (b2, delta) → Mem.perm m0 b1 ofs k p →
        ∃ b delta', j b = some (b2, delta') ∧ Mem.perm m0 b (ofs + delta - delta') perm_kind.Max permission.Nonempty := by
      intro b1 b2 delta ofs k p h1 h2
      refine ⟨b1, delta, h1, ?_⟩
      rw [show ofs + delta - delta = ofs by omega]
      exact Mem.perm_implies _ _ _ _ _ _ (Mem.perm_max _ _ _ _ _ h2) (perm_any_N _)
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro b1 b2 delta ofs k p h1 h2
      exact Mem.perm_unchanged_on _ _ _ _ _ _ _ H0 (IMG _ _ _ _ _ _ h1 h2)
        (H.mi_inj.mi_perm _ _ _ _ _ _ h1 h2)
    · exact H.mi_inj.mi_align
    · intro b1 ofs b2 delta h1 h2
      rw [H0.unchanged_on_contents _ _ (IMG _ _ _ _ _ _ h1 h2)
        (H.mi_inj.mi_perm _ _ _ _ _ _ h1 h2)]
      exact H.mi_inj.mi_memval _ _ _ _ h1 h2
    · exact H.mi_freeblocks
    · intro b b' delta h
      exact Mem.valid_block_unchanged_on _ _ _ _ H0 (H.mi_mappedblocks _ _ _ h)
    · exact H.mi_no_overlap
    · exact H.mi_representable
    · intro b1 ofs b2 delta k p h1 h2
      by_cases hp : Mem.perm m0 b1 ofs perm_kind.Max permission.Nonempty
      · apply H.mi_perm_inv _ _ _ _ _ _ h1
        refine Mem.perm_unchanged_on_2 _ _ _ _ _ _ _ H0 ?_ (H.mi_mappedblocks _ _ _ h1) h2
        exact IMG _ _ _ _ _ _ h1 hp
      · exact Or.inr hp
  m_valid := by
    intro m b ofs H ⟨b0, delta, h, _⟩
    exact Mem.valid_block_inject_2 _ _ _ _ _ _ h H

theorem loadv_parallel_rule :
    ∀ j m1 m2 chunk addr1 v1 addr2,
    m2 |= minjection j m1 →
    Mem.loadv chunk m1 addr1 = some v1 →
    Val.inject j addr1 addr2 →
    ∃ v2, Mem.loadv chunk m2 addr2 = some v2 ∧ Val.inject j v1 v2 := by
  intro j m1 m2 chunk addr1 v1 addr2 H H0 H1
  obtain ⟨v2, A, B⟩ := Mem.loadv_inject _ _ _ _ _ _ _ H H0 H1
  exact ⟨v2, A, B⟩

theorem storev_parallel_rule :
    ∀ j m1 m2 P chunk addr1 v1 m1' addr2 v2,
    m2 |= minjection j m1 ** P →
    Mem.storev chunk m1 addr1 v1 = some m1' →
    Val.inject j addr1 addr2 →
    Val.inject j v1 v2 →
    ∃ m2', Mem.storev chunk m2 addr2 v2 = some m2' ∧ m2' |= minjection j m1' ** P := by
  intro j m1 m2 P chunk addr1 v1 m1' addr2 v2 ⟨A, B, C⟩ H0 H1 H2
  obtain ⟨m2', STORE, INJ⟩ := Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ A H0
    H1 H2
  cases H1 with
  | inject_ptr b1 ofs1 b2 ofs2 delta hj hofs =>
    subst hofs
    simp only [Mem.storev] at H0 STORE
    have VALID : Mem.valid_access m1 chunk b1 (Ptrofs.unsigned ofs1) Writable :=
      Mem.store_valid_access_3 H0
    have EQ : Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta)) = Ptrofs.unsigned ofs1 + delta :=
      Mem.address_inject' _ _ _ _ _ _ _ _ A
        (Mem.valid_access_implies _ _ _ _ _ _ VALID (perm_any_N _)) hj
    refine ⟨m2', STORE, INJ, ?_, ?_⟩
    · apply P.m_invar m2 m2' B
      apply Mem.store_unchanged_on _ _ _ _ _ _ _ STORE
      intro i hi hP
      apply C b2 i _ hP
      refine ⟨b1, delta, hj, ?_⟩
      apply Mem.perm_cur_max
      apply Mem.perm_implies _ _ _ _ Writable _ _ (perm_any_N _)
      exact VALID.1 _ ⟨by omega, by omega⟩
    · intro b ofs ⟨b0, delta0, U, V⟩ hP
      exact C b ofs ⟨b0, delta0, U, Mem.perm_store_2 H0 _ _ _ _ V⟩ hP
  | _ => simp [Mem.storev] at H0

theorem alloc_parallel_rule :
    ∀ m1 sz1 m1' b1 m2 sz2 m2' b2 P j lo hi delta,
    m2 |= minjection j m1 ** P →
    Mem.alloc m1 0 sz1 = (m1', b1) →
    Mem.alloc m2 0 sz2 = (m2', b2) →
    (8 ∣ delta) →
    lo = delta →
    hi = delta + max 0 sz1 →
    0 ≤ sz2 ∧ sz2 ≤ Ptrofs.max_unsigned →
    0 ≤ delta → hi ≤ sz2 →
    ∃ j',
       m2' |= range b2 0 lo ** range b2 hi sz2 ** minjection j' m1' ** P
    ∧ inject_incr j j'
    ∧ j' b1 = some (b2, delta)
    ∧ (∀ b, b ≠ b1 → j' b = j b) := by
  intro m1 sz1 m1' b1 m2 sz2 m2' b2 P j lo hi delta SEP ALLOC1 ALLOC2 ALIGN LO HI RANGE1 RANGE2
    RANGE3
  have RANGE4 : lo ≤ hi := by omega
  have FRESH1 : ¬ Mem.valid_block m1 b1 := Mem.fresh_block_alloc ALLOC1
  have FRESH2 : ¬ Mem.valid_block m2 b2 := Mem.fresh_block_alloc ALLOC2
  obtain ⟨INJ, SP, DISJ⟩ := SEP
  have hmod : Ptrofs.max_unsigned < Ptrofs.modulus := by
    simp only [Ptrofs.max_unsigned, Wrd.max_unsigned, Ptrofs.modulus]; omega
  obtain ⟨j', INJ', J1, J2, J3⟩ := Mem.alloc_left_mapped_inject _ _ _ _ _ _ _ b2 delta
    (Mem.alloc_right_inject _ _ _ _ _ _ _ INJ ALLOC2) ALLOC1 (Mem.valid_new_block ALLOC2)
    ⟨RANGE2, by omega⟩
    (by
      intro ofs k p h
      have := Mem.perm_alloc_3 ALLOC2 ofs k p h
      right; omega)
    (by
      intro ofs k p h
      exact Mem.perm_implies _ _ _ _ _ _ (Mem.perm_alloc_2 ALLOC2 _ k ⟨by omega, by omega⟩)
        (perm_F_any p))
    (by
      intro chunk _
      exact _root_.Int.dvd_trans ⟨8 / align_chunk chunk, by cases chunk <;> rfl⟩ ALIGN)
    (by
      intro b delta' ofs k p h _ _
      exact FRESH2 (Mem.valid_block_inject_2 _ _ _ _ _ _ h INJ))
  refine ⟨j', ?_, J1, J2, J3⟩
  -- Lean: the footprints of the injection image and of `P` at block `b2`.
  have FOOTJ : ∀ ofs, m_footprint (minjection j' m1') b2 ofs → delta ≤ ofs ∧ ofs < hi := by
    intro ofs ⟨b0, delta0, D, E⟩
    have E' := Mem.perm_alloc_inv ALLOC1 _ _ _ _ E
    by_cases hb : b0 = b1
    · subst hb
      rw [if_pos rfl] at E'
      rw [J2] at D; cases D
      omega
    · rw [if_neg hb] at E'
      rw [J3 _ hb] at D
      exact (FRESH2 (Mem.valid_block_inject_2 _ _ _ _ _ _ D INJ)).elim
  have FOOTP : ∀ ofs, ¬ m_footprint P b2 ofs := fun ofs hP =>
    FRESH2 (P.m_valid m2 b2 ofs SP hP)
  refine ⟨⟨Int.le_refl 0, by omega, ?_⟩, ⟨⟨by omega, by omega, ?_⟩, ⟨INJ', ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i k p hi
    exact Mem.perm_implies _ _ _ _ _ _ (Mem.perm_alloc_2 ALLOC2 i k ⟨hi.1, by omega⟩)
      (perm_F_any p)
  · intro i k p hi
    exact Mem.perm_implies _ _ _ _ _ _ (Mem.perm_alloc_2 ALLOC2 i k ⟨by omega, hi.2⟩)
      (perm_F_any p)
  · exact P.m_invar m2 m2' SP (Mem.alloc_unchanged_on _ _ _ _ _ _ ALLOC2)
  · intro b ofs ⟨b0, delta0, A, B⟩ hP
    have VALID : Mem.valid_block m2 b := P.m_valid m2 b ofs SP hP
    have B' := Mem.perm_alloc_inv ALLOC1 _ _ _ _ B
    by_cases hb : b0 = b1
    · subst hb
      rw [J2] at A; cases A
      exact FRESH2 VALID
    · rw [if_neg hb] at B'
      rw [J3 _ hb] at A
      exact DISJ b ofs ⟨b0, delta0, A, B'⟩ hP
  · intro b ofs ⟨e, h1, _⟩ h
    subst e
    rcases h with h | h
    · have := FOOTJ ofs h; omega
    · exact FOOTP ofs h
  · intro b ofs ⟨e, _, h2⟩ h
    subst e
    rcases h with ⟨_, h, _⟩ | h | h
    · omega
    · have := FOOTJ ofs h; omega
    · exact FOOTP ofs h

theorem free_parallel_rule :
    ∀ j m1 b1 sz1 m1' m2 b2 sz2 lo hi delta P,
    m2 |= range b2 0 lo ** range b2 hi sz2 ** minjection j m1 ** P →
    Mem.free m1 b1 0 sz1 = some m1' →
    j b1 = some (b2, delta) →
    lo = delta → hi = delta + max 0 sz1 →
    ∃ m2',
       Mem.free m2 b2 0 sz2 = some m2'
    ∧ m2' |= minjection j m1' ** P := by
  intro j m1 b1 sz1 m1' m2 b2 sz2 lo hi delta P H H0 H1 H2 H3
  obtain ⟨⟨_, _, J⟩, ⟨⟨_, _, K⟩, ⟨E, hP, dCP⟩, dB⟩, dA⟩ := H
  replace E : Mem.inject j m1 m2 := E
  have PERM : Mem.range_perm m2 b2 0 sz2 Cur Freeable := by
    intro ofs hofs
    by_cases h1 : ofs < lo
    · exact J ofs Cur Freeable ⟨hofs.1, h1⟩
    by_cases h2 : hi ≤ ofs
    · exact K ofs Cur Freeable ⟨h2, hofs.2⟩
    rw [show ofs = (ofs - delta) + delta by omega]
    exact Mem.perm_inject _ _ _ _ _ _ _ _ _ H1 E
      (Mem.free_range_perm H0 _ ⟨by omega, by omega⟩)
  obtain ⟨m2', FREE⟩ := Mem.range_perm_free _ _ _ _ PERM
  refine ⟨m2', FREE, ?_, ?_, ?_⟩
  · refine Mem.free_right_inject _ _ _ _ _ _ _ (Mem.free_left_inject _ _ _ _ _ _ _ E H0) FREE ?_
    intro b0 delta0 ofs k p h hp hr
    by_cases hlo : ofs + delta0 < lo
    · apply dA b2 (ofs + delta0) ⟨rfl, hr.1, hlo⟩
      refine Or.inr (Or.inl ⟨b0, delta0, h, ?_⟩)
      rw [show ofs + delta0 - delta0 = ofs by omega]
      exact Mem.perm_max _ _ _ _ _
        (Mem.perm_implies _ _ _ _ _ _ (Mem.perm_free_3 H0 _ _ _ _ hp) (perm_any_N _))
    by_cases hhi : hi ≤ ofs + delta0
    · apply dB b2 (ofs + delta0) ⟨rfl, hhi, hr.2⟩
      refine Or.inl ⟨b0, delta0, h, ?_⟩
      rw [show ofs + delta0 - delta0 = ofs by omega]
      exact Mem.perm_max _ _ _ _ _
        (Mem.perm_implies _ _ _ _ _ _ (Mem.perm_free_3 H0 _ _ _ _ hp) (perm_any_N _))
    by_cases hb : b0 = b1
    · subst hb
      rw [H1] at h; cases h
      exact Mem.perm_free_2 H0 ofs k p ⟨by omega, by omega⟩ hp
    · have := Mem.mi_no_overlap E b0 b2 delta0 b1 b2 delta ofs (ofs + delta0 - delta) hb h H1
        (Mem.perm_max _ _ _ _ _
          (Mem.perm_implies _ _ _ _ _ _ (Mem.perm_free_3 H0 _ _ _ _ hp) (perm_any_N _)))
        (Mem.perm_cur_max _ _ _ _
          (Mem.perm_implies _ _ _ _ _ _ (Mem.free_range_perm H0 _ ⟨by omega, by omega⟩)
            (perm_any_N _)))
      rcases this with h' | h'
      · exact h' rfl
      · omega
  · apply P.m_invar m2 m2' hP
    apply Mem.free_unchanged_on _ _ _ _ _ _ FREE
    intro i hI hPi
    by_cases hlo : i < lo
    · exact dA b2 i ⟨rfl, hI.1, hlo⟩ (Or.inr (Or.inr hPi))
    by_cases hhi : hi ≤ i
    · exact dB b2 i ⟨rfl, hhi, hI.2⟩ (Or.inr hPi)
    apply dCP b2 i _ hPi
    refine ⟨b1, delta, H1, ?_⟩
    exact Mem.perm_cur_max _ _ _ _
      (Mem.perm_implies _ _ _ _ _ _ (Mem.free_range_perm H0 _ ⟨by omega, by omega⟩)
        (perm_any_N _))
  · intro b ofs ⟨b0, delta0, U, V⟩ hPb
    exact dCP b ofs ⟨b0, delta0, U, Mem.perm_free_3 H0 _ _ _ _ V⟩ hPb

/-- Preservation of a global environment by a memory injection -/

inductive globalenv_preserved {F V : Type} (ge : Genv.t F V) (j : meminj) (bound : block) : Prop where
  | globalenv_preserved_intro
      (DOMAIN : ∀ b, Plt b bound → j b = some (b, 0))
      (IMAGE : ∀ b1 b2 delta, j b1 = some (b2, delta) → Plt b2 bound → b1 = b2)
      (SYMBOLS : ∀ id b, Genv.find_symbol ge id = some b → Plt b bound)
      (FUNCTIONS : ∀ b fd, Genv.find_funct_ptr ge b = some fd → Plt b bound)
      (VARINFOS : ∀ b gv, Genv.find_var_info ge b = some gv → Plt b bound)

export globalenv_preserved (globalenv_preserved_intro)

def globalenv_inject {F V : Type} (ge : Genv.t F V) (j : meminj) : massert where
  m_pred := fun m => ∃ bound, Ple bound (Mem.nextblock m) ∧ globalenv_preserved ge j bound
  m_footprint := fun _ _ => False
  m_invar := by
    intro m m' ⟨bound, h1, h2⟩ hU
    exact ⟨bound, Ple_trans _ _ _ h1 hU.unchanged_on_nextblock, h2⟩
  m_valid := by
    intro _ _ _ _ h; exact h.elim

theorem globalenv_inject_preserves_globals :
    ∀ {F V : Type} (ge : Genv.t F V) j m,
    m |= globalenv_inject ge j →
    meminj_preserves_globals ge j := by
  intro F V ge j m ⟨bound, _, B⟩
  cases B with
  | globalenv_preserved_intro DOMAIN IMAGE SYMBOLS _FUNCTIONS VARINFOS =>
    refine ⟨?_, ?_, ?_⟩
    · intro id b h; exact DOMAIN b (SYMBOLS id b h)
    · intro b gv h; exact DOMAIN b (VARINFOS b gv h)
    · intro b1 b2 delta gv h1 h2; exact (IMAGE b1 b2 delta h2 (VARINFOS b2 gv h1)).symm

theorem globalenv_inject_incr :
    ∀ j m0 {F V : Type} (ge : Genv.t F V) m j' P,
    inject_incr j j' →
    inject_separated j j' m0 m →
    m |= globalenv_inject ge j ** P →
    m |= globalenv_inject ge j' ** P := by
  intro j m0 F V ge m j' P H H0 ⟨⟨bound, D, E⟩, B, _C⟩
  refine ⟨⟨bound, D, ?_⟩, B, fun _ _ h _ => h⟩
  cases E with
  | globalenv_preserved_intro DOMAIN IMAGE SYMBOLS FUNCTIONS VARINFOS =>
    refine ⟨?_, ?_, SYMBOLS, FUNCTIONS, VARINFOS⟩
    · intro b hb; exact H _ _ _ (DOMAIN b hb)
    · intro b1 b2 delta h hb
      cases JB1 : j b1 with
      | some p =>
        obtain ⟨b0, delta0⟩ := p
        rw [H _ _ _ JB1] at h
        cases h
        exact IMAGE _ _ _ JB1 hb
      | none =>
        obtain ⟨_, Y⟩ := H0 _ _ _ JB1 h
        exact (Y (Nat.lt_of_lt_of_le hb D)).elim

section EXTERNAL_CALL

-- Lean: the Lean-only section variables of Events' section `EXTERNAL_CALL` (Rocq's `Parameter`s
-- and `Axiom`s, CONVENTIONS §4, P9), passed on to `external_call_mem_inject` and
-- `external_call_max_perm`.
variable (S : ExtSpec)
variable (external_functions_properties :
  ∀ id sg, extcall_properties (S.external_functions_sem id sg) sg)
variable (inline_assembly_properties :
  ∀ id sg, extcall_properties (S.inline_assembly_sem id sg) sg)

include external_functions_properties inline_assembly_properties in
theorem external_call_parallel_rule :
    ∀ {F V : Type} ef (ge : Genv.t F V) vargs1 m1 t vres1 m1' m2 j P vargs2,
    external_call S ef ge vargs1 m1 t vres1 m1' →
    m2 |= minjection j m1 ** globalenv_inject ge j ** P →
    Val.inject_list j vargs1 vargs2 →
    ∃ j' vres2 m2',
       external_call S ef ge vargs2 m2 t vres2 m2'
    ∧ Val.inject j' vres1 vres2
    ∧ m2' |= minjection j' m1' ** globalenv_inject ge j' ** P
    ∧ inject_incr j j'
    ∧ inject_separated j j' m1 m2 := by
  intro F V ef ge vargs1 m1 t vres1 m1' m2 j P vargs2 CALL SEP ARGS
  obtain ⟨A, B, C⟩ := SEP
  replace A : Mem.inject j m1 m2 := A
  obtain ⟨j', vres2, m2', CALL', RES, INJ', _UNCH1, UNCH2, INCR, ISEP⟩ :=
    external_call_mem_inject S external_functions_properties inline_assembly_properties
      ef F V ge vargs1 m1 t vres1 m1' j m2 vargs2
      (globalenv_inject_preserves_globals ge j m2 (sep_pick1 _ _ _ B)) CALL A ARGS
  have MAXPERMS : ∀ b ofs p,
      Mem.valid_block m1 b → Mem.perm m1' b ofs perm_kind.Max p → Mem.perm m1 b ofs perm_kind.Max p := by
    intro b ofs p hv hp
    exact external_call_max_perm S external_functions_properties inline_assembly_properties
      ef ge vargs1 m1 t vres1 m1' b ofs p CALL hv hp
  refine ⟨j', vres2, m2', CALL', RES, ⟨INJ', ?_, ?_⟩, INCR, ISEP⟩
  · apply (globalenv_inject ge j' ** P).m_invar m2
    · exact globalenv_inject_incr j m1 ge m2 j' P INCR ISEP B
    · refine Mem.unchanged_on_implies _ _ _ _ UNCH2 ?_
      intro b ofs hF _ b0 delta hj hp
      exact C b ofs ⟨b0, delta, hj, hp⟩ hF
  · intro b ofs ⟨b0, delta, J', E⟩ hF
    cases J : j b0 with
    | some p =>
      obtain ⟨b', delta'⟩ := p
      rw [INCR _ _ _ J] at J'
      cases J'
      exact C b ofs ⟨b0, delta, J,
        MAXPERMS _ _ _ (Mem.valid_block_inject_1 _ _ _ _ _ _ J A) E⟩ hF
    | none =>
      obtain ⟨_, Y⟩ := ISEP _ _ _ J J'
      exact Y ((globalenv_inject ge j ** P).m_valid m2 b ofs B hF)

end EXTERNAL_CALL

theorem alloc_parallel_rule_2 :
    ∀ {F V : Type} (ge : Genv.t F V) m1 sz1 m1' b1 m2 sz2 m2' b2 P j lo hi delta,
    m2 |= minjection j m1 ** globalenv_inject ge j ** P →
    Mem.alloc m1 0 sz1 = (m1', b1) →
    Mem.alloc m2 0 sz2 = (m2', b2) →
    (8 ∣ delta) →
    lo = delta →
    hi = delta + max 0 sz1 →
    0 ≤ sz2 ∧ sz2 ≤ Ptrofs.max_unsigned →
    0 ≤ delta → hi ≤ sz2 →
    ∃ j',
       m2' |= range b2 0 lo ** range b2 hi sz2 ** minjection j' m1' ** globalenv_inject ge j' ** P
    ∧ inject_incr j j'
    ∧ j' b1 = some (b2, delta) := by
  intro F V ge m1 sz1 m1' b1 m2 sz2 m2' b2 P j lo hi delta H H0 H1 H2 H3 H4 H5 H6 H7
  let j1 : meminj := fun b => if b = b1 then some (b2, delta) else j b
  have X : inject_incr j j1 := by
    intro b b' d h
    show (if b = b1 then some (b2, delta) else j b) = some (b', d)
    by_cases hb : b = b1
    · subst hb
      exact (Mem.fresh_block_alloc H0
        (Mem.valid_block_inject_1 _ _ _ _ _ _ h (sep_proj1 _ _ _ H))).elim
    · rw [if_neg hb]; exact h
  have Y : inject_separated j j1 m1 m2 := by
    intro b0 b3 delta0 h h'
    change (if b0 = b1 then some (b2, delta) else j b0) = some (b3, delta0) at h'
    by_cases hb : b0 = b1
    · subst hb
      rw [if_pos rfl] at h'; cases h'
      exact ⟨Mem.fresh_block_alloc H0, Mem.fresh_block_alloc H1⟩
    · rw [if_neg hb, h] at h'; cases h'
  have H' := (sep_swap _ _ _).1.1 m2 H
  have H'' := globalenv_inject_incr j m1 ge m2 j1 _ X Y H'
  have H''' := (sep_swap _ _ _).1.1 m2 H''
  obtain ⟨j', A, B, C, D⟩ := alloc_parallel_rule _ _ _ _ _ _ _ _ _ _ _ _ _ H''' H0 H1 H2 H3 H4 H5 H6 H7
  refine ⟨j', ?_, B, C⟩
  apply (sep_swap4 _ _ _ _ _).2.1
  have A' := (sep_swap4 _ _ _ _ _).1.1 m2' A
  refine globalenv_inject_incr j1 m1 ge m2' j' _ ?_ ?_ A'
  · intro b b' d h
    change (if b = b1 then some (b2, delta) else j b) = some (b', d) at h
    by_cases hb : b = b1
    · subst hb; rw [if_pos rfl] at h; rw [C, h]
    · rw [if_neg hb] at h; rw [D _ hb, h]
  · intro b0 b3 delta0 h h'
    change (if b0 = b1 then some (b2, delta) else j b0) = none at h
    by_cases hb : b0 = b1
    · rw [if_pos hb] at h; cases h
    · rw [if_neg hb] at h; rw [D _ hb, h] at h'; cases h'

end CompCert.Separation

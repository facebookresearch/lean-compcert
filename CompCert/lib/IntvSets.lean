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

-- Lean port of CompCert 3.17 lib/IntvSets.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.IntvSets

/-! Finite sets of integer intervals -/

-- Rocq: Require Import Coqlib.
open CompCert.Coqlib

namespace ISet

/-! "Raw", non-dependent implementation.  A set of intervals is a
  list of nonempty semi-open intervals `(lo, hi)`,
  sorted in increasing order of the low bound,
  and with no overlap nor adjacency between elements.
  In particular, if the list contains `(lo1, hi1)` followed by `(lo2, hi2)`,
  we have `lo1 < hi1 < lo2 < hi2`. -/

namespace R

inductive t : Type where
  | Nil
  | Cons (lo hi : Int) (tl : t)
export t (Nil Cons)

def In (x : Int) : t → Prop
  | Nil => False
  | Cons l h s' => (l ≤ x ∧ x < h) ∨ In x s'

inductive ok : t → Prop where
  | ok_nil : ok Nil
  | ok_cons {l h s}
      (BOUNDS : l < h)
      (BELOW : ∀ x, In x s → h < x)
      (OK : ok s) :
      ok (Cons l h s)

def mem (x : Int) : t → Bool
  | Nil => false
  | Cons l h s' => if x < h then decide (l ≤ x) else mem x s'

theorem mem_In :
    ∀ x s, ok s → (mem x s = true ↔ In x s) := by
  intro x s H
  induction H with
  | ok_nil => simp [mem, In]
  | @ok_cons l h s BOUNDS BELOW OK IH =>
    simp only [mem, In]
    by_cases h1 : x < h
    · rw [if_pos h1, decide_eq_true_eq]
      constructor
      · intro h2; exact Or.inl ⟨h2, h1⟩
      · rintro (⟨h2, _⟩ | h2)
        · exact h2
        · have := BELOW x h2; omega
    · rw [if_neg h1, IH]
      constructor
      · intro h2; exact Or.inr h2
      · rintro (⟨_, h2⟩ | h2)
        · omega
        · exact h2

def contains (L H : Int) : t → Bool
  | Nil => false
  | Cons l h s' => (decide (H ≤ h) && decide (l ≤ L)) || contains L H s'

theorem contains_In :
    ∀ l0 h0, l0 < h0 → ∀ s, ok s →
    (contains l0 h0 s = true ↔ (∀ x, l0 ≤ x ∧ x < h0 → In x s)) := by
  intro l0 h0 H s Hok
  induction Hok with
  | ok_nil =>
    simp only [contains, In, Bool.false_eq_true, false_iff]
    intro h; exact h l0 ⟨Int.le_refl _, H⟩
  | @ok_cons l h s BOUNDS BELOW OK IH =>
    simp only [contains, In, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, IH]
    constructor
    · rintro (⟨h1, h2⟩ | h1)
      · intro x hx; exact Or.inl ⟨by omega, by omega⟩
      · intro x hx; exact Or.inr (h1 x hx)
    · intro h1
      by_cases e1 : h0 ≤ h
      · by_cases e2 : l ≤ l0
        · exact Or.inl ⟨e1, e2⟩
        · refine Or.inr (fun x hx => ?_)
          rcases h1 x hx with h2 | h2
          · exfalso
            rcases h1 l0 ⟨Int.le_refl _, H⟩ with h3 | h3
            · omega
            · have := BELOW l0 h3; omega
          · exact h2
      · refine Or.inr (fun x hx => ?_)
        rcases h1 x hx with h2 | h2
        · exfalso
          rcases h1 h ⟨by omega, by omega⟩ with h3 | h3
          · omega
          · have := BELOW h h3; omega
        · exact h2

def add (L H : Int) : t → t
  | Nil => Cons L H Nil
  | Cons l h s' =>
      if h < L then Cons l h (add L H s')
      else if H < l then Cons L H (Cons l h s')
      else add (min l L) (max h H) s'

theorem In_add :
    ∀ x s, ok s → ∀ l0 h0, (In x (add l0 h0 s) ↔ (l0 ≤ x ∧ x < h0) ∨ In x s) := by
  intro x s Hok
  induction Hok with
  | ok_nil => intro l0 h0; simp [add, In]
  | @ok_cons l h s BOUNDS BELOW OK IH =>
    intro l0 h0
    simp only [add]
    by_cases e1 : h < l0
    · simp only [e1, if_true, In, IH]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
    · by_cases e2 : h0 < l
      · simp only [e1, e2, if_true, if_false, In]
      · simp only [e1, e2, if_false, In, IH]
        constructor
        · rintro (h1 | h1)
          · by_cases hx : l0 ≤ x ∧ x < h0
            · exact Or.inl hx
            · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr h1)
        · rintro (h1 | h1 | h1)
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inr h1

theorem add_ok :
    ∀ s, ok s → ∀ l0 h0, l0 < h0 → ok (add l0 h0 s) := by
  intro s Hok
  induction Hok with
  | ok_nil =>
    intro l0 h0 H
    exact ok.ok_cons H (fun x h => by simp [In] at h) ok.ok_nil
  | @ok_cons l h s BOUNDS BELOW OK IH =>
    intro l0 h0 H
    simp only [add]
    by_cases e1 : h < l0
    · simp only [e1, if_true]
      refine ok.ok_cons BOUNDS (fun x hx => ?_) (IH l0 h0 H)
      rw [In_add x s OK] at hx
      rcases hx with hx | hx
      · omega
      · exact BELOW x hx
    · by_cases e2 : h0 < l
      · simp only [e1, e2, if_true, if_false]
        refine ok.ok_cons H (fun x hx => ?_) (ok.ok_cons BOUNDS BELOW OK)
        simp only [In] at hx
        rcases hx with hx | hx
        · omega
        · have := BELOW x hx; omega
      · simp only [e1, e2, if_false]
        exact IH _ _ (by omega)

def remove (L H : Int) : t → t
  | Nil => Nil
  | Cons l h s' =>
      if h < L then Cons l h (remove L H s')
      else if H < l then Cons l h s'
      else if l < L then
        if H < h then Cons l L (Cons H h s') else Cons l L (remove L H s')
      else
        if H < h then Cons H h s' else remove L H s'

theorem In_remove :
    ∀ x l0 h0 s, ok s →
    (In x (remove l0 h0 s) ↔ ¬(l0 ≤ x ∧ x < h0) ∧ In x s) := by
  intro x l0 h0 s Hok
  induction Hok with
  | ok_nil => simp [remove, In]
  | @ok_cons l h s BOUNDS BELOW OK IH =>
    simp only [remove]
    by_cases e1 : h < l0
    · simp only [e1, if_true, In, IH]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact ⟨by omega, Or.inl h1⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨h1, h2⟩
    · by_cases e2 : h0 < l
      · simp only [e1, e2, if_true, if_false, In]
        constructor
        · rintro (h1 | h1)
          · exact ⟨by omega, Or.inl h1⟩
          · have := BELOW x h1; exact ⟨by omega, Or.inr h1⟩
        · rintro ⟨_, h2⟩; exact h2
      · by_cases e3 : l < l0
        · by_cases e4 : h0 < h
          · simp only [e1, e2, e3, e4, if_true, if_false, In]
            constructor
            · rintro (h1 | h1 | h1)
              · exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
              · exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
              · have := BELOW x h1; exact ⟨by omega, Or.inr h1⟩
            · rintro ⟨h1, h2 | h2⟩
              · by_cases hx : x < l0
                · exact Or.inl ⟨by omega, hx⟩
                · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inr h2)
          · simp only [e1, e2, e3, e4, if_true, if_false, In, IH]
            constructor
            · rintro (h1 | ⟨h1, h2⟩)
              · exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
              · exact ⟨h1, Or.inr h2⟩
            · rintro ⟨h1, h2 | h2⟩
              · exact Or.inl ⟨by omega, by omega⟩
              · exact Or.inr ⟨h1, h2⟩
        · by_cases e4 : h0 < h
          · simp only [e1, e2, e3, e4, if_true, if_false, In]
            constructor
            · rintro (h1 | h1)
              · exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
              · have := BELOW x h1; exact ⟨by omega, Or.inr h1⟩
            · rintro ⟨h1, h2 | h2⟩
              · exact Or.inl ⟨by omega, by omega⟩
              · exact Or.inr h2
          · simp only [e1, e2, e3, e4, if_false, In, IH]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
            · rintro ⟨h1, h2 | h2⟩
              · omega
              · exact ⟨h1, h2⟩

theorem remove_ok :
    ∀ l0 h0, l0 < h0 → ∀ s, ok s → ok (remove l0 h0 s) := by
  intro l0 h0 H s Hok
  induction Hok with
  | ok_nil => exact ok.ok_nil
  | @ok_cons l h s BOUNDS BELOW OK IH =>
    simp only [remove]
    by_cases e1 : h < l0
    · simp only [e1, if_true]
      refine ok.ok_cons BOUNDS (fun x hx => BELOW x ?_) IH
      exact ((In_remove x l0 h0 s OK).mp hx).2
    · by_cases e2 : h0 < l
      · simp only [e1, e2, if_true, if_false]
        exact ok.ok_cons BOUNDS BELOW OK
      · by_cases e3 : l < l0
        · by_cases e4 : h0 < h
          · simp only [e1, e2, e3, e4, if_true, if_false]
            refine ok.ok_cons e3 (fun x hx => ?_) (ok.ok_cons e4 BELOW OK)
            simp only [In] at hx
            rcases hx with hx | hx
            · omega
            · have := BELOW x hx; omega
          · simp only [e1, e2, e3, e4, if_true, if_false]
            refine ok.ok_cons e3 (fun x hx => ?_) IH
            have := ((In_remove x l0 h0 s OK).mp hx).2
            have := BELOW x this; omega
        · by_cases e4 : h0 < h
          · simp only [e1, e2, e3, e4, if_true, if_false]
            exact ok.ok_cons e4 BELOW OK
          · simp only [e1, e2, e3, e4, if_false]
            exact IH

/-- Lean: Rocq's inner `let fix intr` (recursion on `s2` for a fixed `s1`) and the outer
recursion on `s1` are one definition by well-founded recursion on `(s1, s2)`, with the same
clauses (ADAPTATIONS.md). -/
def inter : t → t → t
  | Nil, _ => Nil
  | _, Nil => Nil
  | Cons l1 h1 s1', Cons l2 h2 s2' =>
      if h1 ≤ l2 then inter s1' (Cons l2 h2 s2')
      else if h2 ≤ l1 then inter (Cons l1 h1 s1') s2'
      else if l1 ≤ l2 then
        if h2 ≤ h1 then Cons l2 h2 (inter (Cons l1 h1 s1') s2')
        else Cons l2 h1 (inter s1' (Cons l2 h2 s2'))
      else
        if h1 ≤ h2 then Cons l1 h1 (inter s1' (Cons l2 h2 s2'))
        else Cons l1 h2 (inter (Cons l1 h1 s1') s2')

theorem In_inter :
    ∀ x s1, ok s1 → ∀ s2, ok s2 →
    (In x (inter s1 s2) ↔ In x s1 ∧ In x s2) := by
  intro x s1 H1
  induction H1 with
  | ok_nil => intro s2 _; cases s2 <;> simp [inter, In]
  | @ok_cons l h s BOUNDS BELOW OK IHok =>
    intro s2 H2
    induction H2 with
    | ok_nil => simp [inter, In]
    | @ok_cons l0 h0 s0 BOUNDS0 BELOW0 OK0 IHok0 =>
      have K : ok (Cons l0 h0 s0) := ok.ok_cons BOUNDS0 BELOW0 OK0
      rw [inter]
      by_cases e1 : h ≤ l0
      · simp only [e1, if_true, IHok _ K, In]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · exfalso; rcases h2 with h2 | h2
            · omega
            · have := BELOW0 x h2; omega
          · exact ⟨h1, h2⟩
      · by_cases e2 : h0 ≤ l
        · simp only [e1, e2, if_true, if_false, IHok0, In]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
          · rintro ⟨h1, h2 | h2⟩
            · exfalso; rcases h1 with h1 | h1
              · omega
              · have := BELOW x h1; omega
            · exact ⟨h1, h2⟩
        · by_cases e3 : l ≤ l0
          · by_cases e4 : h0 ≤ h
            · simp only [e1, e2, e3, e4, if_true, if_false, In, IHok0]
              constructor
              · rintro (h1 | ⟨h1, h2⟩)
                · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl h1⟩
                · exact ⟨h1, Or.inr h2⟩
              · rintro ⟨h1 | h1, h2 | h2⟩
                · exact Or.inl ⟨by omega, by omega⟩
                · exact Or.inr ⟨Or.inl h1, h2⟩
                · have := BELOW x h1; exfalso; omega
                · exact Or.inr ⟨Or.inr h1, h2⟩
            · simp only [e1, e2, e3, e4, if_true, if_false, In, IHok _ K]
              constructor
              · rintro (h1 | ⟨h1, h2⟩)
                · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
                · exact ⟨Or.inr h1, h2⟩
              · rintro ⟨h1 | h1, h2⟩
                · rcases h2 with h2 | h2
                  · exact Or.inl ⟨by omega, by omega⟩
                  · have := BELOW0 x h2; exfalso; omega
                · exact Or.inr ⟨h1, h2⟩
          · by_cases e4 : h ≤ h0
            · simp only [e1, e2, e3, e4, if_true, if_false, In, IHok _ K]
              constructor
              · rintro (h1 | ⟨h1, h2⟩)
                · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
                · exact ⟨Or.inr h1, h2⟩
              · rintro ⟨h1 | h1, h2⟩
                · rcases h2 with h2 | h2
                  · exact Or.inl ⟨by omega, by omega⟩
                  · have := BELOW0 x h2; exfalso; omega
                · exact Or.inr ⟨h1, h2⟩
            · simp only [e1, e2, e3, e4, if_false, In, IHok0]
              constructor
              · rintro (h1 | ⟨h1, h2⟩)
                · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
                · exact ⟨h1, Or.inr h2⟩
              · rintro ⟨h1 | h1, h2 | h2⟩
                · exact Or.inl ⟨by omega, by omega⟩
                · exact Or.inr ⟨Or.inl h1, h2⟩
                · have := BELOW x h1; exfalso; omega
                · exact Or.inr ⟨Or.inr h1, h2⟩

theorem inter_ok :
    ∀ s1, ok s1 → ∀ s2, ok s2 → ok (inter s1 s2) := by
  intro s1 H1
  induction H1 with
  | ok_nil => intro s2 _; cases s2 <;> simp only [inter] <;> exact ok.ok_nil
  | @ok_cons l h s BOUNDS BELOW OK IHok =>
    have K1 : ok (Cons l h s) := ok.ok_cons BOUNDS BELOW OK
    intro s2 H2
    induction H2 with
    | ok_nil => simp only [inter]; exact ok.ok_nil
    | @ok_cons l0 h0 s0 BOUNDS0 BELOW0 OK0 IHok0 =>
      have K : ok (Cons l0 h0 s0) := ok.ok_cons BOUNDS0 BELOW0 OK0
      rw [inter]
      by_cases e1 : h ≤ l0
      · simp only [e1, if_true]; exact IHok _ K
      · by_cases e2 : h0 ≤ l
        · simp only [e1, e2, if_true, if_false]; exact IHok0
        · by_cases e3 : l ≤ l0
          · by_cases e4 : h0 ≤ h
            · simp only [e1, e2, e3, e4, if_true, if_false]
              refine ok.ok_cons (by omega) (fun x hx => ?_) IHok0
              exact BELOW0 x ((In_inter x _ K1 _ OK0).mp hx).2
            · simp only [e1, e2, e3, e4, if_true, if_false]
              refine ok.ok_cons (by omega) (fun x hx => ?_) (IHok _ K)
              exact BELOW x ((In_inter x _ OK _ K).mp hx).1
          · by_cases e4 : h ≤ h0
            · simp only [e1, e2, e3, e4, if_true, if_false]
              refine ok.ok_cons (by omega) (fun x hx => ?_) (IHok _ K)
              exact BELOW x ((In_inter x _ OK _ K).mp hx).1
            · simp only [e1, e2, e3, e4, if_false]
              refine ok.ok_cons (by omega) (fun x hx => ?_) IHok0
              exact BELOW0 x ((In_inter x _ K1 _ OK0).mp hx).2

def union : t → t → t
  | Nil, s2 => s2
  | s1, Nil => s1
  | Cons l1 h1 s1', Cons l2 h2 s2' => add l1 h1 (add l2 h2 (union s1' s2'))

theorem In_ok_union :
    ∀ s1, ok s1 → ∀ s2, ok s2 →
    ok (union s1 s2) ∧ (∀ x, In x s1 ∨ In x s2 ↔ In x (union s1 s2)) := by
  intro s1 H1
  induction H1 with
  | ok_nil => intro s2 H2; cases s2 <;> simp only [union] <;> exact ⟨H2, by simp [In]⟩
  | @ok_cons l h s BOUNDS BELOW OK IHok =>
    intro s2 H2
    cases H2 with
    | ok_nil =>
      simp only [union]; exact ⟨ok.ok_cons BOUNDS BELOW OK, by simp [In]⟩
    | @ok_cons l0 h0 s0 BOUNDS0 BELOW0 OK0 =>
      have ⟨A, B⟩ := IHok s0 OK0
      simp only [union]
      refine ⟨add_ok _ (add_ok _ A _ _ BOUNDS0) _ _ BOUNDS, fun x => ?_⟩
      rw [In_add x _ (add_ok _ A _ _ BOUNDS0), In_add x _ A, ← B]
      simp only [In]
      constructor
      · rintro ((h1 | h1) | (h1 | h1))
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inr h1))
      · rintro (h1 | h1 | h1 | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h1)

def beq : t → t → Bool
  | Nil, Nil => true
  | Cons l1 h1 t1, Cons l2 h2 t2 => decide (l1 = l2) && decide (h1 = h2) && beq t1 t2
  | _, _ => false

theorem beq_spec :
    ∀ s1, ok s1 → ∀ s2, ok s2 →
    (beq s1 s2 = true ↔ (∀ x, In x s1 ↔ In x s2)) := by
  intro s1 H1
  induction H1 with
  | ok_nil =>
    intro s2 H2
    cases H2 with
    | ok_nil => simp [beq]
    | @ok_cons l h s BOUNDS _ _ =>
      simp only [beq, Bool.false_eq_true, false_iff]
      intro H0; exact ((H0 l).mpr (Or.inl ⟨Int.le_refl _, BOUNDS⟩)).elim
  | @ok_cons l h s BOUNDS BELOW OK IHok =>
    intro s2 H2
    cases H2 with
    | ok_nil =>
      simp only [beq, Bool.false_eq_true, false_iff]
      intro H0; exact ((H0 l).mp (Or.inl ⟨Int.le_refl _, BOUNDS⟩)).elim
    | @ok_cons l0 h0 s0 BOUNDS0 BELOW0 OK0 =>
      simp only [beq, Bool.and_eq_true, decide_eq_true_eq, IHok s0 OK0]
      constructor
      · rintro ⟨⟨e1, e2⟩, H3⟩ x
        subst e1 e2
        simp only [In, H3 x]
      · intro H1
        have hl : l = l0 := by
          by_cases e : l < l0
          · rcases (H1 l).mp (Or.inl ⟨Int.le_refl _, BOUNDS⟩) with h3 | h3
            · omega
            · have := BELOW0 l h3; omega
          · rcases (H1 l0).mpr (Or.inl ⟨Int.le_refl _, BOUNDS0⟩) with h3 | h3
            · omega
            · have := BELOW l0 h3; omega
        subst hl
        have hh : h = h0 := by
          by_cases e : h < h0
          · rcases (H1 h).mpr (Or.inl ⟨by omega, e⟩) with h3 | h3
            · omega
            · have := BELOW h h3; omega
          · by_cases e' : h0 < h
            · rcases (H1 h0).mp (Or.inl ⟨by omega, e'⟩) with h3 | h3
              · omega
              · have := BELOW0 h0 h3; omega
            · omega
        subst hh
        refine ⟨⟨rfl, rfl⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
        · rcases (H1 x).mp (Or.inr hx) with h3 | h3
          · have := BELOW x hx; omega
          · exact h3
        · rcases (H1 x).mpr (Or.inr hx) with h3 | h3
          · have := BELOW0 x hx; omega
          · exact h3

end R

/-! Exported interface, wrapping the `ok` invariant in a dependent type. -/

abbrev t := { r : R.t // R.ok r }

def In (x : Int) (s : t) := R.In x s.1

def empty : t := ⟨R.Nil, R.ok.ok_nil⟩

theorem In_empty : ∀ x, ¬(In x empty) := by
  intro x; simp [In, empty, R.In]

def interval (l h : Int) : t :=
  if H : l < h then ⟨R.Cons l h R.Nil, R.ok.ok_cons H (fun x h => by simp [R.In] at h) R.ok.ok_nil⟩
  else ⟨R.Nil, R.ok.ok_nil⟩

theorem In_interval : ∀ x l h, In x (interval l h) ↔ l ≤ x ∧ x < h := by
  intro x l h
  unfold In interval
  by_cases H : l < h
  · simp [H, R.In]
  · simp only [H, dite_false, R.In, false_iff]; omega

def add (l h : Int) (s : t) : t :=
  if H : l < h then ⟨R.add l h s.1, R.add_ok _ s.2 _ _ H⟩ else s

theorem In_add : ∀ x l h s, In x (add l h s) ↔ (l ≤ x ∧ x < h) ∨ In x s := by
  intro x l h s
  unfold add In
  by_cases H : l < h
  · rw [dif_pos H]; exact R.In_add x s.1 s.2 l h
  · rw [dif_neg H]
    constructor
    · exact Or.inr
    · rintro (h1 | h1)
      · omega
      · exact h1

def remove (l h : Int) (s : t) : t :=
  if H : l < h then ⟨R.remove l h s.1, R.remove_ok l h H _ s.2⟩ else s

theorem In_remove : ∀ x l h s, In x (remove l h s) ↔ ¬(l ≤ x ∧ x < h) ∧ In x s := by
  intro x l h s
  unfold remove In
  by_cases H : l < h
  · rw [dif_pos H]; exact R.In_remove x l h s.1 s.2
  · rw [dif_neg H]
    constructor
    · intro h1; exact ⟨by omega, h1⟩
    · exact fun h1 => h1.2

def inter (s1 s2 : t) : t := ⟨R.inter s1.1 s2.1, R.inter_ok _ s1.2 _ s2.2⟩

theorem In_inter : ∀ x s1 s2, In x (inter s1 s2) ↔ In x s1 ∧ In x s2 := by
  intro x s1 s2
  exact R.In_inter x _ s1.2 _ s2.2

def union (s1 s2 : t) : t := ⟨R.union s1.1 s2.1, (R.In_ok_union _ s1.2 _ s2.2).1⟩

theorem In_union : ∀ x s1 s2, In x (union s1 s2) ↔ In x s1 ∨ In x s2 := by
  intro x s1 s2
  exact ((R.In_ok_union _ s1.2 _ s2.2).2 x).symm

def mem (x : Int) (s : t) := R.mem x s.1

theorem mem_spec : ∀ x s, mem x s = true ↔ In x s := by
  intro x s
  exact R.mem_In x s.1 s.2

def contains (l h : Int) (s : t) :=
  if l < h then R.contains l h s.1 else true

theorem contains_spec :
    ∀ l h s, contains l h s = true ↔ (∀ x, l ≤ x ∧ x < h → In x s) := by
  intro l h s
  unfold contains
  by_cases H : l < h
  · rw [if_pos H]; exact R.contains_In l h H s.1 s.2
  · rw [if_neg H]; simp only [true_iff]
    intro x hx; omega

def beq (s1 s2 : t) : Bool := R.beq s1.1 s2.1

theorem beq_spec :
    ∀ s1 s2, beq s1 s2 = true ↔ (∀ x, In x s1 ↔ In x s2) := by
  intro s1 s2
  exact R.beq_spec _ s1.2 _ s2.2

end ISet

end CompCert.IntvSets

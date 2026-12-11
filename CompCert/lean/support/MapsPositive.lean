-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lib.Maps

/-!
# `PTree` and `positive = Nat` (Lean-only)

No Rocq counterpart: `positive` is `Nat`, so the trees treat the non-key `0` as absent; the
lemmas below state it (`get_zero`, `get_pos`, `elements_keys_pos`) for the positivity proofs
(CONVENTIONS P3).
-/

namespace CompCert
namespace PTree

open Maps

variable {A : Type}

/-! ## Positivity of the keys -/

/-- The key `0` is never present: it is not a `positive`. -/
theorem get_zero (m : PTree A) : PTree.get 0 m = none := by
  cases m <;> simp [PTree.get]

/-- Anything `get` finds sits at a genuine `positive` key. -/
theorem get_pos {i : positive} {m : PTree A} {v : A} : PTree.get i m = some v → 1 ≤ i := by
  intro h
  by_cases h0 : i = 0
  · subst h0; rw [get_zero] at h; exact absurd h (by simp)
  · exact Nat.pos_of_ne_zero h0

/-- Keys in `elements` are genuine `positive`s: `0` never occurs. -/
theorem elements_keys_pos (m : PTree A) (i : positive) (v : A) :
    (i, v) ∈ PTree.elements m → 1 ≤ i := fun h => get_pos (Maps.PTree.elements_complete m i v h)

end PTree
end CompCert

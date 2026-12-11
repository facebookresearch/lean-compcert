/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, Collège de France and Inria Paris            -/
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
import CompCert.lean.support.MirrorAlias

-- Lean port of CompCert 3.17 lib/Zbits.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Zbits

/-! Additional operations and proofs about binary integers,
    on top of the ZArith standard library. -/

-- Rocq: From Coq Require Import Psatz Zquot.
-- Rocq: Require Import Coqlib.
open CompCert.Coqlib

-- Lean: the standard-library bit operations `Z.testbit`, `Z.land`, ... are in Coqlib's
-- standard-library block (P7); `open Coqlib` makes them `Z.testbit`, ... here.

/-! ## Modulo arithmetic -/

/-! We define and state properties of equality and arithmetic modulo a
  positive integer. -/

section EQ_MODULO

variable (modul : Int)

variable (modul_pos : modul > 0)

def eqmod (x y : Int) : Prop := ∃ k, x = k * modul + y

theorem eqmod_refl : ∀ x, eqmod modul x x := fun x => ⟨0, by simp⟩

theorem eqmod_refl2 : ∀ x y, x = y → eqmod modul x y := by
  intro x y h; subst h; exact eqmod_refl modul x

theorem eqmod_sym : ∀ x y, eqmod modul x y → eqmod modul y x := by
  intro x y ⟨k, hk⟩; exact ⟨-k, by rw [hk, Int.neg_mul]; omega⟩

theorem eqmod_trans : ∀ x y z, eqmod modul x y → eqmod modul y z → eqmod modul x z := by
  intro x y z ⟨k1, h1⟩ ⟨k2, h2⟩; exact ⟨k1 + k2, by rw [h1, h2, Int.add_mul]; omega⟩

theorem eqmod_small_eq :
    ∀ x y, eqmod modul x y → 0 ≤ x ∧ x < modul → 0 ≤ y ∧ y < modul → x = y := by
  intro x y ⟨k, hk⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
  by_cases hk0 : k = 0
  · subst hk0; simpa using hk
  · exfalso
    rcases Int.lt_or_gt_of_ne hk0 with hneg | hpos
    · have : k * modul ≤ -1 * modul := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · have : 1 * modul ≤ k * modul := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega

include modul_pos in
set_option linter.unusedSectionVars false in
theorem eqmod_mod_eq :
    ∀ x y, eqmod modul x y → zmod x modul = zmod y modul := by
  intro x y ⟨k, hk⟩; subst hk
  rw [Int.add_comm, Int.mul_comm]; exact Int.add_mul_fmod_self_left y modul k

include modul_pos in
set_option linter.unusedSectionVars false in
theorem eqmod_mod :
    ∀ x, eqmod modul x (zmod x modul) := by
  intro x; exact ⟨zdiv x modul, (Int.fdiv_mul_add_fmod x modul).symm⟩

theorem eqmod_add :
    ∀ a b c d, eqmod modul a b → eqmod modul c d → eqmod modul (a + c) (b + d) := by
  intro a b c d ⟨k1, h1⟩ ⟨k2, h2⟩; exact ⟨k1 + k2, by rw [h1, h2, Int.add_mul]; omega⟩

theorem eqmod_neg :
    ∀ x y, eqmod modul x y → eqmod modul (-x) (-y) := by
  intro x y ⟨k, hk⟩; exact ⟨-k, by rw [hk, Int.neg_mul]; omega⟩

theorem eqmod_sub :
    ∀ a b c d, eqmod modul a b → eqmod modul c d → eqmod modul (a - c) (b - d) := by
  intro a b c d ⟨k1, h1⟩ ⟨k2, h2⟩; exact ⟨k1 - k2, by rw [h1, h2, Int.sub_mul]; omega⟩

theorem eqmod_mult :
    ∀ a b c d, eqmod modul a c → eqmod modul b d → eqmod modul (a * b) (c * d) := by
  intro a b c d ⟨k1, h1⟩ ⟨k2, h2⟩
  refine ⟨k1 * k2 * modul + c * k2 + k1 * d, ?_⟩
  subst h1; subst h2
  simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

end EQ_MODULO

theorem eqmod_divides :
    ∀ n m x y, eqmod n x y → m ∣ n → eqmod m x y := by
  intro n m x y ⟨k1, h1⟩ ⟨k2, h2⟩
  exact ⟨k1 * k2, by rw [h1, h2, Int.mul_assoc, Int.mul_comm m k2]⟩

/-! ## Fast normalization modulo `2^n` -/

-- Lean: `positive` is `Nat` (ADAPTATIONS.md): `xH` is `1`, `xO q` is `2 * q`, `xI q` is `2 * q + 1`.
def P_mod_two_p (p : Nat) (n : Nat) : Int :=
  match n with
  | 0 => 0
  | m + 1 =>
      if p = 1 then 1
      else if p % 2 = 0 then 2 * P_mod_two_p (p / 2) m
      else 2 * P_mod_two_p (p / 2) m + 1

-- Lean: `Zpos p` is `Int.ofNat p` with `p ≥ 1`, `Zneg p` is `Int.negSucc (p - 1)`.
def Z_mod_two_p (x : Int) (n : Nat) : Int :=
  match x with
  | .ofNat 0 => 0
  | .ofNat p => P_mod_two_p p n
  | .negSucc q =>
      let r := P_mod_two_p (q + 1) n
      if r = 0 then 0 else two_power_nat n - r

theorem P_mod_two_p_range :
    ∀ n p, 0 ≤ P_mod_two_p p n ∧ P_mod_two_p p n < two_power_nat n := by
  intro n
  induction n with
  | zero => intro p; simp [P_mod_two_p, two_power_nat]
  | succ m ih =>
    intro p
    have h := ih (p / 2)
    have hp : two_power_nat (m + 1) = 2 * two_power_nat m := by
      simp [two_power_nat, Int.pow_succ, Int.mul_comm]
    have hpos : 0 < two_power_nat m := Int.pow_pos (by decide)
    simp only [P_mod_two_p, hp]
    split
    · omega
    · split <;> omega

theorem P_mod_two_p_eq :
    ∀ n p, P_mod_two_p p n = zmod (p : Int) (two_power_nat n) := by
  have key : ∀ n (p : Nat), ∃ y, (p : Int) = y * two_power_nat n + P_mod_two_p p n := by
    intro n
    induction n with
    | zero => intro p; exact ⟨p, by simp [P_mod_two_p, two_power_nat]⟩
    | succ m ih =>
      intro p
      obtain ⟨y, hy⟩ := ih (p / 2)
      have hp : two_power_nat (m + 1) = 2 * two_power_nat m := by
        simp [two_power_nat, Int.pow_succ, Int.mul_comm]
      simp only [P_mod_two_p, hp]
      split
      · rename_i h1; subst h1; exact ⟨0, by simp⟩
      · have hdiv : (p : Int) = 2 * ((p / 2 : Nat) : Int) + ((p % 2 : Nat) : Int) := by omega
        split
        · rename_i _ h2
          refine ⟨y, ?_⟩
          have hm : y * (2 * two_power_nat m) = 2 * (y * two_power_nat m) := Int.mul_left_comm _ _ _
          rw [hdiv, hy, hm, h2]; omega
        · rename_i _ h2
          have h2' : p % 2 = 1 := by omega
          refine ⟨y, ?_⟩
          have hm : y * (2 * two_power_nat m) = 2 * (y * two_power_nat m) := Int.mul_left_comm _ _ _
          rw [hdiv, hy, hm, h2']; omega
  intro n p
  obtain ⟨y, hy⟩ := key n p
  have hr := P_mod_two_p_range n p
  have hpos : 0 < two_power_nat n := Int.pow_pos (by decide)
  rw [zmod, Int.fmod_eq_emod_of_nonneg _ (by omega)]
  have := (Int.ediv_emod_unique (a := (p : Int)) (b := two_power_nat n) (r := P_mod_two_p p n) (q := y) hpos).mpr
    ⟨by rw [hy]; simp [Int.mul_comm]; omega, hr.1, hr.2⟩
  exact this.2.symm

theorem Z_mod_two_p_range :
    ∀ n x, 0 ≤ Z_mod_two_p x n ∧ Z_mod_two_p x n < two_power_nat n := by
  intro n x
  have hpos : 0 < two_power_nat n := Int.pow_pos (by decide)
  unfold Z_mod_two_p
  split
  · omega
  · exact P_mod_two_p_range n _
  · rename_i q
    have := P_mod_two_p_range n (q + 1)
    simp only
    split <;> omega

theorem Z_mod_two_p_eq :
    ∀ n x, Z_mod_two_p x n = zmod x (two_power_nat n) := by
  intro n x
  have hpos : 0 < two_power_nat n := Int.pow_pos (by decide)
  unfold Z_mod_two_p
  split
  · simp [zmod]
  · rename_i p _; exact P_mod_two_p_eq n p
  · rename_i q
    have hr := P_mod_two_p_range n (q + 1)
    have he := P_mod_two_p_eq n (q + 1)
    rw [zmod, Int.fmod_eq_emod_of_nonneg _ (by omega)] at he ⊢
    simp only
    have hk := Int.emod_add_mul_ediv (((q + 1 : Nat)) : Int) (two_power_nat n)
    rw [← he] at hk
    generalize P_mod_two_p (q + 1) n = r at hr hk ⊢
    generalize (((q + 1 : Nat)) : Int) / two_power_nat n = k at hk
    have hx : Int.negSucc q = -(((q + 1 : Nat)) : Int) := by rw [Int.negSucc_eq]; omega
    rw [hx]
    split
    · rename_i h0
      have := (Int.ediv_emod_unique (a := -(((q + 1 : Nat)) : Int)) (b := two_power_nat n) (r := 0) (q := -k) hpos).mpr
        ⟨by rw [← hk, h0]; simp [Int.mul_neg], by omega, hpos⟩
      exact this.2.symm
    · rename_i h0
      have := (Int.ediv_emod_unique (a := -(((q + 1 : Nat)) : Int)) (b := two_power_nat n) (r := two_power_nat n - r) (q := -k - 1) hpos).mpr
        ⟨by rw [← hk]; simp [Int.mul_sub, Int.mul_neg]; omega, by omega, by omega⟩
      exact this.2.symm

/-! ## Bit-level operations and properties -/

/-- Shift `x` left by one and insert `b` as the low bit of the result. -/

def Zshiftin (b : Bool) (x : Int) : Int :=
  if b then 2 * x + 1 else 2 * x

theorem Ztestbit_0 : ∀ n, Z.testbit 0 n = false := Z.testbit_0_l

theorem Ztestbit_1 : ∀ n, Z.testbit 1 n = decide (n = 0) := by
  intro n
  by_cases hn : n < 0
  · rw [Z.testbit_neg_r _ _ hn]; simp; omega
  · rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, Z.testbit_ofNat _ _ (by omega)]
    by_cases h0 : n = 0
    · subst h0; rfl
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [h0]

theorem Ztestbit_m1 : ∀ n, 0 ≤ n → Z.testbit (-1) n = true := by
  intro n hn
  rw [show (-1 : Int) = Int.negSucc 0 from rfl, Z.testbit_negSucc _ _ hn]; simp

theorem Zshiftin_spec :
    ∀ b x, Zshiftin b x = 2 * x + (if b then 1 else 0) := by
  intro b x; cases b <;> simp [Zshiftin]

theorem Zshiftin_inj :
    ∀ b1 x1 b2 x2,
    Zshiftin b1 x1 = Zshiftin b2 x2 → b1 = b2 ∧ x1 = x2 := by
  intro b1 x1 b2 x2 h
  cases b1 <;> cases b2 <;> simp only [Zshiftin, Bool.false_eq_true, ↓reduceIte] at h <;>
    first | (exact ⟨rfl, by omega⟩) | omega

theorem Zdecomp :
    ∀ x, x = Zshiftin (Z.odd x) (Z.div2 x) := by
  intro x
  rw [Zshiftin_spec, Z.odd_spec, Z.div2, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  have := Int.emod_add_mul_ediv x 2
  by_cases h : x % 2 = 1 <;> simp [h] <;> omega

theorem Ztestbit_shiftin :
    ∀ b x n,
    0 ≤ n →
    Z.testbit (Zshiftin b x) n = if n = 0 then b else Z.testbit x (n - 1) := by
  intro b x n hn
  split
  · rename_i h; subst h
    rw [Z.testbit_zero, Zshiftin_spec, Z.odd_spec]
    cases b <;> simp <;> omega
  · rename_i h
    rw [show n = (n - 1) + 1 by omega, Z.testbit_succ _ _ (by omega)]
    rw [show n - 1 + 1 - 1 = n - 1 by omega]
    congr 1
    rw [Z.div2, Int.fdiv_eq_ediv_of_nonneg _ (by decide), Zshiftin_spec]
    cases b <;> simp <;> omega

theorem Ztestbit_shiftin_base :
    ∀ b x, Z.testbit (Zshiftin b x) 0 = b := by
  intro b x; rw [Ztestbit_shiftin _ _ _ (by omega)]; rfl

theorem Ztestbit_shiftin_succ :
    ∀ b x n, 0 ≤ n → Z.testbit (Zshiftin b x) (n + 1) = Z.testbit x n := by
  intro b x n hn; rw [Ztestbit_shiftin _ _ _ (by omega)]; simp; omega

theorem Zshiftin_ind :
    ∀ (P : Int → Prop),
    P 0 →
    (∀ b x, 0 ≤ x → P x → P (Zshiftin b x)) →
    ∀ x, 0 ≤ x → P x := by
  intro P h0 hs x hx
  have key : ∀ n : Nat, ∀ x : Int, 0 ≤ x → x.toNat ≤ n → P x := by
    intro n
    induction n with
    | zero => intro x hx hle; rw [show x = 0 by omega]; exact h0
    | succ n ih =>
      intro x hx hle
      by_cases hz : x = 0
      · rw [hz]; exact h0
      rw [Zdecomp x]
      have hd : 0 ≤ Z.div2 x := by
        rw [Z.div2, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega
      apply hs _ _ hd
      apply ih _ hd
      rw [Z.div2, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega
  exact key x.toNat x hx (Nat.le_refl _)

theorem Zshiftin_pos_ind :
    ∀ (P : Int → Prop),
    P 1 →
    (∀ b x, 0 < x → P x → P (Zshiftin b x)) →
    ∀ x, 0 < x → P x := by
  intro P h1 hs x hx
  have key : ∀ n : Nat, ∀ x : Int, 0 < x → x.toNat ≤ n → P x := by
    intro n
    induction n with
    | zero => intro x hx hle; omega
    | succ n ih =>
      intro x hx hle
      by_cases h1' : x = 1
      · rw [h1']; exact h1
      rw [Zdecomp x]
      have hd : 0 < Z.div2 x := by
        rw [Z.div2, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega
      apply hs _ _ hd
      apply ih _ hd
      rw [Z.div2, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega
  exact key x.toNat x hx (Nat.le_refl _)

/-! ## Bit-wise decomposition (`Z.testbit`) -/

theorem Ztestbit_eq :
    ∀ n x, 0 ≤ n →
    Z.testbit x n = if n = 0 then Z.odd x else Z.testbit (Z.div2 x) (n - 1) := by
  intro n x hn
  split
  · rename_i h; subst h; exact Z.testbit_zero x
  · rw [show n = (n - 1) + 1 by omega, Z.testbit_succ _ _ (by omega)]; congr 1; omega

theorem Ztestbit_base :
    ∀ x, Z.testbit x 0 = Z.odd x := Z.testbit_zero

theorem Ztestbit_succ :
    ∀ n x, 0 ≤ n → Z.testbit x (n + 1) = Z.testbit (Z.div2 x) n := by
  intro n x hn; exact Z.testbit_succ x n hn

theorem eqmod_same_bits :
    ∀ (n : Nat) x y,
    (∀ i, 0 ≤ i ∧ i < (n : Int) → Z.testbit x i = Z.testbit y i) →
    eqmod (two_power_nat n) x y := by
  intro n x y h
  have hpos : 0 < two_power_nat n := Int.pow_pos (by decide)
  have hm : x % two_power_nat n = y % two_power_nat n := by
    apply Z.bits_inj'; intro i hi
    simp only [two_power_nat]
    rw [Z.testbit_emod_two_pow _ _ _ hi, Z.testbit_emod_two_pow _ _ _ hi]
    by_cases hin : i < n
    · rw [h i ⟨hi, hin⟩]
    · simp [hin]
  refine ⟨x / two_power_nat n - y / two_power_nat n, ?_⟩
  have h1 := Int.emod_add_mul_ediv x (two_power_nat n)
  have h2 := Int.emod_add_mul_ediv y (two_power_nat n)
  rw [Int.sub_mul, Int.mul_comm (x / _), Int.mul_comm (y / _)]
  omega

theorem same_bits_eqmod :
    ∀ (n : Nat) x y i,
    eqmod (two_power_nat n) x y → 0 ≤ i ∧ i < (n : Int) →
    Z.testbit x i = Z.testbit y i := by
  intro n x y i ⟨k, hk⟩ ⟨hi, hin⟩
  have hm : x % two_power_nat n = y % two_power_nat n := by
    rw [hk, Int.add_comm, Int.add_mul_emod_self_right]
  have h1 := Z.testbit_emod_two_pow x n i hi
  have h2 := Z.testbit_emod_two_pow y n i hi
  simp only [two_power_nat] at hm
  rw [hm] at h1
  rw [h1] at h2
  simpa [hin] using h2

theorem equal_same_bits :
    ∀ x y,
    (∀ i, 0 ≤ i → Z.testbit x i = Z.testbit y i) →
    x = y := Z.bits_inj'

theorem Z_one_complement :
    ∀ i, 0 ≤ i →
    ∀ x, Z.testbit (-x - 1) i = !(Z.testbit x i) := by
  intro i hi x; exact Z.testbit_lnot x i hi

theorem Ztestbit_above :
    ∀ (n : Nat) x i,
    0 ≤ x ∧ x < two_power_nat n →
    i ≥ (n : Int) →
    Z.testbit x i = false := by
  intro n x i ⟨h1, h2⟩ hi
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  rw [Z.testbit_ofNat _ _ (by omega)]
  apply Nat.testBit_lt_two_pow
  have : m < 2 ^ n := by simp [two_power_nat] at h2; exact_mod_cast h2
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))

theorem Ztestbit_above_neg :
    ∀ (n : Nat) x i,
    -two_power_nat n ≤ x ∧ x < 0 →
    i ≥ (n : Int) →
    Z.testbit x i = true := by
  intro n x i ⟨h1, h2⟩ hi
  have := Z_one_complement i (by omega) (-x - 1)
  rw [show -(-x - 1) - 1 = x by omega] at this
  rw [this, Ztestbit_above n (-x - 1) i ⟨by omega, by omega⟩ hi]; rfl

theorem Zsign_bit :
    ∀ (n : Nat) x,
    0 ≤ x ∧ x < two_power_nat (n + 1) →
    Z.testbit x (n : Int) = if x < two_power_nat n then false else true := by
  intro n x ⟨h1, h2⟩
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  rw [Z.testbit_ofNat _ _ (by omega), Int.toNat_natCast, Nat.testBit_eq_decide_div_mod_eq]
  have hp : (two_power_nat n) = ((2 ^ n : Nat) : Int) := by simp [two_power_nat]
  have hp1 : (two_power_nat (n + 1)) = ((2 ^ (n + 1) : Nat) : Int) := by simp [two_power_nat]
  rw [hp1] at h2; rw [hp]
  have h2' : m < 2 ^ n * 2 := by rw [← Nat.pow_succ]; exact_mod_cast h2
  have hpos := Nat.two_pow_pos n
  split
  · rename_i hlt
    have : m < 2 ^ n := by exact_mod_cast hlt
    rw [Nat.div_eq_of_lt this]; rfl
  · rename_i hge
    have : 2 ^ n ≤ m := by omega
    rw [show m / 2 ^ n = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]; rfl

theorem Ztestbit_le :
    ∀ x y,
    0 ≤ y →
    (∀ i, 0 ≤ i → Z.testbit x i = true → Z.testbit y i = true) →
    x ≤ y := by
  intro x y hy h
  by_cases hx : x < 0
  · omega
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.mp hx)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  have : m ≤ n := by
    apply Nat.le_of_testBit; intro i hi
    have := h i (by omega)
    rw [Z.testbit_ofNat _ _ (by omega), Z.testbit_ofNat _ _ (by omega), Int.toNat_natCast] at this
    exact this hi
  omega

theorem Ztestbit_mod_two_p :
    ∀ n x i,
    0 ≤ n → 0 ≤ i →
    Z.testbit (zmod x (two_p n)) i = if i < n then Z.testbit x i else false := by
  intro n x i hn hi
  have htp : two_p n = (2 : Int) ^ n.toNat := by simp [two_p, Int.not_lt.mpr hn]
  rw [zmod, htp, Int.fmod_eq_emod_of_nonneg _ (Int.pow_nonneg (by decide)),
    Z.testbit_emod_two_pow _ _ _ hi, Int.toNat_of_nonneg hn]
  by_cases hin : i < n <;> simp [hin]

theorem Ztestbit_two_p_m1 :
    ∀ n i, 0 ≤ n → 0 ≤ i →
    Z.testbit (two_p n - 1) i = if i < n then true else false := by
  intro n i hn hi
  have htp : two_p n = (2 : Int) ^ n.toNat := by simp [two_p, Int.not_lt.mpr hn]
  have hm : two_p n - 1 = zmod (-1) (two_p n) := by
    rw [zmod, htp, Int.fmod_eq_emod_of_nonneg _ (Int.pow_nonneg (by decide))]
    have hpos := Z.two_pow_pos' n.toNat
    have := (Int.ediv_emod_unique (a := -1) (b := (2 : Int) ^ n.toNat) (r := (2 : Int) ^ n.toNat - 1) (q := -1) hpos).mpr
      ⟨by omega, by omega, by omega⟩
    exact this.2.symm
  rw [hm, Ztestbit_mod_two_p _ _ _ hn hi, Ztestbit_m1 _ hi]

theorem Ztestbit_neg_two_p :
    ∀ n i, 0 ≤ n → 0 ≤ i →
    Z.testbit (- (two_p n)) i = if i < n then false else true := by
  intro n i hn hi
  have := Z_one_complement i hi (two_p n - 1)
  rw [show -(two_p n - 1) - 1 = -(two_p n) by omega, Ztestbit_two_p_m1 _ _ hn hi] at this
  rw [this]; split <;> rfl

theorem Z_add_is_or :
    ∀ i, 0 ≤ i →
    ∀ x y,
    (∀ j, 0 ≤ j ∧ j ≤ i → (Z.testbit x j && Z.testbit y j) = false) →
    Z.testbit (x + y) i = (Z.testbit x i || Z.testbit y i) := by
  intro i hi
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  clear hi
  induction k with
  | zero =>
    intro x y h
    have h0 := h 0 ⟨by omega, by omega⟩
    simp only [Int.natCast_zero, Z.testbit_zero, Z.odd_spec] at h0 ⊢
    rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h0
    omega
  | succ k ih =>
    intro x y h
    have h0 := h 0 ⟨by omega, by omega⟩
    simp only [Z.testbit_zero, Z.odd_spec, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h0
    have hs : Z.div2 (x + y) = Z.div2 x + Z.div2 y := by
      simp only [Z.div2, Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0 : Int) ≤ 2)]
      omega
    rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, Z.testbit_succ _ _ (by omega),
      Z.testbit_succ _ _ (by omega), Z.testbit_succ _ _ (by omega), hs]
    apply ih
    intro j ⟨hj1, hj2⟩
    have := h (j + 1) ⟨by omega, by omega⟩
    rwa [Z.testbit_succ _ _ hj1, Z.testbit_succ _ _ hj1] at this

/-! ## Zero and sign extensions -/

/-- In pseudo-code:
<<
    Fixpoint Zzero_ext (n: Z) (x: Z) : Z :=
      if zle n 0 then
        0
      else
        Zshiftin (Z.odd x) (Zzero_ext (Z.pred n) (Z.div2 x)).
    Fixpoint Zsign_ext (n: Z) (x: Z) : Z :=
      if zle n 1 then
        if Z.odd x then -1 else 0
      else
        Zshiftin (Z.odd x) (Zzero_ext (Z.pred n) (Z.div2 x)).
>>
  We encode this `nat`-like recursion using the `Z.iter` iteration
  function, in order to make the `Zzero_ext` and `Zsign_ext`
  functions efficiently executable within Coq. -/

def Zzero_ext (n : Int) (x : Int) : Int :=
  Z.iter n
    (fun rec x => Zshiftin (Z.odd x) (rec (Z.div2 x)))
    (fun _ => 0)
    x

def Zsign_ext (n : Int) (x : Int) : Int :=
  Z.iter (n - 1)
    (fun rec x => Zshiftin (Z.odd x) (rec (Z.div2 x)))
    (fun x => if Z.odd x && decide (0 < n) then -1 else 0)
    x

theorem Ziter_base :
    ∀ {A : Type} n (f : A → A) x, n ≤ 0 → Z.iter n f x = x := by
  intro A n f x hn; simp [Z.iter, show n.toNat = 0 by omega, Nat.repeat]

theorem Ziter_succ :
    ∀ {A : Type} n (f : A → A) x,
    0 ≤ n → Z.iter (n + 1) f x = f (Z.iter n f x) := by
  intro A n f x hn; simp [Z.iter, show (n + 1).toNat = n.toNat + 1 by omega, Nat.repeat]

theorem Znatlike_ind :
    ∀ (P : Int → Prop),
    (∀ n, n ≤ 0 → P n) →
    (∀ n, 0 ≤ n → P n → P (n + 1)) →
    ∀ n, P n := by
  intro P hb hs n
  by_cases hn : n ≤ 0
  · exact hb n hn
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  clear hn
  induction k with
  | zero => exact hb 0 (by omega)
  | succ k ih => exact hs k (by omega) ih

theorem Zzero_ext_spec :
    ∀ n x i, 0 ≤ i →
    Z.testbit (Zzero_ext n x) i = if i < n then Z.testbit x i else false := by
  intro n
  refine Znatlike_ind (fun n => ∀ x i, 0 ≤ i →
    Z.testbit (Zzero_ext n x) i = if i < n then Z.testbit x i else false) ?_ ?_ n
  · intro n hn x i hi
    rw [Zzero_ext, Ziter_base _ _ _ hn, Ztestbit_0, if_neg (by omega)]
  · intro n hn ih x i hi
    rw [Zzero_ext, Ziter_succ _ _ _ hn]
    show Z.testbit (Zshiftin (Z.odd x) (Zzero_ext n (Z.div2 x))) i = _
    rw [Ztestbit_shiftin _ _ _ hi, Ztestbit_eq i x hi]
    by_cases h0 : i = 0
    · simp [h0, show (0 : Int) < n + 1 by omega]
    · rw [if_neg h0, if_neg h0, ih _ _ (by omega)]
      by_cases hlt : i - 1 < n
      · simp [hlt, show i < n + 1 by omega]
      · simp [hlt, show ¬ i < n + 1 by omega]

theorem Zsign_ext_spec :
    ∀ n x i, 0 ≤ i →
    Z.testbit (Zsign_ext n x) i = Z.testbit x (if i < n then i else n - 1) := by
  intro n x i hi
  by_cases hn : n ≤ 0
  · have h1 : Zsign_ext n x = 0 := by
      rw [Zsign_ext, Ziter_base _ _ _ (by omega)]
      have : decide (0 < n) = false := by simp; omega
      simp [this]
    rw [h1, Ztestbit_0, if_neg (by omega), Z.testbit_neg_r _ _ (by omega)]
  -- `n ≥ 1`: induction on `m = n - 1`
  have key : ∀ m : Nat, ∀ x i, 0 ≤ i →
      Z.testbit (Z.iter (m : Int) (fun (rec : Int → Int) x => Zshiftin (Z.odd x) (rec (Z.div2 x)))
        (fun x => if Z.odd x && decide (0 < n) then -1 else 0) x) i
      = Z.testbit x (if i < (m : Int) + 1 then i else m) := by
    intro m
    induction m with
    | zero =>
      intro x i hi
      rw [Ziter_base _ _ _ (by omega)]
      simp only [show decide (0 < n) = true by simp; omega, Bool.and_true]
      rw [show (if i < ((0 : Nat) : Int) + 1 then i else ((0 : Nat) : Int)) = 0 by split <;> omega,
        Ztestbit_base]
      cases h : Z.odd x
      · simp [Ztestbit_0]
      · simp [Ztestbit_m1 _ hi]
    | succ m ih =>
      intro x i hi
      rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega, Ziter_succ _ _ _ (by omega)]
      rw [Ztestbit_shiftin _ _ _ hi]
      by_cases h0 : i = 0
      · subst h0; rw [if_pos rfl, if_pos (by omega), Ztestbit_base]
      · rw [if_neg h0, ih _ _ (by omega)]
        rw [show (if i < (m : Int) + 1 + 1 then i else (m : Int) + 1)
              = (if i - 1 < (m : Int) + 1 then i - 1 else (m : Int)) + 1 by split <;> split <;> omega]
        rw [Ztestbit_succ _ _ (by split <;> omega)]
  have := key (n - 1).toNat x i hi
  rw [Int.toNat_of_nonneg (by omega)] at this
  rw [Zsign_ext, this]
  congr 1; split <;> split <;> omega

/-- `Zzero_ext n x` is `x modulo 2^n` -/

theorem Zzero_ext_mod :
    ∀ n x, 0 ≤ n → Zzero_ext n x = zmod x (two_p n) := by
  intro n x hn
  apply equal_same_bits; intro i hi
  rw [Zzero_ext_spec _ _ _ hi, Ztestbit_mod_two_p _ _ _ hn hi]

/-- `Zzero_ext n x` is the unique integer congruent to `x` modulo `2^n` in the range `0...2^n-1`. -/

theorem Zzero_ext_range :
    ∀ n x, 0 ≤ n → 0 ≤ Zzero_ext n x ∧ Zzero_ext n x < two_p n := by
  intro n x hn
  have htp : 0 < two_p n := by simp [two_p, Int.not_lt.mpr hn]; exact Int.pow_pos (by decide)
  rw [Zzero_ext_mod _ _ hn, zmod, Int.fmod_eq_emod_of_nonneg _ (by omega)]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ htp⟩

theorem eqmod_Zzero_ext :
    ∀ n x, 0 ≤ n → eqmod (two_p n) (Zzero_ext n x) x := by
  intro n x hn
  rw [Zzero_ext_mod _ _ hn]
  exact eqmod_sym _ _ _ (eqmod_mod _ (by simp [two_p, Int.not_lt.mpr hn]; exact Int.pow_pos (by decide)) x)

/-- Relation between `Zsign_ext n x` and (Zzero_ext n x] -/

theorem Zsign_ext_zero_ext :
    ∀ n, 0 ≤ n → ∀ x,
    Zsign_ext n x = Zzero_ext n x - (if Z.testbit x (n - 1) then two_p n else 0) := by
  intro n hn x
  have htp : two_p n = two_power_nat n.toNat := by simp [two_p, Int.not_lt.mpr hn, two_power_nat]
  have hz := Zzero_ext_range n x hn
  apply equal_same_bits; intro i hi
  rw [Zsign_ext_spec _ _ _ hi]
  by_cases hb : Z.testbit x (n - 1)
  · rw [if_pos hb]
    by_cases hin : i < n
    · rw [if_pos hin]
      have := same_bits_eqmod n.toNat (Zzero_ext n x - two_p n) (Zzero_ext n x) i
        ⟨-1, by rw [htp]; omega⟩ ⟨hi, by omega⟩
      rw [this, Zzero_ext_spec _ _ _ hi, if_pos hin]
    · rw [if_neg hin, hb]
      rw [Ztestbit_above_neg n.toNat _ i ⟨by rw [← htp]; omega, by omega⟩ (by omega)]
  · rw [if_neg hb, Int.sub_zero, Zzero_ext_spec _ _ _ hi]
    by_cases hin : i < n
    · simp [hin]
    · simp [hin, hb]

/-- `Zsign_ext n x` is the unique integer congruent to `x` modulo `2^n`
    in the range `-2^(n-1)...2^(n-1) - 1`. -/

theorem Zsign_ext_range :
    ∀ n x, 0 < n → -two_p (n - 1) ≤ Zsign_ext n x ∧ Zsign_ext n x < two_p (n - 1) := by
  intro n x hn
  have htp : two_p n = two_power_nat ((n - 1).toNat + 1) := by
    simp [two_p, Int.not_lt.mpr (show 0 ≤ n by omega), two_power_nat]; congr 1; omega
  have htp1 : two_p (n - 1) = two_power_nat (n - 1).toNat := by
    simp [two_p, Int.not_lt.mpr (show 0 ≤ n - 1 by omega), two_power_nat]
  have h2 : two_power_nat ((n - 1).toNat + 1) = 2 * two_power_nat (n - 1).toNat := by
    simp [two_power_nat, Int.pow_succ, Int.mul_comm]
  have hz := Zzero_ext_range n x (by omega)
  have hsb := Zsign_bit (n - 1).toNat (Zzero_ext n x) ⟨hz.1, by rw [← htp]; exact hz.2⟩
  rw [show (((n - 1).toNat : Nat) : Int) = n - 1 by omega, Zzero_ext_spec _ _ _ (by omega),
    if_pos (by omega)] at hsb
  rw [Zsign_ext_zero_ext _ (by omega)]
  rw [htp1]; rw [htp, h2] at hz
  split
  · rename_i hb; rw [hb] at hsb; split at hsb
    · contradiction
    · rw [htp, h2]; omega
  · rename_i hb; simp only [Bool.not_eq_true] at hb; rw [hb] at hsb; split at hsb
    · omega
    · contradiction

theorem eqmod_Zsign_ext :
    ∀ n x, 0 ≤ n →
    eqmod (two_p n) (Zsign_ext n x) x := by
  intro n x hn
  rw [Zsign_ext_zero_ext _ hn]
  apply eqmod_trans _ _ (Zzero_ext n x) _ _ (eqmod_Zzero_ext n x hn)
  split
  · exact ⟨-1, by omega⟩
  · exact ⟨0, by omega⟩

/-! ## Decomposition of a number as a sum of powers of two. -/

def Z_one_bits (n : Nat) (x : Int) (i : Int) : List Int :=
  match n with
  | 0 => []
  | m + 1 =>
      if Z.odd x
      then i :: Z_one_bits m (Z.div2 x) (i + 1)
      else Z_one_bits m (Z.div2 x) (i + 1)

def powerserie (l : List Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => two_p x + powerserie xs

theorem Z_one_bits_powerserie :
    ∀ (n : Nat) x, 0 ≤ x ∧ x < two_power_nat n → x = powerserie (Z_one_bits n x 0) := by
  have key : ∀ (n : Nat) x i, 0 ≤ i → 0 ≤ x ∧ x < two_power_nat n →
      x * two_p i = powerserie (Z_one_bits n x i) := by
    intro n
    induction n with
    | zero =>
      intro x i _ hx
      have : x = 0 := by simp [two_power_nat] at hx; omega
      subst this; simp [Z_one_bits, powerserie]
    | succ m ih =>
      intro x i hi hx
      have hd := Zdecomp x
      have h2 : two_power_nat (m + 1) = 2 * two_power_nat m := by
        simp [two_power_nat, Int.pow_succ, Int.mul_comm]
      have hdx : 0 ≤ Z.div2 x ∧ Z.div2 x < two_power_nat m := by
        rw [Zshiftin_spec] at hd; rw [h2] at hx; split at hd <;> omega
      have htp : two_p (i + 1) = 2 * two_p i := by
        simp [two_p, show ¬ i + 1 < 0 by omega, show ¬ i < 0 by omega,
          show (i + 1).toNat = i.toNat + 1 by omega, Int.pow_succ, Int.mul_comm]
      have ih' := ih (Z.div2 x) (i + 1) (by omega) hdx
      simp only [Z_one_bits]
      rw [Zshiftin_spec] at hd
      split
      · rename_i ho; rw [ho] at hd; simp only [powerserie, ← ih', htp]
        conv => lhs; rw [hd]
        simp only [↓reduceIte, Int.add_mul, Int.mul_assoc, Int.one_mul]
        rw [Int.mul_left_comm]; omega
      · rename_i ho; rw [← ih', htp]
        simp only [Bool.not_eq_true] at ho; rw [ho] at hd
        conv => lhs; rw [hd]
        simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        rw [Int.mul_assoc, Int.mul_left_comm]
  intro n x hx
  have := key n x 0 (by omega) hx
  simp [two_p] at this; exact this

theorem Z_one_bits_range :
    ∀ (n : Nat) x i, i ∈ Z_one_bits n x 0 → 0 ≤ i ∧ i < (n : Int) := by
  have key : ∀ (n : Nat) x j i, i ∈ Z_one_bits n x j → j ≤ i ∧ i < j + n := by
    intro n
    induction n with
    | zero => intro x j i h; simp [Z_one_bits] at h
    | succ m ih =>
      intro x j i h
      simp only [Z_one_bits] at h
      split at h
      · rcases List.mem_cons.mp h with h | h
        · omega
        · have := ih _ _ _ h; omega
      · have := ih _ _ _ h; omega
  intro n x i h; have := key n x 0 i h; omega

theorem Z_one_bits_zero :
    ∀ n i, Z_one_bits n 0 i = [] := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ m ih =>
    intro i; simp only [Z_one_bits]
    rw [show Z.odd 0 = false from rfl, show Z.div2 0 = 0 from rfl, ih]; rfl

theorem Z_one_bits_two_p :
    ∀ (n : Nat) x i,
    0 ≤ x ∧ x < (n : Int) →
    Z_one_bits n (two_p x) i = [i + x] := by
  intro n
  induction n with
  | zero => intro x i h; omega
  | succ m ih =>
    intro x i ⟨h1, h2⟩
    simp only [Z_one_bits]
    by_cases hx : x = 0
    · subst hx; simp [two_p, Z.odd, Z.div2, Z_one_bits_zero]
    · have htp : two_p x = 2 * two_p (x - 1) := by
        unfold two_p
        rw [if_neg (by omega), if_neg (by omega), show x.toNat = (x - 1).toNat + 1 by omega,
          Int.pow_succ, Int.mul_comm]
      have ho : Z.odd (two_p x) = false := by
        rw [htp, Z.odd_spec, decide_eq_false_iff_not]; omega
      have hd : Z.div2 (two_p x) = two_p (x - 1) := by
        rw [htp, Z.div2, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega
      rw [ho, hd, ih _ _ ⟨by omega, by omega⟩]
      simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq, and_true]; omega

/-! ## Recognition of powers of two -/

-- Lean: `positive` is `Nat`; the recursion on `xO q` is a recursion on `p / 2`.
def P_is_power2 (p : Nat) : Bool :=
  if p ≤ 1 then p == 1
  else if p % 2 = 0 then P_is_power2 (p / 2)
  else false
termination_by p
decreasing_by omega

def Z_is_power2 (x : Int) : Option Int :=
  match x with
  | .ofNat 0 => none
  | .ofNat p => if P_is_power2 p then some (Z.log2 x) else none
  | .negSucc _ => none

-- Lean: the powers of two recognised by `P_is_power2` (used by the lemmas below).
private theorem P_is_power2_pow : ∀ p, P_is_power2 p = true → ∃ k, p = 2 ^ k := by
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
    intro h
    rw [P_is_power2] at h
    split at h
    · exact ⟨0, by simp at h; omega⟩
    · split at h
      · obtain ⟨k, hk⟩ := ih (p / 2) (by omega) h
        exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩
      · contradiction

private theorem P_is_power2_two_pow : ∀ k, P_is_power2 (2 ^ k) = true := by
  intro k
  induction k with
  | zero => rw [P_is_power2]; simp
  | succ k ih =>
    rw [P_is_power2]
    have h1 : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
    rw [if_neg (by omega), if_pos (by rw [Nat.pow_succ]; omega)]
    rwa [show 2 ^ (k + 1) / 2 = 2 ^ k by rw [Nat.pow_succ]; omega]

private theorem two_p_natCast (k : Nat) : two_p (k : Int) = ((2 ^ k : Nat) : Int) := by
  unfold two_p; rw [if_neg (by omega)]; simp

private theorem Zlog2_two_pow (k : Nat) : Z.log2 ((2 ^ k : Nat) : Int) = k := by
  simp only [Z.log2]
  rw [if_pos (by exact_mod_cast Nat.two_pow_pos k), Int.toNat_natCast, Nat.log2_two_pow]

theorem P_is_power2_sound :
    ∀ p, P_is_power2 p = true → (p : Int) = two_p (Z.log2 p) := by
  intro p h
  obtain ⟨k, rfl⟩ := P_is_power2_pow p h
  rw [Zlog2_two_pow, two_p_natCast]

theorem Z_is_power2_nonneg :
    ∀ x i, Z_is_power2 x = some i → 0 ≤ i := by
  intro x i h
  unfold Z_is_power2 at h
  split at h
  · contradiction
  · split at h
    · cases h; simp [Z.log2]; split <;> omega
    · contradiction
  · contradiction

theorem Z_is_power2_sound :
    ∀ x i, Z_is_power2 x = some i → x = two_p i ∧ i = Z.log2 x := by
  intro x i h
  unfold Z_is_power2 at h
  split at h
  · contradiction
  · rename_i p _
    split at h
    · rename_i hp; cases h
      exact ⟨P_is_power2_sound p hp, rfl⟩
    · contradiction
  · contradiction

theorem Z_is_power2_range :
    ∀ n x i,
    0 ≤ n → 0 ≤ x ∧ x < two_p n → Z_is_power2 x = some i → 0 ≤ i ∧ i < n := by
  intro n x i hn ⟨h1, h2⟩ h
  have hi := Z_is_power2_nonneg x i h
  obtain ⟨hx, _⟩ := Z_is_power2_sound x i h
  refine ⟨hi, ?_⟩
  rw [hx, show i = (i.toNat : Int) by omega, show n = (n.toNat : Int) by omega, two_p_natCast,
    two_p_natCast] at h2
  have : 2 ^ i.toNat < 2 ^ n.toNat := by exact_mod_cast h2
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
  omega

theorem Z_is_power2_complete :
    ∀ i, 0 ≤ i → Z_is_power2 (two_p i) = some i := by
  intro i hi
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  rw [two_p_natCast]
  have hpos := Nat.two_pow_pos k
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ k = j + 1 := ⟨2 ^ k - 1, by omega⟩
  rw [hj, show Z_is_power2 (((j + 1 : Nat) : Int)) =
      if P_is_power2 (j + 1) then some (Z.log2 ((j + 1 : Nat) : Int)) else none from rfl,
    ← hj, P_is_power2_two_pow, if_pos rfl, Zlog2_two_pow]

def Z_is_power2m1 (x : Int) : Option Int := Z_is_power2 (x + 1)

theorem Z_is_power2m1_nonneg :
    ∀ x i, Z_is_power2m1 x = some i → 0 ≤ i := by
  intro x i h; exact Z_is_power2_nonneg _ _ h

theorem Z_is_power2m1_sound :
    ∀ x i, Z_is_power2m1 x = some i → x = two_p i - 1 := by
  intro x i h
  have := (Z_is_power2_sound _ _ h).1
  omega

theorem Z_is_power2m1_complete :
    ∀ i, 0 ≤ i → Z_is_power2m1 (two_p i - 1) = some i := by
  intro i hi
  unfold Z_is_power2m1
  rw [show two_p i - 1 + 1 = two_p i by omega]
  exact Z_is_power2_complete i hi

theorem Z_is_power2m1_range :
    ∀ n x i,
    0 ≤ n → 0 ≤ x ∧ x < two_p n → Z_is_power2m1 x = some i → 0 ≤ i ∧ i ≤ n := by
  intro n x i hn ⟨h1, h2⟩ h
  have hi := Z_is_power2m1_nonneg x i h
  have hx := Z_is_power2m1_sound x i h
  refine ⟨hi, ?_⟩
  rw [hx, show i = (i.toNat : Int) by omega, show n = (n.toNat : Int) by omega, two_p_natCast,
    two_p_natCast] at h2
  have : 2 ^ i.toNat ≤ 2 ^ n.toNat := by omega
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
  omega

/-! ## Relation between bitwise operations and multiplications / divisions by powers of 2 -/

/-- Left shifts and multiplications by powers of 2. -/

theorem Zshiftl_mul_two_p :
    ∀ x n, 0 ≤ n → Z.shiftl x n = x * two_p n := by
  intro x n hn
  simp [Z.shiftl, two_p, Int.not_lt.mpr hn]

/-- Right shifts and divisions by powers of 2. -/

theorem Zshiftr_div_two_p :
    ∀ x n, 0 ≤ n → Z.shiftr x n = zdiv x (two_p n) := by
  intro x n hn
  unfold Z.shiftr Z.shiftl
  by_cases h0 : n = 0
  · subst h0; simp [two_p, zdiv]
  · rw [if_pos (by omega), zdiv, two_p, if_neg (by omega), show (- -n) = n by omega]

/-! ## Properties of `shrx` (signed division by a power of 2) -/

theorem Zquot_Zdiv :
    ∀ x y,
    y > 0 →
    zquot x y = if x < 0 then zdiv (x + y - 1) y else zdiv x y := by
  intro x y hy
  have hy0 : (0 : Int) ≤ y := by omega
  simp only [zquot, zdiv, Int.fdiv_eq_ediv_of_nonneg _ hy0, Int.tdiv_eq_ediv,
    Int.sign_eq_one_of_pos hy]
  have hq := Int.emod_add_mul_ediv x y
  have hr1 := Int.emod_nonneg x (show y ≠ 0 by omega)
  have hr2 := Int.emod_lt_of_pos x hy
  by_cases hx : x < 0
  · rw [if_pos hx]
    have hdiv : (x + y - 1) / y = x / y + (x % y + y - 1) / y := by
      rw [show x + y - 1 = (x % y + y - 1) + y * (x / y) by omega,
        Int.add_mul_ediv_left _ _ (by omega)]
      omega
    rw [hdiv]
    by_cases hr : x % y = 0
    · have h0 : (0 + y - 1) / y = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      rw [if_pos (Or.inr (Int.dvd_of_emod_eq_zero hr)), hr, h0]
    · have hd : ¬ (0 ≤ x ∨ y ∣ x) := by
        intro h; rcases h with h | h
        · omega
        · exact hr (Int.emod_eq_zero_of_dvd h)
      have h1 : (x % y + y - 1) / y = 1 :=
        ((Int.ediv_emod_unique (r := x % y - 1) hy).mpr ⟨by omega, by omega, by omega⟩).1
      rw [if_neg hd, h1]
  · rw [if_neg hx, if_pos (Or.inl (by omega))]; omega

theorem Zdiv_shift :
    ∀ x y, y > 0 →
    zdiv (x + (y - 1)) y = zdiv x y + if zmod x y = 0 then 0 else 1 := by
  intro x y hy
  have hy0 : (0 : Int) ≤ y := by omega
  simp only [zdiv, zmod, Int.fdiv_eq_ediv_of_nonneg _ hy0, Int.fmod_eq_emod_of_nonneg _ hy0]
  have hq := Int.emod_add_mul_ediv x y
  have hr1 := Int.emod_nonneg x (show y ≠ 0 by omega)
  have hr2 := Int.emod_lt_of_pos x hy
  have hdiv : (x + (y - 1)) / y = x / y + (x % y + (y - 1)) / y := by
    rw [show x + (y - 1) = (x % y + (y - 1)) + y * (x / y) by omega,
      Int.add_mul_ediv_left _ _ (by omega)]
    omega
  rw [hdiv]
  by_cases hr : x % y = 0
  · have h0 : (0 + (y - 1)) / y = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [if_pos hr, hr, h0]
  · have h1 : (x % y + (y - 1)) / y = 1 :=
      ((Int.ediv_emod_unique (r := x % y - 1) hy).mpr ⟨by omega, by omega, by omega⟩).1
    rw [if_neg hr, h1]

/-! ## Size of integers, in bits. -/

-- Lean: `Pos.size p` (the number of binary digits of `p`) is `Nat.log2 p + 1`.
def Zsize (x : Int) : Int :=
  match x with
  | .ofNat 0 => 0
  | .ofNat p => (Nat.log2 p + 1 : Nat)
  | .negSucc _ => 0

theorem Zsize_pos : ∀ x, 0 ≤ Zsize x := by
  intro x; unfold Zsize; split <;> omega

theorem Zsize_pos' : ∀ x, 0 < x → 0 < Zsize x := by
  intro x hx; unfold Zsize; split <;> omega

-- Lean: `Zsize` of a positive integer, through `Nat.log2`.
private theorem Zsize_natCast (p : Nat) (hp : 0 < p) : Zsize (p : Int) = (Nat.log2 p + 1 : Nat) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rfl

theorem Zsize_shiftin :
    ∀ b x, 0 < x → Zsize (Zshiftin b x) = Zsize x + 1 := by
  intro b x hx
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x by omega)
  have hp : 0 < p := by omega
  have hs : Zshiftin b (p : Int) = ((2 * p + (if b then 1 else 0) : Nat) : Int) := by
    rw [Zshiftin_spec]; split <;> simp
  rw [hs, Zsize_natCast _ (by split <;> omega), Zsize_natCast _ hp]
  have hl : Nat.log2 (2 * p + (if b then 1 else 0)) = Nat.log2 p + 1 := by
    rw [Nat.log2_def, if_pos (by split <;> omega),
      show (2 * p + (if b then 1 else 0)) / 2 = p by split <;> omega]
  rw [hl]; omega

theorem Ztestbit_size_1 :
    ∀ x, 0 < x → Z.testbit x (Zsize x - 1) = true := by
  intro x hx
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x by omega)
  have hp : 0 < p := by omega
  rw [Zsize_natCast _ hp, show (((Nat.log2 p + 1 : Nat) : Int) - 1) = ((Nat.log2 p : Nat) : Int) by omega,
    Z.testbit_ofNat _ _ (by omega), Int.toNat_natCast, Nat.testBit_eq_decide_div_mod_eq]
  have h := (Nat.log2_eq_iff (show p ≠ 0 by omega)).mp rfl
  have : p / 2 ^ Nat.log2 p = 1 := Nat.div_eq_of_lt_le (by rw [Nat.one_mul]; exact h.1)
    (by rw [show (1 + 1) * 2 ^ Nat.log2 p = 2 ^ (Nat.log2 p + 1) by rw [Nat.pow_succ]; omega]; exact h.2)
  rw [this]; rfl

theorem Ztestbit_size_2 :
    ∀ x, 0 ≤ x → ∀ i, i ≥ Zsize x → Z.testbit x i = false := by
  intro x hx i hi
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  by_cases hp : p = 0
  · subst hp; exact Ztestbit_0 i
  rw [Zsize_natCast _ (by omega)] at hi
  rw [Z.testbit_ofNat _ _ (by omega)]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))

theorem Zsize_interval_1 :
    ∀ x, 0 ≤ x → 0 ≤ x ∧ x < two_p (Zsize x) := by
  intro x hx
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  refine ⟨hx, ?_⟩
  by_cases hp : p = 0
  · subst hp; show (0 : Int) < two_p (Zsize 0); decide
  rw [Zsize_natCast _ (by omega), two_p_natCast]
  exact_mod_cast Nat.lt_log2_self

theorem Zsize_interval_2 :
    ∀ x n, 0 ≤ n → 0 ≤ x ∧ x < two_p n → n ≥ Zsize x := by
  intro x n hn ⟨h1, h2⟩
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  by_cases hp : p = 0
  · subst hp; simp [Zsize]; omega
  rw [Zsize_natCast _ (by omega)]
  rw [show n = (n.toNat : Int) by omega, two_p_natCast] at h2
  have : p < 2 ^ n.toNat := by exact_mod_cast h2
  have := (Nat.log2_lt (show p ≠ 0 by omega)).mpr this
  omega

theorem Zsize_monotone :
    ∀ x y, 0 ≤ x ∧ x ≤ y → Zsize x ≤ Zsize y := by
  intro x y ⟨h1, h2⟩
  have := Zsize_interval_1 y (by omega)
  exact Zsize_interval_2 x (Zsize y) (Zsize_pos y) ⟨h1, by omega⟩

/-! ## Bit insertion, bit extraction -/

/-- Extract and optionally sign-extend bits `from...from+len-1` of `x` -/

def Zextract_u (x : Int) (from_ : Int) (len : Int) : Int :=
  Zzero_ext len (Z.shiftr x from_)

def Zextract_s (x : Int) (from_ : Int) (len : Int) : Int :=
  Zsign_ext len (Z.shiftr x from_)

theorem Zextract_u_spec :
    ∀ x from_ len i,
    0 ≤ from_ → 0 ≤ len → 0 ≤ i →
    Z.testbit (Zextract_u x from_ len) i =
    if i < len then Z.testbit x (from_ + i) else false := by
  intro x from_ len i _ _ hi
  rw [Zextract_u, Zzero_ext_spec _ _ _ hi, Z.shiftr_spec _ _ _ hi, Int.add_comm]

theorem Zextract_s_spec :
    ∀ x from_ len i,
    0 ≤ from_ → 0 < len → 0 ≤ i →
    Z.testbit (Zextract_s x from_ len) i =
    Z.testbit x (from_ + (if i < len then i else len - 1)) := by
  intro x from_ len i _ hl hi
  rw [Zextract_s, Zsign_ext_spec _ _ _ hi, Z.shiftr_spec _ _ _ (by split <;> omega), Int.add_comm]

/-- Insert bits `0...len-1` of `y` into bits `to...to+len-1` of `x` -/

def Zinsert (x y : Int) (to : Int) (len : Int) : Int :=
  let mask := Z.shiftl (two_p len - 1) to
  Z.lor (Z.land (Z.shiftl y to) mask) (Z.ldiff x mask)

theorem Zinsert_spec :
    ∀ x y to len i,
    0 ≤ to → 0 ≤ len → 0 ≤ i →
    Z.testbit (Zinsert x y to len) i =
      if decide (to ≤ i) && decide (i < to + len)
      then Z.testbit y (i - to)
      else Z.testbit x i := by
  intro x y to len i hto hlen hi
  simp only [Zinsert, Z.lor_spec, Z.land_spec, Z.ldiff_spec, Z.shiftl_spec _ _ _ hi]
  by_cases h1 : to ≤ i
  · rw [Ztestbit_two_p_m1 _ _ hlen (by omega)]
    by_cases h2 : i < to + len
    · simp [h1, h2, show i - to < len by omega]
    · simp [h1, h2, show ¬ i - to < len by omega]
  · rw [Z.testbit_neg_r _ (i - to) (by omega), Z.testbit_neg_r _ (i - to) (by omega)]
    simp [h1]

/-! ## Power-of-two intervals -/

theorem Zbits_unsigned_range : ∀ n z,
    0 ≤ n → 0 ≤ z ∧ z < two_p n →
    ∀ m, m ≥ n → Z.testbit z m = false := by
  intro n z hn ⟨h1, h2⟩ m hm
  apply Ztestbit_above n.toNat z m ⟨h1, ?_⟩ (by omega)
  rw [show n = (n.toNat : Int) by omega, two_p_natCast] at h2; simpa [two_power_nat] using h2

theorem Zbits_signed_range : ∀ n z,
    0 ≤ n → - two_p n ≤ z ∧ z < two_p n →
    ∀ m1 m2, m1 ≥ n → m2 ≥ n → Z.testbit z m1 = Z.testbit z m2 := by
  intro n z hn ⟨h1, h2⟩ m1 m2 hm1 hm2
  have htp : two_p n = two_power_nat n.toNat := by simp [two_p, Int.not_lt.mpr hn, two_power_nat]
  by_cases hz : 0 ≤ z
  · rw [Ztestbit_above n.toNat z m1 ⟨hz, by omega⟩ (by omega),
      Ztestbit_above n.toNat z m2 ⟨hz, by omega⟩ (by omega)]
  · rw [Ztestbit_above_neg n.toNat z m1 ⟨by omega, by omega⟩ (by omega),
      Ztestbit_above_neg n.toNat z m2 ⟨by omega, by omega⟩ (by omega)]

-- Lean: `two_p` is additive in its (nonnegative) exponents.
private theorem two_p_add (n m : Int) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    two_p (n + m) = two_p n * two_p m := by
  simp only [two_p, if_neg (Int.not_lt.mpr hn), if_neg (Int.not_lt.mpr hm),
    if_neg (Int.not_lt.mpr (Int.add_nonneg hn hm))]
  rw [show (n + m).toNat = n.toNat + m.toNat by omega, Int.pow_add]

private theorem two_p_pos (n : Int) (hn : 0 ≤ n) : 0 < two_p n := by
  simp only [two_p, if_neg (Int.not_lt.mpr hn)]; exact Int.pow_pos (by decide)

theorem Zmult_unsigned_range : ∀ n x m y,
    0 ≤ n → 0 ≤ x ∧ x < two_p n → 0 ≤ m → 0 ≤ y ∧ y < two_p m →
    0 ≤ x * y ∧ x * y < two_p (n + m) := by
  intro n x m y hn ⟨hx1, hx2⟩ hm ⟨hy1, hy2⟩
  rw [two_p_add _ _ hn hm]
  refine ⟨Int.mul_nonneg hx1 hy1, ?_⟩
  have h1 : x * y ≤ x * two_p m := Int.mul_le_mul_of_nonneg_left (by omega) hx1
  have h2 : x * two_p m < two_p n * two_p m := Int.mul_lt_mul_of_pos_right hx2 (two_p_pos m hm)
  omega

theorem Zmult_signed_range : ∀ n x m y,
    0 ≤ n → - two_p n ≤ x ∧ x < two_p n → 0 ≤ m → - two_p m ≤ y ∧ y < two_p m →
    - two_p (n + m + 1) ≤ x * y ∧ x * y < two_p (n + m + 1) := by
  intro n x m y hn ⟨hx1, hx2⟩ hm ⟨hy1, hy2⟩
  rw [two_p_add _ _ (by omega) (by omega : (0 : Int) ≤ 1), two_p_add _ _ hn hm]
  have h1 : two_p 1 = 2 := by decide
  rw [h1]
  have hpn := two_p_pos n hn
  have hpm := two_p_pos m hm
  -- |x * y| ≤ |x| * |y| ≤ two_p n * two_p m
  have ha : x.natAbs ≤ (two_p n).toNat := by omega
  have hb : y.natAbs ≤ (two_p m).toNat := by omega
  have hab : (x * y).natAbs ≤ (two_p n).toNat * (two_p m).toNat := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb
  have hc : (((two_p n).toNat * (two_p m).toNat : Nat) : Int) = two_p n * two_p m := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  have hpos : 0 < two_p n * two_p m := Int.mul_pos hpn hpm
  omega

theorem Zdiv_unsigned_range : ∀ n x y,
    0 ≤ n → 0 ≤ x ∧ x < two_p n → 0 < y →
    0 ≤ zdiv x y ∧ zdiv x y < two_p (max 0 (n - Z.log2 y)) := by
  intro n x y hn ⟨hx1, hx2⟩ hy
  rw [zdiv, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  refine ⟨Int.ediv_nonneg hx1 (by omega), ?_⟩
  -- `2^(log2 y) ≤ y`
  have hl : two_p (Z.log2 y) ≤ y := by
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by omega)
    have hp : p ≠ 0 := by omega
    simp only [Z.log2, show (0 : Int) < (p : Int) by omega, ↓reduceIte, Int.toNat_natCast,
      two_p_natCast]
    exact_mod_cast Nat.log2_self_le hp
  have hl0 : 0 ≤ Z.log2 y := by simp only [Z.log2]; split <;> omega
  rw [Int.ediv_lt_iff_lt_mul hy]
  by_cases hle : Z.log2 y ≤ n
  · rw [show max 0 (n - Z.log2 y) = n - Z.log2 y by omega]
    have : two_p n = two_p (n - Z.log2 y) * two_p (Z.log2 y) := by
      rw [← two_p_add _ _ (by omega) hl0]; congr 1; omega
    have h3 : two_p (n - Z.log2 y) * two_p (Z.log2 y) ≤ two_p (n - Z.log2 y) * y :=
      Int.mul_le_mul_of_nonneg_left hl (Int.le_of_lt (two_p_pos _ (by omega)))
    omega
  · rw [show max 0 (n - Z.log2 y) = 0 by omega]
    have : two_p n ≤ two_p (Z.log2 y) := by
      rw [show Z.log2 y = n + (Z.log2 y - n) by omega, two_p_add _ _ hn (by omega)]
      have := two_p_pos (Z.log2 y - n) (by omega)
      have := two_p_pos n hn
      have : two_p n * 1 ≤ two_p n * two_p (Z.log2 y - n) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    simp [two_p]; omega

theorem Zdiv_signed_range : ∀ n x y,
    0 ≤ n → - two_p n ≤ x ∧ x < two_p n → y ≠ 0 →
    let q := max 0 (n + 1 - Z.log2 (Int.natAbs y));
    - two_p q ≤ zquot x y ∧ zquot x y < two_p q := by
  intro n x y hn ⟨hx1, hx2⟩ hy q
  -- |x / y| (truncated) = |x| / |y| ≤ 2^n / 2^(log2 |y|)
  have hq0 : 0 ≤ q := by omega
  have hpq := two_p_pos q hq0
  have hpn := two_p_pos n hn
  have hya : 0 < (Int.natAbs y : Int) := by omega
  have hl : two_p (Z.log2 (Int.natAbs y)) ≤ (Int.natAbs y : Int) := by
    have hp : y.natAbs ≠ 0 := by omega
    simp only [Z.log2, show (0 : Int) < (y.natAbs : Int) by omega, ↓reduceIte, Int.toNat_natCast,
      two_p_natCast]
    exact_mod_cast Nat.log2_self_le hp
  have hl0 : 0 ≤ Z.log2 (Int.natAbs y) := by simp only [Z.log2]; split <;> omega
  have habs : ((zquot x y).natAbs : Int) = (x.natAbs : Int) / (y.natAbs : Int) := by
    rw [zquot, Int.natAbs_tdiv]; exact Int.natCast_ediv _ _
  have hxa : (x.natAbs : Int) ≤ two_p n := by omega
  have key : (x.natAbs : Int) / (y.natAbs : Int) < two_p q := by
    rw [Int.ediv_lt_iff_lt_mul hya]
    by_cases hle : Z.log2 (Int.natAbs y) ≤ n + 1
    · have hqe : q = n + 1 - Z.log2 (Int.natAbs y) := by omega
      have : two_p (n + 1) = two_p q * two_p (Z.log2 (Int.natAbs y)) := by
        rw [← two_p_add _ _ hq0 hl0]; congr 1; omega
      have h3 : two_p q * two_p (Z.log2 (Int.natAbs y)) ≤ two_p q * (y.natAbs : Int) :=
        Int.mul_le_mul_of_nonneg_left hl (by omega)
      have h4 : two_p (n + 1) = two_p n * 2 := by rw [two_p_add _ _ hn (by omega)]; rfl
      omega
    · have hqe : q = 0 := by omega
      rw [hqe]
      have : two_p (n + 1) ≤ two_p (Z.log2 (Int.natAbs y)) := by
        have hsplit : two_p (Z.log2 (Int.natAbs y)) =
            two_p (n + 1) * two_p (Z.log2 (Int.natAbs y) - (n + 1)) := by
          rw [← two_p_add _ _ (by omega) (by omega)]; congr 1; omega
        rw [hsplit]
        have := two_p_pos (Z.log2 (Int.natAbs y) - (n + 1)) (by omega)
        have := two_p_pos (n + 1) (by omega)
        have : two_p (n + 1) * 1 ≤ two_p (n + 1) * two_p (Z.log2 (Int.natAbs y) - (n + 1)) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have h4 : two_p (n + 1) = two_p n * 2 := by rw [two_p_add _ _ hn (by omega)]; rfl
      simp [two_p]; omega
  have hlt : ((zquot x y).natAbs : Int) < two_p q := by rw [habs]; exact key
  rcases Int.natAbs_eq (zquot x y) with h | h <;> omega

end CompCert.Zbits

/-! Lean: the names `Zbits.Z.*` of Rocq's standard-library operations, aliases of their definitions
in lib/Coqlib (ADAPTATIONS §2.5). -/
namespace CompCert.Zbits.Z
mirror_alias testbit => CompCert.Coqlib.Z.testbit
mirror_alias odd => CompCert.Coqlib.Z.odd
mirror_alias div2 => CompCert.Coqlib.Z.div2
mirror_alias lnot => CompCert.Coqlib.Z.lnot
mirror_alias land => CompCert.Coqlib.Z.land
mirror_alias lor => CompCert.Coqlib.Z.lor
mirror_alias lxor => CompCert.Coqlib.Z.lxor
mirror_alias ldiff => CompCert.Coqlib.Z.ldiff
mirror_alias shiftl => CompCert.Coqlib.Z.shiftl
mirror_alias shiftr => CompCert.Coqlib.Z.shiftr
mirror_alias iter => CompCert.Coqlib.Z.iter
mirror_alias log2 => CompCert.Coqlib.Z.log2
mirror_alias testbit_neg_r => CompCert.Coqlib.Z.testbit_neg_r
mirror_alias testbit_ofNat => CompCert.Coqlib.Z.testbit_ofNat
mirror_alias testbit_negSucc => CompCert.Coqlib.Z.testbit_negSucc
mirror_alias odd_natCast => CompCert.Coqlib.Z.odd_natCast
mirror_alias odd_negSucc => CompCert.Coqlib.Z.odd_negSucc
mirror_alias odd_spec => CompCert.Coqlib.Z.odd_spec
mirror_alias fdiv_two_pow => CompCert.Coqlib.Z.fdiv_two_pow
mirror_alias testbit_nat_spec => CompCert.Coqlib.Z.testbit_nat_spec
mirror_alias testbit_spec => CompCert.Coqlib.Z.testbit_spec
mirror_alias testbit_zero => CompCert.Coqlib.Z.testbit_zero
mirror_alias testbit_succ => CompCert.Coqlib.Z.testbit_succ
mirror_alias testbit_0_l => CompCert.Coqlib.Z.testbit_0_l
mirror_alias testbit_lnot => CompCert.Coqlib.Z.testbit_lnot
mirror_alias testbit_ofNat' => CompCert.Coqlib.Z.testbit_ofNat'
mirror_alias land_spec => CompCert.Coqlib.Z.land_spec
mirror_alias lor_spec => CompCert.Coqlib.Z.lor_spec
mirror_alias lxor_spec => CompCert.Coqlib.Z.lxor_spec
mirror_alias ldiff_spec => CompCert.Coqlib.Z.ldiff_spec
mirror_alias two_pow_pos' => CompCert.Coqlib.Z.two_pow_pos'
mirror_alias natCast_two_pow => CompCert.Coqlib.Z.natCast_two_pow
mirror_alias testbit_ediv_two_pow => CompCert.Coqlib.Z.testbit_ediv_two_pow
mirror_alias testbit_emod_two_pow => CompCert.Coqlib.Z.testbit_emod_two_pow
mirror_alias testbit_mul_two_pow => CompCert.Coqlib.Z.testbit_mul_two_pow
mirror_alias shiftl_spec => CompCert.Coqlib.Z.shiftl_spec
mirror_alias shiftr_spec => CompCert.Coqlib.Z.shiftr_spec
mirror_alias testbit_natCast_large => CompCert.Coqlib.Z.testbit_natCast_large
mirror_alias bits_inj' => CompCert.Coqlib.Z.bits_inj'
end CompCert.Zbits.Z

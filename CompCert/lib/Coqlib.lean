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

-- Lean port of CompCert 3.17 lib/Coqlib.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Coqlib

/-! This file collects a number of definitions and theorems that are
    used throughout the development.  It complements the Coq standard
    library. -/

-- Rocq: From Coq Require Export String ZArith Znumtheory List Bool Lia.

/-! ### Lean: the Rocq standard-library names that CompCert uses

Lean-only block (ADAPTATIONS.md, "Rocq standard library"). Rocq's `positive` is represented by
`Nat` (maintainer decision; the keys are `≥ 1` by invariant). Rocq's `Z.div`/`Z.modulo` are
FLOOR division and remainder, which are `Int.fdiv`/`Int.fmod` in Lean, while `Z.quot`/`Z.rem`
truncate towards zero (`Int.tdiv`/`Int.tmod`): the port names them explicitly and never uses `/`
and `%` on `Int`. `two_power_nat`, `two_p` (ZArith) and `Zdivide_dec` (Znumtheory, as the
boolean `zdivides`) complete the set. -/

/-- Rocq's `positive`, represented as a `Nat` that is `≥ 1` by invariant. -/
abbrev positive := Nat

/-- Rocq `Z.div`: floor division. -/
@[inline] def zdiv (a b : Int) : Int := Int.fdiv a b
/-- Rocq `Z.modulo`: floor remainder, same sign as the divisor. -/
@[inline] def zmod (a b : Int) : Int := Int.fmod a b
/-- Rocq `Z.quot`: truncating division (towards zero). -/
@[inline] def zquot (a b : Int) : Int := Int.tdiv a b
/-- Rocq `Z.rem`: truncating remainder, same sign as the dividend. -/
@[inline] def zrem (a b : Int) : Int := Int.tmod a b

/-- Rocq `two_power_nat n = 2^n`. -/
@[inline] def two_power_nat (n : Nat) : Int := (2 : Int) ^ n

/-- Rocq `two_p x = 2^x` for `x ≥ 0`, and `0` for `x < 0`. -/
def two_p (x : Int) : Int := if x < 0 then 0 else (2 : Int) ^ x.toNat

/-- Rocq `Z.divide` as a decision (`Zdivide_dec`), as a boolean: `(p | n)`, i.e. `n = k * p` for
some `k` (`zmod n 0 = n`, so `zdivides 0 n` holds iff `n = 0`, as `(0 | n)` in Rocq). -/
@[inline] def zdivides (p n : Int) : Bool := zmod n p == 0

-- Lean: `zdivides` decides Rocq's `(p | n)` (`Z.divide`), including `p = 0`; used by the proofs of
-- common/Events, whose `extcall_memcpy_sem` writes Rocq's divisibility premises with `zdivides`.
theorem zdivides_iff_dvd (p n : Int) : zdivides p n = true ↔ p ∣ n := by
  simp only [zdivides, zmod, beq_iff_eq]
  exact ⟨Int.dvd_of_fmod_eq_zero, Int.fmod_eq_zero_of_dvd⟩

-- Lean: Rocq's `extlia` (defined below in the Rocq text) is needed earlier in Lean: `omega` does
-- not see through the abbreviation `positive`, so it is unfolded first, with `Plt` and `Ple`.
set_option hygiene false in
macro "extlia" : tactic =>
  `(tactic| first
    | ((try simp only [CompCert.Coqlib.Plt, CompCert.Coqlib.Ple, CompCert.Coqlib.positive] at *) <;> omega)
    | ((try simp only [CompCert.Coqlib.Plt, CompCert.Coqlib.positive] at *) <;> omega))

/-! ### Lean: the Rocq standard-library bit operations on `Z`

Lean-only (P7; lib/Zbits.lean keeps the names `Zbits.Z.*` as aliases, ADAPTATIONS §2.5). Lean core
has no bitwise operations on `Int`; Rocq's `Z.testbit`, `Z.land`, `Z.lor`, `Z.lxor`, `Z.ldiff`,
`Z.lnot`, `Z.shiftl`, `Z.shiftr`, `Z.odd`, `Z.div2`, `Z.iter`, `Z.log2` (from `ZArith`, which
Coqlib re-exports) are defined here over `Int` with Rocq's meaning (two's complement bits, floor
division, `Z.testbit x n = false` for `n < 0`), with the standard-library lemmas the mirror needs. -/

namespace Z

/-- Rocq `Z.testbit a n`: bit `n` of the two's complement representation of `a`
(`false` for `n < 0`). -/
def testbit (a n : Int) : Bool :=
  if n < 0 then false else
  match a with
  | .ofNat m => m.testBit n.toNat
  | .negSucc m => !(m.testBit n.toNat)

/-- Rocq `Z.odd`. -/
def odd (a : Int) : Bool := a % 2 == 1

/-- Rocq `Z.div2`: division by 2 rounding towards minus infinity. -/
def div2 (a : Int) : Int := Int.fdiv a 2

/-- Rocq `Z.lnot a = -a - 1`. -/
def lnot (a : Int) : Int := -a - 1

/-- Rocq `Z.land`: bitwise conjunction (two's complement). -/
def land : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  | .ofNat m, .negSucc n => .ofNat (m ^^^ (m &&& n))
  | .negSucc m, .ofNat n => .ofNat (n ^^^ (n &&& m))
  | .negSucc m, .negSucc n => .negSucc (m ||| n)

/-- Rocq `Z.lor`: bitwise disjunction (two's complement). -/
def lor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  | .ofNat m, .negSucc n => .negSucc (n ^^^ (n &&& m))
  | .negSucc m, .ofNat n => .negSucc (m ^^^ (m &&& n))
  | .negSucc m, .negSucc n => .negSucc (m &&& n)

/-- Rocq `Z.lxor`: bitwise exclusive or (two's complement). -/
def lxor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ^^^ n)
  | .ofNat m, .negSucc n => .negSucc (m ^^^ n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ n)
  | .negSucc m, .negSucc n => .ofNat (m ^^^ n)

/-- Rocq `Z.ldiff a b`: the bits of `a` that are not in `b`. -/
def ldiff (a b : Int) : Int := land a (lnot b)

/-- Rocq `Z.shiftl a n`: `a * 2^n` for `n ≥ 0`, `a / 2^(-n)` (floor) for `n < 0`. -/
def shiftl (a n : Int) : Int :=
  if n < 0 then Int.fdiv a ((2 : Int) ^ (-n).toNat) else a * (2 : Int) ^ n.toNat

/-- Rocq `Z.shiftr a n = Z.shiftl a (-n)`. -/
def shiftr (a n : Int) : Int := shiftl a (-n)

/-- Rocq `Z.iter n f x`: `f` applied `n` times to `x` (no application when `n ≤ 0`). -/
def iter {A : Type} (n : Int) (f : A → A) (x : A) : A := Nat.repeat f n.toNat x

/-- Rocq `Z.log2`: the floor of the base-2 logarithm, `0` for non-positive arguments. -/
def log2 (a : Int) : Int := if 0 < a then (Nat.log2 a.toNat : Int) else 0

/-! Lean: the standard-library lemmas used by the mirror (Rocq names where Rocq has one). -/

theorem testbit_neg_r (a n : Int) (h : n < 0) : testbit a n = false := by
  simp [testbit, h]

theorem testbit_ofNat (m : Nat) (n : Int) (h : 0 ≤ n) :
    testbit (m : Int) n = m.testBit n.toNat := by
  simp [testbit, Int.not_lt.mpr h]

theorem testbit_negSucc (m : Nat) (n : Int) (h : 0 ≤ n) :
    testbit (Int.negSucc m) n = !m.testBit n.toNat := by
  simp [testbit, Int.not_lt.mpr h]

theorem odd_natCast (q : Nat) : odd (q : Int) = decide (q % 2 = 1) := by
  rw [Bool.eq_iff_iff]; simp only [odd, beq_iff_eq, decide_eq_true_eq]; omega

theorem odd_negSucc (q : Nat) : odd (Int.negSucc q) = decide (q % 2 = 0) := by
  rw [Bool.eq_iff_iff]; simp only [odd, beq_iff_eq, decide_eq_true_eq, Int.negSucc_eq]; omega

theorem odd_spec (a : Int) : odd a = decide (a % 2 = 1) := by
  rw [Bool.eq_iff_iff]; simp [odd]

theorem fdiv_two_pow (a : Int) (k : Nat) :
    Int.fdiv a ((2 : Int) ^ k) = a / ((2 : Int) ^ k) := by
  rw [Int.fdiv_eq_ediv_of_nonneg]; exact Int.pow_nonneg (by decide)

/-- Bit `k` of `a` is the parity of `a / 2^k` (floor division). -/
theorem testbit_nat_spec (a : Int) (k : Nat) :
    testbit a (k : Int) = odd (a / ((2 : Int) ^ k)) := by
  have hp : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by simp
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [hp]
  cases a with
  | ofNat m =>
    rw [show Int.ofNat m = ((m : Nat) : Int) from rfl, testbit_ofNat m k (by omega),
      Int.toNat_natCast, Nat.testBit_eq_decide_div_mod_eq, ← Int.natCast_ediv, odd_natCast]
  | negSucc m =>
    rw [testbit_negSucc m k (by omega), Int.toNat_natCast, Nat.testBit_eq_decide_div_mod_eq,
      Int.negSucc_ediv _ (by omega)]
    have he : (m : Int).ediv ((2 ^ k : Nat) : Int) = ((m / 2 ^ k : Nat) : Int) :=
      (Int.natCast_ediv m (2 ^ k)).symm
    rw [he, show -(((m / 2 ^ k : Nat) : Int) + 1) = Int.negSucc (m / 2 ^ k) by
      rw [Int.negSucc_eq], odd_negSucc]
    rw [Bool.eq_iff_iff]; simp

theorem testbit_spec (a n : Int) (h : 0 ≤ n) :
    testbit a n = odd (a / ((2 : Int) ^ n.toNat)) := by
  rw [← testbit_nat_spec, Int.toNat_of_nonneg h]

theorem testbit_zero (a : Int) : testbit a 0 = odd a := by
  have := testbit_nat_spec a 0
  simp only [Int.natCast_zero, Int.pow_zero, Int.ediv_one] at this
  exact this

theorem testbit_succ (a n : Int) (h : 0 ≤ n) :
    testbit a (n + 1) = testbit (div2 a) n := by
  rw [testbit_spec _ _ (by omega), testbit_spec _ _ h, div2,
    Int.fdiv_eq_ediv_of_nonneg _ (by decide), Int.ediv_ediv_of_nonneg (by decide)]
  rw [show (n + 1).toNat = n.toNat + 1 by omega, Int.pow_succ, Int.mul_comm]

theorem testbit_0_l (n : Int) : testbit 0 n = false := by
  by_cases h : n < 0
  · exact testbit_neg_r _ _ h
  · rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, testbit_ofNat 0 n (by omega)]; simp

theorem testbit_lnot (a n : Int) (h : 0 ≤ n) : testbit (lnot a) n = !testbit a n := by
  unfold lnot
  cases a with
  | ofNat m =>
    rw [show -Int.ofNat m - 1 = Int.negSucc m by rw [Int.negSucc_eq]; simp; omega,
      testbit_negSucc m n h, show Int.ofNat m = ((m : Nat) : Int) from rfl, testbit_ofNat m n h]
  | negSucc m =>
    rw [show -Int.negSucc m - 1 = ((m : Nat) : Int) by rw [Int.negSucc_eq]; omega,
      testbit_negSucc m n h, testbit_ofNat m n h, Bool.not_not]

theorem testbit_ofNat' (m : Nat) (n : Int) (h : 0 ≤ n) :
    testbit (Int.ofNat m) n = m.testBit n.toNat := testbit_ofNat m n h

theorem land_spec (a b n : Int) : testbit (land a b) n = (testbit a n && testbit b n) := by
  by_cases h : n < 0
  · simp [testbit_neg_r _ _ h]
  have h' : 0 ≤ n := by omega
  cases a <;> cases b <;>
    simp only [land, testbit_ofNat' _ _ h', testbit_negSucc _ _ h', Nat.testBit_and,
      Nat.testBit_or, Nat.testBit_xor] <;>
    cases Nat.testBit _ _ <;> cases Nat.testBit _ _ <;> rfl

theorem lor_spec (a b n : Int) : testbit (lor a b) n = (testbit a n || testbit b n) := by
  by_cases h : n < 0
  · simp [testbit_neg_r _ _ h]
  have h' : 0 ≤ n := by omega
  cases a <;> cases b <;>
    simp only [lor, testbit_ofNat' _ _ h', testbit_negSucc _ _ h', Nat.testBit_and,
      Nat.testBit_or, Nat.testBit_xor] <;>
    cases Nat.testBit _ _ <;> cases Nat.testBit _ _ <;> rfl

theorem lxor_spec (a b n : Int) : testbit (lxor a b) n = xor (testbit a n) (testbit b n) := by
  by_cases h : n < 0
  · simp [testbit_neg_r _ _ h]
  have h' : 0 ≤ n := by omega
  cases a <;> cases b <;>
    simp only [lxor, testbit_ofNat' _ _ h', testbit_negSucc _ _ h', Nat.testBit_xor] <;>
    cases Nat.testBit _ _ <;> cases Nat.testBit _ _ <;> rfl

theorem ldiff_spec (a b n : Int) : testbit (ldiff a b) n = (testbit a n && !testbit b n) := by
  by_cases h : n < 0
  · simp [testbit_neg_r _ _ h]
  rw [ldiff, land_spec, testbit_lnot _ _ (by omega)]

theorem two_pow_pos' (k : Nat) : (0 : Int) < (2 : Int) ^ k := Int.pow_pos (by decide)

theorem natCast_two_pow (k : Nat) : (((2 : Nat) ^ k : Nat) : Int) = (2 : Int) ^ k := by simp

/-- Bits of a quotient by `2^k`. -/
theorem testbit_ediv_two_pow (x : Int) (k : Nat) (i : Int) (hi : 0 ≤ i) :
    testbit (x / (2 : Int) ^ k) i = testbit x (i + k) := by
  rw [← natCast_two_pow]
  cases x with
  | ofNat m =>
    rw [show Int.ofNat m = ((m : Nat) : Int) from rfl, ← Int.natCast_ediv,
      testbit_ofNat _ _ hi, testbit_ofNat _ _ (by omega), Nat.testBit_div_two_pow]
    congr 1; omega
  | negSucc m =>
    rw [Int.negSucc_ediv _ (by have := Nat.two_pow_pos k; omega),
      show (m : Int).ediv ((2 ^ k : Nat) : Int) = ((m / 2 ^ k : Nat) : Int) from
        (Int.natCast_ediv m (2 ^ k)).symm,
      show -(((m / 2 ^ k : Nat) : Int) + 1) = Int.negSucc (m / 2 ^ k) by rw [Int.negSucc_eq],
      testbit_negSucc _ _ hi, testbit_negSucc _ _ (by omega), Nat.testBit_div_two_pow]
    congr 2; omega

/-- Bits of a remainder by `2^k`. -/
theorem testbit_emod_two_pow (x : Int) (k : Nat) (i : Int) (hi : 0 ≤ i) :
    testbit (x % (2 : Int) ^ k) i = (decide (i < k) && testbit x i) := by
  rw [← natCast_two_pow]
  have hk := Nat.two_pow_pos k
  cases x with
  | ofNat m =>
    rw [show Int.ofNat m = ((m : Nat) : Int) from rfl, ← Int.natCast_emod,
      testbit_ofNat _ _ hi, testbit_ofNat _ _ hi, Nat.testBit_mod_two_pow]
    congr 1; simp only [decide_eq_decide]; omega
  | negSucc m =>
    rw [Int.negSucc_emod _ (by omega)]
    have hr : m % 2 ^ k < 2 ^ k := Nat.mod_lt _ hk
    rw [show (((2 ^ k : Nat) : Int) - 1 - ((m : Int) % ((2 ^ k : Nat) : Int))) =
        ((2 ^ k - (m % 2 ^ k + 1) : Nat) : Int) by rw [← Int.natCast_emod]; omega,
      testbit_ofNat _ _ hi, testbit_negSucc _ _ hi, Nat.testBit_two_pow_sub_succ hr,
      Nat.testBit_mod_two_pow]
    have : (decide (i.toNat < k)) = decide (i < (k : Int)) := by simp only [decide_eq_decide]; omega
    rw [this]; cases decide (i < (k : Int)) <;> rfl

/-- Bits of a product by `2^k`. -/
theorem testbit_mul_two_pow (x : Int) (k : Nat) (i : Int) (hi : 0 ≤ i) :
    testbit (x * (2 : Int) ^ k) i = if i < k then false else testbit x (i - k) := by
  split
  · rename_i hlt
    rw [testbit_spec _ _ hi]
    have hk : k = i.toNat + (k - i.toNat) := by omega
    rw [hk, Int.pow_add, Int.mul_comm ((2 : Int) ^ i.toNat), ← Int.mul_assoc,
      Int.mul_ediv_cancel _ (by have := two_pow_pos' i.toNat; omega), odd_spec]
    have : (k - i.toNat) = (k - i.toNat - 1) + 1 := by omega
    rw [this, Int.pow_succ]
    simp only [decide_eq_false_iff_not]
    rw [← Int.mul_assoc, Int.mul_emod_left]; decide
  · rename_i hge
    rw [testbit_spec _ _ hi, testbit_spec _ _ (by omega)]
    have hk : i.toNat = k + (i - k).toNat := by omega
    rw [hk, Int.pow_add, Int.mul_comm x, Int.mul_ediv_mul_of_pos _ _ (two_pow_pos' k)]

theorem shiftl_spec (a n m : Int) (hm : 0 ≤ m) : testbit (shiftl a n) m = testbit a (m - n) := by
  unfold shiftl
  split
  · rename_i hn
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.pow_nonneg (by decide)), testbit_ediv_two_pow _ _ _ hm]
    congr 1; omega
  · rename_i hn
    rw [testbit_mul_two_pow _ _ _ hm]
    split
    · rw [testbit_neg_r]; omega
    · congr 1; omega

theorem shiftr_spec (a n m : Int) (hm : 0 ≤ m) : testbit (shiftr a n) m = testbit a (m + n) := by
  rw [shiftr, shiftl_spec _ _ _ hm]; congr 1; omega

theorem testbit_natCast_large (m : Nat) (i : Int) (h : m < 2 ^ i.toNat) :
    testbit (m : Int) i = false := by
  by_cases hi : i < 0
  · exact testbit_neg_r _ _ hi
  · rw [testbit_ofNat _ _ (by omega)]; exact Nat.testBit_lt_two_pow h

/-- Two integers with the same bits are equal (Rocq's `Z.bits_inj'`). -/
theorem bits_inj' (x y : Int) (h : ∀ i, 0 ≤ i → testbit x i = testbit y i) : x = y := by
  have hn : ∀ i : Nat, testbit x i = testbit y i := fun i => h i (by omega)
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      congr 1; apply Nat.eq_of_testBit_eq; intro i
      have := hn i; rwa [testbit_ofNat' _ _ (by omega), testbit_ofNat' _ _ (by omega),
        Int.toNat_natCast] at this
    | negSucc n =>
      exfalso
      have := hn (m + n)
      rw [testbit_ofNat' _ _ (by omega), testbit_negSucc _ _ (by omega), Int.toNat_natCast,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m n))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left n m)))] at this
      exact absurd this (by decide)
  | negSucc m =>
    cases y with
    | ofNat n =>
      exfalso
      have := hn (m + n)
      rw [testbit_ofNat' _ _ (by omega), testbit_negSucc _ _ (by omega), Int.toNat_natCast,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m n))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left n m)))] at this
      exact absurd this (by decide)
    | negSucc n =>
      congr 1; apply Nat.eq_of_testBit_eq; intro i
      have := hn i; rw [testbit_negSucc _ _ (by omega), testbit_negSucc _ _ (by omega),
        Int.toNat_natCast] at this
      simpa using this

end Z

/-! # Useful tactics -/

-- Rocq: Ltac inv H := inversion H; clear H; subst.
-- Rocq: Ltac predSpec pred predspec x y := generalize (predspec x y); case (pred x y); intro.
-- Rocq: Ltac caseEq name := generalize (eq_refl name); pattern name at -1 in |- *; case name.
-- Rocq: Ltac destructEq name := destruct name eqn:?.
-- Rocq: Ltac decEq := match goal with | [ |- _ = _ ] => f_equal | ... end.
-- Rocq: Ltac byContradiction := exfalso.

theorem modusponens : ∀ (P Q : Prop), P → (P → Q) → Q := fun _ _ hp hpq => hpq hp

-- Rocq: Ltac exploit x := refine (modusponens _ _ (x _ _ ... _) _) || ... || refine (modusponens _ _ (x _) _).

/-! # Definitions and theorems over the type `positive` -/

/-- Lean: Rocq's `{x = y} + {x <> y}` is `Decidable (x = y)`. Rocq `if peq x y then a else b` is
Lean `if x = y then a else b`, whose decision procedure is this instance. -/
abbrev peq : ∀ (x y : positive), Decidable (x = y) := Nat.decEq
-- Rocq: Global Opaque peq.

theorem peq_true :
    ∀ {A : Type} (x : positive) (a b : A), (if x = x then a else b) = a := by
  intros; simp

theorem peq_false :
    ∀ {A : Type} (x y : positive) (a b : A), x ≠ y → (if x = y then a else b) = b := by
  intros _ _ _ _ _ h; simp [h]

abbrev Plt (x y : positive) : Prop := x < y

theorem Plt_ne :
    ∀ (x y : positive), Plt x y → x ≠ y := by
  intro x y h; extlia
-- Rocq: Global Hint Resolve Plt_ne: coqlib.

theorem Plt_trans :
    ∀ (x y z : positive), Plt x y → Plt y z → Plt x z := fun _ _ _ => Nat.lt_trans

theorem Plt_succ :
    ∀ (x : positive), Plt x (x + 1) := fun x => Nat.lt_succ_self x
-- Rocq: Global Hint Resolve Plt_succ: coqlib.

theorem Plt_trans_succ :
    ∀ (x y : positive), Plt x y → Plt x (y + 1) := by
  intro x y h; extlia
-- Rocq: Global Hint Resolve Plt_succ: coqlib.

theorem Plt_succ_inv :
    ∀ (x y : positive), Plt x (y + 1) → Plt x y ∨ x = y := by
  intro x y h; extlia

abbrev plt (x y : positive) : Decidable (Plt x y) := Nat.decLt x y
-- Rocq: Global Opaque plt.

abbrev Ple (x y : positive) : Prop := x ≤ y

theorem Ple_refl : ∀ (p : positive), Ple p p := Nat.le_refl

theorem Ple_trans : ∀ (p q r : positive), Ple p q → Ple q r → Ple p r := fun _ _ _ => Nat.le_trans

theorem Plt_Ple : ∀ (p q : positive), Plt p q → Ple p q := fun _ _ => Nat.le_of_lt

theorem Ple_succ : ∀ (p : positive), Ple p (p + 1) := fun p => Nat.le_succ p

theorem Plt_Ple_trans :
    ∀ (p q r : positive), Plt p q → Ple q r → Plt p r := fun _ _ _ => Nat.lt_of_lt_of_le

theorem Plt_strict : ∀ p, ¬ Plt p p := Nat.lt_irrefl

-- Rocq: Global Hint Resolve Ple_refl Plt_Ple Ple_succ Plt_strict: coqlib.
-- Rocq: Ltac extlia := unfold Plt, Ple in *; lia.   (Lean: `simp only [Plt, Ple] at *; omega`)

/-! Peano recursion over positive numbers. -/

section POSITIVE_ITERATION

theorem Plt_wf : WellFounded Plt := (measure id).wf

variable {A : Type}
variable (v1 : A)
variable (f : positive → A → A)

/-- Lean: `positive = Nat`, so the hypothesis `0 < x` restores the type of `x`. -/
theorem Ppred_Plt :
    ∀ x, 0 < x → x ≠ 1 → Plt (x - 1) x := by
  intro x h0 h1; extlia

/-- Lean: Rocq's `match peq x xH with left EQ => ... | right NOTEQ => ...`; the key `0`, which is
not a `positive`, is mapped to `v1` as well. -/
private def iter (x : positive) (P : ∀ y, Plt y x → A) : A :=
  if h : x ≤ 1 then v1
  else f (x - 1) (P (x - 1) (Ppred_Plt x (by extlia) (by extlia)))

def positive_rec (x : positive) : A :=
  iter v1 f x (fun y _ => positive_rec y)
termination_by x
decreasing_by assumption

theorem unroll_positive_rec :
    ∀ x,
    positive_rec v1 f x = iter v1 f x (fun y _ => positive_rec v1 f y) := by
  intro x; rw [positive_rec]

theorem positive_rec_base :
    positive_rec v1 f 1 = v1 := by
  rw [unroll_positive_rec]; simp [iter]

theorem positive_rec_succ :
    ∀ x, 0 < x → positive_rec v1 f (x + 1) = f x (positive_rec v1 f x) := by
  intro x hx
  rw [unroll_positive_rec]
  simp only [iter]
  rw [dif_neg (by extlia)]
  simp

theorem positive_Peano_ind :
    ∀ (P : positive → Prop),
    P 1 →
    (∀ x, 0 < x → P x → P (x + 1)) →
    ∀ x, 0 < x → P x := by
  intro P h1 hs x
  induction x with
  | zero => intro hx; exact absurd hx (Nat.lt_irrefl 0)
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact h1
    · exact hs n h (ih h)

end POSITIVE_ITERATION

/-! # Definitions and theorems over the type `Z` -/

abbrev zeq : ∀ (x y : Int), Decidable (x = y) := Int.decEq

theorem zeq_true :
    ∀ {A : Type} (x : Int) (a b : A), (if x = x then a else b) = a := by
  intros; simp

theorem zeq_false :
    ∀ {A : Type} (x y : Int) (a b : A), x ≠ y → (if x = y then a else b) = b := by
  intros _ _ _ _ _ h; simp [h]

-- Rocq: Open Scope Z_scope.

/-- Lean: Rocq's `{x < y} + {x >= y}` is `Decidable (x < y)`. -/
abbrev zlt : ∀ (x y : Int), Decidable (x < y) := Int.decLt

theorem zlt_true :
    ∀ {A : Type} (x y : Int) (a b : A),
    x < y → (if x < y then a else b) = a := by
  intros _ _ _ _ _ h; simp [h]

theorem zlt_false :
    ∀ {A : Type} (x y : Int) (a b : A),
    x ≥ y → (if x < y then a else b) = b := by
  intros _ _ _ _ _ h; simp [Int.not_lt.mpr h]

/-- Lean: Rocq's `{x <= y} + {x > y}` is `Decidable (x ≤ y)`. -/
abbrev zle : ∀ (x y : Int), Decidable (x ≤ y) := Int.decLe

theorem zle_true :
    ∀ {A : Type} (x y : Int) (a b : A),
    x ≤ y → (if x ≤ y then a else b) = a := by
  intros _ _ _ _ _ h; simp [h]

theorem zle_false :
    ∀ {A : Type} (x y : Int) (a b : A),
    x > y → (if x ≤ y then a else b) = b := by
  intros _ _ _ _ _ h; simp [Int.not_le.mpr h]

/-! Properties of powers of two. -/

theorem two_power_nat_O : two_power_nat 0 = 1 := rfl

theorem two_power_nat_pos : ∀ n : Nat, two_power_nat n > 0 := by
  intro n; simp only [two_power_nat]; exact Int.pow_pos (by decide)

theorem two_power_nat_two_p :
    ∀ x, two_power_nat x = two_p (x : Int) := by
  intro x; simp [two_power_nat, two_p]; omega

-- Lean: `two_p` on a nonnegative argument, used by the `two_p` lemmas below.
private theorem two_p_nonneg_eq (x : Int) (h : 0 ≤ x) : two_p x = 2 ^ x.toNat := by
  simp [two_p, Int.not_lt.mpr h]

-- Lean: monotonicity of `2 ^ n` on `Int` (Lean core has no such lemma).
private theorem pow_two_mono (m n : Nat) (h : m ≤ n) : (2 : Int) ^ m ≤ 2 ^ n := by
  have : (2 : Int) ^ n = 2 ^ m * 2 ^ (n - m) := by
    rw [← Int.pow_add]; congr 1; omega
  rw [this]
  have h1 : (0 : Int) < 2 ^ m := Int.pow_pos (by decide)
  have h2 : (1 : Int) ≤ 2 ^ (n - m) := Int.pow_pos (by decide)
  calc (2 : Int) ^ m = 2 ^ m * 1 := (Int.mul_one _).symm
    _ ≤ 2 ^ m * 2 ^ (n - m) := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt h1)

theorem two_p_monotone :
    ∀ x y, 0 ≤ x ∧ x ≤ y → two_p x ≤ two_p y := by
  intro x y ⟨h0, h1⟩
  rw [two_p_nonneg_eq x h0, two_p_nonneg_eq y (by omega)]
  exact pow_two_mono _ _ (by omega)

theorem two_p_monotone_strict :
    ∀ x y, 0 ≤ x ∧ x < y → two_p x < two_p y := by
  intro x y ⟨h0, h1⟩
  rw [two_p_nonneg_eq x h0, two_p_nonneg_eq y (by omega)]
  have hm := pow_two_mono x.toNat (y.toNat - 1) (by omega)
  have : (2 : Int) ^ y.toNat = 2 ^ (y.toNat - 1) * 2 := by
    rw [← Int.pow_succ]; congr 1; omega
  have hp : (0 : Int) < 2 ^ (y.toNat - 1) := Int.pow_pos (by decide)
  omega

-- Lean: `n < 2 ^ n`, for `two_p_strict`.
private theorem nat_lt_two_pow' (n : Nat) : (n : Int) < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; push_cast; omega

theorem two_p_strict :
    ∀ x, x ≥ 0 → x < two_p x := by
  intro x hx
  rw [two_p_nonneg_eq x hx]
  have := nat_lt_two_pow' x.toNat
  rw [Int.toNat_of_nonneg hx] at this; exact this

theorem two_p_strict_2 :
    ∀ x, x ≥ 0 → 2 * x - 1 < two_p x := by
  intro x hx
  rcases (show x = 0 ∨ x - 1 ≥ 0 by omega) with h | h
  · subst h; decide
  · have h1 := two_p_strict (x - 1) h
    rw [two_p_nonneg_eq x hx]
    rw [two_p_nonneg_eq _ h] at h1
    have : (2 : Int) ^ x.toNat = 2 ^ (x - 1).toNat * 2 := by
      rw [← Int.pow_succ]; congr 1; omega
    omega

theorem two_p_is_exp_2 :
    ∀ x y, 0 ≤ x ∧ x ≤ y → two_p (y - x) = zdiv (two_p y) (two_p x) := by
  intro x y ⟨h0, h1⟩
  rw [two_p_nonneg_eq x h0, two_p_nonneg_eq y (by omega), two_p_nonneg_eq _ (by omega)]
  have hp : (0 : Int) < 2 ^ x.toNat := Int.pow_pos (by decide)
  have : (2 : Int) ^ y.toNat = 2 ^ (y - x).toNat * 2 ^ x.toNat := by
    rw [← Int.pow_add]; congr 1; omega
  rw [this, zdiv, Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hp),
    Int.mul_ediv_cancel _ (by omega)]

/-! Properties of `Zmin` and `Zmax` -/

theorem Zmin_spec :
    ∀ x y : Int, min x y = if x < y then x else y := by
  intro x y; simp only [Int.min_def]; split <;> split <;> omega

theorem Zmax_spec :
    ∀ x y : Int, max x y = if y < x then x else y := by
  intro x y; simp only [Int.max_def]; split <;> split <;> omega

theorem Zmax_bound_l :
    ∀ x y z : Int, x ≤ y → x ≤ max y z := by
  intro x y z h; omega
theorem Zmax_bound_r :
    ∀ x y z : Int, x ≤ z → x ≤ max y z := by
  intro x y z h; omega

/-! Properties of Euclidean division and modulus. -/

-- Lean: for a positive divisor, `zdiv`/`zmod` (floor) are Lean's `/`/`%` (Euclidean).
private theorem zdiv_pos (a b : Int) (h : b > 0) : zdiv a b = a / b :=
  Int.fdiv_eq_ediv_of_nonneg a (Int.le_of_lt h)
private theorem zmod_pos (a b : Int) (h : b > 0) : zmod a b = a % b :=
  Int.fmod_eq_emod_of_nonneg a (Int.le_of_lt h)

theorem Z_div_mod_eq : ∀ a b : Int,
    b > 0 → a = (b * zdiv a b + zmod a b) := by
  intro a b h
  rw [zdiv_pos a b h, zmod_pos a b h, Int.add_comm, Int.emod_add_mul_ediv]

theorem Zmod_unique :
    ∀ x y a b : Int,
    x = a * y + b → 0 ≤ b ∧ b < y → zmod x y = b := by
  intro x y a b hx ⟨h0, h1⟩
  rw [zmod_pos x y (by omega), hx, Int.add_comm, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt h0 h1]

theorem Zdiv_unique :
    ∀ x y a b : Int,
    x = a * y + b → 0 ≤ b ∧ b < y → zdiv x y = a := by
  intro x y a b hx ⟨h0, h1⟩
  rw [zdiv_pos x y (by omega), hx, Int.add_comm, Int.add_mul_ediv_right _ _ (by omega),
    Int.ediv_eq_zero_of_lt h0 h1, Int.zero_add]

theorem Zdiv_Zdiv :
    ∀ a b c : Int,
    b > 0 → c > 0 → zdiv (zdiv a b) c = zdiv a (b * c) := by
  intro a b c hb hc
  rw [zdiv_pos _ _ hb, zdiv_pos _ _ hc, zdiv_pos _ _ (Int.mul_pos hb hc),
    Int.ediv_ediv_of_nonneg (Int.le_of_lt hb)]

theorem Zdiv_interval_1 :
    ∀ lo hi a b : Int,
    lo ≤ 0 → hi > 0 → b > 0 →
    lo * b ≤ a ∧ a < hi * b →
    lo ≤ zdiv a b ∧ zdiv a b < hi := by
  intro lo hi a b _ _ hb ⟨h1, h2⟩
  rw [zdiv_pos _ _ hb]
  constructor
  · exact (Int.le_ediv_iff_mul_le hb).mpr h1
  · exact (Int.ediv_lt_iff_lt_mul hb).mpr h2

theorem Zdiv_interval_2 :
    ∀ lo hi a b : Int,
    lo ≤ a ∧ a ≤ hi → lo ≤ 0 → hi ≥ 0 → b > 0 →
    lo ≤ zdiv a b ∧ zdiv a b ≤ hi := by
  intro lo hi a b ⟨h1, h2⟩ hlo hhi hb
  have hlob : lo * b ≤ lo * 1 := Int.mul_le_mul_of_nonpos_left hlo (by omega)
  have hhib : (hi + 1) * 1 ≤ (hi + 1) * b := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have := Zdiv_interval_1 lo (hi + 1) a b hlo (by omega) hb ⟨by omega, by omega⟩
  omega

theorem Zmod_recombine :
    ∀ x a b : Int,
    a > 0 → b > 0 →
    zmod x (a * b) = zmod (zdiv x b) a * b + zmod x b := by
  intro x a b ha hb
  rw [zmod_pos _ _ (Int.mul_pos ha hb), zmod_pos _ _ ha, zdiv_pos _ _ hb, zmod_pos _ _ hb]
  have hx := Int.emod_add_mul_ediv x b
  have hq := Int.emod_add_mul_ediv (x / b) a
  have hr0 := Int.emod_nonneg x (b := b) (by omega)
  have hr1 := Int.emod_lt_of_pos x hb
  have hq0 := Int.emod_nonneg (x / b) (b := a) (by omega)
  have hq1 := Int.emod_lt_of_pos (x / b) ha
  have hle : x / b % a * b ≤ (a - 1) * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  rw [Int.sub_mul, Int.one_mul] at hle
  have hnn : 0 ≤ x / b % a * b := Int.mul_nonneg hq0 (by omega)
  exact ((Int.ediv_emod_unique (q := x / b / a) (Int.mul_pos ha hb)).mpr ⟨by grind, by omega, by omega⟩).2

/-! Properties of divisibility. -/

theorem Zdivide_interval :
    ∀ a b c : Int,
    0 < c → 0 ≤ a ∧ a < b → (c ∣ a) → (c ∣ b) → 0 ≤ a ∧ a ≤ b - c := by
  intro a b c hc ⟨h0, h1⟩ ⟨x, hx⟩ ⟨y, hy⟩
  subst hx hy
  have : x < y := Int.lt_of_mul_lt_mul_left h1 (Int.le_of_lt hc)
  have : c * x ≤ c * (y - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hc)
  rw [Int.mul_sub, Int.mul_one] at this
  exact ⟨h0, this⟩

/-! Conversion from `Z` to `nat`. -/

theorem Z_to_nat_neg :
    ∀ n : Int, n ≤ 0 → n.toNat = 0 := fun _ h => Int.toNat_of_nonpos h

theorem Z_to_nat_max :
    ∀ z : Int, (z.toNat : Int) = max z 0 := by
  intro z; omega

/-- Alignment: `align n amount` returns the smallest multiple of `amount`
  greater than or equal to `n`. -/
def align (n : Int) (amount : Int) :=
  zdiv (n + amount - 1) amount * amount

theorem align_le : ∀ x y : Int, y > 0 → x ≤ align x y := by
  intro x y hy
  simp only [align]; rw [zdiv_pos _ _ hy]
  have h1 := Int.emod_add_mul_ediv (x + y - 1) y
  have h2 := Int.emod_lt_of_pos (x + y - 1) hy
  rw [Int.mul_comm]; omega

theorem align_divides : ∀ x y : Int, y > 0 → (y ∣ align x y) := by
  intro x y _; exact ⟨_, Int.mul_comm _ _⟩

theorem align_lt : ∀ x y : Int, y > 0 → align x y < x + y := by
  intro x y hy
  simp only [align]; rw [zdiv_pos _ _ hy]
  have h1 := Int.emod_add_mul_ediv (x + y - 1) y
  have h2 := Int.emod_nonneg (x + y - 1) (b := y) (by omega)
  rw [Int.mul_comm]; omega

theorem align_same :
    ∀ x y : Int, y > 0 → (y ∣ x) → align x y = x := by
  intro x y hy ⟨k, hk⟩
  subst hk
  simp only [align]; rw [zdiv_pos _ _ hy]
  have : y * k + y - 1 = (y - 1) + k * y := by rw [Int.mul_comm]; omega
  rw [this, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
    Int.zero_add, Int.mul_comm]

/-- Floor: `floor n amount` returns the greatest multiple of `amount`
    less than or equal to `n`. -/
def floor (n : Int) (amount : Int) := zdiv n amount * amount

theorem floor_interval :
    ∀ x y : Int, y > 0 → floor x y ≤ x ∧ x < floor x y + y := by
  intro x y hy
  simp only [floor]; rw [zdiv_pos _ _ hy]
  have h1 := Int.emod_add_mul_ediv x y
  have h2 := Int.emod_lt_of_pos x hy
  have h3 := Int.emod_nonneg x (b := y) (by omega)
  rw [Int.mul_comm]; omega

theorem floor_divides :
    ∀ x y : Int, y > 0 → (y ∣ floor x y) := by
  intro x y _; exact ⟨_, Int.mul_comm _ _⟩

theorem floor_same :
    ∀ x y : Int, y > 0 → (y ∣ x) → floor x y = x := by
  intro x y hy h
  simp only [floor]; rw [zdiv_pos _ _ hy]; exact Int.ediv_mul_cancel h

theorem floor_align_interval :
    ∀ x y : Int, y > 0 →
    floor x y ≤ align x y ∧ align x y ≤ floor x y + y := by
  intro x y hy
  simp only [floor, align]; rw [zdiv_pos _ _ hy, zdiv_pos _ _ hy]
  have A : ∀ a b : Int, a ≤ b → a / y * y ≤ b / y * y := fun a b h =>
    Int.mul_le_mul_of_nonneg_right (Int.ediv_le_ediv hy h) (by omega)
  have E : x / y * y + y = (x + 1 * y) / y * y := by
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.add_mul]; omega
  rw [E]
  exact ⟨A _ _ (by omega), A _ _ (by omega)⟩

/-! # Definitions and theorems on the data types `option`, `sum` and `list` -/

-- Rocq: Set Implicit Arguments.

/-! Comparing option types. -/

def option_eq {A : Type} (eqA : ∀ (x y : A), Decidable (x = y)) :
    ∀ (x y : Option A), Decidable (x = y)
  | none, none => isTrue rfl
  | none, some _ => isFalse (by simp)
  | some _, none => isFalse (by simp)
  | some x, some y =>
    match eqA x y with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by simp [h])
-- Rocq: Global Opaque option_eq.

/-! Lifting a relation to an option type. -/

inductive option_rel {A B : Type} (R : A → B → Prop) : Option A → Option B → Prop
  | option_rel_none : option_rel R none none
  | option_rel_some : ∀ x y, R x y → option_rel R (some x) (some y)
export option_rel (option_rel_none option_rel_some)

/-! Mapping a function over an option type. -/

def option_map {A B : Type} (f : A → B) (x : Option A) : Option B :=
  match x with
  | none => none
  | some y => some (f y)

/-! Mapping a function over a sum type. -/

def sum_left_map {A B C : Type} (f : A → B) (x : A ⊕ C) : B ⊕ C :=
  match x with
  | .inl y => .inl (f y)
  | .inr z => .inr z

/-! Properties of `List.nth` (n-th element of a list). -/

-- Rocq: Global Hint Resolve in_eq in_cons: coqlib.

theorem nth_error_in :
    ∀ {A : Type} (n : Nat) (l : List A) (x : A),
    l[n]? = some x → x ∈ l := by
  intro A n l x h; exact List.mem_of_getElem? h
-- Rocq: Global Hint Resolve nth_error_in: coqlib.

theorem nth_error_nil :
    ∀ {A : Type} (idx : Nat), ([] : List A)[idx]? = none := by
  intros; rfl
-- Rocq: Global Hint Resolve nth_error_nil: coqlib.

/-! Compute the length of a list, with result in `Z`. -/

def list_length_z_aux {A : Type} (l : List A) (acc : Int) : Int :=
  match l with
  | [] => acc
  | _ :: tl => list_length_z_aux tl (acc + 1)

theorem list_length_z_aux_shift :
    ∀ {A : Type} (l : List A) n m,
    list_length_z_aux l n = list_length_z_aux l m + (n - m) := by
  intro A l
  induction l with
  | nil => intro n m; simp only [list_length_z_aux]; omega
  | cons _ tl ih => intro n m; simp only [list_length_z_aux]; rw [ih (n + 1) (m + 1)]; omega

def list_length_z {A : Type} (l : List A) : Int :=
  list_length_z_aux l 0

theorem list_length_z_cons :
    ∀ {A : Type} (hd : A) (tl : List A),
    list_length_z (hd :: tl) = list_length_z tl + 1 := by
  intros; simp only [list_length_z, list_length_z_aux]; rw [list_length_z_aux_shift _ (0 + 1) 0]; omega

theorem list_length_z_pos :
    ∀ {A : Type} (l : List A),
    list_length_z l ≥ 0 := by
  intro A l
  induction l with
  | nil => simp [list_length_z, list_length_z_aux]
  | cons _ _ ih => rw [list_length_z_cons]; omega

theorem list_length_z_map :
    ∀ {A B : Type} (f : A → B) (l : List A),
    list_length_z (l.map f) = list_length_z l := by
  intro A B f l
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, list_length_z_cons, ih]

/-- Extract the n-th element of a list, as `List.nth_error` does,
    but the index `n` is of type `Z`. -/
def list_nth_z {A : Type} (l : List A) (n : Int) : Option A :=
  match l with
  | [] => none
  | hd :: tl => if n = 0 then some hd else list_nth_z tl (n - 1)

theorem list_nth_z_in :
    ∀ {A : Type} (l : List A) n x,
    list_nth_z l n = some x → x ∈ l := by
  intro A l
  induction l with
  | nil => intro n x h; simp [list_nth_z] at h
  | cons hd tl ih =>
    intro n x h
    simp only [list_nth_z] at h
    split at h
    · simp at h; simp [h]
    · exact List.mem_cons_of_mem _ (ih _ _ h)

theorem list_nth_z_map :
    ∀ {A B : Type} (f : A → B) (l : List A) n,
    list_nth_z (l.map f) n = option_map f (list_nth_z l n) := by
  intro A B f l
  induction l with
  | nil => intro n; rfl
  | cons hd tl ih =>
    intro n; simp only [List.map_cons, list_nth_z]
    split
    · rfl
    · exact ih _

theorem list_nth_z_range :
    ∀ {A : Type} (l : List A) n x,
    list_nth_z l n = some x → 0 ≤ n ∧ n < list_length_z l := by
  intro A l
  induction l with
  | nil => intro n x h; simp [list_nth_z] at h
  | cons hd tl ih =>
    intro n x h
    rw [list_length_z_cons]
    simp only [list_nth_z] at h
    split at h
    · have := list_length_z_pos tl
      omega
    · have := ih _ _ h
      omega

/-! Properties of `List.incl` (list inclusion). -/

theorem incl_cons_inv :
    ∀ {A : Type} (a : A) (b c : List A),
    (a :: b) ⊆ c → b ⊆ c := by
  intro A a b c h x hx; exact h (List.mem_cons_of_mem _ hx)
-- Rocq: Global Hint Resolve incl_cons_inv: coqlib.

theorem incl_app_inv_l :
    ∀ {A : Type} (l1 l2 m : List A),
    (l1 ++ l2) ⊆ m → l1 ⊆ m := by
  intro A l1 l2 m h x hx; exact h (List.mem_append_left _ hx)

theorem incl_app_inv_r :
    ∀ {A : Type} (l1 l2 m : List A),
    (l1 ++ l2) ⊆ m → l2 ⊆ m := by
  intro A l1 l2 m h x hx; exact h (List.mem_append_right _ hx)

-- Rocq: Global Hint Resolve  incl_tl incl_refl incl_app_inv_l incl_app_inv_r: coqlib.

theorem incl_same_head :
    ∀ {A : Type} (x : A) (l1 l2 : List A),
    l1 ⊆ l2 → (x :: l1) ⊆ (x :: l2) := by
  intro A x l1 l2 h y hy
  rcases List.mem_cons.mp hy with h' | h'
  · subst h'; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h h')

/-! Properties of `List.map` (mapping a function over a list). -/

theorem list_map_exten :
    ∀ {A B : Type} (f f' : A → B) (l : List A),
    (∀ x, x ∈ l → f x = f' x) →
    l.map f' = l.map f := by
  intro A B f f' l h; exact (List.map_congr_left h).symm

theorem list_map_compose :
    ∀ {A B C : Type} (f : A → B) (g : B → C) (l : List A),
    (l.map f).map g = l.map (fun x => g (f x)) := by
  intros; simp [List.map_map]

theorem list_map_identity :
    ∀ {A : Type} (l : List A),
    l.map (fun (x : A) => x) = l := by
  intros; simp

theorem list_map_nth :
    ∀ {A B : Type} (f : A → B) (l : List A) (n : Nat),
    (l.map f)[n]? = option_map f l[n]? := by
  intro A B f l n; rw [List.getElem?_map]; cases l[n]? <;> rfl

theorem list_length_map :
    ∀ {A B : Type} (f : A → B) (l : List A),
    (l.map f).length = l.length := by
  intros; simp

theorem list_in_map_inv :
    ∀ {A B : Type} (f : A → B) (l : List A) (y : B),
    y ∈ l.map f → ∃ x : A, y = f x ∧ x ∈ l := by
  intro A B f l y h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨x, rfl, hx⟩

theorem list_append_map :
    ∀ {A B : Type} (f : A → B) (l1 l2 : List A),
    (l1 ++ l2).map f = l1.map f ++ l2.map f := by
  intros; simp

theorem list_append_map_inv :
    ∀ {A B : Type} (f : A → B) (m1 m2 : List B) (l : List A),
    l.map f = m1 ++ m2 →
    ∃ l1, ∃ l2, l1.map f = m1 ∧ l2.map f = m2 ∧ l = l1 ++ l2 := by
  intro A B f m1 m2 l h
  obtain ⟨l1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h
  exact ⟨l1, l2, h1, h2, rfl⟩

/-! Properties of `List.app` (concatenation) -/

theorem app_ass :
    ∀ {A : Type} (l1 l2 l3 : List A), (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3) := by
  intros; simp

theorem list_append_injective_l :
    ∀ {A : Type} (l1 l2 l1' l2' : List A),
    l1 ++ l2 = l1' ++ l2' → l1.length = l1'.length → l1 = l1' ∧ l2 = l2' := by
  intro A l1 l2 l1' l2' h hl
  exact List.append_inj h hl

theorem list_append_injective_r :
    ∀ {A : Type} (l1 l2 l1' l2' : List A),
    l1 ++ l2 = l1' ++ l2' → l2.length = l2'.length → l1 = l1' ∧ l2 = l2' := by
  intro A l1 l2 l1' l2' h hl
  exact List.append_inj' h hl

/-! Folding a function over a list -/

section LIST_FOLD

variable {A B : Type}
variable (f : A → B → B)

/-- This is exactly `List.fold_left` from Coq's standard library,
  with `f` taking arguments in a different order. -/
def list_fold_left (accu : B) (l : List A) : B :=
  match l with
  | [] => accu
  | x :: l' => list_fold_left (f x accu) l'

/-- This is exactly `List.fold_right` from Coq's standard library,
  except that it runs in constant stack space. -/
def list_fold_right (l : List A) (base : B) : B :=
  list_fold_left f base l.reverse

theorem list_fold_left_app :
    ∀ l1 l2 accu,
    list_fold_left f accu (l1 ++ l2) = list_fold_left f (list_fold_left f accu l1) l2 := by
  intro l1
  induction l1 with
  | nil => intros; rfl
  | cons x l1 ih => intro l2 accu; exact ih l2 (f x accu)

theorem list_fold_right_eq :
    ∀ l base,
    list_fold_right f l base =
    match l with | [] => base | x :: l' => f x (list_fold_right f l' base) := by
  intro l base
  cases l with
  | nil => rfl
  | cons x l' =>
    simp only [list_fold_right, List.reverse_cons, list_fold_left_app]; rfl

theorem list_fold_right_spec :
    ∀ l base, list_fold_right f l base = List.foldr f base l := by
  intro l
  induction l with
  | nil => intro; rfl
  | cons x l ih => intro base; rw [list_fold_right_eq]; simp [ih]

end LIST_FOLD

/-! Properties of list membership. -/

theorem in_cns :
    ∀ {A : Type} (x y : A) (l : List A), x ∈ (y :: l) ↔ y = x ∨ x ∈ l := by
  intros; simp [eq_comm]

theorem in_app :
    ∀ {A : Type} (x : A) (l1 l2 : List A), x ∈ (l1 ++ l2) ↔ x ∈ l1 ∨ x ∈ l2 := by
  intros; simp

theorem list_in_insert :
    ∀ {A : Type} (x : A) (l1 l2 : List A) (y : A),
    x ∈ (l1 ++ l2) → x ∈ (l1 ++ y :: l2) := by
  intro A x l1 l2 y h; simp at h ⊢; rcases h with h | h <;> simp [h]

/-- `list_disjoint l1 l2` holds iff `l1` and `l2` have no elements
  in common. -/
def list_disjoint {A : Type} (l1 l2 : List A) : Prop :=
  ∀ (x y : A), x ∈ l1 → y ∈ l2 → x ≠ y

theorem list_disjoint_cons_l :
    ∀ {A : Type} (a : A) (l1 l2 : List A),
    list_disjoint l1 l2 → a ∉ l2 → list_disjoint (a :: l1) l2 := by
  intro A a l1 l2 h ha x y hx hy
  rcases List.mem_cons.mp hx with rfl | hx
  · intro e; subst e; exact ha hy
  · exact h x y hx hy

theorem list_disjoint_cons_r :
    ∀ {A : Type} (a : A) (l1 l2 : List A),
    list_disjoint l1 l2 → a ∉ l1 → list_disjoint l1 (a :: l2) := by
  intro A a l1 l2 h ha x y hx hy
  rcases List.mem_cons.mp hy with rfl | hy
  · intro e; subst e; exact ha hx
  · exact h x y hx hy

theorem list_disjoint_cons_left :
    ∀ {A : Type} (a : A) (l1 l2 : List A),
    list_disjoint (a :: l1) l2 → list_disjoint l1 l2 := by
  intro A a l1 l2 h x y hx hy; exact h x y (List.mem_cons_of_mem _ hx) hy

theorem list_disjoint_cons_right :
    ∀ {A : Type} (a : A) (l1 l2 : List A),
    list_disjoint l1 (a :: l2) → list_disjoint l1 l2 := by
  intro A a l1 l2 h x y hx hy; exact h x y hx (List.mem_cons_of_mem _ hy)

theorem list_disjoint_notin :
    ∀ {A : Type} (l1 l2 : List A) (a : A),
    list_disjoint l1 l2 → a ∈ l1 → ¬ (a ∈ l2) := by
  intro A l1 l2 a h h1 h2; exact h a a h1 h2 rfl

theorem list_disjoint_sym :
    ∀ {A : Type} (l1 l2 : List A),
    list_disjoint l1 l2 → list_disjoint l2 l1 := by
  intro A l1 l2 h x y hx hy e; exact h y x hy hx e.symm

def list_disjoint_dec {A : Type} (eqA_dec : ∀ (x y : A), Decidable (x = y)) :
    ∀ (l1 l2 : List A), Decidable (list_disjoint l1 l2)
  | [], _ => isTrue (fun _ _ hx => by simp at hx)
  | a :: l1, l2 =>
    have := eqA_dec
    if ha : a ∈ l2 then isFalse (fun h => h a a List.mem_cons_self ha rfl)
    else
      match list_disjoint_dec eqA_dec l1 l2 with
      | isTrue h => isTrue (list_disjoint_cons_l a l1 l2 h ha)
      | isFalse h => isFalse (fun h' => h (list_disjoint_cons_left a l1 l2 h'))

/-- `list_equiv l1 l2` holds iff the lists `l1` and `l2` contain the same elements. -/
def list_equiv {A : Type} (l1 l2 : List A) : Prop :=
  ∀ x, x ∈ l1 ↔ x ∈ l2

/-- `list_norepet l` holds iff the list `l` contains no repetitions,
  i.e. no element occurs twice. -/
inductive list_norepet {A : Type} : List A → Prop
  | list_norepet_nil :
      list_norepet []
  | list_norepet_cons :
      ∀ hd tl,
      ¬ (hd ∈ tl) → list_norepet tl → list_norepet (hd :: tl)
export list_norepet (list_norepet_nil list_norepet_cons)

-- Lean: the bridge with Lean core's `List.Nodup`, for the proofs below.
private theorem list_norepet_iff_nodup {A : Type} (l : List A) : list_norepet l ↔ l.Nodup := by
  induction l with
  | nil => exact ⟨fun _ => List.nodup_nil, fun _ => list_norepet_nil⟩
  | cons hd tl ih =>
    rw [List.nodup_cons]
    constructor
    · intro h; cases h with | list_norepet_cons _ _ h1 h2 => exact ⟨h1, ih.mp h2⟩
    · intro ⟨h1, h2⟩; exact list_norepet_cons _ _ h1 (ih.mpr h2)

def list_norepet_dec {A : Type} (eqA_dec : ∀ (x y : A), Decidable (x = y)) (l : List A) :
    Decidable (list_norepet l) :=
  have := eqA_dec
  decidable_of_iff _ (list_norepet_iff_nodup l).symm

theorem list_map_norepet :
    ∀ {A B : Type} (f : A → B) (l : List A),
    list_norepet l →
    (∀ x y, x ∈ l → y ∈ l → x ≠ y → f x ≠ f y) →
    list_norepet (l.map f) := by
  intro A B f l hl hf
  induction hl with
  | list_norepet_nil => exact list_norepet_nil
  | list_norepet_cons hd tl hnot _ ih =>
    refine list_norepet_cons _ _ ?_ (ih fun x y hx hy => hf x y (List.mem_cons_of_mem _ hx)
      (List.mem_cons_of_mem _ hy))
    intro hmem
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
    exact hf hd x List.mem_cons_self (List.mem_cons_of_mem _ hx)
      (fun e => hnot (e ▸ hx)) heq.symm

theorem list_norepet_append_commut :
    ∀ {A : Type} (a b : List A),
    list_norepet (a ++ b) → list_norepet (b ++ a) := by
  intro A a b h
  rw [list_norepet_iff_nodup] at *
  exact (List.perm_append_comm.nodup_iff).mp h

theorem list_norepet_app :
    ∀ {A : Type} (l1 l2 : List A),
    list_norepet (l1 ++ l2) ↔
    list_norepet l1 ∧ list_norepet l2 ∧ list_disjoint l1 l2 := by
  intro A l1 l2
  simp only [list_norepet_iff_nodup, List.nodup_append, list_disjoint]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun x y hx hy => h3 x hx y hy⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun x hx y hy => h3 x y hx hy⟩

theorem list_norepet_append :
    ∀ {A : Type} (l1 l2 : List A),
    list_norepet l1 → list_norepet l2 → list_disjoint l1 l2 →
    list_norepet (l1 ++ l2) := by
  intro A l1 l2 h1 h2 h3; exact (list_norepet_app l1 l2).mpr ⟨h1, h2, h3⟩

theorem list_norepet_append_right :
    ∀ {A : Type} (l1 l2 : List A),
    list_norepet (l1 ++ l2) → list_norepet l2 := by
  intro A l1 l2 h; exact ((list_norepet_app l1 l2).mp h).2.1

theorem list_norepet_append_left :
    ∀ {A : Type} (l1 l2 : List A),
    list_norepet (l1 ++ l2) → list_norepet l1 := by
  intro A l1 l2 h; exact ((list_norepet_app l1 l2).mp h).1

theorem list_norepet_rev :
    ∀ {A : Type} (l : List A), list_norepet l → list_norepet l.reverse := by
  intro A l h
  induction h with
  | list_norepet_nil => exact list_norepet_nil
  | list_norepet_cons hd tl hnot _ ih =>
    rw [List.reverse_cons]
    exact list_norepet_append_commut [hd] tl.reverse
      (list_norepet_cons _ _ (by simpa using hnot) ih)

/-- `is_tail l1 l2` holds iff `l2` is of the form `l ++ l1` for some `l`. -/
inductive is_tail {A : Type} : List A → List A → Prop
  | is_tail_refl :
      ∀ c, is_tail c c
  | is_tail_cons :
      ∀ i c1 c2, is_tail c1 c2 → is_tail c1 (i :: c2)
export is_tail (is_tail_refl is_tail_cons)

theorem is_tail_in :
    ∀ {A : Type} (i : A) c1 c2, is_tail (i :: c1) c2 → i ∈ c2 := by
  intro A i c1 c2 h
  induction c2 with
  | nil => cases h
  | cons a c2 ih =>
    cases h with
    | is_tail_refl => exact List.mem_cons_self
    | is_tail_cons _ _ _ h => exact List.mem_cons_of_mem _ (ih h)

theorem is_tail_cons_left :
    ∀ {A : Type} (i : A) c1 c2, is_tail (i :: c1) c2 → is_tail c1 c2 := by
  intro A i c1 c2 h
  induction c2 with
  | nil => cases h
  | cons a c2 ih =>
    cases h with
    | is_tail_refl => exact is_tail_cons _ _ _ (is_tail_refl _)
    | is_tail_cons _ _ _ h => exact is_tail_cons _ _ _ (ih h)

-- Rocq: Global Hint Resolve is_tail_refl is_tail_cons is_tail_in is_tail_cons_left: coqlib.

theorem is_tail_incl :
    ∀ {A : Type} (l1 l2 : List A), is_tail l1 l2 → l1 ⊆ l2 := by
  intro A l1 l2 h
  induction h with
  | is_tail_refl => exact List.Subset.refl _
  | is_tail_cons i _ _ _ ih => exact fun x hx => List.mem_cons_of_mem _ (ih hx)

theorem is_tail_trans :
    ∀ {A : Type} (l1 l2 : List A),
    is_tail l1 l2 → ∀ (l3 : List A), is_tail l2 l3 → is_tail l1 l3 := by
  intro A l1 l2 h
  induction h with
  | is_tail_refl => intro l3 h; exact h
  | is_tail_cons i c1 c2 _ ih => intro l3 h; exact ih l3 (is_tail_cons_left _ _ _ h)

/-! `list_forall2 P [x1 ... xN] [y1 ... yM]` holds iff `N = M` and
  `P xi yi` holds for all `i`. -/

section FORALL2

variable {A : Type}
variable {B : Type}
variable (P : A → B → Prop)

inductive list_forall2 : List A → List B → Prop
  | list_forall2_nil :
      list_forall2 [] []
  | list_forall2_cons :
      ∀ a1 al b1 bl,
      P a1 b1 →
      list_forall2 al bl →
      list_forall2 (a1 :: al) (b1 :: bl)
export list_forall2 (list_forall2_nil list_forall2_cons)

theorem list_forall2_app :
    ∀ a2 b2 a1 b1,
    list_forall2 P a1 b1 → list_forall2 P a2 b2 →
    list_forall2 P (a1 ++ a2) (b1 ++ b2) := by
  intro a2 b2 a1 b1 h1 h2
  induction h1 with
  | list_forall2_nil => exact h2
  | list_forall2_cons a1 al b1 bl hp _ ih => exact list_forall2_cons _ _ _ _ hp ih

theorem list_forall2_length :
    ∀ l1 l2,
    list_forall2 P l1 l2 → l1.length = l2.length := by
  intro l1 l2 h
  induction h with
  | list_forall2_nil => rfl
  | list_forall2_cons _ _ _ _ _ _ ih => simp [ih]

theorem list_forall2_in_left :
    ∀ x1 l1 l2,
    list_forall2 P l1 l2 → x1 ∈ l1 → ∃ x2, x2 ∈ l2 ∧ P x1 x2 := by
  intro x1 l1 l2 h
  induction h with
  | list_forall2_nil => intro hx; cases hx
  | list_forall2_cons a1 al b1 bl hp _ ih =>
    intro hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b1, List.mem_cons_self, hp⟩
    · obtain ⟨x2, h1, h2⟩ := ih hx; exact ⟨x2, List.mem_cons_of_mem _ h1, h2⟩

theorem list_forall2_in_right :
    ∀ x2 l1 l2,
    list_forall2 P l1 l2 → x2 ∈ l2 → ∃ x1, x1 ∈ l1 ∧ P x1 x2 := by
  intro x2 l1 l2 h
  induction h with
  | list_forall2_nil => intro hx; cases hx
  | list_forall2_cons a1 al b1 bl hp _ ih =>
    intro hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a1, List.mem_cons_self, hp⟩
    · obtain ⟨x1, h1, h2⟩ := ih hx; exact ⟨x1, List.mem_cons_of_mem _ h1, h2⟩

end FORALL2

theorem list_forall2_imply :
    ∀ {A B : Type} (P1 : A → B → Prop) (l1 : List A) (l2 : List B),
    list_forall2 P1 l1 l2 →
    ∀ (P2 : A → B → Prop),
    (∀ v1 v2, v1 ∈ l1 → v2 ∈ l2 → P1 v1 v2 → P2 v1 v2) →
    list_forall2 P2 l1 l2 := by
  intro A B P1 l1 l2 h
  induction h with
  | list_forall2_nil => intros; exact list_forall2_nil
  | list_forall2_cons a1 al b1 bl hp _ ih =>
    intro P2 himp
    exact list_forall2_cons _ _ _ _ (himp _ _ List.mem_cons_self List.mem_cons_self hp)
      (ih P2 fun v1 v2 h1 h2 => himp v1 v2 (List.mem_cons_of_mem _ h1)
        (List.mem_cons_of_mem _ h2))

/-! Dropping the first N elements of a list. -/

def list_drop {A : Type} (n : Nat) (x : List A) : List A :=
  match n with
  | 0 => x
  | n' + 1 => match x with | [] => [] | _ :: tl => list_drop n' tl

theorem list_drop_incl :
    ∀ {A : Type} (x : A) n (l : List A), x ∈ list_drop n l → x ∈ l := by
  intro A x n
  induction n with
  | zero => intro l h; exact h
  | succ n ih =>
    intro l h
    cases l with
    | nil => exact h
    | cons _ tl => exact List.mem_cons_of_mem _ (ih tl h)

theorem list_drop_norepet :
    ∀ {A : Type} n (l : List A), list_norepet l → list_norepet (list_drop n l) := by
  intro A n
  induction n with
  | zero => intro l h; exact h
  | succ n ih =>
    intro l h
    cases h with
    | list_norepet_nil => exact list_norepet_nil
    | list_norepet_cons _ _ _ h => exact ih _ h

theorem list_map_drop :
    ∀ {A B : Type} (f : A → B) n (l : List A),
    list_drop n (l.map f) = (list_drop n l).map f := by
  intro A B f n
  induction n with
  | zero => intro; rfl
  | succ n ih => intro l; cases l with
    | nil => rfl
    | cons _ tl => exact ih tl

/-! # Definitions and theorems over boolean types -/

/-- Lean: Rocq's `a : {P} + {Q}` is a `Decidable P` here (`Q = ~P`, the only use in CompCert). -/
def proj_sumbool {P : Prop} (a : Decidable P) : Bool :=
  @decide P a

-- Rocq: Coercion proj_sumbool: sumbool >-> bool.   (Lean: `decide`)

theorem proj_sumbool_true :
    ∀ (P : Prop) (a : Decidable P), proj_sumbool a = true → P := by
  intro P a h; exact @of_decide_eq_true P a h

theorem proj_sumbool_is_true :
    ∀ (P : Prop) (a : Decidable P), P → proj_sumbool a = true := by
  intro P a h; exact @decide_eq_true P a h

-- Rocq: Ltac InvBooleans := ... (Lean: `simp only [Bool.and_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq] at *`)

section DECIDABLE_EQUALITY

variable {A : Type}
variable (dec_eq : ∀ (x y : A), Decidable (x = y))
variable {B : Type}

theorem dec_eq_true :
    ∀ (x : A) (ifso ifnot : B),
    (@ite _ (x = x) (dec_eq x x) ifso ifnot) = ifso := by
  intros; simp

theorem dec_eq_false :
    ∀ (x y : A) (ifso ifnot : B),
    x ≠ y → (@ite _ (x = y) (dec_eq x y) ifso ifnot) = ifnot := by
  intro x y _ _ h; simp [h]

theorem dec_eq_sym :
    ∀ (x y : A) (ifso ifnot : B),
    (@ite _ (x = y) (dec_eq x y) ifso ifnot) =
    (@ite _ (y = x) (dec_eq y x) ifso ifnot) := by
  intro x y _ _
  by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h]

end DECIDABLE_EQUALITY

section DECIDABLE_PREDICATE

variable (P : Prop)
variable (dec : Decidable P)
variable {A : Type}

theorem pred_dec_true :
    ∀ (a b : A), P → (@ite _ P dec a b) = a := by
  intro a b h; simp [h]

theorem pred_dec_false :
    ∀ (a b : A), ¬ P → (@ite _ P dec a b) = b := by
  intro a b h; simp [h]

end DECIDABLE_PREDICATE

/-! # Well-founded orderings -/

-- Rocq: From Coq Require Import Relations.

/-! A non-dependent version of lexicographic ordering. -/

section LEX_ORDER

variable {A : Type}
variable {B : Type}
variable (ordA : A → A → Prop)
variable (ordB : B → B → Prop)

inductive lex_ord : A × B → A × B → Prop
  | lex_ord_left : ∀ a1 b1 a2 b2,
      ordA a1 a2 → lex_ord (a1, b1) (a2, b2)
  | lex_ord_right : ∀ a b1 b2,
      ordB b1 b2 → lex_ord (a, b1) (a, b2)
export lex_ord (lex_ord_left lex_ord_right)

theorem wf_lex_ord :
    WellFounded ordA → WellFounded ordB → WellFounded (lex_ord ordA ordB) := by
  intro Awf Bwf
  have H : ∀ a, Acc ordA a → ∀ b, Acc ordB b → Acc (lex_ord ordA ordB) (a, b) := by
    intro a ha
    induction ha with
    | intro a _ iha =>
      intro b hb
      induction hb with
      | intro b _ ihb =>
        constructor
        intro y hy
        cases hy with
        | lex_ord_left a1 b1 _ _ h => exact iha a1 h b1 (Bwf.apply b1)
        | lex_ord_right _ b1 _ h => exact ihb b1 h
  exact ⟨fun ⟨a, b⟩ => H a (Awf.apply a) b (Bwf.apply b)⟩

theorem transitive_lex_ord :
    (∀ x y z, ordA x y → ordA y z → ordA x z) →
    (∀ x y z, ordB x y → ordB y z → ordB x z) →
    (∀ x y z, lex_ord ordA ordB x y → lex_ord ordA ordB y z → lex_ord ordA ordB x z) := by
  intro trA trB x y z h1 h2
  cases h1 with
  | lex_ord_left a1 b1 a2 b2 h =>
    cases h2 with
    | lex_ord_left _ _ a3 b3 h' => exact lex_ord_left _ _ _ _ (trA _ _ _ h h')
    | lex_ord_right _ _ b3 _ => exact lex_ord_left _ _ _ _ h
  | lex_ord_right a b1 b2 h =>
    cases h2 with
    | lex_ord_left _ _ a3 b3 h' => exact lex_ord_left _ _ _ _ h'
    | lex_ord_right _ _ b3 h' => exact lex_ord_right _ _ _ (trB _ _ _ h h')

end LEX_ORDER

/-! # Nonempty lists -/

inductive nlist (A : Type) : Type
  | nbase : A → nlist A
  | ncons : A → nlist A → nlist A
export nlist (nbase ncons)

def nfirst {A : Type} (l : nlist A) :=
  match l with | nbase a => a | ncons a _ => a

def nlast {A : Type} (l : nlist A) :=
  match l with | nbase a => a | ncons _ l' => nlast l'

def nIn {A : Type} (x : A) (l : nlist A) : Prop :=
  match l with
  | nbase a => a = x
  | ncons a l => a = x ∨ nIn x l

inductive nlist_forall2 {A B : Type} (R : A → B → Prop) : nlist A → nlist B → Prop
  | nbase_forall2 : ∀ a b, R a b → nlist_forall2 R (nbase a) (nbase b)
  | ncons_forall2 : ∀ a l b m, R a b → nlist_forall2 R l m → nlist_forall2 R (ncons a l) (ncons b m)
export nlist_forall2 (nbase_forall2 ncons_forall2)

theorem nlist_forall2_imply :
    ∀ {A B : Type} (P1 : A → B → Prop) (l1 : nlist A) (l2 : nlist B),
    nlist_forall2 P1 l1 l2 →
    ∀ (P2 : A → B → Prop),
    (∀ v1 v2, nIn v1 l1 → nIn v2 l2 → P1 v1 v2 → P2 v1 v2) →
    nlist_forall2 P2 l1 l2 := by
  intro A B P1 l1 l2 h
  induction h with
  | nbase_forall2 a b hr => intro P2 himp; exact nbase_forall2 _ _ (himp _ _ rfl rfl hr)
  | ncons_forall2 a l b m hr _ ih =>
    intro P2 himp
    exact ncons_forall2 _ _ _ _ (himp _ _ (Or.inl rfl) (Or.inl rfl) hr)
      (ih P2 fun v1 v2 h1 h2 => himp v1 v2 (Or.inr h1) (Or.inr h2))

end CompCert.Coqlib

/-! Lean: `positive` and the integer helpers are exported into `CompCert`, where the port's files
use them unqualified (ADAPTATIONS §2.5). -/
namespace CompCert
export Coqlib (positive zdiv zmod zquot zrem zdivides align)
end CompCert

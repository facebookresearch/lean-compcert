/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.
import CompCert.lib.Coqlib
import CompCert.lib.Maps
import CompCert.lib.IntvSets
import CompCert.lib.Zbits
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.lib.Lattice
import CompCert.backend.Registers
import CompCert.backend.ValueDomain
import CompCert.x86.Op
import CompCert.backend.RTL


-- Lean port of CompCert 3.17 backend/NeedDomain.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.NeedDomain

/-! Abstract domain for neededness analysis -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import Maps.
-- Rocq: Require Import IntvSets.
-- Rocq: Require Import AST.
-- Rocq: Require Import Zbits.
-- Rocq: Require Import Integers.
-- Rocq: Require Import Floats.
-- Rocq: Require Import Values.
-- Rocq: Require Import Memory.
-- Rocq: Require Import Globalenvs.
-- Rocq: Require Import Events.
-- Rocq: Require Import Lattice.
-- Rocq: Require Import Registers.
-- Rocq: Require Import ValueDomain.
-- Rocq: Require Import Op.
-- Rocq: Require Import RTL.
-- (Lean: Rocq's `Memory` is the port's `Memdata`, opened after Rocq's list, and `Mem`.)
open CompCert.Coqlib CompCert.Maps CompCert.IntvSets CompCert.AST CompCert.Zbits CompCert.Integers
  CompCert.Floats CompCert.Values CompCert.Globalenvs CompCert.Events CompCert.Lattice
  CompCert.Registers CompCert.ValueDomain CompCert.Op CompCert.RTL
open CompCert.Memdata

/-! # Neededness for values -/

inductive nval : Type where
  | Nothing              -- value is entirely unused
  | I (m : Int.int)      -- only need the bits that are 1 in `m` (32-bit ints)
  | L (m : Int64.int)    -- only need the bits that are 1 in `m` (64 bit ints)
  | All                  -- every bit of the value is used
  deriving DecidableEq, Inhabited
export nval (Nothing I L All)

-- Lean: `{x=y} + {x<>y}` is `Decidable (x = y)` (P2); `decide equality` is `deriving DecidableEq`.
abbrev eq_nval (x y : nval) : Decidable (x = y) := instDecidableEqNval x y

/-! ## Agreement between two values relative to a need. -/

def iagree (p q mask : Int.int) : Prop :=
  ∀ i, 0 ≤ i ∧ i < Int.zwordsize → Int.testbit mask i = true →
            Int.testbit p i = Int.testbit q i

def lagree (p q mask : Int64.int) : Prop :=
  ∀ i, 0 ≤ i ∧ i < Int64.zwordsize → Int64.testbit mask i = true →
       Int64.testbit p i = Int64.testbit q i

def vagree (v w : val) (x : nval) : Prop :=
  match x with
  | Nothing => True
  | I m =>
      match v, w with
      | Vint p, Vint q => iagree p q m
      | Vint _, _ => False
      | _, _ => True
  | L m =>
      match v, w with
      | Vlong p, Vlong q => lagree p q m
      | Vlong _, _ => False
      | _, _ => True
  | All => Val.lessdef v w

theorem vagree_same : ∀ v x, vagree v v x := by
  intro v x
  cases x with
  | Nothing => trivial
  | I m => cases v <;> first | trivial | exact fun _ _ _ => rfl
  | L m => cases v <;> first | trivial | exact fun _ _ _ => rfl
  | All => exact Val.lessdef_refl v

theorem vagree_lessdef : ∀ v w x, Val.lessdef v w → vagree v w x := by
  intro v w x H
  cases H with
  | lessdef_refl => exact vagree_same _ _
  | lessdef_undef => cases x <;> first | trivial | exact Val.lessdef_undef _

theorem lessdef_vagree : ∀ v w, vagree v w All → Val.lessdef v w := by
  intro v w H; exact H

-- Rocq: Global Hint Resolve vagree_same vagree_lessdef lessdef_vagree: na.

inductive vagree_list : List val → List val → List nval → Prop where
  | vagree_list_nil : ∀ {nvl},
      vagree_list [] [] nvl
  | vagree_list_default : ∀ {v1 vl1 v2 vl2},
      vagree v1 v2 All → vagree_list vl1 vl2 [] →
      vagree_list (v1 :: vl1) (v2 :: vl2) []
  | vagree_list_cons : ∀ {v1 vl1 v2 vl2 nv1 nvl},
      vagree v1 v2 nv1 → vagree_list vl1 vl2 nvl →
      vagree_list (v1 :: vl1) (v2 :: vl2) (nv1 :: nvl)
export vagree_list (vagree_list_nil vagree_list_default vagree_list_cons)

theorem lessdef_vagree_list :
    ∀ vl1 vl2, vagree_list vl1 vl2 [] → Val.lessdef_list vl1 vl2 := by
  intro vl1
  induction vl1 with
  | nil => intro vl2 H; cases H; exact Val.lessdef_list_nil
  | cons v vl IH =>
    intro vl2 H
    cases H with
    | vagree_list_default h1 h2 => exact Val.lessdef_list_cons h1 (IH _ h2)

theorem vagree_lessdef_list :
    ∀ vl1 vl2, Val.lessdef_list vl1 vl2 → ∀ nvl, vagree_list vl1 vl2 nvl := by
  intro vl1 vl2 H
  induction H with
  | lessdef_list_nil => intro nvl; exact vagree_list_nil
  | lessdef_list_cons h1 _ IH =>
    intro nvl
    cases nvl with
    | nil => exact vagree_list_default (vagree_lessdef _ _ _ h1) (IH [])
    | cons nv nvl => exact vagree_list_cons (vagree_lessdef _ _ _ h1) (IH nvl)

-- Rocq: Global Hint Resolve lessdef_vagree_list vagree_lessdef_list: na.

/-! ## Ordering and least upper bound between value needs -/

inductive nge : nval → nval → Prop where
  | nge_nothing : ∀ {x}, nge All x
  | nge_all : ∀ {x}, nge x Nothing
  | nge_int : ∀ {m1 m2},
      (∀ i, 0 ≤ i ∧ i < Int.zwordsize → Int.testbit m2 i = true → Int.testbit m1 i = true) →
      nge (I m1) (I m2)
  | nge_long : ∀ {m1 m2},
      (∀ i, 0 ≤ i ∧ i < Int64.zwordsize → Int64.testbit m2 i = true → Int64.testbit m1 i = true) →
      nge (L m1) (L m2)
export nge (nge_nothing nge_all nge_int nge_long)

theorem nge_refl : ∀ x, nge x x := by
  intro x
  cases x with
  | Nothing => exact nge_all
  | I m => exact nge_int fun _ _ h => h
  | L m => exact nge_long fun _ _ h => h
  | All => exact nge_nothing

-- Rocq: Global Hint Constructors nge: na.

-- Rocq: Global Hint Resolve nge_refl: na.

theorem nge_trans : ∀ x y, nge x y → ∀ z, nge y z → nge x z := by
  intro x y H z VG
  cases H with
  | nge_nothing => exact nge_nothing
  | nge_all => cases VG with
    | nge_all => exact nge_all
  | nge_int h1 => cases VG with
    | nge_all => exact nge_all
    | nge_int h2 => exact nge_int fun i hi hz => h1 i hi (h2 i hi hz)
  | nge_long h1 => cases VG with
    | nge_all => exact nge_all
    | nge_long h2 => exact nge_long fun i hi hz => h1 i hi (h2 i hi hz)

theorem nge_agree :
    ∀ v w x y, nge x y → vagree v w x → vagree v w y := by
  intro v w x y H
  cases H with
  | nge_nothing =>
    intro h
    cases h with
    | lessdef_refl => exact vagree_same _ _
    | lessdef_undef => exact vagree_lessdef _ _ _ (Val.lessdef_undef _)
  | nge_all => intro _; trivial
  | nge_int h =>
    intro hv
    cases v <;> cases w <;> first | trivial | exact hv | skip
    exact fun i hi hm => hv i hi (h i hi hm)
  | nge_long h =>
    intro hv
    cases v <;> cases w <;> first | trivial | exact hv | skip
    exact fun i hi hm => hv i hi (h i hi hm)

def nlub (x y : nval) : nval :=
  match x, y with
  | Nothing, _ => y
  | _, Nothing => x
  | I m1, I m2 => I (Int.or m1 m2)
  | L m1, L m2 => L (Int64.or m1 m2)
  | _, _ => All

theorem nge_lub_l :
    ∀ x y, nge (nlub x y) x := by
  intro x y
  cases x <;> cases y <;> dsimp only [nlub] <;>
    first
    | exact nge_refl _
    | exact nge_all
    | exact nge_nothing
    | exact nge_int fun i hi h => by rw [Int.bits_or _ _ _ hi, h]; rfl
    | exact nge_long fun i hi h => by rw [Int64.bits_or _ _ _ hi, h]; rfl

theorem nge_lub_r :
    ∀ x y, nge (nlub x y) y := by
  intro x y
  cases x <;> cases y <;> dsimp only [nlub] <;>
    first
    | exact nge_refl _
    | exact nge_all
    | exact nge_nothing
    | exact nge_int fun i hi h => by rw [Int.bits_or _ _ _ hi, h, Bool.or_true]
    | exact nge_long fun i hi h => by rw [Int64.bits_or _ _ _ hi, h, Bool.or_true]

/-! ## Properties of agreement between 32-bit integers -/

-- Lean: the word sizes as numerals, for `omega`.
private theorem int_zwordsize : Int.zwordsize = 32 := rfl
private theorem int64_zwordsize : Int64.zwordsize = 64 := rfl

theorem iagree_refl :
    ∀ p m, iagree p p m := by
  intro p m i _ _; rfl

theorem eq_same_bits :
    ∀ i x y, x = y → Int.testbit x i = Int.testbit y i := by
  intro i x y h; rw [h]

theorem iagree_and_eq :
    ∀ x y mask,
    iagree x y mask ↔ Int.and x mask = Int.and y mask := by
  intro x y mask; constructor
  · intro H
    apply Int.same_bits_eq; intro i H0
    rw [Int.bits_and _ _ _ H0, Int.bits_and _ _ _ H0]
    cases hm : Int.testbit mask i
    · rw [Bool.and_false, Bool.and_false]
    · rw [Bool.and_true, Bool.and_true]; exact H i H0 hm
  · intro H i H0 H1
    have := eq_same_bits i _ _ H
    rw [Int.bits_and _ _ _ H0, Int.bits_and _ _ _ H0, H1, Bool.and_true, Bool.and_true] at this
    exact this

theorem iagree_mone :
    ∀ p q, iagree p q Int.mone → p = q := by
  intro p q H
  rw [iagree_and_eq, Int.and_mone, Int.and_mone] at H; exact H

theorem iagree_zero :
    ∀ p q, iagree p q Int.zero := by
  intro p q
  rw [iagree_and_eq, Int.and_zero, Int.and_zero]

theorem iagree_and :
    ∀ x y n m,
    iagree x y (Int.and m n) → iagree (Int.and x n) (Int.and y n) m := by
  intro x y n m H
  rw [iagree_and_eq] at *
  rw [Int.and_assoc, Int.and_assoc, Int.and_commut n]; exact H

theorem iagree_not :
    ∀ x y m, iagree x y m → iagree (Int.not x) (Int.not y) m := by
  intro x y m H i hi hm
  rw [Int.bits_not _ _ hi, Int.bits_not _ _ hi, H i hi hm]

theorem iagree_not' :
    ∀ x y m, iagree (Int.not x) (Int.not y) m → iagree x y m := by
  intro x y m H
  rw [← Int.not_involutive x, ← Int.not_involutive y]
  exact iagree_not _ _ _ H

theorem iagree_or :
    ∀ x y n m,
    iagree x y (Int.and m (Int.not n)) → iagree (Int.or x n) (Int.or y n) m := by
  intro x y n m H
  apply iagree_not'; rw [Int.not_or_and_not, Int.not_or_and_not]; apply iagree_and
  exact iagree_not _ _ _ H

theorem iagree_bitwise_binop :
    ∀ (sem : Bool → Bool → Bool) (f : Int.int → Int.int → Int.int),
    (∀ x y i, 0 ≤ i ∧ i < Int.zwordsize →
         Int.testbit (f x y) i = sem (Int.testbit x i) (Int.testbit y i)) →
    ∀ x1 x2 y1 y2 m,
    iagree x1 y1 m → iagree x2 y2 m → iagree (f x1 x2) (f y1 y2) m := by
  intro sem f H x1 x2 y1 y2 m H1 H2 i hi hm
  rw [H _ _ _ hi, H _ _ _ hi, H1 i hi hm, H2 i hi hm]

theorem iagree_shl :
    ∀ x y m n,
    iagree x y (Int.shru m n) → iagree (Int.shl x n) (Int.shl y n) m := by
  intro x y m n H i hi hm
  rw [Int.bits_shl _ _ _ hi, Int.bits_shl _ _ _ hi]
  by_cases h : i < Int.unsigned n
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    have := Int.unsigned_range n
    apply H _ ⟨by omega, by omega⟩
    rw [Int.bits_shru _ _ _ ⟨by omega, by omega⟩,
      show i - Int.unsigned n + Int.unsigned n = i by omega, if_pos hi.2]
    exact hm

theorem iagree_shru :
    ∀ x y m n,
    iagree x y (Int.shl m n) → iagree (Int.shru x n) (Int.shru y n) m := by
  intro x y m n H i hi hm
  rw [Int.bits_shru _ _ _ hi, Int.bits_shru _ _ _ hi]
  by_cases h : i + Int.unsigned n < Int.zwordsize
  · rw [if_pos h, if_pos h]
    have := Int.unsigned_range n
    apply H _ ⟨by omega, h⟩
    rw [Int.bits_shl _ _ _ ⟨by omega, h⟩,
      show i + Int.unsigned n - Int.unsigned n = i by omega, if_neg (by omega)]
    exact hm
  · rw [if_neg h, if_neg h]

theorem iagree_shr_1 :
    ∀ x y m n,
    Int.shru (Int.shl m n) n = m →
    iagree x y (Int.shl m n) → iagree (Int.shr x n) (Int.shr y n) m := by
  intro x y m n H H0 i H1 H2
  rw [← H, Int.bits_shru _ _ _ H1] at H2
  rw [Int.bits_shr _ _ _ H1, Int.bits_shr _ _ _ H1]
  by_cases h : i + Int.unsigned n < Int.zwordsize
  · rw [if_pos h] at H2 ⊢
    have := Int.unsigned_range n
    exact H0 _ ⟨by omega, h⟩ H2
  · rw [if_neg h] at H2; exact absurd H2 Bool.false_ne_true

theorem iagree_shr :
    ∀ x y m n,
    iagree x y (Int.or (Int.shl m n) (Int.repr Int.min_signed)) →
    iagree (Int.shr x n) (Int.shr y n) m := by
  intro x y m n H i hi hm
  rw [Int.bits_shr _ _ _ hi, Int.bits_shr _ _ _ hi]
  have := Int.unsigned_range n
  have hj : 0 ≤ (if i + Int.unsigned n < Int.zwordsize then i + Int.unsigned n
      else Int.zwordsize - 1) ∧
      (if i + Int.unsigned n < Int.zwordsize then i + Int.unsigned n
      else Int.zwordsize - 1) < Int.zwordsize := by
    split <;> constructor <;> omega
  apply H _ hj
  rw [Int.bits_or _ _ _ hj]
  by_cases h : i + Int.unsigned n < Int.zwordsize
  · simp only [if_pos h] at hj ⊢
    rw [Int.bits_shl _ _ _ hj, if_neg (by omega),
      show i + Int.unsigned n - Int.unsigned n = i by omega, hm, Bool.true_or]
  · simp only [if_neg h]
    rw [show Int.testbit (Int.repr Int.min_signed) (Int.zwordsize - 1) = true by decide,
      Bool.or_true]

-- Lean: `zmod` by the word size, for `omega`.
private theorem zmod_32 (a : Int) : zmod a Int.zwordsize = a % 32 :=
  Int.fmod_eq_emod_of_nonneg a (by decide)
private theorem zmod_64 (a : Int) : zmod a Int64.zwordsize = a % 64 :=
  Int.fmod_eq_emod_of_nonneg a (by decide)

theorem iagree_rol :
    ∀ p q m amount,
    iagree p q (Int.ror m amount) →
    iagree (Int.rol p amount) (Int.rol q amount) m := by
  intro p q m amount H i hi hm
  rw [Int.bits_rol _ _ _ hi, Int.bits_rol _ _ _ hi]
  have hz := int_zwordsize
  have := Int.unsigned_range amount
  have hr : 0 ≤ zmod (i - Int.unsigned amount) Int.zwordsize ∧
      zmod (i - Int.unsigned amount) Int.zwordsize < Int.zwordsize := by
    rw [zmod_32]; omega
  apply H _ hr
  rw [Int.bits_ror _ _ _ hr, zmod_32, zmod_32,
    show ((i - Int.unsigned amount) % 32 + Int.unsigned amount) % 32 = i by omega]
  exact hm

theorem iagree_ror :
    ∀ p q m amount,
    iagree p q (Int.rol m amount) →
    iagree (Int.ror p amount) (Int.ror q amount) m := by
  intro p q m amount H
  rw [Int.ror_rol_neg _ _ int_wordsize_divides_modulus,
    Int.ror_rol_neg _ _ int_wordsize_divides_modulus]
  apply iagree_rol
  rw [Int.ror_rol_neg _ _ int_wordsize_divides_modulus, Int.neg_involutive]; exact H

theorem eqmod_iagree :
    ∀ m x y,
    eqmod (two_p (Int.size m)) x y →
    iagree (Int.repr x) (Int.repr y) m := by
  intro m x y H
  have RANGE := Int.size_range m
  have EQ : Int.size m = ((Int.size m).toNat : Int) := (Int.toNat_of_nonneg RANGE.1).symm
  rw [EQ, ← two_power_nat_two_p] at H
  intro i hi hm
  rw [Int.testbit_repr _ _ hi, Int.testbit_repr _ _ hi]
  by_cases h : i < Int.size m
  · exact same_bits_eqmod _ _ _ _ H ⟨hi.1, by omega⟩
  · have : Int.testbit m i = false := Int.bits_size_2 _ _ (by omega)
    rw [this] at hm; exact absurd hm Bool.false_ne_true

def complete_mask (m : Int.int) := Int.zero_ext (Int.size m) Int.mone

theorem iagree_eqmod :
    ∀ x y m,
    iagree x y (complete_mask m) →
    eqmod (two_p (Int.size m)) (Int.unsigned x) (Int.unsigned y) := by
  intro x y m H
  have RANGE := Int.size_range m
  have EQ : Int.size m = ((Int.size m).toNat : Int) := (Int.toNat_of_nonneg RANGE.1).symm
  rw [EQ, ← two_power_nat_two_p]
  apply eqmod_same_bits; intro i hi
  apply H _ ⟨hi.1, by omega⟩
  unfold complete_mask
  rw [Int.bits_zero_ext _ _ _ hi.1, if_pos (by omega), Int.bits_mone _ ⟨hi.1, by omega⟩]

theorem complete_mask_idem :
    ∀ m, complete_mask (complete_mask m) = complete_mask m := by
  unfold complete_mask; intro m
  by_cases n : m = Int.zero
  · subst m; rfl
  · have H : Int.unsigned m ≠ 0 := by
      intro H; apply n; rw [← Int.repr_unsigned m, H]; rfl
    have H0 : 0 < Int.size m :=
      Zsize_pos' _ (show 0 < Int.unsigned m by have := Int.unsigned_range m; omega)
    have H1 := Int.size_range m
    congr 1
    apply Int.bits_size_4 _ _ (by omega)
    · rw [Int.bits_zero_ext _ _ _ (by omega), if_pos (by omega)]
      exact Int.bits_mone _ ⟨by omega, by omega⟩
    · intro i hi
      rw [Int.bits_zero_ext _ _ _ (by omega), if_neg (by omega)]

/-! ## Properties of agreement between 64-bit integers -/

theorem lagree_refl :
    ∀ p m, lagree p p m := by
  intro p m i _ _; rfl

theorem eq_same_bits64 :
    ∀ i x y, x = y → Int64.testbit x i = Int64.testbit y i := by
  intro i x y h; rw [h]

theorem lagree_and_eq :
    ∀ x y mask,
    lagree x y mask ↔ Int64.and x mask = Int64.and y mask := by
  intro x y mask; constructor
  · intro H
    apply Int64.same_bits_eq; intro i H0
    rw [Int64.bits_and _ _ _ H0, Int64.bits_and _ _ _ H0]
    cases hm : Int64.testbit mask i
    · rw [Bool.and_false, Bool.and_false]
    · rw [Bool.and_true, Bool.and_true]; exact H i H0 hm
  · intro H i H0 H1
    have := eq_same_bits64 i _ _ H
    rw [Int64.bits_and _ _ _ H0, Int64.bits_and _ _ _ H0, H1, Bool.and_true, Bool.and_true] at this
    exact this

theorem lagree_mone :
    ∀ p q, lagree p q Int64.mone → p = q := by
  intro p q H
  rw [lagree_and_eq, Int64.and_mone, Int64.and_mone] at H; exact H

theorem lagree_zero :
    ∀ p q, lagree p q Int64.zero := by
  intro p q
  rw [lagree_and_eq, Int64.and_zero, Int64.and_zero]

theorem lagree_and :
    ∀ x y n m,
    lagree x y (Int64.and m n) → lagree (Int64.and x n) (Int64.and y n) m := by
  intro x y n m H
  rw [lagree_and_eq] at *
  rw [Int64.and_assoc, Int64.and_assoc, Int64.and_commut n]; exact H

-- Lean: `Int64.bits_not` (Rocq's `Int64.x` of `Make`), here from the generic `Wrd.bits_not`.
private theorem int64_bits_not :
    ∀ (x : Int64.int) i, 0 ≤ i ∧ i < Int64.zwordsize →
    Int64.testbit (Int64.not x) i = !(Int64.testbit x i) :=
  fun x i h => Wrd.bits_not x i h

theorem lagree_not :
    ∀ x y m, lagree x y m → lagree (Int64.not x) (Int64.not y) m := by
  intro x y m H i hi hm
  rw [int64_bits_not _ _ hi, int64_bits_not _ _ hi, H i hi hm]

theorem lagree_not' :
    ∀ x y m, lagree (Int64.not x) (Int64.not y) m → lagree x y m := by
  intro x y m H
  rw [← Int64.not_involutive x, ← Int64.not_involutive y]
  exact lagree_not _ _ _ H

theorem lagree_or :
    ∀ x y n m,
    lagree x y (Int64.and m (Int64.not n)) → lagree (Int64.or x n) (Int64.or y n) m := by
  intro x y n m H
  apply lagree_not'; rw [Int64.not_or_and_not, Int64.not_or_and_not]; apply lagree_and
  exact lagree_not _ _ _ H

theorem lagree_bitwise_binop :
    ∀ (sem : Bool → Bool → Bool) (f : Int64.int → Int64.int → Int64.int),
    (∀ x y i, 0 ≤ i ∧ i < Int64.zwordsize →
         Int64.testbit (f x y) i = sem (Int64.testbit x i) (Int64.testbit y i)) →
    ∀ x1 x2 y1 y2 m,
    lagree x1 y1 m → lagree x2 y2 m → lagree (f x1 x2) (f y1 y2) m := by
  intro sem f H x1 x2 y1 y2 m H1 H2 i hi hm
  rw [H _ _ _ hi, H _ _ _ hi, H1 i hi hm, H2 i hi hm]

theorem lagree_shl :
    ∀ x y m n,
    lagree x y (Int64.shru' m n) → lagree (Int64.shl' x n) (Int64.shl' y n) m := by
  intro x y m n H i hi hm
  rw [Int64.bits_shl' _ _ _ hi, Int64.bits_shl' _ _ _ hi]
  by_cases h : i < Int.unsigned n
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    have := Int.unsigned_range n
    apply H _ ⟨by omega, by omega⟩
    rw [Int64.bits_shru' _ _ _ ⟨by omega, by omega⟩,
      show i - Int.unsigned n + Int.unsigned n = i by omega, if_pos hi.2]
    exact hm

theorem lagree_shru :
    ∀ x y m n,
    lagree x y (Int64.shl' m n) → lagree (Int64.shru' x n) (Int64.shru' y n) m := by
  intro x y m n H i hi hm
  rw [Int64.bits_shru' _ _ _ hi, Int64.bits_shru' _ _ _ hi]
  by_cases h : i + Int.unsigned n < Int64.zwordsize
  · rw [if_pos h, if_pos h]
    have := Int.unsigned_range n
    apply H _ ⟨by omega, h⟩
    rw [Int64.bits_shl' _ _ _ ⟨by omega, h⟩,
      show i + Int.unsigned n - Int.unsigned n = i by omega, if_neg (by omega)]
    exact hm
  · rw [if_neg h, if_neg h]

theorem lagree_shr_1 :
    ∀ x y m n,
    Int64.shru' (Int64.shl' m n) n = m →
    lagree x y (Int64.shl' m n) → lagree (Int64.shr' x n) (Int64.shr' y n) m := by
  intro x y m n H H0 i H1 H2
  rw [← H, Int64.bits_shru' _ _ _ H1] at H2
  rw [Int64.bits_shr' _ _ _ H1, Int64.bits_shr' _ _ _ H1]
  by_cases h : i + Int.unsigned n < Int64.zwordsize
  · rw [if_pos h] at H2 ⊢
    have := Int.unsigned_range n
    exact H0 _ ⟨by omega, h⟩ H2
  · rw [if_neg h] at H2; exact absurd H2 Bool.false_ne_true

theorem lagree_shr :
    ∀ x y m n,
    lagree x y (Int64.or (Int64.shl' m n) (Int64.repr Int64.min_signed)) →
    lagree (Int64.shr' x n) (Int64.shr' y n) m := by
  intro x y m n H i hi hm
  rw [Int64.bits_shr' _ _ _ hi, Int64.bits_shr' _ _ _ hi]
  have := Int.unsigned_range n
  have hj : 0 ≤ (if i + Int.unsigned n < Int64.zwordsize then i + Int.unsigned n
      else Int64.zwordsize - 1) ∧
      (if i + Int.unsigned n < Int64.zwordsize then i + Int.unsigned n
      else Int64.zwordsize - 1) < Int64.zwordsize := by
    split <;> constructor <;> omega
  apply H _ hj
  rw [Int64.bits_or _ _ _ hj]
  by_cases h : i + Int.unsigned n < Int64.zwordsize
  · simp only [if_pos h] at hj ⊢
    rw [Int64.bits_shl' _ _ _ hj, if_neg (by omega),
      show i + Int.unsigned n - Int.unsigned n = i by omega, hm, Bool.true_or]
  · simp only [if_neg h]
    rw [show Int64.testbit (Int64.repr Int64.min_signed) (Int64.zwordsize - 1) = true by decide,
      Bool.or_true]

theorem lagree_rol' :
    ∀ p q m amount,
    lagree p q (Int64.ror m (Int64.repr (Int.unsigned amount))) →
    lagree (Int64.rol' p amount) (Int64.rol' q amount) m := by
  intro p q m amount H i hi hm
  rw [Int64.bits_rol' _ _ _ hi, Int64.bits_rol' _ _ _ hi]
  have hz := int64_zwordsize
  have := Int.unsigned_range amount
  have hr : 0 ≤ zmod (i - Int.unsigned amount) Int64.zwordsize ∧
      zmod (i - Int.unsigned amount) Int64.zwordsize < Int64.zwordsize := by
    rw [zmod_64]; omega
  apply H _ hr
  rw [Int64.bits_ror _ _ _ hr, Int64.int_unsigned_repr, zmod_64, zmod_64,
    show ((i - Int.unsigned amount) % 64 + Int.unsigned amount) % 64 = i by omega]
  exact hm

theorem lagree_rol :
    ∀ p q m amount,
    lagree p q (Int64.ror m amount) →
    lagree (Int64.rol p amount) (Int64.rol q amount) m := by
  intro p q m amount H i hi hm
  rw [Int64.bits_rol _ _ _ hi, Int64.bits_rol _ _ _ hi]
  have hz := int64_zwordsize
  have := Int64.unsigned_range amount
  have hr : 0 ≤ zmod (i - Int64.unsigned amount) Int64.zwordsize ∧
      zmod (i - Int64.unsigned amount) Int64.zwordsize < Int64.zwordsize := by
    rw [zmod_64]; omega
  apply H _ hr
  rw [Int64.bits_ror _ _ _ hr, zmod_64, zmod_64,
    show ((i - Int64.unsigned amount) % 64 + Int64.unsigned amount) % 64 = i by omega]
  exact hm

theorem lagree_ror :
    ∀ p q m amount,
    lagree p q (Int64.rol' m amount) →
    lagree (Int64.ror' p amount) (Int64.ror' q amount) m := by
  intro p q m amount H
  have H0 : (Int64.wordsize : Int) ∣ Int64.modulus := ⟨two_p (64 - 6), by decide⟩
  unfold Int64.ror'
  rw [Int64.ror_rol_neg _ _ H0, Int64.ror_rol_neg _ _ H0]
  apply lagree_rol
  rw [Int64.ror_rol_neg _ _ H0, Int64.neg_involutive]; exact H

theorem eqmod_lagree :
    ∀ m x y,
    eqmod (two_p (Int64.size m)) x y →
    lagree (Int64.repr x) (Int64.repr y) m := by
  intro m x y H
  have RANGE := Int64.size_range m
  have EQ : Int64.size m = ((Int64.size m).toNat : Int) := (Int.toNat_of_nonneg RANGE.1).symm
  rw [EQ, ← two_power_nat_two_p] at H
  intro i hi hm
  rw [Int64.testbit_repr _ _ hi, Int64.testbit_repr _ _ hi]
  by_cases h : i < Int64.size m
  · exact same_bits_eqmod _ _ _ _ H ⟨hi.1, by omega⟩
  · have : Int64.testbit m i = false := Int64.bits_size_2 _ _ (by omega)
    rw [this] at hm; exact absurd hm Bool.false_ne_true

def complete_mask64 (m : Int64.int) := Int64.zero_ext (Int64.size m) Int64.mone

theorem lagree_eqmod :
    ∀ x y m,
    lagree x y (complete_mask64 m) →
    eqmod (two_p (Int64.size m)) (Int64.unsigned x) (Int64.unsigned y) := by
  intro x y m H
  have RANGE := Int64.size_range m
  have EQ : Int64.size m = ((Int64.size m).toNat : Int) := (Int.toNat_of_nonneg RANGE.1).symm
  rw [EQ, ← two_power_nat_two_p]
  apply eqmod_same_bits; intro i hi
  apply H _ ⟨hi.1, by omega⟩
  unfold complete_mask64
  rw [Int64.bits_zero_ext _ _ _ hi.1, if_pos (by omega), Int64.bits_mone _ ⟨hi.1, by omega⟩]

theorem complete_mask64_idem :
    ∀ m, complete_mask64 (complete_mask64 m) = complete_mask64 m := by
  unfold complete_mask64; intro m
  by_cases n : m = Int64.zero
  · subst m; rfl
  · have H : Int64.unsigned m ≠ 0 := by
      intro H; apply n; rw [← Int64.repr_unsigned m, H]; rfl
    have H0 : 0 < Int64.size m :=
      Zsize_pos' _ (show 0 < Int64.unsigned m by have := Int64.unsigned_range m; omega)
    have H1 := Int64.size_range m
    congr 1
    apply Int64.bits_size_4 _ _ (by omega)
    · rw [Int64.bits_zero_ext _ _ _ (by omega), if_pos (by omega)]
      exact Int64.bits_mone _ ⟨by omega, by omega⟩
    · intro i hi
      rw [Int64.bits_zero_ext _ _ _ (by omega), if_neg (by omega)]

/-! ## Abstract operations over value needs. -/

-- Rocq: Ltac InvAgree := simpl vagree in *; repeat ( auto || exact Logic.I || match goal with | [ H: False |- _ ] => contradiction | [ H: match ?v with Vundef => _ | Vint _ => _ | Vlong _ => _ | Vfloat _ => _ | Vsingle _ => _ | Vptr _ _ => _ end |- _ ] => destruct v | [ |- context [if Archi.ptr64 then _ else _] ] => destruct Archi.ptr64 eqn:? end).
-- Lean: `InvAgree` closes the goals that are `True`, follow from a hypothesis that reduces to
-- `False`, or are `Val.lessdef Vundef _` / `Val.lessdef v v`; the case analysis on the values is
-- done by `cases` before it.
local macro "InvAgree" : tactic =>
  `(tactic| first
    | exact True.intro
    | exact False.elim ‹_›
    | exact Val.lessdef_undef _
    | exact Val.lessdef_refl _)

/-! And immediate, or immediate -/

def andimm (x : nval) (n : Int.int) :=
  match x with
  | Nothing => Nothing
  | I m => I (Int.and m n)
  |  _  => I n

theorem andimm_sound :
    ∀ v w x n,
    vagree v w (andimm x n) →
    vagree (Val.and v (Vint n)) (Val.and w (Vint n)) x := by
  intro v w x n H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> first | InvAgree | exact iagree_and _ _ _ _ H
  | L m => cases v <;> cases w <;> InvAgree
  | All =>
    cases v <;> cases w <;> first | InvAgree | skip
    show Val.lessdef (Vint (Int.and _ n)) (Vint (Int.and _ n))
    rw [(iagree_and_eq _ _ _).1 H]; exact Val.lessdef_refl _

def orimm (x : nval) (n : Int.int) :=
  match x with
  | Nothing => Nothing
  | I m => I (Int.and m (Int.not n))
  |  _  => I (Int.not n)

theorem orimm_sound :
    ∀ v w x n,
    vagree v w (orimm x n) →
    vagree (Val.or v (Vint n)) (Val.or w (Vint n)) x := by
  intro v w x n H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> first | InvAgree | exact iagree_or _ _ _ _ H
  | L m => cases v <;> cases w <;> InvAgree
  | All =>
    cases v <;> cases w <;> first | InvAgree | skip
    show Val.lessdef (Vint (Int.or _ n)) (Vint (Int.or _ n))
    apply Val.lessdef_same; congr 1; apply iagree_mone
    apply iagree_or; rw [Int.and_commut, Int.and_mone]; exact H

/-! 64 bit and immediate, or immediate -/

def andlimm (x : nval) (n : Int64.int) :=
  match x with
  | Nothing => Nothing
  | L m => L (Int64.and m n)
  |  _  => L n

theorem andlimm_sound :
    ∀ v w x n,
    vagree v w (andlimm x n) →
    vagree (Val.andl v (Vlong n)) (Val.andl w (Vlong n)) x := by
  intro v w x n H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> InvAgree
  | L m => cases v <;> cases w <;> first | InvAgree | exact lagree_and _ _ _ _ H
  | All =>
    cases v <;> cases w <;> first | InvAgree | skip
    show Val.lessdef (Vlong (Int64.and _ n)) (Vlong (Int64.and _ n))
    rw [(lagree_and_eq _ _ _).1 H]; exact Val.lessdef_refl _

def orlimm (x : nval) (n : Int64.int) :=
  match x with
  | Nothing => Nothing
  | L m => L (Int64.and m (Int64.not n))
  |  _  => L (Int64.not n)

theorem orlimm_sound :
    ∀ v w x n,
    vagree v w (orlimm x n) →
    vagree (Val.orl v (Vlong n)) (Val.orl w (Vlong n)) x := by
  intro v w x n H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> InvAgree
  | L m => cases v <;> cases w <;> first | InvAgree | exact lagree_or _ _ _ _ H
  | All =>
    cases v <;> cases w <;> first | InvAgree | skip
    show Val.lessdef (Vlong (Int64.or _ n)) (Vlong (Int64.or _ n))
    apply Val.lessdef_same; congr 1; apply lagree_mone
    apply lagree_or; rw [Int64.and_commut, Int64.and_mone]; exact H

/-! Bitwise operations: and, or, xor, not -/

def bitwise (x : nval) := x

theorem bitwise_idem : ∀ nv, bitwise (bitwise nv) = bitwise nv := by
  intro nv; rfl

theorem vagree_bitwise_binop :
    ∀ (f : Int.int → Int.int → Int.int),
    (∀ p1 p2 q1 q2 m,
       iagree p1 q1 m → iagree p2 q2 m → iagree (f p1 p2) (f q1 q2) m) →
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (bitwise x) → vagree v2 w2 (bitwise x) →
    vagree (match v1, v2 with | Vint i1, Vint i2 => Vint (f i1 i2) | _, _ => Vundef)
           (match w1, w2 with | Vint i1, Vint i2 => Vint (f i1 i2) | _, _ => Vundef)
           x := by
  intro f H v1 w1 v2 w2 x H0 H1
  cases x with
  | Nothing => trivial
  | I m =>
    cases v1 <;> cases v2 <;> first | InvAgree | skip
    cases w1 <;> cases w2 <;> first | InvAgree | exact H _ _ _ _ _ H0 H1
  | L m =>
    cases v1 <;> cases v2 <;> InvAgree
  | All =>
    cases H0 with
    | lessdef_refl =>
      cases H1 with
      | lessdef_refl => exact Val.lessdef_refl _
      | lessdef_undef => cases v1 <;> InvAgree
    | lessdef_undef => InvAgree

theorem and_sound :
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (bitwise x) → vagree v2 w2 (bitwise x) →
    vagree (Val.and v1 v2) (Val.and w1 w2) x :=
  vagree_bitwise_binop Int.and (iagree_bitwise_binop (· && ·) Int.and Int.bits_and)

theorem or_sound :
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (bitwise x) → vagree v2 w2 (bitwise x) →
    vagree (Val.or v1 v2) (Val.or w1 w2) x :=
  vagree_bitwise_binop Int.or (iagree_bitwise_binop (· || ·) Int.or Int.bits_or)

theorem xor_sound :
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (bitwise x) → vagree v2 w2 (bitwise x) →
    vagree (Val.xor v1 v2) (Val.xor w1 w2) x :=
  vagree_bitwise_binop Int.xor (iagree_bitwise_binop Bool.xor Int.xor Int.bits_xor)

theorem notint_sound :
    ∀ v w x,
    vagree v w (bitwise x) → vagree (Val.notint v) (Val.notint w) x := by
  intro v w x H
  rw [Val.not_xor, Val.not_xor]; exact xor_sound _ _ _ _ _ H (vagree_same _ _)

/-! Bitwise operations: andl, orl, xorl, notl -/

theorem vagree_bitwise64_binop :
    ∀ (f : Int64.int → Int64.int → Int64.int),
    (∀ p1 p2 q1 q2 m,
       lagree p1 q1 m → lagree p2 q2 m → lagree (f p1 p2) (f q1 q2) m) →
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (bitwise x) → vagree v2 w2 (bitwise x) →
    vagree (match v1, v2 with | Vlong i1, Vlong i2 => Vlong (f i1 i2) | _, _ => Vundef)
           (match w1, w2 with | Vlong i1, Vlong i2 => Vlong (f i1 i2) | _, _ => Vundef)
           x := by
  intro f H v1 w1 v2 w2 x H0 H1
  cases x with
  | Nothing => trivial
  | I m =>
    cases v1 <;> cases v2 <;> InvAgree
  | L m =>
    cases v1 <;> cases v2 <;> first | InvAgree | skip
    cases w1 <;> cases w2 <;> first | InvAgree | exact H _ _ _ _ _ H0 H1
  | All =>
    cases H0 with
    | lessdef_refl =>
      cases H1 with
      | lessdef_refl => exact Val.lessdef_refl _
      | lessdef_undef => cases v1 <;> InvAgree
    | lessdef_undef => InvAgree

theorem andl_sound :
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (bitwise x) → vagree v2 w2 (bitwise x) →
    vagree (Val.andl v1 v2) (Val.andl w1 w2) x :=
  vagree_bitwise64_binop Int64.and (lagree_bitwise_binop (· && ·) Int64.and Int64.bits_and)

theorem orl_sound :
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (bitwise x) → vagree v2 w2 (bitwise x) →
    vagree (Val.orl v1 v2) (Val.orl w1 w2) x :=
  vagree_bitwise64_binop Int64.or (lagree_bitwise_binop (· || ·) Int64.or Int64.bits_or)

theorem xorl_sound :
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (bitwise x) → vagree v2 w2 (bitwise x) →
    vagree (Val.xorl v1 v2) (Val.xorl w1 w2) x :=
  vagree_bitwise64_binop Int64.xor (lagree_bitwise_binop Bool.xor Int64.xor Int64.bits_xor)

theorem notl_sound :
    ∀ v w x,
    vagree v w (bitwise x) → vagree (Val.notl v) (Val.notl w) x := by
  intro v w x H
  rw [Val.notl_xorl, Val.notl_xorl]; exact xorl_sound _ _ _ _ _ H (vagree_same _ _)

/-! Shifts and rotates -/

def shlimm (x : nval) (n : Int.int) :=
  match x with
  | Nothing => Nothing
  | I m => I (Int.shru m n)
  |  _  => I (Int.shru Int.mone n)

theorem shlimm_sound :
    ∀ v w x n,
    vagree v w (shlimm x n) →
    vagree (Val.shl v (Vint n)) (Val.shl w (Vint n)) x := by
  intro v w x n H
  cases hlt : Int.ltu n Int.iwordsize
  · have E : ∀ u, Val.shl u (Vint n) = Vundef := by
      intro u; cases u <;> simp [Val.shl, hlt]
    rw [E, E]; exact vagree_same _ _
  · have E : ∀ u, Val.shl u (Vint n) =
        match u with | Vint a => Vint (Int.shl a n) | _ => Vundef := by
      intro u; cases u <;> simp [Val.shl, hlt]
    rw [E, E]
    cases x with
    | Nothing => trivial
    | I m => cases v <;> cases w <;> first | InvAgree | exact iagree_shl _ _ _ _ H
    | L m => cases v <;> cases w <;> InvAgree
    | All =>
      cases v <;> cases w <;> first | InvAgree | skip
      show Val.lessdef (Vint (Int.shl _ n)) (Vint (Int.shl _ n))
      apply Val.lessdef_same; congr 1; apply iagree_mone; exact iagree_shl _ _ _ _ H

def shruimm (x : nval) (n : Int.int) :=
  match x with
  | Nothing => Nothing
  | I m => I (Int.shl m n)
  |  _  => I (Int.shl Int.mone n)

theorem shruimm_sound :
    ∀ v w x n,
    vagree v w (shruimm x n) →
    vagree (Val.shru v (Vint n)) (Val.shru w (Vint n)) x := by
  intro v w x n H
  cases hlt : Int.ltu n Int.iwordsize
  · have E : ∀ u, Val.shru u (Vint n) = Vundef := by
      intro u; cases u <;> simp [Val.shru, hlt]
    rw [E, E]; exact vagree_same _ _
  · have E : ∀ u, Val.shru u (Vint n) =
        match u with | Vint a => Vint (Int.shru a n) | _ => Vundef := by
      intro u; cases u <;> simp [Val.shru, hlt]
    rw [E, E]
    cases x with
    | Nothing => trivial
    | I m => cases v <;> cases w <;> first | InvAgree | exact iagree_shru _ _ _ _ H
    | L m => cases v <;> cases w <;> InvAgree
    | All =>
      cases v <;> cases w <;> first | InvAgree | skip
      show Val.lessdef (Vint (Int.shru _ n)) (Vint (Int.shru _ n))
      apply Val.lessdef_same; congr 1; apply iagree_mone; exact iagree_shru _ _ _ _ H

def shrimm (x : nval) (n : Int.int) :=
  match x with
  | Nothing => Nothing
  | I m => I (let m' := Int.shl m n
              if Int.shru m' n = m
              then m'
              else Int.or m' (Int.repr Int.min_signed))
  |  _  => I (Int.or (Int.shl Int.mone n) (Int.repr Int.min_signed))

theorem shrimm_sound :
    ∀ v w x n,
    vagree v w (shrimm x n) →
    vagree (Val.shr v (Vint n)) (Val.shr w (Vint n)) x := by
  intro v w x n H
  cases hlt : Int.ltu n Int.iwordsize
  · have E : ∀ u, Val.shr u (Vint n) = Vundef := by
      intro u; cases u <;> simp [Val.shr, hlt]
    rw [E, E]; exact vagree_same _ _
  · have E : ∀ u, Val.shr u (Vint n) =
        match u with | Vint a => Vint (Int.shr a n) | _ => Vundef := by
      intro u; cases u <;> simp [Val.shr, hlt]
    rw [E, E]
    cases x with
    | Nothing => trivial
    | I m =>
      cases v <;> cases w <;> first | InvAgree | skip
      change iagree _ _ (if Int.shru (Int.shl m n) n = m then Int.shl m n
        else Int.or (Int.shl m n) (Int.repr Int.min_signed)) at H
      by_cases e : Int.shru (Int.shl m n) n = m
      · rw [if_pos e] at H; exact iagree_shr_1 _ _ _ _ e H
      · rw [if_neg e] at H; exact iagree_shr _ _ _ _ H
    | L m => cases v <;> cases w <;> InvAgree
    | All =>
      cases v <;> cases w <;> first | InvAgree | skip
      show Val.lessdef (Vint (Int.shr _ n)) (Vint (Int.shr _ n))
      apply Val.lessdef_same; congr 1; apply iagree_mone; exact iagree_shr _ _ _ _ H

def rol (x : nval) (amount : Int.int) :=
  match x with
  | Nothing => Nothing
  | I m => I (Int.ror m amount)
  |  _  => All

theorem rol_sound :
    ∀ v w x n,
    vagree v w (rol x n) →
    vagree (Val.rol v (Vint n)) (Val.rol w (Vint n)) x := by
  intro v w x n H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> first | InvAgree | exact iagree_rol _ _ _ _ H
  | L m => cases v <;> cases w <;> InvAgree
  | All =>
    cases H with
    | lessdef_refl => exact Val.lessdef_refl _
    | lessdef_undef => InvAgree

def ror (x : nval) (amount : Int.int) :=
  match x with
  | Nothing => Nothing
  | I m => I (Int.rol m amount)
  |  _  => All

theorem ror_sound :
    ∀ v w x n,
    vagree v w (ror x n) →
    vagree (Val.ror v (Vint n)) (Val.ror w (Vint n)) x := by
  intro v w x n H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> first | InvAgree | exact iagree_ror _ _ _ _ H
  | L m => cases v <;> cases w <;> InvAgree
  | All =>
    cases H with
    | lessdef_refl => exact Val.lessdef_refl _
    | lessdef_undef => InvAgree

def rolm (x : nval) (amount mask : Int.int) := rol (andimm x mask) amount

theorem rolm_sound :
    ∀ v w x amount mask,
    vagree v w (rolm x amount mask) →
    vagree (Val.rolm v amount mask) (Val.rolm w amount mask) x := by
  intro v w x amount mask H
  have X : ∀ u, Val.rolm u amount mask = Val.and (Val.rol u (Vint amount)) (Vint mask) := by
    intro u; cases u <;> rfl
  rw [X, X]
  exact andimm_sound _ _ _ _ (rol_sound _ _ _ _ H)


/-! 64 bit shifts and rotates -/

def shllimm (x : nval) (n : Int.int) :=
  match x with
  | Nothing => Nothing
  | L m => L (Int64.shru' m n)
  |  _  => L (Int64.shru' Int64.mone n)

theorem shllimm_sound :
    ∀ v w x n,
    vagree v w (shllimm x n) →
    vagree (Val.shll v (Vint n)) (Val.shll w (Vint n)) x := by
  intro v w x n H
  cases hlt : Int.ltu n Int64.iwordsize'
  · have E : ∀ u, Val.shll u (Vint n) = Vundef := by
      intro u; cases u <;> simp [Val.shll, hlt]
    rw [E, E]; exact vagree_same _ _
  · have E : ∀ u, Val.shll u (Vint n) =
        match u with | Vlong a => Vlong (Int64.shl' a n) | _ => Vundef := by
      intro u; cases u <;> simp [Val.shll, hlt]
    rw [E, E]
    cases x with
    | Nothing => trivial
    | I m => cases v <;> cases w <;> InvAgree
    | L m => cases v <;> cases w <;> first | InvAgree | exact lagree_shl _ _ _ _ H
    | All =>
      cases v <;> cases w <;> first | InvAgree | skip
      show Val.lessdef (Vlong (Int64.shl' _ n)) (Vlong (Int64.shl' _ n))
      apply Val.lessdef_same; congr 1; apply lagree_mone; exact lagree_shl _ _ _ _ H

def shrluimm (x : nval) (n : Int.int) :=
  match x with
  | Nothing => Nothing
  | L m => L (Int64.shl' m n)
  |  _  => L (Int64.shl' Int64.mone n)

theorem shrluimm_sound :
    ∀ v w x n,
    vagree v w (shrluimm x n) →
    vagree (Val.shrlu v (Vint n)) (Val.shrlu w (Vint n)) x := by
  intro v w x n H
  cases hlt : Int.ltu n Int64.iwordsize'
  · have E : ∀ u, Val.shrlu u (Vint n) = Vundef := by
      intro u; cases u <;> simp [Val.shrlu, hlt]
    rw [E, E]; exact vagree_same _ _
  · have E : ∀ u, Val.shrlu u (Vint n) =
        match u with | Vlong a => Vlong (Int64.shru' a n) | _ => Vundef := by
      intro u; cases u <;> simp [Val.shrlu, hlt]
    rw [E, E]
    cases x with
    | Nothing => trivial
    | I m => cases v <;> cases w <;> InvAgree
    | L m => cases v <;> cases w <;> first | InvAgree | exact lagree_shru _ _ _ _ H
    | All =>
      cases v <;> cases w <;> first | InvAgree | skip
      show Val.lessdef (Vlong (Int64.shru' _ n)) (Vlong (Int64.shru' _ n))
      apply Val.lessdef_same; congr 1; apply lagree_mone; exact lagree_shru _ _ _ _ H

def shrlimm (x : nval) (n : Int.int) :=
  match x with
  | Nothing => Nothing
  | L m => L (let m' := Int64.shl' m n
              if Int64.shru' m' n = m
              then m'
              else Int64.or m' (Int64.repr Int64.min_signed))
  |  _  => L (Int64.or (Int64.shl' Int64.mone n) (Int64.repr Int64.min_signed))

theorem shrlimm_sound :
    ∀ v w x n,
    vagree v w (shrlimm x n) →
    vagree (Val.shrl v (Vint n)) (Val.shrl w (Vint n)) x := by
  intro v w x n H
  cases hlt : Int.ltu n Int64.iwordsize'
  · have E : ∀ u, Val.shrl u (Vint n) = Vundef := by
      intro u; cases u <;> simp [Val.shrl, hlt]
    rw [E, E]; exact vagree_same _ _
  · have E : ∀ u, Val.shrl u (Vint n) =
        match u with | Vlong a => Vlong (Int64.shr' a n) | _ => Vundef := by
      intro u; cases u <;> simp [Val.shrl, hlt]
    rw [E, E]
    cases x with
    | Nothing => trivial
    | I m => cases v <;> cases w <;> InvAgree
    | L m =>
      cases v <;> cases w <;> first | InvAgree | skip
      change lagree _ _ (if Int64.shru' (Int64.shl' m n) n = m then Int64.shl' m n
        else Int64.or (Int64.shl' m n) (Int64.repr Int64.min_signed)) at H
      by_cases e : Int64.shru' (Int64.shl' m n) n = m
      · rw [if_pos e] at H; exact lagree_shr_1 _ _ _ _ e H
      · rw [if_neg e] at H; exact lagree_shr _ _ _ _ H
    | All =>
      cases v <;> cases w <;> first | InvAgree | skip
      show Val.lessdef (Vlong (Int64.shr' _ n)) (Vlong (Int64.shr' _ n))
      apply Val.lessdef_same; congr 1; apply lagree_mone; exact lagree_shr _ _ _ _ H

def roll (x : nval) (amount : Int.int) :=
  match x with
  | Nothing => Nothing
  | L m => L (Int64.ror m (Int64.repr (Int.unsigned amount)))
  |  _  => All

theorem roll_sound :
    ∀ v w x n,
    vagree v w (roll x n) →
    vagree (Val.roll v (Vint n)) (Val.roll w (Vint n)) x := by
  intro v w x n H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> InvAgree
  | L m => cases v <;> cases w <;> first | InvAgree | exact lagree_rol' _ _ _ _ H
  | All =>
    cases H with
    | lessdef_refl => exact Val.lessdef_refl _
    | lessdef_undef => InvAgree

def rorl (x : nval) (amount : Int.int) :=
  match x with
  | Nothing => Nothing
  | L m => L (Int64.rol' m amount)
  |  _  => All

theorem rorl_sound :
    ∀ v w x n,
    vagree v w (rorl x n) →
    vagree (Val.rorl v (Vint n)) (Val.rorl w (Vint n)) x := by
  intro v w x n H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> InvAgree
  | L m => cases v <;> cases w <;> first | InvAgree | exact lagree_ror _ _ _ _ H
  | All =>
    cases H with
    | lessdef_refl => exact Val.lessdef_refl _
    | lessdef_undef => InvAgree

def rolml (x : nval) (amount : Int.int) (mask : Int64.int) := roll (andlimm x mask) amount

theorem rolml_sound :
    ∀ v w x amount mask,
    vagree v w (rolml x amount mask) →
    vagree (Val.rolml v amount mask) (Val.rolml w amount mask) x := by
  intro v w x amount mask H
  have X : ∀ u, Val.rolml u amount mask = Val.andl (Val.roll u (Vint amount)) (Vlong mask) := by
    intro u; cases u <;> rfl
  rw [X, X]
  exact andlimm_sound _ _ _ _ (roll_sound _ _ _ _ H)


/-! Modular arithmetic operations: add, mul, opposite.
    Also subtraction, but only on 64-bit targets, otherwise
    the pointer - pointer case does not fit. -/

def modarith (x : nval) :=
  match x with
  | Nothing => Nothing
  | I m => I (complete_mask m)
  | L m => L (complete_mask64 m)
  | All => All

-- Lean: Rocq's definitions of `Int.sub`, `Int.mul`, `Int.neg` (and the 64-bit ones), which its
-- proofs unfold; the port's bodies are the `BitVec` operations.
private theorem int_sub_unsigned (x y : Int.int) :
    Int.sub x y = Int.repr (Int.unsigned x - Int.unsigned y) := by
  show Wrd.sub x y = Wrd.repr 32 (Wrd.unsigned x - Wrd.unsigned y)
  rw [Int.sub_eq_add_neg, Wrd.repr, BitVec.ofInt_add, BitVec.ofInt_neg, ← Wrd.repr, ← Wrd.repr,
    Wrd.repr_unsigned, Wrd.repr_unsigned]
  exact BitVec.sub_eq_add_neg x y

private theorem int_mul_unsigned (x y : Int.int) :
    Int.mul x y = Int.repr (Int.unsigned x * Int.unsigned y) := by
  show Wrd.mul x y = Wrd.repr 32 (Wrd.unsigned x * Wrd.unsigned y)
  rw [Wrd.repr, BitVec.ofInt_mul, ← Wrd.repr, ← Wrd.repr, Wrd.repr_unsigned, Wrd.repr_unsigned]
  rfl

private theorem int_neg_unsigned (x : Int.int) :
    Int.neg x = Int.repr (- Int.unsigned x) := by
  show Wrd.neg x = Wrd.repr 32 (- Wrd.unsigned x)
  rw [← Wrd.neg_repr, Wrd.repr_unsigned]

private theorem int64_mul_unsigned (x y : Int64.int) :
    Int64.mul x y = Int64.repr (Int64.unsigned x * Int64.unsigned y) := by
  show Wrd.mul x y = Wrd.repr 64 (Wrd.unsigned x * Wrd.unsigned y)
  rw [Wrd.repr, BitVec.ofInt_mul, ← Wrd.repr, ← Wrd.repr, Wrd.repr_unsigned, Wrd.repr_unsigned]
  rfl

private theorem int64_neg_unsigned (x : Int64.int) :
    Int64.neg x = Int64.repr (- Int64.unsigned x) := by
  show Wrd.neg x = Wrd.repr 64 (- Wrd.unsigned x)
  rw [← Wrd.neg_repr, Wrd.repr_unsigned]

theorem add_sound :
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (modarith x) → vagree v2 w2 (modarith x) →
    vagree (Val.add v1 v2) (Val.add w1 w2) x := by
  intro v1 w1 v2 w2 x H H0
  cases x with
  | Nothing => trivial
  | I m =>
    cases v1 <;> cases v2 <;> first | InvAgree | skip
    cases w1 <;> cases w2 <;> first | InvAgree | skip
    show iagree (Int.add _ _) (Int.add _ _) m
    rw [Int.add_unsigned, Int.add_unsigned]
    exact eqmod_iagree _ _ _
      (eqmod_add _ _ _ _ _ (iagree_eqmod _ _ _ H) (iagree_eqmod _ _ _ H0))
  | L m => cases v1 <;> cases v2 <;> InvAgree
  | All =>
    cases H with
    | lessdef_refl =>
      cases H0 with
      | lessdef_refl => exact Val.lessdef_refl _
      | lessdef_undef => cases v1 <;> InvAgree
    | lessdef_undef => InvAgree

theorem sub_sound :
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (modarith x) → vagree v2 w2 (modarith x) →
    Archi.ptr64 = true →
    vagree (Val.sub v1 v2) (Val.sub w1 w2) x := by
  intro v1 w1 v2 w2 x H H0 _
  cases x with
  | Nothing => trivial
  | I m =>
    cases v1 <;> cases v2 <;> first | InvAgree | skip
    cases w1 <;> cases w2 <;> first | InvAgree | skip
    show iagree (Int.sub _ _) (Int.sub _ _) m
    rw [int_sub_unsigned, int_sub_unsigned]
    exact eqmod_iagree _ _ _
      (eqmod_sub _ _ _ _ _ (iagree_eqmod _ _ _ H) (iagree_eqmod _ _ _ H0))
  | L m => cases v1 <;> cases v2 <;> InvAgree
  | All =>
    cases H with
    | lessdef_refl =>
      cases H0 with
      | lessdef_refl => exact Val.lessdef_refl _
      | lessdef_undef => cases v1 <;> InvAgree
    | lessdef_undef => InvAgree

theorem modarith_idem : ∀ nv, modarith (modarith nv) = modarith nv := by
  intro nv
  cases nv with
  | Nothing => rfl
  | I m => show I _ = I _; rw [complete_mask_idem]
  | L m => show L _ = L _; rw [complete_mask64_idem]
  | All => rfl

theorem mul_sound :
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (modarith x) → vagree v2 w2 (modarith x) →
    vagree (Val.mul v1 v2) (Val.mul w1 w2) x := by
  intro v1 w1 v2 w2 x H H0
  cases x with
  | Nothing => trivial
  | I m =>
    cases v1 <;> cases v2 <;> first | InvAgree | skip
    cases w1 <;> cases w2 <;> first | InvAgree | skip
    show iagree (Int.mul _ _) (Int.mul _ _) m
    rw [int_mul_unsigned, int_mul_unsigned]
    exact eqmod_iagree _ _ _
      (eqmod_mult _ _ _ _ _ (iagree_eqmod _ _ _ H) (iagree_eqmod _ _ _ H0))
  | L m => cases v1 <;> cases v2 <;> InvAgree
  | All =>
    cases H with
    | lessdef_refl =>
      cases H0 with
      | lessdef_refl => exact Val.lessdef_refl _
      | lessdef_undef => cases v1 <;> InvAgree
    | lessdef_undef => InvAgree

theorem neg_sound :
    ∀ v w x,
    vagree v w (modarith x) →
    vagree (Val.neg v) (Val.neg w) x := by
  intro v w x H
  cases x with
  | Nothing => trivial
  | I m =>
    cases v <;> cases w <;> first | InvAgree | skip
    show iagree (Int.neg _) (Int.neg _) m
    rw [int_neg_unsigned, int_neg_unsigned]
    exact eqmod_iagree _ _ _ (eqmod_neg _ _ _ (iagree_eqmod _ _ _ H))
  | L m => cases v <;> cases w <;> InvAgree
  | All =>
    cases H with
    | lessdef_refl => exact Val.lessdef_refl _
    | lessdef_undef => InvAgree

theorem addl_sound :
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (modarith x) → vagree v2 w2 (modarith x) →
    vagree (Val.addl v1 v2) (Val.addl w1 w2) x := by
  intro v1 w1 v2 w2 x H H0
  cases x with
  | Nothing => trivial
  | I m => cases v1 <;> cases v2 <;> InvAgree
  | L m =>
    cases v1 <;> cases v2 <;> first | InvAgree | skip
    cases w1 <;> cases w2 <;> first | InvAgree | skip
    show lagree (Int64.add _ _) (Int64.add _ _) m
    rw [Int64.add_unsigned, Int64.add_unsigned]
    exact eqmod_lagree _ _ _
      (eqmod_add _ _ _ _ _ (lagree_eqmod _ _ _ H) (lagree_eqmod _ _ _ H0))
  | All =>
    cases H with
    | lessdef_refl =>
      cases H0 with
      | lessdef_refl => exact Val.lessdef_refl _
      | lessdef_undef => cases v1 <;> InvAgree
    | lessdef_undef => InvAgree

theorem subl_sound :
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (modarith x) → vagree v2 w2 (modarith x) →
    Archi.ptr64 = false →
    vagree (Val.subl v1 v2) (Val.subl w1 w2) x := by
  intro v1 w1 v2 w2 x _ _ H1
  exact absurd H1 (by decide)

theorem mull_sound :
    ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (modarith x) → vagree v2 w2 (modarith x) →
    vagree (Val.mull v1 v2) (Val.mull w1 w2) x := by
  intro v1 w1 v2 w2 x H H0
  cases x with
  | Nothing => trivial
  | I m => cases v1 <;> cases v2 <;> InvAgree
  | L m =>
    cases v1 <;> cases v2 <;> first | InvAgree | skip
    cases w1 <;> cases w2 <;> first | InvAgree | skip
    show lagree (Int64.mul _ _) (Int64.mul _ _) m
    rw [int64_mul_unsigned, int64_mul_unsigned]
    exact eqmod_lagree _ _ _
      (eqmod_mult _ _ _ _ _ (lagree_eqmod _ _ _ H) (lagree_eqmod _ _ _ H0))
  | All =>
    cases H with
    | lessdef_refl =>
      cases H0 with
      | lessdef_refl => exact Val.lessdef_refl _
      | lessdef_undef => cases v1 <;> InvAgree
    | lessdef_undef => InvAgree

theorem negl_sound :
    ∀ v w x,
    vagree v w (modarith x) →
    vagree (Val.negl v) (Val.negl w) x := by
  intro v w x H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> InvAgree
  | L m =>
    cases v <;> cases w <;> first | InvAgree | skip
    show lagree (Int64.neg _) (Int64.neg _) m
    rw [int64_neg_unsigned, int64_neg_unsigned]
    exact eqmod_lagree _ _ _ (eqmod_neg _ _ _ (lagree_eqmod _ _ _ H))
  | All =>
    cases H with
    | lessdef_refl => exact Val.lessdef_refl _
    | lessdef_undef => InvAgree

/-! Conversions: zero extension, sign extension, 32/64 bit conversions -/

def zero_ext (n : Int) (x : nval) :=
  match x with
  | Nothing => Nothing
  | I m => I (Int.zero_ext n m)
  |  _  => I (Int.zero_ext n Int.mone)

theorem zero_ext_sound :
    ∀ v w x n,
    vagree v w (zero_ext n x) →
    0 ≤ n →
    vagree (Val.zero_ext n v) (Val.zero_ext n w) x := by
  intro v w x n H H0
  cases x with
  | Nothing => trivial
  | I m =>
    cases v <;> cases w <;> first | InvAgree | skip
    intro i1 hi hm
    show Int.testbit (Int.zero_ext n _) i1 = Int.testbit (Int.zero_ext n _) i1
    rw [Int.bits_zero_ext _ _ _ hi.1, Int.bits_zero_ext _ _ _ hi.1]
    by_cases h : i1 < n
    · rw [if_pos h, if_pos h]
      apply H _ hi
      rw [Int.bits_zero_ext _ _ _ hi.1, if_pos h]; exact hm
    · rw [if_neg h, if_neg h]
  | L m => cases v <;> cases w <;> InvAgree
  | All =>
    cases v <;> cases w <;> first | InvAgree | skip
    show Val.lessdef (Vint (Int.zero_ext n _)) (Vint (Int.zero_ext n _))
    apply Val.lessdef_same; congr 1
    apply Int.same_bits_eq; intro i1 hi
    rw [Int.bits_zero_ext _ _ _ hi.1, Int.bits_zero_ext _ _ _ hi.1]
    by_cases h : i1 < n
    · rw [if_pos h, if_pos h]
      apply H _ hi
      rw [Int.bits_zero_ext _ _ _ hi.1, if_pos h]; exact Int.bits_mone _ hi
    · rw [if_neg h, if_neg h]

def sign_ext (n : Int) (x : nval) :=
  match x with
  | Nothing => Nothing
  | I m => I (Int.or (Int.zero_ext n m) (Int.shl Int.one (Int.repr (n - 1))))
  |  _  => I (Int.zero_ext n Int.mone)

theorem sign_ext_sound :
    ∀ v w x n,
    vagree v w (sign_ext n x) →
    0 < n →
    vagree (Val.sign_ext n v) (Val.sign_ext n w) x := by
  intro v w x n H H0
  have hz := int_zwordsize
  cases x with
  | Nothing => trivial
  | I m =>
    cases v <;> cases w <;> first | InvAgree | skip
    intro i1 hi hm
    show Int.testbit (Int.sign_ext n _) i1 = Int.testbit (Int.sign_ext n _) i1
    rw [Int.bits_sign_ext _ _ _ hi, Int.bits_sign_ext _ _ _ hi]
    have hj : 0 ≤ (if i1 < n then i1 else n - 1) ∧ (if i1 < n then i1 else n - 1) < Int.zwordsize := by
      split <;> constructor <;> omega
    apply H _ hj
    rw [Int.bits_or _ _ _ hj]
    by_cases h : i1 < n
    · simp only [if_pos h] at hj ⊢
      rw [Int.bits_zero_ext _ _ _ hj.1, if_pos h, hm, Bool.true_or]
    · simp only [if_neg h] at hj ⊢
      have := Int.wordsize_max_unsigned
      rw [Int.bits_shl _ _ _ hj, Int.unsigned_repr _ ⟨by omega, by omega⟩, if_neg (by omega),
        show n - 1 - (n - 1) = 0 by omega, Int.bits_one]
      simp
  | L m => cases v <;> cases w <;> InvAgree
  | All =>
    cases v <;> cases w <;> first | InvAgree | skip
    show Val.lessdef (Vint (Int.sign_ext n _)) (Vint (Int.sign_ext n _))
    apply Val.lessdef_same; congr 1
    apply Int.same_bits_eq; intro i1 hi
    rw [Int.bits_sign_ext _ _ _ hi, Int.bits_sign_ext _ _ _ hi]
    have hj : 0 ≤ (if i1 < n then i1 else n - 1) ∧ (if i1 < n then i1 else n - 1) < Int.zwordsize := by
      split <;> constructor <;> omega
    apply H _ hj
    rw [Int.bits_zero_ext _ _ _ hj.1, if_pos (by split <;> omega)]
    exact Int.bits_mone _ hj

def loword (x : nval) :=
  match x with
  | Nothing => Nothing
  | I m => L (Int64.ofwords Int.zero m)
  |  _  => L (Int64.ofwords Int.zero Int.mone)

theorem loword_sound : ∀ v w x,
    vagree v w (loword x) →
    vagree (Val.loword v) (Val.loword w) x := by
  have A : Int.zwordsize < Int64.zwordsize := by decide
  have B : ∀ i j m,
      lagree i j (Int64.ofwords Int.zero m) →
      iagree (Int64.loword i) (Int64.loword j) m := by
    intro i j m H i0 hi hm
    rw [Int64.bits_loword _ _ hi, Int64.bits_loword _ _ hi]
    apply H _ ⟨hi.1, by omega⟩
    rw [Int64.bits_ofwords _ _ _ ⟨hi.1, by omega⟩, if_pos hi.2]; exact hm
  intro v w x H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> first | InvAgree | exact B _ _ _ H
  | L m => cases v <;> cases w <;> InvAgree
  | All =>
    cases v <;> cases w <;> first | InvAgree | skip
    show Val.lessdef (Vint (Int64.loword _)) (Vint (Int64.loword _))
    apply Val.lessdef_same; congr 1; apply iagree_mone; exact B _ _ _ H

def hiword (x : nval) :=
  match x with
  | Nothing => Nothing
  | I m => L (Int64.ofwords m Int.zero)
  |  _  => L (Int64.ofwords Int.mone Int.zero)

theorem hiword_sound : ∀ v w x,
    vagree v w (hiword x) →
    vagree (Val.hiword v) (Val.hiword w) x := by
  have A : Int64.zwordsize = 2 * Int.zwordsize := by decide
  have B : ∀ i j m,
      lagree i j (Int64.ofwords m Int.zero) →
      iagree (Int64.hiword i) (Int64.hiword j) m := by
    intro i j m H i0 hi hm
    rw [Int64.bits_hiword _ _ hi, Int64.bits_hiword _ _ hi]
    apply H _ ⟨by omega, by omega⟩
    rw [Int64.bits_ofwords _ _ _ ⟨by omega, by omega⟩, if_neg (by omega),
      show i0 + Int.zwordsize - Int.zwordsize = i0 by omega]
    exact hm
  intro v w x H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> first | InvAgree | exact B _ _ _ H
  | L m => cases v <;> cases w <;> InvAgree
  | All =>
    cases v <;> cases w <;> first | InvAgree | skip
    show Val.lessdef (Vint (Int64.hiword _)) (Vint (Int64.hiword _))
    apply Val.lessdef_same; congr 1; apply iagree_mone; exact B _ _ _ H

def makelong_lo (x : nval) :=
  match x with
  | Nothing => Nothing
  | L m => I (Int64.loword m)
  | _ => All

def makelong_hi (x : nval) :=
  match x with
  | Nothing => Nothing
  | L m => I (Int64.hiword m)
  | _ => All

theorem makelong_sound : ∀ v1 w1 v2 w2 x,
    vagree v1 w1 (makelong_hi x) →
    vagree v2 w2 (makelong_lo x) →
    vagree (Val.longofwords v1 v2) (Val.longofwords w1 w2) x := by
  have A : Int64.zwordsize = 2 * Int.zwordsize := by decide
  have B : ∀ i1 j1 i2 j2 m,
      iagree i1 j1 (Int64.hiword m) → iagree i2 j2 (Int64.loword m) →
      lagree (Int64.ofwords i1 i2) (Int64.ofwords j1 j2) m := by
    intro i1 j1 i2 j2 m H H0 i hi hm
    rw [Int64.bits_ofwords _ _ _ hi, Int64.bits_ofwords _ _ _ hi]
    by_cases h : i < Int.zwordsize
    · rw [if_pos h, if_pos h]
      apply H0 _ ⟨hi.1, h⟩
      rw [Int64.bits_loword _ _ ⟨hi.1, h⟩]; exact hm
    · rw [if_neg h, if_neg h]
      apply H _ ⟨by omega, by omega⟩
      rw [Int64.bits_hiword _ _ ⟨by omega, by omega⟩,
        show i - Int.zwordsize + Int.zwordsize = i by omega]
      exact hm
  intro v1 w1 v2 w2 x H H0
  cases x with
  | Nothing => trivial
  | I m => cases v1 <;> cases v2 <;> InvAgree
  | L m =>
    cases v1 <;> cases v2 <;> first | InvAgree | skip
    cases w1 <;> cases w2 <;> first | InvAgree | exact B _ _ _ _ _ H H0
  | All => exact Val.longofwords_lessdef _ _ _ _ H H0

def longofintu (x : nval) :=
  match x with
  | Nothing => Nothing
  | L m => I (Int64.loword m)
  |  _  => All

theorem longofintu_sound : ∀ v w x,
    vagree v w (longofintu x) →
    vagree (Val.longofintu v) (Val.longofintu w) x := by
  have B : ∀ i j m,
      iagree i j (Int64.loword m) →
      lagree (Int64.repr (Int.unsigned i)) (Int64.repr (Int.unsigned j)) m := by
    intro i j m H i0 hi hm
    rw [Int64.testbit_repr _ _ hi, Int64.testbit_repr _ _ hi]
    change Int.testbit i i0 = Int.testbit j i0
    by_cases h : i0 < Int.zwordsize
    · apply H _ ⟨hi.1, h⟩
      rw [Int64.bits_loword _ _ ⟨hi.1, h⟩]; exact hm
    · rw [Int.bits_above _ _ (by omega), Int.bits_above _ _ (by omega)]
  intro v w x H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> InvAgree
  | L m => cases v <;> cases w <;> first | InvAgree | exact B _ _ _ H
  | All =>
    cases H with
    | lessdef_refl => exact Val.lessdef_refl _
    | lessdef_undef => InvAgree

def longofint (x : nval) :=
  match x with
  | Nothing => Nothing
  | L m => I (Int.or (Int64.loword m) (Int.shl Int.one (Int.repr 31)))
  |  _  => All

theorem longofint_sound : ∀ v w x,
    vagree v w (longofint x) →
    vagree (Val.longofint v) (Val.longofint w) x := by
  have B : ∀ i j m,
      iagree i j (Int.or (Int64.loword m) (Int.shl Int.one (Int.repr 31))) →
      lagree (Int64.repr (Int.signed i)) (Int64.repr (Int.signed j)) m := by
    intro i j m H i0 hi hm
    rw [Int64.testbit_repr _ _ hi, Int64.testbit_repr _ _ hi]
    rw [Int.bits_signed _ _ hi.1, Int.bits_signed _ _ hi.1]
    by_cases h : i0 < Int.zwordsize
    · simp only [if_pos h]
      apply H _ ⟨hi.1, h⟩
      rw [Int.bits_or _ _ _ ⟨hi.1, h⟩, Int64.bits_loword _ _ ⟨hi.1, h⟩, hm, Bool.true_or]
    · simp only [if_neg h]
      have H0 : 0 ≤ Int.zwordsize - 1 ∧ Int.zwordsize - 1 < Int.zwordsize := by decide
      apply H _ H0
      rw [Int.bits_or _ _ _ H0]
      rw [show Int.testbit (Int.shl Int.one (Int.repr 31)) (Int.zwordsize - 1) = true by decide,
        Bool.or_true]
  intro v w x H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> InvAgree
  | L m => cases v <;> cases w <;> first | InvAgree | exact B _ _ _ H
  | All =>
    cases H with
    | lessdef_refl => exact Val.lessdef_refl _
    | lessdef_undef => InvAgree

/-! The needs of a memory store concerning the value being stored. -/

def store_argument (chunk : AST.memory_chunk) :=
  match chunk with
  | .Mbool | .Mint8signed | .Mint8unsigned => I (Int.repr 255)
  | .Mint16signed | .Mint16unsigned => I (Int.repr 65535)
  |  _  => All

theorem store_argument_sound :
    ∀ chunk v w,
    vagree v w (store_argument chunk) →
    list_forall2 memval_lessdef (encode_val chunk v) (encode_val chunk w) := by
  intro chunk v w H
  have UNDEF : list_forall2 memval_lessdef
      (List.replicate (size_chunk_nat chunk) Undef)
      (encode_val chunk w) := by
    rw [← encode_val_length chunk w]
    exact repeat_Undef_inject_any _ _
  have SAME : ∀ vl1 vl2,
      vl1 = vl2 →
      list_forall2 memval_lessdef vl1 vl2 := by
    intro vl1 vl2 h; subst vl2
    induction vl1 with
    | nil => exact list_forall2.list_forall2_nil
    | cons a vl IH => exact list_forall2.list_forall2_cons _ _ _ _ (memval_lessdef_refl a) IH
  have C8 : complete_mask (Int.repr 255) = Int.repr 255 := by decide
  have C16 : complete_mask (Int.repr 65535) = Int.repr 65535 := by decide
  have S8 : Int.size (Int.repr 255) = 8 := by decide
  have S16 : Int.size (Int.repr 65535) = 16 := by decide
  cases chunk
  case Mbool | Mint8signed | Mint8unsigned =>
    cases v <;> first | exact UNDEF | skip
    cases w <;> first | InvAgree | skip
    rename_i i i0
    apply SAME; show inj_bytes (encode_int 1 _) = inj_bytes (encode_int 1 _); congr 1
    apply encode_int_8_mod
    rw [← S8]; apply iagree_eqmod; rw [C8]; exact H
  case Mint16signed | Mint16unsigned =>
    cases v <;> first | exact UNDEF | skip
    cases w <;> first | InvAgree | skip
    rename_i i i0
    apply SAME; show inj_bytes (encode_int 2 _) = inj_bytes (encode_int 2 _); congr 1
    apply encode_int_16_mod
    rw [← S16]; apply iagree_eqmod; rw [C16]; exact H
  all_goals exact encode_val_inject _ _ _ _ ((val_inject_id _ _).2 H)

theorem store_argument_load_result :
    ∀ chunk v w,
    vagree v w (store_argument chunk) →
    Val.lessdef (Val.load_result chunk v) (Val.load_result chunk w) := by
  intro chunk v w H
  cases chunk <;> first | exact Val.load_result_lessdef _ _ _ H | skip
  all_goals (cases v <;> cases w <;> first | InvAgree | skip)
  · exact Val.norm_bool_lessdef _ _ (zero_ext_sound (Vint _) (Vint _) All 8 H (by decide))
  · exact sign_ext_sound (Vint _) (Vint _) All 8 H (by decide)
  · exact zero_ext_sound (Vint _) (Vint _) All 8 H (by decide)
  · exact sign_ext_sound (Vint _) (Vint _) All 16 H (by decide)
  · exact zero_ext_sound (Vint _) (Vint _) All 16 H (by decide)

/-! The needs of a comparison -/

def maskzero (n : Int.int) := I n

theorem maskzero_sound :
    ∀ v w n b,
    vagree v w (maskzero n) →
    Val.maskzero_bool v n = some b →
    Val.maskzero_bool w n = some b := by
  intro v w n b H H0
  cases v <;> cases w <;> simp only [Val.maskzero_bool] at H0 ⊢ <;>
    first | (cases H0; done) | exact False.elim H | skip
  rw [← H0, (iagree_and_eq _ _ _).1 H]

/-! The needs of a select -/

theorem normalize_sound :
    ∀ v w x ty,
    vagree v w x →
    vagree (Val.normalize v ty) (Val.normalize w ty) x := by
  intro v w x ty H
  cases x with
  | Nothing => trivial
  | I m => cases v <;> cases w <;> cases ty <;> first | InvAgree | exact H
  | L m => cases v <;> cases w <;> cases ty <;> first | InvAgree | exact H
  | All => exact Val.normalize_lessdef _ _ _ H

theorem select_sound :
    ∀ ob v1 v2 w1 w2 ty x,
    vagree v1 w1 x → vagree v2 w2 x →
    vagree (Val.select ob v1 v2 ty) (Val.select ob w1 w2 ty) x := by
  intro ob v1 v2 w1 w2 ty x H H0
  cases ob with
  | none => exact vagree_same _ _
  | some b => exact normalize_sound _ _ _ _ (by cases b <;> assumption)

/-! The default abstraction: if the result is unused, the arguments are
  unused; otherwise, the arguments are needed in full. -/

def default (x : nval) :=
  match x with
  | Nothing => Nothing
  |  _  => All

section DEFAULT

variable (ge : genv)
variable (sp : block)
variable (m1 m2 : Mem.mem)
variable (PERM : ∀ b ofs k p, Mem.perm m1 b ofs k p → Mem.perm m2 b ofs k p)

include PERM in
private theorem valid_pointer_inj :
    ∀ b1 ofs b2 delta,
    inject_id b1 = some (b2, delta) →
    Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
    Mem.valid_pointer m2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true := by
  unfold inject_id; intro b1 ofs b2 delta H H0
  cases H
  rw [show Ptrofs.repr 0 = Ptrofs.zero from rfl, Ptrofs.add_zero]
  rw [Mem.valid_pointer_nonempty_perm] at *; exact PERM _ _ _ _ H0

include PERM in
private theorem weak_valid_pointer_inj :
    ∀ b1 ofs b2 delta,
    inject_id b1 = some (b2, delta) →
    Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
    Mem.weak_valid_pointer m2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true := by
  unfold inject_id; intro b1 ofs b2 delta H H0
  cases H
  rw [show Ptrofs.repr 0 = Ptrofs.zero from rfl, Ptrofs.add_zero]
  rw [Mem.weak_valid_pointer_spec] at *
  rw [Mem.valid_pointer_nonempty_perm, Mem.valid_pointer_nonempty_perm] at *
  rcases H0 with H0 | H0
  · exact Or.inl (PERM _ _ _ _ H0)
  · exact Or.inr (PERM _ _ _ _ H0)

private theorem weak_valid_pointer_no_overflow :
    ∀ b1 ofs b2 delta,
    inject_id b1 = some (b2, delta) →
    Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
    0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
      Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤ Ptrofs.max_unsigned := by
  unfold inject_id; intro b1 ofs b2 delta H _
  cases H
  rw [show Ptrofs.unsigned (Ptrofs.repr 0) = 0 from rfl, _root_.Int.add_zero]
  exact Ptrofs.unsigned_range_2 _

private theorem valid_different_pointers_inj :
    ∀ b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
    b1 ≠ b2 →
    Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs1) = true →
    Mem.valid_pointer m1 b2 (Ptrofs.unsigned ofs2) = true →
    inject_id b1 = some (b1', delta1) →
    inject_id b2 = some (b2', delta2) →
    b1' ≠ b2' ∨
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠
      Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2)) := by
  unfold inject_id; intro b1 ofs1 b2 ofs2 b1' delta1 b2' delta2 H _ _ H2 H3
  cases H2; cases H3; exact Or.inl H

include PERM in
theorem default_needs_of_condition_sound :
    ∀ cond args1 b args2,
    eval_condition cond args1 m1 = some b →
    vagree_list args1 args2 [] →
    eval_condition cond args2 m2 = some b := by
  intro cond args1 b args2 H H0
  exact eval_condition_inj (f := inject_id) (valid_pointer_inj m1 m2 PERM)
    (weak_valid_pointer_inj m1 m2 PERM) (weak_valid_pointer_no_overflow m1)
    (valid_different_pointers_inj m1) cond args1 args2 b
    ((val_inject_list_lessdef _ _).1 (lessdef_vagree_list _ _ H0)) H

include PERM in
theorem default_needs_of_operation_sound :
    ∀ op args1 v1 args2 nv,
    eval_operation ge (Vptr sp Ptrofs.zero) op args1 m1 = some v1 →
    vagree_list args1 args2 []
    ∨ vagree_list args1 args2 (default nv :: [])
    ∨ vagree_list args1 args2 (default nv :: default nv :: [])
    ∨ vagree_list args1 args2 (default nv :: default nv :: default nv :: []) →
    nv ≠ Nothing →
    ∃ v2,
       eval_operation ge (Vptr sp Ptrofs.zero) op args2 m2 = some v2
    ∧ vagree v1 v2 nv := by
  intro op args1 v1 args2 nv H H0 H1
  have H2 : default nv = All := by cases nv <;> first | rfl | exact absurd rfl H1
  rw [H2] at H0
  have H3 : Val.lessdef_list args1 args2 := by
    rcases H0 with H0 | H0 | H0 | H0
    · exact lessdef_vagree_list _ _ H0
    · cases H0 with
      | vagree_list_nil => exact Val.lessdef_list_nil
      | vagree_list_cons h1 h2 => exact Val.lessdef_list_cons h1 (lessdef_vagree_list _ _ h2)
    · cases H0 with
      | vagree_list_nil => exact Val.lessdef_list_nil
      | vagree_list_cons h1 h2 =>
        cases h2 with
        | vagree_list_nil => exact Val.lessdef_list_cons h1 Val.lessdef_list_nil
        | vagree_list_cons h3 h4 =>
          exact Val.lessdef_list_cons h1 (Val.lessdef_list_cons h3 (lessdef_vagree_list _ _ h4))
    · cases H0 with
      | vagree_list_nil => exact Val.lessdef_list_nil
      | vagree_list_cons h1 h2 =>
        cases h2 with
        | vagree_list_nil => exact Val.lessdef_list_cons h1 Val.lessdef_list_nil
        | vagree_list_cons h3 h4 =>
          cases h4 with
          | vagree_list_nil =>
            exact Val.lessdef_list_cons h1 (Val.lessdef_list_cons h3 Val.lessdef_list_nil)
          | vagree_list_cons h5 h6 =>
            exact Val.lessdef_list_cons h1 (Val.lessdef_list_cons h3
              (Val.lessdef_list_cons h5 (lessdef_vagree_list _ _ h6)))
  obtain ⟨v2, A, B⟩ := eval_operation_inj (ge1 := ge) (ge2 := ge) (f := inject_id)
    (valid_pointer_inj m1 m2 PERM) (weak_valid_pointer_inj m1 m2 PERM)
    (weak_valid_pointer_no_overflow m1) (valid_different_pointers_inj m1)
    op (Vptr sp Ptrofs.zero) args1 (Vptr sp Ptrofs.zero) args2 v1
    (fun _ _ _ => (val_inject_lessdef _ _).1 (Val.lessdef_refl _))
    ((val_inject_lessdef _ _).1 (Val.lessdef_refl _))
    ((val_inject_list_lessdef _ _).1 H3) H
  exact ⟨v2, A, vagree_lessdef _ _ _ ((val_inject_lessdef _ _).2 B)⟩

end DEFAULT

/-! ## Detecting operations that are redundant and can be turned into a move -/

def andimm_redundant (x : nval) (n : Int.int) :=
  match x with
  | Nothing => true
  | I m => proj_sumbool (Int.eq_dec (Int.and m (Int.not n)) Int.zero)
  |  _  => false

theorem andimm_redundant_sound :
    ∀ v w x n,
    andimm_redundant x n = true →
    vagree v w (andimm x n) →
    vagree (Val.and v (Vint n)) w x := by
  intro v w x n H H0
  cases x with
  | Nothing => trivial
  | I m =>
    have H' : Int.and m (Int.not n) = Int.zero := proj_sumbool_true _ _ H
    cases v <;> cases w <;> first | InvAgree | skip
    intro i1 hi H2
    have := eq_same_bits i1 _ _ H'
    rw [Int.bits_and _ _ _ hi, Int.bits_not _ _ hi, H2, Int.bits_zero] at this
    show Int.testbit (Int.and _ n) i1 = _
    cases N : Int.testbit n i1
    · rw [N] at this; exact absurd this (by decide)
    · rw [Int.bits_and _ _ _ hi, N, Bool.and_true]
      apply H0 _ hi
      rw [Int.bits_and _ _ _ hi, H2, N]; rfl
  | L m => exact (Bool.false_ne_true H).elim
  | All => exact (Bool.false_ne_true H).elim

def orimm_redundant (x : nval) (n : Int.int) :=
  match x with
  | Nothing => true
  | I m => proj_sumbool (Int.eq_dec (Int.and m n) Int.zero)
  |  _  => false

theorem orimm_redundant_sound :
    ∀ v w x n,
    orimm_redundant x n = true →
    vagree v w (orimm x n) →
    vagree (Val.or v (Vint n)) w x := by
  intro v w x n H H0
  cases x with
  | Nothing => trivial
  | I m =>
    have H' : Int.and m n = Int.zero := proj_sumbool_true _ _ H
    cases v <;> cases w <;> first | InvAgree | skip
    rename_i i i0
    apply iagree_not'
    show iagree (Int.not (Int.or i n)) (Int.not i0) m
    rw [Int.not_or_and_not]
    exact andimm_redundant_sound (Vint (Int.not i)) (Vint (Int.not i0)) (I m) (Int.not n)
      (by show proj_sumbool (Int.eq_dec (Int.and m (Int.not (Int.not n))) Int.zero) = true
          rw [Int.not_involutive]; exact proj_sumbool_is_true _ _ H')
      (iagree_not _ _ _ H0)
  | L m => exact (Bool.false_ne_true H).elim
  | All => exact (Bool.false_ne_true H).elim

def rolm_redundant (x : nval) (amount mask : Int.int) :=
  proj_sumbool (Int.eq_dec amount Int.zero) && andimm_redundant x mask

theorem rolm_redundant_sound :
    ∀ v w x amount mask,
    rolm_redundant x amount mask = true →
    vagree v w (rolm x amount mask) →
    vagree (Val.rolm v amount mask) w x := by
  intro v w x amount mask H H0
  simp only [rolm_redundant, Bool.and_eq_true] at H
  obtain ⟨H1, H2⟩ := H
  have E : amount = Int.zero := proj_sumbool_true _ _ H1
  subst E
  rw [Val.rolm_zero]
  apply andimm_redundant_sound _ _ _ _ H2
  have H : ∀ n, Int.ror n Int.zero = n := by
    intro n
    rw [Int.ror_rol_neg _ _ int_wordsize_divides_modulus, Int.neg_zero, Int.rol_zero]
  cases x <;> simp only [rolm, rol, andimm, H] at H0 ⊢ <;> exact H0

def zero_ext_redundant (n : Int) (x : nval) :=
  match x with
  | Nothing => true
  | I m => proj_sumbool (Int.eq_dec (Int.zero_ext n m) m)
  |  _  => false

theorem zero_ext_redundant_sound :
    ∀ v w x n,
    zero_ext_redundant n x = true →
    vagree v w (zero_ext n x) →
    0 ≤ n →
    vagree (Val.zero_ext n v) w x := by
  intro v w x n H H0 H1
  cases x with
  | Nothing => trivial
  | I m =>
    have H' : Int.zero_ext n m = m := proj_sumbool_true _ _ H
    cases v <;> cases w <;> first | InvAgree | skip
    show iagree (Int.zero_ext n _) _ m
    rw [← H']
    intro i1 hi H3
    rw [Int.bits_zero_ext _ _ _ hi.1]
    by_cases h : i1 < n
    · rw [if_pos h]; exact H0 _ hi H3
    · rw [Int.bits_zero_ext _ _ _ hi.1, if_neg h] at H3; exact absurd H3 Bool.false_ne_true
  | L m => exact (Bool.false_ne_true H).elim
  | All => exact (Bool.false_ne_true H).elim

def sign_ext_redundant (n : Int) (x : nval) :=
  match x with
  | Nothing => true
  | I m => proj_sumbool (Int.eq_dec (Int.zero_ext n m) m)
  |  _  => false

theorem sign_ext_redundant_sound :
    ∀ v w x n,
    sign_ext_redundant n x = true →
    vagree v w (sign_ext n x) →
    0 < n →
    vagree (Val.sign_ext n v) w x := by
  intro v w x n H H0 H1
  cases x with
  | Nothing => trivial
  | I m =>
    have H' : Int.zero_ext n m = m := proj_sumbool_true _ _ H
    cases v <;> cases w <;> first | InvAgree | skip
    show iagree (Int.sign_ext n _) _ m
    rw [← H']
    intro i1 hi H3
    rw [Int.bits_sign_ext _ _ _ hi]
    by_cases h : i1 < n
    · rw [if_pos h]; apply H0 _ hi
      rw [Int.bits_or _ _ _ hi, H3, Bool.true_or]
    · rw [Int.bits_zero_ext _ _ _ hi.1, if_neg h] at H3; exact absurd H3 Bool.false_ne_true
  | L m => exact (Bool.false_ne_true H).elim
  | All => exact (Bool.false_ne_true H).elim

def andlimm_redundant (x : nval) (n : Int64.int) :=
  match x with
  | Nothing => true
  | L m => proj_sumbool (Int64.eq_dec (Int64.and m (Int64.not n)) Int64.zero)
  |  _  => false

theorem andlimm_redundant_sound :
    ∀ v w x n,
    andlimm_redundant x n = true →
    vagree v w (andlimm x n) →
    vagree (Val.andl v (Vlong n)) w x := by
  intro v w x n H H0
  cases x with
  | Nothing => trivial
  | I m => exact (Bool.false_ne_true H).elim
  | L m =>
    have H' : Int64.and m (Int64.not n) = Int64.zero := proj_sumbool_true _ _ H
    cases v <;> cases w <;> first | InvAgree | skip
    intro i1 hi H2
    have := eq_same_bits64 i1 _ _ H'
    rw [Int64.bits_and _ _ _ hi, int64_bits_not _ _ hi, H2, Int64.bits_zero] at this
    show Int64.testbit (Int64.and _ n) i1 = _
    cases N : Int64.testbit n i1
    · rw [N] at this; exact absurd this (by decide)
    · rw [Int64.bits_and _ _ _ hi, N, Bool.and_true]
      apply H0 _ hi
      rw [Int64.bits_and _ _ _ hi, H2, N]; rfl
  | All => exact (Bool.false_ne_true H).elim

def orlimm_redundant (x : nval) (n : Int64.int) :=
  match x with
  | Nothing => true
  | L m => proj_sumbool (Int64.eq_dec (Int64.and m n) Int64.zero)
  |  _  => false

theorem orlimm_redundant_sound :
    ∀ v w x n,
    orlimm_redundant x n = true →
    vagree v w (orlimm x n) →
    vagree (Val.orl v (Vlong n)) w x := by
  intro v w x n H H0
  cases x with
  | Nothing => trivial
  | I m => exact (Bool.false_ne_true H).elim
  | L m =>
    have H' : Int64.and m n = Int64.zero := proj_sumbool_true _ _ H
    cases v <;> cases w <;> first | InvAgree | skip
    rename_i i i0
    apply lagree_not'
    show lagree (Int64.not (Int64.or i n)) (Int64.not i0) m
    rw [Int64.not_or_and_not]
    exact andlimm_redundant_sound (Vlong (Int64.not i)) (Vlong (Int64.not i0)) (L m) (Int64.not n)
      (by show proj_sumbool (Int64.eq_dec (Int64.and m (Int64.not (Int64.not n))) Int64.zero) = true
          rw [Int64.not_involutive]; exact proj_sumbool_is_true _ _ H')
      (lagree_not _ _ _ H0)
  | All => exact (Bool.false_ne_true H).elim

def rolml_redundant (x : nval) (amount : Int.int) (mask : Int64.int) :=
  proj_sumbool (Int.eq_dec amount Int.zero) && andlimm_redundant x mask

theorem rolml_redundant_sound :
    ∀ v w x amount mask,
    rolml_redundant x amount mask = true →
    vagree v w (rolml x amount mask) →
    vagree (Val.rolml v amount mask) w x := by
  intro v w x amount mask H H0
  simp only [rolml_redundant, Bool.and_eq_true] at H
  obtain ⟨H1, H2⟩ := H
  have E : amount = Int.zero := proj_sumbool_true _ _ H1
  subst E
  rw [Val.rolml_zero]
  apply andlimm_redundant_sound _ _ _ _ H2
  have H : ∀ n, Int64.ror n Int64.zero = n := by
    intro n
    rw [Int64.ror_rol_neg _ _ ⟨two_p (64 - 6), by decide⟩, Int64.neg_zero, Int64.rol_zero]
  cases x <;> simp only [rolml, roll, andlimm] at H0 ⊢ <;> first | exact H0 | skip
  all_goals (rw [show Int64.repr (Int.unsigned Int.zero) = Int64.zero by decide, H] at H0; exact H0)

/-! # Neededness for register environments -/

namespace NVal

  abbrev t := nval
  def eq (x y : t) := (x = y)
  theorem eq_refl : ∀ x, eq x x := fun x => @rfl t x
  theorem eq_sym : ∀ x y, eq x y → eq y x := fun _ _ h => @Eq.symm t _ _ h
  theorem eq_trans : ∀ x y z, eq x y → eq y z → eq x z := fun _ _ _ h1 h2 => @Eq.trans t _ _ _ h1 h2
  def beq (x y : t) : Bool := proj_sumbool (eq_nval x y)
  theorem beq_correct : ∀ x y, beq x y = true → eq x y := by
    unfold beq; intro x y H; exact proj_sumbool_true _ _ H
  def ge := nge
  theorem ge_refl : ∀ x y, eq x y → ge x y := by
    unfold eq ge; intro x y H; subst y; exact nge_refl x
  theorem ge_trans : ∀ x y z, ge x y → ge y z → ge x z := by
    unfold ge; intro x y z H H0; exact nge_trans _ _ H _ H0
  def bot : t := Nothing
  theorem ge_bot : ∀ x, ge x bot := by
    intro x; exact nge_all
  def lub := nlub
  theorem ge_lub_left : ∀ x y, ge (lub x y) x := nge_lub_l
  theorem ge_lub_right : ∀ x y, ge (lub x y) y := nge_lub_r

  /-- Lean: `Module NVal <: SEMILATTICE` (CONVENTIONS §5). -/
  def instSEMILATTICE : SEMILATTICE where
    t := t
    eq := eq
    eq_refl := eq_refl
    eq_sym := eq_sym
    eq_trans := eq_trans
    beq := beq
    beq_correct := beq_correct
    ge := ge
    ge_refl := ge_refl
    ge_trans := ge_trans
    bot := bot
    ge_bot := ge_bot
    lub := lub
    ge_lub_left := ge_lub_left
    ge_lub_right := ge_lub_right

end NVal

-- Rocq: Module NE := LPMap1(NVal).
-- Lean: the functor application is the namespace `NE` of the declarations of `LPMap1` at
-- `NVal.instSEMILATTICE` (CONVENTIONS §5, P13). Registers are `positive = Nat` and the port's RTL
-- keeps register `0` (no Rocq counterpart) as an ordinary register, while `LPMap1` treats the key
-- `0` as absent: `NE.get`/`NE.set` store register `r` at the key `r + 1` (ADAPTATIONS.md;
-- EXCEPTIONS.md `BODY:` rows), which keeps the executable behaviour of the port's former
-- environment (a separate slot for register `0`).
namespace NE

abbrev t := LPMap1.t NVal.instSEMILATTICE

def get (r : positive) (x : t) : nval := LPMap1.get NVal.instSEMILATTICE (r + 1) x

def set (r : positive) (v : nval) (x : t) : t := LPMap1.set NVal.instSEMILATTICE (r + 1) v x

theorem gsspec :
    ∀ p v x q, NVal.eq (get q (set p v x)) (if q = p then v else get q x) := by
  intro p v x q
  have H := LPMap1.gsspec NVal.instSEMILATTICE (p + 1) v x (q + 1) (Nat.succ_pos q)
  simp only [Nat.add_right_cancel_iff] at H
  exact H

abbrev eq := LPMap1.eq NVal.instSEMILATTICE
abbrev eq_refl := LPMap1.eq_refl NVal.instSEMILATTICE
abbrev eq_sym := LPMap1.eq_sym NVal.instSEMILATTICE
abbrev eq_trans := LPMap1.eq_trans NVal.instSEMILATTICE
abbrev beq := LPMap1.beq NVal.instSEMILATTICE
abbrev beq_correct := LPMap1.beq_correct NVal.instSEMILATTICE
abbrev ge := LPMap1.ge NVal.instSEMILATTICE
abbrev ge_refl := LPMap1.ge_refl NVal.instSEMILATTICE
abbrev ge_trans := LPMap1.ge_trans NVal.instSEMILATTICE
abbrev bot := LPMap1.bot NVal.instSEMILATTICE

theorem get_bot : ∀ p, get p bot = NVal.bot := by
  intro p; rfl

abbrev ge_bot := LPMap1.ge_bot NVal.instSEMILATTICE
abbrev lub := LPMap1.lub NVal.instSEMILATTICE
abbrev ge_lub_left := LPMap1.ge_lub_left NVal.instSEMILATTICE
abbrev ge_lub_right := LPMap1.ge_lub_right NVal.instSEMILATTICE

end NE

abbrev nenv := NE.t

def nreg (ne : nenv) (r : reg) := NE.get r ne

def eagree (e1 e2 : regset) (ne : nenv) : Prop :=
  ∀ r, vagree (e1 # r) (e2 # r) (NE.get r ne)

theorem nreg_agree :
    ∀ rs1 rs2 ne r, eagree rs1 rs2 ne → vagree (rs1 # r) (rs2 # r) (nreg ne r) := by
  intro rs1 rs2 ne r H; exact H r

-- Rocq: Global Hint Resolve nreg_agree: na.

theorem eagree_ge :
    ∀ e1 e2 ne ne',
    eagree e1 e2 ne → NE.ge ne ne' → eagree e1 e2 ne' := by
  intro e1 e2 ne ne' H H0 r
  exact nge_agree _ _ (NE.get r ne) _ (H0 (r + 1)) (H r)

theorem eagree_bot :
    ∀ e1 e2, eagree e1 e2 NE.bot := by
  intro e1 e2 r; rw [NE.get_bot]; exact True.intro

theorem eagree_same :
    ∀ e ne, eagree e e ne := by
  intro e ne r; exact vagree_same _ _

/-- Lean: `0 < r` (P3): the register maps of RTL (`PMap`) treat the key `0` as absent. -/
theorem eagree_update_1 :
    ∀ e1 e2 ne v1 v2 nv r, 0 < r →
    eagree e1 e2 ne → vagree v1 v2 nv → eagree (e1 # r <- v1) (e2 # r <- v2) (NE.set r nv ne) := by
  intro e1 e2 ne v1 v2 nv r hr H H0 r0
  have E := NE.gsspec r nv ne r0
  unfold NVal.eq at E
  rw [E]
  by_cases h : r0 = r
  · subst r0; rw [if_pos rfl, Regmap.gss _ hr, Regmap.gss _ hr]; exact H0
  · rw [if_neg h, Regmap.gso _ _ _ _ h, Regmap.gso _ _ _ _ h]; exact H r0

/-- Lean: `0 < r` (P3): the register maps of RTL (`PMap`) treat the key `0` as absent. -/
theorem eagree_update :
    ∀ e1 e2 ne v1 v2 r, 0 < r →
    vagree v1 v2 (nreg ne r) →
    eagree e1 e2 (NE.set r Nothing ne) →
    eagree (e1 # r <- v1) (e2 # r <- v2) ne := by
  intro e1 e2 ne v1 v2 r hr H H0 r0
  have H1 := H0 r0
  have E := NE.gsspec r Nothing ne r0
  unfold NVal.eq at E
  rw [E] at H1
  by_cases h : r0 = r
  · subst r0; rw [Regmap.gss _ hr, Regmap.gss _ hr]; exact H
  · rw [if_neg h] at H1; rw [Regmap.gso _ _ _ _ h, Regmap.gso _ _ _ _ h]; exact H1

theorem eagree_update_dead :
    ∀ e1 e2 ne v1 r,
    nreg ne r = Nothing →
    eagree e1 e2 ne → eagree (e1 # r <- v1) e2 ne := by
  intro e1 e2 ne v1 r H H0 r0
  by_cases h : r0 = r
  · subst r0; unfold nreg at H; rw [H]; exact True.intro
  · rw [Regmap.gso _ _ _ _ h]; exact H0 r0

/-! # Neededness for memory locations -/

inductive nmem : Type where
  | NMemDead
  | NMem (stk : ISet.t) (gl : PTree.t ISet.t)
export nmem (NMemDead NMem)

/-! Interpretation of `nmem`:
- `NMemDead`: all memory locations are unused (dead).  Acts as bottom.
- `NMem stk gl`: all memory locations are used, except:
  - the stack locations whose offset is in the interval `stk`
  - the global locations whose offset is in the corresponding entry of `gl`.
-/

section LOCATIONS

variable (ge : genv)
variable (sp : block)

set_option linter.unusedVariables false in
inductive nlive : nmem → block → Int → Prop where
  | nlive_intro : ∀ {stk gl b ofs}
      (STK : b = sp → ¬ISet.In ofs stk)
      (GL : ∀ id iv,
           Genv.find_symbol ge id = some b →
           PTree.get id gl = some iv →
           ¬ISet.In ofs iv),
      nlive (NMem stk gl) b ofs
export nlive (nlive_intro)

/-- All locations are live -/

def nmem_all := NMem ISet.empty (PTree.empty)

theorem nlive_all : ∀ b ofs, nlive ge sp nmem_all b ofs := by
  intro b ofs
  constructor
  · intro _; apply ISet.In_empty
  · intro id iv _ H0; rw [PTree.gempty] at H0; exact absurd H0 (by simp)

/-- Add a range of live locations to `nm`.  The range starts at
  the abstract pointer `p` and has length `sz`. -/

def nmem_add (nm : nmem) (p : aptr) (sz : Int) : nmem :=
  match nm with
  | NMemDead => nmem_all       -- very conservative, should never happen
  | NMem stk gl =>
      match p with
      | .Gl id ofs =>
          match gl ! id with
          | some iv => NMem stk (PTree.set id (ISet.remove (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + sz) iv) gl)
          | none => nm
      | .Glo id =>
          NMem stk (PTree.remove id gl)
      | .Stk ofs =>
          NMem (ISet.remove (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + sz) stk) gl
      | .Stack =>
          NMem ISet.empty gl
      | _ => nmem_all

-- Lean: `positive = Nat` (ADAPTATIONS A3): a key found in a `PTree` is not `0` (a copy of
-- `ptree_get_pos` of lean/support/MapsPositive, not imported by this file).
private theorem ptree_get_pos {A : Type} {i : positive} {m : PTree A} {v : A}
    (h : PTree.get i m = some v) : 1 ≤ i := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; cases m <;> simp [PTree.get] at h
  · exact h0

-- Lean: Rocq's proofs use the proof field `Genv.genv_vars_inj` of `Genv.t`; here the fact is
-- derived from `genv_match`.
private theorem genv_match_vars_inj {bc : block_classification}
    (H : genv_match bc ge)
    {id1 id2 : AST.ident} {b : block}
    (H1 : Genv.find_symbol ge id1 = some b) (H2 : Genv.find_symbol ge id2 = some b) : id1 = id2 := by
  have A := (H.1 id1 b).1 H1
  have B := (H.1 id2 b).1 H2
  rw [A] at B; cases B; rfl

theorem nlive_add :
    ∀ (bc : block_classification) b ofs p nm sz i,
    genv_match bc ge →
    bc sp = .BCstack →
    pmatch bc b ofs p →
    Ptrofs.unsigned ofs ≤ i ∧ i < Ptrofs.unsigned ofs + sz →
    nlive ge sp (nmem_add nm p sz) b i := by
  intro bc b ofs p nm sz i H H0 H1 H2
  unfold nmem_add
  cases nm with
  | NMemDead => exact nlive_all _ _ _ _
  | NMem stk gl =>
    cases H1
    · -- Gl id ofs
      rename_i id H1
      have H3 : Genv.find_symbol ge id = some b := (H.1 id b).2 H1
      cases NG : gl ! id with
      | some iv =>
        simp only [NG]
        constructor
        · intro E; subst E; rw [H0] at H1; cases H1
        · intro id0 iv0 H4 H5
          have E : id0 = id := genv_match_vars_inj ge H H4 H3
          subst id0
          rw [PTree.gss _ (ptree_get_pos NG)] at H5; cases H5
          rw [ISet.In_remove]
          intro ⟨A, _⟩; exact A H2
      | none =>
        simp only [NG]
        constructor
        · intro E; subst E; rw [H0] at H1; cases H1
        · intro id0 iv0 H4 H5
          have E : id0 = id := genv_match_vars_inj ge H H4 H3
          subst id0
          rw [NG] at H5; cases H5
    · -- Glo id
      rename_i id H1
      have H3 : Genv.find_symbol ge id = some b := (H.1 id b).2 H1
      dsimp only
      constructor
      · intro E; subst E; rw [H0] at H1; cases H1
      · intro id0 iv0 H4 H5
        have E : id0 = id := genv_match_vars_inj ge H H4 H3
        subst id0
        rw [PTree.grs] at H5; cases H5
    · exact nlive_all _ _ _ _
    · -- Stk ofs
      rename_i H1
      dsimp only
      constructor
      · intro _; rw [ISet.In_remove]; intro ⟨A, _⟩; exact A H2
      · intro id0 iv0 H4 _
        have := (H.1 id0 b).1 H4
        rw [H1] at this; cases this
    · -- Stack
      rename_i H1
      dsimp only
      constructor
      · intro _; apply ISet.In_empty
      · intro id0 iv0 H4 _
        have := (H.1 id0 b).1 H4
        rw [H1] at this; cases this
    · exact nlive_all _ _ _ _
    · exact nlive_all _ _ _ _

theorem incl_nmem_add :
    ∀ nm b i p sz,
    nlive ge sp nm b i → nlive ge sp (nmem_add nm p sz) b i := by
  intro nm b i p sz H
  cases H with
  | nlive_intro STK GL =>
    rename_i stk gl
    unfold nmem_add
    cases p
    case Gl id ofs =>
      cases NG : gl ! id with
      | some iv =>
        simp only [NG]
        constructor
        · exact STK
        · intro id0 iv0 H0 H1
          by_cases e : id0 = id
          · subst id0
            rw [PTree.gss _ (ptree_get_pos NG)] at H1; cases H1
            rw [ISet.In_remove]; intro ⟨_, Q⟩; exact GL _ _ H0 NG Q
          · rw [PTree.gso _ _ _ _ e] at H1; exact GL _ _ H0 H1
      | none => simp only [NG]; exact nlive_intro STK GL
    case Glo id =>
      dsimp only
      constructor
      · exact STK
      · intro id0 iv0 H0 H1
        rw [PTree.grspec] at H1
        by_cases e : id0 = id
        · rw [if_pos e] at H1; cases H1
        · rw [if_neg e] at H1; exact GL _ _ H0 H1
    case Stk ofs =>
      dsimp only
      constructor
      · intro E; rw [ISet.In_remove]; intro ⟨_, Q⟩; exact STK E Q
      · exact GL
    case Stack =>
      dsimp only
      constructor
      · intro _; apply ISet.In_empty
      · exact GL
    all_goals exact nlive_all _ _ _ _

/-- Remove a range of locations from `nm`, marking these locations as dead.
  The range starts at the abstract pointer `p` and has length `sz`. -/

def nmem_remove (nm : nmem) (p : aptr) (sz : Int) : nmem :=
  match nm with
  | NMemDead => NMemDead
  | NMem stk gl =>
    match p with
    | .Gl id ofs =>
        let iv' :=
        match gl ! id with
        | some iv => ISet.add (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + sz) iv
        | none    => ISet.interval (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + sz)
        NMem stk (PTree.set id iv' gl)
    | .Stk ofs =>
        NMem (ISet.add (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + sz) stk) gl
    | _ => nm

theorem nlive_remove :
    ∀ (bc : block_classification) b ofs p nm sz b' i,
    genv_match bc ge →
    bc sp = .BCstack →
    pmatch bc b ofs p →
    nlive ge sp nm b' i →
    b' ≠ b ∨ i < Ptrofs.unsigned ofs ∨ Ptrofs.unsigned ofs + sz ≤ i →
    nlive ge sp (nmem_remove nm p sz) b' i := by
  intro bc b ofs p nm sz b' i H H0 H1 H2 H3
  cases H2 with
  | nlive_intro STK GL =>
    rename_i stk gl
    unfold nmem_remove
    cases H1
    · -- Gl id ofs
      rename_i id H1
      have H4 : Genv.find_symbol ge id = some b := (H.1 id b).2 H1
      dsimp only
      constructor
      · exact STK
      · intro id0 iv H5 H6
        by_cases e : id0 = id
        · subst id0
          have hid : 1 ≤ id := ptree_get_pos (show ge.genv_symb.get id = some b' from H5)
          rw [PTree.gss _ hid] at H6
          cases H6
          rcases H3 with H3 | H3
          · rw [H4] at H5; cases H5; exact absurd rfl H3
          · cases NG : PTree.get id gl with
            | some iv0 =>
              dsimp only
              rw [ISet.In_add]; intro P
              rcases P with P | P
              · omega
              · exact GL _ _ H5 NG P
            | none =>
              dsimp only
              rw [ISet.In_interval]; omega
        · rw [PTree.gso _ _ _ _ e] at H6; exact GL _ _ H5 H6
    · exact nlive_intro STK GL
    · exact nlive_intro STK GL
    · -- Stk ofs
      rename_i H1
      dsimp only
      constructor
      · intro E
        rcases H3 with H3 | H3
        · exact absurd (bc.bc_stack _ _ (E ▸ H0) H1) H3
        · rw [ISet.In_add]; intro P
          rcases P with P | P
          · omega
          · exact STK E P
      · exact GL
    · exact nlive_intro STK GL
    · exact nlive_intro STK GL
    · exact nlive_intro STK GL

/-- Test (conservatively) whether some locations in the range delimited
  by `p` and `sz` can be live in `nm`. -/

def nmem_contains (nm : nmem) (p : aptr) (sz : Int) :=
  match nm with
  | NMemDead => false
  | NMem stk gl =>
      match p with
      | .Gl id ofs =>
          match gl ! id with
          | some iv => !(ISet.contains (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + sz) iv)
          | none => true
      | .Stk ofs =>
          !(ISet.contains (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + sz) stk)
      | _ => true  -- conservative answer

theorem nlive_contains :
    ∀ (bc : block_classification) b ofs p nm sz i,
    genv_match bc ge →
    bc sp = .BCstack →
    pmatch bc b ofs p →
    nmem_contains nm p sz = false →
    Ptrofs.unsigned ofs ≤ i ∧ i < Ptrofs.unsigned ofs + sz →
    ¬(nlive ge sp nm b i) := by
  intro bc b ofs p nm sz i H H0 H1 H2 H3 L
  cases L with
  | nlive_intro STK GL =>
    rename_i stk gl
    cases H1
    · -- Gl id ofs
      rename_i id H1
      have H4 : Genv.find_symbol ge id = some b := (H.1 id b).2 H1
      cases HG : gl ! id with
      | none => simp only [nmem_contains, HG] at H2; exact Bool.noConfusion H2
      | some iv =>
        simp only [nmem_contains, HG, Bool.not_eq_false'] at H2
        rw [ISet.contains_spec] at H2
        exact GL _ _ H4 HG (H2 _ H3)
    · simp only [nmem_contains] at H2; exact Bool.noConfusion H2
    · simp only [nmem_contains] at H2; exact Bool.noConfusion H2
    · -- Stk ofs
      rename_i H1
      simp only [nmem_contains, Bool.not_eq_false'] at H2
      rw [ISet.contains_spec] at H2
      exact STK (bc.bc_stack _ _ H1 H0) (H2 _ H3)
    · simp only [nmem_contains] at H2; exact Bool.noConfusion H2
    · simp only [nmem_contains] at H2; exact Bool.noConfusion H2
    · simp only [nmem_contains] at H2; exact Bool.noConfusion H2

/-- Kill all stack locations between 0 and `sz`, and mark everything else
  as live.  This reflects the effect of freeing the stack block at
  a `Ireturn` or `Itailcall` instruction. -/

def nmem_dead_stack (sz : Int) :=
  NMem (ISet.interval 0 sz) (PTree.empty)

theorem nlive_dead_stack :
    ∀ sz b' i, b' ≠ sp ∨ ¬(0 ≤ i ∧ i < sz) → nlive ge sp (nmem_dead_stack sz) b' i := by
  intro sz b' i H
  constructor
  · intro E; rw [ISet.In_interval]
    rcases H with H | H
    · exact absurd E H
    · exact H
  · intro id iv _ H1; rw [PTree.gempty] at H1; exact absurd H1 (by simp)

/-- Least upper bound -/

def nmem_lub (nm1 nm2 : nmem) : nmem :=
  match nm1, nm2 with
  | NMemDead, _ => nm2
  | _, NMemDead => nm1
  | NMem stk1 gl1, NMem stk2 gl2 =>
      NMem (ISet.inter stk1 stk2)
           (PTree.combine
                (fun o1 o2 =>
                  match o1, o2 with
                  | some iv1, some iv2 => some (ISet.inter iv1 iv2)
                  | _, _ => none)
                gl1 gl2)

theorem nlive_lub_l :
    ∀ nm1 nm2 b i, nlive ge sp nm1 b i → nlive ge sp (nmem_lub nm1 nm2) b i := by
  intro nm1 nm2 b i H
  cases H with
  | nlive_intro STK GL =>
    rename_i stk gl
    cases nm2 with
    | NMemDead => exact nlive_intro STK GL
    | NMem stk0 gl0 =>
      constructor
      · intro E; rw [ISet.In_inter]; intro ⟨P, _⟩; exact STK E P
      · intro id iv H0 H1
        rw [PTree.gcombine _ rfl] at H1
        cases NG1 : gl ! id <;> cases NG2 : gl0 ! id <;> simp only [NG1, NG2] at H1 <;>
          (try (cases H1; done))
        cases H1
        rw [ISet.In_inter]; intro ⟨P, _⟩; exact GL _ _ H0 NG1 P

theorem nlive_lub_r :
    ∀ nm1 nm2 b i, nlive ge sp nm2 b i → nlive ge sp (nmem_lub nm1 nm2) b i := by
  intro nm1 nm2 b i H
  cases H with
  | nlive_intro STK GL =>
    rename_i stk gl
    cases nm1 with
    | NMemDead => exact nlive_intro STK GL
    | NMem stk0 gl0 =>
      constructor
      · intro E; rw [ISet.In_inter]; intro ⟨_, Q⟩; exact STK E Q
      · intro id iv H0 H1
        rw [PTree.gcombine _ rfl] at H1
        cases NG1 : gl0 ! id <;> cases NG2 : gl ! id <;> simp only [NG1, NG2] at H1 <;>
          (try (cases H1; done))
        cases H1
        rw [ISet.In_inter]; intro ⟨_, Q⟩; exact GL _ _ H0 NG2 Q

/-- Boolean-valued equality test -/

def nmem_beq (nm1 nm2 : nmem) : Bool :=
  match nm1, nm2 with
  | NMemDead, NMemDead => true
  | NMem stk1 gl1, NMem stk2 gl2 => ISet.beq stk1 stk2 && PTree.beq ISet.beq gl1 gl2
  | _, _ => false

theorem nmem_beq_sound :
    ∀ nm1 nm2 b ofs,
    nmem_beq nm1 nm2 = true →
    (nlive ge sp nm1 b ofs ↔ nlive ge sp nm2 b ofs) := by
  intro nm1 nm2 b ofs H
  cases nm1 with
  | NMemDead =>
    cases nm2 with
    | NMemDead => exact Iff.rfl
    | NMem _ _ => exact (Bool.false_ne_true H).elim
  | NMem stk1 gl1 =>
    cases nm2 with
    | NMemDead => exact (Bool.false_ne_true H).elim
    | NMem stk2 gl2 =>
      simp only [nmem_beq, Bool.and_eq_true] at H
      obtain ⟨H0, H1⟩ := H
      rw [ISet.beq_spec] at H0
      rw [PTree.beq_correct] at H1
      constructor
      · intro L
        cases L with
        | nlive_intro STK GL =>
          constructor
          · intro E P; exact STK E ((H0 _).2 P)
          · intro id iv H2 H3 P
            have H4 := H1 id
            rw [H3] at H4
            cases NG : gl1 ! id with
            | none => rw [NG] at H4; exact H4
            | some iv1 =>
              rw [NG] at H4
              dsimp only at H4
              rw [ISet.beq_spec] at H4
              exact GL _ _ H2 NG ((H4 _).2 P)
      · intro L
        cases L with
        | nlive_intro STK GL =>
          constructor
          · intro E P; exact STK E ((H0 _).1 P)
          · intro id iv H2 H3 P
            have H4 := H1 id
            rw [H3] at H4
            cases NG : gl2 ! id with
            | none => rw [NG] at H4; exact H4
            | some iv2 =>
              rw [NG] at H4
              dsimp only at H4
              rw [ISet.beq_spec] at H4
              exact GL _ _ H2 NG ((H4 _).1 P)

end LOCATIONS



/-! # The lattice for dataflow analysis -/

namespace NA

  abbrev t := (nenv × nmem)

  def eq (x y : t) :=
    NE.eq x.1 y.1 ∧
    (∀ ge sp b ofs, nlive ge sp x.2 b ofs ↔ nlive ge sp y.2 b ofs)

  theorem eq_refl : ∀ x, eq x x := by
    unfold eq; intro x; constructor
    · exact NE.eq_refl _
    · intro _ _ _ _; exact Iff.rfl
  theorem eq_sym : ∀ x y, eq x y → eq y x := by
    unfold eq; intro x y ⟨A, B⟩
    constructor
    · exact NE.eq_sym _ _ A
    · intro ge sp b ofs; rw [B]
  theorem eq_trans : ∀ x y z, eq x y → eq y z → eq x z := by
    unfold eq; intro x y z ⟨A, B⟩ ⟨C, D⟩
    constructor
    · exact NE.eq_trans _ _ _ A C
    · intro ge sp b ofs; rw [B]; exact D _ _ _ _

  def beq (x y : t) : Bool :=
    NE.beq x.1 y.1 && nmem_beq x.2 y.2

  theorem beq_correct : ∀ x y, beq x y = true → eq x y := by
    unfold beq eq; intro x y H
    simp only [Bool.and_eq_true] at H
    constructor
    · exact NE.beq_correct _ _ H.1
    · intro ge sp b ofs; exact nmem_beq_sound _ _ _ _ _ _ H.2

  def ge (x y : t) : Prop :=
    NE.ge x.1 y.1 ∧
    (∀ ge sp b ofs, nlive ge sp y.2 b ofs → nlive ge sp x.2 b ofs)

  theorem ge_refl : ∀ x y, eq x y → ge x y := by
    unfold eq ge; intro x y ⟨A, B⟩
    constructor
    · exact NE.ge_refl _ _ A
    · intro ge sp b ofs H; exact (B _ _ _ _).2 H
  theorem ge_trans : ∀ x y z, ge x y → ge y z → ge x z := by
    unfold ge; intro x y z ⟨A, B⟩ ⟨C, D⟩
    constructor
    · exact NE.ge_trans _ _ _ A C
    · intro ge sp b ofs H; exact B _ _ _ _ (D _ _ _ _ H)

  def bot : t := (NE.bot, NMemDead)

  theorem ge_bot : ∀ x, ge x bot := by
    unfold ge bot; intro x
    constructor
    · exact NE.ge_bot _
    · intro ge sp b ofs H; cases H

  def lub (x y : t) : t :=
    (NE.lub x.1 y.1, nmem_lub x.2 y.2)

  theorem ge_lub_left : ∀ x y, ge (lub x y) x := by
    unfold ge lub; intro x y
    constructor
    · exact NE.ge_lub_left _ _
    · intro ge sp b ofs H; exact nlive_lub_l _ _ _ _ _ _ H
  theorem ge_lub_right : ∀ x y, ge (lub x y) y := by
    unfold ge lub; intro x y
    constructor
    · exact NE.ge_lub_right _ _
    · intro ge sp b ofs H; exact nlive_lub_r _ _ _ _ _ _ H

  /-- Lean: `Module NA <: SEMILATTICE` (CONVENTIONS §5). -/
  def instSEMILATTICE : SEMILATTICE where
    t := t
    eq := eq
    eq_refl := eq_refl
    eq_sym := eq_sym
    eq_trans := eq_trans
    beq := beq
    beq_correct := beq_correct
    ge := ge
    ge_refl := ge_refl
    ge_trans := ge_trans
    bot := bot
    ge_bot := ge_bot
    lub := lub
    ge_lub_left := ge_lub_left
    ge_lub_right := ge_lub_right

end NA

end CompCert.NeedDomain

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
import CompCert.lib.Zbits
import CompCert.x86_64.Archi
import CompCert.lean.support.MirrorSpecialize

-- Lean port of CompCert 3.17 lib/Integers.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Integers

/-! Formalizations of machine integers modulo $2^N$ #2<sup>N</sup>#. -/

-- Rocq: From Coq Require Import Eqdep_dec Zquot Zwf.

-- Rocq: Require Import Coqlib Zbits.  Require Archi.
open CompCert.Coqlib CompCert.Zbits

/-! Backwards compatibility for Hint Rewrite locality attributes. -/

-- Rocq: Set Warnings "-unsupported-attributes".

/-! # Comparisons -/

end CompCert.Integers

namespace CompCert

-- Lean: the inductive keeps its former port name `CompCert.Comparison` (dot notation `c.swap`
-- and the qualified constructors `Comparison.Ceq` are used across the port); `comparison` below
-- is the Rocq name (ADAPTATIONS.md, "Integers").
inductive Comparison where
  | Ceq : Comparison               -- same
  | Cne : Comparison               -- different
  | Clt : Comparison               -- less than
  | Cle : Comparison               -- less than or equal
  | Cgt : Comparison               -- greater than
  | Cge : Comparison               -- greater than or equal
  deriving Repr, DecidableEq, Inhabited

end CompCert

namespace CompCert.Integers

abbrev comparison := Comparison
export Comparison (Ceq Cne Clt Cle Cgt Cge)

def negate_comparison (c : comparison) : comparison :=
  match c with
  | Ceq => Cne
  | Cne => Ceq
  | Clt => Cge
  | Cle => Cgt
  | Cgt => Cle
  | Cge => Clt

def swap_comparison (c : comparison) : comparison :=
  match c with
  | Ceq => Ceq
  | Cne => Cne
  | Clt => Cgt
  | Cle => Cge
  | Cgt => Clt
  | Cge => Cle

/-! # Parameterization by the word size, in bits. -/

-- Lean: the module type is a class over the word size: Rocq's `Parameter wordsize` is the class
-- index (the width of `BitVec`), its `Axiom` is the field (ADAPTATIONS.md, "Integers").
class WORDSIZE (wordsize : Nat) : Prop where
  wordsize_not_zero : wordsize ≠ 0

/- To avoid useless definitions of inductors in extracted code. -/

-- Rocq: Local Unset Elimination Schemes.

-- Rocq: Local Unset Case Analysis Schemes.

end CompCert.Integers

-- Lean: the functor `Make(WS: WORDSIZE)` is the namespace `CompCert.Wrd`, generic over the width
-- `w` (= `WS.wordsize`); the definitions take `w` explicitly where Rocq's have no argument of
-- type `int` (`modulus w`, `repr w x`), and the lemmas take the instance `[WORDSIZE w]`. The
-- modules `Int`, `Byte`, `Int64`, `Ptrofs` below specialise it (ADAPTATIONS.md, "Integers").
namespace CompCert

/-- Lean: the representation of the machine integers of width `w`, Rocq's `Make(WS).int`:
Lean's `BitVec w` (maintainer decision). -/
abbrev Wrd (w : Nat) := BitVec w

-- Lean: the port's names for the types `Byte.int`, `Int.int`, `Int64.int` and `Ptrofs.int`,
-- used throughout the port (`Byte` and `Ptrofs` are also the namespaces of Rocq's modules).
abbrev Byte := Wrd 8
abbrev I32 := Wrd 32
abbrev I64 := Wrd 64
abbrev Ptrofs := Wrd 64

end CompCert

namespace CompCert.Wrd

open Integers Coqlib Zbits

variable {w : Nat}
-- Lean: the functor's parameter `WS`; the definitions do not use it, every theorem takes it (as
-- in Rocq, where `WS.wordsize_not_zero` is in scope of the whole functor).
variable [WORDSIZE w]
set_option linter.unusedSectionVars false

def wordsize (w : Nat) : Nat := w

-- Rocq: `Z.of_nat wordsize`.
@[inline] def zwordsize (w : Nat) : Int := (w : Int)

-- Rocq: `two_power_nat wordsize`.
@[inline] def modulus (w : Nat) : Int := two_power_nat w

@[inline] def half_modulus (w : Nat) : Int := zdiv (modulus w) 2

@[inline] def max_unsigned (w : Nat) : Int := modulus w - 1

@[inline] def max_signed (w : Nat) : Int := half_modulus w - 1

@[inline] def min_signed (w : Nat) : Int := - half_modulus w

theorem wordsize_pos : zwordsize w > 0 := by
  have := WORDSIZE.wordsize_not_zero (wordsize := w); simp [zwordsize]; omega

theorem modulus_power : modulus w = two_p (zwordsize w) := by
  unfold two_p; rw [if_neg (by simp [zwordsize])]; simp [modulus, zwordsize, two_power_nat]

theorem modulus_gt_one : modulus w > 1 := by
  have := WORDSIZE.wordsize_not_zero (wordsize := w)
  have h : 2 ≤ 2 ^ w := by
    obtain ⟨k, hk⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    rw [hk, Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  simp only [modulus, two_power_nat]; exact_mod_cast h

theorem modulus_pos : modulus w > 0 := by
  have := modulus_gt_one (w := w); omega

-- Rocq: Global Hint Resolve modulus_pos: ints.

/-! # Representation of machine integers -/

/-- A machine integer (type `int`) is represented as a Coq arbitrary-precision
  integer (type `Z`) plus a proof that it is in the range 0 (included) to
  `modulus` (excluded). -/

-- Lean: the record is Lean's `BitVec w` (maintainer decision: machine integers stay `BitVec`);
-- `mkint`, `intval` and `intrange` are its constructor and fields (ADAPTATIONS.md, "Integers").
abbrev int (w : Nat) : Type := Wrd w

set_option linter.unusedVariables false in
def mkint (intval : Int) (intrange : -1 < intval ∧ intval < modulus w) : int w :=
  BitVec.ofNat w intval.toNat

def intval (n : int w) : Int := (n.toNat : Int)

theorem intrange (n : int w) : -1 < intval n ∧ intval n < modulus w := by
  have h := n.isLt
  simp only [intval, modulus, two_power_nat]
  constructor
  · omega
  · exact_mod_cast h

/-- Fast normalization modulo `2^wordsize` -/

-- Lean: `Zpos p` is `Int.ofNat p` with `p ≥ 1`, `Zneg p` is `Int.negSucc (p - 1)`.
def Z_mod_modulus (w : Nat) (x : Int) : Int :=
  match x with
  | .ofNat 0 => 0
  | .ofNat p => P_mod_two_p p w
  | .negSucc q =>
      let r := P_mod_two_p (q + 1) w
      if r = 0 then 0 else modulus w - r

theorem Z_mod_modulus_range :
    ∀ x, 0 ≤ Z_mod_modulus w x ∧ Z_mod_modulus w x < modulus w :=
  fun x => Z_mod_two_p_range w x

theorem Z_mod_modulus_range' :
    ∀ x, -1 < Z_mod_modulus w x ∧ Z_mod_modulus w x < modulus w := by
  intro x; have := Z_mod_modulus_range (w := w) x; omega

theorem Z_mod_modulus_eq :
    ∀ x, Z_mod_modulus w x = zmod x (modulus w) :=
  fun x => Z_mod_two_p_eq w x

/-- The `unsigned` and `signed` functions return the Coq integer corresponding
  to the given machine integer, interpreted as unsigned or signed
  respectively. -/

-- Rocq: `intval n`.
@[inline] def unsigned (x : Wrd w) : Int := (x.toNat : Int)

-- Rocq: `let x := unsigned n in if zlt x half_modulus then x else x - modulus`; Lean: the
-- two's complement value of the bit vector, the same function for a nonzero width
-- (`signed_rocq_body`, under `[WORDSIZE w]`; at width 0 Rocq's formula gives `-1`, `BitVec.toInt`
-- gives `0`) (ADAPTATIONS.md, "Integers").
@[inline] def signed (x : Wrd w) : Int := x.toInt

/-- Conversely, `repr` takes a Coq integer and returns the corresponding
  machine integer.  The argument is treated modulo `modulus`. -/

-- Rocq: `mkint (Z_mod_modulus x) (Z_mod_modulus_range' x)`.
@[inline] def repr (w : Nat) (z : Int) : Wrd w := BitVec.ofInt w z

@[inline] def zero : Wrd w := 0

@[inline] def one : Wrd w := 1

-- Rocq: `repr (-1)`.
@[inline] def mone : Wrd w := BitVec.allOnes w

@[inline] def iwordsize (w : Nat) : Wrd w := repr w (zwordsize w)

theorem mkint_eq :
    ∀ (x y : Int) (Px : -1 < x ∧ x < modulus w) (Py : -1 < y ∧ y < modulus w),
    x = y → mkint x Px = mkint y Py := by
  intro x y Px Py h; subst h; rfl

-- Lean: `{x = y} + {x <> y}` is `Decidable (x = y)` (ADAPTATIONS.md).
abbrev eq_dec (x y : int w) : Decidable (x = y) := inferInstanceAs (Decidable (x = y))

/-! # Arithmetic and logical operations over machine integers -/

-- Lean: the operations keep the port's executable definitions, native `BitVec` operations where
-- they compute the same function as Rocq's `repr (...)` (ADAPTATIONS.md, "Integers"); Rocq's
-- defining equations are theorems (`add_unsigned`, ...).
-- Rocq: `if zeq (unsigned x) (unsigned y) then true else false`.
@[inline] def eq (x y : Wrd w) : Bool := x == y

@[inline] def lt (x y : Wrd w) : Bool := signed x < signed y

@[inline] def ltu (x y : Wrd w) : Bool := unsigned x < unsigned y

-- Rocq: `repr (- unsigned x)`.
@[inline] def neg (x : Wrd w) : Wrd w := -x

-- Rocq: `repr (unsigned x + unsigned y)`.
@[inline] def add (x y : Wrd w) : Wrd w := x + y

-- Rocq: `repr (unsigned x - unsigned y)`.
@[inline] def sub (x y : Wrd w) : Wrd w := x - y

-- Rocq: `repr (unsigned x * unsigned y)`.
@[inline] def mul (x y : Wrd w) : Wrd w := x * y

@[inline] def divs (x y : Wrd w) : Wrd w := repr w (zquot (signed x) (signed y))

@[inline] def mods (x y : Wrd w) : Wrd w := repr w (zrem (signed x) (signed y))

@[inline] def divu (x y : Wrd w) : Wrd w := repr w (zdiv (unsigned x) (unsigned y))

-- Rocq: `repr ((unsigned x) mod (unsigned y))` (and `x mod 0 = x`).
@[inline] def modu (x y : Wrd w) : Wrd w :=
  if unsigned y == 0 then x else repr w (zmod (unsigned x) (unsigned y))

/-- Bitwise boolean operations. -/

-- Rocq: `repr (Z.land (unsigned x) (unsigned y))`.
@[inline] def and (x y : Wrd w) : Wrd w := x &&& y

-- Rocq: `repr (Z.lor (unsigned x) (unsigned y))`.
@[inline] def or (x y : Wrd w) : Wrd w := x ||| y

-- Rocq: `repr (Z.lxor (unsigned x) (unsigned y))`.
@[inline] def xor (x y : Wrd w) : Wrd w := x ^^^ y

@[inline] def not (x : Wrd w) : Wrd w := xor x mone

/-- Shifts and rotates. -/

-- Rocq: `repr (Z.shiftl (unsigned x) (unsigned y))`; Lean: the amount is tested against `w`
-- first, so that no huge integer is built.
@[inline] def shl (x y : Wrd w) : Wrd w :=
  let n := y.toNat
  if n ≥ w then zero else x <<< n

-- Rocq: `repr (Z.shiftr (unsigned x) (unsigned y))`.
@[inline] def shru (x y : Wrd w) : Wrd w :=
  let n := y.toNat
  if n ≥ w then zero else x >>> n

-- Rocq: `repr (Z.shiftr (signed x) (unsigned y))`.
@[inline] def shr (x y : Wrd w) : Wrd w :=
  let n := y.toNat
  if n ≥ w then (if signed x < 0 then mone else zero)
  else BitVec.sshiftRight x n

-- Rocq: `let n := (unsigned y) mod zwordsize in
--   repr (Z.lor (Z.shiftl (unsigned x) n) (Z.shiftr (unsigned x) (zwordsize - n)))`.
def rol (x y : Wrd w) : Wrd w :=
  if w == 0 then x else
  let n := y.toNat % w
  if n == 0 then x else (x <<< n) ||| (x >>> (w - n))

-- Rocq: `let n := (unsigned y) mod zwordsize in
--   repr (Z.lor (Z.shiftr (unsigned x) n) (Z.shiftl (unsigned x) (zwordsize - n)))`.
def ror (x y : Wrd w) : Wrd w :=
  if w == 0 then x else
  let n := y.toNat % w
  if n == 0 then x else (x >>> n) ||| (x <<< (w - n))

@[inline] def rolm (x a m : Wrd w) : Wrd w := and (rol x a) m

/-- Viewed as signed divisions by powers of two, `shrx` rounds towards
  zero, while `shr` rounds towards minus infinity. -/

@[inline] def shrx (x y : Wrd w) : Wrd w :=
  divs x (shl one y)

/-- High half of full multiply. -/

@[inline] def mulhu (x y : Wrd w) : Wrd w := repr w (zdiv (unsigned x * unsigned y) (modulus w))

@[inline] def mulhs (x y : Wrd w) : Wrd w := repr w (zdiv (signed x * signed y) (modulus w))

/-- Condition flags -/

def negative (x : int w) : int w :=
  if lt x zero then one else zero

def add_carry (x y cin : int w) : int w :=
  if unsigned x + unsigned y + unsigned cin < modulus w then zero else one

def add_overflow (x y cin : int w) : int w :=
  let s := signed x + signed y + signed cin
  if decide (min_signed w ≤ s) && decide (s ≤ max_signed w) then zero else one

def sub_borrow (x y bin : int w) : int w :=
  if unsigned x - unsigned y - unsigned bin < 0 then one else zero

def sub_overflow (x y bin : int w) : int w :=
  let s := signed x - signed y - signed bin
  if decide (min_signed w ≤ s) && decide (s ≤ max_signed w) then zero else one

/-- `shr_carry x y` is 1 if `x` is negative and at least one 1 bit is shifted away. -/

def shr_carry (x y : int w) : int w :=
  if lt x zero && !(eq (and x (sub (shl one y) one)) zero)
  then one else zero

/-- Zero and sign extensions -/

-- Rocq: `repr (Zzero_ext n (unsigned x))`; Lean: the port's executable form (`unsigned x` modulo
-- `2^n`), equal by `Zzero_ext_mod` (ADAPTATIONS.md, "Integers").
def zero_ext (n : Int) (x : Wrd w) : Wrd w :=
  if n ≤ 0 then zero
  else repr w (zmod (unsigned x) (two_power_nat n.toNat))

-- Rocq: `repr (Zsign_ext n (unsigned x))`; Lean: the port's executable form (the low `n` bits,
-- read as a signed `n`-bit number).
def sign_ext (n : Int) (x : Wrd w) : Wrd w :=
  if n ≤ 0 then zero
  else
    let k := n.toNat
    let m := two_power_nat k
    let v := zmod (unsigned x) m
    repr w (if v ≥ zdiv m 2 then v - m else v)

/-- Decomposition of a number as a sum of powers of two. -/

def one_bits (x : int w) : List (int w) :=
  List.map (repr w) (Z_one_bits w (unsigned x) 0)

/-- Recognition of powers of two. -/

-- Rocq: `match Z_is_power2 (unsigned x) with Some i => Some (repr i) | None => None end`;
-- Lean: the port's executable form (a nonzero `n` with `n &&& (n - 1) = 0`).
def is_power2 (x : Wrd w) : Option (Wrd w) :=
  let n := x.toNat
  if n != 0 && n &&& (n - 1) == 0 then some (repr w (n.log2 : Int)) else none

/-- Comparisons. -/

def cmp (c : comparison) (x y : Wrd w) : Bool :=
  match c with
  | Ceq => eq x y
  | Cne => !(eq x y)
  | Clt => lt x y
  | Cle => !(lt y x)
  | Cgt => lt y x
  | Cge => !(lt x y)

def cmpu (c : comparison) (x y : Wrd w) : Bool :=
  match c with
  | Ceq => eq x y
  | Cne => !(eq x y)
  | Clt => ltu x y
  | Cle => !(ltu y x)
  | Cgt => ltu y x
  | Cge => !(ltu x y)

def is_false (x : int w) : Prop := x = zero

def is_true (x : int w) : Prop := x ≠ zero

def notbool (x : int w) : int w := if eq x zero then one else zero

/-- x86-style extended division and modulus -/

-- Lean: `Z.div_eucl a b` is `(zdiv a b, zmod a b)` (`b > 0` here).
def divmodu2 (nhi nlo : int w) (d : int w) : Option (int w × int w) :=
  if d = zero then none else
   (let (q, r) := (zdiv (unsigned nhi * modulus w + unsigned nlo) (unsigned d),
                   zmod (unsigned nhi * modulus w + unsigned nlo) (unsigned d))
    if q ≤ max_unsigned w then some (repr w q, repr w r) else none)

-- Lean: `Z.quotrem a b` is `(zquot a b, zrem a b)`.
def divmods2 (nhi nlo : int w) (d : int w) : Option (int w × int w) :=
  if d = zero then none else
   (let (q, r) := (zquot (signed nhi * modulus w + unsigned nlo) (signed d),
                   zrem (signed nhi * modulus w + unsigned nlo) (signed d))
    if decide (min_signed w ≤ q) && decide (q ≤ max_signed w) then some (repr w q, repr w r)
    else none)

/-! # Properties of integers and integer arithmetic -/

/-! ## Properties of `modulus`, `max_unsigned`, etc. -/

-- Lean: `modulus` and `half_modulus` as natural powers of two.
private theorem modulus_eq_pow : modulus w = ((2 ^ w : Nat) : Int) := by
  simp [modulus, two_power_nat]

private theorem half_modulus_eq_pow : half_modulus w = ((2 ^ (w - 1) : Nat) : Int) := by
  have := WORDSIZE.wordsize_not_zero (wordsize := w)
  obtain ⟨k, hk⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  simp only [half_modulus, zdiv]
  rw [modulus_eq_pow, Int.fdiv_eq_ediv_of_nonneg _ (by decide), hk, Nat.add_sub_cancel,
    Nat.pow_succ, Int.natCast_mul]
  exact Int.mul_ediv_cancel _ (by decide)

theorem half_modulus_power : half_modulus w = two_p (zwordsize w - 1) := by
  have := wordsize_pos (w := w)
  rw [half_modulus_eq_pow, show zwordsize w - 1 = ((w - 1 : Nat) : Int) by simp [zwordsize] at this ⊢; omega]
  unfold two_p; rw [if_neg (by omega)]; simp

theorem half_modulus_modulus : modulus w = 2 * half_modulus w := by
  have := WORDSIZE.wordsize_not_zero (wordsize := w)
  rw [modulus_eq_pow, half_modulus_eq_pow]
  obtain ⟨k, hk⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, Nat.pow_succ]; simp; omega

/-- Relative positions, from greatest to smallest:
<<
      max_unsigned
      max_signed
      2*wordsize-1
      wordsize
      0
      min_signed
>> -/

theorem half_modulus_pos : half_modulus w > 0 := by
  rw [half_modulus_eq_pow]; have := Nat.two_pow_pos (w - 1); omega

theorem min_signed_neg : min_signed w < 0 := by
  have := half_modulus_pos (w := w); simp [min_signed]; omega

theorem max_signed_pos : max_signed w ≥ 0 := by
  have := half_modulus_pos (w := w); simp [max_signed]; omega

theorem wordsize_max_unsigned : zwordsize w ≤ max_unsigned w := by
  simp only [zwordsize, max_unsigned, modulus_eq_pow]
  have : w < 2 ^ w := Nat.lt_two_pow_self
  omega

theorem two_wordsize_max_unsigned : 2 * zwordsize w - 1 ≤ max_unsigned w := by
  have hw := WORDSIZE.wordsize_not_zero (wordsize := w)
  simp only [zwordsize, max_unsigned, modulus_eq_pow]
  have : 2 * w ≤ 2 ^ w := by
    induction w with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; decide
      · have := ih hk; rw [Nat.pow_succ]; omega
  omega

theorem max_signed_unsigned : max_signed w < max_unsigned w := by
  have := half_modulus_modulus (w := w); have := half_modulus_pos (w := w)
  simp only [max_signed, max_unsigned]; omega

theorem unsigned_repr_eq :
    ∀ x, unsigned (repr w x) = zmod x (modulus w) := by
  intro x
  have hp := modulus_pos (w := w)
  simp only [unsigned, repr, BitVec.toNat_ofInt, zmod]
  rw [Int.fmod_eq_emod_of_nonneg _ (by omega), modulus_eq_pow,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by rw [← modulus_eq_pow]; omega))]

-- Lean: Rocq's definition of `signed` (the port computes it with `BitVec.toInt`).
private theorem signed_def (x : int w) :
    signed x = if unsigned x < half_modulus w then unsigned x else unsigned x - modulus w := by
  have hm := half_modulus_modulus (w := w)
  rw [modulus_eq_pow] at hm
  simp only [signed, unsigned, BitVec.toInt_eq_toNat_cond, modulus_eq_pow]
  by_cases h : 2 * x.toNat < 2 ^ w
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem signed_repr_eq :
    ∀ x, signed (repr w x) =
      if zmod x (modulus w) < half_modulus w then zmod x (modulus w)
      else zmod x (modulus w) - modulus w := by
  intro x; rw [signed_def, unsigned_repr_eq]

/-! ## Modulo arithmetic -/

/-- `eqm` is equality modulo $2^{wordsize}$ #2<sup>wordsize</sup>#. -/

def eqm (w : Nat) : Int → Int → Prop := eqmod (modulus w)

theorem eqm_refl : ∀ x, eqm w x x := eqmod_refl _

-- Rocq: Global Hint Resolve eqm_refl: ints.

theorem eqm_refl2 :
    ∀ x y, x = y → eqm w x y := eqmod_refl2 _

-- Rocq: Global Hint Resolve eqm_refl2: ints.

theorem eqm_sym : ∀ x y, eqm w x y → eqm w y x := eqmod_sym _

-- Rocq: Global Hint Resolve eqm_sym: ints.

theorem eqm_trans : ∀ x y z, eqm w x y → eqm w y z → eqm w x z := eqmod_trans _

-- Rocq: Global Hint Resolve eqm_trans: ints.

theorem eqm_small_eq :
    ∀ x y, eqm w x y → 0 ≤ x ∧ x < modulus w → 0 ≤ y ∧ y < modulus w → x = y :=
  eqmod_small_eq _

-- Rocq: Global Hint Resolve eqm_small_eq: ints.

theorem eqm_add :
    ∀ a b c d, eqm w a b → eqm w c d → eqm w (a + c) (b + d) := eqmod_add _

-- Rocq: Global Hint Resolve eqm_add: ints.

theorem eqm_neg :
    ∀ x y, eqm w x y → eqm w (-x) (-y) := eqmod_neg _

-- Rocq: Global Hint Resolve eqm_neg: ints.

theorem eqm_sub :
    ∀ a b c d, eqm w a b → eqm w c d → eqm w (a - c) (b - d) := eqmod_sub _

-- Rocq: Global Hint Resolve eqm_sub: ints.

theorem eqm_mult :
    ∀ a b c d, eqm w a c → eqm w b d → eqm w (a * b) (c * d) := eqmod_mult _

-- Rocq: Global Hint Resolve eqm_mult: ints.

theorem eqm_same_bits :
    ∀ x y,
    (∀ i, 0 ≤ i ∧ i < zwordsize w → Z.testbit x i = Z.testbit y i) →
    eqm w x y := eqmod_same_bits w

theorem same_bits_eqm :
    ∀ x y i,
    eqm w x y →
    0 ≤ i ∧ i < zwordsize w →
    Z.testbit x i = Z.testbit y i := same_bits_eqmod w

/-! ## Properties of the coercions between `Z` and `int` -/

theorem eqm_samerepr : ∀ x y, eqm w x y → repr w x = repr w y := by
  intro x y ⟨k, hk⟩
  apply BitVec.eq_of_toNat_eq
  simp only [repr, BitVec.toNat_ofInt]
  rw [hk, ← modulus_eq_pow, Int.add_comm, Int.add_mul_emod_self_right]

theorem eqm_unsigned_repr :
    ∀ z, eqm w z (unsigned (repr w z)) := by
  intro z; rw [unsigned_repr_eq]; exact eqmod_mod _ (modulus_pos (w := w)) z

-- Rocq: Global Hint Resolve eqm_unsigned_repr: ints.

theorem eqm_unsigned_repr_l :
    ∀ a b, eqm w a b → eqm w (unsigned (repr w a)) b := by
  intro a b h; exact eqm_trans _ _ _ (eqm_sym _ _ (eqm_unsigned_repr a)) h

-- Rocq: Global Hint Resolve eqm_unsigned_repr_l: ints.

theorem eqm_unsigned_repr_r :
    ∀ a b, eqm w a b → eqm w a (unsigned (repr w b)) := by
  intro a b h; exact eqm_trans _ _ _ h (eqm_unsigned_repr b)

-- Rocq: Global Hint Resolve eqm_unsigned_repr_r: ints.

theorem eqm_signed_unsigned :
    ∀ x : int w, eqm w (signed x) (unsigned x) := by
  intro x; rw [signed_def]; split
  · exact eqm_refl _
  · exact ⟨-1, by omega⟩

theorem unsigned_range :
    ∀ i : int w, 0 ≤ unsigned i ∧ unsigned i < modulus w := by
  intro i; simp only [unsigned, modulus_eq_pow]; have := i.isLt; omega

-- Rocq: Global Hint Resolve unsigned_range: ints.

theorem unsigned_range_2 :
    ∀ i : int w, 0 ≤ unsigned i ∧ unsigned i ≤ max_unsigned w := by
  intro i; have := unsigned_range i; simp only [max_unsigned]; omega

-- Rocq: Global Hint Resolve unsigned_range_2: ints.

theorem signed_range :
    ∀ i : int w, min_signed w ≤ signed i ∧ signed i ≤ max_signed w := by
  intro i
  have := unsigned_range i; have := half_modulus_modulus (w := w)
  rw [signed_def]; simp only [min_signed, max_signed]; split <;> omega

theorem repr_unsigned :
    ∀ i : int w, repr w (unsigned i) = i := by
  intro i; apply BitVec.eq_of_toNat_eq
  simp only [repr, unsigned, BitVec.toNat_ofInt]
  rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt i.isLt]

-- Rocq: Global Hint Resolve repr_unsigned: ints.

theorem repr_signed :
    ∀ i : int w, repr w (signed i) = i := by
  intro i; exact BitVec.ofInt_toInt

-- Rocq: Global Hint Resolve repr_signed: ints.

-- Rocq: Opaque repr.

theorem eqm_repr_eq : ∀ x (y : int w), eqm w x (unsigned y) → repr w x = y := by
  intro x y h; rw [eqm_samerepr _ _ h, repr_unsigned]

theorem unsigned_repr :
    ∀ z, 0 ≤ z ∧ z ≤ max_unsigned w → unsigned (repr w z) = z := by
  intro z ⟨h1, h2⟩
  rw [unsigned_repr_eq, zmod, Int.fmod_eq_emod_of_nonneg _ (by have := modulus_pos (w := w); omega)]
  exact Int.emod_eq_of_lt h1 (by simp only [max_unsigned] at h2; omega)

-- Rocq: Global Hint Resolve unsigned_repr: ints.

theorem signed_repr :
    ∀ z, min_signed w ≤ z ∧ z ≤ max_signed w → signed (repr w z) = z := by
  intro z ⟨h1, h2⟩
  have hm := half_modulus_modulus (w := w)
  simp only [min_signed, max_signed] at h1 h2
  rw [signed_repr_eq, zmod, Int.fmod_eq_emod_of_nonneg _ (by omega)]
  by_cases hz : 0 ≤ z
  · rw [Int.emod_eq_of_lt hz (by omega), if_pos (by omega)]
  · have hp := modulus_pos (w := w)
    have : z % modulus w = z + modulus w :=
      ((Int.ediv_emod_unique (q := -1) (r := z + modulus w) (by omega)).mpr
        ⟨by rw [Int.mul_neg, Int.mul_one]; omega, by omega, by omega⟩).2
    rw [this, if_neg (by omega)]; omega

theorem signed_eq_unsigned :
    ∀ x : int w, unsigned x ≤ max_signed w → signed x = unsigned x := by
  intro x h; rw [signed_def, if_pos (by simp only [max_signed] at h; omega)]

theorem signed_positive :
    ∀ x : int w, signed x ≥ 0 ↔ unsigned x ≤ max_signed w := by
  intro x
  have := unsigned_range x; have := half_modulus_modulus (w := w)
  rw [signed_def]; simp only [max_signed]; split <;> omega

/-! ## Properties of zero, one, minus one -/

theorem unsigned_zero : unsigned (zero : int w) = 0 := by simp [unsigned, zero]

theorem unsigned_one : unsigned (one : int w) = 1 := by
  have := modulus_gt_one (w := w)
  rw [modulus_eq_pow] at this
  simp only [unsigned, one]
  rw [show (1 : BitVec w).toNat = 1 % 2 ^ w from rfl, Nat.mod_eq_of_lt (by omega)]; rfl

theorem unsigned_mone : unsigned (mone : int w) = modulus w - 1 := by
  simp only [unsigned, mone, BitVec.toNat_allOnes, modulus_eq_pow]
  have := Nat.two_pow_pos w; omega

theorem signed_zero : signed (zero : int w) = 0 := by simp [signed, zero]

theorem signed_one : zwordsize w > 1 → signed (one : int w) = 1 := by
  intro h
  simp only [zwordsize] at h
  have h2 : 2 ≤ 2 ^ (w - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, w - 1 = k + 1 := ⟨w - 2, by omega⟩
    rw [hk, Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  have hle : unsigned (one : int w) ≤ max_signed w := by
    rw [unsigned_one, max_signed, half_modulus_eq_pow]; omega
  rw [signed_eq_unsigned _ hle, unsigned_one]

theorem signed_mone : signed (mone : int w) = -1 := by
  have := WORDSIZE.wordsize_not_zero (wordsize := w)
  simp [signed, mone, BitVec.toInt_allOnes]; omega

theorem one_not_zero : (one : int w) ≠ zero := by
  intro h
  have := congrArg unsigned h
  rw [unsigned_one, unsigned_zero] at this; omega

theorem unsigned_repr_wordsize :
    unsigned (iwordsize w) = zwordsize w := by
  rw [iwordsize, unsigned_repr]
  exact ⟨by simp [zwordsize], wordsize_max_unsigned⟩

/-! ## Properties of equality -/

theorem eq_sym :
    ∀ x y : int w, eq x y = eq y x := by
  intro x y; rw [eq, eq, Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩

theorem eq_spec : ∀ (x y : int w), if eq x y then x = y else x ≠ y := by
  intro x y; by_cases h : x = y <;> simp [eq, h]

theorem eq_true : ∀ x : int w, eq x x = true := by intro x; simp [eq]

theorem eq_false : ∀ x y : int w, x ≠ y → eq x y = false := by intro x y h; simp [eq, h]

theorem same_if_eq : ∀ x y : int w, eq x y = true → x = y := by intro x y h; simpa [eq] using h

theorem eq_signed :
    ∀ x y : int w, eq x y = if signed x = signed y then true else false := by
  intro x y
  simp only [eq, signed]
  by_cases h : x = y
  · simp [h]
  · simp [h, BitVec.toInt_inj]

/-! ## Properties of addition -/

theorem add_unsigned : ∀ x y : int w, add x y = repr w (unsigned x + unsigned y) := by
  intro x y
  rw [repr, BitVec.ofInt_add, ← repr, ← repr, repr_unsigned, repr_unsigned]; rfl

theorem add_signed : ∀ x y : int w, add x y = repr w (signed x + signed y) := by
  intro x y
  rw [repr, BitVec.ofInt_add, ← repr, ← repr, repr_signed, repr_signed]; rfl

theorem add_commut : ∀ x y : int w, add x y = add y x := by
  intro x y; exact BitVec.add_comm x y

theorem add_zero : ∀ x : int w, add x zero = x := by
  intro x; exact BitVec.add_zero x

theorem add_zero_l : ∀ x : int w, add zero x = x := by
  intro x; exact BitVec.zero_add x

theorem add_assoc : ∀ x y z : int w, add (add x y) z = add x (add y z) := by
  intro x y z; exact BitVec.add_assoc x y z

theorem add_permut : ∀ x y z : int w, add x (add y z) = add y (add x z) := by
  intro x y z; simp only [add]
  rw [← BitVec.add_assoc, BitVec.add_comm x y, BitVec.add_assoc]

theorem add_neg_zero : ∀ x : int w, add x (neg x) = zero := by
  intro x; exact BitVec.add_right_neg x

theorem unsigned_add_carry :
    ∀ x y : int w,
    unsigned (add x y) =
      unsigned x + unsigned y - unsigned (add_carry x y zero) * modulus w := by
  intro x y
  have hx := unsigned_range x; have hy := unsigned_range y
  rw [add_unsigned, unsigned_repr_eq, add_carry, unsigned_zero, Int.add_zero, zmod,
    Int.fmod_eq_emod_of_nonneg _ (by omega)]
  split
  · rw [unsigned_zero, Int.zero_mul, Int.sub_zero]; exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [unsigned_one, Int.one_mul]
    exact ((Int.ediv_emod_unique (q := 1) (by omega)).mpr ⟨by omega, by omega, by omega⟩).2

theorem unsigned_add_either :
    ∀ x y : int w,
    unsigned (add x y) = unsigned x + unsigned y
    ∨ unsigned (add x y) = unsigned x + unsigned y - modulus w := by
  intro x y
  rw [unsigned_add_carry]
  unfold add_carry; split
  · left; rw [unsigned_zero]; omega
  · right; rw [unsigned_one]; omega

/-! ## Properties of negation -/

theorem neg_repr : ∀ z, neg (repr w z) = repr w (-z) := by
  intro z; simp only [neg, repr, BitVec.ofInt_neg]

theorem neg_zero : neg (zero : int w) = zero := by simp [neg, zero]

theorem neg_involutive : ∀ x : int w, neg (neg x) = x := by
  intro x; exact BitVec.neg_neg

theorem neg_add_distr : ∀ x y : int w, neg (add x y) = add (neg x) (neg y) := by
  intro x y; simp only [neg, add]; rw [BitVec.neg_add, BitVec.sub_eq_add_neg]

/-! ## Properties of subtraction -/

theorem sub_zero_l : ∀ x : int w, sub x zero = x := by
  intro x; exact BitVec.sub_zero x

theorem sub_zero_r : ∀ x : int w, sub zero x = neg x := by
  intro x; exact BitVec.zero_sub x

theorem sub_add_opp : ∀ x y : int w, sub x y = add x (neg y) := by
  intro x y; exact BitVec.sub_eq_add_neg x y

theorem sub_idem : ∀ x : int w, sub x x = zero := by
  intro x; exact BitVec.sub_self x

theorem sub_add_l : ∀ x y z : int w, sub (add x y) z = add (sub x z) y := by
  intro x y z; simp only [sub, add]
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_comm y (-z)]

theorem sub_add_r : ∀ x y z : int w, sub x (add y z) = add (sub x z) (neg y) := by
  intro x y z; simp only [sub, add, neg]
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, BitVec.add_comm (-y) (-z)]

theorem sub_shifted :
    ∀ x y z : int w,
    sub (add x z) (add y z) = sub x y := by
  intro x y z; simp only [sub, add]
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, ← BitVec.add_assoc z, BitVec.add_comm z (-y), BitVec.add_assoc,
    BitVec.add_right_neg, BitVec.add_zero]

theorem sub_signed :
    ∀ x y : int w, sub x y = repr w (signed x - signed y) := by
  intro x y
  rw [Int.sub_eq_add_neg, repr, BitVec.ofInt_add, BitVec.ofInt_neg, ← repr, ← repr, repr_signed,
    repr_signed]
  exact BitVec.sub_eq_add_neg x y

theorem unsigned_sub_borrow :
    ∀ x y : int w,
    unsigned (sub x y) =
      unsigned x - unsigned y + unsigned (sub_borrow x y zero) * modulus w := by
  intro x y
  have hx := unsigned_range x; have hy := unsigned_range y
  have hs : sub x y = repr w (unsigned x - unsigned y) := by
    rw [Int.sub_eq_add_neg, repr, BitVec.ofInt_add, BitVec.ofInt_neg, ← repr, ← repr,
      repr_unsigned, repr_unsigned]
    exact BitVec.sub_eq_add_neg x y
  rw [hs, unsigned_repr_eq, sub_borrow, unsigned_zero, Int.sub_zero, zmod,
    Int.fmod_eq_emod_of_nonneg _ (by omega)]
  split
  · rw [unsigned_one, Int.one_mul]
    exact ((Int.ediv_emod_unique (q := -1) (by omega)).mpr ⟨by omega, by omega, by omega⟩).2
  · rw [unsigned_zero, Int.zero_mul, Int.add_zero]; exact Int.emod_eq_of_lt (by omega) (by omega)

/-! ## Properties of multiplication -/

theorem mul_commut : ∀ x y : int w, mul x y = mul y x := by
  intro x y; exact BitVec.mul_comm x y

theorem mul_zero : ∀ x : int w, mul x zero = zero := by
  intro x; exact BitVec.mul_zero

theorem mul_one : ∀ x : int w, mul x one = x := by
  intro x; exact BitVec.mul_one x

theorem mul_mone : ∀ x : int w, mul x mone = neg x := by
  intro x
  apply BitVec.eq_of_toInt_eq
  rw [show mul x mone = repr w (signed x * signed (mone : int w)) by
    rw [repr, BitVec.ofInt_mul, ← repr, ← repr, repr_signed, repr_signed]; rfl]
  rw [signed_mone, Int.mul_neg, Int.mul_one, ← neg_repr, show repr w (signed x) = x from repr_signed x]

theorem mul_assoc : ∀ x y z : int w, mul (mul x y) z = mul x (mul y z) := by
  intro x y z; exact BitVec.mul_assoc x y z

theorem mul_add_distr_l :
    ∀ x y z : int w, mul (add x y) z = add (mul x z) (mul y z) := by
  intro x y z; exact BitVec.add_mul

theorem mul_add_distr_r :
    ∀ x y z : int w, mul x (add y z) = add (mul x y) (mul x z) := by
  intro x y z; exact BitVec.mul_add

theorem neg_mul_distr_l :
    ∀ x y : int w, neg (mul x y) = mul (neg x) y := by
  intro x y; exact (BitVec.neg_mul x y).symm

theorem neg_mul_distr_r :
    ∀ x y : int w, neg (mul x y) = mul x (neg y) := by
  intro x y; exact (BitVec.mul_neg x y).symm

theorem mul_signed :
    ∀ x y : int w, mul x y = repr w (signed x * signed y) := by
  intro x y
  rw [repr, BitVec.ofInt_mul, ← repr, ← repr, repr_signed, repr_signed]; rfl

/-! ## Properties of division and modulus -/

-- Lean: a nonzero machine integer has a nonzero unsigned value.
private theorem unsigned_ne_zero_a (y : int w) (h : y ≠ zero) : unsigned y ≠ 0 := by
  intro h0; apply h; rw [← repr_unsigned y, h0]; rfl

-- Lean: Rocq's definition of `modu` for a nonzero divisor (the port tests the divisor first).
private theorem modu_eq_a (x y : int w) (h : y ≠ zero) :
    modu x y = repr w (zmod (unsigned x) (unsigned y)) := by
  simp [modu, unsigned_ne_zero_a y h]

theorem modu_divu_Euclid :
    ∀ x y : int w, y ≠ zero → x = add (mul (divu x y) y) (modu x y) := by
  intro x y h
  rw [modu_eq_a x y h, divu]
  have key : repr w (zdiv (unsigned x) (unsigned y) * unsigned y + zmod (unsigned x) (unsigned y))
      = add (mul (repr w (zdiv (unsigned x) (unsigned y))) y) (repr w (zmod (unsigned x) (unsigned y))) := by
    simp only [repr, BitVec.ofInt_add, BitVec.ofInt_mul,
      show BitVec.ofInt w (unsigned y) = y from repr_unsigned y]; rfl
  rw [← key, zdiv, zmod, Int.fdiv_mul_add_fmod, repr_unsigned]

theorem modu_divu :
    ∀ x y : int w, y ≠ zero → modu x y = sub x (mul (divu x y) y) := by
  intro x y h
  have e := modu_divu_Euclid x y h
  simp only [sub, add] at e ⊢
  calc modu x y = (modu x y + mul (divu x y) y) - mul (divu x y) y :=
        (BitVec.add_sub_cancel _ _).symm
    _ = x - mul (divu x y) y := by rw [BitVec.add_comm (modu x y), ← e]

theorem mods_divs_Euclid :
    ∀ x y : int w, x = add (mul (divs x y) y) (mods x y) := by
  intro x y
  rw [divs, mods]
  have key : repr w (zquot (signed x) (signed y) * signed y + zrem (signed x) (signed y))
      = add (mul (repr w (zquot (signed x) (signed y))) y) (repr w (zrem (signed x) (signed y))) := by
    simp only [repr, BitVec.ofInt_add, BitVec.ofInt_mul,
      show BitVec.ofInt w (signed y) = y from repr_signed y]; rfl
  rw [← key, zquot, zrem, Int.tdiv_mul_add_tmod, repr_signed]

theorem mods_divs :
    ∀ x y : int w, mods x y = sub x (mul (divs x y) y) := by
  intro x y
  have e := mods_divs_Euclid x y
  simp only [sub, add] at e ⊢
  calc mods x y = (mods x y + mul (divs x y) y) - mul (divs x y) y :=
        (BitVec.add_sub_cancel _ _).symm
    _ = x - mul (divs x y) y := by rw [BitVec.add_comm (mods x y), ← e]

theorem divu_one :
    ∀ x : int w, divu x one = x := by
  intro x; rw [divu, unsigned_one, zdiv, Int.fdiv_one, repr_unsigned]

theorem divs_one :
    ∀ x : int w, zwordsize w > 1 → divs x one = x := by
  intro x h; rw [divs, signed_one h, zquot, Int.tdiv_one, repr_signed]

theorem modu_one :
    ∀ x : int w, modu x one = zero := by
  intro x; rw [modu_eq_a x one one_not_zero, unsigned_one, zmod, Int.fmod_one]; rfl

theorem divs_mone :
    ∀ x : int w, divs x mone = neg x := by
  intro x
  rw [divs, signed_mone, zquot, show (-1 : Int) = -1 from rfl, Int.tdiv_neg, Int.tdiv_one,
    ← neg_repr, repr_signed]

theorem mods_mone :
    ∀ x : int w, mods x mone = zero := by
  intro x
  rw [mods, signed_mone, zrem, Int.tmod_neg, Int.tmod_one]; rfl

theorem divmodu2_divu_modu :
    ∀ n d : int w,
    d ≠ zero → divmodu2 zero n d = some (divu n d, modu n d) := by
  intro n d h
  have hd := unsigned_ne_zero_a d h
  have hdr := unsigned_range d
  have hnr := unsigned_range_2 n
  simp only [divmodu2, if_neg h, unsigned_zero, Int.zero_mul, Int.zero_add]
  rw [if_pos, modu_eq_a n d h, divu]
  rw [zdiv, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  have := Int.ediv_le_self (unsigned d) hnr.1
  omega

theorem unsigned_signed :
    ∀ n : int w, unsigned n = if lt n zero then signed n + modulus w else signed n := by
  intro n
  have hu := unsigned_range n
  have hm := half_modulus_modulus (w := w)
  rw [lt, signed_zero, signed_def]
  by_cases h : unsigned n < half_modulus w
  · rw [if_pos h]; simp only [decide_eq_true_eq]; rw [if_neg (by omega)]
  · rw [if_neg h]; simp only [decide_eq_true_eq]; rw [if_pos (by omega)]; omega

theorem divmods2_divs_mods :
    ∀ n d : int w,
    d ≠ zero → n ≠ repr w (min_signed w) ∨ d ≠ mone →
    divmods2 (if lt n zero then mone else zero) n d = some (divs n d, mods n d) := by
  intro n d hd hor
  have hN : signed (if lt n zero then (mone : int w) else zero) * modulus w + unsigned n = signed n := by
    rw [unsigned_signed n]
    split
    · rw [signed_mone]; omega
    · rw [signed_zero]; omega
  have hsd : signed d ≠ 0 := by
    intro h0; apply hd; rw [← repr_signed d, h0]; rfl
  have hsn := signed_range n
  have hm := half_modulus_modulus (w := w)
  have hh := half_modulus_pos (w := w)
  simp only [min_signed, max_signed] at hsn
  simp only [divmods2, if_neg hd, hN]
  have hq : min_signed w ≤ zquot (signed n) (signed d) ∧
      zquot (signed n) (signed d) ≤ max_signed w := by
    simp only [min_signed, max_signed, zquot]
    by_cases h1 : signed d = 1
    · rw [h1, Int.tdiv_one]; omega
    by_cases h2 : signed d = -1
    · rw [h2, Int.tdiv_neg, Int.tdiv_one]
      have hne : signed n ≠ - half_modulus w := by
        intro he
        rcases hor with hn | hn
        · apply hn; rw [← repr_signed n, he]; rfl
        · apply hn; rw [← repr_signed d, h2, ← signed_mone (w := w), repr_signed]
      omega
    · have habs := Int.natAbs_tdiv (signed n) (signed d)
      have hb : 2 ≤ (signed d).natAbs := by omega
      have h3 : (signed n).natAbs.div (signed d).natAbs ≤ (signed n).natAbs / 2 :=
        Nat.div_le_div_left hb (by decide)
      have h4 : ((signed n).natAbs : Int) ≤ half_modulus w := by omega
      have h5 : (((signed n).tdiv (signed d)).natAbs : Int) ≤ ((signed n).natAbs / 2 : Nat) := by
        rw [habs]; exact_mod_cast h3
      rcases Int.natAbs_eq ((signed n).tdiv (signed d)) with h | h <;> omega
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hq)]
  rfl

/-! ## Bit-level properties -/

def testbit (x : int w) (i : Int) : Bool := Z.testbit (unsigned x) i

-- Lean: `testbit` on the bit vector (the port's representation).
private theorem testbit_eq_getLsbD (x : int w) (i : Int) (hi : 0 ≤ i) :
    testbit x i = x.getLsbD i.toNat := by
  rw [testbit, unsigned, Z.testbit_ofNat _ _ hi, BitVec.testBit_toNat]

theorem testbit_repr :
    ∀ x i,
    0 ≤ i ∧ i < zwordsize w →
    testbit (repr w x) i = Z.testbit x i := by
  intro x i ⟨h1, h2⟩
  rw [testbit, unsigned_repr_eq, zmod, Int.fmod_eq_emod_of_nonneg _ (by have := modulus_pos (w := w); omega),
    modulus, two_power_nat, Z.testbit_emod_two_pow _ _ _ h1]
  simp [show i < (w : Int) by simpa [zwordsize] using h2]

theorem same_bits_eq :
    ∀ x y : int w,
    (∀ i, 0 ≤ i ∧ i < zwordsize w → testbit x i = testbit y i) →
    x = y := by
  intro x y h
  rw [← repr_unsigned x, ← repr_unsigned y]
  exact eqm_samerepr _ _ (eqm_same_bits _ _ h)

theorem bits_above :
    ∀ (x : int w) i, i ≥ zwordsize w → testbit x i = false := by
  intro x i hi
  exact Ztestbit_above w (unsigned x) i
    ⟨(unsigned_range x).1, by rw [← modulus]; exact (unsigned_range x).2⟩ hi

theorem bits_below :
    ∀ (x : int w) i, i < 0 → testbit x i = false := by
  intro x i hi; exact Z.testbit_neg_r _ _ hi

theorem bits_zero :
    ∀ i, testbit (zero : int w) i = false := by
  intro i; rw [testbit, unsigned_zero]; exact Ztestbit_0 i

theorem bits_one : ∀ n, testbit (one : int w) n = decide (n = 0) := by
  intro n; rw [testbit, unsigned_one]; exact Ztestbit_1 n

theorem bits_mone :
    ∀ i, 0 ≤ i ∧ i < zwordsize w → testbit (mone : int w) i = true := by
  intro i hi
  rw [show (mone : int w) = repr w (-1) by
    apply BitVec.eq_of_toInt_eq; rw [repr, BitVec.toInt_ofInt, ← signed, signed_mone]
    have := WORDSIZE.wordsize_not_zero (wordsize := w)
    rw [Int.bmod_def]; have h2 : (2 : Nat) ≤ 2 ^ w := by
      obtain ⟨k, hk⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
      rw [hk, Nat.pow_succ]; have := Nat.two_pow_pos k; omega
    have : (-1 : Int) % ((2 ^ w : Nat) : Int) = ((2 ^ w : Nat) : Int) - 1 :=
      ((Int.ediv_emod_unique (q := -1) (by omega)).mpr ⟨by omega, by omega, by omega⟩).2
    rw [this, if_neg (by omega)]; omega]
  rw [testbit_repr _ _ hi]; exact Ztestbit_m1 _ hi.1

-- Rocq: #[global] Hint Rewrite bits_zero bits_mone : ints.

-- Rocq: Ltac bit_solve := intros; apply same_bits_eq; intros; autorewrite with ints; auto with bool.

theorem sign_bit_of_unsigned :
    ∀ x : int w, testbit x (zwordsize w - 1) =
      if unsigned x < half_modulus w then false else true := by
  intro x
  have hw := WORDSIZE.wordsize_not_zero (wordsize := w)
  obtain ⟨k, hk⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  have hz : zwordsize w - 1 = ((k : Nat) : Int) := by simp [zwordsize, hk]
  have hh : half_modulus w = two_power_nat k := by
    rw [half_modulus_eq_pow, hk, Nat.add_sub_cancel]; simp [two_power_nat]
  rw [testbit, hz, hh]
  apply Zsign_bit k (unsigned x)
  have := (unsigned_range x).2
  rw [modulus, show two_power_nat w = two_power_nat (k + 1) from congrArg _ hk] at this
  exact ⟨(unsigned_range x).1, this⟩

theorem bits_signed :
    ∀ (x : int w) i, 0 ≤ i →
    Z.testbit (signed x) i = testbit x (if i < zwordsize w then i else zwordsize w - 1) := by
  intro x i hi
  by_cases hlt : i < zwordsize w
  · rw [if_pos hlt, testbit]
    exact same_bits_eqm _ _ _ (eqm_signed_unsigned x) ⟨hi, hlt⟩
  · rw [if_neg hlt, sign_bit_of_unsigned]
    rw [signed_def]
    have hm := half_modulus_modulus (w := w)
    have hu := unsigned_range x
    split
    · rename_i h
      exact Ztestbit_above w (unsigned x) i ⟨hu.1, by rw [← modulus]; omega⟩ (by simp [zwordsize] at hlt ⊢; omega)
    · rename_i h
      exact Ztestbit_above_neg w (unsigned x - modulus w) i
        ⟨by rw [← modulus]; omega, by omega⟩ (by simp [zwordsize] at hlt ⊢; omega)

theorem bits_le :
    ∀ x y : int w,
    (∀ i, 0 ≤ i ∧ i < zwordsize w → testbit x i = true → testbit y i = true) →
    unsigned x ≤ unsigned y := by
  intro x y h
  apply Ztestbit_le _ _ (unsigned_range y).1
  intro i hi hx
  by_cases hlt : i < zwordsize w
  · exact h i ⟨hi, hlt⟩ hx
  · have := bits_above x i (by omega); rw [testbit] at this; rw [this] at hx; contradiction

/-! ## Properties of bitwise and, or, xor -/

theorem bits_and :
    ∀ (x y : int w) i, 0 ≤ i ∧ i < zwordsize w →
    testbit (and x y) i = (testbit x i && testbit y i) := by
  intro x y i ⟨hi, _⟩
  rw [testbit_eq_getLsbD _ _ hi, testbit_eq_getLsbD _ _ hi, testbit_eq_getLsbD _ _ hi, and,
    BitVec.getLsbD_and]

theorem bits_or :
    ∀ (x y : int w) i, 0 ≤ i ∧ i < zwordsize w →
    testbit (or x y) i = (testbit x i || testbit y i) := by
  intro x y i ⟨hi, _⟩
  rw [testbit_eq_getLsbD _ _ hi, testbit_eq_getLsbD _ _ hi, testbit_eq_getLsbD _ _ hi, or,
    BitVec.getLsbD_or]

theorem bits_xor :
    ∀ (x y : int w) i, 0 ≤ i ∧ i < zwordsize w →
    testbit (xor x y) i = Bool.xor (testbit x i) (testbit y i) := by
  intro x y i ⟨hi, _⟩
  rw [testbit_eq_getLsbD _ _ hi, testbit_eq_getLsbD _ _ hi, testbit_eq_getLsbD _ _ hi, xor,
    BitVec.getLsbD_xor]

theorem bits_not :
    ∀ (x : int w) i, 0 ≤ i ∧ i < zwordsize w →
    testbit (not x) i = !(testbit x i) := by
  intro x i hi
  rw [not, bits_xor _ _ _ hi, bits_mone _ hi]; cases testbit x i <;> rfl

-- Rocq: #[global] Hint Rewrite bits_and bits_or bits_xor bits_not: ints.

theorem and_commut : ∀ x y : int w, and x y = and y x := by
  intro x y; exact BitVec.and_comm x y

theorem and_assoc : ∀ x y z : int w, and (and x y) z = and x (and y z) := by
  intro x y z; exact BitVec.and_assoc x y z

theorem and_zero : ∀ x : int w, and x zero = zero := by
  intro x; exact BitVec.and_zero

theorem and_zero_l : ∀ x : int w, and zero x = zero := by
  intro x; rw [and_commut]; exact and_zero x

theorem and_mone : ∀ x : int w, and x mone = x := by
  intro x; exact BitVec.and_allOnes

theorem and_mone_l : ∀ x : int w, and mone x = x := by
  intro x; rw [and_commut]; exact and_mone x

theorem and_idem : ∀ x : int w, and x x = x := by
  intro x; exact BitVec.and_self

theorem or_commut : ∀ x y : int w, or x y = or y x := by
  intro x y; exact BitVec.or_comm x y

theorem or_assoc : ∀ x y z : int w, or (or x y) z = or x (or y z) := by
  intro x y z; exact BitVec.or_assoc x y z

theorem or_zero : ∀ x : int w, or x zero = x := by
  intro x; exact BitVec.or_zero

theorem or_zero_l : ∀ x : int w, or zero x = x := by
  intro x; rw [or_commut]; exact or_zero x

theorem or_mone : ∀ x : int w, or x mone = mone := by
  intro x; exact BitVec.or_allOnes

theorem or_idem : ∀ x : int w, or x x = x := by
  intro x; exact BitVec.or_self

theorem and_or_distrib :
    ∀ x y z : int w,
    and x (or y z) = or (and x y) (and x z) := by
  intro x y z; exact BitVec.and_or_distrib_left

theorem and_or_distrib_l :
    ∀ x y z : int w,
    and (or x y) z = or (and x z) (and y z) := by
  intro x y z
  rw [and_commut, and_or_distrib, and_commut z x, and_commut z y]

-- Lean: equality of bit vectors from their bits, for the bitwise identities below.
private theorem bv_ext_a {x y : int w} (h : ∀ i, i < w → x.getLsbD i = y.getLsbD i) : x = y :=
  BitVec.eq_of_getLsbD_eq h

theorem or_and_distrib :
    ∀ x y z : int w,
    or x (and y z) = and (or x y) (or x z) := by
  intro x y z; apply bv_ext_a; intro i _
  simp only [or, and, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

theorem or_and_distrib_l :
    ∀ x y z : int w,
    or (and x y) z = and (or x z) (or y z) := by
  intro x y z
  rw [or_commut, or_and_distrib, or_commut z x, or_commut z y]

theorem and_or_absorb : ∀ x y : int w, and x (or x y) = x := by
  intro x y; apply bv_ext_a; intro i _
  simp only [or, and, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem or_and_absorb : ∀ x y : int w, or x (and x y) = x := by
  intro x y; apply bv_ext_a; intro i _
  simp only [or, and, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem xor_commut : ∀ x y : int w, xor x y = xor y x := by
  intro x y; exact BitVec.xor_comm x y

theorem xor_assoc : ∀ x y z : int w, xor (xor x y) z = xor x (xor y z) := by
  intro x y z; exact BitVec.xor_assoc x y z

theorem xor_zero : ∀ x : int w, xor x zero = x := by
  intro x; exact BitVec.xor_zero

theorem xor_zero_l : ∀ x : int w, xor zero x = x := by
  intro x; rw [xor_commut]; exact xor_zero x

theorem xor_idem : ∀ x : int w, xor x x = zero := by
  intro x; exact BitVec.xor_self

theorem xor_zero_one : xor zero one = (one : int w) := xor_zero_l one

theorem xor_one_one : xor one one = (zero : int w) := xor_idem one

theorem xor_zero_equal : ∀ x y : int w, xor x y = zero → x = y := by
  intro x y h; exact BitVec.xor_eq_zero_iff.mp h

theorem xor_is_zero : ∀ x y : int w, eq (xor x y) zero = eq x y := by
  intro x y
  by_cases h : x = y
  · rw [h, xor_idem, eq_true, eq_true]
  · rw [eq_false _ _ h, eq_false]
    intro h'; exact h (xor_zero_equal x y h')

theorem and_xor_distrib :
    ∀ x y z : int w,
    and x (xor y z) = xor (and x y) (and x z) := by
  intro x y z; apply bv_ext_a; intro i _
  simp only [xor, and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

theorem and_le :
    ∀ x y : int w, unsigned (and x y) ≤ unsigned x := by
  intro x y; apply bits_le; intro i hi h
  rw [bits_and _ _ _ hi] at h; simp only [Bool.and_eq_true] at h; exact h.1

theorem or_le :
    ∀ x y : int w, unsigned x ≤ unsigned (or x y) := by
  intro x y; apply bits_le; intro i hi h
  rw [bits_or _ _ _ hi, h]; rfl

/-! ## Properties of bitwise complement. -/

theorem not_involutive :
    ∀ (x : int w), not (not x) = x := by
  intro x; simp only [not, xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem not_zero :
    not zero = (mone : int w) := xor_zero_l mone

theorem not_mone :
    not mone = (zero : int w) := xor_idem mone

theorem not_or_and_not :
    ∀ x y : int w, not (or x y) = and (not x) (not y) := by
  intro x y; apply bv_ext_a; intro i hi
  simp only [not, xor, or, and, mone, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_allOnes, hi, decide_true]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem not_and_or_not :
    ∀ x y : int w, not (and x y) = or (not x) (not y) := by
  intro x y; apply bv_ext_a; intro i hi
  simp only [not, xor, or, and, mone, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_allOnes, hi, decide_true]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem and_not_self :
    ∀ x : int w, and x (not x) = zero := by
  intro x; apply bv_ext_a; intro i hi
  simp only [not, xor, and, mone, zero, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_allOnes, hi, decide_true]
  cases x.getLsbD i <;> simp

theorem or_not_self :
    ∀ x : int w, or x (not x) = mone := by
  intro x; apply bv_ext_a; intro i hi
  simp only [not, xor, or, mone, BitVec.getLsbD_xor, BitVec.getLsbD_or,
    BitVec.getLsbD_allOnes, hi, decide_true]
  cases x.getLsbD i <;> rfl

theorem xor_not_self :
    ∀ x : int w, xor x (not x) = mone := by
  intro x; simp only [not, xor, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem unsigned_not :
    ∀ x : int w, unsigned (not x) = max_unsigned w - unsigned x := by
  intro x
  simp only [not, xor, mone, BitVec.xor_allOnes, unsigned, BitVec.toNat_not, max_unsigned,
    modulus_eq_pow]
  have := x.isLt
  omega

-- Lean: `1 + mone = 0` on bit vectors.
private theorem one_add_allOnes_a : 1#w + BitVec.allOnes w = 0#w := by
  have h := BitVec.neg_eq_not_add (0#w)
  rw [BitVec.neg_zero] at h
  have h2 : ~~~(0#w) = BitVec.allOnes w := by
    apply bv_ext_a; intro i hi
    simp [hi]
  rw [h2, BitVec.add_comm] at h
  exact h.symm

theorem not_neg :
    ∀ x : int w, not x = add (neg x) mone := by
  intro x
  simp only [not, xor, mone, BitVec.xor_allOnes, add, neg]
  rw [BitVec.neg_eq_not_add, BitVec.add_assoc, one_add_allOnes_a, BitVec.add_zero]

theorem neg_not :
    ∀ x : int w, neg x = add (not x) one := by
  intro x
  simp only [not, xor, mone, BitVec.xor_allOnes, add, neg, one]
  exact BitVec.neg_eq_not_add x

theorem sub_add_not :
    ∀ x y : int w, sub x y = add (add x (not y)) one := by
  intro x y
  rw [sub_add_opp, neg_not]; simp only [add]; rw [BitVec.add_assoc]

theorem sub_add_not_3 :
    ∀ x y b : int w,
    b = zero ∨ b = one →
    sub (sub x y) b = add (add x (not y)) (xor b one) := by
  intro x y b h
  rcases h with h | h <;> subst h
  · rw [sub_zero_l, xor_zero_l, sub_add_not]
  · rw [xor_idem, add_zero, sub_add_not x y]; simp only [sub, add]
    exact BitVec.add_sub_cancel _ _

theorem sub_borrow_add_carry :
    ∀ x y b : int w,
    b = zero ∨ b = one →
    sub_borrow x y b = xor (add_carry x (not y) (xor b one)) one := by
  intro x y b h
  have hub : unsigned (xor b one) = 1 - unsigned b := by
    rcases h with h | h <;> subst h
    · rw [xor_zero_l, unsigned_one, unsigned_zero]; rfl
    · rw [xor_idem, unsigned_one, unsigned_zero]; rfl
  have hb : unsigned b = 0 ∨ unsigned b = 1 := by
    rcases h with h | h <;> subst h
    · left; exact unsigned_zero
    · right; exact unsigned_one
  have hx := unsigned_range x
  have hy := unsigned_range y
  unfold sub_borrow add_carry
  rw [unsigned_not, hub]
  have hmax : max_unsigned w = modulus w - 1 := rfl
  by_cases hc : unsigned x - unsigned y - unsigned b < 0
  · rw [if_pos hc, if_pos (by omega), xor_zero_l]
  · rw [if_neg hc, if_neg (by omega), xor_idem]

/-! ## Connections between `add` and bitwise logical operations. -/

-- Rocq: `Opaque Z.mul.` (a vernacular command inside the proof of `Z_add_is_or`; no Lean counterpart).
theorem Z_add_is_or :
    ∀ i, 0 ≤ i →
    ∀ x y,
    (∀ j, 0 ≤ j ∧ j ≤ i → (Z.testbit x j && Z.testbit y j) = false) →
    Z.testbit (x + y) i = (Z.testbit x i || Z.testbit y i) :=
  Zbits.Z_add_is_or

theorem add_is_or :
    ∀ x y : int w,
    and x y = zero →
    add x y = or x y := by
  intro x y h
  apply same_bits_eq; intro i hi
  rw [add_unsigned, testbit_repr _ _ hi, bits_or _ _ _ hi]
  apply Zbits.Z_add_is_or i hi.1
  intro j hj
  have := bits_and x y j ⟨hj.1, by omega⟩
  rw [h, bits_zero] at this
  exact this.symm

theorem xor_is_or :
    ∀ x y : int w, and x y = zero → xor x y = or x y := by
  intro x y h
  apply same_bits_eq; intro i hi
  have := bits_and x y i hi
  rw [h, bits_zero] at this
  rw [bits_xor _ _ _ hi, bits_or _ _ _ hi]
  revert this; cases testbit x i <;> cases testbit y i <;> simp

theorem add_is_xor :
    ∀ x y : int w,
    and x y = zero →
    add x y = xor x y := by
  intro x y h; rw [xor_is_or _ _ h]; exact add_is_or _ _ h

theorem add_and :
    ∀ x y z : int w,
    and y z = zero →
    add (and x y) (and x z) = and x (or y z) := by
  intro x y z h
  rw [add_is_or _ _ ?_, and_or_distrib]
  rw [and_commut x y, and_assoc, ← and_assoc x x z, and_idem, and_commut y (and x z),
    and_assoc, and_commut z y, h, and_zero]

/-! ## Properties of shifts -/

-- Lean: `testbit` at a natural index is the bit of the bit vector.
private theorem tb_b (x : int w) (k : Nat) : testbit x (k : Int) = x.getLsbD k := by
  rw [testbit_eq_getLsbD _ _ (by omega), Int.toNat_natCast]

theorem bits_shl :
    ∀ (x y : int w) i,
    0 ≤ i ∧ i < zwordsize w →
    testbit (shl x y) i =
    if i < unsigned y then false else testbit x (i - unsigned y) := by
  intro x y i ⟨h1, h2⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  have hk : k < w := by simp [zwordsize] at h2; omega
  have hy : unsigned y = (y.toNat : Int) := rfl
  rw [tb_b, shl]
  by_cases hn : y.toNat ≥ w
  · rw [if_pos hn, if_pos (by omega)]; simp [zero]
  · rw [if_neg hn, BitVec.getLsbD_shiftLeft]
    by_cases hlt : k < y.toNat
    · rw [if_pos (by omega)]; simp [hlt]
    · rw [if_neg (by omega), show (k : Int) - unsigned y = ((k - y.toNat : Nat) : Int) by omega,
        tb_b]
      simp [hlt, hk]

theorem bits_shru :
    ∀ (x y : int w) i,
    0 ≤ i ∧ i < zwordsize w →
    testbit (shru x y) i =
    if i + unsigned y < zwordsize w then testbit x (i + unsigned y) else false := by
  intro x y i ⟨h1, h2⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  have hk : k < w := by simp [zwordsize] at h2; omega
  have hy : unsigned y = (y.toNat : Int) := rfl
  have hz : zwordsize w = (w : Int) := rfl
  rw [tb_b, shru]
  by_cases hn : y.toNat ≥ w
  · rw [if_pos hn, if_neg (by omega)]; simp [zero]
  · rw [if_neg hn, BitVec.getLsbD_ushiftRight]
    by_cases hlt : k + y.toNat < w
    · rw [if_pos (by omega), show (k : Int) + unsigned y = ((k + y.toNat : Nat) : Int) by omega,
        tb_b, Nat.add_comm]
    · rw [if_neg (by omega)]; exact BitVec.getLsbD_of_ge _ _ (by omega)

-- Lean: the most significant bit is the sign of `signed`.
private theorem testbit_last_b (x : int w) :
    testbit x (zwordsize w - 1) = decide (signed x < 0) := by
  rw [sign_bit_of_unsigned, signed_def]
  have := half_modulus_modulus (w := w); have := unsigned_range x
  split <;> simp <;> omega

theorem bits_shr :
    ∀ (x y : int w) i,
    0 ≤ i ∧ i < zwordsize w →
    testbit (shr x y) i =
    testbit x (if i + unsigned y < zwordsize w then i + unsigned y else zwordsize w - 1) := by
  intro x y i ⟨h1, h2⟩
  have hw := WORDSIZE.wordsize_not_zero (wordsize := w)
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  have hk : k < w := by simp [zwordsize] at h2; omega
  have hy : unsigned y = (y.toNat : Int) := rfl
  have hz : zwordsize w = (w : Int) := rfl
  rw [shr]
  by_cases hn : y.toNat ≥ w
  · rw [if_pos hn, if_neg (show ¬ ((k : Int) + unsigned y < zwordsize w) by omega), testbit_last_b]
    by_cases hs : signed x < 0
    · rw [if_pos hs, bits_mone _ ⟨h1, h2⟩]; simp [hs]
    · rw [if_neg hs, bits_zero]; simp [hs]
  · rw [if_neg hn, tb_b, BitVec.getLsbD_sshiftRight]
    by_cases hlt : y.toNat + k < w
    · rw [if_pos hlt, if_pos (by omega),
        show (k : Int) + unsigned y = ((y.toNat + k : Nat) : Int) by omega, tb_b]
      simp [show ¬ w ≤ k by omega]
    · rw [if_neg hlt, if_neg (by omega), show zwordsize w - 1 = ((w - 1 : Nat) : Int) by omega, tb_b,
        BitVec.msb_eq_getLsbD_last]
      simp [show ¬ w ≤ k by omega]

-- Rocq: #[global] Hint Rewrite bits_shl bits_shru bits_shr: ints.

theorem shl_zero : ∀ x : int w, shl x zero = x := by
  intro x; apply same_bits_eq; intro i hi
  rw [bits_shl _ _ _ hi, unsigned_zero, if_neg (by omega), Int.sub_zero]

theorem bitwise_binop_shl :
    ∀ (f : int w → int w → int w) (f' : Bool → Bool → Bool) x y n,
    (∀ x y i, 0 ≤ i ∧ i < zwordsize w → testbit (f x y) i = f' (testbit x i) (testbit y i)) →
    f' false false = false →
    f (shl x n) (shl y n) = shl (f x y) n := by
  intro f f' x y n H H0
  apply same_bits_eq; intro i hi
  rw [H _ _ _ hi, bits_shl _ _ _ hi, bits_shl _ _ _ hi, bits_shl _ _ _ hi]
  by_cases hc : i < unsigned n
  · simp only [hc, if_true]; exact H0
  · simp only [hc, if_false]; rw [H _ _ _ ⟨by omega, by have := (unsigned_range n).1; omega⟩]

theorem and_shl :
    ∀ x y n : int w,
    and (shl x n) (shl y n) = shl (and x y) n := by
  intro x y n; exact bitwise_binop_shl and (· && ·) x y n bits_and rfl

theorem or_shl :
    ∀ x y n : int w,
    or (shl x n) (shl y n) = shl (or x y) n := by
  intro x y n; exact bitwise_binop_shl or (· || ·) x y n bits_or rfl

theorem xor_shl :
    ∀ x y n : int w,
    xor (shl x n) (shl y n) = shl (xor x y) n := by
  intro x y n; exact bitwise_binop_shl xor Bool.xor x y n bits_xor rfl

theorem ltu_inv :
    ∀ x y : int w, ltu x y = true → 0 ≤ unsigned x ∧ unsigned x < unsigned y := by
  intro x y h
  simp only [ltu, decide_eq_true_eq] at h
  exact ⟨(unsigned_range x).1, h⟩

theorem ltu_iwordsize_inv :
    ∀ x : int w, ltu x (iwordsize w) = true → 0 ≤ unsigned x ∧ unsigned x < zwordsize w := by
  intro x h; have := ltu_inv _ _ h; rwa [unsigned_repr_wordsize] at this

-- Lean: the sum of two shift amounts below the word size does not wrap.
private theorem unsigned_add_small_b (y z : int w)
    (hy : ltu y (iwordsize w) = true) (hz : ltu z (iwordsize w) = true) :
    unsigned (add y z) = unsigned y + unsigned z := by
  have := ltu_iwordsize_inv _ hy; have := ltu_iwordsize_inv _ hz
  have := two_wordsize_max_unsigned (w := w)
  rw [add_unsigned, unsigned_repr _ ⟨by omega, by omega⟩]

theorem shl_shl :
    ∀ x y z : int w,
    ltu y (iwordsize w) = true →
    ltu z (iwordsize w) = true →
    ltu (add y z) (iwordsize w) = true →
    shl (shl x y) z = shl x (add y z) := by
  intro x y z H H0 _
  have := ltu_iwordsize_inv _ H; have := ltu_iwordsize_inv _ H0
  have E := unsigned_add_small_b y z H H0
  apply same_bits_eq; intro i hi
  rw [bits_shl _ _ _ hi, bits_shl _ _ _ hi, E]
  by_cases h1 : i < unsigned z
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1, bits_shl _ _ _ ⟨by omega, by omega⟩]
    by_cases h2 : i - unsigned z < unsigned y
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]; congr 1; omega

theorem sub_ltu :
    ∀ x y : int w,
      ltu x y = true →
      0 ≤ unsigned y - unsigned x ∧ unsigned y - unsigned x ≤ unsigned y := by
  intro x y h; have := ltu_inv x y h; omega

theorem shru_zero : ∀ x : int w, shru x zero = x := by
  intro x; apply same_bits_eq; intro i hi
  rw [bits_shru _ _ _ hi, unsigned_zero, if_pos (by omega), Int.add_zero]

theorem bitwise_binop_shru :
    ∀ (f : int w → int w → int w) (f' : Bool → Bool → Bool) x y n,
    (∀ x y i, 0 ≤ i ∧ i < zwordsize w → testbit (f x y) i = f' (testbit x i) (testbit y i)) →
    f' false false = false →
    f (shru x n) (shru y n) = shru (f x y) n := by
  intro f f' x y n H H0
  apply same_bits_eq; intro i hi
  rw [H _ _ _ hi, bits_shru _ _ _ hi, bits_shru _ _ _ hi, bits_shru _ _ _ hi]
  by_cases hc : i + unsigned n < zwordsize w
  · simp only [hc, if_true]; rw [H _ _ _ ⟨by have := (unsigned_range n).1; omega, hc⟩]
  · simp only [hc, if_false]; exact H0

theorem and_shru :
    ∀ x y n : int w,
    and (shru x n) (shru y n) = shru (and x y) n := by
  intro x y n; exact bitwise_binop_shru and (· && ·) x y n bits_and rfl

theorem or_shru :
    ∀ x y n : int w,
    or (shru x n) (shru y n) = shru (or x y) n := by
  intro x y n; exact bitwise_binop_shru or (· || ·) x y n bits_or rfl

theorem xor_shru :
    ∀ x y n : int w,
    xor (shru x n) (shru y n) = shru (xor x y) n := by
  intro x y n; exact bitwise_binop_shru xor Bool.xor x y n bits_xor rfl

theorem shru_shru :
    ∀ x y z : int w,
    ltu y (iwordsize w) = true →
    ltu z (iwordsize w) = true →
    ltu (add y z) (iwordsize w) = true →
    shru (shru x y) z = shru x (add y z) := by
  intro x y z H H0 _
  have := ltu_iwordsize_inv _ H; have := ltu_iwordsize_inv _ H0
  have E := unsigned_add_small_b y z H H0
  apply same_bits_eq; intro i hi
  rw [bits_shru _ _ _ hi, bits_shru _ _ _ hi, E]
  by_cases h1 : i + unsigned z < zwordsize w
  · rw [if_pos h1, bits_shru _ _ _ ⟨by omega, by omega⟩]
    by_cases h2 : i + unsigned z + unsigned y < zwordsize w
    · rw [if_pos h2, if_pos (by omega)]; congr 1; omega
    · rw [if_neg h2, if_neg (by omega)]
  · rw [if_neg h1, if_neg (by omega)]

theorem shr_zero : ∀ x : int w, shr x zero = x := by
  intro x; apply same_bits_eq; intro i hi
  rw [bits_shr _ _ _ hi, unsigned_zero, if_pos (by omega), Int.add_zero]

theorem bitwise_binop_shr :
    ∀ (f : int w → int w → int w) (f' : Bool → Bool → Bool) x y n,
    (∀ x y i, 0 ≤ i ∧ i < zwordsize w → testbit (f x y) i = f' (testbit x i) (testbit y i)) →
    f (shr x n) (shr y n) = shr (f x y) n := by
  intro f f' x y n H
  apply same_bits_eq; intro i hi
  have := (unsigned_range n).1
  rw [H _ _ _ hi, bits_shr _ _ _ hi, bits_shr _ _ _ hi, bits_shr _ _ _ hi,
    H _ _ _ ⟨by split <;> omega, by split <;> omega⟩]

theorem and_shr :
    ∀ x y n : int w,
    and (shr x n) (shr y n) = shr (and x y) n := by
  intro x y n; exact bitwise_binop_shr and (· && ·) x y n bits_and

theorem or_shr :
    ∀ x y n : int w,
    or (shr x n) (shr y n) = shr (or x y) n := by
  intro x y n; exact bitwise_binop_shr or (· || ·) x y n bits_or

theorem xor_shr :
    ∀ x y n : int w,
    xor (shr x n) (shr y n) = shr (xor x y) n := by
  intro x y n; exact bitwise_binop_shr xor Bool.xor x y n bits_xor

theorem shr_shr :
    ∀ x y z : int w,
    ltu y (iwordsize w) = true →
    ltu z (iwordsize w) = true →
    ltu (add y z) (iwordsize w) = true →
    shr (shr x y) z = shr x (add y z) := by
  intro x y z H H0 _
  have := ltu_iwordsize_inv _ H; have := ltu_iwordsize_inv _ H0
  have E := unsigned_add_small_b y z H H0
  apply same_bits_eq; intro i hi
  rw [bits_shr _ _ _ hi, bits_shr _ _ _ hi, E,
    bits_shr _ _ _ ⟨by split <;> omega, by split <;> omega⟩]
  congr 1
  by_cases h1 : i + unsigned z < zwordsize w
  · rw [if_pos h1]; split <;> split <;> omega
  · rw [if_neg h1]; split <;> split <;> omega

theorem and_shr_shru :
    ∀ x y z : int w,
    and (shr x z) (shru y z) = shru (and x y) z := by
  intro x y z
  apply same_bits_eq; intro i hi
  rw [bits_and _ _ _ hi, bits_shr _ _ _ hi, bits_shru _ _ _ hi, bits_shru _ _ _ hi]
  split
  · rw [bits_and _ _ _ ⟨by have := (unsigned_range z).1; omega, by omega⟩]
  · exact Bool.and_false _

theorem shr_and_shru_and :
    ∀ x y z : int w,
    shru (shl z y) y = z →
    and (shr x y) z = and (shru x y) z := by
  intro x y z H
  rw [← H, and_shru, and_shr_shru]

theorem shru_lt_zero :
    ∀ x : int w,
    shru x (repr w (zwordsize w - 1)) = if lt x zero then one else zero := by
  intro x
  have hw := wordsize_pos (w := w)
  have hu : unsigned (repr w (zwordsize w - 1)) = zwordsize w - 1 :=
    unsigned_repr _ ⟨by omega, by have := wordsize_max_unsigned (w := w); omega⟩
  have hlt : lt x zero = decide (signed x < 0) := by simp [lt, signed_zero]
  apply same_bits_eq; intro i hi
  rw [bits_shru _ _ _ hi, hu]
  by_cases h0 : i = 0
  · subst h0
    rw [if_pos (by omega), Int.zero_add, testbit_last_b, hlt]
    by_cases hs : signed x < 0
    · simp [hs, bits_one]
    · simp [hs, bits_zero]
  · rw [if_neg (by omega)]
    split
    · rw [bits_one]; simp [h0]
    · rw [bits_zero]

theorem shr_lt_zero :
    ∀ x : int w,
    shr x (repr w (zwordsize w - 1)) = if lt x zero then mone else zero := by
  intro x
  have hw := wordsize_pos (w := w)
  have hu : unsigned (repr w (zwordsize w - 1)) = zwordsize w - 1 :=
    unsigned_repr _ ⟨by omega, by have := wordsize_max_unsigned (w := w); omega⟩
  have hlt : lt x zero = decide (signed x < 0) := by simp [lt, signed_zero]
  apply same_bits_eq; intro i hi
  rw [bits_shr _ _ _ hi, hu,
    show (if i + (zwordsize w - 1) < zwordsize w then i + (zwordsize w - 1) else zwordsize w - 1)
      = zwordsize w - 1 by split <;> omega,
    testbit_last_b, hlt]
  by_cases hs : signed x < 0
  · simp [hs, bits_mone _ hi]
  · simp [hs, bits_zero]

/-! ## Properties of rotations -/

-- Lean: the rotated index, computed on naturals.
private theorem rol_index_b (k Y : Nat) (hk : k < w) :
    zmod ((k : Int) - (Y : Int)) (zwordsize w) =
      if Y % w ≤ k then ((k - Y % w : Nat) : Int) else ((k + w - Y % w : Nat) : Int) := by
  have hw : 0 < w := by omega
  have hr : Y % w < w := Nat.mod_lt _ hw
  have hY : (Y : Int) = ((Y % w : Nat) : Int) + (w : Int) * ((Y / w : Nat) : Int) := by
    have := Nat.mod_add_div Y w; exact_mod_cast this.symm
  rw [zmod, zwordsize, Int.fmod_eq_emod_of_nonneg _ (show (0 : Int) ≤ (w : Int) by omega), hY,
    show (k : Int) - (((Y % w : Nat) : Int) + (w : Int) * ((Y / w : Nat) : Int)) =
      ((k : Int) - ((Y % w : Nat) : Int)) + (w : Int) * (-((Y / w : Nat) : Int)) by
      rw [Int.mul_neg]; omega,
    Int.add_mul_emod_self_left]
  split
  · rw [show ((k - Y % w : Nat) : Int) = (k : Int) - ((Y % w : Nat) : Int) by omega]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · exact ((Int.ediv_emod_unique (q := -1) (by omega)).mpr ⟨by omega, by omega, by omega⟩).2

theorem bits_rol :
    ∀ (x y : int w) i,
    0 ≤ i ∧ i < zwordsize w →
    testbit (rol x y) i = testbit x (zmod (i - unsigned y) (zwordsize w)) := by
  intro x y i ⟨h1, h2⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  have hk : k < w := by simp [zwordsize] at h2; omega
  have hw : w ≠ 0 := by omega
  rw [tb_b, show unsigned y = ((y.toNat : Nat) : Int) from rfl, rol_index_b k y.toNat hk]
  simp only [rol, beq_iff_eq, hw, ↓reduceIte]
  have hr : y.toNat % w < w := Nat.mod_lt _ (by omega)
  by_cases hn : y.toNat % w = 0
  · simp only [hn, ↓reduceIte, Nat.zero_le, Nat.sub_zero]; rw [tb_b]
  · simp only [hn, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight]
    by_cases hle : y.toNat % w ≤ k
    · rw [if_pos hle, tb_b, BitVec.getLsbD_of_ge x (w - y.toNat % w + k) (by omega)]
      simp [hk, show ¬ k < y.toNat % w by omega]
    · rw [if_neg hle, tb_b]
      simp [show k < y.toNat % w by omega, show w - y.toNat % w + k = k + w - y.toNat % w by omega]

private theorem ror_index_b (k Y : Nat) (hk : k < w) :
    zmod ((k : Int) + (Y : Int)) (zwordsize w) =
      if k + Y % w < w then ((k + Y % w : Nat) : Int) else ((k + Y % w - w : Nat) : Int) := by
  have hw : 0 < w := by omega
  have hr : Y % w < w := Nat.mod_lt _ hw
  have hY : (Y : Int) = ((Y % w : Nat) : Int) + (w : Int) * ((Y / w : Nat) : Int) := by
    have := Nat.mod_add_div Y w; exact_mod_cast this.symm
  rw [zmod, zwordsize, Int.fmod_eq_emod_of_nonneg _ (show (0 : Int) ≤ (w : Int) by omega), hY,
    show (k : Int) + (((Y % w : Nat) : Int) + (w : Int) * ((Y / w : Nat) : Int)) =
      ((k : Int) + ((Y % w : Nat) : Int)) + (w : Int) * ((Y / w : Nat) : Int) by omega,
    Int.add_mul_emod_self_left]
  split
  · rw [show ((k + Y % w : Nat) : Int) = (k : Int) + ((Y % w : Nat) : Int) by omega]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · exact ((Int.ediv_emod_unique (q := 1) (by omega)).mpr ⟨by omega, by omega, by omega⟩).2

theorem bits_ror :
    ∀ (x y : int w) i,
    0 ≤ i ∧ i < zwordsize w →
    testbit (ror x y) i = testbit x (zmod (i + unsigned y) (zwordsize w)) := by
  intro x y i ⟨h1, h2⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  have hk : k < w := by simp [zwordsize] at h2; omega
  have hw : w ≠ 0 := by omega
  rw [tb_b, show unsigned y = ((y.toNat : Nat) : Int) from rfl, ror_index_b k y.toNat hk]
  simp only [ror, beq_iff_eq, hw, ↓reduceIte]
  have hr : y.toNat % w < w := Nat.mod_lt _ (by omega)
  by_cases hn : y.toNat % w = 0
  · simp only [hn, ↓reduceIte, Nat.add_zero]; rw [if_pos hk, tb_b]
  · simp only [hn, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight]
    by_cases hlt : k + y.toNat % w < w
    · rw [if_pos hlt, tb_b]
      simp [show k < w - y.toNat % w by omega, Nat.add_comm]
    · rw [if_neg hlt, tb_b, BitVec.getLsbD_of_ge x (y.toNat % w + k) (by omega)]
      simp [hk, show ¬ k < w - y.toNat % w by omega,
        show k - (w - y.toNat % w) = k + y.toNat % w - w by omega]

-- Rocq: #[global] Hint Rewrite bits_rol bits_ror: ints.

-- Lean: `zmod` by the word size of an index already in range.
private theorem zmod_small_b (a : Int) (h : 0 ≤ a ∧ a < zwordsize w) :
    zmod a (zwordsize w) = a := by
  rw [zmod, Int.fmod_eq_emod_of_nonneg _ (by omega)]; exact Int.emod_eq_of_lt h.1 h.2

theorem shl_rolm :
    ∀ (x n : int w),
    ltu n (iwordsize w) = true →
    shl x n = rolm x n (shl mone n) := by
  intro x n H
  have hn := ltu_iwordsize_inv _ H
  apply same_bits_eq; intro i hi
  rw [rolm, bits_and _ _ _ hi, bits_shl _ _ _ hi, bits_shl _ _ _ hi, bits_rol _ _ _ hi]
  by_cases hc : i < unsigned n
  · simp only [hc, if_true, Bool.and_false]
  · simp only [hc, if_false]
    rw [bits_mone _ ⟨by omega, by omega⟩, Bool.and_true, zmod_small_b _ ⟨by omega, by omega⟩]

-- Lean: `sub` is `repr` of the difference of the unsigned values.
private theorem sub_unsigned_b (x y : int w) : sub x y = repr w (unsigned x - unsigned y) := by
  rw [Int.sub_eq_add_neg, repr, BitVec.ofInt_add, BitVec.ofInt_neg, ← repr, ← repr,
    repr_unsigned, repr_unsigned]
  exact BitVec.sub_eq_add_neg x y

theorem shru_rolm :
    ∀ (x n : int w),
    ltu n (iwordsize w) = true →
    shru x n = rolm x (sub (iwordsize w) n) (shru mone n) := by
  intro x n H
  have hn := ltu_iwordsize_inv _ H
  have hs : unsigned (sub (iwordsize w) n) = zwordsize w - unsigned n := by
    rw [sub_unsigned_b, unsigned_repr_wordsize, unsigned_repr _ ⟨by omega,
      by have := wordsize_max_unsigned (w := w); omega⟩]
  apply same_bits_eq; intro i hi
  rw [rolm, bits_and _ _ _ hi, bits_shru _ _ _ hi, bits_shru _ _ _ hi, bits_rol _ _ _ hi, hs]
  by_cases hc : i + unsigned n < zwordsize w
  · simp only [hc, if_true]
    rw [bits_mone _ ⟨by omega, by omega⟩, Bool.and_true,
      show i - (zwordsize w - unsigned n) = (i + unsigned n) + zwordsize w * (-1) by omega,
      zmod, Int.add_mul_fmod_self_left, ← zmod, zmod_small_b _ ⟨by omega, by omega⟩]
  · simp only [hc, if_false, Bool.and_false]

theorem rol_zero :
    ∀ x : int w,
    rol x zero = x := by
  intro x; apply same_bits_eq; intro i hi
  rw [bits_rol _ _ _ hi, unsigned_zero, Int.sub_zero, zmod_small_b _ hi]

-- Lean: the range of `zmod` by the word size.
private theorem zmod_range_b (a : Int) : 0 ≤ zmod a (zwordsize w) ∧ zmod a (zwordsize w) < zwordsize w := by
  have := wordsize_pos (w := w)
  exact ⟨Int.fmod_nonneg_of_pos _ (by omega), Int.fmod_lt_of_pos _ (by omega)⟩

theorem bitwise_binop_rol :
    ∀ (f : int w → int w → int w) (f' : Bool → Bool → Bool) x y n,
    (∀ x y i, 0 ≤ i ∧ i < zwordsize w → testbit (f x y) i = f' (testbit x i) (testbit y i)) →
    rol (f x y) n = f (rol x n) (rol y n) := by
  intro f f' x y n H
  apply same_bits_eq; intro i hi
  rw [H _ _ _ hi, bits_rol _ _ _ hi, bits_rol _ _ _ hi, bits_rol _ _ _ hi, H _ _ _ (zmod_range_b _)]

theorem rol_and :
    ∀ x y n : int w,
    rol (and x y) n = and (rol x n) (rol y n) := by
  intro x y n; exact bitwise_binop_rol and (· && ·) x y n bits_and

theorem rol_or :
    ∀ x y n : int w,
    rol (or x y) n = or (rol x n) (rol y n) := by
  intro x y n; exact bitwise_binop_rol or (· || ·) x y n bits_or

theorem rol_xor :
    ∀ x y n : int w,
    rol (xor x y) n = xor (rol x n) (rol y n) := by
  intro x y n; exact bitwise_binop_rol xor Bool.xor x y n bits_xor

-- Lean: reducing modulo a multiple `M` of the word size, inside a subtraction.
private theorem zmod_sub_zmod_b (a b M : Int) (h : zwordsize w ∣ M) :
    zmod (a - zmod b M) (zwordsize w) = zmod (a - b) (zwordsize w) := by
  obtain ⟨c, hc⟩ := h
  have e := Int.fdiv_mul_add_fmod b M
  have hm : b.fdiv M * M = zwordsize w * (b.fdiv M * c) := by rw [hc, Int.mul_left_comm]
  simp only [zmod]
  rw [show a - b.fmod M = (a - b) + zwordsize w * (b.fdiv M * c) by omega,
    Int.add_mul_fmod_self_left]

private theorem zmod_zmod_sub_b (a b : Int) :
    zmod (zmod a (zwordsize w) - b) (zwordsize w) = zmod (a - b) (zwordsize w) := by
  have e := Int.fdiv_mul_add_fmod a (zwordsize w)
  have hm : a.fdiv (zwordsize w) * zwordsize w = zwordsize w * a.fdiv (zwordsize w) :=
    Int.mul_comm _ _
  simp only [zmod]
  rw [show a.fmod (zwordsize w) - b = (a - b) + zwordsize w * (-(a.fdiv (zwordsize w)))
    by rw [Int.mul_neg]; omega, Int.add_mul_fmod_self_left]

theorem rol_rol :
    ∀ (x n m : int w),
    zwordsize w ∣ modulus w →
    rol (rol x n) m = rol x (modu (add n m) (iwordsize w)) := by
  intro x n m H
  have hw := wordsize_pos (w := w)
  have hu : unsigned (modu (add n m) (iwordsize w)) =
      zmod (zmod (unsigned n + unsigned m) (modulus w)) (zwordsize w) := by
    have := zmod_range_b (w := w) (unsigned (add n m))
    rw [modu, unsigned_repr_wordsize, if_neg (by simp; omega),
      unsigned_repr (w := w) _ ⟨this.1, by have := wordsize_max_unsigned (w := w); omega⟩,
      add_unsigned, unsigned_repr_eq]
  apply same_bits_eq; intro i hi
  rw [bits_rol _ _ _ hi, bits_rol _ _ _ (zmod_range_b _), bits_rol _ _ _ hi, hu, zmod_zmod_sub_b,
    zmod_sub_zmod_b _ _ _ (Int.dvd_refl _), zmod_sub_zmod_b _ _ _ H,
    show i - unsigned m - unsigned n = i - (unsigned n + unsigned m) by omega]

theorem rolm_zero :
    ∀ (x m : int w),
    rolm x zero m = and x m := by
  intro x m; rw [rolm, rol_zero]

theorem rolm_rolm :
    ∀ (x n1 m1 n2 m2 : int w),
    zwordsize w ∣ modulus w →
    rolm (rolm x n1 m1) n2 m2 =
      rolm x (modu (add n1 n2) (iwordsize w))
             (and (rol m1 n2) m2) := by
  intro x n1 m1 n2 m2 H
  simp only [rolm]
  rw [rol_and, rol_rol _ _ _ H]
  exact BitVec.and_assoc _ _ _

theorem or_rolm :
    ∀ (x n m1 m2 : int w),
    or (rolm x n m1) (rolm x n m2) = rolm x n (or m1 m2) := by
  intro x n m1 m2; simp only [rolm, or, and]; exact BitVec.and_or_distrib_left.symm

theorem ror_rol :
    ∀ (x y : int w),
    ltu y (iwordsize w) = true →
    ror x y = rol x (sub (iwordsize w) y) := by
  intro x y H
  have hy := ltu_iwordsize_inv _ H
  have hs : unsigned (sub (iwordsize w) y) = zwordsize w - unsigned y := by
    rw [sub_unsigned_b, unsigned_repr_wordsize, unsigned_repr _ ⟨by omega,
      by have := wordsize_max_unsigned (w := w); omega⟩]
  apply same_bits_eq; intro i hi
  rw [bits_ror _ _ _ hi, bits_rol _ _ _ hi, hs,
    show i - (zwordsize w - unsigned y) = (i + unsigned y) + zwordsize w * (-1) by omega,
    zmod, zmod, Int.add_mul_fmod_self_left]

theorem ror_rol_neg :
    ∀ (x y : int w), zwordsize w ∣ modulus w → ror x y = rol x (neg y) := by
  intro x y H
  have hn : unsigned (neg y) = zmod (-unsigned y) (modulus w) := by
    rw [show neg y = repr w (-unsigned y) by rw [← neg_repr, repr_unsigned], unsigned_repr_eq]
  apply same_bits_eq; intro i hi
  rw [bits_ror _ _ _ hi, bits_rol _ _ _ hi, hn, zmod_sub_zmod_b _ _ _ H, Int.sub_neg]

theorem or_ror :
    ∀ (x y z : int w),
    ltu y (iwordsize w) = true →
    ltu z (iwordsize w) = true →
    add y z = iwordsize w →
    ror x z = or (shl x y) (shru x z) := by
  intro x y z H H0 H1
  have hy := ltu_iwordsize_inv _ H; have hz := ltu_iwordsize_inv _ H0
  have E : unsigned y + unsigned z = zwordsize w := by
    rw [← unsigned_add_small_b y z H H0, H1, unsigned_repr_wordsize]
  apply same_bits_eq; intro i hi
  rw [bits_ror _ _ _ hi, bits_or _ _ _ hi, bits_shl _ _ _ hi, bits_shru _ _ _ hi]
  by_cases hc : i + unsigned z < zwordsize w
  · rw [if_pos hc, if_pos (by omega), zmod_small_b _ ⟨by omega, hc⟩, Bool.false_or]
  · rw [if_neg hc, if_neg (by omega), Bool.or_false,
      show i + unsigned z = (i - unsigned y) + zwordsize w * 1 by omega, zmod,
      Int.add_mul_fmod_self_left, ← zmod, zmod_small_b _ ⟨by omega, by omega⟩]

/-! ## Properties of `is_power2`. -/

-- Lean: what the port's executable `is_power2` recognises.
private theorem is_power2_some_cd {n logn : int w} (h : is_power2 n = some logn) :
    n.toNat = 2 ^ n.toNat.log2 ∧ n.toNat.log2 < w ∧ logn = repr w (n.toNat.log2 : Int) := by
  simp only [is_power2] at h
  split at h
  next htest =>
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at htest
    obtain ⟨k, hk⟩ := (Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo).mp htest
    cases h
    have hklt : k < w := by
      have hn := n.isLt
      rw [hk] at hn
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hn
    rw [hk, Nat.log2_two_pow]
    exact ⟨rfl, hklt, rfl⟩
  next => contradiction

-- Lean: `two_p` of a natural number.
private theorem two_p_nat_cd (k : Nat) : two_p (k : Int) = ((2 ^ k : Nat) : Int) := by
  unfold two_p; rw [if_neg (by omega)]; simp

-- Lean: `unsigned` of a small natural number.
private theorem unsigned_repr_nat_cd (k : Nat) (h : k < w) : unsigned (repr w (k : Int)) = k := by
  apply unsigned_repr
  have := wordsize_max_unsigned (w := w); simp only [zwordsize] at this; omega

theorem is_power2_inv :
    ∀ (n logn : int w),
    is_power2 n = some logn →
    Z_is_power2 (unsigned n) = some (unsigned logn) ∧
      0 ≤ unsigned logn ∧ unsigned logn < zwordsize w := by
  intro n logn h
  obtain ⟨h1, h2, h3⟩ := is_power2_some_cd h
  generalize n.toNat.log2 = k at h1 h2 h3
  subst h3
  rw [unsigned_repr_nat_cd k h2]
  refine ⟨?_, by omega, by simp [zwordsize]; omega⟩
  rw [unsigned, h1, ← two_p_nat_cd]
  exact Z_is_power2_complete _ (by omega)

theorem is_power2_rng :
    ∀ (n logn : int w),
    is_power2 n = some logn →
    0 ≤ unsigned logn ∧ unsigned logn < zwordsize w := by
  intro n logn h; exact (is_power2_inv n logn h).2

theorem is_power2_range :
    ∀ (n logn : int w),
    is_power2 n = some logn → ltu logn (iwordsize w) = true := by
  intro n logn h
  have := is_power2_rng n logn h
  simp only [ltu, unsigned_repr_wordsize, decide_eq_true_eq]; omega

theorem is_power2_correct :
    ∀ (n logn : int w),
    is_power2 n = some logn →
    unsigned n = two_p (unsigned logn) := by
  intro n logn h
  exact (Z_is_power2_sound _ _ (is_power2_inv n logn h).1).1

theorem two_p_range :
    ∀ n,
    0 ≤ n ∧ n < zwordsize w →
    0 ≤ two_p n ∧ two_p n ≤ max_unsigned w := by
  intro n ⟨h1, h2⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  rw [two_p_nat_cd, max_unsigned, modulus_eq_pow]
  simp only [zwordsize] at h2
  have h3 : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have h4 : ((2 ^ k : Nat) : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast h3
  have h5 : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.natCast_nonneg _
  omega

theorem is_power2_two_p :
    ∀ n, 0 ≤ n ∧ n < zwordsize w →
    is_power2 (repr w (two_p n)) = some (repr w n) := by
  intro n ⟨h1, h2⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  simp only [zwordsize] at h2
  have hk : k < w := by omega
  have hlt : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by decide) hk
  have ht : (repr w (two_p (k : Int))).toNat = 2 ^ k := by
    rw [two_p_nat_cd, repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [is_power2, ht, Nat.log2_two_pow]
  have h0 : 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos k)
  have hand : 2 ^ k &&& (2 ^ k - 1) = 0 := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  simp [hand]

/-! ## Relation between bitwise operations and multiplications / divisions by powers of 2 -/

/-- Left shifts and multiplications by powers of 2. -/

theorem shl_mul_two_p :
    ∀ x y : int w,
    shl x y = mul x (repr w (two_p (unsigned y))) := by
  intro x y
  apply BitVec.eq_of_toNat_eq
  rw [unsigned, two_p_nat_cd, mul, repr, BitVec.ofInt_natCast, BitVec.toNat_mul, BitVec.toNat_ofNat]
  unfold shl; simp only
  split
  · rename_i hge
    have : 2 ^ y.toNat % 2 ^ w = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hge)
    rw [this]; simp [zero]
  · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt
      (Nat.pow_lt_pow_right (by decide) (by omega) : 2 ^ y.toNat < 2 ^ w)]

theorem shl_mul :
    ∀ x y : int w,
    shl x y = mul x (shl one y) := by
  intro x y
  have : shl one y = repr w (two_p (unsigned y)) := by
    rw [shl_mul_two_p, mul_commut, mul_one]
  rw [this]; exact shl_mul_two_p x y

theorem mul_pow2 :
    ∀ (x n logn : int w),
    is_power2 n = some logn →
    mul x n = shl x logn := by
  intro x n logn h
  rw [shl_mul_two_p, ← is_power2_correct n logn h, repr_unsigned]

-- Lean: bits of `shl` (Rocq's `bits_shl`, stated later in Rocq's order).
private theorem bits_shl_cd :
    ∀ (x y : int w) i,
    0 ≤ i ∧ i < zwordsize w →
    testbit (shl x y) i = if i < unsigned y then false else testbit x (i - unsigned y) := by
  intro x y i ⟨h1, h2⟩
  simp only [zwordsize] at h2
  rw [testbit_eq_getLsbD _ _ h1]
  unfold shl; simp only
  split
  · rename_i hge
    rw [if_pos (by simp only [unsigned]; omega)]
    simp [zero]
  · rename_i hlt
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hi : i < unsigned y
    · rw [if_pos hi]; simp only [unsigned] at hi; simp [show i.toNat < y.toNat by omega]
    · rw [if_neg hi, testbit_eq_getLsbD _ _ (by omega)]
      simp only [unsigned] at hi ⊢
      simp only [show i.toNat < w by omega, show ¬ i.toNat < y.toNat by omega, decide_true,
        decide_false, Bool.not_false, Bool.true_and]
      congr 1; omega

theorem shifted_or_is_add :
    ∀ (x y : int w) n,
    0 ≤ n ∧ n < zwordsize w →
    unsigned y < two_p n →
    or (shl x (repr w n)) y = repr w (unsigned x * two_p n + unsigned y) := by
  intro x y n ⟨h1, h2⟩ hy
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  have hk : (k : Int) < (w : Int) := by simpa [zwordsize] using h2
  have hun : unsigned (repr w (k : Int)) = k := unsigned_repr_nat_cd k (by omega)
  rw [two_p_nat_cd] at hy ⊢
  apply same_bits_eq
  intro i ⟨hi1, hi2⟩
  rw [bits_or _ _ _ ⟨hi1, hi2⟩, bits_shl_cd _ _ _ ⟨hi1, hi2⟩, testbit_repr _ _ ⟨hi1, hi2⟩, hun,
    Z.natCast_two_pow]
  have hyb : ∀ j, j ≥ (k : Int) → Z.testbit (unsigned y) j = false := by
    intro j hj
    exact Ztestbit_above k (unsigned y) j ⟨(unsigned_range y).1, by simpa [two_power_nat] using hy⟩ hj
  rw [Z_add_is_or i hi1]
  · rw [Z.testbit_mul_two_pow _ _ _ hi1]
    by_cases hik : i < (k : Int)
    · rw [if_pos hik, if_pos hik]; rfl
    · rw [if_neg hik, if_neg hik, testbit, testbit, hyb i (by omega)]
  · intro j ⟨hj1, hj2⟩
    rw [Z.testbit_mul_two_pow _ _ _ hj1]
    by_cases hjk : j < (k : Int)
    · rw [if_pos hjk]; rfl
    · rw [if_neg hjk, hyb j (by omega)]; simp

/-- Unsigned right shifts and unsigned divisions by powers of 2. -/

theorem shru_div_two_p :
    ∀ x y : int w,
    shru x y = repr w (zdiv (unsigned x) (two_p (unsigned y))) := by
  intro x y
  apply BitVec.eq_of_toNat_eq
  rw [unsigned, unsigned, two_p_nat_cd, zdiv, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _),
    ← Int.natCast_ediv, repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  unfold shru; simp only
  split
  · rename_i hge
    have : x.toNat / 2 ^ y.toNat = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hge))
    rw [this]; simp [zero]
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

theorem divu_pow2 :
    ∀ (x n logn : int w),
    is_power2 n = some logn →
    divu x n = shru x logn := by
  intro x n logn h
  rw [shru_div_two_p, ← is_power2_correct n logn h]; rfl

/-- Signed right shifts and signed divisions by powers of 2. -/

-- Lean: `zero` and `mone` as `repr`.
private theorem repr_zero_cd : repr w 0 = (zero : int w) := by
  have := repr_unsigned (zero : int w); rwa [unsigned_zero] at this

private theorem mone_repr_cd : (mone : int w) = repr w (-1) := by
  have := repr_signed (mone : int w); rw [signed_mone] at this; exact this.symm

theorem shr_div_two_p :
    ∀ x y : int w,
    shr x y = repr w (zdiv (signed x) (two_p (unsigned y))) := by
  intro x y
  rw [unsigned, two_p_nat_cd, zdiv, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)]
  unfold shr; simp only
  split
  · rename_i hge
    have hs := signed_range x
    have hm := half_modulus_modulus (w := w)
    rw [min_signed, max_signed] at hs
    have hp : (2 : Int) ^ w ≤ ((2 ^ y.toNat : Nat) : Int) := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) hge; push_cast; exact_mod_cast this
    have hmw : modulus w = (2 : Int) ^ w := by simp [modulus, two_power_nat]
    split
    · rename_i hneg
      rw [mone_repr_cd]; congr 1
      exact (((Int.ediv_emod_unique (q := -1) (r := signed x + ((2 ^ y.toNat : Nat) : Int))
        (by omega)).mpr ⟨by omega, by omega, by omega⟩).1).symm
    · rename_i hpos
      rw [← repr_zero_cd]; congr 1
      exact (Int.ediv_eq_zero_of_lt (by omega) (by omega)).symm
  · rename_i hlt
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, ← signed]
    show _ = signed (repr w _)
    have hs := signed_range x
    have hP : (1 : Int) ≤ ((2 ^ y.toNat : Nat) : Int) := by
      have := Nat.two_pow_pos y.toNat; omega
    have hh := half_modulus_pos (w := w)
    rw [signed_repr]
    rw [min_signed, max_signed] at hs ⊢
    constructor
    · rw [Int.le_ediv_iff_mul_le (by omega)]
      have : -(half_modulus w) * ((2 ^ y.toNat : Nat) : Int) ≤ -(half_modulus w) * 1 :=
        Int.mul_le_mul_of_nonpos_left (by omega) hP
      omega
    · have : signed x / ((2 ^ y.toNat : Nat) : Int) < half_modulus w := by
        rw [Int.ediv_lt_iff_lt_mul (by omega)]
        have : half_modulus w * 1 ≤ half_modulus w * ((2 ^ y.toNat : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_left hP (by omega)
        omega
      omega

theorem divs_pow2 :
    ∀ (x n logn : int w),
    is_power2 n = some logn →
    divs x n = shrx x logn := by
  intro x n logn h
  have : shl one logn = n := by
    rw [shl_mul_two_p, mul_commut, mul_one, ← is_power2_correct n logn h, repr_unsigned]
  rw [shrx, this]

/-- Unsigned modulus over `2^n` is masking with `2^n-1`. -/

theorem modu_and :
    ∀ (x n logn : int w),
    is_power2 n = some logn →
    modu x n = and x (sub n one) := by
  intro x n logn h
  obtain ⟨hc, hr, -⟩ := is_power2_some_cd h
  generalize n.toNat.log2 = k at hc hr
  have hn0 : unsigned n ≠ 0 := by
    simp only [unsigned, hc]
    have hp : (2 ^ k : Nat) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
    exact_mod_cast hp
  apply BitVec.eq_of_toNat_eq
  unfold modu and sub one
  rw [if_neg (by simpa using hn0)]
  simp only [repr, BitVec.toNat_ofInt, unsigned, zmod, BitVec.toNat_and,
    BitVec.toNat_sub]
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)]
  rw [← Int.natCast_emod]
  have hpLt : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by decide) hr
  have hnpos : 0 < n.toNat := by rw [hc]; exact Nat.two_pow_pos _
  have hnlt : n.toNat < 2 ^ w := by rw [hc]; exact hpLt
  have hrem : x.toNat % n.toNat < 2 ^ w :=
    Nat.lt_trans (Nat.mod_lt _ hnpos) hnlt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hrem)]
  rw [Int.toNat_natCast]
  have hone : (1 : BitVec w).toNat = 1 := by
    rw [show (1 : BitVec w).toNat = 1 % 2 ^ w from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [hone, hc]
  have hmask : (2 ^ w - 1 + 2 ^ k) % 2 ^ w = 2 ^ k - 1 := by
    rw [show 2 ^ w - 1 + 2 ^ k = 2 ^ w + (2 ^ k - 1) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]

/-! ## Properties of `shrx` (signed division by a power of 2) -/

-- Lean: `shl x zero = x` (Rocq's `shl_zero`, stated earlier in Rocq's order).
private theorem shl_zero_cd (x : int w) : shl x zero = x := by
  have := WORDSIZE.wordsize_not_zero (wordsize := w)
  unfold shl zero
  rw [show (0 : BitVec w).toNat = 0 from BitVec.toNat_zero, if_neg (by omega)]
  exact BitVec.shiftLeft_zero x

theorem shrx_zero :
    ∀ x : int w, zwordsize w > 1 → shrx x zero = x := by
  intro x h
  rw [shrx, shl_zero_cd, divs, signed_one h, zquot, Int.tdiv_one]
  exact repr_signed x

-- Lean: `sub` through `unsigned` (Rocq's definition of `sub`).
private theorem sub_unsigned_cd (x y : int w) : sub x y = repr w (unsigned x - unsigned y) := by
  rw [Int.sub_eq_add_neg, repr, BitVec.ofInt_add, BitVec.ofInt_neg, ← repr, ← repr,
    repr_unsigned, repr_unsigned]
  exact BitVec.sub_eq_add_neg x y

-- Lean: the shift amount bound of `shrx_shr` and the facts on `2^(unsigned y)` it gives.
private theorem shrx_amount_cd (y : int w) (h : ltu y (repr w (zwordsize w - 1)) = true) :
    0 ≤ unsigned y ∧ unsigned y < zwordsize w - 1 ∧ 0 < two_p (unsigned y) ∧
    two_p (unsigned y) < half_modulus w ∧ shl one y = repr w (two_p (unsigned y)) := by
  have hw := wordsize_pos (w := w)
  have hu := unsigned_range y
  have hm := wordsize_max_unsigned (w := w)
  simp only [ltu, decide_eq_true_eq] at h
  rw [unsigned_repr _ ⟨by omega, by omega⟩] at h
  refine ⟨hu.1, h, ?_, ?_, ?_⟩
  · rw [unsigned, two_p_nat_cd]; have := Nat.two_pow_pos y.toNat; omega
  · rw [unsigned, two_p_nat_cd, half_modulus_eq_pow]
    simp only [unsigned, zwordsize] at h
    have : 2 ^ y.toNat < 2 ^ (w - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact_mod_cast this
  · rw [shl_mul_two_p, mul_commut, mul_one]

theorem shrx_shr :
    ∀ x y : int w,
    ltu y (repr w (zwordsize w - 1)) = true →
    shrx x y = shr (if lt x zero then add x (sub (shl one y) one) else x) y := by
  intro x y h
  obtain ⟨hy0, hy1, hp0, hph, hshl⟩ := shrx_amount_cd y h
  have hm := half_modulus_modulus (w := w)
  have hs := signed_range x
  rw [min_signed, max_signed] at hs
  have hsshl : signed (shl one y) = two_p (unsigned y) := by
    rw [hshl, signed_repr]; rw [min_signed, max_signed]; omega
  rw [shr_div_two_p, shrx, divs, hsshl, Zquot_Zdiv _ _ hp0]
  have hone : signed (one : int w) = 1 := signed_one (by omega)
  simp only [lt, signed_zero, decide_eq_true_eq]
  split
  · rename_i hneg
    have hsub : signed (sub (shl one y) one) = two_p (unsigned y) - 1 := by
      rw [sub_signed, hsshl, hone, signed_repr]; rw [min_signed, max_signed]; omega
    rw [add_signed, hsub, signed_repr]
    · congr 2; omega
    · rw [min_signed, max_signed]; omega
  · rfl

-- Lean: Rocq's `shr_lt_zero` (stated earlier in Rocq's order).
private theorem shr_lt_zero_cd (x : int w) :
    shr x (repr w (zwordsize w - 1)) = if lt x zero then mone else zero := by
  have hw := wordsize_pos (w := w)
  have hm := wordsize_max_unsigned (w := w)
  have hs := signed_range x
  have hh := half_modulus_power (w := w)
  rw [min_signed, max_signed] at hs
  rw [shr_div_two_p, unsigned_repr _ ⟨by omega, by omega⟩, ← hh]
  have hp := half_modulus_pos (w := w)
  simp only [lt, signed_zero, decide_eq_true_eq, zdiv,
    Int.fdiv_eq_ediv_of_nonneg _ (show 0 ≤ half_modulus w by omega)]
  split
  · rw [mone_repr_cd]; congr 1
    exact ((Int.ediv_emod_unique (q := -1) (r := signed x + half_modulus w)
      (by omega)).mpr ⟨by omega, by omega, by omega⟩).1
  · rw [← repr_zero_cd]; congr 1
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

theorem shrx_shr_2 :
    ∀ x y : int w,
    ltu y (repr w (zwordsize w - 1)) = true →
    shrx x y = shr (add x (shru (shr x (repr w (zwordsize w - 1))) (sub (iwordsize w) y))) y := by
  intro x y h
  rw [shrx_shr x y h, shr_lt_zero_cd]
  congr 1
  split
  · obtain ⟨hy0, hy1, hp0, hph, hshl⟩ := shrx_amount_cd y h
    have hw := wordsize_pos (w := w)
    have hmx := wordsize_max_unsigned (w := w)
    congr 1
    have hsub : unsigned (sub (iwordsize w) y) = zwordsize w - unsigned y := by
      rw [sub_unsigned_cd, unsigned_repr_wordsize, unsigned_repr _ ⟨by omega, by omega⟩]
    rw [shru_div_two_p, hsub, unsigned_mone, hshl, sub_unsigned_cd, unsigned_one,
      unsigned_repr _ ⟨by omega, by simp only [max_unsigned]; have := half_modulus_modulus (w := w); omega⟩]
    congr 1
    -- `(2^w - 1) / 2^(w - u) = 2^u - 1`
    obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le hy0
    rw [hu, two_p_nat_cd]
    have hwu : zwordsize w - (u : Int) = ((w - u : Nat) : Int) := by
      simp only [zwordsize] at hy1 ⊢; omega
    rw [hwu, two_p_nat_cd, modulus_eq_pow, zdiv, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)]
    have hsplit : 2 ^ w = 2 ^ u * 2 ^ (w - u) := by
      rw [← Nat.pow_add]; congr 1; simp only [zwordsize] at hy1; omega
    have hsplitI : ((2 ^ w : Nat) : Int) = ((2 ^ u : Nat) : Int) * ((2 ^ (w - u) : Nat) : Int) := by
      rw [hsplit, Int.natCast_mul]
    have h2 : (0 : Int) < ((2 ^ (w - u) : Nat) : Int) := by have := Nat.two_pow_pos (w - u); omega
    have h1 : (0 : Int) < ((2 ^ u : Nat) : Int) := by have := Nat.two_pow_pos u; omega
    rw [hsplitI]
    exact ((Int.ediv_emod_unique (a := ((2 ^ u : Nat) : Int) * ((2 ^ (w - u) : Nat) : Int) - 1)
      (q := ((2 ^ u : Nat) : Int) - 1)
      (r := ((2 ^ (w - u) : Nat) : Int) - 1) h2).mpr
      ⟨by rw [Int.mul_sub, Int.mul_one, Int.mul_comm ((2 ^ (w - u) : Nat) : Int)]; omega,
        by omega, by omega⟩).1.symm
  · have : shru (zero : int w) (sub (iwordsize w) y) = zero := by
      rw [shru_div_two_p, unsigned_zero]; simp [zdiv, repr_zero_cd]
    rw [this, add_zero]

theorem shrx_carry :
    ∀ x y : int w,
    ltu y (repr w (zwordsize w - 1)) = true →
    shrx x y = add (shr x y) (shr_carry x y) := by
  intro x y h
  obtain ⟨hy0, hy1, hp0, hph, hshl⟩ := shrx_amount_cd y h
  have hm := half_modulus_modulus (w := w)
  have hs := signed_range x
  rw [min_signed, max_signed] at hs
  have hsshl : signed (shl one y) = two_p (unsigned y) := by
    rw [hshl, signed_repr]; rw [min_signed, max_signed]; omega
  have hPmax : two_p (unsigned y) ≤ max_unsigned w := by simp only [max_unsigned]; omega
  have hmod : and x (sub (shl one y) one) = repr w (zmod (unsigned x) (two_p (unsigned y))) := by
    rw [hshl, ← modu_and x (repr w (two_p (unsigned y))) y
      (by rw [is_power2_two_p _ ⟨hy0, by omega⟩, repr_unsigned])]
    have hu : unsigned (repr w (two_p (unsigned y))) = two_p (unsigned y) :=
      unsigned_repr _ ⟨by omega, hPmax⟩
    simp only [modu, hu]
    rw [if_neg (by simp; omega)]
  rw [shrx, divs, hsshl, Zquot_Zdiv _ _ hp0, shr_carry, hmod, shr_div_two_p]
  simp only [lt, signed_zero]
  split
  · rename_i hneg
    have hdvd : two_p (unsigned y) ∣ modulus w := by
      rw [unsigned, two_p_nat_cd, modulus_eq_pow]
      simp only [unsigned, zwordsize] at hy1
      exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega))
    have hzm : zmod (unsigned x) (two_p (unsigned y)) = zmod (signed x) (two_p (unsigned y)) :=
      eqmod_mod_eq _ hp0 _ _ (eqmod_divides _ _ _ _ (eqm_sym _ _ (eqm_signed_unsigned x)) hdvd)
    have hzr : 0 ≤ zmod (unsigned x) (two_p (unsigned y)) ∧
        zmod (unsigned x) (two_p (unsigned y)) < two_p (unsigned y) := by
      rw [zmod, Int.fmod_eq_emod_of_nonneg _ (by omega)]
      exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp0⟩
    rw [show signed x + two_p (unsigned y) - 1 = signed x + (two_p (unsigned y) - 1) by omega,
      Zdiv_shift _ _ hp0, ← hzm]
    by_cases hz : zmod (unsigned x) (two_p (unsigned y)) = 0
    · rw [if_pos hz, hz, repr_zero_cd, eq_true]
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      rw [add_zero]
    · rw [if_neg hz]
      have hne : eq (repr w (zmod (unsigned x) (two_p (unsigned y)))) zero = false := by
        apply eq_false; intro he
        have := congrArg unsigned he
        rw [unsigned_repr _ ⟨hzr.1, by omega⟩, unsigned_zero] at this
        exact hz this
      rw [hne, decide_eq_true hneg]
      simp only [Bool.not_false, Bool.and_true, ↓reduceIte]
      have hone : repr w 1 = (one : int w) := by
        have := repr_unsigned (one : int w); rwa [unsigned_one] at this
      rw [repr, BitVec.ofInt_add, ← repr, ← repr, hone]; rfl
  · rename_i hpos
    rw [decide_eq_false hpos]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [add_zero]

/-- Connections between `shr` and `shru`. -/

theorem shr_shru_positive :
    ∀ x y : int w,
    signed x ≥ 0 →
    shr x y = shru x y := by
  intro x y h
  rw [shr_div_two_p, shru_div_two_p, signed_eq_unsigned _ ((signed_positive x).mp h)]

theorem and_positive :
    ∀ x y : int w, signed y ≥ 0 → signed (and x y) ≥ 0 := by
  intro x y h
  rw [signed_positive] at h ⊢
  have : unsigned (and x y) ≤ unsigned y := by
    simp only [unsigned, and, BitVec.toNat_and]
    exact_mod_cast Nat.and_le_right
  omega

theorem shr_and_is_shru_and :
    ∀ x y z : int w,
    lt y zero = false → shr (and x y) z = shru (and x y) z := by
  intro x y z h
  apply shr_shru_positive; apply and_positive
  simp only [lt, signed_zero, decide_eq_false_iff_not] at h; omega

/-! ## Properties of `mulhu` (upper bits of unsigned multiplication) -/

theorem mulhu_zero :
    ∀ x : int w, mulhu x zero = zero := by
  intro x; rw [mulhu, unsigned_zero, Int.mul_zero]; simp [zdiv, repr_zero_cd]

theorem mulhu_one :
    ∀ x : int w, mulhu x one = zero := by
  intro x
  have hu := unsigned_range x
  rw [mulhu, unsigned_one, Int.mul_one, zdiv, Int.fdiv_eq_ediv_of_nonneg _ (by omega),
    Int.ediv_eq_zero_of_lt hu.1 hu.2, repr_zero_cd]

theorem mulhu_commut :
    ∀ x y : int w, mulhu x y = mulhu y x := by
  intro x y; rw [mulhu, mulhu, Int.mul_comm]

/-! ## Properties of `mulhs` (upper bits of signed multiplication) -/

theorem mulhs_zero :
    ∀ x : int w, mulhs x zero = zero := by
  intro x; rw [mulhs, signed_zero, Int.mul_zero]; simp [zdiv, repr_zero_cd]

theorem mulhs_commut :
    ∀ x y : int w, mulhs x y = mulhs y x := by
  intro x y; rw [mulhs, mulhs, Int.mul_comm]

/-! ## Properties of integer zero extension and sign extension. -/

-- Lean: Rocq's definitions of `zero_ext` and `sign_ext` (the port computes them with `zmod`).
private theorem zero_ext_rocq_cd (n : Int) (x : int w) :
    zero_ext n x = repr w (Zzero_ext n (unsigned x)) := by
  unfold zero_ext
  split
  · rename_i hn
    rw [Zzero_ext, Ziter_base _ _ _ hn]; exact repr_zero_cd.symm
  · rename_i hn
    rw [Zzero_ext_mod _ _ (by omega)]
    congr 2
    unfold two_p; rw [if_neg (by omega)]; simp [two_power_nat]

private theorem sign_ext_rocq_cd (n : Int) (x : int w) :
    sign_ext n x = repr w (Zsign_ext n (unsigned x)) := by
  unfold sign_ext
  split
  · rename_i hn
    rw [Zsign_ext, Ziter_base _ _ _ (by omega)]
    have : decide (0 < n) = false := by simp; omega
    simp only [this, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact repr_zero_cd.symm
  · rename_i hn
    simp only
    rw [Zsign_ext_zero_ext _ (by omega), Zzero_ext_mod _ _ (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
    have htp : two_p n = two_power_nat (k + 1) := by
      unfold two_p; rw [if_neg (by omega), hk]; simp [two_power_nat]
    have hpow : two_power_nat (k + 1) = 2 * two_power_nat k := by
      simp [two_power_nat, Int.pow_succ, Int.mul_comm]
    have hpos : 0 < two_power_nat k := Int.pow_pos (by decide)
    have hdiv : zdiv (two_power_nat (k + 1)) 2 = two_power_nat k := by
      rw [hpow, zdiv, Int.fdiv_eq_ediv_of_nonneg _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    rw [hk, htp, hdiv]
    have hv : 0 ≤ zmod (unsigned x) (two_power_nat (k + 1)) ∧
        zmod (unsigned x) (two_power_nat (k + 1)) < two_power_nat (k + 1) := by
      rw [zmod, Int.fmod_eq_emod_of_nonneg _ (by omega)]
      exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hb : Z.testbit (unsigned x) (n - 1) =
        Z.testbit (zmod (unsigned x) (two_power_nat (k + 1))) (k : Int) := by
      have := Ztestbit_mod_two_p n (unsigned x) (n - 1) (by omega) (by omega)
      rw [if_pos (by omega), htp] at this
      rw [← this]; congr 1; omega
    rw [hb, Zsign_bit k _ hv]
    by_cases hlt : zmod (unsigned x) (two_power_nat (k + 1)) < two_power_nat k
    · rw [if_pos hlt, if_neg (by omega)]; simp
    · rw [if_neg hlt, if_pos (by omega)]; simp

theorem bits_zero_ext :
    ∀ n (x : int w) i, 0 ≤ i →
    testbit (zero_ext n x) i = if i < n then testbit x i else false := by
  intro n x i hi
  rw [zero_ext_rocq_cd]
  by_cases hw : i < zwordsize w
  · rw [testbit_repr _ _ ⟨hi, hw⟩, Zzero_ext_spec _ _ _ hi]; rfl
  · rw [bits_above _ _ (by omega), bits_above x i (by omega)]; split <;> rfl

theorem bits_sign_ext :
    ∀ n (x : int w) i, 0 ≤ i ∧ i < zwordsize w →
    testbit (sign_ext n x) i = testbit x (if i < n then i else n - 1) := by
  intro n x i hi
  rw [sign_ext_rocq_cd, testbit_repr _ _ hi]; exact Zsign_ext_spec _ _ _ hi.1

-- Rocq: #[global] Hint Rewrite bits_zero_ext bits_sign_ext: ints.

theorem zero_ext_above :
    ∀ n (x : int w), n ≥ zwordsize w → zero_ext n x = x := by
  intro n x h; apply same_bits_eq; intro i ⟨hi1, hi2⟩
  rw [bits_zero_ext _ _ _ hi1, if_pos (by omega)]

theorem zero_ext_below :
    ∀ n (x : int w), n ≤ 0 → zero_ext n x = zero := by
  intro n x h; apply same_bits_eq; intro i ⟨hi1, hi2⟩
  rw [bits_zero_ext _ _ _ hi1, if_neg (by omega), bits_zero]

theorem sign_ext_above :
    ∀ n (x : int w), n ≥ zwordsize w → sign_ext n x = x := by
  intro n x h; apply same_bits_eq; intro i ⟨hi1, hi2⟩
  rw [bits_sign_ext _ _ _ ⟨hi1, hi2⟩, if_pos (by omega)]

theorem sign_ext_below :
    ∀ n (x : int w), n ≤ 0 → sign_ext n x = zero := by
  intro n x h; apply same_bits_eq; intro i ⟨hi1, hi2⟩
  rw [bits_sign_ext _ _ _ ⟨hi1, hi2⟩, if_neg (by omega), bits_zero, bits_below _ _ (by omega)]

theorem zero_ext_and :
    ∀ n (x : int w), 0 ≤ n → zero_ext n x = and x (repr w (two_p n - 1)) := by
  intro n x hn; apply same_bits_eq; intro i ⟨hi1, hi2⟩
  rw [bits_zero_ext _ _ _ hi1, bits_and _ _ _ ⟨hi1, hi2⟩, testbit_repr _ _ ⟨hi1, hi2⟩,
    Ztestbit_two_p_m1 _ _ hn hi1]
  by_cases h : i < n <;> simp [h]

theorem zero_ext_mod :
    ∀ n (x : int w), 0 ≤ n ∧ n < zwordsize w →
    unsigned (zero_ext n x) = zmod (unsigned x) (two_p n) := by
  intro n x ⟨h1, h2⟩
  have hr := two_p_range (w := w) n ⟨h1, h2⟩
  have hp : 0 < two_p n := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    rw [two_p_nat_cd]; have := Nat.two_pow_pos k; omega
  rw [zero_ext_rocq_cd, Zzero_ext_mod _ _ h1]
  have : 0 ≤ zmod (unsigned x) (two_p n) ∧ zmod (unsigned x) (two_p n) < two_p n := by
    rw [zmod, Int.fmod_eq_emod_of_nonneg _ (by omega)]
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩
  exact unsigned_repr _ ⟨this.1, by omega⟩

-- Lean: the bits of `zero_ext`/`sign_ext` at every index, and a closing tactic for the bit-level
-- case analyses (Rocq's `bit_solve`).
private theorem tb_zero_ext_cd (n : Int) (x : int w) (i : Int) :
    testbit (zero_ext n x) i = if i < n then testbit x i else false := by
  by_cases hi : 0 ≤ i
  · exact bits_zero_ext n x i hi
  · rw [bits_below _ _ (by omega), bits_below x i (by omega)]; split <;> rfl

private theorem tb_sign_ext_cd (n : Int) (x : int w) (i : Int) :
    testbit (sign_ext n x) i =
      if 0 ≤ i ∧ i < zwordsize w then testbit x (if i < n then i else n - 1) else false := by
  split
  · rename_i hi; exact bits_sign_ext n x i hi
  · rename_i hi
    by_cases h0 : 0 ≤ i
    · exact bits_above _ _ (by omega)
    · exact bits_below _ _ (by omega)

local macro "bit_close_cd" : tactic =>
  `(tactic| first
    | rfl
    | (exfalso; omega)
    | (congr 1; omega)
    | exact bits_below _ _ (by omega)
    | exact (bits_below _ _ (by omega)).symm
    | exact bits_above _ _ (by omega)
    | exact (bits_above _ _ (by omega)).symm)

theorem zero_ext_widen :
    ∀ (x : int w) n n', 0 ≤ n ∧ n ≤ n' →
    zero_ext n' (zero_ext n x) = zero_ext n x := by
  intro x n n' ⟨h1, h2⟩; apply same_bits_eq; intro i ⟨hi1, hi2⟩
  simp only [tb_zero_ext_cd]
  repeat' split
  all_goals bit_close_cd

theorem sign_ext_widen :
    ∀ (x : int w) n n', 0 < n ∧ n ≤ n' →
    sign_ext n' (sign_ext n x) = sign_ext n x := by
  intro x n n' ⟨h1, h2⟩
  by_cases hn' : n' < zwordsize w
  · apply same_bits_eq; intro i ⟨hi1, hi2⟩
    simp only [tb_sign_ext_cd]
    repeat' split
    all_goals bit_close_cd
  · exact sign_ext_above _ _ (by omega)

theorem sign_zero_ext_widen :
    ∀ (x : int w) n n', 0 ≤ n ∧ n < n' →
    sign_ext n' (zero_ext n x) = zero_ext n x := by
  intro x n n' ⟨h1, h2⟩
  by_cases hn' : n' < zwordsize w
  · apply same_bits_eq; intro i ⟨hi1, hi2⟩
    simp only [tb_sign_ext_cd, tb_zero_ext_cd]
    repeat' split
    all_goals bit_close_cd
  · exact sign_ext_above _ _ (by omega)

theorem zero_ext_narrow :
    ∀ (x : int w) n n', 0 ≤ n ∧ n ≤ n' →
    zero_ext n (zero_ext n' x) = zero_ext n x := by
  intro x n n' ⟨h1, h2⟩; apply same_bits_eq; intro i ⟨hi1, hi2⟩
  simp only [tb_zero_ext_cd]
  repeat' split
  all_goals bit_close_cd

theorem sign_ext_narrow :
    ∀ (x : int w) n n', 0 < n ∧ n ≤ n' →
    sign_ext n (sign_ext n' x) = sign_ext n x := by
  intro x n n' ⟨h1, h2⟩
  by_cases hn : n < zwordsize w
  · apply same_bits_eq; intro i ⟨hi1, hi2⟩
    simp only [tb_sign_ext_cd]
    repeat' split
    all_goals bit_close_cd
  · rw [sign_ext_above n' x (by omega)]

theorem zero_sign_ext_narrow :
    ∀ (x : int w) n n', 0 < n ∧ n ≤ n' →
    zero_ext n (sign_ext n' x) = zero_ext n x := by
  intro x n n' ⟨h1, h2⟩
  by_cases hn' : n' < zwordsize w
  · apply same_bits_eq; intro i ⟨hi1, hi2⟩
    simp only [tb_sign_ext_cd, tb_zero_ext_cd]
    repeat' split
    all_goals bit_close_cd
  · rw [sign_ext_above _ _ (by omega)]

theorem zero_ext_idem :
    ∀ n (x : int w), 0 ≤ n → zero_ext n (zero_ext n x) = zero_ext n x := by
  intro n x h; exact zero_ext_widen x n n ⟨h, Int.le_refl n⟩

theorem sign_ext_idem :
    ∀ n (x : int w), 0 < n → sign_ext n (sign_ext n x) = sign_ext n x := by
  intro n x h; exact sign_ext_widen x n n ⟨h, Int.le_refl n⟩

theorem sign_ext_zero_ext :
    ∀ n (x : int w), 0 < n → sign_ext n (zero_ext n x) = sign_ext n x := by
  intro n x h
  by_cases hn : n < zwordsize w
  · apply same_bits_eq; intro i ⟨hi1, hi2⟩
    simp only [tb_sign_ext_cd, tb_zero_ext_cd]
    repeat' split
    all_goals bit_close_cd
  · rw [zero_ext_above _ _ (by omega)]

theorem zero_ext_sign_ext :
    ∀ n (x : int w), 0 < n → zero_ext n (sign_ext n x) = zero_ext n x := by
  intro n x h; exact zero_sign_ext_narrow x n n ⟨h, Int.le_refl n⟩

theorem sign_ext_equal_if_zero_equal :
    ∀ n (x y : int w), 0 < n →
    zero_ext n x = zero_ext n y →
    sign_ext n x = sign_ext n y := by
  intro n x y h e
  rw [← sign_ext_zero_ext n x h, ← sign_ext_zero_ext n y h, e]

-- Lean: Rocq's `ltu_iwordsize_inv`, `bits_shru`, `bits_shr`, `shru_zero`, `shr_zero` (ranges not
-- available here), and total forms of the shift bit lemmas for the bit-level case analyses.
private theorem ltu_iwordsize_inv_cd (y : int w) (h : ltu y (iwordsize w) = true) :
    0 ≤ unsigned y ∧ unsigned y < zwordsize w := by
  have h' : unsigned y < unsigned (iwordsize w) := by simpa [ltu] using h
  rw [unsigned_repr_wordsize] at h'
  exact ⟨(unsigned_range y).1, h'⟩

private theorem tb_shl_cd (x y : int w) (i : Int) :
    testbit (shl x y) i =
      if 0 ≤ i ∧ i < zwordsize w then
        (if i < unsigned y then false else testbit x (i - unsigned y))
      else false := by
  split
  · rename_i hi; exact bits_shl_cd x y i hi
  · rename_i hi
    by_cases h0 : 0 ≤ i
    · exact bits_above _ _ (by omega)
    · exact bits_below _ _ (by omega)

private theorem bits_shru_cd (x y : int w) (i : Int) (hi : 0 ≤ i ∧ i < zwordsize w) :
    testbit (shru x y) i =
      if i + unsigned y < zwordsize w then testbit x (i + unsigned y) else false := by
  obtain ⟨h1, h2⟩ := hi
  have hz : zwordsize w = (w : Int) := rfl
  have hy := (unsigned_range y).1
  have huy : unsigned y = (y.toNat : Int) := rfl
  rw [testbit_eq_getLsbD _ _ h1]
  unfold shru; simp only
  by_cases hge : y.toNat ≥ w
  · rw [if_pos hge, if_neg (by omega)]; simp [zero]
  · rw [if_neg hge, BitVec.getLsbD_ushiftRight]
    by_cases hc : i + unsigned y < zwordsize w
    · rw [if_pos hc, testbit_eq_getLsbD _ _ (by omega)]; congr 1; omega
    · rw [if_neg hc]; exact BitVec.getLsbD_of_ge _ _ (by omega)

private theorem tb_shru_cd (x y : int w) (i : Int) :
    testbit (shru x y) i =
      if 0 ≤ i ∧ i < zwordsize w then
        (if i + unsigned y < zwordsize w then testbit x (i + unsigned y) else false)
      else false := by
  split
  · rename_i hi; exact bits_shru_cd x y i hi
  · rename_i hi
    by_cases h0 : 0 ≤ i
    · exact bits_above _ _ (by omega)
    · exact bits_below _ _ (by omega)

private theorem bits_shr_cd (x y : int w) (i : Int) (hi : 0 ≤ i ∧ i < zwordsize w) :
    testbit (shr x y) i =
      testbit x (if i + unsigned y < zwordsize w then i + unsigned y else zwordsize w - 1) := by
  obtain ⟨h1, h2⟩ := hi
  have hz : zwordsize w = (w : Int) := rfl
  have hw := wordsize_pos (w := w)
  have hy := (unsigned_range y).1
  have huy : unsigned y = (y.toNat : Int) := rfl
  unfold shr; simp only
  by_cases hge : y.toNat ≥ w
  · rw [if_pos hge, if_neg (show ¬ (i + unsigned y < zwordsize w) by omega), sign_bit_of_unsigned]
    have hs := signed_def x
    have hr := unsigned_range x
    by_cases hlt : unsigned x < half_modulus w
    · rw [if_pos hlt] at hs
      rw [if_pos hlt, if_neg (show ¬ signed x < 0 by omega), bits_zero]
    · rw [if_neg hlt] at hs
      rw [if_neg hlt, if_pos (show signed x < 0 by omega), bits_mone _ ⟨h1, h2⟩]
  · rw [if_neg hge, testbit_eq_getLsbD _ _ h1, BitVec.getLsbD_sshiftRight]
    simp only [show ¬ (w ≤ i.toNat) by omega, decide_false, Bool.not_false, Bool.true_and]
    by_cases hc : i + unsigned y < zwordsize w
    · rw [if_pos hc, if_pos (show y.toNat + i.toNat < w by omega),
        testbit_eq_getLsbD _ _ (by omega)]
      congr 1; omega
    · rw [if_neg hc, if_neg (show ¬ (y.toNat + i.toNat < w) by omega),
        testbit_eq_getLsbD _ _ (by omega), BitVec.msb_eq_getLsbD_last]
      congr 1; omega

private theorem tb_shr_cd (x y : int w) (i : Int) :
    testbit (shr x y) i =
      if 0 ≤ i ∧ i < zwordsize w then
        testbit x (if i + unsigned y < zwordsize w then i + unsigned y else zwordsize w - 1)
      else false := by
  split
  · rename_i hi; exact bits_shr_cd x y i hi
  · rename_i hi
    by_cases h0 : 0 ≤ i
    · exact bits_above _ _ (by omega)
    · exact bits_below _ _ (by omega)

private theorem shru_zero_cd (x : int w) : shru x zero = x := by
  apply same_bits_eq; intro i hi
  rw [bits_shru_cd _ _ _ hi, unsigned_zero, Int.add_zero, if_pos hi.2]

private theorem shr_zero_cd (x : int w) : shr x zero = x := by
  apply same_bits_eq; intro i hi
  rw [bits_shr_cd _ _ _ hi, unsigned_zero, Int.add_zero, if_pos hi.2]

private theorem unsigned_sub_cd (y z : int w) (h1 : 0 ≤ unsigned y - unsigned z)
    (h2 : unsigned y - unsigned z < zwordsize w) :
    unsigned (sub y z) = unsigned y - unsigned z := by
  rw [sub_unsigned_cd, unsigned_repr]
  have := wordsize_max_unsigned (w := w); omega

theorem shru_shl :
    ∀ (x y z : int w), ltu y (iwordsize w) = true → ltu z (iwordsize w) = true →
    shru (shl x y) z =
      if ltu z y then shl (zero_ext (zwordsize w - unsigned y) x) (sub y z)
      else zero_ext (zwordsize w - unsigned z) (shru x (sub z y)) := by
  intro x y z hy hz
  obtain ⟨hy1, hy2⟩ := ltu_iwordsize_inv_cd y hy
  obtain ⟨hz1, hz2⟩ := ltu_iwordsize_inv_cd z hz
  by_cases hc : unsigned z < unsigned y
  · rw [if_pos (by simp [ltu, hc])]
    have hA := unsigned_sub_cd y z (by omega) (by omega)
    apply same_bits_eq; intro i ⟨hi1, hi2⟩
    simp only [tb_shru_cd, tb_shl_cd, tb_zero_ext_cd, hA]
    repeat' split
    all_goals bit_close_cd
  · rw [if_neg (by simp [ltu, hc])]
    have hA := unsigned_sub_cd z y (by omega) (by omega)
    apply same_bits_eq; intro i ⟨hi1, hi2⟩
    simp only [tb_shru_cd, tb_shl_cd, tb_zero_ext_cd, hA]
    repeat' split
    all_goals bit_close_cd

theorem zero_ext_shru_shl :
    ∀ n (x : int w),
    0 < n ∧ n < zwordsize w →
    let y := repr w (zwordsize w - n);
    zero_ext n x = shru (shl x y) y := by
  intro n x ⟨h1, h2⟩ y
  have hA : unsigned y = zwordsize w - n := by
    have := wordsize_max_unsigned (w := w)
    exact unsigned_repr _ ⟨by omega, by omega⟩
  have hB : ltu y (iwordsize w) = true := by
    simp only [ltu, hA, unsigned_repr_wordsize, decide_eq_true_eq]; omega
  rw [shru_shl x y y hB hB, if_neg (by simp [ltu]), sub_idem, shru_zero_cd, hA]
  congr 1; omega

theorem shr_shl :
    ∀ (x y z : int w), ltu y (iwordsize w) = true → ltu z (iwordsize w) = true →
    shr (shl x y) z =
      if ltu z y then shl (sign_ext (zwordsize w - unsigned y) x) (sub y z)
      else sign_ext (zwordsize w - unsigned z) (shr x (sub z y)) := by
  intro x y z hy hz
  obtain ⟨hy1, hy2⟩ := ltu_iwordsize_inv_cd y hy
  obtain ⟨hz1, hz2⟩ := ltu_iwordsize_inv_cd z hz
  by_cases hc : unsigned z < unsigned y
  · rw [if_pos (by simp [ltu, hc])]
    have hA := unsigned_sub_cd y z (by omega) (by omega)
    apply same_bits_eq; intro i ⟨hi1, hi2⟩
    simp only [tb_shr_cd, tb_shl_cd, tb_sign_ext_cd, hA]
    repeat' split
    all_goals bit_close_cd
  · rw [if_neg (by simp [ltu, hc])]
    have hA := unsigned_sub_cd z y (by omega) (by omega)
    apply same_bits_eq; intro i ⟨hi1, hi2⟩
    simp only [tb_shr_cd, tb_shl_cd, tb_sign_ext_cd, hA]
    repeat' split
    all_goals bit_close_cd

theorem sign_ext_shr_shl :
    ∀ n (x : int w),
    0 < n ∧ n ≤ zwordsize w →
    let y := repr w (zwordsize w - n);
    sign_ext n x = shr (shl x y) y := by
  intro n x ⟨h1, h2⟩ y
  have hA : unsigned y = zwordsize w - n := by
    have := wordsize_max_unsigned (w := w)
    exact unsigned_repr _ ⟨by omega, by omega⟩
  have hB : ltu y (iwordsize w) = true := by
    simp only [ltu, hA, unsigned_repr_wordsize, decide_eq_true_eq]; omega
  rw [shr_shl x y y hB hB, if_neg (by simp [ltu]), sub_idem, shr_zero_cd, hA]
  congr 1; omega

/-- `zero_ext n x` is the unique integer congruent to `x` modulo `2^n`
    in the range `0...2^n-1`. -/

theorem zero_ext_range :
    ∀ n (x : int w), 0 ≤ n ∧ n < zwordsize w →
    0 ≤ unsigned (zero_ext n x) ∧ unsigned (zero_ext n x) < two_p n := by
  intro n x ⟨h1, h2⟩
  have hp : 0 < two_p n := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    rw [two_p_nat_cd]; have := Nat.two_pow_pos k; omega
  rw [zero_ext_mod _ _ ⟨h1, h2⟩, zmod, Int.fmod_eq_emod_of_nonneg _ (by omega)]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩

theorem eqmod_zero_ext :
    ∀ n (x : int w), 0 ≤ n ∧ n < zwordsize w →
    eqmod (two_p n) (unsigned (zero_ext n x)) (unsigned x) := by
  intro n x ⟨h1, h2⟩
  have hp : 0 < two_p n := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    rw [two_p_nat_cd]; have := Nat.two_pow_pos k; omega
  rw [zero_ext_mod _ _ ⟨h1, h2⟩]
  exact eqmod_sym _ _ _ (eqmod_mod _ hp _)

/-- `sign_ext n x` is the unique integer congruent to `x` modulo `2^n`
    in the range `-2^(n-1)...2^(n-1) - 1`. -/

theorem sign_ext_range :
    ∀ n (x : int w), 0 < n ∧ n < zwordsize w →
    -two_p (n - 1) ≤ signed (sign_ext n x) ∧ signed (sign_ext n x) < two_p (n - 1) := by
  intro n x ⟨h1, h2⟩
  have hr := Zsign_ext_range n (unsigned x) h1
  have hle : two_p (n - 1) ≤ half_modulus w := by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n - 1 by omega)
    rw [hk, two_p_nat_cd, half_modulus_eq_pow]
    have : 2 ^ k ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by simp [zwordsize] at h2; omega)
    omega
  rw [sign_ext_rocq_cd, signed_repr _ ⟨by simp only [min_signed]; omega,
    by simp only [max_signed]; omega⟩]
  exact hr

-- Lean: `two_p n` divides the modulus when `0 ≤ n ≤ zwordsize`.
private theorem two_p_dvd_modulus_cd (n : Int) (h1 : 0 ≤ n) (h2 : n ≤ zwordsize w) :
    two_p n ∣ modulus w := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  rw [two_p_nat_cd, modulus_eq_pow]
  exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by simp [zwordsize] at h2; omega))

theorem eqmod_sign_ext' :
    ∀ n (x : int w), 0 < n ∧ n < zwordsize w →
    eqmod (two_p n) (unsigned (sign_ext n x)) (unsigned x) := by
  intro n x ⟨h1, h2⟩
  rw [sign_ext_rocq_cd]
  apply eqmod_trans _ _ (Zsign_ext n (unsigned x)) _ _ (eqmod_Zsign_ext n _ (by omega))
  exact eqmod_divides _ _ _ _ (eqmod_sym _ _ _ (eqm_unsigned_repr _))
    (two_p_dvd_modulus_cd n (by omega) (by omega))

theorem eqmod_sign_ext :
    ∀ n (x : int w), 0 < n ∧ n < zwordsize w →
    eqmod (two_p n) (signed (sign_ext n x)) (unsigned x) := by
  intro n x h
  apply eqmod_trans _ _ (unsigned (sign_ext n x)) _ ?_ (eqmod_sign_ext' n x h)
  exact eqmod_divides _ _ _ _ (eqm_signed_unsigned _)
    (two_p_dvd_modulus_cd n (by omega) (by omega))

/-- Combinations of shifts and zero/sign extensions -/

theorem shl_zero_ext :
    ∀ n (m x : int w), 0 ≤ n →
    shl (zero_ext n x) m = zero_ext (n + unsigned m) (shl x m) := by
  intro n m x hn
  have := unsigned_range m
  apply same_bits_eq; intro i ⟨hi1, hi2⟩
  simp only [tb_shl_cd, tb_zero_ext_cd]
  repeat' split
  all_goals bit_close_cd

theorem shl_sign_ext :
    ∀ n (m x : int w), 0 < n →
    shl (sign_ext n x) m = sign_ext (n + unsigned m) (shl x m) := by
  intro n m x hn
  have := unsigned_range m
  apply same_bits_eq; intro i ⟨hi1, hi2⟩
  simp only [tb_shl_cd, tb_sign_ext_cd]
  repeat' split
  all_goals bit_close_cd

theorem shru_zero_ext :
    ∀ n (m x : int w), 0 ≤ n →
    shru (zero_ext (n + unsigned m) x) m = zero_ext n (shru x m) := by
  intro n m x hn
  have := unsigned_range m
  apply same_bits_eq; intro i ⟨hi1, hi2⟩
  simp only [tb_shru_cd, tb_zero_ext_cd]
  repeat' split
  all_goals bit_close_cd

theorem shru_zero_ext_0 :
    ∀ n (m x : int w), n ≤ unsigned m →
    shru (zero_ext n x) m = zero := by
  intro n m x hn
  have := unsigned_range m
  apply same_bits_eq; intro i ⟨hi1, hi2⟩
  simp only [tb_shru_cd, tb_zero_ext_cd, bits_zero]
  repeat' split
  all_goals bit_close_cd

theorem shr_sign_ext :
    ∀ n (m x : int w), 0 < n → n + unsigned m < zwordsize w →
    shr (sign_ext (n + unsigned m) x) m = sign_ext n (shr x m) := by
  intro n m x hn hnm
  have := unsigned_range m
  apply same_bits_eq; intro i ⟨hi1, hi2⟩
  simp only [tb_shr_cd, tb_sign_ext_cd]
  repeat' split
  all_goals bit_close_cd

theorem zero_ext_shru_min :
    ∀ s (x n : int w), ltu n (iwordsize w) = true →
    zero_ext s (shru x n) = zero_ext (min s (zwordsize w - unsigned n)) (shru x n) := by
  intro s x n h
  obtain ⟨h1, h2⟩ := ltu_iwordsize_inv_cd n h
  by_cases hs : s ≤ zwordsize w - unsigned n
  · rw [Int.min_eq_left hs]
  · rw [Int.min_eq_right (by omega)]
    apply same_bits_eq; intro i ⟨hi1, hi2⟩
    simp only [tb_shru_cd, tb_zero_ext_cd]
    repeat' split
    all_goals bit_close_cd

theorem sign_ext_shr_min :
    ∀ s (x n : int w), ltu n (iwordsize w) = true →
    sign_ext s (shr x n) = sign_ext (min s (zwordsize w - unsigned n)) (shr x n) := by
  intro s x n h
  obtain ⟨h1, h2⟩ := ltu_iwordsize_inv_cd n h
  by_cases hs : s ≤ zwordsize w - unsigned n
  · rw [Int.min_eq_left hs]
  · rw [Int.min_eq_right (by omega)]
    apply same_bits_eq; intro i ⟨hi1, hi2⟩
    simp only [tb_shr_cd, tb_sign_ext_cd]
    repeat' split
    all_goals bit_close_cd

theorem shl_zero_ext_min :
    ∀ s (x n : int w), ltu n (iwordsize w) = true →
    shl (zero_ext s x) n = shl (zero_ext (min s (zwordsize w - unsigned n)) x) n := by
  intro s x n h
  obtain ⟨h1, h2⟩ := ltu_iwordsize_inv_cd n h
  by_cases hs : s ≤ zwordsize w - unsigned n
  · rw [Int.min_eq_left hs]
  · rw [Int.min_eq_right (by omega)]
    apply same_bits_eq; intro i ⟨hi1, hi2⟩
    simp only [tb_shl_cd, tb_zero_ext_cd]
    repeat' split
    all_goals bit_close_cd

theorem shl_sign_ext_min :
    ∀ s (x n : int w), ltu n (iwordsize w) = true →
    shl (sign_ext s x) n = shl (sign_ext (min s (zwordsize w - unsigned n)) x) n := by
  intro s x n h
  obtain ⟨h1, h2⟩ := ltu_iwordsize_inv_cd n h
  by_cases hs : s ≤ zwordsize w - unsigned n
  · rw [Int.min_eq_left hs]
  · rw [Int.min_eq_right (by omega)]
    apply same_bits_eq; intro i ⟨hi1, hi2⟩
    simp only [tb_shl_cd, tb_sign_ext_cd]
    repeat' split
    all_goals bit_close_cd

/-! ## Properties of `one_bits` (decomposition in sum of powers of two) -/

-- Lean: `shl one (repr j)` is `repr (two_p j)` for `0 ≤ j < zwordsize` (Rocq: `shl_mul_two_p`,
-- proved later in the file).
private theorem shl_one_repr_e (j : Int) (h : 0 ≤ j ∧ j < zwordsize w) :
    shl (one : int w) (repr w j) = repr w (two_p j) := by
  obtain ⟨h1, h2⟩ := h
  simp only [zwordsize] at h2
  have hj : (repr w j).toNat = j.toNat := by
    have := unsigned_repr (w := w) j ⟨h1, by have := wordsize_max_unsigned (w := w); simp [zwordsize] at this; omega⟩
    simp only [unsigned] at this; omega
  apply BitVec.eq_of_toNat_eq
  rw [shl]; simp only [hj]
  rw [if_neg (by omega), BitVec.toNat_shiftLeft, repr, BitVec.toNat_ofInt]
  simp only [two_p, if_neg (show ¬ j < 0 by omega)]
  rw [show (one : int w).toNat = 1 by
    have := unsigned_one (w := w); simp only [unsigned] at this; omega]
  rw [Nat.one_shiftLeft, show ((2 : Int) ^ j.toNat) = ((2 ^ j.toNat : Nat) : Int) by simp,
    ← Int.natCast_emod, Int.toNat_natCast]

theorem one_bits_range :
    ∀ (x : int w) i, i ∈ one_bits x → ltu i (iwordsize w) = true := by
  intro x i h
  simp only [one_bits, List.mem_map] at h
  obtain ⟨j, hj, rfl⟩ := h
  have := Z_one_bits_range w (unsigned x) j hj
  have hmax := wordsize_max_unsigned (w := w)
  simp only [ltu, decide_eq_true_eq]
  rw [unsigned_repr _ ⟨this.1, by simp [zwordsize] at hmax ⊢; omega⟩, unsigned_repr_wordsize]
  simpa [zwordsize] using this.2

def int_of_one_bits (l : List (int w)) : int w :=
  match l with
  | [] => zero
  | a :: b => add (shl one a) (int_of_one_bits b)

theorem one_bits_decomp :
    ∀ x : int w, x = int_of_one_bits (one_bits x) := by
  intro x
  have key : ∀ l : List Int, (∀ j ∈ l, 0 ≤ j ∧ j < zwordsize w) →
      int_of_one_bits (List.map (repr w) l) = repr w (powerserie l) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j l ih =>
      intro hl
      simp only [List.map, int_of_one_bits, powerserie]
      rw [ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)),
        shl_one_repr_e j (hl j (List.mem_cons_self ..)), add_unsigned]
      apply eqm_samerepr
      exact eqm_add _ _ _ _ (eqm_sym _ _ (eqm_unsigned_repr _)) (eqm_sym _ _ (eqm_unsigned_repr _))
  conv => lhs; rw [← repr_unsigned x]
  rw [one_bits, key _ (fun j hj => by have := Z_one_bits_range w (unsigned x) j hj; simpa [zwordsize] using this)]
  rw [← Z_one_bits_powerserie w (unsigned x) ⟨(unsigned_range x).1, (unsigned_range x).2⟩]

/-! ## Properties of comparisons -/

theorem negate_cmp :
    ∀ c (x y : int w), cmp (negate_comparison c) x y = !(cmp c x y) := by
  intro c x y; cases c <;> simp [cmp, negate_comparison]

theorem negate_cmpu :
    ∀ c (x y : int w), cmpu (negate_comparison c) x y = !(cmpu c x y) := by
  intro c x y; cases c <;> simp [cmpu, negate_comparison]

theorem swap_cmp :
    ∀ c (x y : int w), cmp (swap_comparison c) x y = cmp c y x := by
  intro c x y; cases c <;> simp [cmp, swap_comparison, eq_sym x y]

theorem swap_cmpu :
    ∀ c (x y : int w), cmpu (swap_comparison c) x y = cmpu c y x := by
  intro c x y; cases c <;> simp [cmpu, swap_comparison, eq_sym x y]

theorem translate_eq :
    ∀ x y d : int w,
    eq (add x d) (add y d) = eq x y := by
  intro x y d; simp only [eq, add]; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
  exact BitVec.add_left_inj d

theorem translate_ltu :
    ∀ x y d : int w,
    0 ≤ unsigned x + unsigned d ∧ unsigned x + unsigned d ≤ max_unsigned w →
    0 ≤ unsigned y + unsigned d ∧ unsigned y + unsigned d ≤ max_unsigned w →
    ltu (add x d) (add y d) = ltu x y := by
  intro x y d h1 h2
  simp only [ltu, add_unsigned, unsigned_repr _ h1, unsigned_repr _ h2]
  simp only [decide_eq_decide]; omega

theorem translate_cmpu :
    ∀ c (x y d : int w),
    0 ≤ unsigned x + unsigned d ∧ unsigned x + unsigned d ≤ max_unsigned w →
    0 ≤ unsigned y + unsigned d ∧ unsigned y + unsigned d ≤ max_unsigned w →
    cmpu c (add x d) (add y d) = cmpu c x y := by
  intro c x y d h1 h2
  cases c <;> simp only [cmpu, translate_eq, translate_ltu _ _ _ h1 h2, translate_ltu _ _ _ h2 h1]

theorem translate_lt :
    ∀ x y d : int w,
    min_signed w ≤ signed x + signed d ∧ signed x + signed d ≤ max_signed w →
    min_signed w ≤ signed y + signed d ∧ signed y + signed d ≤ max_signed w →
    lt (add x d) (add y d) = lt x y := by
  intro x y d h1 h2
  simp only [lt, add_signed, signed_repr _ h1, signed_repr _ h2]
  simp only [decide_eq_decide]; omega

theorem translate_cmp :
    ∀ c (x y d : int w),
    min_signed w ≤ signed x + signed d ∧ signed x + signed d ≤ max_signed w →
    min_signed w ≤ signed y + signed d ∧ signed y + signed d ≤ max_signed w →
    cmp c (add x d) (add y d) = cmp c x y := by
  intro c x y d h1 h2
  cases c <;> simp only [cmp, translate_eq, translate_lt _ _ _ h1 h2, translate_lt _ _ _ h2 h1]

theorem notbool_isfalse_istrue :
    ∀ x : int w, is_false x → is_true (notbool x) := by
  intro x h
  simp only [is_false] at h; subst h
  simp only [is_true, notbool, eq_true, ↓reduceIte]; exact one_not_zero

theorem notbool_istrue_isfalse :
    ∀ x : int w, is_true x → is_false (notbool x) := by
  intro x h
  simp only [is_true] at h
  simp only [is_false, notbool, eq_false _ _ h]; rfl

theorem ltu_range_test :
    ∀ x y : int w,
    ltu x y = true → unsigned y ≤ max_signed w →
    0 ≤ signed x ∧ signed x < unsigned y := by
  intro x y h1 h2
  simp only [ltu, decide_eq_true_eq] at h1
  rw [signed_eq_unsigned _ (by omega)]
  exact ⟨(unsigned_range x).1, h1⟩

theorem lt_sub_overflow :
    ∀ x y : int w,
    xor (sub_overflow x y zero) (negative (sub x y)) = if lt x y then one else zero := by
  intro x y
  have hx := signed_range x; have hy := signed_range y
  have hm := half_modulus_modulus (w := w)
  have hmin : min_signed w = -half_modulus w := rfl
  have hmax : max_signed w = half_modulus w - 1 := rfl
  have hp := modulus_pos (w := w)
  have hs : signed (sub x y) =
      (if signed x - signed y < min_signed w then signed x - signed y + modulus w
       else if signed x - signed y > max_signed w then signed x - signed y - modulus w
       else signed x - signed y) := by
    rw [sub_signed]
    by_cases h1 : signed x - signed y < min_signed w
    · rw [if_pos h1, eqm_samerepr (signed x - signed y) (signed x - signed y + modulus w)
        ⟨-1, by omega⟩, signed_repr _ ⟨by omega, by omega⟩]
    · rw [if_neg h1]
      by_cases h2 : signed x - signed y > max_signed w
      · rw [if_pos h2, eqm_samerepr (signed x - signed y) (signed x - signed y - modulus w)
          ⟨1, by omega⟩, signed_repr _ ⟨by omega, by omega⟩]
      · rw [if_neg h2, signed_repr _ ⟨by omega, by omega⟩]
  unfold sub_overflow negative lt
  rw [signed_zero, Int.sub_zero, hs]
  by_cases h1 : signed x - signed y < min_signed w
  · have c1 : ¬ min_signed w ≤ signed x - signed y := by omega
    have c2 : ¬ signed x - signed y + modulus w < 0 := by omega
    have c3 : signed x < signed y := by omega
    simp [h1, c1, c2, c3, xor, zero, one]
  · by_cases h2 : signed x - signed y > max_signed w
    · have c1 : ¬ signed x - signed y ≤ max_signed w := by omega
      have c2 : signed x - signed y - modulus w < 0 := by omega
      have c3 : ¬ signed x < signed y := by omega
      simp [h1, h2, c1, c2, c3, xor, zero, one]
    · have c1 : min_signed w ≤ signed x - signed y := by omega
      have c2 : signed x - signed y ≤ max_signed w := by omega
      by_cases h3 : signed x < signed y
      · have c3 : signed x - signed y < 0 := by omega
        simp [h1, h2, c1, c2, c3, h3, xor, zero, one]
      · have c3 : ¬ signed x - signed y < 0 := by omega
        simp [h1, h2, c1, c2, c3, h3, xor, zero]

theorem signed_eq :
    ∀ x y : int w, eq x y = decide (signed x = signed y) := by
  intro x y; rw [eq_signed]; split <;> simp_all

theorem not_lt :
    ∀ x y : int w, !(lt y x) = (lt x y || eq x y) := by
  intro x y; rw [signed_eq]; simp only [lt]
  by_cases h1 : signed y < signed x <;> by_cases h2 : signed x < signed y <;>
    by_cases h3 : signed x = signed y <;> simp [h1, h2, h3] <;> omega

theorem lt_not :
    ∀ x y : int w, lt y x = (!(lt x y) && !(eq x y)) := by
  intro x y; rw [signed_eq]; simp only [lt]
  by_cases h1 : signed y < signed x <;> by_cases h2 : signed x < signed y <;>
    by_cases h3 : signed x = signed y <;> simp [h1, h2, h3] <;> omega

-- Lean: `eq` compares the unsigned values (Rocq's definition of `eq`).
private theorem eq_unsigned_e (x y : int w) : eq x y = decide (unsigned x = unsigned y) := by
  by_cases h : x = y
  · subst h; simp [eq]
  · have h' : (x.toNat : Int) ≠ y.toNat := fun h' => h (BitVec.eq_of_toNat_eq (by omega))
    simp [eq, unsigned, h, h']

theorem not_ltu :
    ∀ x y : int w, !(ltu y x) = (ltu x y || eq x y) := by
  intro x y; rw [eq_unsigned_e]; simp only [ltu]
  by_cases h1 : unsigned y < unsigned x <;> by_cases h2 : unsigned x < unsigned y <;>
    by_cases h3 : unsigned x = unsigned y <;> simp [h1, h2, h3] <;> omega

theorem ltu_not :
    ∀ x y : int w, ltu y x = (!(ltu x y) && !(eq x y)) := by
  intro x y; rw [eq_unsigned_e]; simp only [ltu]
  by_cases h1 : unsigned y < unsigned x <;> by_cases h2 : unsigned x < unsigned y <;>
    by_cases h3 : unsigned x = unsigned y <;> simp [h1, h2, h3] <;> omega

/-! ## Non-overlapping test -/

def no_overlap (ofs1 : int w) (sz1 : Int) (ofs2 : int w) (sz2 : Int) : Bool :=
  let x1 := unsigned ofs1; let x2 := unsigned ofs2
     decide (x1 + sz1 < modulus w) && decide (x2 + sz2 < modulus w)
  && (decide (x1 + sz1 ≤ x2) || decide (x2 + sz2 ≤ x1))

theorem no_overlap_sound :
    ∀ (ofs1 : int w) sz1 (ofs2 : int w) sz2 (base : int w),
    sz1 > 0 → sz2 > 0 → no_overlap ofs1 sz1 ofs2 sz2 = true →
    unsigned (add base ofs1) + sz1 ≤ unsigned (add base ofs2)
    ∨ unsigned (add base ofs2) + sz2 ≤ unsigned (add base ofs1) := by
  intro ofs1 sz1 ofs2 sz2 base h1 h2 h
  simp only [no_overlap, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hb := unsigned_range base; have ho1 := unsigned_range ofs1; have ho2 := unsigned_range ofs2
  rcases unsigned_add_either base ofs1 with e1 | e1 <;>
  rcases unsigned_add_either base ofs2 with e2 | e2 <;>
  have r1 := unsigned_range (add base ofs1) <;> have r2 := unsigned_range (add base ofs2) <;>
  omega

/-! ## Size of integers, in bits. -/

def size (x : int w) : Int := Zsize (unsigned x)

theorem size_zero : size (zero : int w) = 0 := by
  simp only [size, unsigned_zero]; rfl

theorem bits_size_1 :
    ∀ x : int w, x = zero ∨ testbit x (size x - 1) = true := by
  intro x
  by_cases hx : unsigned x = 0
  · left; rw [← repr_unsigned x, hx]; rfl
  · right; exact Ztestbit_size_1 _ (by have := unsigned_range x; omega)

theorem bits_size_2 :
    ∀ (x : int w) i, size x ≤ i → testbit x i = false := by
  intro x i h; exact Ztestbit_size_2 _ (unsigned_range x).1 i (by simpa [size] using h)

theorem size_range :
    ∀ x : int w, 0 ≤ size x ∧ size x ≤ zwordsize w := by
  intro x
  refine ⟨Zsize_pos _, ?_⟩
  have := Zsize_interval_2 (unsigned x) (zwordsize w) (by simp [zwordsize])
    ⟨(unsigned_range x).1, by rw [← modulus_power]; exact (unsigned_range x).2⟩
  simp only [size]; omega

theorem bits_size_3 :
    ∀ (x : int w) n,
    0 ≤ n →
    (∀ i, n ≤ i ∧ i < zwordsize w → testbit x i = false) →
    size x ≤ n := by
  intro x n hn h
  refine Classical.byContradiction fun hlt => ?_
  have hr := size_range x
  rcases bits_size_1 x with hx | hx
  · subst hx; rw [size_zero] at hlt; omega
  · rw [h (size x - 1) ⟨by omega, by omega⟩] at hx; contradiction

theorem bits_size_4 :
    ∀ (x : int w) n,
    0 ≤ n →
    testbit x (n - 1) = true →
    (∀ i, n ≤ i ∧ i < zwordsize w → testbit x i = false) →
    size x = n := by
  intro x n hn h1 h2
  have := bits_size_3 x n hn h2
  refine Classical.byContradiction fun hne => ?_
  rw [bits_size_2 x (n - 1) (by omega)] at h1; contradiction

theorem size_interval_1 :
    ∀ x : int w, 0 ≤ unsigned x ∧ unsigned x < two_p (size x) := by
  intro x; exact Zsize_interval_1 _ (unsigned_range x).1

theorem size_interval_2 :
    ∀ (x : int w) n, 0 ≤ n → 0 ≤ unsigned x ∧ unsigned x < two_p n → n ≥ size x := by
  intro x n hn h; exact Zsize_interval_2 _ _ hn h

theorem size_and :
    ∀ a b : int w, size (and a b) ≤ min (size a) (size b) := by
  intro a b
  apply bits_size_3 _ _ (by have := size_range a; have := size_range b; omega)
  intro i ⟨hi1, hi2⟩
  have hi0 : 0 ≤ i := by have := size_range a; have := size_range b; omega
  rw [bits_and _ _ _ ⟨hi0, hi2⟩]
  by_cases h : size a ≤ size b
  · rw [bits_size_2 a i (by omega)]; rfl
  · rw [bits_size_2 b i (by omega), Bool.and_false]

theorem and_interval :
    ∀ a b : int w, 0 ≤ unsigned (and a b) ∧ unsigned (and a b) < two_p (min (size a) (size b)) := by
  intro a b
  have h1 := size_interval_1 (and a b)
  refine ⟨h1.1, Int.lt_of_lt_of_le h1.2 ?_⟩
  have := size_and a b; have := size_range (and a b)
  simp only [two_p, if_neg (show ¬ size (and a b) < 0 by omega),
    if_neg (show ¬ min (size a) (size b) < 0 by have := size_range a; have := size_range b; omega)]
  have : (2 : Int) ^ (size (and a b)).toNat ≤ 2 ^ (min (size a) (size b)).toNat := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show (size (and a b)).toNat ≤ (min (size a) (size b)).toNat by omega)
    exact_mod_cast this
  exact this

theorem size_or :
    ∀ a b : int w, size (or a b) = max (size a) (size b) := by
  intro a b
  have ha := size_range a; have hb := size_range b
  have hup : ∀ i, max (size a) (size b) ≤ i ∧ i < zwordsize w → testbit (or a b) i = false := by
    intro i ⟨h1, h2⟩
    rw [bits_or _ _ _ ⟨by omega, h2⟩, bits_size_2 a i (by omega), bits_size_2 b i (by omega)]; rfl
  rcases bits_size_1 a with hza | hta
  · subst hza
    have : or (zero : int w) b = b := by simp [or, zero]
    rw [this, size_zero]; omega
  rcases bits_size_1 b with hzb | htb
  · subst hzb
    have : or a (zero : int w) = a := by simp [or, zero]
    rw [this, size_zero]; omega
  have hpa : 0 < size a := Classical.byContradiction fun h => by
    rw [bits_below a _ (by omega)] at hta; contradiction
  have hpb : 0 < size b := Classical.byContradiction fun h => by
    rw [bits_below b _ (by omega)] at htb; contradiction
  apply bits_size_4 _ _ (by omega) _ hup
  by_cases h : size b ≤ size a
  · rw [show max (size a) (size b) = size a by omega, bits_or _ _ _ ⟨by omega, by omega⟩, hta]; rfl
  · rw [show max (size a) (size b) = size b by omega, bits_or _ _ _ ⟨by omega, by omega⟩, htb,
      Bool.or_true]

-- Lean: `two_p` is monotone on nonnegative exponents.
private theorem two_p_monotone_e (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b) : two_p a ≤ two_p b := by
  simp only [two_p, if_neg (show ¬ a < 0 by omega), if_neg (show ¬ b < 0 by omega)]
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show a.toNat ≤ b.toNat by omega)
  exact_mod_cast this

theorem or_interval :
    ∀ a b : int w, 0 ≤ unsigned (or a b) ∧ unsigned (or a b) < two_p (max (size a) (size b)) := by
  intro a b
  have := size_interval_1 (or a b); rw [size_or] at this; exact this

theorem size_xor :
    ∀ a b : int w, size (xor a b) ≤ max (size a) (size b) := by
  intro a b
  have ha := size_range a; have hb := size_range b
  apply bits_size_3 _ _ (by omega)
  intro i ⟨h1, h2⟩
  rw [bits_xor _ _ _ ⟨by omega, h2⟩, bits_size_2 a i (by omega), bits_size_2 b i (by omega)]; rfl

theorem xor_interval :
    ∀ a b : int w, 0 ≤ unsigned (xor a b) ∧ unsigned (xor a b) < two_p (max (size a) (size b)) := by
  intro a b
  have h1 := size_interval_1 (xor a b)
  have := size_xor a b; have := size_range (xor a b)
  exact ⟨h1.1, Int.lt_of_lt_of_le h1.2 (two_p_monotone_e _ _ (by omega) (by omega))⟩

/-! ## Accessing bit fields -/

@[inline] def unsigned_bitfield_extract (pos width : Int) (n : Wrd w) : Wrd w :=
  zero_ext width (shru n (repr w pos))

@[inline] def signed_bitfield_extract (pos width : Int) (n : Wrd w) : Wrd w :=
  sign_ext width (shru n (repr w pos))

def bitfield_insert (pos width : Int) (n p : Wrd w) : Wrd w :=
  let mask := shl (repr w (two_p width - 1)) (repr w pos)
  or (shl (zero_ext width p) (repr w pos))
     (and n (not mask))

-- Lean: bits of `shru` and `zero_ext`/`sign_ext` (Rocq's `bits_shru`, `bits_zero_ext`,
-- `bits_sign_ext`, proved earlier in Rocq's order but needed here in this form).
private theorem bits_shru_e :
    ∀ (x y : int w) i,
    0 ≤ i ∧ i < zwordsize w →
    testbit (shru x y) i =
    if i + unsigned y < zwordsize w then testbit x (i + unsigned y) else false := by
  intro x y i ⟨h1, h2⟩
  have hy := unsigned_range y
  have hz : zwordsize w = (w : Int) := rfl
  rw [testbit_eq_getLsbD _ _ h1, shru]
  by_cases hge : y.toNat ≥ w
  · simp only [hge, ↓reduceIte]
    rw [show (zero : int w) = 0#w from rfl, BitVec.getLsbD_zero, if_neg (by simp only [unsigned]; omega)]
  · rw [if_neg hge, BitVec.getLsbD_ushiftRight]
    by_cases hlt : i + unsigned y < zwordsize w
    · rw [if_pos hlt, testbit_eq_getLsbD _ _ (by simp only [unsigned]; omega)]
      congr 1; simp only [unsigned]; omega
    · rw [if_neg hlt]
      have : w ≤ y.toNat + i.toNat := by simp only [unsigned] at hlt; omega
      exact BitVec.getLsbD_of_ge x _ this

private theorem bits_zero_ext_e :
    ∀ n (x : int w) i, 0 ≤ i →
    testbit (zero_ext n x) i = if i < n then testbit x i else false := by
  intro n x i hi
  unfold zero_ext
  split
  · rw [bits_zero, if_neg (by omega)]
  · rename_i hn
    by_cases hw : i < zwordsize w
    · rw [testbit_repr _ _ ⟨hi, hw⟩]
      have htp : two_power_nat n.toNat = two_p n := by
        simp [two_p, show ¬ n < 0 by omega, two_power_nat]
      rw [htp, Ztestbit_mod_two_p _ _ _ (by omega) hi]; rfl
    · rw [bits_above _ _ (by omega)]
      split
      · rw [bits_above _ _ (by omega)]
      · rfl

theorem bits_unsigned_bitfield_extract :
    ∀ pos width (n : int w) i,
    0 ≤ pos → 0 < width → pos + width ≤ zwordsize w →
    0 ≤ i ∧ i < zwordsize w →
    testbit (unsigned_bitfield_extract pos width n) i =
    if i < width then testbit n (i + pos) else false := by
  intro pos width n i hp hw hpw hi
  have hmax := wordsize_max_unsigned (w := w)
  have hup : unsigned (repr w pos) = pos := unsigned_repr _ ⟨hp, by omega⟩
  rw [unsigned_bitfield_extract, bits_zero_ext_e _ _ _ hi.1]
  split
  · rw [bits_shru_e _ _ _ hi, hup, if_pos (by omega)]
  · rfl

-- Lean: Rocq's definition of `sign_ext` (the port computes it with `zmod`).
private theorem sign_ext_eq_e (n : Int) (x : int w) (hn : 0 < n) :
    sign_ext n x = repr w (Zsign_ext n (unsigned x)) := by
  have htp : two_power_nat n.toNat = two_p n := by
    simp [two_p, show ¬ n < 0 by omega, two_power_nat]
  have h2 : two_power_nat n.toNat = 2 * two_power_nat (n - 1).toNat := by
    simp only [two_power_nat]; rw [show n.toNat = (n - 1).toNat + 1 by omega, Int.pow_succ,
      Int.mul_comm]
  have hd : zdiv (two_power_nat n.toNat) 2 = two_power_nat (n - 1).toNat := by
    rw [h2, zdiv, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega
  have hr := Zzero_ext_range n (unsigned x) (by omega)
  rw [Zzero_ext_mod _ _ (by omega), ← htp] at hr
  have hsb := Zsign_bit (n - 1).toNat (zmod (unsigned x) (two_power_nat n.toNat))
    ⟨hr.1, by rw [show (n - 1).toNat + 1 = n.toNat by omega]; exact hr.2⟩
  have hbit : Z.testbit (zmod (unsigned x) (two_power_nat n.toNat)) ((n - 1).toNat : Int)
      = Z.testbit (unsigned x) (n - 1) := by
    rw [htp, Ztestbit_mod_two_p _ _ _ (by omega) (by omega), if_pos (by omega)]
    congr 1; omega
  rw [hbit] at hsb
  rw [sign_ext, if_neg (by omega), Zsign_ext_zero_ext _ (by omega), Zzero_ext_mod _ _ (by omega),
    ← htp]
  simp only
  rw [hd, hsb]
  generalize zmod (unsigned x) (two_power_nat n.toNat) = v at hr ⊢
  by_cases hv : v < two_power_nat (n - 1).toNat
  · rw [if_neg (by omega), if_pos hv]; simp
  · rw [if_pos (by omega), if_neg hv]; simp

private theorem bits_sign_ext_e :
    ∀ n (x : int w) i, 0 ≤ i ∧ i < zwordsize w →
    testbit (sign_ext n x) i = testbit x (if i < n then i else n - 1) := by
  intro n x i ⟨hi, hw⟩
  by_cases hn : n ≤ 0
  · rw [sign_ext, if_pos hn, bits_zero, if_neg (by omega), testbit, Z.testbit_neg_r _ _ (by omega)]
  · rw [sign_ext_eq_e _ _ (by omega), testbit_repr _ _ ⟨hi, hw⟩, Zsign_ext_spec _ _ _ hi]; rfl

theorem bits_signed_bitfield_extract :
    ∀ pos width (n : int w) i,
    0 ≤ pos → 0 < width → pos + width ≤ zwordsize w →
    0 ≤ i ∧ i < zwordsize w →
    testbit (signed_bitfield_extract pos width n) i =
    testbit n (if i < width then i + pos else width - 1 + pos) := by
  intro pos width n i hp hw hpw hi
  have hmax := wordsize_max_unsigned (w := w)
  have hup : unsigned (repr w pos) = pos := unsigned_repr _ ⟨hp, by omega⟩
  rw [signed_bitfield_extract, bits_sign_ext_e _ _ _ hi]
  rw [bits_shru_e _ _ _ ⟨by split <;> omega, by split <;> omega⟩, hup, if_pos (by split <;> omega)]
  split <;> rfl

-- Lean: bits of `shl` (Rocq's `bits_shl`, needed here in this form).
private theorem bits_shl_e :
    ∀ (x y : int w) i,
    0 ≤ i ∧ i < zwordsize w →
    testbit (shl x y) i =
    if i < unsigned y then false else testbit x (i - unsigned y) := by
  intro x y i ⟨h1, h2⟩
  have hz : zwordsize w = (w : Int) := rfl
  rw [testbit_eq_getLsbD _ _ h1, shl]
  by_cases hge : y.toNat ≥ w
  · simp only [hge, ↓reduceIte]
    rw [show (zero : int w) = 0#w from rfl, BitVec.getLsbD_zero, if_pos (by simp only [unsigned]; omega)]
  · rw [if_neg hge, BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < unsigned y
    · rw [if_pos hlt]; simp only [unsigned] at hlt; simp; omega
    · rw [if_neg hlt, testbit_eq_getLsbD _ _ (by omega)]
      simp only [unsigned] at hlt
      simp only [show i.toNat < w by omega, decide_true, Bool.true_and,
        show ¬ i.toNat < y.toNat by omega, decide_false, Bool.not_false]
      congr 1; simp only [unsigned]; omega

theorem bits_bitfield_insert :
    ∀ pos width (n p : int w) i,
    0 ≤ pos → 0 < width → pos + width ≤ zwordsize w →
    0 ≤ i ∧ i < zwordsize w →
    testbit (bitfield_insert pos width n p) i =
    if decide (pos ≤ i) && decide (i < pos + width) then testbit p (i - pos) else testbit n i := by
  intro pos width n p i hp hw hpw hi
  have hmax := wordsize_max_unsigned (w := w)
  have hup : unsigned (repr w pos) = pos := unsigned_repr _ ⟨hp, by omega⟩
  rw [bitfield_insert]
  rw [bits_or _ _ _ hi, bits_and _ _ _ hi, bits_not _ _ hi, bits_shl_e _ _ _ hi,
    bits_shl_e _ _ _ hi, hup]
  by_cases h1 : i < pos
  · simp [h1, show ¬ pos ≤ i by omega]
  · rw [if_neg h1, if_neg h1, bits_zero_ext_e _ _ _ (by omega),
      testbit_repr _ _ ⟨by omega, by omega⟩, Ztestbit_two_p_m1 _ _ (by omega) (by omega)]
    by_cases h2 : i - pos < width
    · simp [h2, show pos ≤ i by omega, show i < pos + width by omega]
    · simp [h2, show ¬ i < pos + width by omega]

theorem unsigned_bitfield_extract_by_shifts :
    ∀ pos width (n : int w),
    0 ≤ pos → 0 < width → pos + width ≤ zwordsize w →
    unsigned_bitfield_extract pos width n =
    shru (shl n (repr w (zwordsize w - pos - width))) (repr w (zwordsize w - width)) := by
  intro pos width n hp hw hpw
  have hmax := wordsize_max_unsigned (w := w)
  have h1 : unsigned (repr w (zwordsize w - pos - width)) = zwordsize w - pos - width :=
    unsigned_repr _ ⟨by omega, by omega⟩
  have h2 : unsigned (repr w (zwordsize w - width)) = zwordsize w - width :=
    unsigned_repr _ ⟨by omega, by omega⟩
  apply same_bits_eq; intro i hi
  rw [bits_unsigned_bitfield_extract _ _ _ _ hp hw hpw hi, bits_shru_e _ _ _ hi, h2]
  by_cases hlt : i < width
  · have c1 : i + (zwordsize w - width) < zwordsize w := by omega
    rw [if_pos hlt, if_pos c1, bits_shl_e _ _ _ ⟨by omega, by omega⟩, h1]
    have c2 : ¬ i + (zwordsize w - width) < zwordsize w - pos - width := by omega
    rw [if_neg c2]; congr 1; omega
  · have c1 : ¬ i + (zwordsize w - width) < zwordsize w := by omega
    rw [if_neg hlt, if_neg c1]

-- Lean: bits of `shr` (Rocq's `bits_shr`, needed here in this form).
private theorem bits_shr_e :
    ∀ (x y : int w) i,
    0 ≤ i ∧ i < zwordsize w →
    testbit (shr x y) i =
    testbit x (if i + unsigned y < zwordsize w then i + unsigned y else zwordsize w - 1) := by
  intro x y i ⟨h1, h2⟩
  have hw := WORDSIZE.wordsize_not_zero (wordsize := w)
  have hz : zwordsize w = (w : Int) := rfl
  have hmsb : x.msb = testbit x (zwordsize w - 1) := by
    rw [testbit_eq_getLsbD _ _ (by omega), BitVec.msb_eq_getLsbD_last]; congr 1; omega
  have hshr : shr x y = (if y.toNat ≥ w then (if signed x < 0 then mone else zero)
      else BitVec.sshiftRight x y.toNat) := rfl
  rw [testbit_eq_getLsbD _ _ h1, hshr]
  by_cases hge : y.toNat ≥ w
  · rw [if_pos hge, if_neg (show ¬ (i + unsigned y < zwordsize w) by simp only [unsigned]; omega),
      ← hmsb]
    by_cases hneg : signed x < 0
    · have hm : x.msb = true := by rw [BitVec.msb_eq_toInt]; simpa [signed] using hneg
      rw [if_pos hneg, hm, mone, BitVec.getLsbD_allOnes]; simp; omega
    · have hm : x.msb = false := by rw [BitVec.msb_eq_toInt]; simpa [signed] using hneg
      rw [if_neg hneg, hm, show (zero : int w) = 0#w from rfl, BitVec.getLsbD_zero]
  · rw [if_neg hge, BitVec.getLsbD_sshiftRight]
    simp only [show ¬ w ≤ i.toNat by omega, decide_false, Bool.not_false, Bool.true_and]
    by_cases hlt : i + unsigned y < zwordsize w
    · rw [if_pos (by simp only [unsigned] at hlt; omega), if_pos hlt,
        testbit_eq_getLsbD _ _ (by simp only [unsigned]; omega)]
      congr 1; simp only [unsigned]; omega
    · rw [if_neg (by simp only [unsigned] at hlt; omega), if_neg hlt, hmsb]

theorem signed_bitfield_extract_by_shifts :
    ∀ pos width (n : int w),
    0 ≤ pos → 0 < width → pos + width ≤ zwordsize w →
    signed_bitfield_extract pos width n =
    shr (shl n (repr w (zwordsize w - pos - width))) (repr w (zwordsize w - width)) := by
  intro pos width n hp hw hpw
  have hmax := wordsize_max_unsigned (w := w)
  have h1 : unsigned (repr w (zwordsize w - pos - width)) = zwordsize w - pos - width :=
    unsigned_repr _ ⟨by omega, by omega⟩
  have h2 : unsigned (repr w (zwordsize w - width)) = zwordsize w - width :=
    unsigned_repr _ ⟨by omega, by omega⟩
  apply same_bits_eq; intro i hi
  rw [bits_signed_bitfield_extract _ _ _ _ hp hw hpw hi, bits_shr_e _ _ _ hi, h2]
  by_cases hlt : i < width
  · have c1 : i + (zwordsize w - width) < zwordsize w := by omega
    rw [if_pos hlt, if_pos c1, bits_shl_e _ _ _ ⟨by omega, by omega⟩, h1]
    have c2 : ¬ i + (zwordsize w - width) < zwordsize w - pos - width := by omega
    rw [if_neg c2]; congr 1; omega
  · have c1 : ¬ i + (zwordsize w - width) < zwordsize w := by omega
    rw [if_neg hlt, if_neg c1, bits_shl_e _ _ _ ⟨by omega, by omega⟩, h1]
    have c2 : ¬ zwordsize w - 1 < zwordsize w - pos - width := by omega
    rw [if_neg c2]; congr 1; omega

theorem bitfield_insert_alternative :
    ∀ pos width (n p : int w),
    0 ≤ width →
    bitfield_insert pos width n p =
    let mask := shl (repr w (two_p width - 1)) (repr w pos)
    or (and (shl p (repr w pos)) mask)
       (and n (not mask)) := by
  intro pos width n p hw
  simp only [bitfield_insert]
  congr 1
  apply same_bits_eq; intro i hi
  rw [bits_and _ _ _ hi, bits_shl_e _ _ _ hi, bits_shl_e _ _ _ hi, bits_shl_e _ _ _ hi]
  split
  · rfl
  · rename_i h
    by_cases hiw : i - unsigned (repr w pos) < zwordsize w
    · have h0 : 0 ≤ i - unsigned (repr w pos) := by omega
      rw [bits_zero_ext_e _ _ _ h0, testbit_repr _ _ ⟨h0, hiw⟩, Ztestbit_two_p_m1 _ _ hw h0]
      split <;> simp
    · rw [bits_above p _ (by omega), bits_above (zero_ext width p) _ (by omega), Bool.false_and]


/-! ### Lean: Rocq's definitions of the operations that keep the port's executable body

Lean-only block (CONVENTIONS C1; EXCEPTIONS.md, rows `BODY:`). The definitions above compute with
native `BitVec` operations, or test a shift amount against the word size before shifting, or keep
the port's form of `zero_ext`/`sign_ext`/`is_power2`; each theorem below is Rocq's body as an
equation. -/

theorem unsigned_rocq_body (x : int w) : unsigned x = intval x := rfl

theorem signed_rocq_body (x : int w) :
    signed x = let x := unsigned x; if x < half_modulus w then x else x - modulus w :=
  signed_def x

theorem zero_rocq_body : (zero : int w) = repr w 0 := rfl

theorem one_rocq_body : (one : int w) = repr w 1 := by
  apply BitVec.eq_of_toNat_eq; simp [one, repr]

theorem mone_rocq_body : (mone : int w) = repr w (-1) := by
  apply same_bits_eq; intro i hi
  rw [bits_mone _ hi, testbit_repr _ _ hi, Ztestbit_m1 _ hi.1]

theorem eq_rocq_body (x y : int w) :
    eq x y = if unsigned x = unsigned y then true else false := by
  unfold eq unsigned
  by_cases h : x = y
  · subst h; simp
  · have : (x.toNat : Int) ≠ y.toNat := by
      intro h'; apply h; apply BitVec.eq_of_toNat_eq; exact_mod_cast h'
    simp [h, this]

theorem lt_rocq_body (x y : int w) :
    lt x y = if signed x < signed y then true else false := by
  unfold lt; by_cases h : signed x < signed y <;> simp [h]

theorem ltu_rocq_body (x y : int w) :
    ltu x y = if unsigned x < unsigned y then true else false := by
  unfold ltu; by_cases h : unsigned x < unsigned y <;> simp [h]

theorem neg_rocq_body (x : int w) : neg x = repr w (- unsigned x) := by
  rw [← neg_repr, repr_unsigned]

theorem sub_rocq_body (x y : int w) : sub x y = repr w (unsigned x - unsigned y) := by
  rw [Int.sub_eq_add_neg, repr, BitVec.ofInt_add, BitVec.ofInt_neg, ← repr, ← repr, repr_unsigned,
    repr_unsigned]
  exact BitVec.sub_eq_add_neg x y

theorem mul_rocq_body (x y : int w) : mul x y = repr w (unsigned x * unsigned y) := by
  rw [repr, BitVec.ofInt_mul, ← repr, ← repr, repr_unsigned, repr_unsigned]; rfl

theorem modu_rocq_body (x y : int w) : modu x y = repr w (zmod (unsigned x) (unsigned y)) := by
  unfold modu
  by_cases h : unsigned y = 0
  · simp only [h, beq_self_eq_true, if_true, zmod, Int.fmod_zero, repr_unsigned]
  · simp [h]

theorem and_rocq_body (x y : int w) : and x y = repr w (Z.land (unsigned x) (unsigned y)) := by
  apply same_bits_eq; intro i hi
  rw [bits_and _ _ _ hi, testbit_repr _ _ hi, Z.land_spec]; rfl

theorem or_rocq_body (x y : int w) : or x y = repr w (Z.lor (unsigned x) (unsigned y)) := by
  apply same_bits_eq; intro i hi
  rw [bits_or _ _ _ hi, testbit_repr _ _ hi, Z.lor_spec]; rfl

theorem xor_rocq_body (x y : int w) : xor x y = repr w (Z.lxor (unsigned x) (unsigned y)) := by
  apply same_bits_eq; intro i hi
  rw [bits_xor _ _ _ hi, testbit_repr _ _ hi, Z.lxor_spec]; rfl

theorem shl_rocq_body (x y : int w) : shl x y = repr w (Z.shiftl (unsigned x) (unsigned y)) := by
  apply same_bits_eq; intro i hi
  rw [bits_shl _ _ _ hi, testbit_repr _ _ hi, Z.shiftl_spec _ _ _ hi.1]
  split
  · rw [Z.testbit_neg_r _ _ (by omega)]
  · rfl

theorem shru_rocq_body (x y : int w) :
    shru x y = repr w (Z.shiftr (unsigned x) (unsigned y)) := by
  apply same_bits_eq; intro i hi
  have := (unsigned_range y).1
  rw [bits_shru _ _ _ hi, testbit_repr _ _ hi, Z.shiftr_spec _ _ _ hi.1]
  split
  · rfl
  · exact (bits_above x _ (by omega)).symm

theorem shr_rocq_body (x y : int w) :
    shr x y = repr w (Z.shiftr (signed x) (unsigned y)) := by
  apply same_bits_eq; intro i hi
  have := (unsigned_range y).1
  rw [bits_shr _ _ _ hi, testbit_repr _ _ hi, Z.shiftr_spec _ _ _ hi.1,
    bits_signed _ _ (by omega)]

-- Lean: `zmod` of a difference/sum only depends on the class of the subtracted/added term.
private theorem zmod_sub_congr (i u : Int) (z : Int) (hz : 0 < z) :
    zmod (i - u) z = zmod (i - zmod u z) z := by
  simp only [zmod, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hz)]
  rw [Int.sub_emod, eq_comm, Int.sub_emod, Int.emod_emod]

private theorem zmod_add_congr (i u : Int) (z : Int) (hz : 0 < z) :
    zmod (i + u) z = zmod (i + zmod u z) z := by
  simp only [zmod, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hz)]
  rw [Int.add_emod, eq_comm, Int.add_emod, Int.emod_emod]

-- Lean: Rocq's `let n := (unsigned y) mod zwordsize in ...` is unfolded in the statement.
theorem rol_rocq_body (x y : int w) :
    rol x y =
      repr w (Z.lor (Z.shiftl (unsigned x) (zmod (unsigned y) (zwordsize w)))
        (Z.shiftr (unsigned x) (zwordsize w - zmod (unsigned y) (zwordsize w)))) := by
  have hw := wordsize_pos (w := w)
  apply same_bits_eq; intro i hi
  rw [bits_rol _ _ _ hi, testbit_repr _ _ hi, Z.lor_spec, Z.shiftl_spec _ _ _ hi.1,
    Z.shiftr_spec _ _ _ hi.1, zmod_sub_congr _ _ _ hw]
  have hn : 0 ≤ zmod (unsigned y) (zwordsize w) ∧ zmod (unsigned y) (zwordsize w) < zwordsize w := by
    simp only [zmod, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hw)]
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hw⟩
  generalize zmod (unsigned y) (zwordsize w) = n at hn ⊢
  change testbit x _ = (testbit x (i - n) || testbit x (i + (zwordsize w - n)))
  by_cases h : n ≤ i
  · rw [bits_above x (i + (zwordsize w - n)) (by omega), Bool.or_false]
    congr 1
    simp only [zmod, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hw)]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [show testbit x (i - n) = false from Z.testbit_neg_r _ _ (by omega), Bool.false_or]
    congr 1
    simp only [zmod, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hw)]
    rw [show i - n = (i + (zwordsize w - n)) + zwordsize w * (-1) by omega,
      Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

theorem ror_rocq_body (x y : int w) :
    ror x y =
      repr w (Z.lor (Z.shiftr (unsigned x) (zmod (unsigned y) (zwordsize w)))
        (Z.shiftl (unsigned x) (zwordsize w - zmod (unsigned y) (zwordsize w)))) := by
  have hw := wordsize_pos (w := w)
  apply same_bits_eq; intro i hi
  rw [bits_ror _ _ _ hi, testbit_repr _ _ hi, Z.lor_spec, Z.shiftl_spec _ _ _ hi.1,
    Z.shiftr_spec _ _ _ hi.1, zmod_add_congr _ _ _ hw]
  have hn : 0 ≤ zmod (unsigned y) (zwordsize w) ∧ zmod (unsigned y) (zwordsize w) < zwordsize w := by
    simp only [zmod, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hw)]
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hw⟩
  generalize zmod (unsigned y) (zwordsize w) = n at hn ⊢
  change testbit x _ = (testbit x (i + n) || testbit x (i - (zwordsize w - n)))
  by_cases h : i + n < zwordsize w
  · rw [show testbit x (i - (zwordsize w - n)) = false from Z.testbit_neg_r _ _ (by omega),
      Bool.or_false]
    congr 1
    simp only [zmod, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hw)]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [bits_above x (i + n) (by omega), Bool.false_or]
    congr 1
    simp only [zmod, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hw)]
    rw [show i + n = (i - (zwordsize w - n)) + zwordsize w * 1 by omega,
      Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

theorem zero_ext_rocq_body (n : Int) (x : int w) :
    zero_ext n x = repr w (Zzero_ext n (unsigned x)) := zero_ext_rocq_cd n x

theorem sign_ext_rocq_body (n : Int) (x : int w) :
    sign_ext n x = repr w (Zsign_ext n (unsigned x)) := sign_ext_rocq_cd n x

theorem is_power2_rocq_body (x : int w) :
    is_power2 x = match Z_is_power2 (unsigned x) with
      | some i => some (repr w i)
      | none => none := by
  cases h : is_power2 x with
  | some logn =>
    have hc := is_power2_correct x logn h
    have hr := is_power2_rng x logn h
    rw [hc, Z_is_power2_complete _ hr.1]
    exact congrArg some (repr_unsigned logn).symm
  | none =>
    cases hz : Z_is_power2 (unsigned x) with
    | none => rfl
    | some i =>
      exfalso
      have hi := Z_is_power2_nonneg _ _ hz
      have hs := (Z_is_power2_sound _ _ hz).1
      have hlt : i < zwordsize w := by
        refine Classical.byContradiction fun hge => ?_
        have h1 := two_p_monotone (zwordsize w) i ⟨by have := wordsize_pos (w := w); omega, by omega⟩
        have h2 := (unsigned_range x).2
        rw [modulus_power] at h2
        omega
      have := is_power2_two_p i ⟨hi, hlt⟩
      rw [← hs, repr_unsigned, h] at this
      cases this

end CompCert.Wrd

namespace CompCert.Integers

/-! # Specialization to integers of size 8, 32, and 64 bits -/

namespace Wordsize_32

def wordsize : Nat := 32
theorem wordsize_not_zero : wordsize ≠ 0 := by decide

end Wordsize_32

-- Lean: the module `Wordsize_32` as an instance of the class `WORDSIZE` (at the literal width,
-- which instance resolution sees).
instance : WORDSIZE 32 := ⟨Wordsize_32.wordsize_not_zero⟩

-- Rocq: Strategy opaque [Wordsize_32.wordsize].

end CompCert.Integers

-- Rocq: Module Int := Make(Wordsize_32).

-- Lean: the functor application is a namespace of abbreviations specialising the generic
-- definitions of `Wrd` (`Make`) at width 32; the theorems of `Make` are specialised below for the
-- names that the Rocq development uses qualified by this module (ADAPTATIONS.md, "Integers").
namespace CompCert.Int

open Integers

abbrev wordsize : Nat := Wrd.wordsize 32
abbrev zwordsize : Int := Wrd.zwordsize 32
abbrev modulus : Int := Wrd.modulus 32
abbrev half_modulus : Int := Wrd.half_modulus 32
abbrev max_unsigned : Int := Wrd.max_unsigned 32
abbrev max_signed : Int := Wrd.max_signed 32
abbrev min_signed : Int := Wrd.min_signed 32
abbrev int : Type := Wrd.int 32
abbrev mkint (intval : Int) (intrange : -1 < intval ∧ intval < modulus) : int := Wrd.mkint intval intrange
abbrev intval (n : int) : Int := Wrd.intval n
theorem intrange (n : int) : -1 < intval n ∧ intval n < modulus := Wrd.intrange n
abbrev Z_mod_modulus (x : Int) : Int := Wrd.Z_mod_modulus 32 x
abbrev unsigned (n : int) : Int := Wrd.unsigned n
abbrev signed (n : int) : Int := Wrd.signed n
abbrev repr (x : Int) : int := Wrd.repr 32 x
abbrev zero : int := Wrd.zero
abbrev one : int := Wrd.one
abbrev mone : int := Wrd.mone
abbrev iwordsize : int := Wrd.iwordsize 32
abbrev eq_dec (x y : int) : Decidable (x = y) := Wrd.eq_dec x y
abbrev eq (x y : int) : Bool := Wrd.eq x y
abbrev lt (x y : int) : Bool := Wrd.lt x y
abbrev ltu (x y : int) : Bool := Wrd.ltu x y
abbrev neg (x : int) : int := Wrd.neg x
abbrev add (x y : int) : int := Wrd.add x y
abbrev sub (x y : int) : int := Wrd.sub x y
abbrev mul (x y : int) : int := Wrd.mul x y
abbrev divs (x y : int) : int := Wrd.divs x y
abbrev mods (x y : int) : int := Wrd.mods x y
abbrev divu (x y : int) : int := Wrd.divu x y
abbrev modu (x y : int) : int := Wrd.modu x y
abbrev and (x y : int) : int := Wrd.and x y
abbrev or (x y : int) : int := Wrd.or x y
abbrev xor (x y : int) : int := Wrd.xor x y
abbrev not (x : int) : int := Wrd.not x
abbrev shl (x y : int) : int := Wrd.shl x y
abbrev shru (x y : int) : int := Wrd.shru x y
abbrev shr (x y : int) : int := Wrd.shr x y
abbrev rol (x y : int) : int := Wrd.rol x y
abbrev ror (x y : int) : int := Wrd.ror x y
abbrev rolm (x a m : int) : int := Wrd.rolm x a m
abbrev shrx (x y : int) : int := Wrd.shrx x y
abbrev mulhu (x y : int) : int := Wrd.mulhu x y
abbrev mulhs (x y : int) : int := Wrd.mulhs x y
abbrev negative (x : int) : int := Wrd.negative x
abbrev add_carry (x y cin : int) : int := Wrd.add_carry x y cin
abbrev add_overflow (x y cin : int) : int := Wrd.add_overflow x y cin
abbrev sub_borrow (x y bin : int) : int := Wrd.sub_borrow x y bin
abbrev sub_overflow (x y bin : int) : int := Wrd.sub_overflow x y bin
abbrev shr_carry (x y : int) : int := Wrd.shr_carry x y
abbrev zero_ext (n : Int) (x : int) : int := Wrd.zero_ext n x
abbrev sign_ext (n : Int) (x : int) : int := Wrd.sign_ext n x
abbrev one_bits (x : int) : List int := Wrd.one_bits x
abbrev is_power2 (x : int) : Option int := Wrd.is_power2 x
abbrev cmp (c : comparison) (x y : int) : Bool := Wrd.cmp c x y
abbrev cmpu (c : comparison) (x y : int) : Bool := Wrd.cmpu c x y
abbrev is_false (x : int) : Prop := Wrd.is_false x
abbrev is_true (x : int) : Prop := Wrd.is_true x
abbrev notbool (x : int) : int := Wrd.notbool x
abbrev divmodu2 (nhi nlo : int) (d : int) : Option (int × int) := Wrd.divmodu2 nhi nlo d
abbrev divmods2 (nhi nlo : int) (d : int) : Option (int × int) := Wrd.divmods2 nhi nlo d
abbrev eqm : Int → Int → Prop := Wrd.eqm 32
abbrev testbit (x : int) (i : Int) : Bool := Wrd.testbit x i
abbrev int_of_one_bits (l : List int) : int := Wrd.int_of_one_bits l
abbrev no_overlap (ofs1 : int) (sz1 : Int) (ofs2 : int) (sz2 : Int) : Bool := Wrd.no_overlap ofs1 sz1 ofs2 sz2
abbrev size (x : int) : Int := Wrd.size x
abbrev unsigned_bitfield_extract (pos width : Int) (n : int) : int := Wrd.unsigned_bitfield_extract pos width n
abbrev signed_bitfield_extract (pos width : Int) (n : int) : int := Wrd.signed_bitfield_extract pos width n
abbrev bitfield_insert (pos width : Int) (n p : int) : int := Wrd.bitfield_insert pos width n p

-- Lean: the theorems of `Make` that the Rocq development uses as `Int.x`, specialised
-- (`lean/support/MirrorSpecialize.lean`); the others are `Wrd.x`.
mirror_specialize CompCert.Wrd 32 CompCert.Int.int : wordsize_pos modulus_power modulus_pos mkint_eq
    half_modulus_power half_modulus_pos min_signed_neg wordsize_max_unsigned unsigned_repr_eq
    signed_repr_eq eqm_refl eqm_refl2 eqm_sym eqm_trans eqm_small_eq eqm_add eqm_neg eqm_sub
    eqm_mult eqm_samerepr eqm_unsigned_repr eqm_unsigned_repr_l eqm_unsigned_repr_r
    eqm_signed_unsigned unsigned_range unsigned_range_2 signed_range repr_unsigned repr_signed
    unsigned_repr signed_repr signed_eq_unsigned unsigned_zero signed_zero signed_mone one_not_zero
    unsigned_repr_wordsize eq_sym eq_spec eq_true eq_false eq_signed add_unsigned add_signed
    add_commut add_zero add_zero_l add_assoc add_neg_zero unsigned_add_carry neg_zero neg_involutive
    neg_add_distr sub_add_opp sub_idem sub_add_l sub_add_r sub_signed unsigned_sub_borrow mul_commut
    mul_zero mul_one mul_assoc mul_add_distr_l mul_add_distr_r mul_signed modu_divu mods_divs
    divu_one divs_one divmodu2_divu_modu divmods2_divs_mods testbit_repr same_bits_eq bits_above
    bits_zero bits_one bits_mone bits_signed bits_and bits_or bits_xor bits_not and_commut and_assoc
    and_zero and_mone and_idem or_commut or_assoc or_zero or_mone and_or_distrib xor_commut
    xor_assoc xor_zero xor_zero_l xor_idem xor_is_zero not_involutive not_or_and_not sub_add_not_3
    sub_borrow_add_carry add_is_or bits_shl bits_shru bits_shr shl_zero ltu_inv ltu_iwordsize_inv
    shl_shl sub_ltu shru_zero shru_shru shr_zero shr_shr shru_lt_zero shr_lt_zero bits_rol bits_ror
    shl_rolm shru_rolm rol_zero rolm_zero rolm_rolm or_rolm ror_rol_neg or_ror is_power2_range
    shl_mul mul_pow2 shru_div_two_p divu_pow2 shr_div_two_p divs_pow2 modu_and shrx_shr shrx_shr_2
    shrx_carry mulhu_zero mulhu_one mulhu_commut mulhs_zero bits_zero_ext bits_sign_ext
    sign_ext_below zero_ext_and zero_ext_mod zero_ext_widen sign_ext_widen sign_zero_ext_widen
    zero_ext_idem sign_ext_idem sign_ext_zero_ext sign_ext_shr_shl zero_ext_range eqmod_zero_ext
    sign_ext_range eqmod_sign_ext' one_bits_range one_bits_decomp negate_cmp negate_cmpu swap_cmp
    swap_cmpu lt_sub_overflow not_lt lt_not not_ltu ltu_not bits_size_2 size_range bits_size_4
    unsigned_bitfield_extract_by_shifts signed_bitfield_extract_by_shifts
    bitfield_insert_alternative

end CompCert.Int

namespace CompCert.Integers

open Coqlib Zbits

-- Rocq: Strategy 0 [Wordsize_32.wordsize].

abbrev int := Int.int

theorem int_wordsize_divides_modulus :
    (Int.wordsize : _root_.Int) ∣ Int.modulus :=
  ⟨two_p (32 - 5), by decide⟩

namespace Wordsize_8

def wordsize : Nat := 8
theorem wordsize_not_zero : wordsize ≠ 0 := by decide

end Wordsize_8

-- Lean: the module `Wordsize_8` as an instance of the class `WORDSIZE` (at the literal width).
instance : WORDSIZE 8 := ⟨Wordsize_8.wordsize_not_zero⟩

-- Rocq: Strategy opaque [Wordsize_8.wordsize].

end CompCert.Integers

-- Rocq: Module Byte := Make(Wordsize_8).

-- Lean: the functor application is a namespace of abbreviations specialising the generic
-- definitions of `Wrd` (`Make`) at width 8; the theorems of `Make` are specialised below for the
-- names that the Rocq development uses qualified by this module (ADAPTATIONS.md, "Integers").
namespace CompCert.Byte

open Integers

abbrev wordsize : Nat := Wrd.wordsize 8
abbrev zwordsize : Int := Wrd.zwordsize 8
abbrev modulus : Int := Wrd.modulus 8
abbrev half_modulus : Int := Wrd.half_modulus 8
abbrev max_unsigned : Int := Wrd.max_unsigned 8
abbrev max_signed : Int := Wrd.max_signed 8
abbrev min_signed : Int := Wrd.min_signed 8
abbrev int : Type := Wrd.int 8
abbrev mkint (intval : Int) (intrange : -1 < intval ∧ intval < modulus) : int := Wrd.mkint intval intrange
abbrev intval (n : int) : Int := Wrd.intval n
theorem intrange (n : int) : -1 < intval n ∧ intval n < modulus := Wrd.intrange n
abbrev Z_mod_modulus (x : Int) : Int := Wrd.Z_mod_modulus 8 x
abbrev unsigned (n : int) : Int := Wrd.unsigned n
abbrev signed (n : int) : Int := Wrd.signed n
abbrev repr (x : Int) : int := Wrd.repr 8 x
abbrev zero : int := Wrd.zero
abbrev one : int := Wrd.one
abbrev mone : int := Wrd.mone
abbrev iwordsize : int := Wrd.iwordsize 8
abbrev eq_dec (x y : int) : Decidable (x = y) := Wrd.eq_dec x y
abbrev eq (x y : int) : Bool := Wrd.eq x y
abbrev lt (x y : int) : Bool := Wrd.lt x y
abbrev ltu (x y : int) : Bool := Wrd.ltu x y
abbrev neg (x : int) : int := Wrd.neg x
abbrev add (x y : int) : int := Wrd.add x y
abbrev sub (x y : int) : int := Wrd.sub x y
abbrev mul (x y : int) : int := Wrd.mul x y
abbrev divs (x y : int) : int := Wrd.divs x y
abbrev mods (x y : int) : int := Wrd.mods x y
abbrev divu (x y : int) : int := Wrd.divu x y
abbrev modu (x y : int) : int := Wrd.modu x y
abbrev and (x y : int) : int := Wrd.and x y
abbrev or (x y : int) : int := Wrd.or x y
abbrev xor (x y : int) : int := Wrd.xor x y
abbrev not (x : int) : int := Wrd.not x
abbrev shl (x y : int) : int := Wrd.shl x y
abbrev shru (x y : int) : int := Wrd.shru x y
abbrev shr (x y : int) : int := Wrd.shr x y
abbrev rol (x y : int) : int := Wrd.rol x y
abbrev ror (x y : int) : int := Wrd.ror x y
abbrev rolm (x a m : int) : int := Wrd.rolm x a m
abbrev shrx (x y : int) : int := Wrd.shrx x y
abbrev mulhu (x y : int) : int := Wrd.mulhu x y
abbrev mulhs (x y : int) : int := Wrd.mulhs x y
abbrev negative (x : int) : int := Wrd.negative x
abbrev add_carry (x y cin : int) : int := Wrd.add_carry x y cin
abbrev add_overflow (x y cin : int) : int := Wrd.add_overflow x y cin
abbrev sub_borrow (x y bin : int) : int := Wrd.sub_borrow x y bin
abbrev sub_overflow (x y bin : int) : int := Wrd.sub_overflow x y bin
abbrev shr_carry (x y : int) : int := Wrd.shr_carry x y
abbrev zero_ext (n : Int) (x : int) : int := Wrd.zero_ext n x
abbrev sign_ext (n : Int) (x : int) : int := Wrd.sign_ext n x
abbrev one_bits (x : int) : List int := Wrd.one_bits x
abbrev is_power2 (x : int) : Option int := Wrd.is_power2 x
abbrev cmp (c : comparison) (x y : int) : Bool := Wrd.cmp c x y
abbrev cmpu (c : comparison) (x y : int) : Bool := Wrd.cmpu c x y
abbrev is_false (x : int) : Prop := Wrd.is_false x
abbrev is_true (x : int) : Prop := Wrd.is_true x
abbrev notbool (x : int) : int := Wrd.notbool x
abbrev divmodu2 (nhi nlo : int) (d : int) : Option (int × int) := Wrd.divmodu2 nhi nlo d
abbrev divmods2 (nhi nlo : int) (d : int) : Option (int × int) := Wrd.divmods2 nhi nlo d
abbrev eqm : Int → Int → Prop := Wrd.eqm 8
abbrev testbit (x : int) (i : Int) : Bool := Wrd.testbit x i
abbrev int_of_one_bits (l : List int) : int := Wrd.int_of_one_bits l
abbrev no_overlap (ofs1 : int) (sz1 : Int) (ofs2 : int) (sz2 : Int) : Bool := Wrd.no_overlap ofs1 sz1 ofs2 sz2
abbrev size (x : int) : Int := Wrd.size x
abbrev unsigned_bitfield_extract (pos width : Int) (n : int) : int := Wrd.unsigned_bitfield_extract pos width n
abbrev signed_bitfield_extract (pos width : Int) (n : int) : int := Wrd.signed_bitfield_extract pos width n
abbrev bitfield_insert (pos width : Int) (n p : int) : int := Wrd.bitfield_insert pos width n p

-- Lean: the theorems of `Make` that the Rocq development uses as `Byte.x`, specialised
-- (`lean/support/MirrorSpecialize.lean`); the others are `Wrd.x`.
mirror_specialize CompCert.Wrd 8 CompCert.Byte.int : Z_mod_modulus_eq eqm_samerepr unsigned_range
    unsigned_range_2 repr_unsigned

end CompCert.Byte

namespace CompCert.Integers

-- Rocq: Strategy 0 [Wordsize_8.wordsize].

abbrev byte := Byte.int

namespace Wordsize_64

def wordsize : Nat := 64
theorem wordsize_not_zero : wordsize ≠ 0 := by decide

end Wordsize_64

-- Lean: the module `Wordsize_64` as an instance of the class `WORDSIZE` (at the literal width).
instance : WORDSIZE 64 := ⟨Wordsize_64.wordsize_not_zero⟩

-- Rocq: Strategy opaque [Wordsize_64.wordsize].

end CompCert.Integers

namespace CompCert.Int64

open Integers Coqlib Zbits

-- Rocq: Include Make(Wordsize_64).
-- Lean: the functor application is a namespace of abbreviations specialising the generic
-- definitions of `Wrd` (`Make`) at width 64; the theorems of `Make` are specialised below for the
-- names that the Rocq development uses qualified by this module (ADAPTATIONS.md, "Integers").
abbrev wordsize : Nat := Wrd.wordsize 64
abbrev zwordsize : Int := Wrd.zwordsize 64
abbrev modulus : Int := Wrd.modulus 64
abbrev half_modulus : Int := Wrd.half_modulus 64
abbrev max_unsigned : Int := Wrd.max_unsigned 64
abbrev max_signed : Int := Wrd.max_signed 64
abbrev min_signed : Int := Wrd.min_signed 64
abbrev int : Type := Wrd.int 64
abbrev mkint (intval : Int) (intrange : -1 < intval ∧ intval < modulus) : int := Wrd.mkint intval intrange
abbrev intval (n : int) : Int := Wrd.intval n
theorem intrange (n : int) : -1 < intval n ∧ intval n < modulus := Wrd.intrange n
abbrev Z_mod_modulus (x : Int) : Int := Wrd.Z_mod_modulus 64 x
abbrev unsigned (n : int) : Int := Wrd.unsigned n
abbrev signed (n : int) : Int := Wrd.signed n
abbrev repr (x : Int) : int := Wrd.repr 64 x
abbrev zero : int := Wrd.zero
abbrev one : int := Wrd.one
abbrev mone : int := Wrd.mone
abbrev iwordsize : int := Wrd.iwordsize 64
abbrev eq_dec (x y : int) : Decidable (x = y) := Wrd.eq_dec x y
abbrev eq (x y : int) : Bool := Wrd.eq x y
abbrev lt (x y : int) : Bool := Wrd.lt x y
abbrev ltu (x y : int) : Bool := Wrd.ltu x y
abbrev neg (x : int) : int := Wrd.neg x
abbrev add (x y : int) : int := Wrd.add x y
abbrev sub (x y : int) : int := Wrd.sub x y
abbrev mul (x y : int) : int := Wrd.mul x y
abbrev divs (x y : int) : int := Wrd.divs x y
abbrev mods (x y : int) : int := Wrd.mods x y
abbrev divu (x y : int) : int := Wrd.divu x y
abbrev modu (x y : int) : int := Wrd.modu x y
abbrev and (x y : int) : int := Wrd.and x y
abbrev or (x y : int) : int := Wrd.or x y
abbrev xor (x y : int) : int := Wrd.xor x y
abbrev not (x : int) : int := Wrd.not x
abbrev shl (x y : int) : int := Wrd.shl x y
abbrev shru (x y : int) : int := Wrd.shru x y
abbrev shr (x y : int) : int := Wrd.shr x y
abbrev rol (x y : int) : int := Wrd.rol x y
abbrev ror (x y : int) : int := Wrd.ror x y
abbrev rolm (x a m : int) : int := Wrd.rolm x a m
abbrev shrx (x y : int) : int := Wrd.shrx x y
abbrev mulhu (x y : int) : int := Wrd.mulhu x y
abbrev mulhs (x y : int) : int := Wrd.mulhs x y
abbrev negative (x : int) : int := Wrd.negative x
abbrev add_carry (x y cin : int) : int := Wrd.add_carry x y cin
abbrev add_overflow (x y cin : int) : int := Wrd.add_overflow x y cin
abbrev sub_borrow (x y bin : int) : int := Wrd.sub_borrow x y bin
abbrev sub_overflow (x y bin : int) : int := Wrd.sub_overflow x y bin
abbrev shr_carry (x y : int) : int := Wrd.shr_carry x y
abbrev zero_ext (n : Int) (x : int) : int := Wrd.zero_ext n x
abbrev sign_ext (n : Int) (x : int) : int := Wrd.sign_ext n x
abbrev one_bits (x : int) : List int := Wrd.one_bits x
abbrev is_power2 (x : int) : Option int := Wrd.is_power2 x
abbrev cmp (c : comparison) (x y : int) : Bool := Wrd.cmp c x y
abbrev cmpu (c : comparison) (x y : int) : Bool := Wrd.cmpu c x y
abbrev is_false (x : int) : Prop := Wrd.is_false x
abbrev is_true (x : int) : Prop := Wrd.is_true x
abbrev notbool (x : int) : int := Wrd.notbool x
abbrev divmodu2 (nhi nlo : int) (d : int) : Option (int × int) := Wrd.divmodu2 nhi nlo d
abbrev divmods2 (nhi nlo : int) (d : int) : Option (int × int) := Wrd.divmods2 nhi nlo d
abbrev eqm : Int → Int → Prop := Wrd.eqm 64
abbrev testbit (x : int) (i : Int) : Bool := Wrd.testbit x i
abbrev int_of_one_bits (l : List int) : int := Wrd.int_of_one_bits l
abbrev no_overlap (ofs1 : int) (sz1 : Int) (ofs2 : int) (sz2 : Int) : Bool := Wrd.no_overlap ofs1 sz1 ofs2 sz2
abbrev size (x : int) : Int := Wrd.size x
abbrev unsigned_bitfield_extract (pos width : Int) (n : int) : int := Wrd.unsigned_bitfield_extract pos width n
abbrev signed_bitfield_extract (pos width : Int) (n : int) : int := Wrd.signed_bitfield_extract pos width n
abbrev bitfield_insert (pos width : Int) (n p : int) : int := Wrd.bitfield_insert pos width n p

-- Lean: the theorems of `Make` that the Rocq development uses as `Int64.x`, specialised
-- (`lean/support/MirrorSpecialize.lean`); the others are `Wrd.x`.
mirror_specialize CompCert.Wrd 64 CompCert.Int64.int : modulus_power modulus_pos half_modulus_pos
    min_signed_neg unsigned_repr_eq signed_repr_eq eqm_refl eqm_refl2 eqm_sym eqm_trans eqm_small_eq
    eqm_add eqm_neg eqm_sub eqm_mult same_bits_eqm eqm_samerepr eqm_unsigned_repr
    eqm_unsigned_repr_l eqm_unsigned_repr_r eqm_signed_unsigned unsigned_range unsigned_range_2
    signed_range repr_unsigned repr_signed unsigned_repr signed_repr unsigned_one signed_zero
    signed_mone one_not_zero eq_sym eq_spec eq_true eq_false add_unsigned add_signed add_commut
    add_zero add_zero_l add_assoc neg_zero neg_involutive neg_add_distr sub_zero_l sub_add_opp
    sub_add_l sub_add_r mul_commut mul_zero mul_one mul_assoc mul_add_distr_l mul_add_distr_r
    modu_divu mods_divs divu_one divs_one divmodu2_divu_modu divmods2_divs_mods testbit_repr
    same_bits_eq bits_above bits_zero bits_one bits_mone bits_signed bits_and bits_or bits_xor
    and_commut and_assoc and_zero and_mone and_idem or_commut or_assoc or_zero or_mone xor_commut
    xor_assoc xor_zero xor_idem xor_zero_equal not_involutive not_or_and_not shl_zero ltu_inv
    shru_zero shr_zero shru_lt_zero shr_lt_zero bits_rol bits_ror shl_rolm shru_rolm rol_zero
    rolm_zero ror_rol_neg modu_and bits_zero_ext zero_ext_and negate_cmp negate_cmpu swap_cmp
    swap_cmpu lt_sub_overflow not_lt lt_not not_ltu ltu_not bits_size_2 size_range bits_size_4

/-- Shifts with amount given as a 32-bit integer -/

def iwordsize' : Int.int := Int.repr zwordsize

-- Rocq: `repr (Z.shiftl (unsigned x) (Int.unsigned y))`; Lean: the amount is tested against the
-- word size first, as in `shl`.
def shl' (x : int) (y : Int.int) : int :=
  let n := y.toNat
  if n ≥ 64 then zero else x <<< n

-- Rocq: `repr (Z.shiftr (unsigned x) (Int.unsigned y))`.
def shru' (x : int) (y : Int.int) : int :=
  let n := y.toNat
  if n ≥ 64 then zero else x >>> n

-- Rocq: `repr (Z.shiftr (signed x) (Int.unsigned y))`.
def shr' (x : int) (y : Int.int) : int :=
  let n := y.toNat
  if n ≥ 64 then (if signed x < 0 then mone else zero)
  else BitVec.sshiftRight x n

def rol' (x : int) (y : Int.int) : int :=
  rol x (repr (Int.unsigned y))

def ror' (x : int) (y : Int.int) : int :=
  ror x (repr (Int.unsigned y))

def shrx' (x : int) (y : Int.int) : int :=
  divs x (shl' one y)

def shr_carry' (x : int) (y : Int.int) : int :=
  if lt x zero && !(eq (and x (sub (shl' one y) one)) zero)
  then one else zero

-- Lean: `testbit` on the bit vector, and the bits beyond the word.
private theorem tb_fg (x : int) (i : _root_.Int) (hi : 0 ≤ i) : testbit x i = x.getLsbD i.toNat :=
  Wrd.testbit_eq_getLsbD x i hi

private theorem tb_out_fg (x : int) (i : _root_.Int) (hi : ¬ (0 ≤ i ∧ i < 64)) : testbit x i = false := by
  by_cases h : i < 0
  · exact Wrd.bits_below x i h
  · exact Wrd.bits_above x i (by simp [Wrd.zwordsize]; omega)

-- Lean: the abbreviations at width 64 and 32, as equations.
private theorem hu_fg (y : Int.int) : Int.unsigned y = (y.toNat : _root_.Int) := rfl
private theorem hz_fg : zwordsize = 64 := rfl

theorem bits_shl' :
    ∀ (x : int) (y : Int.int) i,
    0 ≤ i ∧ i < zwordsize →
    testbit (shl' x y) i =
    if i < Int.unsigned y then false else testbit x (i - Int.unsigned y) := by
  intro x y i ⟨h1, h2⟩
  have hu := hu_fg y; have hz := hz_fg
  rw [tb_fg _ _ h1]
  unfold shl'
  simp only
  by_cases hy : y.toNat ≥ 64
  · rw [if_pos hy, if_pos (by omega)]; simp [Wrd.zero]
  · rw [if_neg hy, BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < Int.unsigned y
    · rw [if_pos hlt]; simp [show i.toNat < y.toNat by omega]
    · rw [if_neg hlt, tb_fg _ _ (by omega)]
      simp [show i.toNat < 64 by omega, show ¬ i.toNat < y.toNat by omega,
        show (i - Int.unsigned y).toNat = i.toNat - y.toNat by omega]

theorem bits_shru' :
    ∀ (x : int) (y : Int.int) i,
    0 ≤ i ∧ i < zwordsize →
    testbit (shru' x y) i =
    if i + Int.unsigned y < zwordsize then testbit x (i + Int.unsigned y) else false := by
  intro x y i ⟨h1, h2⟩
  have hu := hu_fg y; have hz := hz_fg
  rw [tb_fg _ _ h1]
  unfold shru'
  simp only
  by_cases hy : y.toNat ≥ 64
  · rw [if_pos hy, if_neg (by omega)]; simp [Wrd.zero]
  · rw [if_neg hy, BitVec.getLsbD_ushiftRight]
    by_cases hlt : i + Int.unsigned y < zwordsize
    · rw [if_pos hlt, tb_fg _ _ (by omega)]; congr 1; omega
    · rw [if_neg hlt]; exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem bits_shr' :
    ∀ (x : int) (y : Int.int) i,
    0 ≤ i ∧ i < zwordsize →
    testbit (shr' x y) i =
    testbit x (if i + Int.unsigned y < zwordsize then i + Int.unsigned y else zwordsize - 1) := by
  intro x y i ⟨h1, h2⟩
  have hu := hu_fg y; have hz := hz_fg
  have hm : x.msb = x.getLsbD 63 := BitVec.msb_eq_getLsbD_last x
  have hlast : (if i + Int.unsigned y < zwordsize then i + Int.unsigned y else zwordsize - 1)
      = if i + Int.unsigned y < zwordsize then i + Int.unsigned y else 63 := by
    rw [hz, show (64 : _root_.Int) - 1 = 63 from rfl]
  rw [hlast, tb_fg _ _ h1, tb_fg _ _ (by split <;> omega)]
  unfold shr'
  simp only
  by_cases hy : y.toNat ≥ 64
  · rw [if_pos hy, if_neg (show ¬ (i + Int.unsigned y < zwordsize) by omega),
      show ((63 : _root_.Int)).toNat = 63 from rfl, ← hm]
    by_cases hn : signed x < 0
    · rw [if_pos hn]
      have : x.msb = true :=
        BitVec.msb_eq_true_iff_two_mul_ge.mpr ((BitVec.toInt_neg_iff (x := x)).mp hn)
      simp only [mone, Wrd.mone, BitVec.getLsbD_allOnes, this]; simp; omega
    · rw [if_neg hn]
      have : x.msb = false := by
        cases hb : x.msb
        · rfl
        · exact absurd ((BitVec.toInt_neg_iff (x := x)).mpr
            (BitVec.msb_eq_true_iff_two_mul_ge.mp hb)) hn
      rw [this]; simp [zero, Wrd.zero]
  · rw [if_neg hy, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    by_cases hlt : i + Int.unsigned y < zwordsize
    · rw [if_pos hlt]
      simp only [show ¬ 64 ≤ i.toNat by omega, show y.toNat + i.toNat < 64 by omega,
        decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]
      congr 1; omega
    · rw [if_neg hlt]
      simp only [show ¬ 64 ≤ i.toNat by omega, show ¬ y.toNat + i.toNat < 64 by omega,
        decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]
      rfl

theorem int_unsigned_range :
    ∀ x : Int.int, 0 ≤ Int.unsigned x ∧ Int.unsigned x ≤ max_unsigned := by
  intro x
  have := x.isLt
  simp only [Int.unsigned, Wrd.unsigned, max_unsigned, Wrd.max_unsigned, Wrd.modulus, two_power_nat]
  constructor
  · omega
  · have : (x.toNat : _root_.Int) < 2 ^ 32 := by exact_mod_cast this
    have h2 : (2 : _root_.Int) ^ 32 < 2 ^ 64 := by decide
    omega

theorem int_unsigned_repr :
    ∀ x : Int.int, unsigned (repr (Int.unsigned x)) = Int.unsigned x := by
  intro x; exact Wrd.unsigned_repr _ (int_unsigned_range x)

theorem bits_rol' :
    ∀ (x : int) (y : Int.int) i,
    0 ≤ i ∧ i < zwordsize →
    testbit (rol' x y) i = testbit x (zmod (i - Int.unsigned y) zwordsize) := by
  intro x y i ⟨h1, h2⟩
  have hu := hu_fg y; have hz := hz_fg
  have hr : (Wrd.repr 64 (Int.unsigned y)).toNat = y.toNat := by
    have h' : ((Wrd.repr 64 (Int.unsigned y)).toNat : _root_.Int) = (y.toNat : _root_.Int) :=
      int_unsigned_repr y
    exact_mod_cast h'
  rw [hz, zmod, Int.fmod_eq_emod_of_nonneg _ (by decide), tb_fg _ _ h1,
    tb_fg _ _ (Int.emod_nonneg _ (by decide))]
  simp only [rol', rol, Wrd.rol, repr, hr, show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h0
    congr 1; simp only [beq_iff_eq] at h0; omega
  · rename_i h0
    simp only [beq_iff_eq] at h0
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases hl : i.toNat < y.toNat % 64
    · simp only [show i.toNat < 64 by omega, hl, decide_true, Bool.not_true, Bool.and_false,
        Bool.false_and, Bool.false_or]
      congr 1; omega
    · simp only [show i.toNat < 64 by omega, hl, decide_true, decide_false, Bool.not_false,
        Bool.true_and]
      rw [BitVec.getLsbD_of_ge x (64 - y.toNat % 64 + i.toNat) (by omega), Bool.or_false]
      congr 1; omega

-- Lean: the 32-bit shift amount widened to 64 bits keeps its value.
private theorem toNat_repr_uy_fg (y : Int.int) :
    (Wrd.repr 64 (Int.unsigned y)).toNat = y.toNat := by
  have h' : ((Wrd.repr 64 (Int.unsigned y)).toNat : _root_.Int) = (y.toNat : _root_.Int) :=
    int_unsigned_repr y
  exact_mod_cast h'

theorem shl'_mul_two_p :
    ∀ (x : int) (y : Int.int),
    shl' x y = mul x (repr (two_p (Int.unsigned y))) := by
  intro x y
  have htp : two_p (Int.unsigned y) = ((2 ^ y.toNat : Nat) : _root_.Int) := by
    rw [hu_fg]; unfold two_p; rw [if_neg (by omega)]; simp
  rw [htp]
  apply BitVec.eq_of_toNat_eq
  simp only [mul, Wrd.mul, repr, Wrd.repr, BitVec.toNat_mul, BitVec.toNat_ofInt]
  rw [← Int.natCast_emod, Int.toNat_natCast]
  unfold shl'
  simp only
  split
  · rename_i hy
    have : 2 ^ y.toNat % 2 ^ 64 = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
    simp [this, Wrd.zero]
  · rename_i hy
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega) : 2 ^ y.toNat < 2 ^ 64)]

theorem shl'_one_two_p :
    ∀ y, shl' one y = repr (two_p (Int.unsigned y)) := by
  intro y; rw [shl'_mul_two_p]; exact BitVec.one_mul _

theorem shl'_mul :
    ∀ (x : int) (y : Int.int),
    shl' x y = mul x (shl' one y) := by
  intro x y; rw [shl'_one_two_p]; exact shl'_mul_two_p x y

theorem shl'_zero :
    ∀ x, shl' x Int.zero = x := by
  intro x; simp [shl', Int.zero, Wrd.zero]

theorem shru'_zero :
    ∀ x, shru' x Int.zero = x := by
  intro x; simp [shru', Int.zero, Wrd.zero]

theorem shr'_zero :
    ∀ x, shr' x Int.zero = x := by
  intro x; simp [shr', Int.zero, Wrd.zero]

theorem shrx'_zero :
    ∀ x, shrx' x Int.zero = x := by
  intro x
  rw [shrx', shl'_zero]
  show Wrd.repr 64 (zquot (Wrd.signed x) (Wrd.signed (one : int))) = x
  rw [show Wrd.signed (one : int) = 1 from Wrd.signed_one (by decide), zquot, Int.tdiv_one]
  exact Wrd.repr_signed x

-- Lean: `1 <<< n` as a signed 64-bit integer (`n < 63`).
private theorem signed_shl'_one_fg (y : Int.int) (hy : y.toNat < 63) :
    signed (shl' one y) = ((2 ^ y.toNat : Nat) : _root_.Int) := by
  have hone : ((1 : BitVec 64) <<< y.toNat) = BitVec.ofNat 64 (2 ^ y.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [shl', one, Wrd.one, if_neg (show ¬ y.toNat ≥ 64 by omega), hone, signed,
    Wrd.signed]
  rw [show (BitVec.ofNat 64 (2 ^ y.toNat)) = BitVec.ofInt 64 (((2 ^ y.toNat : Nat) : _root_.Int))
    by rw [BitVec.ofInt_natCast], BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le
  · have := Nat.two_pow_pos y.toNat; omega
  · have hp : (2 : Nat) ^ y.toNat < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) hy
    have : (((2 ^ 64 : Nat) : _root_.Int) + 1) / 2 = 9223372036854775808 := by decide
    rw [this]
    have hp' : ((2 ^ y.toNat : Nat) : _root_.Int) < ((2 ^ 63 : Nat) : _root_.Int) := by
      exact_mod_cast hp
    have : ((2 ^ 63 : Nat) : _root_.Int) = 9223372036854775808 := by decide
    omega

theorem shrx'_carry :
    ∀ (x : int) (y : Int.int),
    Int.ltu y (Int.repr 63) = true →
    shrx' x y = add (shr' x y) (shr_carry' x y) := by
  intro x y h
  have hy : y.toNat < 63 := by
    simp only [Int.ltu, Wrd.ltu, Int.repr, Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt,
      decide_eq_true_eq] at h
    have : ((63 : _root_.Int) % ((2 ^ 32 : Nat) : _root_.Int)).toNat = 63 := by decide
    rw [this] at h; omega
  obtain ⟨d, hd⟩ : ∃ d : _root_.Int, d = ((2 ^ y.toNat : Nat) : _root_.Int) := ⟨_, rfl⟩
  have hdpos : 0 < d := by have := Nat.two_pow_pos y.toNat; omega
  -- the left-hand side
  have hl : shrx' x y = repr (zquot (signed x) d) := by
    rw [hd, shrx', ← signed_shl'_one_fg y hy]; rfl
  -- the arithmetic shift
  have hs : signed (shr' x y) = signed x / d := by
    rw [hd]
    simp only [shr', if_neg (show ¬ y.toNat ≥ 64 by omega), signed, Wrd.signed]
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  -- the carry
  have hlow : (eq (and x (sub (shl' one y) one)) zero) = decide (signed x % d = 0) := by
    have hone : ((1 : BitVec 64) <<< y.toNat) - 1 = BitVec.ofNat 64 (2 ^ y.toNat - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le]
      · simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega) : 2 ^ y.toNat < 2 ^ 64)]
        rw [Nat.mod_eq_of_lt (by have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show y.toNat < 64 by omega); omega)]
      · simp [BitVec.le_def, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega) : 2 ^ y.toNat < 2 ^ 64)]
        exact Nat.one_le_two_pow
    simp only [eq, Wrd.eq, and, Wrd.and, sub, Wrd.sub, shl', one, Wrd.one,
      if_neg (show ¬ y.toNat ≥ 64 by omega), hone, zero, Wrd.zero]
    have hm : (x &&& BitVec.ofNat 64 (2 ^ y.toNat - 1)).toNat = x.toNat % 2 ^ y.toNat := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show y.toNat < 64 by omega); omega),
        Nat.and_two_pow_sub_one_eq_mod]
    have hsx : signed x % d = ((x.toNat % 2 ^ y.toNat : Nat) : _root_.Int) := by
      rw [hd]; simp only [signed, Wrd.signed, BitVec.toInt_eq_toNat_cond]
      have hdv : ((2 ^ y.toNat : Nat) : _root_.Int) ∣ ((2 ^ 64 : Nat) : _root_.Int) := by
        exact_mod_cast Nat.pow_dvd_pow 2 (show y.toNat ≤ 64 by omega)
      split
      · exact (Int.natCast_emod _ _).symm
      · rw [Int.sub_emod, Int.emod_eq_zero_of_dvd hdv, Int.sub_zero, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
        exact (Int.natCast_emod _ _).symm
    rw [hsx]
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h0; have := congrArg BitVec.toNat h0; rw [hm] at this; simp at this; omega
    · intro h0; apply BitVec.eq_of_toNat_eq; rw [hm]; simp; omega
  have hcar : signed (shr_carry' x y) = if signed x < 0 ∧ signed x % d ≠ 0 then 1 else 0 := by
    rw [shr_carry', hlow]
    by_cases hneg : signed x < 0
    · by_cases hz : signed x % d = 0
      · simp [hneg, hz, lt, Wrd.lt, Wrd.signed_zero]
      · have : lt x zero = true := by simpa [lt, Wrd.lt, Wrd.signed_zero] using hneg
        simp only [this, hz, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte]
        rw [if_pos ⟨hneg, hz⟩]; exact Wrd.signed_one (by decide)
    · have : lt x zero = false := by simpa [lt, Wrd.lt, Wrd.signed_zero] using hneg
      simp only [this, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by omega)]; exact Wrd.signed_zero
  rw [hl, show add (shr' x y) (shr_carry' x y) =
      Wrd.repr 64 (signed (shr' x y) + signed (shr_carry' x y)) from Wrd.add_signed _ _, hs, hcar]
  congr 1
  rw [Zquot_Zdiv _ _ hdpos]
  by_cases hneg : signed x < 0
  · rw [if_pos hneg, show signed x + d - 1 = signed x + (d - 1) by omega, Zdiv_shift _ _ hdpos]
    simp only [zdiv, zmod, Int.fdiv_eq_ediv_of_nonneg _ (show 0 ≤ d by omega),
      Int.fmod_eq_emod_of_nonneg _ (show 0 ≤ d by omega)]
    by_cases hz : signed x % d = 0
    · simp [hz]
    · simp [hz, hneg]
  · rw [if_neg hneg, zdiv, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; simp [hneg]

private theorem tdivEqAdjustedEdiv_fg (a d : Int) (ha : a < 0) (hd : 0 < d) :
    a.tdiv d = (a + d - 1) / d := by
  rw [Int.tdiv_eq_ediv]
  simp only [show ¬ 0 ≤ a by omega, false_or]
  rw [Int.sign_eq_one_iff_pos.mpr hd]
  by_cases hdiv : d ∣ a
  · rw [if_pos hdiv]
    obtain ⟨q, rfl⟩ := hdiv
    have hd0 : d ≠ 0 := by omega
    rw [show d * q + d - 1 = d * q + (d - 1) by omega]
    rw [Int.add_ediv_of_dvd_left (by exact ⟨q, by simp⟩)]
    rw [Int.mul_ediv_cancel_left q hd0]
    have hz : (d - 1) / d = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hz]
  · rw [if_neg hdiv]
    let q := a / d
    let r := a % d
    have hr0 : 0 < r :=
      (Int.emod_pos_of_not_dvd hdiv).resolve_left (by omega)
    have hrlt : r < d := Int.emod_lt_of_pos a hd
    have haeq : q * d + r = a := by
      dsimp [q, r]
      exact Int.ediv_mul_add_emod a d
    have hd0 : d ≠ 0 := by omega
    have heq : a + d - 1 = d * (q + 1) + (r - 1) := by
      rw [← haeq]
      simp [Int.mul_add, Int.mul_comm]
      omega
    rw [heq, Int.add_ediv_of_dvd_left (by exact ⟨q + 1, by simp⟩)]
    rw [Int.mul_ediv_cancel_left (q + 1) hd0]
    have hz : (r - 1) / d = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hz]
    simp [q]

private theorem powWord64ToInt_fg (k : Nat) (hk : k < 63) :
    (BitVec.ofNat 64 (2 ^ k)).toInt = (2 ^ k : Nat) := by
  change (BitVec.ofInt 64 (2 ^ k : Int)).toInt = (2 ^ k : Nat)
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le
  · have hp0 : (0 : Int) ≤ (2 : Int) ^ k := Int.pow_nonneg (by decide)
    omega
  · have hp : (2 : Nat) ^ k < 2 ^ 63 :=
      Nat.pow_lt_pow_right (by decide) hk
    have hhalf : (((2 ^ 64 : Nat) : Int) + 1) / 2 =
        9223372036854775808 := by decide
    rw [hhalf]
    have hp' : ((2 ^ k : Nat) : Int) < ((2 ^ 63 : Nat) : Int) :=
      Int.ofNat_lt.mpr hp
    have hpow : ((2 ^ 63 : Nat) : Int) = 9223372036854775808 := by decide
    rwa [hpow] at hp'

private theorem shrxShr64Core_fg (x n : I64) (hn : n.toNat < 63) :
    Wrd.shrx x n = Wrd.shr
      (if Wrd.lt x (0#64) then x + (Wrd.shl (1 : I64) n - 1) else x) n := by
  have hone : ((1 : BitVec 64) <<< n.toNat) =
      BitVec.ofNat 64 (2 ^ n.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hd := powWord64ToInt_fg n.toNat hn
  unfold Wrd.shrx Wrd.divs Wrd.shl Wrd.one Wrd.shr Wrd.lt
  simp only [if_neg (by omega : ¬ n.toNat ≥ 64), hone, Wrd.signed]
  unfold Wrd.repr zquot
  rw [BitVec.sshiftRight_eq]
  congr 1
  rw [hd, Int.shiftRight_eq_div_pow]
  change x.toInt.tdiv ((2 ^ n.toNat : Nat) : Int) = _
  by_cases hx : x.toInt < 0
  · rw [if_pos (by exact decide_eq_true (by simpa using hx))]
    have hdm1 : (BitVec.ofNat 64 (2 ^ n.toNat) - 1).toInt =
        ((2 ^ n.toNat : Nat) : Int) - 1 := by
      have honeInt : (1 : I64).toInt = 1 := by decide
      rw [BitVec.toInt_sub, hd, honeInt]
      change Int.bmod (((2 ^ n.toNat : Nat) : Int) - 1) (2 ^ 64) =
        ((2 ^ n.toNat : Nat) : Int) - 1
      apply Int.bmod_eq_of_le
      · have hp0 : 0 < ((2 ^ n.toNat : Nat) : Int) := by
          exact_mod_cast Nat.two_pow_pos n.toNat
        have hmod : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
        rw [hmod]
        omega
      · have hp := Nat.pow_lt_pow_right (show 1 < 2 by decide) hn
        have hpow : ((2 ^ 63 : Nat) : Int) = 9223372036854775808 := by decide
        have hp' : ((2 ^ n.toNat : Nat) : Int) < ((2 ^ 63 : Nat) : Int) :=
          Int.ofNat_lt.mpr hp
        rw [hpow] at hp'
        omega
    have hadj : (x + (BitVec.ofNat 64 (2 ^ n.toNat) - 1)).toInt =
        x.toInt + ((2 ^ n.toNat : Nat) : Int) - 1 := by
      rw [BitVec.toInt_add, hdm1]
      rw [show x.toInt + (((2 ^ n.toNat : Nat) : Int) - 1) =
          x.toInt + ((2 ^ n.toNat : Nat) : Int) - 1 by omega]
      change Int.bmod
          (x.toInt + ((2 ^ n.toNat : Nat) : Int) - 1) (2 ^ 64) =
        x.toInt + ((2 ^ n.toNat : Nat) : Int) - 1
      apply Int.bmod_eq_of_le
      · have hxlo := BitVec.le_toInt x
        have hp0 : 0 < ((2 ^ n.toNat : Nat) : Int) := by
          exact_mod_cast Nat.two_pow_pos n.toNat
        have hmod : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
        rw [hmod]
        omega
      · have hp := Nat.pow_lt_pow_right (show 1 < 2 by decide) hn
        have hp' : ((2 ^ n.toNat : Nat) : Int) < ((2 ^ 63 : Nat) : Int) :=
          Int.ofNat_lt.mpr hp
        have hpow : ((2 ^ 63 : Nat) : Int) = 9223372036854775808 := by decide
        rw [hpow] at hp'
        omega
    rw [hadj]
    have hpowPos : 0 < ((2 ^ n.toNat : Nat) : Int) := by
      exact_mod_cast Nat.two_pow_pos n.toNat
    exact tdivEqAdjustedEdiv_fg _ _ hx hpowPos
  · rw [if_neg (by simpa using hx)]
    exact Int.tdiv_eq_ediv_of_nonneg (Int.le_of_not_gt hx)

private theorem shrTop64_fg (x : I64) :
    Wrd.shr x (Wrd.repr 64 63) = if Wrd.signed x < 0 then Wrd.mone else 0 := by
  unfold Wrd.shr
  simp only [Wrd.repr, BitVec.toNat_ofInt]
  change BitVec.sshiftRight x 63 = _
  rw [BitVec.sshiftRight_eq, Int.shiftRight_eq_div_pow]
  have hpow : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
  rw [hpow]
  change BitVec.ofInt 64 (x.toInt / (9223372036854775808 : Int)) =
    if Wrd.signed x < 0 then Wrd.mone else 0
  have hlo := BitVec.le_toInt x
  have hhi := BitVec.toInt_lt (x := x)
  simp only [show 2 ^ (64 - 1) = (9223372036854775808 : Int) by decide]
    at hlo hhi
  by_cases hn : x.toInt < 0
  · rw [if_pos (show Wrd.signed x < 0 by exact hn)]
    have hneg : -x.toInt > 0 := by omega
    have hle : -x.toInt ≤ 9223372036854775808 := by omega
    by_cases heq : -x.toInt = 9223372036854775808
    · rw [show x.toInt = -9223372036854775808 by omega]
      decide
    · have hlt : -x.toInt < 9223372036854775808 := by omega
      rw [show x.toInt = -(-x.toInt) by omega, Int.neg_ediv]
      have hz : (-x.toInt) / 9223372036854775808 = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) hlt
      have hndiv : ¬ (9223372036854775808 : Int) ∣ -x.toInt := by
        intro hd
        obtain ⟨k, hk⟩ := hd
        have : k = 0 := by omega
        subst k
        omega
      rw [hz, if_neg hndiv]
      decide
  · rw [if_neg (show ¬ Wrd.signed x < 0 by exact hn)]
    have hnonneg : 0 ≤ x.toInt := by omega
    have hz : x.toInt / 9223372036854775808 = 0 :=
      Int.ediv_eq_zero_of_lt hnonneg hhi
    rw [hz]
    rfl

private theorem allOnesDivPow64_fg (k : Nat) (hk : k < 64) :
    (2 ^ 64 - 1) / 2 ^ (64 - k) = 2 ^ k - 1 := by
  have hk' : k ≤ 64 := Nat.le_of_lt hk
  have hdpos : 0 < 2 ^ (64 - k) := Nat.two_pow_pos _
  have hppos : 0 < 2 ^ k := Nat.two_pow_pos _
  have hprod : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by
    rw [← Nat.pow_add]
    congr 1
    omega
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul]
    rw [hprod]
    omega
  · have hone : 2 ^ k - 1 + 1 = 2 ^ k := by omega
    rw [hone, hprod]
    omega

private theorem shruMoneComplement64_fg (n : I32) (hn : n.toNat < 63) :
    Wrd.shru (Wrd.mone : I64)
        (Wrd.repr 64 (Wrd.unsigned (Wrd.repr 32 64 - n))) =
      Wrd.shl (1 : I64) (Wrd.repr 64 (Wrd.unsigned n)) - 1 := by
  have hnle : n.toNat ≤ 64 := by omega
  have hsub : (Wrd.repr 32 64 - n).toNat = 64 - n.toNat := by
    apply BitVec.toNat_sub_of_le
    simp [BitVec.le_def, Wrd.repr]
    omega
  have hleft : (Wrd.repr 64 (Wrd.unsigned (Wrd.repr 32 64 - n))).toNat =
      64 - n.toNat := by
    simp [Wrd.repr, Wrd.unsigned]
    omega
  have hright : (Wrd.repr 64 (Wrd.unsigned n)).toNat = n.toNat := by
    simp [Wrd.repr, Wrd.unsigned]
    omega
  by_cases hz : n.toNat = 0
  · unfold Wrd.shru Wrd.shl Wrd.mone
    apply BitVec.eq_of_toNat_eq
    simp [hleft, hright, hz, Wrd.zero]
  · have hnpos : 0 < n.toNat := Nat.pos_of_ne_zero hz
    unfold Wrd.shru Wrd.shl Wrd.mone
    rw [if_neg (by omega), if_neg (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le]
    · simp [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, hleft, hright]
      change (2 ^ 64 - 1) >>> (64 - n.toNat) =
        2 ^ n.toNat % 2 ^ 64 - 1
      rw [Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (show 1 < (2 : Nat) by decide)
          (by omega : n.toNat < 64))]
      rw [allOnesDivPow64_fg n.toNat (by omega)]
    · simp [BitVec.le_def, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        hright]
      rw [Nat.mod_eq_of_lt]
      · exact Nat.one_le_two_pow
      · have hp : 2 ^ n.toNat < 2 ^ 64 :=
          Nat.pow_lt_pow_right (show 1 < (2 : Nat) by decide) (by omega)
        have hpow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
        rwa [hpow64] at hp

-- Lean: the port's proof of `shrx'_shr_2` over `Wrd` (from the former `IntegersShrxProof`).
/-- CompCert's `Int64.shrx'_shr_2`: the 64-bit rounding Wrd.signed shift,
whose shift count is a 32-bit integer, is implemented by a sign-mask
adjustment followed by an arithmetic right shift. -/
private theorem shrxShr64_fg (x : I64) (n : I32)
    (h : Wrd.ltu n (Wrd.repr 32 63) = true) :
    Wrd.shrx x (Wrd.repr 64 (Wrd.unsigned n)) =
      Wrd.shr (x + Wrd.shru (Wrd.shr x (Wrd.repr 64 63))
        (Wrd.repr 64 (Wrd.unsigned (Wrd.repr 32 64 - n))))
        (Wrd.repr 64 (Wrd.unsigned n)) := by
  simp only [Wrd.ltu, Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt] at h
  have hnI : (n.toNat : Int) < 63 := by simpa using h
  have hn : n.toNat < 63 := by exact_mod_cast hnI
  have hcount : (Wrd.repr 64 (Wrd.unsigned n)).toNat = n.toNat := by
    simp [Wrd.repr, Wrd.unsigned]
    omega
  rw [shrxShr64Core_fg x (Wrd.repr 64 (Wrd.unsigned n)) (by simpa [hcount] using hn)]
  rw [shrTop64_fg]
  by_cases hx : Wrd.signed x < 0
  · have hltx : Wrd.lt x (0#64) = true := by
      unfold Wrd.lt
      apply decide_eq_true
      simpa [Wrd.signed] using hx
    rw [if_pos hltx, if_pos hx]
    rw [shruMoneComplement64_fg n hn]
  · have hltx : ¬ Wrd.lt x (0#64) = true := by
      unfold Wrd.lt
      intro htrue
      apply hx
      simpa [Wrd.signed] using of_decide_eq_true htrue
    rw [if_neg hltx, if_neg hx]
    have hzero : Wrd.shru (0 : I64)
        (Wrd.repr 64 (Wrd.unsigned (Wrd.repr 32 64 - n))) = 0 := by
      unfold Wrd.shru
      simp [Wrd.zero]
    rw [hzero]
    simp

-- Lean: the Int64 shifts with a 32-bit amount are the generic shifts by the widened amount.
private theorem shl'_eq_fg (x : int) (y : Int.int) :
    shl' x y = Wrd.shl x (Wrd.repr 64 (Int.unsigned y)) := by
  simp only [shl', Wrd.shl, toNat_repr_uy_fg] <;> rfl

private theorem shru'_eq_fg (x : int) (y : Int.int) :
    shru' x y = Wrd.shru x (Wrd.repr 64 (Int.unsigned y)) := by
  simp only [shru', Wrd.shru, toNat_repr_uy_fg] <;> rfl

private theorem shr'_eq_fg (x : int) (y : Int.int) :
    shr' x y = Wrd.shr x (Wrd.repr 64 (Int.unsigned y)) := by
  simp only [shr', Wrd.shr, toNat_repr_uy_fg] <;> rfl

theorem shrx'_shr_2 :
    ∀ (x : int) (y : Int.int),
    Int.ltu y (Int.repr 63) = true →
    shrx' x y = shr' (add x (shru' (shr' x (Int.repr 63)) (Int.sub (Int.repr 64) y))) y := by
  intro x y h
  rw [shr'_eq_fg, shru'_eq_fg, shr'_eq_fg]
  have : shrx' x y = Wrd.shrx x (Wrd.repr 64 (Int.unsigned y)) := by
    rw [shrx', shl'_eq_fg]; rfl
  rw [this, show Wrd.repr 64 (Int.unsigned (Int.repr 63)) = Wrd.repr 64 63 by decide]
  exact shrxShr64_fg x y h

theorem int_ltu_2_inv :
    ∀ y z : Int.int,
    Int.ltu y iwordsize' = true →
    Int.ltu z iwordsize' = true →
    Int.unsigned (Int.add y z) ≤ Int.unsigned iwordsize' →
    let y' := repr (Int.unsigned y);
    let z' := repr (Int.unsigned z);
       Int.unsigned y = unsigned y'
    ∧ Int.unsigned z = unsigned z'
    ∧ ltu y' iwordsize = true
    ∧ ltu z' iwordsize = true
    ∧ Int.unsigned (Int.add y z) = unsigned (add y' z')
    ∧ add y' z' = repr (Int.unsigned (Int.add y z)) := by
  intro y z hy hz hyz y' z'
  have hw : Int.unsigned iwordsize' = 64 := by decide
  have hw64 : unsigned iwordsize = 64 := by decide
  simp only [Int.ltu, Wrd.ltu, hw, decide_eq_true_eq] at hy hz
  rw [hw] at hyz
  have hY : unsigned y' = Int.unsigned y := int_unsigned_repr y
  have hZ : unsigned z' = Int.unsigned z := int_unsigned_repr z
  have hu := hu_fg y; have hv := hu_fg z
  have hu' : Wrd.unsigned y = (y.toNat : _root_.Int) := rfl
  have hv' : Wrd.unsigned z = (z.toNat : _root_.Int) := rfl
  have hadd : Int.unsigned (Int.add y z) = Int.unsigned y + Int.unsigned z := by
    show Wrd.unsigned (Wrd.add y z) = _
    rw [Wrd.add_unsigned, Wrd.unsigned_repr]
    exact ⟨by omega, by simp [Wrd.max_unsigned, Wrd.modulus, two_power_nat]; omega⟩
  have P : Int.unsigned (Int.add y z) = unsigned (add y' z') := by
    show _ = Wrd.unsigned (Wrd.add y' z')
    rw [Wrd.add_unsigned, Wrd.unsigned_repr, hadd]
    · show _ = unsigned y' + unsigned z'; rw [hY, hZ]
    · show 0 ≤ unsigned y' + unsigned z' ∧ unsigned y' + unsigned z' ≤ Wrd.max_unsigned 64
      rw [hY, hZ]; exact ⟨by omega, by simp [Wrd.max_unsigned, Wrd.modulus, two_power_nat]; omega⟩
  refine ⟨hY.symm, hZ.symm, ?_, ?_, P, ?_⟩
  · show decide (unsigned y' < unsigned iwordsize) = true; rw [hY, hw64]; simpa using hy
  · show decide (unsigned z' < unsigned iwordsize) = true; rw [hZ, hw64]; simpa using hz
  · rw [P]; exact (Wrd.repr_unsigned _).symm

-- Lean: bit-level helpers at width 64 (literal bounds, for `simp` with `omega` as discharger).
private theorem same_bits_eq_fg (x y : int)
    (h : ∀ i, 0 ≤ i → i < 64 → testbit x i = testbit y i) : x = y :=
  Wrd.same_bits_eq x y (fun i hi => h i hi.1 hi.2)

private theorem tshl_fg (x : int) (y : Int.int) (i : _root_.Int) (h1 : 0 ≤ i) (h2 : i < 64) :
    testbit (shl' x y) i = if i < Int.unsigned y then false else testbit x (i - Int.unsigned y) :=
  bits_shl' x y i ⟨h1, h2⟩

private theorem tshru_fg (x : int) (y : Int.int) (i : _root_.Int) (h1 : 0 ≤ i) (h2 : i < 64) :
    testbit (shru' x y) i =
      if i + Int.unsigned y < 64 then testbit x (i + Int.unsigned y) else false :=
  bits_shru' x y i ⟨h1, h2⟩

private theorem tshr_fg (x : int) (y : Int.int) (i : _root_.Int) (h1 : 0 ≤ i) (h2 : i < 64) :
    testbit (shr' x y) i =
      testbit x (if i + Int.unsigned y < 64 then i + Int.unsigned y else 63) :=
  bits_shr' x y i ⟨h1, h2⟩

private theorem tzext_fg (n : _root_.Int) (x : int) (i : _root_.Int) (h1 : 0 ≤ i) (h2 : i < 64) :
    testbit (zero_ext n x) i = if i < n then testbit x i else false := by
  show Wrd.testbit (Wrd.zero_ext n x) i = _
  unfold Wrd.zero_ext
  split
  · rename_i hn; rw [if_neg (by omega)]; exact Wrd.bits_zero i
  · rename_i hn
    rw [Wrd.testbit_repr _ _ ⟨h1, by simp [Wrd.zwordsize]; omega⟩]
    have : two_power_nat n.toNat = two_p n := by unfold two_p; rw [if_neg (by omega)]; rfl
    rw [this, Ztestbit_mod_two_p _ _ _ (by omega) h1]; rfl

private theorem tsext_fg (n : _root_.Int) (x : int) (i : _root_.Int) (h1 : 0 ≤ i) (h2 : i < 64) :
    testbit (sign_ext n x) i = testbit x (if i < n then i else n - 1) := by
  show Wrd.testbit (Wrd.sign_ext n x) i = Wrd.testbit x _
  unfold Wrd.sign_ext
  split
  · rename_i hn; rw [if_neg (by omega), Wrd.bits_zero]; exact (Wrd.bits_below x _ (by omega)).symm
  · rename_i hn
    simp only
    have hk : two_power_nat n.toNat = two_p n := by unfold two_p; rw [if_neg (by omega)]; rfl
    obtain ⟨k, hk1⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
    have hP : two_power_nat n.toNat = 2 * two_power_nat k := by
      rw [hk1]; simp [two_power_nat, Int.pow_succ, Int.mul_comm]
    have hPk : 0 < two_power_nat k := Int.pow_pos (by decide)
    have hz2 : zdiv (two_power_nat n.toNat) 2 = two_power_nat k := by
      rw [hP, zdiv, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega
    have hv := Zzero_ext_range n (Wrd.unsigned x) (by omega)
    rw [Zzero_ext_mod _ _ (by omega)] at hv
    have hb : Z.testbit (Wrd.unsigned x) (n - 1) =
        Z.testbit (zmod (Wrd.unsigned x) (two_p n)) (n - 1) := by
      rw [Ztestbit_mod_two_p _ _ _ (by omega) (by omega), if_pos (by omega)]
    have hsb := Zsign_bit k (zmod (Wrd.unsigned x) (two_p n))
      ⟨hv.1, by rw [← hk1, hk]; exact hv.2⟩
    rw [show ((k : Nat) : _root_.Int) = n - 1 by omega] at hsb
    have key : (if zmod (Wrd.unsigned x) (two_power_nat n.toNat) ≥ zdiv (two_power_nat n.toNat) 2
          then zmod (Wrd.unsigned x) (two_power_nat n.toNat) - two_power_nat n.toNat
          else zmod (Wrd.unsigned x) (two_power_nat n.toNat)) = Zsign_ext n (Wrd.unsigned x) := by
      rw [Zsign_ext_zero_ext n (by omega), Zzero_ext_mod n _ (by omega), hz2, hk, hb, hsb]
      rw [hk] at hP
      by_cases hc : zmod (Wrd.unsigned x) (two_p n) < two_power_nat k
      · rw [if_neg (by omega), if_pos hc]; simp
      · rw [if_pos (by omega), if_neg hc]; simp
    rw [key, Wrd.testbit_repr _ _ ⟨h1, by simp [Wrd.zwordsize]; omega⟩, Zsign_ext_spec _ _ _ h1]
    rfl

private theorem tror_fg (x y : int) (i : _root_.Int) (h1 : 0 ≤ i) (h2 : i < 64) :
    testbit (ror x y) i = testbit x ((i + unsigned y) % 64) := by
  rw [tb_fg _ _ h1, tb_fg _ _ (Int.emod_nonneg _ (by decide))]
  simp only [ror, Wrd.ror, show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, unsigned, Wrd.unsigned]
  split
  · rename_i h0
    congr 1; simp only [beq_iff_eq] at h0; omega
  · rename_i h0
    simp only [beq_iff_eq] at h0
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases hl : y.toNat % 64 + i.toNat < 64
    · simp only [show i.toNat < 64 by omega, show i.toNat < 64 - y.toNat % 64 by omega,
        decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
      congr 1; omega
    · rw [BitVec.getLsbD_of_ge x _ (by omega)]
      simp only [show i.toNat < 64 by omega, show ¬ i.toNat < 64 - y.toNat % 64 by omega,
        decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_or]
      congr 1; omega

theorem or_ror' :
    ∀ (x : int) (y z : Int.int),
    Int.ltu y iwordsize' = true →
    Int.ltu z iwordsize' = true →
    Int.add y z = iwordsize' →
    ror x (repr (Int.unsigned z)) = or (shl' x y) (shru' x z) := by
  intro x y z hy hz hyz
  have hw : Int.unsigned iwordsize' = 64 := by decide
  simp only [Int.ltu, Wrd.ltu, hw, decide_eq_true_eq] at hy hz
  have hu := hu_fg y; have hv := hu_fg z
  have hu' : Wrd.unsigned y = (y.toNat : _root_.Int) := rfl
  have hv' : Wrd.unsigned z = (z.toNat : _root_.Int) := rfl
  have hs : Int.unsigned y + Int.unsigned z = 64 := by
    have := congrArg Int.unsigned hyz
    rw [hw] at this
    have h2 : Int.unsigned (Int.add y z) = Int.unsigned y + Int.unsigned z := by
      show Wrd.unsigned (Wrd.add y z) = _
      rw [Wrd.add_unsigned, Wrd.unsigned_repr]
      exact ⟨by omega, by simp [Wrd.max_unsigned, Wrd.modulus, two_power_nat]; omega⟩
    omega
  apply same_bits_eq_fg; intro i h1 h2
  rw [tror_fg _ _ _ h1 h2, int_unsigned_repr]
  show _ = Wrd.testbit (Wrd.or _ _) i
  rw [Wrd.bits_or _ _ _ ⟨h1, by simp [Wrd.zwordsize]; omega⟩]
  show _ = (testbit (shl' x y) i || testbit (shru' x z) i)
  rw [tshl_fg _ _ _ h1 h2, tshru_fg _ _ _ h1 h2]
  by_cases hc : i + Int.unsigned z < 64
  · rw [if_pos (show i < Int.unsigned y by omega), if_pos hc, Bool.false_or]; congr 1; omega
  · rw [if_neg (show ¬ i < Int.unsigned y by omega), if_neg hc, Bool.or_false]; congr 1; omega

-- Lean: 32-bit amounts below 64, their sum and difference.
private theorem ltu64_fg (y : Int.int) (h : Int.ltu y iwordsize' = true) : Int.unsigned y < 64 := by
  have hw : Int.unsigned iwordsize' = 64 := by decide
  simp only [Int.ltu, Wrd.ltu, hw, decide_eq_true_eq] at h; exact h

private theorem uadd_fg (y z : Int.int) (hy : Int.unsigned y < 64) (hz : Int.unsigned z < 64) :
    Int.unsigned (Int.add y z) = Int.unsigned y + Int.unsigned z := by
  have hu' : Wrd.unsigned y = (y.toNat : _root_.Int) := rfl
  have hv' : Wrd.unsigned z = (z.toNat : _root_.Int) := rfl
  have ey := hu_fg y; have ez := hu_fg z
  show Wrd.unsigned (Wrd.add y z) = Wrd.unsigned y + Wrd.unsigned z
  rw [Wrd.add_unsigned, Wrd.unsigned_repr]
  exact ⟨by omega, by simp [Wrd.max_unsigned, Wrd.modulus, two_power_nat]; omega⟩

private theorem usub_fg (y z : Int.int) (h : Int.unsigned z ≤ Int.unsigned y) :
    Int.unsigned (Int.sub y z) = Int.unsigned y - Int.unsigned z := by
  have hu' : Wrd.unsigned y = (y.toNat : _root_.Int) := rfl
  have hv' : Wrd.unsigned z = (z.toNat : _root_.Int) := rfl
  show Wrd.unsigned (Wrd.sub y z) = Wrd.unsigned y - Wrd.unsigned z
  simp only [Wrd.sub, Wrd.unsigned] at h ⊢
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega

theorem shl'_shl' :
    ∀ (x : int) (y z : Int.int),
    Int.ltu y iwordsize' = true →
    Int.ltu z iwordsize' = true →
    Int.ltu (Int.add y z) iwordsize' = true →
    shl' (shl' x y) z = shl' x (Int.add y z) := by
  intro x y z hy hz hyz
  have hy' := ltu64_fg y hy; have hz' := ltu64_fg z hz
  have ey := hu_fg y; have ez := hu_fg z
  have hs := uadd_fg y z hy' hz'
  apply same_bits_eq_fg; intro i h1 h2
  rw [tshl_fg _ _ _ h1 h2, tshl_fg _ _ _ h1 h2, hs]
  by_cases c1 : i < Int.unsigned z
  · rw [if_pos c1, if_pos (by omega)]
  · rw [if_neg c1, tshl_fg _ _ _ (by omega) (by omega)]
    by_cases c2 : i - Int.unsigned z < Int.unsigned y
    · rw [if_pos c2, if_pos (by omega)]
    · rw [if_neg c2, if_neg (by omega)]; congr 1; omega

theorem shru'_shru' :
    ∀ (x : int) (y z : Int.int),
    Int.ltu y iwordsize' = true →
    Int.ltu z iwordsize' = true →
    Int.ltu (Int.add y z) iwordsize' = true →
    shru' (shru' x y) z = shru' x (Int.add y z) := by
  intro x y z hy hz hyz
  have hy' := ltu64_fg y hy; have hz' := ltu64_fg z hz
  have ey := hu_fg y; have ez := hu_fg z
  have hs := uadd_fg y z hy' hz'
  apply same_bits_eq_fg; intro i h1 h2
  rw [tshru_fg _ _ _ h1 h2, tshru_fg _ _ _ h1 h2, hs]
  by_cases c1 : i + Int.unsigned z < 64
  · rw [if_pos c1, tshru_fg _ _ _ (by omega) (by omega)]
    by_cases c2 : i + Int.unsigned z + Int.unsigned y < 64
    · rw [if_pos c2, if_pos (by omega)]; congr 1; omega
    · rw [if_neg c2, if_neg (by omega)]
  · rw [if_neg c1, if_neg (by omega)]

theorem shr'_shr' :
    ∀ (x : int) (y z : Int.int),
    Int.ltu y iwordsize' = true →
    Int.ltu z iwordsize' = true →
    Int.ltu (Int.add y z) iwordsize' = true →
    shr' (shr' x y) z = shr' x (Int.add y z) := by
  intro x y z hy hz hyz
  have hy' := ltu64_fg y hy; have hz' := ltu64_fg z hz
  have ey := hu_fg y; have ez := hu_fg z
  have hs := uadd_fg y z hy' hz'
  apply same_bits_eq_fg; intro i h1 h2
  rw [tshr_fg _ _ _ h1 h2, tshr_fg _ _ _ h1 h2, hs]
  by_cases c1 : i + Int.unsigned z < 64
  · rw [if_pos c1, tshr_fg _ _ _ (by omega) (by omega)]
    by_cases c2 : i + Int.unsigned z + Int.unsigned y < 64
    · rw [if_pos c2, if_pos (by omega)]; congr 1; omega
    · rw [if_neg c2, if_neg (by omega)]
  · rw [if_neg c1, if_neg (by omega), tshr_fg _ _ _ (by omega) (by omega)]
    rw [show (if (63 : _root_.Int) + Int.unsigned y < 64 then 63 + Int.unsigned y else 63) = 63 by
      split <;> omega]

theorem shru'_shl' :
    ∀ (x : int) (y z : Int.int), Int.ltu y iwordsize' = true → Int.ltu z iwordsize' = true →
    shru' (shl' x y) z =
    if Int.ltu z y then shl' (zero_ext (zwordsize - Int.unsigned y) x) (Int.sub y z)
                   else zero_ext (zwordsize - Int.unsigned z) (shru' x (Int.sub z y)) := by
  intro x y z hy hz
  have hy' := ltu64_fg y hy; have hz' := ltu64_fg z hz
  have ey := hu_fg y; have ez := hu_fg z
  rw [hz_fg]
  by_cases hzy : Int.unsigned z < Int.unsigned y
  · rw [if_pos (by simpa [Int.ltu, Wrd.ltu] using hzy)]
    have hA := usub_fg y z (by omega)
    apply same_bits_eq_fg; intro i h1 h2
    rw [tshru_fg _ _ _ h1 h2, tshl_fg _ _ _ h1 h2, hA]
    by_cases c1 : i + Int.unsigned z < 64
    · rw [if_pos c1, tshl_fg _ _ _ (by omega) (by omega)]
      by_cases c2 : i < Int.unsigned y - Int.unsigned z
      · rw [if_pos c2, if_pos (by omega)]
      · rw [if_neg c2, if_neg (by omega), tzext_fg _ _ _ (by omega) (by omega), if_pos (by omega)]
        congr 1; omega
    · rw [if_neg c1, if_neg (by omega), tzext_fg _ _ _ (by omega) (by omega), if_neg (by omega)]
  · rw [if_neg (by simpa [Int.ltu, Wrd.ltu] using hzy)]
    have hA := usub_fg z y (by omega)
    apply same_bits_eq_fg; intro i h1 h2
    rw [tshru_fg _ _ _ h1 h2, tzext_fg _ _ _ h1 h2]
    by_cases c1 : i + Int.unsigned z < 64
    · rw [if_pos c1, tshl_fg _ _ _ (by omega) (by omega), if_neg (by omega), if_pos (by omega),
        tshru_fg _ _ _ h1 h2, hA, if_pos (by omega)]
      congr 1; omega
    · rw [if_neg c1, if_neg (by omega)]

theorem shr'_shl' :
    ∀ (x : int) (y z : Int.int), Int.ltu y iwordsize' = true → Int.ltu z iwordsize' = true →
    shr' (shl' x y) z =
    if Int.ltu z y then shl' (sign_ext (zwordsize - Int.unsigned y) x) (Int.sub y z)
                   else sign_ext (zwordsize - Int.unsigned z) (shr' x (Int.sub z y)) := by
  intro x y z hy hz
  have hy' := ltu64_fg y hy; have hz' := ltu64_fg z hz
  have ey := hu_fg y; have ez := hu_fg z
  rw [hz_fg]
  by_cases hzy : Int.unsigned z < Int.unsigned y
  · rw [if_pos (by simpa [Int.ltu, Wrd.ltu] using hzy)]
    have hA := usub_fg y z (by omega)
    apply same_bits_eq_fg; intro i h1 h2
    rw [tshr_fg _ _ _ h1 h2, tshl_fg _ _ _ h1 h2, hA,
      tshl_fg _ _ _ (by split <;> omega) (by split <;> omega)]
    by_cases c2 : i < Int.unsigned y - Int.unsigned z
    · rw [if_pos c2, if_pos (by split <;> omega)]
    · rw [if_neg c2, if_neg (by split <;> omega), tsext_fg _ _ _ (by omega) (by omega)]
      congr 1
      by_cases c1 : i + Int.unsigned z < 64
      · rw [if_pos c1, if_pos (by omega)]; omega
      · rw [if_neg c1, if_neg (by omega)]; omega
  · rw [if_neg (by simpa [Int.ltu, Wrd.ltu] using hzy)]
    have hA := usub_fg z y (by omega)
    apply same_bits_eq_fg; intro i h1 h2
    rw [tshr_fg _ _ _ h1 h2, tsext_fg _ _ _ h1 h2,
      tshl_fg _ _ _ (by split <;> omega) (by split <;> omega),
      tshr_fg _ _ _ (by split <;> omega) (by split <;> omega), hA,
      if_neg (by split <;> omega)]
    congr 1
    by_cases c1 : i < 64 - Int.unsigned z
    · rw [if_pos (by omega), if_pos c1, if_pos (by omega)]; omega
    · rw [if_neg (by omega), if_neg c1, if_pos (by omega)]; omega

theorem shl'_zero_ext :
    ∀ n (m : Int.int) x, 0 ≤ n →
    shl' (zero_ext n x) m = zero_ext (n + Int.unsigned m) (shl' x m) := by
  intro n m x hn
  have hm := hu_fg m
  apply same_bits_eq_fg; intro i h1 h2
  rw [tzext_fg _ _ _ h1 h2, tshl_fg _ _ _ h1 h2, tshl_fg _ _ _ h1 h2]
  by_cases c1 : i < Int.unsigned m
  · rw [if_pos c1, if_pos (by omega), if_pos c1]
  · rw [if_neg c1, tzext_fg _ _ _ (by omega) (by omega)]
    by_cases c2 : i - Int.unsigned m < n
    · rw [if_pos c2, if_pos (by omega), if_neg c1]
    · rw [if_neg c2, if_neg (by omega)]

theorem shl'_sign_ext :
    ∀ n (m : Int.int) x, 0 < n →
    shl' (sign_ext n x) m = sign_ext (n + Int.unsigned m) (shl' x m) := by
  intro n m x hn
  have hm := hu_fg m
  apply same_bits_eq_fg; intro i h1 h2
  rw [tsext_fg _ _ _ h1 h2, tshl_fg _ _ _ h1 h2]
  by_cases c1 : i < n + Int.unsigned m
  · rw [if_pos c1, tshl_fg _ _ _ h1 h2]
    by_cases c2 : i < Int.unsigned m
    · rw [if_pos c2, if_pos c2]
    · rw [if_neg c2, if_neg c2, tsext_fg _ _ _ (by omega) (by omega), if_pos (by omega)]
  · rw [if_neg c1, if_neg (by omega), tshl_fg _ _ _ (by omega) (by omega), if_neg (by omega),
      tsext_fg _ _ _ (by omega) (by omega), if_neg (by omega)]
    congr 1; omega

theorem shru'_zero_ext :
    ∀ n (m : Int.int) x, 0 ≤ n →
    shru' (zero_ext (n + Int.unsigned m) x) m = zero_ext n (shru' x m) := by
  intro n m x hn
  have hm := hu_fg m
  apply same_bits_eq_fg; intro i h1 h2
  rw [tshru_fg _ _ _ h1 h2, tzext_fg _ _ _ h1 h2, tshru_fg _ _ _ h1 h2]
  by_cases c1 : i + Int.unsigned m < 64
  · rw [if_pos c1, tzext_fg _ _ _ (by omega) (by omega)]
    by_cases c2 : i < n
    · rw [if_pos (by omega), if_pos c2, if_pos c1]
    · rw [if_neg (by omega), if_neg c2]
  · rw [if_neg c1]; split <;> rfl

theorem shru'_zero_ext_0 :
    ∀ n (m : Int.int) x, n ≤ Int.unsigned m →
    shru' (zero_ext n x) m = zero := by
  intro n m x hn
  have hm := hu_fg m
  apply same_bits_eq_fg; intro i h1 h2
  rw [tshru_fg _ _ _ h1 h2, show testbit (zero : int) i = false from Wrd.bits_zero i]
  by_cases c1 : i + Int.unsigned m < 64
  · rw [if_pos c1, tzext_fg _ _ _ (by omega) (by omega), if_neg (by omega)]
  · rw [if_neg c1]

theorem shr'_sign_ext :
    ∀ n (m : Int.int) x, 0 < n → n + Int.unsigned m < zwordsize →
    shr' (sign_ext (n + Int.unsigned m) x) m = sign_ext n (shr' x m) := by
  intro n m x hn hnm
  rw [hz_fg] at hnm
  have hm := hu_fg m
  apply same_bits_eq_fg; intro i h1 h2
  rw [tsext_fg _ _ _ h1 h2, tshr_fg _ _ _ h1 h2,
    tsext_fg _ _ _ (by split <;> omega) (by split <;> omega),
    tshr_fg _ _ _ (by split <;> omega) (by split <;> omega)]
  congr 1
  repeat' split
  all_goals omega

theorem zero_ext_shru'_min :
    ∀ s x (n : Int.int), Int.ltu n iwordsize' = true →
    zero_ext s (shru' x n) = zero_ext (min s (zwordsize - Int.unsigned n)) (shru' x n) := by
  intro s x n hn
  have hn' := ltu64_fg n hn
  have en := hu_fg n
  rw [hz_fg]
  apply same_bits_eq_fg; intro i h1 h2
  rw [tzext_fg _ _ _ h1 h2, tzext_fg _ _ _ h1 h2]
  by_cases c1 : i < s
  · rw [if_pos c1]
    by_cases c2 : i < 64 - Int.unsigned n
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), tshru_fg _ _ _ h1 h2, if_neg (by omega)]
  · rw [if_neg c1, if_neg (by omega)]

theorem sign_ext_shr'_min :
    ∀ s x (n : Int.int), Int.ltu n iwordsize' = true →
    sign_ext s (shr' x n) = sign_ext (min s (zwordsize - Int.unsigned n)) (shr' x n) := by
  intro s x n hn
  have hn' := ltu64_fg n hn
  have en := hu_fg n
  rw [hz_fg]
  apply same_bits_eq_fg; intro i h1 h2
  rw [tsext_fg _ _ _ h1 h2, tsext_fg _ _ _ h1 h2]
  by_cases hs : s ≤ 64 - Int.unsigned n
  · rw [show min s (64 - Int.unsigned n) = s by omega]
  · rw [show min s (64 - Int.unsigned n) = 64 - Int.unsigned n by omega]
    rw [tshr_fg _ _ _ (by split <;> omega) (by split <;> omega),
      tshr_fg _ _ _ (by split <;> omega) (by split <;> omega)]
    congr 1
    repeat' split
    all_goals omega

theorem shl'_zero_ext_min :
    ∀ s x (n : Int.int), Int.ltu n iwordsize' = true →
    shl' (zero_ext s x) n = shl' (zero_ext (min s (zwordsize - Int.unsigned n)) x) n := by
  intro s x n hn
  have hn' := ltu64_fg n hn
  have en := hu_fg n
  rw [hz_fg]
  apply same_bits_eq_fg; intro i h1 h2
  rw [tshl_fg _ _ _ h1 h2, tshl_fg _ _ _ h1 h2]
  by_cases c : i < Int.unsigned n
  · rw [if_pos c, if_pos c]
  · rw [if_neg c, if_neg c, tzext_fg _ _ _ (by omega) (by omega), tzext_fg _ _ _ (by omega) (by omega)]
    by_cases c2 : i - Int.unsigned n < s
    · rw [if_pos c2, if_pos (by omega)]
    · rw [if_neg c2, if_neg (by omega)]

theorem shl'_sign_ext_min :
    ∀ s x (n : Int.int), Int.ltu n iwordsize' = true →
    shl' (sign_ext s x) n = shl' (sign_ext (min s (zwordsize - Int.unsigned n)) x) n := by
  intro s x n hn
  have hn' := ltu64_fg n hn
  have en := hu_fg n
  rw [hz_fg]
  apply same_bits_eq_fg; intro i h1 h2
  rw [tshl_fg _ _ _ h1 h2, tshl_fg _ _ _ h1 h2]
  by_cases c : i < Int.unsigned n
  · rw [if_pos c, if_pos c]
  · rw [if_neg c, if_neg c, tsext_fg _ _ _ (by omega) (by omega), tsext_fg _ _ _ (by omega) (by omega)]
    congr 1
    repeat' split
    all_goals omega

/-- Powers of two with exponents given as 32-bit ints -/

def one_bits' (x : int) : List Int.int :=
  List.map Int.repr (Z_one_bits wordsize (unsigned x) 0)

def is_power2' (x : int) : Option Int.int :=
  match Z_one_bits wordsize (unsigned x) 0 with
  | [i] => some (Int.repr i)
  | _ => none

-- Lean: `Int.unsigned (Int.repr j) = j` for small `j`, and `Int.ltu` against `iwordsize'`.
private theorem urepr32_fg (j : _root_.Int) (h0 : 0 ≤ j) (h1 : j < 4294967296) :
    Int.unsigned (Int.repr j) = j :=
  Wrd.unsigned_repr j ⟨h0, by simp [Wrd.max_unsigned, Wrd.modulus, two_power_nat]; omega⟩

private theorem ltu64_of_fg (y : Int.int) (h : Int.unsigned y < 64) : Int.ltu y iwordsize' = true := by
  have hw : Int.unsigned iwordsize' = 64 := by decide
  simp only [Int.ltu, Wrd.ltu, hw, decide_eq_true_eq]; exact h

theorem one_bits'_range :
    ∀ x i, i ∈ one_bits' x → Int.ltu i iwordsize' = true := by
  intro x i h
  unfold one_bits' at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have := Z_one_bits_range _ _ _ hj
  have hw : ((wordsize : Nat) : _root_.Int) = 64 := rfl
  apply ltu64_of_fg
  rw [urepr32_fg j (by omega) (by omega)]; omega

def int_of_one_bits' (l : List Int.int) : int :=
  match l with
  | [] => zero
  | a :: b => add (shl' one a) (int_of_one_bits' b)

-- Lean: `int_of_one_bits'` of a list of small exponents is the `repr` of its power series.
private theorem int_of_one_bits'_repr_fg :
    ∀ l : List _root_.Int, (∀ i, i ∈ l → 0 ≤ i ∧ i < 64) →
    int_of_one_bits' (List.map Int.repr l) = repr (powerserie l) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a b ih =>
    intro h
    have ha := h a (List.mem_cons_self ..)
    simp only [List.map, int_of_one_bits', powerserie]
    rw [ih (fun i hi => h i (List.mem_cons_of_mem _ hi)), shl'_one_two_p,
      urepr32_fg a ha.1 (by omega)]
    show Wrd.add (Wrd.repr 64 (two_p a)) (Wrd.repr 64 (powerserie b)) = Wrd.repr 64 _
    rw [Wrd.add_unsigned]
    apply Wrd.eqm_samerepr
    exact Wrd.eqm_add _ _ _ _ (Wrd.eqm_sym _ _ (Wrd.eqm_unsigned_repr _))
      (Wrd.eqm_sym _ _ (Wrd.eqm_unsigned_repr _))

theorem one_bits'_decomp :
    ∀ x, x = int_of_one_bits' (one_bits' x) := by
  intro x
  unfold one_bits'
  rw [int_of_one_bits'_repr_fg _ (fun i hi => by
    have := Z_one_bits_range _ _ _ hi
    have hw : ((wordsize : Nat) : _root_.Int) = 64 := rfl
    omega)]
  rw [← Z_one_bits_powerserie wordsize (unsigned x) ⟨(Wrd.unsigned_range x).1, (Wrd.unsigned_range x).2⟩]
  exact (Wrd.repr_unsigned x).symm

theorem is_power2'_rng :
    ∀ n logn,
    is_power2' n = some logn →
    0 ≤ Int.unsigned logn ∧ Int.unsigned logn < zwordsize := by
  intro n logn h
  unfold is_power2' at h
  split at h
  · rename_i i hi
    cases h
    have := Z_one_bits_range wordsize (unsigned n) i (by rw [hi]; exact List.mem_singleton_self _)
    have hw : ((wordsize : Nat) : _root_.Int) = 64 := rfl
    rw [urepr32_fg i (by omega) (by omega), hz_fg]; omega
  · cases h

theorem is_power2'_range :
    ∀ n logn,
    is_power2' n = some logn → Int.ltu logn iwordsize' = true := by
  intro n logn h
  have := is_power2'_rng n logn h
  rw [hz_fg] at this
  exact ltu64_of_fg _ this.2

theorem is_power2'_correct :
    ∀ n logn,
    is_power2' n = some logn →
    unsigned n = two_p (Int.unsigned logn) := by
  intro n logn h
  unfold is_power2' at h
  split at h
  · rename_i i hi
    cases h
    have := Z_one_bits_range wordsize (unsigned n) i (by rw [hi]; exact List.mem_singleton_self _)
    have hw : ((wordsize : Nat) : _root_.Int) = 64 := rfl
    rw [urepr32_fg i (by omega) (by omega)]
    have hp := Z_one_bits_powerserie wordsize (unsigned n)
      ⟨(Wrd.unsigned_range n).1, (Wrd.unsigned_range n).2⟩
    rw [hi] at hp
    simpa [powerserie] using hp
  · cases h

theorem mul_pow2' :
    ∀ x n logn,
    is_power2' n = some logn →
    mul x n = shl' x logn := by
  intro x n logn h
  rw [shl'_mul, shl'_one_two_p, ← is_power2'_correct n logn h]
  exact congrArg _ (Wrd.repr_unsigned n).symm

theorem divu_pow2' :
    ∀ x n logn,
    is_power2' n = some logn →
    divu x n = shru' x logn := by
  intro x n logn h
  have hc := is_power2'_correct n logn h
  have hr := is_power2'_rng n logn h
  rw [hz_fg] at hr
  have el := hu_fg logn
  have htp : two_p (Int.unsigned logn) = ((2 ^ logn.toNat : Nat) : _root_.Int) := by
    unfold two_p; rw [if_neg (by omega)]; simp [el]
  show Wrd.repr 64 (zdiv (Wrd.unsigned x) (Wrd.unsigned n)) = _
  rw [show Wrd.unsigned n = unsigned n from rfl, hc, htp]
  unfold shru'
  simp only
  rw [if_neg (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [Wrd.repr, Wrd.unsigned, zdiv, BitVec.toNat_ofInt]
  rw [Int.fdiv_eq_ediv, if_pos (Or.inl (Int.natCast_nonneg _)), Int.sub_zero, ← Int.natCast_ediv,
    ← Int.natCast_emod, Int.toNat_natCast]
  have : x.toNat / 2 ^ logn.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  exact Nat.mod_eq_of_lt this

/-- Decomposing 64-bit ints as pairs of 32-bit ints -/

def loword (n : int) : Int.int := Int.repr (unsigned n)

def hiword (n : int) : Int.int := Int.repr (unsigned (shru n (repr Int.zwordsize)))

def ofwords (hi lo : Int.int) : int :=
  or (shl (repr (Int.unsigned hi)) (repr Int.zwordsize)) (repr (Int.unsigned lo))

-- Lean: `Int.zwordsize` as a number, and `Int.testbit` on the bit vector.
private theorem hz32_fg : Int.zwordsize = 32 := rfl

private theorem tb32_fg (x : Int.int) (i : _root_.Int) (hi : 0 ≤ i) :
    Int.testbit x i = x.getLsbD i.toNat :=
  Wrd.testbit_eq_getLsbD x i hi

private theorem same_bits32_fg (x y : Int.int)
    (h : ∀ i, 0 ≤ i → i < 32 → Int.testbit x i = Int.testbit y i) : x = y :=
  Wrd.same_bits_eq x y (fun i hi => h i hi.1 hi.2)

theorem bits_loword :
    ∀ n i, 0 ≤ i ∧ i < Int.zwordsize → Int.testbit (loword n) i = testbit n i := by
  intro n i hi
  exact Wrd.testbit_repr _ _ hi

theorem bits_hiword :
    ∀ n i, 0 ≤ i ∧ i < Int.zwordsize → Int.testbit (hiword n) i = testbit n (i + Int.zwordsize) := by
  intro n i hi
  rw [hz32_fg]
  show Wrd.testbit (Wrd.repr 32 (Wrd.unsigned (Wrd.shru n (Wrd.repr 64 32)))) i = _
  rw [Wrd.testbit_repr _ _ hi]
  change testbit (Wrd.shru n (Wrd.repr 64 32)) i = _
  rw [tb_fg _ _ hi.1, tb_fg _ _ (by omega)]
  simp only [Wrd.shru, show (Wrd.repr 64 32 : Wrd 64).toNat = 32 from rfl]
  rw [if_neg (by decide), BitVec.getLsbD_ushiftRight]
  congr 1; omega

theorem bits_ofwords :
    ∀ hi lo i, 0 ≤ i ∧ i < zwordsize →
    testbit (ofwords hi lo) i =
    if i < Int.zwordsize then Int.testbit lo i else Int.testbit hi (i - Int.zwordsize) := by
  intro hi lo i ⟨h1, h2⟩
  rw [hz_fg] at h2
  rw [hz32_fg]
  show Wrd.testbit (Wrd.or _ _) i = _
  rw [Wrd.bits_or _ _ _ ⟨h1, h2⟩, Wrd.testbit_repr _ _ ⟨h1, h2⟩]
  change (testbit (Wrd.shl (Wrd.repr 64 (Int.unsigned hi)) (Wrd.repr 64 32)) i
    || Int.testbit lo i) = _
  rw [tb_fg _ _ h1]
  simp only [Wrd.shl, show (Wrd.repr 64 32 : Wrd 64).toNat = 32 from rfl]
  rw [if_neg (by decide), BitVec.getLsbD_shiftLeft]
  by_cases c : i < 32
  · rw [if_pos c]; simp [show i.toNat < 32 by omega]
  · rw [if_neg c, show Int.testbit lo i = false from Wrd.bits_above lo i (by simp [Wrd.zwordsize]; omega),
      tb32_fg _ _ (by omega)]
    simp [Wrd.repr, hu_fg, BitVec.ofInt_natCast,
      show i.toNat < 64 by omega, show ¬ i.toNat < 32 by omega,
      show (i - 32).toNat = i.toNat - 32 by omega]
    omega

theorem lo_ofwords :
    ∀ hi lo, loword (ofwords hi lo) = lo := by
  intro hi lo
  apply same_bits32_fg; intro i h1 h2
  rw [bits_loword _ _ ⟨h1, h2⟩, bits_ofwords _ _ _ ⟨h1, by rw [hz_fg]; omega⟩, hz32_fg, if_pos h2]

theorem hi_ofwords :
    ∀ hi lo, hiword (ofwords hi lo) = hi := by
  intro hi lo
  apply same_bits32_fg; intro i h1 h2
  rw [bits_hiword _ _ ⟨h1, h2⟩, hz32_fg, bits_ofwords _ _ _ ⟨by omega, by rw [hz_fg]; omega⟩, hz32_fg,
    if_neg (by omega)]
  congr 1; omega

theorem ofwords_recompose :
    ∀ n, ofwords (hiword n) (loword n) = n := by
  intro n
  apply same_bits_eq_fg; intro i h1 h2
  rw [bits_ofwords _ _ _ ⟨h1, by rw [hz_fg]; omega⟩, hz32_fg]
  by_cases c : i < 32
  · rw [if_pos c, bits_loword _ _ ⟨h1, c⟩]
  · rw [if_neg c, bits_hiword _ _ ⟨by omega, by rw [hz32_fg]; omega⟩, hz32_fg]
    congr 1; omega

-- Lean: the value of `ofwords` as a natural number, and `two_p 32`.
private theorem uofw_nat_fg (hi lo : Int.int) : (ofwords hi lo).toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
  show (Wrd.or (Wrd.shl (Wrd.repr 64 (hi.toNat : _root_.Int)) (Wrd.repr 64 32))
    (Wrd.repr 64 (lo.toNat : _root_.Int))).toNat = _
  simp only [Wrd.or, Wrd.shl, Wrd.repr, BitVec.ofInt_natCast,
    show (BitVec.ofInt 64 32).toNat = 32 from rfl]
  rw [if_neg (by decide), BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  have hh := hi.isLt; have hl := lo.isLt
  rw [Nat.mod_eq_of_lt (by omega : hi.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : lo.toNat < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : hi.toNat * 2 ^ 32 < 2 ^ 64), ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_eq]

private theorem two_p_32_fg : two_p 32 = 4294967296 := by decide

theorem ofwords_add :
    ∀ lo hi, ofwords hi lo = repr (Int.unsigned hi * two_p 32 + Int.unsigned lo) := by
  intro lo hi
  apply BitVec.eq_of_toNat_eq
  rw [uofw_nat_fg, two_p_32_fg]
  show _ = (BitVec.ofInt 64 ((hi.toNat : _root_.Int) * 4294967296 + (lo.toNat : _root_.Int))).toNat
  rw [BitVec.toNat_ofInt]
  have hh := hi.isLt; have hl := lo.isLt
  simp only [Nat.reducePow] at hh hl ⊢
  omega

theorem ofwords_add' :
    ∀ lo hi, unsigned (ofwords hi lo) = Int.unsigned hi * two_p 32 + Int.unsigned lo := by
  intro lo hi
  show ((ofwords hi lo).toNat : _root_.Int) = (hi.toNat : _root_.Int) * two_p 32 + (lo.toNat : _root_.Int)
  rw [uofw_nat_fg, two_p_32_fg]
  simp only [Nat.reducePow]
  omega

theorem eqm_mul_2p32 :
    ∀ x y, Int.eqm x y → eqm (x * two_p 32) (y * two_p 32) := by
  intro x y ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hm32 : Wrd.modulus 32 = 4294967296 := by decide
  have hm64 : Wrd.modulus 64 = 18446744073709551616 := by decide
  change x = k * Wrd.modulus 32 + y at hk
  change x * two_p 32 = k * Wrd.modulus 64 + y * two_p 32
  rw [hm32] at hk; rw [hm64, two_p_32_fg, hk]; omega

theorem ofwords_add'' :
    ∀ lo hi, signed (ofwords hi lo) = Int.signed hi * two_p 32 + Int.unsigned lo := by
  intro lo hi
  have hn := uofw_nat_fg hi lo
  show (ofwords hi lo).toInt = hi.toInt * two_p 32 + (lo.toNat : _root_.Int)
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond hi, hn, two_p_32_fg]
  have hh := hi.isLt; have hl := lo.isLt
  simp only [Nat.reducePow] at hh hl ⊢
  split <;> split <;> omega

/-- Expressing 64-bit operations in terms of 32-bit operations -/

theorem decompose_bitwise_binop :
    ∀ (f : Bool → Bool → Bool) (f64 : int → int → int) (f32 : Int.int → Int.int → Int.int) xh xl yh yl,
    (∀ x y i, 0 ≤ i ∧ i < zwordsize → testbit (f64 x y) i = f (testbit x i) (testbit y i)) →
    (∀ x y i, 0 ≤ i ∧ i < Int.zwordsize →
      Int.testbit (f32 x y) i = f (Int.testbit x i) (Int.testbit y i)) →
    f64 (ofwords xh xl) (ofwords yh yl) = ofwords (f32 xh yh) (f32 xl yl) := by
  intro f f64 f32 xh xl yh yl H64 H32
  apply same_bits_eq_fg; intro i h1 h2
  have h2' : i < zwordsize := by rw [hz_fg]; exact h2
  rw [H64 _ _ _ ⟨h1, h2'⟩, bits_ofwords _ _ _ ⟨h1, h2'⟩, bits_ofwords _ _ _ ⟨h1, h2'⟩,
    bits_ofwords _ _ _ ⟨h1, h2'⟩, hz32_fg]
  by_cases c : i < 32
  · rw [if_pos c, if_pos c, if_pos c, H32 _ _ _ ⟨h1, c⟩]
  · rw [if_neg c, if_neg c, if_neg c, H32 _ _ _ ⟨by omega, by rw [hz32_fg]; omega⟩]

theorem decompose_and :
    ∀ xh xl yh yl,
    and (ofwords xh xl) (ofwords yh yl) = ofwords (Int.and xh yh) (Int.and xl yl) := by
  intro xh xl yh yl
  exact decompose_bitwise_binop (fun a b => a && b) _ _ _ _ _ _
    (fun x y i hi => Wrd.bits_and x y i hi) (fun x y i hi => Wrd.bits_and x y i hi)

theorem decompose_or :
    ∀ xh xl yh yl,
    or (ofwords xh xl) (ofwords yh yl) = ofwords (Int.or xh yh) (Int.or xl yl) := by
  intro xh xl yh yl
  exact decompose_bitwise_binop (fun a b => a || b) _ _ _ _ _ _
    (fun x y i hi => Wrd.bits_or x y i hi) (fun x y i hi => Wrd.bits_or x y i hi)

theorem decompose_xor :
    ∀ xh xl yh yl,
    xor (ofwords xh xl) (ofwords yh yl) = ofwords (Int.xor xh yh) (Int.xor xl yl) := by
  intro xh xl yh yl
  exact decompose_bitwise_binop Bool.xor _ _ _ _ _ _
    (fun x y i hi => Wrd.bits_xor x y i hi) (fun x y i hi => Wrd.bits_xor x y i hi)

theorem decompose_not :
    ∀ xh xl,
    not (ofwords xh xl) = ofwords (Int.not xh) (Int.not xl) := by
  intro xh xl
  exact decompose_bitwise_binop (fun a _ => !a) (fun x _ => not x) (fun x _ => Int.not x)
    xh xl xh xl (fun x _ i hi => Wrd.bits_not x i hi) (fun x _ i hi => Wrd.bits_not x i hi)

-- Lean: bits of the 32-bit shifts, and the 32-bit unsigned subtraction from `Int.iwordsize`.
private theorem i32shl_fg (x y : Int.int) (i : _root_.Int) (h1 : 0 ≤ i) (h2 : i < 32) :
    Int.testbit (Int.shl x y) i =
      if i < Int.unsigned y then false else Int.testbit x (i - Int.unsigned y) := by
  have hu := hu_fg y
  rw [tb32_fg _ _ h1]
  show (Wrd.shl x y).getLsbD _ = _
  unfold Wrd.shl
  simp only
  by_cases hy : y.toNat ≥ 32
  · rw [if_pos hy, if_pos (by omega)]; simp [Wrd.zero]
  · rw [if_neg hy, BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < Int.unsigned y
    · rw [if_pos hlt]; simp [show i.toNat < y.toNat by omega]
    · rw [if_neg hlt, tb32_fg _ _ (by omega)]
      simp [show i.toNat < 32 by omega, show ¬ i.toNat < y.toNat by omega,
        show (i - Int.unsigned y).toNat = i.toNat - y.toNat by omega]

private theorem i32shru_fg (x y : Int.int) (i : _root_.Int) (h1 : 0 ≤ i) (h2 : i < 32) :
    Int.testbit (Int.shru x y) i =
      if i + Int.unsigned y < 32 then Int.testbit x (i + Int.unsigned y) else false := by
  have hu := hu_fg y
  rw [tb32_fg _ _ h1]
  show (Wrd.shru x y).getLsbD _ = _
  unfold Wrd.shru
  simp only
  by_cases hy : y.toNat ≥ 32
  · rw [if_pos hy, if_neg (by omega)]; simp [Wrd.zero]
  · rw [if_neg hy, BitVec.getLsbD_ushiftRight]
    by_cases hlt : i + Int.unsigned y < 32
    · rw [if_pos hlt, tb32_fg _ _ (by omega)]; congr 1; omega
    · rw [if_neg hlt]; exact BitVec.getLsbD_of_ge _ _ (by omega)

private theorem i32shr_fg (x y : Int.int) (i : _root_.Int) (h1 : 0 ≤ i) (h2 : i < 32)
    (hy : Int.unsigned y < 32) :
    Int.testbit (Int.shr x y) i =
      Int.testbit x (if i + Int.unsigned y < 32 then i + Int.unsigned y else 31) := by
  have hu := hu_fg y
  rw [tb32_fg _ _ h1, tb32_fg _ _ (by split <;> omega)]
  show (Wrd.shr x y).getLsbD _ = _
  unfold Wrd.shr
  simp only
  rw [if_neg (by omega), BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  rw [show decide (32 ≤ i.toNat) = false from decide_eq_false (by omega), Bool.not_false,
    Bool.true_and]
  by_cases hlt : i + Int.unsigned y < 32
  · rw [if_pos hlt, if_pos (by omega)]
    congr 1; omega
  · rw [if_neg hlt, if_neg (by omega)]; rfl

private theorem uiw_fg : Int.unsigned Int.iwordsize = 32 := by decide

private theorem usubiw_fg (y : Int.int) (h : Int.unsigned y ≤ 32) :
    Int.unsigned (Int.sub Int.iwordsize y) = 32 - Int.unsigned y := by
  rw [usub_fg _ _ (by rw [uiw_fg]; exact h), uiw_fg]

theorem decompose_shl_1 :
    ∀ xh xl (y : Int.int),
    0 ≤ Int.unsigned y ∧ Int.unsigned y < Int.zwordsize →
    shl' (ofwords xh xl) y =
    ofwords (Int.or (Int.shl xh y) (Int.shru xl (Int.sub Int.iwordsize y)))
            (Int.shl xl y) := by
  intro xh xl y ⟨_, hy⟩
  rw [hz32_fg] at hy
  have ey := hu_fg y
  have hs := usubiw_fg y (by omega)
  apply same_bits_eq_fg; intro i h1 h2
  rw [tshl_fg _ _ _ h1 h2, bits_ofwords _ _ _ ⟨h1, by rw [hz_fg]; exact h2⟩, hz32_fg]
  by_cases c : i < 32
  · rw [if_pos c, i32shl_fg _ _ _ h1 c]
    by_cases c1 : i < Int.unsigned y
    · rw [if_pos c1, if_pos c1]
    · rw [if_neg c1, if_neg c1, bits_ofwords _ _ _ ⟨by omega, by rw [hz_fg]; omega⟩, hz32_fg,
        if_pos (by omega)]
  · rw [if_neg c, if_neg (by omega), bits_ofwords _ _ _ ⟨by omega, by rw [hz_fg]; omega⟩, hz32_fg,
      show Int.testbit (Int.or (Int.shl xh y) (Int.shru xl (Int.sub Int.iwordsize y))) (i - 32)
        = (Int.testbit (Int.shl xh y) (i - 32)
          || Int.testbit (Int.shru xl (Int.sub Int.iwordsize y)) (i - 32))
        from Wrd.bits_or _ _ _ ⟨by omega, by simp [Wrd.zwordsize]; omega⟩,
      i32shl_fg _ _ _ (by omega) (by omega), i32shru_fg _ _ _ (by omega) (by omega), hs]
    by_cases c1 : i - Int.unsigned y < 32
    · rw [if_pos c1, if_pos (by omega), if_pos (by omega)]
      simp only [Bool.false_or]; congr 1; omega
    · rw [if_neg c1, if_neg (by omega), if_neg (by omega), Bool.or_false]
      congr 1; omega

theorem decompose_shl_2 :
    ∀ xh xl (y : Int.int),
    Int.zwordsize ≤ Int.unsigned y ∧ Int.unsigned y < zwordsize →
    shl' (ofwords xh xl) y =
    ofwords (Int.shl xl (Int.sub y Int.iwordsize)) Int.zero := by
  intro xh xl y ⟨hy1, hy⟩
  rw [hz32_fg] at hy1; rw [hz_fg] at hy
  have ey := hu_fg y
  have hs : Int.unsigned (Int.sub y Int.iwordsize) = Int.unsigned y - 32 := by
    rw [usub_fg _ _ (by rw [uiw_fg]; exact hy1), uiw_fg]
  apply same_bits_eq_fg; intro i h1 h2
  rw [tshl_fg _ _ _ h1 h2, bits_ofwords _ _ _ ⟨h1, by rw [hz_fg]; exact h2⟩, hz32_fg]
  by_cases c : i < 32
  · rw [if_pos c, if_pos (by omega)]; exact (Wrd.bits_zero i).symm
  · rw [if_neg c, i32shl_fg _ _ _ (by omega) (by omega), hs]
    by_cases c1 : i < Int.unsigned y
    · rw [if_pos c1, if_pos (by omega)]
    · rw [if_neg c1, if_neg (by omega), bits_ofwords _ _ _ ⟨by omega, by rw [hz_fg]; omega⟩, hz32_fg,
        if_pos (by omega)]
      congr 1; omega

theorem decompose_shru_1 :
    ∀ xh xl (y : Int.int),
    0 ≤ Int.unsigned y ∧ Int.unsigned y < Int.zwordsize →
    shru' (ofwords xh xl) y =
    ofwords (Int.shru xh y)
            (Int.or (Int.shru xl y) (Int.shl xh (Int.sub Int.iwordsize y))) := by
  intro xh xl y ⟨_, hy⟩
  rw [hz32_fg] at hy
  have ey := hu_fg y
  have hs := usubiw_fg y (by omega)
  apply same_bits_eq_fg; intro i h1 h2
  rw [tshru_fg _ _ _ h1 h2, bits_ofwords _ _ _ ⟨h1, by rw [hz_fg]; exact h2⟩, hz32_fg]
  by_cases c : i < 32
  · rw [if_pos c, if_pos (by omega), bits_ofwords _ _ _ ⟨by omega, by rw [hz_fg]; omega⟩, hz32_fg,
      show Int.testbit (Int.or (Int.shru xl y) (Int.shl xh (Int.sub Int.iwordsize y))) i
        = (Int.testbit (Int.shru xl y) i || Int.testbit (Int.shl xh (Int.sub Int.iwordsize y)) i)
        from Wrd.bits_or _ _ _ ⟨h1, by simp [Wrd.zwordsize]; omega⟩,
      i32shru_fg _ _ _ h1 c, i32shl_fg _ _ _ h1 c, hs]
    by_cases c1 : i + Int.unsigned y < 32
    · rw [if_pos c1, if_pos c1, if_pos (by omega), Bool.or_false]
    · rw [if_neg c1, if_neg c1, if_neg (by omega), Bool.false_or]
      congr 1; omega
  · rw [if_neg c, i32shru_fg _ _ _ (by omega) (by omega)]
    by_cases c1 : i + Int.unsigned y < 64
    · rw [if_pos c1, if_pos (by omega), bits_ofwords _ _ _ ⟨by omega, by rw [hz_fg]; omega⟩, hz32_fg,
        if_neg (by omega)]
      congr 1; omega
    · rw [if_neg c1, if_neg (by omega)]

theorem decompose_shru_2 :
    ∀ xh xl (y : Int.int),
    Int.zwordsize ≤ Int.unsigned y ∧ Int.unsigned y < zwordsize →
    shru' (ofwords xh xl) y =
    ofwords Int.zero (Int.shru xh (Int.sub y Int.iwordsize)) := by
  intro xh xl y ⟨hy1, hy⟩
  rw [hz32_fg] at hy1; rw [hz_fg] at hy
  have ey := hu_fg y
  have hs : Int.unsigned (Int.sub y Int.iwordsize) = Int.unsigned y - 32 := by
    rw [usub_fg _ _ (by rw [uiw_fg]; exact hy1), uiw_fg]
  apply same_bits_eq_fg; intro i h1 h2
  rw [tshru_fg _ _ _ h1 h2, bits_ofwords _ _ _ ⟨h1, by rw [hz_fg]; exact h2⟩, hz32_fg]
  by_cases c : i < 32
  · rw [if_pos c, i32shru_fg _ _ _ h1 c, hs]
    by_cases c1 : i + Int.unsigned y < 64
    · rw [if_pos c1, if_pos (by omega), bits_ofwords _ _ _ ⟨by omega, by rw [hz_fg]; omega⟩, hz32_fg,
        if_neg (by omega)]
      congr 1; omega
    · rw [if_neg c1, if_neg (by omega)]
  · rw [if_neg c, if_neg (by omega)]; exact (Wrd.bits_zero _).symm

theorem decompose_shr_1 :
    ∀ xh xl (y : Int.int),
    0 ≤ Int.unsigned y ∧ Int.unsigned y < Int.zwordsize →
    shr' (ofwords xh xl) y =
    ofwords (Int.shr xh y)
            (Int.or (Int.shru xl y) (Int.shl xh (Int.sub Int.iwordsize y))) := by
  intro xh xl y ⟨_, hy⟩
  rw [hz32_fg] at hy
  have ey := hu_fg y
  have hs := usubiw_fg y (by omega)
  apply same_bits_eq_fg; intro i h1 h2
  rw [tshr_fg _ _ _ h1 h2, bits_ofwords _ _ _ ⟨h1, by rw [hz_fg]; exact h2⟩, hz32_fg]
  by_cases c : i < 32
  · rw [if_pos c, if_pos (by omega), bits_ofwords _ _ _ ⟨by omega, by rw [hz_fg]; omega⟩, hz32_fg,
      show Int.testbit (Int.or (Int.shru xl y) (Int.shl xh (Int.sub Int.iwordsize y))) i
        = (Int.testbit (Int.shru xl y) i || Int.testbit (Int.shl xh (Int.sub Int.iwordsize y)) i)
        from Wrd.bits_or _ _ _ ⟨h1, by simp [Wrd.zwordsize]; omega⟩,
      i32shru_fg _ _ _ h1 c, i32shl_fg _ _ _ h1 c, hs]
    by_cases c1 : i + Int.unsigned y < 32
    · rw [if_pos c1, if_pos c1, if_pos (by omega), Bool.or_false]
    · rw [if_neg c1, if_neg c1, if_neg (by omega), Bool.false_or]
      congr 1; omega
  · rw [if_neg c, i32shr_fg _ _ _ (by omega) (by omega) hy,
      bits_ofwords _ _ _ ⟨by split <;> omega, by rw [hz_fg]; split <;> omega⟩, hz32_fg,
      if_neg (by split <;> omega)]
    congr 1
    repeat' split
    all_goals omega

theorem decompose_shr_2 :
    ∀ xh xl (y : Int.int),
    Int.zwordsize ≤ Int.unsigned y ∧ Int.unsigned y < zwordsize →
    shr' (ofwords xh xl) y =
    ofwords (Int.shr xh (Int.sub Int.iwordsize Int.one))
            (Int.shr xh (Int.sub y Int.iwordsize)) := by
  intro xh xl y ⟨hy1, hy⟩
  rw [hz32_fg] at hy1; rw [hz_fg] at hy
  have ey := hu_fg y
  have hs : Int.unsigned (Int.sub y Int.iwordsize) = Int.unsigned y - 32 := by
    rw [usub_fg _ _ (by rw [uiw_fg]; exact hy1), uiw_fg]
  have h31 : Int.unsigned (Int.sub Int.iwordsize Int.one) = 31 := by decide
  apply same_bits_eq_fg; intro i h1 h2
  rw [tshr_fg _ _ _ h1 h2, bits_ofwords _ _ _ ⟨by split <;> omega, by rw [hz_fg]; split <;> omega⟩,
    bits_ofwords _ _ _ ⟨h1, by rw [hz_fg]; exact h2⟩, hz32_fg, if_neg (by split <;> omega)]
  by_cases c : i < 32
  · rw [if_pos c, i32shr_fg _ _ _ h1 c (by omega), hs]
    congr 1
    repeat' split
    all_goals omega
  · rw [if_neg c, i32shr_fg _ _ _ (by omega) (by omega) (by omega), h31]
    congr 1
    repeat' split
    all_goals omega

-- Lean: the 32-bit carry, as a natural number.
private theorem carry_fg (x y c : Int.int) :
    (Int.add_carry x y c).toNat = if x.toNat + y.toNat + c.toNat < 2 ^ 32 then 0 else 1 := by
  show (Wrd.add_carry x y c).toNat = _
  unfold Wrd.add_carry
  have hm : Wrd.modulus 32 = 4294967296 := by decide
  rw [hm]
  by_cases h : x.toNat + y.toNat + c.toNat < 2 ^ 32
  · rw [if_pos (by simp only [Wrd.unsigned]; omega), if_pos h]; rfl
  · rw [if_neg (by simp only [Wrd.unsigned]; omega), if_neg h]; rfl

theorem decompose_add :
    ∀ xh xl yh yl,
    add (ofwords xh xl) (ofwords yh yl) =
    ofwords (Int.add (Int.add xh yh) (Int.add_carry xl yl Int.zero))
            (Int.add xl yl) := by
  intro xh xl yh yl
  apply BitVec.eq_of_toNat_eq
  show (ofwords xh xl + ofwords yh yl).toNat = _
  rw [BitVec.toNat_add, uofw_nat_fg, uofw_nat_fg, uofw_nat_fg]
  show _ = (xh + yh + Int.add_carry xl yl Int.zero).toNat * 2 ^ 32 + (xl + yl).toNat
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, carry_fg,
    show (Int.zero : Int.int).toNat = 0 from rfl]
  have := xh.isLt; have := xl.isLt; have := yh.isLt; have := yl.isLt
  split <;> omega

-- Lean: the 32-bit borrow, as a natural number.
private theorem borrow_fg (x y b : Int.int) :
    (Int.sub_borrow x y b).toNat =
      if (x.toNat : _root_.Int) - y.toNat - b.toNat < 0 then 1 else 0 := by
  show (Wrd.sub_borrow x y b).toNat = _
  unfold Wrd.sub_borrow
  by_cases h : (x.toNat : _root_.Int) - y.toNat - b.toNat < 0
  · rw [if_pos h, if_pos (show Wrd.unsigned x - Wrd.unsigned y - Wrd.unsigned b < 0 from h)]; rfl
  · rw [if_neg h, if_neg (show ¬ Wrd.unsigned x - Wrd.unsigned y - Wrd.unsigned b < 0 from h)]; rfl

theorem decompose_sub :
    ∀ xh xl yh yl,
    sub (ofwords xh xl) (ofwords yh yl) =
    ofwords (Int.sub (Int.sub xh yh) (Int.sub_borrow xl yl Int.zero))
            (Int.sub xl yl) := by
  intro xh xl yh yl
  apply BitVec.eq_of_toNat_eq
  show (ofwords xh xl - ofwords yh yl).toNat = _
  rw [BitVec.toNat_sub, uofw_nat_fg, uofw_nat_fg, uofw_nat_fg]
  show _ = (xh - yh - Int.sub_borrow xl yl Int.zero).toNat * 2 ^ 32 + (xl - yl).toNat
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, borrow_fg,
    show (Int.zero : Int.int).toNat = 0 from rfl]
  have := xh.isLt; have := xl.isLt; have := yh.isLt; have := yl.isLt
  split <;> omega

-- Lean: `Int.not` as a natural number.
private theorem not32_fg (x : Int.int) : (Int.not x).toNat = 2 ^ 32 - 1 - x.toNat := by
  show (x ^^^ BitVec.allOnes 32).toNat = _
  rw [BitVec.xor_allOnes, BitVec.toNat_not]

theorem decompose_sub' :
    ∀ xh xl yh yl,
    sub (ofwords xh xl) (ofwords yh yl) =
    ofwords (Int.add (Int.add xh (Int.not yh)) (Int.add_carry xl (Int.not yl) Int.one))
            (Int.sub xl yl) := by
  intro xh xl yh yl
  apply BitVec.eq_of_toNat_eq
  show (ofwords xh xl - ofwords yh yl).toNat = _
  rw [BitVec.toNat_sub, uofw_nat_fg, uofw_nat_fg, uofw_nat_fg]
  show _ = (xh + Int.not yh + Int.add_carry xl (Int.not yl) Int.one).toNat * 2 ^ 32 + (xl - yl).toNat
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub, carry_fg, not32_fg, not32_fg,
    show (Int.one : Int.int).toNat = 1 from rfl]
  have := xh.isLt; have := xl.isLt; have := yh.isLt; have := yl.isLt
  split <;> omega

def mul' (x y : Int.int) : int := repr (Int.unsigned x * Int.unsigned y)

-- Lean: the product of two 32-bit values is below `2^64`; `zdiv` by `2^32` of a natural number.
private theorem mul_lt_fg (x y : Int.int) : x.toNat * y.toNat < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' x.isLt y.isLt) (by decide)

private theorem zdiv32_fg (p : Nat) :
    zdiv (p : _root_.Int) (Wrd.modulus 32) = ((p / 2 ^ 32 : Nat) : _root_.Int) := by
  rw [show Wrd.modulus 32 = ((2 ^ 32 : Nat) : _root_.Int) by decide, zdiv, Int.fdiv_eq_ediv,
    if_pos (Or.inl (Int.natCast_nonneg _)), Int.sub_zero, Int.natCast_ediv]

theorem mul'_mulhu :
    ∀ x y, mul' x y = ofwords (Int.mulhu x y) (Int.mul x y) := by
  intro x y
  apply BitVec.eq_of_toNat_eq
  rw [uofw_nat_fg]
  show (BitVec.ofInt 64 ((x.toNat : _root_.Int) * (y.toNat : _root_.Int))).toNat =
    (Wrd.repr 32 (zdiv ((x.toNat : _root_.Int) * (y.toNat : _root_.Int)) (Wrd.modulus 32))).toNat
      * 2 ^ 32 + (x * y).toNat
  rw [← Int.natCast_mul, zdiv32_fg, Wrd.repr, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_mul]
  have := mul_lt_fg x y
  omega

-- Lean: expansion of a product of two-digit numbers in base `K`.
private theorem expand_fg (a b c d K : Nat) :
    (a * K + b) * (c * K + d) = a * c * (K * K) + (a * d + b * c) * K + b * d := by
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

theorem decompose_mul :
    ∀ xh xl yh yl,
    mul (ofwords xh xl) (ofwords yh yl) =
    ofwords (Int.add (Int.add (hiword (mul' xl yl)) (Int.mul xl yh)) (Int.mul xh yl))
            (loword (mul' xl yl)) := by
  intro xh xl yh yl
  apply BitVec.eq_of_toNat_eq
  show (ofwords xh xl * ofwords yh yl).toNat = _
  rw [BitVec.toNat_mul, uofw_nat_fg, uofw_nat_fg, uofw_nat_fg, expand_fg]
  have hm : (mul' xl yl).toNat = xl.toNat * yl.toNat := by
    show (BitVec.ofInt 64 ((xl.toNat : _root_.Int) * (yl.toNat : _root_.Int))).toNat = _
    rw [← Int.natCast_mul, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (mul_lt_fg xl yl)
  have hhi : ∀ n : int, (hiword n).toNat = n.toNat / 2 ^ 32 % 2 ^ 32 := by
    intro n
    show (BitVec.ofInt 32 ((Wrd.shru n (Wrd.repr 64 32)).toNat : _root_.Int)).toNat = _
    simp only [Wrd.shru, show (Wrd.repr 64 32 : Wrd 64).toNat = 32 from rfl]
    rw [if_neg (by decide), BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  have hlo : ∀ n : int, (loword n).toNat = n.toNat % 2 ^ 32 := by
    intro n
    show (BitVec.ofInt 32 (n.toNat : _root_.Int)).toNat = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  show _ = (hiword (mul' xl yl) + xl * yh + xh * yl).toNat * 2 ^ 32 + (loword (mul' xl yl)).toNat
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, hhi, hlo, hm]
  have := mul_lt_fg xl yl
  omega

theorem decompose_mul_2 :
    ∀ xh xl yh yl,
    mul (ofwords xh xl) (ofwords yh yl) =
    ofwords (Int.add (Int.add (Int.mulhu xl yl) (Int.mul xl yh)) (Int.mul xh yl))
            (Int.mul xl yl) := by
  intro xh xl yh yl
  rw [decompose_mul, mul'_mulhu, hi_ofwords, lo_ofwords]

theorem decompose_ltu :
    ∀ xh xl yh yl,
    ltu (ofwords xh xl) (ofwords yh yl) = if Int.eq xh yh then Int.ltu xl yl else Int.ltu xh yh := by
  intro xh xl yh yl
  show decide (((ofwords xh xl).toNat : _root_.Int) < ((ofwords yh yl).toNat : _root_.Int)) =
    if (xh == yh) = true then decide ((xl.toNat : _root_.Int) < yl.toNat)
    else decide ((xh.toNat : _root_.Int) < yh.toNat)
  rw [uofw_nat_fg, uofw_nat_fg]
  have := xl.isLt; have := yl.isLt
  by_cases h : xh = yh
  · subst h; rw [if_pos (beq_self_eq_true _)]
    apply decide_eq_decide.mpr; constructor <;> intro <;> omega
  · rw [if_neg (by simpa using h)]
    have : xh.toNat ≠ yh.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    apply decide_eq_decide.mpr; constructor <;> intro <;> omega

theorem decompose_leu :
    ∀ xh xl yh yl,
    (!(ltu (ofwords yh yl) (ofwords xh xl))) =
    if Int.eq xh yh then !(Int.ltu yl xl) else Int.ltu xh yh := by
  intro xh xl yh yl
  show (!decide (((ofwords yh yl).toNat : _root_.Int) < ((ofwords xh xl).toNat : _root_.Int))) =
    if (xh == yh) = true then !decide ((yl.toNat : _root_.Int) < xl.toNat)
    else decide ((xh.toNat : _root_.Int) < yh.toNat)
  rw [uofw_nat_fg, uofw_nat_fg, ← decide_not, ← decide_not]
  have := xl.isLt; have := yl.isLt
  by_cases h : xh = yh
  · subst h; rw [if_pos (beq_self_eq_true _)]
    apply decide_eq_decide.mpr; constructor <;> intro <;> omega
  · rw [if_neg (by simpa using h)]
    have : xh.toNat ≠ yh.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    apply decide_eq_decide.mpr; constructor <;> intro <;> omega

theorem decompose_lt :
    ∀ xh xl yh yl,
    lt (ofwords xh xl) (ofwords yh yl) = if Int.eq xh yh then Int.ltu xl yl else Int.lt xh yh := by
  intro xh xl yh yl
  show decide (signed (ofwords xh xl) < signed (ofwords yh yl)) =
    if (xh == yh) = true then decide ((xl.toNat : _root_.Int) < yl.toNat)
    else decide (Int.signed xh < Int.signed yh)
  rw [ofwords_add'', ofwords_add'', two_p_32_fg, hu_fg, hu_fg]
  have := xl.isLt; have := yl.isLt
  simp only [Nat.reducePow] at *
  by_cases h : xh = yh
  · subst h; rw [if_pos (beq_self_eq_true _)]
    apply decide_eq_decide.mpr; constructor <;> intro <;> omega
  · rw [if_neg (by simpa using h)]
    have : Int.signed xh ≠ Int.signed yh := fun e => h (BitVec.toInt_inj.mp e)
    apply decide_eq_decide.mpr; constructor <;> intro <;> omega

theorem decompose_le :
    ∀ xh xl yh yl,
    (!(lt (ofwords yh yl) (ofwords xh xl))) =
    if Int.eq xh yh then !(Int.ltu yl xl) else Int.lt xh yh := by
  intro xh xl yh yl
  show (!decide (signed (ofwords yh yl) < signed (ofwords xh xl))) =
    if (xh == yh) = true then !decide ((yl.toNat : _root_.Int) < xl.toNat)
    else decide (Int.signed xh < Int.signed yh)
  rw [ofwords_add'', ofwords_add'', two_p_32_fg, hu_fg, hu_fg, ← decide_not, ← decide_not]
  have := xl.isLt; have := yl.isLt
  simp only [Nat.reducePow] at *
  by_cases h : xh = yh
  · subst h; rw [if_pos (beq_self_eq_true _)]
    apply decide_eq_decide.mpr; constructor <;> intro <;> omega
  · rw [if_neg (by simpa using h)]
    have : Int.signed xh ≠ Int.signed yh := fun e => h (BitVec.toInt_inj.mp e)
    apply decide_eq_decide.mpr; constructor <;> intro <;> omega

/-- Utility proofs for mixed 32bit and 64bit arithmetic -/

theorem int_sub_ltu :
    ∀ x y,
    Int.ltu x y = true →
    Int.unsigned (Int.sub y x) = unsigned (sub (repr (Int.unsigned y)) (repr (Int.unsigned x))) := by
  intro x y h
  have h' : x.toNat < y.toNat := by simpa [Int.ltu, Wrd.ltu, Wrd.unsigned] using h
  show ((y - x).toNat : _root_.Int) =
    ((BitVec.ofInt 64 (y.toNat : _root_.Int) - BitVec.ofInt 64 (x.toNat : _root_.Int)).toNat : _root_.Int)
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_sub, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

/-! ### Lean: Rocq's definitions of `shl'`, `shru'`, `shr'`

Lean-only block (CONVENTIONS C1; EXCEPTIONS.md, rows `BODY:`): the definitions above test the
amount against the word size before shifting; Rocq's bodies as equations. -/

theorem shl'_rocq_body (x : int) (y : Int.int) :
    shl' x y = repr (Z.shiftl (unsigned x) (Int.unsigned y)) := by
  apply same_bits_eq; intro i hi
  rw [bits_shl' _ _ _ hi, testbit_repr _ _ hi, Z.shiftl_spec _ _ _ hi.1]
  split
  · rw [Z.testbit_neg_r _ _ (by omega)]
  · rfl

theorem shru'_rocq_body (x : int) (y : Int.int) :
    shru' x y = repr (Z.shiftr (unsigned x) (Int.unsigned y)) := by
  apply same_bits_eq; intro i hi
  have := (Int.unsigned_range y).1
  have hz : zwordsize = Wrd.zwordsize 64 := rfl
  rw [bits_shru' _ _ _ hi, testbit_repr _ _ hi, Z.shiftr_spec _ _ _ hi.1]
  split
  · rfl
  · exact (Wrd.bits_above x _ (by omega)).symm

theorem shr'_rocq_body (x : int) (y : Int.int) :
    shr' x y = repr (Z.shiftr (signed x) (Int.unsigned y)) := by
  apply same_bits_eq; intro i hi
  have := (Int.unsigned_range y).1
  rw [bits_shr' _ _ _ hi, testbit_repr _ _ hi, Z.shiftr_spec _ _ _ hi.1,
    Wrd.bits_signed _ _ (by omega)]

end CompCert.Int64

namespace CompCert.Integers

-- Rocq: Strategy 0 [Wordsize_64.wordsize].

abbrev int64 := Int64.int

-- Rocq: Global Opaque Int.repr Int64.repr Byte.repr.

/-! # Specialization to offsets in pointer values -/

namespace Wordsize_Ptrofs

def wordsize : Nat := if Archi.ptr64 then 64 else 32
theorem wordsize_not_zero : wordsize ≠ 0 := by
  unfold wordsize; cases Archi.ptr64 <;> decide

-- Lean: `Archi.ptr64 = true`, so the pointer offsets have 64 bits; `Ptrofs` below specialises
-- `Make` at the literal width 64, which makes `Ptrofs.int` and `Int64.int` the same type
-- (decision, ADAPTATIONS.md, "Integers").
theorem wordsize_eq : wordsize = 64 := rfl

end Wordsize_Ptrofs

-- Rocq: Strategy opaque [Wordsize_Ptrofs.wordsize].

end CompCert.Integers

namespace CompCert.Ptrofs

open Integers

-- Rocq: Include Make(Wordsize_Ptrofs).
-- Lean: the functor application is a namespace of abbreviations specialising the generic
-- definitions of `Wrd` (`Make`) at width 64; the theorems of `Make` are specialised below for the
-- names that the Rocq development uses qualified by this module (ADAPTATIONS.md, "Integers").
-- The definitions that the port had before the mirror (`repr`, `add`, ...) stay `@[inline] def`s
-- (not `abbrev`s as in `Int`, `Byte`, `Int64`): the port's proofs treat them as constants
-- (`simp [Ptrofs.add, Wrd.add]`, `ofs == Ptrofs.zero` hypotheses), and making them reducible
-- breaks those proofs (EXCEPTIONS.md); the arguments and results have the port's type name
-- `Ptrofs` (= `Ptrofs.int`), for the dot notation `ofs.add` used across
-- the port (`I32`, `I64` for `Int.int`, `Int64.int` likewise).
@[inline] def wordsize : Nat := 64
abbrev zwordsize : Int := Wrd.zwordsize 64
abbrev modulus : Int := Wrd.modulus 64
abbrev half_modulus : Int := Wrd.half_modulus 64
@[inline] def max_unsigned : Int := Wrd.max_unsigned 64
@[inline] def max_signed : Int := Wrd.max_signed 64
@[inline] def min_signed : Int := Wrd.min_signed 64
abbrev int : Type := Wrd.int 64
abbrev mkint (intval : Int) (intrange : -1 < intval ∧ intval < modulus) : Ptrofs := Wrd.mkint intval intrange
abbrev intval (n : Ptrofs) : Int := Wrd.intval n
theorem intrange (n : Ptrofs) : -1 < intval n ∧ intval n < modulus := Wrd.intrange n
abbrev Z_mod_modulus (x : Int) : Int := Wrd.Z_mod_modulus 64 x
@[inline] def unsigned (x : Ptrofs) : Int := Wrd.unsigned x
@[inline] def signed (x : Ptrofs) : Int := Wrd.signed x
@[inline] def repr (z : Int) : Ptrofs := Wrd.repr 64 z
@[inline] def zero : Ptrofs := 0
@[inline] def one : Ptrofs := 1
abbrev mone : Ptrofs := Wrd.mone
abbrev iwordsize : Ptrofs := Wrd.iwordsize 64
abbrev eq_dec (x y : Ptrofs) : Decidable (x = y) := Wrd.eq_dec x y
@[inline] def eq (x y : Ptrofs) : Bool := Wrd.eq x y
abbrev lt (x y : Ptrofs) : Bool := Wrd.lt x y
@[inline] def ltu (x y : Ptrofs) : Bool := Wrd.ltu x y
@[inline] def neg (x : Ptrofs) : Ptrofs := Wrd.neg x
@[inline] def add (x y : Ptrofs) : Ptrofs := Wrd.add x y
@[inline] def sub (x y : Ptrofs) : Ptrofs := Wrd.sub x y
@[inline] def mul (x y : Ptrofs) : Ptrofs := Wrd.mul x y
abbrev divs (x y : Ptrofs) : Ptrofs := Wrd.divs x y
abbrev mods (x y : Ptrofs) : Ptrofs := Wrd.mods x y
abbrev divu (x y : Ptrofs) : Ptrofs := Wrd.divu x y
abbrev modu (x y : Ptrofs) : Ptrofs := Wrd.modu x y
abbrev and (x y : Ptrofs) : Ptrofs := Wrd.and x y
abbrev or (x y : Ptrofs) : Ptrofs := Wrd.or x y
abbrev xor (x y : Ptrofs) : Ptrofs := Wrd.xor x y
abbrev not (x : Ptrofs) : Ptrofs := Wrd.not x
abbrev shl (x y : Ptrofs) : Ptrofs := Wrd.shl x y
abbrev shru (x y : Ptrofs) : Ptrofs := Wrd.shru x y
abbrev shr (x y : Ptrofs) : Ptrofs := Wrd.shr x y
abbrev rol (x y : Ptrofs) : Ptrofs := Wrd.rol x y
abbrev ror (x y : Ptrofs) : Ptrofs := Wrd.ror x y
abbrev rolm (x a m : Ptrofs) : Ptrofs := Wrd.rolm x a m
abbrev shrx (x y : Ptrofs) : Ptrofs := Wrd.shrx x y
abbrev mulhu (x y : Ptrofs) : Ptrofs := Wrd.mulhu x y
abbrev mulhs (x y : Ptrofs) : Ptrofs := Wrd.mulhs x y
abbrev negative (x : Ptrofs) : Ptrofs := Wrd.negative x
abbrev add_carry (x y cin : Ptrofs) : Ptrofs := Wrd.add_carry x y cin
abbrev add_overflow (x y cin : Ptrofs) : Ptrofs := Wrd.add_overflow x y cin
abbrev sub_borrow (x y bin : Ptrofs) : Ptrofs := Wrd.sub_borrow x y bin
abbrev sub_overflow (x y bin : Ptrofs) : Ptrofs := Wrd.sub_overflow x y bin
abbrev shr_carry (x y : Ptrofs) : Ptrofs := Wrd.shr_carry x y
abbrev zero_ext (n : Int) (x : Ptrofs) : Ptrofs := Wrd.zero_ext n x
abbrev sign_ext (n : Int) (x : Ptrofs) : Ptrofs := Wrd.sign_ext n x
abbrev one_bits (x : Ptrofs) : List Ptrofs := Wrd.one_bits x
abbrev is_power2 (x : Ptrofs) : Option Ptrofs := Wrd.is_power2 x
abbrev cmp (c : comparison) (x y : Ptrofs) : Bool := Wrd.cmp c x y
@[inline] def cmpu (c : comparison) (x y : Ptrofs) : Bool := Wrd.cmpu c x y
abbrev is_false (x : Ptrofs) : Prop := Wrd.is_false x
abbrev is_true (x : Ptrofs) : Prop := Wrd.is_true x
abbrev notbool (x : Ptrofs) : Ptrofs := Wrd.notbool x
abbrev divmodu2 (nhi nlo : Ptrofs) (d : Ptrofs) : Option (Ptrofs × Ptrofs) := Wrd.divmodu2 nhi nlo d
abbrev divmods2 (nhi nlo : Ptrofs) (d : Ptrofs) : Option (Ptrofs × Ptrofs) := Wrd.divmods2 nhi nlo d
abbrev eqm : Int → Int → Prop := Wrd.eqm 64
abbrev testbit (x : Ptrofs) (i : Int) : Bool := Wrd.testbit x i
abbrev int_of_one_bits (l : List Ptrofs) : Ptrofs := Wrd.int_of_one_bits l
abbrev no_overlap (ofs1 : Ptrofs) (sz1 : Int) (ofs2 : Ptrofs) (sz2 : Int) : Bool := Wrd.no_overlap ofs1 sz1 ofs2 sz2
abbrev size (x : Ptrofs) : Int := Wrd.size x
abbrev unsigned_bitfield_extract (pos width : Int) (n : Ptrofs) : Ptrofs := Wrd.unsigned_bitfield_extract pos width n
abbrev signed_bitfield_extract (pos width : Int) (n : Ptrofs) : Ptrofs := Wrd.signed_bitfield_extract pos width n
abbrev bitfield_insert (pos width : Int) (n p : Ptrofs) : Ptrofs := Wrd.bitfield_insert pos width n p

-- Lean: the theorems of `Make` that the Rocq development uses as `Ptrofs.x`, specialised
-- (`lean/support/MirrorSpecialize.lean`); the others are `Wrd.x`.
mirror_specialize CompCert.Wrd 64 CompCert.Ptrofs : modulus_pos min_signed_neg unsigned_repr_eq
    eqm_refl eqm_refl2 eqm_sym eqm_trans eqm_small_eq eqm_add eqm_neg eqm_sub eqm_mult eqm_samerepr
    eqm_unsigned_repr eqm_unsigned_repr_l eqm_unsigned_repr_r unsigned_range unsigned_range_2
    repr_unsigned repr_signed unsigned_repr signed_repr unsigned_zero unsigned_one eq_spec eq_true
    eq_false add_unsigned add_commut add_zero add_zero_l add_assoc sub_add_opp sub_add_l sub_add_r
    sub_shifted negate_cmpu swap_cmpu translate_cmpu not_ltu ltu_not

@[inline] def to_int (x : Ptrofs) : I32 := Wrd.repr 32 (unsigned x)

@[inline] def to_int64 (x : Ptrofs) : I64 := Wrd.repr 64 (unsigned x)

-- Rocq: `repr (Int.unsigned x)`.
@[inline] def of_int (x : I32) : Ptrofs := Wrd.repr 64 (Wrd.unsigned x)

@[inline] def of_intu (x : I32) : Ptrofs := of_int x

-- Rocq: `repr (Int.signed x)`.
@[inline] def of_ints (x : I32) : Ptrofs := Wrd.repr 64 (Wrd.signed x)

-- Rocq: `repr (Int64.unsigned x)`.
@[inline] def of_int64 (x : I64) : Ptrofs := Wrd.repr 64 (Wrd.unsigned x)

def of_int64u (x : I64) : Ptrofs := of_int64 x

def of_int64s (x : I64) : Ptrofs := repr (Int64.signed x)

section AGREE32

variable (_32 : Archi.ptr64 = false)

include _32 in
theorem modulus_eq32 : modulus = Int.modulus := by
  exact absurd _32 (by decide)

include _32 in
theorem eqm32 :
    ∀ x y, Int.eqm x y ↔ eqm x y := by
  exact absurd _32 (by decide)

def agree32 (a : Ptrofs.int) (b : Int.int) : Prop :=
  Ptrofs.unsigned a = Int.unsigned b

include _32 in
theorem agree32_repr :
    ∀ i, agree32 (Ptrofs.repr i) (Int.repr i) := by
  exact absurd _32 (by decide)

include _32 in
theorem agree32_signed :
    ∀ a b, agree32 a b → Ptrofs.signed a = Int.signed b := by
  exact absurd _32 (by decide)

include _32 in
theorem agree32_of_int :
    ∀ b, agree32 (of_int b) b := by
  exact absurd _32 (by decide)

include _32 in
theorem agree32_of_ints :
    ∀ b, agree32 (of_ints b) b := by
  exact absurd _32 (by decide)

include _32 in
theorem agree32_of_int_eq :
    ∀ a b, agree32 a b → of_int b = a := by
  exact absurd _32 (by decide)

include _32 in
theorem agree32_of_ints_eq :
    ∀ a b, agree32 a b → of_ints b = a := by
  exact absurd _32 (by decide)

include _32 in
theorem agree32_to_int :
    ∀ a, agree32 a (to_int a) := by
  exact absurd _32 (by decide)

include _32 in
theorem agree32_to_int_eq :
    ∀ a b, agree32 a b → to_int a = b := by
  exact absurd _32 (by decide)

include _32 in
theorem agree32_neg :
    ∀ a1 b1, agree32 a1 b1 → agree32 (Ptrofs.neg a1) (Int.neg b1) := by
  exact absurd _32 (by decide)

include _32 in
theorem agree32_add :
    ∀ a1 b1 a2 b2,
    agree32 a1 b1 → agree32 a2 b2 → agree32 (Ptrofs.add a1 a2) (Int.add b1 b2) := by
  exact absurd _32 (by decide)

include _32 in
theorem agree32_sub :
    ∀ a1 b1 a2 b2,
    agree32 a1 b1 → agree32 a2 b2 → agree32 (Ptrofs.sub a1 a2) (Int.sub b1 b2) := by
  exact absurd _32 (by decide)

include _32 in
theorem agree32_mul :
    ∀ a1 b1 a2 b2,
    agree32 a1 b1 → agree32 a2 b2 → agree32 (Ptrofs.mul a1 a2) (Int.mul b1 b2) := by
  exact absurd _32 (by decide)

include _32 in
theorem agree32_divs :
    ∀ a1 b1 a2 b2,
    agree32 a1 b1 → agree32 a2 b2 → agree32 (Ptrofs.divs a1 a2) (Int.divs b1 b2) := by
  exact absurd _32 (by decide)

include _32 in
theorem of_int_to_int :
    ∀ n, of_int (to_int n) = n := by
  exact absurd _32 (by decide)

-- Lean: holds without the section hypothesis `_32` (the port's statement, kept).
theorem to_int_of_int : ∀ n, to_int (of_int n) = n := by
  intro n
  have h : ((n.toNat : _root_.Int)) % 18446744073709551616 = (n.toNat : _root_.Int) := by
    have h1 : n.toNat < 4294967296 := n.isLt
    omega
  simp [to_int, of_int, unsigned, Wrd.repr, Wrd.unsigned, h]

end AGREE32

section AGREE64

variable (_64 : Archi.ptr64 = true)
-- Lean: the AGREE64 lemmas hold without `_64` (`Ptrofs.int` is `Int64.int` here); they keep
-- Rocq's hypothesis, which their Lean proofs do not use.
set_option linter.unusedSectionVars false

include _64 in
theorem modulus_eq64 : modulus = Int64.modulus := rfl

include _64 in
theorem eqm64 :
    ∀ x y, Int64.eqm x y ↔ eqm x y := fun _ _ => Iff.rfl

def agree64 (a : Ptrofs.int) (b : Int64.int) : Prop :=
  Ptrofs.unsigned a = Int64.unsigned b

include _64 in
theorem agree64_repr :
    ∀ i, agree64 (Ptrofs.repr i) (Int64.repr i) := fun _ => rfl

-- Lean: `agree64` is equality (`Ptrofs.int` and `Int64.int` are the same type here).
private theorem agree64_eq_h {a : Ptrofs} {b : I64} (h : agree64 a b) : a = b :=
  BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp h)

include _64 in
theorem agree64_signed :
    ∀ a b, agree64 a b → Ptrofs.signed a = Int64.signed b := by
  intro a b h; rw [agree64_eq_h h]; rfl

include _64 in
theorem agree64_of_int :
    ∀ b, agree64 (of_int64 b) b := by
  intro b; show Wrd.unsigned (Wrd.repr 64 (Wrd.unsigned b)) = Wrd.unsigned b
  rw [Wrd.repr_unsigned]

include _64 in
theorem agree64_of_int_eq :
    ∀ a b, agree64 a b → of_int64 b = a := by
  intro a b h; rw [agree64_eq_h h]; exact Wrd.repr_unsigned b

include _64 in
theorem agree64_to_int :
    ∀ a, agree64 a (to_int64 a) := by
  intro a; show Wrd.unsigned a = Wrd.unsigned (Wrd.repr 64 (Wrd.unsigned a))
  rw [Wrd.repr_unsigned]

include _64 in
theorem agree64_to_int_eq :
    ∀ a b, agree64 a b → to_int64 a = b := by
  intro a b h; rw [← agree64_eq_h h]; exact Wrd.repr_unsigned a

include _64 in
theorem agree64_neg :
    ∀ a1 b1, agree64 a1 b1 → agree64 (Ptrofs.neg a1) (Int64.neg b1) := by
  intro a1 b1 h; rw [agree64_eq_h h]; rfl

include _64 in
theorem agree64_add :
    ∀ a1 b1 a2 b2,
    agree64 a1 b1 → agree64 a2 b2 → agree64 (Ptrofs.add a1 a2) (Int64.add b1 b2) := by
  intro a1 b1 a2 b2 h1 h2; rw [agree64_eq_h h1, agree64_eq_h h2]; rfl

include _64 in
theorem agree64_sub :
    ∀ a1 b1 a2 b2,
    agree64 a1 b1 → agree64 a2 b2 → agree64 (Ptrofs.sub a1 a2) (Int64.sub b1 b2) := by
  intro a1 b1 a2 b2 h1 h2; rw [agree64_eq_h h1, agree64_eq_h h2]; rfl

include _64 in
theorem agree64_mul :
    ∀ a1 b1 a2 b2,
    agree64 a1 b1 → agree64 a2 b2 → agree64 (Ptrofs.mul a1 a2) (Int64.mul b1 b2) := by
  intro a1 b1 a2 b2 h1 h2; rw [agree64_eq_h h1, agree64_eq_h h2]; rfl

include _64 in
theorem agree64_divs :
    ∀ a1 b1 a2 b2,
    agree64 a1 b1 → agree64 a2 b2 → agree64 (Ptrofs.divs a1 a2) (Int64.divs b1 b2) := by
  intro a1 b1 a2 b2 h1 h2; rw [agree64_eq_h h1, agree64_eq_h h2]; rfl

-- Lean: holds without the section hypothesis `_64` (the port's statement, kept).
theorem of_int64_to_int64 : ∀ n, of_int64 (to_int64 n) = n := by
  intro n
  simp [to_int64, of_int64, unsigned, Wrd.repr, Wrd.unsigned]

-- Lean: holds without the section hypothesis `_64` (the port's statement, kept).
theorem to_int64_of_int64 : ∀ n, to_int64 (of_int64 n) = n := by
  intro n
  simp [to_int64, of_int64, unsigned, Wrd.repr, Wrd.unsigned]

end AGREE64

-- Rocq: Global Hint Resolve agree32_repr agree32_of_int agree32_of_ints agree32_of_int_eq agree32_of_ints_eq agree32_to_int agree32_to_int_eq agree32_neg agree32_add agree32_sub agree32_mul agree32_divs agree64_repr agree64_of_int agree64_of_int_eq agree64_to_int agree64_to_int_eq agree64_neg agree64_add agree64_sub agree64_mul agree64_divs : ptrofs.

end CompCert.Ptrofs

namespace CompCert.Integers

-- Rocq: Strategy 0 [Wordsize_Ptrofs.wordsize].

abbrev ptrofs := Ptrofs.int

-- Rocq: Global Opaque Ptrofs.repr.

-- Rocq: Global Hint Resolve Int.modulus_pos Int.eqm_refl Int.eqm_refl2 Int.eqm_sym Int.eqm_trans Int.eqm_small_eq Int.eqm_add Int.eqm_neg Int.eqm_sub Int.eqm_mult Int.eqm_unsigned_repr Int.eqm_unsigned_repr_l Int.eqm_unsigned_repr_r Int.unsigned_range Int.unsigned_range_2 Int.repr_unsigned Int.repr_signed Int.unsigned_repr : ints.

-- Rocq: Global Hint Resolve Int64.modulus_pos Int64.eqm_refl Int64.eqm_refl2 Int64.eqm_sym Int64.eqm_trans Int64.eqm_small_eq Int64.eqm_add Int64.eqm_neg Int64.eqm_sub Int64.eqm_mult Int64.eqm_unsigned_repr Int64.eqm_unsigned_repr_l Int64.eqm_unsigned_repr_r Int64.unsigned_range Int64.unsigned_range_2 Int64.repr_unsigned Int64.repr_signed Int64.unsigned_repr : ints.

-- Rocq: Global Hint Resolve Ptrofs.modulus_pos Ptrofs.eqm_refl Ptrofs.eqm_refl2 Ptrofs.eqm_sym Ptrofs.eqm_trans Ptrofs.eqm_small_eq Ptrofs.eqm_add Ptrofs.eqm_neg Ptrofs.eqm_sub Ptrofs.eqm_mult Ptrofs.eqm_unsigned_repr Ptrofs.eqm_unsigned_repr_l Ptrofs.eqm_unsigned_repr_r Ptrofs.unsigned_range Ptrofs.unsigned_range_2 Ptrofs.repr_unsigned Ptrofs.repr_signed Ptrofs.unsigned_repr : ints.

end CompCert.Integers

/-! Lean: the port's Lean-only conversions between widths (the `Wrd` layer, decision C1). -/

namespace CompCert.Wrd

variable {w : Nat}

/-- The port's narrowing `repr (unsigned x)` (Rocq's `Int64.loword` is `Int64.loword`). -/
@[inline] def lowOf (w' : Nat) (x : Wrd w) : Wrd w' := repr w' (unsigned x)
/-- The port's zero-extending widening (Rocq's `Int64.repr (Int.unsigned x)`). -/
@[inline] def zeroExtendTo (w' : Nat) (x : Wrd w) : Wrd w' := repr w' (unsigned x)
/-- The port's sign-extending widening (Rocq's `Int64.repr (Int.signed x)`). -/
@[inline] def signExtendTo (w' : Nat) (x : Wrd w) : Wrd w' := repr w' (signed x)

-- Lean: the port's former names of `Int64.hiword`, `Int64.loword`, `Int64.ofwords`.
-- Lean: the former bodies, as equations, for the port proofs that unfolded them.
theorem hiword_def (x : I64) : Int64.hiword x = repr 32 (unsigned (shru x (repr 64 32))) := rfl
theorem loword_def (x : I64) : Int64.loword x = repr 32 (unsigned x) := rfl
theorem ofwords_def (hi lo : I32) :
    Int64.ofwords hi lo = or (shl (repr 64 (unsigned hi)) (repr 64 32)) (repr 64 (unsigned lo)) := rfl
end CompCert.Wrd

/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-          Jacques-Henri Jourdan, INRIA Paris-Rocquencourt            -/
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
import CompCert.lib.Integers
import CompCert.lib.IEEE754_extra
import CompCert.x86_64.Archi

-- Lean port of CompCert 3.17 lib/Floats.v; differences: see docs/mirror/ADAPTATIONS.md

/-! Formalization of floating-point numbers, using the Flocq library. -/

/-!
**Lean: no Flocq; floats are IEEE bit patterns** (maintainer decision; `docs/mirror/ADAPTATIONS.md`
"Floats", DESIGN.md §9). CompCert builds its floats on Flocq (`binary64` / `binary32`, ~24 000 lines
of Rocq in the dependency cone of `Cexec`). Lean's `Float` and `Float32` *are* IEEE-754 binary64 /
binary32 with round-to-nearest-even, so the arithmetic collapses to native operations here -- but
the *representation* cannot.

**Why a `float` is a bit pattern and not a Lean `Float`.** Lean's runtime canonicalises NaNs on
both sides of the bit-level conversion. In `libleanshared.so`:

```
lean_float_of_bits:  movq %rdi,%xmm1 ; cmpunordsd %xmm1,%xmm0   (is it a NaN?)
                     andpd / andnpd / orpd ...                  (if so, substitute
                                                                 the default NaN)
lean_float_to_bits:  the same test and the same substitution
```

so `(Float.ofBits 0xfff8123456789abc).toBits = 0x7ff8000000000000`: a Lean `Float` cannot hold the
sign or the payload of a NaN. Flocq specifies all three of `Bopp` (negation), `Babs` (absolute
value) and `Bconv` (single <-> double) exactly on NaNs, so delegating them would be wrong. A
`float` (`CFloat`) is therefore its IEEE bit pattern, and the native `Float` is used only to
compute, never to carry a value.

**The single/double conversions are bit-level Lean code** (`toSingleBitsNonNaN`,
`ofSingleBitsNonNaN`, branch `scm/port-e2e2`). In Lean 4.33 the arithmetic of `Float`/`Float32` is
defined in the logic by Lean core's IEEE model (`Float.Model`), so the kernel evaluates it, but
`Float.toFloat32` and `Float32.toFloat` are `opaque`: delegating `to_single`/`of_single` to them
left those conversions uninterpreted in proofs. Double -> single rounds to nearest, ties to even,
with overflow to infinity; single -> double is exact; NaNs are handled as before. Both are checked
against Flocq by `tools/floatopscheck.sh`.

**`to_int` and friends** are *partial*: `ZofB_range` truncates towards zero and fails on NaN,
infinities and out-of-range values. Native `Float.toUInt64` has undefined behaviour there, so
`truncToInt` below decodes the bit pattern and computes the exact integer.

**Names.** Rocq's modules `Float` and `Float32` are the namespaces `CompCert.Float` and
`CompCert.Float32` (core-name clash rule, CONVENTIONS §2): inside `namespace CompCert…`, `Float.add`
denotes CompCert's `Float.add`; outside (e.g. after `open CompCert`), `Float.add` is Lean core's,
write `CompCert.Float.add`. Lean core's types and functions are written `_root_.Float…` here. The
top-level declarations of `Floats.v` (`float`, `cmp_of_comparison`, `quiet_nan_64`, ...) are in
`CompCert.Floats`. The executable definitions keep the port's former bodies
(the float campaigns and the end-to-end tests compare them byte for byte with CompCert); where a
body differs from Rocq's, its doc comment says how.

**Statements that need Flocq** (real-number semantics `B2R`, `BofZ_exact`, `Bconv` on reals,
round-to-odd, `integer_representable`) are not ported: `docs/mirror/EXCEPTIONS.md` lists them; a
`/- Rocq: ... -/` comment marks each at its place.
-/

-- Rocq: From Coq Require Import Reals Program.
-- Rocq: Require Import Coqlib Zbits Integers.
-- Rocq: From Flocq Require Import BinarySingleNaN Binary Bits Core.
-- Rocq: Require Import IEEE754_extra.
-- Rocq: Require Archi.
-- Rocq: Import ListNotations.
-- Rocq: Close Scope R_scope.
-- Rocq: Open Scope Z_scope.
-- Rocq: Set Asymmetric Patterns.

/-! ### Lean: the bit-pattern representation (no Rocq counterpart)

The counterparts of the Flocq notions that the statements of `Floats.v` use: the types
`binary64`/`binary32` (`CFloat`/`CFloat32`), the constructor `B754_nan s pl`, the predicate
`is_nan`, the NaN payload condition `nan_pl`, and the sign and payload of a NaN. -/

namespace CompCert

/-- Lean: CompCert's `float`, i.e. Flocq `binary64`, as its IEEE bit pattern. -/
structure CFloat where
  ofBits ::
  bits : I64
  deriving Repr, DecidableEq, Inhabited

/-- Lean: CompCert's `float32`, i.e. Flocq `binary32`, as its IEEE bit pattern. -/
structure CFloat32 where
  ofBits ::
  bits : I32
  deriving Repr, DecidableEq, Inhabited

namespace Floats

/-- Lean: Flocq's `nan_pl prec pl` (the payload `pl` has fewer than `prec` digits, i.e.
`pl < 2^(prec-1)`). Payloads are `positive` in Rocq and `Nat` here, hence `0 < pl`. -/
def nan_pl (prec : Nat) (pl : Nat) : Bool := 0 < pl && pl < 2 ^ (prec - 1)

end Floats

namespace Float

/-- Lean: Flocq's `is_nan`, read off the bits (exponent all ones, nonzero fraction), not from
`Float.isNaN`. -/
@[inline] def is_nan (x : CFloat) : Bool :=
  let b := x.bits.toNat
  ((b >>> 52) &&& 0x7FF == 0x7FF) && (b &&& 0xFFFFFFFFFFFFF != 0)

/-- Lean: the sign and payload of a NaN bit pattern, i.e. Flocq's `B754_nan s p`. -/
@[inline] def nanParts (x : CFloat) : Bool × Nat :=
  let b := x.bits.toNat
  (b >>> 63 == 1, b &&& 0xFFFFFFFFFFFFF)

/-- Lean: Flocq's `B754_nan 53 1024 s pl` as a bit pattern (meaningful when `nan_pl 53 pl`). -/
@[inline] private def B754_nan (s : Bool) (pl : Nat) : CFloat :=
  CFloat.ofBits (BitVec.ofNat 64 ((if s then 1 <<< 63 else 0) ||| (0x7FF <<< 52) ||| pl))

private theorem nan_bits_eq (s : Bool) (pl : Nat) (h : pl < 2 ^ 52) :
    (if s then 1 <<< 63 else 0) ||| (0x7FF <<< 52) ||| pl =
      2 ^ 52 * ((if s then 2048 else 0) + 2047) + pl := by
  rw [Nat.two_pow_add_eq_or_of_lt h]
  cases s <;> rfl

/-- Lean: the bit pattern of `B754_nan` is a NaN. -/
private theorem is_nan_B754_nan (s : Bool) (pl : Nat) (h : Floats.nan_pl 53 pl = true) :
    is_nan (B754_nan s pl) = true := by
  simp only [Floats.nan_pl, Bool.and_eq_true, decide_eq_true_eq] at h
  have h52 : pl < 2 ^ 52 := h.2
  have e1 : (0x7FF : Nat) = 2 ^ 11 - 1 := rfl
  have e2 : (0xFFFFFFFFFFFFF : Nat) = 2 ^ 52 - 1 := rfl
  simp only [is_nan, B754_nan, nan_bits_eq s pl h52, BitVec.toNat_ofNat]
  simp only [e1, e2, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  cases s <;> simp <;> omega

/-- Lean: the payload of a NaN satisfies `nan_pl`. -/
private theorem nan_pl_nanParts (x : CFloat) (h : is_nan x = true) :
    Floats.nan_pl 53 (nanParts x).2 = true := by
  have e2 : (0xFFFFFFFFFFFFF : Nat) = 2 ^ 52 - 1 := rfl
  simp only [is_nan, e2, Nat.and_two_pow_sub_one_eq_mod, Bool.and_eq_true, bne_iff_ne] at h
  simp only [Floats.nan_pl, nanParts, e2, Nat.and_two_pow_sub_one_eq_mod, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨Nat.pos_of_ne_zero h.2, Nat.mod_lt _ (by decide)⟩

end Float

namespace Float32

/-- Lean: Flocq's `is_nan` on binary32, read off the bits. -/
@[inline] def is_nan (x : CFloat32) : Bool :=
  let b := x.bits.toNat
  ((b >>> 23) &&& 0xFF == 0xFF) && (b &&& 0x7FFFFF != 0)

/-- Lean: the sign and payload of a binary32 NaN bit pattern. -/
@[inline] def nanParts (x : CFloat32) : Bool × Nat :=
  let b := x.bits.toNat
  (b >>> 31 == 1, b &&& 0x7FFFFF)

/-- Lean: Flocq's `B754_nan 24 128 s pl` as a bit pattern (meaningful when `nan_pl 24 pl`). -/
@[inline] private def B754_nan (s : Bool) (pl : Nat) : CFloat32 :=
  CFloat32.ofBits (BitVec.ofNat 32 ((if s then 1 <<< 31 else 0) ||| (0xFF <<< 23) ||| pl))

private theorem nan_bits_eq (s : Bool) (pl : Nat) (h : pl < 2 ^ 23) :
    (if s then 1 <<< 31 else 0) ||| (0xFF <<< 23) ||| pl =
      2 ^ 23 * ((if s then 256 else 0) + 255) + pl := by
  rw [Nat.two_pow_add_eq_or_of_lt h]
  cases s <;> rfl

/-- Lean: the bit pattern of `B754_nan` is a NaN. -/
private theorem is_nan_B754_nan (s : Bool) (pl : Nat) (h : Floats.nan_pl 24 pl = true) :
    is_nan (B754_nan s pl) = true := by
  simp only [Floats.nan_pl, Bool.and_eq_true, decide_eq_true_eq] at h
  have h23 : pl < 2 ^ 23 := h.2
  have e1 : (0xFF : Nat) = 2 ^ 8 - 1 := rfl
  have e2 : (0x7FFFFF : Nat) = 2 ^ 23 - 1 := rfl
  simp only [is_nan, B754_nan, nan_bits_eq s pl h23, BitVec.toNat_ofNat]
  simp only [e1, e2, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  cases s <;> simp <;> omega

/-- Lean: the payload of a NaN satisfies `nan_pl`. -/
private theorem nan_pl_nanParts (x : CFloat32) (h : is_nan x = true) :
    Floats.nan_pl 24 (nanParts x).2 = true := by
  have e2 : (0x7FFFFF : Nat) = 2 ^ 23 - 1 := rfl
  simp only [is_nan, e2, Nat.and_two_pow_sub_one_eq_mod, Bool.and_eq_true, bne_iff_ne] at h
  simp only [Floats.nan_pl, nanParts, e2, Nat.and_two_pow_sub_one_eq_mod, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨Nat.pos_of_ne_zero h.2, Nat.mod_lt _ (by decide)⟩

end Float32

end CompCert

namespace CompCert.Floats

open Coqlib Zbits Integers

/-- the type of IEE754 double-precision FP numbers -/
abbrev float := CFloat
/-- the type of IEE754 single-precision FP numbers -/
abbrev float32 := CFloat32

/- Rocq: Lemma integer_representable_n :
  forall n : Z, - 2 ^ 53 <= n <= 2 ^ 53 -> integer_representable 53 1024 n.
Not ported (Flocq: `integer_representable` is about real numbers); see EXCEPTIONS.md. -/

/-! Boolean-valued comparisons -/

/-- Lean: Rocq's `Datatypes.comparison` (`Eq`, `Lt`, `Gt`) is `Ordering` (`.eq`, `.lt`, `.gt`). -/
def cmp_of_comparison (c : comparison) (x : Option Ordering) : Bool :=
  match c with
  | Ceq =>
      match x with | some .eq => true | _ => false
  | Cne =>
      match x with | some .eq => false | _ => true
  | Clt =>
      match x with | some .lt => true | _ => false
  | Cle =>
      match x with | some .lt | some .eq => true | _ => false
  | Cgt =>
      match x with | some .gt => true | _ => false
  | Cge =>
      match x with | some .gt | some .eq => true | _ => false

def ordered_of_comparison (x : Option Ordering) : Bool :=
  match x with | none => false | some _ => true

/-- Lean: the port's former body of `cmp_of_comparison` (boolean tests), as a rewriting lemma for
the proofs written against it (CONVENTIONS C1). -/
theorem cmp_of_comparison_eq (c : comparison) (x : Option Ordering) :
    cmp_of_comparison c x =
      match c with
      | Ceq => x == some .eq
      | Cne => x != some .eq
      | Clt => x == some .lt
      | Cle => x == some .lt || x == some .eq
      | Cgt => x == some .gt
      | Cge => x == some .gt || x == some .eq := by
  cases c <;> rcases x with _ | _ | _ | _ <;> rfl

/-- Lean: the port's former body of `ordered_of_comparison`. -/
theorem ordered_of_comparison_eq (x : Option Ordering) : ordered_of_comparison x = x.isSome := by
  cases x <;> rfl

theorem cmp_of_comparison_swap (c : comparison) (x : Option Ordering) :
    cmp_of_comparison (swap_comparison c) x =
      cmp_of_comparison c (match x with | none => none | some x => some x.swap) := by
  cases c <;> rcases x with _ | _ | _ | _ <;> rfl

theorem cmp_of_comparison_ne_eq (x : Option Ordering) :
    cmp_of_comparison .Cne x = !(cmp_of_comparison .Ceq x) := by
  rcases x with _ | _ | _ | _ <;> rfl

theorem cmp_of_comparison_lt_eq_false (x : Option Ordering) :
    cmp_of_comparison .Clt x = true → cmp_of_comparison .Ceq x = true → False := by
  rcases x with _ | _ | _ | _ <;> simp [cmp_of_comparison]

theorem cmp_of_comparison_le_lt_eq (x : Option Ordering) :
    cmp_of_comparison .Cle x = (cmp_of_comparison .Clt x || cmp_of_comparison .Ceq x) := by
  rcases x with _ | _ | _ | _ <;> rfl

theorem cmp_of_comparison_gt_eq_false (x : Option Ordering) :
    cmp_of_comparison .Cgt x = true → cmp_of_comparison .Ceq x = true → False := by
  rcases x with _ | _ | _ | _ <;> simp [cmp_of_comparison]

theorem cmp_of_comparison_ge_gt_eq (x : Option Ordering) :
    cmp_of_comparison .Cge x = (cmp_of_comparison .Cgt x || cmp_of_comparison .Ceq x) := by
  rcases x with _ | _ | _ | _ <;> rfl

theorem cmp_of_comparison_lt_gt_false (x : Option Ordering) :
    cmp_of_comparison .Clt x = true → cmp_of_comparison .Cgt x = true → False := by
  rcases x with _ | _ | _ | _ <;> simp [cmp_of_comparison]

/-! Normalization of NaN payloads -/

-- Lean: Rocq's `Z.to_pos` (`1` on non-positive arguments).
private def Z_to_pos (z : Int) : positive := if 0 < z then z.toNat else 1

/-- Lean: the precision `prec` is a `Nat` (the argument of `nan_pl`); `Z.of_nat n = prec - 1` is
stated in `Int`. -/
theorem normalized_nan (prec n : Nat) (p : positive) :
    (n : Int) = (prec : Int) - 1 → 1 < prec →
    nan_pl prec (Z_to_pos (P_mod_two_p p n)) = true := by
  intro hn hprec
  have hn' : n = prec - 1 := by omega
  obtain ⟨h1, h2⟩ := Zbits.P_mod_two_p_range n p
  simp only [two_power_nat] at h2
  subst hn'
  have hk' : (2 : Nat) ≤ 2 ^ (prec - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, prec - 1 = k + 1 := ⟨prec - 2, by omega⟩
    rw [hk, Nat.pow_succ]; have := @Nat.one_le_two_pow k; omega
  have hc : ((2 ^ (prec - 1) : Nat) : Int) = 2 ^ (prec - 1) := by simp
  unfold nan_pl Z_to_pos
  split <;> simp <;> omega

/-- Transform a Nan payload to a quiet Nan payload.

Lean: the port's body; Rocq's is `Z.to_pos (P_mod_two_p (Pos.lor p ((iter_nat xO 51 1%positive)))
52%nat)`, the same number (`P_mod_two_p x 52` is `x mod 2^52`, nonzero since bit 51 is set). -/
@[inline] def quiet_nan_64_payload (p : Nat) : Nat := (p ||| (1 <<< 51)) &&& 0xFFFFFFFFFFFFF

-- Lean: setting bit `k` and reducing mod `2^(k+1)` gives a valid nonzero payload.
private theorem quiet_payload_bounds (p k : Nat) :
    0 < (p ||| (1 <<< k)) % 2 ^ (k + 1) ∧ (p ||| (1 <<< k)) % 2 ^ (k + 1) < 2 ^ (k + 1) := by
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have h := congrArg (Nat.testBit · k) h0
  simp [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft] at h

theorem quiet_nan_64_proof (p : Nat) : nan_pl 53 (quiet_nan_64_payload p) = true := by
  have e : (0xFFFFFFFFFFFFF : Nat) = 2 ^ (51 + 1) - 1 := rfl
  have := quiet_payload_bounds p 51
  simp only [nan_pl, quiet_nan_64_payload, e, Nat.and_two_pow_sub_one_eq_mod, Bool.and_eq_true,
    decide_eq_true_eq]
  exact this

def quiet_nan_64 (sp : Bool × Nat) : {x : float // Float.is_nan x = true} :=
  let (s, p) := sp
  ⟨Float.B754_nan s (quiet_nan_64_payload p), Float.is_nan_B754_nan _ _ (quiet_nan_64_proof p)⟩

def default_nan_64 := quiet_nan_64 Archi.default_nan_64

/-- Lean: the port's body; Rocq's is `Z.to_pos (P_mod_two_p (Pos.lor p ((iter_nat xO 22
1%positive))) 23%nat)`. -/
@[inline] def quiet_nan_32_payload (p : Nat) : Nat := (p ||| (1 <<< 22)) &&& 0x7FFFFF

theorem quiet_nan_32_proof (p : Nat) : nan_pl 24 (quiet_nan_32_payload p) = true := by
  have e : (0x7FFFFF : Nat) = 2 ^ (22 + 1) - 1 := rfl
  have := quiet_payload_bounds p 22
  simp only [nan_pl, quiet_nan_32_payload, e, Nat.and_two_pow_sub_one_eq_mod, Bool.and_eq_true,
    decide_eq_true_eq]
  exact this

def quiet_nan_32 (sp : Bool × Nat) : {x : float32 // Float32.is_nan x = true} :=
  let (s, p) := sp
  ⟨Float32.B754_nan s (quiet_nan_32_payload p), Float32.is_nan_B754_nan _ _ (quiet_nan_32_proof p)⟩

def default_nan_32 := quiet_nan_32 Archi.default_nan_32

-- Rocq: Local Notation __ := (eq_refl Datatypes.Lt).
-- Rocq: Local Hint Extern 1 (Prec_gt_0 _) => exact (eq_refl Datatypes.Lt) : core.
-- Rocq: Local Hint Extern 1 (_ < _) => exact (eq_refl Datatypes.Lt) : core.

end CompCert.Floats

/-! # Double-precision FP numbers -/

namespace CompCert.Float

open Integers Floats

/-! ## NaN payload manipulations -/

/-! The following definitions are not part of the IEEE754 standard but
    apply to all architectures supported by CompCert. -/

/-! Nan payload operations for single <-> double conversions. -/

/-- Lean: Rocq's `Pos.shiftl_nat p 29`. -/
def expand_nan_payload (p : Nat) : Nat := p <<< 29

theorem expand_nan_proof (p : Nat) :
    nan_pl 24 p = true →
    nan_pl 53 (expand_nan_payload p) = true := by
  unfold nan_pl expand_nan_payload
  intro h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h ⊢
  rw [Nat.shiftLeft_eq]
  have e1 : 2 ^ (24 - 1) = 8388608 := rfl
  have e2 : 2 ^ (53 - 1) = 4503599627370496 := rfl
  have e3 : 2 ^ 29 = 536870912 := rfl
  rw [e1] at h; rw [e2, e3]
  constructor <;> omega

def expand_nan (s : Bool) (p : Nat) (H : nan_pl 24 p = true) : {x : float // is_nan x = true} :=
  ⟨B754_nan s (expand_nan_payload p), is_nan_B754_nan _ _ (expand_nan_proof p H)⟩

/-- Lean: Rocq's `match f with B754_nan s p H => ... | _ => default_nan_64 end` tests `is_nan f`
and reads `(s, p)` off the bits (`nanParts`). -/
def of_single_nan (f : float32) : {x : float // is_nan x = true} :=
  if H : Float32.is_nan f = true then
    if Archi.float_conversion_default_nan
    then default_nan_64
    else if Archi.float_of_single_preserves_sNaN
    then expand_nan (Float32.nanParts f).1 (Float32.nanParts f).2 (Float32.nan_pl_nanParts f H)
    else quiet_nan_64 ((Float32.nanParts f).1, expand_nan_payload (Float32.nanParts f).2)
  else default_nan_64

/-- (The `quiet_nan_64_payload p` before the right shift is redundant with
     the `quiet_nan_32_payload p` performed after, in `to_single_nan`.
     However the former ensures that the result of the right shift is
     not 0 and therefore representable as a positive.)

Lean: Rocq's `Pos.shiftr_nat (quiet_nan_64_payload p) 29`. -/
def reduce_nan_payload (p : Nat) : Nat := quiet_nan_64_payload p >>> 29

def to_single_nan (f : float) : {x : float32 // Float32.is_nan x = true} :=
  if is_nan f = true then
    if Archi.float_conversion_default_nan
    then default_nan_32
    else quiet_nan_32 ((nanParts f).1, reduce_nan_payload (nanParts f).2)
  else default_nan_32

/-! NaN payload operations for opposite and absolute value. -/

def neg_nan (f : float) : {x : float // is_nan x = true} :=
  if H : is_nan f = true then
    ⟨B754_nan (!(nanParts f).1) (nanParts f).2, is_nan_B754_nan _ _ (nan_pl_nanParts f H)⟩
  else default_nan_64

def abs_nan (f : float) : {x : float // is_nan x = true} :=
  if H : is_nan f = true then
    ⟨B754_nan false (nanParts f).2, is_nan_B754_nan _ _ (nan_pl_nanParts f H)⟩
  else default_nan_64

/-! When an arithmetic operation returns a NaN, the sign and payload
  of this NaN are not fully specified by the IEEE standard, and vary
  among the architectures supported by CompCert.  However, the following
  behavior applies to all the supported architectures: the payload is either
- a default payload, independent of the arguments, or
- the payload of one of the NaN arguments, if any.

For each supported architecture, the functions `Archi.choose_nan_64`
and `Archi.choose_nan_32` determine the payload of the result as a
function of the payloads of the NaN arguments.

Additionally, signaling NaNs are converted to quiet NaNs, as required by the standard.
-/

/-- Lean: on x86-64, `choose_nan_64` returns the first NaN argument without giving signaling NaNs
priority, and `default_nan_64` has sign `true`; the payload is the low 52 bits and quieting sets
bit 51. -/
@[inline] def cons_pl (x : float) (l : List (Bool × Nat)) : List (Bool × Nat) :=
  if is_nan x then nanParts x :: l else l

def unop_nan (x : float) : {x : float // is_nan x = true} :=
  quiet_nan_64 (Archi.choose_nan_64 (cons_pl x []))

def binop_nan (x y : float) : {x : float // is_nan x = true} :=
  quiet_nan_64 (Archi.choose_nan_64 (cons_pl x (cons_pl y [])))

/-! Lean: the executable NaN helpers used by the operations below (the port's former definitions;
they compute the values of Rocq's `quiet_nan_64`, `default_nan_64`, `binop_nan`, `unop_nan`:
`quietNaN_eq`, `defaultNaN_eq`, `binopNaN_eq`, `unopNaN_eq`). -/

/-- Lean: a binary64 payload is signaling when its quiet bit is clear. -/
@[inline] private def isSignalingPayload (p : Nat) : Bool := (p >>> 51) &&& 1 == 0

/-- Lean: the value of `quiet_nan_64 (s, p)`. -/
@[inline] def quietNaN (s : Bool) (p : Nat) : CFloat :=
  CFloat.ofBits (BitVec.ofNat 64
    ((if s then 1 <<< 63 else 0) ||| (0x7FF <<< 52) ||| quiet_nan_64_payload p))

/-- Lean: the value of `default_nan_64`. -/
def defaultNaN : CFloat := quietNaN Archi.default_nan_64.1 Archi.default_nan_64.2

/-- Lean: `Archi.choose_nan_64`. -/
def chooseNaN (l : List (Bool × Nat)) : Bool × Nat := Archi.choose_nan_64 l

/-- Lean: the value of `binop_nan`. -/
def binopNaN (x y : CFloat) : CFloat :=
  let (s, p) := chooseNaN (cons_pl x (cons_pl y []))
  quietNaN s p

/-- Lean: the value of `unop_nan`. -/
private def unopNaN (x : CFloat) : CFloat :=
  let (s, p) := chooseNaN (cons_pl x [])
  quietNaN s p

private theorem quietNaN_eq (s : Bool) (p : Nat) : (quiet_nan_64 (s, p)).1 = quietNaN s p := rfl

private theorem defaultNaN_eq : default_nan_64.1 = defaultNaN := rfl

private theorem binopNaN_eq (x y : float) : (binop_nan x y).1 = binopNaN x y := rfl

private theorem unopNaN_eq (x : float) : (unop_nan x).1 = unopNaN x := rfl

/-! For fused multiply-add, the order in which arguments are examined
  to select a NaN payload varies across platforms.  E.g. in `fma x y z`,
  x86 considers `x` first, then `y`, then `z`, while ARM considers `z` first,
  then `x`, then `y`.  The corresponding permutation is defined
  for each target, as function `Archi.fma_order`. -/

def fma_nan_1 (x y z : float) : {x : float // is_nan x = true} :=
  let (a, b, c) := Archi.fma_order x y z
  quiet_nan_64 (Archi.choose_nan_64 (cons_pl a (cons_pl b (cons_pl c []))))

/-! One last wrinkle for fused multiply-add: `fma zero infinity nan`
  can return either the quiesced `nan`, or the default NaN arising out
  of the invalid operation `zero * infinity`.  Of our target platforms,
  only ARM honors the latter case.  The choice between the default NaN
  and `nan` is done as in the case of two-argument arithmetic operations. -/

-- Lean: Flocq's patterns `B754_infinity _` and `B754_zero _`, read off the bits.
private def is_infinity (x : CFloat) : Bool :=
  x.bits.toNat &&& 0x7FFFFFFFFFFFFFFF == 0x7FF0000000000000
private def is_zero (x : CFloat) : Bool := x.bits.toNat &&& 0x7FFFFFFFFFFFFFFF == 0

def fma_nan (x y z : float) : {x : float // is_nan x = true} :=
  if (is_infinity x && is_zero y) || (is_zero x && is_infinity y) then
    if Archi.fma_invalid_mul_is_nan
    then quiet_nan_64 (Archi.choose_nan_64 (Archi.default_nan_64 :: cons_pl z []))
    else fma_nan_1 x y z
  else
    fma_nan_1 x y z

/-! ## Operations over double-precision floats -/

/-- the float `+0.0` -/
@[inline] def zero : float := CFloat.ofBits 0

/-- Lean: `{f1 = f2} + {f1 <> f2}` is `Decidable (f1 = f2)`; Flocq's `Beq_dec` is the structural
equality of the bit patterns. -/
def eq_dec (f1 f2 : float) : Decidable (f1 = f2) := decEq f1 f2

/-- Lean: the boolean form of `eq_dec`, used by the executable code (`Val.eq`, `Asmgen`, `mul`):
it separates `+0.0` from `-0.0` and distinguishes NaN payloads. -/
@[inline] def eqDec (x y : CFloat) : Bool := x.bits == y.bits

/-! Arithmetic operations -/

/-- opposite (change sign)

Lean: Flocq's `Bopp` with `neg_nan` (`lib/Floats.v:209`): flip the sign bit and change nothing
else, a NaN's payload included. -/
@[inline] def neg (x : float) : float := CFloat.ofBits (x.bits ^^^ 0x8000000000000000)

/-- absolute value (set sign to `+`)

Lean: Flocq's `Babs` with `abs_nan`: clear the sign bit. Note that `if x < 0.0 then -x else x` is
*not* this -- it leaves `-0.0` and negative NaNs alone. -/
@[inline] def abs (x : float) : float := CFloat.ofBits (x.bits &&& 0x7FFFFFFFFFFFFFFF)

/-! Lean: crossing between the bit pattern and the native float. -/

/-- Lean: the Lean `Float` with this bit pattern. A NaN comes back canonicalised (see the note at
the top), so this is for computing only. -/
@[inline] def toNative (x : CFloat) : _root_.Float :=
  _root_.Float.ofBits (UInt64.ofNat x.bits.toNat)

@[inline] def ofNative (x : _root_.Float) : CFloat :=
  CFloat.ofBits (BitVec.ofNat 64 (_root_.Float.toBits x).toNat)

/-- Lean: the result of a binary operation: the IEEE value, except that a NaN result is
`binop_nan`, not the hardware's. This covers both ways `Bplus` &co. can produce one -- an operand
that is a NaN, whose payload propagates, and an invalid operation on non-NaN operands
(`inf - inf`, `0 * inf`, `0 / 0`), where `cons_pl` yields the empty list and `choose_nan` falls back
on `default_nan_64`. The hardware must not be trusted here even in the second case: x86's `sqrtsd`
of a negative returns the *negative* quiet NaN, so delegating would diverge on a host whose
invalid-operation NaN is not the positive one. -/
@[inline] def binopResult (x y : CFloat) (native : _root_.Float) : CFloat :=
  let r := ofNative native
  if is_nan r then binopNaN x y else r

/-- square root

Lean: `Bsqrt` with `unop_nan`; see `binopResult`. -/
@[inline] def sqrt (x : float) : float :=
  let r := ofNative (toNative x).sqrt
  if is_nan r then unopNaN x else r

/-- addition -/
@[inline] def add (x y : float) : float := binopResult x y (toNative x + toNative y)
/-- subtraction -/
@[inline] def sub (x y : float) : float := binopResult x y (toNative x - toNative y)

/-- Lean: the float `2.0` (used by `mul` and `of_int`). -/
@[inline] def two : CFloat := CFloat.ofBits 0x4000000000000000

/-- multiplication

Lean: multiplication by exactly `2.0` is the same correctly-rounded IEEE operation as
self-addition. Making CompCert's `mul2_add` identity computational avoids importing the much
larger Flocq proof. -/
@[inline] def mul (x y : float) : float :=
  if eqDec y two then add x x
  else if eqDec x two then add y y
  else binopResult x y (toNative x * toNative y)

/-- Lean: Flocq's `Bexact_inverse 53 1024` over the bit patterns: the value of `exact_inverse`,
which is defined in the Properties section as in Rocq (`div` needs it here). It recognizes the
finite powers of two whose reciprocal is exactly representable. -/
def exactInverseBits (x : CFloat) : Option CFloat :=
  let b := x.bits.toNat
  let sign := b &&& 0x8000000000000000
  let exp := (b >>> 52) &&& 0x7ff
  let frac := b &&& 0xfffffffffffff
  if exp == 0 then none
  else if exp < 2046 && frac == 0 then
    some (.ofBits (BitVec.ofNat 64 (sign ||| ((2046 - exp) <<< 52))))
  else none

/-- division

Lean: on the exact-power-of-two domain recognized by `exact_inverse`, CompCert's Flocq theorem
`div_mul_inverse` identifies division with multiplication by the exact reciprocal; making that case
computational exposes the theorem by reduction. All other inputs retain the native IEEE
implementation. -/
@[inline] def div (x y : float) : float :=
  match exactInverseBits y with
  | some inv => mul x inv
  | none => binopResult x y (toNative x / toNative y)

/- Rocq: Definition fma: float -> float -> float -> float :=
  Bfma 53 1024 __ __ fma_nan mode_NE. (**r fused multiply-add [x * y + z] *)
Not ported: no x86 builtin or instruction reaches `Float.fma` (the x86 platform builtins are
`fmin`/`fmax`), and the bit-level layer has no exact fused rounding; see EXCEPTIONS.md. -/

/-- Lean: comparison core shared by binary32 and binary64. The inputs are the NaN and sign bits and
the sign-stripped IEEE magnitudes. -/
private def compareBits (xNaN yNaN xSign ySign : Bool)
    (xMagnitude yMagnitude : Nat) : Option Ordering :=
  if xNaN = true ∨ yNaN = true then none
  else if xMagnitude = 0 ∧ yMagnitude = 0 then some .eq
  else if xSign ≠ ySign then if xSign then some .lt else some .gt
  else if xMagnitude < yMagnitude then if xSign then some .gt else some .lt
  else if xMagnitude = yMagnitude then some .eq
  else if xSign then some .lt else some .gt

/-- general comparison

Lean: Flocq's `Bcompare`, computed from the IEEE bit patterns. NaNs are unordered, the two signed
zeroes compare equal, and the order of magnitudes is reversed for negative numbers. -/
def compare (f1 f2 : float) : Option Ordering :=
  let xb := f1.bits.toNat
  let yb := f2.bits.toNat
  let xm := xb &&& 0x7FFFFFFFFFFFFFFF
  let ym := yb &&& 0x7FFFFFFFFFFFFFFF
  let xs := xb >>> 63 == 1
  let ys := yb >>> 63 == 1
  compareBits (is_nan f1) (is_nan f2) xs ys xm ym

/-- Boolean comparison -/
@[inline] def cmp (c : comparison) (f1 f2 : float) : Bool := cmp_of_comparison c (compare f1 f2)
@[inline] def ordered (f1 f2 : float) : Bool := ordered_of_comparison (compare f1 f2)

/-! Conversions -/

/-! Lean: bit-level rounding helpers of `to_single` and `of_single` (Flocq's `Bconv` on non-NaN
inputs). -/

/-- Lean: number of bits of `n` (`0` for `0`), by structural recursion on a fuel of 64 steps:
kernel-evaluable (no well-founded recursion). Used only on significands below `2^53`. -/
private def bitLength (n : Nat) : Nat :=
  go 64 n 0
where
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, n, acc => if n == 0 then acc else go fuel (n >>> 1) (acc + 1)

/-- Lean: `sig / 2^shift` rounded to nearest, ties to even. -/
private def roundShiftNE (sig shift : Nat) : Nat :=
  if shift == 0 then sig
  else
    let q := sig >>> shift
    let rem := sig - (q <<< shift)
    let half := 1 <<< (shift - 1)
    if rem > half || (rem == half && q % 2 == 1) then q + 1 else q

/-- Lean: bit pattern of the binary32 number nearest (ties to even) to `(-1)^s * sig * 2^exp`,
overflowing to infinity: IEEE 754 rounding of a finite value, as Flocq's `Bconv` to binary32 on
non-NaN inputs. -/
private def roundToSingleBits (s : Nat) (sig : Nat) (exp : Int) : Nat :=
  if sig == 0 then s <<< 31
  else
    let lead : Int := exp + (bitLength sig : Int) - 1
    let qexp0 : Int := max (lead - 23) (-149)
    -- `qexp0 ≥ exp` on every input from a binary64 (53-bit significand) or a
    -- 64-bit integer; the left shift covers the general case exactly.
    let q0 := if qexp0 ≥ exp then roundShiftNE sig (qexp0 - exp).toNat
              else sig <<< (exp - qexp0).toNat
    let (q, qexp) := if q0 == (1 <<< 24) then ((1 <<< 23 : Nat), qexp0 + 1) else (q0, qexp0)
    if q ≥ (1 <<< 23) then
      let e32 := qexp + 150
      if e32 ≥ 255 then (s <<< 31) ||| (0xFF <<< 23)
      else (s <<< 31) ||| (e32.toNat <<< 23) ||| (q - (1 <<< 23))
    else (s <<< 31) ||| q

/-- Lean: bit-level conversion of a non-NaN binary64 to binary32 (round to nearest, ties to even;
overflow to infinity). Replaces the runtime's `Float.toFloat32`, which is `opaque` in the logic. -/
private def toSingleBitsNonNaN (b : Nat) : Nat :=
  let s := b >>> 63
  let e := (b >>> 52) &&& 0x7FF
  let m := b &&& 0xFFFFFFFFFFFFF
  if e == 0x7FF then (s <<< 31) ||| (0xFF <<< 23)          -- infinity
  else if e == 0 then roundToSingleBits s m (-1074)        -- zero or subnormal
  else roundToSingleBits s (0x10000000000000 + m) ((e : Int) - 1075)

/-- Lean: bit-level conversion of a non-NaN binary32 to binary64 (exact). Replaces the runtime's
`Float32.toFloat`, which is `opaque` in the logic. -/
private def ofSingleBitsNonNaN (b : Nat) : Nat :=
  let s := b >>> 31
  let e := (b >>> 23) &&& 0xFF
  let m := b &&& 0x7FFFFF
  if e == 0xFF then (s <<< 63) ||| (0x7FF <<< 52)          -- infinity
  else if e == 0 then
    if m == 0 then s <<< 63                                 -- signed zero
    else                                                    -- subnormal: normal in binary64
      let k := bitLength m - 1
      (s <<< 63) ||| ((k + 874) <<< 52) ||| ((m - (1 <<< k)) <<< (52 - k))
  else (s <<< 63) ||| ((e + 896) <<< 52) ||| (m <<< 29)

/-- Lean: `Bconv` with `of_single_nan`. On x86-64 (`Archi.float_conversion_default_nan = false`,
`Archi.float_of_single_preserves_sNaN = false`) a NaN keeps its sign, its payload is shifted left by
29 bits (`expand_nan_payload`) and quieted (`quiet_nan_64`). Everything else is the exact
widening. -/
def of_single (f : float32) : float :=
  if Float32.is_nan f then
    if Archi.float_conversion_default_nan then defaultNaN
    else
      let b := f.bits.toNat
      let s := b >>> 31
      let expanded := ((b &&& 0x7FFFFF) <<< 29) &&& 0xFFFFFFFFFFFFF
      let p := if Archi.float_of_single_preserves_sNaN then expanded
        else quiet_nan_64_payload expanded
      CFloat.ofBits (BitVec.ofNat 64 ((s <<< 63) ||| (0x7FF <<< 52) ||| p))
  else CFloat.ofBits (BitVec.ofNat 64 (ofSingleBitsNonNaN f.bits.toNat))

/-- Lean: `Bconv` with `to_single_nan`: a NaN keeps its sign, and its payload is quieted
(`quiet_nan_64_payload`), shifted right by 29 bits (`reduce_nan_payload`) and quieted again in
32-bit form (`quiet_nan_32`). -/
def to_single (f : float) : float32 :=
  if is_nan f then
    if Archi.float_conversion_default_nan then
      let (s, p) := Archi.default_nan_32
      let q := (p ||| (1 <<< 22)) &&& 0x7FFFFF
      CFloat32.ofBits (BitVec.ofNat 32
        ((if s then 1 <<< 31 else 0) ||| (0xFF <<< 23) ||| q))
    else
      let b := f.bits.toNat
      let s := b >>> 63
      let q := quiet_nan_64_payload (b &&& 0xFFFFFFFFFFFFF)
      let p := ((q >>> 29) ||| (1 <<< 22)) &&& 0x7FFFFF
      CFloat32.ofBits (BitVec.ofNat 32 ((s <<< 31) ||| (0xFF <<< 23) ||| p))
  else CFloat32.ofBits (BitVec.ofNat 32 (toSingleBitsNonNaN f.bits.toNat))

/-- Lean: exact truncation towards zero, i.e. Flocq's `ZofB`. `none` on NaN and infinities. -/
def truncToInt (x : CFloat) : Option Int :=
  let b := x.bits.toNat
  let s := b >>> 63
  let e := (b >>> 52) &&& 0x7FF
  let m := b &&& 0xFFFFFFFFFFFFF
  if e == 0x7FF then none                      -- NaN or infinity
  else
    let mag : Int :=
      if e == 0 then 0                         -- subnormal: |x| < 1
      else
        let sig : Int := (0x10000000000000 + m : Nat)
        let ex : Int := (e : Int) - 1075
        if ex ≥ 0 then sig * Coqlib.two_power_nat ex.toNat
        else zdiv sig (Coqlib.two_power_nat (-ex).toNat) -- sig >= 0, so floor = trunc
    some (if s == 1 then -mag else mag)

/-- Lean: Flocq's `ZofB_range`. -/
def truncToIntRange (x : CFloat) (lo hi : Int) : Option Int :=
  match truncToInt x with
  | none => none
  | some z => if lo ≤ z && z ≤ hi then some z else none

/-- conversion to signed 32-bit int -/
def to_int (f : float) : Option int :=
  (truncToIntRange f (Int.min_signed) (Int.max_signed)).map (Int.repr)
/-- conversion to unsigned 32-bit int -/
def to_intu (f : float) : Option int :=
  (truncToIntRange f 0 (Int.max_unsigned)).map (Int.repr)
/-- conversion to signed 64-bit int -/
def to_long (f : float) : Option int64 :=
  (truncToIntRange f (Int64.min_signed) (Int64.max_signed)).map (Int64.repr)
/-- conversion to unsigned 64-bit int -/
def to_longu (f : float) : Option int64 :=
  (truncToIntRange f 0 (Int64.max_unsigned)).map (Int64.repr)

/-- conversion from signed 32-bit int

Lean: Flocq's `BofZ` is Lean's IEEE `Float.ofInt`; the case `2` is `two` (the same float, by
computation: `of_int_eq`), which makes `mul2_add` hold by reduction. -/
@[inline] def of_int (n : int) : float :=
  if n == (2 : int) then two else ofNative (_root_.Float.ofInt (Int.signed n))
/-- conversion from unsigned 32-bit int -/
@[inline] def of_intu (n : int) : float := ofNative (_root_.Float.ofInt (Int.unsigned n))

/-- conversion from signed 64-bit int -/
@[inline] def of_long (n : int64) : float := ofNative (_root_.Float.ofInt (Int64.signed n))
/-- conversion from unsigned 64-bit int -/
@[inline] def of_longu (n : int64) : float := ofNative (_root_.Float.ofInt (Int64.unsigned n))

/-- Lean: Rocq's body of `of_int` (`BofZ` of `Int.signed n`) as an equation: the special case
`2` of the executable body is the value of the general one. -/
private theorem of_int_eq (n : int) : of_int n = ofNative (_root_.Float.ofInt (Int.signed n)) := by
  by_cases h : n = 2
  · subst h; decide +kernel
  · have hb : (n == 2) = false := by simpa using h
    simp only [of_int, hb, Bool.false_eq_true, ite_false]

/- Rocq: Definition from_parsed (base:positive) (intPart:positive) (expPart:Z) : float :=
  Bparse 53 1024 __ __ base intPart expPart.
Not ported: used only by the extracted front end (literal parsing, before Csyntax); see
EXCEPTIONS.md. -/

/-! Conversions between floats and their concrete in-memory representation
    as a sequence of 64 bits. -/

@[inline] def to_bits (f : float) : int64 := f.bits
@[inline] def of_bits (b : int64) : float := CFloat.ofBits b

@[inline] def from_words (hi lo : int) : float := of_bits (Int64.ofwords hi lo)

/-! ## Properties -/

/-! Below are the only properties of floating-point arithmetic that we
  rely on in the compiler proof. -/

/-! Some tactics * -/

-- Rocq: Ltac compute_this val := let x := fresh in set val as x in *; vm_compute in x; subst x.
-- Rocq: Ltac smart_omega := ... zify; lia.

/-! Commutativity properties of addition and multiplication. -/

-- Lean: the commutativity of Lean's IEEE model (`Float.Model.UnpackedFloat`), shared with binary32.
private theorem unpacked_add_comm (spec : _root_.Float.Model.Format)
    (a b : _root_.Float.Model.UnpackedFloat) :
    _root_.Float.Model.UnpackedFloat.add spec a b =
      _root_.Float.Model.UnpackedFloat.add spec b a := by
  cases a <;> cases b <;> simp only [_root_.Float.Model.UnpackedFloat.add]
  case infinity.infinity s t => cases s <;> cases t <;> rfl
  case zero.zero s t => cases s <;> cases t <;> rfl
  case finite.finite => rw [Int.min_comm, Int.add_comm]

private theorem sign_mul_comm (s t : _root_.Float.Model.UnpackedFloat.Sign) : s * t = t * s := by
  cases s <;> cases t <;> rfl

private theorem unpacked_mul_comm (spec : _root_.Float.Model.Format)
    (a b : _root_.Float.Model.UnpackedFloat) :
    _root_.Float.Model.UnpackedFloat.mul spec a b =
      _root_.Float.Model.UnpackedFloat.mul spec b a := by
  cases a <;> cases b <;> simp only [_root_.Float.Model.UnpackedFloat.mul]
  all_goals first
    | rfl
    | (rw [sign_mul_comm]; done)
    | rw [sign_mul_comm, Nat.mul_comm, Int.add_comm]

private theorem native_add_comm (a b : _root_.Float) : a + b = b + a := by
  show _root_.Float.ofModel (_root_.Float.Model.add _ _) =
    _root_.Float.ofModel (_root_.Float.Model.add _ _)
  simp only [_root_.Float.Model.add, unpacked_add_comm]

private theorem native_mul_comm (a b : _root_.Float) : a * b = b * a := by
  show _root_.Float.ofModel (_root_.Float.Model.mul _ _) =
    _root_.Float.ofModel (_root_.Float.Model.mul _ _)
  simp only [_root_.Float.Model.mul, unpacked_mul_comm]

private theorem binopNaN_comm (x y : float) (h : is_nan x = false ∨ is_nan y = false) :
    binopNaN x y = binopNaN y x := by
  rcases h with h | h <;> simp [binopNaN, cons_pl, h]

private theorem eqDec_true {x y : CFloat} (h : eqDec x y = true) : x = y := by
  cases x; cases y; simp_all [eqDec]

theorem add_commut (x y : float) : is_nan x = false ∨ is_nan y = false → add x y = add y x := by
  intro h
  simp only [add, binopResult, native_add_comm (toNative x), binopNaN_comm x y h]

theorem mul_commut (x y : float) : is_nan x = false ∨ is_nan y = false → mul x y = mul y x := by
  intro h
  unfold mul
  cases h1 : eqDec y two <;> cases h2 : eqDec x two <;>
    simp only [Bool.false_eq_true, ite_false, ite_true]
  · simp only [binopResult, native_mul_comm (toNative x), binopNaN_comm x y h]
  · rw [eqDec_true h1, eqDec_true h2]

/-! Multiplication by 2 is diagonal addition. -/

theorem mul2_add (f : float) : add f f = mul f (of_int (Int.repr 2)) := by
  have h2 : of_int (Int.repr 2) = two := by decide +kernel
  have h3 : eqDec two two = true := by decide +kernel
  rw [h2]; unfold mul; rw [h3]; rfl

/-! Divisions that can be turned into multiplication by an inverse. -/

abbrev exact_inverse : float → Option float := exactInverseBits

theorem div_mul_inverse (x y z : float) : exact_inverse y = some z → div x y = mul x z := by
  intro h
  unfold div
  rw [show exactInverseBits y = some z from h]

/-! Properties of comparisons. -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- Lean: Flocq's `Bcompare_swap` for the comparison core.
private theorem compareBitsSwap (xn yn xs ys : Bool) (xm ym : Nat) :
    compareBits yn xn ys xs ym xm =
      (compareBits xn yn xs ys xm ym).map Ordering.swap := by
  cases xn <;> cases yn <;> cases xs <;> cases ys <;>
    simp [compareBits]
  all_goals repeat' split
  all_goals try omega
  all_goals try rfl

/-- Lean: Flocq's `Bcompare_swap` (kernel-checked order fact for the executable comparison). -/
theorem compareSwap (x y : float) :
    compare y x = (compare x y).map Ordering.swap := by
  simp only [compare]
  apply compareBitsSwap

theorem cmp_swap (c : comparison) (x y : float) : cmp (swap_comparison c) x y = cmp c y x := by
  simp only [cmp, compareSwap x y, cmp_of_comparison_swap]
  cases compare x y <;> rfl

theorem cmp_ne_eq (f1 f2 : float) : cmp .Cne f1 f2 = !(cmp .Ceq f1 f2) :=
  cmp_of_comparison_ne_eq _

theorem cmp_lt_eq_false (f1 f2 : float) :
    cmp .Clt f1 f2 = true → cmp .Ceq f1 f2 = true → False :=
  cmp_of_comparison_lt_eq_false _

theorem cmp_le_lt_eq (f1 f2 : float) : cmp .Cle f1 f2 = (cmp .Clt f1 f2 || cmp .Ceq f1 f2) :=
  cmp_of_comparison_le_lt_eq _

theorem cmp_gt_eq_false (x y : float) : cmp .Cgt x y = true → cmp .Ceq x y = true → False :=
  cmp_of_comparison_gt_eq_false _

theorem cmp_ge_gt_eq (f1 f2 : float) : cmp .Cge f1 f2 = (cmp .Cgt f1 f2 || cmp .Ceq f1 f2) :=
  cmp_of_comparison_ge_gt_eq _

theorem cmp_lt_gt_false (f1 f2 : float) :
    cmp .Clt f1 f2 = true → cmp .Cgt f1 f2 = true → False :=
  cmp_of_comparison_lt_gt_false _

/-! Properties of conversions to/from in-memory representation.
  The conversions are bijective (one-to-one). -/

theorem of_to_bits (f : float) : of_bits (to_bits f) = f := rfl

theorem to_of_bits (b : int64) : to_bits (of_bits b) = b := rfl

/-! Conversions between floats and unsigned ints can be defined
  in terms of conversions between floats and signed ints.
  (Most processors provide only the latter, forcing the compiler
  to emulate the former.) -/

/-- `0x8000_0000` -/
def ox8000_0000 : int := Int.repr Int.half_modulus
/-- `0x7FFF_FFFF` -/
def ox7FFF_FFFF : int := Int.repr Int.max_signed

-- Lean: `signed x = unsigned x` below the half modulus.
private theorem signed_eq_unsigned {w : Nat} (x : Wrd w) (h : 2 * x.toNat < 2 ^ w) :
    Wrd.signed x = Wrd.unsigned x := by
  unfold Wrd.signed Wrd.unsigned
  exact BitVec.toInt_eq_toNat_of_lt h

private theorem ltu_lt {w : Nat} {x y : Wrd w} (h : Wrd.ltu x y = true) :
    Wrd.unsigned x < Wrd.unsigned y :=
  of_decide_eq_true h

theorem of_intu_of_int_1 (x : int) :
    Int.ltu x ox8000_0000 = true →
    of_intu x = of_int x := by
  intro h
  have hu : Wrd.unsigned ox8000_0000 = 2147483648 := by decide +kernel
  have h1 : Wrd.unsigned x < Wrd.unsigned ox8000_0000 := ltu_lt h
  rw [hu] at h1
  have h' : x.toNat < 2147483648 := Int.ofNat_lt.mp h1
  rw [of_int_eq]
  unfold of_intu
  exact congrArg (fun z => ofNative (_root_.Float.ofInt z)) (signed_eq_unsigned x (by omega)).symm

/- Rocq: Theorem of_intu_of_int_2 / of_intu_of_int_3 / to_intu_to_int_1 / to_intu_to_int_2.
Not ported: they relate Flocq's real-number semantics of `add`/`sub`/`cmp` with the integer
conversions (`BofZ_plus`, `BofZ_minus`, `BofZ_exact`, `Bcompare_correct`, `ZofB_range_minus`); see
EXCEPTIONS.md. -/

/-! Conversions from ints to floats can be defined as bitwise manipulations
  over the in-memory representation.  This is what the PowerPC port does.
  The trick is that `from_words 0x4330_0000 x` is the float
  `2^52 + of_intu x`. -/

/-- `0x4330_0000` -/
def ox4330_0000 : int := Int.repr 1127219200

/- Rocq: Lemma split_bits_or / from_words_value / from_words_eq; Theorem of_intu_from_words.
Not ported (Flocq: `split_bits`, `B2R`, `BofZ_exact`, `BofZ_minus`); see EXCEPTIONS.md. -/

theorem ox8000_0000_signed_unsigned (x : int) :
    Int.unsigned (Int.add x ox8000_0000) = Int.signed x + Int.half_modulus := by
  have hh : Int.half_modulus = 2147483648 := by decide +kernel
  have ho : ox8000_0000.toNat = 2147483648 := by decide +kernel
  have h := x.isLt
  rw [hh]
  unfold Int.unsigned Int.add Int.signed Wrd.unsigned Wrd.add Wrd.signed
  rw [BitVec.toNat_add, ho, BitVec.toInt_eq_toNat_cond]
  by_cases hc : 2 * BitVec.toNat x < 2 ^ 32
  · rw [if_pos hc]; omega
  · rw [if_neg hc]; omega

/- Rocq: Theorem of_int_from_words.
Not ported (Flocq: `BofZ_minus`, through `from_words_eq`); see EXCEPTIONS.md. -/

/-- `0x4530_0000` -/
def ox4530_0000 : int := Int.repr 1160773632

/- Rocq: Lemma split_bits_or' / from_words_value' / from_words_eq'; Theorem of_longu_from_words /
of_long_from_words.
Not ported (Flocq: `split_bits`, `B2R`, `BofZ_representable`, `BofZ_plus`, `BofZ_minus`); see
EXCEPTIONS.md. -/

/-! Conversions from 64-bit integers can be expressed in terms of
  conversions from their 32-bit halves. -/

/- Rocq: Theorem of_longu_decomp / of_long_decomp.
Not ported (Flocq: `BofZ_mult`, `BofZ_plus`, `integer_representable`); see EXCEPTIONS.md. -/

/-! Conversions from unsigned longs can be expressed in terms of conversions from signed longs.
    If the unsigned long is too big, a round-to-odd must be performed on it
    to avoid double rounding. -/

theorem of_longu_of_long_1 (x : int64) :
    Int64.ltu x (Int64.repr Int64.half_modulus) = true →
    of_longu x = of_long x := by
  intro h
  have hu : Wrd.unsigned (Int64.repr Int64.half_modulus) = 9223372036854775808 := by
    decide +kernel
  have h1 : Wrd.unsigned x < Wrd.unsigned (Int64.repr Int64.half_modulus) := ltu_lt h
  rw [hu] at h1
  have h' : x.toNat < 9223372036854775808 := Int.ofNat_lt.mp h1
  unfold of_longu of_long
  exact congrArg (fun z => ofNative (_root_.Float.ofInt z)) (signed_eq_unsigned x (by omega)).symm

/- Rocq: Theorem of_longu_of_long_2.
Not ported (Flocq: `BofZ_round_odd`, `Bmult` on reals); see EXCEPTIONS.md. -/

/-! Conversions to/from 32-bit integers can be implemented by going through 64-bit integers. -/

theorem ZofB_range_widen (f : float) (n min1 max1 min2 max2 : Int) :
    truncToIntRange f min1 max1 = some n →
    min2 ≤ min1 → max1 ≤ max2 →
    truncToIntRange f min2 max2 = some n := by
  unfold truncToIntRange
  cases truncToInt f with
  | none => simp
  | some z =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.ite_none_right_eq_some,
      Option.some.injEq]
    intro ⟨⟨h1, h2⟩, h3⟩ h4 h5
    exact ⟨⟨by omega, by omega⟩, h3⟩

-- Lean: `signed (repr w z) = z` and `unsigned (repr w z) = z` in range, and the ranges.
private theorem signed_repr64 (z : Int) (h1 : -9223372036854775808 ≤ z)
    (h2 : z ≤ 9223372036854775807) : Int64.signed (Int64.repr z) = z := by
  unfold Int64.signed Int64.repr Wrd.signed Wrd.repr
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem unsigned_repr64 (z : Int) (h1 : 0 ≤ z) (h2 : z ≤ 18446744073709551615) :
    Int64.unsigned (Int64.repr z) = z := by
  unfold Int64.unsigned Int64.repr Wrd.unsigned Wrd.repr
  rw [BitVec.toNat_ofInt]
  omega

private theorem signed_repr32 (z : Int) (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    Int.signed (Int.repr z) = z := by
  unfold Int.signed Int.repr Wrd.signed Wrd.repr
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem unsigned_repr32 (z : Int) (h1 : 0 ≤ z) (h2 : z ≤ 4294967295) :
    Int.unsigned (Int.repr z) = z := by
  unfold Int.unsigned Int.repr Wrd.unsigned Wrd.repr
  rw [BitVec.toNat_ofInt]
  omega

private theorem signed_range32 (n : int) :
    -2147483648 ≤ Int.signed n ∧ Int.signed n ≤ 2147483647 := by
  have h := n.isLt
  unfold Int.signed Wrd.signed
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases hc : 2 * BitVec.toNat n < 2 ^ 32
  · rw [if_pos hc]; omega
  · rw [if_neg hc]; omega

private theorem unsigned_range32 (n : int) : 0 ≤ Int.unsigned n ∧ Int.unsigned n ≤ 4294967295 := by
  have h := n.isLt
  unfold Int.unsigned Wrd.unsigned
  omega

private theorem truncToIntRange_some {f : float} {lo hi z : Int}
    (h : truncToIntRange f lo hi = some z) : lo ≤ z ∧ z ≤ hi := by
  revert h
  unfold truncToIntRange
  cases truncToInt f with
  | none => simp
  | some z' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.ite_none_right_eq_some,
      Option.some.injEq]
    intro ⟨⟨h1, h2⟩, h3⟩
    exact h3 ▸ ⟨h1, h2⟩

theorem to_int_to_long (f : float) (n : int) :
    to_int f = some n → to_long f = some (Int64.repr (Int.signed n)) := by
  unfold to_int to_long
  cases hz : truncToIntRange f (Int.min_signed) (Int.max_signed) with
  | none => simp
  | some z =>
    simp only [Option.map_some, Option.some.injEq]
    intro hn; subst hn
    obtain ⟨h1, h2⟩ := truncToIntRange_some hz
    have hmin : Int.min_signed = -2147483648 := by decide +kernel
    have hmax : Int.max_signed = 2147483647 := by decide +kernel
    rw [hmin] at h1; rw [hmax] at h2
    rw [ZofB_range_widen f z _ _ _ _ hz (by decide +kernel) (by decide +kernel), Option.map_some,
      signed_repr32 z h1 h2]

theorem to_intu_to_longu (f : float) (n : int) :
    to_intu f = some n → to_longu f = some (Int64.repr (Int.unsigned n)) := by
  unfold to_intu to_longu
  cases hz : truncToIntRange f 0 (Int.max_unsigned) with
  | none => simp
  | some z =>
    simp only [Option.map_some, Option.some.injEq]
    intro hn; subst hn
    obtain ⟨h1, h2⟩ := truncToIntRange_some hz
    have hmax : Int.max_unsigned = 4294967295 := by decide +kernel
    rw [hmax] at h2
    rw [ZofB_range_widen f z _ _ _ _ hz (Int.le_refl 0) (by decide +kernel), Option.map_some,
      unsigned_repr32 z h1 h2]

theorem to_intu_to_long (f : float) (n : int) :
    to_intu f = some n → to_long f = some (Int64.repr (Int.unsigned n)) := by
  unfold to_intu to_long
  cases hz : truncToIntRange f 0 (Int.max_unsigned) with
  | none => simp
  | some z =>
    simp only [Option.map_some, Option.some.injEq]
    intro hn; subst hn
    obtain ⟨h1, h2⟩ := truncToIntRange_some hz
    have hmax : Int.max_unsigned = 4294967295 := by decide +kernel
    rw [hmax] at h2
    rw [ZofB_range_widen f z _ _ _ _ hz (by decide +kernel) (by decide +kernel), Option.map_some,
      unsigned_repr32 z h1 h2]

theorem of_int_of_long (n : int) : of_int n = of_long (Int64.repr (Int.signed n)) := by
  obtain ⟨h1, h2⟩ := signed_range32 n
  have hr := signed_repr64 (Int.signed n) (by omega) (by omega)
  by_cases hn : n = 2
  · subst hn; decide +kernel
  · have hb : (n == 2) = false := by simpa using hn
    simp only [of_int, of_long, hb, hr, Bool.false_eq_true, ite_false]

theorem of_intu_of_longu (n : int) : of_intu n = of_longu (Int64.repr (Int.unsigned n)) := by
  obtain ⟨h1, h2⟩ := unsigned_range32 n
  simp only [of_intu, of_longu, unsigned_repr64 (Int.unsigned n) h1 (by omega)]

theorem of_intu_of_long (n : int) : of_intu n = of_long (Int64.repr (Int.unsigned n)) := by
  obtain ⟨h1, h2⟩ := unsigned_range32 n
  simp only [of_intu, of_long, signed_repr64 (Int.unsigned n) (by omega) (by omega)]

end CompCert.Float

/-! # Single-precision FP numbers -/

namespace CompCert.Float32

open Integers Floats

def neg_nan (f : float32) : {x : float32 // is_nan x = true} :=
  if H : is_nan f = true then
    ⟨B754_nan (!(nanParts f).1) (nanParts f).2, is_nan_B754_nan _ _ (nan_pl_nanParts f H)⟩
  else default_nan_32

def abs_nan (f : float32) : {x : float32 // is_nan x = true} :=
  if H : is_nan f = true then
    ⟨B754_nan false (nanParts f).2, is_nan_B754_nan _ _ (nan_pl_nanParts f H)⟩
  else default_nan_32

/-- Lean: the same x86-64 first-NaN policy as for `binary64`: the payload is the low 23 bits,
quieting sets bit 22, and the default NaN has sign `true`. -/
@[inline] def cons_pl (x : float32) (l : List (Bool × Nat)) : List (Bool × Nat) :=
  if is_nan x then nanParts x :: l else l

def unop_nan (x : float32) : {x : float32 // is_nan x = true} :=
  quiet_nan_32 (Archi.choose_nan_32 (cons_pl x []))

def binop_nan (x y : float32) : {x : float32 // is_nan x = true} :=
  quiet_nan_32 (Archi.choose_nan_32 (cons_pl x (cons_pl y [])))

/-! Lean: the executable NaN helpers (see `Float.quietNaN`). -/

/-- Lean: a binary32 payload is signaling when its quiet bit is clear. -/
@[inline] private def isSignalingPayload (p : Nat) : Bool := (p >>> 22) &&& 1 == 0

/-- Lean: the value of `quiet_nan_32 (s, p)`. -/
@[inline] def quietNaN (s : Bool) (p : Nat) : CFloat32 :=
  CFloat32.ofBits (BitVec.ofNat 32
    ((if s then 1 <<< 31 else 0) ||| (0xFF <<< 23) ||| quiet_nan_32_payload p))

/-- Lean: the value of `default_nan_32`. -/
def defaultNaN : CFloat32 := quietNaN Archi.default_nan_32.1 Archi.default_nan_32.2

/-- Lean: `Archi.choose_nan_32`. -/
def chooseNaN (l : List (Bool × Nat)) : Bool × Nat := Archi.choose_nan_32 l

/-- Lean: the value of `binop_nan`. -/
def binopNaN (x y : CFloat32) : CFloat32 :=
  let (s, p) := chooseNaN (cons_pl x (cons_pl y []))
  quietNaN s p

/-- Lean: the value of `unop_nan`. -/
private def unopNaN (x : CFloat32) : CFloat32 :=
  let (s, p) := chooseNaN (cons_pl x [])
  quietNaN s p

private theorem quietNaN_eq (s : Bool) (p : Nat) : (quiet_nan_32 (s, p)).1 = quietNaN s p := rfl

private theorem defaultNaN_eq : default_nan_32.1 = defaultNaN := rfl

private theorem binopNaN_eq (x y : float32) : (binop_nan x y).1 = binopNaN x y := rfl

private theorem unopNaN_eq (x : float32) : (unop_nan x).1 = unopNaN x := rfl

def fma_nan_1 (x y z : float32) : {x : float32 // is_nan x = true} :=
  let (a, b, c) := Archi.fma_order x y z
  quiet_nan_32 (Archi.choose_nan_32 (cons_pl a (cons_pl b (cons_pl c []))))

-- Lean: Flocq's patterns `B754_infinity _` and `B754_zero _`, read off the bits.
private def is_infinity (x : CFloat32) : Bool := x.bits.toNat &&& 0x7FFFFFFF == 0x7F800000
private def is_zero (x : CFloat32) : Bool := x.bits.toNat &&& 0x7FFFFFFF == 0

def fma_nan (x y z : float32) : {x : float32 // is_nan x = true} :=
  if (is_infinity x && is_zero y) || (is_zero x && is_infinity y) then
    if Archi.fma_invalid_mul_is_nan
    then quiet_nan_32 (Archi.choose_nan_32 (Archi.default_nan_32 :: cons_pl z []))
    else fma_nan_1 x y z
  else
    fma_nan_1 x y z

/-! ## Operations over single-precision floats -/

/-- the float `+0.0` -/
@[inline] def zero : float32 := CFloat32.ofBits 0

/-- Lean: `{f1 = f2} + {f1 <> f2}` is `Decidable (f1 = f2)`. -/
def eq_dec (f1 f2 : float32) : Decidable (f1 = f2) := decEq f1 f2

/-- Lean: the boolean form of `eq_dec`, used by the executable code. -/
@[inline] def eqDec (x y : CFloat32) : Bool := x.bits == y.bits

/-! Arithmetic operations -/

/-- opposite (change sign)

Lean: `Bopp` with `neg_nan`; see `Float.neg`. -/
@[inline] def neg (x : float32) : float32 := CFloat32.ofBits (x.bits ^^^ 0x80000000)

/-- absolute value (set sign to `+`)

Lean: `Babs` with `abs_nan`; see `Float.abs`. -/
@[inline] def abs (x : float32) : float32 := CFloat32.ofBits (x.bits &&& 0x7FFFFFFF)

/-! Lean: crossing between the bit pattern and the native float. -/

@[inline] def toNative (x : CFloat32) : _root_.Float32 :=
  _root_.Float32.ofBits (UInt32.ofNat x.bits.toNat)

@[inline] def ofNative (x : _root_.Float32) : CFloat32 :=
  CFloat32.ofBits (BitVec.ofNat 32 (_root_.Float32.toBits x).toNat)

/-- Lean: see `Float.binopResult`. -/
@[inline] def binopResult (x y : CFloat32) (native : _root_.Float32) : CFloat32 :=
  let r := ofNative native
  if is_nan r then binopNaN x y else r

/-- square root

Lean: `Bsqrt` with `unop_nan`, as `Float.sqrt` (no executable path of the port uses it). -/
@[inline] def sqrt (x : float32) : float32 :=
  let r := ofNative (toNative x).sqrt
  if is_nan r then unopNaN x else r

/-- addition -/
@[inline] def add (x y : float32) : float32 := binopResult x y (toNative x + toNative y)
/-- subtraction -/
@[inline] def sub (x y : float32) : float32 := binopResult x y (toNative x - toNative y)

/-- Lean: the float `2.0`. -/
@[inline] def two : CFloat32 := CFloat32.ofBits 0x40000000

/-- multiplication

Lean: see `Float.mul`. -/
@[inline] def mul (x y : float32) : float32 :=
  if eqDec y two then add x x
  else if eqDec x two then add y y
  else binopResult x y (toNative x * toNative y)

/-- Lean: binary32 counterpart of `Float.exactInverseBits` (the value of `exact_inverse`). -/
def exactInverseBits (x : CFloat32) : Option CFloat32 :=
  let b := x.bits.toNat
  let sign := b &&& 0x80000000
  let exp := (b >>> 23) &&& 0xff
  let frac := b &&& 0x7fffff
  if exp == 0 then none
  else if exp < 254 && frac == 0 then
    some (.ofBits (BitVec.ofNat 32 (sign ||| ((254 - exp) <<< 23))))
  else none

/-- division

Lean: see `Float.div`. -/
@[inline] def div (x y : float32) : float32 :=
  match exactInverseBits y with
  | some inv => mul x inv
  | none => binopResult x y (toNative x / toNative y)

/- Rocq: Definition fma: float32 -> float32 -> float32 -> float32 :=
  Bfma 24 128 __ __ fma_nan mode_NE. (**r fused multiply-add [x * y + z] *)
Not ported (as `Float.fma`); see EXCEPTIONS.md. -/

/-- general comparison -/
def compare (f1 f2 : float32) : Option Ordering :=
  let xb := f1.bits.toNat
  let yb := f2.bits.toNat
  let xm := xb &&& 0x7FFFFFFF
  let ym := yb &&& 0x7FFFFFFF
  let xs := xb >>> 31 == 1
  let ys := yb >>> 31 == 1
  Float.compareBits (is_nan f1) (is_nan f2) xs ys xm ym

/-- comparison -/
@[inline] def cmp (c : comparison) (f1 f2 : float32) : Bool := cmp_of_comparison c (compare f1 f2)
@[inline] def ordered (f1 f2 : float32) : Bool := ordered_of_comparison (compare f1 f2)

/-! Conversions -/

@[inline] def of_double (f : float) : float32 := Float.to_single f
@[inline] def to_double (f : float32) : float := Float.of_single f

/-- conversion to signed 32-bit int

Lean: binary32 -> binary64 is exact, so truncation is delegated to `Float.to_int` (Rocq's body is
`ZofB_range` on binary32; the two agree by Rocq's `to_int_double`). -/
def to_int (f : float32) : Option int := Float.to_int (to_double f)
/-- conversion to unsigned 32-bit int -/
def to_intu (f : float32) : Option int := Float.to_intu (to_double f)
/-- conversion to signed 64-bit int -/
def to_long (f : float32) : Option int64 := Float.to_long (to_double f)
/-- conversion to unsigned 64-bit int -/
def to_longu (f : float32) : Option int64 := Float.to_longu (to_double f)

/-- conversion from signed 32-bit int to single-precision float -/
@[inline] def of_int (n : int) : float32 :=
  if n == (2 : int) then two else ofNative (_root_.Float32.ofInt (Int.signed n))
/-- conversion from unsigned 32-bit int to single-precision float

Lean: CompCert/Flocq's `Float32.of_intu_double`: every unsigned 32-bit integer is represented
exactly in binary64, so conversion to binary64 followed by the correctly-rounded conversion to
binary32 agrees with direct conversion to binary32. This formulation also matches the x86
Selection expansion. -/
@[inline] def of_intu (n : int) : float32 := Float.to_single (Float.of_intu n)

/-- conversion from signed 64-bit int to single-precision float -/
@[inline] def of_long (n : int64) : float32 := ofNative (_root_.Float32.ofInt (Int64.signed n))
/-- conversion from unsigned 64-bit int to single-precision float -/
@[inline] def of_longu (n : int64) : float32 := ofNative (_root_.Float32.ofInt (Int64.unsigned n))

/-- Lean: Rocq's body of `of_int` (`BofZ` of `Int.signed n`) as an equation: the special case
`2` of the executable body is the value of the general one. -/
private theorem of_int_eq (n : int) : of_int n = ofNative (_root_.Float32.ofInt (Int.signed n)) := by
  by_cases h : n = 2
  · subst h; decide +kernel
  · have hb : (n == 2) = false := by simpa using h
    simp only [of_int, hb, Bool.false_eq_true, ite_false]

/- Rocq: Definition from_parsed (base:positive) (intPart:positive) (expPart:Z) : float32 :=
  Bparse 24 128 __ __ base intPart expPart.
Not ported (as `Float.from_parsed`); see EXCEPTIONS.md. -/

/-! Conversions between floats and their concrete in-memory representation
    as a sequence of 32 bits. -/

@[inline] def to_bits (f : float32) : int := f.bits
@[inline] def of_bits (b : int) : float32 := CFloat32.ofBits b

/-! ## Properties -/

/-! Commutativity properties of addition and multiplication. -/

private theorem native_add_comm (a b : _root_.Float32) : a + b = b + a := by
  show _root_.Float32.ofModel (_root_.Float32.Model.add _ _) =
    _root_.Float32.ofModel (_root_.Float32.Model.add _ _)
  simp only [_root_.Float32.Model.add, Float.unpacked_add_comm]

private theorem native_mul_comm (a b : _root_.Float32) : a * b = b * a := by
  show _root_.Float32.ofModel (_root_.Float32.Model.mul _ _) =
    _root_.Float32.ofModel (_root_.Float32.Model.mul _ _)
  simp only [_root_.Float32.Model.mul, Float.unpacked_mul_comm]

private theorem binopNaN_comm (x y : float32) (h : is_nan x = false ∨ is_nan y = false) :
    binopNaN x y = binopNaN y x := by
  rcases h with h | h <;> simp [binopNaN, cons_pl, h]

private theorem eqDec_true {x y : CFloat32} (h : eqDec x y = true) : x = y := by
  cases x; cases y; simp_all [eqDec]

theorem add_commut (x y : float32) :
    is_nan x = false ∨ is_nan y = false → add x y = add y x := by
  intro h
  simp only [add, binopResult, native_add_comm (toNative x), binopNaN_comm x y h]

theorem mul_commut (x y : float32) :
    is_nan x = false ∨ is_nan y = false → mul x y = mul y x := by
  intro h
  unfold mul
  cases h1 : eqDec y two <;> cases h2 : eqDec x two <;>
    simp only [Bool.false_eq_true, ite_false, ite_true]
  · simp only [binopResult, native_mul_comm (toNative x), binopNaN_comm x y h]
  · rw [eqDec_true h1, eqDec_true h2]

/-! Multiplication by 2 is diagonal addition. -/

theorem mul2_add (f : float32) : add f f = mul f (of_int (Int.repr 2)) := by
  have h2 : of_int (Int.repr 2) = two := by decide +kernel
  have h3 : eqDec two two = true := by decide +kernel
  rw [h2]; unfold mul; rw [h3]; rfl

/-! Divisions that can be turned into multiplication by an inverse. -/

abbrev exact_inverse : float32 → Option float32 := exactInverseBits

theorem div_mul_inverse (x y z : float32) : exact_inverse y = some z → div x y = mul x z := by
  intro h
  unfold div
  rw [show exactInverseBits y = some z from h]

/-! Properties of comparisons. -/

/-- Lean: Flocq's `Bcompare_swap` (kernel-checked order fact for the executable comparison). -/
theorem compareSwap (x y : float32) :
    compare y x = (compare x y).map Ordering.swap := by
  simp only [compare]
  apply Float.compareBitsSwap

theorem cmp_swap (c : comparison) (x y : float32) :
    cmp (swap_comparison c) x y = cmp c y x := by
  simp only [cmp, compareSwap x y, cmp_of_comparison_swap]
  cases compare x y <;> rfl

theorem cmp_ne_eq (f1 f2 : float32) : cmp .Cne f1 f2 = !(cmp .Ceq f1 f2) :=
  cmp_of_comparison_ne_eq _

theorem cmp_lt_eq_false (f1 f2 : float32) :
    cmp .Clt f1 f2 = true → cmp .Ceq f1 f2 = true → False :=
  cmp_of_comparison_lt_eq_false _

theorem cmp_le_lt_eq (f1 f2 : float32) : cmp .Cle f1 f2 = (cmp .Clt f1 f2 || cmp .Ceq f1 f2) :=
  cmp_of_comparison_le_lt_eq _

theorem cmp_gt_eq_false (x y : float32) : cmp .Cgt x y = true → cmp .Ceq x y = true → False :=
  cmp_of_comparison_gt_eq_false _

theorem cmp_ge_gt_eq (f1 f2 : float32) : cmp .Cge f1 f2 = (cmp .Cgt f1 f2 || cmp .Ceq f1 f2) :=
  cmp_of_comparison_ge_gt_eq _

theorem cmp_lt_gt_false (f1 f2 : float32) :
    cmp .Clt f1 f2 = true → cmp .Cgt f1 f2 = true → False :=
  cmp_of_comparison_lt_gt_false _

section cmp_double
/-! Lean: the bit-level facts behind `cmp_double` (no Rocq counterpart: Rocq derives it from
Flocq's `Bconv_correct`). The widening `ofSingleBitsNonNaN` keeps the sign bit and maps the
binary32 magnitude `e * 2^23 + m` (exponent field `e`, fraction `m`) to `magW e m * 2^29`, which is
strictly monotone and zero only at zero; NaNs stay NaNs. -/

open CompCert.Float

-- Lean: `bitLength n` is the number of binary digits of `n`.
private theorem bitLength_go_spec (fuel n acc : Nat) (h : n < 2 ^ fuel) (hn : 0 < n) :
    ∃ L, bitLength.go fuel n acc = acc + L ∧ 1 ≤ L ∧ 2 ^ (L - 1) ≤ n ∧ n < 2 ^ L := by
  induction fuel generalizing n acc with
  | zero => simp at h; omega
  | succ f ih =>
    simp only [bitLength.go]
    have hne : (n == 0) = false := by simp; omega
    rw [hne]; simp only [Bool.false_eq_true, ite_false]
    by_cases h1 : n = 1
    · subst h1
      refine ⟨1, ?_, by omega, by simp, by simp⟩
      cases f with
      | zero => simp [bitLength.go]
      | succ f' => simp [bitLength.go]
    · have hpos : 0 < n >>> 1 := by rw [Nat.shiftRight_eq_div_pow]; simp; omega
      have hlt : n >>> 1 < 2 ^ f := by
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ] at *; simp at *; omega
      obtain ⟨L, hL, h1L, h2L, h3L⟩ := ih (n >>> 1) (acc + 1) hlt hpos
      refine ⟨L + 1, by rw [hL]; omega, by omega, ?_, ?_⟩
      · rw [Nat.shiftRight_eq_div_pow] at h2L; simp at h2L
        have : 2 ^ (L + 1 - 1) = 2 * 2 ^ (L - 1) := by
          rw [show L + 1 - 1 = (L - 1) + 1 by omega, Nat.pow_succ]; omega
        omega
      · rw [Nat.shiftRight_eq_div_pow] at h3L; simp at h3L
        rw [Nat.pow_succ]; omega

private theorem bitLength_spec (n : Nat) (h : n < 2 ^ 64) (hn : 0 < n) :
    1 ≤ bitLength n ∧ 2 ^ (bitLength n - 1) ≤ n ∧ n < 2 ^ bitLength n := by
  obtain ⟨L, hL, h1, h2, h3⟩ := bitLength_go_spec 64 n 0 h hn
  unfold bitLength; rw [hL]; simp; exact ⟨h1, h2, h3⟩

private theorem or2 (s Q : Nat) (hQ : Q < 2048) : (s <<< 63) ||| (Q <<< 52) = s * 2^63 + Q * 2^52 := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_comm s, ← Nat.two_pow_add_eq_or_of_lt (by omega)]

private theorem or3 (s Q X : Nat) (hQ : Q < 2048) (hX : X < 2 ^ 52) :
    (s <<< 63) ||| (Q <<< 52) ||| X = s * 2^63 + Q * 2^52 + X := by
  rw [or2 s Q hQ, show s * 2^63 + Q * 2^52 = 2^52 * (2048 * s + Q) by omega,
    ← Nat.two_pow_add_eq_or_of_lt hX]

private theorem pow_split (k : Nat) (hk : k ≤ 52) : 2 ^ k * 2 ^ (52 - k) = 2 ^ 52 := by
  rw [← Nat.pow_add]; congr 1; omega

private theorem sub_frac_lt (m k : Nat) (hk : k ≤ 52) (h2 : m < 2 ^ (k + 1)) (h1 : 2 ^ k ≤ m) :
    (m - 2 ^ k) * 2 ^ (52 - k) < 2 ^ 52 := by
  have : m - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at h2; omega
  rw [← pow_split k hk]
  exact Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)

private theorem p2329 : (2:Nat) ^ 23 * 2 ^ 29 = 2 ^ 52 := by rw [← Nat.pow_add]

/-- Lean: the sign-stripped binary64 pattern of the widening of a non-NaN binary32 with exponent
field `e` and fraction `m`, in units of `2^29`. -/
private def magW (e m : Nat) : Nat :=
  if e = 255 then 2047 * 2 ^ 23
  else if e = 0 then
    if m = 0 then 0
    else (bitLength m - 1 + 874) * 2 ^ 23 +
      (m - 2 ^ (bitLength m - 1)) * 2 ^ (23 - (bitLength m - 1))
  else (e + 896) * 2 ^ 23 + m

private theorem bl_bounds (m : Nat) (hm : 0 < m) (hm' : m < 2 ^ 23) :
    bitLength m - 1 ≤ 22 ∧ 2 ^ (bitLength m - 1) ≤ m ∧ m < 2 ^ (bitLength m - 1 + 1) := by
  obtain ⟨h1, h2, h3⟩ := bitLength_spec m (by omega) hm
  have e : bitLength m - 1 + 1 = bitLength m := by omega
  refine ⟨?_, h2, e ▸ h3⟩
  have : 2 ^ (bitLength m - 1) < 2 ^ 23 := by omega
  exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide)).mp this)

private theorem sub_frac_lt23 (m k : Nat) (hk : k ≤ 23) (h2 : m < 2 ^ (k + 1)) (h1 : 2 ^ k ≤ m) :
    (m - 2 ^ k) * 2 ^ (23 - k) < 2 ^ 23 := by
  have : m - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at h2; omega
  have e : 2 ^ k * 2 ^ (23 - k) = 2 ^ 23 := by rw [← Nat.pow_add]; congr 1; omega
  rw [← e]
  exact Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)

private theorem ofSingleBits_eq (b : Nat) (hb : b < 2 ^ 32)
    (hnn : ¬ ((b / 2 ^ 23) % 256 = 255 ∧ b % 2 ^ 23 ≠ 0)) :
    ofSingleBitsNonNaN b = (b / 2 ^ 31) * 2 ^ 63 + magW ((b / 2 ^ 23) % 256) (b % 2 ^ 23) * 2 ^ 29 := by
  have a1 : ∀ x : Nat, x &&& 0xFF = x % 256 := fun x => Nat.and_two_pow_sub_one_eq_mod x 8
  have a2 : ∀ x : Nat, x &&& 0x7FFFFF = x % 2 ^ 23 := fun x => Nat.and_two_pow_sub_one_eq_mod x 23
  unfold ofSingleBitsNonNaN magW
  simp only [Nat.shiftRight_eq_div_pow, a1, a2]
  generalize hs : b / 2 ^ 31 = s
  generalize he : b / 2 ^ 23 % 256 = e
  generalize hm : b % 2 ^ 23 = m
  have hs1 : s ≤ 1 := by omega
  have he1 : e < 256 := by omega
  have hm1 : m < 2 ^ 23 := by omega
  rw [hm, he] at hnn
  by_cases hE : e = 255
  · subst hE
    have : m = 0 := by omega
    rw [if_pos (show (255 == 255) = true from rfl), if_pos (show (255 : Nat) = 255 from rfl),
      or2 s 2047 (by decide), Nat.mul_assoc, p2329]
  · have hE' : ¬ (e == 255) = true := by simpa using hE
    rw [if_neg hE', if_neg hE]
    by_cases hZ : e = 0
    · subst hZ
      rw [if_pos (show (0 == 0) = true from rfl), if_pos (show (0 : Nat) = 0 from rfl)]
      by_cases hM : m = 0
      · subst hM
        rw [if_pos (show (0 == 0) = true from rfl), if_pos (show (0 : Nat) = 0 from rfl),
          Nat.shiftLeft_eq, Nat.zero_mul, Nat.add_zero]
      · have hM' : ¬ (m == 0) = true := by simpa using hM
        rw [if_neg hM', if_neg hM]
        obtain ⟨k1, k2, k3⟩ := bl_bounds m (by omega) hm1
        generalize hk : bitLength m - 1 = k at *
        have e52 : (2:Nat) ^ (23 - k) * 2 ^ 29 = 2 ^ (52 - k) := by
          rw [← Nat.pow_add]; congr 1; omega
        have ex : ((k + 874) * 2 ^ 23 + (m - 2 ^ k) * 2 ^ (23 - k)) * 2 ^ 29 =
            (k + 874) * 2 ^ 52 + (m - 2 ^ k) * 2 ^ (52 - k) := by
          rw [Nat.add_mul, Nat.mul_assoc, p2329, Nat.mul_assoc, e52]
        rw [Nat.one_shiftLeft, Nat.shiftLeft_eq _ (52 - k),
          or3 s _ _ (by omega) (sub_frac_lt m k (by omega) k3 k2), ex, Nat.add_assoc]
    · have hZ' : ¬ (e == 0) = true := by simpa using hZ
      have hX : m * 2 ^ 29 < 2 ^ 52 := by
        have := Nat.mul_lt_mul_of_pos_right hm1 (Nat.two_pow_pos 29); rw [p2329] at this; exact this
      have ex : ((e + 896) * 2 ^ 23 + m) * 2 ^ 29 = (e + 896) * 2 ^ 52 + m * 2 ^ 29 := by
        rw [Nat.add_mul, Nat.mul_assoc, p2329]
      rw [if_neg hZ', if_neg hZ, Nat.shiftLeft_eq m 29, or3 s _ _ (by omega) hX, ex, Nat.add_assoc]

-- Lean: lexicographic order of `e * B + m` (`m < B`).
private theorem lex_lt (e m e' m' B : Nat) (h2' : m' < B) (hlt : e * B + m < e' * B + m') :
    e < e' ∨ (e = e' ∧ m < m') := by
  rcases Nat.lt_trichotomy e e' with h | h | h
  · exact Or.inl h
  · subst h; right; exact ⟨rfl, by omega⟩
  · have : (e' + 1) * B ≤ e * B := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at this
    omega

-- Lean: the converse of `lex_lt`.
private theorem lex_mono (F G F' G' B : Nat) (hG : G < B) (h : F < F' ∨ (F = F' ∧ G < G')) :
    F * B + G < F' * B + G' := by
  rcases h with h | ⟨rfl, h⟩
  · have h1 : (F + 1) * B ≤ F' * B := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at h1
    omega
  · omega

/-- Lean: exponent field and fraction (in units of `2^29`) of the widening, see `magW_eq`. -/
private def expW (e m : Nat) : Nat :=
  if e = 255 then 2047 else if e = 0 then (if m = 0 then 0 else bitLength m - 1 + 874) else e + 896

private def fracW (e m : Nat) : Nat :=
  if e = 255 then 0 else if e = 0 then
    (if m = 0 then 0 else (m - 2 ^ (bitLength m - 1)) * 2 ^ (23 - (bitLength m - 1)))
  else m

private theorem magW_eq (e m : Nat) : magW e m = expW e m * 2 ^ 23 + fracW e m := by
  unfold magW expW fracW
  by_cases hE : e = 255
  · rw [if_pos hE, if_pos hE, if_pos hE, Nat.add_zero]
  · rw [if_neg hE, if_neg hE, if_neg hE]
    by_cases hZ : e = 0
    · rw [if_pos hZ, if_pos hZ, if_pos hZ]
      by_cases hM : m = 0
      · rw [if_pos hM, if_pos hM, if_pos hM, Nat.zero_mul]
      · rw [if_neg hM, if_neg hM, if_neg hM]
    · rw [if_neg hZ, if_neg hZ, if_neg hZ]

/-- Lean: valid binary32 fields of a non-NaN: `e < 256`, `m < 2^23`, `m = 0` when `e = 255`. -/
private def validW (e m : Nat) : Prop := e < 256 ∧ m < 2 ^ 23 ∧ (e = 255 → m = 0)

private theorem fracW_lt (e m : Nat) (h : validW e m) : fracW e m < 2 ^ 23 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold fracW
  by_cases hE : e = 255
  · rw [if_pos hE]; exact Nat.two_pow_pos _
  · rw [if_neg hE]
    by_cases hZ : e = 0
    · rw [if_pos hZ]
      by_cases hM : m = 0
      · rw [if_pos hM]; exact Nat.two_pow_pos _
      · rw [if_neg hM]
        obtain ⟨k1, k2, k3⟩ := bl_bounds m (by omega) h2
        exact sub_frac_lt23 m _ (by omega) k3 k2
    · rw [if_neg hZ]; exact h2

private theorem expW_lex (e m e' m' : Nat) (h : validW e m) (h' : validW e' m')
    (hlt : e < e' ∨ (e = e' ∧ m < m')) :
    expW e m < expW e' m' ∨ (expW e m = expW e' m' ∧ fracW e m < fracW e' m') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  unfold expW fracW
  rcases hlt with hl | ⟨rfl, hl⟩
  · have hE : e ≠ 255 := by omega
    rw [if_neg hE, if_neg hE]
    by_cases hE' : e' = 255
    · rw [if_pos hE', if_pos hE']
      left
      by_cases hZ : e = 0
      · rw [if_pos hZ]
        by_cases hM : m = 0
        · rw [if_pos hM]; omega
        · rw [if_neg hM]; have := (bl_bounds m (by omega) h2).1; omega
      · rw [if_neg hZ]; omega
    · have hZ' : e' ≠ 0 := by omega
      rw [if_neg hE', if_neg hE', if_neg hZ', if_neg hZ']
      left
      by_cases hZ : e = 0
      · rw [if_pos hZ]
        by_cases hM : m = 0
        · rw [if_pos hM]; omega
        · rw [if_neg hM]; have := (bl_bounds m (by omega) h2).1; omega
      · rw [if_neg hZ]; omega
  · have hE : e ≠ 255 := fun hE => by have := h3' hE; omega
    rw [if_neg hE, if_neg hE, if_neg hE, if_neg hE]
    by_cases hZ : e = 0
    · rw [if_pos hZ, if_pos hZ, if_pos hZ, if_pos hZ]
      have hM' : m' ≠ 0 := by omega
      rw [if_neg hM', if_neg hM']
      by_cases hM : m = 0
      · rw [if_pos hM, if_pos hM]; left; omega
      · rw [if_neg hM, if_neg hM]
        obtain ⟨k1, k2, k3⟩ := bl_bounds m (by omega) h2
        obtain ⟨k1', k2', k3'⟩ := bl_bounds m' (by omega) h2'
        generalize bitLength m - 1 = k at *
        generalize bitLength m' - 1 = k' at *
        rcases Nat.lt_trichotomy k k' with hk | hk | hk
        · left; omega
        · subst hk; right
          exact ⟨rfl, Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)⟩
        · have : 2 ^ (k' + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          omega
    · rw [if_neg hZ, if_neg hZ, if_neg hZ, if_neg hZ]; right; exact ⟨rfl, hl⟩

private theorem magW_mono (e m e' m' : Nat) (h : validW e m) (h' : validW e' m')
    (hlt : e * 2 ^ 23 + m < e' * 2 ^ 23 + m') : magW e m < magW e' m' := by
  rw [magW_eq, magW_eq]
  exact lex_mono _ _ _ _ _ (fracW_lt e m h)
    (expW_lex e m e' m' h h' (lex_lt e m e' m' _ h'.2.1 hlt))

private theorem magW_zero (e m : Nat) (h : validW e m) : magW e m = 0 ↔ e = 0 ∧ m = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [magW_eq]
  constructor
  · intro hz
    have hx : expW e m = 0 := by
      rcases Nat.eq_zero_or_pos (expW e m) with h0 | h0
      · exact h0
      · have : 2 ^ 23 ≤ expW e m * 2 ^ 23 := Nat.le_mul_of_pos_left _ h0
        omega
    unfold expW at hx
    by_cases hE : e = 255
    · rw [if_pos hE] at hx; omega
    · rw [if_neg hE] at hx
      by_cases hZ : e = 0
      · rw [if_pos hZ] at hx
        by_cases hM : m = 0
        · exact ⟨hZ, hM⟩
        · rw [if_neg hM] at hx; omega
      · rw [if_neg hZ] at hx; omega
  · rintro ⟨rfl, rfl⟩; unfold expW fracW; rw [if_neg (by decide), if_pos rfl, if_pos rfl,
      if_neg (by decide), if_pos rfl, if_pos rfl]

private theorem expW_lt (e m : Nat) (h : validW e m) : expW e m < 2048 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold expW
  by_cases hE : e = 255
  · rw [if_pos hE]; decide
  · rw [if_neg hE]
    by_cases hZ : e = 0
    · rw [if_pos hZ]
      by_cases hM : m = 0
      · rw [if_pos hM]; decide
      · rw [if_neg hM]; have := (bl_bounds m (by omega) h2).1; omega
    · rw [if_neg hZ]; omega

private theorem expW_inf (e m : Nat) (h : validW e m) (hx : expW e m = 2047) : fracW e m = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold expW at hx; unfold fracW
  by_cases hE : e = 255
  · rw [if_pos hE]
  · rw [if_neg hE] at hx ⊢
    by_cases hZ : e = 0
    · rw [if_pos hZ] at hx
      by_cases hM : m = 0
      · rw [if_pos hM] at hx; omega
      · rw [if_neg hM] at hx; have := (bl_bounds m (by omega) h2).1; omega
    · rw [if_neg hZ] at hx; omega

private theorem compareBits_congr (xs ys : Bool) (x y X Y : Nat) (h0x : X = 0 ↔ x = 0)
    (h0y : Y = 0 ↔ y = 0) (hxy : x < y → X < Y) (hyx : y < x → Y < X) (hfun : x = y → X = Y) :
    Float.compareBits false false xs ys X Y = Float.compareBits false false xs ys x y := by
  have hlt : X < Y ↔ x < y := by
    refine ⟨fun h => ?_, hxy⟩
    rcases Nat.lt_trichotomy x y with h' | h' | h'
    · exact h'
    · have := hfun h'; omega
    · have := hyx h'; omega
  have heq : X = Y ↔ x = y := by
    refine ⟨fun h => ?_, hfun⟩
    rcases Nat.lt_trichotomy x y with h' | h' | h'
    · have := hxy h'; omega
    · exact h'
    · have := hyx h'; omega
  unfold Float.compareBits
  simp only [Bool.false_eq_true, or_self, if_false, h0x, h0y, hlt, heq]

private theorem fields32 (f : float32) :
    is_nan f = ((f.bits.toNat / 2 ^ 23 % 256 == 255) && (f.bits.toNat % 2 ^ 23 != 0)) ∧
    f.bits.toNat &&& 0x7FFFFFFF = f.bits.toNat / 2 ^ 23 % 256 * 2 ^ 23 + f.bits.toNat % 2 ^ 23 ∧
    f.bits.toNat >>> 31 = f.bits.toNat / 2 ^ 31 := by
  have a1 : ∀ x : Nat, x &&& 0xFF = x % 256 := fun x => Nat.and_two_pow_sub_one_eq_mod x 8
  have a2 : ∀ x : Nat, x &&& 0x7FFFFF = x % 2 ^ 23 := fun x => Nat.and_two_pow_sub_one_eq_mod x 23
  have a3 : ∀ x : Nat, x &&& 0x7FFFFFFF = x % (2 ^ 23 * 2 ^ 8) :=
    fun x => Nat.and_two_pow_sub_one_eq_mod x 31
  refine ⟨?_, ?_, Nat.shiftRight_eq_div_pow _ _⟩
  · unfold is_nan; simp only [Nat.shiftRight_eq_div_pow, a1, a2]
  · rw [a3, Nat.mod_mul, Nat.add_comm, Nat.mul_comm]

private theorem valid_of_not_nan (f : float32) (hn : is_nan f = false) :
    validW (f.bits.toNat / 2 ^ 23 % 256) (f.bits.toNat % 2 ^ 23) := by
  rw [(fields32 f).1] at hn
  refine ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (Nat.two_pow_pos _), fun h => ?_⟩
  simp only [h, beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq] at hn
  exact hn

private theorem magW_bound (e m : Nat) (h : validW e m) : magW e m * 2 ^ 29 < 2 ^ 63 := by
  rw [magW_eq]
  have h1 : expW e m * 2 ^ 23 + fracW e m < 2048 * 2 ^ 23 + 0 :=
    lex_mono _ _ _ _ _ (fracW_lt e m h) (Or.inl (expW_lt e m h))
  have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos 29)
  have h3 : (2048 * 2 ^ 23 + 0) * 2 ^ 29 = 2 ^ 63 := by decide +kernel
  omega

private theorem of_single_nonnan (f : float32) (hn : is_nan f = false) :
    (Float.of_single f).bits.toNat = 2 ^ 63 * (f.bits.toNat / 2 ^ 31) +
      magW (f.bits.toNat / 2 ^ 23 % 256) (f.bits.toNat % 2 ^ 23) * 2 ^ 29 := by
  have hv := valid_of_not_nan f hn
  have hb := f.bits.isLt
  have hnn : ¬ (f.bits.toNat / 2 ^ 23 % 256 = 255 ∧ f.bits.toNat % 2 ^ 23 ≠ 0) :=
    fun ⟨h1, h2⟩ => h2 (hv.2.2 h1)
  unfold Float.of_single
  rw [if_neg (by rw [hn]; decide), ofSingleBits_eq _ hb hnn, Nat.mul_comm (2 ^ 63)]
  simp only [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hW := magW_bound _ _ hv
  have hs : f.bits.toNat / 2 ^ 31 ≤ 1 := by omega
  have hA := Nat.mul_le_mul_right (2 ^ 63) hs
  rw [Nat.one_mul] at hA
  have h64 : (2:Nat) ^ 64 = 2 ^ 63 + 2 ^ 63 := by decide +kernel
  rw [h64]
  exact Nat.add_lt_add_of_le_of_lt hA hW

private theorem of_single_fields (f : float32) (hn : is_nan f = false) :
    Float.is_nan (Float.of_single f) = false ∧
    (Float.of_single f).bits.toNat >>> 63 = f.bits.toNat / 2 ^ 31 ∧
    (Float.of_single f).bits.toNat &&& 0x7FFFFFFFFFFFFFFF =
      magW (f.bits.toNat / 2 ^ 23 % 256) (f.bits.toNat % 2 ^ 23) * 2 ^ 29 := by
  have hv := valid_of_not_nan f hn
  have hb := f.bits.isLt
  have hr := of_single_nonnan f hn
  have hW := magW_bound _ _ hv
  generalize f.bits.toNat / 2 ^ 23 % 256 = e at *
  generalize f.bits.toNat % 2 ^ 23 = m at *
  have hs : f.bits.toNat / 2 ^ 31 ≤ 1 := by omega
  generalize f.bits.toNat / 2 ^ 31 = s at *
  have a63 : ∀ x : Nat, x &&& 0x7FFFFFFFFFFFFFFF = x % 2 ^ 63 :=
    fun x => Nat.and_two_pow_sub_one_eq_mod x 63
  have a52 : ∀ x : Nat, x &&& 0xFFFFFFFFFFFFF = x % 2 ^ 52 :=
    fun x => Nat.and_two_pow_sub_one_eq_mod x 52
  have a11 : ∀ x : Nat, x &&& 0x7FF = x % 2 ^ 11 := fun x => Nat.and_two_pow_sub_one_eq_mod x 11
  refine ⟨?_, ?_, ?_⟩
  · -- the exponent field is all ones only for the infinity, whose fraction is zero
    have hE := expW_lt e m hv
    have hF := fracW_lt e m hv
    have hF29 : fracW e m * 2 ^ 29 < 2 ^ 52 := by
      have := Nat.mul_lt_mul_of_pos_right hF (Nat.two_pow_pos 29); rwa [p2329] at this
    have hr' : (Float.of_single f).bits.toNat =
        2 ^ 52 * (2 ^ 11 * s + expW e m) + fracW e m * 2 ^ 29 := by
      rw [hr, magW_eq, Nat.add_mul, Nat.mul_assoc, p2329, Nat.mul_add,
        show (2:Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 by rw [← Nat.pow_add], Nat.mul_assoc,
        Nat.mul_comm (expW e m), Nat.add_assoc]
    unfold Float.is_nan
    simp only [hr', Nat.shiftRight_eq_div_pow, a11, a52]
    rw [Nat.mul_add_div (Nat.two_pow_pos 52), Nat.div_eq_of_lt hF29, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hE, Nat.mul_add_mod, Nat.mod_eq_of_lt hF29]
    by_cases h2047 : expW e m = 2047
    · rw [expW_inf e m hv h2047]; simp
    · have : (expW e m == 0x7FF) = false := by simpa using h2047
      rw [this, Bool.false_and]
  · rw [hr, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (Nat.two_pow_pos 63), Nat.div_eq_of_lt hW,
      Nat.add_zero]
  · rw [hr, a63, Nat.mul_add_mod, Nat.mod_eq_of_lt hW]

private theorem of_single_nan_is_nan (f : float32) (h : is_nan f = true) :
    Float.is_nan (Float.of_single f) = true := by
  unfold Float.of_single
  simp only [h, if_true, Archi.float_conversion_default_nan, Archi.float_of_single_preserves_sNaN,
    Bool.false_eq_true, if_false]
  have hs : f.bits.toNat >>> 31 ≤ 1 := by
    have := f.bits.isLt; rw [Nat.shiftRight_eq_div_pow]; omega
  generalize f.bits.toNat >>> 31 = s at *
  generalize hq : quiet_nan_64_payload _ = p
  have hp : nan_pl 53 p = true := hq ▸ quiet_nan_64_proof _
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
  · rw [show (0 : Nat) <<< 63 = (if false then 1 <<< 63 else 0) from rfl]
    exact Float.is_nan_B754_nan false p hp
  · rw [show (1 : Nat) <<< 63 = (if true then 1 <<< 63 else 0) from rfl]
    exact Float.is_nan_B754_nan true p hp

private theorem zero_iff (e m : Nat) (v : validW e m) : magW e m * 2 ^ 29 = 0 ↔ e * 2 ^ 23 + m = 0 := by
  rw [Nat.mul_eq_zero, magW_zero e m v]
  constructor
  · rintro (⟨rfl, rfl⟩ | h)
    · rfl
    · exact absurd h (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
  · intro h; left
    obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp h
    rcases Nat.mul_eq_zero.mp h1 with h' | h'
    · exact ⟨h', h2⟩
    · exact absurd h' (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))

private theorem eq_of_lex (e m e' m' B : Nat) (h2 : m < B) (h2' : m' < B) (h : e * B + m = e' * B + m') :
    e = e' ∧ m = m' := by
  rcases Nat.lt_trichotomy e e' with h' | h' | h'
  · have : (e + 1) * B ≤ e' * B := Nat.mul_le_mul_right _ h'
    rw [Nat.succ_mul] at this; omega
  · subst h'; exact ⟨rfl, by omega⟩
  · have : (e' + 1) * B ≤ e * B := Nat.mul_le_mul_right _ h'
    rw [Nat.succ_mul] at this; omega

private theorem compare_double (f1 f2 : float32) :
    compare f1 f2 = Float.compare (to_double f1) (to_double f2) := by
  unfold to_double
  by_cases hn : is_nan f1 = true ∨ is_nan f2 = true
  · have hn' : Float.is_nan (Float.of_single f1) = true ∨ Float.is_nan (Float.of_single f2) = true :=
      hn.imp (of_single_nan_is_nan f1) (of_single_nan_is_nan f2)
    unfold compare Float.compare Float.compareBits
    simp only [hn, hn', if_true]
  · have h1 : is_nan f1 = false := by simpa using (not_or.mp hn).1
    have h2 : is_nan f2 = false := by simpa using (not_or.mp hn).2
    obtain ⟨n1, b1, c1⟩ := of_single_fields f1 h1
    obtain ⟨n2, b2, c2⟩ := of_single_fields f2 h2
    obtain ⟨_, d1, e1⟩ := fields32 f1
    obtain ⟨_, d2, e2⟩ := fields32 f2
    have v1 := valid_of_not_nan f1 h1
    have v2 := valid_of_not_nan f2 h2
    unfold compare Float.compare
    simp only [h1, h2, n1, n2, b1, b2, c1, c2, d1, d2, e1, e2]
    symm
    apply compareBits_congr
    · exact zero_iff _ _ v1
    · exact zero_iff _ _ v2
    · intro h; exact Nat.mul_lt_mul_of_pos_right (magW_mono _ _ _ _ v1 v2 h) (Nat.two_pow_pos _)
    · intro h; exact Nat.mul_lt_mul_of_pos_right (magW_mono _ _ _ _ v2 v1 h) (Nat.two_pow_pos _)
    · intro h
      obtain ⟨he, hm⟩ := eq_of_lex _ _ _ _ _ v1.2.1 v2.2.1 h
      rw [he, hm]

end cmp_double

theorem cmp_double (f1 f2 : float32) (c : comparison) :
    cmp c f1 f2 = Float.cmp c (to_double f1) (to_double f2) := by
  unfold cmp Float.cmp
  rw [compare_double]

/-! Properties of conversions to/from in-memory representation.
  The conversions are bijective (one-to-one). -/

theorem of_to_bits (f : float32) : of_bits (to_bits f) = f := rfl

theorem to_of_bits (b : int) : to_bits (of_bits b) = b := rfl

/-! Conversions from 32-bit integers to single-precision floats can
  be decomposed into a conversion to a double-precision float,
  followed by a `Float32.of_double` conversion.  No double rounding occurs. -/

/- Rocq: Theorem of_int_double (not ported, needs Flocq's `BofZ_exact`, `Bconv_BofZ`; see EXCEPTIONS.md):
  forall n, of_int n = of_double (Float.of_int n). -/

theorem of_intu_double (n : int) : of_intu n = of_double (Float.of_intu n) := rfl

/-! Conversion of single-precision floats to integers can be decomposed
  into a `Float32.to_double` extension, followed by a double-precision-to-int
  conversion. -/

theorem to_int_double (f : float32) (n : int) :
    to_int f = some n → Float.to_int (to_double f) = some n := id

theorem to_intu_double (f : float32) (n : int) :
    to_intu f = some n → Float.to_intu (to_double f) = some n := id

theorem to_long_double (f : float32) (n : int64) :
    to_long f = some n → Float.to_long (to_double f) = some n := id

theorem to_longu_double (f : float32) (n : int64) :
    to_longu f = some n → Float.to_longu (to_double f) = some n := id

/-! Conversions from 64-bit integers to single-precision floats can be expressed
  as conversion to a double-precision float followed by a `Float32.of_double` conversion.
  To avoid double rounding when the integer is large (above `2^53`), a round
  to odd must be performed on the integer before conversion to double-precision float. -/

-- Lean: Rocq's `2^p` (`Z.pow`, `p ≥ 0` here) is `two_p p` (Coqlib), as in `IEEE754_extra.int_round_odd`.
open Coqlib in
theorem int_round_odd_plus :
    ∀ (p n : Int), 0 ≤ p →
    IEEE754_extra.int_round_odd n p = Z.land (Z.lor n (Z.land n (two_p p - 1) + (two_p p - 1))) (-(two_p p)) := by
  intro p n hp
  obtain ⟨k, rfl⟩ : ∃ k : Nat, p = (k : Int) := ⟨p.toNat, (Int.toNat_of_nonneg hp).symm⟩
  have hP : two_p (k : Int) = (2 : Int) ^ k := by
    unfold two_p; rw [if_neg (by omega), Int.toNat_natCast]
  have POS : 0 < two_p (k : Int) := hP ▸ Z.two_pow_pos' k
  have hdiv : zdiv n (two_p k) = n / two_p k := by
    simp only [zdiv]; rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  have hmod : zmod n (two_p k) = n % two_p k := by
    simp only [zmod]; rw [Int.fmod_eq_emod_of_nonneg _ (by omega)]
  -- A: Z.land n (2^p - 1) = n mod 2^p
  have A : Z.land n (two_p k - 1) = n % two_p k := by
    apply Z.bits_inj'; intro i hi
    rw [Z.land_spec, Zbits.Ztestbit_two_p_m1 _ _ (by omega) hi, ← hmod, Zbits.Ztestbit_mod_two_p _ _ _ (by omega) hi]
    split <;> simp
  rw [A]
  have B : 0 ≤ n % two_p k ∧ n % two_p k < two_p k :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ POS⟩
  generalize hm : n % two_p k + (two_p k - 1) = m
  -- D: bit p of m
  have D : Z.testbit m k = !(n % two_p k == 0) := by
    rw [Z.testbit_spec _ _ (by omega), Int.toNat_natCast, ← hP]
    by_cases h0 : n % two_p k = 0
    · have : m / two_p k = 0 := by
        rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      rw [this, h0]; rfl
    · have : m / two_p k = 1 := by
        have := (Int.ediv_emod_unique (a := m) (b := two_p k) (r := n % two_p k - 1) (q := 1) POS).mpr
          ⟨by omega, by omega, by omega⟩
        exact this.1
      rw [this]; simp [h0, Z.odd]
  -- E: higher bits of m
  have E : ∀ i, (k : Int) < i → Z.testbit m i = false := by
    intro i hi
    apply Zbits.Ztestbit_above (k + 1) m i _ (by omega)
    rw [two_power_nat, Int.pow_succ, ← hP]; omega
  -- F: bits of -(2^p)
  have F : ∀ i, 0 ≤ i → Z.testbit (-(two_p k)) i = if i < k then false else true :=
    fun i hi => Zbits.Ztestbit_neg_two_p _ _ (by omega) hi
  apply Z.bits_inj'; intro i hi
  rw [Z.land_spec, Z.lor_spec, F i hi]
  unfold IEEE754_extra.int_round_odd
  rw [hP, Z.testbit_mul_two_pow _ _ _ hi, ← hP, hdiv, hmod]
  by_cases hik : i < k
  · simp [hik]
  · simp only [hik, if_false, Bool.and_true]
    have hq : ∀ j, 0 ≤ j → Z.testbit (n / two_p k) j = Z.testbit n (j + k) := by
      intro j hj; rw [hP, Z.testbit_ediv_two_pow _ _ _ hj]
    by_cases hieq : i = k
    · subst hieq
      rw [D, Int.sub_self]
      by_cases h0 : n % two_p k = 0
      · simp only [h0, beq_self_eq_true, Bool.true_or, if_true, Bool.not_true, Bool.or_false]
        rw [hq 0 (by omega), Int.zero_add]
      · have h0' : (n % two_p k == 0) = false := by simpa using h0
        rw [h0']
        simp only [Bool.false_or, Bool.not_false, Bool.or_true]
        split
        · rename_i hodd; rw [Z.testbit_zero]; exact hodd
        · rename_i hodd
          rw [Z.testbit_zero]; simp [Z.odd] at hodd ⊢; omega
    · have hgt : (k : Int) < i := by omega
      rw [E i hgt, Bool.or_false]
      have hj : 0 ≤ i - k := by omega
      split
      · rw [hq _ hj, Int.sub_add_cancel]
      · rename_i hc
        simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hc
        obtain ⟨j, hj'⟩ : ∃ j : Int, i - k = j + 1 ∧ 0 ≤ j := ⟨i - k - 1, by omega, by omega⟩
        rw [show Z.testbit n i = Z.testbit (n / two_p k) (i - k) by rw [hq _ hj, Int.sub_add_cancel],
          hj'.1, Z.testbit_succ _ _ hj'.2, Z.testbit_succ _ _ hj'.2]
        congr 1
        simp only [Z.div2]
        rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide), Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
        simp [Z.odd] at hc
        omega

/- Rocq: Lemma of_long_round_odd; Theorem of_longu_double_1 / of_longu_double_2 /
of_long_double_1 / of_long_double_2.
Not ported: these round-to-odd theorems are about Flocq's real-number rounding
(`BofZ_round_odd`, `Bconv_BofZ`); see EXCEPTIONS.md. -/

end CompCert.Float32

-- Rocq: Global Opaque
--   Float.zero Float.eq_dec Float.neg Float.abs Float.of_single Float.to_single
--   Float.of_int Float.of_intu Float.of_long Float.of_longu
--   Float.to_int Float.to_intu Float.to_long Float.to_longu
--   Float.add Float.sub Float.mul Float.div Float.cmp Float.ordered
--   Float.to_bits Float.of_bits Float.from_words.
-- Rocq: Global Opaque
--   Float32.zero Float32.eq_dec Float32.neg Float32.abs
--   Float32.of_int Float32.of_intu Float32.of_long Float32.of_longu
--   Float32.to_int Float32.to_intu Float32.to_long Float32.to_longu
--   Float32.add Float32.sub Float32.mul Float32.div Float32.cmp Float32.ordered
--   Float32.to_bits Float32.of_bits.

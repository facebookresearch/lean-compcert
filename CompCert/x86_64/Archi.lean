/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-                Xavier Leroy, INRIA Paris                            -/
/-                Jacques-Henri Jourdan, INRIA Paris                   -/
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


-- Lean port of CompCert 3.17 x86_64/Archi.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Archi

/-! Architecture-dependent parameters for x86 in 64-bit mode -/

-- Rocq: From Coq Require Import List ZArith.

-- Rocq: From Flocq Require Import Binary Bits.

def ptr64 : Bool := true

def big_endian : Bool := false

def align_int64 : Int := 8
def align_float64 : Int := 8

def splitlong : Bool := !ptr64

-- Lean: the value of `splitlong` on x86-64 (the port's former definition, used by its proofs).
theorem splitlong_eq : splitlong = false := rfl

theorem splitlong_ptr32 : splitlong = true → ptr64 = false := by
  unfold splitlong; cases ptr64 <;> simp

-- Lean: Rocq's `positive` NaN payloads are `Nat`s here (`positive = Nat`, ADAPTATIONS.md);
-- `iter_nat 51 _ xO xH` is `2^51`, written `1 <<< 51`.
def default_nan_64 : Bool × Nat := (true, 1 <<< 51)
def default_nan_32 : Bool × Nat := (true, 1 <<< 22)

/- Always choose the first NaN argument, if any -/

def choose_nan_64 (l : List (Bool × Nat)) : Bool × Nat :=
  match l with | [] => default_nan_64 | n :: _ => n

def choose_nan_32 (l : List (Bool × Nat)) : Bool × Nat :=
  match l with | [] => default_nan_32 | n :: _ => n

theorem choose_nan_64_idem : ∀ n,
    choose_nan_64 (n :: n :: []) = choose_nan_64 (n :: []) := fun _ => rfl

theorem choose_nan_32_idem : ∀ n,
    choose_nan_32 (n :: n :: []) = choose_nan_32 (n :: []) := fun _ => rfl

def fma_order {A : Type} (x y z : A) : A × A × A := (x, y, z)

def fma_invalid_mul_is_nan : Bool := false

def float_of_single_preserves_sNaN : Bool := false

def float_conversion_default_nan : Bool := false

/-- Which ABI to use. -/
-- Lean: Rocq's `Parameter win64: bool` is realised at extraction time by the configuration; the
-- port is configured for the System V (Linux/ELF) ABI, so `win64 = false`.
def win64 : Bool := false

-- Rocq: Global Opaque ptr64 big_endian splitlong default_nan_64 choose_nan_64 default_nan_32 choose_nan_32 fma_order fma_invalid_mul_is_nan float_of_single_preserves_sNaN float_conversion_default_nan.

end CompCert.Archi


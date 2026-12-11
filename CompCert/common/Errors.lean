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
import CompCert.lean.support.MirrorAlias

-- Lean port of CompCert 3.17 common/Errors.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Errors

/-! Error reporting and the error monad. -/

-- Rocq: From Coq Require Import String.

-- Rocq: Require Import Coqlib.
open CompCert.Coqlib

-- Rocq: Close Scope string_scope.

-- Rocq: Set Implicit Arguments.

/-! # Representation of error messages. -/

/-- Compile-time errors produce an error message, represented in Coq
  as a list of either substrings or positive numbers encoding
  a source-level identifier (see module AST). -/
inductive errcode : Type where
  | MSG : String → errcode
  | CTX : positive → errcode    /- a top-level identifier -/
  | POS : positive → errcode    /- a positive integer, e.g. a PC -/
  deriving Repr, Inhabited, DecidableEq
export errcode (MSG CTX POS)

abbrev errmsg : Type := List errcode

def msg (s : String) : errmsg := MSG s :: []

/-! # The error monad -/

/-- Compilation functions that can fail have return type `res A`.
  The return value is either `OK res` to indicate success,
  or `Error msg` to indicate failure. -/
inductive res (A : Type) : Type where
  | OK : A → res A
  | Error : errmsg → res A
  deriving Repr, Inhabited
export res (OK Error)

-- Rocq: Arguments Error [A].

/-- To automate the propagation of errors, we use a monadic style
  with the following `bind` operation. -/
@[inline] def bind {A B : Type} (f : res A) (g : A → res B) : res B :=
  match f with
  | OK x => g x
  | Error msg => Error msg

@[inline] def bind2 {A B C : Type} (f : res (A × B)) (g : A → B → res C) : res C :=
  match f with
  | OK (x, y) => g x y
  | Error msg => Error msg

/-- Lean: `res.map` (the `Functor` operation of the `Monad` instance below) has no Rocq
counterpart; the executable code of the port uses it. -/
@[inline] def res.map {A B : Type} (f : A → B) : res A → res B
  | OK a => OK (f a)
  | Error m => Error m

/-- Lean: the result of a successful computation, `none` on error. -/
@[inline] private def res.toOption {A : Type} : res A → Option A
  | OK a => some a
  | Error _ => none

/-! The `do` notation, inspired by Haskell's, keeps the code readable. -/

-- Rocq: Declare Scope error_monad_scope.

/-! Lean: Rocq's notations `do X <- A ; B` and `do (X, Y) <- A ; B` are Lean's `do` notation
through the `Monad res` instance, whose `bind` is `Errors.bind`. -/
instance : Monad res where
  pure := OK
  bind := bind
  map := res.map

theorem bind_inversion :
    ∀ {A B : Type} (f : res A) (g : A → res B) (y : B),
    bind f g = OK y →
    ∃ x, f = OK x ∧ g x = OK y := by
  intro A B f g y h
  cases f with
  | OK a => exact ⟨a, rfl, h⟩
  | Error _ => cases h

theorem bind2_inversion :
    ∀ {A B C : Type} (f : res (A × B)) (g : A → B → res C) (z : C),
    bind2 f g = OK z →
    ∃ x, ∃ y, f = OK (x, y) ∧ g x y = OK z := by
  intro A B C f g z h
  cases f with
  | OK p => obtain ⟨a, b⟩ := p; exact ⟨a, b, rfl, h⟩
  | Error _ => cases h

/-! Assertions -/

def assertion_failed {A : Type} : res A := Error (msg "Assertion failed")

/-! Lean: Rocq's notation `assertion A ; B` is written `if A then B else assertion_failed`. The
port's executable code uses the function `assertion b m` below (Lean-only). -/

/-- Lean: CompCert's `assertion` idiom as a function, with an explicit message. -/
@[inline] def assertion (b : Bool) (msg : errmsg) : res Unit :=
  if b then OK () else Error msg

/-! This is the familiar monadic map iterator. -/

-- Rocq: Local Open Scope error_monad_scope.

section mmap
variable {A B : Type}
variable (f : A → res B)

def mmap (l : List A) : res (List B) :=
  match l with
  | [] => OK []
  | hd :: tl => bind (f hd) (fun hd' => bind (mmap tl) (fun tl' => OK (hd' :: tl')))

theorem mmap_inversion :
    ∀ (l : List A) (l' : List B),
    mmap f l = OK l' →
    list_forall2 (fun x y => f x = OK y) l l' := by
  intro l
  induction l with
  | nil => intro l' h; cases h; exact list_forall2_nil
  | cons hd tl ih =>
    intro l' h
    obtain ⟨hd', P, Q⟩ := bind_inversion _ _ _ h
    obtain ⟨tl', R, S⟩ := bind_inversion _ _ _ Q
    cases S
    exact list_forall2_cons _ _ _ _ P (ih _ R)

end mmap

/-! # Reasoning over monadic computations -/

/-! The `monadInv H` tactic below simplifies hypotheses of the form
```
        H: (do x <- a; b) = OK res
```
    By definition of the bind operation, both computations `a` and
    `b` must succeed for their composition to succeed.  The tactic
    therefore generates the following hypotheses:

         x: ...
        H1: a = OK x
        H2: b x = OK res
-/

-- Rocq: Ltac monadInv1 H := ... (inversion of `bind`, `bind2`, assertions and `mmap`)
-- Rocq: Ltac monadInv H := ... (`monadInv1`, after unfolding the head function)
-- Lean: the port's proofs use `bind_inversion`/`bind2_inversion` and `cases` directly.

end CompCert.Errors

/-! Lean: kept name alias (`Errors.bind` for the dot notation `r.bind`; ADAPTATIONS.md §2.5).
-/
namespace CompCert
mirror_alias Errors.res.bind => Errors.bind
end CompCert

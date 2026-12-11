/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-                 Xavier Leroy, INRIA Paris                           -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.lib.Coqlib
import CompCert.backend.CSEdomain
import CompCert.x86.Op

-- Lean port of CompCert 3.17 x86/CombineOp.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.CombineOp

/-! Recognition of combined operations, addressing modes and conditions
  during the `CSE` phase. -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import AST Integers.
-- Rocq: Require Import Op CSEdomain.
open CompCert.Coqlib CompCert.AST CompCert.Integers CompCert.Op CompCert.CSEdomain

abbrev valnum := positive


section COMBINE

variable (get : valnum → Option rhs)

def combine_compimm_ne_0 (x : valnum) : Option (condition × List valnum) :=
  match get x with
  | some (.Op (.Ocmp c) ys) => some (c, ys)
  | some (.Op (.Oandimm n) ys) => some (.Cmasknotzero n, ys)
  | some (.Op (.Oxorimm n) ys) => some (.Ccompimm .Cne n, ys)
  | _ => none

def combine_compimm_eq_0 (x : valnum) : Option (condition × List valnum) :=
  match get x with
  | some (.Op (.Ocmp c) ys) => some (negate_condition c, ys)
  | some (.Op (.Oandimm n) ys) => some (.Cmaskzero n, ys)
  | some (.Op (.Oxorimm n) ys) => some (.Ccompimm .Ceq n, ys)
  | _ => none

def combine_compimm_eq_1 (x : valnum) : Option (condition × List valnum) :=
  match get x with
  | some (.Op (.Ocmp c) ys) => some (c, ys)
  | _ => none

def combine_compimm_ne_1 (x : valnum) : Option (condition × List valnum) :=
  match get x with
  | some (.Op (.Ocmp c) ys) => some (negate_condition c, ys)
  | _ => none

-- Lean: `Int.eq_dec n Int.zero` is the boolean test `n == 0` of the previous port (same function).
def combine_cond (cond : condition) (args : List valnum) : Option (condition × List valnum) :=
  match cond, args with
  | .Ccompimm .Cne n, x :: [] =>
      if n == 0 then combine_compimm_ne_0 get x
      else if n == 1 then combine_compimm_ne_1 get x
      else none
  | .Ccompimm .Ceq n, x :: [] =>
      if n == 0 then combine_compimm_eq_0 get x
      else if n == 1 then combine_compimm_eq_1 get x
      else none
  | .Ccompuimm .Cne n, x :: [] =>
      if n == 0 then combine_compimm_ne_0 get x
      else if n == 1 then combine_compimm_ne_1 get x
      else none
  | .Ccompuimm .Ceq n, x :: [] =>
      if n == 0 then combine_compimm_eq_0 get x
      else if n == 1 then combine_compimm_eq_1 get x
      else none
  | _, _ => none

def combine_cond' (cond : condition) (args : List valnum) : Option Bool :=
  match cond, args with
  | .Ccomp c, x :: y :: [] | .Ccompu c, x :: y :: []
  | .Ccompl c, x :: y :: [] | .Ccomplu c, x :: y :: [] => combine_comparison c x y
  | _, _ => none

def combine_addr_32 (addr : addressing) (args : List valnum) : Option (addressing × List valnum) :=
  match addr, args with
  | .Aindexed n, x :: [] =>
      match get x with
      | some (.Op (.Olea a) ys) =>
          match offset_addressing a n with | some a' => some (a', ys) | none => none
      | _ => none
  | _, _ => none

def combine_addr_64 (addr : addressing) (args : List valnum) : Option (addressing × List valnum) :=
  match addr, args with
  | .Aindexed n, x :: [] =>
      match get x with
      | some (.Op (.Oleal a) ys) =>
          match offset_addressing a n with | some a' => some (a', ys) | none => none
      | _ => none
  | _, _ => none

def combine_addr (addr : addressing) (args : List valnum) : Option (addressing × List valnum) :=
  if Archi.ptr64 then combine_addr_64 get addr args else combine_addr_32 get addr args

def combine_op (op : operation) (args : List valnum) : Option (operation × List valnum) :=
  match op, args with
  | .Olea addr, _ =>
      match combine_addr_32 get addr args with
      | some (addr', args') => some (.Olea addr', args')
      | none => none
  | .Oleal addr, _ =>
      match combine_addr_64 get addr args with
      | some (addr', args') => some (.Oleal addr', args')
      | none => none
  | .Oandimm n, x :: [] =>
      match get x with
      | some (.Op (.Oandimm m) ys) => some (.Oandimm (Int.and m n), ys)
      | _ => none
  | .Oorimm n, x :: [] =>
      match get x with
      | some (.Op (.Oorimm m) ys) => some (.Oorimm (Int.or m n), ys)
      | _ => none
  | .Oxorimm n, x :: [] =>
      match get x with
      | some (.Op (.Oxorimm m) ys) => some (.Oxorimm (Int.xor m n), ys)
      | _ => none
  | .Oandlimm n, x :: [] =>
      match get x with
      | some (.Op (.Oandlimm m) ys) => some (.Oandlimm (Int64.and m n), ys)
      | _ => none
  | .Oorlimm n, x :: [] =>
      match get x with
      | some (.Op (.Oorlimm m) ys) => some (.Oorlimm (Int64.or m n), ys)
      | _ => none
  | .Oxorlimm n, x :: [] =>
      match get x with
      | some (.Op (.Oxorlimm m) ys) => some (.Oxorlimm (Int64.xor m n), ys)
      | _ => none
  | .Ocmp cond, _ =>
      match combine_cond' cond args with
      | some b => some ((if b then .Ointconst Int.one else .Ointconst Int.zero), [])
      | none =>
          match combine_cond get cond args with
          | some (cond', args') => some (.Ocmp cond', args')
          | none => none
  | .Osel cond ty, x :: y :: args =>
      match combine_cond' cond args with
      | some b => some (.Omove, (if b then x else y) :: [])
      | none =>
          if x = y then some (.Omove, x :: []) else
          match combine_cond get cond args with
          | some (cond', args') => some (.Osel cond' ty, x :: y :: args')
          | none => none
  | _, _ => none

end COMBINE

end CompCert.CombineOp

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

import CompCert.driver.Compopts
import CompCert.backend.SplitLong
import CompCert.x86.SelectLong

-- Lean port of CompCert 3.17 backend/SelectDiv.vp; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.SelectDiv

/-! Instruction selection for division and modulus -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import Compopts.
-- Rocq: Require Import AST Integers Floats.
-- Rocq: Require Import Op CminorSel SelectOp SplitLong SelectLong.

open CompCert.Coqlib CompCert.Compopts CompCert.AST CompCert.Integers CompCert.Floats CompCert.Op
  CompCert.CminorSel CompCert.SelectOp CompCert.SelectLong
-- Lean: Rocq's `Require Import SplitLong SelectLong` lets SelectLong shadow SplitLong; the shadowed
-- names are hidden.
open SplitLong hiding addl andl cmpl cmplu divls_base divlu_base floatoflong intoflong is_longconst longconst longoffloat longofint longofintu longofsingle modls_base modlu_base mull mullhs mullhu mullimm negl notl orl shll shllimm shrl shrlimm shrlu shrluimm shrxlimm singleoflong subl xorl

-- Rocq: Local Open Scope cminorsel_scope.

def is_intconst (e: expr) : Option I32 :=
  match e with
  | .Eop (.Ointconst n) _ => some n
  | _ => none

/-! We try to turn divisions by a constant into a multiplication by
  a pseudo-inverse of the divisor.  The approach is described in
- Torbjörn Granlund, Peter L. Montgomery: "Division by Invariant
  Integers using Multiplication". PLDI 1994.
- Henry S. Warren, Jr: "Hacker's Delight". Addison-Wesley.  Chapter 10.
-/

def find_div_mul_params (fuel: Nat) (nc: Int) (d: Int) (p: Int) : Option (Int × Int) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      let twp := two_p p
      if nc * (d - zmod twp d) < twp
      then some (p, zdiv (twp + d - zmod twp d) d)
      else find_div_mul_params fuel' nc d (p + 1)

def divs_mul_params (d: Int) : Option (Int × Int) :=
  match find_div_mul_params
          Int.wordsize
          (Int.half_modulus - zmod Int.half_modulus d - 1)
          d 32 with
  | none => none
  | some (p, m) =>
      let p := p - 32
      if decide (0 < d)
      && decide (two_p (32 + p) < m * d)
      && decide (m * d ≤ two_p (32 + p) + two_p (p + 1))
      && decide (0 ≤ m) && decide (m < Int.modulus)
      && decide (0 ≤ p) && decide (p < 32)
      then some (p, m) else none

def divu_mul_params (d: Int) : Option (Int × Int) :=
  match find_div_mul_params
          Int.wordsize
          (Int.modulus - zmod Int.modulus d - 1)
          d 32 with
  | none => none
  | some (p, m) =>
      let p := p - 32
      if decide (0 < d)
      && decide (two_p (32 + p) ≤ m * d)
      && decide (m * d ≤ two_p (32 + p) + two_p p)
      && decide (0 ≤ m) && decide (m < Int.modulus)
      && decide (0 ≤ p) && decide (p < 32)
      then some (p, m) else none

def divls_mul_params (d: Int) : Option (Int × Int) :=
  match find_div_mul_params
          Int64.wordsize
          (Int64.half_modulus - zmod Int64.half_modulus d - 1)
          d 64 with
  | none => none
  | some (p, m) =>
      let p := p - 64
      if decide (0 < d)
      && decide (two_p (64 + p) < m * d)
      && decide (m * d ≤ two_p (64 + p) + two_p (p + 1))
      && decide (0 ≤ m) && decide (m < Int64.modulus)
      && decide (0 ≤ p) && decide (p < 64)
      then some (p, m) else none

def divlu_mul_params (d: Int) : Option (Int × Int) :=
  match find_div_mul_params
          Int64.wordsize
          (Int64.modulus - zmod Int64.modulus d - 1)
          d 64 with
  | none => none
  | some (p, m) =>
      let p := p - 64
      if decide (0 < d)
      && decide (two_p (64 + p) ≤ m * d)
      && decide (m * d ≤ two_p (64 + p) + two_p p)
      && decide (0 ≤ m) && decide (m < Int64.modulus)
      && decide (0 ≤ p) && decide (p < 64)
      then some (p, m) else none

def divu_mul (p: Int) (m: Int) : expr :=
  SelectOp.shruimm (SelectOp.mulhu (.Eletvar 0) (.Eop (.Ointconst (Int.repr m)) .Enil))
          (Int.repr p)

def divuimm (e1: expr) (n2: I32) : expr :=
  match Int.is_power2 n2 with
  | some l => SelectOp.shruimm e1 l
  | none =>
      if Compopts.optim_for_size () then
        SelectOp.divu_base e1 (.Eop (.Ointconst n2) .Enil)
      else
        match divu_mul_params (Int.unsigned n2) with
        | none => SelectOp.divu_base e1 (.Eop (.Ointconst n2) .Enil)
        | some (p, m) => .Elet e1 (divu_mul p m)

def divu (e1: expr) (e2: expr) : expr :=
  match is_intconst e2, is_intconst e1 with
  | some n2, some n1 =>
      if Int.eq n2 Int.zero
      then SelectOp.divu_base e1 e2
      else .Eop (.Ointconst (Int.divu n1 n2)) .Enil
  | some n2, _ => divuimm e1 n2
  | _, _ => SelectOp.divu_base e1 e2

def mod_from_div (equo: expr) (n: I32) : expr :=
  Eop .Osub (.Econs (.Eletvar 0) (.Econs (SelectOp.mulimm n equo) .Enil))

def moduimm (e1: expr) (n2: I32) : expr :=
  match Int.is_power2 n2 with
  | some _ => SelectOp.andimm (Int.sub n2 Int.one) e1
  | none =>
      if Compopts.optim_for_size () then
        SelectOp.modu_base e1 (.Eop (.Ointconst n2) .Enil)
      else
        match divu_mul_params (Int.unsigned n2) with
        | none => SelectOp.modu_base e1 (.Eop (.Ointconst n2) .Enil)
        | some (p, m) => .Elet e1 (mod_from_div (divu_mul p m) n2)

def modu (e1: expr) (e2: expr) : expr :=
  match is_intconst e2, is_intconst e1 with
  | some n2, some n1 =>
      if Int.eq n2 Int.zero
      then SelectOp.modu_base e1 e2
      else .Eop (.Ointconst (Int.modu n1 n2)) .Enil
  | some n2, _ => moduimm e1 n2
  | _, _ => SelectOp.modu_base e1 e2

def divs_mul (p: Int) (m: Int) : expr :=
  let e2 :=
    SelectOp.mulhs (.Eletvar 0) (.Eop (.Ointconst (Int.repr m)) .Enil)
  let e3 :=
    if m < Int.half_modulus then e2 else SelectOp.add e2 (.Eletvar 0)
  SelectOp.add (SelectOp.shrimm e3 (Int.repr p))
      (SelectOp.shruimm (.Eletvar 0) (Int.repr (Int.zwordsize - 1)))

def divsimm (e1: expr) (n2: I32) : expr :=
  match Int.is_power2 n2 with
  | some l =>
      if Int.ltu l (Int.repr 31)
      then SelectOp.shrximm e1 l
      else SelectOp.divs_base e1 (.Eop (.Ointconst n2) .Enil)
  | none =>
      if Compopts.optim_for_size () then
        SelectOp.divs_base e1 (.Eop (.Ointconst n2) .Enil)
      else
        match divs_mul_params (Int.signed n2) with
        | none => SelectOp.divs_base e1 (.Eop (.Ointconst n2) .Enil)
        | some (p, m) => .Elet e1 (divs_mul p m)

def divs (e1: expr) (e2: expr) : expr :=
  match is_intconst e2, is_intconst e1 with
  | some n2, some n1 =>
      if Int.eq n2 Int.zero
      then SelectOp.divs_base e1 e2
      else .Eop (.Ointconst (Int.divs n1 n2)) .Enil
  | some n2, _ => divsimm e1 n2
  | _, _ => SelectOp.divs_base e1 e2

def modsimm (e1: expr) (n2: I32) : expr :=
  match Int.is_power2 n2 with
  | some l =>
      if Int.ltu l (Int.repr 31)
      then .Elet e1 (mod_from_div (SelectOp.shrximm (.Eletvar 0) l) n2)
      else SelectOp.mods_base e1 (.Eop (.Ointconst n2) .Enil)
  | none =>
      if Compopts.optim_for_size () then
        SelectOp.mods_base e1 (.Eop (.Ointconst n2) .Enil)
      else
        match divs_mul_params (Int.signed n2) with
        | none => SelectOp.mods_base e1 (.Eop (.Ointconst n2) .Enil)
        | some (p, m) => .Elet e1 (mod_from_div (divs_mul p m) n2)

def mods (e1: expr) (e2: expr) : expr :=
  match is_intconst e2, is_intconst e1 with
  | some n2, some n1 =>
      if Int.eq n2 Int.zero
      then SelectOp.mods_base e1 e2
      else .Eop (.Ointconst (Int.mods n1 n2)) .Enil
  | some n2, _ => modsimm e1 n2
  | _, _ => SelectOp.mods_base e1 e2

/-! 64-bit integer divisions -/

section SELECT

variable {hf : helper_functions}

-- Lean: computes Rocq's `Int64.is_power2'` (`Some (Int.repr i)` for `Z_is_power2 (unsigned x) =
-- Some i`) from `Int64.is_power2` (Rocq's text calls `Int64.is_power2'`, which lib/Integers has).
def isPower2LongShift (n : I64) : Option I32 :=
  (Int64.is_power2 n).map (fun l => Int.repr (Int64.unsigned l))

def modl_from_divl (equo: expr) (n: I64) : expr :=
  SelectLong.subl (.Eletvar 0) (SelectLong.mullimm (hf := hf) n equo)

def divlu_mull (p: Int) (m: Int) : expr :=
  SelectLong.shrluimm (hf := hf) (SelectLong.mullhu (hf := hf) (.Eletvar 0) (Int64.repr m)) (Int.repr p)

def divlu (e1 e2: expr) : expr :=
  match SelectLong.is_longconst e2, SelectLong.is_longconst e1 with
  | some n2, some n1 => SelectLong.longconst (Int64.divu n1 n2)
  | some n2, _ =>
      match isPower2LongShift n2 with
      | some l => SelectLong.shrluimm (hf := hf) e1 l
      | none   => if Compopts.optim_for_size () then
                    SelectLong.divlu_base (hf := hf) e1 e2
                  else
                    match divlu_mul_params (Int64.unsigned n2) with
                    | none => SelectLong.divlu_base (hf := hf) e1 e2
                    | some (p, m) => .Elet e1 (divlu_mull (hf := hf) p m)
  | _, _ => SelectLong.divlu_base (hf := hf) e1 e2

def modlu (e1 e2: expr) : expr :=
  match SelectLong.is_longconst e2, SelectLong.is_longconst e1 with
  | some n2, some n1 => SelectLong.longconst (Int64.modu n1 n2)
  | some n2, _ =>
      match Int64.is_power2 n2 with
      | some _ => SelectLong.andl e1 (SelectLong.longconst (Int64.sub n2 Int64.one))
      | none   => if Compopts.optim_for_size () then
                    SelectLong.modlu_base (hf := hf) e1 e2
                  else
                    match divlu_mul_params (Int64.unsigned n2) with
                    | none => SelectLong.modlu_base (hf := hf) e1 e2
                    | some (p, m) => .Elet e1 (modl_from_divl (hf := hf) (divlu_mull (hf := hf) p m) n2)
  | _, _ => SelectLong.modlu_base (hf := hf) e1 e2

def divls_mull (p: Int) (m: Int) : expr :=
  let e2 :=
    SelectLong.mullhs (hf := hf) (.Eletvar 0) (Int64.repr m)
  let e3 :=
    if m < Int64.half_modulus then e2 else SelectLong.addl e2 (.Eletvar 0)
  SelectLong.addl (SelectLong.shrlimm (hf := hf) e3 (Int.repr p))
       (SelectLong.shrluimm (hf := hf) (.Eletvar 0) (Int.repr (Int64.zwordsize - 1)))

def divls (e1 e2: expr) : expr :=
  match SelectLong.is_longconst e2, SelectLong.is_longconst e1 with
  | some n2, some n1 => SelectLong.longconst (Int64.divs n1 n2)
  | some n2, _ =>
      match isPower2LongShift n2 with
      | some l => if Int.ltu l (Int.repr 63)
                  then SelectLong.shrxlimm (hf := hf) e1 l
                  else SelectLong.divls_base (hf := hf) e1 e2
      | none   => if Compopts.optim_for_size () then
                    SelectLong.divls_base (hf := hf) e1 e2
                  else
                    match divls_mul_params (Int64.signed n2) with
                    | none => SelectLong.divls_base (hf := hf) e1 e2
                    | some (p, m) => .Elet e1 (divls_mull (hf := hf) p m)
  | _, _ => SelectLong.divls_base (hf := hf) e1 e2

def modls (e1 e2: expr) : expr :=
  match SelectLong.is_longconst e2, SelectLong.is_longconst e1 with
  | some n2, some n1 => SelectLong.longconst (Int64.mods n1 n2)
  | some n2, _ =>
      match isPower2LongShift n2 with
      | some l => if Int.ltu l (Int.repr 63)
                  then .Elet e1 (modl_from_divl (hf := hf) (SelectLong.shrxlimm (hf := hf) (.Eletvar 0) l) n2)
                  else SelectLong.modls_base (hf := hf) e1 e2
      | none   => if Compopts.optim_for_size () then
                    SelectLong.modls_base (hf := hf) e1 e2
                  else
                    match divls_mul_params (Int64.signed n2) with
                    | none => SelectLong.modls_base (hf := hf) e1 e2
                    | some (p, m) => .Elet e1 (modl_from_divl (hf := hf) (divls_mull (hf := hf) p m) n2)
  | _, _ => SelectLong.modls_base (hf := hf) e1 e2

end SELECT

/-- Floating-point division by a constant can also be turned into a FP
    multiplication by the inverse constant, but only for powers of 2. -/
def divfimm (e: expr) (n: CFloat) : expr :=
  match Float.exactInverseBits n with
  | some n' => Eop .Omulf (.Econs e (.Econs (.Eop (.Ofloatconst n') .Enil) .Enil))
  | none    => Eop .Odivf (.Econs e (.Econs (.Eop (.Ofloatconst n) .Enil) .Enil))

-- Rocq: `Nondetfunction`; a plain match here (the first matching case).
def divf (e1: expr) (e2: expr) : expr :=
  match e2 with
  | .Eop (.Ofloatconst n2) .Enil => divfimm e1 n2
  | _ => Eop .Odivf (.Econs e1 (.Econs e2 .Enil))

def divfsimm (e: expr) (n: CFloat32) : expr :=
  match Float32.exactInverseBits n with
  | some n' => Eop .Omulfs (.Econs e (.Econs (.Eop (.Osingleconst n') .Enil) .Enil))
  | none    => Eop .Odivfs (.Econs e (.Econs (.Eop (.Osingleconst n) .Enil) .Enil))

-- Rocq: `Nondetfunction`; a plain match here (the first matching case).
def divfs (e1: expr) (e2: expr) : expr :=
  match e2 with
  | .Eop (.Osingleconst n2) .Enil => divfsimm e1 n2
  | _ => Eop .Odivfs (.Econs e1 (.Econs e2 .Enil))

end CompCert.SelectDiv

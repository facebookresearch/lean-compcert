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
import CompCert.x86.SelectOp
import CompCert.backend.SplitLong

-- Lean port of CompCert 3.17 x86/SelectLong.vp; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.SelectLong

/-! Instruction selection for 64-bit integer operations -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import Compopts.
-- Rocq: Require Import AST Integers Floats.
-- Rocq: Require Import Op CminorSel.
-- Rocq: Require Import SelectOp SplitLong.
-- Lean: SelectLong redefines 33 names of SplitLong, which Rocq shadows; in Lean too the
-- declarations of this file take precedence over the opened ones, and SplitLong's own functions
-- are called `SplitLong.f` as in Rocq's text.
open CompCert.Coqlib CompCert.Compopts CompCert.AST CompCert.Integers CompCert.Floats CompCert.Op
  CompCert.CminorSel CompCert.SelectOp CompCert.SplitLong

-- Rocq: Local Open Scope cminorsel_scope.

-- Rocq: Local Open Scope string_scope.

section SELECT

variable {hf : helper_functions}

def longconst (n : int64) : expr :=
  if Archi.splitlong then SplitLong.longconst n else Eop (Olongconst n) Enil

def is_longconst (e : expr) :=
  if Archi.splitlong then SplitLong.is_longconst e else
  match e with
  | Eop (Olongconst n) Enil => some n
  | _ => none

def intoflong (e : expr) :=
  if Archi.splitlong then SplitLong.intoflong e else
  match is_longconst e with
  | some n => Eop (Ointconst (Int.repr (Int64.unsigned n))) Enil
  | none =>  Eop Olowlong (e ::: Enil)

def longofint (e : expr) :=
  if Archi.splitlong then SplitLong.longofint e else
  match is_intconst e with
  | some n => longconst (Int64.repr (Int.signed n))
  | none =>  Eop Ocast32signed (e ::: Enil)

def longofintu (e : expr) :=
  if Archi.splitlong then SplitLong.longofintu e else
  match is_intconst e with
  | some n => longconst (Int64.repr (Int.unsigned n))
  | none =>  Eop Ocast32unsigned (e ::: Enil)

def notl (e : expr) :=
  if Archi.splitlong then SplitLong.notl e else
  match e with
  | Eop (Olongconst n) Enil => longconst (Int64.not n)
  | Eop Onotl (t1:::Enil) => t1
  | _ => Eop Onotl (e:::Enil)

def andlimm (n1 : int64) (e2 : expr) :=
  if Int64.eq n1 Int64.zero then longconst Int64.zero else
  if Int64.eq n1 Int64.mone then e2 else
  match e2 with
  | Eop (Olongconst n2) Enil =>
      longconst (Int64.and n1 n2)
  | Eop (Oandlimm n2) (t2:::Enil) =>
      Eop (Oandlimm (Int64.and n1 n2)) (t2:::Enil)
  | _ =>
      Eop (Oandlimm n1) (e2:::Enil)

def andl (e1 : expr) (e2 : expr) :=
  if Archi.splitlong then SplitLong.andl e1 e2 else
  match e1, e2 with
  | Eop (Olongconst n1) Enil, t2 => andlimm n1 t2
  | t1, Eop (Olongconst n2) Enil => andlimm n2 t1
  | _, _ => Eop Oandl (e1:::e2:::Enil)

def orlimm (n1 : int64) (e2 : expr) :=
  if Int64.eq n1 Int64.zero then e2 else
  if Int64.eq n1 Int64.mone then longconst Int64.mone else
  match e2 with
  | Eop (Olongconst n2) Enil => longconst (Int64.or n1 n2)
  | Eop (Oorlimm n2) (t2:::Enil) => Eop (Oorlimm (Int64.or n1 n2)) (t2:::Enil)
  | _ => Eop (Oorlimm n1) (e2:::Enil)

def orl (e1 : expr) (e2 : expr) :=
  if Archi.splitlong then SplitLong.orl e1 e2 else
  match e1, e2 with
  | Eop (Olongconst n1) Enil, t2 => orlimm n1 t2
  | t1, Eop (Olongconst n2) Enil => orlimm n2 t1
  | Eop (Oshllimm n1) (t1:::Enil), Eop (Oshrluimm n2) (t2:::Enil) =>
      if Int.eq (Int.add n1 n2) Int64.iwordsize' && same_expr_pure t1 t2
      then Eop (Ororlimm n2) (t1:::Enil)
      else Eop Oorl (e1:::e2:::Enil)
  | Eop (Oshrluimm n2) (t2:::Enil), Eop (Oshllimm n1) (t1:::Enil) =>
      if Int.eq (Int.add n1 n2) Int64.iwordsize' && same_expr_pure t1 t2
      then Eop (Ororlimm n2) (t1:::Enil)
      else Eop Oorl (e1:::e2:::Enil)
  | _, _ =>
      Eop Oorl (e1:::e2:::Enil)

def xorlimm (n1 : int64) (e2 : expr) :=
  if Int64.eq n1 Int64.zero then e2 else
  if Int64.eq n1 Int64.mone then notl e2 else
  match e2 with
  | Eop (Olongconst n2) Enil => longconst (Int64.xor n1 n2)
  | Eop (Oxorlimm n2) (t2:::Enil) => Eop (Oxorlimm (Int64.xor n1 n2)) (t2:::Enil)
  | Eop Onotl (t2:::Enil) => Eop (Oxorlimm (Int64.not n1)) (t2:::Enil)
  | _ => Eop (Oxorlimm n1) (e2:::Enil)

def xorl (e1 : expr) (e2 : expr) :=
  if Archi.splitlong then SplitLong.xorl e1 e2 else
  match e1, e2 with
  | Eop (Olongconst n1) Enil, t2 => xorlimm n1 t2
  | t1, Eop (Olongconst n2) Enil => xorlimm n2 t1
  | _, _ => Eop Oxorl (e1:::e2:::Enil)

def shllimm (e1 : expr) (n : int) :=
  if Archi.splitlong then SplitLong.shllimm (hf := hf) e1 n else
  if Int.eq n Int.zero then e1 else
  if !(Int.ltu n Int64.iwordsize') then
    Eop Oshll (e1:::Eop (Ointconst n) Enil:::Enil)
  else
    match e1 with
    | Eop (Olongconst n1) Enil =>
        Eop (Olongconst (Int64.shl' n1 n)) Enil
    | Eop (Oshllimm n1) (t1:::Enil) =>
        if Int.ltu (Int.add n n1) Int64.iwordsize'
        then Eop (Oshllimm (Int.add n n1)) (t1:::Enil)
        else Eop (Oshllimm n) (e1:::Enil)
    | Eop (Oleal (Aindexed n1)) (t1:::Enil) =>
        if shift_is_scale n
        then Eop (Oleal (Ascaled (Int64.unsigned (Int64.shl' Int64.one n))
                                 (Int64.unsigned (Int64.shl' (Int64.repr n1) n)))) (t1:::Enil)
        else Eop (Oshllimm n) (e1:::Enil)
    | _ =>
        if shift_is_scale n
        then Eop (Oleal (Ascaled (Int64.unsigned (Int64.shl' Int64.one n)) 0)) (e1:::Enil)
        else Eop (Oshllimm n) (e1:::Enil)

def shrluimm (e1 : expr) (n : int) :=
  if Archi.splitlong then SplitLong.shrluimm (hf := hf) e1 n else
  if Int.eq n Int.zero then e1 else
  if !(Int.ltu n Int64.iwordsize') then
    Eop Oshrlu (e1:::Eop (Ointconst n) Enil:::Enil)
  else
    match e1 with
    | Eop (Olongconst n1) Enil =>
        Eop (Olongconst (Int64.shru' n1 n)) Enil
    | Eop (Oshrluimm n1) (t1:::Enil) =>
        if Int.ltu (Int.add n n1) Int64.iwordsize'
        then Eop (Oshrluimm (Int.add n n1)) (t1:::Enil)
        else Eop (Oshrluimm n) (e1:::Enil)
    | _ =>
        Eop (Oshrluimm n) (e1:::Enil)

def shrlimm (e1 : expr) (n : int) :=
  if Archi.splitlong then SplitLong.shrlimm (hf := hf) e1 n else
  if Int.eq n Int.zero then e1 else
  if !(Int.ltu n Int64.iwordsize') then
    Eop Oshrl (e1:::Eop (Ointconst n) Enil:::Enil)
  else
  match e1 with
  | Eop (Olongconst n1) Enil =>
      Eop (Olongconst (Int64.shr' n1 n)) Enil
  | Eop (Oshrlimm n1) (t1:::Enil) =>
      if Int.ltu (Int.add n n1) Int64.iwordsize'
      then Eop (Oshrlimm (Int.add n n1)) (t1:::Enil)
      else Eop (Oshrlimm n) (e1:::Enil)
  | _ =>
      Eop (Oshrlimm n) (e1:::Enil)

def shll (e1 : expr) (e2 : expr) :=
  if Archi.splitlong then SplitLong.shll (hf := hf) e1 e2 else
  match is_intconst e2 with
  | some n2 => shllimm (hf := hf) e1 n2
  | none => Eop Oshll (e1:::e2:::Enil)

def shrl (e1 : expr) (e2 : expr) :=
  if Archi.splitlong then SplitLong.shrl (hf := hf) e1 e2 else
  match is_intconst e2 with
  | some n2 => shrlimm (hf := hf) e1 n2
  | none => Eop Oshrl (e1:::e2:::Enil)

def shrlu (e1 : expr) (e2 : expr) :=
  if Archi.splitlong then SplitLong.shrlu (hf := hf) e1 e2 else
  match is_intconst e2 with
  | some n2 => shrluimm (hf := hf) e1 n2
  | _ => Eop Oshrlu (e1:::e2:::Enil)

def addlimm (n : int64) (e : expr) :=
  if Int64.eq n Int64.zero then e else
  match e with
  | Eop (Olongconst m) Enil => longconst (Int64.add n m)
  | Eop (Oleal addr) args   => Eop (Oleal (offset_addressing_total addr (Int64.signed n))) args
  | _                       => Eop (Oleal (Aindexed (Int64.signed n))) (e ::: Enil)

def addl (e1 : expr) (e2 : expr) :=
  if Archi.splitlong then SplitLong.addl e1 e2 else
  match e1, e2 with
  | Eop (Olongconst n1) Enil, t2 => addlimm n1 t2
  | t1, Eop (Olongconst n2) Enil => addlimm n2 t1
  | Eop (Oleal (Aindexed n1)) (t1:::Enil), Eop (Oleal (Aindexed n2)) (t2:::Enil) =>
      Eop (Oleal (Aindexed2 (n1 + n2))) (t1:::t2:::Enil)
  | Eop (Oleal (Aindexed n1)) (t1:::Enil), Eop (Oleal (Ascaled sc n2)) (t2:::Enil) =>
      Eop (Oleal (Aindexed2scaled sc (n1 + n2))) (t1:::t2:::Enil)
  | Eop (Oleal (Ascaled sc n1)) (t1:::Enil), Eop (Oleal (Aindexed n2)) (t2:::Enil) =>
      Eop (Oleal (Aindexed2scaled sc (n1 + n2))) (t2:::t1:::Enil)
  | Eop (Oleal (Ascaled sc n)) (t1:::Enil), t2 =>
      Eop (Oleal (Aindexed2scaled sc n)) (t2:::t1:::Enil)
  | t1, Eop (Oleal (Ascaled sc n)) (t2:::Enil) =>
      Eop (Oleal (Aindexed2scaled sc n)) (t1:::t2:::Enil)
  | Eop (Oleal (Aindexed n)) (t1:::Enil), t2 =>
      Eop (Oleal (Aindexed2 n)) (t1:::t2:::Enil)
  | t1, Eop (Oleal (Aindexed n)) (t2:::Enil) =>
      Eop (Oleal (Aindexed2 n)) (t1:::t2:::Enil)
  | _, _ =>
      Eop (Oleal (Aindexed2 0)) (e1:::e2:::Enil)

def negl (e : expr) :=
  if Archi.splitlong then SplitLong.negl e else
  match is_longconst e with
  | some n => longconst (Int64.neg n)
  | none =>  Eop Onegl (e ::: Enil)

def subl (e1 : expr) (e2 : expr) :=
  if Archi.splitlong then SplitLong.subl e1 e2 else
  match e1, e2 with
  | t1, Eop (Olongconst n2) Enil => addlimm (Int64.neg n2) t1
  | Eop (Oleal (Aindexed n1)) (t1:::Enil), Eop (Oleal (Aindexed n2)) (t2:::Enil) =>
      addlimm (Int64.repr (n1 - n2)) (Eop Osubl (t1:::t2:::Enil))
  | Eop (Oleal (Aindexed n1)) (t1:::Enil), t2 =>
      addlimm (Int64.repr n1) (Eop Osubl (t1:::t2:::Enil))
  | t1, Eop (Oleal (Aindexed n2)) (t2:::Enil) =>
      addlimm (Int64.repr (- n2)) (Eop Osubl (t1:::t2:::Enil))
  | _, _ =>
      Eop Osubl (e1:::e2:::Enil)

def mullimm_base (n1 : int64) (e2 : expr) :=
  match Int64.one_bits' n1 with
  | [i] =>
      shllimm (hf := hf) e2 i
  | [i, j] =>
      Elet e2 (addl (shllimm (hf := hf) (Eletvar 0) i) (shllimm (hf := hf) (Eletvar 0) j))
  | _ =>
      Eop (Omullimm n1) (e2:::Enil)

def mullimm (n1 : int64) (e2 : expr) :=
  if Archi.splitlong then SplitLong.mullimm (hf := hf) n1 e2
  else if Int64.eq n1 Int64.zero then longconst Int64.zero
  else if Int64.eq n1 Int64.one then e2
  else match e2 with
  | Eop (Olongconst n2) Enil => longconst (Int64.mul n1 n2)
  | Eop (Oleal (Aindexed n2)) (t2:::Enil) =>
      addlimm (Int64.mul n1 (Int64.repr n2)) (mullimm_base (hf := hf) n1 t2)
  | _ => mullimm_base (hf := hf) n1 e2

def mull (e1 : expr) (e2 : expr) :=
  if Archi.splitlong then SplitLong.mull (hf := hf) e1 e2 else
  match e1, e2 with
  | Eop (Olongconst n1) Enil, t2 => mullimm (hf := hf) n1 t2
  | t1, Eop (Olongconst n2) Enil => mullimm (hf := hf) n2 t1
  | _, _ => Eop Omull (e1:::e2:::Enil)

def mullhu (e1 : expr) (n2 : int64) :=
  if Archi.splitlong then SplitLong.mullhu (hf := hf) e1 n2 else
  Eop Omullhu (e1 ::: longconst n2 ::: Enil)

def mullhs (e1 : expr) (n2 : int64) :=
  if Archi.splitlong then SplitLong.mullhs (hf := hf) e1 n2 else
  Eop Omullhs (e1 ::: longconst n2 ::: Enil)

def shrxlimm (e : expr) (n : int) :=
  if Archi.splitlong then SplitLong.shrxlimm (hf := hf) e n else
  if Int.eq n Int.zero then e else Eop (Oshrxlimm n) (e ::: Enil)

def divlu_base (e1 : expr) (e2 : expr) :=
  if Archi.splitlong then SplitLong.divlu_base (hf := hf) e1 e2 else Eop Odivlu (e1:::e2:::Enil)
def modlu_base (e1 : expr) (e2 : expr) :=
  if Archi.splitlong then SplitLong.modlu_base (hf := hf) e1 e2 else Eop Omodlu (e1:::e2:::Enil)
def divls_base (e1 : expr) (e2 : expr) :=
  if Archi.splitlong then SplitLong.divls_base (hf := hf) e1 e2 else Eop Odivl (e1:::e2:::Enil)
def modls_base (e1 : expr) (e2 : expr) :=
  if Archi.splitlong then SplitLong.modls_base (hf := hf) e1 e2 else Eop Omodl (e1:::e2:::Enil)

def cmplu (c : comparison) (e1 e2 : expr) :=
  if Archi.splitlong then SplitLong.cmplu c e1 e2 else
  match is_longconst e1, is_longconst e2 with
  | some n1, some n2 =>
      Eop (Ointconst (if Int64.cmpu c n1 n2 then Int.one else Int.zero)) Enil
  | some n1, none => Eop (Ocmp (Ccompluimm (swap_comparison c) n1)) (e2:::Enil)
  | none, some n2 => Eop (Ocmp (Ccompluimm c n2)) (e1:::Enil)
  | none, none => Eop (Ocmp (Ccomplu c)) (e1:::e2:::Enil)

def cmpl (c : comparison) (e1 e2 : expr) :=
  if Archi.splitlong then SplitLong.cmpl c e1 e2 else
  match is_longconst e1, is_longconst e2 with
  | some n1, some n2 =>
      Eop (Ointconst (if Int64.cmp c n1 n2 then Int.one else Int.zero)) Enil
  | some n1, none => Eop (Ocmp (Ccomplimm (swap_comparison c) n1)) (e2:::Enil)
  | none, some n2 => Eop (Ocmp (Ccomplimm c n2)) (e1:::Enil)
  | none, none => Eop (Ocmp (Ccompl c)) (e1:::e2:::Enil)

def longoffloat (e : expr) :=
  if Archi.splitlong then SplitLong.longoffloat (hf := hf) e else
  Eop Olongoffloat (e:::Enil)

def floatoflong (e : expr) :=
  if Archi.splitlong then SplitLong.floatoflong (hf := hf) e else
  Eop Ofloatoflong (e:::Enil)

def longofsingle (e : expr) :=
  if Archi.splitlong then SplitLong.longofsingle (hf := hf) e else
  Eop Olongofsingle (e:::Enil)

def singleoflong (e : expr) :=
  if Archi.splitlong then SplitLong.singleoflong (hf := hf) e else
  Eop Osingleoflong (e:::Enil)

end SELECT

end CompCert.SelectLong

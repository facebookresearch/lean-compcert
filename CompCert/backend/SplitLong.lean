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
import CompCert.backend.CminorSel
import CompCert.x86.SelectOp

-- Lean port of CompCert 3.17 backend/SplitLong.vp; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.SplitLong

/-! Instruction selection for 64-bit integer operations -/

-- Rocq: From Coq Require String.
-- Rocq: Require Import Coqlib.
-- Rocq: Require Import AST Integers Floats.
-- Rocq: Require Import Op CminorSel.
-- Rocq: Require Import SelectOp.
open CompCert.Coqlib CompCert.AST CompCert.Integers CompCert.Floats CompCert.Op CompCert.CminorSel
  CompCert.SelectOp

-- Rocq: Local Open Scope cminorsel_scope.
-- Rocq: Local Open Scope string_scope.

/-- Some operations on 64-bit integers are transformed into calls to
  runtime library functions.  The following type class collects
  the names of these functions. -/
-- Lean: Rocq's `Class` is a structure; the functions below take it as the implicit section
-- variable `{hf}` (Rocq's `Context {hf: helper_functions}`), and read its fields as `hf.i64_dtos`.
structure helper_functions : Type where
  mk_helper_functions ::
  i64_dtos : AST.ident                      -- float64 -> signed long
  i64_dtou : AST.ident                      -- float64 -> unsigned long
  i64_stod : AST.ident                      -- signed long -> float64
  i64_utod : AST.ident                      -- unsigned long -> float64
  i64_stof : AST.ident                      -- signed long -> float32
  i64_utof : AST.ident                      -- unsigned long -> float32
  i64_sdiv : AST.ident                      -- signed division
  i64_udiv : AST.ident                      -- unsigned division
  i64_smod : AST.ident                      -- signed remainder
  i64_umod : AST.ident                      -- unsigned remainder
  i64_shl : AST.ident                       -- shift left
  i64_shr : AST.ident                       -- shift right unsigned
  i64_sar : AST.ident                       -- shift right signed
  i64_umulh : AST.ident                     -- unsigned multiply high
  i64_smulh : AST.ident                     -- signed multiply high
  deriving Repr, DecidableEq

def sig_l_l := AST.signature.mk' [.Xlong] .Xlong
def sig_l_f := AST.signature.mk' [.Xlong] .Xfloat
def sig_l_s := AST.signature.mk' [.Xlong] .Xsingle
def sig_f_l := AST.signature.mk' [.Xfloat] .Xlong
def sig_ll_l := AST.signature.mk' [.Xlong, .Xlong] .Xlong
def sig_li_l := AST.signature.mk' [.Xlong, .Xint] .Xlong
def sig_ii_l := AST.signature.mk' [.Xint, .Xint] .Xlong

section SELECT

variable {hf : helper_functions}

def makelong (h l : expr) : expr :=
  Eop .Omakelong (h ::: l ::: Enil)

def splitlong (e : expr) (f : expr → expr → expr) :=
  match e with
  | Eop .Omakelong (h ::: l ::: Enil) => f h l
  | _ => Elet e (f (Eop .Ohighlong (Eletvar 0 ::: Enil)) (Eop .Olowlong (Eletvar 0 ::: Enil)))

def splitlong2 (e1 e2 : expr) (f : expr → expr → expr → expr → expr) :=
  match e1, e2 with
  | Eop .Omakelong (h1 ::: l1 ::: Enil), Eop .Omakelong (h2 ::: l2 ::: Enil) =>
      f h1 l1 h2 l2
  | Eop .Omakelong (h1 ::: l1 ::: Enil), t2 =>
      Elet t2 (f (lift h1) (lift l1)
                 (Eop .Ohighlong (Eletvar 0 ::: Enil)) (Eop .Olowlong (Eletvar 0 ::: Enil)))
  | t1, Eop .Omakelong (h2 ::: l2 ::: Enil) =>
      Elet t1 (f (Eop .Ohighlong (Eletvar 0 ::: Enil)) (Eop .Olowlong (Eletvar 0 ::: Enil))
                 (lift h2) (lift l2))
  | _, _ =>
      Elet e1 (Elet (lift e2)
        (f (Eop .Ohighlong (Eletvar 1 ::: Enil)) (Eop .Olowlong (Eletvar 1 ::: Enil))
           (Eop .Ohighlong (Eletvar 0 ::: Enil)) (Eop .Olowlong (Eletvar 0 ::: Enil))))

def lowlong (e : expr) :=
  match e with
  | Eop .Omakelong (_e1 ::: e2 ::: Enil) => e2
  | _ => Eop .Olowlong (e ::: Enil)

def highlong (e : expr) :=
  match e with
  | Eop .Omakelong (e1 ::: _e2 ::: Enil) => e1
  | _ => Eop .Ohighlong (e ::: Enil)

def longconst (n : I64) : expr :=
  makelong (Eop (.Ointconst (Int64.hiword n)) Enil)
           (Eop (.Ointconst (Int64.loword n)) Enil)

def is_longconst (e : expr) :=
  match e with
  | Eop .Omakelong (Eop (.Ointconst h) Enil ::: Eop (.Ointconst l) Enil ::: Enil) =>
      some (Int64.ofwords h l)
  | _ =>
      none

def is_longconst_zero (e : expr) :=
  match is_longconst e with
  | some n => Int64.eq n Int64.zero
  | none => false

def intoflong (e : expr) := lowlong e

def longofint (e : expr) :=
  match e with
  | Eop (.Ointconst n) Enil => longconst (Int64.repr (Int.signed n))
  | _ => Elet e (makelong (shrimm (Eletvar 0) (Int.repr 31)) (Eletvar 0))

def longofintu (e : expr) :=
  makelong (Eop (.Ointconst Int.zero) Enil) e

def negl (e : expr) :=
  match is_longconst e with
  | some n => longconst (Int64.neg n)
  | none => Ebuiltin (.EF_builtin "__builtin_negl" sig_l_l) (e ::: Enil)

def notl (e : expr) :=
  splitlong e (fun h l => makelong (notint h) (notint l))

def longoffloat (arg : expr) :=
  Eexternal hf.i64_dtos sig_f_l (arg ::: Enil)
def longuoffloat (arg : expr) :=
  Eexternal hf.i64_dtou sig_f_l (arg ::: Enil)
def floatoflong (arg : expr) :=
  Eexternal hf.i64_stod sig_l_f (arg ::: Enil)
def floatoflongu (arg : expr) :=
  Eexternal hf.i64_utod sig_l_f (arg ::: Enil)
def longofsingle (arg : expr) :=
  longoffloat (hf := hf) (floatofsingle arg)
def longuofsingle (arg : expr) :=
  longuoffloat (hf := hf) (floatofsingle arg)
def singleoflong (arg : expr) :=
  Eexternal hf.i64_stof sig_l_s (arg ::: Enil)
def singleoflongu (arg : expr) :=
  Eexternal hf.i64_utof sig_l_s (arg ::: Enil)

def andl (e1 e2 : expr) :=
  splitlong2 e1 e2 (fun h1 l1 h2 l2 => makelong (and h1 h2) (and l1 l2))

def orl (e1 e2 : expr) :=
  splitlong2 e1 e2 (fun h1 l1 h2 l2 => makelong (or h1 h2) (or l1 l2))

def xorl (e1 e2 : expr) :=
  splitlong2 e1 e2 (fun h1 l1 h2 l2 => makelong (xor h1 h2) (xor l1 l2))

def shllimm (e1 : expr) (n : I32) :=
  if Int.eq n Int.zero then e1 else
  if Int.ltu n Int.iwordsize then
   splitlong e1 (fun h l =>
     makelong (or (shlimm h n) (shruimm l (Int.sub Int.iwordsize n)))
              (shlimm l n))
  else if Int.ltu n Int64.iwordsize' then
    makelong (shlimm (lowlong e1) (Int.sub n Int.iwordsize))
             (Eop (.Ointconst Int.zero) Enil)
  else
    Eexternal hf.i64_shl sig_li_l (e1 ::: Eop (.Ointconst n) Enil ::: Enil)

def shrluimm (e1 : expr) (n : I32) :=
  if Int.eq n Int.zero then e1 else
  if Int.ltu n Int.iwordsize then
    splitlong e1 (fun h l =>
      makelong (shruimm h n)
               (or (shruimm l n) (shlimm h (Int.sub Int.iwordsize n))))
  else if Int.ltu n Int64.iwordsize' then
    makelong (Eop (.Ointconst Int.zero) Enil)
             (shruimm (highlong e1) (Int.sub n Int.iwordsize))
  else
    Eexternal hf.i64_shr sig_li_l (e1 ::: Eop (.Ointconst n) Enil ::: Enil)

def shrlimm (e1 : expr) (n : I32) :=
  if Int.eq n Int.zero then e1 else
  if Int.ltu n Int.iwordsize then
    splitlong e1 (fun h l =>
      makelong (shrimm h n)
               (or (shruimm l n) (shlimm h (Int.sub Int.iwordsize n))))
  else if Int.ltu n Int64.iwordsize' then
    Elet (highlong e1)
      (makelong (shrimm (Eletvar 0) (Int.repr 31))
                (shrimm (Eletvar 0) (Int.sub n Int.iwordsize)))
  else
    Eexternal hf.i64_sar sig_li_l (e1 ::: Eop (.Ointconst n) Enil ::: Enil)

def is_intconst (e : expr) :=
  match e with
  | Eop (.Ointconst n) Enil => some n
  | _ => none

def shll (e1 e2 : expr) :=
  match is_intconst e2 with
  | some n => shllimm (hf := hf) e1 n
  | none => Eexternal hf.i64_shl sig_li_l (e1 ::: e2 ::: Enil)

def shrlu (e1 e2 : expr) :=
  match is_intconst e2 with
  | some n => shrluimm (hf := hf) e1 n
  | none => Eexternal hf.i64_shr sig_li_l (e1 ::: e2 ::: Enil)

def shrl (e1 e2 : expr) :=
  match is_intconst e2 with
  | some n => shrlimm (hf := hf) e1 n
  | none => Eexternal hf.i64_sar sig_li_l (e1 ::: e2 ::: Enil)

def addl (e1 e2 : expr) :=
  let default := Ebuiltin (.EF_builtin "__builtin_addl" sig_ll_l) (e1 ::: e2 ::: Enil)
  match is_longconst e1, is_longconst e2 with
  | some n1, some n2 => longconst (Int64.add n1 n2)
  | some n1, _ => if Int64.eq n1 Int64.zero then e2 else default
  | _, some n2 => if Int64.eq n2 Int64.zero then e1 else default
  | _, _ => default

def subl (e1 e2 : expr) :=
  let default := Ebuiltin (.EF_builtin "__builtin_subl" sig_ll_l) (e1 ::: e2 ::: Enil)
  match is_longconst e1, is_longconst e2 with
  | some n1, some n2 => longconst (Int64.sub n1 n2)
  | some n1, _ => if Int64.eq n1 Int64.zero then negl e2 else default
  | _, some n2 => if Int64.eq n2 Int64.zero then e1 else default
  | _, _ => default

def mull_base (e1 e2 : expr) :=
  splitlong2 e1 e2 (fun h1 l1 h2 l2 =>
    Elet (Ebuiltin (.EF_builtin "__builtin_mull" sig_ii_l) (l1 ::: l2 ::: Enil))
      (makelong
        (add (add (Eop .Ohighlong (Eletvar 0 ::: Enil))
                  (mul (lift l1) (lift h2)))
             (mul (lift h1) (lift l2)))
        (Eop .Olowlong (Eletvar 0 ::: Enil))))

-- Lean: Rocq's `Int64.is_power2'` (`Some (Int.repr i)` when `Z_is_power2 (unsigned x) = Some i`)
-- is computed inline from `Int64.is_power2` (lib/Integers has `Int64.is_power2'`).
def mullimm (n : I64) (e : expr) :=
  if Int64.eq n Int64.zero then longconst Int64.zero else
  if Int64.eq n Int64.one then e else
  match (Int64.is_power2 n).map (fun l => Int.repr (Int64.unsigned l)) with
  | some l => shllimm (hf := hf) e l
  | none   => mull_base e (longconst n)

def mull (e1 e2 : expr) :=
  match is_longconst e1, is_longconst e2 with
  | some n1, some n2 => longconst (Int64.mul n1 n2)
  | some n1, _ => mullimm (hf := hf) n1 e2
  | _, some n2 => mullimm (hf := hf) n2 e1
  | _, _ => mull_base e1 e2

def mullhu (e1 : expr) (n2 : I64) :=
  Eexternal hf.i64_umulh sig_ll_l (e1 ::: longconst n2 ::: Enil)
def mullhs (e1 : expr) (n2 : I64) :=
  Eexternal hf.i64_smulh sig_ll_l (e1 ::: longconst n2 ::: Enil)

def shrxlimm (e : expr) (n : I32) :=
  if Int.eq n Int.zero then e else
    Elet e (shrlimm (hf := hf) (addl (Eletvar 0)
                          (shrluimm (hf := hf) (shrlimm (hf := hf) (Eletvar 0) (Int.repr 63))
                                    (Int.sub (Int.repr 64) n)))
                    n)

def divlu_base (e1 e2 : expr) := Eexternal hf.i64_udiv sig_ll_l (e1 ::: e2 ::: Enil)
def modlu_base (e1 e2 : expr) := Eexternal hf.i64_umod sig_ll_l (e1 ::: e2 ::: Enil)
def divls_base (e1 e2 : expr) := Eexternal hf.i64_sdiv sig_ll_l (e1 ::: e2 ::: Enil)
def modls_base (e1 e2 : expr) := Eexternal hf.i64_smod sig_ll_l (e1 ::: e2 ::: Enil)

def cmpl_eq_zero (e : expr) :=
  splitlong e (fun h l => comp .Ceq (or h l) (Eop (.Ointconst Int.zero) Enil))

def cmpl_ne_zero (e : expr) :=
  splitlong e (fun h l => comp .Cne (or h l) (Eop (.Ointconst Int.zero) Enil))

def cmplu_gen (ch cl : Comparison) (e1 e2 : expr) :=
  splitlong2 e1 e2 (fun h1 l1 h2 l2 =>
    Econdition (CEcond (.Ccomp .Ceq) (h1:::h2:::Enil))
               (Eop (.Ocmp (.Ccompu cl)) (l1:::l2:::Enil))
               (Eop (.Ocmp (.Ccompu ch)) (h1:::h2:::Enil)))

def cmplu (c : Comparison) (e1 e2 : expr) :=
  match c with
  | .Ceq =>
      cmpl_eq_zero (xorl e1 e2)
  | .Cne =>
      cmpl_ne_zero (xorl e1 e2)
  | .Clt =>
      cmplu_gen .Clt .Clt e1 e2
  | .Cle =>
      cmplu_gen .Clt .Cle e1 e2
  | .Cgt =>
      cmplu_gen .Cgt .Cgt e1 e2
  | .Cge =>
      cmplu_gen .Cgt .Cge e1 e2

def cmpl_gen (ch cl : Comparison) (e1 e2 : expr) :=
  splitlong2 e1 e2 (fun h1 l1 h2 l2 =>
    Econdition (CEcond (.Ccomp .Ceq) (h1:::h2:::Enil))
               (Eop (.Ocmp (.Ccompu cl)) (l1:::l2:::Enil))
               (Eop (.Ocmp (.Ccomp ch)) (h1:::h2:::Enil)))

def cmpl (c : Comparison) (e1 e2 : expr) :=
  match c with
  | .Ceq =>
      cmpl_eq_zero (xorl e1 e2)
/-
        (if is_longconst_zero e2 then e1
         else if is_longconst_zero e1 then e2
         else xorl e1 e2) -/
  | .Cne =>
      cmpl_ne_zero (xorl e1 e2)
/-        (if is_longconst_zero e2 then e1
         else if is_longconst_zero e1 then e2
         else xorl e1 e2) -/
  | .Clt =>
      if is_longconst_zero e2
      then comp .Clt (highlong e1) (Eop (.Ointconst Int.zero) Enil)
      else cmpl_gen .Clt .Clt e1 e2
  | .Cle =>
      cmpl_gen .Clt .Cle e1 e2
  | .Cgt =>
      cmpl_gen .Cgt .Cgt e1 e2
  | .Cge =>
      if is_longconst_zero e2
      then comp .Cge (highlong e1) (Eop (.Ointconst Int.zero) Enil)
      else cmpl_gen .Cgt .Cge e1 e2

def select_long (cond : condition) (args : exprlist) (e1 e2 : expr) :=
  if select_supported .Tlong then
    select .Tlong cond args e1 e2
  else
    bind_exprs (e1 ::: e2 ::: args) (fun al =>
      match al with
      | e1 ::: e2 ::: args =>
          makelong
            (select .Tint cond args (Eop .Ohighlong (e1 ::: Enil)) (Eop .Ohighlong (e2 ::: Enil)))
            (select .Tint cond args (Eop .Olowlong (e1 ::: Enil))  (Eop .Olowlong (e2 ::: Enil)))

      | _ => longconst Int64.zero)    -- cannot happen

end SELECT

end CompCert.SplitLong

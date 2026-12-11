/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-                  Xavier Leroy, INRIA Paris                          -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.
import CompCert.lib.Coqlib
import CompCert.backend.ValueDomain
import CompCert.x86.ValueAOp
import CompCert.x86.SelectOp

-- Lean port of CompCert 3.17 x86/ConstpropOp.vp; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.ConstpropOp

/-! Strength reduction for operators and conditions.
    This is the machine-dependent part of `Constprop`. -/

-- Rocq: Require Import Coqlib Compopts.
-- Rocq: Require Import AST Integers Floats.
-- Rocq: Require Import Op Registers.
-- Rocq: Require Import ValueDomain ValueAOp.
-- Rocq: Require SelectOp.
open CompCert.Coqlib CompCert.Compopts CompCert.AST CompCert.Integers CompCert.Floats CompCert.Op
  CompCert.Registers CompCert.ValueDomain CompCert.ValueAOp

/-! # Converting known values to constants -/

def Olea_ptr (addr : Op.addressing) : Op.operation :=
  if Archi.ptr64 then .Oleal addr else .Olea addr

-- Lean: Rocq's extraction `Parameter SelectOp.symbol_is_relocatable` is an explicit argument
-- (CONVENTIONS §4, as in `SelectOp.addrsymbol`); Constprop passes `SelectOp.symbol_is_relocatable`
-- (ADAPTATIONS X9).
def const_for_result (symbol_is_relocatable : AST.ident → Bool) (a : aval) : Option Op.operation :=
  match a with
  | .I n | .IU n => some (.Ointconst n)
  | .L n => if Archi.ptr64 then some (.Olongconst n) else none
  | .F n => if Compopts.generate_float_constants () then some (.Ofloatconst n) else none
  | .FS n => if Compopts.generate_float_constants () then some (.Osingleconst n) else none
  | .Ptr (.Gl id ofs) =>
      if symbol_is_relocatable id then
        if Ptrofs.eq ofs Ptrofs.zero then some (.Oindirectsymbol id) else none
      else
        some (Olea_ptr (.Aglobal id ofs))
  | .Ptr (.Stk ofs) => some (Olea_ptr (.Ainstack ofs))
  | _ => none

/-! # Operator strength reduction -/

/-- We now define auxiliary functions for strength reduction of
  operators and addressing modes: replacing an operator with a cheaper
  one if some of its arguments are statically known.  These are again
  large pattern-matchings expressed in indirect style. -/

def cond_strength_reduction (cond : Op.condition) (args : List Registers.reg) (values : List aval) :
    Op.condition × List Registers.reg :=
  match cond, args, values with
  | .Ccomp c, [_, r₂], [.I n₁, _] => (.Ccompimm (Integers.swap_comparison c) n₁, [r₂])
  | .Ccomp c, [r₁, _], [_, .I n₂] => (.Ccompimm c n₂, [r₁])
  | .Ccompu c, [_, r₂], [.I n₁, _] => (.Ccompuimm (Integers.swap_comparison c) n₁, [r₂])
  | .Ccompu c, [r₁, _], [_, .I n₂] => (.Ccompuimm c n₂, [r₁])
  | .Ccompl c, [_, r₂], [.L n₁, _] => (.Ccomplimm (Integers.swap_comparison c) n₁, [r₂])
  | .Ccompl c, [r₁, _], [_, .L n₂] => (.Ccomplimm c n₂, [r₁])
  | .Ccomplu c, [_, r₂], [.L n₁, _] => (.Ccompluimm (Integers.swap_comparison c) n₁, [r₂])
  | .Ccomplu c, [r₁, _], [_, .L n₂] => (.Ccompluimm c n₂, [r₁])
  | _, _, _ => (cond, args)

def make_cmp_base (c : Op.condition) (args : List Registers.reg) (values : List aval) :
    Op.operation × List Registers.reg :=
  let (c', args') := cond_strength_reduction c args values
  (.Ocmp c', args')

def make_cmp_imm_eq (c : Op.condition) (args : List Registers.reg) (values : List aval)
    (n : I32) (r : Registers.reg) (v : aval) : Op.operation × List Registers.reg :=
  if proj_sumbool (Int.eq_dec n Int.one) && vincl v (.Uns .Ptop 1) then (.Omove, [r])
  else if proj_sumbool (Int.eq_dec n Int.zero) && vincl v (.Uns .Ptop 1) then (.Oxorimm Int.one, [r])
  else make_cmp_base c args values

def make_cmp_imm_ne (c : Op.condition) (args : List Registers.reg) (values : List aval)
    (n : I32) (r : Registers.reg) (v : aval) : Op.operation × List Registers.reg :=
  if proj_sumbool (Int.eq_dec n Int.zero) && vincl v (.Uns .Ptop 1) then (.Omove, [r])
  else if proj_sumbool (Int.eq_dec n Int.one) && vincl v (.Uns .Ptop 1) then (.Oxorimm Int.one, [r])
  else make_cmp_base c args values

def make_cmp (c : Op.condition) (args : List Registers.reg) (values : List aval) :
    Op.operation × List Registers.reg :=
  match c, args, values with
  | .Ccompimm .Ceq n, [r], [v] => make_cmp_imm_eq c args values n r v
  | .Ccompimm .Cne n, [r], [v] => make_cmp_imm_ne c args values n r v
  | .Ccompuimm .Ceq n, [r], [v] => make_cmp_imm_eq c args values n r v
  | .Ccompuimm .Cne n, [r], [v] => make_cmp_imm_ne c args values n r v
  | _, _, _ => make_cmp_base c args values

def make_select (c : Op.condition) (ty : AST.typ) (r₁ r₂ : Registers.reg)
    (args : List Registers.reg) (values : List aval) : Op.operation × List Registers.reg :=
  match resolve_branch (ValueAOp.eval_static_condition c values) with
  | some b => (.Omove, [if b then r₁ else r₂])
  | none =>
      let (c', args') := cond_strength_reduction c args values
      (.Osel c' ty, r₁ :: r₂ :: args')

/-- For addressing modes, we need to distinguish
- reductions that produce pointers (i.e. that produce `Aglobal`, `Ainstack`, `Abased` and `Abasedscaled` addressing modes), which are valid only if the pointer size is right;
- other reductions (producing `Aindexed` or `Aindexed2` modes), which are valid independently of the pointer size. -/

def addr_strength_reduction_32_generic (addr : Op.addressing) (args : List Registers.reg)
    (values : List aval) : Op.addressing × List Registers.reg :=
  match addr, args, values with
  | .Aindexed2 ofs, [_, r₂], [.I n₁, _] => (.Aindexed (Wrd.signed n₁ + ofs), [r₂])
  | .Aindexed2 ofs, [r₁, _], [_, .I n₂] => (.Aindexed (Wrd.signed n₂ + ofs), [r₁])
  | .Aindexed2scaled sc ofs, [r₁, _], [_, .I n₂] =>
      (.Aindexed (Wrd.signed n₂ * sc + ofs), [r₁])
  | .Aindexed2scaled sc ofs, [_, r₂], [.I n₁, _] =>
      (.Ascaled sc (Wrd.signed n₁ + ofs), [r₂])
  | _, _, _ => (addr, args)

def addr_strength_reduction_32 (addr : Op.addressing) (args : List Registers.reg)
    (values : List aval) : Op.addressing × List Registers.reg :=
  if Archi.ptr64 then addr_strength_reduction_32_generic addr args values else
  match addr, args, values with
  | .Aindexed ofs, [_], [.Ptr (.Gl id n)] => (.Aglobal id (Ptrofs.add n (Ptrofs.repr ofs)), [])
  | .Aindexed ofs, [_], [.Ptr (.Stk n)] => (.Ainstack (Ptrofs.add n (Ptrofs.repr ofs)), [])
  | .Aindexed2 ofs, [_, _], [.Ptr (.Gl id n₁), .I n₂] =>
      (.Aglobal id (Ptrofs.add (Ptrofs.add n₁ (Ptrofs.of_int n₂)) (Ptrofs.repr ofs)), [])
  | .Aindexed2 ofs, [_, _], [.I n₁, .Ptr (.Gl id n₂)] =>
      (.Aglobal id (Ptrofs.add (Ptrofs.add n₂ (Ptrofs.of_int n₁)) (Ptrofs.repr ofs)), [])
  | .Aindexed2 ofs, [_, _], [.Ptr (.Stk n₁), .I n₂] =>
      (.Ainstack (Ptrofs.add (Ptrofs.add n₁ (Ptrofs.of_int n₂)) (Ptrofs.repr ofs)), [])
  | .Aindexed2 ofs, [_, _], [.I n₁, .Ptr (.Stk n₂)] =>
      (.Ainstack (Ptrofs.add (Ptrofs.add (Ptrofs.of_int n₁) n₂) (Ptrofs.repr ofs)), [])
  | .Aindexed2 ofs, [_, r₂], [.Ptr (.Gl id n), _] =>
      (.Abased id (Ptrofs.add n (Ptrofs.repr ofs)), [r₂])
  | .Aindexed2 ofs, [r₁, _], [_, .Ptr (.Gl id n)] =>
      (.Abased id (Ptrofs.add n (Ptrofs.repr ofs)), [r₁])
  | .Aindexed2scaled sc ofs, [_, _], [.Ptr (.Gl id n₁), .I n₂] =>
      (.Aglobal id (Ptrofs.add (Ptrofs.add n₁ (Ptrofs.of_int (Wrd.mul n₂ (Wrd.repr 32 sc)))) (Ptrofs.repr ofs)), [])
  | .Aindexed2scaled sc ofs, [_, r₂], [.Ptr (.Gl id n), _] =>
      (.Abasedscaled sc id (Ptrofs.add n (Ptrofs.repr ofs)), [r₂])
  | .Abased id ofs, [_], [.I n] => (.Aglobal id (Ptrofs.add ofs (Ptrofs.of_int n)), [])
  | .Abasedscaled sc id ofs, [_], [.I n] =>
      (.Aglobal id (Ptrofs.add ofs (Ptrofs.of_int (Wrd.mul n (Wrd.repr 32 sc)))), [])
  | _, _, _ => addr_strength_reduction_32_generic addr args values

def addr_strength_reduction_64_generic (addr : Op.addressing) (args : List Registers.reg)
    (values : List aval) : Op.addressing × List Registers.reg :=
  match addr, args, values with
  | .Aindexed2 ofs, [_, r₂], [.L n₁, _] => (.Aindexed (Wrd.signed n₁ + ofs), [r₂])
  | .Aindexed2 ofs, [r₁, _], [_, .L n₂] => (.Aindexed (Wrd.signed n₂ + ofs), [r₁])
  | .Aindexed2scaled sc ofs, [r₁, _], [_, .L n₂] =>
      (.Aindexed (Wrd.signed n₂ * sc + ofs), [r₁])
  | .Aindexed2scaled sc ofs, [_, r₂], [.L n₁, _] =>
      (.Ascaled sc (Wrd.signed n₁ + ofs), [r₂])
  | _, _, _ => (addr, args)

def addr_strength_reduction_64 (addr : Op.addressing) (args : List Registers.reg)
    (values : List aval) : Op.addressing × List Registers.reg :=
  if !Archi.ptr64 then addr_strength_reduction_64_generic addr args values else
  match addr, args, values with
  | .Aindexed ofs, [_], [.Ptr (.Gl id n)] => (.Aglobal id (Ptrofs.add n (Ptrofs.repr ofs)), [])
  | .Aindexed ofs, [_], [.Ptr (.Stk n)] => (.Ainstack (Ptrofs.add n (Ptrofs.repr ofs)), [])
  | .Aindexed2 ofs, [_, _], [.Ptr (.Gl id n₁), .L n₂] =>
      (.Aglobal id (Ptrofs.add (Ptrofs.add n₁ (Ptrofs.of_int64 n₂)) (Ptrofs.repr ofs)), [])
  | .Aindexed2 ofs, [_, _], [.L n₁, .Ptr (.Gl id n₂)] =>
      (.Aglobal id (Ptrofs.add (Ptrofs.add n₂ (Ptrofs.of_int64 n₁)) (Ptrofs.repr ofs)), [])
  | .Aindexed2 ofs, [_, _], [.Ptr (.Stk n₁), .L n₂] =>
      (.Ainstack (Ptrofs.add (Ptrofs.add n₁ (Ptrofs.of_int64 n₂)) (Ptrofs.repr ofs)), [])
  | .Aindexed2 ofs, [_, _], [.L n₁, .Ptr (.Stk n₂)] =>
      (.Ainstack (Ptrofs.add (Ptrofs.add (Ptrofs.of_int64 n₁) n₂) (Ptrofs.repr ofs)), [])
  | .Aindexed2scaled sc ofs, [_, _], [.Ptr (.Gl id n₁), .L n₂] =>
      (.Aglobal id (Ptrofs.add (Ptrofs.add n₁ (Ptrofs.of_int64 (Wrd.mul n₂ (Wrd.repr 64 sc)))) (Ptrofs.repr ofs)), [])
  | _, _, _ => addr_strength_reduction_64_generic addr args values

def addr_strength_reduction (addr : Op.addressing) (args : List Registers.reg) (values : List aval) :
    Op.addressing × List Registers.reg :=
  let answer := if Archi.ptr64 then addr_strength_reduction_64 addr args values
    else addr_strength_reduction_32 addr args values
  if Op.addressing_valid answer.1 then answer else (addr, args)

def make_addimm (n : Int.int) (r : Registers.reg) : Op.operation × List Registers.reg :=
  if Int.eq n Int.zero
  then (.Omove, [r])
  else (.Olea (.Aindexed (Int.signed n)), [r])

def make_shlimm (n : Int.int) (r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  if Int.eq n Int.zero then (.Omove, [r₁])
  else if Int.ltu n Int.iwordsize then (.Oshlimm n, [r₁])
  else (.Oshl, [r₁, r₂])

def make_shrimm (n : Int.int) (r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  if Int.eq n Int.zero then (.Omove, [r₁])
  else if Int.ltu n Int.iwordsize then (.Oshrimm n, [r₁])
  else (.Oshr, [r₁, r₂])

def make_shruimm (n : Int.int) (r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  if Int.eq n Int.zero then (.Omove, [r₁])
  else if Int.ltu n Int.iwordsize then (.Oshruimm n, [r₁])
  else (.Oshru, [r₁, r₂])

def make_mulimm (n : Int.int) (r : Registers.reg) : Op.operation × List Registers.reg :=
  if Int.eq n Int.zero then
    (.Ointconst Int.zero, [])
  else if Int.eq n Int.one then
    (.Omove, [r])
  else
    match Int.is_power2 n with
    | some l => (.Oshlimm l, [r])
    | none => (.Omulimm n, [r])

def make_andimm (n : Int.int) (r : Registers.reg) (a : aval) : Op.operation × List Registers.reg :=
  if Int.eq n Int.zero then (.Ointconst Int.zero, [])
  else if Int.eq n Int.mone then (.Omove, [r])
  else if match a with | .Uns _ m => Int.eq (Int.zero_ext m (Int.not n)) Int.zero
                       | _ => false
  then (.Omove, [r])
  else (.Oandimm n, [r])

def make_orimm (n : Int.int) (r : Registers.reg) : Op.operation × List Registers.reg :=
  if Int.eq n Int.zero then (.Omove, [r])
  else if Int.eq n Int.mone then (.Ointconst Int.mone, [])
  else (.Oorimm n, [r])

def make_xorimm (n : Int.int) (r : Registers.reg) : Op.operation × List Registers.reg :=
  if Int.eq n Int.zero then (.Omove, [r])
  else if Int.eq n Int.mone then (.Onot, [r])
  else (.Oxorimm n, [r])

def make_divimm (n : Int.int) (r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  if Int.eq n Int.one then
    (.Omove, [r₁])
  else
    match Int.is_power2 n with
    | some l => if Int.ltu l (Int.repr 31)
                then (.Oshrximm l, [r₁])
                else (.Odiv, [r₁, r₂])
    | none   => (.Odiv, [r₁, r₂])

def make_divuimm (n : Int.int) (r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  if Int.eq n Int.one then
    (.Omove, [r₁])
  else
    match Int.is_power2 n with
    | some l => (.Oshruimm l, [r₁])
    | none   => (.Odivu, [r₁, r₂])

def make_moduimm (n : Int.int) (r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  match Int.is_power2 n with
  | some _ => (.Oandimm (Int.sub n Int.one), [r₁])
  | none   => (.Omodu, [r₁, r₂])

def make_addlimm (n : Int64.int) (r : Registers.reg) : Op.operation × List Registers.reg :=
  if Int64.eq n Int64.zero
  then (.Omove, [r])
  else (.Oleal (.Aindexed (Int64.signed n)), [r])

def make_shllimm (n : Int.int) (r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  if Int.eq n Int.zero then (.Omove, [r₁])
  else if Int.ltu n Int64.iwordsize' then (.Oshllimm n, [r₁])
  else (.Oshll, [r₁, r₂])

def make_shrlimm (n : Int.int) (r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  if Int.eq n Int.zero then (.Omove, [r₁])
  else if Int.ltu n Int64.iwordsize' then (.Oshrlimm n, [r₁])
  else (.Oshrl, [r₁, r₂])

def make_shrluimm (n : Int.int) (r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  if Int.eq n Int.zero then (.Omove, [r₁])
  else if Int.ltu n Int64.iwordsize' then (.Oshrluimm n, [r₁])
  else (.Oshrlu, [r₁, r₂])

def make_mullimm (n : Int64.int) (r : Registers.reg) : Op.operation × List Registers.reg :=
  if Int64.eq n Int64.zero then
    (.Olongconst Int64.zero, [])
  else if Int64.eq n Int64.one then
    (.Omove, [r])
  else
    match Int64.is_power2' n with
    | some l => (.Oshllimm l, [r])
    | none => (.Omullimm n, [r])

-- Lean: Rocq's unused argument `a` is kept (Rocq's signature).
set_option linter.unusedVariables false in
def make_andlimm (n : Int64.int) (r : Registers.reg) (a : aval) : Op.operation × List Registers.reg :=
  if Int64.eq n Int64.zero then (.Olongconst Int64.zero, [])
  else if Int64.eq n Int64.mone then (.Omove, [r])
  else (.Oandlimm n, [r])

def make_orlimm (n : Int64.int) (r : Registers.reg) : Op.operation × List Registers.reg :=
  if Int64.eq n Int64.zero then (.Omove, [r])
  else if Int64.eq n Int64.mone then (.Olongconst Int64.mone, [])
  else (.Oorlimm n, [r])

def make_xorlimm (n : Int64.int) (r : Registers.reg) : Op.operation × List Registers.reg :=
  if Int64.eq n Int64.zero then (.Omove, [r])
  else if Int64.eq n Int64.mone then (.Onotl, [r])
  else (.Oxorlimm n, [r])

def make_divlimm (n : Int64.int) (r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  match Int64.is_power2' n with
  | some l => if Int.ltu l (Int.repr 63)
              then (.Oshrxlimm l, [r₁])
              else (.Odivl, [r₁, r₂])
  | none   => (.Odivl, [r₁, r₂])

def make_divluimm (n : Int64.int) (r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  match Int64.is_power2' n with
  | some l => (.Oshrluimm l, [r₁])
  | none   => (.Odivlu, [r₁, r₂])

def make_modluimm (n : Int64.int) (r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  match Int64.is_power2 n with
  | some _ => (.Oandlimm (Int64.sub n Int64.one), [r₁])
  | none   => (.Omodlu, [r₁, r₂])

def make_mulfimm (n : Floats.float) (r r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  if n = Float.of_int (Int.repr 2)
  then (.Oaddf, [r, r])
  else (.Omulf, [r₁, r₂])

def make_mulfsimm (n : Floats.float32) (r r₁ r₂ : Registers.reg) : Op.operation × List Registers.reg :=
  if n = Float32.of_int (Int.repr 2)
  then (.Oaddfs, [r, r])
  else (.Omulfs, [r₁, r₂])

def make_cast8signed (r : Registers.reg) (a : aval) : Op.operation × List Registers.reg :=
  if vincl a (.Sgn .Ptop 8) then (.Omove, [r]) else (.Ocast8signed, [r])

def make_cast8unsigned (r : Registers.reg) (a : aval) : Op.operation × List Registers.reg :=
  if vincl a (.Uns .Ptop 8) then (.Omove, [r]) else (.Ocast8unsigned, [r])

def make_cast16signed (r : Registers.reg) (a : aval) : Op.operation × List Registers.reg :=
  if vincl a (.Sgn .Ptop 16) then (.Omove, [r]) else (.Ocast16signed, [r])

def make_cast16unsigned (r : Registers.reg) (a : aval) : Op.operation × List Registers.reg :=
  if vincl a (.Uns .Ptop 16) then (.Omove, [r]) else (.Ocast16unsigned, [r])

def op_strength_reduction (op : Op.operation) (args : List Registers.reg) (values : List aval) :
    Op.operation × List Registers.reg :=
  match op, args, values with
  | .Ocast8signed, [r], [v] => make_cast8signed r v
  | .Ocast8unsigned, [r], [v] => make_cast8unsigned r v
  | .Ocast16signed, [r], [v] => make_cast16signed r v
  | .Ocast16unsigned, [r], [v] => make_cast16unsigned r v
  | .Osub, [r₁, _], [_, .I n] => make_addimm (Int.neg n) r₁
  | .Omul, [_, r₂], [.I n, _] => make_mulimm n r₂
  | .Omul, [r₁, _], [_, .I n] => make_mulimm n r₁
  | .Odiv, [r₁, r₂], [_, .I n] => make_divimm n r₁ r₂
  | .Odivu, [r₁, r₂], [_, .I n] => make_divuimm n r₁ r₂
  | .Omodu, [r₁, r₂], [_, .I n] => make_moduimm n r₁ r₂
  | .Oand, [_, r₂], [.I n, v] => make_andimm n r₂ v
  | .Oand, [r₁, _], [v, .I n] => make_andimm n r₁ v
  | .Oandimm n, [r], [v] => make_andimm n r v
  | .Oor, [_, r₂], [.I n, _] => make_orimm n r₂
  | .Oor, [r₁, _], [_, .I n] => make_orimm n r₁
  | .Oxor, [_, r₂], [.I n, _] => make_xorimm n r₂
  | .Oxor, [r₁, _], [_, .I n] => make_xorimm n r₁
  | .Oshl, [r₁, r₂], [_, .I n] => make_shlimm n r₁ r₂
  | .Oshr, [r₁, r₂], [_, .I n] => make_shrimm n r₁ r₂
  | .Oshru, [r₁, r₂], [_, .I n] => make_shruimm n r₁ r₂
  | .Olea addr, _, _ =>
      let (addr', args') := addr_strength_reduction_32 addr args values
      (.Olea addr', args')
  | .Osubl, [r₁, _], [_, .L n] => make_addlimm (Int64.neg n) r₁
  | .Omull, [_, r₂], [.L n, _] => make_mullimm n r₂
  | .Omull, [r₁, _], [_, .L n] => make_mullimm n r₁
  | .Odivl, [r₁, r₂], [_, .L n] => make_divlimm n r₁ r₂
  | .Odivlu, [r₁, r₂], [_, .L n] => make_divluimm n r₁ r₂
  | .Omodlu, [r₁, r₂], [_, .L n] => make_modluimm n r₁ r₂
  | .Oandl, [_, r₂], [.L n, v] => make_andlimm n r₂ v
  | .Oandl, [r₁, _], [v, .L n] => make_andlimm n r₁ v
  | .Oandlimm n, [r], [v] => make_andlimm n r v
  | .Oorl, [_, r₂], [.L n, _] => make_orlimm n r₂
  | .Oorl, [r₁, _], [_, .L n] => make_orlimm n r₁
  | .Oxorl, [_, r₂], [.L n, _] => make_xorlimm n r₂
  | .Oxorl, [r₁, _], [_, .L n] => make_xorlimm n r₁
  | .Oshll, [r₁, r₂], [_, .I n] => make_shllimm n r₁ r₂
  | .Oshrl, [r₁, r₂], [_, .I n] => make_shrlimm n r₁ r₂
  | .Oshrlu, [r₁, r₂], [_, .I n] => make_shrluimm n r₁ r₂
  | .Oleal addr, _, _ =>
      let (addr', args') := addr_strength_reduction_64 addr args values
      (.Oleal addr', args')
  | .Ocmp c, _, _ => make_cmp c args values
  | .Osel c ty, r₁ :: r₂ :: args', _ :: _ :: values' => make_select c ty r₁ r₂ args' values'
  | .Omulf, [r₁, r₂], [_, .F n] => make_mulfimm n r₁ r₁ r₂
  | .Omulf, [r₁, r₂], [.F n, _] => make_mulfimm n r₂ r₁ r₂
  | .Omulfs, [r₁, r₂], [_, .FS n] => make_mulfsimm n r₁ r₁ r₂
  | .Omulfs, [r₁, r₂], [.FS n, _] => make_mulfsimm n r₂ r₁ r₂
  | _, _, _ => (op, args)

end CompCert.ConstpropOp

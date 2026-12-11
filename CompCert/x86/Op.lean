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
import CompCert.lib.Integers
import CompCert.common.Values
import CompCert.common.Globalenvs
import CompCert.common.Events
import CompCert.x86_64.Archi

-- Lean port of CompCert 3.17 x86/Op.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Op

/-! Operators and addressing modes.  The abstract syntax and dynamic
  semantics for the CminorSel, RTL, LTL and Mach languages depend on the
  following types, defined in this library:
- `condition`:  boolean conditions for conditional branches;
- `operation`: arithmetic and logical operations;
- `addressing`: addressing modes for load and store operations.

  These types are X86-64-specific and correspond roughly to what the
  processor can compute in one instruction.  In other terms, these
  types reflect the state of the program after instruction selection.
  For a processor-independent set of operations, see the abstract
  syntax and dynamic semantics of the Cminor language. -/

-- Rocq: Require Import BoolEqual.
-- Rocq: Require Import Coqlib.
-- Rocq: Require Import AST.
-- Rocq: Require Import Integers.
-- Rocq: Require Import Floats.
-- Rocq: Require Import Values.
-- Rocq: Require Import Memory.
-- Rocq: Require Import Globalenvs.
-- Rocq: Require Import Events.

open CompCert.Coqlib CompCert.AST CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Globalenvs CompCert.Events
open CompCert.AST.typ (Tint Tfloat Tlong Tsingle Tany32 Tany64)

-- Rocq: Set Implicit Arguments.

/-- Conditions (boolean-valued operators). -/

inductive condition : Type where
  /-- signed integer comparison -/
  | Ccomp (c : comparison)
  /-- unsigned integer comparison -/
  | Ccompu (c : comparison)
  /-- signed integer comparison with a constant -/
  | Ccompimm (c : comparison) (n : I32)
  /-- unsigned integer comparison with a constant -/
  | Ccompuimm (c : comparison) (n : I32)
  /-- signed 64-bit integer comparison -/
  | Ccompl (c : comparison)
  /-- unsigned 64-bit integer comparison -/
  | Ccomplu (c : comparison)
  /-- signed 64-bit integer comparison with a constant -/
  | Ccomplimm (c : comparison) (n : I64)
  /-- unsigned 64-bit integer comparison with a constant -/
  | Ccompluimm (c : comparison) (n : I64)
  /-- 64-bit floating-point comparison -/
  | Ccompf (c : comparison)
  /-- negation of a floating-point comparison -/
  | Cnotcompf (c : comparison)
  /-- 32-bit floating-point comparison -/
  | Ccompfs (c : comparison)
  /-- negation of a floating-point comparison -/
  | Cnotcompfs (c : comparison)
  /-- test `(arg & constant) == 0` -/
  | Cmaskzero (n : I32)
  /-- test `(arg & constant) != 0` -/
  | Cmasknotzero (n : I32)
  deriving Repr, DecidableEq, Inhabited
export condition (Ccomp Ccompu Ccompimm Ccompuimm Ccompl Ccomplu Ccomplimm Ccompluimm Ccompf
  Cnotcompf Ccompfs Cnotcompfs Cmaskzero Cmasknotzero)

/-- Addressing modes.  `r1`, `r2`, etc, are the arguments to the
  addressing. -/

inductive addressing : Type where
  /-- Address is `r1 + offset` -/
  | Aindexed : Int → addressing
  /-- Address is `r1 + r2 + offset` -/
  | Aindexed2 : Int → addressing
  /-- Address is `r1 * scale + offset` -/
  | Ascaled : Int → Int → addressing
  /-- Address is `r1 + r2 * scale + offset` -/
  | Aindexed2scaled : Int → Int → addressing
  /-- Address is `symbol + offset` -/
  | Aglobal : AST.ident → Ptrofs → addressing
  /-- Address is `symbol + offset + r1` -/
  | Abased : AST.ident → Ptrofs → addressing
  /-- Address is `symbol + offset + r1 * scale` -/
  | Abasedscaled : Int → AST.ident → Ptrofs → addressing
  /-- Address is `stack_pointer + offset` -/
  | Ainstack : Ptrofs → addressing
  deriving Repr, DecidableEq, Inhabited
export addressing (Aindexed Aindexed2 Ascaled Aindexed2scaled Aglobal Abased Abasedscaled Ainstack)

/-- Arithmetic and logical operations.  In the descriptions, `rd` is the
  result of the operation and `r1`, `r2`, etc, are the arguments. -/

inductive operation : Type where
  /-- `rd = r1` -/
  | Omove
  /-- `rd` is set to the given integer constant -/
  | Ointconst (n : I32)
  /-- `rd` is set to the given integer constant -/
  | Olongconst (n : I64)
  /-- `rd` is set to the given float constant -/
  | Ofloatconst (n : CFloat)
  /-- `rd` is set to the given float constant -/
  | Osingleconst (n : CFloat32)
  /-- `rd` is set to the address of the symbol -/
  | Oindirectsymbol (id : AST.ident)
  -- 32-bit integer arithmetic:
  /-- `rd` is 8-bit sign extension of `r1` -/
  | Ocast8signed
  /-- `rd` is 8-bit zero extension of `r1` -/
  | Ocast8unsigned
  /-- `rd` is 16-bit sign extension of `r1` -/
  | Ocast16signed
  /-- `rd` is 16-bit zero extension of `r1` -/
  | Ocast16unsigned
  /-- `rd = - r1` -/
  | Oneg
  /-- `rd = r1 - r2` -/
  | Osub
  /-- `rd = r1 * r2` -/
  | Omul
  /-- `rd = r1 * n` -/
  | Omulimm (n : I32)
  /-- `rd = high part of r1 * r2, signed` -/
  | Omulhs
  /-- `rd = high part of r1 * r2, unsigned` -/
  | Omulhu
  /-- `rd = r1 / r2` (signed) -/
  | Odiv
  /-- `rd = r1 / r2` (unsigned) -/
  | Odivu
  /-- `rd = r1 % r2` (signed) -/
  | Omod
  /-- `rd = r1 % r2` (unsigned) -/
  | Omodu
  /-- `rd = r1 & r2` -/
  | Oand
  /-- `rd = r1 & n` -/
  | Oandimm (n : I32)
  /-- `rd = r1 | r2` -/
  | Oor
  /-- `rd = r1 | n` -/
  | Oorimm (n : I32)
  /-- `rd = r1 ^ r2` -/
  | Oxor
  /-- `rd = r1 ^ n` -/
  | Oxorimm (n : I32)
  /-- `rd = ~r1` -/
  | Onot
  /-- `rd = r1 << r2` -/
  | Oshl
  /-- `rd = r1 << n` -/
  | Oshlimm (n : I32)
  /-- `rd = r1 >> r2` (signed) -/
  | Oshr
  /-- `rd = r1 >> n` (signed) -/
  | Oshrimm (n : I32)
  /-- `rd = r1 / 2^n` (signed) -/
  | Oshrximm (n : I32)
  /-- `rd = r1 >> r2` (unsigned) -/
  | Oshru
  /-- `rd = r1 >> n` (unsigned) -/
  | Oshruimm (n : I32)
  /-- rotate right immediate -/
  | Ororimm (n : I32)
  /-- `rd = r1 << n | r2 >> (32-n)` -/
  | Oshldimm (n : I32)
  /-- effective address -/
  | Olea (a : addressing)
  -- 64-bit integer arithmetic:
  /-- `rd = r1 << 32 | r2` -/
  | Omakelong
  /-- `rd = low-word(r1)` -/
  | Olowlong
  /-- `rd = high-word(r1)` -/
  | Ohighlong
  /-- `rd` is 32-bit sign extension of `r1` -/
  | Ocast32signed
  /-- `rd` is 32-bit zero extension of `r1` -/
  | Ocast32unsigned
  /-- `rd = - r1` -/
  | Onegl
  /-- `rd = r1 + n` -/
  | Oaddlimm (n : I64)
  /-- `rd = r1 - r2` -/
  | Osubl
  /-- `rd = r1 * r2` -/
  | Omull
  /-- `rd = r1 * n` -/
  | Omullimm (n : I64)
  /-- `rd = high part of r1 * r2, signed` -/
  | Omullhs
  /-- `rd = high part of r1 * r2, unsigned` -/
  | Omullhu
  /-- `rd = r1 / r2` (signed) -/
  | Odivl
  /-- `rd = r1 / r2` (unsigned) -/
  | Odivlu
  /-- `rd = r1 % r2` (signed) -/
  | Omodl
  /-- `rd = r1 % r2` (unsigned) -/
  | Omodlu
  /-- `rd = r1 & r2` -/
  | Oandl
  /-- `rd = r1 & n` -/
  | Oandlimm (n : I64)
  /-- `rd = r1 | r2` -/
  | Oorl
  /-- `rd = r1 | n` -/
  | Oorlimm (n : I64)
  /-- `rd = r1 ^ r2` -/
  | Oxorl
  /-- `rd = r1 ^ n` -/
  | Oxorlimm (n : I64)
  /-- `rd = ~r1` -/
  | Onotl
  /-- `rd = r1 << r2` -/
  | Oshll
  /-- `rd = r1 << n` -/
  | Oshllimm (n : I32)
  /-- `rd = r1 >> r2` (signed) -/
  | Oshrl
  /-- `rd = r1 >> n` (signed) -/
  | Oshrlimm (n : I32)
  /-- `rd = r1 / 2^n` (signed) -/
  | Oshrxlimm (n : I32)
  /-- `rd = r1 >> r2` (unsigned) -/
  | Oshrlu
  /-- `rd = r1 >> n` (unsigned) -/
  | Oshrluimm (n : I32)
  /-- rotate right immediate -/
  | Ororlimm (n : I32)
  /-- effective address -/
  | Oleal (a : addressing)
  -- Floating-point arithmetic:
  /-- `rd = - r1` -/
  | Onegf
  /-- `rd = abs(r1)` -/
  | Oabsf
  /-- `rd = r1 + r2` -/
  | Oaddf
  /-- `rd = r1 - r2` -/
  | Osubf
  /-- `rd = r1 * r2` -/
  | Omulf
  /-- `rd = r1 / r2` -/
  | Odivf
  /-- `rd = max(r1,r2)` -/
  | Omaxf
  /-- `rd = min(r1,r2)` -/
  | Ominf
  /-- `rd = - r1` -/
  | Onegfs
  /-- `rd = abs(r1)` -/
  | Oabsfs
  /-- `rd = r1 + r2` -/
  | Oaddfs
  /-- `rd = r1 - r2` -/
  | Osubfs
  /-- `rd = r1 * r2` -/
  | Omulfs
  /-- `rd = r1 / r2` -/
  | Odivfs
  /-- `rd` is `r1` truncated to single-precision float -/
  | Osingleoffloat
  /-- `rd` is `r1` extended to double-precision float -/
  | Ofloatofsingle
  -- Conversions between int and float:
  /-- `rd = signed_int_of_float64(r1)` -/
  | Ointoffloat
  /-- `rd = float64_of_signed_int(r1)` -/
  | Ofloatofint
  /-- `rd = signed_int_of_float32(r1)` -/
  | Ointofsingle
  /-- `rd = float32_of_signed_int(r1)` -/
  | Osingleofint
  /-- `rd = signed_long_of_float64(r1)` -/
  | Olongoffloat
  /-- `rd = float64_of_signed_long(r1)` -/
  | Ofloatoflong
  /-- `rd = signed_long_of_float32(r1)` -/
  | Olongofsingle
  /-- `rd = float32_of_signed_long(r1)` -/
  | Osingleoflong
  -- Boolean tests:
  /-- `rd = 1` if condition holds, `rd = 0` otherwise. -/
  | Ocmp (cond : condition)
  | Osel : condition → AST.typ → operation
  deriving Repr, DecidableEq, Inhabited
export operation (Omove Ointconst Olongconst Ofloatconst Osingleconst Oindirectsymbol Ocast8signed
  Ocast8unsigned Ocast16signed Ocast16unsigned Oneg Osub Omul Omulimm Omulhs Omulhu Odiv Odivu Omod
  Omodu Oand Oandimm Oor Oorimm Oxor Oxorimm Onot Oshl Oshlimm Oshr Oshrimm Oshrximm Oshru Oshruimm
  Ororimm Oshldimm Olea Omakelong Olowlong Ohighlong Ocast32signed Ocast32unsigned Onegl Oaddlimm
  Osubl Omull Omullimm Omullhs Omullhu Odivl Odivlu Omodl Omodlu Oandl Oandlimm Oorl Oorlimm Oxorl
  Oxorlimm Onotl Oshll Oshllimm Oshrl Oshrlimm Oshrxlimm Oshrlu Oshrluimm Ororlimm Oleal Onegf Oabsf
  Oaddf Osubf Omulf Odivf Omaxf Ominf Onegfs Oabsfs Oaddfs Osubfs Omulfs Odivfs Osingleoffloat
  Ofloatofsingle Ointoffloat Ofloatofint Ointofsingle Osingleofint Olongoffloat Ofloatoflong
  Olongofsingle Osingleoflong Ocmp Osel)

/-- Comparison functions (used in modules `CSE` and `Allocation`). -/

abbrev eq_condition : ∀ (x y : condition), Decidable (x = y) := instDecidableEqCondition

abbrev eq_addressing : ∀ (x y : addressing), Decidable (x = y) := instDecidableEqAddressing

-- Lean: Rocq builds the Boolean equality with the `boolean_equality` tactic; here it is the
-- derived decision procedure, as a Boolean.
def beq_operation (x y : operation) : Bool := decide (x = y)

abbrev eq_operation : ∀ (x y : operation), Decidable (x = y) := instDecidableEqOperation

-- Rocq: Global Opaque eq_condition eq_addressing eq_operation.

/-- Helper function for floating point maximum and minimum operation -/

def float_max (f1 f2 : CFloat) : CFloat :=
  match Float.compare f1 f2 with
  | some .gt => f1
  | some .eq | some .lt | none => f2

def maxf (v1 v2 : val) : val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (float_max f1 f2)
  | _, _ => Vundef

def float_min (f1 f2 : CFloat) : CFloat :=
  match Float.compare f1 f2 with
  | some .lt => f1
  | some .eq | some .gt | none => f2

def minf (v1 v2 : val) : val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (float_min f1 f2)
  | _, _ => Vundef

/-- In addressing modes, offsets are 32-bit signed integers, even in
    64-bit mode.  The following function checks that an addressing
    mode is valid, i.e. that the offsets are in range.
    The check always succeeds in 32-bit mode because offsets are
    always 32-bit integers and are normalized as 32-bit signed integers
    during code generation (see `Asmgen.normalize_addrmode_32`).

    Moreover, in 64-bit mode, we use RIP-relative addressing for
    access to globals.  (This is the "small code model" from the
    x86_64 ELF ABI.)  Thus, for addressing global variables,
    the offset from the variable plus the RIP-relative offset
    must fit in 32 bits.  The "small code model" guarantees that
    this will fit if the offset is between `-2^24` and `2^24-1`,
    under the assumption that no global variable is bigger than
    `2^24` bytes. -/

def offset_in_range (n : Int) : Bool :=
  decide (Int.min_signed ≤ n) && decide (n ≤ Int.max_signed)

def ptroffset_min : Int := -16777216  -- `-2^24`

def ptroffset_max : Int := 16777215  -- `2^24 - 1`

def ptroffset_in_range (n : Ptrofs) : Bool :=
  let n := Ptrofs.signed n; decide (ptroffset_min ≤ n) && decide (n ≤ ptroffset_max)

def addressing_valid (a : addressing) : Bool :=
  if Archi.ptr64 then
    match a with
    | Aindexed n => offset_in_range n
    | Aindexed2 n => offset_in_range n
    | Ascaled _ ofs => offset_in_range ofs
    | Aindexed2scaled _ ofs => offset_in_range ofs
    | Aglobal _ ofs => ptroffset_in_range ofs
    | Abased _ ofs => ptroffset_in_range ofs
    | Abasedscaled _ _ ofs => ptroffset_in_range ofs
    | Ainstack ofs => offset_in_range (Ptrofs.signed ofs)
  else true

/-! # Evaluation functions -/

/-- Evaluation of conditions, operators and addressing modes applied
  to lists of values.  Return `None` when the computation can trigger an
  error, e.g. integer division by zero.  `eval_condition` returns a boolean,
  `eval_operation` and `eval_addressing` return a value. -/

def eval_condition (cond : condition) (vl : List val) (m : Mem.mem) : Option Bool :=
  match cond, vl with
  | Ccomp c, [v1, v2] => Val.cmp_bool c v1 v2
  | Ccompu c, [v1, v2] => Val.cmpu_bool (Mem.valid_pointer m) c v1 v2
  | Ccompimm c n, [v1] => Val.cmp_bool c v1 (Vint n)
  | Ccompuimm c n, [v1] => Val.cmpu_bool (Mem.valid_pointer m) c v1 (Vint n)
  | Ccompl c, [v1, v2] => Val.cmpl_bool c v1 v2
  | Ccomplu c, [v1, v2] => Val.cmplu_bool (Mem.valid_pointer m) c v1 v2
  | Ccomplimm c n, [v1] => Val.cmpl_bool c v1 (Vlong n)
  | Ccompluimm c n, [v1] => Val.cmplu_bool (Mem.valid_pointer m) c v1 (Vlong n)
  | Ccompf c, [v1, v2] => Val.cmpf_bool c v1 v2
  | Cnotcompf c, [v1, v2] => option_map not (Val.cmpf_bool c v1 v2)
  | Ccompfs c, [v1, v2] => Val.cmpfs_bool c v1 v2
  | Cnotcompfs c, [v1, v2] => option_map not (Val.cmpfs_bool c v1 v2)
  | Cmaskzero n, [v1] => Val.maskzero_bool v1 n
  | Cmasknotzero n, [v1] => option_map not (Val.maskzero_bool v1 n)
  | _, _ => none

def eval_addressing32 {F V : Type} (genv : Globalenvs.Genv.t F V) (sp : val)
    (addr : addressing) (vl : List val) : Option val :=
  match addr, vl with
  | Aindexed n, [v1] =>
      some (Val.add v1 (Vint (Int.repr n)))
  | Aindexed2 n, [v1, v2] =>
      some (Val.add (Val.add v1 v2) (Vint (Int.repr n)))
  | Ascaled sc ofs, [v1] =>
      some (Val.add (Val.mul v1 (Vint (Int.repr sc))) (Vint (Int.repr ofs)))
  | Aindexed2scaled sc ofs, [v1, v2] =>
      some (Val.add v1 (Val.add (Val.mul v2 (Vint (Int.repr sc))) (Vint (Int.repr ofs))))
  | Aglobal s ofs, [] =>
      if Archi.ptr64 then none else some (Globalenvs.Genv.symbol_address genv s ofs)
  | Abased s ofs, [v1] =>
      if Archi.ptr64 then none else some (Val.add (Globalenvs.Genv.symbol_address genv s ofs) v1)
  | Abasedscaled sc s ofs, [v1] =>
      if Archi.ptr64 then none
      else some (Val.add (Globalenvs.Genv.symbol_address genv s ofs) (Val.mul v1 (Vint (Int.repr sc))))
  | Ainstack ofs, [] =>
      if Archi.ptr64 then none else some (Val.offset_ptr sp ofs)
  | _, _ => none

def eval_addressing64 {F V : Type} (genv : Globalenvs.Genv.t F V) (sp : val)
    (addr : addressing) (vl : List val) : Option val :=
  match addr, vl with
  | Aindexed n, [v1] =>
      some (Val.addl v1 (Vlong (Int64.repr n)))
  | Aindexed2 n, [v1, v2] =>
      some (Val.addl (Val.addl v1 v2) (Vlong (Int64.repr n)))
  | Ascaled sc ofs, [v1] =>
      some (Val.addl (Val.mull v1 (Vlong (Int64.repr sc))) (Vlong (Int64.repr ofs)))
  | Aindexed2scaled sc ofs, [v1, v2] =>
      some (Val.addl v1 (Val.addl (Val.mull v2 (Vlong (Int64.repr sc))) (Vlong (Int64.repr ofs))))
  | Aglobal s ofs, [] =>
      if Archi.ptr64 then some (Globalenvs.Genv.symbol_address genv s ofs) else none
  | Ainstack ofs, [] =>
      if Archi.ptr64 then some (Val.offset_ptr sp ofs) else none
  | _, _ => none

def eval_addressing {F V : Type} (genv : Globalenvs.Genv.t F V) (sp : val)
    (addr : addressing) (vl : List val) : Option val :=
  if Archi.ptr64
  then eval_addressing64 genv sp addr vl
  else eval_addressing32 genv sp addr vl

-- Lean: Rocq's `match op, vl with ... | _, _ => None` is written as a match on the operator,
-- then on the argument list (the same function, ADAPTATIONS.md V2): Lean cannot generate the
-- equation lemmas of the two-column match with a final wildcard (timeout).
def eval_operation {F V : Type} (genv : Globalenvs.Genv.t F V) (sp : val)
    (op : operation) (vl : List val) (m : Mem.mem) : Option val :=
  match op with
  | Omove => match vl with | [v1] => some v1 | _ => none
  | Ointconst n => match vl with | [] => some (Vint n) | _ => none
  | Olongconst n => match vl with | [] => some (Vlong n) | _ => none
  | Ofloatconst n => match vl with | [] => some (Vfloat n) | _ => none
  | Osingleconst n => match vl with | [] => some (Vsingle n) | _ => none
  | Oindirectsymbol id => match vl with
    | [] => some (Globalenvs.Genv.symbol_address genv id Ptrofs.zero)
    | _ => none
  | Ocast8signed => match vl with | [v1] => some (Val.sign_ext 8 v1) | _ => none
  | Ocast8unsigned => match vl with | [v1] => some (Val.zero_ext 8 v1) | _ => none
  | Ocast16signed => match vl with | [v1] => some (Val.sign_ext 16 v1) | _ => none
  | Ocast16unsigned => match vl with | [v1] => some (Val.zero_ext 16 v1) | _ => none
  | Oneg => match vl with | [v1] => some (Val.neg v1) | _ => none
  | Osub => match vl with | [v1, v2] => some (Val.sub v1 v2) | _ => none
  | Omul => match vl with | [v1, v2] => some (Val.mul v1 v2) | _ => none
  | Omulimm n => match vl with | [v1] => some (Val.mul v1 (Vint n)) | _ => none
  | Omulhs => match vl with | [v1, v2] => some (Val.mulhs v1 v2) | _ => none
  | Omulhu => match vl with | [v1, v2] => some (Val.mulhu v1 v2) | _ => none
  | Odiv => match vl with | [v1, v2] => Val.divs v1 v2 | _ => none
  | Odivu => match vl with | [v1, v2] => Val.divu v1 v2 | _ => none
  | Omod => match vl with | [v1, v2] => Val.mods v1 v2 | _ => none
  | Omodu => match vl with | [v1, v2] => Val.modu v1 v2 | _ => none
  | Oand => match vl with | [v1, v2] => some (Val.and v1 v2) | _ => none
  | Oandimm n => match vl with | [v1] => some (Val.and v1 (Vint n)) | _ => none
  | Oor => match vl with | [v1, v2] => some (Val.or v1 v2) | _ => none
  | Oorimm n => match vl with | [v1] => some (Val.or v1 (Vint n)) | _ => none
  | Oxor => match vl with | [v1, v2] => some (Val.xor v1 v2) | _ => none
  | Oxorimm n => match vl with | [v1] => some (Val.xor v1 (Vint n)) | _ => none
  | Onot => match vl with | [v1] => some (Val.notint v1) | _ => none
  | Oshl => match vl with | [v1, v2] => some (Val.shl v1 v2) | _ => none
  | Oshlimm n => match vl with | [v1] => some (Val.shl v1 (Vint n)) | _ => none
  | Oshr => match vl with | [v1, v2] => some (Val.shr v1 v2) | _ => none
  | Oshrimm n => match vl with | [v1] => some (Val.shr v1 (Vint n)) | _ => none
  | Oshrximm n => match vl with | [v1] => Val.shrx v1 (Vint n) | _ => none
  | Oshru => match vl with | [v1, v2] => some (Val.shru v1 v2) | _ => none
  | Oshruimm n => match vl with | [v1] => some (Val.shru v1 (Vint n)) | _ => none
  | Ororimm n => match vl with | [v1] => some (Val.ror v1 (Vint n)) | _ => none
  | Oshldimm n => match vl with
    | [v1, v2] => some (Val.or (Val.shl v1 (Vint n)) (Val.shru v2 (Vint (Int.sub Int.iwordsize n))))
    | _ => none
  | Olea addr => eval_addressing32 genv sp addr vl
  | Omakelong => match vl with | [v1, v2] => some (Val.longofwords v1 v2) | _ => none
  | Olowlong => match vl with | [v1] => some (Val.loword v1) | _ => none
  | Ohighlong => match vl with | [v1] => some (Val.hiword v1) | _ => none
  | Ocast32signed => match vl with | [v1] => some (Val.longofint v1) | _ => none
  | Ocast32unsigned => match vl with | [v1] => some (Val.longofintu v1) | _ => none
  | Onegl => match vl with | [v1] => some (Val.negl v1) | _ => none
  | Oaddlimm n => match vl with | [v1] => some (Val.addl v1 (Vlong n)) | _ => none
  | Osubl => match vl with | [v1, v2] => some (Val.subl v1 v2) | _ => none
  | Omull => match vl with | [v1, v2] => some (Val.mull v1 v2) | _ => none
  | Omullimm n => match vl with | [v1] => some (Val.mull v1 (Vlong n)) | _ => none
  | Omullhs => match vl with | [v1, v2] => some (Val.mullhs v1 v2) | _ => none
  | Omullhu => match vl with | [v1, v2] => some (Val.mullhu v1 v2) | _ => none
  | Odivl => match vl with | [v1, v2] => Val.divls v1 v2 | _ => none
  | Odivlu => match vl with | [v1, v2] => Val.divlu v1 v2 | _ => none
  | Omodl => match vl with | [v1, v2] => Val.modls v1 v2 | _ => none
  | Omodlu => match vl with | [v1, v2] => Val.modlu v1 v2 | _ => none
  | Oandl => match vl with | [v1, v2] => some (Val.andl v1 v2) | _ => none
  | Oandlimm n => match vl with | [v1] => some (Val.andl v1 (Vlong n)) | _ => none
  | Oorl => match vl with | [v1, v2] => some (Val.orl v1 v2) | _ => none
  | Oorlimm n => match vl with | [v1] => some (Val.orl v1 (Vlong n)) | _ => none
  | Oxorl => match vl with | [v1, v2] => some (Val.xorl v1 v2) | _ => none
  | Oxorlimm n => match vl with | [v1] => some (Val.xorl v1 (Vlong n)) | _ => none
  | Onotl => match vl with | [v1] => some (Val.notl v1) | _ => none
  | Oshll => match vl with | [v1, v2] => some (Val.shll v1 v2) | _ => none
  | Oshllimm n => match vl with | [v1] => some (Val.shll v1 (Vint n)) | _ => none
  | Oshrl => match vl with | [v1, v2] => some (Val.shrl v1 v2) | _ => none
  | Oshrlimm n => match vl with | [v1] => some (Val.shrl v1 (Vint n)) | _ => none
  | Oshrxlimm n => match vl with | [v1] => Val.shrxl v1 (Vint n) | _ => none
  | Oshrlu => match vl with | [v1, v2] => some (Val.shrlu v1 v2) | _ => none
  | Oshrluimm n => match vl with | [v1] => some (Val.shrlu v1 (Vint n)) | _ => none
  | Ororlimm n => match vl with | [v1] => some (Val.rorl v1 (Vint n)) | _ => none
  | Oleal addr => eval_addressing64 genv sp addr vl
  | Onegf => match vl with | [v1] => some (Val.negf v1) | _ => none
  | Oabsf => match vl with | [v1] => some (Val.absf v1) | _ => none
  | Oaddf => match vl with | [v1, v2] => some (Val.addf v1 v2) | _ => none
  | Osubf => match vl with | [v1, v2] => some (Val.subf v1 v2) | _ => none
  | Omulf => match vl with | [v1, v2] => some (Val.mulf v1 v2) | _ => none
  | Odivf => match vl with | [v1, v2] => some (Val.divf v1 v2) | _ => none
  | Omaxf => match vl with | [v1, v2] => some (maxf v1 v2) | _ => none
  | Ominf => match vl with | [v1, v2] => some (minf v1 v2) | _ => none
  | Onegfs => match vl with | [v1] => some (Val.negfs v1) | _ => none
  | Oabsfs => match vl with | [v1] => some (Val.absfs v1) | _ => none
  | Oaddfs => match vl with | [v1, v2] => some (Val.addfs v1 v2) | _ => none
  | Osubfs => match vl with | [v1, v2] => some (Val.subfs v1 v2) | _ => none
  | Omulfs => match vl with | [v1, v2] => some (Val.mulfs v1 v2) | _ => none
  | Odivfs => match vl with | [v1, v2] => some (Val.divfs v1 v2) | _ => none
  | Osingleoffloat => match vl with | [v1] => some (Val.singleoffloat v1) | _ => none
  | Ofloatofsingle => match vl with | [v1] => some (Val.floatofsingle v1) | _ => none
  | Ointoffloat => match vl with | [v1] => Val.intoffloat v1 | _ => none
  | Ofloatofint => match vl with | [v1] => Val.floatofint v1 | _ => none
  | Ointofsingle => match vl with | [v1] => Val.intofsingle v1 | _ => none
  | Osingleofint => match vl with | [v1] => Val.singleofint v1 | _ => none
  | Olongoffloat => match vl with | [v1] => Val.longoffloat v1 | _ => none
  | Ofloatoflong => match vl with | [v1] => Val.floatoflong v1 | _ => none
  | Olongofsingle => match vl with | [v1] => Val.longofsingle v1 | _ => none
  | Osingleoflong => match vl with | [v1] => Val.singleoflong v1 | _ => none
  | Ocmp c => some (Val.of_optbool (eval_condition c vl m))
  | Osel c ty => match vl with
    | v1 :: v2 :: vl => some (Val.select (eval_condition c vl m) v1 v2 ty)
    | _ => none

theorem eval_addressing_Aglobal :
    ∀ {F V : Type} (genv : Globalenvs.Genv.t F V) sp id ofs,
    eval_addressing genv sp (Aglobal id ofs) [] = some (Globalenvs.Genv.symbol_address genv id ofs) := by
  intros; rfl

theorem eval_addressing_Ainstack :
    ∀ {F V : Type} (genv : Globalenvs.Genv.t F V) sp ofs,
    eval_addressing genv sp (Ainstack ofs) [] = some (Val.offset_ptr sp ofs) := by
  intros; rfl

theorem eval_addressing_Ainstack_inv :
    ∀ {F V : Type} (genv : Globalenvs.Genv.t F V) sp ofs vl v,
    eval_addressing genv sp (Ainstack ofs) vl = some v → vl = [] ∧ v = Val.offset_ptr sp ofs := by
  intro F V genv sp ofs vl v h
  rcases vl with _ | ⟨a, vl⟩
  · simp only [eval_addressing, eval_addressing64, Archi.ptr64, if_true,
      Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · simp [eval_addressing, eval_addressing64, Archi.ptr64] at h

-- Rocq: Ltac FuncInv := match goal with | H: (match ?x with nil => _ | _ :: _ => _ end = Some _) |- _ => destruct x; simpl in H; FuncInv | H: (match ?v with Vundef => _ | Vint _ => _ | Vfloat _ => _ | Vptr _ _ => _ end = Some _) |- _ => destruct v; simpl in H; FuncInv | H: (if Archi.ptr64 then _ else _) = Some _ |- _ => destruct Archi.ptr64 eqn:?; FuncInv | H: (Some _ = Some _) |- _ => injection H; intros; clear H; FuncInv | H: (None = Some _) |- _ => discriminate H | _ => idtac end.

/-! # Static typing of conditions, operators and addressing modes. -/

def type_of_condition (c : condition) : List AST.typ :=
  match c with
  | Ccomp _ => [Tint, Tint]
  | Ccompu _ => [Tint, Tint]
  | Ccompimm _ _ => [Tint]
  | Ccompuimm _ _ => [Tint]
  | Ccompl _ => [Tlong, Tlong]
  | Ccomplu _ => [Tlong, Tlong]
  | Ccomplimm _ _ => [Tlong]
  | Ccompluimm _ _ => [Tlong]
  | Ccompf _ => [Tfloat, Tfloat]
  | Cnotcompf _ => [Tfloat, Tfloat]
  | Ccompfs _ => [Tsingle, Tsingle]
  | Cnotcompfs _ => [Tsingle, Tsingle]
  | Cmaskzero _ => [Tint]
  | Cmasknotzero _ => [Tint]

def type_of_addressing_gen (tyA : AST.typ) (addr : addressing) : List AST.typ :=
  match addr with
  | Aindexed _ => [tyA]
  | Aindexed2 _ => [tyA, tyA]
  | Ascaled _ _ => [tyA]
  | Aindexed2scaled _ _ => [tyA, tyA]
  | Aglobal _ _ => []
  | Abased _ _ => [tyA]
  | Abasedscaled _ _ _ => [tyA]
  | Ainstack _ => []

def type_of_addressing := type_of_addressing_gen Tptr

def type_of_addressing32 := type_of_addressing_gen Tint

def type_of_addressing64 := type_of_addressing_gen Tlong

def type_of_operation (op : operation) : List AST.typ × AST.typ :=
  match op with
  | Omove => ([], Tint)   -- treated specially
  | Ointconst _ => ([], Tint)
  | Olongconst _ => ([], Tlong)
  | Ofloatconst _ => ([], Tfloat)
  | Osingleconst _ => ([], Tsingle)
  | Oindirectsymbol _ => ([], Tptr)
  | Ocast8signed => ([Tint], Tint)
  | Ocast8unsigned => ([Tint], Tint)
  | Ocast16signed => ([Tint], Tint)
  | Ocast16unsigned => ([Tint], Tint)
  | Oneg => ([Tint], Tint)
  | Osub => ([Tint, Tint], Tint)
  | Omul => ([Tint, Tint], Tint)
  | Omulimm _ => ([Tint], Tint)
  | Omulhs => ([Tint, Tint], Tint)
  | Omulhu => ([Tint, Tint], Tint)
  | Odiv => ([Tint, Tint], Tint)
  | Odivu => ([Tint, Tint], Tint)
  | Omod => ([Tint, Tint], Tint)
  | Omodu => ([Tint, Tint], Tint)
  | Oand => ([Tint, Tint], Tint)
  | Oandimm _ => ([Tint], Tint)
  | Oor => ([Tint, Tint], Tint)
  | Oorimm _ => ([Tint], Tint)
  | Oxor => ([Tint, Tint], Tint)
  | Oxorimm _ => ([Tint], Tint)
  | Onot => ([Tint], Tint)
  | Oshl => ([Tint, Tint], Tint)
  | Oshlimm _ => ([Tint], Tint)
  | Oshr => ([Tint, Tint], Tint)
  | Oshrimm _ => ([Tint], Tint)
  | Oshrximm _ => ([Tint], Tint)
  | Oshru => ([Tint, Tint], Tint)
  | Oshruimm _ => ([Tint], Tint)
  | Ororimm _ => ([Tint], Tint)
  | Oshldimm _ => ([Tint, Tint], Tint)
  | Olea addr => (type_of_addressing32 addr, Tint)
  | Omakelong => ([Tint, Tint], Tlong)
  | Olowlong => ([Tlong], Tint)
  | Ohighlong => ([Tlong], Tint)
  | Ocast32signed => ([Tint], Tlong)
  | Ocast32unsigned => ([Tint], Tlong)
  | Onegl => ([Tlong], Tlong)
  | Oaddlimm _ => ([Tlong], Tlong)
  | Osubl => ([Tlong, Tlong], Tlong)
  | Omull => ([Tlong, Tlong], Tlong)
  | Omullimm _ => ([Tlong], Tlong)
  | Omullhs => ([Tlong, Tlong], Tlong)
  | Omullhu => ([Tlong, Tlong], Tlong)
  | Odivl => ([Tlong, Tlong], Tlong)
  | Odivlu => ([Tlong, Tlong], Tlong)
  | Omodl => ([Tlong, Tlong], Tlong)
  | Omodlu => ([Tlong, Tlong], Tlong)
  | Oandl => ([Tlong, Tlong], Tlong)
  | Oandlimm _ => ([Tlong], Tlong)
  | Oorl => ([Tlong, Tlong], Tlong)
  | Oorlimm _ => ([Tlong], Tlong)
  | Oxorl => ([Tlong, Tlong], Tlong)
  | Oxorlimm _ => ([Tlong], Tlong)
  | Onotl => ([Tlong], Tlong)
  | Oshll => ([Tlong, Tint], Tlong)
  | Oshllimm _ => ([Tlong], Tlong)
  | Oshrl => ([Tlong, Tint], Tlong)
  | Oshrlimm _ => ([Tlong], Tlong)
  | Oshrxlimm _ => ([Tlong], Tlong)
  | Oshrlu => ([Tlong, Tint], Tlong)
  | Oshrluimm _ => ([Tlong], Tlong)
  | Ororlimm _ => ([Tlong], Tlong)
  | Oleal addr => (type_of_addressing64 addr, Tlong)
  | Onegf => ([Tfloat], Tfloat)
  | Oabsf => ([Tfloat], Tfloat)
  | Oaddf => ([Tfloat, Tfloat], Tfloat)
  | Osubf => ([Tfloat, Tfloat], Tfloat)
  | Omulf => ([Tfloat, Tfloat], Tfloat)
  | Odivf => ([Tfloat, Tfloat], Tfloat)
  | Omaxf => ([Tfloat, Tfloat], Tfloat)
  | Ominf => ([Tfloat, Tfloat], Tfloat)
  | Onegfs => ([Tsingle], Tsingle)
  | Oabsfs => ([Tsingle], Tsingle)
  | Oaddfs => ([Tsingle, Tsingle], Tsingle)
  | Osubfs => ([Tsingle, Tsingle], Tsingle)
  | Omulfs => ([Tsingle, Tsingle], Tsingle)
  | Odivfs => ([Tsingle, Tsingle], Tsingle)
  | Osingleoffloat => ([Tfloat], Tsingle)
  | Ofloatofsingle => ([Tsingle], Tfloat)
  | Ointoffloat => ([Tfloat], Tint)
  | Ofloatofint => ([Tint], Tfloat)
  | Ointofsingle => ([Tsingle], Tint)
  | Osingleofint => ([Tint], Tsingle)
  | Olongoffloat => ([Tfloat], Tlong)
  | Ofloatoflong => ([Tlong], Tfloat)
  | Olongofsingle => ([Tsingle], Tlong)
  | Osingleoflong => ([Tlong], Tsingle)
  | Ocmp c => (type_of_condition c, Tint)
  | Osel c ty => (ty :: ty :: type_of_condition c, ty)

/-! Weak type soundness results for `eval_operation`:
  the result values, when defined, are always of the type predicted
  by `type_of_operation`. -/

section SOUNDNESS

variable {A V : Type}
variable (genv : Globalenvs.Genv.t A V)

theorem type_add :
    ∀ v1 v2, Val.has_type (Val.add v1 v2) Tint := by
  intro v1 v2; cases v1 <;> cases v2 <;> simp [Val.has_type, Val.add, Archi.ptr64]

theorem type_addl :
    ∀ v1 v2, Val.has_type (Val.addl v1 v2) Tlong := by
  intro v1 v2; cases v1 <;> cases v2 <;> simp [Val.has_type, Val.addl, Archi.ptr64]

-- Lean: Rocq's `unfold Genv.symbol_address; destruct (Genv.find_symbol genv i)`.
private theorem type_symbol_address (id : AST.ident) (ofs : Ptrofs) :
    Val.has_type (Globalenvs.Genv.symbol_address genv id ofs) Tlong := by
  unfold Globalenvs.Genv.symbol_address; split <;> simp [Val.has_type, Archi.ptr64]

-- Lean: Rocq's `destruct sp; simpl; auto`.
private theorem type_offset_ptr (sp : val) (ofs : Ptrofs) :
    Val.has_type (Val.offset_ptr sp ofs) Tlong := by
  cases sp <;> simp [Val.has_type, Val.offset_ptr, Archi.ptr64]

theorem type_of_addressing64_sound :
    ∀ addr vl sp v,
    eval_addressing64 genv sp addr vl = some v →
    Val.has_type v Tlong := by
  intro addr vl sp v h
  cases addr <;> rcases vl with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vl⟩⟩⟩ <;>
    simp only [eval_addressing64, Archi.ptr64, if_true, Option.some.injEq,
      reduceCtorEq] at h <;> subst h
  all_goals first
    | exact type_addl _ _
    | exact type_symbol_address genv _ _
    | exact type_offset_ptr _ _

theorem type_of_addressing32_sound :
    ∀ addr vl sp v,
    eval_addressing32 genv sp addr vl = some v →
    Val.has_type v Tint := by
  intro addr vl sp v h
  cases addr <;> rcases vl with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vl⟩⟩⟩ <;>
    simp only [eval_addressing32, Archi.ptr64, if_true, Option.some.injEq,
      reduceCtorEq] at h <;> subst h
  all_goals exact type_add _ _

theorem type_of_addressing_sound :
    ∀ addr vl sp v,
    eval_addressing genv sp addr vl = some v →
    Val.has_type v Tptr := by
  intro addr vl sp v h
  simp only [eval_addressing, Archi.ptr64, if_true] at h
  exact type_of_addressing64_sound genv addr vl sp v h

-- Lean: the result types of `Val.of_optbool` and `Val.select`.
private theorem type_of_optbool (ob : Option Bool) : Val.has_type (Val.of_optbool ob) Tint := by
  rcases ob with _ | _ | _ <;> simp [Val.of_optbool, Val.has_type, Vtrue, Vfalse]

-- Lean: see `type_of_optbool`.
private theorem type_select (ob : Option Bool) (v1 v2 : val) (ty : AST.typ) :
    Val.has_type (Val.select ob v1 v2 ty) ty := by
  unfold Val.select; split
  · exact Val.normalize_type _ _
  · simp [Val.has_type]

-- Lean: the result types of `Val.sub`/`Val.subl` (Rocq: `destruct v0; destruct v1; simpl`).
private theorem type_sub (v1 v2 : val) : Val.has_type (Val.sub v1 v2) Tint := by
  cases v1 <;> cases v2 <;> simp [Val.sub, Val.has_type, Archi.ptr64]

-- Lean: see `type_sub`.
private theorem type_subl (v1 v2 : val) : Val.has_type (Val.subl v1 v2) Tlong := by
  cases v1 <;> cases v2 <;> simp [Val.subl, Val.has_type, Archi.ptr64]
  rename_i b1 _ b2 _
  by_cases hb : b1 = b2 <;> simp [hb]

-- Lean: the shapes of the clauses of `eval_operation` and the closing steps, for the result type
-- of each operator (Rocq: `destruct op; simpl; ... destruct v0; destruct v1; ...`).
private theorem type_op0 {c : val} {t : AST.typ} {vl : List val} {v : val} (hc : Val.has_type c t)
    (E : (match vl with | [] => some c | _ => none) = some v) : Val.has_type v t := by
  rcases vl with _ | ⟨a, vl⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at E
  subst E; exact hc

-- Lean: see `type_op0`.
private theorem type_op1 (g : val → val) {t : AST.typ} (hg : ∀ a, Val.has_type (g a) t)
    {vl : List val} {v : val} (E : (match vl with | [a] => some (g a) | _ => none) = some v) :
    Val.has_type v t := by
  rcases vl with _ | ⟨a, _ | ⟨b, vl⟩⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at E
  subst E; exact hg a

-- Lean: see `type_op0`.
private theorem type_op1p (g : val → Option val) {t : AST.typ}
    (hg : ∀ a r, g a = some r → Val.has_type r t)
    {vl : List val} {v : val} (E : (match vl with | [a] => g a | _ => none) = some v) :
    Val.has_type v t := by
  rcases vl with _ | ⟨a, _ | ⟨b, vl⟩⟩ <;> simp only [reduceCtorEq] at E
  exact hg a v E

-- Lean: see `type_op0`.
private theorem type_op2 (g : val → val → val) {t : AST.typ} (hg : ∀ a b, Val.has_type (g a b) t)
    {vl : List val} {v : val} (E : (match vl with | [a, b] => some (g a b) | _ => none) = some v) :
    Val.has_type v t := by
  rcases vl with _ | ⟨a, _ | ⟨b, _ | ⟨c, vl⟩⟩⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at E
  subst E; exact hg a b

-- Lean: see `type_op0`.
private theorem type_op2p (g : val → val → Option val) {t : AST.typ}
    (hg : ∀ a b r, g a b = some r → Val.has_type r t)
    {vl : List val} {v : val} (E : (match vl with | [a, b] => g a b | _ => none) = some v) :
    Val.has_type v t := by
  rcases vl with _ | ⟨a, _ | ⟨b, _ | ⟨c, vl⟩⟩⟩ <;> simp only [reduceCtorEq] at E
  exact hg a b v E

-- Lean: see `type_op0`.
local macro "type_close" : tactic => `(tactic| first
  | (simp [Val.has_type, type_of_operation]; done)
  | (split <;> simp [Val.has_type, type_of_operation]))

-- Lean: see `type_op0` (`hr`: the equation of the result).
set_option hygiene false in
local macro "type_partial_close" : tactic => `(tactic| first
  | (cases hr; done)
  | (split at hr <;> cases hr <;> simp [Val.has_type, type_of_operation])
  | (cases hr; simp [Val.has_type, type_of_operation]))

-- Lean: the result type of each operator.
private theorem type_of_operation_sound_val {F V : Type} (genv : Globalenvs.Genv.t F V) (op : operation)
    (vl : List val) (sp v : val) (m : Mem.mem) (hne : op ≠ Omove)
    (h : eval_operation genv sp op vl m = some v) :
    Val.has_type v (type_of_operation op).2 := by
  cases op with
  | Omove => exact absurd rfl hne
  | Ointconst n => exact type_op0 (by simp [Val.has_type, type_of_operation]) h
  | Olongconst n => exact type_op0 (by simp [Val.has_type, type_of_operation]) h
  | Ofloatconst n => exact type_op0 (by simp [Val.has_type, type_of_operation]) h
  | Osingleconst n => exact type_op0 (by simp [Val.has_type, type_of_operation]) h
  | Oindirectsymbol id => exact type_op0 (type_symbol_address genv _ _) h
  | Ocast8signed =>
    exact type_op1 (Val.sign_ext 8)
      (fun a => by cases a <;> simp only [Val.sign_ext] <;> type_close) h
  | Ocast8unsigned =>
    exact type_op1 (Val.zero_ext 8)
      (fun a => by cases a <;> simp only [Val.zero_ext] <;> type_close) h
  | Ocast16signed =>
    exact type_op1 (Val.sign_ext 16)
      (fun a => by cases a <;> simp only [Val.sign_ext] <;> type_close) h
  | Ocast16unsigned =>
    exact type_op1 (Val.zero_ext 16)
      (fun a => by cases a <;> simp only [Val.zero_ext] <;> type_close) h
  | Oneg =>
    exact type_op1 Val.neg
      (fun a => by cases a <;> simp only [Val.neg] <;> type_close) h
  | Omulimm n =>
    exact type_op1 (fun a => Val.mul a (Vint n))
      (fun a => by cases a <;> simp only [Val.mul] <;> type_close) h
  | Oandimm n =>
    exact type_op1 (fun a => Val.and a (Vint n))
      (fun a => by cases a <;> simp only [Val.and] <;> type_close) h
  | Oorimm n =>
    exact type_op1 (fun a => Val.or a (Vint n))
      (fun a => by cases a <;> simp only [Val.or] <;> type_close) h
  | Oxorimm n =>
    exact type_op1 (fun a => Val.xor a (Vint n))
      (fun a => by cases a <;> simp only [Val.xor] <;> type_close) h
  | Onot =>
    exact type_op1 Val.notint
      (fun a => by cases a <;> simp only [Val.notint] <;> type_close) h
  | Oshlimm n =>
    exact type_op1 (fun a => Val.shl a (Vint n))
      (fun a => by cases a <;> simp only [Val.shl] <;> type_close) h
  | Oshrimm n =>
    exact type_op1 (fun a => Val.shr a (Vint n))
      (fun a => by cases a <;> simp only [Val.shr] <;> type_close) h
  | Oshruimm n =>
    exact type_op1 (fun a => Val.shru a (Vint n))
      (fun a => by cases a <;> simp only [Val.shru] <;> type_close) h
  | Ororimm n =>
    exact type_op1 (fun a => Val.ror a (Vint n))
      (fun a => by cases a <;> simp only [Val.ror] <;> type_close) h
  | Olowlong =>
    exact type_op1 Val.loword
      (fun a => by cases a <;> simp only [Val.loword] <;> type_close) h
  | Ohighlong =>
    exact type_op1 Val.hiword
      (fun a => by cases a <;> simp only [Val.hiword] <;> type_close) h
  | Ocast32signed =>
    exact type_op1 Val.longofint
      (fun a => by cases a <;> simp only [Val.longofint] <;> type_close) h
  | Ocast32unsigned =>
    exact type_op1 Val.longofintu
      (fun a => by cases a <;> simp only [Val.longofintu] <;> type_close) h
  | Onegl =>
    exact type_op1 Val.negl
      (fun a => by cases a <;> simp only [Val.negl] <;> type_close) h
  | Omullimm n =>
    exact type_op1 (fun a => Val.mull a (Vlong n))
      (fun a => by cases a <;> simp only [Val.mull] <;> type_close) h
  | Oandlimm n =>
    exact type_op1 (fun a => Val.andl a (Vlong n))
      (fun a => by cases a <;> simp only [Val.andl] <;> type_close) h
  | Oorlimm n =>
    exact type_op1 (fun a => Val.orl a (Vlong n))
      (fun a => by cases a <;> simp only [Val.orl] <;> type_close) h
  | Oxorlimm n =>
    exact type_op1 (fun a => Val.xorl a (Vlong n))
      (fun a => by cases a <;> simp only [Val.xorl] <;> type_close) h
  | Onotl =>
    exact type_op1 Val.notl
      (fun a => by cases a <;> simp only [Val.notl] <;> type_close) h
  | Oshllimm n =>
    exact type_op1 (fun a => Val.shll a (Vint n))
      (fun a => by cases a <;> simp only [Val.shll] <;> type_close) h
  | Oshrlimm n =>
    exact type_op1 (fun a => Val.shrl a (Vint n))
      (fun a => by cases a <;> simp only [Val.shrl] <;> type_close) h
  | Oshrluimm n =>
    exact type_op1 (fun a => Val.shrlu a (Vint n))
      (fun a => by cases a <;> simp only [Val.shrlu] <;> type_close) h
  | Ororlimm n =>
    exact type_op1 (fun a => Val.rorl a (Vint n))
      (fun a => by cases a <;> simp only [Val.rorl] <;> type_close) h
  | Onegf =>
    exact type_op1 Val.negf
      (fun a => by cases a <;> simp only [Val.negf] <;> type_close) h
  | Oabsf =>
    exact type_op1 Val.absf
      (fun a => by cases a <;> simp only [Val.absf] <;> type_close) h
  | Onegfs =>
    exact type_op1 Val.negfs
      (fun a => by cases a <;> simp only [Val.negfs] <;> type_close) h
  | Oabsfs =>
    exact type_op1 Val.absfs
      (fun a => by cases a <;> simp only [Val.absfs] <;> type_close) h
  | Osingleoffloat =>
    exact type_op1 Val.singleoffloat
      (fun a => by cases a <;> simp only [Val.singleoffloat] <;> type_close) h
  | Ofloatofsingle =>
    exact type_op1 Val.floatofsingle
      (fun a => by cases a <;> simp only [Val.floatofsingle] <;> type_close) h
  | Oaddlimm n =>
    exact type_op1 (fun a => Val.addl a (Vlong n)) (fun a => type_addl a (Vlong n)) h
  | Omul =>
    exact type_op2 Val.mul
      (fun a b => by cases a <;> cases b <;> simp only [Val.mul] <;> type_close) h
  | Omulhs =>
    exact type_op2 Val.mulhs
      (fun a b => by cases a <;> cases b <;> simp only [Val.mulhs] <;> type_close) h
  | Omulhu =>
    exact type_op2 Val.mulhu
      (fun a b => by cases a <;> cases b <;> simp only [Val.mulhu] <;> type_close) h
  | Oand =>
    exact type_op2 Val.and
      (fun a b => by cases a <;> cases b <;> simp only [Val.and] <;> type_close) h
  | Oor =>
    exact type_op2 Val.or
      (fun a b => by cases a <;> cases b <;> simp only [Val.or] <;> type_close) h
  | Oxor =>
    exact type_op2 Val.xor
      (fun a b => by cases a <;> cases b <;> simp only [Val.xor] <;> type_close) h
  | Oshl =>
    exact type_op2 Val.shl
      (fun a b => by cases a <;> cases b <;> simp only [Val.shl] <;> type_close) h
  | Oshr =>
    exact type_op2 Val.shr
      (fun a b => by cases a <;> cases b <;> simp only [Val.shr] <;> type_close) h
  | Oshru =>
    exact type_op2 Val.shru
      (fun a b => by cases a <;> cases b <;> simp only [Val.shru] <;> type_close) h
  | Oshldimm n =>
    exact type_op2 (fun a b => Val.or (Val.shl a (Vint n)) (Val.shru b (Vint (Int.sub Int.iwordsize n))))
      (fun a b => by
        generalize Val.shl a _ = x; generalize Val.shru b _ = y
        cases x <;> cases y <;> simp only [Val.or] <;> type_close) h
  | Omakelong =>
    exact type_op2 Val.longofwords
      (fun a b => by cases a <;> cases b <;> simp only [Val.longofwords] <;> type_close) h
  | Omull =>
    exact type_op2 Val.mull
      (fun a b => by cases a <;> cases b <;> simp only [Val.mull] <;> type_close) h
  | Omullhs =>
    exact type_op2 Val.mullhs
      (fun a b => by cases a <;> cases b <;> simp only [Val.mullhs] <;> type_close) h
  | Omullhu =>
    exact type_op2 Val.mullhu
      (fun a b => by cases a <;> cases b <;> simp only [Val.mullhu] <;> type_close) h
  | Oandl =>
    exact type_op2 Val.andl
      (fun a b => by cases a <;> cases b <;> simp only [Val.andl] <;> type_close) h
  | Oorl =>
    exact type_op2 Val.orl
      (fun a b => by cases a <;> cases b <;> simp only [Val.orl] <;> type_close) h
  | Oxorl =>
    exact type_op2 Val.xorl
      (fun a b => by cases a <;> cases b <;> simp only [Val.xorl] <;> type_close) h
  | Oshll =>
    exact type_op2 Val.shll
      (fun a b => by cases a <;> cases b <;> simp only [Val.shll] <;> type_close) h
  | Oshrl =>
    exact type_op2 Val.shrl
      (fun a b => by cases a <;> cases b <;> simp only [Val.shrl] <;> type_close) h
  | Oshrlu =>
    exact type_op2 Val.shrlu
      (fun a b => by cases a <;> cases b <;> simp only [Val.shrlu] <;> type_close) h
  | Oaddf =>
    exact type_op2 Val.addf
      (fun a b => by cases a <;> cases b <;> simp only [Val.addf] <;> type_close) h
  | Osubf =>
    exact type_op2 Val.subf
      (fun a b => by cases a <;> cases b <;> simp only [Val.subf] <;> type_close) h
  | Omulf =>
    exact type_op2 Val.mulf
      (fun a b => by cases a <;> cases b <;> simp only [Val.mulf] <;> type_close) h
  | Odivf =>
    exact type_op2 Val.divf
      (fun a b => by cases a <;> cases b <;> simp only [Val.divf] <;> type_close) h
  | Omaxf =>
    exact type_op2 maxf
      (fun a b => by cases a <;> cases b <;> simp only [maxf] <;> type_close) h
  | Ominf =>
    exact type_op2 minf
      (fun a b => by cases a <;> cases b <;> simp only [minf] <;> type_close) h
  | Oaddfs =>
    exact type_op2 Val.addfs
      (fun a b => by cases a <;> cases b <;> simp only [Val.addfs] <;> type_close) h
  | Osubfs =>
    exact type_op2 Val.subfs
      (fun a b => by cases a <;> cases b <;> simp only [Val.subfs] <;> type_close) h
  | Omulfs =>
    exact type_op2 Val.mulfs
      (fun a b => by cases a <;> cases b <;> simp only [Val.mulfs] <;> type_close) h
  | Odivfs =>
    exact type_op2 Val.divfs
      (fun a b => by cases a <;> cases b <;> simp only [Val.divfs] <;> type_close) h
  | Osub => exact type_op2 Val.sub type_sub h
  | Osubl => exact type_op2 Val.subl type_subl h
  | Odiv =>
    exact type_op2p Val.divs
      (fun a b r hr => by cases a <;> cases b <;> simp only [Val.divs] at hr <;> type_partial_close) h
  | Odivu =>
    exact type_op2p Val.divu
      (fun a b r hr => by cases a <;> cases b <;> simp only [Val.divu] at hr <;> type_partial_close) h
  | Omod =>
    exact type_op2p Val.mods
      (fun a b r hr => by cases a <;> cases b <;> simp only [Val.mods] at hr <;> type_partial_close) h
  | Omodu =>
    exact type_op2p Val.modu
      (fun a b r hr => by cases a <;> cases b <;> simp only [Val.modu] at hr <;> type_partial_close) h
  | Odivl =>
    exact type_op2p Val.divls
      (fun a b r hr => by cases a <;> cases b <;> simp only [Val.divls] at hr <;> type_partial_close) h
  | Odivlu =>
    exact type_op2p Val.divlu
      (fun a b r hr => by cases a <;> cases b <;> simp only [Val.divlu] at hr <;> type_partial_close) h
  | Omodl =>
    exact type_op2p Val.modls
      (fun a b r hr => by cases a <;> cases b <;> simp only [Val.modls] at hr <;> type_partial_close) h
  | Omodlu =>
    exact type_op2p Val.modlu
      (fun a b r hr => by cases a <;> cases b <;> simp only [Val.modlu] at hr <;> type_partial_close) h
  | Oshrximm n =>
    exact type_op1p (fun a => Val.shrx a (Vint n))
      (fun a r hr => by cases a <;> simp only [Val.shrx] at hr <;> type_partial_close) h
  | Oshrxlimm n =>
    exact type_op1p (fun a => Val.shrxl a (Vint n))
      (fun a r hr => by cases a <;> simp only [Val.shrxl] at hr <;> type_partial_close) h
  | Ointoffloat =>
    exact type_op1p Val.intoffloat
      (fun a r hr => by cases a <;> simp only [Val.intoffloat, option_map] at hr <;> type_partial_close) h
  | Ofloatofint =>
    exact type_op1p Val.floatofint
      (fun a r hr => by cases a <;> simp only [Val.floatofint] at hr <;> type_partial_close) h
  | Ointofsingle =>
    exact type_op1p Val.intofsingle
      (fun a r hr => by cases a <;> simp only [Val.intofsingle, option_map] at hr <;> type_partial_close) h
  | Osingleofint =>
    exact type_op1p Val.singleofint
      (fun a r hr => by cases a <;> simp only [Val.singleofint] at hr <;> type_partial_close) h
  | Olongoffloat =>
    exact type_op1p Val.longoffloat
      (fun a r hr => by cases a <;> simp only [Val.longoffloat, option_map] at hr <;> type_partial_close) h
  | Ofloatoflong =>
    exact type_op1p Val.floatoflong
      (fun a r hr => by cases a <;> simp only [Val.floatoflong] at hr <;> type_partial_close) h
  | Olongofsingle =>
    exact type_op1p Val.longofsingle
      (fun a r hr => by cases a <;> simp only [Val.longofsingle, option_map] at hr <;> type_partial_close) h
  | Osingleoflong =>
    exact type_op1p Val.singleoflong
      (fun a r hr => by cases a <;> simp only [Val.singleoflong] at hr <;> type_partial_close) h
  | Olea addr => exact type_of_addressing32_sound genv _ _ _ _ h
  | Oleal addr => exact type_of_addressing64_sound genv _ _ _ _ h
  | Ocmp c => cases h; exact type_of_optbool _
  | Osel c ty =>
    rcases vl with _ | ⟨v1, _ | ⟨v2, vl⟩⟩
    · cases h
    · cases h
    · cases h; exact type_select _ _ _ _


theorem type_of_operation_sound :
    ∀ op vl sp v m,
    op ≠ Omove →
    eval_operation genv sp op vl m = some v →
    Val.has_type v (type_of_operation op).2 :=
  fun op vl sp v m hne h => type_of_operation_sound_val genv op vl sp v m hne h

end SOUNDNESS

/-! # Manipulating and transforming operations -/

/-- Recognition of move operations. -/

def is_move_operation {A : Type} (op : operation) (args : List A) : Option A :=
  match op, args with
  | Omove, [arg] => some arg
  | _, _ => none

theorem is_move_operation_correct :
    ∀ {A : Type} (op : operation) (args : List A) (a : A),
    is_move_operation op args = some a →
    op = Omove ∧ args = [a] := by
  intro A op args a h
  cases op <;> rcases args with _ | ⟨b, _ | ⟨c, args⟩⟩ <;>
    simp [is_move_operation] at h
  exact ⟨rfl, by rw [h]⟩

/-- `negate_condition cond` returns a condition that is logically
  equivalent to the negation of `cond`. -/

def negate_condition (cond : condition) : condition :=
  match cond with
  | Ccomp c => Ccomp (negate_comparison c)
  | Ccompu c => Ccompu (negate_comparison c)
  | Ccompimm c n => Ccompimm (negate_comparison c) n
  | Ccompuimm c n => Ccompuimm (negate_comparison c) n
  | Ccompl c => Ccompl (negate_comparison c)
  | Ccomplu c => Ccomplu (negate_comparison c)
  | Ccomplimm c n => Ccomplimm (negate_comparison c) n
  | Ccompluimm c n => Ccompluimm (negate_comparison c) n
  | Ccompf c => Cnotcompf c
  | Cnotcompf c => Ccompf c
  | Ccompfs c => Cnotcompfs c
  | Cnotcompfs c => Ccompfs c
  | Cmaskzero n => Cmasknotzero n
  | Cmasknotzero n => Cmaskzero n

theorem eval_negate_condition :
    ∀ cond vl m,
    eval_condition (negate_condition cond) vl m = option_map not (eval_condition cond vl m) := by
  intro cond vl m
  cases cond <;> rcases vl with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vl⟩⟩⟩ <;>
    simp only [eval_condition, negate_condition] <;> try rfl
  all_goals first
    | exact Val.negate_cmp_bool _ _ _
    | exact Val.negate_cmpu_bool _ _ _ _
    | exact Val.negate_cmpl_bool _ _ _
    | exact Val.negate_cmplu_bool _ _ _ _
    | (generalize Val.cmpf_bool _ _ _ = o; rcases o with _ | _ | _ <;> rfl)
    | (generalize Val.cmpfs_bool _ _ _ = o; rcases o with _ | _ | _ <;> rfl)
    | (generalize Val.maskzero_bool _ _ = o; rcases o with _ | _ | _ <;> rfl)

/-- Shifting stack-relative references.  This is used in `Stacking`. -/

def shift_stack_addressing (delta : Int) (addr : addressing) :=
  match addr with
  | Ainstack ofs => Ainstack (Ptrofs.add ofs (Ptrofs.repr delta))
  | _ => addr

def shift_stack_operation (delta : Int) (op : operation) :=
  match op with
  | Olea addr => Olea (shift_stack_addressing delta addr)
  | Oleal addr => Oleal (shift_stack_addressing delta addr)
  | _ => op

theorem type_shift_stack_addressing :
    ∀ delta addr,
    type_of_addressing (shift_stack_addressing delta addr) = type_of_addressing addr := by
  intro delta addr; cases addr <;> rfl

theorem type_shift_stack_operation :
    ∀ delta op, type_of_operation (shift_stack_operation delta op) = type_of_operation op := by
  intro delta op; cases op <;> try rfl
  all_goals (rename_i a; cases a <;> rfl)

theorem eval_shift_stack_addressing32 :
    ∀ {F V : Type} (ge : Globalenvs.Genv.t F V) sp addr vl delta,
    eval_addressing32 ge (Vptr sp Ptrofs.zero) (shift_stack_addressing delta addr) vl =
    eval_addressing32 ge (Vptr sp (Ptrofs.repr delta)) addr vl := by
  intro F V ge sp addr vl delta
  cases addr <;> rcases vl with _ | ⟨a, _ | ⟨b, _ | ⟨c, vl⟩⟩⟩ <;>
    simp [shift_stack_addressing, eval_addressing32, Archi.ptr64]

theorem eval_shift_stack_addressing64 :
    ∀ {F V : Type} (ge : Globalenvs.Genv.t F V) sp addr vl delta,
    eval_addressing64 ge (Vptr sp Ptrofs.zero) (shift_stack_addressing delta addr) vl =
    eval_addressing64 ge (Vptr sp (Ptrofs.repr delta)) addr vl := by
  intro F V ge sp addr vl delta
  have A : ∀ i, Ptrofs.add Ptrofs.zero (Ptrofs.add i (Ptrofs.repr delta)) =
      Ptrofs.add (Ptrofs.repr delta) i := by
    intro i; simp only [Ptrofs.add, Ptrofs.zero, Wrd.add]; bv_omega
  cases addr <;> rcases vl with _ | ⟨a, _ | ⟨b, _ | ⟨c, vl⟩⟩⟩ <;>
    simp [shift_stack_addressing, eval_addressing64, Val.offset_ptr, A, Archi.ptr64]

theorem eval_shift_stack_addressing :
    ∀ {F V : Type} (ge : Globalenvs.Genv.t F V) sp addr vl delta,
    eval_addressing ge (Vptr sp Ptrofs.zero) (shift_stack_addressing delta addr) vl =
    eval_addressing ge (Vptr sp (Ptrofs.repr delta)) addr vl := by
  intros; simp only [eval_addressing, Archi.ptr64, if_true]
  exact eval_shift_stack_addressing64 ..

theorem eval_shift_stack_operation :
    ∀ {F V : Type} (ge : Globalenvs.Genv.t F V) sp op vl m delta,
    eval_operation ge (Vptr sp Ptrofs.zero) (shift_stack_operation delta op) vl m =
    eval_operation ge (Vptr sp (Ptrofs.repr delta)) op vl m := by
  intro F V ge sp op vl m delta
  cases op <;> try rfl
  · exact eval_shift_stack_addressing32 ..
  · exact eval_shift_stack_addressing64 ..

/-- Offset an addressing mode `addr` by a quantity `delta`, so that
  it designates the pointer `delta` bytes past the pointer designated
  by `addr`.  This may be undefined if an offset overflows, in which case
  `None` is returned. -/

def offset_addressing_total (addr : addressing) (delta : Int) : addressing :=
  match addr with
  | Aindexed n => Aindexed (n + delta)
  | Aindexed2 n => Aindexed2 (n + delta)
  | Ascaled sc n => Ascaled sc (n + delta)
  | Aindexed2scaled sc n => Aindexed2scaled sc (n + delta)
  | Aglobal s n => Aglobal s (Ptrofs.add n (Ptrofs.repr delta))
  | Abased s n => Abased s (Ptrofs.add n (Ptrofs.repr delta))
  | Abasedscaled sc s n => Abasedscaled sc s (Ptrofs.add n (Ptrofs.repr delta))
  | Ainstack n => Ainstack (Ptrofs.add n (Ptrofs.repr delta))

def offset_addressing (addr : addressing) (delta : Int) : Option addressing :=
  let addr' := offset_addressing_total addr delta
  if addressing_valid addr' then some addr' else none

theorem eval_offset_addressing_total_32 :
    ∀ {F V : Type} (ge : Globalenvs.Genv.t F V) sp addr args delta v,
    eval_addressing32 ge sp addr args = some v →
    eval_addressing32 ge sp (offset_addressing_total addr delta) args = some (Val.add v (Vint (Int.repr delta))) := by
  have A : ∀ x y, Val.add (Vint (Int.repr x)) (Vint (Int.repr y)) = Vint (Int.repr (x + y)) := by
    intro x y; simp [Val.add, Int.add, Int.repr, Wrd.add, Wrd.repr, BitVec.ofInt_add]
  intro F V ge sp addr args delta v H
  cases addr <;> rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩ <;>
    simp only [eval_addressing32, offset_addressing_total, Archi.ptr64, if_true, reduceCtorEq,
      Option.some.injEq] at H ⊢ <;> subst H <;> simp only [Val.add_assoc, A]

theorem eval_offset_addressing_total_64 :
    ∀ {F V : Type} (ge : Globalenvs.Genv.t F V) sp addr args delta v,
    eval_addressing64 ge sp addr args = some v →
    eval_addressing64 ge sp (offset_addressing_total addr delta) args = some (Val.addl v (Vlong (Int64.repr delta))) := by
  have A : ∀ x y, Val.addl (Vlong (Int64.repr x)) (Vlong (Int64.repr y)) = Vlong (Int64.repr (x + y)) := by
    intro x y; simp [Val.addl, Int64.add, Int64.repr, Wrd.add, Wrd.repr, BitVec.ofInt_add]
  have C : ∀ n : int64, Ptrofs.of_int64 n = n := fun n => Wrd.repr_unsigned n
  have B : ∀ delta, Archi.ptr64 = true → Ptrofs.repr delta = Ptrofs.of_int64 (Int64.repr delta) := by
    intro delta _; rw [C]; rfl
  intro F V ge sp addr args delta v H
  cases addr <;> rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩ <;>
    simp only [eval_addressing64, offset_addressing_total, Archi.ptr64, if_true, reduceCtorEq,
      Option.some.injEq] at H ⊢ <;> subst H
  all_goals first
    | simp only [Val.addl_assoc, A]; done
    | (rw [B _ rfl, Globalenvs.Genv.shift_symbol_address_64 _ _ _ _ rfl])
    | (cases sp <;> simp [Val.offset_ptr, Val.addl, Archi.ptr64, Ptrofs.add_assoc, C]; rfl)

/-- The following lemma is used only in `Allocproof` in cases where `Archi.ptr64 = false`. -/
theorem eval_offset_addressing :
    ∀ {F V : Type} (ge : Globalenvs.Genv.t F V) sp addr args delta addr' v,
    offset_addressing addr delta = some addr' →
    eval_addressing ge sp addr args = some v →
    Archi.ptr64 = false →
    eval_addressing ge sp addr' args = some (Val.add v (Vint (Int.repr delta))) := by
  intro F V ge sp addr args delta addr' v H H0 H1
  simp only [offset_addressing] at H
  split at H
  · cases H
    simp only [eval_addressing, H1] at H0 ⊢
    exact eval_offset_addressing_total_32 _ _ _ _ _ _ H0
  · cases H

/-- Operations that are so cheap to recompute that CSE should not factor them out. -/

def is_trivial_op (op : operation) : Bool :=
  match op with
  | Omove => true
  | Ointconst _ => true
  | Olongconst _ => true
  | Olea (Aglobal _ _) => true
  | Olea (Ainstack _) => true
  | Oleal (Aglobal _ _) => true
  | Oleal (Ainstack _) => true
  | _ => false

/-- Operations that depend on the memory state. -/

def condition_depends_on_memory (c : condition) : Bool :=
  match c with
  | Ccompu _ => !Archi.ptr64
  | Ccompuimm _ _ => !Archi.ptr64
  | Ccomplu _ => Archi.ptr64
  | Ccompluimm _ _ => Archi.ptr64
  | _ => false

def op_depends_on_memory (op : operation) : Bool :=
  match op with
  | Ocmp c => condition_depends_on_memory c
  | Osel c _ => condition_depends_on_memory c
  | _ => false

theorem condition_depends_on_memory_correct :
    ∀ c args m1 m2,
    condition_depends_on_memory c = false →
    eval_condition c args m1 = eval_condition c args m2 := by
  intro c args m1 m2 h
  cases c <;> simp [condition_depends_on_memory, Archi.ptr64] at h <;>
    rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, args⟩⟩⟩ <;> rfl

theorem op_depends_on_memory_correct :
    ∀ {F V : Type} (ge : Globalenvs.Genv.t F V) sp op args m1 m2,
    op_depends_on_memory op = false →
    eval_operation ge sp op args m1 = eval_operation ge sp op args m2 := by
  intro F V ge sp op args m1 m2 h
  cases op <;> try rfl
  · simp only [op_depends_on_memory] at h
    simp only [eval_operation, condition_depends_on_memory_correct _ args m1 m2 h]
  · simp only [op_depends_on_memory] at h
    rcases args with _ | ⟨a, _ | ⟨b, args⟩⟩ <;> try rfl
    simp only [eval_operation, condition_depends_on_memory_correct _ args m1 m2 h]

/-- Global variables mentioned in an operation or addressing mode -/

def globals_addressing (addr : addressing) : List AST.ident :=
  match addr with
  | Aglobal s _ => [s]
  | Abased s _ => [s]
  | Abasedscaled _ s _ => [s]
  | _ => []

def globals_operation (op : operation) : List AST.ident :=
  match op with
  | Oindirectsymbol s => [s]
  | Olea addr => globals_addressing addr
  | Oleal addr => globals_addressing addr
  | _ => []

/-! # Invariance and compatibility properties. -/

/-! `eval_operation` and `eval_addressing` depend on a global environment
  for resolving references to global symbols.  We show that they give
  the same results if a global environment is replaced by another that
  assigns the same addresses to the same symbols. -/

section GENV_TRANSF

variable {F1 F2 V1 V2 : Type}
variable {ge1 : Globalenvs.Genv.t F1 V1}
variable {ge2 : Globalenvs.Genv.t F2 V2}
variable (agree_on_symbols : ∀ (s : AST.ident), Globalenvs.Genv.find_symbol ge2 s = Globalenvs.Genv.find_symbol ge1 s)

-- Lean: Rocq's `unfold Genv.symbol_address; rewrite agree_on_symbols`.
include agree_on_symbols in
private theorem symbol_address_preserved (id : AST.ident) (ofs : Ptrofs) :
    Globalenvs.Genv.symbol_address ge2 id ofs = Globalenvs.Genv.symbol_address ge1 id ofs := by
  simp only [Globalenvs.Genv.symbol_address, agree_on_symbols]

include agree_on_symbols in
theorem eval_addressing32_preserved :
    ∀ sp addr vl, eval_addressing32 ge2 sp addr vl = eval_addressing32 ge1 sp addr vl := by
  intro sp addr vl
  cases addr <;> simp only [eval_addressing32, symbol_address_preserved agree_on_symbols]

include agree_on_symbols in
theorem eval_addressing64_preserved :
    ∀ sp addr vl, eval_addressing64 ge2 sp addr vl = eval_addressing64 ge1 sp addr vl := by
  intro sp addr vl
  cases addr <;> simp only [eval_addressing64, symbol_address_preserved agree_on_symbols]

include agree_on_symbols in
theorem eval_addressing_preserved :
    ∀ sp addr vl, eval_addressing ge2 sp addr vl = eval_addressing ge1 sp addr vl := by
  intro sp addr vl
  simp only [eval_addressing, eval_addressing32_preserved agree_on_symbols,
    eval_addressing64_preserved agree_on_symbols]

include agree_on_symbols in
theorem eval_operation_preserved :
    ∀ sp op vl m, eval_operation ge2 sp op vl m = eval_operation ge1 sp op vl m := by
  intro sp op vl m
  cases op <;> simp only [eval_operation, symbol_address_preserved agree_on_symbols,
    eval_addressing32_preserved agree_on_symbols, eval_addressing64_preserved agree_on_symbols]

end GENV_TRANSF

/-! Compatibility of the evaluation functions with value injections. -/

section EVAL_COMPAT

variable {F1 F2 V1 V2 : Type}
variable {ge1 : Globalenvs.Genv.t F1 V1}
variable {ge2 : Globalenvs.Genv.t F2 V2}
variable {f : meminj}
variable {m1 : Mem.mem}
variable {m2 : Mem.mem}

variable (valid_pointer_inj :
  ∀ b1 ofs b2 delta,
  f b1 = some (b2, delta) →
  Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
  Mem.valid_pointer m2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)

variable (weak_valid_pointer_inj :
  ∀ b1 ofs b2 delta,
  f b1 = some (b2, delta) →
  Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
  Mem.weak_valid_pointer m2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)

variable (weak_valid_pointer_no_overflow :
  ∀ b1 ofs b2 delta,
  f b1 = some (b2, delta) →
  Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
  0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
  Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤ Ptrofs.max_unsigned)

variable (valid_different_pointers_inj :
  ∀ b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
  b1 ≠ b2 →
  Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs1) = true →
  Mem.valid_pointer m1 b2 (Ptrofs.unsigned ofs2) = true →
  f b1 = some (b1', delta1) →
  f b2 = some (b2', delta2) →
  b1' ≠ b2' ∨
  Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠ Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2)))

-- Rocq: Ltac InvInject := match goal with | [ H: Val.inject _ (Vint _) _ |- _ ] => inv H; InvInject | [ H: Val.inject _ (Vfloat _) _ |- _ ] => inv H; InvInject | [ H: Val.inject _ (Vptr _ _) _ |- _ ] => inv H; InvInject | [ H: Val.inject_list _ nil _ |- _ ] => inv H; InvInject | [ H: Val.inject_list _ (_ :: _) _ |- _ ] => inv H; InvInject | _ => idtac end.

-- Lean: `Val.cmplu_bool_inject` of Values.v instantiated with the section hypotheses (Rocq:
-- `eauto 3 using Val.cmplu_bool_inject, Mem.valid_pointer_implies`).
include valid_pointer_inj weak_valid_pointer_inj weak_valid_pointer_no_overflow
  valid_different_pointers_inj in
private theorem cmplu_bool_inj :
    ∀ c v1 v2 v1' v2' b,
    Val.inject f v1 v1' → Val.inject f v2 v2' →
    Val.cmplu_bool (Mem.valid_pointer m1) c v1 v2 = some b →
    Val.cmplu_bool (Mem.valid_pointer m2) c v1' v2' = some b :=
  Val.cmplu_bool_inject f _ _ valid_pointer_inj
    (fun b1 ofs b2 delta h hw => by
      have := weak_valid_pointer_inj b1 ofs b2 delta h (by simpa [Mem.weak_valid_pointer] using hw)
      simpa [Mem.weak_valid_pointer] using this)
    (fun b1 ofs b2 delta h hw =>
      weak_valid_pointer_no_overflow b1 ofs b2 delta h (by simpa [Mem.weak_valid_pointer] using hw))
    valid_different_pointers_inj

include valid_pointer_inj weak_valid_pointer_inj weak_valid_pointer_no_overflow
  valid_different_pointers_inj in
theorem eval_condition_inj :
    ∀ cond vl1 vl2 b,
    Val.inject_list f vl1 vl2 →
    eval_condition cond vl1 m1 = some b →
    eval_condition cond vl2 m2 = some b := by
  intro cond vl1 vl2 b H H0
  rcases H with _ | ⟨A1, _ | ⟨A2, _ | ⟨A3, H⟩⟩⟩ <;> cases cond <;>
    simp only [eval_condition] at H0 ⊢ <;> (try cases H0)
  all_goals first
    | exact Val.cmp_bool_inject f _ _ _ _ _ _ A1 A2 H0
    | exact Val.cmp_bool_inject f _ _ _ _ _ _ A1 (Val.inject_int _) H0
    | exact Val.cmpu_bool_inject f _ _ _ _ _ _ _ _ A1 A2 H0
    | exact Val.cmpu_bool_inject f _ _ _ _ _ _ _ _ A1 (Val.inject_int _) H0
    | exact cmplu_bool_inj valid_pointer_inj weak_valid_pointer_inj weak_valid_pointer_no_overflow
        valid_different_pointers_inj _ _ _ _ _ _ A1 A2 H0
    | exact cmplu_bool_inj valid_pointer_inj weak_valid_pointer_inj weak_valid_pointer_no_overflow
        valid_different_pointers_inj _ _ _ _ _ _ A1 (Val.inject_long _) H0
    | (cases A1 <;> (try cases A2) <;> first
        | exact H0
        | (simp [Val.cmpl_bool, Val.cmpf_bool, Val.cmpfs_bool, Val.maskzero_bool, option_map] at H0; done))

-- Rocq: Ltac TrivialExists := match goal with | [ |- exists v2, Some ?v1 = Some v2 /\ Val.inject _ _ v2 ] => exists v1; split; auto | _ => idtac end.

theorem eval_addressing32_inj :
    ∀ addr sp1 vl1 sp2 vl2 v1,
    (∀ id ofs,
        id ∈ globals_addressing addr →
        Val.inject f (Globalenvs.Genv.symbol_address ge1 id ofs) (Globalenvs.Genv.symbol_address ge2 id ofs)) →
    Val.inject f sp1 sp2 →
    Val.inject_list f vl1 vl2 →
    eval_addressing32 ge1 sp1 addr vl1 = some v1 →
    ∃ v2, eval_addressing32 ge2 sp2 addr vl2 = some v2 ∧ Val.inject f v1 v2 := by
  have A : ∀ v1 v2 v1' v2', Val.inject f v1 v1' → Val.inject f v2 v2' →
      Val.inject f (Val.mul v1 v2) (Val.mul v1' v2') := by
    intro v1 v2 v1' v2' h1 h2; cases h1 <;> cases h2 <;> simp only [Val.mul] <;> constructor
  intro addr sp1 vl1 sp2 vl2 v1 _ _ H1 H2
  rcases H1 with _ | ⟨A1, _ | ⟨A2, _ | ⟨A3, H1⟩⟩⟩ <;> cases addr <;>
    simp only [eval_addressing32, Archi.ptr64, if_true, reduceCtorEq, Option.some.injEq] at H2 ⊢ <;>
    subst H2 <;> refine ⟨_, rfl, ?_⟩
  all_goals (repeat first
    | exact Val.inject_int _
    | assumption
    | apply Val.add_inject f
    | apply A)

theorem eval_addressing64_inj :
    ∀ addr sp1 vl1 sp2 vl2 v1,
    (∀ id ofs,
        id ∈ globals_addressing addr →
        Val.inject f (Globalenvs.Genv.symbol_address ge1 id ofs) (Globalenvs.Genv.symbol_address ge2 id ofs)) →
    Val.inject f sp1 sp2 →
    Val.inject_list f vl1 vl2 →
    eval_addressing64 ge1 sp1 addr vl1 = some v1 →
    ∃ v2, eval_addressing64 ge2 sp2 addr vl2 = some v2 ∧ Val.inject f v1 v2 := by
  have A : ∀ v1 v2 v1' v2', Val.inject f v1 v1' → Val.inject f v2 v2' →
      Val.inject f (Val.mull v1 v2) (Val.mull v1' v2') := by
    intro v1 v2 v1' v2' h1 h2; cases h1 <;> cases h2 <;> simp only [Val.mull] <;> constructor
  intro addr sp1 vl1 sp2 vl2 v1 GL H0 H1 H2
  rcases H1 with _ | ⟨A1, _ | ⟨A2, _ | ⟨A3, H1⟩⟩⟩ <;> cases addr <;>
    simp only [eval_addressing64, Archi.ptr64, if_true, reduceCtorEq, Option.some.injEq] at H2 ⊢ <;>
    subst H2 <;> refine ⟨_, rfl, ?_⟩
  all_goals (repeat first
    | exact Val.inject_long _
    | assumption
    | exact GL _ _ (by simp [globals_addressing])
    | exact Val.offset_ptr_inject f _ _ _ H0
    | apply Val.addl_inject f
    | apply A)

theorem eval_addressing_inj :
    ∀ addr sp1 vl1 sp2 vl2 v1,
    (∀ id ofs,
        id ∈ globals_addressing addr →
        Val.inject f (Globalenvs.Genv.symbol_address ge1 id ofs) (Globalenvs.Genv.symbol_address ge2 id ofs)) →
    Val.inject f sp1 sp2 →
    Val.inject_list f vl1 vl2 →
    eval_addressing ge1 sp1 addr vl1 = some v1 →
    ∃ v2, eval_addressing ge2 sp2 addr vl2 = some v2 ∧ Val.inject f v1 v2 := by
  intro addr sp1 vl1 sp2 vl2 v1 GL H0 H1 H2
  simp only [eval_addressing, Archi.ptr64, if_true] at H2 ⊢
  exact eval_addressing64_inj addr sp1 vl1 sp2 vl2 v1 GL H0 H1 H2

-- Lean: the shapes of the clauses of `eval_operation`, and the closing steps (Rocq: `FuncInv;
-- InvInject; TrivialExists` and the per-operator `inv H4; simpl; auto`).
private theorem inj_op0 {v v' : val} (hv : Val.inject f v v') {vl1 vl2 : List val} {v1 : val}
    (E : (match vl1 with | [] => some v | _ => none) = some v1)
    (H : Val.inject_list f vl1 vl2) :
    ∃ v2, (match vl2 with | [] => some v' | _ => none) = some v2 ∧ Val.inject f v1 v2 := by
  rcases H with _ | ⟨A1, H⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at E
  subst E; exact ⟨_, rfl, hv⟩

-- Lean: see `inj_op0`.
private theorem inj_op1 (g : val → val) (hg : ∀ a a', Val.inject f a a' → Val.inject f (g a) (g a'))
    {vl1 vl2 : List val} {v1 : val}
    (E : (match vl1 with | [a] => some (g a) | _ => none) = some v1)
    (H : Val.inject_list f vl1 vl2) :
    ∃ v2, (match vl2 with | [a] => some (g a) | _ => none) = some v2 ∧ Val.inject f v1 v2 := by
  rcases H with _ | ⟨A1, _ | ⟨A2, H⟩⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at E
  subst E; exact ⟨_, rfl, hg _ _ A1⟩

-- Lean: see `inj_op0`.
private theorem inj_op1p (g : val → Option val)
    (hg : ∀ a a' r, Val.inject f a a' → g a = some r → ∃ r', g a' = some r' ∧ Val.inject f r r')
    {vl1 vl2 : List val} {v1 : val}
    (E : (match vl1 with | [a] => g a | _ => none) = some v1)
    (H : Val.inject_list f vl1 vl2) :
    ∃ v2, (match vl2 with | [a] => g a | _ => none) = some v2 ∧ Val.inject f v1 v2 := by
  rcases H with _ | ⟨A1, _ | ⟨A2, H⟩⟩ <;> simp only [reduceCtorEq] at E
  exact hg _ _ _ A1 E

-- Lean: see `inj_op0`.
private theorem inj_op2 (g : val → val → val)
    (hg : ∀ a a' b b', Val.inject f a a' → Val.inject f b b' → Val.inject f (g a b) (g a' b'))
    {vl1 vl2 : List val} {v1 : val}
    (E : (match vl1 with | [a, b] => some (g a b) | _ => none) = some v1)
    (H : Val.inject_list f vl1 vl2) :
    ∃ v2, (match vl2 with | [a, b] => some (g a b) | _ => none) = some v2 ∧ Val.inject f v1 v2 := by
  rcases H with _ | ⟨A1, _ | ⟨A2, _ | ⟨A3, H⟩⟩⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at E
  subst E; exact ⟨_, rfl, hg _ _ _ _ A1 A2⟩

-- Lean: see `inj_op0`.
private theorem inj_op2p (g : val → val → Option val)
    (hg : ∀ a a' b b' r, Val.inject f a a' → Val.inject f b b' → g a b = some r →
      ∃ r', g a' b' = some r' ∧ Val.inject f r r')
    {vl1 vl2 : List val} {v1 : val}
    (E : (match vl1 with | [a, b] => g a b | _ => none) = some v1)
    (H : Val.inject_list f vl1 vl2) :
    ∃ v2, (match vl2 with | [a, b] => g a b | _ => none) = some v2 ∧ Val.inject f v1 v2 := by
  rcases H with _ | ⟨A1, _ | ⟨A2, _ | ⟨A3, H⟩⟩⟩ <;> simp only [reduceCtorEq] at E
  exact hg _ _ _ _ _ A1 A2 E

-- Lean: see `inj_op0`.
local macro "inj_close" : tactic => `(tactic| first | constructor | (split <;> constructor))

-- Lean: see `inj_op0` (`r`, `hr`: the result and its equation).
set_option hygiene false in
local macro "inj_partial_close" : tactic => `(tactic| first
  | (cases hr; done)
  | exact ⟨r, hr, by split at hr <;> cases hr <;> constructor⟩
  | exact ⟨r, hr, by cases hr; constructor⟩)

include valid_pointer_inj weak_valid_pointer_inj weak_valid_pointer_no_overflow
  valid_different_pointers_inj in
theorem eval_operation_inj :
    ∀ op sp1 vl1 sp2 vl2 v1,
    (∀ id ofs,
        id ∈ globals_operation op →
        Val.inject f (Globalenvs.Genv.symbol_address ge1 id ofs) (Globalenvs.Genv.symbol_address ge2 id ofs)) →
    Val.inject f sp1 sp2 →
    Val.inject_list f vl1 vl2 →
    eval_operation ge1 sp1 op vl1 m1 = some v1 →
    ∃ v2, eval_operation ge2 sp2 op vl2 m2 = some v2 ∧ Val.inject f v1 v2 := by
  intro op sp1 vl1 sp2 vl2 v1 GL H0 H1 H2
  cases op with
  | Omove =>
    exact inj_op1 (fun a => a) (fun _ _ h => h) H2 H1
  | Ointconst n =>
    exact inj_op0 (Val.inject_int n) H2 H1
  | Olongconst n =>
    exact inj_op0 (Val.inject_long n) H2 H1
  | Ofloatconst n =>
    exact inj_op0 (Val.inject_float n) H2 H1
  | Osingleconst n =>
    exact inj_op0 (Val.inject_single n) H2 H1
  | Oindirectsymbol id =>
    exact inj_op0 (GL id Ptrofs.zero (by simp [globals_operation])) H2 H1
  | Ocast8signed =>
    exact inj_op1 (Val.sign_ext 8)
      (fun _ _ h => by cases h <;> simp only [Val.sign_ext] <;> inj_close) H2 H1
  | Ocast8unsigned =>
    exact inj_op1 (Val.zero_ext 8)
      (fun _ _ h => by cases h <;> simp only [Val.zero_ext] <;> inj_close) H2 H1
  | Ocast16signed =>
    exact inj_op1 (Val.sign_ext 16)
      (fun _ _ h => by cases h <;> simp only [Val.sign_ext] <;> inj_close) H2 H1
  | Ocast16unsigned =>
    exact inj_op1 (Val.zero_ext 16)
      (fun _ _ h => by cases h <;> simp only [Val.zero_ext] <;> inj_close) H2 H1
  | Oneg =>
    exact inj_op1 Val.neg
      (fun _ _ h => by cases h <;> simp only [Val.neg] <;> inj_close) H2 H1
  | Omulimm n =>
    exact inj_op1 (fun a => Val.mul a (Vint n))
      (fun _ _ h => by cases h <;> simp only [Val.mul] <;> inj_close) H2 H1
  | Oandimm n =>
    exact inj_op1 (fun a => Val.and a (Vint n))
      (fun _ _ h => by cases h <;> simp only [Val.and] <;> inj_close) H2 H1
  | Oorimm n =>
    exact inj_op1 (fun a => Val.or a (Vint n))
      (fun _ _ h => by cases h <;> simp only [Val.or] <;> inj_close) H2 H1
  | Oxorimm n =>
    exact inj_op1 (fun a => Val.xor a (Vint n))
      (fun _ _ h => by cases h <;> simp only [Val.xor] <;> inj_close) H2 H1
  | Onot =>
    exact inj_op1 Val.notint
      (fun _ _ h => by cases h <;> simp only [Val.notint] <;> inj_close) H2 H1
  | Oshlimm n =>
    exact inj_op1 (fun a => Val.shl a (Vint n))
      (fun _ _ h => by cases h <;> simp only [Val.shl] <;> inj_close) H2 H1
  | Oshrimm n =>
    exact inj_op1 (fun a => Val.shr a (Vint n))
      (fun _ _ h => by cases h <;> simp only [Val.shr] <;> inj_close) H2 H1
  | Oshruimm n =>
    exact inj_op1 (fun a => Val.shru a (Vint n))
      (fun _ _ h => by cases h <;> simp only [Val.shru] <;> inj_close) H2 H1
  | Ororimm n =>
    exact inj_op1 (fun a => Val.ror a (Vint n))
      (fun _ _ h => by cases h <;> simp only [Val.ror] <;> inj_close) H2 H1
  | Olowlong =>
    exact inj_op1 Val.loword
      (fun _ _ h => by cases h <;> simp only [Val.loword] <;> inj_close) H2 H1
  | Ohighlong =>
    exact inj_op1 Val.hiword
      (fun _ _ h => by cases h <;> simp only [Val.hiword] <;> inj_close) H2 H1
  | Ocast32signed =>
    exact inj_op1 Val.longofint
      (fun _ _ h => by cases h <;> simp only [Val.longofint] <;> inj_close) H2 H1
  | Ocast32unsigned =>
    exact inj_op1 Val.longofintu
      (fun _ _ h => by cases h <;> simp only [Val.longofintu] <;> inj_close) H2 H1
  | Onegl =>
    exact inj_op1 Val.negl
      (fun _ _ h => by cases h <;> simp only [Val.negl] <;> inj_close) H2 H1
  | Omullimm n =>
    exact inj_op1 (fun a => Val.mull a (Vlong n))
      (fun _ _ h => by cases h <;> simp only [Val.mull] <;> inj_close) H2 H1
  | Oandlimm n =>
    exact inj_op1 (fun a => Val.andl a (Vlong n))
      (fun _ _ h => by cases h <;> simp only [Val.andl] <;> inj_close) H2 H1
  | Oorlimm n =>
    exact inj_op1 (fun a => Val.orl a (Vlong n))
      (fun _ _ h => by cases h <;> simp only [Val.orl] <;> inj_close) H2 H1
  | Oxorlimm n =>
    exact inj_op1 (fun a => Val.xorl a (Vlong n))
      (fun _ _ h => by cases h <;> simp only [Val.xorl] <;> inj_close) H2 H1
  | Onotl =>
    exact inj_op1 Val.notl
      (fun _ _ h => by cases h <;> simp only [Val.notl] <;> inj_close) H2 H1
  | Oshllimm n =>
    exact inj_op1 (fun a => Val.shll a (Vint n))
      (fun _ _ h => by cases h <;> simp only [Val.shll] <;> inj_close) H2 H1
  | Oshrlimm n =>
    exact inj_op1 (fun a => Val.shrl a (Vint n))
      (fun _ _ h => by cases h <;> simp only [Val.shrl] <;> inj_close) H2 H1
  | Oshrluimm n =>
    exact inj_op1 (fun a => Val.shrlu a (Vint n))
      (fun _ _ h => by cases h <;> simp only [Val.shrlu] <;> inj_close) H2 H1
  | Ororlimm n =>
    exact inj_op1 (fun a => Val.rorl a (Vint n))
      (fun _ _ h => by cases h <;> simp only [Val.rorl] <;> inj_close) H2 H1
  | Onegf =>
    exact inj_op1 Val.negf
      (fun _ _ h => by cases h <;> simp only [Val.negf] <;> inj_close) H2 H1
  | Oabsf =>
    exact inj_op1 Val.absf
      (fun _ _ h => by cases h <;> simp only [Val.absf] <;> inj_close) H2 H1
  | Onegfs =>
    exact inj_op1 Val.negfs
      (fun _ _ h => by cases h <;> simp only [Val.negfs] <;> inj_close) H2 H1
  | Oabsfs =>
    exact inj_op1 Val.absfs
      (fun _ _ h => by cases h <;> simp only [Val.absfs] <;> inj_close) H2 H1
  | Osingleoffloat =>
    exact inj_op1 Val.singleoffloat
      (fun _ _ h => by cases h <;> simp only [Val.singleoffloat] <;> inj_close) H2 H1
  | Ofloatofsingle =>
    exact inj_op1 Val.floatofsingle
      (fun _ _ h => by cases h <;> simp only [Val.floatofsingle] <;> inj_close) H2 H1
  | Oaddlimm n =>
    exact inj_op1 (fun a => Val.addl a (Vlong n)) (fun _ _ h => Val.addl_inject f _ _ _ _ h (Val.inject_long n)) H2 H1
  | Omul =>
    exact inj_op2 Val.mul
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.mul] <;> inj_close) H2 H1
  | Omulhs =>
    exact inj_op2 Val.mulhs
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.mulhs] <;> inj_close) H2 H1
  | Omulhu =>
    exact inj_op2 Val.mulhu
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.mulhu] <;> inj_close) H2 H1
  | Oand =>
    exact inj_op2 Val.and
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.and] <;> inj_close) H2 H1
  | Oor =>
    exact inj_op2 Val.or
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.or] <;> inj_close) H2 H1
  | Oxor =>
    exact inj_op2 Val.xor
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.xor] <;> inj_close) H2 H1
  | Oshl =>
    exact inj_op2 Val.shl
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.shl] <;> inj_close) H2 H1
  | Oshr =>
    exact inj_op2 Val.shr
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.shr] <;> inj_close) H2 H1
  | Oshru =>
    exact inj_op2 Val.shru
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.shru] <;> inj_close) H2 H1
  | Oshldimm n =>
    exact inj_op2 (fun a b => Val.or (Val.shl a (Vint n)) (Val.shru b (Vint (Int.sub Int.iwordsize n))))
      (fun a a' b b' ha hb => by
        have h1 : Val.inject f (Val.shl a (Vint n)) (Val.shl a' (Vint n)) := by
          cases ha <;> simp only [Val.shl] <;> inj_close
        have h2 : Val.inject f (Val.shru b (Vint (Int.sub Int.iwordsize n)))
            (Val.shru b' (Vint (Int.sub Int.iwordsize n))) := by
          cases hb <;> simp only [Val.shru] <;> inj_close
        generalize Val.shl a (Vint n) = x, Val.shl a' (Vint n) = x' at h1
        generalize Val.shru b _ = y, Val.shru b' _ = y' at h2
        cases h1 <;> cases h2 <;> simp only [Val.or] <;> inj_close) H2 H1
  | Omakelong =>
    exact inj_op2 Val.longofwords
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.longofwords] <;> inj_close) H2 H1
  | Omull =>
    exact inj_op2 Val.mull
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.mull] <;> inj_close) H2 H1
  | Omullhs =>
    exact inj_op2 Val.mullhs
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.mullhs] <;> inj_close) H2 H1
  | Omullhu =>
    exact inj_op2 Val.mullhu
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.mullhu] <;> inj_close) H2 H1
  | Oandl =>
    exact inj_op2 Val.andl
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.andl] <;> inj_close) H2 H1
  | Oorl =>
    exact inj_op2 Val.orl
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.orl] <;> inj_close) H2 H1
  | Oxorl =>
    exact inj_op2 Val.xorl
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.xorl] <;> inj_close) H2 H1
  | Oshll =>
    exact inj_op2 Val.shll
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.shll] <;> inj_close) H2 H1
  | Oshrl =>
    exact inj_op2 Val.shrl
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.shrl] <;> inj_close) H2 H1
  | Oshrlu =>
    exact inj_op2 Val.shrlu
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.shrlu] <;> inj_close) H2 H1
  | Oaddf =>
    exact inj_op2 Val.addf
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.addf] <;> inj_close) H2 H1
  | Osubf =>
    exact inj_op2 Val.subf
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.subf] <;> inj_close) H2 H1
  | Omulf =>
    exact inj_op2 Val.mulf
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.mulf] <;> inj_close) H2 H1
  | Odivf =>
    exact inj_op2 Val.divf
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.divf] <;> inj_close) H2 H1
  | Omaxf =>
    exact inj_op2 maxf
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [maxf] <;> inj_close) H2 H1
  | Ominf =>
    exact inj_op2 minf
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [minf] <;> inj_close) H2 H1
  | Oaddfs =>
    exact inj_op2 Val.addfs
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.addfs] <;> inj_close) H2 H1
  | Osubfs =>
    exact inj_op2 Val.subfs
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.subfs] <;> inj_close) H2 H1
  | Omulfs =>
    exact inj_op2 Val.mulfs
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.mulfs] <;> inj_close) H2 H1
  | Odivfs =>
    exact inj_op2 Val.divfs
      (fun _ _ _ _ ha hb => by cases ha <;> cases hb <;> simp only [Val.divfs] <;> inj_close) H2 H1
  | Osub =>
    exact inj_op2 Val.sub (fun _ _ _ _ ha hb => Val.sub_inject f _ _ _ _ ha hb) H2 H1
  | Osubl =>
    exact inj_op2 Val.subl (fun _ _ _ _ ha hb => Val.subl_inject f _ _ _ _ ha hb) H2 H1
  | Odiv =>
    exact inj_op2p Val.divs
      (fun _ _ _ _ r ha hb hr => by cases ha <;> cases hb <;> simp only [Val.divs] at hr ⊢ <;> inj_partial_close) H2 H1
  | Odivu =>
    exact inj_op2p Val.divu
      (fun _ _ _ _ r ha hb hr => by cases ha <;> cases hb <;> simp only [Val.divu] at hr ⊢ <;> inj_partial_close) H2 H1
  | Omod =>
    exact inj_op2p Val.mods
      (fun _ _ _ _ r ha hb hr => by cases ha <;> cases hb <;> simp only [Val.mods] at hr ⊢ <;> inj_partial_close) H2 H1
  | Omodu =>
    exact inj_op2p Val.modu
      (fun _ _ _ _ r ha hb hr => by cases ha <;> cases hb <;> simp only [Val.modu] at hr ⊢ <;> inj_partial_close) H2 H1
  | Odivl =>
    exact inj_op2p Val.divls
      (fun _ _ _ _ r ha hb hr => by cases ha <;> cases hb <;> simp only [Val.divls] at hr ⊢ <;> inj_partial_close) H2 H1
  | Odivlu =>
    exact inj_op2p Val.divlu
      (fun _ _ _ _ r ha hb hr => by cases ha <;> cases hb <;> simp only [Val.divlu] at hr ⊢ <;> inj_partial_close) H2 H1
  | Omodl =>
    exact inj_op2p Val.modls
      (fun _ _ _ _ r ha hb hr => by cases ha <;> cases hb <;> simp only [Val.modls] at hr ⊢ <;> inj_partial_close) H2 H1
  | Omodlu =>
    exact inj_op2p Val.modlu
      (fun _ _ _ _ r ha hb hr => by cases ha <;> cases hb <;> simp only [Val.modlu] at hr ⊢ <;> inj_partial_close) H2 H1
  | Oshrximm n =>
    exact inj_op1p (fun a => Val.shrx a (Vint n))
      (fun _ _ r h hr => by cases h <;> simp only [Val.shrx] at hr ⊢ <;> inj_partial_close) H2 H1
  | Oshrxlimm n =>
    exact inj_op1p (fun a => Val.shrxl a (Vint n))
      (fun _ _ r h hr => by cases h <;> simp only [Val.shrxl] at hr ⊢ <;> inj_partial_close) H2 H1
  | Ointoffloat =>
    exact inj_op1p Val.intoffloat
      (fun _ _ r h hr => by cases h <;> simp only [Val.intoffloat, option_map] at hr ⊢ <;> inj_partial_close) H2 H1
  | Ofloatofint =>
    exact inj_op1p Val.floatofint
      (fun _ _ r h hr => by cases h <;> simp only [Val.floatofint] at hr ⊢ <;> inj_partial_close) H2 H1
  | Ointofsingle =>
    exact inj_op1p Val.intofsingle
      (fun _ _ r h hr => by cases h <;> simp only [Val.intofsingle, option_map] at hr ⊢ <;> inj_partial_close) H2 H1
  | Osingleofint =>
    exact inj_op1p Val.singleofint
      (fun _ _ r h hr => by cases h <;> simp only [Val.singleofint] at hr ⊢ <;> inj_partial_close) H2 H1
  | Olongoffloat =>
    exact inj_op1p Val.longoffloat
      (fun _ _ r h hr => by cases h <;> simp only [Val.longoffloat, option_map] at hr ⊢ <;> inj_partial_close) H2 H1
  | Ofloatoflong =>
    exact inj_op1p Val.floatoflong
      (fun _ _ r h hr => by cases h <;> simp only [Val.floatoflong] at hr ⊢ <;> inj_partial_close) H2 H1
  | Olongofsingle =>
    exact inj_op1p Val.longofsingle
      (fun _ _ r h hr => by cases h <;> simp only [Val.longofsingle, option_map] at hr ⊢ <;> inj_partial_close) H2 H1
  | Osingleoflong =>
    exact inj_op1p Val.singleoflong
      (fun _ _ r h hr => by cases h <;> simp only [Val.singleoflong] at hr ⊢ <;> inj_partial_close) H2 H1
  | Olea addr =>
    exact eval_addressing32_inj addr sp1 vl1 sp2 vl2 v1
      (fun id ofs h => GL id ofs (by simpa [globals_operation] using h)) H0 H1 H2
  | Oleal addr =>
    exact eval_addressing64_inj addr sp1 vl1 sp2 vl2 v1
      (fun id ofs h => GL id ofs (by simpa [globals_operation] using h)) H0 H1 H2
  | Ocmp c =>
    have E : Val.of_optbool (eval_condition c vl1 m1) = v1 := Option.some.inj H2
    subst E
    refine ⟨_, rfl, ?_⟩
    cases h : eval_condition c vl1 m1 with
    | none => exact Val.val_inject_undef _
    | some b =>
      rw [eval_condition_inj valid_pointer_inj weak_valid_pointer_inj weak_valid_pointer_no_overflow valid_different_pointers_inj c vl1 vl2 b H1 h]
      cases b <;> constructor
  | Osel c ty =>
    rcases H1 with _ | ⟨A1, _ | ⟨A2, H1⟩⟩
    · cases H2
    · cases H2
    · have E := Option.some.inj H2
      subst E
      refine ⟨_, rfl, Val.select_inject f _ _ _ _ _ _ ty ?_ A1 A2⟩
      rename_i vl1' vl2'
      cases h : eval_condition c vl1' m1 with
      | none => exact Or.inl rfl
      | some b => exact Or.inr (eval_condition_inj valid_pointer_inj weak_valid_pointer_inj weak_valid_pointer_no_overflow valid_different_pointers_inj c vl1' vl2' b H1 h).symm


end EVAL_COMPAT

/-! Compatibility of the evaluation functions with the ``is less defined'' relation over values. -/

section EVAL_LESSDEF

variable {F V : Type}
variable (genv : Globalenvs.Genv.t F V)

theorem valid_pointer_extends :
    ∀ m1 m2, Mem.«extends» m1 m2 →
    ∀ b1 ofs b2 delta,
    some (b1, 0) = some (b2, delta) →
    Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
    Mem.valid_pointer m2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true := by
  intro m1 m2 H b1 ofs b2 delta H0 H1
  cases H0
  rw [show Ptrofs.repr 0 = Ptrofs.zero from rfl, Ptrofs.add_zero]
  exact Mem.valid_pointer_extends _ _ _ _ H H1

theorem weak_valid_pointer_extends :
    ∀ m1 m2, Mem.«extends» m1 m2 →
    ∀ b1 ofs b2 delta,
    some (b1, 0) = some (b2, delta) →
    Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
    Mem.weak_valid_pointer m2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true := by
  intro m1 m2 H b1 ofs b2 delta H0 H1
  cases H0
  rw [show Ptrofs.repr 0 = Ptrofs.zero from rfl, Ptrofs.add_zero]
  exact Mem.weak_valid_pointer_extends _ _ _ _ H H1

theorem weak_valid_pointer_no_overflow_extends :
    ∀ m1 b1 ofs b2 delta,
    some (b1, 0) = some (b2, delta) →
    Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
    0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
    Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤ Ptrofs.max_unsigned := by
  intro m1 b1 ofs b2 delta H _
  cases H
  rw [show Ptrofs.unsigned (Ptrofs.repr 0) = 0 from rfl, _root_.Int.add_zero]
  exact Ptrofs.unsigned_range_2 ofs

theorem valid_different_pointers_extends :
    ∀ m1 b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
    b1 ≠ b2 →
    Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs1) = true →
    Mem.valid_pointer m1 b2 (Ptrofs.unsigned ofs2) = true →
    some (b1, 0) = some (b1', delta1) →
    some (b2, 0) = some (b2', delta2) →
    b1' ≠ b2' ∨
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠ Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2)) := by
  intro m1 b1 ofs1 b2 ofs2 b1' delta1 b2' delta2 H _ _ H2 H3
  cases H2; cases H3
  exact Or.inl H

theorem eval_condition_lessdef :
    ∀ cond vl1 vl2 b m1 m2,
    Val.lessdef_list vl1 vl2 →
    Mem.«extends» m1 m2 →
    eval_condition cond vl1 m1 = some b →
    eval_condition cond vl2 m2 = some b := by
  intro cond vl1 vl2 b m1 m2 H H0 H1
  exact eval_condition_inj (f := fun b => some (b, 0)) (m1 := m1)
    (valid_pointer_extends m1 m2 H0) (weak_valid_pointer_extends m1 m2 H0)
    (weak_valid_pointer_no_overflow_extends m1) (valid_different_pointers_extends m1)
    cond vl1 vl2 b ((val_inject_list_lessdef vl1 vl2).mp H) H1

theorem eval_operation_lessdef :
    ∀ sp op vl1 vl2 v1 m1 m2,
    Val.lessdef_list vl1 vl2 →
    Mem.«extends» m1 m2 →
    eval_operation genv sp op vl1 m1 = some v1 →
    ∃ v2, eval_operation genv sp op vl2 m2 = some v2 ∧ Val.lessdef v1 v2 := by
  intro sp op vl1 vl2 v1 m1 m2 H H0 H1
  obtain ⟨v2, A, B⟩ := eval_operation_inj (f := fun b => some (b, 0)) (m1 := m1)
    (valid_pointer_extends m1 m2 H0) (weak_valid_pointer_extends m1 m2 H0)
    (weak_valid_pointer_no_overflow_extends m1) (valid_different_pointers_extends m1)
    op sp vl1 sp vl2 v1
    (fun _ _ _ => (val_inject_lessdef _ _).mp (Val.lessdef_refl _))
    ((val_inject_lessdef _ _).mp (Val.lessdef_refl _))
    ((val_inject_list_lessdef vl1 vl2).mp H) H1
  exact ⟨v2, A, (val_inject_lessdef _ _).mpr B⟩

theorem eval_addressing_lessdef :
    ∀ sp addr vl1 vl2 v1,
    Val.lessdef_list vl1 vl2 →
    eval_addressing genv sp addr vl1 = some v1 →
    ∃ v2, eval_addressing genv sp addr vl2 = some v2 ∧ Val.lessdef v1 v2 := by
  intro sp addr vl1 vl2 v1 H H0
  obtain ⟨v2, A, B⟩ := eval_addressing_inj (f := fun b => some (b, 0)) addr sp vl1 sp vl2 v1
    (fun _ _ _ => (val_inject_lessdef _ _).mp (Val.lessdef_refl _))
    ((val_inject_lessdef _ _).mp (Val.lessdef_refl _))
    ((val_inject_list_lessdef vl1 vl2).mp H) H0
  exact ⟨v2, A, (val_inject_lessdef _ _).mpr B⟩

end EVAL_LESSDEF

/-! Compatibility of the evaluation functions with memory injections. -/

section EVAL_INJECT

variable {F V : Type}
variable {genv : Globalenvs.Genv.t F V}
variable {f : meminj}
variable (globals : Events.meminj_preserves_globals genv f)
variable {sp1 : block}
variable {sp2 : block}
variable {delta : Int}
variable (sp_inj : f sp1 = some (sp2, delta))

include globals in
theorem symbol_address_inject :
    ∀ id ofs, Val.inject f (Globalenvs.Genv.symbol_address genv id ofs) (Globalenvs.Genv.symbol_address genv id ofs) := by
  intro id ofs
  unfold Globalenvs.Genv.symbol_address
  cases h : Globalenvs.Genv.find_symbol genv id with
  | none => exact Val.val_inject_undef _
  | some b =>
    exact Val.inject_ptr _ _ _ _ _ (globals.1 id b h)
      (by rw [show Ptrofs.repr 0 = Ptrofs.zero from rfl, Ptrofs.add_zero])

-- Lean: the four hypotheses of section `EVAL_COMPAT` for a memory injection (Rocq: the four
-- `intros; eapply Mem.*; eauto` lines of `eval_condition_inject` and `eval_operation_inject`).
private theorem inject_valid_pointer_hyps {m1 m2 : Mem.mem} (H : Mem.inject f m1 m2) :
    (∀ b1 ofs b2 delta, f b1 = some (b2, delta) →
      Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
      Mem.valid_pointer m2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true) ∧
    (∀ b1 ofs b2 delta, f b1 = some (b2, delta) →
      Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
      Mem.weak_valid_pointer m2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true) ∧
    (∀ b1 ofs b2 delta, f b1 = some (b2, delta) →
      Mem.weak_valid_pointer m1 b1 (Ptrofs.unsigned ofs) = true →
      0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
      Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤ Ptrofs.max_unsigned) ∧
    (∀ b1 ofs1 b2 ofs2 b1' delta1 b2' delta2, b1 ≠ b2 →
      Mem.valid_pointer m1 b1 (Ptrofs.unsigned ofs1) = true →
      Mem.valid_pointer m1 b2 (Ptrofs.unsigned ofs2) = true →
      f b1 = some (b1', delta1) → f b2 = some (b2', delta2) →
      b1' ≠ b2' ∨
      Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠
        Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2))) :=
  ⟨fun _ _ _ _ hf hv => Mem.valid_pointer_inject_val _ _ _ _ _ _ _ H hv (.inject_ptr _ _ _ _ _ hf rfl),
   fun _ _ _ _ hf hv => Mem.weak_valid_pointer_inject_val _ _ _ _ _ _ _ H hv (.inject_ptr _ _ _ _ _ hf rfl),
   fun _ _ _ _ hf hv => Mem.weak_valid_pointer_inject_no_overflow _ _ _ _ _ _ _ H hv hf,
   fun _ _ _ _ _ _ _ _ hne h1 h2 hf1 hf2 =>
     Mem.different_pointers_inject _ _ _ _ _ _ _ _ _ _ _ H hne h1 h2 hf1 hf2⟩

theorem eval_condition_inject :
    ∀ cond vl1 vl2 b m1 m2,
    Val.inject_list f vl1 vl2 →
    Mem.inject f m1 m2 →
    eval_condition cond vl1 m1 = some b →
    eval_condition cond vl2 m2 = some b := by
  intro cond vl1 vl2 b m1 m2 H H0 H1
  obtain ⟨A, B, C, D⟩ := inject_valid_pointer_hyps H0
  exact eval_condition_inj A B C D cond vl1 vl2 b H H1

-- Lean: `Vptr sp1 0` injects into `Vptr sp2 (repr delta)`.
include sp_inj in
private theorem sp_inject :
    Val.inject f (Vptr sp1 Ptrofs.zero) (Vptr sp2 (Ptrofs.repr delta)) :=
  Val.inject_ptr _ _ _ _ _ sp_inj (Ptrofs.add_zero_l _).symm

include globals sp_inj in
theorem eval_addressing_inject :
    ∀ addr vl1 vl2 v1,
    Val.inject_list f vl1 vl2 →
    eval_addressing genv (Vptr sp1 Ptrofs.zero) addr vl1 = some v1 →
    ∃ v2,
       eval_addressing genv (Vptr sp2 Ptrofs.zero) (shift_stack_addressing delta addr) vl2 = some v2
    ∧ Val.inject f v1 v2 := by
  intro addr vl1 vl2 v1 H H0
  rw [eval_shift_stack_addressing]
  exact eval_addressing_inj addr _ vl1 _ vl2 v1
    (fun _ _ _ => symbol_address_inject globals _ _) (sp_inject sp_inj) H H0

include globals sp_inj in
theorem eval_operation_inject :
    ∀ op vl1 vl2 v1 m1 m2,
    Val.inject_list f vl1 vl2 →
    Mem.inject f m1 m2 →
    eval_operation genv (Vptr sp1 Ptrofs.zero) op vl1 m1 = some v1 →
    ∃ v2,
       eval_operation genv (Vptr sp2 Ptrofs.zero) (shift_stack_operation delta op) vl2 m2 = some v2
    ∧ Val.inject f v1 v2 := by
  intro op vl1 vl2 v1 m1 m2 H H0 H1
  rw [eval_shift_stack_operation]
  obtain ⟨A, B, C, D⟩ := inject_valid_pointer_hyps H0
  exact eval_operation_inj A B C D op _ vl1 _ vl2 v1
    (fun _ _ _ => symbol_address_inject globals _ _) (sp_inject sp_inj) H H1

end EVAL_INJECT

/-! # Handling of builtin arguments -/

def builtin_arg_ok_1 {A : Type} (ba : AST.builtin_arg A) (c : AST.builtin_arg_constraint) :=
  match c, ba with
  | .OK_all, _ => true
  | .OK_const, .BA_int _ | .OK_const, .BA_long _
  | .OK_const, .BA_float _ | .OK_const, .BA_single _ => true
  | .OK_addrstack, .BA_addrstack _ => true
  | .OK_addressing, .BA_addrstack _ => true
  | .OK_addressing, .BA_addrglobal _ _ => true
  | .OK_addressing, .BA_addptr (.BA _) (.BA_int _)
  | .OK_addressing, .BA_addptr (.BA _) (.BA_long _) => true
  | _, _ => false

def builtin_arg_ok {A : Type} (ba : AST.builtin_arg A) (c : AST.builtin_arg_constraint) :=
  match ba with
  | .BA _ | .BA_splitlong (.BA _) (.BA _) => true
  | _ => builtin_arg_ok_1 ba c

end CompCert.Op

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
-- Rocq: Require Import Coqlib AST Integers Floats.
import CompCert.lib.Coqlib
import CompCert.common.AST
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.lean.support.IntegersPort

-- Lean port of CompCert 3.17 common/Values.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Values

/-! This module defines the type of values that is used in the dynamic
  semantics of all our intermediate languages. -/

-- Lean: only `Coqlib` and `Integers` are opened: AST and Floats are used qualified (`AST.typ`, ...)
-- or reached through `namespace CompCert` (`CFloat` is the type of lib/Floats' `float`), the `open`
-- of Rocq's `Require Import` line not restored yet (CONVENTIONS P10, revisited by wd-docs); the
-- constructors of `typ`, `xtype` and `memory_chunk` are opened by name from their types
-- (`CompCert.AST.typ`, ...; `Tptr` from `CompCert.AST`).
open CompCert.Coqlib CompCert.Integers
open CompCert.AST.typ (Tint Tfloat Tlong Tsingle Tany32 Tany64)
open CompCert.AST (Tptr)
open CompCert.AST.xtype (Xbool Xint8signed Xint8unsigned Xint16signed Xint16unsigned Xint Xfloat Xlong
  Xsingle Xptr Xany32 Xany64 Xvoid)
open CompCert.AST.memory_chunk (Mbool Mint8signed Mint8unsigned Mint16signed Mint16unsigned Mint32 Mint64
  Mfloat32 Mfloat64 Many32 Many64)

/-! Values. -/

abbrev block : Type := positive
abbrev eq_block := peq

/-- A value is either:
- a machine integer;
- a floating-point number;
- a pointer: a pair of a memory address and an integer offset with respect
  to this address;
- the `Vundef` value denoting an arbitrary bit pattern, such as the
  value of an uninitialized variable. -/
-- Lean: the argument types are written with the port's names `I32`, `I64`, `CFloat`, `CFloat32`,
-- `Ptrofs` for Rocq's `int`, `int64`, `float`, `float32`, `ptrofs` (the same types; the port's
-- names keep the dot notation `ofs.add` working, ADAPTATIONS.md "Integers").
inductive val : Type where
  | Vundef : val
  | Vint : I32 → val
  | Vlong : I64 → val
  | Vfloat : CFloat → val
  | Vsingle : CFloat32 → val
  | Vptr : block → Ptrofs → val
  deriving Inhabited, DecidableEq
export val (Vundef Vint Vlong Vfloat Vsingle Vptr)

def Vzero : val := Vint Int.zero
def Vone : val := Vint Int.one
def Vmone : val := Vint Int.mone

def Vtrue : val := Vint Int.one
def Vfalse : val := Vint Int.zero

def Vnullptr :=
  if Archi.ptr64 then Vlong Int64.zero else Vint Int.zero

def Vptrofs (n : ptrofs) :=
  if Archi.ptr64 then Vlong (Ptrofs.to_int64 n) else Vint (Ptrofs.to_int n)

/-! # Operations over values -/

/-! The module `Val` defines a number of arithmetic and logical operations
  over type `val`.  Most of these operations are straightforward extensions
  of the corresponding integer or floating-point operations. -/

namespace Val

-- Lean: `decide equality` is the derived instance `instDecidableEqVal` (floats are compared by
-- their bit patterns, i.e. `Float.eq_dec`).
abbrev eq : ∀ (x y : val), Decidable (x = y) := instDecidableEqVal
-- Rocq: Global Opaque eq.

def has_type (v : val) (t : AST.typ) : Prop :=
  match v, t with
  | Vundef, _ => True
  | Vint _, Tint => True
  | Vlong _, Tlong => True
  | Vfloat _, Tfloat => True
  | Vsingle _, Tsingle => True
  | Vptr _ _, Tint => Archi.ptr64 = false
  | Vptr _ _, Tlong => Archi.ptr64 = true
  | Vint _, Tany32 | Vsingle _, Tany32 => True
  | Vptr _ _, Tany32 => Archi.ptr64 = false
  | _, Tany64 => True
  | _, _ => False

def has_type_list (vl : List val) (tl : List AST.typ) : Prop :=
  match vl, tl with
  | [], [] => True
  | v1 :: vs, t1 :: ts => has_type v1 t1 ∧ has_type_list vs ts
  | _, _ => False

def has_opttype (v : val) (ot : Option AST.typ) : Prop :=
  match ot with
  | none => v = Vundef
  | some t => has_type v t

theorem Vptr_has_type :
    ∀ b ofs, has_type (Vptr b ofs) Tptr := by
  intro b ofs; simp [Tptr, has_type, Archi.ptr64]

theorem Vnullptr_has_type :
    has_type Vnullptr Tptr := by
  simp [has_type, Vnullptr, Tptr, Archi.ptr64]

theorem has_subtype :
    ∀ ty1 ty2 v,
    AST.subtype ty1 ty2 = true → has_type v ty1 → has_type v ty2 := by
  intro ty1 ty2 v h1 h2
  cases ty1 <;> cases ty2 <;> simp [AST.subtype] at h1 <;> cases v <;> simp_all [has_type]

theorem has_subtype_list :
    ∀ tyl1 tyl2 vl,
    AST.subtype_list tyl1 tyl2 = true → has_type_list vl tyl1 → has_type_list vl tyl2 := by
  intro tyl1
  induction tyl1 with
  | nil =>
    intro tyl2 vl h1 h2
    cases tyl2 <;> simp [AST.subtype_list] at h1
    cases vl <;> simp_all [has_type_list]
  | cons ty1 tys1 ih =>
    intro tyl2 vl h1 h2
    cases tyl2 with
    | nil => simp [AST.subtype_list] at h1
    | cons ty2 tys2 =>
      cases vl with
      | nil => simp [has_type_list] at h2
      | cons v vs =>
        simp only [AST.subtype_list, Bool.and_eq_true] at h1
        simp only [has_type_list] at h2 ⊢
        exact ⟨has_subtype _ _ _ h1.1 h2.1, ih _ _ h1.2 h2.2⟩

def has_type_dec (v : val) (t : AST.typ) : Decidable (has_type v t) := by
  unfold has_type
  cases v <;> cases t <;> exact inferInstance

instance (v : val) (t : AST.typ) : Decidable (has_type v t) := has_type_dec v t

/-- Strict matching between values and extended types:
    the value cannot be `Vundef`, unless the type is `Tvoid`.
    This matching is used to characterize arguments to function calls. -/
def has_argtype (v : val) (x : AST.xtype) : Prop :=
  match x, v with
  | Xbool, Vint n => n = Int.zero ∨ n = Int.one
  | Xint8signed, Vint n => n = Int.sign_ext 8 n
  | Xint8unsigned, Vint n => n = Int.zero_ext 8 n
  | Xint16signed, Vint n => n = Int.sign_ext 16 n
  | Xint16unsigned, Vint n => n = Int.zero_ext 16 n
  | Xint, Vint _ => True
  | Xint, Vptr _ _ => Archi.ptr64 = false
  | Xlong, Vlong _ => True
  | Xlong, Vptr _ _ => Archi.ptr64 = true
  | Xfloat, Vfloat _ => True
  | Xsingle, Vsingle _ => True
  | Xptr, Vptr _ _ => True
  | Xptr, Vint _ => Archi.ptr64 = false
  | Xptr, Vlong _ => Archi.ptr64 = true
  | Xany32, Vint _ | Xany32, Vsingle _ => True
  | Xany32, Vptr _ _ => Archi.ptr64 = false
  | Xany64, Vint _ | Xany64, Vlong _ | Xany64, Vptr _ _ | Xany64, Vsingle _
  | Xany64, Vfloat _ => True
  | Xvoid, _ => True
  | _, _ => False

def has_argtype_list : List val → List AST.xtype → Prop := list_forall2 has_argtype

/-- Lax matching between values and extended types:
    `Vundef` belongs to every type.
    This matching is used to characterize return values from external calls
    and built-in functions. -/
def has_rettype (v : val) (r : AST.xtype) : Prop :=
  match r, v with
  | Xbool, Vint n => n = Int.zero ∨ n = Int.one
  | Xint8signed, Vint n => n = Int.sign_ext 8 n
  | Xint8unsigned, Vint n => n = Int.zero_ext 8 n
  | Xint16signed, Vint n => n = Int.sign_ext 16 n
  | Xint16unsigned, Vint n => n = Int.zero_ext 16 n
  | Xint, Vint _ => True
  | Xint, Vptr _ _ => Archi.ptr64 = false
  | Xlong, Vlong _ => True
  | Xlong, Vptr _ _ => Archi.ptr64 = true
  | Xfloat, Vfloat _ => True
  | Xsingle, Vsingle _ => True
  | Xptr, Vptr _ _ => True
  | Xptr, Vint _ => Archi.ptr64 = false
  | Xptr, Vlong _ => Archi.ptr64 = true
  | Xany32, Vint _ | Xany32, Vsingle _ => True
  | Xany32, Vptr _ _ => Archi.ptr64 = false
  | Xany64, _ => True
  | _, Vundef => True
  | _, _ => False

theorem has_proj_xtype : ∀ v t,
    has_rettype v t → has_type v (AST.proj_xtype t) := by
  intro v t h
  cases t <;> cases v <;> simp [has_rettype, has_type, AST.proj_xtype, Tptr, Archi.ptr64] at h ⊢

theorem has_inj_type : ∀ v t,
    has_type v t → has_rettype v (AST.inj_type t) := by
  intro v t h
  cases v <;> cases t <;> simp_all [has_rettype, has_type, AST.inj_type]

/-- Truth values.  Non-zero integers are treated as `True`.
  The integer 0 (also used to represent the null pointer) is `False`.
  Other values are neither true nor false. -/
inductive bool_of_val : val → Bool → Prop where
  | bool_of_val_int :
      ∀ n, bool_of_val (Vint n) (!(Int.eq n Int.zero))
export bool_of_val (bool_of_val_int)

/-! Arithmetic operations -/

def neg (v : val) : val :=
  match v with
  | Vint n => Vint (Int.neg n)
  | _ => Vundef

def negf (v : val) : val :=
  match v with
  | Vfloat f => Vfloat (Float.neg f)
  | _ => Vundef

def absf (v : val) : val :=
  match v with
  | Vfloat f => Vfloat (Float.abs f)
  | _ => Vundef

def negfs (v : val) : val :=
  match v with
  | Vsingle f => Vsingle (Float32.neg f)
  | _ => Vundef

def absfs (v : val) : val :=
  match v with
  | Vsingle f => Vsingle (Float32.abs f)
  | _ => Vundef

def maketotal (ov : Option val) : val :=
  match ov with | some v => v | none => Vundef

def intoffloat (v : val) : Option val :=
  match v with
  | Vfloat f => option_map Vint (Float.to_int f)
  | _ => none

def intuoffloat (v : val) : Option val :=
  match v with
  | Vfloat f => option_map Vint (Float.to_intu f)
  | _ => none

def floatofint (v : val) : Option val :=
  match v with
  | Vint n => some (Vfloat (Float.of_int n))
  | _ => none

def floatofintu (v : val) : Option val :=
  match v with
  | Vint n => some (Vfloat (Float.of_intu n))
  | _ => none

def intofsingle (v : val) : Option val :=
  match v with
  | Vsingle f => option_map Vint (Float32.to_int f)
  | _ => none

def intuofsingle (v : val) : Option val :=
  match v with
  | Vsingle f => option_map Vint (Float32.to_intu f)
  | _ => none

def singleofint (v : val) : Option val :=
  match v with
  | Vint n => some (Vsingle (Float32.of_int n))
  | _ => none

def singleofintu (v : val) : Option val :=
  match v with
  | Vint n => some (Vsingle (Float32.of_intu n))
  | _ => none

def negint (v : val) : val :=
  match v with
  | Vint n => Vint (Int.neg n)
  | _ => Vundef

def notint (v : val) : val :=
  match v with
  | Vint n => Vint (Int.not n)
  | _ => Vundef

def of_bool (b : Bool) : val := if b then Vtrue else Vfalse

-- Lean: Rocq coerces the decisions `eq v Vtrue` to booleans (`proj_sumbool`); `decide` uses the
-- same instance.
def is_bool (v : val) : Bool := decide (v = Vtrue) || decide (v = Vfalse)

def norm_bool (v : val) : val := if is_bool v then v else Vundef

def boolval (v : val) : val :=
  match v with
  | Vint n => of_bool (!(Int.eq n Int.zero))
  | Vptr _ _ => Vtrue
  | _ => Vundef

def notbool (v : val) : val :=
  match v with
  | Vint n => of_bool (Int.eq n Int.zero)
  | Vptr _ _ => Vfalse
  | _ => Vundef

def zero_ext (nbits : Int) (v : val) : val :=
  match v with
  | Vint n => Vint (Int.zero_ext nbits n)
  | _ => Vundef

def sign_ext (nbits : Int) (v : val) : val :=
  match v with
  | Vint n => Vint (Int.sign_ext nbits n)
  | _ => Vundef

def singleoffloat (v : val) : val :=
  match v with
  | Vfloat f => Vsingle (Float.to_single f)
  | _ => Vundef

def floatofsingle (v : val) : val :=
  match v with
  | Vsingle f => Vfloat (Float.of_single f)
  | _ => Vundef

def add (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (Int.add n1 n2)
  | Vptr b1 ofs1, Vint n2 => if Archi.ptr64 then Vundef else Vptr b1 (Ptrofs.add ofs1 (Ptrofs.of_int n2))
  | Vint n1, Vptr b2 ofs2 => if Archi.ptr64 then Vundef else Vptr b2 (Ptrofs.add ofs2 (Ptrofs.of_int n1))
  | _, _ => Vundef

def sub (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (Int.sub n1 n2)
  | Vptr b1 ofs1, Vint n2 => if Archi.ptr64 then Vundef else Vptr b1 (Ptrofs.sub ofs1 (Ptrofs.of_int n2))
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if Archi.ptr64 then Vundef else
      if b1 = b2 then Vint (Ptrofs.to_int (Ptrofs.sub ofs1 ofs2)) else Vundef
  | _, _ => Vundef

def mul (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (Int.mul n1 n2)
  | _, _ => Vundef

def mulhs (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (Int.mulhs n1 n2)
  | _, _ => Vundef

def mulhu (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (Int.mulhu n1 n2)
  | _, _ => Vundef

def divs (v1 v2 : val) : Option val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if Int.eq n2 Int.zero
      || Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone
      then none
      else some (Vint (Int.divs n1 n2))
  | _, _ => none

def mods (v1 v2 : val) : Option val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if Int.eq n2 Int.zero
      || Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone
      then none
      else some (Vint (Int.mods n1 n2))
  | _, _ => none

def divu (v1 v2 : val) : Option val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if Int.eq n2 Int.zero then none else some (Vint (Int.divu n1 n2))
  | _, _ => none

def modu (v1 v2 : val) : Option val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      if Int.eq n2 Int.zero then none else some (Vint (Int.modu n1 n2))
  | _, _ => none

def add_carry (v1 v2 cin : val) : val :=
  match v1, v2, cin with
  | Vint n1, Vint n2, Vint c => Vint (Int.add_carry n1 n2 c)
  | _, _, _ => Vundef

def sub_overflow (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (Int.sub_overflow n1 n2 Int.zero)
  | _, _ => Vundef

def negative (v : val) : val :=
  match v with
  | Vint n => Vint (Int.negative n)
  | _ => Vundef

def and (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (Int.and n1 n2)
  | _, _ => Vundef

def or (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (Int.or n1 n2)
  | _, _ => Vundef

def xor (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (Int.xor n1 n2)
  | _, _ => Vundef

def shl (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
     if Int.ltu n2 Int.iwordsize
     then Vint (Int.shl n1 n2)
     else Vundef
  | _, _ => Vundef

def shr (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
     if Int.ltu n2 Int.iwordsize
     then Vint (Int.shr n1 n2)
     else Vundef
  | _, _ => Vundef

def shr_carry (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
     if Int.ltu n2 Int.iwordsize
     then Vint (Int.shr_carry n1 n2)
     else Vundef
  | _, _ => Vundef

def shrx (v1 v2 : val) : Option val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
     if Int.ltu n2 (Int.repr 31)
     then some (Vint (Int.shrx n1 n2))
     else none
  | _, _ => none

def shru (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
     if Int.ltu n2 Int.iwordsize
     then Vint (Int.shru n1 n2)
     else Vundef
  | _, _ => Vundef

def rol (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (Int.rol n1 n2)
  | _, _ => Vundef

def rolm (v : val) (amount mask : int) : val :=
  match v with
  | Vint n => Vint (Int.rolm n amount mask)
  | _ => Vundef

def ror (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vint (Int.ror n1 n2)
  | _, _ => Vundef

def addf (v1 v2 : val) : val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (Float.add f1 f2)
  | _, _ => Vundef

def subf (v1 v2 : val) : val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (Float.sub f1 f2)
  | _, _ => Vundef

def mulf (v1 v2 : val) : val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (Float.mul f1 f2)
  | _, _ => Vundef

def divf (v1 v2 : val) : val :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => Vfloat (Float.div f1 f2)
  | _, _ => Vundef

def floatofwords (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vfloat (Float.from_words n1 n2)
  | _, _ => Vundef

def addfs (v1 v2 : val) : val :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => Vsingle (Float32.add f1 f2)
  | _, _ => Vundef

def subfs (v1 v2 : val) : val :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => Vsingle (Float32.sub f1 f2)
  | _, _ => Vundef

def mulfs (v1 v2 : val) : val :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => Vsingle (Float32.mul f1 f2)
  | _, _ => Vundef

def divfs (v1 v2 : val) : val :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => Vsingle (Float32.div f1 f2)
  | _, _ => Vundef

/-! Operations on 64-bit integers -/

def longofwords (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vlong (Int64.ofwords n1 n2)
  | _, _ => Vundef

def loword (v : val) : val :=
  match v with
  | Vlong n  => Vint (Int64.loword n)
  | _ => Vundef

def hiword (v : val) : val :=
  match v with
  | Vlong n  => Vint (Int64.hiword n)
  | _ => Vundef

def negl (v : val) : val :=
  match v with
  | Vlong n => Vlong (Int64.neg n)
  | _ => Vundef

def notl (v : val) : val :=
  match v with
  | Vlong n => Vlong (Int64.not n)
  | _ => Vundef

def longofint (v : val) : val :=
  match v with
  | Vint n => Vlong (Int64.repr (Int.signed n))
  | _ => Vundef

def longofintu (v : val) : val :=
  match v with
  | Vint n => Vlong (Int64.repr (Int.unsigned n))
  | _ => Vundef

def longoffloat (v : val) : Option val :=
  match v with
  | Vfloat f => option_map Vlong (Float.to_long f)
  | _ => none

def longuoffloat (v : val) : Option val :=
  match v with
  | Vfloat f => option_map Vlong (Float.to_longu f)
  | _ => none

def longofsingle (v : val) : Option val :=
  match v with
  | Vsingle f => option_map Vlong (Float32.to_long f)
  | _ => none

def longuofsingle (v : val) : Option val :=
  match v with
  | Vsingle f => option_map Vlong (Float32.to_longu f)
  | _ => none

def floatoflong (v : val) : Option val :=
  match v with
  | Vlong n => some (Vfloat (Float.of_long n))
  | _ => none

def floatoflongu (v : val) : Option val :=
  match v with
  | Vlong n => some (Vfloat (Float.of_longu n))
  | _ => none

def singleoflong (v : val) : Option val :=
  match v with
  | Vlong n => some (Vsingle (Float32.of_long n))
  | _ => none

def singleoflongu (v : val) : Option val :=
  match v with
  | Vlong n => some (Vsingle (Float32.of_longu n))
  | _ => none

def addl (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (Int64.add n1 n2)
  | Vptr b1 ofs1, Vlong n2 => if Archi.ptr64 then Vptr b1 (Ptrofs.add ofs1 (Ptrofs.of_int64 n2)) else Vundef
  | Vlong n1, Vptr b2 ofs2 => if Archi.ptr64 then Vptr b2 (Ptrofs.add ofs2 (Ptrofs.of_int64 n1)) else Vundef
  | _, _ => Vundef

def subl (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (Int64.sub n1 n2)
  | Vptr b1 ofs1, Vlong n2 =>
      if Archi.ptr64 then Vptr b1 (Ptrofs.sub ofs1 (Ptrofs.of_int64 n2)) else Vundef
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if !Archi.ptr64 then Vundef else
      if b1 = b2 then Vlong (Ptrofs.to_int64 (Ptrofs.sub ofs1 ofs2)) else Vundef
  | _, _ => Vundef

def mull (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (Int64.mul n1 n2)
  | _, _ => Vundef

def mull' (v1 v2 : val) : val :=
  match v1, v2 with
  | Vint n1, Vint n2 => Vlong (Int64.mul' n1 n2)
  | _, _ => Vundef

def mullhs (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (Int64.mulhs n1 n2)
  | _, _ => Vundef

def mullhu (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (Int64.mulhu n1 n2)
  | _, _ => Vundef

def divls (v1 v2 : val) : Option val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 =>
      if Int64.eq n2 Int64.zero
      || Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone
      then none
      else some (Vlong (Int64.divs n1 n2))
  | _, _ => none

def modls (v1 v2 : val) : Option val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 =>
      if Int64.eq n2 Int64.zero
      || Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone
      then none
      else some (Vlong (Int64.mods n1 n2))
  | _, _ => none

def divlu (v1 v2 : val) : Option val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 =>
      if Int64.eq n2 Int64.zero then none else some (Vlong (Int64.divu n1 n2))
  | _, _ => none

def modlu (v1 v2 : val) : Option val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 =>
      if Int64.eq n2 Int64.zero then none else some (Vlong (Int64.modu n1 n2))
  | _, _ => none

def addl_carry (v1 v2 cin : val) : val :=
  match v1, v2, cin with
  | Vlong n1, Vlong n2, Vlong c => Vlong (Int64.add_carry n1 n2 c)
  | _, _, _ => Vundef

def subl_overflow (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vint (Int.repr (Int64.unsigned (Int64.sub_overflow n1 n2 Int64.zero)))
  | _, _ => Vundef

def negativel (v : val) : val :=
  match v with
  | Vlong n => Vint (Int.repr (Int64.unsigned (Int64.negative n)))
  | _ => Vundef

def andl (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (Int64.and n1 n2)
  | _, _ => Vundef

def orl (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (Int64.or n1 n2)
  | _, _ => Vundef

def xorl (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => Vlong (Int64.xor n1 n2)
  | _, _ => Vundef

def shll (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vint n2 =>
     if Int.ltu n2 Int64.iwordsize'
     then Vlong (Int64.shl' n1 n2)
     else Vundef
  | _, _ => Vundef

def shrl (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vint n2 =>
     if Int.ltu n2 Int64.iwordsize'
     then Vlong (Int64.shr' n1 n2)
     else Vundef
  | _, _ => Vundef

def shrlu (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vint n2 =>
     if Int.ltu n2 Int64.iwordsize'
     then Vlong (Int64.shru' n1 n2)
     else Vundef
  | _, _ => Vundef

def shrxl (v1 v2 : val) : Option val :=
  match v1, v2 with
  | Vlong n1, Vint n2 =>
     if Int.ltu n2 (Int.repr 63)
     then some (Vlong (Int64.shrx' n1 n2))
     else none
  | _, _ => none

def shrl_carry (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vint n2 =>
     if Int.ltu n2 Int64.iwordsize'
     then Vlong (Int64.shr_carry' n1 n2)
     else Vundef
  | _, _ => Vundef

def roll (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vint n2 => Vlong (Int64.rol n1 (Int64.repr (Int.unsigned n2)))
  | _, _ => Vundef

def rorl (v1 v2 : val) : val :=
  match v1, v2 with
  | Vlong n1, Vint n2 => Vlong (Int64.ror n1 (Int64.repr (Int.unsigned n2)))
  | _, _ => Vundef

def rolml (v : val) (amount : int) (mask : int64) : val :=
  match v with
  | Vlong n => Vlong (Int64.rolm n (Int64.repr (Int.unsigned amount)) mask)
  | _ => Vundef

theorem rolml_zero :
    ∀ x m,
    rolml x Int.zero m = andl x (Vlong m) := by
  intro x m
  cases x <;> simp [rolml, andl]
  exact Int64.rolm_zero _ _

def zero_ext_l (nbits : Int) (v : val) : val :=
  match v with
  | Vlong n => Vlong (Int64.zero_ext nbits n)
  | _ => Vundef

def sign_ext_l (nbits : Int) (v : val) : val :=
  match v with
  | Vlong n => Vlong (Int64.sign_ext nbits n)
  | _ => Vundef

/-! Comparisons -/

section COMPARISONS

variable (valid_ptr : block → Int → Bool)
-- Lean: Rocq's `Let weak_valid_ptr (b: block) (ofs: Z) := valid_ptr b ofs || valid_ptr b (ofs - 1)`
-- is a local macro, so that the definitions below contain its expansion, as in Rocq after the
-- section is closed.
set_option hygiene false in
local macro "weak_valid_ptr " b:term:max ofs:term:max : term =>
  `(valid_ptr $b $ofs || valid_ptr $b ($ofs - 1))

def cmp_bool (c : comparison) (v1 v2 : val) : Option Bool :=
  match v1, v2 with
  | Vint n1, Vint n2 => some (Int.cmp c n1 n2)
  | _, _ => none

def cmp_different_blocks (c : comparison) : Option Bool :=
  match c with
  | Ceq => some false
  | Cne => some true
  | _   => none

def cmpu_bool (c : comparison) (v1 v2 : val) : Option Bool :=
  match v1, v2 with
  | Vint n1, Vint n2 =>
      some (Int.cmpu c n1 n2)
  | Vint n1, Vptr b2 ofs2 =>
      if Archi.ptr64 then none else
      if Int.eq n1 Int.zero && weak_valid_ptr b2 (Ptrofs.unsigned ofs2)
      then cmp_different_blocks c
      else none
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if Archi.ptr64 then none else
      if b1 = b2 then
        if weak_valid_ptr b1 (Ptrofs.unsigned ofs1)
           && weak_valid_ptr b2 (Ptrofs.unsigned ofs2)
        then some (Ptrofs.cmpu c ofs1 ofs2)
        else none
      else
        if valid_ptr b1 (Ptrofs.unsigned ofs1)
           && valid_ptr b2 (Ptrofs.unsigned ofs2)
        then cmp_different_blocks c
        else none
  | Vptr b1 ofs1, Vint n2 =>
      if Archi.ptr64 then none else
      if Int.eq n2 Int.zero && weak_valid_ptr b1 (Ptrofs.unsigned ofs1)
      then cmp_different_blocks c
      else none
  | _, _ => none

def cmpf_bool (c : comparison) (v1 v2 : val) : Option Bool :=
  match v1, v2 with
  | Vfloat f1, Vfloat f2 => some (Float.cmp c f1 f2)
  | _, _ => none

def cmpfs_bool (c : comparison) (v1 v2 : val) : Option Bool :=
  match v1, v2 with
  | Vsingle f1, Vsingle f2 => some (Float32.cmp c f1 f2)
  | _, _ => none

def cmpl_bool (c : comparison) (v1 v2 : val) : Option Bool :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => some (Int64.cmp c n1 n2)
  | _, _ => none

def cmplu_bool (c : comparison) (v1 v2 : val) : Option Bool :=
  match v1, v2 with
  | Vlong n1, Vlong n2 => some (Int64.cmpu c n1 n2)
  | Vlong n1, Vptr b2 ofs2 =>
      if !Archi.ptr64 then none else
      if Int64.eq n1 Int64.zero && weak_valid_ptr b2 (Ptrofs.unsigned ofs2)
      then cmp_different_blocks c
      else none
  | Vptr b1 ofs1, Vptr b2 ofs2 =>
      if !Archi.ptr64 then none else
      if b1 = b2 then
        if weak_valid_ptr b1 (Ptrofs.unsigned ofs1)
           && weak_valid_ptr b2 (Ptrofs.unsigned ofs2)
        then some (Ptrofs.cmpu c ofs1 ofs2)
        else none
      else
        if valid_ptr b1 (Ptrofs.unsigned ofs1)
           && valid_ptr b2 (Ptrofs.unsigned ofs2)
        then cmp_different_blocks c
        else none
  | Vptr b1 ofs1, Vlong n2 =>
      if !Archi.ptr64 then none else
      if Int64.eq n2 Int64.zero && weak_valid_ptr b1 (Ptrofs.unsigned ofs1)
      then cmp_different_blocks c
      else none
  | _, _ => none

def of_optbool (ob : Option Bool) : val :=
  match ob with | some true => Vtrue | some false => Vfalse | none => Vundef

def cmp (c : comparison) (v1 v2 : val) : val :=
  of_optbool (cmp_bool c v1 v2)

def cmpu (c : comparison) (v1 v2 : val) : val :=
  of_optbool (cmpu_bool valid_ptr c v1 v2)

def cmpf (c : comparison) (v1 v2 : val) : val :=
  of_optbool (cmpf_bool c v1 v2)

def cmpfs (c : comparison) (v1 v2 : val) : val :=
  of_optbool (cmpfs_bool c v1 v2)

def cmpl (c : comparison) (v1 v2 : val) : Option val :=
  option_map of_bool (cmpl_bool c v1 v2)

def cmplu (c : comparison) (v1 v2 : val) : Option val :=
  option_map of_bool (cmplu_bool valid_ptr c v1 v2)

def maskzero_bool (v : val) (mask : int) : Option Bool :=
  match v with
  | Vint n => some (Int.eq (Int.and n mask) Int.zero)
  | _ => none

end COMPARISONS

/-- Add the given offset to the given pointer. -/
def offset_ptr (v : val) (delta : ptrofs) : val :=
  match v with
  | Vptr b ofs => Vptr b (Ptrofs.add ofs delta)
  | _ => Vundef

/-- Normalize a value to the given type, turning it into Vundef if it does not
    match the type. -/
def normalize (v : val) (ty : AST.typ) : val :=
  match v, ty with
  | Vundef, _ => Vundef
  | Vint _, Tint => v
  | Vlong _, Tlong => v
  | Vfloat _, Tfloat => v
  | Vsingle _, Tsingle => v
  | Vptr _ _, Tint | Vptr _ _, Tany32 => if Archi.ptr64 then Vundef else v
  | Vptr _ _, Tlong => if Archi.ptr64 then v else Vundef
  | Vint _, Tany32 | Vsingle _, Tany32 => v
  | _, Tany64 => v
  | _, _ => Vundef

theorem normalize_type :
    ∀ v ty, has_type (normalize v ty) ty := by
  intro v ty
  cases v <;> cases ty <;> simp [normalize, has_type, Archi.ptr64]

theorem normalize_idem :
    ∀ v ty, has_type v ty → normalize v ty = v := by
  intro v ty h
  cases v <;> cases ty <;> simp_all [normalize, has_type, Archi.ptr64]

/-- Select between two values based on the result of a comparison. -/
def select (cmp : Option Bool) (v1 v2 : val) (ty : AST.typ) :=
  match cmp with
  | some b => normalize (if b then v1 else v2) ty
  | none => Vundef

/-- `load_result` reflects the effect of storing a value with a given
  memory chunk, then reading it back with the same chunk.  Depending
  on the chunk and the type of the value, some normalization occurs.
  For instance, consider storing the integer value `0xFFF` on 1 byte
  at a given address, and reading it back.  If it is read back with
  chunk `Mint8unsigned`, zero-extension must be performed, resulting
  in `0xFF`.  If it is read back as a `Mint8signed`, sign-extension is
  performed and `0xFFFFFFFF` is returned. -/
def load_result (chunk : AST.memory_chunk) (v : val) :=
  match chunk, v with
  | Mbool, Vint n => norm_bool (Vint (Int.zero_ext 8 n))
  | Mint8signed, Vint n => Vint (Int.sign_ext 8 n)
  | Mint8unsigned, Vint n => Vint (Int.zero_ext 8 n)
  | Mint16signed, Vint n => Vint (Int.sign_ext 16 n)
  | Mint16unsigned, Vint n => Vint (Int.zero_ext 16 n)
  | Mint32, Vint n => Vint n
  | Mint32, Vptr b ofs => if Archi.ptr64 then Vundef else Vptr b ofs
  | Mint64, Vlong n => Vlong n
  | Mint64, Vptr b ofs => if Archi.ptr64 then Vptr b ofs else Vundef
  | Mfloat32, Vsingle f => Vsingle f
  | Mfloat64, Vfloat f => Vfloat f
  | Many32, Vint _ | Many32, Vsingle _ => v
  | Many32, Vptr _ _ => if Archi.ptr64 then Vundef else v
  | Many64, _ => v
  | _, _ => Vundef

theorem norm_bool_cases :
    ∀ v, norm_bool v = Vundef ∨ norm_bool v = Vfalse ∨ norm_bool v = Vtrue := by
  intro v
  unfold norm_bool is_bool
  by_cases h1 : v = Vtrue
  · simp [h1]
  · by_cases h2 : v = Vfalse
    · simp [h2]
    · simp [h1, h2]

theorem load_result_xtype :
    ∀ chunk v, has_rettype (load_result chunk v) (AST.xtype_of_chunk chunk) := by
  intro chunk v
  cases chunk <;> cases v <;>
    simp [load_result, has_rettype, AST.xtype_of_chunk, Archi.ptr64]
  case Mbool.Vint i =>
    rcases norm_bool_cases (Vint (Int.zero_ext 8 i)) with h | h | h <;>
      rw [h] <;> simp [Vtrue, Vfalse]
  all_goals first
    | exact (Wrd.zero_ext_idem 8 _ (by decide)).symm | exact (Wrd.sign_ext_idem 8 _ (by decide)).symm
    | exact (Wrd.zero_ext_idem 16 _ (by decide)).symm | exact (Wrd.sign_ext_idem 16 _ (by decide)).symm

theorem load_result_type :
    ∀ chunk v, has_type (load_result chunk v) (AST.type_of_chunk chunk) := by
  intro chunk v
  have h := has_proj_xtype _ _ (load_result_xtype chunk v)
  cases chunk <;> exact h

theorem load_result_same :
    ∀ v ty, has_type v ty → load_result (AST.chunk_of_type ty) v = v := by
  intro v ty h
  cases v <;> cases ty <;> simp_all [has_type, load_result, AST.chunk_of_type, Archi.ptr64]

/-! Theorems on arithmetic operations. -/
-- Lean: the proofs below compute on the bit vectors.
attribute [local simp] Wrd.add Wrd.sub Wrd.neg Wrd.mul Wrd.and Wrd.or Wrd.xor Wrd.zero Wrd.one
  Wrd.eq

-- Lean: `Ptrofs` and `Int64` are the same bit vectors (ADAPTATIONS A2).
private theorem ptrofs_of_int64_eq (n : I64) : Ptrofs.of_int64 n = n := by
  simp [Ptrofs.of_int64, Wrd.unsigned, Wrd.repr]

-- Lean: see `ptrofs_of_int64_eq`.
private theorem ptrofs_to_int64_eq (n : Ptrofs) : Ptrofs.to_int64 n = n := by
  simp [Ptrofs.to_int64, Ptrofs.unsigned, Wrd.unsigned, Wrd.repr]

theorem cast8unsigned_and :
    ∀ x, zero_ext 8 x = and x (Vint (Int.repr 255)) := by
  intro x
  cases x <;> simp only [zero_ext, and]
  rename_i i
  have h := Wrd.andMaskEqZeroExt i 8 (by decide) (by decide)
  exact congrArg Vint h.symm

theorem cast16unsigned_and :
    ∀ x, zero_ext 16 x = and x (Vint (Int.repr 65535)) := by
  intro x
  cases x <;> simp only [zero_ext, and]
  rename_i i
  have h := Wrd.andMaskEqZeroExt i 16 (by decide) (by decide)
  exact congrArg Vint h.symm

theorem bool_of_val_of_bool :
    ∀ b1 b2, bool_of_val (of_bool b1) b2 → b1 = b2 := by
  intro b1 b2 h
  cases b1 <;> simp only [of_bool, Vtrue, Vfalse] at h <;> cases h <;> rfl

theorem bool_of_val_of_optbool :
    ∀ ob b, bool_of_val (of_optbool ob) b → ob = some b := by
  intro ob b h
  cases ob with
  | none => cases h
  | some b0 => cases b0 <;> simp only [of_optbool, Vtrue, Vfalse] at h <;> cases h <;> rfl

theorem of_bool_is_bool :
    ∀ b, is_bool (of_bool b) = true := by
  intro b; cases b <;> simp [is_bool, of_bool]

theorem norm_bool_idem :
    ∀ v, norm_bool (norm_bool v) = norm_bool v := by
  intro v
  rcases norm_bool_cases v with h | h | h <;> rw [h] <;> rfl

theorem notbool_negb_1 :
    ∀ b, of_bool (!b) = notbool (of_bool b) := by
  intro b; cases b <;> rfl

theorem notbool_negb_2 :
    ∀ b, of_bool b = notbool (of_bool (!b)) := by
  intro b; cases b <;> rfl

theorem notbool_negb_3 :
    ∀ ob, of_optbool (option_map not ob) = notbool (of_optbool ob) := by
  intro ob; cases ob with
  | none => rfl
  | some b => cases b <;> rfl

theorem notbool_idem2 :
    ∀ b, notbool (notbool (of_bool b)) = of_bool b := by
  intro b; cases b <;> rfl

theorem notbool_idem3 :
    ∀ x, notbool (notbool (notbool x)) = notbool x := by
  intro x
  cases x <;> try rfl
  rename_i i
  simp only [notbool]
  cases Int.eq i Int.zero <;> rfl

theorem notbool_idem4 :
    ∀ ob, notbool (notbool (of_optbool ob)) = of_optbool ob := by
  intro ob; cases ob with
  | none => rfl
  | some b => cases b <;> rfl

theorem add_commut : ∀ x y, add x y = add y x := by
  intro x y
  cases x <;> cases y <;> simp [add, Archi.ptr64, Int.add, BitVec.add_comm]

theorem add_assoc : ∀ x y z, add (add x y) z = add x (add y z) := by
  intro x y z
  cases x <;> cases y <;> cases z <;> simp [add, Archi.ptr64, Int.add, BitVec.add_assoc]

theorem add_permut : ∀ x y z, add x (add y z) = add y (add x z) := by
  intro x y z
  rw [add_commut y z, ← add_assoc, add_commut]

theorem add_permut_4 :
    ∀ x y z t, add (add x y) (add z t) = add (add x z) (add y t) := by
  intro x y z t
  rw [add_permut, add_assoc, add_permut, ← add_assoc]

theorem neg_zero : neg Vzero = Vzero := by
  simp [neg, Vzero, Int.neg, Wrd.neg]

theorem neg_add_distr : ∀ x y, neg (add x y) = add (neg x) (neg y) := by
  intro x y
  cases x <;> cases y <;>
    simp [neg, add, Archi.ptr64, Int.neg, Int.add, BitVec.neg_add, BitVec.sub_eq_add_neg]

theorem sub_zero_r : ∀ x, sub Vzero x = neg x := by
  intro x
  cases x <;> simp [sub, neg, Vzero, Int.sub, Int.neg, Wrd.neg]

theorem sub_add_opp : ∀ x y, sub x (Vint y) = add x (Vint (Int.neg y)) := by
  intro x y
  cases x <;> simp [sub, add, Archi.ptr64, Int.sub, Int.add, Int.neg, Wrd.neg, BitVec.sub_eq_add_neg]

theorem sub_opp_add : ∀ x y, sub x (Vint (Int.neg y)) = add x (Vint y) := by
  intro x y
  rw [sub_add_opp]
  simp [Int.neg, Wrd.neg]

theorem sub_add_l :
    ∀ v1 v2 i, sub (add v1 (Vint i)) v2 = add (sub v1 v2) (Vint i) := by
  intro v1 v2 i
  cases v1 <;> cases v2 <;> simp [sub, add, Archi.ptr64, Int.sub, Int.add, BitVec.sub_add_comm]

theorem sub_add_r :
    ∀ v1 v2 i, sub v1 (add v2 (Vint i)) = add (sub v1 v2) (Vint (Int.neg i)) := by
  intro v1 v2 i
  cases v1 <;> cases v2 <;>
    simp [sub, add, Archi.ptr64, Int.sub, Int.add, Int.neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
      BitVec.add_assoc]

theorem mul_commut : ∀ x y, mul x y = mul y x := by
  intro x y
  cases x <;> cases y <;> simp [mul, Int.mul, Wrd.mul, BitVec.mul_comm]

theorem mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z) := by
  intro x y z
  cases x <;> cases y <;> cases z <;> simp [mul, Int.mul, Wrd.mul, BitVec.mul_assoc]

theorem mul_add_distr_l :
    ∀ x y z, mul (add x y) z = add (mul x z) (mul y z) := by
  intro x y z
  cases x <;> cases y <;> cases z <;> simp [mul, add, Archi.ptr64, Int.mul, Int.add, Wrd.mul, BitVec.add_mul]

theorem mul_add_distr_r :
    ∀ x y z, mul x (add y z) = add (mul x y) (mul x z) := by
  intro x y z
  cases x <;> cases y <;> cases z <;> simp [mul, add, Archi.ptr64, Int.mul, Int.add, Wrd.mul, BitVec.mul_add]


theorem mul_pow2 :
    ∀ x n logn,
    Int.is_power2 n = some logn →
    mul x (Vint n) = shl x (Vint logn) := by
  intro x n logn h
  cases x <;> simp only [mul, shl]
  rw [Int.is_power2_range _ _ h]
  exact congrArg Vint (Int.mul_pow2 _ _ _ h)

theorem mods_divs :
    ∀ x y z,
    mods x y = some z → ∃ v, divs x y = some v ∧ z = sub x (mul v y) := by
  intro x y z h
  cases x <;> cases y <;> simp only [mods, reduceCtorEq] at h
  rename_i i i0
  simp only [divs]
  split at h
  · cases h
  · cases h
    rename_i hc
    refine ⟨Vint (Int.divs i i0), by rw [if_neg hc], ?_⟩
    simp only [sub, mul]
    exact congrArg Vint (Wrd.mods_divs i i0)

theorem modu_divu :
    ∀ x y z,
    modu x y = some z → ∃ v, divu x y = some v ∧ z = sub x (mul v y) := by
  intro x y z h
  cases x <;> cases y <;> simp only [modu, reduceCtorEq] at h
  rename_i i i0
  simp only [divu]
  split at h
  · cases h
  · cases h
    rename_i hc
    refine ⟨Vint (Int.divu i i0), by rw [if_neg hc], ?_⟩
    simp only [sub, mul]
    refine congrArg Vint (Wrd.modu_divu i i0 ?_)
    intro h0; apply hc; simp [h0, Int.eq, Int.zero]

theorem modls_divls :
    ∀ x y z,
    modls x y = some z → ∃ v, divls x y = some v ∧ z = subl x (mull v y) := by
  intro x y z h
  cases x <;> cases y <;> simp only [modls, reduceCtorEq] at h
  rename_i i i0
  simp only [divls]
  split at h
  · cases h
  · cases h
    rename_i hc
    refine ⟨Vlong (Int64.divs i i0), by rw [if_neg hc], ?_⟩
    simp only [subl, mull]
    exact congrArg Vlong (Wrd.mods_divs i i0)

theorem modlu_divlu :
    ∀ x y z,
    modlu x y = some z → ∃ v, divlu x y = some v ∧ z = subl x (mull v y) := by
  intro x y z h
  cases x <;> cases y <;> simp only [modlu, reduceCtorEq] at h
  rename_i i i0
  simp only [divlu]
  split at h
  · cases h
  · cases h
    rename_i hc
    refine ⟨Vlong (Int64.divu i i0), by rw [if_neg hc], ?_⟩
    simp only [subl, mull]
    refine congrArg Vlong (Wrd.modu_divu i i0 ?_)
    intro h0; apply hc; simp [h0, Int64.eq, Int64.zero]

theorem divs_pow2 :
    ∀ x n logn y,
    Int.is_power2 n = some logn → Int.ltu logn (Int.repr 31) = true →
    divs x (Vint n) = some y →
    shrx x (Vint logn) = some y := by
  intro x n logn y h1 h2 h3
  cases x <;> simp only [divs, reduceCtorEq] at h3
  rename_i i
  split at h3
  · cases h3
  · cases h3
    simp only [shrx, h2, if_true]
    exact congrArg (fun z => some (Vint z)) (Wrd.divsPow2 h1).symm

theorem divs_one :
    ∀ s, divs (Vint s) (Vint Int.one) = some (Vint s) := by
  intro s
  have h1 : Int.eq Int.one Int.zero = false := by decide
  have h2 : Int.eq Int.one Int.mone = false := by decide
  have h3 : Wrd.signed (Int.one : int) = 1 := by decide
  simp only [divs, h1, h2, Bool.and_false, Bool.or_false, Bool.false_eq_true, if_false]
  simp [Int.divs, Wrd.divs, zquot, Wrd.repr, Wrd.signed]

theorem divu_pow2 :
    ∀ x n logn y,
    Int.is_power2 n = some logn →
    divu x (Vint n) = some y →
    shru x (Vint logn) = y := by
  intro x n logn y h1 h2
  cases x <;> simp only [divu, reduceCtorEq] at h2
  rename_i i
  split at h2
  · cases h2
  · cases h2
    simp only [shru, Int.is_power2_range _ _ h1, if_true]
    exact congrArg Vint (Wrd.divuPow2 h1).symm

theorem divu_one :
    ∀ s, divu (Vint s) (Vint Int.one) = some (Vint s) := by
  intro s
  simp [divu, Int.divu, Wrd.divu, zdiv, Wrd.repr, Wrd.unsigned]

theorem modu_pow2 :
    ∀ x n logn y,
    Int.is_power2 n = some logn →
    modu x (Vint n) = some y →
    and x (Vint (Int.sub n Int.one)) = y := by
  intro x n logn y h1 h2
  cases x <;> simp only [modu, reduceCtorEq] at h2
  rename_i i
  split at h2
  · cases h2
  · cases h2
    simp only [and]
    exact congrArg Vint (Wrd.moduAndPow2 h1).symm

theorem and_commut : ∀ x y, and x y = and y x := by
  intro x y; cases x <;> cases y <;> simp [and, BitVec.and_comm]

theorem and_assoc : ∀ x y z, and (and x y) z = and x (and y z) := by
  intro x y z; cases x <;> cases y <;> cases z <;> simp [and, BitVec.and_assoc]

theorem or_commut : ∀ x y, or x y = or y x := by
  intro x y; cases x <;> cases y <;> simp [or, BitVec.or_comm]

theorem or_assoc : ∀ x y z, or (or x y) z = or x (or y z) := by
  intro x y z; cases x <;> cases y <;> cases z <;> simp [or, BitVec.or_assoc]

theorem xor_commut : ∀ x y, xor x y = xor y x := by
  intro x y; cases x <;> cases y <;> simp [xor, BitVec.xor_comm]

theorem xor_assoc : ∀ x y z, xor (xor x y) z = xor x (xor y z) := by
  intro x y z; cases x <;> cases y <;> cases z <;> simp [xor, BitVec.xor_assoc]

theorem not_xor : ∀ x, notint x = xor x (Vint Int.mone) := by
  intro x; cases x <;> rfl

theorem shl_mul : ∀ x y, mul x (shl Vone y) = shl x y := by
  intro x y
  cases y <;> cases x <;> simp only [mul, shl, Vone]
  all_goals first
    | rfl
    | (rename_i i0 i; by_cases h : Int.ltu i0 Int.iwordsize = true <;> simp only [h, if_true] <;>
        first | exact congrArg Vint (Int.shl_mul i i0).symm | rfl)

theorem shl_rolm :
    ∀ x n,
    Int.ltu n Int.iwordsize = true →
    shl x (Vint n) = rolm x n (Int.shl Int.mone n) := by
  intro x n H
  cases x <;> simp only [shl, rolm, H, if_true]
  exact congrArg Vint (Int.shl_rolm _ _ H)

-- Lean: Rocq unfolds `Int64.shl'` and `Int64.shl` (their bodies differ only in the amount).
private theorem int64_toNat_repr_unsigned (n : int) :
    (Int64.repr (Int.unsigned n)).toNat = n.toNat := by
  have h' : ((Int64.repr (Int.unsigned n)).toNat : _root_.Int) = (n.toNat : _root_.Int) :=
    Int64.int_unsigned_repr n
  exact_mod_cast h'

-- Lean: see `int64_toNat_repr_unsigned`.
private theorem int64_shl'_eq (x : int64) (n : int) :
    Int64.shl' x n = Int64.shl x (Int64.repr (Int.unsigned n)) := by
  simp only [Int64.shl', Int64.shl, Wrd.shl, int64_toNat_repr_unsigned]

-- Lean: see `int64_toNat_repr_unsigned`.
private theorem int64_shru'_eq (x : int64) (n : int) :
    Int64.shru' x n = Int64.shru x (Int64.repr (Int.unsigned n)) := by
  simp only [Int64.shru', Int64.shru, Wrd.shru, int64_toNat_repr_unsigned]

-- Lean: the amount of `Int.ltu n Int64.iwordsize'` converted to 64 bits.
private theorem int64_ltu_repr_unsigned (n : int) (H : Int.ltu n Int64.iwordsize' = true) :
    Int64.ltu (Int64.repr (Int.unsigned n)) Int64.iwordsize = true := by
  have h := int64_toNat_repr_unsigned n
  have h1 : Int64.iwordsize.toNat = 64 := rfl
  have h2 : Int64.iwordsize'.toNat = 64 := rfl
  have H' : ((n.toNat : _root_.Int) < (Int64.iwordsize'.toNat : _root_.Int)) := of_decide_eq_true H
  apply decide_eq_true
  show ((Int64.repr (Int.unsigned n)).toNat : _root_.Int) < (Int64.iwordsize.toNat : _root_.Int)
  rw [h, h1]; rw [h2] at H'; exact H'

theorem shll_rolml :
    ∀ x n,
    Int.ltu n Int64.iwordsize' = true →
    shll x (Vint n) = rolml x n (Int64.shl Int64.mone (Int64.repr (Int.unsigned n))) := by
  intro x n H
  cases x <;> simp only [shll, rolml, H, if_true]
  rw [int64_shl'_eq, Int64.shl_rolm _ _ (int64_ltu_repr_unsigned n H)]

theorem shru_rolm :
    ∀ x n,
    Int.ltu n Int.iwordsize = true →
    shru x (Vint n) = rolm x (Int.sub Int.iwordsize n) (Int.shru Int.mone n) := by
  intro x n H
  cases x <;> simp only [shru, rolm, H, if_true]
  exact congrArg Vint (Int.shru_rolm _ _ H)

theorem shrlu_rolml :
    ∀ x n,
      Int.ltu n Int64.iwordsize' = true →
      shrlu x (Vint n) = rolml x (Int.sub Int64.iwordsize' n) (Int64.shru Int64.mone (Int64.repr (Int.unsigned n))) := by
  intro x n H
  cases x <;> simp only [shrlu, rolml, H, if_true]
  rw [Int64.int_sub_ltu _ _ H, Int64.repr_unsigned, int64_shru'_eq,
    Int64.shru_rolm _ _ (int64_ltu_repr_unsigned n H)]
  rfl

-- Lean: `Int.ltu n (Int.repr 31)` implies `Int.ltu n Int.iwordsize` (Rocq: `Int.ltu_inv`, `zlt_true`).
private theorem int_ltu_31_iwordsize (n : int) (H : Int.ltu n (Int.repr 31) = true) :
    Int.ltu n Int.iwordsize = true := by
  simp only [Int.ltu, Wrd.ltu, Int.repr, Wrd.repr, Int.iwordsize, Wrd.iwordsize, Wrd.unsigned,
    Wrd.zwordsize] at H ⊢
  simp at H ⊢
  omega

theorem shrx_carry :
    ∀ x y z,
    shrx x y = some z →
    add (shr x y) (shr_carry x y) = z := by
  intro x y z H
  cases x <;> cases y <;> simp only [shrx, reduceCtorEq] at H
  rename_i i i0
  split at H
  · rename_i h
    cases H
    simp only [shr, shr_carry, int_ltu_31_iwordsize i0 h, if_true, add]
    exact congrArg Vint (Int.shrx_carry i i0 h).symm
  · cases H

theorem shrx_shr :
    ∀ x y z,
    shrx x y = some z →
    ∃ p, ∃ q,
      x = Vint p ∧ y = Vint q ∧
      z = shr (if Int.lt p Int.zero then add x (Vint (Int.sub (Int.shl Int.one q) Int.one)) else x)
            (Vint q) := by
  intro x y z h
  cases x <;> cases y <;> simp only [shrx, reduceCtorEq] at h
  rename_i p q
  split at h
  · rename_i hq
    cases h
    have hq32 : Int.ltu q Int.iwordsize = true := by
      simp [Int.ltu, Wrd.ltu, Int.repr, Wrd.repr, Int.iwordsize, Wrd.iwordsize, Wrd.unsigned,
        Wrd.zwordsize] at hq ⊢
      omega
    refine ⟨p, q, rfl, rfl, ?_⟩
    rw [show Int.shrx p q = _ from Wrd.shrxShr32 p q hq]
    by_cases hlt : Int.lt p Int.zero = true
    · have h' : Wrd.lt p (0#32) = true := hlt
      simp only [hlt, h', if_true, add, shr, hq32]
      rfl
    · simp only [hlt, Bool.false_eq_true, if_false, shr, hq32]
      have : Wrd.lt p (0#32) = false := by simpa [Int.lt, Int.zero, Wrd.zero] using hlt
      simp [this]
  · cases h

theorem shrx_shr_2 :
    ∀ n x z,
    shrx x (Vint n) = some z →
    z = (if Int.eq n Int.zero then x else
           shr (add x (shru (shr x (Vint (Int.repr 31)))
                      (Vint (Int.sub (Int.repr 32) n))))
               (Vint n)) := by
  intro n x z H
  cases x <;> simp only [shrx, reduceCtorEq] at H
  rename_i i
  split at H
  · rename_i LT
    cases H
    by_cases hn : n = Int.zero
    · subst hn
      simp only [show Int.eq Int.zero Int.zero = true from rfl, if_true]
      exact congrArg Vint (Wrd.shrx_zero i (by decide))
    · have hne : Int.eq n Int.zero = false := by
        simpa [Int.eq, Wrd.eq] using hn
      have h1 : Int.ltu (Int.repr 31) Int.iwordsize = true := by decide
      have h2 : Int.ltu (Int.sub (Int.repr 32) n) Int.iwordsize = true := by
        have hn' : n ≠ 0#32 := hn
        simp only [Int.ltu, Wrd.ltu, Int.repr, Wrd.repr, Int.iwordsize, Wrd.iwordsize,
          Wrd.unsigned, Wrd.zwordsize, Int.sub, Wrd.sub] at LT ⊢
        simp at LT ⊢
        bv_omega
      simp only [hne, Bool.false_eq_true, if_false, shr, shru, add, h1, h2,
        int_ltu_31_iwordsize n LT, if_true]
      exact congrArg Vint (Int.shrx_shr_2 i n LT)
  · cases H

theorem or_rolm :
    ∀ x n m1 m2,
    or (rolm x n m1) (rolm x n m2) = rolm x n (Int.or m1 m2) := by
  intro x n m1 m2
  cases x <;> simp [or, rolm, Int.rolm, Wrd.rolm, BitVec.and_or_distrib_left]

theorem rolm_rolm :
    ∀ x n1 m1 n2 m2,
    rolm (rolm x n1 m1) n2 m2 =
      rolm x (Int.modu (Int.add n1 n2) Int.iwordsize)
             (Int.and (Int.rol m1 n2) m2) := by
  intro x n1 m1 n2 m2
  cases x <;> simp only [rolm]
  exact congrArg Vint (Int.rolm_rolm _ _ _ _ _ int_wordsize_divides_modulus)

theorem rolm_zero :
    ∀ x m,
    rolm x Int.zero m = and x (Vint m) := by
  intro x m
  cases x <;> simp [rolm, and, Int.rolm, Wrd.rolm, Wrd.rol]

theorem addl_commut : ∀ x y, addl x y = addl y x := by
  intro x y
  cases x <;> cases y <;> simp [addl, Archi.ptr64, Int64.add, BitVec.add_comm]

theorem addl_assoc : ∀ x y z, addl (addl x y) z = addl x (addl y z) := by
  intro x y z
  cases x <;> cases y <;> cases z <;>
    simp [addl, Archi.ptr64, Int64.add, ptrofs_of_int64_eq, Ptrofs.add, BitVec.add_assoc]
  all_goals ac_rfl

theorem addl_permut : ∀ x y z, addl x (addl y z) = addl y (addl x z) := by
  intro x y z
  rw [addl_commut y z, ← addl_assoc, addl_commut]

theorem addl_permut_4 :
    ∀ x y z t, addl (addl x y) (addl z t) = addl (addl x z) (addl y t) := by
  intro x y z t
  rw [addl_permut, addl_assoc, addl_permut, ← addl_assoc]

theorem negl_addl_distr : ∀ x y, negl (addl x y) = addl (negl x) (negl y) := by
  intro x y
  cases x <;> cases y <;>
    simp [negl, addl, Archi.ptr64, Int64.neg, Int64.add, BitVec.neg_add, BitVec.sub_eq_add_neg]

theorem subl_addl_opp : ∀ x y, subl x (Vlong y) = addl x (Vlong (Int64.neg y)) := by
  intro x y
  cases x <;>
    simp [subl, addl, Archi.ptr64, Int64.sub, Int64.add, Int64.neg, ptrofs_of_int64_eq,
      Ptrofs.add, Ptrofs.sub, BitVec.sub_eq_add_neg]

theorem subl_opp_addl : ∀ x y, subl x (Vlong (Int64.neg y)) = addl x (Vlong y) := by
  intro x y
  rw [subl_addl_opp]
  simp [Int64.neg]

theorem subl_addl_l :
    ∀ v1 v2 i, subl (addl v1 (Vlong i)) v2 = addl (subl v1 v2) (Vlong i) := by
  intro v1 v2 i
  cases v1 <;> cases v2 <;>
    simp [subl, addl, Archi.ptr64, Int64.sub, Int64.add, ptrofs_of_int64_eq, ptrofs_to_int64_eq,
      Ptrofs.add, Ptrofs.sub, BitVec.sub_add_comm]
  all_goals (split <;> simp [BitVec.sub_add_comm])

theorem subl_addl_r :
    ∀ v1 v2 i, subl v1 (addl v2 (Vlong i)) = addl (subl v1 v2) (Vlong (Int64.neg i)) := by
  intro v1 v2 i
  cases v1 <;> cases v2 <;>
    simp [subl, addl, Archi.ptr64, Int64.sub, Int64.add, Int64.neg, ptrofs_of_int64_eq,
      ptrofs_to_int64_eq, Ptrofs.add, Ptrofs.sub, BitVec.sub_eq_add_neg, BitVec.neg_add,
      BitVec.add_assoc]
  all_goals (split <;> simp [BitVec.add_assoc])

theorem mull_commut : ∀ x y, mull x y = mull y x := by
  intro x y
  cases x <;> cases y <;> simp [mull, Int64.mul, BitVec.mul_comm]

theorem mull_assoc : ∀ x y z, mull (mull x y) z = mull x (mull y z) := by
  intro x y z
  cases x <;> cases y <;> cases z <;> simp [mull, Int64.mul, BitVec.mul_assoc]

theorem mull_addl_distr_l :
    ∀ x y z, mull (addl x y) z = addl (mull x z) (mull y z) := by
  intro x y z
  cases x <;> cases y <;> cases z <;>
    simp [mull, addl, Archi.ptr64, Int64.mul, Int64.add, BitVec.add_mul]

theorem mull_addl_distr_r :
    ∀ x y z, mull x (addl y z) = addl (mull x y) (mull x z) := by
  intro x y z
  cases x <;> cases y <;> cases z <;>
    simp [mull, addl, Archi.ptr64, Int64.mul, Int64.add, BitVec.mul_add]

theorem andl_commut : ∀ x y, andl x y = andl y x := by
  intro x y; cases x <;> cases y <;> simp [andl, BitVec.and_comm]

theorem andl_assoc : ∀ x y z, andl (andl x y) z = andl x (andl y z) := by
  intro x y z; cases x <;> cases y <;> cases z <;> simp [andl, BitVec.and_assoc]

theorem orl_commut : ∀ x y, orl x y = orl y x := by
  intro x y; cases x <;> cases y <;> simp [orl, BitVec.or_comm]

theorem orl_assoc : ∀ x y z, orl (orl x y) z = orl x (orl y z) := by
  intro x y z; cases x <;> cases y <;> cases z <;> simp [orl, BitVec.or_assoc]

theorem xorl_commut : ∀ x y, xorl x y = xorl y x := by
  intro x y; cases x <;> cases y <;> simp [xorl, BitVec.xor_comm]

theorem xorl_assoc : ∀ x y z, xorl (xorl x y) z = xorl x (xorl y z) := by
  intro x y z; cases x <;> cases y <;> cases z <;> simp [xorl, BitVec.xor_assoc]

theorem notl_xorl : ∀ x, notl x = xorl x (Vlong Int64.mone) := by
  intro x; cases x <;> rfl

theorem divls_pow2 :
    ∀ x n logn y,
    Int64.is_power2' n = some logn → Int.ltu logn (Int.repr 63) = true →
    divls x (Vlong n) = some y →
    shrxl x (Vint logn) = some y := by
  intro x n logn y H H0 H1
  cases x <;> simp only [divls, reduceCtorEq] at H1
  rename_i i
  split at H1
  · cases H1
  · cases H1
    simp only [shrxl, H0, if_true]
    have h := Int64.is_power2'_correct _ _ H
    rw [Int64.shrx', Int64.shl'_mul_two_p, ← h, Int64.mul_commut, Int64.mul_one,
      Int64.repr_unsigned]

theorem divls_one :
    ∀ n, divls (Vlong n) (Vlong Int64.one) = some (Vlong n) := by
  intro n
  have h1 : Int64.eq Int64.one Int64.zero = false := by decide
  have h2 : Int64.eq Int64.one Int64.mone = false := by decide
  have h3 : Wrd.signed (Int64.one : int64) = 1 := by decide
  simp only [divls, h1, h2, Bool.and_false, Bool.or_false, Bool.false_eq_true, if_false]
  simp [Int64.divs, Wrd.divs, zquot, Wrd.repr, Wrd.signed]

theorem divlu_pow2 :
    ∀ x n logn y,
    Int64.is_power2' n = some logn →
    divlu x (Vlong n) = some y →
    shrlu x (Vint logn) = y := by
  intro x n logn y H H0
  cases x <;> simp only [divlu, reduceCtorEq] at H0
  rename_i i
  split at H0
  · cases H0
  · cases H0
    simp only [shrlu, Int64.is_power2'_range _ _ H, if_true]
    exact congrArg Vlong (Int64.divu_pow2' i n logn H).symm

theorem divlu_one :
    ∀ n, divlu (Vlong n) (Vlong Int64.one) = some (Vlong n) := by
  intro n
  simp [divlu, Int64.divu, Wrd.divu, zdiv, Wrd.repr, Wrd.unsigned]

theorem modlu_pow2 :
    ∀ x n logn y,
    Int64.is_power2 n = some logn →
    modlu x (Vlong n) = some y →
    andl x (Vlong (Int64.sub n Int64.one)) = y := by
  intro x n logn y h1 h2
  cases x <;> simp only [modlu, reduceCtorEq] at h2
  rename_i i
  split at h2
  · cases h2
  · cases h2
    simp only [andl]
    exact congrArg Vlong (Wrd.moduAndPow2 h1).symm

-- Lean: `Int.ltu n (Int.repr 63)` implies `Int.ltu n Int64.iwordsize'` (Rocq: `Int.ltu_inv`, `zlt_true`).
private theorem int_ltu_63_iwordsize' (n : int) (H : Int.ltu n (Int.repr 63) = true) :
    Int.ltu n Int64.iwordsize' = true := by
  simp only [Int.ltu, Wrd.ltu, Int.repr, Wrd.repr, Int64.iwordsize', Int64.zwordsize, Wrd.unsigned,
    Wrd.zwordsize] at H ⊢
  simp at H ⊢
  omega

theorem shrxl_carry :
    ∀ x y z,
    shrxl x y = some z →
    addl (shrl x y) (shrl_carry x y) = z := by
  intro x y z H
  cases x <;> cases y <;> simp only [shrxl, reduceCtorEq] at H
  rename_i i i0
  split at H
  · rename_i h
    cases H
    simp only [shrl, shrl_carry, int_ltu_63_iwordsize' i0 h, if_true, addl]
    exact congrArg Vlong (Int64.shrx'_carry i i0 h).symm
  · cases H


theorem shrxl_shrl_2 :
    ∀ n x z,
    shrxl x (Vint n) = some z →
    z = (if Int.eq n Int.zero then x else
           shrl (addl x (shrlu (shrl x (Vint (Int.repr 63)))
                        (Vint (Int.sub (Int.repr 64) n))))
                (Vint n)) := by
  intro n x z H
  cases x <;> simp only [shrxl, reduceCtorEq] at H
  rename_i i
  split at H
  · rename_i LT
    cases H
    by_cases hn : n = Int.zero
    · subst hn
      simp only [show Int.eq Int.zero Int.zero = true from rfl, if_true]
      exact congrArg Vlong (Int64.shrx'_zero i)
    · have hne : Int.eq n Int.zero = false := by
        simpa [Int.eq, Wrd.eq] using hn
      have h1 : Int.ltu (Int.repr 63) Int64.iwordsize' = true := by decide
      have h2 : Int.ltu (Int.sub (Int.repr 64) n) Int64.iwordsize' = true := by
        have hn' : n ≠ 0#32 := hn
        simp only [Int.ltu, Wrd.ltu, Int.repr, Wrd.repr, Int64.iwordsize', Int64.zwordsize,
          Wrd.unsigned, Wrd.zwordsize, Int.sub, Wrd.sub] at LT ⊢
        simp at LT ⊢
        bv_omega
      simp only [hne, Bool.false_eq_true, if_false, shrl, shrlu, addl, h1, h2,
        int_ltu_63_iwordsize' n LT, if_true]
      exact congrArg Vlong (Int64.shrx'_shr_2 i n LT)
  · cases H

theorem negate_cmp_bool :
    ∀ c x y, cmp_bool (negate_comparison c) x y = option_map not (cmp_bool c x y) := by
  intro c x y
  cases x <;> cases y <;> simp [cmp_bool, option_map, Int.cmp, Wrd.negate_cmp]

-- Lean: Rocq's `destruct c; auto` inside `negate_cmpu_bool`.
private theorem cmp_different_blocks_negate (c : comparison) :
    cmp_different_blocks (negate_comparison c) = option_map not (cmp_different_blocks c) := by
  cases c <;> rfl

theorem negate_cmpu_bool :
    ∀ valid_ptr c x y,
    cmpu_bool valid_ptr (negate_comparison c) x y =
      option_map not (cmpu_bool valid_ptr c x y) := by
  intro valid_ptr c x y
  cases x <;> cases y <;> simp [cmpu_bool, option_map, Int.cmpu, Wrd.negate_cmpu, Archi.ptr64]

theorem negate_cmpl_bool :
    ∀ c x y, cmpl_bool (negate_comparison c) x y = option_map not (cmpl_bool c x y) := by
  intro c x y
  cases x <;> cases y <;> simp [cmpl_bool, option_map, Int64.cmp, Wrd.negate_cmp]

theorem negate_cmplu_bool :
    ∀ valid_ptr c x y,
    cmplu_bool valid_ptr (negate_comparison c) x y =
      option_map not (cmplu_bool valid_ptr c x y) := by
  intro valid_ptr c x y
  cases x <;> cases y <;> simp only [cmplu_bool, Archi.ptr64, Bool.not_true, Bool.false_eq_true,
    if_false] <;> try rfl
  case Vlong.Vlong => simp [option_map, Int64.cmpu, Wrd.negate_cmpu]
  case Vptr.Vptr b1 o1 b2 o2 =>
    by_cases h : b1 = b2
    · simp only [h, if_true]
      split <;> simp_all [option_map, Ptrofs.cmpu, Wrd.negate_cmpu]
    · simp only [h, if_false]
      split <;> simp_all [cmp_different_blocks_negate, option_map]
  all_goals split <;> simp_all [cmp_different_blocks_negate, option_map]

theorem not_of_optbool :
    ∀ ob, of_optbool (option_map not ob) = notbool (of_optbool ob) := by
  intro ob; cases ob with
  | none => rfl
  | some b => cases b <;> rfl

theorem negate_cmp :
    ∀ c x y,
    cmp (negate_comparison c) x y = notbool (cmp c x y) := by
  intro c x y
  unfold cmp; rw [negate_cmp_bool]; apply not_of_optbool

theorem negate_cmpu :
    ∀ valid_ptr c x y,
    cmpu valid_ptr (negate_comparison c) x y =
      notbool (cmpu valid_ptr c x y) := by
  intro valid_ptr c x y
  unfold cmpu; rw [negate_cmpu_bool]; apply not_of_optbool

theorem swap_cmp_bool :
    ∀ c x y,
    cmp_bool (swap_comparison c) x y = cmp_bool c y x := by
  intro c x y
  cases x <;> cases y <;> simp [cmp_bool, Int.cmp, Wrd.swap_cmp]

-- Lean: Rocq's `destruct c; auto` inside `swap_cmpu_bool`.
private theorem cmp_different_blocks_swap (c : comparison) :
    cmp_different_blocks (swap_comparison c) = cmp_different_blocks c := by
  cases c <;> rfl

theorem swap_cmpu_bool :
    ∀ valid_ptr c x y,
    cmpu_bool valid_ptr (swap_comparison c) x y =
      cmpu_bool valid_ptr c y x := by
  intro valid_ptr c x y
  cases x <;> cases y <;> simp [cmpu_bool, Int.cmpu, Wrd.swap_cmpu, Archi.ptr64]

theorem swap_cmpl_bool :
    ∀ c x y,
    cmpl_bool (swap_comparison c) x y = cmpl_bool c y x := by
  intro c x y
  cases x <;> cases y <;> simp [cmpl_bool, Int64.cmp, Wrd.swap_cmp]

theorem swap_cmplu_bool :
    ∀ valid_ptr c x y,
    cmplu_bool valid_ptr (swap_comparison c) x y = cmplu_bool valid_ptr c y x := by
  intro valid_ptr c x y
  cases x <;> cases y <;> simp only [cmplu_bool, Archi.ptr64, Bool.not_true, Bool.false_eq_true,
    if_false, cmp_different_blocks_swap] <;> try rfl
  · simp [Int64.cmpu, Wrd.swap_cmpu]
  · rename_i b1 o1 b2 o2
    by_cases h : b1 = b2
    · subst h
      simp only [if_true]
      rw [Bool.and_comm]
      split <;> simp [Ptrofs.cmpu, Wrd.swap_cmpu]
    · simp only [h, Ne.symm h, if_false]
      rw [Bool.and_comm]

theorem negate_cmpf_eq :
    ∀ v1 v2, notbool (cmpf Cne v1 v2) = cmpf Ceq v1 v2 := by
  intro v1 v2
  cases v1 <;> cases v2 <;> try rfl
  rename_i f f0
  simp only [cmpf, cmpf_bool, Float.cmp_ne_eq]
  cases Float.cmp Ceq f f0 <;> rfl

theorem negate_cmpf_ne :
    ∀ v1 v2, notbool (cmpf Ceq v1 v2) = cmpf Cne v1 v2 := by
  intro v1 v2
  cases v1 <;> cases v2 <;> try rfl
  rename_i f f0
  simp only [cmpf, cmpf_bool, Float.cmp_ne_eq]
  cases Float.cmp Ceq f f0 <;> rfl

theorem cmpf_le :
    ∀ v1 v2, cmpf Cle v1 v2 = or (cmpf Clt v1 v2) (cmpf Ceq v1 v2) := by
  intro v1 v2
  cases v1 <;> cases v2 <;> try rfl
  rename_i f f0
  simp only [cmpf, cmpf_bool, Float.cmp_le_lt_eq]
  cases Float.cmp Clt f f0 <;> cases Float.cmp Ceq f f0 <;> rfl

theorem cmpf_ge :
    ∀ v1 v2, cmpf Cge v1 v2 = or (cmpf Cgt v1 v2) (cmpf Ceq v1 v2) := by
  intro v1 v2
  cases v1 <;> cases v2 <;> try rfl
  rename_i f f0
  simp only [cmpf, cmpf_bool, Float.cmp_ge_gt_eq]
  cases Float.cmp Cgt f f0 <;> cases Float.cmp Ceq f f0 <;> rfl

theorem cmp_ne_0_optbool :
    ∀ ob, cmp Cne (of_optbool ob) (Vint Int.zero) = of_optbool ob := by
  intro ob; cases ob with
  | none => rfl
  | some b => cases b <;> rfl

theorem cmp_eq_1_optbool :
    ∀ ob, cmp Ceq (of_optbool ob) (Vint Int.one) = of_optbool ob := by
  intro ob; cases ob with
  | none => rfl
  | some b => cases b <;> rfl

theorem cmp_eq_0_optbool :
    ∀ ob, cmp Ceq (of_optbool ob) (Vint Int.zero) = of_optbool (option_map not ob) := by
  intro ob; cases ob with
  | none => rfl
  | some b => cases b <;> rfl

theorem cmp_ne_1_optbool :
    ∀ ob, cmp Cne (of_optbool ob) (Vint Int.one) = of_optbool (option_map not ob) := by
  intro ob; cases ob with
  | none => rfl
  | some b => cases b <;> rfl

theorem cmpu_ne_0_optbool :
    ∀ valid_ptr ob,
    cmpu valid_ptr Cne (of_optbool ob) (Vint Int.zero) = of_optbool ob := by
  intro valid_ptr ob; cases ob with
  | none => rfl
  | some b => cases b <;> rfl

theorem cmpu_eq_1_optbool :
    ∀ valid_ptr ob,
    cmpu valid_ptr Ceq (of_optbool ob) (Vint Int.one) = of_optbool ob := by
  intro valid_ptr ob; cases ob with
  | none => rfl
  | some b => cases b <;> rfl

theorem cmpu_eq_0_optbool :
    ∀ valid_ptr ob,
    cmpu valid_ptr Ceq (of_optbool ob) (Vint Int.zero) = of_optbool (option_map not ob) := by
  intro valid_ptr ob; cases ob with
  | none => rfl
  | some b => cases b <;> rfl

theorem cmpu_ne_1_optbool :
    ∀ valid_ptr ob,
    cmpu valid_ptr Cne (of_optbool ob) (Vint Int.one) = of_optbool (option_map not ob) := by
  intro valid_ptr ob; cases ob with
  | none => rfl
  | some b => cases b <;> rfl

theorem zero_ext_and :
    ∀ n v,
    0 ≤ n →
    Val.zero_ext n v = Val.and v (Vint (Int.repr (two_p n - 1))) := by
  intro n v hn
  cases v <;> simp only [zero_ext, and]
  rename_i i
  have h := Wrd.andZeroExtMask32 n hn i Wrd.mone
  have hm : ∀ z : I32, Wrd.and z Wrd.mone = z := fun _ => BitVec.and_allOnes
  have hm' : ∀ z : I32, Wrd.and Wrd.mone z = z := fun _ => BitVec.allOnes_and
  rw [hm, hm'] at h
  have ht : two_p n = (2 : Int) ^ n.toNat := by simp [two_p, show ¬ n < 0 by omega]
  rw [ht]
  exact congrArg Vint h

theorem zero_ext_andl :
    ∀ n v,
    0 ≤ n →
    Val.zero_ext_l n v = Val.andl v (Vlong (Int64.repr (two_p n - 1))) := by
  intro n v hn
  cases v <;> simp only [zero_ext_l, andl]
  rename_i i
  have h := Wrd.andZeroExtMask64 n hn i Wrd.mone
  have hm : ∀ z : I64, Wrd.and z Wrd.mone = z := fun _ => BitVec.and_allOnes
  have hm' : ∀ z : I64, Wrd.and Wrd.mone z = z := fun _ => BitVec.allOnes_and
  rw [hm, hm'] at h
  have ht : two_p n = (2 : Int) ^ n.toNat := by simp [two_p, show ¬ n < 0 by omega]
  rw [ht]
  exact congrArg Vlong h

theorem rolm_lt_zero :
    ∀ v, rolm v Int.one Int.one = cmp Clt v (Vint Int.zero) := by
  intro v
  cases v <;> simp only [rolm, cmp, cmp_bool, of_optbool]
  rename_i i
  have h := Int.shru_rolm i (Int.repr (Int.zwordsize - 1)) (by decide)
  rw [show Int.sub Int.iwordsize (Int.repr (Int.zwordsize - 1)) = Int.one by decide,
    show Int.shru Int.mone (Int.repr (Int.zwordsize - 1)) = Int.one by decide,
    Int.shru_lt_zero] at h
  rw [← h]
  simp only [Int.cmp, Wrd.cmp]
  change Vint (if Wrd.lt i Int.zero = true then Int.one else Int.zero) = _
  cases Wrd.lt i Int.zero <;> rfl

theorem rolm_ge_zero :
    ∀ v,
    xor (rolm v Int.one Int.one) (Vint Int.one) = cmp Cge v (Vint Int.zero) := by
  intro v
  rw [rolm_lt_zero]
  cases v <;> simp only [cmp, cmp_bool, of_optbool, xor]
  rename_i i
  simp only [Int.cmp, Wrd.cmp]
  cases Wrd.lt i Int.zero <;> decide


/-- The ``is less defined'' relation between values.
    A value is less defined than itself, and `Vundef` is
    less defined than any value. -/
inductive lessdef : val → val → Prop where
  | lessdef_refl : ∀ v, lessdef v v
  | lessdef_undef : ∀ v, lessdef Vundef v
export lessdef (lessdef_refl lessdef_undef)

theorem lessdef_same :
    ∀ v1 v2, v1 = v2 → lessdef v1 v2 := by
  intro v1 v2 h; subst v2; exact lessdef_refl _

theorem lessdef_trans :
    ∀ v1 v2 v3, lessdef v1 v2 → lessdef v2 v3 → lessdef v1 v3 := by
  intro v1 v2 v3 h1 h2
  cases h1 with
  | lessdef_refl => exact h2
  | lessdef_undef => exact lessdef_undef _

-- Lean: the constructor binders are implicit (CONVENTIONS P8).
inductive lessdef_list : List val → List val → Prop where
  | lessdef_list_nil :
      lessdef_list [] []
  | lessdef_list_cons :
      ∀ {v1 v2 vl1 vl2},
      lessdef v1 v2 → lessdef_list vl1 vl2 →
      lessdef_list (v1 :: vl1) (v2 :: vl2)
export lessdef_list (lessdef_list_nil lessdef_list_cons)

-- Rocq: Global Hint Resolve lessdef_refl lessdef_undef lessdef_list_nil lessdef_list_cons : core.

theorem lessdef_list_inv :
    ∀ vl1 vl2, lessdef_list vl1 vl2 → vl1 = vl2 ∨ Vundef ∈ vl1 := by
  intro vl1 vl2 h
  induction h with
  | lessdef_list_nil => exact .inl rfl
  | lessdef_list_cons hv _ ih =>
    cases hv with
    | lessdef_refl =>
      rcases ih with ih | ih
      · exact .inl (by rw [ih])
      · exact .inr (List.mem_cons_of_mem _ ih)
    | lessdef_undef => exact .inr (List.mem_cons_self ..)

theorem lessdef_list_trans :
    ∀ vl1 vl2, lessdef_list vl1 vl2 → ∀ vl3, lessdef_list vl2 vl3 → lessdef_list vl1 vl3 := by
  intro vl1 vl2 h
  induction h with
  | lessdef_list_nil => intro vl3 h; exact h
  | lessdef_list_cons hv _ ih =>
    intro vl3 h3
    cases h3 with
    | lessdef_list_cons hv' hl' => exact lessdef_list_cons (lessdef_trans _ _ _ hv hv') (ih _ hl')

/-! Compatibility of operations with the `lessdef` relation. -/

theorem load_result_lessdef :
    ∀ chunk v1 v2,
    lessdef v1 v2 → lessdef (load_result chunk v1) (load_result chunk v2) := by
  intro chunk v1 v2 h
  cases h with
  | lessdef_refl => exact lessdef_refl _
  | lessdef_undef => cases chunk <;> exact lessdef_undef _

theorem norm_bool_is_lessdef :
    ∀ v, lessdef (norm_bool v) v := by
  intro v; unfold norm_bool
  split
  · exact lessdef_refl _
  · exact lessdef_undef _

theorem norm_bool_lessdef :
    ∀ v1 v2, lessdef v1 v2 → lessdef (norm_bool v1) (norm_bool v2) := by
  intro v1 v2 h
  cases h with
  | lessdef_refl => exact lessdef_refl _
  | lessdef_undef => exact lessdef_undef _

theorem zero_ext_lessdef :
    ∀ n v1 v2, lessdef v1 v2 → lessdef (zero_ext n v1) (zero_ext n v2) := by
  intro n v1 v2 h
  cases h with
  | lessdef_refl => exact lessdef_refl _
  | lessdef_undef => exact lessdef_undef _

theorem sign_ext_lessdef :
    ∀ n v1 v2, lessdef v1 v2 → lessdef (sign_ext n v1) (sign_ext n v2) := by
  intro n v1 v2 h
  cases h with
  | lessdef_refl => exact lessdef_refl _
  | lessdef_undef => exact lessdef_undef _

theorem singleoffloat_lessdef :
    ∀ v1 v2, lessdef v1 v2 → lessdef (singleoffloat v1) (singleoffloat v2) := by
  intro v1 v2 h
  cases h with
  | lessdef_refl => exact lessdef_refl _
  | lessdef_undef => exact lessdef_undef _

theorem add_lessdef :
    ∀ v1 v1' v2 v2',
    lessdef v1 v1' → lessdef v2 v2' → lessdef (add v1 v2) (add v1' v2') := by
  intro v1 v1' v2 v2' h1 h2
  cases h1 with
  | lessdef_undef => exact lessdef_undef _
  | lessdef_refl =>
    cases h2 with
    | lessdef_refl => exact lessdef_refl _
    | lessdef_undef => cases v1 <;> exact lessdef_undef _

theorem addl_lessdef :
    ∀ v1 v1' v2 v2',
    lessdef v1 v1' → lessdef v2 v2' → lessdef (addl v1 v2) (addl v1' v2') := by
  intro v1 v1' v2 v2' h1 h2
  cases h1 with
  | lessdef_undef => exact lessdef_undef _
  | lessdef_refl =>
    cases h2 with
    | lessdef_refl => exact lessdef_refl _
    | lessdef_undef => cases v1 <;> exact lessdef_undef _

-- Lean: monotonicity of the weak-validity test (Rocq: proved inline by `rewrite orb_true_iff`).
private theorem weak_valid_ptr_mono (valid_ptr valid_ptr' : block → Int → Bool)
    (H : ∀ b ofs, valid_ptr b ofs = true → valid_ptr' b ofs = true) (b : block) (ofs : Int)
    (h : (valid_ptr b ofs || valid_ptr b (ofs - 1)) = true) :
    (valid_ptr' b ofs || valid_ptr' b (ofs - 1)) = true := by
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact .inl (H _ _ h)
  · exact .inr (H _ _ h)

theorem cmpu_bool_lessdef :
    ∀ valid_ptr valid_ptr' c v1 v1' v2 v2' b,
    (∀ b ofs, valid_ptr b ofs = true → valid_ptr' b ofs = true) →
    lessdef v1 v1' → lessdef v2 v2' →
    cmpu_bool valid_ptr c v1 v2 = some b →
    cmpu_bool valid_ptr' c v1' v2' = some b := by
  intro valid_ptr valid_ptr' c v1 v1' v2 v2' b H h1 h2 h
  cases h1 with
  | lessdef_undef => simp [cmpu_bool] at h
  | lessdef_refl =>
    cases h2 with
    | lessdef_undef => cases v1 <;> simp [cmpu_bool] at h
    | lessdef_refl =>
      cases v1 <;> cases v2 <;> simp_all [cmpu_bool, Archi.ptr64]

theorem cmplu_bool_lessdef :
    ∀ valid_ptr valid_ptr' c v1 v1' v2 v2' b,
    (∀ b ofs, valid_ptr b ofs = true → valid_ptr' b ofs = true) →
    lessdef v1 v1' → lessdef v2 v2' →
    cmplu_bool valid_ptr c v1 v2 = some b →
    cmplu_bool valid_ptr' c v1' v2' = some b := by
  intro valid_ptr valid_ptr' c v1 v1' v2 v2' b H h1 h2 h
  have X := weak_valid_ptr_mono valid_ptr valid_ptr' H
  cases h1 with
  | lessdef_undef => simp [cmplu_bool] at h
  | lessdef_refl =>
    cases h2 with
    | lessdef_undef => cases v1 <;> simp [cmplu_bool] at h
    | lessdef_refl =>
      cases v1 <;> cases v2 <;> simp only [cmplu_bool, Archi.ptr64, Bool.not_true,
        Bool.false_eq_true, if_false] at h ⊢ <;> try exact h
      case Vlong.Vptr n b o =>
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          rw [if_pos (by simp only [Bool.and_eq_true]; exact ⟨hc.1, X _ _ hc.2⟩)]
          exact h
        · exact absurd h (by simp)
      case Vptr.Vlong b o n =>
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          rw [if_pos (by simp only [Bool.and_eq_true]; exact ⟨hc.1, X _ _ hc.2⟩)]
          exact h
        · exact absurd h (by simp)
      case Vptr.Vptr b1 o1 b2 o2 =>
        by_cases hb : b1 = b2
        · simp only [hb, if_true] at h ⊢
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            rw [if_pos (by simp only [Bool.and_eq_true]; exact ⟨X _ _ hc.1, X _ _ hc.2⟩)]
            exact h
          · exact absurd h (by simp)
        · simp only [hb, if_false] at h ⊢
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            rw [if_pos (by simp only [Bool.and_eq_true]; exact ⟨H _ _ hc.1, H _ _ hc.2⟩)]
            exact h
          · exact absurd h (by simp)

theorem of_optbool_lessdef :
    ∀ ob ob',
    (∀ b, ob = some b → ob' = some b) →
    lessdef (of_optbool ob) (of_optbool ob') := by
  intro ob ob' h
  cases ob with
  | none => exact lessdef_undef _
  | some b => rw [h b rfl]; exact lessdef_refl _

theorem longofwords_lessdef :
    ∀ v1 v2 v1' v2',
    lessdef v1 v1' → lessdef v2 v2' → lessdef (longofwords v1 v2) (longofwords v1' v2') := by
  intro v1 v2 v1' v2' h1 h2
  cases h1 with
  | lessdef_undef => exact lessdef_undef _
  | lessdef_refl =>
    cases h2 with
    | lessdef_refl => exact lessdef_refl _
    | lessdef_undef => cases v1 <;> exact lessdef_undef _

theorem loword_lessdef :
    ∀ v v', lessdef v v' → lessdef (loword v) (loword v') := by
  intro v v' h
  cases h with
  | lessdef_refl => exact lessdef_refl _
  | lessdef_undef => exact lessdef_undef _

theorem hiword_lessdef :
    ∀ v v', lessdef v v' → lessdef (hiword v) (hiword v') := by
  intro v v' h
  cases h with
  | lessdef_refl => exact lessdef_refl _
  | lessdef_undef => exact lessdef_undef _

theorem offset_ptr_zero :
    ∀ v, lessdef (offset_ptr v Ptrofs.zero) v := by
  intro v
  cases v <;> simp [offset_ptr, Ptrofs.add, Ptrofs.zero] <;> first | exact lessdef_undef _ | exact lessdef_refl _

theorem offset_ptr_assoc :
    ∀ v d1 d2, offset_ptr (offset_ptr v d1) d2 = offset_ptr v (Ptrofs.add d1 d2) := by
  intro v d1 d2
  cases v <;> simp [offset_ptr, Ptrofs.add, BitVec.add_assoc]

theorem lessdef_normalize :
    ∀ v ty, lessdef (normalize v ty) v := by
  intro v ty
  cases v <;> cases ty <;> simp only [normalize, Archi.ptr64, if_true] <;>
    first | exact lessdef_undef _ | exact lessdef_refl _

theorem normalize_lessdef :
    ∀ v v' ty, lessdef v v' → lessdef (normalize v ty) (normalize v' ty) := by
  intro v v' ty h
  cases h with
  | lessdef_refl => exact lessdef_refl _
  | lessdef_undef => exact lessdef_undef _

theorem select_lessdef :
    ∀ ob ob' v1 v1' v2 v2' ty,
    ob = none ∨ ob = ob' →
    lessdef v1 v1' → lessdef v2 v2' →
    lessdef (select ob v1 v2 ty) (select ob' v1' v2' ty) := by
  intro ob ob' v1 v1' v2 v2' ty h h1 h2
  rcases h with h | h
  · subst ob; exact lessdef_undef _
  · subst ob'
    cases ob with
    | none => exact lessdef_undef _
    | some b =>
      apply normalize_lessdef
      cases b
      · exact h2
      · exact h1

theorem has_argtype_lessdef : ∀ v r v',
    has_argtype v r → lessdef v v' → has_argtype v' r := by
  intro v r v' h1 h2
  cases h2 with
  | lessdef_refl => exact h1
  | lessdef_undef => cases r <;> simp [has_argtype] at h1 ⊢

theorem has_argtype_list_lessdef : ∀ vl rl vl',
    has_argtype_list vl rl → lessdef_list vl vl' → has_argtype_list vl' rl := by
  intro vl rl vl' h1 h2
  induction h2 generalizing rl with
  | lessdef_list_nil => exact h1
  | lessdef_list_cons hv _ ih =>
    cases h1 with
    | list_forall2_cons _ _ _ _ ha hl =>
      exact list_forall2_cons _ _ _ _ (has_argtype_lessdef _ _ _ ha hv) (ih _ hl)

/-! # Values and memory injections -/

/-- A memory injection `f` is a function from addresses to either `None`
  or `Some` of an address and an offset.  It defines a correspondence
  between the blocks of two memory states `m1` and `m2`:
- if `f b = None`, the block `b` of `m1` has no equivalent in `m2`;
- if `f b = Some(b', ofs)`, the block `b` of `m2` corresponds to
  a sub-block at offset `ofs` of the block `b'` in `m2`. -/
abbrev meminj : Type := block → Option (block × Int)

/-- A memory injection defines a relation between values that is the
  identity relation, except for pointer values which are shifted
  as prescribed by the memory injection.  Moreover, `Vundef` values
  inject into any other value. -/
inductive inject (mi : meminj) : val → val → Prop where
  | inject_int :
      ∀ i, inject mi (Vint i) (Vint i)
  | inject_long :
      ∀ i, inject mi (Vlong i) (Vlong i)
  | inject_float :
      ∀ f, inject mi (Vfloat f) (Vfloat f)
  | inject_single :
      ∀ f, inject mi (Vsingle f) (Vsingle f)
  | inject_ptr :
      ∀ b1 ofs1 b2 ofs2 delta,
      mi b1 = some (b2, delta) →
      ofs2 = Ptrofs.add ofs1 (Ptrofs.repr delta) →
      inject mi (Vptr b1 ofs1) (Vptr b2 ofs2)
  | val_inject_undef : ∀ v,
      inject mi Vundef v
export inject (inject_int inject_long inject_float inject_single inject_ptr val_inject_undef)

-- Rocq: Global Hint Constructors inject : core.

-- Lean: the constructor binders are implicit (CONVENTIONS P8).
inductive inject_list (mi : meminj) : List val → List val → Prop where
  | inject_list_nil :
      inject_list mi [] []
  | inject_list_cons : ∀ {v v' vl vl'},
      inject mi v v' → inject_list mi vl vl' →
      inject_list mi (v :: vl) (v' :: vl')
export inject_list (inject_list_nil inject_list_cons)

-- Rocq: Global Hint Resolve inject_list_nil inject_list_cons : core.

theorem inject_ptrofs :
    ∀ mi i, inject mi (Vptrofs i) (Vptrofs i) := by
  intro mi i
  simp only [Vptrofs, Archi.ptr64, if_true]
  exact inject_long _

-- Rocq: Global Hint Resolve inject_ptrofs : core.

section VAL_INJ_OPS

variable (f : meminj)

theorem load_result_inject :
    ∀ chunk v1 v2,
    inject f v1 v2 →
    inject f (Val.load_result chunk v1) (Val.load_result chunk v2) := by
  intro chunk v1 v2 h
  cases h with
  | inject_ptr b1 ofs1 b2 ofs2 delta hm ho =>
    cases chunk <;> simp only [load_result, Archi.ptr64, if_true] <;>
      first | exact val_inject_undef _ | exact inject_ptr _ _ _ _ _ hm ho
  | val_inject_undef => cases chunk <;> exact val_inject_undef _
  | inject_int i =>
    cases chunk <;> simp only [load_result] <;>
      first | exact inject_int _ | exact val_inject_undef _ | skip
    unfold norm_bool
    split
    · exact inject_int _
    · exact val_inject_undef _
  | inject_long i => cases chunk <;> first | exact inject_long _ | exact val_inject_undef _
  | inject_float x => cases chunk <;> first | exact inject_float _ | exact val_inject_undef _
  | inject_single x => cases chunk <;> first | exact inject_single _ | exact val_inject_undef _

-- Lean: a rearrangement by `Ptrofs.add_assoc` and `Ptrofs.add_commut`.
private theorem ptrofs_add_shift (o d n : Ptrofs) :
    Ptrofs.add (Ptrofs.add o d) n = Ptrofs.add (Ptrofs.add o n) d := by
  rw [Ptrofs.add_assoc, Ptrofs.add_commut d n, ← Ptrofs.add_assoc]

theorem add_inject :
    ∀ v1 v1' v2 v2',
    inject f v1 v1' →
    inject f v2 v2' →
    inject f (Val.add v1 v2) (Val.add v1' v2') := by
  intro v1 v1' v2 v2' h1 h2
  cases h1 <;> cases h2 <;> simp only [add, Archi.ptr64, if_true] <;>
    first | exact inject_int _ | exact val_inject_undef _

theorem sub_inject :
    ∀ v1 v1' v2 v2',
    inject f v1 v1' →
    inject f v2 v2' →
    inject f (Val.sub v1 v2) (Val.sub v1' v2') := by
  intro v1 v1' v2 v2' h1 h2
  cases h1 <;> cases h2 <;> simp only [sub, Archi.ptr64, if_true] <;>
    first | exact inject_int _ | exact val_inject_undef _

theorem addl_inject :
    ∀ v1 v1' v2 v2',
    inject f v1 v1' →
    inject f v2 v2' →
    inject f (Val.addl v1 v2) (Val.addl v1' v2') := by
  intro v1 v1' v2 v2' h1 h2
  cases h1 <;> cases h2 <;> simp only [addl, Archi.ptr64, if_true] <;>
    first | exact inject_long _ | exact val_inject_undef _ | skip
  case inject_ptr.inject_long b1 o1 b2 o2 d hm ho n =>
    subst ho
    exact inject_ptr _ _ _ _ _ hm (ptrofs_add_shift _ _ _)
  case inject_long.inject_ptr n b1 o1 b2 o2 d hm ho =>
    subst ho
    exact inject_ptr _ _ _ _ _ hm (ptrofs_add_shift _ _ _)

theorem subl_inject :
    ∀ v1 v1' v2 v2',
    inject f v1 v1' →
    inject f v2 v2' →
    inject f (Val.subl v1 v2) (Val.subl v1' v2') := by
  intro v1 v1' v2 v2' h1 h2
  cases h1 <;> cases h2 <;> simp only [subl, Archi.ptr64, if_true, Bool.not_true,
    Bool.false_eq_true, if_false] <;>
    first | exact inject_long _ | exact val_inject_undef _ | skip
  case inject_ptr.inject_long b1 o1 b2 o2 d hm ho n =>
    subst ho
    refine inject_ptr _ _ _ _ _ hm ?_
    simp only [Ptrofs.sub, Ptrofs.add, Wrd.sub, Wrd.add]; bv_omega
  case inject_ptr.inject_ptr b1 o1 b2 o2 d hm ho b1' o1' b2' o2' d' hm' ho' =>
    subst ho ho'
    by_cases hb : b1 = b1'
    · subst hb
      rw [hm] at hm'
      cases hm'
      simp only [if_true, Ptrofs.sub_shifted]
      exact inject_long _
    · simp only [hb, if_false]
      exact val_inject_undef _

theorem offset_ptr_inject :
    ∀ v v' ofs, inject f v v' → inject f (offset_ptr v ofs) (offset_ptr v' ofs) := by
  intro v v' ofs h
  cases h <;> simp only [offset_ptr] <;> first | exact val_inject_undef _ | skip
  rename_i b1 o1 b2 o2 d hm ho
  subst ho
  exact inject_ptr _ _ _ _ _ hm (ptrofs_add_shift _ _ _)

theorem cmp_bool_inject :
    ∀ c v1 v2 v1' v2' b,
    inject f v1 v1' →
    inject f v2 v2' →
    Val.cmp_bool c v1 v2 = some b →
    Val.cmp_bool c v1' v2' = some b := by
  intro c v1 v2 v1' v2' b h1 h2 h
  cases h1 <;> cases h2 <;> simp_all [cmp_bool]

variable (valid_ptr1 valid_ptr2 : block → Int → Bool)

-- Lean: Rocq's `Let weak_valid_ptr1 b ofs := ...` and `weak_valid_ptr2` are local macros.
set_option hygiene false in
local macro "weak_valid_ptr1 " b:term:max ofs:term:max : term =>
  `(valid_ptr1 $b $ofs || valid_ptr1 $b ($ofs - 1))
set_option hygiene false in
local macro "weak_valid_ptr2 " b:term:max ofs:term:max : term =>
  `(valid_ptr2 $b $ofs || valid_ptr2 $b ($ofs - 1))

variable (valid_ptr_inj :
  ∀ b1 ofs b2 delta,
  f b1 = some (b2, delta) →
  valid_ptr1 b1 (Ptrofs.unsigned ofs) = true →
  valid_ptr2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)

variable (weak_valid_ptr_inj :
  ∀ b1 ofs b2 delta,
  f b1 = some (b2, delta) →
  weak_valid_ptr1 b1 (Ptrofs.unsigned ofs) = true →
  weak_valid_ptr2 b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true)

variable (weak_valid_ptr_no_overflow :
  ∀ b1 ofs b2 delta,
  f b1 = some (b2, delta) →
  weak_valid_ptr1 b1 (Ptrofs.unsigned ofs) = true →
  0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
  Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤ Ptrofs.max_unsigned)

variable (valid_different_ptrs_inj :
  ∀ b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
  b1 ≠ b2 →
  valid_ptr1 b1 (Ptrofs.unsigned ofs1) = true →
  valid_ptr1 b2 (Ptrofs.unsigned ofs2) = true →
  f b1 = some (b1', delta1) →
  f b2 = some (b2', delta2) →
  b1' ≠ b2' ∨
  Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠
    Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2)))

-- Lean: on x86-64 (`Archi.ptr64 = true`) the 32-bit comparison of pointers is undefined, so
-- the hypotheses are not needed.
theorem cmpu_bool_inject :
    ∀ c v1 v2 v1' v2' b,
    inject f v1 v1' →
    inject f v2 v2' →
    Val.cmpu_bool valid_ptr1 c v1 v2 = some b →
    Val.cmpu_bool valid_ptr2 c v1' v2' = some b := by
  intro c v1 v2 v1' v2' b h1 h2 h
  cases h1 <;> cases h2 <;> simp_all [cmpu_bool, Archi.ptr64]

include weak_valid_ptr_inj weak_valid_ptr_no_overflow valid_ptr_inj valid_different_ptrs_inj in
theorem cmplu_bool_inject :
    ∀ c v1 v2 v1' v2' b,
    inject f v1 v1' →
    inject f v2 v2' →
    Val.cmplu_bool valid_ptr1 c v1 v2 = some b →
    Val.cmplu_bool valid_ptr2 c v1' v2' = some b := by
  intro c v1 v2 v1' v2' b h1 h2 h
  cases h1 <;> cases h2 <;> simp only [cmplu_bool, Archi.ptr64, Bool.not_true,
    Bool.false_eq_true, if_false] at h ⊢ <;> try exact h
  case inject_long.inject_ptr n b1 ofs1 b2 ofs2 delta hm ho =>
    subst ho
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      rw [if_pos (by
        simp only [Bool.and_eq_true]; exact ⟨hc.1, weak_valid_ptr_inj _ _ _ _ hm hc.2⟩)]
      exact h
    · exact absurd h (by simp)
  case inject_ptr.inject_long b1 ofs1 b2 ofs2 delta hm ho n =>
    subst ho
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      rw [if_pos (by
        simp only [Bool.and_eq_true]; exact ⟨hc.1, weak_valid_ptr_inj _ _ _ _ hm hc.2⟩)]
      exact h
    · exact absurd h (by simp)
  case inject_ptr.inject_ptr b1 ofs1 b1' ofs1' d1 hm1 ho1 b2 ofs2 b2' ofs2' d2 hm2 ho2 =>
    subst ho1 ho2
    by_cases hb : b1 = b2
    · subst hb
      rw [hm1] at hm2
      simp only [Option.some.injEq, Prod.mk.injEq] at hm2
      rcases hm2 with ⟨rfl, rfl⟩
      simp only [if_true] at h ⊢
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        rw [if_pos (by
          simp only [Bool.and_eq_true]
          exact ⟨weak_valid_ptr_inj _ _ _ _ hm1 hc.1, weak_valid_ptr_inj _ _ _ _ hm1 hc.2⟩)]
        rw [Ptrofs.translate_cmpu c _ _ _ (weak_valid_ptr_no_overflow _ _ _ _ hm1 hc.1)
          (weak_valid_ptr_no_overflow _ _ _ _ hm1 hc.2)]
        exact h
      · exact absurd h (by simp)
    · simp only [hb, if_false] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have v1 := valid_ptr_inj _ _ _ _ hm1 hc.1
        have v2 := valid_ptr_inj _ _ _ _ hm2 hc.2
        by_cases hb' : b1' = b2'
        · subst hb'
          simp only [if_true]
          rw [if_pos (by simp [v1, v2])]
          rcases valid_different_ptrs_inj b1 ofs1 b2 ofs2 b1' d1 b1' d2 hb hc.1 hc.2 hm1 hm2 with
            hne | hne
          · exact absurd rfl hne
          · have hne' : Ptrofs.add ofs1 (Ptrofs.repr d1) ≠ Ptrofs.add ofs2 (Ptrofs.repr d2) :=
              fun he => hne (congrArg Ptrofs.unsigned he)
            cases c <;> simp [cmp_different_blocks] at h <;> subst h <;>
              simp [Ptrofs.cmpu, Wrd.cmpu, Wrd.eq, hne']
        · simp only [hb', if_false]
          rw [if_pos (by simp [v1, v2])]
          exact h
      · exact absurd h (by simp)
  all_goals exact absurd h (by simp)

theorem longofwords_inject :
    ∀ v1 v2 v1' v2',
    inject f v1 v1' → inject f v2 v2' → inject f (Val.longofwords v1 v2) (Val.longofwords v1' v2') := by
  intro v1 v2 v1' v2' h1 h2
  cases h1 <;> cases h2 <;> first | exact inject_long _ | exact val_inject_undef _

theorem loword_inject :
    ∀ v v', inject f v v' → inject f (Val.loword v) (Val.loword v') := by
  intro v v' h
  cases h <;> first | exact inject_int _ | exact val_inject_undef _

theorem hiword_inject :
    ∀ v v', inject f v v' → inject f (Val.hiword v) (Val.hiword v') := by
  intro v v' h
  cases h <;> first | exact inject_int _ | exact val_inject_undef _

theorem normalize_inject :
    ∀ v v' ty, inject f v v' → inject f (normalize v ty) (normalize v' ty) := by
  intro v v' ty h
  cases h with
  | inject_ptr b1 ofs1 b2 ofs2 delta hm ho =>
    cases ty <;> simp only [normalize, Archi.ptr64, if_true] <;>
      first | exact val_inject_undef _ | exact inject_ptr _ _ _ _ _ hm ho
  | val_inject_undef => exact val_inject_undef _
  | _ => cases ty <;>
      first | exact inject_int _ | exact inject_long _ | exact inject_float _ | exact inject_single _ | exact val_inject_undef _

theorem select_inject :
    ∀ ob ob' v1 v1' v2 v2' ty,
    ob = none ∨ ob = ob' →
    inject f v1 v1' → inject f v2 v2' →
    inject f (select ob v1 v2 ty) (select ob' v1' v2' ty) := by
  intro ob ob' v1 v1' v2 v2' ty h h1 h2
  rcases h with h | h
  · subst ob; exact val_inject_undef _
  · subst ob'
    cases ob with
    | none => exact val_inject_undef _
    | some b =>
      apply normalize_inject
      cases b
      · exact h2
      · exact h1

theorem has_argtype_inject : ∀ v r v',
    has_argtype v r → inject f v v' → has_argtype v' r := by
  intro v r v' h1 h2
  cases h2 <;> cases r <;> simp only [has_argtype] at h1 ⊢ <;> trivial

theorem has_argtype_list_inject : ∀ vl rl vl',
    has_argtype_list vl rl → inject_list f vl vl' → has_argtype_list vl' rl := by
  intro vl rl vl' h1 h2
  induction h2 generalizing rl with
  | inject_list_nil => exact h1
  | inject_list_cons hv _ ih =>
    cases h1 with
    | list_forall2_cons _ _ _ _ ha hl =>
      exact list_forall2_cons _ _ _ _ (has_argtype_inject f _ _ _ ha hv) (ih _ hl)

end VAL_INJ_OPS

end Val

-- Rocq: Notation meminj := Val.meminj.
export Val (meminj)

/-- Monotone evolution of a memory injection. -/
def inject_incr (f1 f2 : meminj) : Prop :=
  ∀ b b' delta, f1 b = some (b', delta) → f2 b = some (b', delta)

theorem inject_incr_refl :
    ∀ f, inject_incr f f := by
  intro f b b' delta h; exact h

theorem inject_incr_trans :
    ∀ f1 f2 f3,
    inject_incr f1 f2 → inject_incr f2 f3 → inject_incr f1 f3 := by
  intro f1 f2 f3 h12 h23 b b' delta h
  exact h23 _ _ _ (h12 _ _ _ h)

theorem val_inject_incr :
    ∀ f1 f2 v v',
    inject_incr f1 f2 →
    Val.inject f1 v v' →
    Val.inject f2 v v' := by
  intro f1 f2 v v' hi h
  cases h with
  | inject_ptr b1 ofs1 b2 ofs2 delta hm ho => exact Val.inject_ptr _ _ _ _ _ (hi _ _ _ hm) ho
  | inject_int => exact Val.inject_int _
  | inject_long => exact Val.inject_long _
  | inject_float => exact Val.inject_float _
  | inject_single => exact Val.inject_single _
  | val_inject_undef => exact Val.val_inject_undef _

theorem val_inject_list_incr :
    ∀ f1 f2 vl vl',
    inject_incr f1 f2 → Val.inject_list f1 vl vl' →
    Val.inject_list f2 vl vl' := by
  intro f1 f2 vl vl' hi h
  induction h with
  | inject_list_nil => exact Val.inject_list_nil
  | inject_list_cons hv _ ih => exact Val.inject_list_cons (val_inject_incr _ _ _ _ hi hv) ih

-- Rocq: Global Hint Resolve inject_incr_refl val_inject_incr val_inject_list_incr : core.

theorem val_inject_lessdef :
    ∀ v1 v2, Val.lessdef v1 v2 ↔ Val.inject (fun b => some (b, 0)) v1 v2 := by
  intro v1 v2
  constructor
  · intro h
    cases h with
    | lessdef_undef => exact Val.val_inject_undef _
    | lessdef_refl =>
      cases v1 with
      | Vundef => exact Val.val_inject_undef _
      | Vint => exact Val.inject_int _
      | Vlong => exact Val.inject_long _
      | Vfloat => exact Val.inject_float _
      | Vsingle => exact Val.inject_single _
      | Vptr b ofs =>
        exact Val.inject_ptr _ _ _ _ _ rfl (by simp [Ptrofs.add, Ptrofs.repr, Wrd.repr, Wrd.add])
  · intro h
    cases h with
    | inject_ptr b1 ofs1 b2 ofs2 delta hm ho =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      subst ho
      rw [show Ptrofs.add ofs1 (Ptrofs.repr 0) = ofs1 by
        simp [Ptrofs.add, Ptrofs.repr, Wrd.repr, Wrd.add]]
      exact Val.lessdef_refl _
    | val_inject_undef => exact Val.lessdef_undef _
    | _ => exact Val.lessdef_refl _

theorem val_inject_list_lessdef :
    ∀ vl1 vl2, Val.lessdef_list vl1 vl2 ↔ Val.inject_list (fun b => some (b, 0)) vl1 vl2 := by
  intro vl1 vl2
  constructor
  · intro h
    induction h with
    | lessdef_list_nil => exact Val.inject_list_nil
    | lessdef_list_cons hv _ ih => exact Val.inject_list_cons ((val_inject_lessdef _ _).mp hv) ih
  · intro h
    induction h with
    | inject_list_nil => exact Val.lessdef_list_nil
    | inject_list_cons hv _ ih => exact Val.lessdef_list_cons ((val_inject_lessdef _ _).mpr hv) ih

/-- The identity injection gives rise to the "less defined than" relation. -/
def inject_id : meminj := fun b => some (b, 0)

theorem val_inject_id :
    ∀ v1 v2,
    Val.inject inject_id v1 v2 ↔ Val.lessdef v1 v2 := by
  intro v1 v2
  exact (val_inject_lessdef v1 v2).symm

/-- Composing two memory injections -/
def compose_meminj (f f' : meminj) : meminj :=
  fun b =>
    match f b with
    | none => none
    | some (b', delta) =>
        match f' b' with
        | none => none
        | some (b'', delta') => some (b'', delta + delta')

theorem val_inject_compose :
    ∀ f f' v1 v2 v3,
    Val.inject f v1 v2 → Val.inject f' v2 v3 →
    Val.inject (compose_meminj f f') v1 v3 := by
  intro f f' v1 v2 v3 h1 h2
  cases h1 with
  | val_inject_undef => exact Val.val_inject_undef _
  | inject_ptr b1 ofs1 b2 ofs2 delta hm ho =>
    cases h2 with
    | inject_ptr _ _ b3 ofs3 delta' hm' ho' =>
      refine Val.inject_ptr _ _ _ _ (delta + delta') ?_ ?_
      · simp [compose_meminj, hm, hm']
      · subst ho ho'
        simp only [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr, BitVec.ofInt_add, BitVec.add_assoc]
  | _ => cases h2 <;>
      first | exact Val.inject_int _ | exact Val.inject_long _ | exact Val.inject_float _ | exact Val.inject_single _

end CompCert.Values

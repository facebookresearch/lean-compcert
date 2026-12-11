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
import CompCert.lib.Coqlib
import CompCert.lib.Maps
import CompCert.lib.Integers
import CompCert.common.Errors
import CompCert.common.AST
import CompCert.cfrontend.Ctypes
import CompCert.cfrontend.Cop
import CompCert.cfrontend.Csyntax
import CompCert.cfrontend.Csem
import CompCert.lean.support.ExtSpecProps

-- Lean port of CompCert 3.17 cfrontend/Ctyping.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Ctyping

/-! Typing rules and type-checking for the Compcert C language -/

-- Rocq: From Coq Require Import String.
-- Rocq: Require Import Coqlib Maps Integers Floats Errors.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Values Memory Globalenvs Builtins Events.
-- Rocq: Require Import Ctypes Cop Csyntax Csem.
-- (Lean: AST is not opened: its constructors `Tint`, ... clash with Ctypes'.)
open CompCert.Coqlib CompCert.Maps CompCert.Integers CompCert.Floats CompCert.Errors
  CompCert.Linking CompCert.Values CompCert.Globalenvs CompCert.Builtins CompCert.Events
  CompCert.Ctypes CompCert.Cop CompCert.Csyntax CompCert.Csem

-- Rocq: Local Open Scope error_monad_scope.

def strict := false

-- Rocq: Opaque strict.

def size_t : type :=
  if Archi.ptr64 then Tlong Unsigned noattr else Tint .I32 Unsigned noattr

def ptrdiff_t : type :=
  if Archi.ptr64 then Tlong Signed noattr else Tint .I32 Signed noattr

/-! # Operations over types -/

/-! The type of a member of a composite (struct or union).
  The "volatile" attribute carried by the composite propagates
  to the type of the member, but not the "alignas" attribute. -/

def attr_add_volatile (vol : Bool) (a : attr) :=
  { attr_volatile := a.attr_volatile || vol,
    attr_alignas  := a.attr_alignas : attr }

def type_of_member (a : attr) (f : AST.ident) (m : members) : Errors.res type := do
  let ty ← field_type f m
  .OK (change_attributes (attr_add_volatile a.attr_volatile) ty)

/-! Type-checking of arithmetic and logical operators -/

def type_unop (op : unary_operation) (ty : type) : Errors.res type :=
  match op with
  | Onotbool =>
      match classify_bool ty with
      | bool_default => .Error [.MSG "operator !"]
      | _ => .OK (Tint .I32 Signed noattr)
  | Onotint =>
      match classify_notint ty with
      | notint_case_i sg => .OK (Tint .I32 sg noattr)
      | notint_case_l sg => .OK (Tlong sg noattr)
      | notint_default   => .Error [.MSG "operator ~"]
  | Oneg =>
      match classify_neg ty with
      | neg_case_i sg => .OK (Tint .I32 sg noattr)
      | neg_case_f => .OK (Tfloat F64 noattr)
      | neg_case_s => .OK (Tfloat F32 noattr)
      | neg_case_l sg => .OK (Tlong sg noattr)
      | neg_default   => .Error [.MSG "operator prefix -"]
  | Oabsfloat =>
      match classify_neg ty with
      | neg_default   => .Error [.MSG "operator __builtin_fabs"]
      | _             => .OK (Tfloat F64 noattr)

def binarith_type (ty1 ty2 : type) (m : String) : Errors.res type :=
  match classify_binarith ty1 ty2 with
  | bin_case_i sg => .OK (Tint .I32 sg noattr)
  | bin_case_l sg => .OK (Tlong sg noattr)
  | bin_case_f => .OK (Tfloat F64 noattr)
  | bin_case_s => .OK (Tfloat F32 noattr)
  | bin_default   => .Error [.MSG m]

def binarith_int_type (ty1 ty2 : type) (m : String) : Errors.res type :=
  match classify_binarith ty1 ty2 with
  | bin_case_i sg => .OK (Tint .I32 sg noattr)
  | bin_case_l sg => .OK (Tlong sg noattr)
  | _ => .Error [.MSG m]

def shift_op_type (ty1 ty2 : type) (m : String) : Errors.res type :=
  match classify_shift ty1 ty2 with
  | shift_case_ii sg | shift_case_il sg => .OK (Tint .I32 sg noattr)
  | shift_case_li sg | shift_case_ll sg => .OK (Tlong sg noattr)
  | shift_default => .Error [.MSG m]

def comparison_type (ty1 ty2 : type) (m : String) : Errors.res type :=
  match classify_cmp ty1 ty2 with
  | cmp_default =>
      match classify_binarith ty1 ty2 with
      | bin_default => .Error [.MSG m]
      | _ => .OK (Tint .I32 Signed noattr)
  | _ => .OK (Tint .I32 Signed noattr)

def type_binop (op : binary_operation) (ty1 ty2 : type) : Errors.res type :=
  match op with
  | Oadd =>
      match classify_add ty1 ty2 with
      | add_case_pi ty _ | add_case_ip _ ty
      | add_case_pl ty   | add_case_lp ty => .OK (Tpointer ty noattr)
      | add_default => binarith_type ty1 ty2 "operator +"
  | Osub =>
      match classify_sub ty1 ty2 with
      | sub_case_pi ty _ | sub_case_pl ty => .OK (Tpointer ty noattr)
      | sub_case_pp _ => .OK ptrdiff_t
      | sub_default => binarith_type ty1 ty2 "operator infix -"
  | Omul => binarith_type ty1 ty2 "operator infix *"
  | Odiv => binarith_type ty1 ty2 "operator /"
  | Omod => binarith_int_type ty1 ty2 "operator %"
  | Oand => binarith_int_type ty1 ty2 "operator &"
  | Oor => binarith_int_type ty1 ty2 "operator |"
  | Oxor => binarith_int_type ty1 ty2 "operator ^"
  | Oshl => shift_op_type ty1 ty2 "operator <<"
  | Oshr => shift_op_type ty1 ty2 "operator >>"
  | Oeq => comparison_type ty1 ty2 "operator =="
  | .One => comparison_type ty1 ty2 "operator !="
  | Olt => comparison_type ty1 ty2 "operator <"
  | Ogt => comparison_type ty1 ty2 "operator >"
  | Ole => comparison_type ty1 ty2 "operator <="
  | Oge => comparison_type ty1 ty2 "operator >="

def type_deref (ty : type) : Errors.res type :=
  match ty with
  | Tpointer tyelt _ => .OK tyelt
  | Tarray tyelt _ _ => .OK tyelt
  | Tfunction _ _ _ => .OK ty
  | _ => .Error [.MSG "operator prefix *"]

/-! Inferring the type of a conditional expression: the merge of the types
  of the two arms. -/

def attr_combine (a1 a2 : attr) : attr :=
  { attr_volatile := a1.attr_volatile || a2.attr_volatile,
    attr_alignas :=
      match a1.attr_alignas, a2.attr_alignas with
      | none, al2 => al2
      | al1, none => al1
      | some n1, some n2 => some (max n1 n2) }

abbrev intsize_eq : ∀ (x y : intsize), Decidable (x = y) := fun x y => decEq x y

abbrev signedness_eq : ∀ (x y : signedness), Decidable (x = y) := fun x y => decEq x y

abbrev floatsize_eq : ∀ (x y : floatsize), Decidable (x = y) := fun x y => decEq x y

def callconv_combine (cc1 cc2 : AST.calling_convention) : Errors.res AST.calling_convention :=
  if cc1.cc_vararg = cc2.cc_vararg then
    .OK { cc_vararg := cc1.cc_vararg,
          cc_unproto := cc1.cc_unproto && cc2.cc_unproto,
          cc_structret := cc1.cc_structret }
  else
    .Error [.MSG "incompatible calling conventions"]

def type_combine (ty1 ty2 : type) : Errors.res type :=
  match ty1, ty2 with
  | Tvoid, Tvoid => .OK Tvoid
  | Tint sz1 sg1 a1, Tint sz2 sg2 a2 =>
      if sz1 = sz2 ∧ sg1 = sg2
      then .OK (Tint sz1 sg1 (attr_combine a1 a2))
      else .Error [.MSG "incompatible int types"]
  | Tlong sg1 a1, Tlong sg2 a2 =>
      if sg1 = sg2
      then .OK (Tlong sg1 (attr_combine a1 a2))
      else .Error [.MSG "incompatible long types"]
  | Tfloat sz1 a1, Tfloat sz2 a2 =>
      if sz1 = sz2
      then .OK (Tfloat sz1 (attr_combine a1 a2))
      else .Error [.MSG "incompatible float types"]
  | Tpointer t1 a1, Tpointer t2 a2 => do
      let t ← type_combine t1 t2; .OK (Tpointer t (attr_combine a1 a2))
  | Tarray t1 sz1 a1, Tarray t2 sz2 a2 => do
      let t ← type_combine t1 t2
      if sz1 = sz2
      then .OK (Tarray t sz1 (attr_combine a1 a2))
      else .Error [.MSG "incompatible array types"]
  | Tfunction args1 res1 cc1, Tfunction args2 res2 cc2 =>
      let rec typelist_combine (tl1 tl2 : List type) : Errors.res (List type) :=
        match tl1, tl2 with
        | [], [] => .OK []
        | t1 :: tl1, t2 :: tl2 => do
            let t ← type_combine t1 t2
            let tl ← typelist_combine tl1 tl2
            .OK (t :: tl)
        | _, _ =>
            .Error [.MSG "incompatible function types"]
      do
      let res ← type_combine res1 res2
      let args ←
        (if cc1.cc_unproto then .OK args2 else
         if cc2.cc_unproto then .OK args1 else
         typelist_combine args1 args2)
      let cc ← callconv_combine cc1 cc2
      .OK (Tfunction args res cc)
  | Tstruct id1 a1, Tstruct id2 a2 =>
      if id1 = id2
      then .OK (Tstruct id1 (attr_combine a1 a2))
      else .Error [.MSG "incompatible struct types"]
  | Tunion id1 a1, Tunion id2 a2 =>
      if id1 = id2
      then .OK (Tunion id1 (attr_combine a1 a2))
      else .Error [.MSG "incompatible union types"]
  | _, _ =>
      .Error [.MSG "incompatible types"]

def is_void (ty : type) : Bool :=
  match ty with | Tvoid => true | _ => false

def type_conditional (ty1 ty2 : type) : Errors.res type :=
  match typeconv ty1, typeconv ty2 with
  | Tint _ _ _, Tint _ _ _ | Tint _ _ _, Tlong _ _ | Tint _ _ _, Tfloat _ _
  | Tlong _ _, Tint _ _ _ | Tlong _ _, Tlong _ _ | Tlong _ _, Tfloat _ _
  | Tfloat _ _, Tint _ _ _ | Tfloat _ _, Tlong _ _ | Tfloat _ _, Tfloat _ _ =>
      binarith_type ty1 ty2 "conditional expression"
  | Tpointer t1 _, Tpointer t2 _ =>
      let t :=
        if is_void t1 || is_void t2 then Tvoid else
          match type_combine t1 t2 with
          | .OK t => t
          | .Error _ => Tvoid   /- tolerance -/
      .OK (Tpointer t noattr)
  | Tpointer t1 _, Tint _ _ _ =>
      .OK (Tpointer t1 noattr)
  | Tint _ _ _, Tpointer t2 _ =>
      .OK (Tpointer t2 noattr)
  | t1, t2 =>
      type_combine t1 t2

/-! # Specification of the type system -/

/-- Type environments map identifiers to their types. -/
abbrev typenv := PTree.t type

def wt_cast (from_ to : type) : Prop :=
  classify_cast from_ to ≠ cast_case_default

def wt_bool (ty : type) : Prop :=
  classify_bool ty ≠ bool_default

def wt_int (n : I32) (sz : intsize) (sg : signedness) : Prop :=
  match sz, sg with
  | IBool, _ => n = Int.zero ∨ n = Int.one
  | I8, Unsigned => Int.zero_ext 8 n = n
  | I8, Signed => Int.sign_ext 8 n = n
  | I16, Unsigned => Int.zero_ext 16 n = n
  | I16, Signed => Int.sign_ext 16 n = n
  | .I32, _ => True

inductive wt_val : Values.val → type → Prop where
  | wt_val_int {n sz sg a} :
      wt_int n sz sg →
      wt_val (.Vint n) (Tint sz sg a)
  | wt_val_ptr_int {b ofs sg a} :
      Archi.ptr64 = false →
      wt_val (.Vptr b ofs) (Tint .I32 sg a)
  | wt_val_long {n sg a} :
      wt_val (.Vlong n) (Tlong sg a)
  | wt_val_ptr_long {b ofs sg a} :
      Archi.ptr64 = true →
      wt_val (.Vptr b ofs) (Tlong sg a)
  | wt_val_float {f a} :
      wt_val (.Vfloat f) (Tfloat F64 a)
  | wt_val_single {f a} :
      wt_val (.Vsingle f) (Tfloat F32 a)
  | wt_val_pointer {b ofs ty a} :
      wt_val (.Vptr b ofs) (Tpointer ty a)
  | wt_val_int_pointer {n ty a} :
      Archi.ptr64 = false →
      wt_val (.Vint n) (Tpointer ty a)
  | wt_val_long_pointer {n ty a} :
      Archi.ptr64 = true →
      wt_val (.Vlong n) (Tpointer ty a)
  | wt_val_array {b ofs ty sz a} :
      wt_val (.Vptr b ofs) (Tarray ty sz a)
  | wt_val_function {b ofs tyargs tyres cc} :
      wt_val (.Vptr b ofs) (Tfunction tyargs tyres cc)
  | wt_val_struct {b ofs id a} :
      wt_val (.Vptr b ofs) (Tstruct id a)
  | wt_val_union {b ofs id a} :
      wt_val (.Vptr b ofs) (Tunion id a)
  | wt_val_undef {ty} :
      wt_val .Vundef ty
  | wt_val_void {v} :
      wt_val v Tvoid

export wt_val (wt_val_int wt_val_ptr_int wt_val_long wt_val_ptr_long wt_val_float wt_val_single
  wt_val_pointer wt_val_int_pointer wt_val_long_pointer wt_val_array wt_val_function
  wt_val_struct wt_val_union wt_val_undef wt_val_void)

inductive wt_arguments : exprlist → List type → Prop where
  | wt_arg_nil :
      wt_arguments .Enil []
  | wt_arg_cons {a al ty tyl} :
      wt_cast (typeof a) ty →
      wt_arguments al tyl →
      wt_arguments (.Econs a al) (ty :: tyl)
  | wt_arg_extra {a al} :  -- tolerance for varargs
      strict = false →
      wt_arguments (.Econs a al) []

export wt_arguments (wt_arg_nil wt_arg_cons wt_arg_extra)

def subtype (t1 t2 : type) : Prop :=
  ∀ v, wt_val v t1 → wt_val v t2

section WT_EXPR_STMT

variable (ce : composite_env)
variable  (e : typenv)

mutual

inductive wt_rvalue : expr → Prop where
  | wt_Eval {v ty} :
      wt_val v ty →
      wt_rvalue (Eval v ty)
  | wt_Evalof {l} :
      wt_lvalue l →
      wt_rvalue (Evalof l (typeof l))
  | wt_Eaddrof {l} :
      wt_lvalue l →
      wt_rvalue (Eaddrof l (Tpointer (typeof l) noattr))
  | wt_Eunop {op r ty} :
      wt_rvalue r →
      type_unop op (typeof r) = .OK ty →
      wt_rvalue (Eunop op r ty)
  | wt_Ebinop {op r1 r2 ty} :
      wt_rvalue r1 → wt_rvalue r2 →
      type_binop op (typeof r1) (typeof r2) = .OK ty →
      wt_rvalue (Ebinop op r1 r2 ty)
  | wt_Ecast {r ty} :
      wt_rvalue r → wt_cast (typeof r) ty →
      wt_rvalue (Ecast r ty)
  | wt_Eseqand {r1 r2} :
      wt_rvalue r1 → wt_rvalue r2 →
      wt_bool (typeof r1) → wt_bool (typeof r2) →
      wt_rvalue (Eseqand r1 r2 (Tint .I32 Signed noattr))
  | wt_Eseqor {r1 r2} :
      wt_rvalue r1 → wt_rvalue r2 →
      wt_bool (typeof r1) → wt_bool (typeof r2) →
      wt_rvalue (Eseqor r1 r2 (Tint .I32 Signed noattr))
  | wt_Econdition {r1 r2 r3 ty} :
      wt_rvalue r1 → wt_rvalue r2 → wt_rvalue r3 →
      wt_bool (typeof r1) →
      wt_cast (typeof r2) ty → wt_cast (typeof r3) ty →
      wt_rvalue (Econdition r1 r2 r3 ty)
  | wt_Esizeof {ty} :
      wt_rvalue (Esizeof ty size_t)
  | wt_Ealignof {ty} :
      wt_rvalue (Ealignof ty size_t)
  | wt_Eassign {l r} :
      wt_lvalue l → wt_rvalue r → wt_cast (typeof r) (typeof l) →
      wt_rvalue (Eassign l r (typeof l))
  | wt_Eassignop {op l r ty} :
      wt_lvalue l → wt_rvalue r →
      type_binop op (typeof l) (typeof r) = .OK ty →
      wt_cast ty (typeof l) →
      wt_rvalue (Eassignop op l r ty (typeof l))
  | wt_Epostincr {id l ty} :
      wt_lvalue l →
      type_binop (match id with | Incr => Oadd | Decr => Osub)
                 (typeof l) (Tint .I32 Signed noattr) = .OK ty →
      wt_cast (incrdecr_type (typeof l)) (typeof l) →
      wt_rvalue (Epostincr id l (typeof l))
  | wt_Ecomma {r1 r2} :
      wt_rvalue r1 → wt_rvalue r2 →
      wt_rvalue (Ecomma r1 r2 (typeof r2))
  | wt_Ecall {r1 rargs tyargs tyres cconv} :
      wt_rvalue r1 → wt_exprlist rargs →
      classify_fun (typeof r1) = fun_case_f tyargs tyres cconv →
      wt_arguments rargs tyargs →
      wt_rvalue (Ecall r1 rargs tyres)
  | wt_Ebuiltin {ef tyargs rargs ty} :
      wt_exprlist rargs →
      wt_arguments rargs tyargs →
      /- This typing rule is specialized to the builtin invocations generated
         by C2C, which are either __builtin_sel or builtins returning void. -/
         (ty = Tvoid ∧ ((AST.ef_sig ef)).sig_res = .Xvoid)
      ∨ (tyargs = [type_bool, ty, ty]
          ∧ let t := typ_of_type ty
             let x := AST.inj_type t
             let sg := AST.signature.mk' [.Xint, x, x] x
             ef = .EF_builtin "__builtin_sel" sg) →
      wt_rvalue (Ebuiltin ef tyargs rargs ty)
  | wt_Eparen {r tycast ty} :
      wt_rvalue r →
      wt_cast (typeof r) tycast → subtype tycast ty →
      wt_rvalue (Eparen r tycast ty)

inductive wt_lvalue : expr → Prop where
  | wt_Eloc {b ofs bf ty} :
      wt_lvalue (Eloc b ofs bf ty)
  | wt_Evar {x ty} :
      (e ! x) = some ty →
      wt_lvalue (Evar x ty)
  | wt_Ederef {r ty} :
      wt_rvalue r →
      type_deref (typeof r) = .OK ty →
      wt_lvalue (Ederef r ty)
  | wt_Efield {r f id a co ty} :
      wt_rvalue r →
      typeof r = Tstruct id a ∨ typeof r = Tunion id a →
      (ce ! id) = some co →
      type_of_member a f co.co_members = .OK ty →
      wt_lvalue (Efield r f ty)

inductive wt_exprlist : exprlist → Prop where
  | wt_Enil :
      wt_exprlist .Enil
  | wt_Econs {r1 rl} :
      wt_rvalue r1 → wt_exprlist rl → wt_exprlist (.Econs r1 rl)

end

export wt_rvalue (wt_Eval wt_Evalof wt_Eaddrof wt_Eunop wt_Ebinop wt_Ecast wt_Eseqand wt_Eseqor
  wt_Econdition wt_Esizeof wt_Ealignof wt_Eassign wt_Eassignop wt_Epostincr wt_Ecomma wt_Ecall
  wt_Ebuiltin wt_Eparen)
export wt_lvalue (wt_Eloc wt_Evar wt_Ederef wt_Efield)
export wt_exprlist (wt_Enil wt_Econs)

def wt_expr_kind (k : kind) (a : expr) :=
  match k with
  | RV => wt_rvalue ce e a
  | LV => wt_lvalue ce e a

def expr_kind (a : expr) : kind :=
  match a with
  | Eloc _ _ _ _ => LV
  | Evar _ _ => LV
  | Ederef _ _ => LV
  | Efield _ _ _ => LV
  | _ => RV

def wt_expr (a : expr) :=
  match expr_kind a with
  | RV => wt_rvalue ce e a
  | LV => wt_lvalue ce e a

variable (rt : type)

mutual

inductive wt_stmt : statement → Prop where
  | wt_Sskip :
      wt_stmt .Sskip
  | wt_Sdo {r} :
      wt_rvalue ce e r → wt_stmt (.Sdo r)
  | wt_Ssequence {s1 s2} :
      wt_stmt s1 → wt_stmt s2 → wt_stmt (.Ssequence s1 s2)
  | wt_Sifthenelse {r s1 s2} :
      wt_rvalue ce e r → wt_stmt s1 → wt_stmt s2 → wt_bool (typeof r) →
      wt_stmt (.Sifthenelse r s1 s2)
  | wt_Swhile {r s} :
      wt_rvalue ce e r → wt_stmt s → wt_bool (typeof r) →
      wt_stmt (.Swhile r s)
  | wt_Sdowhile {r s} :
      wt_rvalue ce e r → wt_stmt s → wt_bool (typeof r) →
      wt_stmt (.Sdowhile r s)
  | wt_Sfor {s1 r s2 s3} :
      wt_rvalue ce e r → wt_stmt s1 → wt_stmt s2 → wt_stmt s3 →
      wt_bool (typeof r) →
      wt_stmt (.Sfor s1 r s2 s3)
  | wt_Sbreak :
      wt_stmt .Sbreak
  | wt_Scontinue :
      wt_stmt .Scontinue
  | wt_Sreturn_none :
      wt_stmt (.Sreturn none)
  | wt_Sreturn_some {r} :
      wt_rvalue ce e r →
      wt_cast (typeof r) rt →
      wt_stmt (.Sreturn (some r))
  | wt_Sswitch {r ls sg sz a} :
      wt_rvalue ce e r →
      typeof r = Tint sz sg a ∨ typeof r = Tlong sg a →
      wt_lblstmts ls →
      wt_stmt (.Sswitch r ls)
  | wt_Slabel {lbl s} :
      wt_stmt s → wt_stmt (.Slabel lbl s)
  | wt_Sgoto {lbl} :
      wt_stmt (.Sgoto lbl)

inductive wt_lblstmts : labeled_statements → Prop where
  | wt_LSnil :
      wt_lblstmts .LSnil
  | wt_LScons {case s ls} :
      wt_stmt s → wt_lblstmts ls →
      wt_lblstmts (.LScons case s ls)

end

export wt_stmt (wt_Sskip wt_Sdo wt_Ssequence wt_Sifthenelse wt_Swhile wt_Sdowhile wt_Sfor
  wt_Sbreak wt_Scontinue wt_Sreturn_none wt_Sreturn_some wt_Sswitch wt_Slabel wt_Sgoto)
export wt_lblstmts (wt_LSnil wt_LScons)

end WT_EXPR_STMT

def bind_vars (e : typenv) (l : List (AST.ident × type)) : typenv :=
  match l with
  | [] => e
  | (id, ty) :: l => bind_vars (PTree.set id ty e) l

inductive wt_function (ce : composite_env) (e : typenv) : function → Prop where
  | wt_function_intro {f} :
      wt_stmt ce (bind_vars (bind_vars e f.fn_params) f.fn_vars) f.fn_return f.fn_body →
      wt_function ce e f

export wt_function (wt_function_intro)

def bind_globdef (e : typenv) (l : List (AST.ident × AST.globdef fundef type)) : typenv :=
  match l with
  | [] => e
  | (id, .Gfun fd) :: l => bind_globdef (PTree.set id (type_of_fundef fd) e) l
  | (id, .Gvar v) :: l => bind_globdef (PTree.set id v.gvar_info e) l

inductive wt_fundef (ce : composite_env) (e : typenv) : fundef → Prop where
  | wt_fundef_internal {f} :
      wt_function ce e f →
      wt_fundef ce e (Internal f)
  | wt_fundef_external {ef targs tres cc} :
      ((AST.ef_sig ef)).sig_res = rettype_of_type tres →
      wt_fundef ce e (External ef targs tres cc)

export wt_fundef (wt_fundef_internal wt_fundef_external)

inductive wt_program : program → Prop where
  | wt_program_intro {p : program} :
      (let e := bind_globdef PTree.empty p.prog_defs
       ∀ id fd,
         (id, AST.globdef.Gfun fd) ∈ p.prog_defs →
         wt_fundef p.prog_comp_env e fd) →
      wt_program p

export wt_program (wt_program_intro)

-- Rocq: Global Hint Constructors wt_val wt_rvalue wt_lvalue wt_stmt wt_lblstmts: ty.
-- Rocq: Global Hint Extern 1 (wt_int _ _ _) => exact I: ty.
-- Rocq: Global Hint Extern 1 (wt_int _ _ _) => reflexivity: ty.

-- Rocq: Ltac DestructCases := ...
-- Rocq: Ltac DestructMatch := ...

/-! # Type checking -/

def check_cast (t1 t2 : type) : Errors.res Unit :=
  match classify_cast t1 t2 with
  | cast_case_default => .Error [.MSG "illegal cast"]
  | _ => .OK ()

def check_bool (t : type) : Errors.res Unit :=
  match classify_bool t with
  | bool_default => .Error [.MSG "not a boolean"]
  | _ => .OK ()

def check_literal (v : Values.val) (t : type) : Errors.res Unit :=
  match v, t  with
  | .Vint _, Tint .I32 _ _ => .OK ()
  | .Vint _, Tpointer _ _ => .OK ()
  | .Vlong _, Tlong _ _ => .OK ()
  | .Vsingle _, Tfloat F32 _ => .OK ()
  | .Vfloat _, Tfloat F64 _ => .OK ()
  | _, _ => .Error [.MSG "wrong literal"]

def check_arguments (el : exprlist) (tyl : List type) : Errors.res Unit :=
  match el, tyl with
  | .Enil, [] => .OK ()
  | .Enil, _ => .Error [.MSG "not enough arguments"]
  | _, [] => if strict then .Error [.MSG "too many arguments"] else .OK ()
  | .Econs e1 el, ty1 :: tyl => do let _x ← check_cast (typeof e1) ty1; check_arguments el tyl

def check_rval (e : expr) : Errors.res Unit :=
  match e with
  | Eloc _ _ _ _ | Evar _ _ | Ederef _ _ | Efield _ _ _ =>
      .Error [.MSG "not a r-value"]
  | _ =>
      .OK ()

def check_lval (e : expr) : Errors.res Unit :=
  match e with
  | Eloc _ _ _ _ | Evar _ _ | Ederef _ _ | Efield _ _ _ =>
      .OK ()
  | _ =>
      .Error [.MSG "not a l-value"]

def check_rvals (el : exprlist) : Errors.res Unit :=
  match el with
  | .Enil => .OK ()
  | .Econs e1 el => do let _x ← check_rval e1; check_rvals el

/-! Type-checking of expressions is presented as smart constructors
  that check type constraints and build the expression with the correct
  type annotation. -/

def evar (e : typenv) (x : AST.ident) : Errors.res expr :=
  match e ! x with
  | some ty => .OK (Evar x ty)
  | none => .Error [.MSG "unbound variable ", .CTX x]

def ederef (r : expr) : Errors.res expr := do
  let _x1 ← check_rval r
  let ty ← type_deref (typeof r)
  .OK (Ederef r ty)

def efield (ce : composite_env) (r : expr) (f : AST.ident) : Errors.res expr := do
  let _x1 ← check_rval r
  match typeof r with
  | Tstruct id a | Tunion id a =>
      match ce ! id with
      | none => .Error [.MSG "unbound composite ", .CTX id]
      | some co => do
          let ty ← type_of_member a f co.co_members
          .OK (Efield r f ty)
  | _ =>
      .Error [.MSG "argument of .", .CTX f, .MSG " is not a struct or union"]

def econst_int (n : I32) (sg : signedness) : expr :=
  (Eval (.Vint n) (Tint .I32 sg noattr))

def econst_ptr_int (n : I32) (ty : type) : expr :=
  (Eval (if Archi.ptr64 then .Vlong (Int64.repr (Int.unsigned n)) else .Vint n) (Tpointer ty noattr))

def econst_long (n : I64) (sg : signedness) : expr :=
  (Eval (.Vlong n) (Tlong sg noattr))

def econst_ptr_long (n : I64) (ty : type) : expr :=
  (Eval (if Archi.ptr64 then .Vlong n else .Vint (Int64.loword n)) (Tpointer ty noattr))

def econst_float (n : CFloat) : expr :=
  (Eval (.Vfloat n) (Tfloat F64 noattr))

def econst_single (n : CFloat32) : expr :=
  (Eval (.Vsingle n) (Tfloat F32 noattr))

def evalof (l : expr) : Errors.res expr :=
  do let _x ← check_lval l; .OK (Evalof l (typeof l))

def eaddrof (l : expr) : Errors.res expr :=
  do let _x ← check_lval l; .OK (Eaddrof l (Tpointer (typeof l) noattr))

def eunop (op : unary_operation) (r : expr) : Errors.res expr := do
  let _x ← check_rval r
  let ty ← type_unop op (typeof r)
  .OK (Eunop op r ty)

def ebinop (op : binary_operation) (r1 r2 : expr) : Errors.res expr := do
  let _x1 ← check_rval r1; let _x2 ← check_rval r2
  let ty ← type_binop op (typeof r1) (typeof r2)
  .OK (Ebinop op r1 r2 ty)

def ecast (ty : type) (r : expr) : Errors.res expr := do
  let _x1 ← check_rval r
  let _x2 ← check_cast (typeof r) ty
  .OK (Ecast r ty)

def eseqand (r1 r2 : expr) : Errors.res expr := do
  let _x1 ← check_rval r1; let _x2 ← check_rval r2
  let _y1 ← check_bool (typeof r1); let _y2 ← check_bool (typeof r2)
  .OK (Eseqand r1 r2 type_int32s)

def eseqor (r1 r2 : expr) : Errors.res expr := do
  let _x1 ← check_rval r1; let _x2 ← check_rval r2
  let _y1 ← check_bool (typeof r1); let _y2 ← check_bool (typeof r2)
  .OK (Eseqor r1 r2 type_int32s)

def econdition (r1 r2 r3 : expr) : Errors.res expr := do
  let _x1 ← check_rval r1; let _x2 ← check_rval r2; let _x3 ← check_rval r3
  let _y1 ← check_bool (typeof r1)
  let ty ← type_conditional (typeof r2) (typeof r3)
  .OK (Econdition r1 r2 r3 ty)

def econdition' (r1 r2 r3 : expr) (ty : type) : Errors.res expr := do
  let _x1 ← check_rval r1; let _x2 ← check_rval r2; let _x3 ← check_rval r3
  let _y1 ← check_bool (typeof r1)
  let _y2 ← check_cast (typeof r2) ty
  let _y3 ← check_cast (typeof r3) ty
  .OK (Econdition r1 r2 r3 ty)

def esizeof (ty : type) : expr :=
  Esizeof ty size_t

def ealignof (ty : type) : expr :=
  Ealignof ty size_t

def eassign (l r : expr) : Errors.res expr := do
  let _x1 ← check_lval l; let _x2 ← check_rval r
  let _y1 ← check_cast (typeof r) (typeof l)
  .OK (Eassign l r (typeof l))

def eassignop (op : binary_operation) (l r : expr) : Errors.res expr := do
  let _x1 ← check_lval l; let _x2 ← check_rval r
  let ty ← type_binop op (typeof l) (typeof r)
  let _y1 ← check_cast ty (typeof l)
  .OK (Eassignop op l r ty (typeof l))

def epostincrdecr (id : incr_or_decr) (l : expr) : Errors.res expr := do
  let _x1 ← check_lval l
  let _ty ← type_binop (match id with | Incr => Oadd | Decr => Osub)
                      (typeof l) type_int32s
  let _y1 ← check_cast (incrdecr_type (typeof l)) (typeof l)
  .OK (Epostincr id l (typeof l))

def epostincr (l : expr) := epostincrdecr Incr l
def epostdecr (l : expr) := epostincrdecr Decr l

def epreincr (l : expr) := eassignop Oadd l (Eval (.Vint Int.one) type_int32s)
def epredecr (l : expr) := eassignop Osub l (Eval (.Vint Int.one) type_int32s)

def ecomma (r1 r2 : expr) : Errors.res expr := do
  let _x1 ← check_rval r1; let _x2 ← check_rval r2
  .OK (Ecomma r1 r2 (typeof r2))

def ecall (fn : expr) (args : exprlist) : Errors.res expr := do
  let _x1 ← check_rval fn; let _x2 ← check_rvals args
  match classify_fun (typeof fn) with
  | fun_case_f tyargs tyres _cconv => do
      let _y1 ← check_arguments args tyargs
      .OK (Ecall fn args tyres)
  | _ =>
      .Error [.MSG "call: not a function"]

def ebuiltin (ef : AST.external_function) (tyargs : List type) (args : exprlist) (tyres : type) :
    Errors.res expr := do
  let _x1 ← check_rvals args
  let _x2 ← check_arguments args tyargs
  if tyres = Tvoid
  ∧ ((AST.ef_sig ef)).sig_res = .Xvoid
  then .OK (Ebuiltin ef tyargs args tyres)
  else .Error [.MSG "builtin: wrong type decoration"]

def eselection (r1 r2 r3 : expr) : Errors.res expr := do
  let _x1 ← check_rval r1; let _x2 ← check_rval r2; let _x3 ← check_rval r3
  let _y1 ← check_bool (typeof r1)
  let ty ← type_conditional (typeof r2) (typeof r3)
  .OK (Eselection r1 r2 r3 ty)

def sdo (a : expr) : Errors.res statement :=
  do let _x ← check_rval a; .OK (.Sdo a)

def sifthenelse (a : expr) (s1 s2 : statement) : Errors.res statement :=
  do let _x ← check_rval a; let _y ← check_bool (typeof a); .OK (.Sifthenelse a s1 s2)

def swhile (a : expr) (s : statement) : Errors.res statement :=
  do let _x ← check_rval a; let _y ← check_bool (typeof a); .OK (.Swhile a s)

def sdowhile (a : expr) (s : statement) : Errors.res statement :=
  do let _x ← check_rval a; let _y ← check_bool (typeof a); .OK (.Sdowhile a s)

def sfor (s1 : statement) (a : expr) (s2 s3 : statement) : Errors.res statement :=
  do let _x ← check_rval a; let _y ← check_bool (typeof a); .OK (.Sfor s1 a s2 s3)

def sreturn (rt : type) (a : expr) : Errors.res statement := do
  let _x ← check_rval a; let _y ← check_cast (typeof a) rt
  .OK (.Sreturn (some a))

def sswitch (a : expr) (sl : labeled_statements) : Errors.res statement := do
  let _x ← check_rval a
  match typeof a with
  | Tint _ _ _ | Tlong _ _ => .OK (.Sswitch a sl)
  | _ => .Error [.MSG "wrong type for argument of switch"]

/-! Using the smart constructors, we define a type checker that rebuilds
    a correctly-type-annotated program. -/

mutual

def retype_expr (ce : composite_env) (e : typenv) (a : expr) : Errors.res expr :=
  match a with
  | Eval (.Vint n) (Tint _ sg _) =>
      .OK (econst_int n sg)
  | Eval (.Vint n) (Tpointer ty _) =>
      .OK (econst_ptr_int n ty)
  | Eval (.Vlong n) (Tlong sg _) =>
      .OK (econst_long n sg)
  | Eval (.Vfloat n) _ =>
      .OK (econst_float n)
  | Eval (.Vsingle n) _ =>
      .OK (econst_single n)
  | Eval _ _ =>
      .Error [.MSG "bad literal"]
  | Evar x _ =>
      evar e x
  | Efield r f _ =>
      do let r' ← retype_expr ce e r; efield ce r' f
  | Evalof l _ =>
      do let l' ← retype_expr ce e l; evalof l'
  | Ederef r _ =>
      do let r' ← retype_expr ce e r; ederef r'
  | Eaddrof l _ =>
      do let l' ← retype_expr ce e l; eaddrof l'
  | Eunop op r _ =>
      do let r' ← retype_expr ce e r; eunop op r'
  | Ebinop op r1 r2 _ =>
      do let r1' ← retype_expr ce e r1; let r2' ← retype_expr ce e r2; ebinop op r1' r2'
  | Ecast r ty =>
      do let r' ← retype_expr ce e r; ecast ty r'
  | Eseqand r1 r2 _ =>
      do let r1' ← retype_expr ce e r1; let r2' ← retype_expr ce e r2; eseqand r1' r2'
  | Eseqor r1 r2 _ =>
      do let r1' ← retype_expr ce e r1; let r2' ← retype_expr ce e r2; eseqor r1' r2'
  | Econdition r1 r2 r3 _ =>
      do let r1' ← retype_expr ce e r1; let r2' ← retype_expr ce e r2
         let r3' ← retype_expr ce e r3; econdition r1' r2' r3'
  | Esizeof ty _ =>
      .OK (esizeof ty)
  | Ealignof ty _ =>
      .OK (ealignof ty)
  | Eassign l r _ =>
      do let l' ← retype_expr ce e l; let r' ← retype_expr ce e r; eassign l' r'
  | Eassignop op l r _ _ =>
      do let l' ← retype_expr ce e l; let r' ← retype_expr ce e r; eassignop op l' r'
  | Epostincr id l _ =>
      do let l' ← retype_expr ce e l; epostincrdecr id l'
  | Ecomma r1 r2 _ =>
      do let r1' ← retype_expr ce e r1; let r2' ← retype_expr ce e r2; ecomma r1' r2'
  | Ecall r1 rl _ =>
      do let r1' ← retype_expr ce e r1; let rl' ← retype_exprlist ce e rl; ecall r1' rl'
  | Ebuiltin ef tyargs rl tyres =>
      do let rl' ← retype_exprlist ce e rl; ebuiltin ef tyargs rl' tyres
  | Eloc _ _ _ _ =>
      .Error [.MSG "Eloc in source"]
  | Eparen _ _ _ =>
      .Error [.MSG "Eparen in source"]

def retype_exprlist (ce : composite_env) (e : typenv) (al : exprlist) : Errors.res exprlist :=
  match al with
  | .Enil => .OK .Enil
  | .Econs a1 al => do
      let a1' ← retype_expr ce e a1
      let al' ← retype_exprlist ce e al
      let _x1 ← check_rval a1'
      .OK (.Econs a1' al')

end

mutual

def retype_stmt (ce : composite_env) (e : typenv) (rt : type) (s : statement) : Errors.res statement :=
  match s with
  | .Sskip =>
      .OK .Sskip
  | .Sdo a =>
      do let a' ← retype_expr ce e a; sdo a'
  | .Ssequence s1 s2 =>
      do let s1' ← retype_stmt ce e rt s1; let s2' ← retype_stmt ce e rt s2
         .OK (.Ssequence s1' s2')
  | .Sifthenelse a s1 s2 => do
      let a' ← retype_expr ce e a
      let s1' ← retype_stmt ce e rt s1; let s2' ← retype_stmt ce e rt s2
      sifthenelse a' s1' s2'
  | .Swhile a s => do
      let a' ← retype_expr ce e a
      let s' ← retype_stmt ce e rt s
      swhile a' s'
  | .Sdowhile a s => do
      let a' ← retype_expr ce e a
      let s' ← retype_stmt ce e rt s
      sdowhile a' s'
  | .Sfor s1 a s2 s3 => do
      let a' ← retype_expr ce e a
      let s1' ← retype_stmt ce e rt s1; let s2' ← retype_stmt ce e rt s2
      let s3' ← retype_stmt ce e rt s3
      sfor s1' a' s2' s3'
  | .Sbreak =>
      .OK .Sbreak
  | .Scontinue =>
      .OK .Scontinue
  | .Sreturn none =>
      .OK (.Sreturn none)
  | .Sreturn (some a) => do
      let a' ← retype_expr ce e a
      sreturn rt a'
  | .Sswitch a sl => do
      let a' ← retype_expr ce e a
      let sl' ← retype_lblstmts ce e rt sl
      sswitch a' sl'
  | .Slabel lbl s =>
      do let s' ← retype_stmt ce e rt s; .OK (.Slabel lbl s')
  | .Sgoto lbl =>
      .OK (.Sgoto lbl)

def retype_lblstmts (ce : composite_env) (e : typenv) (rt : type) (sl : labeled_statements) :
    Errors.res labeled_statements :=
  match sl with
  | .LSnil => .OK .LSnil
  | .LScons case s sl => do
      let s' ← retype_stmt ce e rt s; let sl' ← retype_lblstmts ce e rt sl
      .OK (.LScons case s' sl')

end

def retype_function (ce : composite_env) (e : typenv) (f : function) : Errors.res function :=
  let e := bind_vars (bind_vars e f.fn_params) f.fn_vars
  do let s ← retype_stmt ce e f.fn_return f.fn_body
     .OK (function.mkfunction f.fn_return
                      f.fn_callconv
                      f.fn_params
                      f.fn_vars
                      s)

def retype_fundef (ce : composite_env) (e : typenv) (fd : fundef) : Errors.res fundef :=
  match fd with
  | Internal f => do let f' ← retype_function ce e f; .OK (Internal f')
  | External ef _args res _cc => do
      let _ ← Errors.assertion (decide (((AST.ef_sig ef)).sig_res = rettype_of_type res)) [.MSG "Assertion failed"]
      .OK fd

def typecheck_program (p : program) : Errors.res program :=
  let e := bind_globdef PTree.empty p.prog_defs
  let ce := p.prog_comp_env
  do let tp ← AST.transform_partial_program (retype_fundef ce e) (program_of_program p)
     .OK { prog_defs := tp.prog_defs,
           prog_public := p.prog_public,
           prog_main := p.prog_main,
           prog_types := p.prog_types,
           prog_comp_env := ce,
           prog_comp_env_eq := p.prog_comp_env_eq }

/-! Soundness of the smart constructors.  -/

-- Lean: Rocq's `monadInv` on the error monad.
private theorem bind_inv {A B : Type} {a : Errors.res A} {f : A → Errors.res B} {b : B}
    (h : (do let x ← a; f x) = Errors.res.OK b) : ∃ x, a = .OK x ∧ f x = .OK b := by
  cases a with
  | OK x => exact ⟨x, rfl, h⟩
  | Error m => cases h

theorem check_cast_sound :
  ∀ t1 t2 x, check_cast t1 t2 = .OK x → wt_cast t1 t2 := by
  unfold check_cast wt_cast; intro t1 t2 x h
  cases hc : classify_cast t1 t2 <;> simp_all

theorem check_bool_sound :
  ∀ t x, check_bool t = .OK x → wt_bool t := by
  unfold check_bool wt_bool; intro t x h
  cases hc : classify_bool t <;> simp_all

-- Rocq: Global Hint Resolve check_cast_sound check_bool_sound: ty.

theorem check_arguments_sound :
  ∀ el tl x, check_arguments el tl = .OK x → wt_arguments el tl := by
  intro el tl; revert el
  induction tl with
  | nil =>
      intro el x h
      cases el with
      | Enil => exact wt_arg_nil
      | Econs a al => exact wt_arg_extra rfl
  | cons ty tyl ih =>
      intro el x h
      cases el with
      | Enil => cases h
      | Econs a al =>
          obtain ⟨_, h1, h2⟩ := bind_inv h
          exact wt_arg_cons (check_cast_sound _ _ _ h1) (ih _ _ h2)

theorem check_rval_sound :
  ∀ a x, check_rval a = .OK x → expr_kind a = RV := by
  unfold check_rval; intro a x h; cases a <;> first | rfl | cases h

theorem check_lval_sound :
  ∀ a x, check_lval a = .OK x → expr_kind a = LV := by
  unfold check_lval; intro a x h; cases a <;> first | rfl | cases h

-- Lean: arithmetic types (helper for `binarith_type_cast`).
private def is_arith (t : type) : Prop :=
  match t with
  | Tint _ _ _ | Tlong _ _ | Tfloat _ _ => True
  | _ => False

-- Lean: `classify_binarith` succeeds only on arithmetic types.
private theorem classify_binarith_arith {t1 t2 : type} (h : classify_binarith t1 t2 ≠ bin_default) :
    is_arith t1 ∧ is_arith t2 := by
  cases t1 <;> cases t2 <;> simp_all [classify_binarith, is_arith]

-- Lean: an arithmetic type casts to the result types of `binarith_type`.
private theorem arith_cast {t1 : type} (h1 : is_arith t1) (t : type)
    (ht : (∃ sg, t = Tint .I32 sg noattr) ∨ (∃ sg, t = Tlong sg noattr) ∨
      (∃ sz, t = Tfloat sz noattr)) : wt_cast t1 t := by
  unfold wt_cast
  rcases ht with ⟨sg, rfl⟩ | ⟨sg, rfl⟩ | ⟨sz, rfl⟩ <;>
  rcases t1 with _ | ⟨_ | _ | _ | _, _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (try cases sz) <;> simp only [is_arith] at h1 <;>
  first | (intro hc; cases hc; done)

theorem binarith_type_cast :
  ∀ t1 t2 m t,
  binarith_type t1 t2 m = .OK t → wt_cast t1 t ∧ wt_cast t2 t := by
  unfold binarith_type; intro t1 t2 m t h
  have hc : classify_binarith t1 t2 ≠ bin_default := by
    intro hc; rw [hc] at h; cases h
  obtain ⟨h1, h2⟩ := classify_binarith_arith hc
  have ht : (∃ sg, t = Tint .I32 sg noattr) ∨ (∃ sg, t = Tlong sg noattr) ∨
      (∃ sz, t = Tfloat sz noattr) := by
    split at h <;> cases h <;> simp
  exact ⟨arith_cast h1 t ht, arith_cast h2 t ht⟩

theorem typeconv_cast :
  ∀ t1 t2, wt_cast (typeconv t1) t2 → wt_cast t1 t2 := by
  unfold wt_cast; intro t1 t2 h
  rcases t1 with _ | ⟨_ | _ | _ | _, _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases t2 with _ | ⟨_ | _ | _ | _, _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  first | exact absurd rfl h | (intro hc; cases hc; done)

theorem wt_bool_cast :
  ∀ ty, wt_bool ty → wt_cast ty type_bool := by
  unfold wt_bool wt_cast; intro ty h
  rcases ty with _ | ⟨_ | _ | _ | _, _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  first | exact absurd rfl h | (intro hc; cases hc; done)

theorem wt_cast_int :
  ∀ i1 s1 a1 i2 s2 a2, wt_cast (Tint i1 s1 a1) (Tint i2 s2 a2) := by
  intro i1 s1 a1 i2 s2 a2
  unfold wt_cast; cases i2 <;> simp [classify_cast, Archi.ptr64]


theorem type_combine_cast :
  ∀ t1 t2 t,
  type_combine t1 t2 = .OK t →
  (match t1 with | Tarray _ _ _ => False | Tfunction _ _ _ => False | _ => True) →
  (match t2 with | Tarray _ _ _ => False | Tfunction _ _ _ => False | _ => True) →
  wt_cast t1 t ∧ wt_cast t2 t := by
  intro t1 t2 t H H1 H2
  unfold wt_cast
  rcases t1 with _ | ⟨_ | _ | _ | _, _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases t2 with _ | ⟨_ | _ | _ | _, _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> simp only at H1 H2 <;> simp only [type_combine] at H <;>
  (try split at H) <;>
  first
    | (cases H <;> constructor <;> (intro hc; cases hc; done))
    | (obtain ⟨_, _, H'⟩ := bind_inv H; cases H'; constructor <;> (intro hc; cases hc; done))


theorem type_conditional_cast :
  ∀ t1 t2 t,
  type_conditional t1 t2 = .OK t → wt_cast t1 t ∧ wt_cast t2 t := by
  intro t1 t2 t H
  have A : ∀ x, match typeconv x with | Tarray _ _ _ => False | Tfunction _ _ _ => False | _ => True := by
    intro x; rcases x with _ | ⟨_ | _ | _ | _, _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> trivial
  have D : type_combine (typeconv t1) (typeconv t2) = .OK t → wt_cast t1 t ∧ wt_cast t2 t := by
    intro h
    obtain ⟨h1, h2⟩ := type_combine_cast _ _ _ h (A t1) (A t2)
    exact ⟨typeconv_cast _ _ h1, typeconv_cast _ _ h2⟩
  unfold type_conditional at H
  split at H
  all_goals first
    | exact binarith_type_cast _ _ _ _ H
    | exact D H
    | (cases H; constructor <;> apply typeconv_cast <;> unfold wt_cast <;>
        simp only [*] <;> (intro hc; cases hc; done))


section SOUNDNESS_CONSTRUCTORS

variable (ce : composite_env)
variable (e : typenv)
variable (rt : type)

theorem check_rval_wt :
  ∀ a x, wt_expr ce e a → check_rval a = .OK x → wt_rvalue ce e a := by
  unfold wt_expr; intro a x H h; rw [check_rval_sound a x h] at H; exact H

theorem check_lval_wt :
  ∀ a x, wt_expr ce e a → check_lval a = .OK x → wt_lvalue ce e a := by
  unfold wt_expr; intro a x H h; rw [check_lval_sound a x h] at H; exact H

-- Rocq: Hint Resolve check_rval_wt check_lval_wt: ty.
-- Rocq: Hint Extern 1 (wt_expr _ _ _) => (unfold wt_expr; simpl): ty.

theorem evar_sound :
  ∀ x a, evar e x = .OK a → wt_expr ce e a := by
  unfold evar; intro x a h
  cases E : e ! x with
  | none => rw [E] at h; cases h
  | some ty => rw [E] at h; cases h; exact wt_Evar E

theorem ederef_sound :
  ∀ r a, ederef r = .OK a → wt_expr ce e r → wt_expr ce e a := by
  intro r a H W
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨ty, h2, H⟩ := bind_inv H; cases H
  exact wt_Ederef (check_rval_wt ce e _ _ W h1) h2

theorem efield_sound :
  ∀ r f a, efield ce r f = .OK a → wt_expr ce e r → wt_expr ce e a := by
  intro r f a H W
  obtain ⟨_, h1, H⟩ := bind_inv H
  have W' := check_rval_wt ce e _ _ W h1
  revert H
  cases TR : typeof r <;> intro H <;> try cases H
  all_goals
    rename_i id a'
    dsimp only at H
    cases CE : ce ! id with
    | none => rw [CE] at H; cases H
    | some co =>
        rw [CE] at H; obtain ⟨ty, h2, H⟩ := bind_inv H; cases H
        first
          | exact wt_Efield W' (.inl TR) CE h2
          | exact wt_Efield W' (.inr TR) CE h2

theorem econst_int_sound :
  ∀ n sg, wt_expr ce e (econst_int n sg) := by
  intro n sg; exact wt_Eval (wt_val_int trivial)

theorem econst_ptr_int_sound :
  ∀ n ty, wt_expr ce e (econst_ptr_int n ty) := by
  intro n ty; exact wt_Eval (wt_val_long_pointer rfl)

theorem econst_long_sound :
  ∀ n sg, wt_expr ce e (econst_long n sg) := by
  intro n sg; exact wt_Eval wt_val_long

theorem econst_ptr_long_sound :
  ∀ n ty, wt_expr ce e (econst_ptr_long n ty) := by
  intro n ty; exact wt_Eval (wt_val_long_pointer rfl)

theorem econst_float_sound :
  ∀ n, wt_expr ce e (econst_float n) := by
  intro n; exact wt_Eval wt_val_float

theorem econst_single_sound :
  ∀ n, wt_expr ce e (econst_single n) := by
  intro n; exact wt_Eval wt_val_single

theorem evalof_sound :
  ∀ l a, evalof l = .OK a → wt_expr ce e l → wt_expr ce e a := by
  intro l a H W
  obtain ⟨_, h1, H⟩ := bind_inv H; cases H
  exact wt_Evalof (check_lval_wt ce e _ _ W h1)

theorem eaddrof_sound :
  ∀ l a, eaddrof l = .OK a → wt_expr ce e l → wt_expr ce e a := by
  intro l a H W
  obtain ⟨_, h1, H⟩ := bind_inv H; cases H
  exact wt_Eaddrof (check_lval_wt ce e _ _ W h1)

theorem eunop_sound :
  ∀ op r a, eunop op r = .OK a → wt_expr ce e r → wt_expr ce e a := by
  intro op r a H W
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨ty, h2, H⟩ := bind_inv H; cases H
  exact wt_Eunop (check_rval_wt ce e _ _ W h1) h2

theorem ebinop_sound :
  ∀ op r1 r2 a, ebinop op r1 r2 = .OK a → wt_expr ce e r1 → wt_expr ce e r2 → wt_expr ce e a := by
  intro op r1 r2 a H W1 W2
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H
  obtain ⟨ty, h3, H⟩ := bind_inv H; cases H
  exact wt_Ebinop (check_rval_wt ce e _ _ W1 h1) (check_rval_wt ce e _ _ W2 h2) h3

theorem ecast_sound :
  ∀ ty r a, ecast ty r = .OK a → wt_expr ce e r → wt_expr ce e a := by
  intro ty r a H W
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H; cases H
  exact wt_Ecast (check_rval_wt ce e _ _ W h1) (check_cast_sound _ _ _ h2)

theorem eseqand_sound :
  ∀ r1 r2 a, eseqand r1 r2 = .OK a → wt_expr ce e r1 → wt_expr ce e r2 → wt_expr ce e a := by
  intro r1 r2 a H W1 W2
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H
  obtain ⟨_, h3, H⟩ := bind_inv H; obtain ⟨_, h4, H⟩ := bind_inv H; cases H
  exact wt_Eseqand (check_rval_wt ce e _ _ W1 h1) (check_rval_wt ce e _ _ W2 h2)
    (check_bool_sound _ _ h3) (check_bool_sound _ _ h4)

theorem eseqor_sound :
  ∀ r1 r2 a, eseqor r1 r2 = .OK a → wt_expr ce e r1 → wt_expr ce e r2 → wt_expr ce e a := by
  intro r1 r2 a H W1 W2
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H
  obtain ⟨_, h3, H⟩ := bind_inv H; obtain ⟨_, h4, H⟩ := bind_inv H; cases H
  exact wt_Eseqor (check_rval_wt ce e _ _ W1 h1) (check_rval_wt ce e _ _ W2 h2)
    (check_bool_sound _ _ h3) (check_bool_sound _ _ h4)

theorem econdition_sound :
  ∀ r1 r2 r3 a, econdition r1 r2 r3 = .OK a →
  wt_expr ce e r1 → wt_expr ce e r2 → wt_expr ce e r3 → wt_expr ce e a := by
  intro r1 r2 r3 a H W1 W2 W3
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H
  obtain ⟨_, h3, H⟩ := bind_inv H; obtain ⟨_, h4, H⟩ := bind_inv H
  obtain ⟨ty, h5, H⟩ := bind_inv H; cases H
  obtain ⟨c2, c3⟩ := type_conditional_cast _ _ _ h5
  exact wt_Econdition (check_rval_wt ce e _ _ W1 h1) (check_rval_wt ce e _ _ W2 h2)
    (check_rval_wt ce e _ _ W3 h3) (check_bool_sound _ _ h4) c2 c3

theorem econdition'_sound :
  ∀ r1 r2 r3 ty a, econdition' r1 r2 r3 ty = .OK a →
  wt_expr ce e r1 → wt_expr ce e r2 → wt_expr ce e r3 → wt_expr ce e a := by
  intro r1 r2 r3 ty a H W1 W2 W3
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H
  obtain ⟨_, h3, H⟩ := bind_inv H; obtain ⟨_, h4, H⟩ := bind_inv H
  obtain ⟨_, h5, H⟩ := bind_inv H; obtain ⟨_, h6, H⟩ := bind_inv H; cases H
  exact wt_Econdition (check_rval_wt ce e _ _ W1 h1) (check_rval_wt ce e _ _ W2 h2)
    (check_rval_wt ce e _ _ W3 h3) (check_bool_sound _ _ h4) (check_cast_sound _ _ _ h5)
    (check_cast_sound _ _ _ h6)

theorem esizeof_sound :
  ∀ ty, wt_expr ce e (esizeof ty) := by
  intro ty; exact wt_Esizeof

theorem ealignof_sound :
  ∀ ty, wt_expr ce e (ealignof ty) := by
  intro ty; exact wt_Ealignof

theorem eassign_sound :
  ∀ l r a, eassign l r = .OK a → wt_expr ce e l → wt_expr ce e r → wt_expr ce e a := by
  intro l r a H W1 W2
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H
  obtain ⟨_, h3, H⟩ := bind_inv H; cases H
  exact wt_Eassign (check_lval_wt ce e _ _ W1 h1) (check_rval_wt ce e _ _ W2 h2)
    (check_cast_sound _ _ _ h3)

theorem eassignop_sound :
  ∀ op l r a, eassignop op l r = .OK a → wt_expr ce e l → wt_expr ce e r → wt_expr ce e a := by
  intro op l r a H W1 W2
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H
  obtain ⟨ty, h3, H⟩ := bind_inv H; obtain ⟨_, h4, H⟩ := bind_inv H; cases H
  exact wt_Eassignop (check_lval_wt ce e _ _ W1 h1) (check_rval_wt ce e _ _ W2 h2) h3
    (check_cast_sound _ _ _ h4)

theorem epostincrdecr_sound :
  ∀ id l a, epostincrdecr id l = .OK a → wt_expr ce e l → wt_expr ce e a := by
  intro id l a H W
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨ty, h2, H⟩ := bind_inv H
  obtain ⟨_, h3, H⟩ := bind_inv H; cases H
  exact wt_Epostincr (check_lval_wt ce e _ _ W h1) h2 (check_cast_sound _ _ _ h3)

theorem ecomma_sound :
  ∀ r1 r2 a, ecomma r1 r2 = .OK a → wt_expr ce e r1 → wt_expr ce e r2 → wt_expr ce e a := by
  intro r1 r2 a H W1 W2
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H; cases H
  exact wt_Ecomma (check_rval_wt ce e _ _ W1 h1) (check_rval_wt ce e _ _ W2 h2)

theorem ecall_sound :
  ∀ fn args a, ecall fn args = .OK a → wt_expr ce e fn → wt_exprlist ce e args → wt_expr ce e a := by
  intro fn args a H W1 W2
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H
  revert H
  cases CF : classify_fun (typeof fn) with
  | fun_default => intro H; cases H
  | fun_case_f tyargs tyres cconv =>
      intro H
      obtain ⟨_, h3, H⟩ := bind_inv H; cases H
      exact wt_Ecall (check_rval_wt ce e _ _ W1 h1) W2 CF (check_arguments_sound _ _ _ h3)

theorem ebuiltin_sound :
  ∀ ef tyargs args tyres a,
  ebuiltin ef tyargs args tyres = .OK a → wt_exprlist ce e args → wt_expr ce e a := by
  intro ef tyargs args tyres a H W
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H
  split at H
  next hc =>
    cases H
    exact wt_Ebuiltin W (check_arguments_sound _ _ _ h2) (.inl hc)
  next => cases H

theorem eselection_sound :
  ∀ r1 r2 r3 a, eselection r1 r2 r3 = .OK a →
  wt_expr ce e r1 → wt_expr ce e r2 → wt_expr ce e r3 → wt_expr ce e a := by
  intro r1 r2 r3 a H W1 W2 W3
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H
  obtain ⟨_, h3, H⟩ := bind_inv H; obtain ⟨_, h4, H⟩ := bind_inv H
  obtain ⟨ty, h5, H⟩ := bind_inv H; cases H
  obtain ⟨c2, c3⟩ := type_conditional_cast _ _ _ h5
  exact wt_Ebuiltin
    (wt_Econs (check_rval_wt ce e _ _ W1 h1) (wt_Econs (check_rval_wt ce e _ _ W2 h2)
      (wt_Econs (check_rval_wt ce e _ _ W3 h3) wt_Enil)))
    (wt_arg_cons (wt_bool_cast _ (check_bool_sound _ _ h4)) (wt_arg_cons c2 (wt_arg_cons c3 wt_arg_nil)))
    (.inr ⟨rfl, rfl⟩)

theorem sdo_sound :
  ∀ a s, sdo a = .OK s → wt_expr ce e a → wt_stmt ce e rt s := by
  intro a s H W
  obtain ⟨_, h1, H⟩ := bind_inv H; cases H
  exact wt_Sdo (check_rval_wt ce e _ _ W h1)

theorem sifthenelse_sound :
  ∀ a s1 s2 s, sifthenelse a s1 s2 = .OK s →
  wt_expr ce e a → wt_stmt ce e rt s1 → wt_stmt ce e rt s2 → wt_stmt ce e rt s := by
  intro a s1 s2 s H W W1 W2
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H; cases H
  exact wt_Sifthenelse (check_rval_wt ce e _ _ W h1) W1 W2 (check_bool_sound _ _ h2)

theorem swhile_sound :
  ∀ a s1 s, swhile a s1 = .OK s →
  wt_expr ce e a → wt_stmt ce e rt s1 → wt_stmt ce e rt s := by
  intro a s1 s H W W1
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H; cases H
  exact wt_Swhile (check_rval_wt ce e _ _ W h1) W1 (check_bool_sound _ _ h2)

theorem sdowhile_sound :
  ∀ a s1 s, sdowhile a s1 = .OK s →
  wt_expr ce e a → wt_stmt ce e rt s1 → wt_stmt ce e rt s := by
  intro a s1 s H W W1
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H; cases H
  exact wt_Sdowhile (check_rval_wt ce e _ _ W h1) W1 (check_bool_sound _ _ h2)

theorem sfor_sound :
  ∀ s1 a s2 s3 s, sfor s1 a s2 s3 = .OK s →
  wt_stmt ce e rt s1 → wt_expr ce e a → wt_stmt ce e rt s2 → wt_stmt ce e rt s3 →
  wt_stmt ce e rt s := by
  intro s1 a s2 s3 s H W1 W W2 W3
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H; cases H
  exact wt_Sfor (check_rval_wt ce e _ _ W h1) W1 W2 W3 (check_bool_sound _ _ h2)

theorem sreturn_sound :
  ∀ a s, sreturn rt a = .OK s → wt_expr ce e a → wt_stmt ce e rt s := by
  intro a s H W
  obtain ⟨_, h1, H⟩ := bind_inv H; obtain ⟨_, h2, H⟩ := bind_inv H; cases H
  exact wt_Sreturn_some (check_rval_wt ce e _ _ W h1) (check_cast_sound _ _ _ h2)

theorem sswitch_sound :
  ∀ a sl s, sswitch a sl = .OK s →
  wt_expr ce e a → wt_lblstmts ce e rt sl → wt_stmt ce e rt s := by
  intro a sl s H W W1
  obtain ⟨_, h1, H⟩ := bind_inv H
  have W' := check_rval_wt ce e _ _ W h1
  revert H
  cases TA : typeof a <;> intro H <;> cases H
  · exact wt_Sswitch W' (.inl TA) W1
  · exact wt_Sswitch (sz := .I32) W' (.inr TA) W1

mutual

theorem retype_expr_sound :
  ∀ a a', retype_expr ce e a = .OK a' → wt_expr ce e a'
  | Eval v ty, a', RT => by
      cases v <;> (try cases ty) <;> simp only [retype_expr] at RT <;> cases RT <;>
      first
        | exact econst_int_sound ce e _ _
        | exact econst_ptr_int_sound ce e _ _
        | exact econst_long_sound ce e _ _
        | exact econst_float_sound ce e _
        | exact econst_single_sound ce e _
  | Evar x ty, a', RT => evar_sound ce e x a' RT
  | Efield r f ty, a', RT => by
      obtain ⟨r', h1, RT⟩ := bind_inv RT
      exact efield_sound ce e _ _ _ RT (retype_expr_sound r r' h1)
  | Evalof l ty, a', RT => by
      obtain ⟨l', h1, RT⟩ := bind_inv RT
      exact evalof_sound ce e _ _ RT (retype_expr_sound l l' h1)
  | Ederef r ty, a', RT => by
      obtain ⟨r', h1, RT⟩ := bind_inv RT
      exact ederef_sound ce e _ _ RT (retype_expr_sound r r' h1)
  | Eaddrof l ty, a', RT => by
      obtain ⟨l', h1, RT⟩ := bind_inv RT
      exact eaddrof_sound ce e _ _ RT (retype_expr_sound l l' h1)
  | Eunop op r ty, a', RT => by
      obtain ⟨r', h1, RT⟩ := bind_inv RT
      exact eunop_sound ce e _ _ _ RT (retype_expr_sound r r' h1)
  | Ebinop op r1 r2 ty, a', RT => by
      obtain ⟨r1', h1, RT⟩ := bind_inv RT; obtain ⟨r2', h2, RT⟩ := bind_inv RT
      exact ebinop_sound ce e _ _ _ _ RT (retype_expr_sound r1 r1' h1) (retype_expr_sound r2 r2' h2)
  | Ecast r ty, a', RT => by
      obtain ⟨r', h1, RT⟩ := bind_inv RT
      exact ecast_sound ce e _ _ _ RT (retype_expr_sound r r' h1)
  | Eseqand r1 r2 ty, a', RT => by
      obtain ⟨r1', h1, RT⟩ := bind_inv RT; obtain ⟨r2', h2, RT⟩ := bind_inv RT
      exact eseqand_sound ce e _ _ _ RT (retype_expr_sound r1 r1' h1) (retype_expr_sound r2 r2' h2)
  | Eseqor r1 r2 ty, a', RT => by
      obtain ⟨r1', h1, RT⟩ := bind_inv RT; obtain ⟨r2', h2, RT⟩ := bind_inv RT
      exact eseqor_sound ce e _ _ _ RT (retype_expr_sound r1 r1' h1) (retype_expr_sound r2 r2' h2)
  | Econdition r1 r2 r3 ty, a', RT => by
      obtain ⟨r1', h1, RT⟩ := bind_inv RT; obtain ⟨r2', h2, RT⟩ := bind_inv RT
      obtain ⟨r3', h3, RT⟩ := bind_inv RT
      exact econdition_sound ce e _ _ _ _ RT (retype_expr_sound r1 r1' h1)
        (retype_expr_sound r2 r2' h2) (retype_expr_sound r3 r3' h3)
  | Esizeof ty ty', a', RT => by cases RT; exact esizeof_sound ce e _
  | Ealignof ty ty', a', RT => by cases RT; exact ealignof_sound ce e _
  | Eassign l r ty, a', RT => by
      obtain ⟨l', h1, RT⟩ := bind_inv RT; obtain ⟨r', h2, RT⟩ := bind_inv RT
      exact eassign_sound ce e _ _ _ RT (retype_expr_sound l l' h1) (retype_expr_sound r r' h2)
  | Eassignop op l r tyres ty, a', RT => by
      obtain ⟨l', h1, RT⟩ := bind_inv RT; obtain ⟨r', h2, RT⟩ := bind_inv RT
      exact eassignop_sound ce e _ _ _ _ RT (retype_expr_sound l l' h1) (retype_expr_sound r r' h2)
  | Epostincr id l ty, a', RT => by
      obtain ⟨l', h1, RT⟩ := bind_inv RT
      exact epostincrdecr_sound ce e _ _ _ RT (retype_expr_sound l l' h1)
  | Ecomma r1 r2 ty, a', RT => by
      obtain ⟨r1', h1, RT⟩ := bind_inv RT; obtain ⟨r2', h2, RT⟩ := bind_inv RT
      exact ecomma_sound ce e _ _ _ RT (retype_expr_sound r1 r1' h1) (retype_expr_sound r2 r2' h2)
  | Ecall r1 rl ty, a', RT => by
      obtain ⟨r1', h1, RT⟩ := bind_inv RT; obtain ⟨rl', h2, RT⟩ := bind_inv RT
      exact ecall_sound ce e _ _ _ RT (retype_expr_sound r1 r1' h1) (retype_exprlist_sound rl rl' h2)
  | Ebuiltin ef tyargs rl tyres, a', RT => by
      obtain ⟨rl', h1, RT⟩ := bind_inv RT
      exact ebuiltin_sound ce e _ _ _ _ _ RT (retype_exprlist_sound rl rl' h1)
  | Eloc _ _ _ _, a', RT => by cases RT
  | Eparen _ _ _, a', RT => by cases RT

theorem retype_exprlist_sound :
  ∀ al al', retype_exprlist ce e al = .OK al' → wt_exprlist ce e al'
  | .Enil, al', RT => by cases RT; exact wt_Enil
  | .Econs a1 al, al', RT => by
      obtain ⟨a1', h1, RT⟩ := bind_inv RT; obtain ⟨al'', h2, RT⟩ := bind_inv RT
      obtain ⟨_, h3, RT⟩ := bind_inv RT; cases RT
      exact wt_Econs (check_rval_wt ce e _ _ (retype_expr_sound a1 a1' h1) h3)
        (retype_exprlist_sound al al'' h2)

end

mutual

theorem retype_stmt_sound :
  ∀ s s', retype_stmt ce e rt s = .OK s' → wt_stmt ce e rt s'
  | .Sskip, s', RT => by cases RT; exact wt_Sskip
  | .Sdo a, s', RT => by
      obtain ⟨a', h1, RT⟩ := bind_inv RT
      exact sdo_sound ce e rt _ _ RT (retype_expr_sound ce e _ _ h1)
  | .Ssequence s1 s2, s', RT => by
      obtain ⟨s1', h1, RT⟩ := bind_inv RT; obtain ⟨s2', h2, RT⟩ := bind_inv RT; cases RT
      exact wt_Ssequence (retype_stmt_sound s1 s1' h1) (retype_stmt_sound s2 s2' h2)
  | .Sifthenelse a s1 s2, s', RT => by
      obtain ⟨a', h0, RT⟩ := bind_inv RT
      obtain ⟨s1', h1, RT⟩ := bind_inv RT; obtain ⟨s2', h2, RT⟩ := bind_inv RT
      exact sifthenelse_sound ce e rt _ _ _ _ RT (retype_expr_sound ce e _ _ h0)
        (retype_stmt_sound s1 s1' h1) (retype_stmt_sound s2 s2' h2)
  | .Swhile a s1, s', RT => by
      obtain ⟨a', h0, RT⟩ := bind_inv RT; obtain ⟨s1', h1, RT⟩ := bind_inv RT
      exact swhile_sound ce e rt _ _ _ RT (retype_expr_sound ce e _ _ h0)
        (retype_stmt_sound s1 s1' h1)
  | .Sdowhile a s1, s', RT => by
      obtain ⟨a', h0, RT⟩ := bind_inv RT; obtain ⟨s1', h1, RT⟩ := bind_inv RT
      exact sdowhile_sound ce e rt _ _ _ RT (retype_expr_sound ce e _ _ h0)
        (retype_stmt_sound s1 s1' h1)
  | .Sfor s1 a s2 s3, s', RT => by
      obtain ⟨a', h0, RT⟩ := bind_inv RT
      obtain ⟨s1', h1, RT⟩ := bind_inv RT; obtain ⟨s2', h2, RT⟩ := bind_inv RT
      obtain ⟨s3', h3, RT⟩ := bind_inv RT
      exact sfor_sound ce e rt _ _ _ _ _ RT (retype_stmt_sound s1 s1' h1)
        (retype_expr_sound ce e _ _ h0) (retype_stmt_sound s2 s2' h2) (retype_stmt_sound s3 s3' h3)
  | .Sbreak, s', RT => by cases RT; exact wt_Sbreak
  | .Scontinue, s', RT => by cases RT; exact wt_Scontinue
  | .Sreturn none, s', RT => by cases RT; exact wt_Sreturn_none
  | .Sreturn (some a), s', RT => by
      obtain ⟨a', h0, RT⟩ := bind_inv RT
      exact sreturn_sound ce e rt _ _ RT (retype_expr_sound ce e _ _ h0)
  | .Sswitch a sl, s', RT => by
      obtain ⟨a', h0, RT⟩ := bind_inv RT; obtain ⟨sl', h1, RT⟩ := bind_inv RT
      exact sswitch_sound ce e rt _ _ _ RT (retype_expr_sound ce e _ _ h0)
        (retype_lblstmts_sound sl sl' h1)
  | .Slabel lbl s, s', RT => by
      obtain ⟨s1', h1, RT⟩ := bind_inv RT; cases RT
      exact wt_Slabel (retype_stmt_sound s s1' h1)
  | .Sgoto lbl, s', RT => by cases RT; exact wt_Sgoto

theorem retype_lblstmts_sound :
  ∀ sl sl', retype_lblstmts ce e rt sl = .OK sl' → wt_lblstmts ce e rt sl'
  | .LSnil, sl', RT => by cases RT; exact wt_LSnil
  | .LScons case s sl, sl', RT => by
      obtain ⟨s', h1, RT⟩ := bind_inv RT; obtain ⟨sl'', h2, RT⟩ := bind_inv RT; cases RT
      exact wt_LScons (retype_stmt_sound s s' h1) (retype_lblstmts_sound sl sl'' h2)

end

end SOUNDNESS_CONSTRUCTORS

theorem retype_function_sound :
  ∀ ce e f f', retype_function ce e f = .OK f' → wt_function ce e f' := by
  intro ce e f f' H
  obtain ⟨s, h1, H⟩ := bind_inv H; cases H
  exact wt_function_intro (retype_stmt_sound _ _ _ _ _ h1)

theorem retype_fundef_sound :
  ∀ ce e fd fd', retype_fundef ce e fd = .OK fd' → wt_fundef ce e fd' := by
  intro ce e fd fd' H
  cases fd with
  | Internal f =>
      obtain ⟨f', h1, H⟩ := bind_inv H; cases H
      exact wt_fundef_internal (retype_function_sound _ _ _ _ h1)
  | External ef targs tres cc =>
      obtain ⟨_, h1, H⟩ := bind_inv H; cases H
      unfold Errors.assertion at h1
      split at h1
      · rename_i hc; exact wt_fundef_external (of_decide_eq_true hc)
      · cases h1

-- Lean: `retype_fundef` preserves the type of the function (inline in Rocq's proof).
private theorem retype_fundef_type {ce : composite_env} {e : typenv} {f f' : fundef}
    (h : retype_fundef ce e f = .OK f') : type_of_fundef f' = type_of_fundef f := by
  cases f with
  | Internal f =>
      obtain ⟨f'', h1, h⟩ := bind_inv h; cases h
      obtain ⟨s, _, h1⟩ := bind_inv h1; cases h1; rfl
  | External ef targs tres cc =>
      obtain ⟨_, _, h⟩ := bind_inv h; cases h; rfl

theorem typecheck_program_sound :
  ∀ p p', typecheck_program p = .OK p' → wt_program p' := by
  intro p p' H
  obtain ⟨tp, htp, H⟩ := bind_inv H; cases H
  apply wt_program_intro
  have M := Linking.match_transform_partial_program _ _ _ htp
  obtain ⟨cu, hcu⟩ : ∃ cu, cu = program_of_program p := ⟨_, rfl⟩
  have defs : list_forall2 (Linking.match_ident_globdef
      (fun _ f tf => retype_fundef p.prog_comp_env (bind_globdef PTree.empty p.prog_defs) f = .OK tf)
      Eq cu) p.prog_defs tp.prog_defs := by
    subst hcu; exact M.1
  have ENVS : ∀ (l : List (AST.ident × AST.globdef fundef type)) l' t,
      list_forall2 (Linking.match_ident_globdef
        (fun _ f tf => retype_fundef p.prog_comp_env (bind_globdef PTree.empty p.prog_defs) f = .OK tf)
        Eq cu) l l' →
      bind_globdef t l' = bind_globdef t l := by
    intro l l' t hl
    induction hl generalizing t with
    | list_forall2_nil => rfl
    | list_forall2_cons a _ b _ hab _ ih =>
        obtain ⟨id, gd⟩ := a; obtain ⟨id', gd'⟩ := b
        obtain ⟨hid, hg⟩ := hab
        simp only at hid hg; subst hid
        cases hg with
        | match_globdef_fun _ hf =>
            simp only [bind_globdef]; rw [retype_fundef_type hf]; exact ih _
        | match_globdef_var hv =>
            cases hv with
            | match_globvar_intro hv => subst hv; simp only [bind_globdef]; exact ih _
  have hE := ENVS _ _ PTree.empty defs
  show ∀ id fd, (id, AST.globdef.Gfun fd) ∈ tp.prog_defs → _
  rw [hE]
  intro id fd hin
  generalize bind_globdef PTree.empty p.prog_defs = E at defs ⊢
  generalize p.prog_defs = l at defs
  generalize tp.prog_defs = l' at defs hin
  induction defs with
  | list_forall2_nil => cases hin
  | list_forall2_cons a _ b _ hab _ ih =>
      obtain ⟨ida, gda⟩ := a
      rcases List.mem_cons.mp hin with h | h
      · subst h
        obtain ⟨_, hg⟩ := hab
        simp only at hg
        cases hg with
        | match_globdef_fun _ hf => exact retype_fundef_sound _ _ _ _ hf
      · exact ih h

/-! # Subject reduction -/

/-! We show that reductions preserve well-typedness -/

/- Lean: the widening lemmas of `lib/Integers.v` (`zero_ext_widen`, `sign_ext_widen`,
`sign_zero_ext_widen`) are stated in `lib/Integers.lean`; these private 32-bit copies through the
native bit-vector forms duplicate them (ADAPTATIONS §12). -/
private theorem zero_ext_native (n : Wrd 32) (width : Int)
    (hwidth : 0 < width) (hbound : width ≤ 32) :
    Wrd.zero_ext width n = (n.setWidth width.toNat).setWidth 32 := by
  have hnle : ¬ width ≤ 0 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [Wrd.zero_ext, if_neg hnle, Wrd.repr, BitVec.toNat_ofInt, Wrd.unsigned,
    BitVec.toNat_setWidth]
  simp only [zmod, two_power_nat]
  conv =>
    lhs
    rw [show (2 : Int) ^ width.toNat = ((2 : Nat) ^ width.toNat : Nat) by simp]
    rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)]
    rw [← Int.natCast_emod]
    rw [← Int.natCast_emod]
  exact Int.toNat_natCast _

private theorem zero_ext_widen' (x : I32) (m n : Int) (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ 32) :
    Wrd.zero_ext n (Wrd.zero_ext m x) = Wrd.zero_ext m x := by
  rw [zero_ext_native _ _ (by omega) hn, zero_ext_native _ _ hm (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth]
  by_cases h1 : i < m.toNat <;> by_cases h2 : i < n.toNat <;> simp_all <;> omega

private theorem sign_ext_widen' (x : I32) (m n : Int) (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ 32) :
    Wrd.sign_ext n (Wrd.sign_ext m x) = Wrd.sign_ext m x := by
  rw [Wrd.signExtEqNative32 _ _ (by omega), Wrd.signExtEqNative32 _ _ hm]
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hm)
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0:Int) ≤ n by omega)
  simp only [Int.toNat_natCast]
  have hM : 0 < M := by omega
  have hMN : M ≤ N := by omega
  have hN : N ≤ 32 := by omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last,
    hi, decide_true, Bool.true_and, show N - 1 < 32 by omega, show M - 1 < M by omega,
    show N - 1 < N by omega]
  have hM1 : M - 1 < M := by omega
  by_cases h1 : i < M
  · simp [h1, show i < N by omega]
  · by_cases h2 : i < N
    · simp [h1, h2]
    · by_cases h3 : N - 1 < M
      · simp [h1, h2, show N - 1 = M - 1 by omega, hM1]
      · simp [h1, h2, h3]

private theorem sign_zero_ext_widen' (x : I32) (m n : Int) (hm : 0 < m) (hmn : m < n) (hn : n ≤ 32) :
    Wrd.sign_ext n (Wrd.zero_ext m x) = Wrd.zero_ext m x := by
  rw [Wrd.signExtEqNative32 _ _ (by omega), zero_ext_native _ _ hm (by omega)]
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hm)
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0:Int) ≤ n by omega)
  simp only [Int.toNat_natCast]
  have hM : 0 < M := by omega
  have hMN : M < N := by omega
  have hN : N ≤ 32 := by omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last,
    hi, decide_true, Bool.true_and, show N - 1 < 32 by omega,
    show N - 1 < N by omega]
  by_cases h1 : i < M
  · simp [h1, show i < N by omega]
  · by_cases h2 : i < N
    · simp [h1, h2]
    · simp [h1, h2, show ¬ N - 1 < M by omega]

private theorem zero_ext_1_cases (x : I32) : Wrd.zero_ext 1 x = 0 ∨ Wrd.zero_ext 1 x = 1 := by
  rw [zero_ext_native _ _ (by decide) (by decide)]
  change (x.setWidth 1).setWidth 32 = 0 ∨ (x.setWidth 1).setWidth 32 = 1
  generalize x.setWidth 1 = y
  revert y; decide


theorem pres_cast_int_int :
  ∀ sz sg n, wt_int (cast_int_int sz sg n) sz sg := by
  intro sz sg n
  cases sz <;> cases sg <;> simp only [cast_int_int, wt_int]
  · exact sign_ext_widen' n 8 8 (by decide) (by decide) (by decide)
  · exact zero_ext_widen' n 8 8 (by decide) (by decide) (by decide)
  · exact sign_ext_widen' n 16 16 (by decide) (by decide) (by decide)
  · exact zero_ext_widen' n 16 16 (by decide) (by decide) (by decide)
  all_goals (split <;> first | exact .inl rfl | exact .inr rfl)

theorem wt_val_casted :
  ∀ v ty, val_casted v ty → wt_val v ty := by
  intro v ty h
  cases h with
  | val_casted_int hcast => exact wt_val_int (hcast ▸ pres_cast_int_int _ _ _)
  | val_casted_float => exact wt_val_float
  | val_casted_single => exact wt_val_single
  | val_casted_long => exact wt_val_long
  | val_casted_ptr_ptr => exact wt_val_pointer
  | val_casted_int_ptr hptr => exact wt_val_int_pointer hptr
  | val_casted_ptr_int hptr => exact wt_val_ptr_int hptr
  | val_casted_long_ptr hptr => exact wt_val_long_pointer hptr
  | val_casted_ptr_long hptr => exact wt_val_ptr_long hptr
  | val_casted_struct => exact wt_val_struct
  | val_casted_union => exact wt_val_union
  | val_casted_void => exact wt_val_void

theorem pres_sem_cast :
  ∀ m v2 ty2 v1 ty1, wt_val v1 ty1 → sem_cast v1 ty1 ty2 m = some v2 → wt_val v2 ty2 := by
  intro m v2 ty2 v1 ty1 _ H
  exact wt_val_casted _ _ (cast_val_is_casted _ _ _ _ _ H)

theorem pres_sem_binarith :
  ∀ (sem_int : signedness → I32 → I32 → Option Values.val)
    (sem_long : signedness → I64 → I64 → Option Values.val)
    (sem_float : CFloat → CFloat → Option Values.val)
    (sem_single : CFloat32 → CFloat32 → Option Values.val)
    v1 ty1 v2 ty2 m v ty msg,
    (∀ sg n1 n2,
     match sem_int sg n1 n2 with | none | some (.Vint _) | some .Vundef => True | _ => False) →
    (∀ sg n1 n2,
     match sem_long sg n1 n2 with | none | some (.Vlong _) | some .Vundef => True | _ => False) →
    (∀ n1 n2,
     match sem_float n1 n2 with | none | some (.Vfloat _) | some .Vundef => True | _ => False) →
    (∀ n1 n2,
     match sem_single n1 n2 with | none | some (.Vsingle _) | some .Vundef => True | _ => False) →
    sem_binarith sem_int sem_long sem_float sem_single v1 ty1 v2 ty2 m = some v →
    binarith_type ty1 ty2 msg = .OK ty →
    wt_val v ty := by
  intro sem_int sem_long sem_float sem_single v1 ty1 v2 ty2 m v ty msg H H0 H1 H2 H3 H4
  unfold sem_binarith at H3; unfold binarith_type at H4
  dsimp only at H3
  generalize classify_binarith ty1 ty2 = c at H3 H4
  cases hv1 : sem_cast v1 ty1 (Cop.binarith_type c) m with
  | none => rw [hv1] at H3; cases H3
  | some v1' =>
  cases hv2 : sem_cast v2 ty2 (Cop.binarith_type c) m with
  | none => rw [hv1, hv2] at H3; cases H3
  | some v2' =>
  rw [hv1, hv2] at H3
  cases c with
  | bin_case_i sg =>
      cases H4
      rcases v1' with _ | n1 | n1 | n1 | n1 | ⟨_, _⟩ <;>
      rcases v2' with _ | n2 | n2 | n2 | n2 | ⟨_, _⟩ <;> simp only at H3 <;> (try cases H3)
      have h := H sg n1 n2; rw [H3] at h
      cases v <;> simp at h <;> first | exact wt_val_undef | exact wt_val_int True.intro
  | bin_case_l sg =>
      cases H4
      rcases v1' with _ | n1 | n1 | n1 | n1 | ⟨_, _⟩ <;>
      rcases v2' with _ | n2 | n2 | n2 | n2 | ⟨_, _⟩ <;> simp only at H3 <;> (try cases H3)
      have h := H0 sg n1 n2; rw [H3] at h
      cases v <;> simp at h <;> first | exact wt_val_undef | exact wt_val_long
  | bin_case_f =>
      cases H4
      rcases v1' with _ | n1 | n1 | n1 | n1 | ⟨_, _⟩ <;>
      rcases v2' with _ | n2 | n2 | n2 | n2 | ⟨_, _⟩ <;> simp only at H3 <;> (try cases H3)
      have h := H1 n1 n2; rw [H3] at h
      cases v <;> simp at h <;> first | exact wt_val_undef | exact wt_val_float
  | bin_case_s =>
      cases H4
      rcases v1' with _ | n1 | n1 | n1 | n1 | ⟨_, _⟩ <;>
      rcases v2' with _ | n2 | n2 | n2 | n2 | ⟨_, _⟩ <;> simp only at H3 <;> (try cases H3)
      have h := H2 n1 n2; rw [H3] at h
      cases v <;> simp at h <;> first | exact wt_val_undef | exact wt_val_single
  | bin_default => cases H4

theorem pres_sem_binarith_int :
  ∀ (sem_int : signedness → I32 → I32 → Option Values.val)
    (sem_long : signedness → I64 → I64 → Option Values.val)
    v1 ty1 v2 ty2 m v ty msg,
    (∀ sg n1 n2,
     match sem_int sg n1 n2 with | none | some (.Vint _) | some .Vundef => True | _ => False) →
    (∀ sg n1 n2,
     match sem_long sg n1 n2 with | none | some (.Vlong _) | some .Vundef => True | _ => False) →
    sem_binarith sem_int sem_long (fun _ _ => none) (fun _ _ => none) v1 ty1 v2 ty2 m = some v →
    binarith_int_type ty1 ty2 msg = .OK ty →
    wt_val v ty := by
  intro sem_int sem_long v1 ty1 v2 ty2 m v ty msg H H0 H1 H2
  refine pres_sem_binarith sem_int sem_long _ _ v1 ty1 v2 ty2 m v ty msg H H0
    (fun _ _ => trivial) (fun _ _ => trivial) H1 ?_
  unfold binarith_int_type at H2; unfold binarith_type
  generalize classify_binarith ty1 ty2 = c at H2 ⊢
  cases c <;> first | exact H2 | cases H2

theorem pres_sem_shift :
  ∀ sem_int sem_long ty1 ty2 m ty v1 v2 v,
  shift_op_type ty1 ty2 m = .OK ty →
  sem_shift sem_int sem_long v1 ty1 v2 ty2 = some v →
  wt_val v ty := by
  intro sem_int sem_long ty1 ty2 m ty v1 v2 v H H0
  unfold shift_op_type at H; unfold sem_shift at H0
  generalize classify_shift ty1 ty2 = c at H H0
  cases c <;> cases H <;> simp only at H0 <;>
    (repeat' (first | (split at H0) | (cases H0))) <;>
    first | exact wt_val_int trivial | exact wt_val_long

-- Lean: `Val.of_bool b` is well typed at `int` (Rocq's local assertion `X`).
private theorem wt_val_of_bool (b : Bool) : wt_val (Values.Val.of_bool b) (Tint .I32 Signed noattr) := by
  cases b <;> exact wt_val_int trivial

-- Lean: the results of `sem_binarith` come from its argument functions.
private theorem sem_binarith_inv {P : Values.val → Prop}
    {sem_int : signedness → I32 → I32 → Option Values.val}
    {sem_long : signedness → I64 → I64 → Option Values.val}
    {sem_float : CFloat → CFloat → Option Values.val}
    {sem_single : CFloat32 → CFloat32 → Option Values.val} {v1 ty1 v2 ty2 m v}
    (hi : ∀ sg n1 n2 v, sem_int sg n1 n2 = some v → P v)
    (hl : ∀ sg n1 n2 v, sem_long sg n1 n2 = some v → P v)
    (hf : ∀ n1 n2 v, sem_float n1 n2 = some v → P v)
    (hs : ∀ n1 n2 v, sem_single n1 n2 = some v → P v)
    (H : sem_binarith sem_int sem_long sem_float sem_single v1 ty1 v2 ty2 m = some v) : P v := by
  unfold sem_binarith at H
  dsimp only at H
  generalize classify_binarith ty1 ty2 = c at H
  cases hv1 : sem_cast v1 ty1 (Cop.binarith_type c) m with
  | none => rw [hv1] at H; cases H
  | some v1' =>
  cases hv2 : sem_cast v2 ty2 (Cop.binarith_type c) m with
  | none => rw [hv1, hv2] at H; cases H
  | some v2' =>
  rw [hv1, hv2] at H
  cases c <;> simp only at H <;> (try cases H) <;>
  rcases v1' with _ | n1 | n1 | n1 | n1 | ⟨_, _⟩ <;>
  rcases v2' with _ | n2 | n2 | n2 | n2 | ⟨_, _⟩ <;> simp only at H <;> (try cases H) <;>
  first | exact hi _ _ _ _ H | exact hl _ _ _ _ H | exact hf _ _ _ H | exact hs _ _ _ H

theorem pres_sem_cmp :
  ∀ ty1 ty2 msg ty c v1 v2 m v,
  comparison_type ty1 ty2 msg = .OK ty →
  sem_cmp c v1 ty1 v2 ty2 m = some v →
  wt_val v ty := by
  intro ty1 ty2 msg ty c v1 v2 m v H H0
  have Y : ∀ ob, option_map Values.Val.of_bool ob = some v → wt_val v (Tint .I32 Signed noattr) := by
    intro ob EQ; cases ob <;> cases EQ; exact wt_val_of_bool _
  have hty : ty = Tint .I32 Signed noattr := by
    unfold comparison_type at H
    split at H
    · split at H <;> cases H; rfl
    · cases H; rfl
  subst hty
  have Z : ∀ v1 v2, cmp_ptr m c v1 v2 = some v → wt_val v (Tint .I32 Signed noattr) := by
    intro v1 v2 EQ; unfold cmp_ptr at EQ; exact Y _ EQ
  unfold sem_cmp at H0
  split at H0
  · exact Z _ _ H0
  all_goals first
    | (split at H0 <;> (try split at H0) <;> first | exact Z _ _ H0 | cases H0)
    | (refine sem_binarith_inv (P := fun v => wt_val v (Tint .I32 Signed noattr)) ?_ ?_ ?_ ?_ H0 <;>
        intros <;> rename_i h <;> cases h <;> exact wt_val_of_bool _)

-- Lean: closes the goals `wt_val (constructor ...) ty` of the proofs below (Rocq: `auto with ty`).
local macro "wt_fin" : tactic => `(tactic| first
  | exact wt_val_undef | exact wt_val_int True.intro | exact wt_val_long | exact wt_val_float
  | exact wt_val_single | exact wt_val_pointer | exact wt_val_long_pointer rfl
  | exact wt_val_ptr_long rfl)

-- Lean: the integer results of `sem_div`/`sem_mod` are well shaped (stated once: Lean's `split`
-- on this nested match over `val` times out).
private theorem int_res_ok {c : Prop} {_ : Decidable c} {w : I32} :
    match (if c then none else some (Values.Vint w)) with
    | none => True | some (Values.Vint _) => True | some Values.Vundef => True | _ => False := by
  by_cases h : c
  · rw [if_pos h]; exact True.intro
  · rw [if_neg h]; exact True.intro

-- Lean: as `int_res_ok`, for the 64-bit results.
private theorem long_res_ok {c : Prop} {_ : Decidable c} {w : I64} :
    match (if c then none else some (Values.Vlong w)) with
    | none => True | some (Values.Vlong _) => True | some Values.Vundef => True | _ => False := by
  by_cases h : c
  · rw [if_pos h]; exact True.intro
  · rw [if_neg h]; exact True.intro

theorem pres_sem_binop :
  ∀ ce op ty1 ty2 ty v1 v2 v m,
  type_binop op ty1 ty2 = .OK ty →
  sem_binary_operation ce op v1 ty1 v2 ty2 m = some v →
  wt_val v1 ty1 → wt_val v2 ty2 →
  wt_val v ty := by
  intro ce op ty1 ty2 ty v1 v2 v m TY SEM WT1 WT2
  cases op <;> simp only [type_binop] at TY <;> simp only [sem_binary_operation] at SEM
  · -- add
    unfold sem_add at SEM
    split at SEM <;> rename_i hc <;> rw [hc] at TY <;> simp only at TY
    rotate_left 4
    · exact pres_sem_binarith _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ _ => trivial) (fun _ _ => trivial) SEM TY
    all_goals
      cases TY
      simp only [sem_add_ptr_int, sem_add_ptr_long, Archi.ptr64, ↓reduceIte] at SEM
      split at SEM <;> cases SEM <;> wt_fin
  · -- sub
    unfold sem_sub at SEM
    split at SEM <;> rename_i hc <;> rw [hc] at TY <;> simp only at TY
    rotate_left 3
    · exact pres_sem_binarith _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ _ => trivial) (fun _ _ => trivial) SEM TY
    all_goals
      cases TY
      try simp only [Archi.ptr64, ↓reduceIte] at SEM
      split at SEM <;> (repeat' (first | split at SEM | cases SEM)) <;>
        (try simp only [ptrdiff_t, Values.Vptrofs, Archi.ptr64, ↓reduceIte]) <;> wt_fin
  · -- mul
    exact pres_sem_binarith _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ _ => trivial) (fun _ _ => trivial) SEM TY
  · -- div
    unfold sem_div at SEM
    refine pres_sem_binarith _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ SEM TY
    case refine_3 => intro _ _; exact True.intro
    case refine_4 => intro _ _; exact True.intro
    all_goals intro sg n1 n2; cases sg <;> dsimp only <;>
      first | exact int_res_ok | exact long_res_ok
  · -- mod
    unfold sem_mod at SEM
    refine pres_sem_binarith_int _ _ _ _ _ _ _ _ _ _ ?_ ?_ SEM TY
    all_goals intro sg n1 n2; cases sg <;> dsimp only <;>
      first | exact int_res_ok | exact long_res_ok
  · -- and
    exact pres_sem_binarith_int _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) SEM TY
  · -- or
    exact pres_sem_binarith_int _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) SEM TY
  · -- xor
    exact pres_sem_binarith_int _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) SEM TY
  · -- shl
    exact pres_sem_shift _ _ _ _ _ _ _ _ _ TY SEM
  · -- shr
    exact pres_sem_shift _ _ _ _ _ _ _ _ _ TY SEM
  /- comparisons -/
  all_goals exact pres_sem_cmp _ _ _ _ _ _ _ _ _ TY SEM

theorem pres_sem_unop :
  ∀ op ty1 ty v1 m v,
  type_unop op ty1 = .OK ty →
  sem_unary_operation op v1 ty1 m = some v →
  wt_val v1 ty1 →
  wt_val v ty := by
  intro op ty1 ty v1 m v TY SEM WT1
  cases op <;> simp only [type_unop] at TY <;> simp only [sem_unary_operation] at SEM
  · -- notbool
    unfold sem_notbool at SEM
    have A : ty = Tint .I32 Signed noattr := by split at TY <;> cases TY; rfl
    subst A
    cases hb : bool_val v1 ty1 m <;> rw [hb] at SEM <;> cases SEM
    exact wt_val_of_bool _
  · -- notint
    unfold sem_notint at SEM
    split at SEM <;> rename_i hc <;> rw [hc] at TY <;> cases TY <;>
      split at SEM <;> cases SEM <;> wt_fin
  · -- neg
    unfold sem_neg at SEM
    split at SEM <;> rename_i hc <;> rw [hc] at TY <;> cases TY <;>
      split at SEM <;> cases SEM <;> wt_fin
  · -- absfloat
    unfold sem_absfloat at SEM
    split at SEM <;> rename_i hc <;> rw [hc] at TY <;> cases TY <;>
      split at SEM <;> cases SEM <;> wt_fin

-- Lean: `normalize`d booleans are well typed at `_Bool`.
private theorem wt_val_normBool (x : I32) (sg : signedness) (a : attr) :
    wt_val (Values.Val.norm_bool (.Vint x)) (Tint IBool sg a) := by
  unfold Values.Val.norm_bool
  split
  · rename_i h
    apply wt_val_int
    simp only [Values.Val.is_bool, Values.Vtrue, Values.Vfalse, Bool.or_eq_true] at h
    rcases h with h | h <;> cases (of_decide_eq_true h)
    · exact .inr rfl
    · exact .inl rfl
  · exact wt_val_undef

-- Lean: closes `wt_val (Vint (ext n)) (Tint sz sg a)` for the small integer types.
local macro "wt_ext" : tactic => `(tactic| first
  | exact wt_val_normBool _ _ _
  | (apply wt_val_int; simp only [wt_int]; with_reducible first
      | exact sign_ext_widen' _ 8 8 (by decide) (by decide) (by decide)
      | exact zero_ext_widen' _ 8 8 (by decide) (by decide) (by decide)
      | exact sign_ext_widen' _ 16 16 (by decide) (by decide) (by decide)
      | exact zero_ext_widen' _ 16 16 (by decide) (by decide) (by decide)))

theorem wt_load_result :
  ∀ ty chunk v,
  access_mode ty = By_value chunk →
  wt_val (Values.Val.load_result chunk v) ty := by
  intro ty chunk v AC
  rcases ty with _ | ⟨_ | _ | _ | _, _ | _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> simp only [access_mode] at AC <;> cases AC <;>
    cases v <;> simp only [Values.Val.load_result, AST.Mptr, Archi.ptr64, ↓reduceIte] <;>
    first | wt_ext | wt_fin

theorem wt_decode_val :
  ∀ ty chunk vl,
  access_mode ty = By_value chunk →
  wt_val (Memdata.decode_val chunk vl) ty := by
  intro ty chunk vl ACC
  have LR : ∀ v, wt_val (Values.Val.load_result chunk v) ty := fun v => wt_load_result ty chunk v ACC
  rcases ty with _ | ⟨_ | _ | _ | _, _ | _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> simp only [access_mode] at ACC <;> cases ACC <;>
    unfold Memdata.decode_val <;> split <;>
    simp only [AST.Mptr, Archi.ptr64, ↓reduceIte] at LR ⊢ <;>
    first | wt_ext | wt_fin | exact LR _

theorem wt_bitfield_normalize : ∀ sz sg width sg1 n,
  0 < width ∧ width ≤ bitsize_intsize sz →
  sg1 = (if width < bitsize_intsize sz then Signed else sg) →
  wt_int (bitfield_normalize sz sg width n) sz sg1 := by
  intro sz sg width sg1 n H H0
  by_cases hw : width < bitsize_intsize sz
  · rw [if_pos hw] at H0; subst H0
    cases sz <;> simp only [bitsize_intsize] at H hw
    · cases sg
      · exact sign_ext_widen' _ _ _ H.1 H.2 (by decide)
      · exact sign_zero_ext_widen' _ _ _ H.1 hw (by decide)
    · cases sg
      · exact sign_ext_widen' _ _ _ H.1 H.2 (by decide)
      · exact sign_zero_ext_widen' _ _ _ H.1 hw (by decide)
    · exact True.intro
    · omega
  · rw [if_neg hw] at H0; subst H0
    cases sz <;> simp only [bitsize_intsize] at H hw
    · cases sg1
      · exact sign_ext_widen' _ _ _ H.1 H.2 (by decide)
      · exact zero_ext_widen' _ _ _ H.1 H.2 (by decide)
    · cases sg1
      · exact sign_ext_widen' _ _ _ H.1 H.2 (by decide)
      · exact zero_ext_widen' _ _ _ H.1 H.2 (by decide)
    · exact True.intro
    · have : width = 1 := by omega
      subst this
      exact zero_ext_1_cases n

theorem wt_deref_loc :
  ∀ ge ty m b ofs bf t v,
  deref_loc ge ty m b ofs bf t v →
  wt_val v ty := by
  intro ge ty m b ofs bf t v H
  cases H with
  | deref_loc_value chunk v h1 _ h3 =>
      /- by value, non volatile -/
      simp only [Mem.loadv, Mem.load] at h3
      split at h3 <;> cases h3
      exact wt_decode_val _ _ _ h1
  | deref_loc_volatile chunk t v h1 _ h3 =>
      /- by value, volatile -/
      cases h3 with
      | volatile_load_vol => exact wt_load_result _ _ _ h1
      | volatile_load_nonvol _ _ h =>
          simp only [Mem.load] at h
          split at h <;> cases h
          exact wt_decode_val _ _ _ h1
  | deref_loc_reference h =>
      /- by reference -/
      rcases ty with _ | ⟨_ | _ | _ | _, _ | _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> simp only [access_mode] at h <;> (try cases h) <;>
        first | exact wt_val_array | exact wt_val_function
  | deref_loc_copy h =>
      /- by copy -/
      rcases ty with _ | ⟨_ | _ | _ | _, _ | _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> simp only [access_mode] at h <;> (try cases h) <;>
        first | exact wt_val_struct | exact wt_val_union
  | deref_loc_bitfield sz sg pos width v h =>
      /- bitfield -/
      cases h with
      | load_bitfield_intro sz sg1 attr sg pos width m addr c _ hw _ h5 _ =>
          exact wt_val_int (wt_bitfield_normalize sz sg width sg1 _ hw h5)

theorem wt_assign_loc :
  ∀ ge ty m b ofs bf v t m' v',
  assign_loc ge ty m b ofs bf v t m' v' →
  wt_val v ty → wt_val v' ty := by
  intro ge ty m b ofs bf v t m' v' H W
  cases H with
  | assign_loc_bitfield sz sg pos width v m' v' h =>
      cases h with
      | store_bitfield_intro sz sg1 attr sg pos width m addr c n m' _ hw _ h5 _ _ =>
          exact wt_val_int (wt_bitfield_normalize sz sg width sg1 _ hw h5)
  | _ => exact W

theorem wt_cast_self :
  ∀ t1 t2, wt_cast t1 t2 → wt_cast t2 t2 := by
  unfold wt_cast; intro t1 t2 H
  rcases t2 with _ | ⟨_ | _ | _ | _, _ | _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  first | (intro hc; cases hc; done) | (rcases t1 with _ | ⟨_ | _ | _ | _, _ | _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> exact absurd rfl H)

theorem binarith_type_int32s :
  ∀ ty1 msg ty2,
  binarith_type ty1 type_int32s msg = .OK ty2 →
  ty2 = incrdecr_type ty1 := by
  intro ty1 msg ty2 H
  rcases ty1 with _ | ⟨_ | _ | _ | _, _ | _, _⟩ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> cases H <;> rfl

theorem type_add_int32s :
  ∀ ty1 ty2,
  type_binop .Oadd ty1 type_int32s = .OK ty2 →
  ty2 = incrdecr_type ty1 := by
  intro ty1 ty2 H
  rcases ty1 with _ | ⟨_ | _ | _ | _, _ | _, _⟩ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> cases H <;> rfl

theorem type_sub_int32s :
  ∀ ty1 ty2,
  type_binop .Osub ty1 type_int32s = .OK ty2 →
  ty2 = incrdecr_type ty1 := by
  intro ty1 ty2 H
  rcases ty1 with _ | ⟨_ | _ | _ | _, _ | _, _⟩ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> cases H <;> rfl

theorem has_rettype_wt_val :
  ∀ v ty,
  Values.Val.has_rettype v (rettype_of_type ty) → wt_val v ty := by
  intro v ty H
  rcases ty with _ | ⟨_ | _ | _ | _, _ | _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    cases v <;> simp [rettype_of_type, Values.Val.has_rettype, Archi.ptr64] at H <;>
    first
      | wt_fin | exact wt_val_void | exact wt_val_array | exact wt_val_function
      | exact wt_val_struct | exact wt_val_union
      | exact wt_val_int H.symm
      | (apply wt_val_int; rcases H with H | H <;> subst H <;> first | exact .inl rfl | exact .inr rfl)

-- Lean: values well typed at `_Bool` are well typed at `int` (the `subtype` goals of `wt_rred`).
private theorem subtype_bool_int : subtype type_bool (Tint .I32 Signed noattr) := by
  intro v h; cases h with
  | wt_val_int _ => exact wt_val_int True.intro
  | wt_val_undef => exact wt_val_undef

-- Lean: `__builtin_sel` at the type of `ty` is the standard builtin `BI_select` (Rocq: `LK`).
private theorem lookup_builtin_sel (ty : type) :
    let T := typ_of_type ty
    let X := AST.inj_type T
    let sg := AST.signature.mk' [.Xint, X, X] X
    Builtins.lookup_builtin_function "__builtin_sel" sg = some (.BI_standard (.BI_select T)) := by
  rcases ty with _ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rfl

-- Lean: a value casted to `ty` is unchanged by `Val.normalize` at `typ_of_type ty` (Rocq:
-- `Val.normalize_idem` and `val_casted_has_type`), and is well typed.
private theorem wt_val_normalize_casted {v : Values.val} {ty : type}
    (h : val_casted v ty) : wt_val (Values.Val.normalize v (typ_of_type ty)) ty := by
  cases h <;> simp only [Values.Val.normalize, typ_of_type, AST.Tptr, Archi.ptr64, ↓reduceIte] <;>
    first
      | wt_fin | exact wt_val_void | exact wt_val_struct | exact wt_val_union
      | exact wt_val_casted _ _ (val_casted_int ‹_›)

theorem wt_rred :
  ∀ {S : ExtSpec} (ge : genv) tenv a m t a' m',
  rred ge S a m t a' m' → wt_rvalue ge tenv a → wt_rvalue ge tenv a' := by
  intro S ge tenv a m t a' m' H WT
  cases H with
  | red_rvalof b ofs bf ty m t v h =>
      /- valof -/
      cases WT with | wt_Evalof _ => exact wt_Eval (wt_deref_loc _ _ _ _ _ _ _ _ h)
  | red_addrof =>
      /- addrof -/
      cases WT with | wt_Eaddrof _ => exact wt_Eval wt_val_pointer
  | red_unop op v1 ty1 ty m v h =>
      /- unop -/
      cases WT with
      | wt_Eunop h1 h2 =>
          cases h1 with | wt_Eval h1 => exact wt_Eval (pres_sem_unop _ _ _ _ _ _ h2 h h1)
  | red_binop op v1 ty1 v2 ty2 ty m v h =>
      /- binop -/
      cases WT with
      | wt_Ebinop h1 h2 h3 =>
          cases h1 with
          | wt_Eval h1 => cases h2 with
            | wt_Eval h2 => exact wt_Eval (pres_sem_binop _ _ _ _ _ _ _ _ _ h3 h h1 h2)
  | red_cast ty v1 ty1 m v h =>
      /- cast -/
      cases WT with
      | wt_Ecast h1 _ => cases h1 with
        | wt_Eval h1 => exact wt_Eval (pres_sem_cast _ _ _ _ _ h1 h)
  | red_seqand_true =>
      /- sequand true -/
      cases WT with
      | wt_Eseqand _ h2 _ h4 => exact wt_Eparen h2 (wt_bool_cast _ h4) subtype_bool_int
  | red_seqand_false =>
      /- sequand false -/
      cases WT with | wt_Eseqand => exact wt_Eval (wt_val_int True.intro)
  | red_seqor_true =>
      /- seqor true -/
      cases WT with | wt_Eseqor => exact wt_Eval (wt_val_int True.intro)
  | red_seqor_false =>
      /- seqor false -/
      cases WT with
      | wt_Eseqor _ h2 _ h4 => exact wt_Eparen h2 (wt_bool_cast _ h4) subtype_bool_int
  | red_condition v1 ty1 r1 r2 ty b m h =>
      /- condition -/
      cases WT with
      | wt_Econdition _ h2 h3 _ h5 h6 =>
          cases b
          · exact wt_Eparen h3 h6 (fun _ h => h)
          · exact wt_Eparen h2 h5 (fun _ h => h)
  | red_sizeof =>
      /- sizeof -/
      cases WT with | wt_Esizeof => exact wt_Eval wt_val_long
  | red_alignof =>
      /- alignof -/
      cases WT with | wt_Ealignof => exact wt_Eval wt_val_long
  | red_assign b ofs ty1 bf v2 ty2 m v t m' v' h1 h2 =>
      /- assign -/
      cases WT with
      | wt_Eassign _ w2 _ =>
          cases w2 with
          | wt_Eval w2 =>
              exact wt_Eval (wt_assign_loc _ _ _ _ _ _ _ _ _ _ h2 (pres_sem_cast _ _ _ _ _ w2 h1))
  | red_assignop op b ofs ty1 bf v2 ty2 tyres m t v1 h =>
      /- assignop -/
      cases WT with
      | wt_Eassignop w1 w2 w3 w4 =>
          exact wt_Eassign wt_Eloc (wt_Ebinop (wt_Eval (wt_deref_loc _ _ _ _ _ _ _ _ h)) w2 w3) w4
  | red_postincr id b ofs ty bf m t v1 op h hop =>
      /- postincr -/
      cases WT with
      | wt_Epostincr w1 w2 w3 =>
          have WTV1 := wt_deref_loc _ _ _ _ _ _ _ _ h
          refine wt_Ecomma (wt_Eassign wt_Eloc
            (wt_Ebinop (wt_Eval WTV1) (wt_Eval (wt_val_int True.intro)) ?_) w3) (wt_Eval WTV1)
          subst hop
          cases id
          · have h' := type_add_int32s _ _ w2; subst h'; exact w2
          · have h' := type_sub_int32s _ _ w2; subst h'; exact w2
  | red_comma v ty1 r2 ty m h =>
      /- comma -/
      cases WT with | wt_Ecomma _ w2 => exact w2
  | red_paren v1 ty1 ty2 ty m v h =>
      /- paren -/
      cases WT with
      | wt_Eparen w1 _ w3 =>
          cases w1 with | wt_Eval w1 => exact wt_Eval (w3 _ (pres_sem_cast _ _ _ _ _ w1 h))
  | red_builtin ef tyargs el ty m vargs t vres m' h1 h2 =>
      /- builtin -/
      cases WT with
      | wt_Ebuiltin _ _ w3 =>
          rcases w3 with ⟨A, _⟩ | ⟨A, B⟩
          · subst A; exact wt_Eval wt_val_void
          · simp only at B
            subst A B
            have LK := lookup_builtin_sel ty
            simp only at LK
            simp only [Events.external_call, Events.builtin_or_external_sem, LK] at h2
            cases h2 with
            | known_builtin_sem_intro _ _ hsem =>
                cases h1 with
                | cast_args_cons _ _ _ _ _ c _ hc h1 =>
                    cases h1 with
                    | cast_args_cons _ _ _ _ _ x _ hx h1 =>
                        cases h1 with
                        | cast_args_cons _ _ _ _ _ y _ hy h1 =>
                            cases h1
                            have A := cast_val_is_casted _ _ _ _ _ hc
                            cases A with
                            | val_casted_int _ =>
                                simp only [Builtins.builtin_function_sem, Builtins0.standard_builtin_sem] at hsem
                                cases hsem
                                apply wt_Eval
                                split
                                · exact wt_val_normalize_casted (cast_val_is_casted _ _ _ _ _ hy)
                                · exact wt_val_normalize_casted (cast_val_is_casted _ _ _ _ _ hx)

theorem wt_lred :
  ∀ tenv (ge : genv) e a m a' m',
  lred ge e a m a' m' → wt_lvalue ge tenv a → wt_lvalue ge tenv a' := by
  intro tenv ge e a m a' m' H _
  cases H <;> exact wt_Eloc

theorem rred_same_type :
  ∀ {S : ExtSpec} (ge : genv) a m t a' m',
  rred ge S a m t a' m' → typeof a' = typeof a := by
  intro S ge a m t a' m' H
  cases H <;> first | rfl | assumption

theorem lred_same_type :
  ∀ (ge : genv) e a m a' m',
  lred ge e a m a' m' → typeof a' = typeof a := by
  intro ge e a m a' m' H
  cases H <;> rfl


section WT_CONTEXT

variable (cenv : composite_env)
variable (tenv : typenv)
variable (a a' : expr)
variable (SAMETY : typeof a' = typeof a)

mutual

theorem wt_subexpr (from_ : kind) :
  ∀ to C,
  context from_ to C →
  wt_expr_kind cenv tenv to (C a) →
  wt_expr_kind cenv tenv from_ a
  | _, _, .ctx_top _, WT => WT
  | _, _, .ctx_deref _ _ _ H, WT => by
      cases WT with | wt_Ederef h _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_field _ _ _ _ H, WT => by
      cases WT with | wt_Efield h _ _ _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_rvalof _ _ _ H, WT => by
      cases WT with | wt_Evalof h => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_addrof _ _ _ H, WT => by
      cases WT with | wt_Eaddrof h => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_unop _ _ _ _ H, WT => by
      cases WT with | wt_Eunop h _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_binop_left _ _ _ _ _ H, WT => by
      cases WT with | wt_Ebinop h _ _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_binop_right _ _ _ _ _ H, WT => by
      cases WT with | wt_Ebinop _ h _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_cast _ _ _ H, WT => by
      cases WT with | wt_Ecast h _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_seqand _ _ _ _ H, WT => by
      cases WT with | wt_Eseqand h _ _ _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_seqor _ _ _ _ H, WT => by
      cases WT with | wt_Eseqor h _ _ _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_condition _ _ _ _ _ H, WT => by
      cases WT with | wt_Econdition h _ _ _ _ _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_assign_left _ _ _ _ H, WT => by
      cases WT with | wt_Eassign h _ _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_assign_right _ _ _ _ H, WT => by
      cases WT with | wt_Eassign _ h _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_assignop_left _ _ _ _ _ _ H, WT => by
      cases WT with | wt_Eassignop h _ _ _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_assignop_right _ _ _ _ _ _ H, WT => by
      cases WT with | wt_Eassignop _ h _ _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_postincr _ _ _ _ H, WT => by
      cases WT with | wt_Epostincr h _ _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_call_left _ _ _ _ H, WT => by
      cases WT with | wt_Ecall h _ _ _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_call_right _ _ _ _ H, WT => by
      cases WT with | wt_Ecall _ h _ _ => exact wt_subexprlist _ _ H h
  | _, _, .ctx_builtin _ _ _ _ _ H, WT => by
      cases WT with | wt_Ebuiltin h _ _ => exact wt_subexprlist _ _ H h
  | _, _, .ctx_comma _ _ _ _ H, WT => by
      cases WT with | wt_Ecomma h _ => exact wt_subexpr _ _ _ H h
  | _, _, .ctx_paren _ _ _ _ H, WT => by
      cases WT with | wt_Eparen h _ _ => exact wt_subexpr _ _ _ H h

theorem wt_subexprlist (from_ : kind) :
  ∀ C,
  contextlist from_ C →
  wt_exprlist cenv tenv (C a) →
  wt_expr_kind cenv tenv from_ a
  | _, .ctx_list_head _ _ _ H, WT => by
      cases WT with | wt_Econs h _ => exact wt_subexpr _ _ _ H h
  | _, .ctx_list_tail _ _ _ H, WT => by
      cases WT with | wt_Econs _ h => exact wt_subexprlist _ _ H h

end

include SAMETY in
theorem typeof_context :
  ∀ from_ to C, context from_ to C → typeof (C a') = typeof (C a) := by
  intro from_ to C H
  cases H <;> first | exact SAMETY | rfl

include SAMETY in
theorem wt_arguments_context (k : kind) :
  ∀ C, contextlist k C →
  ∀ tyl, wt_arguments (C a) tyl → wt_arguments (C a') tyl
  | _, .ctx_list_head _ _ _ H, tyl, W => by
      cases W with
      | wt_arg_cons h1 h2 =>
          exact wt_arg_cons (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h1) h2
      | wt_arg_extra h => exact wt_arg_extra h
  | _, .ctx_list_tail _ _ _ H, tyl, W => by
      cases W with
      | wt_arg_cons h1 h2 => exact wt_arg_cons h1 (wt_arguments_context _ _ H _ h2)
      | wt_arg_extra h => exact wt_arg_extra h

include SAMETY in
set_option linter.unusedSectionVars false in
mutual

theorem wt_context (from_ : kind) :
  ∀ to C,
  context from_ to C →
  wt_expr_kind cenv tenv to (C a) →
  wt_expr_kind cenv tenv from_ a' →
  wt_expr_kind cenv tenv to (C a')
  | _, _, .ctx_top _, _, BASE => BASE
  | _, _, .ctx_deref _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Ederef h1 h2 =>
          exact wt_Ederef (wt_context _ _ _ H h1 BASE)
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h2)
  | _, _, .ctx_field _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Efield h1 h2 h3 h4 =>
          exact wt_Efield (wt_context _ _ _ H h1 BASE)
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h2) h3 h4
  | _, _, .ctx_rvalof _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Evalof h1 =>
          rw [← typeof_context a a' SAMETY _ _ _ H]
          exact wt_Evalof (wt_context _ _ _ H h1 BASE)
  | _, _, .ctx_addrof _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Eaddrof h1 =>
          rw [← typeof_context a a' SAMETY _ _ _ H]
          exact wt_Eaddrof (wt_context _ _ _ H h1 BASE)
  | _, _, .ctx_unop _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Eunop h1 h2 =>
          exact wt_Eunop (wt_context _ _ _ H h1 BASE)
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h2)
  | _, _, .ctx_binop_left _ _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Ebinop h1 h2 h3 =>
          exact wt_Ebinop (wt_context _ _ _ H h1 BASE) h2
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h3)
  | _, _, .ctx_binop_right _ _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Ebinop h1 h2 h3 =>
          exact wt_Ebinop h1 (wt_context _ _ _ H h2 BASE)
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h3)
  | _, _, .ctx_cast _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Ecast h1 h2 =>
          exact wt_Ecast (wt_context _ _ _ H h1 BASE)
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h2)
  | _, _, .ctx_seqand _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Eseqand h1 h2 h3 h4 =>
          exact wt_Eseqand (wt_context _ _ _ H h1 BASE) h2
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h3) h4
  | _, _, .ctx_seqor _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Eseqor h1 h2 h3 h4 =>
          exact wt_Eseqor (wt_context _ _ _ H h1 BASE) h2
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h3) h4
  | _, _, .ctx_condition _ _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Econdition h1 h2 h3 h4 h5 h6 =>
          exact wt_Econdition (wt_context _ _ _ H h1 BASE) h2 h3
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h4) h5 h6
  | _, _, .ctx_assign_left _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Eassign h1 h2 h3 =>
          rw [← typeof_context a a' SAMETY _ _ _ H]
          exact wt_Eassign (wt_context _ _ _ H h1 BASE) h2
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h3)
  | _, _, .ctx_assign_right _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Eassign h1 h2 h3 =>
          exact wt_Eassign h1 (wt_context _ _ _ H h2 BASE)
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h3)
  | _, _, .ctx_assignop_left _ _ _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Eassignop h1 h2 h3 h4 =>
          rw [← typeof_context a a' SAMETY _ _ _ H]
          exact wt_Eassignop (wt_context _ _ _ H h1 BASE) h2
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h3)
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h4)
  | _, _, .ctx_assignop_right _ _ _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Eassignop h1 h2 h3 h4 =>
          exact wt_Eassignop h1 (wt_context _ _ _ H h2 BASE)
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h3) h4
  | _, _, .ctx_postincr _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Epostincr h1 h2 h3 =>
          rw [← typeof_context a a' SAMETY _ _ _ H]
          exact wt_Epostincr (wt_context _ _ _ H h1 BASE)
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h2)
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h3)
  | _, _, .ctx_call_left _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Ecall h1 h2 h3 h4 =>
          exact wt_Ecall (wt_context _ _ _ H h1 BASE) h2
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h3) h4
  | _, _, .ctx_call_right _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Ecall h1 h2 h3 h4 =>
          exact wt_Ecall h1 (wt_contextlist _ _ H h2 BASE) h3
            (wt_arguments_context a a' SAMETY _ _ H _ h4)
  | _, _, .ctx_builtin _ _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Ebuiltin h1 h2 h3 =>
          exact wt_Ebuiltin (wt_contextlist _ _ H h1 BASE)
            (wt_arguments_context a a' SAMETY _ _ H _ h2) h3
  | _, _, .ctx_comma _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Ecomma h1 h2 => exact wt_Ecomma (wt_context _ _ _ H h1 BASE) h2
  | _, _, .ctx_paren _ _ _ _ H, WT, BASE => by
      cases WT with
      | wt_Eparen h1 h2 h3 =>
          exact wt_Eparen (wt_context _ _ _ H h1 BASE)
            (by rw [typeof_context a a' SAMETY _ _ _ H]; exact h2) h3

theorem wt_contextlist (from_ : kind) :
  ∀ C,
  contextlist from_ C →
  wt_exprlist cenv tenv (C a) →
  wt_expr_kind cenv tenv from_ a' →
  wt_exprlist cenv tenv (C a')
  | _, .ctx_list_head _ _ _ H, WT, BASE => by
      cases WT with | wt_Econs h1 h2 => exact wt_Econs (wt_context _ _ _ H h1 BASE) h2
  | _, .ctx_list_tail _ _ _ H, WT, BASE => by
      cases WT with | wt_Econs h1 h2 => exact wt_Econs h1 (wt_contextlist _ _ H h2 BASE)

end

end WT_CONTEXT

section WT_SWITCH

-- Lean: Rocq's local assertion `A` of `wt_select_switch` (a recursion over `sl`).
private theorem wt_select_switch_default {ce e rt} :
    ∀ sl, wt_lblstmts ce e rt sl → wt_lblstmts ce e rt (select_switch_default sl)
  | LSnil, _ => wt_LSnil
  | LScons none _ _, H => H
  | LScons (some _) _ sl, H => by
      cases H with | wt_LScons _ h2 => exact wt_select_switch_default sl h2
termination_by sl => sizeOf sl

-- Lean: Rocq's local assertion `B` of `wt_select_switch` (a recursion over `sl`).
private theorem wt_select_switch_case {ce e rt} (n : Int) :
    ∀ sl sl', wt_lblstmts ce e rt sl → select_switch_case n sl = some sl' →
      wt_lblstmts ce e rt sl'
  | LSnil, _, _, h => by cases h
  | LScons none _ sl, sl', H, h => by
      cases H with | wt_LScons _ h2 => exact wt_select_switch_case n sl sl' h2 h
  | LScons (some z) s sl, sl', H, h => by
      cases H with
      | wt_LScons h1 h2 =>
          simp only [select_switch_case] at h
          split at h
          · cases h; exact wt_LScons h1 h2
          · exact wt_select_switch_case n sl sl' h2 h
termination_by sl => sizeOf sl

theorem wt_select_switch :
  ∀ n ce e rt sl,
  wt_lblstmts ce e rt sl → wt_lblstmts ce e rt (select_switch n sl) := by
  intro n ce e rt sl H
  unfold select_switch
  cases hc : select_switch_case n sl with
  | none => exact wt_select_switch_default sl H
  | some sl' => exact wt_select_switch_case n sl sl' H hc

theorem wt_seq_of_ls :
  ∀ ce e rt sl,
  wt_lblstmts ce e rt sl → wt_stmt ce e rt (seq_of_labeled_statement sl)
  | _, _, _, LSnil, _ => wt_Sskip
  | ce, e, rt, LScons _ _ sl, H => by
      cases H with | wt_LScons h1 h2 => exact wt_Ssequence h1 (wt_seq_of_ls ce e rt sl h2)
termination_by _ _ _ sl => sizeOf sl

end WT_SWITCH

section PRESERVATION

variable (prog : program)
variable (WTPROG : wt_program prog)
local notation "ge" => globalenv prog
local notation "gtenv" => bind_globdef PTree.empty prog.prog_defs
/- Lean: the external-call semantics of `Csem` (the Rocq `Parameter`s of `Events.v`) and its
properties (Rocq: `external_functions_properties`, `inline_assembly_properties`). -/
variable (es : ExtSpec) (hes : es.Properties)

mutual

inductive wt_expr_cont : typenv → function → cont → Prop where
  | wt_Kdo {te f k} :
      wt_stmt_cont te f k →
      wt_expr_cont te f (Kdo k)
  | wt_Kifthenelse {te f s1 s2 k} :
      wt_stmt_cont te f k →
      wt_stmt ge te f.fn_return s1 → wt_stmt ge te f.fn_return s2 →
      wt_expr_cont te f (Kifthenelse s1 s2 k)
  | wt_Kwhile1 {te f r s k} :
      wt_stmt_cont te f k →
      wt_rvalue ge te r → wt_stmt ge te f.fn_return s → wt_bool (typeof r) →
      wt_expr_cont te f (Kwhile1 r s k)
  | wt_Kdowhile2 {te f r s k} :
      wt_stmt_cont te f k →
      wt_rvalue ge te r → wt_stmt ge te f.fn_return s → wt_bool (typeof r) →
      wt_expr_cont te f (Kdowhile2 r s k)
  | wt_Kfor2 {te f r s2 s3 k} :
      wt_stmt_cont te f k →
      wt_rvalue ge te r → wt_stmt ge te f.fn_return s2 → wt_stmt ge te f.fn_return s3 →
      classify_bool (typeof r) ≠ bool_default →
      wt_expr_cont te f (Kfor2 r s2 s3 k)
  | wt_Kswitch1 {te f ls k} :
      wt_stmt_cont te f k →
      wt_lblstmts ge te f.fn_return ls →
      wt_expr_cont te f (Kswitch1 ls k)
  | wt_Kreturn {te f k} :
      wt_stmt_cont te f k →
      wt_expr_cont te f (Kreturn k)

inductive wt_stmt_cont : typenv → function → cont → Prop where
  | wt_Kseq {te f s k} :
      wt_stmt_cont te f k →
      wt_stmt ge te f.fn_return s →
      wt_stmt_cont te f (Kseq s k)
  | wt_Kwhile2 {te f r s k} :
      wt_stmt_cont te f k →
      wt_rvalue ge te r → wt_stmt ge te f.fn_return s → wt_bool (typeof r) →
      wt_stmt_cont te f (Kwhile2 r s k)
  | wt_Kdowhile1 {te f r s k} :
      wt_stmt_cont te f k →
      wt_rvalue ge te r → wt_stmt ge te f.fn_return s → wt_bool (typeof r) →
      wt_stmt_cont te f (Kdowhile1 r s k)
  | wt_Kfor3 {te f r s2 s3 k} :
      wt_stmt_cont te f k →
      wt_rvalue ge te r → wt_stmt ge te f.fn_return s2 → wt_stmt ge te f.fn_return s3 →
      wt_bool (typeof r) →
      wt_stmt_cont te f (Kfor3 r s2 s3 k)
  | wt_Kfor4 {te f r s2 s3 k} :
      wt_stmt_cont te f k →
      wt_rvalue ge te r → wt_stmt ge te f.fn_return s2 → wt_stmt ge te f.fn_return s3 →
      wt_bool (typeof r) →
      wt_stmt_cont te f (Kfor4 r s2 s3 k)
  | wt_Kswitch2 {te f k} :
      wt_stmt_cont te f k →
      wt_stmt_cont te f (Kswitch2 k)
  | wt_Kstop' {te f} :
      wt_stmt_cont te f Kstop
  | wt_Kcall' {te f f' e C ty k} :
      wt_call_cont (Kcall f' e C ty k) ty →
      ty = f.fn_return →
      wt_stmt_cont te f (Kcall f' e C ty k)

inductive wt_call_cont : cont → type → Prop where
  | wt_Kstop {ty} :
      wt_call_cont Kstop ty
  | wt_Kcall {te f e C ty k} :
      wt_expr_cont te f k →
      wt_stmt ge te f.fn_return f.fn_body →
      (∀ v, wt_val v ty → wt_rvalue ge te (C (Eval v ty))) →
      wt_call_cont (Kcall f e C ty k) ty

end

export wt_expr_cont (wt_Kdo wt_Kifthenelse wt_Kwhile1 wt_Kdowhile2 wt_Kfor2 wt_Kswitch1
  wt_Kreturn)
export wt_stmt_cont (wt_Kseq wt_Kwhile2 wt_Kdowhile1 wt_Kfor3 wt_Kfor4 wt_Kswitch2 wt_Kstop'
  wt_Kcall')
export wt_call_cont (wt_Kstop wt_Kcall)

theorem is_wt_call_cont :
  ∀ te f k,
  is_call_cont k → wt_stmt_cont prog te f k → wt_call_cont prog k f.fn_return := by
  intro te f k H H0
  cases H0 <;> simp only [is_call_cont] at H
  · exact wt_Kstop
  · rename_i h e; subst e; exact h

theorem wt_call_cont_stmt_cont :
  ∀ te f k, wt_call_cont prog k f.fn_return → wt_stmt_cont prog te f k := by
  intro te f k H
  cases H with
  | wt_Kstop => exact wt_Kstop'
  | wt_Kcall h1 h2 h3 => exact wt_Kcall' (wt_Kcall h1 h2 h3) rfl

theorem call_cont_wt :
  ∀ e f k, wt_stmt_cont prog e f k → wt_call_cont prog (call_cont k) f.fn_return
  | e, f, _, .wt_Kseq (k := k) h _ => call_cont_wt e f k h
  | e, f, _, .wt_Kwhile2 (k := k) h _ _ _ => call_cont_wt e f k h
  | e, f, _, .wt_Kdowhile1 (k := k) h _ _ _ => call_cont_wt e f k h
  | e, f, _, .wt_Kfor3 (k := k) h _ _ _ _ => call_cont_wt e f k h
  | e, f, _, .wt_Kfor4 (k := k) h _ _ _ _ => call_cont_wt e f k h
  | e, f, _, .wt_Kswitch2 (k := k) h => call_cont_wt e f k h
  | _, _, _, .wt_Kstop' => wt_Kstop
  | _, _, _, .wt_Kcall' h e => e ▸ h
termination_by _ _ k => sizeOf k

theorem call_cont_wt' :
  ∀ e f k, wt_stmt_cont prog e f k → wt_stmt_cont prog e f (call_cont k)
  | e, f, _, .wt_Kseq (k := k) h _ => call_cont_wt' e f k h
  | e, f, _, .wt_Kwhile2 (k := k) h _ _ _ => call_cont_wt' e f k h
  | e, f, _, .wt_Kdowhile1 (k := k) h _ _ _ => call_cont_wt' e f k h
  | e, f, _, .wt_Kfor3 (k := k) h _ _ _ _ => call_cont_wt' e f k h
  | e, f, _, .wt_Kfor4 (k := k) h _ _ _ _ => call_cont_wt' e f k h
  | e, f, _, .wt_Kswitch2 (k := k) h => call_cont_wt' e f k h
  | _, _, _, .wt_Kstop' => wt_Kstop'
  | _, _, _, .wt_Kcall' h e => wt_Kcall' h e
termination_by _ _ k => sizeOf k

def fundef_return (fd : fundef) : type :=
  match fd with
  | Internal f => f.fn_return
  | External _ef _targs tres _cc => tres

include WTPROG in
theorem wt_find_funct :
  ∀ v fd, Globalenvs.Genv.find_funct (genv_genv ge) v = some fd → wt_fundef ge gtenv fd := by
  intro v fd H
  apply Globalenvs.Genv.find_funct_prop _ (program_of_program prog) v fd _ H
  intro id f hin
  cases WTPROG with | wt_program_intro h => exact h id f hin

inductive wt_state : state → Prop where
  | wt_stmt_state {f s k e m te}
        (WTK : wt_stmt_cont prog te f k)
        (WTB : wt_stmt ge te f.fn_return f.fn_body)
        (WTS : wt_stmt ge te f.fn_return s) :
      wt_state (State f s k e m)
  | wt_expr_state {f r k e m te}
        (WTK : wt_expr_cont prog te f k)
        (WTB : wt_stmt ge te f.fn_return f.fn_body)
        (WTE : wt_rvalue ge te r) :
      wt_state (ExprState f r k e m)
  | wt_call_state {b fd vargs k m}
        (WTK : wt_call_cont prog k (fundef_return fd))
        (WTFD : wt_fundef ge gtenv fd)
        (FIND : Globalenvs.Genv.find_funct (genv_genv ge) b = some fd) :
      wt_state (Callstate fd vargs k m)
  | wt_return_state {v k m ty}
        (WTK : wt_call_cont prog k ty)
        (VAL : wt_val v ty) :
      wt_state (Returnstate v k m)
  | wt_stuck_state :
      wt_state Stuckstate

export wt_state (wt_stmt_state wt_expr_state wt_call_state wt_return_state wt_stuck_state)

-- Rocq: Hint Constructors wt_expr_cont wt_stmt_cont wt_stmt wt_state: ty.

end PRESERVATION

section PRESERVATION

variable (prog : program)
variable (WTPROG : wt_program prog)
local notation "ge" => globalenv prog
local notation "gtenv" => bind_globdef PTree.empty prog.prog_defs
variable (es : ExtSpec) (hes : es.Properties)

section WT_FIND_LABEL

/-- Rocq: `Scheme wt_stmt_ind2 := Minimality for wt_stmt Sort Prop
  with wt_lblstmts2_ind2 := Minimality for wt_lblstmts Sort Prop.` (first component). -/
theorem wt_stmt_ind2 (ce : composite_env) (e : typenv) (rt : type)
    (P : statement → Prop) (P0 : labeled_statements → Prop)
    (f_Sskip : P Sskip)
    (f_Sdo : ∀ r, wt_rvalue ce e r → P (Sdo r))
    (f_Ssequence : ∀ s1 s2, wt_stmt ce e rt s1 → P s1 → wt_stmt ce e rt s2 → P s2 →
      P (Ssequence s1 s2))
    (f_Sifthenelse : ∀ r s1 s2, wt_rvalue ce e r → wt_stmt ce e rt s1 → P s1 →
      wt_stmt ce e rt s2 → P s2 → wt_bool (typeof r) → P (Sifthenelse r s1 s2))
    (f_Swhile : ∀ r s, wt_rvalue ce e r → wt_stmt ce e rt s → P s → wt_bool (typeof r) →
      P (Swhile r s))
    (f_Sdowhile : ∀ r s, wt_rvalue ce e r → wt_stmt ce e rt s → P s → wt_bool (typeof r) →
      P (Sdowhile r s))
    (f_Sfor : ∀ s1 r s2 s3, wt_rvalue ce e r → wt_stmt ce e rt s1 → P s1 →
      wt_stmt ce e rt s2 → P s2 → wt_stmt ce e rt s3 → P s3 → wt_bool (typeof r) →
      P (Sfor s1 r s2 s3))
    (f_Sbreak : P Sbreak)
    (f_Scontinue : P Scontinue)
    (f_Sreturn_none : P (Sreturn none))
    (f_Sreturn_some : ∀ r, wt_rvalue ce e r → wt_cast (typeof r) rt → P (Sreturn (some r)))
    (f_Sswitch : ∀ r ls sg sz a, wt_rvalue ce e r →
      typeof r = Tint sz sg a ∨ typeof r = Tlong sg a →
      wt_lblstmts ce e rt ls → P0 ls → P (Sswitch r ls))
    (f_Slabel : ∀ lbl s, wt_stmt ce e rt s → P s → P (Slabel lbl s))
    (f_Sgoto : ∀ lbl, P (Sgoto lbl))
    (f_LSnil : P0 LSnil)
    (f_LScons : ∀ case s ls, wt_stmt ce e rt s → P s → wt_lblstmts ce e rt ls → P0 ls →
      P0 (LScons case s ls)) :
    ∀ s, wt_stmt ce e rt s → P s :=
  fun _ h => wt_stmt.rec (motive_1 := fun s _ => P s) (motive_2 := fun ls _ => P0 ls)
    f_Sskip (fun h => f_Sdo _ h) (fun h1 h2 i1 i2 => f_Ssequence _ _ h1 i1 h2 i2)
    (fun hr h1 h2 hb i1 i2 => f_Sifthenelse _ _ _ hr h1 i1 h2 i2 hb)
    (fun hr h hb i => f_Swhile _ _ hr h i hb) (fun hr h hb i => f_Sdowhile _ _ hr h i hb)
    (fun hr h1 h2 h3 hb i1 i2 i3 => f_Sfor _ _ _ _ hr h1 i1 h2 i2 h3 i3 hb)
    f_Sbreak f_Scontinue f_Sreturn_none (fun hr hc => f_Sreturn_some _ hr hc)
    (fun hr ht hl il => f_Sswitch _ _ _ _ _ hr ht hl il) (fun h i => f_Slabel _ _ h i)
    (fun {_} => f_Sgoto _) f_LSnil (fun h hl i il => f_LScons _ _ _ h i hl il) h

/-- Rocq: the second component of the `Scheme` above. -/
theorem wt_lblstmts2_ind2 (ce : composite_env) (e : typenv) (rt : type)
    (P : statement → Prop) (P0 : labeled_statements → Prop)
    (f_Sskip : P Sskip)
    (f_Sdo : ∀ r, wt_rvalue ce e r → P (Sdo r))
    (f_Ssequence : ∀ s1 s2, wt_stmt ce e rt s1 → P s1 → wt_stmt ce e rt s2 → P s2 →
      P (Ssequence s1 s2))
    (f_Sifthenelse : ∀ r s1 s2, wt_rvalue ce e r → wt_stmt ce e rt s1 → P s1 →
      wt_stmt ce e rt s2 → P s2 → wt_bool (typeof r) → P (Sifthenelse r s1 s2))
    (f_Swhile : ∀ r s, wt_rvalue ce e r → wt_stmt ce e rt s → P s → wt_bool (typeof r) →
      P (Swhile r s))
    (f_Sdowhile : ∀ r s, wt_rvalue ce e r → wt_stmt ce e rt s → P s → wt_bool (typeof r) →
      P (Sdowhile r s))
    (f_Sfor : ∀ s1 r s2 s3, wt_rvalue ce e r → wt_stmt ce e rt s1 → P s1 →
      wt_stmt ce e rt s2 → P s2 → wt_stmt ce e rt s3 → P s3 → wt_bool (typeof r) →
      P (Sfor s1 r s2 s3))
    (f_Sbreak : P Sbreak)
    (f_Scontinue : P Scontinue)
    (f_Sreturn_none : P (Sreturn none))
    (f_Sreturn_some : ∀ r, wt_rvalue ce e r → wt_cast (typeof r) rt → P (Sreturn (some r)))
    (f_Sswitch : ∀ r ls sg sz a, wt_rvalue ce e r →
      typeof r = Tint sz sg a ∨ typeof r = Tlong sg a →
      wt_lblstmts ce e rt ls → P0 ls → P (Sswitch r ls))
    (f_Slabel : ∀ lbl s, wt_stmt ce e rt s → P s → P (Slabel lbl s))
    (f_Sgoto : ∀ lbl, P (Sgoto lbl))
    (f_LSnil : P0 LSnil)
    (f_LScons : ∀ case s ls, wt_stmt ce e rt s → P s → wt_lblstmts ce e rt ls → P0 ls →
      P0 (LScons case s ls)) :
    ∀ ls, wt_lblstmts ce e rt ls → P0 ls :=
  fun _ h => wt_lblstmts.rec (motive_1 := fun s _ => P s) (motive_2 := fun ls _ => P0 ls)
    f_Sskip (fun h => f_Sdo _ h) (fun h1 h2 i1 i2 => f_Ssequence _ _ h1 i1 h2 i2)
    (fun hr h1 h2 hb i1 i2 => f_Sifthenelse _ _ _ hr h1 i1 h2 i2 hb)
    (fun hr h hb i => f_Swhile _ _ hr h i hb) (fun hr h hb i => f_Sdowhile _ _ hr h i hb)
    (fun hr h1 h2 h3 hb i1 i2 i3 => f_Sfor _ _ _ _ hr h1 i1 h2 i2 h3 i3 hb)
    f_Sbreak f_Scontinue f_Sreturn_none (fun hr hc => f_Sreturn_some _ hr hc)
    (fun hr ht hl il => f_Sswitch _ _ _ _ _ hr ht hl il) (fun h i => f_Slabel _ _ h i)
    (fun {_} => f_Sgoto _) f_LSnil (fun h hl i il => f_LScons _ _ _ h i hl il) h

theorem wt_find_label :
  ∀ lbl e f s, wt_stmt ge e f.fn_return s →
  ∀ k s' k',
  find_label lbl s k = some (s', k') →
  wt_stmt_cont prog e f k →
  wt_stmt ge e f.fn_return s' ∧ wt_stmt_cont prog e f k' := by
  intro lbl e f s0 WTS0
  refine wt_stmt_ind2 _ _ _
    (fun s => ∀ k s' k',
           find_label lbl s k = some (s', k') →
           wt_stmt_cont prog e f k →
           wt_stmt ge e f.fn_return s' ∧ wt_stmt_cont prog e f k')
    (fun ls => wt_lblstmts ge e f.fn_return ls →
           ∀ k s' k',
           find_label_ls lbl ls k = some (s', k') →
           wt_stmt_cont prog e f k →
           wt_stmt ge e f.fn_return s' ∧ wt_stmt_cont prog e f k')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s0 WTS0
  · -- Sskip
    intro k s' k' H; cases H
  · -- Sdo
    intro r _ k s' k' H; cases H
  · -- Ssequence
    intro s1 s2 h1 i1 h2 i2 k s' k' H K
    simp only [find_label] at H
    cases F : find_label lbl s1 (Kseq s2 k) with
    | some sk => rw [F] at H; cases H; exact i1 _ _ _ F (wt_Kseq K h2)
    | none => rw [F] at H; exact i2 _ _ _ H K
  · -- Sifthenelse
    intro r s1 s2 _ h1 i1 h2 i2 _ k s' k' H K
    simp only [find_label] at H
    cases F : find_label lbl s1 k with
    | some sk => rw [F] at H; cases H; exact i1 _ _ _ F K
    | none => rw [F] at H; exact i2 _ _ _ H K
  · -- Swhile
    intro r s hr h i hb k s' k' H K
    simp only [find_label] at H
    exact i _ _ _ H (wt_Kwhile2 K hr h hb)
  · -- Sdowhile
    intro r s hr h i hb k s' k' H K
    simp only [find_label] at H
    exact i _ _ _ H (wt_Kdowhile1 K hr h hb)
  · -- Sfor
    intro s1 r s2 s3 hr h1 i1 h2 i2 h3 i3 hb k s' k' H K
    simp only [find_label] at H
    cases F : find_label lbl s1 (Kseq (Sfor Sskip r s2 s3) k) with
    | some sk =>
        rw [F] at H; cases H
        exact i1 _ _ _ F (wt_Kseq K (wt_Sfor hr wt_Sskip h2 h3 hb))
    | none =>
        rw [F] at H
        cases F2 : find_label lbl s3 (Kfor3 r s2 s3 k) with
        | some sk => rw [F2] at H; cases H; exact i3 _ _ _ F2 (wt_Kfor3 K hr h2 h3 hb)
        | none => rw [F2] at H; exact i2 _ _ _ H (wt_Kfor4 K hr h2 h3 hb)
  · -- Sbreak
    intro k s' k' H; cases H
  · -- Scontinue
    intro k s' k' H; cases H
  · -- Sreturn none
    intro k s' k' H; cases H
  · -- Sreturn some
    intro r _ _ k s' k' H; cases H
  · -- Sswitch
    intro r ls sg sz a _ _ hl il k s' k' H K
    simp only [find_label] at H
    exact il hl _ _ _ H (wt_Kswitch2 K)
  · -- Slabel
    intro lbl0 s h i k s' k' H K
    simp only [find_label] at H
    split at H
    · cases H; exact ⟨h, K⟩
    · exact i _ _ _ H K
  · -- Sgoto
    intro lbl0 k s' k' H; cases H
  · -- LSnil
    intro _ k s' k' H; cases H
  · -- LScons
    intro case s ls h i hl il _ k s' k' H K
    simp only [find_label_ls] at H
    cases F : find_label lbl s (Kseq (seq_of_labeled_statement ls) k) with
    | some sk =>
        rw [F] at H; cases H
        exact i _ _ _ F (wt_Kseq K (wt_seq_of_ls _ _ _ _ hl))
    | none => rw [F] at H; exact il hl _ _ _ H K

end WT_FIND_LABEL

include WTPROG in
theorem preservation_estep :
  ∀ S t S', estep ge es S t S' → wt_state prog S → wt_state prog S' := by
  intro S t S' H WT
  cases H with
  | step_lred C f a k e m a' m' hl hc =>
      /- lred -/
      cases WT with
      | wt_expr_state WTK WTB WTE =>
          exact wt_expr_state WTK WTB
            (wt_context _ _ a a' (lred_same_type _ _ _ _ _ _ hl) _ _ _ hc WTE
              (wt_lred _ _ _ _ _ _ _ hl (wt_subexpr _ _ _ _ _ _ hc WTE)))
  | step_rred C f a k e m t a' m' hr hc =>
      /- rred -/
      cases WT with
      | wt_expr_state WTK WTB WTE =>
          exact wt_expr_state WTK WTB
            (wt_context _ _ a a' (rred_same_type _ _ _ _ _ _ hr) _ _ _ hc WTE
              (wt_rred _ _ _ _ _ _ _ hr (wt_subexpr _ _ _ _ _ _ hc WTE)))
  | step_call C f a k e m fd vargs ty hcall hc =>
      /- call -/
      cases WT with
      | wt_expr_state WTK WTB WTE =>
          have A : wt_rvalue ge _ a := wt_subexpr _ _ _ _ _ _ hc WTE
          cases hcall with
          | red_call vf tyf m tyargs tyres cconv el ty fd vargs h1 h2 h3 h4 =>
              cases A with
              | wt_Ecall A1 A2 A3 A4 =>
                  simp only [typeof] at A3
                  rw [h4] at A3
                  injection A3 with e1 e2 e3
                  have E : fundef_return fd = ty := by
                    rw [← e2]
                    cases fd with
                    | Internal f' =>
                        simp only [type_of_fundef, type_of_function] at h3; cases h3; rfl
                    | External ef targs tres cc =>
                        simp only [type_of_fundef] at h3; cases h3; rfl
                  refine wt_call_state (b := vf) ?_ (wt_find_funct _ WTPROG _ _ h1) h1
                  rw [E]
                  refine wt_Kcall WTK WTB ?_
                  intro v hv
                  exact wt_context _ _ (Ecall (Eval vf tyf) el ty) (Eval v ty) rfl _ _ _ hc WTE
                    (wt_Eval hv)
  | step_stuck =>
      /- stuck -/
      exact wt_stuck_state

include hes in
theorem preservation_sstep :
  ∀ S t S', sstep ge es S t S' → wt_state prog S → wt_state prog S' := by
  intro S t S' H WT
  cases H with
  | step_do_1 =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTS with | wt_Sdo h => exact wt_expr_state (wt_Kdo WTK) WTB h
  | step_do_2 =>
      cases WT with | wt_expr_state WTK WTB WTE =>
      cases WTK with | wt_Kdo h => exact wt_stmt_state h WTB wt_Sskip
  | step_seq =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTS with | wt_Ssequence h1 h2 => exact wt_stmt_state (wt_Kseq WTK h2) WTB h1
  | step_skip_seq =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTK with | wt_Kseq h1 h2 => exact wt_stmt_state h1 WTB h2
  | step_continue_seq =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTK with | wt_Kseq h1 h2 => exact wt_stmt_state h1 WTB wt_Scontinue
  | step_break_seq =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTK with | wt_Kseq h1 h2 => exact wt_stmt_state h1 WTB wt_Sbreak
  | step_ifthenelse_1 =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTS with
      | wt_Sifthenelse hr h1 h2 _ => exact wt_expr_state (wt_Kifthenelse WTK h1 h2) WTB hr
  | step_ifthenelse_2 f v ty s1 s2 k e m b _ =>
      cases WT with | wt_expr_state WTK WTB WTE =>
      cases WTK with
      | wt_Kifthenelse hk h1 h2 =>
          cases b
          · exact wt_stmt_state hk WTB h2
          · exact wt_stmt_state hk WTB h1
  | step_while =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTS with
      | wt_Swhile hr hs hb => exact wt_expr_state (wt_Kwhile1 WTK hr hs hb) WTB hr
  | step_while_false =>
      cases WT with | wt_expr_state WTK WTB WTE =>
      cases WTK with | wt_Kwhile1 hk _ _ _ => exact wt_stmt_state hk WTB wt_Sskip
  | step_while_true =>
      cases WT with | wt_expr_state WTK WTB WTE =>
      cases WTK with
      | wt_Kwhile1 hk hr hs hb => exact wt_stmt_state (wt_Kwhile2 hk hr hs hb) WTB hs
  | step_skip_or_continue_while =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTK with
      | wt_Kwhile2 hk hr hs hb => exact wt_stmt_state hk WTB (wt_Swhile hr hs hb)
  | step_break_while =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTK with | wt_Kwhile2 hk _ _ _ => exact wt_stmt_state hk WTB wt_Sskip
  | step_dowhile =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTS with
      | wt_Sdowhile hr hs hb => exact wt_stmt_state (wt_Kdowhile1 WTK hr hs hb) WTB hs
  | step_skip_or_continue_dowhile =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTK with
      | wt_Kdowhile1 hk hr hs hb => exact wt_expr_state (wt_Kdowhile2 hk hr hs hb) WTB hr
  | step_dowhile_false =>
      cases WT with | wt_expr_state WTK WTB WTE =>
      cases WTK with | wt_Kdowhile2 hk _ _ _ => exact wt_stmt_state hk WTB wt_Sskip
  | step_dowhile_true =>
      cases WT with | wt_expr_state WTK WTB WTE =>
      cases WTK with
      | wt_Kdowhile2 hk hr hs hb => exact wt_stmt_state hk WTB (wt_Sdowhile hr hs hb)
  | step_break_dowhile =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTK with | wt_Kdowhile1 hk _ _ _ => exact wt_stmt_state hk WTB wt_Sskip
  | step_for_start =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTS with
      | wt_Sfor hr h1 h2 h3 hb =>
          exact wt_stmt_state (wt_Kseq WTK (wt_Sfor hr wt_Sskip h2 h3 hb)) WTB h1
  | step_for =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTS with
      | wt_Sfor hr h1 h2 h3 hb => exact wt_expr_state (wt_Kfor2 WTK hr h2 h3 hb) WTB hr
  | step_for_false =>
      cases WT with | wt_expr_state WTK WTB WTE =>
      cases WTK with | wt_Kfor2 hk _ _ _ _ => exact wt_stmt_state hk WTB wt_Sskip
  | step_for_true =>
      cases WT with | wt_expr_state WTK WTB WTE =>
      cases WTK with
      | wt_Kfor2 hk hr h2 h3 hb => exact wt_stmt_state (wt_Kfor3 hk hr h2 h3 hb) WTB h3
  | step_skip_or_continue_for3 =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTK with
      | wt_Kfor3 hk hr h2 h3 hb => exact wt_stmt_state (wt_Kfor4 hk hr h2 h3 hb) WTB h2
  | step_break_for3 =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTK with | wt_Kfor3 hk _ _ _ _ => exact wt_stmt_state hk WTB wt_Sskip
  | step_skip_for4 =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTK with
      | wt_Kfor4 hk hr h2 h3 hb => exact wt_stmt_state hk WTB (wt_Sfor hr wt_Sskip h2 h3 hb)
  | step_return_0 =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      exact wt_return_state (call_cont_wt _ _ _ _ WTK) wt_val_undef
  | step_return_1 =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTS with | wt_Sreturn_some hr _ => exact wt_expr_state (wt_Kreturn WTK) WTB hr
  | step_return_2 f v1 ty k e m v2 m' h1 _ =>
      cases WT with | wt_expr_state WTK WTB WTE =>
      cases WTK with
      | wt_Kreturn hk =>
          cases WTE with
          | wt_Eval hv => exact wt_return_state (call_cont_wt _ _ _ _ hk) (pres_sem_cast _ _ _ _ _ hv h1)
  | step_skip_call f k e m m' h _ =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      exact wt_return_state (is_wt_call_cont _ _ _ _ h WTK) wt_val_undef
  | step_switch =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTS with | wt_Sswitch hr _ hl => exact wt_expr_state (wt_Kswitch1 WTK hl) WTB hr
  | step_expr_switch =>
      cases WT with | wt_expr_state WTK WTB WTE =>
      cases WTK with
      | wt_Kswitch1 hk hl =>
          exact wt_stmt_state (wt_Kswitch2 hk) WTB (wt_seq_of_ls _ _ _ _ (wt_select_switch _ _ _ _ _ hl))
  | step_skip_break_switch =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTK with | wt_Kswitch2 hk => exact wt_stmt_state hk WTB wt_Sskip
  | step_continue_switch =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTK with | wt_Kswitch2 hk => exact wt_stmt_state hk WTB wt_Scontinue
  | step_label =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      cases WTS with | wt_Slabel h => exact wt_stmt_state WTK WTB h
  | step_goto f lbl k e m s' k' h =>
      cases WT with | wt_stmt_state WTK WTB WTS =>
      obtain ⟨A, B⟩ := wt_find_label _ _ _ _ _ WTB _ _ _ h (call_cont_wt' _ _ _ _ WTK)
      exact wt_stmt_state B WTB A
  | step_internal_function =>
      cases WT with | wt_call_state WTK WTFD FIND =>
      cases WTFD with
      | wt_fundef_internal h =>
          cases h with
          | wt_function_intro hb => exact wt_stmt_state (wt_call_cont_stmt_cont _ _ _ _ WTK) hb hb
  | step_external_function ef targs tres cc vargs k m vres t m' h =>
      cases WT with | wt_call_state WTK WTFD FIND =>
      cases WTFD with
      | wt_fundef_external hsig =>
          refine wt_return_state (ty := tres) WTK (has_rettype_wt_val _ _ ?_)
          rw [← hsig]
          exact Events.external_call_well_typed_gen_props es hes ef _ _ _ _ _ _ h
  | step_returnstate =>
      cases WT with | wt_return_state WTK VAL =>
      cases WTK with | wt_Kcall hk hb hC => exact wt_expr_state hk hb (hC _ VAL)

include WTPROG hes in
theorem preservation :
  ∀ S t S', step ge es S t S' → wt_state prog S → wt_state prog S' := by
  intro S t S' H H0
  rcases H with H | H
  · exact preservation_estep prog WTPROG es _ _ _ H H0
  · exact preservation_sstep prog es hes _ _ _ H H0

include WTPROG in
theorem wt_initial_state :
  ∀ S, initial_state prog S → wt_state prog S := by
  intro S H
  cases H with
  | initial_state_intro b f m0 _ _ h3 _ =>
      refine wt_call_state (b := .Vptr b Ptrofs.zero) wt_Kstop ?_ ?_
      · apply Globalenvs.Genv.find_funct_ptr_prop _ (program_of_program prog) b f _ h3
        intro id f hin
        cases WTPROG with | wt_program_intro h => exact h id f hin
      · simp only [Globalenvs.Genv.find_funct]; simpa using h3

end PRESERVATION

/-! # Additional type-related results -/

/-! Casting a value to a type that it already has does not change the value.
    (The cast may be undefined if the value does not belong to the source type.) -/

theorem sem_cast_already_typed : ∀ v t1 t2 m,
  wt_val v t2 →
  sem_cast v t1 t2 m = some v ∨ sem_cast v t1 t2 m = none := by
  have INT : ∀ n sz sg, wt_int n sz sg → cast_int_int sz sg n = n := by
    intro n sz sg H
    cases sz <;> cases sg <;> simp only [wt_int] at H <;> simp only [cast_int_int] <;>
      first | exact H | rfl | (rcases H with H | H <;> subst H <;> rfl)
  intro v t1 t2 m H
  cases H
  case wt_val_int h =>
      rename_i n sz sg a
      rcases t1 with _ | ⟨_ | _ | _ | _, _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      cases sz <;> simp only [sem_cast, classify_cast, Archi.ptr64, reduceCtorEq, ↓reduceIte] <;>
      first
        | exact .inr rfl | exact .inr True.intro | exact .inl rfl
        | (left; rw [INT _ _ _ h])
        | (left; rcases h with h | h <;> subst h <;> rfl)
  case wt_val_undef =>
    unfold sem_cast; split <;> simp
  all_goals
    rcases t1 with _ | ⟨_ | _ | _ | _, _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    simp only [sem_cast, classify_cast, Archi.ptr64, reduceCtorEq, ↓reduceIte] <;>
    (try exact .inr rfl) <;> (try exact .inl rfl) <;> (try exact .inl True.intro) <;>
    (try exact .inr True.intro) <;> (try (split <;> simp; done)) <;>
    (try (exfalso; revert ‹Archi.ptr64 = false›; decide))

theorem sem_cast_already_typed_idem : ∀ v t1 t2 m v',
  sem_cast v t1 t2 m = some v' → wt_val v t2 → v' = v := by
  intro v t1 t2 m v' H H0
  rcases sem_cast_already_typed v t1 t2 m H0 with h | h <;> rw [h] at H <;> cases H; rfl

end CompCert.Ctyping

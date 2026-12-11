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
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.common.Smallstep
import CompCert.cfrontend.Ctypes
import CompCert.cfrontend.Cop
import CompCert.cfrontend.Csyntax
import CompCert.cfrontend.Csem
import CompCert.lean.support.ExtSpecTraceProps

-- Lean port of CompCert 3.17 cfrontend/Cstrategy.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Cstrategy

/-! A deterministic evaluation strategy for C. -/

-- Rocq: From Coq Require Import Classical.
-- Rocq: Require Import Axioms Coqlib Errors Maps.
-- Rocq: Require Import Integers Floats Values AST Memory Events Globalenvs Smallstep.
-- Rocq: Require Import Ctypes Cop Csyntax Csem.
open CompCert.Coqlib CompCert.Errors CompCert.Maps CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.AST CompCert.Events CompCert.Globalenvs CompCert.Smallstep CompCert.Ctypes CompCert.Cop
  CompCert.Csyntax CompCert.Csem

section STRATEGY

variable (ge : genv)

-- Lean: the external-call semantics `S` (Rocq's `external_call` is a global parameter), declared
-- after Rocq's section variable `ge` (CONVENTIONS P9), as in `Csem`.
variable (S : ExtSpec)

/-! # Definition of the strategy -/

/-! We now formalize a particular strategy for reducing expressions which
  is the one implemented by the CompCert compiler.  It evaluates effectful
  subexpressions first, in leftmost-innermost order, then finishes
  with the evaluation of the remaining simple expression. -/

/-- Simple expressions are defined as follows. -/

def simple (a : expr) : Bool :=
  match a with
  | Eloc _ _ _ _ => true
  | Evar _ _ => true
  | Ederef r _ => simple r
  | Efield r _ _ => simple r
  | Eval _ _ => true
  | Evalof l _ => simple l && !(type_is_volatile (typeof l))
  | Eaddrof l _ => simple l
  | Eunop _ r1 _ => simple r1
  | Ebinop _ r1 r2 _ => simple r1 && simple r2
  | Ecast r1 _ => simple r1
  | Eseqand _ _ _ => false
  | Eseqor _ _ _ => false
  | Econdition _ _ _ _ => false
  | Esizeof _ _ => true
  | Ealignof _ _ => true
  | Eassign _ _ _ => false
  | Eassignop _ _ _ _ _ => false
  | Epostincr _ _ _ => false
  | Ecomma _ _ _ => false
  | Ecall _ _ _ => false
  | Ebuiltin _ _ _ _ => false
  | Eparen _ _ _ => false

def simplelist (rl : exprlist) : Bool :=
  match rl with | Enil => true | Econs r rl' => simple r && simplelist rl'

/-! Simple expressions have interesting properties: their evaluations always
  terminate, are deterministic, and preserve the memory state.
  We seize this opportunity to define a big-step semantics for simple
  expressions. -/

section SIMPLE_EXPRS

variable (e : env)
variable (m : Mem.mem)

mutual

inductive eval_simple_lvalue : expr → block → Ptrofs → bitfield → Prop where
  | esl_loc : ∀ b ofs ty bf,
      eval_simple_lvalue (Eloc b ofs bf ty) b ofs bf
  | esl_var_local : ∀ (x : AST.ident) ty b,
      (e ! x) = some (b, ty) →
      eval_simple_lvalue (Evar x ty) b Ptrofs.zero Full
  | esl_var_global : ∀ (x : AST.ident) ty b,
      (e ! x) = none →
      Globalenvs.Genv.find_symbol ge.genv_genv x = some b →
      eval_simple_lvalue (Evar x ty) b Ptrofs.zero Full
  | esl_deref : ∀ r ty b ofs,
      eval_simple_rvalue r (.Vptr b ofs) →
      eval_simple_lvalue (Ederef r ty) b ofs Full
  | esl_field_struct : ∀ r f ty b ofs id co a delta bf,
      eval_simple_rvalue r (.Vptr b ofs) →
      typeof r = Tstruct id a →
      (ge.genv_cenv ! id) = some co →
      field_offset ge f (co_members co) = .OK (delta, bf) →
      eval_simple_lvalue (Efield r f ty) b (Ptrofs.add ofs (Ptrofs.repr delta)) bf
  | esl_field_union : ∀ r f ty b ofs id co a delta bf,
      eval_simple_rvalue r (.Vptr b ofs) →
      typeof r = Tunion id a →
      union_field_offset ge f (co_members co) = .OK (delta, bf) →
      (ge.genv_cenv ! id) = some co →
      eval_simple_lvalue (Efield r f ty) b (Ptrofs.add ofs (Ptrofs.repr delta)) bf

inductive eval_simple_rvalue : expr → val → Prop where
  | esr_val : ∀ v ty,
      eval_simple_rvalue (Eval v ty) v
  | esr_rvalof : ∀ b ofs bf l ty v,
      eval_simple_lvalue l b ofs bf →
      ty = typeof l → type_is_volatile ty = false →
      deref_loc ge ty m b ofs bf Events.E0 v →
      eval_simple_rvalue (Evalof l ty) v
  | esr_addrof : ∀ b ofs l ty,
      eval_simple_lvalue l b ofs Full →
      eval_simple_rvalue (Eaddrof l ty) (.Vptr b ofs)
  | esr_unop : ∀ op r1 ty v1 v,
      eval_simple_rvalue r1 v1 →
      sem_unary_operation op v1 (typeof r1) m = some v →
      eval_simple_rvalue (Eunop op r1 ty) v
  | esr_binop : ∀ op r1 r2 ty v1 v2 v,
      eval_simple_rvalue r1 v1 → eval_simple_rvalue r2 v2 →
      sem_binary_operation ge op v1 (typeof r1) v2 (typeof r2) m = some v →
      eval_simple_rvalue (Ebinop op r1 r2 ty) v
  | esr_cast : ∀ ty r1 v1 v,
      eval_simple_rvalue r1 v1 →
      sem_cast v1 (typeof r1) ty m = some v →
      eval_simple_rvalue (Ecast r1 ty) v
  | esr_sizeof : ∀ ty1 ty,
      eval_simple_rvalue (Esizeof ty1 ty) (Vptrofs (Ptrofs.repr (sizeof ge ty1)))
  | esr_alignof : ∀ ty1 ty,
      eval_simple_rvalue (Ealignof ty1 ty) (Vptrofs (Ptrofs.repr (alignof ge ty1)))

end

inductive eval_simple_list : exprlist → List type → List val → Prop where
  | esrl_nil :
      eval_simple_list Enil [] []
  | esrl_cons : ∀ r rl ty tyl v vl v',
      eval_simple_rvalue ge e m r v' → sem_cast v' (typeof r) ty m = some v →
      eval_simple_list rl tyl vl →
      eval_simple_list (Econs r rl) (ty :: tyl) (v :: vl)

-- Rocq: Scheme eval_simple_rvalue_ind2 := Minimality for eval_simple_rvalue Sort Prop
-- Rocq:   with eval_simple_lvalue_ind2 := Minimality for eval_simple_lvalue Sort Prop.
-- Rocq: Combined Scheme eval_simple_rvalue_lvalue_ind from eval_simple_rvalue_ind2, eval_simple_lvalue_ind2.
/-! Lean: the minimality schemes are stated as theorems, derived from the recursor
`eval_simple_rvalue.rec`; `eval_simple_rvalue_lvalue_ind` is their conjunction. -/
section SCHEMES

variable (P : expr → val → Prop) (P0 : expr → block → Ptrofs → bitfield → Prop)
variable (h_loc : ∀ b ofs ty bf, P0 (Eloc b ofs bf ty) b ofs bf)
variable (h_var_local : ∀ (x : AST.ident) ty b, (e ! x) = some (b, ty) →
    P0 (Evar x ty) b Ptrofs.zero Full)
variable (h_var_global : ∀ (x : AST.ident) ty b, (e ! x) = none →
    Globalenvs.Genv.find_symbol ge.genv_genv x = some b → P0 (Evar x ty) b Ptrofs.zero Full)
variable (h_deref : ∀ r ty b ofs, eval_simple_rvalue ge e m r (.Vptr b ofs) → P r (.Vptr b ofs) →
    P0 (Ederef r ty) b ofs Full)
variable (h_field_struct : ∀ r f ty b ofs id co a delta bf,
    eval_simple_rvalue ge e m r (.Vptr b ofs) → P r (.Vptr b ofs) →
    typeof r = Tstruct id a → (ge.genv_cenv ! id) = some co →
    field_offset ge f (co_members co) = .OK (delta, bf) →
    P0 (Efield r f ty) b (Ptrofs.add ofs (Ptrofs.repr delta)) bf)
variable (h_field_union : ∀ r f ty b ofs id co a delta bf,
    eval_simple_rvalue ge e m r (.Vptr b ofs) → P r (.Vptr b ofs) →
    typeof r = Tunion id a → union_field_offset ge f (co_members co) = .OK (delta, bf) →
    (ge.genv_cenv ! id) = some co →
    P0 (Efield r f ty) b (Ptrofs.add ofs (Ptrofs.repr delta)) bf)

variable (h_val : ∀ v ty, P (Eval v ty) v)
variable (h_rvalof : ∀ b ofs bf l ty v, eval_simple_lvalue ge e m l b ofs bf → P0 l b ofs bf →
    ty = typeof l → type_is_volatile ty = false → deref_loc ge ty m b ofs bf Events.E0 v →
    P (Evalof l ty) v)
variable (h_addrof : ∀ b ofs l ty, eval_simple_lvalue ge e m l b ofs Full → P0 l b ofs Full →
    P (Eaddrof l ty) (.Vptr b ofs))
variable (h_unop : ∀ op r1 ty v1 v, eval_simple_rvalue ge e m r1 v1 → P r1 v1 →
    sem_unary_operation op v1 (typeof r1) m = some v → P (Eunop op r1 ty) v)
variable (h_binop : ∀ op r1 r2 ty v1 v2 v, eval_simple_rvalue ge e m r1 v1 → P r1 v1 →
    eval_simple_rvalue ge e m r2 v2 → P r2 v2 →
    sem_binary_operation ge op v1 (typeof r1) v2 (typeof r2) m = some v → P (Ebinop op r1 r2 ty) v)
variable (h_cast : ∀ ty r1 v1 v, eval_simple_rvalue ge e m r1 v1 → P r1 v1 →
    sem_cast v1 (typeof r1) ty m = some v → P (Ecast r1 ty) v)
variable (h_sizeof : ∀ ty1 ty, P (Esizeof ty1 ty) (Vptrofs (Ptrofs.repr (sizeof ge ty1))))
variable (h_alignof : ∀ ty1 ty, P (Ealignof ty1 ty) (Vptrofs (Ptrofs.repr (alignof ge ty1))))
include h_loc h_var_local h_var_global h_deref h_field_struct h_field_union h_val h_rvalof h_addrof
  h_unop h_binop h_cast h_sizeof h_alignof in
theorem eval_simple_rvalue_ind2 : ∀ a v, eval_simple_rvalue ge e m a v → P a v := by
  intro a v h
  induction h using eval_simple_rvalue.rec (motive_1 := fun a b ofs bf _ => P0 a b ofs bf) with
  | esl_loc b ofs ty bf => exact h_loc b ofs ty bf
  | esl_var_local x ty b h1 => exact h_var_local x ty b h1
  | esl_var_global x ty b h1 h2 => exact h_var_global x ty b h1 h2
  | esl_deref r ty b ofs h1 ih => exact h_deref r ty b ofs h1 ih
  | esl_field_struct r f ty b ofs id co a delta bf h1 h2 h3 h4 ih =>
      exact h_field_struct r f ty b ofs id co a delta bf h1 ih h2 h3 h4
  | esl_field_union r f ty b ofs id co a delta bf h1 h2 h3 h4 ih =>
      exact h_field_union r f ty b ofs id co a delta bf h1 ih h2 h3 h4
  | esr_val v ty => exact h_val v ty
  | esr_rvalof b ofs bf l ty v h1 h2 h3 h4 ih => exact h_rvalof b ofs bf l ty v h1 ih h2 h3 h4
  | esr_addrof b ofs l ty h1 ih => exact h_addrof b ofs l ty h1 ih
  | esr_unop op r1 ty v1 v h1 h2 ih => exact h_unop op r1 ty v1 v h1 ih h2
  | esr_binop op r1 r2 ty v1 v2 v h1 h2 h3 ih1 ih2 =>
      exact h_binop op r1 r2 ty v1 v2 v h1 ih1 h2 ih2 h3
  | esr_cast ty r1 v1 v h1 h2 ih => exact h_cast ty r1 v1 v h1 ih h2
  | esr_sizeof ty1 ty => exact h_sizeof ty1 ty
  | esr_alignof ty1 ty => exact h_alignof ty1 ty

include h_loc h_var_local h_var_global h_deref h_field_struct h_field_union h_val h_rvalof h_addrof
  h_unop h_binop h_cast h_sizeof h_alignof in
theorem eval_simple_lvalue_ind2 :
    ∀ a b ofs bf, eval_simple_lvalue ge e m a b ofs bf → P0 a b ofs bf := by
  intro a b ofs bf h
  induction h using eval_simple_lvalue.rec (motive_2 := fun a v _ => P a v) with
  | esl_loc b ofs ty bf => exact h_loc b ofs ty bf
  | esl_var_local x ty b h1 => exact h_var_local x ty b h1
  | esl_var_global x ty b h1 h2 => exact h_var_global x ty b h1 h2
  | esl_deref r ty b ofs h1 ih => exact h_deref r ty b ofs h1 ih
  | esl_field_struct r f ty b ofs id co a delta bf h1 h2 h3 h4 ih =>
      exact h_field_struct r f ty b ofs id co a delta bf h1 ih h2 h3 h4
  | esl_field_union r f ty b ofs id co a delta bf h1 h2 h3 h4 ih =>
      exact h_field_union r f ty b ofs id co a delta bf h1 ih h2 h3 h4
  | esr_val v ty => exact h_val v ty
  | esr_rvalof b ofs bf l ty v h1 h2 h3 h4 ih => exact h_rvalof b ofs bf l ty v h1 ih h2 h3 h4
  | esr_addrof b ofs l ty h1 ih => exact h_addrof b ofs l ty h1 ih
  | esr_unop op r1 ty v1 v h1 h2 ih => exact h_unop op r1 ty v1 v h1 ih h2
  | esr_binop op r1 r2 ty v1 v2 v h1 h2 h3 ih1 ih2 =>
      exact h_binop op r1 r2 ty v1 v2 v h1 ih1 h2 ih2 h3
  | esr_cast ty r1 v1 v h1 h2 ih => exact h_cast ty r1 v1 v h1 ih h2
  | esr_sizeof ty1 ty => exact h_sizeof ty1 ty
  | esr_alignof ty1 ty => exact h_alignof ty1 ty

include h_loc h_var_local h_var_global h_deref h_field_struct h_field_union h_val h_rvalof h_addrof
  h_unop h_binop h_cast h_sizeof h_alignof in
theorem eval_simple_rvalue_lvalue_ind :
    (∀ a v, eval_simple_rvalue ge e m a v → P a v) ∧
    (∀ a b ofs bf, eval_simple_lvalue ge e m a b ofs bf → P0 a b ofs bf) :=
  ⟨eval_simple_rvalue_ind2 ge e m P P0 h_loc h_var_local h_var_global h_deref h_field_struct h_field_union
      h_val h_rvalof h_addrof h_unop h_binop h_cast h_sizeof h_alignof,
   eval_simple_lvalue_ind2 ge e m P P0 h_loc h_var_local h_var_global h_deref h_field_struct h_field_union
      h_val h_rvalof h_addrof h_unop h_binop h_cast h_sizeof h_alignof⟩

end SCHEMES

end SIMPLE_EXPRS

/-! Left reduction contexts. These contexts allow reducing to the right
  of a binary operator only if the left subexpression is simple. -/

mutual

inductive leftcontext : kind → kind → (expr → expr) → Prop where
  | lctx_top (k : kind) :
      leftcontext k k (fun x => x)
  | lctx_deref (k : kind) (C : expr → expr) (ty : type) :
      leftcontext k RV C → leftcontext k LV (fun x => Ederef (C x) ty)
  | lctx_field (k : kind) (C : expr → expr) (f : AST.ident) (ty : type) :
      leftcontext k RV C → leftcontext k LV (fun x => Efield (C x) f ty)
  | lctx_rvalof (k : kind) (C : expr → expr) (ty : type) :
      leftcontext k LV C → leftcontext k RV (fun x => Evalof (C x) ty)
  | lctx_addrof (k : kind) (C : expr → expr) (ty : type) :
      leftcontext k LV C → leftcontext k RV (fun x => Eaddrof (C x) ty)
  | lctx_unop (k : kind) (C : expr → expr) (op : unary_operation) (ty : type) :
      leftcontext k RV C → leftcontext k RV (fun x => Eunop op (C x) ty)
  | lctx_binop_left (k : kind) (C : expr → expr) (op : binary_operation) (e2 : expr) (ty : type) :
      leftcontext k RV C → leftcontext k RV (fun x => Ebinop op (C x) e2 ty)
  | lctx_binop_right (k : kind) (C : expr → expr) (op : binary_operation) (e1 : expr) (ty : type) :
      simple e1 = true → leftcontext k RV C →
      leftcontext k RV (fun x => Ebinop op e1 (C x) ty)
  | lctx_cast (k : kind) (C : expr → expr) (ty : type) :
      leftcontext k RV C → leftcontext k RV (fun x => Ecast (C x) ty)
  | lctx_seqand (k : kind) (C : expr → expr) (r2 : expr) (ty : type) :
      leftcontext k RV C → leftcontext k RV (fun x => Eseqand (C x) r2 ty)
  | lctx_seqor (k : kind) (C : expr → expr) (r2 : expr) (ty : type) :
      leftcontext k RV C → leftcontext k RV (fun x => Eseqor (C x) r2 ty)
  | lctx_condition (k : kind) (C : expr → expr) (r2 r3 : expr) (ty : type) :
      leftcontext k RV C → leftcontext k RV (fun x => Econdition (C x) r2 r3 ty)
  | lctx_assign_left (k : kind) (C : expr → expr) (e2 : expr) (ty : type) :
      leftcontext k LV C → leftcontext k RV (fun x => Eassign (C x) e2 ty)
  | lctx_assign_right (k : kind) (C : expr → expr) (e1 : expr) (ty : type) :
      simple e1 = true → leftcontext k RV C →
      leftcontext k RV (fun x => Eassign e1 (C x) ty)
  | lctx_assignop_left (k : kind) (C : expr → expr) (op : binary_operation) (e2 : expr)
      (tyres ty : type) :
      leftcontext k LV C → leftcontext k RV (fun x => Eassignop op (C x) e2 tyres ty)
  | lctx_assignop_right (k : kind) (C : expr → expr) (op : binary_operation) (e1 : expr)
      (tyres ty : type) :
      simple e1 = true → leftcontext k RV C →
      leftcontext k RV (fun x => Eassignop op e1 (C x) tyres ty)
  | lctx_postincr (k : kind) (C : expr → expr) (id : incr_or_decr) (ty : type) :
      leftcontext k LV C → leftcontext k RV (fun x => Epostincr id (C x) ty)
  | lctx_call_left (k : kind) (C : expr → expr) (el : exprlist) (ty : type) :
      leftcontext k RV C → leftcontext k RV (fun x => Ecall (C x) el ty)
  | lctx_call_right (k : kind) (C : expr → exprlist) (e1 : expr) (ty : type) :
      simple e1 = true → leftcontextlist k C →
      leftcontext k RV (fun x => Ecall e1 (C x) ty)
  | lctx_builtin (k : kind) (C : expr → exprlist) (ef : AST.external_function) (tyargs : List type)
      (ty : type) :
      leftcontextlist k C →
      leftcontext k RV (fun x => Ebuiltin ef tyargs (C x) ty)
  | lctx_comma (k : kind) (C : expr → expr) (e2 : expr) (ty : type) :
      leftcontext k RV C → leftcontext k RV (fun x => Ecomma (C x) e2 ty)
  | lctx_paren (k : kind) (C : expr → expr) (tycast ty : type) :
      leftcontext k RV C → leftcontext k RV (fun x => Eparen (C x) tycast ty)

inductive leftcontextlist : kind → (expr → exprlist) → Prop where
  | lctx_list_head (k : kind) (C : expr → expr) (el : exprlist) :
      leftcontext k RV C → leftcontextlist k (fun x => Econs (C x) el)
  | lctx_list_tail (k : kind) (C : expr → exprlist) (e1 : expr) :
      simple e1 = true → leftcontextlist k C →
      leftcontextlist k (fun x => Econs e1 (C x))

end

mutual

theorem leftcontext_context :
    ∀ k1 k2 C, leftcontext k1 k2 C → context k1 k2 C := by
  intro k1 k2 C h
  induction h using leftcontext.rec
    (motive_2 := fun C _ => contextlist k1 C) <;> constructor <;> assumption

theorem leftcontextlist_contextlist :
    ∀ k C, leftcontextlist k C → contextlist k C := by
  intro k C h
  induction h using leftcontextlist.rec
    (motive_1 := fun k2 C _ => context k k2 C) <;> constructor <;> assumption

end

-- Rocq: Local Hint Resolve leftcontext_context : core.

/-- Strategy for reducing expressions. We reduce the leftmost innermost
  non-simple subexpression, evaluating its arguments (which are necessarily
  simple expressions) with the big-step semantics.
  If there are none, the whole expression is simple and is evaluated in
  one big step. -/

inductive estep : state → Events.trace → state → Prop where

  | step_expr (f : function) (r : expr) (k : cont) (e : env) (m : Mem.mem) (v : val) (ty : type) :
      eval_simple_rvalue ge e m r v →
      (match r with | Eval _ _ => False | _ => True) →
      ty = typeof r →
      estep (ExprState f r k e m)
         Events.E0 (ExprState f (Eval v ty) k e m)

  | step_rvalof_volatile (f : function) (C : expr → expr) (l : expr) (ty : type) (k : cont)
      (e : env) (m : Mem.mem) (b : block) (ofs : Ptrofs) (bf : bitfield) (t : Events.trace) (v : val) :
      leftcontext RV RV C →
      eval_simple_lvalue ge e m l b ofs bf →
      deref_loc ge ty m b ofs bf t v →
      ty = typeof l → type_is_volatile ty = true →
      estep (ExprState f (C (Evalof l ty)) k e m)
          t (ExprState f (C (Eval v ty)) k e m)

  | step_seqand_true (f : function) (C : expr → expr) (r1 r2 : expr) (ty : type) (k : cont)
      (e : env) (m : Mem.mem) (v : val) :
      leftcontext RV RV C →
      eval_simple_rvalue ge e m r1 v →
      bool_val v (typeof r1) m = some true →
      estep (ExprState f (C (Eseqand r1 r2 ty)) k e m)
         Events.E0 (ExprState f (C (Eparen r2 type_bool ty)) k e m)
  | step_seqand_false (f : function) (C : expr → expr) (r1 r2 : expr) (ty : type) (k : cont)
      (e : env) (m : Mem.mem) (v : val) :
      leftcontext RV RV C →
      eval_simple_rvalue ge e m r1 v →
      bool_val v (typeof r1) m = some false →
      estep (ExprState f (C (Eseqand r1 r2 ty)) k e m)
         Events.E0 (ExprState f (C (Eval (.Vint Int.zero) ty)) k e m)

  | step_seqor_true (f : function) (C : expr → expr) (r1 r2 : expr) (ty : type) (k : cont)
      (e : env) (m : Mem.mem) (v : val) :
      leftcontext RV RV C →
      eval_simple_rvalue ge e m r1 v →
      bool_val v (typeof r1) m = some true →
      estep (ExprState f (C (Eseqor r1 r2 ty)) k e m)
         Events.E0 (ExprState f (C (Eval (.Vint Int.one) ty)) k e m)
  | step_seqor_false (f : function) (C : expr → expr) (r1 r2 : expr) (ty : type) (k : cont)
      (e : env) (m : Mem.mem) (v : val) :
      leftcontext RV RV C →
      eval_simple_rvalue ge e m r1 v →
      bool_val v (typeof r1) m = some false →
      estep (ExprState f (C (Eseqor r1 r2 ty)) k e m)
         Events.E0 (ExprState f (C (Eparen r2 type_bool ty)) k e m)

  | step_condition (f : function) (C : expr → expr) (r1 r2 r3 : expr) (ty : type) (k : cont)
      (e : env) (m : Mem.mem) (v : val) (b : Bool) :
      leftcontext RV RV C →
      eval_simple_rvalue ge e m r1 v →
      bool_val v (typeof r1) m = some b →
      estep (ExprState f (C (Econdition r1 r2 r3 ty)) k e m)
         Events.E0 (ExprState f (C (Eparen (if b then r2 else r3) ty ty)) k e m)

  | step_assign (f : function) (C : expr → expr) (l r : expr) (ty : type) (k : cont) (e : env)
      (m : Mem.mem) (b : block) (ofs : Ptrofs) (bf : bitfield) (v v1 : val) (t : Events.trace) (m' : Mem.mem)
      (v' : val) :
      leftcontext RV RV C →
      eval_simple_lvalue ge e m l b ofs bf →
      eval_simple_rvalue ge e m r v →
      sem_cast v (typeof r) (typeof l) m = some v1 →
      assign_loc ge (typeof l) m b ofs bf v1 t m' v' →
      ty = typeof l →
      estep (ExprState f (C (Eassign l r ty)) k e m)
          t (ExprState f (C (Eval v' ty)) k e m')

  | step_assignop (f : function) (C : expr → expr) (op : binary_operation) (l r : expr)
      (tyres ty : type) (k : cont) (e : env) (m : Mem.mem) (b : block) (ofs : Ptrofs)
      (bf : bitfield) (v1 v2 v3 v4 : val) (t1 t2 : Events.trace) (m' : Mem.mem) (v' : val) (t : Events.trace) :
      leftcontext RV RV C →
      eval_simple_lvalue ge e m l b ofs bf →
      deref_loc ge (typeof l) m b ofs bf t1 v1 →
      eval_simple_rvalue ge e m r v2 →
      sem_binary_operation ge op v1 (typeof l) v2 (typeof r) m = some v3 →
      sem_cast v3 tyres (typeof l) m = some v4 →
      assign_loc ge (typeof l) m b ofs bf v4 t2 m' v' →
      ty = typeof l →
      t = t1 ** t2 →
      estep (ExprState f (C (Eassignop op l r tyres ty)) k e m)
          t (ExprState f (C (Eval v' ty)) k e m')

  | step_assignop_stuck (f : function) (C : expr → expr) (op : binary_operation) (l r : expr)
      (tyres ty : type) (k : cont) (e : env) (m : Mem.mem) (b : block) (ofs : Ptrofs)
      (bf : bitfield) (v1 v2 : val) (t : Events.trace) :
      leftcontext RV RV C →
      eval_simple_lvalue ge e m l b ofs bf →
      deref_loc ge (typeof l) m b ofs bf t v1 →
      eval_simple_rvalue ge e m r v2 →
      (match sem_binary_operation ge op v1 (typeof l) v2 (typeof r) m with
      | none => True
      | some v3 =>
          match sem_cast v3 tyres (typeof l) m with
          | none => True
          | some v4 => ∀ t2 m' v', ¬(assign_loc ge (typeof l) m b ofs bf v4 t2 m' v')) →
      ty = typeof l →
      estep (ExprState f (C (Eassignop op l r tyres ty)) k e m)
          t Stuckstate

  | step_postincr (f : function) (C : expr → expr) (id : incr_or_decr) (l : expr) (ty : type)
      (k : cont) (e : env) (m : Mem.mem) (b : block) (ofs : Ptrofs) (bf : bitfield) (v1 v2 v3 : val)
      (t1 t2 : Events.trace) (m' : Mem.mem) (v' : val) (t : Events.trace) :
      leftcontext RV RV C →
      eval_simple_lvalue ge e m l b ofs bf →
      deref_loc ge ty m b ofs bf t1 v1 →
      sem_incrdecr ge id v1 ty m = some v2 →
      sem_cast v2 (incrdecr_type ty) ty m = some v3 →
      assign_loc ge ty m b ofs bf v3 t2 m' v' →
      ty = typeof l →
      t = t1 ** t2 →
      estep (ExprState f (C (Epostincr id l ty)) k e m)
          t (ExprState f (C (Eval v1 ty)) k e m')

  | step_postincr_stuck (f : function) (C : expr → expr) (id : incr_or_decr) (l : expr) (ty : type)
      (k : cont) (e : env) (m : Mem.mem) (b : block) (ofs : Ptrofs) (bf : bitfield) (v1 : val)
      (t : Events.trace) :
      leftcontext RV RV C →
      eval_simple_lvalue ge e m l b ofs bf →
      deref_loc ge ty m b ofs bf t v1 →
      (match sem_incrdecr ge id v1 ty m with
      | none => True
      | some v2 =>
          match sem_cast v2 (incrdecr_type ty) ty m with
          | none => True
          | some v3 => ∀ t2 m' v', ¬(assign_loc ge (typeof l) m b ofs bf v3 t2 m' v')) →
      ty = typeof l →
      estep (ExprState f (C (Epostincr id l ty)) k e m)
          t Stuckstate

  | step_comma (f : function) (C : expr → expr) (r1 r2 : expr) (ty : type) (k : cont) (e : env)
      (m : Mem.mem) (v : val) :
      leftcontext RV RV C →
      eval_simple_rvalue ge e m r1 v →
      ty = typeof r2 →
      estep (ExprState f (C (Ecomma r1 r2 ty)) k e m)
         Events.E0 (ExprState f (C r2) k e m)

  | step_paren (f : function) (C : expr → expr) (r : expr) (tycast ty : type) (k : cont)
      (e : env) (m : Mem.mem) (v1 v : val) :
      leftcontext RV RV C →
      eval_simple_rvalue ge e m r v1 →
      sem_cast v1 (typeof r) tycast m = some v →
      estep (ExprState f (C (Eparen r tycast ty)) k e m)
         Events.E0 (ExprState f (C (Eval v ty)) k e m)

  | step_call (f : function) (C : expr → expr) (rf : expr) (rargs : exprlist) (ty : type)
      (k : cont) (e : env) (m : Mem.mem) (targs : List type) (tres : type)
      (cconv : AST.calling_convention) (vf : val) (vargs : List val) (fd : fundef) :
      leftcontext RV RV C →
      classify_fun (typeof rf) = fun_case_f targs tres cconv →
      eval_simple_rvalue ge e m rf vf →
      eval_simple_list ge e m rargs targs vargs →
      Globalenvs.Genv.find_funct ge.genv_genv vf = some fd →
      type_of_fundef fd = Tfunction targs tres cconv →
      estep (ExprState f (C (Ecall rf rargs ty)) k e m)
         Events.E0 (Callstate fd vargs (Kcall f e C ty k) m)

  | step_builtin (f : function) (C : expr → expr) (ef : AST.external_function) (tyargs : List type)
      (rargs : exprlist) (ty : type) (k : cont) (e : env) (m : Mem.mem) (vargs : List val)
      (t : Events.trace) (vres : val) (m' : Mem.mem) :
      leftcontext RV RV C →
      eval_simple_list ge e m rargs tyargs vargs →
      Events.external_call S ef ge vargs m t vres m' →
      estep (ExprState f (C (Ebuiltin ef tyargs rargs ty)) k e m)
          t (ExprState f (C (Eval vres ty)) k e m')

def step (st : state) (t : Events.trace) (st' : state) : Prop :=
  estep ge S st t st' ∨ sstep ge S st t st'

/-! Properties of contexts -/

mutual

theorem context_compose :
    ∀ k2 k3 C2, context k2 k3 C2 →
    ∀ k1 C1, context k1 k2 C1 →
    context k1 k3 (fun x => C2 (C1 x)) := by
  intro k2 k3 C2 h2
  induction h2 using context.rec
    (motive_2 := fun C2 _ => ∀ k1 C1, context k1 k2 C1 → contextlist k1 (fun x => C2 (C1 x))) <;>
    (try intro k1 C1 h1) <;> first | assumption | (constructor <;> solve_by_elim)

theorem contextlist_compose :
    ∀ k2 C2, contextlist k2 C2 →
    ∀ k1 C1, context k1 k2 C1 →
    contextlist k1 (fun x => C2 (C1 x)) := by
  intro k2 C2 h2
  induction h2 using contextlist.rec
    (motive_1 := fun k3 C2 _ => ∀ k1 C1, context k1 k2 C1 → context k1 k3 (fun x => C2 (C1 x))) <;>
    (try intro k1 C1 h1) <;> first | assumption | (constructor <;> solve_by_elim)

end

-- Rocq: Local Hint Constructors context contextlist : core.
-- Rocq: Local Hint Resolve context_compose contextlist_compose : core.

/-! # Safe executions. -/

/-- A state is safe according to the nondeterministic semantics
  if it cannot get stuck by doing silent transitions only. -/

def safe (s : Csem.state) : Prop :=
  ∀ s', star (Csem.step · S) ge s Events.E0 s' →
  (∃ r, final_state s' r) ∨ (∃ t, ∃ s'', Csem.step ge S s' t s'')

-- Lean: the closure lemmas of common/Smallstep.lean in the shape used by the proofs below
-- (implicit arguments, the trace computed as a concatenation).
section CLOSURE_HELPERS
variable {G St : Type} {step : G → St → Events.trace → St → Prop} {ge : G}

private theorem star_one' {s1 s2 : St} {t : Events.trace} (h : step ge s1 t s2) :
    star step ge s1 t s2 := star_one _ _ _ _ h
private theorem star_trans' {s1 s2 s3 : St} {t1 t2 : Events.trace}
    (h1 : star step ge s1 t1 s2) (h2 : star step ge s2 t2 s3) : star step ge s1 (t1 ++ t2) s3 :=
  star_trans _ _ _ _ h1 _ _ _ h2 rfl
private theorem plus_one' {s1 s2 : St} {t : Events.trace} (h : step ge s1 t s2) :
    plus step ge s1 t s2 := plus_one _ _ _ _ h
private theorem plus_two' {s1 s2 s3 : St} {t1 t2 : Events.trace}
    (h1 : step ge s1 t1 s2) (h2 : step ge s2 t2 s3) : plus step ge s1 (t1 ++ t2) s3 :=
  plus_two _ _ _ _ _ _ _ h1 h2 rfl
private theorem plus_three' {s1 s2 s3 s4 : St} {t1 t2 t3 : Events.trace}
    (h1 : step ge s1 t1 s2) (h2 : step ge s2 t2 s3) (h3 : step ge s3 t3 s4) :
    plus step ge s1 (t1 ++ t2 ++ t3) s4 := by
  have := plus_three _ _ _ _ _ _ _ _ _ h1 h2 h3 rfl
  simpa [List.append_assoc] using this
private theorem plus_four' {s1 s2 s3 s4 s5 : St} {t1 t2 t3 t4 : Events.trace}
    (h1 : step ge s1 t1 s2) (h2 : step ge s2 t2 s3) (h3 : step ge s3 t3 s4)
    (h4 : step ge s4 t4 s5) : plus step ge s1 (t1 ++ t2 ++ t3 ++ t4) s5 := by
  have := plus_four _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 rfl
  simpa [List.append_assoc] using this
private theorem star_plus_trans' {s1 s2 s3 : St} {t1 t2 : Events.trace}
    (h1 : star step ge s1 t1 s2) (h2 : plus step ge s2 t2 s3) : plus step ge s1 (t1 ++ t2) s3 :=
  star_plus_trans _ _ _ _ _ _ _ h1 h2 rfl

end CLOSURE_HELPERS

theorem safe_steps :
    ∀ s s',
    safe ge S s → star (Csem.step · S) ge s Events.E0 s' → safe ge S s' := by
  intro s s' h hs s'' hs'
  exact h s'' (star_trans _ _ _ _ hs _ _ _ hs' rfl)

theorem star_safe :
    ∀ s1 s2 t s3,
    safe ge S s1 → star (Csem.step · S) ge s1 Events.E0 s2 →
    (safe ge S s2 → star (Csem.step · S) ge s2 t s3) →
    star (Csem.step · S) ge s1 t s3 := by
  intro s1 s2 t s3 h h12 h23
  exact star_trans _ _ _ _ h12 _ _ _ (h23 (safe_steps ge S _ _ h h12)) rfl

theorem plus_safe :
    ∀ s1 s2 t s3,
    safe ge S s1 → star (Csem.step · S) ge s1 Events.E0 s2 →
    (safe ge S s2 → plus (Csem.step · S) ge s2 t s3) →
    plus (Csem.step · S) ge s1 t s3 := by
  intro s1 s2 t s3 h h12 h23
  exact star_plus_trans _ _ _ _ _ _ _ h12 (h23 (safe_steps ge S _ _ h h12)) rfl

theorem safe_imm_safe :
    ∀ f C a k e m K,
    safe ge S (ExprState f (C a) k e m) →
    context K RV C →
    imm_safe ge e S K a m := by
  intro f C a k e m K hsafe hctx
  apply Classical.byContradiction
  intro hnot
  have hstep : Csem.step ge S (ExprState f (C a) k e m) Events.E0 Stuckstate :=
    .inl (.step_stuck C f a k e m K hctx hnot)
  rcases hsafe Stuckstate (star_one _ _ _ _ hstep) with ⟨r, hfinal⟩ | ⟨t, s', hnext⟩
  · cases hfinal
  · rcases hnext with hnext | hnext <;> cases hnext

/-- Safe expressions are well-formed with respect to l-values and r-values. -/

def expr_kind (a : expr) : kind :=
  match a with
  | Eloc _ _ _ _ => LV
  | Evar _ _ => LV
  | Ederef _ _ => LV
  | Efield _ _ _ => LV
  | _ => RV

theorem lred_kind :
    ∀ e a m a' m', lred ge e a m a' m' → expr_kind a = LV := by
  intro e a m a' m' h; cases h <;> rfl

theorem rred_kind :
    ∀ a m t a' m', rred ge S a m t a' m' → expr_kind a = RV := by
  intro a m t a' m' h; cases h <;> rfl

theorem callred_kind :
    ∀ a m fd args ty, callred ge a m fd args ty → expr_kind a = RV := by
  intro a m fd args ty h; cases h <;> rfl

theorem context_kind :
    ∀ a from_ to C, context from_ to C → expr_kind a = from_ → expr_kind (C a) = to := by
  intro a from_ to C h hk
  cases h <;> first | exact hk | rfl

theorem imm_safe_kind :
    ∀ e k a m, imm_safe ge e S k a m → expr_kind a = k := by
  intro e k a m h
  cases h with
  | imm_safe_val => rfl
  | imm_safe_loc => rfl
  | imm_safe_lred to C a0 m a' m' hred hctx =>
    exact context_kind _ _ _ _ hctx (lred_kind ge _ _ _ _ _ hred)
  | imm_safe_rred to C a0 m t a' m' hred hctx =>
    exact context_kind _ _ _ _ hctx (rred_kind ge S _ _ _ _ _ hred)
  | imm_safe_callred to C a0 m fd args ty hred hctx =>
    exact context_kind _ _ _ _ hctx (callred_kind ge _ _ _ _ _ hred)

theorem safe_expr_kind :
    ∀ from_ C f a k e m,
    context from_ RV C →
    safe ge S (ExprState f (C a) k e m) →
    expr_kind a = from_ := by
  intro from_ C f a k e m hctx hsafe
  exact imm_safe_kind ge S e from_ a m (safe_imm_safe ge S f C a k e m from_ hsafe hctx)

/-! Painful inversion lemmas on particular states that are safe. -/

section INVERSION_LEMMAS

variable (e : env)

def exprlist_all_values (rl : exprlist) : Prop :=
  match rl with
  | Enil => True
  | Econs (Eval _ _) rl' => exprlist_all_values rl'
  | Econs _ _ => False

def invert_expr_prop (a : expr) (m : Mem.mem) : Prop :=
  match a with
  | Eloc _ _ _ _ => False
  | Evar x ty =>
      ∃ b,
      (e ! x) = some (b, ty)
      ∨ ((e ! x) = none ∧ Globalenvs.Genv.find_symbol ge.genv_genv x = some b)
  | Ederef (Eval v _) _ =>
      ∃ b, ∃ ofs, v = .Vptr b ofs
  | Eaddrof (Eloc _ _ bf _) _ =>
      bf = Full
  | Efield (Eval v ty1) f _ =>
      ∃ b, ∃ ofs, v = .Vptr b ofs ∧
      (match ty1 with
      | Tstruct id _ => ∃ co delta bf, (ge.genv_cenv ! id) = some co ∧
          field_offset ge f (co_members co) = .OK (delta, bf)
      | Tunion id _ => ∃ co delta bf, (ge.genv_cenv ! id) = some co ∧
          union_field_offset ge f (co_members co) = .OK (delta, bf)
      | _ => False)
  | Eval _ _ => False
  | Evalof (Eloc b ofs bf ty') ty =>
      ty' = ty ∧ ∃ t, ∃ v, deref_loc ge ty m b ofs bf t v
  | Eunop op (Eval v1 ty1) _ =>
      ∃ v, sem_unary_operation op v1 ty1 m = some v
  | Ebinop op (Eval v1 ty1) (Eval v2 ty2) _ =>
      ∃ v, sem_binary_operation ge op v1 ty1 v2 ty2 m = some v
  | Ecast (Eval v1 ty1) ty =>
      ∃ v, sem_cast v1 ty1 ty m = some v
  | Eseqand (Eval v1 ty1) _ _ =>
      ∃ b, bool_val v1 ty1 m = some b
  | Eseqor (Eval v1 ty1) _ _ =>
      ∃ b, bool_val v1 ty1 m = some b
  | Econdition (Eval v1 ty1) _ _ _ =>
      ∃ b, bool_val v1 ty1 m = some b
  | Eassign (Eloc b ofs bf ty1) (Eval v2 ty2) ty =>
      ∃ v m' v' t,
      ty = ty1 ∧ sem_cast v2 ty2 ty1 m = some v ∧ assign_loc ge ty1 m b ofs bf v t m' v'
  | Eassignop _ (Eloc b ofs bf ty1) (Eval _ _) _ ty =>
      ∃ t v1,
      ty = ty1
      ∧ deref_loc ge ty1 m b ofs bf t v1
  | Epostincr _ (Eloc b ofs bf ty1) ty =>
      ∃ t v1,
      ty = ty1
      ∧ deref_loc ge ty m b ofs bf t v1
  | Ecomma (Eval _ _) r2 ty =>
      typeof r2 = ty
  | Eparen (Eval v1 ty1) ty2 _ =>
      ∃ v, sem_cast v1 ty1 ty2 m = some v
  | Ecall (Eval vf tyf) rargs _ =>
      exprlist_all_values rargs →
      ∃ tyargs tyres cconv fd vl,
         classify_fun tyf = fun_case_f tyargs tyres cconv
      ∧ Globalenvs.Genv.find_funct ge.genv_genv vf = some fd
      ∧ cast_arguments m rargs tyargs vl
      ∧ type_of_fundef fd = Tfunction tyargs tyres cconv
  | Ebuiltin ef tyargs rargs _ =>
      exprlist_all_values rargs →
      ∃ vargs, ∃ t, ∃ vres, ∃ m',
         cast_arguments m rargs tyargs vargs
      ∧ Events.external_call S ef ge vargs m t vres m'
  | _ => True

theorem lred_invert :
    ∀ l m l' m', lred ge e l m l' m' → invert_expr_prop ge S e l m := by
  intro l m l' m' h
  cases h
  case red_var_local => exact ⟨_, Or.inl (by assumption)⟩
  case red_var_global => exact ⟨_, Or.inr ⟨by assumption, by assumption⟩⟩
  case red_deref => exact ⟨_, _, rfl⟩
  case red_field_struct => exact ⟨_, _, rfl, _, _, _, by assumption, by assumption⟩
  case red_field_union => exact ⟨_, _, rfl, _, _, _, by assumption, by assumption⟩

theorem rred_invert :
    ∀ r m t r' m', rred ge S r m t r' m' → invert_expr_prop ge S e r m := by
  intro r m t r' m' h
  cases h <;>
    first
      | trivial
      | assumption
      | exact ⟨_, by assumption⟩
      | exact ⟨rfl, _, _, by assumption⟩
      | exact ⟨_, _, rfl, by assumption⟩
      | exact ⟨_, _, _, _, rfl, by assumption, by assumption⟩
      | exact fun _ => ⟨_, _, _, _, by assumption, by assumption⟩

theorem callred_invert :
    ∀ r fd args ty m,
    callred ge r m fd args ty →
    invert_expr_prop ge S e r m := by
  intro r fd args ty m h
  cases h
  rename_i vf tyf tyargs tyres cconv el hclass hfind htype hcast
  exact fun _ => ⟨tyargs, tyres, cconv, fd, args, hclass, hfind, hcast, htype⟩

-- Rocq: Scheme context_ind2 := Minimality for context Sort Prop
-- Rocq:   with contextlist_ind2 := Minimality for contextlist Sort Prop.
-- Rocq: Combined Scheme context_contextlist_ind from context_ind2, contextlist_ind2.
/-! Lean: the minimality schemes are theorems derived from the recursor `context.rec`;
`context_contextlist_ind` is their conjunction. -/
section SCHEMES

variable (P : kind → kind → (expr → expr) → Prop) (P0 : kind → (expr → exprlist) → Prop)
variable (h_top : ∀ k, P k k (fun x => x))
variable (h_deref : ∀ k C ty, context k RV C → P k RV C → P k LV (fun x => Ederef (C x) ty))
variable (h_field : ∀ k C f ty, context k RV C → P k RV C → P k LV (fun x => Efield (C x) f ty))
variable (h_rvalof : ∀ k C ty, context k LV C → P k LV C → P k RV (fun x => Evalof (C x) ty))
variable (h_addrof : ∀ k C ty, context k LV C → P k LV C → P k RV (fun x => Eaddrof (C x) ty))
variable (h_unop : ∀ k C op ty, context k RV C → P k RV C → P k RV (fun x => Eunop op (C x) ty))
variable (h_binop_left : ∀ k C op e2 ty, context k RV C → P k RV C → P k RV (fun x => Ebinop op (C x) e2 ty))
variable (h_binop_right : ∀ k C op e1 ty, context k RV C → P k RV C → P k RV (fun x => Ebinop op e1 (C x) ty))
variable (h_cast : ∀ k C ty, context k RV C → P k RV C → P k RV (fun x => Ecast (C x) ty))
variable (h_seqand : ∀ k C r2 ty, context k RV C → P k RV C → P k RV (fun x => Eseqand (C x) r2 ty))
variable (h_seqor : ∀ k C r2 ty, context k RV C → P k RV C → P k RV (fun x => Eseqor (C x) r2 ty))
variable (h_condition : ∀ k C r2 r3 ty, context k RV C → P k RV C → P k RV (fun x => Econdition (C x) r2 r3 ty))
variable (h_assign_left : ∀ k C e2 ty, context k LV C → P k LV C → P k RV (fun x => Eassign (C x) e2 ty))
variable (h_assign_right : ∀ k C e1 ty, context k RV C → P k RV C → P k RV (fun x => Eassign e1 (C x) ty))
variable (h_assignop_left : ∀ k C op e2 tyres ty, context k LV C → P k LV C → P k RV (fun x => Eassignop op (C x) e2 tyres ty))
variable (h_assignop_right : ∀ k C op e1 tyres ty, context k RV C → P k RV C → P k RV (fun x => Eassignop op e1 (C x) tyres ty))
variable (h_postincr : ∀ k C id ty, context k LV C → P k LV C → P k RV (fun x => Epostincr id (C x) ty))
variable (h_call_left : ∀ k C el ty, context k RV C → P k RV C → P k RV (fun x => Ecall (C x) el ty))
variable (h_call_right : ∀ k C e1 ty, contextlist k C → P0 k C → P k RV (fun x => Ecall e1 (C x) ty))
variable (h_builtin : ∀ k C ef tyargs ty, contextlist k C → P0 k C → P k RV (fun x => Ebuiltin ef tyargs (C x) ty))
variable (h_comma : ∀ k C e2 ty, context k RV C → P k RV C → P k RV (fun x => Ecomma (C x) e2 ty))
variable (h_paren : ∀ k C tycast ty, context k RV C → P k RV C → P k RV (fun x => Eparen (C x) tycast ty))
variable (h_list_head : ∀ k C el, context k RV C → P k RV C → P0 k (fun x => Econs (C x) el))
variable (h_list_tail : ∀ k C e1, contextlist k C → P0 k C → P0 k (fun x => Econs e1 (C x)))

include h_top h_deref h_field h_rvalof h_addrof h_unop h_binop_left h_binop_right h_cast h_seqand
  h_seqor h_condition h_assign_left h_assign_right h_assignop_left h_assignop_right h_postincr
  h_call_left h_call_right h_builtin h_comma h_paren h_list_head h_list_tail in
theorem context_ind2 : ∀ k1 k2 C, context k1 k2 C → P k1 k2 C := by
  intro k1 k2 C h
  induction h using context.rec (motive_2 := fun C _ => P0 k1 C) with
  | ctx_top => exact h_top k1
  | ctx_deref C ty h ih => exact h_deref k1 C ty h ih
  | ctx_field C f ty h ih => exact h_field k1 C f ty h ih
  | ctx_rvalof C ty h ih => exact h_rvalof k1 C ty h ih
  | ctx_addrof C ty h ih => exact h_addrof k1 C ty h ih
  | ctx_unop C op ty h ih => exact h_unop k1 C op ty h ih
  | ctx_binop_left C op e2 ty h ih => exact h_binop_left k1 C op e2 ty h ih
  | ctx_binop_right C op e1 ty h ih => exact h_binop_right k1 C op e1 ty h ih
  | ctx_cast C ty h ih => exact h_cast k1 C ty h ih
  | ctx_seqand C r2 ty h ih => exact h_seqand k1 C r2 ty h ih
  | ctx_seqor C r2 ty h ih => exact h_seqor k1 C r2 ty h ih
  | ctx_condition C r2 r3 ty h ih => exact h_condition k1 C r2 r3 ty h ih
  | ctx_assign_left C e2 ty h ih => exact h_assign_left k1 C e2 ty h ih
  | ctx_assign_right C e1 ty h ih => exact h_assign_right k1 C e1 ty h ih
  | ctx_assignop_left C op e2 tyres ty h ih => exact h_assignop_left k1 C op e2 tyres ty h ih
  | ctx_assignop_right C op e1 tyres ty h ih => exact h_assignop_right k1 C op e1 tyres ty h ih
  | ctx_postincr C id ty h ih => exact h_postincr k1 C id ty h ih
  | ctx_call_left C el ty h ih => exact h_call_left k1 C el ty h ih
  | ctx_call_right C e1 ty h ih => exact h_call_right k1 C e1 ty h ih
  | ctx_builtin C ef tyargs ty h ih => exact h_builtin k1 C ef tyargs ty h ih
  | ctx_comma C e2 ty h ih => exact h_comma k1 C e2 ty h ih
  | ctx_paren C tycast ty h ih => exact h_paren k1 C tycast ty h ih
  | ctx_list_head C el h ih => exact h_list_head k1 C el h ih
  | ctx_list_tail C e1 h ih => exact h_list_tail k1 C e1 h ih

include h_top h_deref h_field h_rvalof h_addrof h_unop h_binop_left h_binop_right h_cast h_seqand
  h_seqor h_condition h_assign_left h_assign_right h_assignop_left h_assignop_right h_postincr
  h_call_left h_call_right h_builtin h_comma h_paren h_list_head h_list_tail in
theorem contextlist_ind2 : ∀ k C, contextlist k C → P0 k C := by
  intro k C h
  induction h using contextlist.rec (motive_1 := fun k2 C _ => P k k2 C) with
  | ctx_top => exact h_top k
  | ctx_deref C ty h ih => exact h_deref k C ty h ih
  | ctx_field C f ty h ih => exact h_field k C f ty h ih
  | ctx_rvalof C ty h ih => exact h_rvalof k C ty h ih
  | ctx_addrof C ty h ih => exact h_addrof k C ty h ih
  | ctx_unop C op ty h ih => exact h_unop k C op ty h ih
  | ctx_binop_left C op e2 ty h ih => exact h_binop_left k C op e2 ty h ih
  | ctx_binop_right C op e1 ty h ih => exact h_binop_right k C op e1 ty h ih
  | ctx_cast C ty h ih => exact h_cast k C ty h ih
  | ctx_seqand C r2 ty h ih => exact h_seqand k C r2 ty h ih
  | ctx_seqor C r2 ty h ih => exact h_seqor k C r2 ty h ih
  | ctx_condition C r2 r3 ty h ih => exact h_condition k C r2 r3 ty h ih
  | ctx_assign_left C e2 ty h ih => exact h_assign_left k C e2 ty h ih
  | ctx_assign_right C e1 ty h ih => exact h_assign_right k C e1 ty h ih
  | ctx_assignop_left C op e2 tyres ty h ih => exact h_assignop_left k C op e2 tyres ty h ih
  | ctx_assignop_right C op e1 tyres ty h ih => exact h_assignop_right k C op e1 tyres ty h ih
  | ctx_postincr C id ty h ih => exact h_postincr k C id ty h ih
  | ctx_call_left C el ty h ih => exact h_call_left k C el ty h ih
  | ctx_call_right C e1 ty h ih => exact h_call_right k C e1 ty h ih
  | ctx_builtin C ef tyargs ty h ih => exact h_builtin k C ef tyargs ty h ih
  | ctx_comma C e2 ty h ih => exact h_comma k C e2 ty h ih
  | ctx_paren C tycast ty h ih => exact h_paren k C tycast ty h ih
  | ctx_list_head C el h ih => exact h_list_head k C el h ih
  | ctx_list_tail C e1 h ih => exact h_list_tail k C e1 h ih

include h_top h_deref h_field h_rvalof h_addrof h_unop h_binop_left h_binop_right h_cast h_seqand
  h_seqor h_condition h_assign_left h_assign_right h_assignop_left h_assignop_right h_postincr
  h_call_left h_call_right h_builtin h_comma h_paren h_list_head h_list_tail in
theorem context_contextlist_ind :
    (∀ k1 k2 C, context k1 k2 C → P k1 k2 C) ∧ (∀ k C, contextlist k C → P0 k C) :=
  ⟨context_ind2 P P0 h_top h_deref h_field h_rvalof h_addrof h_unop h_binop_left h_binop_right h_cast h_seqand h_seqor h_condition h_assign_left h_assign_right h_assignop_left h_assignop_right h_postincr h_call_left h_call_right h_builtin h_comma h_paren h_list_head h_list_tail,
   contextlist_ind2 P P0 h_top h_deref h_field h_rvalof h_addrof h_unop h_binop_left h_binop_right h_cast h_seqand h_seqor h_condition h_assign_left h_assign_right h_assignop_left h_assignop_right h_postincr h_call_left h_call_right h_builtin h_comma h_paren h_list_head h_list_tail⟩

end SCHEMES

-- Lean: the per-context case of `invert_expr_context` (Rocq: `destruct (C a); auto`).
local macro "invctx" C:ident ih:ident : tactic => `(tactic| (
  intro a m hinv
  have h := $ih:ident a m hinv
  simp only []
  cases hx : $C:ident a <;> rw [hx] at h <;> first | trivial | exact h.elim))

-- Lean: the same, when the context also has a left operand `e1` to case on.
local macro "invctxr" C:ident e1:ident ih:ident : tactic => `(tactic| (
  intro a m hinv
  have h := $ih:ident a m hinv
  simp only []
  cases $e1:ident <;> cases hx : $C:ident a <;> rw [hx] at h <;>
    first | trivial | exact h.elim))

set_option maxHeartbeats 4000000 in
theorem invert_expr_context :
    (∀ from_ to C, context from_ to C →
     ∀ a m,
     invert_expr_prop ge S e a m →
     invert_expr_prop ge S e (C a) m)
    ∧ (∀ from_ C, contextlist from_ C →
     ∀ a m,
     invert_expr_prop ge S e a m →
     ¬exprlist_all_values (C a)) := by
  refine context_contextlist_ind
    (fun _ _ C => ∀ a m, invert_expr_prop ge S e a m → invert_expr_prop ge S e (C a) m)
    (fun _ C => ∀ a m, invert_expr_prop ge S e a m → ¬exprlist_all_values (C a))
    ?top ?deref ?field ?rvalof ?addrof ?unop ?binop_left ?binop_right ?cast ?seqand ?seqor
    ?condition ?assign_left ?assign_right ?assignop_left ?assignop_right ?postincr ?call_left
    ?call_right ?builtin ?comma ?paren ?list_head ?list_tail
  case top => exact fun _ _ _ h => h
  case deref => intro _ C _ _ ih; invctx C ih
  case field => intro _ C _ _ _ ih; invctx C ih
  case rvalof => intro _ C _ _ ih; invctx C ih
  case addrof => intro _ C _ _ ih; invctx C ih
  case unop => intro _ C _ _ _ ih; invctx C ih
  case binop_left => intro _ C _ _ _ _ ih; invctx C ih
  case binop_right => intro _ C _ e1 _ _ ih; invctxr C e1 ih
  case cast => intro _ C _ _ ih; invctx C ih
  case seqand => intro _ C _ _ _ ih; invctx C ih
  case seqor => intro _ C _ _ _ ih; invctx C ih
  case condition => intro _ C _ _ _ _ ih; invctx C ih
  case assign_left => intro _ C _ _ _ ih; invctx C ih
  case assign_right => intro _ C e1 _ _ ih; invctxr C e1 ih
  case assignop_left => intro _ C _ _ _ _ _ ih; invctx C ih
  case assignop_right => intro _ C _ e1 _ _ _ ih; invctxr C e1 ih
  case postincr => intro _ C _ _ _ ih; invctx C ih
  case call_left => intro _ C _ _ _ ih; invctx C ih
  case call_right =>
      intro _ C e1 _ _ ih a m hinv
      have h := ih a m hinv
      simp only []
      cases e1 <;> first | trivial | (intro hall; exact absurd hall h)
  case builtin =>
      intro _ C _ _ _ _ ih a m hinv
      have h := ih a m hinv
      intro hall
      exact absurd hall h
  case comma => intro _ C _ _ _ ih; invctx C ih
  case paren => intro _ C _ _ _ ih; invctx C ih
  case list_head =>
      intro _ C _ _ ih a m hinv
      have h := ih a m hinv
      simp only []
      intro hall
      cases hx : C a <;> rw [hx] at h hall <;> first | exact hall | exact h.elim
  case list_tail =>
      intro _ C e1 _ ih a m hinv
      have h := ih a m hinv
      simp only []
      intro hall
      cases e1 <;> first | exact hall | exact h hall

theorem imm_safe_inv :
    ∀ k a m,
    imm_safe ge e S k a m →
    match a with
    | Eloc _ _ _ _ => True
    | Eval _ _ => True
    | _ => invert_expr_prop ge S e a m := by
  intro k a m h
  have key : invert_expr_prop ge S e a m ∨ (∃ b ofs bf ty, a = Eloc b ofs bf ty) ∨
      (∃ v ty, a = Eval v ty) := by
    cases h with
    | imm_safe_val v ty => exact .inr (.inr ⟨v, ty, rfl⟩)
    | imm_safe_loc b ofs bf ty => exact .inr (.inl ⟨b, ofs, bf, ty, rfl⟩)
    | imm_safe_lred to C a0 m0 a' m' hred hctx =>
      exact .inl ((invert_expr_context ge S e).1 _ _ _ hctx a0 m
        (lred_invert ge S e _ _ _ _ hred))
    | imm_safe_rred to C a0 m0 t a' m' hred hctx =>
      exact .inl ((invert_expr_context ge S e).1 _ _ _ hctx a0 m
        (rred_invert ge S e _ _ _ _ _ hred))
    | imm_safe_callred to C a0 m0 fd args ty hred hctx =>
      exact .inl ((invert_expr_context ge S e).1 _ _ _ hctx a0 m
        (callred_invert ge S e _ _ _ _ _ hred))
  rcases key with hinv | ⟨b, ofs, bf, ty, rfl⟩ | ⟨v, ty, rfl⟩
  · cases a <;> first | trivial | exact hinv
  · trivial
  · trivial

theorem safe_inv :
    ∀ k C f a K m,
    safe ge S (ExprState f (C a) K e m) →
    context k RV C →
    match a with
    | Eloc _ _ _ _ => True
    | Eval _ _ => True
    | _ => invert_expr_prop ge S e a m := by
  intro k C f a K m hsafe hctx
  exact imm_safe_inv ge S e k a m (safe_imm_safe ge S f C a K e m k hsafe hctx)

end INVERSION_LEMMAS

/-! # Correctness of the strategy. -/

section SIMPLE_EVAL

variable (f : function)
variable (k : cont)
variable (e : env)
variable (m : Mem.mem)

-- Lean: proof helpers with implicit arguments (the proofs below come from the previous port);
-- the Rocq statements follow them.
private theorem ctx_compose {k2 k3 : kind} {C2 : expr → expr} (h2 : context k2 k3 C2)
    {k1 : kind} {C1 : expr → expr} (h1 : context k1 k2 C1) :
    context k1 k3 (fun x => C2 (C1 x)) :=
  context_compose k2 k3 C2 h2 k1 C1 h1

-- Lean: see `ctx_compose`.
private theorem safe_imm_safe' {S : ExtSpec} {ge : genv} {f : function}
    {C : expr → expr} {a : expr} {k : cont} {e : env} {m : Mem.mem} {K : kind}
    (hsafe : safe ge S (ExprState f (C a) k e m)) (hctx : context K RV C) :
    imm_safe ge e S K a m :=
  safe_imm_safe ge S f C a k e m K hsafe hctx

-- Lean: see `ctx_compose`.
private theorem safe_expr_kind' {S : ExtSpec} {ge : genv} {frm : kind}
    {C : expr → expr} {f : function} {a : expr} {k : cont} {e : env} {m : Mem.mem}
    (hctx : context frm RV C) (hsafe : safe ge S (ExprState f (C a) k e m)) :
    expr_kind a = frm :=
  safe_expr_kind ge S frm C f a k e m hctx hsafe

-- Lean: `imm_safe_inv` with the two excluded shapes as hypotheses.
private theorem imm_safe_invert {S : ExtSpec} {ge : genv} {e : env}
    {k : kind} {a : expr} {m : Mem.mem} (h : imm_safe ge e S k a m)
    (hLoc : ∀ b ofs bf ty, a ≠ Eloc b ofs bf ty)
    (hVal : ∀ v ty, a ≠ Eval v ty) : invert_expr_prop ge S e a m := by
  have := imm_safe_inv ge S e k a m h
  cases a <;> first | exact this | exact absurd rfl (hLoc _ _ _ _) | exact absurd rfl (hVal _ _)

private theorem star_lred {S : ExtSpec} {ge : genv} {f : function}
    {a a' : expr} {k : cont} {e : env} {m m' : Mem.mem} {C : expr → expr}
    (hr : lred ge e a m a' m') (hC : context .LV .RV C) :
    star (Csem.step · S) ge (.ExprState f (C a) k e m) Events.E0
      (.ExprState f (C a') k e m') :=
  star_one' (.inl (.step_lred C f a k e m a' m' hr hC))

private theorem star_rred {S : ExtSpec} {ge : genv} {f : function}
    {a a' : expr} {k : cont} {e : env} {m m' : Mem.mem} {t : Events.trace}
    {C : expr → expr} (hr : rred ge S a m t a' m') (hC : context .RV .RV C) :
    star (Csem.step · S) ge (.ExprState f (C a) k e m) t
      (.ExprState f (C a') k e m') :=
  star_one' (.inl (.step_rred C f a k e m t a' m' hr hC))

private theorem eval_simple_rvalue.steps {S : ExtSpec} {ge : genv} {f : function}
    {k : cont} {e : env} {m : Mem.mem} {a : expr} {v : val}
    (h : eval_simple_rvalue ge e m a v) : ∀ (C : expr → expr),
    context .RV .RV C →
    star (Csem.step · S) ge (.ExprState f (C a) k e m) Events.E0
      (.ExprState f (C (.Eval v a.typeof)) k e m) := by
  induction h using eval_simple_rvalue.rec
    (motive_1 := fun a b ofs bf _ => ∀ (C : expr → expr),
      context .LV .RV C →
      star (Csem.step · S) ge (.ExprState f (C a) k e m) Events.E0
        (.ExprState f (C (.Eloc b ofs bf a.typeof)) k e m)) with
  | esr_val => intro C hC; exact star_refl _
  | esr_rvalof b ofs bf l ty v hL hty _ hderef ih =>
      intro C hC
      subst ty
      have hctx : context .LV .RV (fun x => C (.Evalof x l.typeof)) :=
        ctx_compose hC
          (.ctx_rvalof .LV (fun x => x) l.typeof (.ctx_top .LV))
      have hsteps := ih _ hctx
      have hlast : star (Csem.step · S) ge
          (.ExprState f (C (.Evalof (.Eloc b ofs bf l.typeof) l.typeof)) k e m) Events.E0
          (.ExprState f (C (.Eval v l.typeof)) k e m) :=
        star_rred (.red_rvalof b ofs bf l.typeof m Events.E0 v hderef) hC
      change star (Csem.step · S) ge _ Events.E0
        (.ExprState f (C (.Eval v l.typeof)) k e m)
      simpa [Events.E0] using star_trans' hsteps hlast
  | esr_addrof b ofs l ty hL ih =>
      intro C hC
      have hctx : context .LV .RV (fun x => C (.Eaddrof x ty)) :=
        ctx_compose hC
          (.ctx_addrof .LV (fun x => x) ty (.ctx_top .LV))
      have hsteps := ih _ hctx
      have hlast : star (Csem.step · S) ge
          (.ExprState f (C (.Eaddrof (.Eloc b ofs .Full l.typeof) ty)) k e m) Events.E0
          (.ExprState f (C (.Eval (.Vptr b ofs) ty)) k e m) :=
        star_rred (.red_addrof b ofs l.typeof ty m) hC
      simpa [expr.typeof, Events.E0] using star_trans' hsteps hlast
  | esr_unop op r ty v1 v _ hop ih =>
      intro C hC
      have hctx : context .RV .RV (fun x => C (.Eunop op x ty)) :=
        ctx_compose hC
          (.ctx_unop .RV (fun x => x) op ty (.ctx_top .RV))
      have hsteps := ih _ hctx
      have hlast : star (Csem.step · S) ge
          (.ExprState f (C (.Eunop op (.Eval v1 r.typeof) ty)) k e m) Events.E0
          (.ExprState f (C (.Eval v ty)) k e m) :=
        star_rred (.red_unop op v1 r.typeof ty m v hop) hC
      change star (Csem.step · S) ge _ Events.E0
        (.ExprState f (C (.Eval v ty)) k e m)
      simpa [Events.E0] using star_trans' hsteps hlast
  | esr_binop op r1 r2 ty v1 v2 v _ _ hop ih1 ih2 =>
      intro C hC
      have hc1 : context .RV .RV (fun x => C (.Ebinop op x r2 ty)) :=
        ctx_compose hC
          (.ctx_binop_left .RV (fun x => x) op r2 ty (.ctx_top .RV))
      have hs1 := ih1 _ hc1
      have hc2 : context .RV .RV
          (fun x => C (.Ebinop op (.Eval v1 r1.typeof) x ty)) :=
        ctx_compose hC
          (.ctx_binop_right .RV (fun x => x) op (.Eval v1 r1.typeof) ty
          (.ctx_top .RV))
      have hs2 := ih2 _ hc2
      have hs3 : star (Csem.step · S) ge
          (.ExprState f (C (.Ebinop op (.Eval v1 r1.typeof) (.Eval v2 r2.typeof) ty)) k e m)
            Events.E0 (.ExprState f (C (.Eval v ty)) k e m) :=
        star_rred (.red_binop op v1 r1.typeof v2 r2.typeof ty m v hop) hC
      change star (Csem.step · S) ge _ Events.E0
        (.ExprState f (C (.Eval v ty)) k e m)
      simpa [Events.E0, List.append_assoc] using star_trans' hs1 (star_trans' hs2 hs3)
  | esr_cast ty r v1 v _ hcast ih =>
      intro C hC
      have hctx : context .RV .RV (fun x => C (.Ecast x ty)) :=
        ctx_compose hC
          (.ctx_cast .RV (fun x => x) ty (.ctx_top .RV))
      have hsteps := ih _ hctx
      have hlast : star (Csem.step · S) ge
          (.ExprState f (C (.Ecast (.Eval v1 r.typeof) ty)) k e m) Events.E0
          (.ExprState f (C (.Eval v ty)) k e m) :=
        star_rred (.red_cast ty v1 r.typeof m v hcast) hC
      change star (Csem.step · S) ge _ Events.E0
        (.ExprState f (C (.Eval v ty)) k e m)
      simpa [Events.E0] using star_trans' hsteps hlast
  | esr_sizeof ty1 ty =>
      intro C hC
      exact star_rred (.red_sizeof ty1 ty m) hC
  | esr_alignof ty1 ty =>
      intro C hC
      exact star_rred (.red_alignof ty1 ty m) hC
  | esl_loc => exact star_refl _
  | esl_var_local x ty b hget =>
      exact star_lred (.red_var_local x ty m b hget) (by assumption)
  | esl_var_global x ty b hnone hfind =>
      exact star_lred (.red_var_global x ty m b hnone hfind) (by assumption)
  | esl_deref r ty b ofs _ ih =>
      rename_i C hC
      have hctx : context .RV .RV (fun x => C (.Ederef x ty)) :=
        ctx_compose hC
          (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV))
      have hsteps := ih _ hctx
      have hlast : star (Csem.step · S) ge
          (.ExprState f (C (.Ederef (.Eval (.Vptr b ofs) r.typeof) ty)) k e m) Events.E0
          (.ExprState f (C (.Eloc b ofs .Full ty)) k e m) :=
        star_lred (.red_deref b ofs r.typeof ty m) hC
      simpa [expr.typeof, Events.E0] using star_trans' hsteps hlast
  | esl_field_struct r fld ty b ofs id co attr delta bf _ hty hco hoff ih =>
      rename_i C hC
      have hctx : context .RV .RV (fun x => C (.Efield x fld ty)) :=
        ctx_compose hC
          (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
      have hsteps := ih _ hctx
      rw [hty] at hsteps
      have hlast : star (Csem.step · S) ge
          (.ExprState f (C (.Efield (.Eval (.Vptr b ofs) (.Tstruct id attr)) fld ty)) k e m)
            Events.E0 (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m) :=
        star_lred (.red_field_struct b ofs id co attr fld ty m delta bf hco hoff) hC
      change star (Csem.step · S) ge _ Events.E0
        (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m)
      simpa [Events.E0] using star_trans' hsteps hlast
  | esl_field_union r fld ty b ofs id co attr delta bf _ hty hoff hco ih =>
      rename_i C hC
      have hctx : context .RV .RV (fun x => C (.Efield x fld ty)) :=
        ctx_compose hC
          (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
      have hsteps := ih _ hctx
      rw [hty] at hsteps
      have hlast : star (Csem.step · S) ge
          (.ExprState f (C (.Efield (.Eval (.Vptr b ofs) (.Tunion id attr)) fld ty)) k e m)
            Events.E0 (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m) :=
        star_lred (.red_field_union b ofs id co attr fld ty m delta bf hco hoff) hC
      change star (Csem.step · S) ge _ Events.E0
        (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m)
      simpa [Events.E0] using star_trans' hsteps hlast

private theorem eval_simple_lvalue.steps {S : ExtSpec} {ge : genv} {f : function}
    {k : cont} {e : env} {m : Mem.mem} {a : expr} {b : block} {ofs : Ptrofs}
    {bf : bitfield} (h : eval_simple_lvalue ge e m a b ofs bf) (C : expr → expr)
    (hC : context .LV .RV C) :
    star (Csem.step · S) ge (.ExprState f (C a) k e m) Events.E0
      (.ExprState f (C (.Eloc b ofs bf a.typeof)) k e m) := by
  cases h with
  | esl_loc => exact star_refl _
  | esl_var_local x ty b hget =>
      exact star_lred (.red_var_local x ty m b hget) hC
  | esl_var_global x ty b hnone hfind =>
      exact star_lred (.red_var_global x ty m b hnone hfind) hC
  | esl_deref r ty b ofs hr =>
      have hctx : context .RV .RV (fun x => C (.Ederef x ty)) :=
        ctx_compose hC
          (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV))
      have hsteps := eval_simple_rvalue.steps (S := S) (f := f) (k := k) hr _ hctx
      have hlast : star (Csem.step · S) ge
          (.ExprState f (C (.Ederef (.Eval (.Vptr b ofs) r.typeof) ty)) k e m) Events.E0
          (.ExprState f (C (.Eloc b ofs .Full ty)) k e m) :=
        star_lred (.red_deref b ofs r.typeof ty m) hC
      change star (Csem.step · S) ge _ Events.E0
        (.ExprState f (C (.Eloc b ofs .Full ty)) k e m)
      simpa [Events.E0] using star_trans' hsteps hlast
  | esl_field_struct r fld ty b ofs id co attr delta bf hr hty hco hoff =>
      have hctx : context .RV .RV (fun x => C (.Efield x fld ty)) :=
        ctx_compose hC
          (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
      have hsteps := eval_simple_rvalue.steps (S := S) (f := f) (k := k) hr _ hctx
      rw [hty] at hsteps
      have hlast : star (Csem.step · S) ge
          (.ExprState f (C (.Efield (.Eval (.Vptr b ofs) (.Tstruct id attr)) fld ty)) k e m)
            Events.E0 (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m) :=
        star_lred (.red_field_struct b ofs id co attr fld ty m delta bf hco hoff) hC
      change star (Csem.step · S) ge _ Events.E0
        (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m)
      simpa [Events.E0] using star_trans' hsteps hlast
  | esl_field_union r fld ty b ofs id co attr delta bf hr hty hoff hco =>
      have hctx : context .RV .RV (fun x => C (.Efield x fld ty)) :=
        ctx_compose hC
          (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
      have hsteps := eval_simple_rvalue.steps (S := S) (f := f) (k := k) hr _ hctx
      rw [hty] at hsteps
      have hlast : star (Csem.step · S) ge
          (.ExprState f (C (.Efield (.Eval (.Vptr b ofs) (.Tunion id attr)) fld ty)) k e m)
            Events.E0 (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m) :=
        star_lred (.red_field_union b ofs id co attr fld ty m delta bf hco hoff) hC
      change star (Csem.step · S) ge _ Events.E0
        (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m)
      simpa [Events.E0] using star_trans' hsteps hlast

theorem eval_simple_steps :
    (∀ a v, eval_simple_rvalue ge e m a v →
     ∀ C, context RV RV C →
     star (Csem.step · S) ge (ExprState f (C a) k e m)
                    Events.E0 (ExprState f (C (Eval v (typeof a))) k e m))
    ∧ (∀ a b ofs bf, eval_simple_lvalue ge e m a b ofs bf →
     ∀ C, context LV RV C →
     star (Csem.step · S) ge (ExprState f (C a) k e m)
                    Events.E0 (ExprState f (C (Eloc b ofs bf (typeof a))) k e m)) :=
  ⟨fun _ _ h C hC => (eval_simple_rvalue.steps (S := S) (f := f) (k := k) h C hC),
   fun _ _ _ _ h C hC =>
     (eval_simple_lvalue.steps (S := S) (f := f) (k := k) h C hC)⟩

theorem eval_simple_rvalue_steps :
    ∀ a v, eval_simple_rvalue ge e m a v →
    ∀ C, context RV RV C →
    star (Csem.step · S) ge (ExprState f (C a) k e m)
                  Events.E0 (ExprState f (C (Eval v (typeof a))) k e m) :=
  (eval_simple_steps ge S f k e m).1

theorem eval_simple_lvalue_steps :
    ∀ a b ofs bf, eval_simple_lvalue ge e m a b ofs bf →
    ∀ C, context LV RV C →
    star (Csem.step · S) ge (ExprState f (C a) k e m)
                  Events.E0 (ExprState f (C (Eloc b ofs bf (typeof a))) k e m) :=
  (eval_simple_steps ge S f k e m).2

theorem eval_simple_rvalue_safe :
    ∀ C a v,
    eval_simple_rvalue ge e m a v →
    context RV RV C → safe ge S (ExprState f (C a) k e m) →
    safe ge S (ExprState f (C (Eval v (typeof a))) k e m) := by
  intro C a v h hC hs
  exact safe_steps ge S _ _ hs (eval_simple_rvalue_steps ge S f k e m a v h C hC)

theorem eval_simple_lvalue_safe :
    ∀ C a b ofs bf,
    eval_simple_lvalue ge e m a b ofs bf →
    context LV RV C → safe ge S (ExprState f (C a) k e m) →
    safe ge S (ExprState f (C (Eloc b ofs bf (typeof a))) k e m) := by
  intro C a b ofs bf h hC hs
  exact safe_steps ge S _ _ hs (eval_simple_lvalue_steps ge S f k e m a b ofs bf h C hC)

-- Lean: the two corollaries in the dot-notation form used by the proofs below.
private theorem eval_simple_rvalue.safe {S : ExtSpec} {ge : genv} {f : function}
    {k : cont} {e : env} {m : Mem.mem} {a : expr} {v : val}
    (h : eval_simple_rvalue ge e m a v) (C : expr → expr)
    (hC : context .RV .RV C) (hs : safe ge S (.ExprState f (C a) k e m)) :
    safe ge S (.ExprState f (C (.Eval v a.typeof)) k e m) :=
  eval_simple_rvalue_safe ge S f k e m C a v h hC hs

-- Lean: see `eval_simple_rvalue.safe`.
private theorem eval_simple_lvalue.safe {S : ExtSpec} {ge : genv} {f : function}
    {k : cont} {e : env} {m : Mem.mem} {a : expr} {b : block} {ofs : Ptrofs}
    {bf : bitfield} (h : eval_simple_lvalue ge e m a b ofs bf) (C : expr → expr)
    (hC : context .LV .RV C) (hs : safe ge S (.ExprState f (C a) k e m)) :
    safe ge S (.ExprState f (C (.Eloc b ofs bf a.typeof)) k e m) :=
  eval_simple_lvalue_safe ge S f k e m C a b ofs bf h hC hs


-- Lean: base cases of `simple_can_eval` (previous port).

private theorem simpleCanEval_sizeof (ge : genv) (e : env) (m : Mem.mem) (ty1 ty : type) :
    ∃ v, eval_simple_rvalue ge e m (.Esizeof ty1 ty) v :=
  ⟨Values.Vptrofs (Ptrofs.repr (sizeof ge.genv_cenv ty1)), .esr_sizeof ty1 ty⟩

private theorem simpleCanEval_alignof (ge : genv) (e : env) (m : Mem.mem) (ty1 ty : type) :
    ∃ v, eval_simple_rvalue ge e m (.Ealignof ty1 ty) v :=
  ⟨Values.Vptrofs (Ptrofs.repr (alignof ge.genv_cenv ty1)), .esr_alignof ty1 ty⟩

private theorem simpleCanEval_var_local {ge : genv} {e : env} {m : Mem.mem}
    {x : AST.ident} {ty : type} {b : block} (h : e.get x = some (b, ty)) :
    ∃ b ofs bf, eval_simple_lvalue ge e m (.Evar x ty) b ofs bf :=
  ⟨b, Ptrofs.zero, .Full, .esl_var_local x ty b h⟩

private theorem simpleCanEval_var_global {ge : genv} {e : env} {m : Mem.mem}
    {x : AST.ident} {ty : type} {b : block} (hn : e.get x = none)
    (hf : Globalenvs.Genv.find_symbol ge.genv_genv x = some b) :
    ∃ b ofs bf, eval_simple_lvalue ge e m (.Evar x ty) b ofs bf :=
  ⟨b, Ptrofs.zero, .Full, .esl_var_global x ty b hn hf⟩

/-- The variable inversion packaged in exactly the form consumed by the
variable branch of `simple_can_eval`. -/
private theorem simpleCanEval_var_of_inversion {ge : genv} {e : env} {m : Mem.mem}
    {x : AST.ident} {ty : type}
    (h : ∃ b, e.get x = some (b, ty) ∨
      (e.get x = none ∧ Globalenvs.Genv.find_symbol ge.genv_genv x = some b)) :
    ∃ b ofs bf, eval_simple_lvalue ge e m (.Evar x ty) b ofs bf := by
  obtain ⟨b, h | ⟨hn, hf⟩⟩ := h
  · exact simpleCanEval_var_local h
  · exact simpleCanEval_var_global hn hf


private theorem simpleCanEval {S : ExtSpec} {ge : genv} {f : function}
    {k : cont} {e : env} {m : Mem.mem} (a : expr) :
    ∀ (frm : kind) (C : expr → expr), simple a = true → context frm .RV C →
      safe ge S (.ExprState f (C a) k e m) →
      match frm with
      | .LV => ∃ b ofs bf, eval_simple_lvalue ge e m a b ofs bf
      | .RV => ∃ v, eval_simple_rvalue ge e m a v := by
  intro frm C
  induction a using expr.rec (motive_2 := fun _ => True) generalizing frm C with
  | Eval v ty =>
      intro hs hC hsafe
      have hk := safe_expr_kind' hC hsafe
      cases frm <;> simp [expr_kind] at hk ⊢
      exact ⟨v, .esr_val v ty⟩
  | Evar x ty =>
      intro hs hC hsafe
      have hk := safe_expr_kind' hC hsafe
      cases frm <;> simp [expr_kind] at hk ⊢
      have hi := imm_safe_invert
        (safe_imm_safe' hsafe hC) (by simp) (by simp)
      exact simpleCanEval_var_of_inversion hi
  | Efield l fld ty ih =>
      intro hs hC hsafe
      have hk := safe_expr_kind' hC hsafe
      cases frm <;> simp [expr_kind] at hk ⊢
      have hctx : context .RV .RV (fun x => C (.Efield x fld ty)) :=
        ctx_compose hC (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
      obtain ⟨v, hv⟩ := ih .RV _ (by simpa [simple] using hs) hctx hsafe
      have hsafe' := hv.safe _ hctx hsafe
      have hi := imm_safe_invert
        (safe_imm_safe' hsafe' hC) (by simp) (by simp)
      obtain ⟨b, ofs, rfl, hi⟩ := hi
      cases hty : l.typeof <;> simp [hty] at hi
      case Tstruct id attr =>
        obtain ⟨co, hco, delta, bf, hoff⟩ := hi
        exact ⟨b, Ptrofs.add ofs (Ptrofs.repr delta), bf,
          .esl_field_struct l fld ty b ofs id co attr delta bf hv hty hco hoff⟩
      case Tunion id attr =>
        obtain ⟨co, hco, delta, bf, hoff⟩ := hi
        exact ⟨b, Ptrofs.add ofs (Ptrofs.repr delta), bf,
          .esl_field_union l fld ty b ofs id co attr delta bf hv hty hoff hco⟩
  | Evalof l ty ih =>
      intro hs hC hsafe
      have hk := safe_expr_kind' hC hsafe
      cases frm <;> simp [expr_kind] at hk ⊢
      have hs' : simple l = true ∧ type_is_volatile l.typeof = false := by
        simpa [simple, Bool.not_eq_true] using hs
      have hctx : context .LV .RV (fun x => C (.Evalof x ty)) :=
        ctx_compose hC (.ctx_rvalof .LV (fun x => x) ty (.ctx_top .LV))
      obtain ⟨b, ofs, bf, hl⟩ := ih .LV _ hs'.1 hctx hsafe
      have hsafe' := hl.safe _ hctx hsafe
      have hi := imm_safe_invert
        (safe_imm_safe' hsafe' hC) (by simp) (by simp)
      obtain ⟨hty, t, v, hderef⟩ := hi
      have hnvty : type_is_volatile ty = false := by simpa [← hty] using hs'.2
      have ht : t = Events.E0 := by
        cases hderef with
        | deref_loc_value => rfl
        | deref_loc_volatile _ _ _ _ hvol _ =>
            rw [hnvty] at hvol
            contradiction
        | deref_loc_reference => rfl
        | deref_loc_copy => rfl
        | deref_loc_bitfield => rfl
      subst t
      exact ⟨v, .esr_rvalof b ofs bf l ty v hl hty.symm hnvty hderef⟩
  | Ederef r ty ih =>
      intro hs hC hsafe
      have hk := safe_expr_kind' hC hsafe
      cases frm <;> simp [expr_kind] at hk ⊢
      have hctx : context .RV .RV (fun x => C (.Ederef x ty)) :=
        ctx_compose hC (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV))
      obtain ⟨v, hv⟩ := ih .RV _ (by simpa [simple] using hs) hctx hsafe
      have hsafe' := hv.safe _ hctx hsafe
      have hi := imm_safe_invert
        (safe_imm_safe' hsafe' hC) (by simp) (by simp)
      obtain ⟨b, ofs, rfl⟩ := hi
      exact ⟨b, ofs, .Full, .esl_deref r ty b ofs hv⟩
  | Eaddrof l ty ih =>
      intro hs hC hsafe
      have hk := safe_expr_kind' hC hsafe
      cases frm <;> simp [expr_kind] at hk ⊢
      have hctx : context .LV .RV (fun x => C (.Eaddrof x ty)) :=
        ctx_compose hC (.ctx_addrof .LV (fun x => x) ty (.ctx_top .LV))
      obtain ⟨b, ofs, bf, hl⟩ := ih .LV _ (by simpa [simple] using hs) hctx hsafe
      have hsafe' := hl.safe _ hctx hsafe
      have hi := imm_safe_invert
        (safe_imm_safe' hsafe' hC) (by simp) (by simp)
      subst bf
      exact ⟨.Vptr b ofs, .esr_addrof b ofs l ty hl⟩
  | Eunop op r ty ih =>
      intro hs hC hsafe
      have hk := safe_expr_kind' hC hsafe
      cases frm <;> simp [expr_kind] at hk ⊢
      have hctx : context .RV .RV (fun x => C (.Eunop op x ty)) :=
        ctx_compose hC (.ctx_unop .RV (fun x => x) op ty (.ctx_top .RV))
      obtain ⟨v1, hv1⟩ := ih .RV _ (by simpa [simple] using hs) hctx hsafe
      have hsafe' := hv1.safe _ hctx hsafe
      obtain ⟨v, hop⟩ := imm_safe_invert
        (safe_imm_safe' hsafe' hC) (by simp) (by simp)
      exact ⟨v, .esr_unop op r ty v1 v hv1 hop⟩
  | Ebinop op r1 r2 ty ih1 ih2 =>
      intro hs hC hsafe
      have hk := safe_expr_kind' hC hsafe
      cases frm <;> simp [expr_kind] at hk ⊢
      have hs' : simple r1 = true ∧ simple r2 = true := by simpa [simple] using hs
      have hctx1 : context .RV .RV (fun x => C (.Ebinop op x r2 ty)) :=
        ctx_compose hC
          (.ctx_binop_left .RV (fun x => x) op r2 ty (.ctx_top .RV))
      obtain ⟨v1, hv1⟩ := ih1 .RV _ hs'.1 hctx1 hsafe
      have hsafe1 := hv1.safe _ hctx1 hsafe
      have hctx2 : context .RV .RV (fun x => C (.Ebinop op (.Eval v1 r1.typeof) x ty)) :=
        ctx_compose hC
          (.ctx_binop_right .RV (fun x => x) op (.Eval v1 r1.typeof) ty (.ctx_top .RV))
      obtain ⟨v2, hv2⟩ := ih2 .RV _ hs'.2 hctx2 hsafe1
      have hsafe2 := hv2.safe _ hctx2 hsafe1
      obtain ⟨v, hop⟩ := imm_safe_invert
        (safe_imm_safe' hsafe2 hC) (by simp) (by simp)
      exact ⟨v, .esr_binop op r1 r2 ty v1 v2 v hv1 hv2 hop⟩
  | Ecast r ty ih =>
      intro hs hC hsafe
      have hk := safe_expr_kind' hC hsafe
      cases frm <;> simp [expr_kind] at hk ⊢
      have hctx : context .RV .RV (fun x => C (.Ecast x ty)) :=
        ctx_compose hC (.ctx_cast .RV (fun x => x) ty (.ctx_top .RV))
      obtain ⟨v1, hv1⟩ := ih .RV _ (by simpa [simple] using hs) hctx hsafe
      have hsafe' := hv1.safe _ hctx hsafe
      obtain ⟨v, hcast⟩ := imm_safe_invert
        (safe_imm_safe' hsafe' hC) (by simp) (by simp)
      exact ⟨v, .esr_cast ty r v1 v hv1 hcast⟩
  | Esizeof ty1 ty =>
      intro hs hC hsafe
      have hk := safe_expr_kind' hC hsafe
      cases frm <;> simp [expr_kind] at hk ⊢
      exact simpleCanEval_sizeof ge e m ty1 ty
  | Ealignof ty1 ty =>
      intro hs hC hsafe
      have hk := safe_expr_kind' hC hsafe
      cases frm <;> simp [expr_kind] at hk ⊢
      exact simpleCanEval_alignof ge e m ty1 ty
  | Eloc b ofs bf ty =>
      intro hs hC hsafe
      have hk := safe_expr_kind' hC hsafe
      cases frm <;> simp [expr_kind] at hk ⊢
      exact ⟨b, ofs, bf, .esl_loc b ofs ty bf⟩
  | Eseqand | Eseqor | Econdition | Eassign | Eassignop | Epostincr | Ecomma |
    Ecall | Ebuiltin | Eparen =>
      intros
      simp_all [simple]
  | Enil => trivial
  | Econs => trivial


theorem simple_can_eval :
    ∀ a from_ C,
    simple a = true → context from_ RV C → safe ge S (ExprState f (C a) k e m) →
    match from_ with
    | LV => ∃ b ofs bf, eval_simple_lvalue ge e m a b ofs bf
    | RV => ∃ v, eval_simple_rvalue ge e m a v := by
  intro a from_ C hs hC hsafe
  have := simpleCanEval (S := S) (ge := ge) (f := f) (k := k) (e := e) (m := m) a from_ C hs hC hsafe
  cases from_ <;> exact this

theorem simple_can_eval_rval :
    ∀ r C,
    simple r = true → context RV RV C → safe ge S (ExprState f (C r) k e m) →
    ∃ v, eval_simple_rvalue ge e m r v
         ∧ safe ge S (ExprState f (C (Eval v (typeof r))) k e m) := by
  intro r C hs hC hsafe
  obtain ⟨v, hv⟩ := simple_can_eval ge S f k e m r RV C hs hC hsafe
  exact ⟨v, hv, hv.safe C hC hsafe⟩

theorem simple_can_eval_lval :
    ∀ l C,
    simple l = true → context LV RV C → safe ge S (ExprState f (C l) k e m) →
    ∃ b ofs bf, eval_simple_lvalue ge e m l b ofs bf
          ∧ safe ge S (ExprState f (C (Eloc b ofs bf (typeof l))) k e m) := by
  intro l C hs hC hsafe
  obtain ⟨b, ofs, bf, hv⟩ := simple_can_eval ge S f k e m l LV C hs hC hsafe
  exact ⟨b, ofs, bf, hv, hv.safe C hC hsafe⟩

def rval_list (vl : List val) (rl : exprlist) : exprlist :=
  match vl, rl with
  | v1 :: vl', Econs r1 rl' => Econs (Eval v1 (typeof r1)) (rval_list vl' rl')
  | _, _ => Enil

inductive eval_simple_list' : exprlist → List val → Prop where
  | esrl'_nil :
      eval_simple_list' Enil []
  | esrl'_cons : ∀ r rl v vl,
      eval_simple_rvalue ge e m r v →
      eval_simple_list' rl vl →
      eval_simple_list' (Econs r rl) (v :: vl)

theorem eval_simple_list_implies :
    ∀ rl tyl vl,
    eval_simple_list ge e m rl tyl vl →
    ∃ vl', cast_arguments m (rval_list vl' rl) tyl vl ∧ eval_simple_list' ge e m rl vl' := by
  intro rl tyl vl h
  induction h with
  | esrl_nil => exact ⟨[], .cast_args_nil, .esrl'_nil⟩
  | esrl_cons r rl ty tyl v vl vraw hr hcast _ ih =>
      obtain ⟨raw, hargs, hraw⟩ := ih
      exact ⟨vraw :: raw, .cast_args_cons vraw (typeof r) (rval_list raw rl) ty tyl v vl
        hcast hargs, .esrl'_cons r rl vraw raw hr hraw⟩

theorem can_eval_simple_list :
    ∀ rl vl,
    eval_simple_list' ge e m rl vl →
    ∀ tyl vl',
    cast_arguments m (rval_list vl rl) tyl vl' →
    eval_simple_list ge e m rl tyl vl' := by
  intro rl vl h
  induction h with
  | esrl'_nil =>
      intro tyl vl' hcast
      cases hcast
      exact .esrl_nil
  | esrl'_cons r rl v raw hr hraw ih =>
      intro tyl vl' hcast
      cases hcast with
      | cast_args_cons _ _ _ ty tys value vals hval htail =>
          exact .esrl_cons r rl ty tys value vals v hr hval (ih _ _ htail)

def exprlist_app (rl1 rl2 : exprlist) : exprlist :=
  match rl1 with
  | Enil => rl2
  | Econs r1 rl1' => Econs r1 (exprlist_app rl1' rl2)

theorem exprlist_app_assoc :
    ∀ rl2 rl3 rl1,
    exprlist_app (exprlist_app rl1 rl2) rl3 =
    exprlist_app rl1 (exprlist_app rl2 rl3) := by
  intro rl2 rl3 rl1
  induction rl1 using exprlist.rec (motive_1 := fun _ => True) with
  | Enil => rfl
  | Econs r rl _ ih => simp only [exprlist_app, ih]
  | _ => trivial

inductive contextlist' : (exprlist → expr) → Prop where
  | contextlist'_call : ∀ r1 rl0 ty C,
      context RV RV C →
      contextlist' (fun rl => C (Ecall r1 (exprlist_app rl0 rl) ty))
  | contextlist'_builtin : ∀ ef tyargs rl0 ty C,
      context RV RV C →
      contextlist' (fun rl => C (Ebuiltin ef tyargs (exprlist_app rl0 rl) ty))

theorem exprlist_app_context :
    ∀ rl1 rl2,
    contextlist RV (fun x => exprlist_app rl1 (Econs x rl2)) := by
  intro rl1 rl2
  induction rl1 using exprlist.rec (motive_1 := fun _ => True) with
  | Enil => exact .ctx_list_head RV (fun x => x) rl2 (.ctx_top RV)
  | Econs r rl _ ih => exact .ctx_list_tail RV _ r ih
  | _ => trivial

theorem contextlist'_head :
    ∀ rl C,
    contextlist' C →
    context RV RV (fun x => C (Econs x rl)) := by
  intro rl C h
  cases h with
  | contextlist'_call rf pre ty C hC =>
      exact ctx_compose hC (.ctx_call_right RV _ rf ty (exprlist_app_context pre rl))
  | contextlist'_builtin ef tyargs pre ty C hC =>
      exact ctx_compose hC (.ctx_builtin RV _ ef tyargs ty (exprlist_app_context pre rl))

theorem contextlist'_tail :
    ∀ r1 C,
    contextlist' C →
    contextlist' (fun x => C (Econs r1 x)) := by
  intro r C h
  cases h with
  | contextlist'_call rf pre ty C hC =>
      rw [show (fun rl => C (Ecall rf (exprlist_app pre (Econs r rl)) ty)) =
          (fun rl => C (Ecall rf (exprlist_app (exprlist_app pre (Econs r Enil)) rl) ty)) by
        funext rl; rw [exprlist_app_assoc]; rfl]
      exact .contextlist'_call rf (exprlist_app pre (Econs r Enil)) ty C hC
  | contextlist'_builtin ef tyargs pre ty C hC =>
      rw [show (fun rl => C (Ebuiltin ef tyargs (exprlist_app pre (Econs r rl)) ty)) =
          (fun rl => C (Ebuiltin ef tyargs
            (exprlist_app (exprlist_app pre (Econs r Enil)) rl) ty)) by
        funext rl; rw [exprlist_app_assoc]; rfl]
      exact .contextlist'_builtin ef tyargs (exprlist_app pre (Econs r Enil)) ty C hC

-- Rocq: Local Hint Resolve contextlist'_head contextlist'_tail : core.

theorem eval_simple_list_steps :
    ∀ rl vl, eval_simple_list' ge e m rl vl →
    ∀ C, contextlist' C →
    star (Csem.step · S) ge (ExprState f (C rl) k e m)
                  Events.E0 (ExprState f (C (rval_list vl rl)) k e m) := by
  intro rl vl h
  induction h with
  | esrl'_nil => intro C _; exact star_refl _
  | esrl'_cons r rl v vl hr _ ih =>
      intro C hC
      have hs1 := eval_simple_rvalue_steps ge S f k e m r v hr
        (fun x => C (Econs x rl)) (contextlist'_head rl C hC)
      have hs2 := ih (fun tail => C (Econs (Eval v (typeof r)) tail))
        (contextlist'_tail (Eval v (typeof r)) C hC)
      exact star_trans _ _ _ _ hs1 _ _ _ hs2 rfl

theorem simple_list_can_eval :
    ∀ rl C,
    simplelist rl = true →
    contextlist' C →
    safe ge S (ExprState f (C rl) k e m) →
    ∃ vl, eval_simple_list' ge e m rl vl := by
  intro rl
  induction rl using exprlist.rec (motive_1 := fun _ => True) with
  | Enil => intro _ _ _ _; exact ⟨[], .esrl'_nil⟩
  | Econs r rs _ ih =>
      intro C hs hC hsafe
      have hs' : simple r = true ∧ simplelist rs = true := by
        simpa [simplelist] using hs
      obtain ⟨v, hv, hsafe'⟩ := simple_can_eval_rval ge S f k e m r _ hs'.1
        (contextlist'_head rs C hC) hsafe
      obtain ⟨vs, hvs⟩ := ih (fun xs => C (Econs (Eval v (typeof r)) xs)) hs'.2
        (contextlist'_tail (Eval v (typeof r)) C hC) hsafe'
      exact ⟨v :: vs, .esrl'_cons r rs v vs hv hvs⟩
  | _ => trivial

theorem rval_list_all_values :
    ∀ vl rl, exprlist_all_values (rval_list vl rl) := by
  intro vl
  induction vl with
  | nil => intro rl; cases rl <;> simp [rval_list, exprlist_all_values]
  | cons v vs ih =>
      intro rl
      cases rl with
      | Enil => simp [rval_list, exprlist_all_values]
      | Econs r rl => simpa [rval_list, exprlist_all_values] using ih rl

end SIMPLE_EVAL

/-! Decomposition -/

section DECOMPOSITION

variable (f : function)
variable (k : cont)
variable (e : env)
variable (m : Mem.mem)

def simple_side_effect (r : expr) : Prop :=
  match r with
  | Evalof l _ => simple l = true ∧ type_is_volatile (typeof l) = true
  | Eseqand r1 _ _ => simple r1 = true
  | Eseqor r1 _ _ => simple r1 = true
  | Econdition r1 _ _ _ => simple r1 = true
  | Eassign l1 r2 _ => simple l1 = true ∧ simple r2 = true
  | Eassignop _ l1 r2 _ _ => simple l1 = true ∧ simple r2 = true
  | Epostincr _ l1 _ => simple l1 = true
  | Ecomma r1 _ _ => simple r1 = true
  | Ecall r1 rl _ => simple r1 = true ∧ simplelist rl = true
  | Ebuiltin _ _ rl _ => simplelist rl = true
  | Eparen r1 _ _ => simple r1 = true
  | _ => False

-- Rocq: Scheme expr_ind2 := Induction for expr Sort Prop
-- Rocq:   with exprlist_ind2 := Induction for exprlist Sort Prop.
-- Rocq: Combined Scheme expr_expr_list_ind from expr_ind2, exprlist_ind2.
/-! Lean: the induction schemes are theorems derived from the recursor `expr.rec`;
`expr_expr_list_ind` is their conjunction. -/
section SCHEMES

variable (P : expr → Prop) (P0 : exprlist → Prop)
variable (h_Eval : ∀ (v : val) (ty : type), P (Eval v ty))
variable (h_Evar : ∀ (x : AST.ident) (ty : type), P (Evar x ty))
variable (h_Efield : ∀ (l : expr) (f : AST.ident) (ty : type), P l → P (Efield l f ty))
variable (h_Evalof : ∀ (l : expr) (ty : type), P l → P (Evalof l ty))
variable (h_Ederef : ∀ (r : expr) (ty : type), P r → P (Ederef r ty))
variable (h_Eaddrof : ∀ (l : expr) (ty : type), P l → P (Eaddrof l ty))
variable (h_Eunop : ∀ (op : unary_operation) (r : expr) (ty : type), P r → P (Eunop op r ty))
variable (h_Ebinop : ∀ (op : binary_operation) (r1 : expr) (r2 : expr) (ty : type), P r1 → P r2 → P (Ebinop op r1 r2 ty))
variable (h_Ecast : ∀ (r : expr) (ty : type), P r → P (Ecast r ty))
variable (h_Eseqand : ∀ (r1 : expr) (r2 : expr) (ty : type), P r1 → P r2 → P (Eseqand r1 r2 ty))
variable (h_Eseqor : ∀ (r1 : expr) (r2 : expr) (ty : type), P r1 → P r2 → P (Eseqor r1 r2 ty))
variable (h_Econdition : ∀ (r1 : expr) (r2 : expr) (r3 : expr) (ty : type), P r1 → P r2 → P r3 → P (Econdition r1 r2 r3 ty))
variable (h_Esizeof : ∀ (ty' : type) (ty : type), P (Esizeof ty' ty))
variable (h_Ealignof : ∀ (ty' : type) (ty : type), P (Ealignof ty' ty))
variable (h_Eassign : ∀ (l : expr) (r : expr) (ty : type), P l → P r → P (Eassign l r ty))
variable (h_Eassignop : ∀ (op : binary_operation) (l : expr) (r : expr) (tyres : type) (ty : type), P l → P r → P (Eassignop op l r tyres ty))
variable (h_Epostincr : ∀ (id : incr_or_decr) (l : expr) (ty : type), P l → P (Epostincr id l ty))
variable (h_Ecomma : ∀ (r1 : expr) (r2 : expr) (ty : type), P r1 → P r2 → P (Ecomma r1 r2 ty))
variable (h_Ecall : ∀ (r1 : expr) (rargs : exprlist) (ty : type), P r1 → P0 rargs → P (Ecall r1 rargs ty))
variable (h_Ebuiltin : ∀ (ef : AST.external_function) (tyargs : List type) (rargs : exprlist) (ty : type), P0 rargs → P (Ebuiltin ef tyargs rargs ty))
variable (h_Eloc : ∀ (b : block) (ofs : Ptrofs) (bf : bitfield) (ty : type), P (Eloc b ofs bf ty))
variable (h_Eparen : ∀ (r : expr) (tycast : type) (ty : type), P r → P (Eparen r tycast ty))
variable (h_Enil : P0 Enil)
variable (h_Econs : ∀ (r1 : expr) (rl : exprlist), P r1 → P0 rl → P0 (Econs r1 rl))

include h_Eval h_Evar h_Efield h_Evalof h_Ederef h_Eaddrof h_Eunop h_Ebinop h_Ecast h_Eseqand
  h_Eseqor h_Econdition h_Esizeof h_Ealignof h_Eassign h_Eassignop h_Epostincr h_Ecomma h_Ecall
  h_Ebuiltin h_Eloc h_Eparen h_Enil h_Econs in
theorem expr_ind2 : ∀ e, P e := by
  intro e
  induction e using expr.rec (motive_2 := P0) with
  | Eval v ty => exact h_Eval v ty
  | Evar x ty => exact h_Evar x ty
  | Efield l f ty ih_l => exact h_Efield l f ty ih_l
  | Evalof l ty ih_l => exact h_Evalof l ty ih_l
  | Ederef r ty ih_r => exact h_Ederef r ty ih_r
  | Eaddrof l ty ih_l => exact h_Eaddrof l ty ih_l
  | Eunop op r ty ih_r => exact h_Eunop op r ty ih_r
  | Ebinop op r1 r2 ty ih_r1 ih_r2 => exact h_Ebinop op r1 r2 ty ih_r1 ih_r2
  | Ecast r ty ih_r => exact h_Ecast r ty ih_r
  | Eseqand r1 r2 ty ih_r1 ih_r2 => exact h_Eseqand r1 r2 ty ih_r1 ih_r2
  | Eseqor r1 r2 ty ih_r1 ih_r2 => exact h_Eseqor r1 r2 ty ih_r1 ih_r2
  | Econdition r1 r2 r3 ty ih_r1 ih_r2 ih_r3 => exact h_Econdition r1 r2 r3 ty ih_r1 ih_r2 ih_r3
  | Esizeof ty' ty => exact h_Esizeof ty' ty
  | Ealignof ty' ty => exact h_Ealignof ty' ty
  | Eassign l r ty ih_l ih_r => exact h_Eassign l r ty ih_l ih_r
  | Eassignop op l r tyres ty ih_l ih_r => exact h_Eassignop op l r tyres ty ih_l ih_r
  | Epostincr id l ty ih_l => exact h_Epostincr id l ty ih_l
  | Ecomma r1 r2 ty ih_r1 ih_r2 => exact h_Ecomma r1 r2 ty ih_r1 ih_r2
  | Ecall r1 rargs ty ih_r1 ih_rargs => exact h_Ecall r1 rargs ty ih_r1 ih_rargs
  | Ebuiltin ef tyargs rargs ty ih_rargs => exact h_Ebuiltin ef tyargs rargs ty ih_rargs
  | Eloc b ofs bf ty => exact h_Eloc b ofs bf ty
  | Eparen r tycast ty ih_r => exact h_Eparen r tycast ty ih_r
  | Enil => exact h_Enil 
  | Econs r1 rl ih_r1 ih_rl => exact h_Econs r1 rl ih_r1 ih_rl

include h_Eval h_Evar h_Efield h_Evalof h_Ederef h_Eaddrof h_Eunop h_Ebinop h_Ecast h_Eseqand
  h_Eseqor h_Econdition h_Esizeof h_Ealignof h_Eassign h_Eassignop h_Epostincr h_Ecomma h_Ecall
  h_Ebuiltin h_Eloc h_Eparen h_Enil h_Econs in
theorem exprlist_ind2 : ∀ e, P0 e := by
  intro e
  induction e using exprlist.rec (motive_1 := P) with
  | Eval v ty => exact h_Eval v ty
  | Evar x ty => exact h_Evar x ty
  | Efield l f ty ih_l => exact h_Efield l f ty ih_l
  | Evalof l ty ih_l => exact h_Evalof l ty ih_l
  | Ederef r ty ih_r => exact h_Ederef r ty ih_r
  | Eaddrof l ty ih_l => exact h_Eaddrof l ty ih_l
  | Eunop op r ty ih_r => exact h_Eunop op r ty ih_r
  | Ebinop op r1 r2 ty ih_r1 ih_r2 => exact h_Ebinop op r1 r2 ty ih_r1 ih_r2
  | Ecast r ty ih_r => exact h_Ecast r ty ih_r
  | Eseqand r1 r2 ty ih_r1 ih_r2 => exact h_Eseqand r1 r2 ty ih_r1 ih_r2
  | Eseqor r1 r2 ty ih_r1 ih_r2 => exact h_Eseqor r1 r2 ty ih_r1 ih_r2
  | Econdition r1 r2 r3 ty ih_r1 ih_r2 ih_r3 => exact h_Econdition r1 r2 r3 ty ih_r1 ih_r2 ih_r3
  | Esizeof ty' ty => exact h_Esizeof ty' ty
  | Ealignof ty' ty => exact h_Ealignof ty' ty
  | Eassign l r ty ih_l ih_r => exact h_Eassign l r ty ih_l ih_r
  | Eassignop op l r tyres ty ih_l ih_r => exact h_Eassignop op l r tyres ty ih_l ih_r
  | Epostincr id l ty ih_l => exact h_Epostincr id l ty ih_l
  | Ecomma r1 r2 ty ih_r1 ih_r2 => exact h_Ecomma r1 r2 ty ih_r1 ih_r2
  | Ecall r1 rargs ty ih_r1 ih_rargs => exact h_Ecall r1 rargs ty ih_r1 ih_rargs
  | Ebuiltin ef tyargs rargs ty ih_rargs => exact h_Ebuiltin ef tyargs rargs ty ih_rargs
  | Eloc b ofs bf ty => exact h_Eloc b ofs bf ty
  | Eparen r tycast ty ih_r => exact h_Eparen r tycast ty ih_r
  | Enil => exact h_Enil 
  | Econs r1 rl ih_r1 ih_rl => exact h_Econs r1 rl ih_r1 ih_rl

include h_Eval h_Evar h_Efield h_Evalof h_Ederef h_Eaddrof h_Eunop h_Ebinop h_Ecast h_Eseqand
  h_Eseqor h_Econdition h_Esizeof h_Ealignof h_Eassign h_Eassignop h_Epostincr h_Ecomma h_Ecall
  h_Ebuiltin h_Eloc h_Eparen h_Enil h_Econs in
theorem expr_expr_list_ind : (∀ e, P e) ∧ (∀ e, P0 e) :=
  ⟨expr_ind2 P P0 h_Eval h_Evar h_Efield h_Evalof h_Ederef h_Eaddrof h_Eunop h_Ebinop h_Ecast h_Eseqand
    h_Eseqor h_Econdition h_Esizeof h_Ealignof h_Eassign h_Eassignop h_Epostincr h_Ecomma
    h_Ecall h_Ebuiltin h_Eloc h_Eparen h_Enil h_Econs,
   exprlist_ind2 P P0 h_Eval h_Evar h_Efield h_Evalof h_Ederef h_Eaddrof h_Eunop h_Ebinop h_Ecast h_Eseqand
    h_Eseqor h_Econdition h_Esizeof h_Ealignof h_Eassign h_Eassignop h_Epostincr h_Ecomma
    h_Ecall h_Ebuiltin h_Eloc h_Eparen h_Enil h_Econs⟩

end SCHEMES

-- Rocq: Local Hint Constructors leftcontext leftcontextlist : core.

-- Lean: result of the syntax-directed leftmost decomposition of an expression.
private inductive ExprDecomposition (a : expr) (target : kind) : Prop where
  | is_simple : simple a = true → ExprDecomposition a target
  | effect (C : expr → expr) (redex : expr) :
      a = C redex → simple_side_effect redex → leftcontext .RV target C →
      ExprDecomposition a target

-- Lean: result of decomposing an argument list.
private inductive ExprlistDecomposition (rl : exprlist) : Prop where
  | is_simple : simplelist rl = true → ExprlistDecomposition rl
  | effect (C : expr → exprlist) (redex : expr) :
      rl = C redex → simple_side_effect redex → leftcontextlist .RV C →
      ExprlistDecomposition rl

-- Lean: the top-level form of expression decomposition used by `can_estep`.
private theorem decomposeTop_of_decompose
    {a : expr} (h : ExprDecomposition a .RV) :
    simple a = true ∨
      ∃ C redex, a = C redex ∧ simple_side_effect redex ∧ leftcontext .RV .RV C := by
  cases h with
  | is_simple hs => exact .inl hs
  | effect C redex heq hside hctx => exact .inr ⟨C, redex, heq, hside, hctx⟩

/- Lean: constructor-local decomposition lemmas.  Keeping these small makes the
mutual expression/list induction below insensitive to dependent-index details. -/

private theorem decomposeDeref {r : expr} {ty : type} :
    ExprDecomposition r .RV → ExprDecomposition (.Ederef r ty) .LV := by
  intro h
  cases h with
  | is_simple hs => exact .is_simple (by simpa [simple] using hs)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Ederef (C x) ty) redex ?_ hside (.lctx_deref .RV C ty hctx)
      simp [heq]

private theorem decomposeField {r : expr} {field : AST.ident} {ty : type} :
    ExprDecomposition r .RV → ExprDecomposition (.Efield r field ty) .LV := by
  intro h
  cases h with
  | is_simple hs => exact .is_simple (by simpa [simple] using hs)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Efield (C x) field ty) redex ?_ hside
        (.lctx_field .RV C field ty hctx)
      simp [heq]

private theorem decomposeUnop {op : unary_operation} {r : expr} {ty : type} :
    ExprDecomposition r .RV → ExprDecomposition (.Eunop op r ty) .RV := by
  intro h
  cases h with
  | is_simple hs => exact .is_simple (by simpa [simple] using hs)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eunop op (C x) ty) redex ?_ hside
        (.lctx_unop .RV C op ty hctx)
      simp [heq]

private theorem decomposeCast {r : expr} {ty : type} :
    ExprDecomposition r .RV → ExprDecomposition (.Ecast r ty) .RV := by
  intro h
  cases h with
  | is_simple hs => exact .is_simple (by simpa [simple] using hs)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Ecast (C x) ty) redex ?_ hside
        (.lctx_cast .RV C ty hctx)
      simp [heq]

private theorem decomposeAddrof {l : expr} {ty : type} :
    ExprDecomposition l .LV → ExprDecomposition (.Eaddrof l ty) .RV := by
  intro h
  cases h with
  | is_simple hs => exact .is_simple (by simpa [simple] using hs)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eaddrof (C x) ty) redex ?_ hside
        (.lctx_addrof .RV C ty hctx)
      simp [heq]

private theorem decomposeRvalofNonvolatile {l : expr} {ty : type}
    (hnv : type_is_volatile l.typeof = false) :
    ExprDecomposition l .LV → ExprDecomposition (.Evalof l ty) .RV := by
  intro h
  cases h with
  | is_simple hs => exact .is_simple (by simp [simple, hs, hnv])
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Evalof (C x) ty) redex ?_ hside
        (.lctx_rvalof .RV C ty hctx)
      simp [heq]

private theorem decomposeRvalofVolatile {l : expr} {ty : type}
    (hs : simple l = true) (hv : type_is_volatile l.typeof = true) :
    ExprDecomposition (.Evalof l ty) .RV :=
  .effect (fun x => x) (.Evalof l ty) rfl ⟨hs, hv⟩ (.lctx_top .RV)

private theorem decomposeBinop {op : binary_operation} {r1 r2 : expr} {ty : type}
    (h1 : ExprDecomposition r1 .RV) (h2 : ExprDecomposition r2 .RV) :
    ExprDecomposition (.Ebinop op r1 r2 ty) .RV := by
  cases h1 with
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Ebinop op (C x) r2 ty) redex ?_ hside
        (.lctx_binop_left .RV C op r2 ty hctx)
      simp [heq]
  | is_simple hs1 =>
      cases h2 with
      | is_simple hs2 => exact .is_simple (by simp [simple, hs1, hs2])
      | effect C redex heq hside hctx =>
          refine .effect (fun x => .Ebinop op r1 (C x) ty) redex ?_ hside
            (.lctx_binop_right .RV C op r1 ty hs1 hctx)
          simp [heq]

private theorem decomposeSeqand {r1 r2 : expr} {ty : type}
    (h1 : ExprDecomposition r1 .RV) : ExprDecomposition (.Eseqand r1 r2 ty) .RV := by
  cases h1 with
  | is_simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eseqand (C x) r2 ty) redex ?_ hside
        (.lctx_seqand .RV C r2 ty hctx)
      simp [heq]

private theorem decomposeSeqor {r1 r2 : expr} {ty : type}
    (h1 : ExprDecomposition r1 .RV) : ExprDecomposition (.Eseqor r1 r2 ty) .RV := by
  cases h1 with
  | is_simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eseqor (C x) r2 ty) redex ?_ hside
        (.lctx_seqor .RV C r2 ty hctx)
      simp [heq]

private theorem decomposeCondition {r1 r2 r3 : expr} {ty : type}
    (h1 : ExprDecomposition r1 .RV) : ExprDecomposition (.Econdition r1 r2 r3 ty) .RV := by
  cases h1 with
  | is_simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Econdition (C x) r2 r3 ty) redex ?_ hside
        (.lctx_condition .RV C r2 r3 ty hctx)
      simp [heq]

private theorem decomposeComma {r1 r2 : expr} {ty : type}
    (h1 : ExprDecomposition r1 .RV) : ExprDecomposition (.Ecomma r1 r2 ty) .RV := by
  cases h1 with
  | is_simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Ecomma (C x) r2 ty) redex ?_ hside
        (.lctx_comma .RV C r2 ty hctx)
      simp [heq]

private theorem decomposeAssign {l r : expr} {ty : type}
    (hl : ExprDecomposition l .LV) (hr : ExprDecomposition r .RV) :
    ExprDecomposition (.Eassign l r ty) .RV := by
  cases hl with
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eassign (C x) r ty) redex ?_ hside
        (.lctx_assign_left .RV C r ty hctx)
      simp [heq]
  | is_simple hsl =>
      cases hr with
      | is_simple hsr => exact .effect (fun x => x) _ rfl ⟨hsl, hsr⟩ (.lctx_top .RV)
      | effect C redex heq hside hctx =>
          refine .effect (fun x => .Eassign l (C x) ty) redex ?_ hside
            (.lctx_assign_right .RV C l ty hsl hctx)
          simp [heq]

private theorem decomposeAssignop {op : binary_operation} {l r : expr} {tyres ty : type}
    (hl : ExprDecomposition l .LV) (hr : ExprDecomposition r .RV) :
    ExprDecomposition (.Eassignop op l r tyres ty) .RV := by
  cases hl with
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eassignop op (C x) r tyres ty) redex ?_ hside
        (.lctx_assignop_left .RV C op r tyres ty hctx)
      simp [heq]
  | is_simple hsl =>
      cases hr with
      | is_simple hsr => exact .effect (fun x => x) _ rfl ⟨hsl, hsr⟩ (.lctx_top .RV)
      | effect C redex heq hside hctx =>
          refine .effect (fun x => .Eassignop op l (C x) tyres ty) redex ?_ hside
            (.lctx_assignop_right .RV C op l tyres ty hsl hctx)
          simp [heq]

private theorem decomposePostincr {id : incr_or_decr} {l : expr} {ty : type}
    (hl : ExprDecomposition l .LV) : ExprDecomposition (.Epostincr id l ty) .RV := by
  cases hl with
  | is_simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Epostincr id (C x) ty) redex ?_ hside
        (.lctx_postincr .RV C id ty hctx)
      simp [heq]

private theorem decomposeParen {r : expr} {tycast ty : type}
    (hr : ExprDecomposition r .RV) : ExprDecomposition (.Eparen r tycast ty) .RV := by
  cases hr with
  | is_simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eparen (C x) tycast ty) redex ?_ hside
        (.lctx_paren .RV C tycast ty hctx)
      simp [heq]

private theorem decomposeListCons {r : expr} {rl : exprlist}
    (hr : ExprDecomposition r .RV) (ht : ExprlistDecomposition rl) :
    ExprlistDecomposition (.Econs r rl) := by
  cases hr with
  | effect C x heq hs hc =>
      refine .effect (fun y => .Econs (C y) rl) x ?_ hs (.lctx_list_head .RV C rl hc)
      simp [heq]
  | is_simple hsr =>
      cases ht with
      | is_simple hst => exact .is_simple (by simp [simplelist, hsr, hst])
      | effect C x heq hs hc =>
          refine .effect (fun y => .Econs r (C y)) x ?_ hs (.lctx_list_tail .RV C r hsr hc)
          simp [heq]

private theorem decomposeCall {rf : expr} {args : exprlist} {ty : type}
    (hf : ExprDecomposition rf .RV) (ha : ExprlistDecomposition args) :
    ExprDecomposition (.Ecall rf args ty) .RV := by
  cases hf with
  | effect C x heq hs hc =>
      refine .effect (fun y => .Ecall (C y) args ty) x ?_ hs (.lctx_call_left .RV C args ty hc)
      simp [heq]
  | is_simple hsf =>
      cases ha with
      | is_simple hsa => exact .effect (fun x => x) _ rfl ⟨hsf, hsa⟩ (.lctx_top .RV)
      | effect C x heq hs hc =>
          refine .effect (fun y => .Ecall rf (C y) ty) x ?_ hs
            (.lctx_call_right .RV C rf ty hsf hc)
          simp [heq]

private theorem decomposeBuiltin {ef : AST.external_function} {tys : List type}
    {args : exprlist} {ty : type} (ha : ExprlistDecomposition args) :
    ExprDecomposition (.Ebuiltin ef tys args ty) .RV := by
  cases ha with
  | is_simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C x heq hs hc =>
      refine .effect (fun y => .Ebuiltin ef tys (C y) ty) x ?_ hs
        (.lctx_builtin .RV C ef tys ty hc)
      simp [heq]

mutual

private theorem decomposeExpr {S : ExtSpec} {ge : genv} {f : function}
    {k : cont} {e : env} {m : Mem.mem} (a : expr) :
    ∀ (frm : kind) (C : expr → expr), context frm .RV C →
      safe ge S (.ExprState f (C a) k e m) →
      ExprDecomposition a frm := by
  intro frm C hC hsafe
  have hk := safe_expr_kind' hC hsafe
  cases a with
  | Eval v ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact .is_simple rfl
  | Evar x ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact .is_simple rfl
  | Efield l fld ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeField (decomposeExpr l .RV (fun x => C (.Efield x fld ty))
        (ctx_compose hC (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))) hsafe)
  | Evalof l ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      have hd := decomposeExpr l .LV (fun x => C (.Evalof x ty))
        (ctx_compose hC (.ctx_rvalof .LV (fun x => x) ty (.ctx_top .LV))) hsafe
      cases hv : type_is_volatile l.typeof with
      | false => exact decomposeRvalofNonvolatile hv hd
      | true =>
          cases hd with
          | is_simple hs => exact decomposeRvalofVolatile hs hv
          | effect D redex heq hside hleft =>
              exact .effect (fun x => .Evalof (D x) ty) redex (by simp [heq]) hside
                (.lctx_rvalof .RV D ty hleft)
  | Ederef r ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeDeref (decomposeExpr r .RV (fun x => C (.Ederef x ty))
        (ctx_compose hC (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV))) hsafe)
  | Eaddrof l ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeAddrof (decomposeExpr l .LV (fun x => C (.Eaddrof x ty))
        (ctx_compose hC (.ctx_addrof .LV (fun x => x) ty (.ctx_top .LV))) hsafe)
  | Eunop op r ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeUnop (decomposeExpr r .RV (fun x => C (.Eunop op x ty))
        (ctx_compose hC (.ctx_unop .RV (fun x => x) op ty (.ctx_top .RV))) hsafe)
  | Ebinop op r1 r2 ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeBinop
        (decomposeExpr r1 .RV (fun x => C (.Ebinop op x r2 ty))
          (ctx_compose hC
            (.ctx_binop_left .RV (fun x => x) op r2 ty (.ctx_top .RV))) hsafe)
        (decomposeExpr r2 .RV (fun x => C (.Ebinop op r1 x ty))
          (ctx_compose hC
            (.ctx_binop_right .RV (fun x => x) op r1 ty (.ctx_top .RV))) hsafe)
  | Ecast r ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeCast (decomposeExpr r .RV (fun x => C (.Ecast x ty))
        (ctx_compose hC (.ctx_cast .RV (fun x => x) ty (.ctx_top .RV))) hsafe)
  | Eseqand r1 r2 ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeSeqand (decomposeExpr r1 .RV (fun x => C (.Eseqand x r2 ty))
        (ctx_compose hC (.ctx_seqand .RV (fun x => x) r2 ty (.ctx_top .RV))) hsafe)
  | Eseqor r1 r2 ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeSeqor (decomposeExpr r1 .RV (fun x => C (.Eseqor x r2 ty))
        (ctx_compose hC (.ctx_seqor .RV (fun x => x) r2 ty (.ctx_top .RV))) hsafe)
  | Econdition r1 r2 r3 ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeCondition (decomposeExpr r1 .RV (fun x => C (.Econdition x r2 r3 ty))
        (ctx_compose hC
          (.ctx_condition .RV (fun x => x) r2 r3 ty (.ctx_top .RV))) hsafe)
  | Esizeof ty1 ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact .is_simple rfl
  | Ealignof ty1 ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact .is_simple rfl
  | Eassign l r ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeAssign
        (decomposeExpr l .LV (fun x => C (.Eassign x r ty))
          (ctx_compose hC
            (.ctx_assign_left .LV (fun x => x) r ty (.ctx_top .LV))) hsafe)
        (decomposeExpr r .RV (fun x => C (.Eassign l x ty))
          (ctx_compose hC
            (.ctx_assign_right .RV (fun x => x) l ty (.ctx_top .RV))) hsafe)
  | Eassignop op l r tyres ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeAssignop
        (decomposeExpr l .LV (fun x => C (.Eassignop op x r tyres ty))
          (ctx_compose hC
            (.ctx_assignop_left .LV (fun x => x) op r tyres ty (.ctx_top .LV))) hsafe)
        (decomposeExpr r .RV (fun x => C (.Eassignop op l x tyres ty))
          (ctx_compose hC
            (.ctx_assignop_right .RV (fun x => x) op l tyres ty (.ctx_top .RV))) hsafe)
  | Epostincr id l ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposePostincr (decomposeExpr l .LV (fun x => C (.Epostincr id x ty))
        (ctx_compose hC
          (.ctx_postincr .LV (fun x => x) id ty (.ctx_top .LV))) hsafe)
  | Ecomma r1 r2 ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeComma (decomposeExpr r1 .RV (fun x => C (.Ecomma x r2 ty))
        (ctx_compose hC (.ctx_comma .RV (fun x => x) r2 ty (.ctx_top .RV))) hsafe)
  | Ecall rf args ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeCall
        (decomposeExpr rf .RV (fun x => C (.Ecall x args ty))
          (ctx_compose hC
            (.ctx_call_left .RV (fun x => x) args ty (.ctx_top .RV))) hsafe)
        (decomposeExprlist args (fun xs => C (.Ecall rf xs ty))
          (.contextlist'_call rf .Enil ty C hC) hsafe)
  | Ebuiltin ef tys args ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeBuiltin (decomposeExprlist args (fun xs => C (.Ebuiltin ef tys xs ty))
        (.contextlist'_builtin ef tys .Enil ty C hC) hsafe)
  | Eloc b ofs bf ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact .is_simple rfl
  | Eparen r tycast ty =>
      cases frm <;> simp [expr_kind] at hk ⊢
      exact decomposeParen (decomposeExpr r .RV (fun x => C (.Eparen x tycast ty))
        (ctx_compose hC
          (.ctx_paren .RV (fun x => x) tycast ty (.ctx_top .RV))) hsafe)

private theorem decomposeExprlist {S : ExtSpec} {ge : genv} {f : function}
    {k : cont} {e : env} {m : Mem.mem} (rl : exprlist) :
    ∀ (D : exprlist → expr), contextlist' D →
      safe ge S (.ExprState f (D rl) k e m) →
      ExprlistDecomposition rl := by
  intro D hD hsafe
  cases rl with
  | Enil => exact .is_simple rfl
  | Econs r rs =>
      exact decomposeListCons
        (decomposeExpr r .RV (fun x => D (.Econs x rs)) (contextlist'_head rs _ hD) hsafe)
        (decomposeExprlist rs (fun xs => D (.Econs r xs)) (contextlist'_tail r _ hD) hsafe)

end

theorem decompose_expr :
    (∀ a from_ C,
     context from_ RV C → safe ge S (ExprState f (C a) k e m) →
         simple a = true
      ∨ ∃ C', ∃ a', a = C' a' ∧ simple_side_effect a' ∧ leftcontext RV from_ C')
    ∧ (∀ rl C,
     contextlist' C → safe ge S (ExprState f (C rl) k e m) →
         simplelist rl = true
      ∨ ∃ C', ∃ a', rl = C' a' ∧ simple_side_effect a' ∧ leftcontextlist RV C') := by
  constructor
  · intro a from_ C hC hsafe
    cases decomposeExpr (S := S) (ge := ge) (f := f) (k := k) (e := e) (m := m) a from_ C hC hsafe with
    | is_simple hs => exact .inl hs
    | effect C' a' heq hside hctx => exact .inr ⟨C', a', heq, hside, hctx⟩
  · intro rl C hC hsafe
    cases decomposeExprlist (S := S) (ge := ge) (f := f) (k := k) (e := e) (m := m) rl C hC hsafe with
    | is_simple hs => exact .inl hs
    | effect C' a' heq hside hctx => exact .inr ⟨C', a', heq, hside, hctx⟩

theorem decompose_topexpr :
    ∀ a,
    safe ge S (ExprState f a k e m) →
         simple a = true
      ∨ ∃ C, ∃ a', a = C a' ∧ simple_side_effect a' ∧ leftcontext RV RV C :=
  fun a hsafe => (decompose_expr ge S f k e m).1 a RV (fun x => x) (.ctx_top RV) hsafe

end DECOMPOSITION

/-! Simulation for expressions. -/

-- Lean: proof helpers of the previous port (implicit arguments).
private theorem leftcontext.toContext {k1 k2 : kind} {C : expr → expr}
    (h : leftcontext k1 k2 C) : context k1 k2 C :=
  leftcontext_context k1 k2 C h

-- Lean: see `leftcontext.toContext`.
private theorem eval_simple_list.steps {S : ExtSpec} {ge : genv} {f : function}
    {k : cont} {e : env} {m : Mem.mem} {rl : exprlist} {tys : List type}
    {vs : List val} (h : eval_simple_list ge e m rl tys vs)
    (D : exprlist → expr) (hD : contextlist' D) :
    ∃ raw, cast_arguments m (rval_list raw rl) tys vs ∧
      star (Csem.step · S) ge (ExprState f (D rl) k e m) Events.E0
        (ExprState f (D (rval_list raw rl)) k e m) := by
  obtain ⟨raw, hcast, hraw⟩ := eval_simple_list_implies ge e m rl tys vs h
  exact ⟨raw, hcast, (eval_simple_list_steps ge S f k e m rl raw hraw D hD)⟩

-- Lean: see `leftcontext.toContext`.
private theorem simpleCanEvalRvalue {S : ExtSpec} {ge : genv} {f : function}
    {k : cont} {e : env} {m : Mem.mem} {a : expr} {C : expr → expr}
    (hs : simple a = true) (hC : context RV RV C)
    (hsafe : safe ge S (ExprState f (C a) k e m)) :
    ∃ v, eval_simple_rvalue ge e m a v ∧
      safe ge S (ExprState f (C (Eval v (typeof a))) k e m) :=
  simple_can_eval_rval ge S f k e m a C hs hC hsafe

-- Lean: see `leftcontext.toContext`.
private theorem simpleCanEvalLvalue {S : ExtSpec} {ge : genv} {f : function}
    {k : cont} {e : env} {m : Mem.mem} {a : expr} {C : expr → expr}
    (hs : simple a = true) (hC : context LV RV C)
    (hsafe : safe ge S (ExprState f (C a) k e m)) :
    ∃ b ofs bf, eval_simple_lvalue ge e m a b ofs bf ∧
      safe ge S (ExprState f (C (Eloc b ofs bf (typeof a))) k e m) :=
  simple_can_eval_lval ge S f k e m a C hs hC hsafe

private theorem starToPlusOfNe {G St : Type} {step : G → St → Events.trace → St → Prop} {ge : G}
    {s1 s2 : St} {t : Events.trace} (h : star step ge s1 t s2) (hne : s1 ≠ s2) :
    plus step ge s1 t s2 := by
  cases h with
  | star_refl => exact False.elim (hne rfl)
  | star_step hs htail ht => exact plus_left hs htail ht

/-- Every non-stuck strategy expression step is simulated by one or more Csem
steps.  The two stuck cases are isolated in `estepSimulationStuck` below. -/
private theorem estepSimulationNonstuck {S : ExtSpec} {ge : genv} {s1 s2 : state} {t : Events.trace}
    (h : estep ge S s1 t s2) (hnon : s2 ≠ .Stuckstate) :
    plus (Csem.step · S) ge s1 t s2 := by
  cases h with
  | step_expr f r k e m v ty heval hnot hty =>
      subst ty
      have hs := eval_simple_rvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => x) (.ctx_top .RV)
      apply starToPlusOfNe hs
      intro heq
      cases r <;> simp_all
  | step_rvalof_volatile f C l ty k e m b ofs bf t v hleft hl hderef hty _ =>
      subst ty
      have hC := hleft.toContext
      have hs := eval_simple_lvalue.steps (S := S) (f := f) (k := k) hl
        (fun x => C (.Evalof x l.typeof))
        (ctx_compose hC
          (.ctx_rvalof .LV (fun x => x) l.typeof (.ctx_top .LV)))
      have hlast : Csem.step ge S
          (.ExprState f (C (.Evalof (.Eloc b ofs bf l.typeof) l.typeof)) k e m) t
          (.ExprState f (C (.Eval v l.typeof)) k e m) :=
        .inl (.step_rred C f _ k e m t _ m (.red_rvalof b ofs bf l.typeof m t v hderef) hC)
      simpa [Events.E0] using star_plus_trans' hs (plus_one' hlast)
  | step_seqand_true f C r1 r2 ty k e m v hleft heval hbool =>
      have hC := hleft.toContext
      have hs := eval_simple_rvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Eseqand x r2 ty))
        (ctx_compose hC
          (.ctx_seqand .RV (fun x => x) r2 ty (.ctx_top .RV)))
      have hlast : Csem.step ge S
          (.ExprState f (C (.Eseqand (.Eval v r1.typeof) r2 ty)) k e m) Events.E0
          (.ExprState f (C (.Eparen r2 type_bool ty)) k e m) :=
        .inl (.step_rred C f _ k e m Events.E0 _ m (.red_seqand_true v r1.typeof r2 ty m hbool) hC)
      simpa [Events.E0] using star_plus_trans' hs (plus_one' hlast)
  | step_seqand_false f C r1 r2 ty k e m v hleft heval hbool =>
      have hC := hleft.toContext
      have hs := eval_simple_rvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Eseqand x r2 ty))
        (ctx_compose hC
          (.ctx_seqand .RV (fun x => x) r2 ty (.ctx_top .RV)))
      have hlast : Csem.step ge S
          (.ExprState f (C (.Eseqand (.Eval v r1.typeof) r2 ty)) k e m) Events.E0
          (.ExprState f (C (.Eval (.Vint Int.zero) ty)) k e m) :=
        .inl (.step_rred C f _ k e m Events.E0 _ m (.red_seqand_false v r1.typeof r2 ty m hbool) hC)
      simpa [Events.E0] using star_plus_trans' hs (plus_one' hlast)
  | step_seqor_true f C r1 r2 ty k e m v hleft heval hbool =>
      have hC := hleft.toContext
      have hs := eval_simple_rvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Eseqor x r2 ty))
        (ctx_compose hC
          (.ctx_seqor .RV (fun x => x) r2 ty (.ctx_top .RV)))
      have hlast : Csem.step ge S
          (.ExprState f (C (.Eseqor (.Eval v r1.typeof) r2 ty)) k e m) Events.E0
          (.ExprState f (C (.Eval (.Vint Int.one) ty)) k e m) :=
        .inl (.step_rred C f _ k e m Events.E0 _ m (.red_seqor_true v r1.typeof r2 ty m hbool) hC)
      simpa [Events.E0] using star_plus_trans' hs (plus_one' hlast)
  | step_seqor_false f C r1 r2 ty k e m v hleft heval hbool =>
      have hC := hleft.toContext
      have hs := eval_simple_rvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Eseqor x r2 ty))
        (ctx_compose hC
          (.ctx_seqor .RV (fun x => x) r2 ty (.ctx_top .RV)))
      have hlast : Csem.step ge S
          (.ExprState f (C (.Eseqor (.Eval v r1.typeof) r2 ty)) k e m) Events.E0
          (.ExprState f (C (.Eparen r2 type_bool ty)) k e m) :=
        .inl (.step_rred C f _ k e m Events.E0 _ m (.red_seqor_false v r1.typeof r2 ty m hbool) hC)
      simpa [Events.E0] using star_plus_trans' hs (plus_one' hlast)
  | step_condition f C r1 r2 r3 ty k e m v b hleft heval hbool =>
      have hC := hleft.toContext
      have hs := eval_simple_rvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Econdition x r2 r3 ty))
        (ctx_compose hC
          (.ctx_condition .RV (fun x => x) r2 r3 ty (.ctx_top .RV)))
      have hlast : Csem.step ge S
          (.ExprState f (C (.Econdition (.Eval v r1.typeof) r2 r3 ty)) k e m) Events.E0
          (.ExprState f (C (.Eparen (if b then r2 else r3) ty ty)) k e m) :=
        .inl (.step_rred C f _ k e m Events.E0 _ m (.red_condition v r1.typeof r2 r3 ty b m hbool) hC)
      simpa [Events.E0] using star_plus_trans' hs (plus_one' hlast)
  | step_assign f C l r ty k e m b ofs bf v v1 t m' v' hleft hl hr hcast hstore hty =>
      subst ty
      have hC := hleft.toContext
      have hs1 := eval_simple_lvalue.steps (S := S) (f := f) (k := k) hl
        (fun x => C (.Eassign x r l.typeof))
        (ctx_compose hC
          (.ctx_assign_left .LV (fun x => x) r l.typeof (.ctx_top .LV)))
      have hs2 := eval_simple_rvalue.steps (S := S) (f := f) (k := k) hr
        (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof))
        (ctx_compose hC
          (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
            (.ctx_top .RV)))
      have hlast : Csem.step ge S
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof) (.Eval v r.typeof) l.typeof)) k e m) t
          (.ExprState f (C (.Eval v' l.typeof)) k e m') :=
        .inl (.step_rred C f _ k e m t _ m'
          (.red_assign b ofs l.typeof bf v r.typeof m v1 t m' v' hcast hstore) hC)
      simpa [Events.E0, List.append_assoc] using
        star_plus_trans' (star_trans' hs1 hs2) (plus_one' hlast)
  | step_comma f C r1 r2 ty k e m v hleft heval hty =>
      subst ty
      have hC := hleft.toContext
      have hs := eval_simple_rvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Ecomma x r2 r2.typeof))
        (ctx_compose hC
          (.ctx_comma .RV (fun x => x) r2 r2.typeof (.ctx_top .RV)))
      have hlast : Csem.step ge S
          (.ExprState f (C (.Ecomma (.Eval v r1.typeof) r2 r2.typeof)) k e m) Events.E0
          (.ExprState f (C r2) k e m) :=
        .inl (.step_rred C f _ k e m Events.E0 _ m (.red_comma v r1.typeof r2 r2.typeof m rfl) hC)
      simpa [Events.E0] using star_plus_trans' hs (plus_one' hlast)
  | step_paren f C r tycast ty k e m v1 v hleft heval hcast =>
      have hC := hleft.toContext
      have hs := eval_simple_rvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Eparen x tycast ty))
        (ctx_compose hC
          (.ctx_paren .RV (fun x => x) tycast ty (.ctx_top .RV)))
      have hlast : Csem.step ge S
          (.ExprState f (C (.Eparen (.Eval v1 r.typeof) tycast ty)) k e m) Events.E0
          (.ExprState f (C (.Eval v ty)) k e m) :=
        .inl (.step_rred C f _ k e m Events.E0 _ m
          (.red_paren v1 r.typeof tycast ty m v hcast) hC)
      simpa [Events.E0] using star_plus_trans' hs (plus_one' hlast)
  | step_assignop f C op l r tyres ty k e m b ofs bf v1 v2 v3 v4 t1 t2 m' v' t
      hleft hl hderef hr hbin hcast hstore hty ht =>
      subst ty
      subst t
      have hC := hleft.toContext
      have hs1 := eval_simple_lvalue.steps (S := S) (f := f) (k := k) hl
        (fun x => C (.Eassignop op x r tyres l.typeof))
        (ctx_compose hC
          (.ctx_assignop_left .LV (fun x => x) op r tyres l.typeof (.ctx_top .LV)))
      have hs2 := eval_simple_rvalue.steps (S := S) (f := f) (k := k) hr
        (fun x => C (.Eassignop op (.Eloc b ofs bf l.typeof) x tyres l.typeof))
        (ctx_compose hC
          (.ctx_assignop_right .RV (fun x => x) op (.Eloc b ofs bf l.typeof)
            tyres l.typeof (.ctx_top .RV)))
      have h1 : Csem.step ge S
          (.ExprState f (C (.Eassignop op (.Eloc b ofs bf l.typeof)
            (.Eval v2 r.typeof) tyres l.typeof)) k e m) t1
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m) :=
        .inl (.step_rred C f _ k e m t1 _ m
          (.red_assignop op b ofs l.typeof bf v2 r.typeof tyres m t1 v1 hderef) hC)
      have hbinC : context .RV .RV
          (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)) :=
        ctx_compose hC
          (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
            (.ctx_top .RV))
      have h2 : Csem.step ge S
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m) Events.E0
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Eval v3 tyres) l.typeof)) k e m) :=
        .inl (.step_rred
          (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)) f _ k e m Events.E0 _ m
          (.red_binop op v1 l.typeof v2 r.typeof tyres m v3 hbin) hbinC)
      have h3 : Csem.step ge S
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Eval v3 tyres) l.typeof)) k e m) t2
          (.ExprState f (C (.Eval v' l.typeof)) k e m') :=
        .inl (.step_rred C f _ k e m t2 _ m'
          (.red_assign b ofs l.typeof bf v3 tyres m v4 t2 m' v' hcast hstore) hC)
      have hp := star_plus_trans' (star_trans' hs1 hs2)
        (plus_three' h1 h2 h3)
      simpa [Events.E0, List.append_assoc] using hp
  | step_postincr f C id l ty k e m b ofs bf v1 v2 v3 t1 t2 m' v' t
      hleft hl hderef hincr hcast hstore hty ht =>
      subst ty
      subst t
      have hC := hleft.toContext
      have hs := eval_simple_lvalue.steps (S := S) (f := f) (k := k) hl
        (fun x => C (.Epostincr id x l.typeof))
        (ctx_compose hC
          (.ctx_postincr .LV (fun x => x) id l.typeof (.ctx_top .LV)))
      let op : binary_operation := match id with | .Incr => .Oadd | .Decr => .Osub
      have h1 : Csem.step ge S
          (.ExprState f (C (.Epostincr id (.Eloc b ofs bf l.typeof) l.typeof)) k e m) t1
          (.ExprState f (C (.Ecomma
            (.Eassign (.Eloc b ofs bf l.typeof)
              (.Ebinop op (.Eval v1 l.typeof) (.Eval (.Vint 1) type_int32s)
                (incrdecr_type l.typeof)) l.typeof)
            (.Eval v1 l.typeof) l.typeof)) k e m) := by
        refine .inl (.step_rred C f _ k e m t1 _ m
          (.red_postincr id b ofs l.typeof bf m t1 v1 op hderef ?_) hC)
        cases id <;> rfl
      have hbin : sem_binary_operation ge.genv_cenv op v1 l.typeof (.Vint 1) type_int32s m =
          some v2 := by cases id <;> exact hincr
      have hbinC : context .RV .RV (fun x => C (.Ecomma
          (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)
          (.Eval v1 l.typeof) l.typeof)) :=
        ctx_compose hC
          (.ctx_comma .RV _ (.Eval v1 l.typeof) l.typeof
            (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
              (.ctx_top .RV)))
      have h2 : Csem.step ge S _ Events.E0 _ :=
        .inl (.step_rred _ f _ k e m Events.E0 _ m
          (.red_binop op v1 l.typeof (.Vint 1) type_int32s (incrdecr_type l.typeof) m v2 hbin)
          hbinC)
      have hassignC : context .RV .RV
          (fun x => C (.Ecomma x (.Eval v1 l.typeof) l.typeof)) :=
        ctx_compose hC
          (.ctx_comma .RV (fun x => x) (.Eval v1 l.typeof) l.typeof (.ctx_top .RV))
      have h3 : Csem.step ge S _ t2 _ :=
        .inl (.step_rred _ f _ k e m t2 _ m'
          (.red_assign b ofs l.typeof bf v2 (incrdecr_type l.typeof) m v3 t2 m' v'
            hcast hstore) hassignC)
      have h4 : Csem.step ge S
          (.ExprState f (C (.Ecomma (.Eval v' l.typeof) (.Eval v1 l.typeof) l.typeof)) k e m') Events.E0
          (.ExprState f (C (.Eval v1 l.typeof)) k e m') :=
        .inl (.step_rred C f _ k e m' Events.E0 _ m'
          (.red_comma v' l.typeof (.Eval v1 l.typeof) l.typeof m' rfl) hC)
      have hp := star_plus_trans' hs (plus_four' h1 h2 h3 h4)
      simpa [Events.E0, List.append_assoc] using hp
  | step_assignop_stuck => exact False.elim (hnon rfl)
  | step_postincr_stuck => exact False.elim (hnon rfl)

  | step_call f C rf rargs ty k e m targs tres cc vf vargs fd hleft hclass hrf hargs
      hfind htype =>
      have hC := hleft.toContext
      have hs1 := eval_simple_rvalue.steps (S := S) (f := f) (k := k) hrf
        (fun x => C (.Ecall x rargs ty))
        (ctx_compose hC
          (.ctx_call_left .RV (fun x => x) rargs ty (.ctx_top .RV)))
      obtain ⟨raw, hcast, hs2⟩ := eval_simple_list.steps (S := S) (f := f) (k := k)
        hargs (fun args => C (.Ecall (.Eval vf rf.typeof) args ty))
        (.contextlist'_call (.Eval vf rf.typeof) .Enil ty C hC)
      have hcall : callred ge (.Ecall (.Eval vf rf.typeof) (rval_list raw rargs) ty) m
          fd vargs ty :=
        .red_call vf rf.typeof m targs tres cc (rval_list raw rargs) ty fd vargs
          hfind hcast htype hclass
      have hlast : Csem.step ge S
          (.ExprState f (C (.Ecall (.Eval vf rf.typeof) (rval_list raw rargs) ty)) k e m) Events.E0
          (.Callstate fd vargs (.Kcall f e C ty k) m) :=
        .inl (.step_call C f _ k e m fd vargs ty hcall hC)
      simpa [Events.E0, List.append_assoc] using
        star_plus_trans' (star_trans' hs1 hs2) (plus_one' hlast)
  | step_builtin f C ef tyargs rargs ty k e m vargs t vres m' hleft hargs hcall =>
      have hC := hleft.toContext
      obtain ⟨raw, hcast, hs⟩ := eval_simple_list.steps (S := S) (f := f) (k := k)
        hargs (fun args => C (.Ebuiltin ef tyargs args ty))
        (.contextlist'_builtin ef tyargs .Enil ty C hC)
      have hlast : Csem.step ge S
          (.ExprState f (C (.Ebuiltin ef tyargs (rval_list raw rargs) ty)) k e m) t
          (.ExprState f (C (.Eval vres ty)) k e m') :=
        .inl (.step_rred C f _ k e m t _ m'
          (.red_builtin ef tyargs (rval_list raw rargs) ty m vargs t vres m' hcast hcall) hC)
      simpa [Events.E0] using star_plus_trans' hs (plus_one' hlast)

private theorem immSafe_binop {S : ExtSpec} {ge : genv} {e : env}
    {op : binary_operation} {v1 v2 : val} {ty1 ty2 ty : type} {m : Mem.mem}
    (h : imm_safe ge e S .RV
      (.Ebinop op (.Eval v1 ty1) (.Eval v2 ty2) ty) m) :
    ∃ v, sem_binary_operation ge.genv_cenv op v1 ty1 v2 ty2 m = some v := by
  exact imm_safe_invert h (by simp) (by simp)

private theorem immSafe_assign {S : ExtSpec} {ge : genv} {e : env}
    {b : block} {ofs : Ptrofs} {bf : bitfield} {v2 : val}
    {ty1 ty2 ty : type} {m : Mem.mem}
    (h : imm_safe ge e S .RV
      (.Eassign (.Eloc b ofs bf ty1) (.Eval v2 ty2) ty) m) :
    ∃ v m' v' t, ty = ty1 ∧ sem_cast v2 ty2 ty1 m = some v ∧
      assign_loc ge ty1 m b ofs bf v t m' v' := by
  exact imm_safe_invert h (by simp) (by simp)

private theorem assignopStuckSimulation {S : ExtSpec} {ge : genv}
    {f : function} {C : expr → expr} {op : binary_operation}
    {l r : expr} {tyres ty : type} {k : cont} {e : env} {m : Mem.mem}
    {b : block} {ofs : Ptrofs} {bf : bitfield} {v1 v2 : val} {t : Events.trace}
    (hleft : leftcontext .RV .RV C)
    (hl : eval_simple_lvalue ge e m l b ofs bf)
    (hderef : deref_loc ge l.typeof m b ofs bf t v1)
    (hr : eval_simple_rvalue ge e m r v2)
    (hfail :
      match sem_binary_operation ge.genv_cenv op v1 l.typeof v2 r.typeof m with
      | none => True
      | some v3 => match sem_cast v3 tyres l.typeof m with
        | none => True
        | some v4 => ∀ t2 m' v', ¬ assign_loc ge l.typeof m b ofs bf v4 t2 m' v')
    (hty : ty = l.typeof) :
    plus (Csem.step · S) ge
      (.ExprState f (C (.Eassignop op l r tyres ty)) k e m) t .Stuckstate := by
  subst ty
  have hC := hleft.toContext
  have hs1 := eval_simple_lvalue.steps (S := S) (f := f) (k := k) hl
    (fun x => C (.Eassignop op x r tyres l.typeof))
    (ctx_compose hC
      (.ctx_assignop_left .LV (fun x => x) op r tyres l.typeof (.ctx_top .LV)))
  have hs2 := eval_simple_rvalue.steps (S := S) (f := f) (k := k) hr
    (fun x => C (.Eassignop op (.Eloc b ofs bf l.typeof) x tyres l.typeof))
    (ctx_compose hC
      (.ctx_assignop_right .RV (fun x => x) op (.Eloc b ofs bf l.typeof)
        tyres l.typeof (.ctx_top .RV)))
  have h1 : Csem.step ge S
      (.ExprState f (C (.Eassignop op (.Eloc b ofs bf l.typeof)
        (.Eval v2 r.typeof) tyres l.typeof)) k e m) t
      (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
        (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m) :=
    .inl (.step_rred C f _ k e m t _ m
      (.red_assignop op b ofs l.typeof bf v2 r.typeof tyres m t v1 hderef) hC)
  have hbinC : context .RV .RV
      (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)) :=
    ctx_compose hC
      (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
        (.ctx_top .RV))
  cases hbin : sem_binary_operation ge.genv_cenv op v1 l.typeof v2 r.typeof m with
  | none =>
      have hnot : ¬ imm_safe ge e S .RV
          (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) m := by
        intro hsafe
        obtain ⟨v, hv⟩ := immSafe_binop hsafe
        rw [hbin] at hv
        contradiction
      have hstuck : Csem.step ge S
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m)
          Events.E0 .Stuckstate :=
        .inl (.step_stuck
          (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof))
          f _ k e m .RV hbinC hnot)
      simpa [Events.E0, List.append_assoc] using
        star_plus_trans' (star_trans' hs1 hs2) (plus_two' h1 hstuck)
  | some v3 =>
      have h2 : Csem.step ge S
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m) Events.E0
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Eval v3 tyres) l.typeof)) k e m) :=
        .inl (.step_rred
          (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof))
          f _ k e m Events.E0 _ m
          (.red_binop op v1 l.typeof v2 r.typeof tyres m v3 hbin) hbinC)
      cases hcast : sem_cast v3 tyres l.typeof m with
      | none =>
          have hnot : ¬ imm_safe ge e S .RV
              (.Eassign (.Eloc b ofs bf l.typeof) (.Eval v3 tyres) l.typeof) m := by
            intro hsafe
            obtain ⟨v, m', v', t', _, hv, _⟩ := immSafe_assign hsafe
            rw [hcast] at hv
            contradiction
          have hstuck : Csem.step ge S
              (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
                (.Eval v3 tyres) l.typeof)) k e m) Events.E0 .Stuckstate :=
            .inl (.step_stuck C f _ k e m .RV hC hnot)
          simpa [Events.E0, List.append_assoc] using
            star_plus_trans' (star_trans' hs1 hs2) (plus_three' h1 h2 hstuck)
      | some v4 =>
          have hbad : ∀ t2 m' v', ¬ assign_loc ge l.typeof m b ofs bf v4 t2 m' v' := by
            simpa [hbin, hcast] using hfail
          have hnot : ¬ imm_safe ge e S .RV
              (.Eassign (.Eloc b ofs bf l.typeof) (.Eval v3 tyres) l.typeof) m := by
            intro hsafe
            obtain ⟨v, m', v', t', _, hv, ha⟩ := immSafe_assign hsafe
            rw [hcast] at hv
            cases hv
            exact hbad t' m' v' ha
          have hstuck : Csem.step ge S
              (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
                (.Eval v3 tyres) l.typeof)) k e m) Events.E0 .Stuckstate :=
            .inl (.step_stuck C f _ k e m .RV hC hnot)
          simpa [Events.E0, List.append_assoc] using
            star_plus_trans' (star_trans' hs1 hs2) (plus_three' h1 h2 hstuck)

private theorem postincrStuckSimulation {S : ExtSpec} {ge : genv}
    {f : function} {C : expr → expr} {id : incr_or_decr}
    {l : expr} {ty : type} {k : cont} {e : env} {m : Mem.mem}
    {b : block} {ofs : Ptrofs} {bf : bitfield} {v1 : val} {t : Events.trace}
    (hleft : leftcontext .RV .RV C)
    (hl : eval_simple_lvalue ge e m l b ofs bf)
    (hderef : deref_loc ge ty m b ofs bf t v1)
    (hfail :
      match sem_incrdecr ge.genv_cenv id v1 ty m with
      | none => True
      | some v2 => match sem_cast v2 (incrdecr_type ty) ty m with
        | none => True
        | some v3 => ∀ t2 m' v', ¬ assign_loc ge l.typeof m b ofs bf v3 t2 m' v')
    (hty : ty = l.typeof) :
    plus (Csem.step · S) ge
      (.ExprState f (C (.Epostincr id l ty)) k e m) t .Stuckstate := by
  subst ty
  have hC := hleft.toContext
  have hs := eval_simple_lvalue.steps (S := S) (f := f) (k := k) hl
    (fun x => C (.Epostincr id x l.typeof))
    (ctx_compose hC
      (.ctx_postincr .LV (fun x => x) id l.typeof (.ctx_top .LV)))
  let op : binary_operation := match id with | .Incr => .Oadd | .Decr => .Osub
  have h1 : Csem.step ge S
      (.ExprState f (C (.Epostincr id (.Eloc b ofs bf l.typeof) l.typeof)) k e m) t
      (.ExprState f (C (.Ecomma
        (.Eassign (.Eloc b ofs bf l.typeof)
          (.Ebinop op (.Eval v1 l.typeof) (.Eval (.Vint 1) type_int32s)
            (incrdecr_type l.typeof)) l.typeof)
        (.Eval v1 l.typeof) l.typeof)) k e m) := by
    refine .inl (.step_rred C f _ k e m t _ m
      (.red_postincr id b ofs l.typeof bf m t v1 op hderef ?_) hC)
    cases id <;> rfl
  have hbinC : context .RV .RV (fun x => C (.Ecomma
      (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)
      (.Eval v1 l.typeof) l.typeof)) :=
    ctx_compose hC
      (.ctx_comma .RV _ (.Eval v1 l.typeof) l.typeof
        (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
          (.ctx_top .RV)))
  cases hincr : sem_incrdecr ge.genv_cenv id v1 l.typeof m with
  | none =>
      have hbin : sem_binary_operation ge.genv_cenv op v1 l.typeof
          (.Vint 1) type_int32s m = none := by
        cases id <;> exact hincr
      have hnot : ¬ imm_safe ge e S .RV
          (.Ebinop op (.Eval v1 l.typeof) (.Eval (.Vint 1) type_int32s)
            (incrdecr_type l.typeof)) m := by
        intro hsafe
        obtain ⟨v, hv⟩ := immSafe_binop hsafe
        rw [hbin] at hv
        contradiction
      have hstuck : Csem.step ge S
          (.ExprState f (C (.Ecomma
            (.Eassign (.Eloc b ofs bf l.typeof)
              (.Ebinop op (.Eval v1 l.typeof) (.Eval (.Vint 1) type_int32s)
                (incrdecr_type l.typeof)) l.typeof)
            (.Eval v1 l.typeof) l.typeof)) k e m) Events.E0 .Stuckstate :=
        .inl (.step_stuck
          (fun x => C (.Ecomma
            (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)
            (.Eval v1 l.typeof) l.typeof))
          f _ k e m .RV hbinC hnot)
      simpa [Events.E0, List.append_assoc] using
        star_plus_trans' hs (plus_two' h1 hstuck)
  | some v2 =>
      have hbin : sem_binary_operation ge.genv_cenv op v1 l.typeof
          (.Vint 1) type_int32s m = some v2 := by
        cases id <;> exact hincr
      have h2 : Csem.step ge S _ Events.E0 _ :=
        .inl (.step_rred
          (fun x => C (.Ecomma
            (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)
            (.Eval v1 l.typeof) l.typeof))
          f _ k e m Events.E0 _ m
          (.red_binop op v1 l.typeof (.Vint 1) type_int32s
            (incrdecr_type l.typeof) m v2 hbin) hbinC)
      have hassignC : context .RV .RV
          (fun x => C (.Ecomma x (.Eval v1 l.typeof) l.typeof)) :=
        ctx_compose hC
          (.ctx_comma .RV (fun x => x) (.Eval v1 l.typeof) l.typeof (.ctx_top .RV))
      cases hcast : sem_cast v2 (incrdecr_type l.typeof) l.typeof m with
      | none =>
          have hnot : ¬ imm_safe ge e S .RV
              (.Eassign (.Eloc b ofs bf l.typeof)
                (.Eval v2 (incrdecr_type l.typeof)) l.typeof) m := by
            intro hsafe
            obtain ⟨v, m', v', t', _, hv, _⟩ := immSafe_assign hsafe
            rw [hcast] at hv
            contradiction
          have hstuck : Csem.step ge S
              (.ExprState f (C (.Ecomma
                (.Eassign (.Eloc b ofs bf l.typeof)
                  (.Eval v2 (incrdecr_type l.typeof)) l.typeof)
                (.Eval v1 l.typeof) l.typeof)) k e m) Events.E0 .Stuckstate :=
            .inl (.step_stuck
              (fun x => C (.Ecomma x (.Eval v1 l.typeof) l.typeof))
              f _ k e m .RV hassignC hnot)
          simpa [Events.E0, List.append_assoc] using
            star_plus_trans' hs (plus_three' h1 h2 hstuck)
      | some v3 =>
          have hbad : ∀ t2 m' v', ¬ assign_loc ge l.typeof m b ofs bf v3 t2 m' v' := by
            simpa [hincr, hcast] using hfail
          have hnot : ¬ imm_safe ge e S .RV
              (.Eassign (.Eloc b ofs bf l.typeof)
                (.Eval v2 (incrdecr_type l.typeof)) l.typeof) m := by
            intro hsafe
            obtain ⟨v, m', v', t', _, hv, ha⟩ := immSafe_assign hsafe
            rw [hcast] at hv
            cases hv
            exact hbad t' m' v' ha
          have hstuck : Csem.step ge S
              (.ExprState f (C (.Ecomma
                (.Eassign (.Eloc b ofs bf l.typeof)
                  (.Eval v2 (incrdecr_type l.typeof)) l.typeof)
                (.Eval v1 l.typeof) l.typeof)) k e m) Events.E0 .Stuckstate :=
            .inl (.step_stuck
              (fun x => C (.Ecomma x (.Eval v1 l.typeof) l.typeof))
              f _ k e m .RV hassignC hnot)
          simpa [Events.E0, List.append_assoc] using
            star_plus_trans' hs (plus_three' h1 h2 hstuck)

/-- Every deterministic expression step is simulated by a nonempty sequence
of steps of the nondeterministic C semantics, including the two failure
transitions to `Stuckstate`. -/
private theorem estepSimulation {S : ExtSpec} {ge : genv} {s1 s2 : state} {t : Events.trace}
    (h : estep ge S s1 t s2) :
    plus (Csem.step · S) ge s1 t s2 := by
  by_cases hnon : s2 ≠ .Stuckstate
  · exact estepSimulationNonstuck h hnon
  · have heq : s2 = .Stuckstate := by
      apply Classical.byContradiction
      exact hnon
    subst s2
    cases h with
    | step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1 v2 t
        hleft hl hderef hr hfail hty =>
        exact assignopStuckSimulation hleft hl hderef hr hfail hty
    | step_postincr_stuck f C id l ty k e m b ofs bf v1 t
        hleft hl hderef hfail hty =>
        exact postincrStuckSimulation hleft hl hderef hfail hty

private theorem nonEval_match : (a : expr) → (∀ v ty, a ≠ .Eval v ty) →
    (match a with | .Eval _ _ => False | _ => True)
  | .Eval v ty, h => h v ty rfl
  | .Evar _ _, _ | .Efield _ _ _, _ | .Evalof _ _, _ | .Ederef _ _, _
  | .Eaddrof _ _, _ | .Eunop _ _ _, _ | .Ebinop _ _ _ _, _ | .Ecast _ _, _
  | .Eseqand _ _ _, _ | .Eseqor _ _ _, _ | .Econdition _ _ _ _, _
  | .Esizeof _ _, _ | .Ealignof _ _, _ | .Eassign _ _ _, _
  | .Eassignop _ _ _ _ _, _ | .Epostincr _ _ _, _ | .Ecomma _ _ _, _
  | .Ecall _ _ _, _ | .Ebuiltin _ _ _ _, _ | .Eloc _ _ _ _, _
  | .Eparen _ _ _, _ => True.intro

/-- A safe non-value expression admits the next deterministic expression
step selected by `Cstrategy`. -/
private theorem canEstep {S : ExtSpec} {ge : genv} {f : function} {a : expr}
    {k : cont} {e : env} {m : Mem.mem}
    (hsafe : safe ge S (.ExprState f a k e m))
    (hnot : ∀ v ty, a ≠ .Eval v ty) :
    ∃ t s', estep ge S (.ExprState f a k e m) t s' := by
  have hd := decomposeExpr a .RV (fun x => x) (.ctx_top .RV) hsafe
  rcases decomposeTop_of_decompose hd with hs | ⟨C, redex, heq, hside, hleft⟩
  ·
      obtain ⟨v, hv⟩ := simpleCanEval a .RV (fun x => x) hs (.ctx_top .RV) hsafe
      exact ⟨Events.E0, .ExprState f (.Eval v a.typeof) k e m,
        .step_expr f a k e m v a.typeof hv (nonEval_match a hnot) rfl⟩
  ·
      subst a
      have hC := hleft.toContext
      cases redex with
      | Eval => contradiction
      | Evar => contradiction
      | Efield => contradiction
      | Ederef => contradiction
      | Eaddrof => contradiction
      | Eunop => contradiction
      | Ebinop => contradiction
      | Ecast => contradiction
      | Esizeof => contradiction
      | Ealignof => contradiction
      | Eloc => contradiction
      | Evalof l ty =>
          obtain ⟨hs, hvol⟩ := hside
          have hctx : context .LV .RV (fun x => C (.Evalof x ty)) :=
            ctx_compose hC (.ctx_rvalof .LV (fun x => x) ty (.ctx_top .LV))
          obtain ⟨b, ofs, bf, hl, hsafe'⟩ := simpleCanEvalLvalue hs hctx hsafe
          obtain ⟨hty, t, v, hderef⟩ := imm_safe_invert
            (safe_imm_safe' hsafe' hC) (by simp) (by simp)
          exact ⟨t, .ExprState f (C (.Eval v ty)) k e m,
            .step_rvalof_volatile f C l ty k e m b ofs bf t v
              hleft hl hderef hty.symm (by simpa [← hty] using hvol)⟩
      | Eseqand r1 r2 ty =>
          have hctx : context .RV .RV (fun x => C (.Eseqand x r2 ty)) :=
            ctx_compose hC (.ctx_seqand .RV (fun x => x) r2 ty (.ctx_top .RV))
          obtain ⟨v, hv, hsafe'⟩ := simpleCanEvalRvalue hside hctx hsafe
          obtain ⟨b, hb⟩ := imm_safe_invert
            (safe_imm_safe' hsafe' hC) (by simp) (by simp)
          cases b with
          | false => exact ⟨Events.E0, _, .step_seqand_false f C r1 r2 ty k e m v hleft hv hb⟩
          | true => exact ⟨Events.E0, _, .step_seqand_true f C r1 r2 ty k e m v hleft hv hb⟩
      | Eseqor r1 r2 ty =>
          have hctx : context .RV .RV (fun x => C (.Eseqor x r2 ty)) :=
            ctx_compose hC (.ctx_seqor .RV (fun x => x) r2 ty (.ctx_top .RV))
          obtain ⟨v, hv, hsafe'⟩ := simpleCanEvalRvalue hside hctx hsafe
          obtain ⟨b, hb⟩ := imm_safe_invert
            (safe_imm_safe' hsafe' hC) (by simp) (by simp)
          cases b with
          | false => exact ⟨Events.E0, _, .step_seqor_false f C r1 r2 ty k e m v hleft hv hb⟩
          | true => exact ⟨Events.E0, _, .step_seqor_true f C r1 r2 ty k e m v hleft hv hb⟩
      | Econdition r1 r2 r3 ty =>
          have hctx : context .RV .RV (fun x => C (.Econdition x r2 r3 ty)) :=
            ctx_compose hC
              (.ctx_condition .RV (fun x => x) r2 r3 ty (.ctx_top .RV))
          obtain ⟨v, hv, hsafe'⟩ := simpleCanEvalRvalue hside hctx hsafe
          obtain ⟨b, hb⟩ := imm_safe_invert
            (safe_imm_safe' hsafe' hC) (by simp) (by simp)
          exact ⟨Events.E0, _, .step_condition f C r1 r2 r3 ty k e m v b hleft hv hb⟩
      | Eassign l r ty =>
          obtain ⟨hsl, hsr⟩ := hside
          have hctxl : context .LV .RV (fun x => C (.Eassign x r ty)) :=
            ctx_compose hC
              (.ctx_assign_left .LV (fun x => x) r ty (.ctx_top .LV))
          obtain ⟨b, ofs, bf, hl, hsafe1⟩ := simpleCanEvalLvalue hsl hctxl hsafe
          have hctxr : context .RV .RV
              (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x ty)) :=
            ctx_compose hC
              (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) ty
                (.ctx_top .RV))
          obtain ⟨v, hr, hsafe2⟩ := simpleCanEvalRvalue hsr hctxr hsafe1
          obtain ⟨v1, m', v', t, hty, hcast, hstore⟩ :=
            immSafe_assign (safe_imm_safe' hsafe2 hC)
          exact ⟨t, .ExprState f (C (.Eval v' ty)) k e m',
            .step_assign f C l r ty k e m b ofs bf v v1 t m' v'
              hleft hl hr hcast hstore hty⟩
      | Eassignop op l r tyres ty =>
          obtain ⟨hsl, hsr⟩ := hside
          have hctxl : context .LV .RV (fun x => C (.Eassignop op x r tyres ty)) :=
            ctx_compose hC
              (.ctx_assignop_left .LV (fun x => x) op r tyres ty (.ctx_top .LV))
          obtain ⟨b, ofs, bf, hl, hsafe1⟩ := simpleCanEvalLvalue hsl hctxl hsafe
          have hctxr : context .RV .RV
              (fun x => C (.Eassignop op (.Eloc b ofs bf l.typeof) x tyres ty)) :=
            ctx_compose hC
              (.ctx_assignop_right .RV (fun x => x) op (.Eloc b ofs bf l.typeof)
                tyres ty (.ctx_top .RV))
          obtain ⟨v2, hr, hsafe2⟩ := simpleCanEvalRvalue hsr hctxr hsafe1
          obtain ⟨t1, v1, hty, hderef⟩ := imm_safe_invert
            (safe_imm_safe' hsafe2 hC) (by simp) (by simp)
          cases hbin : sem_binary_operation ge.genv_cenv op v1 l.typeof v2 r.typeof m with
          | none =>
              exact ⟨t1, .Stuckstate,
                .step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1 v2 t1
                  hleft hl hderef hr (by simp [hbin]) hty⟩
          | some v3 =>
              cases hcast : sem_cast v3 tyres l.typeof m with
              | none =>
                  exact ⟨t1, .Stuckstate,
                    .step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1 v2 t1
                      hleft hl hderef hr (by simp [hbin, hcast]) hty⟩
              | some v4 =>
                  by_cases hstore : ∃ t2 m' v', assign_loc ge l.typeof m b ofs bf v4 t2 m' v'
                  · obtain ⟨t2, m', v', hstore⟩ := hstore
                    exact ⟨t1 ++ t2, .ExprState f (C (.Eval v' ty)) k e m',
                      .step_assignop f C op l r tyres ty k e m b ofs bf v1 v2 v3 v4
                        t1 t2 m' v' (t1 ++ t2) hleft hl hderef hr hbin hcast hstore
                        hty rfl⟩
                  · exact ⟨t1, .Stuckstate,
                      .step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1 v2 t1
                        hleft hl hderef hr (by simpa [hbin, hcast] using hstore) hty⟩
      | Epostincr id l ty =>
          have hctx : context .LV .RV (fun x => C (.Epostincr id x ty)) :=
            ctx_compose hC
              (.ctx_postincr .LV (fun x => x) id ty (.ctx_top .LV))
          obtain ⟨b, ofs, bf, hl, hsafe'⟩ := simpleCanEvalLvalue hside hctx hsafe
          obtain ⟨t1, v1, hty, hderef⟩ := imm_safe_invert
            (safe_imm_safe' hsafe' hC) (by simp) (by simp)
          cases hincr : sem_incrdecr ge.genv_cenv id v1 ty m with
          | none =>
              exact ⟨t1, .Stuckstate,
                .step_postincr_stuck f C id l ty k e m b ofs bf v1 t1
                  hleft hl hderef (by simp [hincr]) hty⟩
          | some v2 =>
              cases hcast : sem_cast v2 (incrdecr_type ty) ty m with
              | none =>
                  exact ⟨t1, .Stuckstate,
                    .step_postincr_stuck f C id l ty k e m b ofs bf v1 t1
                      hleft hl hderef (by simp [hincr, hcast]) hty⟩
              | some v3 =>
                  by_cases hstore : ∃ t2 m' v', assign_loc ge ty m b ofs bf v3 t2 m' v'
                  · obtain ⟨t2, m', v', hstore⟩ := hstore
                    exact ⟨t1 ++ t2, .ExprState f (C (.Eval v1 ty)) k e m',
                      .step_postincr f C id l ty k e m b ofs bf v1 v2 v3 t1 t2 m' v'
                        (t1 ++ t2) hleft hl hderef hincr hcast hstore hty rfl⟩
                  · exact ⟨t1, .Stuckstate,
                      have hbad : ∀ t2 m' v',
                          ¬ assign_loc ge l.typeof m b ofs bf v3 t2 m' v' := by
                        intro t2 m' v' ha
                        apply hstore
                        exact ⟨t2, m', v', hty ▸ ha⟩
                      .step_postincr_stuck f C id l ty k e m b ofs bf v1 t1
                        hleft hl hderef (by simpa [hincr, hcast] using hbad) hty⟩
      | Ecomma r1 r2 ty =>
          have hctx : context .RV .RV (fun x => C (.Ecomma x r2 ty)) :=
            ctx_compose hC (.ctx_comma .RV (fun x => x) r2 ty (.ctx_top .RV))
          obtain ⟨v, hv, hsafe'⟩ := simpleCanEvalRvalue hside hctx hsafe
          have hty := imm_safe_invert
            (safe_imm_safe' hsafe' hC) (by simp) (by simp)
          exact ⟨Events.E0, .ExprState f (C r2) k e m,
            .step_comma f C r1 r2 ty k e m v hleft hv hty.symm⟩
      | Ecall rf args ty =>
          obtain ⟨hsf, hsa⟩ := hside
          have hctx : context .RV .RV (fun x => C (.Ecall x args ty)) :=
            ctx_compose hC
              (.ctx_call_left .RV (fun x => x) args ty (.ctx_top .RV))
          obtain ⟨vf, hvf, hsafe1⟩ := simpleCanEvalRvalue hsf hctx hsafe
          let D := fun xs => C (.Ecall (.Eval vf rf.typeof) xs ty)
          have hD : contextlist' D := .contextlist'_call (.Eval vf rf.typeof) .Enil ty C hC
          obtain ⟨raw, hraw⟩ := simple_list_can_eval ge S f k e m args D hsa hD hsafe1
          have hsteps := eval_simple_list_steps ge S f k e m _ _ hraw D hD
          have hsafe2 := safe_steps ge S _ _ hsafe1 hsteps
          have hi := imm_safe_invert
            (safe_imm_safe' hsafe2 hC) (by simp) (by simp)
          obtain ⟨targs, tres, cc, fd, vargs, hclass, hfind, hcast, htype⟩ :=
            hi (rval_list_all_values raw args)
          have hargs := can_eval_simple_list ge e m _ _ hraw _ _ hcast
          exact ⟨Events.E0, .Callstate fd vargs (.Kcall f e C ty k) m,
            .step_call f C rf args ty k e m targs tres cc vf vargs fd
              hleft hclass hvf hargs hfind htype⟩
      | Ebuiltin ef tys args ty =>
          let D := fun xs => C (.Ebuiltin ef tys xs ty)
          have hD : contextlist' D := .contextlist'_builtin ef tys .Enil ty C hC
          obtain ⟨raw, hraw⟩ := simple_list_can_eval ge S f k e m args D hside hD hsafe
          have hsteps := eval_simple_list_steps ge S f k e m _ _ hraw D hD
          have hsafe' := safe_steps ge S _ _ hsafe hsteps
          have hi := imm_safe_invert
            (safe_imm_safe' hsafe' hC) (by simp) (by simp)
          obtain ⟨vargs, t, vres, m', hcast, hext⟩ :=
            hi (rval_list_all_values raw args)
          exact ⟨t, .ExprState f (C (.Eval vres ty)) k e m',
            .step_builtin f C ef tys args ty k e m vargs t vres m'
              hleft (can_eval_simple_list ge e m _ _ hraw _ _ hcast) hext⟩
      | Eparen r tycast ty =>
          have hctx : context .RV .RV (fun x => C (.Eparen x tycast ty)) :=
            ctx_compose hC
              (.ctx_paren .RV (fun x => x) tycast ty (.ctx_top .RV))
          obtain ⟨v1, hv1, hsafe'⟩ := simpleCanEvalRvalue hside hctx hsafe
          obtain ⟨v, hcast⟩ := imm_safe_invert
            (safe_imm_safe' hsafe' hC) (by simp) (by simp)
          exact ⟨Events.E0, .ExprState f (C (.Eval v ty)) k e m,
            .step_paren f C r tycast ty k e m v1 v hleft hv1 hcast⟩

private theorem context_nonEval {C : expr → expr} {a : expr} {frm : kind}
    (hC : context frm .RV C) (ha : ∀ v ty, a ≠ .Eval v ty) :
    ∀ v ty, C a ≠ .Eval v ty := by
  cases hC with
  | ctx_top => exact ha
  | ctx_rvalof | ctx_addrof | ctx_unop
  | ctx_binop_left | ctx_binop_right | ctx_cast | ctx_seqand | ctx_seqor
  | ctx_condition | ctx_assign_left | ctx_assign_right | ctx_assignop_left
  | ctx_assignop_right | ctx_postincr | ctx_call_left | ctx_call_right
  | ctx_builtin | ctx_comma | ctx_paren => simp

private theorem lred_nonEval {ge : genv} {e : env} {a a' : expr} {m m' : Mem.mem}
    (h : lred ge e a m a' m') : ∀ v ty, a ≠ .Eval v ty := by
  cases h <;> simp

private theorem rred_nonEval {S : ExtSpec} {ge : genv} {a a' : expr}
    {m m' : Mem.mem} {t : Events.trace} (h : rred ge S a m t a' m') :
    ∀ v ty, a ≠ .Eval v ty := by
  cases h <;> simp

private theorem callred_nonEval {ge : genv} {a : expr} {m : Mem.mem} {fd : fundef}
    {args : List val} {ty : type} (h : callred ge a m fd args ty) :
    ∀ v ty, a ≠ .Eval v ty := by
  cases h <;> simp

/-- Safe C states either are final or can take a strategy step. -/
private theorem progress_aux {S : ExtSpec} {ge : genv} {s : state}
    (hsafe : safe ge S s) :
    (∃ r, Csem.final_state s r) ∨ (∃ t s', step ge S s t s') := by
  rcases hsafe s (star_refl s) with hfinal | ⟨t, s', hstep⟩
  · exact .inl hfinal
  · right
    rcases hstep with hestep | hsstep
    · cases hestep with
      | step_lred C f a k e m a' m' hred hC =>
          obtain ⟨t, s', hs⟩ := canEstep hsafe (context_nonEval hC (lred_nonEval hred))
          exact ⟨t, s', .inl hs⟩
      | step_rred C f a k e m t a' m' hred hC =>
          obtain ⟨t, s', hs⟩ := canEstep hsafe (context_nonEval hC (rred_nonEval hred))
          exact ⟨t, s', .inl hs⟩
      | step_call C f a k e m fd args ty hred hC =>
          obtain ⟨t, s', hs⟩ := canEstep hsafe (context_nonEval hC (callred_nonEval hred))
          exact ⟨t, s', .inl hs⟩
      | step_stuck C f a k e m K hC hnot =>
          exact False.elim (hnot (safe_imm_safe' hsafe hC))
    · exact ⟨t, s', .inr hsstep⟩

theorem estep_simulation :
    ∀ s t s',
    estep ge S s t s' → plus (Csem.step · S) ge s t s' := by
  intro s t s' h
  exact (estepSimulation h)

theorem can_estep :
    ∀ f a k e m,
    safe ge S (ExprState f a k e m) →
    (match a with | Eval _ _ => False | _ => True) →
    ∃ t, ∃ s, estep ge S (ExprState f a k e m) t s := by
  intro f a k e m hsafe ha
  exact canEstep hsafe (by intro v ty h; subst h; exact ha)

/-! Simulation for all states -/

theorem step_simulation :
    ∀ s1 t s2,
    step ge S s1 t s2 → plus (Csem.step · S) ge s1 t s2 := by
  intro s1 t s2 h
  rcases h with h | h
  · exact estep_simulation ge S _ _ _ h
  · exact plus_one _ _ _ _ (Or.inr h)

theorem progress :
    ∀ s,
    safe ge S s → (∃ r, final_state s r) ∨ (∃ t, ∃ s', step ge S s t s') :=
  fun _ hsafe => progress_aux hsafe

end STRATEGY

/-- The semantics that follows the strategy. -/

def semantics (S : ExtSpec) (p : program) : Smallstep.semantics :=
  let ge := globalenv p
  Semantics_gen Csem.state genv (fun ge => step ge S) (initial_state p) final_state ge
    (Globalenvs.Genv.to_senv ge.genv_genv)

-- Lean: projections of `semantics`, used by `simp` in this file (local simp lemmas).
private theorem semantics_state (S : ExtSpec) (p : program) :
    (semantics S p).state = Csem.state := rfl

private theorem semantics_step (S : ExtSpec) (p : program) :
    (semantics S p).step = (fun ge => step ge S) := rfl

attribute [local simp] semantics_state semantics_step

/-- This semantics is receptive to changes in events. -/

theorem deref_loc_trace :
    ∀ (ge : genv) ty m b ofs bf t v,
    deref_loc ge ty m b ofs bf t v →
    match t with | [] => True | [_] => True | _ => False := by
  intro ge ty m b ofs bf t v h
  cases h with
  | deref_loc_volatile _ _ _ _ _ hv => cases hv <;> simp
  | _ => simp

theorem deref_loc_receptive :
    ∀ (ge : genv) ty m b ofs bf ev1 t1 v ev2,
    deref_loc ge ty m b ofs bf (ev1 :: t1) v →
    Events.match_traces (ge : Globalenvs.Senv.t) [ev1] [ev2] →
    t1 = [] ∧ ∃ v', deref_loc ge ty m b ofs bf [ev2] v' := by
  intro ge ty m b ofs bf ev1 t1 v ev2 h hm
  have ht1 : t1 = [] := by
    have := deref_loc_trace ge ty m b ofs bf _ v h
    cases t1 with
    | nil => rfl
    | cons _ _ => exact this.elim
  subst ht1
  refine ⟨rfl, ?_⟩
  cases h with
  | deref_loc_volatile chunk t v hmode hvol hl =>
      obtain ⟨v₂, hl₂⟩ := Events.volatile_load_receptive _ _ _ _ _ _ _ _ hl hm
      exact ⟨v₂, .deref_loc_volatile chunk _ _ hmode hvol hl₂⟩

theorem assign_loc_trace :
    ∀ (ge : genv) ty m b ofs bf t v m' v',
    assign_loc ge ty m b ofs bf v t m' v' →
    match t with | [] => True | [ev] => Events.output_event ev | _ => False := by
  intro ge ty m b ofs bf t v m' v' h
  cases h with
  | assign_loc_volatile _ _ _ _ _ _ hv => cases hv <;> simp [Events.output_event]
  | _ => simp

theorem assign_loc_receptive :
    ∀ (ge : genv) ty m b ofs bf ev1 t1 v m' v' ev2,
    assign_loc ge ty m b ofs bf v (ev1 :: t1) m' v' →
    Events.match_traces (ge : Globalenvs.Senv.t) [ev1] [ev2] →
    ev1 :: t1 = [ev2] := by
  intro ge ty m b ofs bf ev1 t1 v m' v' ev2 h hm
  have ht1 : t1 = [] := by
    have := assign_loc_trace ge ty m b ofs bf _ v m' v' h
    cases t1 with
    | nil => rfl
    | cons _ _ => exact this.elim
  subst ht1
  cases h with
  | assign_loc_volatile _ _ _ _ _ _ hs => exact Events.volatile_store_receptive _ _ _ _ _ _ _ _ _ hs hm

-- Lean: trace-shape helpers of the previous port, over Rocq's `Events.output_trace`; the
-- well-behavedness of one trace is the body of Rocq's `well_behaved_traces`.
private def wellBehavedTrace (t : Events.trace) : Prop :=
  match t with | [] => True | _ :: t' => Events.output_trace t'

private theorem wellBehavedOfLengthOne {t : Events.trace} (h : t.length ≤ 1) :
    wellBehavedTrace t := by
  unfold wellBehavedTrace
  cases t with
  | nil => trivial
  | cons ev tail =>
      have : tail = [] := by
        apply List.eq_nil_of_length_eq_zero
        simpa using h
      subst tail
      simp [Events.output_trace]

private theorem derefLocTraceLength {ge : genv} {ty : type} {m : Mem.mem}
    {b : block} {ofs : Ptrofs} {bf : bitfield} {t : Events.trace} {v : val}
    (h : deref_loc ge ty m b ofs bf t v) : t.length ≤ 1 := by
  cases h with
  | deref_loc_volatile _ _ _ _ _ hv => cases hv <;> simp
  | _ => simp

private theorem assignLocOutput {ge : genv} {ty : type} {m : Mem.mem}
    {b : block} {ofs : Ptrofs} {bf : bitfield} {v : val} {t : Events.trace}
    {m' : Mem.mem} {v' : val} (h : assign_loc ge ty m b ofs bf v t m' v') :
    Events.output_trace t := by
  have volatileStoreOutput : ∀ {ge : Globalenvs.Senv.t} {chunk m b ofs v t m'},
      Events.volatile_store ge chunk m b ofs v t m' → Events.output_trace t := by
    intro ge chunk m b ofs v t m' hv
    cases hv <;> simp [Events.output_trace, Events.output_event, Events.E0]
  cases h with
  | assign_loc_volatile _ _ _ _ _ _ hv =>
      exact volatileStoreOutput hv
  | _ => simp [Events.output_trace, Events.E0]

private theorem assignLocTraceLength {ge : genv} {ty : type} {m : Mem.mem}
    {b : block} {ofs : Ptrofs} {bf : bitfield} {v : val} {t : Events.trace}
    {m' : Mem.mem} {v' : val} (h : assign_loc ge ty m b ofs bf v t m' v') :
    t.length ≤ 1 := by
  cases h with
  | assign_loc_volatile _ _ _ _ _ _ hv => cases hv <;> simp
  | _ => simp

private theorem appendWellBehaved {t₁ t₂ : Events.trace}
    (h₁ : t₁.length ≤ 1) (h₂ : Events.output_trace t₂) :
    wellBehavedTrace (t₁ ++ t₂) := by
  unfold wellBehavedTrace
  cases t₁ with
  | nil =>
      cases t₂ with
      | nil => trivial
      | cons ev tail => exact h₂.2
  | cons ev tail =>
      have htail : tail = [] := by
        apply List.eq_nil_of_length_eq_zero
        simpa using h₁
      subst tail
      simpa using h₂

private theorem estepWellBehaved {S : ExtSpec} (hSingle : S.SingleEvents)
    {ge : genv} {s t s'} (h : estep ge S s t s') :
    wellBehavedTrace t := by
  cases h <;> subst_vars
  all_goals try {simp [wellBehavedTrace]}
  all_goals first
    | apply wellBehavedOfLengthOne
      apply derefLocTraceLength
      assumption
    | apply wellBehavedOfLengthOne
      apply Events.external_call_trace_length_props _ hSingle
      assumption
    | apply appendWellBehaved
      · apply derefLocTraceLength
        assumption
      · apply assignLocOutput
        assumption
    | apply wellBehavedOfLengthOne
      apply assignLocTraceLength
      assumption

private theorem sstepWellBehaved {S : ExtSpec} (hSingle : S.SingleEvents)
    {ge : genv} {s t s'} (h : sstep ge S s t s') :
    wellBehavedTrace t := by
  cases h
  all_goals try {simp [wellBehavedTrace]}
  all_goals first
    | apply wellBehavedOfLengthOne
      apply Events.external_call_trace_length_props _ hSingle
      assumption


-- Lean: Rocq's `well_behaved_traces` part of `semantics_strongly_receptive`.
private theorem semanticsWellBehaved (S : ExtSpec) (hSingle : S.SingleEvents)
    (p : program) :
    Smallstep.well_behaved_traces (semantics S p) := by
  intro s t s' h
  rcases h with h | h
  · exact estepWellBehaved hSingle h
  · exact sstepWellBehaved hSingle h

private theorem tailNil {ev : Events.event} {tail : Events.trace} (h : (ev :: tail).length ≤ 1) :
    tail = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp only [List.length_cons] at h
  omega

-- Lean: the general form of `deref_loc_receptive` (previous port).
private theorem derefLocReceptive {ge : genv}
    {ty : type} {m : Mem.mem} {b : block} {ofs : Ptrofs} {bf : bitfield} {t₁ t₂ : Events.trace} {v₁ : val}
    (h : deref_loc ge ty m b ofs bf t₁ v₁) (hm : Events.match_traces (ge : Globalenvs.Senv.t) t₁ t₂) :
    ∃ v₂, deref_loc ge ty m b ofs bf t₂ v₂ := by
  have h' := h
  cases h with
  | deref_loc_volatile chunk t v hmode hvol hl =>
      obtain ⟨v₂, hl₂⟩ := Events.volatile_load_receptive _ _ _ _ _ _ _ _ hl hm
      exact ⟨v₂, .deref_loc_volatile chunk _ _ hmode hvol hl₂⟩
  | _ =>
      have h₂ : t₂ = Events.E0 := by cases hm; rfl
      subst h₂
      exact ⟨_, h'⟩

-- Lean: the general form of `assign_loc_receptive` (previous port).
private theorem assignLocReceptive {ge : genv}
    {ty : type} {m : Mem.mem} {b : block} {ofs : Ptrofs} {bf : bitfield} {v : val} {t₁ t₂ : Events.trace}
    {m' : Mem.mem} {v' : val}
    (h : assign_loc ge ty m b ofs bf v t₁ m' v') (hm : Events.match_traces (ge : Globalenvs.Senv.t) t₁ t₂) :
    t₂ = t₁ := by
  cases h with
  | assign_loc_volatile _ _ _ _ _ _ hs => exact (Events.volatile_store_receptive _ _ _ _ _ _ _ _ _ hs hm).symm
  | _ => cases hm; rfl

private theorem estepReceptive {S : ExtSpec} (hS : S.ReceptiveDeterminate)
    (hSingle : S.SingleEvents) {ge : genv}
    {s : state} {t : Events.trace} {s₁ : state} (h : estep ge S s t s₁)
    {ev₁ : Events.event} {tail₁ : Events.trace} {ev₂ : Events.event} (ht : t = ev₁ :: tail₁)
    (hm : Events.match_traces (ge : Globalenvs.Senv.t) [ev₁] [ev₂]) :
    ∃ s₂ tail₂, estep ge S s (ev₂ :: tail₂) s₂ := by
  cases h with
  | step_rvalof_volatile f C l ty k e m b ofs bf t v hC hl hd hty hvol =>
      subst ht
      have htail := tailNil (derefLocTraceLength hd)
      subst htail
      obtain ⟨v₂, hd₂⟩ := derefLocReceptive hd hm
      exact ⟨_, [], .step_rvalof_volatile f C l ty k e m b ofs bf _ v₂ hC hl hd₂ hty hvol⟩
  | step_assign f C l r ty k e m b ofs bf v v1 t m' v' hC hl hr hc ha hty =>
      subst ht
      have htail := tailNil (assignLocTraceLength ha)
      subst htail
      have heq : ev₂ = ev₁ := by simpa using assignLocReceptive ha hm
      subst heq
      exact ⟨_, [], .step_assign f C l r ty k e m b ofs bf v v1 _ m' v' hC hl hr hc ha hty⟩
  | step_assignop f C op l r tyres ty k e m b ofs bf v1 v2 v3 v4 t1 t2 m' v' t
      hC hl hd hr hop hcast ha hty htt =>
      subst htt
      cases t1 with
      | nil =>
          simp only [List.nil_append] at ht
          subst ht
          have htail := tailNil (assignLocTraceLength ha)
          subst htail
          have heq : ev₂ = ev₁ := by simpa using assignLocReceptive ha hm
          subst heq
          exact ⟨_, [], .step_assignop f C op l r tyres ty k e m b ofs bf v1 v2 v3 v4 [] _ m' v'
            _ hC hl hd hr hop hcast ha hty rfl⟩
      | cons ev₀ t₀ =>
          simp only [List.cons_append, List.cons.injEq] at ht
          obtain ⟨rfl, -⟩ := ht
          have ht₀ := tailNil (derefLocTraceLength hd)
          subst ht₀
          obtain ⟨v1', hd'⟩ := derefLocReceptive hd hm
          cases hop' : sem_binary_operation ge.genv_cenv op v1' l.typeof v2 r.typeof m with
          | none =>
              exact ⟨_, [], .step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1' v2 _
                hC hl hd' hr (by simp only [hop']) hty⟩
          | some v3' =>
              cases hcast' : sem_cast v3' tyres l.typeof m with
              | none =>
                  exact ⟨_, [], .step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1' v2 _
                    hC hl hd' hr (by simp only [hop', hcast']) hty⟩
              | some v4' =>
                  by_cases hex : ∃ t2' m'' v'', assign_loc ge l.typeof m b ofs bf v4' t2' m'' v''
                  · obtain ⟨t2', m'', v'', ha'⟩ := hex
                    exact ⟨_, t2', .step_assignop f C op l r tyres ty k e m b ofs bf v1' v2 v3' v4'
                      [ev₂] t2' m'' v'' _ hC hl hd' hr hop' hcast' ha' hty rfl⟩
                  · refine ⟨_, [], .step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1' v2 _
                      hC hl hd' hr ?_ hty⟩
                    simp only [hop', hcast']
                    intro t2' m'' v'' ha'
                    exact hex ⟨t2', m'', v'', ha'⟩
  | step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1 v2 t hC hl hd hr _ hty =>
      subst ht
      have ht₀ := tailNil (derefLocTraceLength hd)
      subst ht₀
      obtain ⟨v1', hd'⟩ := derefLocReceptive hd hm
      cases hop' : sem_binary_operation ge.genv_cenv op v1' l.typeof v2 r.typeof m with
      | none =>
          exact ⟨_, [], .step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1' v2 _
            hC hl hd' hr (by simp only [hop']) hty⟩
      | some v3' =>
          cases hcast' : sem_cast v3' tyres l.typeof m with
          | none =>
              exact ⟨_, [], .step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1' v2 _
                hC hl hd' hr (by simp only [hop', hcast']) hty⟩
          | some v4' =>
              by_cases hex : ∃ t2' m'' v'', assign_loc ge l.typeof m b ofs bf v4' t2' m'' v''
              · obtain ⟨t2', m'', v'', ha'⟩ := hex
                exact ⟨_, t2', .step_assignop f C op l r tyres ty k e m b ofs bf v1' v2 v3' v4'
                  [ev₂] t2' m'' v'' _ hC hl hd' hr hop' hcast' ha' hty rfl⟩
              · refine ⟨_, [], .step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1' v2 _
                  hC hl hd' hr ?_ hty⟩
                simp only [hop', hcast']
                intro t2' m'' v'' ha'
                exact hex ⟨t2', m'', v'', ha'⟩
  | step_postincr f C id l ty k e m b ofs bf v1 v2 v3 t1 t2 m' v' t
      hC hl hd hinc hcast ha hty htt =>
      subst htt
      cases t1 with
      | nil =>
          simp only [List.nil_append] at ht
          subst ht
          have htail := tailNil (assignLocTraceLength ha)
          subst htail
          have heq : ev₂ = ev₁ := by simpa using assignLocReceptive ha hm
          subst heq
          exact ⟨_, [], .step_postincr f C id l ty k e m b ofs bf v1 v2 v3 [] _ m' v'
            _ hC hl hd hinc hcast ha hty rfl⟩
      | cons ev₀ t₀ =>
          simp only [List.cons_append, List.cons.injEq] at ht
          obtain ⟨rfl, -⟩ := ht
          have ht₀ := tailNil (derefLocTraceLength hd)
          subst ht₀
          obtain ⟨v1', hd'⟩ := derefLocReceptive hd hm
          cases hinc' : sem_incrdecr ge.genv_cenv id v1' ty m with
          | none =>
              exact ⟨_, [], .step_postincr_stuck f C id l ty k e m b ofs bf v1' _
                hC hl hd' (by simp only [hinc']) hty⟩
          | some v2' =>
              cases hcast' : sem_cast v2' (incrdecr_type ty) ty m with
              | none =>
                  exact ⟨_, [], .step_postincr_stuck f C id l ty k e m b ofs bf v1' _
                    hC hl hd' (by simp only [hinc', hcast']) hty⟩
              | some v3' =>
                  by_cases hex : ∃ t2' m'' v'', assign_loc ge ty m b ofs bf v3' t2' m'' v''
                  · obtain ⟨t2', m'', v'', ha'⟩ := hex
                    exact ⟨_, t2', .step_postincr f C id l ty k e m b ofs bf v1' v2' v3'
                      [ev₂] t2' m'' v'' _ hC hl hd' hinc' hcast' ha' hty rfl⟩
                  · refine ⟨_, [], .step_postincr_stuck f C id l ty k e m b ofs bf v1' _
                      hC hl hd' ?_ hty⟩
                    simp only [hinc', hcast']
                    intro t2' m'' v'' ha'
                    exact hex ⟨t2', m'', v'', hty ▸ ha'⟩
  | step_postincr_stuck f C id l ty k e m b ofs bf v1 t hC hl hd _ hty =>
      subst ht
      have ht₀ := tailNil (derefLocTraceLength hd)
      subst ht₀
      obtain ⟨v1', hd'⟩ := derefLocReceptive hd hm
      cases hinc' : sem_incrdecr ge.genv_cenv id v1' ty m with
      | none =>
          exact ⟨_, [], .step_postincr_stuck f C id l ty k e m b ofs bf v1' _
            hC hl hd' (by simp only [hinc']) hty⟩
      | some v2' =>
          cases hcast' : sem_cast v2' (incrdecr_type ty) ty m with
          | none =>
              exact ⟨_, [], .step_postincr_stuck f C id l ty k e m b ofs bf v1' _
                hC hl hd' (by simp only [hinc', hcast']) hty⟩
          | some v3' =>
              by_cases hex : ∃ t2' m'' v'', assign_loc ge ty m b ofs bf v3' t2' m'' v''
              · obtain ⟨t2', m'', v'', ha'⟩ := hex
                exact ⟨_, t2', .step_postincr f C id l ty k e m b ofs bf v1' v2' v3'
                  [ev₂] t2' m'' v'' _ hC hl hd' hinc' hcast' ha' hty rfl⟩
              · refine ⟨_, [], .step_postincr_stuck f C id l ty k e m b ofs bf v1' _
                  hC hl hd' ?_ hty⟩
                simp only [hinc', hcast']
                intro t2' m'' v'' ha'
                exact hex ⟨t2', m'', v'', hty ▸ ha'⟩
  | step_builtin f C ef tyargs rargs ty k e m vargs t vres m' hC hargs hcall =>
      subst ht
      have htail := tailNil (Events.external_call_trace_length_props _ hSingle _ _ _ _ _ _ _ hcall)
      subst htail
      obtain ⟨vres₂, m₂, hcall₂⟩ :=
        Events.external_call_receptive_props _ hS ef _ _ _ _ _ _ _ (Globalenvs.Senv.wf _) hcall hm
      exact ⟨_, [], .step_builtin f C ef tyargs rargs ty k e m vargs _ vres₂ m₂ hC hargs hcall₂⟩
  | _ => simp [Events.E0] at ht

private theorem sstepReceptive {S : ExtSpec} (hS : S.ReceptiveDeterminate)
    (hSingle : S.SingleEvents) {ge : genv}
    {s : state} {t : Events.trace} {s₁ : state} (h : sstep ge S s t s₁)
    {ev₁ : Events.event} {tail₁ : Events.trace} {ev₂ : Events.event} (ht : t = ev₁ :: tail₁)
    (hm : Events.match_traces (ge : Globalenvs.Senv.t) [ev₁] [ev₂]) :
    ∃ s₂ tail₂, sstep ge S s (ev₂ :: tail₂) s₂ := by
  cases h with
  | step_external_function ef targs tres cc vargs k m vres t m' hcall =>
      subst ht
      have htail := tailNil (Events.external_call_trace_length_props _ hSingle _ _ _ _ _ _ _ hcall)
      subst htail
      obtain ⟨vres₂, m₂, hcall₂⟩ :=
        Events.external_call_receptive_props _ hS ef _ _ _ _ _ _ _ (Globalenvs.Senv.wf _) hcall hm
      exact ⟨_, [], .step_external_function ef targs tres cc vargs k m vres₂ _ m₂ hcall₂⟩
  | _ => simp [Events.E0] at ht


-- Lean: the hypotheses `S.ReceptiveDeterminate` (Rocq's `external_call_receptive`) and
-- `S.SingleEvents` (Rocq's `ec_trace_length`) are the properties of the external-call
-- semantics that Rocq takes from the axioms `external_functions_properties`.
theorem semantics_strongly_receptive (S : ExtSpec) (hS : S.ReceptiveDeterminate)
    (hSingle : S.SingleEvents) :
    ∀ p, strongly_receptive (semantics S p) := by
  intro p
  refine ⟨?_, semanticsWellBehaved S hSingle p⟩
  intro s ev₁ tail₁ s₁ ev₂ h hm
  rcases h with h | h
  · obtain ⟨s₂, tail₂, h₂⟩ := estepReceptive hS hSingle h rfl hm
    exact ⟨s₂, tail₂, .inl h₂⟩
  · obtain ⟨s₂, tail₂, h₂⟩ := sstepReceptive hS hSingle h rfl hm
    exact ⟨s₂, tail₂, .inr h₂⟩

/-- The main simulation result. -/

theorem strategy_simulation (S : ExtSpec) :
    ∀ p, backward_simulation (Csem.semantics S p) (semantics S p) := by
  intro p
  apply backward_simulation_plus (Csem.semantics S p) (semantics S p)
    (fun _ => rfl) (fun (s1 s2 : state) => s1 = s2)
  /- initial states exist -/
  · intro s1 h; exact ⟨s1, h⟩
  /- initial states match -/
  · intro s1 s2 _ h2; exact ⟨s2, h2, rfl⟩
  /- final states match -/
  · intro s1 s2 r h hf; subst h; exact hf
  /- progress -/
  · intro s1 s2 h hsafe; subst h
    exact progress (globalenv p) S s1 (fun s' hs => hsafe s' hs)
  /- simulation -/
  · intro s2 t s2' hstep s1 h hsafe; subst h
    exact ⟨s2', step_simulation (globalenv p) S _ _ _ hstep, rfl⟩


/-! # A big-step semantics for CompCert C implementing the reduction strategy. -/

section BIGSTEP

variable (ge : genv)

-- Lean: the external-call semantics `S`, after Rocq's section variable `ge` (P9), as in
-- section `STRATEGY`.
variable (S : ExtSpec)

/-! The execution of a statement produces an ``outcome'', indicating
  how the execution terminated: either normally or prematurely
  through the execution of a `break`, `continue` or `return` statement. -/

inductive outcome : Type where
   | Out_break : outcome                 -- terminated by `break`
   | Out_continue : outcome              -- terminated by `continue`
   | Out_normal : outcome                -- terminated normally
   | Out_return : Option (val × type) → outcome -- terminated by `return`

export outcome (Out_break Out_continue Out_normal Out_return)

inductive out_normal_or_continue : outcome → Prop where
  | Out_normal_or_continue_N : out_normal_or_continue Out_normal
  | Out_normal_or_continue_C : out_normal_or_continue Out_continue

inductive out_break_or_return : outcome → outcome → Prop where
  | Out_break_or_return_B : out_break_or_return Out_break Out_normal
  | Out_break_or_return_R : ∀ ov,
      out_break_or_return (Out_return ov) (Out_return ov)

def outcome_switch (out : outcome) : outcome :=
  match out with
  | Out_break => Out_normal
  | o => o

def outcome_result_value (out : outcome) (t : type) (v : val) (m : Mem.mem) : Prop :=
  match out, t with
  | Out_normal, Tvoid => v = .Vundef
  | Out_return none, Tvoid => v = .Vundef
  | Out_return (some (v', ty')), ty => ty ≠ Tvoid ∧ sem_cast v' ty' ty m = some v
  | _, _ => False

/-! `eval_expression ge e m1 a t m2 v` describes the evaluation of the
  complex expression `a`.  `v` is the resulting value, `m2` the final
  memory state, and `t` the trace of input/output events performed
  during this evaluation. -/

mutual

inductive eval_expression : env → Mem.mem → expr → Events.trace → Mem.mem → val → Prop where
  | eval_expression_intro : ∀ e m a t m' a' v,
      eval_expr e m RV a t m' a' → eval_simple_rvalue ge e m' a' v →
      eval_expression e m a t m' v

inductive eval_expr : env → Mem.mem → kind → expr → Events.trace → Mem.mem → expr → Prop where
  | eval_val : ∀ e m v ty,
      eval_expr e m RV (Eval v ty) Events.E0 m (Eval v ty)
  | eval_var : ∀ e m (x : AST.ident) ty,
      eval_expr e m LV (Evar x ty) Events.E0 m (Evar x ty)
  | eval_field : ∀ e m a t m' a' (f : AST.ident) ty,
      eval_expr e m RV a t m' a' →
      eval_expr e m LV (Efield a f ty) t m' (Efield a' f ty)
  | eval_valof : ∀ e m a t m' a' ty,
      type_is_volatile (typeof a) = false →
      eval_expr e m LV a t m' a' →
      eval_expr e m RV (Evalof a ty) t m' (Evalof a' ty)
  | eval_valof_volatile : ∀ e m a t1 m' a' ty b ofs bf t2 v,
      type_is_volatile (typeof a) = true →
      eval_expr e m LV a t1 m' a' →
      eval_simple_lvalue ge e m' a' b ofs bf →
      deref_loc ge (typeof a) m' b ofs bf t2 v →
      ty = typeof a →
      eval_expr e m RV (Evalof a ty) (t1 ** t2) m' (Eval v ty)
  | eval_deref : ∀ e m a t m' a' ty,
      eval_expr e m RV a t m' a' →
      eval_expr e m LV (Ederef a ty) t m' (Ederef a' ty)
  | eval_addrof : ∀ e m a t m' a' ty,
      eval_expr e m LV a t m' a' →
      eval_expr e m RV (Eaddrof a ty) t m' (Eaddrof a' ty)
  | eval_unop : ∀ e m a t m' a' op ty,
      eval_expr e m RV a t m' a' →
      eval_expr e m RV (Eunop op a ty) t m' (Eunop op a' ty)
  | eval_binop : ∀ e m a1 t1 m' a1' a2 t2 m'' a2' op ty,
      eval_expr e m RV a1 t1 m' a1' → eval_expr e m' RV a2 t2 m'' a2' →
      eval_expr e m RV (Ebinop op a1 a2 ty) (t1 ** t2) m'' (Ebinop op a1' a2' ty)
  | eval_cast : ∀ e m a t m' a' ty,
      eval_expr e m RV a t m' a' →
      eval_expr e m RV (Ecast a ty) t m' (Ecast a' ty)
  | eval_seqand_true : ∀ e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v,
      eval_expr e m RV a1 t1 m' a1' → eval_simple_rvalue ge e m' a1' v1 →
      bool_val v1 (typeof a1) m' = some true →
      eval_expr e m' RV a2 t2 m'' a2' → eval_simple_rvalue ge e m'' a2' v2 →
      sem_cast v2 (typeof a2) type_bool m'' = some v →
      eval_expr e m RV (Eseqand a1 a2 ty) (t1 ** t2) m'' (Eval v ty)
  | eval_seqand_false : ∀ e m a1 a2 ty t1 m' a1' v1,
      eval_expr e m RV a1 t1 m' a1' → eval_simple_rvalue ge e m' a1' v1 →
      bool_val v1 (typeof a1) m' = some false →
      eval_expr e m RV (Eseqand a1 a2 ty) t1 m' (Eval (.Vint Int.zero) ty)
  | eval_seqor_false : ∀ e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v,
      eval_expr e m RV a1 t1 m' a1' → eval_simple_rvalue ge e m' a1' v1 →
      bool_val v1 (typeof a1) m' = some false →
      eval_expr e m' RV a2 t2 m'' a2' → eval_simple_rvalue ge e m'' a2' v2 →
      sem_cast v2 (typeof a2) type_bool m'' = some v →
      eval_expr e m RV (Eseqor a1 a2 ty) (t1 ** t2) m'' (Eval v ty)
  | eval_seqor_true : ∀ e m a1 a2 ty t1 m' a1' v1,
      eval_expr e m RV a1 t1 m' a1' → eval_simple_rvalue ge e m' a1' v1 →
      bool_val v1 (typeof a1) m' = some true →
      eval_expr e m RV (Eseqor a1 a2 ty) t1 m' (Eval (.Vint Int.one) ty)
  | eval_condition : ∀ e m a1 a2 a3 ty t1 m' a1' v1 t2 m'' a' v' (b : Bool) v,
      eval_expr e m RV a1 t1 m' a1' → eval_simple_rvalue ge e m' a1' v1 →
      bool_val v1 (typeof a1) m' = some b →
      eval_expr e m' RV (if b then a2 else a3) t2 m'' a' → eval_simple_rvalue ge e m'' a' v' →
      sem_cast v' (typeof (if b then a2 else a3)) ty m'' = some v →
      eval_expr e m RV (Econdition a1 a2 a3 ty) (t1 ** t2) m'' (Eval v ty)
  | eval_sizeof : ∀ e m ty' ty,
      eval_expr e m RV (Esizeof ty' ty) Events.E0 m (Esizeof ty' ty)
  | eval_alignof : ∀ e m ty' ty,
      eval_expr e m RV (Ealignof ty' ty) Events.E0 m (Ealignof ty' ty)
  | eval_assign : ∀ e m l r ty t1 m1 l' t2 m2 r' b ofs bf v v1 v' t3 m3,
      eval_expr e m LV l t1 m1 l' → eval_expr e m1 RV r t2 m2 r' →
      eval_simple_lvalue ge e m2 l' b ofs bf →
      eval_simple_rvalue ge e m2 r' v →
      sem_cast v (typeof r) (typeof l) m2 = some v1 →
      assign_loc ge (typeof l) m2 b ofs bf v1 t3 m3 v' →
      ty = typeof l →
      eval_expr e m RV (Eassign l r ty) (t1 ** t2 ** t3) m3 (Eval v' ty)
  | eval_assignop : ∀ e m op l r tyres ty t1 m1 l' t2 m2 r' b ofs bf
                          v1 v2 v3 v4 v' t3 t4 m3,
      eval_expr e m LV l t1 m1 l' → eval_expr e m1 RV r t2 m2 r' →
      eval_simple_lvalue ge e m2 l' b ofs bf →
      deref_loc ge (typeof l) m2 b ofs bf t3 v1 →
      eval_simple_rvalue ge e m2 r' v2 →
      sem_binary_operation ge op v1 (typeof l) v2 (typeof r) m2 = some v3 →
      sem_cast v3 tyres (typeof l) m2 = some v4 →
      assign_loc ge (typeof l) m2 b ofs bf v4 t4 m3 v' →
      ty = typeof l →
      eval_expr e m RV (Eassignop op l r tyres ty) (t1 ** t2 ** t3 ** t4) m3 (Eval v' ty)
  | eval_postincr : ∀ e m id l ty t1 m1 l' b ofs bf v1 v2 v3 v' m2 t2 t3,
      eval_expr e m LV l t1 m1 l' →
      eval_simple_lvalue ge e m1 l' b ofs bf →
      deref_loc ge ty m1 b ofs bf t2 v1 →
      sem_incrdecr ge id v1 ty m1 = some v2 →
      sem_cast v2 (incrdecr_type ty) ty m1 = some v3 →
      assign_loc ge ty m1 b ofs bf v3 t3 m2 v' →
      ty = typeof l →
      eval_expr e m RV (Epostincr id l ty) (t1 ** t2 ** t3) m2 (Eval v1 ty)
  | eval_comma : ∀ e m r1 r2 ty t1 m1 r1' v1 t2 m2 r2',
      eval_expr e m RV r1 t1 m1 r1' →
      eval_simple_rvalue ge e m1 r1' v1 →
      eval_expr e m1 RV r2 t2 m2 r2' →
      ty = typeof r2 →
      eval_expr e m RV (Ecomma r1 r2 ty) (t1 ** t2) m2 r2'
  | eval_call : ∀ e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs
                      targs tres cconv fd t3 m3 vres,
      eval_expr e m RV rf t1 m1 rf' → eval_exprlist e m1 rargs t2 m2 rargs' →
      eval_simple_rvalue ge e m2 rf' vf →
      eval_simple_list ge e m2 rargs' targs vargs →
      classify_fun (typeof rf) = fun_case_f targs tres cconv →
      Globalenvs.Genv.find_funct ge.genv_genv vf = some fd →
      type_of_fundef fd = Tfunction targs tres cconv →
      eval_funcall m2 fd vargs t3 m3 vres →
      eval_expr e m RV (Ecall rf rargs ty) (t1 ** t2 ** t3) m3 (Eval vres ty)

inductive eval_exprlist : env → Mem.mem → exprlist → Events.trace → Mem.mem → exprlist → Prop where
  | eval_nil : ∀ e m,
      eval_exprlist e m Enil Events.E0 m Enil
  | eval_cons : ∀ e m a1 al t1 m1 a1' t2 m2 al',
      eval_expr e m RV a1 t1 m1 a1' → eval_exprlist e m1 al t2 m2 al' →
      eval_exprlist e m (Econs a1 al) (t1 ** t2) m2 (Econs a1' al')

/-- `exec_stmt ge e m1 s t m2 out` describes the execution of
  the statement `s`.  `out` is the outcome for this execution.
  `m1` is the initial memory state, `m2` the final memory state.
  `t` is the trace of input/output events performed during this
  evaluation. -/

inductive exec_stmt : env → Mem.mem → statement → Events.trace → Mem.mem → outcome → Prop where
  | exec_Sskip :   ∀ e m,
      exec_stmt e m Sskip
               Events.E0 m Out_normal
  | exec_Sdo :     ∀ e m a t m' v,
      eval_expression e m a t m' v →
      exec_stmt e m (Sdo a)
                t m' Out_normal
  | exec_Sseq_1 :   ∀ e m s1 s2 t1 m1 t2 m2 out,
      exec_stmt e m s1 t1 m1 Out_normal →
      exec_stmt e m1 s2 t2 m2 out →
      exec_stmt e m (Ssequence s1 s2)
                (t1 ** t2) m2 out
  | exec_Sseq_2 :   ∀ e m s1 s2 t1 m1 out,
      exec_stmt e m s1 t1 m1 out →
      out ≠ Out_normal →
      exec_stmt e m (Ssequence s1 s2)
                t1 m1 out
  | exec_Sifthenelse : ∀ e m a s1 s2 t1 m1 v1 t2 m2 (b : Bool) out,
      eval_expression e m a t1 m1 v1 →
      bool_val v1 (typeof a) m1 = some b →
      exec_stmt e m1 (if b then s1 else s2) t2 m2 out →
      exec_stmt e m (Sifthenelse a s1 s2)
                (t1 ** t2) m2 out
  | exec_Sreturn_none :   ∀ e m,
      exec_stmt e m (Sreturn none)
               Events.E0 m (Out_return none)
  | exec_Sreturn_some : ∀ e m a t m' v,
      eval_expression e m a t m' v →
      exec_stmt e m (Sreturn (some a))
                t m' (Out_return (some (v, typeof a)))
  | exec_Sbreak :   ∀ e m,
      exec_stmt e m Sbreak
               Events.E0 m Out_break
  | exec_Scontinue :   ∀ e m,
      exec_stmt e m Scontinue
               Events.E0 m Out_continue
  | exec_Swhile_false : ∀ e m a s t m' v,
      eval_expression e m a t m' v →
      bool_val v (typeof a) m' = some false →
      exec_stmt e m (Swhile a s)
                t m' Out_normal
  | exec_Swhile_stop : ∀ e m a s t1 m1 v t2 m2 out' out,
      eval_expression e m a t1 m1 v →
      bool_val v (typeof a) m1 = some true →
      exec_stmt e m1 s t2 m2 out' →
      out_break_or_return out' out →
      exec_stmt e m (Swhile a s)
                (t1 ** t2) m2 out
  | exec_Swhile_loop : ∀ e m a s t1 m1 v t2 m2 out1 t3 m3 out,
      eval_expression e m a t1 m1 v →
      bool_val v (typeof a) m1 = some true →
      exec_stmt e m1 s t2 m2 out1 →
      out_normal_or_continue out1 →
      exec_stmt e m2 (Swhile a s) t3 m3 out →
      exec_stmt e m (Swhile a s)
                (t1 ** t2 ** t3) m3 out
  | exec_Sdowhile_false : ∀ e m s a t1 m1 out1 t2 m2 v,
      exec_stmt e m s t1 m1 out1 →
      out_normal_or_continue out1 →
      eval_expression e m1 a t2 m2 v →
      bool_val v (typeof a) m2 = some false →
      exec_stmt e m (Sdowhile a s)
                (t1 ** t2) m2 Out_normal
  | exec_Sdowhile_stop : ∀ e m s a t m1 out1 out,
      exec_stmt e m s t m1 out1 →
      out_break_or_return out1 out →
      exec_stmt e m (Sdowhile a s)
                t m1 out
  | exec_Sdowhile_loop : ∀ e m s a t1 m1 out1 t2 m2 v t3 m3 out,
      exec_stmt e m s t1 m1 out1 →
      out_normal_or_continue out1 →
      eval_expression e m1 a t2 m2 v →
      bool_val v (typeof a) m2 = some true →
      exec_stmt e m2 (Sdowhile a s) t3 m3 out →
      exec_stmt e m (Sdowhile a s)
                (t1 ** t2 ** t3) m3 out
  | exec_Sfor_start : ∀ e m s a1 a2 a3 out m1 m2 t1 t2,
      exec_stmt e m a1 t1 m1 Out_normal →
      exec_stmt e m1 (Sfor Sskip a2 a3 s) t2 m2 out →
      exec_stmt e m (Sfor a1 a2 a3 s)
                (t1 ** t2) m2 out
  | exec_Sfor_false : ∀ e m s a2 a3 t m' v,
      eval_expression e m a2 t m' v →
      bool_val v (typeof a2) m' = some false →
      exec_stmt e m (Sfor Sskip a2 a3 s)
                t m' Out_normal
  | exec_Sfor_stop : ∀ e m s a2 a3 t1 m1 v t2 m2 out1 out,
      eval_expression e m a2 t1 m1 v →
      bool_val v (typeof a2) m1 = some true →
      exec_stmt e m1 s t2 m2 out1 →
      out_break_or_return out1 out →
      exec_stmt e m (Sfor Sskip a2 a3 s)
                (t1 ** t2) m2 out
  | exec_Sfor_loop : ∀ e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 m4 out,
      eval_expression e m a2 t1 m1 v →
      bool_val v (typeof a2) m1 = some true →
      exec_stmt e m1 s t2 m2 out1 →
      out_normal_or_continue out1 →
      exec_stmt e m2 a3 t3 m3 Out_normal →
      exec_stmt e m3 (Sfor Sskip a2 a3 s) t4 m4 out →
      exec_stmt e m (Sfor Sskip a2 a3 s)
                (t1 ** t2 ** t3 ** t4) m4 out
  | exec_Sswitch :   ∀ e m a sl t1 m1 v n t2 m2 out,
      eval_expression e m a t1 m1 v →
      sem_switch_arg v (typeof a) = some n →
      exec_stmt e m1 (seq_of_labeled_statement (select_switch n sl)) t2 m2 out →
      exec_stmt e m (Sswitch a sl)
                (t1 ** t2) m2 (outcome_switch out)

/-- `eval_funcall m1 fd args t m2 res` describes the invocation of
  function `fd` with arguments `args`.  `res` is the value returned
  by the call. -/

inductive eval_funcall : Mem.mem → fundef → List val → Events.trace → Mem.mem → val → Prop where
  | eval_funcall_internal : ∀ m f vargs t e m1 m2 m3 out vres m4,
      list_norepet (var_names f.fn_params ++ var_names f.fn_vars) →
      alloc_variables ge empty_env m (f.fn_params ++ f.fn_vars) e m1 →
      bind_parameters ge e m1 f.fn_params vargs m2 →
      exec_stmt e m2 f.fn_body t m3 out →
      outcome_result_value out f.fn_return vres m3 →
      Mem.free_list m3 (blocks_of_env ge e) = some m4 →
      eval_funcall m (Internal f) vargs t m4 vres
  | eval_funcall_external : ∀ m ef targs tres cconv vargs t vres m',
      Events.external_call S ef ge vargs m t vres m' →
      eval_funcall m (External ef targs tres cconv) vargs t m' vres

end

-- Rocq: Scheme eval_expression_ind5 := Minimality for eval_expression Sort Prop
-- Rocq:   with eval_expr_ind5 := Minimality for eval_expr Sort Prop
-- Rocq:   with eval_exprlist_ind5 := Minimality for eval_exprlist Sort Prop
-- Rocq:   with exec_stmt_ind5 := Minimality for exec_stmt Sort Prop
-- Rocq:   with eval_funcall_ind5 := Minimality for eval_funcall Sort Prop.
-- Rocq: Combined Scheme bigstep_induction from
-- Rocq:         eval_expression_ind5,  eval_expr_ind5,  eval_exprlist_ind5,
-- Rocq:         exec_stmt_ind5, eval_funcall_ind5.
/-! Lean: the minimality schemes are theorems derived from the recursors (the hypotheses are
the section variables `h_<constructor>`); `bigstep_induction` is their conjunction. -/
section SCHEMES

variable (P : env → Mem.mem → expr → Events.trace → Mem.mem → val → Prop)
variable (P0 : env → Mem.mem → kind → expr → Events.trace → Mem.mem → expr → Prop)
variable (P1 : env → Mem.mem → exprlist → Events.trace → Mem.mem → exprlist → Prop)
variable (P2 : env → Mem.mem → statement → Events.trace → Mem.mem → outcome → Prop)
variable (P3 : Mem.mem → fundef → List val → Events.trace → Mem.mem → val → Prop)
variable (h_eval_expression_intro : ∀ e m a t m' a' v,
    eval_expr ge S e m RV a t m' a' → P0 e m RV a t m' a' → eval_simple_rvalue ge e m' a' v → P e m a t m' v)
variable (h_eval_val : ∀ e m v ty,
    P0 e m RV (Eval v ty) Events.E0 m (Eval v ty))
variable (h_eval_var : ∀ e m x ty,
    P0 e m LV (Evar x ty) Events.E0 m (Evar x ty))
variable (h_eval_field : ∀ e m a t m' a' f ty,
    eval_expr ge S e m RV a t m' a' → P0 e m RV a t m' a' → P0 e m LV (Efield a f ty) t m' (Efield a' f ty))
variable (h_eval_valof : ∀ e m a t m' a' ty,
    type_is_volatile (typeof a) = false → eval_expr ge S e m LV a t m' a' → P0 e m LV a t m' a' → P0 e m RV (Evalof a ty) t m' (Evalof a' ty))
variable (h_eval_valof_volatile : ∀ e m a t1 m' a' ty b ofs bf t2 v,
    type_is_volatile (typeof a) = true → eval_expr ge S e m LV a t1 m' a' → P0 e m LV a t1 m' a' → eval_simple_lvalue ge e m' a' b ofs bf → deref_loc ge (typeof a) m' b ofs bf t2 v → ty = typeof a → P0 e m RV (Evalof a ty) (t1 ** t2) m' (Eval v ty))
variable (h_eval_deref : ∀ e m a t m' a' ty,
    eval_expr ge S e m RV a t m' a' → P0 e m RV a t m' a' → P0 e m LV (Ederef a ty) t m' (Ederef a' ty))
variable (h_eval_addrof : ∀ e m a t m' a' ty,
    eval_expr ge S e m LV a t m' a' → P0 e m LV a t m' a' → P0 e m RV (Eaddrof a ty) t m' (Eaddrof a' ty))
variable (h_eval_unop : ∀ e m a t m' a' op ty,
    eval_expr ge S e m RV a t m' a' → P0 e m RV a t m' a' → P0 e m RV (Eunop op a ty) t m' (Eunop op a' ty))
variable (h_eval_binop : ∀ e m a1 t1 m' a1' a2 t2 m'' a2' op ty,
    eval_expr ge S e m RV a1 t1 m' a1' → P0 e m RV a1 t1 m' a1' → eval_expr ge S e m' RV a2 t2 m'' a2' → P0 e m' RV a2 t2 m'' a2' → P0 e m RV (Ebinop op a1 a2 ty) (t1 ** t2) m'' (Ebinop op a1' a2' ty))
variable (h_eval_cast : ∀ e m a t m' a' ty,
    eval_expr ge S e m RV a t m' a' → P0 e m RV a t m' a' → P0 e m RV (Ecast a ty) t m' (Ecast a' ty))
variable (h_eval_seqand_true : ∀ e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v,
    eval_expr ge S e m RV a1 t1 m' a1' → P0 e m RV a1 t1 m' a1' → eval_simple_rvalue ge e m' a1' v1 → bool_val v1 (typeof a1) m' = some true → eval_expr ge S e m' RV a2 t2 m'' a2' → P0 e m' RV a2 t2 m'' a2' → eval_simple_rvalue ge e m'' a2' v2 → sem_cast v2 (typeof a2) type_bool m'' = some v → P0 e m RV (Eseqand a1 a2 ty) (t1 ** t2) m'' (Eval v ty))
variable (h_eval_seqand_false : ∀ e m a1 a2 ty t1 m' a1' v1,
    eval_expr ge S e m RV a1 t1 m' a1' → P0 e m RV a1 t1 m' a1' → eval_simple_rvalue ge e m' a1' v1 → bool_val v1 (typeof a1) m' = some false → P0 e m RV (Eseqand a1 a2 ty) t1 m' (Eval (.Vint Int.zero) ty))
variable (h_eval_seqor_false : ∀ e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v,
    eval_expr ge S e m RV a1 t1 m' a1' → P0 e m RV a1 t1 m' a1' → eval_simple_rvalue ge e m' a1' v1 → bool_val v1 (typeof a1) m' = some false → eval_expr ge S e m' RV a2 t2 m'' a2' → P0 e m' RV a2 t2 m'' a2' → eval_simple_rvalue ge e m'' a2' v2 → sem_cast v2 (typeof a2) type_bool m'' = some v → P0 e m RV (Eseqor a1 a2 ty) (t1 ** t2) m'' (Eval v ty))
variable (h_eval_seqor_true : ∀ e m a1 a2 ty t1 m' a1' v1,
    eval_expr ge S e m RV a1 t1 m' a1' → P0 e m RV a1 t1 m' a1' → eval_simple_rvalue ge e m' a1' v1 → bool_val v1 (typeof a1) m' = some true → P0 e m RV (Eseqor a1 a2 ty) t1 m' (Eval (.Vint Int.one) ty))
variable (h_eval_condition : ∀ e m a1 a2 a3 ty t1 m' a1' v1 t2 m'' a' v' b v,
    eval_expr ge S e m RV a1 t1 m' a1' → P0 e m RV a1 t1 m' a1' → eval_simple_rvalue ge e m' a1' v1 → bool_val v1 (typeof a1) m' = some b → eval_expr ge S e m' RV (if b then a2 else a3) t2 m'' a' → P0 e m' RV (if b then a2 else a3) t2 m'' a' → eval_simple_rvalue ge e m'' a' v' → sem_cast v' (typeof (if b then a2 else a3)) ty m'' = some v → P0 e m RV (Econdition a1 a2 a3 ty) (t1 ** t2) m'' (Eval v ty))
variable (h_eval_sizeof : ∀ e m ty' ty,
    P0 e m RV (Esizeof ty' ty) Events.E0 m (Esizeof ty' ty))
variable (h_eval_alignof : ∀ e m ty' ty,
    P0 e m RV (Ealignof ty' ty) Events.E0 m (Ealignof ty' ty))
variable (h_eval_assign : ∀ e m l r ty t1 m1 l' t2 m2 r' b ofs bf v v1 v' t3 m3,
    eval_expr ge S e m LV l t1 m1 l' → P0 e m LV l t1 m1 l' → eval_expr ge S e m1 RV r t2 m2 r' → P0 e m1 RV r t2 m2 r' → eval_simple_lvalue ge e m2 l' b ofs bf → eval_simple_rvalue ge e m2 r' v → sem_cast v (typeof r) (typeof l) m2 = some v1 → assign_loc ge (typeof l) m2 b ofs bf v1 t3 m3 v' → ty = typeof l → P0 e m RV (Eassign l r ty) (t1 ** t2 ** t3) m3 (Eval v' ty))
variable (h_eval_assignop : ∀ e m op l r tyres ty t1 m1 l' t2 m2 r' b ofs bf v1 v2 v3 v4 v' t3 t4 m3,
    eval_expr ge S e m LV l t1 m1 l' → P0 e m LV l t1 m1 l' → eval_expr ge S e m1 RV r t2 m2 r' → P0 e m1 RV r t2 m2 r' → eval_simple_lvalue ge e m2 l' b ofs bf → deref_loc ge (typeof l) m2 b ofs bf t3 v1 → eval_simple_rvalue ge e m2 r' v2 → sem_binary_operation ge op v1 (typeof l) v2 (typeof r) m2 = some v3 → sem_cast v3 tyres (typeof l) m2 = some v4 → assign_loc ge (typeof l) m2 b ofs bf v4 t4 m3 v' → ty = typeof l → P0 e m RV (Eassignop op l r tyres ty) (t1 ** t2 ** t3 ** t4) m3 (Eval v' ty))
variable (h_eval_postincr : ∀ e m id l ty t1 m1 l' b ofs bf v1 v2 v3 v' m2 t2 t3,
    eval_expr ge S e m LV l t1 m1 l' → P0 e m LV l t1 m1 l' → eval_simple_lvalue ge e m1 l' b ofs bf → deref_loc ge ty m1 b ofs bf t2 v1 → sem_incrdecr ge id v1 ty m1 = some v2 → sem_cast v2 (incrdecr_type ty) ty m1 = some v3 → assign_loc ge ty m1 b ofs bf v3 t3 m2 v' → ty = typeof l → P0 e m RV (Epostincr id l ty) (t1 ** t2 ** t3) m2 (Eval v1 ty))
variable (h_eval_comma : ∀ e m r1 r2 ty t1 m1 r1' v1 t2 m2 r2',
    eval_expr ge S e m RV r1 t1 m1 r1' → P0 e m RV r1 t1 m1 r1' → eval_simple_rvalue ge e m1 r1' v1 → eval_expr ge S e m1 RV r2 t2 m2 r2' → P0 e m1 RV r2 t2 m2 r2' → ty = typeof r2 → P0 e m RV (Ecomma r1 r2 ty) (t1 ** t2) m2 r2')
variable (h_eval_call : ∀ e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 m3 vres,
    eval_expr ge S e m RV rf t1 m1 rf' → P0 e m RV rf t1 m1 rf' → eval_exprlist ge S e m1 rargs t2 m2 rargs' → P1 e m1 rargs t2 m2 rargs' → eval_simple_rvalue ge e m2 rf' vf → eval_simple_list ge e m2 rargs' targs vargs → classify_fun (typeof rf) = fun_case_f targs tres cconv → Globalenvs.Genv.find_funct ge.genv_genv vf = some fd → type_of_fundef fd = Tfunction targs tres cconv → eval_funcall ge S m2 fd vargs t3 m3 vres → P3 m2 fd vargs t3 m3 vres → P0 e m RV (Ecall rf rargs ty) (t1 ** t2 ** t3) m3 (Eval vres ty))
variable (h_eval_nil : ∀ e m,
    P1 e m Enil Events.E0 m Enil)
variable (h_eval_cons : ∀ e m a1 al t1 m1 a1' t2 m2 al',
    eval_expr ge S e m RV a1 t1 m1 a1' → P0 e m RV a1 t1 m1 a1' → eval_exprlist ge S e m1 al t2 m2 al' → P1 e m1 al t2 m2 al' → P1 e m (Econs a1 al) (t1 ** t2) m2 (Econs a1' al'))
variable (h_exec_Sskip : ∀ e m,
    P2 e m Sskip Events.E0 m Out_normal)
variable (h_exec_Sdo : ∀ e m a t m' v,
    eval_expression ge S e m a t m' v → P e m a t m' v → P2 e m (Sdo a) t m' Out_normal)
variable (h_exec_Sseq_1 : ∀ e m s1 s2 t1 m1 t2 m2 out,
    exec_stmt ge S e m s1 t1 m1 Out_normal → P2 e m s1 t1 m1 Out_normal → exec_stmt ge S e m1 s2 t2 m2 out → P2 e m1 s2 t2 m2 out → P2 e m (Ssequence s1 s2) (t1 ** t2) m2 out)
variable (h_exec_Sseq_2 : ∀ e m s1 s2 t1 m1 out,
    exec_stmt ge S e m s1 t1 m1 out → P2 e m s1 t1 m1 out → out ≠ Out_normal → P2 e m (Ssequence s1 s2) t1 m1 out)
variable (h_exec_Sifthenelse : ∀ e m a s1 s2 t1 m1 v1 t2 m2 b out,
    eval_expression ge S e m a t1 m1 v1 → P e m a t1 m1 v1 → bool_val v1 (typeof a) m1 = some b → exec_stmt ge S e m1 (if b then s1 else s2) t2 m2 out → P2 e m1 (if b then s1 else s2) t2 m2 out → P2 e m (Sifthenelse a s1 s2) (t1 ** t2) m2 out)
variable (h_exec_Sreturn_none : ∀ e m,
    P2 e m (Sreturn none) Events.E0 m (Out_return none))
variable (h_exec_Sreturn_some : ∀ e m a t m' v,
    eval_expression ge S e m a t m' v → P e m a t m' v → P2 e m (Sreturn (some a)) t m' (Out_return (some (v, typeof a))))
variable (h_exec_Sbreak : ∀ e m,
    P2 e m Sbreak Events.E0 m Out_break)
variable (h_exec_Scontinue : ∀ e m,
    P2 e m Scontinue Events.E0 m Out_continue)
variable (h_exec_Swhile_false : ∀ e m a s t m' v,
    eval_expression ge S e m a t m' v → P e m a t m' v → bool_val v (typeof a) m' = some false → P2 e m (Swhile a s) t m' Out_normal)
variable (h_exec_Swhile_stop : ∀ e m a s t1 m1 v t2 m2 out' out,
    eval_expression ge S e m a t1 m1 v → P e m a t1 m1 v → bool_val v (typeof a) m1 = some true → exec_stmt ge S e m1 s t2 m2 out' → P2 e m1 s t2 m2 out' → out_break_or_return out' out → P2 e m (Swhile a s) (t1 ** t2) m2 out)
variable (h_exec_Swhile_loop : ∀ e m a s t1 m1 v t2 m2 out1 t3 m3 out,
    eval_expression ge S e m a t1 m1 v → P e m a t1 m1 v → bool_val v (typeof a) m1 = some true → exec_stmt ge S e m1 s t2 m2 out1 → P2 e m1 s t2 m2 out1 → out_normal_or_continue out1 → exec_stmt ge S e m2 (Swhile a s) t3 m3 out → P2 e m2 (Swhile a s) t3 m3 out → P2 e m (Swhile a s) (t1 ** t2 ** t3) m3 out)
variable (h_exec_Sdowhile_false : ∀ e m s a t1 m1 out1 t2 m2 v,
    exec_stmt ge S e m s t1 m1 out1 → P2 e m s t1 m1 out1 → out_normal_or_continue out1 → eval_expression ge S e m1 a t2 m2 v → P e m1 a t2 m2 v → bool_val v (typeof a) m2 = some false → P2 e m (Sdowhile a s) (t1 ** t2) m2 Out_normal)
variable (h_exec_Sdowhile_stop : ∀ e m s a t m1 out1 out,
    exec_stmt ge S e m s t m1 out1 → P2 e m s t m1 out1 → out_break_or_return out1 out → P2 e m (Sdowhile a s) t m1 out)
variable (h_exec_Sdowhile_loop : ∀ e m s a t1 m1 out1 t2 m2 v t3 m3 out,
    exec_stmt ge S e m s t1 m1 out1 → P2 e m s t1 m1 out1 → out_normal_or_continue out1 → eval_expression ge S e m1 a t2 m2 v → P e m1 a t2 m2 v → bool_val v (typeof a) m2 = some true → exec_stmt ge S e m2 (Sdowhile a s) t3 m3 out → P2 e m2 (Sdowhile a s) t3 m3 out → P2 e m (Sdowhile a s) (t1 ** t2 ** t3) m3 out)
variable (h_exec_Sfor_start : ∀ e m s a1 a2 a3 out m1 m2 t1 t2,
    exec_stmt ge S e m a1 t1 m1 Out_normal → P2 e m a1 t1 m1 Out_normal → exec_stmt ge S e m1 (Sfor Sskip a2 a3 s) t2 m2 out → P2 e m1 (Sfor Sskip a2 a3 s) t2 m2 out → P2 e m (Sfor a1 a2 a3 s) (t1 ** t2) m2 out)
variable (h_exec_Sfor_false : ∀ e m s a2 a3 t m' v,
    eval_expression ge S e m a2 t m' v → P e m a2 t m' v → bool_val v (typeof a2) m' = some false → P2 e m (Sfor Sskip a2 a3 s) t m' Out_normal)
variable (h_exec_Sfor_stop : ∀ e m s a2 a3 t1 m1 v t2 m2 out1 out,
    eval_expression ge S e m a2 t1 m1 v → P e m a2 t1 m1 v → bool_val v (typeof a2) m1 = some true → exec_stmt ge S e m1 s t2 m2 out1 → P2 e m1 s t2 m2 out1 → out_break_or_return out1 out → P2 e m (Sfor Sskip a2 a3 s) (t1 ** t2) m2 out)
variable (h_exec_Sfor_loop : ∀ e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 m4 out,
    eval_expression ge S e m a2 t1 m1 v → P e m a2 t1 m1 v → bool_val v (typeof a2) m1 = some true → exec_stmt ge S e m1 s t2 m2 out1 → P2 e m1 s t2 m2 out1 → out_normal_or_continue out1 → exec_stmt ge S e m2 a3 t3 m3 Out_normal → P2 e m2 a3 t3 m3 Out_normal → exec_stmt ge S e m3 (Sfor Sskip a2 a3 s) t4 m4 out → P2 e m3 (Sfor Sskip a2 a3 s) t4 m4 out → P2 e m (Sfor Sskip a2 a3 s) (t1 ** t2 ** t3 ** t4) m4 out)
variable (h_exec_Sswitch : ∀ e m a sl t1 m1 v n t2 m2 out,
    eval_expression ge S e m a t1 m1 v → P e m a t1 m1 v → sem_switch_arg v (typeof a) = some n → exec_stmt ge S e m1 (seq_of_labeled_statement (select_switch n sl)) t2 m2 out → P2 e m1 (seq_of_labeled_statement (select_switch n sl)) t2 m2 out → P2 e m (Sswitch a sl) (t1 ** t2) m2 (outcome_switch out))
variable (h_eval_funcall_internal : ∀ m f vargs t e m1 m2 m3 out vres m4,
    list_norepet (var_names f.fn_params ++ var_names f.fn_vars) → alloc_variables ge empty_env m (f.fn_params ++ f.fn_vars) e m1 → bind_parameters ge e m1 f.fn_params vargs m2 → exec_stmt ge S e m2 f.fn_body t m3 out → P2 e m2 f.fn_body t m3 out → outcome_result_value out f.fn_return vres m3 → Mem.free_list m3 (blocks_of_env ge e) = some m4 → P3 m (Internal f) vargs t m4 vres)
variable (h_eval_funcall_external : ∀ m ef targs tres cconv vargs t vres m',
    Events.external_call S ef ge vargs m t vres m' → P3 m (External ef targs tres cconv) vargs t m' vres)

include h_eval_expression_intro h_eval_val h_eval_var h_eval_field h_eval_valof
  h_eval_valof_volatile h_eval_deref h_eval_addrof h_eval_unop h_eval_binop h_eval_cast
  h_eval_seqand_true h_eval_seqand_false h_eval_seqor_false h_eval_seqor_true h_eval_condition
  h_eval_sizeof h_eval_alignof h_eval_assign h_eval_assignop h_eval_postincr h_eval_comma
  h_eval_call h_eval_nil h_eval_cons h_exec_Sskip h_exec_Sdo h_exec_Sseq_1 h_exec_Sseq_2
  h_exec_Sifthenelse h_exec_Sreturn_none h_exec_Sreturn_some h_exec_Sbreak h_exec_Scontinue
  h_exec_Swhile_false h_exec_Swhile_stop h_exec_Swhile_loop h_exec_Sdowhile_false
  h_exec_Sdowhile_stop h_exec_Sdowhile_loop h_exec_Sfor_start h_exec_Sfor_false h_exec_Sfor_stop
  h_exec_Sfor_loop h_exec_Sswitch h_eval_funcall_internal h_eval_funcall_external in
theorem eval_expression_ind5 :
    ∀ e m a t m' v, eval_expression ge S e m a t m' v → P e m a t m' v :=
  fun e m a t m' v h => @eval_expression.rec ge S
    (fun e m a t m' v _ => P e m a t m' v)
    (fun e m K a t m' a' _ => P0 e m K a t m' a')
    (fun e m al t m' al' _ => P1 e m al t m' al')
    (fun e m s t m' out _ => P2 e m s t m' out)
    (fun m fd args t m' res _ => P3 m fd args t m' res)
    (fun e m a t m' a' v p0 p1 ih0 => h_eval_expression_intro e m a t m' a' v p0 ih0 p1)
    (fun e m v ty => h_eval_val e m v ty)
    (fun e m x ty => h_eval_var e m x ty)
    (fun e m a t m' a' f ty p0 ih0 => h_eval_field e m a t m' a' f ty p0 ih0)
    (fun e m a t m' a' ty p0 p1 ih1 => h_eval_valof e m a t m' a' ty p0 p1 ih1)
    (fun e m a t1 m' a' ty b ofs bf t2 v p0 p1 p2 p3 p4 ih1 => h_eval_valof_volatile e m a t1 m' a' ty b ofs bf t2 v p0 p1 ih1 p2 p3 p4)
    (fun e m a t m' a' ty p0 ih0 => h_eval_deref e m a t m' a' ty p0 ih0)
    (fun e m a t m' a' ty p0 ih0 => h_eval_addrof e m a t m' a' ty p0 ih0)
    (fun e m a t m' a' op ty p0 ih0 => h_eval_unop e m a t m' a' op ty p0 ih0)
    (fun e m a1 t1 m' a1' a2 t2 m'' a2' op ty p0 p1 ih0 ih1 => h_eval_binop e m a1 t1 m' a1' a2 t2 m'' a2' op ty p0 ih0 p1 ih1)
    (fun e m a t m' a' ty p0 ih0 => h_eval_cast e m a t m' a' ty p0 ih0)
    (fun e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_seqand_true e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m a1 a2 ty t1 m' a1' v1 p0 p1 p2 ih0 => h_eval_seqand_false e m a1 a2 ty t1 m' a1' v1 p0 ih0 p1 p2)
    (fun e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_seqor_false e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m a1 a2 ty t1 m' a1' v1 p0 p1 p2 ih0 => h_eval_seqor_true e m a1 a2 ty t1 m' a1' v1 p0 ih0 p1 p2)
    (fun e m a1 a2 a3 ty t1 m' a1' v1 t2 m'' a' v' b v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_condition e m a1 a2 a3 ty t1 m' a1' v1 t2 m'' a' v' b v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m ty' ty => h_eval_sizeof e m ty' ty)
    (fun e m ty' ty => h_eval_alignof e m ty' ty)
    (fun e m l r ty t1 m1 l' t2 m2 r' b ofs bf v v1 v' t3 m3 p0 p1 p2 p3 p4 p5 p6 ih0 ih1 => h_eval_assign e m l r ty t1 m1 l' t2 m2 r' b ofs bf v v1 v' t3 m3 p0 ih0 p1 ih1 p2 p3 p4 p5 p6)
    (fun e m op l r tyres ty t1 m1 l' t2 m2 r' b ofs bf v1 v2 v3 v4 v' t3 t4 m3 p0 p1 p2 p3 p4 p5 p6 p7 p8 ih0 ih1 => h_eval_assignop e m op l r tyres ty t1 m1 l' t2 m2 r' b ofs bf v1 v2 v3 v4 v' t3 t4 m3 p0 ih0 p1 ih1 p2 p3 p4 p5 p6 p7 p8)
    (fun e m id l ty t1 m1 l' b ofs bf v1 v2 v3 v' m2 t2 t3 p0 p1 p2 p3 p4 p5 p6 ih0 => h_eval_postincr e m id l ty t1 m1 l' b ofs bf v1 v2 v3 v' m2 t2 t3 p0 ih0 p1 p2 p3 p4 p5 p6)
    (fun e m r1 r2 ty t1 m1 r1' v1 t2 m2 r2' p0 p1 p2 p3 ih0 ih2 => h_eval_comma e m r1 r2 ty t1 m1 r1' v1 t2 m2 r2' p0 ih0 p1 p2 ih2 p3)
    (fun e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 m3 vres p0 p1 p2 p3 p4 p5 p6 p7 ih0 ih1 ih7 => h_eval_call e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 m3 vres p0 ih0 p1 ih1 p2 p3 p4 p5 p6 p7 ih7)
    (fun e m => h_eval_nil e m)
    (fun e m a1 al t1 m1 a1' t2 m2 al' p0 p1 ih0 ih1 => h_eval_cons e m a1 al t1 m1 a1' t2 m2 al' p0 ih0 p1 ih1)
    (fun e m => h_exec_Sskip e m)
    (fun e m a t m' v p0 ih0 => h_exec_Sdo e m a t m' v p0 ih0)
    (fun e m s1 s2 t1 m1 t2 m2 out p0 p1 ih0 ih1 => h_exec_Sseq_1 e m s1 s2 t1 m1 t2 m2 out p0 ih0 p1 ih1)
    (fun e m s1 s2 t1 m1 out p0 p1 ih0 => h_exec_Sseq_2 e m s1 s2 t1 m1 out p0 ih0 p1)
    (fun e m a s1 s2 t1 m1 v1 t2 m2 b out p0 p1 p2 ih0 ih2 => h_exec_Sifthenelse e m a s1 s2 t1 m1 v1 t2 m2 b out p0 ih0 p1 p2 ih2)
    (fun e m => h_exec_Sreturn_none e m)
    (fun e m a t m' v p0 ih0 => h_exec_Sreturn_some e m a t m' v p0 ih0)
    (fun e m => h_exec_Sbreak e m)
    (fun e m => h_exec_Scontinue e m)
    (fun e m a s t m' v p0 p1 ih0 => h_exec_Swhile_false e m a s t m' v p0 ih0 p1)
    (fun e m a s t1 m1 v t2 m2 out' out p0 p1 p2 p3 ih0 ih2 => h_exec_Swhile_stop e m a s t1 m1 v t2 m2 out' out p0 ih0 p1 p2 ih2 p3)
    (fun e m a s t1 m1 v t2 m2 out1 t3 m3 out p0 p1 p2 p3 p4 ih0 ih2 ih4 => h_exec_Swhile_loop e m a s t1 m1 v t2 m2 out1 t3 m3 out p0 ih0 p1 p2 ih2 p3 p4 ih4)
    (fun e m s a t1 m1 out1 t2 m2 v p0 p1 p2 p3 ih0 ih2 => h_exec_Sdowhile_false e m s a t1 m1 out1 t2 m2 v p0 ih0 p1 p2 ih2 p3)
    (fun e m s a t m1 out1 out p0 p1 ih0 => h_exec_Sdowhile_stop e m s a t m1 out1 out p0 ih0 p1)
    (fun e m s a t1 m1 out1 t2 m2 v t3 m3 out p0 p1 p2 p3 p4 ih0 ih2 ih4 => h_exec_Sdowhile_loop e m s a t1 m1 out1 t2 m2 v t3 m3 out p0 ih0 p1 p2 ih2 p3 p4 ih4)
    (fun e m s a1 a2 a3 out m1 m2 t1 t2 p0 p1 ih0 ih1 => h_exec_Sfor_start e m s a1 a2 a3 out m1 m2 t1 t2 p0 ih0 p1 ih1)
    (fun e m s a2 a3 t m' v p0 p1 ih0 => h_exec_Sfor_false e m s a2 a3 t m' v p0 ih0 p1)
    (fun e m s a2 a3 t1 m1 v t2 m2 out1 out p0 p1 p2 p3 ih0 ih2 => h_exec_Sfor_stop e m s a2 a3 t1 m1 v t2 m2 out1 out p0 ih0 p1 p2 ih2 p3)
    (fun e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 m4 out p0 p1 p2 p3 p4 p5 ih0 ih2 ih4 ih5 => h_exec_Sfor_loop e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 m4 out p0 ih0 p1 p2 ih2 p3 p4 ih4 p5 ih5)
    (fun e m a sl t1 m1 v n t2 m2 out p0 p1 p2 ih0 ih2 => h_exec_Sswitch e m a sl t1 m1 v n t2 m2 out p0 ih0 p1 p2 ih2)
    (fun m f vargs t e m1 m2 m3 out vres m4 p0 p1 p2 p3 p4 p5 ih3 => h_eval_funcall_internal m f vargs t e m1 m2 m3 out vres m4 p0 p1 p2 p3 ih3 p4 p5)
    (fun m ef targs tres cconv vargs t vres m' p0 => h_eval_funcall_external m ef targs tres cconv vargs t vres m' p0)
    e m a t m' v h

include h_eval_expression_intro h_eval_val h_eval_var h_eval_field h_eval_valof
  h_eval_valof_volatile h_eval_deref h_eval_addrof h_eval_unop h_eval_binop h_eval_cast
  h_eval_seqand_true h_eval_seqand_false h_eval_seqor_false h_eval_seqor_true h_eval_condition
  h_eval_sizeof h_eval_alignof h_eval_assign h_eval_assignop h_eval_postincr h_eval_comma
  h_eval_call h_eval_nil h_eval_cons h_exec_Sskip h_exec_Sdo h_exec_Sseq_1 h_exec_Sseq_2
  h_exec_Sifthenelse h_exec_Sreturn_none h_exec_Sreturn_some h_exec_Sbreak h_exec_Scontinue
  h_exec_Swhile_false h_exec_Swhile_stop h_exec_Swhile_loop h_exec_Sdowhile_false
  h_exec_Sdowhile_stop h_exec_Sdowhile_loop h_exec_Sfor_start h_exec_Sfor_false h_exec_Sfor_stop
  h_exec_Sfor_loop h_exec_Sswitch h_eval_funcall_internal h_eval_funcall_external in
theorem eval_expr_ind5 :
    ∀ e m K a t m' a', eval_expr ge S e m K a t m' a' → P0 e m K a t m' a' :=
  fun e m K a t m' a' h => @eval_expr.rec ge S
    (fun e m a t m' v _ => P e m a t m' v)
    (fun e m K a t m' a' _ => P0 e m K a t m' a')
    (fun e m al t m' al' _ => P1 e m al t m' al')
    (fun e m s t m' out _ => P2 e m s t m' out)
    (fun m fd args t m' res _ => P3 m fd args t m' res)
    (fun e m a t m' a' v p0 p1 ih0 => h_eval_expression_intro e m a t m' a' v p0 ih0 p1)
    (fun e m v ty => h_eval_val e m v ty)
    (fun e m x ty => h_eval_var e m x ty)
    (fun e m a t m' a' f ty p0 ih0 => h_eval_field e m a t m' a' f ty p0 ih0)
    (fun e m a t m' a' ty p0 p1 ih1 => h_eval_valof e m a t m' a' ty p0 p1 ih1)
    (fun e m a t1 m' a' ty b ofs bf t2 v p0 p1 p2 p3 p4 ih1 => h_eval_valof_volatile e m a t1 m' a' ty b ofs bf t2 v p0 p1 ih1 p2 p3 p4)
    (fun e m a t m' a' ty p0 ih0 => h_eval_deref e m a t m' a' ty p0 ih0)
    (fun e m a t m' a' ty p0 ih0 => h_eval_addrof e m a t m' a' ty p0 ih0)
    (fun e m a t m' a' op ty p0 ih0 => h_eval_unop e m a t m' a' op ty p0 ih0)
    (fun e m a1 t1 m' a1' a2 t2 m'' a2' op ty p0 p1 ih0 ih1 => h_eval_binop e m a1 t1 m' a1' a2 t2 m'' a2' op ty p0 ih0 p1 ih1)
    (fun e m a t m' a' ty p0 ih0 => h_eval_cast e m a t m' a' ty p0 ih0)
    (fun e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_seqand_true e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m a1 a2 ty t1 m' a1' v1 p0 p1 p2 ih0 => h_eval_seqand_false e m a1 a2 ty t1 m' a1' v1 p0 ih0 p1 p2)
    (fun e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_seqor_false e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m a1 a2 ty t1 m' a1' v1 p0 p1 p2 ih0 => h_eval_seqor_true e m a1 a2 ty t1 m' a1' v1 p0 ih0 p1 p2)
    (fun e m a1 a2 a3 ty t1 m' a1' v1 t2 m'' a' v' b v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_condition e m a1 a2 a3 ty t1 m' a1' v1 t2 m'' a' v' b v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m ty' ty => h_eval_sizeof e m ty' ty)
    (fun e m ty' ty => h_eval_alignof e m ty' ty)
    (fun e m l r ty t1 m1 l' t2 m2 r' b ofs bf v v1 v' t3 m3 p0 p1 p2 p3 p4 p5 p6 ih0 ih1 => h_eval_assign e m l r ty t1 m1 l' t2 m2 r' b ofs bf v v1 v' t3 m3 p0 ih0 p1 ih1 p2 p3 p4 p5 p6)
    (fun e m op l r tyres ty t1 m1 l' t2 m2 r' b ofs bf v1 v2 v3 v4 v' t3 t4 m3 p0 p1 p2 p3 p4 p5 p6 p7 p8 ih0 ih1 => h_eval_assignop e m op l r tyres ty t1 m1 l' t2 m2 r' b ofs bf v1 v2 v3 v4 v' t3 t4 m3 p0 ih0 p1 ih1 p2 p3 p4 p5 p6 p7 p8)
    (fun e m id l ty t1 m1 l' b ofs bf v1 v2 v3 v' m2 t2 t3 p0 p1 p2 p3 p4 p5 p6 ih0 => h_eval_postincr e m id l ty t1 m1 l' b ofs bf v1 v2 v3 v' m2 t2 t3 p0 ih0 p1 p2 p3 p4 p5 p6)
    (fun e m r1 r2 ty t1 m1 r1' v1 t2 m2 r2' p0 p1 p2 p3 ih0 ih2 => h_eval_comma e m r1 r2 ty t1 m1 r1' v1 t2 m2 r2' p0 ih0 p1 p2 ih2 p3)
    (fun e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 m3 vres p0 p1 p2 p3 p4 p5 p6 p7 ih0 ih1 ih7 => h_eval_call e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 m3 vres p0 ih0 p1 ih1 p2 p3 p4 p5 p6 p7 ih7)
    (fun e m => h_eval_nil e m)
    (fun e m a1 al t1 m1 a1' t2 m2 al' p0 p1 ih0 ih1 => h_eval_cons e m a1 al t1 m1 a1' t2 m2 al' p0 ih0 p1 ih1)
    (fun e m => h_exec_Sskip e m)
    (fun e m a t m' v p0 ih0 => h_exec_Sdo e m a t m' v p0 ih0)
    (fun e m s1 s2 t1 m1 t2 m2 out p0 p1 ih0 ih1 => h_exec_Sseq_1 e m s1 s2 t1 m1 t2 m2 out p0 ih0 p1 ih1)
    (fun e m s1 s2 t1 m1 out p0 p1 ih0 => h_exec_Sseq_2 e m s1 s2 t1 m1 out p0 ih0 p1)
    (fun e m a s1 s2 t1 m1 v1 t2 m2 b out p0 p1 p2 ih0 ih2 => h_exec_Sifthenelse e m a s1 s2 t1 m1 v1 t2 m2 b out p0 ih0 p1 p2 ih2)
    (fun e m => h_exec_Sreturn_none e m)
    (fun e m a t m' v p0 ih0 => h_exec_Sreturn_some e m a t m' v p0 ih0)
    (fun e m => h_exec_Sbreak e m)
    (fun e m => h_exec_Scontinue e m)
    (fun e m a s t m' v p0 p1 ih0 => h_exec_Swhile_false e m a s t m' v p0 ih0 p1)
    (fun e m a s t1 m1 v t2 m2 out' out p0 p1 p2 p3 ih0 ih2 => h_exec_Swhile_stop e m a s t1 m1 v t2 m2 out' out p0 ih0 p1 p2 ih2 p3)
    (fun e m a s t1 m1 v t2 m2 out1 t3 m3 out p0 p1 p2 p3 p4 ih0 ih2 ih4 => h_exec_Swhile_loop e m a s t1 m1 v t2 m2 out1 t3 m3 out p0 ih0 p1 p2 ih2 p3 p4 ih4)
    (fun e m s a t1 m1 out1 t2 m2 v p0 p1 p2 p3 ih0 ih2 => h_exec_Sdowhile_false e m s a t1 m1 out1 t2 m2 v p0 ih0 p1 p2 ih2 p3)
    (fun e m s a t m1 out1 out p0 p1 ih0 => h_exec_Sdowhile_stop e m s a t m1 out1 out p0 ih0 p1)
    (fun e m s a t1 m1 out1 t2 m2 v t3 m3 out p0 p1 p2 p3 p4 ih0 ih2 ih4 => h_exec_Sdowhile_loop e m s a t1 m1 out1 t2 m2 v t3 m3 out p0 ih0 p1 p2 ih2 p3 p4 ih4)
    (fun e m s a1 a2 a3 out m1 m2 t1 t2 p0 p1 ih0 ih1 => h_exec_Sfor_start e m s a1 a2 a3 out m1 m2 t1 t2 p0 ih0 p1 ih1)
    (fun e m s a2 a3 t m' v p0 p1 ih0 => h_exec_Sfor_false e m s a2 a3 t m' v p0 ih0 p1)
    (fun e m s a2 a3 t1 m1 v t2 m2 out1 out p0 p1 p2 p3 ih0 ih2 => h_exec_Sfor_stop e m s a2 a3 t1 m1 v t2 m2 out1 out p0 ih0 p1 p2 ih2 p3)
    (fun e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 m4 out p0 p1 p2 p3 p4 p5 ih0 ih2 ih4 ih5 => h_exec_Sfor_loop e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 m4 out p0 ih0 p1 p2 ih2 p3 p4 ih4 p5 ih5)
    (fun e m a sl t1 m1 v n t2 m2 out p0 p1 p2 ih0 ih2 => h_exec_Sswitch e m a sl t1 m1 v n t2 m2 out p0 ih0 p1 p2 ih2)
    (fun m f vargs t e m1 m2 m3 out vres m4 p0 p1 p2 p3 p4 p5 ih3 => h_eval_funcall_internal m f vargs t e m1 m2 m3 out vres m4 p0 p1 p2 p3 ih3 p4 p5)
    (fun m ef targs tres cconv vargs t vres m' p0 => h_eval_funcall_external m ef targs tres cconv vargs t vres m' p0)
    e m K a t m' a' h

include h_eval_expression_intro h_eval_val h_eval_var h_eval_field h_eval_valof
  h_eval_valof_volatile h_eval_deref h_eval_addrof h_eval_unop h_eval_binop h_eval_cast
  h_eval_seqand_true h_eval_seqand_false h_eval_seqor_false h_eval_seqor_true h_eval_condition
  h_eval_sizeof h_eval_alignof h_eval_assign h_eval_assignop h_eval_postincr h_eval_comma
  h_eval_call h_eval_nil h_eval_cons h_exec_Sskip h_exec_Sdo h_exec_Sseq_1 h_exec_Sseq_2
  h_exec_Sifthenelse h_exec_Sreturn_none h_exec_Sreturn_some h_exec_Sbreak h_exec_Scontinue
  h_exec_Swhile_false h_exec_Swhile_stop h_exec_Swhile_loop h_exec_Sdowhile_false
  h_exec_Sdowhile_stop h_exec_Sdowhile_loop h_exec_Sfor_start h_exec_Sfor_false h_exec_Sfor_stop
  h_exec_Sfor_loop h_exec_Sswitch h_eval_funcall_internal h_eval_funcall_external in
theorem eval_exprlist_ind5 :
    ∀ e m al t m' al', eval_exprlist ge S e m al t m' al' → P1 e m al t m' al' :=
  fun e m al t m' al' h => @eval_exprlist.rec ge S
    (fun e m a t m' v _ => P e m a t m' v)
    (fun e m K a t m' a' _ => P0 e m K a t m' a')
    (fun e m al t m' al' _ => P1 e m al t m' al')
    (fun e m s t m' out _ => P2 e m s t m' out)
    (fun m fd args t m' res _ => P3 m fd args t m' res)
    (fun e m a t m' a' v p0 p1 ih0 => h_eval_expression_intro e m a t m' a' v p0 ih0 p1)
    (fun e m v ty => h_eval_val e m v ty)
    (fun e m x ty => h_eval_var e m x ty)
    (fun e m a t m' a' f ty p0 ih0 => h_eval_field e m a t m' a' f ty p0 ih0)
    (fun e m a t m' a' ty p0 p1 ih1 => h_eval_valof e m a t m' a' ty p0 p1 ih1)
    (fun e m a t1 m' a' ty b ofs bf t2 v p0 p1 p2 p3 p4 ih1 => h_eval_valof_volatile e m a t1 m' a' ty b ofs bf t2 v p0 p1 ih1 p2 p3 p4)
    (fun e m a t m' a' ty p0 ih0 => h_eval_deref e m a t m' a' ty p0 ih0)
    (fun e m a t m' a' ty p0 ih0 => h_eval_addrof e m a t m' a' ty p0 ih0)
    (fun e m a t m' a' op ty p0 ih0 => h_eval_unop e m a t m' a' op ty p0 ih0)
    (fun e m a1 t1 m' a1' a2 t2 m'' a2' op ty p0 p1 ih0 ih1 => h_eval_binop e m a1 t1 m' a1' a2 t2 m'' a2' op ty p0 ih0 p1 ih1)
    (fun e m a t m' a' ty p0 ih0 => h_eval_cast e m a t m' a' ty p0 ih0)
    (fun e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_seqand_true e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m a1 a2 ty t1 m' a1' v1 p0 p1 p2 ih0 => h_eval_seqand_false e m a1 a2 ty t1 m' a1' v1 p0 ih0 p1 p2)
    (fun e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_seqor_false e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m a1 a2 ty t1 m' a1' v1 p0 p1 p2 ih0 => h_eval_seqor_true e m a1 a2 ty t1 m' a1' v1 p0 ih0 p1 p2)
    (fun e m a1 a2 a3 ty t1 m' a1' v1 t2 m'' a' v' b v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_condition e m a1 a2 a3 ty t1 m' a1' v1 t2 m'' a' v' b v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m ty' ty => h_eval_sizeof e m ty' ty)
    (fun e m ty' ty => h_eval_alignof e m ty' ty)
    (fun e m l r ty t1 m1 l' t2 m2 r' b ofs bf v v1 v' t3 m3 p0 p1 p2 p3 p4 p5 p6 ih0 ih1 => h_eval_assign e m l r ty t1 m1 l' t2 m2 r' b ofs bf v v1 v' t3 m3 p0 ih0 p1 ih1 p2 p3 p4 p5 p6)
    (fun e m op l r tyres ty t1 m1 l' t2 m2 r' b ofs bf v1 v2 v3 v4 v' t3 t4 m3 p0 p1 p2 p3 p4 p5 p6 p7 p8 ih0 ih1 => h_eval_assignop e m op l r tyres ty t1 m1 l' t2 m2 r' b ofs bf v1 v2 v3 v4 v' t3 t4 m3 p0 ih0 p1 ih1 p2 p3 p4 p5 p6 p7 p8)
    (fun e m id l ty t1 m1 l' b ofs bf v1 v2 v3 v' m2 t2 t3 p0 p1 p2 p3 p4 p5 p6 ih0 => h_eval_postincr e m id l ty t1 m1 l' b ofs bf v1 v2 v3 v' m2 t2 t3 p0 ih0 p1 p2 p3 p4 p5 p6)
    (fun e m r1 r2 ty t1 m1 r1' v1 t2 m2 r2' p0 p1 p2 p3 ih0 ih2 => h_eval_comma e m r1 r2 ty t1 m1 r1' v1 t2 m2 r2' p0 ih0 p1 p2 ih2 p3)
    (fun e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 m3 vres p0 p1 p2 p3 p4 p5 p6 p7 ih0 ih1 ih7 => h_eval_call e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 m3 vres p0 ih0 p1 ih1 p2 p3 p4 p5 p6 p7 ih7)
    (fun e m => h_eval_nil e m)
    (fun e m a1 al t1 m1 a1' t2 m2 al' p0 p1 ih0 ih1 => h_eval_cons e m a1 al t1 m1 a1' t2 m2 al' p0 ih0 p1 ih1)
    (fun e m => h_exec_Sskip e m)
    (fun e m a t m' v p0 ih0 => h_exec_Sdo e m a t m' v p0 ih0)
    (fun e m s1 s2 t1 m1 t2 m2 out p0 p1 ih0 ih1 => h_exec_Sseq_1 e m s1 s2 t1 m1 t2 m2 out p0 ih0 p1 ih1)
    (fun e m s1 s2 t1 m1 out p0 p1 ih0 => h_exec_Sseq_2 e m s1 s2 t1 m1 out p0 ih0 p1)
    (fun e m a s1 s2 t1 m1 v1 t2 m2 b out p0 p1 p2 ih0 ih2 => h_exec_Sifthenelse e m a s1 s2 t1 m1 v1 t2 m2 b out p0 ih0 p1 p2 ih2)
    (fun e m => h_exec_Sreturn_none e m)
    (fun e m a t m' v p0 ih0 => h_exec_Sreturn_some e m a t m' v p0 ih0)
    (fun e m => h_exec_Sbreak e m)
    (fun e m => h_exec_Scontinue e m)
    (fun e m a s t m' v p0 p1 ih0 => h_exec_Swhile_false e m a s t m' v p0 ih0 p1)
    (fun e m a s t1 m1 v t2 m2 out' out p0 p1 p2 p3 ih0 ih2 => h_exec_Swhile_stop e m a s t1 m1 v t2 m2 out' out p0 ih0 p1 p2 ih2 p3)
    (fun e m a s t1 m1 v t2 m2 out1 t3 m3 out p0 p1 p2 p3 p4 ih0 ih2 ih4 => h_exec_Swhile_loop e m a s t1 m1 v t2 m2 out1 t3 m3 out p0 ih0 p1 p2 ih2 p3 p4 ih4)
    (fun e m s a t1 m1 out1 t2 m2 v p0 p1 p2 p3 ih0 ih2 => h_exec_Sdowhile_false e m s a t1 m1 out1 t2 m2 v p0 ih0 p1 p2 ih2 p3)
    (fun e m s a t m1 out1 out p0 p1 ih0 => h_exec_Sdowhile_stop e m s a t m1 out1 out p0 ih0 p1)
    (fun e m s a t1 m1 out1 t2 m2 v t3 m3 out p0 p1 p2 p3 p4 ih0 ih2 ih4 => h_exec_Sdowhile_loop e m s a t1 m1 out1 t2 m2 v t3 m3 out p0 ih0 p1 p2 ih2 p3 p4 ih4)
    (fun e m s a1 a2 a3 out m1 m2 t1 t2 p0 p1 ih0 ih1 => h_exec_Sfor_start e m s a1 a2 a3 out m1 m2 t1 t2 p0 ih0 p1 ih1)
    (fun e m s a2 a3 t m' v p0 p1 ih0 => h_exec_Sfor_false e m s a2 a3 t m' v p0 ih0 p1)
    (fun e m s a2 a3 t1 m1 v t2 m2 out1 out p0 p1 p2 p3 ih0 ih2 => h_exec_Sfor_stop e m s a2 a3 t1 m1 v t2 m2 out1 out p0 ih0 p1 p2 ih2 p3)
    (fun e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 m4 out p0 p1 p2 p3 p4 p5 ih0 ih2 ih4 ih5 => h_exec_Sfor_loop e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 m4 out p0 ih0 p1 p2 ih2 p3 p4 ih4 p5 ih5)
    (fun e m a sl t1 m1 v n t2 m2 out p0 p1 p2 ih0 ih2 => h_exec_Sswitch e m a sl t1 m1 v n t2 m2 out p0 ih0 p1 p2 ih2)
    (fun m f vargs t e m1 m2 m3 out vres m4 p0 p1 p2 p3 p4 p5 ih3 => h_eval_funcall_internal m f vargs t e m1 m2 m3 out vres m4 p0 p1 p2 p3 ih3 p4 p5)
    (fun m ef targs tres cconv vargs t vres m' p0 => h_eval_funcall_external m ef targs tres cconv vargs t vres m' p0)
    e m al t m' al' h

include h_eval_expression_intro h_eval_val h_eval_var h_eval_field h_eval_valof
  h_eval_valof_volatile h_eval_deref h_eval_addrof h_eval_unop h_eval_binop h_eval_cast
  h_eval_seqand_true h_eval_seqand_false h_eval_seqor_false h_eval_seqor_true h_eval_condition
  h_eval_sizeof h_eval_alignof h_eval_assign h_eval_assignop h_eval_postincr h_eval_comma
  h_eval_call h_eval_nil h_eval_cons h_exec_Sskip h_exec_Sdo h_exec_Sseq_1 h_exec_Sseq_2
  h_exec_Sifthenelse h_exec_Sreturn_none h_exec_Sreturn_some h_exec_Sbreak h_exec_Scontinue
  h_exec_Swhile_false h_exec_Swhile_stop h_exec_Swhile_loop h_exec_Sdowhile_false
  h_exec_Sdowhile_stop h_exec_Sdowhile_loop h_exec_Sfor_start h_exec_Sfor_false h_exec_Sfor_stop
  h_exec_Sfor_loop h_exec_Sswitch h_eval_funcall_internal h_eval_funcall_external in
theorem exec_stmt_ind5 :
    ∀ e m s t m' out, exec_stmt ge S e m s t m' out → P2 e m s t m' out :=
  fun e m s t m' out h => @exec_stmt.rec ge S
    (fun e m a t m' v _ => P e m a t m' v)
    (fun e m K a t m' a' _ => P0 e m K a t m' a')
    (fun e m al t m' al' _ => P1 e m al t m' al')
    (fun e m s t m' out _ => P2 e m s t m' out)
    (fun m fd args t m' res _ => P3 m fd args t m' res)
    (fun e m a t m' a' v p0 p1 ih0 => h_eval_expression_intro e m a t m' a' v p0 ih0 p1)
    (fun e m v ty => h_eval_val e m v ty)
    (fun e m x ty => h_eval_var e m x ty)
    (fun e m a t m' a' f ty p0 ih0 => h_eval_field e m a t m' a' f ty p0 ih0)
    (fun e m a t m' a' ty p0 p1 ih1 => h_eval_valof e m a t m' a' ty p0 p1 ih1)
    (fun e m a t1 m' a' ty b ofs bf t2 v p0 p1 p2 p3 p4 ih1 => h_eval_valof_volatile e m a t1 m' a' ty b ofs bf t2 v p0 p1 ih1 p2 p3 p4)
    (fun e m a t m' a' ty p0 ih0 => h_eval_deref e m a t m' a' ty p0 ih0)
    (fun e m a t m' a' ty p0 ih0 => h_eval_addrof e m a t m' a' ty p0 ih0)
    (fun e m a t m' a' op ty p0 ih0 => h_eval_unop e m a t m' a' op ty p0 ih0)
    (fun e m a1 t1 m' a1' a2 t2 m'' a2' op ty p0 p1 ih0 ih1 => h_eval_binop e m a1 t1 m' a1' a2 t2 m'' a2' op ty p0 ih0 p1 ih1)
    (fun e m a t m' a' ty p0 ih0 => h_eval_cast e m a t m' a' ty p0 ih0)
    (fun e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_seqand_true e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m a1 a2 ty t1 m' a1' v1 p0 p1 p2 ih0 => h_eval_seqand_false e m a1 a2 ty t1 m' a1' v1 p0 ih0 p1 p2)
    (fun e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_seqor_false e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m a1 a2 ty t1 m' a1' v1 p0 p1 p2 ih0 => h_eval_seqor_true e m a1 a2 ty t1 m' a1' v1 p0 ih0 p1 p2)
    (fun e m a1 a2 a3 ty t1 m' a1' v1 t2 m'' a' v' b v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_condition e m a1 a2 a3 ty t1 m' a1' v1 t2 m'' a' v' b v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m ty' ty => h_eval_sizeof e m ty' ty)
    (fun e m ty' ty => h_eval_alignof e m ty' ty)
    (fun e m l r ty t1 m1 l' t2 m2 r' b ofs bf v v1 v' t3 m3 p0 p1 p2 p3 p4 p5 p6 ih0 ih1 => h_eval_assign e m l r ty t1 m1 l' t2 m2 r' b ofs bf v v1 v' t3 m3 p0 ih0 p1 ih1 p2 p3 p4 p5 p6)
    (fun e m op l r tyres ty t1 m1 l' t2 m2 r' b ofs bf v1 v2 v3 v4 v' t3 t4 m3 p0 p1 p2 p3 p4 p5 p6 p7 p8 ih0 ih1 => h_eval_assignop e m op l r tyres ty t1 m1 l' t2 m2 r' b ofs bf v1 v2 v3 v4 v' t3 t4 m3 p0 ih0 p1 ih1 p2 p3 p4 p5 p6 p7 p8)
    (fun e m id l ty t1 m1 l' b ofs bf v1 v2 v3 v' m2 t2 t3 p0 p1 p2 p3 p4 p5 p6 ih0 => h_eval_postincr e m id l ty t1 m1 l' b ofs bf v1 v2 v3 v' m2 t2 t3 p0 ih0 p1 p2 p3 p4 p5 p6)
    (fun e m r1 r2 ty t1 m1 r1' v1 t2 m2 r2' p0 p1 p2 p3 ih0 ih2 => h_eval_comma e m r1 r2 ty t1 m1 r1' v1 t2 m2 r2' p0 ih0 p1 p2 ih2 p3)
    (fun e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 m3 vres p0 p1 p2 p3 p4 p5 p6 p7 ih0 ih1 ih7 => h_eval_call e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 m3 vres p0 ih0 p1 ih1 p2 p3 p4 p5 p6 p7 ih7)
    (fun e m => h_eval_nil e m)
    (fun e m a1 al t1 m1 a1' t2 m2 al' p0 p1 ih0 ih1 => h_eval_cons e m a1 al t1 m1 a1' t2 m2 al' p0 ih0 p1 ih1)
    (fun e m => h_exec_Sskip e m)
    (fun e m a t m' v p0 ih0 => h_exec_Sdo e m a t m' v p0 ih0)
    (fun e m s1 s2 t1 m1 t2 m2 out p0 p1 ih0 ih1 => h_exec_Sseq_1 e m s1 s2 t1 m1 t2 m2 out p0 ih0 p1 ih1)
    (fun e m s1 s2 t1 m1 out p0 p1 ih0 => h_exec_Sseq_2 e m s1 s2 t1 m1 out p0 ih0 p1)
    (fun e m a s1 s2 t1 m1 v1 t2 m2 b out p0 p1 p2 ih0 ih2 => h_exec_Sifthenelse e m a s1 s2 t1 m1 v1 t2 m2 b out p0 ih0 p1 p2 ih2)
    (fun e m => h_exec_Sreturn_none e m)
    (fun e m a t m' v p0 ih0 => h_exec_Sreturn_some e m a t m' v p0 ih0)
    (fun e m => h_exec_Sbreak e m)
    (fun e m => h_exec_Scontinue e m)
    (fun e m a s t m' v p0 p1 ih0 => h_exec_Swhile_false e m a s t m' v p0 ih0 p1)
    (fun e m a s t1 m1 v t2 m2 out' out p0 p1 p2 p3 ih0 ih2 => h_exec_Swhile_stop e m a s t1 m1 v t2 m2 out' out p0 ih0 p1 p2 ih2 p3)
    (fun e m a s t1 m1 v t2 m2 out1 t3 m3 out p0 p1 p2 p3 p4 ih0 ih2 ih4 => h_exec_Swhile_loop e m a s t1 m1 v t2 m2 out1 t3 m3 out p0 ih0 p1 p2 ih2 p3 p4 ih4)
    (fun e m s a t1 m1 out1 t2 m2 v p0 p1 p2 p3 ih0 ih2 => h_exec_Sdowhile_false e m s a t1 m1 out1 t2 m2 v p0 ih0 p1 p2 ih2 p3)
    (fun e m s a t m1 out1 out p0 p1 ih0 => h_exec_Sdowhile_stop e m s a t m1 out1 out p0 ih0 p1)
    (fun e m s a t1 m1 out1 t2 m2 v t3 m3 out p0 p1 p2 p3 p4 ih0 ih2 ih4 => h_exec_Sdowhile_loop e m s a t1 m1 out1 t2 m2 v t3 m3 out p0 ih0 p1 p2 ih2 p3 p4 ih4)
    (fun e m s a1 a2 a3 out m1 m2 t1 t2 p0 p1 ih0 ih1 => h_exec_Sfor_start e m s a1 a2 a3 out m1 m2 t1 t2 p0 ih0 p1 ih1)
    (fun e m s a2 a3 t m' v p0 p1 ih0 => h_exec_Sfor_false e m s a2 a3 t m' v p0 ih0 p1)
    (fun e m s a2 a3 t1 m1 v t2 m2 out1 out p0 p1 p2 p3 ih0 ih2 => h_exec_Sfor_stop e m s a2 a3 t1 m1 v t2 m2 out1 out p0 ih0 p1 p2 ih2 p3)
    (fun e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 m4 out p0 p1 p2 p3 p4 p5 ih0 ih2 ih4 ih5 => h_exec_Sfor_loop e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 m4 out p0 ih0 p1 p2 ih2 p3 p4 ih4 p5 ih5)
    (fun e m a sl t1 m1 v n t2 m2 out p0 p1 p2 ih0 ih2 => h_exec_Sswitch e m a sl t1 m1 v n t2 m2 out p0 ih0 p1 p2 ih2)
    (fun m f vargs t e m1 m2 m3 out vres m4 p0 p1 p2 p3 p4 p5 ih3 => h_eval_funcall_internal m f vargs t e m1 m2 m3 out vres m4 p0 p1 p2 p3 ih3 p4 p5)
    (fun m ef targs tres cconv vargs t vres m' p0 => h_eval_funcall_external m ef targs tres cconv vargs t vres m' p0)
    e m s t m' out h

include h_eval_expression_intro h_eval_val h_eval_var h_eval_field h_eval_valof
  h_eval_valof_volatile h_eval_deref h_eval_addrof h_eval_unop h_eval_binop h_eval_cast
  h_eval_seqand_true h_eval_seqand_false h_eval_seqor_false h_eval_seqor_true h_eval_condition
  h_eval_sizeof h_eval_alignof h_eval_assign h_eval_assignop h_eval_postincr h_eval_comma
  h_eval_call h_eval_nil h_eval_cons h_exec_Sskip h_exec_Sdo h_exec_Sseq_1 h_exec_Sseq_2
  h_exec_Sifthenelse h_exec_Sreturn_none h_exec_Sreturn_some h_exec_Sbreak h_exec_Scontinue
  h_exec_Swhile_false h_exec_Swhile_stop h_exec_Swhile_loop h_exec_Sdowhile_false
  h_exec_Sdowhile_stop h_exec_Sdowhile_loop h_exec_Sfor_start h_exec_Sfor_false h_exec_Sfor_stop
  h_exec_Sfor_loop h_exec_Sswitch h_eval_funcall_internal h_eval_funcall_external in
theorem eval_funcall_ind5 :
    ∀ m fd args t m' res, eval_funcall ge S m fd args t m' res → P3 m fd args t m' res :=
  fun m fd args t m' res h => @eval_funcall.rec ge S
    (fun e m a t m' v _ => P e m a t m' v)
    (fun e m K a t m' a' _ => P0 e m K a t m' a')
    (fun e m al t m' al' _ => P1 e m al t m' al')
    (fun e m s t m' out _ => P2 e m s t m' out)
    (fun m fd args t m' res _ => P3 m fd args t m' res)
    (fun e m a t m' a' v p0 p1 ih0 => h_eval_expression_intro e m a t m' a' v p0 ih0 p1)
    (fun e m v ty => h_eval_val e m v ty)
    (fun e m x ty => h_eval_var e m x ty)
    (fun e m a t m' a' f ty p0 ih0 => h_eval_field e m a t m' a' f ty p0 ih0)
    (fun e m a t m' a' ty p0 p1 ih1 => h_eval_valof e m a t m' a' ty p0 p1 ih1)
    (fun e m a t1 m' a' ty b ofs bf t2 v p0 p1 p2 p3 p4 ih1 => h_eval_valof_volatile e m a t1 m' a' ty b ofs bf t2 v p0 p1 ih1 p2 p3 p4)
    (fun e m a t m' a' ty p0 ih0 => h_eval_deref e m a t m' a' ty p0 ih0)
    (fun e m a t m' a' ty p0 ih0 => h_eval_addrof e m a t m' a' ty p0 ih0)
    (fun e m a t m' a' op ty p0 ih0 => h_eval_unop e m a t m' a' op ty p0 ih0)
    (fun e m a1 t1 m' a1' a2 t2 m'' a2' op ty p0 p1 ih0 ih1 => h_eval_binop e m a1 t1 m' a1' a2 t2 m'' a2' op ty p0 ih0 p1 ih1)
    (fun e m a t m' a' ty p0 ih0 => h_eval_cast e m a t m' a' ty p0 ih0)
    (fun e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_seqand_true e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m a1 a2 ty t1 m' a1' v1 p0 p1 p2 ih0 => h_eval_seqand_false e m a1 a2 ty t1 m' a1' v1 p0 ih0 p1 p2)
    (fun e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_seqor_false e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m a1 a2 ty t1 m' a1' v1 p0 p1 p2 ih0 => h_eval_seqor_true e m a1 a2 ty t1 m' a1' v1 p0 ih0 p1 p2)
    (fun e m a1 a2 a3 ty t1 m' a1' v1 t2 m'' a' v' b v p0 p1 p2 p3 p4 p5 ih0 ih3 => h_eval_condition e m a1 a2 a3 ty t1 m' a1' v1 t2 m'' a' v' b v p0 ih0 p1 p2 p3 ih3 p4 p5)
    (fun e m ty' ty => h_eval_sizeof e m ty' ty)
    (fun e m ty' ty => h_eval_alignof e m ty' ty)
    (fun e m l r ty t1 m1 l' t2 m2 r' b ofs bf v v1 v' t3 m3 p0 p1 p2 p3 p4 p5 p6 ih0 ih1 => h_eval_assign e m l r ty t1 m1 l' t2 m2 r' b ofs bf v v1 v' t3 m3 p0 ih0 p1 ih1 p2 p3 p4 p5 p6)
    (fun e m op l r tyres ty t1 m1 l' t2 m2 r' b ofs bf v1 v2 v3 v4 v' t3 t4 m3 p0 p1 p2 p3 p4 p5 p6 p7 p8 ih0 ih1 => h_eval_assignop e m op l r tyres ty t1 m1 l' t2 m2 r' b ofs bf v1 v2 v3 v4 v' t3 t4 m3 p0 ih0 p1 ih1 p2 p3 p4 p5 p6 p7 p8)
    (fun e m id l ty t1 m1 l' b ofs bf v1 v2 v3 v' m2 t2 t3 p0 p1 p2 p3 p4 p5 p6 ih0 => h_eval_postincr e m id l ty t1 m1 l' b ofs bf v1 v2 v3 v' m2 t2 t3 p0 ih0 p1 p2 p3 p4 p5 p6)
    (fun e m r1 r2 ty t1 m1 r1' v1 t2 m2 r2' p0 p1 p2 p3 ih0 ih2 => h_eval_comma e m r1 r2 ty t1 m1 r1' v1 t2 m2 r2' p0 ih0 p1 p2 ih2 p3)
    (fun e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 m3 vres p0 p1 p2 p3 p4 p5 p6 p7 ih0 ih1 ih7 => h_eval_call e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 m3 vres p0 ih0 p1 ih1 p2 p3 p4 p5 p6 p7 ih7)
    (fun e m => h_eval_nil e m)
    (fun e m a1 al t1 m1 a1' t2 m2 al' p0 p1 ih0 ih1 => h_eval_cons e m a1 al t1 m1 a1' t2 m2 al' p0 ih0 p1 ih1)
    (fun e m => h_exec_Sskip e m)
    (fun e m a t m' v p0 ih0 => h_exec_Sdo e m a t m' v p0 ih0)
    (fun e m s1 s2 t1 m1 t2 m2 out p0 p1 ih0 ih1 => h_exec_Sseq_1 e m s1 s2 t1 m1 t2 m2 out p0 ih0 p1 ih1)
    (fun e m s1 s2 t1 m1 out p0 p1 ih0 => h_exec_Sseq_2 e m s1 s2 t1 m1 out p0 ih0 p1)
    (fun e m a s1 s2 t1 m1 v1 t2 m2 b out p0 p1 p2 ih0 ih2 => h_exec_Sifthenelse e m a s1 s2 t1 m1 v1 t2 m2 b out p0 ih0 p1 p2 ih2)
    (fun e m => h_exec_Sreturn_none e m)
    (fun e m a t m' v p0 ih0 => h_exec_Sreturn_some e m a t m' v p0 ih0)
    (fun e m => h_exec_Sbreak e m)
    (fun e m => h_exec_Scontinue e m)
    (fun e m a s t m' v p0 p1 ih0 => h_exec_Swhile_false e m a s t m' v p0 ih0 p1)
    (fun e m a s t1 m1 v t2 m2 out' out p0 p1 p2 p3 ih0 ih2 => h_exec_Swhile_stop e m a s t1 m1 v t2 m2 out' out p0 ih0 p1 p2 ih2 p3)
    (fun e m a s t1 m1 v t2 m2 out1 t3 m3 out p0 p1 p2 p3 p4 ih0 ih2 ih4 => h_exec_Swhile_loop e m a s t1 m1 v t2 m2 out1 t3 m3 out p0 ih0 p1 p2 ih2 p3 p4 ih4)
    (fun e m s a t1 m1 out1 t2 m2 v p0 p1 p2 p3 ih0 ih2 => h_exec_Sdowhile_false e m s a t1 m1 out1 t2 m2 v p0 ih0 p1 p2 ih2 p3)
    (fun e m s a t m1 out1 out p0 p1 ih0 => h_exec_Sdowhile_stop e m s a t m1 out1 out p0 ih0 p1)
    (fun e m s a t1 m1 out1 t2 m2 v t3 m3 out p0 p1 p2 p3 p4 ih0 ih2 ih4 => h_exec_Sdowhile_loop e m s a t1 m1 out1 t2 m2 v t3 m3 out p0 ih0 p1 p2 ih2 p3 p4 ih4)
    (fun e m s a1 a2 a3 out m1 m2 t1 t2 p0 p1 ih0 ih1 => h_exec_Sfor_start e m s a1 a2 a3 out m1 m2 t1 t2 p0 ih0 p1 ih1)
    (fun e m s a2 a3 t m' v p0 p1 ih0 => h_exec_Sfor_false e m s a2 a3 t m' v p0 ih0 p1)
    (fun e m s a2 a3 t1 m1 v t2 m2 out1 out p0 p1 p2 p3 ih0 ih2 => h_exec_Sfor_stop e m s a2 a3 t1 m1 v t2 m2 out1 out p0 ih0 p1 p2 ih2 p3)
    (fun e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 m4 out p0 p1 p2 p3 p4 p5 ih0 ih2 ih4 ih5 => h_exec_Sfor_loop e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 m4 out p0 ih0 p1 p2 ih2 p3 p4 ih4 p5 ih5)
    (fun e m a sl t1 m1 v n t2 m2 out p0 p1 p2 ih0 ih2 => h_exec_Sswitch e m a sl t1 m1 v n t2 m2 out p0 ih0 p1 p2 ih2)
    (fun m f vargs t e m1 m2 m3 out vres m4 p0 p1 p2 p3 p4 p5 ih3 => h_eval_funcall_internal m f vargs t e m1 m2 m3 out vres m4 p0 p1 p2 p3 ih3 p4 p5)
    (fun m ef targs tres cconv vargs t vres m' p0 => h_eval_funcall_external m ef targs tres cconv vargs t vres m' p0)
    m fd args t m' res h

include h_eval_expression_intro h_eval_val h_eval_var h_eval_field h_eval_valof
  h_eval_valof_volatile h_eval_deref h_eval_addrof h_eval_unop h_eval_binop h_eval_cast
  h_eval_seqand_true h_eval_seqand_false h_eval_seqor_false h_eval_seqor_true h_eval_condition
  h_eval_sizeof h_eval_alignof h_eval_assign h_eval_assignop h_eval_postincr h_eval_comma
  h_eval_call h_eval_nil h_eval_cons h_exec_Sskip h_exec_Sdo h_exec_Sseq_1 h_exec_Sseq_2
  h_exec_Sifthenelse h_exec_Sreturn_none h_exec_Sreturn_some h_exec_Sbreak h_exec_Scontinue
  h_exec_Swhile_false h_exec_Swhile_stop h_exec_Swhile_loop h_exec_Sdowhile_false
  h_exec_Sdowhile_stop h_exec_Sdowhile_loop h_exec_Sfor_start h_exec_Sfor_false h_exec_Sfor_stop
  h_exec_Sfor_loop h_exec_Sswitch h_eval_funcall_internal h_eval_funcall_external in
theorem bigstep_induction :
    (∀ e m a t m' v, eval_expression ge S e m a t m' v → P e m a t m' v)
    ∧ (∀ e m K a t m' a', eval_expr ge S e m K a t m' a' → P0 e m K a t m' a')
    ∧ (∀ e m al t m' al', eval_exprlist ge S e m al t m' al' → P1 e m al t m' al')
    ∧ (∀ e m s t m' out, exec_stmt ge S e m s t m' out → P2 e m s t m' out)
    ∧ (∀ m fd args t m' res, eval_funcall ge S m fd args t m' res → P3 m fd args t m' res) :=
  ⟨eval_expression_ind5 ge S P P0 P1 P2 P3 h_eval_expression_intro h_eval_val h_eval_var h_eval_field h_eval_valof
      h_eval_valof_volatile h_eval_deref h_eval_addrof h_eval_unop h_eval_binop h_eval_cast
      h_eval_seqand_true h_eval_seqand_false h_eval_seqor_false h_eval_seqor_true
      h_eval_condition h_eval_sizeof h_eval_alignof h_eval_assign h_eval_assignop
      h_eval_postincr h_eval_comma h_eval_call h_eval_nil h_eval_cons h_exec_Sskip h_exec_Sdo
      h_exec_Sseq_1 h_exec_Sseq_2 h_exec_Sifthenelse h_exec_Sreturn_none h_exec_Sreturn_some
      h_exec_Sbreak h_exec_Scontinue h_exec_Swhile_false h_exec_Swhile_stop h_exec_Swhile_loop
      h_exec_Sdowhile_false h_exec_Sdowhile_stop h_exec_Sdowhile_loop h_exec_Sfor_start
      h_exec_Sfor_false h_exec_Sfor_stop h_exec_Sfor_loop h_exec_Sswitch h_eval_funcall_internal
      h_eval_funcall_external,
   eval_expr_ind5 ge S P P0 P1 P2 P3 h_eval_expression_intro h_eval_val h_eval_var h_eval_field h_eval_valof
      h_eval_valof_volatile h_eval_deref h_eval_addrof h_eval_unop h_eval_binop h_eval_cast
      h_eval_seqand_true h_eval_seqand_false h_eval_seqor_false h_eval_seqor_true
      h_eval_condition h_eval_sizeof h_eval_alignof h_eval_assign h_eval_assignop
      h_eval_postincr h_eval_comma h_eval_call h_eval_nil h_eval_cons h_exec_Sskip h_exec_Sdo
      h_exec_Sseq_1 h_exec_Sseq_2 h_exec_Sifthenelse h_exec_Sreturn_none h_exec_Sreturn_some
      h_exec_Sbreak h_exec_Scontinue h_exec_Swhile_false h_exec_Swhile_stop h_exec_Swhile_loop
      h_exec_Sdowhile_false h_exec_Sdowhile_stop h_exec_Sdowhile_loop h_exec_Sfor_start
      h_exec_Sfor_false h_exec_Sfor_stop h_exec_Sfor_loop h_exec_Sswitch h_eval_funcall_internal
      h_eval_funcall_external,
   eval_exprlist_ind5 ge S P P0 P1 P2 P3 h_eval_expression_intro h_eval_val h_eval_var h_eval_field h_eval_valof
      h_eval_valof_volatile h_eval_deref h_eval_addrof h_eval_unop h_eval_binop h_eval_cast
      h_eval_seqand_true h_eval_seqand_false h_eval_seqor_false h_eval_seqor_true
      h_eval_condition h_eval_sizeof h_eval_alignof h_eval_assign h_eval_assignop
      h_eval_postincr h_eval_comma h_eval_call h_eval_nil h_eval_cons h_exec_Sskip h_exec_Sdo
      h_exec_Sseq_1 h_exec_Sseq_2 h_exec_Sifthenelse h_exec_Sreturn_none h_exec_Sreturn_some
      h_exec_Sbreak h_exec_Scontinue h_exec_Swhile_false h_exec_Swhile_stop h_exec_Swhile_loop
      h_exec_Sdowhile_false h_exec_Sdowhile_stop h_exec_Sdowhile_loop h_exec_Sfor_start
      h_exec_Sfor_false h_exec_Sfor_stop h_exec_Sfor_loop h_exec_Sswitch h_eval_funcall_internal
      h_eval_funcall_external,
   exec_stmt_ind5 ge S P P0 P1 P2 P3 h_eval_expression_intro h_eval_val h_eval_var h_eval_field h_eval_valof
      h_eval_valof_volatile h_eval_deref h_eval_addrof h_eval_unop h_eval_binop h_eval_cast
      h_eval_seqand_true h_eval_seqand_false h_eval_seqor_false h_eval_seqor_true
      h_eval_condition h_eval_sizeof h_eval_alignof h_eval_assign h_eval_assignop
      h_eval_postincr h_eval_comma h_eval_call h_eval_nil h_eval_cons h_exec_Sskip h_exec_Sdo
      h_exec_Sseq_1 h_exec_Sseq_2 h_exec_Sifthenelse h_exec_Sreturn_none h_exec_Sreturn_some
      h_exec_Sbreak h_exec_Scontinue h_exec_Swhile_false h_exec_Swhile_stop h_exec_Swhile_loop
      h_exec_Sdowhile_false h_exec_Sdowhile_stop h_exec_Sdowhile_loop h_exec_Sfor_start
      h_exec_Sfor_false h_exec_Sfor_stop h_exec_Sfor_loop h_exec_Sswitch h_eval_funcall_internal
      h_eval_funcall_external,
   eval_funcall_ind5 ge S P P0 P1 P2 P3 h_eval_expression_intro h_eval_val h_eval_var h_eval_field h_eval_valof
      h_eval_valof_volatile h_eval_deref h_eval_addrof h_eval_unop h_eval_binop h_eval_cast
      h_eval_seqand_true h_eval_seqand_false h_eval_seqor_false h_eval_seqor_true
      h_eval_condition h_eval_sizeof h_eval_alignof h_eval_assign h_eval_assignop
      h_eval_postincr h_eval_comma h_eval_call h_eval_nil h_eval_cons h_exec_Sskip h_exec_Sdo
      h_exec_Sseq_1 h_exec_Sseq_2 h_exec_Sifthenelse h_exec_Sreturn_none h_exec_Sreturn_some
      h_exec_Sbreak h_exec_Scontinue h_exec_Swhile_false h_exec_Swhile_stop h_exec_Swhile_loop
      h_exec_Sdowhile_false h_exec_Sdowhile_stop h_exec_Sdowhile_loop h_exec_Sfor_start
      h_exec_Sfor_false h_exec_Sfor_stop h_exec_Sfor_loop h_exec_Sswitch h_eval_funcall_internal
      h_eval_funcall_external⟩

end SCHEMES
-- Lean: the four predicates of Rocq's `CoInductive evalinf_expr ... with evalinf_funcall` are
-- one greatest fixed point (`lean/support/Coinduction`) over the index type `evalinf_index`;
-- `evalinf_gen` is the generating function, one constructor per Rocq constructor.
inductive evalinf_index : Type where
  | ie (e : env) (m : Mem.mem) (K : kind) (a : expr) (T : Events.traceinf)
  | il (e : env) (m : Mem.mem) (al : exprlist) (T : Events.traceinf)
  | is (e : env) (m : Mem.mem) (s : statement) (T : Events.traceinf)
  | if_ (m : Mem.mem) (fd : fundef) (args : List val) (T : Events.traceinf)

-- Lean: see `evalinf_index`.
inductive evalinf_gen (X : evalinf_index → Prop) : evalinf_index → Prop where
  | evalinf_field : ∀ e m a t (f : AST.ident) ty,
      X (.ie e m RV a t) →
      evalinf_gen X (.ie e m LV (Efield a f ty) t)
  | evalinf_valof : ∀ e m a t ty,
      X (.ie e m LV a t) →
      evalinf_gen X (.ie e m RV (Evalof a ty) t)
  | evalinf_deref : ∀ e m a t ty,
      X (.ie e m RV a t) →
      evalinf_gen X (.ie e m LV (Ederef a ty) t)
  | evalinf_addrof : ∀ e m a t ty,
      X (.ie e m LV a t) →
      evalinf_gen X (.ie e m RV (Eaddrof a ty) t)
  | evalinf_unop : ∀ e m a t op ty,
      X (.ie e m RV a t) →
      evalinf_gen X (.ie e m RV (Eunop op a ty) t)
  | evalinf_binop_left : ∀ e m a1 t1 a2 op ty,
      X (.ie e m RV a1 t1) →
      evalinf_gen X (.ie e m RV (Ebinop op a1 a2 ty) t1)
  | evalinf_binop_right : ∀ e m a1 t1 m' a1' a2 t2 op ty,
      eval_expr ge S e m RV a1 t1 m' a1' →
      X (.ie e m' RV a2 t2) →
      evalinf_gen X (.ie e m RV (Ebinop op a1 a2 ty) (t1 *** t2))
  | evalinf_cast : ∀ e m a t ty,
      X (.ie e m RV a t) →
      evalinf_gen X (.ie e m RV (Ecast a ty) t)
  | evalinf_seqand : ∀ e m a1 a2 ty t1,
      X (.ie e m RV a1 t1) →
      evalinf_gen X (.ie e m RV (Eseqand a1 a2 ty) t1)
  | evalinf_seqand_2 : ∀ e m a1 a2 ty t1 m' a1' v1 t2,
      eval_expr ge S e m RV a1 t1 m' a1' →
      eval_simple_rvalue ge e m' a1' v1 →
      bool_val v1 (typeof a1) m' = some true →
      X (.ie e m' RV a2 t2) →
      evalinf_gen X (.ie e m RV (Eseqand a1 a2 ty) (t1 *** t2))
  | evalinf_seqor : ∀ e m a1 a2 ty t1,
      X (.ie e m RV a1 t1) →
      evalinf_gen X (.ie e m RV (Eseqor a1 a2 ty) t1)
  | evalinf_seqor_2 : ∀ e m a1 a2 ty t1 m' a1' v1 t2,
      eval_expr ge S e m RV a1 t1 m' a1' →
      eval_simple_rvalue ge e m' a1' v1 →
      bool_val v1 (typeof a1) m' = some false →
      X (.ie e m' RV a2 t2) →
      evalinf_gen X (.ie e m RV (Eseqor a1 a2 ty) (t1 *** t2))
  | evalinf_condition : ∀ e m a1 a2 a3 ty t1,
      X (.ie e m RV a1 t1) →
      evalinf_gen X (.ie e m RV (Econdition a1 a2 a3 ty) t1)
  | evalinf_condition_2 : ∀ e m a1 a2 a3 ty t1 m' a1' v1 t2 (b : Bool),
      eval_expr ge S e m RV a1 t1 m' a1' →
      eval_simple_rvalue ge e m' a1' v1 →
      bool_val v1 (typeof a1) m' = some b →
      X (.ie e m' RV (if b then a2 else a3) t2) →
      evalinf_gen X (.ie e m RV (Econdition a1 a2 a3 ty) (t1 *** t2))
  | evalinf_assign_left : ∀ e m a1 t1 a2 ty,
      X (.ie e m LV a1 t1) →
      evalinf_gen X (.ie e m RV (Eassign a1 a2 ty) t1)
  | evalinf_assign_right : ∀ e m a1 t1 m' a1' a2 t2 ty,
      eval_expr ge S e m LV a1 t1 m' a1' →
      X (.ie e m' RV a2 t2) →
      evalinf_gen X (.ie e m RV (Eassign a1 a2 ty) (t1 *** t2))
  | evalinf_assignop_left : ∀ e m a1 t1 a2 op tyres ty,
      X (.ie e m LV a1 t1) →
      evalinf_gen X (.ie e m RV (Eassignop op a1 a2 tyres ty) t1)
  | evalinf_assignop_right : ∀ e m a1 t1 m' a1' a2 t2 op tyres ty,
      eval_expr ge S e m LV a1 t1 m' a1' →
      X (.ie e m' RV a2 t2) →
      evalinf_gen X (.ie e m RV (Eassignop op a1 a2 tyres ty) (t1 *** t2))
  | evalinf_postincr : ∀ e m a t id ty,
      X (.ie e m LV a t) →
      evalinf_gen X (.ie e m RV (Epostincr id a ty) t)
  | evalinf_comma_left : ∀ e m a1 t1 a2 ty,
      X (.ie e m RV a1 t1) →
      evalinf_gen X (.ie e m RV (Ecomma a1 a2 ty) t1)
  | evalinf_comma_right : ∀ e m a1 t1 m1 a1' v1 a2 t2 ty,
      eval_expr ge S e m RV a1 t1 m1 a1' →
      eval_simple_rvalue ge e m1 a1' v1 →
      ty = typeof a2 →
      X (.ie e m1 RV a2 t2) →
      evalinf_gen X (.ie e m RV (Ecomma a1 a2 ty) (t1 *** t2))
  | evalinf_call_left : ∀ e m a1 t1 a2 ty,
      X (.ie e m RV a1 t1) →
      evalinf_gen X (.ie e m RV (Ecall a1 a2 ty) t1)
  | evalinf_call_right : ∀ e m a1 t1 m1 a1' a2 t2 ty,
      eval_expr ge S e m RV a1 t1 m1 a1' →
      X (.il e m1 a2 t2) →
      evalinf_gen X (.ie e m RV (Ecall a1 a2 ty) (t1 *** t2))
  | evalinf_call : ∀ e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3,
      eval_expr ge S e m RV rf t1 m1 rf' →
      eval_exprlist ge S e m1 rargs t2 m2 rargs' →
      eval_simple_rvalue ge e m2 rf' vf →
      eval_simple_list ge e m2 rargs' targs vargs →
      classify_fun (typeof rf) = fun_case_f targs tres cconv →
      Globalenvs.Genv.find_funct ge.genv_genv vf = some fd →
      type_of_fundef fd = Tfunction targs tres cconv →
      X (.if_ m2 fd vargs t3) →
      evalinf_gen X (.ie e m RV (Ecall rf rargs ty) (t1 *** t2 *** t3))
  | evalinf_cons_left : ∀ e m a1 al t1,
      X (.ie e m RV a1 t1) →
      evalinf_gen X (.il e m (Econs a1 al) t1)
  | evalinf_cons_right : ∀ e m a1 al t1 m1 a1' t2,
      eval_expr ge S e m RV a1 t1 m1 a1' →
      X (.il e m1 al t2) →
      evalinf_gen X (.il e m (Econs a1 al) (t1 *** t2))
  | execinf_Sdo : ∀ e m a t,
      X (.ie e m RV a t) →
      evalinf_gen X (.is e m (Sdo a) t)
  | execinf_Sseq_1 : ∀ e m s1 s2 t1,
      X (.is e m s1 t1) →
      evalinf_gen X (.is e m (Ssequence s1 s2) t1)
  | execinf_Sseq_2 : ∀ e m s1 s2 t1 m1 t2,
      exec_stmt ge S e m s1 t1 m1 Out_normal →
      X (.is e m1 s2 t2) →
      evalinf_gen X (.is e m (Ssequence s1 s2) (t1 *** t2))
  | execinf_Sifthenelse_test : ∀ e m a s1 s2 t1,
      X (.ie e m RV a t1) →
      evalinf_gen X (.is e m (Sifthenelse a s1 s2) t1)
  | execinf_Sifthenelse : ∀ e m a s1 s2 t1 m1 v1 t2 (b : Bool),
      eval_expression ge S e m a t1 m1 v1 →
      bool_val v1 (typeof a) m1 = some b →
      X (.is e m1 (if b then s1 else s2) t2) →
      evalinf_gen X (.is e m (Sifthenelse a s1 s2) (t1 *** t2))
  | execinf_Sreturn_some : ∀ e m a t,
      X (.ie e m RV a t) →
      evalinf_gen X (.is e m (Sreturn (some a)) t)
  | execinf_Swhile_test : ∀ e m a s t1,
      X (.ie e m RV a t1) →
      evalinf_gen X (.is e m (Swhile a s) t1)
  | execinf_Swhile_body : ∀ e m a s t1 m1 v t2,
      eval_expression ge S e m a t1 m1 v →
      bool_val v (typeof a) m1 = some true →
      X (.is e m1 s t2) →
      evalinf_gen X (.is e m (Swhile a s) (t1 *** t2))
  | execinf_Swhile_loop : ∀ e m a s t1 m1 v t2 m2 out1 t3,
      eval_expression ge S e m a t1 m1 v →
      bool_val v (typeof a) m1 = some true →
      exec_stmt ge S e m1 s t2 m2 out1 →
      out_normal_or_continue out1 →
      X (.is e m2 (Swhile a s) t3) →
      evalinf_gen X (.is e m (Swhile a s) (t1 *** t2 *** t3))
  | execinf_Sdowhile_body : ∀ e m s a t1,
      X (.is e m s t1) →
      evalinf_gen X (.is e m (Sdowhile a s) t1)
  | execinf_Sdowhile_test : ∀ e m s a t1 m1 out1 t2,
      exec_stmt ge S e m s t1 m1 out1 →
      out_normal_or_continue out1 →
      X (.ie e m1 RV a t2) →
      evalinf_gen X (.is e m (Sdowhile a s) (t1 *** t2))
  | execinf_Sdowhile_loop : ∀ e m s a t1 m1 out1 t2 m2 v t3,
      exec_stmt ge S e m s t1 m1 out1 →
      out_normal_or_continue out1 →
      eval_expression ge S e m1 a t2 m2 v →
      bool_val v (typeof a) m2 = some true →
      X (.is e m2 (Sdowhile a s) t3) →
      evalinf_gen X (.is e m (Sdowhile a s) (t1 *** t2 *** t3))
  | execinf_Sfor_start_1 : ∀ e m s a1 a2 a3 t1,
      X (.is e m a1 t1) →
      evalinf_gen X (.is e m (Sfor a1 a2 a3 s) t1)
  | execinf_Sfor_start_2 : ∀ e m s a1 a2 a3 m1 t1 t2,
      exec_stmt ge S e m a1 t1 m1 Out_normal →
      a1 ≠ Sskip →
      X (.is e m1 (Sfor Sskip a2 a3 s) t2) →
      evalinf_gen X (.is e m (Sfor a1 a2 a3 s) (t1 *** t2))
  | execinf_Sfor_test : ∀ e m s a2 a3 t,
      X (.ie e m RV a2 t) →
      evalinf_gen X (.is e m (Sfor Sskip a2 a3 s) t)
  | execinf_Sfor_body : ∀ e m s a2 a3 t1 m1 v t2,
      eval_expression ge S e m a2 t1 m1 v →
      bool_val v (typeof a2) m1 = some true →
      X (.is e m1 s t2) →
      evalinf_gen X (.is e m (Sfor Sskip a2 a3 s) (t1 *** t2))
  | execinf_Sfor_next : ∀ e m s a2 a3 t1 m1 v t2 m2 out1 t3,
      eval_expression ge S e m a2 t1 m1 v →
      bool_val v (typeof a2) m1 = some true →
      exec_stmt ge S e m1 s t2 m2 out1 →
      out_normal_or_continue out1 →
      X (.is e m2 a3 t3) →
      evalinf_gen X (.is e m (Sfor Sskip a2 a3 s) (t1 *** t2 *** t3))
  | execinf_Sfor_loop : ∀ e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4,
      eval_expression ge S e m a2 t1 m1 v →
      bool_val v (typeof a2) m1 = some true →
      exec_stmt ge S e m1 s t2 m2 out1 →
      out_normal_or_continue out1 →
      exec_stmt ge S e m2 a3 t3 m3 Out_normal →
      X (.is e m3 (Sfor Sskip a2 a3 s) t4) →
      evalinf_gen X (.is e m (Sfor Sskip a2 a3 s) (t1 *** t2 *** t3 *** t4))
  | execinf_Sswitch_expr : ∀ e m a sl t1,
      X (.ie e m RV a t1) →
      evalinf_gen X (.is e m (Sswitch a sl) t1)
  | execinf_Sswitch_body : ∀ e m a sl t1 m1 v n t2,
      eval_expression ge S e m a t1 m1 v →
      sem_switch_arg v (typeof a) = some n →
      X (.is e m1 (seq_of_labeled_statement (select_switch n sl)) t2) →
      evalinf_gen X (.is e m (Sswitch a sl) (t1 *** t2))
  | evalinf_funcall_internal : ∀ m f vargs t e m1 m2,
      list_norepet (var_names f.fn_params ++ var_names f.fn_vars) →
      alloc_variables ge empty_env m (f.fn_params ++ f.fn_vars) e m1 →
      bind_parameters ge e m1 f.fn_params vargs m2 →
      X (.is e m2 f.fn_body t) →
      evalinf_gen X (.if_ m (Internal f) vargs t)

-- Lean: monotonicity of `evalinf_gen`.
theorem evalinf_gen_mono : MonotonePred (evalinf_gen ge S) := by
  intro P Q hpq x h
  cases h with
  | evalinf_field e m a t f ty p0 => exact .evalinf_field e m a t f ty (hpq _ p0)
  | evalinf_valof e m a t ty p0 => exact .evalinf_valof e m a t ty (hpq _ p0)
  | evalinf_deref e m a t ty p0 => exact .evalinf_deref e m a t ty (hpq _ p0)
  | evalinf_addrof e m a t ty p0 => exact .evalinf_addrof e m a t ty (hpq _ p0)
  | evalinf_unop e m a t op ty p0 => exact .evalinf_unop e m a t op ty (hpq _ p0)
  | evalinf_binop_left e m a1 t1 a2 op ty p0 => exact .evalinf_binop_left e m a1 t1 a2 op ty (hpq _ p0)
  | evalinf_binop_right e m a1 t1 m' a1' a2 t2 op ty p0 p1 => exact .evalinf_binop_right e m a1 t1 m' a1' a2 t2 op ty p0 (hpq _ p1)
  | evalinf_cast e m a t ty p0 => exact .evalinf_cast e m a t ty (hpq _ p0)
  | evalinf_seqand e m a1 a2 ty t1 p0 => exact .evalinf_seqand e m a1 a2 ty t1 (hpq _ p0)
  | evalinf_seqand_2 e m a1 a2 ty t1 m' a1' v1 t2 p0 p1 p2 p3 => exact .evalinf_seqand_2 e m a1 a2 ty t1 m' a1' v1 t2 p0 p1 p2 (hpq _ p3)
  | evalinf_seqor e m a1 a2 ty t1 p0 => exact .evalinf_seqor e m a1 a2 ty t1 (hpq _ p0)
  | evalinf_seqor_2 e m a1 a2 ty t1 m' a1' v1 t2 p0 p1 p2 p3 => exact .evalinf_seqor_2 e m a1 a2 ty t1 m' a1' v1 t2 p0 p1 p2 (hpq _ p3)
  | evalinf_condition e m a1 a2 a3 ty t1 p0 => exact .evalinf_condition e m a1 a2 a3 ty t1 (hpq _ p0)
  | evalinf_condition_2 e m a1 a2 a3 ty t1 m' a1' v1 t2 b p0 p1 p2 p3 => exact .evalinf_condition_2 e m a1 a2 a3 ty t1 m' a1' v1 t2 b p0 p1 p2 (hpq _ p3)
  | evalinf_assign_left e m a1 t1 a2 ty p0 => exact .evalinf_assign_left e m a1 t1 a2 ty (hpq _ p0)
  | evalinf_assign_right e m a1 t1 m' a1' a2 t2 ty p0 p1 => exact .evalinf_assign_right e m a1 t1 m' a1' a2 t2 ty p0 (hpq _ p1)
  | evalinf_assignop_left e m a1 t1 a2 op tyres ty p0 => exact .evalinf_assignop_left e m a1 t1 a2 op tyres ty (hpq _ p0)
  | evalinf_assignop_right e m a1 t1 m' a1' a2 t2 op tyres ty p0 p1 => exact .evalinf_assignop_right e m a1 t1 m' a1' a2 t2 op tyres ty p0 (hpq _ p1)
  | evalinf_postincr e m a t id ty p0 => exact .evalinf_postincr e m a t id ty (hpq _ p0)
  | evalinf_comma_left e m a1 t1 a2 ty p0 => exact .evalinf_comma_left e m a1 t1 a2 ty (hpq _ p0)
  | evalinf_comma_right e m a1 t1 m1 a1' v1 a2 t2 ty p0 p1 p2 p3 => exact .evalinf_comma_right e m a1 t1 m1 a1' v1 a2 t2 ty p0 p1 p2 (hpq _ p3)
  | evalinf_call_left e m a1 t1 a2 ty p0 => exact .evalinf_call_left e m a1 t1 a2 ty (hpq _ p0)
  | evalinf_call_right e m a1 t1 m1 a1' a2 t2 ty p0 p1 => exact .evalinf_call_right e m a1 t1 m1 a1' a2 t2 ty p0 (hpq _ p1)
  | evalinf_call e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 p0 p1 p2 p3 p4 p5 p6 p7 => exact .evalinf_call e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 p0 p1 p2 p3 p4 p5 p6 (hpq _ p7)
  | evalinf_cons_left e m a1 al t1 p0 => exact .evalinf_cons_left e m a1 al t1 (hpq _ p0)
  | evalinf_cons_right e m a1 al t1 m1 a1' t2 p0 p1 => exact .evalinf_cons_right e m a1 al t1 m1 a1' t2 p0 (hpq _ p1)
  | execinf_Sdo e m a t p0 => exact .execinf_Sdo e m a t (hpq _ p0)
  | execinf_Sseq_1 e m s1 s2 t1 p0 => exact .execinf_Sseq_1 e m s1 s2 t1 (hpq _ p0)
  | execinf_Sseq_2 e m s1 s2 t1 m1 t2 p0 p1 => exact .execinf_Sseq_2 e m s1 s2 t1 m1 t2 p0 (hpq _ p1)
  | execinf_Sifthenelse_test e m a s1 s2 t1 p0 => exact .execinf_Sifthenelse_test e m a s1 s2 t1 (hpq _ p0)
  | execinf_Sifthenelse e m a s1 s2 t1 m1 v1 t2 b p0 p1 p2 => exact .execinf_Sifthenelse e m a s1 s2 t1 m1 v1 t2 b p0 p1 (hpq _ p2)
  | execinf_Sreturn_some e m a t p0 => exact .execinf_Sreturn_some e m a t (hpq _ p0)
  | execinf_Swhile_test e m a s t1 p0 => exact .execinf_Swhile_test e m a s t1 (hpq _ p0)
  | execinf_Swhile_body e m a s t1 m1 v t2 p0 p1 p2 => exact .execinf_Swhile_body e m a s t1 m1 v t2 p0 p1 (hpq _ p2)
  | execinf_Swhile_loop e m a s t1 m1 v t2 m2 out1 t3 p0 p1 p2 p3 p4 => exact .execinf_Swhile_loop e m a s t1 m1 v t2 m2 out1 t3 p0 p1 p2 p3 (hpq _ p4)
  | execinf_Sdowhile_body e m s a t1 p0 => exact .execinf_Sdowhile_body e m s a t1 (hpq _ p0)
  | execinf_Sdowhile_test e m s a t1 m1 out1 t2 p0 p1 p2 => exact .execinf_Sdowhile_test e m s a t1 m1 out1 t2 p0 p1 (hpq _ p2)
  | execinf_Sdowhile_loop e m s a t1 m1 out1 t2 m2 v t3 p0 p1 p2 p3 p4 => exact .execinf_Sdowhile_loop e m s a t1 m1 out1 t2 m2 v t3 p0 p1 p2 p3 (hpq _ p4)
  | execinf_Sfor_start_1 e m s a1 a2 a3 t1 p0 => exact .execinf_Sfor_start_1 e m s a1 a2 a3 t1 (hpq _ p0)
  | execinf_Sfor_start_2 e m s a1 a2 a3 m1 t1 t2 p0 p1 p2 => exact .execinf_Sfor_start_2 e m s a1 a2 a3 m1 t1 t2 p0 p1 (hpq _ p2)
  | execinf_Sfor_test e m s a2 a3 t p0 => exact .execinf_Sfor_test e m s a2 a3 t (hpq _ p0)
  | execinf_Sfor_body e m s a2 a3 t1 m1 v t2 p0 p1 p2 => exact .execinf_Sfor_body e m s a2 a3 t1 m1 v t2 p0 p1 (hpq _ p2)
  | execinf_Sfor_next e m s a2 a3 t1 m1 v t2 m2 out1 t3 p0 p1 p2 p3 p4 => exact .execinf_Sfor_next e m s a2 a3 t1 m1 v t2 m2 out1 t3 p0 p1 p2 p3 (hpq _ p4)
  | execinf_Sfor_loop e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 p0 p1 p2 p3 p4 p5 => exact .execinf_Sfor_loop e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 p0 p1 p2 p3 p4 (hpq _ p5)
  | execinf_Sswitch_expr e m a sl t1 p0 => exact .execinf_Sswitch_expr e m a sl t1 (hpq _ p0)
  | execinf_Sswitch_body e m a sl t1 m1 v n t2 p0 p1 p2 => exact .execinf_Sswitch_body e m a sl t1 m1 v n t2 p0 p1 (hpq _ p2)
  | evalinf_funcall_internal m f vargs t e m1 m2 p0 p1 p2 p3 => exact .evalinf_funcall_internal m f vargs t e m1 m2 p0 p1 p2 (hpq _ p3)

-- Lean: the greatest fixed point of `evalinf_gen`; the four Rocq predicates are its instances.
abbrev evalinf_gfp : evalinf_index → Prop := GreatestFixedPoint (evalinf_gen ge S)

/-- `evalinf_expr ge e m1 K a T` denotes the fact that expression `a`
  diverges in initial state `m1`.  `T` is the trace of input/output
  events performed during this evaluation. -/

abbrev evalinf_expr (e : env) (m : Mem.mem) (K : kind) (a : expr) (T : Events.traceinf) : Prop :=
  evalinf_gfp ge S (.ie e m K a T)

theorem evalinf_expr.evalinf_field :
    ∀ e m a t (f : AST.ident) ty,
    evalinf_expr ge S e m RV a t →
    evalinf_expr ge S e m LV (Efield a f ty) t :=
  fun e m a t f ty p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_field e m a t f ty p0)

theorem evalinf_expr.evalinf_valof :
    ∀ e m a t ty,
    evalinf_expr ge S e m LV a t →
    evalinf_expr ge S e m RV (Evalof a ty) t :=
  fun e m a t ty p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_valof e m a t ty p0)

theorem evalinf_expr.evalinf_deref :
    ∀ e m a t ty,
    evalinf_expr ge S e m RV a t →
    evalinf_expr ge S e m LV (Ederef a ty) t :=
  fun e m a t ty p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_deref e m a t ty p0)

theorem evalinf_expr.evalinf_addrof :
    ∀ e m a t ty,
    evalinf_expr ge S e m LV a t →
    evalinf_expr ge S e m RV (Eaddrof a ty) t :=
  fun e m a t ty p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_addrof e m a t ty p0)

theorem evalinf_expr.evalinf_unop :
    ∀ e m a t op ty,
    evalinf_expr ge S e m RV a t →
    evalinf_expr ge S e m RV (Eunop op a ty) t :=
  fun e m a t op ty p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_unop e m a t op ty p0)

theorem evalinf_expr.evalinf_binop_left :
    ∀ e m a1 t1 a2 op ty,
    evalinf_expr ge S e m RV a1 t1 →
    evalinf_expr ge S e m RV (Ebinop op a1 a2 ty) t1 :=
  fun e m a1 t1 a2 op ty p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_binop_left e m a1 t1 a2 op ty p0)

theorem evalinf_expr.evalinf_binop_right :
    ∀ e m a1 t1 m' a1' a2 t2 op ty,
    eval_expr ge S e m RV a1 t1 m' a1' →
    evalinf_expr ge S e m' RV a2 t2 →
    evalinf_expr ge S e m RV (Ebinop op a1 a2 ty) (t1 *** t2) :=
  fun e m a1 t1 m' a1' a2 t2 op ty p0 p1 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_binop_right e m a1 t1 m' a1' a2 t2 op ty p0 p1)

theorem evalinf_expr.evalinf_cast :
    ∀ e m a t ty,
    evalinf_expr ge S e m RV a t →
    evalinf_expr ge S e m RV (Ecast a ty) t :=
  fun e m a t ty p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_cast e m a t ty p0)

theorem evalinf_expr.evalinf_seqand :
    ∀ e m a1 a2 ty t1,
    evalinf_expr ge S e m RV a1 t1 →
    evalinf_expr ge S e m RV (Eseqand a1 a2 ty) t1 :=
  fun e m a1 a2 ty t1 p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_seqand e m a1 a2 ty t1 p0)

theorem evalinf_expr.evalinf_seqand_2 :
    ∀ e m a1 a2 ty t1 m' a1' v1 t2,
    eval_expr ge S e m RV a1 t1 m' a1' →
    eval_simple_rvalue ge e m' a1' v1 →
    bool_val v1 (typeof a1) m' = some true →
    evalinf_expr ge S e m' RV a2 t2 →
    evalinf_expr ge S e m RV (Eseqand a1 a2 ty) (t1 *** t2) :=
  fun e m a1 a2 ty t1 m' a1' v1 t2 p0 p1 p2 p3 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_seqand_2 e m a1 a2 ty t1 m' a1' v1 t2 p0 p1 p2 p3)

theorem evalinf_expr.evalinf_seqor :
    ∀ e m a1 a2 ty t1,
    evalinf_expr ge S e m RV a1 t1 →
    evalinf_expr ge S e m RV (Eseqor a1 a2 ty) t1 :=
  fun e m a1 a2 ty t1 p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_seqor e m a1 a2 ty t1 p0)

theorem evalinf_expr.evalinf_seqor_2 :
    ∀ e m a1 a2 ty t1 m' a1' v1 t2,
    eval_expr ge S e m RV a1 t1 m' a1' →
    eval_simple_rvalue ge e m' a1' v1 →
    bool_val v1 (typeof a1) m' = some false →
    evalinf_expr ge S e m' RV a2 t2 →
    evalinf_expr ge S e m RV (Eseqor a1 a2 ty) (t1 *** t2) :=
  fun e m a1 a2 ty t1 m' a1' v1 t2 p0 p1 p2 p3 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_seqor_2 e m a1 a2 ty t1 m' a1' v1 t2 p0 p1 p2 p3)

theorem evalinf_expr.evalinf_condition :
    ∀ e m a1 a2 a3 ty t1,
    evalinf_expr ge S e m RV a1 t1 →
    evalinf_expr ge S e m RV (Econdition a1 a2 a3 ty) t1 :=
  fun e m a1 a2 a3 ty t1 p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_condition e m a1 a2 a3 ty t1 p0)

theorem evalinf_expr.evalinf_condition_2 :
    ∀ e m a1 a2 a3 ty t1 m' a1' v1 t2 (b : Bool),
    eval_expr ge S e m RV a1 t1 m' a1' →
    eval_simple_rvalue ge e m' a1' v1 →
    bool_val v1 (typeof a1) m' = some b →
    evalinf_expr ge S e m' RV (if b then a2 else a3) t2 →
    evalinf_expr ge S e m RV (Econdition a1 a2 a3 ty) (t1 *** t2) :=
  fun e m a1 a2 a3 ty t1 m' a1' v1 t2 b p0 p1 p2 p3 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_condition_2 e m a1 a2 a3 ty t1 m' a1' v1 t2 b p0 p1 p2 p3)

theorem evalinf_expr.evalinf_assign_left :
    ∀ e m a1 t1 a2 ty,
    evalinf_expr ge S e m LV a1 t1 →
    evalinf_expr ge S e m RV (Eassign a1 a2 ty) t1 :=
  fun e m a1 t1 a2 ty p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_assign_left e m a1 t1 a2 ty p0)

theorem evalinf_expr.evalinf_assign_right :
    ∀ e m a1 t1 m' a1' a2 t2 ty,
    eval_expr ge S e m LV a1 t1 m' a1' →
    evalinf_expr ge S e m' RV a2 t2 →
    evalinf_expr ge S e m RV (Eassign a1 a2 ty) (t1 *** t2) :=
  fun e m a1 t1 m' a1' a2 t2 ty p0 p1 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_assign_right e m a1 t1 m' a1' a2 t2 ty p0 p1)

theorem evalinf_expr.evalinf_assignop_left :
    ∀ e m a1 t1 a2 op tyres ty,
    evalinf_expr ge S e m LV a1 t1 →
    evalinf_expr ge S e m RV (Eassignop op a1 a2 tyres ty) t1 :=
  fun e m a1 t1 a2 op tyres ty p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_assignop_left e m a1 t1 a2 op tyres ty p0)

theorem evalinf_expr.evalinf_assignop_right :
    ∀ e m a1 t1 m' a1' a2 t2 op tyres ty,
    eval_expr ge S e m LV a1 t1 m' a1' →
    evalinf_expr ge S e m' RV a2 t2 →
    evalinf_expr ge S e m RV (Eassignop op a1 a2 tyres ty) (t1 *** t2) :=
  fun e m a1 t1 m' a1' a2 t2 op tyres ty p0 p1 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_assignop_right e m a1 t1 m' a1' a2 t2 op tyres ty p0 p1)

theorem evalinf_expr.evalinf_postincr :
    ∀ e m a t id ty,
    evalinf_expr ge S e m LV a t →
    evalinf_expr ge S e m RV (Epostincr id a ty) t :=
  fun e m a t id ty p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_postincr e m a t id ty p0)

theorem evalinf_expr.evalinf_comma_left :
    ∀ e m a1 t1 a2 ty,
    evalinf_expr ge S e m RV a1 t1 →
    evalinf_expr ge S e m RV (Ecomma a1 a2 ty) t1 :=
  fun e m a1 t1 a2 ty p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_comma_left e m a1 t1 a2 ty p0)

theorem evalinf_expr.evalinf_comma_right :
    ∀ e m a1 t1 m1 a1' v1 a2 t2 ty,
    eval_expr ge S e m RV a1 t1 m1 a1' →
    eval_simple_rvalue ge e m1 a1' v1 →
    ty = typeof a2 →
    evalinf_expr ge S e m1 RV a2 t2 →
    evalinf_expr ge S e m RV (Ecomma a1 a2 ty) (t1 *** t2) :=
  fun e m a1 t1 m1 a1' v1 a2 t2 ty p0 p1 p2 p3 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_comma_right e m a1 t1 m1 a1' v1 a2 t2 ty p0 p1 p2 p3)

theorem evalinf_expr.evalinf_call_left :
    ∀ e m a1 t1 a2 ty,
    evalinf_expr ge S e m RV a1 t1 →
    evalinf_expr ge S e m RV (Ecall a1 a2 ty) t1 :=
  fun e m a1 t1 a2 ty p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_call_left e m a1 t1 a2 ty p0)

theorem evalinf_expr.evalinf_call_right :
    ∀ e m a1 t1 m1 a1' a2 t2 ty,
    eval_expr ge S e m RV a1 t1 m1 a1' →
    evalinf_gfp ge S (.il e m1 a2 t2) →
    evalinf_expr ge S e m RV (Ecall a1 a2 ty) (t1 *** t2) :=
  fun e m a1 t1 m1 a1' a2 t2 ty p0 p1 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_call_right e m a1 t1 m1 a1' a2 t2 ty p0 p1)

theorem evalinf_expr.evalinf_call :
    ∀ e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3,
    eval_expr ge S e m RV rf t1 m1 rf' →
    eval_exprlist ge S e m1 rargs t2 m2 rargs' →
    eval_simple_rvalue ge e m2 rf' vf →
    eval_simple_list ge e m2 rargs' targs vargs →
    classify_fun (typeof rf) = fun_case_f targs tres cconv →
    Globalenvs.Genv.find_funct ge.genv_genv vf = some fd →
    type_of_fundef fd = Tfunction targs tres cconv →
    evalinf_gfp ge S (.if_ m2 fd vargs t3) →
    evalinf_expr ge S e m RV (Ecall rf rargs ty) (t1 *** t2 *** t3) :=
  fun e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 p0 p1 p2 p3 p4 p5 p6 p7 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_call e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 p0 p1 p2 p3 p4 p5 p6 p7)


abbrev evalinf_exprlist (e : env) (m : Mem.mem) (al : exprlist) (T : Events.traceinf) : Prop :=
  evalinf_gfp ge S (.il e m al T)

theorem evalinf_exprlist.evalinf_cons_left :
    ∀ e m a1 al t1,
    evalinf_expr ge S e m RV a1 t1 →
    evalinf_exprlist ge S e m (Econs a1 al) t1 :=
  fun e m a1 al t1 p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_cons_left e m a1 al t1 p0)

theorem evalinf_exprlist.evalinf_cons_right :
    ∀ e m a1 al t1 m1 a1' t2,
    eval_expr ge S e m RV a1 t1 m1 a1' →
    evalinf_exprlist ge S e m1 al t2 →
    evalinf_exprlist ge S e m (Econs a1 al) (t1 *** t2) :=
  fun e m a1 al t1 m1 a1' t2 p0 p1 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_cons_right e m a1 al t1 m1 a1' t2 p0 p1)


/-- `execinf_stmt ge e m1 s t` describes the diverging execution of
  the statement `s`. -/

abbrev execinf_stmt (e : env) (m : Mem.mem) (s : statement) (T : Events.traceinf) : Prop :=
  evalinf_gfp ge S (.is e m s T)

theorem execinf_stmt.execinf_Sdo :
    ∀ e m a t,
    evalinf_expr ge S e m RV a t →
    execinf_stmt ge S e m (Sdo a) t :=
  fun e m a t p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sdo e m a t p0)

theorem execinf_stmt.execinf_Sseq_1 :
    ∀ e m s1 s2 t1,
    execinf_stmt ge S e m s1 t1 →
    execinf_stmt ge S e m (Ssequence s1 s2) t1 :=
  fun e m s1 s2 t1 p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sseq_1 e m s1 s2 t1 p0)

theorem execinf_stmt.execinf_Sseq_2 :
    ∀ e m s1 s2 t1 m1 t2,
    exec_stmt ge S e m s1 t1 m1 Out_normal →
    execinf_stmt ge S e m1 s2 t2 →
    execinf_stmt ge S e m (Ssequence s1 s2) (t1 *** t2) :=
  fun e m s1 s2 t1 m1 t2 p0 p1 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sseq_2 e m s1 s2 t1 m1 t2 p0 p1)

theorem execinf_stmt.execinf_Sifthenelse_test :
    ∀ e m a s1 s2 t1,
    evalinf_expr ge S e m RV a t1 →
    execinf_stmt ge S e m (Sifthenelse a s1 s2) t1 :=
  fun e m a s1 s2 t1 p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sifthenelse_test e m a s1 s2 t1 p0)

theorem execinf_stmt.execinf_Sifthenelse :
    ∀ e m a s1 s2 t1 m1 v1 t2 (b : Bool),
    eval_expression ge S e m a t1 m1 v1 →
    bool_val v1 (typeof a) m1 = some b →
    execinf_stmt ge S e m1 (if b then s1 else s2) t2 →
    execinf_stmt ge S e m (Sifthenelse a s1 s2) (t1 *** t2) :=
  fun e m a s1 s2 t1 m1 v1 t2 b p0 p1 p2 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sifthenelse e m a s1 s2 t1 m1 v1 t2 b p0 p1 p2)

theorem execinf_stmt.execinf_Sreturn_some :
    ∀ e m a t,
    evalinf_expr ge S e m RV a t →
    execinf_stmt ge S e m (Sreturn (some a)) t :=
  fun e m a t p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sreturn_some e m a t p0)

theorem execinf_stmt.execinf_Swhile_test :
    ∀ e m a s t1,
    evalinf_expr ge S e m RV a t1 →
    execinf_stmt ge S e m (Swhile a s) t1 :=
  fun e m a s t1 p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Swhile_test e m a s t1 p0)

theorem execinf_stmt.execinf_Swhile_body :
    ∀ e m a s t1 m1 v t2,
    eval_expression ge S e m a t1 m1 v →
    bool_val v (typeof a) m1 = some true →
    execinf_stmt ge S e m1 s t2 →
    execinf_stmt ge S e m (Swhile a s) (t1 *** t2) :=
  fun e m a s t1 m1 v t2 p0 p1 p2 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Swhile_body e m a s t1 m1 v t2 p0 p1 p2)

theorem execinf_stmt.execinf_Swhile_loop :
    ∀ e m a s t1 m1 v t2 m2 out1 t3,
    eval_expression ge S e m a t1 m1 v →
    bool_val v (typeof a) m1 = some true →
    exec_stmt ge S e m1 s t2 m2 out1 →
    out_normal_or_continue out1 →
    execinf_stmt ge S e m2 (Swhile a s) t3 →
    execinf_stmt ge S e m (Swhile a s) (t1 *** t2 *** t3) :=
  fun e m a s t1 m1 v t2 m2 out1 t3 p0 p1 p2 p3 p4 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Swhile_loop e m a s t1 m1 v t2 m2 out1 t3 p0 p1 p2 p3 p4)

theorem execinf_stmt.execinf_Sdowhile_body :
    ∀ e m s a t1,
    execinf_stmt ge S e m s t1 →
    execinf_stmt ge S e m (Sdowhile a s) t1 :=
  fun e m s a t1 p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sdowhile_body e m s a t1 p0)

theorem execinf_stmt.execinf_Sdowhile_test :
    ∀ e m s a t1 m1 out1 t2,
    exec_stmt ge S e m s t1 m1 out1 →
    out_normal_or_continue out1 →
    evalinf_expr ge S e m1 RV a t2 →
    execinf_stmt ge S e m (Sdowhile a s) (t1 *** t2) :=
  fun e m s a t1 m1 out1 t2 p0 p1 p2 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sdowhile_test e m s a t1 m1 out1 t2 p0 p1 p2)

theorem execinf_stmt.execinf_Sdowhile_loop :
    ∀ e m s a t1 m1 out1 t2 m2 v t3,
    exec_stmt ge S e m s t1 m1 out1 →
    out_normal_or_continue out1 →
    eval_expression ge S e m1 a t2 m2 v →
    bool_val v (typeof a) m2 = some true →
    execinf_stmt ge S e m2 (Sdowhile a s) t3 →
    execinf_stmt ge S e m (Sdowhile a s) (t1 *** t2 *** t3) :=
  fun e m s a t1 m1 out1 t2 m2 v t3 p0 p1 p2 p3 p4 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sdowhile_loop e m s a t1 m1 out1 t2 m2 v t3 p0 p1 p2 p3 p4)

theorem execinf_stmt.execinf_Sfor_start_1 :
    ∀ e m s a1 a2 a3 t1,
    execinf_stmt ge S e m a1 t1 →
    execinf_stmt ge S e m (Sfor a1 a2 a3 s) t1 :=
  fun e m s a1 a2 a3 t1 p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sfor_start_1 e m s a1 a2 a3 t1 p0)

theorem execinf_stmt.execinf_Sfor_start_2 :
    ∀ e m s a1 a2 a3 m1 t1 t2,
    exec_stmt ge S e m a1 t1 m1 Out_normal →
    a1 ≠ Sskip →
    execinf_stmt ge S e m1 (Sfor Sskip a2 a3 s) t2 →
    execinf_stmt ge S e m (Sfor a1 a2 a3 s) (t1 *** t2) :=
  fun e m s a1 a2 a3 m1 t1 t2 p0 p1 p2 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sfor_start_2 e m s a1 a2 a3 m1 t1 t2 p0 p1 p2)

theorem execinf_stmt.execinf_Sfor_test :
    ∀ e m s a2 a3 t,
    evalinf_expr ge S e m RV a2 t →
    execinf_stmt ge S e m (Sfor Sskip a2 a3 s) t :=
  fun e m s a2 a3 t p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sfor_test e m s a2 a3 t p0)

theorem execinf_stmt.execinf_Sfor_body :
    ∀ e m s a2 a3 t1 m1 v t2,
    eval_expression ge S e m a2 t1 m1 v →
    bool_val v (typeof a2) m1 = some true →
    execinf_stmt ge S e m1 s t2 →
    execinf_stmt ge S e m (Sfor Sskip a2 a3 s) (t1 *** t2) :=
  fun e m s a2 a3 t1 m1 v t2 p0 p1 p2 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sfor_body e m s a2 a3 t1 m1 v t2 p0 p1 p2)

theorem execinf_stmt.execinf_Sfor_next :
    ∀ e m s a2 a3 t1 m1 v t2 m2 out1 t3,
    eval_expression ge S e m a2 t1 m1 v →
    bool_val v (typeof a2) m1 = some true →
    exec_stmt ge S e m1 s t2 m2 out1 →
    out_normal_or_continue out1 →
    execinf_stmt ge S e m2 a3 t3 →
    execinf_stmt ge S e m (Sfor Sskip a2 a3 s) (t1 *** t2 *** t3) :=
  fun e m s a2 a3 t1 m1 v t2 m2 out1 t3 p0 p1 p2 p3 p4 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sfor_next e m s a2 a3 t1 m1 v t2 m2 out1 t3 p0 p1 p2 p3 p4)

theorem execinf_stmt.execinf_Sfor_loop :
    ∀ e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4,
    eval_expression ge S e m a2 t1 m1 v →
    bool_val v (typeof a2) m1 = some true →
    exec_stmt ge S e m1 s t2 m2 out1 →
    out_normal_or_continue out1 →
    exec_stmt ge S e m2 a3 t3 m3 Out_normal →
    execinf_stmt ge S e m3 (Sfor Sskip a2 a3 s) t4 →
    execinf_stmt ge S e m (Sfor Sskip a2 a3 s) (t1 *** t2 *** t3 *** t4) :=
  fun e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 p0 p1 p2 p3 p4 p5 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sfor_loop e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 p0 p1 p2 p3 p4 p5)

theorem execinf_stmt.execinf_Sswitch_expr :
    ∀ e m a sl t1,
    evalinf_expr ge S e m RV a t1 →
    execinf_stmt ge S e m (Sswitch a sl) t1 :=
  fun e m a sl t1 p0 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sswitch_expr e m a sl t1 p0)

theorem execinf_stmt.execinf_Sswitch_body :
    ∀ e m a sl t1 m1 v n t2,
    eval_expression ge S e m a t1 m1 v →
    sem_switch_arg v (typeof a) = some n →
    execinf_stmt ge S e m1 (seq_of_labeled_statement (select_switch n sl)) t2 →
    execinf_stmt ge S e m (Sswitch a sl) (t1 *** t2) :=
  fun e m a sl t1 m1 v n t2 p0 p1 p2 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.execinf_Sswitch_body e m a sl t1 m1 v n t2 p0 p1 p2)


/-- `evalinf_funcall m1 fd args t m2 res` describes a diverging
  invocation of function `fd` with arguments `args`. -/

abbrev evalinf_funcall (m : Mem.mem) (fd : fundef) (args : List val) (T : Events.traceinf) : Prop :=
  evalinf_gfp ge S (.if_ m fd args T)

theorem evalinf_funcall.evalinf_funcall_internal :
    ∀ m f vargs t e m1 m2,
    list_norepet (var_names f.fn_params ++ var_names f.fn_vars) →
    alloc_variables ge empty_env m (f.fn_params ++ f.fn_vars) e m1 →
    bind_parameters ge e m1 f.fn_params vargs m2 →
    execinf_stmt ge S e m2 f.fn_body t →
    evalinf_funcall ge S m (Internal f) vargs t :=
  fun m f vargs t e m1 m2 p0 p1 p2 p3 =>
    GreatestFixedPoint.fold (evalinf_gen_mono ge S) (.evalinf_funcall_internal m f vargs t e m1 m2 p0 p1 p2 p3)

export evalinf_expr (evalinf_field evalinf_valof evalinf_deref evalinf_addrof evalinf_unop
  evalinf_binop_left evalinf_binop_right evalinf_cast evalinf_seqand evalinf_seqand_2 evalinf_seqor
  evalinf_seqor_2 evalinf_condition evalinf_condition_2 evalinf_assign_left evalinf_assign_right
  evalinf_assignop_left evalinf_assignop_right evalinf_postincr evalinf_comma_left
  evalinf_comma_right evalinf_call_left evalinf_call_right evalinf_call)
export evalinf_exprlist (evalinf_cons_left evalinf_cons_right)
export execinf_stmt (execinf_Sdo execinf_Sseq_1 execinf_Sseq_2 execinf_Sifthenelse_test
  execinf_Sifthenelse execinf_Sreturn_some execinf_Swhile_test execinf_Swhile_body
  execinf_Swhile_loop execinf_Sdowhile_body execinf_Sdowhile_test execinf_Sdowhile_loop
  execinf_Sfor_start_1 execinf_Sfor_start_2 execinf_Sfor_test execinf_Sfor_body execinf_Sfor_next
  execinf_Sfor_loop execinf_Sswitch_expr execinf_Sswitch_body)
export evalinf_funcall (evalinf_funcall_internal)

/-! ## Implication from big-step semantics to transition semantics -/

inductive outcome_state_match
       (e : env) (m : Mem.mem) (f : function) (k : cont) : outcome → state → Prop where
  | osm_normal :
      outcome_state_match e m f k Out_normal (State f Sskip k e m)
  | osm_break :
      outcome_state_match e m f k Out_break (State f Sbreak k e m)
  | osm_continue :
      outcome_state_match e m f k Out_continue (State f Scontinue k e m)
  | osm_return_none : ∀ k',
      call_cont k' = call_cont k →
      outcome_state_match e m f k
        (Out_return none) (State f (Sreturn none) k' e m)
  | osm_return_some : ∀ v ty k',
      call_cont k' = call_cont k →
      outcome_state_match e m f k
        (Out_return (some (v, ty))) (ExprState f (Eval v ty) (Kreturn k') e m)

theorem is_call_cont_call_cont :
    ∀ k, is_call_cont k → call_cont k = k := by
  intro k h
  cases k <;> first | rfl | exact h.elim

mutual

theorem leftcontext_compose :
    ∀ k2 k3 C2, leftcontext k2 k3 C2 →
    ∀ k1 C1, leftcontext k1 k2 C1 →
    leftcontext k1 k3 (fun x => C2 (C1 x)) := by
  intro k2 k3 C2 h2
  induction h2 using leftcontext.rec
    (motive_2 := fun C2 _ => ∀ k1 C1, leftcontext k1 k2 C1 →
      leftcontextlist k1 (fun x => C2 (C1 x))) <;>
    (try intro k1 C1 h1) <;> first | assumption | (constructor <;> solve_by_elim)

theorem leftcontextlist_compose :
    ∀ k2 C2, leftcontextlist k2 C2 →
    ∀ k1 C1, leftcontext k1 k2 C1 →
    leftcontextlist k1 (fun x => C2 (C1 x)) := by
  intro k2 C2 h2
  induction h2 using leftcontextlist.rec
    (motive_1 := fun k3 C2 _ => ∀ k1 C1, leftcontext k1 k2 C1 →
      leftcontext k1 k3 (fun x => C2 (C1 x))) <;>
    (try intro k1 C1 h1) <;> first | assumption | (constructor <;> solve_by_elim)

end

theorem exprlist_app_leftcontext :
    ∀ rl1 rl2,
    simplelist rl1 = true → leftcontextlist RV (fun x => exprlist_app rl1 (Econs x rl2)) := by
  intro rl1 rl2
  induction rl1 using exprlist.rec (motive_1 := fun _ => True) with
  | Enil => intro _; exact .lctx_list_head RV (fun x => x) rl2 (.lctx_top RV)
  | Econs r rl _ ih =>
      intro h
      simp only [simplelist, Bool.and_eq_true] at h
      exact .lctx_list_tail RV _ r h.1 (ih h.2)
  | _ => trivial

theorem exprlist_app_simple :
    ∀ rl1 rl2,
    simplelist (exprlist_app rl1 rl2) = (simplelist rl1 && simplelist rl2) := by
  intro rl1 rl2
  induction rl1 using exprlist.rec (motive_1 := fun _ => True) with
  | Enil => simp [exprlist_app, simplelist]
  | Econs r rl _ ih => simp [exprlist_app, simplelist, ih, Bool.and_assoc]
  | _ => trivial

-- Lean: shorthands for the closure steps of the strategy's `step` used by the proofs below.
private theorem bs_left {ge : genv} {S : ExtSpec} {s1 s2 s3 : state} {t1 t2 t : Events.trace}
    (h1 : Cstrategy.step ge S s1 t1 s2) (h2 : star (Cstrategy.step · S) ge s2 t2 s3)
    (ht : t = t1 ** t2) : star (Cstrategy.step · S) ge s1 t s3 :=
  star_left _ _ _ _ _ _ _ h1 h2 ht

-- Lean: see `bs_left`.
private theorem bs_right {ge : genv} {S : ExtSpec} {s1 s2 s3 : state} {t1 t2 t : Events.trace}
    (h1 : star (Cstrategy.step · S) ge s1 t1 s2) (h2 : Cstrategy.step ge S s2 t2 s3)
    (ht : t = t1 ** t2) : star (Cstrategy.step · S) ge s1 t s3 :=
  star_right _ _ _ _ _ _ _ h1 h2 ht

-- Lean: see `bs_left`.
private theorem bs_trans {ge : genv} {S : ExtSpec} {s1 s2 s3 : state} {t1 t2 t : Events.trace}
    (h1 : star (Cstrategy.step · S) ge s1 t1 s2) (h2 : star (Cstrategy.step · S) ge s2 t2 s3)
    (ht : t = t1 ** t2) : star (Cstrategy.step · S) ge s1 t s3 :=
  star_trans _ _ _ _ h1 _ _ _ h2 ht

-- Lean: see `bs_left`.
private theorem bs_one {ge : genv} {S : ExtSpec} {s1 s2 : state} {t : Events.trace}
    (h : Cstrategy.step ge S s1 t s2) : star (Cstrategy.step · S) ge s1 t s2 :=
  star_one _ _ _ _ h

-- Lean: see `bs_left`.
private theorem ss {ge : genv} {S : ExtSpec} {s1 s2 : state} {t : Events.trace}
    (h : sstep ge S s1 t s2) : Cstrategy.step ge S s1 t s2 := Or.inr h

-- Lean: see `bs_left`.
private theorem es {ge : genv} {S : ExtSpec} {s1 s2 : state} {t : Events.trace}
    (h : estep ge S s1 t s2) : Cstrategy.step ge S s1 t s2 := Or.inl h

-- Lean: composition with a one-hole left context (Rocq: `eapply leftcontext_compose; eauto;
-- repeat constructor`).
private theorem lc {k1 k2 : kind} {C : expr → expr} {C1 : expr → expr} (hC : leftcontext k2 RV C)
    (h1 : leftcontext k1 k2 C1) : leftcontext k1 RV (fun x => C (C1 x)) :=
  leftcontext_compose _ _ _ hC _ _ h1

-- Lean: Rocq's `destruct a'` in the first case of `bigstep_to_steps`.
private theorem not_eval_match (a : expr) :
    (¬ ∃ v ty, a = Eval v ty) → match a with | Eval _ _ => False | _ => True := by
  intro h
  cases a <;> first | trivial | exact h ⟨_, _, rfl⟩

-- Lean: trace equations (Rocq: `traceEq`).
local macro "traceEq" : tactic => `(tactic| simp [Events.E0, Events.Eapp, List.append_assoc])

theorem bigstep_to_steps :
    (∀ e m a t m' v,
     eval_expression ge S e m a t m' v →
     ∀ f k,
     star (Cstrategy.step · S) ge (ExprState f a k e m) t (ExprState f (Eval v (typeof a)) k e m'))
    ∧ (∀ e m K a t m' a',
     eval_expr ge S e m K a t m' a' →
     ∀ C f k, leftcontext K RV C →
     simple a' = true ∧ typeof a' = typeof a ∧
     star (Cstrategy.step · S) ge (ExprState f (C a) k e m) t (ExprState f (C a') k e m'))
    ∧ (∀ e m al t m' al',
     eval_exprlist ge S e m al t m' al' →
     ∀ a1 al2 ty C f k, leftcontext RV RV C → simple a1 = true → simplelist al2 = true →
     simplelist al' = true ∧
     star (Cstrategy.step · S) ge (ExprState f (C (Ecall a1 (exprlist_app al2 al) ty)) k e m)
                t (ExprState f (C (Ecall a1 (exprlist_app al2 al') ty)) k e m'))
    ∧ (∀ e m s t m' out,
     exec_stmt ge S e m s t m' out →
     ∀ f k,
     ∃ S',
     star (Cstrategy.step · S) ge (State f s k e m) t S' ∧ outcome_state_match e m' f k out S')
    ∧ (∀ m fd args t m' res,
     eval_funcall ge S m fd args t m' res →
     ∀ k,
     is_call_cont k →
     star (Cstrategy.step · S) ge (Callstate fd args k m) t (Returnstate res k m')) := by
  refine bigstep_induction ge S _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  /- expression, general -/
  · intro e m a t m' a' v _ ih hv f k
    obtain ⟨_, B, D⟩ := ih (fun x => x) f k (.lctx_top RV)
    by_cases hval : ∃ v' ty', a' = Eval v' ty'
    · obtain ⟨v', ty', rfl⟩ := hval
      cases hv
      simp only [typeof] at B
      subst B
      exact D
    · have hm := not_eval_match a' hval
      exact bs_right D (es (estep.step_expr f a' k e m' v (typeof a) hv hm B.symm)) (by traceEq)
  /- val -/
  · intro e m v ty C f k _; exact ⟨rfl, rfl, star_refl _⟩
  /- var -/
  · intro e m x ty C f k _; exact ⟨rfl, rfl, star_refl _⟩
  /- field -/
  · intro e m a t m' a' fld ty _ ih C f k hC
    obtain ⟨A, _, D⟩ := ih (fun x => C (Efield x fld ty)) f k
      (lc hC (.lctx_field RV _ fld ty (.lctx_top RV)))
    exact ⟨by simpa [simple] using A, rfl, D⟩
  /- valof -/
  · intro e m a t m' a' ty hvol _ ih C f k hC
    obtain ⟨A, B, D⟩ := ih (fun x => C (Evalof x ty)) f k
      (lc hC (.lctx_rvalof LV _ ty (.lctx_top LV)))
    exact ⟨by simp [simple, A, B, hvol], rfl, D⟩
  /- valof volatile -/
  · intro e m a t1 m' a' ty b ofs bf t2 v hvol _ ih hl hd hty C f k hC
    obtain ⟨_, B, D⟩ := ih (fun x => C (Evalof x ty)) f k
      (lc hC (.lctx_rvalof LV _ ty (.lctx_top LV)))
    refine ⟨rfl, rfl, bs_right D (es (estep.step_rvalof_volatile f C a' ty k e m' b ofs bf t2 v
      hC hl (by rw [hty]; exact hd) (hty.trans B.symm) (by rw [hty]; exact hvol))) rfl⟩
  /- deref -/
  · intro e m a t m' a' ty _ ih C f k hC
    obtain ⟨A, _, D⟩ := ih (fun x => C (Ederef x ty)) f k
      (lc hC (.lctx_deref RV _ ty (.lctx_top RV)))
    exact ⟨by simpa [simple] using A, rfl, D⟩
  /- addrof -/
  · intro e m a t m' a' ty _ ih C f k hC
    obtain ⟨A, _, D⟩ := ih (fun x => C (Eaddrof x ty)) f k
      (lc hC (.lctx_addrof LV _ ty (.lctx_top LV)))
    exact ⟨by simpa [simple] using A, rfl, D⟩
  /- unop -/
  · intro e m a t m' a' op ty _ ih C f k hC
    obtain ⟨A, _, D⟩ := ih (fun x => C (Eunop op x ty)) f k
      (lc hC (.lctx_unop RV _ op ty (.lctx_top RV)))
    exact ⟨by simpa [simple] using A, rfl, D⟩
  /- binop -/
  · intro e m a1 t1 m' a1' a2 t2 m'' a2' op ty _ ih1 _ ih2 C f k hC
    obtain ⟨A, _, D⟩ := ih1 (fun x => C (Ebinop op x a2 ty)) f k
      (lc hC (.lctx_binop_left RV _ op a2 ty (.lctx_top RV)))
    obtain ⟨E, _, G⟩ := ih2 (fun x => C (Ebinop op a1' x ty)) f k
      (lc hC (.lctx_binop_right RV _ op a1' ty A (.lctx_top RV)))
    exact ⟨by simp [simple, A, E], rfl, bs_trans D G rfl⟩
  /- cast -/
  · intro e m a t m' a' ty _ ih C f k hC
    obtain ⟨A, _, D⟩ := ih (fun x => C (Ecast x ty)) f k
      (lc hC (.lctx_cast RV _ ty (.lctx_top RV)))
    exact ⟨by simpa [simple] using A, rfl, D⟩
  /- seqand true -/
  · intro e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v _ ih1 hv1 hb _ ih2 hv2 hc C f k hC
    obtain ⟨_, B, D⟩ := ih1 (fun x => C (Eseqand x a2 ty)) f k
      (lc hC (.lctx_seqand RV _ a2 ty (.lctx_top RV)))
    obtain ⟨_, F, G⟩ := ih2 (fun x => C (Eparen x type_bool ty)) f k
      (lc hC (.lctx_paren RV _ type_bool ty (.lctx_top RV)))
    refine ⟨rfl, rfl, bs_trans D (bs_left (es (estep.step_seqand_true f C a1' a2 ty k e m' v1
      hC hv1 (by rw [B]; exact hb)))
      (bs_right G (es (estep.step_paren f C a2' type_bool ty k e m'' v2 v hC hv2
        (by rw [F]; exact hc))) rfl) rfl) (by traceEq)⟩
  /- seqand false -/
  · intro e m a1 a2 ty t1 m' a1' v1 _ ih hv1 hb C f k hC
    obtain ⟨_, B, D⟩ := ih (fun x => C (Eseqand x a2 ty)) f k
      (lc hC (.lctx_seqand RV _ a2 ty (.lctx_top RV)))
    exact ⟨rfl, rfl, bs_right D (es (estep.step_seqand_false f C a1' a2 ty k e m' v1
      hC hv1 (by rw [B]; exact hb))) (by traceEq)⟩
  /- seqor false -/
  · intro e m a1 a2 ty t1 m' a1' v1 t2 m'' a2' v2 v _ ih1 hv1 hb _ ih2 hv2 hc C f k hC
    obtain ⟨_, B, D⟩ := ih1 (fun x => C (Eseqor x a2 ty)) f k
      (lc hC (.lctx_seqor RV _ a2 ty (.lctx_top RV)))
    obtain ⟨_, F, G⟩ := ih2 (fun x => C (Eparen x type_bool ty)) f k
      (lc hC (.lctx_paren RV _ type_bool ty (.lctx_top RV)))
    refine ⟨rfl, rfl, bs_trans D (bs_left (es (estep.step_seqor_false f C a1' a2 ty k e m' v1
      hC hv1 (by rw [B]; exact hb)))
      (bs_right G (es (estep.step_paren f C a2' type_bool ty k e m'' v2 v hC hv2
        (by rw [F]; exact hc))) rfl) rfl) (by traceEq)⟩
  /- seqor true -/
  · intro e m a1 a2 ty t1 m' a1' v1 _ ih hv1 hb C f k hC
    obtain ⟨_, B, D⟩ := ih (fun x => C (Eseqor x a2 ty)) f k
      (lc hC (.lctx_seqor RV _ a2 ty (.lctx_top RV)))
    exact ⟨rfl, rfl, bs_right D (es (estep.step_seqor_true f C a1' a2 ty k e m' v1
      hC hv1 (by rw [B]; exact hb))) (by traceEq)⟩
  /- condition -/
  · intro e m a1 a2 a3 ty t1 m' a1' v1 t2 m'' a' v' b v _ ih1 hv1 hb _ ih2 hv' hc C f k hC
    obtain ⟨_, B, D⟩ := ih1 (fun x => C (Econdition x a2 a3 ty)) f k
      (lc hC (.lctx_condition RV _ a2 a3 ty (.lctx_top RV)))
    obtain ⟨_, F, G⟩ := ih2 (fun x => C (Eparen x ty ty)) f k
      (lc hC (.lctx_paren RV _ ty ty (.lctx_top RV)))
    refine ⟨rfl, rfl, bs_trans D (bs_left (es (estep.step_condition f C a1' a2 a3 ty k e m' v1 b
      hC hv1 (by rw [B]; exact hb)))
      (bs_right G (es (estep.step_paren f C a' ty ty k e m'' v' v hC hv'
        (by rw [F]; exact hc))) rfl) rfl) (by traceEq)⟩
  /- sizeof -/
  · intro e m ty' ty C f k _; exact ⟨rfl, rfl, star_refl _⟩
  /- alignof -/
  · intro e m ty' ty C f k _; exact ⟨rfl, rfl, star_refl _⟩
  /- assign -/
  · intro e m l r ty t1 m1 l' t2 m2 r' b ofs bf v v1 v' t3 m3 _ ih1 _ ih2 hl hr hc ha hty
      C f k hC
    obtain ⟨A, B, D⟩ := ih1 (fun x => C (Eassign x r ty)) f k
      (lc hC (.lctx_assign_left LV _ r ty (.lctx_top LV)))
    obtain ⟨_, F, G⟩ := ih2 (fun x => C (Eassign l' x ty)) f k
      (lc hC (.lctx_assign_right RV _ l' ty A (.lctx_top RV)))
    refine ⟨rfl, rfl, bs_trans D (bs_right G (es (estep.step_assign f C l' r' ty k e m2 b ofs bf
      v v1 t3 m3 v' hC hl hr (by rw [F, B]; exact hc) (by rw [B]; exact ha) (hty.trans B.symm)))
      rfl) (by traceEq)⟩
  /- assignop -/
  · intro e m op l r tyres ty t1 m1 l' t2 m2 r' b ofs bf v1 v2 v3 v4 v' t3 t4 m3 _ ih1 _ ih2
      hl hd hr hop hc ha hty C f k hC
    obtain ⟨A, B, D⟩ := ih1 (fun x => C (Eassignop op x r tyres ty)) f k
      (lc hC (.lctx_assignop_left LV _ op r tyres ty (.lctx_top LV)))
    obtain ⟨_, F, G⟩ := ih2 (fun x => C (Eassignop op l' x tyres ty)) f k
      (lc hC (.lctx_assignop_right RV _ op l' tyres ty A (.lctx_top RV)))
    refine ⟨rfl, rfl, bs_trans D (bs_right G (es (estep.step_assignop f C op l' r' tyres ty k e m2
      b ofs bf v1 v2 v3 v4 t3 t4 m3 v' (t3 ** t4) hC hl (by rw [B]; exact hd) hr
      (by rw [B, F]; exact hop) (by rw [B]; exact hc) (by rw [B]; exact ha) (hty.trans B.symm)
      rfl)) rfl) (by traceEq)⟩
  /- postincr -/
  · intro e m id l ty t1 m1 l' b ofs bf v1 v2 v3 v' m2 t2 t3 _ ih hl hd hi hc ha hty C f k hC
    obtain ⟨_, B, D⟩ := ih (fun x => C (Epostincr id x ty)) f k
      (lc hC (.lctx_postincr LV _ id ty (.lctx_top LV)))
    refine ⟨rfl, rfl, bs_right D (es (estep.step_postincr f C id l' ty k e m1 b ofs bf v1 v2 v3
      t2 t3 m2 v' (t2 ** t3) hC hl hd hi hc ha (hty.trans B.symm) rfl)) (by traceEq)⟩
  /- comma -/
  · intro e m r1 r2 ty t1 m1 r1' v1 t2 m2 r2' _ ih1 hv1 _ ih2 hty C f k hC
    obtain ⟨_, _, D⟩ := ih1 (fun x => C (Ecomma x r2 ty)) f k
      (lc hC (.lctx_comma RV _ r2 ty (.lctx_top RV)))
    obtain ⟨E, F, G⟩ := ih2 C f k hC
    exact ⟨E, F.trans hty.symm, bs_trans D (bs_left (es (estep.step_comma f C r1' r2 ty k e m1 v1
      hC hv1 hty)) G rfl) (by traceEq)⟩
  /- call -/
  · intro e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3 m3 vres
      _ ih1 _ ih2 hvf hargs hcl hfind htyp _ ih3 C f k hC
    obtain ⟨A, B, D⟩ := ih1 (fun x => C (Ecall x rargs ty)) f k
      (lc hC (.lctx_call_left RV _ rargs ty (.lctx_top RV)))
    obtain ⟨_, F⟩ := ih2 rf' Enil ty C f k hC A rfl
    refine ⟨rfl, rfl, bs_trans D (bs_trans F (bs_left (es (estep.step_call f C rf' rargs' ty k e m2
      targs tres cconv vf vargs fd hC (by rw [B]; exact hcl) hvf hargs hfind htyp))
      (bs_right (ih3 (Kcall f e C ty k) trivial)
        (ss (sstep.step_returnstate vres f e C ty k m3)) rfl) rfl) rfl) (by traceEq)⟩
  /- nil -/
  · intro e m a1 al2 ty C f k _ _ _; exact ⟨rfl, star_refl _⟩
  /- cons -/
  · intro e m a1 al t1 m1 a1' t2 m2 al' _ ih1 _ ih2 a0 al2 ty C f k hC h0 hal2
    obtain ⟨A, _, D⟩ := ih1 (fun x => C (Ecall a0 (exprlist_app al2 (Econs x al)) ty)) f k
      (lc hC (.lctx_call_right RV _ a0 ty h0 (exprlist_app_leftcontext al2 al hal2)))
    obtain ⟨E, F⟩ := ih2 a0 (exprlist_app al2 (Econs a1' Enil)) ty C f k hC h0
      (by rw [exprlist_app_simple]; simp [simplelist, hal2, A])
    rw [exprlist_app_assoc, exprlist_app_assoc] at F
    exact ⟨by simp [simplelist, A, E], bs_trans D F rfl⟩
  /- skip -/
  · intro e m f k; exact ⟨_, star_refl _, .osm_normal⟩
  /- do -/
  · intro e m a t m' v _ ih f k
    exact ⟨_, bs_left (ss (sstep.step_do_1 f a k e m))
      (bs_right (ih f (Kdo k)) (ss (sstep.step_do_2 f v (typeof a) k e m')) rfl) (by traceEq),
      .osm_normal⟩
  /- sequence 2 -/
  · intro e m s1 s2 t1 m1 t2 m2 out _ ih1 _ ih2 f k
    obtain ⟨S1, A1, B1⟩ := ih1 f (Kseq s2 k)
    cases B1
    obtain ⟨S2, A2, B2⟩ := ih2 f k
    exact ⟨S2, bs_left (ss (sstep.step_seq f s1 s2 k e m))
      (bs_trans A1 (bs_left (ss (sstep.step_skip_seq f s2 k e m1)) A2 rfl) rfl) (by traceEq), B2⟩
  /- sequence 1 -/
  · intro e m s1 s2 t1 m1 out _ ih hne f k
    obtain ⟨S1, A1, B1⟩ := ih f (Kseq s2 k)
    have hs := bs_left (ss (sstep.step_seq f s1 s2 k e m)) A1 (show t1 = Events.E0 ** t1 by traceEq)
    cases B1 with
    | osm_normal => exact absurd rfl hne
    | osm_break =>
        exact ⟨_, bs_right hs (ss (sstep.step_break_seq f s2 k e m1)) (by traceEq), .osm_break⟩
    | osm_continue =>
        exact ⟨_, bs_right hs (ss (sstep.step_continue_seq f s2 k e m1)) (by traceEq),
          .osm_continue⟩
    | osm_return_none k' hk => exact ⟨_, hs, .osm_return_none k' hk⟩
    | osm_return_some v ty k' hk => exact ⟨_, hs, .osm_return_some v ty k' hk⟩
  /- ifthenelse -/
  · intro e m a s1 s2 t1 m1 v1 t2 m2 b out _ ih1 hb _ ih2 f k
    obtain ⟨S1, A1, B1⟩ := ih2 f k
    exact ⟨S1, bs_left (ss (sstep.step_ifthenelse_1 f a s1 s2 k e m))
      (bs_trans (ih1 f (Kifthenelse s1 s2 k))
        (bs_left (ss (sstep.step_ifthenelse_2 f v1 (typeof a) s1 s2 k e m1 b hb)) A1 rfl) rfl)
      (by traceEq), B1⟩
  /- return none -/
  · intro e m f k; exact ⟨_, star_refl _, .osm_return_none k rfl⟩
  /- return some -/
  · intro e m a t m' v _ ih f k
    exact ⟨_, bs_left (ss (sstep.step_return_1 f a k e m)) (ih f (Kreturn k)) (by traceEq),
      .osm_return_some v (typeof a) k rfl⟩
  /- break -/
  · intro e m f k; exact ⟨_, star_refl _, .osm_break⟩
  /- continue -/
  · intro e m f k; exact ⟨_, star_refl _, .osm_continue⟩
  /- while false -/
  · intro e m a s t m' v _ ih hb f k
    exact ⟨_, bs_left (ss (sstep.step_while f a s k e m))
      (bs_right (ih f (Kwhile1 a s k)) (ss (sstep.step_while_false f v (typeof a) a s k e m' hb))
        rfl) (by traceEq), .osm_normal⟩
  /- while stop -/
  · intro e m a s t1 m1 v t2 m2 out' out _ ih1 hb _ ih2 hbr f k
    obtain ⟨S1, A1, B1⟩ := ih2 f (Kwhile2 a s k)
    have hs := bs_left (ss (sstep.step_while f a s k e m))
      (bs_trans (ih1 f (Kwhile1 a s k))
        (bs_left (ss (sstep.step_while_true f v (typeof a) a s k e m1 hb)) A1 rfl) rfl)
      (show t1 ** t2 = Events.E0 ** (t1 ** (Events.E0 ** t2)) by traceEq)
    cases hbr with
    | Out_break_or_return_B =>
        cases B1
        exact ⟨_, bs_right hs (ss (sstep.step_break_while f a s k e m2)) (by traceEq), .osm_normal⟩
    | Out_break_or_return_R ov =>
        cases B1 with
        | osm_return_none k' hk => exact ⟨_, hs, .osm_return_none k' hk⟩
        | osm_return_some v ty k' hk => exact ⟨_, hs, .osm_return_some v ty k' hk⟩
  /- while loop -/
  · intro e m a s t1 m1 v t2 m2 out1 t3 m3 out _ ih1 hb _ ih2 hnc _ ih3 f k
    obtain ⟨S1, A1, B1⟩ := ih2 f (Kwhile2 a s k)
    obtain ⟨S2, A2, B2⟩ := ih3 f k
    have hstep : Cstrategy.step ge S S1 Events.E0 (State f (Swhile a s) k e m2) := by
      cases hnc <;> cases B1
      · exact ss (sstep.step_skip_or_continue_while f Sskip a s k e m2 (.inl rfl))
      · exact ss (sstep.step_skip_or_continue_while f Scontinue a s k e m2 (.inr rfl))
    exact ⟨S2, bs_left (ss (sstep.step_while f a s k e m))
      (bs_trans (ih1 f (Kwhile1 a s k))
        (bs_left (ss (sstep.step_while_true f v (typeof a) a s k e m1 hb))
          (bs_trans A1 (bs_left hstep A2 rfl) rfl) rfl) rfl) (by traceEq), B2⟩
  /- dowhile false -/
  · intro e m s a t1 m1 out1 t2 m2 v _ ih1 hnc _ ih2 hb f k
    obtain ⟨S1, A1, B1⟩ := ih1 f (Kdowhile1 a s k)
    have hstep : Cstrategy.step ge S S1 Events.E0 (ExprState f a (Kdowhile2 a s k) e m1) := by
      cases hnc <;> cases B1
      · exact ss (sstep.step_skip_or_continue_dowhile f Sskip a s k e m1 (.inl rfl))
      · exact ss (sstep.step_skip_or_continue_dowhile f Scontinue a s k e m1 (.inr rfl))
    exact ⟨_, bs_left (ss (sstep.step_dowhile f a s k e m))
      (bs_trans A1 (bs_left hstep (bs_right (ih2 f (Kdowhile2 a s k))
        (ss (sstep.step_dowhile_false f v (typeof a) a s k e m2 hb)) rfl) rfl) rfl) (by traceEq),
      .osm_normal⟩
  /- dowhile stop -/
  · intro e m s a t m1 out1 out _ ih hbr f k
    obtain ⟨S1, A1, B1⟩ := ih f (Kdowhile1 a s k)
    have hs := bs_left (ss (sstep.step_dowhile f a s k e m)) A1 (show t = Events.E0 ** t by traceEq)
    cases hbr with
    | Out_break_or_return_B =>
        cases B1
        exact ⟨_, bs_right hs (ss (sstep.step_break_dowhile f a s k e m1)) (by traceEq),
          .osm_normal⟩
    | Out_break_or_return_R ov =>
        cases B1 with
        | osm_return_none k' hk => exact ⟨_, hs, .osm_return_none k' hk⟩
        | osm_return_some v ty k' hk => exact ⟨_, hs, .osm_return_some v ty k' hk⟩
  /- dowhile loop -/
  · intro e m s a t1 m1 out1 t2 m2 v t3 m3 out _ ih1 hnc _ ih2 hb _ ih3 f k
    obtain ⟨S1, A1, B1⟩ := ih1 f (Kdowhile1 a s k)
    obtain ⟨S2, A2, B2⟩ := ih3 f k
    have hstep : Cstrategy.step ge S S1 Events.E0 (ExprState f a (Kdowhile2 a s k) e m1) := by
      cases hnc <;> cases B1
      · exact ss (sstep.step_skip_or_continue_dowhile f Sskip a s k e m1 (.inl rfl))
      · exact ss (sstep.step_skip_or_continue_dowhile f Scontinue a s k e m1 (.inr rfl))
    exact ⟨S2, bs_left (ss (sstep.step_dowhile f a s k e m))
      (bs_trans A1 (bs_left hstep (bs_trans (ih2 f (Kdowhile2 a s k))
        (bs_left (ss (sstep.step_dowhile_true f v (typeof a) a s k e m2 hb)) A2 rfl) rfl) rfl)
        rfl) (by traceEq), B2⟩
  /- for start -/
  · intro e m s a1 a2 a3 out m1 m2 t1 t2 h1 ih1 _ ih2 f k
    by_cases ha1 : a1 = Sskip
    · subst ha1
      cases h1
      simpa using ih2 f k
    · obtain ⟨S1, A1, B1⟩ := ih1 f (Kseq (Sfor Sskip a2 a3 s) k)
      cases B1
      obtain ⟨S2, A2, B2⟩ := ih2 f k
      exact ⟨S2, bs_left (ss (sstep.step_for_start f a1 a2 a3 s k e m ha1))
        (bs_trans A1 (bs_left (ss (sstep.step_skip_seq f (Sfor Sskip a2 a3 s) k e m1)) A2 rfl)
          rfl) (by traceEq), B2⟩
  /- for false -/
  · intro e m s a2 a3 t m' v _ ih hb f k
    exact ⟨_, bs_left (ss (sstep.step_for f a2 a3 s k e m))
      (bs_right (ih f (Kfor2 a2 a3 s k)) (ss (sstep.step_for_false f v (typeof a2) a2 a3 s k e m' hb))
        rfl) (by traceEq), .osm_normal⟩
  /- for stop -/
  · intro e m s a2 a3 t1 m1 v t2 m2 out1 out _ ih1 hb _ ih2 hbr f k
    obtain ⟨S1, A1, B1⟩ := ih2 f (Kfor3 a2 a3 s k)
    have hs := bs_left (ss (sstep.step_for f a2 a3 s k e m))
      (bs_trans (ih1 f (Kfor2 a2 a3 s k))
        (bs_left (ss (sstep.step_for_true f v (typeof a2) a2 a3 s k e m1 hb)) A1 rfl) rfl)
      (show t1 ** t2 = Events.E0 ** (t1 ** (Events.E0 ** t2)) by traceEq)
    cases hbr with
    | Out_break_or_return_B =>
        cases B1
        exact ⟨_, bs_right hs (ss (sstep.step_break_for3 f a2 a3 s k e m2)) (by traceEq),
          .osm_normal⟩
    | Out_break_or_return_R ov =>
        cases B1 with
        | osm_return_none k' hk => exact ⟨_, hs, .osm_return_none k' hk⟩
        | osm_return_some v ty k' hk => exact ⟨_, hs, .osm_return_some v ty k' hk⟩
  /- for loop -/
  · intro e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 m4 out _ ih1 hb _ ih2 hnc _ ih3 _ ih4 f k
    obtain ⟨S1, A1, B1⟩ := ih2 f (Kfor3 a2 a3 s k)
    obtain ⟨S2, A2, B2⟩ := ih3 f (Kfor4 a2 a3 s k)
    cases B2
    obtain ⟨S3, A3, B3⟩ := ih4 f k
    have hstep : Cstrategy.step ge S S1 Events.E0 (State f a3 (Kfor4 a2 a3 s k) e m2) := by
      cases hnc <;> cases B1
      · exact ss (sstep.step_skip_or_continue_for3 f Sskip a2 a3 s k e m2 (.inl rfl))
      · exact ss (sstep.step_skip_or_continue_for3 f Scontinue a2 a3 s k e m2 (.inr rfl))
    exact ⟨S3, bs_left (ss (sstep.step_for f a2 a3 s k e m))
      (bs_trans (ih1 f (Kfor2 a2 a3 s k))
        (bs_left (ss (sstep.step_for_true f v (typeof a2) a2 a3 s k e m1 hb))
          (bs_trans A1 (bs_left hstep (bs_trans A2
            (bs_left (ss (sstep.step_skip_for4 f a2 a3 s k e m3)) A3 rfl) rfl) rfl) rfl) rfl) rfl)
      (by traceEq), B3⟩
  /- switch -/
  · intro e m a sl t1 m1 v n t2 m2 out _ ih1 hsw _ ih2 f k
    obtain ⟨S1, A1, B1⟩ := ih2 f (Kswitch2 k)
    have hs := bs_left (ss (sstep.step_switch f a sl k e m))
      (bs_trans (ih1 f (Kswitch1 sl k))
        (bs_left (ss (sstep.step_expr_switch f (typeof a) sl k e m1 v n hsw)) A1 rfl) rfl)
      (show t1 ** t2 = Events.E0 ** (t1 ** (Events.E0 ** t2)) by traceEq)
    cases B1 with
    | osm_normal =>
        exact ⟨_, bs_right hs (ss (sstep.step_skip_break_switch f Sskip k e m2 (.inl rfl)))
          (by traceEq), .osm_normal⟩
    | osm_break =>
        exact ⟨_, bs_right hs (ss (sstep.step_skip_break_switch f Sbreak k e m2 (.inr rfl)))
          (by traceEq), .osm_normal⟩
    | osm_continue =>
        exact ⟨_, bs_right hs (ss (sstep.step_continue_switch f k e m2)) (by traceEq),
          .osm_continue⟩
    | osm_return_none k' hk => exact ⟨_, hs, .osm_return_none k' hk⟩
    | osm_return_some v ty k' hk => exact ⟨_, hs, .osm_return_some v ty k' hk⟩
  /- call internal -/
  · intro m f vargs t e m1 m2 m3 out vres m4 hnr ha hb _ ih hres hfree k hk
    obtain ⟨S1, A1, B1⟩ := ih f k
    have hentry := ss (S := S) (sstep.step_internal_function f vargs k m e m1 m2 hnr ha hb)
    cases B1 with
    | osm_normal =>
        have hv : vres = .Vundef := by
          cases hr : f.fn_return <;> simp [outcome_result_value, hr] at hres <;> exact hres
        subst hv
        exact bs_left hentry (bs_right A1 (ss (sstep.step_skip_call f k e m3 m4 hk hfree)) rfl)
          (by traceEq)
    | osm_break => simp [outcome_result_value] at hres
    | osm_continue => simp [outcome_result_value] at hres
    | osm_return_none k' hk' =>
        have hv : vres = .Vundef := by
          cases hr : f.fn_return <;> simp [outcome_result_value, hr] at hres <;> exact hres
        subst hv
        have hstep := ss (sstep.step_return_0 (ge := ge) (S := S) f k' e m3 m4 hfree)
        rw [hk', is_call_cont_call_cont k hk] at hstep
        exact bs_left hentry (bs_right A1 hstep rfl) (by traceEq)
    | osm_return_some v ty k' hk' =>
        have hres' : sem_cast v ty f.fn_return m3 = some vres := hres.2
        have hstep := ss (sstep.step_return_2 (ge := ge) (S := S) f v ty k' e m3 vres m4 hres' hfree)
        rw [hk', is_call_cont_call_cont k hk] at hstep
        exact bs_left hentry (bs_right A1 hstep rfl) (by traceEq)
  /- call external -/
  · intro m ef targs tres cconv vargs t vres m' hext k _
    exact bs_one (ss (sstep.step_external_function ef targs tres cconv vargs k m vres t m' hext))

theorem eval_expression_to_steps :
    ∀ e m a t m' v,
    eval_expression ge S e m a t m' v →
    ∀ f k,
    star (Cstrategy.step · S) ge (ExprState f a k e m) t (ExprState f (Eval v (typeof a)) k e m') :=
  (bigstep_to_steps ge S).1

theorem eval_expr_to_steps :
    ∀ e m K a t m' a',
    eval_expr ge S e m K a t m' a' →
    ∀ C f k, leftcontext K RV C →
    simple a' = true ∧ typeof a' = typeof a ∧
    star (Cstrategy.step · S) ge (ExprState f (C a) k e m) t (ExprState f (C a') k e m') :=
  (bigstep_to_steps ge S).2.1

theorem eval_exprlist_to_steps :
    ∀ e m al t m' al',
    eval_exprlist ge S e m al t m' al' →
    ∀ a1 al2 ty C f k, leftcontext RV RV C → simple a1 = true → simplelist al2 = true →
    simplelist al' = true ∧
    star (Cstrategy.step · S) ge (ExprState f (C (Ecall a1 (exprlist_app al2 al) ty)) k e m)
               t (ExprState f (C (Ecall a1 (exprlist_app al2 al') ty)) k e m') :=
  (bigstep_to_steps ge S).2.2.1

theorem exec_stmt_to_steps :
    ∀ e m s t m' out,
    exec_stmt ge S e m s t m' out →
    ∀ f k,
    ∃ S',
    star (Cstrategy.step · S) ge (State f s k e m) t S' ∧ outcome_state_match e m' f k out S' :=
  (bigstep_to_steps ge S).2.2.2.1

theorem eval_funcall_to_steps :
    ∀ m fd args t m' res,
    eval_funcall ge S m fd args t m' res →
    ∀ k,
    is_call_cont k →
    star (Cstrategy.step · S) ge (Callstate fd args k m) t (Returnstate res k m') :=
  (bigstep_to_steps ge S).2.2.2.2

mutual

def esize (a : expr) : Nat :=
  match a with
  | Eloc _ _ _ _ => 1
  | Evar _ _ => 1
  | Ederef r1 _ => Nat.succ (esize r1)
  | Efield l1 _ _ => Nat.succ (esize l1)
  | Eval _ _ => 0
  | Evalof l1 _ => Nat.succ (esize l1)
  | Eaddrof l1 _ => Nat.succ (esize l1)
  | Eunop _ r1 _ => Nat.succ (esize r1)
  | Ebinop _ r1 r2 _ => Nat.succ (esize r1 + esize r2)
  | Ecast r1 _ => Nat.succ (esize r1)
  | Eseqand r1 _ _ => Nat.succ (esize r1)
  | Eseqor r1 _ _ => Nat.succ (esize r1)
  | Econdition r1 _ _ _ => Nat.succ (esize r1)
  | Esizeof _ _ => 1
  | Ealignof _ _ => 1
  | Eassign l1 r2 _ => Nat.succ (esize l1 + esize r2)
  | Eassignop _ l1 r2 _ _ => Nat.succ (esize l1 + esize r2)
  | Epostincr _ l1 _ => Nat.succ (esize l1)
  | Ecomma r1 r2 _ => Nat.succ (esize r1 + esize r2)
  | Ecall r1 rl2 _ => Nat.succ (esize r1 + esizelist rl2)
  | Ebuiltin _ _ rl _ => Nat.succ (esizelist rl)
  | Eparen r1 _ _ => Nat.succ (esize r1)

def esizelist (el : exprlist) : Nat :=
  match el with
  | Enil => 0
  | Econs r1 rl2 => Nat.succ (esize r1 + esizelist rl2)

end

mutual

theorem leftcontext_size :
    ∀ from_ to C,
    leftcontext from_ to C →
    ∀ e1 e2,
    esize e1 < esize e2 →
    esize (C e1) < esize (C e2) := by
  intro from_ to C h
  induction h using leftcontext.rec
    (motive_2 := fun C _ => ∀ e1 e2, esize e1 < esize e2 → esizelist (C e1) < esizelist (C e2)) <;>
    (try intro e1 e2 hlt) <;> simp only [esize, esizelist] <;>
    first
      | assumption
      | (have := ‹∀ (e1 e2 : expr), esize e1 < esize e2 → _› _ _ ‹esize _ < esize _›; omega)

theorem leftcontextlist_size :
    ∀ from_ C,
    leftcontextlist from_ C →
    ∀ e1 e2,
    esize e1 < esize e2 →
    esizelist (C e1) < esizelist (C e2) := by
  intro from_ C h
  induction h using leftcontextlist.rec
    (motive_1 := fun to C _ => ∀ e1 e2, esize e1 < esize e2 → esize (C e1) < esize (C e2)) <;>
    (try intro e1 e2 hlt) <;> simp only [esize, esizelist] <;>
    first
      | assumption
      | (have := ‹∀ (e1 e2 : expr), esize e1 < esize e2 → _› _ _ ‹esize _ < esize _›; omega)

end

-- Lean: coinduction principle of `forever_N` (Rocq: `cofix`), from its definition as a greatest
-- fixed point (`common/Smallstep` provides none for `forever_N`).
private theorem forever_N_coind {genv state A : Type} {step : genv → state → Events.trace → state → Prop}
    {order : A → A → Prop} {ge : genv} (R : A → state → Events.traceinf → Prop)
    (hR : ∀ a s T, R a s T →
      (∃ t s2 a2 T2, star step ge s t s2 ∧ order a2 a ∧ R a2 s2 T2 ∧ T = t *** T2) ∨
      (∃ t s2 a2 T2, plus step ge s t s2 ∧ R a2 s2 T2 ∧ T = t *** T2)) :
    ∀ a s T, R a s T → forever_N step order ge a s T := by
  intro a s T h
  refine ⟨fun p => R p.1 p.2.1 p.2.2, h, ?_⟩
  rintro ⟨a1, s1, T1⟩ hr
  exact hR a1 s1 T1 hr

-- Lean: the four coinductive hypotheses `COF`, `COS`, `COE`, `COEL` of Rocq's proof of
-- `evalinf_funcall_steps`, as one relation for `forever_N_coind`.
private def fsR (ge : genv) (S : ExtSpec) (a : Nat) (s : state) (T : Events.traceinf) : Prop :=
  (a = 0 ∧ ∃ m fd args k, s = Callstate fd args k m ∧ evalinf_funcall ge S m fd args T)
  ∨ (a = 0 ∧ ∃ e m st f k, s = State f st k e m ∧ execinf_stmt ge S e m st T)
  ∨ (∃ e m K x C f k, a = esize x ∧ s = ExprState f (C x) k e m ∧ evalinf_expr ge S e m K x T
      ∧ leftcontext K RV C)
  ∨ (∃ e m x C f k a1 al ty, a = esizelist x ∧
      s = ExprState f (C (Ecall a1 (exprlist_app al x) ty)) k e m ∧
      evalinf_exprlist ge S e m x T ∧ leftcontext RV RV C ∧ simple a1 = true ∧
      simplelist al = true)

-- Lean: the post-condition of `forever_N_coind` for `fsR`.
private abbrev fsPost (ge : genv) (S : ExtSpec) (a : Nat) (s : state) (T : Events.traceinf) : Prop :=
  (∃ t s2 a2 T2, star (Cstrategy.step · S) ge s t s2 ∧ a2 < a ∧ fsR ge S a2 s2 T2 ∧ T = t *** T2) ∨
  (∃ t s2 a2 T2, plus (Cstrategy.step · S) ge s t s2 ∧ fsR ge S a2 s2 T2 ∧ T = t *** T2)

-- Lean: introduction of `fsPost` (Rocq: `forever_N_star`).
private theorem fs_star {ge : genv} {S : ExtSpec} {a1 a2 : Nat} {s1 s2 : state} {t : Events.trace}
    {T1 T2 : Events.traceinf} (h1 : star (Cstrategy.step · S) ge s1 t s2) (h2 : a2 < a1)
    (h3 : fsR ge S a2 s2 T2) (h4 : T1 = t *** T2) : fsPost ge S a1 s1 T1 :=
  .inl ⟨t, s2, a2, T2, h1, h2, h3, h4⟩

-- Lean: introduction of `fsPost` (Rocq: `forever_N_plus`).
private theorem fs_plus {ge : genv} {S : ExtSpec} {a1 a2 : Nat} {s1 s2 : state} {t : Events.trace}
    {T1 T2 : Events.traceinf} (h1 : plus (Cstrategy.step · S) ge s1 t s2)
    (h3 : fsR ge S a2 s2 T2) (h4 : T1 = t *** T2) : fsPost ge S a1 s1 T1 :=
  .inr ⟨t, s2, a2, T2, h1, h3, h4⟩

-- Lean: membership in `fsR` (Rocq: the uses of `COF`, `COS`, `COE`, `COEL`).
private theorem fsR_F {ge : genv} {S : ExtSpec} {m : Mem.mem} {fd : fundef} {args : List val}
    {k : cont} {T : Events.traceinf} (h : evalinf_funcall ge S m fd args T) :
    fsR ge S 0 (Callstate fd args k m) T :=
  .inl ⟨rfl, m, fd, args, k, rfl, h⟩

-- Lean: see `fsR_F`.
private theorem fsR_S {ge : genv} {S : ExtSpec} {e : env} {m : Mem.mem} {s : statement}
    {f : function} {k : cont} {T : Events.traceinf} (h : execinf_stmt ge S e m s T) :
    fsR ge S 0 (State f s k e m) T :=
  .inr (.inl ⟨rfl, e, m, s, f, k, rfl, h⟩)

-- Lean: see `fsR_F`.
private theorem fsR_E {ge : genv} {S : ExtSpec} {e : env} {m : Mem.mem} {K : kind} {a : expr}
    {C : expr → expr} {f : function} {k : cont} {T : Events.traceinf}
    (h : evalinf_expr ge S e m K a T) (hC : leftcontext K RV C) :
    fsR ge S (esize a) (ExprState f (C a) k e m) T :=
  .inr (.inr (.inl ⟨e, m, K, a, C, f, k, rfl, rfl, h, hC⟩))

-- Lean: see `fsR_F`.
private theorem fsR_L {ge : genv} {S : ExtSpec} {e : env} {m : Mem.mem} {x : exprlist}
    {C : expr → expr} {f : function} {k : cont} {a1 : expr} {al : exprlist} {ty : type}
    {T : Events.traceinf} {s : state} (hs : s = ExprState f (C (Ecall a1 (exprlist_app al x) ty)) k e m)
    (h : evalinf_exprlist ge S e m x T) (hC : leftcontext RV RV C) (h1 : simple a1 = true)
    (h2 : simplelist al = true) :
    fsR ge S (esizelist x) s T :=
  .inr (.inr (.inr ⟨e, m, x, C, f, k, a1, al, ty, rfl, hs, h, hC, h1, h2⟩))

-- Lean: trace equations over infinite traces (Rocq: `traceEq`).
local macro "traceEq" : tactic =>
  `(tactic| simp [Events.E0, Events.Eapp, Events.Eappinf_assoc, List.append_assoc])

theorem evalinf_funcall_steps :
    ∀ m fd args t k,
    evalinf_funcall ge S m fd args t →
    forever_N (Cstrategy.step · S) Nat.lt ge 0 (Callstate fd args k m) t := by
  intro m fd args t k h
  refine forever_N_coind (fsR ge S) ?_ 0 _ t (fsR_F h)
  intro a s T hR
  show fsPost ge S a s T
  rcases hR with ⟨rfl, m, fd, args, k, rfl, h⟩ | ⟨rfl, e, m, st, f, k, rfl, h⟩ |
    ⟨e, m, K, x, C, f, k, rfl, rfl, h, hC⟩ | ⟨e, m, x, C, f, k, a1, al, ty, rfl, rfl, h, hC, h1, hal⟩
  /- funcalls -/
  · cases GreatestFixedPoint.unfold (evalinf_gen_mono ge S) h with
    | evalinf_funcall_internal m f vargs t e m1 m2 hnr ha hb hs =>
      exact fs_plus (plus_one _ _ _ _ (ss (sstep.step_internal_function f _ k m e m1 m2 hnr ha hb)))
        (fsR_S hs) (by traceEq)
  /- statements -/
  · cases GreatestFixedPoint.unfold (evalinf_gen_mono ge S) h with
    | execinf_Sdo e m a t h1 =>
      exact fs_plus (plus_one _ _ _ _ (ss (sstep.step_do_1 f a k e m)))
        (fsR_E (C := fun x => x) h1 (.lctx_top RV)) (by traceEq)
    | execinf_Sseq_1 e m s1 s2 t1 h1 =>
      exact fs_plus (plus_one _ _ _ _ (ss (sstep.step_seq f s1 s2 k e m))) (fsR_S h1) (by traceEq)
    | execinf_Sseq_2 e m s1 s2 t1 m1 t2 h1 h2 =>
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps ge S _ _ _ _ _ _ h1 f (Kseq s2 k)
      cases B1
      exact fs_plus (plus_left (ss (sstep.step_seq f s1 s2 k e m))
        (bs_right A1 (ss (sstep.step_skip_seq f s2 k e m1)) rfl) rfl) (fsR_S h2) (by traceEq)
    | execinf_Sifthenelse_test e m a s1 s2 t1 h1 =>
      exact fs_plus (plus_one _ _ _ _ (ss (sstep.step_ifthenelse_1 f a s1 s2 k e m)))
        (fsR_E (C := fun x => x) h1 (.lctx_top RV)) (by traceEq)
    | execinf_Sifthenelse e m a s1 s2 t1 m1 v1 t2 b h1 hb h2 =>
      exact fs_plus (plus_left (ss (sstep.step_ifthenelse_1 f a s1 s2 k e m))
        (bs_right (eval_expression_to_steps ge S _ _ _ _ _ _ h1 f (Kifthenelse s1 s2 k))
          (ss (sstep.step_ifthenelse_2 f v1 (typeof a) s1 s2 k e m1 b hb)) rfl) rfl)
        (fsR_S h2) (by traceEq)
    | execinf_Sreturn_some e m a t h1 =>
      exact fs_plus (plus_one _ _ _ _ (ss (sstep.step_return_1 f a k e m)))
        (fsR_E (C := fun x => x) h1 (.lctx_top RV)) (by traceEq)
    | execinf_Swhile_test e m a s t1 h1 =>
      exact fs_plus (plus_one _ _ _ _ (ss (sstep.step_while f a s k e m)))
        (fsR_E (C := fun x => x) h1 (.lctx_top RV)) (by traceEq)
    | execinf_Swhile_body e m a s t1 m1 v t2 h1 hb h2 =>
      exact fs_plus (plus_left (ss (sstep.step_while f a s k e m))
        (bs_right (eval_expression_to_steps ge S _ _ _ _ _ _ h1 f (Kwhile1 a s k))
          (ss (sstep.step_while_true f v (typeof a) a s k e m1 hb)) rfl) rfl)
        (fsR_S h2) (by traceEq)
    | execinf_Swhile_loop e m a s t1 m1 v t2 m2 out1 t3 h1 hb h2 hnc h3 =>
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps ge S _ _ _ _ _ _ h2 f (Kwhile2 a s k)
      have hstep : Cstrategy.step ge S S1 Events.E0 (State f (Swhile a s) k e m2) := by
        cases hnc <;> cases B1
        · exact ss (sstep.step_skip_or_continue_while f Sskip a s k e m2 (.inl rfl))
        · exact ss (sstep.step_skip_or_continue_while f Scontinue a s k e m2 (.inr rfl))
      exact fs_plus (plus_left (ss (sstep.step_while f a s k e m))
        (bs_trans (eval_expression_to_steps ge S _ _ _ _ _ _ h1 f (Kwhile1 a s k))
          (bs_left (ss (sstep.step_while_true f v (typeof a) a s k e m1 hb))
            (bs_right A1 hstep rfl) rfl) rfl) rfl)
        (fsR_S h3) (by traceEq)
    | execinf_Sdowhile_body e m s a t1 h1 =>
      exact fs_plus (plus_one _ _ _ _ (ss (sstep.step_dowhile f a s k e m))) (fsR_S h1)
        (by traceEq)
    | execinf_Sdowhile_test e m s a t1 m1 out1 t2 h1 hnc h2 =>
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps ge S _ _ _ _ _ _ h1 f (Kdowhile1 a s k)
      have hstep : Cstrategy.step ge S S1 Events.E0 (ExprState f a (Kdowhile2 a s k) e m1) := by
        cases hnc <;> cases B1
        · exact ss (sstep.step_skip_or_continue_dowhile f Sskip a s k e m1 (.inl rfl))
        · exact ss (sstep.step_skip_or_continue_dowhile f Scontinue a s k e m1 (.inr rfl))
      exact fs_plus (plus_left (ss (sstep.step_dowhile f a s k e m)) (bs_right A1 hstep rfl) rfl)
        (fsR_E (C := fun x => x) h2 (.lctx_top RV)) (by traceEq)
    | execinf_Sdowhile_loop e m s a t1 m1 out1 t2 m2 v t3 h1 hnc h2 hb h3 =>
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps ge S _ _ _ _ _ _ h1 f (Kdowhile1 a s k)
      have hstep : Cstrategy.step ge S S1 Events.E0 (ExprState f a (Kdowhile2 a s k) e m1) := by
        cases hnc <;> cases B1
        · exact ss (sstep.step_skip_or_continue_dowhile f Sskip a s k e m1 (.inl rfl))
        · exact ss (sstep.step_skip_or_continue_dowhile f Scontinue a s k e m1 (.inr rfl))
      exact fs_plus (plus_left (ss (sstep.step_dowhile f a s k e m))
        (bs_trans A1 (bs_left hstep
          (bs_right (eval_expression_to_steps ge S _ _ _ _ _ _ h2 f (Kdowhile2 a s k))
            (ss (sstep.step_dowhile_true f v (typeof a) a s k e m2 hb)) rfl) rfl) rfl) rfl)
        (fsR_S h3) (by traceEq)
    | execinf_Sfor_start_1 e m s a1 a2 a3 t1 h1 =>
      have ha1 : a1 ≠ Sskip := by
        intro heq; subst heq
        cases GreatestFixedPoint.unfold (evalinf_gen_mono ge S) h1
      exact fs_plus (plus_one _ _ _ _ (ss (sstep.step_for_start f a1 a2 a3 s k e m ha1)))
        (fsR_S h1) (by traceEq)
    | execinf_Sfor_start_2 e m s a1 a2 a3 m1 t1 t2 h1 ha1 h2 =>
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps ge S _ _ _ _ _ _ h1 f (Kseq (Sfor Sskip a2 a3 s) k)
      cases B1
      exact fs_plus (plus_left (ss (sstep.step_for_start f a1 a2 a3 s k e m ha1))
        (bs_right A1 (ss (sstep.step_skip_seq f (Sfor Sskip a2 a3 s) k e m1)) rfl) rfl)
        (fsR_S h2) (by traceEq)
    | execinf_Sfor_test e m s a2 a3 t h1 =>
      exact fs_plus (plus_one _ _ _ _ (ss (sstep.step_for f a2 a3 s k e m)))
        (fsR_E (C := fun x => x) h1 (.lctx_top RV)) (by traceEq)
    | execinf_Sfor_body e m s a2 a3 t1 m1 v t2 h1 hb h2 =>
      exact fs_plus (plus_left (ss (sstep.step_for f a2 a3 s k e m))
        (bs_right (eval_expression_to_steps ge S _ _ _ _ _ _ h1 f (Kfor2 a2 a3 s k))
          (ss (sstep.step_for_true f v (typeof a2) a2 a3 s k e m1 hb)) rfl) rfl)
        (fsR_S h2) (by traceEq)
    | execinf_Sfor_next e m s a2 a3 t1 m1 v t2 m2 out1 t3 h1 hb h2 hnc h3 =>
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps ge S _ _ _ _ _ _ h2 f (Kfor3 a2 a3 s k)
      have hstep : Cstrategy.step ge S S1 Events.E0 (State f a3 (Kfor4 a2 a3 s k) e m2) := by
        cases hnc <;> cases B1
        · exact ss (sstep.step_skip_or_continue_for3 f Sskip a2 a3 s k e m2 (.inl rfl))
        · exact ss (sstep.step_skip_or_continue_for3 f Scontinue a2 a3 s k e m2 (.inr rfl))
      exact fs_plus (plus_left (ss (sstep.step_for f a2 a3 s k e m))
        (bs_trans (eval_expression_to_steps ge S _ _ _ _ _ _ h1 f (Kfor2 a2 a3 s k))
          (bs_left (ss (sstep.step_for_true f v (typeof a2) a2 a3 s k e m1 hb))
            (bs_right A1 hstep rfl) rfl) rfl) rfl)
        (fsR_S h3) (by traceEq)
    | execinf_Sfor_loop e m s a2 a3 t1 m1 v t2 m2 out1 t3 m3 t4 h1 hb h2 hnc h3 h4 =>
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps ge S _ _ _ _ _ _ h2 f (Kfor3 a2 a3 s k)
      obtain ⟨S2, A2, B2⟩ := exec_stmt_to_steps ge S _ _ _ _ _ _ h3 f (Kfor4 a2 a3 s k)
      cases B2
      have hstep : Cstrategy.step ge S S1 Events.E0 (State f a3 (Kfor4 a2 a3 s k) e m2) := by
        cases hnc <;> cases B1
        · exact ss (sstep.step_skip_or_continue_for3 f Sskip a2 a3 s k e m2 (.inl rfl))
        · exact ss (sstep.step_skip_or_continue_for3 f Scontinue a2 a3 s k e m2 (.inr rfl))
      exact fs_plus (plus_left (ss (sstep.step_for f a2 a3 s k e m))
        (bs_trans (eval_expression_to_steps ge S _ _ _ _ _ _ h1 f (Kfor2 a2 a3 s k))
          (bs_left (ss (sstep.step_for_true f v (typeof a2) a2 a3 s k e m1 hb))
            (bs_trans A1 (bs_left hstep
              (bs_right A2 (ss (sstep.step_skip_for4 f a2 a3 s k e m3)) rfl) rfl) rfl) rfl) rfl) rfl)
        (fsR_S h4) (by traceEq)
    | execinf_Sswitch_expr e m a sl t1 h1 =>
      exact fs_plus (plus_one _ _ _ _ (ss (sstep.step_switch f a sl k e m)))
        (fsR_E (C := fun x => x) h1 (.lctx_top RV)) (by traceEq)
    | execinf_Sswitch_body e m a sl t1 m1 v n t2 h1 hsw h2 =>
      exact fs_plus (plus_left (ss (sstep.step_switch f a sl k e m))
        (bs_right (eval_expression_to_steps ge S _ _ _ _ _ _ h1 f (Kswitch1 sl k))
          (ss (sstep.step_expr_switch f (typeof a) sl k e m1 v n hsw)) rfl) rfl)
        (fsR_S h2) (by traceEq)
  /- expressions -/
  · cases GreatestFixedPoint.unfold (evalinf_gen_mono ge S) h with
    | evalinf_field e m a t fld ty h1 =>
      exact fs_star (star_refl _) (by simp [esize])
        (fsR_E (C := fun x => C (Efield x fld ty)) h1 (lc hC (.lctx_field RV _ fld ty (.lctx_top RV))))
        (by traceEq)
    | evalinf_valof e m a t ty h1 =>
      exact fs_star (star_refl _) (by simp [esize])
        (fsR_E (C := fun x => C (Evalof x ty)) h1 (lc hC (.lctx_rvalof LV _ ty (.lctx_top LV))))
        (by traceEq)
    | evalinf_deref e m a t ty h1 =>
      exact fs_star (star_refl _) (by simp [esize])
        (fsR_E (C := fun x => C (Ederef x ty)) h1 (lc hC (.lctx_deref RV _ ty (.lctx_top RV))))
        (by traceEq)
    | evalinf_addrof e m a t ty h1 =>
      exact fs_star (star_refl _) (by simp [esize])
        (fsR_E (C := fun x => C (Eaddrof x ty)) h1 (lc hC (.lctx_addrof LV _ ty (.lctx_top LV))))
        (by traceEq)
    | evalinf_unop e m a t op ty h1 =>
      exact fs_star (star_refl _) (by simp [esize])
        (fsR_E (C := fun x => C (Eunop op x ty)) h1 (lc hC (.lctx_unop RV _ op ty (.lctx_top RV))))
        (by traceEq)
    | evalinf_binop_left e m a1 t1 a2 op ty h1 =>
      exact fs_star (star_refl _) (by simp [esize]; omega)
        (fsR_E (C := fun x => C (Ebinop op x a2 ty)) h1
          (lc hC (.lctx_binop_left RV _ op a2 ty (.lctx_top RV)))) (by traceEq)
    | evalinf_binop_right e m a1 t1 m' a1' a2 t2 op ty h1 h2 =>
      obtain ⟨P, _, R⟩ := eval_expr_to_steps ge S _ _ _ _ _ _ _ h1 (fun x => C (Ebinop op x a2 ty)) f k
        (lc hC (.lctx_binop_left RV _ op a2 ty (.lctx_top RV)))
      exact fs_star R (by simp [esize]; omega)
        (fsR_E (C := fun x => C (Ebinop op a1' x ty)) h2
          (lc hC (.lctx_binop_right RV _ op a1' ty P (.lctx_top RV)))) (by traceEq)
    | evalinf_cast e m a t ty h1 =>
      exact fs_star (star_refl _) (by simp [esize])
        (fsR_E (C := fun x => C (Ecast x ty)) h1 (lc hC (.lctx_cast RV _ ty (.lctx_top RV))))
        (by traceEq)
    | evalinf_seqand e m a1 a2 ty t1 h1 =>
      exact fs_star (star_refl _) (by simp [esize])
        (fsR_E (C := fun x => C (Eseqand x a2 ty)) h1
          (lc hC (.lctx_seqand RV _ a2 ty (.lctx_top RV)))) (by traceEq)
    | evalinf_seqand_2 e m a1 a2 ty t1 m' a1' v1 t2 h1 hv1 hb h2 =>
      obtain ⟨_, Q, R⟩ := eval_expr_to_steps ge S _ _ _ _ _ _ _ h1 (fun x => C (Eseqand x a2 ty)) f k
        (lc hC (.lctx_seqand RV _ a2 ty (.lctx_top RV)))
      exact fs_plus (plus_right _ _ _ _ _ _ _ R (es (estep.step_seqand_true f C a1' a2 ty k e m' v1
          hC hv1 (by rw [Q]; exact hb))) rfl)
        (fsR_E (C := fun x => C (Eparen x type_bool ty)) h2
          (lc hC (.lctx_paren RV _ type_bool ty (.lctx_top RV)))) (by traceEq)
    | evalinf_seqor e m a1 a2 ty t1 h1 =>
      exact fs_star (star_refl _) (by simp [esize])
        (fsR_E (C := fun x => C (Eseqor x a2 ty)) h1
          (lc hC (.lctx_seqor RV _ a2 ty (.lctx_top RV)))) (by traceEq)
    | evalinf_seqor_2 e m a1 a2 ty t1 m' a1' v1 t2 h1 hv1 hb h2 =>
      obtain ⟨_, Q, R⟩ := eval_expr_to_steps ge S _ _ _ _ _ _ _ h1 (fun x => C (Eseqor x a2 ty)) f k
        (lc hC (.lctx_seqor RV _ a2 ty (.lctx_top RV)))
      exact fs_plus (plus_right _ _ _ _ _ _ _ R (es (estep.step_seqor_false f C a1' a2 ty k e m' v1
          hC hv1 (by rw [Q]; exact hb))) rfl)
        (fsR_E (C := fun x => C (Eparen x type_bool ty)) h2
          (lc hC (.lctx_paren RV _ type_bool ty (.lctx_top RV)))) (by traceEq)
    | evalinf_condition e m a1 a2 a3 ty t1 h1 =>
      exact fs_star (star_refl _) (by simp [esize])
        (fsR_E (C := fun x => C (Econdition x a2 a3 ty)) h1
          (lc hC (.lctx_condition RV _ a2 a3 ty (.lctx_top RV)))) (by traceEq)
    | evalinf_condition_2 e m a1 a2 a3 ty t1 m' a1' v1 t2 b h1 hv1 hb h2 =>
      obtain ⟨_, Q, R⟩ := eval_expr_to_steps ge S _ _ _ _ _ _ _ h1
        (fun x => C (Econdition x a2 a3 ty)) f k
        (lc hC (.lctx_condition RV _ a2 a3 ty (.lctx_top RV)))
      exact fs_plus (plus_right _ _ _ _ _ _ _ R (es (estep.step_condition f C a1' a2 a3 ty k e m' v1
          b hC hv1 (by rw [Q]; exact hb))) rfl)
        (fsR_E (C := fun x => C (Eparen x ty ty)) h2
          (lc hC (.lctx_paren RV _ ty ty (.lctx_top RV)))) (by traceEq)
    | evalinf_assign_left e m a1 t1 a2 ty h1 =>
      exact fs_star (star_refl _) (by simp [esize]; omega)
        (fsR_E (C := fun x => C (Eassign x a2 ty)) h1
          (lc hC (.lctx_assign_left LV _ a2 ty (.lctx_top LV)))) (by traceEq)
    | evalinf_assign_right e m a1 t1 m' a1' a2 t2 ty h1 h2 =>
      obtain ⟨P, _, R⟩ := eval_expr_to_steps ge S _ _ _ _ _ _ _ h1 (fun x => C (Eassign x a2 ty)) f k
        (lc hC (.lctx_assign_left LV _ a2 ty (.lctx_top LV)))
      exact fs_star R (by simp [esize]; omega)
        (fsR_E (C := fun x => C (Eassign a1' x ty)) h2
          (lc hC (.lctx_assign_right RV _ a1' ty P (.lctx_top RV)))) (by traceEq)
    | evalinf_assignop_left e m a1 t1 a2 op tyres ty h1 =>
      exact fs_star (star_refl _) (by simp [esize]; omega)
        (fsR_E (C := fun x => C (Eassignop op x a2 tyres ty)) h1
          (lc hC (.lctx_assignop_left LV _ op a2 tyres ty (.lctx_top LV)))) (by traceEq)
    | evalinf_assignop_right e m a1 t1 m' a1' a2 t2 op tyres ty h1 h2 =>
      obtain ⟨P, _, R⟩ := eval_expr_to_steps ge S _ _ _ _ _ _ _ h1
        (fun x => C (Eassignop op x a2 tyres ty)) f k
        (lc hC (.lctx_assignop_left LV _ op a2 tyres ty (.lctx_top LV)))
      exact fs_star R (by simp [esize]; omega)
        (fsR_E (C := fun x => C (Eassignop op a1' x tyres ty)) h2
          (lc hC (.lctx_assignop_right RV _ op a1' tyres ty P (.lctx_top RV)))) (by traceEq)
    | evalinf_postincr e m a t id ty h1 =>
      exact fs_star (star_refl _) (by simp [esize])
        (fsR_E (C := fun x => C (Epostincr id x ty)) h1
          (lc hC (.lctx_postincr LV _ id ty (.lctx_top LV)))) (by traceEq)
    | evalinf_comma_left e m a1 t1 a2 ty h1 =>
      exact fs_star (star_refl _) (by simp [esize]; omega)
        (fsR_E (C := fun x => C (Ecomma x a2 ty)) h1
          (lc hC (.lctx_comma RV _ a2 ty (.lctx_top RV)))) (by traceEq)
    | evalinf_comma_right e m a1 t1 m1 a1' v1 a2 t2 ty h1 hv1 hty h2 =>
      obtain ⟨_, _, R⟩ := eval_expr_to_steps ge S _ _ _ _ _ _ _ h1 (fun x => C (Ecomma x a2 ty)) f k
        (lc hC (.lctx_comma RV _ a2 ty (.lctx_top RV)))
      exact fs_plus (plus_right _ _ _ _ _ _ _ R (es (estep.step_comma f C a1' a2 ty k e m1 v1
          hC hv1 hty)) rfl)
        (fsR_E h2 hC) (by traceEq)
    | evalinf_call_left e m a1 t1 a2 ty h1 =>
      exact fs_star (star_refl _) (by simp [esize]; omega)
        (fsR_E (C := fun x => C (Ecall x a2 ty)) h1
          (lc hC (.lctx_call_left RV _ a2 ty (.lctx_top RV)))) (by traceEq)
    | evalinf_call_right e m a1 t1 m1 a1' a2 t2 ty h1 h2 =>
      obtain ⟨P, _, R⟩ := eval_expr_to_steps ge S _ _ _ _ _ _ _ h1 (fun x => C (Ecall x a2 ty)) f k
        (lc hC (.lctx_call_left RV _ a2 ty (.lctx_top RV)))
      exact fs_star R (by simp [esize]; omega)
        (fsR_L (al := Enil) rfl h2 hC P rfl) (by traceEq)
    | evalinf_call e m rf rargs ty t1 m1 rf' t2 m2 rargs' vf vargs targs tres cconv fd t3
        h1 h2 hvf hargs hcl hfind htyp h3 =>
      obtain ⟨P, Q, R⟩ := eval_expr_to_steps ge S _ _ _ _ _ _ _ h1 (fun x => C (Ecall x rargs ty)) f k
        (lc hC (.lctx_call_left RV _ rargs ty (.lctx_top RV)))
      obtain ⟨_, T'⟩ := eval_exprlist_to_steps ge S _ _ _ _ _ _ h2 rf' Enil ty C f k hC P rfl
      exact fs_plus (plus_right _ _ _ _ _ _ _ (bs_trans R T' rfl)
          (es (estep.step_call f C rf' rargs' ty k e m2 targs tres cconv vf vargs fd hC
            (by rw [Q]; exact hcl) hvf hargs hfind htyp)) rfl)
        (fsR_F h3) (by traceEq)
  /- expression lists -/
  · cases GreatestFixedPoint.unfold (evalinf_gen_mono ge S) h with
    | evalinf_cons_left e m a0 al0 t1 h2 =>
      exact fs_star (star_refl _) (by simp [esizelist]; omega)
        (fsR_E (C := fun x => C (Ecall a1 (exprlist_app al (Econs x al0)) ty)) h2
          (lc hC (.lctx_call_right RV _ a1 ty h1 (exprlist_app_leftcontext al al0 hal))))
        (by traceEq)
    | evalinf_cons_right e m a0 al0 t1 m1 a0' t2 h2 h3 =>
      obtain ⟨P, _, R⟩ := eval_expr_to_steps ge S _ _ _ _ _ _ _ h2
        (fun x => C (Ecall a1 (exprlist_app al (Econs x al0)) ty)) f k
        (lc hC (.lctx_call_right RV _ a1 ty h1 (exprlist_app_leftcontext al al0 hal)))
      exact fs_star R (by simp [esizelist]; omega)
        (fsR_L (al := exprlist_app al (Econs a0' Enil))
          (by rw [exprlist_app_assoc]; rfl) h3 hC h1
          (by rw [exprlist_app_simple]; simp [simplelist, hal, P]))
        (by traceEq)

end BIGSTEP

/-! ## Whole-program behaviors, big-step style. -/

-- Lean: Rocq's `let ge := globalenv p in` inside the constructors is inlined (a `let` in a
-- constructor type is rejected by the kernel), as in `Ctyping.wt_program_intro`.
inductive bigstep_program_terminates (S : ExtSpec) (p : program) : Events.trace → int → Prop where
  | bigstep_program_terminates_intro : ∀ b f m0 m1 t r,
      Globalenvs.Genv.init_mem (program_of_program p) = some m0 →
      Globalenvs.Genv.find_symbol (globalenv p).genv_genv p.prog_main = some b →
      Globalenvs.Genv.find_funct_ptr (globalenv p).genv_genv b = some f →
      type_of_fundef f = Tfunction [] type_int32s AST.cc_default →
      eval_funcall (globalenv p) S m0 f [] t m1 (.Vint r) →
      bigstep_program_terminates S p t r

inductive bigstep_program_diverges (S : ExtSpec) (p : program) : Events.traceinf → Prop where
  | bigstep_program_diverges_intro : ∀ b f m0 t,
      Globalenvs.Genv.init_mem (program_of_program p) = some m0 →
      Globalenvs.Genv.find_symbol (globalenv p).genv_genv p.prog_main = some b →
      Globalenvs.Genv.find_funct_ptr (globalenv p).genv_genv b = some f →
      type_of_fundef f = Tfunction [] type_int32s AST.cc_default →
      evalinf_funcall (globalenv p) S m0 f [] t →
      bigstep_program_diverges S p t

def bigstep_semantics (S : ExtSpec) (p : program) : Smallstep.bigstep_semantics :=
  Smallstep.bigstep_semantics.Bigstep_semantics (bigstep_program_terminates S p) (bigstep_program_diverges S p)

theorem bigstep_semantics_sound (S : ExtSpec) :
    ∀ p, bigstep_sound (bigstep_semantics S p) (semantics S p) := by
  intro p
  constructor
  /- termination -/
  · intro t r h
    change bigstep_program_terminates S p t r at h
    cases h with
    | bigstep_program_terminates_intro b f m0 m1 t r h1 h2 h3 h4 h5 =>
      exact ⟨Callstate f [] Kstop m0, Returnstate (.Vint r) Kstop m1,
        .initial_state_intro b f m0 h1 h2 h3 h4,
        eval_funcall_to_steps (globalenv p) S _ _ _ _ _ _ h5 Kstop trivial,
        .final_state_intro r m1⟩
  /- divergence -/
  · intro T h
    change bigstep_program_diverges S p T at h
    cases h with
    | bigstep_program_diverges_intro b f m0 t h1 h2 h3 h4 h5 =>
      exact ⟨Callstate f [] Kstop m0, .initial_state_intro b f m0 h1 h2 h3 h4,
        forever_N_forever (order := Nat.lt) Nat.lt_wfRel.wf _ 0 _ _
          (evalinf_funcall_steps (globalenv p) S _ _ _ _ Kstop h5)⟩

end CompCert.Cstrategy

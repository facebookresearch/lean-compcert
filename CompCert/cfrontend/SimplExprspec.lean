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
import CompCert.lib.Maps
import CompCert.common.Errors
import CompCert.lib.Integers
import CompCert.common.Memory
import CompCert.cfrontend.Ctypes
import CompCert.cfrontend.Cop
import CompCert.cfrontend.Csyntax
import CompCert.cfrontend.Clight
import CompCert.cfrontend.SimplExpr

-- Lean port of CompCert 3.17 cfrontend/SimplExprspec.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.SimplExprspec

/-! Relational specification of expression simplification. -/

-- Rocq: Require Import Coqlib Maps Errors Integers Floats.
-- Rocq: Require Import AST Linking Memory.
-- Rocq: Require Import Ctypes Cop Csyntax Clight SimplExpr.
-- (Lean: Csyntax is not opened: its names are written qualified, as in SimplExpr.lean.)
open CompCert.Coqlib CompCert.Maps CompCert.Errors CompCert.Integers CompCert.Floats CompCert.AST
  CompCert.Linking CompCert.Ctypes CompCert.Cop CompCert.Clight CompCert.SimplExpr

/- Lean: Rocq's global `Parameter first_unused_ident` of SimplExpr.v is a variable of the Lean
files (SimplExpr.lean); `transl_function_spec` and `transl_fundef_spec` take it. -/
variable (first_unused_ident : Unit → AST.ident)

section SPEC

variable (ce : composite_env)

-- Rocq: Local Open Scope gensym_monad_scope.

/-! # Relational specification of the translation. -/

/-! ## Translation of expressions -/

/-! This specification covers:
- all cases of `transl_lvalue` and `transl_rvalue`;
- two additional cases for `Csyntax.Eparen`, so that reductions of `Csyntax.Econdition`
  expressions are properly tracked;
- three additional cases allowing `Csyntax.Eval v` C expressions to match
  any Clight expression `a` that evaluates to `v` in any environment
  matching the given temporary environment `le`.
-/

def final (dst : destination) (a : expr) : List statement :=
  match dst with
  | For_val => []
  | For_effects => []
  | For_set sd => do_set sd a

def tr_is_bitfield_access (l : expr) (bf : bitfield) : Prop :=
  match l with
  | Efield r f _ =>
      ∃ co ofs,
      match typeof r with
      | Tstruct id _ =>
          (ce ! id) = some co ∧ field_offset ce f (co_members co) = OK (ofs, bf)
      | Tunion id _ =>
          (ce ! id) = some co ∧ union_field_offset ce f (co_members co) = OK (ofs, bf)
      | _ => False
  | _ => bf = Full

/- Lean: Rocq's `incl l m` (Coq standard library) is Lean core's `l ⊆ m` (`List.Subset`) and
`In x l` is `x ∈ l`. Constructor binders are explicit, in Rocq's order (track decision, as for
Csem: the proofs build them positionally). -/
inductive tr_rvalof : type → expr → List statement → expr → List AST.ident → Prop where
  | tr_rvalof_nonvol : ∀ ty a tmp,
      type_is_volatile ty = false →
      tr_rvalof ty a [] a tmp
  | tr_rvalof_vol : ∀ ty a t bf tmp,
      type_is_volatile ty = true → t ∈ tmp →
      tr_is_bitfield_access ce a bf →
      tr_rvalof ty a (make_set bf t a :: []) (Etempvar t ty) tmp

mutual

inductive tr_expr : temp_env → destination → Csyntax.expr → List statement → expr → List AST.ident → Prop where
  | tr_var : ∀ le dst id ty tmp,
      tr_expr le dst (Csyntax.Evar id ty)
              (final dst (Evar id ty)) (Evar id ty) tmp
  | tr_deref : ∀ le dst e1 ty sl1 a1 tmp,
      tr_expr le For_val e1 sl1 a1 tmp →
      tr_expr le dst (Csyntax.Ederef e1 ty)
              (sl1 ++ final dst (Ederef' a1 ty)) (Ederef' a1 ty) tmp
  | tr_field : ∀ le dst e1 f ty sl1 a1 tmp,
      tr_expr le For_val e1 sl1 a1 tmp →
      tr_expr le dst (Csyntax.Efield e1 f ty)
              (sl1 ++ final dst (Efield a1 f ty)) (Efield a1 f ty) tmp
  | tr_val_effect : ∀ le v ty any tmp,
      tr_expr le For_effects (Csyntax.Eval v ty) [] any tmp
  | tr_val_value : ∀ le v ty a tmp,
      typeof a = ty →
      (∀ tge e le' m,
         (∀ id, id ∈ tmp → (le' ! id) = (le ! id)) →
         eval_expr tge e le' m a v) →
      tr_expr le For_val (Csyntax.Eval v ty)
                           [] a tmp
  | tr_val_set : ∀ le sd v ty a any tmp,
      typeof a = ty →
      (∀ tge e le' m,
         (∀ id, id ∈ tmp → (le' ! id) = (le ! id)) →
         eval_expr tge e le' m a v) →
      tr_expr le (For_set sd) (Csyntax.Eval v ty)
                   (do_set sd a) any tmp
  | tr_sizeof : ∀ le dst ty' ty tmp,
      tr_expr le dst (Csyntax.Esizeof ty' ty)
                   (final dst (Esizeof ty' ty))
                   (Esizeof ty' ty) tmp
  | tr_alignof : ∀ le dst ty' ty tmp,
      tr_expr le dst (Csyntax.Ealignof ty' ty)
                   (final dst (Ealignof ty' ty))
                   (Ealignof ty' ty) tmp
  | tr_valof : ∀ le dst e1 ty tmp sl1 a1 tmp1 sl2 a2 tmp2,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_rvalof ce (Csyntax.typeof e1) a1 sl2 a2 tmp2 →
      list_disjoint tmp1 tmp2 → tmp1 ⊆ tmp → tmp2 ⊆ tmp →
      tr_expr le dst (Csyntax.Evalof e1 ty)
                    (sl1 ++ (sl2 ++ final dst a2))
                    a2 tmp
  | tr_addrof : ∀ le dst e1 ty tmp sl1 a1,
      tr_expr le For_val e1 sl1 a1 tmp →
      tr_expr le dst (Csyntax.Eaddrof e1 ty)
                   (sl1 ++ final dst (Eaddrof' a1 ty))
                   (Eaddrof' a1 ty) tmp
  | tr_unop : ∀ le dst op e1 ty tmp sl1 a1,
      tr_expr le For_val e1 sl1 a1 tmp →
      tr_expr le dst (Csyntax.Eunop op e1 ty)
                   (sl1 ++ final dst (Eunop op a1 ty))
                   (Eunop op a1 ty) tmp
  | tr_binop : ∀ le dst op e1 e2 ty sl1 a1 tmp1 sl2 a2 tmp2 tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le For_val e2 sl2 a2 tmp2 →
      list_disjoint tmp1 tmp2 → tmp1 ⊆ tmp → tmp2 ⊆ tmp →
      tr_expr le dst (Csyntax.Ebinop op e1 e2 ty)
                   (sl1 ++ (sl2 ++ final dst (Ebinop op a1 a2 ty)))
                   (Ebinop op a1 a2 ty) tmp
  | tr_cast_effects : ∀ le e1 ty sl1 a1 any tmp,
      tr_expr le For_effects e1 sl1 a1 tmp →
      tr_expr le For_effects (Csyntax.Ecast e1 ty)
                   sl1
                   any tmp
  | tr_cast_val : ∀ le dst e1 ty sl1 a1 tmp,
      tr_expr le For_val e1 sl1 a1 tmp →
      tr_expr le dst (Csyntax.Ecast e1 ty)
                   (sl1 ++ final dst (Ecast a1 ty))
                   (Ecast a1 ty) tmp
  | tr_seqand_val : ∀ le e1 e2 ty sl1 a1 tmp1 t sl2 a2 tmp2 tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le (For_set (SDbase type_bool ty t)) e2 sl2 a2 tmp2 →
      list_disjoint tmp1 tmp2 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp → t ∈ tmp →
      tr_expr le For_val (Csyntax.Eseqand e1 e2 ty)
                    (sl1 ++ makeif a1 (makeseq sl2)
                                      (Sset t (Econst_int Int.zero ty)) :: [])
                    (Etempvar t ty) tmp
  | tr_seqand_effects : ∀ le e1 e2 ty sl1 a1 tmp1 sl2 a2 tmp2 any tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le For_effects e2 sl2 a2 tmp2 →
      list_disjoint tmp1 tmp2 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp →
      tr_expr le For_effects (Csyntax.Eseqand e1 e2 ty)
                    (sl1 ++ makeif a1 (makeseq sl2) Sskip :: [])
                    any tmp
  | tr_seqand_set : ∀ le sd e1 e2 ty sl1 a1 tmp1 t sl2 a2 tmp2 any tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le (For_set (SDcons type_bool ty t sd)) e2 sl2 a2 tmp2 →
      list_disjoint tmp1 tmp2 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp → t ∈ tmp →
      tr_expr le (For_set sd) (Csyntax.Eseqand e1 e2 ty)
                    (sl1 ++ makeif a1 (makeseq sl2)
                                      (makeseq (do_set sd (Econst_int Int.zero ty))) :: [])
                    any tmp
  | tr_seqor_val : ∀ le e1 e2 ty sl1 a1 tmp1 t sl2 a2 tmp2 tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le (For_set (SDbase type_bool ty t)) e2 sl2 a2 tmp2 →
      list_disjoint tmp1 tmp2 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp → t ∈ tmp →
      tr_expr le For_val (Csyntax.Eseqor e1 e2 ty)
                    (sl1 ++ makeif a1 (Sset t (Econst_int Int.one ty))
                                      (makeseq sl2) :: [])
                    (Etempvar t ty) tmp
  | tr_seqor_effects : ∀ le e1 e2 ty sl1 a1 tmp1 sl2 a2 tmp2 any tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le For_effects e2 sl2 a2 tmp2 →
      list_disjoint tmp1 tmp2 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp →
      tr_expr le For_effects (Csyntax.Eseqor e1 e2 ty)
                    (sl1 ++ makeif a1 Sskip (makeseq sl2) :: [])
                    any tmp
  | tr_seqor_set : ∀ le sd e1 e2 ty sl1 a1 tmp1 t sl2 a2 tmp2 any tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le (For_set (SDcons type_bool ty t sd)) e2 sl2 a2 tmp2 →
      list_disjoint tmp1 tmp2 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp → t ∈ tmp →
      tr_expr le (For_set sd) (Csyntax.Eseqor e1 e2 ty)
                    (sl1 ++ makeif a1 (makeseq (do_set sd (Econst_int Int.one ty)))
                                      (makeseq sl2) :: [])
                    any tmp
  | tr_condition_val : ∀ le e1 e2 e3 ty sl1 a1 tmp1 sl2 a2 tmp2 sl3 a3 tmp3 t tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le (For_set (SDbase ty ty t)) e2 sl2 a2 tmp2 →
      tr_expr le (For_set (SDbase ty ty t)) e3 sl3 a3 tmp3 →
      list_disjoint tmp1 tmp2 →
      list_disjoint tmp1 tmp3 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp →  tmp3 ⊆ tmp → t ∈ tmp →
      tr_expr le For_val (Csyntax.Econdition e1 e2 e3 ty)
                      (sl1 ++ makeif a1 (makeseq sl2) (makeseq sl3) :: [])
                      (Etempvar t ty) tmp
  | tr_condition_effects : ∀ le e1 e2 e3 ty sl1 a1 tmp1 sl2 a2 tmp2 sl3 a3 tmp3 any tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le For_effects e2 sl2 a2 tmp2 →
      tr_expr le For_effects e3 sl3 a3 tmp3 →
      list_disjoint tmp1 tmp2 →
      list_disjoint tmp1 tmp3 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp → tmp3 ⊆ tmp →
      tr_expr le For_effects (Csyntax.Econdition e1 e2 e3 ty)
                       (sl1 ++ makeif a1 (makeseq sl2) (makeseq sl3) :: [])
                       any tmp
  | tr_condition_set : ∀ le sd t e1 e2 e3 ty sl1 a1 tmp1 sl2 a2 tmp2 sl3 a3 tmp3 any tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le (For_set (SDcons ty ty t sd)) e2 sl2 a2 tmp2 →
      tr_expr le (For_set (SDcons ty ty t sd)) e3 sl3 a3 tmp3 →
      list_disjoint tmp1 tmp2 →
      list_disjoint tmp1 tmp3 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp → tmp3 ⊆ tmp → t ∈ tmp →
      tr_expr le (For_set sd) (Csyntax.Econdition e1 e2 e3 ty)
                       (sl1 ++ makeif a1 (makeseq sl2) (makeseq sl3) :: [])
                       any tmp
  | tr_assign_effects : ∀ le e1 e2 ty sl1 a1 tmp1 sl2 a2 tmp2 bf any tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le For_val e2 sl2 a2 tmp2 →
      list_disjoint tmp1 tmp2 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp →
      tr_is_bitfield_access ce a1 bf →
      tr_expr le For_effects (Csyntax.Eassign e1 e2 ty)
                      (sl1 ++ (sl2 ++ make_assign bf a1 a2 :: []))
                      any tmp
  | tr_assign_val : ∀ le dst e1 e2 ty sl1 a1 tmp1 sl2 a2 tmp2 t tmp ty1 ty2 bf,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le For_val e2 sl2 a2 tmp2 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp →
      list_disjoint tmp1 tmp2 →
      t ∈ tmp → t ∉ tmp1 → t ∉ tmp2 →
      ty1 = Csyntax.typeof e1 →
      ty2 = Csyntax.typeof e2 →
      tr_is_bitfield_access ce a1 bf →
      tr_expr le dst (Csyntax.Eassign e1 e2 ty)
                   (sl1 ++ (sl2 ++
                    (Sset t (Ecast a2 ty1) ::
                    make_assign bf a1 (Etempvar t ty1) ::
                    final dst (make_assign_value bf (Etempvar t ty1)))))
                   (make_assign_value bf (Etempvar t ty1)) tmp
  | tr_assignop_effects : ∀ le op e1 e2 tyres ty ty1 sl1 a1 tmp1 sl2 a2 tmp2 bf sl3 a3 tmp3 any tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le For_val e2 sl2 a2 tmp2 →
      ty1 = Csyntax.typeof e1 →
      tr_rvalof ce ty1 a1 sl3 a3 tmp3 →
      list_disjoint tmp1 tmp2 → list_disjoint tmp1 tmp3 → list_disjoint tmp2 tmp3 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp → tmp3 ⊆ tmp →
      tr_is_bitfield_access ce a1 bf →
      tr_expr le For_effects (Csyntax.Eassignop op e1 e2 tyres ty)
                      (sl1 ++ (sl2 ++ (sl3 ++ make_assign bf a1 (Ebinop op a3 a2 tyres) :: [])))
                      any tmp
  | tr_assignop_val : ∀ le dst op e1 e2 tyres ty sl1 a1 tmp1 sl2 a2 tmp2 sl3 a3 tmp3 t bf tmp ty1,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_expr le For_val e2 sl2 a2 tmp2 →
      tr_rvalof ce ty1 a1 sl3 a3 tmp3 →
      list_disjoint tmp1 tmp2 → list_disjoint tmp1 tmp3 → list_disjoint tmp2 tmp3 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp → tmp3 ⊆ tmp →
      t ∈ tmp → t ∉ tmp1 → t ∉ tmp2 → t ∉ tmp3 →
      ty1 = Csyntax.typeof e1 →
      tr_is_bitfield_access ce a1 bf →
      tr_expr le dst (Csyntax.Eassignop op e1 e2 tyres ty)
                   (sl1 ++ (sl2 ++ (sl3 ++
                    (Sset t (Ecast (Ebinop op a3 a2 tyres) ty1) ::
                    make_assign bf a1 (Etempvar t ty1) ::
                    final dst (make_assign_value bf (Etempvar t ty1))))))
                   (make_assign_value bf (Etempvar t ty1)) tmp
  | tr_postincr_effects : ∀ le id e1 ty ty1 sl1 a1 tmp1 sl2 a2 tmp2 bf any tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_rvalof ce ty1 a1 sl2 a2 tmp2 →
      ty1 = Csyntax.typeof e1 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp →
      list_disjoint tmp1 tmp2 →
      tr_is_bitfield_access ce a1 bf →
      tr_expr le For_effects (Csyntax.Epostincr id e1 ty)
                      (sl1 ++ (sl2 ++ make_assign bf a1 (transl_incrdecr id a2 ty1) :: []))
                      any tmp
  | tr_postincr_val : ∀ le dst id e1 ty sl1 a1 tmp1 bf t ty1 tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tmp1 ⊆ tmp → t ∈ tmp → t ∉ tmp1 →
      ty1 = Csyntax.typeof e1 →
      tr_is_bitfield_access ce a1 bf →
      tr_expr le dst (Csyntax.Epostincr id e1 ty)
                   (sl1 ++ (make_set bf t a1 ::
                    make_assign bf a1 (transl_incrdecr id (Etempvar t ty1) ty1) ::
                    final dst (Etempvar t ty1)))
                   (Etempvar t ty1) tmp
  | tr_comma : ∀ le dst e1 e2 ty sl1 a1 tmp1 sl2 a2 tmp2 tmp,
      tr_expr le For_effects e1 sl1 a1 tmp1 →
      tr_expr le dst e2 sl2 a2 tmp2 →
      list_disjoint tmp1 tmp2 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp →
      tr_expr le dst (Csyntax.Ecomma e1 e2 ty) (sl1 ++ sl2) a2 tmp
  | tr_call_effects : ∀ le e1 el2 ty sl1 a1 tmp1 sl2 al2 tmp2 any tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_exprlist le el2 sl2 al2 tmp2 →
      list_disjoint tmp1 tmp2 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp →
      tr_expr le For_effects (Csyntax.Ecall e1 el2 ty)
                   (sl1 ++ (sl2 ++ Scall none a1 al2 :: []))
                   any tmp
  | tr_call_val : ∀ le dst e1 el2 ty sl1 a1 tmp1 sl2 al2 tmp2 t tmp,
      dst ≠ For_effects →
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_exprlist le el2 sl2 al2 tmp2 →
      list_disjoint tmp1 tmp2 → t ∈ tmp →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp →
      tr_expr le dst (Csyntax.Ecall e1 el2 ty)
                   (sl1 ++ (sl2 ++ (Scall (some t) a1 al2 :: final dst (Etempvar t ty))))
                   (Etempvar t ty) tmp
  | tr_builtin_effects : ∀ le ef tyargs el ty sl al tmp1 any tmp,
      tr_exprlist le el sl al tmp1 →
      tmp1 ⊆ tmp →
      tr_expr le For_effects (Csyntax.Ebuiltin ef tyargs el ty)
                   (sl ++ Sbuiltin none ef tyargs al :: [])
                   any tmp
  | tr_builtin_val : ∀ le dst ef tyargs el ty sl al tmp1 t tmp,
      dst ≠ For_effects →
      tr_exprlist le el sl al tmp1 →
      t ∈ tmp → tmp1 ⊆ tmp →
      tr_expr le dst (Csyntax.Ebuiltin ef tyargs el ty)
                   (sl ++ (Sbuiltin (some t) ef tyargs al :: final dst (Etempvar t ty)))
                   (Etempvar t ty) tmp
  | tr_paren_val : ∀ le e1 tycast ty sl1 a1 t tmp,
      tr_expr le (For_set (SDbase tycast ty t)) e1 sl1 a1 tmp →
      t ∈ tmp →
      tr_expr le For_val (Csyntax.Eparen e1 tycast ty)
                       sl1
                       (Etempvar t ty) tmp
  | tr_paren_effects : ∀ le e1 tycast ty sl1 a1 tmp any,
      tr_expr le For_effects e1 sl1 a1 tmp →
      tr_expr le For_effects (Csyntax.Eparen e1 tycast ty) sl1 any tmp
  | tr_paren_set : ∀ le t sd e1 tycast ty sl1 a1 tmp any,
      tr_expr le (For_set (SDcons tycast ty t sd)) e1 sl1 a1 tmp →
      t ∈ tmp →
      tr_expr le (For_set sd) (Csyntax.Eparen e1 tycast ty) sl1 any tmp

inductive tr_exprlist : temp_env → Csyntax.exprlist → List statement → List expr → List AST.ident → Prop where
  | tr_nil : ∀ le tmp,
      tr_exprlist le Csyntax.Enil [] [] tmp
  | tr_cons : ∀ le e1 el2 sl1 a1 tmp1 sl2 al2 tmp2 tmp,
      tr_expr le For_val e1 sl1 a1 tmp1 →
      tr_exprlist le el2 sl2 al2 tmp2 →
      list_disjoint tmp1 tmp2 →
      tmp1 ⊆ tmp → tmp2 ⊆ tmp →
      tr_exprlist le (Csyntax.Econs e1 el2) (sl1 ++ sl2) (a1 :: al2) tmp

end

-- Rocq: Scheme tr_expr_ind2 := Minimality for tr_expr Sort Prop
-- Rocq:   with tr_exprlist_ind2 := Minimality for tr_exprlist Sort Prop.
-- Rocq: Combined Scheme tr_expr_exprlist from tr_expr_ind2, tr_exprlist_ind2.
/- Lean: the schemes are the recursors of the mutual inductive (with motives depending on the
derivation, which subsumes Rocq's minimality schemes); `tr_expr.rec` yields both components of
the combined scheme `tr_expr_exprlist` (EXCEPTIONS.md). -/
abbrev tr_expr_ind2 := @tr_expr.rec
abbrev tr_exprlist_ind2 := @tr_exprlist.rec

/- Lean: the constructor-by-constructor rebuilding step of the induction proofs below. -/
set_option hygiene false in
local macro "tr_constructor" : tactic => `(tactic|
  first
    | apply tr_expr.tr_var
    | apply tr_expr.tr_deref
    | apply tr_expr.tr_field
    | apply tr_expr.tr_val_effect
    | apply tr_expr.tr_val_value
    | apply tr_expr.tr_val_set
    | apply tr_expr.tr_sizeof
    | apply tr_expr.tr_alignof
    | apply tr_expr.tr_valof
    | apply tr_expr.tr_addrof
    | apply tr_expr.tr_unop
    | apply tr_expr.tr_binop
    | apply tr_expr.tr_cast_effects
    | apply tr_expr.tr_cast_val
    | apply tr_expr.tr_seqand_val
    | apply tr_expr.tr_seqand_effects
    | apply tr_expr.tr_seqand_set
    | apply tr_expr.tr_seqor_val
    | apply tr_expr.tr_seqor_effects
    | apply tr_expr.tr_seqor_set
    | apply tr_expr.tr_condition_val
    | apply tr_expr.tr_condition_effects
    | apply tr_expr.tr_condition_set
    | apply tr_expr.tr_assign_effects
    | apply tr_expr.tr_assign_val
    | apply tr_expr.tr_assignop_effects
    | apply tr_expr.tr_assignop_val
    | apply tr_expr.tr_postincr_effects
    | apply tr_expr.tr_postincr_val
    | apply tr_expr.tr_comma
    | apply tr_expr.tr_call_effects
    | apply tr_expr.tr_call_val
    | apply tr_expr.tr_builtin_effects
    | apply tr_expr.tr_builtin_val
    | apply tr_expr.tr_paren_val
    | apply tr_expr.tr_paren_effects
    | apply tr_expr.tr_paren_set
    | apply tr_exprlist.tr_nil
    | apply tr_exprlist.tr_cons)

/-! Useful invariance properties. -/

/- Lean: Rocq proves the two lemmas below by one mutual induction (`with`); here
`tr_expr_invariant_mut` is that induction, and the two Rocq lemmas are its projections. -/
private theorem tr_expr_invariant_mut :
    (∀ le dst r sl a tmps, tr_expr ce le dst r sl a tmps →
      ∀ le', (∀ x, x ∈ tmps → (le' ! x) = (le ! x)) →
      tr_expr ce le' dst r sl a tmps) ∧
    (∀ le rl sl al tmps, tr_exprlist ce le rl sl al tmps →
      ∀ le', (∀ x, x ∈ tmps → (le' ! x) = (le ! x)) →
      tr_exprlist ce le' rl sl al tmps) := by
  constructor
  · intro le dst r sl a tmps h
    induction h using tr_expr.rec
      (motive_2 := fun rl sl al tmps _ =>
        ∀ le', (∀ x, x ∈ tmps → (le' ! x) = (le ! x)) → tr_exprlist ce le' rl sl al tmps)
    all_goals first | intro le' hle' | rename_i le' hle'
    all_goals tr_constructor
    all_goals first
      | assumption
      | (intro tge e le'' m hle''; apply_assumption; intro id hid;
         rw [hle'' id hid, hle' id hid])
      | (apply_assumption; intro x hx; apply hle'; solve_by_elim)
  · intro le rl sl al tmps h
    induction h using tr_exprlist.rec
      (motive_1 := fun dst r sl a tmps _ =>
        ∀ le', (∀ x, x ∈ tmps → (le' ! x) = (le ! x)) → tr_expr ce le' dst r sl a tmps)
    all_goals first | intro le' hle' | rename_i le' hle'
    all_goals tr_constructor
    all_goals first
      | assumption
      | (intro tge e le'' m hle''; apply_assumption; intro id hid;
         rw [hle'' id hid, hle' id hid])
      | (apply_assumption; intro x hx; apply hle'; solve_by_elim)

theorem tr_expr_invariant :
  ∀ le dst r sl a tmps, tr_expr ce le dst r sl a tmps →
  ∀ le', (∀ x, x ∈ tmps → (le' ! x) = (le ! x)) →
  tr_expr ce le' dst r sl a tmps := (tr_expr_invariant_mut ce).1

theorem tr_exprlist_invariant :
  ∀ le rl sl al tmps, tr_exprlist ce le rl sl al tmps →
  ∀ le', (∀ x, x ∈ tmps → (le' ! x) = (le ! x)) →
  tr_exprlist ce le' rl sl al tmps := (tr_expr_invariant_mut ce).2

theorem tr_rvalof_monotone :
  ∀ ty a sl b tmps, tr_rvalof ce ty a sl b tmps →
  ∀ tmps', tmps ⊆ tmps' → tr_rvalof ce ty a sl b tmps' := by
  intro ty a sl b tmps h tmps' hincl
  cases h with
  | tr_rvalof_nonvol _ hvol => exact .tr_rvalof_nonvol _ _ _ hvol
  | tr_rvalof_vol t bf _ hvol ht hbf => exact .tr_rvalof_vol _ _ t bf _ hvol (hincl ht) hbf

/- Lean: as for `tr_expr_invariant`, the mutual induction is `tr_expr_monotone_mut`. -/
set_option maxHeartbeats 1000000 in
private theorem tr_expr_monotone_mut :
    (∀ le dst r sl a tmps, tr_expr ce le dst r sl a tmps →
      ∀ tmps', tmps ⊆ tmps' → tr_expr ce le dst r sl a tmps') ∧
    (∀ le rl sl al tmps, tr_exprlist ce le rl sl al tmps →
      ∀ tmps', tmps ⊆ tmps' → tr_exprlist ce le rl sl al tmps') := by
  constructor
  · intro le dst r sl a tmps h
    induction h using tr_expr.rec
      (motive_2 := fun rl sl al tmps _ =>
        ∀ tmps', tmps ⊆ tmps' → tr_exprlist ce le rl sl al tmps')
    all_goals first | intro tmps' hincl | rename_i tmps' hincl
    all_goals tr_constructor
    all_goals first
      | assumption
      | exact hincl ‹_›
      | (intro tge e le' m hle'; apply_assumption; intro id hid; exact hle' id (hincl hid))
      | (intro x hx; apply hincl; solve_by_elim)
      | (apply_assumption; exact List.Subset.refl _)
      | (apply_assumption; exact hincl)
  · intro le rl sl al tmps h
    induction h using tr_exprlist.rec
      (motive_1 := fun dst r sl a tmps _ =>
        ∀ tmps', tmps ⊆ tmps' → tr_expr ce le dst r sl a tmps')
    all_goals first | intro tmps' hincl | rename_i tmps' hincl
    all_goals tr_constructor
    all_goals first
      | assumption
      | exact hincl ‹_›
      | (intro tge e le' m hle'; apply_assumption; intro id hid; exact hle' id (hincl hid))
      | (intro x hx; apply hincl; solve_by_elim)
      | (apply_assumption; exact List.Subset.refl _)
      | (apply_assumption; exact hincl)

theorem tr_expr_monotone :
  ∀ le dst r sl a tmps, tr_expr ce le dst r sl a tmps →
  ∀ tmps', tmps ⊆ tmps' → tr_expr ce le dst r sl a tmps' := (tr_expr_monotone_mut ce).1

theorem tr_exprlist_monotone :
  ∀ le rl sl al tmps, tr_exprlist ce le rl sl al tmps →
  ∀ tmps', tmps ⊆ tmps' → tr_exprlist ce le rl sl al tmps' := (tr_expr_monotone_mut ce).2

/-! ## Top-level translation -/

/-! The "top-level" translation is equivalent to `tr_expr` above
  for source terms.  It brings additional flexibility in the matching
  between Csyntax values and Cminor expressions: in the case of
  `tr_expr`, the Cminor expression must not depend on memory,
  while in the case of `tr_top` it can depend on the current memory
  state. -/

section TR_TOP

variable (ge : genv)
variable (e : env)
variable (le : temp_env)
variable (m : Mem.mem)

inductive tr_top : destination → Csyntax.expr → List statement → expr → List AST.ident → Prop where
  | tr_top_val_val : ∀ v ty a tmp,
      typeof a = ty → eval_expr ge e le m a v →
      tr_top For_val (Csyntax.Eval v ty) [] a tmp
  | tr_top_base : ∀ dst r sl a tmp,
      tr_expr ce le dst r sl a tmp →
      tr_top dst r sl a tmp

end TR_TOP

/-! ## Translation of statements -/

/- Lean: `tr_expression_intro`, `tr_expr_stmt_intro` and `tr_if_intro` have one more premise
than Rocq's, the positivity of the temporaries `tmps` (`positive = Nat`, CONVENTIONS P3: the
port's `PTree` ignores the key `0`, so the simulation proof needs `0 < t` for the temporaries
that the translated code assigns). These three constructors are the only places where the list
of temporaries is hidden; the translation produces positive temporaries when the generator
starts at a positive identifier (`transl_expression_meets_spec` and the following lemmas take
`0 < gen_next g`). ADAPTATIONS.md. -/
inductive tr_expression : Csyntax.expr → statement → expr → Prop where
  | tr_expression_intro : ∀ r sl a tmps,
      (∀ ge e le m, tr_top ce ge e le m For_val r sl a tmps) →
      (∀ id, id ∈ tmps → 0 < id) →
      tr_expression r (makeseq sl) a

inductive tr_expr_stmt : Csyntax.expr → statement → Prop where
  | tr_expr_stmt_intro : ∀ r sl a tmps,
      (∀ ge e le m, tr_top ce ge e le m For_effects r sl a tmps) →
      (∀ id, id ∈ tmps → 0 < id) →
      tr_expr_stmt r (makeseq sl)

inductive tr_if : Csyntax.expr → statement → statement → statement → Prop where
  | tr_if_intro : ∀ r s1 s2 sl a tmps,
      (∀ ge e le m, tr_top ce ge e le m For_val r sl a tmps) →
      (∀ id, id ∈ tmps → 0 < id) →
      tr_if r s1 s2 (makeseq (sl ++ makeif a s1 s2 :: []))

mutual

inductive tr_stmt : Csyntax.statement → statement → Prop where
  | tr_skip :
      tr_stmt Csyntax.Sskip Sskip
  | tr_do : ∀ r s,
      tr_expr_stmt ce r s →
      tr_stmt (Csyntax.Sdo r) s
  | tr_seq : ∀ s1 s2 ts1 ts2,
      tr_stmt s1 ts1 → tr_stmt s2 ts2 →
      tr_stmt (Csyntax.Ssequence s1 s2) (Ssequence ts1 ts2)
  | tr_ifthenelse_empty : ∀ r s' a,
      tr_expression ce r s' a →
      tr_stmt (Csyntax.Sifthenelse r Csyntax.Sskip Csyntax.Sskip) (Ssequence s' Sskip)
  | tr_ifthenelse : ∀ r s1 s2 s' a ts1 ts2,
      tr_expression ce r s' a →
      tr_stmt s1 ts1 → tr_stmt s2 ts2 →
      tr_stmt (Csyntax.Sifthenelse r s1 s2) (Ssequence s' (Sifthenelse a ts1 ts2))
  | tr_while : ∀ r s1 s' ts1,
      tr_if ce r Sskip Sbreak s' →
      tr_stmt s1 ts1 →
      tr_stmt (Csyntax.Swhile r s1)
              (Sloop (Ssequence s' ts1) Sskip)
  | tr_dowhile : ∀ r s1 s' ts1,
      tr_if ce r Sskip Sbreak s' →
      tr_stmt s1 ts1 →
      tr_stmt (Csyntax.Sdowhile r s1)
              (Sloop ts1 s')
  | tr_for_1 : ∀ r s3 s4 s' ts3 ts4,
      tr_if ce r Sskip Sbreak s' →
      tr_stmt s3 ts3 →
      tr_stmt s4 ts4 →
      tr_stmt (Csyntax.Sfor Csyntax.Sskip r s3 s4)
              (Sloop (Ssequence s' ts4) ts3)
  | tr_for_2 : ∀ s1 r s3 s4 s' ts1 ts3 ts4,
      tr_if ce r Sskip Sbreak s' →
      s1 ≠ Csyntax.Sskip →
      tr_stmt s1 ts1 →
      tr_stmt s3 ts3 →
      tr_stmt s4 ts4 →
      tr_stmt (Csyntax.Sfor s1 r s3 s4)
              (Ssequence ts1 (Sloop (Ssequence s' ts4) ts3))
  | tr_break :
      tr_stmt Csyntax.Sbreak Sbreak
  | tr_continue :
      tr_stmt Csyntax.Scontinue Scontinue
  | tr_return_none :
      tr_stmt (Csyntax.Sreturn none) (Sreturn none)
  | tr_return_some : ∀ r s' a,
      tr_expression ce r s' a →
      tr_stmt (Csyntax.Sreturn (some r)) (Ssequence s' (Sreturn (some a)))
  | tr_switch : ∀ r ls s' a tls,
      tr_expression ce r s' a →
      tr_lblstmts ls tls →
      tr_stmt (Csyntax.Sswitch r ls) (Ssequence s' (Sswitch a tls))
  | tr_label : ∀ lbl s ts,
      tr_stmt s ts →
      tr_stmt (Csyntax.Slabel lbl s) (Slabel lbl ts)
  | tr_goto : ∀ lbl,
      tr_stmt (Csyntax.Sgoto lbl) (Sgoto lbl)

inductive tr_lblstmts : Csyntax.labeled_statements → labeled_statements → Prop where
  | tr_ls_nil :
      tr_lblstmts Csyntax.LSnil LSnil
  | tr_ls_cons : ∀ c s ls ts tls,
      tr_stmt s ts →
      tr_lblstmts ls tls →
      tr_lblstmts (Csyntax.LScons c s ls) (LScons c ts tls)

end

/-! # Correctness proof with respect to the specification. -/

/-! ## Properties of the monad -/

theorem bind_inversion :
  ∀ (A B : Type) (f : mon A) (g : A → mon B) (y : B) (z1 z3 : generator) I,
  SimplExpr.bind f g z1 = result.Res y z3 I →
  ∃ x, ∃ z2, ∃ I1, ∃ I2,
  f z1 = result.Res x z2 I1 ∧ g x z2 = result.Res y z3 I2 := by
  intro A B f g y z1 z3 I h
  unfold SimplExpr.bind at h
  split at h
  next => cases h
  next x z2 I1 hx =>
    split at h
    next => cases h
    next y' z3' I2 hg =>
      cases h
      exact ⟨x, z2, I1, I2, hx, hg⟩

theorem bind2_inversion :
  ∀ (A B C : Type) (f : mon (A × B)) (g : A → B → mon C) (y : C) (z1 z3 : generator) I,
  SimplExpr.bind2 f g z1 = result.Res y z3 I →
  ∃ x1, ∃ x2, ∃ z2, ∃ I1, ∃ I2,
  f z1 = result.Res (x1, x2) z2 I1 ∧ g x1 x2 z2 = result.Res y z3 I2 := by
  intro A B C f g y z1 z3 I h
  obtain ⟨⟨x1, x2⟩, z2, I1, I2, P, Q⟩ := bind_inversion _ _ f _ y z1 z3 I h
  exact ⟨x1, x2, z2, I1, I2, P, Q⟩

-- Rocq: Ltac monadInv1 H := ...   (inversion of `bind`, `bind2`, `ret`, `error` equations)
-- Rocq: Ltac monadInv H := ...
-- (Lean: the proofs use `bind_inversion` and the private `mbind_inv` below directly.)

/-! ## Freshness and separation properties. -/

def within (id : AST.ident) (g1 g2 : generator) : Prop :=
  Ple (gen_next g1) id ∧ Plt id (gen_next g2)

theorem gensym_within :
  ∀ ty g1 id g2 I,
  gensym ty g1 = .Res id g2 I → within id g1 g2 := by
  intro ty g1 id g2 I h
  simp only [gensym, result.Res.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨Ple_refl _, Nat.lt_succ_self _⟩

theorem within_widen :
  ∀ id g1 g2 g1' g2',
  within id g1 g2 →
  Ple (gen_next g1') (gen_next g1) →
  Ple (gen_next g2) (gen_next g2') →
  within id g1' g2' := by
  intro id g1 g2 g1' g2' h h1 h2
  exact ⟨Nat.le_trans h1 h.1, Nat.lt_of_lt_of_le h.2 h2⟩

def contained (l : List AST.ident) (g1 g2 : generator) : Prop :=
  ∀ id, id ∈ l → within id g1 g2

theorem contained_nil :
  ∀ g1 g2, contained [] g1 g2 := by
  intro g1 g2 id h; cases h

theorem contained_widen :
  ∀ l g1 g2 g1' g2',
  contained l g1 g2 →
  Ple (gen_next g1') (gen_next g1) →
  Ple (gen_next g2) (gen_next g2') →
  contained l g1' g2' := by
  intro l g1 g2 g1' g2' h h1 h2 id hid
  exact within_widen id g1 g2 g1' g2' (h id hid) h1 h2

theorem contained_cons :
  ∀ id l g1 g2,
  within id g1 g2 → contained l g1 g2 → contained (id :: l) g1 g2 := by
  intro id l g1 g2 hid hl x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hid
  · exact hl x hx

theorem contained_app :
  ∀ l1 l2 g1 g2,
  contained l1 g1 g2 → contained l2 g1 g2 → contained (l1 ++ l2) g1 g2 := by
  intro l1 l2 g1 g2 h1 h2 x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

theorem contained_disjoint :
  ∀ g1 l1 g2 l2 g3,
  contained l1 g1 g2 → contained l2 g2 g3 → list_disjoint l1 l2 := by
  intro g1 l1 g2 l2 g3 h1 h2 x y hx hy hxy
  subst hxy
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h1 x hx).2 (h2 x hy).1)

theorem contained_notin :
  ∀ g1 l g2 id g3,
  contained l g1 g2 → within id g2 g3 → id ∉ l := by
  intro g1 l g2 id g3 hl hid hmem
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hl id hmem).2 hid.1)

-- Rocq: Hint Resolve gensym_within within_widen contained_widen
-- Rocq:              contained_cons contained_app contained_disjoint
-- Rocq:              contained_notin contained_nil
-- Rocq:              incl_refl incl_tl incl_app incl_appl incl_appr incl_same_head incl_cons
-- Rocq:              in_eq in_cons in_or_app
-- Rocq:              Ple_trans Ple_refl: gensym.

/-! ## Properties of destinations -/

def dest_below (dst : destination) (g : generator) : Prop :=
  match dst with
  | For_set sd => Plt (sd_temp sd) g.gen_next
  | _ => True

theorem dest_below_le :
  ∀ dst g1 g2,
  dest_below dst g1 → Ple g1.gen_next g2.gen_next → dest_below dst g2 := by
  intro dst g1 g2 h hle
  cases dst with
  | For_set sd => exact Nat.lt_of_lt_of_le h hle
  | _ => trivial

theorem dest_for_val_below : ∀ g, dest_below For_val g := by
  intro g; trivial

theorem dest_for_effect_below : ∀ g, dest_below For_effects g := by
  intro g; trivial

theorem dest_for_set_base_below : ∀ tmp tycast ty g1 g2,
  within tmp g1 g2 → dest_below (For_set (SDbase tycast ty tmp)) g2 := by
  intro tmp tycast ty g1 g2 h
  exact h.2

-- Rocq: Hint Resolve dest_below_le dest_for_set_base_below : gensym.
-- Rocq: Local Hint Resolve dest_for_val_below dest_for_effect_below : core.

/-! ## Properties of `temp_for_sd` -/

def good_temp_for_sd (ty : type) (tmp : AST.ident) (sd : set_destination) (g1 g2 g3 : generator) : Prop :=
     Plt (sd_temp sd) g1.gen_next
  ∧ Ple g1.gen_next g2.gen_next
  ∧ Ple g2.gen_next g3.gen_next
  ∧ if ty = sd_head_type sd then tmp = sd_temp sd else within tmp g2 g3

theorem temp_for_sd_charact : ∀ ty tmp sd g1 g2 g3 I,
  dest_below (For_set sd) g1 →
  temp_for_sd ty sd g2 = .Res tmp g3 I →
  Ple g1.gen_next g2.gen_next →
  good_temp_for_sd ty tmp sd g1 g2 g3 := by
  intro ty tmp sd g1 g2 g3 I hbelow htemp hle
  unfold temp_for_sd at htemp
  unfold good_temp_for_sd
  split at htemp <;> rename_i heq
  · simp only [ret, result.Res.injEq] at htemp
    obtain ⟨rfl, rfl⟩ := htemp
    exact ⟨hbelow, hle, Ple_refl _, by simp [heq]⟩
  · have hw := gensym_within _ _ _ _ _ htemp
    exact ⟨hbelow, hle, Nat.le_trans hw.1 (Nat.le_of_lt hw.2), by simpa [heq] using hw⟩

theorem dest_for_set_cons_below : ∀ tycast ty tmp sd g1 g2 g3,
  good_temp_for_sd ty tmp sd g1 g2 g3 →
  dest_below (For_set (SDcons tycast ty tmp sd)) g3 := by
  intro tycast ty tmp sd g1 g2 g3 h
  simp only [dest_below, sd_temp]
  obtain ⟨P, Q, R, S⟩ := h
  split at S
  · subst tmp
    exact Nat.lt_of_lt_of_le P (Nat.le_trans Q R)
  · exact S.2

theorem sd_temp_notin :
  ∀ sd g1 g2 l, dest_below (For_set sd) g1 → contained l g1 g2 → sd_temp sd ∉ l := by
  intro sd g1 g2 l hbelow hl hmem
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hbelow (hl _ hmem).1)

def used_temp_for_sd (ty : type) (tmp : AST.ident) (sd : set_destination) : List AST.ident :=
  if ty = sd_head_type sd then [] else tmp :: []

theorem temp_for_sd_disj : ∀ tmp1 tmp2 ty t sd g1 g2 g3 g4,
  good_temp_for_sd ty t sd g1 g2 g3 →
  contained tmp1 g1 g2 →
  contained tmp2 g3 g4 →
  list_disjoint tmp1 (t :: tmp2) := by
  intro tmp1 tmp2 ty t sd g1 g2 g3 g4 hgood h1 h2
  obtain ⟨P, Q, R, S⟩ := hgood
  apply list_disjoint_cons_r
  · exact contained_disjoint g1 tmp1 g3 tmp2 g4 (contained_widen _ _ _ _ _ h1 (Ple_refl _) R) h2
  · split at S
    · subst t; exact sd_temp_notin sd g1 g2 tmp1 P h1
    · exact contained_notin g1 tmp1 g2 t g3 h1 S

theorem temp_for_sd_in : ∀ tmp ty t sd g1 g2 g3,
  good_temp_for_sd ty t sd g1 g2 g3 →
  t ∈ sd_temp sd :: (used_temp_for_sd ty t sd ++ tmp) := by
  intro tmp ty t sd g1 g2 g3 h
  obtain ⟨_, _, _, S⟩ := h
  unfold used_temp_for_sd
  split at S <;> simp_all

theorem temp_for_sd_contained : ∀ ty t sd g1 g2 g3,
  good_temp_for_sd ty t sd g1 g2 g3 →
  contained (used_temp_for_sd ty t sd) g2 g3 := by
  intro ty t sd g1 g2 g3 h
  obtain ⟨_, _, _, S⟩ := h
  unfold used_temp_for_sd
  by_cases heq : ty = sd_head_type sd
  · simp only [heq, if_true]; exact contained_nil g2 g3
  · simp only [heq, if_false] at S ⊢; exact contained_cons _ _ _ _ S (contained_nil g2 g3)

-- Rocq: Hint Resolve temp_for_sd_charact dest_for_set_cons_below
-- Rocq:              sd_temp_notin temp_for_sd_disj temp_for_sd_in temp_for_sd_contained: gensym.

/-! ## Correctness of the translation functions -/

theorem finish_meets_spec_1 :
  ∀ dst sl a sl' a',
  finish dst sl a = (sl', a') → sl' = sl ++ final dst a := by
  intro dst sl a sl' a' h
  cases dst <;> simp only [finish, final, Prod.mk.injEq, List.append_nil] at h ⊢ <;> exact h.1.symm

theorem finish_meets_spec_2 :
  ∀ dst sl a sl' a',
  finish dst sl a = (sl', a') → a' = a := by
  intro dst sl a sl' a' h
  cases dst <;> simp only [finish, Prod.mk.injEq] at h <;> exact h.2.symm

-- Rocq: Ltac UseFinish := ...   (rewrites with `finish_meets_spec_1/2` and `app_ass`)

def add_dest (dst : destination) (tmps : List AST.ident) :=
  match dst with
  | For_set sd => sd_temp sd :: tmps
  | _ => tmps

theorem add_dest_incl :
  ∀ dst tmps, tmps ⊆ add_dest dst tmps := by
  intro dst tmps
  cases dst with
  | For_set sd => exact List.subset_cons_self _ _
  | _ => exact List.Subset.refl _

theorem tr_expr_add_dest :
  ∀ le dst r sl a tmps,
  tr_expr ce le dst r sl a tmps →
  tr_expr ce le dst r sl a (add_dest dst tmps) := by
  intro le dst r sl a tmps h
  exact tr_expr_monotone ce _ _ _ _ _ tmps h _ (add_dest_incl dst tmps)

/- Lean: `is_bitfield_access` does not change the generator. -/
private theorem is_bitfield_access_aux_inv {fn : composite_env → AST.ident → members → res (Int × bitfield)}
    {id fld : AST.ident} {g g' : generator} {bf : bitfield} {I}
    (h : is_bitfield_access_aux ce fn id fld g = .Res bf g' I) :
    (∃ co ofs, (ce ! id) = some co ∧ fn ce fld (co_members co) = OK (ofs, bf)) ∧ g' = g := by
  unfold is_bitfield_access_aux at h
  cases hce : (ce ! id) with
  | none => simp [hce, error] at h
  | some co =>
      cases hoff : fn ce fld (co_members co) with
      | Error msg => simp [hce, hoff, error] at h
      | OK pair =>
          obtain ⟨ofs, bf'⟩ := pair
          simp only [hce, hoff, ret, result.Res.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨⟨co, ofs, rfl, hoff⟩, rfl⟩

private theorem is_bitfield_access_gen {l : expr} {g g' : generator} {bf : bitfield} {I}
    (h : is_bitfield_access ce l g = .Res bf g' I) : g' = g := by
  cases l with
  | Efield r f ty =>
      simp only [is_bitfield_access] at h
      cases hty : typeof r <;> simp only [hty] at h
      all_goals first
        | exact (is_bitfield_access_aux_inv ce h).2
        | simp [error] at h
  | _ => simp only [is_bitfield_access, ret, result.Res.injEq] at h; exact h.2.symm

theorem is_bitfield_access_meets_spec : ∀ l g bf g' I,
  is_bitfield_access ce l g = .Res bf g' I →
  tr_is_bitfield_access ce l bf := by
  intro l g bf g' I h
  cases l with
  | Efield r f ty =>
      simp only [is_bitfield_access] at h
      simp only [tr_is_bitfield_access]
      cases hty : typeof r <;> simp only [hty] at h ⊢
      all_goals first
        | (obtain ⟨⟨co, ofs, hco, hoff⟩, _⟩ := is_bitfield_access_aux_inv ce h
           exact ⟨co, ofs, hco, hoff⟩)
        | simp [error] at h
  | _ =>
      simp only [is_bitfield_access, ret, result.Res.injEq] at h
      simp only [tr_is_bitfield_access]; exact h.1.symm

theorem transl_valof_meets_spec :
  ∀ ty a g sl b g' I,
  transl_valof ce ty a g = .Res (sl, b) g' I →
  ∃ tmps, tr_rvalof ce ty a sl b tmps ∧ contained tmps g g' := by
  intro ty a g sl b g' I h
  unfold transl_valof at h
  split at h <;> rename_i hvol
  · obtain ⟨t, g1, I1, I2, hgen, hrest⟩ := bind_inversion _ _ _ _ _ _ _ _ h
    obtain ⟨bf, g2, I3, I4, hbf, hret⟩ := bind_inversion _ _ _ _ _ _ _ _ hrest
    simp only [ret, result.Res.injEq, Prod.mk.injEq] at hret
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
    have hg21 : g2 = g1 := is_bitfield_access_gen ce hbf
    subst g2
    refine ⟨t :: [], ?_, ?_⟩
    · exact .tr_rvalof_vol ty a t bf _ hvol (List.mem_singleton_self _)
        (is_bitfield_access_meets_spec ce a g1 bf g1 I3 hbf)
    · exact contained_cons _ _ _ _ (gensym_within _ _ _ _ _ hgen) (contained_nil _ _)
  · simp only [ret, result.Res.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨[], .tr_rvalof_nonvol ty a [] (by simpa using hvol), contained_nil _ _⟩

-- Rocq: Scheme expr_ind2 := Induction for Csyntax.expr Sort Prop
-- Rocq:   with exprlist_ind2 := Induction for Csyntax.exprlist Sort Prop.
-- Rocq: Combined Scheme expr_exprlist_ind from expr_ind2, exprlist_ind2.
/- Lean: the recursors of the mutual inductive `Csyntax.expr`/`Csyntax.exprlist`; the combined
scheme `expr_exprlist_ind` is the structural mutual recursion of `transl_meets_spec` below
(EXCEPTIONS.md). -/
noncomputable abbrev expr_ind2 := @Csyntax.expr.rec
noncomputable abbrev exprlist_ind2 := @Csyntax.exprlist.rec

/- Lean: proof automation standing for Rocq's `eauto with gensym` (the side conditions on
generators, temporaries and lists of temporaries of `transl_meets_spec`). -/
set_option hygiene false in
local macro "glia" : tactic =>
  `(tactic| ((try clear h1) <;> (try clear h2) <;> (try clear h3) <;> (try clear h4) <;>
      (try clear h5) <;> (try clear hg) <;> (try clear htemp) <;> (try clear hbf) <;>
      (try clear hf) <;> (try clear TR) <;> (try clear A) <;> (try clear C) <;> (try clear E) <;>
      (try simp only [CompCert.Coqlib.Plt, CompCert.Coqlib.Ple, CompCert.Coqlib.positive,
      CompCert.AST.ident, within] at *) <;> omega))

private theorem cw {l : List AST.ident} {g1 g2 g1' g2' : generator} (h : contained l g1 g2)
    (h1 : Ple g1'.gen_next g1.gen_next) (h2 : Ple g2.gen_next g2'.gen_next) : contained l g1' g2' :=
  contained_widen l g1 g2 g1' g2' h h1 h2

private theorem cdisj {l1 l2 : List AST.ident} {g1 g2 g3 g4 : generator} (h1 : contained l1 g1 g2)
    (h2 : contained l2 g3 g4) (h : Ple g2.gen_next g3.gen_next) : list_disjoint l1 l2 :=
  contained_disjoint g1 l1 g3 l2 g4 (contained_widen l1 g1 g2 g1 g3 h1 (Ple_refl _) h) h2

private theorem cnotin {l : List AST.ident} {g1 g2 g3 g4 : generator} {id : AST.ident}
    (hl : contained l g1 g2) (hid : within id g3 g4) (h : Ple g2.gen_next g3.gen_next) : id ∉ l :=
  contained_notin g1 l g3 id g4 (contained_widen l g1 g2 g1 g3 hl (Ple_refl _) h) hid

private theorem wwiden {id : AST.ident} {g1 g2 g1' g2' : generator} (h : within id g1 g2)
    (h1 : Ple g1'.gen_next g1.gen_next) (h2 : Ple g2.gen_next g2'.gen_next) : within id g1' g2' :=
  within_widen id g1 g2 g1' g2' h h1 h2

syntax "ctac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| ctac) => `(tactic| first
      | exact contained_nil _ _
      | ((apply cw <;> first | assumption | glia) <;> done)
      | ((apply wwiden <;> first | assumption | glia) <;> done)
      | ((apply contained_cons <;> ctac) <;> done)
      | ((apply contained_app <;> ctac) <;> done))

set_option hygiene false in
local macro "gs" : tactic => `(tactic| first
  | assumption
  | rfl
  | (apply cdisj <;> first | assumption | glia) <;> done
  | ((apply list_disjoint_cons_r <;> first
      | ((apply cdisj <;> first | assumption | glia) <;> done)
      | ((apply cnotin <;> first | assumption | glia) <;> done)
      | ((apply sd_temp_notin <;> assumption) <;> done)) <;> done)
  | ((apply cnotin <;> first | assumption | glia) <;> done)
  | (intro x hx; simp only [add_dest, sd_temp, List.mem_append, List.mem_cons] at hx ⊢;
     first
       | (simp [hx]; done)
       | (rcases hx with hx | hx <;> simp [hx]; done)
       | (rcases hx with hx | hx | hx <;> simp [hx]; done)
       | (rcases hx with hx | hx | hx | hx <;> simp [hx]; done))
  | (simp [add_dest, sd_temp]; done))

/- Lean: `bind` in the `do` notation is `Bind.bind` of the `Monad mon` instance. -/
private theorem bind_eq_Res {A B : Type} (f : mon A) (g : A → mon B) (y : B) (z1 z3 : generator) I :
    (f >>= g) z1 = result.Res y z3 I ↔
    ∃ x z2 I1 I2, f z1 = result.Res x z2 I1 ∧ g x z2 = result.Res y z3 I2 := by
  constructor
  · exact bind_inversion A B f g y z1 z3 I
  · rintro ⟨x, z2, I1, I2, h1, h2⟩
    show SimplExpr.bind f g z1 = _
    simp only [SimplExpr.bind, h1, h2]

private theorem error_ne_Res {A : Type} (msg : Errors.errmsg) (y : A) (z1 z3 : generator) I :
    error msg z1 = result.Res y z3 I ↔ False := by
  simp [error]

private theorem ret_eq_Res {A : Type} (x y : A) (z1 z3 : generator) I :
    ret x z1 = result.Res y z3 I ↔ x = y ∧ z1 = z3 := by
  simp [ret]

set_option hygiene false in
local macro "fin" h:ident : tactic => `(tactic|
  ((try (dsimp only at *)); have e1 := finish_meets_spec_1 _ _ _ _ _ $h;
   have e2 := finish_meets_spec_2 _ _ _ _ _ $h; subst sl; subst a))

set_option maxHeartbeats 4000000 in
mutual

/- Lean: the two components of Rocq's `transl_meets_spec`, proved by mutual structural
recursion on the expression (Rocq: `expr_exprlist_ind`). -/
private theorem tms_expr :
    ∀ r dst g sl a g' I,
    transl_expr ce dst r g = .Res (sl, a) g' I →
    dest_below dst g →
    ∃ tmps, (∀ le, tr_expr ce le dst r sl a (add_dest dst tmps)) ∧ contained tmps g g' := by
  intro r dst g sl a g' I h hbelow
  cases r with
  | Eval v ty =>
      -- val
      cases v <;> simp only [transl_expr, error_ne_Res, ret_eq_Res] at h
      all_goals
        obtain ⟨hf, rfl⟩ := h
        fin hf
        refine ⟨[], fun le => ?_, contained_nil _ _⟩
        cases dst
        · exact .tr_val_value le _ ty _ _ rfl (fun _ _ _ _ _ => by constructor)
        · exact .tr_val_effect le _ ty _ _
        · exact .tr_val_set le _ _ ty _ _ _ rfl (fun _ _ _ _ _ => by constructor)
  | Evar x ty =>
      simp only [transl_expr, ret_eq_Res] at h
      obtain ⟨hf, rfl⟩ := h
      fin hf
      exact ⟨[], fun le => .tr_var le dst x ty _, contained_nil _ _⟩
  | Efield r f ty =>
      simp only [transl_expr, bind_eq_Res, ret_eq_Res] at h
      obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, hf, rfl⟩ := h
      fin hf
      obtain ⟨tmp, A, B⟩ := tms_expr r For_val g sl1 a1 g1 I1 h1 trivial
      exact ⟨tmp, fun le => tr_expr_add_dest ce _ _ _ _ _ _ (.tr_field le dst r f ty sl1 a1 tmp (A le)), B⟩
  | Evalof l ty =>
      simp only [transl_expr, bind_eq_Res, ret_eq_Res] at h
      obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, ⟨sl2, a2⟩, g2, I3, I4, h2, hf, rfl⟩ := h
      fin hf
      obtain ⟨tmp1, A, B⟩ := tms_expr l For_val g sl1 a1 g1 I1 h1 trivial
      obtain ⟨tmp2, C, D⟩ := transl_valof_meets_spec ce _ _ _ _ _ _ _ h2
      refine ⟨tmp1 ++ tmp2, fun le => ?_, by ctac⟩
      rw [List.append_assoc]
      apply tr_expr_add_dest
      exact .tr_valof le dst l ty _ sl1 a1 tmp1 sl2 a2 tmp2 (A le) C (by gs) (by gs) (by gs)
  | Ederef r ty =>
      simp only [transl_expr, bind_eq_Res, ret_eq_Res] at h
      obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, hf, rfl⟩ := h
      fin hf
      obtain ⟨tmp, A, B⟩ := tms_expr r For_val g sl1 a1 g1 I1 h1 trivial
      exact ⟨tmp, fun le => tr_expr_add_dest ce _ _ _ _ _ _ (.tr_deref le dst r ty sl1 a1 tmp (A le)), B⟩
  | Eaddrof l ty =>
      simp only [transl_expr, bind_eq_Res, ret_eq_Res] at h
      obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, hf, rfl⟩ := h
      fin hf
      obtain ⟨tmp, A, B⟩ := tms_expr l For_val g sl1 a1 g1 I1 h1 trivial
      exact ⟨tmp, fun le => tr_expr_add_dest ce _ _ _ _ _ _ (.tr_addrof le dst l ty tmp sl1 a1 (A le)), B⟩
  | Eunop op r ty =>
      simp only [transl_expr, bind_eq_Res, ret_eq_Res] at h
      obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, hf, rfl⟩ := h
      fin hf
      obtain ⟨tmp, A, B⟩ := tms_expr r For_val g sl1 a1 g1 I1 h1 trivial
      exact ⟨tmp, fun le => tr_expr_add_dest ce _ _ _ _ _ _ (.tr_unop le dst op r ty tmp sl1 a1 (A le)), B⟩
  | Ebinop op r1 r2 ty =>
      simp only [transl_expr, bind_eq_Res, ret_eq_Res] at h
      obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, ⟨sl2, a2⟩, g2, I3, I4, h2, hf, rfl⟩ := h
      fin hf
      obtain ⟨tmp1, A, B⟩ := tms_expr r1 For_val g sl1 a1 g1 I1 h1 trivial
      obtain ⟨tmp2, C, D⟩ := tms_expr r2 For_val g1 sl2 a2 g2 I3 h2 trivial
      refine ⟨tmp1 ++ tmp2, fun le => ?_, by ctac⟩
      rw [List.append_assoc]
      apply tr_expr_add_dest
      exact .tr_binop le dst op r1 r2 ty sl1 a1 tmp1 sl2 a2 tmp2 _ (A le) (C le) (by gs) (by gs) (by gs)
  | Ecast r ty =>
      cases dst with
      | For_val =>
          simp only [transl_expr, bind_eq_Res, ret_eq_Res] at h
          obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, hf, rfl⟩ := h
          fin hf
          obtain ⟨tmp, A, B⟩ := tms_expr r For_val g sl1 a1 g1 I1 h1 trivial
          exact ⟨tmp, fun le => .tr_cast_val le For_val r ty sl1 a1 tmp (A le), B⟩
      | For_effects =>
          simp only [transl_expr] at h
          obtain ⟨tmp, A, B⟩ := tms_expr r For_effects g sl a g' I h trivial
          exact ⟨tmp, fun le => .tr_cast_effects le r ty sl _ a tmp (A le), B⟩
      | For_set sd =>
          simp only [transl_expr, bind_eq_Res, ret_eq_Res] at h
          obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, hf, rfl⟩ := h
          fin hf
          obtain ⟨tmp, A, B⟩ := tms_expr r For_val g sl1 a1 g1 I1 h1 trivial
          exact ⟨tmp, fun le => tr_expr_add_dest ce _ _ _ _ _ _
            (.tr_cast_val le (For_set sd) r ty sl1 a1 tmp (A le)), B⟩
  | Eseqand r1 r2 ty =>
      cases dst with
      | For_val =>
          simp only [transl_expr, bind_eq_Res, ret_eq_Res, Prod.mk.injEq] at h
          obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, t, g2, I3, I4, hg, ⟨sl2, a2⟩, g3, I5, I6, h2,
            ⟨rfl, rfl⟩, rfl⟩ := h
          have ht := gensym_within _ _ _ _ _ hg
          obtain ⟨tmp1, A, B⟩ := tms_expr r1 For_val g sl1 a1 g1 I1 h1 trivial
          obtain ⟨tmp2, C, D⟩ := tms_expr r2 _ g2 sl2 a2 g3 I5 h2
            (dest_for_set_base_below t _ _ g1 g2 ht)
          refine ⟨t :: (tmp1 ++ tmp2), fun le => ?_, by ctac⟩
          exact .tr_seqand_val le r1 r2 ty sl1 a1 tmp1 t sl2 a2 _ _ (A le) (C le)
            (by gs) (by gs) (by gs) (by gs)
      | For_effects =>
          simp only [transl_expr, bind_eq_Res, ret_eq_Res, Prod.mk.injEq] at h
          obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, ⟨sl2, a2⟩, g2, I3, I4, h2, ⟨rfl, rfl⟩, rfl⟩ := h
          obtain ⟨tmp1, A, B⟩ := tms_expr r1 For_val g sl1 a1 g1 I1 h1 trivial
          obtain ⟨tmp2, C, D⟩ := tms_expr r2 For_effects g1 sl2 a2 g2 I3 h2 trivial
          refine ⟨tmp1 ++ tmp2, fun le => ?_, by ctac⟩
          exact .tr_seqand_effects le r1 r2 ty sl1 a1 tmp1 sl2 a2 tmp2 _ _ (A le) (C le)
            (by gs) (by gs) (by gs)
      | For_set sd =>
          simp only [transl_expr, bind_eq_Res, ret_eq_Res, Prod.mk.injEq] at h
          obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, t, g2, I3, I4, htemp, ⟨sl2, a2⟩, g3, I5, I6, h2,
            ⟨rfl, rfl⟩, rfl⟩ := h
          obtain ⟨tmp1, A, B⟩ := tms_expr r1 For_val g sl1 a1 g1 I1 h1 trivial
          have hgood := temp_for_sd_charact _ _ _ _ _ _ _ hbelow htemp I1
          obtain ⟨tmp2, C, D⟩ := tms_expr r2 _ g2 sl2 a2 g3 I5 h2
            (dest_for_set_cons_below _ _ _ _ _ _ _ hgood)
          have hu := temp_for_sd_contained _ _ _ _ _ _ hgood
          have hdisj := temp_for_sd_disj tmp1 tmp2 _ _ _ _ _ _ _ hgood B D
          refine ⟨used_temp_for_sd ty t sd ++ (tmp1 ++ tmp2), fun le => ?_, by ctac⟩
          refine .tr_seqand_set le sd r1 r2 ty sl1 a1 tmp1 t sl2 a2 (t :: tmp2) _ _ (A le) (C le)
            hdisj ?_ ?_ ?_
          · intro x hx; simp [add_dest, hx]
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact temp_for_sd_in _ _ _ _ _ _ _ hgood
            · simp [add_dest, hx]
          · exact temp_for_sd_in _ _ _ _ _ _ _ hgood
  | Eseqor r1 r2 ty =>
      cases dst with
      | For_val =>
          simp only [transl_expr, bind_eq_Res, ret_eq_Res, Prod.mk.injEq] at h
          obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, t, g2, I3, I4, hg, ⟨sl2, a2⟩, g3, I5, I6, h2,
            ⟨rfl, rfl⟩, rfl⟩ := h
          have ht := gensym_within _ _ _ _ _ hg
          obtain ⟨tmp1, A, B⟩ := tms_expr r1 For_val g sl1 a1 g1 I1 h1 trivial
          obtain ⟨tmp2, C, D⟩ := tms_expr r2 _ g2 sl2 a2 g3 I5 h2
            (dest_for_set_base_below t _ _ g1 g2 ht)
          refine ⟨t :: (tmp1 ++ tmp2), fun le => ?_, by ctac⟩
          exact .tr_seqor_val le r1 r2 ty sl1 a1 tmp1 t sl2 a2 _ _ (A le) (C le)
            (by gs) (by gs) (by gs) (by gs)
      | For_effects =>
          simp only [transl_expr, bind_eq_Res, ret_eq_Res, Prod.mk.injEq] at h
          obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, ⟨sl2, a2⟩, g2, I3, I4, h2, ⟨rfl, rfl⟩, rfl⟩ := h
          obtain ⟨tmp1, A, B⟩ := tms_expr r1 For_val g sl1 a1 g1 I1 h1 trivial
          obtain ⟨tmp2, C, D⟩ := tms_expr r2 For_effects g1 sl2 a2 g2 I3 h2 trivial
          refine ⟨tmp1 ++ tmp2, fun le => ?_, by ctac⟩
          exact .tr_seqor_effects le r1 r2 ty sl1 a1 tmp1 sl2 a2 tmp2 _ _ (A le) (C le)
            (by gs) (by gs) (by gs)
      | For_set sd =>
          simp only [transl_expr, bind_eq_Res, ret_eq_Res, Prod.mk.injEq] at h
          obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, t, g2, I3, I4, htemp, ⟨sl2, a2⟩, g3, I5, I6, h2,
            ⟨rfl, rfl⟩, rfl⟩ := h
          obtain ⟨tmp1, A, B⟩ := tms_expr r1 For_val g sl1 a1 g1 I1 h1 trivial
          have hgood := temp_for_sd_charact _ _ _ _ _ _ _ hbelow htemp I1
          obtain ⟨tmp2, C, D⟩ := tms_expr r2 _ g2 sl2 a2 g3 I5 h2
            (dest_for_set_cons_below _ _ _ _ _ _ _ hgood)
          have hu := temp_for_sd_contained _ _ _ _ _ _ hgood
          have hdisj := temp_for_sd_disj tmp1 tmp2 _ _ _ _ _ _ _ hgood B D
          refine ⟨used_temp_for_sd ty t sd ++ (tmp1 ++ tmp2), fun le => ?_, by ctac⟩
          refine .tr_seqor_set le sd r1 r2 ty sl1 a1 tmp1 t sl2 a2 (t :: tmp2) _ _ (A le) (C le)
            hdisj ?_ ?_ ?_
          · intro x hx; simp [add_dest, hx]
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact temp_for_sd_in _ _ _ _ _ _ _ hgood
            · simp [add_dest, hx]
          · exact temp_for_sd_in _ _ _ _ _ _ _ hgood
  | Econdition r1 r2 r3 ty =>
      cases dst with
      | For_val =>
          simp only [transl_expr, bind_eq_Res, ret_eq_Res, Prod.mk.injEq] at h
          obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, t, g2, I3, I4, hg, ⟨sl2, a2⟩, g3, I5, I6, h2,
            ⟨sl3, a3⟩, g4, I7, I8, h3, ⟨rfl, rfl⟩, rfl⟩ := h
          have ht := gensym_within _ _ _ _ _ hg
          obtain ⟨tmp1, A, B⟩ := tms_expr r1 For_val g sl1 a1 g1 I1 h1 trivial
          obtain ⟨tmp2, C, D⟩ := tms_expr r2 _ g2 sl2 a2 g3 I5 h2
            (dest_for_set_base_below t _ _ g1 g2 ht)
          obtain ⟨tmp3, E, F⟩ := tms_expr r3 _ g3 sl3 a3 g4 I7 h3
            (dest_below_le _ g2 g3 (dest_for_set_base_below t _ _ g1 g2 ht) I5)
          refine ⟨t :: (tmp1 ++ (tmp2 ++ tmp3)), fun le => ?_, by ctac⟩
          exact .tr_condition_val le r1 r2 r3 ty sl1 a1 tmp1 sl2 a2 _ sl3 a3 _ t _ (A le) (C le)
            (E le) (by gs) (by gs) (by gs) (by gs) (by gs) (by gs)
      | For_effects =>
          simp only [transl_expr, bind_eq_Res, ret_eq_Res, Prod.mk.injEq] at h
          obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, ⟨sl2, a2⟩, g2, I3, I4, h2,
            ⟨sl3, a3⟩, g3, I5, I6, h3, ⟨rfl, rfl⟩, rfl⟩ := h
          obtain ⟨tmp1, A, B⟩ := tms_expr r1 For_val g sl1 a1 g1 I1 h1 trivial
          obtain ⟨tmp2, C, D⟩ := tms_expr r2 For_effects g1 sl2 a2 g2 I3 h2 trivial
          obtain ⟨tmp3, E, F⟩ := tms_expr r3 For_effects g2 sl3 a3 g3 I5 h3 trivial
          refine ⟨tmp1 ++ (tmp2 ++ tmp3), fun le => ?_, by ctac⟩
          exact .tr_condition_effects le r1 r2 r3 ty sl1 a1 tmp1 sl2 a2 tmp2 sl3 a3 tmp3 _ _
            (A le) (C le) (E le) (by gs) (by gs) (by gs) (by gs) (by gs)
      | For_set sd =>
          simp only [transl_expr, bind_eq_Res, ret_eq_Res, Prod.mk.injEq] at h
          obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, t, g2, I3, I4, htemp, ⟨sl2, a2⟩, g3, I5, I6, h2,
            ⟨sl3, a3⟩, g4, I7, I8, h3, ⟨rfl, rfl⟩, rfl⟩ := h
          obtain ⟨tmp1, A, B⟩ := tms_expr r1 For_val g sl1 a1 g1 I1 h1 trivial
          have hgood := temp_for_sd_charact _ _ _ _ _ _ _ hbelow htemp I1
          have hb2 := dest_for_set_cons_below ty _ _ _ _ _ _ hgood
          obtain ⟨tmp2, C, D⟩ := tms_expr r2 _ g2 sl2 a2 g3 I5 h2 hb2
          obtain ⟨tmp3, E, F⟩ := tms_expr r3 _ g3 sl3 a3 g4 I7 h3 (dest_below_le _ g2 g3 hb2 I5)
          have hu := temp_for_sd_contained _ _ _ _ _ _ hgood
          have hdisj2 := temp_for_sd_disj tmp1 tmp2 _ _ _ _ _ _ _ hgood B D
          have hdisj3 := temp_for_sd_disj tmp1 tmp3 _ _ _ _ _ _ g4 hgood B (cw F I5 (Ple_refl _))
          refine ⟨used_temp_for_sd ty t sd ++ (tmp1 ++ (tmp2 ++ tmp3)), fun le => ?_, by ctac⟩
          refine .tr_condition_set le sd t r1 r2 r3 ty sl1 a1 tmp1 sl2 a2 (t :: tmp2) sl3 a3
            (t :: tmp3) _ _ (A le) (C le) (E le) hdisj2 hdisj3 ?_ ?_ ?_ ?_
          · intro x hx; simp [add_dest, hx]
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact temp_for_sd_in _ _ _ _ _ _ _ hgood
            · simp [add_dest, hx]
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact temp_for_sd_in _ _ _ _ _ _ _ hgood
            · simp [add_dest, hx]
          · exact temp_for_sd_in _ _ _ _ _ _ _ hgood
  | Esizeof ty' ty =>
      simp only [transl_expr, ret_eq_Res] at h
      obtain ⟨hf, rfl⟩ := h
      fin hf
      exact ⟨[], fun le => .tr_sizeof le dst ty' ty _, contained_nil _ _⟩
  | Ealignof ty' ty =>
      simp only [transl_expr, ret_eq_Res] at h
      obtain ⟨hf, rfl⟩ := h
      fin hf
      exact ⟨[], fun le => .tr_alignof le dst ty' ty _, contained_nil _ _⟩
  | Eassign l r ty =>
      simp only [transl_expr, bind_eq_Res] at h
      obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, ⟨sl2, a2⟩, g2, I3, I4, h2, bf, g3, I5, I6, hbf, h4⟩ := h
      have hg3 : g3 = g2 := is_bitfield_access_gen ce hbf
      subst hg3
      have hbf' := is_bitfield_access_meets_spec ce _ _ _ _ _ hbf
      obtain ⟨tmp1, A, B⟩ := tms_expr l For_val g sl1 a1 g1 I1 h1 trivial
      obtain ⟨tmp2, C, D⟩ := tms_expr r For_val g1 sl2 a2 g3 I3 h2 trivial
      cases dst with
      | For_val =>
          simp only [bind_eq_Res, ret_eq_Res] at h4
          obtain ⟨t, g4, I7, I8, hg, hf, rfl⟩ := h4
          fin hf
          have ht := gensym_within _ _ _ _ _ hg
          refine ⟨t :: (tmp1 ++ tmp2), fun le => ?_, by ctac⟩
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact .tr_assign_val le For_val l r ty sl1 a1 tmp1 sl2 a2 tmp2 t _ _ _ bf (A le) (C le)
            (by gs) (by gs) (by gs) (by gs) (by gs) (by gs) rfl rfl hbf'
      | For_effects =>
          simp only [ret_eq_Res, Prod.mk.injEq] at h4
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
          refine ⟨tmp1 ++ tmp2, fun le => ?_, by ctac⟩
          exact .tr_assign_effects le l r ty sl1 a1 tmp1 sl2 a2 tmp2 bf _ _ (A le) (C le)
            (by gs) (by gs) (by gs) hbf'
      | For_set sd =>
          simp only [bind_eq_Res, ret_eq_Res] at h4
          obtain ⟨t, g4, I7, I8, hg, hf, rfl⟩ := h4
          fin hf
          have ht := gensym_within _ _ _ _ _ hg
          refine ⟨t :: (tmp1 ++ tmp2), fun le => ?_, by ctac⟩
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact .tr_assign_val le (For_set sd) l r ty sl1 a1 tmp1 sl2 a2 tmp2 t _ _ _ bf (A le) (C le)
            (by gs) (by gs) (by gs) (by gs) (by gs) (by gs) rfl rfl hbf'
  | Eassignop op l r tyres ty =>
      simp only [transl_expr, bind_eq_Res] at h
      obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, ⟨sl2, a2⟩, g2, I3, I4, h2, ⟨sl3, a3⟩, g3, I5, I6, h3,
        bf, g4, I7, I8, hbf, h5⟩ := h
      have hg4 : g4 = g3 := is_bitfield_access_gen ce hbf
      subst hg4
      have hbf' := is_bitfield_access_meets_spec ce _ _ _ _ _ hbf
      obtain ⟨tmp1, A, B⟩ := tms_expr l For_val g sl1 a1 g1 I1 h1 trivial
      obtain ⟨tmp2, C, D⟩ := tms_expr r For_val g1 sl2 a2 g2 I3 h2 trivial
      obtain ⟨tmp3, E, F⟩ := transl_valof_meets_spec ce _ _ _ _ _ _ _ h3
      cases dst with
      | For_val =>
          simp only [bind_eq_Res, ret_eq_Res] at h5
          obtain ⟨t, g5, I9, I10, hg, hf, rfl⟩ := h5
          fin hf
          have ht := gensym_within _ _ _ _ _ hg
          refine ⟨t :: (tmp1 ++ (tmp2 ++ tmp3)), fun le => ?_, by ctac⟩
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact .tr_assignop_val le For_val op l r tyres ty sl1 a1 tmp1 sl2 a2 tmp2 sl3 a3 tmp3 t bf
            _ _ (A le) (C le) E (by gs) (by gs) (by gs) (by gs) (by gs) (by gs) (by gs) (by gs)
            (by gs) (by gs) rfl hbf'
      | For_effects =>
          simp only [ret_eq_Res, Prod.mk.injEq] at h5
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h5
          refine ⟨tmp1 ++ (tmp2 ++ tmp3), fun le => ?_, by ctac⟩
          exact .tr_assignop_effects le op l r tyres ty _ sl1 a1 tmp1 sl2 a2 tmp2 bf sl3 a3 tmp3 _ _
            (A le) (C le) rfl E (by gs) (by gs) (by gs) (by gs) (by gs) (by gs) hbf'
      | For_set sd =>
          simp only [bind_eq_Res, ret_eq_Res] at h5
          obtain ⟨t, g5, I9, I10, hg, hf, rfl⟩ := h5
          fin hf
          have ht := gensym_within _ _ _ _ _ hg
          refine ⟨t :: (tmp1 ++ (tmp2 ++ tmp3)), fun le => ?_, by ctac⟩
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact .tr_assignop_val le (For_set sd) op l r tyres ty sl1 a1 tmp1 sl2 a2 tmp2 sl3 a3 tmp3
            t bf _ _ (A le) (C le) E (by gs) (by gs) (by gs) (by gs) (by gs) (by gs) (by gs)
            (by gs) (by gs) (by gs) rfl hbf'
  | Epostincr id l ty =>
      simp only [transl_expr, bind_eq_Res] at h
      obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, bf, g2, I3, I4, hbf, h3⟩ := h
      have hg2 : g2 = g1 := is_bitfield_access_gen ce hbf
      subst hg2
      have hbf' := is_bitfield_access_meets_spec ce _ _ _ _ _ hbf
      obtain ⟨tmp1, A, B⟩ := tms_expr l For_val g sl1 a1 g2 I1 h1 trivial
      cases dst with
      | For_val =>
          simp only [bind_eq_Res, ret_eq_Res] at h3
          obtain ⟨t, g3, I5, I6, hg, hf, rfl⟩ := h3
          fin hf
          have ht := gensym_within _ _ _ _ _ hg
          refine ⟨t :: tmp1, fun le => ?_, by ctac⟩
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact .tr_postincr_val le For_val id l ty sl1 a1 tmp1 bf t _ _ (A le) (by gs) (by gs)
            (by gs) rfl hbf'
      | For_effects =>
          simp only [bind_eq_Res, ret_eq_Res, Prod.mk.injEq] at h3
          obtain ⟨⟨sl2, a2⟩, g3, I5, I6, h2, ⟨rfl, rfl⟩, rfl⟩ := h3
          obtain ⟨tmp2, C, D⟩ := transl_valof_meets_spec ce _ _ _ _ _ _ _ h2
          refine ⟨tmp1 ++ tmp2, fun le => ?_, by ctac⟩
          exact .tr_postincr_effects le id l ty _ sl1 a1 tmp1 sl2 a2 tmp2 bf _ _ (A le) C rfl
            (by gs) (by gs) (by gs) hbf'
      | For_set sd =>
          simp only [bind_eq_Res, ret_eq_Res] at h3
          obtain ⟨t, g3, I5, I6, hg, hf, rfl⟩ := h3
          fin hf
          have ht := gensym_within _ _ _ _ _ hg
          refine ⟨t :: tmp1, fun le => ?_, by ctac⟩
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact .tr_postincr_val le (For_set sd) id l ty sl1 a1 tmp1 bf t _ _ (A le) (by gs)
            (by gs) (by gs) rfl hbf'
  | Ecomma r1 r2 ty =>
      simp only [transl_expr, bind_eq_Res, ret_eq_Res, Prod.mk.injEq] at h
      obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, ⟨sl2, a2⟩, g2, I3, I4, h2, ⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨tmp1, A, B⟩ := tms_expr r1 For_effects g sl1 a1 g1 I1 h1 trivial
      obtain ⟨tmp2, C, D⟩ := tms_expr r2 dst g1 sl2 a2 g2 I3 h2 (dest_below_le dst g g1 hbelow I1)
      refine ⟨tmp1 ++ tmp2, fun le => ?_, by ctac⟩
      refine .tr_comma le dst r1 r2 ty sl1 a1 tmp1 sl2 a2 (add_dest dst tmp2) _ (A le) (C le) ?_ ?_ ?_
      · cases dst with
        | For_set sd =>
            apply list_disjoint_cons_r
            · exact cdisj B D (Ple_refl _)
            · exact sd_temp_notin sd g g1 tmp1 hbelow B
        | _ => exact cdisj B D (Ple_refl _)
      · intro x hx
        cases dst <;> simp only [add_dest, List.mem_append, List.mem_cons] at hx ⊢ <;> simp [hx]
      · intro x hx
        cases dst <;> simp only [add_dest, List.mem_append, List.mem_cons] at hx ⊢
        all_goals first | simp [hx] | (rcases hx with hx | hx <;> simp [hx])
  | Ecall r1 rl2 ty =>
      simp only [transl_expr, bind_eq_Res] at h
      obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, ⟨sl2, al2⟩, g2, I3, I4, h2, h3⟩ := h
      obtain ⟨tmp1, A, B⟩ := tms_expr r1 For_val g sl1 a1 g1 I1 h1 trivial
      obtain ⟨tmp2, C, D⟩ := tms_exprlist rl2 g1 sl2 al2 g2 I3 h2
      cases dst with
      | For_val =>
          simp only [bind_eq_Res, ret_eq_Res] at h3
          obtain ⟨t, g3, I5, I6, hg, hf, rfl⟩ := h3
          fin hf
          have ht := gensym_within _ _ _ _ _ hg
          refine ⟨t :: (tmp1 ++ tmp2), fun le => ?_, by ctac⟩
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact .tr_call_val le For_val r1 rl2 ty sl1 a1 tmp1 sl2 al2 tmp2 t _ (by gs) (A le)
            (C le) (by gs) (by gs) (by gs) (by gs)
      | For_effects =>
          simp only [ret_eq_Res, Prod.mk.injEq] at h3
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
          refine ⟨tmp1 ++ tmp2, fun le => ?_, by ctac⟩
          exact .tr_call_effects le r1 rl2 ty sl1 a1 tmp1 sl2 al2 tmp2 _ _ (A le) (C le)
            (by gs) (by gs) (by gs)
      | For_set sd =>
          simp only [bind_eq_Res, ret_eq_Res] at h3
          obtain ⟨t, g3, I5, I6, hg, hf, rfl⟩ := h3
          fin hf
          have ht := gensym_within _ _ _ _ _ hg
          refine ⟨t :: (tmp1 ++ tmp2), fun le => ?_, by ctac⟩
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact .tr_call_val le (For_set sd) r1 rl2 ty sl1 a1 tmp1 sl2 al2 tmp2 t _ (by gs) (A le)
            (C le) (by gs) (by gs) (by gs) (by gs)
  | Ebuiltin ef tyargs rl ty =>
      simp only [transl_expr, bind_eq_Res] at h
      obtain ⟨⟨sl1, al1⟩, g1, I1, I2, h1, h3⟩ := h
      obtain ⟨tmp1, A, B⟩ := tms_exprlist rl g sl1 al1 g1 I1 h1
      cases dst with
      | For_val =>
          simp only [bind_eq_Res, ret_eq_Res] at h3
          obtain ⟨t, g3, I5, I6, hg, hf, rfl⟩ := h3
          fin hf
          have ht := gensym_within _ _ _ _ _ hg
          refine ⟨t :: tmp1, fun le => ?_, by ctac⟩
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact .tr_builtin_val le For_val ef tyargs rl ty sl1 al1 tmp1 t _ (by gs) (A le)
            (by gs) (by gs)
      | For_effects =>
          simp only [ret_eq_Res, Prod.mk.injEq] at h3
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
          refine ⟨tmp1, fun le => ?_, B⟩
          exact .tr_builtin_effects le ef tyargs rl ty sl1 al1 tmp1 _ _ (A le) (List.Subset.refl _)
      | For_set sd =>
          simp only [bind_eq_Res, ret_eq_Res] at h3
          obtain ⟨t, g3, I5, I6, hg, hf, rfl⟩ := h3
          fin hf
          have ht := gensym_within _ _ _ _ _ hg
          refine ⟨t :: tmp1, fun le => ?_, by ctac⟩
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact .tr_builtin_val le (For_set sd) ef tyargs rl ty sl1 al1 tmp1 t _ (by gs) (A le)
            (by gs) (by gs)
  | Eloc b ofs bf ty =>
      simp [transl_expr, error_ne_Res] at h
  | Eparen r tycast ty =>
      simp [transl_expr, error_ne_Res] at h
termination_by structural r => r

private theorem tms_exprlist :
    ∀ rl g sl al g' I,
    transl_exprlist ce rl g = .Res (sl, al) g' I →
    ∃ tmps, (∀ le, tr_exprlist ce le rl sl al tmps) ∧ contained tmps g g' := by
  intro rl g sl al g' I h
  cases rl with
  | Enil =>
      simp only [transl_exprlist, ret_eq_Res, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨[], fun le => .tr_nil le [], contained_nil _ _⟩
  | Econs r1 rl2 =>
      simp only [transl_exprlist, bind_eq_Res, ret_eq_Res, Prod.mk.injEq] at h
      obtain ⟨⟨sl1, a1⟩, g1, I1, I2, h1, ⟨sl2, al2⟩, g2, I3, I4, h2, ⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨tmp1, A, B⟩ := tms_expr r1 For_val g sl1 a1 g1 I1 h1 trivial
      obtain ⟨tmp2, C, D⟩ := tms_exprlist rl2 g1 sl2 al2 g2 I3 h2
      refine ⟨tmp1 ++ tmp2, fun le => ?_, by ctac⟩
      exact .tr_cons le r1 rl2 sl1 a1 tmp1 sl2 al2 tmp2 _ (A le) (C le) (by gs) (by gs) (by gs)
termination_by structural rl => rl

end

theorem transl_meets_spec :
   (∀ r dst g sl a g' I,
    transl_expr ce dst r g = .Res (sl, a) g' I →
    dest_below dst g →
    ∃ tmps, (∀ le, tr_expr ce le dst r sl a (add_dest dst tmps)) ∧ contained tmps g g')
  ∧
   (∀ rl g sl al g' I,
    transl_exprlist ce rl g = .Res (sl, al) g' I →
    ∃ tmps, (∀ le, tr_exprlist ce le rl sl al tmps) ∧ contained tmps g g') :=
  ⟨tms_expr ce, tms_exprlist ce⟩

theorem transl_expr_meets_spec :
   ∀ r dst g sl a g' I,
   transl_expr ce dst r g = .Res (sl, a) g' I →
   dest_below dst g →
   ∃ tmps, ∀ ge e le m, tr_top ce ge e le m dst r sl a tmps := by
  intro r dst g sl a g' I h hb
  obtain ⟨tmps, A, _⟩ := (transl_meets_spec ce).1 r dst g sl a g' I h hb
  exact ⟨add_dest dst tmps, fun ge e le m => .tr_top_base _ _ _ _ _ (A le)⟩

/- Lean: the temporaries chosen by `transl_expr ce For_val`/`For_effects` are positive when the
generator starts at a positive identifier (used for the positivity premise of
`tr_expression_intro`, `tr_expr_stmt_intro`, `tr_if_intro`, CONVENTIONS P3). -/
private theorem transl_expr_meets_spec_pos :
   ∀ r dst g sl a g' I,
   0 < gen_next g →
   transl_expr ce dst r g = .Res (sl, a) g' I →
   dst = For_val ∨ dst = For_effects →
   ∃ tmps, (∀ ge e le m, tr_top ce ge e le m dst r sl a tmps) ∧ (∀ id, id ∈ tmps → 0 < id) := by
  intro r dst g sl a g' I hpos h hdst
  have hb : dest_below dst g := by rcases hdst with rfl | rfl <;> trivial
  obtain ⟨tmps, A, B⟩ := (transl_meets_spec ce).1 r dst g sl a g' I h hb
  refine ⟨add_dest dst tmps, fun ge e le m => .tr_top_base _ _ _ _ _ (A le), ?_⟩
  intro id hid
  have hid' : id ∈ tmps := by rcases hdst with rfl | rfl <;> exact hid
  exact Nat.lt_of_lt_of_le hpos (B id hid').1

theorem transl_expression_meets_spec :
  ∀ r g s a g' I,
  0 < gen_next g →
  transl_expression ce r g = .Res (s, a) g' I →
  tr_expression ce r s a := by
  intro r g s a g' I hpos h
  simp only [transl_expression, bind_eq_Res, ret_eq_Res, Prod.mk.injEq] at h
  obtain ⟨⟨sl, a'⟩, g1, I1, I2, h1, ⟨rfl, rfl⟩, rfl⟩ := h
  obtain ⟨tmps, A, B⟩ := transl_expr_meets_spec_pos ce _ _ _ _ _ _ _ hpos h1 (Or.inl rfl)
  exact .tr_expression_intro r sl a' tmps A B

theorem transl_expr_stmt_meets_spec :
  ∀ r g s g' I,
  0 < gen_next g →
  transl_expr_stmt ce r g = .Res s g' I →
  tr_expr_stmt ce r s := by
  intro r g s g' I hpos h
  simp only [transl_expr_stmt, bind_eq_Res, ret_eq_Res] at h
  obtain ⟨⟨sl, a'⟩, g1, I1, I2, h1, rfl, rfl⟩ := h
  obtain ⟨tmps, A, B⟩ := transl_expr_meets_spec_pos ce _ _ _ _ _ _ _ hpos h1 (Or.inr rfl)
  exact .tr_expr_stmt_intro r sl a' tmps A B

theorem transl_if_meets_spec :
  ∀ r s1 s2 g s g' I,
  0 < gen_next g →
  transl_if ce r s1 s2 g = .Res s g' I →
  tr_if ce r s1 s2 s := by
  intro r s1 s2 g s g' I hpos h
  simp only [transl_if, bind_eq_Res, ret_eq_Res] at h
  obtain ⟨⟨sl, a'⟩, g1, I1, I2, h1, rfl, rfl⟩ := h
  obtain ⟨tmps, A, B⟩ := transl_expr_meets_spec_pos ce _ _ _ _ _ _ _ hpos h1 (Or.inl rfl)
  exact .tr_if_intro r s1 s2 sl a' tmps A B

mutual

theorem transl_stmt_meets_spec :
  ∀ s g ts g' I, 0 < gen_next g → transl_stmt ce s g = .Res ts g' I → tr_stmt ce s ts := by
  intro s g ts g' I hpos TR
  cases s with
  | Sskip =>
      simp only [transl_stmt, ret_eq_Res] at TR
      obtain ⟨rfl, rfl⟩ := TR
      exact .tr_skip
  | Sdo e =>
      simp only [transl_stmt] at TR
      exact .tr_do e ts (transl_expr_stmt_meets_spec ce _ _ _ _ _ hpos TR)
  | Ssequence s1 s2 =>
      simp only [transl_stmt, bind_eq_Res, ret_eq_Res] at TR
      obtain ⟨ts1, g1, I1, I2, h1, ts2, g2, I3, I4, h2, rfl, rfl⟩ := TR
      exact .tr_seq s1 s2 ts1 ts2 (transl_stmt_meets_spec s1 _ _ _ _ hpos h1)
        (transl_stmt_meets_spec s2 _ _ _ _ (by glia) h2)
  | Sifthenelse e s1 s2 =>
      simp only [transl_stmt, bind_eq_Res] at TR
      obtain ⟨ts1, g1, I1, I2, h1, ts2, g2, I3, I4, h2, ⟨s', a⟩, g3, I5, I6, h3, h4⟩ := TR
      have T1 := transl_stmt_meets_spec s1 _ _ _ _ hpos h1
      have T2 := transl_stmt_meets_spec s2 _ _ _ _ (by glia) h2
      have T3 := transl_expression_meets_spec ce _ _ _ _ _ _ (by glia) h3
      split at h4 <;> rename_i hc <;> simp only [ret_eq_Res] at h4 <;> obtain ⟨rfl, rfl⟩ := h4
      · simp only [Bool.and_eq_true, decide_eq_true_iff] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact .tr_ifthenelse_empty e s' a T3
      · exact .tr_ifthenelse e s1 s2 s' a ts1 ts2 T3 T1 T2
  | Swhile e s1 =>
      simp only [transl_stmt, bind_eq_Res, ret_eq_Res] at TR
      obtain ⟨s', g1, I1, I2, h1, ts1, g2, I3, I4, h2, rfl, rfl⟩ := TR
      exact .tr_while e s1 s' ts1 (transl_if_meets_spec ce _ _ _ _ _ _ _ hpos h1)
        (transl_stmt_meets_spec s1 _ _ _ _ (by glia) h2)
  | Sdowhile e s1 =>
      simp only [transl_stmt, bind_eq_Res, ret_eq_Res] at TR
      obtain ⟨s', g1, I1, I2, h1, ts1, g2, I3, I4, h2, rfl, rfl⟩ := TR
      exact .tr_dowhile e s1 s' ts1 (transl_if_meets_spec ce _ _ _ _ _ _ _ hpos h1)
        (transl_stmt_meets_spec s1 _ _ _ _ (by glia) h2)
  | Sfor s1 e2 s3 s4 =>
      simp only [transl_stmt, bind_eq_Res] at TR
      obtain ⟨ts1, g1, I1, I2, h1, s', g2, I3, I4, h2, ts3, g3, I5, I6, h3, ts4, g4, I7, I8, h4,
        h5⟩ := TR
      have T1 := transl_stmt_meets_spec s1 _ _ _ _ hpos h1
      have T2 := transl_if_meets_spec ce _ _ _ _ _ _ _ (by glia) h2
      have T3 := transl_stmt_meets_spec s3 _ _ _ _ (by glia) h3
      have T4 := transl_stmt_meets_spec s4 _ _ _ _ (by glia) h4
      split at h5 <;> rename_i hc <;> simp only [ret_eq_Res] at h5 <;> obtain ⟨rfl, rfl⟩ := h5
      · simp only [decide_eq_true_iff] at hc
        subst hc
        exact .tr_for_1 e2 s3 s4 s' ts3 ts4 T2 T3 T4
      · simp only [decide_eq_true_iff] at hc
        exact .tr_for_2 s1 e2 s3 s4 s' ts1 ts3 ts4 T2 hc T1 T3 T4
  | Sbreak =>
      simp only [transl_stmt, ret_eq_Res] at TR
      obtain ⟨rfl, rfl⟩ := TR
      exact .tr_break
  | Scontinue =>
      simp only [transl_stmt, ret_eq_Res] at TR
      obtain ⟨rfl, rfl⟩ := TR
      exact .tr_continue
  | Sreturn o =>
      cases o with
      | none =>
          simp only [transl_stmt, ret_eq_Res] at TR
          obtain ⟨rfl, rfl⟩ := TR
          exact .tr_return_none
      | some e =>
          simp only [transl_stmt, bind_eq_Res, ret_eq_Res] at TR
          obtain ⟨⟨s', a⟩, g1, I1, I2, h1, rfl, rfl⟩ := TR
          exact .tr_return_some e s' a (transl_expression_meets_spec ce _ _ _ _ _ _ hpos h1)
  | Sswitch e ls =>
      simp only [transl_stmt, bind_eq_Res, ret_eq_Res] at TR
      obtain ⟨⟨s', a⟩, g1, I1, I2, h1, tls, g2, I3, I4, h2, rfl, rfl⟩ := TR
      exact .tr_switch e ls s' a tls (transl_expression_meets_spec ce _ _ _ _ _ _ hpos h1)
        (transl_lblstmt_meets_spec ls _ _ _ _ (by glia) h2)
  | Slabel lbl s1 =>
      simp only [transl_stmt, bind_eq_Res, ret_eq_Res] at TR
      obtain ⟨ts1, g1, I1, I2, h1, rfl, rfl⟩ := TR
      exact .tr_label lbl s1 ts1 (transl_stmt_meets_spec s1 _ _ _ _ hpos h1)
  | Sgoto lbl =>
      simp only [transl_stmt, ret_eq_Res] at TR
      obtain ⟨rfl, rfl⟩ := TR
      exact .tr_goto lbl
termination_by structural s => s

theorem transl_lblstmt_meets_spec :
  ∀ s g ts g' I, 0 < gen_next g → transl_lblstmt ce s g = .Res ts g' I → tr_lblstmts ce s ts := by
  intro s g ts g' I hpos TR
  cases s with
  | LSnil =>
      simp only [transl_lblstmt, ret_eq_Res] at TR
      obtain ⟨rfl, rfl⟩ := TR
      exact .tr_ls_nil
  | LScons c s1 ls =>
      simp only [transl_lblstmt, bind_eq_Res, ret_eq_Res] at TR
      obtain ⟨ts1, g1, I1, I2, h1, tls, g2, I3, I4, h2, rfl, rfl⟩ := TR
      exact .tr_ls_cons c s1 ls ts1 tls (transl_stmt_meets_spec s1 _ _ _ _ hpos h1)
        (transl_lblstmt_meets_spec ls _ _ _ _ (by glia) h2)
termination_by structural s => s

end

/-! Relational presentation for the transformation of functions, fundefs, and variables. -/

inductive tr_function : Csyntax.function → Clight.function → Prop where
  | tr_function_intro : ∀ f tf,
      tr_stmt ce f.fn_body tf.fn_body →
      fn_return tf = Csyntax.fn_return f →
      fn_callconv tf = Csyntax.fn_callconv f →
      fn_params tf = Csyntax.fn_params f →
      fn_vars tf = Csyntax.fn_vars f →
      tr_function f tf

/- Lean: Rocq's `transl_function_spec` holds for the global `first_unused_ident`; here it is
the file variable `first_unused_ident`, with the positivity premise `0 < first_unused_ident ()`
(CONVENTIONS P3: the temporaries start there). -/
theorem transl_function_spec :
  ∀ f tf,
  0 < first_unused_ident () →
  transl_function first_unused_ident ce f = OK tf →
  tr_function ce f tf := by
  intro f tf hpos h
  unfold transl_function at h
  cases T : transl_stmt ce (Csyntax.fn_body f) (initial_generator first_unused_ident ()) with
  | Err msg => simp [T] at h
  | Res tbody g I =>
      simp only [T, Errors.res.OK.injEq] at h
      subst h
      exact .tr_function_intro f _ (transl_stmt_meets_spec ce _ _ _ _ _ hpos T) rfl rfl rfl rfl

end SPEC

inductive tr_fundef (p : Csyntax.program) : Csyntax.fundef → Clight.fundef → Prop where
  | tr_internal : ∀ f tf,
      tr_function p.prog_comp_env f tf →
      tr_fundef p (.Internal f) (.Internal tf)
  | tr_external : ∀ ef targs tres cconv,
      tr_fundef p (.External ef targs tres cconv) (.External ef targs tres cconv)

theorem transl_fundef_spec :
  ∀ p fd tfd,
  0 < first_unused_ident () →
  transl_fundef first_unused_ident p.prog_comp_env fd = OK tfd →
  tr_fundef p fd tfd := by
  intro p fd tfd hpos h
  cases fd with
  | Internal f =>
      cases hf : transl_function first_unused_ident p.prog_comp_env f with
      | Error msg => simp [transl_fundef, hf] at h; cases h
      | OK tf =>
          simp only [transl_fundef, hf] at h
          cases h
          exact .tr_internal f tf (transl_function_spec _ _ f tf hpos hf)
  | External ef targs tres cc =>
      simp only [transl_fundef] at h
      cases h
      exact .tr_external ef targs tres cc

end CompCert.SimplExprspec

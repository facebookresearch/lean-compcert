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
import CompCert.cfrontend.Ctypes
import CompCert.cfrontend.Cop
import CompCert.cfrontend.Clight
import CompCert.driver.Compopts
import CompCert.x86.Conventions1

-- Lean port of CompCert 3.17 cfrontend/SimplLocals.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.SimplLocals

/-! Pulling local scalar variables whose address is not taken
  into temporary variables. -/

-- Rocq: From Coq Require Import FSets FSetAVL.
-- Rocq: Require Import Coqlib Ordered Errors.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Ctypes Cop Clight.
-- Rocq: Require Compopts Conventions1.
open CompCert.Coqlib CompCert.Ordered CompCert.Errors CompCert.AST CompCert.Linking CompCert.Ctypes
  CompCert.Cop CompCert.Clight
open CompCert.Maps

-- Rocq: Open Scope error_monad_scope.
-- Rocq: Open Scope string_scope.
-- Rocq: Open Scope list_scope.

/-! Lean: Rocq's `Module VSet := FSetAVL.Make(OrderedPositive)` is the port's finite set of
identifiers, a radix tree with unit payload (`PTree Unit`), with the operations of the FSet
interface that the pass and its proof use (`t`, `empty`, `mem`, `In`, `add`, `singleton`, `union`). The pass only
observes `VSet.mem`, so the outputs are those of the AVL sets (ADAPTATIONS.md). -/
def VSet : Type := PTree Unit

namespace VSet

abbrev t : Type := VSet

def empty : VSet := PTree.empty
def mem (id : AST.ident) (s : VSet) : Bool := (PTree.get id s).isSome
/-- The FSet membership predicate. -/
def In (id : AST.ident) (s : VSet) : Prop := mem id s = true
def add (id : AST.ident) (s : VSet) : VSet := PTree.set id () s
def singleton (id : AST.ident) : VSet := add id empty
def union (s1 s2 : VSet) : VSet :=
  (PTree.elements s1).foldl (fun acc (p : AST.ident × Unit) => add p.1 acc) s2

end VSet

/-- The set of local variables that can be lifted to temporaries,
  because they are scalar and their address is not taken. -/
abbrev compilenv := VSet.t

def is_liftable_var (cenv : compilenv) (a : expr) : Option AST.ident :=
  match a with
  | Evar id _ty => if VSet.mem id cenv then some id else none
  | _ => none

/-- Smart constructor for casts -/
def make_cast (a : expr) (tto : type) : expr :=
  match classify_cast (typeof a) tto with
  | cast_case_pointer => a
  | cast_case_i2i .I32 _ => a
  | cast_case_f2f => a
  | cast_case_s2s => a
  | cast_case_l2l => a
  | cast_case_struct _ _ => a
  | cast_case_union _ _ => a
  | cast_case_void => a
  | _ => Ecast a tto

/-! Insertion of debug annotations -/

def Sdebug_temp (id : AST.ident) (ty : type) :=
  Sbuiltin none (.EF_debug 2 id (typ_of_type ty :: []))
                (typeconv ty :: [])
                (Etempvar id ty :: [])

def Sdebug_var (id : AST.ident) (ty : type) :=
  Sbuiltin none (.EF_debug 5 id (AST.Tptr :: []))
                (Tpointer ty noattr :: [])
                (Eaddrof (Evar id ty) (Tpointer ty noattr) :: [])

def Sset_debug (id : AST.ident) (ty : type) (a : expr) :=
  if Compopts.debug ()
  then Ssequence (Sset id (make_cast a ty)) (Sdebug_temp id ty)
  else Sset id (make_cast a ty)

/-! Rewriting of expressions and statements. -/

def simpl_expr (cenv : compilenv) (a : expr) : expr :=
  match a with
  | Econst_int _ _ => a
  | Econst_float _ _ => a
  | Econst_single _ _ => a
  | Econst_long _ _ => a
  | Evar id ty => if VSet.mem id cenv then Etempvar id ty else Evar id ty
  | Etempvar id ty => Etempvar id ty
  | Ederef a1 ty => Ederef (simpl_expr cenv a1) ty
  | Eaddrof a1 ty => Eaddrof (simpl_expr cenv a1) ty
  | Eunop op a1 ty => Eunop op (simpl_expr cenv a1) ty
  | Ebinop op a1 a2 ty => Ebinop op (simpl_expr cenv a1) (simpl_expr cenv a2) ty
  | Ecast a1 ty => Ecast (simpl_expr cenv a1) ty
  | Efield a1 fld ty => Efield (simpl_expr cenv a1) fld ty
  | Esizeof _ _ => a
  | Ealignof _ _ => a

def simpl_exprlist (cenv : compilenv) (al : List expr) : List expr :=
  List.map (simpl_expr cenv) al

def check_temp (cenv : compilenv) (id : AST.ident) : res Unit :=
  if VSet.mem id cenv
  then Error (MSG "bad temporary " :: CTX id :: [])
  else OK ()

def check_opttemp (cenv : compilenv) (optid : Option AST.ident) : res Unit :=
  match optid with
  | some id => check_temp cenv id
  | none => OK ()

mutual

def simpl_stmt (cenv : compilenv) (s : statement) : res statement :=
  match s with
  | Sskip => OK Sskip
  | Sassign a1 a2 =>
      match is_liftable_var cenv a1 with
      | some id =>
          OK (Sset_debug id (typeof a1) (simpl_expr cenv a2))
      | none =>
          OK (Sassign (simpl_expr cenv a1) (simpl_expr cenv a2))
  | Sset id a => do
      let _x ← check_temp cenv id
      OK (Sset id (simpl_expr cenv a))
  | Scall optid a al => do
      let _x ← check_opttemp cenv optid
      OK (Scall optid (simpl_expr cenv a) (simpl_exprlist cenv al))
  | Sbuiltin optid ef tyargs al => do
      let _x ← check_opttemp cenv optid
      OK (Sbuiltin optid ef tyargs (simpl_exprlist cenv al))
  | Ssequence s1 s2 => do
      let s1' ← simpl_stmt cenv s1
      let s2' ← simpl_stmt cenv s2
      OK (Ssequence s1' s2')
  | Sifthenelse a s1 s2 => do
      let s1' ← simpl_stmt cenv s1
      let s2' ← simpl_stmt cenv s2
      OK (Sifthenelse (simpl_expr cenv a) s1' s2')
  | Sloop s1 s2 => do
      let s1' ← simpl_stmt cenv s1
      let s2' ← simpl_stmt cenv s2
      OK (Sloop s1' s2')
  | Sbreak => OK Sbreak
  | Scontinue => OK Scontinue
  | Sreturn opta => OK (Sreturn (option_map (simpl_expr cenv) opta))
  | Sswitch a ls => do
      let ls' ← simpl_lblstmt cenv ls
      OK (Sswitch (simpl_expr cenv a) ls')
  | Slabel lbl s => do
      let s' ← simpl_stmt cenv s
      OK (Slabel lbl s')
  | Sgoto lbl => OK (Sgoto lbl)

def simpl_lblstmt (cenv : compilenv) (ls : labeled_statements) : res labeled_statements :=
  match ls with
  | LSnil =>
      OK LSnil
  | LScons c s ls1 => do
      let s' ← simpl_stmt cenv s
      let ls1' ← simpl_lblstmt cenv ls1
      OK (LScons c s' ls1')

end

/-- Function parameters that are not lifted to temporaries must be
  stored in the corresponding local variable at function entry.
  The other function parameters may need to be normalized to their types,
  to support interoperability with code generated by other C compilers. -/
def store_params (cenv : compilenv) (params : List (AST.ident × type))
                      (s : statement) : statement :=
  match params with
  | [] => s
  | (id, ty) :: params' =>
      if VSet.mem id cenv then
        if Conventions1.parameter_needs_normalization (argtype_of_type ty)
        then Ssequence (Sset id (make_cast (Etempvar id ty) ty))
                       (store_params cenv params' s)
        else store_params cenv params' s
      else Ssequence (Sassign (Evar id ty) (Etempvar id ty))
                     (store_params cenv params' s)

/-! Compute the set of variables whose address is taken -/

def addr_taken_expr (a : expr) : VSet.t :=
  match a with
  | Econst_int _ _ => VSet.empty
  | Econst_float _ _ => VSet.empty
  | Econst_single _ _ => VSet.empty
  | Econst_long _ _ => VSet.empty
  | Evar _id _ty => VSet.empty
  | Etempvar _id _ty => VSet.empty
  | Ederef a1 _ty => addr_taken_expr a1
  | Eaddrof (Evar id _ty1) _ty => VSet.singleton id
  | Eaddrof a1 _ty => addr_taken_expr a1
  | Eunop _op a1 _ty => addr_taken_expr a1
  | Ebinop _op a1 a2 _ty => VSet.union (addr_taken_expr a1) (addr_taken_expr a2)
  | Ecast a1 _ty => addr_taken_expr a1
  | Efield a1 _fld _ty => addr_taken_expr a1
  | Esizeof _ _ => VSet.empty
  | Ealignof _ _ => VSet.empty

def addr_taken_exprlist (l : List expr) : VSet.t :=
  match l with
  | [] => VSet.empty
  | a :: l' => VSet.union (addr_taken_expr a) (addr_taken_exprlist l')

mutual

def addr_taken_stmt (s : statement) : VSet.t :=
  match s with
  | Sskip => VSet.empty
  | Sassign a b => VSet.union (addr_taken_expr a) (addr_taken_expr b)
  | Sset _id a => addr_taken_expr a
  | Scall _optid a bl => VSet.union (addr_taken_expr a) (addr_taken_exprlist bl)
  | Sbuiltin _optid _ef _tyargs bl => addr_taken_exprlist bl
  | Ssequence s1 s2 => VSet.union (addr_taken_stmt s1) (addr_taken_stmt s2)
  | Sifthenelse a s1 s2 =>
      VSet.union (addr_taken_expr a) (VSet.union (addr_taken_stmt s1) (addr_taken_stmt s2))
  | Sloop s1 s2 => VSet.union (addr_taken_stmt s1) (addr_taken_stmt s2)
  | Sbreak => VSet.empty
  | Scontinue => VSet.empty
  | Sreturn none => VSet.empty
  | Sreturn (some a) => addr_taken_expr a
  | Sswitch a ls => VSet.union (addr_taken_expr a) (addr_taken_lblstmt ls)
  | Slabel _lbl s => addr_taken_stmt s
  | Sgoto _lbl => VSet.empty

def addr_taken_lblstmt (ls : labeled_statements) : VSet.t :=
  match ls with
  | LSnil => VSet.empty
  | LScons _c s ls' => VSet.union (addr_taken_stmt s) (addr_taken_lblstmt ls')

end

/-- The compilation environment for a function is the set of local variables
  that are scalars and whose addresses are not taken. -/
def add_local_variable (atk : VSet.t) (id_ty : AST.ident × type)
                              (cenv : compilenv) : compilenv :=
  let (id, ty) := id_ty
  match access_mode ty with
  | By_value _chunk => if VSet.mem id atk then cenv else VSet.add id cenv
  | _ => cenv

def cenv_for (f : function) : compilenv :=
  let atk := addr_taken_stmt f.fn_body
  List.foldr (add_local_variable atk) VSet.empty (f.fn_params ++ f.fn_vars)

/-! Transform a function -/

def add_debug_var (id_ty : AST.ident × type) (s : statement) :=
  let (id, ty) := id_ty; Ssequence (Sdebug_var id ty) s

def add_debug_vars (vars : List (AST.ident × type)) (s : statement) :=
  if Compopts.debug ()
  then List.foldr add_debug_var s vars
  else s

def add_debug_param (id_ty : AST.ident × type) (s : statement) :=
  let (id, ty) := id_ty; Ssequence (Sdebug_temp id ty) s

def add_debug_params (params : List (AST.ident × type)) (s : statement) :=
  if Compopts.debug ()
  then List.foldr add_debug_param s params
  else s

def remove_lifted (cenv : compilenv) (vars : List (AST.ident × type)) :=
  List.filter (fun id_ty => !(VSet.mem (Prod.fst id_ty) cenv)) vars

def add_lifted (cenv : compilenv) (vars1 vars2 : List (AST.ident × type)) :=
  List.filter (fun id_ty => VSet.mem (Prod.fst id_ty) cenv) vars1 ++ vars2

/-- Lean: Rocq's `assertion A; B` is `if A then B else assertion_failed` (Errors.lean). -/
def transf_function (f : function) : res function :=
  let cenv := cenv_for f
  if @decide _ (list_disjoint_dec AST.ident_eq (var_names f.fn_params) (var_names f.fn_temps)) then do
    let body' ← simpl_stmt cenv f.fn_body
    let vars' := remove_lifted cenv (f.fn_params ++ f.fn_vars)
    let temps' := add_lifted cenv f.fn_vars f.fn_temps
    OK { fn_return := f.fn_return,
         fn_callconv := f.fn_callconv,
         fn_params := f.fn_params,
         fn_vars := vars',
         fn_temps := temps',
         fn_body := add_debug_params f.fn_params
                       (store_params cenv f.fn_params
                         (add_debug_vars vars' body')) }
  else assertion_failed

/-! Whole-program transformation -/

def transf_fundef (fd : fundef) : res fundef :=
  match fd with
  | .Internal f => do let tf ← transf_function f; OK (.Internal tf)
  | .External ef targs tres cconv => OK (.External ef targs tres cconv)

def transf_program (p : program) : res program := do
  let p1 ← AST.transform_partial_program transf_fundef (Ctypes.program_of_program p)
  OK { prog_defs := AST.prog_defs p1,
       prog_public := AST.prog_public p1,
       prog_main := AST.prog_main p1,
       prog_types := prog_types p,
       prog_comp_env := prog_comp_env p,
       prog_comp_env_eq := prog_comp_env_eq p }

end CompCert.SimplLocals

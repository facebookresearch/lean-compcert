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
import CompCert.common.Globalenvs
import CompCert.common.Smallstep
import CompCert.cfrontend.Ctypes
import CompCert.cfrontend.Cop
import CompCert.cfrontend.Csyntax
import CompCert.lean.support.ExtSpecTraceProps

-- Lean port of CompCert 3.17 cfrontend/Csem.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Csem

/-! Dynamic semantics for the Compcert C language -/

-- Rocq: Require Import Coqlib Errors Maps.
-- Rocq: Require Import Integers Floats Values AST Memory Builtins Events Globalenvs.
-- Rocq: Require Import Ctypes Cop Csyntax.
-- Rocq: Require Import Smallstep.
open CompCert.Coqlib CompCert.Errors CompCert.Maps CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.AST CompCert.Builtins CompCert.Events CompCert.Globalenvs CompCert.Ctypes CompCert.Cop
  CompCert.Csyntax CompCert.Smallstep

/-! # Operational semantics -/

/-- The semantics uses two environments.  The global environment
  maps names of functions and global variables to memory block references,
  and function pointers to their definitions.  (See module `Globalenvs`.)
  It also contains a composite environment, used by type-dependent operations. -/

structure genv where
  genv_genv : Globalenvs.Genv.t fundef type
  genv_cenv : composite_env

export genv (genv_genv genv_cenv)

-- Lean: Rocq's coercions `:>` from `genv` to its two components, and the symbol-environment view
-- used by the external calls (`Senv`, the port's `Senv.t`).
instance : Coe genv (Globalenvs.Genv.t fundef type) := ⟨genv.genv_genv⟩
instance : Coe genv composite_env := ⟨genv.genv_cenv⟩
instance : Coe genv Globalenvs.Senv.t where
  coe ge := Globalenvs.Genv.to_senv ge.genv_genv

def globalenv (p : program) : genv :=
  { genv_genv := Globalenvs.Genv.globalenv (program_of_program p), genv_cenv := p.prog_comp_env }

/-- The local environment maps local variables to block references and types.
  The current value of the variable is stored in the associated memory
  block. -/

abbrev env := PTree (Values.block × type)

/- map variable -> location & type -/

def empty_env : env := (PTree.empty)

section SEMANTICS

variable (ge : genv)

/-- `deref_loc ty m b ofs bf t v` computes the value of a datum
  of type `ty` residing in memory `m` at block `b`, offset `ofs`,
  and bitfield designation `bf`.
  If the type `ty` indicates an access by value, the corresponding
  memory load is performed.  If the type `ty` indicates an access by
  reference, the pointer `Vptr b ofs` is returned.  `v` is the value
  returned, and `t` the trace of observables (nonempty if this is
  a volatile access). -/

inductive deref_loc (ty : type) (m : Mem.mem) (b : Values.block) (ofs : Ptrofs) :
                                       bitfield → Events.trace → Values.val → Prop where
  | deref_loc_value (chunk : AST.memory_chunk) (v : Values.val) :
      access_mode ty = By_value chunk →
      type_is_volatile ty = false →
      Mem.loadv chunk m (.Vptr b ofs) = some v →
      deref_loc ty m b ofs Full Events.E0 v
  | deref_loc_volatile (chunk : AST.memory_chunk) (t : Events.trace) (v : Values.val) :
      access_mode ty = By_value chunk → type_is_volatile ty = true →
      Events.volatile_load ge chunk m b ofs t v →
      deref_loc ty m b ofs Full t v
  | deref_loc_reference :
      access_mode ty = By_reference →
      deref_loc ty m b ofs Full Events.E0 (.Vptr b ofs)
  | deref_loc_copy :
      access_mode ty = By_copy →
      deref_loc ty m b ofs Full Events.E0 (.Vptr b ofs)
  | deref_loc_bitfield (sz : intsize) (sg : signedness) (pos width : Int) (v : Values.val) :
      load_bitfield ty sz sg pos width m (.Vptr b ofs) v →
      deref_loc ty m b ofs (Bits sz sg pos width) Events.E0 v

/-- Symmetrically, `assign_loc ty m b ofs bf v t m' v'` returns the
  memory state after storing the value `v` in the datum
  of type `ty` residing in memory `m` at block `b`, offset `ofs`,
  and bitfield designation `bf`.
  This is allowed only if `ty` indicates an access by value or by copy.
  `m'` is the updated memory state and `t` the trace of observables
  (nonempty if this is a volatile store).
  `v'` is the result value of the assignment.  It is equal to `v`
  if `bf` is `Full`, and to `v` normalized to the width and signedness
  of the bitfield `bf` otherwise. -/

inductive assign_loc (ty : type) (m : Mem.mem) (b : Values.block) (ofs : Ptrofs) :
                              bitfield → Values.val → Events.trace → Mem.mem → Values.val → Prop where
  | assign_loc_value (v : Values.val) (chunk : AST.memory_chunk) (m' : Mem.mem) :
      access_mode ty = By_value chunk →
      type_is_volatile ty = false →
      Mem.storev chunk m (.Vptr b ofs) v = some m' →
      assign_loc ty m b ofs Full v Events.E0 m' v
  | assign_loc_volatile (v : Values.val) (chunk : AST.memory_chunk) (t : Events.trace) (m' : Mem.mem) :
      access_mode ty = By_value chunk → type_is_volatile ty = true →
      Events.volatile_store ge chunk m b ofs v t m' →
      assign_loc ty m b ofs Full v t m' v
  | assign_loc_copy (b' : Values.block) (ofs' : Ptrofs) (bytes : List Memdata.memval) (m' : Mem.mem) :
      access_mode ty = By_copy →
      (alignof_blockcopy ge ty ∣ Ptrofs.unsigned ofs') →
      (alignof_blockcopy ge ty ∣ Ptrofs.unsigned ofs) →
      (b' ≠ b ∨ Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs
              ∨ Ptrofs.unsigned ofs' + sizeof ge ty ≤ Ptrofs.unsigned ofs
              ∨ Ptrofs.unsigned ofs + sizeof ge ty ≤ Ptrofs.unsigned ofs') →
      Mem.loadbytes m b' (Ptrofs.unsigned ofs') (sizeof ge ty) = some bytes →
      Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = some m' →
      assign_loc ty m b ofs Full (.Vptr b' ofs') Events.E0 m' (.Vptr b' ofs')
  | assign_loc_bitfield (sz : intsize) (sg : signedness) (pos width : Int) (v : Values.val)
      (m' : Mem.mem) (v' : Values.val) :
      store_bitfield ty sz sg pos width m (.Vptr b ofs) v m' v' →
      assign_loc ty m b ofs (Bits sz sg pos width) v Events.E0 m' v'

-- Lean: Rocq's divisibility `(a | n)` and the port's boolean `zdivides` (D1) agree on the
-- alignment of block copies (1, 2, 4 or 8); used by the interpreter's proofs.
theorem alignof_blockcopy_zdivides_iff (ce : composite_env) (ty : type) (n : Int) :
    zdivides (alignof_blockcopy ce ty) n = true ↔ (alignof_blockcopy ce ty ∣ n) := by
  have ha : alignof_blockcopy ce ty ≠ 0 := Int.ne_of_gt (alignof_blockcopy_pos ce ty)
  simp only [zdivides, zmod, beq_iff_eq]
  exact ⟨Int.dvd_of_fmod_eq_zero, Int.fmod_eq_zero_of_dvd⟩

/-- Allocation of function-local variables.
  `alloc_variables e1 m1 vars e2 m2` allocates one memory block
  for each variable declared in `vars`, and associates the variable
  name with this block.  `e1` and `m1` are the initial local environment
  and memory state.  `e2` and `m2` are the final local environment
  and memory state. -/

inductive alloc_variables : env → Mem.mem →
                           List (AST.ident × type) →
                           env → Mem.mem → Prop where
  | alloc_variables_nil
      (e : env) (m : Mem.mem) :
      alloc_variables e m [] e m
  | alloc_variables_cons
      (e : env) (m : Mem.mem) (id : AST.ident) (ty : type) (vars : List (AST.ident × type)) (m1 : Mem.mem)
      (b1 : Values.block) (m2 : Mem.mem) (e2 : env) :
      Mem.alloc m 0 (sizeof ge ty) = (m1, b1) →
      alloc_variables (PTree.set id (b1, ty) e) m1 vars e2 m2 →
      alloc_variables e m ((id, ty) :: vars) e2 m2

/-- Initialization of local variables that are parameters to a function.
  `bind_parameters e m1 params args m2` stores the values `args`
  in the memory blocks corresponding to the variables `params`.
  `m1` is the initial memory state and `m2` the final memory state. -/

inductive bind_parameters (e : env) :
                           Mem.mem → List (AST.ident × type) → List Values.val →
                           Mem.mem → Prop where
  | bind_parameters_nil
      (m : Mem.mem) :
      bind_parameters e m [] [] m
  | bind_parameters_cons
      (m : Mem.mem) (id : AST.ident) (ty : type) (params : List (AST.ident × type)) (v1 : Values.val)
      (vl : List Values.val) (v1' : Values.val) (b : Values.block) (m1 m2 : Mem.mem) :
      PTree.get id e = some (b, ty) →
      assign_loc ge ty m b Ptrofs.zero Full v1 Events.E0 m1 v1' →
      bind_parameters e m1 params vl m2 →
      bind_parameters e m ((id, ty) :: params) (v1 :: vl) m2

/-- Return the list of blocks in the codomain of `e`, with low and high bounds. -/

def block_of_binding (id_b_ty : AST.ident × (Values.block × type)) : Values.block × Int × Int :=
  match id_b_ty with | (_, (b, ty)) => (b, 0, sizeof ge ty)

def blocks_of_env (e : env) : List (Values.block × Int × Int) :=
  List.map (block_of_binding ge) (PTree.elements e)

/-- Selection of the appropriate case of a `switch`, given the value `n`
  of the selector expression. -/

def select_switch_default (sl : labeled_statements) : labeled_statements :=
  match sl with
  | LSnil => sl
  | LScons none _s _sl' => sl
  | LScons (some _i) _s sl' => select_switch_default sl'

def select_switch_case (n : Int) (sl : labeled_statements) : Option labeled_statements :=
  match sl with
  | LSnil => none
  | LScons none _s sl' => select_switch_case n sl'
  | LScons (some c) _s sl' => if c = n then some sl else select_switch_case n sl'

def select_switch (n : Int) (sl : labeled_statements) : labeled_statements :=
  match select_switch_case n sl with
  | some sl' => sl'
  | none => select_switch_default sl

/-- Turn a labeled statement into a sequence -/

def seq_of_labeled_statement (sl : labeled_statements) : statement :=
  match sl with
  | LSnil => Sskip
  | LScons _ s sl' => Ssequence s (seq_of_labeled_statement sl')

/-- Extract the values from a list of function arguments -/

inductive cast_arguments (m : Mem.mem) : exprlist → List type → List Values.val → Prop where
  | cast_args_nil :
      cast_arguments m Enil [] []
  | cast_args_cons (v : Values.val) (ty : type) (el : exprlist) (targ1 : type) (targs : List type)
      (v1 : Values.val) (vl : List Values.val) :
      sem_cast v ty targ1 m = some v1 → cast_arguments m el targs vl →
      cast_arguments m (Econs (Eval v ty) el) (targ1 :: targs) (v1 :: vl)

/-! ## Reduction semantics for expressions -/

section EXPR

variable (e : env)

-- Lean: the external-call semantics, a parameter (`Events.v`'s `external_functions_sem` and
-- `inline_assembly_sem` are Rocq `Parameter`s; CONVENTIONS §4, P9).
variable (S : ExtSpec)

/-! The semantics of expressions follows the popular Wright-Felleisen style.
  It is a small-step semantics that reduces one redex at a time.
  We first define head reductions (at the top of an expression, then
  use reduction contexts to define reduction within an expression. -/

/-- Head reduction for l-values. -/

inductive lred : expr → Mem.mem → expr → Mem.mem → Prop where
  | red_var_local (x : AST.ident) (ty : type) (m : Mem.mem) (b : Values.block) :
      (e ! x) = some (b, ty) →
      lred (Evar x ty) m
           (Eloc b Ptrofs.zero Full ty) m
  | red_var_global (x : AST.ident) (ty : type) (m : Mem.mem) (b : Values.block) :
      (e ! x) = none →
      Globalenvs.Genv.find_symbol ge.genv_genv x = some b →
      lred (Evar x ty) m
           (Eloc b Ptrofs.zero Full ty) m
  | red_deref (b : Values.block) (ofs : Ptrofs) (ty1 ty : type) (m : Mem.mem) :
      lred (Ederef (Eval (.Vptr b ofs) ty1) ty) m
           (Eloc b ofs Full ty) m
  | red_field_struct (b : Values.block) (ofs : Ptrofs) (id : AST.ident) (co : composite) (a : attr)
      (f : AST.ident) (ty : type) (m : Mem.mem) (delta : Int) (bf : bitfield) :
      (ge.genv_cenv ! id) = some co →
      field_offset ge f (co_members co) = .OK (delta, bf) →
      lred (Efield (Eval (.Vptr b ofs) (Tstruct id a)) f ty) m
           (Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty) m
  | red_field_union (b : Values.block) (ofs : Ptrofs) (id : AST.ident) (co : composite) (a : attr)
      (f : AST.ident) (ty : type) (m : Mem.mem) (delta : Int) (bf : bitfield) :
      (ge.genv_cenv ! id) = some co →
      union_field_offset ge f (co_members co) = .OK (delta, bf) →
      lred (Efield (Eval (.Vptr b ofs) (Tunion id a)) f ty) m
           (Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty) m

/-- Head reductions for r-values -/

inductive rred : expr → Mem.mem → Events.trace → expr → Mem.mem → Prop where
  | red_rvalof (b : Values.block) (ofs : Ptrofs) (bf : bitfield) (ty : type) (m : Mem.mem) (t : Events.trace)
      (v : Values.val) :
      deref_loc ge ty m b ofs bf t v →
      rred (Evalof (Eloc b ofs bf ty) ty) m
         t (Eval v ty) m
  | red_addrof (b : Values.block) (ofs : Ptrofs) (ty1 ty : type) (m : Mem.mem) :
      rred (Eaddrof (Eloc b ofs Full ty1) ty) m
        Events.E0 (Eval (.Vptr b ofs) ty) m
  | red_unop (op : unary_operation) (v1 : Values.val) (ty1 ty : type) (m : Mem.mem) (v : Values.val) :
      sem_unary_operation op v1 ty1 m = some v →
      rred (Eunop op (Eval v1 ty1) ty) m
        Events.E0 (Eval v ty) m
  | red_binop (op : binary_operation) (v1 : Values.val) (ty1 : type) (v2 : Values.val) (ty2 ty : type)
      (m : Mem.mem) (v : Values.val) :
      sem_binary_operation ge op v1 ty1 v2 ty2 m = some v →
      rred (Ebinop op (Eval v1 ty1) (Eval v2 ty2) ty) m
        Events.E0 (Eval v ty) m
  | red_cast (ty : type) (v1 : Values.val) (ty1 : type) (m : Mem.mem) (v : Values.val) :
      sem_cast v1 ty1 ty m = some v →
      rred (Ecast (Eval v1 ty1) ty) m
        Events.E0 (Eval v ty) m
  | red_seqand_true (v1 : Values.val) (ty1 : type) (r2 : expr) (ty : type) (m : Mem.mem) :
      bool_val v1 ty1 m = some true →
      rred (Eseqand (Eval v1 ty1) r2 ty) m
        Events.E0 (Eparen r2 type_bool ty) m
  | red_seqand_false (v1 : Values.val) (ty1 : type) (r2 : expr) (ty : type) (m : Mem.mem) :
      bool_val v1 ty1 m = some false →
      rred (Eseqand (Eval v1 ty1) r2 ty) m
        Events.E0 (Eval (.Vint Int.zero) ty) m
  | red_seqor_true (v1 : Values.val) (ty1 : type) (r2 : expr) (ty : type) (m : Mem.mem) :
      bool_val v1 ty1 m = some true →
      rred (Eseqor (Eval v1 ty1) r2 ty) m
        Events.E0 (Eval (.Vint Int.one) ty) m
  | red_seqor_false (v1 : Values.val) (ty1 : type) (r2 : expr) (ty : type) (m : Mem.mem) :
      bool_val v1 ty1 m = some false →
      rred (Eseqor (Eval v1 ty1) r2 ty) m
        Events.E0 (Eparen r2 type_bool ty) m
  | red_condition (v1 : Values.val) (ty1 : type) (r1 r2 : expr) (ty : type) (b : Bool) (m : Mem.mem) :
      bool_val v1 ty1 m = some b →
      rred (Econdition (Eval v1 ty1) r1 r2 ty) m
        Events.E0 (Eparen (if b then r1 else r2) ty ty) m
  | red_sizeof (ty1 ty : type) (m : Mem.mem) :
      rred (Esizeof ty1 ty) m
        Events.E0 (Eval (Values.Vptrofs (Ptrofs.repr (sizeof ge ty1))) ty) m
  | red_alignof (ty1 ty : type) (m : Mem.mem) :
      rred (Ealignof ty1 ty) m
        Events.E0 (Eval (Values.Vptrofs (Ptrofs.repr (alignof ge ty1))) ty) m
  | red_assign (b : Values.block) (ofs : Ptrofs) (ty1 : type) (bf : bitfield) (v2 : Values.val) (ty2 : type)
      (m : Mem.mem) (v : Values.val) (t : Events.trace) (m' : Mem.mem) (v' : Values.val) :
      sem_cast v2 ty2 ty1 m = some v →
      assign_loc ge ty1 m b ofs bf v t m' v' →
      rred (Eassign (Eloc b ofs bf ty1) (Eval v2 ty2) ty1) m
         t (Eval v' ty1) m'
  | red_assignop (op : binary_operation) (b : Values.block) (ofs : Ptrofs) (ty1 : type) (bf : bitfield)
      (v2 : Values.val) (ty2 tyres : type) (m : Mem.mem) (t : Events.trace) (v1 : Values.val) :
      deref_loc ge ty1 m b ofs bf t v1 →
      rred (Eassignop op (Eloc b ofs bf ty1) (Eval v2 ty2) tyres ty1) m
         t (Eassign (Eloc b ofs bf ty1)
                    (Ebinop op (Eval v1 ty1) (Eval v2 ty2) tyres) ty1) m
  | red_postincr (id : incr_or_decr) (b : Values.block) (ofs : Ptrofs) (ty : type) (bf : bitfield)
      (m : Mem.mem) (t : Events.trace) (v1 : Values.val) (op : binary_operation) :
      deref_loc ge ty m b ofs bf t v1 →
      op = (match id with | .Incr => .Oadd | .Decr => .Osub) →
      rred (Epostincr id (Eloc b ofs bf ty) ty) m
         t (Ecomma (Eassign (Eloc b ofs bf ty)
                            (Ebinop op (Eval v1 ty)
                                       (Eval (.Vint Int.one) type_int32s)
                                       (incrdecr_type ty))
                           ty)
                   (Eval v1 ty) ty) m
  | red_comma (v : Values.val) (ty1 : type) (r2 : expr) (ty : type) (m : Mem.mem) :
      typeof r2 = ty →
      rred (Ecomma (Eval v ty1) r2 ty) m
        Events.E0 r2 m
  | red_paren (v1 : Values.val) (ty1 ty2 ty : type) (m : Mem.mem) (v : Values.val) :
      sem_cast v1 ty1 ty2 m = some v →
      rred (Eparen (Eval v1 ty1) ty2 ty) m
        Events.E0 (Eval v ty) m
  | red_builtin (ef : AST.external_function) (tyargs : List type) (el : exprlist) (ty : type)
      (m : Mem.mem) (vargs : List Values.val) (t : Events.trace) (vres : Values.val) (m' : Mem.mem) :
      cast_arguments m el tyargs vargs →
      Events.external_call S ef ge vargs m t vres m' →
      rred (Ebuiltin ef tyargs el ty) m
         t (Eval vres ty) m'

/-- Head reduction for function calls.
    (More exactly, identification of function calls that can reduce.) -/

inductive callred : expr → Mem.mem → fundef → List Values.val → type → Prop where
  | red_call (vf : Values.val) (tyf : type) (m : Mem.mem) (tyargs : List type) (tyres : type)
      (cconv : AST.calling_convention) (el : exprlist) (ty : type) (fd : fundef) (vargs : List Values.val) :
      Globalenvs.Genv.find_funct ge.genv_genv vf = some fd →
      cast_arguments m el tyargs vargs →
      type_of_fundef fd = Tfunction tyargs tyres cconv →
      classify_fun tyf = fun_case_f tyargs tyres cconv →
      callred (Ecall (Eval vf tyf) el ty) m
              fd vargs ty

/-- Reduction contexts.  In accordance with C's nondeterministic semantics,
  we allow reduction both to the left and to the right of a binary operator.
  To enforce C's notion of sequence point, reductions within a conditional
  `a ? b : c` can only take place in `a`, not in `b` nor `c`;
  reductions within a sequential "or" / "and" `a && b` or `a || b` can
  only take place in `a`, not in `b`;
  and reductions within a sequence `a, b` can only take place in `a`,
  not in `b`.

  Reduction contexts are represented by functions `C` from expressions
  to expressions, suitably constrained by the `context from to C`
  predicate below.  Contexts are "kinded" with respect to l-values and
  r-values: `from` is the kind of the hole in the context and `to` is
  the kind of the term resulting from filling the hole. -/

inductive kind : Type where | LV | RV
  deriving Repr, DecidableEq, Inhabited

export kind (LV RV)

mutual

inductive context : kind → kind → (expr → expr) → Prop where
  | ctx_top (k : kind) :
      context k k (fun x => x)
  | ctx_deref (k : kind) (C : expr → expr) (ty : type) :
      context k RV C → context k LV (fun x => Ederef (C x) ty)
  | ctx_field (k : kind) (C : expr → expr) (f : AST.ident) (ty : type) :
      context k RV C → context k LV (fun x => Efield (C x) f ty)
  | ctx_rvalof (k : kind) (C : expr → expr) (ty : type) :
      context k LV C → context k RV (fun x => Evalof (C x) ty)
  | ctx_addrof (k : kind) (C : expr → expr) (ty : type) :
      context k LV C → context k RV (fun x => Eaddrof (C x) ty)
  | ctx_unop (k : kind) (C : expr → expr) (op : unary_operation) (ty : type) :
      context k RV C → context k RV (fun x => Eunop op (C x) ty)
  | ctx_binop_left (k : kind) (C : expr → expr) (op : binary_operation) (e2 : expr) (ty : type) :
      context k RV C → context k RV (fun x => Ebinop op (C x) e2 ty)
  | ctx_binop_right (k : kind) (C : expr → expr) (op : binary_operation) (e1 : expr) (ty : type) :
      context k RV C → context k RV (fun x => Ebinop op e1 (C x) ty)
  | ctx_cast (k : kind) (C : expr → expr) (ty : type) :
      context k RV C → context k RV (fun x => Ecast (C x) ty)
  | ctx_seqand (k : kind) (C : expr → expr) (r2 : expr) (ty : type) :
      context k RV C → context k RV (fun x => Eseqand (C x) r2 ty)
  | ctx_seqor (k : kind) (C : expr → expr) (r2 : expr) (ty : type) :
      context k RV C → context k RV (fun x => Eseqor (C x) r2 ty)
  | ctx_condition (k : kind) (C : expr → expr) (r2 r3 : expr) (ty : type) :
      context k RV C → context k RV (fun x => Econdition (C x) r2 r3 ty)
  | ctx_assign_left (k : kind) (C : expr → expr) (e2 : expr) (ty : type) :
      context k LV C → context k RV (fun x => Eassign (C x) e2 ty)
  | ctx_assign_right (k : kind) (C : expr → expr) (e1 : expr) (ty : type) :
      context k RV C → context k RV (fun x => Eassign e1 (C x) ty)
  | ctx_assignop_left (k : kind) (C : expr → expr) (op : binary_operation) (e2 : expr)
      (tyres ty : type) :
      context k LV C → context k RV (fun x => Eassignop op (C x) e2 tyres ty)
  | ctx_assignop_right (k : kind) (C : expr → expr) (op : binary_operation) (e1 : expr)
      (tyres ty : type) :
      context k RV C → context k RV (fun x => Eassignop op e1 (C x) tyres ty)
  | ctx_postincr (k : kind) (C : expr → expr) (id : incr_or_decr) (ty : type) :
      context k LV C → context k RV (fun x => Epostincr id (C x) ty)
  | ctx_call_left (k : kind) (C : expr → expr) (el : exprlist) (ty : type) :
      context k RV C → context k RV (fun x => Ecall (C x) el ty)
  | ctx_call_right (k : kind) (C : expr → exprlist) (e1 : expr) (ty : type) :
      contextlist k C → context k RV (fun x => Ecall e1 (C x) ty)
  | ctx_builtin (k : kind) (C : expr → exprlist) (ef : AST.external_function) (tyargs : List type)
      (ty : type) :
      contextlist k C → context k RV (fun x => Ebuiltin ef tyargs (C x) ty)
  | ctx_comma (k : kind) (C : expr → expr) (e2 : expr) (ty : type) :
      context k RV C → context k RV (fun x => Ecomma (C x) e2 ty)
  | ctx_paren (k : kind) (C : expr → expr) (tycast ty : type) :
      context k RV C → context k RV (fun x => Eparen (C x) tycast ty)

inductive contextlist : kind → (expr → exprlist) → Prop where
  | ctx_list_head (k : kind) (C : expr → expr) (el : exprlist) :
      context k RV C → contextlist k (fun x => Econs (C x) el)
  | ctx_list_tail (k : kind) (C : expr → exprlist) (e1 : expr) :
      contextlist k C → contextlist k (fun x => Econs e1 (C x))

end

/-- In a nondeterministic semantics, expressions can go wrong according
  to one reduction order while being defined according to another.
  Consider for instance `(x = 1) + (10 / x)` where `x` is initially `0`.
  This expression goes wrong if evaluated right-to-left, but is defined
  if evaluated left-to-right.  Since our compiler is going to pick one
  particular evaluation order, we must make sure that all orders are safe,
  i.e. never evaluate a subexpression that goes wrong.

  Being safe is a stronger requirement than just not getting stuck during
  reductions.  Consider `f() + (10 / x)`, where `f()` does not terminate.
  This expression is never stuck because the evaluation of `f()` can make
  infinitely many transitions.  Yet it contains a subexpression `10 / x`
  that can go wrong if `x = 0`, and the compiler may choose to evaluate
  `10 / x` first, before calling `f()`.

  Therefore, we must make sure that not only an expression cannot get stuck,
  but none of its subexpressions can either.  We say that a subexpression
  is not immediately stuck if it is a value (of the appropriate kind)
  or it can reduce (at head or within). -/

inductive imm_safe : kind → expr → Mem.mem → Prop where
  | imm_safe_val (v : Values.val) (ty : type) (m : Mem.mem) :
      imm_safe RV (Eval v ty) m
  | imm_safe_loc (b : Values.block) (ofs : Ptrofs) (bf : bitfield) (ty : type) (m : Mem.mem) :
      imm_safe LV (Eloc b ofs bf ty) m
  | imm_safe_lred (to : kind) (C : expr → expr) (a : expr) (m : Mem.mem) (a' : expr) (m' : Mem.mem) :
      lred ge e a m a' m' →
      context LV to C →
      imm_safe to (C a) m
  | imm_safe_rred (to : kind) (C : expr → expr) (a : expr) (m : Mem.mem) (t : Events.trace) (a' : expr)
      (m' : Mem.mem) :
      rred ge S a m t a' m' →
      context RV to C →
      imm_safe to (C a) m
  | imm_safe_callred (to : kind) (C : expr → expr) (a : expr) (m : Mem.mem) (fd : fundef)
      (args : List Values.val) (ty : type) :
      callred ge a m fd args ty →
      context RV to C →
      imm_safe to (C a) m

def not_stuck (a : expr) (m : Mem.mem) : Prop :=
  ∀ k C a',
  context k RV C → a = C a' → imm_safe ge e S k a' m

/-! ## Derived forms. -/

/-- The following are admissible reduction rules for some derived forms
  of the CompCert C language.  They help showing that the derived forms
  make sense. -/

theorem red_selection :
  ∀ v1 ty1 v2 ty2 v3 ty3 ty m b v2' v3',
  ty ≠ Tvoid →
  bool_val v1 ty1 m = some b →
  sem_cast v2 ty2 ty m = some v2' →
  sem_cast v3 ty3 ty m = some v3' →
  rred ge S (Eselection (Eval v1 ty1) (Eval v2 ty2) (Eval v3 ty3) ty) m
    Events.E0 (Eval (if b then v2' else v3') ty) m := by
  intro v1 ty1 v2 ty2 v3 ty3 ty m b v2' v3' hty hb h2 h3
  unfold Eselection
  have LK : Builtins.lookup_builtin_function "__builtin_sel"
      (AST.signature.mk' [.Xint, AST.inj_type (typ_of_type ty), AST.inj_type (typ_of_type ty)]
        (AST.inj_type (typ_of_type ty))) = some (.BI_standard (.BI_select (typ_of_type ty))) := by
    cases ty <;> (try cases ‹floatsize›) <;> rfl
  have C : val_casted (if b then v2' else v3') ty := by
    cases b
    · exact cast_val_is_casted _ _ _ _ _ h3
    · exact cast_val_is_casted _ _ _ _ _ h2
  have EQ : Values.Val.normalize (if b then v2' else v3') (typ_of_type ty) = (if b then v2' else v3') :=
    Values.Val.normalize_idem _ _ (val_casted_has_type _ _ C hty)
  refine .red_builtin _ _ _ _ _ [Values.Val.of_bool b, v2', v3'] _ _ _ ?_ ?_
  · refine .cast_args_cons _ _ _ _ _ _ _ ?_
      (.cast_args_cons _ _ _ _ _ _ _ h2 (.cast_args_cons _ _ _ _ _ _ _ h3 .cast_args_nil))
    show sem_cast v1 ty1 (Tint IBool Signed noattr) m = _
    rw [cast_bool_bool_val, hb]
  · simp only [Events.external_call, Events.builtin_or_external_sem, LK]
    refine .known_builtin_sem_intro _ _ _ ?_
    cases b <;> simpa [Builtins.builtin_function_sem, Builtins0.standard_builtin_sem,
      Values.Val.of_bool, Values.Vtrue, Values.Vfalse, Int.eq, Int.zero, Int.one, Wrd.zero, Wrd.one, Wrd.eq]
      using EQ

theorem ctx_selection_1 :
  ∀ k C r2 r3 ty, context k RV C → context k RV (fun x => Eselection (C x) r2 r3 ty) := by
  intro k C r2 r3 ty h
  exact .ctx_builtin _ _ _ _ _ (.ctx_list_head _ _ _ h)

theorem ctx_selection_2 :
  ∀ k r1 C r3 ty, context k RV C → context k RV (fun x => Eselection r1 (C x) r3 ty) := by
  intro k r1 C r3 ty h
  exact .ctx_builtin _ _ _ _ _ (.ctx_list_tail _ _ _ (.ctx_list_head _ _ _ h))

theorem ctx_selection_3 :
  ∀ k r1 r2 C ty, context k RV C → context k RV (fun x => Eselection r1 r2 (C x) ty) := by
  intro k r1 r2 C ty h
  exact .ctx_builtin _ _ _ _ _
    (.ctx_list_tail _ _ _ (.ctx_list_tail _ _ _ (.ctx_list_head _ _ _ h)))

end EXPR

/-! ## Transition semantics. -/

/-- Continuations describe the computations that remain to be performed
    after the statement or expression under consideration has
    evaluated completely. -/

inductive cont : Type where
  | Kstop : cont
  | Kdo : cont → cont       -- `Kdo k` = after `x` in `x;`
  | Kseq : statement → cont → cont    -- `Kseq s2 k` = after `s1` in `s1;s2`
  | Kifthenelse : statement → statement → cont → cont     -- `Kifthenelse s1 s2 k` = after `x` in `if (x) { s1 } else { s2 }`
  | Kwhile1 : expr → statement → cont → cont      -- `Kwhile1 x s k` = after `x` in `while(x) s`
  | Kwhile2 : expr → statement → cont → cont      -- `Kwhile x s k` = after `s` in `while (x) s`
  | Kdowhile1 : expr → statement → cont → cont    -- `Kdowhile1 x s k` = after `s` in `do s while (x)`
  | Kdowhile2 : expr → statement → cont → cont    -- `Kdowhile2 x s k` = after `x` in `do s while (x)`
  | Kfor2 : expr → statement → statement → cont → cont   -- `Kfor2 e2 e3 s k` = after `e2` in `for(e1;e2;e3) s`
  | Kfor3 : expr → statement → statement → cont → cont   -- `Kfor3 e2 e3 s k` = after `s` in `for(e1;e2;e3) s`
  | Kfor4 : expr → statement → statement → cont → cont   -- `Kfor4 e2 e3 s k` = after `e3` in `for(e1;e2;e3) s`
  | Kswitch1 : labeled_statements → cont → cont     -- `Kswitch1 ls k` = after `e` in `switch(e) { ls }`
  | Kswitch2 : cont → cont       -- catches `break` statements arising out of `switch`
  | Kreturn : cont → cont        -- `Kreturn k` = after `e` in `return e;`
  | Kcall : function →           -- calling function
           env →                -- local env of calling function
           (expr → expr) →     -- context of the call
           type →               -- type of call expression
           cont → cont

export cont (Kstop Kdo Kseq Kifthenelse Kwhile1 Kwhile2 Kdowhile1 Kdowhile2 Kfor2 Kfor3 Kfor4
  Kswitch1 Kswitch2 Kreturn Kcall)

-- Lean: default value (for the executable code).
instance : Inhabited cont := ⟨Kstop⟩

/-- Pop continuation until a call or stop -/

def call_cont (k : cont) : cont :=
  match k with
  | Kstop => k
  | Kdo k => k
  | Kseq _s k => call_cont k
  | Kifthenelse _s1 _s2 k => call_cont k
  | Kwhile1 _e _s k => call_cont k
  | Kwhile2 _e _s k => call_cont k
  | Kdowhile1 _e _s k => call_cont k
  | Kdowhile2 _e _s k => call_cont k
  | Kfor2 _e2 _e3 _s k => call_cont k
  | Kfor3 _e2 _e3 _s k => call_cont k
  | Kfor4 _e2 _e3 _s k => call_cont k
  | Kswitch1 _ls k => call_cont k
  | Kswitch2 k => call_cont k
  | Kreturn k => call_cont k
  | Kcall _ _ _ _ _ => k

def is_call_cont (k : cont) : Prop :=
  match k with
  | Kstop => True
  | Kcall _ _ _ _ _ => True
  | _ => False

-- Lean: the boolean version, used by the interpreter (`Cexec`).
def isCallCont : cont → Bool
  | Kstop => true
  | Kcall _ _ _ _ _ => true
  | _ => false

-- Lean: the two versions agree.
theorem isCallCont_iff (k : cont) : isCallCont k = true ↔ is_call_cont k := by
  cases k <;> simp [isCallCont, is_call_cont]

/-- Execution states of the program are grouped in 4 classes corresponding
  to the part of the program we are currently executing.  It can be
  a statement (`State`), an expression (`ExprState`), a transition
  from a calling function to a called function (`Callstate`), or
  the symmetrical transition from a function back to its caller
  (`Returnstate`). -/

inductive state : Type where
  | State                               -- execution of a statement
      (f : function)
      (s : statement)
      (k : cont)
      (e : env)
      (m : Mem.mem) : state
  | ExprState                           -- reduction of an expression
      (f : function)
      (r : expr)
      (k : cont)
      (e : env)
      (m : Mem.mem) : state
  | Callstate                           -- calling a function
      (fd : fundef)
      (args : List Values.val)
      (k : cont)
      (m : Mem.mem) : state
  | Returnstate                         -- returning from a function
      (res : Values.val)
      (k : cont)
      (m : Mem.mem) : state
  | Stuckstate                          -- undefined behavior occurred

export state (State ExprState Callstate Returnstate Stuckstate)

-- Lean: default value (for the executable code).
instance : Inhabited state := ⟨Stuckstate⟩

mutual

/-- Find the statement and manufacture the continuation
  corresponding to a label. -/
def find_label (lbl : label) (s : statement) (k : cont) : Option (statement × cont) :=
  match s with
  | Ssequence s1 s2 =>
      match find_label lbl s1 (Kseq s2 k) with
      | some sk => some sk
      | none => find_label lbl s2 k
  | Sifthenelse _a s1 s2 =>
      match find_label lbl s1 k with
      | some sk => some sk
      | none => find_label lbl s2 k
  | Swhile a s1 =>
      find_label lbl s1 (Kwhile2 a s1 k)
  | Sdowhile a s1 =>
      find_label lbl s1 (Kdowhile1 a s1 k)
  | Sfor a1 a2 a3 s1 =>
      match find_label lbl a1 (Kseq (Sfor Sskip a2 a3 s1) k) with
      | some sk => some sk
      | none =>
          match find_label lbl s1 (Kfor3 a2 a3 s1 k) with
          | some sk => some sk
          | none => find_label lbl a3 (Kfor4 a2 a3 s1 k)
  | Sswitch _e sl =>
      find_label_ls lbl sl (Kswitch2 k)
  | Slabel lbl' s' =>
      if lbl = lbl' then some (s', k) else find_label lbl s' k
  | _ => none

def find_label_ls (lbl : label) (sl : labeled_statements) (k : cont) :
    Option (statement × cont) :=
  match sl with
  | LSnil => none
  | LScons _ s sl' =>
      match find_label lbl s (Kseq (seq_of_labeled_statement sl') k) with
      | some sk => some sk
      | none => find_label_ls lbl sl' k

end

-- Lean: the external-call semantics (see section `EXPR`).
variable (S : ExtSpec)

/-- We separate the transition rules in two groups:
- one group that deals with reductions over expressions;
- the other group that deals with everything else: statements, function calls, etc.

This makes it easy to express different reduction strategies for expressions:
the second group of rules can be reused as is. -/
inductive estep : state → Events.trace → state → Prop where

  | step_lred (C : expr → expr) (f : function) (a : expr) (k : cont) (e : env) (m : Mem.mem)
      (a' : expr) (m' : Mem.mem) :
      lred ge e a m a' m' →
      context LV RV C →
      estep (ExprState f (C a) k e m)
         Events.E0 (ExprState f (C a') k e m')

  | step_rred (C : expr → expr) (f : function) (a : expr) (k : cont) (e : env) (m : Mem.mem)
      (t : Events.trace) (a' : expr) (m' : Mem.mem) :
      rred ge S a m t a' m' →
      context RV RV C →
      estep (ExprState f (C a) k e m)
          t (ExprState f (C a') k e m')

  | step_call (C : expr → expr) (f : function) (a : expr) (k : cont) (e : env) (m : Mem.mem)
      (fd : fundef) (vargs : List Values.val) (ty : type) :
      callred ge a m fd vargs ty →
      context RV RV C →
      estep (ExprState f (C a) k e m)
         Events.E0 (Callstate fd vargs (Kcall f e C ty k) m)

  | step_stuck (C : expr → expr) (f : function) (a : expr) (k : cont) (e : env) (m : Mem.mem)
      (K : kind) :
      context K RV C → ¬(imm_safe ge e S K a m) →
      estep (ExprState f (C a) k e m)
         Events.E0 Stuckstate

inductive sstep : state → Events.trace → state → Prop where

  | step_do_1 (f : function) (x : expr) (k : cont) (e : env) (m : Mem.mem) :
      sstep (State f (Sdo x) k e m)
         Events.E0 (ExprState f x (Kdo k) e m)
  | step_do_2 (f : function) (v : Values.val) (ty : type) (k : cont) (e : env) (m : Mem.mem) :
      sstep (ExprState f (Eval v ty) (Kdo k) e m)
         Events.E0 (State f Sskip k e m)

  | step_seq (f : function) (s1 s2 : statement) (k : cont) (e : env) (m : Mem.mem) :
      sstep (State f (Ssequence s1 s2) k e m)
         Events.E0 (State f s1 (Kseq s2 k) e m)
  | step_skip_seq (f : function) (s : statement) (k : cont) (e : env) (m : Mem.mem) :
      sstep (State f Sskip (Kseq s k) e m)
         Events.E0 (State f s k e m)
  | step_continue_seq (f : function) (s : statement) (k : cont) (e : env) (m : Mem.mem) :
      sstep (State f Scontinue (Kseq s k) e m)
         Events.E0 (State f Scontinue k e m)
  | step_break_seq (f : function) (s : statement) (k : cont) (e : env) (m : Mem.mem) :
      sstep (State f Sbreak (Kseq s k) e m)
         Events.E0 (State f Sbreak k e m)

  | step_ifthenelse_1 (f : function) (a : expr) (s1 s2 : statement) (k : cont) (e : env)
      (m : Mem.mem) :
      sstep (State f (Sifthenelse a s1 s2) k e m)
         Events.E0 (ExprState f a (Kifthenelse s1 s2 k) e m)
  | step_ifthenelse_2 (f : function) (v : Values.val) (ty : type) (s1 s2 : statement) (k : cont)
      (e : env) (m : Mem.mem) (b : Bool) :
      bool_val v ty m = some b →
      sstep (ExprState f (Eval v ty) (Kifthenelse s1 s2 k) e m)
         Events.E0 (State f (if b then s1 else s2) k e m)

  | step_while (f : function) (x : expr) (s : statement) (k : cont) (e : env) (m : Mem.mem) :
      sstep (State f (Swhile x s) k e m)
        Events.E0 (ExprState f x (Kwhile1 x s k) e m)
  | step_while_false (f : function) (v : Values.val) (ty : type) (x : expr) (s : statement) (k : cont)
      (e : env) (m : Mem.mem) :
      bool_val v ty m = some false →
      sstep (ExprState f (Eval v ty) (Kwhile1 x s k) e m)
        Events.E0 (State f Sskip k e m)
  | step_while_true (f : function) (v : Values.val) (ty : type) (x : expr) (s : statement) (k : cont)
      (e : env) (m : Mem.mem) :
      bool_val v ty m = some true →
      sstep (ExprState f (Eval v ty) (Kwhile1 x s k) e m)
        Events.E0 (State f s (Kwhile2 x s k) e m)
  | step_skip_or_continue_while (f : function) (s0 : statement) (x : expr) (s : statement)
      (k : cont) (e : env) (m : Mem.mem) :
      s0 = Sskip ∨ s0 = Scontinue →
      sstep (State f s0 (Kwhile2 x s k) e m)
        Events.E0 (State f (Swhile x s) k e m)
  | step_break_while (f : function) (x : expr) (s : statement) (k : cont) (e : env) (m : Mem.mem) :
      sstep (State f Sbreak (Kwhile2 x s k) e m)
        Events.E0 (State f Sskip k e m)

  | step_dowhile (f : function) (a : expr) (s : statement) (k : cont) (e : env) (m : Mem.mem) :
      sstep (State f (Sdowhile a s) k e m)
        Events.E0 (State f s (Kdowhile1 a s k) e m)
  | step_skip_or_continue_dowhile (f : function) (s0 : statement) (x : expr) (s : statement)
      (k : cont) (e : env) (m : Mem.mem) :
      s0 = Sskip ∨ s0 = Scontinue →
      sstep (State f s0 (Kdowhile1 x s k) e m)
         Events.E0 (ExprState f x (Kdowhile2 x s k) e m)
  | step_dowhile_false (f : function) (v : Values.val) (ty : type) (x : expr) (s : statement)
      (k : cont) (e : env) (m : Mem.mem) :
      bool_val v ty m = some false →
      sstep (ExprState f (Eval v ty) (Kdowhile2 x s k) e m)
         Events.E0 (State f Sskip k e m)
  | step_dowhile_true (f : function) (v : Values.val) (ty : type) (x : expr) (s : statement)
      (k : cont) (e : env) (m : Mem.mem) :
      bool_val v ty m = some true →
      sstep (ExprState f (Eval v ty) (Kdowhile2 x s k) e m)
         Events.E0 (State f (Sdowhile x s) k e m)
  | step_break_dowhile (f : function) (a : expr) (s : statement) (k : cont) (e : env) (m : Mem.mem) :
      sstep (State f Sbreak (Kdowhile1 a s k) e m)
         Events.E0 (State f Sskip k e m)

  | step_for_start (f : function) (a1 : statement) (a2 : expr) (a3 s : statement) (k : cont)
      (e : env) (m : Mem.mem) :
      a1 ≠ Sskip →
      sstep (State f (Sfor a1 a2 a3 s) k e m)
         Events.E0 (State f a1 (Kseq (Sfor Sskip a2 a3 s) k) e m)
  | step_for (f : function) (a2 : expr) (a3 s : statement) (k : cont) (e : env) (m : Mem.mem) :
      sstep (State f (Sfor Sskip a2 a3 s) k e m)
         Events.E0 (ExprState f a2 (Kfor2 a2 a3 s k) e m)
  | step_for_false (f : function) (v : Values.val) (ty : type) (a2 : expr) (a3 s : statement)
      (k : cont) (e : env) (m : Mem.mem) :
      bool_val v ty m = some false →
      sstep (ExprState f (Eval v ty) (Kfor2 a2 a3 s k) e m)
         Events.E0 (State f Sskip k e m)
  | step_for_true (f : function) (v : Values.val) (ty : type) (a2 : expr) (a3 s : statement)
      (k : cont) (e : env) (m : Mem.mem) :
      bool_val v ty m = some true →
      sstep (ExprState f (Eval v ty) (Kfor2 a2 a3 s k) e m)
         Events.E0 (State f s (Kfor3 a2 a3 s k) e m)
  | step_skip_or_continue_for3 (f : function) (x : statement) (a2 : expr) (a3 s : statement)
      (k : cont) (e : env) (m : Mem.mem) :
      x = Sskip ∨ x = Scontinue →
      sstep (State f x (Kfor3 a2 a3 s k) e m)
         Events.E0 (State f a3 (Kfor4 a2 a3 s k) e m)
  | step_break_for3 (f : function) (a2 : expr) (a3 s : statement) (k : cont) (e : env)
      (m : Mem.mem) :
      sstep (State f Sbreak (Kfor3 a2 a3 s k) e m)
         Events.E0 (State f Sskip k e m)
  | step_skip_for4 (f : function) (a2 : expr) (a3 s : statement) (k : cont) (e : env)
      (m : Mem.mem) :
      sstep (State f Sskip (Kfor4 a2 a3 s k) e m)
         Events.E0 (State f (Sfor Sskip a2 a3 s) k e m)

  | step_return_0 (f : function) (k : cont) (e : env) (m m' : Mem.mem) :
      Mem.free_list m (blocks_of_env ge e) = some m' →
      sstep (State f (Sreturn none) k e m)
         Events.E0 (Returnstate .Vundef (call_cont k) m')
  | step_return_1 (f : function) (x : expr) (k : cont) (e : env) (m : Mem.mem) :
      sstep (State f (Sreturn (some x)) k e m)
         Events.E0 (ExprState f x (Kreturn k) e  m)
  | step_return_2 (f : function) (v1 : Values.val) (ty : type) (k : cont) (e : env) (m : Mem.mem)
      (v2 : Values.val) (m' : Mem.mem) :
      sem_cast v1 ty f.fn_return m = some v2 →
      Mem.free_list m (blocks_of_env ge e) = some m' →
      sstep (ExprState f (Eval v1 ty) (Kreturn k) e m)
         Events.E0 (Returnstate v2 (call_cont k) m')
  | step_skip_call (f : function) (k : cont) (e : env) (m m' : Mem.mem) :
      is_call_cont k →
      Mem.free_list m (blocks_of_env ge e) = some m' →
      sstep (State f Sskip k e m)
         Events.E0 (Returnstate .Vundef k m')

  | step_switch (f : function) (x : expr) (sl : labeled_statements) (k : cont) (e : env)
      (m : Mem.mem) :
      sstep (State f (Sswitch x sl) k e m)
         Events.E0 (ExprState f x (Kswitch1 sl k) e m)
  | step_expr_switch (f : function) (ty : type) (sl : labeled_statements) (k : cont) (e : env)
      (m : Mem.mem) (v : Values.val) (n : Int) :
      sem_switch_arg v ty = some n →
      sstep (ExprState f (Eval v ty) (Kswitch1 sl k) e m)
         Events.E0 (State f (seq_of_labeled_statement (select_switch n sl)) (Kswitch2 k) e m)
  | step_skip_break_switch (f : function) (x : statement) (k : cont) (e : env) (m : Mem.mem) :
      x = Sskip ∨ x = Sbreak →
      sstep (State f x (Kswitch2 k) e m)
         Events.E0 (State f Sskip k e m)
  | step_continue_switch (f : function) (k : cont) (e : env) (m : Mem.mem) :
      sstep (State f Scontinue (Kswitch2 k) e m)
         Events.E0 (State f Scontinue k e m)

  | step_label (f : function) (lbl : label) (s : statement) (k : cont) (e : env) (m : Mem.mem) :
      sstep (State f (Slabel lbl s) k e m)
         Events.E0 (State f s k e m)

  | step_goto (f : function) (lbl : label) (k : cont) (e : env) (m : Mem.mem) (s' : statement)
      (k' : cont) :
      find_label lbl f.fn_body (call_cont k) = some (s', k') →
      sstep (State f (Sgoto lbl) k e m)
         Events.E0 (State f s' k' e m)

  | step_internal_function (f : function) (vargs : List Values.val) (k : cont) (m : Mem.mem) (e : env)
      (m1 m2 : Mem.mem) :
      list_norepet (var_names (fn_params f) ++ var_names (fn_vars f)) →
      alloc_variables ge empty_env m (f.fn_params ++ f.fn_vars) e m1 →
      bind_parameters ge e m1 f.fn_params vargs m2 →
      sstep (Callstate (Internal f) vargs k m)
         Events.E0 (State f f.fn_body k e m2)

  | step_external_function (ef : AST.external_function) (targs : List type) (tres : type)
      (cc : AST.calling_convention) (vargs : List Values.val) (k : cont) (m : Mem.mem) (vres : Values.val) (t : Events.trace)
      (m' : Mem.mem) :
      Events.external_call S ef  ge vargs m t vres m' →
      sstep (Callstate (External ef targs tres cc) vargs k m)
          t (Returnstate vres k m')

  | step_returnstate (v : Values.val) (f : function) (e : env) (C : expr → expr) (ty : type) (k : cont)
      (m : Mem.mem) :
      sstep (Returnstate v (Kcall f e C ty k) m)
         Events.E0 (ExprState f (C (Eval v ty)) k e m)

def step (st : state) (t : Events.trace) (st' : state) : Prop :=
  estep ge S st t st' ∨ sstep ge S st t st'

end SEMANTICS

/-! # Whole-program semantics -/

/-- Execution of whole programs are described as sequences of transitions
  from an initial state to a final state.  An initial state is a `Callstate`
  corresponding to the invocation of the ``main'' function of the program
  without arguments and with an empty continuation. -/

inductive initial_state (p : program) : state → Prop where
  | initial_state_intro (b : Values.block) (f : fundef) (m0 : Mem.mem) :
      Globalenvs.Genv.init_mem (program_of_program p) = some m0 →
      Globalenvs.Genv.find_symbol (globalenv p).genv_genv p.prog_main = some b →
      Globalenvs.Genv.find_funct_ptr (globalenv p).genv_genv b = some f →
      type_of_fundef f = Tfunction [] type_int32s AST.cc_default →
      initial_state p (Callstate f [] Kstop m0)

/-- A final state is a `Returnstate` with an empty continuation. -/

inductive final_state : state → I32 → Prop where
  | final_state_intro (r : I32) (m : Mem.mem) :
      final_state (Returnstate (.Vint r) Kstop m) r

/-- Wrapping up these definitions in a small-step semantics. -/

def semantics (S : ExtSpec) (p : program) : Smallstep.semantics :=
  Smallstep.Semantics_gen state genv (fun ge => step ge S) (initial_state p) final_state
    (globalenv p) (Globalenvs.Genv.to_senv (globalenv p).genv_genv)

-- Lean: projections of `semantics`, used by `simp` downstream.
@[simp] private theorem semantics_state (S : ExtSpec) (p : program) :
    (semantics S p).state = state := rfl

@[simp] private theorem semantics_step (S : ExtSpec) (p : program) :
    (semantics S p).Step = step (globalenv p) S := rfl

@[simp] private theorem semantics_initialState (S : ExtSpec) (p : program) :
    (semantics S p).initial_state = initial_state p := rfl

@[simp] private theorem semantics_finalState (S : ExtSpec) (p : program) :
    (semantics S p).final_state = final_state := rfl

/-- This semantics has the single-event property. -/

theorem semantics_single_events (S : ExtSpec) (hS : S.SingleEvents) :
  ∀ p, Smallstep.single_events (semantics S p) := by
  intro p s t s' hstep
  have DEREF : ∀ ge ty m b ofs bf t v, deref_loc ge ty m b ofs bf t v → t.length ≤ 1 := by
    intro ge ty m b ofs bf t v h
    cases h with
    | deref_loc_volatile _ _ _ _ _ hv => cases hv <;> simp [Events.E0]
    | _ => simp [Events.E0]
  have ASSIGN : ∀ ge ty m b ofs bf v t m' v', assign_loc ge ty m b ofs bf v t m' v' →
      t.length ≤ 1 := by
    intro ge ty m b ofs bf v t m' v' h
    cases h with
    | assign_loc_volatile _ _ _ _ _ _ hv => cases hv <;> simp [Events.E0]
    | _ => simp [Events.E0]
  rcases hstep with he | hs
  · cases he with
    | step_rred _ _ _ _ _ _ _ _ _ hr _ =>
      cases hr <;> first
        | apply DEREF <;> assumption
        | apply ASSIGN <;> assumption
        | apply Events.external_call_trace_length_props S hS <;> assumption
        | simp [Events.E0]
    | _ => simp [Events.E0]
  · cases hs <;> first
      | apply Events.external_call_trace_length_props S hS <;> assumption
      | simp [Events.E0]

end CompCert.Csem

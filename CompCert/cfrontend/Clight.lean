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
import CompCert.common.Errors
import CompCert.common.AST
import CompCert.common.Memory
import CompCert.common.Globalenvs
import CompCert.common.Smallstep
import CompCert.cfrontend.Ctypes
import CompCert.cfrontend.Cop
import CompCert.lean.support.MirrorAlias
import CompCert.lean.support.ExtSpecTraceProps

-- Lean port of CompCert 3.17 cfrontend/Clight.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Clight

/-! The Clight language: a simplified version of Compcert C where all
  expressions are pure and assignments and function calls are
  statements, not expressions. -/

-- Rocq: Require Import Coqlib Errors Maps Integers Floats Values AST Memory Events Globalenvs
-- Rocq: Require Import Smallstep Ctypes Cop.
-- (Lean: AST is not opened: its constructors `Internal`, `External` clash with Ctypes'.)
open CompCert.Coqlib CompCert.Errors CompCert.Maps CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Events CompCert.Globalenvs CompCert.Smallstep CompCert.Ctypes CompCert.Cop

/-! # Abstract syntax -/

/-! ## Expressions -/

/-- Clight expressions correspond to the "pure" subset of C expressions.
  The main omissions are string literals and assignment operators
  (`=`, `+=`, `++`, etc).  In Clight, assignment is a statement,
  not an expression.  Additionally, an expression can also refer to
  temporary variables, which are a separate class of local variables
  that do not reside in memory and whose address cannot be taken.

  As in Compcert C, all expressions are annotated with their types,
  as needed to resolve operator overloading and type-dependent behaviors. -/
inductive expr : Type where
  | Econst_int : I32 → type → expr       -- integer literal
  | Econst_float : CFloat → type → expr   -- double float literal
  | Econst_single : CFloat32 → type → expr -- single float literal
  | Econst_long : I64 → type → expr    -- long integer literal
  | Evar : AST.ident → type → expr           -- variable
  | Etempvar : AST.ident → type → expr       -- temporary variable
  | Ederef : expr → type → expr          -- pointer dereference (unary `*`)
  | Eaddrof : expr → type → expr         -- address-of operator (`&`)
  | Eunop : unary_operation → expr → type → expr  -- unary operation
  | Ebinop : binary_operation → expr → expr → type → expr -- binary operation
  | Ecast : expr → type → expr   -- type cast (`(ty) e`)
  | Efield : expr → AST.ident → type → expr -- access to a member of a struct or union
  | Esizeof : type → type → expr         -- size of a type
  | Ealignof : type → type → expr       -- alignment of a type
  deriving Inhabited

export expr (Econst_int Econst_float Econst_single Econst_long Evar Etempvar Ederef Eaddrof Eunop
  Ebinop Ecast Efield Esizeof Ealignof)

/-- Extract the type part of a type-annotated Clight expression. -/
def typeof (e : expr) : type :=
  match e with
  | Econst_int _ ty => ty
  | Econst_float _ ty => ty
  | Econst_single _ ty => ty
  | Econst_long _ ty => ty
  | Evar _ ty => ty
  | Etempvar _ ty => ty
  | Ederef _ ty => ty
  | Eaddrof _ ty => ty
  | Eunop _ _ ty => ty
  | Ebinop _ _ _ ty => ty
  | Ecast _ ty => ty
  | Efield _ _ ty => ty
  | Esizeof _ ty => ty
  | Ealignof _ ty => ty

/-! ## Statements -/

/-! Clight statements are similar to those of Compcert C, with the addition
  of assignment (of a rvalue to a lvalue), assignment to a temporary,
  and function call (with assignment of the result to a temporary).
  The three C loops are replaced by a single infinite loop `Sloop s1
  s2` that executes `s1` then `s2` repeatedly.  A `continue` in `s1`
  branches to `s2`. -/

abbrev label := AST.ident

mutual

inductive statement : Type where
  | Sskip : statement                   -- do nothing
  | Sassign : expr → expr → statement -- assignment `lvalue = rvalue`
  | Sset : AST.ident → expr → statement   -- assignment `tempvar = rvalue`
  | Scall : Option AST.ident → expr → List expr → statement -- function call
  | Sbuiltin : Option AST.ident → AST.external_function → List type → List expr → statement
      -- builtin invocation
  | Ssequence : statement → statement → statement  -- sequence
  | Sifthenelse : expr → statement → statement → statement -- conditional
  | Sloop : statement → statement → statement -- infinite loop
  | Sbreak : statement                      -- `break` statement
  | Scontinue : statement                   -- `continue` statement
  | Sreturn : Option expr → statement      -- `return` statement
  | Sswitch : expr → labeled_statements → statement  -- `switch` statement
  | Slabel : label → statement → statement
  | Sgoto : label → statement

inductive labeled_statements : Type where            -- cases of a `switch`
  | LSnil : labeled_statements
  | LScons : Option Int → statement → labeled_statements → labeled_statements
                      -- `None` is `default`, `Some x` is `case x`

end

export statement (Sskip Sassign Sset Scall Sbuiltin Ssequence Sifthenelse Sloop Sbreak Scontinue
  Sreturn Sswitch Slabel Sgoto)
export labeled_statements (LSnil LScons)

instance : Inhabited statement := ⟨Sskip⟩
instance : Inhabited labeled_statements := ⟨LSnil⟩

/-! The C loops are derived forms. -/

def Swhile (e : expr) (s : statement) :=
  Sloop (Ssequence (Sifthenelse e Sskip Sbreak) s) Sskip

def Sdowhile (s : statement) (e : expr) :=
  Sloop s (Sifthenelse e Sskip Sbreak)

def Sfor (s1 : statement) (e2 : expr) (s3 : statement) (s4 : statement) :=
  Ssequence s1 (Sloop (Ssequence (Sifthenelse e2 Sskip Sbreak) s3) s4)

/-! ## Functions -/

/-- A function definition is composed of its return type (`fn_return`),
  the names and types of its parameters (`fn_params`), the names
  and types of its local variables (`fn_vars`), and the body of the
  function (a statement, `fn_body`). -/
structure function : Type where
  mkfunction ::
  fn_return : type
  fn_callconv : AST.calling_convention
  fn_params : List (AST.ident × type)
  fn_vars : List (AST.ident × type)
  fn_temps : List (AST.ident × type)
  fn_body : statement
  deriving Inhabited

export function (fn_return fn_callconv fn_params fn_vars fn_temps fn_body)

def var_names (vars : List (AST.ident × type)) : List AST.ident :=
  List.map (@Prod.fst AST.ident type) vars

/-- Functions can either be defined (`Internal`) or declared as
  external functions (`External`). -/
abbrev fundef := Ctypes.fundef function

/-- The type of a function definition. -/
def type_of_function (f : function) : type :=
  Tfunction (type_of_params (fn_params f)) (fn_return f) (fn_callconv f)

def type_of_fundef (f : fundef) : type :=
  match f with
  | Internal fd => type_of_function fd
  | External _id args res cc => Tfunction args res cc

/-! ## Programs -/

/-- As defined in module `Ctypes`, a program, or compilation unit, is
  composed of:
- a list of definitions of functions and global variables;
- the names of functions and global variables that are public (not static);
- the name of the function that acts as entry point ("main" function).
- a list of definitions for structure and union names
- the corresponding composite environment
- a proof that this environment is consistent with the definitions. -/
abbrev program := Ctypes.program function

/-! # Operational semantics -/

/-- The semantics uses two environments.  The global environment
  maps names of functions and global variables to memory block references,
  and function pointers to their definitions.  (See module `Globalenvs`.)
  It also contains a composite environment, used by type-dependent operations. -/
structure genv where
  genv_genv : Globalenvs.Genv.t fundef type
  genv_cenv : composite_env

/- Lean: Rocq's coercions `genv_genv :> Genv.t fundef type` and `genv_cenv :> composite_env`;
external calls observe the symbol view of `genv_genv` (Rocq: the coercion `Genv.to_senv`). -/
instance : CoeOut genv (Globalenvs.Genv.t fundef type) := ⟨genv.genv_genv⟩
instance : CoeOut genv composite_env := ⟨genv.genv_cenv⟩
instance : Coe genv Globalenvs.Senv.t where
  coe ge := Globalenvs.Genv.to_senv ge.genv_genv

def globalenv (p : program) :=
  ({ genv_genv := Globalenvs.Genv.globalenv (program_of_program p), genv_cenv := p.prog_comp_env } : genv)

/-- The local environment maps local variables to block references and
  types.  The current value of the variable is stored in the
  associated memory block. -/
abbrev env := PTree (Values.block × type) /- map variable -> location & type -/

def empty_env : env := (PTree.empty : PTree (Values.block × type))

/-- The temporary environment maps local temporaries to values. -/
abbrev temp_env := PTree Values.val

/-- `deref_loc ty m b ofs bf v` computes the value of a datum
  of type `ty` residing in memory `m` at block `b`, offset `ofs`,
  and bitfield designation `bf`.
  If the type `ty` indicates an access by value, the corresponding
  memory load is performed.  If the type `ty` indicates an access by
  reference or by copy, the pointer `Vptr b ofs` is returned. -/
inductive deref_loc (ty : type) (m : Mem.mem) (b : Values.block) (ofs : Ptrofs) :
                                             bitfield → Values.val → Prop where
  | deref_loc_value : ∀ chunk v,
      access_mode ty = By_value chunk →
      Mem.loadv chunk m (.Vptr b ofs) = some v →
      deref_loc ty m b ofs Full v
  | deref_loc_reference :
      access_mode ty = By_reference →
      deref_loc ty m b ofs Full (.Vptr b ofs)
  | deref_loc_copy :
      access_mode ty = By_copy →
      deref_loc ty m b ofs Full (.Vptr b ofs)
  | deref_loc_bitfield : ∀ sz sg pos width v,
      load_bitfield ty sz sg pos width m (.Vptr b ofs) v →
      deref_loc ty m b ofs (Bits sz sg pos width) v

/-- Symmetrically, `assign_loc ty m b ofs bf v m'` returns the
  memory state after storing the value `v` in the datum
  of type `ty` residing in memory `m` at block `b`, offset `ofs`,
  bitfield designation `bf`.
  This is allowed only if `ty` indicates an access by value or by copy.
  `m'` is the updated memory state. -/
inductive assign_loc (ce : composite_env) (ty : type) (m : Mem.mem) (b : Values.block) (ofs : Ptrofs) :
                                            bitfield → Values.val → Mem.mem → Prop where
  | assign_loc_value : ∀ v chunk m',
      access_mode ty = By_value chunk →
      Mem.storev chunk m (.Vptr b ofs) v = some m' →
      assign_loc ce ty m b ofs Full v m'
  | assign_loc_copy : ∀ b' ofs' bytes m',
      access_mode ty = By_copy →
      (sizeof ce ty > 0 → (alignof_blockcopy ce ty ∣ Ptrofs.unsigned ofs')) →
      (sizeof ce ty > 0 → (alignof_blockcopy ce ty ∣ Ptrofs.unsigned ofs)) →
      (b' ≠ b ∨ Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs
              ∨ Ptrofs.unsigned ofs' + sizeof ce ty ≤ Ptrofs.unsigned ofs
              ∨ Ptrofs.unsigned ofs + sizeof ce ty ≤ Ptrofs.unsigned ofs') →
      Mem.loadbytes m b' (Ptrofs.unsigned ofs') (sizeof ce ty) = some bytes →
      Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = some m' →
      assign_loc ce ty m b ofs Full (.Vptr b' ofs') m'
  | assign_loc_bitfield : ∀ sz sg pos width v m' v',
      store_bitfield ty sz sg pos width m (.Vptr b ofs) v m' v' →
      assign_loc ce ty m b ofs (Bits sz sg pos width) v m'

section SEMANTICS

variable (ge : genv)

/-- Allocation of function-local variables.
  `alloc_variables e1 m1 vars e2 m2` allocates one memory block
  for each variable declared in `vars`, and associates the variable
  name with this block.  `e1` and `m1` are the initial local environment
  and memory state.  `e2` and `m2` are the final local environment
  and memory state. -/
inductive alloc_variables : env → Mem.mem →
                           List (AST.ident × type) →
                           env → Mem.mem → Prop where
  | alloc_variables_nil :
      ∀ e m,
      alloc_variables e m [] e m
  | alloc_variables_cons :
      ∀ (e : env) m (id : AST.ident) ty vars m1 b1 m2 e2,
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
  | bind_parameters_nil :
      ∀ m,
      bind_parameters e m [] [] m
  | bind_parameters_cons :
      ∀ m (id : AST.ident) ty params v1 vl b m1 m2,
      PTree.get id e = some (b, ty) →
      assign_loc ge ty m b Ptrofs.zero Full v1 m1 →
      bind_parameters e m1 params vl m2 →
      bind_parameters e m ((id, ty) :: params) (v1 :: vl) m2

/-- Initialization of temporary variables -/
def create_undef_temps (temps : List (AST.ident × type)) : temp_env :=
  match temps with
  | [] => PTree.empty
  | (id, _t) :: temps' => PTree.set id .Vundef (create_undef_temps temps')

/-- Initialization of temporary variables that are parameters to a function. -/
def bind_parameter_temps (formals : List (AST.ident × type)) (args : List Values.val)
                              (le : temp_env) : Option temp_env :=
 match formals, args with
 | [], [] => some le
 | (id, _t) :: xl, v :: vl => bind_parameter_temps xl vl (PTree.set id v le)
 | _, _ => none

/-- Return the list of blocks in the codomain of `e`, with low and high bounds. -/
def block_of_binding (id_b_ty : AST.ident × (Values.block × type)) : Values.block × Int × Int :=
  match id_b_ty with | (_id, (b, ty)) => (b, 0, sizeof ge ty)

def blocks_of_env (e : env) : List (Values.block × Int × Int) :=
  List.map (block_of_binding ge) (PTree.elements e)

/-- Optional assignment to a temporary -/
def set_opttemp (optid : Option AST.ident) (v : Values.val) (le : temp_env) :=
  match optid with
  | none => le
  | some id => PTree.set id v le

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

/-! ## Evaluation of expressions -/

section EXPR

variable (e : env)

variable (le : temp_env)

variable (m : Mem.mem)

mutual

/-- `eval_expr ge e le m a v` defines the evaluation of expression `a`
  in r-value position.  `v` is the value of the expression.
  `e` is the current environment and `m` is the current memory state. -/
inductive eval_expr : expr → Values.val → Prop where
  | eval_Econst_int :   ∀ i ty,
      eval_expr (Econst_int i ty) (.Vint i)
  | eval_Econst_float :   ∀ f ty,
      eval_expr (Econst_float f ty) (.Vfloat f)
  | eval_Econst_single :   ∀ f ty,
      eval_expr (Econst_single f ty) (.Vsingle f)
  | eval_Econst_long :   ∀ i ty,
      eval_expr (Econst_long i ty) (.Vlong i)
  | eval_Etempvar :  ∀ (id : AST.ident) ty v,
      (le ! id) = some v →
      eval_expr (Etempvar id ty) v
  | eval_Eaddrof : ∀ a ty loc ofs,
      eval_lvalue a loc ofs Full →
      eval_expr (Eaddrof a ty) (.Vptr loc ofs)
  | eval_Eunop :  ∀ op a ty v1 v,
      eval_expr a v1 →
      sem_unary_operation op v1 (typeof a) m = some v →
      eval_expr (Eunop op a ty) v
  | eval_Ebinop : ∀ op a1 a2 ty v1 v2 v,
      eval_expr a1 v1 →
      eval_expr a2 v2 →
      sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = some v →
      eval_expr (Ebinop op a1 a2 ty) v
  | eval_Ecast :   ∀ a ty v1 v,
      eval_expr a v1 →
      sem_cast v1 (typeof a) ty m = some v →
      eval_expr (Ecast a ty) v
  | eval_Esizeof : ∀ ty1 ty,
      eval_expr (Esizeof ty1 ty) (Values.Vptrofs (Ptrofs.repr (sizeof ge ty1)))
  | eval_Ealignof : ∀ ty1 ty,
      eval_expr (Ealignof ty1 ty) (Values.Vptrofs (Ptrofs.repr (alignof ge ty1)))
  | eval_Elvalue : ∀ a loc ofs bf v,
      eval_lvalue a loc ofs bf →
      deref_loc (typeof a) m loc ofs bf v →
      eval_expr a v

/-- `eval_lvalue ge e m a b ofs` defines the evaluation of expression `a`
  in l-value position.  The result is the memory location `b, ofs`
  that contains the value of the expression `a`, and the bitfield `bf`
  designation. -/
inductive eval_lvalue : expr → Values.block → Ptrofs → bitfield → Prop where
  | eval_Evar_local :   ∀ (id : AST.ident) l ty,
      (e ! id) = some (l, ty) →
      eval_lvalue (Evar id ty) l Ptrofs.zero Full
  | eval_Evar_global : ∀ (id : AST.ident) l ty,
      (e ! id) = none →
      Globalenvs.Genv.find_symbol ge.genv_genv id = some l →
      eval_lvalue (Evar id ty) l Ptrofs.zero Full
  | eval_Ederef : ∀ a ty l ofs,
      eval_expr a (.Vptr l ofs) →
      eval_lvalue (Ederef a ty) l ofs Full
  | eval_Efield_struct :   ∀ a i ty l ofs id co att delta bf,
      eval_expr a (.Vptr l ofs) →
      typeof a = Tstruct id att →
      (ge.genv_cenv ! id) = some co →
      field_offset ge i (co_members co) = .OK (delta, bf) →
      eval_lvalue (Efield a i ty) l (Ptrofs.add ofs (Ptrofs.repr delta)) bf
  | eval_Efield_union :   ∀ a i ty l ofs id co att delta bf,
      eval_expr a (.Vptr l ofs) →
      typeof a = Tunion id att →
      (ge.genv_cenv ! id) = some co →
      union_field_offset ge i (co_members co) = .OK (delta, bf) →
      eval_lvalue (Efield a i ty) l (Ptrofs.add ofs (Ptrofs.repr delta)) bf

end

-- Rocq: Scheme eval_expr_ind2 := Minimality for eval_expr Sort Prop
-- Rocq:   with eval_lvalue_ind2 := Minimality for eval_lvalue Sort Prop.
-- Rocq: Combined Scheme eval_expr_lvalue_ind from eval_expr_ind2, eval_lvalue_ind2.
/- Lean: the minimality schemes are stated as theorems, derived from the recursor
`eval_expr.rec`; `eval_expr_lvalue_ind` is their conjunction. -/
section SCHEMES

variable (P : expr → Values.val → Prop) (P0 : expr → Values.block → Ptrofs → bitfield → Prop)
variable (h_const_int : ∀ i ty, P (Econst_int i ty) (.Vint i))
variable (h_const_float : ∀ f ty, P (Econst_float f ty) (.Vfloat f))
variable (h_const_single : ∀ f ty, P (Econst_single f ty) (.Vsingle f))
variable (h_const_long : ∀ i ty, P (Econst_long i ty) (.Vlong i))
variable (h_tempvar : ∀ id ty v, (le ! id) = some v → P (Etempvar id ty) v)
variable (h_addrof : ∀ a ty loc ofs, eval_lvalue ge e le m a loc ofs Full → P0 a loc ofs Full →
    P (Eaddrof a ty) (.Vptr loc ofs))
variable (h_unop : ∀ op a ty v1 v, eval_expr ge e le m a v1 → P a v1 →
    sem_unary_operation op v1 (typeof a) m = some v → P (Eunop op a ty) v)
variable (h_binop : ∀ op a1 a2 ty v1 v2 v, eval_expr ge e le m a1 v1 → P a1 v1 →
    eval_expr ge e le m a2 v2 → P a2 v2 →
    sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = some v → P (Ebinop op a1 a2 ty) v)
variable (h_cast : ∀ a ty v1 v, eval_expr ge e le m a v1 → P a v1 →
    sem_cast v1 (typeof a) ty m = some v → P (Ecast a ty) v)
variable (h_sizeof : ∀ ty1 ty, P (Esizeof ty1 ty) (Values.Vptrofs (Ptrofs.repr (sizeof ge ty1))))
variable (h_alignof : ∀ ty1 ty, P (Ealignof ty1 ty) (Values.Vptrofs (Ptrofs.repr (alignof ge ty1))))
variable (h_lvalue : ∀ a loc ofs bf v, eval_lvalue ge e le m a loc ofs bf → P0 a loc ofs bf →
    deref_loc (typeof a) m loc ofs bf v → P a v)
variable (h_var_local : ∀ id l ty, (e ! id) = some (l, ty) → P0 (Evar id ty) l Ptrofs.zero Full)
variable (h_var_global : ∀ id l ty, (e ! id) = none → Globalenvs.Genv.find_symbol ge.genv_genv id = some l →
    P0 (Evar id ty) l Ptrofs.zero Full)
variable (h_deref : ∀ a ty l ofs, eval_expr ge e le m a (.Vptr l ofs) → P a (.Vptr l ofs) →
    P0 (Ederef a ty) l ofs Full)
variable (h_field_struct : ∀ a i ty l ofs id co att delta bf,
    eval_expr ge e le m a (.Vptr l ofs) → P a (.Vptr l ofs) →
    typeof a = Tstruct id att → (ge.genv_cenv ! id) = some co →
    field_offset ge i (co_members co) = .OK (delta, bf) →
    P0 (Efield a i ty) l (Ptrofs.add ofs (Ptrofs.repr delta)) bf)
variable (h_field_union : ∀ a i ty l ofs id co att delta bf,
    eval_expr ge e le m a (.Vptr l ofs) → P a (.Vptr l ofs) →
    typeof a = Tunion id att → (ge.genv_cenv ! id) = some co →
    union_field_offset ge i (co_members co) = .OK (delta, bf) →
    P0 (Efield a i ty) l (Ptrofs.add ofs (Ptrofs.repr delta)) bf)

include h_const_int h_const_float h_const_single h_const_long h_tempvar h_addrof h_unop h_binop
  h_cast h_sizeof h_alignof h_lvalue h_var_local h_var_global h_deref h_field_struct
  h_field_union

theorem eval_expr_ind2 : ∀ a v, eval_expr ge e le m a v → P a v := by
  intro a v h
  induction h using eval_expr.rec (motive_2 := fun a l ofs bf _ => P0 a l ofs bf) with
  | eval_Econst_int i ty => exact h_const_int i ty
  | eval_Econst_float f ty => exact h_const_float f ty
  | eval_Econst_single f ty => exact h_const_single f ty
  | eval_Econst_long i ty => exact h_const_long i ty
  | eval_Etempvar id ty v h1 => exact h_tempvar id ty v h1
  | eval_Eaddrof a ty loc ofs h1 ih => exact h_addrof a ty loc ofs h1 ih
  | eval_Eunop op a ty v1 v h1 h2 ih => exact h_unop op a ty v1 v h1 ih h2
  | eval_Ebinop op a1 a2 ty v1 v2 v h1 h2 h3 ih1 ih2 => exact h_binop op a1 a2 ty v1 v2 v h1 ih1 h2 ih2 h3
  | eval_Ecast a ty v1 v h1 h2 ih => exact h_cast a ty v1 v h1 ih h2
  | eval_Esizeof ty1 ty => exact h_sizeof ty1 ty
  | eval_Ealignof ty1 ty => exact h_alignof ty1 ty
  | eval_Elvalue a loc ofs bf v h1 h2 ih => exact h_lvalue a loc ofs bf v h1 ih h2
  | eval_Evar_local id l ty h1 => exact h_var_local id l ty h1
  | eval_Evar_global id l ty h1 h2 => exact h_var_global id l ty h1 h2
  | eval_Ederef a ty l ofs h1 ih => exact h_deref a ty l ofs h1 ih
  | eval_Efield_struct a i ty l ofs id co att delta bf h1 h2 h3 h4 ih =>
      exact h_field_struct a i ty l ofs id co att delta bf h1 ih h2 h3 h4
  | eval_Efield_union a i ty l ofs id co att delta bf h1 h2 h3 h4 ih =>
      exact h_field_union a i ty l ofs id co att delta bf h1 ih h2 h3 h4

theorem eval_lvalue_ind2 : ∀ a l ofs bf, eval_lvalue ge e le m a l ofs bf → P0 a l ofs bf := by
  intro a l ofs bf h
  induction h using eval_lvalue.rec (motive_1 := fun a v _ => P a v) with
  | eval_Econst_int i ty => exact h_const_int i ty
  | eval_Econst_float f ty => exact h_const_float f ty
  | eval_Econst_single f ty => exact h_const_single f ty
  | eval_Econst_long i ty => exact h_const_long i ty
  | eval_Etempvar id ty v h1 => exact h_tempvar id ty v h1
  | eval_Eaddrof a ty loc ofs h1 ih => exact h_addrof a ty loc ofs h1 ih
  | eval_Eunop op a ty v1 v h1 h2 ih => exact h_unop op a ty v1 v h1 ih h2
  | eval_Ebinop op a1 a2 ty v1 v2 v h1 h2 h3 ih1 ih2 => exact h_binop op a1 a2 ty v1 v2 v h1 ih1 h2 ih2 h3
  | eval_Ecast a ty v1 v h1 h2 ih => exact h_cast a ty v1 v h1 ih h2
  | eval_Esizeof ty1 ty => exact h_sizeof ty1 ty
  | eval_Ealignof ty1 ty => exact h_alignof ty1 ty
  | eval_Elvalue a loc ofs bf v h1 h2 ih => exact h_lvalue a loc ofs bf v h1 ih h2
  | eval_Evar_local id l ty h1 => exact h_var_local id l ty h1
  | eval_Evar_global id l ty h1 h2 => exact h_var_global id l ty h1 h2
  | eval_Ederef a ty l ofs h1 ih => exact h_deref a ty l ofs h1 ih
  | eval_Efield_struct a i ty l ofs id co att delta bf h1 h2 h3 h4 ih =>
      exact h_field_struct a i ty l ofs id co att delta bf h1 ih h2 h3 h4
  | eval_Efield_union a i ty l ofs id co att delta bf h1 h2 h3 h4 ih =>
      exact h_field_union a i ty l ofs id co att delta bf h1 ih h2 h3 h4

theorem eval_expr_lvalue_ind :
    (∀ a v, eval_expr ge e le m a v → P a v) ∧
    (∀ a l ofs bf, eval_lvalue ge e le m a l ofs bf → P0 a l ofs bf) :=
  ⟨eval_expr_ind2 ge e le m P P0 h_const_int h_const_float h_const_single h_const_long h_tempvar
      h_addrof h_unop h_binop h_cast h_sizeof h_alignof h_lvalue h_var_local h_var_global h_deref
      h_field_struct h_field_union,
   eval_lvalue_ind2 ge e le m P P0 h_const_int h_const_float h_const_single h_const_long h_tempvar
      h_addrof h_unop h_binop h_cast h_sizeof h_alignof h_lvalue h_var_local h_var_global h_deref
      h_field_struct h_field_union⟩

end SCHEMES

/-- `eval_exprlist ge e m al tyl vl` evaluates a list of r-value
  expressions `al`, cast their values to the types given in `tyl`,
  and produces the list of cast values `vl`.  It is used to
  evaluate the arguments of function calls. -/
inductive eval_exprlist : List expr → List type → List Values.val → Prop where
  | eval_Enil :
      eval_exprlist [] [] []
  | eval_Econs :   ∀ a bl ty tyl v1 v2 vl,
      eval_expr ge e le m a v1 →
      sem_cast v1 (typeof a) ty m = some v2 →
      eval_exprlist bl tyl vl →
      eval_exprlist (a :: bl) (ty :: tyl) (v2 :: vl)

end EXPR

/-! ## Transition semantics for statements and functions -/

/-- Continuations -/
inductive cont : Type where
  | Kstop : cont
  | Kseq : statement → cont → cont       -- `Kseq s2 k` = after `s1` in `s1;s2`
  | Kloop1 : statement → statement → cont → cont -- `Kloop1 s1 s2 k` = after `s1` in `Sloop s1 s2`
  | Kloop2 : statement → statement → cont → cont -- `Kloop2 s1 s2 k` = after `s2` in `Sloop s1 s2`
  | Kswitch : cont → cont       -- catches `break` statements arising out of `switch`
  | Kcall : Option AST.ident →                  -- where to store result
           function →                      -- calling function
           env →                           -- local env of calling function
           temp_env →                      -- temporary env of calling function
           cont → cont

export cont (Kstop Kseq Kloop1 Kloop2 Kswitch Kcall)

instance : Inhabited cont := ⟨Kstop⟩

/-- Pop continuation until a call or stop -/
def call_cont (k : cont) : cont :=
  match k with
  | Kseq _s k => call_cont k
  | Kloop1 _s1 _s2 k => call_cont k
  | Kloop2 _s1 _s2 k => call_cont k
  | Kswitch k => call_cont k
  | _ => k

def is_call_cont (k : cont) : Prop :=
  match k with
  | Kstop => True
  | Kcall _ _ _ _ _ => True
  | _ => False

/-- States -/
inductive state : Type where
  | State
      (f : function)
      (s : statement)
      (k : cont)
      (e : env)
      (le : temp_env)
      (m : Mem.mem) : state
  | Callstate
      (fd : fundef)
      (args : List Values.val)
      (k : cont)
      (m : Mem.mem) : state
  | Returnstate
      (res : Values.val)
      (k : cont)
      (m : Mem.mem) : state

export state (State Callstate Returnstate)

instance : Inhabited state := ⟨Returnstate .Vundef Kstop Mem.empty⟩

mutual

/-- Find the statement and manufacture the continuation
  corresponding to a label -/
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
  | Sloop s1 s2 =>
      match find_label lbl s1 (Kloop1 s1 s2 k) with
      | some sk => some sk
      | none => find_label lbl s2 (Kloop2 s1 s2 k)
  | Sswitch _e sl =>
      find_label_ls lbl sl (Kswitch k)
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

/-! Semantics for allocation of variables and binding of parameters at
  function entry.  Two semantics are supported: one where
  parameters are local variables, reside in memory, and can have their address
  taken; the other where parameters are temporary variables and do not reside
  in memory.  We parameterize the `step` transition relation over the
  parameter binding semantics, then instantiate it later to give the two
  semantics described above. -/
variable (function_entry : function → List Values.val → Mem.mem → env → temp_env → Mem.mem → Prop)

/- Lean: the external-call specification (Rocq's axiomatized `external_call`), a Lean-only
section variable declared after Rocq's (CONVENTIONS P9). -/
variable (externalCallSpec : ExtSpec)

/-- Transition relation -/
inductive step : state → Events.trace → state → Prop where

  | step_assign :   ∀ f a1 a2 k e le m loc ofs bf v2 v m',
      eval_lvalue ge e le m a1 loc ofs bf →
      eval_expr ge e le m a2 v2 →
      sem_cast v2 (typeof a2) (typeof a1) m = some v →
      assign_loc ge (typeof a1) m loc ofs bf v m' →
      step (State f (Sassign a1 a2) k e le m)
        Events.E0 (State f Sskip k e le m')

  | step_set :   ∀ f id a k e le m v,
      eval_expr ge e le m a v →
      step (State f (Sset id a) k e le m)
        Events.E0 (State f Sskip k e (PTree.set id v le) m)

  | step_call :   ∀ f optid a al k e le m tyargs tyres cconv vf vargs fd,
      classify_fun (typeof a) = fun_case_f tyargs tyres cconv →
      eval_expr ge e le m a vf →
      eval_exprlist ge e le m al tyargs vargs →
      Globalenvs.Genv.find_funct ge.genv_genv vf = some fd →
      type_of_fundef fd = Tfunction tyargs tyres cconv →
      step (State f (Scall optid a al) k e le m)
        Events.E0 (Callstate fd vargs (Kcall optid f e le k) m)

  | step_builtin :   ∀ f optid ef tyargs al k e le m vargs t vres m',
      eval_exprlist ge e le m al tyargs vargs →
      Events.external_call externalCallSpec ef ge vargs m t vres m' →
      step (State f (Sbuiltin optid ef tyargs al) k e le m)
         t (State f Sskip k e (set_opttemp optid vres le) m')

  | step_seq :  ∀ f s1 s2 k e le m,
      step (State f (Ssequence s1 s2) k e le m)
        Events.E0 (State f s1 (Kseq s2 k) e le m)
  | step_skip_seq : ∀ f s k e le m,
      step (State f Sskip (Kseq s k) e le m)
        Events.E0 (State f s k e le m)
  | step_continue_seq : ∀ f s k e le m,
      step (State f Scontinue (Kseq s k) e le m)
        Events.E0 (State f Scontinue k e le m)
  | step_break_seq : ∀ f s k e le m,
      step (State f Sbreak (Kseq s k) e le m)
        Events.E0 (State f Sbreak k e le m)

  | step_ifthenelse :  ∀ f a s1 s2 k e le m v1 b,
      eval_expr ge e le m a v1 →
      bool_val v1 (typeof a) m = some b →
      step (State f (Sifthenelse a s1 s2) k e le m)
        Events.E0 (State f (if b then s1 else s2) k e le m)

  | step_loop : ∀ f s1 s2 k e le m,
      step (State f (Sloop s1 s2) k e le m)
        Events.E0 (State f s1 (Kloop1 s1 s2 k) e le m)
  | step_skip_or_continue_loop1 :  ∀ f s1 s2 k e le m x,
      x = Sskip ∨ x = Scontinue →
      step (State f x (Kloop1 s1 s2 k) e le m)
        Events.E0 (State f s2 (Kloop2 s1 s2 k) e le m)
  | step_break_loop1 :  ∀ f s1 s2 k e le m,
      step (State f Sbreak (Kloop1 s1 s2 k) e le m)
        Events.E0 (State f Sskip k e le m)
  | step_skip_loop2 : ∀ f s1 s2 k e le m,
      step (State f Sskip (Kloop2 s1 s2 k) e le m)
        Events.E0 (State f (Sloop s1 s2) k e le m)
  | step_break_loop2 : ∀ f s1 s2 k e le m,
      step (State f Sbreak (Kloop2 s1 s2 k) e le m)
        Events.E0 (State f Sskip k e le m)

  | step_return_0 : ∀ f k e le m m',
      Mem.free_list m (blocks_of_env ge e) = some m' →
      step (State f (Sreturn none) k e le m)
        Events.E0 (Returnstate .Vundef (call_cont k) m')
  | step_return_1 : ∀ f a k e le m v v' m',
      eval_expr ge e le m a v →
      sem_cast v (typeof a) f.fn_return m = some v' →
      Mem.free_list m (blocks_of_env ge e) = some m' →
      step (State f (Sreturn (some a)) k e le m)
        Events.E0 (Returnstate v' (call_cont k) m')
  | step_skip_call : ∀ f k e le m m',
      is_call_cont k →
      Mem.free_list m (blocks_of_env ge e) = some m' →
      step (State f Sskip k e le m)
        Events.E0 (Returnstate .Vundef k m')

  | step_switch : ∀ f a sl k e le m v n,
      eval_expr ge e le m a v →
      sem_switch_arg v (typeof a) = some n →
      step (State f (Sswitch a sl) k e le m)
        Events.E0 (State f (seq_of_labeled_statement (select_switch n sl)) (Kswitch k) e le m)
  | step_skip_break_switch : ∀ f x k e le m,
      x = Sskip ∨ x = Sbreak →
      step (State f x (Kswitch k) e le m)
        Events.E0 (State f Sskip k e le m)
  | step_continue_switch : ∀ f k e le m,
      step (State f Scontinue (Kswitch k) e le m)
        Events.E0 (State f Scontinue k e le m)

  | step_label : ∀ f lbl s k e le m,
      step (State f (Slabel lbl s) k e le m)
        Events.E0 (State f s k e le m)

  | step_goto : ∀ f lbl k e le m s' k',
      find_label lbl f.fn_body (call_cont k) = some (s', k') →
      step (State f (Sgoto lbl) k e le m)
        Events.E0 (State f s' k' e le m)

  | step_internal_function : ∀ f vargs k m e le m1,
      function_entry f vargs m e le m1 →
      step (Callstate (Internal f) vargs k m)
        Events.E0 (State f f.fn_body k e le m1)

  | step_external_function : ∀ ef targs tres cconv vargs k m vres t m',
      Events.external_call externalCallSpec ef ge vargs m t vres m' →
      step (Callstate (External ef targs tres cconv) vargs k m)
         t (Returnstate vres k m')

  | step_returnstate : ∀ v optid f e le k m,
      step (Returnstate v (Kcall optid f e le k) m)
        Events.E0 (State f Sskip k e (set_opttemp optid v le) m)

/-! ## Whole-program semantics -/

/-- Execution of whole programs are described as sequences of transitions
  from an initial state to a final state.  An initial state is a `Callstate`
  corresponding to the invocation of the ``main'' function of the program
  without arguments and with an empty continuation. -/
inductive initial_state (p : program) : state → Prop where
  | initial_state_intro : ∀ b f m0,
      -- Rocq: let ge := Genv.globalenv p in
      Globalenvs.Genv.init_mem (program_of_program p) = some m0 →
      Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv (program_of_program p)) p.prog_main = some b →
      Globalenvs.Genv.find_funct_ptr (Globalenvs.Genv.globalenv (program_of_program p)) b = some f →
      type_of_fundef f = Tfunction [] type_int32s AST.cc_default →
      initial_state p (Callstate f [] Kstop m0)

/-- A final state is a `Returnstate` with an empty continuation. -/
inductive final_state : state → I32 → Prop where
  | final_state_intro : ∀ r m,
      final_state (Returnstate (.Vint r) Kstop m) r

end SEMANTICS

/-- The two semantics for function parameters.  First, parameters as local variables. -/
inductive function_entry1 (ge : genv) (f : function) (vargs : List Values.val) (m : Mem.mem) (e : env)
    (le : temp_env) (m' : Mem.mem) : Prop where
  | function_entry1_intro : ∀ m1,
      list_norepet (var_names f.fn_params ++ var_names f.fn_vars) →
      alloc_variables ge empty_env m (f.fn_params ++ f.fn_vars) e m1 →
      bind_parameters ge e m1 f.fn_params vargs m' →
      le = create_undef_temps f.fn_temps →
      function_entry1 ge f vargs m e le m'

abbrev step1 (ge : genv) := step ge (function_entry1 ge)

/-- Second, parameters as temporaries. -/
inductive function_entry2 (ge : genv) (f : function) (vargs : List Values.val) (m : Mem.mem) (e : env)
    (le : temp_env) (m' : Mem.mem) : Prop where
  | function_entry2_intro :
      list_norepet (var_names f.fn_vars) →
      list_norepet (var_names f.fn_params) →
      list_disjoint (var_names f.fn_params) (var_names f.fn_temps) →
      alloc_variables ge empty_env m f.fn_vars e m' →
      bind_parameter_temps f.fn_params vargs (create_undef_temps f.fn_temps) = some le →
      function_entry2 ge f vargs m e le m'

abbrev step2 (ge : genv) := step ge (function_entry2 ge)

/-- Wrapping up these definitions in two small-step semantics. -/
def semantics1 (externalCallSpec : ExtSpec) (p : program) : Smallstep.semantics :=
  Smallstep.Semantics_gen state genv (fun ge => step1 ge externalCallSpec) (initial_state p) final_state
    (globalenv p) (Globalenvs.Genv.to_senv (globalenv p).genv_genv)

def semantics2 (externalCallSpec : ExtSpec) (p : program) : Smallstep.semantics :=
  Smallstep.Semantics_gen state genv (fun ge => step2 ge externalCallSpec) (initial_state p) final_state
    (globalenv p) (Globalenvs.Genv.to_senv (globalenv p).genv_genv)

/-- Lean: every Clight step emits at most one event when external calls do (Rocq proves it
inside `semantics_receptive`); shared by the two entry conventions. -/
private theorem step_single_events {externalCallSpec : ExtSpec}
    (hExternal : externalCallSpec.SingleEvents) {ge : genv}
    {function_entry : function → List Values.val → Mem.mem → env → temp_env → Mem.mem → Prop} {s t s'}
    (h : step ge function_entry externalCallSpec s t s') : t.length ≤ 1 := by
  cases h <;> first
    | apply Events.external_call_trace_length_props _ hExternal <;> assumption
    | simp [Events.E0]

/-- Lean: the single-event property of `semantics1`. -/
theorem semantics1_single_events (externalCallSpec : ExtSpec)
    (hExternal : externalCallSpec.SingleEvents) (p : program) :
    Smallstep.single_events (semantics1 externalCallSpec p) := by
  intro s t s' h
  exact step_single_events hExternal h

/-- Lean: the single-event property of `semantics2`. -/
theorem semantics2_single_events (externalCallSpec : ExtSpec)
    (hExternal : externalCallSpec.SingleEvents) (p : program) :
    Smallstep.single_events (semantics2 externalCallSpec p) := by
  intro s t s' h
  exact step_single_events hExternal h

/-- This semantics is receptive to changes in events. -/
theorem semantics_receptive (externalCallSpec : ExtSpec)
    (hExternal : externalCallSpec.ReceptiveDeterminate)
    (hSingle : externalCallSpec.SingleEvents) :
    ∀ (p : program), Smallstep.receptive (semantics1 externalCallSpec p) := by
  intro p
  refine ⟨?_, semantics1_single_events externalCallSpec hSingle p⟩
  intro s t1 s1 t2 h hmatch
  change step1 (globalenv p) externalCallSpec s t1 s1 at h
  change Events.match_traces (Globalenvs.Genv.to_senv (globalenv p).genv_genv) t1 t2 at hmatch
  show ∃ s2, step1 (globalenv p) externalCallSpec s t2 s2
  have hwf : Globalenvs.Senv.Wf (Globalenvs.Genv.to_senv (globalenv p).genv_genv) :=
    Globalenvs.Genv.globalenv_to_senv_wf (program_of_program p)
  have H0 : t1 = Events.E0 → ∃ s2, step1 (globalenv p) externalCallSpec s t2 s2 := by
    intro ht; subst ht; cases hmatch; exact ⟨s1, h⟩
  cases h with
  | step_builtin f optid ef tyargs al k e le m vargs t vres m' h1 h2 =>
      obtain ⟨vres2, m2, EC2⟩ :=
        Events.external_call_receptive_props _ hExternal ef _ vargs m t1 vres m' t2 hwf h2 hmatch
      exact ⟨_, step.step_builtin f optid ef tyargs al k e le m vargs t2 vres2 m2 h1 EC2⟩
  | step_external_function ef targs tres cconv vargs k m vres t m' h1 =>
      obtain ⟨vres2, m2, EC2⟩ :=
        Events.external_call_receptive_props _ hExternal ef _ vargs m t1 vres m' t2 hwf h1 hmatch
      exact ⟨Returnstate vres2 k m2,
        step.step_external_function ef targs tres cconv vargs k m vres2 t2 m2 EC2⟩
  | _ => exact H0 rfl

end CompCert.Clight

/-! Lean: dot-notation convenience (ADAPTATIONS §2.5):
`a.typeof` for a Clight expression `a`. -/
namespace CompCert.Clight
namespace expr
mirror_alias typeof => Clight.typeof
end expr
end CompCert.Clight

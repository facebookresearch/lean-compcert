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
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.x86_64.Archi
import CompCert.lean.support.MirrorAlias

-- Lean port of CompCert 3.17 common/AST.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.AST

/-! This file defines a number of data types and operations used in
  the abstract syntax trees of many of the intermediate languages. -/

-- Rocq: From Coq Require Import String.
-- Rocq: Require Import Coqlib Maps Errors Integers Floats.
-- Rocq: Require Archi.

open CompCert.Coqlib CompCert.Maps CompCert.Errors CompCert.Integers CompCert.Floats

-- Rocq: Set Implicit Arguments.

/-! # Syntactic elements -/

/-- Identifiers (names of local variables, of global symbols and functions,
  etc) are represented by the type `positive` of positive integers. -/
abbrev ident := positive

abbrev ident_eq := peq

/-- The intermediate languages are weakly typed, using the following types: -/
inductive typ : Type where
  | Tint                /- 32-bit integers or pointers -/
  | Tfloat              /- 64-bit double-precision floats -/
  | Tlong               /- 64-bit integers -/
  | Tsingle             /- 32-bit single-precision floats -/
  | Tany32              /- any 32-bit value -/
  | Tany64              /- any 64-bit value, i.e. any value -/
  deriving Repr, DecidableEq, Inhabited
export typ (Tint Tfloat Tlong Tsingle Tany32 Tany64)

abbrev typ_eq (t1 t2 : typ) : Decidable (t1 = t2) :=
  inferInstance
-- Rocq: Global Opaque typ_eq.

abbrev list_typ_eq (l1 l2 : List typ) : Decidable (l1 = l2) :=
  inferInstance

def Tptr : typ := if Archi.ptr64 then Tlong else Tint

def typesize (ty : typ) : Int :=
  match ty with
  | Tint => 4
  | Tfloat => 8
  | Tlong => 8
  | Tsingle => 4
  | Tany32 => 4
  | Tany64 => 8

theorem typesize_pos : ∀ ty, typesize ty > 0 := by
  intro ty; cases ty <;> decide

theorem typesize_Tptr : typesize Tptr = if Archi.ptr64 then 8 else 4 := by
  unfold Tptr; cases Archi.ptr64 <;> rfl

/-- All values of size 32 bits are also of type `Tany32`.  All values
  are of type `Tany64`.  This corresponds to the following subtyping
  relation over types. -/
def subtype (ty1 ty2 : typ) : Bool :=
  match ty1, ty2 with
  | Tint, Tint => true
  | Tlong, Tlong => true
  | Tfloat, Tfloat => true
  | Tsingle, Tsingle => true
  | Tint, Tany32 | Tsingle, Tany32 | Tany32, Tany32 => true
  | _, Tany64 => true
  | _, _ => false

def subtype_list (tyl1 tyl2 : List typ) : Bool :=
  match tyl1, tyl2 with
  | [], [] => true
  | ty1 :: tys1, ty2 :: tys2 => subtype ty1 ty2 && subtype_list tys1 tys2
  | _, _ => false

/-- To describe function arguments and function return values,
    we use the more precise types below. -/
inductive xtype : Type where
  | Xbool               /- Boolean value (0 or 1) -/
  | Xint8signed         /- 8-bit signed integer -/
  | Xint8unsigned       /- 8-bit unsigned integer -/
  | Xint16signed        /- 16-bit signed integer -/
  | Xint16unsigned      /- 16-bit unsigned integer -/
  | Xint                /- 32-bit integers or pointers -/
  | Xfloat              /- 64-bit double-precision floats -/
  | Xlong               /- 64-bit integers -/
  | Xsingle             /- 32-bit single-precision floats -/
  | Xptr                /- pointers and pointer-sized integers -/
  | Xany32              /- any 32-bit value -/
  | Xany64              /- any 64-bit value, i.e. any value -/
  | Xvoid               /- no meaningful value -/
  deriving Repr, DecidableEq, Inhabited
export xtype (Xbool Xint8signed Xint8unsigned Xint16signed Xint16unsigned Xint Xfloat Xlong
  Xsingle Xptr Xany32 Xany64 Xvoid)

def Xsize_t : xtype := if Archi.ptr64 then Xlong else Xint

abbrev xtype_eq (t1 t2 : xtype) : Decidable (t1 = t2) :=
  inferInstance
-- Rocq: Global Opaque xtype_eq.

def inj_type (t : typ) : xtype :=
  match t with
  | Tint => Xint
  | Tfloat => Xfloat
  | Tlong => Xlong
  | Tsingle => Xsingle
  | Tany32 => Xany32
  | Tany64 => Xany64

def proj_xtype (x : xtype) : typ :=
  match x with
  | Xbool | Xint8signed | Xint8unsigned | Xint16signed | Xint16unsigned | Xint => Tint
  | Xfloat => Tfloat
  | Xlong => Tlong
  | Xsingle => Tsingle
  | Xptr => Tptr
  | Xany32 => Tany32
  | Xany64 => Tany64
  | Xvoid => Tint

theorem proj_inj_type : ∀ t, proj_xtype (inj_type t) = t := by
  intro t; cases t <;> rfl

/-- Additionally, function definitions and function calls are annotated
  by function signatures indicating:
- the number and types of arguments;
- the type of the returned value;
- additional information on which calling convention to use.

These signatures are used in particular to determine appropriate
calling conventions for the function. -/
structure calling_convention : Type where
  mkcallconv ::
  cc_vararg : Option Int    /- variable-arity function (+ number of fixed args) -/
  cc_unproto : Bool         /- old-style unprototyped function -/
  cc_structret : Bool       /- function returning a struct -/
  deriving Repr, DecidableEq, Inhabited
export calling_convention (mkcallconv cc_vararg cc_unproto cc_structret)

def cc_default : calling_convention :=
  { cc_vararg := none, cc_unproto := false, cc_structret := false }

abbrev calling_convention_eq (x y : calling_convention) : Decidable (x = y) := inferInstance
-- Rocq: Global Opaque calling_convention_eq.

structure signature : Type where
  mksignature ::
  sig_args : List xtype
  sig_res : xtype
  sig_cc : calling_convention
  deriving Repr, DecidableEq, Inhabited
export signature (mksignature sig_args sig_res sig_cc)

def proj_sig_args (s : signature) : List typ := List.map proj_xtype s.sig_args
def proj_sig_res (s : signature) : typ := proj_xtype s.sig_res

abbrev signature_eq (s1 s2 : signature) : Decidable (s1 = s2) :=
  inferInstance
-- Rocq: Global Opaque signature_eq.

-- Rocq: Declare Scope asttyp_scope.
-- Rocq: Notation "[ ---> y ]" := (mksignature nil y cc_default) : asttyp_scope.
-- Rocq: Notation "[ x ---> y ]" := (mksignature (@cons xtype x nil) y cc_default) : asttyp_scope.
-- Rocq: Notation "[ x1 ; x2 ; .. ; xn ---> y ]" :=
--   (mksignature (@cons xtype x1 (@cons xtype x2 .. (@cons xtype xn nil) ..)) y cc_default) : asttyp_scope.
-- Lean: `--->` starts a Lean comment, so the notation is written `mksignature [x1, ..., xn] y cc_default`.
-- Rocq: Delimit Scope asttyp_scope with asttyp.
-- Rocq: Local Open Scope asttyp_scope.

def signature_main : signature := mksignature [] Xint cc_default

/-- Memory accesses (load and store instructions) are annotated by
  a ``memory chunk'' indicating the type, size and signedness of the
  chunk of memory being accessed. -/
inductive memory_chunk : Type where
  | Mbool           /- 8-bit integer containing 0 or 1 -/
  | Mint8signed     /- 8-bit signed integer -/
  | Mint8unsigned   /- 8-bit unsigned integer -/
  | Mint16signed    /- 16-bit signed integer -/
  | Mint16unsigned  /- 16-bit unsigned integer -/
  | Mint32          /- 32-bit integer, or pointer -/
  | Mint64          /- 64-bit integer -/
  | Mfloat32        /- 32-bit single-precision float -/
  | Mfloat64        /- 64-bit double-precision float -/
  | Many32          /- any value that fits in 32 bits -/
  | Many64          /- any value -/
  deriving Repr, DecidableEq, Inhabited
export memory_chunk (Mbool Mint8signed Mint8unsigned Mint16signed Mint16unsigned Mint32 Mint64
  Mfloat32 Mfloat64 Many32 Many64)

abbrev chunk_eq (c1 c2 : memory_chunk) : Decidable (c1 = c2) :=
  inferInstance
-- Rocq: Global Opaque chunk_eq.

def Mptr : memory_chunk := if Archi.ptr64 then Mint64 else Mint32

/-- The type (integer/pointer or float) of a chunk. -/
def type_of_chunk (c : memory_chunk) : typ :=
  match c with
  | Mbool => Tint
  | Mint8signed => Tint
  | Mint8unsigned => Tint
  | Mint16signed => Tint
  | Mint16unsigned => Tint
  | Mint32 => Tint
  | Mint64 => Tlong
  | Mfloat32 => Tsingle
  | Mfloat64 => Tfloat
  | Many32 => Tany32
  | Many64 => Tany64

theorem type_of_Mptr : type_of_chunk Mptr = Tptr := by
  unfold Mptr Tptr; cases Archi.ptr64 <;> rfl

/-- Same, as an extended type. -/
def xtype_of_chunk (c : memory_chunk) : xtype :=
  match c with
  | Mbool => Xbool
  | Mint8signed => Xint8signed
  | Mint8unsigned => Xint8unsigned
  | Mint16signed => Xint16signed
  | Mint16unsigned => Xint16unsigned
  | Mint32 => Xint
  | Mint64 => Xlong
  | Mfloat32 => Xsingle
  | Mfloat64 => Xfloat
  | Many32 => Xany32
  | Many64 => Xany64

theorem proj_xtype_of_chunk :
    ∀ chunk, proj_xtype (xtype_of_chunk chunk) = type_of_chunk chunk := by
  intro chunk; cases chunk <;> rfl

/-- The chunk that is appropriate to store and reload a value of
  the given type, without losing information. -/
def chunk_of_type (ty : typ) : memory_chunk :=
  match ty with
  | Tint => Mint32
  | Tfloat => Mfloat64
  | Tlong => Mint64
  | Tsingle => Mfloat32
  | Tany32 => Many32
  | Tany64 => Many64

theorem chunk_of_Tptr : chunk_of_type Tptr = Mptr := by
  unfold Mptr Tptr; cases Archi.ptr64 <;> rfl

/-- Initialization data for global variables. -/
inductive init_data : Type where
  | Init_int8 : int → init_data
  | Init_int16 : int → init_data
  | Init_int32 : int → init_data
  | Init_int64 : int64 → init_data
  | Init_float32 : float32 → init_data
  | Init_float64 : float → init_data
  | Init_space : Int → init_data
  | Init_addrof : ident → ptrofs → init_data  /- address of symbol + offset -/
  deriving Inhabited
export init_data (Init_int8 Init_int16 Init_int32 Init_int64 Init_float32 Init_float64 Init_space
  Init_addrof)

def init_data_size (i : init_data) : Int :=
  match i with
  | Init_int8 _ => 1
  | Init_int16 _ => 2
  | Init_int32 _ => 4
  | Init_int64 _ => 8
  | Init_float32 _ => 4
  | Init_float64 _ => 8
  | Init_addrof _ _ => if Archi.ptr64 then 8 else 4
  | Init_space n => max n 0

def init_data_list_size (il : List init_data) : Int :=
  match il with
  | [] => 0
  | i :: il' => init_data_size i + init_data_list_size il'

theorem init_data_size_pos :
    ∀ i, init_data_size i ≥ 0 := by
  intro i; cases i <;> simp only [init_data_size] <;> (try split) <;> omega

theorem init_data_list_size_pos :
    ∀ il, init_data_list_size il ≥ 0 := by
  intro il; induction il with
  | nil => simp [init_data_list_size]
  | cons a il ih => have := init_data_size_pos a; simp only [init_data_list_size]; omega

/-- Information attached to global variables. -/
structure globvar (V : Type) : Type where
  mkglobvar ::
  gvar_info : V                     /- language-dependent info, e.g. a type -/
  gvar_init : List init_data        /- initialization data -/
  gvar_readonly : Bool              /- read-only variable? (const) -/
  gvar_volatile : Bool              /- volatile variable? -/
  deriving Inhabited
export globvar (mkglobvar gvar_info gvar_init gvar_readonly gvar_volatile)

/-- Whole programs consist of:
- a collection of global definitions (name and description);
- a set of public names (the names that are visible outside
  this compilation unit);
- the name of the ``main'' function that serves as entry point in the program.

A global definition is either a global function or a global variable.
The type of function descriptions and that of additional information
for variables vary among the various intermediate languages and are
taken as parameters to the `program` type.  The other parts of whole
programs are common to all languages. -/
inductive globdef (F V : Type) : Type where
  | Gfun (f : F)
  | Gvar (v : globvar V)
export globdef (Gfun Gvar)

-- Rocq: Arguments Gfun [F V].
-- Rocq: Arguments Gvar [F V].

structure program (F V : Type) : Type where
  mkprogram ::
  prog_defs : List (ident × globdef F V)
  prog_public : List ident
  prog_main : ident
export program (mkprogram prog_defs prog_public prog_main)

def prog_defs_names {F V : Type} (p : program F V) : List ident :=
  List.map Prod.fst p.prog_defs

/-- The "definition map" of a program maps names of globals to their definitions.
  If several definitions have the same name, the one appearing last in `p.(prog_defs)` wins. -/
def prog_defmap {F V : Type} (p : program F V) : PTree.t (globdef F V) :=
  PTree_Properties.of_list p.prog_defs

section DEFMAP

variable {F V : Type}
variable (p : program F V)

theorem in_prog_defmap :
    ∀ id g, PTree.get id (prog_defmap p) = some g → (id, g) ∈ prog_defs p :=
  PTree_Properties.in_of_list _

theorem prog_defmap_dom :
    ∀ id, 0 < id → id ∈ prog_defs_names p → ∃ g, PTree.get id (prog_defmap p) = some g :=
  PTree_Properties.of_list_dom _

theorem prog_defmap_unique :
    ∀ defs1 id g defs2, 0 < id →
    prog_defs p = defs1 ++ (id, g) :: defs2 →
    ¬ id ∈ List.map Prod.fst defs2 →
    PTree.get id (prog_defmap p) = some g := by
  intro defs1 id g defs2 hid H H'
  unfold prog_defmap; rw [H]; exact PTree_Properties.of_list_unique _ _ _ _ hid H'

theorem prog_defmap_norepet :
    ∀ id g, 0 < id →
    list_norepet (prog_defs_names p) →
    (id, g) ∈ prog_defs p →
    PTree.get id (prog_defmap p) = some g :=
  fun id g hid => PTree_Properties.of_list_norepet _ id g hid

end DEFMAP

/-! # Generic transformations over programs -/

/-! We now define a general iterator over programs that applies a given
  code transformation function to all function descriptions and leaves
  the other parts of the program unchanged. -/

section TRANSF_PROGRAM

variable {A B V : Type}
variable (transf : A → B)

def transform_program_globdef (idg : ident × globdef A V) : ident × globdef B V :=
  match idg with
  | (id, Gfun f) => (id, Gfun (transf f))
  | (id, Gvar v) => (id, Gvar v)

def transform_program (p : program A V) : program B V :=
  mkprogram
    (List.map (transform_program_globdef transf) p.prog_defs)
    p.prog_public
    p.prog_main

end TRANSF_PROGRAM

/-! The following is a more general presentation of `transform_program`:
- Global variable information can be transformed, in addition to function
  definitions.
- The transformation functions can fail and return an error message.
- The transformation for function definitions receives a global context
  (derived from the compilation unit being transformed) as additiona
  argument.
- The transformation functions receive the name of the global as
  additional argument. -/

-- Rocq: Local Open Scope error_monad_scope.

section TRANSF_PROGRAM_GEN

variable {A B V W : Type}
variable (transf_fun : ident → A → res B)
variable (transf_var : ident → V → res W)

def transf_globvar (i : ident) (g : globvar V) : res (globvar W) :=
  Errors.bind (transf_var i g.gvar_info) fun info' =>
  OK (mkglobvar info' g.gvar_init g.gvar_readonly g.gvar_volatile)

def transf_globdefs (l : List (ident × globdef A V)) : res (List (ident × globdef B W)) :=
  match l with
  | [] => OK []
  | (id, Gfun f) :: l' =>
    match transf_fun id f with
      | Error msg => Error (MSG "In function " :: CTX id :: MSG ": " :: msg)
      | OK tf =>
        Errors.bind (transf_globdefs l') fun tl' => OK ((id, Gfun tf) :: tl')
  | (id, Gvar v) :: l' =>
    match transf_globvar transf_var id v with
      | Error msg => Error (MSG "In variable " :: CTX id :: MSG ": " :: msg)
      | OK tv =>
        Errors.bind (transf_globdefs l') fun tl' => OK ((id, Gvar tv) :: tl')

def transform_partial_program2 (p : program A V) : res (program B W) :=
  Errors.bind (transf_globdefs transf_fun transf_var p.prog_defs) fun gl' =>
  OK (mkprogram gl' p.prog_public p.prog_main)

end TRANSF_PROGRAM_GEN

/-! The following is a special case of `transform_partial_program2`,
  where only function definitions are transformed, but not variable definitions. -/

section TRANSF_PARTIAL_PROGRAM

variable {A B V : Type}
variable (transf_fun : A → res B)

def transform_partial_program (p : program A V) : res (program B V) :=
  transform_partial_program2 (fun _i f => transf_fun f) (fun _i v => OK v) p

end TRANSF_PARTIAL_PROGRAM

theorem transform_program_partial_program :
    ∀ {A B V : Type} (transf_fun : A → B) (p : program A V),
    transform_partial_program (fun f => OK (transf_fun f)) p =
      OK (transform_program transf_fun p) := by
  intro A B V transf_fun p
  unfold transform_partial_program transform_partial_program2
  have EQ : ∀ l,
      transf_globdefs (fun _i f => OK (transf_fun f)) (fun _i (v : V) => OK v) l =
      OK (List.map (transform_program_globdef transf_fun) l) := by
    intro l; induction l with
    | nil => rfl
    | cons idg l ih =>
      obtain ⟨id, g⟩ := idg
      cases g <;> simp [transf_globdefs, transf_globvar, transform_program_globdef, ih, Errors.bind]
  rw [EQ]; rfl

/-! # External functions -/

/-- For most languages, the functions composing the program are either
  internal functions, defined within the language, or external functions,
  defined outside.  External functions include system calls but also
  compiler built-in functions.  We define a type for external functions
  and associated operations. -/
inductive external_function : Type where
  /-- A system call or library function.  Produces an event
         in the trace. -/
  | EF_external (name : String) (sg : signature)
  /-- A compiler built-in function.  Behaves like an external, but
         can be inlined by the compiler. -/
  | EF_builtin (name : String) (sg : signature)
  /-- A function from the run-time library.  Behaves like an
         external, but must not be redefined. -/
  | EF_runtime (name : String) (sg : signature)
  /-- A volatile read operation.  If the address given as first argument
         points within a volatile global variable, generate an
         event and return the value found in this event.  Otherwise,
         produce no event and behave like a regular memory load. -/
  | EF_vload (chunk : memory_chunk)
  /-- A volatile store operation.   If the address given as first argument
         points within a volatile global variable, generate an event.
         Otherwise, produce no event and behave like a regular memory store. -/
  | EF_vstore (chunk : memory_chunk)
  /-- Dynamic memory allocation.  Takes the requested size in bytes
         as argument; returns a pointer to a fresh block of the given size.
         Produces no observable event. -/
  | EF_malloc
  /-- Dynamic memory deallocation.  Takes a pointer to a block
         allocated by an `EF_malloc` external call and frees the
         corresponding block.
         Produces no observable event. -/
  | EF_free
  /-- Block copy, of `sz` bytes, between addresses that are `al`-aligned. -/
  | EF_memcpy (sz : Int) (al : Int)
  /-- A programmer-supplied annotation.  Takes zero, one or several arguments,
         produces an event carrying the text and the values of these arguments,
         and returns no value. -/
  | EF_annot (kind : positive) (text : String) (targs : List typ)
  /-- Another form of annotation that takes one argument, produces
         an event carrying the text and the value of this argument,
         and returns the value of the argument. -/
  | EF_annot_val (kind : positive) (text : String) (targ : typ)
  /-- Inline `asm` statements.  Semantically, treated like an
         annotation with no parameters (`EF_annot text nil`).  To be
         used with caution, as it can invalidate the semantic
         preservation theorem.  Generated only if `-finline-asm` is
         given. -/
  | EF_inline_asm (text : String) (sg : signature) (clobbers : List String)
  /-- Transport debugging information from the front-end to the generated
         assembly.  Takes zero, one or several arguments like `EF_annot`.
         Unlike `EF_annot`, produces no observable event. -/
  | EF_debug (kind : positive) (text : ident) (targs : List typ)
  deriving Repr, DecidableEq, Inhabited
export external_function (EF_external EF_builtin EF_runtime EF_vload EF_vstore EF_malloc EF_free
  EF_memcpy EF_annot EF_annot_val EF_inline_asm EF_debug)

/-- The type signature of an external function. -/
def ef_sig (ef : external_function) : signature :=
  match ef with
  | EF_external _name sg => sg
  | EF_builtin _name sg => sg
  | EF_runtime _name sg => sg
  | EF_vload chunk => mksignature [Xptr] (xtype_of_chunk chunk) cc_default
  | EF_vstore chunk => mksignature [Xptr, xtype_of_chunk chunk] Xvoid cc_default
  | EF_malloc => mksignature [Xsize_t] Xptr cc_default
  | EF_free => mksignature [Xptr] Xvoid cc_default
  | EF_memcpy _sz _al => mksignature [Xptr, Xptr] Xvoid cc_default
  | EF_annot _kind _text targs => mksignature (List.map inj_type targs) Xvoid cc_default
  | EF_annot_val _kind _text targ => mksignature [inj_type targ] (inj_type targ) cc_default
  | EF_inline_asm _text sg _clob => sg
  | EF_debug _kind _text targs => mksignature (List.map inj_type targs) Xvoid cc_default

/-- Whether an external function should be inlined by the compiler. -/
def ef_inline (ef : external_function) : Bool :=
  match ef with
  | EF_external _name _sg => false
  | EF_builtin _name _sg => true
  | EF_runtime _name _sg => false
  | EF_vload _chunk => true
  | EF_vstore _chunk => true
  | EF_malloc => false
  | EF_free => false
  | EF_memcpy _sz _al => true
  | EF_annot _kind _text _targs => true
  | EF_annot_val _kind _text _rg => true
  | EF_inline_asm _text _sg _clob => true
  | EF_debug _kind _text _targs => true

/-- Whether an external function must reload its arguments. -/
def ef_reloads (ef : external_function) : Bool :=
  match ef with
  | EF_annot _kind _text _targs => false
  | EF_debug _kind _text _targs => false
  | _ => true

/-- Equality between external functions.  Used in module `Allocation`. -/
abbrev external_function_eq (ef1 ef2 : external_function) : Decidable (ef1 = ef2) :=
  inferInstance
-- Rocq: Global Opaque external_function_eq.

/-- Function definitions are the union of internal and external functions. -/
inductive fundef (F : Type) : Type where
  | Internal : F → fundef F
  | External : external_function → fundef F
export fundef (Internal External)

-- Rocq: Arguments External [F].

section TRANSF_FUNDEF

variable {A B : Type}
variable (transf : A → B)

def transf_fundef (fd : fundef A) : fundef B :=
  match fd with
  | Internal f => Internal (transf f)
  | External ef => External ef

end TRANSF_FUNDEF

section TRANSF_PARTIAL_FUNDEF

variable {A B : Type}
variable (transf_partial : A → res B)

def transf_partial_fundef (fd : fundef A) : res (fundef B) :=
  match fd with
  | Internal f => Errors.bind (transf_partial f) fun f' => OK (Internal f')
  | External ef => OK (External ef)

end TRANSF_PARTIAL_FUNDEF

/-! # Register pairs -/

-- Rocq: Set Contextual Implicit.

/-- In some intermediate languages (LTL, Mach), 64-bit integers can be
  split into two 32-bit halves and held in a pair of registers.
  Syntactically, this is captured by the type `rpair` below. -/
inductive rpair (A : Type) : Type where
  | One (r : A)
  | Twolong (rhi rlo : A)
  deriving Repr, DecidableEq, Inhabited
export rpair (One Twolong)

def typ_rpair {A : Type} (typ_of : A → typ) (p : rpair A) : typ :=
  match p with
  | One r => typ_of r
  | Twolong _rhi _rlo => Tlong

def map_rpair {A B : Type} (f : A → B) (p : rpair A) : rpair B :=
  match p with
  | One r => One (f r)
  | Twolong rhi rlo => Twolong (f rhi) (f rlo)

def regs_of_rpair {A : Type} (p : rpair A) : List A :=
  match p with
  | One r => r :: []
  | Twolong rhi rlo => rhi :: rlo :: []

def regs_of_rpairs {A : Type} (l : List (rpair A)) : List A :=
  match l with
  | [] => []
  | p :: l => regs_of_rpair p ++ regs_of_rpairs l

theorem in_regs_of_rpairs :
    ∀ {A : Type} (x : A) p, x ∈ regs_of_rpair p → ∀ l, p ∈ l → x ∈ regs_of_rpairs l := by
  intro A x p H l
  induction l with
  | nil => intro h; cases h
  | cons a l ih =>
    intro h
    simp only [regs_of_rpairs, List.mem_append]
    cases h with
    | head => exact Or.inl H
    | tail _ h => exact Or.inr (ih h)

theorem in_regs_of_rpairs_inv :
    ∀ {A : Type} (x : A) l, x ∈ regs_of_rpairs l → ∃ p, p ∈ l ∧ x ∈ regs_of_rpair p := by
  intro A x l
  induction l with
  | nil => intro h; cases h
  | cons a l ih =>
    intro h
    simp only [regs_of_rpairs, List.mem_append] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨p, hp, hx⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, hx⟩

def forall_rpair {A : Type} (P : A → Prop) (p : rpair A) : Prop :=
  match p with
  | One r => P r
  | Twolong rhi rlo => P rhi ∧ P rlo

/-! # Arguments and results to builtin functions -/

inductive builtin_arg (A : Type) : Type where
  | BA (x : A)
  | BA_int (n : int)
  | BA_long (n : int64)
  | BA_float (f : float)
  | BA_single (f : float32)
  | BA_loadstack (chunk : memory_chunk) (ofs : ptrofs)
  | BA_addrstack (ofs : ptrofs)
  | BA_loadglobal (chunk : memory_chunk) (id : ident) (ofs : ptrofs)
  | BA_addrglobal (id : ident) (ofs : ptrofs)
  | BA_splitlong (hi lo : builtin_arg A)
  | BA_addptr (a1 a2 : builtin_arg A)
  deriving Inhabited, DecidableEq
export builtin_arg (BA BA_int BA_long BA_float BA_single BA_loadstack BA_addrstack BA_loadglobal
  BA_addrglobal BA_splitlong BA_addptr)

inductive builtin_res (A : Type) : Type where
  | BR (x : A)
  | BR_none
  | BR_splitlong (hi lo : builtin_res A)
  deriving Inhabited, DecidableEq
export builtin_res (BR BR_none BR_splitlong)

def eq_builtin_arg {A : Type} (eq : ∀ x y : A, Decidable (x = y)) :
    ∀ x y : builtin_arg A, Decidable (x = y) :=
  letI : DecidableEq A := eq
  fun _ _ => inferInstance

def eq_builtin_res {A : Type} (eq : ∀ x y : A, Decidable (x = y)) :
    ∀ x y : builtin_res A, Decidable (x = y) :=
  letI : DecidableEq A := eq
  fun _ _ => inferInstance

-- Rocq: Arguments eq_builtin_arg {A}.
-- Rocq: Arguments eq_builtin_res {A}.
-- Rocq: Global Opaque eq_builtin_arg eq_builtin_res.

def globals_of_builtin_arg {A : Type} (a : builtin_arg A) : List ident :=
  match a with
  | BA_loadglobal _chunk id _ofs => id :: []
  | BA_addrglobal id _ofs => id :: []
  | BA_splitlong hi lo => globals_of_builtin_arg hi ++ globals_of_builtin_arg lo
  | BA_addptr a1 a2 => globals_of_builtin_arg a1 ++ globals_of_builtin_arg a2
  | _ => []

def globals_of_builtin_args {A : Type} (al : List (builtin_arg A)) : List ident :=
  List.foldr (fun a l => globals_of_builtin_arg a ++ l) [] al

def params_of_builtin_arg {A : Type} (a : builtin_arg A) : List A :=
  match a with
  | BA x => x :: []
  | BA_splitlong hi lo => params_of_builtin_arg hi ++ params_of_builtin_arg lo
  | BA_addptr a1 a2 => params_of_builtin_arg a1 ++ params_of_builtin_arg a2
  | _ => []

def params_of_builtin_args {A : Type} (al : List (builtin_arg A)) : List A :=
  List.foldr (fun a l => params_of_builtin_arg a ++ l) [] al

def params_of_builtin_res {A : Type} (a : builtin_res A) : List A :=
  match a with
  | BR x => x :: []
  | BR_none => []
  | BR_splitlong hi lo => params_of_builtin_res hi ++ params_of_builtin_res lo

def map_builtin_arg {A B : Type} (f : A → B) (a : builtin_arg A) : builtin_arg B :=
  match a with
  | BA x => BA (f x)
  | BA_int n => BA_int n
  | BA_long n => BA_long n
  | BA_float n => BA_float n
  | BA_single n => BA_single n
  | BA_loadstack chunk ofs => BA_loadstack chunk ofs
  | BA_addrstack ofs => BA_addrstack ofs
  | BA_loadglobal chunk id ofs => BA_loadglobal chunk id ofs
  | BA_addrglobal id ofs => BA_addrglobal id ofs
  | BA_splitlong hi lo =>
      BA_splitlong (map_builtin_arg f hi) (map_builtin_arg f lo)
  | BA_addptr a1 a2 =>
      BA_addptr (map_builtin_arg f a1) (map_builtin_arg f a2)

def map_builtin_res {A B : Type} (f : A → B) (a : builtin_res A) : builtin_res B :=
  match a with
  | BR x => BR (f x)
  | BR_none => BR_none
  | BR_splitlong hi lo =>
      BR_splitlong (map_builtin_res f hi) (map_builtin_res f lo)

/-- Which kinds of builtin arguments are supported by which external function. -/
inductive builtin_arg_constraint : Type where
  | OK_default
  | OK_const
  | OK_addrstack
  | OK_addressing
  | OK_all
  deriving Repr, DecidableEq, Inhabited
export builtin_arg_constraint (OK_default OK_const OK_addrstack OK_addressing OK_all)

end CompCert.AST

/-! Lean: `signature.mk'` (used by the port's executable code) and the kept name aliases for the
dot notation (`AST.typ.Tptr`, `AST.xtype.Xsize_t`, `AST.memory_chunk.Mptr`; ADAPTATIONS.md §2.5).
-/

namespace CompCert.AST.signature
/-- Lean: the former `Signature.mk'`, Rocq's notation `[ x1; ...; xn ---> y ]`
(`mksignature [x1, ..., xn] y cc_default`), used by the port's executable code. -/
@[inline] def mk' (args : List xtype) (res : xtype) : signature := mksignature args res cc_default
end CompCert.AST.signature

namespace CompCert.AST.typ
mirror_alias Tptr => AST.Tptr
end CompCert.AST.typ
namespace CompCert.AST.xtype
mirror_alias Xsize_t => AST.Xsize_t
end CompCert.AST.xtype
namespace CompCert.AST.memory_chunk
mirror_alias Mptr => AST.Mptr
end CompCert.AST.memory_chunk

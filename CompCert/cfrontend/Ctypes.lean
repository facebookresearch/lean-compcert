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
import CompCert.common.Linking
import CompCert.x86_64.Archi
import CompCert.lean.support.MapsPositive

-- Lean port of CompCert 3.17 cfrontend/Ctypes.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Ctypes

/-! Type expressions for the Compcert C and Clight languages -/

-- Rocq: Require Import Axioms Coqlib Maps Errors.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Archi.
-- (Lean: AST is not opened: its constructors `Internal`, `External` clash with Ctypes'.)
open CompCert.Coqlib CompCert.Maps CompCert.Errors CompCert.Linking

-- Rocq: Set Asymmetric Patterns.

-- Rocq: Local Open Scope error_monad_scope.

/-! # Syntax of types -/

/-! Compcert C types are similar to those of C.  They include numeric types,
  pointers, arrays, function types, and composite types (struct and
  union).  Numeric types (integers and floats) fully specify the
  bit size of the type.  An integer type is a pair of a signed/unsigned
  flag and a bit size: 8, 16, or 32 bits, or the special `IBool` size
  standing for the C99 `_Bool` type.  64-bit integers are treated separately. -/

inductive signedness : Type where
  | Signed : signedness
  | Unsigned : signedness
  deriving Repr, DecidableEq, Inhabited

inductive intsize : Type where
  | I8 : intsize
  | I16 : intsize
  | I32 : intsize
  | IBool : intsize
  deriving Repr, DecidableEq, Inhabited

/-- Float types come in two sizes: 32 bits (single precision)
  and 64-bit (double precision). -/
inductive floatsize : Type where
  | F32 : floatsize
  | F64 : floatsize
  deriving Repr, DecidableEq, Inhabited

export signedness (Signed Unsigned)
export intsize (I8 I16 I32 IBool)
export floatsize (F32 F64)

/-- Every type carries a set of attributes.  Currently, only two
  attributes are modeled: `volatile` and `_Alignas(n)` (from ISO C 2011). -/
structure attr : Type where
  mk_attr ::
  attr_volatile : Bool
  attr_alignas : Option Nat         -- log2 of required alignment
  deriving Repr, DecidableEq, Inhabited

export attr (attr_volatile attr_alignas)

def noattr : attr := { attr_volatile := false, attr_alignas := none }

/-- The syntax of type expressions.  Some points to note:
- Array types `Tarray n` carry the size `n` of the array.
  Arrays with unknown sizes are represented by pointer types.
- Function types `Tfunction targs tres` specify the number and types
  of the function arguments (list `targs`), and the type of the
  function result (`tres`).  Variadic functions and old-style unprototyped
  functions are not supported. -/
inductive type : Type where
  | Tvoid : type                                    -- the `void` type
  | Tint (sz : intsize) (sg : signedness) (a : attr) : type    -- integer types
  | Tlong (sg : signedness) (a : attr) : type              -- 64-bit integer types
  | Tfloat (sz : floatsize) (a : attr) : type              -- floating-point types
  | Tpointer (t : type) (a : attr) : type                 -- pointer types (`*ty`)
  | Tarray (t : type) (n : Int) (a : attr) : type              -- array types (`ty[len]`)
  | Tfunction (targs : List type) (tres : type) (cc : AST.calling_convention) : type    -- function types
  | Tstruct (id : AST.ident) (a : attr) : type                 -- struct types
  | Tunion (id : AST.ident) (a : attr) : type                  -- union types
  deriving Repr, Inhabited

export type (Tvoid Tint Tlong Tfloat Tpointer Tarray Tfunction Tstruct Tunion)

abbrev intsize_eq : ∀ (s1 s2 : intsize), Decidable (s1 = s2) := fun s1 s2 => decEq s1 s2

abbrev signedness_eq : ∀ (s1 s2 : signedness), Decidable (s1 = s2) := fun s1 s2 => decEq s1 s2

abbrev floatsize_eq : ∀ (s1 s2 : floatsize), Decidable (s1 = s2) := fun s1 s2 => decEq s1 s2

abbrev attr_eq : ∀ (a1 a2 : attr), Decidable (a1 = a2) := fun a1 a2 => decEq a1 a2

namespace type

/- Lean: Rocq proves `type_eq` by `decide equality`.  `deriving DecidableEq` cannot handle the
nested `List type` of `Tfunction`, so the boolean equality `beq` is written out, mutually with the
list case, and proved lawful; `type_eq` is decided by it.  The `BEq` instance (`==`) is `beq`. -/
mutual

/-- Lean: the boolean equality on types (see above). -/
private def beq : type → type → Bool
  | Tvoid, Tvoid => true
  | Tint s1 g1 a1, Tint s2 g2 a2 => s1 == s2 && g1 == g2 && a1 == a2
  | Tlong g1 a1, Tlong g2 a2 => g1 == g2 && a1 == a2
  | Tfloat s1 a1, Tfloat s2 a2 => s1 == s2 && a1 == a2
  | Tpointer t1 a1, Tpointer t2 a2 => beq t1 t2 && a1 == a2
  | Tarray t1 n1 a1, Tarray t2 n2 a2 => beq t1 t2 && n1 == n2 && a1 == a2
  | Tfunction ar1 r1 c1, Tfunction ar2 r2 c2 => beqList ar1 ar2 && beq r1 r2 && c1 == c2
  | Tstruct i1 a1, Tstruct i2 a2 => i1 == i2 && a1 == a2
  | Tunion i1 a1, Tunion i2 a2 => i1 == i2 && a1 == a2
  | _, _ => false

/-- Lean: the boolean equality on type lists (see above). -/
def beqList : List type → List type → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqList xs ys
  | _, _ => false

end

mutual

/-- Lean: `beq` is reflexive. -/
private theorem beq_refl : ∀ (t : type), beq t t = true
  | .Tvoid => rfl
  | .Tint s g a => by simp [beq]
  | .Tlong g a => by simp [beq]
  | .Tfloat s a => by simp [beq]
  | .Tpointer u a => by simp [beq, beq_refl u]
  | .Tarray u n a => by simp [beq, beq_refl u]
  | .Tfunction ar r c => by simp [beq, beqList_refl ar, beq_refl r]
  | .Tstruct i a => by simp [beq]
  | .Tunion i a => by simp [beq]

/-- Lean: `beqList` is reflexive. -/
private theorem beqList_refl : ∀ (l : List type), beqList l l = true
  | [] => rfl
  | x :: xs => by simp [beqList, beq_refl x, beqList_refl xs]

end

mutual

/-- Lean: `beq` decides equality. -/
private theorem eq_of_beq : ∀ (t1 t2 : type), beq t1 t2 = true → t1 = t2
  | .Tvoid, t2, h => by cases t2 <;> simp_all [beq]
  | .Tint s1 g1 a1, t2, h => by cases t2 <;> simp_all [beq]
  | .Tlong g1 a1, t2, h => by cases t2 <;> simp_all [beq]
  | .Tfloat s1 a1, t2, h => by cases t2 <;> simp_all [beq]
  | .Tstruct i1 a1, t2, h => by cases t2 <;> simp_all [beq]
  | .Tunion i1 a1, t2, h => by cases t2 <;> simp_all [beq]
  | .Tpointer u1 a1, t2, h => by
      cases t2 <;> simp only [beq, Bool.and_eq_true, beq_iff_eq,
        Bool.false_eq_true] at h
      rename_i u2 a2
      obtain ⟨e1, e2⟩ := h
      have hu := eq_of_beq u1 u2 e1
      subst hu; subst e2; rfl
  | .Tarray u1 n1 a1, t2, h => by
      cases t2 <;> simp only [beq, Bool.and_eq_true, beq_iff_eq,
        Bool.false_eq_true] at h
      rename_i u2 n2 a2
      obtain ⟨⟨e1, e2⟩, e3⟩ := h
      have hu := eq_of_beq u1 u2 e1
      subst hu; subst e2; subst e3; rfl
  | .Tfunction ar1 r1 c1, t2, h => by
      cases t2 <;> simp only [beq, Bool.and_eq_true, beq_iff_eq,
        Bool.false_eq_true] at h
      rename_i ar2 r2 c2
      obtain ⟨⟨e1, e2⟩, e3⟩ := h
      have ha := eqList_of_beq ar1 ar2 e1
      have hr := eq_of_beq r1 r2 e2
      subst ha; subst hr; subst e3; rfl

/-- Lean: `beqList` decides equality. -/
private theorem eqList_of_beq : ∀ (l1 l2 : List type), beqList l1 l2 = true → l1 = l2
  | [], l2, h => by cases l2 <;> simp_all [beqList]
  | x :: xs, l2, h => by
      cases l2 <;> simp only [beqList, Bool.and_eq_true, Bool.false_eq_true] at h
      rename_i y ys
      obtain ⟨e1, e2⟩ := h
      have hx := eq_of_beq x y e1
      have hxs := eqList_of_beq xs ys e2
      subst hx; subst hxs; rfl

end

end type

/-- Lean: the decision procedure of `type_eq`, as an instance. -/
instance instDecidableEqType : DecidableEq type := fun a b =>
  if h : type.beq a b = true then isTrue (type.eq_of_beq a b h)
  else isFalse (fun e => h (e ▸ type.beq_refl a))

abbrev type_eq : ∀ (ty1 ty2 : type), Decidable (ty1 = ty2) := instDecidableEqType

abbrev typelist_eq : ∀ (tyl1 tyl2 : List type), Decidable (tyl1 = tyl2) :=
  fun tyl1 tyl2 => decEq tyl1 tyl2

/-- Lean: `==` on types is the boolean equality `type.beq` (declared after the `DecidableEq`
instance, so that it is the instance `==` uses). -/
instance instBEqType : BEq type := ⟨type.beq⟩

instance : ReflBEq type where
  rfl := type.beq_refl _

instance : LawfulBEq type where
  eq_of_beq h := type.eq_of_beq _ _ h

-- Rocq: Global Opaque intsize_eq signedness_eq floatsize_eq attr_eq type_eq typelist_eq.

/-- Extract the attributes of a type. -/
def attr_of_type (ty : type) :=
  match ty with
  | Tvoid => noattr
  | Tint _sz _si a => a
  | Tlong _si a => a
  | Tfloat _sz a => a
  | Tpointer _elt a => a
  | Tarray _elt _sz a => a
  | Tfunction _args _res _cc => noattr
  | Tstruct _id a => a
  | Tunion _id a => a

/-- Change the top-level attributes of a type -/
def change_attributes (f : attr → attr) (ty : type) : type :=
  match ty with
  | Tvoid => ty
  | Tint sz si a => Tint sz si (f a)
  | Tlong si a => Tlong si (f a)
  | Tfloat sz a => Tfloat sz (f a)
  | Tpointer elt a => Tpointer elt (f a)
  | Tarray elt sz a => Tarray elt sz (f a)
  | Tfunction _args _res _cc => ty
  | Tstruct id a => Tstruct id (f a)
  | Tunion id a => Tunion id (f a)

/-- Erase the top-level attributes of a type -/
def remove_attributes (ty : type) : type :=
  change_attributes (fun _ => noattr) ty

/-- Add extra attributes to the top-level attributes of a type -/
def attr_union (a1 a2 : attr) : attr :=
  { attr_volatile := a1.attr_volatile || a2.attr_volatile
    attr_alignas :=
      match a1.attr_alignas, a2.attr_alignas with
      | none, al => al
      | al, none => al
      | some n1, some n2 => some (max n1 n2) }

def merge_attributes (ty : type) (a : attr) : type :=
  change_attributes (attr_union a) ty

/-- Maximal size in bits of a bitfield of type `sz`. -/
def bitsize_intsize (sz : intsize) : Int :=
  match sz with
  | I8 => 8
  | I16 => 16
  | I32 => 32
  | IBool => 1

/-- Syntax for `struct` and `union` definitions.  `struct` and `union`
  are collectively called "composites".  Each compilation unit
  comes with a list of top-level definitions of composites. -/
inductive struct_or_union : Type where
  | Struct
  | Union
  deriving Repr, DecidableEq, Inhabited

export struct_or_union (Struct Union)

inductive member : Type where
  | Member_plain (id : AST.ident) (t : type)
  | Member_bitfield (id : AST.ident) (sz : intsize) (sg : signedness) (a : attr)
                    (width : Int) (padding : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

export member (Member_plain Member_bitfield)

abbrev members : Type := List member

inductive composite_definition : Type where
  | Composite (id : AST.ident) (su : struct_or_union) (m : members) (a : attr)
  deriving Repr, BEq, DecidableEq, Inhabited

export composite_definition (Composite)

def name_member (m : member) : AST.ident :=
  match m with
  | Member_plain id _ => id
  | Member_bitfield id _ _ _ _ _ => id

def type_member (m : member) : type :=
  match m with
  | Member_plain _ t => t
  | Member_bitfield _ sz sg a w _ =>
      /- An unsigned bitfield of width < size of type reads with a signed type -/
      let sg' := if w < bitsize_intsize sz then Signed else sg
      Tint sz sg' a

def member_is_padding (m : member) : Bool :=
  match m with
  | Member_plain _ _ => false
  | Member_bitfield _ _ _ _ _ p => p

def name_composite_def (c : composite_definition) : AST.ident :=
  match c with | Composite id _su _m _a => id

abbrev composite_def_eq : ∀ (x y : composite_definition), Decidable (x = y) :=
  fun x y => decEq x y

-- Rocq: Global Opaque composite_def_eq.

/-- For type-checking, compilation and semantics purposes, the composite
  definitions are collected in the following `composite_env` environment.
  The `composite` record contains additional information compared with
  the `composite_definition`, such as size and alignment information. -/
structure composite : Type where
  co_su : struct_or_union
  co_members : members
  co_attr : attr
  co_sizeof : Int
  co_alignof : Int
  co_rank : Nat
  co_sizeof_pos : co_sizeof ≥ 0
  co_alignof_two_p : ∃ n, co_alignof = two_power_nat n
  co_sizeof_alignof : (co_alignof ∣ co_sizeof)

export composite (co_su co_members co_attr co_sizeof co_alignof co_rank co_sizeof_pos
  co_alignof_two_p co_sizeof_alignof)

/-- Lean: `Repr` of the data fields (the proof fields are erased). -/
instance : Repr composite where
  reprPrec co _ :=
    "{ co_su := " ++ repr co.co_su ++ ", co_members := " ++ repr co.co_members ++
    ", co_attr := " ++ repr co.co_attr ++ ", co_sizeof := " ++ repr co.co_sizeof ++
    ", co_alignof := " ++ repr co.co_alignof ++ ", co_rank := " ++ repr co.co_rank ++ " }"

/-- Lean: an inhabitant (empty struct, size 0, alignment 1). -/
instance : Inhabited composite :=
  ⟨{ co_su := Struct, co_members := [], co_attr := noattr, co_sizeof := 0, co_alignof := 1,
     co_rank := 0, co_sizeof_pos := by decide, co_alignof_two_p := ⟨0, rfl⟩,
     co_sizeof_alignof := Int.dvd_zero 1 }⟩

abbrev composite_env : Type := PTree composite

/-- Access modes for members of structs or unions: either a plain field
    or a bitfield -/
inductive bitfield : Type where
  | Full
  | Bits (sz : intsize) (sg : signedness) (pos : Int) (width : Int)
  deriving Repr, DecidableEq, Inhabited

export bitfield (Full Bits)

/-! # Operations over types -/

/-! ## Conversions -/

def type_int32s := Tint I32 Signed noattr

def type_bool := Tint IBool Signed noattr

/-- The usual unary conversion.  Promotes small integer types to `signed int32`
  and degrades array types and function types to pointer types.
  Attributes are erased. -/
def typeconv (ty : type) : type :=
  match ty with
  | Tint I8 _ _ | Tint I16 _ _ | Tint IBool _ _ => Tint I32 Signed noattr
  | Tarray t _sz _a       => Tpointer t noattr
  | Tfunction _ _ _     => Tpointer ty noattr
  | _                   => remove_attributes ty

/-- Default conversion for arguments to an unprototyped or variadic function.
  Like `typeconv` but also converts single floats to double floats. -/
def default_argument_conversion (ty : type) : type :=
  match ty with
  | Tint I8 _ _ | Tint I16 _ _ | Tint IBool _ _ => Tint I32 Signed noattr
  | Tfloat _ _          => Tfloat F64 noattr
  | Tarray t _sz _a       => Tpointer t noattr
  | Tfunction _ _ _     => Tpointer ty noattr
  | _                   => remove_attributes ty

/-! ## Complete types -/

/-- A type is complete if it fully describes an object.
  All struct and union names appearing in the type must be defined,
  unless they occur under a pointer or function type.  `void` and
  function types are incomplete types. -/
def complete_type (env : composite_env) (t : type) : Bool :=
  match t with
  | Tvoid => false
  | Tint _ _ _ => true
  | Tlong _ _ => true
  | Tfloat _ _ => true
  | Tpointer _ _ => true
  | Tarray t' _ _ => complete_type env t'
  | Tfunction _ _ _ => false
  | Tstruct id _ | Tunion id _ =>
      match env ! id with | some _co => true | none => false

def complete_or_function_type (env : composite_env) (t : type) : Bool :=
  match t with
  | Tfunction _ _ _ => true
  | _ => complete_type env t

/-! ## Alignment of a type -/

/-- Adjust the natural alignment `al` based on the attributes `a` attached
  to the type.  If an "alignas" attribute is given, use it as alignment
  in preference to `al`. -/
def align_attr (a : attr) (al : Int) : Int :=
  match attr_alignas a with
  | some l => two_p (l : Int)
  | none => al

/-- In the ISO C standard, alignment is defined only for complete
  types.  However, it is convenient that `alignof` is a total
  function.  For incomplete types, it returns 1. -/
def alignof (env : composite_env) (t : type) : Int :=
  align_attr (attr_of_type t)
   (match t with
      | Tvoid => 1
      | Tint I8 _ _ => 1
      | Tint I16 _ _ => 2
      | Tint I32 _ _ => 4
      | Tint IBool _ _ => 1
      | Tlong _ _ => Archi.align_int64
      | Tfloat F32 _ => 4
      | Tfloat F64 _ => Archi.align_float64
      | Tpointer _ _ => if Archi.ptr64 then 8 else 4
      | Tarray t' _ _ => alignof env t'
      | Tfunction _ _ _ => 1
      | Tstruct id _ | Tunion id _ =>
          match env ! id with | some co => co_alignof co | none => 1)

/-- Lean: `two_p` of a natural number is `two_power_nat` (used to unfold `align_attr`). -/
theorem two_p_ofNat (l : Nat) : two_p (l : Int) = two_power_nat l := by
  simp only [two_p, two_power_nat]
  rw [if_neg (_root_.Int.not_lt.2 (Int.natCast_nonneg l))]; rfl

theorem align_attr_two_p :
  ∀ al a,
  (∃ n, al = two_power_nat n) →
  (∃ n, align_attr a al = two_power_nat n) := by
  intro al a h
  unfold align_attr
  cases attr_alignas a with
  | some l => exact ⟨l, two_p_ofNat l⟩
  | none => exact h

theorem alignof_two_p :
  ∀ env t, ∃ n, alignof env t = two_power_nat n := by
  intro env t
  cases t with
  | Tarray t' n a =>
      unfold alignof
      exact align_attr_two_p _ _ (alignof_two_p env t')
  | Tstruct id a | Tunion id a =>
      unfold alignof
      apply align_attr_two_p
      dsimp only
      cases env ! id with
      | none => exact ⟨0, rfl⟩
      | some co => exact co.co_alignof_two_p
  | Tvoid => exact align_attr_two_p _ _ ⟨0, rfl⟩
  | Tint sz sg a =>
      unfold alignof; apply align_attr_two_p
      cases sz
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
  | Tlong sg a => unfold alignof; exact align_attr_two_p _ _ ⟨3, rfl⟩
  | Tfloat sz a =>
      unfold alignof; apply align_attr_two_p
      cases sz
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  | Tpointer t' a =>
      unfold alignof; apply align_attr_two_p
      exact ⟨3, rfl⟩
  | Tfunction args res cc => exact align_attr_two_p _ _ ⟨0, rfl⟩
termination_by _ t => t

theorem alignof_pos :
  ∀ env t, alignof env t > 0 := by
  intro env t
  obtain ⟨n, h⟩ := alignof_two_p env t
  rw [h]; exact two_power_nat_pos n

/-! ## Size of a type -/

/-- In the ISO C standard, size is defined only for complete
  types.  However, it is convenient that `sizeof` is a total
  function.  For `void` and function types, we follow GCC and define
  their size to be 1.  For undefined structures and unions, the size is
  arbitrarily taken to be 0. -/
def sizeof (env : composite_env) (t : type) : Int :=
  match t with
  | Tvoid => 1
  | Tint I8 _ _ => 1
  | Tint I16 _ _ => 2
  | Tint I32 _ _ => 4
  | Tint IBool _ _ => 1
  | Tlong _ _ => 8
  | Tfloat F32 _ => 4
  | Tfloat F64 _ => 8
  | Tpointer _ _ => if Archi.ptr64 then 8 else 4
  | Tarray t' n _ => sizeof env t' * max 0 n
  | Tfunction _ _ _ => 1
  | Tstruct id _ | Tunion id _ =>
      match env ! id with | some co => co_sizeof co | none => 0

theorem sizeof_pos :
  ∀ env t, sizeof env t ≥ 0 := by
  intro env t
  cases t with
  | Tarray t' n a =>
      simp only [sizeof]
      exact Int.mul_nonneg (sizeof_pos env t') (Int.le_max_left 0 n)
  | Tstruct id a | Tunion id a =>
      simp only [sizeof]
      cases env ! id with
      | none => decide
      | some co => exact co.co_sizeof_pos
  | Tpointer _ _ => simp only [sizeof, Archi.ptr64]; decide
  | Tint sz sg a => cases sz <;> simp only [sizeof] <;> decide
  | Tfloat sz a => cases sz <;> simp only [sizeof] <;> decide
  | Tvoid | Tlong | Tfunction => simp only [sizeof] <;> decide
termination_by _ t => t

/-- The size of a type is an integral multiple of its alignment,
  unless the alignment was artificially increased with the `__Alignas`
  attribute. -/
def naturally_aligned (t : type) : Prop :=
  attr_alignas (attr_of_type t) = none ∧
  match t with
  | Tarray t' _ _ => naturally_aligned t'
  | _ => True

theorem sizeof_alignof_compat :
  ∀ env t, naturally_aligned t → (alignof env t ∣ sizeof env t) := by
  intro env t
  cases t with
  | Tarray t' n a =>
      intro ⟨h1, h2⟩
      simp only [attr_of_type] at h1
      simp only [alignof, sizeof, attr_of_type, align_attr, h1]
      exact Int.dvd_trans (sizeof_alignof_compat env t' h2) (Int.dvd_mul_right _ _)
  | Tstruct id a | Tunion id a =>
      intro ⟨h1, _⟩
      simp only [attr_of_type] at h1
      simp only [alignof, sizeof, attr_of_type, align_attr, h1]
      cases env ! id with
      | none => exact Int.dvd_zero 1
      | some co => exact co.co_sizeof_alignof
  | Tvoid => intro _; simp [alignof, sizeof, attr_of_type, align_attr, noattr]
  | Tint sz sg a =>
      intro ⟨h1, _⟩
      simp only [attr_of_type] at h1
      cases sz <;> simp [alignof, sizeof, attr_of_type, align_attr, h1]
  | Tlong sg a =>
      intro ⟨h1, _⟩
      simp only [attr_of_type] at h1
      simp [alignof, sizeof, attr_of_type, align_attr, h1, Archi.align_int64]
  | Tfloat sz a =>
      intro ⟨h1, _⟩
      simp only [attr_of_type] at h1
      cases sz <;> simp [alignof, sizeof, attr_of_type, align_attr, h1, Archi.align_float64]
  | Tpointer t' a =>
      intro ⟨h1, _⟩
      simp only [attr_of_type] at h1
      simp [alignof, sizeof, attr_of_type, align_attr, h1, Archi.ptr64]
  | Tfunction args res cc =>
      intro _; simp [alignof, sizeof, attr_of_type, align_attr, noattr]
termination_by _ t => t

/-! ## Layout of struct fields -/

section LAYOUT

variable (env : composite_env)

def bitalignof (t : type) := alignof env t * 8

def bitsizeof  (t : type) := sizeof env t * 8

def bitalignof_intsize (sz : intsize) : Int :=
  match sz with
  | I8 | IBool => 8
  | I16 => 16
  | I32 => 32

def next_field (pos : Int) (m : member) : Int :=
  match m with
  | Member_plain _ t =>
      align pos (bitalignof env t) + bitsizeof env t
  | Member_bitfield _ sz _ _ w _ =>
      let s := bitalignof_intsize sz
      if w ≤ 0 then
        align pos s
      else
        let curr := floor pos s
        let next := curr + s
        if pos + w ≤ next then pos + w else next + w

def layout_field (pos : Int) (m : member) : Errors.res (Int × bitfield) :=
  match m with
  | Member_plain _ t =>
      .OK (zdiv (align pos (bitalignof env t)) 8, Full)
  | Member_bitfield _ sz sg _ w _ =>
      if w ≤ 0 then .Error [.MSG "accessing zero-width bitfield"]
      else if bitsize_intsize sz < w then .Error [.MSG "bitfield too wide"]
      else
        let s := bitalignof_intsize sz
        let start := floor pos s
        let next := start + s
        if pos + w ≤ next then
          .OK (zdiv start 8, Bits sz sg (pos - start) w)
        else
          .OK (zdiv next 8, Bits sz sg 0 w)

/-! Some properties -/

theorem bitalignof_intsize_pos :
  ∀ sz, bitalignof_intsize sz > 0 := by
  intro sz; cases sz <;> decide

theorem next_field_incr :
  ∀ pos m, pos ≤ next_field env pos m := by
  intro pos m
  unfold next_field
  cases m with
  | Member_plain id t =>
      have A : bitalignof env t > 0 := by
        unfold bitalignof; have := alignof_pos env t; omega
      have := align_le pos _ A
      have : bitsizeof env t ≥ 0 := by
        unfold bitsizeof; have := sizeof_pos env t; omega
      dsimp only; omega
  | Member_bitfield id sz sg a width p =>
      have A := bitalignof_intsize_pos sz
      dsimp only
      split
      · exact align_le _ _ A
      · have B := floor_interval pos _ A
        split <;> omega

def layout_start (p : Int) (bf : bitfield) :=
  p * 8 + match bf with | Full => 0 | Bits _sz _sg pos _w => pos

def layout_width (t : type) (bf : bitfield) :=
  match bf with | Full => bitsizeof env t | Bits _sz _sg _pos w => w

/-- Lean: `zdiv (8 * k) 8 = k`. -/
private theorem zdiv_8_mul (k : Int) : zdiv (8 * k) 8 = k := by
  simp only [zdiv]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]

/-- Lean: byte offsets of bit positions that are multiples of 8. -/
private theorem zdiv8_mul8 {q : Int} (h : (8 : Int) ∣ q) : zdiv q 8 * 8 = q := by
  obtain ⟨k, rfl⟩ := h
  rw [zdiv_8_mul]; exact Int.mul_comm _ _

private theorem dvd8_bitalignof_intsize (sz : intsize) : (8 : Int) ∣ bitalignof_intsize sz := by
  cases sz
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨1, rfl⟩

theorem layout_field_range : ∀ pos m ofs bf,
  layout_field env pos m = .OK (ofs, bf) →
  pos ≤ layout_start ofs bf
  ∧ layout_start ofs bf + layout_width env (type_member m) bf ≤ next_field env pos m := by
  intro pos m ofs bf L
  unfold layout_start layout_width
  cases m with
  | Member_plain id t =>
      simp only [layout_field, Errors.res.OK.injEq, Prod.mk.injEq] at L
      obtain ⟨rfl, rfl⟩ := L
      simp only [next_field, type_member]
      have A : bitalignof env t > 0 := by
        unfold bitalignof; have := alignof_pos env t; omega
      have B := align_le pos _ A
      have C := align_divides pos _ A
      have D : (8 : Int) ∣ align pos (bitalignof env t) :=
        Int.dvd_trans ⟨alignof env t, by unfold bitalignof; exact Int.mul_comm _ _⟩ C
      rw [zdiv8_mul8 D]
      omega
  | Member_bitfield id sz sg a width p =>
      simp only [layout_field] at L
      have A := bitalignof_intsize_pos sz
      have B := floor_interval pos _ A
      have C := floor_divides pos _ A
      have E : (8 : Int) ∣ floor pos (bitalignof_intsize sz) :=
        Int.dvd_trans (dvd8_bitalignof_intsize sz) C
      have F : (8 : Int) ∣ floor pos (bitalignof_intsize sz) + bitalignof_intsize sz :=
        Int.dvd_add E (dvd8_bitalignof_intsize sz)
      split at L
      · cases L
      · split at L
        · cases L
        · rename_i hw _
          simp only [next_field, hw, if_false]
          split at L
          · rename_i h3
            simp only [Errors.res.OK.injEq, Prod.mk.injEq] at L
            obtain ⟨rfl, rfl⟩ := L
            simp only [h3, if_true]
            rw [zdiv8_mul8 E]
            omega
          · rename_i h3
            simp only [Errors.res.OK.injEq, Prod.mk.injEq] at L
            obtain ⟨rfl, rfl⟩ := L
            simp only [h3, if_false]
            rw [zdiv8_mul8 F]
            omega

def layout_alignment (t : type) (bf : bitfield) :=
  match bf with
  | Full => alignof env t
  | Bits sz _ _ _ => zdiv (bitalignof_intsize sz) 8

theorem layout_field_alignment : ∀ pos m ofs bf,
  layout_field env pos m = .OK (ofs, bf) →
  (layout_alignment env (type_member m) bf ∣ ofs) := by
  intro pos m ofs bf L
  cases m with
  | Member_plain id t =>
      simp only [layout_field, Errors.res.OK.injEq, Prod.mk.injEq] at L
      obtain ⟨rfl, rfl⟩ := L
      simp only [layout_alignment, type_member]
      have A : bitalignof env t > 0 := by
        unfold bitalignof; have := alignof_pos env t; omega
      obtain ⟨k, hk⟩ := align_divides pos _ A
      rw [hk]
      unfold bitalignof
      refine ⟨k, ?_⟩
      rw [show alignof env t * 8 * k = 8 * (alignof env t * k) by
            rw [Int.mul_comm (alignof env t) 8, _root_.Int.mul_assoc], zdiv_8_mul]
  | Member_bitfield id sz sg a width p =>
      simp only [layout_field] at L
      have A := bitalignof_intsize_pos sz
      have C := floor_divides pos _ A
      split at L
      · cases L
      · split at L
        · cases L
        · simp only [type_member, layout_alignment]
          have key : ∀ q, (bitalignof_intsize sz ∣ q) → (zdiv (bitalignof_intsize sz) 8 ∣ zdiv q 8) := by
            intro q ⟨k, hk⟩
            subst hk
            obtain ⟨j, hj⟩ := dvd8_bitalignof_intsize sz
            rw [hj]
            refine ⟨k, ?_⟩
            rw [_root_.Int.mul_assoc, zdiv_8_mul, zdiv_8_mul]
          split at L
          · simp only [Errors.res.OK.injEq, Prod.mk.injEq] at L
            obtain ⟨rfl, rfl⟩ := L
            exact key _ C
          · simp only [Errors.res.OK.injEq, Prod.mk.injEq] at L
            obtain ⟨rfl, rfl⟩ := L
            exact key _ (Int.dvd_add C (Int.dvd_refl _))

end LAYOUT

/-! ## Size and alignment for composite definitions -/

/-- The alignment for a structure or union is the max of the alignment
  of its members.  Padding bitfields are ignored. -/
def alignof_composite (env : composite_env) (ms : members) : Int :=
  match ms with
  | [] => 1
  | m :: ms =>
     if member_is_padding m
     then alignof_composite env ms
     else max (alignof env (type_member m)) (alignof_composite env ms)

/-- The size of a structure corresponds to its layout: fields are
  laid out consecutively, and padding is inserted to align
  each field to the alignment for its type.  Bitfields are packed
  as described above. -/
def bitsizeof_struct (env : composite_env) (cur : Int) (ms : members) : Int :=
  match ms with
  | [] => cur
  | m :: ms => bitsizeof_struct env (next_field env cur m) ms

def bytes_of_bits (n : Int) := zdiv (n + 7) 8

def sizeof_struct (env : composite_env) (m : members) : Int :=
  bytes_of_bits (bitsizeof_struct env 0 m)

/-- The size of an union is the max of the sizes of its members. -/
def sizeof_union (env : composite_env) (ms : members) : Int :=
  match ms with
  | [] => 0
  | m :: ms => max (sizeof env (type_member m)) (sizeof_union env ms)

/-! Some properties -/

theorem alignof_composite_two_p :
  ∀ env m, ∃ n, alignof_composite env m = two_power_nat n := by
  intro env m
  induction m with
  | nil => exact ⟨0, rfl⟩
  | cons a m ih =>
      unfold alignof_composite
      split
      · exact ih
      · rcases Int.le_total (alignof env (type_member a)) (alignof_composite env m) with h | h
        · rw [Int.max_eq_right h]; exact ih
        · rw [Int.max_eq_left h]; exact alignof_two_p env _

theorem alignof_composite_pos :
  ∀ env m a, align_attr a (alignof_composite env m) > 0 := by
  intro env m a
  obtain ⟨n, EQ⟩ := align_attr_two_p _ a (alignof_composite_two_p env m)
  rw [EQ]; exact two_power_nat_pos n

theorem bitsizeof_struct_incr :
  ∀ env m cur, cur ≤ bitsizeof_struct env cur m := by
  intro env m
  induction m with
  | nil => intro cur; exact Int.le_refl cur
  | cons a m ih =>
      intro cur
      exact Int.le_trans (next_field_incr env cur a) (ih _)

theorem sizeof_union_pos :
  ∀ env m, 0 ≤ sizeof_union env m := by
  intro env m
  induction m with
  | nil => exact Int.le_refl 0
  | cons a m ih => simp only [sizeof_union]; omega

/-! ## Byte offset and bitfield designator for a field of a structure -/

def field_type (id : AST.ident) (ms : members) : Errors.res type :=
  match ms with
  | [] => .Error [.MSG "Unknown field ", .CTX id]
  | m :: ms => if id = name_member m then .OK (type_member m) else field_type id ms

/-- `field_offset env id fld` returns the byte offset for field `id`
  in a structure whose members are `fld`.  It also returns a
  bitfield designator, giving the location of the bits to access
  within the storage unit for the bitfield. -/
def field_offset_rec (env : composite_env) (id : AST.ident) (ms : members) (pos : Int) :
    Errors.res (Int × bitfield) :=
  match ms with
  | [] => .Error [.MSG "Unknown field ", .CTX id]
  | m :: ms =>
      if id = name_member m
      then layout_field env pos m
      else field_offset_rec env id ms (next_field env pos m)

def field_offset (env : composite_env) (id : AST.ident) (ms : members) : Errors.res (Int × bitfield) :=
  field_offset_rec env id ms 0

/- `field_zero_or_padding m` returns true if the field is a zero length bitfield
   or does not have a name -/
def field_zero_or_padding (m : member) : Bool :=
  match m with
  | Member_plain _ _ => false
  | Member_bitfield _ _ _ _ w p => (decide (w ≤ 0)) || p

/-- `layout_struct env ms accu pos` computes the layout of all fields of a struct that
    are not unnamed or zero width bitfield members -/
def layout_struct_rec (env : composite_env) (ms : members)
                           (accu : List (AST.ident × Int × bitfield)) (pos : Int) :
    Errors.res (List (AST.ident × Int × bitfield)) :=
  match ms with
  | [] => .OK accu
  | m :: ms =>
      if field_zero_or_padding m then
        layout_struct_rec env ms accu (next_field env pos m)
      else
        match layout_field env pos m with
        | .Error e => .Error e
        | .OK (p, b) =>
          layout_struct_rec env ms ((name_member m, p, b) :: accu) (next_field env pos m)

def layout_struct (env : composite_env) (ms : members) : Errors.res (List (AST.ident × Int × bitfield)) :=
  layout_struct_rec env ms [] 0

/-- Some sanity checks about field offsets.  First, field offsets are
  within the range of acceptable offsets. -/
theorem field_offset_rec_in_range :
  ∀ env id ofs bf ty ms pos,
  field_offset_rec env id ms pos = .OK (ofs, bf) → field_type id ms = .OK ty →
  pos ≤ layout_start ofs bf
  ∧ layout_start ofs bf + layout_width env ty bf ≤ bitsizeof_struct env pos ms := by
  intro env id ofs bf ty ms
  induction ms with
  | nil => intro pos H; simp [field_offset_rec] at H
  | cons m ms IHms =>
      intro pos H H0
      simp only [field_offset_rec, field_type] at H H0
      split at H
      · rename_i e
        simp only [e, if_true, Errors.res.OK.injEq] at H0
        subst H0
        have := layout_field_range env pos m ofs bf H
        have := bitsizeof_struct_incr env ms (next_field env pos m)
        simp only [bitsizeof_struct]
        omega
      · rename_i e
        simp only [e, if_false] at H0
        have := IHms _ H H0
        have := next_field_incr env pos m
        simp only [bitsizeof_struct]
        omega

theorem field_offset_in_range_gen :
  ∀ env ms id ofs bf ty,
  field_offset env id ms = .OK (ofs, bf) → field_type id ms = .OK ty →
  0 ≤ layout_start ofs bf
  ∧ layout_start ofs bf + layout_width env ty bf ≤ bitsizeof_struct env 0 ms := by
  intro env ms id ofs bf ty H H0
  exact field_offset_rec_in_range env id ofs bf ty ms 0 H H0

theorem field_offset_in_range :
  ∀ env ms id ofs ty,
  field_offset env id ms = .OK (ofs, Full) → field_type id ms = .OK ty →
  0 ≤ ofs ∧ ofs + sizeof env ty ≤ sizeof_struct env ms := by
  intro env ms id ofs ty H H0
  have ⟨A, B⟩ := field_offset_in_range_gen env ms id ofs Full ty H H0
  simp only [layout_start, layout_width, bitsizeof] at A B
  have C : ∀ x y, x * 8 ≤ y → x ≤ bytes_of_bits y := by
    intro x y h
    simp only [bytes_of_bits, zdiv]
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    omega
  exact ⟨by omega, C _ _ (by omega)⟩

/-- Second, two distinct fields do not overlap -/
theorem field_offset_no_overlap :
  ∀ env id1 ofs1 bf1 ty1 id2 ofs2 bf2 ty2 fld,
  field_offset env id1 fld = .OK (ofs1, bf1) → field_type id1 fld = .OK ty1 →
  field_offset env id2 fld = .OK (ofs2, bf2) → field_type id2 fld = .OK ty2 →
  id1 ≠ id2 →
  layout_start ofs1 bf1 + layout_width env ty1 bf1 ≤ layout_start ofs2 bf2
  ∨ layout_start ofs2 bf2 + layout_width env ty2 bf2 ≤ layout_start ofs1 bf1 := by
  intro env id1 ofs1 bf1 ty1 id2 ofs2 bf2 ty2 fld
  unfold field_offset
  generalize (0 : Int) = pos
  induction fld generalizing pos with
  | nil => intro H; simp [field_offset_rec] at H
  | cons m fld IHfld =>
      intro H H0 H1 H2 H3
      simp only [field_offset_rec, field_type] at H H0 H1 H2
      by_cases e1 : id1 = name_member m <;> by_cases e2 : id2 = name_member m
      · exact absurd (e1.trans e2.symm) H3
      · simp only [e1, e2, if_true, if_false, Errors.res.OK.injEq] at H H0 H1 H2
        subst H0
        have := field_offset_rec_in_range env id2 ofs2 bf2 ty2 fld _ H1 H2
        have := layout_field_range env pos m ofs1 bf1 H
        omega
      · simp only [e1, e2, if_true, if_false, Errors.res.OK.injEq] at H H0 H1 H2
        subst H2
        have := field_offset_rec_in_range env id1 ofs1 bf1 ty1 fld _ H H0
        have := layout_field_range env pos m ofs2 bf2 H1
        omega
      · simp only [e1, e2, if_false] at H H0 H1 H2
        exact IHfld _ H H0 H1 H2 H3

/-- Third, if a struct is a prefix of another, the offsets of common fields
    are the same. -/
theorem field_offset_prefix :
  ∀ env id ofs bf fld2 fld1,
  field_offset env id fld1 = .OK (ofs, bf) →
  field_offset env id (fld1 ++ fld2) = .OK (ofs, bf) := by
  intro env id ofs bf fld2 fld1
  unfold field_offset
  generalize (0 : Int) = pos
  induction fld1 generalizing pos with
  | nil => intro H; simp [field_offset_rec] at H
  | cons m fld1 IH =>
      intro H
      simp only [List.cons_append, field_offset_rec] at H ⊢
      split
      · rename_i e; simpa only [e, if_true] using H
      · rename_i e; simp only [e, if_false] at H; exact IH _ H

/-- Fourth, the position of each field respects its alignment. -/
theorem field_offset_aligned_gen :
  ∀ env id fld ofs bf ty,
  field_offset env id fld = .OK (ofs, bf) → field_type id fld = .OK ty →
  (layout_alignment env ty bf ∣ ofs) := by
  intro env id fld ofs bf ty
  unfold field_offset
  generalize (0 : Int) = pos
  induction fld generalizing pos with
  | nil => intro H; simp [field_offset_rec] at H
  | cons m fld IH =>
      intro H H0
      simp only [field_offset_rec, field_type] at H H0
      split at H
      · rename_i e
        simp only [e, if_true, Errors.res.OK.injEq] at H0
        subst H0
        exact layout_field_alignment env pos m ofs bf H
      · rename_i e
        simp only [e, if_false] at H0
        exact IH _ H H0

theorem field_offset_aligned :
  ∀ env id fld ofs ty,
  field_offset env id fld = .OK (ofs, Full) → field_type id fld = .OK ty →
  (alignof env ty ∣ ofs) := by
  intro env id fld ofs ty H H0
  exact field_offset_aligned_gen env id fld ofs Full ty H H0

/-- `union_field_offset env id ms` returns the byte offset and
    bitfield designator for accessing a member named `id` of a union
    whose members are `ms`.  The byte offset is always 0. -/
def union_field_offset (env : composite_env) (id : AST.ident) (ms : members) :
    Errors.res (Int × bitfield) :=
  match ms with
  | [] => .Error [.MSG "Unknown field ", .CTX id]
  | m :: ms =>
      if id = name_member m
      then layout_field env 0 m
      else union_field_offset env id ms

/-- Some sanity checks about union field offsets.  First, field offsets
    fit within the size of the union. -/
theorem union_field_offset_in_range_gen :
  ∀ env id ofs bf ty ms,
  union_field_offset env id ms = .OK (ofs, bf) → field_type id ms = .OK ty →
  ofs = 0 ∧ 0 ≤ layout_start ofs bf ∧
    layout_start ofs bf + layout_width env ty bf ≤ sizeof_union env ms * 8 := by
  intro env id ofs bf ty ms
  induction ms with
  | nil => intro H; simp [union_field_offset] at H
  | cons m ms IHms =>
      intro H H0
      simp only [union_field_offset, field_type] at H H0
      split at H
      · rename_i e
        simp only [e, if_true, Errors.res.OK.injEq] at H0
        subst H0
        have hu := sizeof_union_pos env ms
        cases m with
        | Member_plain id' t =>
            simp only [layout_field, Errors.res.OK.injEq, Prod.mk.injEq] at H
            obtain ⟨rfl, rfl⟩ := H
            have A : bitalignof env t > 0 := by
              unfold bitalignof; have := alignof_pos env t; omega
            rw [align_same 0 _ A (Int.dvd_zero _)]
            simp only [layout_start, layout_width, bitsizeof, type_member, sizeof_union]
            have : zdiv 0 8 = 0 := by decide
            rw [this]
            have := Int.le_max_left (sizeof env t) (sizeof_union env ms)
            have := sizeof_pos env t
            omega
        | Member_bitfield id' sz sg a width p =>
            simp only [layout_field] at H
            split at H
            · cases H
            · split at H
              · cases H
              · rename_i hw hsz
                have A : bitsize_intsize sz ≤ bitalignof_intsize sz ∧
                    bitalignof_intsize sz ≤ sizeof env (type_member (Member_bitfield id' sz sg a width p)) * 8 := by
                  cases sz <;> simp [bitsize_intsize, bitalignof_intsize, type_member, sizeof]
                have hfl : floor 0 (bitalignof_intsize sz) = 0 := by
                  simp only [floor, zdiv]
                  rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt (bitalignof_intsize_pos sz))]
                  simp
                simp only [hfl] at H
                rw [if_pos (by omega)] at H
                simp only [Errors.res.OK.injEq, Prod.mk.injEq] at H
                obtain ⟨rfl, rfl⟩ := H
                simp only [layout_start, layout_width, sizeof_union]
                have : zdiv 0 8 = 0 := by decide
                rw [this]
                have := Int.le_max_left (sizeof env (type_member (Member_bitfield id' sz sg a width p)))
                  (sizeof_union env ms)
                omega
      · rename_i e
        simp only [e, if_false] at H0
        have := IHms H H0
        have := Int.le_max_right (sizeof env (type_member m)) (sizeof_union env ms)
        simp only [sizeof_union]
        omega

theorem union_field_offset_in_range :
  ∀ env ms id ofs ty,
  union_field_offset env id ms = .OK (ofs, Full) → field_type id ms = .OK ty →
  ofs = 0 ∧ sizeof env ty ≤ sizeof_union env ms := by
  intro env ms id ofs ty H H0
  have ⟨A, _, C⟩ := union_field_offset_in_range_gen env id ofs Full ty ms H H0
  simp only [layout_start, layout_width, bitsizeof] at C
  exact ⟨A, by omega⟩

/-! ## Access modes -/

/-- The `access_mode` function describes how a l-value of the given
type must be accessed:
- `By_value ch`: access by value, i.e. by loading from the address
  of the l-value using the memory chunk `ch`;
- `By_reference`: access by reference, i.e. by just returning
  the address of the l-value (used for arrays and functions);
- `By_copy`: access is by reference, assignment is by copy
  (used for `struct` and `union` types)
- `By_nothing`: no access is possible, e.g. for the `void` type. -/
inductive mode : Type where
  | By_value : AST.memory_chunk → mode
  | By_reference : mode
  | By_copy : mode
  | By_nothing : mode
  deriving Repr, DecidableEq, Inhabited

export mode (By_value By_reference By_copy By_nothing)

def access_mode (ty : type) : mode :=
  match ty with
  | Tint I8 Signed _ => By_value .Mint8signed
  | Tint I8 Unsigned _ => By_value .Mint8unsigned
  | Tint I16 Signed _ => By_value .Mint16signed
  | Tint I16 Unsigned _ => By_value .Mint16unsigned
  | Tint I32 _ _ => By_value .Mint32
  | Tint IBool _ _ => By_value .Mbool
  | Tlong _ _ => By_value .Mint64
  | Tfloat F32 _ => By_value .Mfloat32
  | Tfloat F64 _ => By_value .Mfloat64
  | Tvoid => By_nothing
  | Tpointer _ _ => By_value AST.Mptr
  | Tarray _ _ _ => By_reference
  | Tfunction _ _ _ => By_reference
  | Tstruct _ _ => By_copy
  | Tunion _ _ => By_copy

/-- For the purposes of the semantics and the compiler, a type denotes
  a volatile access if it carries the `volatile` attribute and it is
  accessed by value. -/
def type_is_volatile (ty : type) : Bool :=
  match access_mode ty with
  | By_value _ => attr_volatile (attr_of_type ty)
  | _          => false

/-! ## Alignment for block copy operations -/

/-- A variant of `alignof` for use in block copy operations.
  Block copy operations do not support alignments greater than 8,
  and require the size to be an integral multiple of the alignment. -/
def alignof_blockcopy (env : composite_env) (t : type) : Int :=
  match t with
  | Tvoid => 1
  | Tint I8 _ _ => 1
  | Tint I16 _ _ => 2
  | Tint I32 _ _ => 4
  | Tint IBool _ _ => 1
  | Tlong _ _ => 8
  | Tfloat F32 _ => 4
  | Tfloat F64 _ => 8
  | Tpointer _ _ => if Archi.ptr64 then 8 else 4
  | Tarray t' _ _ => alignof_blockcopy env t'
  | Tfunction _ _ _ => 1
  | Tstruct id _ | Tunion id _ =>
      match env ! id with
      | some co => min 8 (co_alignof co)
      | none => 1

/-- Lean: `min 8 (2 ^ n)` is 1, 2, 4 or 8 and divides `2 ^ n`. -/
private theorem min8_two_pow (n : Nat) :
    (min 8 ((2 : Int) ^ n) = 1 ∨ min 8 ((2 : Int) ^ n) = 2 ∨
      min 8 ((2 : Int) ^ n) = 4 ∨ min 8 ((2 : Int) ^ n) = 8) ∧
    min 8 ((2 : Int) ^ n) ∣ (2 : Int) ^ n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 =>
      have hk : (2 : Int) ^ (k + 4) = 2 ^ k * 16 := by
        rw [Int.pow_add]; rfl
      have hpos : 0 < (2 : Int) ^ k := Int.pow_pos (by decide)
      have hmin : min 8 ((2 : Int) ^ (k + 4)) = 8 := by
        rw [hk]; omega
      rw [hmin]
      exact ⟨Or.inr (Or.inr (Or.inr rfl)), hk ▸ ⟨2 ^ k * 2, by omega⟩⟩

/-- Lean: the recursion of `alignof_blockcopy_1248` (stated without the `let`). -/
private theorem alignof_blockcopy_1248_rec (env : composite_env) (ty : type) :
    alignof_blockcopy env ty = 1 ∨ alignof_blockcopy env ty = 2 ∨
      alignof_blockcopy env ty = 4 ∨ alignof_blockcopy env ty = 8 := by
  have X : ∀ co : composite, let a := min 8 (co_alignof co); a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 := by
    intro co
    obtain ⟨n, EQ⟩ := co.co_alignof_two_p
    simp only [EQ, two_power_nat]
    exact (min8_two_pow n).1
  cases ty with
  | Tarray ty n attr => exact alignof_blockcopy_1248_rec env ty
  | Tstruct id attr | Tunion id attr =>
      simp only [alignof_blockcopy]
      cases env ! id with
      | none => simp
      | some co => exact X co
  | Tpointer ty attr => simp [alignof_blockcopy, Archi.ptr64]
  | Tint sz sg attr => cases sz <;> simp [alignof_blockcopy]
  | Tfloat sz attr => cases sz <;> simp [alignof_blockcopy]
  | Tvoid | Tlong | Tfunction => simp [alignof_blockcopy]
termination_by ty

theorem alignof_blockcopy_1248 :
  ∀ env ty, let a := alignof_blockcopy env ty; a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 :=
  alignof_blockcopy_1248_rec

theorem alignof_blockcopy_pos :
  ∀ env ty, alignof_blockcopy env ty > 0 := by
  intro env ty
  rcases alignof_blockcopy_1248 env ty with h | h | h | h <;> simp only [h] <;> decide

theorem sizeof_alignof_blockcopy_compat :
  ∀ env ty, (alignof_blockcopy env ty ∣ sizeof env ty) := by
  intro env ty
  cases ty with
  | Tarray ty n attr =>
      simp only [alignof_blockcopy, sizeof]
      exact Int.dvd_trans (sizeof_alignof_blockcopy_compat env ty) (Int.dvd_mul_right _ _)
  | Tstruct id attr | Tunion id attr =>
      simp only [alignof_blockcopy, sizeof]
      cases env ! id with
      | none => exact Int.dvd_zero 1
      | some co =>
          obtain ⟨n, EQ⟩ := co.co_alignof_two_p
          have h := co.co_sizeof_alignof
          dsimp only
          rw [EQ] at h ⊢
          exact Int.dvd_trans (min8_two_pow n).2 h
  | Tpointer ty attr => simp [alignof_blockcopy, sizeof, Archi.ptr64]
  | Tint sz sg attr => cases sz <;> simp [alignof_blockcopy, sizeof]
  | Tfloat sz attr => cases sz <;> simp [alignof_blockcopy, sizeof]
  | Tvoid | Tlong | Tfunction => simp [alignof_blockcopy, sizeof]
termination_by _ ty => ty

/-! Type ranks -/

/-- The rank of a type is a nonnegative integer that measures the direct nesting
  of arrays, struct and union types.  It does not take into account indirect
  nesting such as a struct type that appears under a pointer or function type.
  Type ranks ensure that type expressions (ignoring pointer and function types)
  have an inductive structure. -/
def rank_type (ce : composite_env) (t : type) : Nat :=
  match t with
  | Tarray t' _ _ => Nat.succ (rank_type ce t')
  | Tstruct id _ | Tunion id _ =>
      match ce ! id with
      | none => 0
      | some co => Nat.succ (co_rank co)
  | _ => 0

def rank_members (ce : composite_env) (m : members) : Nat :=
  match m with
  | [] => 0
  | Member_plain _ t :: m => Nat.max (rank_type ce t) (rank_members ce m)
  | Member_bitfield _ _ _ _ _ _ :: m => rank_members ce m

/-! ## C types and back-end types -/

/-- Extracting a type list from a function parameter declaration. -/
def type_of_params (params : List (AST.ident × type)) : List type :=
  List.map Prod.snd params

/-- Translating C types to Cminor types and function signatures. -/
def typ_of_type (t : type) : AST.typ :=
  match t with
  | Tvoid => .Tint
  | Tint _ _ _ => .Tint
  | Tlong _ _ => .Tlong
  | Tfloat F32 _ => .Tsingle
  | Tfloat F64 _ => .Tfloat
  | Tpointer _ _ | Tarray _ _ _ | Tfunction _ _ _ | Tstruct _ _ | Tunion _ _ => AST.Tptr

def argtype_of_type (t : type) : AST.xtype :=
  match t with
  | Tvoid => .Xvoid
  | Tint I32 _ _ => .Xint
  | Tint I8 Signed _ => .Xint8signed
  | Tint I8 Unsigned _ => .Xint8unsigned
  | Tint I16 Signed _ => .Xint16signed
  | Tint I16 Unsigned _ => .Xint16unsigned
  | Tint IBool _ _ => .Xbool
  | Tlong _ _ => .Xlong
  | Tfloat F32 _ => .Xsingle
  | Tfloat F64 _ => .Xfloat
  | Tpointer _ _ => .Xptr
  | Tarray _ _ _ | Tfunction _ _ _ | Tstruct _ _ | Tunion _ _ => .Xptr

/-- In CompCert C, array, function, struct and union types cannot
    appear as function return types. -/
def rettype_of_type (t : type) : AST.xtype :=
  match t with
  | Tvoid => .Xvoid
  | Tint I32 _ _ => .Xint
  | Tint I8 Signed _ => .Xint8signed
  | Tint I8 Unsigned _ => .Xint8unsigned
  | Tint I16 Signed _ => .Xint16signed
  | Tint I16 Unsigned _ => .Xint16unsigned
  | Tint IBool _ _ => .Xbool
  | Tlong _ _ => .Xlong
  | Tfloat F32 _ => .Xsingle
  | Tfloat F64 _ => .Xfloat
  | Tpointer _ _ => .Xptr
  | Tarray _ _ _ | Tfunction _ _ _ | Tstruct _ _ | Tunion _ _ => .Xvoid

def signature_of_type (args : List type) (res : type) (cc : AST.calling_convention) : AST.signature :=
  ⟨List.map argtype_of_type args, rettype_of_type res, cc⟩

/-! # Construction of the composite environment -/

def sizeof_composite (env : composite_env) (su : struct_or_union) (m : members) : Int :=
  match su with
  | Struct => sizeof_struct env m
  | Union  => sizeof_union env m

theorem sizeof_composite_pos :
  ∀ env su m, 0 ≤ sizeof_composite env su m := by
  intro env su m
  cases su with
  | Struct =>
      simp only [sizeof_composite, sizeof_struct, bytes_of_bits, zdiv]
      have := bitsizeof_struct_incr env m 0
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
      exact Int.ediv_nonneg (by omega) (by decide)
  | Union => exact sizeof_union_pos env m

def complete_members (env : composite_env) (ms : members) : Bool :=
  match ms with
  | [] => true
  | m :: ms => complete_type env (type_member m) && complete_members env ms

theorem complete_member :
  ∀ env m ms,
  m ∈ ms → complete_members env ms = true → complete_type env (type_member m) = true := by
  intro env m ms
  induction ms with
  | nil => intro h; cases h
  | cons a ms ih =>
      intro hin hc
      simp only [complete_members, Bool.and_eq_true] at hc
      cases hin with
      | head => exact hc.1
      | tail _ h => exact ih h hc.2

/-- Convert a composite definition to its internal representation.
  The size and alignment of the composite are determined at this time.
  The alignment takes into account the `__Alignas` attributes
  associated with the definition.  The size is rounded up to a multiple
  of the alignment.

  The conversion fails if a type of a member is not complete.  This rules
  out incorrect recursive definitions such as
<<
    struct s { int x; struct s next; }
>>
  Here, when we process the definition of `struct s`, the identifier `s`
  is not bound yet in the composite environment, hence field `next`
  has an incomplete type.  However, recursions that go through a pointer type
  are correctly handled:
<<
    struct s { int x; struct s * next; }
>>
  Here, `next` has a pointer type, which is always complete, even though
  `s` is not yet bound to a composite. -/
def composite_of_def
     (env : composite_env) (id : AST.ident) (su : struct_or_union) (m : members) (a : attr)
     : Errors.res composite :=
  match env ! id, complete_members env m with
  | some _, _ =>
      .Error [.MSG "Multiple definitions of struct or union ", .CTX id]
  | none, false =>
      .Error [.MSG "Incomplete struct or union ", .CTX id]
  | none, true =>
      let al := align_attr a (alignof_composite env m)
      .OK { co_su := su,
            co_members := m,
            co_attr := a,
            co_sizeof := align (sizeof_composite env su m) al,
            co_alignof := al,
            co_rank := rank_members env m,
            -- Rocq: Next Obligation (co_sizeof_pos).
            co_sizeof_pos := by
              have hal : al > 0 := alignof_composite_pos env m a
              have := align_le (sizeof_composite env su m) al hal
              have := sizeof_composite_pos env su m
              omega,
            -- Rocq: Next Obligation (co_alignof_two_p).
            co_alignof_two_p := align_attr_two_p _ a (alignof_composite_two_p env m),
            -- Rocq: Next Obligation (co_sizeof_alignof).
            co_sizeof_alignof := align_divides _ _ (alignof_composite_pos env m a) }

/-- The composite environment for a program is obtained by entering
  its composite definitions in sequence.  The definitions are assumed
  to be listed in dependency order: the definition of a composite
  must precede all uses of this composite, unless the use is under
  a pointer or function type. -/
def add_composite_definitions (env : composite_env) (defs : List composite_definition) :
    Errors.res composite_env :=
  match defs with
  | [] => .OK env
  | Composite id su m a :: defs =>
      -- Rocq: `do co <- composite_of_def env id su m a; ...` (the `bind` unfolded)
      match composite_of_def env id su m a with
      | .Error e => .Error e
      | .OK co => add_composite_definitions (PTree.set id co env) defs

def build_composite_env (defs : List composite_definition) :=
  add_composite_definitions PTree.empty defs

/-! Stability properties for alignments, sizes, and ranks.  If the type is
  complete in a composite environment `env`, its size, alignment, and rank
  are unchanged if we add more definitions to `env`. -/

section STABILITY

variable (env env' : composite_env)

/- Lean: Rocq's hypothesis `extends` is a Lean keyword: `extends_`. -/
variable (extends_ : ∀ id co, (env ! id) = some co → (env' ! id) = some co)

include extends_ in
theorem alignof_stable :
  ∀ t, complete_type env t = true → alignof env' t = alignof env t := by
  intro t h
  cases t with
  | Tarray t' n a =>
      simp only [complete_type] at h
      simp only [alignof, alignof_stable t' h]
  | Tstruct id a | Tunion id a =>
      simp only [complete_type] at h
      cases hco : env ! id with
      | none => simp [hco] at h
      | some co => simp only [alignof, hco, extends_ id co hco]
  | Tint sz _ _ => cases sz <;> rfl
  | Tfloat sz _ => cases sz <;> rfl
  | _ => rfl
termination_by t => t

include extends_ in
theorem sizeof_stable :
  ∀ t, complete_type env t = true → sizeof env' t = sizeof env t := by
  intro t h
  cases t with
  | Tarray t' n a =>
      simp only [complete_type] at h
      simp only [sizeof, sizeof_stable t' h]
  | Tstruct id a | Tunion id a =>
      simp only [complete_type] at h
      cases hco : env ! id with
      | none => simp [hco] at h
      | some co => simp only [sizeof, hco, extends_ id co hco]
  | Tint sz _ _ => cases sz <;> rfl
  | Tfloat sz _ => cases sz <;> rfl
  | _ => rfl
termination_by t => t

include extends_ in
theorem complete_type_stable :
  ∀ t, complete_type env t = true → complete_type env' t = true := by
  intro t h
  cases t with
  | Tarray t' n a =>
      simp only [complete_type] at h ⊢
      exact complete_type_stable t' h
  | Tstruct id a | Tunion id a =>
      simp only [complete_type] at h ⊢
      cases hco : env ! id with
      | none => simp [hco] at h
      | some co => simp only [extends_ id co hco]
  | _ => exact h
termination_by t => t

include extends_ in
theorem rank_type_stable :
  ∀ t, complete_type env t = true → rank_type env' t = rank_type env t := by
  intro t h
  cases t with
  | Tarray t' n a =>
      simp only [complete_type] at h
      simp only [rank_type, rank_type_stable t' h]
  | Tstruct id a | Tunion id a =>
      simp only [complete_type] at h
      cases hco : env ! id with
      | none => simp [hco] at h
      | some co => simp only [rank_type, hco, extends_ id co hco]
  | Tint sz _ _ => cases sz <;> rfl
  | Tfloat sz _ => cases sz <;> rfl
  | _ => rfl
termination_by t => t

include extends_ in
theorem alignof_composite_stable :
  ∀ ms, complete_members env ms = true →
    alignof_composite env' ms = alignof_composite env ms := by
  intro ms
  induction ms with
  | nil => intro _; rfl
  | cons m ms ih =>
      intro h
      simp only [complete_members, Bool.and_eq_true] at h
      simp only [alignof_composite, alignof_stable env env' extends_ _ h.1, ih h.2]

include extends_ in
theorem next_field_stable : ∀ pos m,
  complete_type env (type_member m) = true → next_field env' pos m = next_field env pos m := by
  intro pos m h
  cases m with
  | Member_plain id t =>
      simp only [type_member] at h
      simp only [next_field, bitalignof, bitsizeof, alignof_stable env env' extends_ _ h,
        sizeof_stable env env' extends_ _ h]
  | Member_bitfield => rfl

include extends_ in
theorem bitsizeof_struct_stable :
  ∀ ms pos, complete_members env ms = true →
    bitsizeof_struct env' pos ms = bitsizeof_struct env pos ms := by
  intro ms
  induction ms with
  | nil => intro _ _; rfl
  | cons m ms ih =>
      intro pos h
      simp only [complete_members, Bool.and_eq_true] at h
      simp only [bitsizeof_struct, next_field_stable env env' extends_ pos m h.1, ih _ h.2]

include extends_ in
theorem sizeof_union_stable :
  ∀ ms, complete_members env ms = true → sizeof_union env' ms = sizeof_union env ms := by
  intro ms
  induction ms with
  | nil => intro _; rfl
  | cons m ms ih =>
      intro h
      simp only [complete_members, Bool.and_eq_true] at h
      simp only [sizeof_union, sizeof_stable env env' extends_ _ h.1, ih h.2]

include extends_ in
theorem sizeof_composite_stable :
  ∀ su ms, complete_members env ms = true →
    sizeof_composite env' su ms = sizeof_composite env su ms := by
  intro su ms h
  cases su with
  | Struct =>
      simp only [sizeof_composite, sizeof_struct, bitsizeof_struct_stable env env' extends_ ms 0 h]
  | Union => simp only [sizeof_composite, sizeof_union_stable env env' extends_ ms h]

include extends_ in
theorem complete_members_stable :
  ∀ ms, complete_members env ms = true → complete_members env' ms = true := by
  intro ms
  induction ms with
  | nil => intro _; rfl
  | cons m ms ih =>
      intro h
      simp only [complete_members, Bool.and_eq_true] at h ⊢
      exact ⟨complete_type_stable env env' extends_ _ h.1, ih h.2⟩

include extends_ in
theorem rank_members_stable :
  ∀ ms, complete_members env ms = true → rank_members env' ms = rank_members env ms := by
  intro ms
  induction ms with
  | nil => intro _; rfl
  | cons m ms ih =>
      intro h
      simp only [complete_members, Bool.and_eq_true] at h
      cases m with
      | Member_plain id t =>
          simp only [type_member] at h
          simp only [rank_members, rank_type_stable env env' extends_ _ h.1, ih h.2]
      | Member_bitfield => simp only [rank_members, ih h.2]

include extends_ in
theorem layout_field_stable : ∀ pos m,
  complete_type env (type_member m) = true → layout_field env' pos m = layout_field env pos m := by
  intro pos m h
  cases m with
  | Member_plain id t =>
      simp only [type_member] at h
      simp only [layout_field, bitalignof, alignof_stable env env' extends_ _ h]
  | Member_bitfield => rfl

include extends_ in
theorem field_offset_stable :
  ∀ f ms, complete_members env ms = true → field_offset env' f ms = field_offset env f ms := by
  intro f ms h
  unfold field_offset
  generalize (0 : Int) = pos
  induction ms generalizing pos with
  | nil => rfl
  | cons m ms ih =>
      simp only [complete_members, Bool.and_eq_true] at h
      simp only [field_offset_rec, layout_field_stable env env' extends_ pos m h.1,
        next_field_stable env env' extends_ pos m h.1, ih h.2]

include extends_ in
theorem union_field_offset_stable :
  ∀ f ms, complete_members env ms = true →
    union_field_offset env' f ms = union_field_offset env f ms := by
  intro f ms
  induction ms with
  | nil => intro _; rfl
  | cons m ms ih =>
      intro h
      simp only [complete_members, Bool.and_eq_true] at h
      simp only [union_field_offset, layout_field_stable env env' extends_ 0 m h.1, ih h.2]

end STABILITY

/-- Lean: the data fields of a composite built by `composite_of_def`. -/
private theorem composite_of_def_fields {env : composite_env} {id : AST.ident} {su : struct_or_union}
    {m : members} {a : attr} {co : composite} (h : composite_of_def env id su m a = .OK co) :
    (env ! id) = none ∧ complete_members env m = true ∧
    co_su co = su ∧ co_members co = m ∧ co_attr co = a ∧
    co_alignof co = align_attr a (alignof_composite env m) ∧
    co_sizeof co = align (sizeof_composite env su m) (co_alignof co) ∧
    co_rank co = rank_members env m := by
  unfold composite_of_def at h
  split at h
  · cases h
  · cases h
  · rename_i h1 h2
    cases h
    exact ⟨h1, h2, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem add_composite_definitions_incr :
  ∀ id co defs env1 env2,
  add_composite_definitions env1 defs = .OK env2 →
  (env1 ! id) = some co → (env2 ! id) = some co := by
  intro id co defs
  induction defs with
  | nil => intro env1 env2 h h1; simp only [add_composite_definitions, Errors.res.OK.injEq] at h; subst h; exact h1
  | cons d defs ih =>
      intro env1 env2 h h1
      obtain ⟨id', su, m, a⟩ := d
      simp only [add_composite_definitions] at h
      split at h
      · cases h
      · rename_i co' hco
        apply ih _ _ h
        have hnone := (composite_of_def_fields hco).1
        by_cases e : id = id'
        · subst e; rw [hnone] at h1; cases h1
        · rw [PTree.gso _ _ _ _ e]; exact h1

/-- It follows that the sizes and alignments contained in the composite
  environment produced by `build_composite_env` are consistent with
  the sizes and alignments of the members of the composite types. -/
structure composite_consistent (env : composite_env) (co : composite) : Prop where
  co_consistent_complete :
     complete_members env (co_members co) = true
  co_consistent_alignof :
     co_alignof co = align_attr (co_attr co) (alignof_composite env (co_members co))
  co_consistent_sizeof :
     co_sizeof co = align (sizeof_composite env (co_su co) (co_members co)) (co_alignof co)
  co_consistent_rank :
     co_rank co = rank_members env (co_members co)

export composite_consistent (co_consistent_complete co_consistent_alignof co_consistent_sizeof
  co_consistent_rank)

def composite_env_consistent (env : composite_env) : Prop :=
  ∀ id co, (env ! id) = some co → composite_consistent env co

theorem composite_consistent_stable :
  ∀ (env env' : composite_env)
         (EXTENDS : ∀ id co, (env ! id) = some co → (env' ! id) = some co)
         co,
  composite_consistent env co → composite_consistent env' co := by
  intro env env' EXTENDS co H
  have A := H.co_consistent_complete
  exact ⟨complete_members_stable env env' EXTENDS _ A,
    by rw [alignof_composite_stable env env' EXTENDS _ A]; exact H.co_consistent_alignof,
    by rw [sizeof_composite_stable env env' EXTENDS _ _ A]; exact H.co_consistent_sizeof,
    by rw [rank_members_stable env env' EXTENDS _ A]; exact H.co_consistent_rank⟩

theorem composite_of_def_consistent :
  ∀ env id su m a co,
  composite_of_def env id su m a = .OK co →
  composite_consistent env co := by
  intro env id su m a co h
  obtain ⟨_, h2, e1, e2, e3, e4, e5, e6⟩ := composite_of_def_fields h
  subst e1 e2 e3
  exact ⟨h2, e4, e5, e6⟩

/-- Lean: the induction of `build_composite_env_consistent`. -/
private theorem add_composite_definitions_consistent :
    ∀ defs env1 env2, add_composite_definitions env1 defs = .OK env2 →
    composite_env_consistent env1 → composite_env_consistent env2 := by
  intro defs
  induction defs with
  | nil => intro env1 env2 h h1; simp only [add_composite_definitions, Errors.res.OK.injEq] at h; subst h; exact h1
  | cons d defs ih =>
      intro env1 env2 h h1
      obtain ⟨id, su, m, a⟩ := d
      simp only [add_composite_definitions] at h
      split at h
      · cases h
      · rename_i co hco
        apply ih _ _ h
        have hnone := (composite_of_def_fields hco).1
        have EXT : ∀ id1 co1, (env1 ! id1) = some co1 → ((PTree.set id co env1) ! id1) = some co1 := by
          intro id1 co1 hg
          by_cases e : id1 = id
          · subst e; rw [hnone] at hg; cases hg
          · rw [PTree.gso _ _ _ _ e]; exact hg
        intro id1 co1 hg
        by_cases e : id1 = id
        · subst e
          by_cases h0 : 0 < id1
          · rw [PTree.gss _ h0] at hg
            cases hg
            exact composite_consistent_stable _ _ EXT _ (composite_of_def_consistent _ _ _ _ _ _ hco)
          · have : id1 = 0 := Nat.eq_zero_of_not_pos h0
            subst this
            rw [PTree.get_zero] at hg; cases hg
        · rw [PTree.gso _ _ _ _ e] at hg
          exact composite_consistent_stable _ _ EXT _ (h1 _ _ hg)

theorem build_composite_env_consistent :
  ∀ defs env, build_composite_env defs = .OK env → composite_env_consistent env := by
  intro defs env h
  exact add_composite_definitions_consistent defs _ _ h
    (fun id co hg => by rw [PTree.gempty] at hg; cases hg)

/-- Moreover, every composite definition is reflected in the composite environment. -/
theorem build_composite_env_charact :
  ∀ id, 0 < id → ∀ su m a defs env,
  build_composite_env defs = .OK env →
  Composite id su m a ∈ defs →
  ∃ co, (env ! id) = some co ∧ co_members co = m ∧ co_attr co = a ∧ co_su co = su := by
  intro id hid su m a defs env
  unfold build_composite_env
  generalize (PTree.empty : composite_env) = env0
  induction defs generalizing env0 with
  | nil => intro _ hin; cases hin
  | cons d defs ih =>
      intro h hin
      obtain ⟨id', su', m', a'⟩ := d
      simp only [add_composite_definitions] at h
      split at h
      · cases h
      · rename_i co hco
        cases hin with
        | head =>
            obtain ⟨_, _, e1, e2, e3, _⟩ := composite_of_def_fields hco
            refine ⟨co, add_composite_definitions_incr _ _ _ _ _ h (PTree.gss _ hid _ _), e2, e3, e1⟩
        | tail _ hin => exact ih _ h hin

theorem build_composite_env_domain :
  ∀ env defs id co,
  build_composite_env defs = .OK env →
  (env ! id) = some co →
  Composite id (co_su co) (co_members co) (co_attr co) ∈ defs := by
  intro env defs id co
  unfold build_composite_env
  suffices H : ∀ env0, add_composite_definitions env0 defs = .OK env → (env ! id) = some co →
      (env0 ! id) = some co ∨ Composite id (co_su co) (co_members co) (co_attr co) ∈ defs by
    intro h hg
    rcases H _ h hg with h' | h'
    · rw [PTree.gempty] at h'; cases h'
    · exact h'
  induction defs with
  | nil =>
      intro env0 h hg
      simp only [add_composite_definitions, Errors.res.OK.injEq] at h
      subst h; exact .inl hg
  | cons d defs ih =>
      intro env0 h hg
      obtain ⟨id', su', m', a'⟩ := d
      simp only [add_composite_definitions] at h
      split at h
      · cases h
      · rename_i co' hco
        rcases ih _ h hg with h' | h'
        · by_cases e : id = id'
          · subst e
            by_cases h0 : 0 < id
            · rw [PTree.gss _ h0] at h'
              cases h'
              obtain ⟨_, _, e1, e2, e3, _⟩ := composite_of_def_fields hco
              rw [e1, e2, e3]
              exact .inr (List.mem_cons_self ..)
            · have : id = 0 := Nat.eq_zero_of_not_pos h0
              subst this
              rw [PTree.get_zero] at h'; cases h'
          · rw [PTree.gso _ _ _ _ e] at h'
            exact .inl h'
        · exact .inr (List.mem_cons_of_mem _ h')

/-- As a corollay, in a consistent environment, the rank of a composite type
  is strictly greater than the ranks of its member types. -/
theorem rank_type_members :
  ∀ ce m ms, m ∈ ms → rank_type ce (type_member m) ≤ rank_members ce ms := by
  intro ce m ms
  induction ms with
  | nil => intro h; cases h
  | cons a ms ih =>
      intro h
      cases a with
      | Member_plain id t =>
          simp only [rank_members]
          cases h with
          | head => simp only [type_member]; exact Nat.le_max_left _ _
          | tail _ h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
      | Member_bitfield id sz sg at_ w p =>
          simp only [rank_members]
          cases h with
          | head => simp only [type_member, rank_type]; exact Nat.zero_le _
          | tail _ h => exact ih h

theorem rank_struct_member :
  ∀ ce id a co m,
  composite_env_consistent ce →
  (ce ! id) = some co →
  m ∈ co_members co →
  rank_type ce (type_member m) < rank_type ce (Tstruct id a) := by
  intro ce id a co m H1 H2 H3
  simp only [rank_type, H2]
  rw [(H1 id co H2).co_consistent_rank]
  exact Nat.lt_succ_of_le (rank_type_members ce m _ H3)

theorem rank_union_member :
  ∀ ce id a co m,
  composite_env_consistent ce →
  (ce ! id) = some co →
  m ∈ co_members co →
  rank_type ce (type_member m) < rank_type ce (Tunion id a) := by
  intro ce id a co m H1 H2 H3
  simp only [rank_type, H2]
  rw [(H1 id co H2).co_consistent_rank]
  exact Nat.lt_succ_of_le (rank_type_members ce m _ H3)

/-! # Programs and compilation units -/

/-! The definitions in this section are parameterized over a type `F` of
  internal function definitions, so that they apply both to CompCert C and to Clight. -/

-- Rocq: Set Implicit Arguments.

section PROGRAMS

/- Lean: Rocq's `Variable F: Type` is an explicit parameter of `fundef` and `program`, and an
implicit one of the definitions (`Set Implicit Arguments`, CONVENTIONS P4). -/
variable {F : Type}

/-- Functions can either be defined (`Internal`) or declared as
  external functions (`External`). -/
inductive fundef (F : Type) : Type where
  | Internal : F → fundef F
  | External : AST.external_function → List type → type → AST.calling_convention → fundef F

export fundef (Internal External)

/-- A program, or compilation unit, is composed of:
- a list of definitions of functions and global variables;
- the names of functions and global variables that are public (not static);
- the name of the function that acts as entry point ("main" function).
- a list of definitions for structure and union names
- the corresponding composite environment
- a proof that this environment is consistent with the definitions. -/
structure program (F : Type) : Type where
  prog_defs : List (AST.ident × AST.globdef (fundef F) type)
  prog_public : List AST.ident
  prog_main : AST.ident
  prog_types : List composite_definition
  prog_comp_env : composite_env
  prog_comp_env_eq : build_composite_env prog_types = .OK prog_comp_env

export program (prog_defs prog_public prog_main prog_types prog_comp_env prog_comp_env_eq)

def program_of_program (p : program F) : AST.program (fundef F) type :=
  ⟨p.prog_defs, p.prog_public, p.prog_main⟩

/-- Rocq: `Coercion program_of_program: program >-> AST.program.` -/
instance : CoeOut (program F) (AST.program (fundef F) type) := ⟨program_of_program⟩

def make_program (types : List composite_definition)
                                (defs : List (AST.ident × AST.globdef (fundef F) type))
                                (public_ : List AST.ident)
                                (main : AST.ident) : Errors.res (program F) :=
  match h : build_composite_env types with
  | .Error e => .Error e
  | .OK ce =>
      .OK { prog_defs := defs,
            prog_public := public_,
            prog_main := main,
            prog_types := types,
            prog_comp_env := ce,
            prog_comp_env_eq := h }

end PROGRAMS

-- Rocq: Arguments External {F} _ _ _ _.

-- Rocq: Unset Implicit Arguments.

/-! # Separate compilation and linking -/

-- Lean: Rocq's `Require Import Linking` (top of the file): the names of the `Linker` class.
open CompCert.Linking (Linker link linkorder linkorder_refl linkorder_trans link_linkorder)

/-! ## Linking types -/

instance Linker_types : Linker type where
  link := fun t1 t2 => if t1 = t2 then some t1 else none
  linkorder := fun t1 t2 => t1 = t2
  linkorder_refl := fun _ => rfl
  linkorder_trans := fun _ _ _ h1 h2 => h1.trans h2
  -- Rocq: Next Obligation.
  link_linkorder := by
    intro x y z H
    by_cases e : x = y
    · rw [if_pos e] at H; cases H; exact ⟨rfl, e.symm⟩
    · rw [if_neg e] at H; cases H

-- Rocq: Global Opaque Linker_types.

/-! ## Linking composite definitions -/

def check_compat_composite (l : List composite_definition) (cd : composite_definition) : Bool :=
  List.all l
    (fun cd' =>
      if name_composite_def cd' = name_composite_def cd then decide (cd = cd') else true)

def filter_redefs (l1 l2 : List composite_definition) :=
  let names1 := List.map name_composite_def l1
  List.filter (fun cd => !(decide (name_composite_def cd ∈ names1))) l2

def link_composite_defs (l1 l2 : List composite_definition) : Option (List composite_definition) :=
  if List.all l1 (check_compat_composite l2)
  then some (l1 ++ filter_redefs l1 l2)
  else none

theorem link_composite_def_inv :
    ∀ l1 l2 l,
    link_composite_defs l1 l2 = some l →
       (∀ cd1 cd2, cd1 ∈ l1 → cd2 ∈ l2 → name_composite_def cd2 = name_composite_def cd1 →
          cd2 = cd1)
    ∧ l = l1 ++ filter_redefs l1 l2
    ∧ (∀ x, x ∈ l ↔ x ∈ l1 ∨ x ∈ l2) := by
  intro l1 l2 l H
  unfold link_composite_defs at H
  split at H
  · rename_i C
    cases H
    have A : ∀ cd1 cd2, cd1 ∈ l1 → cd2 ∈ l2 →
        name_composite_def cd2 = name_composite_def cd1 → cd2 = cd1 := by
      intro cd1 cd2 h1 h2 hn
      rw [List.all_eq_true] at C
      have C1 := C cd1 h1
      unfold check_compat_composite at C1
      rw [List.all_eq_true] at C1
      have C2 := C1 cd2 h2
      rw [if_pos hn] at C2
      exact (of_decide_eq_true C2).symm
    refine ⟨A, rfl, ?_⟩
    intro x
    unfold filter_redefs
    simp only [List.mem_append, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not]
    constructor
    · intro h
      rcases h with h | ⟨h, _⟩
      · exact .inl h
      · exact .inr h
    · intro h
      rcases h with h | h
      · exact .inl h
      · by_cases hin : name_composite_def x ∈ List.map name_composite_def l1
        · obtain ⟨y, P, Q⟩ := list_in_map_inv _ _ _ hin
          have : x = y := A y x Q h P
          subst this; exact .inl Q
        · exact .inr ⟨h, hin⟩
  · cases H

instance Linker_composite_defs : Linker (List composite_definition) where
  link := link_composite_defs
  linkorder := fun l1 l2 => l1 ⊆ l2
  -- Rocq: Next Obligation.
  linkorder_refl := fun _ => List.Subset.refl _
  -- Rocq: Next Obligation.
  linkorder_trans := fun _ _ _ h1 h2 => List.Subset.trans h1 h2
  -- Rocq: Next Obligation.
  link_linkorder := by
    intro x y z H
    obtain ⟨_, _, C⟩ := link_composite_def_inv _ _ _ H
    exact ⟨fun a h => (C a).2 (.inl h), fun a h => (C a).2 (.inr h)⟩

/-! Connections with `build_composite_env`. -/

theorem add_composite_definitions_append :
    ∀ l1 l2 env env'',
    add_composite_definitions env (l1 ++ l2) = .OK env'' ↔
    ∃ env', add_composite_definitions env l1 = .OK env' ∧
            add_composite_definitions env' l2 = .OK env'' := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 env env''
    simp only [List.nil_append, add_composite_definitions, Errors.res.OK.injEq, exists_eq_left']
  | cons a l1 IHl1 =>
    intro l2 env env''
    obtain ⟨id, su, m, a⟩ := a
    simp only [List.cons_append, add_composite_definitions]
    split
    · constructor
      · intro h; cases h
      · intro h; obtain ⟨_, h, _⟩ := h; cases h
    · exact IHl1 _ _ _

theorem composite_eq :
    ∀ su1 m1 a1 sz1 al1 r1 pos1 al2p1 szal1
      su2 m2 a2 sz2 al2 r2 pos2 al2p2 szal2,
    su1 = su2 → m1 = m2 → a1 = a2 → sz1 = sz2 → al1 = al2 → r1 = r2 →
    composite.mk su1 m1 a1 sz1 al1 r1 pos1 al2p1 szal1 =
      composite.mk su2 m2 a2 sz2 al2 r2 pos2 al2p2 szal2 := by
  intro su1 m1 a1 sz1 al1 r1 pos1 al2p1 szal1 su2 m2 a2 sz2 al2 r2 pos2 al2p2 szal2
    h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl

theorem composite_of_def_eq :
    ∀ env id co,
    composite_consistent env co →
    (env ! id) = none →
    composite_of_def env id (co_su co) (co_members co) (co_attr co) = .OK co := by
  intro env id co H H0
  obtain ⟨A, B, C, D⟩ := H
  obtain ⟨su, m, a, sz, al, r, pos, al2p, szal⟩ := co
  simp only at A B C D
  subst B C D
  simp only [composite_of_def, H0, A]

theorem composite_consistent_unique :
    ∀ env co1 co2,
    composite_consistent env co1 →
    composite_consistent env co2 →
    co_su co1 = co_su co2 →
    co_members co1 = co_members co2 →
    co_attr co1 = co_attr co2 →
    co1 = co2 := by
  intro env co1 co2 H H0 H1 H2 H3
  obtain ⟨_, B1, C1, D1⟩ := H
  obtain ⟨_, B2, C2, D2⟩ := H0
  obtain ⟨su1, m1, a1, sz1, al1, r1, pos1, al2p1, szal1⟩ := co1
  obtain ⟨su2, m2, a2, sz2, al2, r2, pos2, al2p2, szal2⟩ := co2
  simp only at B1 C1 D1 B2 C2 D2 H1 H2 H3
  subst H1 H2 H3 B1 B2
  subst C1 C2 D1 D2
  rfl

theorem composite_of_def_stable :
    ∀ (env env' : composite_env)
      (EXTENDS : ∀ id co, (env ! id) = some co → (env' ! id) = some co)
      id su m a co,
    (env' ! id) = none →
    composite_of_def env id su m a = .OK co →
    composite_of_def env' id su m a = .OK co := by
  intro env env' EXTENDS id su m a co H H0
  obtain ⟨_, _, e1, e2, e3, _⟩ := composite_of_def_fields H0
  rw [← e1, ← e2, ← e3]
  exact composite_of_def_eq env' id co
    (composite_consistent_stable env env' EXTENDS co (composite_of_def_consistent _ _ _ _ _ _ H0)) H

-- Lean: `(PTree.set i x m) ! j` in one step (Rocq: `PTree.gsspec`, here without its positivity
-- premise: `PTree.set 0` is a no-op).
private theorem get_set_spec {A : Type} (i j : AST.ident) (x : A) (m : PTree.t A) :
    ((PTree.set i x m) ! j) = if j = i ∧ 0 < i then some x else (m ! j) := by
  by_cases hj : 0 < j
  · rw [PTree.gsspec j hj]
    by_cases e : j = i
    · subst e; rw [if_pos rfl, if_pos ⟨rfl, hj⟩]
    · rw [if_neg e, if_neg (fun h => e h.1)]
  · have h0 : j = 0 := Nat.eq_zero_of_not_pos hj
    subst h0
    rw [PTree.get_zero, PTree.get_zero, if_neg (fun h => by rw [← h.1] at h; exact hj h.2)]

-- Lean: the existence statement behind `link_add_composite_definitions` (Rocq proves the
-- `sig` directly; the definition below takes the environment that `add_composite_definitions`
-- computes).
private theorem link_add_composite_definitions_ex :
    ∀ l0 env0,
    build_composite_env l0 = .OK env0 →
    ∀ l env1 env1' env2,
    add_composite_definitions env1 l = .OK env1' →
    (∀ id co, (env1 ! id) = some co → (env2 ! id) = some co) →
    (∀ id co, (env0 ! id) = some co → (env2 ! id) = some co) →
    (∀ id, (env2 ! id) =
       if id ∈ List.map name_composite_def l0 then (env0 ! id) else (env1 ! id)) →
    (∀ cd1 cd2, cd1 ∈ l0 → cd2 ∈ l → name_composite_def cd2 = name_composite_def cd1 →
       cd2 = cd1) →
    ∃ env2',
        add_composite_definitions env2 (filter_redefs l0 l) = .OK env2'
      ∧ (∀ id co, (env1' ! id) = some co → (env2' ! id) = some co)
      ∧ (∀ id co, (env0 ! id) = some co → (env2' ! id) = some co) := by
  intro l0 env0 H l
  induction l with
  | nil =>
    intro env1 env1' env2 ACD AGREE1 AGREE0 _ _
    simp only [add_composite_definitions, Errors.res.OK.injEq] at ACD
    subst ACD
    exact ⟨env2, rfl, AGREE1, AGREE0⟩
  | cons cd l IHl =>
    intro env1 env1' env2 ACD AGREE1 AGREE0 AGREE2 UNIQUE
    obtain ⟨id, su, m, a⟩ := cd
    simp only [add_composite_definitions] at ACD
    split at ACD
    · cases ACD
    rename_i x EQ
    have EQ1 := composite_of_def_fields EQ
    obtain ⟨E1, _, _, _, _, _⟩ := EQ1
    have UNIQUE' : ∀ cd1 cd2, cd1 ∈ l0 → cd2 ∈ l →
        name_composite_def cd2 = name_composite_def cd1 → cd2 = cd1 :=
      fun cd1 cd2 h1 h2 h3 => UNIQUE cd1 cd2 h1 (List.mem_cons_of_mem _ h2) h3
    have hfilt : filter_redefs l0 (Composite id su m a :: l) =
        if id ∈ List.map name_composite_def l0 then filter_redefs l0 l
        else Composite id su m a :: filter_redefs l0 l := by
      unfold filter_redefs
      rw [List.filter_cons]
      by_cases i : id ∈ List.map name_composite_def l0
      · rw [if_pos i]; simp [name_composite_def, i]
      · rw [if_neg i]; simp [name_composite_def, i]
    rw [hfilt]
    by_cases i : id ∈ List.map name_composite_def l0
    · rw [if_pos i]
      refine IHl _ _ _ ACD ?_ AGREE0 ?_ UNIQUE'
      · intro id0 co H0
        rw [get_set_spec] at H0
        by_cases e : id0 = id ∧ 0 < id
        · rw [if_pos e] at H0
          cases H0
          obtain ⟨e, hpos⟩ := e
          subst e
          obtain ⟨⟨id', su', m', a'⟩, P, Q⟩ := list_in_map_inv _ _ _ i
          have X : Composite id0 su m a = Composite id' su' m' a' :=
            UNIQUE _ _ Q (List.mem_cons_self ..) (by rw [← P]; rfl)
          cases X
          obtain ⟨co', U, V, W, X⟩ := build_composite_env_charact id0 hpos su m a l0 env0 H Q
          obtain ⟨_, _, f1, f2, f3, _⟩ := composite_of_def_fields EQ
          have : co' = x := by
            apply composite_consistent_unique env2
            · exact composite_consistent_stable env0 env2 AGREE0 co'
                (build_composite_env_consistent _ _ H _ _ U)
            · exact composite_consistent_stable env1 env2 AGREE1 x
                (composite_of_def_consistent _ _ _ _ _ _ EQ)
            · rw [X, f1]
            · rw [V, f2]
            · rw [W, f3]
          subst this
          exact AGREE0 _ _ U
        · rw [if_neg e] at H0
          exact AGREE1 _ _ H0
      · intro id0
        rw [AGREE2 id0]
        by_cases j : id0 ∈ List.map name_composite_def l0
        · rw [if_pos j, if_pos j]
        · rw [if_neg j, if_neg j, get_set_spec, if_neg]
          intro h; rw [h.1] at j; exact j i
    · rw [if_neg i]
      have E2 : (env2 ! id) = none := by rw [AGREE2, if_neg i]; exact E1
      have E3 : composite_of_def env2 id su m a = .OK x :=
        composite_of_def_stable env1 env2 AGREE1 id su m a x E2 EQ
      simp only [add_composite_definitions, E3]
      refine IHl _ _ _ ACD ?_ ?_ ?_ UNIQUE'
      · intro id0 co
        rw [get_set_spec, get_set_spec]
        split
        · exact fun h => h
        · exact AGREE1 id0 co
      · intro id0 co H0
        rw [get_set_spec]
        split
        · rename_i e
          obtain ⟨e, _⟩ := e
          subst e
          rw [AGREE0 _ _ H0] at E2; cases E2
        · exact AGREE0 _ _ H0
      · intro id0
        rw [get_set_spec, get_set_spec]
        by_cases e : id0 = id ∧ 0 < id
        · rw [if_pos e, if_pos e]
          rw [if_neg (by rw [e.1]; exact i)]
        · rw [if_neg e, if_neg e]
          exact AGREE2 id0

def link_add_composite_definitions :
    ∀ l0 env0,
    build_composite_env l0 = .OK env0 →
    ∀ l env1 env1' env2,
    add_composite_definitions env1 l = .OK env1' →
    (∀ id co, (env1 ! id) = some co → (env2 ! id) = some co) →
    (∀ id co, (env0 ! id) = some co → (env2 ! id) = some co) →
    (∀ id, (env2 ! id) =
       if id ∈ List.map name_composite_def l0 then (env0 ! id) else (env1 ! id)) →
    (∀ cd1 cd2, cd1 ∈ l0 → cd2 ∈ l → name_composite_def cd2 = name_composite_def cd1 →
       cd2 = cd1) →
    { env2' : composite_env //
        add_composite_definitions env2 (filter_redefs l0 l) = .OK env2'
      ∧ (∀ id co, (env1' ! id) = some co → (env2' ! id) = some co)
      ∧ (∀ id co, (env0 ! id) = some co → (env2' ! id) = some co) } :=
  fun l0 env0 H l env1 env1' env2 ACD AGREE1 AGREE0 AGREE2 UNIQUE =>
    match h : add_composite_definitions env2 (filter_redefs l0 l) with
    | .OK env2' =>
        ⟨env2', rfl, by
          obtain ⟨e, P, Q, R⟩ :=
            link_add_composite_definitions_ex l0 env0 H l env1 env1' env2 ACD AGREE1 AGREE0
              AGREE2 UNIQUE
          rw [h] at P; cases P
          exact ⟨Q, R⟩⟩
    | .Error _ =>
        False.elim (by
          obtain ⟨e, P, _⟩ :=
            link_add_composite_definitions_ex l0 env0 H l env1 env1' env2 ACD AGREE1 AGREE0
              AGREE2 UNIQUE
          rw [h] at P; cases P)

-- Lean: the existence statement behind `link_build_composite_env` (as above).
private theorem link_build_composite_env_ex :
    ∀ l1 l2 l env1 env2,
    build_composite_env l1 = .OK env1 →
    build_composite_env l2 = .OK env2 →
    link l1 l2 = some l →
    ∃ env,
       build_composite_env l = .OK env
     ∧ (∀ id co, (env1 ! id) = some co → (env ! id) = some co)
     ∧ (∀ id co, (env2 ! id) = some co → (env ! id) = some co) := by
  intro l1 l2 l env1 env2 H H0 H1
  obtain ⟨A, B, _⟩ := link_composite_def_inv _ _ _ H1
  obtain ⟨env, P, Q, R⟩ := link_add_composite_definitions l1 env1 H l2 PTree.empty env2 env1 H0
    (fun id co h => by rw [PTree.gempty] at h; cases h)
    (fun _ _ h => h)
    (by
      intro id
      by_cases i : id ∈ List.map name_composite_def l1
      · rw [if_pos i]
      · rw [if_neg i, PTree.gempty]
        cases E1 : env1 ! id with
        | none => rfl
        | some co =>
          have := build_composite_env_domain env1 l1 id co H E1
          exact absurd (List.mem_map_of_mem (f := name_composite_def) this) i)
    A
  refine ⟨env, ?_, R, Q⟩
  subst B
  unfold build_composite_env
  exact (add_composite_definitions_append _ _ _ _).2 ⟨env1, H, P⟩

def link_build_composite_env :
    ∀ l1 l2 l env1 env2,
    build_composite_env l1 = .OK env1 →
    build_composite_env l2 = .OK env2 →
    link l1 l2 = some l →
    { env : composite_env //
       build_composite_env l = .OK env
     ∧ (∀ id co, (env1 ! id) = some co → (env ! id) = some co)
     ∧ (∀ id co, (env2 ! id) = some co → (env ! id) = some co) } :=
  fun l1 l2 l env1 env2 H H0 H1 =>
    match h : build_composite_env l with
    | .OK env =>
        ⟨env, rfl, by
          obtain ⟨e, P, Q, R⟩ := link_build_composite_env_ex l1 l2 l env1 env2 H H0 H1
          rw [h] at P; cases P
          exact ⟨Q, R⟩⟩
    | .Error _ =>
        False.elim (by
          obtain ⟨e, P, _⟩ := link_build_composite_env_ex l1 l2 l env1 env2 H H0 H1
          rw [h] at P; cases P)

/-! ## Linking function definitions -/

def link_fundef {F : Type} (fd1 fd2 : fundef F) : Option (fundef F) :=
  match fd1, fd2 with
  | Internal _, Internal _ => none
  | External ef1 targs1 tres1 cc1, External ef2 targs2 tres2 cc2 =>
      if decide (ef1 = ef2)
      && decide (targs1 = targs2)
      && decide (tres1 = tres2)
      && decide (cc1 = cc2)
      then some (External ef1 targs1 tres1 cc1)
      else none
  | Internal f, External ef _targs _tres _cc =>
      match ef with | .EF_external _id _sg => some (Internal f) | _ => none
  | External ef _targs _tres _cc, Internal f =>
      match ef with | .EF_external _id _sg => some (Internal f) | _ => none

inductive linkorder_fundef {F : Type} : fundef F → fundef F → Prop where
  | linkorder_fundef_refl {fd} :
      linkorder_fundef fd fd
  | linkorder_fundef_ext_int {f id sg targs tres cc} :
      linkorder_fundef (External (.EF_external id sg) targs tres cc) (Internal f)

instance Linker_fundef (F : Type) : Linker (fundef F) where
  link := link_fundef
  linkorder := linkorder_fundef
  -- Rocq: Next Obligation.
  linkorder_refl := fun _ => .linkorder_fundef_refl
  -- Rocq: Next Obligation.
  linkorder_trans := by
    intro x y z H H0
    cases H with
    | linkorder_fundef_refl => exact H0
    | linkorder_fundef_ext_int => cases H0; exact .linkorder_fundef_ext_int
  -- Rocq: Next Obligation.
  link_linkorder := by
    intro x y z H
    cases x with
    | Internal f1 =>
      cases y with
      | Internal f2 => cases H
      | External e targs tres cc =>
        cases e <;> simp [link_fundef] at H
        subst z; exact ⟨.linkorder_fundef_refl, .linkorder_fundef_ext_int⟩
    | External e targs tres cc =>
      cases y with
      | Internal f2 =>
        cases e <;> simp [link_fundef] at H
        subst z; exact ⟨.linkorder_fundef_ext_int, .linkorder_fundef_refl⟩
      | External e0 targs0 tres0 cc0 =>
        simp only [link_fundef] at H
        split at H
        · rename_i A
          simp only [Bool.and_eq_true, decide_eq_true_eq] at A
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := A
          subst h1 h2 h3 h4
          cases H
          exact ⟨.linkorder_fundef_refl, .linkorder_fundef_refl⟩
        · cases H

theorem link_fundef_either :
    ∀ {F : Type} (f1 f2 f : fundef F), link f1 f2 = some f → f = f1 ∨ f = f2 := by
  intro F f1 f2 f H
  change link_fundef f1 f2 = some f at H
  cases f1 with
  | Internal f1 =>
    cases f2 with
    | Internal f2 => cases H
    | External e targs tres cc =>
      cases e <;> simp [link_fundef] at H
      exact .inl H.symm
  | External e targs tres cc =>
    cases f2 with
    | Internal f2 =>
      cases e <;> simp [link_fundef] at H
      exact .inr H.symm
    | External e0 targs0 tres0 cc0 =>
      simp only [link_fundef] at H
      split at H
      · cases H; exact .inl rfl
      · cases H

-- Rocq: Global Opaque Linker_fundef.

/-! ## Linking programs -/

-- Lean: Rocq's `{ x | opt = Some x } + { opt = None }` (`sumor`) is a `PSum` (constructors
-- `inl`/`inr` for `inleft`/`inright`).
def lift_option {A : Type} (opt : Option A) : PSum { x // opt = some x } (opt = none) :=
  match opt with
  | some a => .inl ⟨a, rfl⟩
  | none => .inr rfl

def link_program {F : Type} (p1 p2 : program F) : Option (program F) :=
  match link (program_of_program p1) (program_of_program p2) with
  | none => none
  | some p =>
      match lift_option (link p1.prog_types p2.prog_types) with
      | .inr _ => none
      | .inl ⟨typs, EQ⟩ =>
          match link_build_composite_env
                   p1.prog_types p2.prog_types typs
                   p1.prog_comp_env p2.prog_comp_env
                   p1.prog_comp_env_eq p2.prog_comp_env_eq EQ with
          | ⟨env, P, _⟩ =>
              some { prog_defs := p.prog_defs,
                     prog_public := p.prog_public,
                     prog_main := p.prog_main,
                     prog_types := typs,
                     prog_comp_env := env,
                     prog_comp_env_eq := P }

-- Lean: the successful case of `link_program`, without its dependent matches (Rocq's proofs
-- below destruct the matches in place).
private theorem link_program_inv {F : Type} {p1 p2 p : program F}
    (H : link_program p1 p2 = some p) :
    ∃ pp typs,
      link (program_of_program p1) (program_of_program p2) = some pp
    ∧ link p1.prog_types p2.prog_types = some typs
    ∧ program_of_program p = pp
    ∧ p.prog_types = typs
    ∧ (∀ id co, (p1.prog_comp_env ! id) = some co → (p.prog_comp_env ! id) = some co)
    ∧ (∀ id co, (p2.prog_comp_env ! id) = some co → (p.prog_comp_env ! id) = some co) := by
  unfold link_program at H
  split at H
  · cases H
  rename_i pp LP
  split at H
  · cases H
  rename_i typs EQ _
  split at H
  rename_i env P QR _
  cases H
  exact ⟨pp, typs, LP, EQ, rfl, rfl, QR.1, QR.2⟩

-- Lean: converse of `link_program_inv`.
private theorem link_program_succeeds {F : Type} {p1 p2 : program F}
    {pp : AST.program (fundef F) type} {typs : List composite_definition} {env : composite_env}
    (LP : link (program_of_program p1) (program_of_program p2) = some pp)
    (LT : link p1.prog_types p2.prog_types = some typs)
    (B : build_composite_env typs = .OK env) :
    link_program p1 p2 =
      some { prog_defs := pp.prog_defs, prog_public := pp.prog_public, prog_main := pp.prog_main,
             prog_types := typs, prog_comp_env := env, prog_comp_env_eq := B } := by
  unfold link_program
  split
  · rename_i h; rw [LP] at h; cases h
  rename_i pp' LP'
  rw [LP] at LP'; cases LP'
  split
  · rename_i h _; rw [LT] at h; cases h
  rename_i typs' EQ _
  rw [LT] at EQ; cases EQ
  split
  rename_i env' P _ _
  rw [B] at P; cases P
  rfl

def linkorder_program {F : Type} (p1 p2 : program F) : Prop :=
     linkorder (program_of_program p1) (program_of_program p2)
  ∧ (∀ id co, (p1.prog_comp_env ! id) = some co → (p2.prog_comp_env ! id) = some co)

instance Linker_program (F : Type) : Linker (program F) where
  link := link_program
  linkorder := linkorder_program
  -- Rocq: Next Obligation.
  linkorder_refl := fun _ => ⟨linkorder_refl _, fun _ _ h => h⟩
  -- Rocq: Next Obligation.
  linkorder_trans := by
    intro x y z H H0
    obtain ⟨H1, H2⟩ := H
    obtain ⟨H3, H4⟩ := H0
    exact ⟨linkorder_trans _ _ _ H1 H3, fun id co h => H4 _ _ (H2 _ _ h)⟩
  -- Rocq: Next Obligation.
  link_linkorder := by
    intro x y z H
    obtain ⟨pp, _, LP, _, hz, _, Q, R⟩ := link_program_inv H
    obtain ⟨L1, L2⟩ := link_linkorder _ _ _ LP
    rw [← hz] at L1 L2
    exact ⟨⟨L1, Q⟩, ⟨L2, R⟩⟩

-- Rocq: Global Opaque Linker_program.

/-! ## Commutation between linking and program transformations -/

section LINK_MATCH_PROGRAM_GEN

variable {F G : Type}
variable (match_fundef : program F → fundef F → fundef G → Prop)

variable (link_match_fundef :
  ∀ ctx1 ctx2 f1 tf1 f2 tf2 f,
  link f1 f2 = some f →
  match_fundef ctx1 f1 tf1 → match_fundef ctx2 f2 tf2 →
  ∃ tf, link tf1 tf2 = some tf ∧ (match_fundef ctx1 f tf ∨ match_fundef ctx2 f tf))

local notation "match_program" p:max tp:max =>
    Linking.match_program_gen match_fundef Eq p (program_of_program p) (program_of_program tp)
  ∧ prog_types tp = prog_types p

include link_match_fundef in
theorem link_match_program_gen :
    ∀ p1 p2 tp1 tp2 p,
    link p1 p2 = some p → match_program p1 tp1 → match_program p2 tp2 →
    ∃ tp, link tp1 tp2 = some tp ∧ match_program p tp := by
  intro p1 p2 tp1 tp2 p L H1 H2
  obtain ⟨M1, T1⟩ := H1
  obtain ⟨M2, T2⟩ := H2
  obtain ⟨LO1, LO2⟩ := link_linkorder _ _ _ L
  -- Rocq: Local Transparent Linker_program.
  obtain ⟨pp, typs, LP, EQ, hp, Tp, _, _⟩ := link_program_inv L
  have A : ∃ tpp,
      link (program_of_program tp1) (program_of_program tp2) = some tpp
    ∧ Linking.match_program_gen match_fundef Eq p pp tpp := by
    refine Linking.link_match_program match_fundef Eq link_match_fundef ?_ p1 p2 p _ _ _ _ _ LP
      M1 M2 LO1 LO2
    -- Rocq: Local Transparent Linker_types.
    intro v1 tv1 v2 tv2 v H H3 H4
    subst H3 H4
    exact ⟨v, H, rfl⟩
  obtain ⟨tpp, TLP, MP⟩ := A
  rw [← T1, ← T2] at EQ
  refine ⟨_, link_program_succeeds TLP EQ (Tp ▸ p.prog_comp_env_eq), ?_, ?_⟩
  · rw [hp]; exact MP
  · exact Tp.symm

end LINK_MATCH_PROGRAM_GEN

section LINK_MATCH_PROGRAM

variable {F G : Type}
variable (match_fundef : fundef F → fundef G → Prop)

variable (link_match_fundef :
  ∀ f1 tf1 f2 tf2 f,
  link f1 f2 = some f →
  match_fundef f1 tf1 → match_fundef f2 tf2 →
  ∃ tf, link tf1 tf2 = some tf ∧ match_fundef f tf)

local notation "match_program" p:max tp:max =>
    Linking.match_program (fun _ctx f tf => match_fundef f tf) Eq
      (program_of_program p) (program_of_program tp)
  ∧ prog_types tp = prog_types p

include link_match_fundef in
theorem link_match_program :
    ∀ p1 p2 tp1 tp2 p,
    link p1 p2 = some p → match_program p1 tp1 → match_program p2 tp2 →
    ∃ tp, link tp1 tp2 = some tp ∧ match_program p tp := by
  intro p1 p2 tp1 tp2 p H H0 H1
  obtain ⟨H0, H2⟩ := H0
  obtain ⟨H1, H3⟩ := H1
  -- Rocq: Local Transparent Linker_program.
  obtain ⟨pp, typs, LP, EQ, hp, Tp, _, _⟩ := link_program_inv H
  have A : ∃ tpp,
      link (program_of_program tp1) (program_of_program tp2) = some tpp
    ∧ Linking.match_program (fun _ctx f tf => match_fundef f tf) Eq pp tpp := by
    refine Linking.link_match_program (fun _ctx f tf => match_fundef f tf) Eq ?_ ?_
      (program_of_program p1) (program_of_program p2) pp _ _ _ _ _ LP H0 H1
      (link_linkorder _ _ _ LP).1 (link_linkorder _ _ _ LP).2
    · intro ctx1 ctx2 f1 tf1 f2 tf2 f H4 H5 H6
      obtain ⟨tf, A, B⟩ := link_match_fundef f1 tf1 f2 tf2 f H4 H5 H6
      exact ⟨tf, A, .inl B⟩
    · -- Rocq: Local Transparent Linker_types.
      intro v1 tv1 v2 tv2 v H4 H5 H6
      subst H5 H6
      exact ⟨v, H4, rfl⟩
  obtain ⟨tpp, TLP, MP⟩ := A
  rw [← H2, ← H3] at EQ
  refine ⟨_, link_program_succeeds TLP EQ (Tp ▸ p.prog_comp_env_eq), ?_, ?_⟩
  · rw [hp]; exact MP
  · exact Tp.symm

end LINK_MATCH_PROGRAM

end CompCert.Ctypes

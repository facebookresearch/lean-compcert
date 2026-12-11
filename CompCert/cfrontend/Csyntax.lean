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
import CompCert.cfrontend.Ctypes
import CompCert.cfrontend.Cop
import CompCert.lean.support.MirrorAlias

-- Lean port of CompCert 3.17 cfrontend/Csyntax.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Csyntax

/-! Abstract syntax for the Compcert C language -/

-- Rocq: Require Import Coqlib Maps Integers Floats Errors.
-- Rocq: Require Import AST Linking Values.
-- Rocq: Require Import Ctypes Cop.
-- (Lean: AST is not opened: its constructors `Internal`, `External` clash with Ctypes'.)
open CompCert.Coqlib CompCert.Maps CompCert.Integers CompCert.Floats CompCert.Errors
  CompCert.Linking CompCert.Values CompCert.Ctypes CompCert.Cop

/-! ## Expressions -/

mutual

/-- Compcert C expressions are almost identical to those of C.
  The only omission is string literals.  Some operators are treated
  as derived forms: array indexing, pre-increment, pre-decrement, and
  the `&&` and `||` operators.  All expressions are annotated with
  their types. -/
inductive expr : Type where
  | Eval (v : Values.val) (ty : type)                                  -- constant
  | Evar (x : AST.ident) (ty : type)                                -- variable
  | Efield (l : expr) (f : AST.ident) (ty : type)
                               -- access to a member of a struct or union
  | Evalof (l : expr) (ty : type)              -- l-value used as a r-value
  | Ederef (r : expr) (ty : type)        -- pointer dereference (unary `*`)
  | Eaddrof (l : expr) (ty : type)            -- address-of operators (`&`)
  | Eunop (op : Cop.unary_operation) (r : expr) (ty : type)
                                            -- unary arithmetic operation
  | Ebinop (op : Cop.binary_operation) (r1 r2 : expr) (ty : type)
                                           -- binary arithmetic operation
  | Ecast (r : expr) (ty : type)                        -- type cast `(ty)r`
  | Eseqand (r1 r2 : expr) (ty : type)       -- sequential "and" `r1 && r2`
  | Eseqor (r1 r2 : expr) (ty : type)        -- sequential "or" `r1 || r2`
  | Econdition (r1 r2 r3 : expr) (ty : type)  -- conditional `r1 ? r2 : r3`
  | Esizeof (ty' : type) (ty : type)                      -- size of a type
  | Ealignof (ty' : type) (ty : type)        -- natural alignment of a type
  | Eassign (l : expr) (r : expr) (ty : type)          -- assignment `l = r`
  | Eassignop (op : Cop.binary_operation) (l : expr) (r : expr) (tyres ty : type)
                                  -- assignment with arithmetic `l op= r`
  | Epostincr (id : Cop.incr_or_decr) (l : expr) (ty : type)
                         -- post-increment `l++` and post-decrement `l--`
  | Ecomma (r1 r2 : expr) (ty : type)       -- sequence expression `r1, r2`
  | Ecall (r1 : expr) (rargs : exprlist) (ty : type)
                                             -- function call `r1(rargs)`
  | Ebuiltin (ef : AST.external_function) (tyargs : List type) (rargs : exprlist) (ty : type)
                                                 -- builtin function call
  | Eloc (b : Values.block) (ofs : Ptrofs) (bf : bitfield) (ty : type)
                       -- memory location, result of evaluating a l-value
  | Eparen (r : expr) (tycast : type) (ty : type)   -- marked subexpression

inductive exprlist : Type where
  | Enil
  | Econs (r1 : expr) (rl : exprlist)

end

export expr (Eval Evar Efield Evalof Ederef Eaddrof Eunop Ebinop Ecast Eseqand Eseqor
  Econdition Esizeof Ealignof Eassign Eassignop Epostincr Ecomma Ecall Ebuiltin Eloc Eparen)
export exprlist (Enil Econs)

-- Lean: default values (for `partial` functions and `panic!` in the executable code).
instance : Inhabited expr := ⟨Eval .Vundef Tvoid⟩
instance : Inhabited exprlist := ⟨Enil⟩

/-- Expressions are implicitly classified into l-values and r-values,
ranged over by `l` and `r`, respectively, in the grammar above.

L-values are those expressions that can occur to the left of an assignment.
They denote memory locations.  (Indeed, the reduction semantics for
expression reduces them to `Eloc b ofs` expressions.)  L-values are
variables (`Evar`), pointer dereferences (`Ederef`), field accesses (`Efield`).
R-values are all other expressions.  They denote values, and the reduction
semantics reduces them to `Eval v` expressions.

A l-value can be used in a r-value context, but this use must be marked
explicitly with the `Evalof` operator, which is not materialized in the
concrete syntax of C but denotes a read from the location corresponding to
the l-value `l` argument of `Evalof l`.

The grammar above contains some forms that cannot appear in source terms
but appear during reduction.  These forms are:
- `Eval v` where `v` is a pointer or `Vundef`.  (`Eval` of an integer or
  float value can occur in a source term and represents a numeric literal.)
- `Eloc b ofs`, which appears during reduction of l-values.
- `Eparen r tycast ty`, which appears during reduction of conditionals
  `r1 ? r2 : r3` as well as sequential `and' / `or'.

Some C expressions are derived forms.  Array access `r1[r2]` is expressed
as `*(r1 + r2)`. -/

def Eindex (r1 r2 : expr) (ty : type) :=
  Ederef (Ebinop .Oadd r1 r2 (Tpointer ty noattr)) ty

/-- Pre-increment `++l` and pre-decrement `--l` are expressed as
    `l += 1` and `l -= 1`, respectively. -/

def Epreincr (id : Cop.incr_or_decr) (l : expr) (ty : type) :=
  Eassignop (match id with | .Incr => .Oadd | .Decr => .Osub)
            l (Eval (.Vint Int.one) type_int32s) (typeconv ty) ty

/-- Selection is a conditional expression that always evaluates both arms
  and can be implemented by "conditional move" instructions.
  It is expressed as an invocation of a builtin function. -/

def Eselection (r1 r2 r3 : expr) (ty : type) :=
  let t := AST.inj_type (typ_of_type ty)
  let sg := AST.signature.mk' [.Xint, t, t] t
  Ebuiltin (.EF_builtin "__builtin_sel" sg)
           (type_bool :: ty :: ty :: [])
           (Econs r1 (Econs r2 (Econs r3 Enil)))
           ty

/-- Extract the type part of a type-annotated expression. -/

def typeof (a : expr) : type :=
  match a with
  | Eloc _ _ _ ty => ty
  | Evar _ ty => ty
  | Ederef _ ty => ty
  | Efield _ _ ty => ty
  | Eval _ ty => ty
  | Evalof _ ty => ty
  | Eaddrof _ ty => ty
  | Eunop _ _ ty => ty
  | Ebinop _ _ _ ty => ty
  | Ecast _ ty => ty
  | Econdition _ _ _ ty => ty
  | Eseqand _ _ ty => ty
  | Eseqor _ _ ty => ty
  | Esizeof _ ty => ty
  | Ealignof _ ty => ty
  | Eassign _ _ ty => ty
  | Eassignop _ _ _ _ ty => ty
  | Epostincr _ _ ty => ty
  | Ecomma _ _ ty => ty
  | Ecall _ _ ty => ty
  | Ebuiltin _ _ _ ty => ty
  | Eparen _ _ ty => ty

/-! ## Statements -/

/-- Compcert C statements are very much like those of C and include:
- empty statement `Sskip`
- evaluation of an expression for its side-effects `Sdo r`
- conditional `if (...) { ... } else { ... }`
- the three loops `while(...) { ... }` and `do { ... } while (...)`
  and `for(..., ..., ...) { ... }`
- the `switch` construct
- `break`, `continue`, `return` (with and without argument)
- `goto` and labeled statements.

Only structured forms of `switch` are supported; moreover,
the `default` case must occur last.  Blocks and block-scoped declarations
are not supported. -/

abbrev label := AST.ident

mutual

inductive statement : Type where
  | Sskip : statement                   -- do nothing
  | Sdo : expr → statement            -- evaluate expression for side effects
  | Ssequence : statement → statement → statement  -- sequence
  | Sifthenelse : expr  → statement → statement → statement -- conditional
  | Swhile : expr → statement → statement   -- `while` loop
  | Sdowhile : expr → statement → statement -- `do` loop
  | Sfor : statement → expr → statement → statement → statement -- `for` loop
  | Sbreak : statement                      -- `break` statement
  | Scontinue : statement                   -- `continue` statement
  | Sreturn : Option expr → statement     -- `return` statement
  | Sswitch : expr → labeled_statements → statement  -- `switch` statement
  | Slabel : label → statement → statement
  | Sgoto : label → statement

inductive labeled_statements : Type where            -- cases of a `switch`
  | LSnil : labeled_statements
  | LScons : Option Int → statement → labeled_statements → labeled_statements
                      -- `None` is `default`, `Some x` is `case x`

end

export statement (Sskip Sdo Ssequence Sifthenelse Swhile Sdowhile Sfor Sbreak Scontinue Sreturn
  Sswitch Slabel Sgoto)
export labeled_statements (LSnil LScons)

-- Lean: default values (for `partial` functions and `panic!` in the executable code).
instance : Inhabited statement := ⟨Sskip⟩
instance : Inhabited labeled_statements := ⟨LSnil⟩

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
  fn_body : statement
  deriving Inhabited

export function (fn_return fn_callconv fn_params fn_vars fn_body)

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

/-! ## Programs and compilation units -/

/-- As defined in module `Ctypes`, a program, or compilation unit, is
  composed of:
- a list of definitions of functions and global variables;
- the names of functions and global variables that are public (not static);
- the name of the function that acts as entry point ("main" function).
- a list of definitions for structure and union names
- the corresponding composite environment
- a proof that this environment is consistent with the definitions. -/

abbrev program := Ctypes.program function

end CompCert.Csyntax

/-! Lean: kept name aliases for the dot notation on `expr` (used by the interpreter and
Cstrategy; ADAPTATIONS.md §2.5). -/
namespace CompCert
namespace Csyntax.expr
mirror_alias Eindex => Csyntax.Eindex
mirror_alias Epreincr => Csyntax.Epreincr
mirror_alias Eselection => Csyntax.Eselection
mirror_alias typeof => Csyntax.typeof
end Csyntax.expr
end CompCert

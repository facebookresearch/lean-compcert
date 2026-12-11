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
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.common.Smallstep
import CompCert.common.Switch
import CompCert.common.Globalenvs
import CompCert.backend.Registers
import CompCert.lean.support.ExtSpecTraceProps

-- Lean port of CompCert 3.17 backend/Cminor.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Cminor

/-! Abstract syntax and semantics for the Cminor language. -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import Maps.
-- Rocq: Require Import AST.
-- Rocq: Require Import Integers.
-- Rocq: Require Import Floats.
-- Rocq: Require Import Events.
-- Rocq: Require Import Values.
-- Rocq: Require Import Memory.
-- Rocq: Require Import Globalenvs.
-- Rocq: Require Import Smallstep.
-- Rocq: Require Import Switch.
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Integers CompCert.Floats CompCert.Events
  CompCert.Values CompCert.Globalenvs CompCert.Smallstep CompCert.Switch

/-! # Abstract syntax -/

/-! Cminor is a low-level imperative language structured in expressions,
  statements, functions and programs.  We first define the constants
  and operators that occur within expressions. -/

inductive constant : Type where
  | Ointconst : I32 → constant     -- integer constant
  | Ofloatconst : CFloat → constant -- double-precision floating-point constant
  | Osingleconst : CFloat32 → constant -- single-precision floating-point constant
  | Olongconst : I64 → constant  -- long integer constant
  | Oaddrsymbol : AST.ident → Ptrofs → constant -- address of the symbol plus the offset
  | Oaddrstack : Ptrofs → constant   -- stack pointer plus the given offset
  deriving Inhabited

export constant (Ointconst Ofloatconst Osingleconst Olongconst Oaddrsymbol Oaddrstack)

inductive unary_operation : Type where
  | Ocast8unsigned : unary_operation        -- 8-bit zero extension
  | Ocast8signed : unary_operation          -- 8-bit sign extension
  | Ocast16unsigned : unary_operation       -- 16-bit zero extension
  | Ocast16signed : unary_operation         -- 16-bit sign extension
  | Onegint : unary_operation               -- integer opposite
  | Onotint : unary_operation               -- bitwise complement
  | Onegf : unary_operation                 -- float64 opposite
  | Oabsf : unary_operation                 -- float64 absolute value
  | Onegfs : unary_operation                -- float32 opposite
  | Oabsfs : unary_operation                -- float32 absolute value
  | Osingleoffloat : unary_operation        -- float truncation to float32
  | Ofloatofsingle : unary_operation        -- float extension to float64
  | Ointoffloat : unary_operation           -- signed integer to float64
  | Ointuoffloat : unary_operation          -- unsigned integer to float64
  | Ofloatofint : unary_operation           -- float64 to signed integer
  | Ofloatofintu : unary_operation          -- float64 to unsigned integer
  | Ointofsingle : unary_operation          -- signed integer to float32
  | Ointuofsingle : unary_operation         -- unsigned integer to float32
  | Osingleofint : unary_operation          -- float32 to signed integer
  | Osingleofintu : unary_operation         -- float32 to unsigned integer
  | Onegl : unary_operation                 -- long integer opposite
  | Onotl : unary_operation                 -- long bitwise complement
  | Ointoflong : unary_operation            -- long to int
  | Olongofint : unary_operation            -- signed int to long
  | Olongofintu : unary_operation           -- unsigned int to long
  | Olongoffloat : unary_operation          -- float64 to signed long
  | Olonguoffloat : unary_operation         -- float64 to unsigned long
  | Ofloatoflong : unary_operation          -- signed long to float64
  | Ofloatoflongu : unary_operation         -- unsigned long to float64
  | Olongofsingle : unary_operation         -- float32 to signed long
  | Olonguofsingle : unary_operation        -- float32 to unsigned long
  | Osingleoflong : unary_operation         -- signed long to float32
  | Osingleoflongu : unary_operation        -- unsigned long to float32
  deriving Repr, DecidableEq, Inhabited

inductive binary_operation : Type where
  | Oadd : binary_operation                 -- integer addition
  | Osub : binary_operation                 -- integer subtraction
  | Omul : binary_operation                 -- integer multiplication
  | Odiv : binary_operation                 -- integer signed division
  | Odivu : binary_operation                -- integer unsigned division
  | Omod : binary_operation                 -- integer signed modulus
  | Omodu : binary_operation                -- integer unsigned modulus
  | Oand : binary_operation                 -- integer bitwise ``and''
  | Oor : binary_operation                  -- integer bitwise ``or''
  | Oxor : binary_operation                 -- integer bitwise ``xor''
  | Oshl : binary_operation                 -- integer left shift
  | Oshr : binary_operation                 -- integer right signed shift
  | Oshru : binary_operation                -- integer right unsigned shift
  | Oaddf : binary_operation                -- float64 addition
  | Osubf : binary_operation                -- float64 subtraction
  | Omulf : binary_operation                -- float64 multiplication
  | Odivf : binary_operation                -- float64 division
  | Oaddfs : binary_operation               -- float32 addition
  | Osubfs : binary_operation               -- float32 subtraction
  | Omulfs : binary_operation               -- float32 multiplication
  | Odivfs : binary_operation               -- float32 division
  | Oaddl : binary_operation                -- long addition
  | Osubl : binary_operation                -- long subtraction
  | Omull : binary_operation                -- long multiplication
  | Odivl : binary_operation                -- long signed division
  | Odivlu : binary_operation               -- long unsigned division
  | Omodl : binary_operation                -- long signed modulus
  | Omodlu : binary_operation               -- long unsigned modulus
  | Oandl : binary_operation                -- long bitwise ``and''
  | Oorl : binary_operation                 -- long bitwise ``or''
  | Oxorl : binary_operation                -- long bitwise ``xor''
  | Oshll : binary_operation                -- long left shift
  | Oshrl : binary_operation                -- long right signed shift
  | Oshrlu : binary_operation               -- long right unsigned shift
  | Ocmp : Comparison → binary_operation   -- integer signed comparison
  | Ocmpu : Comparison → binary_operation  -- integer unsigned comparison
  | Ocmpf : Comparison → binary_operation  -- float64 comparison
  | Ocmpfs : Comparison → binary_operation -- float32 comparison
  | Ocmpl : Comparison → binary_operation  -- long signed comparison
  | Ocmplu : Comparison → binary_operation -- long unsigned comparison
  deriving Repr, DecidableEq, Inhabited

/-- Expressions include reading local variables, constants,
  arithmetic operations, and memory loads. -/
inductive expr : Type where
  | Evar : AST.ident → expr
  | Econst : constant → expr
  | Eunop : unary_operation → expr → expr
  | Ebinop : binary_operation → expr → expr → expr
  | Eload : AST.memory_chunk → expr → expr
  deriving Inhabited

export expr (Evar Econst Eunop Ebinop Eload)

/-! Statements include expression evaluation, assignment to local variables,
  memory stores, function calls, an if/then/else conditional, infinite
  loops, blocks and early block exits, and early function returns.
  `Sexit n` terminates prematurely the execution of the `n+1`
  enclosing `Sblock` statements. -/

abbrev label := AST.ident

inductive stmt : Type where
  | Sskip : stmt
  | Sassign : AST.ident → expr → stmt
  | Sstore : AST.memory_chunk → expr → expr → stmt
  | Scall : Option AST.ident → AST.signature → expr → List expr → stmt
  | Stailcall : AST.signature → expr → List expr → stmt
  | Sbuiltin : Option AST.ident → AST.external_function → List expr → stmt
  | Sseq : stmt → stmt → stmt
  | Sifthenelse : expr → stmt → stmt → stmt
  | Sloop : stmt → stmt
  | Sblock : stmt → stmt
  | Sexit : Nat → stmt
  | Sswitch : Bool → expr → List (Int × Nat) → Nat → stmt
  | Sreturn : Option expr → stmt
  | Slabel : label → stmt → stmt
  | Sgoto : label → stmt
  deriving Inhabited

export stmt (Sskip Sassign Sstore Scall Stailcall Sbuiltin Sseq Sifthenelse Sloop Sblock Sexit
  Sswitch Sreturn Slabel Sgoto)

/-- Functions are composed of a signature, a list of parameter names,
  a list of local variables, and a  statement representing
  the function body.  Each function can allocate a memory block of
  size `fn_stackspace` on entrance.  This block will be deallocated
  automatically before the function returns.  Pointers into this block
  can be taken with the `Oaddrstack` operator. -/
structure function : Type where
  mkfunction ::
  fn_sig : AST.signature
  fn_params : List AST.ident
  fn_vars : List AST.ident
  fn_stackspace : Int
  fn_body : stmt
  deriving Inhabited

export function (fn_sig fn_params fn_vars fn_stackspace fn_body)

abbrev fundef := AST.fundef function
abbrev program := AST.program fundef Unit

def funsig (fd : fundef) :=
  match fd with
  | .Internal f => fn_sig f
  | .External ef => (AST.ef_sig ef)

/-! # Operational semantics (small-step) -/

/-! Two kinds of evaluation environments are involved:
- `genv`: global environments, define symbols and functions;
- `env`: local environments, map local variables to values.
-/

abbrev genv := Genv.t fundef Unit
abbrev env := PTree val

/-! The following functions build the initial local environment at
  function entry, binding parameters to the provided arguments and
  initializing local variables to `Vundef`. -/

def set_params (vl : List val) (il : List AST.ident) : env :=
  match il, vl with
  | i1 :: il, v1 :: vl => PTree.set i1 v1 (set_params vl il)
  | i1 :: il, [] => PTree.set i1 .Vundef (set_params [] il)
  | _, _ => PTree.empty

def set_locals (il : List AST.ident) (e : env) : env :=
  match il with
  | [] => e
  | i1 :: il => PTree.set i1 .Vundef (set_locals il e)

def set_optvar (optid : Option AST.ident) (v : val) (e : env) : env :=
  match optid with
  | none => e
  | some id => PTree.set id v e

/-- Continuations -/
inductive cont : Type where
  | Kstop : cont                         -- stop program execution
  | Kseq : stmt → cont → cont          -- execute stmt, then cont
  | Kblock : cont → cont                -- exit a block, then do cont
  | Kcall : Option AST.ident → function → val → env → cont → cont
                                        -- return to caller
  deriving Inhabited

export cont (Kstop Kseq Kblock Kcall)

/-- States -/
inductive state : Type where
  | State :                      -- Execution within a function
      (f : function) →              -- currently executing function
      (s : stmt) →                  -- statement under consideration
      (k : cont) →                  -- its continuation -- what to do next
      (sp : val) →                  -- current stack pointer
      (e : env) →                   -- current local environment
      (m : Mem.mem) →                   -- current memory state
      state
  | Callstate :                  -- Invocation of a function
      (f : fundef) →                -- function to invoke
      (args : List val) →           -- arguments provided by caller
      (k : cont) →                  -- what to do next
      (m : Mem.mem) →                   -- memory state
      state
  | Returnstate :                -- Return from a function
      (v : val) →                   -- Return value
      (k : cont) →                  -- what to do next
      (m : Mem.mem) →                   -- memory state
      state
  deriving Inhabited

section RELSEM

-- Lean: the port's external-call specification `S` (Rocq's axiomatized `external_call`) comes
-- first, before Rocq's section variable `ge` (`step S ge`, as RTL, ADAPTATIONS BD2).
variable (S : ExtSpec)

variable (ge : genv)

/-- Evaluation of constants and operator applications.
    `None` is returned when the computation is undefined, e.g.
    if arguments are of the wrong types, or in case of an integer division
    by zero. -/
def eval_constant (sp : val) (cst : constant) : Option val :=
  match cst with
  | Ointconst n => some (.Vint n)
  | Ofloatconst n => some (.Vfloat n)
  | Osingleconst n => some (.Vsingle n)
  | Olongconst n => some (.Vlong n)
  | Oaddrsymbol s ofs => some (Genv.symbol_address ge s ofs)
  | Oaddrstack ofs => some (Val.offset_ptr sp ofs)

def eval_unop (op : unary_operation) (arg : val) : Option val :=
  match op with
  | .Ocast8unsigned => some (Val.zero_ext 8 arg)
  | .Ocast8signed => some (Val.sign_ext 8 arg)
  | .Ocast16unsigned => some (Val.zero_ext 16 arg)
  | .Ocast16signed => some (Val.sign_ext 16 arg)
  | .Onegint => some (Val.negint arg)
  | .Onotint => some (Val.notint arg)
  | .Onegf => some (Val.negf arg)
  | .Oabsf => some (Val.absf arg)
  | .Onegfs => some (Val.negfs arg)
  | .Oabsfs => some (Val.absfs arg)
  | .Osingleoffloat => some (Val.singleoffloat arg)
  | .Ofloatofsingle => some (Val.floatofsingle arg)
  | .Ointoffloat => Val.intoffloat arg
  | .Ointuoffloat => Val.intuoffloat arg
  | .Ofloatofint => Val.floatofint arg
  | .Ofloatofintu => Val.floatofintu arg
  | .Ointofsingle => Val.intofsingle arg
  | .Ointuofsingle => Val.intuofsingle arg
  | .Osingleofint => Val.singleofint arg
  | .Osingleofintu => Val.singleofintu arg
  | .Onegl => some (Val.negl arg)
  | .Onotl => some (Val.notl arg)
  | .Ointoflong => some (Val.loword arg)
  | .Olongofint => some (Val.longofint arg)
  | .Olongofintu => some (Val.longofintu arg)
  | .Olongoffloat => Val.longoffloat arg
  | .Olonguoffloat => Val.longuoffloat arg
  | .Ofloatoflong => Val.floatoflong arg
  | .Ofloatoflongu => Val.floatoflongu arg
  | .Olongofsingle => Val.longofsingle arg
  | .Olonguofsingle => Val.longuofsingle arg
  | .Osingleoflong => Val.singleoflong arg
  | .Osingleoflongu => Val.singleoflongu arg

def eval_binop
            (op : binary_operation) (arg1 arg2 : val) (m : Mem.mem) : Option val :=
  match op with
  | .Oadd => some (Val.add arg1 arg2)
  | .Osub => some (Val.sub arg1 arg2)
  | .Omul => some (Val.mul arg1 arg2)
  | .Odiv => Val.divs arg1 arg2
  | .Odivu => Val.divu arg1 arg2
  | .Omod => Val.mods arg1 arg2
  | .Omodu => Val.modu arg1 arg2
  | .Oand => some (Val.and arg1 arg2)
  | .Oor => some (Val.or arg1 arg2)
  | .Oxor => some (Val.xor arg1 arg2)
  | .Oshl => some (Val.shl arg1 arg2)
  | .Oshr => some (Val.shr arg1 arg2)
  | .Oshru => some (Val.shru arg1 arg2)
  | .Oaddf => some (Val.addf arg1 arg2)
  | .Osubf => some (Val.subf arg1 arg2)
  | .Omulf => some (Val.mulf arg1 arg2)
  | .Odivf => some (Val.divf arg1 arg2)
  | .Oaddfs => some (Val.addfs arg1 arg2)
  | .Osubfs => some (Val.subfs arg1 arg2)
  | .Omulfs => some (Val.mulfs arg1 arg2)
  | .Odivfs => some (Val.divfs arg1 arg2)
  | .Oaddl => some (Val.addl arg1 arg2)
  | .Osubl => some (Val.subl arg1 arg2)
  | .Omull => some (Val.mull arg1 arg2)
  | .Odivl => Val.divls arg1 arg2
  | .Odivlu => Val.divlu arg1 arg2
  | .Omodl => Val.modls arg1 arg2
  | .Omodlu => Val.modlu arg1 arg2
  | .Oandl => some (Val.andl arg1 arg2)
  | .Oorl => some (Val.orl arg1 arg2)
  | .Oxorl => some (Val.xorl arg1 arg2)
  | .Oshll => some (Val.shll arg1 arg2)
  | .Oshrl => some (Val.shrl arg1 arg2)
  | .Oshrlu => some (Val.shrlu arg1 arg2)
  | .Ocmp c => some (Val.cmp c arg1 arg2)
  | .Ocmpu c => some (Val.cmpu (Mem.valid_pointer m) c arg1 arg2)
  | .Ocmpf c => some (Val.cmpf c arg1 arg2)
  | .Ocmpfs c => some (Val.cmpfs c arg1 arg2)
  | .Ocmpl c => Val.cmpl c arg1 arg2
  | .Ocmplu c => Val.cmplu (Mem.valid_pointer m) c arg1 arg2

/-! Evaluation of an expression: `eval_expr ge sp e m a v`
  states that expression `a` evaluates to value `v`.
  `ge` is the global environment, `e` the local environment,
  and `m` the current memory state.  They are unchanged during evaluation.
  `sp` is the pointer to the memory block allocated for this function
  (stack frame).
-/

section EVAL_EXPR

variable (sp : val)
variable (e : env)
variable (m : Mem.mem)

inductive eval_expr : expr → val → Prop where
  | eval_Evar : ∀ id v,
      PTree.get id e = some v →
      eval_expr (Evar id) v
  | eval_Econst : ∀ cst v,
      eval_constant ge sp cst = some v →
      eval_expr (Econst cst) v
  | eval_Eunop : ∀ op a1 v1 v,
      eval_expr a1 v1 →
      eval_unop op v1 = some v →
      eval_expr (Eunop op a1) v
  | eval_Ebinop : ∀ op a1 a2 v1 v2 v,
      eval_expr a1 v1 →
      eval_expr a2 v2 →
      eval_binop op v1 v2 m = some v →
      eval_expr (Ebinop op a1 a2) v
  | eval_Eload : ∀ chunk addr vaddr v,
      eval_expr addr vaddr →
      Mem.loadv chunk m vaddr = some v →
      eval_expr (Eload chunk addr) v

inductive eval_exprlist : List expr → List val → Prop where
  | eval_Enil :
      eval_exprlist [] []
  | eval_Econs : ∀ a1 al v1 vl,
      eval_expr ge sp e m a1 v1 → eval_exprlist al vl →
      eval_exprlist (a1 :: al) (v1 :: vl)

end EVAL_EXPR

/-- Pop continuation until a call or stop -/
def call_cont (k : cont) : cont :=
  match k with
  | Kseq _s k => call_cont k
  | Kblock k => call_cont k
  | _ => k

def is_call_cont (k : cont) : Prop :=
  match k with
  | Kstop => True
  | Kcall _ _ _ _ _ => True
  | _ => False

/-- Find the statement and manufacture the continuation
  corresponding to a label -/
def find_label (lbl : label) (s : stmt) (k : cont) : Option (stmt × cont) :=
  match s with
  | Sseq s1 s2 =>
      match find_label lbl s1 (Kseq s2 k) with
      | some sk => some sk
      | none => find_label lbl s2 k
  | Sifthenelse _a s1 s2 =>
      match find_label lbl s1 k with
      | some sk => some sk
      | none => find_label lbl s2 k
  | Sloop s1 =>
      find_label lbl s1 (Kseq (Sloop s1) k)
  | Sblock s1 =>
      find_label lbl s1 (Kblock k)
  | Slabel lbl' s' =>
      if lbl = lbl' then some (s', k) else find_label lbl s' k
  | _ => none

-- Lean: the binders of the constructors are explicit (the port's proofs pass them positionally),
-- in Rocq's order (ADAPTATIONS BD2).
/-- One step of execution -/
inductive step : state → Events.trace → state → Prop where

  | step_skip_seq : ∀ f s k sp e m,
      step (.State f Sskip (Kseq s k) sp e m)
        Events.E0 (.State f s k sp e m)
  | step_skip_block : ∀ f k sp e m,
      step (.State f Sskip (Kblock k) sp e m)
        Events.E0 (.State f Sskip k sp e m)
  | step_skip_call : ∀ f k sp e m m',
      is_call_cont k →
      Mem.free m sp 0 f.fn_stackspace = some m' →
      step (.State f Sskip k (.Vptr sp Ptrofs.zero) e m)
        Events.E0 (.Returnstate .Vundef k m')

  | step_assign : ∀ f id a k sp e m v,
      eval_expr ge sp e m a v →
      step (.State f (Sassign id a) k sp e m)
        Events.E0 (.State f Sskip k sp (PTree.set id v e) m)

  | step_store : ∀ f chunk addr a k sp e m vaddr v m',
      eval_expr ge sp e m addr vaddr →
      eval_expr ge sp e m a v →
      Mem.storev chunk m vaddr v = some m' →
      step (.State f (Sstore chunk addr a) k sp e m)
        Events.E0 (.State f Sskip k sp e m')

  | step_call : ∀ f optid sig a bl k sp e m vf vargs fd,
      eval_expr ge sp e m a vf →
      eval_exprlist ge sp e m bl vargs →
      Genv.find_funct ge vf = some fd →
      funsig fd = sig →
      step (.State f (Scall optid sig a bl) k sp e m)
        Events.E0 (.Callstate fd vargs (Kcall optid f sp e k) m)

  | step_tailcall : ∀ f sig a bl k sp e m vf vargs fd m',
      eval_expr ge (.Vptr sp Ptrofs.zero) e m a vf →
      eval_exprlist ge (.Vptr sp Ptrofs.zero) e m bl vargs →
      Genv.find_funct ge vf = some fd →
      funsig fd = sig →
      Mem.free m sp 0 f.fn_stackspace = some m' →
      step (.State f (Stailcall sig a bl) k (.Vptr sp Ptrofs.zero) e m)
        Events.E0 (.Callstate fd vargs (call_cont k) m')

  | step_builtin : ∀ f optid ef bl k sp e m vargs t vres m',
      eval_exprlist ge sp e m bl vargs →
      Events.external_call S ef ge vargs m t vres m' →
      step (.State f (Sbuiltin optid ef bl) k sp e m)
         t (.State f Sskip k sp (set_optvar optid vres e) m')

  | step_seq : ∀ f s1 s2 k sp e m,
      step (.State f (Sseq s1 s2) k sp e m)
        Events.E0 (.State f s1 (Kseq s2 k) sp e m)

  | step_ifthenelse : ∀ f a s1 s2 k sp e m v b,
      eval_expr ge sp e m a v →
      Val.bool_of_val v b →
      step (.State f (Sifthenelse a s1 s2) k sp e m)
        Events.E0 (.State f (if b then s1 else s2) k sp e m)

  | step_loop : ∀ f s k sp e m,
      step (.State f (Sloop s) k sp e m)
        Events.E0 (.State f s (Kseq (Sloop s) k) sp e m)

  | step_block : ∀ f s k sp e m,
      step (.State f (Sblock s) k sp e m)
        Events.E0 (.State f s (Kblock k) sp e m)

  | step_exit_seq : ∀ f n s k sp e m,
      step (.State f (Sexit n) (Kseq s k) sp e m)
        Events.E0 (.State f (Sexit n) k sp e m)
  | step_exit_block_0 : ∀ f k sp e m,
      step (.State f (Sexit 0) (Kblock k) sp e m)
        Events.E0 (.State f Sskip k sp e m)
  | step_exit_block_S : ∀ f n k sp e m,
      step (.State f (Sexit (n + 1)) (Kblock k) sp e m)
        Events.E0 (.State f (Sexit n) k sp e m)

  | step_switch : ∀ f islong a cases default k sp e m v n,
      eval_expr ge sp e m a v →
      switch_argument islong v n →
      step (.State f (Sswitch islong a cases default) k sp e m)
        Events.E0 (.State f (Sexit (switch_target n default cases)) k sp e m)

  | step_return_0 : ∀ f k sp e m m',
      Mem.free m sp 0 f.fn_stackspace = some m' →
      step (.State f (Sreturn none) k (.Vptr sp Ptrofs.zero) e m)
        Events.E0 (.Returnstate .Vundef (call_cont k) m')
  | step_return_1 : ∀ f a k sp e m v m',
      eval_expr ge (.Vptr sp Ptrofs.zero) e m a v →
      Mem.free m sp 0 f.fn_stackspace = some m' →
      step (.State f (Sreturn (some a)) k (.Vptr sp Ptrofs.zero) e m)
        Events.E0 (.Returnstate v (call_cont k) m')

  | step_label : ∀ f lbl s k sp e m,
      step (.State f (Slabel lbl s) k sp e m)
        Events.E0 (.State f s k sp e m)

  | step_goto : ∀ f lbl k sp e m s' k',
      find_label lbl f.fn_body (call_cont k) = some (s', k') →
      step (.State f (Sgoto lbl) k sp e m)
        Events.E0 (.State f s' k' sp e m)

  | step_internal_function : ∀ f vargs k m m' sp e,
      Val.has_argtype_list vargs f.fn_sig.sig_args →
      Mem.alloc m 0 f.fn_stackspace = (m', sp) →
      set_locals f.fn_vars (set_params vargs f.fn_params) = e →
      step (.Callstate (.Internal f) vargs k m)
        Events.E0 (.State f f.fn_body k (.Vptr sp Ptrofs.zero) e m')
  | step_external_function : ∀ ef vargs k m t vres m',
      Events.external_call S ef ge vargs m t vres m' →
      step (.Callstate (.External ef) vargs k m)
         t (.Returnstate vres k m')

  | step_return : ∀ v optid f sp e k m,
      step (.Returnstate v (Kcall optid f sp e k) m)
        Events.E0 (.State f Sskip k sp (set_optvar optid v e) m)

end RELSEM

/-- Execution of whole programs are described as sequences of transitions
  from an initial state to a final state.  An initial state is a `Callstate`
  corresponding to the invocation of the ``main'' function of the program
  without arguments and with an empty continuation. -/
inductive initial_state (p : program) : state → Prop where
  -- Lean: Rocq's `let ge := Genv.globalenv p in` is unfolded.
  | initial_state_intro : ∀ b f m0,
      Genv.init_mem p = some m0 →
      Genv.find_symbol (Genv.globalenv p) p.prog_main = some b →
      Genv.find_funct_ptr (Genv.globalenv p) b = some f →
      funsig f = AST.signature_main →
      initial_state p (.Callstate f [] Kstop m0)

/-- A final state is a `Returnstate` with an empty continuation. -/
inductive final_state : state → I32 → Prop where
  | final_state_intro : ∀ r m,
      final_state (.Returnstate (.Vint r) Kstop m) r

/-- The corresponding small-step semantics. -/
-- Lean: the port's `Smallstep.Semantics` takes the external-call specification `S` first.
def semantics (S : ExtSpec) (p : program) : Smallstep.semantics :=
  Smallstep.Semantics (step S) (initial_state p) final_state (Genv.globalenv p)

-- Lean: the trace-length half of `semantics_receptive` (and the `sd_traces` field of
-- `semantics_determinate`).
private theorem semanticsSingleEvents (S : ExtSpec) (hSingle : S.SingleEvents)
    (p : program) : Smallstep.single_events (semantics S p) := by
  intro state trace state' hstep
  cases hstep <;> try { simp [Events.E0] }
  all_goals exact Events.external_call_trace_length_props _ hSingle _ _ _ _ _ _ _ ‹Events.external_call S _ _ _ _ _ _ _›

/-- This semantics is receptive to changes in events. -/
-- Lean: the properties of `S` are hypotheses (Rocq: `external_call_receptive` and
-- `external_call_trace_length` are axioms of `external_call`).
theorem semantics_receptive (S : ExtSpec) (hExternal : S.ReceptiveDeterminate)
    (hSingle : S.SingleEvents) :
  ∀ (p : program), receptive (semantics S p) := by
  intro p
  refine ⟨?_, semanticsSingleEvents S hSingle p⟩
  intro s t1 s1 t2 h hmatch
  change step S (Genv.globalenv p) s t1 s1 at h
  change Events.match_traces (Genv.to_senv (Genv.globalenv p)) t1 t2 at hmatch
  show ∃ s2, step S (Genv.globalenv p) s t2 s2
  have hwf : Senv.Wf (Genv.to_senv (Genv.globalenv p)) := Genv.globalenv_to_senv_wf p
  have H0 : t1 = Events.E0 → ∃ s2, step S (Genv.globalenv p) s t2 s2 := by
    intro ht; subst ht; cases hmatch; exact ⟨s1, h⟩
  cases h with
  | step_builtin f optid ef bl k sp e m vargs t vres m' h1 h2 =>
      obtain ⟨vres2, m2, EC2⟩ :=
        Events.external_call_receptive_props _ hExternal ef _ vargs m t1 vres m' t2 hwf h2 hmatch
      exact ⟨_, .step_builtin f optid ef bl k sp e m vargs t2 vres2 m2 h1 EC2⟩
  | step_external_function ef vargs k m t vres m' h1 =>
      obtain ⟨vres2, m2, EC2⟩ :=
        Events.external_call_receptive_props _ hExternal ef _ vargs m t1 vres m' t2 hwf h1 hmatch
      exact ⟨_, .step_external_function ef vargs k m t2 vres2 m2 EC2⟩
  | _ => exact H0 rfl

/-! This semantics is determinate. -/

theorem eval_expr_determ :
  ∀ ge sp e m a v, eval_expr ge sp e m a v →
  ∀ v', eval_expr ge sp e m a v' → v' = v := by
  intro ge sp e m a v h
  induction h <;> intro v' h' <;> cases h' <;> grind

theorem eval_exprlist_determ :
  ∀ ge sp e m al vl, eval_exprlist ge sp e m al vl →
  ∀ vl', eval_exprlist ge sp e m al vl' → vl' = vl := by
  intro ge sp e m al vl h
  induction h with
  | eval_Enil => intro vl' h'; cases h'; rfl
  | eval_Econs a1 al v1 vl h1 _ ih =>
      intro vl' h'
      cases h' with
      | eval_Econs _ _ v1' vl' h1' h2' =>
          rw [eval_expr_determ _ _ _ _ _ _ h1 _ h1', ih _ h2']

-- Rocq: Ltac Determ := ...

-- Lean: the determinism facts in the form used by `grind` below.
private theorem eval_expr_determ' {ge sp e m a v1 v2} (h1 : eval_expr ge sp e m a v1)
    (h2 : eval_expr ge sp e m a v2) : v1 = v2 := (eval_expr_determ _ _ _ _ _ _ h1 _ h2).symm

private theorem eval_exprlist_determ' {ge sp e m al vl1 vl2} (h1 : eval_exprlist ge sp e m al vl1)
    (h2 : eval_exprlist ge sp e m al vl2) : vl1 = vl2 :=
  (eval_exprlist_determ _ _ _ _ _ _ h1 _ h2).symm

private theorem bool_of_val_determ' {v b1 b2} (h1 : Val.bool_of_val v b1)
    (h2 : Val.bool_of_val v b2) : b1 = b2 := by
  cases h1; cases h2; rfl

private theorem switch_argument_determ' {islong v n1 n2} (h1 : switch_argument islong v n1)
    (h2 : switch_argument islong v n2) : n1 = n2 := by
  cases h1 <;> cases h2 <;> rfl

-- Lean: Rocq's `Determ` tactic and the case analysis of `semantics_determinate`, on one step.
set_option maxHeartbeats 2000000 in
private theorem step_determ {S : ExtSpec} {ge : genv}
    (hExternal : ExternalCallDetermAt S (Genv.to_senv ge))
    {s : state} {t1 t2 : Events.trace} {s1 s2 : state}
    (h1 : step S ge s t1 s1) (h2 : step S ge s t2 s2) :
    Events.match_traces (Genv.to_senv ge) t1 t2 ∧ (t1 = t2 → s1 = s2) := by
  unfold ExternalCallDetermAt at hExternal
  cases h1 <;> cases h2 <;>
    simp_all [is_call_cont, MatchTraces.e0] <;>
    grind [eval_expr_determ', eval_exprlist_determ', bool_of_val_determ', switch_argument_determ']

theorem semantics_determinate (S : ExtSpec) (hExternal : S.ReceptiveDeterminate)
    (hSingle : S.SingleEvents) :
  ∀ (p : program), determinate (semantics S p) := by
  intro p
  refine ⟨?_, semanticsSingleEvents S hSingle p, ?_, ?_, ?_⟩
  · intro s t1 s1 t2 s2 h1 h2
    exact step_determ (hExternal.determAt (Genv.globalenv_to_senv_wf p)) h1 h2
  · intro s1 s2 h1 h2
    cases h1; cases h2
    grind
  · intro s r h t s' hs
    cases h; cases hs
  · intro s r1 r2 h1 h2
    cases h1; cases h2; rfl

/-! # Alternate operational semantics (big-step) -/

/-! We now define another semantics for Cminor without `goto` that follows
  the ``big-step'' style of semantics, also known as natural semantics.
  In this style, just like expressions evaluate to values,
  statements evaluate to``outcomes'' indicating how execution should
  proceed afterwards. -/

inductive outcome : Type where
  | Out_normal : outcome                -- continue in sequence
  | Out_exit : Nat → outcome           -- terminate `n+1` enclosing blocks
  | Out_return : Option val → outcome  -- return immediately to caller
  | Out_tailcall_return : val → outcome -- already returned to caller via a tailcall

export outcome (Out_normal Out_exit Out_return Out_tailcall_return)

def outcome_block (out : outcome) : outcome :=
  match out with
  | Out_exit 0 => Out_normal
  | Out_exit (n + 1) => Out_exit n
  | out => out

/-
Definition outcome_result_value
    (out: outcome) (retsig: rettype) (vres: val) : Prop :=
  match out with
  | Out_normal => vres = Vundef
  | Out_return None => vres = Vundef
  | Out_return (Some v) => retsig <> Tvoid /\ vres = v
  | Out_tailcall_return v => vres = v
  | _ => False
  end.
-/

def outcome_result_value
    (out : outcome) (vres : val) : Prop :=
  match out with
  | Out_normal => vres = .Vundef
  | Out_return none => vres = .Vundef
  | Out_return (some v) => vres = v
  | Out_tailcall_return v => vres = v
  | _ => False

def outcome_free_mem
    (out : outcome) (m : Mem.mem) (sp : block) (sz : Int) (m' : Mem.mem) :=
  match out with
  | Out_tailcall_return _ => m' = m
  | _ => Mem.free m sp 0 sz = some m'

section NATURALSEM

-- Lean: the external-call specification `S` first, as in RELSEM.
variable (S : ExtSpec)

variable (ge : genv)

mutual

/-- Evaluation of a function invocation: `eval_funcall ge m f args t m' res`
  means that the function `f`, applied to the arguments `args` in
  memory state `m`, returns the value `res` in modified memory state `m'`.
  `t` is the trace of observable events generated during the invocation.
-/
inductive eval_funcall :
        Mem.mem → fundef → List val → Events.trace →
        Mem.mem → val → Prop where
  | eval_funcall_internal :
      ∀ m f vargs m1 sp e t e2 m2 out vres m3,
      list_forall2 Val.has_argtype vargs f.fn_sig.sig_args →
      Mem.alloc m 0 f.fn_stackspace = (m1, sp) →
      set_locals f.fn_vars (set_params vargs f.fn_params) = e →
      exec_stmt f (.Vptr sp Ptrofs.zero) e m1 f.fn_body t e2 m2 out →
      outcome_result_value out vres →
      outcome_free_mem out m2 sp f.fn_stackspace m3 →
      eval_funcall m (.Internal f) vargs t m3 vres
  | eval_funcall_external :
      ∀ ef m args t res m',
      Events.external_call S ef ge args m t res m' →
      eval_funcall m (.External ef) args t m' res

/-- Execution of a statement: `exec_stmt ge f sp e m s t e' m' out`
  means that statement `s` executes with outcome `out`.
  `e` is the initial environment and `m` is the initial memory state.
  `e'` is the final environment, reflecting variable assignments performed
  by `s`.  `m'` is the final memory state, reflecting memory stores
  performed by `s`.  `t` is the trace of I/O events performed during
  the execution.  The other parameters are as in `eval_expr`. -/
inductive exec_stmt :
         function → val →
         env → Mem.mem → stmt → Events.trace →
         env → Mem.mem → outcome → Prop where
  | exec_Sskip :
      ∀ f sp e m,
      exec_stmt f sp e m Sskip Events.E0 e m Out_normal
  | exec_Sassign :
      ∀ f sp e m id a v,
      eval_expr ge sp e m a v →
      exec_stmt f sp e m (Sassign id a) Events.E0 (PTree.set id v e) m Out_normal
  | exec_Sstore :
      ∀ f sp e m chunk addr a vaddr v m',
      eval_expr ge sp e m addr vaddr →
      eval_expr ge sp e m a v →
      Mem.storev chunk m vaddr v = some m' →
      exec_stmt f sp e m (Sstore chunk addr a) Events.E0 e m' Out_normal
  | exec_Scall :
      ∀ f sp e m optid sig a bl vf vargs fd t m' vres e',
      eval_expr ge sp e m a vf →
      eval_exprlist ge sp e m bl vargs →
      Genv.find_funct ge vf = some fd →
      funsig fd = sig →
      eval_funcall m fd vargs t m' vres →
      e' = set_optvar optid vres e →
      exec_stmt f sp e m (Scall optid sig a bl) t e' m' Out_normal
  | exec_Sbuiltin :
      ∀ f sp e m optid ef bl t m' vargs vres e',
      eval_exprlist ge sp e m bl vargs →
      Events.external_call S ef ge vargs m t vres m' →
      e' = set_optvar optid vres e →
      exec_stmt f sp e m (Sbuiltin optid ef bl) t e' m' Out_normal
  | exec_Sifthenelse :
      ∀ f sp e m a s1 s2 v b t e' m' out,
      eval_expr ge sp e m a v →
      Val.bool_of_val v b →
      exec_stmt f sp e m (if b then s1 else s2) t e' m' out →
      exec_stmt f sp e m (Sifthenelse a s1 s2) t e' m' out
  | exec_Sseq_continue :
      ∀ f sp e m t s1 t1 e1 m1 s2 t2 e2 m2 out,
      exec_stmt f sp e m s1 t1 e1 m1 Out_normal →
      exec_stmt f sp e1 m1 s2 t2 e2 m2 out →
      t = t1 ** t2 →
      exec_stmt f sp e m (Sseq s1 s2) t e2 m2 out
  | exec_Sseq_stop :
      ∀ f sp e m t s1 s2 e1 m1 out,
      exec_stmt f sp e m s1 t e1 m1 out →
      out ≠ Out_normal →
      exec_stmt f sp e m (Sseq s1 s2) t e1 m1 out
  | exec_Sloop_loop :
      ∀ f sp e m s t t1 e1 m1 t2 e2 m2 out,
      exec_stmt f sp e m s t1 e1 m1 Out_normal →
      exec_stmt f sp e1 m1 (Sloop s) t2 e2 m2 out →
      t = t1 ** t2 →
      exec_stmt f sp e m (Sloop s) t e2 m2 out
  | exec_Sloop_stop :
      ∀ f sp e m t s e1 m1 out,
      exec_stmt f sp e m s t e1 m1 out →
      out ≠ Out_normal →
      exec_stmt f sp e m (Sloop s) t e1 m1 out
  | exec_Sblock :
      ∀ f sp e m s t e1 m1 out,
      exec_stmt f sp e m s t e1 m1 out →
      exec_stmt f sp e m (Sblock s) t e1 m1 (outcome_block out)
  | exec_Sexit :
      ∀ f sp e m n,
      exec_stmt f sp e m (Sexit n) Events.E0 e m (Out_exit n)
  | exec_Sswitch :
      ∀ f sp e m islong a cases default v n,
      eval_expr ge sp e m a v →
      switch_argument islong v n →
      exec_stmt f sp e m (Sswitch islong a cases default)
                Events.E0 e m (Out_exit (switch_target n default cases))
  | exec_Sreturn_none :
      ∀ f sp e m,
      exec_stmt f sp e m (Sreturn none) Events.E0 e m (Out_return none)
  | exec_Sreturn_some :
      ∀ f sp e m a v,
      eval_expr ge sp e m a v →
      exec_stmt f sp e m (Sreturn (some a)) Events.E0 e m (Out_return (some v))
  | exec_Stailcall :
      ∀ f sp e m sig a bl vf vargs fd t m' m'' vres,
      eval_expr ge (.Vptr sp Ptrofs.zero) e m a vf →
      eval_exprlist ge (.Vptr sp Ptrofs.zero) e m bl vargs →
      Genv.find_funct ge vf = some fd →
      funsig fd = sig →
      Mem.free m sp 0 f.fn_stackspace = some m' →
      eval_funcall m' fd vargs t m'' vres →
      exec_stmt f (.Vptr sp Ptrofs.zero) e m (Stailcall sig a bl) t e m'' (Out_tailcall_return vres)

end

-- Rocq: Scheme eval_funcall_ind2 := Minimality for eval_funcall Sort Prop
--         with exec_stmt_ind2 := Minimality for exec_stmt Sort Prop.
-- Rocq: Combined Scheme eval_funcall_exec_stmt_ind2
--         from eval_funcall_ind2, exec_stmt_ind2.
-- Lean: the mutual recursors `eval_funcall.rec`/`exec_stmt.rec` that Lean generates (and mutual
-- structural recursion) play their role (EXCEPTIONS.md).

/-! Coinductive semantics for divergence.
  `evalinf_funcall ge m f args t`
  means that the function `f` diverges when applied to the arguments `args` in
  memory state `m`.  The infinite trace `t` is the trace of
  observable events generated during the invocation.
-/

-- Lean: Rocq's mutual `CoInductive evalinf_funcall ... with execinf_stmt ...` is the greatest fixed
-- point of one monotone predicate transformer over the sum of their argument tuples (CONVENTIONS
-- §4, lean/support/Coinduction.lean), with a constructor-like lemma per Rocq constructor.
private inductive inf_arg : Type where
  | I_funcall : Mem.mem → fundef → List val → Events.traceinf → inf_arg
  | I_stmt : function → val → env → Mem.mem → stmt → Events.traceinf → inf_arg

-- Lean: generating function of `evalinf_funcall`/`execinf_stmt` (one case per Rocq constructor).
private inductive evalinf_F (X : inf_arg → Prop) : inf_arg → Prop where
  | evalinf_funcall_internal :
      ∀ m f vargs m1 sp e t,
      list_forall2 Val.has_argtype vargs f.fn_sig.sig_args →
      Mem.alloc m 0 f.fn_stackspace = (m1, sp) →
      set_locals f.fn_vars (set_params vargs f.fn_params) = e →
      X (.I_stmt f (.Vptr sp Ptrofs.zero) e m1 f.fn_body t) →
      evalinf_F X (.I_funcall m (.Internal f) vargs t)
  | execinf_Scall :
      ∀ f sp e m optid sig a bl vf vargs fd t,
      eval_expr ge sp e m a vf →
      eval_exprlist ge sp e m bl vargs →
      Genv.find_funct ge vf = some fd →
      funsig fd = sig →
      X (.I_funcall m fd vargs t) →
      evalinf_F X (.I_stmt f sp e m (Scall optid sig a bl) t)
  | execinf_Sifthenelse :
      ∀ f sp e m a s1 s2 v b t,
      eval_expr ge sp e m a v →
      Val.bool_of_val v b →
      X (.I_stmt f sp e m (if b then s1 else s2) t) →
      evalinf_F X (.I_stmt f sp e m (Sifthenelse a s1 s2) t)
  | execinf_Sseq_1 :
      ∀ f sp e m t s1 s2,
      X (.I_stmt f sp e m s1 t) →
      evalinf_F X (.I_stmt f sp e m (Sseq s1 s2) t)
  | execinf_Sseq_2 :
      ∀ f sp e m t s1 t1 e1 m1 s2 t2,
      exec_stmt S ge f sp e m s1 t1 e1 m1 Out_normal →
      X (.I_stmt f sp e1 m1 s2 t2) →
      t = t1 *** t2 →
      evalinf_F X (.I_stmt f sp e m (Sseq s1 s2) t)
  | execinf_Sloop_body :
      ∀ f sp e m s t,
      X (.I_stmt f sp e m s t) →
      evalinf_F X (.I_stmt f sp e m (Sloop s) t)
  | execinf_Sloop_loop :
      ∀ f sp e m s t t1 e1 m1 t2,
      exec_stmt S ge f sp e m s t1 e1 m1 Out_normal →
      X (.I_stmt f sp e1 m1 (Sloop s) t2) →
      t = t1 *** t2 →
      evalinf_F X (.I_stmt f sp e m (Sloop s) t)
  | execinf_Sblock :
      ∀ f sp e m s t,
      X (.I_stmt f sp e m s t) →
      evalinf_F X (.I_stmt f sp e m (Sblock s) t)
  | execinf_Stailcall :
      ∀ f sp e m sig a bl vf vargs fd m' t,
      eval_expr ge (.Vptr sp Ptrofs.zero) e m a vf →
      eval_exprlist ge (.Vptr sp Ptrofs.zero) e m bl vargs →
      Genv.find_funct ge vf = some fd →
      funsig fd = sig →
      Mem.free m sp 0 f.fn_stackspace = some m' →
      X (.I_funcall m' fd vargs t) →
      evalinf_F X (.I_stmt f (.Vptr sp Ptrofs.zero) e m (Stailcall sig a bl) t)

private theorem evalinf_F_mono : MonotonePred (evalinf_F S ge) := by
  intro P Q hpq x h
  cases h with
  | evalinf_funcall_internal m f vargs m1 sp e t h1 h2 h3 h4 =>
      exact .evalinf_funcall_internal m f vargs m1 sp e t h1 h2 h3 (hpq _ h4)
  | execinf_Scall f sp e m optid sig a bl vf vargs fd t h1 h2 h3 h4 h5 =>
      exact .execinf_Scall f sp e m optid sig a bl vf vargs fd t h1 h2 h3 h4 (hpq _ h5)
  | execinf_Sifthenelse f sp e m a s1 s2 v b t h1 h2 h3 =>
      exact .execinf_Sifthenelse f sp e m a s1 s2 v b t h1 h2 (hpq _ h3)
  | execinf_Sseq_1 f sp e m t s1 s2 h1 =>
      exact .execinf_Sseq_1 f sp e m t s1 s2 (hpq _ h1)
  | execinf_Sseq_2 f sp e m t s1 t1 e1 m1 s2 t2 h1 h2 h3 =>
      exact .execinf_Sseq_2 f sp e m t s1 t1 e1 m1 s2 t2 h1 (hpq _ h2) h3
  | execinf_Sloop_body f sp e m s t h1 =>
      exact .execinf_Sloop_body f sp e m s t (hpq _ h1)
  | execinf_Sloop_loop f sp e m s t t1 e1 m1 t2 h1 h2 h3 =>
      exact .execinf_Sloop_loop f sp e m s t t1 e1 m1 t2 h1 (hpq _ h2) h3
  | execinf_Sblock f sp e m s t h1 =>
      exact .execinf_Sblock f sp e m s t (hpq _ h1)
  | execinf_Stailcall f sp e m sig a bl vf vargs fd m' t h1 h2 h3 h4 h5 h6 =>
      exact .execinf_Stailcall f sp e m sig a bl vf vargs fd m' t h1 h2 h3 h4 h5 (hpq _ h6)

def evalinf_funcall (m : Mem.mem) (fd : fundef) (args : List val) (t : Events.traceinf) : Prop :=
  GreatestFixedPoint (evalinf_F S ge) (.I_funcall m fd args t)

theorem evalinf_funcall_internal :
      ∀ m f vargs m1 sp e t,
      list_forall2 Val.has_argtype vargs f.fn_sig.sig_args →
      Mem.alloc m 0 f.fn_stackspace = (m1, sp) →
      set_locals f.fn_vars (set_params vargs f.fn_params) = e →
      -- Lean: `execinf_stmt S ge f (Vptr sp Ptrofs.zero) e m1 f.fn_body t`, defined below.
      GreatestFixedPoint (evalinf_F S ge) (.I_stmt f (.Vptr sp Ptrofs.zero) e m1 f.fn_body t) →
      evalinf_funcall S ge m (.Internal f) vargs t := by
  intro m f vargs m1 sp e t h1 h2 h3 h4
  exact GreatestFixedPoint.fold (evalinf_F_mono S ge)
    (.evalinf_funcall_internal m f vargs m1 sp e t h1 h2 h3 h4)

/-- `execinf_stmt ge sp e m s t` means that statement `s` diverges.
  `e` is the initial environment, `m` is the initial memory state,
  and `t` the trace of observable events performed during the execution. -/
def execinf_stmt (f : function) (sp : val) (e : env) (m : Mem.mem) (s : stmt) (t : Events.traceinf) : Prop :=
  GreatestFixedPoint (evalinf_F S ge) (.I_stmt f sp e m s t)

theorem execinf_Scall :
      ∀ f sp e m optid sig a bl vf vargs fd t,
      eval_expr ge sp e m a vf →
      eval_exprlist ge sp e m bl vargs →
      Genv.find_funct ge vf = some fd →
      funsig fd = sig →
      evalinf_funcall S ge m fd vargs t →
      execinf_stmt S ge f sp e m (Scall optid sig a bl) t := by
  intro f sp e m optid sig a bl vf vargs fd t h1 h2 h3 h4 h5
  exact GreatestFixedPoint.fold (evalinf_F_mono S ge)
    (.execinf_Scall f sp e m optid sig a bl vf vargs fd t h1 h2 h3 h4 h5)

theorem execinf_Sifthenelse :
      ∀ f sp e m a s1 s2 v b t,
      eval_expr ge sp e m a v →
      Val.bool_of_val v b →
      execinf_stmt S ge f sp e m (if b then s1 else s2) t →
      execinf_stmt S ge f sp e m (Sifthenelse a s1 s2) t := by
  intro f sp e m a s1 s2 v b t h1 h2 h3
  exact GreatestFixedPoint.fold (evalinf_F_mono S ge)
    (.execinf_Sifthenelse f sp e m a s1 s2 v b t h1 h2 h3)

theorem execinf_Sseq_1 :
      ∀ f sp e m t s1 s2,
      execinf_stmt S ge f sp e m s1 t →
      execinf_stmt S ge f sp e m (Sseq s1 s2) t := by
  intro f sp e m t s1 s2 h1
  exact GreatestFixedPoint.fold (evalinf_F_mono S ge) (.execinf_Sseq_1 f sp e m t s1 s2 h1)

theorem execinf_Sseq_2 :
      ∀ f sp e m t s1 t1 e1 m1 s2 t2,
      exec_stmt S ge f sp e m s1 t1 e1 m1 Out_normal →
      execinf_stmt S ge f sp e1 m1 s2 t2 →
      t = t1 *** t2 →
      execinf_stmt S ge f sp e m (Sseq s1 s2) t := by
  intro f sp e m t s1 t1 e1 m1 s2 t2 h1 h2 h3
  exact GreatestFixedPoint.fold (evalinf_F_mono S ge)
    (.execinf_Sseq_2 f sp e m t s1 t1 e1 m1 s2 t2 h1 h2 h3)

theorem execinf_Sloop_body :
      ∀ f sp e m s t,
      execinf_stmt S ge f sp e m s t →
      execinf_stmt S ge f sp e m (Sloop s) t := by
  intro f sp e m s t h1
  exact GreatestFixedPoint.fold (evalinf_F_mono S ge) (.execinf_Sloop_body f sp e m s t h1)

theorem execinf_Sloop_loop :
      ∀ f sp e m s t t1 e1 m1 t2,
      exec_stmt S ge f sp e m s t1 e1 m1 Out_normal →
      execinf_stmt S ge f sp e1 m1 (Sloop s) t2 →
      t = t1 *** t2 →
      execinf_stmt S ge f sp e m (Sloop s) t := by
  intro f sp e m s t t1 e1 m1 t2 h1 h2 h3
  exact GreatestFixedPoint.fold (evalinf_F_mono S ge)
    (.execinf_Sloop_loop f sp e m s t t1 e1 m1 t2 h1 h2 h3)

theorem execinf_Sblock :
      ∀ f sp e m s t,
      execinf_stmt S ge f sp e m s t →
      execinf_stmt S ge f sp e m (Sblock s) t := by
  intro f sp e m s t h1
  exact GreatestFixedPoint.fold (evalinf_F_mono S ge) (.execinf_Sblock f sp e m s t h1)

theorem execinf_Stailcall :
      ∀ f sp e m sig a bl vf vargs fd m' t,
      eval_expr ge (.Vptr sp Ptrofs.zero) e m a vf →
      eval_exprlist ge (.Vptr sp Ptrofs.zero) e m bl vargs →
      Genv.find_funct ge vf = some fd →
      funsig fd = sig →
      Mem.free m sp 0 f.fn_stackspace = some m' →
      evalinf_funcall S ge m' fd vargs t →
      execinf_stmt S ge f (.Vptr sp Ptrofs.zero) e m (Stailcall sig a bl) t := by
  intro f sp e m sig a bl vf vargs fd m' t h1 h2 h3 h4 h5 h6
  exact GreatestFixedPoint.fold (evalinf_F_mono S ge)
    (.execinf_Stailcall f sp e m sig a bl vf vargs fd m' t h1 h2 h3 h4 h5 h6)

end NATURALSEM

/-- Big-step execution of a whole program -/
inductive bigstep_program_terminates (S : ExtSpec) (p : program) : Events.trace → I32 → Prop where
  -- Lean: Rocq's `let ge := Genv.globalenv p in` is unfolded.
  | bigstep_program_terminates_intro :
      ∀ b f m0 t m r,
      Genv.init_mem p = some m0 →
      Genv.find_symbol (Genv.globalenv p) p.prog_main = some b →
      Genv.find_funct_ptr (Genv.globalenv p) b = some f →
      funsig f = AST.signature_main →
      eval_funcall S (Genv.globalenv p) m0 f [] t m (.Vint r) →
      bigstep_program_terminates S p t r

inductive bigstep_program_diverges (S : ExtSpec) (p : program) : Events.traceinf → Prop where
  -- Lean: Rocq's `let ge := Genv.globalenv p in` is unfolded.
  | bigstep_program_diverges_intro :
      ∀ b f m0 t,
      Genv.init_mem p = some m0 →
      Genv.find_symbol (Genv.globalenv p) p.prog_main = some b →
      Genv.find_funct_ptr (Genv.globalenv p) b = some f →
      funsig f = AST.signature_main →
      evalinf_funcall S (Genv.globalenv p) m0 f [] t →
      bigstep_program_diverges S p t

def bigstep_semantics (S : ExtSpec) (p : program) :=
  Smallstep.bigstep_semantics.Bigstep_semantics (bigstep_program_terminates S p) (bigstep_program_diverges S p)

/-! ## Correctness of the big-step semantics with respect to the transition semantics -/

section BIGSTEP_TO_TRANSITION

variable (prog : program)
local notation "ge" => Genv.globalenv prog

-- Lean: the external-call specification, a Lean-only section variable (CONVENTIONS P9).
variable (S : ExtSpec)

inductive outcome_state_match
        (sp : val) (e : env) (m : Mem.mem) (f : function) (k : cont) :
        outcome → state → Prop where
  | osm_normal :
      outcome_state_match sp e m f k
                          Out_normal
                          (.State f Sskip k sp e m)
  | osm_exit : ∀ n,
      outcome_state_match sp e m f k
                          (Out_exit n)
                          (.State f (Sexit n) k sp e m)
  | osm_return_none : ∀ k',
      call_cont k' = call_cont k →
      outcome_state_match sp e m f k
                          (Out_return none)
                          (.State f (Sreturn none) k' sp e m)
  | osm_return_some : ∀ k' a v,
      call_cont k' = call_cont k →
      eval_expr ge sp e m a v →
      outcome_state_match sp e m f k
                          (Out_return (some v))
                          (.State f (Sreturn (some a)) k' sp e m)
  | osm_tail : ∀ v,
      outcome_state_match sp e m f k
                          (Out_tailcall_return v)
                          (.Returnstate v (call_cont k) m)

theorem is_call_cont_call_cont :
  ∀ k, is_call_cont (call_cont k) := by
  intro k
  induction k <;> simp_all [call_cont, is_call_cont]

theorem call_cont_is_call_cont :
  ∀ k, is_call_cont k → call_cont k = k := by
  intro k h
  cases k <;> simp_all [call_cont, is_call_cont]

-- Lean: the two halves of `eval_funcall_exec_stmt_steps`, by mutual structural recursion on the
-- derivations (Rocq: `eval_funcall_exec_stmt_ind2`).
mutual

private theorem eval_funcall_steps_aux :
   ∀ {m fd args t m' res},
   eval_funcall S ge m fd args t m' res →
   ∀ k,
   is_call_cont k →
   star (step S) ge (.Callstate fd args k m)
              t (.Returnstate res k m')
  | _, _, _, _, _, _, .eval_funcall_internal m f vargs m1 sp e t e2 m2 out vres m3
      h1 h2 h3 h4 h5 h6, k, hk => by
    obtain ⟨S1, A, B⟩ := exec_stmt_steps_aux h4 k
    have hck : call_cont k = k := call_cont_is_call_cont k hk
    refine star_left _ _ _ _ _ _ _
      (step.step_internal_function f vargs k m m1 sp e h1 h2 h3)
      ?_ rfl
    refine star_trans _ _ _ _ A Events.E0 _ _ ?_ (by simp [Events.E0])
    cases B with
    | osm_normal =>
        subst h5
        exact star_one _ _ _ _ (step.step_skip_call f k sp e2 m2 m3 hk h6)
    | osm_exit n => exact absurd h5 id
    | osm_return_none k' hk' =>
        subst h5
        rw [← hck, ← hk']
        exact star_one _ _ _ _ (step.step_return_0 f k' sp e2 m2 m3 h6)
    | osm_return_some k' a v hk' hv =>
        subst h5
        rw [← hck, ← hk']
        exact star_one _ _ _ _ (step.step_return_1 f a k' sp e2 m2 _ m3 hv h6)
    | osm_tail v =>
        simp only [outcome_result_value] at h5
        simp only [outcome_free_mem] at h6
        subst h5 h6
        rw [hck]
        exact star_refl _
  | _, _, _, _, _, _, .eval_funcall_external ef m args t res m' h1, k, _ =>
    star_one _ _ _ _ (step.step_external_function ef args k m t res m' h1)

private theorem exec_stmt_steps_aux :
   ∀ {f sp e m s t e' m' out},
   exec_stmt S ge f sp e m s t e' m' out →
   ∀ k,
   ∃ S',
   star (step S) ge (.State f s k sp e m) t S'
   ∧ outcome_state_match prog sp e' m' f k out S'
  | _, _, _, _, _, _, _, _, _, .exec_Sskip f sp e m, k =>
    ⟨_, star_refl _, .osm_normal⟩
  | _, _, _, _, _, _, _, _, _, .exec_Sassign f sp e m id a v h1, k =>
    ⟨_, star_one _ _ _ _ (step.step_assign f id a k sp e m v h1), .osm_normal⟩
  | _, _, _, _, _, _, _, _, _, .exec_Sstore f sp e m chunk addr a vaddr v m' h1 h2 h3, k =>
    ⟨_, star_one _ _ _ _ (step.step_store f chunk addr a k sp e m vaddr v m' h1 h2 h3),
      .osm_normal⟩
  | _, _, _, _, _, _, _, _, _,
    .exec_Scall f sp e m optid sig a bl vf vargs fd t m' vres e' h1 h2 h3 h4 h5 h6, k => by
    subst h6
    refine ⟨_, ?_, .osm_normal⟩
    refine star_left _ _ _ _ _ _ _
      (step.step_call f optid sig a bl k sp e m vf vargs fd h1 h2 h3 h4) ?_ rfl
    exact star_right _ _ _ _ _ _ _ (eval_funcall_steps_aux h5 _ trivial)
      (step.step_return vres optid f sp e k m') (by simp [Events.E0])
  | _, _, _, _, _, _, _, _, _,
    .exec_Sbuiltin f sp e m optid ef bl t m' vargs vres e' h1 h2 h3, k => by
    subst h3
    exact ⟨_, star_one _ _ _ _ (step.step_builtin f optid ef bl k sp e m vargs t vres m' h1 h2),
      .osm_normal⟩
  | _, _, _, _, _, _, _, _, _,
    .exec_Sifthenelse f sp e m a s1 s2 v b t e' m' out h1 h2 h3, k => by
    obtain ⟨S1, A, B⟩ := exec_stmt_steps_aux h3 k
    exact ⟨S1, star_left _ _ _ _ _ _ _
      (step.step_ifthenelse f a s1 s2 k sp e m v b h1 h2) A (by simp [Events.E0]), B⟩
  | _, _, _, _, _, _, _, _, _,
    .exec_Sseq_continue f sp e m t s1 t1 e1 m1 s2 t2 e2 m2 out h1 h2 h3, k => by
    obtain ⟨S1, A1, B1⟩ := exec_stmt_steps_aux h1 (Kseq s2 k)
    obtain ⟨S2, A2, B2⟩ := exec_stmt_steps_aux h2 k
    cases B1
    refine ⟨S2, ?_, B2⟩
    subst h3
    refine star_left _ _ _ _ _ _ _ (step.step_seq f s1 s2 k sp e m) ?_ rfl
    refine star_trans _ _ _ _ A1 _ _ _ ?_ rfl
    exact star_left _ _ _ _ _ _ _ (step.step_skip_seq f s2 k sp e1 m1) A2 (by simp [Events.E0])
  | _, _, _, _, _, _, _, _, _, .exec_Sseq_stop f sp e m t s1 s2 e1 m1 out h1 h2, k => by
    obtain ⟨S1, A1, B1⟩ := exec_stmt_steps_aux h1 (Kseq s2 k)
    have A1' := star_left _ _ _ _ _ _ t (step.step_seq f s1 s2 k sp e m) A1 (by simp [Events.E0])
    cases B1 with
    | osm_normal => exact absurd rfl h2
    | osm_exit n =>
        exact ⟨_, star_right _ _ _ _ _ _ _ A1' (step.step_exit_seq f n s2 k sp e1 m1)
          (by simp [Events.E0]), .osm_exit n⟩
    | osm_return_none k' hk' => exact ⟨_, A1', .osm_return_none k' (by simpa [call_cont] using hk')⟩
    | osm_return_some k' a v hk' hv =>
        exact ⟨_, A1', .osm_return_some k' a v (by simpa [call_cont] using hk') hv⟩
    | osm_tail v => exact ⟨_, A1', by simpa [call_cont] using
        (outcome_state_match.osm_tail (prog := prog) (sp := sp) (e := e1) (m := m1) (f := f)
          (k := k) v)⟩
  | _, _, _, _, _, _, _, _, _,
    .exec_Sloop_loop f sp e m s t t1 e1 m1 t2 e2 m2 out h1 h2 h3, k => by
    obtain ⟨S1, A1, B1⟩ := exec_stmt_steps_aux h1 (Kseq (Sloop s) k)
    obtain ⟨S2, A2, B2⟩ := exec_stmt_steps_aux h2 k
    cases B1
    refine ⟨S2, ?_, B2⟩
    subst h3
    refine star_left _ _ _ _ _ _ _ (step.step_loop f s k sp e m) ?_ rfl
    refine star_trans _ _ _ _ A1 _ _ _ ?_ rfl
    exact star_left _ _ _ _ _ _ _ (step.step_skip_seq f (Sloop s) k sp e1 m1) A2 (by simp [Events.E0])
  | _, _, _, _, _, _, _, _, _, .exec_Sloop_stop f sp e m t s e1 m1 out h1 h2, k => by
    obtain ⟨S1, A1, B1⟩ := exec_stmt_steps_aux h1 (Kseq (Sloop s) k)
    have A1' := star_left _ _ _ _ _ _ t (step.step_loop f s k sp e m) A1 (by simp [Events.E0])
    cases B1 with
    | osm_normal => exact absurd rfl h2
    | osm_exit n =>
        exact ⟨_, star_right _ _ _ _ _ _ _ A1' (step.step_exit_seq f n (Sloop s) k sp e1 m1)
          (by simp [Events.E0]), .osm_exit n⟩
    | osm_return_none k' hk' => exact ⟨_, A1', .osm_return_none k' (by simpa [call_cont] using hk')⟩
    | osm_return_some k' a v hk' hv =>
        exact ⟨_, A1', .osm_return_some k' a v (by simpa [call_cont] using hk') hv⟩
    | osm_tail v => exact ⟨_, A1', by simpa [call_cont] using
        (outcome_state_match.osm_tail (prog := prog) (sp := sp) (e := e1) (m := m1) (f := f)
          (k := k) v)⟩
  | _, _, _, _, _, _, _, _, _, .exec_Sblock f sp e m s t e1 m1 out h1, k => by
    obtain ⟨S1, A1, B1⟩ := exec_stmt_steps_aux h1 (Kblock k)
    have A1' := star_left _ _ _ _ _ _ t (step.step_block f s k sp e m) A1 (by simp [Events.E0])
    cases B1 with
    | osm_normal =>
        exact ⟨_, star_right _ _ _ _ _ _ _ A1' (step.step_skip_block f k sp e1 m1)
          (by simp [Events.E0]), .osm_normal⟩
    | osm_exit n =>
        cases n with
        | zero =>
            exact ⟨_, star_right _ _ _ _ _ _ _ A1' (step.step_exit_block_0 f k sp e1 m1)
              (by simp [Events.E0]), .osm_normal⟩
        | succ n =>
            exact ⟨_, star_right _ _ _ _ _ _ _ A1' (step.step_exit_block_S f n k sp e1 m1)
              (by simp [Events.E0]), .osm_exit n⟩
    | osm_return_none k' hk' =>
        exact ⟨_, A1', .osm_return_none k' (by simpa [call_cont] using hk')⟩
    | osm_return_some k' a v hk' hv =>
        exact ⟨_, A1', .osm_return_some k' a v (by simpa [call_cont] using hk') hv⟩
    | osm_tail v => exact ⟨_, A1', by simpa [call_cont, outcome_block] using
        (outcome_state_match.osm_tail (prog := prog) (sp := sp) (e := e1) (m := m1) (f := f)
          (k := k) v)⟩
  | _, _, _, _, _, _, _, _, _, .exec_Sexit f sp e m n, k =>
    ⟨_, star_refl _, .osm_exit n⟩
  | _, _, _, _, _, _, _, _, _, .exec_Sswitch f sp e m islong a cases default v n h1 h2, k =>
    ⟨_, star_one _ _ _ _ (step.step_switch f islong a cases default k sp e m v n h1 h2),
      .osm_exit _⟩
  | _, _, _, _, _, _, _, _, _, .exec_Sreturn_none f sp e m, k =>
    ⟨_, star_refl _, .osm_return_none k rfl⟩
  | _, _, _, _, _, _, _, _, _, .exec_Sreturn_some f sp e m a v h1, k =>
    ⟨_, star_refl _, .osm_return_some k a v rfl h1⟩
  | _, _, _, _, _, _, _, _, _,
    .exec_Stailcall f sp e m sig a bl vf vargs fd t m' m'' vres h1 h2 h3 h4 h5 h6, k =>
    ⟨_, star_left _ _ _ _ _ _ _
      (step.step_tailcall f sig a bl k sp e m vf vargs fd m' h1 h2 h3 h4 h5)
      (eval_funcall_steps_aux h6 _ (is_call_cont_call_cont k)) (by simp [Events.E0]),
      .osm_tail vres⟩

end

theorem eval_funcall_exec_stmt_steps :
  (∀ m fd args t m' res,
   eval_funcall S ge m fd args t m' res →
   ∀ k,
   is_call_cont k →
   star (step S) ge (.Callstate fd args k m)
              t (.Returnstate res k m'))
∧ (∀ f sp e m s t e' m' out,
   exec_stmt S ge f sp e m s t e' m' out →
   ∀ k,
   ∃ S',
   star (step S) ge (.State f s k sp e m) t S'
   ∧ outcome_state_match prog sp e' m' f k out S') :=
  ⟨fun _ _ _ _ _ _ h => eval_funcall_steps_aux prog S h,
   fun _ _ _ _ _ _ _ _ _ h => exec_stmt_steps_aux prog S h⟩

theorem eval_funcall_steps :
   ∀ m fd args t m' res,
   eval_funcall S ge m fd args t m' res →
   ∀ k,
   is_call_cont k →
   star (step S) ge (.Callstate fd args k m)
              t (.Returnstate res k m') :=
  (eval_funcall_exec_stmt_steps prog S).1

theorem exec_stmt_steps :
   ∀ f sp e m s t e' m' out,
   exec_stmt S ge f sp e m s t e' m' out →
   ∀ k,
   ∃ S',
   star (step S) ge (.State f s k sp e m) t S'
   ∧ outcome_state_match prog sp e' m' f k out S' :=
  (eval_funcall_exec_stmt_steps prog S).2

-- Lean: the coinduction principle of `forever_plus` (Rocq: `cofix`); Smallstep states only its
-- introduction and inversion rules, the post-fixed point is given by unfolding the definition.
private theorem forever_plus_coind' {ge' : genv} (R : state → Events.traceinf → Prop)
    (hR : ∀ s1 T1, R s1 T1 → ∃ t s2 T2, plus (step S) ge' s1 t s2 ∧ R s2 T2 ∧ T1 = t *** T2) :
    ∀ s T, R s T → forever_plus (step S) ge' s T := by
  intro s T h
  exact ⟨fun p => R p.1 p.2, h, fun ⟨s1, T1⟩ hr => hR s1 T1 hr⟩

-- Lean: inversion of the generating function (Rocq: `inv` on the coinductive hypotheses).
private theorem evalinf_unfold {ge' : genv} {x : inf_arg}
    (h : GreatestFixedPoint (evalinf_F S ge') x) :
    evalinf_F S ge' (GreatestFixedPoint (evalinf_F S ge')) x :=
  GreatestFixedPoint.unfold (evalinf_F_mono S ge') h

theorem evalinf_funcall_forever :
  ∀ m fd args T k,
  evalinf_funcall S ge m fd args T →
  forever_plus (step S) ge (.Callstate fd args k m) T := by
  intro m fd args T k h
  -- the states reached by the coinduction: function calls and statements that diverge
  let R : state → Events.traceinf → Prop := fun s T =>
    (∃ m fd args k, s = .Callstate fd args k m ∧ evalinf_funcall S ge m fd args T) ∨
    (∃ f sp e m st k, s = .State f st k sp e m ∧ execinf_stmt S ge f sp e m st T)
  refine forever_plus_coind' S R ?_ _ _ (.inl ⟨m, fd, args, k, rfl, h⟩)
  intro s1 T1 hr
  rcases hr with ⟨m, fd, args, k, rfl, h⟩ | ⟨f, sp, e, m, st, k, rfl, h⟩
  · -- function call
    have h' := evalinf_unfold S h
    generalize hx : inf_arg.I_funcall m fd args T1 = x at h'
    cases h' with
    | evalinf_funcall_internal m f vargs m1 sp e t h1 h2 h3 h4 =>
        cases hx
        exact ⟨Events.E0, _, T1, plus_one _ _ _ _
          (step.step_internal_function f _ k _ m1 sp e h1 h2 h3),
          .inr ⟨_, _, _, _, _, _, rfl, h4⟩, by simp [Events.E0]⟩
    | _ => cases hx
  · have h' := evalinf_unfold S h
    generalize hx : inf_arg.I_stmt f sp e m st T1 = x at h'
    cases h' with
    | evalinf_funcall_internal => cases hx
    | execinf_Scall f sp e m optid sig a bl vf vargs fd t h1 h2 h3 h4 h5 =>
        cases hx
        exact ⟨Events.E0, _, T1, plus_one _ _ _ _
          (step.step_call f optid sig a bl k sp e m vf vargs fd h1 h2 h3 h4),
          .inl ⟨_, _, _, _, rfl, h5⟩, by simp [Events.E0]⟩
    | execinf_Sifthenelse f sp e m a s1 s2 v b t h1 h2 h3 =>
        cases hx
        exact ⟨Events.E0, _, T1, plus_one _ _ _ _
          (step.step_ifthenelse f a s1 s2 k sp e m v b h1 h2),
          .inr ⟨_, _, _, _, _, _, rfl, h3⟩, by simp [Events.E0]⟩
    | execinf_Sseq_1 f sp e m t s1 s2 h1 =>
        cases hx
        exact ⟨Events.E0, _, T1, plus_one _ _ _ _ (step.step_seq f s1 s2 k sp e m),
          .inr ⟨_, _, _, _, _, _, rfl, h1⟩, by simp [Events.E0]⟩
    | execinf_Sseq_2 f sp e m t s1 t1 e1 m1 s2 t2 h1 h2 h3 =>
        cases hx
        obtain ⟨S1, A, B⟩ := exec_stmt_steps prog S _ _ _ _ _ _ _ _ _ h1 (Kseq s2 k)
        cases B
        refine ⟨t1, .State f s2 k sp e1 m1, t2, ?_, .inr ⟨_, _, _, _, _, _, rfl, h2⟩, h3⟩
        refine plus_left (step.step_seq f s1 s2 k sp e m) ?_ rfl
        exact star_right _ _ _ _ _ _ _ A (step.step_skip_seq f s2 k sp e1 m1) (by simp [Events.E0])
    | execinf_Sloop_body f sp e m s t h1 =>
        cases hx
        exact ⟨Events.E0, _, T1, plus_one _ _ _ _ (step.step_loop f s k sp e m),
          .inr ⟨_, _, _, _, _, _, rfl, h1⟩, by simp [Events.E0]⟩
    | execinf_Sloop_loop f sp e m s t t1 e1 m1 t2 h1 h2 h3 =>
        cases hx
        obtain ⟨S1, A, B⟩ := exec_stmt_steps prog S _ _ _ _ _ _ _ _ _ h1 (Kseq (Sloop s) k)
        cases B
        refine ⟨t1, .State f (Sloop s) k sp e1 m1, t2, ?_, .inr ⟨_, _, _, _, _, _, rfl, h2⟩, h3⟩
        refine plus_left (step.step_loop f s k sp e m) ?_ rfl
        exact star_right _ _ _ _ _ _ _ A (step.step_skip_seq f (Sloop s) k sp e1 m1)
          (by simp [Events.E0])
    | execinf_Sblock f sp e m s t h1 =>
        cases hx
        exact ⟨Events.E0, _, T1, plus_one _ _ _ _ (step.step_block f s k sp e m),
          .inr ⟨_, _, _, _, _, _, rfl, h1⟩, by simp [Events.E0]⟩
    | execinf_Stailcall f sp e m sig a bl vf vargs fd m' t h1 h2 h3 h4 h5 h6 =>
        cases hx
        exact ⟨Events.E0, _, T1, plus_one _ _ _ _
          (step.step_tailcall f sig a bl k sp e m vf vargs fd m' h1 h2 h3 h4 h5),
          .inl ⟨_, _, _, _, rfl, h6⟩, by simp [Events.E0]⟩

theorem bigstep_semantics_sound :
  bigstep_sound (bigstep_semantics S prog) (semantics S prog) := by
  constructor
  · intro t r h
    cases h with
    | bigstep_program_terminates_intro b f m0 t m r h1 h2 h3 h4 h5 =>
        exact ⟨_, _, .initial_state_intro b f m0 h1 h2 h3 h4,
          eval_funcall_steps prog S _ _ _ _ _ _ h5 Kstop trivial, .final_state_intro r m⟩
  · intro T h
    cases h with
    | bigstep_program_diverges_intro b f m0 t h1 h2 h3 h4 h5 =>
        exact ⟨_, .initial_state_intro b f m0 h1 h2 h3 h4,
          forever_plus_forever _ _ _ (evalinf_funcall_forever prog S _ _ _ _ Kstop h5)⟩

end BIGSTEP_TO_TRANSITION

end CompCert.Cminor

/-! Lean: the value of the 64-bit shifts of `eval_binop` (`Val.shll`/`shrl`/`shrlu`, whose shift
amount is a 32-bit integer) on a shift amount below 64, as the 64-bit shift by that amount: used by
backend/SelectDivproof, x86/SelectLongproof and cfrontend/Cshmgenproof (Rocq unfolds `Val.shll`
and `Int64.shl'` by `simpl` there). -/

namespace CompCert.Cminor

open CompCert.Values

-- Lean: the shift amount of the 64-bit shifts as a 64-bit integer has the same value.
private theorem shift_amount_toNat (n2 : I32) :
    (Wrd.repr 64 (Wrd.unsigned n2)).toNat = n2.toNat := by
  have h := n2.isLt
  simp only [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt]
  omega

theorem evalBinop_shll_of_ltu {x : I64} {y : I32} {m : Mem.mem}
    (h : Wrd.ltu y (Wrd.repr 32 64) = true) :
    eval_binop .Oshll (.Vlong x) (.Vint y) m =
      some (.Vlong (Wrd.shl x (Wrd.repr 64 (Wrd.unsigned y)))) := by
  change some (Val.shll (.Vlong x) (.Vint y)) = _
  rw [show Val.shll (.Vlong x) (.Vint y) =
      .Vlong (Wrd.shl x (Wrd.repr 64 (Wrd.unsigned y))) by
    have hi : Int64.iwordsize' = Wrd.repr 32 64 := rfl
    simp only [Values.Val.shll, hi, h, if_true]
    simp [Int64.shl', Wrd.shl, shift_amount_toNat]]

theorem evalBinop_shrl_of_ltu {x : I64} {y : I32} {m : Mem.mem}
    (h : Wrd.ltu y (Wrd.repr 32 64) = true) :
    eval_binop .Oshrl (.Vlong x) (.Vint y) m =
      some (.Vlong (Wrd.shr x (Wrd.repr 64 (Wrd.unsigned y)))) := by
  change some (Val.shrl (.Vlong x) (.Vint y)) = _
  rw [show Val.shrl (.Vlong x) (.Vint y) =
      .Vlong (Wrd.shr x (Wrd.repr 64 (Wrd.unsigned y))) by
    have hi : Int64.iwordsize' = Wrd.repr 32 64 := rfl
    simp only [Values.Val.shrl, hi, h, if_true]
    simp [Int64.shr', Wrd.shr, shift_amount_toNat]]

theorem evalBinop_shrlu_of_ltu {x : I64} {y : I32} {m : Mem.mem}
    (h : Wrd.ltu y (Wrd.repr 32 64) = true) :
    eval_binop .Oshrlu (.Vlong x) (.Vint y) m =
      some (.Vlong (Wrd.shru x (Wrd.repr 64 (Wrd.unsigned y)))) := by
  change some (Val.shrlu (.Vlong x) (.Vint y)) = _
  rw [show Val.shrlu (.Vlong x) (.Vint y) =
      .Vlong (Wrd.shru x (Wrd.repr 64 (Wrd.unsigned y))) by
    have hi : Int64.iwordsize' = Wrd.repr 32 64 := rfl
    simp only [Values.Val.shrlu, hi, h, if_true]
    simp [Int64.shru', Wrd.shru, shift_amount_toNat]]

end CompCert.Cminor

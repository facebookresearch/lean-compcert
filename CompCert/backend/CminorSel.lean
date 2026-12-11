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

import CompCert.backend.Cminor
import CompCert.x86.Op
import CompCert.backend.Registers
import CompCert.lean.support.ExtSpecTraceProps

-- Lean port of CompCert 3.17 backend/CminorSel.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.CminorSel

/-! The Cminor language after instruction selection. -/

-- Rocq: From Coq Require Import Recdef.
-- Rocq: Require Import Coqlib Maps AST Integers Events Values Memory.
-- Rocq: Require Import Cminor Op.
-- Rocq: Require Import Globalenvs Smallstep.
-- Lean: Cminor is not opened (its constants `Ointconst`, ... clash with Op's); its names are
-- qualified (`Cminor.env`, `Cminor.set_locals`, ...).
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Integers CompCert.Events CompCert.Values
  CompCert.Op CompCert.Globalenvs CompCert.Smallstep

/-! # Abstract syntax -/

/-! CminorSel programs share the general structure of Cminor programs:
  functions, statements and expressions.  However, CminorSel uses
  machine-dependent operations, addressing modes and conditions,
  as defined in module `Op` and used in lower-level intermediate
  languages (`RTL` and below).  Moreover, to express sharing of
  sub-computations, a "let" binding is provided (constructions
  `Elet` and `Eletvar`), using de Bruijn indices to refer to "let"-bound
  variables. -/

mutual

inductive expr : Type where
  | Evar : AST.ident → expr
  | Eop : operation → exprlist → expr
  | Eload : AST.memory_chunk → addressing → exprlist → expr
  | Econdition : condexpr → expr → expr → expr
  | Elet : expr → expr → expr
  | Eletvar : Nat → expr
  | Ebuiltin : AST.external_function → exprlist → expr
  | Eexternal : AST.ident → AST.signature → exprlist → expr

inductive exprlist : Type where
  | Enil : exprlist
  | Econs : expr → exprlist → exprlist

inductive condexpr : Type where
  | CEcond : condition → exprlist → condexpr
  | CEcondition : condexpr → condexpr → condexpr → condexpr
  | CElet : expr → condexpr → condexpr

end

export expr (Evar Eop Eload Econdition Elet Eletvar Ebuiltin Eexternal)
export exprlist (Enil Econs)
export condexpr (CEcond CEcondition CElet)

instance : Inhabited expr := ⟨Evar 1⟩
instance : Inhabited exprlist := ⟨Enil⟩
instance : Inhabited condexpr := ⟨CEcond default Enil⟩

-- Rocq: Declare Scope cminorsel_scope.
@[inherit_doc] scoped infixr:60 " ::: " => Econs

/-! Conditional expressions `condexpr` are expressions that are evaluated
  not for their exact value, but for their `true`/`false` Boolean value.
  Likewise, exit expressions `exitexpr` are expressions that evaluate
  to an exit number.  They are used to compile the `Sswitch` statement
  of Cminor. -/

inductive exitexpr : Type where
  | XEexit : Nat → exitexpr
  | XEjumptable : expr → List Nat → exitexpr
  | XEcondition : condexpr → exitexpr → exitexpr → exitexpr
  | XElet : expr → exitexpr → exitexpr
  deriving Inhabited

export exitexpr (XEexit XEjumptable XEcondition XElet)

/-! Statements are as in Cminor, except that the `Sifthenelse`
  construct uses a conditional expression, and the `Sstore` construct
  uses a machine-dependent addressing mode. -/

inductive stmt : Type where
  | Sskip : stmt
  | Sassign : AST.ident → expr → stmt
  | Sstore : AST.memory_chunk → addressing → exprlist → expr → stmt
  | Scall : Option AST.ident → AST.signature → expr ⊕ AST.ident → exprlist → stmt
  | Stailcall : AST.signature → expr ⊕ AST.ident → exprlist → stmt
  | Sbuiltin : AST.builtin_res AST.ident → AST.external_function → List (AST.builtin_arg expr) → stmt
  | Sseq : stmt → stmt → stmt
  | Sifthenelse : condexpr → stmt → stmt → stmt
  | Sloop : stmt → stmt
  | Sblock : stmt → stmt
  | Sexit : Nat → stmt
  | Sswitch : exitexpr → stmt
  | Sreturn : Option expr → stmt
  | Slabel : Cminor.label → stmt → stmt
  | Sgoto : Cminor.label → stmt
  deriving Inhabited

export stmt (Sskip Sassign Sstore Scall Stailcall Sbuiltin Sseq Sifthenelse Sloop Sblock Sexit
  Sswitch Sreturn Slabel Sgoto)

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

/-! # Operational semantics -/

/-! Three kinds of evaluation environments are involved:
- `genv`: global environments, define symbols and functions;
- `env`: local environments, map local variables to values;
- `lenv`: let environments, map de Bruijn indices to values.
-/

abbrev genv := Genv.t fundef Unit
abbrev letenv := List val

/-- Continuations -/
inductive cont : Type where
  | Kstop : cont                         -- stop program execution
  | Kseq : stmt → cont → cont          -- execute stmt, then cont
  | Kblock : cont → cont                -- exit a block, then do cont
  | Kcall : Option AST.ident → function → val → Cminor.env → cont → cont
                                        -- return to caller
  deriving Inhabited

export cont (Kstop Kseq Kblock Kcall)

/-- States -/
inductive state : Type where
  | State :                              -- execution within a function
      (f : function) →              -- currently executing function
      (s : stmt) →                  -- statement under consideration
      (k : cont) →                  -- its continuation -- what to do next
      (sp : val) →                  -- current stack pointer
      (e : Cminor.env) →            -- current local environment
      (m : Mem.mem) →                   -- current memory state
      state
  | Callstate :                          -- invocation of a fundef
      (f : fundef) →                -- fundef to invoke
      (args : List val) →           -- arguments provided by caller
      (k : cont) →                  -- what to do next
      (m : Mem.mem) →                   -- memory state
      state
  | Returnstate :
      (v : val) →                   -- return value
      (k : cont) →                  -- what to do next
      (m : Mem.mem) →                   -- memory state
      state
  deriving Inhabited

section RELSEM

-- Lean: the port's external-call specification `S` comes first, before Rocq's section variable
-- `ge` (`eval_expr S ge`, `step S ge`), as in Cminor (ADAPTATIONS BD21).
variable (S : ExtSpec)

variable (ge : genv)

/-! The evaluation predicates have the same general shape as those
    of Cminor.  Refer to the description of Cminor semantics for
    the meaning of the parameters of the predicates. -/

section EVAL_EXPR

variable (sp : val)
variable (e : Cminor.env)
variable (m : Mem.mem)

-- Lean: the binders of the constructors are explicit (the port's proofs pass them positionally),
-- in Rocq's order.
mutual

inductive eval_expr : letenv → expr → val → Prop where
  | eval_Evar : ∀ le id v,
      PTree.get id e = some v →
      eval_expr le (Evar id) v
  | eval_Eop : ∀ le op al vl v,
      eval_exprlist le al vl →
      eval_operation ge sp op vl m = some v →
      eval_expr le (Eop op al) v
  | eval_Eload : ∀ le chunk addr al vl vaddr v,
      eval_exprlist le al vl →
      eval_addressing ge sp addr vl = some vaddr →
      Mem.loadv chunk m vaddr = some v →
      eval_expr le (Eload chunk addr al) v
  | eval_Econdition : ∀ le a b c va v,
      eval_condexpr le a va →
      eval_expr le (if va then b else c) v →
      eval_expr le (Econdition a b c) v
  | eval_Elet : ∀ le a b v1 v2,
      eval_expr le a v1 →
      eval_expr (v1 :: le) b v2 →
      eval_expr le (Elet a b) v2
  -- Lean: Rocq's `nth_error le n` is `le[n]?`.
  | eval_Eletvar : ∀ le n v,
      le[n]? = some v →
      eval_expr le (Eletvar n) v
  | eval_Ebuiltin : ∀ le ef al vl v,
      eval_exprlist le al vl →
      Events.external_call S ef ge vl m Events.E0 v m →
      eval_expr le (Ebuiltin ef al) v
  | eval_Eexternal : ∀ le id sg al b ef vl v,
      Genv.find_symbol ge id = some b →
      Genv.find_funct_ptr ge b = some (.External ef) →
      (AST.ef_sig ef) = sg →
      eval_exprlist le al vl →
      Events.external_call S ef ge vl m Events.E0 v m →
      eval_expr le (Eexternal id sg al) v

inductive eval_exprlist : letenv → exprlist → List val → Prop where
  | eval_Enil : ∀ le,
      eval_exprlist le Enil []
  | eval_Econs : ∀ le a1 al v1 vl,
      eval_expr le a1 v1 → eval_exprlist le al vl →
      eval_exprlist le (Econs a1 al) (v1 :: vl)

inductive eval_condexpr : letenv → condexpr → Bool → Prop where
  | eval_CEcond : ∀ le cond al vl vb,
      eval_exprlist le al vl →
      eval_condition cond vl m = some vb →
      eval_condexpr le (CEcond cond al) vb
  | eval_CEcondition : ∀ le a b c va v,
      eval_condexpr le a va →
      eval_condexpr le (if va then b else c) v →
      eval_condexpr le (CEcondition a b c) v
  | eval_CElet : ∀ le a b v1 v2,
      eval_expr le a v1 →
      eval_condexpr (v1 :: le) b v2 →
      eval_condexpr le (CElet a b) v2

end

-- Rocq: Scheme eval_expr_ind3 := Minimality for eval_expr Sort Prop
--   with eval_exprlist_ind3 := Minimality for eval_exprlist Sort Prop
--   with eval_condexpr_ind3 := Minimality for eval_condexpr Sort Prop.
-- Lean: the mutual recursor `eval_expr.rec` that Lean generates plays its role (EXCEPTIONS.md).

inductive eval_exitexpr : letenv → exitexpr → Nat → Prop where
  | eval_XEexit : ∀ le x,
      eval_exitexpr le (XEexit x) x
  | eval_XEjumptable : ∀ le a tbl n x,
      eval_expr S ge sp e m le a (.Vint n) →
      list_nth_z tbl (Int.unsigned n) = some x →
      eval_exitexpr le (XEjumptable a tbl) x
  | eval_XEcondition : ∀ le a b c va x,
      eval_condexpr S ge sp e m le a va →
      eval_exitexpr le (if va then b else c) x →
      eval_exitexpr le (XEcondition a b c) x
  | eval_XElet : ∀ le a b v x,
      eval_expr S ge sp e m le a v →
      eval_exitexpr (v :: le) b x →
      eval_exitexpr le (XElet a b) x

inductive eval_expr_or_symbol : letenv → expr ⊕ AST.ident → val → Prop where
  | eval_eos_e : ∀ le e' v,
      eval_expr S ge sp e m le e' v →
      eval_expr_or_symbol le (.inl e') v
  | eval_eos_s : ∀ le id b,
      Genv.find_symbol ge id = some b →
      eval_expr_or_symbol le (.inr id) (.Vptr b Ptrofs.zero)

inductive eval_builtin_arg : AST.builtin_arg expr → val → Prop where
  | eval_BA : ∀ a v,
      eval_expr S ge sp e m [] a v →
      eval_builtin_arg (.BA a) v
  | eval_BA_int : ∀ n,
      eval_builtin_arg (.BA_int n) (.Vint n)
  | eval_BA_long : ∀ n,
      eval_builtin_arg (.BA_long n) (.Vlong n)
  | eval_BA_float : ∀ n,
      eval_builtin_arg (.BA_float n) (.Vfloat n)
  | eval_BA_single : ∀ n,
      eval_builtin_arg (.BA_single n) (.Vsingle n)
  | eval_BA_loadstack : ∀ chunk ofs v,
      Mem.loadv chunk m (Val.offset_ptr sp ofs) = some v →
      eval_builtin_arg (.BA_loadstack chunk ofs) v
  | eval_BA_addrstack : ∀ ofs,
      eval_builtin_arg (.BA_addrstack ofs) (Val.offset_ptr sp ofs)
  | eval_BA_loadglobal : ∀ chunk id ofs v,
      Mem.loadv chunk m (Genv.symbol_address ge id ofs) = some v →
      eval_builtin_arg (.BA_loadglobal chunk id ofs) v
  | eval_BA_addrglobal : ∀ id ofs,
      eval_builtin_arg (.BA_addrglobal id ofs) (Genv.symbol_address ge id ofs)
  | eval_BA_splitlong : ∀ a1 a2 v1 v2,
      eval_expr S ge sp e m [] a1 v1 → eval_expr S ge sp e m [] a2 v2 →
      eval_builtin_arg (.BA_splitlong (.BA a1) (.BA a2)) (Val.longofwords v1 v2)
  | eval_BA_addptr : ∀ a1 v1 a2 v2,
      eval_builtin_arg a1 v1 → eval_builtin_arg a2 v2 →
      eval_builtin_arg (.BA_addptr a1 a2)
                       (if Archi.ptr64 then Val.addl v1 v2 else Val.add v1 v2)

end EVAL_EXPR

/-- Update local environment with the result of a builtin. -/
def set_builtin_res (res : AST.builtin_res AST.ident) (v : val) (e : Cminor.env) : Cminor.env :=
  match res with
  | .BR id => PTree.set id v e
  | _ => e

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
def find_label (lbl : Cminor.label) (s : stmt) (k : cont) : Option (stmt × cont) :=
  match s with
  | Sseq s1 s2 =>
      match find_label lbl s1 (Kseq s2 k) with
      | some sk => some sk
      | none => find_label lbl s2 k
  | Sifthenelse _c s1 s2 =>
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
      eval_expr S ge sp e m [] a v →
      step (.State f (Sassign id a) k sp e m)
        Events.E0 (.State f Sskip k sp (PTree.set id v e) m)

  | step_store : ∀ f chunk addr al b k sp e m vl v vaddr m',
      eval_exprlist S ge sp e m [] al vl →
      eval_expr S ge sp e m [] b v →
      eval_addressing ge sp addr vl = some vaddr →
      Mem.storev chunk m vaddr v = some m' →
      step (.State f (Sstore chunk addr al b) k sp e m)
        Events.E0 (.State f Sskip k sp e m')

  | step_call : ∀ f optid sig a bl k sp e m vf vargs fd,
      eval_expr_or_symbol S ge sp e m [] a vf →
      eval_exprlist S ge sp e m [] bl vargs →
      Genv.find_funct ge vf = some fd →
      funsig fd = sig →
      step (.State f (Scall optid sig a bl) k sp e m)
        Events.E0 (.Callstate fd vargs (Kcall optid f sp e k) m)

  | step_tailcall : ∀ f sig a bl k sp e m vf vargs fd m',
      eval_expr_or_symbol S ge (.Vptr sp Ptrofs.zero) e m [] a vf →
      eval_exprlist S ge (.Vptr sp Ptrofs.zero) e m [] bl vargs →
      Genv.find_funct ge vf = some fd →
      funsig fd = sig →
      Mem.free m sp 0 f.fn_stackspace = some m' →
      step (.State f (Stailcall sig a bl) k (.Vptr sp Ptrofs.zero) e m)
        Events.E0 (.Callstate fd vargs (call_cont k) m')

  | step_builtin : ∀ f res ef al k sp e m vl t v m',
      list_forall2 (eval_builtin_arg S ge sp e m) al vl →
      Events.external_call S ef ge vl m t v m' →
      step (.State f (Sbuiltin res ef al) k sp e m)
         t (.State f Sskip k sp (set_builtin_res res v e) m')

  | step_seq : ∀ f s1 s2 k sp e m,
      step (.State f (Sseq s1 s2) k sp e m)
        Events.E0 (.State f s1 (Kseq s2 k) sp e m)

  | step_ifthenelse : ∀ f c s1 s2 k sp e m b,
      eval_condexpr S ge sp e m [] c b →
      step (.State f (Sifthenelse c s1 s2) k sp e m)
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

  | step_switch : ∀ f a k sp e m n,
      eval_exitexpr S ge sp e m [] a n →
      step (.State f (Sswitch a) k sp e m)
        Events.E0 (.State f (Sexit n) k sp e m)

  | step_return_0 : ∀ f k sp e m m',
      Mem.free m sp 0 f.fn_stackspace = some m' →
      step (.State f (Sreturn none) k (.Vptr sp Ptrofs.zero) e m)
        Events.E0 (.Returnstate .Vundef (call_cont k) m')
  | step_return_1 : ∀ f a k sp e m v m',
      eval_expr S ge (.Vptr sp Ptrofs.zero) e m [] a v →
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
      Cminor.set_locals f.fn_vars (Cminor.set_params vargs f.fn_params) = e →
      step (.Callstate (.Internal f) vargs k m)
        Events.E0 (.State f f.fn_body k (.Vptr sp Ptrofs.zero) e m')
  | step_external_function : ∀ ef vargs k m t vres m',
      Events.external_call S ef ge vargs m t vres m' →
      step (.Callstate (.External ef) vargs k m)
         t (.Returnstate vres k m')

  | step_return : ∀ v optid f sp e k m,
      step (.Returnstate v (Kcall optid f sp e k) m)
        Events.E0 (.State f Sskip k sp (Cminor.set_optvar optid v e) m)

end RELSEM

inductive initial_state (p : program) : state → Prop where
  -- Lean: Rocq's `let ge := Genv.globalenv p in` is unfolded.
  | initial_state_intro : ∀ b f m0,
      Genv.init_mem p = some m0 →
      Genv.find_symbol (Genv.globalenv p) p.prog_main = some b →
      Genv.find_funct_ptr (Genv.globalenv p) b = some f →
      funsig f = AST.signature_main →
      initial_state p (.Callstate f [] Kstop m0)

inductive final_state : state → I32 → Prop where
  | final_state_intro : ∀ r m,
      final_state (.Returnstate (.Vint r) Kstop m) r

-- Lean: the port's `Smallstep.Semantics` takes the external-call specification `S` first.
def semantics (S : ExtSpec) (p : program) : Smallstep.semantics :=
  Smallstep.Semantics (step S) (initial_state p) final_state (Genv.globalenv p)

-- Rocq: Global Hint Constructors eval_expr eval_exprlist eval_condexpr: evalexpr.

/-! # Lifting of let-bound variables -/

/-! Instruction selection sometimes generate `Elet` constructs to
  share the evaluation of a subexpression.  Owing to the use of de
  Bruijn indices for let-bound variables, we need to shift de Bruijn
  indices when an expression `b` is put in a `Elet a b` context. -/

mutual

def lift_expr (p : Nat) (a : expr) : expr :=
  match a with
  | Evar id => Evar id
  | Eop op bl => Eop op (lift_exprlist p bl)
  | Eload chunk addr bl => Eload chunk addr (lift_exprlist p bl)
  | Econdition a b c =>
      Econdition (lift_condexpr p a) (lift_expr p b) (lift_expr p c)
  | Elet b c => Elet (lift_expr p b) (lift_expr (p + 1) c)
  | Eletvar n =>
      if p ≤ n then Eletvar (n + 1) else Eletvar n
  | Ebuiltin ef bl => Ebuiltin ef (lift_exprlist p bl)
  | Eexternal id sg bl => Eexternal id sg (lift_exprlist p bl)

def lift_exprlist (p : Nat) (a : exprlist) : exprlist :=
  match a with
  | Enil => Enil
  | Econs b cl => Econs (lift_expr p b) (lift_exprlist p cl)

def lift_condexpr (p : Nat) (a : condexpr) : condexpr :=
  match a with
  | CEcond c al => CEcond c (lift_exprlist p al)
  | CEcondition a b c => CEcondition (lift_condexpr p a) (lift_condexpr p b) (lift_condexpr p c)
  | CElet a b => CElet (lift_expr p a) (lift_condexpr (p + 1) b)

end

def lift (a : expr) : expr := lift_expr 0 a

def lift_list (al : exprlist) : exprlist := lift_exprlist 0 al

/-! We now relate the evaluation of a lifted expression with that
    of the original expression. -/

inductive insert_lenv : letenv → Nat → val → letenv → Prop where
  | insert_lenv_0 :
      ∀ le v,
      insert_lenv le 0 v (v :: le)
  | insert_lenv_S :
      ∀ le p w le' v,
      insert_lenv le p w le' →
      insert_lenv (v :: le) (p + 1) w (v :: le')

theorem insert_lenv_lookup1 :
  ∀ le p w le',
  insert_lenv le p w le' →
  ∀ n v,
  le[n]? = some v → p > n →
  le'[n]? = some v := by
  intro le p w le' h
  induction h with
  | insert_lenv_0 => intro n v _ hp; omega
  | insert_lenv_S le p w le' v' _ ih =>
      intro n v hget hp
      cases n with
      | zero => simpa using hget
      | succ n =>
          simp only [List.getElem?_cons_succ] at hget ⊢
          exact ih n v hget (by omega)

theorem insert_lenv_lookup2 :
  ∀ le p w le',
  insert_lenv le p w le' →
  ∀ n v,
  le[n]? = some v → p ≤ n →
  le'[n + 1]? = some v := by
  intro le p w le' h
  induction h with
  | insert_lenv_0 => intro n v hget _; simpa using hget
  | insert_lenv_S le p w le' v' _ ih =>
      intro n v hget hp
      cases n with
      | zero => omega
      | succ n =>
          simp only [List.getElem?_cons_succ] at hget ⊢
          exact ih n v hget (by omega)

-- Lean: the three conclusions of the mutual induction (Rocq: `eval_expr_ind3`), by mutual
-- structural recursion on the derivations; the expression one is `eval_lift_expr`.
mutual

private theorem eval_lift_expr_aux {S : ExtSpec} {ge : genv} {sp : val} {e : Cminor.env}
    {m : Mem.mem} {w : val} :
    ∀ {le a v}, eval_expr S ge sp e m le a v →
    ∀ p le', insert_lenv le p w le' → eval_expr S ge sp e m le' (lift_expr p a) v
  | _, _, _, .eval_Evar _ id v hget, _, le', _ => .eval_Evar le' id v hget
  | _, _, _, .eval_Eop _ op _ vl v h hop, p, le', hins =>
      .eval_Eop le' op _ vl v (eval_lift_exprlist_aux h p le' hins) hop
  | _, _, _, .eval_Eload _ chunk addr _ vl vaddr v h haddr hload, p, le', hins =>
      .eval_Eload le' chunk addr _ vl vaddr v (eval_lift_exprlist_aux h p le' hins) haddr hload
  | _, _, _, .eval_Econdition _ a b c va v hc hbr, p, le', hins => by
      have ihc := eval_lift_condexpr_aux hc p le' hins
      have ihb := eval_lift_expr_aux hbr p le' hins
      cases va <;> simp only [lift_expr, if_true] at ihb ⊢
      · exact .eval_Econdition le' _ _ _ false v ihc ihb
      · exact .eval_Econdition le' _ _ _ true v ihc ihb
  | _, _, _, .eval_Elet le _ _ v1 v2 ha hb, p, le', hins =>
      .eval_Elet le' _ _ v1 v2 (eval_lift_expr_aux ha p le' hins)
        (eval_lift_expr_aux hb (p + 1) (v1 :: le') (.insert_lenv_S le p w le' v1 hins))
  | _, _, _, .eval_Eletvar le n v hget, p, le', hins => by
      by_cases hle : p ≤ n
      · simp only [lift_expr, if_pos hle]
        exact .eval_Eletvar le' (n + 1) v (insert_lenv_lookup2 le p w le' hins n v hget hle)
      · simp only [lift_expr, if_neg hle]
        exact .eval_Eletvar le' n v
          (insert_lenv_lookup1 le p w le' hins n v hget (Nat.lt_of_not_ge hle))
  | _, _, _, .eval_Ebuiltin _ ef _ vl v h hcall, p, le', hins =>
      .eval_Ebuiltin le' ef _ vl v (eval_lift_exprlist_aux h p le' hins) hcall
  | _, _, _, .eval_Eexternal _ id sg _ b ef vl v hsym hfun hsig h hcall, p, le', hins =>
      .eval_Eexternal le' id sg _ b ef vl v hsym hfun hsig
        (eval_lift_exprlist_aux h p le' hins) hcall

private theorem eval_lift_exprlist_aux {S : ExtSpec} {ge : genv} {sp : val} {e : Cminor.env}
    {m : Mem.mem} {w : val} :
    ∀ {le al vl}, eval_exprlist S ge sp e m le al vl →
    ∀ p le', insert_lenv le p w le' → eval_exprlist S ge sp e m le' (lift_exprlist p al) vl
  | _, _, _, .eval_Enil _, _, le', _ => .eval_Enil le'
  | _, _, _, .eval_Econs _ _ _ v1 vl h1 h2, p, le', hins =>
      .eval_Econs le' _ _ v1 vl (eval_lift_expr_aux h1 p le' hins)
        (eval_lift_exprlist_aux h2 p le' hins)

private theorem eval_lift_condexpr_aux {S : ExtSpec} {ge : genv} {sp : val} {e : Cminor.env}
    {m : Mem.mem} {w : val} :
    ∀ {le a b}, eval_condexpr S ge sp e m le a b →
    ∀ p le', insert_lenv le p w le' → eval_condexpr S ge sp e m le' (lift_condexpr p a) b
  | _, _, _, .eval_CEcond _ cond _ vl vb h hcond, p, le', hins =>
      .eval_CEcond le' cond _ vl vb (eval_lift_exprlist_aux h p le' hins) hcond
  | _, _, _, .eval_CEcondition _ a b c va v hc hbr, p, le', hins => by
      have ihc := eval_lift_condexpr_aux hc p le' hins
      have ihb := eval_lift_condexpr_aux hbr p le' hins
      cases va <;> simp only [lift_condexpr, if_true] at ihb ⊢
      · exact .eval_CEcondition le' _ _ _ false v ihc ihb
      · exact .eval_CEcondition le' _ _ _ true v ihc ihb
  | _, _, _, .eval_CElet le _ _ v1 v2 ha hb, p, le', hins =>
      .eval_CElet le' _ _ v1 v2 (eval_lift_expr_aux ha p le' hins)
        (eval_lift_condexpr_aux hb (p + 1) (v1 :: le') (.insert_lenv_S le p w le' v1 hins))

end

theorem eval_lift_expr :
  ∀ S ge sp e m w le a v,
  eval_expr S ge sp e m le a v →
  ∀ p le', insert_lenv le p w le' →
  eval_expr S ge sp e m le' (lift_expr p a) v := by
  intro S ge sp e m w le a v h
  exact eval_lift_expr_aux h

theorem eval_lift :
  ∀ S ge sp e m le a v w,
  eval_expr S ge sp e m le a v →
  eval_expr S ge sp e m (w :: le) (lift a) v := by
  intro S ge sp e m le a v w h
  exact eval_lift_expr S ge sp e m w le a v h 0 (w :: le) (.insert_lenv_0 le w)

theorem eval_lift_list :
  ∀ S ge sp e m le w al vl,
  eval_exprlist S ge sp e m le al vl →
  eval_exprlist S ge sp e m (w :: le) (lift_list al) vl := by
  intro S ge sp e m le w al vl h
  exact eval_lift_exprlist_aux h 0 (w :: le) (.insert_lenv_0 le w)

-- Rocq: Global Hint Resolve eval_lift eval_lift_list: evalexpr.

/-! Some operations over `exprlist`. -/

def length_exprlist (al : exprlist) : Nat :=
  match al with | Enil => 0 | Econs _ al => length_exprlist al + 1

def app_exprlist (al bl : exprlist) : exprlist :=
  match al with | Enil => bl | Econs a al => Econs a (app_exprlist al bl)

-- Lean: the induction on the derivation of Rocq's proof, as a structural recursion.
private theorem eval_app_exprlist_aux {S : ExtSpec} {ge : genv} {sp : val} {e : Cminor.env}
    {m : Mem.mem} {le : letenv} {al2 : exprlist} {vl2 : List val}
    (h2 : eval_exprlist S ge sp e m le al2 vl2) :
    ∀ {al1 vl1}, eval_exprlist S ge sp e m le al1 vl1 →
    eval_exprlist S ge sp e m le (app_exprlist al1 al2) (vl1 ++ vl2)
  | _, _, .eval_Enil _ => h2
  | _, _, .eval_Econs _ a al v1 vl ha hal =>
      .eval_Econs le a (app_exprlist al al2) v1 (vl ++ vl2) ha (eval_app_exprlist_aux h2 hal)

theorem eval_app_exprlist : ∀ S ge sp e m le al1 al2 vl1 vl2,
  eval_exprlist S ge sp e m le al1 vl1 →
  eval_exprlist S ge sp e m le al2 vl2 →
  eval_exprlist S ge sp e m le (app_exprlist al1 al2) (vl1 ++ vl2) := by
  intro S ge sp e m le al1 al2 vl1 vl2 h1 h2
  exact eval_app_exprlist_aux h2 h1

/-! Binding a list of expressions -/

-- Lean: the termination argument of `bind_exprs_rec` (Rocq: its `Function` obligation).
private theorem length_lift_exprlist (p : Nat) :
    ∀ al : exprlist, length_exprlist (lift_exprlist p al) = length_exprlist al
  | Enil => rfl
  | Econs a al => by simp only [lift_exprlist, length_exprlist, length_lift_exprlist p al]

def bind_exprs_rec (al : exprlist) (args : exprlist) (f : exprlist → expr) : expr :=
  match al with
  | Enil => f args
  | Econs a al =>
      Elet a (bind_exprs_rec (lift_list al)
                             (app_exprlist (lift_list args) (Econs (Eletvar 0) Enil))
                             f)
termination_by length_exprlist al
decreasing_by
  simp only [lift_list, length_lift_exprlist, length_exprlist]; omega

def bind_exprs (al : exprlist) (f : exprlist → expr) : expr :=
  bind_exprs_rec al Enil f

theorem eval_bind_exprs_gen : ∀ (P : val → Prop) S ge sp e m le al vl f,
  eval_exprlist S ge sp e m le al vl →
  (∀ args,
     eval_exprlist S ge sp e m (vl.reverse ++ le) args vl →
     ∃ v, eval_expr S ge sp e m (vl.reverse ++ le) (f args) v ∧ P v) →
  ∃ v, eval_expr S ge sp e m le (bind_exprs al f) v ∧ P v := by
  intro P S ge sp e m
  have REC : ∀ al args f le vl1 vl2,
    (∀ args',
        eval_exprlist S ge sp e m (vl2.reverse ++ le) args' (vl1 ++ vl2) →
        ∃ v, eval_expr S ge sp e m (vl2.reverse ++ le) (f args') v ∧ P v) →
    eval_exprlist S ge sp e m le args vl1 →
    eval_exprlist S ge sp e m le al vl2 →
    ∃ v, eval_expr S ge sp e m le (bind_exprs_rec al args f) v ∧ P v := by
    intro al args f
    induction al, args using bind_exprs_rec.induct with
    | case1 args =>
        intro le vl1 vl2 F A B
        cases B
        rw [bind_exprs_rec]
        exact F args (by simpa using A)
    | case2 args a al ih =>
        intro le vl1 vl2 F A B
        cases B with
        | eval_Econs _ _ _ v1 vl ha hal =>
            obtain ⟨v, X, Y⟩ := ih (v1 :: le) (vl1 ++ [v1]) vl
              (by
                intro args' h
                have EQ : vl.reverse ++ v1 :: le = (v1 :: vl).reverse ++ le := by simp
                rw [EQ]
                apply F
                rw [← EQ]
                simpa [List.append_assoc] using h)
              (eval_app_exprlist S ge sp e m _ _ _ _ _ (eval_lift_list S ge sp e m le v1 _ _ A)
                (.eval_Econs _ _ _ _ _ (.eval_Eletvar _ 0 v1 rfl) (.eval_Enil _)))
              (eval_lift_list S ge sp e m le v1 _ _ hal)
            refine ⟨v, ?_, Y⟩
            rw [bind_exprs_rec]
            exact .eval_Elet le a _ v1 v ha X
  intro le al vl f h1 h2
  exact REC al Enil f le [] vl (by simpa using h2) (.eval_Enil le) h1

theorem eval_bind_exprs : ∀ S ge sp e m le al vl f v,
  eval_exprlist S ge sp e m le al vl →
  (∀ args,
     eval_exprlist S ge sp e m (vl.reverse ++ le) args vl →
     eval_expr S ge sp e m (vl.reverse ++ le) (f args) v) →
  eval_expr S ge sp e m le (bind_exprs al f) v := by
  intro S ge sp e m le al vl f v h1 h2
  obtain ⟨v', A, B⟩ := eval_bind_exprs_gen (fun v' => v' = v) S ge sp e m le al vl f h1
    (fun args h => ⟨v, h2 args h, rfl⟩)
  subst B; exact A

end CompCert.CminorSel

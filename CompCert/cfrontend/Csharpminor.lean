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
import CompCert.lib.Coqlib
import CompCert.lib.Maps

-- Lean port of CompCert 3.17 cfrontend/Csharpminor.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Csharpminor

/-! Abstract syntax and semantics for the Csharpminor language. -/

-- Rocq: Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs Switch.
-- Rocq: Require Cminor.
-- Rocq: Require Import Smallstep.
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Events CompCert.Globalenvs CompCert.Switch CompCert.Smallstep

/-! Abstract syntax -/

/-- Csharpminor is a low-level imperative language structured in expressions,
  statements, functions and programs.  Expressions include
  reading temporary variables, taking the address of a variable,
  constants, arithmetic operations, and dereferencing addresses. -/
inductive constant : Type where
  | Ointconst : I32 → constant          -- integer constant
  | Ofloatconst : CFloat → constant      -- double-precision floating-point constant
  | Osingleconst : CFloat32 → constant   -- single-precision floating-point constant
  | Olongconst : I64 → constant          -- long integer constant
  deriving Inhabited

export constant (Ointconst Ofloatconst Osingleconst Olongconst)

abbrev unary_operation : Type := Cminor.unary_operation

abbrev binary_operation : Type := Cminor.binary_operation

inductive expr : Type where
  | Evar : AST.ident → expr                -- reading a temporary variable
  | Eaddrof : AST.ident → expr             -- taking the address of a variable
  | Econst : constant → expr           -- constants
  | Eunop : unary_operation → expr → expr  -- unary operation
  | Ebinop : binary_operation → expr → expr → expr -- binary operation
  | Eload : AST.memory_chunk → expr → expr  -- memory read
  deriving Inhabited

export expr (Evar Eaddrof Econst Eunop Ebinop Eload)

/-! Statements include expression evaluation, temporary variable assignment,
  memory stores, function calls, an if/then/else conditional,
  infinite loops, blocks and early block exits, and early function returns.
  `Sexit n` terminates prematurely the execution of the `n+1` enclosing
  `Sblock` statements. -/

abbrev label := AST.ident

mutual

inductive stmt : Type where
  | Sskip : stmt
  | Sset : AST.ident → expr → stmt
  | Sstore : AST.memory_chunk → expr → expr → stmt
  | Scall : Option AST.ident → AST.signature → expr → List expr → stmt
  | Sbuiltin : Option AST.ident → AST.external_function → List expr → stmt
  | Sseq : stmt → stmt → stmt
  | Sifthenelse : expr → stmt → stmt → stmt
  | Sloop : stmt → stmt
  | Sblock : stmt → stmt
  | Sexit : Nat → stmt
  | Sswitch : Bool → expr → lbl_stmt → stmt
  | Sreturn : Option expr → stmt
  | Slabel : label → stmt → stmt
  | Sgoto : label → stmt

inductive lbl_stmt : Type where
  | LSnil : lbl_stmt
  | LScons : Option Int → stmt → lbl_stmt → lbl_stmt

end

export stmt (Sskip Sset Sstore Scall Sbuiltin Sseq Sifthenelse Sloop Sblock Sexit Sswitch Sreturn
  Slabel Sgoto)
export lbl_stmt (LSnil LScons)

instance : Inhabited stmt := ⟨Sskip⟩
instance : Inhabited lbl_stmt := ⟨LSnil⟩

/-- Functions are composed of a return type, a list of parameter names,
  a list of local variables with their sizes, a list of temporary variables,
  and a statement representing the function body. -/
structure function : Type where
  mkfunction ::
  fn_sig : AST.signature
  fn_params : List AST.ident
  fn_vars : List (AST.ident × Int)
  fn_temps : List AST.ident
  fn_body : stmt
  deriving Inhabited

export function (fn_sig fn_params fn_vars fn_temps fn_body)

abbrev fundef := AST.fundef function

abbrev program : Type := AST.program fundef Unit

def funsig (fd : fundef) :=
  match fd with
  | .Internal f => fn_sig f
  | .External ef => (AST.ef_sig ef)

/-! # Operational semantics -/

/-! Three evaluation environments are involved:
- `genv`: global environments, map symbols and functions to memory blocks,
    and maps symbols to variable informations (type `var_kind`)
- `env`: local environments, map local variables
    to pairs (memory block, size)
- `temp_env`: local environments, map temporary variables to
    their current values. -/

abbrev genv := Globalenvs.Genv.t fundef Unit

abbrev env := PTree (Values.block × Int)

abbrev temp_env := PTree Values.val

def empty_env : env := PTree.empty

def empty_temp_env : temp_env := PTree.empty

/-- Initialization of temporary variables -/
def create_undef_temps (temps : List AST.ident) : temp_env :=
  match temps with
  | [] => PTree.empty
  | id :: temps' => PTree.set id .Vundef (create_undef_temps temps')

/-- Initialization of temporaries that are parameters. -/
def bind_parameters (formals : List AST.ident) (args : List Values.val)
                         (le : temp_env) : Option temp_env :=
 match formals, args with
 | [], [] => some le
 | id :: xl, v :: vl => bind_parameters xl vl (PTree.set id v le)
 | _, _ => none

/-- Continuations -/
inductive cont : Type where
  | Kstop : cont                         -- stop program execution
  | Kseq : stmt → cont → cont          -- execute stmt, then cont
  | Kblock : cont → cont                -- exit a block, then do cont
  | Kcall : Option AST.ident → function → env → temp_env → cont → cont  -- return to caller

export cont (Kstop Kseq Kblock Kcall)

instance : Inhabited cont := ⟨Kstop⟩

/-- States -/
inductive state : Type where
  | State :                      -- Execution within a function
      (f : function) →              -- currently executing function
      (s : stmt) →                  -- statement under consideration
      (k : cont) →                  -- its continuation -- what to do next
      (e : env) →                   -- current local environment
      (le : temp_env) →             -- current temporary environment
      (m : Mem.mem) →                  -- current memory state
      state
  | Callstate :                  -- Invocation of a function
      (f : fundef) →                -- function to invoke
      (args : List Values.val) →           -- arguments provided by caller
      (k : cont) →                  -- what to do next
      (m : Mem.mem) →                  -- memory state
      state
  | Returnstate :                -- Return from a function
      (v : Values.val) →                   -- Return value
      (k : cont) →                  -- what to do next
      (m : Mem.mem) →                  -- memory state
      state

open state (State Callstate Returnstate)

instance : Inhabited state := ⟨Returnstate .Vundef Kstop Mem.empty⟩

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

/-- Resolve `switch` statements. -/
def select_switch_default (sl : lbl_stmt) : lbl_stmt :=
  match sl with
  | LSnil => sl
  | LScons none _s _sl' => sl
  | LScons (some _i) _s sl' => select_switch_default sl'

def select_switch_case (n : Int) (sl : lbl_stmt) : Option lbl_stmt :=
  match sl with
  | LSnil => none
  | LScons none _s sl' => select_switch_case n sl'
  | LScons (some c) _s sl' => if c = n then some sl else select_switch_case n sl'

def select_switch (n : Int) (sl : lbl_stmt) : lbl_stmt :=
  match select_switch_case n sl with
  | some sl' => sl'
  | none => select_switch_default sl

def seq_of_lbl_stmt (sl : lbl_stmt) : stmt :=
  match sl with
  | LSnil => Sskip
  | LScons _c s sl' => Sseq s (seq_of_lbl_stmt sl')

mutual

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
  | Sswitch _long _a sl =>
      find_label_ls lbl sl k
  | Slabel lbl' s' =>
      if lbl = lbl' then some (s', k) else find_label lbl s' k
  | _ => none

def find_label_ls (lbl : label) (sl : lbl_stmt) (k : cont) : Option (stmt × cont) :=
  match sl with
  | LSnil => none
  | LScons _ s sl' =>
      match find_label lbl s (Kseq (seq_of_lbl_stmt sl') k) with
      | some sk => some sk
      | none => find_label_ls lbl sl' k

end

/-- Evaluation of operator applications. -/
def eval_constant (cst : constant) : Option Values.val :=
  match cst with
  | Ointconst n => some (.Vint n)
  | Ofloatconst n => some (.Vfloat n)
  | Osingleconst n => some (.Vsingle n)
  | Olongconst n => some (.Vlong n)

abbrev eval_unop := Cminor.eval_unop

abbrev eval_binop := Cminor.eval_binop

/-- Allocation of local variables at function entry.  Each variable is
  bound to the reference to a fresh block of the appropriate size. -/
inductive alloc_variables : env → Mem.mem →
                           List (AST.ident × Int) →
                           env → Mem.mem → Prop where
  | alloc_variables_nil :
      ∀ e m,
      alloc_variables e m [] e m
  | alloc_variables_cons :
      ∀ e m id sz vars m1 b1 m2 e2,
      Mem.alloc m 0 sz = (m1, b1) →
      alloc_variables (PTree.set id (b1, sz) e) m1 vars e2 m2 →
      alloc_variables e m ((id, sz) :: vars) e2 m2

/-- List of blocks mentioned in an environment, with low and high bounds -/
def block_of_binding (id_b_sz : AST.ident × (Values.block × Int)) :=
  match id_b_sz with | (_id, (b, sz)) => (b, (0 : Int), sz)

def blocks_of_env (e : env) : List (Values.block × Int × Int) :=
  List.map block_of_binding (PTree.elements e)

section RELSEM

variable (ge : genv)

/- Evaluation of the address of a variable:
   `eval_var_addr prg ge e id b` states that variable `id`
   in environment `e` evaluates to block `b`. -/
inductive eval_var_addr : env → AST.ident → Values.block → Prop where
  | eval_var_addr_local :
      ∀ e id b sz,
      PTree.get id e = some (b, sz) →
      eval_var_addr e id b
  | eval_var_addr_global :
      ∀ e id b,
      PTree.get id e = none →
      Globalenvs.Genv.find_symbol ge id = some b →
      eval_var_addr e id b

/-! Evaluation of an expression: `eval_expr prg e m a v` states
  that expression `a`, in initial memory state `m` and local
  environment `e`, evaluates to value `v`. -/

section EVAL_EXPR

variable (e : env)

variable (le : temp_env)

variable (m : Mem.mem)

inductive eval_expr : expr → Values.val → Prop where
  | eval_Evar : ∀ id v,
      (le ! id) = some v →
      eval_expr (Evar id) v
  | eval_Eaddrof : ∀ id b,
      eval_var_addr ge e id b →
      eval_expr (Eaddrof id) (.Vptr b Ptrofs.zero)
  | eval_Econst : ∀ cst v,
      eval_constant cst = some v →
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
  | eval_Eload : ∀ chunk a v1 v,
      eval_expr a v1 →
      Mem.loadv chunk m v1 = some v →
      eval_expr (Eload chunk a) v

/-- Evaluation of a list of expressions:
  `eval_exprlist prg e m al vl` states that the list `al` of
  expressions evaluate to the list `vl` of values.  The other
  parameters are as in `eval_expr`. -/
inductive eval_exprlist : List expr → List Values.val → Prop where
  | eval_Enil :
      eval_exprlist [] []
  | eval_Econs : ∀ a1 al v1 vl,
      eval_expr ge e le m a1 v1 → eval_exprlist al vl →
      eval_exprlist (a1 :: al) (v1 :: vl)

end EVAL_EXPR

/- Lean: the external-call specification (Rocq's axiomatized `external_call`), a Lean-only
section variable declared after Rocq's (CONVENTIONS P9). -/
variable (externalCallSpec : ExtSpec)

/-- One step of execution -/
inductive step : state → Events.trace → state → Prop where

  | step_skip_seq : ∀ f s k e le m,
      step (State f Sskip (Kseq s k) e le m)
        Events.E0 (State f s k e le m)
  | step_skip_block : ∀ f k e le m,
      step (State f Sskip (Kblock k) e le m)
        Events.E0 (State f Sskip k e le m)
  | step_skip_call : ∀ f k e le m m',
      is_call_cont k →
      Mem.free_list m (blocks_of_env e) = some m' →
      step (State f Sskip k e le m)
        Events.E0 (Returnstate .Vundef k m')

  | step_set : ∀ f id a k e le m v,
      eval_expr ge e le m a v →
      step (State f (Sset id a) k e le m)
        Events.E0 (State f Sskip k e (PTree.set id v le) m)

  | step_store : ∀ f chunk addr a k e le m vaddr v m',
      eval_expr ge e le m addr vaddr →
      eval_expr ge e le m a v →
      Mem.storev chunk m vaddr v = some m' →
      step (State f (Sstore chunk addr a) k e le m)
        Events.E0 (State f Sskip k e le m')

  | step_call : ∀ f optid sig a bl k e le m vf vargs fd,
      eval_expr ge e le m a vf →
      eval_exprlist ge e le m bl vargs →
      Globalenvs.Genv.find_funct ge vf = some fd →
      funsig fd = sig →
      step (State f (Scall optid sig a bl) k e le m)
        Events.E0 (Callstate fd vargs (Kcall optid f e le k) m)

  | step_builtin : ∀ f optid ef bl k e le m vargs t vres m',
      eval_exprlist ge e le m bl vargs →
      Events.external_call externalCallSpec ef ge vargs m t vres m' →
      step (State f (Sbuiltin optid ef bl) k e le m)
         t (State f Sskip k e (Cminor.set_optvar optid vres le) m')

  | step_seq : ∀ f s1 s2 k e le m,
      step (State f (Sseq s1 s2) k e le m)
        Events.E0 (State f s1 (Kseq s2 k) e le m)

  | step_ifthenelse : ∀ f a s1 s2 k e le m v b,
      eval_expr ge e le m a v →
      Values.Val.bool_of_val v b →
      step (State f (Sifthenelse a s1 s2) k e le m)
        Events.E0 (State f (if b then s1 else s2) k e le m)

  | step_loop : ∀ f s k e le m,
      step (State f (Sloop s) k e le m)
        Events.E0 (State f s (Kseq (Sloop s) k) e le m)

  | step_block : ∀ f s k e le m,
      step (State f (Sblock s) k e le m)
        Events.E0 (State f s (Kblock k) e le m)

  | step_exit_seq : ∀ f n s k e le m,
      step (State f (Sexit n) (Kseq s k) e le m)
        Events.E0 (State f (Sexit n) k e le m)
  | step_exit_block_0 : ∀ f k e le m,
      step (State f (Sexit 0) (Kblock k) e le m)
        Events.E0 (State f Sskip k e le m)
  | step_exit_block_S : ∀ f n k e le m,
      step (State f (Sexit (n + 1)) (Kblock k) e le m)
        Events.E0 (State f (Sexit n) k e le m)

  | step_switch : ∀ f islong a cases k e le m v n,
      eval_expr ge e le m a v →
      Switch.switch_argument islong v n →
      step (State f (Sswitch islong a cases) k e le m)
        Events.E0 (State f (seq_of_lbl_stmt (select_switch n cases)) k e le m)

  | step_return_0 : ∀ f k e le m m',
      Mem.free_list m (blocks_of_env e) = some m' →
      step (State f (Sreturn none) k e le m)
        Events.E0 (Returnstate .Vundef (call_cont k) m')
  | step_return_1 : ∀ f a k e le m v m',
      eval_expr ge e le m a v →
      Mem.free_list m (blocks_of_env e) = some m' →
      step (State f (Sreturn (some a)) k e le m)
        Events.E0 (Returnstate v (call_cont k) m')
  | step_label : ∀ f lbl s k e le m,
      step (State f (Slabel lbl s) k e le m)
        Events.E0 (State f s k e le m)

  | step_goto : ∀ f lbl k e le m s' k',
      find_label lbl f.fn_body (call_cont k) = some (s', k') →
      step (State f (Sgoto lbl) k e le m)
        Events.E0 (State f s' k' e le m)

  | step_internal_function : ∀ f vargs k m m1 e le,
      Values.Val.has_argtype_list vargs f.fn_sig.sig_args →
      list_norepet (List.map Prod.fst f.fn_vars) →
      list_norepet f.fn_params →
      list_disjoint f.fn_params f.fn_temps →
      alloc_variables empty_env m (fn_vars f) e m1 →
      bind_parameters f.fn_params vargs (create_undef_temps f.fn_temps) = some le →
      step (Callstate (.Internal f) vargs k m)
        Events.E0 (State f f.fn_body k e le m1)

  | step_external_function : ∀ ef vargs k m t vres m',
      Events.external_call externalCallSpec ef ge vargs m t vres m' →
      step (Callstate (.External ef) vargs k m)
         t (Returnstate vres k m')

  | step_return : ∀ v optid f e le k m,
      step (Returnstate v (Kcall optid f e le k) m)
        Events.E0 (State f Sskip k e (Cminor.set_optvar optid v le) m)

end RELSEM

/-- Execution of whole programs are described as sequences of transitions
  from an initial state to a final state.  An initial state is a `Callstate`
  corresponding to the invocation of the ``main'' function of the program
  without arguments and with an empty continuation. -/
inductive initial_state (p : program) : state → Prop where
  | initial_state_intro : ∀ b f m0,
      Globalenvs.Genv.init_mem p = some m0 →
      Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv p) p.prog_main = some b →
      Globalenvs.Genv.find_funct_ptr (Globalenvs.Genv.globalenv p) b = some f →
      funsig f = AST.signature_main →
      initial_state p (Callstate f [] Kstop m0)

/-- A final state is a `Returnstate` with an empty continuation. -/
inductive final_state : state → I32 → Prop where
  | final_state_intro : ∀ r m,
      final_state (Returnstate (.Vint r) Kstop m) r

/-- Wrapping up these definitions in a small-step semantics. -/
def semantics (externalCallSpec : ExtSpec) (p : program) : Smallstep.semantics :=
  Smallstep.Semantics (fun ge => step ge externalCallSpec) (initial_state p) final_state
    (Globalenvs.Genv.globalenv p)

end CompCert.Csharpminor

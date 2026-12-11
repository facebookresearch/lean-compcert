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

import CompCert.backend.Registers
import CompCert.backend.Conventions
import CompCert.common.Smallstep
import CompCert.x86.Op

-- Lean port of CompCert 3.17 backend/LTL.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.LTL

/-! The LTL intermediate language: abstract syntax and semantics.

  LTL (``Location Transfer Language'') is the target language
  for register allocation and the source language for linearization. -/

-- Rocq: Require Import Coqlib Maps.
-- Rocq: Require Import AST Integers Values Events Memory Globalenvs Smallstep.
-- Rocq: Require Import Op Locations Conventions.
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Integers CompCert.Values CompCert.Events
  CompCert.Globalenvs CompCert.Smallstep CompCert.Op CompCert.Locations CompCert.Conventions

/-! # Abstract syntax -/

/-! LTL is close to RTL, but uses machine registers and stack slots
  instead of pseudo-registers.  Also, the nodes of the control-flow
  graph are basic blocks instead of single instructions. -/

abbrev node := positive

inductive instruction : Type where
  | Lop (op: operation) (args: List Machregs.mreg) (res: Machregs.mreg)
  | Lload (chunk: AST.memory_chunk) (addr: addressing) (args: List Machregs.mreg) (dst: Machregs.mreg)
  | Lgetstack (sl: slot) (ofs: Int) (ty: AST.typ) (dst: Machregs.mreg)
  | Lsetstack (src: Machregs.mreg) (sl: slot) (ofs: Int) (ty: AST.typ)
  | Lstore (chunk: AST.memory_chunk) (addr: addressing) (args: List Machregs.mreg) (src: Machregs.mreg)
  | Lcall (sg: AST.signature) (ros: Machregs.mreg ⊕ AST.ident)
  | Ltailcall (sg: AST.signature) (ros: Machregs.mreg ⊕ AST.ident)
  | Lbuiltin (ef: AST.external_function) (args: List (AST.builtin_arg loc)) (res: AST.builtin_res Machregs.mreg)
  | Lbranch (s: node)
  | Lcond (cond: condition) (args: List Machregs.mreg) (s1 s2: node)
  | Ljumptable (arg: Machregs.mreg) (tbl: List node)
  | Lreturn
  deriving Inhabited

abbrev bblock := List instruction

abbrev code : Type := PTree.t bblock

structure function : Type where
  mkfunction ::
  fn_sig: AST.signature
  fn_stacksize: Int
  fn_code: code
  fn_entrypoint: node
  deriving Inhabited

export function (fn_sig fn_stacksize fn_code fn_entrypoint)

abbrev fundef := AST.fundef function

abbrev program := AST.program fundef Unit

def funsig (fd: fundef) :=
  match fd with
  | .Internal f => fn_sig f
  | .External ef => (AST.ef_sig ef)

/-! # Operational semantics -/

abbrev genv := Globalenvs.Genv.t fundef Unit
abbrev locset := Locmap.t

/-- Calling conventions are reflected at the level of location sets
  (environments mapping locations to values) by the following two
  functions.

  `call_regs caller` returns the location set at function entry,
  as a function of the location set `caller` of the calling function.
- Machine registers have the same values as in the caller.
- Incoming stack slots (used for parameter passing) have the same
  values as the corresponding outgoing stack slots (used for argument
  passing) in the caller.
- Local and outgoing stack slots are initialized to undefined values. -/
def call_regs (caller: locset) : locset :=
  fun (l: loc) =>
    match l with
    | .R r => caller (.R r)
    | .S .Local _ofs _ty => .Vundef
    | .S .Incoming ofs ty => caller (.S .Outgoing ofs ty)
    | .S .Outgoing _ofs _ty => .Vundef

/-- `return_regs caller callee` returns the location set after
  a call instruction, as a function of the location set `caller`
  of the caller before the call instruction and of the location
  set `callee` of the callee at the return instruction.
- Callee-save machine registers have the same values as in the caller
  before the call.
- Caller-save machine registers have the same values as in the callee.
- Local and Incoming stack slots have the same values as in the caller.
- Outgoing stack slots are set to Vundef to  reflect the fact that they
  may have been changed by the callee. -/
def return_regs (caller callee: locset) : locset :=
  fun (l: loc) =>
    match l with
    | .R r => if Conventions1.is_callee_save r then caller (.R r) else callee (.R r)
    | .S .Outgoing _ofs _ty => .Vundef
    | .S sl ofs ty => caller (.S sl ofs ty)

/-- `undef_caller_save_regs ls` models the effect of calling
    an external function: caller-save registers and outgoing locations
    can change unpredictably, hence we set them to `Vundef`. -/
def undef_caller_save_regs (ls: locset) : locset :=
  fun (l: loc) =>
    match l with
    | .R r => if Conventions1.is_callee_save r then ls (.R r) else .Vundef
    | .S .Outgoing _ofs _ty => .Vundef
    | .S sl ofs ty => ls (.S sl ofs ty)

/-- LTL execution states. -/
inductive stackframe : Type where
  | Stackframe :
      ∀ (f: function)      -- calling function
        (sp: Values.val)          -- stack pointer in calling function
        (ls: locset)       -- location state in calling function
        (bb: bblock),      -- continuation in calling function
      stackframe

inductive state : Type where
  | State :
      ∀ (stack: List stackframe) -- call stack
        (f: function)            -- function currently executing
        (sp: Values.val)                -- stack pointer
        (pc: node)               -- current program point
        (ls: locset)             -- location state
        (m: Mem.mem),                -- memory state
      state
  | Block :
      ∀ (stack: List stackframe) -- call stack
        (f: function)            -- function currently executing
        (sp: Values.val)                -- stack pointer
        (bb: bblock)             -- current basic block
        (ls: locset)             -- location state
        (m: Mem.mem),                -- memory state
      state
  | Callstate :
      ∀ (stack: List stackframe) -- call stack
        (f: fundef)              -- function to call
        (ls: locset)             -- location state of caller
        (m: Mem.mem),                -- memory state
      state
  | Returnstate :
      ∀ (stack: List stackframe) -- call stack
        (ls: locset)             -- location state of callee
        (m: Mem.mem),                -- memory state
      state

section RELSEM

-- Lean: the external-call specification `S` is the first argument of `step` (ADAPTATIONS BD2).
variable (S : ExtSpec)
variable (ge: genv)

def reglist (rs: locset) (rl: List Machregs.mreg) : List Values.val :=
  List.map (fun r => rs (.R r)) rl

def undef_regs (rl: List Machregs.mreg) (rs: locset) : locset :=
  match rl with
  | [] => rs
  | r1 :: rl => Locmap.set (.R r1) .Vundef (undef_regs rl rs)

def destroyed_by_getstack (s: slot): List Machregs.mreg :=
  match s with
  | .Incoming => [Machregs.temp_for_parent_frame]
  | _        => []

def find_function (ros: Machregs.mreg ⊕ AST.ident) (rs: locset) : Option fundef :=
  match ros with
  | .inl r => Globalenvs.Genv.find_funct ge (rs (.R r))
  | .inr symb =>
      match Globalenvs.Genv.find_symbol ge symb with
      | none => none
      | some b => Globalenvs.Genv.find_funct_ptr ge b

/-- `parent_locset cs` returns the mapping of values for locations
  of the caller function. -/
def parent_locset (stack: List stackframe) : locset :=
  match stack with
  | [] => Locmap.init .Vundef
  | .Stackframe _f _sp ls _bb :: _stack' => ls

-- Lean: constructor binders explicit, Rocq order (ADAPTATIONS BD2).
inductive step : state → Events.trace → state → Prop where
  | exec_start_block : ∀ s f sp pc rs m bb,
      PTree.get pc (fn_code f) = some bb →
      step (.State s f sp pc rs m)
        Events.E0 (.Block s f sp bb rs m)
  | exec_Lop : ∀ s f sp op args res bb rs m v rs',
      eval_operation ge sp op (reglist rs args) m = some v →
      rs' = Locmap.set (.R res) v (undef_regs (Machregs.destroyed_by_op op) rs) →
      step (.Block s f sp (.Lop op args res :: bb) rs m)
        Events.E0 (.Block s f sp bb rs' m)
  | exec_Lload : ∀ s f sp chunk addr args dst bb rs m a v rs',
      eval_addressing ge sp addr (reglist rs args) = some a →
      Mem.loadv chunk m a = some v →
      rs' = Locmap.set (.R dst) v (undef_regs (Machregs.destroyed_by_load chunk addr) rs) →
      step (.Block s f sp (.Lload chunk addr args dst :: bb) rs m)
        Events.E0 (.Block s f sp bb rs' m)
  | exec_Lgetstack : ∀ s f sp sl ofs ty dst bb rs m rs',
      rs' = Locmap.set (.R dst) (rs (.S sl ofs ty)) (undef_regs (destroyed_by_getstack sl) rs) →
      step (.Block s f sp (.Lgetstack sl ofs ty dst :: bb) rs m)
        Events.E0 (.Block s f sp bb rs' m)
  | exec_Lsetstack : ∀ s f sp src sl ofs ty bb rs m rs',
      rs' = Locmap.set (.S sl ofs ty) (rs (.R src)) (undef_regs (Machregs.destroyed_by_setstack ty) rs) →
      step (.Block s f sp (.Lsetstack src sl ofs ty :: bb) rs m)
        Events.E0 (.Block s f sp bb rs' m)
  | exec_Lstore : ∀ s f sp chunk addr args src bb rs m a rs' m',
      eval_addressing ge sp addr (reglist rs args) = some a →
      Mem.storev chunk m a (rs (.R src)) = some m' →
      rs' = undef_regs (Machregs.destroyed_by_store chunk addr) rs →
      step (.Block s f sp (.Lstore chunk addr args src :: bb) rs m)
        Events.E0 (.Block s f sp bb rs' m')
  | exec_Lcall : ∀ s f sp sig ros bb rs m fd,
      find_function ge ros rs = some fd →
      funsig fd = sig →
      step (.Block s f sp (.Lcall sig ros :: bb) rs m)
        Events.E0 (.Callstate (.Stackframe f sp rs bb :: s) fd rs m)
  | exec_Ltailcall : ∀ s f sp sig ros bb rs m fd rs' m',
      rs' = return_regs (parent_locset s) rs →
      find_function ge ros rs' = some fd →
      funsig fd = sig →
      Mem.free m sp 0 f.fn_stacksize = some m' →
      step (.Block s f (.Vptr sp Ptrofs.zero) (.Ltailcall sig ros :: bb) rs m)
        Events.E0 (.Callstate s fd rs' m')
  | exec_Lbuiltin : ∀ s f sp ef args res bb rs m vargs t vres rs' m',
      Events.eval_builtin_args (ge : Globalenvs.Senv.t) rs sp m args vargs →
      Events.external_call S ef ge vargs m t vres m' →
      rs' = Locmap.setres res vres (undef_regs (Machregs.destroyed_by_builtin ef) rs) →
      step (.Block s f sp (.Lbuiltin ef args res :: bb) rs m)
         t (.Block s f sp bb rs' m')
  | exec_Lbranch : ∀ s f sp pc bb rs m,
      step (.Block s f sp (.Lbranch pc :: bb) rs m)
        Events.E0 (.State s f sp pc rs m)
  | exec_Lcond : ∀ s f sp cond args pc1 pc2 bb rs b pc rs' m,
      eval_condition cond (reglist rs args) m = some b →
      pc = (if b then pc1 else pc2) →
      rs' = undef_regs (Machregs.destroyed_by_cond cond) rs →
      step (.Block s f sp (.Lcond cond args pc1 pc2 :: bb) rs m)
        Events.E0 (.State s f sp pc rs' m)
  | exec_Ljumptable : ∀ s f sp arg tbl bb rs m n pc rs',
      rs (.R arg) = .Vint n →
      list_nth_z tbl (Int.unsigned n) = some pc →
      rs' = undef_regs (Machregs.destroyed_by_jumptable) rs →
      step (.Block s f sp (.Ljumptable arg tbl :: bb) rs m)
        Events.E0 (.State s f sp pc rs' m)
  | exec_Lreturn : ∀ s f sp bb rs m m',
      Mem.free m sp 0 f.fn_stacksize = some m' →
      step (.Block s f (.Vptr sp Ptrofs.zero) (.Lreturn :: bb) rs m)
        Events.E0 (.Returnstate s (return_regs (parent_locset s) rs) m')
  | exec_function_internal : ∀ s f rs m m' sp rs',
      Mem.alloc m 0 f.fn_stacksize = (m', sp) →
      rs' = undef_regs Machregs.destroyed_at_function_entry (call_regs rs) →
      step (.Callstate s (.Internal f) rs m)
        Events.E0 (.State s f (.Vptr sp Ptrofs.zero) f.fn_entrypoint rs' m')
  | exec_function_external : ∀ s ef t args res rs m rs' m',
      args = List.map (fun p => Locmap.getpair p rs) (Conventions1.loc_arguments (AST.ef_sig ef)) →
      Events.external_call S ef ge args m t res m' →
      rs' = Locmap.setpair (Conventions1.loc_result (AST.ef_sig ef)) res (undef_caller_save_regs rs) →
      step (.Callstate s (.External ef) rs m)
         t (.Returnstate s rs' m')
  | exec_return : ∀ f sp rs1 bb s rs m,
      step (.Returnstate (.Stackframe f sp rs1 bb :: s) rs m)
        Events.E0 (.Block s f sp bb rs m)

end RELSEM

/-- Execution of a whole program boils down to invoking its main
  function.  The result of the program is the return value of the
  main function, to be found in the machine register dictated
  by the calling conventions. -/
inductive initial_state (p: program): state → Prop where
  -- Lean: Rocq's `let ge := Genv.globalenv p in` is unfolded.
  | initial_state_intro : ∀ b f m0,
      Globalenvs.Genv.init_mem p = some m0 →
      Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv p) p.prog_main = some b →
      Globalenvs.Genv.find_funct_ptr (Globalenvs.Genv.globalenv p) b = some f →
      funsig f = AST.signature_main →
      initial_state p (.Callstate [] f (Locmap.init .Vundef) m0)

inductive final_state: state → I32 → Prop where
  | final_state_intro : ∀ rs m retcode,
      Locmap.getpair (AST.map_rpair loc.R (Conventions1.loc_result AST.signature_main)) rs = .Vint retcode →
      final_state (.Returnstate [] rs m) retcode

-- Lean: the extra first argument `S : ExtSpec` is the external-call semantics (Rocq's `Parameter`s
-- of Events.v); the record is Rocq's `Semantics` (common/Smallstep.lean).
def semantics (S : ExtSpec) (p: program) : Smallstep.semantics :=
  Smallstep.Semantics (step S) (initial_state p) final_state (Globalenvs.Genv.globalenv p)

/-! # Operations over LTL -/

/-- Computation of the possible successors of a block.
  This is used in particular for dataflow analyses. -/
def successors_block (b: bblock) : List node :=
  match b with
  | [] => []                          -- should never happen
  | .Ltailcall _ _ :: _ => []
  | .Lbranch s :: _ => [s]
  | .Lcond _ _ s1 s2 :: _ => [s1, s2]
  | .Ljumptable _ tbl :: _ => tbl
  | .Lreturn :: _ => []
  | _instr :: b' => successors_block b'

end CompCert.LTL

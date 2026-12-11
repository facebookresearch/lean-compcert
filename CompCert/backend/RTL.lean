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
import CompCert.backend.Registers
import CompCert.common.Smallstep
import CompCert.common.Globalenvs
import CompCert.x86.Op
import CompCert.lean.support.ExtSpecTraceProps

-- Lean port of CompCert 3.17 backend/RTL.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.RTL

/-! The RTL intermediate language: abstract syntax and semantics.

  RTL stands for "Register Transfer Language". This is the first
  intermediate language after Cminor and CminorSel. -/

-- Rocq: Require Import Coqlib Maps.
-- Rocq: Require Import AST Linking Integers Values Builtins Events Memory Globalenvs Smallstep.
-- Rocq: Require Import Op Registers.
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Linking CompCert.Integers CompCert.Values
  CompCert.Builtins CompCert.Events CompCert.Globalenvs CompCert.Smallstep CompCert.Op
  CompCert.Registers

/-! # Abstract syntax -/

/-- RTL is organized as instructions, functions and programs.
  Instructions correspond roughly to elementary instructions of the
  target processor, but take their arguments and leave their results
  in pseudo-registers (also called temporaries in textbooks).
  Infinitely many pseudo-registers are available, and each function
  has its own set of pseudo-registers, unaffected by function calls.

  Instructions are organized as a control-flow graph: a function is
  a finite map from ``nodes'' (abstract program points) to instructions,
  and each instruction lists explicitly the nodes of its successors. -/

abbrev node := positive

inductive instruction : Type where
  /-- No operation -- just branch to the successor. -/
  | Inop : node → instruction
  /-- `Iop op args dest succ` performs the arithmetic operation `op`
          over the values of registers `args`, stores the result in `dest`,
          and branches to `succ`. -/
  | Iop : operation → List reg → reg → node → instruction
  /-- `Iload chunk addr args dest succ` loads a `chunk` quantity from
          the address determined by the addressing mode `addr` and the
          values of the `args` registers, stores the quantity just read
          into `dest`, and branches to `succ`. -/
  | Iload : AST.memory_chunk → addressing → List reg → reg → node → instruction
  /-- `Istore chunk addr args src succ` stores the value of register
          `src` in the `chunk` quantity at the
          the address determined by the addressing mode `addr` and the
          values of the `args` registers, then branches to `succ`. -/
  | Istore : AST.memory_chunk → addressing → List reg → reg → node → instruction
  /-- `Icall sig fn args dest succ` invokes the function determined by
          `fn` (either a function pointer found in a register or a
          function name), giving it the values of registers `args`
          as arguments.  It stores the return value in `dest` and branches
          to `succ`. -/
  | Icall : AST.signature → reg ⊕ AST.ident → List reg → reg → node → instruction
  /-- `Itailcall sig fn args` performs a function invocation
          in tail-call position.  -/
  | Itailcall : AST.signature → reg ⊕ AST.ident → List reg → instruction
  /-- `Ibuiltin ef args dest succ` calls the built-in function
          identified by `ef`, giving it the values of `args` as arguments.
          It stores the return value in `dest` and branches to `succ`. -/
  | Ibuiltin : AST.external_function → List (AST.builtin_arg reg) → AST.builtin_res reg → node → instruction
  /-- `Icond cond args ifso ifnot` evaluates the boolean condition
          `cond` over the values of registers `args`.  If the condition
          is true, it transitions to `ifso`.  If the condition is false,
          it transitions to `ifnot`. -/
  | Icond : condition → List reg → node → node → instruction
  /-- `Ijumptable arg tbl` transitions to the node that is the `n`-th
          element of the list `tbl`, where `n` is the unsigned integer
          value of register `arg`. -/
  | Ijumptable : reg → List node → instruction
  /-- `Ireturn` terminates the execution of the current function
          (it has no successor).  It returns the value of the given
          register, or `Vundef` if none is given. -/
  | Ireturn : Option reg → instruction
  deriving Inhabited

abbrev code : Type := PTree.t instruction

structure function : Type where
  mkfunction ::
  fn_sig : AST.signature
  fn_params : List reg
  fn_stacksize : Int
  fn_code : code
  fn_entrypoint : node
  deriving Inhabited

export function (fn_sig fn_params fn_stacksize fn_code fn_entrypoint)

/-! A function description comprises a control-flow graph (CFG) `fn_code`
    (a partial finite mapping from nodes to instructions).  As in Cminor,
    `fn_sig` is the function signature and `fn_stacksize` the number of bytes
    for its stack-allocated activation record.  `fn_params` is the list
    of registers that are bound to the values of arguments at call time.
    `fn_entrypoint` is the node of the first instruction of the function
    in the CFG. -/

abbrev fundef := AST.fundef function

abbrev program := AST.program fundef Unit

def funsig (fd: fundef) :=
  match fd with
  | .Internal f => fn_sig f
  | .External ef => (AST.ef_sig ef)

/-! # Operational semantics -/

abbrev genv := Globalenvs.Genv.t fundef Unit
abbrev regset := Regmap.t Values.val

def init_regs (vl: List Values.val) (rl: List reg) : regset :=
  match rl, vl with
  | r1 :: rs, v1 :: vs => Regmap.set r1 v1 (init_regs vs rs)
  | _, _ => Regmap.init .Vundef

/-- The dynamic semantics of RTL is given in small-step style, as a
  set of transitions between states.  A state captures the current
  point in the execution.  Three kinds of states appear in the transitions:

- `State cs f sp pc rs m` describes an execution point within a function.
  `f` is the current function.
  `sp` is the pointer to the stack block for its current activation
     (as in Cminor).
  `pc` is the current program point (CFG node) within the code `c`.
  `rs` gives the current values for the pseudo-registers.
  `m` is the current memory state.
- `Callstate cs f args m` is an intermediate state that appears during
  function calls.
  `f` is the function definition that we are calling.
  `args` (a list of values) are the arguments for this call.
  `m` is the current memory state.
- `Returnstate cs v m` is an intermediate state that appears when a
  function terminates and returns to its caller.
  `v` is the return value and `m` the current memory state.

In all three kinds of states, the `cs` parameter represents the call stack.
It is a list of frames `Stackframe res f sp pc rs`.  Each frame represents
a function call in progress.
`res` is the pseudo-register that will receive the result of the call.
`f` is the calling function.
`sp` is its stack pointer.
`pc` is the program point for the instruction that follows the call.
`rs` is the state of registers in the calling function. -/

inductive stackframe : Type where
  | Stackframe :
      ∀ (res: reg)            -- where to store the result
        (f: function)         -- calling function
        (sp: Values.val)             -- stack pointer in calling function
        (pc: node)            -- program point in calling function
        (rs: regset),         -- register state in calling function
      stackframe
  deriving Inhabited

inductive state : Type where
  | State :
      ∀ (stack: List stackframe) -- call stack
        (f: function)            -- current function
        (sp: Values.val)                -- stack pointer
        (pc: node)               -- current program point in `c`
        (rs: regset)             -- register state
        (m: Mem.mem),                -- memory state
      state
  | Callstate :
      ∀ (stack: List stackframe) -- call stack
        (f: fundef)              -- function to call
        (args: List Values.val)         -- arguments to the call
        (m: Mem.mem),                -- memory state
      state
  | Returnstate :
      ∀ (stack: List stackframe) -- call stack
        (v: Values.val)                 -- return value for the call
        (m: Mem.mem),                -- memory state
      state
  deriving Inhabited

section RELSEM

-- Lean: Rocq's `external_call` is a global parameter; the port's semantics is parameterised by the
-- external-call specification `S`, the first argument of `step` (ADAPTATIONS.md).
variable (S : ExtSpec)
variable (ge: genv)

def find_function
      (ros: reg ⊕ AST.ident) (rs: regset) : Option fundef :=
  match ros with
  | .inl r => Globalenvs.Genv.find_funct ge rs#r
  | .inr symb =>
      match Globalenvs.Genv.find_symbol ge symb with
      | none => none
      | some b => Globalenvs.Genv.find_funct_ptr ge b

-- Lean: kept public, used outside this file: several hundred sites in the proofs of Renumberproof,
-- CSEproof, Deadcodeproof, Constpropproof, Tailcallproof and x86/ConstpropOpproof (where Rocq writes
-- `rs##args`).
/-- Lean-only: Rocq's notation `rs##args` as a function. -/
@[inline] def regs (rs : regset) (args : List reg) : List Values.val :=
  args.map rs.get

/-- The transitions are presented as an inductive predicate
  `step ge st1 t st2`, where `ge` is the global environment,
  `st1` the initial state, `st2` the final state, and `t` the trace
  of system calls performed during this transition. -/

-- Lean: the constructor binders are explicit, as in the previous port (the port's proofs pass them
-- positionally), see ADAPTATIONS.md.
inductive step : state → Events.trace → state → Prop where
  | exec_Inop :
      ∀ s f sp pc rs m pc',
      PTree.get pc (fn_code f) = some (.Inop pc') →
      step (.State s f sp pc rs m)
        Events.E0 (.State s f sp pc' rs m)
  | exec_Iop :
      ∀ s f sp pc rs m op args res pc' v,
      PTree.get pc (fn_code f) = some (.Iop op args res pc') →
      eval_operation ge sp op rs##args m = some v →
      step (.State s f sp pc rs m)
        Events.E0 (.State s f sp pc' (rs#res <- v) m)
  | exec_Iload :
      ∀ s f sp pc rs m chunk addr args dst pc' a v,
      PTree.get pc (fn_code f) = some (.Iload chunk addr args dst pc') →
      eval_addressing ge sp addr rs##args = some a →
      Mem.loadv chunk m a = some v →
      step (.State s f sp pc rs m)
        Events.E0 (.State s f sp pc' (rs#dst <- v) m)
  | exec_Istore :
      ∀ s f sp pc rs m chunk addr args src pc' a m',
      PTree.get pc (fn_code f) = some (.Istore chunk addr args src pc') →
      eval_addressing ge sp addr rs##args = some a →
      Mem.storev chunk m a rs#src = some m' →
      step (.State s f sp pc rs m)
        Events.E0 (.State s f sp pc' rs m')
  | exec_Icall :
      ∀ s f sp pc rs m sig ros args res pc' fd,
      PTree.get pc (fn_code f) = some (.Icall sig ros args res pc') →
      find_function ge ros rs = some fd →
      funsig fd = sig →
      step (.State s f sp pc rs m)
        Events.E0 (.Callstate (.Stackframe res f sp pc' rs :: s) fd rs##args m)
  | exec_Itailcall :
      ∀ s f stk pc rs m sig ros args fd m',
      PTree.get pc (fn_code f) = some (.Itailcall sig ros args) →
      find_function ge ros rs = some fd →
      funsig fd = sig →
      Mem.free m stk 0 f.fn_stacksize = some m' →
      step (.State s f (.Vptr stk Ptrofs.zero) pc rs m)
        Events.E0 (.Callstate s fd rs##args m')
  | exec_Ibuiltin :
      ∀ s f sp pc rs m ef args res pc' vargs t vres m',
      PTree.get pc (fn_code f) = some (.Ibuiltin ef args res pc') →
      Events.eval_builtin_args (ge : Globalenvs.Senv.t) (fun r => rs#r) sp m args vargs →
      Events.external_call S ef ge vargs m t vres m' →
      step (.State s f sp pc rs m)
         t (.State s f sp pc' (regmap_setres res vres rs) m')
  | exec_Icond :
      ∀ s f sp pc rs m cond args ifso ifnot b pc',
      PTree.get pc (fn_code f) = some (.Icond cond args ifso ifnot) →
      eval_condition cond rs##args m = some b →
      pc' = (if b then ifso else ifnot) →
      step (.State s f sp pc rs m)
        Events.E0 (.State s f sp pc' rs m)
  | exec_Ijumptable :
      ∀ s f sp pc rs m arg tbl n pc',
      PTree.get pc (fn_code f) = some (.Ijumptable arg tbl) →
      rs#arg = .Vint n →
      list_nth_z tbl (Int.unsigned n) = some pc' →
      step (.State s f sp pc rs m)
        Events.E0 (.State s f sp pc' rs m)
  | exec_Ireturn :
      ∀ s f stk pc rs m or m',
      PTree.get pc (fn_code f) = some (.Ireturn or) →
      Mem.free m stk 0 f.fn_stacksize = some m' →
      step (.State s f (.Vptr stk Ptrofs.zero) pc rs m)
        Events.E0 (.Returnstate s (regmap_optget or .Vundef rs) m')
  | exec_function_internal :
      ∀ s f args m m' stk,
      Values.Val.has_argtype_list args f.fn_sig.sig_args →
      Mem.alloc m 0 f.fn_stacksize = (m', stk) →
      step (.Callstate s (.Internal f) args m)
        Events.E0 (.State s
                  f
                  (.Vptr stk Ptrofs.zero)
                  f.fn_entrypoint
                  (init_regs args f.fn_params)
                  m')
  | exec_function_external :
      ∀ s ef args res t m m',
      Events.external_call S ef ge args m t res m' →
      step (.Callstate s (.External ef) args m)
         t (.Returnstate s res m')
  | exec_return :
      ∀ res f sp pc rs s vres m,
      step (.Returnstate (.Stackframe res f sp pc rs :: s) vres m)
        Events.E0 (.State s f sp pc (rs#res <- vres) m)

theorem exec_Iop' :
  ∀ s f sp pc rs m op args res pc' rs' v,
  PTree.get pc (fn_code f) = some (.Iop op args res pc') →
  eval_operation ge sp op rs##args m = some v →
  rs' = (rs#res <- v) →
  step S ge (.State s f sp pc rs m)
    Events.E0 (.State s f sp pc' rs' m) := by
  intro s f sp pc rs m op args res pc' rs' v h1 h2 h3
  subst rs'; exact .exec_Iop _ _ _ _ _ _ _ _ _ _ _ h1 h2

theorem exec_Iload' :
  ∀ s f sp pc rs m chunk addr args dst pc' rs' a v,
  PTree.get pc (fn_code f) = some (.Iload chunk addr args dst pc') →
  eval_addressing ge sp addr rs##args = some a →
  Mem.loadv chunk m a = some v →
  rs' = (rs#dst <- v) →
  step S ge (.State s f sp pc rs m)
    Events.E0 (.State s f sp pc' rs' m) := by
  intro s f sp pc rs m chunk addr args dst pc' rs' a v h1 h2 h3 h4
  subst rs'; exact .exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3

end RELSEM

/-- Execution of whole programs are described as sequences of transitions
  from an initial state to a final state.  An initial state is a `Callstate`
  corresponding to the invocation of the ``main'' function of the program
  without arguments and with an empty call stack. -/

inductive initial_state (p: program): state → Prop where
  -- Lean: Rocq's `let ge := Genv.globalenv p in` is unfolded.
  | initial_state_intro : ∀ b f m0,
      Globalenvs.Genv.init_mem p = some m0 →
      Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv p) p.prog_main = some b →
      Globalenvs.Genv.find_funct_ptr (Globalenvs.Genv.globalenv p) b = some f →
      funsig f = AST.signature_main →
      initial_state p (.Callstate [] f [] m0)

/-- A final state is a `Returnstate` with an empty call stack. -/
inductive final_state: state → I32 → Prop where
  | final_state_intro : ∀ r m,
      final_state (.Returnstate [] (.Vint r) m) r

/-- The small-step semantics for a program. -/
-- Lean: the extra first argument `S : ExtSpec` is the external-call semantics (Rocq's `Parameter`s
-- of Events.v); the record is Rocq's `Semantics` (common/Smallstep.lean).
def semantics (S : ExtSpec) (p: program) : Smallstep.semantics :=
  Smallstep.Semantics (step S) (initial_state p) final_state (Globalenvs.Genv.globalenv p)

-- Lean: the port's single-event property of `S` is a hypothesis (Rocq: `external_call_trace_length`
-- is an axiom of `external_call`).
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
  ∀ (p: program), Smallstep.receptive (semantics S p) := by
  intro p
  refine ⟨?_, semanticsSingleEvents S hSingle p⟩
  intro s t1 s1 t2 h hmatch
  change step S (Globalenvs.Genv.globalenv p) s t1 s1 at h
  change Events.match_traces (Globalenvs.Genv.to_senv (Globalenvs.Genv.globalenv p)) t1 t2 at hmatch
  show ∃ s2, step S (Globalenvs.Genv.globalenv p) s t2 s2
  have hwf : Globalenvs.Senv.Wf (Globalenvs.Genv.to_senv (Globalenvs.Genv.globalenv p)) := Globalenvs.Genv.globalenv_to_senv_wf p
  have H0 : t1 = Events.E0 → ∃ s2, step S (Globalenvs.Genv.globalenv p) s t2 s2 := by
    intro ht; subst ht; cases hmatch; exact ⟨s1, h⟩
  cases h with
  | exec_Ibuiltin s f sp pc rs m ef args res pc' vargs t vres m' h1 h2 h3 =>
      obtain ⟨vres2, m2, EC2⟩ :=
        Events.external_call_receptive_props _ hExternal ef _ vargs m t1 vres m' t2 hwf h3 hmatch
      exact ⟨_, .exec_Ibuiltin s f sp pc rs m ef args res pc' vargs t2 vres2 m2 h1 h2 EC2⟩
  | exec_function_external s ef args res t m m' h1 =>
      obtain ⟨vres2, m2, EC2⟩ :=
        Events.external_call_receptive_props _ hExternal ef _ args m t1 res m' t2 hwf h1 hmatch
      exact ⟨_, .exec_function_external s ef args vres2 t2 m m2 EC2⟩
  | _ => exact H0 rfl

/-! # Operations on RTL abstract syntax -/

/-! Transformation of a RTL function instruction by instruction.
  This applies a given transformation function to all instructions
  of a function and constructs a transformed function from that. -/

section TRANSF

variable (transf: node → instruction → instruction)

def transf_function (f: function) : function :=
  function.mkfunction
    f.fn_sig
    f.fn_params
    f.fn_stacksize
    (PTree.map transf f.fn_code)
    f.fn_entrypoint

end TRANSF

/-- Computation of the possible successors of an instruction.
  This is used in particular for dataflow analyses. -/
def successors_instr (i: instruction) : List node :=
  match i with
  | .Inop s => [s]
  | .Iop _op _args _res s => [s]
  | .Iload _chunk _addr _args _dst s => [s]
  | .Istore _chunk _addr _args _src s => [s]
  | .Icall _sig _ros _args _res s => [s]
  | .Itailcall _sig _ros _args => []
  | .Ibuiltin _ef _args _res s => [s]
  | .Icond _cond _args ifso ifnot => [ifso, ifnot]
  | .Ijumptable _arg tbl => tbl
  | .Ireturn _optarg => []

def successors_map (f: function) : PTree.t (List node) :=
  PTree.map1 successors_instr f.fn_code

/-- The registers used by an instruction -/
def instr_uses (i: instruction) : List reg :=
  match i with
  | .Inop _s => []
  | .Iop _op args _res _s => args
  | .Iload _chunk _addr args _dst _s => args
  | .Istore _chunk _addr args src _s => src :: args
  | .Icall _sig (.inl r) args _res _s => r :: args
  | .Icall _sig (.inr _id) args _res _s => args
  | .Itailcall _sig (.inl r) args => r :: args
  | .Itailcall _sig (.inr _id) args => args
  | .Ibuiltin _ef args _res _s => AST.params_of_builtin_args args
  | .Icond _cond args _ifso _ifnot => args
  | .Ijumptable arg _tbl => [arg]
  | .Ireturn none => []
  | .Ireturn (some arg) => [arg]

/-- The register defined by an instruction, if any -/
def instr_defs (i: instruction) : Option reg :=
  match i with
  | .Inop _s => none
  | .Iop _op _args res _s => some res
  | .Iload _chunk _addr _args dst _s => some dst
  | .Istore _chunk _addr _args _src _s => none
  | .Icall _sig _ros _args res _s => some res
  | .Itailcall _sig _ros _args => none
  | .Ibuiltin _ef _args res _s =>
      match res with | .BR r => some r | _ => none
  | .Icond _cond _args _ifso _ifnot => none
  | .Ijumptable _arg _tbl => none
  | .Ireturn _optarg => none

/-- Maximum PC (node number) in the CFG of a function.  All nodes of
  the CFG of `f` are between 1 and `max_pc_function f` (inclusive). -/
def max_pc_function (f: function) :=
  PTree.fold (fun m pc _i => max m pc) f.fn_code 1

-- Lean: helper for the PTree folds of this file (Rocq uses `PTree_Properties.fold_rec`).
private theorem fold_entries_bound {A : Type} (g : positive → positive → A → positive)
    (hg : ∀ a k x, a ≤ g a k x) (r : positive) :
    ∀ (entries : List (positive × A)) (a : positive),
    (r ≤ a ∨ ∃ (k : positive) (x : A), (k, x) ∈ entries ∧ ∀ a', r ≤ g a' k x) →
    r ≤ entries.foldl (fun acc (kx : positive × A) => g acc kx.1 kx.2) a := by
  intro entries
  induction entries with
  | nil =>
      intro a h
      rcases h with h | ⟨k, x, hm, _⟩
      · exact h
      · simp at hm
  | cons e entries ih =>
      intro a h
      simp only [List.foldl_cons]
      apply ih
      rcases h with h | ⟨k, x, hm, hb⟩
      · exact .inl (Nat.le_trans h (hg a e.1 e.2))
      · rcases List.mem_cons.mp hm with he | hm
        · subst he; exact .inl (hb a)
        · exact .inr ⟨k, x, hm, hb⟩

private theorem fold_bound {A : Type} (g : positive → positive → A → positive)
    (hg : ∀ a k x, a ≤ g a k x) (r : positive) (m : PTree.t A) (a : positive)
    (h : r ≤ a ∨ ∃ (k : positive) (x : A), PTree.get k m = some x ∧ ∀ a', r ≤ g a' k x) :
    r ≤ PTree.fold g m a := by
  unfold PTree.fold
  apply fold_entries_bound g hg r
  rcases h with h | ⟨k, x, hm, hb⟩
  · exact .inl h
  · exact .inr ⟨k, x, PTree.elements_correct _ _ _ hm, hb⟩

theorem max_pc_function_sound :
  ∀ f pc i, PTree.get pc f.fn_code = some i → Ple pc (max_pc_function f) := by
  intro f pc i h
  exact fold_bound (fun m pc _i => max m pc) (fun _ _ _ => Nat.le_max_left _ _) pc _ 1
    (.inr ⟨pc, i, h, fun _ => Nat.le_max_right _ _⟩)

/-- Maximum pseudo-register mentioned in a function.  All results or arguments
  of an instruction of `f`, as well as all parameters of `f`, are between
  1 and `max_reg_function` (inclusive). -/
def max_reg_instr (m: positive) (_pc: node) (i: instruction) :=
  match i with
  | .Inop _s => m
  | .Iop _op args res _s => List.foldl max (max res m) args
  | .Iload _chunk _addr args dst _s => List.foldl max (max dst m) args
  | .Istore _chunk _addr args src _s => List.foldl max (max src m) args
  | .Icall _sig (.inl r) args res _s => List.foldl max (max r (max res m)) args
  | .Icall _sig (.inr _id) args res _s => List.foldl max (max res m) args
  | .Itailcall _sig (.inl r) args => List.foldl max (max r m) args
  | .Itailcall _sig (.inr _id) args => List.foldl max m args
  | .Ibuiltin _ef args res _s =>
      List.foldl max
        (List.foldl max m (AST.params_of_builtin_res res)) (AST.params_of_builtin_args args)
  | .Icond _cond args _ifso _ifnot => List.foldl max m args
  | .Ijumptable arg _tbl => max arg m
  | .Ireturn none => m
  | .Ireturn (some arg) => max arg m

def max_reg_function (f: function) :=
  max
    (PTree.fold max_reg_instr f.fn_code 1)
    (List.foldl max 1 f.fn_params)

-- Lean: Rocq's local assertion `X` of the proofs below.
private theorem fold_left_max_bound {r : positive} :
    ∀ (l : List positive) (n : positive), r ∈ l ∨ r ≤ n → r ≤ List.foldl max n l := by
  intro l
  induction l with
  | nil => intro n h; rcases h with h | h; · simp at h
           · exact h
  | cons a l ih =>
      intro n h
      simp only [List.foldl_cons]
      apply ih
      rcases h with h | h
      · rcases List.mem_cons.mp h with h | h
        · subst h; right; extlia
        · left; exact h
      · right; extlia

theorem max_reg_instr_ge :
  ∀ m pc i, Ple m (max_reg_instr m pc i) := by
  intro m pc i
  unfold Ple
  cases i with
  | Inop => exact Nat.le_refl _
  | Iop _ args res _ => exact fold_left_max_bound args _ (.inr (by extlia))
  | Iload _ _ args res _ => exact fold_left_max_bound args _ (.inr (by extlia))
  | Istore _ _ args res _ => exact fold_left_max_bound args _ (.inr (by extlia))
  | Icall _ ros args res _ =>
      cases ros with
      | inl r => exact fold_left_max_bound args _ (.inr (by extlia))
      | inr => exact fold_left_max_bound args _ (.inr (by extlia))
  | Itailcall _ ros args =>
      cases ros with
      | inl r => exact fold_left_max_bound args _ (.inr (by extlia))
      | inr => exact fold_left_max_bound args _ (.inr (by extlia))
  | Ibuiltin _ args res _ =>
      exact fold_left_max_bound _ _ (.inr (fold_left_max_bound _ _ (.inr (Nat.le_refl _))))
  | Icond _ args _ _ => exact fold_left_max_bound args _ (.inr (Nat.le_refl _))
  | Ijumptable arg _ => exact Nat.le_max_right _ _
  | Ireturn o =>
      cases o with
      | none => exact Nat.le_refl _
      | some arg => exact Nat.le_max_right _ _

theorem max_reg_instr_def :
  ∀ m pc i r, instr_defs i = some r → Ple r (max_reg_instr m pc i) := by
  intro m pc i r h
  unfold Ple
  cases i with
  | Iop _ args res _ =>
      simp only [instr_defs, Option.some.injEq] at h; subst h
      exact fold_left_max_bound args _ (.inr (by extlia))
  | Iload _ _ args res _ =>
      simp only [instr_defs, Option.some.injEq] at h; subst h
      exact fold_left_max_bound args _ (.inr (by extlia))
  | Icall _ ros args res _ =>
      simp only [instr_defs, Option.some.injEq] at h; subst h
      cases ros with
      | inl r' => exact fold_left_max_bound args _ (.inr (by extlia))
      | inr => exact fold_left_max_bound args _ (.inr (by extlia))
  | Ibuiltin _ args res _ =>
      cases res with
      | BR r' =>
          simp only [instr_defs, Option.some.injEq] at h; subst h
          exact fold_left_max_bound _ _ (.inr (fold_left_max_bound [r'] m
            (.inl (List.mem_singleton.mpr rfl))))
      | BR_none => simp [instr_defs] at h
      | BR_splitlong => simp [instr_defs] at h
  | _ => simp [instr_defs] at h

theorem max_reg_instr_uses :
  ∀ m pc i r, r ∈ instr_uses i → Ple r (max_reg_instr m pc i) := by
  intro m pc i r h
  unfold Ple
  cases i with
  | Inop => simp [instr_uses] at h
  | Iop _ args res _ => exact fold_left_max_bound args _ (.inl h)
  | Iload _ _ args res _ => exact fold_left_max_bound args _ (.inl h)
  | Istore _ _ args src _ =>
      simp only [instr_uses, List.mem_cons] at h
      apply fold_left_max_bound args
      rcases h with h | h
      · subst h; right; extlia
      · left; exact h
  | Icall _ ros args res _ =>
      cases ros with
      | inl r' =>
          simp only [instr_uses, List.mem_cons] at h
          apply fold_left_max_bound args
          rcases h with h | h
          · subst h; right; extlia
          · left; exact h
      | inr => exact fold_left_max_bound args _ (.inl h)
  | Itailcall _ ros args =>
      cases ros with
      | inl r' =>
          simp only [instr_uses, List.mem_cons] at h
          apply fold_left_max_bound args
          rcases h with h | h
          · subst h; right; extlia
          · left; exact h
      | inr => exact fold_left_max_bound args _ (.inl h)
  | Ibuiltin _ args res _ => exact fold_left_max_bound _ _ (.inl h)
  | Icond _ args _ _ => exact fold_left_max_bound args _ (.inl h)
  | Ijumptable arg _ =>
      simp only [instr_uses, List.mem_singleton] at h; subst h
      exact Nat.le_max_left _ _
  | Ireturn o =>
      cases o with
      | none => simp [instr_uses] at h
      | some arg =>
          simp only [instr_uses, List.mem_singleton] at h; subst h
          exact Nat.le_max_left _ _

theorem max_reg_function_def :
  ∀ f pc i r,
  PTree.get pc f.fn_code = some i → instr_defs i = some r → Ple r (max_reg_function f) := by
  intro f pc i r h1 h2
  have : r ≤ PTree.fold max_reg_instr f.fn_code 1 :=
    fold_bound max_reg_instr max_reg_instr_ge r _ 1
      (.inr ⟨pc, i, h1, fun a => max_reg_instr_def a pc i r h2⟩)
  exact Nat.le_trans this (Nat.le_max_left _ _)

theorem max_reg_function_use :
  ∀ f pc i r,
  PTree.get pc f.fn_code = some i → r ∈ instr_uses i → Ple r (max_reg_function f) := by
  intro f pc i r h1 h2
  have : r ≤ PTree.fold max_reg_instr f.fn_code 1 :=
    fold_bound max_reg_instr max_reg_instr_ge r _ 1
      (.inr ⟨pc, i, h1, fun a => max_reg_instr_uses a pc i r h2⟩)
  exact Nat.le_trans this (Nat.le_max_left _ _)

theorem max_reg_function_params :
  ∀ f r, r ∈ f.fn_params → Ple r (max_reg_function f) := by
  intro f r h
  have : r ≤ List.foldl max 1 f.fn_params := fold_left_max_bound _ _ (.inl h)
  exact Nat.le_trans this (Nat.le_max_right _ _)

/-- Recognition of function calls to runtime functions with known semantics. -/
abbrev defmap := PTree.t (AST.globdef fundef Unit)

def is_known_runtime_function (dm: defmap) (ros: reg ⊕ AST.ident) : Option Builtins.builtin_function :=
  match ros with
  | .inl _r => none
  | .inr id =>
      match PTree.get id dm with
      | some (.Gfun (.External (.EF_runtime name sg))) => Builtins.lookup_builtin_function name sg
      | _ => none

open CompCert.Linking in
theorem is_known_runtime_function_sound :
  ∀ (cu prog : program) ros bf rs fd,
  is_known_runtime_function (AST.prog_defmap cu) ros = some bf →
  linkorder cu prog →
  find_function (Globalenvs.Genv.globalenv prog) ros rs = some fd →
  ∃ name sg, fd = .External (.EF_runtime name sg)
               ∧ Builtins.lookup_builtin_function name sg = some bf := by
  intro cu prog ros bf rs fd hknown hlink hfind
  cases ros with
  | inl reg => simp [is_known_runtime_function] at hknown
  | inr id =>
      simp only [is_known_runtime_function] at hknown
      cases hd : (AST.prog_defmap cu).get id with
      | none => simp [hd] at hknown
      | some gd =>
          cases gd with
          | Gvar gv => simp [hd] at hknown
          | Gfun fundef =>
              cases fundef with
              | Internal fn => simp [hd] at hknown
              | External ef =>
                  cases ef <;> try simp [hd] at hknown
                  case EF_runtime name sig =>
                    obtain ⟨gd2, hd2, hlo⟩ := prog_defmap_linkorder cu prog id _ hlink hd
                    cases hlo with
                    | linkorder_def_fun hfd =>
                      cases hfd
                      obtain ⟨block, hsymbol, hdef⟩ := (Globalenvs.Genv.find_def_symbol prog id _).1 hd2
                      simp only [find_function, hsymbol,
                        Globalenvs.Genv.find_funct_ptr, hdef] at hfind
                      cases hfind
                      exact ⟨name, sig, rfl, hknown⟩

end CompCert.RTL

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

import CompCert.backend.LTL
import CompCert.lean.support.MirrorAlias

-- Lean port of CompCert 3.17 backend/Linear.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Linear

/-! The Linear intermediate language: abstract syntax and semantcs -/

/-! The Linear language is a variant of LTL where control-flow is not
    expressed as a graph of basic blocks, but as a linear list of
    instructions with explicit labels and ``goto'' instructions. -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import AST Integers Values Memory Events Globalenvs Smallstep.
-- Rocq: Require Import Op Locations LTL Conventions.
-- (Lean: LTL is opened only for the names below: its other names clash with Linear's (`fn_sig`,
-- `code`, ...).)
open CompCert.Coqlib CompCert.AST CompCert.Integers CompCert.Values CompCert.Events
  CompCert.Globalenvs CompCert.Smallstep CompCert.Op CompCert.Locations CompCert.Conventions
open LTL (reglist undef_regs destroyed_by_getstack return_regs call_regs undef_caller_save_regs)

/-! # Abstract syntax -/

abbrev label := positive

inductive instruction : Type where
  | Lgetstack : slot → Int → AST.typ → Machregs.mreg → instruction
  | Lsetstack : Machregs.mreg → slot → Int → AST.typ → instruction
  | Lop : operation → List Machregs.mreg → Machregs.mreg → instruction
  | Lload : AST.memory_chunk → addressing → List Machregs.mreg → Machregs.mreg → instruction
  | Lstore : AST.memory_chunk → addressing → List Machregs.mreg → Machregs.mreg → instruction
  | Lcall : AST.signature → Machregs.mreg ⊕ AST.ident → instruction
  | Ltailcall : AST.signature → Machregs.mreg ⊕ AST.ident → instruction
  | Lbuiltin : AST.external_function → List (AST.builtin_arg loc) → AST.builtin_res Machregs.mreg → instruction
  | Llabel : label → instruction
  | Lgoto : label → instruction
  | Lcond : condition → List Machregs.mreg → label → instruction
  | Ljumptable : Machregs.mreg → List label → instruction
  | Lreturn : instruction
  deriving Inhabited

abbrev code : Type := List instruction

structure function : Type where
  mkfunction ::
  fn_sig: AST.signature
  fn_stacksize: Int
  fn_code: code
  deriving Inhabited

export function (fn_sig fn_stacksize fn_code)

abbrev fundef := AST.fundef function

abbrev program := AST.program fundef Unit

def funsig (fd: fundef) :=
  match fd with
  | .Internal f => fn_sig f
  | .External ef => (AST.ef_sig ef)

abbrev genv := Globalenvs.Genv.t fundef Unit
abbrev locset := Locmap.t

/-! # Operational semantics -/

/-- Looking up labels in the instruction list.  -/
def is_label (lbl: label) (instr: instruction) : Bool :=
  match instr with
  | .Llabel lbl' => if lbl = lbl' then true else false
  | _ => false

theorem is_label_correct :
  ∀ lbl instr,
  if is_label lbl instr then instr = .Llabel lbl else instr ≠ .Llabel lbl := by
  intro lbl instr
  cases instr <;> simp [is_label]
  rename_i l
  by_cases h : lbl = l
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `find_label lbl c` returns a list of instruction, suffix of the
  code `c`, that immediately follows the `Llabel lbl` pseudo-instruction.
  If the label `lbl` is multiply-defined, the first occurrence is
  retained.  If the label `lbl` is not defined, `None` is returned. -/
def find_label (lbl: label) (c: code) : Option code :=
  match c with
  | [] => none
  | i1 :: il => if is_label lbl i1 then some il else find_label lbl il

section RELSEM

-- Lean: the external-call specification `S` is the first argument of `step` (ADAPTATIONS BD2).
variable (S : ExtSpec)
variable (ge: genv)

def find_function (ros: Machregs.mreg ⊕ AST.ident) (rs: locset) : Option fundef :=
  match ros with
  | .inl r => Globalenvs.Genv.find_funct ge (rs (.R r))
  | .inr symb =>
      match Globalenvs.Genv.find_symbol ge symb with
      | none => none
      | some b => Globalenvs.Genv.find_funct_ptr ge b

/-- Linear execution states. -/
inductive stackframe : Type where
  | Stackframe :
      ∀ (f: function)         -- calling function
        (sp: Values.val)             -- stack pointer in calling function
        (rs: locset)          -- location state in calling function
        (c: code),            -- program point in calling function
      stackframe

inductive state : Type where
  | State :
      ∀ (stack: List stackframe) -- call stack
        (f: function)            -- function currently executing
        (sp: Values.val)                -- stack pointer
        (c: code)                -- current program point
        (rs: locset)             -- location state
        (m: Mem.mem),                -- memory state
      state
  | Callstate :
      ∀ (stack: List stackframe) -- call stack
        (f: fundef)              -- function to call
        (rs: locset)             -- location state at point of call
        (m: Mem.mem),                -- memory state
      state
  | Returnstate :
      ∀ (stack: List stackframe) -- call stack
        (rs: locset)             -- location state at point of return
        (m: Mem.mem),                -- memory state
      state

/-- `parent_locset cs` returns the mapping of values for locations
  of the caller function. -/
def parent_locset (stack: List stackframe) : locset :=
  match stack with
  | [] => Locmap.init .Vundef
  | .Stackframe _f _sp ls _c :: _stack' => ls

-- Lean: constructor binders explicit, Rocq order (ADAPTATIONS BD2).
inductive step : state → Events.trace → state → Prop where
  | exec_Lgetstack :
      ∀ s f sp sl ofs ty dst b rs m rs',
      rs' = Locmap.set (.R dst) (rs (.S sl ofs ty)) (undef_regs (destroyed_by_getstack sl) rs) →
      step (.State s f sp (.Lgetstack sl ofs ty dst :: b) rs m)
        Events.E0 (.State s f sp b rs' m)
  | exec_Lsetstack :
      ∀ s f sp src sl ofs ty b rs m rs',
      rs' = Locmap.set (.S sl ofs ty) (rs (.R src)) (undef_regs (Machregs.destroyed_by_setstack ty) rs) →
      step (.State s f sp (.Lsetstack src sl ofs ty :: b) rs m)
        Events.E0 (.State s f sp b rs' m)
  | exec_Lop :
      ∀ s f sp op args res b rs m v rs',
      eval_operation ge sp op (reglist rs args) m = some v →
      rs' = Locmap.set (.R res) v (undef_regs (Machregs.destroyed_by_op op) rs) →
      step (.State s f sp (.Lop op args res :: b) rs m)
        Events.E0 (.State s f sp b rs' m)
  | exec_Lload :
      ∀ s f sp chunk addr args dst b rs m a v rs',
      eval_addressing ge sp addr (reglist rs args) = some a →
      Mem.loadv chunk m a = some v →
      rs' = Locmap.set (.R dst) v (undef_regs (Machregs.destroyed_by_load chunk addr) rs) →
      step (.State s f sp (.Lload chunk addr args dst :: b) rs m)
        Events.E0 (.State s f sp b rs' m)
  | exec_Lstore :
      ∀ s f sp chunk addr args src b rs m m' a rs',
      eval_addressing ge sp addr (reglist rs args) = some a →
      Mem.storev chunk m a (rs (.R src)) = some m' →
      rs' = undef_regs (Machregs.destroyed_by_store chunk addr) rs →
      step (.State s f sp (.Lstore chunk addr args src :: b) rs m)
        Events.E0 (.State s f sp b rs' m')
  | exec_Lcall :
      ∀ s f sp sig ros b rs m f',
      find_function ge ros rs = some f' →
      sig = funsig f' →
      step (.State s f sp (.Lcall sig ros :: b) rs m)
        Events.E0 (.Callstate (.Stackframe f sp rs b:: s) f' rs m)
  | exec_Ltailcall :
      ∀ s f stk sig ros b rs m rs' f' m',
      rs' = return_regs (parent_locset s) rs →
      find_function ge ros rs' = some f' →
      sig = funsig f' →
      Mem.free m stk 0 f.fn_stacksize = some m' →
      step (.State s f (.Vptr stk Ptrofs.zero) (.Ltailcall sig ros :: b) rs m)
        Events.E0 (.Callstate s f' rs' m')
  | exec_Lbuiltin :
      ∀ s f sp rs m ef args res b vargs t vres rs' m',
      Events.eval_builtin_args (ge : Globalenvs.Senv.t) rs sp m args vargs →
      Events.external_call S ef ge vargs m t vres m' →
      rs' = Locmap.setres res vres (undef_regs (Machregs.destroyed_by_builtin ef) rs) →
      step (.State s f sp (.Lbuiltin ef args res :: b) rs m)
         t (.State s f sp b rs' m')
  | exec_Llabel :
      ∀ s f sp lbl b rs m,
      step (.State s f sp (.Llabel lbl :: b) rs m)
        Events.E0 (.State s f sp b rs m)
  | exec_Lgoto :
      ∀ s f sp lbl b rs m b',
      find_label lbl f.fn_code = some b' →
      step (.State s f sp (.Lgoto lbl :: b) rs m)
        Events.E0 (.State s f sp b' rs m)
  | exec_Lcond_true :
      ∀ s f sp cond args lbl b rs m rs' b',
      eval_condition cond (reglist rs args) m = some true →
      rs' = undef_regs (Machregs.destroyed_by_cond cond) rs →
      find_label lbl f.fn_code = some b' →
      step (.State s f sp (.Lcond cond args lbl :: b) rs m)
        Events.E0 (.State s f sp b' rs' m)
  | exec_Lcond_false :
      ∀ s f sp cond args lbl b rs m rs',
      eval_condition cond (reglist rs args) m = some false →
      rs' = undef_regs (Machregs.destroyed_by_cond cond) rs →
      step (.State s f sp (.Lcond cond args lbl :: b) rs m)
        Events.E0 (.State s f sp b rs' m)
  | exec_Ljumptable :
      ∀ s f sp arg tbl b rs m n lbl b' rs',
      rs (.R arg) = .Vint n →
      list_nth_z tbl (Int.unsigned n) = some lbl →
      find_label lbl f.fn_code = some b' →
      rs' = undef_regs (Machregs.destroyed_by_jumptable) rs →
      step (.State s f sp (.Ljumptable arg tbl :: b) rs m)
        Events.E0 (.State s f sp b' rs' m)
  | exec_Lreturn :
      ∀ s f stk b rs m m',
      Mem.free m stk 0 f.fn_stacksize = some m' →
      step (.State s f (.Vptr stk Ptrofs.zero) (.Lreturn :: b) rs m)
        Events.E0 (.Returnstate s (return_regs (parent_locset s) rs) m')
  | exec_function_internal :
      ∀ s f rs m rs' m' stk,
      Mem.alloc m 0 f.fn_stacksize = (m', stk) →
      rs' = undef_regs Machregs.destroyed_at_function_entry (call_regs rs) →
      step (.Callstate s (.Internal f) rs m)
        Events.E0 (.State s f (.Vptr stk Ptrofs.zero) f.fn_code rs' m')
  | exec_function_external :
      ∀ s ef args res rs1 rs2 m t m',
      args = List.map (fun p => Locmap.getpair p rs1) (Conventions1.loc_arguments (AST.ef_sig ef)) →
      Events.external_call S ef ge args m t res m' →
      rs2 = Locmap.setpair (Conventions1.loc_result (AST.ef_sig ef)) res (undef_caller_save_regs rs1) →
      step (.Callstate s (.External ef) rs1 m)
         t (.Returnstate s rs2 m')
  | exec_return :
      ∀ s f sp rs0 c rs m,
      step (.Returnstate (.Stackframe f sp rs0 c :: s) rs m)
        Events.E0 (.State s f sp c rs m)

end RELSEM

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

end CompCert.Linear

/-! Lean: kept name alias (`LTL.reglist` under its previous-port name, used by the port's proofs;
ADAPTATIONS.md §2.5). -/
namespace CompCert.Linear
mirror_alias reglist => LTL.reglist
end CompCert.Linear

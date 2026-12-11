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

import CompCert.backend.Tailcall
import CompCert.lean.support.ExtSpecProps
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 backend/Tailcallproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Tailcallproof

/-! Recognition of tail calls: correctness proof -/

-- Rocq: Require Import Coqlib Maps Integers AST Linking.
-- Rocq: Require Import Values Memory Events Globalenvs Smallstep.
-- Rocq: Require Import Op Registers RTL Conventions Tailcall.
-- (The modules `Int`, `Ptrofs`, ... of Integers are `CompCert.Int`, `CompCert.Ptrofs`, ...
-- (core-name clash rule).)
-- (Lean: not opened: AST and RTL (`AST.transf_fundef`, `RTL.transf_function` clash with
-- Tailcall's).)
open CompCert.Coqlib CompCert.Maps CompCert.Integers CompCert.Linking CompCert.Values
  CompCert.Events CompCert.Globalenvs CompCert.Smallstep CompCert.Op CompCert.Registers
  CompCert.Conventions CompCert.Tailcall

/-! # Syntactic properties of the code transformation -/

/-! ## Measuring the number of instructions eliminated -/

/-- The `return_measure c pc` function counts the number of instructions
  eliminated by the code transformation, where `pc` is the successor
  of a call turned into a tailcall.  This is the length of the
  move/nop/return sequence recognized by the `is_return` boolean function. -/
def return_measure_rec : Nat → RTL.code → RTL.node → Nat
  | 0, _, _ => 0
  | n + 1, code, pc =>
      match code.get pc with
      | some (.Inop succ) => return_measure_rec n code succ + 1
      | some (.Iop _ _ _ succ) => return_measure_rec n code succ + 1
      | _ => 0

def return_measure (code : RTL.code) (pc : RTL.node) : Nat :=
  return_measure_rec niter code pc

-- Lean: the bound of `return_measure_rec`, proved inline in Rocq.
private theorem return_measure_rec_bounds (n : Nat) (code : RTL.code) (pc : RTL.node) :
    return_measure_rec n code pc ≤ n := by
  induction n generalizing pc with
  | zero => simp [return_measure_rec]
  | succ n ih =>
      simp only [return_measure_rec]
      cases hget : code.get pc with
      | none => simp
      | some instr =>
          cases instr <;> simp_all <;> omega

theorem return_measure_bounds (code : RTL.code) (pc : RTL.node) :
    return_measure code pc ≤ niter :=
  return_measure_rec_bounds niter code pc

theorem return_measure_rec_incr :
    ∀ (f : RTL.code) (n1 n2 : Nat) (pc : RTL.node),
    n1 ≤ n2 →
    return_measure_rec n1 f pc ≤ return_measure_rec n2 f pc := by
  intro code n₁ n₂ pc h
  induction n₁ generalizing n₂ pc with
  | zero => simp [return_measure_rec]
  | succ n ih =>
      cases n₂ with
      | zero => omega
      | succ n₂ =>
          have hn : n ≤ n₂ := by omega
          simp only [return_measure_rec]
          cases hget : code.get pc with
          | none => simp
          | some instr =>
              cases instr <;> simp_all <;>
                first | exact Nat.succ_le_succ (ih _ _ hn) | omega

theorem is_return_measure_rec :
    ∀ (f : RTL.function) (n n' : Nat) (pc : RTL.node) (r : reg),
    is_return n f pc r = true → n ≤ n' →
    return_measure_rec n f.fn_code pc = return_measure_rec n' f.fn_code pc := by
  intro fn n n' pc result hret hle
  induction n generalizing n' pc result with
  | zero => simp [is_return] at hret
  | succ n ih =>
      cases n' with
      | zero => omega
      | succ n' =>
          have hn : n ≤ n' := by omega
          simp only [is_return] at hret
          cases hget : fn.fn_code.get pc with
          | none => simp [hget] at hret
          | some instr =>
              cases instr with
              | Inop succ =>
                  simp only [hget] at hret
                  simp [return_measure_rec, hget, ih _ _ _ hret hn]
              | Iop op args dest succ =>
                  simp only [hget] at hret
                  cases hmove : Op.is_move_operation op args with
                  | none => simp [hmove] at hret
                  | some source =>
                      simp only [hmove] at hret
                      split at hret
                      · simp [return_measure_rec, hget, ih _ _ _ hret hn]
                      · contradiction
              | Ireturn arg =>
                  cases arg <;> simp [return_measure_rec, hget]
              | _ => simp [hget] at hret

/-! ## Relational characterization of the code transformation -/

/-- The `is_return_spec` characterizes the instruction sequences
  recognized by the `is_return` boolean function. -/
inductive is_return_spec (f : RTL.function) : RTL.node → reg → Prop where
  | is_return_none {pc r} :
      f.fn_code.get pc = some (.Ireturn none) →
      is_return_spec f pc r
  | is_return_some {pc r} :
      f.fn_code.get pc = some (.Ireturn (some r)) →
      is_return_spec f pc r
  | is_return_nop {pc r s} :
      f.fn_code.get pc = some (.Inop s) →
      is_return_spec f s r →
      return_measure f.fn_code s < return_measure f.fn_code pc →
      is_return_spec f pc r
  | is_return_move {pc r r' s} :
      -- Lean: `0 < r'` (registers are `positive = Nat`), see ADAPTATIONS.md
      0 < r' →
      f.fn_code.get pc = some (.Iop .Omove [r] r' s) →
      is_return_spec f s r' →
      return_measure f.fn_code s < return_measure f.fn_code pc →
      is_return_spec f pc r

theorem is_return_charact :
    ∀ (f : RTL.function) (n : Nat) (pc : RTL.node) (rret : reg),
    is_return n f pc rret = true → n ≤ niter →
    is_return_spec f pc rret := by
  intro fn n pc result hret hle
  induction n generalizing pc result with
  | zero => simp [is_return] at hret
  | succ n ih =>
      simp only [is_return] at hret
      cases hget : fn.fn_code.get pc with
      | none => simp [hget] at hret
      | some instr =>
          cases instr with
          | Inop succ =>
              simp only [hget] at hret
              exact .is_return_nop hget (ih _ _ hret (by omega)) (by
                unfold return_measure
                have e5 := is_return_measure_rec fn n niter succ result hret (by omega)
                have e4 := is_return_measure_rec fn n (niter - 1) succ result hret (by
                    change n ≤ 4
                    change n + 1 ≤ 5 at hle
                    omega)
                have epc : return_measure_rec niter fn.fn_code pc =
                    return_measure_rec (niter - 1) fn.fn_code succ + 1 := by
                  change return_measure_rec 5 fn.fn_code pc =
                    return_measure_rec 4 fn.fn_code succ + 1
                  simp only [return_measure_rec, hget]
                rw [epc, ← e5, ← e4]
                omega)
          | Iop op args dest succ =>
              simp only [hget] at hret
              cases hmove : Op.is_move_operation op args with
              | none => simp [hmove] at hret
              | some source =>
                  simp only [hmove] at hret
                  split at hret
                  next heq =>
                    simp only [Bool.and_eq_true, beq_iff_eq,
                      decide_eq_true_eq] at heq
                    have heq' : result = source := heq.1
                    have hdest : 0 < dest := heq.2
                    subst source
                    obtain ⟨rfl, rfl⟩ := Op.is_move_operation_correct _ _ _ hmove
                    exact .is_return_move hdest hget (ih _ _ hret (by omega)) (by
                      unfold return_measure
                      have e5 := is_return_measure_rec fn n niter succ dest hret (by omega)
                      have e4 := is_return_measure_rec fn n (niter - 1) succ dest hret
                        (by
                          change n ≤ 4
                          change n + 1 ≤ 5 at hle
                          omega)
                      have epc : return_measure_rec niter fn.fn_code pc =
                          return_measure_rec (niter - 1) fn.fn_code succ + 1 := by
                        change return_measure_rec 5 fn.fn_code pc =
                          return_measure_rec 4 fn.fn_code succ + 1
                        simp only [return_measure_rec, hget]
                      rw [epc, ← e5, ← e4]
                      omega)
                  next hne => contradiction
          | Ireturn arg =>
              cases arg with
              | none => exact .is_return_none hget
              | some reg =>
                  simp only [hget] at hret
                  have : reg = result := by simpa using hret
                  subst reg
                  exact .is_return_some hget
          | _ => simp [hget] at hret

/-- The `transf_instr_spec` predicate relates one instruction in the
  initial code with its possible transformations in the optimized code. -/
inductive transf_instr_spec (f : RTL.function) :
    RTL.instruction → RTL.instruction → Prop where
  | transf_instr_tailcall {sig ros args res s} :
      -- Lean: `0 < res` (registers are `positive = Nat`), see ADAPTATIONS.md
      0 < res →
      f.fn_stacksize = 0 →
      is_return_spec f s res →
      transf_instr_spec f (.Icall sig ros args res s) (.Itailcall sig ros args)
  | transf_instr_default (i) :
      transf_instr_spec f i i

theorem transf_instr_charact :
    ∀ (f : RTL.function) (pc : RTL.node) (instr : RTL.instruction),
    f.fn_stacksize = 0 →
    transf_instr_spec f instr (transf_instr f pc instr) := by
  intro fn pc instr hstack
  cases instr with
  | Icall sig callee args result succ =>
      simp only [transf_instr]
      cases htest : is_return niter fn succ result && Conventions.tailcall_is_possible sig &&
        (sig.sig_res == fn.fn_sig.sig_res) && decide (0 < result) with
      | false => simp [htest]; exact .transf_instr_default _
      | true =>
          simp only [htest, if_true]
          have hret : is_return niter fn succ result = true := by
            simp only [Bool.and_eq_true, beq_iff_eq] at htest
            exact htest.1.1.1
          have hresult : 0 < result := by
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htest
            exact htest.2
          exact .transf_instr_tailcall hresult hstack
            (is_return_charact _ _ _ _ hret (Nat.le_refl _))
  | _ => simp [transf_instr]; exact .transf_instr_default _

theorem transf_instr_lookup :
    ∀ (f : RTL.function) (pc : RTL.node) (i : RTL.instruction),
    f.fn_code.get pc = some i →
    ∃ i', (transf_function f).fn_code.get pc = some i' ∧ transf_instr_spec f i i' := by
  intro fn pc instr hcode
  unfold transf_function
  cases htest : (fn.fn_stacksize == 0 && fn.fn_sig.sig_cc.cc_vararg == none) with
  | false =>
      exact ⟨instr, hcode, .transf_instr_default instr⟩
  | true =>
      have hstack : fn.fn_stacksize = 0 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at htest
        exact htest.1
      simp only [htest, if_true, RTL.transf_function]
      rw [PTree.gmap, hcode]
      exact ⟨transf_instr fn pc instr, rfl,
        transf_instr_charact fn pc instr hstack⟩

/-! # Semantic properties of the code transformation -/

/-! ## The ``less defined than'' relation between register states -/

-- Lean: `regs_lessdef_refl` is Lean-only (`regs_lessdef`, `regs_lessdef_regs`, `set_reg_lessdef`,
-- `set_res_lessdef` are in backend/Registers.lean, as in Rocq).
private theorem regs_lessdef_refl (regs : RTL.regset) : regs_lessdef regs regs :=
  fun reg => .lessdef_refl _

/-- A call followed by a return without an argument can be turned
  into a tail call.  In this case, the original function returns
  `Vundef`, while the transformed function can return any value.
  We account for this situation by using the ``less defined than''
  relation between values and between memory states.  We need to
  extend it pointwise to register states. -/
theorem regs_lessdef_init_regs :
    ∀ (params : List reg) (vl vl' : List Values.val),
    Values.Val.lessdef_list vl vl' →
    regs_lessdef (RTL.init_regs vl params) (RTL.init_regs vl' params) := by
  intro params values targetValues hvalues
  induction params generalizing values targetValues with
  | nil =>
      simp only [RTL.init_regs]
      exact regs_lessdef_refl _
  | cons param params ih =>
      cases values with
      | nil =>
          cases targetValues <;> cases hvalues
          exact regs_lessdef_refl _
      | cons value values =>
          cases targetValues with
          | nil => cases hvalues
          | cons targetValue targetValues =>
              cases hvalues with
              | lessdef_list_cons hvalue htail =>
                  exact set_reg_lessdef _ _ _ _ _ hvalue (ih _ _ htail)

/-! # Proof of semantic preservation -/

def match_prog (p tp : RTL.program) :=
  Linking.match_program (fun _cu f tf => tf = transf_fundef f) Eq p tp

theorem transf_program_match :
    ∀ p, match_prog p (transf_program p) := by
  intro p; exact Linking.match_transform_program transf_fundef p

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfTotalLink` (no declaration in
-- Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the instance is declared.
private instance TransfTailcallLink : Linking.TransfLink match_prog :=
  Linking.TransfTotalLink transf_function

section PRESERVATION

variable {prog tprog : RTL.program}
variable (TRANSL : match_prog prog tprog)

local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

-- Lean: the port's semantics take the external-call specification `S` and its properties `hS`.
variable (S : ExtSpec) (hS : S.Properties)

include TRANSL in
theorem symbols_preserved :
    ∀ (s : AST.ident), Genv.find_symbol tge s = Genv.find_symbol ge s :=
  Globalenvs.Genv.find_symbol_transf TRANSL

include TRANSL in
theorem functions_translated :
    ∀ (v : Values.val) (f : RTL.fundef),
    Genv.find_funct ge v = some f →
    Genv.find_funct tge v = some (transf_fundef f) :=
  Globalenvs.Genv.find_funct_transf TRANSL

include TRANSL in
theorem funct_ptr_translated :
    ∀ (b : Values.block) (f : RTL.fundef),
    Genv.find_funct_ptr ge b = some f →
    Genv.find_funct_ptr tge b = some (transf_fundef f) :=
  Globalenvs.Genv.find_funct_ptr_transf TRANSL

include TRANSL in
theorem senv_preserved :
    Globalenvs.Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Globalenvs.Genv.senv_transf TRANSL

-- Lean: the symbol environments are equal (stronger than Rocq's `Senv.equiv`): the port's
-- external-call specification has no symbol-preservation property (Rocq's `ec_symbols_preserved`),
-- so external calls are transported along this equality (lean/support/SenvEq).
include TRANSL in
private theorem senv_preserved_eq :
    Genv.to_senv tge = Genv.to_senv ge :=
  SenvEq.senv_eq_of_equiv (senv_preserved TRANSL) (Genv.globalenvs_match TRANSL).mge_next

theorem sig_preserved (f : RTL.fundef) :
    RTL.funsig (transf_fundef f) = RTL.funsig f := by
  cases f with
  | Internal fn =>
      change (transf_function fn).fn_sig = fn.fn_sig
      unfold transf_function
      split <;> rfl
  | External ef => rfl

@[simp] theorem stacksize_preserved (f : RTL.function) :
    (transf_function f).fn_stacksize = f.fn_stacksize := by
  unfold transf_function
  split <;> rfl

-- Lean: the other fields `transf_function` keeps, used by the simulation proof.
@[simp] private theorem transf_function_sig (fn : RTL.function) :
    (transf_function fn).fn_sig = fn.fn_sig := by
  unfold transf_function
  split <;> rfl

@[simp] private theorem transf_function_params (fn : RTL.function) :
    (transf_function fn).fn_params = fn.fn_params := by
  unfold transf_function
  split <;> rfl

@[simp] private theorem transf_function_entrypoint (fn : RTL.function) :
    (transf_function fn).fn_entrypoint = fn.fn_entrypoint := by
  unfold transf_function
  split <;> rfl

-- Lean: Rocq's `inv LD` on `Val.lessdef v v'` with `v` defined.
private theorem lessdef_eq_of_ne_undef {source target : Values.val}
    (h : Values.Val.lessdef source target) (hne : source ≠ .Vundef) :
    source = target := by
  cases h with
  | lessdef_refl => rfl
  | lessdef_undef => exact False.elim (hne rfl)

include TRANSL in
theorem find_function_translated (ros : Sum reg AST.ident) (rs rs' : RTL.regset) (f : RTL.fundef) :
    RTL.find_function ge ros rs = some f →
    regs_lessdef rs rs' →
    RTL.find_function tge ros rs' = some (transf_fundef f) := by
  intro hfind hregs
  cases ros with
  | inr id =>
      simp only [RTL.find_function] at hfind ⊢
      rw [symbols_preserved TRANSL id]
      cases hs : Genv.find_symbol (Genv.globalenv prog) id with
      | none => simp [hs] at hfind
      | some block =>
          rw [hs] at hfind
          exact funct_ptr_translated TRANSL _ _ hfind
  | inl reg =>
      simp only [RTL.find_function] at hfind ⊢
      have hv := hregs reg
      cases hs : rs.get reg with
      | Vundef => simp [Genv.find_funct, hs] at hfind
      | Vint n => simp [Genv.find_funct, hs] at hfind
      | Vlong n => simp [Genv.find_funct, hs] at hfind
      | Vfloat f => simp [Genv.find_funct, hs] at hfind
      | Vsingle f => simp [Genv.find_funct, hs] at hfind
      | Vptr block ofs =>
          rw [hs] at hfind
          have htarget : rs'.get reg = .Vptr block ofs :=
            (lessdef_eq_of_ne_undef hv (by simp [hs])).symm.trans hs
          rw [htarget]
          exact functions_translated TRANSL _ _ hfind

/-- Consider an execution of a call/move/nop/return sequence in the
  original code and the corresponding tailcall in the transformed code.
  The transition sequences are of the following form
  (left: original code, right: transformed code).
  `f` is the calling function and `fd` the called function.
<<
     State stk f (Icall instruction)       State stk' f' (Itailcall)

     Callstate (frame::stk) fd args        Callstate stk' fd' args'
            .                                       .
            .                                       .
            .                                       .
     Returnstate (frame::stk) res          Returnstate stk' res'

     State stk f (move/nop/return seq)
            .
            .
            .
     State stk f (return instr)

     Returnstate stk res
>>
The simulation invariant must therefore account for two kinds of
mismatches between the transition sequences:
- The call stack of the original program can contain more frames
  than that of the transformed program (e.g. `frame` in the example above).
- The regular states corresponding to executing the move/nop/return
  sequence must all correspond to the single `Returnstate stk' res'`
  state of the transformed program.

We first define the simulation invariant between call stacks.
The first two cases are standard, but the third case corresponds
to a frame that was eliminated by the transformation. -/
inductive match_stackframes : List RTL.stackframe → List RTL.stackframe → Prop where
  | match_stackframes_nil :
      match_stackframes [] []
  | match_stackframes_normal {stk stk' res sp pc rs rs' f} :
      match_stackframes stk stk' →
      regs_lessdef rs rs' →
      match_stackframes
        (⟨res, f, .Vptr sp Ptrofs.zero, pc, rs⟩ :: stk)
        (⟨res, transf_function f, .Vptr sp Ptrofs.zero, pc, rs'⟩ :: stk')
  | match_stackframes_tail {stk stk' res sp pc rs f} :
      -- Lean: `0 < res` (registers are `positive = Nat`), see ADAPTATIONS.md
      0 < res →
      match_stackframes stk stk' →
      is_return_spec f pc res →
      f.fn_stacksize = 0 →
      match_stackframes
        (⟨res, f, .Vptr sp Ptrofs.zero, pc, rs⟩ :: stk)
        stk'

/-- Here is the invariant relating two states.  The first three
  cases are standard.  Note the ``less defined than'' conditions
  over values and register states, and the corresponding ``extends''
  relation over memory states. -/
inductive match_states : RTL.state → RTL.state → Prop where
  | match_states_normal {s sp pc rs m s' rs' m' f} :
      (STACKS : match_stackframes s s') →
      (RLD : regs_lessdef rs rs') →
      (MLD : Mem.«extends» m m') →
      match_states (.State s f (.Vptr sp Ptrofs.zero) pc rs m)
                   (.State s' (transf_function f) (.Vptr sp Ptrofs.zero) pc rs' m')
  | match_states_call {s f args m s' args' m'} :
      match_stackframes s s' →
      Values.Val.lessdef_list args args' →
      Mem.«extends» m m' →
      match_states (.Callstate s f args m)
                   (.Callstate s' (transf_fundef f) args' m')
  | match_states_return {s v m s' v' m'} :
      match_stackframes s s' →
      Values.Val.lessdef v v' →
      Mem.«extends» m m' →
      match_states (.Returnstate s v m)
                   (.Returnstate s' v' m')
  | match_states_interm {s sp pc rs m s' m' f r v'} :
      (STACKS : match_stackframes s s') →
      (MLD : Mem.«extends» m m') →
      is_return_spec f pc r →
      f.fn_stacksize = 0 →
      Values.Val.lessdef (rs.get r) v' →
      match_states (.State s f (.Vptr sp Ptrofs.zero) pc rs m)
                   (.Returnstate s' v' m')

/-- The last case of `match_states` corresponds to the execution
  of a move/nop/return sequence in the original code that was
  eliminated by the transformation:
<<
     State stk f (move/nop/return seq)  ~~  Returnstate stk' res'
            .
            .
            .
     State stk f (return instr)         ~~  Returnstate stk' res'
>>
  To preserve non-terminating behaviors, we need to make sure
  that the execution of this sequence in the original code cannot
  diverge.  For this, we introduce the following complicated
  measure over states, which will decrease strictly whenever
  the original code makes a transition but the transformed code
  does not. -/
def measure (st : RTL.state) : Nat :=
  match st with
  | .State s f _sp pc _rs _m => s.length * (niter + 2) + return_measure f.fn_code pc + 1
  | .Callstate _s _f _args _m => 0
  | .Returnstate s _v _m => s.length * (niter + 2)

-- Rocq: Ltac TransfInstr := match goal with | H: (PTree.get _ (fn_code _) = _) |- _ => destruct (transf_instr_lookup _ _ _ H) as [i' [TINSTR TSPEC]]; inv TSPEC end.

-- Rocq: Ltac EliminatedInstr := match goal with | H: (is_return_spec _ _ _) |- _ => inv H; try congruence | _ => idtac end.

-- Lean: the cases of `transf_step_correct`, one lemma per RTL instruction, and their helpers.
-- Lean: the conclusion of `transf_step_correct`, for one step `s1 --t--> s2`.
private def StepSimulationResult (S : ExtSpec) (sourceGe targetGe : RTL.genv)
    (s1 : RTL.state) (t : Events.trace) (s2 s1' : RTL.state) : Prop :=
  (∃ s2', RTL.step S targetGe s1' t s2' ∧ match_states s2 s2')
  ∨ (measure s2 < measure s1 ∧ t = Events.E0 ∧ match_states s2 s1')

private theorem stepInop (S : ExtSpec) {sourceGe targetGe : RTL.genv}
    {stack fn block pc regs mem succ target}
    (hcode : fn.fn_code.get pc = some (.Inop succ))
    (hmatch : match_states (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem)
      target) :
    StepSimulationResult S sourceGe targetGe
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) []
      (.State stack fn (.Vptr block Ptrofs.zero) succ regs mem) target := by
  cases hmatch with
  | match_states_normal hstacks hregs hmem =>
      obtain ⟨targetInstr, htcode, hspec⟩ := transf_instr_lookup _ _ _ hcode
      cases hspec with
      | transf_instr_default =>
          exact .inl ⟨_, (.exec_Inop _ _ _ _ _ _ _ htcode),
            .match_states_normal hstacks hregs hmem⟩
  | match_states_interm hstacks hmem hret hzero hvalue =>
      rename_i targetStack targetMem resultReg targetValue
      cases hret with
      | is_return_nop hretcode hnext hmeasure =>
          rw [hcode] at hretcode
          cases hretcode
          exact .inr ⟨by simpa [measure] using hmeasure, rfl,
            .match_states_interm hstacks hmem hnext hzero hvalue⟩
      | is_return_none hretcode | is_return_some hretcode | is_return_move _ hretcode _ _ =>
          rw [hcode] at hretcode
          cases Option.some.inj hretcode

private theorem stepOp (S : ExtSpec)
    {sourceGe targetGe : RTL.genv}
    (hopPreserved : ∀ (sp : Values.val) (op : Op.operation) (args : List Values.val) (mem : Mem.mem),
      Op.eval_operation targetGe sp op args mem = Op.eval_operation sourceGe sp op args mem)
    {stack fn block pc regs mem op args dest succ value target}
    (hcode : fn.fn_code.get pc = some (.Iop op args dest succ))
    (heval : Op.eval_operation sourceGe (.Vptr block Ptrofs.zero) op
      (RTL.regs regs args) mem = some value)
    (hmatch : match_states (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem)
      target) :
    StepSimulationResult S sourceGe targetGe
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) []
      (.State stack fn (.Vptr block Ptrofs.zero) succ (regs.set dest value) mem)
      target := by
  cases hmatch with
  | match_states_normal hstacks hregs hmem =>
      obtain ⟨targetInstr, htcode, hspec⟩ := transf_instr_lookup _ _ _ hcode
      cases hspec with
      | transf_instr_default =>
          obtain ⟨targetValue, hteval, hvalue⟩ :=
            Op.eval_operation_lessdef _ _ _ _ _ _ _ _ (regs_lessdef_regs _ _ hregs args) hmem heval
          rw [← hopPreserved] at hteval
          exact .inl ⟨_, (.exec_Iop _ _ _ _ _ _ _ _ _ _ _ htcode hteval),
            .match_states_normal hstacks (set_reg_lessdef _ _ _ _ _ hvalue hregs) hmem⟩
  | match_states_interm hstacks hmem hret hzero hresult =>
      rename_i targetStack targetMem resultReg targetResult
      cases hret with
      | is_return_move hdest hretcode hnext hmeasure =>
          rw [hcode] at hretcode
          cases hretcode
          have hvalue : value = regs.get resultReg := by
            simpa [RTL.regs, Op.eval_operation] using heval.symm
          subst value
          exact .inr ⟨by simpa [measure] using hmeasure, rfl,
            .match_states_interm hstacks hmem hnext hzero (by
              unfold PMap.get PMap.set
              rw [PTree.gss _ hdest]
              exact hresult)⟩
      | is_return_none hretcode | is_return_some hretcode | is_return_nop hretcode _ _ =>
          rw [hcode] at hretcode
          cases Option.some.inj hretcode

private theorem stepLoad (S : ExtSpec)
    {sourceGe targetGe : RTL.genv}
    (haddrPreserved : ∀ (sp : Values.val) (addr : Op.addressing) (args : List Values.val),
      Op.eval_addressing targetGe sp addr args = Op.eval_addressing sourceGe sp addr args)
    {stack fn block pc regs mem chunk addr args dest succ address value target}
    (hcode : fn.fn_code.get pc = some (.Iload chunk addr args dest succ))
    (haddr : Op.eval_addressing sourceGe (.Vptr block Ptrofs.zero) addr
      (RTL.regs regs args) = some address)
    (hload : Mem.loadv chunk mem address = some value)
    (hmatch : match_states (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem)
      target) :
    StepSimulationResult S sourceGe targetGe
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) []
      (.State stack fn (.Vptr block Ptrofs.zero) succ (regs.set dest value) mem)
      target := by
  cases hmatch with
  | match_states_normal hstacks hregs hmem =>
      obtain ⟨targetInstr, htcode, hspec⟩ := transf_instr_lookup _ _ _ hcode
      cases hspec with
      | transf_instr_default =>
          obtain ⟨targetAddress, htaddr, haddress⟩ :=
            Op.eval_addressing_lessdef _ _ _ _ _ _ (regs_lessdef_regs _ _ hregs args) haddr
          rw [← haddrPreserved] at htaddr
          obtain ⟨targetValue, htload, hvalue⟩ :=
            Mem.loadv_extends _ _ _ _ _ _ hmem hload haddress
          exact .inl ⟨_, (.exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _
            htcode htaddr htload),
            .match_states_normal hstacks (set_reg_lessdef _ _ _ _ _ hvalue hregs) hmem⟩
  | match_states_interm hstacks hmem hret hzero hvalue =>
      cases hret with
      | is_return_none hc | is_return_some hc | is_return_nop hc _ _ | is_return_move _ hc _ _ =>
          rw [hcode] at hc
          cases Option.some.inj hc

private theorem stepStore (S : ExtSpec)
    {sourceGe targetGe : RTL.genv}
    (haddrPreserved : ∀ (sp : Values.val) (addr : Op.addressing) (args : List Values.val),
      Op.eval_addressing targetGe sp addr args = Op.eval_addressing sourceGe sp addr args)
    {stack fn block pc regs mem chunk addr args sourceReg succ address mem' target}
    (hcode : fn.fn_code.get pc = some (.Istore chunk addr args sourceReg succ))
    (haddr : Op.eval_addressing sourceGe (.Vptr block Ptrofs.zero) addr
      (RTL.regs regs args) = some address)
    (hstore : Mem.storev chunk mem address (regs.get sourceReg) = some mem')
    (hmatch : match_states (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem)
      target) :
    StepSimulationResult S sourceGe targetGe
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) []
      (.State stack fn (.Vptr block Ptrofs.zero) succ regs mem') target := by
  cases hmatch with
  | match_states_normal hstacks hregs hmem =>
      obtain ⟨targetInstr, htcode, hspec⟩ := transf_instr_lookup _ _ _ hcode
      cases hspec with
      | transf_instr_default =>
          obtain ⟨targetAddress, htaddr, haddress⟩ :=
            Op.eval_addressing_lessdef _ _ _ _ _ _ (regs_lessdef_regs _ _ hregs args) haddr
          rw [← haddrPreserved] at htaddr
          obtain ⟨targetMem', htstore, hmem'⟩ :=
            Mem.storev_extends _ _ _ _ _ _ _ _ hmem hstore haddress (hregs sourceReg)
          exact .inl ⟨_, (.exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _
            htcode htaddr htstore), .match_states_normal hstacks hregs hmem'⟩
  | match_states_interm hstacks hmem hret hzero hvalue =>
      cases hret with
      | is_return_none hc | is_return_some hc | is_return_nop hc _ _ | is_return_move _ hc _ _ =>
          rw [hcode] at hc
          cases Option.some.inj hc

private theorem stepCond (S : ExtSpec)
    {sourceGe targetGe : RTL.genv}
    {stack fn block pc regs mem cond args yes no next result target}
    (hcode : fn.fn_code.get pc = some (.Icond cond args yes no))
    (heval : Op.eval_condition cond (RTL.regs regs args) mem = some result)
    (hnext : next = if result then yes else no)
    (hmatch : match_states (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem)
      target) :
    StepSimulationResult S sourceGe targetGe
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) []
      (.State stack fn (.Vptr block Ptrofs.zero) next regs mem) target := by
  cases hmatch with
  | match_states_normal hstacks hregs hmem =>
      obtain ⟨targetInstr, htcode, hspec⟩ := transf_instr_lookup _ _ _ hcode
      cases hspec with
      | transf_instr_default =>
          have hteval := Op.eval_condition_lessdef _ _ _ _ _ _ (regs_lessdef_regs _ _ hregs args) hmem heval
          exact .inl ⟨_, (.exec_Icond _ _ _ _ _ _ _ _ _ _ _ _
            htcode hteval hnext), .match_states_normal hstacks hregs hmem⟩
  | match_states_interm hstacks hmem hret hzero hvalue =>
      cases hret with
      | is_return_none hc | is_return_some hc | is_return_nop hc _ _ | is_return_move _ hc _ _ =>
          rw [hcode] at hc
          cases Option.some.inj hc

private theorem stepJumptable (S : ExtSpec) {sourceGe targetGe : RTL.genv}
    {stack fn block pc regs mem arg table index next target}
    (hcode : fn.fn_code.get pc = some (.Ijumptable arg table))
    (hreg : regs.get arg = .Vint index)
    (hnth : list_nth_z table (Wrd.unsigned index) = some next)
    (hmatch : match_states (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem)
      target) :
    StepSimulationResult S sourceGe targetGe
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) []
      (.State stack fn (.Vptr block Ptrofs.zero) next regs mem) target := by
  cases hmatch with
  | match_states_normal hstacks hregs hmem =>
      rename_i targetStack targetRegs targetMem
      obtain ⟨targetInstr, htcode, hspec⟩ := transf_instr_lookup _ _ _ hcode
      cases hspec with
      | transf_instr_default =>
          have hreg' : targetRegs.get arg = .Vint index :=
            (lessdef_eq_of_ne_undef (hregs arg) (by simp [hreg])).symm.trans hreg
          exact .inl ⟨_, (.exec_Ijumptable _ _ _ _ _ _ _ _ _ _
            htcode hreg' hnth), .match_states_normal hstacks hregs hmem⟩
  | match_states_interm hstacks hmem hret hzero hvalue =>
      cases hret with
      | is_return_none hc | is_return_some hc | is_return_nop hc _ _ | is_return_move _ hc _ _ =>
          rw [hcode] at hc
          cases Option.some.inj hc

private theorem stepCall (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack fn block pc regs mem sig callee args result succ fd target}
    (hcode : fn.fn_code.get pc = some (.Icall sig callee args result succ))
    (hfind : RTL.find_function (Genv.globalenv program) callee regs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hmatch : match_states
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) target) :
    StepSimulationResult S (Genv.globalenv program) (Genv.globalenv targetProgram)
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) []
      (.Callstate (⟨result, fn, .Vptr block Ptrofs.zero, succ, regs⟩ :: stack)
        fd (RTL.regs regs args) mem) target := by
  cases hmatch with
  | match_states_normal hstacks hregs hmem =>
      rename_i targetStack targetRegs targetMem
      obtain ⟨targetInstr, htcode, hspec⟩ := transf_instr_lookup _ _ _ hcode
      have htfind := find_function_translated hprog _ _ _ _ hfind hregs
      have htsig : RTL.funsig (transf_fundef fd) = sig := by
        rw [sig_preserved]
        exact hsig
      cases hspec with
      | transf_instr_tailcall hresult hstack hreturn =>
          obtain ⟨targetMem', htfree⟩ := Mem.range_perm_free targetMem block 0 0 (fun _ h => by omega)
          exact .inl ⟨_, (.exec_Itailcall _ _ _ _ _ _ _ _ _ _ _
            htcode htfind htsig (by simpa [hstack] using htfree)),
            .match_states_call (.match_stackframes_tail hresult hstacks hreturn hstack)
              (regs_lessdef_regs _ _ hregs args)
              (Mem.free_right_extends _ _ _ _ _ _ hmem htfree (fun _ _ _ _ h => by omega))⟩
      | transf_instr_default =>
          exact .inl ⟨_, (.exec_Icall _ _ _ _ _ _ _ _ _ _ _ _
            htcode htfind htsig),
            .match_states_call (.match_stackframes_normal hstacks hregs)
              (regs_lessdef_regs _ _ hregs args) hmem⟩
  | match_states_interm hstacks hmem hret hzero hvalue =>
      cases hret with
      | is_return_none hc | is_return_some hc | is_return_nop hc _ _ | is_return_move _ hc _ _ =>
          rw [hcode] at hc
          cases Option.some.inj hc

private theorem stepTailcall (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack fn block pc regs mem sig callee args fd mem' target}
    (hcode : fn.fn_code.get pc = some (.Itailcall sig callee args))
    (hfind : RTL.find_function (Genv.globalenv program) callee regs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hfree : Mem.free mem block 0 fn.fn_stacksize = some mem')
    (hmatch : match_states
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) target) :
    StepSimulationResult S (Genv.globalenv program) (Genv.globalenv targetProgram)
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) []
      (.Callstate stack fd (RTL.regs regs args) mem') target := by
  cases hmatch with
  | match_states_normal hstacks hregs hmem =>
      rename_i targetStack targetRegs targetMem
      obtain ⟨targetInstr, htcode, hspec⟩ := transf_instr_lookup _ _ _ hcode
      cases hspec with
      | transf_instr_default =>
          have htfind := find_function_translated hprog _ _ _ _ hfind hregs
          have htsig : RTL.funsig (transf_fundef fd) = sig := by
            rw [sig_preserved]
            exact hsig
          obtain ⟨targetMem', htfree, hmem'⟩ :=
            Mem.free_parallel_extends _ _ _ _ _ _ hmem hfree
          exact .inl ⟨_, (.exec_Itailcall _ _ _ _ _ _ _ _ _ _ _
            htcode htfind htsig (by simpa using htfree)),
            .match_states_call hstacks (regs_lessdef_regs _ _ hregs args) hmem'⟩
  | match_states_interm hstacks hmem hret hzero hvalue =>
      cases hret with
      | is_return_none hc | is_return_some hc | is_return_nop hc _ _ | is_return_move _ hc _ _ =>
          rw [hcode] at hc
          cases Option.some.inj hc

private theorem stepReturn (S : ExtSpec) {sourceGe targetGe : RTL.genv}
    {stack fn block pc regs mem arg mem' target}
    (hcode : fn.fn_code.get pc = some (.Ireturn arg))
    (hfree : Mem.free mem block 0 fn.fn_stacksize = some mem')
    (hmatch : match_states
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) []
      (.Returnstate stack (regmap_optget arg .Vundef regs) mem') target := by
  cases hmatch with
  | match_states_normal hstacks hregs hmem =>
      rename_i targetStack targetRegs targetMem
      obtain ⟨targetInstr, htcode, hspec⟩ := transf_instr_lookup _ _ _ hcode
      cases hspec with
      | transf_instr_default =>
          obtain ⟨targetMem', htfree, hmem'⟩ :=
            Mem.free_parallel_extends _ _ _ _ _ _ hmem hfree
          have hvalue : Values.Val.lessdef (regmap_optget arg .Vundef regs)
              (regmap_optget arg .Vundef targetRegs) := by
            cases arg with
            | none => exact .lessdef_refl _
            | some reg => exact (hregs reg)
          exact .inl ⟨_, (.exec_Ireturn _ _ _ _ _ _ _ _
            htcode (by simpa using htfree)), .match_states_return hstacks hvalue hmem'⟩
  | match_states_interm hstacks hmem hret hzero hvalue =>
      rename_i targetStack targetMem resultReg targetValue
      cases hret with
      | is_return_none hc =>
          rw [hcode] at hc
          cases Option.some.inj hc
          have hfree0 : Mem.free mem block 0 0 = some mem' := by
            simpa [hzero] using hfree
          exact .inr ⟨by simp [measure] <;> omega, rfl,
            .match_states_return hstacks (.lessdef_undef _) (Mem.free_left_extends _ _ _ _ _ _ hmem hfree0)⟩
      | is_return_some hc =>
          rw [hcode] at hc
          cases Option.some.inj hc
          have hfree0 : Mem.free mem block 0 0 = some mem' := by
            simpa [hzero] using hfree
          exact .inr ⟨by simp [measure] <;> omega, rfl,
            .match_states_return hstacks hvalue (Mem.free_left_extends _ _ _ _ _ _ hmem hfree0)⟩
      | is_return_nop hc _ _ | is_return_move _ hc _ _ =>
          rw [hcode] at hc
          cases Option.some.inj hc

private theorem stepBuiltin (S : ExtSpec) (hS : S.Properties)
    {sourceGe targetGe : RTL.genv}
    (hsenv : Genv.to_senv targetGe = Genv.to_senv sourceGe)
    {stack fn block pc regs mem ef args res succ values trace value mem' target}
    (hcode : fn.fn_code.get pc = some (.Ibuiltin ef args res succ))
    (hargs : Events.eval_builtin_args sourceGe regs.get (.Vptr block Ptrofs.zero)
      mem args values)
    (hcall : Events.external_call S ef sourceGe values mem trace value mem')
    (hmatch : match_states
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.State stack fn (.Vptr block Ptrofs.zero) pc regs mem) trace
      (.State stack fn (.Vptr block Ptrofs.zero) succ
        (regmap_setres res value regs) mem') target := by
  cases hmatch with
  | match_states_normal hstacks hregs hmem =>
      rename_i targetStack targetRegs targetMem
      obtain ⟨targetInstr, htcode, hspec⟩ := transf_instr_lookup _ _ _ hcode
      cases hspec with
      | transf_instr_default =>
          obtain ⟨targetValues, htargs, hvalues⟩ :=
            Events.eval_builtin_args_lessdef hregs hmem _ _ hargs
          obtain ⟨targetValue, targetMem', htcall, hvalue, hmem'⟩ :=
            Events.external_call_mem_extends_props S hS ef sourceGe values mem trace value mem'
              targetMem targetValues hcall hmem hvalues
          rw [← hsenv] at htcall
          rw [← hsenv] at htargs
          exact .inl ⟨_, (.exec_Ibuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _
            htcode htargs htcall),
            .match_states_normal hstacks (set_res_lessdef _ _ _ _ _ hvalue hregs) hmem'⟩
  | match_states_interm hstacks hmem hret hzero hvalue =>
      cases hret with
      | is_return_none hc | is_return_some hc | is_return_nop hc _ _ | is_return_move _ hc _ _ =>
          rw [hcode] at hc
          cases Option.some.inj hc

private theorem stepInternalFunction (S : ExtSpec)
    {sourceGe targetGe : RTL.genv}
    {stack fn args mem mem' block target}
    (htypes : Values.Val.has_argtype_list args fn.fn_sig.sig_args)
    (halloc : Mem.alloc mem 0 fn.fn_stacksize = (mem', block))
    (hmatch : match_states (.Callstate stack (.Internal fn) args mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.Callstate stack (.Internal fn) args mem) []
      (.State stack fn (.Vptr block Ptrofs.zero) fn.fn_entrypoint
        (RTL.init_regs args fn.fn_params) mem') target := by
  cases hmatch with
  | match_states_call hstacks hvalues hmem =>
      rename_i targetStack targetArgs targetMem
      obtain ⟨targetMem', htalloc, hmem'⟩ :=
        Mem.alloc_extends _ _ _ _ _ _ _ _ hmem halloc (Int.le_refl _) (Int.le_refl _)
      have httypes : Values.Val.has_argtype_list targetArgs
          (transf_function fn).fn_sig.sig_args := by
        rw [transf_function_sig]
        exact Values.Val.has_argtype_list_lessdef _ _ _ htypes hvalues
      let targetRegs := RTL.init_regs targetArgs fn.fn_params
      refine .inl ⟨.State targetStack (transf_function fn) (.Vptr block Ptrofs.zero)
        fn.fn_entrypoint targetRegs targetMem', ?_, ?_⟩
      · change RTL.step S targetGe
          (.Callstate targetStack (.Internal (transf_function fn)) targetArgs targetMem) [] _
        simpa [Events.E0, targetRegs, transf_function_entrypoint, transf_function_params,
          stacksize_preserved] using
          (RTL.step.exec_function_internal (S := S) («ge» := targetGe)
            targetStack (transf_function fn) targetArgs targetMem targetMem' block
            httypes (by simpa [stacksize_preserved] using htalloc))
      · exact .match_states_normal hstacks (regs_lessdef_init_regs fn.fn_params _ _ hvalues) hmem'

private theorem stepExternalFunction (S : ExtSpec) (hS : S.Properties)
    {sourceGe targetGe : RTL.genv}
    (hsenv : Genv.to_senv targetGe = Genv.to_senv sourceGe)
    {stack ef args result trace mem mem' target}
    (hcall : Events.external_call S ef sourceGe args mem trace result mem')
    (hmatch : match_states (.Callstate stack (.External ef) args mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.Callstate stack (.External ef) args mem) trace
      (.Returnstate stack result mem') target := by
  cases hmatch with
  | match_states_call hstacks hargs hmem =>
      rename_i targetStack targetArgs targetMem
      obtain ⟨targetResult, targetMem', htcall, hresult, hmem'⟩ :=
        Events.external_call_mem_extends_props S hS ef sourceGe args mem trace result mem'
          targetMem targetArgs hcall hmem hargs
      rw [← hsenv] at htcall
      exact .inl ⟨_, (.exec_function_external _ _ _ _ _ _ _ htcall),
        .match_states_return hstacks hresult hmem'⟩

private theorem stepReturnstate (S : ExtSpec) {sourceGe targetGe : RTL.genv}
    {result fn sp pc regs stack value mem target}
    (hmatch : match_states
      (.Returnstate (⟨result, fn, sp, pc, regs⟩ :: stack) value mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.Returnstate (⟨result, fn, sp, pc, regs⟩ :: stack) value mem) []
      (.State stack fn sp pc (regs.set result value) mem) target := by
  cases hmatch with
  | match_states_return hstacks hvalue hmem =>
      cases hstacks with
      | match_stackframes_normal hrest hregs =>
          exact .inl ⟨_, (.exec_return _ _ _ _ _ _ _ _),
            .match_states_normal hrest (set_reg_lessdef _ _ _ _ _ hvalue hregs) hmem⟩
      | match_stackframes_tail hresult hrest hreturn hzero =>
          exact .inr ⟨by
            have hbound := return_measure_bounds fn.fn_code pc
            change stack.length * 7 + return_measure fn.fn_code pc + 1 <
              (stack.length + 1) * 7
            change return_measure fn.fn_code pc ≤ 5 at hbound
            omega, rfl,
            .match_states_interm hrest hmem hreturn hzero (by
              unfold PMap.get PMap.set
              rw [PTree.gss _ hresult]
              exact hvalue)⟩

include TRANSL hS in
/-- The proof of semantic preservation, then, is a simulation diagram
  of the ``option'' kind. -/
theorem transf_step_correct :
    ∀ s1 t s2, RTL.step S ge s1 t s2 →
    ∀ s1' (_MS : match_states s1 s1'),
    (∃ s2', RTL.step S tge s1' t s2' ∧ match_states s2 s2')
    ∨ (measure s2 < measure s1 ∧ t = Events.E0 ∧ match_states s2 s1') := by
  intro source trace source' hstep target hmatch
  have hsymbols := symbols_preserved TRANSL
  have hsenv := senv_preserved_eq TRANSL
  change StepSimulationResult S ge tge source trace source' target
  cases hstep with
  | exec_Inop stack fn sp pc regs mem succ hcode =>
      cases hmatch <;> first
        | exact stepInop S hcode (.match_states_normal ‹_› ‹_› ‹_›)
        | exact stepInop S hcode (.match_states_interm ‹_› ‹_› ‹_› ‹_› ‹_›)
  | exec_Iop stack fn sp pc regs mem op args dest succ value hcode heval =>
      cases hmatch <;> first
        | exact stepOp S (Op.eval_operation_preserved (fun id => hsymbols id)) hcode heval
            (.match_states_normal ‹_› ‹_› ‹_›)
        | exact stepOp S (Op.eval_operation_preserved (fun id => hsymbols id)) hcode heval
            (.match_states_interm ‹_› ‹_› ‹_› ‹_› ‹_›)
  | exec_Iload stack fn sp pc regs mem chunk addr args dest succ address value
      hcode heval hload =>
      cases hmatch <;> first
        | exact stepLoad S
            (Op.eval_addressing_preserved (fun id => hsymbols id))
            hcode heval hload (.match_states_normal ‹_› ‹_› ‹_›)
        | exact stepLoad S
            (Op.eval_addressing_preserved (fun id => hsymbols id))
            hcode heval hload (.match_states_interm ‹_› ‹_› ‹_› ‹_› ‹_›)
  | exec_Istore stack fn sp pc regs mem chunk addr args sourceReg succ address mem'
      hcode heval hstore =>
      cases hmatch <;> first
        | exact stepStore S
            (Op.eval_addressing_preserved (fun id => hsymbols id))
            hcode heval hstore (.match_states_normal ‹_› ‹_› ‹_›)
        | exact stepStore S
            (Op.eval_addressing_preserved (fun id => hsymbols id))
            hcode heval hstore (.match_states_interm ‹_› ‹_› ‹_› ‹_› ‹_›)
  | exec_Icall stack fn sp pc regs mem sig callee args result succ fd
      hcode hfind hsig =>
      cases hmatch <;> first
        | exact stepCall S TRANSL hcode hfind hsig (.match_states_normal ‹_› ‹_› ‹_›)
        | exact stepCall S TRANSL hcode hfind hsig
            (.match_states_interm ‹_› ‹_› ‹_› ‹_› ‹_›)
  | exec_Itailcall stack fn block pc regs mem sig callee args fd mem'
      hcode hfind hsig hfree =>
      cases hmatch <;> first
        | exact stepTailcall S TRANSL hcode hfind hsig hfree (.match_states_normal ‹_› ‹_› ‹_›)
        | exact stepTailcall S TRANSL hcode hfind hsig hfree
            (.match_states_interm ‹_› ‹_› ‹_› ‹_› ‹_›)
  | exec_Ibuiltin stack fn sp pc regs mem ef args res succ values t value mem'
      hcode hargs hcall =>
      cases hmatch <;> first
        | exact stepBuiltin S hS hsenv hcode hargs hcall (.match_states_normal ‹_› ‹_› ‹_›)
        | exact stepBuiltin S hS hsenv hcode hargs hcall
            (.match_states_interm ‹_› ‹_› ‹_› ‹_› ‹_›)
  | exec_Icond stack fn sp pc regs mem cond args yes no result next hcode heval hnext =>
      cases hmatch <;> first
        | exact stepCond S hcode heval hnext (.match_states_normal ‹_› ‹_› ‹_›)
        | exact stepCond S hcode heval hnext
            (.match_states_interm ‹_› ‹_› ‹_› ‹_› ‹_›)
  | exec_Ijumptable stack fn sp pc regs mem arg table index next hcode hreg hnth =>
      cases hmatch <;> first
        | exact stepJumptable S hcode hreg hnth (.match_states_normal ‹_› ‹_› ‹_›)
        | exact stepJumptable S hcode hreg hnth
            (.match_states_interm ‹_› ‹_› ‹_› ‹_› ‹_›)
  | exec_Ireturn stack fn block pc regs mem arg mem' hcode hfree =>
      cases hmatch <;> first
        | exact stepReturn S hcode hfree (.match_states_normal ‹_› ‹_› ‹_›)
        | exact stepReturn S hcode hfree
            (.match_states_interm ‹_› ‹_› ‹_› ‹_› ‹_›)
  | exec_function_internal stack fn args mem mem' block htypes halloc =>
      exact stepInternalFunction S htypes halloc hmatch
  | exec_function_external stack ef args result t mem mem' hcall =>
      exact stepExternalFunction S hS hsenv hcall hmatch
  | exec_return result fn sp pc regs stack value mem =>
      exact stepReturnstate S hmatch

include TRANSL in
theorem transf_initial_states :
    ∀ st1, RTL.initial_state prog st1 →
    ∃ st2, RTL.initial_state tprog st2 ∧ match_states st1 st2 := by
  intro source hsource
  cases hsource with
  | initial_state_intro block fd mem hmem hsymbol hfun hsig =>
      have htmem : Genv.init_mem tprog = some mem := Genv.init_mem_transf TRANSL _ hmem
      have htsymbol : Genv.find_symbol (Genv.globalenv tprog)
          tprog.prog_main = some block := by
        rw [Linking.match_program_main TRANSL, symbols_preserved TRANSL]
        exact hsymbol
      have htfun := funct_ptr_translated TRANSL _ _ hfun
      have htsig : RTL.funsig (transf_fundef fd) = AST.signature_main := by
        rw [sig_preserved]
        exact hsig
      exact ⟨.Callstate [] (transf_fundef fd) [] mem,
        .initial_state_intro block (transf_fundef fd) mem htmem htsymbol htfun htsig,
        .match_states_call .match_stackframes_nil .lessdef_list_nil
          (Mem.extends_refl _)⟩

theorem transf_final_states :
    ∀ st1 st2 r,
    match_states st1 st2 → RTL.final_state st1 r → RTL.final_state st2 r := by
  intro source target result hmatch hfinal
  cases hfinal with
  | final_state_intro result mem =>
      cases hmatch with
      | match_states_return hstacks hvalue hmem =>
          rename_i targetStack targetValue targetMem
          cases hstacks
          have heq : targetValue = .Vint result :=
            (lessdef_eq_of_ne_undef hvalue (by simp)).symm
          subst targetValue
          exact .final_state_intro result targetMem

include TRANSL hS in
/-- The preservation of the observable behavior of the program then
  follows. -/
theorem transf_program_correct :
    Smallstep.forward_simulation (RTL.semantics S prog) (RTL.semantics S tprog) := by
  apply Smallstep.forward_simulation_opt _ _ (senv_preserved TRANSL).2.1 match_states
  · exact transf_initial_states TRANSL
  · exact transf_final_states
  · exact transf_step_correct TRANSL S hS

end PRESERVATION

end CompCert.Tailcallproof

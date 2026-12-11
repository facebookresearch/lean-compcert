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

import CompCert.backend.Conventions
import CompCert.backend.Linear
import CompCert.common.Values
import CompCert.lean.support.ExtSpecProps

-- Lean port of CompCert 3.17 backend/Lineartyping.v; differences: see docs/mirror/ADAPTATIONS.md

-- Lean: Rocq's `external_call_well_typed` (an axiom consequence) is
-- `Events.external_call_well_typed_props S hS` under the port's hypotheses (lean/support/ExtSpecProps).

namespace CompCert.Lineartyping

/-! Type-checking Linear code. -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import AST.
-- Rocq: Require Import Integers.
-- Rocq: Require Import Values.
-- Rocq: Require Import Globalenvs.
-- Rocq: Require Import Memory.
-- Rocq: Require Import Events.
-- Rocq: Require Import Op.
-- Rocq: Require Import Machregs.
-- Rocq: Require Import Locations.
-- Rocq: Require Import Conventions.
-- Rocq: Require Import LTL.
-- Rocq: Require Import Linear.
-- (LTL is opened only for the names below: its other names clash with Linear's.)
open CompCert.Coqlib CompCert.AST CompCert.Integers CompCert.Values CompCert.Globalenvs
  CompCert.Events CompCert.Op CompCert.Machregs CompCert.Locations CompCert.Conventions
  CompCert.Linear
open CompCert.Conventions1
open LTL (undef_regs return_regs call_regs undef_caller_save_regs)

/-! The rules are presented as boolean-valued functions so that we
  get an executable type-checker for free. -/

section WT_INSTR

variable (funct: function)

def slot_valid (sl: slot) (ofs: Int) (ty: AST.typ): Bool :=
  (match sl with
   | Local => decide (0 ≤ ofs)
   | Outgoing => decide (0 ≤ ofs)
   | Incoming => decide (S Incoming ofs ty ∈ AST.regs_of_rpairs (loc_parameters funct.fn_sig)))
  && decide (typealign ty ∣ ofs)

def slot_writable (sl: slot) : Bool :=
  match sl with
  | Local => true
  | Outgoing => true
  | Incoming => false

def loc_valid (l: loc) : Bool :=
  match l with
  | R _r => true
  | S Local ofs ty => slot_valid funct Local ofs ty
  | S _ _ _ => false

def wt_builtin_res (ty: AST.typ) (res: AST.builtin_res Machregs.mreg) : Bool :=
  match res with
  | .BR r => AST.subtype ty (Machregs.mreg_type r)
  | .BR_none => true
  | .BR_splitlong hi lo => wt_builtin_res .Tint hi && wt_builtin_res .Tint lo

def wt_instr (i: instruction) : Bool :=
  match i with
  | .Lgetstack sl ofs ty r =>
      AST.subtype ty (Machregs.mreg_type r) && slot_valid funct sl ofs ty
  | .Lsetstack _r sl ofs ty =>
      slot_valid funct sl ofs ty && slot_writable sl
  | .Lop op args res =>
      match Op.is_move_operation op args with
      | some arg =>
          AST.subtype (Machregs.mreg_type arg) (Machregs.mreg_type res)
      | none =>
          let (_targs, tres) := Op.type_of_operation op
          AST.subtype tres (Machregs.mreg_type res)
  | .Lload chunk _addr _args dst =>
      AST.subtype (AST.type_of_chunk chunk) (Machregs.mreg_type dst)
  | .Ltailcall sg _ros =>
      decide (size_arguments sg = 0)
  | .Lbuiltin ef args res =>
      wt_builtin_res ((AST.proj_sig_res (AST.ef_sig ef))) res
      && (AST.params_of_builtin_args args).all (loc_valid funct)
  | _ =>
      true

end WT_INSTR

def wt_code (f: function) (c: code) : Bool :=
  c.all (wt_instr f)

def wt_function (f: function) : Bool :=
  wt_code f f.fn_code

/-! Typing the run-time state. -/

def wt_locset (ls: locset) : Prop :=
  ∀ l, Val.has_type (ls l) (Loc.type l)

theorem wt_setreg :
    ∀ ls r v,
    Val.has_type v (Machregs.mreg_type r) → wt_locset ls → wt_locset (Locmap.set (R r) v ls) := by
  intro ls r v hv hls l
  unfold Locmap.set
  by_cases heq : R r = l
  · subst l; rw [if_pos rfl]; exact hv
  · rw [if_neg heq]
    by_cases hd : Loc.diff (R r) l
    · rw [if_pos hd]; exact hls l
    · rw [if_neg hd]; simp [Val.has_type]

theorem wt_setstack :
    ∀ ls sl ofs ty v,
    wt_locset ls → wt_locset (Locmap.set (S sl ofs ty) v ls) := by
  intro ls sl ofs ty v hls l
  unfold Locmap.set
  by_cases heq : S sl ofs ty = l
  · subst l
    rw [if_pos rfl]
    cases ty <;> cases v <;>
      simp [Loc.type, AST.chunk_of_type, Val.load_result, Values.Val.load_result, Val.has_type,
        Archi.ptr64]
  · rw [if_neg heq]
    by_cases hd : Loc.diff (S sl ofs ty) l
    · rw [if_pos hd]; exact hls l
    · rw [if_neg hd]; simp [Val.has_type]

theorem wt_undef_regs :
    ∀ rs ls, wt_locset ls → wt_locset (undef_regs rs ls) := by
  intro rs
  induction rs with
  | nil => intro ls h; exact h
  | cons r rs ih =>
      intro ls h
      apply wt_setreg
      · simp [Val.has_type]
      · exact ih ls h

theorem wt_call_regs :
    ∀ ls, wt_locset ls → wt_locset (call_regs ls) := by
  intro ls h l
  cases l with
  | R r => exact h (R r)
  | S sl pos ty =>
      cases sl with
      | Local => simp [LTL.call_regs, Val.has_type]
      | Incoming => simpa [LTL.call_regs, Loc.type] using h (S Outgoing pos ty)
      | Outgoing => simp [LTL.call_regs, Val.has_type]

theorem wt_return_regs :
    ∀ caller callee,
    wt_locset caller → wt_locset callee → wt_locset (return_regs caller callee) := by
  intro caller callee hcaller hcallee l
  cases l with
  | R r =>
      simp only [LTL.return_regs]
      split
      · exact hcaller (R r)
      · exact hcallee (R r)
  | S sl ofs ty =>
      cases sl with
      | Outgoing => simp [LTL.return_regs, Val.has_type]
      | Local => exact hcaller (S Local ofs ty)
      | Incoming => exact hcaller (S Incoming ofs ty)

theorem wt_undef_caller_save_regs :
    ∀ ls, wt_locset ls → wt_locset (undef_caller_save_regs ls) := by
  intro ls h l
  cases l with
  | R r =>
      simp only [LTL.undef_caller_save_regs]
      split
      · exact h (R r)
      · simp [Val.has_type]
  | S sl ofs ty =>
      cases sl with
      | Outgoing => simp [LTL.undef_caller_save_regs, Val.has_type]
      | Local => exact h (S Local ofs ty)
      | Incoming => exact h (S Incoming ofs ty)

theorem wt_init :
    wt_locset (Locmap.init .Vundef) := by
  intro l
  simp [Locmap.init, Val.has_type]

-- Lean: Conventions1's `typSubtype` is the port's copy of AST's `subtype`.
private theorem typSubtype_eq (ty1 ty2 : AST.typ) : typSubtype ty1 ty2 = AST.subtype ty1 ty2 := by
  cases ty1 <;> cases ty2 <;> rfl

-- Lean: `destruct v; exact I` of Rocq's proofs.
private theorem hiword_has_type (v : val) : Val.has_type (Val.hiword v) .Tint := by
  cases v <;> simp [Val.hiword, Val.has_type]

-- Lean: `destruct v; exact I` of Rocq's proofs.
private theorem loword_has_type (v : val) : Val.has_type (Val.loword v) .Tint := by
  cases v <;> simp [Val.loword, Val.has_type]

theorem wt_setpair :
    ∀ sg v rs,
    Val.has_type v ((AST.proj_sig_res sg)) →
    wt_locset rs →
    wt_locset (Locmap.setpair (loc_result sg) v rs) := by
  intro sg v rs hv hrs
  have A := loc_result_pair sg
  have B := loc_result_type sg
  cases hres : loc_result sg with
  | One r =>
      simp only [Locmap.setpair]
      apply wt_setreg _ _ _ _ hrs
      rw [hres] at B
      exact Values.Val.has_subtype _ _ _ (by rw [← typSubtype_eq]; exact B) hv
  | Twolong hi lo =>
      rw [hres] at A
      simp only [Locmap.setpair]
      apply wt_setreg
      · exact Values.Val.has_subtype _ _ _ (by rw [← typSubtype_eq]; exact A.2.2.2.1)
          (loword_has_type v)
      · apply wt_setreg _ _ _ _ hrs
        exact Values.Val.has_subtype _ _ _ (by rw [← typSubtype_eq]; exact A.2.2.1)
          (hiword_has_type v)

theorem wt_setres :
    ∀ res ty v rs,
    wt_builtin_res ty res = true →
    Val.has_type v ty →
    wt_locset rs →
    wt_locset (Locmap.setres res v rs) := by
  intro res
  induction res with
  | BR r =>
      intro ty v rs h hv hrs
      simp only [wt_builtin_res] at h
      exact wt_setreg _ _ _ (Values.Val.has_subtype _ _ _ h hv) hrs
  | BR_none => intro ty v rs _ _ hrs; exact hrs
  | BR_splitlong hi lo ihHi ihLo =>
      intro ty v rs h hv hrs
      simp only [wt_builtin_res, Bool.and_eq_true] at h
      exact ihLo _ _ _ h.2 (loword_has_type v) (ihHi _ _ _ h.1 (hiword_has_type v) hrs)

theorem wt_find_label :
    ∀ f lbl c,
    wt_function f = true →
    find_label lbl f.fn_code = some c →
    wt_code f c = true := by
  intro f lbl c
  unfold wt_function
  generalize f.fn_code = c0
  induction c0 with
  | nil => intro _ h; simp [find_label] at h
  | cons a c0 ih =>
      intro hwt hfind
      simp only [wt_code, List.all_cons, Bool.and_eq_true] at hwt
      simp only [find_label] at hfind
      split at hfind
      · cases hfind; exact hwt.2
      · exact ih hwt.2 hfind

/-- In addition to type preservation during evaluation, we also show
  properties of the environment `ls` at call points and at return points.
  These properties are used in the proof of the `Stacking` pass.
  For call points, we have that the current environment `ls` and the
  one from the top call stack agree on the `Outgoing` locations
  used for parameter passing. -/
def agree_outgoing_arguments (sg: AST.signature) (ls pls: locset) : Prop :=
  ∀ ty ofs,
  S Outgoing ofs ty ∈ AST.regs_of_rpairs (loc_arguments sg) →
  ls (S Outgoing ofs ty) = pls (S Outgoing ofs ty)

/-- For return points, we have that all `Outgoing` stack locations have
  been set to `Vundef`. -/
def outgoing_undef (ls: locset) : Prop :=
  ∀ ty ofs, ls (S Outgoing ofs ty) = .Vundef

/-- Soundness of the type system -/
def wt_fundef (fd: fundef) : Prop :=
  match fd with
  | .Internal f => wt_function f = true
  | .External _ef => True

inductive wt_callstack: List stackframe → Prop where
  | wt_callstack_nil:
      wt_callstack []
  | wt_callstack_cons: ∀ {f sp rs c s}
        (WTSTK: wt_callstack s)
        (WTF: wt_function f = true)
        (WTC: wt_code f c = true)
        (WTRS: wt_locset rs),
      wt_callstack (.Stackframe f sp rs c :: s)

export wt_callstack (wt_callstack_nil wt_callstack_cons)

theorem wt_parent_locset :
    ∀ s, wt_callstack s → wt_locset (parent_locset s) := by
  intro s h
  cases h with
  | wt_callstack_nil => exact wt_init
  | wt_callstack_cons _ _ _ WTRS => exact WTRS

inductive wt_state: state → Prop where
  | wt_regular_state: ∀ {s f sp c rs m}
        (WTSTK: wt_callstack s )
        (WTF: wt_function f = true)
        (WTC: wt_code f c = true)
        (WTRS: wt_locset rs),
      wt_state (.State s f sp c rs m)
  | wt_call_state: ∀ {s fd rs m}
        (WTSTK: wt_callstack s)
        (WTFD: wt_fundef fd)
        (WTRS: wt_locset rs)
        (AGCS: agree_callee_save rs (parent_locset s))
        (AGARGS: agree_outgoing_arguments (funsig fd) rs (parent_locset s)),
      wt_state (.Callstate s fd rs m)
  | wt_return_state: ∀ {s rs m}
        (WTSTK: wt_callstack s)
        (WTRS: wt_locset rs)
        (AGCS: agree_callee_save rs (parent_locset s))
        (UOUT: outgoing_undef rs),
      wt_state (.Returnstate s rs m)

export wt_state (wt_regular_state wt_call_state wt_return_state)

/-! Preservation of state typing by transitions -/

section SOUNDNESS

variable {prog: program}
local notation "ge" => Globalenvs.Genv.globalenv prog

variable (wt_prog:
  ∀ i fd, (i, AST.globdef.Gfun fd) ∈ prog.prog_defs → wt_fundef fd)

include wt_prog in
theorem wt_find_function :
    ∀ ros rs f, find_function ge ros rs = some f → wt_fundef f := by
  intro ros rs f H
  have X : ∃ i, (i, AST.globdef.Gfun f) ∈ prog.prog_defs := by
    cases ros with
    | inl r =>
        exact Globalenvs.Genv.find_funct_inversion prog _ _ H
    | inr s =>
        simp only [find_function] at H
        cases hs : Globalenvs.Genv.find_symbol ge s with
        | none => simp [hs] at H
        | some b => rw [hs] at H; exact Globalenvs.Genv.find_funct_ptr_inversion prog _ _ H
  obtain ⟨i, IN⟩ := X
  exact wt_prog i f IN

-- Lean: the external-call specification `S` of the port's semantics and its properties `hS`
-- (Rocq: the `external_call` axioms), used by `external_call_well_typed`.
variable (S : ExtSpec) (hS : S.Properties)

include wt_prog hS in
theorem step_type_preservation :
    ∀ S1 t S2, step S ge S1 t S2 → wt_state S1 → wt_state S2 := by
  intro S1 t S2 hstep WTS
  cases hstep <;> cases WTS
  case exec_Lgetstack.wt_regular_state s f sp sl ofs ty dst b rs m rs' H WTSTK WTF WTC WTRS =>
    -- getstack
    simp only [wt_code, List.all_cons, Bool.and_eq_true, wt_instr] at WTC
    subst rs'
    exact wt_regular_state WTSTK WTF WTC.2
      (wt_setreg _ _ _ (Values.Val.has_subtype _ _ _ WTC.1.1 (WTRS _))
        (wt_undef_regs _ _ WTRS))
  case exec_Lsetstack.wt_regular_state s f sp src sl ofs ty b rs m rs' H WTSTK WTF WTC WTRS =>
    -- setstack
    simp only [wt_code, List.all_cons, Bool.and_eq_true] at WTC
    subst rs'
    exact wt_regular_state WTSTK WTF WTC.2 (wt_setstack _ _ _ _ _ (wt_undef_regs _ _ WTRS))
  case exec_Lop.wt_regular_state s f sp op args res b rs m v rs' H H0 WTSTK WTF WTC WTRS =>
    -- op
    simp only [wt_code, List.all_cons, Bool.and_eq_true, wt_instr] at WTC
    subst rs'
    cases ISMOVE : Op.is_move_operation op args with
    | some src =>
        -- move
        rw [ISMOVE] at WTC
        obtain ⟨rfl, rfl⟩ := Op.is_move_operation_correct _ _ _ ISMOVE
        have hv : v = rs (R src) := by
          simpa [LTL.reglist, Op.eval_operation] using H.symm
        exact wt_regular_state WTSTK WTF WTC.2
          (wt_setreg _ _ _ (Values.Val.has_subtype _ _ _ WTC.1 (hv ▸ WTRS (R src)))
            (wt_undef_regs _ _ WTRS))
    | none =>
        -- other ops
        rw [ISMOVE] at WTC
        have hne : op ≠ Op.Omove := by
          intro hop
          subst op
          cases args with
          | nil => simp [Op.eval_operation, LTL.reglist] at H
          | cons arg tail =>
              cases tail with
              | nil => simp [Op.is_move_operation] at ISMOVE
              | cons arg' tail' =>
                  cases tail' <;> simp [Op.eval_operation, LTL.reglist] at H
        exact wt_regular_state WTSTK WTF WTC.2
          (wt_setreg _ _ _
            (Values.Val.has_subtype _ _ _ WTC.1 (Op.type_of_operation_sound _ _ _ _ _ _ hne H))
            (wt_undef_regs _ _ WTRS))
  case exec_Lload.wt_regular_state s f sp chunk addr args dst b rs m a v rs' H H0 H1
      WTSTK WTF WTC WTRS =>
    -- load
    simp only [wt_code, List.all_cons, Bool.and_eq_true, wt_instr] at WTC
    subst rs'
    have hty : Val.has_type v (AST.type_of_chunk chunk) := by
      cases a <;> simp [Mem.loadv] at H0
      exact Mem.load_type _ _ _ _ _ H0
    exact wt_regular_state WTSTK WTF WTC.2
      (wt_setreg _ _ _ (Values.Val.has_subtype _ _ _ WTC.1 hty) (wt_undef_regs _ _ WTRS))
  case exec_Lstore.wt_regular_state s f sp chunk addr args src b rs m m' a rs' H H0 H1
      WTSTK WTF WTC WTRS =>
    -- store
    simp only [wt_code, List.all_cons, Bool.and_eq_true] at WTC
    subst rs'
    exact wt_regular_state WTSTK WTF WTC.2 (wt_undef_regs _ _ WTRS)
  case exec_Lcall.wt_regular_state s f sp sig ros b rs m f' H H0 WTSTK WTF WTC WTRS =>
    -- call
    simp only [wt_code, List.all_cons, Bool.and_eq_true] at WTC
    refine wt_call_state (wt_callstack_cons WTSTK WTF WTC.2 WTRS)
      (wt_find_function wt_prog _ _ _ H) WTRS (fun _ _ => rfl) ?_
    intro _ _ _; rfl
  case exec_Ltailcall.wt_regular_state s f stk sig ros b rs m rs' f' m' H H0 H1 H2
      WTSTK WTF WTC WTRS =>
    -- tailcall
    simp only [wt_code, List.all_cons, Bool.and_eq_true, wt_instr, decide_eq_true_eq] at WTC
    subst rs'
    refine wt_call_state WTSTK (wt_find_function wt_prog _ _ _ H0)
      (wt_return_regs _ _ (wt_parent_locset _ WTSTK) WTRS) ?_ ?_
    · intro l hl
      cases l with
      | R r => simp only [callee_save_loc] at hl; simp [LTL.return_regs, hl]
      | S sl ofs ty =>
          cases sl <;> simp [LTL.return_regs, callee_save_loc] at hl ⊢
    · intro ty ofs H3
      have hposs := zero_size_arguments_tailcall_possible _ WTC.1
      rw [← H1] at H3
      exact absurd H3 (hposs _)
  case exec_Lbuiltin.wt_regular_state s f sp rs m ef args res b vargs vres rs' m' H H0 H1
      WTSTK WTF WTC WTRS =>
    -- builtin
    simp only [wt_code, List.all_cons, Bool.and_eq_true, wt_instr] at WTC
    subst rs'
    exact wt_regular_state WTSTK WTF WTC.2
      (wt_setres _ _ _ _ WTC.1.1
        (Events.external_call_well_typed_props S hS ef _ _ _ _ _ _ (by assumption))
        (wt_undef_regs _ _ WTRS))
  case exec_Llabel.wt_regular_state s f sp lbl b rs m WTSTK WTF WTC WTRS =>
    -- label
    simp only [wt_code, List.all_cons, Bool.and_eq_true] at WTC
    exact wt_regular_state WTSTK WTF WTC.2 WTRS
  case exec_Lgoto.wt_regular_state s f sp lbl b rs m b' H WTSTK WTF WTC WTRS =>
    -- goto
    exact wt_regular_state WTSTK WTF (wt_find_label _ _ _ WTF H) WTRS
  case exec_Lcond_true.wt_regular_state s f sp cond args lbl b rs m rs' b' H H0 H1
      WTSTK WTF WTC WTRS =>
    -- cond branch, taken
    subst rs'
    exact wt_regular_state WTSTK WTF (wt_find_label _ _ _ WTF H1) (wt_undef_regs _ _ WTRS)
  case exec_Lcond_false.wt_regular_state s f sp cond args lbl b rs m rs' H H0
      WTSTK WTF WTC WTRS =>
    -- cond branch, not taken
    subst rs'
    simp only [wt_code, List.all_cons, Bool.and_eq_true] at WTC
    exact wt_regular_state WTSTK WTF WTC.2 (wt_undef_regs _ _ WTRS)
  case exec_Ljumptable.wt_regular_state s f sp arg tbl b rs m n lbl b' rs' H H0 H1 H2
      WTSTK WTF WTC WTRS =>
    -- jumptable
    subst rs'
    exact wt_regular_state WTSTK WTF (wt_find_label _ _ _ WTF H1) (wt_undef_regs _ _ WTRS)
  case exec_Lreturn.wt_regular_state s f stk b rs m m' H WTSTK WTF WTC WTRS =>
    -- return
    refine wt_return_state WTSTK (wt_return_regs _ _ (wt_parent_locset _ WTSTK) WTRS) ?_ ?_
    · intro l hl
      cases l with
      | R r => simp only [callee_save_loc] at hl; simp [LTL.return_regs, hl]
      | S sl ofs ty =>
          cases sl <;> simp [LTL.return_regs, callee_save_loc] at hl ⊢
    · intro ty ofs; simp [LTL.return_regs]
  case exec_function_internal.wt_call_state s f rs m rs' m' stk H H0 WTSTK WTFD WTRS AGCS AGARGS =>
    -- internal function
    simp only [wt_fundef] at WTFD
    subst rs'
    exact wt_regular_state WTSTK WTFD WTFD (wt_undef_regs _ _ (wt_call_regs _ WTRS))
  case exec_function_external.wt_call_state s ef args res rs1 rs2 m m' H H0 H1
      WTSTK WTFD WTRS AGCS AGARGS =>
    -- external function
    subst rs2
    refine wt_return_state WTSTK
      (wt_setpair _ _ _ (Events.external_call_well_typed_props S hS ef _ _ _ _ _ _ (by assumption))
        (wt_undef_caller_save_regs _ WTRS)) ?_ ?_
    · intro l hl
      rw [locmap_get_set_loc_result_callee_save _ _ _ _ hl, ← AGCS l hl]
      cases l with
      | R r => simp only [callee_save_loc] at hl; simp [LTL.undef_caller_save_regs, hl]
      | S sl ofs ty =>
          cases sl <;> simp [LTL.undef_caller_save_regs, callee_save_loc] at hl ⊢
    · intro ty ofs
      rw [locmap_get_set_loc_result _ _ _ (.S Outgoing ofs ty) trivial]
      simp [LTL.undef_caller_save_regs]
  case exec_return.wt_return_state s f sp rs0 c rs m WTSTK WTRS AGCS UOUT =>
    -- return
    cases WTSTK with
    | wt_callstack_cons WTSTK WTF WTC _ => exact wt_regular_state WTSTK WTF WTC WTRS

include wt_prog in
theorem wt_initial_state :
    ∀ S, initial_state prog S → wt_state S := by
  intro S0 h
  cases h with
  | initial_state_intro b f m0 _ _ H1 _ =>
      refine wt_call_state wt_callstack_nil ?_ wt_init ?_ ?_
      · obtain ⟨id, IN⟩ := Globalenvs.Genv.find_funct_ptr_inversion prog _ _ H1
        exact wt_prog id f IN
      · intro _ _; rfl
      · intro _ _ _; rfl

end SOUNDNESS

/-! Properties of well-typed states that are used in `Stackingproof`. -/

theorem wt_state_getstack :
    ∀ s f sp sl ofs ty rd c rs m,
    wt_state (.State s f sp (.Lgetstack sl ofs ty rd :: c) rs m) →
    slot_valid f sl ofs ty = true := by
  intro s f sp sl ofs ty rd c rs m H
  cases H with
  | wt_regular_state _ _ WTC _ =>
      simp only [wt_code, List.all_cons, Bool.and_eq_true, wt_instr] at WTC
      exact WTC.1.2

theorem wt_state_setstack :
    ∀ s f sp sl ofs ty r c rs m,
    wt_state (.State s f sp (.Lsetstack r sl ofs ty :: c) rs m) →
    slot_valid f sl ofs ty = true ∧ slot_writable sl = true := by
  intro s f sp sl ofs ty r c rs m H
  cases H with
  | wt_regular_state _ _ WTC _ =>
      simp only [wt_code, List.all_cons, Bool.and_eq_true, wt_instr] at WTC
      exact WTC.1

theorem wt_state_tailcall :
    ∀ s f sp sg ros c rs m,
    wt_state (.State s f sp (.Ltailcall sg ros :: c) rs m) →
    size_arguments sg = 0 := by
  intro s f sp sg ros c rs m H
  cases H with
  | wt_regular_state _ _ WTC _ =>
      simp only [wt_code, List.all_cons, Bool.and_eq_true, wt_instr, decide_eq_true_eq] at WTC
      exact WTC.1

theorem wt_state_builtin :
    ∀ s f sp ef args res c rs m,
    wt_state (.State s f sp (.Lbuiltin ef args res :: c) rs m) →
    (AST.params_of_builtin_args args).all (loc_valid f) = true := by
  intro s f sp ef args res c rs m H
  cases H with
  | wt_regular_state _ _ WTC _ =>
      simp only [wt_code, List.all_cons, Bool.and_eq_true, wt_instr] at WTC
      exact WTC.1.2

theorem wt_callstate_wt_regs :
    ∀ s f rs m,
    wt_state (.Callstate s f rs m) →
    ∀ r, Val.has_type (rs (R r)) (Machregs.mreg_type r) := by
  intro s f rs m H r
  cases H with
  | wt_call_state _ _ WTRS _ _ => exact WTRS (R r)

theorem wt_callstate_agree :
    ∀ s f rs m,
    wt_state (.Callstate s f rs m) →
    agree_callee_save rs (parent_locset s) ∧ agree_outgoing_arguments (funsig f) rs (parent_locset s) := by
  intro s f rs m H
  cases H with
  | wt_call_state _ _ _ AGCS AGARGS => exact ⟨AGCS, AGARGS⟩

theorem wt_returnstate_agree :
    ∀ s rs m,
    wt_state (.Returnstate s rs m) →
    agree_callee_save rs (parent_locset s) ∧ outgoing_undef rs := by
  intro s rs m H
  cases H with
  | wt_return_state _ _ AGCS UOUT => exact ⟨AGCS, UOUT⟩

end CompCert.Lineartyping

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

import CompCert.backend.Constprop
import CompCert.x86.ConstpropOpproof
import CompCert.x86.ValueAOp
import CompCert.lean.support.ExtSpecProps
import CompCert.lean.support.SenvEq
import CompCert.lean.support.ValueAnalysisProps

-- Lean port of CompCert 3.17 backend/Constpropproof.v; differences: see docs/mirror/ADAPTATIONS.md

-- Lean: `external_call ef` takes the external-call specification `S` explicitly
-- (`Events.external_call S ef`, ADAPTATIONS).

namespace CompCert.Constpropproof

/-! Correctness proof for constant propagation. -/

-- Rocq: Require Import Coqlib Maps Integers Floats Lattice Kildall.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Values Builtins Events Memory Globalenvs Smallstep.
-- Rocq: Require Compopts Machregs.
-- Rocq: Require Import Op Registers RTL.
-- Rocq: Require Import Liveness ValueDomain ValueAOp ValueAnalysis.
-- Rocq: Require Import ConstpropOp ConstpropOpproof Constprop.
open CompCert.Coqlib CompCert.Maps CompCert.Integers CompCert.Floats CompCert.Lattice
  CompCert.Kildall CompCert.AST CompCert.Linking CompCert.Values CompCert.Builtins CompCert.Events
  CompCert.Globalenvs CompCert.Smallstep CompCert.Op CompCert.Registers CompCert.RTL
  CompCert.Liveness CompCert.ValueDomain CompCert.ValueAOp CompCert.ValueAnalysis
  CompCert.ConstpropOp CompCert.ConstpropOpproof CompCert.Constprop

def match_prog (prog tprog : RTL.program) :=
  Linking.match_program (fun cu f tf => tf = Constprop.transf_fundef (ValueAnalysis.romem_for cu) f)
    Eq prog tprog

theorem transf_program_match :
    ∀ prog, match_prog prog (Constprop.transf_program prog) := by
  intro prog
  exact Linking.match_transform_program_contextual _ _ _ (fun _ => rfl)

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfTotallContextualLink` (no
-- declaration in Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the
-- instance is declared (ADAPTATIONS LP1).
private instance TransfConstpropLink : Linking.TransfLink match_prog :=
  Linking.TransfTotallContextualLink Constprop.transf_function ValueAnalysis.romem_for

-- Lean: `simp` lemmas (unfoldings of the transformation), local to this file.
@[local simp] private theorem transfRos_symbol (ae : aenv) (id : AST.ident) :
    Constprop.transf_ros ae (.inr id) = .inr id := rfl

@[local simp] private theorem successorRec_zero (fn : RTL.function) (ae : aenv) (pc : RTL.node) :
    Constprop.successor_rec 0 fn ae pc = pc := rfl

@[local simp] private theorem transfFunction_sig (rm : romem) (fn : RTL.function) :
    (Constprop.transf_function rm fn).fn_sig = fn.fn_sig := rfl

@[local simp] private theorem transfFunction_params (rm : romem) (fn : RTL.function) :
    (Constprop.transf_function rm fn).fn_params = fn.fn_params := rfl

@[local simp] private theorem transfFunction_stacksize (rm : romem) (fn : RTL.function) :
    (Constprop.transf_function rm fn).fn_stacksize = fn.fn_stacksize := rfl

@[local simp] private theorem transfFunction_entrypoint (rm : romem) (fn : RTL.function) :
    (Constprop.transf_function rm fn).fn_entrypoint = fn.fn_entrypoint := rfl

@[local simp] private theorem transfFundef_sig (rm : romem) (fd : RTL.fundef) :
    RTL.funsig (Constprop.transf_fundef rm fd) = RTL.funsig fd := by
  cases fd <;> rfl

@[local simp] private theorem transfProgram_public (program : RTL.program) :
    (Constprop.transf_program program).prog_public = program.prog_public := rfl

@[local simp] private theorem transfProgram_main (program : RTL.program) :
    (Constprop.transf_program program).prog_main = program.prog_main := rfl

@[local simp] private theorem transfProgram_defs_length (program : RTL.program) :
    (Constprop.transf_program program).prog_defs.length = program.prog_defs.length := by
  simp [Constprop.transf_program, AST.transform_program]


section PRESERVATION

variable {prog tprog : RTL.program}
variable (TRANSL : match_prog prog tprog)
local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

-- Lean: the port's semantics take the external-call specification `S` (and its properties).
variable (S : ExtSpec) (hS : S.Properties)
-- Lean: P3 (Rocq's `node` is `positive`): the internal functions of `prog` have positive entry
-- points and successors (premise of `ValueAnalysis.sound_step`; ADAPTATIONS AN-V2).
variable (POS : ValueAnalysis.genv_nodes_positive (Genv.globalenv prog))

/-! # Correctness of the code transformation -/

include TRANSL in
/-- We now show that the transformed code after constant propagation
  has the same semantics as the original code. -/
theorem symbols_preserved :
    ∀ (s : AST.ident), Genv.find_symbol tge s = Genv.find_symbol ge s :=
  Genv.find_symbol_match TRANSL

include TRANSL in
theorem senv_preserved :
    Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Genv.senv_match TRANSL

include TRANSL in
theorem functions_translated :
    ∀ (v : val) (f : fundef),
    Genv.find_funct ge v = some f →
    ∃ cunit, Genv.find_funct tge v = some (Constprop.transf_fundef (ValueAnalysis.romem_for cunit) f) ∧
      Linking.linkorder cunit prog := by
  intro v f h
  obtain ⟨cu, tf, A, B, C⟩ := Genv.find_funct_match TRANSL v f h
  subst tf
  exact ⟨cu, A, C⟩

include TRANSL in
theorem function_ptr_translated :
    ∀ (b : block) (f : fundef),
    Genv.find_funct_ptr ge b = some f →
    ∃ cunit, Genv.find_funct_ptr tge b = some (Constprop.transf_fundef (ValueAnalysis.romem_for cunit) f) ∧
      Linking.linkorder cunit prog := by
  intro b f h
  obtain ⟨cu, tf, A, B, C⟩ := Genv.find_funct_ptr_match TRANSL b f h
  subst tf
  exact ⟨cu, A, C⟩

-- Lean: the symbol environments are equal (stronger than Rocq's `Senv.equiv`): the port's
-- external-call hypothesis `S.Properties` has no symbol-preservation property (Rocq's
-- `ec_symbols_preserved`), so external calls are transported along this equality.
include TRANSL in
private theorem senv_preserved_eq : Genv.to_senv tge = Genv.to_senv ge := by
  obtain ⟨hs, hn⟩ := SenvEq.add_globals_symb (fun a b h => h.1) _ _ TRANSL.1
    (Genv.empty_genv prog.prog_public) (Genv.empty_genv tprog.prog_public) rfl rfl
  have E := senv_preserved TRANSL
  refine SenvEq.senv_ext (funext E.1) (funext E.2.1) ?_ (funext E.2.2) hn.symm
  funext b
  show Genv.invert_symbol (Genv.globalenv tprog) b = Genv.invert_symbol (Genv.globalenv prog) b
  unfold Genv.invert_symbol
  rw [show (Genv.globalenv tprog).genv_symb = (Genv.globalenv prog).genv_symb from hs.symm]

theorem sig_function_translated :
    ∀ rm f,
    funsig (Constprop.transf_fundef rm f) = funsig f := by
  intro rm f
  cases f <;> rfl

theorem init_regs_lessdef :
    ∀ rl vl1 vl2,
    Val.lessdef_list vl1 vl2 →
    regs_lessdef (init_regs vl1 rl) (init_regs vl2 rl) := by
  intro rl
  induction rl with
  | nil => intro vl1 vl2 _ r; simp only [init_regs, Regmap.gi]; exact Val.lessdef_refl _
  | cons r rl ih =>
    intro vl1 vl2 H
    cases H with
    | lessdef_list_nil => intro r'; simp only [init_regs, Regmap.gi]; exact Val.lessdef_refl _
    | lessdef_list_cons hv hl => exact set_reg_lessdef _ _ _ _ _ hv (ih _ _ hl)

-- Lean: `rs#r` is defined when the register is (used by `transf_ros_correct` and the jump-table case).
private theorem lessdefEqOfNeUndef {source target : val}
    (h : Val.lessdef source target) (hne : source ≠ .Vundef) : source = target := by
  cases h with
  | lessdef_refl => rfl
  | lessdef_undef => contradiction

include TRANSL in
theorem transf_ros_correct :
    ∀ bc rs ae ros f rs',
    genv_match bc ge →
    ValueDomain.ematch bc rs ae →
    find_function ge ros rs = some f →
    regs_lessdef rs rs' →
    ∃ cunit,
      find_function tge (Constprop.transf_ros ae ros) rs' =
        some (Constprop.transf_fundef (ValueAnalysis.romem_for cunit) f)
    ∧ Linking.linkorder cunit prog := by
  intro bc regs ae ros fd targetRegs hgenv hematch hfind hregs
  cases ros with
  | inr id =>
      simp only [Constprop.transf_ros, ValueAnalysis.areg, Ptrofs.eq, Wrd.eq, RTL.find_function] at hfind ⊢
      rw [symbols_preserved TRANSL]
      cases hsymbol : Genv.find_symbol (Genv.globalenv prog) id with
      | none => simp [hsymbol] at hfind
      | some block =>
          rw [hsymbol] at hfind
          exact function_ptr_translated TRANSL _ _ hfind
  | inl reg =>
      have hfindVal : Genv.find_funct (Genv.globalenv prog) (regs.get reg) = some fd :=
        hfind
      have hsourceNe : regs.get reg ≠ .Vundef := by
        intro heq
        rw [heq] at hfindVal
        simp [Genv.find_funct] at hfindVal
      have hregEq : targetRegs.get reg = regs.get reg :=
        (lessdefEqOfNeUndef ((hregs reg)) hsourceNe).symm
      have hdefault : ∃ cu,
          RTL.find_function (Genv.globalenv tprog) (.inl reg)
          targetRegs = some (Constprop.transf_fundef (ValueAnalysis.romem_for cu) fd) ∧
          Linking.linkorder cu prog := by
        simp only [RTL.find_function]
        rw [hregEq]
        exact functions_translated TRANSL _ _ hfindVal
      cases hav : AE.get reg ae with
      | Ptr pointer =>
          cases pointer with
          | Gl id ofs =>
              by_cases hzero : ofs = Ptrofs.zero
              · subst ofs
                have hvm := hematch reg
                rw [hav] at hvm
                have hsrc := (vmatch_ptr_gl _ _ _ _ _ hgenv hvm)
                have hsourceEq : regs.get reg =
                    Genv.symbol_address (Genv.globalenv prog) id Ptrofs.zero :=
                  lessdefEqOfNeUndef hsrc hsourceNe
                have hsymbol : Genv.find_symbol (Genv.globalenv prog) id ≠ none := by
                  intro hnone
                  rw [Genv.symbol_address, hnone] at hsourceEq
                  simp at hsourceEq
                  exact hsourceNe hsourceEq
                obtain ⟨block, hsymbol⟩ := Option.ne_none_iff_exists'.mp hsymbol
                simp only [Constprop.transf_ros, ValueAnalysis.areg, Ptrofs.eq, Wrd.eq, hav, beq_iff_eq, ↓reduceIte, RTL.find_function]
                rw [symbols_preserved TRANSL, hsymbol]
                have hptr : Genv.find_funct_ptr (Genv.globalenv prog) block = some fd := by
                  rw [Genv.symbol_address, hsymbol] at hsourceEq
                  simp [Genv.find_funct, hsourceEq] at hfindVal
                  exact hfindVal
                exact function_ptr_translated TRANSL _ _ hptr
              · simpa [Constprop.transf_ros, ValueAnalysis.areg, Ptrofs.eq, Wrd.eq, hav, hzero] using hdefault
          | _ => simpa [Constprop.transf_ros, ValueAnalysis.areg, Ptrofs.eq, Wrd.eq, hav] using hdefault
      | _ => simpa [Constprop.transf_ros, ValueAnalysis.areg, Ptrofs.eq, Wrd.eq, hav] using hdefault

include TRANSL in
theorem const_for_result_correct :
    ∀ a op bc v sp m,
    const_for_result SelectOp.symbol_is_relocatable a = some op →
    vmatch bc v a →
    bc sp = .BCstack →
    genv_match bc ge →
    ∃ v', eval_operation tge (Vptr sp Ptrofs.zero) op [] m = some v' ∧ Val.lessdef v v' := by
  intro a op bc v sp m h1 h2 h3 h4
  obtain ⟨v', A, B⟩ := ConstpropOpproof.const_for_result_correct h4 h3 m SelectOp.symbol_is_relocatable a op v h1 h2
  exact ⟨v', by rw [eval_operation_preserved (symbols_preserved TRANSL)]; exact A, B⟩

-- Lean: the constructor binders are implicit (CONVENTIONS P8).
inductive match_pc (f : function) (rs : regset) (m : Mem.mem) : Nat → node → node → Prop where
  | match_pc_base : ∀ {n pc},
      match_pc f rs m n pc pc
  | match_pc_nop : ∀ {n pc s pcx},
      (f.fn_code ! pc) = some (.Inop s) →
      match_pc f rs m n s pcx →
      match_pc f rs m (n + 1) pc pcx
  | match_pc_cond : ∀ {n pc cond args s1 s2 pcx},
      (f.fn_code ! pc) = some (.Icond cond args s1 s2) →
      (∀ b,
        eval_condition cond rs##args m = some b →
        match_pc f rs m n (if b then s1 else s2) pcx) →
      match_pc f rs m (n + 1) pc pcx
export match_pc (match_pc_base match_pc_nop match_pc_cond)

private theorem matchSuccessorRecOf
    (fn : RTL.function) (regs : RTL.regset) (mem : Mem.mem) (ae : aenv)
    (hresolve : ∀ condition args expected actual,
      resolve_branch (ValueAOp.eval_static_condition condition (ValueAnalysis.aregs ae args)) =
        some expected →
      eval_condition condition (RTL.regs regs args) mem = some actual →
      actual = expected) :
    ∀ fuel pc, match_pc fn regs mem fuel pc (Constprop.successor_rec fuel fn ae pc) := by
  intro fuel
  induction fuel with
  | zero => intro pc; exact .match_pc_base
  | succ fuel ih =>
      intro pc
      cases hcode : fn.fn_code.get pc with
      | none => simpa [Constprop.successor_rec, hcode] using (match_pc.match_pc_base (f := fn) (rs := regs) (m := mem) (n := fuel + 1) (pc := pc))
      | some instr =>
          cases instr with
          | Inop succ =>
              simpa [Constprop.successor_rec, hcode] using (match_pc.match_pc_nop hcode (ih succ))
          | Icond condition args ifso ifnot =>
              cases hstatic : resolve_branch
                  (ValueAOp.eval_static_condition condition (ValueAnalysis.aregs ae args)) with
              | none =>
                  change resolve_branch
                    (ValueAOp.eval_static_condition condition
                      (List.map (fun r => AE.get r ae) args)) = none at hstatic
                  rw [Constprop.successor_rec, hcode]
                  change match_pc fn regs mem (fuel + 1) pc
                    (match resolve_branch
                      (ValueAOp.eval_static_condition condition
                        (List.map (fun r => AE.get r ae) args)) with
                     | some b => Constprop.successor_rec fuel fn ae (if b then ifso else ifnot)
                     | none => pc)
                  rw [hstatic]
                  exact .match_pc_base
              | some branch =>
                  have hpc : match_pc fn regs mem (fuel + 1) pc
                      (Constprop.successor_rec fuel fn ae (if branch then ifso else ifnot)) := by
                    apply match_pc.match_pc_cond hcode
                    intro actual hdynamic
                    have heq := hresolve condition args branch actual hstatic hdynamic
                    subst actual
                    exact ih (if branch then ifso else ifnot)
                  change resolve_branch
                    (ValueAOp.eval_static_condition condition
                      (List.map (fun r => AE.get r ae) args)) = some branch at hstatic
                  rw [Constprop.successor_rec, hcode]
                  change match_pc fn regs mem (fuel + 1) pc
                    (match resolve_branch
                      (ValueAOp.eval_static_condition condition
                        (List.map (fun r => AE.get r ae) args)) with
                     | some b => Constprop.successor_rec fuel fn ae (if b then ifso else ifnot)
                     | none => pc)
                  rw [hstatic]
                  exact hpc
          | _ =>
              simpa [Constprop.successor_rec, hcode] using
                (match_pc.match_pc_base (f := fn) (rs := regs) (m := mem) (n := fuel + 1) (pc := pc))

private theorem resolveBranchSound {actual : Option Bool} {abstract : abool}
    {expected observed : Bool} (hmatch : cmatch actual abstract)
    (hresolve : resolve_branch abstract = some expected)
    (hactual : actual = some observed) : observed = expected := by
  cases hmatch <;> simp [resolve_branch] at hresolve hactual
  all_goals simp_all

private theorem aregsMatch {bc : block_classification} {regs : RTL.regset}
    {ae : aenv} (hmatch : ValueDomain.ematch bc regs ae) (args : List reg) :
    list_forall2 (vmatch bc) (RTL.regs regs args) (ValueAnalysis.aregs ae args) := by
  induction args with
  | nil => exact .list_forall2_nil
  | cons reg args ih => exact .list_forall2_cons _ _ _ _ (hmatch reg) ih

private theorem matchSuccessorRec
    (fn : RTL.function) (regs : RTL.regset) (mem : Mem.mem) (ae : aenv)
    {bc : block_classification} (hmatch : ValueDomain.ematch bc regs ae) :
    ∀ fuel pc, match_pc fn regs mem fuel pc (Constprop.successor_rec fuel fn ae pc) := by
  apply matchSuccessorRecOf
  intro condition args expected actual hresolve hactual
  exact resolveBranchSound
    (ValueAOp.eval_static_condition_sound condition _ mem _ (aregsMatch hmatch args))
    hresolve hactual

private theorem matchSuccessor (fn : RTL.function) (regs : RTL.regset) (mem : Mem.mem)
    (ae : aenv) {bc : block_classification}
    (hmatch : ValueDomain.ematch bc regs ae) (pc : RTL.node) :
    match_pc fn regs mem Constprop.num_iter pc (successor fn ae pc) := by
  exact matchSuccessorRec fn regs mem ae hmatch Constprop.num_iter pc


theorem match_successor_rec :
    ∀ f rs m bc ae,
    ValueDomain.ematch bc rs ae →
    ∀ n pc,
    match_pc f rs m n pc (successor_rec n f ae pc) :=
  fun f rs m _ ae h => matchSuccessorRec f rs m ae h

theorem match_successor :
    ∀ f rs m bc ae pc,
    ValueDomain.ematch bc rs ae → match_pc f rs m num_iter pc (successor f ae pc) :=
  fun f rs m _ ae pc h => matchSuccessorRec f rs m ae h num_iter pc

private theorem vmatchIeq {bc : block_classification} {value : val} {n : I32}
    (h : vmatch bc value (.I n)) : value = .Vint n := by cases h; rfl

private theorem vmatchLeq {bc : block_classification} {value : val} {n : I64}
    (h : vmatch bc value (.L n)) : value = .Vlong n := by cases h; rfl

private theorem vmatchFeq {bc : block_classification} {value : val} {n : CFloat}
    (h : vmatch bc value (.F n)) : value = .Vfloat n := by cases h; rfl

private theorem vmatchFSeq {bc : block_classification} {value : val} {n : CFloat32}
    (h : vmatch bc value (.FS n)) : value = .Vsingle n := by cases h; rfl

private theorem noVmatchBot {bc : block_classification} {value : val}
    (h : vmatch bc value .Vbot) : False := by cases h

private theorem builtinArgReductionCorrect {program : RTL.program}
    {bc : block_classification} {sp : val} {mem : Mem.mem} {regs : RTL.regset}
    {ae : aenv} (hematch : ValueDomain.ematch bc regs ae)
    {arg : AST.builtin_arg reg} {value : val}
    (heval : Events.eval_builtin_arg (Genv.globalenv program : Senv.t) regs.get sp mem arg value) :
    Events.eval_builtin_arg (Genv.globalenv program : Senv.t) regs.get sp mem
      (Constprop.builtin_arg_reduction ae arg) value := by
  induction heval with
  | eval_BA reg =>
      specialize hematch reg
      cases hav : AE.get reg ae <;> rw [hav] at hematch
      case Vbot => exact False.elim (noVmatchBot hematch)
      case I n =>
        rw [vmatchIeq hematch]
        simpa [Constprop.builtin_arg_reduction, ValueAnalysis.areg, hav] using
          (Events.eval_builtin_arg.eval_BA_int («ge» := Genv.globalenv program)
            (e := regs.get) (sp := sp) (m := mem) n)
      case L n =>
        rw [vmatchLeq hematch]
        simpa [Constprop.builtin_arg_reduction, ValueAnalysis.areg, hav] using
          (Events.eval_builtin_arg.eval_BA_long («ge» := Genv.globalenv program)
            (e := regs.get) (sp := sp) (m := mem) n)
      case F n =>
        rw [vmatchFeq hematch]
        simpa [Constprop.builtin_arg_reduction, ValueAnalysis.areg, hav, Compopts.generate_float_constants] using
          (Events.eval_builtin_arg.eval_BA_float («ge» := Genv.globalenv program)
            (e := regs.get) (sp := sp) (m := mem) n)
      case FS n =>
        rw [vmatchFSeq hematch]
        simpa [Constprop.builtin_arg_reduction, ValueAnalysis.areg, hav, Compopts.generate_float_constants] using
          (Events.eval_builtin_arg.eval_BA_single («ge» := Genv.globalenv program)
            (e := regs.get) (sp := sp) (m := mem) n)
      all_goals simpa [Constprop.builtin_arg_reduction, ValueAnalysis.areg, hav] using
        (Events.eval_builtin_arg.eval_BA («ge» := Genv.globalenv program) (e := regs.get)
          (sp := sp) (m := mem) reg)
  | eval_BA_int n => exact .eval_BA_int n
  | eval_BA_long n => exact .eval_BA_long n
  | eval_BA_float n => exact .eval_BA_float n
  | eval_BA_single n => exact .eval_BA_single n
  | eval_BA_loadstack chunk ofs value hload => exact .eval_BA_loadstack chunk ofs value hload
  | eval_BA_addrstack ofs => exact .eval_BA_addrstack ofs
  | eval_BA_loadglobal chunk id ofs value hload => exact .eval_BA_loadglobal chunk id ofs value hload
  | eval_BA_addrglobal id ofs => exact .eval_BA_addrglobal id ofs
  | eval_BA_splitlong hi lo vhi vlo _ _ ihHi ihLo =>
      generalize hhi : Constprop.builtin_arg_reduction ae hi = hi' at ihHi ⊢
      generalize hlo : Constprop.builtin_arg_reduction ae lo = lo' at ihLo ⊢
      cases hi' with
      | BA_int nhi =>
          cases lo' with
          | BA_int nlo =>
              have hvhi := Events.eval_builtin_arg_determ _ _ ihHi _
                (Events.eval_builtin_arg.eval_BA_int nhi)
              have hvlo := Events.eval_builtin_arg_determ _ _ ihLo _
                (Events.eval_builtin_arg.eval_BA_int nlo)
              subst vhi
              subst vlo
              simpa [Constprop.builtin_arg_reduction, ValueAnalysis.areg, hhi, hlo, Val.longofwords] using
                (Events.eval_builtin_arg.eval_BA_long («ge» := Genv.globalenv program)
                  (e := regs.get) (sp := sp) (m := mem) (Int64.ofwords nhi nlo))
          | _ =>
              simpa [Constprop.builtin_arg_reduction, ValueAnalysis.areg, hhi, hlo] using
                (Events.eval_builtin_arg.eval_BA_splitlong _ _ _ _ ihHi ihLo)
      | _ =>
          simpa [Constprop.builtin_arg_reduction, ValueAnalysis.areg, hhi, hlo] using
            (Events.eval_builtin_arg.eval_BA_splitlong _ _ _ _ ihHi ihLo)
  | eval_BA_addptr left right vleft vright _ _ ihLeft ihRight =>
      exact .eval_BA_addptr _ _ _ _ ihLeft ihRight


theorem builtin_arg_reduction_correct :
    ∀ bc sp m rs ae, ValueDomain.ematch bc rs ae →
    ∀ a v,
    Events.eval_builtin_arg (ge : Senv.t) (fun r => rs#r) sp m a v →
    Events.eval_builtin_arg (ge : Senv.t) (fun r => rs#r) sp m (builtin_arg_reduction ae a) v :=
  fun _ _ _ _ _ h _ _ h' => builtinArgReductionCorrect h h'

private theorem builtinArgStrengthReductionCorrect {program : RTL.program}
    {bc : block_classification} {sp : val} {mem : Mem.mem} {regs : RTL.regset}
    {ae : aenv} (hematch : ValueDomain.ematch bc regs ae)
    {arg : AST.builtin_arg reg} {value : val} (constraint : AST.builtin_arg_constraint)
    (heval : Events.eval_builtin_arg (Genv.globalenv program : Senv.t) regs.get sp mem arg value) :
    Events.eval_builtin_arg (Genv.globalenv program : Senv.t) regs.get sp mem
      (Constprop.builtin_arg_strength_reduction ae arg constraint) value := by
  simp only [Constprop.builtin_arg_strength_reduction]
  split
  · exact builtinArgReductionCorrect hematch heval
  · exact heval


theorem builtin_arg_strength_reduction_correct :
    ∀ bc sp m rs ae a v c,
    ValueDomain.ematch bc rs ae →
    Events.eval_builtin_arg (ge : Senv.t) (fun r => rs#r) sp m a v →
    Events.eval_builtin_arg (ge : Senv.t) (fun r => rs#r) sp m (builtin_arg_strength_reduction ae a c) v :=
  fun _ _ _ _ _ _ _ c h h' => builtinArgStrengthReductionCorrect h c h'

private theorem builtinArgsStrengthReductionCorrect {program : RTL.program}
    {bc : block_classification} {sp : val} {mem : Mem.mem} {regs : RTL.regset}
    {ae : aenv} (hematch : ValueDomain.ematch bc regs ae)
    {args : List (AST.builtin_arg reg)} {values : List val}
    (heval : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get sp mem args values)
    (constraints : List AST.builtin_arg_constraint) :
    Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get sp mem
      (Constprop.builtin_args_strength_reduction ae args constraints) values := by
  induction heval generalizing constraints with
  | list_forall2_nil => exact .list_forall2_nil
  | list_forall2_cons arg args value values harg hargs ih =>
      exact .list_forall2_cons _ _ _ _
        (builtinArgStrengthReductionCorrect hematch _ harg) (ih constraints.tail)


theorem builtin_args_strength_reduction_correct :
    ∀ bc sp m rs ae, ValueDomain.ematch bc rs ae →
    ∀ al vl,
    Events.eval_builtin_args (ge : Senv.t) (fun r => rs#r) sp m al vl →
    ∀ cl,
    Events.eval_builtin_args (ge : Senv.t) (fun r => rs#r) sp m
      (builtin_args_strength_reduction ae al cl) vl :=
  fun _ _ _ _ _ h _ _ h' cl =>
    builtinArgsStrengthReductionCorrect h h' cl

private theorem debugStrengthReductionCorrect {program : RTL.program}
    {bc : block_classification} {sp : val} {mem : Mem.mem} {regs : RTL.regset}
    {ae : aenv} (hematch : ValueDomain.ematch bc regs ae)
    {args : List (AST.builtin_arg reg)} {values : List val}
    (heval : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get sp mem args values) :
    ∃ values', Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get sp mem
      (Constprop.debug_strength_reduction ae args) values' := by
  induction heval with
  | list_forall2_nil => exact ⟨[], .list_forall2_nil⟩
  | list_forall2_cons arg args value values harg hargs ih =>
      obtain ⟨values', hrest⟩ := ih
      have horiginal : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get sp mem
          (arg :: Constprop.debug_strength_reduction ae args) (value :: values') :=
        .list_forall2_cons _ _ _ _ harg hrest
      cases arg <;> try exact ⟨_, horiginal⟩
      case BA reg =>
        cases hred : Constprop.builtin_arg_reduction ae (.BA reg) <;>
          simp [Constprop.debug_strength_reduction, hred]
        case BA_int n =>
          have h := builtinArgReductionCorrect hematch harg
          rw [hred] at h
          exact ⟨value :: value :: values', .list_forall2_cons _ _ _ _ h horiginal⟩
        case BA_long n =>
          have h := builtinArgReductionCorrect hematch harg
          rw [hred] at h
          exact ⟨value :: value :: values', .list_forall2_cons _ _ _ _ h horiginal⟩
        case BA_float n =>
          have h := builtinArgReductionCorrect hematch harg
          rw [hred] at h
          exact ⟨value :: value :: values', .list_forall2_cons _ _ _ _ h horiginal⟩
        case BA_single n =>
          have h := builtinArgReductionCorrect hematch harg
          rw [hred] at h
          exact ⟨value :: value :: values', .list_forall2_cons _ _ _ _ h horiginal⟩
        all_goals exact ⟨_, horiginal⟩


theorem debug_strength_reduction_correct :
    ∀ bc sp m rs ae, ValueDomain.ematch bc rs ae →
    ∀ al vl,
    Events.eval_builtin_args (ge : Senv.t) (fun r => rs#r) sp m al vl →
    ∃ vl', Events.eval_builtin_args (ge : Senv.t) (fun r => rs#r) sp m
      (debug_strength_reduction ae al) vl' :=
  fun _ _ _ _ _ h _ _ h' =>
    debugStrengthReductionCorrect h h'

private theorem builtinStrengthReductionCorrect {S : ExtSpec} {program : RTL.program}
    {sp : val} {bc : block_classification} {ae : aenv} {regs : RTL.regset}
    {ef : AST.external_function} {args : List (AST.builtin_arg reg)} {values : List val}
    {mem : Mem.mem} {trace : Events.trace} {result : val} {mem' : Mem.mem}
    (hematch : ValueDomain.ematch bc regs ae)
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get sp mem args values)
    (hcall : Events.external_call S ef (Genv.globalenv program) values mem trace result mem') :
    ∃ values',
      Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get sp mem
        (Constprop.builtin_strength_reduction ae ef args) values' ∧
      Events.external_call S ef (Genv.globalenv program) values' mem trace result mem' := by
  cases ef <;> try exact ⟨values,
    builtinArgsStrengthReductionCorrect hematch hargs _, hcall⟩
  case EF_debug kind text types =>
    obtain ⟨values', hvalues'⟩ := debugStrengthReductionCorrect hematch hargs
    simp only [Events.external_call] at hcall ⊢
    cases hcall
    exact ⟨values', hvalues', .extcall_debug_sem_intro values' mem⟩


theorem builtin_strength_reduction_correct :
    ∀ sp bc ae rs ef args vargs m t vres m',
    ValueDomain.ematch bc rs ae →
    Events.eval_builtin_args (ge : Senv.t) (fun r => rs#r) sp m args vargs →
    Events.external_call S ef ge vargs m t vres m' →
    ∃ vargs',
       Events.eval_builtin_args (ge : Senv.t) (fun r => rs#r) sp m
         (builtin_strength_reduction ae ef args) vargs'
    ∧ Events.external_call S ef ge vargs' m t vres m' :=
  fun _ _ _ _ _ _ _ _ _ _ _ h h1 h2 =>
    let ⟨vargs', h1', h2'⟩ := builtinStrengthReductionCorrect h (h1) h2
    ⟨vargs', h1', h2'⟩

/-- The proof of semantic preservation is a simulation argument
  based on "option" diagrams of the following form:
<<
                 n
       st1 --------------- st2
        |                   |
       t|                   |t or (? and n' < n)
        |                   |
        v                   v
       st1'--------------- st2'
                 n'
>>
  The left vertical arrow represents a transition in the
  original RTL code.  The top horizontal bar is the `match_states`
  invariant between the initial state `st1` in the original RTL code
  and an initial state `st2` in the transformed code.
  This invariant expresses that all code fragments appearing in `st2`
  are obtained by `transf_code` transformation of the corresponding
  fragments in `st1`.  Moreover, the state `st1` must match its compile-time
  approximations at the current program point.
  These two parts of the diagram are the hypotheses.  In conclusions,
  we want to prove the other two parts: the right vertical arrow,
  which is a transition in the transformed RTL code, and the bottom
  horizontal bar, which means that the `match_state` predicate holds
  between the final states `st1'` and `st2'`. -/
-- Lean: the source program is an explicit parameter (a local notation cannot appear in an
-- inductive's parameters).
inductive match_stackframes (p : RTL.program) : stackframe → stackframe → Prop where
  | match_stackframe_intro :
      ∀ {res sp pc rs f rs' cu},
      Linking.linkorder cu p →
      regs_lessdef rs rs' →
    match_stackframes p
        (.Stackframe res f sp pc rs)
        (.Stackframe res (Constprop.transf_function (ValueAnalysis.romem_for cu) f) sp pc rs')
export match_stackframes (match_stackframe_intro)

-- Lean: the binder names are Rocq's hypothesis names (unused by the Lean proofs).
set_option linter.unusedVariables false in
inductive match_states (p : RTL.program) : Nat → state → state → Prop where
  | match_states_intro :
      ∀ {s sp pc rs m f s' pc' rs' m' cu n}
           (LINK : Linking.linkorder cu p)
           (STACKS : list_forall2 (match_stackframes p) s s')
           (PC : match_pc f rs m n pc pc')
           (REGS : regs_lessdef rs rs')
           (MEM : Mem.extends m m'),
      match_states p n (.State s f sp pc rs m)
                    (.State s' (Constprop.transf_function (ValueAnalysis.romem_for cu) f) sp pc' rs' m')
  | match_states_call :
      ∀ {s f args m s' args' m' cu}
           (LINK : Linking.linkorder cu p)
           (STACKS : list_forall2 (match_stackframes p) s s')
           (ARGS : Val.lessdef_list args args')
           (MEM : Mem.extends m m'),
      match_states p 0 (.Callstate s f args m)
                     (.Callstate s' (Constprop.transf_fundef (ValueAnalysis.romem_for cu) f) args' m')
  | match_states_return :
      ∀ {s v m s' v' m'}
           (STACKS : list_forall2 (match_stackframes p) s s')
           (RES : Val.lessdef v v')
           (MEM : Mem.extends m m'),
      list_forall2 (match_stackframes p) s s' →
      match_states p 0 (.Returnstate s v m)
                     (.Returnstate s' v' m')
export match_states (match_states_intro match_states_call match_states_return)

theorem match_states_succ :
    ∀ s f sp pc rs m s' rs' m' cu,
    Linking.linkorder cu prog →
    list_forall2 (match_stackframes prog) s s' →
    regs_lessdef rs rs' →
    Mem.extends m m' →
    match_states prog 0 (.State s f sp pc rs m)
                   (.State s' (Constprop.transf_function (ValueAnalysis.romem_for cu) f) sp pc rs' m') := by
  intro s f sp pc rs m s' rs' m' cu hl h1 h2 h3
  exact match_states_intro hl h1 match_pc_base h2 h3

theorem transf_instr_at :
    ∀ rm f pc i,
    (f.fn_code ! pc) = some i →
    ((Constprop.transf_function rm f).fn_code ! pc) =
      some (Constprop.transf_instr f (ValueAnalysis.analyze rm f) rm pc i) := by
  intro rm f pc i h
  simp only [Constprop.transf_function]
  rw [Maps.PTree.gmap, h]
  rfl

-- Rocq: Ltac TransfInstr := (proof automation; the Lean proofs use `transf_instr_at`)

-- Lean: the cases of Rocq's proof of `transf_step_correct`, one lemma per instruction (the
-- source and target programs are explicit parameters).
private theorem simulateCall {S : ExtSpec} {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset} {mem targetMem : Mem.mem}
    {sig : AST.signature} {callee : Sum reg AST.ident} {args : List reg} {dst : reg}
    {fd : RTL.fundef} {ae : aenv} {am : amem}
    {cu : RTL.program} (hlink : Linking.linkorder cu program)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hregs : regs_lessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hcode : fn.fn_code.get pc = some (.Icall sig callee args dst succ))
    (hanalysis : (ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn).get pc =
      .State ae am)
    (hematch : ValueDomain.ematch bc regs ae)
    (hgenv : genv_match bc (Genv.globalenv program))
    (hfind : RTL.find_function (Genv.globalenv program) callee regs = some fd)
    (hsig : RTL.funsig fd = sig) :
    ∃ targetFd,
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
          sp pc targetRegs targetMem) Events.E0
        (.Callstate (⟨dst, Constprop.transf_function (ValueAnalysis.romem_for cu) fn,
          sp, succ, targetRegs⟩ :: targetStack)
          targetFd (RTL.regs targetRegs args) targetMem) ∧
      match_states program 0
        (.Callstate (⟨dst, fn, sp, succ, regs⟩ :: stack)
          fd (RTL.regs regs args) mem)
        (.Callstate (⟨dst, Constprop.transf_function (ValueAnalysis.romem_for cu) fn,
          sp, succ, targetRegs⟩ :: targetStack)
          targetFd (RTL.regs targetRegs args) targetMem) := by
  have htcode := transf_instr_at (ValueAnalysis.romem_for cu) fn pc _ hcode
  obtain ⟨cu', htfind, hlink'⟩ := transf_ros_correct hprog _ _ _ _ _ _ hgenv hematch hfind hregs
  refine ⟨Constprop.transf_fundef (ValueAnalysis.romem_for cu') fd, ?_, ?_⟩
  · apply step.exec_Icall
    · simpa [Constprop.transf_instr, hanalysis] using htcode
    · exact htfind
    · simpa using hsig
  · exact match_states_call hlink'
      (list_forall2_cons _ _ _ _ (match_stackframe_intro hlink hregs) hstacks)
      (regs_lessdef_regs _ _ hregs args) hmem

private theorem simulateTailcall {S : ExtSpec} {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function}
    {block : block} {pc : RTL.node} {regs targetRegs : RTL.regset}
    {mem sourceMem targetMem : Mem.mem} {sig : AST.signature} {callee : Sum reg AST.ident}
    {args : List reg} {fd : RTL.fundef} {ae : aenv} {am : amem}
    {cu : RTL.program}
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hregs : regs_lessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hcode : fn.fn_code.get pc = some (.Itailcall sig callee args))
    (hanalysis : (ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn).get pc =
      .State ae am)
    (hematch : ValueDomain.ematch bc regs ae)
    (hgenv : genv_match bc (Genv.globalenv program))
    (hfind : RTL.find_function (Genv.globalenv program) callee regs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hfree : Mem.free mem block 0 fn.fn_stacksize = some sourceMem) :
    ∃ targetFd targetMem',
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
          (.Vptr block Ptrofs.zero) pc targetRegs targetMem) Events.E0
        (.Callstate targetStack targetFd (RTL.regs targetRegs args) targetMem') ∧
      match_states program 0 (.Callstate stack fd (RTL.regs regs args) sourceMem)
        (.Callstate targetStack targetFd (RTL.regs targetRegs args) targetMem') := by
  obtain ⟨targetMem', htfree, hm'⟩ := Mem.free_parallel_extends _ _ _ _ _ _ hmem hfree
  have htcode := transf_instr_at (ValueAnalysis.romem_for cu) fn pc _ hcode
  obtain ⟨cu', htfind, hlink'⟩ := transf_ros_correct hprog _ _ _ _ _ _ hgenv hematch hfind hregs
  refine ⟨Constprop.transf_fundef (ValueAnalysis.romem_for cu') fd, targetMem', ?_, ?_⟩
  · apply step.exec_Itailcall
    · simpa [Constprop.transf_instr, hanalysis] using htcode
    · exact htfind
    · simpa using hsig
    · exact htfree
  · exact match_states_call hlink' hstacks
      (regs_lessdef_regs _ _ hregs args) hm'

private theorem simulateIreturn {S : ExtSpec} {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn : RTL.function}
    {block : block} {pc : RTL.node} {regs targetRegs : RTL.regset}
    {mem sourceMem targetMem : Mem.mem} {arg : Option reg}
    {ae : aenv} {am : amem}
    {cu : RTL.program}
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hregs : regs_lessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hcode : fn.fn_code.get pc = some (.Ireturn arg))
    (hanalysis : (ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn).get pc =
      .State ae am)
    (hfree : Mem.free mem block 0 fn.fn_stacksize = some sourceMem) :
    ∃ targetMem',
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
          (.Vptr block Ptrofs.zero) pc targetRegs targetMem) Events.E0
        (.Returnstate targetStack (regmap_optget arg .Vundef targetRegs) targetMem') ∧
      match_states program 0
        (.Returnstate stack (regmap_optget arg .Vundef regs) sourceMem)
        (.Returnstate targetStack (regmap_optget arg .Vundef targetRegs) targetMem') := by
  obtain ⟨targetMem', htfree, hm'⟩ := Mem.free_parallel_extends _ _ _ _ _ _ hmem hfree
  have htcode := transf_instr_at (ValueAnalysis.romem_for cu) fn pc _ hcode
  refine ⟨targetMem', ?_, ?_⟩
  · exact .exec_Ireturn _ _ _ _ _ _ _ _
      (by simpa [Constprop.transf_instr, hanalysis] using htcode) htfree
  · exact match_states_return hstacks (by cases arg <;> simp only [regmap_optget] <;>
          first | exact Val.lessdef_refl _ | exact hregs _) hm' hstacks

private theorem simulateInternal {S : ExtSpec} {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn : RTL.function}
    {args targetArgs : List val} {mem sourceMem targetMem : Mem.mem} {block : block}
    {cu : RTL.program} (hlink : Linking.linkorder cu program)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hvalues : Val.lessdef_list args targetArgs) (hmem : Mem.«extends» mem targetMem)
    (htypes : Val.has_argtype_list args fn.fn_sig.sig_args)
    (halloc : Mem.alloc mem 0 fn.fn_stacksize = (sourceMem, block)) :
    ∃ targetMem',
      RTL.step S (Genv.globalenv targetProgram)
        (.Callstate targetStack
          (.Internal (Constprop.transf_function (ValueAnalysis.romem_for cu) fn))
          targetArgs targetMem) Events.E0
        (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
          (.Vptr block Ptrofs.zero) fn.fn_entrypoint
          (RTL.init_regs targetArgs fn.fn_params) targetMem') ∧
      match_states program 0
        (.State stack fn (.Vptr block Ptrofs.zero) fn.fn_entrypoint
          (RTL.init_regs args fn.fn_params) sourceMem)
        (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
          (.Vptr block Ptrofs.zero) fn.fn_entrypoint
          (RTL.init_regs targetArgs fn.fn_params) targetMem') := by
  obtain ⟨targetMem', htalloc, hm'⟩ :=
    Mem.alloc_extends _ _ _ _ _ _ _ _ hmem halloc (Int.le_refl _) (Int.le_refl _)
  refine ⟨targetMem', ?_, ?_⟩
  · exact .exec_function_internal _ _ _ _ _ _
      (Val.has_argtype_list_lessdef _ _ _ htypes hvalues)
      (by simpa using htalloc)
  · exact match_states_intro hlink hstacks match_pc_base
      (init_regs_lessdef fn.fn_params _ _ hvalues) hm'

private theorem simulateExternal {S : ExtSpec} (hS : S.Properties)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {ef : AST.external_function}
    {args targetArgs : List val} {mem sourceMem targetMem : Mem.mem}
    {trace : Events.trace} {result : val}
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hvalues : Val.lessdef_list args targetArgs) (hmem : Mem.«extends» mem targetMem)
    (hcall : Events.external_call S ef (Genv.globalenv program)
      args mem trace result sourceMem) :
    ∃ targetResult targetMem',
      RTL.step S (Genv.globalenv targetProgram)
        (.Callstate targetStack (.External ef) targetArgs targetMem) trace
        (.Returnstate targetStack targetResult targetMem') ∧
      match_states program 0 (.Returnstate stack result sourceMem)
        (.Returnstate targetStack targetResult targetMem') := by
  obtain ⟨targetResult, targetMem', htcall, hresult, hm'⟩ :=
    Events.external_call_mem_extends_props S hS ef _ _ _ _ _ _ _ _ hcall hmem hvalues
  have htcall' : Events.external_call S ef (Genv.globalenv targetProgram)
      targetArgs targetMem trace targetResult targetMem' := by
    rw [senv_preserved_eq hprog]
    exact htcall
  exact ⟨targetResult, targetMem', .exec_function_external _ _ _ _ _ _ _ htcall',
    match_states_return hstacks hresult hm' hstacks⟩

private theorem simulateReturn {S : ExtSpec} {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc : RTL.node} {regs targetRegs : RTL.regset} {dst : reg}
    {value targetValue : val} {mem targetMem : Mem.mem}
    {cu : RTL.program} (hlink : Linking.linkorder cu program)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hregs : regs_lessdef regs targetRegs) (hvalue : Val.lessdef value targetValue)
    (hmem : Mem.«extends» mem targetMem) :
    RTL.step S (Genv.globalenv targetProgram)
      (.Returnstate (⟨dst, Constprop.transf_function (ValueAnalysis.romem_for cu) fn,
        sp, pc, targetRegs⟩ :: targetStack) targetValue targetMem) Events.E0
      (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
        sp pc (targetRegs.set dst targetValue) targetMem) ∧
    match_states program 0 (.State stack fn sp pc (regs.set dst value) mem)
      (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
        sp pc (targetRegs.set dst targetValue) targetMem) := by
  exact ⟨.exec_return _ _ _ _ _ _ _ _,
    match_states_succ _ _ _ _ _ _ _ _ _ _ hlink hstacks (set_reg_lessdef _ _ _ _ _ hvalue hregs) hmem⟩

private def StepSimulationResult (S : ExtSpec) (program targetProgram : RTL.program)
    (fuel : Nat) (source' target : RTL.state) (trace : Events.trace) : Prop :=
  (∃ fuel' target', RTL.step S (Genv.globalenv targetProgram) target trace target' ∧
    match_states program fuel' source' target') ∨
  (∃ fuel', fuel' < fuel ∧ trace = Events.E0 ∧ match_states program fuel' source' target)

private theorem resolveBranchEq {actual : Option Bool} {abstract : abool}
    {expected observed : Bool} (hmatch : cmatch actual abstract)
    (hresolve : resolve_branch abstract = some expected)
    (hactual : actual = some observed) : observed = expected := by
  cases hmatch <;> simp [resolve_branch] at hresolve hactual
  all_goals simp_all

-- Lean: the lemmas of ConstpropOpproof in the shape used by the per-instruction lemmas
-- (projections instead of Rocq's `let (op, args) := ...`).
private theorem constForResultCorrect' {program : RTL.program} {a : aval} {op : operation}
    {bc : block_classification} {value : val} {sp : block} {mem : Mem.mem}
    (hconst : const_for_result SelectOp.symbol_is_relocatable a = some op) (hmatch : vmatch bc value a)
    (hstack : bc sp = .BCstack) (hgenv : genv_match bc (Genv.globalenv program)) :
    ∃ value', eval_operation (Genv.globalenv program) (Vptr sp Ptrofs.zero) op [] mem = some value' ∧
      Val.lessdef value value' := by
  obtain ⟨v, h1, h2⟩ :=
    ConstpropOpproof.const_for_result_correct hgenv hstack mem SelectOp.symbol_is_relocatable a op value hconst hmatch
  exact ⟨v, h1, h2⟩

private theorem condStrengthReductionCorrect' {bc : block_classification} {regs : regset}
    {ae : aenv} (hmatch : ValueDomain.ematch bc regs ae) (cond : condition) (args : List reg)
    (m : Mem.mem) :
    let answer := cond_strength_reduction cond args (ValueAnalysis.aregs ae args)
    eval_condition answer.1 (RTL.regs regs answer.2) m =
      eval_condition cond (RTL.regs regs args) m := by
  have h := ConstpropOpproof.cond_strength_reduction_correct m hmatch cond args _ rfl
  rw [← Prod.eta (cond_strength_reduction cond args (List.map (fun r => AE.get r ae) args))] at h
  dsimp only at h
  exact h

private theorem addrStrengthReductionCorrect' {program : RTL.program} {bc : block_classification}
    {regs : regset} {ae : aenv} {sp : block}
    (hmatch : ValueDomain.ematch bc regs ae)
    (hgenv : genv_match bc (Genv.globalenv program)) (hstack : bc sp = .BCstack)
    (addr : addressing) (args : List reg) {value : val}
    (heval : eval_addressing (Genv.globalenv program) (Vptr sp Ptrofs.zero) addr
      (RTL.regs regs args) = some value) :
    let answer := addr_strength_reduction addr args (ValueAnalysis.aregs ae args)
    ∃ targetValue,
      eval_addressing (Genv.globalenv program) (Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) = some targetValue ∧
      Val.lessdef value targetValue := by
  have h := ConstpropOpproof.addr_strength_reduction_correct hgenv hstack hmatch addr args _
    value rfl heval
  rw [← Prod.eta (addr_strength_reduction addr args (List.map (fun r => AE.get r ae) args))] at h
  dsimp only at h
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨v, h1, h2⟩

private theorem opStrengthReductionCorrect' {program : RTL.program} {bc : block_classification}
    {regs : regset} {ae : aenv} {sp : block}
    (hmatch : ValueDomain.ematch bc regs ae)
    (hgenv : genv_match bc (Genv.globalenv program)) (hstack : bc sp = .BCstack)
    (mem : Mem.mem) (op : operation) (args : List reg) {value : val}
    (heval : eval_operation (Genv.globalenv program) (Vptr sp Ptrofs.zero) op
      (RTL.regs regs args) mem = some value) :
    let answer := op_strength_reduction op args (ValueAnalysis.aregs ae args)
    ∃ target,
      eval_operation (Genv.globalenv program) (Vptr sp Ptrofs.zero) answer.1
        (RTL.regs regs answer.2) mem = some target ∧
      Val.lessdef value target := by
  have h := ConstpropOpproof.op_strength_reduction_correct hgenv hstack mem hmatch op args _
    value rfl heval
  rw [← Prod.eta (op_strength_reduction op args (List.map (fun r => AE.get r ae) args))] at h
  dsimp only at h
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨v, h1, h2⟩
private theorem simulateInop (S : ExtSpec) {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ targetPc : RTL.node} {regs targetRegs : RTL.regset}
    {mem targetMem : Mem.mem} {fuel : Nat}
    (hcode : fn.fn_code.get pc = some (.Inop succ))
    {cu : RTL.program} (hlink : Linking.linkorder cu program)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hpc : match_pc fn regs mem fuel pc targetPc)
    (hregs : regs_lessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hsound : ValueAnalysis.sound_state_base cu (Genv.globalenv program) (.State stack fn sp pc regs mem)) :
    StepSimulationResult S program targetProgram fuel
      (.State stack fn sp succ regs mem)
      (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
        sp targetPc targetRegs targetMem) Events.E0 := by
  cases hpc with
  | match_pc_base =>
      cases hsound with
      | @sound_regular_state _ _ _ stackBlock _ _ ae am bc _ hanalysis _ _ _ _ _ =>
          left
          refine ⟨0, _, ?_, match_states_succ _ _ _ _ _ _ _ _ _ _ hlink hstacks hregs hmem⟩
          exact .exec_Inop _ _ _ _ _ _ _
            (by simpa [Constprop.transf_instr, hanalysis] using
              (transf_instr_at (ValueAnalysis.romem_for cu) fn pc _ hcode))
  | @match_pc_nop fuel0 pc0 succ0 target0 hpcCode hnext =>
      have hs : succ = succ0 := by simpa using hcode.symm.trans hpcCode
      subst succ
      right
      exact ⟨fuel0, Nat.lt_succ_self fuel0, rfl,
        match_states_intro hlink hstacks hnext hregs hmem⟩
  | match_pc_cond hpcCode _ => simp_all

private theorem simulateCond (S : ExtSpec) {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc yes no succ targetPc : RTL.node} {regs targetRegs : RTL.regset}
    {mem targetMem : Mem.mem} {fuel : Nat} {condition : condition}
    {args : List reg} {branch : Bool}
    (hcode : fn.fn_code.get pc = some (.Icond condition args yes no))
    (heval : eval_condition condition (RTL.regs regs args) mem = some branch)
    (hsucc : succ = if branch then yes else no)
    {cu : RTL.program} (hlink : Linking.linkorder cu program)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hpc : match_pc fn regs mem fuel pc targetPc)
    (hregs : regs_lessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hsound : ValueAnalysis.sound_state_base cu (Genv.globalenv program) (.State stack fn sp pc regs mem)) :
    StepSimulationResult S program targetProgram fuel
      (.State stack fn sp succ regs mem)
      (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
        sp targetPc targetRegs targetMem) Events.E0 := by
  cases hpc with
  | match_pc_base =>
      cases hsound with
      | @sound_regular_state _ _ _ stackBlock _ _ ae am bc _ hanalysis hematch _ _ _ _ =>
          have htcode := transf_instr_at (ValueAnalysis.romem_for cu) fn pc _ hcode
          have hcmatch := ValueAOp.eval_static_condition_sound condition _ mem _
            (aregsMatch hematch args)
          rw [heval] at hcmatch
          cases hstatic : resolve_branch
              (ValueAOp.eval_static_condition condition (ValueAnalysis.aregs ae args)) with
          | some expected =>
              have heq : branch = expected :=
                resolveBranchEq hcmatch hstatic rfl
              subst expected
              subst succ
              left
              refine ⟨0, _, ?_, match_states_succ _ _ _ _ _ _ _ _ _ _ hlink hstacks hregs hmem⟩
              cases branch <;> exact .exec_Inop _ _ _ _ _ _ _
                (by simpa [Constprop.transf_instr, hanalysis, hstatic] using htcode)
          | none =>
              cases hreduce : ConstpropOp.cond_strength_reduction condition args
                  (ValueAnalysis.aregs ae args) with
              | mk targetCondition targetArgs =>
                  have hreduced := condStrengthReductionCorrect'
                    hematch condition args mem
                  rw [hreduce] at hreduced
                  rw [heval] at hreduced
                  have htargetEval := eval_condition_lessdef _ _ _ _ _ _ (regs_lessdef_regs _ _ hregs targetArgs) hmem hreduced
                  left
                  refine ⟨0, _, ?_, match_states_succ _ _ _ _ _ _ _ _ _ _ hlink hstacks hregs hmem⟩
                  exact .exec_Icond _ _ _ _ _ _ _ _ _ _ _ _
                    (by simpa [Constprop.transf_instr, hanalysis, hstatic, hreduce] using htcode)
                    htargetEval hsucc
  | match_pc_nop hpcCode _ => simp_all
  | @match_pc_cond fuel0 pc0 condition0 args0 yes0 no0 target0 hpcCode hnext =>
      have hi := hcode.symm.trans hpcCode
      simp only [Option.some.injEq, instruction.Icond.injEq] at hi
      rcases hi with ⟨rfl, rfl, rfl, rfl⟩
      right
      refine ⟨fuel0, Nat.lt_succ_self fuel0, rfl, ?_⟩
      simpa [hsucc] using
        (match_states_intro hlink hstacks
          (hnext branch heval) hregs hmem)

private theorem simulateJumptable (S : ExtSpec) {program targetProgram : RTL.program}
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ targetPc : RTL.node} {regs targetRegs : RTL.regset}
    {mem targetMem : Mem.mem} {fuel : Nat} {arg : reg} {table : List RTL.node}
    {index : I32}
    (hcode : fn.fn_code.get pc = some (.Ijumptable arg table))
    (harg : regs.get arg = .Vint index)
    (hnth : list_nth_z table (Wrd.unsigned index) = some succ)
    {cu : RTL.program} (hlink : Linking.linkorder cu program)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hpc : match_pc fn regs mem fuel pc targetPc)
    (hregs : regs_lessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hsound : ValueAnalysis.sound_state_base cu (Genv.globalenv program) (.State stack fn sp pc regs mem)) :
    StepSimulationResult S program targetProgram fuel
      (.State stack fn sp succ regs mem)
      (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
        sp targetPc targetRegs targetMem) Events.E0 := by
  cases hpc with
  | match_pc_base =>
      cases hsound with
      | @sound_regular_state _ _ _ stackBlock _ _ ae am bc _ hanalysis hematch _ _ _ _ =>
          have htcode := transf_instr_at (ValueAnalysis.romem_for cu) fn pc _ hcode
          have htargetArg : targetRegs.get arg = .Vint index := by
            exact (lessdefEqOfNeUndef ((hregs arg)) (by simp [harg])).symm.trans harg
          cases hav : AE.get arg ae with
          | I abstractIndex =>
              have hsourceArg : regs.get arg = .Vint abstractIndex := by
                have hm := hematch arg
                rw [hav] at hm
                exact vmatchIeq hm
              have hindex : index = abstractIndex := by
                simpa using harg.symm.trans hsourceArg
              subst abstractIndex
              left
              refine ⟨0, _, ?_, match_states_succ _ _ _ _ _ _ _ _ _ _ hlink hstacks hregs hmem⟩
              exact .exec_Inop _ _ _ _ _ _ _
                (by simpa [Constprop.transf_instr, hanalysis, ValueAnalysis.areg, hav, hnth]
                  using htcode)
          | _ =>
              left
              refine ⟨0, _, ?_, match_states_succ _ _ _ _ _ _ _ _ _ _ hlink hstacks hregs hmem⟩
              exact .exec_Ijumptable _ _ _ _ _ _ _ _ _ _
                (by simpa [Constprop.transf_instr, hanalysis, ValueAnalysis.areg, hav] using htcode)
                htargetArg hnth
  | match_pc_nop hpcCode _ => simp_all
  | match_pc_cond hpcCode _ => simp_all

private theorem simulateIop (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function}
    {stackBlock : block} {pc succ targetPc : RTL.node}
    {regs targetRegs : RTL.regset} {mem targetMem : Mem.mem} {fuel : Nat}
    {op : operation} {args : List reg} {dst : reg} {value : val}
    (hcode : fn.fn_code.get pc = some (.Iop op args dst succ))
    (heval : eval_operation (Genv.globalenv program) (.Vptr stackBlock 0)
      op (RTL.regs regs args) mem = some value)
    {cu : RTL.program} (hlink : Linking.linkorder cu program)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hpc : match_pc fn regs mem fuel pc targetPc)
    (hregs : regs_lessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hsound : ValueAnalysis.sound_state_base cu (Genv.globalenv program)
      (.State stack fn (.Vptr stackBlock 0) pc regs mem)) :
    StepSimulationResult S program targetProgram fuel
      (.State stack fn (.Vptr stackBlock 0) succ (regs.set dst value) mem)
      (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
        (.Vptr stackBlock 0) targetPc targetRegs targetMem) Events.E0 := by
  cases hpc with
  | match_pc_base =>
      cases hsound with
      | sound_regular_state stackSound hanalysis hematch hromem hmemory hgenv hstack =>
          rename_i ae am bc
          have htcode := transf_instr_at (ValueAnalysis.romem_for cu) fn pc _ hcode
          let abstractValue :=
            ValueAOp.eval_static_operation op (ValueAnalysis.aregs ae args)
          have hvalueMatch : vmatch bc value abstractValue := by
            exact ValueAOp.eval_static_operation_sound hgenv hstack op
              (RTL.regs regs args) mem value (ValueAnalysis.aregs ae args)
              heval (ValueAnalysis.aregs_sound _ _ _ args hematch)
          have henv' := ValueDomain.ematch_update _ _ _ _ _ dst hematch hvalueMatch
          have hsuccMatch := matchSuccessor fn (regs.set dst value) mem
            (AE.set dst abstractValue ae) henv' succ
          cases hconst : ConstpropOp.const_for_result SelectOp.symbol_is_relocatable abstractValue with
          | some constantOp =>
              obtain ⟨sourceValue, hsourceEval, hsourceLess⟩ :=
                constForResultCorrect' hconst hvalueMatch hstack hgenv
              obtain ⟨targetValue, htargetEval, htargetLess⟩ :=
                eval_operation_lessdef _ _ _ _ _ _ _ _ (Val.lessdef_list_nil) hmem hsourceEval
              have htargetEval' : eval_operation (Genv.globalenv targetProgram)
                  (.Vptr stackBlock 0) constantOp [] targetMem = some targetValue := by
                rw [eval_operation_preserved (symbols_preserved hprog)]
                exact htargetEval
              left
              refine ⟨Constprop.num_iter, _, ?_, match_states_intro hlink hstacks hsuccMatch
                (set_reg_lessdef _ _ _ _ _ (Val.lessdef_trans _ _ _ hsourceLess htargetLess) hregs) hmem⟩
              exact .exec_Iop _ _ _ _ _ _ _ _ _ _ _
                (by simpa [Constprop.transf_instr, hanalysis, abstractValue, hconst] using htcode)
                htargetEval'
          | none =>
              cases hreduce : ConstpropOp.op_strength_reduction op args
                  (ValueAnalysis.aregs ae args) with
              | mk targetOp targetArgs =>
                  obtain ⟨sourceValue, hsourceEval, hsourceLess⟩ :=
                    opStrengthReductionCorrect' hematch hgenv hstack
                      mem op args heval
                  rw [hreduce] at hsourceEval
                  obtain ⟨targetValue, htargetEval, htargetLess⟩ :=
                    eval_operation_lessdef _ _ _ _ _ _ _ _ (regs_lessdef_regs _ _ hregs targetArgs) hmem
                      hsourceEval
                  have htargetEval' : eval_operation (Genv.globalenv targetProgram)
                      (.Vptr stackBlock 0) targetOp (RTL.regs targetRegs targetArgs)
                      targetMem = some targetValue := by
                    rw [eval_operation_preserved (symbols_preserved hprog)]
                    exact htargetEval
                  left
                  refine ⟨Constprop.num_iter, _, ?_, match_states_intro hlink hstacks
                    hsuccMatch
                    (set_reg_lessdef _ _ _ _ _ (Val.lessdef_trans _ _ _ hsourceLess htargetLess) hregs) hmem⟩
                  exact .exec_Iop _ _ _ _ _ _ _ _ _ _ _
                    (by simpa [Constprop.transf_instr, hanalysis, abstractValue, hconst,
                      hreduce] using htcode)
                    htargetEval'
  | match_pc_nop hpcCode _ => simp_all
  | match_pc_cond hpcCode _ => simp_all

private theorem simulateIload (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ targetPc : RTL.node} {regs targetRegs : RTL.regset}
    {mem targetMem : Mem.mem} {fuel : Nat} {chunk : AST.memory_chunk}
    {addr : addressing} {args : List reg} {dst : reg}
    {address value : val}
    (hcode : fn.fn_code.get pc = some (.Iload chunk addr args dst succ))
    (haddr : eval_addressing (Genv.globalenv program) sp addr
      (RTL.regs regs args) = some address)
    (hload : Mem.loadv chunk mem address = some value)
    {cu : RTL.program} (hlink : Linking.linkorder cu program)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hpc : match_pc fn regs mem fuel pc targetPc)
    (hregs : regs_lessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hsound : ValueAnalysis.sound_state_base cu (Genv.globalenv program)
      (.State stack fn sp pc regs mem)) :
    StepSimulationResult S program targetProgram fuel
      (.State stack fn sp succ (regs.set dst value) mem)
      (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
        sp targetPc targetRegs targetMem) Events.E0 := by
  cases hpc with
  | match_pc_base =>
      cases hsound with
      | sound_regular_state stackSound hanalysis hematch hromem hmemory hgenv hstack =>
          rename_i ae am bc
          have htcode := transf_instr_at (ValueAnalysis.romem_for cu) fn pc _ hcode
          have haddrMatch := ValueAOp.eval_static_addressing_sound hgenv hstack
            addr (RTL.regs regs args) address _ haddr
            (aregsMatch hematch args)
          have hvalueMatch := ValueDomain.loadv_sound _ _ _ _ _ _ _ _ hload hromem hmemory haddrMatch
          cases hconst : ConstpropOp.const_for_result SelectOp.symbol_is_relocatable
              (ValueDomain.loadv chunk (ValueAnalysis.romem_for cu) am
                (ValueAOp.eval_static_addressing addr (ValueAnalysis.aregs ae args))) with
          | some op =>
              obtain ⟨sourceValue, hsourceEval, hvalueLess⟩ :=
                constForResultCorrect' hconst hvalueMatch hstack hgenv
              obtain ⟨targetValue, htargetEval, htargetLess⟩ :=
                eval_operation_lessdef _ _ _ _ _ _ _ _ (Val.lessdef_list_nil) hmem hsourceEval
              rw [← eval_operation_preserved (symbols_preserved hprog)] at htargetEval
              left
              refine ⟨0, _, ?_, match_states_succ _ _ _ _ _ _ _ _ _ _ hlink hstacks
                (set_reg_lessdef _ _ _ _ _ (Val.lessdef_trans _ _ _ hvalueLess htargetLess) hregs) hmem⟩
              exact .exec_Iop _ _ _ _ _ _ _ _ _ _ _
                (by simpa [Constprop.transf_instr, hanalysis, hconst] using htcode)
                htargetEval
          | none =>
              cases hreduce : ConstpropOp.addr_strength_reduction addr args
                  (ValueAnalysis.aregs ae args) with
              | mk targetAddr targetArgs =>
                  have hreduced := addrStrengthReductionCorrect'
                    hematch hgenv hstack addr args haddr
                  rw [hreduce] at hreduced
                  obtain ⟨sourceAddress, hsourceAddress, haddressLess⟩ := hreduced
                  obtain ⟨targetAddress, htargetAddress, htargetAddressLess⟩ :=
                    eval_addressing_lessdef _ _ _ _ _ _ (regs_lessdef_regs _ _ hregs targetArgs) hsourceAddress
                  rw [← eval_addressing_preserved (symbols_preserved hprog)] at htargetAddress
                  obtain ⟨targetValue, htargetLoad, hvalueLess⟩ :=
                    Mem.loadv_extends _ _ _ _ _ _ hmem hload
                      (Val.lessdef_trans _ _ _ haddressLess htargetAddressLess)
                  left
                  refine ⟨0, _, ?_, match_states_succ _ _ _ _ _ _ _ _ _ _ hlink hstacks
                    (set_reg_lessdef _ _ _ _ _ hvalueLess hregs) hmem⟩
                  exact .exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _
                    (by simpa [Constprop.transf_instr, hanalysis, hconst, hreduce] using htcode)
                    htargetAddress htargetLoad
  | match_pc_nop hpcCode _ => simp_all
  | match_pc_cond hpcCode _ => simp_all

private theorem simulateIstore (S : ExtSpec) {program targetProgram : RTL.program}
    (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ targetPc : RTL.node} {regs targetRegs : RTL.regset}
    {mem sourceMem targetMem : Mem.mem} {fuel : Nat} {chunk : AST.memory_chunk}
    {addr : addressing} {args : List reg} {src : reg} {address : val}
    (hcode : fn.fn_code.get pc = some (.Istore chunk addr args src succ))
    (haddr : eval_addressing (Genv.globalenv program) sp addr
      (RTL.regs regs args) = some address)
    (hstore : Mem.storev chunk mem address (regs.get src) = some sourceMem)
    {cu : RTL.program} (hlink : Linking.linkorder cu program)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hpc : match_pc fn regs mem fuel pc targetPc)
    (hregs : regs_lessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hsound : ValueAnalysis.sound_state_base cu (Genv.globalenv program)
      (.State stack fn sp pc regs mem)) :
    StepSimulationResult S program targetProgram fuel
      (.State stack fn sp succ regs sourceMem)
      (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
        sp targetPc targetRegs targetMem) Events.E0 := by
  cases hpc with
  | match_pc_base =>
      cases hsound with
      | sound_regular_state stackSound hanalysis hematch hromem hmemory hgenv hstack =>
          rename_i ae am bc
          have htcode := transf_instr_at (ValueAnalysis.romem_for cu) fn pc _ hcode
          cases hreduce : ConstpropOp.addr_strength_reduction addr args
              (ValueAnalysis.aregs ae args) with
          | mk targetAddr targetArgs =>
              have hreduced := addrStrengthReductionCorrect'
                hematch hgenv hstack addr args haddr
              rw [hreduce] at hreduced
              obtain ⟨sourceAddress, hsourceAddress, haddressLess⟩ := hreduced
              obtain ⟨targetAddress, htargetAddress, htargetAddressLess⟩ :=
                eval_addressing_lessdef _ _ _ _ _ _ (regs_lessdef_regs _ _ hregs targetArgs) hsourceAddress
              rw [← eval_addressing_preserved (symbols_preserved hprog)] at htargetAddress
              obtain ⟨targetMem', htargetStore, hmem'⟩ :=
                Mem.storev_extends _ _ _ _ _ _ _ _ hmem hstore
                  (Val.lessdef_trans _ _ _ haddressLess htargetAddressLess) ((hregs src))
              left
              refine ⟨0, _, ?_, match_states_succ _ _ _ _ _ _ _ _ _ _ hlink hstacks hregs hmem'⟩
              exact .exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _
                (by simpa [Constprop.transf_instr, hanalysis, hreduce] using htcode)
                htargetAddress htargetStore
  | match_pc_nop hpcCode _ => simp_all
  | match_pc_cond hpcCode _ => simp_all

private theorem simulateIbuiltinDefault (S : ExtSpec) (hS : S.Properties)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs targetRegs : RTL.regset}
    {mem sourceMem targetMem : Mem.mem} {ef : AST.external_function}
    {args : List (AST.builtin_arg reg)} {res : AST.builtin_res reg}
    {values : List val} {trace : Events.trace} {result : val}
    {ae : aenv} {am : amem}
    (hanalysis : (ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn).get pc =
      .State ae am)
    (hematch : ValueDomain.ematch bc regs ae)
    (hcode : fn.fn_code.get pc = some (.Ibuiltin ef args res succ))
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get sp mem args values)
    (hcall : Events.external_call S ef (Genv.globalenv program)
      values mem trace result sourceMem)
    {cu : RTL.program} (hlink : Linking.linkorder cu program)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hregs : regs_lessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (htrans : Constprop.transf_instr fn (ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn)
      (ValueAnalysis.romem_for cu) pc (.Ibuiltin ef args res succ) =
      .Ibuiltin ef (Constprop.builtin_strength_reduction ae ef args) res succ) :
    ∃ targetResult targetMem',
      RTL.step S (Genv.globalenv targetProgram)
        (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
          sp pc targetRegs targetMem) trace
        (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
          sp succ (regmap_setres res targetResult targetRegs) targetMem') ∧
      match_states program 0
        (.State stack fn sp succ (regmap_setres res result regs) sourceMem)
        (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
          sp succ (regmap_setres res targetResult targetRegs) targetMem') := by
  obtain ⟨sourceValues, hsourceArgs, hsourceCall⟩ :=
    builtinStrengthReductionCorrect hematch hargs hcall
  obtain ⟨targetValues, htargetArgs, hvaluesLess⟩ :=
    Events.eval_builtin_args_lessdef hregs hmem _ _ hsourceArgs
  obtain ⟨targetResult, targetMem', htargetCall, hresultLess, hmem'⟩ :=
    Events.external_call_mem_extends_props S hS ef _ _ _ _ _ _ _ _ hsourceCall hmem hvaluesLess
  have htcode := transf_instr_at (ValueAnalysis.romem_for cu) fn pc _ hcode
  have htargetCall' : Events.external_call S ef (Genv.globalenv targetProgram)
      targetValues targetMem trace targetResult targetMem' := by
    rw [senv_preserved_eq hprog]
    exact htargetCall
  refine ⟨targetResult, targetMem', ?_, ?_⟩
  · apply step.exec_Ibuiltin
    · rw [htrans] at htcode
      exact htcode
    · rw [senv_preserved_eq hprog]; exact htargetArgs
    · exact htargetCall'
  · exact match_states_succ _ _ _ _ _ _ _ _ _ _ hlink hstacks (set_res_lessdef _ _ _ _ _ hresultLess hregs) hmem'

private theorem simulateIbuiltin (S : ExtSpec) (hS : S.Properties)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {stack targetStack : List RTL.stackframe} {fn : RTL.function} {sp : val}
    {pc succ targetPc : RTL.node} {regs targetRegs : RTL.regset}
    {mem sourceMem targetMem : Mem.mem} {fuel : Nat} {ef : AST.external_function}
    {args : List (AST.builtin_arg reg)} {res : AST.builtin_res reg}
    {values : List val} {trace : Events.trace} {result : val}
    (hcode : fn.fn_code.get pc = some (.Ibuiltin ef args res succ))
    (hargs : Events.eval_builtin_args (Genv.globalenv program : Senv.t) regs.get sp mem args values)
    (hcall : Events.external_call S ef (Genv.globalenv program)
      values mem trace result sourceMem)
    {cu : RTL.program} (hlink : Linking.linkorder cu program)
    (hstacks : list_forall2 (match_stackframes program) stack targetStack)
    (hpc : match_pc fn regs mem fuel pc targetPc)
    (hregs : regs_lessdef regs targetRegs) (hmem : Mem.«extends» mem targetMem)
    (hsound : ValueAnalysis.sound_state_base cu (Genv.globalenv program)
      (.State stack fn sp pc regs mem)) :
    StepSimulationResult S program targetProgram fuel
      (.State stack fn sp succ (regmap_setres res result regs) sourceMem)
      (.State targetStack (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
        sp targetPc targetRegs targetMem) trace := by
  cases hpc with
  | match_pc_base =>
      cases hsound with
      | @sound_regular_state sourceStack sourceFn sourceBlock sourcePc sourceRegs sourceMemory
          sourceAe sourceAm sourceBc stackSound hanalysis hematch
          hromem hmemory hgenv hstack =>
          let dfl := instruction.Ibuiltin ef
            (Constprop.builtin_strength_reduction sourceAe ef args) res succ
          have defaultCase
              (htrans : Constprop.transf_instr fn
                (ValueAnalysis.analyze (ValueAnalysis.romem_for cu) fn)
                (ValueAnalysis.romem_for cu) pc (.Ibuiltin ef args res succ) = dfl) :
              StepSimulationResult S program targetProgram fuel
                (.State stack fn (.Vptr sourceBlock Ptrofs.zero) succ
                  (regmap_setres res result regs) sourceMem)
                (.State targetStack
                  (Constprop.transf_function (ValueAnalysis.romem_for cu) fn)
                  (.Vptr sourceBlock Ptrofs.zero) pc targetRegs targetMem) trace := by
            obtain ⟨targetResult, targetMem', hstep, hmatch'⟩ :=
              simulateIbuiltinDefault S hS hprog hanalysis hematch hcode hargs hcall
                hlink hstacks hregs hmem htrans
            exact .inl ⟨0, _, hstep, hmatch'⟩
          cases ef with
          | EF_external => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis])
          | EF_runtime => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis])
          | EF_vload => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis])
          | EF_vstore => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis])
          | EF_malloc => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis])
          | EF_free => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis])
          | EF_memcpy => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis])
          | EF_annot => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis])
          | EF_annot_val => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis])
          | EF_inline_asm => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis])
          | EF_debug => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis])
          | EF_builtin name sig =>
            cases res with
            | BR_none => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis])
            | BR_splitlong => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis])
            | BR dst =>
              cases hlookup : Builtins.lookup_builtin_function name sig with
              | none => exact defaultCase (by simp [dfl, Constprop.transf_instr, hanalysis, hlookup])
              | some builtin =>
                  cases habstract : ValueAnalysis.eval_static_builtin_function sourceAe sourceAm
                      (ValueAnalysis.romem_for cu) builtin args with
                  | none => exact defaultCase (by
                      simp [dfl, Constprop.transf_instr, hanalysis, hlookup, habstract])
                  | some abstractValue =>
                      cases hconst : ConstpropOp.const_for_result SelectOp.symbol_is_relocatable abstractValue with
                      | none => exact defaultCase (by
                          simp [dfl, Constprop.transf_instr, hanalysis, hlookup, habstract, hconst])
                      | some constantOp =>
                          simp only [Events.external_call, Events.builtin_or_external_sem, hlookup] at hcall
                          cases hcall with
                          | known_builtin_sem_intro _ _ hsem =>
                              have hvalueMatch :=
                                ValueAnalysis.eval_static_builtin_function_sound _ _ _ _ _ _ _ _
                                  builtin _ _ _ _ hematch hromem hmemory hgenv hstack
                                  (hargs) habstract hsem
                              obtain ⟨sourceValue, hsourceEval, hsourceLess⟩ :=
                                constForResultCorrect' hconst hvalueMatch
                                  hstack hgenv
                              obtain ⟨targetValue, htargetEval, htargetLess⟩ :=
                                eval_operation_lessdef _ _ _ _ _ _ _ _ (Val.lessdef_list_nil) hmem hsourceEval
                              have htargetEval' : eval_operation
                                  (Genv.globalenv targetProgram) (.Vptr sourceBlock Ptrofs.zero)
                                  constantOp [] targetMem = some targetValue := by
                                rw [eval_operation_preserved (symbols_preserved hprog)]
                                exact htargetEval
                              have htcode := transf_instr_at (ValueAnalysis.romem_for cu) fn pc _ hcode
                              left
                              refine ⟨0, _, ?_, match_states_succ _ _ _ _ _ _ _ _ _ _ hlink hstacks
                                (set_reg_lessdef _ _ _ _ _ (Val.lessdef_trans _ _ _ hsourceLess htargetLess) hregs) hmem⟩
                              apply step.exec_Iop
                              · simpa [Constprop.transf_instr, hanalysis, hlookup,
                                  habstract, hconst] using htcode
                              · simpa [RTL.regs] using htargetEval'
  | match_pc_nop hpcCode _ => simp_all
  | match_pc_cond hpcCode _ => simp_all

private theorem simulateStep (S : ExtSpec) (hS : S.Properties)
    {program targetProgram : RTL.program} (hprog : match_prog program targetProgram)
    {fuel : Nat} {source source' target : RTL.state} {trace : Events.trace}
    (hstep : RTL.step S (Genv.globalenv program) source trace source')
    (hmatch : match_states program fuel source target)
    (hsound : ValueAnalysis.sound_state program source) :
    StepSimulationResult S program targetProgram fuel source' target trace := by
  cases hstep with
  | exec_Inop stack fn sp pc regs mem succ hcode =>
      cases hmatch with
      | @match_states_intro _ _ _ _ _ _ _ _ _ _ cu _ hlink hstacks hpc hregs hmem =>
          exact simulateInop S hcode hlink hstacks hpc hregs hmem (ValueAnalysis.sound_state_inv program _ cu hsound hlink)
  | exec_Iop stack fn sp pc regs mem op args dst succ value hcode heval =>
      cases hmatch with
      | @match_states_intro _ _ _ _ _ _ _ _ _ targetMem cu _ hlink hstacks hpc hregs hmem =>
          cases ValueAnalysis.sound_state_inv program _ cu hsound hlink with
          | sound_regular_state stackSound hanalysis hematch hromem hmemory hgenv hstack =>
              exact simulateIop S hprog hcode heval hlink hstacks hpc hregs hmem
                (.sound_regular_state stackSound hanalysis hematch hromem hmemory hgenv hstack)
  | exec_Iload stack fn sp pc regs mem chunk addr args dst succ address value
      hcode haddr hload =>
      cases hmatch with
      | @match_states_intro _ _ _ _ _ _ _ _ _ _ cu _ hlink hstacks hpc hregs hmem =>
          exact simulateIload S hprog hcode haddr hload hlink hstacks hpc hregs hmem (ValueAnalysis.sound_state_inv program _ cu hsound hlink)
  | exec_Istore stack fn sp pc regs mem chunk addr args src succ address mem'
      hcode haddr hstore =>
      cases hmatch with
      | @match_states_intro _ _ _ _ _ _ _ _ _ _ cu _ hlink hstacks hpc hregs hmem =>
          exact simulateIstore S hprog hcode haddr hstore hlink hstacks hpc hregs hmem (ValueAnalysis.sound_state_inv program _ cu hsound hlink)
  | exec_Icall stack fn sp pc regs mem sig callee args dst succ fd
      hcode hfind hsig =>
      cases hmatch with
      | @match_states_intro _ _ _ _ _ _ _ _ _ _ cu _ hlink hstacks hpc hregs hmem =>
          cases hpc with
          | match_pc_base =>
              cases ValueAnalysis.sound_state_inv program _ cu hsound hlink with
              | sound_regular_state stackSound hanalysis hematch hromem hmemory hgenv hstack =>
                  obtain ⟨targetFd, htarget, hmatch'⟩ :=
                    simulateCall (S := S) hprog hlink hstacks hregs hmem hcode hanalysis hematch
                      hgenv hfind hsig
                  exact .inl ⟨0, _, htarget, hmatch'⟩
          | match_pc_nop hpcCode _ => simp_all
          | match_pc_cond hpcCode _ => simp_all
  | exec_Itailcall stack fn block pc regs mem sig callee args fd mem'
      hcode hfind hsig hfree =>
      cases hmatch with
      | @match_states_intro _ _ _ _ _ _ _ _ _ _ cu _ hlink hstacks hpc hregs hmem =>
          cases hpc with
          | match_pc_base =>
              cases ValueAnalysis.sound_state_inv program _ cu hsound hlink with
              | sound_regular_state stackSound hanalysis hematch hromem hmemory hgenv hstack =>
                  obtain ⟨targetFd, targetMem', htarget, hmatch'⟩ :=
                    simulateTailcall (S := S) hprog hstacks hregs hmem hcode hanalysis
                      hematch hgenv hfind hsig hfree
                  exact .inl ⟨0, _, htarget, hmatch'⟩
          | match_pc_nop hpcCode _ => simp_all
          | match_pc_cond hpcCode _ => simp_all
  | exec_Ibuiltin stack fn sp pc regs mem ef args result succ values trace value mem'
      hcode hargs hcall =>
      cases hmatch with
      | @match_states_intro _ _ _ _ _ _ _ _ _ _ cu _ hlink hstacks hpc hregs hmem =>
          exact simulateIbuiltin S hS hprog hcode hargs hcall hlink hstacks hpc hregs
            hmem (ValueAnalysis.sound_state_inv program _ cu hsound hlink)
  | exec_Icond stack fn sp pc regs mem cond args yes no branch succ
      hcode heval hsucc =>
      cases hmatch with
      | @match_states_intro _ _ _ _ _ _ _ _ _ _ cu _ hlink hstacks hpc hregs hmem =>
          exact simulateCond S hcode heval hsucc hlink hstacks hpc hregs hmem (ValueAnalysis.sound_state_inv program _ cu hsound hlink)
  | exec_Ijumptable stack fn sp pc regs mem arg table index succ hcode harg hnth =>
      cases hmatch with
      | @match_states_intro _ _ _ _ _ _ _ _ _ _ cu _ hlink hstacks hpc hregs hmem =>
          exact simulateJumptable S hcode harg hnth hlink hstacks hpc hregs hmem (ValueAnalysis.sound_state_inv program _ cu hsound hlink)
  | exec_Ireturn stack fn block pc regs mem arg mem' hcode hfree =>
      cases hmatch with
      | @match_states_intro _ _ _ _ _ _ _ _ _ _ cu _ hlink hstacks hpc hregs hmem =>
          cases hpc with
          | match_pc_base =>
              cases ValueAnalysis.sound_state_inv program _ cu hsound hlink with
              | sound_regular_state stackSound hanalysis hematch hromem hmemory hgenv hstack =>
                  obtain ⟨targetMem', htarget, hmatch'⟩ :=
                    simulateIreturn (S := S) hstacks hregs hmem hcode hanalysis hfree
                  exact .inl ⟨0, _, htarget, hmatch'⟩
          | match_pc_nop hpcCode _ => simp_all
          | match_pc_cond hpcCode _ => simp_all
  | exec_function_internal stack fn args mem mem' block htypes halloc =>
      cases hmatch with
      | @match_states_call _ _ _ _ _ _ _ cu hlink hstacks hvalues hmem =>
          obtain ⟨targetMem', htarget, hmatch'⟩ :=
            simulateInternal (S := S) hlink hstacks hvalues hmem htypes halloc
          exact .inl ⟨0, _, htarget, hmatch'⟩
  | exec_function_external stack ef args result trace mem mem' hcall =>
      cases hmatch with
      | @match_states_call _ _ _ _ _ _ _ cu hlink hstacks hvalues hmem =>
          obtain ⟨targetResult, targetMem', htarget, hmatch'⟩ :=
            simulateExternal hS hprog hstacks hvalues hmem hcall
          exact .inl ⟨0, _, htarget, hmatch'⟩
  | exec_return dst fn sp pc regs stack value mem =>
      cases hmatch with
      | match_states_return hstacks hvalue hmem _ =>
          cases hstacks with
          | list_forall2_cons _ _ _ _ hframe hstacks =>
              cases hframe with
              | @match_stackframe_intro _ _ _ _ _ _ cu hlink hregs =>
                  obtain ⟨htarget, hmatch'⟩ :=
                    simulateReturn (S := S) hlink hstacks hregs hvalue hmem
                  exact .inl ⟨0, _, htarget, hmatch'⟩


include TRANSL hS in
/-- The proof of simulation proceeds by case analysis on the transition
  taken in the source code. -/
theorem transf_step_correct :
    ∀ s1 t s2,
    RTL.step S ge s1 t s2 →
    ∀ n1 s1' (_SS : ValueAnalysis.sound_state prog s1) (_MS : match_states prog n1 s1 s1'),
    (∃ n2, ∃ s2', RTL.step S tge s1' t s2' ∧ match_states prog n2 s2 s2')
    ∨ (∃ n2, n2 < n1 ∧ t = Events.E0 ∧ match_states prog n2 s2 s1') := by
  intro s1 t s2 hstep n1 s1' hsound hmatch
  exact simulateStep S hS TRANSL hstep hmatch hsound

include TRANSL in
theorem transf_initial_states :
    ∀ st1, initial_state prog st1 →
    ∃ n, ∃ st2, initial_state tprog st2 ∧ match_states prog n st1 st2 := by
  intro st1 h
  cases h with
  | initial_state_intro b f m0 hmem hsymbol hfun hsig =>
    obtain ⟨cu, FIND, LINK⟩ := function_ptr_translated TRANSL b f hfun
    refine ⟨0, .Callstate [] (Constprop.transf_fundef (ValueAnalysis.romem_for cu) f) [] m0, ?_, ?_⟩
    · refine .initial_state_intro b _ m0 (Genv.init_mem_match TRANSL _ hmem) ?_ FIND ?_
      · rw [Linking.match_program_main TRANSL, symbols_preserved TRANSL]; exact hsymbol
      · rw [← hsig]; exact sig_function_translated _ f
    · exact match_states_call LINK .list_forall2_nil .lessdef_list_nil (Mem.extends_refl _)

theorem transf_final_states :
    ∀ n st1 st2 r,
    match_states prog n st1 st2 → final_state st1 r → final_state st2 r := by
  intro n st1 st2 r h1 h2
  cases h2
  cases h1 with
  | match_states_return STACKS RES _ _ =>
    cases STACKS
    cases RES
    exact .final_state_intro r _

include TRANSL hS POS in
/-- The preservation of the observable behavior of the program then
  follows. -/
theorem transf_program_correct :
    Smallstep.forward_simulation (RTL.semantics S prog) (RTL.semantics S tprog) := by
  refine Smallstep.Forward_simulation (index := Nat) Nat.lt
    (fun n s1 s2 => ValueAnalysis.sound_state prog s1 ∧ ValueAnalysis.nodes_positive_inv s1 ∧
      match_states prog n s1 s2) ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.lt_wfRel.wf
  · intro s1 h
    obtain ⟨n, st2, A, B⟩ := transf_initial_states TRANSL s1 h
    exact ⟨n, st2, A, ValueAnalysis.sound_initial prog s1 h,
      ValueAnalysis.nodes_positive_inv_initial prog s1 POS h, B⟩
  · intro n s1 s2 r h1 h2
    exact transf_final_states n s1 s2 r h1.2.2 h2
  · intro s1 t s1' hstep n s2 h
    rcases h with ⟨hsound, hpos, hmatch⟩
    have hsound' := ValueAnalysis.sound_step_props S hS prog s1 t s1' hpos.1 hstep hsound
    have hpos' := ValueAnalysis.nodes_positive_inv_step _ POS S s1 t s1' hstep hpos
    rcases transf_step_correct TRANSL S hS s1 t s1' hstep n s2 hsound hmatch with
      ⟨n2, s2', A, B⟩ | ⟨n2, A, B, C⟩
    · exact ⟨n2, s2', .inl (Smallstep.plus_one _ _ _ _ A), hsound', hpos', B⟩
    · subst t
      exact ⟨n2, s2, .inr ⟨Smallstep.star_refl _, A⟩, hsound', hpos', C⟩
  · exact (senv_preserved TRANSL).2.1

end PRESERVATION

end CompCert.Constpropproof

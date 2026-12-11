-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.support.RTLgenBuiltinPositiveProof

/-! Lean-only proof support, no Rocq counterpart: positivity invariants (registers, nodes,
    blocks and identifiers are never `0`). `positive` is `Nat`, so the port proves what Rocq's
    `positive` gives for free. -/

/-!
# Positivity of RTL statement and function generation

The statement-level continuation of `RTLgenPositiveProof`. It proves that all successful
executions of the generator preserve positivity of every pseudo-register occurring in the
generated code (the invariant `GenPos` on the state of Rocq's dependent state monad,
`backend/RTLgen.lean`), then lifts the invariant to functions and programs (through
`Linking.match_transform_partial_program` and `Globalenvs.Genv.find_def_match_2`).
-/

namespace CompCert.RTLgen

open CompCert.Coqlib CompCert.Maps CompCert.Registers
open CompCert.CminorSel hiding state
open CompCert.RTL hiding state

-- The lemmas about `transl_stmt` and the functions above it hold for every value of Rocq's
-- extraction parameter `more_likely` (an explicit argument of `RTLgen.transl_stmt`).
variable {more_likely : condexpr → stmt → stmt → Bool}

theorem transl_exit_pos {nexits : List node} {n : Nat} :
    Preserves (transl_exit nexits n) (fun _ => True) := by
  unfold transl_exit
  split
  · exact Preserves.error
  · exact Preserves.ret trivial

theorem transl_jumptable_pos {nexits : List node} {tbl : List Nat} :
    Preserves (transl_jumptable nexits tbl) (fun _ => True) := by
  induction tbl with
  | nil => exact Preserves.ret trivial
  | cons t1 tl ih =>
    simp only [transl_jumptable]
    exact transl_exit_pos.bind fun _ _ => ih.bind fun _ _ => Preserves.ret trivial

theorem transl_exitexpr_pos {map : mapping} (a : exitexpr) {nexits : List node}
    (hmap : MapPos map) :
    Preserves (transl_exitexpr map a nexits) (fun _ => True) := by
  cases a with
  | XEexit n =>
    simp only [transl_exitexpr]
    exact transl_exit_pos
  | XEjumptable a tbl =>
    simp only [transl_exitexpr]
    exact (alloc_reg_pos hmap).bind fun r hr =>
      transl_jumptable_pos.bind fun tbl' _ =>
        (add_instr_pos (ins := .Ijumptable r tbl') ⟨regs_pos_singleton hr, regs_pos_nil⟩).bind
          fun _ _ => transl_expr_pos a hmap hr
  | XEcondition a b c =>
    simp only [transl_exitexpr]
    exact (transl_exitexpr_pos c hmap).bind fun _ _ =>
      (transl_exitexpr_pos b hmap).bind fun _ _ => transl_condexpr_pos a hmap
  | XElet a b =>
    simp only [transl_exitexpr]
    exact new_reg_pos.bind fun r hr =>
      (transl_exitexpr_pos b (add_letvar_pos hmap hr)).bind fun _ _ =>
        transl_expr_pos a hmap hr

theorem transl_stmt_pos {map : mapping} (st : stmt) {nd : node} {nexits : List node}
    {ngoto : labelmap} {nret : node} {rret : Option reg}
    (hmap : MapPos map) (hrret : ∀ r, rret = some r → 0 < r) :
    Preserves (transl_stmt more_likely map st nd nexits ngoto nret rret) (fun _ => True) := by
  cases st with
  | Sskip =>
    simp only [transl_stmt]
    exact Preserves.ret trivial
  | Sassign v b =>
    simp only [transl_stmt]
    exact (find_var_pos hmap).bind fun r hr => transl_expr_pos b hmap hr
  | Sstore chunk addr al b =>
    simp only [transl_stmt]
    exact (alloc_regs_pos al hmap).bind fun rl hrl =>
      (alloc_reg_pos hmap).bind fun r hr =>
        (add_instr_pos (ins := .Istore chunk addr rl r nd)
          ⟨regs_pos_cons hr hrl, regs_pos_nil⟩).bind fun _ _ =>
          (transl_expr_pos b hmap hr).bind fun _ _ => transl_exprlist_pos al hmap hrl
  | Scall optid sig fn cl =>
    cases fn with
    | inl b =>
      simp only [transl_stmt]
      exact (alloc_reg_pos hmap).bind fun rf hrf =>
        (alloc_regs_pos cl hmap).bind fun rargs hrargs =>
          (alloc_optreg_pos hmap).bind fun r hr =>
            (add_instr_pos (ins := .Icall sig (.inl rf) rargs r nd)
              ⟨regs_pos_cons hrf hrargs, regs_pos_singleton hr⟩).bind fun _ _ =>
              (transl_exprlist_pos cl hmap hrargs).bind fun _ _ => transl_expr_pos b hmap hrf
    | inr id =>
      simp only [transl_stmt]
      exact (alloc_regs_pos cl hmap).bind fun rargs hrargs =>
        (alloc_optreg_pos hmap).bind fun r hr =>
          (add_instr_pos (ins := .Icall sig (.inr id) rargs r nd)
            ⟨hrargs, regs_pos_singleton hr⟩).bind fun _ _ => transl_exprlist_pos cl hmap hrargs
  | Stailcall sig fn cl =>
    cases fn with
    | inl b =>
      simp only [transl_stmt]
      exact (alloc_reg_pos hmap).bind fun rf hrf =>
        (alloc_regs_pos cl hmap).bind fun rargs hrargs =>
          (add_instr_pos (ins := .Itailcall sig (.inl rf) rargs)
            ⟨regs_pos_cons hrf hrargs, regs_pos_nil⟩).bind fun _ _ =>
            (transl_exprlist_pos cl hmap hrargs).bind fun _ _ => transl_expr_pos b hmap hrf
    | inr id =>
      simp only [transl_stmt]
      exact (alloc_regs_pos cl hmap).bind fun rargs hrargs =>
        (add_instr_pos (ins := .Itailcall sig (.inr id) rargs) ⟨hrargs, regs_pos_nil⟩).bind
          fun _ _ => transl_exprlist_pos cl hmap hrargs
  | Sbuiltin res ef args =>
    simp only [transl_stmt]
    exact (alloc_regs_pos _ hmap).bind fun rargs hrargs =>
      (convert_builtin_res_pos hmap).bind fun res' hres' =>
        (add_instr_pos (ins := .Ibuiltin ef (convert_builtin_args args rargs) res' nd)
          ⟨convertBuiltinArgsPositive args rargs hrargs, hres'⟩).bind fun _ _ =>
          transl_exprlist_pos _ hmap hrargs
  | Sseq s1 s2 =>
    simp only [transl_stmt]
    exact (transl_stmt_pos s2 hmap hrret).bind fun _ _ => transl_stmt_pos s1 hmap hrret
  | Sifthenelse c strue sfalse =>
    simp only [transl_stmt]
    split
    · exact (transl_stmt_pos sfalse hmap hrret).bind fun _ _ =>
        (transl_stmt_pos strue hmap hrret).bind fun _ _ => transl_condexpr_pos c hmap
    · exact (transl_stmt_pos strue hmap hrret).bind fun _ _ =>
        (transl_stmt_pos sfalse hmap hrret).bind fun _ _ => transl_condexpr_pos c hmap
  | Sloop sbody =>
    simp only [transl_stmt]
    exact reserve_instr_pos.bind fun _ _ =>
      (transl_stmt_pos sbody hmap hrret).bind fun _ _ =>
        (update_instr_pos inop_pos).bind fun _ _ => add_instr_pos inop_pos
  | Sblock sbody =>
    simp only [transl_stmt]
    exact transl_stmt_pos sbody hmap hrret
  | Sexit n =>
    simp only [transl_stmt]
    exact transl_exit_pos
  | Sswitch a =>
    simp only [transl_stmt]
    exact transl_exitexpr_pos a hmap
  | Sreturn opt_a =>
    cases opt_a with
    | none =>
      simp only [transl_stmt]
      exact Preserves.ret trivial
    | some a =>
      cases rret with
      | none =>
        simp only [transl_stmt]
        exact Preserves.error
      | some r =>
        simp only [transl_stmt]
        exact transl_expr_pos a hmap (hrret r rfl)
  | Slabel lbl s' =>
    simp only [transl_stmt]
    refine (transl_stmt_pos s' hmap hrret).bind fun ns _ => ?_
    split
    · exact Preserves.error
    · exact ((update_instr_pos inop_pos).handle_error Preserves.error).bind fun _ _ =>
        Preserves.ret trivial
  | Sgoto lbl =>
    simp only [transl_stmt]
    split
    · exact Preserves.error
    · exact Preserves.ret trivial

theorem reserve_labels_gen_pos (st : stmt) {lm : labelmap} :
    Preserves (reserve_labels st lm) (fun _ => True) := by
  cases st with
  | Sseq s1 s2 | Sifthenelse _ s1 s2 =>
    simp only [reserve_labels]
    exact (reserve_labels_gen_pos s2).bind fun _ _ => reserve_labels_gen_pos s1
  | Sloop s1 | Sblock s1 =>
    simp only [reserve_labels]
    exact reserve_labels_gen_pos s1
  | Slabel lbl s1 =>
    simp only [reserve_labels]
    exact (reserve_labels_gen_pos s1).bind fun _ _ => by
      unfold alloc_label
      exact reserve_instr_pos.bind fun _ _ => Preserves.ret trivial
  | _ =>
    simp only [reserve_labels]
    exact Preserves.ret trivial

theorem ret_reg_pos {sig : AST.signature} {r : reg} (hr : 0 < r) :
    ∀ r', ret_reg sig r = some r' → 0 < r' := by
  intro r' h
  unfold ret_reg at h
  split at h
  · cases h
  · cases h
    exact hr

theorem ireturn_pos {o : Option reg} (h : ∀ r, o = some r → 0 < r) :
    CSE.InstrPositive (.Ireturn o) := by
  cases o with
  | none => exact ⟨regs_pos_nil, regs_pos_nil⟩
  | some r => exact ⟨regs_pos_singleton (h r rfl), regs_pos_nil⟩

theorem transl_fun_pos (f : CminorSel.function) :
    Preserves (transl_fun more_likely f) (fun p => CSE.RegsPositive p.2) := by
  unfold transl_fun
  exact (reserve_labels_gen_pos _).bind fun _ _ =>
    (add_vars_pos init_mapping_pos).bind2 fun rparams map1 h1 =>
      (add_vars_pos h1.2).bind2 fun _ map2 h2 =>
        new_reg_pos.bind fun rret hrret =>
          (add_instr_pos (ireturn_pos (ret_reg_pos hrret))).bind fun _ _ =>
            (transl_stmt_pos _ h2.2 (ret_reg_pos hrret)).bind fun _ _ =>
              Preserves.ret h1.1

/-- Every successfully generated RTL function satisfies the register positivity invariant
    expected by CSE. -/
theorem translFunctionPositive {fn : CminorSel.function} {target : RTL.function}
    (htrans : transl_function more_likely fn = .OK target) : CSE.FunctionPositive target := by
  unfold transl_function at htrans
  split at htrans
  · cases htrans
  · rename_i nentry rparams s i hrun
    cases htrans
    obtain ⟨hs, hparams⟩ := transl_fun_pos fn _ _ _ _ init_state_pos hrun
    exact ⟨hparams, hs.code⟩

theorem translFundefPositive {fd : CminorSel.fundef} {target : RTL.fundef}
    (htrans : transl_fundef more_likely fd = .OK target) : CSE.FundefPositive target := by
  cases fd with
  | External ef =>
      simp only [transl_fundef, transl_fundef, AST.transf_partial_fundef] at htrans
      cases htrans
      trivial
  | Internal fn =>
      simp only [transl_fundef, transl_fundef, AST.transf_partial_fundef] at htrans
      cases ht : transl_function more_likely fn with
      | Error msg => rw [ht] at htrans; contradiction
      | OK targetFn =>
          rw [ht] at htrans
          cases htrans
          exact translFunctionPositive ht

/-- Successful RTL generation produces a program with positive register identifiers, with
    no source-side well-formedness premise. -/
theorem translProgramPositive {program : CminorSel.program} {target : RTL.program}
    (htrans : transl_program more_likely program = .OK target) : CSE.ProgramPositive target := by
  intro block fd hfd
  have hrel := Globalenvs.Genv.find_def_match_2
    (Linking.match_transform_partial_program _ _ _ htrans) block
  unfold Globalenvs.Genv.find_funct_ptr at hfd
  revert hfd hrel
  generalize Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv target) block = o2
  generalize Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv program) block = o1
  intro hfd hrel
  cases hrel with
  | option_rel_none => cases hfd
  | option_rel_some g tg h =>
    cases h with
    | match_globdef_fun _ hf =>
      cases hfd
      exact translFundefPositive hf
    | match_globdef_var _ => cases hfd

end CompCert.RTLgen

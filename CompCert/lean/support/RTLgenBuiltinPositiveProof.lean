-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.support.RTLgenPositiveProof

/-! Lean-only proof support, no Rocq counterpart: positivity invariants (registers, nodes,
    blocks and identifiers are never `0`). `positive` is `Nat`, so the port proves what Rocq's
    `positive` gives for free. -/

/-!
# Positivity of converted builtin arguments

`RTLgen.convertBuiltinArg` consumes a prefix of the registers allocated for a builtin
argument. The first theorem records the stronger, exact invariant: the registers occurring in the
converted argument, followed by the unused registers, are precisely the original list. Positivity
is then immediate, with no additional invariant in the compiler theorem.
-/

namespace CompCert.RTLgen

open CompCert.Coqlib CompCert.Maps CompCert.Registers
open CompCert.CminorSel hiding state
open CompCert.RTL hiding state

theorem convertBuiltinArgParamsAppendRemainder
    (arg : AST.builtin_arg CminorSel.expr) (regs : List reg) :
    AST.params_of_builtin_arg (convert_builtin_arg arg regs).1 ++
      (convert_builtin_arg arg regs).2 = regs := by
  induction arg generalizing regs with
  | BA expr => cases regs <;> rfl
  | BA_int n => rfl
  | BA_long n => rfl
  | BA_float f => rfl
  | BA_single f => rfl
  | BA_loadstack chunk ofs => rfl
  | BA_addrstack ofs => rfl
  | BA_loadglobal chunk id ofs => rfl
  | BA_addrglobal id ofs => rfl
  | BA_splitlong hi lo ihHi ihLo =>
      simp only [convert_builtin_arg]
      generalize hhi : convert_builtin_arg hi regs = hiResult
      rcases hiResult with ⟨hiArg, remaining⟩
      generalize hlo : convert_builtin_arg lo remaining = loResult
      rcases loResult with ⟨loArg, final⟩
      have hiEq := ihHi regs
      have loEq := ihLo remaining
      rw [hhi] at hiEq
      rw [hlo] at loEq
      simp only [AST.params_of_builtin_arg, AST.params_of_builtin_arg]
      rw [List.append_assoc, loEq, hiEq]
  | BA_addptr left right ihLeft ihRight =>
      simp only [convert_builtin_arg]
      generalize hleft : convert_builtin_arg left regs = leftResult
      rcases leftResult with ⟨leftArg, remaining⟩
      generalize hright : convert_builtin_arg right remaining = rightResult
      rcases rightResult with ⟨rightArg, final⟩
      have leftEq := ihLeft regs
      have rightEq := ihRight remaining
      rw [hleft] at leftEq
      rw [hright] at rightEq
      simp only [AST.params_of_builtin_arg, AST.params_of_builtin_arg]
      rw [List.append_assoc, rightEq, leftEq]

theorem convertBuiltinArgPositive
    (arg : AST.builtin_arg CminorSel.expr) (regs : List reg)
    (hregs : CSE.RegsPositive regs) :
    CSE.RegsPositive (AST.params_of_builtin_arg (convert_builtin_arg arg regs).1) ∧
      CSE.RegsPositive (convert_builtin_arg arg regs).2 := by
  have hpartition := convertBuiltinArgParamsAppendRemainder arg regs
  constructor
  · intro reg hreg
    apply hregs reg
    rw [← hpartition]
    exact List.mem_append_left _ hreg
  · intro reg hreg
    apply hregs reg
    rw [← hpartition]
    exact List.mem_append_right _ hreg

theorem convertBuiltinArgsPositive
    (args : List (AST.builtin_arg CminorSel.expr)) (regs : List reg)
    (hregs : CSE.RegsPositive regs) :
    CSE.RegsPositive (AST.params_of_builtin_args (convert_builtin_args args regs)) := by
  induction args generalizing regs with
  | nil => simp [convert_builtin_args, AST.params_of_builtin_args, CSE.RegsPositive]
  | cons arg args ih =>
      generalize hconverted : convert_builtin_arg arg regs = converted
      rcases converted with ⟨convertedArg, remaining⟩
      have hconvertedPositive := convertBuiltinArgPositive arg regs hregs
      rw [hconverted] at hconvertedPositive
      have htail := ih remaining hconvertedPositive.2
      intro reg hreg
      simp only [convert_builtin_args, hconverted, AST.params_of_builtin_args,
        List.foldr_cons] at hreg
      rcases List.mem_append.mp hreg with hhead | htailMem
      · exact hconvertedPositive.1 reg hhead
      · exact htail reg htailMem

theorem convert_builtin_res_pos {map : mapping} {ty : AST.xtype} {res : AST.builtin_res AST.ident}
    (hmap : MapPos map) :
    Preserves (convert_builtin_res map ty res)
      (fun res' => CSE.RegsPositive (AST.params_of_builtin_res res')) := by
  cases res with
  | BR id =>
    simp only [convert_builtin_res]
    exact (find_var_pos hmap).bind fun r hr => Preserves.ret (regs_pos_singleton hr)
  | BR_none =>
    simp only [convert_builtin_res]
    split
    · exact Preserves.ret regs_pos_nil
    · exact new_reg_pos.bind fun r hr => Preserves.ret (regs_pos_singleton hr)
  | BR_splitlong hi lo =>
    simp only [convert_builtin_res]
    exact Preserves.error

end CompCert.RTLgen

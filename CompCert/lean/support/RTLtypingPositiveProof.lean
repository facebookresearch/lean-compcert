-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.RTLtyping

/-! Lean-only proof support, no Rocq counterpart: positivity invariants (registers, nodes,
    blocks and identifiers are never `0`). `positive` is `Nat`, so the port proves what Rocq's
    `positive` gives for free. -/

/-! Positivity facts recovered from the executable RTL type checker.

CompCert's Coq type `positive` excludes zero. Lean's compatibility alias is `Nat`, so proofs that
update a `PTree` must recover this invariant from the checker, which rejects register zero
explicitly. -/

namespace CompCert.RTLtyping

open CompCert.RTL

private theorem bindOk {A B : Type} {result : Errors.res A} {next : A → Errors.res B} {value : B}
    (h : result.bind next = .OK value) :
    ∃ intermediate, result = .OK intermediate ∧ next intermediate = .OK value := by
  cases result with
  | Error => cases h
  | OK intermediate => exact ⟨intermediate, rfl, h⟩

theorem inferSetPositive {env next : S.typenv} {reg : Registers.reg} {ty : AST.typ}
    (h : S.set env reg ty = .OK next) : 0 < reg := by
  unfold S.set at h
  by_cases hz : reg = 0
  · simp [hz] at h
  · exact Nat.pos_of_ne_zero hz

theorem inferMoveDestPositive {env : S.typenv} {dest source : Registers.reg}
    {result : Bool × S.typenv}
    (h : S.move env dest source = .OK result) : 0 < dest := by
  unfold S.move at h
  by_cases hz : dest = 0 ∨ source = 0
  · simp [hz] at h
  · exact Nat.pos_of_ne_zero (fun heq => hz (Or.inl heq))

theorem typeBuiltinResPositive {env next : S.typenv} {result : AST.builtin_res Registers.reg}
    {ty : AST.typ} (h : type_builtin_res env result ty = .OK next)
    {reg : Registers.reg} (hdef : (match result with | .BR r => some r | _ => none) = some reg) :
    0 < reg := by
  cases result with
  | BR actual =>
      have heq : actual = reg := Option.some.inj hdef
      subst actual
      exact inferSetPositive h
  | BR_none => simp at hdef
  | BR_splitlong => simp at hdef

theorem typeInstrDefPositive {f : RTL.function} {env next : S.typenv}
    {instr : RTL.instruction} (htype : type_instr f env instr = .OK next)
    {reg : Registers.reg} (hdef : RTL.instr_defs instr = some reg) : 0 < reg := by
  cases instr with
  | Inop => simp [RTL.instr_defs] at hdef
  | Iop op args dest succ =>
      simp only [RTL.instr_defs, Option.some.injEq] at hdef
      subst dest
      simp only [type_instr] at htype
      obtain ⟨_, _, hrest⟩ := bindOk htype
      cases hmove : is_move op
      · simp only [hmove] at hrest
        obtain ⟨afterArgs, _, hset⟩ := bindOk hrest
        exact inferSetPositive hset
      · simp only [hmove, if_true] at hrest
        cases args with
        | nil => simp at hrest
        | cons source rest =>
            cases rest with
            | nil =>
                obtain ⟨result, hresult, _⟩ := bindOk hrest
                exact inferMoveDestPositive hresult
            | cons => simp at hrest
  | Iload chunk addr args dest succ =>
      simp only [RTL.instr_defs, Option.some.injEq] at hdef
      subst dest
      simp only [type_instr] at htype
      obtain ⟨_, _, hrest⟩ := bindOk htype
      obtain ⟨afterArgs, _, hset⟩ := bindOk hrest
      exact inferSetPositive hset
  | Istore => simp [RTL.instr_defs] at hdef
  | Icall sig fn args dest succ =>
      simp only [RTL.instr_defs, Option.some.injEq] at hdef
      subst dest
      simp only [type_instr] at htype
      obtain ⟨_, _, hrest⟩ := bindOk htype
      obtain ⟨afterRos, _, hrest⟩ := bindOk hrest
      obtain ⟨afterArgs, _, hset⟩ := bindOk hrest
      exact inferSetPositive hset
  | Itailcall => simp [RTL.instr_defs] at hdef
  | Ibuiltin ef args result succ =>
      cases result with
      | BR actual =>
          simp only [RTL.instr_defs, Option.some.injEq] at hdef
          subst actual
          simp only [type_instr] at htype
          obtain ⟨_, _, hrest⟩ := bindOk htype
          cases ef <;> simp only at hrest
          all_goals first
            | exact inferSetPositive hrest
            | (obtain ⟨afterArgs, _, hset⟩ := bindOk hrest
               exact inferSetPositive hset)
      | BR_none => simp [RTL.instr_defs] at hdef
      | BR_splitlong => simp [RTL.instr_defs] at hdef
  | Icond => simp [RTL.instr_defs] at hdef
  | Ijumptable => simp [RTL.instr_defs] at hdef
  | Ireturn => simp [RTL.instr_defs] at hdef

private theorem foldTypeCodeError (f : RTL.function)
    (entries : List (positive × RTL.instruction)) (message : Errors.errmsg) :
    entries.foldl (fun result entry => type_code_step f result entry.1 entry.2)
      (.Error message) = .Error message := by
  induction entries generalizing message with
  | nil => rfl
  | cons entry entries ih =>
      simp only [List.foldl_cons, type_code_step]
      exact ih message

private theorem foldTypeCodeInstrSucceeded (f : RTL.function)
    (entries : List (positive × RTL.instruction)) (env final : S.typenv)
    (hfold : entries.foldl
      (fun result entry => type_code_step f result entry.1 entry.2) (.OK env) = .OK final)
    {wanted : positive × RTL.instruction} (hmem : wanted ∈ entries) :
    ∃ before after, type_instr f before wanted.2 = .OK after := by
  induction entries generalizing env final with
  | nil => simp at hmem
  | cons entry entries ih =>
      simp only [List.foldl_cons] at hfold
      cases hstep : type_instr f env entry.2 with
      | Error message =>
          have hfirst : type_code_step f (.OK env) entry.1 entry.2 =
              .Error ([.MSG "At PC ", .POS entry.1, .MSG ": "] ++ message) := by
            simp [type_code_step, hstep]
          rw [hfirst] at hfold
          rw [foldTypeCodeError] at hfold
          cases hfold
      | OK next =>
          have hfirst : type_code_step f (.OK env) entry.1 entry.2 = .OK next := by
            simp [type_code_step, hstep]
          rw [hfirst] at hfold
          rcases List.mem_cons.mp hmem with hwanted | htail
          · subst wanted
            exact ⟨env, next, hstep⟩
          · exact ih next final hfold htail

theorem typeCodeInstrSucceeded {f : RTL.function} {env final : S.typenv}
    (hcode : type_code f env = .OK final) {pc : positive} {instr : RTL.instruction}
    (hget : f.fn_code.get pc = some instr) :
    ∃ before after, type_instr f before instr = .OK after := by
  apply foldTypeCodeInstrSucceeded f f.fn_code.elements env final
    (by rw [type_code_eq_foldl] at hcode; exact hcode)
    (wanted := (pc, instr))
  exact Maps.PTree.elements_correct f.fn_code pc instr hget

theorem typeFunctionDefPositive {f : RTL.function} {assignment : regenv}
    (htype : type_function f = .OK assignment) {pc : positive}
    {instr : RTL.instruction} (hget : f.fn_code.get pc = some instr)
    {reg : Registers.reg} (hdef : RTL.instr_defs instr = some reg) : 0 < reg := by
  unfold type_function at htype
  obtain ⟨env, hcode, _⟩ := bindOk htype
  obtain ⟨before, after, hinstr⟩ := typeCodeInstrSucceeded hcode hget
  exact typeInstrDefPositive hinstr hdef

theorem inferSetListPositive {env next : S.typenv} {regs : List Registers.reg} {types : List AST.typ}
    (hset : S.set_list env regs types = .OK next) :
    ∀ reg ∈ regs, 0 < reg := by
  induction regs generalizing env next types with
  | nil => simp
  | cons reg regs ih =>
      cases types with
      | nil => simp [S.set_list] at hset
      | cons ty types =>
          simp only [S.set_list] at hset
          obtain ⟨after, hfirst, hrest⟩ := bindOk hset
          intro wanted hmem
          rcases List.mem_cons.mp hmem with rfl | htail
          · exact inferSetPositive hfirst
          · exact ih hrest wanted htail

theorem typeFunctionParamPositive {f : RTL.function} {assignment : regenv}
    (htype : type_function f = .OK assignment) :
    ∀ reg ∈ f.fn_params, 0 < reg := by
  unfold type_function at htype
  obtain ⟨afterCode, _, hrest⟩ := bindOk htype
  obtain ⟨afterParams, hparams, _⟩ := bindOk hrest
  exact inferSetListPositive hparams

end CompCert.RTLtyping

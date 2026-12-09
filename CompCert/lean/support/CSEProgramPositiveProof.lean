import CompCert.backend.CSEproof
import CompCert.backend.Deadcodeproof
import CompCert.lean.support.RTLProgramPositiveProof

/-! Lean-only proof support (`CompCert/lean/support/`, CONVENTIONS §1). It has no Rocq counterpart:
positivity invariants (registers, nodes, blocks and identifiers are never `0`). `positive` is
represented by `Nat` (maintainer decision, CONVENTIONS P3), so the port must prove what Rocq's type
`positive` gives for free. -/

/-!
# Register-positivity preservation from CSE to dead-code elimination

The CSE simulation carries the stronger invariant that every register used or
produced by an RTL instruction is positive.  Dead-code elimination only needs
positive parameters and the (optional) register returned by `RTL.instrDefs`.
This module records the bridge and proves that CSE's transformation preserves
the latter invariant.
-/

namespace CompCert.CSE

open RTL

/-- An RTL register reported by `instrDefs` occurs among CSE's instruction
results. -/
theorem instrDefsMemResults {instr : RTL.instruction} {reg : Registers.reg}
    (hdefs : RTL.instr_defs instr = some reg) : reg ∈ instrResults instr := by
  cases instr with
  | Inop | Istore | Itailcall | Icond | Ijumptable | Ireturn =>
      simp [RTL.instr_defs] at hdefs
  | Iop | Iload | Icall =>
      simp [RTL.instr_defs, instrResults] at hdefs ⊢
      exact hdefs.symm
  | Ibuiltin ef args result succ =>
      cases result with
      | BR result =>
          simp [RTL.instr_defs, instrResults, AST.params_of_builtin_res,
            AST.params_of_builtin_res] at hdefs ⊢
          exact hdefs.symm
      | BR_none | BR_splitlong => simp [RTL.instr_defs] at hdefs

/-- CSE's function invariant implies the smaller invariant consumed by
dead-code elimination. -/
theorem functionPositiveToDeadcode {fn : RTL.function}
    (hpositive : FunctionPositive fn) : Deadcode.FunctionPositive fn := by
  constructor
  · exact hpositive.1
  · intro pc instr hcode reg hdefs
    exact hpositive.results hcode reg (instrDefsMemResults hdefs)

/-- Namespace bridge for an unchanged RTL program. -/
theorem programPositiveToDeadcode {program : RTL.program}
    (hpositive : ProgramPositive program) : Deadcode.ProgramPositive program := by
  intro block fd hfind
  have hfd := hpositive block fd hfind
  cases fd with
  | Internal fn => exact functionPositiveToDeadcode hfd
  | External ef => trivial

/-- CSE may change the operation and its operands, but never the destination
register of an instruction. -/
theorem instrDefsTransfInstr (definitions : defmap)
    (numbering : CSEdomain.numbering)
    (instr : RTL.instruction) :
    RTL.instr_defs (transf_instr definitions numbering instr) =
      RTL.instr_defs instr := by
  cases instr with
  | Inop | Itailcall | Ijumptable | Ireturn => rfl
  | Iop op args result succ =>
      simp only [transf_instr]
      split
      · rfl
      · generalize hvals : valnum_regs numbering args = numbered
        rcases numbered with ⟨numbering', values⟩
        simp only
        cases find_rhs numbering' (.Op op values)
        · generalize hreduce : reduce _ CombineOp.combine_op numbering'
              op args values = reduced
          rcases reduced with ⟨op', args'⟩
          rfl
        · rfl
  | Iload chunk addr args result succ =>
      simp only [transf_instr]
      generalize hvals : valnum_regs numbering args = numbered
      rcases numbered with ⟨numbering', values⟩
      simp only
      cases find_rhs numbering' (.Load chunk addr values .Ptop)
      · generalize hreduce : reduce _ CombineOp.combine_addr numbering'
            addr args values = reduced
        rcases reduced with ⟨addr', args'⟩
        rfl
      · rfl
  | Istore chunk addr args source succ =>
      simp only [transf_instr]
      generalize hvals : valnum_regs numbering args = numbered
      rcases numbered with ⟨numbering', values⟩
      generalize hreduce : reduce _ CombineOp.combine_addr numbering'
          addr args values = reduced
      rcases reduced with ⟨addr', args'⟩
      rfl
  | Icall sig callee args result succ =>
      simp only [transf_instr]
      cases hknown : is_known_runtime_function definitions callee with
      | none => rfl
      | some builtin =>
          simp only
          generalize hvals : valnum_builtin_args numbering (args.map .BA) = numbered
          rcases numbered with ⟨numbering', values⟩
          simp only
          cases find_rhs numbering' (.Builtin builtin values) <;> rfl
  | Ibuiltin ef args result succ =>
      cases ef <;> cases result <;> simp only [transf_instr]
      all_goals try rfl
      rename_i name sig result
      cases hlookup : Builtins.lookup_builtin_function name sig with
      | none => rfl
      | some builtin =>
          simp only
          generalize hvals : valnum_builtin_args numbering args = numbered
          rcases numbered with ⟨numbering', values⟩
          simp only
          cases find_rhs numbering' (.Builtin builtin values) <;> rfl
  | Icond cond args ifso ifnot =>
      simp only [transf_instr]
      generalize hvals : valnum_regs numbering args = numbered
      rcases numbered with ⟨numbering', values⟩
      cases CombineOp.combine_cond' cond values
      · generalize hreduce : reduce _ CombineOp.combine_cond numbering'
            cond args values = reduced
        rcases reduced with ⟨cond', args'⟩
        rfl
      · rfl

/-- A successful CSE function transformation preserves the register
positivity required by dead-code elimination. -/
theorem transfFunctionPositiveToDeadcode {definitions : defmap}
    {romem : ValueDomain.romem} {fn target : RTL.function}
    (htrans : transf_function definitions romem fn = .OK target)
    (hpositive : FunctionPositive fn) : Deadcode.FunctionPositive target := by
  obtain ⟨approxs, _hanalyze, rfl⟩ := RTLProgramPositive.cseTransfFunctionSuccess htrans
  constructor
  · exact hpositive.1
  · intro pc targetInstr htarget reg hdefs
    change (transf_code definitions approxs fn.fn_code).get pc =
      some targetInstr at htarget
    simp only [transf_code, Maps.PTree.gmap, Coqlib.option_map] at htarget
    cases hsource : fn.fn_code.get pc with
    | none => simp [hsource] at htarget
    | some sourceInstr =>
        simp only [hsource, Option.map_some] at htarget
        cases htarget
        rw [instrDefsTransfInstr] at hdefs
        exact hpositive.results hsource reg (instrDefsMemResults hdefs)

/-- Fundef-level form of `transfFunctionPositiveToDeadcode`. -/
theorem transfFundefPositiveToDeadcode {definitions : defmap}
    {romem : ValueDomain.romem} {fd target : RTL.fundef}
    (htrans : transf_fundef definitions romem fd = .OK target)
    (hpositive : FundefPositive fd) : Deadcode.FundefPositive target := by
  cases fd with
  | External ef =>
      simp only [transf_fundef, AST.transf_partial_fundef] at htrans
      cases htrans
      trivial
  | Internal fn =>
      simp only [transf_fundef, AST.transf_partial_fundef] at htrans
      cases ht : transf_function definitions romem fn with
      | Error message => rw [ht] at htrans; contradiction
      | OK targetFn =>
          rw [ht] at htrans
          cases htrans
          exact transfFunctionPositiveToDeadcode ht hpositive

/-- CSE preserves the positivity invariant consumed by dead-code elimination.
The premise deliberately uses CSE's stronger source invariant, while the
conclusion is stated in Deadcode's namespace for direct pass composition. -/
theorem transfProgramPositiveToDeadcode {program target : RTL.program}
    (htrans : transf_program program = .OK target)
    (hpositive : ProgramPositive program) : Deadcode.ProgramPositive target := by
  have hmatch := CSEproof.transf_program_match _ _ htrans
  intro block targetFd htarget
  have hrel := Globalenvs.Genv.find_def_match_2 hmatch block
  unfold Globalenvs.Genv.find_funct_ptr at htarget
  cases htdef : Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv target) block with
  | none => simp [htdef] at htarget
  | some targetGd =>
      rw [htdef] at htarget hrel
      cases targetGd with
      | Gvar targetVar => simp at htarget
      | Gfun targetFun =>
          simp at htarget
          subst targetFd
          cases hsd : Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv _) block with
          | none => rw [hsd] at hrel; cases hrel
          | some sourceGd =>
              rw [hsd] at hrel
              cases hrel with
              | option_rel_some _ _ hgd =>
                  cases hgd with
                  | match_globdef_fun _ hfunctions =>
                      apply transfFundefPositiveToDeadcode hfunctions
                      exact hpositive block _ (by
                        simp [Globalenvs.Genv.find_funct_ptr, hsd])

end CompCert.CSE

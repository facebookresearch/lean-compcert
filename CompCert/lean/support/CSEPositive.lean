import CompCert.backend.RTL

/-! Lean-only: register and stack-pointer positivity of RTL programs.

Rocq's registers and blocks are `positive`; the port represents them by `Nat`
(ADAPTATIONS A3), and `PTree.set 0` is a no-op. The correctness proofs of the
RTL optimisations (backend/CSEproof.lean, and through the pipeline's positivity
invariant the other RTL passes) carry these predicates as explicit premises
(CONVENTIONS §10 P3). They keep the previous port's names (namespace
`CompCert.CSE`). -/

namespace CompCert.CSE

open RTL

def RegsPositive (regs : List Registers.reg) : Prop := ∀ reg ∈ regs, 0 < reg

def instrResults : RTL.instruction → List Registers.reg
  | .Iop _ _ result _ | .Iload _ _ _ result _ | .Icall _ _ _ result _ => [result]
  | .Ibuiltin _ _ result _ => AST.params_of_builtin_res result
  | _ => []

def InstrPositive (instr : RTL.instruction) : Prop :=
  RegsPositive (RTL.instr_uses instr) ∧ RegsPositive (instrResults instr)

def FunctionPositive (fn : RTL.function) : Prop :=
  RegsPositive fn.fn_params ∧
    ∀ pc instr, fn.fn_code.get pc = some instr → InstrPositive instr

def StackPtrPositive (sp : Values.val) : Prop :=
  ∀ block ofs, sp = .Vptr block ofs → 0 < block

theorem FunctionPositive.uses {fn : RTL.function} (h : FunctionPositive fn)
    {pc : RTL.node} {instr : RTL.instruction}
    (hcode : fn.fn_code.get pc = some instr) : RegsPositive (RTL.instr_uses instr) :=
  (h.2 pc instr hcode).1

theorem FunctionPositive.results {fn : RTL.function} (h : FunctionPositive fn)
    {pc : RTL.node} {instr : RTL.instruction}
    (hcode : fn.fn_code.get pc = some instr) : RegsPositive (instrResults instr) :=
  (h.2 pc instr hcode).2

def FundefPositive : RTL.fundef → Prop
  | .Internal fn => FunctionPositive fn
  | .External _ => True

def ProgramPositive (program : RTL.program) : Prop :=
  ∀ block fd, Globalenvs.Genv.find_funct_ptr (Globalenvs.Genv.globalenv program) block = some fd →
    FundefPositive fd

theorem findFunctPositive {program : RTL.program} (hpositive : ProgramPositive program)
    {value : Values.val} {fd : RTL.fundef}
    (hfind : Globalenvs.Genv.find_funct (Globalenvs.Genv.globalenv program) value = some fd) :
    FundefPositive fd := by
  cases value with
  | Vptr block ofs =>
      by_cases hz : ofs = Ptrofs.zero
      · simp only [Globalenvs.Genv.find_funct, if_pos hz] at hfind
        exact hpositive block fd hfind
      · simp [Globalenvs.Genv.find_funct, hz] at hfind
  | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
      simp [Globalenvs.Genv.find_funct] at hfind

theorem findFunctionPositive {program : RTL.program} (hpositive : ProgramPositive program)
    {fn : Sum Registers.reg AST.ident} {regs : RTL.regset} {fd : RTL.fundef}
    (hfind : RTL.find_function (Globalenvs.Genv.globalenv program) fn regs = some fd) :
    FundefPositive fd := by
  cases fn with
  | inl reg => exact findFunctPositive hpositive hfind
  | inr id =>
      simp only [RTL.find_function] at hfind
      cases hs : Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv program) id with
      | none => simp [hs] at hfind
      | some block =>
          rw [hs] at hfind
          exact hpositive block fd hfind

def BuiltinArgRegsPositive (arg : AST.builtin_arg Registers.reg) : Prop :=
  ∀ reg, reg ∈ AST.params_of_builtin_arg arg → 0 < reg

def BuiltinArgsRegsPositive (args : List (AST.builtin_arg Registers.reg)) : Prop :=
  ∀ reg, reg ∈ AST.params_of_builtin_args args → 0 < reg

end CompCert.CSE

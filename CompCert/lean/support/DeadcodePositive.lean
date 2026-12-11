-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.RTL
import CompCert.common.Globalenvs

/-! Lean-only, no Rocq counterpart: register positivity of RTL functions for the dead-code
    elimination proof.

Rocq's registers are `positive`; the port represents them by `Nat` (ADAPTATIONS A3), and
`Regmap.set 0` is a no-op. `Deadcodeproof.step_simulation` is false at register `0` for an
arbitrary matching pair of states (ADAPTATIONS O1), so it carries the premise `StatePositive S1`
(CONVENTIONS §10 P3); `ProgramPositive` is read by the pipeline's positivity proofs
(`lean/support/CSEProgramPositiveProof`, `driver/Compiler`). -/

namespace CompCert.Deadcode

open CompCert.Maps RTL

/-- The registers defined by an RTL function and its parameters are positive. -/
def FunctionPositive (fn : RTL.function) : Prop :=
  (∀ reg ∈ fn.fn_params, 0 < reg) ∧
  ∀ pc instr, (fn.fn_code ! pc) = some instr →
    ∀ reg, RTL.instr_defs instr = some reg → 0 < reg

def FundefPositive : RTL.fundef → Prop
  | .Internal fn => FunctionPositive fn
  | .External _ => True

def ProgramPositive (program : RTL.program) : Prop :=
  ∀ block fd, Globalenvs.Genv.find_funct_ptr (Globalenvs.Genv.globalenv program) block = some fd →
    FundefPositive fd

/-- The functions of the call stack define positive registers. -/
def StackPositive (stack : List stackframe) : Prop :=
  ∀ frame ∈ stack, FunctionPositive (match frame with | .Stackframe _ f _ _ _ => f)

/-- The functions of a state and of its call stack define positive registers. -/
inductive StatePositive : state → Prop where
  | state {stack fn sp pc regs mem} :
      FunctionPositive fn → StackPositive stack →
      StatePositive (.State stack fn sp pc regs mem)
  | call {stack fd args mem} :
      FundefPositive fd → StackPositive stack →
      StatePositive (.Callstate stack fd args mem)
  | return {stack value mem} :
      StackPositive stack → StatePositive (.Returnstate stack value mem)

end CompCert.Deadcode

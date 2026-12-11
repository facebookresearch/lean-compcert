-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.X86_64OpLoad
import CompCert.lean.exec.X86_64OpDump
import CompCert.x86.Conventions1

namespace CompCert.X86_64.Tests


example : CompCert.Conventions1.return_value_needs_normalization .Xbool = false := rfl
example : CompCert.Conventions1.return_value_needs_normalization .Xint8signed = true := rfl
example : CompCert.Conventions1.parameter_needs_normalization .Xint8signed = false := rfl

example : Op.addressing_valid (.Aindexed (Wrd.max_signed 32)) = true := by native_decide
example : Op.addressing_valid (.Aindexed (Wrd.max_signed 32 + 1)) = false := by native_decide
example : Op.addressing_valid (.Aglobal 1 (Ptrofs.repr 16777215)) = true := by native_decide
example : Op.addressing_valid (.Aglobal 1 (Ptrofs.repr 16777216)) = false := by native_decide

example : Op.eval_condition (.Cmaskzero 3) [.Vint 4] default = some true := rfl
example : Op.eval_condition (.Cmasknotzero 3) [.Vint 4] default = some false := rfl

-- `Ocmp` is total at the operation level: an ill-typed comparison produces
-- `Vundef`, not failure of operation evaluation.
example {F V : Type} (ge : Globalenvs.Genv.t F V) (sp : Values.val) :
    Op.eval_operation ge sp (.Ocmp (.Ccomp .Ceq)) [] default = some .Vundef := rfl

private def operationParses (text : String) : Bool :=
  match Sexp.parse text with
  | .ok sexp => (X86_64OpLoad.decOperation sexp).isOk
  | .error _ => false

private def conditionParses (text : String) : Bool :=
  match Sexp.parse text with
  | .ok sexp => (X86_64OpLoad.decCondition sexp).isOk
  | .error _ => false

example : operationParses "(leal (global 39 0))" = true := by native_decide
example : operationParses "(shrxlimm 17)" = true := by native_decide
example : conditionParses "(compluimm ge 18446744073709551615)" = true := by native_decide

example : Dump.render (X86_64OpDump.operation (.Oleal (.Aglobal 39 0))) =
    "(leal (global 39 0))" := by native_decide
example : Dump.render (X86_64OpDump.operation (.Oshrxlimm (Wrd.repr 32 17))) =
    "(shrxlimm 17)" := by native_decide

end CompCert.X86_64.Tests

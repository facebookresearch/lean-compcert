-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Allocation
import Test.AllocationSpillAll

open CompCert

private def smokeFunction : RTL.function :=
  { fn_sig := AST.signature.mk' [] .Xint
    fn_params := []
    fn_stacksize := 0
    fn_code := (Maps.PTree.empty.set 1 (.Iop (.Ointconst (Wrd.repr 32 42)) [] 1 2)).set 2
      (.Ireturn (some 1))
    fn_entrypoint := 1 }

private def parameterFunction : RTL.function :=
  { fn_sig := AST.signature.mk' [.Xint, .Xint] .Xint
    fn_params := [1, 2]
    fn_stacksize := 0
    fn_code := (Maps.PTree.empty.set 1 (.Iop .Osub [1, 2] 3 2)).set 2
      (.Ireturn (some 3))
    fn_entrypoint := 1 }

private def callFunction : RTL.function :=
  let calleeSig := AST.signature.mk' [.Xint] .Xint
  { fn_sig := AST.signature.mk' [.Xint] .Xint
    fn_params := [1]
    fn_stacksize := 0
    fn_code := (Maps.PTree.empty.set 1 (.Icall calleeSig (.inr 99) [1] 2 2)).set 2
      (.Ireturn (some 2))
    fn_entrypoint := 1 }

/-! The validator of backend/Allocation.v (`transf_function`) accepts the spill-all allocations
(`Test/AllocationSpillAll.lean`) of the three functions above. -/

/-- info: "allocation-mirror-smoke-ok" -/
#guard_msgs in
#eval match Allocation.transf_function Allocation.regallocSpillAll smokeFunction with
  | .OK _ => "allocation-mirror-smoke-ok"
  | .Error message => s!"allocation-mirror-smoke-error: {repr message}"

/-- info: "allocation-mirror-params-smoke-ok" -/
#guard_msgs in
#eval match Allocation.transf_function Allocation.regallocSpillAll parameterFunction with
  | .OK _ => "allocation-mirror-params-smoke-ok"
  | .Error message => s!"allocation-mirror-params-smoke-error: {repr message}"

/-- info: "allocation-mirror-call-smoke-ok" -/
#guard_msgs in
#eval match Allocation.transf_function Allocation.regallocSpillAll callFunction with
  | .OK _ => "allocation-mirror-call-smoke-ok"
  | .Error message => s!"allocation-mirror-call-smoke-error: {repr message}"

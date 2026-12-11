-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Liveness

namespace CompCert.Tests.Liveness

open CompCert.RTL

private def code : RTL.code := Maps.PTree_Properties.of_list [
  (1, .Iop .Omove [1] 2 2),
  (2, .Ireturn (some 2)),
  (9, .Ireturn (some 9)) -- unreachable, but still analyzed by the all-node solver
]

private def fn : RTL.function := {
  fn_sig := { sig_args := [], sig_res := .Xvoid, sig_cc := AST.cc_default }
  fn_params := []
  fn_stacksize := 0
  fn_code := code
  fn_entrypoint := 1
}

private def assert (name : String) (condition : Bool) : IO Unit :=
  unless condition do throw <| IO.userError s!"Liveness test failed: {name}"

def runTests : IO Unit := do
  match Liveness.analyze fn with
  | none => throw <| IO.userError "Liveness solver exhausted its iteration bound"
  | some live =>
      assert "result r2 live after move" (Registers.Regset.mem 2 (live.get 1))
      assert "source r1 not live after move" (!(Registers.Regset.mem 1 (live.get 1)))
      assert "nothing live after return" (!(Registers.Regset.mem 2 (live.get 2)))
      let last := Liveness.last_uses fn
      assert "move source is a last use"
        (match last.get 1 with | some [1] => true | _ => false)
      assert "return operand is a last use"
        (match last.get 2 with | some [2] => true | _ => false)

#eval runTests

end CompCert.Tests.Liveness

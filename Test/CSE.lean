-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.CSE

namespace CompCert.Tests.CSE

open CompCert.RTL

private def code : RTL.code := Maps.PTree_Properties.of_list [
  (1, .Iop .Omul [1, 2] 3 2),
  (2, .Iop .Omul [1, 2] 4 3),
  (3, .Ireturn (some 4))
]

private def fn : RTL.function := {
  fn_sig := { sig_args := [.Xint, .Xint], sig_res := .Xint, sig_cc := AST.cc_default }
  fn_params := [1, 2]
  fn_stacksize := 0
  fn_code := code
  fn_entrypoint := 1
}

private def isMoveFrom (source dest succ : Registers.reg) : Option instruction → Bool
  | some (.Iop .Omove [actual] actualDest actualSucc) =>
      actual == source && actualDest == dest && actualSucc == succ
  | _ => false

private def assert (name : String) (condition : Bool) : IO Unit :=
  unless condition do throw <| IO.userError s!"CSE test failed: {name}"

def runTests : IO Unit := do
  match CompCert.CSE.transf_function Maps.PTree.empty Maps.PTree.empty fn with
  | .Error _ => throw <| IO.userError "CSE analysis exhausted its iteration bound"
  | .OK transformed =>
      assert "duplicate multiplication becomes a move"
        (isMoveFrom 3 4 3 (transformed.fn_code.get 2))
      assert "first multiplication is retained"
        (match transformed.fn_code.get 1 with
         | some (.Iop .Omul [1, 2] 3 2) => true
         | _ => false)

#eval runTests

end CompCert.Tests.CSE

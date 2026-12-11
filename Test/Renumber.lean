-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Renumberproof

namespace CompCert.Tests.Renumber

open CompCert.RTL

private def diamond : Postorder.graph := Maps.PTree_Properties.of_list [
  (1, [3, 2]),
  (2, [4]),
  (3, [4]),
  (4, []),
  (5, [5]) -- unreachable self-loop
]

private def diamondNumbers := Postorder.postorder diamond 1

private def linearCode : code := Maps.PTree_Properties.of_list [
  (10, .Inop 20),
  (20, .Ireturn none),
  (99, .Inop 99) -- unreachable
]

private def linearFunction : RTL.function := {
  fn_sig := { sig_args := [], sig_res := .Xvoid, sig_cc := AST.cc_default }
  fn_params := []
  fn_stacksize := 0
  fn_code := linearCode
  fn_entrypoint := 10
}

private def renumbered := CompCert.Renumber.transf_function linearFunction

private def isReturn : Option instruction → Bool
  | some (.Ireturn none) => true
  | _ => false

private def isInopTo (expected : node) : Option instruction → Bool
  | some (.Inop actual) => actual == expected
  | _ => false

private def assert (name : String) (condition : Bool) : IO Unit :=
  unless condition do throw <| IO.userError s!"Renumber test failed: {name}"

/-- Executable unit test: diamond DFS order, successor sorting, successor
rewriting, and unreachable-node elimination. -/
def runTests : IO Unit := do
  assert "diamond: node 4 first" (diamondNumbers.get 4 == some 1)
  assert "diamond: node 2 second" (diamondNumbers.get 2 == some 2)
  assert "diamond: node 3 third" (diamondNumbers.get 3 == some 3)
  assert "diamond: root last" (diamondNumbers.get 1 == some 4)
  assert "diamond: unreachable omitted" (diamondNumbers.get 5 == none)
  assert "renumbered entry" (renumbered.fn_entrypoint == 2)
  assert "renumbered return" (isReturn (renumbered.fn_code.get 1))
  assert "renumbered edge" (isInopTo 1 (renumbered.fn_code.get 2))
  assert "dead CFG node removed" (renumbered.fn_code.get 99 |>.isNone)

#eval runTests

end CompCert.Tests.Renumber

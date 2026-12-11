-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Kildall

namespace CompCert.Tests.Kildall

open CompCert.Lattice CompCert.Kildall

/-! Rocq's forward solver `Dataflow_Solver(LBoolean)(NodeSetForward)` (backend/Kildall) on a
three-node chain: reachability from node 1, as Linearize's `reachable_aux`. -/

private abbrev L := LBoolean.instSEMILATTICE_WITH_TOP.toSEMILATTICE

private def graph : Maps.PTree (List positive) := Maps.PTree_Properties.of_list [
  (1, [2]), (2, [3]), (3, []), (5, [3])
]

private def result : Option (Maps.PMap Bool) :=
  Dataflow_Solver.fixpoint L NodeSetForward.instNODE_SET graph id (fun _ before => before) 1 true

/-! Rocq's backward solver `Backward_Dataflow_Solver(LBoolean)(NodeSetBackward)`: the nodes from
which node 3 is reachable. -/

private def backward : Option (Maps.PMap Bool) :=
  Backward_Dataflow_Solver.fixpoint L NodeSetBackward.instNODE_SET graph id
    (fun pc after => after || pc == 3)

private def assert (name : String) (condition : Bool) : IO Unit :=
  unless condition do throw <| IO.userError s!"Kildall test failed: {name}"

def runTests : IO Unit := do
  match result with
  | none => throw <| IO.userError "Kildall forward solver failed"
  | some values =>
      assert "entry" (values.get 1)
      assert "first edge" (values.get 2)
      assert "second edge" (values.get 3)
      assert "unreachable node" (!(values.get 5))
  match backward with
  | none => throw <| IO.userError "Kildall backward solver failed"
  | some values =>
      assert "backward 1" (values.get 1)
      assert "backward 2" (values.get 2)
      assert "backward 5" (values.get 5)

#eval runTests

end CompCert.Tests.Kildall

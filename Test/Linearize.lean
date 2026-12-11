-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Linearizeproof

open CompCert

private def smokeFunction : LTL.function :=
  { fn_sig := AST.signature.mk' [] .Xint
    fn_stacksize := 0
    fn_code := (Maps.PTree.empty.set 1 [.Lop (.Ointconst (Wrd.repr 32 42)) [] .AX,
      .Lbranch 2]).set 2 [.Lreturn]
    fn_entrypoint := 1 }

#eval match Linearize.transf_function Linearize.enumerateHeuristic smokeFunction with
  | .OK fn => s!"linearize-smoke-ok:{fn.fn_code.length}"
  | .Error message => s!"linearize-smoke-error:{repr message}"

private def branchFunction : LTL.function :=
  { fn_sig := AST.signature.mk' [] .Xint
    fn_stacksize := 0
    fn_code := Maps.PTree.set 3 [LTL.instruction.Lreturn]
      (Maps.PTree.set 2 [LTL.instruction.Lbranch 3]
        (Maps.PTree.set 1 [LTL.instruction.Lcond (.Ccomp .Ceq) [.AX, .AX] 2 3]
          Maps.PTree.empty))
    fn_entrypoint := 1 }

#eval match Linearize.transf_function Linearize.enumerateHeuristic branchFunction with
  | .OK fn => s!"linearize-branch-smoke-ok:{fn.fn_code.length}"
  | .Error message => s!"linearize-branch-smoke-error:{repr message}"

/-! Dead blocks (left by Tunneling) are not laid out, as in CompCert. -/

private def deadBlockFunction : LTL.function :=
  { fn_sig := AST.signature.mk' [] .Xint
    fn_stacksize := 0
    fn_code := Maps.PTree.set 3 [LTL.instruction.Lbranch 1]
      (Maps.PTree.set 2 [LTL.instruction.Lreturn]
        (Maps.PTree.set 1 [LTL.instruction.Lbranch 2] Maps.PTree.empty))
    fn_entrypoint := 1 }

-- Node 3 is unreachable: the heuristic omits it and the validator accepts.
#guard Linearize.enumerateHeuristic deadBlockFunction (Maps.PMap.init true) == [1, 2]
#guard (Maps.PMap.get 3 (Linearize.reachable deadBlockFunction)) == false
#guard match Linearize.transf_function Linearize.enumerateHeuristic deadBlockFunction with
  | .OK fn => fn.fn_code.length == 3  -- Llabel 1, Llabel 2, Lreturn: no code for node 3
  | .Error _ => false
-- An enumeration that misses a reachable node is rejected.
#guard (Linearize.enumerate (fun _ _ => [1, 3]) deadBlockFunction) matches .Error _
-- An enumeration that misses the entry point is rejected.
#guard (Linearize.enumerate (fun _ _ => [2]) deadBlockFunction) matches .Error _
-- An enumeration with a duplicate is rejected.
#guard (Linearize.enumerate (fun _ _ => [1, 2, 1]) deadBlockFunction) matches .Error _
-- Enumerating every node (dead ones included) stays valid.
#guard (Linearize.enumerate (fun _ _ => [3, 1, 2]) deadBlockFunction) matches .OK _

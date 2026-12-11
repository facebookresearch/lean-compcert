-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.CSEproof
import CompCert.backend.Inliningspec
import CompCert.backend.Unusedglobproof

/-! Lean-only proof support, no Rocq counterpart: positivity invariants (registers, nodes,
    blocks and identifiers are never `0`). `positive` is `Nat`, so the port proves what Rocq's
    `positive` gives for free. -/

/-!
# Positivity of functions selected for inlining

The inliner records internal functions in a `funenv`; `Inliningspec.fenv_compat` connects each
entry to the source program's definition map. This lemma transports the source program's register
positivity invariant to a function recovered from that environment.
-/

namespace CompCert.Inlining

theorem fenvFunctionPositive {p : RTL.program} {fenv : funenv}
    (hp : CSE.ProgramPositive p) (hc : Inliningspec.fenv_compat p fenv)
    {id : AST.ident} {fn : RTL.function} (hget : fenv.get id = some fn) :
    CSE.FunctionPositive fn := by
  have hdefmap : (AST.prog_defmap p).get id = some (.Gfun (.Internal fn)) :=
    hc id fn hget
  obtain ⟨block, _hsymbol, hdef⟩ :=
    (Globalenvs.Genv.find_def_symbol p id (.Gfun (.Internal fn))).mp hdefmap
  exact hp block (.Internal fn) (by
    simp [Globalenvs.Genv.find_funct_ptr, hdef])

end CompCert.Inlining

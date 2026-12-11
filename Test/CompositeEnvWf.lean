-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.CompositeEnvWf

/-! Evaluation test (moved from `CompCert/lean/support/CompositeEnvWfWitness.lean` by the final
review, B9/L10): kernel-evaluation checks of the composite builder `Ctypes.build_composite_env` and of
the decision procedure `CompositeEnv.wfCheck` (`lean/exec/CompositeEnvWf`) on real composite
definitions. It was a satisfiability witness for the port's former `CompositeEnv.Wf` hypothesis;
since decision M5 (Rocq's proof fields of `composite` restored) no theorem takes that hypothesis and
`CompositeEnv.Wf.of_env` proves it for every environment. -/

/-!
# Evaluation checks of the composite builder

Concrete environments, built and checked in the kernel (`decide +kernel`):

* `structsProgram_compEnv_wf`: the composite definitions of the corpus program
  `tests/c/structs.c` (a `struct point { int x; int y; }` and a
  `union u { int i; char c[4]; }`), transcribed verbatim from the Csyntax
  export (`tools/csyntax2sexp-x86 -fall`, identifiers included);
* `paddedStruct_compEnv_wf` and `paddedTypes_layout`: a struct with padding and a nested struct and
  array member (`struct inner { char c; double d; }` and
  `struct outer { char tag; struct inner in; short s[3]; }`, size 32,
  alignment 8 for `outer`).
-/

namespace CompCert.Tests.CompositeEnvWf

open CompCert.CompositeEnv

/-- Build the composite environment and check it. -/
def buildAndCheck (defs : List Ctypes.composite_definition) : Bool :=
  match Ctypes.build_composite_env defs with
  | .OK env => wfCheck env
  | .Error _ => false

theorem buildAndCheck_sound {defs : List Ctypes.composite_definition}
    (h : buildAndCheck defs = true) :
    ∃ env, Ctypes.build_composite_env defs = .OK env ∧ env.Wf := by
  unfold buildAndCheck at h
  cases hb : Ctypes.build_composite_env defs with
  | Error e => simp [hb] at h
  | OK env => exact ⟨env, rfl, Wf.of_wfCheck (by simpa [hb] using h)⟩

private def int32 : Ctypes.type := .Tint .I32 .Signed Ctypes.noattr

/-- The `types` of `tests/c/structs.c`, as exported by `csyntax2sexp-x86`. -/
def structsTypes : List Ctypes.composite_definition :=
  [ .Composite 1 .Struct [.Member_plain 2 int32, .Member_plain 3 int32] Ctypes.noattr,
    .Composite 4 .Union
      [.Member_plain 5 int32,
       .Member_plain 6 (.Tarray (.Tint .I8 .Signed Ctypes.noattr) 4 Ctypes.noattr)] Ctypes.noattr ]

theorem structsTypes_check : buildAndCheck structsTypes = true := by decide +kernel

/-- The composite environment of `tests/c/structs.c` exists and is `Wf`,
checked by evaluation (independently of the general
`buildCompositeEnv_wf`). -/
theorem structsProgram_compEnv_wf :
    ∃ env, Ctypes.build_composite_env structsTypes = .OK env ∧ env.Wf :=
  buildAndCheck_sound structsTypes_check

/-- `struct inner { char c; double d; }` (id 1) and
`struct outer { char tag; struct inner in; short s[3]; }` (id 4). -/
def paddedTypes : List Ctypes.composite_definition :=
  [ .Composite 1 .Struct
      [.Member_plain 2 (.Tint .I8 .Signed Ctypes.noattr), .Member_plain 3 (.Tfloat .F64 Ctypes.noattr)]
      Ctypes.noattr,
    .Composite 4 .Struct
      [.Member_plain 5 (.Tint .I8 .Signed Ctypes.noattr), .Member_plain 6 (.Tstruct 1 Ctypes.noattr),
       .Member_plain 7 (.Tarray (.Tint .I16 .Signed Ctypes.noattr) 3 Ctypes.noattr)] Ctypes.noattr ]

theorem paddedTypes_layout :
    (match Ctypes.build_composite_env paddedTypes with
     | .OK env => (env.get 4).map fun co => (co.co_sizeof, co.co_alignof)
     | .Error _ => none) = some (32, 8) := by decide +kernel

theorem paddedStruct_compEnv_wf :
    ∃ env, Ctypes.build_composite_env paddedTypes = .OK env ∧ env.Wf :=
  buildAndCheck_sound (by decide +kernel)

/-! Since decision M5 (the proof fields of `Ctypes.composite` are restored), an
ill-formed composite (block-copy alignment not `1`, `2`, `4` or `8`, size not a
multiple of it, negative size) can no longer be built, so the former
`wfCheck_rejects_*` examples are gone; `CompositeEnv.Wf.of_env` proves `Wf` for
every environment. -/

end CompCert.Tests.CompositeEnvWf

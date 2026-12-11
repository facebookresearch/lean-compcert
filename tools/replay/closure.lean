-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import Lean

/-!
# Modules to replay: the import closure read from the .olean headers (helper of `tools/replay-kernel.sh`)

Prints one line per module of the import closure of the roots (default: `CompCert`, `Main` (the
`interp` executable), `X86C` (the `x86c` executable)), **as recorded in the .olean headers** (what
the kernel replay and every checker actually load): `<module> <mode>`, mode `exact` for a module
with submodules among the oleans of the search path (`leanchecker M` would replay every module
below `M` too; `tools/replay/module.lean` replays `M` alone), `leanchecker` otherwise.  The
toolchain's modules are excluded by **path** (their .olean lies in the toolchain's `lib/lean`), not
by name, so a forged header importing a module named `Lean.Foo` from the project's build directory
is listed and replayed.  `tools/replay-kernel.sh` compares this closure with the one computed from
the sources (`tools/replay/closure.py`) and fails if they differ (a header importing a module
without source, a source import missing from the headers).

Usage: `lake env lean --run tools/replay/closure.lean [ROOT ...]`.
Copied from the verifier's `tests/replay_closure.lean` (only the default roots differ).
-/

open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let sysroot ← findSysroot
  initSearchPath sysroot
  let toolLib := (← IO.FS.realPath (sysroot / "lib" / "lean")).toString
  let sp ← searchPathRef.get
  let mut seen : NameSet := {}
  let mut out : Array String := #[]
  let mut todo : Array Name :=
    if args.isEmpty then #[`CompCert, `Main, `X86C] else args.toArray.map (·.toName)
  while h : todo.size > 0 do
    let m := todo.back
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    let f ← findOLean m
    let fs := (← IO.FS.realPath f).toString
    if fs.startsWith toolLib then continue
    let (md, _) ← readModuleData f
    for i in md.imports do todo := todo.push i.module
    -- a module with submodules: a directory named after it next to an .olean of the search path
    let rel := System.mkFilePath (m.components.map toString)
    let mut exact := false
    for d in sp do
      if ← (d / rel).isDir then exact := true
    out := out.push s!"{m} {if exact then "exact" else "leanchecker"}"
  for l in out.qsort (· < ·) do IO.println l
  return 0

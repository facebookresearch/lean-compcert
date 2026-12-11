-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import Lean

/-!
# Kernel replay of exactly one module (helper of `tools/replay-kernel.sh`)

`leanchecker M` treats `M` as a module-name *prefix*: it replays `M` **and every module below it**
in one process (for the root module `CompCert`, the whole library at once).  This script replays
exactly the modules given on the command line, one after the other, with the same procedure as
`leanchecker` (`replayFromImports` of the toolchain's `src/lean/LeanChecker.lean` (v4.33.1),
copied): the declarations of the module's .olean (all parts) are re-added through the kernel to the
environment of its imports.

Usage: `lake env lean --run tools/replay/module.lean M ...` (exit code 1 on the first failure).
Not built by Lake (outside the `CompCert`/`Test` libraries); used by `tools/replay-kernel.sh`.
Copied from the verifier's `tests/replay_module.lean`.
-/
open Lean

unsafe def replayOne (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  let env' ← env.replay newConstants
  IO.println s!"replayed {module}: {newConstants.size} constants"
  env'.freeRegions

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  for a in args do
    try replayOne a.toName
    catch e =>
      IO.eprintln s!"replay/module.lean: kernel replay of {a} failed: {e}"
      return 1
  return 0

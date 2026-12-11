-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.Dump

/-!
Round-trip checker: `lake env lean --run tools/roundtrip.lean <file.sexp>...`

For each exported program, parse it, decode it into a `CsyntaxProgram`, encode
it back, and require the two s-expressions to be structurally equal.  This is
how the loader is tested over C code that the interpreter cannot run (no
`main`), such as library-only C files.
-/

open CompCert

def main (argv : List String) : IO UInt32 := do
  let mut ok := 0
  let mut bad := 0
  for path in argv do
    let text ← IO.FS.readFile path
    match Dump.roundTrip text with
    | .ok _ =>
        ok := ok + 1
        IO.println s!"ok   {path}"
    | .error msg =>
        bad := bad + 1
        IO.println s!"FAIL {path}: {msg}"
  IO.println "----"
  IO.println s!"{ok} round-tripped, {bad} failed"
  return if bad == 0 then 0 else 1

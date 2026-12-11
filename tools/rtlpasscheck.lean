-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.RTLDump

/-!
Round-trip smoke checker for reference RTL snapshots produced after backend
passes.  Every file must decode as the common RTL AST and re-encode byte for
byte in the canonical S-expression format.
-/

open CompCert

def main (argv : List String) : IO UInt32 := do
  if argv.isEmpty then
    IO.eprintln "rtlpasscheck: pass at least one RTL .sexp file"
    return 2
  for path in argv do
    let text ← IO.FS.readFile path
    match RTLDump.roundTrip text with
    | .ok _ => pure ()
    | .error message =>
        IO.eprintln s!"{path}: RTL round trip failed: {message}"
        return 1
  IO.println s!"{argv.length} RTL snapshots decoded and round-tripped"
  return 0

-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.RTLgen
import CompCert.lean.exec.CminorSelLoad
import CompCert.lean.exec.RTLDump

/-!
Smoke checker for the executable CminorSel-to-RTL pass.  Each pair of input
files is a CompCert-exported CminorSel program followed by its RTL oracle.
This deliberately bypasses Selection so RTLgen can be checked independently.
-/

open CompCert

private def showErrmsg (message : Errors.errmsg) : String :=
  String.join (message.map (fun
    | .MSG text => text
    | .CTX id => toString id
    | .POS id => toString id))

private def check (sourcePath oraclePath : String) : IO (Except String Unit) := do
  let sourceText ← IO.FS.readFile sourcePath
  let oracleText ← IO.FS.readFile oraclePath
  let source ← match CminorSelLoad.loadString sourceText with
    | .ok source => pure source
    | .error message => return .error s!"CminorSel reader: {message}"
  let oracle ← match RTLLoad.loadString oracleText with
    | .ok oracle => pure oracle
    | .error message => return .error s!"RTL reader: {message}"
  let actual ← match RTLgen.transl_program RTLgen.more_likely source with
    | .OK actual => pure actual
    | .Error message => return .error s!"RTLgen: {showErrmsg message}"
  let expectedText := Dump.render (RTLDump.program oracle)
  let actualText := Dump.render (RTLDump.program actual)
  if expectedText == actualText then return .ok ()
  return .error (Dump.firstDifference expectedText actualText)

partial def pairs : List String → List (String × String)
  | source :: oracle :: rest => (source, oracle) :: pairs rest
  | _ => []

def main (argv : List String) : IO UInt32 := do
  if argv.isEmpty || argv.length % 2 != 0 then
    IO.eprintln "rtlgencheck: arguments must be nonempty CminorSel/RTL pairs"
    return 2
  let mut failures := 0
  for (source, oracle) in pairs argv do
    match ← check source oracle with
    | .ok _ => IO.println s!"ok   {source}"
    | .error message =>
        failures := failures + 1
        IO.println s!"FAIL {source}: {message}"
  return if failures == 0 then 0 else 1

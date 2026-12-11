-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.CminorDump
import CompCert.lean.exec.CminorSelDump
import CompCert.backend.Selection

/-!
Strict differential checker for the x86-64 Selection pass.

Each argument pair is a Cminor program followed by the CminorSel program
produced by the CompCert 3.17 x86-64 oracle.  There is deliberately no
fallback: a reader error, rejected translation, or AST difference fails.
-/

open CompCert

def showErrmsg (message : Errors.errmsg) : String :=
  String.join (message.map (fun
    | .MSG text => text
    | .CTX id => toString id
    | .POS id => toString id))

def pairs : List String → Option (List (String × String))
  | [] => some []
  | source :: oracle :: rest => (pairs rest).map ((source, oracle) :: ·)
  | _ => none

def main (argv : List String) : IO UInt32 := do
  let some inputs := pairs argv | do
    IO.eprintln "x86selectioncheck: expected nonempty Cminor/CminorSel pairs"
    return 2
  if inputs.isEmpty then
    IO.eprintln "x86selectioncheck: expected nonempty Cminor/CminorSel pairs"
    return 2
  let mut passed := 0
  let mut failed := 0
  for (sourcePath, oraclePath) in inputs do
    let sourceText ← IO.FS.readFile sourcePath
    let oracleText ← IO.FS.readFile oraclePath
    match CminorLoad.loadString sourceText, CminorSelLoad.loadString oracleText with
    | .error message, _ =>
        IO.eprintln s!"FAIL {sourcePath}: Cminor reader: {message}"
        failed := failed + 1
    | _, .error message =>
        IO.eprintln s!"FAIL {oraclePath}: CminorSel reader: {message}"
        failed := failed + 1
    | .ok source, .ok oracle =>
        match Selection.sel_program Selection.compile_switch Selection.if_conversion_heuristic
            source with
        | .Error message =>
            IO.eprintln s!"FAIL {sourcePath}: Selection: {showErrmsg message}"
            failed := failed + 1
        | .OK actual =>
            let expectedText := Dump.render (CminorSelDump.program oracle)
            let actualText := Dump.render (CminorSelDump.program actual)
            if expectedText == actualText then
              passed := passed + 1
            else
              IO.eprintln s!"FAIL {sourcePath}: {Dump.firstDifference expectedText actualText}"
              failed := failed + 1
  IO.println s!"{passed} x86-64 Selection AST comparisons, {failed} failed"
  return if failed == 0 then 0 else 1

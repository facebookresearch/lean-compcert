-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Unusedglob
import CompCert.lean.exec.RTLLoad
import CompCert.lean.exec.RTLDump

open CompCert

def main (argv : List String) : IO UInt32 := do
  match argv with
  | [inputPath, oraclePath] =>
      let inputText ← IO.FS.readFile inputPath
      let oracleText ← IO.FS.readFile oraclePath
      match RTLLoad.loadString inputText, RTLLoad.loadString oracleText with
      | .error message, _ | _, .error message =>
          IO.eprintln s!"RTL decode failed: {message}"
          return 1
      | .ok input, .ok oracle =>
          match Unusedglob.transform_program input with
          | .Error message =>
              IO.eprintln s!"Unusedglob failed: {repr message}"
              return 1
          | .OK actual =>
              let expectedText := Dump.render (RTLDump.program oracle)
              let actualText := Dump.render (RTLDump.program actual)
              if expectedText == actualText then
                IO.println "Unusedglob AST matches CompCert"
                return 0
              else
                IO.eprintln (Dump.firstDifference expectedText actualText)
                return 1
  | _ =>
      IO.eprintln "usage: rtlunusedglobcheck INPUT-DEADCODE.sexp ORACLE-UNUSEDGLOB.sexp"
      return 2

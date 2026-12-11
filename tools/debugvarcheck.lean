-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Debugvar
import CompCert.lean.exec.LinearLoad
import CompCert.lean.exec.LinearDump

open CompCert

def main (argv : List String) : IO UInt32 := do
  match argv with
  | [inputPath, oraclePath] =>
      let inputText ← IO.FS.readFile inputPath
      let oracleText ← IO.FS.readFile oraclePath
      match LinearLoad.loadString inputText, LinearLoad.loadString oracleText with
      | .error message, _ | _, .error message =>
          IO.eprintln s!"Linear decode failed: {message}"
          return 1
      | .ok input, .ok oracle =>
          match Debugvar.transf_program input with
          | .Error message =>
              IO.eprintln s!"Debugvar failed: {repr message}"
              return 1
          | .OK actual =>
              let expectedText := Dump.render (LinearDump.program oracle)
              let actualText := Dump.render (LinearDump.program actual)
              if expectedText == actualText then
                IO.println "Debugvar AST matches CompCert"
                return 0
              else
                IO.eprintln (Dump.firstDifference expectedText actualText)
                return 1
  | _ =>
      IO.eprintln "usage: debugvarcheck INPUT-CLEANUP.sexp ORACLE-DEBUGVAR.sexp"
      return 2

-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.CleanupLabels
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
          let actual := CleanupLabels.transf_program input
          let expectedText := Dump.render (LinearDump.program oracle)
          let actualText := Dump.render (LinearDump.program actual)
          if expectedText == actualText then
            IO.println "CleanupLabels AST matches CompCert"
            return 0
          else
            IO.eprintln (Dump.firstDifference expectedText actualText)
            return 1
  | _ =>
      IO.eprintln "usage: cleanuplabelscheck INPUT-LINEAR.sexp ORACLE-CLEANUP.sexp"
      return 2

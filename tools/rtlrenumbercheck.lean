-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Renumber
import CompCert.lean.exec.RTLLoad
import CompCert.lean.exec.RTLDump

/-! Differential checker for CompCert's first RTL Renumber pass. -/

open CompCert

private def checkPairs : List String → IO (Except String Nat)
  | [] => return .ok 0
  | inputPath :: oraclePath :: rest => do
      let inputText ← IO.FS.readFile inputPath
      let oracleText ← IO.FS.readFile oraclePath
      match RTLLoad.loadString inputText, RTLLoad.loadString oracleText with
      | .error message, _ | _, .error message =>
          return .error s!"RTL decode failed: {message}"
      | .ok input, .ok oracle =>
          let actual := Renumber.transf_program input
          let expectedText := Dump.render (RTLDump.program oracle)
          let actualText := Dump.render (RTLDump.program actual)
          if expectedText == actualText then
            match ← checkPairs rest with
            | .ok count => return .ok (count + 1)
            | .error message => return .error message
          else
            return .error s!"{inputPath}: {Dump.firstDifference expectedText actualText}"
  | _ => return .error "expected INPUT-RTL/ORACLE-RENUMBER path pairs"

def main (argv : List String) : IO UInt32 := do
  if argv.isEmpty then
    IO.eprintln "usage: rtlrenumbercheck INPUT-RTL.sexp ORACLE-RENUMBER.sexp [...]"
    return 2
  match ← checkPairs argv with
  | .ok count =>
      IO.println s!"{count} Renumber RTL AST snapshots match CompCert byte for byte"
      return 0
  | .error message =>
      IO.eprintln message
      return 2

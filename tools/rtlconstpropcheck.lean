-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Constprop
import CompCert.lean.exec.RTLLoad
import CompCert.lean.exec.RTLDump

/-! Differential checker for CompCert's RTL constant-propagation pass. -/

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
          let actual := Constprop.transf_program input
          let expectedText := Dump.render (RTLDump.program oracle)
          let actualText := Dump.render (RTLDump.program actual)
          if expectedText == actualText then
            match ← checkPairs rest with
            | .ok count => return .ok (count + 1)
            | .error message => return .error message
          else
            return .error s!"{inputPath}: {Dump.firstDifference expectedText actualText}"
  | _ => return .error "expected INPUT-RTL/ORACLE-CONSTPROP path pairs"

def main (argv : List String) : IO UInt32 := do
  if argv.isEmpty then
    IO.eprintln "usage: rtlconstpropcheck INPUT-RTL.sexp ORACLE-CONSTPROP.sexp [...]"
    return 2
  match ← checkPairs argv with
  | .ok count =>
      IO.println s!"{count} Constprop RTL AST snapshots match CompCert byte for byte"
      return 0
  | .error message =>
      IO.eprintln message
      return 2

-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Linearize
import CompCert.lean.exec.LTLLoad
import CompCert.lean.exec.LTLDump
import CompCert.lean.exec.LinearLoad
import CompCert.lean.exec.LinearDump

open CompCert

private def showErrmsg (message : Errors.errmsg) : String :=
  String.join (message.map (fun
    | .MSG text => text
    | .CTX id => toString id
    | .POS id => toString id))

def main (argv : List String) : IO UInt32 := do
  match argv with
  | [inputPath, oraclePath] =>
      let inputText ← IO.FS.readFile inputPath
      let oracleText ← IO.FS.readFile oraclePath
      match LTLDump.roundTrip inputText with
      | .error message =>
          IO.eprintln s!"LTL codec round-trip failed: {message}"
          return 1
      | .ok () => pure ()
      match LTLLoad.loadString inputText, LinearLoad.loadString oracleText with
      | .error message, _ | _, .error message =>
          IO.eprintln s!"Linearize oracle decode failed: {message}"
          return 1
      | .ok input, .ok oracle =>
          match Linearize.transf_program Linearize.enumerateHeuristic input with
          | .Error message =>
              IO.eprintln s!"Lean Linearize rejected the oracle input: {showErrmsg message}"
              return 1
          | .OK actual =>
              let expectedText := Dump.render (LinearDump.program oracle)
              let actualText := Dump.render (LinearDump.program actual)
              if expectedText == actualText then
                IO.println "Linearize AST matches CompCert"
                return 0
              else
                IO.eprintln (Dump.firstDifference expectedText actualText)
                return 1
  | _ =>
      IO.eprintln "usage: linearizecheck INPUT-LTL.sexp ORACLE-LINEAR.sexp"
      return 2

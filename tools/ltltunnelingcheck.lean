-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Tunneling
import CompCert.lean.exec.LTLLoad
import CompCert.lean.exec.LTLDump

open CompCert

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
      match LTLLoad.loadString inputText, LTLLoad.loadString oracleText with
      | .error message, _ | _, .error message =>
          IO.eprintln s!"Tunneling oracle decode failed: {message}"
          return 1
      | .ok input, .ok oracle =>
          let actual := Tunneling.tunnel_program input
          let expectedText := Dump.render (LTLDump.program oracle)
          let actualText := Dump.render (LTLDump.program actual)
          if expectedText == actualText then
            return 0
          else
            IO.eprintln (Dump.firstDifference expectedText actualText)
            return 1
  | _ =>
      IO.eprintln "usage: ltltunnelingcheck INPUT-LTL.sexp ORACLE-LTL.sexp"
      return 2

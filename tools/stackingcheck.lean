-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Stacking
import CompCert.lean.exec.LinearLoad
import CompCert.lean.exec.LinearDump
import CompCert.lean.exec.MachLoad
import CompCert.lean.exec.MachDump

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
      match MachDump.roundTrip oracleText with
      | .error message =>
          IO.eprintln s!"Mach codec round-trip failed: {message}"
          return 1
      | .ok () => pure ()
      match LinearLoad.loadString inputText, MachLoad.loadString oracleText with
      | .error message, _ | _, .error message =>
          IO.eprintln s!"Stacking oracle decode failed: {message}"
          return 1
      | .ok input, .ok oracle =>
          match Stacking.transf_program input with
          | .Error message =>
              IO.eprintln s!"Lean Stacking rejected the oracle input: {showErrmsg message}"
              return 1
          | .OK actual =>
              let expectedText := Dump.render (MachDump.program oracle)
              let actualText := Dump.render (MachDump.program actual)
              if expectedText == actualText then
                IO.println "Stacking AST matches CompCert"
                return 0
              else
                IO.eprintln (Dump.firstDifference expectedText actualText)
                return 1
  | _ =>
      IO.eprintln "usage: stackingcheck INPUT-LINEAR.sexp ORACLE-MACH.sexp"
      return 2

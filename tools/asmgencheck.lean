-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.AsmDump
import CompCert.lean.exec.MachLoad
import CompCert.x86.Asmgen

/-! Differential checker for CompCert's x86-64 Asmgen pass. -/

open CompCert

private def showErrmsg (message : Errors.errmsg) : String :=
  String.join (message.map (fun
    | .MSG text => text
    | .CTX id => toString id
    | .POS id => toString id))

private def checkPairs : List String → IO (Except String Nat)
  | [] => return .ok 0
  | inputPath :: oraclePath :: rest => do
      let inputText ← IO.FS.readFile inputPath
      let oracleText ← IO.FS.readFile oraclePath
      match AsmDump.roundTrip oracleText with
      | .error message =>
          return .error s!"Asm codec round-trip failed for '{oraclePath}': {message}"
      | .ok () => pure ()
      match MachLoad.loadString inputText, AsmLoad.loadString oracleText with
      | .error message, _ | _, .error message =>
          return .error s!"Asmgen oracle decode failed: {message}"
      | .ok input, .ok oracle =>
          match Asmgen.transf_program input with
          | .Error message =>
              return .error s!"Lean Asmgen rejected '{inputPath}': {showErrmsg message}"
          | .OK actual =>
              let expectedText := Dump.render (AsmDump.program oracle)
              let actualText := Dump.render (AsmDump.program actual)
              if expectedText == actualText then
                match ← checkPairs rest with
                | .ok count => return .ok (count + 1)
                | .error message => return .error message
              else
                return .error s!"{inputPath}: {Dump.firstDifference expectedText actualText}"
  | _ => return .error "expected INPUT-MACH/ORACLE-ASM path pairs"

def main (argv : List String) : IO UInt32 := do
  if argv.isEmpty then
    IO.eprintln "usage: asmgencheck INPUT-MACH.sexp ORACLE-ASM.sexp [...]"
    return 2
  match ← checkPairs argv with
  | .ok count =>
      IO.println s!"{count} Asmgen AST snapshots match CompCert byte for byte"
      return 0
  | .error message =>
      IO.eprintln message
      return 2

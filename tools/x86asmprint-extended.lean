-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.MachLoad
import CompCert.lean.exec.X86AsmPrintExtended

open CompCert

private def showErrmsg (message : Errors.errmsg) : String :=
  String.join (message.map (fun
    | .MSG text => text
    | .CTX id => toString id
    | .POS id => toString id))

def main (argv : List String) : IO UInt32 := do
  match argv with
  | [inputPath, outputPath] =>
      let inputText ← IO.FS.readFile inputPath
      match MachLoad.loadString inputText with
      | .error message =>
          IO.eprintln s!"Mach decode failed: {message}"
          return 1
      | .ok input =>
          match Asmgen.transf_program input with
          | .Error message =>
              IO.eprintln s!"Lean Asmgen failed: {showErrmsg message}"
              return 1
          | .OK assembly =>
              match X86AsmPrintExtended.program assembly with
              | .error message =>
                  IO.eprintln s!"extended GNU assembly printer refused input: {message}"
                  return 1
              | .ok output =>
                  IO.FS.writeFile outputPath output
                  return 0
  | _ =>
      IO.eprintln "usage: x86asmprint-extended INPUT-MACH.sexp OUTPUT.s"
      return 2

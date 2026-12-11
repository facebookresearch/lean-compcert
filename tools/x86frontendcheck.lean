-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.Load
import CompCert.lean.exec.ClightDump
import CompCert.lean.exec.CsharpminorDump
import CompCert.lean.exec.CminorDump
import CompCert.cfrontend.Cshmgen
import CompCert.cfrontend.Cminorgen
import CompCert.cfrontend.SimplExpr
import CompCert.cfrontend.SimplLocals

/-!
Differential checker for the x86-64 front-end pipeline.  Arguments come in
groups of four: CompCert C, Clight, Csharpminor and Cminor.  The first three
passes are rerun in Lean and every intermediate AST is compared structurally
with the CompCert x86-64 oracle.
-/

open CompCert

private def showErrmsg (message : Errors.errmsg) : String :=
  String.join (message.map (fun
    | .MSG text => text
    | .CTX id => toString id
    | .POS id => toString id))

private inductive Outcome where
  | ok
  | readerFail (stage message : String)
  | translationFail (stage message : String)
  | differs (stage message : String)

private def read {A : Type} (stage : String) (reader : Except String A) :
    Except Outcome A :=
  match reader with
  | .ok value => .ok value
  | .error message => .error (.readerFail stage message)

private def translate {A : Type} (stage : String) (result : Errors.res A) :
    Except Outcome A :=
  match result with
  | .OK value => .ok value
  | .Error message => .error (.translationFail stage (showErrmsg message))

private def same (stage : String) (expected actual : Sexp) : Except Outcome Unit :=
  let expectedText := Dump.render expected
  let actualText := Dump.render actual
  if expectedText == actualText then .ok ()
  else .error (.differs stage (Dump.firstDifference expectedText actualText))

private def check (csyntaxText clightText csharpminorText cminorText : String) : Outcome :=
  match (do
    let source ← read "CompCert C" (Load.loadString csyntaxText)
    let clightOracle ← read "Clight" (ClightLoad.loadString clightText)
    let csharpminorOracle ← read "Csharpminor"
      (CsharpminorLoad.loadString csharpminorText)
    let cminorOracle ← read "Cminor" (CminorLoad.loadString cminorText)
    let _ ← read "Clight round trip" (ClightDump.roundTrip clightText)
    let _ ← read "Csharpminor round trip" (CsharpminorDump.roundTrip csharpminorText)
    let _ ← read "Cminor round trip" (CminorDump.roundTrip cminorText)
    let clight1 ← translate "SimplExpr"
      (SimplExpr.transl_program (fun _ => source.firstUnusedIdent) source.prog)
    let clightLean ← translate "SimplLocals" (SimplLocals.transf_program clight1)
    same "Clight" (Dump.lst (ClightDump.programCore clightOracle.prog))
      (Dump.lst (ClightDump.programCore clightLean))
    let csharpminorLean ← translate "Cshmgen" (Cshmgen.transl_program clightLean)
    same "Csharpminor" (CsharpminorDump.program csharpminorOracle)
      (CsharpminorDump.program csharpminorLean)
    let cminorLean ← translate "Cminorgen" (Cminorgen.transl_program csharpminorLean)
    same "Cminor" (CminorDump.program cminorOracle) (CminorDump.program cminorLean) :
      Except Outcome Unit) with
  | .ok _ => .ok
  | .error failure => failure

private partial def groups : List String → List (String × String × String × String)
  | csyntax :: clight :: csharpminor :: cminor :: rest =>
      (csyntax, clight, csharpminor, cminor) :: groups rest
  | _ => []

def main (argv : List String) : IO UInt32 := do
  if argv.isEmpty || argv.length % 4 != 0 then
    IO.eprintln "x86frontendcheck: arguments must be nonempty groups of four"
    return 2
  let mut ok := 0
  let mut bad := 0
  for (csyntaxPath, clightPath, csharpminorPath, cminorPath) in groups argv do
    let csyntaxText ← IO.FS.readFile csyntaxPath
    let clightText ← IO.FS.readFile clightPath
    let csharpminorText ← IO.FS.readFile csharpminorPath
    let cminorText ← IO.FS.readFile cminorPath
    match check csyntaxText clightText csharpminorText cminorText with
    | .ok =>
        ok := ok + 1
        IO.println s!"ok   {csyntaxPath}"
    | .readerFail stage message =>
        bad := bad + 1
        IO.println s!"FAIL {csyntaxPath}: {stage} reader: {message}"
    | .translationFail stage message =>
        bad := bad + 1
        IO.println s!"FAIL {csyntaxPath}: {stage}: {message}"
    | .differs stage message =>
        bad := bad + 1
        IO.println s!"FAIL {csyntaxPath}: {stage}: {message}"
  IO.println "----"
  IO.println s!"{ok} x86-64 Clight→Csharpminor→Cminor comparisons, {bad} failed"
  return if bad == 0 then 0 else 1

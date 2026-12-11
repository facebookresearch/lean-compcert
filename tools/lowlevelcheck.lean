-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.ClightLoad
import CompCert.lean.exec.CsharpminorDump
import CompCert.lean.exec.CminorDump
import CompCert.lean.exec.CminorSelDump
import CompCert.lean.exec.RTLDump
import CompCert.cfrontend.Cshmgen
import CompCert.cfrontend.Cminorgen
import CompCert.backend.Selection
import CompCert.backend.RTLgen

/-!
Differential checker for the two front-end lowering passes:

    lake env lean --run tools/lowlevelcheck.lean \
      input.clight.sexp oracle.csharpminor.sexp oracle.cminor.sexp \
      oracle.cminorsel.sexp oracle.rtl.sexp [...]

Every five-file group is checked without fallback or omission.  Each reader
round-trips exactly, and each pass is checked both along the all-Lean pipeline
and when fed the decoded Rocq output of the preceding pass.
-/

open CompCert

def showErrmsg (message : Errors.errmsg) : String :=
  String.join (message.map (fun
    | .MSG text => text
    | .CTX id => toString id
    | .POS id => toString id))

inductive Outcome where
  | ok
  | readerFail (stage message : String)
  | translationFail (stage message : String)
  | differs (stage message : String)

def compareSexp (stage : String) (expected actual : Sexp) : Outcome :=
  let expectedText := Dump.render expected
  let actualText := Dump.render actual
  if expectedText == actualText then .ok
  else .differs stage (Dump.firstDifference expectedText actualText)

private def read {A : Type} (stage : String) (reader : Except String A) : Except Outcome A :=
  match reader with | .ok value => .ok value | .error message => .error (.readerFail stage message)

private def translate {A : Type} (stage : String) (result : Errors.res A) : Except Outcome A :=
  match result with
  | .OK value => .ok value
  | .Error message => .error (.translationFail stage (showErrmsg message))

private def same (stage : String) (expected actual : Sexp) : Except Outcome Unit :=
  match compareSexp stage expected actual with | .ok => .ok () | failure => .error failure

def check (clightText csharpminorText cminorText cminorselText rtlText : String) : Outcome :=
  match (do
    let clight ← read "Clight" (ClightLoad.loadString clightText)
    let csharpminorOracle ← read "Csharpminor" (CsharpminorLoad.loadString csharpminorText)
    let cminorOracle ← read "Cminor" (CminorLoad.loadString cminorText)
    let cminorselOracle ← read "CminorSel" (CminorSelLoad.loadString cminorselText)
    let rtlOracle ← read "RTL" (RTLLoad.loadString rtlText)
    let _ ← read "Csharpminor round trip" (CsharpminorDump.roundTrip csharpminorText)
    let _ ← read "Cminor round trip" (CminorDump.roundTrip cminorText)
    let _ ← read "CminorSel round trip" (CminorSelDump.roundTrip cminorselText)
    let _ ← read "RTL round trip" (RTLDump.roundTrip rtlText)
    let csharpminorLean ← translate "Cshmgen" (Cshmgen.transl_program clight.prog)
    same "Cshmgen" (CsharpminorDump.program csharpminorOracle)
      (CsharpminorDump.program csharpminorLean)
    let cminorLean ← translate "Cminorgen(Lean Csharpminor)"
      (Cminorgen.transl_program csharpminorLean)
    same "Cminorgen" (CminorDump.program cminorOracle) (CminorDump.program cminorLean)
    let cminorFromOracle ← translate "Cminorgen(Rocq Csharpminor)"
      (Cminorgen.transl_program csharpminorOracle)
    same "Cminorgen from decoded oracle" (CminorDump.program cminorOracle)
      (CminorDump.program cminorFromOracle)
    let cminorselLean ← translate "Selection(Lean Cminor)"
      (Selection.sel_program Selection.compile_switch Selection.if_conversion_heuristic cminorLean)
    same "Selection" (CminorSelDump.program cminorselOracle)
      (CminorSelDump.program cminorselLean)
    let cminorselFromOracle ← translate "Selection(Rocq Cminor)"
      (Selection.sel_program Selection.compile_switch Selection.if_conversion_heuristic
          cminorOracle)
    same "Selection from decoded oracle" (CminorSelDump.program cminorselOracle)
      (CminorSelDump.program cminorselFromOracle)
    let rtlLean ← translate "RTLgen(Lean CminorSel)"
      (RTLgen.transl_program RTLgen.more_likely cminorselLean)
    same "RTLgen" (RTLDump.program rtlOracle) (RTLDump.program rtlLean)
    let rtlFromOracle ← translate "RTLgen(Rocq CminorSel)"
      (RTLgen.transl_program RTLgen.more_likely cminorselOracle)
    same "RTLgen from decoded oracle" (RTLDump.program rtlOracle)
      (RTLDump.program rtlFromOracle) : Except Outcome Unit) with
  | .ok _ => .ok
  | .error failure => failure

partial def groups : List String → List (String × String × String × String × String)
  | clight :: csharpminor :: cminor :: cminorsel :: rtl :: rest =>
      (clight, csharpminor, cminor, cminorsel, rtl) :: groups rest
  | _ => []

def main (argv : List String) : IO UInt32 := do
  if argv.isEmpty || argv.length % 5 != 0 then
    IO.eprintln "lowlevelcheck: arguments must be nonempty (Clight, Csharpminor, Cminor, CminorSel, RTL) groups"
    return 2
  let mut ok := 0
  let mut bad := 0
  for (clightPath, csharpminorPath, cminorPath, cminorselPath, rtlPath) in groups argv do
    let clightText ← IO.FS.readFile clightPath
    let csharpminorText ← IO.FS.readFile csharpminorPath
    let cminorText ← IO.FS.readFile cminorPath
    let cminorselText ← IO.FS.readFile cminorselPath
    let rtlText ← IO.FS.readFile rtlPath
    match check clightText csharpminorText cminorText cminorselText rtlText with
    | .ok =>
        ok := ok + 1
        IO.println s!"ok   {clightPath}"
    | .readerFail stage message =>
        bad := bad + 1
        IO.println s!"FAIL {clightPath}: {stage} reader: {message}"
    | .translationFail stage message =>
        bad := bad + 1
        IO.println s!"FAIL {clightPath}: {stage}: {message}"
    | .differs stage message =>
        bad := bad + 1
        IO.println s!"FAIL {clightPath}: {stage}: {message}"
  IO.println "----"
  IO.println s!"{ok} complete Clight→Csharpminor→Cminor→CminorSel→RTL comparisons, {bad} failed"
  return if bad == 0 then 0 else 1

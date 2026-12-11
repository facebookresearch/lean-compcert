-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Inlining
import CompCert.lean.exec.RTLDump

/-! Compare Lean's RTL inliner against CompCert's `-rtl-inlining` snapshot. -/

open CompCert

private def decodePositive : Sexp → Except String positive
  | .atom value =>
      match value.toNat? with
      | some n => if n = 0 then .error "positive identifier cannot be zero" else .ok n
      | none => .error s!"invalid positive identifier '{value}'"
  | _ => .error "expected a positive identifier"

private def decodeCandidates : Sexp → Except String Inlining.inlining_info
  | .node outer =>
      if h : outer.size = 2 then
        match outer[0], outer[1] with
        | .atom "inline-candidates", .node entries => do
            let ids ← entries.toList.mapM decodePositive
            return ids.foldl (fun set id => set.set id ()) Maps.PTree.empty
        | _, _ => .error "expected (inline-candidates (...))"
      else .error "expected (inline-candidates (...))"
  | _ => .error "expected (inline-candidates (...))"

private def fail (message : String) : IO UInt32 := do
  IO.eprintln message
  return 1

def main (argv : List String) : IO UInt32 := do
  match argv with
  | [sourcePath, candidatesPath, expectedPath] =>
      let sourceText ← IO.FS.readFile sourcePath
      let candidatesText ← IO.FS.readFile candidatesPath
      let expectedText ← IO.FS.readFile expectedPath
      match Sexp.parse sourceText, Sexp.parse candidatesText, Sexp.parse expectedText with
      | .ok sourceSexp, .ok candidateSexp, .ok expectedSexp =>
          match RTLLoad.decProgram sourceSexp, decodeCandidates candidateSexp with
          | .ok source, .ok candidates =>
              match Inlining.transfProgramWith candidates source with
              | .Error message => fail s!"Lean inliner failed: {repr message}"
              | .OK actual =>
                  let actualText := Dump.render (RTLDump.program actual)
                  let expectedText := Dump.render expectedSexp
                  if actualText == expectedText then
                    IO.println "RTL inlining snapshot matches CompCert byte for byte"
                    return 0
                  else fail (Dump.firstDifference expectedText actualText)
          | .error message, _ | _, .error message => fail message
      | .error message, _, _ | _, .error message, _ | _, _, .error message => fail message
  | _ => fail "usage: rtlinliningcheck SOURCE-RTL CANDIDATES EXPECTED-RTL"

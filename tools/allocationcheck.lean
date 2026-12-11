-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.Allocation
import CompCert.lean.exec.RTLLoad
import CompCert.lean.exec.RTLDump
import CompCert.lean.exec.LTLLoad
import CompCert.lean.exec.LTLDump

/-!
Check an untrusted register-allocation oracle.

The first input is the post-`Unusedglob` RTL program and the second is the LTL
program emitted by CompCert.  The oracle is not trusted: its internal
functions are offered one by one to `Allocation.transf_program` (backend/Allocation.v),
which infers the RTL typing and runs the certified executable validator.  We then
compare the reconstructed program with the complete oracle AST.
-/

open CompCert

private def showErrmsg (message : Errors.errmsg) : String :=
  String.join (message.map (fun
    | .MSG text => text
    | .CTX id => toString id
    | .POS id => toString id))

private def sameFunction (left right : RTL.function) : Bool :=
  Dump.render (RTLDump.func left) == Dump.render (RTLDump.func right)

private def findOracleFunction :
    List (AST.ident × AST.globdef RTL.fundef Unit) →
    List (AST.ident × AST.globdef LTL.fundef Unit) → RTL.function → Errors.res LTL.function
  | [], _, _ | _, [], _ =>
      .Error [.MSG "allocation oracle has no matching internal function"]
  | (sourceId, .Gfun (.Internal sourceFn)) :: sourceDefs,
      (targetId, .Gfun (.Internal targetFn)) :: targetDefs, requested =>
      if sameFunction sourceFn requested then
        if sourceId == targetId then .OK targetFn
        else .Error [.MSG "allocation oracle changed an internal function identifier"]
      else findOracleFunction sourceDefs targetDefs requested
  | _ :: sourceDefs, _ :: targetDefs, requested =>
      findOracleFunction sourceDefs targetDefs requested

private def oracleAllocator (source : RTL.program) (oracle : LTL.program) :
    RTL.function → Errors.res LTL.function :=
  findOracleFunction source.prog_defs oracle.prog_defs

private def check (inputText oracleText : String) : Except String Unit := do
  RTLDump.roundTrip inputText
  LTLDump.roundTrip oracleText
  let input ← RTLLoad.loadString inputText
  let oracle ← LTLLoad.loadString oracleText
  let actual ← match Allocation.transf_program (oracleAllocator input oracle) input with
    | .OK program => pure program
    | .Error message =>
        .error s!"CompCert allocation oracle failed Lean validation: {showErrmsg message}"
  let expectedText := Dump.render (LTLDump.program oracle)
  let actualText := Dump.render (LTLDump.program actual)
  if expectedText == actualText then return ()
  else .error (Dump.firstDifference expectedText actualText)

private def checkPairs : List String → Nat → IO (Except String Nat)
  | [], count => pure (.ok count)
  | inputPath :: oraclePath :: rest, count => do
      let inputText ← IO.FS.readFile inputPath
      let oracleText ← IO.FS.readFile oraclePath
      match check inputText oracleText with
      | .ok () => checkPairs rest (count + 1)
      | .error message => pure (.error s!"{inputPath}: {message}")
  | _, _ => pure (.error "expected pairs of RTL and LTL paths")

def main (argv : List String) : IO UInt32 := do
  if argv.isEmpty then
    IO.eprintln "usage: allocationcheck INPUT-RTL.sexp ORACLE-LTL.sexp [...]"
    return 2
  match ← checkPairs argv 0 with
  | .ok count =>
      IO.println s!"{count} Allocation oracle ASTs validated and matched CompCert exactly"
      return 0
  | .error message =>
      IO.eprintln s!"Allocation check failed: {message}"
      return 1

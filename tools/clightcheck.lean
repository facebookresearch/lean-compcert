-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.ClightDump
import CompCert.cfrontend.SimplExpr
import CompCert.cfrontend.SimplLocals

/-!
Clight pass checker:

    lake env lean --run tools/clightcheck.lean <a.sexp> <a.clight.sexp> ...

Arguments come in pairs.  The first of each pair is a CompCert C program
exported by `tools/csyntax2sexp`; the second is the Clight the *reference*
CompCert produces for the same source, exported by `tools/csyntax2sexp
-clight`, which runs `SimplExpr.transl_program` then
`SimplLocals.transf_program` -- exactly what `clightgen` runs, minus
`-normalize`.

For each pair:

  1. the Clight reader is round-tripped over the oracle's output
     (parse, decode, re-encode, require the trees to be equal);
  2. our own `SimplExpr` then `SimplLocals` are run on the CompCert C program,
     starting from the `first-unused-ident` the exporter recorded, and the
     result is required to be *structurally equal* to the oracle's Clight.

The header (source name, first-unused-ident, name table) is not part of the
comparison: the passes do not produce it.
-/

open CompCert

/-- Error codes from `Errors.errmsg`; identifiers print as numbers, since the
    name table is not threaded through the passes. -/
def showErrmsg (m : Errors.errmsg) : String :=
  String.join (m.map (fun
    | .MSG s => s
    | .CTX i => toString i
    | .POS i => toString i))

inductive Outcome where
  | ok
  | readerFail (msg : String)
  | loadFail (msg : String)
  | translFail (msg : String)
  | differs (msg : String)

def check (csyntaxText clightText : String) : Outcome :=
  match Load.loadString csyntaxText with
  | .error msg => .loadFail s!"CompCert C: {msg}"
  | .ok lp =>
    match ClightLoad.loadString clightText with
    | .error msg => .readerFail s!"Clight: {msg}"
    | .ok oracle =>
      match ClightDump.roundTrip clightText with
      | .error msg => .readerFail s!"Clight reader round trip: {msg}"
      | .ok _ =>
        match SimplExpr.transl_program (fun _ => lp.firstUnusedIdent) lp.prog with
        | .Error m => .translFail s!"SimplExpr: {showErrmsg m}"
        | .OK cl =>
          match SimplLocals.transf_program cl with
          | .Error m => .translFail s!"SimplLocals: {showErrmsg m}"
          | .OK cl' =>
            let ours := Dump.render (Dump.lst (ClightDump.programCore cl'))
            let theirs := Dump.render (Dump.lst (ClightDump.programCore oracle.prog))
            if ours == theirs then .ok
            else .differs (Dump.firstDifference theirs ours)

partial def pairs : List String → List (String × String)
  | a :: b :: rest => (a, b) :: pairs rest
  | _ => []

def main (argv : List String) : IO UInt32 := do
  if argv.length % 2 != 0 then
    IO.eprintln "clightcheck: arguments must come in (csyntax.sexp, clight.sexp) pairs"
    return 2
  let mut ok := 0
  let mut bad := 0
  for (cs, cl) in pairs argv do
    let csText ← IO.FS.readFile cs
    let clText ← IO.FS.readFile cl
    match check csText clText with
    | .ok => ok := ok + 1; IO.println s!"ok   {cs}"
    | .readerFail m => bad := bad + 1; IO.println s!"FAIL {cs}: READER {m}"
    | .loadFail m => bad := bad + 1; IO.println s!"FAIL {cs}: LOAD {m}"
    | .translFail m => bad := bad + 1; IO.println s!"FAIL {cs}: TRANSLATION {m}"
    | .differs m => bad := bad + 1; IO.println s!"FAIL {cs}: CLIGHT {m}"
  IO.println "----"
  IO.println s!"{ok} identical to the oracle's Clight, {bad} failed"
  return if bad == 0 then 0 else 1

-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import Lean

/-! Declaration fingerprints of the port, for checking that a change keeps
every statement.

`lake env lean --run tools/declhashes.lean OUT.tsv [ROOT...]` (default root
`CompCert`) writes one line per constant
of a `CompCert.*` module: module, kind, name, hash of the type, hash of the
value (`-` for axioms, opaque constants and inductives).  Compare two dumps
with `join`/`diff`: equal type hashes mean an unchanged statement. -/

open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def valueHash : ConstantInfo → String
  | .defnInfo d => toString d.value.hash
  | .thmInfo t => toString t.value.hash
  | .opaqueInfo o => toString o.value.hash
  | _ => "-"

def main (argv : List String) : IO UInt32 := do
  let out :: roots := argv | IO.eprintln "usage: declhashes OUT.tsv [ROOT...]"; return 2
  let roots := if roots.isEmpty then ["CompCert"] else roots
  initSearchPath (← findSysroot)
  let env ← importModules (roots.map (fun r => { module := r.toName })).toArray {} (trustLevel := 1024)
  let mut lines : Array String := #[]
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`CompCert).isPrefixOf mod do continue
    lines := lines.push s!"{mod}\t{kindOf ci}\t{name}\t{ci.type.hash}\t{valueHash ci}"
  IO.FS.writeFile out ("\n".intercalate (lines.qsort (· < ·)).toList ++ "\n")
  IO.println s!"{lines.size} constants written to {out}"
  return 0

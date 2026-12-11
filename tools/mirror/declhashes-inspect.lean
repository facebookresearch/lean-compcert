-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import Lean

/-!
Triage helper for `tools/tiers/declhashes-check.sh` failures (not a gate).

    lake env lean --run tools/mirror/declhashes-inspect.lean BASE.tsv NAMES.txt MAP.tsv...

For each canonical name of NAMES.txt (one per line, `#` comments; the names printed by the check),
lists the current constants that map to it through the rename maps (as
`tools/mirror/declhashes.lean dump` does: inverse map, longest prefix, private names without their
module, deprecation wrappers skipped), with the hash of each canonical type, the base hash, and the
pretty-printed canonical type.  MAP files: `tools/mirror/renames.tsv` and the filtered aliases that
`declhashes-check.sh` builds (`declhashes.lean aliases OUT` then the base filter).
Environment:
- `SUBST=FILE` (`from<TAB>to` constant names): replace these constants after canonicalisation and
  report the hash of the result too (`SAME(subst)`): checks that a type changed only through an
  abbreviation (`positive` for `Node`, `PTree.t` for `PTree`, ...) when `to` unfolds to the same term;
- `RAW=1`: NAMES are raw constant names (e.g. a deprecated wrapper), compared with the base line of
  the same name;
- `FULL=1`: also print the canonical type with all implicit arguments.
Same canonicalisation code as `declhashes.lean` (kept in sync by hand).
-/
open Lean Meta

def unprivate (n : Name) : Name :=
  match privateToUserName? n with
  | some u => `_private ++ u
  | none => n

partial def canonPrefix (inv : NameMap Name) (n : Name) : Name :=
  match inv.find? n with
  | some o => o
  | none =>
    match n with
    | .str p s => let p' := canonPrefix inv p; if p' == p then n else .str p' s
    | .num p k => let p' := canonPrefix inv p; if p' == p then n else .num p' k
    | .anonymous => n

def canon (inv : NameMap Name) (n : Name) : Name := canonPrefix inv (unprivate n)

partial def canonExpr (inv : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => some (.const (canon inv n) ls)
    | .proj s i b => some (.proj (canon inv s) i (canonExpr inv b))
    | _ => none

def loadMap (paths : List String) : IO (NameMap Name) := do
  let mut inv : NameMap Name := {}
  for p in paths do
    for line in (← IO.FS.lines p) do
      if line.isEmpty || line.startsWith "#" then continue
      match line.splitOn "\t" with
      | old :: new :: _ => inv := inv.insert new.toName old.toName
      | _ => pure ()
  return inv

/-- See the module doc. -/
def main (argv : List String) : IO UInt32 := do
  let base :: names :: maps := argv | return 2
  let inv ← loadMap maps
  let mut subst : NameMap Name := {}
  if let some f := (← IO.getEnv "SUBST") then
    for line in (← IO.FS.lines f) do
      match line.splitOn "\t" with
      | a :: b :: _ => subst := subst.insert a.toName b.toName
      | _ => pure ()
  let mut bh : Std.HashMap String String := {}
  for l in (← IO.FS.lines base) do
    match l.splitOn "\t" with
    | _ :: _ :: n :: t :: _ => bh := bh.insert n t
    | _ => pure ()
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `CompCert }] {} (trustLevel := 1024)
  let mut byCanon : Std.HashMap Name (Array Name) := {}
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if (`CompCert).isPrefixOf env.header.moduleNames[idx.toNat]! then
        if let some d := Linter.deprecatedAttr.getParam? env n then
          if let some nn := d.newName? then
            if env.contains nn then continue
        let c := canon inv n
        byCanon := byCanon.insert c ((byCanon.getD c #[]).push n)
  for nm in (← IO.FS.lines names) do
    if nm == "" || nm.startsWith "#" then continue
    let raws := if (← IO.getEnv "RAW").isSome then #[nm.toName] else byCanon.getD nm.toName #[]
    IO.println s!"=== {nm}  base {bh.getD nm "?"}  raws {raws.size}"
    for r in raws do
      let some ci := env.find? r | continue
      let e := canonExpr inv ci.type
      let e' := e.replace fun | .const n ls => (subst.find? n).map (.const · ls) | _ => none
      let ctx : Core.Context := { fileName := "x", fileMap := default }
      let (fmt, _) ← (do let f ← (ppExpr e').run'; pure f : CoreM Format).toIO ctx { env }
      IO.println s!"  {r}  hash {e.hash}  subst-hash {e'.hash}  {if toString e'.hash == bh.getD nm "?" then "SAME(subst)" else ""}{if toString e.hash == bh.getD nm "?" then "SAME" else ""}"
      IO.println s!"    {fmt}"
      if (← IO.getEnv "FULL").isSome then IO.println s!"    FULL {e'}"
  return 0

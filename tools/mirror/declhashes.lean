-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import Lean

/-! Declaration fingerprints of the port, up to a rename map (ccport refactor).

    lake env lean --run tools/mirror/declhashes.lean dump OUT.tsv [--keep-private] [MAP.tsv...] [-- ROOT...]
    lake env lean --run tools/mirror/declhashes.lean aliases OUT.tsv [-- ROOT...]

`dump` writes one line per constant of a `CompCert.*` module, in the format of
`tools/declhashes.lean` (module, kind, name, type hash, value hash), but *canonical*:

* every constant name, in the line and inside the type and value expressions (constants and
  structure projections), is mapped back through the rename maps (`old<TAB>new` lines: a name, or
  a namespace prefix, `new` is replaced by `old`; the longest prefix wins), so that a dump taken
  after renames compares with a dump taken before them;
* private names lose their module component (`_private.CompCert.Backend.X.0.CompCert.f` becomes
  `_private.CompCert.f`): moving a module changes no fingerprint;
* constants deprecated in favour of an existing constant (the aliases left by the renaming tracks)
  are skipped: the renamed constant stands for them;
* theorem values (proofs) are not hashed (`-`): proofs are free;
* several constants with the same canonical name (private helpers of the same name in different
  modules, typically the `match_1.splitter`/`match_1.eq_1` auxiliaries that Lean generates in each
  module that needs them) are merged into one line whose hashes combine the *set* of theirs
  (order- and multiplicity-independent: merging or splitting modules changes nothing).

With no map and no private name, a line is identical to the one of `tools/declhashes.lean` (but
theorem values). Compare two canonical dumps with `tools/declhashes-diff.py`.

`aliases` writes `old<TAB>new<TAB>kind` for the aliases that may encode renames:
`deprecated` for a deprecated constant of a `CompCert.*` module whose deprecation names a
replacement (`@[deprecated new] abbrev old := @new`), `alias` for a name-resolution alias
`CompCert.… ↦ c` with `c` a constant of a `CompCert.*` module (`mirror_alias old => new`,
`export N (x)`). Name aliases also serve as plain conveniences (`export T (C1 C2)` for
constructors): `tools/tiers/declhashes-check.sh` keeps only the rows whose old name is a constant of
the base dump and whose new name is not.
-/

open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- Drop the module component of a private name. -/
def unprivate (n : Name) : Name :=
  match privateToUserName? n with
  | some u => `_private ++ u
  | none => n

/-- Map `n` back through the inverse rename map (new ↦ old), longest prefix first. -/
partial def canonPrefix (inv : NameMap Name) (n : Name) : Name :=
  match inv.find? n with
  | some o => o
  | none =>
    match n with
    | .str p s => let p' := canonPrefix inv p; if p' == p then n else .str p' s
    | .num p k => let p' := canonPrefix inv p; if p' == p then n else .num p' k
    | .anonymous => n

/-- `keep` (option `--keep-private`) keeps private names as they are: used to validate this tool
against `tools/declhashes.lean` (with no map, the two dumps then agree, but theorem values). -/
def canon (keep : Bool) (inv : NameMap Name) (n : Name) : Name :=
  canonPrefix inv (if keep then n else unprivate n)

partial def canonExpr (keep : Bool) (inv : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => some (.const (canon keep inv n) ls)
    | .proj s i b => some (.proj (canon keep inv s) i (canonExpr keep inv b))
    | _ => none

def loadMap (paths : List String) : IO (NameMap Name) := do
  let mut inv : NameMap Name := {}
  for p in paths do
    for line in (← IO.FS.lines p) do
      if line.isEmpty || line.startsWith "#" then continue
      match line.splitOn "\t" with
      | old :: new :: _ => inv := inv.insert new.toName old.toName
      | _ => throw <| IO.userError s!"{p}: bad line (expected old<TAB>new): {line}"
  return inv

def loadEnv (roots : List String) : IO Environment := do
  let roots := if roots.isEmpty then ["CompCert"] else roots
  initSearchPath (← findSysroot)
  importModules (roots.map (fun r => { module := r.toName })).toArray {} (trustLevel := 1024)

def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let mod := env.header.moduleNames[idx.toNat]!
  if (`CompCert).isPrefixOf mod then some mod else none

def splitArgs (args : List String) : List String × List String :=
  match args.span (· != "--") with
  | (a, _ :: r) => (a, r)
  | (a, []) => (a, [])

def main (argv : List String) : IO UInt32 := do
  match argv with
  | "aliases" :: out :: rest =>
    let env ← loadEnv (splitArgs rest).2
    let mut lines : Array String := #[]
    for (name, _) in env.constants.toList do
      if (moduleOf env name).isNone then continue
      if let some e := Linter.deprecatedAttr.getParam? env name then
        if let some new := e.newName? then
          lines := lines.push s!"{name}\t{new}\tdeprecated"
    -- The imported alias entries, module by module (`getAliasState` is empty after
    -- `importModules` without `loadExts`, although the entries are in the .olean files).
    for i in [0:env.header.moduleNames.size] do
      for (a, t) in aliasExtension.getModuleEntries env i do
        unless (`CompCert).isPrefixOf a do continue
        if (moduleOf env t).isSome then
          lines := lines.push s!"{a}\t{t}\talias"
    IO.FS.writeFile out ("".intercalate ((lines.qsort (· < ·)).toList.map (· ++ "\n")))
    IO.println s!"{lines.size} aliases written to {out}"
    return 0
  | "dump" :: out :: rest =>
    let (maps, roots) := splitArgs rest
    let keep := maps.contains "--keep-private"
    let inv ← loadMap (maps.filter (· != "--keep-private"))
    let env ← loadEnv roots
    -- canonical name ↦ (module, kind, list of (type hash, value hash))
    let mut table : Std.HashMap Name (Name × String × Array (String × String)) := {}
    for (name, ci) in env.constants.toList do
      let some mod := moduleOf env name | continue
      if let some e := Linter.deprecatedAttr.getParam? env name then
        if let some new := e.newName? then
          if env.contains new then continue
      let c := canon keep inv name
      let th := toString (canonExpr keep inv ci.type).hash
      let vh := match ci with
        | .defnInfo d => toString (canonExpr keep inv d.value).hash
        | .opaqueInfo o => toString (canonExpr keep inv o.value).hash
        | _ => "-"
      let (m, k, hs) := table.getD c (mod, kindOf ci, #[])
      table := table.insert c (m, k, hs.push (th, vh))
    let mut lines : Array String := #[]
    let mut merged := 0
    for (c, (mod, kind, hs)) in table.toList do
      let (th, vh) ←
        if hs.size == 1 then pure hs[0]!
        else do
          merged := merged + 1
          let s := (hs.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))).toList.eraseDups
          if s.length == 1 then pure s[0]!
          else pure (toString (hash (s.map (·.1))), toString (hash (s.map (·.2))))
      lines := lines.push s!"{mod}\t{kind}\t{c}\t{th}\t{vh}"
    IO.FS.writeFile out ("\n".intercalate (lines.qsort (· < ·)).toList ++ "\n")
    IO.println s!"{lines.size} canonical constants written to {out} ({merged} merged names, {inv.size} renames)"
    return 0
  | _ =>
    IO.eprintln "usage: declhashes.lean dump OUT.tsv [MAP.tsv...] [-- ROOT...] | aliases OUT.tsv [-- ROOT...]"
    return 2

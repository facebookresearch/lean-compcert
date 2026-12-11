-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import Lean

/-!
# unalias: rewrite the uses of the mirror aliases to the constants they denote (ccport wave D)

    lake env lean --run tools/mirror/unalias.lean FILE.lean OUT.tsv [--report]

Elaborates `FILE.lean` (synchronously, with info trees) against the built imports and writes one
row per identifier occurrence that resolves *through an alias that wave D removes*:

    start<TAB>stop<TAB>line<TAB>kind<TAB>old<TAB>new<TAB>constant<TAB>note

(`start`/`stop`: UTF-8 byte offsets in the file; `kind`: `id` for an identifier, `dot` for a
generalized-field / leading-dot component, `manual` when no replacement was found, `skip` for an
occurrence inside `open`/`export`/`mirror_alias` commands, which are left alone; `--report` marks
every row `report` instead of editing it: the files of the parallel tracks.)
`tools/mirror/unalias.py` drives it over many files and applies the edits as text.

Removed aliases (the ones the identifiers must stop depending on): the name-resolution aliases
added by `CompCert*` modules (and by the file itself) except
- the constructor/field exports of CONVENTIONS §3 (`export T (C ...)` in the namespace that
  encloses the type `T`: alias `N.C ↦ N.T.C` with `N.T` an inductive type or structure);
- the Coqlib P7 prelude export (`CompCert.x ↦ CompCert.Coqlib.x`);
- exports from a sub-namespace into an enclosing mirror namespace (`CompCert.Values.meminj ↦
  CompCert.Values.Val.meminj`: Rocq's `Notation meminj := Val.meminj`), unless the enclosing
  namespace is the flat pre-mirror `CompCert`.
Every other alias (`mirror_alias old => new`, `export` into an old namespace: `CompCert.X86_64.*`,
`CompCert.ClightRel.*`, flat `CompCert.x`, ...) is removed. The deprecated wrapper theorems
(distinct constants with their own statement) are reported with kind `deprecated`.

Replacement of an identifier written `w` (k components) that resolves to the constant `c`, at a
point with namespace `ns` and open declarations `od`: Lean's own `ResolveName.resolveGlobalName`
is run on an environment whose alias table lacks the removed aliases. If `w` still resolves to
exactly `c` there, nothing changes. Otherwise the candidates are the suffixes of `c`'s name: first
the one with k components when `w`'s qualifier is `c`'s qualifier (only the last component
renamed: `Val.ofBool ↦ Val.of_bool`), then the shortest suffix, then `_root_.c`. A candidate is
accepted when it resolves to exactly `[c]` (no field projection left) and its first component is
not a local variable of the term's local context. Dot components (`x.old`, `.old`) become
`x.new` when `c` lives in the namespace of the alias (`T.old ↦ T.new`); otherwise `manual`.
-/

open Lean Elab

structure Row where
  start : Nat
  stop : Nat
  line : Nat
  kind : String
  old : String
  new : String
  const : Name
  note : String := ""

/-- Is `t`'s prefix an inductive type or a structure (so `t` is a constructor, a field or an
auxiliary of the type)? -/
def isTypeMember (env : Environment) (t : Name) : Bool :=
  match env.find? t.getPrefix with
  | some (.inductInfo _) => true
  | _ => false

/-- The namespace of the mirror file of module `mod` (`CompCert.lib.Integers` ↦ `CompCert.Integers`). -/
def fileNamespace (mod : Name) : Name :=
  match mod.componentsRev.head? with
  | some f => `CompCert ++ f
  | none => .anonymous

/-- `N.Foo` where `N.foo` is a constant: the previous port's capitalised name of a Rocq type
(`Csharpminor.Step` for `Csharpminor.step`). -/
def oldTypeName (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p s => s.length > 0 && s.front.isUpper && env.contains (.str p s.decapitalize)
  | _ => false

def keepAlias (env : Environment) (mod key target : Name) : Bool :=
  let sameLast := key.componentsRev.head? == target.componentsRev.head?
  -- constructor/field export (CONVENTIONS §3): in the namespace enclosing the type, or in the
  -- namespace of the defining mirror file (`CompCert.Integers.Ceq ↦ CompCert.Comparison.Ceq`)
  (sameLast && isTypeMember env target &&
    (key.getPrefix == target.getPrefix.getPrefix || key.getPrefix == fileNamespace mod)) ||
  -- Coqlib P7 prelude export
  (sameLast && key.getPrefix == `CompCert && target.getPrefix == `CompCert.Coqlib) ||
  -- export from a sub-namespace into an enclosing mirror namespace (not the flat `CompCert`)
  (sameLast && key.getPrefix != `CompCert && key.getPrefix.isPrefixOf target && key.getPrefix != target) ||
  -- export into a namespace of the defining mirror file that is not itself an old (aliased) name:
  -- Rocq module aliases (`Module Regmap := PMap`: `Registers.Regmap.get ↦ Maps.PMap.get`,
  -- RTLtyping's `S`, FSetAVLplus's `Make`, Zbits's `Z`) and dot-notation conveniences in a type's
  -- namespace (`Csyntax.expr.typeof ↦ Csyntax.typeof`)
  (sameLast && (fileNamespace mod).isPrefixOf key.getPrefix &&
    ((getAliasState env).find? key.getPrefix).isNone && !oldTypeName env key.getPrefix)

def isPortModule (n : Name) : Bool := (`CompCert).isPrefixOf n

/-- The alias table without the removed aliases, built from the imported module entries plus the
local entries of the file being elaborated. -/
def filteredAliasState (env : Environment) (mod : Name) (imported : Array (Name × Name)) : AliasState := Id.run do
  let mut s : AliasState := {}
  for (a, t) in imported do
    s := addAliasEntry s (a, t)
  for (a, t) in (aliasExtension.getEntries env).reverse do
    if keepAlias env mod a t then s := addAliasEntry s (a, t)
  return s

def resolveExactly (env : Environment) (opts : Options) (ns : Name) (od : List OpenDecl) (n : Name) :
    List Name :=
  (ResolveName.resolveGlobalName env opts ns od n).filterMap fun (c, ps) =>
    if ps.isEmpty then some c else none

/-- The last `k` components of `n` as a name. -/
def suffixName (n : Name) (k : Nat) : Name :=
  (n.components.drop (n.getNumParts - k)).foldl (· ++ ·) .anonymous

def localNames (lctx : LocalContext) : NameSet :=
  lctx.foldl (init := {}) fun s d => s.insert d.userName.getRoot

def firstComp (n : Name) : Name := n.getRoot

structure St where
  rows : Array Row := #[]
  cacheKey : Nat := 0
  cache : Option AliasState := none

partial def collectSkips (stx : Syntax) (acc : Array (Nat × Nat)) : Array (Nat × Nat) :=
  let k := stx.getKind.toString
  let isSkip := k == "Lean.Parser.Command.export" || k == "Lean.Parser.Command.openOnly" ||
    k == "Lean.Parser.Command.openRenaming" || k == "Lean.Parser.Command.openHiding" ||
    k == "Lean.Parser.Tactic.inductionAltLHS" || (k.splitOn "mirror_alias").length > 1
  if isSkip then
    match stx.getPos?, stx.getTailPos? with
    | some a, some b => acc.push (a.byteIdx, b.byteIdx)
    | _, _ => acc
  else
    stx.getArgs.foldl (fun acc c => collectSkips c acc) acc

partial def goTree (handle : ContextInfo → TermInfo → IO Unit) (ctx? : Option ContextInfo) :
    InfoTree → IO Unit
  | .context pci t => goTree handle (pci.mergeIntoOuter? ctx?) t
  | .node i cs => do
    if let some ctx := ctx? then
      if let .ofTermInfo ti := i then handle ctx ti
    let ctx? := i.updateContext? ctx?
    for c in cs do goTree handle ctx? c
  | .hole _ => pure ()

unsafe def main (argv : List String) : IO UInt32 := do
  if let ["--aliases", out] := argv then
    -- every alias entry of the port's modules: module, key, target, keep/remove
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := `CompCert }] {} (trustLevel := 1024) (loadExts := true)
    let mut lines : Array String := #[]
    for i in [0:env.header.moduleNames.size] do
      let mod := env.header.moduleNames[i]!
      unless isPortModule mod do continue
      for (a, t) in aliasExtension.getModuleEntries env i do
        lines := lines.push s!"{mod}\t{a}\t{t}\t{if keepAlias env mod a t then "keep" else "remove"}\t{if isTypeMember env t then "member" else "-"}"
    IO.FS.writeFile out ("".intercalate (lines.toList.map (· ++ "\n")))
    IO.println s!"{lines.size} alias entries"
    return 0
  let (file, out, report) ← match argv with
    | [f, o] => pure (f, o, false)
    | [f, o, "--report"] => pure (f, o, true)
    | _ => throw <| IO.userError "usage: unalias.lean FILE.lean OUT.tsv [--report]"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let bytes := input.toUTF8
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := Options.empty |>.setBool `Elab.async false
  let (env, messages) ← processHeader header opts messages inputCtx (trustLevel := 1024)
  if messages.hasErrors then
    for m in messages.toList do IO.eprintln (← m.toString)
    return 1
  let mainName := (System.FilePath.mk file).withExtension "" |>.toString.replace "/" "." |>.toName
  let env := env.setMainModule mainName
  let cmdState := { Command.mkState env messages opts with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx parserState cmdState
  let msgs := s.commandState.messages
  if msgs.hasErrors then
    for m in msgs.toList do
      if m.severity == .error then IO.eprintln (← m.toString)
    IO.eprintln s!"{file}: elaboration errors"
    return 1
  -- removed aliases: entries of the imported port modules (and of the file) not kept
  let fenv := s.commandState.env
  let mut imported : Array (Name × Name) := #[]
  let mut removed : NameMap (List Name) := {}   -- alias key ↦ targets (removed ones)
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    for (a, t) in aliasExtension.getModuleEntries env i do
      if isPortModule mod && !keepAlias fenv mod a t then
        removed := removed.insert a (t :: removed.getD a [])
      else
        imported := imported.push (a, t)
  for (a, t) in aliasExtension.getEntries fenv do
    unless keepAlias fenv mainName a t do
      removed := removed.insert a (t :: removed.getD a [])
  -- deprecated wrappers of the port
  let isDeprecatedWrapper (env : Environment) (c : Name) : Option Name := do
    let e ← Linter.deprecatedAttr.getParam? env c
    let new ← e.newName?
    if env.contains new then some new else none
  -- ranges of `open`/`export`/`mirror_alias` syntax (identifiers there are not rewritten)
  let mut skipRanges : Array (Nat × Nat) := #[]
  for cmd in s.commands do
    skipRanges := collectSkips cmd skipRanges
  let inSkip (a : Nat) : Bool := skipRanges.any fun (x, y) => x ≤ a && a < y
  let fileMap := inputCtx.fileMap
  let textOf (a b : Nat) : String := String.fromUTF8! (bytes.extract a b)
  let stRef ← IO.mkRef ({} : St)
  -- the environment of a context with the removed aliases dropped (cached on the local entries)
  let filtEnv (env : Environment) : IO Environment := do
    let n := (aliasExtension.getEntries env).length
    let st ← stRef.get
    let fs ← match st.cache with
      | some fs => if st.cacheKey == n then pure fs else do
          let fs := filteredAliasState env mainName imported
          stRef.modify fun s => { s with cache := some fs, cacheKey := n }
          pure fs
      | none => do
          let fs := filteredAliasState env mainName imported
          stRef.modify fun s => { s with cache := some fs, cacheKey := n }
          pure fs
    return aliasExtension.setState env fs
  let addRow (r : Row) : IO Unit := stRef.modify fun s => { s with rows := s.rows.push r }
  let handle (ctx : ContextInfo) (ti : TermInfo) : IO Unit := do
    let c ← match ti.expr.consumeMData with
      | .const c _ => pure c
      | _ => return
    -- the identifier syntax and whether it is a dot component
    let (idStx, isDot) := match ti.stx with
      | .node _ k #[s] => if k == Parser.Term.identProjKind then (s, true) else (ti.stx, false)
      | s => (s, false)
    let .ident info _ w _ := idStx | return
    let .original .. := info | return
    if w.hasMacroScopes then return
    let some a := idStx.getPos? (canonicalOnly := true) | return
    let some b := idStx.getTailPos? (canonicalOnly := true) | return
    let a := a.byteIdx
    let b := b.byteIdx
    if b ≤ a || b > bytes.size then return
    let txt := textOf a b
    -- a dot component: preceded by `.` in the text (field `x.old` or leading `.old`)
    let isDot := isDot || (a > 0 && bytes[a - 1]! == '.'.toNat.toUInt8)
    let line := (fileMap.toPosition ⟨a⟩).line
    let env := ctx.env
    let depr := isDeprecatedWrapper env c
    if let some new := depr then
      addRow { start := a, stop := b, line, kind := if report then "report" else "deprecated",
               old := txt, new := toString new, const := c, note := "deprecated wrapper" }
      return
    let opts := ctx.options
    let ns := ctx.currNamespace
    let od := ctx.openDecls
    let locals := localNames ti.lctx
    let cu := (privateToUserName? c).getD c
    let nparts := cu.getNumParts
    if isDot then
      -- the removed alias keys `T.w` with target `c`
      let wl := w.componentsRev.head?.getD .anonymous
      -- same last component: the field resolves directly in `c`'s namespace (receiver of type
      -- `c.getPrefix`), or through an alias that stays
      if c.componentsRev.head? == some wl then return
      let keys := removed.toList.filter fun (k, ts) =>
        k.componentsRev.head? == some wl && ts.contains c
      if keys.isEmpty then return
      if keys.any (fun (k, _) => env.contains k) then return
      let ok := keys.any fun (k, _) => c.getPrefix == k.getPrefix
      if inSkip a then
        addRow { start := a, stop := b, line, kind := "skip", old := txt, new := "", const := c }
        return
      if report then
        addRow { start := a, stop := b, line, kind := "report", old := txt, new := "", const := c }
        return
      if ok then
        addRow { start := a, stop := b, line, kind := "dot", old := txt,
                 new := toString (c.componentsRev.head?.getD .anonymous), const := c }
        return
      -- `recv.old args` ↦ `(F recv) args`: valid when the receiver is `F`'s first explicit argument
      let fenv ← filtEnv env
      let good (r : Name) : Bool :=
        resolveExactly fenv opts ns od r == [c] && !locals.contains (firstComp r)
      let cands := (List.range nparts).map (fun i => suffixName cu (i + 1)) ++ [`_root_ ++ cu]
      let some fn := cands.find? good
        | addRow { start := a, stop := b, line, kind := "manual", old := txt, new := "", const := c,
                   note := "dot notation: no unique name for the function" }; return
      -- index of the first explicit binder whose type head is the receiver's namespace
      let ts := keys.map (·.1.getPrefix)
      let some ci := env.find? c | return
      let rec firstIdx (e : Expr) (i : Nat) : Option Nat :=
        match e with
        | .forallE _ ty body bi =>
          if bi.isExplicit then
            match ty.getAppFn with
            | .const n _ => if ts.contains n then some i else firstIdx body (i + 1)
            | _ => firstIdx body (i + 1)
          else firstIdx body i
        | _ => none
      let idx := firstIdx ci.type 0
      if idx == some 0 || idx == none then
        addRow { start := a, stop := b, line, kind := "dotapp", old := txt, new := toString fn,
                 const := c, note := if idx.isNone then "receiver binder assumed first" else "" }
      else
        addRow { start := a, stop := b, line, kind := "manual", old := txt, new := toString fn,
                 const := c, note := s!"dot notation: receiver is explicit argument {idx}" }
      return
    let full := resolveExactly env opts ns od w
    unless full.contains c do return
    let fenv ← filtEnv env
    let filt := resolveExactly fenv opts ns od w
    if filt == [c] || filt == full then return
    -- needs a rewrite
    let good (r : Name) : Bool :=
      resolveExactly fenv opts ns od r == [c] && !locals.contains (firstComp r)
    let k := w.getNumParts
    let mut cands : Array Name := #[]
    if k ≤ nparts && (suffixName cu k).getPrefix == w.getPrefix && k > 1 then
      cands := cands.push (suffixName cu k)
    for i in [1:nparts+1] do
      cands := cands.push (suffixName cu i)
    cands := cands.push (`_root_ ++ cu)
    let chosen := cands.find? good
    let kind := if inSkip a then "skip" else if report then "report" else
      if chosen.isSome then "id" else "manual"
    addRow { start := a, stop := b, line, kind, old := txt,
             new := (chosen.map toString).getD "", const := c,
             note := if chosen.isSome then "" else s!"no unique name; filtered resolution {filt}" }
  -- traverse the info trees
  for t in s.commandState.infoState.trees do
    goTree handle none t
  -- dedupe and write
  let rows := (← stRef.get).rows
  let mut seen : Std.HashMap (Nat × Nat) Row := {}
  let mut conflicts := 0
  for r in rows do
    match seen.get? (r.start, r.stop) with
    | none => seen := seen.insert (r.start, r.stop) r
    | some r' =>
      if r'.new != r.new || r'.kind != r.kind then
        conflicts := conflicts + 1
        seen := seen.insert (r.start, r.stop)
          { r' with kind := "manual", note := s!"conflicting rewrites {r'.new} / {r.new} ({r'.kind}/{r.kind})" }
  let sorted := seen.toArray.map (·.2) |>.qsort (fun x y => x.start < y.start)
  let esc (s : String) : String := s.replace "\t" " " |>.replace "\n" " "
  let lines := sorted.map fun r =>
    s!"{r.start}\t{r.stop}\t{r.line}\t{r.kind}\t{esc r.old}\t{esc r.new}\t{r.const}\t{esc r.note}"
  IO.FS.writeFile out ("".intercalate (lines.toList.map (· ++ "\n")))
  IO.println s!"{file}: {sorted.size} rows ({conflicts} conflicts)"
  return 0

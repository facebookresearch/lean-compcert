-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.AsmDump
import Std.Data.HashMap
import Std.Data.HashSet

/-! Printer-free structural comparison of two x86-64 Asm programs.

`lake env lean --run tools/asmcompare.lean REF.asm.sexp LEAN.asm.sexp [SOURCE.csyntax.sexp]`

`REF` is CompCert's final Asm (`cpass2sexp-x86 -asm`, `tools/ExportSexpAsm.ml`),
`LEAN` the Asm of the port's verified chain (`x86c ... --asm-out`, `AsmDump`).
Both files are parsed, decoded by `AsmLoad` (fail-closed: an unknown
constructor is an error) and checked by the codec round trip
(`AsmDump.roundTrip`: decode then re-encode gives the same s-expression), then
the two s-expressions are compared structurally.  The optional Csyntax export gives
the C names of the identifiers for the report.

Output: one line `identical`, or `different: ...` followed by one line per
differing definition (first differing instruction, with both versions).
Exit status 0 identical, 1 different, 2 error. -/

open CompCert

/-- Structural equality of s-expressions (independent of any rendering). -/
private partial def sexpEq : Sexp → Sexp → Bool
  | .atom a, .atom b => a == b
  | .str a, .str b => a == b
  | .node xs, .node ys => xs.size == ys.size && (xs.zip ys).all (fun (x, y) => sexpEq x y)
  | _, _ => false

private def names (path : Option String) : IO (Std.HashMap Nat String) := do
  let some path := path | return {}
  let text ← IO.FS.readFile path
  let .ok (.node top) := Sexp.parse text | return {}
  let mut table : Std.HashMap Nat String := {}
  for item in top do
    if let .node #[.atom "names", .node entries] := item then
      for entry in entries do
        if let .node #[.atom id, .str name] := entry then
          if let some n := id.toNat? then table := table.insert n name
  return table

/-- FNV-1a 64 of the UTF-8 bytes (as `x86c`'s `fnv1a64`). -/
private def fnv1a64 (text : String) : String :=
  let h := text.toUTF8.foldl (fun (h : UInt64) b => (h ^^^ b.toUInt64) * 0x100000001b3)
    0xcbf29ce484222325
  let digits := Nat.toDigits 16 h.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- An x86c dump `(lean-asm (csyntax-fnv1a64 "HEX") (asm ...))` gives its
digest and the Asm; a plain `(asm ...)` (CompCert's export) gives none. -/
private def unwrap : Sexp → Except String (Option String × Sexp)
  | .node #[.atom "lean-asm", .node #[.atom "csyntax-fnv1a64", .str d], asm] => .ok (some d, asm)
  | .node #[.atom "lean-asm", _, _] => .error "malformed lean-asm header"
  | e => .ok (none, e)

private def load (path : String) : IO (Except String (Option String × Sexp × Asm.program)) := do
  let text ← IO.FS.readFile path
  return do
    let (digest, parsed) ← unwrap (← Sexp.parse text)
    let program ← AsmLoad.decProgram parsed
    let reencoded := AsmDump.program program
    if !sexpEq parsed reencoded then
      .error s!"codec round trip failed: {Dump.firstDifference (Dump.render parsed) (Dump.render reencoded)}"
    return (digest, parsed, program)

private def defName (table : Std.HashMap Nat String) (id : Nat) : String :=
  match table.get? id with
  | some n => s!"{n} ({id})"
  | none => toString id

private def firstDiff {α} (render : α → Sexp) : List α → List α → Nat → Option (Nat × String × String)
  | [], [], _ => none
  | x :: xs, y :: ys, i =>
      if sexpEq (render x) (render y) then firstDiff render xs ys (i + 1)
      else some (i, Dump.render (render x), Dump.render (render y))
  | x :: _, [], i => some (i, Dump.render (render x), "<end>")
  | [], y :: _, i => some (i, "<end>", Dump.render (render y))

private def describe (table : Std.HashMap Nat String)
    (r l : AST.ident × AST.globdef Asm.fundef Unit) : String :=
  let name := defName table r.1
  match r.2, l.2 with
  | .Gfun (.Internal fr), .Gfun (.Internal fl) =>
      if !sexpEq (Dump.signature fr.fn_sig) (Dump.signature fl.fn_sig) then
        s!"{name}: signature {Dump.render (Dump.signature fr.fn_sig)} vs {Dump.render (Dump.signature fl.fn_sig)}"
      else match firstDiff AsmDump.instruction fr.fn_code fl.fn_code 0 with
        | some (i, x, y) =>
            s!"{name}: {fr.fn_code.length} vs {fl.fn_code.length} instructions, first difference at {i}: ref {x} / lean {y}"
        | none => s!"{name}: ?"
  | _, _ =>
      s!"{name}: ref {Dump.render (AsmDump.globdef r)} / lean {Dump.render (AsmDump.globdef l)}"

def main (argv : List String) : IO UInt32 := do
  let (refPath, leanPath, srcPath) ← match argv with
    | [r, l] => pure (r, l, none)
    | [r, l, s] => pure (r, l, some s)
    | _ =>
        IO.eprintln "usage: asmcompare REF.asm.sexp LEAN.asm.sexp [SOURCE.csyntax.sexp]"
        return 2
  match ← load refPath, ← load leanPath with
  | .error m, _ => IO.eprintln s!"error: {refPath}: {m}"; return 2
  | _, .error m => IO.eprintln s!"error: {leanPath}: {m}"; return 2
  | .ok (_, refSexp, ref), .ok (digest, leanSexp, lean) =>
    -- With the Csyntax given, an x86c dump must carry its digest.
    if let some src := srcPath then
      if let some d := digest then
        let actual := fnv1a64 (← IO.FS.readFile src)
        if d != actual then
          IO.eprintln s!"error: {leanPath} was compiled from another Csyntax (digest {d}, {src} has {actual})"
          return 2
    if sexpEq refSexp leanSexp then
      IO.println "identical"; return 0
    let table ← names srcPath
    let mut lines : Array String := #[]
    let leanDefs : Std.HashMap Nat (AST.ident × AST.globdef Asm.fundef Unit) :=
      lean.prog_defs.foldl (fun m d => m.insert d.1 d) {}
    let refIds : Std.HashSet Nat := ref.prog_defs.foldl (fun s d => s.insert d.1) {}
    for d in ref.prog_defs do
      match leanDefs.get? d.1 with
      | none => lines := lines.push s!"{defName table d.1}: only in ref"
      | some l =>
          if !sexpEq (AsmDump.globdef d) (AsmDump.globdef l) then
            lines := lines.push (describe table d l)
    for d in lean.prog_defs do
      if !refIds.contains d.1 then
        lines := lines.push s!"{defName table d.1}: only in lean"
    if (ref.prog_defs.map (·.1)) != (lean.prog_defs.map (·.1)) then
      lines := lines.push "order of definitions differs"
    if ref.prog_public != lean.prog_public then lines := lines.push "prog_public differs"
    if ref.prog_main != lean.prog_main then lines := lines.push "prog_main differs"
    IO.println s!"different: {lines.size} item(s)"
    for l in lines do IO.println s!"  {l}"
    return 1

-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.X86Certificate
import CompCert.lean.exec.X86AsmPrintELF
import CompCert.lean.exec.AsmDump
import CompCert.lean.exec.Dump

/-! Standalone exact-CompCert certificate consumer for x86-64/Linux.

`x86c SOURCE INLINE ALLOCATION OUTPUT.s [ATOMS] [--asm-out ASM.sexp]`

- `OUTPUT.s`: the assembly printed by the untrusted Lean printer
  `X86AsmPrintELF`; `-` skips the printer (only the Asm dump is wanted, e.g.
  when CompCert's own OCaml printer prints the Asm: `tools/asm2s-x86`,
  `docs/E2E.md`).
- `--asm-out ASM.sexp`: the Asm AST produced by the verified chain
  (`X86Certificate.compileChecked`: the side conditions `hfirst`, `hce` are
  checked, then `X86Certificate.compile` runs; the program
  `compileCheckedCorrect` is about), in the
  canonical s-expression of `AsmDump` (one line), the format of CompCert's own
  Asm export (`tools/ExportSexpAsm.ml`, `cpass2sexp-x86 -asm`), wrapped as
  `(lean-asm (csyntax-fnv1a64 "HEX") (asm ...))`: the FNV-1a 64-bit digest of
  the bytes of `SOURCE.csyntax.sexp` binds the dump to the Csyntax it was
  compiled from (checked by `tools/asm2s-x86` and `tools/asmcompare.lean`; a
  guard against miswiring, not a cryptographic one).  Written before the
  printer runs, so a printer rejection still leaves it.

Fail-closed input bridge: the Csyntax s-expression (the OCaml exporter's
output) is decoded by `Load.decProgram` and re-encoded by `Dump.program`; the
two s-expressions must be structurally equal (the decoder lost or invented
nothing), otherwise the input is rejected. -/

open CompCert

private def showErrmsg (message : Errors.errmsg) : String :=
  String.join (message.map (fun
    | .MSG text => text
    | .CTX id => toString id
    | .POS id => toString id))

private def fail (message : String) : IO UInt32 := do
  IO.eprintln message
  return 1

/-- `Dump.render` with the string escapes of the OCaml exporters
(`ExportSexp.str`: `\xHH`, two hexadecimal digits per byte), so that both
`Sexp.parse` and the OCaml importer (`tools/ImportSexpAsm.ml`) read strings
back exactly (`Dump.render` prints `\x` with a decimal code, which neither
reader decodes).  Strings of the loaded program hold bytes (`Char.ofNat b`,
`b < 256`); a larger code point is written as its UTF-8 bytes. -/
private partial def renderSexp : Sexp → String
  | .atom s => s
  | .str s =>
      let hex (n : Nat) : String :=
        let d (k : Nat) := "0123456789abcdef".toList[k]!
        String.ofList ['\\', 'x', d (n / 16), d (n % 16)]
      let esc := s.foldl (fun acc c =>
        match c with
        | '"' => acc ++ "\\\""
        | '\\' => acc ++ "\\\\"
        | '\n' => acc ++ "\\n"
        | '\t' => acc ++ "\\t"
        | '\r' => acc ++ "\\r"
        | c =>
          if c.toNat < 32 || c.toNat == 127 then acc ++ hex c.toNat
          else if c.toNat < 127 then acc.push c
          else if c.toNat < 256 then acc ++ hex c.toNat
          else (String.singleton c).toUTF8.foldl (fun a b => a ++ hex b.toNat) acc) ""
      "\"" ++ esc ++ "\""
  | .node l => "(" ++ " ".intercalate (l.toList.map renderSexp) ++ ")"

/-- FNV-1a, 64 bits, of the UTF-8 bytes of `text`, as 16 lowercase hex digits
(the same function as `Asm2sDriver.fnv1a64`). -/
def fnv1a64 (text : String) : String :=
  let h := text.toUTF8.foldl (fun (h : UInt64) b => (h ^^^ b.toUInt64) * 0x100000001b3)
    0xcbf29ce484222325
  let digits := Nat.toDigits 16 h.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- Structural equality of s-expressions. -/
private partial def sexpEq : Sexp → Sexp → Bool
  | .atom a, .atom b => a == b
  | .str a, .str b => a == b
  | .node xs, .node ys => xs.size == ys.size && (xs.zip ys).all (fun (x, y) => sexpEq x y)
  | _, _ => false

/-- `Load.loadString` plus the round trip `Dump.program ∘ Load.decProgram = id`
on the parsed s-expression. -/
private def loadChecked (text : String) : Except String Load.LoadedProgram := do
  let parsed ← Sexp.parse text
  let loaded ← Load.decProgram parsed
  let again := Dump.program loaded
  if sexpEq parsed again then return loaded
  .error s!"round trip (Load, Dump) differs: {Dump.firstDifference (Dump.render parsed) (Dump.render again)}"

private def compileWith (sourcePath candidatesPath allocationPath outputPath : String)
    (atomsPath asmOut : Option String) : IO UInt32 := do
  let sourceText ← IO.FS.readFile sourcePath
  let candidatesText ← IO.FS.readFile candidatesPath
  let allocationText ← IO.FS.readFile allocationPath
  let atoms ← match atomsPath with
    | none => pure (.ok none)
    | some path => do
        let text ← IO.FS.readFile path
        pure ((X86AsmPrintELF.parseAtoms text).map some)
  match loadChecked sourceText, atoms with
  | .error message, _ => fail s!"Csyntax input rejected: {message}"
  | _, .error message => fail s!"atom table rejected: {message}"
  | .ok source, .ok atoms =>
    match X86Certificate.loadStrings candidatesText allocationText with
    | .error message => fail s!"certificate input rejected: {message}"
    | .ok certificate =>
      match X86Certificate.compileChecked source certificate with
      | .Error message => fail s!"certified pipeline rejected input: {showErrmsg message}"
      | .OK assembly =>
        if let some path := asmOut then
          let dump := Sexp.node #[.atom "lean-asm",
            .node #[.atom "csyntax-fnv1a64", .str (fnv1a64 sourceText)], AsmDump.program assembly]
          IO.FS.writeFile path (renderSexp dump ++ "\n")
        if outputPath == "-" then return 0
        match X86AsmPrintELF.program source assembly atoms with
        | .error message =>
          IO.eprintln s!"GNU assembly printer rejected output: {message}"
          return 3
        | .ok output =>
          IO.FS.writeFile outputPath output
          return 0

private def usage : IO UInt32 := do
  IO.eprintln "usage: x86c SOURCE.csyntax.sexp INLINE-CANDIDATES.sexp ALLOCATION.ltl.sexp OUTPUT.s|- [ATOMS.sexp] [--asm-out ASM.sexp]"
  return 2

/-- Split off the `--asm-out FILE` option (anywhere on the command line). -/
private def splitOptions : List String → Option (List String × Option String)
  | [] => some ([], none)
  | "--asm-out" :: file :: rest => do
      let (pos, out) ← splitOptions rest
      if out.isSome then none else some (pos, some file)
  | "--asm-out" :: [] => none
  | arg :: rest => do
      let (pos, out) ← splitOptions rest
      some (arg :: pos, out)

/-- `ATOMS.sexp` (optional) is the front end's atom table
(`cpass2sexp-x86 -atoms`), read by the untrusted printer only. -/
def main (argv : List String) : IO UInt32 := do
  match splitOptions argv with
  | some ([s, c, a, o], asmOut) => compileWith s c a o none asmOut
  | some ([s, c, a, o, atoms], asmOut) => compileWith s c a o (some atoms) asmOut
  | _ => usage

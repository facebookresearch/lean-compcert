-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lib.Floats
import Std.Data.HashMap

/-! Differential check of the port's float operations against extracted Flocq.

`lake env lean --run tools/floatopscheck.lean ORACLE.txt`

`ORACLE.txt` is the output of `tools/floatops-oracle` (`tools/ExportFloatOps.ml`,
CompCert 3.17's `Floats.Float`/`Floats.Float32`): one case per line,
`OP ARG... RESULT` in hexadecimal.  Every line is recomputed with `CFloat` /
`CFloat32` (`CompCert/lib/Floats.lean`) and compared bit for bit.  The
native-backed operations (add, sub, mul, div, sqrt, the integer-to-float
conversions, the single/double conversions) run on the Lean runtime's
`Float`/`Float32`; this test checks them, as executed by the Lean runtime,
against Flocq.  Prints one count line per operation and the first mismatches;
exit status 0 iff every case agrees. -/

open CompCert

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

private def hex (digits n : Nat) : String :=
  String.ofList ((List.range digits).reverse.map fun s => hexDigit ((n / (16 ^ s)) % 16))

private def parseHex (s : String) : Option Nat :=
  s.foldl (fun acc c => acc.bind fun a =>
    if c.isDigit then some (a * 16 + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (a * 16 + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

private def d (n : Nat) : CFloat := CFloat.ofBits (BitVec.ofNat 64 n)
private def s (n : Nat) : CFloat32 := CFloat32.ofBits (BitVec.ofNat 32 n)
private def rd (x : CFloat) : String := hex 16 x.bits.toNat
private def rs (x : CFloat32) : String := hex 8 x.bits.toNat
private def i32 (n : Nat) : I32 := BitVec.ofNat 32 n
private def i64 (n : Nat) : I64 := BitVec.ofNat 64 n
private def o32 : Option I32 → String | none => "none" | some n => hex 8 n.toNat
private def o64 : Option I64 → String | none => "none" | some n => hex 16 n.toNat

/-- The port's result for one case, rendered like the oracle. -/
private def compute (op : String) (args : List Nat) : Option String :=
  match op, args with
  | "add", [x, y] => rd (CompCert.Float.add (d x) (d y))
  | "sub", [x, y] => rd (CompCert.Float.sub (d x) (d y))
  | "mul", [x, y] => rd (CompCert.Float.mul (d x) (d y))
  | "div", [x, y] => rd (CompCert.Float.div (d x) (d y))
  | "add32", [x, y] => rs (CompCert.Float32.add (s x) (s y))
  | "sub32", [x, y] => rs (CompCert.Float32.sub (s x) (s y))
  | "mul32", [x, y] => rs (CompCert.Float32.mul (s x) (s y))
  | "div32", [x, y] => rs (CompCert.Float32.div (s x) (s y))
  | "sqrt", [x] => rd (CompCert.Float.sqrt (d x))
  | "neg", [x] => rd (CompCert.Float.neg (d x))
  | "abs", [x] => rd (CompCert.Float.abs (d x))
  | "to_single", [x] => rs (Float.to_single (d x))
  | "to_int", [x] => o32 (Float.to_int (d x))
  | "to_intu", [x] => o32 (Float.to_intu (d x))
  | "to_long", [x] => o64 (Float.to_long (d x))
  | "to_longu", [x] => o64 (Float.to_longu (d x))
  | "of_single", [x] => rd (Float.of_single (s x))
  | "neg32", [x] => rs (CompCert.Float32.neg (s x))
  | "abs32", [x] => rs (CompCert.Float32.abs (s x))
  | "to_int32", [x] => o32 (Float32.to_int (s x))
  | "to_intu32", [x] => o32 (Float32.to_intu (s x))
  | "to_long32", [x] => o64 (Float32.to_long (s x))
  | "to_longu32", [x] => o64 (Float32.to_longu (s x))
  | "of_int", [n] => rd (Float.of_int (i32 n))
  | "of_intu", [n] => rd (Float.of_intu (i32 n))
  | "of_long", [n] => rd (Float.of_long (i64 n))
  | "of_longu", [n] => rd (Float.of_longu (i64 n))
  | "of_int32", [n] => rs (Float32.of_int (i32 n))
  | "of_intu32", [n] => rs (Float32.of_intu (i32 n))
  | "of_long32", [n] => rs (Float32.of_long (i64 n))
  | "of_longu32", [n] => rs (Float32.of_longu (i64 n))
  | _, _ => none

/-- The 31 operations of the oracle; each must have at least one case. -/
private def allOps : List String :=
  ["add", "sub", "mul", "div", "add32", "sub32", "mul32", "div32", "sqrt", "neg", "abs",
   "to_single", "to_int", "to_intu", "to_long", "to_longu", "of_single", "neg32", "abs32",
   "to_int32", "to_intu32", "to_long32", "to_longu32", "of_int", "of_intu", "of_long",
   "of_longu", "of_int32", "of_intu32", "of_long32", "of_longu32"]

def main (argv : List String) : IO UInt32 := do
  let (path, expect) ← match argv with
    | [p] => pure (p, none)
    | [p, "--expect", n] => pure (p, n.toNat?)
    | _ => IO.eprintln "usage: floatopscheck ORACLE.txt [--expect N]"; return 2
  let text ← IO.FS.readFile path
  let mut counts : Std.HashMap String (Nat × Nat) := {}
  let mut order : Array String := #[]
  let mut shown := 0
  let mut total := 0
  let mut bad := 0
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let words := line.splitOn " "
    let (op, rest) := (words.head!, words.tail)
    let expected := rest.getLast!
    let args := (rest.dropLast).map parseHex
    let some args := args.mapM id | IO.eprintln s!"malformed line: {line}"; return 2
    let some actual := compute op args | IO.eprintln s!"unknown case: {line}"; return 2
    total := total + 1
    if !counts.contains op then order := order.push op
    let (n, m) := counts.getD op (0, 0)
    if actual == expected then counts := counts.insert op (n + 1, m)
    else
      counts := counts.insert op (n + 1, m + 1)
      bad := bad + 1
      if shown < 20 then
        shown := shown + 1
        IO.println s!"MISMATCH {line}: port {actual}"
  for op in order do
    let (n, m) := counts.getD op (0, 0)
    IO.println s!"  {op}: {n} cases, {m} mismatches"
  -- An empty, truncated or partial oracle output must not pass.
  let missingOps := allOps.filter (fun op => !counts.contains op)
  if !missingOps.isEmpty then
    IO.println s!"float ops: FAILED, no case for {missingOps}"; return 1
  if let some n := expect then
    if total != n then
      IO.println s!"float ops: FAILED, {total} cases instead of the expected {n}"; return 1
  IO.println s!"float ops: {total} cases, {bad} mismatches against extracted Flocq"
  return if bad == 0 then 0 else 1

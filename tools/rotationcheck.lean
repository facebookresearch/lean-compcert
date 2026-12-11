-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.x86.Op

/-! Differential check for 32/64-bit rotates at hardware boundary counts. -/

open CompCert

private def parseNat (field name : String) : Except String Nat :=
  match field.toNat? with
  | some value => .ok value
  | none => .error s!"invalid {name}: {field}"

private def checkRow (line : String) : Except String Unit := do
  match line.splitOn "\t" with
  | [kind, inputText, amountText, expectedText] =>
      let input ← parseNat inputText "input"
      let amount ← parseNat amountText "amount"
      let expected ← parseNat expectedText "expected output"
      let x32 : I32 := Wrd.repr 32 input
      let n32 : I32 := Wrd.repr 32 amount
      let x64 : I64 := Wrd.repr 64 input
      let n64 : I64 := Wrd.repr 64 amount
      let actual : Except String Int := match kind with
        | "wrd-ror32" => .ok (Wrd.unsigned (Wrd.ror x32 n32))
        | "wrd-rol32" => .ok (Wrd.unsigned (Wrd.rol x32 n32))
        | "wrd-ror64" => .ok (Wrd.unsigned (Wrd.ror x64 n64))
        | "wrd-rol64" => .ok (Wrd.unsigned (Wrd.rol x64 n64))
        | "Ororimm" =>
            match Op.eval_operation
                (Globalenvs.Genv.empty_genv ([] : List AST.ident) : Globalenvs.Genv.t Unit Unit) .Vundef
                (.Ororimm n32) [.Vint x32] Mem.empty with
            | some (.Vint value) => .ok (Wrd.unsigned value)
            | _ => .error "Ororimm did not return Vint"
        | "Ororlimm" =>
            match Op.eval_operation
                (Globalenvs.Genv.empty_genv ([] : List AST.ident) : Globalenvs.Genv.t Unit Unit) .Vundef
                (.Ororlimm n32) [.Vlong x64] Mem.empty with
            | some (.Vlong value) => .ok (Wrd.unsigned value)
            | _ => .error "Ororlimm did not return Vlong"
        | _ => .error s!"unknown rotation kind: {kind}"
      let actual ← actual
      if actual = expected then return ()
      else .error s!"{kind}({input}, {amount}): expected {expected}, got {actual}"
  | _ => .error s!"malformed oracle row: {line}"

def main (argv : List String) : IO UInt32 := do
  match argv with
  | [path] =>
      let text ← IO.FS.readFile path
      let rows := (text.splitOn "\n").filter (· ≠ "")
      for row in rows do
        match checkRow row with
        | .ok () => pure ()
        | .error message =>
            IO.eprintln message
            return 1
      IO.println s!"{rows.length} CompCert/Lean rotation cases match exactly"
      return 0
  | _ =>
      IO.eprintln "usage: rotationcheck ORACLE.tsv"
      return 2

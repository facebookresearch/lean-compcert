-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.X86_64OpLoad

/-!
Checks that every target operation, condition, and addressing mode occurring
in x86-64 CminorSel/RTL oracle files is accepted by the Lean x86 codec.

    lake env lean --run tools/x86opcheck.lean file.sexp [...]
-/

open CompCert

structure Counts where
  operations : Nat := 0
  conditions : Nat := 0
  addressings : Nat := 0

def Counts.add (a b : Counts) : Counts :=
  ⟨a.operations + b.operations, a.conditions + b.conditions,
    a.addressings + b.addressings⟩

private def child (xs : Array Sexp) (index : Nat) (kind : String) : Except String Sexp :=
  match xs[index]? with
  | some value => .ok value
  | none => .error s!"malformed {kind}: missing child {index}"

private def checkOwn (xs : Array Sexp) : Except String Counts := do
  match xs[0]? with
  | some (.atom "op") =>
      let _ ← X86_64OpLoad.decOperation (← child xs 1 "operation")
      return { operations := 1 }
  | some (.atom "cond") =>
      let _ ← X86_64OpLoad.decCondition (← child xs 1 "condition")
      return { conditions := 1 }
  | some (.atom "load") | some (.atom "store") =>
      let _ ← X86_64OpLoad.decAddressing (← child xs 2 "addressing")
      return { addressings := 1 }
  | _ => return {}

partial def checkSexp : Sexp → Except String Counts
  | .atom _ | .str _ => .ok {}
  | .node xs => do
      let mut counts ← checkOwn xs
      for item in xs do
        counts := counts.add (← checkSexp item)
      return counts

def main (argv : List String) : IO UInt32 := do
  if argv.isEmpty then
    IO.eprintln "x86opcheck: pass at least one CminorSel or RTL .sexp file"
    return 2
  let mut total : Counts := {}
  for path in argv do
    let text ← IO.FS.readFile path
    match Sexp.parse text with
    | .error message =>
        IO.eprintln s!"{path}: parse error: {message}"
        return 1
    | .ok sexp =>
        match checkSexp sexp with
        | .error message =>
            IO.eprintln s!"{path}: {message}"
            return 1
        | .ok counts =>
            total := total.add counts
            IO.println (s!"ok  {path}: {counts.operations} operations, " ++
              s!"{counts.conditions} conditions, {counts.addressings} addressings")
  IO.println (s!"total: {total.operations} operations, {total.conditions} conditions, " ++
    s!"{total.addressings} addressings")
  return 0

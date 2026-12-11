-- Derived from CompCert 3.17 (common/Switchaux.ml):
-- Copyright Institut National de Recherche en Informatique et en Automatique (INRIA)
-- and AbsInt Angewandte Informatik GmbH.
-- Lean port and modifications: Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.common.Switch

/-! Lean-only, no Rocq counterpart: port of the `common/Switchaux.ml` heuristic that builds
    jump tables; its result is checked by the proved validator `Switch.validate`. Untrusted. -/

/-! # Executable switch-table compilation -/

namespace CompCert.Switch

private def normalizeTable (table : table) : Switch.table × List Int :=
  table.foldl (fun (acc, keys) entry =>
    if keys.contains entry.1 then (acc, keys)
    else (entry :: acc, entry.1 :: keys)) ([], [])

private def insertByKey (entry : Int × Nat) : table → table
  | [] => [entry]
  | head :: tail =>
      if entry.1 ≤ head.1 then entry :: head :: tail
      else head :: insertByKey entry tail

private def sortByKey (table : table) : Switch.table :=
  table.foldr insertByKey []

private def buildTree (default : Nat) : Nat → table → Int → Int → comptree
  | 0, _, _, _ => .CTaction default
  | _ + 1, [], _, _ => .CTaction default
  | _ + 1, [(key, action)], minValue, maxValue =>
      if maxValue - minValue = 0 then .CTaction action
      else .CTifeq key action (.CTaction default)
  | _ + 1, [(key₁, action₁), (key₂, action₂)], minValue, maxValue =>
      .CTifeq key₁ action₁
        (if maxValue - minValue = 1 then .CTaction action₂
         else .CTifeq key₂ action₂ (.CTaction default))
  | _ + 1, [(key₁, action₁), (key₂, action₂), (key₃, action₃)],
      minValue, maxValue =>
      .CTifeq key₁ action₁ (.CTifeq key₂ action₂
        (if maxValue - minValue = 2 then .CTaction action₃
         else .CTifeq key₃ action₃ (.CTaction default)))
  | fuel + 1, table, minValue, maxValue =>
      let middle := table.length / 2
      let left := table.take middle
      let right := table.drop middle
      match right with
      | [] => .CTaction default
      | (pivot, _) :: _ =>
          .CTiflt pivot
            (buildTree default fuel left minValue (pivot - 1))
            (buildTree default fuel right pivot maxValue)

/-- `Switchaux.compile_switch_as_tree`. -/
def compileSwitchAsTree (modulus : Int) (default : Nat) (table : table) : comptree :=
  let sorted := sortByKey table
  buildTree default sorted.length sorted 0 modulus

private def setNth {A : Type} (value : A) : Nat → List A → List A
  | _, [] => []
  | 0, _ :: tail => value :: tail
  | index + 1, head :: tail => head :: setNth value index tail

/-- `Switchaux.compile_switch_as_jumptable`. `compileSwitch` establishes `minKey ≤ maxKey`. -/
def compileSwitchAsJumpTable (default : Nat) (table : table)
    (minKey maxKey : Int) : comptree :=
  let tableSize := (maxKey - minKey).toNat + 1
  let actions := table.foldl (fun actions (key, action) =>
    setNth action (key - minKey).toNat actions) (List.replicate tableSize default)
  .CTjumptable minKey (Int.ofNat tableSize) actions (.CTaction default)

private def maxArrayLength : Int := 18014398509481983

/-- `Switchaux.dense_enough` on a 64-bit OCaml host. -/
def denseEnough (numCases : Nat) (minKey maxKey : Int) : Bool :=
  let span := maxKey - minKey
  decide (7 ≤ numCases) &&
    decide (8 + span ≤ 4 * Int.ofNat numCases) &&
    decide (span < maxArrayLength)

private def minMaxKeys : List Int → Option (Int × Int)
  | [] => none
  | key :: keys => some (keys.foldl min key, keys.foldl max key)

/-- `Switchaux.compile_switch`: normalize duplicate keys, then a balanced comparison tree or
    a dense jump table. -/
def compileSwitch (modulus : Int) (default : Nat) (table : table) : comptree :=
  let (normalized, keys) := normalizeTable table
  match minMaxKeys keys with
  | none => .CTaction default
  | some (minKey, maxKey) =>
      if denseEnough normalized.length minKey maxKey then
        compileSwitchAsJumpTable default normalized minKey maxKey
      else
        compileSwitchAsTree modulus default normalized

end CompCert.Switch

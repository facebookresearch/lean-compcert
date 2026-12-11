-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lib.Floats

open CompCert

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

private def fixedHex (digits : Nat) (n : Nat) : String :=
  String.ofList ((List.range digits).reverse.map fun shift =>
    hexDigit ((n / (16 ^ shift)) % 16))

private def tag : Option Ordering → String
  | none => "none"
  | some .eq => "eq"
  | some .lt => "lt"
  | some .gt => "gt"

private def values64 : List UInt64 := [
  0x0000000000000000, 0x8000000000000000,
  0x0000000000000001, 0x8000000000000001,
  0x000fffffffffffff, 0x800fffffffffffff,
  0x0010000000000000, 0x8010000000000000,
  0x3fe0000000000000, 0xbfe0000000000000,
  0x3ff0000000000000, 0xbff0000000000000,
  0x7fefffffffffffff, 0xffefffffffffffff,
  0x7ff0000000000000, 0xfff0000000000000,
  0x7ff0000000000001, 0xfff0000000000001,
  0x7ff8000000000000, 0xfff8000000000000,
  0x7ff8123456789abc, 0xfff8123456789abc
]

private def values32 : List UInt32 := [
  0x00000000, 0x80000000, 0x00000001, 0x80000001,
  0x007fffff, 0x807fffff, 0x00800000, 0x80800000,
  0x3f000000, 0xbf000000, 0x3f800000, 0xbf800000,
  0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
  0x7f800001, 0xff800001, 0x7fc00000, 0xffc00000,
  0x7fc12345, 0xffc12345
]

private def emit64 (x y : UInt64) : IO Unit :=
  let result := Float.compare (.ofBits (BitVec.ofNat 64 x.toNat))
    (.ofBits (BitVec.ofNat 64 y.toNat))
  IO.println s!"64 {fixedHex 16 x.toNat} {fixedHex 16 y.toNat} {tag result}"

private def emit32 (x y : UInt32) : IO Unit :=
  let result := Float32.compare (.ofBits (BitVec.ofNat 32 x.toNat))
    (.ofBits (BitVec.ofNat 32 y.toNat))
  IO.println s!"32 {fixedHex 8 x.toNat} {fixedHex 8 y.toNat} {tag result}"

def main : IO Unit := do
  for x in values64 do for y in values64 do emit64 x y
  for x in values32 do for y in values32 do emit32 x y

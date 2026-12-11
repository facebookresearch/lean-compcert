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

private def curated64 : List UInt64 := [
  0x0000000000000000, 0x8000000000000000,
  0x0000000000000001, 0x8000000000000001,
  0x0007ffffffffffff, 0x8007ffffffffffff,
  0x000fffffffffffff, 0x800fffffffffffff,
  0x0010000000000000, 0x8010000000000000,
  0x0010000000000001, 0x8010000000000001,
  0x3fdfffffffffffff, 0xbfdfffffffffffff,
  0x3fe0000000000000, 0xbfe0000000000000,
  0x3ff0000000000000, 0xbff0000000000000,
  0x4000000000000000, 0xc000000000000000,
  0x7fefffffffffffff, 0xffefffffffffffff,
  0x7ff0000000000000, 0xfff0000000000000,
  0x7ff0000000000001, 0xfff0000000000001,
  0x7ff0000000012345, 0xfff0000000012345,
  0x7ff8000000000000, 0xfff8000000000000,
  0x7ff8123456789abc, 0xfff8123456789abc
]

private def curated32 : List UInt32 := [
  0x00000000, 0x80000000, 0x00000001, 0x80000001,
  0x003fffff, 0x803fffff, 0x007fffff, 0x807fffff,
  0x00800000, 0x80800000, 0x00800001, 0x80800001,
  0x3effffff, 0xbeffffff, 0x3f000000, 0xbf000000,
  0x3f800000, 0xbf800000, 0x40000000, 0xc0000000,
  0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
  0x7f800001, 0xff800001, 0x7f812345, 0xff812345,
  0x7fc00000, 0xffc00000, 0x7fc12345, 0xffc12345
]

private def random64 : Nat → UInt64 → List UInt64
  | 0, _ => []
  | n + 1, x =>
      let x' := x * 6364136223846793005 + 1442695040888963407
      x' :: random64 n x'

private def random32 : Nat → UInt32 → List UInt32
  | 0, _ => []
  | n + 1, x =>
      let x' := x * 1664525 + 1013904223
      x' :: random32 n x'

private def numerators64 := curated64 ++ random64 32 0x243f6a8885a308d3
private def numerators32 := curated32 ++ random32 32 0x243f6a88

private def probes64 : List UInt64 := [
  0x0000000000000000, 0x8000000000000000,
  0x0000000000000001, 0x8000000000000001,
  0x0008000000000000, 0x8008000000000000,
  0x000fffffffffffff, 0x800fffffffffffff,
  0x0010000000000001, 0x8010000000000001,
  0x3ff0000000000001, 0xbff0000000000001,
  0x7fe0000000000000, 0xffe0000000000000,
  0x7fe0000000000001, 0xffe0000000000001,
  0x7ff0000000000000, 0xfff0000000000000,
  0x7ff0000000000001, 0xfff8000000000000
]

private def probes32 : List UInt32 := [
  0x00000000, 0x80000000, 0x00000001, 0x80000001,
  0x00400000, 0x80400000, 0x007fffff, 0x807fffff,
  0x00800001, 0x80800001, 0x3f800001, 0xbf800001,
  0x7f000000, 0xff000000,
  0x7f000001, 0xff000001, 0x7f800000, 0xff800000,
  0x7f800001, 0xffc00000
]

private def check64 (divisorBits : UInt64) : IO Nat := do
  let divisor : CFloat := .ofBits (BitVec.ofNat 64 divisorBits.toNat)
  match Float.exactInverseBits divisor with
  | none =>
      IO.eprintln s!"expected accepted binary64 divisor {fixedHex 16 divisorBits.toNat}"
      return 1
  | some inverse =>
      for numeratorBits in numerators64 do
        let numerator : CFloat := .ofBits (BitVec.ofNat 64 numeratorBits.toNat)
        IO.println s!"64 {fixedHex 16 divisorBits.toNat} {fixedHex 16 inverse.bits.toNat} \
          {fixedHex 16 numeratorBits.toNat} {fixedHex 16 (CompCert.Float.div numerator divisor).bits.toNat} \
          {fixedHex 16 (CompCert.Float.mul numerator inverse).bits.toNat}"
      return 0

private def check32 (divisorBits : UInt32) : IO Nat := do
  let divisor : CFloat32 := .ofBits (BitVec.ofNat 32 divisorBits.toNat)
  match Float32.exactInverseBits divisor with
  | none =>
      IO.eprintln s!"expected accepted binary32 divisor {fixedHex 8 divisorBits.toNat}"
      return 1
  | some inverse =>
      for numeratorBits in numerators32 do
        let numerator : CFloat32 := .ofBits (BitVec.ofNat 32 numeratorBits.toNat)
        IO.println s!"32 {fixedHex 8 divisorBits.toNat} {fixedHex 8 inverse.bits.toNat} \
          {fixedHex 8 numeratorBits.toNat} {fixedHex 8 (CompCert.Float32.div numerator divisor).bits.toNat} \
          {fixedHex 8 (CompCert.Float32.mul numerator inverse).bits.toNat}"
      return 0

private def probe64 (bits : UInt64) : IO Unit :=
  let x : CFloat := .ofBits (BitVec.ofNat 64 bits.toNat)
  match Float.exactInverseBits x with
  | none => IO.println s!"64r {fixedHex 16 bits.toNat} none"
  | some y => IO.println s!"64r {fixedHex 16 bits.toNat} some {fixedHex 16 y.bits.toNat}"

private def probe32 (bits : UInt32) : IO Unit :=
  let x : CFloat32 := .ofBits (BitVec.ofNat 32 bits.toNat)
  match Float32.exactInverseBits x with
  | none => IO.println s!"32r {fixedHex 8 bits.toNat} none"
  | some y => IO.println s!"32r {fixedHex 8 bits.toNat} some {fixedHex 8 y.bits.toNat}"

def main : IO UInt32 := do
  let mut failures := 0
  for sign in [0, 1] do
    let signBits : UInt64 := if sign == 0 then 0 else 0x8000000000000000
    for exp in [1:2046] do
      failures := failures + (← check64 (signBits ||| (UInt64.ofNat exp <<< 52)))
  for sign in [0, 1] do
    let signBits : UInt32 := if sign == 0 then 0 else 0x80000000
    for exp in [1:254] do
      failures := failures + (← check32 (signBits ||| (UInt32.ofNat exp <<< 23)))
  for bits in probes64 do probe64 bits
  for bits in probes32 do probe32 bits
  return if failures == 0 then 0 else 1

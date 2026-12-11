-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lib.Floats

/-! Bit-exact checks for CompCert x86-64's floating-point policy. -/

namespace CompCert.X86_64.FloatTests

example : Archi.default_nan_64 = (true, 1 <<< 51) := rfl
example : Archi.default_nan_32 = (true, 1 <<< 22) := rfl
example : Archi.float_of_single_preserves_sNaN = false := rfl
example : Archi.float_conversion_default_nan = false := rfl

example : (Float.to_bits Float.defaultNaN) = (0xfff8000000000000 : I64) := rfl
example : (Float32.to_bits Float32.defaultNaN) = (0xffc00000 : I32) := rfl

-- Unlike AArch64, x86-64 keeps the first quiet NaN even when a signaling NaN
-- follows it.
example : Float.chooseNaN [(false, 0x8000000000001), (true, 2)] =
    (false, 0x8000000000001) := rfl
example : Float32.chooseNaN [(false, 0x400001), (true, 2)] =
    (false, 0x400001) := rfl

private def first64 : CFloat := .ofBits 0x7ff8000000000001
private def second64 : CFloat := .ofBits 0xfff0000000000002
private def first32 : CFloat32 := .ofBits 0x7fc00001
private def second32 : CFloat32 := .ofBits 0xff800002

example : (Float.to_bits (Float.binopNaN first64 second64)) =
    (0x7ff8000000000001 : I64) := rfl
example : (Float32.to_bits (Float32.binopNaN first32 second32)) =
    (0x7fc00001 : I32) := rfl

-- An invalid operation with no NaN operand uses the negative default NaN.
example : (Float.to_bits (Float.binopNaN Float.zero Float.zero)) =
    (0xfff8000000000000 : I64) := rfl
example : (Float32.to_bits (Float32.binopNaN Float32.zero Float32.zero)) =
    (0xffc00000 : I32) := rfl

-- `float_of_single_preserves_sNaN = false`: retain sign and expanded payload,
-- but set the binary64 quiet bit.
example : (Float.to_bits (Float.of_single (.ofBits 0xff812345))) =
    (0xfff82468a0000000 : I64) := rfl

-- Narrowing first quiets the binary64 payload, then shifts it right by 29 and
-- quiets the binary32 payload.
example : (Float32.to_bits (Float.to_single (.ofBits 0xfff8123456789abc))) =
    (0xffc091a2 : I32) := rfl

end CompCert.X86_64.FloatTests

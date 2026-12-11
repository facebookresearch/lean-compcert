-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.common.Events
import CompCert.x86.Builtins1

/-! Exact executable and proof-interface checks for `x86/Builtins1.v`, over Rocq's names
(`Builtins.lookup_builtin_function`, `Builtins.builtin_function_sem`, `Events.known_builtin_ok`;
port-wd-core, wave D: no compatibility module). -/

namespace CompCert.X86_64.BuiltinTests

private def floatSig : AST.signature := AST.signature.mk' [.Xfloat, .Xfloat] .Xfloat
private def one : CFloat := .ofBits 0x3ff0000000000000
private def two : CFloat := .ofBits 0x4000000000000000
private def positiveZero : CFloat := .ofBits 0x0000000000000000
private def negativeZero : CFloat := .ofBits 0x8000000000000000
private def firstNaN : CFloat := .ofBits 0x7ff8000000000011
private def secondNaN : CFloat := .ofBits 0xfff8000000000022

private abbrev fmin : Builtins.builtin_function := .BI_platform .BI_fmin
private abbrev fmax : Builtins.builtin_function := .BI_platform .BI_fmax

example : Builtins.lookup_builtin_function "__builtin_fmin" floatSig = some fmin := rfl
example : Builtins.lookup_builtin_function "__builtin_fmax" floatSig = some fmax := rfl
example : Builtins.lookup_builtin_function "__builtin_fmin"
    (AST.signature.mk' [.Xsingle, .Xsingle] .Xsingle) = none := rfl
example (S : ExtSpec) : Events.builtin_or_external_sem S "__builtin_fmin" floatSig =
    Events.known_builtin_sem fmin := rfl
example (S : ExtSpec) : Events.builtin_or_external_sem S "__builtin_fmax" floatSig =
    Events.known_builtin_sem fmax := rfl

example : (Builtins.builtin_function_sem fmin).bs_sem [.Vfloat two, .Vfloat one] =
    some (.Vfloat one) := rfl
example : (Builtins.builtin_function_sem fmax).bs_sem [.Vfloat one, .Vfloat two] =
    some (.Vfloat two) := rfl
example : (Builtins.builtin_function_sem fmin).bs_sem [.Vint 0, .Vfloat two] =
    some .Vundef := rfl
example : (Builtins.builtin_function_sem fmax).bs_sem [.Vfloat one] = none := rfl

-- CompCert's x86 definitions select the second operand for equality.
example : (Builtins.builtin_function_sem fmin).bs_sem [.Vfloat positiveZero, .Vfloat negativeZero] =
    some (.Vfloat negativeZero) := rfl
example : (Builtins.builtin_function_sem fmax).bs_sem [.Vfloat negativeZero, .Vfloat positiveZero] =
    some (.Vfloat positiveZero) := rfl

-- An unordered comparison also selects the second operand, without quieting
-- or otherwise rewriting its NaN payload.
example : (Builtins.builtin_function_sem fmin).bs_sem [.Vfloat firstNaN, .Vfloat two] =
    some (.Vfloat two) := rfl
example : (Builtins.builtin_function_sem fmax).bs_sem [.Vfloat one, .Vfloat secondNaN] =
    some (.Vfloat secondNaN) := rfl
example : (Builtins.builtin_function_sem fmin).bs_sem [.Vfloat firstNaN, .Vfloat secondNaN] =
    some (.Vfloat secondNaN) := rfl

-- The Events route carries all of CompCert's contracts (`extcall_properties`, over Rocq's
-- relations), not merely an isolated executable implementation.
example : Events.extcall_properties (Events.known_builtin_sem fmin)
    (Builtins.builtin_function_sig fmin) := Events.known_builtin_ok fmin
example : Events.extcall_properties (Events.known_builtin_sem fmax)
    (Builtins.builtin_function_sig fmax) := Events.known_builtin_ok fmax

end CompCert.X86_64.BuiltinTests

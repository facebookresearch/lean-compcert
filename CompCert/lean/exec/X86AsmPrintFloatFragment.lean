-- Derived from CompCert 3.17 (x86/TargetPrinter.ml):
-- Copyright Institut National de Recherche en Informatique et en Automatique (INRIA)
-- and AbsInt Angewandte Informatik GmbH.
-- Lean port and modifications: Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.x86.Asm

/-! Lean-only, no Rocq counterpart: GNU x86-64 printer fragment for scalar floating-point
    instructions. Outside the theorem. -/

/-!
# GNU x86-64 printer fragment for scalar floating-point instructions

Fail-closed, mirroring the operand order and mnemonics of `x86/TargetPrinter.ml`. Address rendering
comes from the caller, so the fragment is shared by printers with different symbol policies.
Floating literals materialize through the scratch register `%r11` (saved and restored);
instructions needing global mask symbols fall outside this fragment.
-/

namespace CompCert.X86AsmPrintFloatFragment


def freg : Asm.freg → String
  | .XMM0 => "%xmm0" | .XMM1 => "%xmm1"
  | .XMM2 => "%xmm2" | .XMM3 => "%xmm3"
  | .XMM4 => "%xmm4" | .XMM5 => "%xmm5"
  | .XMM6 => "%xmm6" | .XMM7 => "%xmm7"
  | .XMM8 => "%xmm8" | .XMM9 => "%xmm9"
  | .XMM10 => "%xmm10" | .XMM11 => "%xmm11"
  | .XMM12 => "%xmm12" | .XMM13 => "%xmm13"
  | .XMM14 => "%xmm14" | .XMM15 => "%xmm15"

private def ireg32 : Asm.ireg → String
  | .RAX => "%eax" | .RBX => "%ebx" | .RCX => "%ecx" | .RDX => "%edx"
  | .RSI => "%esi" | .RDI => "%edi" | .RBP => "%ebp" | .RSP => "%esp"
  | .R8 => "%r8d" | .R9 => "%r9d" | .R10 => "%r10d" | .R11 => "%r11d"
  | .R12 => "%r12d" | .R13 => "%r13d" | .R14 => "%r14d" | .R15 => "%r15d"

private def ireg64 : Asm.ireg → String
  | .RAX => "%rax" | .RBX => "%rbx" | .RCX => "%rcx" | .RDX => "%rdx"
  | .RSI => "%rsi" | .RDI => "%rdi" | .RBP => "%rbp" | .RSP => "%rsp"
  | .R8 => "%r8" | .R9 => "%r9" | .R10 => "%r10" | .R11 => "%r11"
  | .R12 => "%r12" | .R13 => "%r13" | .R14 => "%r14" | .R15 => "%r15"

private def line (mnemonic source destination : String) : String :=
  "\t" ++ mnemonic ++ "\t" ++ source ++ ", " ++ destination ++ "\n"

private def unaryLine (mnemonic operand : String) : String :=
  "\t" ++ mnemonic ++ "\t" ++ operand ++ "\n"

/-- Print the scalar floating-point subset, with no literal pool or global masks. `none`
    means the instruction belongs to another fragment; address-rendering failures propagate. -/
def printInstruction (address : Asm.addrmode → Except String String) :
    Asm.instruction → Except String (Option String)
  | .Pmovsd_ff destination source =>
      pure <| some <| line "movapd" (freg source) (freg destination)
  | .Pmovsd_fi destination value =>
      pure <| some <|
        unaryLine "pushq" "%r11" ++
        line "movabsq" s!"${Wrd.signed (Float.to_bits value)}" "%r11" ++
        line "movq" "%r11" (freg destination) ++
        unaryLine "popq" "%r11"
  | .Pmovsd_fm destination addr => do
      pure <| some <| line "movsd" (← address addr) (freg destination)
  | .Pmovsd_mf addr source => do
      pure <| some <| line "movsd" (freg source) (← address addr)
  | .Pmovss_fm destination addr => do
      pure <| some <| line "movss" (← address addr) (freg destination)
  | .Pmovss_mf addr source => do
      pure <| some <| line "movss" (freg source) (← address addr)
  | .Pmovss_fi destination value =>
      pure <| some <|
        unaryLine "pushq" "%r11" ++
        line "movl" s!"${Wrd.signed (Float32.to_bits value)}" "%r11d" ++
        line "movd" "%r11d" (freg destination) ++
        unaryLine "popq" "%r11"
  | .Pmovsd_fm_a destination addr => do
      pure <| some <| line "movsd" (← address addr) (freg destination)
  | .Pmovsd_mf_a addr source => do
      pure <| some <| line "movsd" (freg source) (← address addr)

  | .Pcvtsd2ss_ff destination source =>
      pure <| some <| line "cvtsd2ss" (freg source) (freg destination)
  | .Pcvtss2sd_ff destination source =>
      pure <| some <| line "cvtss2sd" (freg source) (freg destination)
  | .Pcvttsd2si_rf destination source =>
      pure <| some <| line "cvttsd2si" (freg source) (ireg32 destination)
  | .Pcvtsi2sd_fr destination source =>
      pure <| some <| line "cvtsi2sd" (ireg32 source) (freg destination)
  | .Pcvttss2si_rf destination source =>
      pure <| some <| line "cvttss2si" (freg source) (ireg32 destination)
  | .Pcvtsi2ss_fr destination source =>
      pure <| some <| line "cvtsi2ss" (ireg32 source) (freg destination)
  | .Pcvttsd2sl_rf destination source =>
      pure <| some <| line "cvttsd2si" (freg source) (ireg64 destination)
  | .Pcvtsl2sd_fr destination source =>
      pure <| some <| line "cvtsi2sdq" (ireg64 source) (freg destination)
  | .Pcvttss2sl_rf destination source =>
      pure <| some <| line "cvttss2si" (freg source) (ireg64 destination)
  | .Pcvtsl2ss_fr destination source =>
      pure <| some <| line "cvtsi2ssq" (ireg64 source) (freg destination)

  | .Paddd_ff destination source =>
      pure <| some <| line "addsd" (freg source) (freg destination)
  | .Psubd_ff destination source =>
      pure <| some <| line "subsd" (freg source) (freg destination)
  | .Pmuld_ff destination source =>
      pure <| some <| line "mulsd" (freg source) (freg destination)
  | .Pdivd_ff destination source =>
      pure <| some <| line "divsd" (freg source) (freg destination)
  | .Pcomisd_ff left right =>
      pure <| some <| line "comisd" (freg right) (freg left)
  | .Pxorpd_f destination =>
      pure <| some <| line "xorpd" (freg destination) (freg destination)

  | .Padds_ff destination source =>
      pure <| some <| line "addss" (freg source) (freg destination)
  | .Psubs_ff destination source =>
      pure <| some <| line "subss" (freg source) (freg destination)
  | .Pmuls_ff destination source =>
      pure <| some <| line "mulss" (freg source) (freg destination)
  | .Pdivs_ff destination source =>
      pure <| some <| line "divss" (freg source) (freg destination)
  | .Pcomiss_ff left right =>
      pure <| some <| line "comiss" (freg right) (freg left)
  | .Pxorps_f destination =>
      -- Deliberately `xorpd`, as in CompCert's printer.
      pure <| some <| line "xorpd" (freg destination) (freg destination)
  | .Pmaxsd destination source =>
      pure <| some <| line "maxsd" (freg source) (freg destination)
  | .Pminsd destination source =>
      pure <| some <| line "minsd" (freg source) (freg destination)
  | _ => pure none

end CompCert.X86AsmPrintFloatFragment

import CompCert.lean.exec.CminorLoad
import CompCert.lean.exec.X86_64OpLoad
import CompCert.x86.Asm

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Decoder for the canonical x86-64 `Asm` s-expression format. -/

namespace CompCert.AsmLoad

open Sexp Load
private abbrev M := Except String

def decIreg (e : Sexp) : M Asm.ireg := do
  match ← expectAtom e with
  | "rax" => return .RAX | "rbx" => return .RBX
  | "rcx" => return .RCX | "rdx" => return .RDX
  | "rsi" => return .RSI | "rdi" => return .RDI
  | "rbp" => return .RBP | "rsp" => return .RSP
  | "r8" => return .R8 | "r9" => return .R9
  | "r10" => return .R10 | "r11" => return .R11
  | "r12" => return .R12 | "r13" => return .R13
  | "r14" => return .R14 | "r15" => return .R15
  | tag => .error s!"unknown x86 integer register '{tag}'"

def decFreg (e : Sexp) : M Asm.freg := do
  match ← expectAtom e with
  | "xmm0" => return .XMM0 | "xmm1" => return .XMM1
  | "xmm2" => return .XMM2 | "xmm3" => return .XMM3
  | "xmm4" => return .XMM4 | "xmm5" => return .XMM5
  | "xmm6" => return .XMM6 | "xmm7" => return .XMM7
  | "xmm8" => return .XMM8 | "xmm9" => return .XMM9
  | "xmm10" => return .XMM10 | "xmm11" => return .XMM11
  | "xmm12" => return .XMM12 | "xmm13" => return .XMM13
  | "xmm14" => return .XMM14 | "xmm15" => return .XMM15
  | tag => .error s!"unknown x86 floating-point register '{tag}'"

def decCrbit (e : Sexp) : M Asm.crbit := do
  match ← expectAtom e with
  | "zf" => return .ZF | "cf" => return .CF | "pf" => return .PF
  | "sf" => return .SF | "of" => return .OF
  | tag => .error s!"unknown x86 condition-register bit '{tag}'"

def decPreg (e : Sexp) : M Asm.preg := do
  let xs := args e
  match ← head e with
  | "pc" => return .PC
  | "ir" => return .IR (← decIreg (← nth xs 0))
  | "fr" => return .FR (← decFreg (← nth xs 0))
  | "st0" => return .ST0
  | "cr" => return .CR (← decCrbit (← nth xs 0))
  | "ra" => return .RA
  | tag => .error s!"unknown x86 processor register '{tag}'"

private def decI32 (e : Sexp) : M I32 := do
  return Wrd.repr 32 (← toInt e)

private def decI64 (e : Sexp) : M I64 := do
  return Wrd.repr 64 (← toInt e)

private def decPtrofs (e : Sexp) : M Ptrofs := do
  return Ptrofs.repr (← toInt e)

private def decIndex (e : Sexp) : M (Asm.ireg × Int) := do
  let xs ← tagged "index" e
  return (← decIreg (← nth xs 0), ← toInt (← nth xs 1))

private def decAddrConst (e : Sexp) : M (Sum Int (AST.ident × Ptrofs)) := do
  let xs := args e
  match ← head e with
  | "imm" => return .inl (← toInt (← nth xs 0))
  | "symbol" => return .inr (← decPos (← nth xs 0), ← decPtrofs (← nth xs 1))
  | tag => .error s!"unknown x86 address constant '{tag}'"

def decAddrmode (e : Sexp) : M Asm.addrmode := do
  let xs ← tagged "addrmode" e
  return { base := ← decOption decIreg (← nth xs 0)
           ofs := ← decOption decIndex (← nth xs 1)
           const := ← decAddrConst (← nth xs 2) }

def decTestcond (e : Sexp) : M Asm.testcond := do
  match ← expectAtom e with
  | "e" => return .Cond_e | "ne" => return .Cond_ne
  | "b" => return .Cond_b | "be" => return .Cond_be
  | "ae" => return .Cond_ae | "a" => return .Cond_a
  | "l" => return .Cond_l | "le" => return .Cond_le
  | "ge" => return .Cond_ge | "g" => return .Cond_g
  | "p" => return .Cond_p | "np" => return .Cond_np
  | tag => .error s!"unknown x86 test condition '{tag}'"

def decInstruction (e : Sexp) : M Asm.instruction := do
  let xs := args e
  match ← head e with
  | "mov_rr" => return .Pmov_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "movl_ri" => return .Pmovl_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "movq_ri" => return .Pmovq_ri (← decIreg (← nth xs 0)) (← decI64 (← nth xs 1))
  | "mov_rs" => return .Pmov_rs (← decIreg (← nth xs 0)) (← decPos (← nth xs 1))
  | "movl_rm" => return .Pmovl_rm (← decIreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "movq_rm" => return .Pmovq_rm (← decIreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "movl_mr" => return .Pmovl_mr (← decAddrmode (← nth xs 0)) (← decIreg (← nth xs 1))
  | "movq_mr" => return .Pmovq_mr (← decAddrmode (← nth xs 0)) (← decIreg (← nth xs 1))
  | "movsd_ff" => return .Pmovsd_ff (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "movsd_fi" => return .Pmovsd_fi (← decFreg (← nth xs 0)) (CFloat.ofBits (← decI64 (← nth xs 1)))
  | "movsd_fm" => return .Pmovsd_fm (← decFreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "movsd_mf" => return .Pmovsd_mf (← decAddrmode (← nth xs 0)) (← decFreg (← nth xs 1))
  | "movss_fi" => return .Pmovss_fi (← decFreg (← nth xs 0)) (CFloat32.ofBits (← decI32 (← nth xs 1)))
  | "movss_fm" => return .Pmovss_fm (← decFreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "movss_mf" => return .Pmovss_mf (← decAddrmode (← nth xs 0)) (← decFreg (← nth xs 1))
  | "fldl_m" => return .Pfldl_m (← decAddrmode (← nth xs 0))
  | "fstpl_m" => return .Pfstpl_m (← decAddrmode (← nth xs 0))
  | "flds_m" => return .Pflds_m (← decAddrmode (← nth xs 0))
  | "fstps_m" => return .Pfstps_m (← decAddrmode (← nth xs 0))
  | "movb_mr" => return .Pmovb_mr (← decAddrmode (← nth xs 0)) (← decIreg (← nth xs 1))
  | "movw_mr" => return .Pmovw_mr (← decAddrmode (← nth xs 0)) (← decIreg (← nth xs 1))
  | "movzb_rr" => return .Pmovzb_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "movzb_rm" => return .Pmovzb_rm (← decIreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "movsb_rr" => return .Pmovsb_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "movsb_rm" => return .Pmovsb_rm (← decIreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "movzw_rr" => return .Pmovzw_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "movzw_rm" => return .Pmovzw_rm (← decIreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "movsw_rr" => return .Pmovsw_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "movsw_rm" => return .Pmovsw_rm (← decIreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "movzl_rr" => return .Pmovzl_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "movsl_rr" => return .Pmovsl_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "movls_rr" => return .Pmovls_rr (← decIreg (← nth xs 0))
  | "cvtsd2ss_ff" => return .Pcvtsd2ss_ff (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "cvtss2sd_ff" => return .Pcvtss2sd_ff (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "cvttsd2si_rf" => return .Pcvttsd2si_rf (← decIreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "cvtsi2sd_fr" => return .Pcvtsi2sd_fr (← decFreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "cvttss2si_rf" => return .Pcvttss2si_rf (← decIreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "cvtsi2ss_fr" => return .Pcvtsi2ss_fr (← decFreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "cvttsd2sl_rf" => return .Pcvttsd2sl_rf (← decIreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "cvtsl2sd_fr" => return .Pcvtsl2sd_fr (← decFreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "cvttss2sl_rf" => return .Pcvttss2sl_rf (← decIreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "cvtsl2ss_fr" => return .Pcvtsl2ss_fr (← decFreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "leal" => return .Pleal (← decIreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "leaq" => return .Pleaq (← decIreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "negl" => return .Pnegl (← decIreg (← nth xs 0))
  | "negq" => return .Pnegq (← decIreg (← nth xs 0))
  | "addl_ri" => return .Paddl_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "addq_ri" => return .Paddq_ri (← decIreg (← nth xs 0)) (← decI64 (← nth xs 1))
  | "subl_rr" => return .Psubl_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "subq_rr" => return .Psubq_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "imull_rr" => return .Pimull_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "imulq_rr" => return .Pimulq_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "imull_ri" => return .Pimull_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "imulq_ri" => return .Pimulq_ri (← decIreg (← nth xs 0)) (← decI64 (← nth xs 1))
  | "imull_r" => return .Pimull_r (← decIreg (← nth xs 0))
  | "imulq_r" => return .Pimulq_r (← decIreg (← nth xs 0))
  | "mull_r" => return .Pmull_r (← decIreg (← nth xs 0))
  | "mulq_r" => return .Pmulq_r (← decIreg (← nth xs 0))
  | "cltd" => return .Pcltd | "cqto" => return .Pcqto
  | "divl" => return .Pdivl (← decIreg (← nth xs 0))
  | "divq" => return .Pdivq (← decIreg (← nth xs 0))
  | "idivl" => return .Pidivl (← decIreg (← nth xs 0))
  | "idivq" => return .Pidivq (← decIreg (← nth xs 0))
  | "andl_rr" => return .Pandl_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "andq_rr" => return .Pandq_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "andl_ri" => return .Pandl_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "andq_ri" => return .Pandq_ri (← decIreg (← nth xs 0)) (← decI64 (← nth xs 1))
  | "orl_rr" => return .Porl_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "orq_rr" => return .Porq_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "orl_ri" => return .Porl_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "orq_ri" => return .Porq_ri (← decIreg (← nth xs 0)) (← decI64 (← nth xs 1))
  | "xorl_r" => return .Pxorl_r (← decIreg (← nth xs 0))
  | "xorq_r" => return .Pxorq_r (← decIreg (← nth xs 0))
  | "xorl_rr" => return .Pxorl_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "xorq_rr" => return .Pxorq_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "xorl_ri" => return .Pxorl_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "xorq_ri" => return .Pxorq_ri (← decIreg (← nth xs 0)) (← decI64 (← nth xs 1))
  | "notl" => return .Pnotl (← decIreg (← nth xs 0))
  | "notq" => return .Pnotq (← decIreg (← nth xs 0))
  | "sall_rcl" => return .Psall_rcl (← decIreg (← nth xs 0))
  | "salq_rcl" => return .Psalq_rcl (← decIreg (← nth xs 0))
  | "sall_ri" => return .Psall_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "salq_ri" => return .Psalq_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "shrl_rcl" => return .Pshrl_rcl (← decIreg (← nth xs 0))
  | "shrq_rcl" => return .Pshrq_rcl (← decIreg (← nth xs 0))
  | "shrl_ri" => return .Pshrl_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "shrq_ri" => return .Pshrq_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "sarl_rcl" => return .Psarl_rcl (← decIreg (← nth xs 0))
  | "sarq_rcl" => return .Psarq_rcl (← decIreg (← nth xs 0))
  | "sarl_ri" => return .Psarl_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "sarq_ri" => return .Psarq_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "shld_ri" => return .Pshld_ri (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1)) (← decI32 (← nth xs 2))
  | "rorl_ri" => return .Prorl_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "rorq_ri" => return .Prorq_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "cmpl_rr" => return .Pcmpl_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "cmpq_rr" => return .Pcmpq_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "cmpl_ri" => return .Pcmpl_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "cmpq_ri" => return .Pcmpq_ri (← decIreg (← nth xs 0)) (← decI64 (← nth xs 1))
  | "testl_rr" => return .Ptestl_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "testq_rr" => return .Ptestq_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "testl_ri" => return .Ptestl_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "testq_ri" => return .Ptestq_ri (← decIreg (← nth xs 0)) (← decI64 (← nth xs 1))
  | "cmov" => return .Pcmov (← decTestcond (← nth xs 0)) (← decIreg (← nth xs 1)) (← decIreg (← nth xs 2))
  | "setcc" => return .Psetcc (← decTestcond (← nth xs 0)) (← decIreg (← nth xs 1))
  | "addd_ff" => return .Paddd_ff (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "subd_ff" => return .Psubd_ff (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "muld_ff" => return .Pmuld_ff (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "divd_ff" => return .Pdivd_ff (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "negd" => return .Pnegd (← decFreg (← nth xs 0))
  | "absd" => return .Pabsd (← decFreg (← nth xs 0))
  | "comisd_ff" => return .Pcomisd_ff (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "xorpd_f" => return .Pxorpd_f (← decFreg (← nth xs 0))
  | "adds_ff" => return .Padds_ff (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "subs_ff" => return .Psubs_ff (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "muls_ff" => return .Pmuls_ff (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "divs_ff" => return .Pdivs_ff (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "negs" => return .Pnegs (← decFreg (← nth xs 0))
  | "abss" => return .Pabss (← decFreg (← nth xs 0))
  | "comiss_ff" => return .Pcomiss_ff (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "xorps_f" => return .Pxorps_f (← decFreg (← nth xs 0))
  | "jmp_l" => return .Pjmp_l (← decPos (← nth xs 0))
  | "jmp_s" => return .Pjmp_s (← decPos (← nth xs 0)) (← decSignature (← nth xs 1))
  | "jmp_r" => return .Pjmp_r (← decIreg (← nth xs 0)) (← decSignature (← nth xs 1))
  | "jcc" => return .Pjcc (← decTestcond (← nth xs 0)) (← decPos (← nth xs 1))
  | "jcc2" => return .Pjcc2 (← decTestcond (← nth xs 0)) (← decTestcond (← nth xs 1)) (← decPos (← nth xs 2))
  | "jmptbl" => return .Pjmptbl (← decIreg (← nth xs 0)) (← mapList decPos (← nth xs 1))
  | "call_s" => return .Pcall_s (← decPos (← nth xs 0)) (← decSignature (← nth xs 1))
  | "call_r" => return .Pcall_r (← decIreg (← nth xs 0)) (← decSignature (← nth xs 1))
  | "ret" => return .Pret
  | "mov_rm_a" => return .Pmov_rm_a (← decIreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "mov_mr_a" => return .Pmov_mr_a (← decAddrmode (← nth xs 0)) (← decIreg (← nth xs 1))
  | "movsd_fm_a" => return .Pmovsd_fm_a (← decFreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "movsd_mf_a" => return .Pmovsd_mf_a (← decAddrmode (← nth xs 0)) (← decFreg (← nth xs 1))
  | "label" => return .Plabel (← decPos (← nth xs 0))
  | "allocframe" => return .Pallocframe (← toInt (← nth xs 0)) (← decPtrofs (← nth xs 1)) (← decPtrofs (← nth xs 2))
  | "freeframe" => return .Pfreeframe (← toInt (← nth xs 0)) (← decPtrofs (← nth xs 1)) (← decPtrofs (← nth xs 2))
  | "builtin" => return (.Pbuiltin (← decExtFun (← nth xs 0))
      (← mapList (X86_64OpLoad.decBuiltinArg decPreg) (← nth xs 1))
      (← X86_64OpLoad.decBuiltinRes decPreg (← nth xs 2)))
  | "adcl_ri" => return .Padcl_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "adcl_rr" => return .Padcl_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "addl_mi" => return .Paddl_mi (← decAddrmode (← nth xs 0)) (← decI32 (← nth xs 1))
  | "addl_rr" => return .Paddl_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "bsfl" => return .Pbsfl (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "bsfq" => return .Pbsfq (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "bsrl" => return .Pbsrl (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "bsrq" => return .Pbsrq (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "bswap64" => return .Pbswap64 (← decIreg (← nth xs 0))
  | "bswap32" => return .Pbswap32 (← decIreg (← nth xs 0))
  | "bswap16" => return .Pbswap16 (← decIreg (← nth xs 0))
  | "cfi_adjust" => return .Pcfi_adjust (← decI32 (← nth xs 0))
  | "fmadd132" => return .Pfmadd132 (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1)) (← decFreg (← nth xs 2))
  | "fmadd213" => return .Pfmadd213 (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1)) (← decFreg (← nth xs 2))
  | "fmadd231" => return .Pfmadd231 (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1)) (← decFreg (← nth xs 2))
  | "fmsub132" => return .Pfmsub132 (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1)) (← decFreg (← nth xs 2))
  | "fmsub213" => return .Pfmsub213 (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1)) (← decFreg (← nth xs 2))
  | "fmsub231" => return .Pfmsub231 (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1)) (← decFreg (← nth xs 2))
  | "fnmadd132" => return .Pfnmadd132 (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1)) (← decFreg (← nth xs 2))
  | "fnmadd213" => return .Pfnmadd213 (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1)) (← decFreg (← nth xs 2))
  | "fnmadd231" => return .Pfnmadd231 (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1)) (← decFreg (← nth xs 2))
  | "fnmsub132" => return .Pfnmsub132 (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1)) (← decFreg (← nth xs 2))
  | "fnmsub213" => return .Pfnmsub213 (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1)) (← decFreg (← nth xs 2))
  | "fnmsub231" => return .Pfnmsub231 (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1)) (← decFreg (← nth xs 2))
  | "maxsd" => return .Pmaxsd (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "minsd" => return .Pminsd (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "movb_rm" => return .Pmovb_rm (← decIreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "movq_rf" => return .Pmovq_rf (← decIreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "movsq_mr" => return .Pmovsq_mr (← decAddrmode (← nth xs 0)) (← decFreg (← nth xs 1))
  | "movsq_rm" => return .Pmovsq_rm (← decFreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "movsb" => return .Pmovsb | "movsw" => return .Pmovsw
  | "movw_rm" => return .Pmovw_rm (← decIreg (← nth xs 0)) (← decAddrmode (← nth xs 1))
  | "nop" => return .Pnop | "rep_movsl" => return .Prep_movsl
  | "sbbl_rr" => return .Psbbl_rr (← decIreg (← nth xs 0)) (← decIreg (← nth xs 1))
  | "sqrtsd" => return .Psqrtsd (← decFreg (← nth xs 0)) (← decFreg (← nth xs 1))
  | "subl_ri" => return .Psubl_ri (← decIreg (← nth xs 0)) (← decI32 (← nth xs 1))
  | "subq_ri" => return .Psubq_ri (← decIreg (← nth xs 0)) (← decI64 (← nth xs 1))
  | tag => .error s!"unknown x86 assembly instruction '{tag}'"

def decFunction (e : Sexp) : M Asm.function := do
  let xs ← tagged "fn" e
  return { fn_sig := ← decSignature (← nth xs 0)
           fn_code := ← mapList decInstruction (← nth xs 1) }

def decFundef (e : Sexp) : M Asm.fundef := do
  let xs := args e
  match ← head e with
  | "internal" => return .Internal (← decFunction (← nth xs 0))
  | "external" => return .External (← decExtFun (← nth xs 0))
  | tag => .error s!"unknown Asm fundef '{tag}'"

def decGlobdef (e : Sexp) : M (AST.ident × AST.globdef Asm.fundef Unit) := do
  let xs := args e
  match ← head e with
  | "gfun" => return (← decPos (← nth xs 0), .Gfun (← decFundef (← nth xs 1)))
  | "gvar" => return (← decPos (← nth xs 0), .Gvar (← CminorLoad.decGlobvar (← nth xs 1)))
  | tag => .error s!"unknown Asm global definition '{tag}'"

def decProgram (e : Sexp) : M Asm.program := do
  let xs ← tagged "asm" e
  let defs ← mapList decGlobdef (← nth (← tagged "defs" (← nth xs 0)) 0)
  let pubs ← mapList decPos (← nth (← tagged "public" (← nth xs 1)) 0)
  let main ← decPos (← nth (← tagged "main" (← nth xs 2)) 0)
  return { prog_defs := defs, prog_public := pubs, prog_main := main }

def loadString (text : String) : M Asm.program := do
  decProgram (← Sexp.parse text)

end CompCert.AsmLoad

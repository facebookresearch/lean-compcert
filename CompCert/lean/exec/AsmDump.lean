import CompCert.lean.exec.AsmLoad
import CompCert.lean.exec.CminorDump
import CompCert.lean.exec.X86_64OpDump

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-! Canonical encoder for CompCert's x86-64 `Asm` AST. -/

namespace CompCert.AsmDump

open Dump

def ireg : Asm.ireg → Sexp
  | .RAX => a "rax" | .RBX => a "rbx" | .RCX => a "rcx" | .RDX => a "rdx"
  | .RSI => a "rsi" | .RDI => a "rdi" | .RBP => a "rbp" | .RSP => a "rsp"
  | .R8 => a "r8" | .R9 => a "r9" | .R10 => a "r10" | .R11 => a "r11"
  | .R12 => a "r12" | .R13 => a "r13" | .R14 => a "r14" | .R15 => a "r15"

def freg : Asm.freg → Sexp
  | .XMM0 => a "xmm0" | .XMM1 => a "xmm1" | .XMM2 => a "xmm2" | .XMM3 => a "xmm3"
  | .XMM4 => a "xmm4" | .XMM5 => a "xmm5" | .XMM6 => a "xmm6" | .XMM7 => a "xmm7"
  | .XMM8 => a "xmm8" | .XMM9 => a "xmm9" | .XMM10 => a "xmm10" | .XMM11 => a "xmm11"
  | .XMM12 => a "xmm12" | .XMM13 => a "xmm13" | .XMM14 => a "xmm14" | .XMM15 => a "xmm15"

def crbit : Asm.crbit → Sexp
  | .ZF => a "zf" | .CF => a "cf" | .PF => a "pf" | .SF => a "sf" | .OF => a "of"

def preg : Asm.preg → Sexp
  | .PC => a "pc"
  | .IR r => node "ir" [ireg r]
  | .FR r => node "fr" [freg r]
  | .ST0 => a "st0"
  | .CR b => node "cr" [crbit b]
  | .RA => a "ra"

private def index (x : Asm.ireg × Int) : Sexp := node "index" [ireg x.1, zi x.2]

private def addrConst : Sum Int (AST.ident × Ptrofs) → Sexp
  | .inl n => node "imm" [zi n]
  | .inr (id, ofs) => node "symbol" [pos id, zi (Ptrofs.unsigned ofs)]

def addrmode (am : Asm.addrmode) : Sexp :=
  node "addrmode" [opt ireg am.base, opt index am.ofs, addrConst am.const]

def testcond : Asm.testcond → Sexp
  | .Cond_e => a "e" | .Cond_ne => a "ne"
  | .Cond_b => a "b" | .Cond_be => a "be" | .Cond_ae => a "ae" | .Cond_a => a "a"
  | .Cond_l => a "l" | .Cond_le => a "le" | .Cond_ge => a "ge" | .Cond_g => a "g"
  | .Cond_p => a "p" | .Cond_np => a "np"

private def ii (tag : String) (x y : Asm.ireg) := node tag [ireg x, ireg y]
private def ff (tag : String) (x y : Asm.freg) := node tag [freg x, freg y]
private def fi (tag : String) (x : Asm.freg) (y : Asm.ireg) := node tag [freg x, ireg y]
private def iff (tag : String) (x : Asm.ireg) (y : Asm.freg) := node tag [ireg x, freg y]
private def ia (tag : String) (x : Asm.ireg) (y : Asm.addrmode) := node tag [ireg x, addrmode y]
private def ai (tag : String) (x : Asm.addrmode) (y : Asm.ireg) := node tag [addrmode x, ireg y]
private def fa (tag : String) (x : Asm.freg) (y : Asm.addrmode) := node tag [freg x, addrmode y]
private def af (tag : String) (x : Asm.addrmode) (y : Asm.freg) := node tag [addrmode x, freg y]
private def i32 (tag : String) (x : Asm.ireg) (n : I32) := node tag [ireg x, zi (Wrd.unsigned n)]
private def i64 (tag : String) (x : Asm.ireg) (n : I64) := node tag [ireg x, zi (Wrd.unsigned n)]
private def fff (tag : String) (x y z : Asm.freg) := node tag [freg x, freg y, freg z]

def instruction : Asm.instruction → Sexp
  | .Pmov_rr x y => ii "mov_rr" x y
  | .Pmovl_ri x n => i32 "movl_ri" x n
  | .Pmovq_ri x n => i64 "movq_ri" x n
  | .Pmov_rs x id => node "mov_rs" [ireg x, pos id]
  | .Pmovl_rm x am => ia "movl_rm" x am
  | .Pmovq_rm x am => ia "movq_rm" x am
  | .Pmovl_mr am x => ai "movl_mr" am x
  | .Pmovq_mr am x => ai "movq_mr" am x
  | .Pmovsd_ff x y => ff "movsd_ff" x y
  | .Pmovsd_fi x n => node "movsd_fi" [freg x, zi (Wrd.unsigned (Float.to_bits n))]
  | .Pmovsd_fm x am => fa "movsd_fm" x am
  | .Pmovsd_mf am x => af "movsd_mf" am x
  | .Pmovss_fi x n => node "movss_fi" [freg x, zi (Wrd.unsigned (Float32.to_bits n))]
  | .Pmovss_fm x am => fa "movss_fm" x am
  | .Pmovss_mf am x => af "movss_mf" am x
  | .Pfldl_m am => node "fldl_m" [addrmode am]
  | .Pfstpl_m am => node "fstpl_m" [addrmode am]
  | .Pflds_m am => node "flds_m" [addrmode am]
  | .Pfstps_m am => node "fstps_m" [addrmode am]
  | .Pmovb_mr am x => ai "movb_mr" am x
  | .Pmovw_mr am x => ai "movw_mr" am x
  | .Pmovzb_rr x y => ii "movzb_rr" x y
  | .Pmovzb_rm x am => ia "movzb_rm" x am
  | .Pmovsb_rr x y => ii "movsb_rr" x y
  | .Pmovsb_rm x am => ia "movsb_rm" x am
  | .Pmovzw_rr x y => ii "movzw_rr" x y
  | .Pmovzw_rm x am => ia "movzw_rm" x am
  | .Pmovsw_rr x y => ii "movsw_rr" x y
  | .Pmovsw_rm x am => ia "movsw_rm" x am
  | .Pmovzl_rr x y => ii "movzl_rr" x y
  | .Pmovsl_rr x y => ii "movsl_rr" x y
  | .Pmovls_rr x => node "movls_rr" [ireg x]
  | .Pcvtsd2ss_ff x y => ff "cvtsd2ss_ff" x y
  | .Pcvtss2sd_ff x y => ff "cvtss2sd_ff" x y
  | .Pcvttsd2si_rf x y => iff "cvttsd2si_rf" x y
  | .Pcvtsi2sd_fr x y => fi "cvtsi2sd_fr" x y
  | .Pcvttss2si_rf x y => iff "cvttss2si_rf" x y
  | .Pcvtsi2ss_fr x y => fi "cvtsi2ss_fr" x y
  | .Pcvttsd2sl_rf x y => iff "cvttsd2sl_rf" x y
  | .Pcvtsl2sd_fr x y => fi "cvtsl2sd_fr" x y
  | .Pcvttss2sl_rf x y => iff "cvttss2sl_rf" x y
  | .Pcvtsl2ss_fr x y => fi "cvtsl2ss_fr" x y
  | .Pleal x am => ia "leal" x am
  | .Pleaq x am => ia "leaq" x am
  | .Pnegl x => node "negl" [ireg x]
  | .Pnegq x => node "negq" [ireg x]
  | .Paddl_ri x n => i32 "addl_ri" x n
  | .Paddq_ri x n => i64 "addq_ri" x n
  | .Psubl_rr x y => ii "subl_rr" x y
  | .Psubq_rr x y => ii "subq_rr" x y
  | .Pimull_rr x y => ii "imull_rr" x y
  | .Pimulq_rr x y => ii "imulq_rr" x y
  | .Pimull_ri x n => i32 "imull_ri" x n
  | .Pimulq_ri x n => i64 "imulq_ri" x n
  | .Pimull_r x => node "imull_r" [ireg x]
  | .Pimulq_r x => node "imulq_r" [ireg x]
  | .Pmull_r x => node "mull_r" [ireg x]
  | .Pmulq_r x => node "mulq_r" [ireg x]
  | .Pcltd => a "cltd" | .Pcqto => a "cqto"
  | .Pdivl x => node "divl" [ireg x] | .Pdivq x => node "divq" [ireg x]
  | .Pidivl x => node "idivl" [ireg x] | .Pidivq x => node "idivq" [ireg x]
  | .Pandl_rr x y => ii "andl_rr" x y | .Pandq_rr x y => ii "andq_rr" x y
  | .Pandl_ri x n => i32 "andl_ri" x n | .Pandq_ri x n => i64 "andq_ri" x n
  | .Porl_rr x y => ii "orl_rr" x y | .Porq_rr x y => ii "orq_rr" x y
  | .Porl_ri x n => i32 "orl_ri" x n | .Porq_ri x n => i64 "orq_ri" x n
  | .Pxorl_r x => node "xorl_r" [ireg x] | .Pxorq_r x => node "xorq_r" [ireg x]
  | .Pxorl_rr x y => ii "xorl_rr" x y | .Pxorq_rr x y => ii "xorq_rr" x y
  | .Pxorl_ri x n => i32 "xorl_ri" x n | .Pxorq_ri x n => i64 "xorq_ri" x n
  | .Pnotl x => node "notl" [ireg x] | .Pnotq x => node "notq" [ireg x]
  | .Psall_rcl x => node "sall_rcl" [ireg x] | .Psalq_rcl x => node "salq_rcl" [ireg x]
  | .Psall_ri x n => i32 "sall_ri" x n | .Psalq_ri x n => i32 "salq_ri" x n
  | .Pshrl_rcl x => node "shrl_rcl" [ireg x] | .Pshrq_rcl x => node "shrq_rcl" [ireg x]
  | .Pshrl_ri x n => i32 "shrl_ri" x n | .Pshrq_ri x n => i32 "shrq_ri" x n
  | .Psarl_rcl x => node "sarl_rcl" [ireg x] | .Psarq_rcl x => node "sarq_rcl" [ireg x]
  | .Psarl_ri x n => i32 "sarl_ri" x n | .Psarq_ri x n => i32 "sarq_ri" x n
  | .Pshld_ri x y n => node "shld_ri" [ireg x, ireg y, zi (Wrd.unsigned n)]
  | .Prorl_ri x n => i32 "rorl_ri" x n | .Prorq_ri x n => i32 "rorq_ri" x n
  | .Pcmpl_rr x y => ii "cmpl_rr" x y | .Pcmpq_rr x y => ii "cmpq_rr" x y
  | .Pcmpl_ri x n => i32 "cmpl_ri" x n | .Pcmpq_ri x n => i64 "cmpq_ri" x n
  | .Ptestl_rr x y => ii "testl_rr" x y | .Ptestq_rr x y => ii "testq_rr" x y
  | .Ptestl_ri x n => i32 "testl_ri" x n | .Ptestq_ri x n => i64 "testq_ri" x n
  | .Pcmov c x y => node "cmov" [testcond c, ireg x, ireg y]
  | .Psetcc c x => node "setcc" [testcond c, ireg x]
  | .Paddd_ff x y => ff "addd_ff" x y | .Psubd_ff x y => ff "subd_ff" x y
  | .Pmuld_ff x y => ff "muld_ff" x y | .Pdivd_ff x y => ff "divd_ff" x y
  | .Pnegd x => node "negd" [freg x] | .Pabsd x => node "absd" [freg x]
  | .Pcomisd_ff x y => ff "comisd_ff" x y | .Pxorpd_f x => node "xorpd_f" [freg x]
  | .Padds_ff x y => ff "adds_ff" x y | .Psubs_ff x y => ff "subs_ff" x y
  | .Pmuls_ff x y => ff "muls_ff" x y | .Pdivs_ff x y => ff "divs_ff" x y
  | .Pnegs x => node "negs" [freg x] | .Pabss x => node "abss" [freg x]
  | .Pcomiss_ff x y => ff "comiss_ff" x y | .Pxorps_f x => node "xorps_f" [freg x]
  | .Pjmp_l l => node "jmp_l" [pos l]
  | .Pjmp_s id sg => node "jmp_s" [pos id, signature sg]
  | .Pjmp_r r sg => node "jmp_r" [ireg r, signature sg]
  | .Pjcc c l => node "jcc" [testcond c, pos l]
  | .Pjcc2 c d l => node "jcc2" [testcond c, testcond d, pos l]
  | .Pjmptbl r ls => node "jmptbl" [ireg r, lst (ls.map pos)]
  | .Pcall_s id sg => node "call_s" [pos id, signature sg]
  | .Pcall_r r sg => node "call_r" [ireg r, signature sg]
  | .Pret => a "ret"
  | .Pmov_rm_a x am => ia "mov_rm_a" x am
  | .Pmov_mr_a am x => ai "mov_mr_a" am x
  | .Pmovsd_fm_a x am => fa "movsd_fm_a" x am
  | .Pmovsd_mf_a am x => af "movsd_mf_a" am x
  | .Plabel l => node "label" [pos l]
  | .Pallocframe sz ra link => node "allocframe"
      [zi sz, zi (Ptrofs.unsigned ra), zi (Ptrofs.unsigned link)]
  | .Pfreeframe sz ra link => node "freeframe"
      [zi sz, zi (Ptrofs.unsigned ra), zi (Ptrofs.unsigned link)]
  | .Pbuiltin ef args res => node "builtin" [Dump.extFun ef,
      lst (args.map (X86_64OpDump.builtinArg preg)), X86_64OpDump.builtinRes preg res]
  | .Padcl_ri x n => i32 "adcl_ri" x n | .Padcl_rr x y => ii "adcl_rr" x y
  | .Paddl_mi am n => node "addl_mi" [addrmode am, zi (Wrd.unsigned n)]
  | .Paddl_rr x y => ii "addl_rr" x y
  | .Pbsfl x y => ii "bsfl" x y | .Pbsfq x y => ii "bsfq" x y
  | .Pbsrl x y => ii "bsrl" x y | .Pbsrq x y => ii "bsrq" x y
  | .Pbswap64 x => node "bswap64" [ireg x]
  | .Pbswap32 x => node "bswap32" [ireg x]
  | .Pbswap16 x => node "bswap16" [ireg x]
  | .Pcfi_adjust n => node "cfi_adjust" [zi (Wrd.unsigned n)]
  | .Pfmadd132 x y z => fff "fmadd132" x y z
  | .Pfmadd213 x y z => fff "fmadd213" x y z
  | .Pfmadd231 x y z => fff "fmadd231" x y z
  | .Pfmsub132 x y z => fff "fmsub132" x y z
  | .Pfmsub213 x y z => fff "fmsub213" x y z
  | .Pfmsub231 x y z => fff "fmsub231" x y z
  | .Pfnmadd132 x y z => fff "fnmadd132" x y z
  | .Pfnmadd213 x y z => fff "fnmadd213" x y z
  | .Pfnmadd231 x y z => fff "fnmadd231" x y z
  | .Pfnmsub132 x y z => fff "fnmsub132" x y z
  | .Pfnmsub213 x y z => fff "fnmsub213" x y z
  | .Pfnmsub231 x y z => fff "fnmsub231" x y z
  | .Pmaxsd x y => ff "maxsd" x y | .Pminsd x y => ff "minsd" x y
  | .Pmovb_rm x am => ia "movb_rm" x am
  | .Pmovq_rf x y => iff "movq_rf" x y
  | .Pmovsq_mr am x => af "movsq_mr" am x
  | .Pmovsq_rm x am => fa "movsq_rm" x am
  | .Pmovsb => a "movsb" | .Pmovsw => a "movsw"
  | .Pmovw_rm x am => ia "movw_rm" x am
  | .Pnop => a "nop" | .Prep_movsl => a "rep_movsl"
  | .Psbbl_rr x y => ii "sbbl_rr" x y
  | .Psqrtsd x y => ff "sqrtsd" x y
  | .Psubl_ri x n => i32 "subl_ri" x n
  | .Psubq_ri x n => i64 "subq_ri" x n

def func (f : Asm.function) : Sexp :=
  node "fn" [Dump.signature f.fn_sig, lst (f.fn_code.map instruction)]

def fundef : Asm.fundef → Sexp
  | .Internal f => node "internal" [func f]
  | .External ef => node "external" [Dump.extFun ef]

def globdef : AST.ident × AST.globdef Asm.fundef Unit → Sexp
  | (id, .Gfun f) => node "gfun" [pos id, fundef f]
  | (id, .Gvar v) => node "gvar" [pos id, CminorDump.globvar v]

def program (p : Asm.program) : Sexp := node "asm"
  [node "defs" [lst (p.prog_defs.map globdef)],
   node "public" [lst (p.prog_public.map pos)], node "main" [pos p.prog_main]]

def roundTrip (text : String) : Except String Unit := do
  let parsed ← Sexp.parse text
  let decoded ← AsmLoad.decProgram parsed
  let expected := Dump.render parsed
  let actual := Dump.render (program decoded)
  if expected == actual then return () else .error (Dump.firstDifference expected actual)

end CompCert.AsmDump

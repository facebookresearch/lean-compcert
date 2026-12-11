(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Canonical s-expression export of CompCert 3.17 x86-64 Asm programs.
   Keep this in lockstep with CompCert.lean.exec.AsmDump. *)
[@@@warning "-45"]
open Format
open AST
open Datatypes
open Asm

let z = ExportSexp.z and pos = ExportSexp.pos and node = ExportSexp.node
let list = ExportSexp.list and sp = ExportSexp.sp
let atom p s = pp_print_string p s
let z32 p n = z p (Integers.Int.unsigned n)
let z64 p n = z p (Integers.Int64.unsigned n)

let opt f p = function
  | None -> atom p "none"
  | Some x -> node p "some" (fun () -> sp p; f p x)

let ireg p = function
  | RAX -> atom p "rax" | RBX -> atom p "rbx" | RCX -> atom p "rcx" | RDX -> atom p "rdx"
  | RSI -> atom p "rsi" | RDI -> atom p "rdi" | RBP -> atom p "rbp" | RSP -> atom p "rsp"
  | R8 -> atom p "r8" | R9 -> atom p "r9" | R10 -> atom p "r10" | R11 -> atom p "r11"
  | R12 -> atom p "r12" | R13 -> atom p "r13" | R14 -> atom p "r14" | R15 -> atom p "r15"

let freg p = function
  | XMM0 -> atom p "xmm0" | XMM1 -> atom p "xmm1" | XMM2 -> atom p "xmm2" | XMM3 -> atom p "xmm3"
  | XMM4 -> atom p "xmm4" | XMM5 -> atom p "xmm5" | XMM6 -> atom p "xmm6" | XMM7 -> atom p "xmm7"
  | XMM8 -> atom p "xmm8" | XMM9 -> atom p "xmm9" | XMM10 -> atom p "xmm10" | XMM11 -> atom p "xmm11"
  | XMM12 -> atom p "xmm12" | XMM13 -> atom p "xmm13" | XMM14 -> atom p "xmm14" | XMM15 -> atom p "xmm15"

let crbit p = function ZF -> atom p "zf" | CF -> atom p "cf" | PF -> atom p "pf"
  | SF -> atom p "sf" | OF -> atom p "of"

let preg p = function
  | PC -> atom p "pc" | IR r -> node p "ir" (fun () -> sp p; ireg p r)
  | FR r -> node p "fr" (fun () -> sp p; freg p r) | ST0 -> atom p "st0"
  | CR b -> node p "cr" (fun () -> sp p; crbit p b) | RA -> atom p "ra"

let index p (r, scale) = node p "index" (fun () -> sp p; ireg p r; sp p; z p scale)
let addrconst p = function
  | Coq_inl n -> node p "imm" (fun () -> sp p; z p n)
  | Coq_inr (id, ofs) -> node p "symbol" (fun () -> sp p; pos p id; sp p; z p (Integers.Ptrofs.unsigned ofs))
let addrmode p (Addrmode (base, ofs, cst)) =
  node p "addrmode" (fun () -> sp p; opt ireg p base; sp p; opt index p ofs; sp p; addrconst p cst)

let testcond p = function
  | Cond_e -> atom p "e" | Cond_ne -> atom p "ne" | Cond_b -> atom p "b"
  | Cond_be -> atom p "be" | Cond_ae -> atom p "ae" | Cond_a -> atom p "a"
  | Cond_l -> atom p "l" | Cond_le -> atom p "le" | Cond_ge -> atom p "ge"
  | Cond_g -> atom p "g" | Cond_p -> atom p "p" | Cond_np -> atom p "np"

let n1 tag f p x = node p tag (fun () -> sp p; f p x)
let n2 tag f g p x y = node p tag (fun () -> sp p; f p x; sp p; g p y)
let n3 tag f g h p x y w = node p tag (fun () -> sp p; f p x; sp p; g p y; sp p; h p w)
let ii = fun tag -> n2 tag ireg ireg
let ff = fun tag -> n2 tag freg freg
let fi = fun tag -> n2 tag freg ireg
let iff = fun tag -> n2 tag ireg freg
let ia = fun tag -> n2 tag ireg addrmode
let ai = fun tag -> n2 tag addrmode ireg
let fa = fun tag -> n2 tag freg addrmode
let af = fun tag -> n2 tag addrmode freg
let i32 = fun tag -> n2 tag ireg z32
let i64 = fun tag -> n2 tag ireg z64
let fff = fun tag -> n3 tag freg freg freg

let instruction p = function
  | Pmov_rr (x,y) -> ii "mov_rr" p x y | Pmovl_ri (x,n) -> i32 "movl_ri" p x n
  | Pmovq_ri (x,n) -> i64 "movq_ri" p x n | Pmov_rs (x,id) -> n2 "mov_rs" ireg pos p x id
  | Pmovl_rm (x,a) -> ia "movl_rm" p x a | Pmovq_rm (x,a) -> ia "movq_rm" p x a
  | Pmovl_mr (a,x) -> ai "movl_mr" p a x | Pmovq_mr (a,x) -> ai "movq_mr" p a x
  | Pmovsd_ff (x,y) -> ff "movsd_ff" p x y
  | Pmovsd_fi (x,n) -> n2 "movsd_fi" freg z64 p x (Floats.Float.to_bits n)
  | Pmovsd_fm (x,a) -> fa "movsd_fm" p x a | Pmovsd_mf (a,x) -> af "movsd_mf" p a x
  | Pmovss_fi (x,n) -> n2 "movss_fi" freg z32 p x (Floats.Float32.to_bits n)
  | Pmovss_fm (x,a) -> fa "movss_fm" p x a | Pmovss_mf (a,x) -> af "movss_mf" p a x
  | Pfldl_m a -> n1 "fldl_m" addrmode p a | Pfstpl_m a -> n1 "fstpl_m" addrmode p a
  | Pflds_m a -> n1 "flds_m" addrmode p a | Pfstps_m a -> n1 "fstps_m" addrmode p a
  | Pmovb_mr (a,x) -> ai "movb_mr" p a x | Pmovw_mr (a,x) -> ai "movw_mr" p a x
  | Pmovzb_rr (x,y) -> ii "movzb_rr" p x y | Pmovzb_rm (x,a) -> ia "movzb_rm" p x a
  | Pmovsb_rr (x,y) -> ii "movsb_rr" p x y | Pmovsb_rm (x,a) -> ia "movsb_rm" p x a
  | Pmovzw_rr (x,y) -> ii "movzw_rr" p x y | Pmovzw_rm (x,a) -> ia "movzw_rm" p x a
  | Pmovsw_rr (x,y) -> ii "movsw_rr" p x y | Pmovsw_rm (x,a) -> ia "movsw_rm" p x a
  | Pmovzl_rr (x,y) -> ii "movzl_rr" p x y | Pmovsl_rr (x,y) -> ii "movsl_rr" p x y
  | Pmovls_rr x -> n1 "movls_rr" ireg p x
  | Pcvtsd2ss_ff (x,y) -> ff "cvtsd2ss_ff" p x y | Pcvtss2sd_ff (x,y) -> ff "cvtss2sd_ff" p x y
  | Pcvttsd2si_rf (x,y) -> iff "cvttsd2si_rf" p x y | Pcvtsi2sd_fr (x,y) -> fi "cvtsi2sd_fr" p x y
  | Pcvttss2si_rf (x,y) -> iff "cvttss2si_rf" p x y | Pcvtsi2ss_fr (x,y) -> fi "cvtsi2ss_fr" p x y
  | Pcvttsd2sl_rf (x,y) -> iff "cvttsd2sl_rf" p x y | Pcvtsl2sd_fr (x,y) -> fi "cvtsl2sd_fr" p x y
  | Pcvttss2sl_rf (x,y) -> iff "cvttss2sl_rf" p x y | Pcvtsl2ss_fr (x,y) -> fi "cvtsl2ss_fr" p x y
  | Pleal (x,a) -> ia "leal" p x a | Pleaq (x,a) -> ia "leaq" p x a
  | Pnegl x -> n1 "negl" ireg p x | Pnegq x -> n1 "negq" ireg p x
  | Paddl_ri (x,n) -> i32 "addl_ri" p x n | Paddq_ri (x,n) -> i64 "addq_ri" p x n
  | Psubl_rr (x,y) -> ii "subl_rr" p x y | Psubq_rr (x,y) -> ii "subq_rr" p x y
  | Pimull_rr (x,y) -> ii "imull_rr" p x y | Pimulq_rr (x,y) -> ii "imulq_rr" p x y
  | Pimull_ri (x,n) -> i32 "imull_ri" p x n | Pimulq_ri (x,n) -> i64 "imulq_ri" p x n
  | Pimull_r x -> n1 "imull_r" ireg p x | Pimulq_r x -> n1 "imulq_r" ireg p x
  | Pmull_r x -> n1 "mull_r" ireg p x | Pmulq_r x -> n1 "mulq_r" ireg p x
  | Pcltd -> atom p "cltd" | Pcqto -> atom p "cqto"
  | Pdivl x -> n1 "divl" ireg p x | Pdivq x -> n1 "divq" ireg p x
  | Pidivl x -> n1 "idivl" ireg p x | Pidivq x -> n1 "idivq" ireg p x
  | Pandl_rr (x,y) -> ii "andl_rr" p x y | Pandq_rr (x,y) -> ii "andq_rr" p x y
  | Pandl_ri (x,n) -> i32 "andl_ri" p x n | Pandq_ri (x,n) -> i64 "andq_ri" p x n
  | Porl_rr (x,y) -> ii "orl_rr" p x y | Porq_rr (x,y) -> ii "orq_rr" p x y
  | Porl_ri (x,n) -> i32 "orl_ri" p x n | Porq_ri (x,n) -> i64 "orq_ri" p x n
  | Pxorl_r x -> n1 "xorl_r" ireg p x | Pxorq_r x -> n1 "xorq_r" ireg p x
  | Pxorl_rr (x,y) -> ii "xorl_rr" p x y | Pxorq_rr (x,y) -> ii "xorq_rr" p x y
  | Pxorl_ri (x,n) -> i32 "xorl_ri" p x n | Pxorq_ri (x,n) -> i64 "xorq_ri" p x n
  | Pnotl x -> n1 "notl" ireg p x | Pnotq x -> n1 "notq" ireg p x
  | Psall_rcl x -> n1 "sall_rcl" ireg p x | Psalq_rcl x -> n1 "salq_rcl" ireg p x
  | Psall_ri (x,n) -> i32 "sall_ri" p x n | Psalq_ri (x,n) -> i32 "salq_ri" p x n
  | Pshrl_rcl x -> n1 "shrl_rcl" ireg p x | Pshrq_rcl x -> n1 "shrq_rcl" ireg p x
  | Pshrl_ri (x,n) -> i32 "shrl_ri" p x n | Pshrq_ri (x,n) -> i32 "shrq_ri" p x n
  | Psarl_rcl x -> n1 "sarl_rcl" ireg p x | Psarq_rcl x -> n1 "sarq_rcl" ireg p x
  | Psarl_ri (x,n) -> i32 "sarl_ri" p x n | Psarq_ri (x,n) -> i32 "sarq_ri" p x n
  | Pshld_ri (x,y,n) -> n3 "shld_ri" ireg ireg z32 p x y n
  | Prorl_ri (x,n) -> i32 "rorl_ri" p x n | Prorq_ri (x,n) -> i32 "rorq_ri" p x n
  | Pcmpl_rr (x,y) -> ii "cmpl_rr" p x y | Pcmpq_rr (x,y) -> ii "cmpq_rr" p x y
  | Pcmpl_ri (x,n) -> i32 "cmpl_ri" p x n | Pcmpq_ri (x,n) -> i64 "cmpq_ri" p x n
  | Ptestl_rr (x,y) -> ii "testl_rr" p x y | Ptestq_rr (x,y) -> ii "testq_rr" p x y
  | Ptestl_ri (x,n) -> i32 "testl_ri" p x n | Ptestq_ri (x,n) -> i64 "testq_ri" p x n
  | Pcmov (c,x,y) -> n3 "cmov" testcond ireg ireg p c x y
  | Psetcc (c,x) -> n2 "setcc" testcond ireg p c x
  | Paddd_ff (x,y) -> ff "addd_ff" p x y | Psubd_ff (x,y) -> ff "subd_ff" p x y
  | Pmuld_ff (x,y) -> ff "muld_ff" p x y | Pdivd_ff (x,y) -> ff "divd_ff" p x y
  | Pnegd x -> n1 "negd" freg p x | Pabsd x -> n1 "absd" freg p x
  | Pcomisd_ff (x,y) -> ff "comisd_ff" p x y | Pxorpd_f x -> n1 "xorpd_f" freg p x
  | Padds_ff (x,y) -> ff "adds_ff" p x y | Psubs_ff (x,y) -> ff "subs_ff" p x y
  | Pmuls_ff (x,y) -> ff "muls_ff" p x y | Pdivs_ff (x,y) -> ff "divs_ff" p x y
  | Pnegs x -> n1 "negs" freg p x | Pabss x -> n1 "abss" freg p x
  | Pcomiss_ff (x,y) -> ff "comiss_ff" p x y | Pxorps_f x -> n1 "xorps_f" freg p x
  | Pjmp_l l -> n1 "jmp_l" pos p l | Pjmp_s (id,sg) -> n2 "jmp_s" pos ExportSexp.signature p id sg
  | Pjmp_r (r,sg) -> n2 "jmp_r" ireg ExportSexp.signature p r sg
  | Pjcc (c,l) -> n2 "jcc" testcond pos p c l | Pjcc2 (c,d,l) -> n3 "jcc2" testcond testcond pos p c d l
  | Pjmptbl (r,ls) -> n2 "jmptbl" ireg (fun p xs -> list p pos xs) p r ls
  | Pcall_s (id,sg) -> n2 "call_s" pos ExportSexp.signature p id sg
  | Pcall_r (r,sg) -> n2 "call_r" ireg ExportSexp.signature p r sg | Pret -> atom p "ret"
  | Pmov_rm_a (x,a) -> ia "mov_rm_a" p x a | Pmov_mr_a (a,x) -> ai "mov_mr_a" p a x
  | Pmovsd_fm_a (x,a) -> fa "movsd_fm_a" p x a | Pmovsd_mf_a (a,x) -> af "movsd_mf_a" p a x
  | Plabel l -> n1 "label" pos p l
  | Pallocframe (sz,ra,link) -> n3 "allocframe" z z z p sz (Integers.Ptrofs.unsigned ra) (Integers.Ptrofs.unsigned link)
  | Pfreeframe (sz,ra,link) -> n3 "freeframe" z z z p sz (Integers.Ptrofs.unsigned ra) (Integers.Ptrofs.unsigned link)
  | Pbuiltin (ef,args,res) -> node p "builtin" (fun () -> sp p; ExportSexp.extfun p ef; sp p;
      list p (ExportSexpOp.builtin_arg preg) args; sp p; ExportSexpOp.builtin_res preg p res)
  | Padcl_ri (x,n) -> i32 "adcl_ri" p x n | Padcl_rr (x,y) -> ii "adcl_rr" p x y
  | Paddl_mi (a,n) -> n2 "addl_mi" addrmode z32 p a n | Paddl_rr (x,y) -> ii "addl_rr" p x y
  | Pbsfl (x,y) -> ii "bsfl" p x y | Pbsfq (x,y) -> ii "bsfq" p x y
  | Pbsrl (x,y) -> ii "bsrl" p x y | Pbsrq (x,y) -> ii "bsrq" p x y
  | Pbswap64 x -> n1 "bswap64" ireg p x | Pbswap32 x -> n1 "bswap32" ireg p x
  | Pbswap16 x -> n1 "bswap16" ireg p x | Pcfi_adjust n -> n1 "cfi_adjust" z32 p n
  | Pfmadd132 (x,y,w) -> fff "fmadd132" p x y w | Pfmadd213 (x,y,w) -> fff "fmadd213" p x y w
  | Pfmadd231 (x,y,w) -> fff "fmadd231" p x y w | Pfmsub132 (x,y,w) -> fff "fmsub132" p x y w
  | Pfmsub213 (x,y,w) -> fff "fmsub213" p x y w | Pfmsub231 (x,y,w) -> fff "fmsub231" p x y w
  | Pfnmadd132 (x,y,w) -> fff "fnmadd132" p x y w | Pfnmadd213 (x,y,w) -> fff "fnmadd213" p x y w
  | Pfnmadd231 (x,y,w) -> fff "fnmadd231" p x y w | Pfnmsub132 (x,y,w) -> fff "fnmsub132" p x y w
  | Pfnmsub213 (x,y,w) -> fff "fnmsub213" p x y w | Pfnmsub231 (x,y,w) -> fff "fnmsub231" p x y w
  | Pmaxsd (x,y) -> ff "maxsd" p x y | Pminsd (x,y) -> ff "minsd" p x y
  | Pmovb_rm (x,a) -> ia "movb_rm" p x a | Pmovq_rf (x,y) -> iff "movq_rf" p x y
  | Pmovsq_mr (a,x) -> af "movsq_mr" p a x | Pmovsq_rm (x,a) -> fa "movsq_rm" p x a
  | Pmovsb -> atom p "movsb" | Pmovsw -> atom p "movsw" | Pmovw_rm (x,a) -> ia "movw_rm" p x a
  | Pnop -> atom p "nop" | Prep_movsl -> atom p "rep_movsl" | Psbbl_rr (x,y) -> ii "sbbl_rr" p x y
  | Psqrtsd (x,y) -> ff "sqrtsd" p x y | Psubl_ri (x,n) -> i32 "subl_ri" p x n
  | Psubq_ri (x,n) -> i64 "subq_ri" p x n

let func p f = node p "fn" (fun () -> sp p; ExportSexp.signature p f.fn_sig; sp p; list p instruction f.fn_code)
let fundef p = function
  | Internal f -> node p "internal" (fun () -> sp p; func p f)
  | External ef -> node p "external" (fun () -> sp p; ExportSexp.extfun p ef)
let globdef p (id, gd) = match gd with
  | Gfun f -> node p "gfun" (fun () -> sp p; pos p id; sp p; fundef p f)
  | Gvar v -> node p "gvar" (fun () -> sp p; pos p id; sp p; ExportSexpCminor.globvar p v)
let print_program p prog =
  node p "asm" (fun () ->
    sp p; node p "defs" (fun () -> sp p; list p globdef prog.prog_defs);
    sp p; node p "public" (fun () -> sp p; list p pos prog.prog_public);
    sp p; node p "main" (fun () -> sp p; pos p prog.prog_main));
  fprintf p "@."

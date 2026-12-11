-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.x86.Asmgen

/-! Lean-only, no Rocq counterpart: unfolding lemmas of `Asmgen.transl_op`, one per operation,
    used by name by `x86/Asmgenproof1.lean` and `x86/Asmgenproof.lean` (where Rocq uses its
    `TranslOp` tactic). Kept out of the mirror file `x86/Asmgen.lean`; not `@[simp]`. -/

namespace CompCert.Asmgen

open CompCert.Coqlib CompCert.Machregs CompCert.Asm

theorem translOp_intconst (n : I32) (res : mreg) (k : code) :
    transl_op (.Ointconst n) [] res k = do
      let r ← ireg_of res
      return (if n == 0 then .Pxorl_r r else .Pmovl_ri r n) :: k := rfl

theorem translOp_longconst (n : I64) (res : mreg) (k : code) :
    transl_op (.Olongconst n) [] res k = do
      let r ← ireg_of res
      return (if n == 0 then .Pxorq_r r else .Pmovq_ri r n) :: k := rfl

theorem translOp_floatconst (n : CFloat) (res : mreg) (k : code) :
    transl_op (.Ofloatconst n) [] res k = do
      let r ← freg_of res
      return (if Float.eqDec n Float.zero then .Pxorpd_f r else .Pmovsd_fi r n) :: k := rfl

theorem translOp_singleconst (n : CFloat32) (res : mreg) (k : code) :
    transl_op (.Osingleconst n) [] res k = do
      let r ← freg_of res
      return (if Float32.eqDec n Float32.zero then .Pxorps_f r else .Pmovss_fi r n) :: k := rfl

theorem translOp_indirectsymbol (id : AST.ident) (res : mreg) (k : code) :
    transl_op (.Oindirectsymbol id) [] res k = do
      return .Pmov_rs (← ireg_of res) id :: k := rfl

theorem translOp_neg (src res : mreg) (k : code) :
    transl_op .Oneg [src] res k = do
      checkEq src res
      return .Pnegl (← ireg_of res) :: k := rfl

theorem translOp_negl (src res : mreg) (k : code) :
    transl_op .Onegl [src] res k = do
      checkEq src res
      return .Pnegq (← ireg_of res) :: k := rfl

theorem translOp_not (src res : mreg) (k : code) :
    transl_op .Onot [src] res k = do
      checkEq src res
      return .Pnotl (← ireg_of res) :: k := rfl

theorem translOp_notl (src res : mreg) (k : code) :
    transl_op .Onotl [src] res k = do
      checkEq src res
      return .Pnotq (← ireg_of res) :: k := rfl

theorem translOp_sub (a b res : mreg) (k : code) :
    transl_op .Osub [a, b] res k = do
      checkEq a res
      return .Psubl_rr (← ireg_of res) (← ireg_of b) :: k := rfl

theorem translOp_mul (a b res : mreg) (k : code) :
    transl_op .Omul [a, b] res k = do
      checkEq a res
      return .Pimull_rr (← ireg_of res) (← ireg_of b) :: k := rfl

theorem translOp_and (a b res : mreg) (k : code) :
    transl_op .Oand [a, b] res k = do
      checkEq a res
      return .Pandl_rr (← ireg_of res) (← ireg_of b) :: k := rfl

theorem translOp_or (a b res : mreg) (k : code) :
    transl_op .Oor [a, b] res k = do
      checkEq a res
      return .Porl_rr (← ireg_of res) (← ireg_of b) :: k := rfl

theorem translOp_xor (a b res : mreg) (k : code) :
    transl_op .Oxor [a, b] res k = do
      checkEq a res
      return .Pxorl_rr (← ireg_of res) (← ireg_of b) :: k := rfl

theorem translOp_subl (a b res : mreg) (k : code) :
    transl_op .Osubl [a, b] res k = do
      checkEq a res
      return .Psubq_rr (← ireg_of res) (← ireg_of b) :: k := rfl

theorem translOp_mull (a b res : mreg) (k : code) :
    transl_op .Omull [a, b] res k = do
      checkEq a res
      return .Pimulq_rr (← ireg_of res) (← ireg_of b) :: k := rfl

theorem translOp_andl (a b res : mreg) (k : code) :
    transl_op .Oandl [a, b] res k = do
      checkEq a res
      return .Pandq_rr (← ireg_of res) (← ireg_of b) :: k := rfl

theorem translOp_orl (a b res : mreg) (k : code) :
    transl_op .Oorl [a, b] res k = do
      checkEq a res
      return .Porq_rr (← ireg_of res) (← ireg_of b) :: k := rfl

theorem translOp_xorl (a b res : mreg) (k : code) :
    transl_op .Oxorl [a, b] res k = do
      checkEq a res
      return .Pxorq_rr (← ireg_of res) (← ireg_of b) :: k := rfl

theorem translOp_mulimm (n : I32) (src res : mreg) (k : code) :
    transl_op (.Omulimm n) [src] res k = do
      checkEq src res
      return .Pimull_ri (← ireg_of res) n :: k := rfl

theorem translOp_andimm (n : I32) (src res : mreg) (k : code) :
    transl_op (.Oandimm n) [src] res k = do
      checkEq src res
      return .Pandl_ri (← ireg_of res) n :: k := rfl

theorem translOp_orimm (n : I32) (src res : mreg) (k : code) :
    transl_op (.Oorimm n) [src] res k = do
      checkEq src res
      return .Porl_ri (← ireg_of res) n :: k := rfl

theorem translOp_xorimm (n : I32) (src res : mreg) (k : code) :
    transl_op (.Oxorimm n) [src] res k = do
      checkEq src res
      return .Pxorl_ri (← ireg_of res) n :: k := rfl

theorem translOp_shlimm (n : I32) (src res : mreg) (k : code) :
    transl_op (.Oshlimm n) [src] res k = do
      checkEq src res
      return .Psall_ri (← ireg_of res) n :: k := rfl

theorem translOp_shrimm (n : I32) (src res : mreg) (k : code) :
    transl_op (.Oshrimm n) [src] res k = do
      checkEq src res
      return .Psarl_ri (← ireg_of res) n :: k := rfl

theorem translOp_shruimm (n : I32) (src res : mreg) (k : code) :
    transl_op (.Oshruimm n) [src] res k = do
      checkEq src res
      return .Pshrl_ri (← ireg_of res) n :: k := rfl

theorem translOp_rorimm (n : I32) (src res : mreg) (k : code) :
    transl_op (.Ororimm n) [src] res k = do
      checkEq src res
      return .Prorl_ri (← ireg_of res) n :: k := rfl

theorem translOp_shldimm (n : I32) (src₁ src₂ res : mreg) (k : code) :
    transl_op (.Oshldimm n) [src₁, src₂] res k = do
      checkEq src₁ res
      return .Pshld_ri (← ireg_of res) (← ireg_of src₂) n :: k := rfl

theorem translOp_mullimm (n : I64) (src res : mreg) (k : code) :
    transl_op (.Omullimm n) [src] res k = do
      checkEq src res
      return .Pimulq_ri (← ireg_of res) n :: k := rfl

theorem translOp_andlimm (n : I64) (src res : mreg) (k : code) :
    transl_op (.Oandlimm n) [src] res k = do
      checkEq src res
      return .Pandq_ri (← ireg_of res) n :: k := rfl

theorem translOp_orlimm (n : I64) (src res : mreg) (k : code) :
    transl_op (.Oorlimm n) [src] res k = do
      checkEq src res
      return .Porq_ri (← ireg_of res) n :: k := rfl

theorem translOp_xorlimm (n : I64) (src res : mreg) (k : code) :
    transl_op (.Oxorlimm n) [src] res k = do
      checkEq src res
      return .Pxorq_ri (← ireg_of res) n :: k := rfl

theorem translOp_shllimm (n : I32) (src res : mreg) (k : code) :
    transl_op (.Oshllimm n) [src] res k = do
      checkEq src res
      return .Psalq_ri (← ireg_of res) n :: k := rfl

theorem translOp_shrlimm (n : I32) (src res : mreg) (k : code) :
    transl_op (.Oshrlimm n) [src] res k = do
      checkEq src res
      return .Psarq_ri (← ireg_of res) n :: k := rfl

theorem translOp_shrluimm (n : I32) (src res : mreg) (k : code) :
    transl_op (.Oshrluimm n) [src] res k = do
      checkEq src res
      return .Pshrq_ri (← ireg_of res) n :: k := rfl

theorem translOp_rorlimm (n : I32) (src res : mreg) (k : code) :
    transl_op (.Ororlimm n) [src] res k = do
      checkEq src res
      return .Prorq_ri (← ireg_of res) n :: k := rfl

theorem translOp_lowlong (src res : mreg) (k : code) :
    transl_op .Olowlong [src] res k = do
      checkEq src res
      return .Pmovls_rr (← ireg_of res) :: k := rfl

theorem translOp_addlimm (n : I64) (src res : mreg) (k : code) :
    transl_op (.Oaddlimm n) [src] res k = do
      checkEq src res
      return .Paddq_ri (← ireg_of res) n :: k := rfl

theorem translOp_cast16signed (src res : mreg) (k : code) :
    transl_op .Ocast16signed [src] res k = do
      return .Pmovsw_rr (← ireg_of res) (← ireg_of src) :: k := rfl

theorem translOp_cast16unsigned (src res : mreg) (k : code) :
    transl_op .Ocast16unsigned [src] res k = do
      return .Pmovzw_rr (← ireg_of res) (← ireg_of src) :: k := rfl

theorem translOp_cast32signed (src res : mreg) (k : code) :
    transl_op .Ocast32signed [src] res k = do
      return .Pmovsl_rr (← ireg_of res) (← ireg_of src) :: k := rfl

theorem translOp_cast32unsigned (src res : mreg) (k : code) :
    transl_op .Ocast32unsigned [src] res k = do
      return .Pmovzl_rr (← ireg_of res) (← ireg_of src) :: k := rfl

theorem translOp_shl (a b res : mreg) (k : code) :
    transl_op .Oshl [a, b] res k = do
      checkEq a res; checkEq b .CX
      return .Psall_rcl (← ireg_of res) :: k := rfl

theorem translOp_shr (a b res : mreg) (k : code) :
    transl_op .Oshr [a, b] res k = do
      checkEq a res; checkEq b .CX
      return .Psarl_rcl (← ireg_of res) :: k := rfl

theorem translOp_shru (a b res : mreg) (k : code) :
    transl_op .Oshru [a, b] res k = do
      checkEq a res; checkEq b .CX
      return .Pshrl_rcl (← ireg_of res) :: k := rfl

theorem translOp_shll (a b res : mreg) (k : code) :
    transl_op .Oshll [a, b] res k = do
      checkEq a res; checkEq b .CX
      return .Psalq_rcl (← ireg_of res) :: k := rfl

theorem translOp_shrl (a b res : mreg) (k : code) :
    transl_op .Oshrl [a, b] res k = do
      checkEq a res; checkEq b .CX
      return .Psarq_rcl (← ireg_of res) :: k := rfl

theorem translOp_shrlu (a b res : mreg) (k : code) :
    transl_op .Oshrlu [a, b] res k = do
      checkEq a res; checkEq b .CX
      return .Pshrq_rcl (← ireg_of res) :: k := rfl

theorem translOp_negf (src res : mreg) (k : code) :
    transl_op .Onegf [src] res k = do
      checkEq src res; return .Pnegd (← freg_of res) :: k := rfl

theorem translOp_absf (src res : mreg) (k : code) :
    transl_op .Oabsf [src] res k = do
      checkEq src res; return .Pabsd (← freg_of res) :: k := rfl

theorem translOp_addf (a b res : mreg) (k : code) :
    transl_op .Oaddf [a, b] res k = do
      checkEq a res; return .Paddd_ff (← freg_of res) (← freg_of b) :: k := rfl

theorem translOp_subf (a b res : mreg) (k : code) :
    transl_op .Osubf [a, b] res k = do
      checkEq a res; return .Psubd_ff (← freg_of res) (← freg_of b) :: k := rfl

theorem translOp_mulf (a b res : mreg) (k : code) :
    transl_op .Omulf [a, b] res k = do
      checkEq a res; return .Pmuld_ff (← freg_of res) (← freg_of b) :: k := rfl

theorem translOp_divf (a b res : mreg) (k : code) :
    transl_op .Odivf [a, b] res k = do
      checkEq a res; return .Pdivd_ff (← freg_of res) (← freg_of b) :: k := rfl

theorem translOp_maxf (a b res : mreg) (k : code) :
    transl_op .Omaxf [a, b] res k = do
      checkEq a res; return .Pmaxsd (← freg_of res) (← freg_of b) :: k := rfl

theorem translOp_minf (a b res : mreg) (k : code) :
    transl_op .Ominf [a, b] res k = do
      checkEq a res; return .Pminsd (← freg_of res) (← freg_of b) :: k := rfl

theorem translOp_negfs (src res : mreg) (k : code) :
    transl_op .Onegfs [src] res k = do
      checkEq src res; return .Pnegs (← freg_of res) :: k := rfl

theorem translOp_absfs (src res : mreg) (k : code) :
    transl_op .Oabsfs [src] res k = do
      checkEq src res; return .Pabss (← freg_of res) :: k := rfl

theorem translOp_addfs (a b res : mreg) (k : code) :
    transl_op .Oaddfs [a, b] res k = do
      checkEq a res; return .Padds_ff (← freg_of res) (← freg_of b) :: k := rfl

theorem translOp_subfs (a b res : mreg) (k : code) :
    transl_op .Osubfs [a, b] res k = do
      checkEq a res; return .Psubs_ff (← freg_of res) (← freg_of b) :: k := rfl

theorem translOp_mulfs (a b res : mreg) (k : code) :
    transl_op .Omulfs [a, b] res k = do
      checkEq a res; return .Pmuls_ff (← freg_of res) (← freg_of b) :: k := rfl

theorem translOp_divfs (a b res : mreg) (k : code) :
    transl_op .Odivfs [a, b] res k = do
      checkEq a res; return .Pdivs_ff (← freg_of res) (← freg_of b) :: k := rfl

theorem translOp_singleoffloat (src res : mreg) (k : code) :
    transl_op .Osingleoffloat [src] res k = do
      return .Pcvtsd2ss_ff (← freg_of res) (← freg_of src) :: k := rfl

theorem translOp_floatofsingle (src res : mreg) (k : code) :
    transl_op .Ofloatofsingle [src] res k = do
      return .Pcvtss2sd_ff (← freg_of res) (← freg_of src) :: k := rfl

theorem translOp_floatofint (src res : mreg) (k : code) :
    transl_op .Ofloatofint [src] res k = do
      return .Pcvtsi2sd_fr (← freg_of res) (← ireg_of src) :: k := rfl

theorem translOp_singleofint (src res : mreg) (k : code) :
    transl_op .Osingleofint [src] res k = do
      return .Pcvtsi2ss_fr (← freg_of res) (← ireg_of src) :: k := rfl

theorem translOp_floatoflong (src res : mreg) (k : code) :
    transl_op .Ofloatoflong [src] res k = do
      return .Pcvtsl2sd_fr (← freg_of res) (← ireg_of src) :: k := rfl

theorem translOp_singleoflong (src res : mreg) (k : code) :
    transl_op .Osingleoflong [src] res k = do
      return .Pcvtsl2ss_fr (← freg_of res) (← ireg_of src) :: k := rfl

theorem translOp_intoffloat (src res : mreg) (k : code) :
    transl_op .Ointoffloat [src] res k = do
      return .Pcvttsd2si_rf (← ireg_of res) (← freg_of src) :: k := rfl

theorem translOp_intofsingle (src res : mreg) (k : code) :
    transl_op .Ointofsingle [src] res k = do
      return .Pcvttss2si_rf (← ireg_of res) (← freg_of src) :: k := rfl

theorem translOp_longoffloat (src res : mreg) (k : code) :
    transl_op .Olongoffloat [src] res k = do
      return .Pcvttsd2sl_rf (← ireg_of res) (← freg_of src) :: k := rfl

theorem translOp_longofsingle (src res : mreg) (k : code) :
    transl_op .Olongofsingle [src] res k = do
      return .Pcvttss2sl_rf (← ireg_of res) (← freg_of src) :: k := rfl

end CompCert.Asmgen

/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-                  Xavier Leroy, INRIA Paris                          -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.
import CompCert.lib.Coqlib
import CompCert.backend.Mach
import CompCert.common.Smallstep
import CompCert.lean.support.ExtSpecTraceProps

-- Lean port of CompCert 3.17 x86/Asm.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Asm

/-! Abstract syntax and semantics for IA32 assembly language -/

-- Rocq: Require Import Coqlib Maps.
-- Rocq: Require Import AST Integers Floats Values Memory Events Globalenvs Smallstep.
-- Rocq: Require Import Locations Stacklayout Conventions.
-- (Lean: Rocq's `Locations` and `Conventions` re-export x86's `Machregs` and `Conventions1`, opened
-- after Rocq's list.)
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Events CompCert.Globalenvs CompCert.Smallstep CompCert.Locations CompCert.Stacklayout
  CompCert.Conventions
open CompCert.Machregs CompCert.Conventions1

/-! # Abstract syntax -/

/-! ## Registers. -/

/-- Integer registers. -/

inductive ireg : Type where
  | RAX
  | RBX
  | RCX
  | RDX
  | RSI
  | RDI
  | RBP
  | RSP
  | R8
  | R9
  | R10
  | R11
  | R12
  | R13
  | R14
  | R15
  deriving Repr, DecidableEq, BEq, Inhabited

export ireg (RAX RBX RCX RDX RSI RDI RBP RSP R8 R9 R10 R11 R12 R13 R14 R15)

/-- Floating-point registers, i.e. SSE2 registers -/

inductive freg : Type where
  | XMM0
  | XMM1
  | XMM2
  | XMM3
  | XMM4
  | XMM5
  | XMM6
  | XMM7
  | XMM8
  | XMM9
  | XMM10
  | XMM11
  | XMM12
  | XMM13
  | XMM14
  | XMM15
  deriving Repr, DecidableEq, BEq, Inhabited

export freg (XMM0 XMM1 XMM2 XMM3 XMM4 XMM5 XMM6 XMM7 XMM8 XMM9 XMM10 XMM11 XMM12 XMM13 XMM14 XMM15)

abbrev ireg_eq : (x y : ireg) → Decidable (x = y) := inferInstance

abbrev freg_eq : (x y : freg) → Decidable (x = y) := inferInstance

/-- Bits of the flags register. -/

inductive crbit : Type where
  | ZF
  | CF
  | PF
  | SF
  | OF
  deriving Repr, DecidableEq, BEq, Inhabited

export crbit (ZF CF PF SF OF)

/-- All registers modeled here. -/

inductive preg : Type where
  | PC                                  /- program counter -/
  | IR (reg : ireg)                     /- integer register -/
  | FR (reg : freg)                     /- XMM register -/
  | ST0                                 /- top of FP stack -/
  | CR (bit : crbit)                    /- bit of the flags register -/
  | RA                                  /- pseudo-reg representing return address -/
  deriving Repr, DecidableEq, BEq, Inhabited

export preg (PC IR FR ST0 CR RA)

-- Rocq: Coercion IR: ireg >-> preg.
instance : Coe ireg preg := ⟨preg.IR⟩

-- Rocq: Coercion FR: freg >-> preg.
instance : Coe freg preg := ⟨preg.FR⟩

-- Rocq: Coercion CR: crbit >-> preg.
instance : Coe crbit preg := ⟨preg.CR⟩

/-! Conventional names for stack pointer (`SP`) and return address (`RA`) -/

-- Rocq: Notation SP := RSP (only parsing).
-- Lean: the registers as `preg`s, for the dot notation `.RSP` of the previous port.
namespace preg
abbrev RAX : preg := .IR .RAX
abbrev RCX : preg := .IR .RCX
abbrev RDX : preg := .IR .RDX
abbrev RSP : preg := .IR .RSP
end preg

/-! ## Instruction set. -/

abbrev label := positive

/-- General form of an addressing mode. -/

-- Lean: a structure (projections `base`, `ofs`, `const`) with Rocq's constructor `Addrmode`.
structure addrmode : Type where
  Addrmode ::
  base : Option ireg
  ofs : Option (ireg × Int)
  const : Sum Int (AST.ident × Ptrofs)
  deriving Repr, DecidableEq, BEq

instance : Inhabited addrmode := ⟨⟨none, none, .inl 0⟩⟩

/-- Testable conditions (for conditional jumps and more). -/

inductive testcond : Type where
  | Cond_e
  | Cond_ne
  | Cond_b
  | Cond_be
  | Cond_ae
  | Cond_a
  | Cond_l
  | Cond_le
  | Cond_ge
  | Cond_g
  | Cond_p
  | Cond_np
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Instructions.  IA32 instructions accept many combinations of
  registers, memory references and immediate constants as arguments.
  Here, we list only the combinations that we actually use.

  Naming conventions for types:
- `b`: 8 bits
- `w`: 16 bits ("word")
- `l`: 32 bits ("longword")
- `q`: 64 bits ("quadword")
- `d` or `sd`: FP double precision (64 bits)
- `s` or `ss`: FP single precision (32 bits)

  Naming conventions for operands:
- `r`: integer register operand
- `f`: XMM register operand
- `m`: memory operand
- `i`: immediate integer operand
- `s`: immediate symbol operand
- `l`: immediate label operand
- `cl`: the `CL` register

  For two-operand instructions, the first suffix describes the result
  (and first argument), the second suffix describes the second argument. -/

inductive instruction : Type where
  /- Moves -/
  | Pmov_rr (rd : ireg) (r1 : ireg)  /- `mov` (integer) -/
  | Pmovl_ri (rd : ireg) (n : I32)
  | Pmovq_ri (rd : ireg) (n : I64)
  | Pmov_rs (rd : ireg) (id : AST.ident)
  | Pmovl_rm (rd : ireg) (a : addrmode)
  | Pmovq_rm (rd : ireg) (a : addrmode)
  | Pmovl_mr (a : addrmode) (rs : ireg)
  | Pmovq_mr (a : addrmode) (rs : ireg)
  | Pmovsd_ff (rd : freg) (r1 : freg)  /- `movsd` (single 64-bit float) -/
  | Pmovsd_fi (rd : freg) (n : CFloat)  /- (pseudo-instruction) -/
  | Pmovsd_fm (rd : freg) (a : addrmode)
  | Pmovsd_mf (a : addrmode) (r1 : freg)
  | Pmovss_fi (rd : freg) (n : CFloat32)  /- `movss` (single 32-bit float) -/
  | Pmovss_fm (rd : freg) (a : addrmode)
  | Pmovss_mf (a : addrmode) (r1 : freg)
  | Pfldl_m (a : addrmode)  /- `fld` double precision -/
  | Pfstpl_m (a : addrmode)  /- `fstp` double precision -/
  | Pflds_m (a : addrmode)  /- `fld` simple precision -/
  | Pfstps_m (a : addrmode)  /- `fstp` simple precision -/
  /- Moves with conversion -/
  | Pmovb_mr (a : addrmode) (rs : ireg)  /- `mov` (8-bit int) -/
  | Pmovw_mr (a : addrmode) (rs : ireg)  /- `mov` (16-bit int) -/
  | Pmovzb_rr (rd : ireg) (rs : ireg)  /- `movzb` (8-bit zero-extension) -/
  | Pmovzb_rm (rd : ireg) (a : addrmode)
  | Pmovsb_rr (rd : ireg) (rs : ireg)  /- `movsb` (8-bit sign-extension) -/
  | Pmovsb_rm (rd : ireg) (a : addrmode)
  | Pmovzw_rr (rd : ireg) (rs : ireg)  /- `movzw` (16-bit zero-extension) -/
  | Pmovzw_rm (rd : ireg) (a : addrmode)
  | Pmovsw_rr (rd : ireg) (rs : ireg)  /- `movsw` (16-bit sign-extension) -/
  | Pmovsw_rm (rd : ireg) (a : addrmode)
  | Pmovzl_rr (rd : ireg) (rs : ireg)  /- `movzl` (32-bit zero-extension) -/
  | Pmovsl_rr (rd : ireg) (rs : ireg)  /- `movsl` (32-bit sign-extension) -/
  | Pmovls_rr (rd : ireg)  /- 64 to 32 bit conversion (pseudo) -/
  | Pcvtsd2ss_ff (rd : freg) (r1 : freg)  /- conversion to single float -/
  | Pcvtss2sd_ff (rd : freg) (r1 : freg)  /- conversion to double float -/
  | Pcvttsd2si_rf (rd : ireg) (r1 : freg)  /- double to signed int -/
  | Pcvtsi2sd_fr (rd : freg) (r1 : ireg)  /- signed int to double -/
  | Pcvttss2si_rf (rd : ireg) (r1 : freg)  /- single to signed int -/
  | Pcvtsi2ss_fr (rd : freg) (r1 : ireg)  /- signed int to single -/
  | Pcvttsd2sl_rf (rd : ireg) (r1 : freg)  /- double to signed long -/
  | Pcvtsl2sd_fr (rd : freg) (r1 : ireg)  /- signed long to double -/
  | Pcvttss2sl_rf (rd : ireg) (r1 : freg)  /- single to signed long -/
  | Pcvtsl2ss_fr (rd : freg) (r1 : ireg)  /- signed long to single -/
  /- Integer arithmetic -/
  | Pleal (rd : ireg) (a : addrmode)
  | Pleaq (rd : ireg) (a : addrmode)
  | Pnegl (rd : ireg)
  | Pnegq (rd : ireg)
  | Paddl_ri (rd : ireg) (n : I32)
  | Paddq_ri (rd : ireg) (n : I64)
  | Psubl_rr (rd : ireg) (r1 : ireg)
  | Psubq_rr (rd : ireg) (r1 : ireg)
  | Pimull_rr (rd : ireg) (r1 : ireg)
  | Pimulq_rr (rd : ireg) (r1 : ireg)
  | Pimull_ri (rd : ireg) (n : I32)
  | Pimulq_ri (rd : ireg) (n : I64)
  | Pimull_r (r1 : ireg)
  | Pimulq_r (r1 : ireg)
  | Pmull_r (r1 : ireg)
  | Pmulq_r (r1 : ireg)
  | Pcltd
  | Pcqto
  | Pdivl (r1 : ireg)
  | Pdivq (r1 : ireg)
  | Pidivl (r1 : ireg)
  | Pidivq (r1 : ireg)
  | Pandl_rr (rd : ireg) (r1 : ireg)
  | Pandq_rr (rd : ireg) (r1 : ireg)
  | Pandl_ri (rd : ireg) (n : I32)
  | Pandq_ri (rd : ireg) (n : I64)
  | Porl_rr (rd : ireg) (r1 : ireg)
  | Porq_rr (rd : ireg) (r1 : ireg)
  | Porl_ri (rd : ireg) (n : I32)
  | Porq_ri (rd : ireg) (n : I64)
  | Pxorl_r (rd : ireg)  /- `xor` with self = set to zero -/
  | Pxorq_r (rd : ireg)
  | Pxorl_rr (rd : ireg) (r1 : ireg)
  | Pxorq_rr (rd : ireg) (r1 : ireg)
  | Pxorl_ri (rd : ireg) (n : I32)
  | Pxorq_ri (rd : ireg) (n : I64)
  | Pnotl (rd : ireg)
  | Pnotq (rd : ireg)
  | Psall_rcl (rd : ireg)
  | Psalq_rcl (rd : ireg)
  | Psall_ri (rd : ireg) (n : I32)
  | Psalq_ri (rd : ireg) (n : I32)
  | Pshrl_rcl (rd : ireg)
  | Pshrq_rcl (rd : ireg)
  | Pshrl_ri (rd : ireg) (n : I32)
  | Pshrq_ri (rd : ireg) (n : I32)
  | Psarl_rcl (rd : ireg)
  | Psarq_rcl (rd : ireg)
  | Psarl_ri (rd : ireg) (n : I32)
  | Psarq_ri (rd : ireg) (n : I32)
  | Pshld_ri (rd : ireg) (r1 : ireg) (n : I32)
  | Prorl_ri (rd : ireg) (n : I32)
  | Prorq_ri (rd : ireg) (n : I32)
  | Pcmpl_rr (r1 r2 : ireg)
  | Pcmpq_rr (r1 r2 : ireg)
  | Pcmpl_ri (r1 : ireg) (n : I32)
  | Pcmpq_ri (r1 : ireg) (n : I64)
  | Ptestl_rr (r1 r2 : ireg)
  | Ptestq_rr (r1 r2 : ireg)
  | Ptestl_ri (r1 : ireg) (n : I32)
  | Ptestq_ri (r1 : ireg) (n : I64)
  | Pcmov (c : testcond) (rd : ireg) (r1 : ireg)
  | Psetcc (c : testcond) (rd : ireg)
  /- Floating-point arithmetic -/
  | Paddd_ff (rd : freg) (r1 : freg)
  | Psubd_ff (rd : freg) (r1 : freg)
  | Pmuld_ff (rd : freg) (r1 : freg)
  | Pdivd_ff (rd : freg) (r1 : freg)
  | Pnegd (rd : freg)
  | Pabsd (rd : freg)
  | Pcomisd_ff (r1 r2 : freg)
  | Pxorpd_f (rd : freg)  /- `xor` with self = set to zero -/
  | Padds_ff (rd : freg) (r1 : freg)
  | Psubs_ff (rd : freg) (r1 : freg)
  | Pmuls_ff (rd : freg) (r1 : freg)
  | Pdivs_ff (rd : freg) (r1 : freg)
  | Pnegs (rd : freg)
  | Pabss (rd : freg)
  | Pcomiss_ff (r1 r2 : freg)
  | Pxorps_f (rd : freg)  /- `xor` with self = set to zero -/
  /- Branches and calls -/
  | Pjmp_l (l : label)
  | Pjmp_s (symb : AST.ident) (sg : AST.signature)
  | Pjmp_r (r : ireg) (sg : AST.signature)
  | Pjcc (c : testcond) (l : label)
  | Pjcc2 (c1 c2 : testcond) (l : label)  /- pseudo -/
  | Pjmptbl (r : ireg) (tbl : List label)  /- pseudo -/
  | Pcall_s (symb : AST.ident) (sg : AST.signature)
  | Pcall_r (r : ireg) (sg : AST.signature)
  | Pret
  /- Saving and restoring registers -/
  | Pmov_rm_a (rd : ireg) (a : addrmode)  /- like `Pmov_rm`, using `Many64` chunk -/
  | Pmov_mr_a (a : addrmode) (rs : ireg)  /- like `Pmov_mr`, using `Many64` chunk -/
  | Pmovsd_fm_a (rd : freg) (a : addrmode)  /- like `Pmovsd_fm`, using `Many64` chunk -/
  | Pmovsd_mf_a (a : addrmode) (r1 : freg)  /- like `Pmovsd_mf`, using `Many64` chunk -/
  /- Pseudo-instructions -/
  | Plabel (l : label)
  | Pallocframe (sz : Int) (ofs_ra ofs_link : Ptrofs)
  | Pfreeframe (sz : Int) (ofs_ra ofs_link : Ptrofs)
  | Pbuiltin (ef : AST.external_function) (args : List (AST.builtin_arg preg)) (res : AST.builtin_res preg)
  /- Instructions not generated by `Asmgen` -- TO CHECK -/
  | Padcl_ri (rd : ireg) (n : I32)
  | Padcl_rr (rd : ireg) (r2 : ireg)
  | Paddl_mi (a : addrmode) (n : I32)
  | Paddl_rr (rd : ireg) (r2 : ireg)
  | Pbsfl (rd : ireg) (r1 : ireg)
  | Pbsfq (rd : ireg) (r1 : ireg)
  | Pbsrl (rd : ireg) (r1 : ireg)
  | Pbsrq (rd : ireg) (r1 : ireg)
  | Pbswap64 (rd : ireg)
  | Pbswap32 (rd : ireg)
  | Pbswap16 (rd : ireg)
  | Pcfi_adjust (n : I32)
  | Pfmadd132 (rd : freg) (r2 : freg) (r3 : freg)
  | Pfmadd213 (rd : freg) (r2 : freg) (r3 : freg)
  | Pfmadd231 (rd : freg) (r2 : freg) (r3 : freg)
  | Pfmsub132 (rd : freg) (r2 : freg) (r3 : freg)
  | Pfmsub213 (rd : freg) (r2 : freg) (r3 : freg)
  | Pfmsub231 (rd : freg) (r2 : freg) (r3 : freg)
  | Pfnmadd132 (rd : freg) (r2 : freg) (r3 : freg)
  | Pfnmadd213 (rd : freg) (r2 : freg) (r3 : freg)
  | Pfnmadd231 (rd : freg) (r2 : freg) (r3 : freg)
  | Pfnmsub132 (rd : freg) (r2 : freg) (r3 : freg)
  | Pfnmsub213 (rd : freg) (r2 : freg) (r3 : freg)
  | Pfnmsub231 (rd : freg) (r2 : freg) (r3 : freg)
  | Pmaxsd (rd : freg) (r2 : freg)
  | Pminsd (rd : freg) (r2 : freg)
  | Pmovb_rm (rd : ireg) (a : addrmode)
  | Pmovq_rf (rd : ireg) (r1 : freg)
  | Pmovsq_mr (a : addrmode) (rs : freg)
  | Pmovsq_rm (rd : freg) (a : addrmode)
  | Pmovsb
  | Pmovsw
  | Pmovw_rm (rd : ireg) (ad : addrmode)
  | Pnop
  | Prep_movsl
  | Psbbl_rr (rd : ireg) (r2 : ireg)
  | Psqrtsd (rd : freg) (r1 : freg)
  | Psubl_ri (rd : ireg) (n : I32)
  | Psubq_ri (rd : ireg) (n : I64)
  deriving Inhabited

abbrev code := List instruction

structure function : Type where
  mkfunction ::
  fn_sig : AST.signature
  fn_code : code
  deriving Inhabited

abbrev fundef := AST.fundef function

abbrev program := AST.program fundef Unit

/-! # Operational semantics -/

abbrev preg_eq : (x y : preg) → Decidable (x = y) := inferInstance

namespace PregEq

abbrev t := preg

abbrev eq := preg_eq

end PregEq

-- Rocq: Module Pregmap := EMap(PregEq).
-- Lean: `Pregmap.t val` is the function type `preg → Val`; `Pregmap.set` is the Lean-only
-- `Regset.set` below (same body as `EMap.set`).

abbrev regset := preg → val

abbrev genv := Globalenvs.Genv.t fundef Unit

-- Rocq: Declare Scope asm.

-- Rocq: Notation "a # b" := (a b) (at level 1, only parsing) : asm.

-- Rocq: Notation "a # b <- c" := (Pregmap.set b c a) (at level 1, b at next level) : asm.

-- Rocq: Open Scope asm.

-- Lean: `Pregmap.init`, `Pregmap.set` (Rocq: `EMap(PregEq)`; `rs#r <- v` is `Regset.set r v rs`) and
-- their `gss`/`gso` lemmas.
namespace Regset

def init (value : val) : regset := fun _ => value

def set (reg : preg) (value : val) (rs : regset) : regset :=
  fun other => if other = reg then value else rs other

@[simp] theorem getSetSame (r : preg) (v : val) (rs : regset) : set r v rs r = v := by
  simp [set]

@[simp] theorem getSetOther {r r' : preg} (h : r' ≠ r) (v : val) (rs : regset) :
    set r v rs r' = rs r' := by simp [set, h]

end Regset

/-- Undefining some registers -/

def undef_regs : List preg → regset → regset
  | [], rs => rs
  | r :: rest, rs => undef_regs rest (Regset.set r .Vundef rs)

/-- Assigning a register pair -/

def set_pair : AST.rpair preg → val → regset → regset
  | .One r, value, rs => Regset.set r value rs
  | .Twolong hi lo, value, rs =>
      Regset.set lo (Val.loword value) (Regset.set hi (Val.hiword value) rs)

/-- Assigning the result of a builtin -/

def set_res : AST.builtin_res preg → val → regset → regset
  | .BR r, value, rs => Regset.set r value rs
  | .BR_none, _, rs => rs
  | .BR_splitlong hi lo, value, rs =>
      set_res lo (Val.loword value) (set_res hi (Val.hiword value) rs)

section RELSEM

/-- Looking up instructions in a code sequence by position. -/

def find_instr : Int → code → Option instruction
  | _, [] => none
  | pos, i :: code => if pos = 0 then some i else find_instr (pos - 1) code

/-- Position corresponding to a label -/

def is_label (label : label) : instruction → Bool
  | .Plabel label' => label == label'
  | _ => false

theorem is_label_correct :
    ∀ lbl instr,
    if is_label lbl instr then instr = .Plabel lbl else instr ≠ .Plabel lbl := by
  intro lbl instr
  cases instr <;> simp [is_label]
  case Plabel l => by_cases h : lbl = l <;> simp_all [eq_comm]

def label_pos (label : label) : Int → code → Option Int
  | _, [] => none
  | pos, instr :: code =>
      if is_label label instr then some (pos + 1) else label_pos label (pos + 1) code

variable (ge : genv)

/-- Evaluating an addressing mode -/

-- Lean: Rocq's `let '(Addrmode base ofs const) := a in` is written with the projections.
def eval_addrmode32 (a : addrmode) (rs : regset) : val :=
  Val.add  (match a.base with
             | none => .Vint Int.zero
             | some r => rs r)
  (Val.add (match a.ofs with
             | none => .Vint Int.zero
             | some (r, sc) =>
                if sc = 1
                then rs r
                else Val.mul (rs r) (.Vint (Int.repr sc)))
           (match a.const with
            | .inl ofs => .Vint (Int.repr ofs)
            | .inr (id, ofs) => Globalenvs.Genv.symbol_address ge id ofs))

def eval_addrmode64 (a : addrmode) (rs : regset) : val :=
  Val.addl (match a.base with
             | none => .Vlong Int64.zero
             | some r => rs r)
  (Val.addl (match a.ofs with
             | none => .Vlong Int64.zero
             | some (r, sc) =>
                if sc = 1
                then rs r
                else Val.mull (rs r) (.Vlong (Int64.repr sc)))
           (match a.const with
            | .inl ofs => .Vlong (Int64.repr ofs)
            | .inr (id, ofs) => Globalenvs.Genv.symbol_address ge id ofs))

def eval_addrmode (a : addrmode) (rs : regset) : val :=
  if Archi.ptr64 then eval_addrmode64 ge a rs else eval_addrmode32 ge a rs

/-! Performing a comparison -/

/-- Integer comparison between x and y:
-       ZF = 1 if x = y, 0 if x != y
-       CF = 1 if x <u y, 0 if x >=u y
-       SF = 1 if x - y is negative, 0 if x - y is positive
-       OF = 1 if x - y overflows (signed), 0 if not
-       PF is undefined -/

def compare_ints (x y : val) (rs : regset) (m : Mem.mem) : regset :=
  Regset.set (.CR .PF) .Vundef <|
  Regset.set (.CR .OF) (Val.sub_overflow x y) <|
  Regset.set (.CR .SF) (Val.negative (Val.sub x y)) <|
  Regset.set (.CR .CF) (Val.cmpu (Mem.valid_pointer m) .Clt x y) <|
  Regset.set (.CR .ZF) (Val.cmpu (Mem.valid_pointer m) .Ceq x y) rs

def compare_longs (x y : val) (rs : regset) (m : Mem.mem) : regset :=
  Regset.set (.CR .PF) .Vundef <|
  Regset.set (.CR .OF) (Val.subl_overflow x y) <|
  Regset.set (.CR .SF) (Val.negativel (Val.subl x y)) <|
  Regset.set (.CR .CF) (Val.maketotal (Val.cmplu (Mem.valid_pointer m) .Clt x y)) <|
  Regset.set (.CR .ZF) (Val.maketotal (Val.cmplu (Mem.valid_pointer m) .Ceq x y)) rs

/-- Floating-point comparison between x and y:
-       ZF = 1 if x=y or unordered, 0 if x<>y and ordered
-       CF = 1 if x<y or unordered, 0 if x>=y.
-       PF = 1 if unordered, 0 if ordered.
-       SF and 0F are undefined -/

def compare_floats : val → val → regset → regset
  | .Vfloat x, .Vfloat y, rs =>
      Regset.set (.CR .OF) .Vundef <| Regset.set (.CR .SF) .Vundef <|
      Regset.set (.CR .PF) (Val.of_bool (!Float.ordered x y)) <|
      Regset.set (.CR .CF) (Val.of_bool (!Float.cmp .Cge x y)) <|
      Regset.set (.CR .ZF) (Val.of_bool (Float.cmp .Ceq x y || !Float.ordered x y)) rs
  | _, _, rs => undef_regs [.CR .ZF, .CR .CF, .CR .PF, .CR .SF, .CR .OF] rs

def compare_floats32 : val → val → regset → regset
  | .Vsingle x, .Vsingle y, rs =>
      Regset.set (.CR .OF) .Vundef <| Regset.set (.CR .SF) .Vundef <|
      Regset.set (.CR .PF) (Val.of_bool (!Float32.ordered x y)) <|
      Regset.set (.CR .CF) (Val.of_bool (!Float32.cmp .Cge x y)) <|
      Regset.set (.CR .ZF) (Val.of_bool (Float32.cmp .Ceq x y || !Float32.ordered x y)) rs
  | _, _, rs => undef_regs [.CR .ZF, .CR .CF, .CR .PF, .CR .SF, .CR .OF] rs

/-- Testing a condition -/

def eval_testcond (c : testcond) (rs : regset) : Option Bool :=
  match c with
  | .Cond_e =>
      match rs (.CR .ZF) with
      | .Vint n => some (Int.eq n Int.one)
      | _ => none
  | .Cond_ne =>
      match rs (.CR .ZF) with
      | .Vint n => some (Int.eq n Int.zero)
      | _ => none
  | .Cond_b =>
      match rs (.CR .CF) with
      | .Vint n => some (Int.eq n Int.one)
      | _ => none
  | .Cond_be =>
      match rs (.CR .CF), rs (.CR .ZF) with
      | .Vint c, .Vint z => some (Int.eq c Int.one || Int.eq z Int.one)
      | _, _ => none
  | .Cond_ae =>
      match rs (.CR .CF) with
      | .Vint n => some (Int.eq n Int.zero)
      | _ => none
  | .Cond_a =>
      match rs (.CR .CF), rs (.CR .ZF) with
      | .Vint c, .Vint z => some (Int.eq c Int.zero && Int.eq z Int.zero)
      | _, _ => none
  | .Cond_l =>
      match rs (.CR .OF), rs (.CR .SF) with
      | .Vint o, .Vint s => some (Int.eq (Int.xor o s) Int.one)
      | _, _ => none
  | .Cond_le =>
      match rs (.CR .OF), rs (.CR .SF), rs (.CR .ZF) with
      | .Vint o, .Vint s, .Vint z => some (Int.eq (Int.xor o s) Int.one || Int.eq z Int.one)
      | _, _, _ => none
  | .Cond_ge =>
      match rs (.CR .OF), rs (.CR .SF) with
      | .Vint o, .Vint s => some (Int.eq (Int.xor o s) Int.zero)
      | _, _ => none
  | .Cond_g =>
      match rs (.CR .OF), rs (.CR .SF), rs (.CR .ZF) with
      | .Vint o, .Vint s, .Vint z => some (Int.eq (Int.xor o s) Int.zero && Int.eq z Int.zero)
      | _, _, _ => none
  | .Cond_p =>
      match rs (.CR .PF) with
      | .Vint n => some (Int.eq n Int.one)
      | _ => none
  | .Cond_np =>
      match rs (.CR .PF) with
      | .Vint n => some (Int.eq n Int.zero)
      | _ => none

/-- The semantics is purely small-step and defined as a function
  from the current state (a register set + a memory state)
  to either `Next rs' m'` where `rs'` and `m'` are the updated register
  set and memory state after execution of the instruction at `rs#PC`,
  or `Stuck` if the processor is stuck. -/

inductive outcome : Type where
  | Next (rs : regset) (m : Mem.mem)
  | Stuck

/-- Manipulations over the `PC` register: continuing with the next
  instruction (`nextinstr`) or branching to a label (`goto_label`).
  `nextinstr_nf` is a variant of `nextinstr` that sets condition flags
  to `Vundef` in addition to incrementing the `PC`. -/

def nextinstr (rs : regset) : regset :=
  Regset.set .PC (Val.offset_ptr (rs .PC) Ptrofs.one) rs

def nextinstr_nf (rs : regset) : regset :=
  nextinstr (undef_regs [.CR .ZF, .CR .CF, .CR .PF, .CR .SF, .CR .OF] rs)

def goto_label (f : function) (label : label) (rs : regset) (m : Mem.mem) : outcome :=
  match label_pos label 0 f.fn_code, rs .PC with
  | some pos, .Vptr block _ => .Next (Regset.set .PC (.Vptr block (Ptrofs.repr pos)) rs) m
  | _, _ => .Stuck

/-- Auxiliaries for memory accesses. -/

def exec_load (chunk : AST.memory_chunk) (m : Mem.mem)
    (a : addrmode) (rs : regset) (rd : preg) : outcome :=
  match Mem.loadv chunk m (eval_addrmode ge a rs) with
  | some value => .Next (nextinstr_nf (Regset.set rd value rs)) m
  | none => .Stuck

def exec_store (chunk : AST.memory_chunk) (m : Mem.mem)
    (a : addrmode) (rs : regset) (src : preg) (destroyed : List preg) : outcome :=
  match Mem.storev chunk m (eval_addrmode ge a rs) (rs src) with
  | some m' => .Next (nextinstr_nf (undef_regs destroyed rs)) m'
  | none => .Stuck

/-- Execution of a single instruction `i` in initial state
    `rs` and `m`.  Return updated state.  For instructions
    that correspond to actual IA32 instructions, the cases are
    straightforward transliterations of the informal descriptions
    given in the IA32 reference manuals.  For pseudo-instructions,
    refer to the informal descriptions given above.

    Note that we set to `Vundef` the registers used as temporaries by
    the expansions of the pseudo-instructions, so that the IA32 code
    we generate cannot use those registers to hold values that must
    survive the execution of the pseudo-instruction.

    Concerning condition flags, the comparison instructions set them
    accurately; other instructions (moves, `lea`) preserve them;
    and all other instruction set those flags to `Vundef`, to reflect
    the fact that the processor updates some or all of those flags,
    but we do not need to model this precisely. -/

-- Lean: `rs#rd <- v` is `Regset.set rd v rs`; `rs#r` is `rs r`.
def exec_instr (f : function) (i : instruction) (rs : regset) (m : Mem.mem) : outcome :=
  match i with
  /- Moves -/
  | .Pmov_rr rd r1 =>
      .Next (nextinstr (Regset.set rd (rs r1) rs)) m
  | .Pmovl_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (.Vint n) rs)) m
  | .Pmovq_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (.Vlong n) rs)) m
  | .Pmov_rs rd id =>
      .Next (nextinstr_nf (Regset.set rd (Globalenvs.Genv.symbol_address ge id Ptrofs.zero) rs)) m
  | .Pmovl_rm rd a =>
      exec_load ge .Mint32 m a rs rd
  | .Pmovq_rm rd a =>
      exec_load ge .Mint64 m a rs rd
  | .Pmovl_mr a r1 =>
      exec_store ge .Mint32 m a rs r1 []
  | .Pmovq_mr a r1 =>
      exec_store ge .Mint64 m a rs r1 []
  | .Pmovsd_ff rd r1 =>
      .Next (nextinstr (Regset.set rd (rs r1) rs)) m
  | .Pmovsd_fi rd n =>
      .Next (nextinstr (Regset.set rd (.Vfloat n) rs)) m
  | .Pmovsd_fm rd a =>
      exec_load ge .Mfloat64 m a rs rd
  | .Pmovsd_mf a r1 =>
      exec_store ge .Mfloat64 m a rs r1 []
  | .Pmovss_fi rd n =>
      .Next (nextinstr (Regset.set rd (.Vsingle n) rs)) m
  | .Pmovss_fm rd a =>
      exec_load ge .Mfloat32 m a rs rd
  | .Pmovss_mf a r1 =>
      exec_store ge .Mfloat32 m a rs r1 []
  | .Pfldl_m a =>
      exec_load ge .Mfloat64 m a rs .ST0
  | .Pfstpl_m a =>
      exec_store ge .Mfloat64 m a rs .ST0 [.ST0]
  | .Pflds_m a =>
      exec_load ge .Mfloat32 m a rs .ST0
  | .Pfstps_m a =>
      exec_store ge .Mfloat32 m a rs .ST0 [.ST0]
  /- Moves with conversion -/
  | .Pmovb_mr a r1 =>
      exec_store ge .Mint8unsigned m a rs r1 []
  | .Pmovw_mr a r1 =>
      exec_store ge .Mint16unsigned m a rs r1 []
  | .Pmovzb_rr rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.zero_ext 8 (rs r1)) rs)) m
  | .Pmovzb_rm rd a =>
      exec_load ge .Mint8unsigned m a rs rd
  | .Pmovsb_rr rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.sign_ext 8 (rs r1)) rs)) m
  | .Pmovsb_rm rd a =>
      exec_load ge .Mint8signed m a rs rd
  | .Pmovzw_rr rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.zero_ext 16 (rs r1)) rs)) m
  | .Pmovzw_rm rd a =>
      exec_load ge .Mint16unsigned m a rs rd
  | .Pmovsw_rr rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.sign_ext 16 (rs r1)) rs)) m
  | .Pmovsw_rm rd a =>
      exec_load ge .Mint16signed m a rs rd
  | .Pmovzl_rr rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.longofintu (rs r1)) rs)) m
  | .Pmovsl_rr rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.longofint (rs r1)) rs)) m
  | .Pmovls_rr rd =>
      .Next (nextinstr (Regset.set rd (Val.loword (rs rd)) rs)) m
  | .Pcvtsd2ss_ff rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.singleoffloat (rs r1)) rs)) m
  | .Pcvtss2sd_ff rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.floatofsingle (rs r1)) rs)) m
  | .Pcvttsd2si_rf rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.maketotal (Val.intoffloat (rs r1))) rs)) m
  | .Pcvtsi2sd_fr rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.maketotal (Val.floatofint (rs r1))) rs)) m
  | .Pcvttss2si_rf rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.maketotal (Val.intofsingle (rs r1))) rs)) m
  | .Pcvtsi2ss_fr rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.maketotal (Val.singleofint (rs r1))) rs)) m
  | .Pcvttsd2sl_rf rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.maketotal (Val.longoffloat (rs r1))) rs)) m
  | .Pcvtsl2sd_fr rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.maketotal (Val.floatoflong (rs r1))) rs)) m
  | .Pcvttss2sl_rf rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.maketotal (Val.longofsingle (rs r1))) rs)) m
  | .Pcvtsl2ss_fr rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.maketotal (Val.singleoflong (rs r1))) rs)) m
  /- Integer arithmetic -/
  | .Pleal rd a =>
      .Next (nextinstr (Regset.set rd (eval_addrmode32 ge a rs) rs)) m
  | .Pleaq rd a =>
      .Next (nextinstr (Regset.set rd (eval_addrmode64 ge a rs) rs)) m
  | .Pnegl rd =>
      .Next (nextinstr_nf (Regset.set rd (Val.neg (rs rd)) rs)) m
  | .Pnegq rd =>
      .Next (nextinstr_nf (Regset.set rd (Val.negl (rs rd)) rs)) m
  | .Paddl_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.add (rs rd) (.Vint n)) rs)) m
  | .Paddq_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.addl (rs rd) (.Vlong n)) rs)) m
  | .Psubl_rr rd r1 =>
      .Next (nextinstr_nf (Regset.set rd (Val.sub (rs rd) (rs r1)) rs)) m
  | .Psubq_rr rd r1 =>
      .Next (nextinstr_nf (Regset.set rd (Val.subl (rs rd) (rs r1)) rs)) m
  | .Pimull_rr rd r1 =>
      .Next (nextinstr_nf (Regset.set rd (Val.mul (rs rd) (rs r1)) rs)) m
  | .Pimulq_rr rd r1 =>
      .Next (nextinstr_nf (Regset.set rd (Val.mull (rs rd) (rs r1)) rs)) m
  | .Pimull_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.mul (rs rd) (.Vint n)) rs)) m
  | .Pimulq_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.mull (rs rd) (.Vlong n)) rs)) m
  | .Pimull_r r1 =>
      .Next (nextinstr_nf (Regset.set .RDX (Val.mulhs (rs .RAX) (rs r1))
                            (Regset.set .RAX (Val.mul (rs .RAX) (rs r1)) rs))) m
  | .Pimulq_r r1 =>
      .Next (nextinstr_nf (Regset.set .RDX (Val.mullhs (rs .RAX) (rs r1))
                            (Regset.set .RAX (Val.mull (rs .RAX) (rs r1)) rs))) m
  | .Pmull_r r1 =>
      .Next (nextinstr_nf (Regset.set .RDX (Val.mulhu (rs .RAX) (rs r1))
                            (Regset.set .RAX (Val.mul (rs .RAX) (rs r1)) rs))) m
  | .Pmulq_r r1 =>
      .Next (nextinstr_nf (Regset.set .RDX (Val.mullhu (rs .RAX) (rs r1))
                            (Regset.set .RAX (Val.mull (rs .RAX) (rs r1)) rs))) m
  | .Pcltd =>
      .Next (nextinstr_nf (Regset.set .RDX (Val.shr (rs .RAX) (.Vint (Int.repr 31))) rs)) m
  | .Pcqto =>
      .Next (nextinstr_nf (Regset.set .RDX (Val.shrl (rs .RAX) (.Vint (Int.repr 63))) rs)) m
  | .Pdivl r1 =>
      match rs .RDX, rs .RAX, rs r1 with
      | .Vint nh, .Vint nl, .Vint d =>
          match Int.divmodu2 nh nl d with
          | some (q, r) => .Next (nextinstr_nf (Regset.set .RDX (.Vint r)
                                                (Regset.set .RAX (.Vint q) rs))) m
          | none => .Stuck
      | _, _, _ => .Stuck
  | .Pdivq r1 =>
      match rs .RDX, rs .RAX, rs r1 with
      | .Vlong nh, .Vlong nl, .Vlong d =>
          match Int64.divmodu2 nh nl d with
          | some (q, r) => .Next (nextinstr_nf (Regset.set .RDX (.Vlong r)
                                                (Regset.set .RAX (.Vlong q) rs))) m
          | none => .Stuck
      | _, _, _ => .Stuck
  | .Pidivl r1 =>
      match rs .RDX, rs .RAX, rs r1 with
      | .Vint nh, .Vint nl, .Vint d =>
          match Int.divmods2 nh nl d with
          | some (q, r) => .Next (nextinstr_nf (Regset.set .RDX (.Vint r)
                                                (Regset.set .RAX (.Vint q) rs))) m
          | none => .Stuck
      | _, _, _ => .Stuck
  | .Pidivq r1 =>
      match rs .RDX, rs .RAX, rs r1 with
      | .Vlong nh, .Vlong nl, .Vlong d =>
          match Int64.divmods2 nh nl d with
          | some (q, r) => .Next (nextinstr_nf (Regset.set .RDX (.Vlong r)
                                                (Regset.set .RAX (.Vlong q) rs))) m
          | none => .Stuck
      | _, _, _ => .Stuck
  | .Pandl_rr rd r1 =>
      .Next (nextinstr_nf (Regset.set rd (Val.and (rs rd) (rs r1)) rs)) m
  | .Pandq_rr rd r1 =>
      .Next (nextinstr_nf (Regset.set rd (Val.andl (rs rd) (rs r1)) rs)) m
  | .Pandl_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.and (rs rd) (.Vint n)) rs)) m
  | .Pandq_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.andl (rs rd) (.Vlong n)) rs)) m
  | .Porl_rr rd r1 =>
      .Next (nextinstr_nf (Regset.set rd (Val.or (rs rd) (rs r1)) rs)) m
  | .Porq_rr rd r1 =>
      .Next (nextinstr_nf (Regset.set rd (Val.orl (rs rd) (rs r1)) rs)) m
  | .Porl_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.or (rs rd) (.Vint n)) rs)) m
  | .Porq_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.orl (rs rd) (.Vlong n)) rs)) m
  | .Pxorl_r rd =>
      .Next (nextinstr_nf (Regset.set rd Vzero rs)) m
  | .Pxorq_r rd =>
      .Next (nextinstr_nf (Regset.set rd (.Vlong Int64.zero) rs)) m
  | .Pxorl_rr rd r1 =>
      .Next (nextinstr_nf (Regset.set rd (Val.xor (rs rd) (rs r1)) rs)) m
  | .Pxorq_rr rd r1 =>
      .Next (nextinstr_nf (Regset.set rd (Val.xorl (rs rd) (rs r1)) rs)) m
  | .Pxorl_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.xor (rs rd) (.Vint n)) rs)) m
  | .Pxorq_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.xorl (rs rd) (.Vlong n)) rs)) m
  | .Pnotl rd =>
      .Next (nextinstr_nf (Regset.set rd (Val.notint (rs rd)) rs)) m
  | .Pnotq rd =>
      .Next (nextinstr_nf (Regset.set rd (Val.notl (rs rd)) rs)) m
  | .Psall_rcl rd =>
      .Next (nextinstr_nf (Regset.set rd (Val.shl (rs rd) (rs .RCX)) rs)) m
  | .Psalq_rcl rd =>
      .Next (nextinstr_nf (Regset.set rd (Val.shll (rs rd) (rs .RCX)) rs)) m
  | .Psall_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.shl (rs rd) (.Vint n)) rs)) m
  | .Psalq_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.shll (rs rd) (.Vint n)) rs)) m
  | .Pshrl_rcl rd =>
      .Next (nextinstr_nf (Regset.set rd (Val.shru (rs rd) (rs .RCX)) rs)) m
  | .Pshrq_rcl rd =>
      .Next (nextinstr_nf (Regset.set rd (Val.shrlu (rs rd) (rs .RCX)) rs)) m
  | .Pshrl_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.shru (rs rd) (.Vint n)) rs)) m
  | .Pshrq_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.shrlu (rs rd) (.Vint n)) rs)) m
  | .Psarl_rcl rd =>
      .Next (nextinstr_nf (Regset.set rd (Val.shr (rs rd) (rs .RCX)) rs)) m
  | .Psarq_rcl rd =>
      .Next (nextinstr_nf (Regset.set rd (Val.shrl (rs rd) (rs .RCX)) rs)) m
  | .Psarl_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.shr (rs rd) (.Vint n)) rs)) m
  | .Psarq_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.shrl (rs rd) (.Vint n)) rs)) m
  | .Pshld_ri rd r1 n =>
      .Next (nextinstr_nf
              (Regset.set rd (Val.or (Val.shl (rs rd) (.Vint n))
                                (Val.shru (rs r1) (.Vint (Int.sub Int.iwordsize n)))) rs)) m
  | .Prorl_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.ror (rs rd) (.Vint n)) rs)) m
  | .Prorq_ri rd n =>
      .Next (nextinstr_nf (Regset.set rd (Val.rorl (rs rd) (.Vint n)) rs)) m
  | .Pcmpl_rr r1 r2 =>
      .Next (nextinstr (compare_ints (rs r1) (rs r2) rs m)) m
  | .Pcmpq_rr r1 r2 =>
      .Next (nextinstr (compare_longs (rs r1) (rs r2) rs m)) m
  | .Pcmpl_ri r1 n =>
      .Next (nextinstr (compare_ints (rs r1) (.Vint n) rs m)) m
  | .Pcmpq_ri r1 n =>
      .Next (nextinstr (compare_longs (rs r1) (.Vlong n) rs m)) m
  | .Ptestl_rr r1 r2 =>
      .Next (nextinstr (compare_ints (Val.and (rs r1) (rs r2)) Vzero rs m)) m
  | .Ptestq_rr r1 r2 =>
      .Next (nextinstr (compare_longs (Val.andl (rs r1) (rs r2)) (.Vlong Int64.zero) rs m)) m
  | .Ptestl_ri r1 n =>
      .Next (nextinstr (compare_ints (Val.and (rs r1) (.Vint n)) Vzero rs m)) m
  | .Ptestq_ri r1 n =>
      .Next (nextinstr (compare_longs (Val.andl (rs r1) (.Vlong n)) (.Vlong Int64.zero) rs m)) m
  | .Pcmov c rd r1 =>
      let v :=
        match eval_testcond c rs with
        | some b => if b then rs r1 else rs rd
        | none   => .Vundef
      .Next (nextinstr (Regset.set rd v rs)) m
  | .Psetcc c rd =>
      .Next (nextinstr (Regset.set rd (Val.of_optbool (eval_testcond c rs)) rs)) m
  /- Arithmetic operations over double-precision floats -/
  | .Paddd_ff rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.addf (rs rd) (rs r1)) rs)) m
  | .Psubd_ff rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.subf (rs rd) (rs r1)) rs)) m
  | .Pmuld_ff rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.mulf (rs rd) (rs r1)) rs)) m
  | .Pdivd_ff rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.divf (rs rd) (rs r1)) rs)) m
  | .Pnegd rd =>
      .Next (nextinstr (Regset.set rd (Val.negf (rs rd)) rs)) m
  | .Pabsd rd =>
      .Next (nextinstr (Regset.set rd (Val.absf (rs rd)) rs)) m
  | .Pcomisd_ff r1 r2 =>
      .Next (nextinstr (compare_floats (rs r1) (rs r2) rs)) m
  | .Pxorpd_f rd =>
      .Next (nextinstr_nf (Regset.set rd (.Vfloat Float.zero) rs)) m
  | .Pmaxsd rd r1 =>
      .Next (nextinstr (Regset.set rd (Op.maxf (rs rd) (rs r1)) rs)) m
  | .Pminsd rd r1 =>
      .Next (nextinstr (Regset.set rd (Op.minf (rs rd) (rs r1)) rs)) m
  /- Arithmetic operations over single-precision floats -/
  | .Padds_ff rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.addfs (rs rd) (rs r1)) rs)) m
  | .Psubs_ff rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.subfs (rs rd) (rs r1)) rs)) m
  | .Pmuls_ff rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.mulfs (rs rd) (rs r1)) rs)) m
  | .Pdivs_ff rd r1 =>
      .Next (nextinstr (Regset.set rd (Val.divfs (rs rd) (rs r1)) rs)) m
  | .Pnegs rd =>
      .Next (nextinstr (Regset.set rd (Val.negfs (rs rd)) rs)) m
  | .Pabss rd =>
      .Next (nextinstr (Regset.set rd (Val.absfs (rs rd)) rs)) m
  | .Pcomiss_ff r1 r2 =>
      .Next (nextinstr (compare_floats32 (rs r1) (rs r2) rs)) m
  | .Pxorps_f rd =>
      .Next (nextinstr_nf (Regset.set rd (.Vsingle Float32.zero) rs)) m
  /- Branches and calls -/
  | .Pjmp_l lbl =>
      goto_label f lbl rs m
  | .Pjmp_s id _sg =>
      .Next (Regset.set .PC (Globalenvs.Genv.symbol_address ge id Ptrofs.zero) rs) m
  | .Pjmp_r r _sg =>
      .Next (Regset.set .PC (rs r) rs) m
  | .Pjcc cond lbl =>
      match eval_testcond cond rs with
      | some true => goto_label f lbl rs m
      | some false => .Next (nextinstr rs) m
      | none => .Stuck
  | .Pjcc2 cond1 cond2 lbl =>
      match eval_testcond cond1 rs, eval_testcond cond2 rs with
      | some true, some true => goto_label f lbl rs m
      | some _, some _ => .Next (nextinstr rs) m
      | _, _ => .Stuck
  | .Pjmptbl r tbl =>
      match rs r with
      | .Vint n =>
          match list_nth_z tbl (Int.unsigned n) with
          | none => .Stuck
          | some lbl => goto_label f lbl (Regset.set .RDX .Vundef (Regset.set .RAX .Vundef rs)) m
      | _ => .Stuck
  | .Pcall_s id _sg =>
      .Next (Regset.set .PC (Globalenvs.Genv.symbol_address ge id Ptrofs.zero)
              (Regset.set .RA (Val.offset_ptr (rs .PC) Ptrofs.one) rs)) m
  | .Pcall_r r _sg =>
      .Next (Regset.set .PC (rs r) (Regset.set .RA (Val.offset_ptr (rs .PC) Ptrofs.one) rs)) m
  | .Pret =>
      .Next (Regset.set .PC (rs .RA) rs) m
  /- Saving and restoring registers -/
  | .Pmov_rm_a rd a =>
      exec_load ge (if Archi.ptr64 then .Many64 else .Many32) m a rs rd
  | .Pmov_mr_a a r1 =>
      exec_store ge (if Archi.ptr64 then .Many64 else .Many32) m a rs r1 []
  | .Pmovsd_fm_a rd a =>
      exec_load ge .Many64 m a rs rd
  | .Pmovsd_mf_a a r1 =>
      exec_store ge .Many64 m a rs r1 []
  /- Pseudo-instructions -/
  | .Plabel _lbl =>
      .Next (nextinstr rs) m
  | .Pallocframe sz ofs_ra ofs_link =>
      let (m1, stk) := Mem.alloc m 0 sz
      let sp := Vptr stk Ptrofs.zero
      match Mem.storev .Mptr m1 (Val.offset_ptr sp ofs_link) (rs .RSP) with
      | none => .Stuck
      | some m2 =>
          match Mem.storev .Mptr m2 (Val.offset_ptr sp ofs_ra) (rs .RA) with
          | none => .Stuck
          | some m3 => .Next (nextinstr (Regset.set .RSP sp (Regset.set .RAX (rs .RSP) rs))) m3
  | .Pfreeframe sz ofs_ra ofs_link =>
      match Mem.loadv .Mptr m (Val.offset_ptr (rs .RSP) ofs_ra) with
      | none => .Stuck
      | some ra =>
          match Mem.loadv .Mptr m (Val.offset_ptr (rs .RSP) ofs_link) with
          | none => .Stuck
          | some sp =>
              match rs .RSP with
              | .Vptr stk _ofs =>
                  match Mem.free m stk 0 sz with
                  | none => .Stuck
                  | some m' => .Next (nextinstr (Regset.set .RA ra (Regset.set .RSP sp rs))) m'
              | _ => .Stuck
  | .Pbuiltin _ef _args _res =>
      .Stuck                             -- treated specially below
  /- The following instructions and directives are not generated
      directly by `Asmgen`, so we do not model them. -/
  | .Padcl_ri _ _
  | .Padcl_rr _ _
  | .Paddl_mi _ _
  | .Paddl_rr _ _
  | .Pbsfl _ _
  | .Pbsfq _ _
  | .Pbsrl _ _
  | .Pbsrq _ _
  | .Pbswap64 _
  | .Pbswap32 _
  | .Pbswap16 _
  | .Pcfi_adjust _
  | .Pfmadd132 _ _ _
  | .Pfmadd213 _ _ _
  | .Pfmadd231 _ _ _
  | .Pfmsub132 _ _ _
  | .Pfmsub213 _ _ _
  | .Pfmsub231 _ _ _
  | .Pfnmadd132 _ _ _
  | .Pfnmadd213 _ _ _
  | .Pfnmadd231 _ _ _
  | .Pfnmsub132 _ _ _
  | .Pfnmsub213 _ _ _
  | .Pfnmsub231 _ _ _
  | .Pmovb_rm _ _
  | .Pmovq_rf _ _
  | .Pmovsq_rm _ _
  | .Pmovsq_mr _ _
  | .Pmovsb
  | .Pmovsw
  | .Pmovw_rm _ _
  | .Pnop
  | .Prep_movsl
  | .Psbbl_rr _ _
  | .Psqrtsd _ _
  | .Psubl_ri _ _
  | .Psubq_ri _ _ => .Stuck
/-- Translation of the LTL/Linear/Mach view of machine registers
  to the Asm view. -/

def preg_of : mreg → preg
  | .AX => .IR .RAX | .BX => .IR .RBX | .CX => .IR .RCX | .DX => .IR .RDX
  | .SI => .IR .RSI | .DI => .IR .RDI | .BP => .IR .RBP
  | .R8 => .IR .R8 | .R9 => .IR .R9 | .R10 => .IR .R10 | .R11 => .IR .R11
  | .R12 => .IR .R12 | .R13 => .IR .R13 | .R14 => .IR .R14 | .R15 => .IR .R15
  | .X0 => .FR .XMM0 | .X1 => .FR .XMM1 | .X2 => .FR .XMM2 | .X3 => .FR .XMM3
  | .X4 => .FR .XMM4 | .X5 => .FR .XMM5 | .X6 => .FR .XMM6 | .X7 => .FR .XMM7
  | .X8 => .FR .XMM8 | .X9 => .FR .XMM9 | .X10 => .FR .XMM10 | .X11 => .FR .XMM11
  | .X12 => .FR .XMM12 | .X13 => .FR .XMM13 | .X14 => .FR .XMM14 | .X15 => .FR .XMM15
  | .FP0 => .ST0

/-- Undefine all registers except SP and callee-save registers -/

-- Lean: Rocq's `In_dec preg_eq`: list membership decided by `DecidableEq preg` (`preg` also
-- derives a `BEq`, not known to be lawful, which hides core's instance).
private instance preg_In_dec (r : preg) (l : List preg) : Decidable (r ∈ l) :=
  @List.instDecidableMemOfLawfulBEq _ instBEqOfDecidableEq _ r l

def undef_caller_save_regs (rs : regset) : regset :=
  fun r =>
    if decide (r = RSP)
    || decide (r ∈ List.map preg_of (List.filter is_callee_save all_mregs))
    then rs r
    else .Vundef

/-- Extract the values of the arguments of an external call.
    We exploit the calling conventions from module `Conventions`, except that
    we use machine registers instead of locations. -/

inductive extcall_arg (rs : regset) (m : Mem.mem) : Locations.loc → val → Prop where
  | extcall_arg_reg (r : mreg) : extcall_arg rs m (.R r) (rs (preg_of r))
  | extcall_arg_stack (ofs : Int) (ty : AST.typ) (byteOfs : Int) (value : val) :
      byteOfs = Stacklayout.fe_ofs_arg + 4 * ofs →
      Mem.loadv (AST.chunk_of_type ty) m
        (Val.offset_ptr (rs preg.RSP) (Ptrofs.repr byteOfs)) = some value →
      extcall_arg rs m (.S .Outgoing ofs ty) value

inductive extcall_arg_pair (rs : regset) (m : Mem.mem) : AST.rpair Locations.loc → val → Prop where
  | extcall_arg_one (loc value) : extcall_arg rs m loc value →
      extcall_arg_pair rs m (.One loc) value
  | extcall_arg_twolong (hi lo vhi vlo) :
      extcall_arg rs m hi vhi → extcall_arg rs m lo vlo →
      extcall_arg_pair rs m (.Twolong hi lo) (Val.longofwords vhi vlo)

def extcall_arguments (rs : regset) (m : Mem.mem) (sig : AST.signature)
    (args : List val) : Prop :=
  list_forall2 (extcall_arg_pair rs m) (loc_arguments sig) args

def loc_external_result (sig : AST.signature) : AST.rpair preg :=
  (AST.map_rpair preg_of (loc_result sig))

/-- Execution of the instruction at `rs#PC`. -/

inductive state : Type where
  | State (rs : regset) (m : Mem.mem)

inductive step (S : ExtSpec) (ge : genv) : state → Events.trace → state → Prop where
  | exec_step_internal (block : block) (ofs : Ptrofs) (f : function)
      (instr : instruction) (rs rs' : regset) (m m' : Mem.mem) :
      rs .PC = .Vptr block ofs →
      Globalenvs.Genv.find_funct_ptr ge block = some (.Internal f) →
      find_instr (Ptrofs.unsigned ofs) f.fn_code = some instr →
      exec_instr ge f instr rs m = .Next rs' m' →
      step S ge (.State rs m) Events.E0 (.State rs' m')
  | exec_step_builtin (block : block) (ofs : Ptrofs) (f : function)
      (ef : AST.external_function) (args : List (AST.builtin_arg preg)) (res : AST.builtin_res preg)
      (rs rs' : regset) (m m' : Mem.mem) (values : List val) (trace : Events.trace) (value : val) :
      rs .PC = .Vptr block ofs →
      Globalenvs.Genv.find_funct_ptr ge block = some (.Internal f) →
      find_instr (Ptrofs.unsigned ofs) f.fn_code = some (.Pbuiltin ef args res) →
      Events.eval_builtin_args (ge : Globalenvs.Senv.t) rs (rs preg.RSP) m args values →
      Events.external_call S ef ge values m trace value m' →
      rs' = nextinstr_nf
        (set_res res value (undef_regs ((destroyed_by_builtin ef).map preg_of) rs)) →
      step S ge (.State rs m) trace (.State rs' m')
  | exec_step_external (block : block) (ef : AST.external_function) (args : List val)
      (result : val) (rs rs' : regset) (m m' : Mem.mem) (trace : Events.trace) :
      rs .PC = .Vptr block Ptrofs.zero →
      Globalenvs.Genv.find_funct_ptr ge block = some (.External ef) →
      extcall_arguments rs m (AST.ef_sig ef) args →
      Events.external_call S ef ge args m trace result m' →
      rs' = Regset.set .PC (rs .RA)
        (set_pair (loc_external_result (AST.ef_sig ef)) result (undef_caller_save_regs rs)) →
      step S ge (.State rs m) trace (.State rs' m')

end RELSEM

/-- Execution of whole programs. -/

inductive initial_state (p : program) : state → Prop where
  -- Lean: Rocq's `let ge := … in let rs0 := … in` is unfolded (a constructor's type must end in
  -- `initial_state`).
  | initial_state_intro (m0 : Mem.mem) :
      Globalenvs.Genv.init_mem p = some m0 →
      initial_state p (.State
        (Regset.set .RSP Vnullptr
          (Regset.set .RA Vnullptr
            (Regset.set .PC (Globalenvs.Genv.symbol_address (Globalenvs.Genv.globalenv p) p.prog_main Ptrofs.zero)
              (Regset.init .Vundef)))) m0)

inductive final_state : state → I32 → Prop where
  | final_state_intro (rs : regset) (m : Mem.mem) (result : I32) :
      rs .PC = Vnullptr → rs .RAX = .Vint result →
      final_state (.State rs m) result

def semantics (S : ExtSpec) (p : program) : Smallstep.semantics :=
  Smallstep.Semantics (step S) (initial_state p) final_state (Globalenvs.Genv.globalenv p)

/-- Determinacy of the `Asm` semantics. -/

theorem extcall_arguments_determ :
    ∀ rs m sg args1 args2,
    extcall_arguments rs m sg args1 → extcall_arguments rs m sg args2 → args1 = args2 := by
  intro rs m
  have A : ∀ l v1 v2, extcall_arg rs m l v1 → extcall_arg rs m l v2 → v1 = v2 := by
    intro l v1 v2 h1 h2
    cases h1 <;> cases h2 <;> simp_all
  have B : ∀ p v1 v2, extcall_arg_pair rs m p v1 → extcall_arg_pair rs m p v2 → v1 = v2 := by
    intro p v1 v2 h1 h2
    cases h1 with
    | extcall_arg_one _ _ ha =>
        cases h2 with
        | extcall_arg_one _ _ ha' => exact A _ _ _ ha ha'
    | extcall_arg_twolong _ _ _ _ hhi hlo =>
        cases h2 with
        | extcall_arg_twolong _ _ _ _ hhi' hlo' =>
            rw [A _ _ _ hhi hhi', A _ _ _ hlo hlo']
  have C : ∀ ll vl1, list_forall2 (extcall_arg_pair rs m) ll vl1 →
      ∀ vl2, list_forall2 (extcall_arg_pair rs m) ll vl2 → vl1 = vl2 := by
    intro ll vl1 h1
    induction h1 with
    | list_forall2_nil => intro vl2 h2; cases h2; rfl
    | list_forall2_cons _ _ _ _ hhead _ ih =>
        intro vl2 h2
        cases h2 with
        | list_forall2_cons _ _ _ _ hhead' htail' =>
            congr 1
            · exact B _ _ _ hhead hhead'
            · exact ih _ htail'
  intro sg args1 args2 h1 h2
  exact C _ _ h1 _ h2

-- Lean: Rocq's `determinate (semantics p)`, under the port's hypotheses on the external-call
-- specification `S` (Rocq: the axioms `external_call_determ` and `external_call_trace_length` of
-- Events.v).
set_option maxHeartbeats 2000000 in
theorem semantics_determinate (S : ExtSpec)
    (hExternal : S.ReceptiveDeterminate) (hSingle : S.SingleEvents)
    (p : program) :
    Smallstep.determinate (semantics S p) where
  sd_determ := by
    intro st trace₁ target₁ trace₂ target₂ h₁ h₂
    change step S (Globalenvs.Genv.globalenv p) st trace₁ target₁ at h₁
    change step S (Globalenvs.Genv.globalenv p) st trace₂ target₂ at h₂
    show Events.match_traces (Globalenvs.Genv.to_senv (Globalenvs.Genv.globalenv p)) trace₁ trace₂ ∧ _
    have hExt := hExternal.determAt (Globalenvs.Genv.globalenv_to_senv_wf p)
    unfold ExternalCallDetermAt at hExt
    cases h₁ <;> cases h₂ <;> simp_all [exec_instr, MatchTraces.e0] <;>
      grind [Events.eval_builtin_args_determ, extcall_arguments_determ]
  sd_traces := by
    intro st trace st' hstep
    cases hstep with
    | exec_step_internal => simp [Events.E0]
    | exec_step_builtin =>
        exact Events.external_call_trace_length_props _ hSingle _ _ _ _ _ _ _ ‹Events.external_call S _ _ _ _ _ _ _›
    | exec_step_external =>
        exact Events.external_call_trace_length_props _ hSingle _ _ _ _ _ _ _ ‹Events.external_call S _ _ _ _ _ _ _›
  sd_initial_determ := by
    intro state₁ state₂ h₁ h₂
    cases h₁
    cases h₂
    grind
  sd_final_nostep := by
    intro st result hfinal trace st' hstep
    cases hfinal
    cases hstep <;> simp_all [Vnullptr, CompCert.Archi.ptr64]
  sd_final_determ := by
    intro st result₁ result₂ h₁ h₂
    cases h₁
    cases h₂
    simp_all

/-- Classification functions for processor registers (used in Asmgenproof). -/

def data_preg (r : preg) : Bool :=
  match r with
  | .PC => false
  | .IR _ => true
  | .FR _ => true
  | .ST0 => true
  | .CR _ => false
  | .RA => false

end CompCert.Asm

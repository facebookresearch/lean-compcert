/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.lib.Coqlib
import CompCert.lib.Maps
import CompCert.x86.Op

-- Lean port of CompCert 3.17 x86/Machregs.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Machregs

-- Rocq: From Coq Require Import String.
-- Rocq: Require Import Coqlib Decidableplus Maps.
-- Rocq: Require Import AST Integers Op.
-- (Decidableplus: stub, no namespace.)
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Integers CompCert.Op

/-! ## Machine registers -/

/-- The following type defines the machine registers that can be referenced
  as locations.  These include:
- Integer registers that can be allocated to RTL pseudo-registers.
- Floating-point registers that can be allocated to RTL pseudo-registers.
- The special `FP0` register denoting the top of the X87 float stack.

  The type `mreg` does not include special-purpose or reserved
  machine registers such as the stack pointer and the condition codes. -/
inductive mreg : Type where
  /- Allocatable integer regs -/
  | AX
  | BX
  | CX
  | DX
  | SI
  | DI
  | BP
  | R8
  | R9
  | R10
  | R11
  | R12
  | R13
  | R14
  | R15  /- only in 64-bit mode -/
  /- Allocatable float regs -/
  | X0
  | X1
  | X2
  | X3
  | X4
  | X5
  | X6
  | X7
  | X8
  | X9
  | X10
  | X11
  | X12
  | X13
  | X14
  | X15  /- only in 64-bit mode -/
  /- Special float reg -/
  | FP0
  deriving Repr, DecidableEq, BEq, Inhabited

export mreg (AX BX CX DX SI DI BP R8 R9 R10 R11 R12 R13 R14 R15 X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 FP0)

abbrev mreg_eq : (r1 r2 : mreg) → Decidable (r1 = r2) := inferInstance
-- Rocq: Global Opaque mreg_eq.

def all_mregs : List mreg :=
     AX :: BX :: CX :: DX :: SI :: DI :: BP
  :: R8 :: R9 :: R10 :: R11 :: R12 :: R13 :: R14 :: R15
  :: X0 :: X1 :: X2 :: X3 :: X4 :: X5 :: X6 :: X7
  :: X8 :: X9 :: X10 :: X11 :: X12 :: X13 :: X14 :: X15
  :: FP0 :: []

theorem all_mregs_complete :
    ∀ (r : mreg), r ∈ all_mregs := by
  intro r; cases r <;> simp [all_mregs]

instance Decidable_eq_mreg : ∀ (x y : mreg), Decidable (x = y) := mreg_eq

-- Lean: Decidableplus.v (a stub) has the class `Finite` with fields `Finite_elements` and
-- `Finite_elements_spec`; its instance for `mreg` is the subtype pair.
def Finite_mreg : { l : List mreg // ∀ x, x ∈ l } :=
  ⟨all_mregs, all_mregs_complete⟩

def mreg_type (r : mreg) : AST.typ :=
  match r with
  | AX | BX | CX | DX | SI | DI | BP => if Archi.ptr64 then .Tany64 else .Tany32
  | R8 | R9 | R10 | R11 | R12 | R13 | R14 | R15 => .Tany64
  | X0 | X1 | X2 | X3 | X4 | X5 | X6 | X7 => .Tany64
  | X8 | X9 | X10 | X11 | X12 | X13 | X14 | X15 => .Tany64
  | FP0 => .Tany64

-- Rocq: Local Open Scope positive_scope.

namespace IndexedMreg
  abbrev t := mreg
  abbrev eq := mreg_eq
  def index (r : mreg) : positive :=
    match r with
    | AX => 1 | BX => 2 | CX => 3 | DX => 4 | SI => 5 | DI => 6 | BP => 7
    | R8 => 8 | R9 => 9 | R10 => 10 | R11 => 11 | R12 => 12 | R13 => 13 | R14 => 14 | R15 => 15
    | X0 => 16 | X1 => 17 | X2 => 18 | X3 => 19 | X4 => 20 | X5 => 21 | X6 => 22 | X7 => 23
    | X8 => 24 | X9 => 25 | X10 => 26 | X11 => 27 | X12 => 28 | X13 => 29 | X14 => 30 | X15 => 31
    | FP0 => 32
  theorem index_inj :
      ∀ r1 r2, index r1 = index r2 → r1 = r2 := by
    intro r1 r2 h
    cases r1 <;> cases r2 <;> simp [index] at h ⊢
  /-- Lean: Rocq's index is a `positive`. -/
  private theorem index_pos : ∀ (r : mreg), 0 < index r := by
    intro r; cases r <;> decide
  /-- Lean: `IndexedMreg` as an `INDEXED_TYPE` (Rocq: `Module IndexedMreg <: INDEXED_TYPE`). -/
  def instINDEXED_TYPE : INDEXED_TYPE := ⟨t, index, index_inj, eq, index_pos⟩
end IndexedMreg

def is_stack_reg (r : mreg) : Bool :=
  match r with | FP0 => true | _ => false

/-! ## Names of registers -/

-- Rocq: Local Open Scope string_scope.

def register_names : List (String × mreg) :=
  ("RAX", AX) :: ("RBX", BX) :: ("RCX", CX) :: ("RDX", DX) ::
  ("RSI", SI) :: ("RDI", DI) :: ("RBP", BP) ::
  ("EAX", AX) :: ("EBX", BX) :: ("ECX", CX) :: ("EDX", DX) ::
  ("ESI", SI) :: ("EDI", DI) :: ("EBP", BP) ::
  ("R8", R8) :: ("R9", R9) :: ("R10", R10) :: ("R11", R11) ::
  ("R12", R12) :: ("R13", R13) :: ("R14", R14) :: ("R15", R15) ::
  ("XMM0", X0) :: ("XMM1", X1) :: ("XMM2", X2) :: ("XMM3", X3) ::
  ("XMM4", X4) :: ("XMM5", X5) :: ("XMM6", X6) :: ("XMM7", X7) ::
  ("XMM8", X8) :: ("XMM9", X9) :: ("XMM10", X10) :: ("XMM11", X11) ::
  ("XMM12", X12) :: ("XMM13", X13) :: ("XMM14", X14) :: ("XMM15", X15) ::
  ("ST0", FP0) :: []

def register_by_name (s : String) : Option mreg :=
  let rec assoc (l : List (String × mreg)) : Option mreg :=
    match l with
    | [] => none
    | (s1, r1) :: l' => if s = s1 then some r1 else assoc l'
  assoc register_names

/-! ## Destroyed registers, preferred registers -/

def destroyed_by_op (op : operation) : List mreg :=
  match op with
  | .Ocast8signed | .Ocast8unsigned => AX :: []
  | .Omulhs => AX :: DX :: []
  | .Omulhu => AX :: DX :: []
  | .Odiv => AX :: DX :: []
  | .Odivu => AX :: DX :: []
  | .Omod => AX :: DX :: []
  | .Omodu => AX :: DX :: []
  | .Oshrximm _ => CX :: []
  | .Omullhs => AX :: DX :: []
  | .Omullhu => AX :: DX :: []
  | .Odivl => AX :: DX :: []
  | .Odivlu => AX :: DX :: []
  | .Omodl => AX :: DX :: []
  | .Omodlu => AX :: DX :: []
  | .Oshrxlimm _ => DX :: []
  | .Ocmp _ => AX :: CX :: []
  | _ => []

def destroyed_by_load (_chunk : AST.memory_chunk) (_addr : addressing) : List mreg :=
  []

def destroyed_by_store (chunk : AST.memory_chunk) (_addr : addressing) : List mreg :=
  match chunk with
  | .Mbool | .Mint8signed | .Mint8unsigned => if Archi.ptr64 then [] else AX :: CX :: []
  | _ => []

def destroyed_by_cond (_cond : condition) : List mreg :=
  []

def destroyed_by_jumptable : List mreg :=
  AX :: DX :: []

def destroyed_by_clobber (cl : List String) : List mreg :=
  match cl with
  | [] => []
  | c1 :: cl =>
      match register_by_name c1 with
      | some r => r :: destroyed_by_clobber cl
      | none   => destroyed_by_clobber cl

def destroyed_by_builtin (ef : AST.external_function) : List mreg :=
  match ef with
  | .EF_memcpy sz _al =>
      if sz ≤ 32 then CX :: X7 :: [] else CX :: SI :: DI :: []
  -- Lean: Rocq's nested or-pattern `EF_vstore (Mint8unsigned|Mint8signed)` as two patterns.
  | .EF_vstore .Mint8unsigned | .EF_vstore .Mint8signed =>
      if Archi.ptr64 then [] else AX :: CX :: []
  | .EF_builtin name _sg =>
      if name = "__builtin_va_start" then AX :: []
      else if decide (name = "__builtin_write16_reversed")
           || decide (name = "__builtin_write32_reversed")
      then CX :: DX :: []
      else []
  | .EF_inline_asm _txt _sg clob => destroyed_by_clobber clob
  | _ => []

def destroyed_at_function_entry : List mreg :=
  /- must include `destroyed_by_setstack ty` -/
  AX :: FP0 :: []

def destroyed_by_setstack (ty : AST.typ) : List mreg :=
  match ty with
  | .Tfloat | .Tsingle => FP0 :: []
  | _ => []

def destroyed_at_indirect_call : List mreg :=
  AX :: []

def temp_for_parent_frame : mreg :=
  AX

def mregs_for_operation (op : operation) : List (Option mreg) × Option mreg :=
  match op with
  | .Omulhs => (some AX :: none :: [], some DX)
  | .Omulhu => (some AX :: none :: [], some DX)
  | .Odiv => (some AX :: some CX :: [], some AX)
  | .Odivu => (some AX :: some CX :: [], some AX)
  | .Omod => (some AX :: some CX :: [], some DX)
  | .Omodu => (some AX :: some CX :: [], some DX)
  | .Oshl => (none :: some CX :: [], none)
  | .Oshr => (none :: some CX :: [], none)
  | .Oshru => (none :: some CX :: [], none)
  | .Oshrximm _ => (some AX :: [], some AX)
  | .Omullhs => (some AX :: none :: [], some DX)
  | .Omullhu => (some AX :: none :: [], some DX)
  | .Odivl => (some AX :: some CX :: [], some AX)
  | .Odivlu => (some AX :: some CX :: [], some AX)
  | .Omodl => (some AX :: some CX :: [], some DX)
  | .Omodlu => (some AX :: some CX :: [], some DX)
  | .Oshll => (none :: some CX :: [], none)
  | .Oshrl => (none :: some CX :: [], none)
  | .Oshrlu => (none :: some CX :: [], none)
  | .Oshrxlimm _ => (some AX :: [], some AX)
  | _ => ([], none)

def mregs_for_builtin (ef : AST.external_function) : List (Option mreg) × List (Option mreg) :=
  match ef with
  | .EF_memcpy sz _al =>
     if sz ≤ 32 then (some AX :: some DX :: [], []) else (some DI :: some SI :: [], [])
  | .EF_builtin name _sg =>
     if name = "__builtin_negl" then
       (some DX :: some AX :: [], some DX :: some AX :: [])
     else if decide (name = "__builtin_addl")
          || decide (name = "__builtin_subl") then
       (some DX :: some AX :: some CX :: some BX :: [], some DX :: some AX :: [])
     else if name = "__builtin_mull" then
       (some AX :: some DX :: [], some DX :: some AX :: [])
     else if name = "__builtin_va_start" then
       (some DX :: [], [])
     else if (!Archi.ptr64) && decide (name = "__builtin_bswap64") then
       (some AX :: some DX :: [], some DX :: some AX :: [])
     else
       ([], [])
  | _ => ([], [])

-- Rocq: Global Opaque
--     destroyed_by_op destroyed_by_load destroyed_by_store
--     destroyed_by_cond destroyed_by_jumptable destroyed_by_builtin
--     destroyed_by_setstack destroyed_at_function_entry temp_for_parent_frame
--     mregs_for_operation mregs_for_builtin.

/-- Two-address operations.  Return `true` if the first argument and
  the result must be in the same location *and* are unconstrained
  by `mregs_for_operation`. -/
def two_address_op (op : operation) : Bool :=
  match op with
  | .Omove => false
  | .Ointconst _ => false
  | .Olongconst _ => false
  | .Ofloatconst _ => false
  | .Osingleconst _ => false
  | .Oindirectsymbol _ => false
  | .Ocast8signed => false
  | .Ocast8unsigned => false
  | .Ocast16signed => false
  | .Ocast16unsigned => false
  | .Oneg => true
  | .Osub => true
  | .Omul => true
  | .Omulimm _ => true
  | .Omulhs => false
  | .Omulhu => false
  | .Odiv => false
  | .Odivu => false
  | .Omod => false
  | .Omodu => false
  | .Oand => true
  | .Oandimm _ => true
  | .Oor => true
  | .Oorimm _ => true
  | .Oxor => true
  | .Oxorimm _ => true
  | .Onot => true
  | .Oshl => true
  | .Oshlimm _ => true
  | .Oshr => true
  | .Oshrimm _ => true
  | .Oshrximm _ => false
  | .Oshru => true
  | .Oshruimm _ => true
  | .Ororimm _ => true
  | .Oshldimm _ => true
  | .Olea _ => false
  | .Omakelong => true
  | .Olowlong => true
  | .Ohighlong => true
  | .Ocast32signed => false
  | .Ocast32unsigned => false
  | .Onegl => true
  | .Oaddlimm _ => true
  | .Osubl => true
  | .Omull => true
  | .Omullimm _ => true
  | .Omullhs => false
  | .Omullhu => false
  | .Odivl => false
  | .Odivlu => false
  | .Omodl => false
  | .Omodlu => false
  | .Oandl => true
  | .Oandlimm _ => true
  | .Oorl => true
  | .Oorlimm _ => true
  | .Oxorl => true
  | .Oxorlimm _ => true
  | .Onotl => true
  | .Oshll => true
  | .Oshllimm _ => true
  | .Oshrl => true
  | .Oshrlimm _ => true
  | .Oshrxlimm _ => false
  | .Oshrlu => true
  | .Oshrluimm _ => true
  | .Ororlimm _ => true
  | .Oleal _ => false
  | .Onegf => true
  | .Oabsf => true
  | .Oaddf => true
  | .Osubf => true
  | .Omulf => true
  | .Odivf => true
  | .Omaxf => true
  | .Ominf => true
  | .Onegfs => true
  | .Oabsfs => true
  | .Oaddfs => true
  | .Osubfs => true
  | .Omulfs => true
  | .Odivfs => true
  | .Osingleoffloat => false
  | .Ofloatofsingle => false
  | .Ointoffloat => false
  | .Ofloatofint => false
  | .Ointofsingle => false
  | .Osingleofint => false
  | .Olongoffloat => false
  | .Ofloatoflong => false
  | .Olongofsingle => false
  | .Osingleoflong => false
  | .Ocmp _ => false
  | .Osel _ _ => true

/- Constraints on constant propagation for builtins -/

def builtin_constraints (ef : AST.external_function) :
                                       List AST.builtin_arg_constraint :=
  match ef with
  | .EF_vload _ => .OK_addressing :: []
  | .EF_vstore _ => .OK_addressing :: .OK_default :: []
  | .EF_memcpy _ _ => .OK_addrstack :: .OK_addrstack :: []
  | .EF_annot _kind _txt targs => targs.map (fun _ => .OK_all)
  | .EF_debug _kind _txt targs => targs.map (fun _ => .OK_all)
  | _ => []

end CompCert.Machregs


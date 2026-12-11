/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-                Xavier Leroy, INRIA Paris                            -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.lib.Coqlib
import CompCert.x86.Machregs
import CompCert.backend.Locations

-- Lean port of CompCert 3.17 x86/Conventions1.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Conventions1

/-! Function calling conventions and other conventions regarding the use of
    machine registers and stack slots. -/

-- Rocq: Require Import Coqlib Decidableplus.
-- Rocq: Require Import AST Machregs Locations.
-- (Decidableplus: stub, no namespace.)
open CompCert.Coqlib CompCert.AST CompCert.Machregs CompCert.Locations

/-! # Classification of machine registers -/

/-! Machine registers (type `mreg` in module `Locations`) are divided in
  the following groups:
- Callee-save registers, whose value is preserved across a function call.
- Caller-save registers that can be modified during a function call.

  We follow the x86-32 and x86-64 application binary interfaces (ABI)
  in our choice of callee- and caller-save registers.
-/

def is_callee_save (r : mreg) : Bool :=
  match r with
  | AX | CX | DX => false
  | BX | BP => true
  | SI | DI => !Archi.ptr64 || Archi.win64 /- callee-save in ELF 64 bits -/
  | R8 | R9 | R10 | R11 => false
  | R12 | R13 | R14 | R15 => true
  | X0 | X1 | X2 | X3 | X4 | X5 | X6 | X7 => false
  | X8 | X9 | X10 | X11 | X12 | X13 | X14 | X15 => Archi.win64
  | FP0 => false

def int_caller_save_regs : List mreg :=
  if Archi.ptr64
  then if Archi.win64
       then AX :: CX :: DX :: R8 :: R9 :: R10 :: R11 :: []
       else AX :: CX :: DX :: SI :: DI :: R8 :: R9 :: R10 :: R11 :: []
  else AX :: CX :: DX :: []

def float_caller_save_regs : List mreg :=
  if Archi.ptr64
  then if Archi.win64
       then X0 :: X1 :: X2 :: X3 :: X4 :: X5 :: []
       else X0 :: X1 :: X2 :: X3 :: X4 :: X5 :: X6 :: X7 ::
            X8 :: X9 :: X10 :: X11 :: X12 :: X13 :: X14 :: X15 :: []
  else X0 :: X1 :: X2 :: X3 :: X4 :: X5 :: X6 :: X7 :: []

def int_callee_save_regs : List mreg :=
  if Archi.ptr64
  then if Archi.win64
       then BX :: SI :: DI :: BP :: R12 :: R13 :: R14 :: R15 :: []
       else BX :: BP :: R12 :: R13 :: R14 :: R15 :: []
  else BX :: SI :: DI :: BP :: []

def float_callee_save_regs : List mreg :=
  if Archi.ptr64 && Archi.win64
  then X6 :: X7 :: X8 :: X9 :: X10 :: X11 :: X12 :: X13 :: X14 :: X15 :: []
  else []

def destroyed_at_call : List mreg :=
  List.filter (fun r => !(is_callee_save r)) all_mregs

def is_float_reg (r : mreg) : Bool :=
  match r with
  | AX | BX | CX | DX | SI | DI | BP
  | R8 | R9 | R10 | R11 | R12 | R13 | R14 | R15 => false
  | X0 | X1 | X2 | X3 | X4 | X5 | X6 | X7
  | X8 | X9 | X10 | X11 | X12 | X13 | X14 | X15 | FP0 => true

def dummy_int_reg : mreg := AX     /- Used in `Regalloc`. -/
def dummy_float_reg : mreg := X0   /- Used in `Regalloc`. -/

def callee_save_type : mreg → AST.typ := mreg_type

/-- How to use registers for register allocation.
    We favor the use of caller-save registers, using callee-save registers
    only when no caller-save is available. -/
structure alloc_regs where
  mk_alloc_regs ::
  preferred_int_regs : List mreg
  remaining_int_regs : List mreg
  preferred_float_regs : List mreg
  remaining_float_regs : List mreg
  deriving Repr, DecidableEq

def allocatable_registers (_ : Unit) : alloc_regs :=
  { preferred_int_regs := int_caller_save_regs
    remaining_int_regs := int_callee_save_regs
    preferred_float_regs := float_caller_save_regs
    remaining_float_regs := float_callee_save_regs }

/-! # Function calling conventions -/

/-! The functions in this section determine the locations (machine registers
  and stack slots) used to communicate arguments and results between the
  caller and the callee during function calls.  These locations are functions
  of the signature of the function and of the call instruction.
  Agreement between the caller and the callee on the locations to use
  is guaranteed by our dynamic semantics for Cminor and RTL, which demand
  that the signature of the call instruction is identical to that of the
  called function.

  Calling conventions are largely arbitrary: they must respect the properties
  proved in this section (such as no overlapping between the locations
  of function arguments), but this leaves much liberty in choosing actual
  locations.  To ensure binary interoperability of code generated by our
  compiler with libraries compiled by another compiler, we
  implement the standard x86-32 and x86-64 conventions.
-/

/-! ## Location of function result -/

/-- In 32 bit mode, the result value of a function is passed back to the
  caller in registers `AX` or `DX:AX` or `FP0`, depending on the type
  of the returned value.  We treat a function without result as a
  function with one integer result. -/
def loc_result_32 (s : AST.signature) : AST.rpair mreg :=
  match (AST.proj_sig_res s) with
  | .Tint | .Tany32 => .One AX
  | .Tfloat | .Tsingle => .One FP0
  | .Tany64 => .One X0
  | .Tlong => .Twolong DX AX

/-- In 64 bit mode, he result value of a function is passed back to
  the caller in registers `AX` or `X0`. -/
def loc_result_64 (s : AST.signature) : AST.rpair mreg :=
  match (AST.proj_sig_res s) with
  | .Tint | .Tlong | .Tany32 | .Tany64 => .One AX
  | .Tfloat | .Tsingle => .One X0

-- Lean: eta-expanded (Rocq: `if Archi.ptr64 then loc_result_64 else loc_result_32`), the form the
-- downstream proofs unfold (EXCEPTIONS.md, BODY).
def loc_result (s : AST.signature) : AST.rpair mreg :=
  if Archi.ptr64 then loc_result_64 s else loc_result_32 s

-- Lean: a copy of AST's `subtype` (backend/Lineartyping proves them equal: `typSubtype_eq`).
def typSubtype : AST.typ → AST.typ → Bool
  | .Tint, .Tint | .Tlong, .Tlong | .Tfloat, .Tfloat | .Tsingle, .Tsingle => true
  | .Tint, .Tany32 | .Tsingle, .Tany32 | .Tany32, .Tany32 => true
  | _, .Tany64 => true
  | _, _ => false

/-- The result registers have types compatible with that given in the signature. -/
theorem loc_result_type :
    ∀ sig,
    typSubtype (AST.proj_sig_res sig) (AST.typ_rpair mreg_type (loc_result sig)) = true := by
  intro sig
  cases hty : (AST.proj_sig_res sig) <;> simp [loc_result, loc_result_64, hty,
    Archi.ptr64, typSubtype, AST.typ_rpair, mreg_type]

/-- The result locations are caller-save registers -/
theorem loc_result_caller_save :
    ∀ (s : AST.signature),
    (AST.forall_rpair (fun r => is_callee_save r = false) (loc_result s)) := by
  intro s
  cases hty : (AST.proj_sig_res s) <;> simp [loc_result, loc_result_64, hty,
    Archi.ptr64, Archi.win64, AST.forall_rpair, is_callee_save]

/-- If the result is in a pair of registers, those registers are distinct and have type `Tint` at least. -/
theorem loc_result_pair :
    ∀ sg,
    match loc_result sg with
    | .One _ => True
    | .Twolong r1 r2 =>
         r1 ≠ r2 ∧ (AST.proj_sig_res sg) = .Tlong
      ∧ typSubtype .Tint (mreg_type r1) = true ∧ typSubtype .Tint (mreg_type r2) = true
      ∧ Archi.ptr64 = false := by
  intro sg
  cases hty : (AST.proj_sig_res sg) <;> simp [loc_result, loc_result_64, hty, Archi.ptr64]

/-- The location of the result depends only on the result part of the signature -/
theorem loc_result_exten :
    ∀ s1 s2, s1.sig_res = s2.sig_res → loc_result s1 = loc_result s2 := by
  intro s1 s2 h
  cases s1 with
  | mksignature leftArgs leftRes leftCc =>
      cases s2 with
      | mksignature rightArgs rightRes rightCc =>
          change leftRes = rightRes at h
          subst rightRes
          rfl

/-! ## Location of function arguments -/

/-- In the x86-32 ABI, all arguments are passed on stack. (Snif.) -/
def loc_arguments_32
    (tyl : List AST.typ) (ofs : Int) : List (AST.rpair Locations.loc) :=
  match tyl with
  | [] => []
  | ty :: tys =>
      (match ty with
       | .Tlong => .Twolong (.S .Outgoing (ofs + 1) .Tint) (.S .Outgoing ofs .Tint)
       | _     => .One (.S .Outgoing ofs ty))
      :: loc_arguments_32 tys (ofs + Locations.typesize ty)

/-! In the x86-64 ELF ABI:
- The first 6 integer arguments are passed in registers `DI`, `SI`, `DX`, `CX`, `R8`, `R9`.
- The first 8 floating-point arguments are passed in registers `X0` to `X7`.
- Extra arguments are passed on the stack, in `Outgoing` slots.
  Consecutive stack slots are separated by 8 bytes, even if only 4 bytes
  of data is used in a slot.
-/

def int_param_regs_elf64 : List mreg := DI :: SI :: DX :: CX :: R8 :: R9 :: []
def float_param_regs_elf64 : List mreg := X0 :: X1 :: X2 :: X3 :: X4 :: X5 :: X6 :: X7 :: []

def loc_arguments_elf64
    (tyl : List AST.typ) (ir fr ofs : Int) : List (AST.rpair Locations.loc) :=
  match tyl with
  | [] => []
  | ty :: tys =>
      match ty with
      | .Tint | .Tlong | .Tany32 | .Tany64 =>
          match list_nth_z int_param_regs_elf64 ir with
          | none =>
              .One (.S .Outgoing ofs ty) :: loc_arguments_elf64 tys ir fr (ofs + 2)
          | some ireg =>
              .One (.R ireg) :: loc_arguments_elf64 tys (ir + 1) fr ofs
      | .Tfloat | .Tsingle =>
          match list_nth_z float_param_regs_elf64 fr with
          | none =>
              .One (.S .Outgoing ofs ty) :: loc_arguments_elf64 tys ir fr (ofs + 2)
          | some freg =>
              .One (.R freg) :: loc_arguments_elf64 tys ir (fr + 1) ofs

/-! In the x86-64 Win64 ABI:
- The first 4 arguments are passed in registers `RCX`, `RDX`, `R8`, and `R9`
  (for integer arguments) and `X0` to `X3` (for floating-point arguments).
  Each argument "burns" both an integer register and a FP integer.
- The first 8 floating-point arguments are passed in registers `X0` to `X7`.
- Extra arguments are passed on the stack, in `Outgoing` slots.
  Consecutive stack slots are separated by 8 bytes, even if only 4 bytes
  of data is used in a slot.
- Four 8-byte words are always reserved at the bottom of the outgoing area
  so that the callee can use them to save the registers containing the
  first four arguments.  This is handled in the Stacking phase.
-/

def int_param_regs_win64 : List mreg := CX :: DX :: R8 :: R9 :: []
def float_param_regs_win64 : List mreg := X0 :: X1 :: X2 :: X3 :: []

def loc_arguments_win64
    (tyl : List AST.typ) (r ofs : Int) : List (AST.rpair Locations.loc) :=
  match tyl with
  | [] => []
  | ty :: tys =>
      match ty with
      | .Tint | .Tlong | .Tany32 | .Tany64 =>
          match list_nth_z int_param_regs_win64 r with
          | none =>
              .One (.S .Outgoing ofs ty) :: loc_arguments_win64 tys r (ofs + 2)
          | some ireg =>
              .One (.R ireg) :: loc_arguments_win64 tys (r + 1) ofs
      | .Tfloat | .Tsingle =>
          match list_nth_z float_param_regs_win64 r with
          | none =>
              .One (.S .Outgoing ofs ty) :: loc_arguments_win64 tys r (ofs + 2)
          | some freg =>
              .One (.R freg) :: loc_arguments_win64 tys (r + 1) ofs

/-- `loc_arguments s` returns the list of locations where to store arguments
  when calling a function with signature `s`.  -/
def loc_arguments (s : AST.signature) : List (AST.rpair Locations.loc) :=
  if Archi.ptr64
  then if Archi.win64
       then loc_arguments_win64 (AST.proj_sig_args s) 0 0
       else loc_arguments_elf64 (AST.proj_sig_args s) 0 0 0
  else loc_arguments_32 (AST.proj_sig_args s) 0

/-- Argument locations are either caller-save registers or `Outgoing`
  stack slots at nonnegative offsets. -/
def loc_argument_acceptable (l : Locations.loc) : Prop :=
  match l with
  | .R r => is_callee_save r = false
  | .S .Outgoing ofs ty => ofs ≥ 0 ∧ (Locations.typealign ty ∣ ofs)
  | _ => False

def loc_argument_32_charact (ofs : Int) (l : Locations.loc) : Prop :=
  match l with
  | .S .Outgoing ofs' ty => ofs' ≥ ofs ∧ Locations.typealign ty = 1
  | _ => False

def loc_argument_elf64_charact (ofs : Int) (l : Locations.loc) : Prop :=
  match l with
  | .R r => r ∈ int_param_regs_elf64 ∨ r ∈ float_param_regs_elf64
  | .S .Outgoing ofs' _ty => ofs' ≥ ofs ∧ (2 ∣ ofs')
  | _ => False

def loc_argument_win64_charact (ofs : Int) (l : Locations.loc) : Prop :=
  match l with
  | .R r => r ∈ int_param_regs_win64 ∨ r ∈ float_param_regs_win64
  | .S .Outgoing ofs' _ty => ofs' ≥ ofs ∧ (2 ∣ ofs')
  | _ => False

-- Lean: Rocq's local assertion `X` of the three remarks below.
private theorem charact32_mono :
    ∀ ofs1 ofs2 l, loc_argument_32_charact ofs2 l → ofs1 ≤ ofs2 → loc_argument_32_charact ofs1 l := by
  intro ofs1 ofs2 l h hle
  match l, h with
  | .S .Outgoing _ _, ⟨h1, h2⟩ => exact ⟨by omega, h2⟩

theorem loc_arguments_32_charact :
    ∀ tyl ofs p,
    p ∈ loc_arguments_32 tyl ofs → (AST.forall_rpair (loc_argument_32_charact ofs) p) := by
  intro tyl
  induction tyl with
  | nil => intro ofs p h; simp [loc_arguments_32] at h
  | cons ty tyl ih =>
    intro ofs p h
    simp only [loc_arguments_32, List.mem_cons] at h
    rcases h with h | h
    · subst p
      cases ty <;> simp [AST.forall_rpair, loc_argument_32_charact, Locations.typealign] <;> omega
    · have hrec := ih _ p h
      have hpos := Locations.typesize_pos ty
      cases p with
      | One l => exact charact32_mono _ _ _ hrec (by omega)
      | Twolong l1 l2 =>
        exact ⟨charact32_mono _ _ _ hrec.1 (by omega), charact32_mono _ _ _ hrec.2 (by omega)⟩

-- Lean: Rocq's local assertion `Y` of the remark below.
private theorem charact_elf64_mono :
    ∀ (ofs1 ofs2 : Int) (p : AST.rpair Locations.loc), (AST.forall_rpair (loc_argument_elf64_charact ofs2) p) → ofs1 ≤ ofs2 →
      (AST.forall_rpair (loc_argument_elf64_charact ofs1) p) := by
  have X : ∀ ofs1 ofs2 l, loc_argument_elf64_charact ofs2 l → ofs1 ≤ ofs2 →
      loc_argument_elf64_charact ofs1 l := by
    intro ofs1 ofs2 l h hle
    match l, h with
    | .R _, h => exact h
    | .S .Outgoing _ _, ⟨h1, h2⟩ => exact ⟨by omega, h2⟩
  intro ofs1 ofs2 p h hle
  cases p with
  | One l => exact X _ _ _ h hle
  | Twolong l1 l2 => exact ⟨X _ _ _ h.1 hle, X _ _ _ h.2 hle⟩

-- Lean: Rocq's local assertion `Z` of the remarks below.
private theorem divide_add_two : ∀ (ofs : Int), (2 ∣ ofs) → (2 ∣ ofs + 2) := by
  intro ofs ⟨k, hk⟩; exact ⟨k + 1, by omega⟩

theorem loc_arguments_elf64_charact :
    ∀ tyl ir fr ofs p,
    p ∈ loc_arguments_elf64 tyl ir fr ofs → (2 ∣ ofs) →
      (AST.forall_rpair (loc_argument_elf64_charact ofs) p) := by
  intro tyl
  induction tyl with
  | nil => intro ir fr ofs p h; simp [loc_arguments_elf64] at h
  | cons ty tyl ih =>
    intro ir fr ofs p h hofs
    have A : ∀ ty, p ∈
        (match list_nth_z int_param_regs_elf64 ir with
        | none => AST.One (Locations.loc.S .Outgoing ofs ty) :: loc_arguments_elf64 tyl ir fr (ofs + 2)
        | some ireg => AST.One (Locations.loc.R ireg) :: loc_arguments_elf64 tyl (ir + 1) fr ofs) →
        (AST.forall_rpair (loc_argument_elf64_charact ofs) p) := by
      intro ty h
      cases E : list_nth_z int_param_regs_elf64 ir with
      | none =>
        rw [E] at h
        rcases List.mem_cons.mp h with h | h
        · subst p; exact ⟨Int.le_refl _, hofs⟩
        · exact charact_elf64_mono _ _ _ (ih _ _ _ _ h (divide_add_two _ hofs)) (by omega)
      | some r =>
        rw [E] at h
        rcases List.mem_cons.mp h with h | h
        · subst p; exact Or.inl (list_nth_z_in _ _ _ E)
        · exact ih _ _ _ _ h hofs
    have B : ∀ ty, p ∈
        (match list_nth_z float_param_regs_elf64 fr with
        | none => AST.One (Locations.loc.S .Outgoing ofs ty) :: loc_arguments_elf64 tyl ir fr (ofs + 2)
        | some freg => AST.One (Locations.loc.R freg) :: loc_arguments_elf64 tyl ir (fr + 1) ofs) →
        (AST.forall_rpair (loc_argument_elf64_charact ofs) p) := by
      intro ty h
      cases E : list_nth_z float_param_regs_elf64 fr with
      | none =>
        rw [E] at h
        rcases List.mem_cons.mp h with h | h
        · subst p; exact ⟨Int.le_refl _, hofs⟩
        · exact charact_elf64_mono _ _ _ (ih _ _ _ _ h (divide_add_two _ hofs)) (by omega)
      | some r =>
        rw [E] at h
        rcases List.mem_cons.mp h with h | h
        · subst p; exact Or.inr (list_nth_z_in _ _ _ E)
        · exact ih _ _ _ _ h hofs
    cases ty
    · exact A .Tint h
    · exact B .Tfloat h
    · exact A .Tlong h
    · exact B .Tsingle h
    · exact A .Tany32 h
    · exact A .Tany64 h

-- Lean: Rocq's local assertion `Y` of the remark below.
private theorem charact_win64_mono :
    ∀ (ofs1 ofs2 : Int) (p : AST.rpair Locations.loc), (AST.forall_rpair (loc_argument_win64_charact ofs2) p) → ofs1 ≤ ofs2 →
      (AST.forall_rpair (loc_argument_win64_charact ofs1) p) := by
  have X : ∀ ofs1 ofs2 l, loc_argument_win64_charact ofs2 l → ofs1 ≤ ofs2 →
      loc_argument_win64_charact ofs1 l := by
    intro ofs1 ofs2 l h hle
    match l, h with
    | .R _, h => exact h
    | .S .Outgoing _ _, ⟨h1, h2⟩ => exact ⟨by omega, h2⟩
  intro ofs1 ofs2 p h hle
  cases p with
  | One l => exact X _ _ _ h hle
  | Twolong l1 l2 => exact ⟨X _ _ _ h.1 hle, X _ _ _ h.2 hle⟩

theorem loc_arguments_win64_charact :
    ∀ tyl r ofs p,
    p ∈ loc_arguments_win64 tyl r ofs → (2 ∣ ofs) →
      (AST.forall_rpair (loc_argument_win64_charact ofs) p) := by
  intro tyl
  induction tyl with
  | nil => intro r ofs p h; simp [loc_arguments_win64] at h
  | cons ty tyl ih =>
    intro r ofs p h hofs
    have A : ∀ ty, p ∈
        (match list_nth_z int_param_regs_win64 r with
        | none => AST.One (Locations.loc.S .Outgoing ofs ty) :: loc_arguments_win64 tyl r (ofs + 2)
        | some ireg => AST.One (Locations.loc.R ireg) :: loc_arguments_win64 tyl (r + 1) ofs) →
        (AST.forall_rpair (loc_argument_win64_charact ofs) p) := by
      intro ty h
      cases E : list_nth_z int_param_regs_win64 r with
      | none =>
        rw [E] at h
        rcases List.mem_cons.mp h with h | h
        · subst p; exact ⟨Int.le_refl _, hofs⟩
        · exact charact_win64_mono _ _ _ (ih _ _ _ h (divide_add_two _ hofs)) (by omega)
      | some r' =>
        rw [E] at h
        rcases List.mem_cons.mp h with h | h
        · subst p; exact Or.inl (list_nth_z_in _ _ _ E)
        · exact ih _ _ _ h hofs
    have B : ∀ ty, p ∈
        (match list_nth_z float_param_regs_win64 r with
        | none => AST.One (Locations.loc.S .Outgoing ofs ty) :: loc_arguments_win64 tyl r (ofs + 2)
        | some freg => AST.One (Locations.loc.R freg) :: loc_arguments_win64 tyl (r + 1) ofs) →
        (AST.forall_rpair (loc_argument_win64_charact ofs) p) := by
      intro ty h
      cases E : list_nth_z float_param_regs_win64 r with
      | none =>
        rw [E] at h
        rcases List.mem_cons.mp h with h | h
        · subst p; exact ⟨Int.le_refl _, hofs⟩
        · exact charact_win64_mono _ _ _ (ih _ _ _ h (divide_add_two _ hofs)) (by omega)
      | some r' =>
        rw [E] at h
        rcases List.mem_cons.mp h with h | h
        · subst p; exact Or.inr (list_nth_z_in _ _ _ E)
        · exact ih _ _ _ h hofs
    cases ty
    · exact A .Tint h
    · exact B .Tfloat h
    · exact A .Tlong h
    · exact B .Tsingle h
    · exact A .Tany32 h
    · exact A .Tany64 h

theorem loc_arguments_acceptable :
    ∀ (s : AST.signature) (p : AST.rpair Locations.loc),
    p ∈ loc_arguments s → (AST.forall_rpair loc_argument_acceptable p) := by
  intro s p h
  -- Lean: `Archi.ptr64 = true`, `Archi.win64 = false`: only Rocq's "ELF 64 bits" case remains.
  simp only [loc_arguments, Archi.ptr64, Archi.win64, if_true] at h
  have A : ∀ r, r ∈ int_param_regs_elf64 → is_callee_save r = false := by
    intro r hr; cases r <;> simp [int_param_regs_elf64, is_callee_save, Archi.ptr64, Archi.win64] at hr ⊢
  have B : ∀ r, r ∈ float_param_regs_elf64 → is_callee_save r = false := by
    intro r hr; cases r <;> simp [float_param_regs_elf64, is_callee_save, Archi.win64] at hr ⊢
  have X : ∀ l, loc_argument_elf64_charact 0 l → loc_argument_acceptable l := by
    intro l hl
    match l, hl with
    | .R r, .inl C => exact A r C
    | .R r, .inr C => exact B r C
    | .S .Outgoing ofs ty, ⟨C, D⟩ =>
      refine ⟨C, ?_⟩
      cases ty <;> simp [Locations.typealign, D]
  have := loc_arguments_elf64_charact _ _ _ _ p h ⟨0, rfl⟩
  cases p with
  | One l => exact X _ this
  | Twolong l1 l2 => exact ⟨X _ this.1, X _ this.2⟩

-- Rocq: Global Hint Resolve loc_arguments_acceptable: locs.

theorem loc_arguments_main :
    loc_arguments AST.signature_main = [] := by
  simp [loc_arguments, AST.signature_main, AST.signature.mk', AST.proj_sig_args,
    Archi.ptr64, Archi.win64, loc_arguments_elf64]

/-! ## Normalization of function results and parameters -/

/-- In the x86 ABI, a return value of type "char" is returned in
    register AL, leaving the top 24 bits of EAX unspecified.
    Likewise, a return value of type "short" is returned in register
    AH, leaving the top 16 bits of EAX unspecified.  Hence, return
    values of small integer types need re-normalization after calls. -/
def return_value_needs_normalization (t : AST.xtype) : Bool :=
  match t with
  | .Xint8signed | .Xint8unsigned | .Xint16signed | .Xint16unsigned => true
  | _ => false

/-- Function parameters are passed in normalized form and do not need
    to be re-normalized at function entry. -/
def parameter_needs_normalization (_t : AST.xtype) : Bool := false

end CompCert.Conventions1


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
import CompCert.backend.Locations
import CompCert.backend.Linear
import CompCert.backend.Mach
import CompCert.backend.Bounds
import CompCert.backend.Conventions
import CompCert.x86.Stacklayout
import CompCert.backend.Lineartyping

-- Lean port of CompCert 3.17 backend/Stacking.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Stacking

/-! Layout of activation records; translation from Linear to Mach. -/

-- Rocq: Require Import Coqlib Errors.
-- Rocq: Require Import Integers AST.
-- Rocq: Require Import Op Locations Linear Mach.
-- Rocq: Require Import Bounds Conventions Stacklayout Lineartyping.

open CompCert.Coqlib CompCert.Errors CompCert.Integers CompCert.AST CompCert.Op CompCert.Locations
  CompCert.Linear CompCert.Mach CompCert.Bounds CompCert.Conventions CompCert.Stacklayout
  CompCert.Lineartyping

/-! # Layout of activation records -/

/-! The machine- and ABI-dependent aspects of the layout are defined
  in module `Stacklayout`. -/

/-! Offsets (in bytes) corresponding to stack slots. -/

def offset_local (fe: frame_env) (x: Int) := fe.fe_ofs_local + 4 * x

def offset_arg (x: Int) := Stacklayout.fe_ofs_arg + 4 * x

/-- `save_callee_save rl ofs k` adds before `k` the instructions that
  store in the frame the values of callee-save registers `rl`,
  starting at offset `ofs`. -/
def save_callee_save_rec (rl: List Machregs.mreg) (ofs: Int) (k: Mach.code) : Mach.code :=
  match rl with
  | [] => k
  | r :: rl =>
      let ty := Machregs.mreg_type r
      let sz := AST.typesize ty
      let ofs1 := align ofs sz
      .Msetstack r (Ptrofs.repr ofs1) ty :: save_callee_save_rec rl (ofs1 + sz) k

def save_callee_save (fe: frame_env) (k: Mach.code) :=
  save_callee_save_rec fe.fe_used_callee_save fe.fe_ofs_callee_save k

/-- `restore_callee_save fe k` adds before `k` the instructions that
  re-load from the frame the values of callee-save registers used by the
  current function, restoring these registers to their initial values. -/
def restore_callee_save_rec (rl: List Machregs.mreg) (ofs: Int) (k: Mach.code) : Mach.code :=
  match rl with
  | [] => k
  | r :: rl =>
      let ty := Machregs.mreg_type r
      let sz := AST.typesize ty
      let ofs1 := align ofs sz
      .Mgetstack (Ptrofs.repr ofs1) ty r :: restore_callee_save_rec rl (ofs1 + sz) k

def restore_callee_save (fe: frame_env) (k: Mach.code) :=
  restore_callee_save_rec fe.fe_used_callee_save fe.fe_ofs_callee_save k

/-! # Simplification of loads and stores -/

/-- Some memory loads and stores don't correspond directly to a processor
    instruction.  For instance, there's only one "store 8 bits" instruction
    for the three memory chunks `Mint8unsigned`,  `Mint8signed`, `Mbool`.
    Here, we map all three chunks to `Mint8unsigned` stores
    and have only one processor instruction for the latter. -/
def simplify_store (chunk: AST.memory_chunk) : AST.memory_chunk :=
  match chunk with
  | .Mbool => .Mint8unsigned
  | .Mint8signed => .Mint8unsigned
  | .Mint16signed => .Mint16unsigned
  | _ => chunk

/-- Likewise, there is no "load Boolean" instruction that does exactly
    what a load with chunk `Mbool` does.  We replace `Mbool` loads
    with `Mint8unsigned` loads, which are always more defined. -/
def simplify_load (chunk: AST.memory_chunk) : AST.memory_chunk :=
  match chunk with
  | .Mbool => .Mint8unsigned
  | _ => chunk

/-! # Code transformation. -/

/-! Translation of operations and addressing mode.
  The Cminor stack data block starts at offset 0 in Linear,
  but at offset `fe.(fe_stack_data)` in Mach.
  Operations and addressing mode that are relative to the stack pointer
  must therefore be offset by `fe.(fe_stack_data)` to preserve their
  behaviour. -/

def transl_op (fe: frame_env) (op: operation) :=
  shift_stack_operation fe.fe_stack_data op

def transl_addr (fe: frame_env) (addr: addressing) :=
  shift_stack_addressing fe.fe_stack_data addr

/-- Translation of a builtin argument. -/
def transl_builtin_arg (fe: frame_env) (a: AST.builtin_arg loc) : AST.builtin_arg Machregs.mreg :=
  match a with
  | .BA (R r) => .BA r
  | .BA (S Local ofs ty) =>
      .BA_loadstack (AST.chunk_of_type ty) (Ptrofs.repr (offset_local fe ofs))
  | .BA (S _ _ _) => .BA_int Int.zero  -- never happens
  | .BA_int n => .BA_int n
  | .BA_long n => .BA_long n
  | .BA_float n => .BA_float n
  | .BA_single n => .BA_single n
  | .BA_loadstack chunk ofs =>
      .BA_loadstack chunk (Ptrofs.add ofs (Ptrofs.repr fe.fe_stack_data))
  | .BA_addrstack ofs =>
      .BA_addrstack (Ptrofs.add ofs (Ptrofs.repr fe.fe_stack_data))
  | .BA_loadglobal chunk id ofs => .BA_loadglobal chunk id ofs
  | .BA_addrglobal id ofs => .BA_addrglobal id ofs
  | .BA_splitlong hi lo =>
      .BA_splitlong (transl_builtin_arg fe hi) (transl_builtin_arg fe lo)
  | .BA_addptr a1 a2 =>
      .BA_addptr (transl_builtin_arg fe a1) (transl_builtin_arg fe a2)

/-- Translation of a Linear instruction.  Prepends the corresponding
  Mach instructions to the given list of instructions.
  `Lgetstack` and `Lsetstack` moves between registers and stack slots
  are turned into `Mgetstack`, `Mgetparam` or `Msetstack` instructions
  at offsets determined by the frame environment.
  Instructions and addressing modes are modified as described previously.
  Code to restore the values of callee-save registers is inserted
  before the function returns. -/
def transl_instr
    (fe: frame_env) (i: Linear.instruction) (k: Mach.code) : Mach.code :=
  match i with
  | .Lgetstack sl ofs ty r =>
      match sl with
      | Local =>
          .Mgetstack (Ptrofs.repr (offset_local fe ofs)) ty r :: k
      | Incoming =>
          .Mgetparam (Ptrofs.repr (offset_arg ofs)) ty r :: k
      | Outgoing =>
          .Mgetstack (Ptrofs.repr (offset_arg ofs)) ty r :: k
  | .Lsetstack r sl ofs ty =>
      match sl with
      | Local =>
          .Msetstack r (Ptrofs.repr (offset_local fe ofs)) ty :: k
      | Incoming =>
          k -- should not happen
      | Outgoing =>
          .Msetstack r (Ptrofs.repr (offset_arg ofs)) ty :: k
  | .Lop op args res =>
      .Mop (transl_op fe op) args res :: k
  | .Lload chunk addr args dst =>
      .Mload (simplify_load chunk) (transl_addr fe addr) args dst :: k
  | .Lstore chunk addr args src =>
      .Mstore (simplify_store chunk) (transl_addr fe addr) args src :: k
  | .Lcall sig ros =>
      .Mcall sig ros :: k
  | .Ltailcall sig ros =>
      restore_callee_save fe (.Mtailcall sig ros :: k)
  | .Lbuiltin ef args dst =>
      .Mbuiltin ef (List.map (transl_builtin_arg fe) args) dst :: k
  | .Llabel lbl =>
      .Mlabel lbl :: k
  | .Lgoto lbl =>
      .Mgoto lbl :: k
  | .Lcond cond args lbl =>
      .Mcond cond args lbl :: k
  | .Ljumptable arg tbl =>
      .Mjumptable arg tbl :: k
  | .Lreturn =>
      restore_callee_save fe (.Mreturn :: k)

/-- Translation of a function.  Code that saves the values of used
  callee-save registers is inserted at function entry, followed
  by the translation of the function body.

  Subtle point: the compiler must check that the frame is no
  larger than `Int.max_unsigned` bytes, otherwise arithmetic overflows
  could occur during frame accesses using unsigned machine integers as
  offsets. -/
def transl_code
    (fe: frame_env) (il: List Linear.instruction) : Mach.code :=
  list_fold_right (transl_instr fe) il []

def transl_body (f: Linear.function) (fe: frame_env) :=
  save_callee_save fe (transl_code fe f.fn_code)

-- Rocq: Local Open Scope string_scope.

def transf_function (f: Linear.function) : Errors.res Mach.function :=
  let fe := Stacklayout.make_env (function_bounds f)
  if !(Lineartyping.wt_function f) then
    .Error [.MSG "Ill-formed Linear code"]
  else if Ptrofs.max_unsigned < fe.fe_size then
    .Error [.MSG "Too many spilled variables, stack size exceeded"]
  else
    .OK (Mach.function.mkfunction
         f.fn_sig
         (transl_body f fe)
         fe.fe_size
         (Ptrofs.repr fe.fe_ofs_link)
         (Ptrofs.repr fe.fe_ofs_retaddr))

def transf_fundef (f: Linear.fundef) : Errors.res Mach.fundef :=
  AST.transf_partial_fundef transf_function f

def transf_program (p: Linear.program) : Errors.res Mach.program :=
  AST.transform_partial_program transf_fundef p

end CompCert.Stacking

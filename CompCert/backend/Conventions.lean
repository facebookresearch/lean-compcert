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

import CompCert.x86.Conventions1

-- Lean port of CompCert 3.17 backend/Conventions.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Conventions

/-! Function calling conventions and other conventions regarding the use of
    machine registers and stack slots. -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import AST.
-- Rocq: Require Import Locations.
-- Rocq: Require Export Conventions1.
-- (Lean: AST is not opened: its `typesize` clashes with Locations'.)
open CompCert.Coqlib CompCert.Locations CompCert.Conventions1

/-! The processor-dependent and EABI-dependent definitions are in
    `arch/abi/Conventions1.v`.  This file adds various processor-independent
    definitions and lemmas. -/

theorem loc_arguments_acceptable_2 :
  ∀ s l,
  l ∈ AST.regs_of_rpairs (Conventions1.loc_arguments s) → Conventions1.loc_argument_acceptable l := by
  intro sig loc h
  obtain ⟨pair, hp, hl⟩ := AST.in_regs_of_rpairs_inv _ _ h
  have hall := Conventions1.loc_arguments_acceptable sig pair hp
  cases pair with
  | One reg =>
      have heq : loc = reg := by simpa [AST.regs_of_rpair] using hl
      subst loc
      exact hall
  | Twolong hi lo =>
      simp [AST.regs_of_rpair] at hl
      rcases hl with rfl | rfl
      · exact hall.1
      · exact hall.2

/-! ## Stack size of function arguments -/

/-- `size_arguments s` returns the number of `Outgoing` slots used
  to call a function with signature `s`. -/
def max_outgoing_1 (accu: Int) (l: loc) : Int :=
  match l with
  | .S .Outgoing ofs ty => max accu (ofs + typesize ty)
  | _ => accu

def max_outgoing_2 (accu: Int) (rl: AST.rpair loc) : Int :=
  match rl with
  | .One l => max_outgoing_1 accu l
  | .Twolong l1 l2 => max_outgoing_1 (max_outgoing_1 accu l1) l2

def size_arguments (s: AST.signature) : Int :=
  List.foldl max_outgoing_2 0 (Conventions1.loc_arguments s)

-- Lean: Rocq's local assertion `A` of `fold_max_outgoing_above` and `loc_arguments_bounded`.
private theorem le_max_outgoing_1 (accu : Int) (loc : loc) :
    accu ≤ max_outgoing_1 accu loc := by
  cases loc with
  | R => simp [max_outgoing_1]
  | S slot ofs ty =>
      cases slot <;> simp [max_outgoing_1, Int.le_max_left]

private theorem le_max_outgoing_2 (accu : Int) (pair : AST.rpair loc) :
    accu ≤ max_outgoing_2 accu pair := by
  cases pair with
  | One loc => exact le_max_outgoing_1 accu loc
  | Twolong hi lo =>
      exact Int.le_trans (le_max_outgoing_1 accu hi)
        (le_max_outgoing_1 (max_outgoing_1 accu hi) lo)

/-- The offsets of `Outgoing` arguments are below `size_arguments s`. -/
theorem fold_max_outgoing_above :
  ∀ l n, List.foldl max_outgoing_2 n l >= n := by
  intro pairs accu
  induction pairs generalizing accu with
  | nil => exact Int.le_refl accu
  | cons head tail ih =>
      exact Int.le_trans (le_max_outgoing_2 accu head)
        (ih (max_outgoing_2 accu head))

theorem size_arguments_above :
  ∀ s, size_arguments s >= 0 := fun s =>
  fold_max_outgoing_above (Conventions1.loc_arguments s) 0

-- Lean: Rocq's local assertions `B` and `C` of `loc_arguments_bounded`.
private theorem outgoing_in_pair_bound {ofs : Int} {ty : AST.typ}
    (pair : AST.rpair loc) (accu : Int)
    (h : loc.S .Outgoing ofs ty ∈ (AST.regs_of_rpair pair)) :
    ofs + typesize ty ≤ max_outgoing_2 accu pair := by
  cases pair with
  | One loc =>
      simp only [AST.regs_of_rpair, List.mem_singleton] at h
      subst loc
      exact Int.le_max_right _ _
  | Twolong hi lo =>
      simp [AST.regs_of_rpair] at h
      rcases h with h | h
      · subst hi
        exact Int.le_trans (Int.le_max_right _ _)
          (le_max_outgoing_1 (max_outgoing_1 accu (.S .Outgoing ofs ty)) lo)
      · subst lo
        exact Int.le_max_right _ _

private theorem outgoing_in_fold_bound {ofs : Int} {ty : AST.typ}
    (pairs : List (AST.rpair loc)) (accu : Int)
    (h : loc.S .Outgoing ofs ty ∈ AST.regs_of_rpairs pairs) :
    ofs + typesize ty ≤ pairs.foldl max_outgoing_2 accu := by
  induction pairs generalizing accu with
  | nil => simp [AST.regs_of_rpairs] at h
  | cons head tail ih =>
      change loc.S .Outgoing ofs ty ∈ (AST.regs_of_rpair head) ++ AST.regs_of_rpairs tail at h
      rcases List.mem_append.mp h with hhead | htail
      · exact Int.le_trans (outgoing_in_pair_bound head accu hhead)
          (fold_max_outgoing_above tail (max_outgoing_2 accu head))
      · exact ih (max_outgoing_2 accu head) htail

theorem loc_arguments_bounded :
  ∀ (s: AST.signature) (ofs: Int) (ty: AST.typ),
  loc.S .Outgoing ofs ty ∈ AST.regs_of_rpairs (Conventions1.loc_arguments s) →
  ofs + typesize ty ≤ size_arguments s := fun s _ _ h =>
  outgoing_in_fold_bound (Conventions1.loc_arguments s) 0 h

/-! ## Location of function parameters -/

/-- A function finds the values of its parameter in the same locations
  where its caller stored them, except that the stack-allocated arguments,
  viewed as `Outgoing` slots by the caller, are accessed via `Incoming`
  slots (at the same offsets and types) in the callee. -/
def parameter_of_argument (l: loc) : loc :=
  match l with
  | .S .Outgoing n ty => .S .Incoming n ty
  | _ => l

def loc_parameters (s: AST.signature) : List (AST.rpair loc) :=
  List.map (AST.map_rpair parameter_of_argument) (Conventions1.loc_arguments s)

-- Lean: helpers (Rocq: `map_app` and a local induction in `incoming_slot_in_parameters`).
private theorem regs_map {A B : Type} (f : A → B) (pair : AST.rpair A) :
    (AST.regs_of_rpair ((AST.map_rpair f pair))) = (AST.regs_of_rpair pair).map f := by
  cases pair <;> simp [AST.map_rpair, AST.regs_of_rpair]

private theorem regs_list_map {A B : Type} (f : A → B) (pairs : List (AST.rpair A)) :
    AST.regs_of_rpairs (pairs.map (AST.map_rpair f)) =
      (AST.regs_of_rpairs pairs).map f := by
  induction pairs with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons, AST.regs_of_rpairs, regs_map,
        List.map_append]
      exact congrArg (List.append ((AST.regs_of_rpair head).map f)) ih

theorem incoming_slot_in_parameters :
  ∀ ofs ty sg,
  loc.S .Incoming ofs ty ∈ AST.regs_of_rpairs (loc_parameters sg) →
  loc.S .Outgoing ofs ty ∈ AST.regs_of_rpairs (Conventions1.loc_arguments sg) := by
  intro ofs ty sig h
  rw [loc_parameters, regs_list_map] at h
  obtain ⟨loc, hloc, heq⟩ := List.mem_map.mp h
  have hacceptable := loc_arguments_acceptable_2 sig loc hloc
  cases loc with
  | R reg => simp [parameter_of_argument] at heq
  | S slot sourceOfs sourceTy =>
      cases slot <;> simp only [Conventions1.loc_argument_acceptable] at hacceptable
      simp only [parameter_of_argument] at heq
      cases heq
      exact hloc

/-! # Tail calls -/

/-! A tail-call is possible for a signature if the corresponding
    arguments are all passed in registers. -/

/-- A tail-call is possible for a signature if the corresponding
    arguments are all passed in registers. -/
def tailcall_possible (s: AST.signature) : Prop :=
  ∀ l, l ∈ AST.regs_of_rpairs (Conventions1.loc_arguments s) →
  match l with | .R _ => True | .S _ _ _ => False

/-- Decide whether a tailcall is possible. -/
def tailcall_is_possible (sg: AST.signature) : Bool :=
  List.all
    (AST.regs_of_rpairs (Conventions1.loc_arguments sg))
    (fun l => match l with | .R _ => true | .S _ _ _ => false)

theorem tailcall_is_possible_correct :
  ∀ s, tailcall_is_possible s = true → tailcall_possible s := by
  intro sig h
  simp only [tailcall_is_possible, List.all_eq_true] at h
  intro loc hloc
  have := h loc hloc
  cases loc <;> simp_all

theorem zero_size_arguments_tailcall_possible :
  ∀ sg, size_arguments sg = 0 → tailcall_possible sg := by
  intro sig hsize loc hloc
  have hacceptable := loc_arguments_acceptable_2 sig loc hloc
  cases loc with
  | R => trivial
  | S slot ofs ty =>
      cases slot <;> simp only [Conventions1.loc_argument_acceptable] at hacceptable
      have hbound := loc_arguments_bounded sig ofs ty hloc
      have hpos := typesize_pos ty
      simp only [hsize] at hbound
      omega

/-! # Callee-save locations -/

/-! We classify locations as either
- callee-save, i.e. preserved across function calls:
  callee-save registers, `Local` and `Incoming` stack slots;
- caller-save, i.e. possibly modified by a function call:
  non-callee-save registers, `Outgoing` stack slots.

Concerning `Outgoing` stack slots: several ABIs allow a function to modify
the stack slots used for passing parameters to this function.
The code currently generated by CompCert never does so, but the code
generated by other compilers often does so (e.g. GCC for x86-32).
Hence, CompCert-generated code must not assume that `Outgoing` stack slots
are preserved across function calls, because they might not be preserved
if the called function was compiled by another compiler. -/

def callee_save_loc (l: loc) :=
  match l with
  | .R r => Conventions1.is_callee_save r = true
  | .S sl _ofs _ty => sl ≠ Outgoing

def agree_callee_save (ls1 ls2: Locmap.t) : Prop :=
  ∀ l, callee_save_loc l → ls1 l = ls2 l

/-! # Assigning result locations -/

/-! Useful lemmas to reason about the result of an external call. -/

theorem locmap_get_set_loc_result :
  ∀ sg v rs l,
  (match l with | .R r => Conventions1.is_callee_save r = true | .S _ _ _ => True) →
  Locmap.setpair (Conventions1.loc_result sg) v rs l = rs l := by
  intro sig value map loc h
  apply Locmap.gpo
  have hcaller := Conventions1.loc_result_caller_save sig
  cases result : Conventions1.loc_result sig with
  | One reg =>
      simp only [result, AST.forall_rpair] at hcaller ⊢
      cases loc with
      | R other =>
          simp only at h
          simp only [Loc.diff]
          intro heq
          subst other
          simp_all
      | S => trivial
  | Twolong hi lo =>
      simp only [result, AST.forall_rpair] at hcaller ⊢
      constructor
      · cases loc with
        | R other =>
            simp only at h
            simp only [Loc.diff]
            intro heq
            subst other
            simp_all
        | S => trivial
      · cases loc with
        | R other =>
            simp only at h
            simp only [Loc.diff]
            intro heq
            subst other
            simp_all
        | S => trivial

theorem locmap_get_set_loc_result_callee_save :
  ∀ sg v rs l,
  callee_save_loc l →
  Locmap.setpair (Conventions1.loc_result sg) v rs l = rs l := by
  intro sig value map loc h
  apply locmap_get_set_loc_result
  cases loc <;> simp_all [callee_save_loc]

end CompCert.Conventions


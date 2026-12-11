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

import CompCert.backend.Locations
import CompCert.backend.Linear
import CompCert.backend.Conventions
import CompCert.x86.Conventions1
import CompCert.lib.Coqlib

-- Lean port of CompCert 3.17 backend/Bounds.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Bounds

/-! Computation of resource bounds for Linear code. -/

-- Rocq: From Coq Require Import FSets FSetAVL.
-- Rocq: Require Import Coqlib Ordered.
-- Rocq: Require Intv.
-- Rocq: Require Import AST.
-- Rocq: Require Import Op.
-- Rocq: Require Import Machregs Locations.
-- Rocq: Require Import Linear.
-- Rocq: Require Import Conventions.
-- (Lean: AST is not opened: its `typesize` clashes with Locations'.)
open CompCert.Coqlib CompCert.Ordered CompCert.Op CompCert.Machregs CompCert.Locations
  CompCert.Linear CompCert.Conventions

-- Rocq: Module RegOrd := OrderedIndexed (IndexedMreg).
-- Rocq: Module RegSet := FSetAVL.Make (RegOrd).
-- Lean: `RegSet.t` is a list of registers (`RegSet.In` is list membership); `RegSet.elements` of
-- the recorded set is the sublist of `allMregs` (sorted by `IndexedMreg.index`, as Rocq's
-- elements) of the recorded callee-save registers (ADAPTATIONS.md).
namespace RegSet
  abbrev t := List Machregs.mreg
end RegSet

/-! # Resource bounds for a function -/

/-! The `bounds` record capture how many local and outgoing stack slots
  and callee-save registers are used by a function. -/

/-- We demand that all bounds are positive or null.
  These properties are used later to reason about the layout of
  the activation record. -/
structure bounds : Type where
  mkbounds ::
  used_callee_save: List Machregs.mreg
  bound_local: Int
  bound_outgoing: Int
  bound_stack_data: Int
  bound_local_pos: bound_local ≥ 0
  bound_outgoing_pos: bound_outgoing ≥ 0
  bound_stack_data_pos: bound_stack_data ≥ 0
  used_callee_save_norepet: list_norepet used_callee_save
  used_callee_save_prop: ∀ r, r ∈ used_callee_save → Conventions1.is_callee_save r = true

export bounds (used_callee_save bound_local bound_outgoing bound_stack_data)

/-! The following predicates define the correctness of a set of bounds
    for the code of a function. -/

section WITHIN_BOUNDS

variable (b: bounds)

def mreg_within_bounds (r: Machregs.mreg) :=
  Conventions1.is_callee_save r = true → r ∈ (used_callee_save b)

def slot_within_bounds (sl: slot) (ofs: Int) (ty: AST.typ) :=
  match sl with
  | .Local => ofs + typesize ty ≤ bound_local b
  | .Outgoing => ofs + typesize ty ≤ bound_outgoing b
  | .Incoming => True

def instr_within_bounds (i: instruction) :=
  match i with
  | .Lgetstack sl ofs ty r => slot_within_bounds b sl ofs ty ∧ mreg_within_bounds b r
  | .Lsetstack _r sl ofs ty => slot_within_bounds b sl ofs ty
  | .Lop _op _args res => mreg_within_bounds b res
  | .Lload _chunk _addr _args dst => mreg_within_bounds b dst
  | .Lcall sig _ros => size_arguments sig ≤ bound_outgoing b
  | .Lbuiltin ef args res =>
       (∀ r, r ∈ AST.params_of_builtin_res res ∨ r ∈ Machregs.destroyed_by_builtin ef → mreg_within_bounds b r)
    ∧ (∀ sl ofs ty, loc.S sl ofs ty ∈ AST.params_of_builtin_args args → slot_within_bounds b sl ofs ty)
  | _ => True

end WITHIN_BOUNDS

def function_within_bounds (f: function) (b: bounds) : Prop :=
  ∀ instr, instr ∈ f.fn_code → instr_within_bounds b instr

/-! # Inference of resource bounds for a function -/

/-! The resource bounds for a function are computed by a linear scan
  of its instructions. -/

section BOUNDS

variable (f: function)

def record_reg (u: RegSet.t) (r: Machregs.mreg) : RegSet.t :=
  if Conventions1.is_callee_save r then r :: u else u

def record_regs (u: RegSet.t) (rl: List Machregs.mreg) : RegSet.t :=
  List.foldl record_reg u rl

/-- In the proof of the `Stacking` pass, we only need to bound the
  registers written by an instruction.  Therefore, we examine the
  result registers only, not the argument registers. -/
def record_regs_of_instr (u: RegSet.t) (i: instruction) : RegSet.t :=
  match i with
  | .Lgetstack _sl _ofs _ty r => record_reg u r
  | .Lsetstack r _sl _ofs _ty => record_reg u r
  | .Lop _op _args res => record_reg u res
  | .Lload _chunk _addr _args dst => record_reg u dst
  | .Lstore _chunk _addr _args _src => u
  | .Lcall _sig _ros => u
  | .Ltailcall _sig _ros => u
  | .Lbuiltin ef _args res =>
      record_regs (record_regs u (AST.params_of_builtin_res res)) (Machregs.destroyed_by_builtin ef)
  | .Llabel _lbl => u
  | .Lgoto _lbl => u
  | .Lcond _cond _args _lbl => u
  | .Ljumptable _arg _tbl => u
  | .Lreturn => u

def record_regs_of_function : RegSet.t :=
  List.foldl record_regs_of_instr [] f.fn_code

def slots_of_locs (l: List loc) : List (slot × Int × AST.typ) :=
  match l with
  | [] => []
  | .S sl ofs ty :: l' => (sl, ofs, ty) :: slots_of_locs l'
  | .R _r :: l' => slots_of_locs l'

def slots_of_instr (i: instruction) : List (slot × Int × AST.typ) :=
  match i with
  | .Lgetstack sl ofs ty _r => [(sl, ofs, ty)]
  | .Lsetstack _r sl ofs ty => [(sl, ofs, ty)]
  | .Lbuiltin _ef args _res => slots_of_locs (AST.params_of_builtin_args args)
  | _ => []

def max_over_list {A: Type} (valu: A → Int) (l: List A) : Int :=
  List.foldl (fun m l => max m (valu l)) 0 l

def max_over_instrs (valu: instruction → Int) : Int :=
  max_over_list valu f.fn_code

def max_over_slots_of_instr (valu: slot × Int × AST.typ → Int) (i: instruction) : Int :=
  max_over_list valu (slots_of_instr i)

def max_over_slots_of_funct (valu: slot × Int × AST.typ → Int) : Int :=
  max_over_instrs f (max_over_slots_of_instr valu)

def local_slot (s: slot × Int × AST.typ) :=
  match s with | (.Local, ofs, ty) => ofs + typesize ty | _ => 0

def outgoing_slot (s: slot × Int × AST.typ) :=
  match s with | (.Outgoing, ofs, ty) => ofs + typesize ty | _ => 0

def outgoing_space (i: instruction) :=
  match i with | .Lcall sig _ => size_arguments sig | _ => 0

-- Lean: Rocq's local assertion of `max_over_list_pos` and `max_over_list_bound`.
private theorem fold_max_initial_le {A : Type} (valu : A → Int) (l : List A) (z : Int) :
    z ≤ l.foldl (fun x y => max x (valu y)) z := by
  induction l generalizing z with
  | nil => exact Int.le_refl _
  | cons item items ih =>
      simp only [List.foldl_cons]
      exact Int.le_trans (Int.le_max_left _ _) (ih _)

theorem max_over_list_pos :
  ∀ (A: Type) (valu: A → Int) (l: List A),
  max_over_list valu l ≥ 0 := fun _ valu l =>
  fold_max_initial_le valu l 0

theorem max_over_slots_of_funct_pos :
  ∀ (valu: slot × Int × AST.typ → Int), max_over_slots_of_funct f valu ≥ 0 := fun valu =>
  max_over_list_pos _ _ _

/- Move elsewhere? -/
theorem fold_left_preserves :
  ∀ (A B: Type) (f: A → B → A) (P: A → Prop),
  (∀ a b, P a → P (f a b)) →
  ∀ l a, P a → P (List.foldl f a l) := by
  intro A B step P hstep l
  induction l with
  | nil => intro a h; exact h
  | cons item items ih =>
      intro a h
      simp only [List.foldl_cons]
      exact ih _ (hstep a item h)

theorem fold_left_ensures :
  ∀ (A B: Type) (f: A → B → A) (P: A → Prop) b0,
  (∀ a b, P a → P (f a b)) →
  (∀ a, P (f a b0)) →
  ∀ l a, b0 ∈ l → P (List.foldl f a l) := by
  intro A B step P b0 hpreserve hwanted l
  induction l with
  | nil => intro _ h; simp at h
  | cons item items ih =>
      intro a hmem
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact fold_left_preserves A B step P hpreserve items _ (hwanted a)
      · exact ih _ htail

def only_callee_saves (u: RegSet.t) : Prop :=
  ∀ r, r ∈ u → Conventions1.is_callee_save r = true

theorem record_reg_only : ∀ u r, only_callee_saves u → only_callee_saves (record_reg u r) := by
  intro u r h r' hr'
  unfold record_reg at hr'
  split at hr'
  · rename_i hcs
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hcs
    · exact h r' hr'
  · exact h r' hr'

theorem record_regs_only : ∀ rl u, only_callee_saves u → only_callee_saves (record_regs u rl) :=
  fun rl u h => fold_left_preserves _ _ record_reg only_callee_saves record_reg_only rl u h

theorem record_regs_of_instr_only :
    ∀ u i, only_callee_saves u → only_callee_saves (record_regs_of_instr u i) := by
  intro u i h
  cases i <;> simp only [record_regs_of_instr]
  all_goals first
    | exact record_reg_only _ _ h
    | exact record_regs_only _ _ (record_regs_only _ _ h)
    | exact h

theorem record_regs_of_function_only :
  only_callee_saves (record_regs_of_function f) :=
  fold_left_preserves _ _ record_regs_of_instr only_callee_saves record_regs_of_instr_only
    f.fn_code [] (fun _ h => by simp at h)

-- Lean: Rocq's `RegSet.mem` on the recorded list (compares `IndexedMreg.index`, as the port did).
private def contains_mreg (reg : Machregs.mreg) : List Machregs.mreg → Bool
  | [] => false
  | head :: tail =>
      (Machregs.IndexedMreg.index head == Machregs.IndexedMreg.index reg) || contains_mreg reg tail

-- Lean: Rocq's `RegSet.elements record_regs_of_function` (see `RegSet` above).
private def used_callee_save_of_function : List Machregs.mreg :=
  Machregs.all_mregs.filter fun reg =>
    Conventions1.is_callee_save reg && contains_mreg reg (record_regs_of_function f)

-- Lean: `List.Nodup` (decided on the register list) gives Coqlib's `list_norepet` (Coqlib's own
-- bridge is private).
private theorem list_norepet_of_nodup {A : Type} : ∀ l : List A, l.Nodup → list_norepet l
  | [], _ => list_norepet_nil
  | _ :: l, h => list_norepet_cons _ _ (List.nodup_cons.1 h).1 (list_norepet_of_nodup l (List.nodup_cons.1 h).2)

def function_bounds : bounds where
  used_callee_save := used_callee_save_of_function f
  bound_local := max_over_slots_of_funct f local_slot
  bound_outgoing := max (max_over_instrs f outgoing_space) (max_over_slots_of_funct f outgoing_slot)
  bound_stack_data := max f.fn_stacksize 0
  bound_local_pos := max_over_slots_of_funct_pos f _
  bound_outgoing_pos := Int.le_trans (max_over_list_pos _ _ _) (Int.le_max_left _ _)
  bound_stack_data_pos := Int.le_max_right _ _
  used_callee_save_norepet := list_norepet_of_nodup _ ((by decide : Machregs.all_mregs.Nodup).filter _)
  used_callee_save_prop := by
    intro reg hmem
    simp only [used_callee_save_of_function, List.mem_filter, Bool.and_eq_true] at hmem
    exact hmem.2.1

/-! We now show the correctness of the inferred bounds. -/

theorem record_reg_incr : ∀ u r r', r' ∈ u → r' ∈ (record_reg u r) := by
  intro u r r' h
  simp only [record_reg]
  split <;> simp_all

theorem record_reg_ok : ∀ u r, Conventions1.is_callee_save r = true → r ∈ (record_reg u r) := by
  intro u r h
  simp [record_reg, h]

theorem record_regs_incr : ∀ r' rl u, r' ∈ u → r' ∈ (record_regs u rl) :=
  fun r' rl u h => fold_left_preserves _ _ record_reg (fun regs => r' ∈ regs)
    (fun a b h => record_reg_incr a b r' h) rl u h

theorem record_regs_ok : ∀ r rl u, r ∈ rl → Conventions1.is_callee_save r = true → r ∈ (record_regs u rl) :=
  fun r rl u hmem hcallee => fold_left_ensures _ _ record_reg (fun regs => r ∈ regs) r
    (fun a b h => record_reg_incr a b r h) (fun a => record_reg_ok a r hcallee) rl u hmem

theorem record_regs_of_instr_incr :
    ∀ r' u i, r' ∈ u → r' ∈ (record_regs_of_instr u i) := by
  intro r' u i h
  cases i <;> simp only [record_regs_of_instr]
  all_goals first
    | exact record_reg_incr _ _ _ h
    | exact record_regs_incr _ _ _ (record_regs_incr _ _ _ h)
    | exact h

def defined_by_instr (r': Machregs.mreg) (i: instruction) :=
  match i with
  | .Lgetstack _sl _ofs _ty r => r' = r
  | .Lop _op _args res => r' = res
  | .Lload _chunk _addr _args dst => r' = dst
  | .Lbuiltin ef _args res => r' ∈ AST.params_of_builtin_res res ∨ r' ∈ Machregs.destroyed_by_builtin ef
  | _ => False

theorem record_regs_of_instr_ok :
    ∀ r' u i, defined_by_instr r' i → Conventions1.is_callee_save r' = true →
    r' ∈ (record_regs_of_instr u i) := by
  intro reg u i hdef hcallee
  cases i <;> simp only [defined_by_instr] at hdef
  all_goals try contradiction
  all_goals simp only [record_regs_of_instr]
  all_goals first
    | subst_vars; exact record_reg_ok _ _ hcallee
    | rcases hdef with hres | hdestroyed
      · exact record_regs_incr _ _ _ (record_regs_ok _ _ _ hres hcallee)
      · exact record_regs_ok _ _ _ hdestroyed hcallee

theorem record_regs_of_function_ok :
  ∀ r i, i ∈ f.fn_code → defined_by_instr r i → Conventions1.is_callee_save r = true →
  r ∈ record_regs_of_function f := by
  intro r i hinstr hdef hcallee
  unfold record_regs_of_function
  exact fold_left_ensures _ _ record_regs_of_instr (fun regs => r ∈ regs) i
    (fun a b h => record_regs_of_instr_incr r a b h)
    (fun a => record_regs_of_instr_ok r a i hdef hcallee) f.fn_code [] hinstr

theorem max_over_list_bound :
  ∀ (A: Type) (valu: A → Int) (l: List A) (x: A),
  x ∈ l → valu x ≤ max_over_list valu l := by
  intro A valu l x hmem
  unfold max_over_list
  have aux : ∀ (xs : List A) (initial : Int), x ∈ xs →
      valu x ≤ xs.foldl (fun m l => max m (valu l)) initial := by
    intro xs
    induction xs with
    | nil => intro _ h; simp at h
    | cons head tail ih =>
        intro initial h
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp h with rfl | htail
        · exact Int.le_trans (Int.le_max_right _ _) (fold_max_initial_le valu tail _)
        · exact ih _ htail
  exact aux l 0 hmem

theorem max_over_instrs_bound :
  ∀ (valu: instruction → Int) i,
  i ∈ f.fn_code → valu i ≤ max_over_instrs f valu :=
  fun valu i h => max_over_list_bound _ valu _ i h

theorem max_over_slots_of_funct_bound :
  ∀ (valu: slot × Int × AST.typ → Int) i s,
  i ∈ f.fn_code → s ∈ (slots_of_instr i) →
  valu s ≤ max_over_slots_of_funct f valu :=
  fun valu i s hi hs => Int.le_trans (max_over_list_bound _ valu _ s hs)
    (max_over_instrs_bound f (max_over_slots_of_instr valu) i hi)

theorem local_slot_bound :
  ∀ i ofs ty,
  i ∈ f.fn_code → (slot.Local, ofs, ty) ∈ (slots_of_instr i) →
  ofs + typesize ty ≤ bound_local (function_bounds f) :=
  fun i _ _ hi hs => max_over_slots_of_funct_bound f local_slot i _ hi hs

theorem outgoing_slot_bound :
  ∀ i ofs ty,
  i ∈ f.fn_code → (slot.Outgoing, ofs, ty) ∈ (slots_of_instr i) →
  ofs + typesize ty ≤ bound_outgoing (function_bounds f) :=
  fun i _ _ hi hs => Int.le_trans (max_over_slots_of_funct_bound f outgoing_slot i _ hi hs)
    (Int.le_max_right _ _)

theorem size_arguments_bound :
  ∀ sig ros,
  instruction.Lcall sig ros ∈ f.fn_code →
  size_arguments sig ≤ bound_outgoing (function_bounds f) :=
  fun _ _ h => Int.le_trans (max_over_instrs_bound f outgoing_space _ h) (Int.le_max_left _ _)

-- Lean: correctness of `used_callee_save_of_function` (Rocq: `RegSet.elements_1`).
private theorem contains_mreg_eq_true_iff {reg : Machregs.mreg} {regs : List Machregs.mreg} :
    contains_mreg reg regs = true ↔ reg ∈ regs := by
  induction regs with
  | nil => simp [contains_mreg]
  | cons head tail ih =>
      simp only [contains_mreg, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl (Machregs.IndexedMreg.index_inj _ _ h).symm
        · exact Or.inr h
      · intro h
        rcases h with h | h
        · subst head
          exact Or.inl rfl
        · exact Or.inr h

/-- Consequently, all machine registers or stack slots mentioned by one
  of the instructions of function `f` are within bounds. -/
theorem mreg_is_within_bounds :
  ∀ i, i ∈ f.fn_code →
  ∀ r, defined_by_instr r i →
  mreg_within_bounds (function_bounds f) r := by
  intro i hinstr r hdef hcallee
  have hrec := record_regs_of_function_ok f r i hinstr hdef hcallee
  simp [function_bounds, used_callee_save_of_function, Machregs.all_mregs_complete r, hcallee,
    contains_mreg_eq_true_iff, hrec]

theorem slot_is_within_bounds :
  ∀ i, i ∈ f.fn_code →
  ∀ sl ty ofs, (sl, ofs, ty) ∈ (slots_of_instr i) →
  slot_within_bounds (function_bounds f) sl ofs ty := by
  intro i hinstr sl ty ofs hslot
  cases sl <;> simp only [slot_within_bounds]
  all_goals first
    | exact local_slot_bound f i ofs ty hinstr hslot
    | exact outgoing_slot_bound f i ofs ty hinstr hslot
    | trivial

theorem slots_of_locs_charact :
  ∀ sl ofs ty l, (sl, ofs, ty) ∈ (slots_of_locs l) ↔ loc.S sl ofs ty ∈ l := by
  intro sl ofs ty l
  induction l with
  | nil => simp [slots_of_locs]
  | cons a l ih =>
      cases a <;> simp [slots_of_locs, ih]

/-- It follows that every instruction in the function is within bounds,
    in the sense of the `instr_within_bounds` predicate. -/
theorem instr_is_within_bounds :
  ∀ i,
  i ∈ f.fn_code →
  instr_within_bounds (function_bounds f) i := by
  intro i hinstr
  cases i <;> simp only [instr_within_bounds]
  all_goals first
    | exact ⟨slot_is_within_bounds f _ hinstr _ _ _ (by simp [slots_of_instr]),
        mreg_is_within_bounds f _ hinstr _ (by simp [defined_by_instr])⟩
    | exact slot_is_within_bounds f _ hinstr _ _ _ (by simp [slots_of_instr])
    | exact mreg_is_within_bounds f _ hinstr _ (by simp [defined_by_instr])
    | exact size_arguments_bound f _ _ hinstr
    | constructor
      · intro reg hreg
        exact mreg_is_within_bounds f _ hinstr _ (by simpa [defined_by_instr] using hreg)
      · intro sl ofs ty hloc
        exact slot_is_within_bounds f _ hinstr _ _ _
          ((slots_of_locs_charact _ _ _ _).2 hloc)
    | trivial

theorem function_is_within_bounds :
  function_within_bounds f (function_bounds f) :=
  fun i h => instr_is_within_bounds f i h

end BOUNDS

/-- Helper to determine the size of the frame area that holds the contents of saved registers. -/
def size_callee_save_area_rec (l: List Machregs.mreg) (ofs: Int) : Int :=
  match l with
  | [] => ofs
  | r :: l =>
      let ty := Machregs.mreg_type r
      let sz := AST.typesize ty
      size_callee_save_area_rec l (align ofs sz + sz)

def size_callee_save_area (b: bounds) (ofs: Int) : Int :=
  size_callee_save_area_rec (used_callee_save b) ofs

theorem size_callee_save_area_rec_incr :
  ∀ l ofs, ofs ≤ size_callee_save_area_rec l ofs := by
  intro l
  induction l with
  | nil => intro ofs; exact Int.le_refl _
  | cons reg regs ih =>
      intro ofs
      simp only [size_callee_save_area_rec]
      have hsize : 0 < (AST.typesize (Machregs.mreg_type reg)) := by
        cases Machregs.mreg_type reg <;> decide
      apply Int.le_trans (align_le ofs (AST.typesize (Machregs.mreg_type reg)) hsize)
      apply Int.le_trans (Int.le_add_of_nonneg_right (Int.le_of_lt hsize))
      exact ih _

theorem size_callee_save_area_incr :
  ∀ b ofs, ofs ≤ size_callee_save_area b ofs :=
  fun b ofs => size_callee_save_area_rec_incr _ ofs

/-- Layout of the stack frame and its properties.  These definitions
  are used in the machine-dependent `Stacklayout` module and in the
  `Stacking` pass. -/
structure frame_env : Type where
  mk_frame_env ::
  fe_size: Int
  fe_ofs_link: Int
  fe_ofs_retaddr: Int
  fe_ofs_local: Int
  fe_ofs_callee_save: Int
  fe_stack_data: Int
  fe_used_callee_save: List Machregs.mreg
  deriving Repr

export frame_env (fe_size fe_ofs_link fe_ofs_retaddr fe_ofs_local fe_ofs_callee_save
  fe_stack_data fe_used_callee_save)

end CompCert.Bounds

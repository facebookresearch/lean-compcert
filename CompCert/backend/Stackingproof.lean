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

import CompCert.common.Values
import CompCert.common.Separation
import CompCert.backend.Mach
import CompCert.backend.Bounds
import CompCert.x86.Stacklayout
import CompCert.backend.Lineartyping
import CompCert.backend.Stacking
import CompCert.lean.support.ExtSpecProps

-- Lean port of CompCert 3.17 backend/Stackingproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Stackingproof

/-! Correctness proof for the translation from Linear to Mach. -/

/-! This file proves semantic preservation for the `Stacking` pass. -/

-- Rocq: Require Import Coqlib Errors.

-- Rocq: Require Import Integers AST Linking.

-- Rocq: Require Import Values Memory Separation Events Globalenvs Smallstep.

-- Rocq: Require Import LTL Op Locations Linear Mach.

-- Rocq: Require Import Bounds Conventions Stacklayout Lineartyping.

-- Rocq: Require Import Stacking.
-- (Lean: AST is not opened: its `transf_fundef` clashes with Stacking's.)
open CompCert.Coqlib CompCert.Errors CompCert.Integers CompCert.Linking CompCert.Values
  CompCert.Separation CompCert.Events CompCert.Globalenvs CompCert.Smallstep CompCert.LTL
  CompCert.Op CompCert.Locations CompCert.Linear CompCert.Mach CompCert.Bounds CompCert.Conventions
  CompCert.Stacklayout CompCert.Lineartyping CompCert.Stacking
open CompCert.Machregs CompCert.Conventions1
open scoped CompCert.Separation

-- Lean: no auto-bound implicit variables (an unknown name in a statement is an error).
set_option autoImplicit false

-- Rocq: Local Open Scope sep_scope.

def match_prog (p: Linear.program) (tp: Mach.program) :=
  Linking.match_program (fun _ f tf => transf_fundef f = .OK tf) Eq p tp

theorem transf_program_match :
    ∀ p tp, transf_program p = .OK tp → match_prog p tp := by
  intro p tp h
  exact Linking.match_transform_partial_program _ _ _ h

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfPartialLink` (no declaration in
-- Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the instance is declared.
private instance TransfStackingLink : Linking.TransfLink match_prog :=
  Linking.TransfPartialLink transf_function

/-! # Basic properties of the translation -/

theorem typesize_typesize :
    ∀ ty, AST.typesize ty = 4 * Locations.typesize ty := by
  intro ty; cases ty <;> decide

theorem size_type_chunk :
    ∀ ty, Memdata.size_chunk (AST.chunk_of_type ty) = AST.typesize ty := by
  intro ty; cases ty <;> rfl

theorem align_type_chunk :
    ∀ ty, Memdata.align_chunk (AST.chunk_of_type ty) = 4 * Locations.typealign ty := by
  intro ty; cases ty <;> decide

theorem slot_outgoing_argument_valid :
    ∀ f ofs ty sg,
    S Outgoing ofs ty ∈ AST.regs_of_rpairs (loc_arguments sg) → slot_valid f Outgoing ofs ty = true := by
  intro f ofs ty sg hmem
  have haccept := Conventions.loc_arguments_acceptable_2 sg _ hmem
  simp only [loc_argument_acceptable] at haccept
  simp [slot_valid, haccept.1, haccept.2]

theorem load_result_inject :
    ∀ j ty v v',
    Val.inject j v v' → Val.has_type v ty → Val.inject j v (Val.load_result (AST.chunk_of_type ty) v') := by
  intro j ty v v' hinj hty
  cases hinj with
  | val_inject_undef => exact .val_inject_undef _
  | inject_ptr b1 ofs1 b2 ofs2 delta hmap hofs =>
      cases ty <;> simp_all [Val.has_type, Val.load_result, AST.chunk_of_type, Archi.ptr64] <;>
        exact .inject_ptr _ _ _ _ _ hmap rfl
  | _ =>
      cases ty <;> simp_all [Val.has_type, Val.load_result, AST.chunk_of_type, Archi.ptr64] <;>
        constructor

section PRESERVATION

variable (return_address_offset: Mach.function → Mach.code → Ptrofs → Prop)

variable (return_address_offset_exists:
  ∀ f sg ros c,
  is_tail (Mach.instruction.Mcall sg ros :: c) (Mach.fn_code f) →
  ∃ ofs, return_address_offset f c ofs)

-- Lean: the external-call specification of the port's semantics (Rocq: the `external_call`
-- axioms) and its properties; named `ES` because `S` is the location constructor here.
variable (ES : ExtSpec) (hES : ES.Properties)

local notation "step" => Mach.step ES return_address_offset

variable {prog: Linear.program}
variable {tprog: Mach.program}
variable (TRANSF: match_prog prog tprog)
local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

section FRAME_PROPERTIES

variable {f: Linear.function}
local notation "b" => function_bounds f
local notation "fe" => make_env (function_bounds f)
variable {tf: Mach.function}
variable (TRANSF_F: transf_function f = .OK tf)

include TRANSF_F in
theorem unfold_transf_function :
    tf = Mach.function.mkfunction
           f.fn_sig
           (transl_body f fe)
           (fe).fe_size
           (Ptrofs.repr (fe).fe_ofs_link)
           (Ptrofs.repr (fe).fe_ofs_retaddr) := by
  unfold transf_function at TRANSF_F
  cases hwt : wt_function f <;> simp [hwt] at TRANSF_F
  split at TRANSF_F
  · contradiction
  · exact (Errors.res.OK.inj TRANSF_F).symm

include TRANSF_F in
theorem transf_function_well_typed : wt_function f = true := by
  unfold transf_function at TRANSF_F
  cases hwt : wt_function f <;> simp [hwt] at TRANSF_F
  rfl

include TRANSF_F in
theorem size_no_overflow : (fe).fe_size ≤ Ptrofs.max_unsigned := by
  unfold transf_function at TRANSF_F
  cases hwt : wt_function f <;> simp [hwt] at TRANSF_F
  split at TRANSF_F
  · contradiction
  · omega

theorem bound_stack_data_stacksize :
    f.fn_stacksize ≤ (b).bound_stack_data := by
  unfold function_bounds
  exact Int.le_max_left _ _

-- Lean: the former statements (implicit arguments), used by the proofs below.
private theorem transfFunctionEqFrame {f : Linear.function} {tf : Mach.function}
    (htrans : transf_function f = .OK tf) :
    let frame := make_env (function_bounds f)
    tf = {
      fn_sig := f.fn_sig
      fn_code := transl_body f frame
      fn_stacksize := frame.fe_size
      fn_link_ofs := Ptrofs.repr frame.fe_ofs_link
      fn_retaddr_ofs := Ptrofs.repr frame.fe_ofs_retaddr } :=
  unfold_transf_function htrans

-- Lean: former statement.
private theorem transfFunctionWellTypedFrame {f : Linear.function} {tf : Mach.function}
    (htrans : transf_function f = .OK tf) : wt_function f = true :=
  transf_function_well_typed htrans

/-! ## Agreement between Linear locations and Mach registers -/

/-! # Memory assertions used to describe the contents of stack frames -/

-- Rocq: Local Opaque Z.add Z.mul Z.divide.

/-! Accessing the stack frame using `load_stack` and `store_stack`. -/

-- Lean: `Val.offset_ptr (Vptr sp Ptrofs.zero) ofs = Vptr sp ofs` (Rocq: `Ptrofs.add_zero_l`).
private theorem offset_ptr_zero (sp : block) (ofs : Int) :
    Val.offset_ptr (.Vptr sp Ptrofs.zero) (Ptrofs.repr ofs) = .Vptr sp (Ptrofs.repr ofs) := by
  simp [Val.offset_ptr, Ptrofs.add, Ptrofs.zero, Wrd.add, Wrd.repr]

theorem contains_get_stack :
    ∀ spec m ty sp ofs,
    m |= contains (AST.chunk_of_type ty) sp ofs spec →
    ∃ v, Mach.load_stack m (.Vptr sp Ptrofs.zero) ty (Ptrofs.repr ofs) = some v ∧ spec v := by
  intro spec m ty sp ofs h
  obtain ⟨v, hload, hspec⟩ := loadv_rule _ _ _ _ _ h
  refine ⟨v, ?_, hspec⟩
  simp only [Mach.load_stack, offset_ptr_zero]
  exact hload

theorem hasvalue_get_stack :
    ∀ ty m sp ofs v,
    m |= hasvalue (AST.chunk_of_type ty) sp ofs v →
    Mach.load_stack m (.Vptr sp Ptrofs.zero) ty (Ptrofs.repr ofs) = some v := by
  intro ty m sp ofs v h
  obtain ⟨v', A, B⟩ := contains_get_stack _ _ _ _ _ h
  rw [A, B]

theorem contains_set_stack :
    ∀ (spec: val → Prop) v spec1 m ty sp ofs P,
    m |= contains (AST.chunk_of_type ty) sp ofs spec1 ** P →
    spec (Val.load_result (AST.chunk_of_type ty) v) →
    ∃ m',
        Mach.store_stack m (.Vptr sp Ptrofs.zero) ty (Ptrofs.repr ofs) v = some m'
    ∧ m' |= contains (AST.chunk_of_type ty) sp ofs spec ** P := by
  intro spec v spec1 m ty sp ofs P h hspec
  obtain ⟨m', A, B⟩ := storev_rule _ _ _ _ _ _ _ _ h hspec
  refine ⟨m', ?_, B⟩
  simp only [Mach.store_stack, offset_ptr_zero]
  exact A

-- Lean: `Ptrofs.unsigned (Ptrofs.repr x) = x` in the range of the frame (Rocq: `Ptrofs.unsigned_repr`
-- with `lia`).
private theorem unsigned_repr_frame {x : Int} (hlo : 0 ≤ x) (hhi : x < Ptrofs.modulus) :
    Ptrofs.unsigned (Ptrofs.repr x) = x :=
  Ptrofs.unsigned_repr _ ⟨hlo, by simp only [Ptrofs.max_unsigned, Ptrofs.modulus, Wrd.max_unsigned, Wrd.modulus] at *; omega⟩

/-- `contains_locations j sp pos bound sl ls` is a separation logic assertion
  that holds if the memory area at Block `sp`, offset `pos`, size `4 * bound`,
  reflects the values of the stack locations of kind `sl` given by the
  location map `ls`, up to the memory injection `j`.

  Two such `contains_locations` assertions will be used later, one to
  reason about the values of `Local` slots, the other about the values of
  `Outgoing` slots. -/
def contains_locations (j : meminj) (sp : block) (pos bound : Int) (sl : slot) (ls : Linear.locset) :
    massert where
  m_pred := fun m =>
    (8 ∣ pos) ∧ 0 ≤ pos ∧ pos + 4 * bound ≤ Ptrofs.modulus ∧
    Mem.range_perm m sp pos (pos + 4 * bound) Memtype.perm_kind.Cur Memtype.permission.Freeable ∧
    ∀ ofs ty, 0 ≤ ofs → ofs + typesize ty ≤ bound → (typealign ty ∣ ofs) →
    ∃ v, Mem.load (AST.chunk_of_type ty) m sp (pos + 4 * ofs) = some v
      ∧ Val.inject j (ls (S sl ofs ty)) v
  m_footprint := fun «b'» ofs =>
    «b'» = sp ∧ pos ≤ ofs ∧ ofs < pos + 4 * bound
  m_invar := by
    intro m m' hm H
    obtain ⟨H1, H2, H3, H4, H5⟩ := hm
    refine ⟨H1, H2, H3, ?_, ?_⟩
    · intro ofs hofs
      exact Mem.perm_unchanged_on _ _ _ _ _ _ _ H ⟨rfl, hofs⟩ (H4 ofs hofs)
    · intro ofs ty A B C
      obtain ⟨v, D, E⟩ := H5 ofs ty A B C
      refine ⟨v, Mem.load_unchanged_on _ _ _ _ _ _ _ H ?_ D, E⟩
      intro i hi
      have := typesize_pos ty
      rw [size_type_chunk, typesize_typesize] at hi
      exact ⟨rfl, by omega, by omega⟩
  m_valid := by
    intro m bk ofs hm hf
    obtain ⟨_, _, _, H4, _⟩ := hm
    obtain ⟨e, h⟩ := hf
    subst e
    exact Mem.perm_valid_block _ _ _ _ _ (H4 ofs h)

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem locationAligned (pos ofs : Int) (ty : AST.typ)
    (hpos : 8 ∣ pos) (hofs : typealign ty ∣ ofs) :
    zdivides (Memdata.align_chunk (AST.chunk_of_type ty)) (pos + 4 * ofs) = true := by
  simp only [zdivides, beq_iff_eq]
  apply Int.fmod_eq_zero_of_dvd
  rw [align_type_chunk]
  have htoEight : 4 * typealign ty ∣ (8 : Int) := by cases ty <;> decide
  have hpos' : 4 * typealign ty ∣ pos := Int.dvd_trans htoEight hpos
  have hofs' : 4 * typealign ty ∣ 4 * ofs := by
    obtain ⟨k, hk⟩ := hofs
    subst ofs
    exact ⟨k, by simp [_root_.Int.mul_assoc]⟩
  apply Int.dvd_add
  · exact hpos'
  · exact hofs'

theorem valid_access_location :
    ∀ m sp pos bound ofs ty p,
    (8 ∣ pos) →
    Mem.range_perm m sp pos (pos + 4 * bound) Memtype.perm_kind.Cur Memtype.permission.Freeable →
    0 ≤ ofs → ofs + typesize ty ≤ bound → (typealign ty ∣ ofs) →
    Mem.valid_access m (AST.chunk_of_type ty) sp (pos + 4 * ofs) p := by
  intro m sp pos bound ofs ty p hpos hperm hofs hbound halign
  refine ⟨?_, ?_⟩
  · intro offset ⟨hlo, hhi⟩
    apply Mem.perm_implies _ _ _ _ _ _ _ (Memtype.perm_order.perm_F_any p)
    apply hperm offset
    rw [size_type_chunk, typesize_typesize] at hhi
    omega
  · have h := locationAligned pos ofs ty hpos halign
    simp only [zdivides, zmod, beq_iff_eq] at h
    exact Int.dvd_of_fmod_eq_zero h

theorem get_location {j : meminj} {sp : block}
    {pos bound : Int} {sl : slot} {ls : Linear.locset} {m : Mem.mem}
    (H : m |= contains_locations j sp pos bound sl ls)
    {ofs : Int} {ty : AST.typ} (hofs : 0 ≤ ofs)
    (hbound : ofs + typesize ty ≤ bound) (halign : typealign ty ∣ ofs) :
    ∃ v,
       Mach.load_stack m (Vptr sp Ptrofs.zero) ty (Ptrofs.repr (pos + 4 * ofs)) = some v
    ∧ Val.inject j (ls (S sl ofs ty)) v := by
  obtain ⟨_, E, F, _, H⟩ := H
  obtain ⟨v, U, V⟩ := H ofs ty hofs hbound halign
  refine ⟨v, ?_, V⟩
  have := typesize_pos ty
  simp only [Mach.load_stack, offset_ptr_zero, Mem.loadv]
  rw [unsigned_repr_frame (by omega) (by omega)]
  exact U

theorem set_location {j : meminj} {sp : block} {pos bound : Int}
    {sl : slot} {ls : Linear.locset} {P : massert} {ofs : Int} {ty : AST.typ}
    {v v' : val} {m : Mem.mem}
    (H : m |= contains_locations j sp pos bound sl ls ** P)
    (hofs : 0 ≤ ofs) (hbound : ofs + typesize ty ≤ bound)
    (halign : typealign ty ∣ ofs) (hinj : Val.inject j v v') :
    ∃ m',
       Mach.store_stack m (Vptr sp Ptrofs.zero) ty (Ptrofs.repr (pos + 4 * ofs)) v' = some m'
    ∧ m' |= contains_locations j sp pos bound sl (Locmap.set (S sl ofs ty) v ls) ** P := by
  obtain ⟨⟨D, E, F, G, H⟩, B, C⟩ := H
  obtain ⟨m', STORE⟩ := Mem.valid_access_store _ _ _ _ v'
    (valid_access_location m sp pos bound ofs ty Memtype.permission.Writable D G hofs hbound halign)
  have hsz := typesize_pos ty
  refine ⟨m', ?_, ?_⟩
  · simp only [Mach.store_stack, offset_ptr_zero, Mem.storev]
    rw [unsigned_repr_frame (by omega) (by omega)]
    exact STORE
  refine ⟨⟨D, E, F, fun i hi => Mem.perm_store_1 STORE _ _ _ _ (G i hi), ?_⟩, ?_, ?_⟩
  · intro ofs0 ty0 A0 B0 C0
    by_cases heq : S sl ofs ty = .S sl ofs0 ty0
    · cases heq
      refine ⟨Val.load_result (AST.chunk_of_type ty) v', ?_, ?_⟩
      · exact Mem.load_store_similar_2 STORE _ rfl (Int.le_refl _) rfl
      · rw [Locmap.gss]
        exact Val.load_result_inject _ _ _ _ hinj
    · by_cases hdiff : Loc.diff (.S sl ofs ty) (.S sl ofs0 ty0)
      · obtain ⟨v0, X, Y⟩ := H ofs0 ty0 A0 B0 C0
        refine ⟨v0, ?_, ?_⟩
        · rw [← X]
          apply Mem.load_store_other STORE
          rcases hdiff with hslot | hleft | hright
          · exact Or.inl (fun _ => hslot rfl)
          · exact Or.inr (Or.inr (by rw [size_type_chunk, typesize_typesize]; omega))
          · exact Or.inr (Or.inl (by rw [size_type_chunk, typesize_typesize]; omega))
        · rw [Locations.Locmap.gso _ _ _ _ hdiff]
          exact Y
      · obtain ⟨v'', LOAD⟩ := Mem.valid_access_load m' (AST.chunk_of_type ty0) sp (pos + 4 * ofs0)
          (Mem.store_valid_access_1 STORE _ _ _ _
            (valid_access_location m sp pos bound ofs0 ty0 Memtype.permission.Readable D G A0 B0 C0))
        refine ⟨v'', LOAD, ?_⟩
        rw [show Locmap.set (.S sl ofs ty) v ls (.S sl ofs0 ty0) = .Vundef by
          simp [Locmap.set, heq, hdiff]]
        exact Val.val_inject_undef _
  · apply P.m_invar m m' B
    apply Mem.store_unchanged_on _ _ _ _ _ _ _ STORE
    intro i hi hP
    rw [size_type_chunk, typesize_typesize] at hi
    exact C sp i ⟨rfl, by omega, by omega⟩ hP
  · exact C

theorem initial_locations {j : meminj} {sp : block} {pos bound : Int}
    {P : massert} {sl : slot} {ls : Linear.locset} {m : Mem.mem}
    (H : m |= range sp pos (pos + 4 * bound) ** P)
    (halign : 8 ∣ pos)
    (hundef : ∀ ofs ty, ls (S sl ofs ty) = Vundef) :
    m |= contains_locations j sp pos bound sl ls ** P := by
  obtain ⟨⟨A, B, C⟩, D, E⟩ := H
  refine ⟨⟨halign, A, B, fun i hi => C i Memtype.perm_kind.Cur Memtype.permission.Freeable hi, ?_⟩, D, fun bk o h1 h2 => E bk o h1 h2⟩
  intro ofs ty hofs hbound htyAlign
  obtain ⟨v, LOAD⟩ := Mem.valid_access_load m (AST.chunk_of_type ty) sp (pos + 4 * ofs)
    (valid_access_location m sp pos bound ofs ty Memtype.permission.Readable halign
      (fun i hi => C i Memtype.perm_kind.Cur Memtype.permission.Freeable hi) hofs hbound htyAlign)
  refine ⟨v, LOAD, ?_⟩
  rw [hundef]
  exact Val.val_inject_undef _

-- Lean: `Val.lessdef v1 v2 → Val.inject j v2 v3 → Val.inject j v1 v3` (Rocq: `inv H` inline).
private theorem lessdefInjectLeft {j : meminj} {v1 v2 v3 : val}
    (h1 : Val.lessdef v1 v2) (h2 : Val.inject j v2 v3) : Val.inject j v1 v3 := by
  cases h1 with
  | lessdef_refl => exact h2
  | lessdef_undef => exact Val.val_inject_undef _

theorem contains_locations_exten {j : meminj} {sp : block}
    {pos bound : Int} {sl : slot} {ls ls' : Linear.locset}
    (H : ∀ ofs ty, Val.lessdef (ls' (S sl ofs ty)) (ls (S sl ofs ty))) :
    massert_imp (contains_locations j sp pos bound sl ls)
                (contains_locations j sp pos bound sl ls') := by
  refine ⟨?_, fun _ _ h => h⟩
  intro m ⟨A, B, C, D, E⟩
  refine ⟨A, B, C, D, ?_⟩
  intro ofs ty hofs hbound halign
  obtain ⟨v, U, V⟩ := E ofs ty hofs hbound halign
  exact ⟨v, U, lessdefInjectLeft (H ofs ty) V⟩

theorem contains_locations_incr {j j' : meminj} {sp : block}
    {pos bound : Int} {sl : slot} {ls : Linear.locset}
    (H : inject_incr j j') :
    massert_imp (contains_locations j sp pos bound sl ls)
                (contains_locations j' sp pos bound sl ls) := by
  refine ⟨?_, fun _ _ h => h⟩
  intro m ⟨A, B, C, D, E⟩
  refine ⟨A, B, C, D, ?_⟩
  intro ofs ty hofs hbound halign
  obtain ⟨v, U, V⟩ := E ofs ty hofs hbound halign
  exact ⟨v, U, val_inject_incr _ _ _ _ H V⟩
/-- `contains_callee_saves j sp pos rl ls` is a memory assertion that holds
  if block `sp`, starting at offset `pos`, contains the values of the
  callee-save registers `rl` as given by the location map `ls`,
  up to the memory injection `j`.  The memory layout of the registers in `rl`
  is the same as that implemented by `save_callee_save_rec`. -/
def contains_callee_saves (j : meminj) (sp : block) (pos : Int) (rl : List mreg)
    (ls : Linear.locset) : massert :=
  match rl with
  | [] => pure True
  | r :: rl =>
      let ty := mreg_type r
      let sz := AST.typesize ty
      let pos1 := align pos sz
      contains (AST.chunk_of_type ty) sp pos1 (fun v => Val.inject j (ls (R r)) v)
      ** contains_callee_saves j sp (pos1 + sz) rl ls

theorem contains_callee_saves_incr :
    ∀ j j' sp ls,
    inject_incr j j' →
    ∀ rl pos,
    massert_imp (contains_callee_saves j sp pos rl ls)
                (contains_callee_saves j' sp pos rl ls) := by
  intro j j' sp ls H rl
  induction rl with
  | nil => intro pos; exact massert_imp_refl _
  | cons r1 rl ih =>
      intro pos
      apply sepconj_morph_1 _ _ _ _ _ (ih _)
      apply contains_imp
      intro v hv
      exact val_inject_incr _ _ _ _ H hv

theorem contains_callee_saves_exten :
    ∀ j sp ls ls' rl pos,
    (∀ r, r ∈ rl → ls' (R r) = ls (R r)) →
    massert_eqv (contains_callee_saves j sp pos rl ls)
                (contains_callee_saves j sp pos rl ls') := by
  intro j sp ls ls' rl
  induction rl with
  | nil => intro pos _; exact massert_eqv_refl _
  | cons r1 rl ih =>
      intro pos H
      apply sepconj_morph_2 _ _ _ _ _ (ih _ (fun r hr => H r (List.mem_cons_of_mem _ hr)))
      simp only [H r1 List.mem_cons_self]
      exact massert_eqv_refl _

-- Lean: the value of the first register of a `contains_callee_saves` assertion (Rocq: inline).
private theorem containsCalleeSavesHead {inj : meminj} {stackBlock : block}
    {pos : Int} {reg : mreg} {regs : List mreg} {locs : Linear.locset}
    {m : Mem.mem} {P : massert}
    (h : m |= contains_callee_saves inj stackBlock pos (reg :: regs) locs ** P) :
    ∃ value,
      Mach.load_stack m (.Vptr stackBlock Ptrofs.zero) (mreg_type reg)
          (Ptrofs.repr (align pos (AST.typesize (mreg_type reg)))) = some value ∧
      Val.inject inj (locs (.R reg)) value :=
  contains_get_stack _ _ _ _ _ h.1.1

variable (f) in
/-- Separation logic assertions describing the stack frame at `sp`.
  It must contain:
  - the values of the `Local` stack slots of `ls`, as per `contains_locations`
  - the values of the `Outgoing` stack slots of `ls`, as per `contains_locations`
  - the `parent` pointer representing the back link to the caller's frame
  - the `retaddr` pointer representing the saved return address
  - the initial values of the used callee-save registers as given by `ls0`,
    as per `contains_callee_saves`.

In addition, we use a nonseparating conjunction to record the fact that
we have full access rights on the stack frame, except the part that
represents the Linear stack data. -/
def frame_contents_1 (j: meminj) (sp: block) (ls ls0: Linear.locset) (parent retaddr: val) :=
    contains_locations j sp (fe).fe_ofs_local (b).bound_local Local ls
 ** contains_locations j sp fe_ofs_arg (b).bound_outgoing Outgoing ls
 ** hasvalue .Mptr sp (fe).fe_ofs_link parent
 ** hasvalue .Mptr sp (fe).fe_ofs_retaddr retaddr
 ** contains_callee_saves j sp (fe).fe_ofs_callee_save (b).used_callee_save ls0

variable (f) in
def frame_contents (j: meminj) (sp: block) (ls ls0: Linear.locset) (parent retaddr: val) :=
  mconj (frame_contents_1 f j sp ls ls0 parent retaddr)
        (range sp 0 (fe).fe_stack_data **
         range sp ((fe).fe_stack_data + (b).bound_stack_data) (fe).fe_size)

/-- Accessing components of the frame. -/
theorem frame_get_local :
    ∀ ofs ty j sp ls ls0 parent retaddr m P,
    m |= frame_contents f j sp ls ls0 parent retaddr ** P →
    slot_within_bounds b Local ofs ty → slot_valid f Local ofs ty = true →
    ∃ v,
       Mach.load_stack m (Vptr sp Ptrofs.zero) ty (Ptrofs.repr (offset_local fe ofs)) = some v
    ∧ Val.inject j (ls (S Local ofs ty)) v := by
  intro ofs ty j sp ls ls0 parent retaddr m P H H0 H1
  simp only [slot_valid, Bool.and_eq_true, decide_eq_true_eq] at H1
  exact get_location (mconj_proj1 _ _ _ _ H).1.1 H1.1 H0 H1.2

theorem frame_get_outgoing :
    ∀ ofs ty j sp ls ls0 parent retaddr m P,
    m |= frame_contents f j sp ls ls0 parent retaddr ** P →
    slot_within_bounds b Outgoing ofs ty → slot_valid f Outgoing ofs ty = true →
    ∃ v,
       Mach.load_stack m (Vptr sp Ptrofs.zero) ty (Ptrofs.repr (offset_arg ofs)) = some v
    ∧ Val.inject j (ls (S Outgoing ofs ty)) v := by
  intro ofs ty j sp ls ls0 parent retaddr m P H H0 H1
  simp only [slot_valid, Bool.and_eq_true, decide_eq_true_eq] at H1
  exact get_location (mconj_proj1 _ _ _ _ H).1.2.1.1 H1.1 H0 H1.2

theorem frame_get_parent :
    ∀ j sp ls ls0 parent retaddr m P,
    m |= frame_contents f j sp ls ls0 parent retaddr ** P →
    Mach.load_stack m (Vptr sp Ptrofs.zero) AST.Tptr (Ptrofs.repr (fe).fe_ofs_link) = some parent := by
  intro j sp ls ls0 parent retaddr m P H
  have H' := (mconj_proj1 _ _ _ _ H).1.2.1.2.1.1
  rw [← AST.chunk_of_Tptr] at H'
  exact hasvalue_get_stack _ _ _ _ _ H'

theorem frame_get_retaddr :
    ∀ j sp ls ls0 parent retaddr m P,
    m |= frame_contents f j sp ls ls0 parent retaddr ** P →
    Mach.load_stack m (Vptr sp Ptrofs.zero) AST.Tptr (Ptrofs.repr (fe).fe_ofs_retaddr) = some retaddr := by
  intro j sp ls ls0 parent retaddr m P H
  have H' := (mconj_proj1 _ _ _ _ H).1.2.1.2.1.2.1.1
  rw [← AST.chunk_of_Tptr] at H'
  exact hasvalue_get_stack _ _ _ _ _ H'

-- Lean: the two `range` assertions of a frame survive a store (Rocq: `sep_preserved` and
-- `range_preserved` inline).
private theorem frameRangesStore {j : meminj} {sp : block} {ls ls0 ls' : Linear.locset}
    {parent retaddr : val} {m m' : Mem.mem} {P : massert}
    (hold : m |= frame_contents f j sp ls ls0 parent retaddr ** P)
    (hnew : m' |= frame_contents_1 f j sp ls' ls0 parent retaddr ** P)
    (hperm : ∀ i k p, Mem.perm m sp i k p → Mem.perm m' sp i k p) :
    m' |= frame_contents f j sp ls' ls0 parent retaddr ** P := by
  apply frame_mconj _ _ _ _ _ _ hold hnew
  apply sep_preserved _ _ _ _ (sep_proj1 _ _ _ (mconj_proj2 _ _ _ _ hold))
  · intro h; exact range_preserved _ _ _ _ _ h (fun i k p _ => hperm i k p)
  · intro h; exact range_preserved _ _ _ _ _ h (fun i k p _ => hperm i k p)

/-- Assigning a `Local` or `Outgoing` stack slot. -/
theorem frame_set_local :
    ∀ ofs ty v v' j sp ls ls0 parent retaddr m P,
    m |= frame_contents f j sp ls ls0 parent retaddr ** P →
    slot_within_bounds b Local ofs ty → slot_valid f Local ofs ty = true →
    Val.inject j v v' →
    ∃ m',
       Mach.store_stack m (Vptr sp Ptrofs.zero) ty (Ptrofs.repr (offset_local fe ofs)) v' = some m'
    ∧ m' |= frame_contents f j sp (Locmap.set (S Local ofs ty) v ls) ls0 parent retaddr ** P := by
  intro ofs ty v v' j sp ls ls0 parent retaddr m P H H0 H1 H2
  have SEP := (sep_assoc _ _ _).1.1 m (mconj_proj1 _ _ _ _ H)
  simp only [slot_valid, Bool.and_eq_true, decide_eq_true_eq] at H1
  obtain ⟨m', A, B⟩ := set_location SEP H1.1 H0 H1.2 H2
  refine ⟨m', A, frameRangesStore H ((sep_assoc _ _ _).2.1 m' B) ?_⟩
  intro i k p hp
  simp only [Mach.store_stack, offset_ptr_zero, Mem.storev] at A
  exact Mem.perm_store_1 A _ _ _ _ hp

theorem frame_set_outgoing :
    ∀ ofs ty v v' j sp ls ls0 parent retaddr m P,
    m |= frame_contents f j sp ls ls0 parent retaddr ** P →
    slot_within_bounds b Outgoing ofs ty → slot_valid f Outgoing ofs ty = true →
    Val.inject j v v' →
    ∃ m',
       Mach.store_stack m (Vptr sp Ptrofs.zero) ty (Ptrofs.repr (offset_arg ofs)) v' = some m'
    ∧ m' |= frame_contents f j sp (Locmap.set (S Outgoing ofs ty) v ls) ls0 parent retaddr ** P := by
  intro ofs ty v v' j sp ls ls0 parent retaddr m P H H0 H1 H2
  have SEP := (sep_swap _ _ _).1.1 m (sep_imp _ _ _ _ _ ((sep_assoc _ _ _).1.1 m
    (mconj_proj1 _ _ _ _ H)) (massert_imp_refl _) (sep_assoc _ _ _).1)
  simp only [slot_valid, Bool.and_eq_true, decide_eq_true_eq] at H1
  obtain ⟨m', A, B⟩ := set_location SEP H1.1 H0 H1.2 H2
  refine ⟨m', A, frameRangesStore H ((sep_assoc _ _ _).2.1 m' (sep_imp _ _ _ _ _
    ((sep_swap _ _ _).2.1 m' B) (massert_imp_refl _) (sep_assoc _ _ _).2)) ?_⟩
  intro i k p hp
  simp only [Mach.store_stack, offset_ptr_zero, Mem.storev] at A
  exact Mem.perm_store_1 A _ _ _ _ hp

/-- Invariance by change of location maps. -/
theorem frame_contents_exten :
    ∀ ls ls0 ls' ls0' j sp parent retaddr P m,
    (∀ ofs ty, Val.lessdef (ls' (S Local ofs ty)) (ls (S Local ofs ty))) →
    (∀ ofs ty, Val.lessdef (ls' (S Outgoing ofs ty)) (ls (S Outgoing ofs ty))) →
    (∀ r, r ∈ (b).used_callee_save → ls0' (R r) = ls0 (R r)) →
    m |= frame_contents f j sp ls ls0 parent retaddr ** P →
    m |= frame_contents f j sp ls' ls0' parent retaddr ** P := by
  intro ls ls0 ls' ls0' j sp parent retaddr P m H H0 H1 H2
  refine sep_imp _ _ _ _ _ H2 ?_ (massert_imp_refl _)
  apply mconj_morph_1 _ _ _ _ _ (massert_imp_refl _)
  apply sepconj_morph_1 _ _ _ _ (contains_locations_exten H)
  apply sepconj_morph_1 _ _ _ _ (contains_locations_exten H0)
  apply sepconj_morph_1 _ _ _ _ (massert_imp_refl _)
  apply sepconj_morph_1 _ _ _ _ (massert_imp_refl _)
  exact (contains_callee_saves_exten _ _ ls0 ls0' _ _ H1).1

-- Lean: `frame_contents_exten` with the same `ls0` (the former statement, with named arguments).
private theorem frameContentsExtenSep {inj : meminj}
    {stackBlock : block} {locs locs' entryLocs : Linear.locset}
    {parent retaddr : val} {P : massert} {m : Mem.mem}
    (hlocal : ∀ ofs ty, Val.lessdef (locs' (.S .Local ofs ty)) (locs (.S .Local ofs ty)))
    (houtgoing : ∀ ofs ty, Val.lessdef (locs' (.S .Outgoing ofs ty))
      (locs (.S .Outgoing ofs ty)))
    (h : m |= frame_contents f inj stackBlock locs entryLocs parent retaddr ** P) :
    m |= frame_contents f inj stackBlock locs' entryLocs parent retaddr ** P :=
  frame_contents_exten _ _ _ _ _ _ _ _ _ _ hlocal houtgoing (fun _ _ => rfl) h

/-- Invariance by assignment to registers. -/
theorem frame_set_reg :
    ∀ r v j sp ls ls0 parent retaddr m P,
    m |= frame_contents f j sp ls ls0 parent retaddr ** P →
    m |= frame_contents f j sp (Locmap.set (R r) v ls) ls0 parent retaddr ** P := by
  intro r v j sp ls ls0 parent retaddr m P H
  apply frame_contents_exten ls ls0 _ ls0 _ _ _ _ _ _ _ _ (fun _ _ => rfl) H
  · intro ofs ty
    rw [Locations.Locmap.gso _ _ _ _ (by simp [Loc.diff])]
    exact Val.lessdef_refl _
  · intro ofs ty
    rw [Locations.Locmap.gso _ _ _ _ (by simp [Loc.diff])]
    exact Val.lessdef_refl _

theorem frame_undef_regs :
    ∀ j sp ls ls0 parent retaddr m P rl,
    m |= frame_contents f j sp ls ls0 parent retaddr ** P →
    m |= frame_contents f j sp (LTL.undef_regs rl ls) ls0 parent retaddr ** P := by
  intro j sp ls ls0 parent retaddr m P rl
  induction rl generalizing ls with
  | nil => intro h; exact h
  | cons r rl ih =>
      intro h
      exact frame_set_reg _ _ _ _ _ _ _ _ _ _ (ih ls h)

theorem frame_set_regpair :
    ∀ j sp ls0 parent retaddr m P p v ls,
    m |= frame_contents f j sp ls ls0 parent retaddr ** P →
    m |= frame_contents f j sp (Locmap.setpair p v ls) ls0 parent retaddr ** P := by
  intro j sp ls0 parent retaddr m P p v ls H
  cases p with
  | One r => exact frame_set_reg _ _ _ _ _ _ _ _ _ _ H
  | Twolong hi lo =>
      exact frame_set_reg _ _ _ _ _ _ _ _ _ _ (frame_set_reg _ _ _ _ _ _ _ _ _ _ H)

theorem frame_set_res :
    ∀ j sp ls0 parent retaddr m P res v ls,
    m |= frame_contents f j sp ls ls0 parent retaddr ** P →
    m |= frame_contents f j sp (Locmap.setres res v ls) ls0 parent retaddr ** P := by
  intro j sp ls0 parent retaddr m P res
  induction res with
  | BR r => intro v ls h; exact frame_set_reg _ _ _ _ _ _ _ _ _ _ h
  | BR_none => intro v ls h; exact h
  | BR_splitlong hi lo ihHi ihLo =>
      intro v ls h
      exact ihLo _ _ (ihHi _ _ h)

/-- Invariance by change of memory injection. -/
theorem frame_contents_incr :
    ∀ j sp ls ls0 parent retaddr m P j',
    m |= frame_contents f j sp ls ls0 parent retaddr ** P →
    inject_incr j j' →
    m |= frame_contents f j' sp ls ls0 parent retaddr ** P := by
  intro j sp ls ls0 parent retaddr m P j' H H0
  refine sep_imp _ _ _ _ _ H ?_ (massert_imp_refl _)
  apply mconj_morph_1 _ _ _ _ _ (massert_imp_refl _)
  apply sepconj_morph_1 _ _ _ _ (contains_locations_incr H0)
  apply sepconj_morph_1 _ _ _ _ (contains_locations_incr H0)
  apply sepconj_morph_1 _ _ _ _ (massert_imp_refl _)
  apply sepconj_morph_1 _ _ _ _ (massert_imp_refl _)
  exact contains_callee_saves_incr _ _ _ _ H0 _ _

-- Lean: `frame_contents_incr` as an implication between assertions, used under other frames.
private theorem frameContentsIncrImp {j j' : meminj} {sp : block} {ls ls0 : Linear.locset}
    {parent retaddr : val} (H0 : inject_incr j j') :
    massert_imp (frame_contents f j sp ls ls0 parent retaddr)
                (frame_contents f j' sp ls ls0 parent retaddr) := by
  apply mconj_morph_1 _ _ _ _ _ (massert_imp_refl _)
  apply sepconj_morph_1 _ _ _ _ (contains_locations_incr H0)
  apply sepconj_morph_1 _ _ _ _ (contains_locations_incr H0)
  apply sepconj_morph_1 _ _ _ _ (massert_imp_refl _)
  apply sepconj_morph_1 _ _ _ _ (massert_imp_refl _)
  exact contains_callee_saves_incr _ _ _ _ H0 _ _

/-! # Agreement between location sets and Mach states -/

/-- Agreement with Mach register states -/
def agree_regs (inj : meminj) (locs : Linear.locset) (regs : Mach.regset) : Prop :=
  ∀ reg, Val.inject inj (locs (.R reg)) (regs reg)

variable (f) in
/-- Agreement over locations -/
structure agree_locs (ls ls0: Linear.locset) : Prop where
  mk_agree_locs ::

    /-- Unused registers have the same value as in the caller -/
    agree_unused_reg:
       ∀ r, ¬(mreg_within_bounds b r) → ls (R r) = ls0 (R r)

    /-- Incoming stack slots have the same value as the
        corresponding Outgoing stack slots in the caller -/
    agree_incoming:
       ∀ ofs ty,
       S Incoming ofs ty ∈ AST.regs_of_rpairs (loc_parameters f.fn_sig) →
       ls (S Incoming ofs ty) = ls0 (S Outgoing ofs ty)

/-! ## Properties of `agree_regs`. -/

/-- Values of registers -/
theorem agree_reg {inj : meminj} {locs : Linear.locset} {regs : Mach.regset}
    (h : agree_regs inj locs regs) (reg : mreg) :
    Val.inject inj (locs (.R reg)) (regs reg) := h reg

theorem agree_reglist {inj : meminj} {locs : Linear.locset} {regs : Mach.regset}
    (h : agree_regs inj locs regs) (list : List mreg) :
    Val.inject_list inj (Linear.reglist locs list) (Mach.reglist regs list) := by
  induction list with
  | nil => exact .inject_list_nil
  | cons reg rest ih => exact .inject_list_cons (h reg) ih

-- Rocq: Hint Resolve agree_reg agree_reglist: stacking.

/-- Preservation under assignments of machine registers. -/
theorem agree_regs_set_reg {inj : meminj} {locs : Linear.locset}
    {regs : Mach.regset} {reg : mreg} {value targetValue : val}
    (hregs : agree_regs inj locs regs) (hvalue : Val.inject inj value targetValue) :
    agree_regs inj (Locmap.set (.R reg) value locs)
      (Mach.Regmap.set reg targetValue regs) := by
  intro other
  by_cases heq : other = reg
  · subst other
    simpa using hvalue
  · rw [Mach.Regset.getSetOther heq]
    rw [Locations.Locmap.gso _ _ _ _ (by simpa [Loc.diff] using Ne.symm heq)]
    exact hregs other

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem hiwordInject {inj : meminj} {value targetValue : val}
    (h : Val.inject inj value targetValue) :
    Val.inject inj (Val.hiword value) (Val.hiword targetValue) := by
  cases h <;> simp [Val.hiword] <;> first | constructor | exact .val_inject_undef _

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem lowordInject {inj : meminj} {value targetValue : val}
    (h : Val.inject inj value targetValue) :
    Val.inject inj (Val.loword value) (Val.loword targetValue) := by
  cases h <;> simp [Val.loword] <;> first | constructor | exact .val_inject_undef _

theorem agree_regs_set_pair {inj : meminj} {pair : AST.rpair mreg}
    {value targetValue : val} {locs : Linear.locset} {regs : Mach.regset}
    (hregs : agree_regs inj locs regs) (hvalue : Val.inject inj value targetValue) :
    agree_regs inj (Locmap.setpair pair value locs)
      (Mach.set_pair pair targetValue regs) := by
  cases pair with
  | One reg => exact agree_regs_set_reg hregs hvalue
  | Twolong hi lo =>
      exact agree_regs_set_reg (agree_regs_set_reg hregs (hiwordInject hvalue))
        (lowordInject hvalue)

theorem agree_regs_set_res {inj : meminj} {result : AST.builtin_res mreg}
    {value targetValue : val} {locs : Linear.locset} {regs : Mach.regset}
    (hregs : agree_regs inj locs regs) (hvalue : Val.inject inj value targetValue) :
    agree_regs inj (Locmap.setres result value locs)
      (Mach.set_res result targetValue regs) := by
  induction result generalizing locs regs value targetValue with
  | BR reg => exact agree_regs_set_reg hregs hvalue
  | BR_none => exact hregs
  | BR_splitlong hi lo ihHi ihLo =>
      exact ihLo (ihHi hregs (hiwordInject hvalue)) (lowordInject hvalue)

theorem agree_regs_exten {inj : meminj} {locs locs' : Linear.locset}
    {regs regs' : Mach.regset} (hregs : agree_regs inj locs regs)
    (hchange : ∀ reg, locs' (.R reg) = .Vundef ∨
      locs' (.R reg) = locs (.R reg) ∧ regs' reg = regs reg) :
    agree_regs inj locs' regs' := by
  intro reg
  rcases hchange reg with h | ⟨hl, hr⟩
  · rw [h]
    exact .val_inject_undef _
  · rw [hl, hr]
    exact hregs reg

-- Lean: fact on `LTL.undef_regs` and `agree_locs` (Rocq: proved inline).
private theorem ltlUndefRegsSame {reg : mreg} {list : List mreg}
    {locs : Linear.locset} (hmem : reg ∈ list) :
    LTL.undef_regs list locs (.R reg) = .Vundef := by
  induction list generalizing locs with
  | nil => contradiction
  | cons head rest ih =>
      simp only [LTL.undef_regs]
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp
      · by_cases heq : head = reg
        · subst head; simp
        · rw [Locations.Locmap.gso _ _ _ _ (by simpa [Loc.diff] using heq)]
          exact ih htail

-- Lean: fact on `LTL.undef_regs` and `agree_locs` (Rocq: proved inline).
private theorem ltlUndefRegsOther {reg : mreg} {list : List mreg}
    {locs : Linear.locset} (hnot : reg ∉ list) :
    LTL.undef_regs list locs (.R reg) = locs (.R reg) := by
  induction list generalizing locs with
  | nil => rfl
  | cons head rest ih =>
      simp only [List.mem_cons, not_or] at hnot
      simp only [LTL.undef_regs]
      rw [Locations.Locmap.gso _ _ _ _ (by simpa [Loc.diff] using Ne.symm hnot.1), ih hnot.2]

theorem agree_regs_undef_regs {inj : meminj} {list : List mreg}
    {locs : Linear.locset} {regs : Mach.regset}
    (hregs : agree_regs inj locs regs) :
    agree_regs inj (LTL.undef_regs list locs) (Mach.undef_regs list regs) := by
  intro reg
  by_cases hmem : reg ∈ list
  · rw [ltlUndefRegsSame hmem, Mach.undef_regs_same reg list regs hmem]
    exact .val_inject_undef _
  · rw [ltlUndefRegsOther hmem, Mach.undef_regs_other reg list regs hmem]
    exact hregs reg

theorem agree_regs_undef_caller_save_regs {inj : meminj} {locs : Linear.locset}
    {regs : Mach.regset} (hregs : agree_regs inj locs regs) :
    agree_regs inj (LTL.undef_caller_save_regs locs) (Mach.undef_caller_save_regs regs) := by
  intro reg
  cases hcallee : is_callee_save reg with
  | false =>
      simpa [LTL.undef_caller_save_regs, Mach.undef_caller_save_regs, hcallee] using
        (Val.val_inject_undef .Vundef : Val.inject inj .Vundef .Vundef)
  | true =>
      simpa [LTL.undef_caller_save_regs, Mach.undef_caller_save_regs, hcallee] using
        hregs reg

/-- Preservation under assignment of stack slot -/
theorem agree_regs_set_slot {inj : meminj} {locs : Linear.locset}
    {regs : Mach.regset} {slot : slot} {ofs : Int} {ty : AST.typ} {value : val}
    (hregs : agree_regs inj locs regs) :
    agree_regs inj (Locmap.set (.S slot ofs ty) value locs) regs := by
  intro reg
  rw [Locations.Locmap.gso _ _ _ _ (by simp [Loc.diff])]
  exact hregs reg

/-- Preservation by increasing memory injections -/
theorem agree_regs_inject_incr {inj inj' : meminj} {locs : Linear.locset}
    {regs : Mach.regset} (hregs : agree_regs inj locs regs)
    (hincr : inject_incr inj inj') : agree_regs inj' locs regs := by
  intro reg
  exact val_inject_incr _ _ _ _ hincr (hregs reg)

/-- Preservation at function entry. -/
theorem agree_regs_call_regs {inj : meminj} {locs : Linear.locset}
    {regs : Mach.regset} (hregs : agree_regs inj locs regs) :
    agree_regs inj (LTL.call_regs locs) regs := by
  intro reg
  exact hregs reg

/-! ## Properties of `agree_locs` -/

/-- Preservation under assignment of machine register. -/
theorem agree_locs_set_reg
    {locs entryLocs : Linear.locset} {reg : mreg} {value : val}
    (hlocs : agree_locs f locs entryLocs)
    (hbound : mreg_within_bounds b reg) :
    agree_locs f (Locmap.set (.R reg) value locs) entryLocs := by
  constructor
  · intro other houtside
    rw [Locations.Locmap.gso]
    · exact hlocs.agree_unused_reg other houtside
    · simp only [Loc.diff]
      intro heq
      subst other
      exact houtside hbound
  · intro ofs ty hparam
    rw [Locations.Locmap.gso _ _ _ _ (by simp [Loc.diff])]
    exact hlocs.agree_incoming ofs ty hparam

theorem caller_save_reg_within_bounds :
    ∀ r,
    is_callee_save r = false → mreg_within_bounds b r := by
  intro r hcaller hcallee
  rw [hcaller] at hcallee
  contradiction

theorem agree_locs_set_pair
    {locs entryLocs : Linear.locset} {pair : AST.rpair mreg} {value : val}
    (hlocs : agree_locs f locs entryLocs)
    (hcaller : (AST.forall_rpair (fun reg => is_callee_save reg = false) pair)) :
    agree_locs f (Locmap.setpair pair value locs) entryLocs := by
  cases pair with
  | One reg => exact agree_locs_set_reg hlocs (caller_save_reg_within_bounds _ hcaller)
  | Twolong hi lo =>
      exact agree_locs_set_reg
        (agree_locs_set_reg hlocs (caller_save_reg_within_bounds _ hcaller.1))
        (caller_save_reg_within_bounds _ hcaller.2)

theorem agree_locs_set_res
    {locs entryLocs : Linear.locset} {result : AST.builtin_res mreg} {value : val}
    (hlocs : agree_locs f locs entryLocs)
    (hbound : ∀ reg, reg ∈ AST.params_of_builtin_res result →
      mreg_within_bounds b reg) :
    agree_locs f (Locmap.setres result value locs) entryLocs := by
  induction result generalizing locs value with
  | BR reg => exact agree_locs_set_reg hlocs (hbound reg (by simp [AST.params_of_builtin_res, AST.params_of_builtin_res]))
  | BR_none => exact hlocs
  | BR_splitlong hi lo ihHi ihLo =>
      apply ihLo
      · apply ihHi hlocs
        intro reg hreg
        exact hbound reg (List.mem_append_left _ hreg)
      · intro reg hreg
        exact hbound reg (List.mem_append_right _ hreg)

theorem agree_locs_undef_regs
    {locs entryLocs : Linear.locset} {regs : List mreg}
    (hlocs : agree_locs f locs entryLocs)
    (hbound : ∀ reg, reg ∈ regs → mreg_within_bounds b reg) :
    agree_locs f (LTL.undef_regs regs locs) entryLocs := by
  induction regs generalizing locs with
  | nil => exact hlocs
  | cons reg rest ih =>
      exact agree_locs_set_reg (ih hlocs (fun other hmem => hbound other (by simp [hmem])))
        (hbound reg (by simp))

theorem agree_locs_undef_locs_1 :
    ∀ ls0 regs ls,
    agree_locs f ls ls0 →
    (∀ r, r ∈ regs → is_callee_save r = false) →
    agree_locs f (LTL.undef_regs regs ls) ls0 := by
  intro ls0 regs ls h hcs
  exact agree_locs_undef_regs h (fun r hr => caller_save_reg_within_bounds _ (hcs r hr))

theorem agree_locs_undef_locs :
    ∀ ls0 regs ls,
    agree_locs f ls ls0 →
    regs.any is_callee_save = false →
    agree_locs f (LTL.undef_regs regs ls) ls0 := by
  intro ls0 regs ls h hcs
  apply agree_locs_undef_locs_1 _ _ _ h
  intro r hr
  have := (List.any_eq_false.mp hcs) r hr
  simpa using this

-- Lean: fact on `LTL.undef_regs` and `agree_locs` (Rocq: proved inline).
private theorem agreeLocsUndefCallerSaved
    {locs entryLocs : Linear.locset} {regs : List mreg}
    (hlocs : agree_locs f locs entryLocs)
    (hnocallee : regs.any is_callee_save = false) :
    agree_locs f (LTL.undef_regs regs locs) entryLocs := by
  apply agree_locs_undef_regs hlocs
  intro reg hmem
  apply caller_save_reg_within_bounds _
  have hnot := (List.any_eq_false.mp hnocallee) reg hmem
  cases h : is_callee_save reg
  · rfl
  · exact False.elim (hnot h)

/-- Preservation by assignment to local slot -/
theorem agree_locs_set_slot
    {locs entryLocs : Linear.locset} {slot : slot} {ofs : Int} {ty : AST.typ}
    {value : val} (hlocs : agree_locs f locs entryLocs)
    (hwritable : slot_writable slot = true) :
    agree_locs f (Locmap.set (.S slot ofs ty) value locs) entryLocs := by
  constructor
  · intro reg houtside
    rw [Locations.Locmap.gso _ _ _ _ (by simp [Loc.diff])]
    exact hlocs.agree_unused_reg reg houtside
  · intro otherOfs otherTy hparam
    rw [Locations.Locmap.gso]
    · exact hlocs.agree_incoming otherOfs otherTy hparam
    · simp only [Loc.diff]
      left
      cases slot <;> simp [slot_writable] at hwritable ⊢

/-- Preservation at return points (when `ls` is changed but not `ls0`). -/
theorem agree_locs_return
    {locs entryLocs returned : Linear.locset}
    (hlocs : agree_locs f locs entryLocs)
    (hcallee : agree_callee_save returned locs) :
    agree_locs f returned entryLocs := by
  constructor
  · intro reg houtside
    have hc : is_callee_save reg = true := by
      cases h : is_callee_save reg
      · exact False.elim (houtside (caller_save_reg_within_bounds _ h))
      · rfl
    rw [hcallee (.R reg) (by simp [callee_save_loc, hc])]
    exact hlocs.agree_unused_reg reg houtside
  · intro ofs ty hparam
    rw [hcallee (.S .Incoming ofs ty) (by simp [callee_save_loc])]
    exact hlocs.agree_incoming ofs ty hparam

/-! ## Memory assertion for a family of Linear stack locations -/

/-! ## Properties of destroyed registers. -/

def no_callee_saves (l: List mreg) : Prop :=
  l.any is_callee_save = false

-- Rocq: Ltac ByCases (case analysis on the arguments, then `reflexivity`).

-- Rocq: Ltac ByCases := reflexivity || match goal with | |- no_callee_saves (match ?x with _ => _ end) => destruct x; ByCases | _ => idtac end.

-- Lean: register-class fact of the destroyed registers (Rocq: `destroyed_by_*_caller_save` by `decide`).
private theorem destroyedByOpCallerSave (op : Op.operation) :
    (destroyed_by_op op).any is_callee_save = false := by
  cases op <;> rfl

theorem destroyed_by_op_caller_save :
    ∀ op, no_callee_saves (destroyed_by_op op) := destroyedByOpCallerSave

-- Lean: register-class fact of the destroyed registers (Rocq: `destroyed_by_*_caller_save` by `decide`).
private theorem destroyedByLoadCallerSave (chunk : AST.memory_chunk) (addr : Op.addressing) :
    (destroyed_by_load chunk addr).any is_callee_save = false := by rfl

theorem destroyed_by_load_caller_save :
    ∀ chunk addr, no_callee_saves (destroyed_by_load chunk addr) := destroyedByLoadCallerSave

-- Lean: register-class fact of the destroyed registers (Rocq: `destroyed_by_*_caller_save` by `decide`).
private theorem destroyedByStoreCallerSave (chunk : AST.memory_chunk) (addr : Op.addressing) :
    (destroyed_by_store chunk addr).any is_callee_save = false := by
  cases chunk <;> simp only [destroyed_by_store]
  all_goals first | rfl | (split <;> rfl)

theorem destroyed_by_store_caller_save :
    ∀ chunk addr, no_callee_saves (destroyed_by_store chunk addr) := destroyedByStoreCallerSave

-- Lean: register-class fact of the destroyed registers (Rocq: `destroyed_by_*_caller_save` by `decide`).
private theorem destroyedByCondCallerSave (cond : Op.condition) :
    (destroyed_by_cond cond).any is_callee_save = false := by
  cases cond <;> simp [destroyed_by_cond, is_callee_save]

theorem destroyed_by_cond_caller_save :
    ∀ cond, no_callee_saves (destroyed_by_cond cond) := destroyedByCondCallerSave

-- Lean: register-class fact of the destroyed registers (Rocq: `destroyed_by_*_caller_save` by `decide`).
private theorem destroyedByJumptableCallerSave :
    destroyed_by_jumptable.any is_callee_save = false := by decide

theorem destroyed_by_jumptable_caller_save :
    no_callee_saves destroyed_by_jumptable := destroyedByJumptableCallerSave

-- Lean: register-class fact of the destroyed registers (Rocq: `destroyed_by_*_caller_save` by `decide`).
private theorem destroyedBySetstackCallerSave (ty : AST.typ) :
    (destroyed_by_setstack ty).any is_callee_save = false := by
  cases ty <;> decide

theorem destroyed_by_setstack_caller_save :
    ∀ ty, no_callee_saves (destroyed_by_setstack ty) := destroyedBySetstackCallerSave

theorem destroyed_at_function_entry_caller_save :
    no_callee_saves destroyed_at_function_entry := by
  rfl

-- Rocq: Hint Resolve destroyed_by_op_caller_save destroyed_by_load_caller_save destroyed_by_store_caller_save destroyed_by_cond_caller_save destroyed_by_jumptable_caller_save destroyed_at_function_entry_caller_save: stacking.

theorem destroyed_by_setstack_function_entry :
    ∀ ty, (destroyed_by_setstack ty) ⊆ destroyed_at_function_entry := by
  intro ty; cases ty <;> decide

-- Lean: register-class fact of the destroyed registers (Rocq: `destroyed_by_*_caller_save` by `decide`).
private theorem destroyedByTranslOp (e : frame_env) (op : Op.operation) :
    destroyed_by_op (transl_op e op) = destroyed_by_op op := by
  cases op <;> rfl

theorem transl_destroyed_by_op :
    ∀ op e, destroyed_by_op (transl_op e op) = destroyed_by_op op := by
  intro op e; exact destroyedByTranslOp e op

theorem transl_destroyed_by_load :
    ∀ chunk addr e, destroyed_by_load chunk (transl_addr e addr) = destroyed_by_load chunk addr := by
  intro chunk addr e; cases chunk <;> rfl

-- Lean: register-class fact of the destroyed registers (Rocq: `destroyed_by_*_caller_save` by `decide`).
private theorem destroyedByTranslStore (e : frame_env) (chunk : AST.memory_chunk)
    (addr : Op.addressing) :
    destroyed_by_store (simplify_store chunk) (transl_addr e addr) =
      destroyed_by_store chunk addr := by
  cases chunk <;> rfl

theorem transl_destroyed_by_store :
    ∀ chunk addr e, destroyed_by_store chunk (transl_addr e addr) = destroyed_by_store chunk addr := by
  intro chunk addr e; cases chunk <;> rfl

/-! # Correctness of saving and restoring of callee-save registers -/

/-! The following lemmas show the correctness of the register saving
  code generated by `save_callee_save`: after this code has executed,
  the register save areas of the current frame do contain the
  values of the callee-save registers used by the function. -/

section SAVE_CALLEE_SAVE

-- Lean: register-class fact of the destroyed registers (Rocq: `destroyed_by_*_caller_save` by `decide`).
private theorem destroyedBySetstackSourceUndef
    {locs : Linear.locset}
    (hentry : ∀ reg, reg ∈ destroyed_at_function_entry → locs (.R reg) = .Vundef) :
    ∀ ty reg, reg ∈ destroyed_by_setstack ty → locs (.R reg) = .Vundef := by
  intro ty reg hmem
  apply hentry reg
  cases ty <;> simp [destroyed_by_setstack] at hmem ⊢ <;> simp_all [destroyed_at_function_entry]

variable (j: meminj)
variable (cs: List Mach.stackframe)
variable (fb: block)
variable (sp: block)
variable (ls: Linear.locset)

variable (ls_temp_undef:
  ∀ ty r, r ∈ destroyed_by_setstack ty → ls (R r) = Vundef)

variable (wt_ls: ∀ r, Val.has_type (ls (R r)) (mreg_type r))

include ls_temp_undef wt_ls in
theorem save_callee_save_rec_correct :
    ∀ k l pos rs m P,
    (∀ r, r ∈ l → is_callee_save r = true) →
    m |= range sp pos (size_callee_save_area_rec l pos) ** P →
    agree_regs j ls rs →
    ∃ rs', ∃ m',
       star step tge
          (Mach.state.State cs fb (Vptr sp Ptrofs.zero) (save_callee_save_rec l pos k) rs m)
       Events.E0 (Mach.state.State cs fb (Vptr sp Ptrofs.zero) k rs' m')
    ∧ m' |= contains_callee_saves j sp pos l ls ** P
    ∧ (∀ ofs k p, Mem.perm m sp ofs k p → Mem.perm m' sp ofs k p)
    ∧ agree_regs j ls rs' := by
  intro k l
  induction l with
  | nil =>
      intro pos rs m P _ SEP AG
      refine ⟨rs, m, star_refl _, ?_, fun _ _ _ h => h, AG⟩
      exact (sep_pure _ _ _).2 ⟨trivial, sep_drop _ _ _ SEP⟩
  | cons r l IHl =>
      intro pos rs m P CS SEP AG
      let ty := mreg_type r
      let sz := AST.typesize ty
      let pos1 := align pos sz
      have SZPOS : sz > 0 := AST.typesize_pos _
      have SZREC : pos1 + sz ≤ size_callee_save_area_rec l (pos1 + sz) :=
        size_callee_save_area_rec_incr _ _
      have POS1 : pos ≤ pos1 := align_le _ _ SZPOS
      have AL1 : Memdata.align_chunk (AST.chunk_of_type ty) ∣ pos1 :=
        Int.dvd_trans (by rw [show sz = Memdata.size_chunk (AST.chunk_of_type ty) from
            (size_type_chunk ty).symm]; exact Memdata.align_size_chunk_divides _)
          (align_divides _ _ SZPOS)
      have SEP1 := range_drop_left _ _ _ _ pos1 _ ⟨POS1, by
        change pos1 ≤ size_callee_save_area_rec l (pos1 + sz); omega⟩ SEP
      have SEP2 := range_split _ _ _ _ (pos1 + sz) _ ⟨by omega, SZREC⟩ SEP1
      rw [show pos1 + sz = pos1 + Memdata.size_chunk (AST.chunk_of_type ty) by
        rw [size_type_chunk]] at SEP2
      have SEP3 := range_contains _ _ _ _ _ SEP2 AL1
      obtain ⟨m1, STORE, SEP4⟩ := contains_set_stack (fun v' => Val.inject j (ls (R r)) v') (rs r)
        _ _ _ _ _ _ SEP3 (load_result_inject _ _ _ _ (AG r) (wt_ls r))
      let rs1 := Mach.undef_regs (destroyed_by_setstack ty) rs
      have AG1 : agree_regs j ls rs1 := by
        intro r0
        by_cases hmem : r0 ∈ destroyed_by_setstack ty
        · rw [ls_temp_undef _ _ hmem]
          exact Val.val_inject_undef _
        · show Val.inject j (ls (R r0)) (Mach.undef_regs _ rs r0)
          rw [Mach.undef_regs_other _ _ _ hmem]
          exact AG r0
      rw [show pos1 + Memdata.size_chunk (AST.chunk_of_type ty) = pos1 + sz by
        rw [size_type_chunk]] at SEP4
      have SEP5 := (sep_swap _ _ _).1.1 m1 SEP4
      obtain ⟨rs2, m2, A, B, C, D⟩ := IHl (pos1 + sz) rs1 m1 _
        (fun r' hr' => CS r' (List.mem_cons_of_mem _ hr')) SEP5 AG1
      refine ⟨rs2, m2, ?_, ?_, ?_, D⟩
      · exact star_left _ _ _ _ _ _ _
          (Mach.step.exec_Msetstack _ _ _ _ _ _ _ _ _ _ _ STORE rfl) A rfl
      · exact (sep_assoc _ _ _).2.1 m2 ((sep_swap _ _ _).2.1 m2 B)
      · intro ofs k p hp
        apply C
        simp only [Mach.store_stack, offset_ptr_zero, Mem.storev] at STORE
        exact Mem.perm_store_1 STORE _ _ _ _ hp

end SAVE_CALLEE_SAVE

-- Lean: fact used by `function_prologue_correct` (Rocq: proved inline).
private theorem undefRegsSamePrologue {reg : mreg} {list : List mreg}
    {locs : Linear.locset} (hmem : reg ∈ list) :
    LTL.undef_regs list locs (.R reg) = .Vundef := by
  induction list generalizing locs with
  | nil => contradiction
  | cons head rest ih =>
      simp only [LTL.undef_regs]
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact Locmap.gss_reg reg .Vundef _
      · by_cases heq : head = reg
        · subst head; exact Locmap.gss_reg _ .Vundef _
        · rw [Locations.Locmap.gso _ _ _ _ (by simpa [Loc.diff] using heq)]
          exact ih htail

theorem LTL_undef_regs_same :
    ∀ r rl ls, r ∈ rl → LTL.undef_regs rl ls (R r) = .Vundef := by
  intro r rl ls h; exact undefRegsSamePrologue h

-- Lean: fact used by `function_prologue_correct` (Rocq: proved inline).
private theorem undefRegsOtherPrologue {reg : mreg} {list : List mreg}
    {locs : Linear.locset} (hnot : reg ∉ list) :
    LTL.undef_regs list locs (.R reg) = locs (.R reg) := by
  induction list generalizing locs with
  | nil => rfl
  | cons head rest ih =>
      simp only [List.mem_cons, not_or] at hnot
      simp only [LTL.undef_regs]
      rw [Locations.Locmap.gso _ _ _ _ (by simpa [Loc.diff] using Ne.symm hnot.1), ih hnot.2]

theorem LTL_undef_regs_others :
    ∀ r rl ls, r ∉ rl → LTL.undef_regs rl ls (R r) = ls (R r) := by
  intro r rl ls h; exact undefRegsOtherPrologue h

-- Lean: fact used by `function_prologue_correct` (Rocq: proved inline).
private theorem undefRegsSlotPrologue (list : List mreg) (locs : Linear.locset)
    (slot : slot) (ofs : Int) (ty : AST.typ) :
    LTL.undef_regs list locs (.S slot ofs ty) = locs (.S slot ofs ty) := by
  induction list generalizing locs with
  | nil => rfl
  | cons head rest ih =>
      simp only [LTL.undef_regs]
      rw [Locations.Locmap.gso _ _ _ _ (by simp [Loc.diff])]
      exact ih locs

theorem LTL_undef_regs_slot :
    ∀ sl ofs ty rl ls, LTL.undef_regs rl ls (S sl ofs ty) = ls (S sl ofs ty) := by
  intro sl ofs ty rl ls; exact undefRegsSlotPrologue rl ls sl ofs ty

theorem undef_regs_type :
    ∀ ty l rl ls,
    Val.has_type (ls l) ty → Val.has_type (LTL.undef_regs rl ls l) ty := by
  intro ty l rl
  induction rl with
  | nil => intro ls h; exact h
  | cons a rl ih =>
      intro ls h
      have := ih ls h
      simp only [LTL.undef_regs, Locmap.set]
      split
      · simp [Val.has_type]
      · split
        · exact this
        · simp [Val.has_type]

theorem save_callee_save_correct :
    ∀ j ls ls0 rs sp cs fb k m P,
    m |= range sp (fe).fe_ofs_callee_save (size_callee_save_area b (fe).fe_ofs_callee_save) ** P →
    (∀ r, Val.has_type (ls (R r)) (mreg_type r)) →
    agree_callee_save ls ls0 →
    agree_regs j ls rs →
    let ls1 := LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls)
    let rs1 := Mach.undef_regs destroyed_at_function_entry rs
    ∃ rs', ∃ m',
       star step tge
          (Mach.state.State cs fb (.Vptr sp Ptrofs.zero) (save_callee_save fe k) rs1 m)
       Events.E0 (Mach.state.State cs fb (.Vptr sp Ptrofs.zero) k rs' m')
    ∧ m' |= contains_callee_saves j sp (fe).fe_ofs_callee_save (b).used_callee_save ls0 ** P
    ∧ (∀ ofs k p, Mem.perm m sp ofs k p → Mem.perm m' sp ofs k p)
    ∧ agree_regs j ls1 rs' := by
  intro inj locs entryLocs regs stackBlock stack fb code m P hrange TY hcallee hregs ls1 rs1
  let newLocs := LTL.undef_regs destroyed_at_function_entry (LTL.call_regs locs)
  have hentryUndef : ∀ reg, reg ∈ destroyed_at_function_entry →
      newLocs (.R reg) = .Vundef := by
    intro reg hmem
    exact undefRegsSamePrologue hmem
  have hnewTyped : ∀ r, Val.has_type (newLocs (R r)) (mreg_type r) := by
    intro r
    apply undef_regs_type
    exact TY r
  have hnewRegs : agree_regs inj newLocs
      (Mach.undef_regs destroyed_at_function_entry regs) :=
    agree_regs_undef_regs (agree_regs_call_regs hregs)
  obtain ⟨regs', m', hexec, hsaves, hperm, hregs'⟩ :=
    save_callee_save_rec_correct return_address_offset ES (tprog := tprog) inj stack fb
      stackBlock newLocs (destroyedBySetstackSourceUndef hentryUndef) hnewTyped
      code (b).used_callee_save (make_env b).fe_ofs_callee_save
      (Mach.undef_regs destroyed_at_function_entry regs) m P
      (b).used_callee_save_prop hrange hnewRegs
  have hsavedEntry :
      m' |= (contains_callee_saves inj stackBlock (make_env b).fe_ofs_callee_save
        (b).used_callee_save entryLocs ** P) := by
    apply sep_imp _ _ _ _ _ hsaves
      (contains_callee_saves_exten _ _ newLocs entryLocs _ _ (fun reg hmem => ?_)).1
      (massert_imp_refl _)
    have hsave := (b).used_callee_save_prop reg hmem
    have hnot : reg ∉ destroyed_at_function_entry := by
      intro hd
      simp only [destroyed_at_function_entry, List.mem_cons, List.mem_nil_iff,
        or_false] at hd
      rcases hd with rfl | rfl <;> contradiction
    change _ = LTL.undef_regs destroyed_at_function_entry (LTL.call_regs locs) (.R reg)
    rw [undefRegsOtherPrologue hnot]
    exact (hcallee (.R reg) hsave).symm
  exact ⟨regs', m', by simpa [save_callee_save, make_env, newLocs] using hexec,
    hsavedEntry, hperm, hregs'⟩

-- Lean: `(A ** B ** C ** D ** E) ** R` from `A ** B ** C ** D ** E ** R` (Rocq: `rewrite ! sep_assoc`).
private theorem sepPack5 {A B C D E R : massert} {m : Mem.mem}
    (h : m |= A ** B ** C ** D ** E ** R) :
    m |= (A ** B ** C ** D ** E) ** R := by
  have h1 : m |= A ** B ** C ** (D ** E) ** R :=
    sep_imp _ _ _ _ _ h (massert_imp_refl A) (sepconj_morph_1 _ _ _ _ (massert_imp_refl B)
      (sepconj_morph_1 _ _ _ _ (massert_imp_refl C) (sep_assoc D E R).2))
  have h2 : m |= A ** B ** (C ** D ** E) ** R :=
    sep_imp _ _ _ _ _ h1 (massert_imp_refl A)
      (sepconj_morph_1 _ _ _ _ (massert_imp_refl B) (sep_assoc C (D ** E) R).2)
  have h3 : m |= A ** (B ** C ** D ** E) ** R :=
    sep_imp _ _ _ _ _ h2 (massert_imp_refl A) (sep_assoc B (C ** D ** E) R).2
  exact (sep_assoc A (B ** C ** D ** E) R).2.1 m h3

/-! As a corollary of the previous lemmas, we obtain the following
  correctness theorem for the execution of a function prologue
  (allocation of the frame + saving of the link and return address +
  saving of the used callee-save registers). -/

include TRANSF_F in
theorem function_prologue_correct :
    ∀ j ls ls0 ls1 rs rs1 m1 m1' m2 sp parent ra cs fb k P,
    agree_regs j ls rs →
    agree_callee_save ls ls0 →
    agree_outgoing_arguments f.fn_sig ls ls0 →
    (∀ r, Val.has_type (ls (R r)) (mreg_type r)) →
    ls1 = LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls) →
    rs1 = Mach.undef_regs destroyed_at_function_entry rs →
    Mem.alloc m1 0 f.fn_stacksize = (m2, sp) →
    Val.has_type parent AST.Tptr → Val.has_type ra AST.Tptr →
    m1' |= minjection j m1 ** globalenv_inject ge j ** P →
    ∃ j', ∃ rs', ∃ m2', ∃ sp', ∃ m3', ∃ m4', ∃ m5',
       Mem.alloc m1' 0 tf.fn_stacksize = (m2', sp')
    ∧ Mach.store_stack m2' (Vptr sp' Ptrofs.zero) AST.Tptr tf.fn_link_ofs parent = some m3'
    ∧ Mach.store_stack m3' (Vptr sp' Ptrofs.zero) AST.Tptr tf.fn_retaddr_ofs ra = some m4'
    ∧ star step tge
           (Mach.state.State cs fb (Vptr sp' Ptrofs.zero) (save_callee_save fe k) rs1 m4')
        Events.E0 (Mach.state.State cs fb (Vptr sp' Ptrofs.zero) k rs' m5')
    ∧ agree_regs j' ls1 rs'
    ∧ agree_locs f ls1 ls0
    ∧ m5' |= frame_contents f j' sp' ls1 ls0 parent ra ** minjection j' m2 **
        globalenv_inject ge j' ** P
    ∧ j' sp = some (sp', (fe).fe_stack_data)
    ∧ inject_incr j j' := by
  intro j ls ls0 ls1 rs rs1 m1 m1' m2 sp parent ra cs fb k P
    AGREGS AGCS AGARGS WTREGS LS1 RS1 ALLOC TYPAR TYRA SEP
  have hsize : tf.fn_stacksize = (fe).fe_size := by rw [unfold_transf_function TRANSF_F]
  have hlink : tf.fn_link_ofs = Ptrofs.repr (fe).fe_ofs_link := by
    rw [unfold_transf_function TRANSF_F]
  have hret : tf.fn_retaddr_ofs = Ptrofs.repr (fe).fe_ofs_retaddr := by
    rw [unfold_transf_function TRANSF_F]
  rw [hsize, hlink, hret]
  -- Stack layout info
  have LAYOUT1 : 0 ≤ (fe).fe_stack_data ∧
      (fe).fe_stack_data + (b).bound_stack_data ≤ (fe).fe_size := frame_env_range b
  have LAYOUT2 : (8 ∣ fe_ofs_arg) ∧ (8 ∣ (fe).fe_ofs_local) ∧ (8 ∣ (fe).fe_stack_data) ∧
      (Memdata.align_chunk .Mptr ∣ (fe).fe_ofs_link) ∧
      (Memdata.align_chunk .Mptr ∣ (fe).fe_ofs_retaddr) := frame_env_aligned b
  -- Allocation step
  obtain ⟨m2', sp', ALLOC'⟩ : ∃ m2' sp', Mem.alloc m1' 0 (fe).fe_size = (m2', sp') :=
    ⟨_, _, rfl⟩
  have hbsd : (b).bound_stack_data = max 0 f.fn_stacksize := by
    simp [function_bounds, Int.max_comm]
  obtain ⟨j', SEP1, INCR, SAME⟩ :=
    alloc_parallel_rule_2 ge m1 f.fn_stacksize m2 sp m1' (fe).fe_size m2' sp' P j
      (fe).fe_stack_data ((fe).fe_stack_data + (b).bound_stack_data) (fe).fe_stack_data
      SEP ALLOC ALLOC' LAYOUT2.2.2.1 rfl (by rw [hbsd])
      ⟨by have := (b).bound_stack_data_pos; omega, size_no_overflow TRANSF_F⟩
      LAYOUT1.1 LAYOUT1.2
  -- Remember the freeable permissions using a mconj
  have SEPCONJ :
      m2' |= mconj (range sp' 0 (fe).fe_stack_data **
                    range sp' ((fe).fe_stack_data + (b).bound_stack_data) (fe).fe_size)
                   (range sp' 0 (fe).fe_stack_data **
                    range sp' ((fe).fe_stack_data + (b).bound_stack_data) (fe).fe_size)
             ** minjection j' m2 ** globalenv_inject ge j' ** P :=
    mconj_intro _ _ _ _ ((sep_assoc _ _ _).2.1 _ SEP1) ((sep_assoc _ _ _).2.1 _ SEP1)
  -- Dividing up the frame
  have SEP2 := frame_env_separated b sp' m2' _ SEP1
  -- Store of parent
  have SEP3 := range_contains .Mptr _ _ _ _ ((sep_swap3 _ _ _ _).1.1 m2' SEP2) LAYOUT2.2.2.2.1
  rw [← AST.chunk_of_Tptr] at SEP3
  obtain ⟨m3', STORE_PARENT, SEP4⟩ :=
    contains_set_stack (fun v' => v' = parent) parent (fun _ => True) m2' AST.Tptr _ _ _ SEP3
      (Val.load_result_same _ _ TYPAR)
  have SEP5 := (sep_swap3 _ _ _ _).2.1 m3' SEP4
  -- Store of return address
  have SEP6 := range_contains .Mptr _ _ _ _ ((sep_swap4 _ _ _ _ _).1.1 m3' SEP5)
    LAYOUT2.2.2.2.2
  rw [← AST.chunk_of_Tptr] at SEP6
  obtain ⟨m4', STORE_RETADDR, SEP7⟩ :=
    contains_set_stack (fun v' => v' = ra) ra (fun _ => True) m3' AST.Tptr _ _ _ SEP6
      (Val.load_result_same _ _ TYRA)
  have SEP8 := (sep_swap4 _ _ _ _ _).2.1 m4' SEP7
  -- Saving callee-save registers
  have SEP9 := (sep_swap5 _ _ _ _ _ _).1.1 m4' SEP8
  obtain ⟨rs2, m5', SAVE_CS, SEP10, PERMS, AGREGS'⟩ :=
    save_callee_save_correct return_address_offset ES (tprog := tprog) (f := f)
      j' ls ls0 rs sp' cs fb k m4' _ SEP9 WTREGS AGCS (agree_regs_inject_incr AGREGS INCR)
  subst LS1 RS1
  have SEP11 := (sep_swap5 _ _ _ _ _ _).2.1 m5' SEP10
  -- Materializing the Local and Outgoing locations
  have SEP12 := initial_locations (j := j') (sl := Local)
    (ls := LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls)) SEP11 LAYOUT2.2.1
    (fun ofs ty => by rw [LTL_undef_regs_slot]; rfl)
  have SEP13 := initial_locations (j := j') (sl := Outgoing)
    (ls := LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls))
    ((sep_swap _ _ _).1.1 m5' SEP12) LAYOUT2.1
    (fun ofs ty => by rw [LTL_undef_regs_slot]; rfl)
  have SEP14 := (sep_swap _ _ _).2.1 m5' SEP13
  rw [AST.chunk_of_Tptr] at SEP14
  -- Now we frame this
  have SEPFINAL :
      m5' |= frame_contents f j' sp'
        (LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls)) ls0 parent ra **
        minjection j' m2 ** globalenv_inject ge j' ** P := by
    apply frame_mconj _ _ _ _ _ _ SEPCONJ (sepPack5 SEP14)
    have PERM : ∀ ofs k p, Mem.perm m2' sp' ofs k p → Mem.perm m5' sp' ofs k p := by
      intro ofs k p hp
      apply PERMS
      simp only [Mach.store_stack, offset_ptr_zero, Mem.storev] at STORE_PARENT STORE_RETADDR
      exact Mem.perm_store_1 STORE_RETADDR _ _ _ _ (Mem.perm_store_1 STORE_PARENT _ _ _ _ hp)
    apply sep_preserved _ _ _ _ (sep_proj1 _ _ _ (mconj_proj2 _ _ _ _ SEPCONJ))
    · intro h; exact range_preserved _ _ _ _ _ h (fun i k p _ => PERM i k p)
    · intro h; exact range_preserved _ _ _ _ _ h (fun i k p _ => PERM i k p)
  -- Conclusions
  refine ⟨j', rs2, m2', sp', m3', m4', m5', ALLOC', STORE_PARENT, STORE_RETADDR, SAVE_CS,
    AGREGS', ?_, SEPFINAL, SAME, INCR⟩
  apply agree_locs_undef_regs (regs := destroyed_at_function_entry)
  · constructor
    · intro reg houtside
      have hsave : is_callee_save reg = true := by
        cases hs : is_callee_save reg
        · exact False.elim (houtside (caller_save_reg_within_bounds _ hs))
        · rfl
      exact AGCS (.R reg) hsave
    · intro ofs ty harg
      exact AGARGS ty ofs (incoming_slot_in_parameters _ _ _ harg)
  · intro reg hmem
    simp only [destroyed_at_function_entry, destroyed_at_function_entry, List.mem_cons,
      List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      exact caller_save_reg_within_bounds _ (by decide)

/-! The following lemmas show the correctness of the register reloading
  code generated by `reload_callee_save`: after this code has executed,
  all callee-save registers contain the same values they had at
  function entry. -/

section RESTORE_CALLEE_SAVE

variable (f) in
def agree_unused (j : meminj) (ls0: Linear.locset) (rs: Mach.regset) : Prop :=
  ∀ r, ¬(mreg_within_bounds b r) → Val.inject j (ls0 (R r)) (rs r)

-- Lean: `restore_callee_save_rec_correct` for any external-call specification, return-address
-- relation and target environment (the former statement, used by the step lemmas below, which are
-- stated for any target environment).
private theorem restoreCalleeSaveRecGen (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset) (targetGe : Mach.genv) {inj : meminj} {stackBlock fb : block}
    {entryLocs : Linear.locset} {m : Mem.mem}
    {stack : List Mach.stackframe} {code : Mach.code} :
    ∀ regsList pos regs,
      m |= contains_callee_saves inj stackBlock pos regsList entryLocs →
      agree_unused f inj entryLocs regs →
      (∀ reg, reg ∈ regsList → mreg_within_bounds b reg) →
      ∃ regs',
        star (Mach.step S returnAddressOffset) targetGe
          (.State stack fb (.Vptr stackBlock Ptrofs.zero)
            (restore_callee_save_rec regsList pos code) regs m) Events.E0
          (.State stack fb (.Vptr stackBlock Ptrofs.zero) code regs' m) ∧
        (∀ reg, reg ∈ regsList →
          Val.inject inj (entryLocs (.R reg)) (regs' reg)) ∧
        (∀ reg, reg ∉ regsList → regs' reg = regs reg) ∧
        agree_unused f inj entryLocs regs' := by
  intro regsList
  induction regsList with
  | nil =>
      intro pos regs hcontents hunused hwithin
      exact ⟨regs, .star_refl _, (by simp), (by simp), hunused⟩
  | cons reg rest ih =>
      intro pos regs hcontents hunused hwithin
      let ty := mreg_type reg
      let pos' := align pos (AST.typesize ty)
      obtain ⟨value, hload, hinject⟩ := containsCalleeSavesHead
        (P := pure True) ⟨hcontents, trivial, by intros _ _ _ hfalse; exact hfalse.elim⟩
      have htailContents :
          m |= contains_callee_saves inj stackBlock (pos' + (AST.typesize ty)) rest entryLocs := by
        simp only [contains_callee_saves] at hcontents
        exact hcontents.2.1
      let regs1 := Mach.Regmap.set reg value regs
      have hunused1 : agree_unused f inj entryLocs regs1 := by
        intro other houtside
        have hne : other ≠ reg := by
          intro heq
          subst other
          exact houtside (hwithin reg (by simp))
        simpa [regs1, Mach.Regmap.set, hne] using hunused other houtside
      obtain ⟨regs', hexec, hinside, houtside, hunused'⟩ :=
        ih (pos' + (AST.typesize ty)) regs1 htailContents hunused1
          (fun other hmem => hwithin other (by simp [hmem]))
      refine ⟨regs', ?_, ?_, ?_, hunused'⟩
      · have hstep : Mach.step S returnAddressOffset targetGe
            (.State stack fb (.Vptr stackBlock Ptrofs.zero)
              (.Mgetstack (Ptrofs.repr pos') ty reg ::
                restore_callee_save_rec rest (pos' + (AST.typesize ty)) code) regs m) Events.E0
            (.State stack fb (.Vptr stackBlock Ptrofs.zero)
              (restore_callee_save_rec rest (pos' + (AST.typesize ty)) code) regs1 m) :=
          .exec_Mgetstack stack fb (.Vptr stackBlock Ptrofs.zero)
            (Ptrofs.repr pos') ty reg
            (restore_callee_save_rec rest (pos' + (AST.typesize ty)) code) regs m value hload
        simpa [restore_callee_save_rec, ty, pos', Events.E0] using star_step hstep hexec rfl
      · intro other hmem
        rcases List.mem_cons.mp hmem with heq | hrest
        · subst other
          by_cases hrest : reg ∈ rest
          · exact hinside reg hrest
          · rw [houtside reg hrest]
            simpa [regs1, Mach.Regmap.set] using hinject
        · exact hinside other hrest
      · intro other hnot
        rw [houtside other (by
          intro hmem
          exact hnot (List.mem_cons_of_mem reg hmem))]
        have hne : other ≠ reg := by
          intro heq
          subst other
          exact hnot (by simp)
        simp [regs1, hne]

variable (j: meminj)
variable (cs: List Mach.stackframe)
variable (fb: block)
variable (sp: block)
variable (ls0: Linear.locset)
variable (m: Mem.mem)

theorem restore_callee_save_rec_correct :
    ∀ l ofs rs k,
    m |= contains_callee_saves j sp ofs l ls0 →
    agree_unused f j ls0 rs →
    (∀ r, r ∈ l → mreg_within_bounds b r) →
    ∃ rs',
      star step tge
        (Mach.state.State cs fb (Vptr sp Ptrofs.zero) (restore_callee_save_rec l ofs k) rs m)
     Events.E0 (Mach.state.State cs fb (Vptr sp Ptrofs.zero) k rs' m)
    ∧ (∀ r, r ∈ l → Val.inject j (ls0 (R r)) (rs' r))
    ∧ (∀ r, ¬(r ∈ l) → rs' r = rs r)
    ∧ agree_unused f j ls0 rs' := by
  intro l ofs rs k H H0 H1
  obtain ⟨rs', A, B, C, D⟩ := restoreCalleeSaveRecGen ES return_address_offset tge
    (stack := cs) (fb := fb) (code := k) l ofs rs H H0 H1
  exact ⟨rs', A, B, C, D⟩

end RESTORE_CALLEE_SAVE

-- Lean: `restore_callee_save_correct` for any external-call specification, return-address
-- relation and target environment (the former statement, used by the step lemmas below).
private theorem restoreCalleeSaveGen (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset) (targetGe : Mach.genv) {inj : meminj} {stackBlock fb : block}
    {entryLocs locs : Linear.locset} {parent retaddr : val}
    {m : Mem.mem} {P : massert} {regs : Mach.regset}
    {stack : List Mach.stackframe} {code : Mach.code}
    (hframe : m |= (frame_contents f inj stackBlock locs entryLocs
      parent retaddr ** P))
    (hunused : agree_unused f inj entryLocs regs) :
    ∃ regs',
      star (Mach.step S returnAddressOffset) targetGe
        (.State stack fb (.Vptr stackBlock Ptrofs.zero)
          (restore_callee_save (make_env b) code) regs m) Events.E0
        (.State stack fb (.Vptr stackBlock Ptrofs.zero) code regs' m) ∧
      (∀ reg, is_callee_save reg = true →
        Val.inject inj (entryLocs (.R reg)) (regs' reg)) ∧
      (∀ reg, is_callee_save reg = false → regs' reg = regs reg) := by
  have hframe1 := mconj_proj1 _ _ _ _ hframe
  have hcallee :
      m |= (contains_callee_saves inj stackBlock (make_env b).fe_ofs_callee_save
        (b).used_callee_save entryLocs) :=
    hframe1.1.2.1.2.1.2.1.2.1
  obtain ⟨regs', hexec, hinside, houtside, _⟩ :=
    restoreCalleeSaveRecGen S returnAddressOffset targetGe
      (b).used_callee_save (make_env b).fe_ofs_callee_save regs hcallee hunused
      (fun _ hmem _ => hmem)
  refine ⟨regs', ?_, ?_, ?_⟩
  · simpa [restore_callee_save, make_env] using hexec
  · intro reg hsave
    by_cases hmem : reg ∈ (b).used_callee_save
    · exact hinside reg hmem
    · rw [houtside reg hmem]
      exact hunused reg (fun hwithin => hmem (hwithin hsave))
  · intro reg hcaller
    apply houtside reg
    intro hmem
    rw [(b).used_callee_save_prop reg hmem] at hcaller
    contradiction

theorem restore_callee_save_correct :
    ∀ m j sp ls ls0 pa ra P rs k cs fb,
    m |= frame_contents f j sp ls ls0 pa ra ** P →
    agree_unused f j ls0 rs →
    ∃ rs',
      star step tge
         (Mach.state.State cs fb (Vptr sp Ptrofs.zero) (restore_callee_save fe k) rs m)
      Events.E0 (Mach.state.State cs fb (Vptr sp Ptrofs.zero) k rs' m)
    ∧ (∀ r,
          is_callee_save r = true → Val.inject j (ls0 (R r)) (rs' r))
    ∧ (∀ r,
          is_callee_save r = false → rs' r = rs r) := by
  intro m j sp ls ls0 pa ra P rs k cs fb H H0
  obtain ⟨rs', A, B, C⟩ := restoreCalleeSaveGen ES return_address_offset tge
    (stack := cs) (fb := fb) (code := k) H H0
  exact ⟨rs', A, B, C⟩

-- Lean: `function_epilogue_correct` for any external-call specification, return-address
-- relation and target environment (used by the step lemmas below, which are stated for any
-- target environment).
private theorem functionEpilogueGen (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset) (targetGe : Mach.genv)
    {m' : Mem.mem} {j : meminj} {sp' : block} {ls ls0 : Linear.locset} {pa ra : val}
    {P : massert} {m : Mem.mem} {rs : Mach.regset} {sp : block} {m1 : Mem.mem} {k : Mach.code}
    {cs : List Mach.stackframe} {fb : block}
    (SEP : m' |= frame_contents f j sp' ls ls0 pa ra ** minjection j m ** P)
    (AGR : agree_regs j ls rs) (AGL : agree_locs f ls ls0)
    (INJ : j sp = some (sp', (fe).fe_stack_data))
    (FREE : Mem.free m sp 0 f.fn_stacksize = some m1) :
    ∃ rs1, ∃ m1',
       Mach.load_stack m' (Vptr sp' Ptrofs.zero) AST.Tptr (Ptrofs.repr (fe).fe_ofs_link) = some pa
    ∧ Mach.load_stack m' (Vptr sp' Ptrofs.zero) AST.Tptr (Ptrofs.repr (fe).fe_ofs_retaddr) =
        some ra
    ∧ Mem.free m' sp' 0 (fe).fe_size = some m1'
    ∧ star (Mach.step S returnAddressOffset) targetGe
         (Mach.state.State cs fb (Vptr sp' Ptrofs.zero) (restore_callee_save fe k) rs m')
      Events.E0 (Mach.state.State cs fb (Vptr sp' Ptrofs.zero) k rs1 m')
    ∧ agree_regs j (LTL.return_regs ls0 ls) rs1
    ∧ agree_callee_save (LTL.return_regs ls0 ls) ls0
    ∧ m1' |= minjection j m1 ** P := by
  -- Can free
  have hbsd : (b).bound_stack_data = max 0 f.fn_stacksize := by
    simp [function_bounds, Int.max_comm]
  obtain ⟨m1', FREE', SEP'⟩ := free_parallel_rule j m sp f.fn_stacksize m1 m' sp' (fe).fe_size
    (fe).fe_stack_data ((fe).fe_stack_data + (b).bound_stack_data) (fe).fe_stack_data P
    ((sep_assoc _ _ _).1.1 m' (mconj_proj2 _ _ _ _ SEP)) FREE INJ rfl (by rw [hbsd])
  -- Reloading the callee-save registers
  have hunused : agree_unused f j ls0 rs := by
    intro r hr
    rw [← AGL.agree_unused_reg r hr]
    exact AGR r
  obtain ⟨rs', LOAD_CS, CS, NCS⟩ := restoreCalleeSaveGen S returnAddressOffset targetGe
    (stack := cs) (fb := fb) (code := k) SEP hunused
  -- Reloading the back link and return address
  have LOAD_LINK := frame_get_parent _ _ _ _ _ _ _ _ SEP
  have LOAD_RETADDR := frame_get_retaddr _ _ _ _ _ _ _ _ SEP
  -- Conclusions
  refine ⟨rs', m1', LOAD_LINK, LOAD_RETADDR, FREE', LOAD_CS, ?_, ?_, SEP'⟩
  · intro r
    simp only [LTL.return_regs]
    cases hsave : is_callee_save r
    · rw [NCS r hsave]
      exact AGR r
    · exact CS r hsave
  · intro l hl
    cases l with
    | R r => simp only [callee_save_loc] at hl; simp [LTL.return_regs, hl]
    | S sl ofs ty =>
        cases sl <;> simp [LTL.return_regs, callee_save_loc] at hl ⊢

include TRANSF_F in
/-- As a corollary, we obtain the following correctness result for
  the execution of a function epilogue (reloading of used callee-save
  registers + reloading of the link and return address + freeing
  of the frame). -/
theorem function_epilogue_correct :
    ∀ m' j sp' ls ls0 pa ra P m rs sp m1 k cs fb,
    m' |= frame_contents f j sp' ls ls0 pa ra ** minjection j m ** P →
    agree_regs j ls rs →
    agree_locs f ls ls0 →
    j sp = some (sp', (fe).fe_stack_data) →
    Mem.free m sp 0 f.fn_stacksize = some m1 →
    ∃ rs1, ∃ m1',
       Mach.load_stack m' (Vptr sp' Ptrofs.zero) AST.Tptr tf.fn_link_ofs = some pa
    ∧ Mach.load_stack m' (Vptr sp' Ptrofs.zero) AST.Tptr tf.fn_retaddr_ofs = some ra
    ∧ Mem.free m' sp' 0 tf.fn_stacksize = some m1'
    ∧ star step tge
         (Mach.state.State cs fb (Vptr sp' Ptrofs.zero) (restore_callee_save fe k) rs m')
      Events.E0 (Mach.state.State cs fb (Vptr sp' Ptrofs.zero) k rs1 m')
    ∧ agree_regs j (LTL.return_regs ls0 ls) rs1
    ∧ agree_callee_save (LTL.return_regs ls0 ls) ls0
    ∧ m1' |= minjection j m1 ** P := by
  intro m' j sp' ls ls0 pa ra P m rs sp m1 k cs fb SEP AGR AGL INJ FREE
  obtain ⟨rs1, m1', A, B, C, D, E, F, G⟩ :=
    functionEpilogueGen ES return_address_offset tge (cs := cs) (fb := fb) (k := k)
      SEP AGR AGL INJ FREE
  rw [unfold_transf_function TRANSF_F]
  exact ⟨rs1, m1', A, B, C, D, E, F, G⟩

end FRAME_PROPERTIES

/-! # Simplification of loads and stores -/

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem normBoolLessdef (value : val) :
    Val.lessdef (Val.norm_bool value) value := by
  unfold Val.norm_bool
  split
  · exact .lessdef_refl _
  · exact .lessdef_undef _

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem decodeBoolLessdef (bytes : List Memdata.memval) :
    Val.lessdef (Memdata.decode_val .Mbool bytes) (Memdata.decode_val .Mint8unsigned bytes) := by
  unfold Memdata.decode_val
  split
  · exact normBoolLessdef _
  · exact .lessdef_undef _

theorem simplify_load_correct :
    ∀ chunk m a v,
    Mem.loadv chunk m a = some v →
    ∃ v', Mem.loadv (simplify_load chunk) m a = some v' ∧ Val.lessdef v v' := by
  intro chunk m addr value hload
  cases addr with
  | Vptr block ofs =>
      simp only [Mem.loadv] at hload ⊢
      cases chunk <;> simp only [simplify_load] <;>
        try exact ⟨value, hload, .lessdef_refl _⟩
      case Mbool =>
        unfold Mem.load at hload ⊢
        split at hload
        · rename_i hva
          let bytes := Mem.getN (Memdata.size_chunk_nat .Mbool) (Ptrofs.unsigned ofs)
            (Maps.PMap.get block m.mem_contents)
          have hva' : Mem.validAccess m .Mint8unsigned block
              (Ptrofs.unsigned ofs) .Readable = true := by
            simpa [Mem.validAccess, Memdata.size_chunk, Memdata.align_chunk] using hva
          rw [if_pos hva']
          cases hload
          refine ⟨Memdata.decode_val .Mint8unsigned bytes, ?_, decodeBoolLessdef bytes⟩
          change some (Memdata.decode_val .Mint8unsigned
            (Mem.getN 1 (Ptrofs.unsigned ofs) (Maps.PMap.get block m.mem_contents))) =
            some (Memdata.decode_val .Mint8unsigned
              (Mem.getN 1 (Ptrofs.unsigned ofs) (Maps.PMap.get block m.mem_contents)))
          rfl
        · simp at hload
  | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
      simp [Mem.loadv] at hload

theorem simplify_store_correct :
    ∀ chunk m a v m',
    Mem.storev chunk m a v = some m' →
    Mem.storev (simplify_store chunk) m a v = some m' := by
  intro chunk m addr value m' hstore
  cases addr with
  | Vptr block ofs =>
      simp only [Mem.storev] at hstore ⊢
      cases chunk <;> simp only [simplify_store] <;> try exact hstore
      all_goals cases value <;>
        simpa [Mem.store, Mem.validAccess, Memdata.size_chunk, Memdata.align_chunk,
          Memdata.size_chunk_nat, Memdata.encode_val] using hstore
  | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ =>
      simp [Mem.storev] at hstore

theorem simplify_load_destroyed (chunk : AST.memory_chunk) (addr : Op.addressing) :
    destroyed_by_load (simplify_load chunk) addr = destroyed_by_load chunk addr := by
  cases chunk <;> rfl

theorem simplify_store_destroyed (chunk : AST.memory_chunk) (addr : Op.addressing) :
    destroyed_by_store (simplify_store chunk) addr = destroyed_by_store chunk addr := by
  cases chunk <;> simp [simplify_store, destroyed_by_store]

/-! # Call stack invariants -/

/-- This is the memory assertion that captures the contents of the stack frames
  mentioned in the call stacks. -/
def stack_contents (j: meminj) (cs: List Linear.stackframe) (cs': List Mach.stackframe) : massert :=
  match cs, cs' with
  | [], [] => pure True
  | .Stackframe f _ ls _c :: cs, .Stackframe _fb (.Vptr sp' _) _ra _c' :: cs' =>
      frame_contents f j sp' ls (Linear.parent_locset cs) (Mach.parent_sp cs') (Mach.parent_ra cs')
      ** stack_contents j cs cs'
  | _, _ => pure False

/-- `match_stacks` captures additional properties (not related to memory)
  of the Linear and Mach call stacks. -/
inductive match_stacks (targetGe : Mach.genv) (inj : meminj) :
    List Linear.stackframe → List Mach.stackframe → AST.signature → Prop where
  | match_stacks_empty (sig) : tailcall_possible sig → match_stacks targetGe inj [] [] sig
  | match_stacks_cons (f sp locs code source fb targetSp retaddr targetCode target sig tf) :
      is_tail code f.fn_code →
      Genv.find_funct_ptr targetGe fb = some (.Internal tf) →
      transf_function f = .OK tf →
      transl_code (make_env (function_bounds f)) code = targetCode →
      inj sp = some (targetSp, (make_env (function_bounds f)).fe_stack_data) →
      Val.has_type retaddr .Tptr →
      agree_locs f locs (Linear.parent_locset source) →
      (∀ ofs ty, .S .Outgoing ofs ty ∈ AST.regs_of_rpairs (loc_arguments sig) →
        slot_within_bounds (function_bounds f) .Outgoing ofs ty) →
      match_stacks targetGe inj source target f.fn_sig →
      match_stacks targetGe inj
        (⟨f, .Vptr sp Ptrofs.zero, locs, code⟩ :: source)
        (⟨fb, .Vptr targetSp Ptrofs.zero, retaddr, targetCode⟩ :: target) sig

-- Lean: `stack_contents_change_meminj` as an implication between assertions.
private theorem stackContentsIncr {inj inj' : meminj} (hincr : inject_incr inj inj') :
    ∀ source target,
      massert_imp (stack_contents inj source target) (stack_contents inj' source target) := by
  intro source
  induction source with
  | nil =>
      intro target
      cases target <;> exact massert_imp_refl _
  | cons sourceFrame source ih =>
      intro target
      cases sourceFrame with
      | Stackframe f sourceSp locs sourceCode =>
        cases target with
        | nil => exact massert_imp_refl _
        | cons targetFrame target =>
          cases targetFrame with
          | Stackframe fb targetSp retaddr targetCode =>
            cases targetSp with
            | Vptr stackBlock stackOfs =>
              exact sepconj_morph_1 _ _ _ _ (frameContentsIncrImp hincr) (ih target)
            | _ => exact massert_imp_refl _

/-- Invariance with respect to change of memory injection. -/
theorem stack_contents_change_meminj :
    ∀ m j j', inject_incr j j' →
    ∀ cs cs' P,
    m |= stack_contents j cs cs' ** P →
    m |= stack_contents j' cs cs' ** P := by
  intro m j j' hincr cs cs' P h
  exact sep_imp _ _ _ _ _ h (stackContentsIncr hincr cs cs') (massert_imp_refl P)

theorem match_stacks_change_meminj {targetGe : Mach.genv} {inj inj' : meminj}
    (hincr : inject_incr inj inj') :
    ∀ {source target sig}, match_stacks targetGe inj source target sig →
      match_stacks targetGe inj' source target sig := by
  intro source target sig h
  induction h with
  | match_stacks_empty sig htail => exact .match_stacks_empty sig htail
  | match_stacks_cons f sp locs code source fb targetSp retaddr targetCode target sig tf
      htail hfind htrans hcode hinj hret hlocs hargs hstack ih =>
      exact .match_stacks_cons f sp locs code source fb targetSp retaddr targetCode target sig tf
        htail hfind htrans hcode (hincr _ _ _ hinj) hret hlocs hargs ih

/-- Invariance with respect to change of signature. -/
theorem match_stacks_change_sig {targetGe : Mach.genv} {inj : meminj}
    {source target sig sig'} (h : match_stacks targetGe inj source target sig)
    (hpossible : tailcall_possible sig') : match_stacks targetGe inj source target sig' := by
  induction h with
  | match_stacks_empty => exact match_stacks.match_stacks_empty sig' hpossible
  | match_stacks_cons f sp locs code source fb targetSp retaddr targetCode target sig tf
      htail hfind htrans hcode hinj hret hlocs hargs hstack ih =>
      apply match_stacks.match_stacks_cons f sp locs code source fb targetSp retaddr targetCode target sig' tf
        htail hfind htrans hcode hinj hret hlocs
      · intro ofs ty harg
        exact False.elim (hpossible (.S .Outgoing ofs ty) harg)
      · exact hstack

/-- Typing properties of `match_stacks`. -/
private theorem matchStacksParentTypes {genv : Mach.genv} {inj : meminj}
    {source : List Linear.stackframe} {target : List Mach.stackframe} {sig : AST.signature}
    (h : match_stacks genv inj source target sig) :
    Val.has_type (Mach.parent_sp target) .Tptr ∧
      Val.has_type (Mach.parent_ra target) .Tptr := by
  cases h with
  | match_stacks_empty =>
      exact ⟨by simp [Mach.parent_sp, Val.has_type, Vnullptr, AST.Tptr, Archi.ptr64],
        by simp [Mach.parent_ra, Val.has_type, Vnullptr, AST.Tptr, Archi.ptr64]⟩
  | match_stacks_cons f sp locs code source fb targetSp retaddr targetCode target sig tf
      htail hfind htrans hcode hmap hret hlocs hargs hstack =>
      exact ⟨by simp [Mach.parent_sp, Val.has_type, AST.Tptr, Archi.ptr64], hret⟩

theorem match_stacks_type_sp :
    ∀ {tgenv} j cs cs' sg,
    match_stacks tgenv j cs cs' sg →
    Val.has_type (Mach.parent_sp cs') AST.Tptr := by
  intro tgenv j cs cs' sg h
  exact (matchStacksParentTypes h).1

theorem match_stacks_type_retaddr :
    ∀ {tgenv} j cs cs' sg,
    match_stacks tgenv j cs cs' sg →
    Val.has_type (Mach.parent_ra cs') AST.Tptr := by
  intro tgenv j cs cs' sg h
  exact (matchStacksParentTypes h).2

/-! # Syntactic properties of the translation -/

/-! Preservation of code labels through the translation. -/

section LABELS

theorem find_label_save_callee_save (label : Mach.label)
    (regs : List mreg) (offset : Int) (code : Mach.code) :
    Mach.find_label label (save_callee_save_rec regs offset code) = Mach.find_label label code := by
  induction regs generalizing offset with
  | nil => rfl
  | cons reg regs ih => simp [save_callee_save_rec, Mach.find_label, Mach.is_label, ih]

theorem find_label_restore_callee_save (label : Mach.label)
    (regs : List mreg) (offset : Int) (code : Mach.code) :
    Mach.find_label label (restore_callee_save_rec regs offset code) = Mach.find_label label code := by
  induction regs generalizing offset with
  | nil => rfl
  | cons reg regs ih => simp [restore_callee_save_rec, Mach.find_label, Mach.is_label, ih]

theorem transl_code_eq (frame : frame_env) (instr : Linear.instruction)
    (code : Linear.code) :
    transl_code frame (instr :: code) = transl_instr frame instr (transl_code frame code) := by
  simp only [transl_code]
  rw [Coqlib.list_fold_right_eq]

theorem find_label_transl_code (frame : frame_env) (label : Linear.label)
    (code : Linear.code) :
    Mach.find_label label (transl_code frame code) =
      (Linear.find_label label code).map (transl_code frame) := by
  induction code with
  | nil => rfl
  | cons instr code ih =>
      rw [transl_code_eq]
      cases instr with
      | Lgetstack slot ofs ty dst =>
          cases slot <;> simp [transl_instr, Mach.find_label, Mach.is_label,
            Linear.find_label, Linear.is_label, ih]
      | Lsetstack src slot ofs ty =>
          cases slot <;> simp [transl_instr, Mach.find_label, Mach.is_label,
            Linear.find_label, Linear.is_label, ih]
      | Ltailcall sig fn =>
          simp [transl_instr, restore_callee_save, Mach.find_label,
            Mach.is_label, Linear.find_label, Linear.is_label, ih, find_label_restore_callee_save]
      | Lreturn =>
          simp [transl_instr, restore_callee_save, Mach.find_label,
            Mach.is_label, Linear.find_label, Linear.is_label, ih, find_label_restore_callee_save]
      | Llabel declared =>
          simp only [transl_instr, Mach.find_label, Mach.is_label,
            Linear.find_label, Linear.is_label]
          by_cases heq : label = declared <;> simp [heq, ih]
      | _ =>
          simp [transl_instr, Mach.find_label, Mach.is_label,
            Linear.find_label, Linear.is_label, ih]

theorem transl_find_label {f : Linear.function} {tf : Mach.function}
    {label : Linear.label} {code : Linear.code}
    (htrans : transf_function f = .OK tf)
    (hfind : Linear.find_label label f.fn_code = some code) :
    Mach.find_label label tf.fn_code =
      some (transl_code (make_env (function_bounds f)) code) := by
  rw [transfFunctionEqFrame htrans]
  simp only
  unfold transl_body
  rw [save_callee_save, find_label_save_callee_save,
    find_label_transl_code, hfind]
  rfl

end LABELS

/-! Code tail property for Linear executions. -/

theorem find_label_tail :
    ∀ lbl c c',
    Linear.find_label lbl c = some c' → is_tail c' c := by
  intro lbl c
  induction c with
  | nil => intro c' h; simp [Linear.find_label] at h
  | cons a c ih =>
      intro c' h
      simp only [Linear.find_label] at h
      split at h
      · cases h; exact .is_tail_cons _ _ _ (.is_tail_refl _)
      · exact .is_tail_cons _ _ _ (ih c' h)

-- Lean: the transitivity and extension of Coqlib's `is_tail` in the argument order of the
-- former port's `Linearize.IsTail.trans`/`consLeft`, used by the proofs below.
-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem isTailTrans {A : Type} {l1 l2 l3 : List A}
    (h12 : is_tail l1 l2) (h23 : is_tail l2 l3) : is_tail l1 l3 :=
  is_tail_trans _ _ h12 _ h23

-- Lean: see `isTailTrans`.
private theorem isTailConsLeft {A : Type} {l1 l2 : List A} (h : is_tail l1 l2) (i : A) :
    is_tail l1 (i :: l2) :=
  is_tail_cons _ _ _ h

/-- Code tail property for translations -/
theorem is_tail_save_callee_save (regs : List mreg) (offset : Int) (code : Mach.code) :
    is_tail code (save_callee_save_rec regs offset code) := by
  induction regs generalizing offset with
  | nil => exact is_tail_refl _
  | cons reg regs ih =>
      exact isTailConsLeft (ih _) _

theorem is_tail_restore_callee_save (regs : List mreg) (offset : Int) (code : Mach.code) :
    is_tail code (restore_callee_save_rec regs offset code) := by
  induction regs generalizing offset with
  | nil => exact is_tail_refl _
  | cons reg regs ih =>
      exact isTailConsLeft (ih _) _

theorem is_tail_transl_instr (frame : frame_env) (instr : Linear.instruction)
    (code : Mach.code) : is_tail code (transl_instr frame instr code) := by
  cases instr with
  | Lgetstack slot ofs ty dst =>
      cases slot <;> simp only [transl_instr]
      all_goals first
        | exact isTailConsLeft (is_tail_refl _) _
  | Lsetstack src slot ofs ty =>
      cases slot <;> simp only [transl_instr]
      · exact isTailConsLeft (is_tail_refl _) _
      · exact is_tail_refl _
      · exact isTailConsLeft (is_tail_refl _) _
  | Ltailcall sig fn =>
      simp only [transl_instr, restore_callee_save]
      apply isTailTrans (isTailConsLeft (is_tail_refl _) _)
      exact is_tail_restore_callee_save _ _ _
  | Lreturn =>
      simp only [transl_instr, restore_callee_save]
      apply isTailTrans (isTailConsLeft (is_tail_refl _) _)
      exact is_tail_restore_callee_save _ _ _
  | _ => exact isTailConsLeft (is_tail_refl _) _

theorem is_tail_transl_code {frame : frame_env} {first second : Linear.code}
    (h : is_tail first second) :
    is_tail (transl_code frame first) (transl_code frame second) := by
  induction h with
  | is_tail_refl => exact is_tail_refl _
  | is_tail_cons instr rest whole _ ih =>
      rw [transl_code_eq]
      exact isTailTrans ih (is_tail_transl_instr frame instr _)

theorem is_tail_transf_function {f : Linear.function} {tf : Mach.function}
    {code : Linear.code} (htrans : transf_function f = .OK tf)
    (htail : is_tail code f.fn_code) :
    is_tail (transl_code (make_env (function_bounds f)) code)
      tf.fn_code := by
  rw [transfFunctionEqFrame htrans]
  simp only
  apply isTailTrans (is_tail_transl_code htail)
  exact is_tail_save_callee_save _ _ _

/-! # Semantic preservation -/

/-- Preservation / translation of global symbols and functions. -/
theorem symbols_preserved {p : Linear.program} {tp : Mach.program}
    (hprog : match_prog p tp) (id : AST.ident) :
    Genv.find_symbol (Genv.globalenv tp) id = Genv.find_symbol (Genv.globalenv p) id :=
  Genv.find_symbol_transf_partial hprog id

theorem senv_preserved {p : Linear.program} {tp : Mach.program}
    (hprog : match_prog p tp) :
    Senv.equiv (Genv.to_senv (Genv.globalenv p)) (Genv.to_senv (Genv.globalenv tp)) :=
  Genv.senv_match hprog

-- Lean: `senv_preserved` as the equality of the port's symbol environments (used by the
-- simulation proofs below).
private theorem senv_preserved_eq {p : Linear.program} {tp : Mach.program}
    (hprog : match_prog p tp) :
    Genv.to_senv (Genv.globalenv tp) = Genv.to_senv (Genv.globalenv p) := by
  obtain ⟨hfind, hpublic, hvolatile⟩ := Genv.senv_match hprog
  have hnext : (Genv.globalenv tp).genv_next = (Genv.globalenv p).genv_next :=
    (Genv.globalenvs_match hprog).mge_next
  have hinvert : ∀ b, Genv.invert_symbol (Genv.globalenv tp) b =
      Genv.invert_symbol (Genv.globalenv p) b := by
    intro b
    cases h1 : Genv.invert_symbol (Genv.globalenv p) b with
    | some id =>
        exact Genv.find_invert_symbol _ _ _
          ((hfind id).trans (Genv.invert_find_symbol _ _ _ h1))
    | none =>
        cases h2 : Genv.invert_symbol (Genv.globalenv tp) b with
        | none => rfl
        | some id =>
            have := Genv.find_invert_symbol _ _ _
              ((hfind id).symm.trans (Genv.invert_find_symbol _ _ _ h2))
            rw [h1] at this; cases this
  unfold Genv.to_senv
  congr 1
  · exact funext hfind
  · exact funext hpublic
  · exact funext hinvert
  · exact funext hvolatile

theorem functions_translated {p : Linear.program} {tp : Mach.program}
    (hprog : match_prog p tp) {value : val} {fd : Linear.fundef}
    (hfind : Genv.find_funct (Genv.globalenv p) value = some fd) :
    ∃ tfd, Genv.find_funct (Genv.globalenv tp) value = some tfd ∧
      Stacking.transf_fundef fd = .OK tfd :=
  Genv.find_funct_transf_partial hprog value fd hfind

theorem function_ptr_translated {p : Linear.program} {tp : Mach.program}
    (hprog : match_prog p tp) {block : block} {fd : Linear.fundef}
    (hfind : Genv.find_funct_ptr (Genv.globalenv p) block = some fd) :
    ∃ tfd, Genv.find_funct_ptr (Genv.globalenv tp) block = some tfd ∧
      Stacking.transf_fundef fd = .OK tfd :=
  Genv.find_funct_ptr_transf_partial hprog block fd hfind

theorem sig_preserved {fd : Linear.fundef} {tfd : Mach.fundef}
    (htrans : Stacking.transf_fundef fd = .OK tfd) : Mach.funsig tfd = Linear.funsig fd := by
  cases fd with
  | External ef =>
      simp [Stacking.transf_fundef, AST.transf_partial_fundef] at htrans
      subst tfd
      rfl
  | Internal f =>
      simp only [Stacking.transf_fundef, AST.transf_partial_fundef, Errors.res.map] at htrans
      cases hfun : transf_function f with
      | Error message => rw [hfun] at htrans; contradiction
      | OK tf =>
          rw [hfun] at htrans
          cases htrans
          rw [transfFunctionEqFrame hfun]
          rfl

-- Lean: the function blocks are mapped to themselves (Rocq: the `DOMAIN` and `FUNCTIONS`
-- fields of `globalenv_preserved`, inline).
private theorem globalenvInjectFunctions {F V : Type} {genv : Genv.t F V} {inj : meminj} {m : Mem.mem}
    (hglobal : m |= globalenv_inject genv inj) {block : block} {fd : F}
    (hfind : Genv.find_funct_ptr genv block = some fd) : inj block = some (block, 0) := by
  obtain ⟨bound, _, hpres⟩ := hglobal
  cases hpres with
  | globalenv_preserved_intro DOMAIN _ _ FUNCTIONS _ => exact DOMAIN _ (FUNCTIONS _ _ hfind)

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem injectFunctionPointerEq {genv : Linear.genv} {inj : meminj} {m : Mem.mem}
    {value target : val} {fd : Linear.fundef}
    (hfind : Genv.find_funct genv value = some fd)
    (hglobal : m |= globalenv_inject genv inj)
    (hval : Val.inject inj value target) : target = value := by
  cases value with
  | Vundef => simp [Genv.find_funct] at hfind
  | Vint i => simp [Genv.find_funct] at hfind
  | Vlong i => simp [Genv.find_funct] at hfind
  | Vfloat x => simp [Genv.find_funct] at hfind
  | Vsingle x => simp [Genv.find_funct] at hfind
  | Vptr block ofs =>
      cases hzero : ofs == Ptrofs.zero with
      | false => simp [Genv.find_funct, ne_of_beq_false hzero] at hfind
      | true =>
          have hptr : Genv.find_funct_ptr genv block = some fd := by
            simpa [Genv.find_funct, beq_iff_eq.mp hzero] using hfind
          cases hval with
          | inject_ptr _ _ targetBlock targetOfs delta hm hoff =>
              rw [globalenvInjectFunctions hglobal hptr] at hm
              simp only [Option.some.injEq, Prod.mk.injEq] at hm
              rcases hm with ⟨rfl, rfl⟩
              rw [hoff]
              have hz : ofs = Ptrofs.zero := beq_iff_eq.mp hzero
              subst ofs
              simp [Ptrofs.add, Ptrofs.repr, Ptrofs.zero, Wrd.add, Wrd.repr]

theorem find_function_translated {p : Linear.program} {tp : Mach.program}
    (hprog : match_prog p tp) {inj : meminj} {locs : Linear.locset} {regs : Mach.regset}
    {m : Mem.mem} {fn : Sum mreg AST.ident} {fd : Linear.fundef}
    (hregs : agree_regs inj locs regs)
    (hglobal : m |= globalenv_inject (Genv.globalenv p) inj)
    (hfind : Linear.find_function (Genv.globalenv p) fn locs = some fd) :
    ∃ block tfd,
      Mach.find_function_ptr (Genv.globalenv tp) fn regs = some block ∧
      Genv.find_funct_ptr (Genv.globalenv tp) block = some tfd ∧
      Stacking.transf_fundef fd = .OK tfd := by
  cases fn with
  | inl reg =>
      simp only [Linear.find_function] at hfind
      have heq := injectFunctionPointerEq hfind hglobal (hregs reg)
      simp only [Mach.find_function_ptr]
      rw [heq]
      cases hvalue : locs (.R reg) with
      | Vundef => simp [Genv.find_funct, hvalue] at hfind
      | Vint i => simp [Genv.find_funct, hvalue] at hfind
      | Vlong i => simp [Genv.find_funct, hvalue] at hfind
      | Vfloat x => simp [Genv.find_funct, hvalue] at hfind
      | Vsingle x => simp [Genv.find_funct, hvalue] at hfind
      | Vptr block ofs =>
          cases hzero : ofs == Ptrofs.zero with
          | false => simp [Genv.find_funct, hvalue, ne_of_beq_false hzero] at hfind
          | true =>
              have hptr : Genv.find_funct_ptr (Genv.globalenv p) block = some fd := by
                simpa [Genv.find_funct, hvalue, beq_iff_eq.mp hzero] using hfind
              obtain ⟨tfd, htfind, htrans⟩ := function_ptr_translated hprog hptr
              exact ⟨block, tfd, by simp [Mach.find_function_ptr, hvalue, hzero, Ptrofs.eq, Wrd.eq],
                htfind, htrans⟩
  | inr id =>
      simp only [Linear.find_function] at hfind
      cases hsymbol : Genv.find_symbol (Genv.globalenv p) id with
      | none => simp [hsymbol] at hfind
      | some block =>
          rw [hsymbol] at hfind
          obtain ⟨tfd, htfind, htrans⟩ := function_ptr_translated hprog hfind
          refine ⟨block, tfd, ?_, htfind, htrans⟩
          simp [Mach.find_function_ptr, symbols_preserved hprog id, hsymbol]

/-! Preservation of the arguments to an external call. -/

section EXTERNAL_ARGUMENTS

theorem transl_external_argument
    {targetGe : Mach.genv} {inj : meminj}
    {sourceStack : List Linear.stackframe} {targetStack : List Mach.stackframe}
    {sig : AST.signature} {locs : Linear.locset} {regs : Mach.regset}
    {targetMem : Mem.mem} {loc : loc}
    (hstacks : match_stacks targetGe inj sourceStack targetStack sig)
    (hregs : agree_regs inj locs regs)
    (hargs : agree_outgoing_arguments sig locs
      (Linear.parent_locset sourceStack))
    (hcontents : targetMem |= stack_contents inj sourceStack targetStack)
    (hmem : loc ∈ AST.regs_of_rpairs (loc_arguments sig)) :
    ∃ targetValue,
      Mach.extcall_arg regs targetMem (Mach.parent_sp targetStack) loc targetValue ∧
      Val.inject inj (locs loc) targetValue := by
  have haccept := Conventions.loc_arguments_acceptable_2 sig _ hmem
  cases loc with
  | R reg => exact ⟨regs reg, .extcall_arg_reg reg, hregs reg⟩
  | S slot ofs ty =>
      cases slot with
      | Local => simp [loc_argument_acceptable] at haccept
      | Incoming => simp [loc_argument_acceptable] at haccept
      | Outgoing =>
          cases hstacks with
          | match_stacks_empty _ hpossible => exact False.elim (hpossible _ hmem)
          | match_stacks_cons callerF callerSp callerLocs callerCode sourceTail callerFb targetBlock
              retaddr targetCode targetTail _ callerTf htail hfind htrans hcode hsp
              hret hlocs hbound htailStacks =>
              have hframe :
                  targetMem |= (frame_contents callerF inj targetBlock callerLocs
                      (Linear.parent_locset sourceTail) (Mach.parent_sp targetTail)
                      (Mach.parent_ra targetTail) **
                    stack_contents inj sourceTail targetTail) := by
                simpa [stack_contents] using hcontents
              obtain ⟨targetValue, hload, hvalue⟩ := frame_get_outgoing _ _ _ _ _ _ _ _ _ _ hframe
                (hbound ofs ty hmem) (by simp [slot_valid, haccept.1, haccept.2])
              refine ⟨targetValue, ?_, ?_⟩
              · exact .extcall_arg_stack ofs ty targetValue
                  (by simpa [Mach.parent_sp, offset_arg] using hload)
              · rw [hargs ty ofs hmem]
                exact hvalue

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem longofwordsInject {inj : meminj} {hi targetHi lo targetLo : val}
    (hhi : Val.inject inj hi targetHi) (hlo : Val.inject inj lo targetLo) :
    Val.inject inj (Val.longofwords hi lo) (Val.longofwords targetHi targetLo) := by
  cases hhi <;> cases hlo <;> simp [Val.longofwords] <;>
    first | exact .inject_long _ | exact .val_inject_undef _

theorem transl_external_argument_2
    {targetGe : Mach.genv} {inj : meminj}
    {sourceStack : List Linear.stackframe} {targetStack : List Mach.stackframe}
    {sig : AST.signature} {locs : Linear.locset} {regs : Mach.regset}
    {targetMem : Mem.mem} {pair : AST.rpair loc}
    (hstacks : match_stacks targetGe inj sourceStack targetStack sig)
    (hregs : agree_regs inj locs regs)
    (hargs : agree_outgoing_arguments sig locs
      (Linear.parent_locset sourceStack))
    (hcontents : targetMem |= stack_contents inj sourceStack targetStack)
    (hmem : pair ∈ loc_arguments sig) :
    ∃ targetValue,
      Mach.extcall_arg_pair regs targetMem (Mach.parent_sp targetStack) pair targetValue ∧
      Val.inject inj (Locmap.getpair pair locs) targetValue := by
  cases pair with
  | One loc =>
      have hloc : loc ∈ AST.regs_of_rpairs (loc_arguments sig) :=
        AST.in_regs_of_rpairs _ (.One loc) (by simp [AST.regs_of_rpair]) _ hmem
      obtain ⟨targetValue, heval, hvalue⟩ := transl_external_argument
        hstacks hregs hargs hcontents hloc
      exact ⟨targetValue, .extcall_arg_one loc targetValue heval, by simpa [Locmap.getpair] using hvalue⟩
  | Twolong hi lo =>
      have hhi : hi ∈ AST.regs_of_rpairs (loc_arguments sig) :=
        AST.in_regs_of_rpairs _ (.Twolong hi lo) (by simp [AST.regs_of_rpair]) _ hmem
      have hlo : lo ∈ AST.regs_of_rpairs (loc_arguments sig) :=
        AST.in_regs_of_rpairs _ (.Twolong hi lo) (by simp [AST.regs_of_rpair]) _ hmem
      obtain ⟨targetHi, hevalHi, hvalueHi⟩ := transl_external_argument
        hstacks hregs hargs hcontents hhi
      obtain ⟨targetLo, hevalLo, hvalueLo⟩ := transl_external_argument
        hstacks hregs hargs hcontents hlo
      exact ⟨Val.longofwords targetHi targetLo,
        .extcall_arg_twolong hi lo targetHi targetLo hevalHi hevalLo,
        by simpa [Locmap.getpair] using longofwordsInject hvalueHi hvalueLo⟩

theorem transl_external_arguments_rec
    {targetGe : Mach.genv} {inj : meminj}
    {sourceStack : List Linear.stackframe} {targetStack : List Mach.stackframe}
    {sig : AST.signature} {ls : Linear.locset} {regs : Mach.regset}
    {targetMem : Mem.mem}
    (hstacks : match_stacks targetGe inj sourceStack targetStack sig)
    (hregs : agree_regs inj ls regs)
    (hargs : agree_outgoing_arguments sig ls
      (Linear.parent_locset sourceStack))
    (hcontents : targetMem |= stack_contents inj sourceStack targetStack) :
    ∀ locs,
    (∀ p, p ∈ locs → p ∈ loc_arguments sig) →
    ∃ vl,
        list_forall2 (Mach.extcall_arg_pair regs targetMem (Mach.parent_sp targetStack)) locs vl
     ∧ Val.inject_list inj (locs.map (fun p => Locmap.getpair p ls)) vl := by
  intro rest hsubset
  induction rest with
  | nil => exact ⟨[], .list_forall2_nil, .inject_list_nil⟩
  | cons pair rest ih =>
      obtain ⟨targetValue, heval, hvalue⟩ := transl_external_argument_2
        hstacks hregs hargs hcontents (hsubset pair (by simp))
      obtain ⟨targetValues, hevals, hvalues⟩ := ih
        (fun other hm => hsubset other (by simp [hm]))
      exact ⟨targetValue :: targetValues, .list_forall2_cons _ _ _ _ heval hevals,
        .inject_list_cons hvalue hvalues⟩

theorem transl_external_arguments
    {targetGe : Mach.genv} {inj : meminj}
    {sourceStack : List Linear.stackframe} {targetStack : List Mach.stackframe}
    {sig : AST.signature} {locs : Linear.locset} {regs : Mach.regset}
    {targetMem : Mem.mem}
    (hstacks : match_stacks targetGe inj sourceStack targetStack sig)
    (hregs : agree_regs inj locs regs)
    (hargs : agree_outgoing_arguments sig locs
      (Linear.parent_locset sourceStack))
    (hcontents : targetMem |= stack_contents inj sourceStack targetStack) :
    ∃ targetValues,
      Mach.extcall_arguments regs targetMem (Mach.parent_sp targetStack) sig targetValues ∧
      Val.inject_list inj
        ((loc_arguments sig).map (fun pair => Locmap.getpair pair locs)) targetValues := by
  exact transl_external_arguments_rec hstacks hregs hargs hcontents _ (fun _ h => h)

end EXTERNAL_ARGUMENTS

/-! Preservation of the arguments to a builtin. -/

section BUILTIN_ARGUMENTS

-- Lean: `Mem.loadv_inject` over `Val.inject` (Rocq: `Mem.loadv_inject` inline).
private theorem loadvInject {inj : meminj} {source target : Mem.mem}
    (hinj : Mem.inject inj source target)
    {chunk : AST.memory_chunk} {addr targetAddr value : val}
    (haddr : Val.inject inj addr targetAddr)
    (hload : Mem.loadv chunk source addr = some value) :
    ∃ targetValue, Mem.loadv chunk target targetAddr = some targetValue ∧
      Val.inject inj value targetValue := by
  obtain ⟨v2, A, B⟩ := Mem.loadv_inject _ _ _ _ _ _ _ hinj hload haddr
  exact ⟨v2, A, B⟩

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem addptrInject {inj : meminj} {left targetLeft right targetRight : val}
    (hl : Val.inject inj left targetLeft) (hr : Val.inject inj right targetRight) :
    Val.inject inj (if Archi.ptr64 then Val.addl left right else Val.add left right)
      (if Archi.ptr64 then Val.addl targetLeft targetRight else
        Val.add targetLeft targetRight) := by
  simpa [Archi.ptr64] using Val.addl_inject _ _ _ _ _ hl hr

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem stackAddressInject {inj : meminj} {sourceBlock targetBlock : block}
    {delta : Int} (hsp : inj sourceBlock = some (targetBlock, delta))
    (ofs : Ptrofs) :
    Val.inject inj (Val.offset_ptr (.Vptr sourceBlock Ptrofs.zero) ofs)
      (Val.offset_ptr (.Vptr targetBlock Ptrofs.zero)
        (Ptrofs.add ofs (Ptrofs.repr delta))) := by
  have hbase : Val.inject inj (.Vptr sourceBlock Ptrofs.zero)
      (.Vptr targetBlock (Ptrofs.repr delta)) :=
    .inject_ptr sourceBlock Ptrofs.zero targetBlock (Ptrofs.repr delta) delta hsp (by
      simp [Ptrofs.zero, Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr])
  have hoff := Val.offset_ptr_inject _ _ _ ofs hbase
  have heq :
      Val.offset_ptr (.Vptr targetBlock (Ptrofs.repr delta)) ofs =
        Val.offset_ptr (.Vptr targetBlock Ptrofs.zero)
          (Ptrofs.add ofs (Ptrofs.repr delta)) := by
    simp only [Val.offset_ptr, Ptrofs.add]
    apply congrArg (Vptr targetBlock)
    change Ptrofs.repr delta + ofs = (0#64) + (ofs + Ptrofs.repr delta)
    simp only [BitVec.zero_add]
    exact BitVec.add_comm _ _
  rw [← heq]
  exact hoff

-- Lean: symbol addresses inject into themselves (Rocq: `symbol_address_inject` inline, from the
-- `SYMBOLS` and `DOMAIN` fields of `globalenv_inject`).
private theorem symbolAddressInjectSelf {genv : Linear.genv} {inj : meminj}
    (hsymb : ∀ id b, Genv.find_symbol genv id = some b → inj b = some (b, 0))
    (id : AST.ident) (ofs : Ptrofs) :
    Val.inject inj (Senv.symbol_address (genv : Senv.t) id ofs)
      (Senv.symbol_address (genv : Senv.t) id ofs) := by
  unfold Senv.symbol_address
  cases hfind : (genv : Senv.t).find_symbol id with
  | none => exact .val_inject_undef _
  | some block =>
      exact .inject_ptr block ofs block ofs 0 (hsymb id block hfind) (by
        simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr])

-- Lean: `transl_builtin_arg_correct` for any source environment and any frame (the former
-- statement, used by the step lemma for builtins, which is stated for any environment).
private theorem translBuiltinArgGen
    {f : Linear.function} {inj : meminj} {sourceBlock targetBlock : block}
    {sourceLocs : Linear.locset} {targetRegs : Mach.regset}
    {sourceMem targetMem : Mem.mem} {sourceGe : Linear.genv}
    {arg : AST.builtin_arg loc} {value : val} {P : massert}
    {entryLocs : Linear.locset} {parent retaddr : val}
    (hsymb : ∀ id b, Genv.find_symbol sourceGe id = some b → inj b = some (b, 0))
    (hregs : agree_regs inj sourceLocs targetRegs)
    (hsp : inj sourceBlock = some
      (targetBlock, (make_env (function_bounds f)).fe_stack_data))
    (hinj : Mem.inject inj sourceMem targetMem)
    (hframe : targetMem |= (frame_contents f inj
      targetBlock sourceLocs entryLocs parent retaddr ** P))
    (hvalid : ∀ loc, loc ∈ AST.params_of_builtin_arg arg → loc_valid f loc = true)
    (hbound : ∀ slot ofs ty, (.S slot ofs ty) ∈ AST.params_of_builtin_arg arg →
      slot_within_bounds (function_bounds f) slot ofs ty)
    (heval : Events.eval_builtin_arg (sourceGe : Senv.t) sourceLocs
      (.Vptr sourceBlock Ptrofs.zero) sourceMem arg value) :
    ∃ targetValue,
      Events.eval_builtin_arg (sourceGe : Senv.t) targetRegs
        (.Vptr targetBlock Ptrofs.zero) targetMem
        (transl_builtin_arg (make_env (function_bounds f)) arg) targetValue ∧
      Val.inject inj value targetValue := by
  induction heval with
  | eval_BA loc =>
      cases loc with
      | R reg => exact ⟨_, .eval_BA _, hregs reg⟩
      | S slot ofs ty =>
          cases slot with
          | Local =>
              have hv := hvalid (.S .Local ofs ty)
                (by simp [AST.params_of_builtin_arg, AST.params_of_builtin_arg])
              simp only [loc_valid] at hv
              obtain ⟨loaded, hload, hvalue⟩ := frame_get_local _ _ _ _ _ _ _ _ _ P hframe
                (hbound .Local ofs ty
                  (by simp [AST.params_of_builtin_arg, AST.params_of_builtin_arg])) hv
              exact ⟨loaded, .eval_BA_loadstack _ _ _ hload, hvalue⟩
          | Incoming =>
              have hv := hvalid (.S .Incoming ofs ty)
                (by simp [AST.params_of_builtin_arg, AST.params_of_builtin_arg])
              simp [loc_valid] at hv
          | Outgoing =>
              have hv := hvalid (.S .Outgoing ofs ty)
                (by simp [AST.params_of_builtin_arg, AST.params_of_builtin_arg])
              simp [loc_valid] at hv
  | eval_BA_int n => exact ⟨_, .eval_BA_int n, .inject_int n⟩
  | eval_BA_long n => exact ⟨_, .eval_BA_long n, .inject_long n⟩
  | eval_BA_float n => exact ⟨_, .eval_BA_float n, .inject_float n⟩
  | eval_BA_single n => exact ⟨_, .eval_BA_single n, .inject_single n⟩
  | eval_BA_loadstack chunk ofs value hload =>
      have haddr := stackAddressInject hsp ofs
      obtain ⟨targetValue, htload, hvalue⟩ := loadvInject hinj haddr hload
      exact ⟨targetValue, .eval_BA_loadstack _ _ _ htload, hvalue⟩
  | eval_BA_addrstack ofs =>
      exact ⟨_, .eval_BA_addrstack _, stackAddressInject hsp ofs⟩
  | eval_BA_loadglobal chunk id ofs value hload =>
      have haddr := symbolAddressInjectSelf hsymb id ofs
      obtain ⟨targetValue, htload, hvalue⟩ := loadvInject hinj haddr hload
      exact ⟨targetValue, .eval_BA_loadglobal _ _ _ _ htload, hvalue⟩
  | eval_BA_addrglobal id ofs =>
      exact ⟨_, .eval_BA_addrglobal _ _, symbolAddressInjectSelf hsymb id ofs⟩
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihHi ihLo =>
      obtain ⟨thi, hehi, hvhi⟩ := ihHi
        (fun loc h => hvalid loc (by
          change loc ∈ (AST.params_of_builtin_arg hi) ++ (AST.params_of_builtin_arg lo)
          exact List.mem_append_left _ h))
        (fun slot ofs ty h => hbound slot ofs ty (by
          change S slot ofs ty ∈ (AST.params_of_builtin_arg hi) ++ (AST.params_of_builtin_arg lo)
          exact List.mem_append_left _ h))
      obtain ⟨tlo, helo, hvlo⟩ := ihLo
        (fun loc h => hvalid loc (by
          change loc ∈ (AST.params_of_builtin_arg hi) ++ (AST.params_of_builtin_arg lo)
          exact List.mem_append_right _ h))
        (fun slot ofs ty h => hbound slot ofs ty (by
          change S slot ofs ty ∈ (AST.params_of_builtin_arg hi) ++ (AST.params_of_builtin_arg lo)
          exact List.mem_append_right _ h))
      exact ⟨_, .eval_BA_splitlong _ _ _ _ hehi helo,
        longofwordsInject hvhi hvlo⟩
  | eval_BA_addptr left right vl vr hl hr ihLeft ihRight =>
      obtain ⟨tl, hel, hvl⟩ := ihLeft
        (fun loc h => hvalid loc (by
          change loc ∈ (AST.params_of_builtin_arg left) ++ (AST.params_of_builtin_arg right)
          exact List.mem_append_left _ h))
        (fun slot ofs ty h => hbound slot ofs ty (by
          change S slot ofs ty ∈ (AST.params_of_builtin_arg left) ++ (AST.params_of_builtin_arg right)
          exact List.mem_append_left _ h))
      obtain ⟨tr, her, hvr⟩ := ihRight
        (fun loc h => hvalid loc (by
          change loc ∈ (AST.params_of_builtin_arg left) ++ (AST.params_of_builtin_arg right)
          exact List.mem_append_right _ h))
        (fun slot ofs ty h => hbound slot ofs ty (by
          change S slot ofs ty ∈ (AST.params_of_builtin_arg left) ++ (AST.params_of_builtin_arg right)
          exact List.mem_append_right _ h))
      exact ⟨_, .eval_BA_addptr _ _ _ _ hel her, addptrInject hvl hvr⟩

-- Lean: `transl_builtin_args_correct` for any source environment and any frame.
private theorem translBuiltinArgsGen
    {f : Linear.function} {inj : meminj} {sourceBlock targetBlock : block}
    {sourceLocs : Linear.locset} {targetRegs : Mach.regset}
    {sourceMem targetMem : Mem.mem} {sourceGe : Linear.genv}
    {args : List (AST.builtin_arg loc)} {values : List val} {P : massert}
    {entryLocs : Linear.locset} {parent retaddr : val}
    (hsymb : ∀ id b, Genv.find_symbol sourceGe id = some b → inj b = some (b, 0))
    (hregs : agree_regs inj sourceLocs targetRegs)
    (hsp : inj sourceBlock = some
      (targetBlock, (make_env (function_bounds f)).fe_stack_data))
    (hinj : Mem.inject inj sourceMem targetMem)
    (hframe : targetMem |= (frame_contents f inj
      targetBlock sourceLocs entryLocs parent retaddr ** P))
    (hvalid : ∀ loc, loc ∈ AST.params_of_builtin_args args →
      loc_valid f loc = true)
    (hbound : ∀ slot ofs ty, (.S slot ofs ty) ∈ AST.params_of_builtin_args args →
      slot_within_bounds (function_bounds f) slot ofs ty)
    (heval : Events.eval_builtin_args (sourceGe : Senv.t) sourceLocs
      (.Vptr sourceBlock Ptrofs.zero) sourceMem args values) :
    ∃ targetValues,
      Events.eval_builtin_args (sourceGe : Senv.t) targetRegs
        (.Vptr targetBlock Ptrofs.zero) targetMem
        (args.map (transl_builtin_arg (make_env (function_bounds f)))) targetValues ∧
      Val.inject_list inj values targetValues := by
  unfold Events.eval_builtin_args at heval ⊢
  induction heval with
  | list_forall2_nil => exact ⟨[], .list_forall2_nil, .inject_list_nil⟩
  | list_forall2_cons arg args value values harg hargs ih =>
      obtain ⟨targetValue, htarg, hvalue⟩ := translBuiltinArgGen hsymb hregs
        hsp hinj hframe
        (fun loc h => hvalid loc (by
          change loc ∈ (AST.params_of_builtin_arg arg) ++ args.foldr (fun item rest => (AST.params_of_builtin_arg item) ++ rest) []
          exact List.mem_append_left _ h))
        (fun slot ofs ty h => hbound slot ofs ty (by
          change S slot ofs ty ∈
            (AST.params_of_builtin_arg arg) ++ args.foldr (fun item rest => (AST.params_of_builtin_arg item) ++ rest) []
          exact List.mem_append_left _ h)) harg
      obtain ⟨targetValues, htargs, hvalues⟩ := ih
        (fun loc h => hvalid loc (by
          change loc ∈ (AST.params_of_builtin_arg arg) ++ args.foldr (fun item rest => (AST.params_of_builtin_arg item) ++ rest) []
          exact List.mem_append_right _ h))
        (fun slot ofs ty h => hbound slot ofs ty (by
          change S slot ofs ty ∈
            (AST.params_of_builtin_arg arg) ++ args.foldr (fun item rest => (AST.params_of_builtin_arg item) ++ rest) []
          exact List.mem_append_right _ h))
      exact ⟨_, .list_forall2_cons _ _ _ _ htarg htargs, .inject_list_cons hvalue hvalues⟩

variable {f: Linear.function}
local notation "b" => function_bounds f
local notation "fe" => make_env (function_bounds f)
variable (j: meminj)
variable (m m': Mem.mem)
variable (ls ls0: Linear.locset)
variable (rs: Mach.regset)
variable (sp sp': block)
variable (parent retaddr: val)
-- Lean: the notations `fe` and `ge` are expanded in the section hypotheses (a notation is not
-- re-resolved when a section hypothesis is included in a theorem).
variable (INJ: j sp = some (sp', (make_env (function_bounds f)).fe_stack_data))
variable (AGR: agree_regs j ls rs)
variable (SEP: m' |= frame_contents f j sp' ls ls0 parent retaddr ** minjection j m **
  globalenv_inject (Genv.globalenv prog) j)

include INJ AGR SEP in
theorem transl_builtin_arg_correct :
    ∀ a v,
    Events.eval_builtin_arg (ge : Senv.t) ls (Vptr sp Ptrofs.zero) m a v →
    (∀ l, l ∈ AST.params_of_builtin_arg a → loc_valid f l = true) →
    (∀ sl ofs ty, S sl ofs ty ∈ AST.params_of_builtin_arg a → slot_within_bounds b sl ofs ty) →
    ∃ v',
       Events.eval_builtin_arg (ge : Senv.t) rs (Vptr sp' Ptrofs.zero) m' (transl_builtin_arg fe a) v'
    ∧ Val.inject j v v' := by
  intro a v H H0 H1
  have hsymb := (globalenv_inject_preserves_globals _ _ _ (sep_proj2 _ _ _ (sep_proj2 _ _ _ SEP))).1
  exact translBuiltinArgGen hsymb AGR INJ (sep_proj1 _ _ _ (sep_proj2 _ _ _ SEP)) SEP H0 H1 H

include INJ AGR SEP in
theorem transl_builtin_args_correct :
    ∀ al vl,
    Events.eval_builtin_args (ge : Senv.t) ls (Vptr sp Ptrofs.zero) m al vl →
    (∀ l, l ∈ AST.params_of_builtin_args al → loc_valid f l = true) →
    (∀ sl ofs ty, S sl ofs ty ∈ AST.params_of_builtin_args al → slot_within_bounds b sl ofs ty) →
    ∃ vl',
       Events.eval_builtin_args (ge : Senv.t) rs (Vptr sp' Ptrofs.zero) m' (List.map (transl_builtin_arg fe) al) vl'
    ∧ Val.inject_list j vl vl' := by
  intro al vl H H0 H1
  have hsymb := (globalenv_inject_preserves_globals _ _ _ (sep_proj2 _ _ _ (sep_proj2 _ _ _ SEP))).1
  obtain ⟨vl', A, B⟩ := translBuiltinArgsGen hsymb AGR INJ (sep_proj1 _ _ _ (sep_proj2 _ _ _ SEP))
    SEP H0 H1 H
  exact ⟨vl', A, B⟩

end BUILTIN_ARGUMENTS

-- Lean: the symbol environments of the source and target programs are related by an injection
-- that preserves the globals (Rocq: inside `external_call_parallel_rule` and `symbols_inject`).
private theorem globalBlocksSymbolsInject {p : Linear.program} {tp : Mach.program}
    (hprog : match_prog p tp) {inj : meminj}
    (h : Events.meminj_preserves_globals (Genv.globalenv p) inj) :
    Events.symbols_inject inj (Genv.to_senv (Genv.globalenv p))
      (Genv.to_senv (Genv.globalenv tp)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id
    simpa only [Genv.toSenv_publicSymbol] using congrArg
      (fun s => s.public_symbol id) (senv_preserved_eq hprog)
  · intro id sourceBlock targetBlock delta hm hs
    simp only [Genv.toSenv_findSymbol] at hs ⊢
    have hidentity := h.1 id sourceBlock hs
    rw [hidentity] at hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨rfl, by rw [symbols_preserved hprog]; exact hs⟩
  · intro id block _ hs
    simp only [Genv.toSenv_findSymbol] at hs ⊢
    exact ⟨block, h.1 id block hs, by
      rw [symbols_preserved hprog]
      exact hs⟩
  · intro sourceBlock targetBlock delta hm
    cases hs : Genv.find_var_info (Genv.globalenv p) sourceBlock with
    | some gv =>
        have hidentity := h.2.1 sourceBlock gv hs
        rw [hidentity] at hm
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa only [Genv.toSenv_blockIsVolatile] using congrArg
          (fun s => s.block_is_volatile sourceBlock) (senv_preserved_eq hprog)
    | none =>
        cases ht : Genv.find_var_info (Genv.globalenv p) targetBlock with
        | none =>
            have heq := congrArg (fun s => s.block_is_volatile targetBlock)
              (senv_preserved_eq hprog)
            simpa [Genv.toSenv_blockIsVolatile, Genv.block_is_volatile, hs, ht] using heq
        | some gv =>
            have heq := h.2.2 sourceBlock targetBlock delta gv ht hm
            subst targetBlock
            rw [hs] at ht
            contradiction

/-- The proof of semantic preservation relies on simulation diagrams
  of the following form:
<<
           st1 --------------- st2
            |                   |
           t|                  +|t
            |                   |
            v                   v
           st1'--------------- st2'
>>
  Matching between source and target states is defined by `match_states`
  below.  It implies:
- Satisfaction of the separation logic assertions that describe the contents
  of memory.  This is a separating conjunction of facts about:
-- the current stack frame
-- the frames in the call stack
-- the injection from the Linear memory state into the Mach memory state
-- the preservation of the global environment.
- Agreement between, on the Linear side, the location sets `ls`
  and `parent_locset s` of the current function and its caller,
  and on the Mach side the register set `rs`.
- The Linear code `c` is a suffix of the code of the
  function `f` being executed.
- Well-typedness of `f`. -/
inductive match_states (sourceGe : Linear.genv) (targetGe : Mach.genv) :
    Linear.state → Mach.state → Prop where
  | match_states_intro (sourceStack f sourceBlock code locs sourceMem targetStack fb
      targetBlock regs targetMem inj tf) :
      match_stacks targetGe inj sourceStack targetStack f.fn_sig →
      transf_function f = .OK tf →
      Genv.find_funct_ptr targetGe fb = some (.Internal tf) →
      agree_regs inj locs regs →
      agree_locs f locs (Linear.parent_locset sourceStack) →
      inj sourceBlock = some (targetBlock, (make_env (function_bounds f)).fe_stack_data) →
      is_tail code f.fn_code →
      targetMem |= (frame_contents f inj targetBlock
          locs (Linear.parent_locset sourceStack) (Mach.parent_sp targetStack)
          (Mach.parent_ra targetStack) **
        stack_contents inj sourceStack targetStack **
        minjection inj sourceMem **
        globalenv_inject sourceGe inj) →
      match_states sourceGe targetGe
        (.State sourceStack f (.Vptr sourceBlock Ptrofs.zero) code locs sourceMem)
        (.State targetStack fb (.Vptr targetBlock Ptrofs.zero)
          (transl_code (make_env (function_bounds f)) code) regs targetMem)
  | match_states_call (sourceStack fd locs sourceMem targetStack fb regs targetMem inj tfd) :
      match_stacks targetGe inj sourceStack targetStack (Linear.funsig fd) →
      Stacking.transf_fundef fd = .OK tfd →
      Genv.find_funct_ptr targetGe fb = some tfd →
      agree_regs inj locs regs →
      targetMem |= (stack_contents inj sourceStack targetStack **
        minjection inj sourceMem **
        globalenv_inject sourceGe inj) →
      match_states sourceGe targetGe (.Callstate sourceStack fd locs sourceMem)
        (.Callstate targetStack fb regs targetMem)
  | match_states_return (sourceStack locs sourceMem targetStack regs targetMem inj sig) :
      match_stacks targetGe inj sourceStack targetStack sig →
      agree_regs inj locs regs →
      targetMem |= (stack_contents inj sourceStack targetStack **
        minjection inj sourceMem **
        globalenv_inject sourceGe inj) →
      match_states sourceGe targetGe (.Returnstate sourceStack locs sourceMem)
        (.Returnstate targetStack regs targetMem)

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private def StepSimulationResult (S : ExtSpec) (returnAddressOffset : Mach.ReturnAddressOffset)
    (sourceGe : Linear.genv) (targetGe : Mach.genv)
    (source : Linear.state) (trace : Events.trace) (source' : Linear.state)
    (target : Mach.state) : Prop :=
  ∃ target', plus (Mach.step S returnAddressOffset) targetGe target trace target' ∧
    match_states sourceGe targetGe source' target'

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepLabel (S : ExtSpec) (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {stack f block label code locs mem target}
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero) (.Llabel label :: code) locs mem)
      target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero) (.Llabel label :: code) locs mem) Events.E0
      (.State stack f (.Vptr block Ptrofs.zero) code locs mem) target := by
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (.exec_Mlabel _ _ _ _ _ _ _), ?_⟩
      exact match_states.match_states_intro stack f block code locs mem
        targetStack fb targetBlock regs targetMem inj tf 
        hstacks htrans hfind hregs hlocs hsp
        (isTailTrans
          (isTailConsLeft (is_tail_refl code) (.Llabel label)) htail)
        hsep

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepGoto (S : ExtSpec) (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {stack f block label code locs mem found target}
    (hlabel : Linear.find_label label f.fn_code = some found)
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero) (.Lgoto label :: code) locs mem)
      target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero) (.Lgoto label :: code) locs mem) Events.E0
      (.State stack f (.Vptr block Ptrofs.zero) found locs mem) target := by
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (.exec_Mgoto _ _ _ _ _ _ _ _ _ hfind
        (transl_find_label htrans hlabel)), ?_⟩
      exact match_states.match_states_intro stack f block found locs mem targetStack fb
        targetBlock regs targetMem inj tf  hstacks htrans hfind
        hregs hlocs hsp (find_label_tail _ _ _ hlabel) hsep

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem injectVintEq {inj : meminj} {value : val} {n : I32}
    (h : Val.inject inj (.Vint n) value) : value = .Vint n := by
  cases h
  rfl

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepCondTrue (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {stack f block cond args label code locs mem locs' found target}
    (heval : Op.eval_condition cond (Linear.reglist locs args) mem = some true)
    (hlocs' : locs' = LTL.undef_regs (destroyed_by_cond cond) locs)
    (hlabel : Linear.find_label label f.fn_code = some found)
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lcond cond args label :: code) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lcond cond args label :: code) locs mem) Events.E0
      (.State stack f (.Vptr block Ptrofs.zero) found locs' mem) target := by
  subst locs'
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have hinj : Mem.inject inj mem targetMem := hsep.2.1.2.1.1
      have hcond := Op.eval_condition_inject _ _ _ _ _ _ (agree_reglist hregs args) hinj heval
      let regs' := Mach.undef_regs (destroyed_by_cond cond) regs
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_Mcond_true targetStack fb tf
        (.Vptr targetBlock Ptrofs.zero) cond args label
        (transl_code (make_env (function_bounds f)) code) regs targetMem
        (transl_code (make_env (function_bounds f)) found) regs'
        hcond hfind (transl_find_label htrans hlabel) rfl), ?_⟩
      exact match_states.match_states_intro stack f block found
        (LTL.undef_regs (destroyed_by_cond cond) locs) mem targetStack fb targetBlock
        regs' targetMem inj tf  hstacks htrans hfind
        (agree_regs_undef_regs hregs)
        (agreeLocsUndefCallerSaved hlocs (destroyedByCondCallerSave cond)) hsp
        (find_label_tail _ _ _ hlabel)
        (frame_undef_regs _ _ _ _ _ _ _ _ _ hsep)

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepCondFalse (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {stack f block cond args label code locs mem locs' target}
    (heval : Op.eval_condition cond (Linear.reglist locs args) mem = some false)
    (hlocs' : locs' = LTL.undef_regs (destroyed_by_cond cond) locs)
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lcond cond args label :: code) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lcond cond args label :: code) locs mem) Events.E0
      (.State stack f (.Vptr block Ptrofs.zero) code locs' mem) target := by
  subst locs'
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have hinj : Mem.inject inj mem targetMem := hsep.2.1.2.1.1
      have hcond := Op.eval_condition_inject _ _ _ _ _ _ (agree_reglist hregs args) hinj heval
      let regs' := Mach.undef_regs (destroyed_by_cond cond) regs
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_Mcond_false targetStack fb
        (.Vptr targetBlock Ptrofs.zero) cond args label
        (transl_code (make_env (function_bounds f)) code) regs targetMem regs'
        hcond rfl), ?_⟩
      exact match_states.match_states_intro stack f block code
        (LTL.undef_regs (destroyed_by_cond cond) locs) mem targetStack fb targetBlock
        regs' targetMem inj tf  hstacks htrans hfind
        (agree_regs_undef_regs hregs)
        (agreeLocsUndefCallerSaved hlocs (destroyedByCondCallerSave cond)) hsp
        (isTailTrans
          (isTailConsLeft (is_tail_refl code)
            (.Lcond cond args label)) htail)
        (frame_undef_regs _ _ _ _ _ _ _ _ _ hsep)

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepJumptable (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {stack f block arg table code locs mem index label found locs' target}
    (harg : locs (.R arg) = .Vint index)
    (hnth : list_nth_z table (Wrd.unsigned index) = some label)
    (hlabel : Linear.find_label label f.fn_code = some found)
    (hlocs' : locs' = LTL.undef_regs destroyed_by_jumptable locs)
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Ljumptable arg table :: code) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Ljumptable arg table :: code) locs mem) Events.E0
      (.State stack f (.Vptr block Ptrofs.zero) found locs' mem) target := by
  subst locs'
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have htarg : regs arg = .Vint index := by
        exact injectVintEq (harg ▸ hregs arg)
      let regs' := Mach.undef_regs destroyed_by_jumptable regs
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_Mjumptable targetStack fb tf
        (.Vptr targetBlock Ptrofs.zero) arg table
        (transl_code (make_env (function_bounds f)) code) regs targetMem index label
        (transl_code (make_env (function_bounds f)) found) regs'
        htarg hnth hfind (transl_find_label htrans hlabel) rfl), ?_⟩
      exact match_states.match_states_intro stack f block found
        (LTL.undef_regs destroyed_by_jumptable locs) mem targetStack fb targetBlock
        regs' targetMem inj tf  hstacks htrans hfind
        (agree_regs_undef_regs hregs)
        (agreeLocsUndefCallerSaved hlocs destroyedByJumptableCallerSave) hsp
        (find_label_tail _ _ _ hlabel)
        (frame_undef_regs _ _ _ _ _ _ _ _ _ hsep)

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem headMemOfTail {A : Type} {head : A} {tail whole : List A}
    (h : is_tail (head :: tail) whole) : head ∈ whole :=
  is_tail_in _ _ _ h

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepGetstackLocal (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {stack f block ofs ty dst code locs mem locs' target}
    (hlocs' : locs' = Locmap.set (.R dst) (locs (.S .Local ofs ty))
      (LTL.undef_regs (LTL.destroyed_by_getstack .Local) locs))
    (hwt : wt_state
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lgetstack .Local ofs ty dst :: code) locs mem))
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lgetstack .Local ofs ty dst :: code) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lgetstack .Local ofs ty dst :: code) locs mem) Events.E0
      (.State stack f (.Vptr block Ptrofs.zero) code locs' mem) target := by
  simp only [LTL.destroyed_by_getstack, LTL.undef_regs] at hlocs'
  subst locs'
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have hbounds := function_is_within_bounds f (.Lgetstack .Local ofs ty dst)
        (headMemOfTail htail)
      have hvalid := wt_state_getstack _ _ _ _ _ _ _ _ _ _ hwt
      obtain ⟨targetValue, hload, hinject⟩ :=
        frame_get_local _ _ _ _ _ _ _ _ _ _ hsep hbounds.1 hvalid
      let regs' := Mach.Regmap.set dst targetValue regs
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_Mgetstack targetStack fb
        (.Vptr targetBlock Ptrofs.zero)
        (Ptrofs.repr (offset_local (make_env (function_bounds f)) ofs)) ty dst
        (transl_code (make_env (function_bounds f)) code) regs targetMem targetValue
        hload), ?_⟩
      exact match_states.match_states_intro stack f block code
        (Locmap.set (.R dst) (locs (.S .Local ofs ty)) locs) mem targetStack fb
        targetBlock regs' targetMem inj tf  hstacks htrans hfind
        (agree_regs_set_reg hregs hinject) (agree_locs_set_reg hlocs hbounds.2) hsp
        (isTailTrans
          (isTailConsLeft (is_tail_refl code)
            (.Lgetstack .Local ofs ty dst)) htail)
        (frame_set_reg dst (locs (.S .Local ofs ty)) _ _ _ _ _ _ _ _ hsep)

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepGetstackOutgoing (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {stack f block ofs ty dst code locs mem locs' target}
    (hlocs' : locs' = Locmap.set (.R dst) (locs (.S .Outgoing ofs ty))
      (LTL.undef_regs (LTL.destroyed_by_getstack .Outgoing) locs))
    (hwt : wt_state
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lgetstack .Outgoing ofs ty dst :: code) locs mem))
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lgetstack .Outgoing ofs ty dst :: code) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lgetstack .Outgoing ofs ty dst :: code) locs mem) Events.E0
      (.State stack f (.Vptr block Ptrofs.zero) code locs' mem) target := by
  simp only [LTL.destroyed_by_getstack, LTL.undef_regs] at hlocs'
  subst locs'
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have hbounds := function_is_within_bounds f (.Lgetstack .Outgoing ofs ty dst)
        (headMemOfTail htail)
      have hvalid := wt_state_getstack _ _ _ _ _ _ _ _ _ _ hwt
      obtain ⟨targetValue, hload, hinject⟩ :=
        frame_get_outgoing _ _ _ _ _ _ _ _ _ _ hsep hbounds.1 hvalid
      let regs' := Mach.Regmap.set dst targetValue regs
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_Mgetstack targetStack fb
        (.Vptr targetBlock Ptrofs.zero) (Ptrofs.repr (offset_arg ofs)) ty dst
        (transl_code (make_env (function_bounds f)) code) regs targetMem targetValue
        hload), ?_⟩
      exact match_states.match_states_intro stack f block code
        (Locmap.set (.R dst) (locs (.S .Outgoing ofs ty)) locs) mem targetStack fb
        targetBlock regs' targetMem inj tf  hstacks htrans hfind
        (agree_regs_set_reg hregs hinject) (agree_locs_set_reg hlocs hbounds.2) hsp
        (isTailTrans
          (isTailConsLeft (is_tail_refl code)
            (.Lgetstack .Outgoing ofs ty dst)) htail)
        (frame_set_reg dst (locs (.S .Outgoing ofs ty)) _ _ _ _ _ _ _ _ hsep)

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepGetstackIncoming (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {stack f block ofs ty dst code locs mem locs' target}
    (hlocs' : locs' = Locmap.set (.R dst) (locs (.S .Incoming ofs ty))
      (LTL.undef_regs (LTL.destroyed_by_getstack .Incoming) locs))
    (hwt : wt_state
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lgetstack .Incoming ofs ty dst :: code) locs mem))
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lgetstack .Incoming ofs ty dst :: code) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lgetstack .Incoming ofs ty dst :: code) locs mem) Events.E0
      (.State stack f (.Vptr block Ptrofs.zero) code locs' mem) target := by
  subst locs'
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have hbounds := function_is_within_bounds f (.Lgetstack .Incoming ofs ty dst)
        (headMemOfTail htail)
      have hvalid := wt_state_getstack _ _ _ _ _ _ _ _ _ _ hwt
      have hparam : loc.S Incoming ofs ty ∈ AST.regs_of_rpairs (loc_parameters f.fn_sig) := by
        simp only [slot_valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
        exact hvalid.1
      have houtArg := Conventions.incoming_slot_in_parameters _ _ _ hparam
      cases hstacks with
      | match_stacks_empty sig hpossible =>
          exact False.elim (hpossible (.S .Outgoing ofs ty) houtArg)
      | match_stacks_cons callerF callerSp callerLocs callerCode sourceTail callerFb callerTargetSp
          retaddr callerTargetCode targetTail sig callerTf callerTail callerFind
          callerTrans callerCodeTrans callerSpInj retaddrType callerAgree callerArgs
          tailStacks =>
          have hstackContents := hsep.2.1.1
          simp only [stack_contents] at hstackContents
          have hslotValid := slot_outgoing_argument_valid callerF _ _ _ houtArg
          obtain ⟨targetValue, hload, hinjectCaller⟩ := frame_get_outgoing _ _ _ _ _ _ _ _ _ _
            hstackContents (callerArgs ofs ty houtArg) hslotValid
          have hinject : Val.inject inj (locs (.S .Incoming ofs ty)) targetValue := by
            rw [hlocs.agree_incoming ofs ty hparam]
            exact hinjectCaller
          have hparent := frame_get_parent _ _ _ _ _ _ _ _ hsep
          have hlink : tf.fn_link_ofs =
              Ptrofs.repr (make_env (function_bounds f)).fe_ofs_link := by
            rw [transfFunctionEqFrame htrans]
          let regs' := Mach.Regmap.set dst targetValue
            (Mach.Regmap.set temp_for_parent_frame .Vundef regs)
          rw [transl_code_eq]
          refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_Mgetparam
            (Mach.stackframe.Stackframe callerFb (.Vptr callerTargetSp Ptrofs.zero)
              retaddr callerTargetCode :: targetTail)
            fb tf (.Vptr targetBlock Ptrofs.zero) (Ptrofs.repr (offset_arg ofs)) ty dst
            (transl_code (make_env (function_bounds f)) code) regs targetMem targetValue
            regs' hfind (hlink.symm ▸ hparent) hload rfl), ?_⟩
          have hcallerSave :
              (LTL.destroyed_by_getstack .Incoming).any is_callee_save = false := by
            decide
          exact match_states.match_states_intro
            (Linear.stackframe.Stackframe callerF (.Vptr callerSp Ptrofs.zero) callerLocs
              callerCode :: sourceTail)
            f block code
            (Locmap.set (.R dst) (locs (.S .Incoming ofs ty))
              (LTL.undef_regs (LTL.destroyed_by_getstack .Incoming) locs)) mem
            (Mach.stackframe.Stackframe callerFb (.Vptr callerTargetSp Ptrofs.zero)
              retaddr callerTargetCode :: targetTail)
            fb targetBlock regs' targetMem inj tf 
            (.match_stacks_cons callerF callerSp callerLocs callerCode sourceTail callerFb
              callerTargetSp retaddr callerTargetCode targetTail f.fn_sig callerTf
              callerTail callerFind callerTrans callerCodeTrans callerSpInj
              retaddrType callerAgree callerArgs tailStacks)
            htrans hfind
            (agree_regs_set_reg
              (agree_regs_set_reg hregs (.val_inject_undef _)) hinject)
            (agree_locs_set_reg
              (agreeLocsUndefCallerSaved hlocs hcallerSave) hbounds.2)
            hsp
            (isTailTrans
              (isTailConsLeft (is_tail_refl code)
                (.Lgetstack .Incoming ofs ty dst)) htail)
            (frame_set_reg dst (locs (.S .Incoming ofs ty)) _ _ _ _ _ _ _ _
              (frame_set_reg temp_for_parent_frame .Vundef _ _ _ _ _ _ _ _ hsep))

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepSetstackLocal (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {stack f block src ofs ty code locs mem locs' target}
    (hlocs' : locs' = Locmap.set (.S .Local ofs ty) (locs (.R src))
      (LTL.undef_regs (destroyed_by_setstack ty) locs))
    (hwt : wt_state
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lsetstack src .Local ofs ty :: code) locs mem))
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lsetstack src .Local ofs ty :: code) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lsetstack src .Local ofs ty :: code) locs mem) Events.E0
      (.State stack f (.Vptr block Ptrofs.zero) code locs' mem) target := by
  subst locs'
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have hbounds := function_is_within_bounds f (.Lsetstack src .Local ofs ty)
        (headMemOfTail htail)
      have hvalid := (wt_state_setstack _ _ _ _ _ _ _ _ _ _ hwt).1
      have hsepU := frame_undef_regs _ _ _ _ _ _ _ _ (destroyed_by_setstack ty) hsep
      obtain ⟨targetMem', hstore, hsep'⟩ := frame_set_local _ _ _ _ _ _ _ _ _ _ _ _ hsepU
        hbounds hvalid (hregs src)
      let regs' := Mach.undef_regs (destroyed_by_setstack ty) regs
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_Msetstack targetStack fb
        (.Vptr targetBlock Ptrofs.zero) src
        (Ptrofs.repr (offset_local (make_env (function_bounds f)) ofs)) ty
        (transl_code (make_env (function_bounds f)) code) regs targetMem targetMem'
        regs' hstore rfl), ?_⟩
      exact match_states.match_states_intro stack f block code
        (Locmap.set (.S .Local ofs ty) (locs (.R src))
          (LTL.undef_regs (destroyed_by_setstack ty) locs)) mem targetStack fb
        targetBlock regs' targetMem' inj tf  hstacks htrans hfind
        (agree_regs_set_slot (agree_regs_undef_regs hregs))
        (agree_locs_set_slot
          (agreeLocsUndefCallerSaved hlocs (destroyedBySetstackCallerSave ty))
          (by simp [slot_writable])) hsp
        (isTailTrans
          (isTailConsLeft (is_tail_refl code)
            (.Lsetstack src .Local ofs ty)) htail)
        hsep'

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepSetstackOutgoing (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {stack f block src ofs ty code locs mem locs' target}
    (hlocs' : locs' = Locmap.set (.S .Outgoing ofs ty) (locs (.R src))
      (LTL.undef_regs (destroyed_by_setstack ty) locs))
    (hwt : wt_state
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lsetstack src .Outgoing ofs ty :: code) locs mem))
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lsetstack src .Outgoing ofs ty :: code) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lsetstack src .Outgoing ofs ty :: code) locs mem) Events.E0
      (.State stack f (.Vptr block Ptrofs.zero) code locs' mem) target := by
  subst locs'
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have hbounds := function_is_within_bounds f (.Lsetstack src .Outgoing ofs ty)
        (headMemOfTail htail)
      have hvalid := (wt_state_setstack _ _ _ _ _ _ _ _ _ _ hwt).1
      have hsepU := frame_undef_regs _ _ _ _ _ _ _ _ (destroyed_by_setstack ty) hsep
      obtain ⟨targetMem', hstore, hsep'⟩ := frame_set_outgoing _ _ _ _ _ _ _ _ _ _ _ _ hsepU
        hbounds hvalid (hregs src)
      let regs' := Mach.undef_regs (destroyed_by_setstack ty) regs
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_Msetstack targetStack fb
        (.Vptr targetBlock Ptrofs.zero) src (Ptrofs.repr (offset_arg ofs)) ty
        (transl_code (make_env (function_bounds f)) code) regs targetMem targetMem'
        regs' hstore rfl), ?_⟩
      exact match_states.match_states_intro stack f block code
        (Locmap.set (.S .Outgoing ofs ty) (locs (.R src))
          (LTL.undef_regs (destroyed_by_setstack ty) locs)) mem targetStack fb
        targetBlock regs' targetMem' inj tf  hstacks htrans hfind
        (agree_regs_set_slot (agree_regs_undef_regs hregs))
        (agree_locs_set_slot
          (agreeLocsUndefCallerSaved hlocs (destroyedBySetstackCallerSave ty))
          (by simp [slot_writable])) hsp
        (isTailTrans
          (isTailConsLeft (is_tail_refl code)
            (.Lsetstack src .Outgoing ofs ty)) htail)
        hsep'

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepOp (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    (hsymbols : ∀ id, Genv.find_symbol targetGe id = Genv.find_symbol sourceGe id)
    {stack f block op args result code locs mem value locs' target}
    (heval : Op.eval_operation sourceGe (.Vptr block Ptrofs.zero) op
      (Linear.reglist locs args) mem = some value)
    (hlocs' : locs' = Locmap.set (.R result) value
      (LTL.undef_regs (destroyed_by_op op) locs))
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lop op args result :: code) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lop op args result :: code) locs mem) Events.E0
      (.State stack f (.Vptr block Ptrofs.zero) code locs' mem) target := by
  subst locs'
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have hbounds := function_is_within_bounds f (.Lop op args result)
        (headMemOfTail htail)
      have hinj : Mem.inject inj mem targetMem := hsep.2.1.2.1.1
      have hglobal : Events.meminj_preserves_globals sourceGe inj :=
        globalenv_inject_preserves_globals _ _ _ hsep.2.1.2.1.2.1
      obtain ⟨targetValue, htargetEval, hvalue⟩ :=
        Op.eval_operation_inject hglobal hsp op _ _ _ _ _ (agree_reglist hregs args) hinj heval
      rw [← Op.eval_operation_preserved hsymbols] at htargetEval
      let regs' := Mach.Regmap.set result targetValue
        (Mach.undef_regs (destroyed_by_op op) regs)
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_Mop targetStack fb
        (.Vptr targetBlock Ptrofs.zero) (transl_op (make_env (function_bounds f)) op)
        args result (transl_code (make_env (function_bounds f)) code) regs targetMem
        targetValue regs' htargetEval (by simp [regs', destroyedByTranslOp])), ?_⟩
      exact match_states.match_states_intro stack f block code
        (Locmap.set (.R result) value
          (LTL.undef_regs (destroyed_by_op op) locs)) mem targetStack fb targetBlock
        regs' targetMem inj tf  hstacks htrans hfind
        (agree_regs_set_reg (agree_regs_undef_regs hregs) hvalue)
        (agree_locs_set_reg
          (agreeLocsUndefCallerSaved hlocs (destroyedByOpCallerSave op)) hbounds)
        hsp
        (isTailTrans
          (isTailConsLeft (is_tail_refl code)
            (.Lop op args result)) htail)
        (frame_set_reg result value _ _ _ _ _ _ _ _
          (frame_undef_regs _ _ _ _ _ _ _ _ (destroyed_by_op op) hsep))

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepCall (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {p : Linear.program} {tp : Mach.program} (hprog : match_prog p tp)
    (hret : ∀ tf sig callee code,
      is_tail (.Mcall sig callee :: code) tf.fn_code →
      ∃ ra, returnAddressOffset tf code ra)
    {stack f block sig fn code locs mem fd target}
    (hcallee : Linear.find_function (Genv.globalenv p) fn locs = some fd)
    (hsig : Linear.funsig fd = sig)
    (hmatch : match_states (Genv.globalenv p) (Genv.globalenv tp)
      (.State stack f (.Vptr block Ptrofs.zero) (.Lcall sig fn :: code) locs mem)
      target) :
    StepSimulationResult S returnAddressOffset (Genv.globalenv p) (Genv.globalenv tp)
      (.State stack f (.Vptr block Ptrofs.zero) (.Lcall sig fn :: code) locs mem) Events.E0
      (.Callstate (⟨f, .Vptr block Ptrofs.zero, locs, code⟩ :: stack) fd locs mem)
      target := by
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have hglobal := hsep.2.1.2.1.2.1
      obtain ⟨calleeBlock, targetFd, htptr, htfind, httrans⟩ :=
        find_function_translated hprog hregs hglobal hcallee
      have hcodeTail := isTailTrans
        (isTailConsLeft (is_tail_refl code) (.Lcall sig fn)) htail
      have htargetCallTail := is_tail_transf_function htrans htail
      simp only [transl_code_eq, transl_instr] at htargetCallTail
      obtain ⟨ra, hra⟩ := hret tf sig fn (transl_code (make_env (function_bounds f)) code)
        htargetCallTail
      have hbounds := function_is_within_bounds f (.Lcall sig fn) (headMemOfTail htail)
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_Mcall targetStack fb
        (.Vptr targetBlock Ptrofs.zero) sig fn
        (transl_code (make_env (function_bounds f)) code) regs targetMem tf
        calleeBlock ra htptr hfind hra), ?_⟩
      apply match_states.match_states_call
        (Linear.stackframe.Stackframe f (.Vptr block Ptrofs.zero) locs code :: stack) fd locs mem
        (Mach.stackframe.Stackframe fb (.Vptr targetBlock Ptrofs.zero) (.Vptr fb ra)
          (transl_code (make_env (function_bounds f)) code) :: targetStack)
        calleeBlock regs targetMem inj targetFd 
      · apply match_stacks.match_stacks_cons f block locs code stack fb targetBlock (.Vptr fb ra)
          (transl_code (make_env (function_bounds f)) code) targetStack
          (Linear.funsig fd) tf
        · exact hcodeTail
        · exact hfind
        · exact htrans
        · rfl
        · exact hsp
        · simp [Val.has_type, AST.Tptr, Archi.ptr64]
        · exact hlocs
        · intro ofs ty harg
          rw [hsig] at harg
          exact Int.le_trans (Conventions.loc_arguments_bounded sig _ _ harg) hbounds
        · exact hstacks
      · exact httrans
      · exact htfind
      · exact hregs
      · change (targetMem |= ((frame_contents f inj
          targetBlock locs (Linear.parent_locset stack) (Mach.parent_sp targetStack)
          (Mach.parent_ra targetStack) ** stack_contents inj stack targetStack) **
          (minjection inj mem **
            globalenv_inject (Genv.globalenv p) inj)))
        exact (sep_assoc _ _ _).2.1 targetMem hsep

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepStore (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    (hsymbols : ∀ id, Genv.find_symbol targetGe id = Genv.find_symbol sourceGe id)
    {stack f block chunk addr args src code locs mem mem' address locs' target}
    (haddr : Op.eval_addressing sourceGe (.Vptr block Ptrofs.zero) addr
      (Linear.reglist locs args) = some address)
    (hstore : Mem.storev chunk mem address (locs (.R src)) = some mem')
    (hlocs' : locs' = LTL.undef_regs (destroyed_by_store chunk addr) locs)
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lstore chunk addr args src :: code) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lstore chunk addr args src :: code) locs mem) Events.E0
      (.State stack f (.Vptr block Ptrofs.zero) code locs' mem') target := by
  subst locs'
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have hinj : Mem.inject inj mem targetMem := hsep.2.1.2.1.1
      have hglobal : Events.meminj_preserves_globals sourceGe inj :=
        globalenv_inject_preserves_globals _ _ _ hsep.2.1.2.1.2.1
      obtain ⟨targetAddress, htargetAddr, haddrInj⟩ :=
        Op.eval_addressing_inject hglobal hsp addr _ _ _ (agree_reglist hregs args) haddr
      rw [← Op.eval_addressing_preserved hsymbols] at htargetAddr
      obtain ⟨targetMem', htargetStore, hsep'⟩ := storev_parallel_rule _ _ _ _ _ _ _ _ _ _
        ((sep_swap3 _ _ _ _).1.1 targetMem hsep) hstore haddrInj (hregs src)
      have htargetStore' := simplify_store_correct _ _ _ _ _ htargetStore
      let regs' := Mach.undef_regs (destroyed_by_store chunk addr) regs
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_Mstore targetStack fb
        (.Vptr targetBlock Ptrofs.zero) (simplify_store chunk)
        (transl_addr (make_env (function_bounds f)) addr) args src
        (transl_code (make_env (function_bounds f)) code) regs targetMem targetMem'
        targetAddress regs' htargetAddr htargetStore' (by
          simp only [regs']
          rw [destroyedByTranslStore])), ?_⟩
      have hstandard' := frame_undef_regs _ _ _ _ _ _ _ _
        (destroyed_by_store chunk addr) ((sep_swap3 _ _ _ _).2.1 targetMem' hsep')
      exact match_states.match_states_intro stack f block code
        (LTL.undef_regs (destroyed_by_store chunk addr) locs) mem' targetStack fb
        targetBlock regs' targetMem' inj tf  hstacks htrans hfind
        (agree_regs_undef_regs hregs)
        (agreeLocsUndefCallerSaved hlocs
          (destroyedByStoreCallerSave chunk addr)) hsp
        (isTailTrans
          (isTailConsLeft (is_tail_refl code)
            (.Lstore chunk addr args src)) htail)
        hstandard'

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem injectLessdefRight {inj : meminj} {source middle target : val}
    (hinject : Val.inject inj source middle) (hless : Val.lessdef middle target) :
    Val.inject inj source target := by
  cases hless with
  | lessdef_refl => exact hinject
  | lessdef_undef =>
      cases hinject
      exact .val_inject_undef _

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepLoad (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    (hsymbols : ∀ id, Genv.find_symbol targetGe id = Genv.find_symbol sourceGe id)
    {stack f block chunk addr args dst code locs mem address value locs' target}
    (haddr : Op.eval_addressing sourceGe (.Vptr block Ptrofs.zero) addr
      (Linear.reglist locs args) = some address)
    (hload : Mem.loadv chunk mem address = some value)
    (hlocs' : locs' = Locmap.set (.R dst) value
      (LTL.undef_regs (destroyed_by_load chunk addr) locs))
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lload chunk addr args dst :: code) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lload chunk addr args dst :: code) locs mem) Events.E0
      (.State stack f (.Vptr block Ptrofs.zero) code locs' mem) target := by
  subst locs'
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have hbounds := function_is_within_bounds f (.Lload chunk addr args dst)
        (headMemOfTail htail)
      have hinj : Mem.inject inj mem targetMem := hsep.2.1.2.1.1
      have hglobal : Events.meminj_preserves_globals sourceGe inj :=
        globalenv_inject_preserves_globals _ _ _ hsep.2.1.2.1.2.1
      obtain ⟨targetAddress, htargetAddr, haddrInj⟩ :=
        Op.eval_addressing_inject hglobal hsp addr _ _ _ (agree_reglist hregs args) haddr
      rw [← Op.eval_addressing_preserved hsymbols] at htargetAddr
      obtain ⟨loaded, htargetLoad, hloadedInj⟩ := loadv_parallel_rule _ _ _ _ _ _ _
        (sep_proj1 _ _ _ (sep_proj2 _ _ _ (sep_proj2 _ _ _ hsep))) hload haddrInj
      obtain ⟨targetValue, hsimpleLoad, hless⟩ := simplify_load_correct _ _ _ _ htargetLoad
      have hvalue : Val.inject inj value targetValue :=
        injectLessdefRight hloadedInj hless
      let regs' := Mach.Regmap.set dst targetValue
        (Mach.undef_regs (destroyed_by_load chunk addr) regs)
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_Mload targetStack fb
        (.Vptr targetBlock Ptrofs.zero) (simplify_load chunk)
        (transl_addr (make_env (function_bounds f)) addr) args dst
        (transl_code (make_env (function_bounds f)) code) regs targetMem targetAddress
        targetValue regs' htargetAddr hsimpleLoad (by
          simp [regs', destroyed_by_load])), ?_⟩
      exact match_states.match_states_intro stack f block code
        (Locmap.set (.R dst) value
          (LTL.undef_regs (destroyed_by_load chunk addr) locs)) mem targetStack fb
        targetBlock regs' targetMem inj tf  hstacks htrans hfind
        (agree_regs_set_reg (agree_regs_undef_regs hregs) hvalue)
        (agree_locs_set_reg
          (agreeLocsUndefCallerSaved hlocs
            (destroyedByLoadCallerSave chunk addr)) hbounds)
        hsp
        (isTailTrans
          (isTailConsLeft (is_tail_refl code)
            (.Lload chunk addr args dst)) htail)
        (frame_set_reg dst value _ _ _ _ _ _ _ _
          (frame_undef_regs _ _ _ _ _ _ _ _ (destroyed_by_load chunk addr) hsep))

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepReturnCont (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {f sourceBlock callerLocs code sourceStack locs mem target}
    (hwt : wt_state
      (.Returnstate
        (Linear.stackframe.Stackframe f (.Vptr sourceBlock Ptrofs.zero) callerLocs code ::
          sourceStack) locs mem))
    (hmatch : match_states sourceGe targetGe
      (.Returnstate
        (Linear.stackframe.Stackframe f (.Vptr sourceBlock Ptrofs.zero) callerLocs code ::
          sourceStack) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.Returnstate
        (Linear.stackframe.Stackframe f (.Vptr sourceBlock Ptrofs.zero) callerLocs code ::
          sourceStack) locs mem) Events.E0
      (.State sourceStack f (.Vptr sourceBlock Ptrofs.zero) code locs mem) target := by
  cases hmatch with
  | match_states_return sourceFrames sourceLocs sourceMem targetFrames regs targetMem inj sig hstacks hregs hsep =>
      cases hstacks with
      | match_stacks_cons callerF callerSp callerLocs callerCode sourceTail callerFb targetBlock
          retaddr targetCode targetTail sig callerTf htail hfind htrans hcode hsp
          hret hcallerLocs hargs hstacks =>
          have hagree := (wt_returnstate_agree _ _ _ hwt).1
          have houtgoing := (wt_returnstate_agree _ _ _ hwt).2
          have hsepAssoc :
              targetMem |= (frame_contents f inj
                  targetBlock callerLocs (Linear.parent_locset sourceStack)
                  (Mach.parent_sp targetTail) (Mach.parent_ra targetTail) **
                (stack_contents inj sourceStack targetTail **
                  (minjection inj mem **
                    globalenv_inject sourceGe inj))) := by
            simpa only [stack_contents] using (sep_assoc _ _ _).1.1 targetMem hsep
          have hsep' := frameContentsExtenSep
            (inj := inj) (f := f)
            (stackBlock := targetBlock) (locs := callerLocs) (locs' := locs)
            (entryLocs := Linear.parent_locset sourceStack)
            (parent := Mach.parent_sp targetTail) (retaddr := Mach.parent_ra targetTail)
            (P := stack_contents inj sourceStack targetTail **
              (minjection inj mem **
                globalenv_inject sourceGe inj))
            (m := targetMem)
            (fun ofs ty => by
              rw [hagree (.S .Local ofs ty) (by simp [callee_save_loc])]
              exact .lessdef_refl _)
            (fun ofs ty => by
              rw [houtgoing ty ofs]
              exact .lessdef_undef _)
            hsepAssoc
          refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_return targetTail callerFb
            (.Vptr targetBlock Ptrofs.zero) retaddr targetCode regs targetMem), ?_⟩
          rw [← hcode]
          exact match_states.match_states_intro sourceStack f sourceBlock code locs mem targetTail
            callerFb targetBlock regs targetMem inj callerTf 
            hstacks htrans hfind hregs (agree_locs_return hcallerLocs hagree) hsp htail hsep'

-- Lean: the separation-logic conclusion of Rocq's `external_call_parallel_rule`, from the
-- properties of the external call that the port's `ExtSpec.Properties` provides
-- (`Events.external_call_mem_inject_gen_props`, `external_call_max_perm_props`; Rocq's rule
-- assumes `extcall_properties` instead). The proof is Rocq's.
private theorem externalCallSep {F V : Type} {genv : Genv.t F V} {j j' : meminj}
    {m1 m1' m2 m2' : Mem.mem} {P : massert}
    (SEP : m2 |= minjection j m1 ** globalenv_inject genv j ** P)
    (INJ' : Mem.inject j' m1' m2')
    (UNCH2 : Mem.unchanged_on (Events.loc_out_of_reach j m1) m2 m2')
    (INCR : inject_incr j j')
    (ISEP : Events.inject_separated j j' m1 m2)
    (MAXPERMS : ∀ b ofs p, Mem.valid_block m1 b →
      Mem.perm m1' b ofs .Max p → Mem.perm m1 b ofs .Max p) :
    m2' |= minjection j' m1' ** globalenv_inject genv j' ** P := by
  obtain ⟨A, B, C⟩ := SEP
  replace A : Mem.inject j m1 m2 := A
  refine ⟨INJ', ?_, ?_⟩
  · apply (globalenv_inject genv j' ** P).m_invar m2
    · exact globalenv_inject_incr j m1 genv m2 j' P INCR ISEP B
    · refine Mem.unchanged_on_implies _ _ _ _ UNCH2 ?_
      intro b ofs hF _ b0 delta hj hp
      exact C b ofs ⟨b0, delta, hj, hp⟩ hF
  · intro b ofs ⟨b0, delta, J', E⟩ hF
    cases J : j b0 with
    | some p =>
      obtain ⟨b', delta'⟩ := p
      rw [INCR _ _ _ J] at J'
      cases J'
      exact C b ofs ⟨b0, delta, J,
        MAXPERMS _ _ _ (Mem.valid_block_inject_1 _ _ _ _ _ _ J A) E⟩ hF
    | none =>
      obtain ⟨_, Y⟩ := ISEP _ _ _ J J'
      exact Y ((globalenv_inject genv j ** P).m_valid m2 b ofs B hF)

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepBuiltin (S : ExtSpec) (hS : S.Properties)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    (hsenv : Genv.to_senv targetGe = Genv.to_senv sourceGe)
    (hsymbols : ∀ inj, Events.meminj_preserves_globals sourceGe inj →
      Events.symbols_inject inj (Genv.to_senv sourceGe) (Genv.to_senv targetGe))
    {stack f block locs mem ef args res code vargs trace value locs' mem' target}
    (hwt : wt_state
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lbuiltin ef args res :: code) locs mem))
    (hargs : Events.eval_builtin_args (sourceGe : Senv.t) locs
      (.Vptr block Ptrofs.zero) mem args vargs)
    (hcall : Events.external_call S ef sourceGe vargs mem trace value mem')
    (hlocs' : locs' = Locmap.setres res value
      (LTL.undef_regs (destroyed_by_builtin ef) locs))
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lbuiltin ef args res :: code) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr block Ptrofs.zero)
        (.Lbuiltin ef args res :: code) locs mem) trace
      (.State stack f (.Vptr block Ptrofs.zero) code locs' mem') target := by
  subst locs'
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode sourceLocs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have hglobal : Events.meminj_preserves_globals sourceGe inj :=
        globalenv_inject_preserves_globals _ _ _ hsep.2.1.2.1.2.1
      have hinj : Mem.inject inj mem targetMem := hsep.2.1.2.1.1
      have hvalidAll := wt_state_builtin _ _ _ _ _ _ _ _ _ hwt
      have hvalid : ∀ loc, loc ∈ AST.params_of_builtin_args args →
          loc_valid f loc = true :=
        fun loc hm => (List.all_eq_true.mp hvalidAll) loc hm
      have hbounds := function_is_within_bounds f (.Lbuiltin ef args res)
        (headMemOfTail htail)
      obtain ⟨targetArgs, htargetArgsSource, hargInj⟩ :=
        translBuiltinArgsGen hglobal.1 hregs hsp hinj hsep hvalid hbounds.2 hargs
      have htargetArgs : Events.eval_builtin_args (targetGe : Senv.t) regs
          (.Vptr targetBlock Ptrofs.zero) targetMem
          (args.map (transl_builtin_arg (make_env (function_bounds f)))) targetArgs := by
        rw [hsenv]
        exact htargetArgsSource
      obtain ⟨inj', targetValue, targetMem', htargetCall, hvalue, hinj',
          _hunmapped, houtOfReach, hincr, hinjectSeparated⟩ :=
        Events.external_call_mem_inject_gen_props S hS ef
          (sourceGe : Senv.t) (targetGe : Senv.t) vargs mem trace value mem' inj
          targetMem targetArgs (hsymbols inj hglobal) hcall hinj hargInj
      have hmax := fun b ofs p => Events.external_call_max_perm_props S hS ef sourceGe vargs mem trace
        value mem' b ofs p hcall
      let sourceLocs' := Locmap.setres res value
        (LTL.undef_regs (destroyed_by_builtin ef) locs)
      let targetRegs' := Mach.set_res res targetValue
        (Mach.undef_regs (destroyed_by_builtin ef) regs)
      rw [transl_code_eq]
      refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_Mbuiltin targetStack fb
        (.Vptr targetBlock Ptrofs.zero) regs targetMem ef
        (args.map (transl_builtin_arg (make_env (function_bounds f)))) res
        (transl_code (make_env (function_bounds f)) code) targetArgs trace
        targetValue targetRegs' targetMem' htargetArgs htargetCall rfl), ?_⟩
      apply match_states.match_states_intro stack f block code sourceLocs' mem' targetStack fb
        targetBlock targetRegs' targetMem' inj' tf 
      · exact match_stacks_change_meminj hincr hstacks
      · exact htrans
      · exact hfind
      · exact agree_regs_set_res
          (agree_regs_undef_regs (agree_regs_inject_incr hregs hincr))
          hvalue
      · apply agree_locs_set_res
          (agree_locs_undef_regs hlocs (fun reg hm => hbounds.1 reg (Or.inr hm)))
        intro reg hm
        exact hbounds.1 reg (Or.inl hm)
      · exact hincr _ _ _ hsp
      · exact isTailTrans
          (isTailConsLeft (is_tail_refl code)
            (.Lbuiltin ef args res)) htail
      · have SEP1 := (sep_assoc _ _ _).1.1 targetMem ((sep_comm _ _).1.1 targetMem
          ((sep_assoc _ _ _).2.1 targetMem hsep))
        have SEP2 := externalCallSep SEP1 hinj' houtOfReach hincr hinjectSeparated hmax
        have SEP3 := (sep_assoc _ _ _).1.1 targetMem' ((sep_comm _ _).1.1 targetMem'
          ((sep_assoc _ _ _).2.1 targetMem' SEP2))
        apply frame_set_res _ _ _ _ _ _ _ res value
        apply frame_undef_regs
        apply frame_contents_incr _ _ _ _ _ _ _ _ _ _ hincr
        apply (sep_swap _ _ _).2.1
        apply stack_contents_change_meminj _ _ _ hincr
        exact (sep_swap _ _ _).1.1 _ SEP3

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepFunctionExternal (S : ExtSpec) (hS : S.Properties)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    (hsymbols : ∀ inj, Events.meminj_preserves_globals sourceGe inj →
      Events.symbols_inject inj (Genv.to_senv sourceGe) (Genv.to_senv targetGe))
    {stack ef args result locs locs' mem trace mem' target}
    (hwt : wt_state (.Callstate stack (.External ef) locs mem))
    (hargs : args =
      (loc_arguments (AST.ef_sig ef)).map (fun pair => Locmap.getpair pair locs))
    (hcall : Events.external_call S ef sourceGe args mem trace result mem')
    (hlocs' : locs' = Locmap.setpair (loc_result (AST.ef_sig ef)) result
      (LTL.undef_caller_save_regs locs))
    (hmatch : match_states sourceGe targetGe
      (.Callstate stack (.External ef) locs mem) target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.Callstate stack (.External ef) locs mem) trace
      (.Returnstate stack locs' mem') target := by
  subst locs'
  subst args
  cases hmatch with
  | match_states_call sourceStack fd sourceLocs sourceMem targetStack fb regs targetMem inj tfd hstacks htrans hfind hregs hsep =>
      simp only [Stacking.transf_fundef, AST.transf_partial_fundef] at htrans
      cases htrans
      have hagree := wt_callstate_agree _ _ _ _ hwt
      obtain ⟨targetArgs, htargetArgs, hargInj⟩ :=
        transl_external_arguments hstacks hregs hagree.2 hsep.1
      have hinj : Mem.inject inj mem targetMem := hsep.2.1.1
      have hglobal : Events.meminj_preserves_globals sourceGe inj :=
        globalenv_inject_preserves_globals _ _ _ hsep.2.1.2.1
      obtain ⟨inj', targetResult, targetMem', htargetCall, hvalue, hinj',
          _hunmapped, houtOfReach, hincr, hinjectSeparated⟩ :=
        Events.external_call_mem_inject_gen_props S hS ef
          (sourceGe : Senv.t) (targetGe : Senv.t)
          ((loc_arguments (AST.ef_sig ef)).map (fun pair => Locmap.getpair pair locs))
          mem trace result mem' inj targetMem targetArgs
          (hsymbols inj hglobal) hcall hinj hargInj
      have hmax := fun b ofs p => Events.external_call_max_perm_props S hS ef sourceGe
        ((loc_arguments (AST.ef_sig ef)).map (fun pair => Locmap.getpair pair locs))
        mem trace result mem' b ofs p hcall
      let sourceLocs' := Locmap.setpair (loc_result (AST.ef_sig ef)) result
        (LTL.undef_caller_save_regs locs)
      let targetRegs' := Mach.set_pair (loc_result (AST.ef_sig ef)) targetResult
        (Mach.undef_caller_save_regs regs)
      refine ⟨_, plus_one _ _ _ _ (Mach.step.exec_function_external targetStack fb regs targetMem
        trace targetRegs' ef targetArgs targetResult targetMem' hfind htargetArgs
        htargetCall rfl), ?_⟩
      apply match_states.match_states_return stack sourceLocs' mem' targetStack targetRegs'
        targetMem' inj' (AST.ef_sig ef) 
      · simpa [Linear.funsig] using match_stacks_change_meminj hincr hstacks
      · exact agree_regs_set_pair
          (agree_regs_undef_caller_save_regs (agree_regs_inject_incr hregs hincr))
          hvalue
      · have SEP1 := sep_imp _ _ _ _ _ ((sep_swap _ _ _).1.1 _ hsep) (massert_imp_refl _)
          (sep_comm _ _).1
        have SEP2 := externalCallSep SEP1 hinj' houtOfReach hincr hinjectSeparated hmax
        apply stack_contents_change_meminj _ _ _ hincr
        exact (sep_swap _ _ _).1.1 _ (sep_imp _ _ _ _ _ SEP2 (massert_imp_refl _)
          (sep_comm _ _).1)

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepTailcall (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {p : Linear.program} {tp : Mach.program} (hprog : match_prog p tp)
    {stack f sourceBlock sig fn code locs mem fd locs' mem' target}
    (hwt : wt_state
      (.State stack f (.Vptr sourceBlock Ptrofs.zero)
        (.Ltailcall sig fn :: code) locs mem))
    (hlocs' : locs' = LTL.return_regs (Linear.parent_locset stack) locs)
    (hcallee : Linear.find_function (Genv.globalenv p) fn locs' = some fd)
    (hsig : Linear.funsig fd = sig)
    (hfree : Mem.free mem sourceBlock 0 f.fn_stacksize = some mem')
    (hmatch : match_states (Genv.globalenv p) (Genv.globalenv tp)
      (.State stack f (.Vptr sourceBlock Ptrofs.zero)
        (.Ltailcall sig fn :: code) locs mem) target) :
    StepSimulationResult S returnAddressOffset (Genv.globalenv p) (Genv.globalenv tp)
      (.State stack f (.Vptr sourceBlock Ptrofs.zero)
        (.Ltailcall sig fn :: code) locs mem) Events.E0
      (.Callstate stack fd locs' mem') target := by
  subst locs'
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have SEP1 := sep_imp _ _ _ _ _ hsep (massert_imp_refl _) (sep_swap _ _ _).1
      have htf := transfFunctionEqFrame htrans
      obtain ⟨regs', targetMem', hlink0, hretaddr0, htargetFree0, hrestore, hregs', _, SEP2⟩ :=
        functionEpilogueGen S returnAddressOffset (Genv.globalenv tp)
          (cs := targetStack) (fb := fb)
          (k := .Mtailcall sig fn :: transl_code (make_env (function_bounds f)) code)
          SEP1 hregs hlocs hsp hfree
      have hlink : Mach.load_stack targetMem (Vptr targetBlock Ptrofs.zero) AST.Tptr
          tf.fn_link_ofs = some (Mach.parent_sp targetStack) := by rw [htf]; exact hlink0
      have hretaddr : Mach.load_stack targetMem (Vptr targetBlock Ptrofs.zero) AST.Tptr
          tf.fn_retaddr_ofs = some (Mach.parent_ra targetStack) := by rw [htf]; exact hretaddr0
      have htargetFree : Mem.free targetMem targetBlock 0 tf.fn_stacksize = some targetMem' := by
        rw [htf]; exact htargetFree0
      have SEP3 := (sep_swap _ _ _).1.1 targetMem' SEP2
      obtain ⟨calleeBlock, targetFd, htptr, htfind, httrans⟩ :=
        find_function_translated hprog hregs' (sep_proj2 _ _ _ (sep_proj2 _ _ _ SEP3)) hcallee
      have hsig' : Mach.funsig targetFd = sig := by
        rw [sig_preserved httrans, hsig]
      have hstep : Mach.step S returnAddressOffset (Genv.globalenv tp)
          (.State targetStack fb (.Vptr targetBlock Ptrofs.zero)
            (.Mtailcall sig fn :: transl_code (make_env (function_bounds f)) code)
            regs' targetMem) Events.E0
          (.Callstate targetStack calleeBlock regs' targetMem') :=
        .exec_Mtailcall targetStack fb targetBlock Ptrofs.zero sig fn
          (transl_code (make_env (function_bounds f)) code) regs' targetMem tf
          calleeBlock targetMem' htptr hfind hlink hretaddr htargetFree
      refine ⟨Mach.state.Callstate targetStack calleeBlock regs' targetMem', ?_, ?_⟩
      · simpa [transl_code_eq, transl_instr, restore_callee_save, Events.E0] using
          star_plus_trans _ _ _ _ _ _ _ hrestore (plus_one _ _ _ _ hstep) rfl
      · apply match_states.match_states_call stack fd
          (LTL.return_regs (Linear.parent_locset stack) locs) mem'
          targetStack calleeBlock regs' targetMem' inj targetFd 
        · apply match_stacks_change_sig hstacks
          apply Conventions.zero_size_arguments_tailcall_possible
          rw [hsig]
          exact wt_state_tailcall _ _ _ _ _ _ _ _ hwt
        · exact httrans
        · exact htfind
        · exact hregs'
        · exact SEP3

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepReturn (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {stack f sourceBlock code locs mem mem' target}
    (hfree : Mem.free mem sourceBlock 0 f.fn_stacksize = some mem')
    (hmatch : match_states sourceGe targetGe
      (.State stack f (.Vptr sourceBlock Ptrofs.zero) (.Lreturn :: code) locs mem)
      target) :
    StepSimulationResult S returnAddressOffset sourceGe targetGe
      (.State stack f (.Vptr sourceBlock Ptrofs.zero) (.Lreturn :: code) locs mem) Events.E0
      (.Returnstate stack (LTL.return_regs (Linear.parent_locset stack) locs) mem')
      target := by
  cases hmatch with
  | match_states_intro sourceStack f sourceBlock sourceCode locs sourceMem targetStack fb targetBlock regs targetMem inj tf hstacks htrans hfind hregs hlocs hsp htail hsep =>
      have SEP1 := sep_imp _ _ _ _ _ hsep (massert_imp_refl _) (sep_swap _ _ _).1
      have htf := transfFunctionEqFrame htrans
      obtain ⟨regs', targetMem', hlink0, hretaddr0, htargetFree0, hrestore, hregs', _, SEP2⟩ :=
        functionEpilogueGen S returnAddressOffset targetGe
          (cs := targetStack) (fb := fb)
          (k := .Mreturn :: transl_code (make_env (function_bounds f)) code)
          SEP1 hregs hlocs hsp hfree
      have hlink : Mach.load_stack targetMem (Vptr targetBlock Ptrofs.zero) AST.Tptr
          tf.fn_link_ofs = some (Mach.parent_sp targetStack) := by rw [htf]; exact hlink0
      have hretaddr : Mach.load_stack targetMem (Vptr targetBlock Ptrofs.zero) AST.Tptr
          tf.fn_retaddr_ofs = some (Mach.parent_ra targetStack) := by rw [htf]; exact hretaddr0
      have htargetFree : Mem.free targetMem targetBlock 0 tf.fn_stacksize = some targetMem' := by
        rw [htf]; exact htargetFree0
      have hstep : Mach.step S returnAddressOffset targetGe
          (.State targetStack fb (.Vptr targetBlock Ptrofs.zero)
            (.Mreturn :: transl_code (make_env (function_bounds f)) code)
            regs' targetMem) Events.E0 (.Returnstate targetStack regs' targetMem') :=
        .exec_Mreturn targetStack fb targetBlock Ptrofs.zero
          (transl_code (make_env (function_bounds f)) code) regs' targetMem tf
          targetMem' hfind hlink hretaddr htargetFree
      refine ⟨Mach.state.Returnstate targetStack regs' targetMem', ?_, ?_⟩
      · simpa [transl_code_eq, transl_instr, restore_callee_save, Events.E0] using
          star_plus_trans _ _ _ _ _ _ _ hrestore (plus_one _ _ _ _ hstep) rfl
      · apply match_states.match_states_return stack
          (LTL.return_regs (Linear.parent_locset stack) locs) mem'
          targetStack regs' targetMem' inj f.fn_sig 
        · exact hstacks
        · exact hregs'
        · exact (sep_swap _ _ _).1.1 targetMem' SEP2

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem transfFundefInternalInv {f : Linear.function} {tfd : Mach.fundef}
    (h : Stacking.transf_fundef (.Internal f) = .OK tfd) :
    ∃ tf, tfd = .Internal tf ∧ transf_function f = .OK tf := by
  cases hf : transf_function f with
  | Error msg =>
      simp only [Stacking.transf_fundef, AST.transf_partial_fundef, hf, Errors.res.map] at h
      change Errors.res.Error msg = Errors.res.OK tfd at h
      cases h
  | OK tf =>
      simp only [Stacking.transf_fundef, AST.transf_partial_fundef, hf, Errors.res.map] at h
      cases tfd with
      | External ef =>
          change Errors.res.OK (AST.fundef.Internal tf) = Errors.res.OK (AST.fundef.External ef) at h
          cases h
      | Internal tf' =>
          change Errors.res.OK (AST.fundef.Internal tf) = Errors.res.OK (AST.fundef.Internal tf') at h
          have heq : tf = tf' := AST.fundef.Internal.inj (Errors.res.OK.inj h)
          subst tf'
          exact ⟨tf, rfl, rfl⟩

-- Lean: one case of `transf_step_correct` (the former port's split of Rocq's proof).
private theorem translStepFunctionInternal (S : ExtSpec)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {p : Linear.program} {tp : Mach.program} (hprog : match_prog p tp)
    {stack f locs mem mem' sourceBlock target}
    (hwt : wt_state (.Callstate stack (.Internal f) locs mem))
    (halloc : Mem.alloc mem 0 f.fn_stacksize = (mem', sourceBlock))
    (hmatch : match_states (Genv.globalenv p) (Genv.globalenv tp)
      (.Callstate stack (.Internal f) locs mem) target) :
    StepSimulationResult S returnAddressOffset (Genv.globalenv p) (Genv.globalenv tp)
      (.Callstate stack (.Internal f) locs mem) Events.E0
      (.State stack f (.Vptr sourceBlock Ptrofs.zero) f.fn_code
        (LTL.undef_regs destroyed_at_function_entry (LTL.call_regs locs)) mem') target := by
  cases hmatch with
  | match_states_call sourceStack fd sourceLocs sourceMem targetStack fb regs targetMem inj tfd hstacks htrans hfind hregs hsep =>
      obtain ⟨tf, rfl, hfun⟩ := transfFundefInternalInv htrans
      have htf := transfFunctionEqFrame hfun
      have hbody : tf.fn_code = save_callee_save (make_env (function_bounds f))
          (transl_code (make_env (function_bounds f)) f.fn_code) := by
        simp [htf, transl_body]
      have hwtRegs : ∀ r, Val.has_type (locs (R r)) (mreg_type r) :=
        wt_callstate_wt_regs _ _ _ _ hwt
      have hagree := wt_callstate_agree _ _ _ _ hwt
      have hparentType := (matchStacksParentTypes hstacks).1
      have hraType := (matchStacksParentTypes hstacks).2
      have hsep' : targetMem |= (minjection inj mem **
          globalenv_inject (Genv.globalenv p) inj **
          stack_contents inj stack targetStack) :=
        (sep_assoc _ _ _).1.1 targetMem ((sep_comm _ _).1.1 targetMem hsep)
      obtain ⟨inj', regs5, targetMem2, targetBlock, targetMem3, targetMem4, targetMem5,
          htargetAlloc, hstoreParent, hstoreRet, hsave, hregs5, hlocs5, hfinal, hmap, hincr⟩ :=
        function_prologue_correct returnAddressOffset S (prog := p) (tprog := tp) hfun
          inj locs (Linear.parent_locset stack) _ regs _ mem targetMem mem' sourceBlock
          (Mach.parent_sp targetStack) (Mach.parent_ra targetStack) targetStack fb
          (transl_code (make_env (function_bounds f)) f.fn_code)
          (stack_contents inj stack targetStack)
          hregs hagree.1 hagree.2 hwtRegs rfl rfl halloc
          hparentType hraType hsep'
      have hentry : Mach.step S returnAddressOffset (Genv.globalenv tp)
          (.Callstate targetStack fb regs targetMem) Events.E0
          (.State targetStack fb (.Vptr targetBlock Ptrofs.zero)
            tf.fn_code (Mach.undef_regs destroyed_at_function_entry regs) targetMem4) :=
        Mach.step.exec_function_internal targetStack fb regs targetMem tf
          targetMem2 targetMem3 targetMem4 targetBlock _ hfind htargetAlloc
          hstoreParent hstoreRet rfl
      refine ⟨Mach.state.State targetStack fb (.Vptr targetBlock Ptrofs.zero)
          (transl_code (make_env (function_bounds f)) f.fn_code) regs5 targetMem5, ?_, ?_⟩
      · rw [hbody] at hentry
        exact plus_star_trans _ _ _ _ _ _ _ (plus_one _ _ _ _ hentry) hsave rfl
      · apply match_states.match_states_intro stack f sourceBlock f.fn_code _
          mem' targetStack fb targetBlock regs5 targetMem5 inj' tf
        · exact match_stacks_change_meminj hincr hstacks
        · exact hfun
        · exact hfind
        · exact hregs5
        · exact hlocs5
        · exact hmap
        · exact is_tail_refl _
        · exact sep_imp _ _ _ _ _ hfinal (massert_imp_refl _) (massert_imp_trans _ _ _ (sep_assoc _ _ _).2
            (massert_imp_trans _ _ _ (sep_comm _ _).1
              (sepconj_morph_1 _ _ _ _ (stackContentsIncr hincr stack targetStack) (massert_imp_refl _))))

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem matchRegularSp {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {stack f sp code locs mem target}
    (h : match_states sourceGe targetGe (.State stack f sp code locs mem) target) :
    ∃ block, sp = .Vptr block Ptrofs.zero := by
  cases h
  exact ⟨_, rfl⟩

-- Lean: value, memory, injection or separation fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem matchReturnFrameSp {sourceGe : Linear.genv}
    {targetGe : Mach.genv} {f sp callerLocs code stack locs mem target}
    (h : match_states sourceGe targetGe
      (.Returnstate (⟨f, sp, callerLocs, code⟩ :: stack) locs mem) target) :
    ∃ block, sp = .Vptr block Ptrofs.zero := by
  cases h with
  | match_states_return sourceStack sourceLocs sourceMem targetStack regs targetMem inj sig hstacks hregs hsep =>
      cases hstacks
      exact ⟨_, rfl⟩

-- Lean: the step simulation over any program pair (former statement).
private theorem transfStepCorrectAux (S : ExtSpec) (hS : S.Properties)
    (returnAddressOffset : Mach.ReturnAddressOffset)
    {p : Linear.program} {tp : Mach.program} (hprog : match_prog p tp)
    (hret : ∀ tf sig callee code,
      is_tail (.Mcall sig callee :: code) tf.fn_code →
      ∃ ra, returnAddressOffset tf code ra)
    {source trace source' target}
    (hstep : Linear.step S (Genv.globalenv p) source trace source')
    (hmatch : match_states (Genv.globalenv p) (Genv.globalenv tp) source target)
    (hwt : wt_state source) :
    StepSimulationResult S returnAddressOffset (Genv.globalenv p)
      (Genv.globalenv tp) source trace source' target := by
  cases hstep with
  | exec_Lgetstack stack f sp slot ofs ty dst code locs m locs' hlocs =>
      obtain ⟨block, rfl⟩ := matchRegularSp hmatch
      cases slot with
      | Local => exact translStepGetstackLocal S returnAddressOffset hlocs hwt hmatch
      | Incoming => exact translStepGetstackIncoming S returnAddressOffset hlocs hwt hmatch
      | Outgoing => exact translStepGetstackOutgoing S returnAddressOffset hlocs hwt hmatch
  | exec_Lsetstack stack f sp src slot ofs ty code locs m locs' hlocs =>
      obtain ⟨block, rfl⟩ := matchRegularSp hmatch
      cases slot with
      | Local => exact translStepSetstackLocal S returnAddressOffset hlocs hwt hmatch
      | Incoming =>
          have hw := (wt_state_setstack _ _ _ _ _ _ _ _ _ _ hwt).2
          simp [slot_writable] at hw
      | Outgoing => exact translStepSetstackOutgoing S returnAddressOffset hlocs hwt hmatch
  | exec_Lop stack f sp op args result code locs m value locs' heval hlocs =>
      obtain ⟨block, rfl⟩ := matchRegularSp hmatch
      exact translStepOp S returnAddressOffset (symbols_preserved hprog) heval hlocs hmatch
  | exec_Lload stack f sp chunk addr args dst code locs m address value locs'
      haddr hload hlocs =>
      obtain ⟨block, rfl⟩ := matchRegularSp hmatch
      exact translStepLoad S returnAddressOffset (symbols_preserved hprog)
        haddr hload hlocs hmatch
  | exec_Lstore stack f sp chunk addr args src code locs m m' address locs'
      haddr hstore hlocs =>
      obtain ⟨block, rfl⟩ := matchRegularSp hmatch
      exact translStepStore S returnAddressOffset (symbols_preserved hprog)
        haddr hstore hlocs hmatch
  | exec_Lcall stack f sp sig fn code locs m fd hcallee hsig =>
      obtain ⟨block, rfl⟩ := matchRegularSp hmatch
      exact translStepCall S returnAddressOffset hprog hret hcallee hsig.symm hmatch
  | exec_Ltailcall stack f block sig fn code locs m locs' fd m'
      hlocs hcallee hsig hfree =>
      exact translStepTailcall S returnAddressOffset hprog hwt hlocs hcallee hsig.symm hfree hmatch
  | exec_Lbuiltin stack f sp locs m ef args res code vargs trace value locs' m'
      hargs hcall hlocs =>
      obtain ⟨block, rfl⟩ := matchRegularSp hmatch
      exact translStepBuiltin S hS returnAddressOffset (senv_preserved_eq hprog)
        (fun _ hg => globalBlocksSymbolsInject hprog hg) hwt hargs hcall hlocs hmatch
  | exec_Llabel stack f sp label code locs m =>
      obtain ⟨block, rfl⟩ := matchRegularSp hmatch
      exact translStepLabel S returnAddressOffset hmatch
  | exec_Lgoto stack f sp label code locs m found hlabel =>
      obtain ⟨block, rfl⟩ := matchRegularSp hmatch
      exact translStepGoto S returnAddressOffset hlabel hmatch
  | exec_Lcond_true stack f sp cond args label code locs m locs' found
      heval hlocs hlabel =>
      obtain ⟨block, rfl⟩ := matchRegularSp hmatch
      exact translStepCondTrue S returnAddressOffset heval hlocs hlabel hmatch
  | exec_Lcond_false stack f sp cond args label code locs m locs' heval hlocs =>
      obtain ⟨block, rfl⟩ := matchRegularSp hmatch
      exact translStepCondFalse S returnAddressOffset heval hlocs hmatch
  | exec_Ljumptable stack f sp arg table code locs m n label found locs'
      harg hnth hlabel hlocs =>
      obtain ⟨block, rfl⟩ := matchRegularSp hmatch
      exact translStepJumptable S returnAddressOffset harg hnth hlabel hlocs hmatch
  | exec_Lreturn stack f block code locs m m' hfree =>
      exact translStepReturn S returnAddressOffset hfree hmatch
  | exec_function_internal stack f locs m locs' m' block halloc hlocs =>
      subst locs'
      exact translStepFunctionInternal S returnAddressOffset hprog hwt halloc hmatch
  | exec_function_external stack ef args result locs locs' m trace m'
      hargs hcall hlocs =>
      exact translStepFunctionExternal S hS returnAddressOffset
        (fun _ hg => globalBlocksSymbolsInject hprog hg) hwt hargs hcall hlocs hmatch
  | exec_return stack f sp callerLocs code locs m =>
      obtain ⟨block, rfl⟩ := matchReturnFrameSp hmatch
      exact translStepReturnCont S returnAddressOffset hwt hmatch

include TRANSF return_address_offset_exists hES in
theorem transf_step_correct :
    ∀ s1 t s2, Linear.step ES ge s1 t s2 →
    ∀ (_WTS: wt_state s1) s1' (_MS: match_states ge tge s1 s1'),
    ∃ s2', plus step tge s1' t s2' ∧ match_states ge tge s2 s2' := by
  intro s1 t s2 hstep WTS s1' MS
  obtain ⟨s2', A, B⟩ := transfStepCorrectAux ES hES return_address_offset TRANSF
    return_address_offset_exists hstep MS WTS
  exact ⟨s2', A, B⟩

-- Lean: the initial memory satisfies `globalenv_inject` for the flat injection, with the bound
-- `Mem.nextblock` (Rocq: inline in `transf_initial_states`).
private theorem globalBlocksInit (p : Linear.program) {m : Mem.mem}
    (hinit : Genv.init_mem p = some m) :
    m |= globalenv_inject (Genv.globalenv p) (Mem.flat_inj m.nextblock) := by
  have hnext : m.nextblock = (Genv.globalenv p).genv_next := (Genv.init_mem_genv_next p m hinit).symm
  refine ⟨m.nextblock, Ple_refl _, ?_⟩
  constructor
  · intro block hblock
    simp [Mem.flat_inj, hblock]
  · intro source target delta hmap _
    simp only [Mem.flat_inj] at hmap
    split at hmap <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at hmap
    exact hmap.1
  · intro id block hfind
    show block < m.nextblock
    rw [hnext]
    exact (Genv.globalenv p).genv_symb_range id block hfind
  · intro block fd hfind
    show block < m.nextblock
    rw [hnext]
    apply (Genv.globalenv p).genv_defs_range block (.Gfun fd)
    unfold Genv.find_funct_ptr at hfind
    cases hd : Genv.find_def (Genv.globalenv p) block with
    | none => rw [hd] at hfind; contradiction
    | some gd =>
        rw [hd] at hfind
        cases gd with
        | Gvar => simp at hfind
        | Gfun fd' =>
            simp only [Option.some.injEq] at hfind
            subst fd'
            exact hd
  · intro block gv hfind
    show block < m.nextblock
    rw [hnext]
    apply (Genv.globalenv p).genv_defs_range block (.Gvar gv)
    unfold Genv.find_var_info at hfind
    cases hd : Genv.find_def (Genv.globalenv p) block with
    | none => rw [hd] at hfind; contradiction
    | some gd =>
        rw [hd] at hfind
        cases gd with
        | Gfun => simp at hfind
        | Gvar gv' =>
            simp only [Option.some.injEq] at hfind
            subst gv'
            exact hd

-- Lean: former statement.
private theorem transfInitialStatesAux {p : Linear.program} {tp : Mach.program}
    (hprog : match_prog p tp) {source : Linear.state}
    (hsource : Linear.initial_state p source) :
    ∃ target, Mach.initial_state tp target ∧
      match_states (Genv.globalenv p) (Genv.globalenv tp) source target := by
  cases hsource with
  | initial_state_intro block fd mem hmem hsymbol hfun hsig =>
      obtain ⟨targetFd, htfun, htrans⟩ := function_ptr_translated hprog hfun
      have htmem : Genv.init_mem tp = some mem := by
        exact Genv.init_mem_transf_partial hprog mem hmem
      have htsymbol : Genv.find_symbol (Genv.globalenv tp) tp.prog_main = some block := by
        rw [Linking.match_program_main hprog, symbols_preserved hprog]
        exact hsymbol
      let inj := Mem.flat_inj mem.nextblock
      have hglobal := globalBlocksInit p hmem
      refine ⟨Mach.state.Callstate [] block (Mach.Regmap.init .Vundef) mem,
        .initial_state_intro block mem htmem htsymbol, ?_⟩
      apply match_states.match_states_call [] fd (Locmap.init .Vundef) mem [] block
        (Mach.Regmap.init .Vundef) mem inj targetFd 
      · apply match_stacks.match_stacks_empty (Linear.funsig fd)
        intro loc hloc
        rw [hsig, loc_arguments_main] at hloc
        contradiction
      · exact htrans
      · exact htfun
      · intro reg
        exact .val_inject_undef _
      · simp only [stack_contents]
        refine ⟨trivial,
          ⟨Genv.initmem_inject p mem hmem, hglobal,
            fun _ _ _ hfalse => hfalse.elim⟩,
          fun _ _ hfalse _ => hfalse.elim⟩

include TRANSF in
theorem transf_initial_states :
    ∀ st1, Linear.initial_state prog st1 →
    ∃ st2, Mach.initial_state tprog st2 ∧ match_states ge tge st1 st2 := by
  intro st1 h
  exact transfInitialStatesAux TRANSF h

theorem transf_final_states {sourceGe : Linear.genv} {targetGe : Mach.genv}
    {source : Linear.state} {target : Mach.state} {result : I32}
    (hmatch : match_states sourceGe targetGe source target)
    (hfinal : Linear.final_state source result) : Mach.final_state target result := by
  cases hfinal with
  | final_state_intro locs mem result hresult =>
      cases hmatch with
      | match_states_return sourceStack sourceLocs sourceMem targetStack regs targetMem inj sig hstacks hregs hsep =>
          cases hstacks with
          | match_stacks_empty sig hpossible =>
              apply Mach.final_state.final_state_intro regs targetMem .AX result
              · simp [AST.signature_main, AST.signature.mk', loc_result, loc_result_64,
                  AST.proj_sig_res, AST.proj_xtype, Archi.ptr64]
              · apply injectVintEq
                have hsource : locs (.R .AX) = .Vint result := by
                  simpa [AST.signature_main, AST.signature.mk', loc_result, loc_result_64,
                    AST.proj_sig_res, AST.proj_xtype, Archi.ptr64,
                    Locmap.getpair, AST.map_rpair] using hresult
                exact hsource ▸ hregs .AX

include TRANSF in
theorem wt_prog :
    ∀ i fd, (i, AST.globdef.Gfun fd) ∈ prog.prog_defs → wt_fundef fd := by
  intro id fd hmem
  obtain ⟨⟨_, g⟩, _, _, R⟩ := list_forall2_in_left _ _ _ _ TRANSF.1 hmem
  cases R with
  | match_globdef_fun _ hfun =>
      cases fd with
      | External ef => trivial
      | Internal f =>
          obtain ⟨tf, _, hf⟩ := transfFundefInternalInv hfun
          exact transfFunctionWellTypedFrame hf

include TRANSF return_address_offset_exists hES in
theorem transf_program_correct :
    forward_simulation (Linear.semantics ES prog) (Mach.semantics ES return_address_offset tprog) := by
  let ms : Linear.state → Mach.state → Prop :=
    fun s s' => wt_state s ∧ match_states ge tge s s'
  apply forward_simulation_plus _ _ (fun id => by rw [show symbolenv
    (Mach.semantics ES return_address_offset tprog) = symbolenv (Linear.semantics ES prog) from
      senv_preserved_eq TRANSF]) ms
  · intro st1 h
    obtain ⟨st2, A, B⟩ := transf_initial_states TRANSF st1 h
    exact ⟨st2, A, wt_initial_state (wt_prog TRANSF) st1 h, B⟩
  · intro st1 st2 r h hfinal
    exact transf_final_states h.2 hfinal
  · intro s1 t s2 hstep s1' h
    obtain ⟨s2', A, B⟩ :=
      transf_step_correct return_address_offset return_address_offset_exists ES hES TRANSF
        s1 t s2 hstep h.1 s1' h.2
    exact ⟨s2', A,
      step_type_preservation (wt_prog TRANSF) ES hES s1 t s2 hstep h.1, B⟩

end PRESERVATION

end CompCert.Stackingproof


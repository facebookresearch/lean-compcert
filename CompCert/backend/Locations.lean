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
import CompCert.lib.Ordered
import CompCert.x86.Machregs
import CompCert.lean.support.MirrorAlias

-- Lean port of CompCert 3.17 backend/Locations.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Locations

/-! Locations are a refinement of RTL pseudo-registers, used to reflect
  the results of register allocation (file `Allocation`). -/

-- Rocq: From Coq Require Import OrderedType.
-- Rocq: Require Import Coqlib Maps Ordered.
-- Rocq: Require Import AST Values.
-- Rocq: Require Export Machregs.
open CompCert.Coqlib CompCert.Maps CompCert.Ordered CompCert.AST CompCert.Values CompCert.Machregs

/-! # Representation of locations -/

/-! A location is either a processor register or (an abstract designation of)
  a slot in the activation record of the current function. -/

/-! ## Processor registers -/

/-! Processor registers usable for register allocation are defined
  in module `Machregs`. -/

/-! ## Slots in activation records -/

/-- A slot in an activation record is designated abstractly by a kind,
  a type and an integer offset.  Three kinds are considered:
- `Local`: these are the slots used by register allocation for
  pseudo-registers that cannot be assigned a hardware register.
- `Incoming`: used to store the parameters of the current function
  that cannot reside in hardware registers, as determined by the
  calling conventions.
- `Outgoing`: used to store arguments to called functions that
  cannot reside in hardware registers, as determined by the
  calling conventions. -/
inductive slot : Type where
  | Local
  | Incoming
  | Outgoing
  deriving Repr, DecidableEq, BEq, Inhabited, Ord

export slot (Local Incoming Outgoing)

/-! Morally, the `Incoming` slots of a function are the `Outgoing`
slots of its caller function.

The type of a slot indicates how it will be accessed later once mapped to
actual memory locations inside a memory-allocated activation record:
as 32-bit integers/pointers (type `Tint`) or as 64-bit floats (type `Tfloat`).

The offset of a slot, combined with its type and its kind, identifies
uniquely the slot and will determine later where it resides within the
memory-allocated activation record.  Offsets are always positive. -/

abbrev slot_eq : ∀ (p q: slot), Decidable (p = q) := decEq

-- Rocq: Open Scope Z_scope.

def typesize (ty: AST.typ) : Int :=
  match ty with
  | .Tint => 1
  | .Tlong => 2
  | .Tfloat => 2
  | .Tsingle => 1
  | .Tany32 => 1
  | .Tany64 => 2

theorem typesize_pos :
  ∀ (ty: AST.typ), typesize ty > 0 := by
  intro ty; cases ty <;> decide

def typealign (ty: AST.typ) : Int :=
  match ty with
  | .Tint => 1
  | .Tlong => 2
  | .Tfloat => 1
  | .Tsingle => 1
  | .Tany32 => 1
  | .Tany64 => 1

theorem typealign_pos :
  ∀ (ty: AST.typ), typealign ty > 0 := by
  intro ty; cases ty <;> decide

theorem typealign_typesize :
  ∀ (ty: AST.typ), (typealign ty ∣ typesize ty) := by
  intro ty; cases ty <;> simp [typealign, typesize]

/-! ## Locations -/

/-- Locations are just the disjoint union of machine registers and
  activation record slots. -/
inductive loc : Type where
  | R (r: Machregs.mreg)
  | S (sl: slot) (pos: Int) (ty: AST.typ)
  deriving Repr, DecidableEq, Inhabited

export loc (R S)

namespace Loc

def type (l: loc) : AST.typ :=
  match l with
  | .R r => Machregs.mreg_type r
  | .S _sl _pos ty => ty

abbrev eq : ∀ (p q: loc), Decidable (p = q) := decEq

/-- As mentioned previously, two locations can be different (in the sense
of the `<>` mathematical disequality), yet denote
overlapping memory chunks within the activation record.
Given two locations, three cases are possible:
- They are equal (in the sense of the `=` equality)
- They are different and non-overlapping.
- They are different but overlapping.

The second case (different and non-overlapping) is characterized
by the following `Loc.diff` predicate. -/
def diff (l1 l2: loc) : Prop :=
  match l1, l2 with
  | .R r1, .R r2 =>
      r1 ≠ r2
  | .S s1 d1 t1, .S s2 d2 t2 =>
      s1 ≠ s2 ∨ d1 + typesize t1 ≤ d2 ∨ d2 + typesize t2 ≤ d1
  | _, _ =>
      True

theorem same_not_diff :
  ∀ l, ¬(diff l l) := by
  intro l
  cases l with
  | R reg => simp [diff]
  | S slot ofs ty =>
      intro h
      rcases h with h | h | h
      · exact h rfl
      · have hpos := typesize_pos ty; omega
      · have hpos := typesize_pos ty; omega

theorem diff_not_eq :
  ∀ l1 l2, diff l1 l2 → l1 ≠ l2 := by
  intro l1 l2 h heq
  subst l2
  exact same_not_diff l1 h

theorem diff_sym :
  ∀ l1 l2, diff l1 l2 → diff l2 l1 := by
  intro l1 l2 h
  cases l1 with
  | R r1 =>
      cases l2 with
      | R r2 => exact Ne.symm h
      | S => trivial
  | S s1 d1 t1 =>
      cases l2 with
      | R => trivial
      | S s2 d2 t2 =>
          rcases h with h | h | h
          · exact Or.inl (Ne.symm h)
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)

instance diff_dec (l1 l2: loc) : Decidable (Loc.diff l1 l2) := by
  cases l1 <;> cases l2 <;> simp only [diff] <;> infer_instance

/-- We now redefine some standard notions over lists, using the `Loc.diff`
predicate instead of standard disequality `<>`.

`Loc.notin l ll` holds if the location `l` is different from all locations
in the list `ll`. -/
def notin (l: loc) (ll: List loc) : Prop :=
  match ll with
  | [] => True
  | l1 :: ls => diff l l1 ∧ notin l ls

theorem notin_iff :
  ∀ l ll, notin l ll ↔ (∀ l', l' ∈ ll → Loc.diff l l') := by
  intro l ll
  induction ll with
  | nil => simp [notin]
  | cons head tail ih => simp [notin, ih]

theorem notin_not_in :
  ∀ l ll, notin l ll → ¬(l ∈ ll) := by
  intro l ll h hmem
  exact same_not_diff l (((notin_iff l ll).mp h) l hmem)

instance notin_dec (l: loc) (ll: List loc) : Decidable (notin l ll) :=
  match ll with
  | [] => isTrue trivial
  | head :: tail =>
      match diff_dec l head, notin_dec l tail with
      | isTrue hh, isTrue ht => isTrue ⟨hh, ht⟩
      | isFalse hh, _ => isFalse (fun h => hh h.1)
      | _, isFalse ht => isFalse (fun h => ht h.2)

/-- `Loc.disjoint l1 l2` is true if the locations in list `l1`
are different from all locations in list `l2`. -/
def disjoint (l1 l2: List loc) : Prop :=
  ∀ x1 x2, x1 ∈ l1 → x2 ∈ l2 → diff x1 x2

theorem disjoint_cons_left :
  ∀ a l1 l2,
  disjoint (a :: l1) l2 → disjoint l1 l2 := by
  intro a l1 l2 h x1 x2 h1 h2
  exact h x1 x2 (.tail _ h1) h2

theorem disjoint_cons_right :
  ∀ a l1 l2,
  disjoint l1 (a :: l2) → disjoint l1 l2 := by
  intro a l1 l2 h x1 x2 h1 h2
  exact h x1 x2 h1 (.tail _ h2)

theorem disjoint_sym :
  ∀ l1 l2, disjoint l1 l2 → disjoint l2 l1 := by
  intro l1 l2 h x1 x2 h1 h2
  exact diff_sym _ _ (h x2 x1 h2 h1)

theorem in_notin_diff :
  ∀ l1 l2 ll, notin l1 ll → l2 ∈ ll → diff l1 l2 := by
  intro l1 l2 ll h hm
  exact (notin_iff l1 ll).mp h l2 hm

theorem notin_disjoint :
  ∀ l1 l2,
  (∀ x, x ∈ l1 → notin x l2) → disjoint l1 l2 := by
  intro l1 l2 h x1 x2 h1 h2
  exact (notin_iff x1 l2).mp (h x1 h1) x2 h2

theorem disjoint_notin :
  ∀ l1 l2 x, disjoint l1 l2 → x ∈ l1 → notin x l2 := by
  intro l1 l2 x h hx
  exact (notin_iff x l2).mpr (fun l' hl' => h x l' hx hl')

/-- `Loc.norepet ll` holds if the locations in list `ll` are pairwise
different. -/
inductive norepet : List loc → Prop where
| norepet_nil :
    norepet []
| norepet_cons :
    ∀ hd tl, notin hd tl → norepet tl → norepet (hd :: tl)

instance norepet_dec (ll: List loc) : Decidable (norepet ll) :=
  match ll with
  | [] => isTrue .norepet_nil
  | head :: tail =>
      match notin_dec head tail, norepet_dec tail with
      | isTrue hn, isTrue ht => isTrue (.norepet_cons head tail hn ht)
      | isFalse hn, _ => isFalse (fun h => by cases h; contradiction)
      | _, isFalse ht => isFalse (fun h => by cases h; contradiction)

/-- `Loc.no_overlap l1 l2` holds if elements of `l1` never overlap partially
with elements of `l2`. -/
def no_overlap (l1 l2 : List loc) :=
 ∀ r, r ∈ l1 → ∀ s, s ∈ l2 → r = s ∨ Loc.diff r s

end Loc

/-! # Mappings from locations to values -/

/-! The `Locmap` module defines mappings from locations to values,
  used as evaluation environments for the semantics of the `LTL`
  and `Linear` intermediate languages. -/

-- Rocq: Set Implicit Arguments.

namespace Locmap

  abbrev t := loc → Values.val

  def init (x: Values.val) : t := fun (_: loc) => x

  def get (l: loc) (m: t) : Values.val := m l

  /-- The `set` operation over location mappings reflects the overlapping
      properties of locations: changing the value of a location `l`
      invalidates (sets to `Vundef`) the locations that partially overlap
      with `l`.  In other terms, the result of `set l v m`
      maps location `l` to value `v`, locations that overlap with `l`
      to `Vundef`, and locations that are different (and non-overlapping)
      from `l` to their previous values in `m`.  This is apparent in the
      ``good variables'' properties `Locmap.gss` and `Locmap.gso`.

      Additionally, the `set` operation also anticipates the fact that
      abstract stack slots are mapped to concrete memory locations
      in the `Stacking` phase.  Hence, values stored in stack slots
      are normalized according to the type of the slot. -/
  def set (l: loc) (v: Values.val) (m: t) : t :=
    fun (p: loc) =>
      if l = p then
        match l with | .R _r => v | .S _sl _ofs ty => Values.Val.load_result (AST.chunk_of_type ty) v
      else if Loc.diff l p then
        m p
      else .Vundef

  @[simp] theorem gss : ∀ l v m,
    (set l v m) l =
    match l with | .R _r => v | .S _sl _ofs ty => Values.Val.load_result (AST.chunk_of_type ty) v := by
    intro l v m; simp [set]

  @[simp] theorem gss_reg : ∀ r v m, (set (.R r) v m) (.R r) = v := by
    intro r v m; simp [set]

  theorem gss_typed : ∀ l v m, Values.Val.has_type v (Loc.type l) → (set l v m) l = v := by
    intro l v m h
    rw [gss]
    cases l with
    | R => rfl
    | S slot ofs ty =>
        cases ty <;> cases v <;>
          simp [Loc.type, Values.Val.has_type, AST.chunk_of_type, Values.Val.load_result] at h ⊢ <;>
            assumption

  theorem gso : ∀ l v m p, Loc.diff l p → (set l v m) p = m p := by
    intro l v m p h
    simp [set, Loc.diff_not_eq _ _ h, h]

  def undef (ll: List loc) (m: t) : t :=
    match ll with
    | [] => m
    | l1 :: ll' => undef ll' (set l1 .Vundef m)

  theorem guo : ∀ ll l m, Loc.notin l ll → (undef ll m) l = m l := by
    intro ll
    induction ll with
    | nil => intro l m _; rfl
    | cons head tail ih =>
        intro l m h
        simp only [Loc.notin] at h
        rw [undef, ih l _ h.2, gso _ _ _ _ (Loc.diff_sym _ _ h.1)]

  theorem gus : ∀ ll l m, l ∈ ll → (undef ll m) l = .Vundef := by
    have P : ∀ ll l m, m l = .Vundef → (undef ll m) l = .Vundef := by
      intro ll
      induction ll with
      | nil => intro l m h; exact h
      | cons a ll ih =>
          intro l m h
          apply ih
          by_cases heq : a = l
          · subst a
            rw [gss]
            cases l with
            | R => rfl
            | S slot ofs ty => cases ty <;> rfl
          · by_cases hdiff : Loc.diff a l
            · rw [gso _ _ _ _ hdiff, h]
            · simp [set, heq, hdiff]
    intro ll
    induction ll with
    | nil => intro l m h; contradiction
    | cons a ll ih =>
        intro l m h
        rcases List.mem_cons.mp h with rfl | htail
        · apply P ll l (set l .Vundef m)
          apply gss_typed
          simp [Values.Val.has_type]
        · exact ih l _ htail

  def getpair (p: AST.rpair loc) (m: t) : Values.val :=
    match p with
    | .One l => m l
    | .Twolong l1 l2 => Values.Val.longofwords (m l1) (m l2)

  def setpair (p: AST.rpair Machregs.mreg) (v: Values.val) (m: t) : t :=
    match p with
    | .One r => set (.R r) v m
    | .Twolong hi lo => set (.R lo) (Values.Val.loword  v) (set (.R hi) (Values.Val.hiword v) m)

  theorem getpair_exten :
    ∀ p ls1 ls2,
    (∀ l, l ∈ AST.regs_of_rpair p → ls2 l = ls1 l) →
    getpair p ls2 = getpair p ls1 := by
    intro p ls1 ls2 h
    cases p with
    | One reg => exact h reg (by simp [AST.regs_of_rpair])
    | Twolong hi lo =>
        simp only [getpair]
        rw [h hi (by simp [AST.regs_of_rpair]), h lo (by simp [AST.regs_of_rpair])]

  theorem gpo :
    ∀ p v m l,
    AST.forall_rpair (fun r => Loc.diff l (.R r)) p → setpair p v m l = m l := by
    intro p v m l h
    cases p with
    | One reg => exact gso _ _ _ _ (Loc.diff_sym _ _ h)
    | Twolong hi lo =>
        simp only [setpair, AST.forall_rpair] at h ⊢
        rw [gso _ _ _ _ (Loc.diff_sym _ _ h.2), gso _ _ _ _ (Loc.diff_sym _ _ h.1)]

  def setres (res: AST.builtin_res Machregs.mreg) (v: Values.val) (m: t) : t :=
    match res with
    | .BR r => set (.R r) v m
    | .BR_none => m
    | .BR_splitlong hi lo =>
        setres lo (Values.Val.loword v) (setres hi (Values.Val.hiword v) m)

end Locmap

/-! # Total ordering over locations -/

namespace IndexedTyp
  abbrev t := AST.typ
  def index (x: t) : positive :=
    match x with
    | .Tany32 => 1
    | .Tint => 2
    | .Tsingle => 3
    | .Tany64 => 4
    | .Tfloat => 5
    | .Tlong => 6
  theorem index_inj : ∀ x y, index x = index y → x = y := by
    intro x y h; cases x <;> cases y <;> first | rfl | simp [index] at h
  abbrev eq : ∀ (x y : t), Decidable (x = y) := decEq
end IndexedTyp

-- Rocq: Module OrderedTyp := OrderedIndexed(IndexedTyp).
-- (Lean: `OrderedTyp` is not instantiated from lib/Ordered's `OrderedIndexed` (ADAPTATIONS §12);
-- `OrderedTyp.lt x y` is `Plt (IndexedTyp.index x) (IndexedTyp.index y)`.)

namespace IndexedSlot
  abbrev t := slot
  def index (x: t) : positive :=
    match x with | .Local => 1 | .Incoming => 2 | .Outgoing => 3
  theorem index_inj : ∀ x y, index x = index y → x = y := by
    intro x y h; cases x <;> cases y <;> first | rfl | simp [index] at h
  abbrev eq := slot_eq
end IndexedSlot

-- Rocq: Module OrderedSlot := OrderedIndexed(IndexedSlot).
-- (Lean: `OrderedSlot.lt x y` is `Plt (IndexedSlot.index x) (IndexedSlot.index y)`.)

namespace OrderedLoc
  abbrev t := loc
  def eq (x y: t) := x = y
  def lt (x y: t) :=
    match x, y with
    | .R r1, .R r2 => Plt (Machregs.IndexedMreg.index r1) (Machregs.IndexedMreg.index r2)
    | .R _, .S _ _ _ => True
    | .S _ _ _, .R _ => False
    | .S sl1 ofs1 ty1, .S sl2 ofs2 ty2 =>
        Plt (IndexedSlot.index sl1) (IndexedSlot.index sl2) ∨ (sl1 = sl2 ∧
        (ofs1 < ofs2 ∨ (ofs1 = ofs2 ∧ Plt (IndexedTyp.index ty1) (IndexedTyp.index ty2))))
  theorem eq_refl : ∀ x : t, eq x x := fun _ => rfl
  theorem eq_sym : ∀ x y : t, eq x y → eq y x := fun _ _ h => h.symm
  theorem eq_trans : ∀ x y z : t, eq x y → eq y z → eq x z := fun _ _ _ h1 h2 => h1.trans h2
  theorem lt_trans : ∀ x y z : t, lt x y → lt y z → lt x z := by
    intro x y z h1 h2
    cases x with
    | R r1 =>
        cases y with
        | R r2 =>
            cases z with
            | R r3 => simp only [lt, Plt, positive] at h1 h2 ⊢; omega
            | S => trivial
        | S =>
            cases z with
            | R => simp [lt] at h2
            | S => trivial
    | S s1 o1 t1 =>
        cases y with
        | R => simp [lt] at h1
        | S s2 o2 t2 =>
            cases z with
            | R => simp [lt] at h2
            | S s3 o3 t3 =>
                simp only [lt, Plt, positive] at h1 h2 ⊢
                rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
                · exact .inl (by omega)
                · exact .inl h1
                · exact .inl h2
                · right; refine ⟨rfl, ?_⟩
                  rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
                  · exact .inl (by omega)
                  · exact .inl h1
                  · exact .inl h2
                  · exact .inr ⟨rfl, by omega⟩
  theorem lt_not_eq : ∀ x y : t, lt x y → ¬ eq x y := by
    intro x y h heq
    unfold eq at heq; subst heq
    cases x with
    | R r => simp only [lt, Plt, positive] at h; omega
    | S s o ty =>
        simp only [lt, Plt, positive] at h
        rcases h with h | ⟨_, h | ⟨_, h⟩⟩ <;> omega
  /-- Lean: Rocq's proof script builds the comparison from `OrderedPositive.compare` on the
  register indices, then `OrderedSlot.compare`, `OrderedZ.compare` and `OrderedTyp.compare` (the
  functor applications `OrderedSlot`/`OrderedTyp` are not declared: `OrderedPositive.compare` on
  the indices). -/
  def compare (x y : t) : CompCert.Ordered.Compare lt eq x y :=
    match x, y with
    | .R r1, .R r2 =>
      match CompCert.Ordered.OrderedPositive.compare (Machregs.IndexedMreg.index r1) (Machregs.IndexedMreg.index r2) with
      | .LT l => .LT l
      | .EQ e => .EQ (by unfold eq; rw [CompCert.Machregs.IndexedMreg.index_inj r1 r2 e])
      | .GT l => .GT l
    | .R _, .S _ _ _ => .LT trivial
    | .S _ _ _, .R _ => .GT trivial
    | .S sl1 ofs1 ty1, .S sl2 ofs2 ty2 =>
      match CompCert.Ordered.OrderedPositive.compare (IndexedSlot.index sl1)
          (IndexedSlot.index sl2) with
      | .LT l => .LT (Or.inl l)
      | .EQ e =>
        match CompCert.Ordered.OrderedZ.compare ofs1 ofs2 with
        | .LT l => .LT (Or.inr ⟨IndexedSlot.index_inj _ _ e, Or.inl l⟩)
        | .EQ e' =>
          match CompCert.Ordered.OrderedPositive.compare (IndexedTyp.index ty1)
              (IndexedTyp.index ty2) with
          | .LT l => .LT (Or.inr ⟨IndexedSlot.index_inj _ _ e, Or.inr ⟨e', l⟩⟩)
          | .EQ e'' => .EQ (by
              unfold eq
              rw [IndexedSlot.index_inj _ _ e, IndexedTyp.index_inj _ _ e'']
              unfold CompCert.Ordered.OrderedZ.eq at e'
              rw [e'])
          | .GT l => .GT (Or.inr ⟨(IndexedSlot.index_inj _ _ e).symm, Or.inr ⟨e'.symm, l⟩⟩)
        | .GT l => .GT (Or.inr ⟨(IndexedSlot.index_inj _ _ e).symm, Or.inl l⟩)
      | .GT l => .GT (Or.inl l)
  abbrev eq_dec := Loc.eq

/-- Connection between the ordering defined here and the `Loc.diff` predicate. -/
  def diff_low_bound (l: loc) : loc :=
    match l with
    | .R _mr => l
    | .S sl ofs _ty => .S sl (ofs - 1) .Tany64

  def diff_high_bound (l: loc) : loc :=
    match l with
    | .R _mr => l
    | .S sl ofs ty => .S sl (ofs + typesize ty - 1) .Tlong

  theorem outside_interval_diff :
    ∀ l l', lt l' (diff_low_bound l) ∨ lt (diff_high_bound l) l' → Loc.diff l l' := by
    intro l l' h
    cases l with
    | R reg =>
        cases l' with
        | R otherReg =>
            cases reg <;> cases otherReg <;> simp [lt, Plt, diff_low_bound, diff_high_bound,
              Loc.diff, Machregs.IndexedMreg.index] at h ⊢
        | S => trivial
    | S slot ofs ty =>
        cases l' with
        | R => trivial
        | S otherSlot otherOfs otherTy =>
            cases slot <;> cases otherSlot <;> cases ty <;> cases otherTy <;>
              simp [lt, Plt, diff_low_bound, diff_high_bound, Loc.diff, IndexedSlot.index,
                IndexedTyp.index, typesize] at h ⊢ <;> omega

  theorem diff_outside_interval :
    ∀ l l', Loc.diff l l' → lt l' (diff_low_bound l) ∨ lt (diff_high_bound l) l' := by
    intro l l' h
    cases l with
    | R reg =>
        cases l' with
        | R otherReg =>
            cases reg <;> cases otherReg <;> simp [lt, Plt, diff_low_bound, diff_high_bound,
              Loc.diff, Machregs.IndexedMreg.index] at h ⊢
        | S => simp [lt, diff_low_bound, diff_high_bound]
    | S slot ofs ty =>
        cases l' with
        | R => simp [lt, diff_low_bound, diff_high_bound]
        | S otherSlot otherOfs otherTy =>
            cases slot <;> cases otherSlot <;> cases ty <;> cases otherTy <;>
              simp [lt, Plt, diff_low_bound, diff_high_bound, Loc.diff, IndexedSlot.index,
                IndexedTyp.index, typesize] at h ⊢ <;> omega

end OrderedLoc

end CompCert.Locations

namespace CompCert.Locations
-- Lean: dot notation on `l : loc` with the old field-style names (`l.type`).
mirror_alias loc.type => Loc.type
end CompCert.Locations

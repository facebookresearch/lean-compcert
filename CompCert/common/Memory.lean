/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-          Sandrine Blazy, ENSIIE and INRIA Paris-Rocquencourt        -/
/-          with contributions from Andrew Appel, Rob Dockins,         -/
/-          and Gordon Stewart (Princeton University)                  -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the GNU Lesser General Public License as        -/
/-  published by the Free Software Foundation, either version 2.1 of   -/
/-  the License, or  (at your option) any later version.               -/
/-  This file is also distributed under the terms of the               -/
/-  INRIA Non-Commercial License Agreement.                            -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.
-- Rocq: From Coq Require Import Zwf.
-- Rocq: Require Intv.
-- Rocq: Require Archi.
-- Rocq: Require Import Axioms Coqlib Maps Integers Floats AST Values.
-- Rocq: Require Export Memdata Memtype.
import CompCert.lean.support.MapsPositive
import CompCert.lib.Intv
import CompCert.common.Memtype

-- Lean port of CompCert 3.17 common/Memory.v; differences: see docs/mirror/ADAPTATIONS.md

/-! This file develops the memory model that is used in the dynamic
  semantics of all the languages used in the compiler.
  It defines a type `mem` of memory states, the following 4 basic
  operations over memory states, and their properties:
- `load`: read a memory chunk at a given address;
- `store`: store a memory chunk at a given address;
- `alloc`: allocate a fresh memory block;
- `free`: invalidate a memory block. -/

/-! ### Lean: notes on this file

- Rocq's `Module Mem <: MEM` is the namespace `CompCert.Mem` (not `CompCert.Memory.Mem`): every
  importer refers to `Mem.load`, `Mem.store`, ... as Rocq does (ADAPTATIONS.md).
- `positive = Nat`: blocks are `Nat`s, and `mem` has one Lean-only field `nextblock_pos`
  (the positivity of `nextblock`, implicit in Rocq's `positive`). `PMap.set 0` is a no-op and
  `PMap.get 0` returns the default (the key `0` is not a `positive`).
- The executable operations test permissions with the Lean-only boolean deciders `permb`,
  `rangePerm`, `validAccess` (the bodies of the pre-mirror port, unchanged); the Rocq predicates
  `perm`, `range_perm`, `valid_access` are `Prop`s, decided by the instances `perm_dec`,
  `range_perm_dec`, `valid_access_dec`, which compute with those booleans (`permb_iff`, ...).
-/

-- Rocq: (* To avoid useless definitions of inductors in extracted code. *)
-- Rocq: Local Unset Elimination Schemes.
-- Rocq: Local Unset Case Analysis Schemes.

-- Rocq: Local Notation "a # b" := (PMap.get b a) (at level 1).
-- Lean: written `PMap.get b a`.

namespace CompCert

/-- Lean-only (pre-mirror name): Rocq's `perm_order'` as a boolean, used by the executable
`permb`. -/
@[inline] def permOrder' (po : Option Memtype.permission) (p : Memtype.permission) : Bool :=
  match po with | some p' => Memtype.permission.order p' p | none => false

-- Rocq: Module Mem <: MEM.
namespace Mem

open CompCert.Memdata CompCert.Memtype
open CompCert.Coqlib (list_forall2 list_forall2_nil list_forall2_cons)
-- Lean: Rocq's `Require Import Values` names used by the statements below.
open CompCert.Values (Val.has_type Val.has_rettype Val.lessdef Val.inject meminj)

-- Lean: `omega` does not unfold the abbreviations `Block` and `Positive` (both `Nat`).
local macro "bomega" : tactic =>
  `(tactic| ((try simp only [CompCert.Values.block, CompCert.Coqlib.positive] at *) <;> omega))

-- Lean: Lean-only facts on the port's `PMap` (positive keys are `Nat`, so the key `0` is a case).
private theorem pmap_get_zero {A : Type} (m : Maps.PMap A) : Maps.PMap.get 0 m = m.default := by
  simp [Maps.PMap.get, PTree.get_zero]

private theorem pmap_gsspec {A : Type} (p q : positive) (v : A) (m : Maps.PMap A) :
    Maps.PMap.get p (Maps.PMap.set q v m) = if p = q ∧ 1 ≤ q then v else Maps.PMap.get p m := by
  by_cases h : p = q
  · subst h
    by_cases hq : 1 ≤ p
    · rw [if_pos ⟨rfl, hq⟩, Maps.PMap.gss _ hq]
    · have : p = 0 := by bomega
      subst this
      rw [if_neg (by bomega), pmap_get_zero, pmap_get_zero]
      rfl
  · rw [if_neg (fun h' => h h'.1), Maps.PMap.gso _ _ _ _ h]

private theorem ptree_get_large {A : Type} :
    ∀ (t : Maps.PTree A), ∃ N, ∀ p, N ≤ p → Maps.PTree.get p t = none
  | .Leaf => ⟨0, fun _ _ => rfl⟩
  | .Node l _ r => by
      obtain ⟨Nl, hl⟩ := ptree_get_large l
      obtain ⟨Nr, hr⟩ := ptree_get_large r
      refine ⟨2 * (Nl + Nr) + 2, fun p hp => ?_⟩
      simp only [Maps.PTree.get]
      rw [if_neg (by bomega)]
      split
      · exact hl _ (by bomega)
      · exact hr _ (by bomega)

/-- Rocq's `perm_order'`. -/
def perm_order' (po : Option permission) (p : permission) :=
  match po with
  | some p' => perm_order p' p
  | none => False

def perm_order'' (po1 po2 : Option permission) :=
  match po1, po2 with
  | some p1, some p2 => perm_order p1 p2
  | _, none => True
  | none, some _ => False

-- Lean: `ZMap memval` is Rocq's `ZMap.t memval` (the abbreviation `CompCert.ZMap` of lib/Maps).
structure mem' : Type where
  mkmem ::
  mem_contents : Maps.PMap (ZMap memval)  /- `block -> offset -> memval` -/
  mem_access : Maps.PMap (Int → perm_kind → Option permission)
                                     /- `block -> offset -> kind -> option permission` -/
  nextblock : Values.block
  access_max :
    ∀ b ofs, perm_order'' (Maps.PMap.get b mem_access ofs perm_kind.Max) (Maps.PMap.get b mem_access ofs Cur)
  nextblock_noaccess :
    ∀ b ofs k, ¬ (b < nextblock) → Maps.PMap.get b mem_access ofs k = none
  contents_default :
    ∀ b, (Maps.PMap.get b mem_contents).default = Undef
  -- Lean: positivity of `nextblock`, implicit in Rocq's `positive` (ADAPTATIONS.md).
  nextblock_pos : 1 ≤ nextblock

abbrev mem := mem'
-- Lean: Rocq writes the fields unqualified (`nextblock m`, `mem_contents m`).
export mem' (mem_contents mem_access nextblock access_max nextblock_noaccess contents_default)

theorem mkmem_ext :
    ∀ cont1 cont2 acc1 acc2 next1 next2 a1 a2 b1 b2 c1 c2 d1 d2,
    cont1 = cont2 → acc1 = acc2 → next1 = next2 →
    mem'.mkmem cont1 acc1 next1 a1 b1 c1 d1 = mem'.mkmem cont2 acc2 next2 a2 b2 c2 d2 := by
  intros; subst_vars; rfl

-- Lean: the default of `mem_access` grants no permission. Rocq gets it from
-- `nextblock_noaccess` at the (infinitely many) keys absent from the tree; so does this proof.
-- Needed in Lean only because `PMap.get 0` returns the default (`0` is not a `positive`).
theorem access_default (m : mem) : m.mem_access.default = fun _ _ => none := by
  obtain ⟨N, hN⟩ := ptree_get_large m.mem_access.tree
  funext ofs k
  have h := m.nextblock_noaccess (N + m.nextblock) ofs k (by bomega)
  simp only [Maps.PMap.get] at h
  rw [hN (N + m.nextblock) (Nat.le_add_right _ _)] at h
  exact h

/-! # Validity of blocks and accesses -/

/-- A block address is valid if it was previously allocated. It remains valid
  even after being freed. -/
def valid_block (m : mem) (b : Values.block) := b < m.nextblock

theorem valid_not_valid_diff :
    ∀ m b b', valid_block m b → ¬ (valid_block m b') → b ≠ b' := by
  intro m b b' h1 h2 h; subst h; exact h2 h1

-- Rocq: Local Hint Resolve valid_not_valid_diff: mem.

/-- Lean-only (pre-mirror name): the boolean decision of `valid_block`. -/
@[inline] def validBlock (m : mem) (b : Values.block) : Bool := b < m.nextblock

/-! Permissions -/

def perm (m : mem) (b : Values.block) (ofs : Int) (k : perm_kind) (p : permission) : Prop :=
  perm_order' (Maps.PMap.get b m.mem_access ofs k) p

theorem perm_implies :
    ∀ m b ofs k p1 p2, perm m b ofs k p1 → perm_order p1 p2 → perm m b ofs k p2 := by
  unfold perm perm_order'
  intro m b ofs k p1 p2 h1 h2
  split at h1
  · exact perm_order_trans _ _ _ h1 h2
  · exact h1.elim

-- Rocq: Local Hint Resolve perm_implies: mem.

theorem perm_cur_max :
    ∀ m b ofs p, perm m b ofs Cur p → perm m b ofs perm_kind.Max p := by
  have H : ∀ po1 po2 p, perm_order' po2 p → perm_order'' po1 po2 → perm_order' po1 p := by
    intro po1 po2 p h1 h2
    cases po2 with
    | none => exact h1.elim
    | some p2 =>
        cases po1 with
        | none => exact h2.elim
        | some p1 => exact perm_order_trans _ _ _ h2 h1
  unfold perm
  intro m b ofs p h
  exact H _ _ _ h (m.access_max b ofs)

theorem perm_cur :
    ∀ m b ofs k p, perm m b ofs Cur p → perm m b ofs k p := by
  intro m b ofs k p h
  cases k
  · exact perm_cur_max _ _ _ _ h
  · exact h

theorem perm_max :
    ∀ m b ofs k p, perm m b ofs k p → perm m b ofs perm_kind.Max p := by
  intro m b ofs k p h
  cases k
  · exact h
  · exact perm_cur_max _ _ _ _ h

-- Rocq: Local Hint Resolve perm_cur perm_max: mem.

theorem perm_valid_block :
    ∀ m b ofs k p, perm m b ofs k p → valid_block m b := by
  unfold perm
  intro m b ofs k p h
  by_cases hb : b < m.nextblock
  · exact hb
  · rw [m.nextblock_noaccess b ofs k hb] at h
    exact h.elim

-- Rocq: Local Hint Resolve perm_valid_block: mem.

-- Lean: no permission is ever granted at the block `0` (not a `positive`): `PMap.get 0` returns
-- the default of `mem_access`, which grants nothing (`access_default`).
theorem perm_block_pos :
    ∀ m b ofs k p, perm m b ofs k p → 1 ≤ b := by
  intro m b ofs k p h
  cases b with
  | zero =>
      unfold perm at h
      rw [pmap_get_zero, access_default] at h
      exact h.elim
  | succ b => exact Nat.succ_le_succ (Nat.zero_le b)

/-- Lean-only: the boolean `Permission.order` decides `perm_order`. -/
theorem perm_order_iff_order (p1 p2 : permission) :
    perm_order p1 p2 ↔ Memtype.permission.order p1 p2 = true := by
  cases p1 <;> cases p2 <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first | rfl | constructor | cases h

instance perm_order_dec (p1 p2 : permission) : Decidable (perm_order p1 p2) :=
  decidable_of_iff _ (perm_order_iff_order p1 p2).symm

/-- Lean-only: the boolean `permOrder'` decides `perm_order'`. -/
private theorem perm_order'_iff (op : Option permission) (p : permission) :
    perm_order' op p ↔ permOrder' op p = true := by
  cases op with
  | none => simp [perm_order', permOrder']
  | some p' => exact perm_order_iff_order p' p

instance perm_order'_dec (op : Option permission) (p : permission) : Decidable (perm_order' op p) :=
  decidable_of_iff _ (perm_order'_iff op p).symm

/-- Lean-only (the pre-mirror `Mem.perm`): the boolean decision of `perm`, used by the
executable operations. -/
@[inline] def permb (m : mem) (b : Values.block) (ofs : Int) (k : perm_kind) (p : permission) : Bool :=
  permOrder' (Maps.PMap.get b m.mem_access ofs k) p

theorem permb_iff (m : mem) (b : Values.block) (ofs : Int) (k : perm_kind) (p : permission) :
    permb m b ofs k p = true ↔ perm m b ofs k p :=
  (perm_order'_iff _ _).symm

instance perm_dec (m : mem) (b : Values.block) (ofs : Int) (k : perm_kind) (p : permission) :
    Decidable (perm m b ofs k p) :=
  decidable_of_iff _ (permb_iff m b ofs k p)

def range_perm (m : mem) (b : Values.block) (lo hi : Int) (k : perm_kind) (p : permission) : Prop :=
  ∀ ofs, lo ≤ ofs ∧ ofs < hi → perm m b ofs k p

theorem range_perm_implies :
    ∀ m b lo hi k p1 p2,
    range_perm m b lo hi k p1 → perm_order p1 p2 → range_perm m b lo hi k p2 := by
  unfold range_perm
  intro m b lo hi k p1 p2 h1 h2 ofs h
  exact perm_implies _ _ _ _ _ _ (h1 ofs h) h2

theorem range_perm_cur :
    ∀ m b lo hi k p,
    range_perm m b lo hi Cur p → range_perm m b lo hi k p := by
  unfold range_perm
  intro m b lo hi k p h ofs hofs
  exact perm_cur _ _ _ _ _ (h ofs hofs)

theorem range_perm_max :
    ∀ m b lo hi k p,
    range_perm m b lo hi k p → range_perm m b lo hi perm_kind.Max p := by
  unfold range_perm
  intro m b lo hi k p h ofs hofs
  exact perm_max _ _ _ _ _ (h ofs hofs)

-- Rocq: Local Hint Resolve range_perm_implies range_perm_cur range_perm_max: mem.

/-- Lean-only (pre-mirror name): the boolean decision of `range_perm`, used by the executable
operations. -/
def rangePerm (m : mem) (b : Values.block) (lo hi : Int) (k : perm_kind) (p : permission) : Bool :=
  if lo < hi then permb m b lo k p && rangePerm m b (lo + 1) hi k p else true
termination_by (hi - lo).toNat
decreasing_by bomega

theorem rangePerm_iff (m : mem) (b : Values.block) (lo hi : Int) (k : perm_kind) (p : permission) :
    rangePerm m b lo hi k p = true ↔ range_perm m b lo hi k p := by
  rw [rangePerm]
  split
  · rename_i hlt
    rw [Bool.and_eq_true, rangePerm_iff m b (lo + 1) hi k p, permb_iff]
    constructor
    · intro ⟨h1, h2⟩ ofs hofs
      by_cases he : ofs = lo
      · subst he; exact h1
      · exact h2 ofs ⟨by bomega, hofs.2⟩
    · intro h
      exact ⟨h _ ⟨Int.le_refl _, hlt⟩, fun ofs hofs => h ofs ⟨by bomega, hofs.2⟩⟩
  · exact ⟨fun _ ofs h => absurd h (by bomega), fun _ => rfl⟩
termination_by (hi - lo).toNat
decreasing_by bomega

instance range_perm_dec (m : mem) (b : Values.block) (lo hi : Int) (k : perm_kind) (p : permission) :
    Decidable (range_perm m b lo hi k p) :=
  decidable_of_iff _ (rangePerm_iff m b lo hi k p)

/-- `valid_access m chunk b ofs p` holds if a memory access
    of the given chunk is possible in `m` at address `b, ofs`
    with current permissions `p`.
    This means:
- The range of bytes accessed all have current permission `p`.
- The offset `ofs` is aligned. -/
def valid_access (m : mem) (chunk : AST.memory_chunk) (b : Values.block) (ofs : Int) (p : permission) : Prop :=
  range_perm m b ofs (ofs + size_chunk chunk) Cur p
  ∧ (align_chunk chunk ∣ ofs)

theorem valid_access_implies :
    ∀ m chunk b ofs p1 p2,
    valid_access m chunk b ofs p1 → perm_order p1 p2 →
    valid_access m chunk b ofs p2 := by
  intro m chunk b ofs p1 p2 h1 h2
  exact ⟨range_perm_implies _ _ _ _ _ _ _ h1.1 h2, h1.2⟩

theorem valid_access_freeable_any :
    ∀ m chunk b ofs p,
    valid_access m chunk b ofs Freeable →
    valid_access m chunk b ofs p := by
  intro m chunk b ofs p h
  exact valid_access_implies _ _ _ _ _ _ h (perm_F_any p)

-- Rocq: Local Hint Resolve valid_access_implies: mem.

theorem valid_access_valid_block :
    ∀ m chunk b ofs,
    valid_access m chunk b ofs permission.Nonempty →
    valid_block m b := by
  intro m chunk b ofs h
  have : perm m b ofs Cur permission.Nonempty :=
    h.1 ofs ⟨Int.le_refl _, by have := size_chunk_pos chunk; omega⟩
  exact perm_valid_block _ _ _ _ _ this

-- Rocq: Local Hint Resolve valid_access_valid_block: mem.

theorem valid_access_perm :
    ∀ m chunk b ofs k p,
    valid_access m chunk b ofs p →
    perm m b ofs k p := by
  intro m chunk b ofs k p h
  exact perm_cur _ _ _ _ _ (h.1 ofs ⟨Int.le_refl _, by have := size_chunk_pos chunk; omega⟩)

theorem valid_access_compat :
    ∀ m chunk1 chunk2 b ofs p,
    size_chunk chunk1 = size_chunk chunk2 →
    align_chunk chunk2 ≤ align_chunk chunk1 →
    valid_access m chunk1 b ofs p →
    valid_access m chunk2 b ofs p := by
  intro m chunk1 chunk2 b ofs p hs ha h
  refine ⟨hs ▸ h.1, ?_⟩
  exact Int.dvd_trans (align_le_divides _ _ ha) h.2

/-- Lean-only (pre-mirror name): the boolean decision of `valid_access`, used by the executable
operations. -/
@[inline] def validAccess (m : mem) (chunk : AST.memory_chunk) (b : Values.block) (ofs : Int)
    (p : permission) : Bool :=
  rangePerm m b ofs (ofs + size_chunk chunk) .Cur p && zdivides (align_chunk chunk) ofs

-- Lean: `Zdivide_dec` as the boolean `zdivides` (lib/Coqlib).
private theorem zdivides_iff {p n : Int} (hp : 0 < p) : zdivides p n = true ↔ p ∣ n := by
  simp only [zdivides, zmod, beq_iff_eq]
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hp)]
  exact ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩

private theorem validAccess_iff (m : mem) (chunk : AST.memory_chunk) (b : Values.block) (ofs : Int) (p : permission) :
    validAccess m chunk b ofs p = true ↔ valid_access m chunk b ofs p := by
  simp only [validAccess, Bool.and_eq_true, rangePerm_iff, zdivides_iff (align_chunk_pos chunk)]
  rfl

instance valid_access_dec (m : mem) (chunk : AST.memory_chunk) (b : Values.block) (ofs : Int)
    (p : permission) : Decidable (valid_access m chunk b ofs p) :=
  decidable_of_iff _ (validAccess_iff m chunk b ofs p)

/-- `valid_pointer m b ofs` returns `true` if the address `b, ofs`
  is nonempty in `m` and `false` if it is empty. -/
def valid_pointer (m : mem) (b : Values.block) (ofs : Int) : Bool :=
  -- Lean: Rocq's `perm_dec m b ofs Cur Nonempty` coerced to `bool` is the boolean `permb`.
  permb m b ofs Cur permission.Nonempty

theorem valid_pointer_nonempty_perm :
    ∀ m b ofs,
    valid_pointer m b ofs = true ↔ perm m b ofs Cur permission.Nonempty := by
  intro m b ofs; exact permb_iff _ _ _ _ _

theorem valid_pointer_valid_access :
    ∀ m b ofs,
    valid_pointer m b ofs = true ↔ valid_access m .Mint8unsigned b ofs permission.Nonempty := by
  intro m b ofs
  rw [valid_pointer_nonempty_perm]
  constructor
  · intro h
    refine ⟨fun ofs0 h0 => ?_, Int.one_dvd _⟩
    have : ofs0 = ofs := by simp [size_chunk] at h0; omega
    subst this; exact h
  · intro h
    exact h.1 ofs ⟨Int.le_refl _, by simp [size_chunk]; bomega⟩

/-- C allows pointers one past the last element of an array.  These are not
  valid according to the previously defined `valid_pointer`. The property
  `weak_valid_pointer m b ofs` holds if address `b, ofs` is a valid pointer
  in `m`, or a pointer one past a valid block in `m`.  -/
def weak_valid_pointer (m : mem) (b : Values.block) (ofs : Int) :=
  valid_pointer m b ofs || valid_pointer m b (ofs - 1)

theorem weak_valid_pointer_spec :
    ∀ m b ofs,
    weak_valid_pointer m b ofs = true ↔
      valid_pointer m b ofs = true ∨ valid_pointer m b (ofs - 1) = true := by
  intro m b ofs; simp [weak_valid_pointer]

theorem valid_pointer_implies :
    ∀ m b ofs,
    valid_pointer m b ofs = true → weak_valid_pointer m b ofs = true := by
  intro m b ofs h; exact (weak_valid_pointer_spec _ _ _).2 (Or.inl h)

/-! # Operations over memory stores -/

/-- The initial store -/
def empty : mem :=
  mem'.mkmem (Maps.PMap.init (Maps.ZMap.init Undef))
    (Maps.PMap.init (fun _ofs _k => none))
    1
    (by intro b ofs; simp [Maps.PMap.gi, perm_order''])
    (by intro b ofs k _; simp [Maps.PMap.gi])
    (by intro b; rw [Maps.PMap.gi]; rfl)
    (Nat.le_refl 1)

-- Lean: the type class instance replacing the extracted default value.
instance : Inhabited mem := ⟨empty⟩

/-- Allocation of a fresh block with the given bounds.  Return an updated
  memory state and the address of the fresh block, which initially contains
  undefined cells.  Note that allocation never fails: we model an
  infinite memory. -/
def alloc (m : mem) (lo hi : Int) : mem × Values.block :=
  (mem'.mkmem (Maps.PMap.set m.nextblock
                 (Maps.ZMap.init Undef)
                 m.mem_contents)
     (Maps.PMap.set m.nextblock
                 (fun ofs _k => if lo ≤ ofs && ofs < hi then some Freeable else none)
                 m.mem_access)
     (m.nextblock + 1)
     (by
        intro b ofs
        simp only [pmap_gsspec]
        split
        · dsimp only; split <;> simp [perm_order'', perm_refl]
        · exact m.access_max b ofs)
     (by
        intro b ofs k hb
        rw [pmap_gsspec, if_neg (by bomega)]
        exact m.nextblock_noaccess b ofs k (by bomega))
     (by
        intro b
        rw [pmap_gsspec]
        split
        · rfl
        · exact m.contents_default b)
     (by bomega),
   m.nextblock)

/-- Freeing a block between the given bounds.
  Return the updated memory state where the given range of the given block
  has been invalidated: future reads and writes to this
  range will fail.  Requires freeable permission on the given range. -/
def unchecked_free (m : mem) (b : Values.block) (lo hi : Int) : mem :=
  mem'.mkmem m.mem_contents
    (Maps.PMap.set b
       (fun ofs k => if lo ≤ ofs && ofs < hi then none else Maps.PMap.get b m.mem_access ofs k)
       m.mem_access)
    m.nextblock
    (by
       intro b' ofs
       simp only [pmap_gsspec]
       split
       · rename_i h; obtain ⟨rfl, _⟩ := h
         dsimp only
         split
         · simp [perm_order'']
         · exact m.access_max b' ofs
       · exact m.access_max b' ofs)
    (by
       intro b' ofs k hb
       rw [pmap_gsspec]
       split
       · rename_i h; obtain ⟨rfl, _⟩ := h
         dsimp only
         split
         · rfl
         · exact m.nextblock_noaccess b' ofs k hb
       · exact m.nextblock_noaccess b' ofs k hb)
    m.contents_default
    m.nextblock_pos

-- Lean: `PMap.set 0` is a no-op (the key `0` is not a `positive`); move to lib/Maps.
private theorem pmap_set_zero {A : Type} (v : A) (m : Maps.PMap A) : Maps.PMap.set 0 v m = m := by
  cases m with
  | mk default tree =>
      simp only [Maps.PMap.set]
      rw [Maps.PTree.set.eq_def]
      simp

-- Lean: freeing in the block `0` (not a `positive`) changes nothing.
theorem unchecked_free_zero (m : mem) (lo hi : Int) : unchecked_free m 0 lo hi = m := by
  cases m
  simp only [unchecked_free, pmap_set_zero]

def free (m : mem) (b : Values.block) (lo hi : Int) : Option mem :=
  if rangePerm m b lo hi .Cur .Freeable
  then some (unchecked_free m b lo hi)
  else none

def free_list (m : mem) (l : List (Values.block × Int × Int)) : Option mem :=
  match l with
  | [] => some m
  | (b, lo, hi) :: l' =>
      match free m b lo hi with
      | none => none
      | some m' => free_list m' l'

/-! Memory reads. -/

/-- Reading N adjacent bytes in a block content. -/
def getN (n : Nat) (p : Int) (c : ZMap memval) : List memval :=
  match n with
  | 0 => []
  | n' + 1 => Maps.ZMap.get p c :: getN n' (p + 1) c

/-- `load chunk m b ofs` perform a read in memory state `m`, at address
  `b` and offset `ofs`.  It returns the value of the memory chunk
  at that address.  `None` is returned if the accessed bytes
  are not readable. -/
def load (chunk : AST.memory_chunk) (m : mem) (b : Values.block) (ofs : Int) : Option Values.val :=
  if validAccess m chunk b ofs .Readable
  then some (decode_val chunk (getN (size_chunk_nat chunk) ofs (Maps.PMap.get b m.mem_contents)))
  else none

/-- `loadv chunk m addr` is similar, but the address and offset are given
  as a single value `addr`, which must be a pointer value. -/
def loadv (chunk : AST.memory_chunk) (m : mem) (addr : Values.val) : Option Values.val :=
  match addr with
  | .Vptr b ofs => load chunk m b (Ptrofs.unsigned ofs)
  | _ => none

/-- `loadbytes m b ofs n` reads `n` consecutive bytes starting at
  location `(b, ofs)`.  Returns `None` if the accessed locations are
  not readable. -/
def loadbytes (m : mem) (b : Values.block) (ofs n : Int) : Option (List memval) :=
  if rangePerm m b ofs (ofs + n) .Cur .Readable
  then some (getN n.toNat ofs (Maps.PMap.get b m.mem_contents))
  else none

/-! Memory stores. -/

/-- Writing N adjacent bytes in a block content. -/
def setN (vl : List memval) (p : Int) (c : ZMap memval) : ZMap memval :=
  match vl with
  | [] => c
  | v :: vl' => setN vl' (p + 1) (Maps.ZMap.set p v c)

theorem setN_other :
    ∀ vl c p q,
    (∀ r, p ≤ r ∧ r < p + (vl.length : Int) → r ≠ q) →
    Maps.ZMap.get q (setN vl p c) = Maps.ZMap.get q c := by
  intro vl
  induction vl with
  | nil => intro c p q _; rfl
  | cons a vl ih =>
      intro c p q h
      simp only [setN]
      rw [ih _ _ _ (fun r hr => h r ⟨by bomega, by simp at hr ⊢; omega⟩)]
      exact Maps.ZMap.gso _ _ _ _ (Ne.symm (h p ⟨Int.le_refl _, by simp; omega⟩))

theorem setN_outside :
    ∀ vl c p q,
    q < p ∨ q ≥ p + (vl.length : Int) →
    Maps.ZMap.get q (setN vl p c) = Maps.ZMap.get q c := by
  intro vl c p q h
  apply setN_other
  intro r hr; omega

theorem getN_setN_same :
    ∀ vl p c,
    getN vl.length p (setN vl p c) = vl := by
  intro vl
  induction vl with
  | nil => intro p c; rfl
  | cons a vl ih =>
      intro p c
      simp only [List.length_cons, getN, setN]
      rw [ih, setN_outside _ _ _ _ (Or.inl (by bomega)), Maps.ZMap.gss]

theorem getN_exten :
    ∀ c1 c2 (n : Nat) p,
    (∀ i, p ≤ i ∧ i < p + (n : Int) → Maps.ZMap.get i c1 = Maps.ZMap.get i c2) →
    getN n p c1 = getN n p c2 := by
  intro c1 c2 n
  induction n with
  | zero => intro p _; rfl
  | succ n ih =>
      intro p h
      simp only [getN]
      rw [h p ⟨Int.le_refl _, by bomega⟩, ih (p + 1) (fun i hi => h i ⟨by bomega, by bomega⟩)]

theorem getN_setN_disjoint :
    ∀ vl q c (n : Nat) p,
    Intv.disjoint (p, p + (n : Int)) (q, q + (vl.length : Int)) →
    getN n p (setN vl q c) = getN n p c := by
  intro vl q c n p h
  apply getN_exten
  intro i hi
  apply setN_other
  intro r hr he; subst he
  exact h r hi hr

theorem getN_setN_outside :
    ∀ vl q c (n : Nat) p,
    p + (n : Int) ≤ q ∨ q + (vl.length : Int) ≤ p →
    getN n p (setN vl q c) = getN n p c := by
  intro vl q c n p h
  apply getN_setN_disjoint
  apply Intv.disjoint_range
  exact h

theorem setN_default :
    ∀ vl q c, (setN vl q c).default = c.default := by
  intro vl
  induction vl with
  | nil => intro q c; rfl
  | cons a vl ih => intro q c; simp only [setN]; rw [ih]; rfl

-- Lean: the obligation `contents_default` of `store` and `storebytes` (Rocq's third
-- `Next Obligation`), named so that the importers can rebuild these records.
theorem setN_contents_default (m : mem) (b : Values.block) (vl : List memval) (ofs : Int) :
    ∀ b', (Maps.PMap.get b' (Maps.PMap.set b (setN vl ofs (Maps.PMap.get b m.mem_contents))
      m.mem_contents)).default = Undef := by
  intro b'
  rw [pmap_gsspec]
  split
  · rename_i h; obtain ⟨rfl, _⟩ := h
    rw [setN_default]; exact m.contents_default b'
  · exact m.contents_default b'

/-- `store chunk m b ofs v` perform a write in memory state `m`.
  Value `v` is stored at address `b` and offset `ofs`.
  Return the updated memory store, or `None` if the accessed bytes
  are not writable. -/
def store (chunk : AST.memory_chunk) (m : mem) (b : Values.block) (ofs : Int) (v : Values.val) : Option mem :=
  if validAccess m chunk b ofs .Writable then
    some (mem'.mkmem (Maps.PMap.set b
                        (setN (encode_val chunk v) ofs (Maps.PMap.get b m.mem_contents))
                        m.mem_contents)
            m.mem_access
            m.nextblock
            m.access_max m.nextblock_noaccess (setN_contents_default m b _ ofs) m.nextblock_pos)
  else
    none

/-- `storev chunk m addr v` is similar, but the address and offset are given
  as a single value `addr`, which must be a pointer value. -/
def storev (chunk : AST.memory_chunk) (m : mem) (addr v : Values.val) : Option mem :=
  match addr with
  | .Vptr b ofs => store chunk m b (Ptrofs.unsigned ofs) v
  | _ => none

/-- `storebytes m b ofs bytes` stores the given list of bytes `bytes`
  starting at location `(b, ofs)`.  Returns updated memory state
  or `None` if the accessed locations are not writable. -/
def storebytes (m : mem) (b : Values.block) (ofs : Int) (bytes : List memval) : Option mem :=
  if rangePerm m b ofs (ofs + (bytes.length : Int)) .Cur .Writable then
    some (mem'.mkmem
            (Maps.PMap.set b (setN bytes ofs (Maps.PMap.get b m.mem_contents)) m.mem_contents)
            m.mem_access
            m.nextblock
            m.access_max m.nextblock_noaccess (setN_contents_default m b _ ofs) m.nextblock_pos)
  else
    none

/-- `drop_perm m b lo hi p` sets the max permissions of the byte range
    `(b, lo) ... (b, hi - 1)` to `p`.  These bytes must have current permissions
    `Freeable` in the initial memory state `m`.
    Returns updated memory state, or `None` if insufficient permissions. -/
def drop_perm (m : mem) (b : Values.block) (lo hi : Int) (p : permission) : Option mem :=
  if h : rangePerm m b lo hi .Cur .Freeable then
    some (mem'.mkmem m.mem_contents
            (Maps.PMap.set b
               (fun ofs k => if lo ≤ ofs && ofs < hi then some p else Maps.PMap.get b m.mem_access ofs k)
               m.mem_access)
            m.nextblock
            (by
               intro b' ofs
               simp only [pmap_gsspec]
               split
               · rename_i h; obtain ⟨rfl, _⟩ := h
                 dsimp only
                 split
                 · simp [perm_order'', perm_refl]
                 · exact m.access_max b' ofs
               · exact m.access_max b' ofs)
            (by
               intro b' ofs k hb
               rw [pmap_gsspec]
               split
               · rename_i h'; obtain ⟨rfl, _⟩ := h'
                 dsimp only
                 split
                 · rename_i hr
                   have P : perm m b' ofs k Freeable :=
                     perm_cur _ _ _ _ _ ((rangePerm_iff _ _ _ _ _ _).1 h ofs (by simpa using hr))
                   exact absurd (perm_valid_block _ _ _ _ _ P) hb
                 · exact m.nextblock_noaccess b' ofs k hb
               · exact m.nextblock_noaccess b' ofs k hb)
            m.contents_default
            m.nextblock_pos)
  else none

/-! # Properties of the memory operations -/

/-! Properties of the empty store. -/

theorem nextblock_empty : nextblock empty = 1 := rfl

theorem perm_empty : ∀ b ofs k p, ¬ perm empty b ofs k p := by
  intro b ofs k p
  simp [perm, empty, Maps.PMap.gi, perm_order']

theorem valid_access_empty : ∀ chunk b ofs p, ¬ valid_access empty chunk b ofs p := by
  intro chunk b ofs p h
  exact perm_empty b ofs Cur p (h.1 ofs ⟨Int.le_refl _, by have := size_chunk_pos chunk; omega⟩)

/-! ## Properties related to `load` -/

-- Lean: the executable tests are the booleans `validAccess`/`rangePerm`; these rewrite them to
-- Rocq's decisions `valid_access_dec`/`range_perm_dec`.
private theorem ite_validAccess {α : Type} (m : mem) chunk b ofs p (x y : α) :
    (if validAccess m chunk b ofs p = true then x else y) =
      (if valid_access m chunk b ofs p then x else y) := by
  by_cases h : valid_access m chunk b ofs p
  · rw [if_pos ((validAccess_iff _ _ _ _ _).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((validAccess_iff _ _ _ _ _).1 h')), if_neg h]

private theorem ite_rangePerm {α : Type} (m : mem) b lo hi k p (x y : α) :
    (if rangePerm m b lo hi k p = true then x else y) =
      (if range_perm m b lo hi k p then x else y) := by
  by_cases h : range_perm m b lo hi k p
  · rw [if_pos ((rangePerm_iff _ _ _ _ _ _).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((rangePerm_iff _ _ _ _ _ _).1 h')), if_neg h]

private theorem load_def chunk m b ofs :
    load chunk m b ofs = if valid_access m chunk b ofs Readable
      then some (decode_val chunk (getN (size_chunk_nat chunk) ofs (Maps.PMap.get b m.mem_contents)))
      else none := by
  unfold load; rw [ite_validAccess]

private theorem loadbytes_def m b ofs n :
    loadbytes m b ofs n = if range_perm m b ofs (ofs + n) Cur Readable
      then some (getN n.toNat ofs (Maps.PMap.get b m.mem_contents)) else none := by
  unfold loadbytes; rw [ite_rangePerm]

theorem valid_access_load :
    ∀ m chunk b ofs,
    valid_access m chunk b ofs Readable →
    ∃ v, load chunk m b ofs = some v := by
  intro m chunk b ofs h
  exact ⟨_, by rw [load_def, if_pos h]⟩

theorem load_valid_access :
    ∀ m chunk b ofs v,
    load chunk m b ofs = some v →
    valid_access m chunk b ofs Readable := by
  intro m chunk b ofs v h
  rw [load_def] at h
  split at h
  · assumption
  · cases h

theorem load_result :
    ∀ chunk m b ofs v,
    load chunk m b ofs = some v →
    v = decode_val chunk (getN (size_chunk_nat chunk) ofs (Maps.PMap.get b m.mem_contents)) := by
  intro chunk m b ofs v h
  rw [load_def] at h
  split at h
  · cases h; rfl
  · cases h

-- Rocq: Local Hint Resolve load_valid_access valid_access_load: mem.

theorem load_type :
    ∀ m chunk b ofs v,
    load chunk m b ofs = some v →
    Val.has_type v (AST.type_of_chunk chunk) := by
  intro m chunk b ofs v h
  rw [load_result _ _ _ _ _ h]
  apply decode_val_type

theorem load_xtype :
    ∀ m chunk b ofs v,
    load chunk m b ofs = some v →
    Val.has_rettype v (AST.xtype_of_chunk chunk) := by
  intro m chunk b ofs v h
  rw [load_result _ _ _ _ _ h]
  apply decode_val_xtype

theorem load_cast :
    ∀ m chunk b ofs v,
    load chunk m b ofs = some v →
    match chunk with
    | .Mbool => v = Values.Val.norm_bool v
    | .Mint8signed => v = Values.Val.sign_ext 8 v
    | .Mint8unsigned => v = Values.Val.zero_ext 8 v
    | .Mint16signed => v = Values.Val.sign_ext 16 v
    | .Mint16unsigned => v = Values.Val.zero_ext 16 v
    | _ => True := by
  intro m chunk b ofs v h
  rw [load_result _ _ _ _ _ h]
  exact decode_val_cast chunk _

theorem load_bool_int8_unsigned :
    ∀ m b ofs,
    load .Mbool m b ofs = Option.map Values.Val.norm_bool (load .Mint8unsigned m b ofs) := by
  intro m b ofs
  unfold load
  have hv : validAccess m .Mbool b ofs .Readable = validAccess m .Mint8unsigned b ofs .Readable := rfl
  rw [hv]
  split
  · simp only [Option.map_some]
    congr 1
    rw [show size_chunk_nat .Mbool = size_chunk_nat .Mint8unsigned from rfl]
    generalize getN _ _ _ = cl
    unfold decode_val
    cases proj_bytes cl <;> rfl
  · rfl

-- Lean: Rocq's `Int.sign_ext_zero_ext` at width 8 and 16 (private copies of the general lemma of
-- lib/Integers.lean; ADAPTATIONS §12).
private theorem sign_ext_zero_ext_8 (x : I32) :
    Wrd.sign_ext 8 (Wrd.zero_ext 8 x) = Wrd.sign_ext 8 x := by
  have := decode_encode_val_general (.Vint x) .Mint8unsigned .Mint8signed
  have h2 := decode_encode_val_general (.Vint (Wrd.zero_ext 8 x)) .Mint8unsigned .Mint8signed
  rw [encode_val_int8_zero_ext] at h2
  simp only [decode_encode_val] at this h2
  rw [this] at h2
  injection h2 with h2
  exact h2.symm

private theorem sign_ext_zero_ext_16 (x : I32) :
    Wrd.sign_ext 16 (Wrd.zero_ext 16 x) = Wrd.sign_ext 16 x := by
  have := decode_encode_val_general (.Vint x) .Mint16unsigned .Mint16signed
  have h2 := decode_encode_val_general (.Vint (Wrd.zero_ext 16 x)) .Mint16unsigned .Mint16signed
  rw [encode_val_int16_zero_ext] at h2
  simp only [decode_encode_val] at this h2
  rw [this] at h2
  injection h2 with h2
  exact h2.symm

theorem load_int8_signed_unsigned :
    ∀ m b ofs,
    load .Mint8signed m b ofs = Option.map (Values.Val.sign_ext 8) (load .Mint8unsigned m b ofs) := by
  intro m b ofs
  unfold load
  have hv : validAccess m .Mint8signed b ofs .Readable =
      validAccess m .Mint8unsigned b ofs .Readable := rfl
  rw [hv]
  split
  · simp only [Option.map_some]
    congr 1
    rw [show size_chunk_nat .Mint8signed = size_chunk_nat .Mint8unsigned from rfl]
    generalize getN _ _ _ = cl
    unfold decode_val
    cases proj_bytes cl
    · rfl
    · simp [Values.Val.sign_ext, sign_ext_zero_ext_8]
  · rfl

theorem load_int16_signed_unsigned :
    ∀ m b ofs,
    load .Mint16signed m b ofs = Option.map (Values.Val.sign_ext 16) (load .Mint16unsigned m b ofs) := by
  intro m b ofs
  unfold load
  have hv : validAccess m .Mint16signed b ofs .Readable =
      validAccess m .Mint16unsigned b ofs .Readable := rfl
  rw [hv]
  split
  · simp only [Option.map_some]
    congr 1
    rw [show size_chunk_nat .Mint16signed = size_chunk_nat .Mint16unsigned from rfl]
    generalize getN _ _ _ = cl
    unfold decode_val
    cases proj_bytes cl
    · rfl
    · simp [Values.Val.sign_ext, sign_ext_zero_ext_16]
  · rfl

/-! ## Properties related to `loadbytes` -/

theorem range_perm_loadbytes :
    ∀ m b ofs len,
    range_perm m b ofs (ofs + len) Cur Readable →
    ∃ bytes, loadbytes m b ofs len = some bytes := by
  intro m b ofs len h
  exact ⟨_, by rw [loadbytes_def, if_pos h]⟩

theorem loadbytes_range_perm :
    ∀ m b ofs len bytes,
    loadbytes m b ofs len = some bytes →
    range_perm m b ofs (ofs + len) Cur Readable := by
  intro m b ofs len bytes h
  rw [loadbytes_def] at h
  split at h
  · assumption
  · cases h

theorem loadbytes_load :
    ∀ chunk m b ofs bytes,
    loadbytes m b ofs (size_chunk chunk) = some bytes →
    (align_chunk chunk ∣ ofs) →
    load chunk m b ofs = some (decode_val chunk bytes) := by
  intro chunk m b ofs bytes h ha
  rw [loadbytes_def] at h
  split at h
  · rename_i hr
    cases h
    rw [load_def, if_pos ⟨hr, ha⟩]
    rfl
  · cases h

theorem load_loadbytes :
    ∀ chunk m b ofs v,
    load chunk m b ofs = some v →
    ∃ bytes, loadbytes m b ofs (size_chunk chunk) = some bytes
             ∧ v = decode_val chunk bytes := by
  intro chunk m b ofs v h
  have hva := load_valid_access _ _ _ _ _ h
  refine ⟨getN (size_chunk_nat chunk) ofs (Maps.PMap.get b m.mem_contents), ?_, load_result _ _ _ _ _ h⟩
  rw [loadbytes_def, if_pos hva.1]
  rfl

theorem getN_length :
    ∀ c n p, (getN n p c).length = n := by
  intro c n
  induction n with
  | zero => intro p; rfl
  | succ n ih => intro p; simp [getN, ih]

theorem loadbytes_length :
    ∀ m b ofs n bytes,
    loadbytes m b ofs n = some bytes →
    bytes.length = n.toNat := by
  intro m b ofs n bytes h
  rw [loadbytes_def] at h
  split at h
  · cases h; apply getN_length
  · cases h

theorem loadbytes_empty :
    ∀ m b ofs n,
    n ≤ 0 → loadbytes m b ofs n = some [] := by
  intro m b ofs n hn
  rw [loadbytes_def, if_pos, show n.toNat = 0 by omega]
  · rfl
  · intro x hx; omega

theorem getN_concat :
    ∀ c n1 n2 p,
    getN (n1 + n2) p c = getN n1 p c ++ getN n2 (p + (n1 : Int)) c := by
  intro c n1
  induction n1 with
  | zero => intro n2 p; simp [getN]
  | succ n1 ih =>
      intro n2 p
      rw [show n1 + 1 + n2 = (n1 + n2) + 1 by omega]
      simp only [getN, ih, List.cons_append]
      rw [show p + 1 + (n1 : Int) = p + ((n1 + 1 : Nat) : Int) by omega]

theorem loadbytes_concat :
    ∀ m b ofs n1 n2 bytes1 bytes2,
    loadbytes m b ofs n1 = some bytes1 →
    loadbytes m b (ofs + n1) n2 = some bytes2 →
    n1 ≥ 0 → n2 ≥ 0 →
    loadbytes m b ofs (n1 + n2) = some (bytes1 ++ bytes2) := by
  intro m b ofs n1 n2 bytes1 bytes2 h1 h2 hn1 hn2
  rw [loadbytes_def] at h1 h2 ⊢
  split at h1
  · rename_i r1
    split at h2
    · rename_i r2
      cases h1; cases h2
      rw [if_pos]
      · rw [show (n1 + n2).toNat = n1.toNat + n2.toNat by omega, getN_concat,
          show ofs + (n1.toNat : Int) = ofs + n1 by omega]
      · intro ofs0 h
        by_cases hlt : ofs0 < ofs + n1
        · exact r1 ofs0 ⟨h.1, hlt⟩
        · exact r2 ofs0 ⟨by omega, by omega⟩
    · cases h2
  · cases h1

theorem loadbytes_split :
    ∀ m b ofs n1 n2 bytes,
    loadbytes m b ofs (n1 + n2) = some bytes →
    n1 ≥ 0 → n2 ≥ 0 →
    ∃ bytes1, ∃ bytes2,
       loadbytes m b ofs n1 = some bytes1
    ∧ loadbytes m b (ofs + n1) n2 = some bytes2
    ∧ bytes = bytes1 ++ bytes2 := by
  intro m b ofs n1 n2 bytes h hn1 hn2
  rw [loadbytes_def] at h
  split at h
  · rename_i r
    cases h
    rw [show (n1 + n2).toNat = n1.toNat + n2.toNat by omega, getN_concat,
      show ofs + (n1.toNat : Int) = ofs + n1 by omega]
    refine ⟨_, _, ?_, ?_, rfl⟩
    · rw [loadbytes_def, if_pos]; intro x hx; exact r x ⟨hx.1, by omega⟩
    · rw [loadbytes_def, if_pos]; intro x hx; exact r x ⟨by omega, by omega⟩
  · cases h

theorem load_rep :
    ∀ ch m1 m2 b ofs v1 v2,
    (∀ z, 0 ≤ z ∧ z < size_chunk ch →
      Maps.ZMap.get (ofs + z) (Maps.PMap.get b m1.mem_contents) =
        Maps.ZMap.get (ofs + z) (Maps.PMap.get b m2.mem_contents)) →
    load ch m1 b ofs = some v1 →
    load ch m2 b ofs = some v2 →
    v1 = v2 := by
  intro ch m1 m2 b ofs v1 v2 h h1 h2
  rw [load_result _ _ _ _ _ h1, load_result _ _ _ _ _ h2]
  congr 1
  apply getN_exten
  intro i hi
  have := h (i - ofs) ⟨by omega, by rw [size_chunk_conv]; omega⟩
  -- Lean: `ofs + (i - ofs)` is typed `ZIndexed.t` (from `ZMap.get`), unfolded for `omega`.
  rwa [show ofs + (i - ofs) = i by simp only [Maps.ZIndexed.t]; omega] at this

theorem load_int64_split :
    ∀ m b ofs v,
    load .Mint64 m b ofs = some v → Archi.ptr64 = false →
    ∃ v1 v2,
       load .Mint32 m b ofs = some (if Archi.big_endian then v1 else v2)
    ∧ load .Mint32 m b (ofs + 4) = some (if Archi.big_endian then v2 else v1)
    ∧ Val.lessdef v (Values.Val.longofwords v1 v2) := by
  intro m b ofs v _ h
  -- Lean: vacuous on x86-64 (`Archi.ptr64 = true`); Rocq proves it for the 32-bit targets.
  exact absurd h (by decide)

theorem addressing_int64_split :
    ∀ i,
    Archi.ptr64 = false →
    (8 ∣ Ptrofs.unsigned i) →
    Ptrofs.unsigned (Ptrofs.add i (Ptrofs.of_int (Wrd.repr 32 4))) = Ptrofs.unsigned i + 4 := by
  intro i h
  -- Lean: vacuous on x86-64 (`Archi.ptr64 = true`).
  exact absurd h (by decide)

theorem loadv_int64_split :
    ∀ m a v,
    loadv .Mint64 m a = some v → Archi.ptr64 = false →
    ∃ v1 v2,
       loadv .Mint32 m a = some (if Archi.big_endian then v1 else v2)
    ∧ loadv .Mint32 m (Values.Val.add a (.Vint (Wrd.repr 32 4))) = some (if Archi.big_endian then v2 else v1)
    ∧ Val.lessdef v (Values.Val.longofwords v1 v2) := by
  intro m a v _ h
  -- Lean: vacuous on x86-64 (`Archi.ptr64 = true`).
  exact absurd h (by decide)

/-! ## Properties related to `store` -/

def valid_access_store :
    ∀ m1 chunk b ofs v,
    valid_access m1 chunk b ofs Writable →
    { m2 : mem // store chunk m1 b ofs v = some m2 } := by
  intro m1 chunk b ofs v h
  exact ⟨_, by unfold store; rw [ite_validAccess, if_pos h]⟩

-- Rocq: Local Hint Resolve valid_access_store: mem.

section STORE

-- Lean: the variables determined by the section hypothesis are implicit (CONVENTIONS P8).
variable {chunk : AST.memory_chunk}
variable {m1 : mem}
variable {b : Values.block}
variable {ofs : Int}
variable {v : Values.val}
variable {m2 : mem}
variable (STORE : store chunk m1 b ofs v = some m2)
include STORE

theorem store_access : mem_access m2 = mem_access m1 := by
  unfold store at STORE
  split at STORE
  · cases STORE; rfl
  · cases STORE

theorem store_mem_contents :
    mem_contents m2 =
      Maps.PMap.set b (setN (encode_val chunk v) ofs (Maps.PMap.get b m1.mem_contents)) m1.mem_contents := by
  unfold store at STORE
  split at STORE
  · cases STORE; rfl
  · cases STORE

theorem perm_store_1 :
    ∀ b' ofs' k p, perm m1 b' ofs' k p → perm m2 b' ofs' k p := by
  intro b' ofs' k p h
  unfold perm at *; rw [store_access STORE]; exact h

theorem perm_store_2 :
    ∀ b' ofs' k p, perm m2 b' ofs' k p → perm m1 b' ofs' k p := by
  intro b' ofs' k p h
  unfold perm at *; rw [store_access STORE] at h; exact h

-- Rocq: Local Hint Resolve perm_store_1 perm_store_2: mem.

theorem nextblock_store :
    nextblock m2 = nextblock m1 := by
  unfold store at STORE
  split at STORE
  · cases STORE; rfl
  · cases STORE

theorem store_valid_block_1 :
    ∀ b', valid_block m1 b' → valid_block m2 b' := by
  unfold valid_block; intro b' h; rw [nextblock_store STORE]; exact h

theorem store_valid_block_2 :
    ∀ b', valid_block m2 b' → valid_block m1 b' := by
  unfold valid_block; intro b' h; rw [nextblock_store STORE] at h; exact h

-- Rocq: Local Hint Resolve store_valid_block_1 store_valid_block_2: mem.

theorem store_valid_access_1 :
    ∀ chunk' b' ofs' p,
    valid_access m1 chunk' b' ofs' p → valid_access m2 chunk' b' ofs' p := by
  intro chunk' b' ofs' p h
  exact ⟨fun x hx => perm_store_1 STORE _ _ _ _ (h.1 x hx), h.2⟩

theorem store_valid_access_2 :
    ∀ chunk' b' ofs' p,
    valid_access m2 chunk' b' ofs' p → valid_access m1 chunk' b' ofs' p := by
  intro chunk' b' ofs' p h
  exact ⟨fun x hx => perm_store_2 STORE _ _ _ _ (h.1 x hx), h.2⟩

theorem store_valid_access_3 :
    valid_access m1 chunk b ofs Writable := by
  unfold store at STORE
  rw [ite_validAccess] at STORE
  split at STORE
  · assumption
  · cases STORE

-- Rocq: Local Hint Resolve store_valid_access_1 store_valid_access_2 store_valid_access_3: mem.

-- Lean: the stored block is a `positive` (it carries a permission, `perm_block_pos`).
private theorem store_block_pos : 1 ≤ b :=
  perm_block_pos _ _ _ _ _
    (valid_access_perm _ _ _ _ Cur _ (store_valid_access_3 STORE))

theorem load_store_similar :
    ∀ chunk',
    size_chunk chunk' = size_chunk chunk →
    align_chunk chunk' ≤ align_chunk chunk →
    ∃ v', load chunk' m2 b ofs = some v' ∧ decode_encode_val v chunk chunk' v' := by
  intro chunk' h1 h2
  have va : valid_access m2 chunk' b ofs Readable :=
    valid_access_compat _ _ _ _ _ _ h1.symm h2
      (store_valid_access_1 STORE _ _ _ _
        (valid_access_implies _ _ _ _ _ _ (store_valid_access_3 STORE) perm_W_R))
  obtain ⟨v', LOAD⟩ := valid_access_load _ _ _ _ va
  refine ⟨v', LOAD, ?_⟩
  rw [load_result _ _ _ _ _ LOAD, store_mem_contents STORE,
    Maps.PMap.gss _ (store_block_pos STORE)]
  have hl : size_chunk_nat chunk' = (encode_val chunk v).length := by
    rw [encode_val_length]
    have := size_chunk_conv chunk; have := size_chunk_conv chunk'; omega
  rw [hl, getN_setN_same]
  apply decode_encode_val_general

theorem load_store_similar_2 :
    ∀ chunk',
    size_chunk chunk' = size_chunk chunk →
    align_chunk chunk' ≤ align_chunk chunk →
    AST.type_of_chunk chunk' = AST.type_of_chunk chunk →
    load chunk' m2 b ofs = some (Values.Val.load_result chunk' v) := by
  intro chunk' h1 h2 h3
  obtain ⟨v', A, B⟩ := load_store_similar STORE chunk' h1 h2
  rw [A]
  congr 1
  exact decode_encode_val_similar v chunk chunk' v' h3.symm h1.symm B

theorem load_store_same :
    load chunk m2 b ofs = some (Values.Val.load_result chunk v) :=
  load_store_similar_2 STORE chunk rfl (Int.le_refl _) rfl

theorem load_store_other :
    ∀ chunk' b' ofs',
    b' ≠ b
    ∨ ofs' + size_chunk chunk' ≤ ofs
    ∨ ofs + size_chunk chunk ≤ ofs' →
    load chunk' m2 b' ofs' = load chunk' m1 b' ofs' := by
  intro chunk' b' ofs' h
  rw [load_def, load_def]
  by_cases hv : valid_access m1 chunk' b' ofs' Readable
  · rw [if_pos (store_valid_access_1 STORE _ _ _ _ hv), if_pos hv,
      store_mem_contents STORE, pmap_gsspec]
    split
    · rename_i hh
      obtain ⟨rfl, _⟩ := hh
      rw [getN_setN_outside]
      rw [encode_val_length]
      have := size_chunk_conv chunk; have := size_chunk_conv chunk'
      rcases h with h | h | h
      · exact absurd rfl h
      · omega
      · omega
    · rfl
  · rw [if_neg (fun h' => hv (store_valid_access_2 STORE _ _ _ _ h')), if_neg hv]

theorem loadbytes_store_same :
    loadbytes m2 b ofs (size_chunk chunk) = some (encode_val chunk v) := by
  have va : valid_access m2 chunk b ofs Readable :=
    store_valid_access_1 STORE _ _ _ _
      (valid_access_implies _ _ _ _ _ _ (store_valid_access_3 STORE) perm_W_R)
  rw [loadbytes_def, if_pos va.1, store_mem_contents STORE,
    Maps.PMap.gss _ (store_block_pos STORE)]
  rw [show (size_chunk chunk).toNat = (encode_val chunk v).length by
    rw [encode_val_length]; rfl, getN_setN_same]

theorem loadbytes_store_other :
    ∀ b' ofs' n,
    b' ≠ b
    ∨ n ≤ 0
    ∨ ofs' + n ≤ ofs
    ∨ ofs + size_chunk chunk ≤ ofs' →
    loadbytes m2 b' ofs' n = loadbytes m1 b' ofs' n := by
  intro b' ofs' n h
  rw [loadbytes_def, loadbytes_def]
  by_cases hr : range_perm m1 b' ofs' (ofs' + n) Cur Readable
  · have hr2 : range_perm m2 b' ofs' (ofs' + n) Cur Readable :=
      fun x hx => perm_store_1 STORE _ _ _ _ (hr x hx)
    rw [if_pos hr2, if_pos hr,
      store_mem_contents STORE, pmap_gsspec]
    split
    · rename_i hh
      obtain ⟨rfl, _⟩ := hh
      congr 1
      by_cases hn : n ≤ 0
      · rw [show n.toNat = 0 by omega]; rfl
      · apply getN_setN_outside
        have := encode_val_length chunk v; have := size_chunk_conv chunk
        rcases h with h | h | h | h
        · exact absurd rfl h
        · omega
        · omega
        · omega
    · rfl
  · rw [if_neg (fun h' => hr (fun x hx => perm_store_2 STORE _ _ _ _ (h' x hx))),
      if_neg hr]

omit STORE in
theorem setN_in :
    ∀ vl p q c,
    p ≤ q ∧ q < p + (vl.length : Int) →
    Maps.ZMap.get q (setN vl p c) ∈ vl := by
  intro vl
  induction vl with
  | nil => intro p q c h; simp at h; omega
  | cons a vl ih =>
      intro p q c h
      simp only [List.length_cons] at h
      simp only [setN]
      by_cases hpq : p = q
      · subst hpq
        rw [setN_outside _ _ _ _ (Or.inl (by omega)), Maps.ZMap.gss]
        simp
      · exact List.mem_cons_of_mem _ (ih _ _ _ ⟨by omega, by omega⟩)

omit STORE in
theorem getN_in :
    ∀ c q (n : Nat) p,
    p ≤ q ∧ q < p + (n : Int) →
    Maps.ZMap.get q c ∈ getN n p c := by
  intro c q n
  induction n with
  | zero => intro p h; omega
  | succ n ih =>
      intro p h
      simp only [getN]
      by_cases hpq : p = q
      · subst hpq; simp
      · exact List.mem_cons_of_mem _ (ih _ ⟨by omega, by omega⟩)

end STORE

-- Rocq: Local Hint Resolve perm_store_1 perm_store_2: mem.

-- Rocq: Local Hint Resolve store_valid_block_1 store_valid_block_2: mem.

-- Rocq: Local Hint Resolve store_valid_access_1 store_valid_access_2 store_valid_access_3: mem.

theorem load_store_overlap :
    ∀ chunk m1 b ofs v m2 chunk' ofs' v',
    store chunk m1 b ofs v = some m2 →
    load chunk' m2 b ofs' = some v' →
    ofs' + size_chunk chunk' > ofs →
    ofs + size_chunk chunk > ofs' →
    ∃ mv1 mvl mv1' mvl',
        shape_encoding chunk v (mv1 :: mvl)
    ∧  shape_decoding chunk' (mv1' :: mvl') v'
    ∧  (   (ofs' = ofs ∧ mv1' = mv1)
        ∨ (ofs' > ofs ∧ mv1' ∈ mvl)
        ∨ (ofs' < ofs ∧ mv1 ∈ mvl')) := by
  intro chunk m1 b ofs v m2 chunk' ofs' v' ST LD h1 h2
  have V' := load_result _ _ _ _ _ LD
  rw [store_mem_contents ST, Maps.PMap.gss _ (store_block_pos ST)] at V'
  obtain ⟨sz, SIZE⟩ := size_chunk_nat_pos chunk
  obtain ⟨sz', SIZE'⟩ := size_chunk_nat_pos chunk'
  have LEN := encode_val_length chunk v
  have SH := encode_val_shape chunk v
  have C := size_chunk_conv chunk
  have C' := size_chunk_conv chunk'
  generalize Maps.PMap.get b m1.mem_contents = c at V'
  generalize encode_val chunk v = l at V' LEN SH
  cases l with
  | nil => simp at LEN; omega
  | cons mv1 mvl =>
    refine ⟨mv1, mvl, Maps.ZMap.get ofs' (setN (mv1 :: mvl) ofs c),
      getN sz' (ofs' + 1) (setN (mv1 :: mvl) ofs c), SH, ?_, ?_⟩
    · rw [V', SIZE']; exact decode_val_shape _ _ _
    · simp only [List.length_cons] at LEN
      by_cases heq : ofs' = ofs
      · subst heq; left; refine ⟨rfl, ?_⟩
        simp only [setN]
        rw [setN_outside _ _ _ _ (Or.inl (by omega)), Maps.ZMap.gss]
      · right
        by_cases hlt : ofs < ofs'
        -- If ofs < ofs':  the load reads (at ofs') a continuation byte from the write.
        --      ofs   ofs'   ofs+|chunk|
        --       [-------------------]       write
        --            [-------------------]  read
        · left; refine ⟨hlt, ?_⟩
          simp only [setN]
          apply setN_in
          omega
        -- If ofs > ofs':  the load reads (at ofs) the first byte from the write.
        --      ofs'   ofs   ofs'+|chunk'|
        --              [-------------------]  write
        --        [----------------]           read
        · right; refine ⟨by omega, ?_⟩
          have E : Maps.ZMap.get ofs (setN (mv1 :: mvl) ofs c) = mv1 := by
            simp only [setN]
            rw [setN_outside _ _ _ _ (Or.inl (by omega)), Maps.ZMap.gss]
          have H := getN_in (setN (mv1 :: mvl) ofs c) ofs sz' (ofs' + 1) ⟨by omega, by omega⟩
          rwa [E] at H

def compat_pointer_chunks (chunk1 chunk2 : AST.memory_chunk) : Prop :=
  match chunk1, chunk2 with
  | .Mint32, .Mint32 | .Mint32, .Many32 | .Many32, .Mint32 | .Many32, .Many32 => True
  | .Mint64, .Mint64 | .Mint64, .Many64 | .Many64, .Mint64 | .Many64, .Many64 => True
  | _, _ => False

theorem compat_pointer_chunks_true :
    ∀ chunk1 chunk2,
    (chunk1 = .Mint32 ∨ chunk1 = .Many32 ∨ chunk1 = .Mint64 ∨ chunk1 = .Many64) →
    (chunk2 = .Mint32 ∨ chunk2 = .Many32 ∨ chunk2 = .Mint64 ∨ chunk2 = .Many64) →
    quantity_chunk chunk1 = quantity_chunk chunk2 →
    compat_pointer_chunks chunk1 chunk2 := by
  intro chunk1 chunk2 h1 h2 h3
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    first | trivial | (simp [quantity_chunk] at h3)

theorem load_pointer_store :
    ∀ chunk m1 b ofs v m2 chunk' b' ofs' v_b v_o,
    store chunk m1 b ofs v = some m2 →
    load chunk' m2 b' ofs' = some (.Vptr v_b v_o) →
    (v = .Vptr v_b v_o ∧ compat_pointer_chunks chunk chunk' ∧ b' = b ∧ ofs' = ofs)
    ∨ (b' ≠ b ∨ ofs' + size_chunk chunk' ≤ ofs ∨ ofs + size_chunk chunk ≤ ofs') := by
  intro chunk m1 b ofs v m2 chunk' b' ofs' v_b v_o ST LD
  by_cases hb : b' = b
  case neg => exact Or.inr (Or.inl hb)
  subst hb
  by_cases c1 : ofs' + size_chunk chunk' ≤ ofs
  · exact Or.inr (Or.inr (Or.inl c1))
  by_cases c2 : ofs + size_chunk chunk ≤ ofs'
  · exact Or.inr (Or.inr (Or.inr c2))
  obtain ⟨mv1, mvl, mv1', mvl', ENC, DEC, CASES⟩ :=
    load_store_overlap _ _ _ _ _ _ _ _ _ ST LD (by omega) (by omega)
  generalize hw : Values.val.Vptr v_b v_o = w at DEC
  cases DEC with
  | shape_decoding_f v0 q i mvl0 hc hq hi hmv =>
    rcases CASES with ⟨A, B⟩ | ⟨A, B⟩ | ⟨A, B⟩
    · -- Same offset
      subst A B
      cases ENC with
      | shape_encoding_f q' i' mvl' hc' hq' hi' hmv' =>
        left
        refine ⟨?_, compat_pointer_chunks_true _ _ hc' hc (hq' ▸ hq), rfl, rfl⟩
        revert hw
        rcases hc with rfl | rfl | rfl | rfl <;> cases v <;> simp [Values.Val.load_result, Archi.ptr64]
    · -- ofs' > ofs
      cases ENC with
      | shape_encoding_f q' i' mvl' hc' hq' hi' hmv' =>
        obtain ⟨j, P, Q⟩ := hmv' _ B
        cases P; exact absurd hi Q
      | shape_encoding_b b0 mvl' hv hb =>
        obtain ⟨n, P⟩ := hb _ B; cases P
      | shape_encoding_u mvl' hu =>
        cases hu _ B
    · -- ofs' < ofs
      obtain ⟨j, P, Q⟩ := hmv _ B
      subst P
      cases ENC with
      | shape_encoding_f q' i' mvl' hc' hq' hi' hmv' => exact absurd hi' Q
  | shape_decoding_b b0 mvl0 v0 hv hb =>
    subst hw; exact False.elim hv
  | shape_decoding_u mvl0 =>
    cases hw

theorem load_store_pointer_overlap :
    ∀ chunk m1 b ofs v_b v_o m2 chunk' ofs' v,
    store chunk m1 b ofs (.Vptr v_b v_o) = some m2 →
    load chunk' m2 b ofs' = some v →
    ofs' ≠ ofs →
    ofs' + size_chunk chunk' > ofs →
    ofs + size_chunk chunk > ofs' →
    v = .Vundef := by
  intro chunk m1 b ofs v_b v_o m2 chunk' ofs' v ST LD h0 h1 h2
  obtain ⟨mv1, mvl, mv1', mvl', ENC, DEC, CASES⟩ :=
    load_store_overlap _ _ _ _ _ _ _ _ _ ST LD h1 h2
  rcases CASES with ⟨A, B⟩ | ⟨A, B⟩ | ⟨A, B⟩
  · exact absurd A h0
  · cases ENC with
    | shape_encoding_f q i mvl0 hc hq hi hmv =>
      obtain ⟨j, P, Q⟩ := hmv _ B
      subst P
      cases DEC with
      | shape_decoding_f v0 q' i' mvl' hc' hq' hi' hmv' => exact absurd hi' Q
      | shape_decoding_u mvl' => rfl
    | shape_encoding_b b0 mvl0 hv hb => exact False.elim hv
    | shape_encoding_u mvl0 hu =>
      rw [hu _ B] at DEC
      cases DEC with
      | shape_decoding_u mvl' => rfl
  · cases DEC with
    | shape_decoding_f v0 q i mvl0 hc hq hi hmv =>
      obtain ⟨j, P, Q⟩ := hmv _ B
      subst P
      cases ENC with
      | shape_encoding_f q' i' mvl' hc' hq' hi' hmv' => exact absurd hi' Q
    | shape_decoding_b b0 mvl0 v0 hv hb =>
      obtain ⟨n, P⟩ := hb _ B
      subst P
      cases ENC with
      | shape_encoding_b b1 mvl' hv' hb' => exact False.elim hv'
    | shape_decoding_u mvl0 => rfl

theorem load_store_pointer_mismatch :
    ∀ chunk m1 b ofs v_b v_o m2 chunk' v,
    store chunk m1 b ofs (.Vptr v_b v_o) = some m2 →
    load chunk' m2 b ofs = some v →
    ¬ compat_pointer_chunks chunk chunk' →
    v = .Vundef := by
  intro chunk m1 b ofs v_b v_o m2 chunk' v ST LD hn
  obtain ⟨mv1, mvl, mv1', mvl', ENC, DEC, CASES⟩ :=
    load_store_overlap _ _ _ _ _ _ _ _ _ ST LD
      (by have := size_chunk_pos chunk'; omega) (by have := size_chunk_pos chunk; omega)
  rcases CASES with ⟨A, B⟩ | ⟨A, B⟩ | ⟨A, B⟩
  · subst B
    cases ENC with
    | shape_encoding_f q i mvl0 hc hq hi hmv =>
      cases DEC with
      | shape_decoding_f v0 q' i' mvl' hc' hq' hi' hmv' =>
        exact absurd (compat_pointer_chunks_true _ _ hc hc' (hq ▸ hq')) hn
      | shape_decoding_u mvl' => rfl
    | shape_encoding_b b0 mvl0 hv hb => exact False.elim hv
    | shape_encoding_u mvl0 hu =>
      cases DEC with
      | shape_decoding_u mvl' => rfl
  · omega
  · omega

theorem store_similar_chunks :
    ∀ chunk1 chunk2 v1 v2 m b ofs,
    encode_val chunk1 v1 = encode_val chunk2 v2 →
    align_chunk chunk1 = align_chunk chunk2 →
    store chunk1 m b ofs v1 = store chunk2 m b ofs v2 := by
  intro chunk1 chunk2 v1 v2 m b ofs h ha
  have hs : size_chunk chunk1 = size_chunk chunk2 := by
    rw [size_chunk_conv, size_chunk_conv, ← encode_val_length chunk1 v1,
      ← encode_val_length chunk2 v2, h]
  have hv : validAccess m chunk1 b ofs .Writable = validAccess m chunk2 b ofs .Writable := by
    simp only [validAccess, hs, ha]
  unfold store
  rw [hv]
  split
  · congr 1
    exact mkmem_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [h]) rfl rfl
  · rfl

theorem store_bool_unsigned_8 :
    ∀ m b ofs v,
    store .Mbool m b ofs v = store .Mint8unsigned m b ofs v := by
  intro m b ofs v
  exact store_similar_chunks _ _ _ _ _ _ _ (by cases v <;> rfl) rfl

theorem store_signed_unsigned_8 :
    ∀ m b ofs v,
    store .Mint8signed m b ofs v = store .Mint8unsigned m b ofs v := by
  intro m b ofs v
  exact store_similar_chunks _ _ _ _ _ _ _ (encode_val_int8_signed_unsigned v) rfl

theorem store_signed_unsigned_16 :
    ∀ m b ofs v,
    store .Mint16signed m b ofs v = store .Mint16unsigned m b ofs v := by
  intro m b ofs v
  exact store_similar_chunks _ _ _ _ _ _ _ (encode_val_int16_signed_unsigned v) rfl

theorem store_int8_zero_ext :
    ∀ m b ofs n,
    store .Mint8unsigned m b ofs (.Vint (Wrd.zero_ext 8 n)) =
    store .Mint8unsigned m b ofs (.Vint n) := by
  intro m b ofs n
  exact store_similar_chunks _ _ _ _ _ _ _ (encode_val_int8_zero_ext n) rfl

theorem store_int8_sign_ext :
    ∀ m b ofs n,
    store .Mint8signed m b ofs (.Vint (Wrd.sign_ext 8 n)) =
    store .Mint8signed m b ofs (.Vint n) := by
  intro m b ofs n
  exact store_similar_chunks _ _ _ _ _ _ _ (encode_val_int8_sign_ext n) rfl

theorem store_int16_zero_ext :
    ∀ m b ofs n,
    store .Mint16unsigned m b ofs (.Vint (Wrd.zero_ext 16 n)) =
    store .Mint16unsigned m b ofs (.Vint n) := by
  intro m b ofs n
  exact store_similar_chunks _ _ _ _ _ _ _ (encode_val_int16_zero_ext n) rfl

theorem store_int16_sign_ext :
    ∀ m b ofs n,
    store .Mint16signed m b ofs (.Vint (Wrd.sign_ext 16 n)) =
    store .Mint16signed m b ofs (.Vint n) := by
  intro m b ofs n
  exact store_similar_chunks _ _ _ _ _ _ _ (encode_val_int16_sign_ext n) rfl

/-
Theorem store_float64al32:
  forall m b ofs v m',
  store Mfloat64 m b ofs v = Some m' -> store Mfloat64al32 m b ofs v = Some m'.
Proof.
  unfold store; intros.
  destruct (valid_access_dec m Mfloat64 b ofs Writable); try discriminate.
  destruct (valid_access_dec m Mfloat64al32 b ofs Writable).
  rewrite <- H. f_equal. apply mkmem_ext; auto.
  elim n. apply valid_access_compat with Mfloat64; auto. simpl; lia.
Qed.

Theorem storev_float64al32:
  forall m a v m',
  storev Mfloat64 m a v = Some m' -> storev Mfloat64al32 m a v = Some m'.
Proof.
  unfold storev; intros. destruct a; auto. apply store_float64al32; auto.
Qed.
-/

/-! ## Properties related to `storebytes`. -/

def range_perm_storebytes :
    ∀ m1 b ofs bytes,
    range_perm m1 b ofs (ofs + (bytes.length : Int)) Cur Writable →
    { m2 : mem // storebytes m1 b ofs bytes = some m2 } := by
  intro m1 b ofs bytes h
  exact ⟨_, by unfold storebytes; rw [ite_rangePerm, if_pos h]⟩

theorem storebytes_store :
    ∀ m1 b ofs chunk v m2,
    storebytes m1 b ofs (encode_val chunk v) = some m2 →
    (align_chunk chunk ∣ ofs) →
    store chunk m1 b ofs v = some m2 := by
  intro m1 b ofs chunk v m2 h ha
  unfold storebytes at h
  rw [ite_rangePerm] at h
  split at h
  · rename_i hr
    cases h
    rw [encode_val_length, ← size_chunk_conv] at hr
    unfold store
    rw [ite_validAccess, if_pos ⟨hr, ha⟩]
  · cases h

theorem store_storebytes :
    ∀ m1 b ofs chunk v m2,
    store chunk m1 b ofs v = some m2 →
    storebytes m1 b ofs (encode_val chunk v) = some m2 := by
  intro m1 b ofs chunk v m2 h
  unfold store at h
  rw [ite_validAccess] at h
  split at h
  · rename_i hv
    cases h
    have hr : range_perm m1 b ofs (ofs + ((encode_val chunk v).length : Int)) Cur Writable := by
      rw [encode_val_length, ← size_chunk_conv]; exact hv.1
    unfold storebytes
    rw [ite_rangePerm, if_pos hr]
  · cases h

section STOREBYTES

-- Lean: the variables determined by the section hypothesis are implicit (CONVENTIONS P8).
variable {m1 : mem}
variable {b : Values.block}
variable {ofs : Int}
variable {bytes : List memval}
variable {m2 : mem}
variable (STORE : storebytes m1 b ofs bytes = some m2)
include STORE

theorem storebytes_access : mem_access m2 = mem_access m1 := by
  unfold storebytes at STORE
  split at STORE
  · cases STORE; rfl
  · cases STORE

theorem storebytes_mem_contents :
    mem_contents m2 = Maps.PMap.set b (setN bytes ofs (Maps.PMap.get b m1.mem_contents)) m1.mem_contents := by
  unfold storebytes at STORE
  split at STORE
  · cases STORE; rfl
  · cases STORE

theorem perm_storebytes_1 :
    ∀ b' ofs' k p, perm m1 b' ofs' k p → perm m2 b' ofs' k p := by
  intro b' ofs' k p h
  unfold perm at *; rw [storebytes_access STORE]; exact h

theorem perm_storebytes_2 :
    ∀ b' ofs' k p, perm m2 b' ofs' k p → perm m1 b' ofs' k p := by
  intro b' ofs' k p h
  unfold perm at *; rw [storebytes_access STORE] at h; exact h

-- Rocq: Local Hint Resolve perm_storebytes_1 perm_storebytes_2: mem.

theorem storebytes_valid_access_1 :
    ∀ chunk' b' ofs' p,
    valid_access m1 chunk' b' ofs' p → valid_access m2 chunk' b' ofs' p := by
  intro chunk' b' ofs' p h
  exact ⟨fun x hx => perm_storebytes_1 STORE _ _ _ _ (h.1 x hx), h.2⟩

theorem storebytes_valid_access_2 :
    ∀ chunk' b' ofs' p,
    valid_access m2 chunk' b' ofs' p → valid_access m1 chunk' b' ofs' p := by
  intro chunk' b' ofs' p h
  exact ⟨fun x hx => perm_storebytes_2 STORE _ _ _ _ (h.1 x hx), h.2⟩

-- Rocq: Local Hint Resolve storebytes_valid_access_1 storebytes_valid_access_2: mem.

theorem nextblock_storebytes :
    nextblock m2 = nextblock m1 := by
  unfold storebytes at STORE
  split at STORE
  · cases STORE; rfl
  · cases STORE

theorem storebytes_valid_block_1 :
    ∀ b', valid_block m1 b' → valid_block m2 b' := by
  unfold valid_block; intro b' h; rw [nextblock_storebytes STORE]; exact h

theorem storebytes_valid_block_2 :
    ∀ b', valid_block m2 b' → valid_block m1 b' := by
  unfold valid_block; intro b' h; rw [nextblock_storebytes STORE] at h; exact h

-- Rocq: Local Hint Resolve storebytes_valid_block_1 storebytes_valid_block_2: mem.

theorem storebytes_range_perm :
    range_perm m1 b ofs (ofs + (bytes.length : Int)) Cur Writable := by
  unfold storebytes at STORE
  rw [ite_rangePerm] at STORE
  split at STORE
  · assumption
  · cases STORE

theorem loadbytes_storebytes_same :
    loadbytes m2 b ofs (bytes.length : Int) = some bytes := by
  have hr := storebytes_range_perm STORE
  have hr2 : range_perm m2 b ofs (ofs + (bytes.length : Int)) Cur Readable :=
    fun x hx => perm_storebytes_1 STORE _ _ _ _
      (perm_implies _ _ _ _ _ _ (hr x hx) perm_W_R)
  rw [loadbytes_def, if_pos hr2, storebytes_mem_contents STORE]
  by_cases hb : 1 ≤ b
  · rw [Maps.PMap.gss _ hb, Int.toNat_natCast, getN_setN_same]
  · -- Lean: `b = 0` (not a `positive`) is possible only for an empty `bytes`.
    cases bytes with
    | nil => rfl
    | cons a l =>
        exact absurd (perm_block_pos _ _ _ _ _ (hr ofs ⟨Int.le_refl _, by simp; omega⟩)) hb

theorem loadbytes_storebytes_disjoint :
    ∀ b' ofs' len,
    len ≥ 0 →
    b' ≠ b ∨ Intv.disjoint (ofs', ofs' + len) (ofs, ofs + (bytes.length : Int)) →
    loadbytes m2 b' ofs' len = loadbytes m1 b' ofs' len := by
  intro b' ofs' len hlen h
  rw [loadbytes_def, loadbytes_def]
  by_cases hr : range_perm m1 b' ofs' (ofs' + len) Cur Readable
  · have hr2 : range_perm m2 b' ofs' (ofs' + len) Cur Readable :=
      fun x hx => perm_storebytes_1 STORE _ _ _ _ (hr x hx)
    rw [if_pos hr2, if_pos hr, storebytes_mem_contents STORE, pmap_gsspec]
    split
    · rename_i hh
      obtain ⟨rfl, _⟩ := hh
      congr 1
      apply getN_setN_disjoint
      rw [Int.toNat_of_nonneg hlen]
      rcases h with h | h
      · exact absurd rfl h
      · exact h
    · rfl
  · rw [if_neg (fun h' => hr (fun x hx => perm_storebytes_2 STORE _ _ _ _ (h' x hx))),
      if_neg hr]

theorem loadbytes_storebytes_other :
    ∀ b' ofs' len,
    len ≥ 0 →
    b' ≠ b
    ∨ ofs' + len ≤ ofs
    ∨ ofs + (bytes.length : Int) ≤ ofs' →
    loadbytes m2 b' ofs' len = loadbytes m1 b' ofs' len := by
  intro b' ofs' len hlen h
  apply loadbytes_storebytes_disjoint STORE _ _ _ hlen
  rcases h with h | h
  · exact Or.inl h
  · right
    apply Intv.disjoint_range
    exact h

theorem load_storebytes_other :
    ∀ chunk b' ofs',
    b' ≠ b
    ∨ ofs' + size_chunk chunk ≤ ofs
    ∨ ofs + (bytes.length : Int) ≤ ofs' →
    load chunk m2 b' ofs' = load chunk m1 b' ofs' := by
  intro chunk b' ofs' h
  rw [load_def, load_def]
  by_cases hv : valid_access m1 chunk b' ofs' Readable
  · rw [if_pos (storebytes_valid_access_1 STORE _ _ _ _ hv), if_pos hv,
      storebytes_mem_contents STORE, pmap_gsspec]
    split
    · rename_i hh
      obtain ⟨rfl, _⟩ := hh
      rw [getN_setN_outside]
      have := size_chunk_conv chunk
      rcases h with h | h | h
      · exact absurd rfl h
      · omega
      · omega
    · rfl
  · rw [if_neg (fun h' => hv (storebytes_valid_access_2 STORE _ _ _ _ h')), if_neg hv]

end STOREBYTES

theorem setN_concat :
    ∀ bytes1 bytes2 ofs c,
    setN (bytes1 ++ bytes2) ofs c =
      setN bytes2 (ofs + (bytes1.length : Int)) (setN bytes1 ofs c) := by
  intro bytes1
  induction bytes1 with
  | nil => intro bytes2 ofs c; simp [setN]
  | cons a l ih =>
      intro bytes2 ofs c
      simp only [List.cons_append, setN, List.length_cons]
      rw [ih]
      congr 1
      omega

theorem storebytes_concat :
    ∀ m b ofs bytes1 m1 bytes2 m2,
    storebytes m b ofs bytes1 = some m1 →
    storebytes m1 b (ofs + (bytes1.length : Int)) bytes2 = some m2 →
    storebytes m b ofs (bytes1 ++ bytes2) = some m2 := by
  intro m b ofs bytes1 m1 bytes2 m2 h1 h2
  have r := storebytes_range_perm h1
  have r0 := storebytes_range_perm h2
  have r' : range_perm m b ofs (ofs + ((bytes1 ++ bytes2).length : Int)) Cur Writable := by
    intro x hx
    simp only [List.length_append] at hx
    by_cases hlt : x < ofs + (bytes1.length : Int)
    · exact r x ⟨hx.1, hlt⟩
    · exact perm_storebytes_2 h1 _ _ _ _ (r0 x ⟨by omega, by omega⟩)
  unfold storebytes at h1 h2 ⊢
  rw [ite_rangePerm] at h1 h2 ⊢
  rw [if_pos r']
  rw [if_pos r] at h1
  cases h1
  rw [if_pos r0] at h2
  cases h2
  congr 1
  refine mkmem_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl rfl
  dsimp only
  by_cases hb : 1 ≤ b
  · rw [Maps.PMap.gss _ hb, Maps.PMap.set2, setN_concat]
  · have : b = 0 := by bomega
    subst this
    simp only [pmap_set_zero]

theorem storebytes_split :
    ∀ m b ofs bytes1 bytes2 m2,
    storebytes m b ofs (bytes1 ++ bytes2) = some m2 →
    ∃ m1,
       storebytes m b ofs bytes1 = some m1
    ∧ storebytes m1 b (ofs + (bytes1.length : Int)) bytes2 = some m2 := by
  intro m b ofs bytes1 bytes2 m2 h
  have R := storebytes_range_perm h
  simp only [List.length_append] at R
  obtain ⟨m1, ST1⟩ := range_perm_storebytes m b ofs bytes1
    (fun x hx => R x ⟨hx.1, by omega⟩)
  obtain ⟨m2', ST2⟩ := range_perm_storebytes m1 b (ofs + (bytes1.length : Int)) bytes2
    (fun x hx => perm_storebytes_1 ST1 _ _ _ _ (R x ⟨by omega, by omega⟩))
  have E := storebytes_concat _ _ _ _ _ _ _ ST1 ST2
  rw [h] at E
  cases E
  exact ⟨m1, ST1, ST2⟩

theorem store_int64_split :
    ∀ m b ofs v m',
    store .Mint64 m b ofs v = some m' → Archi.ptr64 = false →
    ∃ m1,
       store .Mint32 m b ofs (if Archi.big_endian then Values.Val.hiword v else Values.Val.loword v) = some m1
    ∧ store .Mint32 m1 b (ofs + 4) (if Archi.big_endian then Values.Val.loword v else Values.Val.hiword v)
        = some m' := by
  intro m b ofs v m' _ h
  -- Lean: vacuous on x86-64 (`Archi.ptr64 = true`); Rocq proves it for the 32-bit targets.
  exact absurd h (by decide)

theorem storev_int64_split :
    ∀ m a v m',
    storev .Mint64 m a v = some m' → Archi.ptr64 = false →
    ∃ m1,
       storev .Mint32 m a (if Archi.big_endian then Values.Val.hiword v else Values.Val.loword v) = some m1
    ∧ storev .Mint32 m1 (Values.Val.add a (.Vint (Wrd.repr 32 4)))
        (if Archi.big_endian then Values.Val.loword v else Values.Val.hiword v) = some m' := by
  intro m a v m' _ h
  -- Lean: vacuous on x86-64 (`Archi.ptr64 = true`).
  exact absurd h (by decide)

/-! ## Properties related to `alloc`. -/

-- Lean: Rocq's `injection ALLOC` (helper placed before the section so that it does not take
-- the section hypothesis).
private theorem alloc_inj {m1 : mem} {lo hi : Int} {m2 : mem} {b : Values.block}
    (h : alloc m1 lo hi = (m2, b)) : m2 = (alloc m1 lo hi).1 ∧ b = m1.nextblock := by
  rw [h]; exact ⟨rfl, (congrArg Prod.snd h).symm⟩

-- Lean: the permissions of the memory returned by `alloc` (Rocq unfolds `alloc` and uses
-- `PMap.gsspec` in each proof).
private theorem alloc_access (m1 : mem) (lo hi : Int) (b' : Values.block) (ofs : Int) (k : perm_kind) :
    Maps.PMap.get b' (alloc m1 lo hi).1.mem_access ofs k =
      if b' = m1.nextblock then (if lo ≤ ofs ∧ ofs < hi then some Freeable else none)
      else Maps.PMap.get b' m1.mem_access ofs k := by
  simp only [alloc]
  rw [pmap_gsspec]
  by_cases hb : b' = m1.nextblock
  · rw [if_pos (And.intro hb m1.nextblock_pos), if_pos hb]
    by_cases h1 : lo ≤ ofs <;> by_cases h2 : ofs < hi <;> simp [h1, h2]
  · rw [if_neg (fun h => hb h.1), if_neg hb]

-- Lean: the induction inlined in Rocq's proof of `loadbytes_alloc_same`.
private theorem getN_init_undef :
    ∀ (n : Nat) (p : Int) byte, byte ∈ getN n p (Maps.ZMap.init Undef) → byte = Undef := by
  intro n
  induction n with
  | zero => intro p byte h; simp [getN] at h
  | succ n ih =>
      intro p byte h
      simp only [getN, List.mem_cons] at h
      rcases h with h | h
      · rw [h, Maps.ZMap.gi]
      · exact ih _ _ h

section ALLOC

-- Lean: the variables determined by the section hypothesis are implicit (CONVENTIONS P8).
variable {m1 : mem}
variable {lo hi : Int}
variable {m2 : mem}
variable {b : Values.block}
variable (ALLOC : alloc m1 lo hi = (m2, b))
include ALLOC

theorem nextblock_alloc :
    nextblock m2 = nextblock m1 + 1 := by
  obtain ⟨rfl, rfl⟩ := alloc_inj ALLOC
  rfl

theorem alloc_result :
    b = nextblock m1 :=
  (alloc_inj ALLOC).2

theorem valid_block_alloc :
    ∀ b', valid_block m1 b' → valid_block m2 b' := by
  intro b' h
  unfold valid_block at *
  rw [nextblock_alloc ALLOC]
  bomega

theorem fresh_block_alloc :
    ¬ (valid_block m1 b) := by
  unfold valid_block
  rw [alloc_result ALLOC]
  exact Nat.lt_irrefl _

theorem valid_new_block :
    valid_block m2 b := by
  unfold valid_block
  rw [alloc_result ALLOC, nextblock_alloc ALLOC]
  bomega

-- Rocq: Local Hint Resolve valid_block_alloc fresh_block_alloc valid_new_block: mem.

theorem valid_block_alloc_inv :
    ∀ b', valid_block m2 b' → b' = b ∨ valid_block m1 b' := by
  intro b' h
  unfold valid_block at *
  rw [nextblock_alloc ALLOC] at h
  rw [alloc_result ALLOC]
  bomega

theorem perm_alloc_1 :
    ∀ b' ofs k p, perm m1 b' ofs k p → perm m2 b' ofs k p := by
  intro b' ofs k p h
  have hv := perm_valid_block _ _ _ _ _ h
  obtain ⟨rfl, rfl⟩ := alloc_inj ALLOC
  unfold perm at *
  rw [alloc_access, if_neg (fun e => by subst e; exact Nat.lt_irrefl _ hv)]
  exact h

theorem perm_alloc_2 :
    ∀ ofs k, lo ≤ ofs ∧ ofs < hi → perm m2 b ofs k Freeable := by
  intro ofs k hr
  obtain ⟨rfl, rfl⟩ := alloc_inj ALLOC
  unfold perm
  rw [alloc_access, if_pos rfl, if_pos hr]
  exact perm_refl _

theorem perm_alloc_inv :
    ∀ b' ofs k p,
    perm m2 b' ofs k p →
    if b' = b then lo ≤ ofs ∧ ofs < hi else perm m1 b' ofs k p := by
  intro b' ofs k p h
  obtain ⟨rfl, rfl⟩ := alloc_inj ALLOC
  unfold perm at h
  rw [alloc_access] at h
  by_cases hb : b' = m1.nextblock
  · rw [if_pos hb] at h ⊢
    by_cases hr : lo ≤ ofs ∧ ofs < hi
    · exact hr
    · rw [if_neg hr] at h
      exact False.elim h
  · rw [if_neg hb] at h ⊢
    exact h

theorem perm_alloc_3 :
    ∀ ofs k p, perm m2 b ofs k p → lo ≤ ofs ∧ ofs < hi := by
  intro ofs k p h
  have := perm_alloc_inv ALLOC _ _ _ _ h
  rwa [if_pos rfl] at this

theorem perm_alloc_4 :
    ∀ b' ofs k p, perm m2 b' ofs k p → b' ≠ b → perm m1 b' ofs k p := by
  intro b' ofs k p h hne
  have := perm_alloc_inv ALLOC _ _ _ _ h
  rwa [if_neg hne] at this

-- Rocq: Local Hint Resolve perm_alloc_1 perm_alloc_2 perm_alloc_3 perm_alloc_4: mem.

theorem valid_access_alloc_other :
    ∀ chunk b' ofs p,
    valid_access m1 chunk b' ofs p →
    valid_access m2 chunk b' ofs p := by
  intro chunk b' ofs p h
  exact ⟨fun o ho => perm_alloc_1 ALLOC _ _ _ _ (h.1 o ho), h.2⟩

theorem valid_access_alloc_same :
    ∀ chunk ofs,
    lo ≤ ofs → ofs + size_chunk chunk ≤ hi → (align_chunk chunk ∣ ofs) →
    valid_access m2 chunk b ofs Freeable := by
  intro chunk ofs h1 h2 h3
  exact ⟨fun o ho => perm_alloc_2 ALLOC _ _ ⟨by omega, by omega⟩, h3⟩

-- Rocq: Local Hint Resolve valid_access_alloc_other valid_access_alloc_same: mem.

theorem valid_access_alloc_inv :
    ∀ chunk b' ofs p,
    valid_access m2 chunk b' ofs p →
    if b' = b
    then lo ≤ ofs ∧ ofs + size_chunk chunk ≤ hi ∧ (align_chunk chunk ∣ ofs)
    else valid_access m1 chunk b' ofs p := by
  intro chunk b' ofs p h
  have hs := size_chunk_pos chunk
  by_cases hb : b' = b
  · rw [if_pos hb]
    subst hb
    have A := perm_alloc_3 ALLOC _ _ _ (h.1 ofs ⟨Int.le_refl _, by omega⟩)
    have B := perm_alloc_3 ALLOC _ _ _
      (h.1 (ofs + size_chunk chunk - 1) ⟨by omega, by omega⟩)
    exact ⟨A.1, by omega, h.2⟩
  · rw [if_neg hb]
    exact ⟨fun o ho => perm_alloc_4 ALLOC _ _ _ _ (h.1 o ho) hb, h.2⟩

theorem load_alloc_unchanged :
    ∀ chunk b' ofs,
    valid_block m1 b' →
    load chunk m2 b' ofs = load chunk m1 b' ofs := by
  intro chunk b' ofs hv
  have hne : b' ≠ b := by
    rw [alloc_result ALLOC]; unfold valid_block at hv; bomega
  rw [load_def, load_def]
  by_cases hva : valid_access m1 chunk b' ofs Readable
  · rw [if_pos (valid_access_alloc_other ALLOC _ _ _ _ hva), if_pos hva]
    obtain ⟨rfl, rfl⟩ := alloc_inj ALLOC
    simp only [alloc]
    rw [Maps.PMap.gso _ _ _ _ hne]
  · rw [if_neg hva, if_neg]
    intro h
    have := valid_access_alloc_inv ALLOC _ _ _ _ h
    rw [if_neg hne] at this
    exact hva this

theorem load_alloc_other :
    ∀ chunk b' ofs v,
    load chunk m1 b' ofs = some v →
    load chunk m2 b' ofs = some v := by
  intro chunk b' ofs v h
  rw [← h]
  apply load_alloc_unchanged ALLOC
  exact valid_access_valid_block _ _ _ _
    (valid_access_implies _ _ _ _ _ _ (load_valid_access _ _ _ _ _ h) (perm_any_N _))

theorem load_alloc_same :
    ∀ chunk ofs v,
    load chunk m2 b ofs = some v →
    v = .Vundef := by
  intro chunk ofs v h
  rw [load_result _ _ _ _ _ h]
  obtain ⟨rfl, rfl⟩ := alloc_inj ALLOC
  obtain ⟨n, E⟩ := size_chunk_nat_pos chunk
  simp only [alloc]
  rw [Maps.PMap.gss _ m1.nextblock_pos, E]
  simp only [getN]
  rw [Maps.ZMap.gi]
  apply decode_val_undef

theorem load_alloc_same' :
    ∀ chunk ofs,
    lo ≤ ofs → ofs + size_chunk chunk ≤ hi → (align_chunk chunk ∣ ofs) →
    load chunk m2 b ofs = some .Vundef := by
  intro chunk ofs h1 h2 h3
  obtain ⟨v, hv⟩ := valid_access_load _ _ _ _
    (valid_access_implies _ _ _ _ _ _
      (valid_access_alloc_same ALLOC chunk ofs h1 h2 h3) (perm_F_any _))
  rw [hv, load_alloc_same ALLOC _ _ _ hv]

theorem loadbytes_alloc_unchanged :
    ∀ b' ofs n,
    valid_block m1 b' →
    loadbytes m2 b' ofs n = loadbytes m1 b' ofs n := by
  intro b' ofs n hv
  have hne : b' ≠ b := by
    rw [alloc_result ALLOC]; unfold valid_block at hv; bomega
  rw [loadbytes_def, loadbytes_def]
  by_cases hr : range_perm m1 b' ofs (ofs + n) Cur Readable
  · have hr' : range_perm m2 b' ofs (ofs + n) Cur Readable :=
      fun o ho => perm_alloc_1 ALLOC _ _ _ _ (hr o ho)
    rw [if_pos hr', if_pos hr]
    obtain ⟨rfl, rfl⟩ := alloc_inj ALLOC
    simp only [alloc]
    rw [Maps.PMap.gso _ _ _ _ hne]
  · rw [if_neg (fun h => hr (fun o ho => perm_alloc_4 ALLOC _ _ _ _ (h o ho) hne)),
      if_neg hr]

theorem loadbytes_alloc_same :
    ∀ n ofs bytes byte,
    loadbytes m2 b ofs n = some bytes →
    byte ∈ bytes → byte = Undef := by
  intro n ofs bytes byte h hin
  rw [loadbytes_def] at h
  split at h
  · cases h
    obtain ⟨rfl, rfl⟩ := alloc_inj ALLOC
    simp only [alloc] at hin
    rw [Maps.PMap.gss _ m1.nextblock_pos] at hin
    exact getN_init_undef _ _ _ hin
  · cases h

end ALLOC

-- Rocq: Local Hint Resolve valid_block_alloc fresh_block_alloc valid_new_block: mem.

-- Rocq: Local Hint Resolve valid_access_alloc_other valid_access_alloc_same: mem.

/-! ## Properties related to `free`. -/

-- Lean: `free` tests the boolean `rangePerm`; this rewrites it to Rocq's `range_perm_dec`.
private theorem free_def (m : mem) (b : Values.block) (lo hi : Int) :
    free m b lo hi =
      if range_perm m b lo hi Cur Freeable then some (unchecked_free m b lo hi) else none := by
  unfold free; rw [ite_rangePerm]

def range_perm_free :
    ∀ m1 b lo hi,
    range_perm m1 b lo hi Cur Freeable →
    { m2 : mem // free m1 b lo hi = some m2 } :=
  fun m1 b lo hi h => ⟨unchecked_free m1 b lo hi, by rw [free_def, if_pos h]⟩

-- Lean: the permissions of `unchecked_free` (Rocq unfolds it and uses `PMap.gsspec` in each
-- proof); at the block `0` both sides grant nothing (`access_default`).
private theorem unchecked_free_access (m : mem) (bf : Values.block) (lo hi : Int) (b : Values.block) (ofs : Int)
    (k : perm_kind) :
    Maps.PMap.get b (unchecked_free m bf lo hi).mem_access ofs k =
      if b = bf ∧ lo ≤ ofs ∧ ofs < hi then none else Maps.PMap.get b m.mem_access ofs k := by
  simp only [unchecked_free]
  rw [pmap_gsspec]
  by_cases hb : b = bf
  · subst hb
    by_cases h0 : 1 ≤ b
    · rw [if_pos (And.intro rfl h0)]
      by_cases h1 : lo ≤ ofs <;> by_cases h2 : ofs < hi <;> simp [h1, h2]
    · have : b = 0 := by bomega
      subst this
      rw [if_neg (by bomega)]
      by_cases h1 : lo ≤ ofs <;> by_cases h2 : ofs < hi <;>
        simp [h1, h2, pmap_get_zero, access_default]
  · rw [if_neg (fun h => hb h.1), if_neg (fun h => hb h.1)]

section FREE

-- Lean: the variables determined by the section hypothesis are implicit (CONVENTIONS P8).
variable {m1 : mem}
variable {bf : Values.block}
variable {lo hi : Int}
variable {m2 : mem}
variable (FREE : free m1 bf lo hi = some m2)
include FREE

theorem free_range_perm :
    range_perm m1 bf lo hi Cur Freeable := by
  rw [free_def] at FREE
  split at FREE
  · assumption
  · cases FREE

theorem free_result :
    m2 = unchecked_free m1 bf lo hi := by
  rw [free_def] at FREE
  split at FREE
  · injection FREE with h; exact h.symm
  · cases FREE

theorem nextblock_free :
    nextblock m2 = nextblock m1 := by
  rw [free_result FREE]; rfl

theorem valid_block_free_1 :
    ∀ b, valid_block m1 b → valid_block m2 b := by
  intro b h
  rw [free_result FREE]
  exact h

theorem valid_block_free_2 :
    ∀ b, valid_block m2 b → valid_block m1 b := by
  intro b h
  rw [free_result FREE] at h
  exact h

-- Rocq: Local Hint Resolve valid_block_free_1 valid_block_free_2: mem.

theorem perm_free_1 :
    ∀ b ofs k p,
    b ≠ bf ∨ ofs < lo ∨ hi ≤ ofs →
    perm m1 b ofs k p →
    perm m2 b ofs k p := by
  intro b ofs k p hc h
  rw [free_result FREE]
  unfold perm at *
  rw [unchecked_free_access, if_neg]
  · exact h
  · intro hh
    rcases hc with hc | hc | hc
    · exact hc hh.1
    · exact absurd hh.2.1 (by omega)
    · exact absurd hh.2.2 (by omega)

theorem perm_free_2 :
    ∀ ofs k p, lo ≤ ofs ∧ ofs < hi → ¬ perm m2 bf ofs k p := by
  intro ofs k p hr h
  rw [free_result FREE] at h
  unfold perm at h
  rw [unchecked_free_access, if_pos (And.intro rfl hr)] at h
  exact h

theorem perm_free_3 :
    ∀ b ofs k p,
    perm m2 b ofs k p → perm m1 b ofs k p := by
  intro b ofs k p h
  rw [free_result FREE] at h
  unfold perm at *
  rw [unchecked_free_access] at h
  split at h
  · exact False.elim h
  · exact h

theorem perm_free_inv :
    ∀ b ofs k p,
    perm m1 b ofs k p →
    (b = bf ∧ lo ≤ ofs ∧ ofs < hi) ∨ perm m2 b ofs k p := by
  intro b ofs k p h
  by_cases hc : b = bf ∧ lo ≤ ofs ∧ ofs < hi
  · exact Or.inl hc
  · right
    rw [free_result FREE]
    unfold perm at *
    rw [unchecked_free_access, if_neg hc]
    exact h

theorem valid_access_free_1 :
    ∀ chunk b ofs p,
    valid_access m1 chunk b ofs p →
    b ≠ bf ∨ lo ≥ hi ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs →
    valid_access m2 chunk b ofs p := by
  intro chunk b ofs p h hc
  refine ⟨fun o ho => perm_free_1 FREE _ _ _ _ ?_ (h.1 o ho), h.2⟩
  rcases hc with hc | hc | hc | hc
  · exact Or.inl hc
  · right; omega
  · right; left; omega
  · right; right; omega

theorem valid_access_free_2 :
    ∀ chunk ofs p,
    lo < hi → ofs + size_chunk chunk > lo → ofs < hi →
    ¬ (valid_access m2 chunk bf ofs p) := by
  intro chunk ofs p h1 h2 h3 h
  have hs := size_chunk_pos chunk
  by_cases hl : ofs < lo
  · exact perm_free_2 FREE lo Cur p ⟨Int.le_refl _, h1⟩
      (h.1 lo ⟨by omega, by omega⟩)
  · exact perm_free_2 FREE ofs Cur p ⟨by omega, h3⟩
      (h.1 ofs ⟨Int.le_refl _, by omega⟩)

theorem valid_access_free_inv_1 :
    ∀ chunk b ofs p,
    valid_access m2 chunk b ofs p →
    valid_access m1 chunk b ofs p := by
  intro chunk b ofs p h
  exact ⟨fun o ho => perm_free_3 FREE _ _ _ _ (h.1 o ho), h.2⟩

theorem valid_access_free_inv_2 :
    ∀ chunk ofs p,
    valid_access m2 chunk bf ofs p →
    lo ≥ hi ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs := by
  intro chunk ofs p h
  by_cases c1 : lo < hi
  · by_cases c2 : ofs + size_chunk chunk ≤ lo
    · exact Or.inr (Or.inl c2)
    · by_cases c3 : hi ≤ ofs
      · exact Or.inr (Or.inr c3)
      · exact absurd h (valid_access_free_2 FREE chunk ofs p c1 (by omega) (by omega))
  · exact Or.inl (by omega)

theorem load_free :
    ∀ chunk b ofs,
    b ≠ bf ∨ lo ≥ hi ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs →
    load chunk m2 b ofs = load chunk m1 b ofs := by
  intro chunk b ofs hc
  rw [load_def, load_def]
  by_cases h : valid_access m2 chunk b ofs Readable
  · rw [if_pos h, if_pos (valid_access_free_inv_1 FREE _ _ _ _ h),
      free_result FREE]
    rfl
  · rw [if_neg h, if_neg (fun h' => h (valid_access_free_1 FREE _ _ _ _ h' hc))]

theorem load_free_2 :
    ∀ chunk b ofs v,
    load chunk m2 b ofs = some v → load chunk m1 b ofs = some v := by
  intro chunk b ofs v h
  rw [load_def, if_pos (valid_access_free_inv_1 FREE _ _ _ _ (load_valid_access _ _ _ _ _ h)),
    load_result _ _ _ _ _ h, free_result FREE]
  rfl

theorem loadbytes_free :
    ∀ b ofs n,
    b ≠ bf ∨ lo ≥ hi ∨ ofs + n ≤ lo ∨ hi ≤ ofs →
    loadbytes m2 b ofs n = loadbytes m1 b ofs n := by
  intro b ofs n hc
  rw [loadbytes_def, loadbytes_def]
  by_cases h : range_perm m2 b ofs (ofs + n) Cur Readable
  · have h' : range_perm m1 b ofs (ofs + n) Cur Readable :=
      fun o ho => perm_free_3 FREE _ _ _ _ (h o ho)
    rw [if_pos h, if_pos h', free_result FREE]
    rfl
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    intro o ho
    apply perm_free_1 FREE _ _ _ _ _ (h' o ho)
    rcases hc with hc | hc | hc | hc
    · exact Or.inl hc
    · right; omega
    · right; left; omega
    · right; right; omega

theorem loadbytes_free_2 :
    ∀ b ofs n bytes,
    loadbytes m2 b ofs n = some bytes → loadbytes m1 b ofs n = some bytes := by
  intro b ofs n bytes h
  rw [loadbytes_def] at h ⊢
  split at h
  · rename_i hr
    have hr' : range_perm m1 b ofs (ofs + n) Cur Readable :=
      fun o ho => perm_free_3 FREE _ _ _ _ (hr o ho)
    rw [if_pos hr', ← h, free_result FREE]
    rfl
  · cases h

end FREE

-- Rocq: Local Hint Resolve valid_block_free_1 valid_access_free_inv_1: mem.

/-! ## Properties related to `drop_perm` -/

theorem range_perm_drop_1 :
    ∀ m b lo hi p m', drop_perm m b lo hi p = some m' → range_perm m b lo hi Cur Freeable := by
  intro m b lo hi p m' h
  unfold drop_perm at h
  split at h
  · rename_i hr
    exact (rangePerm_iff _ _ _ _ _ _).1 hr
  · cases h

def range_perm_drop_2 :
    ∀ m b lo hi p,
    range_perm m b lo hi Cur Freeable → { m' : mem // drop_perm m b lo hi p = some m' } :=
  fun m b lo hi p h =>
    match hd : drop_perm m b lo hi p with
    | some m' => ⟨m', rfl⟩
    | none => absurd hd (by
        unfold drop_perm
        rw [dif_pos ((rangePerm_iff _ _ _ _ _ _).2 h)]
        exact fun e => by cases e)

-- Lean: what `drop_perm m b lo hi p = Some m'` gives (Rocq unfolds `drop_perm` and uses
-- `PMap.gss`/`PMap.gsspec` in each proof); at the block `0` the range is empty (no
-- permission is granted there), so the formula for the permissions holds unconditionally.
private theorem drop_perm_inv {m : mem} {b : Values.block} {lo hi : Int} {p : permission} {m' : mem}
    (h : drop_perm m b lo hi p = some m') :
    range_perm m b lo hi Cur Freeable ∧ m'.mem_contents = m.mem_contents ∧
    m'.nextblock = m.nextblock ∧
    ∀ b' ofs k, Maps.PMap.get b' m'.mem_access ofs k =
      if b' = b ∧ lo ≤ ofs ∧ ofs < hi then some p else Maps.PMap.get b' m.mem_access ofs k := by
  unfold drop_perm at h
  split at h
  · rename_i hr
    have hr' := (rangePerm_iff _ _ _ _ _ _).1 hr
    cases h
    refine ⟨hr', rfl, rfl, ?_⟩
    intro b' ofs k
    simp only
    rw [pmap_gsspec]
    by_cases hb : b' = b
    · subst hb
      by_cases hr2 : lo ≤ ofs ∧ ofs < hi
      · have h1 : 1 ≤ b' := perm_block_pos _ _ _ _ _ (hr' ofs hr2)
        rw [if_pos (And.intro rfl h1), if_pos (And.intro rfl hr2)]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [if_pos hr2]
      · rw [if_neg (show ¬ (b' = b' ∧ lo ≤ ofs ∧ ofs < hi) from fun h => hr2 h.2)]
        split
        · simp only [Bool.and_eq_true, decide_eq_true_eq]
          rw [if_neg hr2]
        · rfl
    · rw [if_neg (fun h => hb h.1), if_neg (fun h => hb h.1)]
  · cases h

section DROP

-- Lean: the variables determined by the section hypothesis are implicit (CONVENTIONS P8).
variable {m : mem}
variable {b : Values.block}
variable {lo hi : Int}
variable {p : permission}
variable {m' : mem}
variable (DROP : drop_perm m b lo hi p = some m')
include DROP

theorem nextblock_drop :
    nextblock m' = nextblock m :=
  (drop_perm_inv DROP).2.2.1

theorem drop_perm_valid_block_1 :
    ∀ b', valid_block m b' → valid_block m' b' := by
  intro b' h
  unfold valid_block at *
  rw [nextblock_drop DROP]
  exact h

theorem drop_perm_valid_block_2 :
    ∀ b', valid_block m' b' → valid_block m b' := by
  intro b' h
  unfold valid_block at *
  rw [nextblock_drop DROP] at h
  exact h

theorem perm_drop_1 :
    ∀ ofs k, lo ≤ ofs ∧ ofs < hi → perm m' b ofs k p := by
  intro ofs k hr
  obtain ⟨_, _, _, ha⟩ := drop_perm_inv DROP
  unfold perm
  rw [ha, if_pos (And.intro rfl hr)]
  exact perm_refl p

theorem perm_drop_2 :
    ∀ ofs k p', lo ≤ ofs ∧ ofs < hi → perm m' b ofs k p' → perm_order p p' := by
  intro ofs k p' hr h
  obtain ⟨_, _, _, ha⟩ := drop_perm_inv DROP
  unfold perm at h
  rw [ha, if_pos (And.intro rfl hr)] at h
  exact h

theorem perm_drop_3 :
    ∀ b' ofs k p', b' ≠ b ∨ ofs < lo ∨ hi ≤ ofs → perm m b' ofs k p' → perm m' b' ofs k p' := by
  intro b' ofs k p' hc h
  obtain ⟨_, _, _, ha⟩ := drop_perm_inv DROP
  unfold perm at *
  rw [ha, if_neg]
  · exact h
  · intro hh
    rcases hc with hc | hc | hc
    · exact hc hh.1
    · exact absurd hh.2.1 (by omega)
    · exact absurd hh.2.2 (by omega)

theorem perm_drop_4 :
    ∀ b' ofs k p', perm m' b' ofs k p' → perm m b' ofs k p' := by
  intro b' ofs k p' h
  obtain ⟨hr, _, _, ha⟩ := drop_perm_inv DROP
  by_cases hc : b' = b ∧ lo ≤ ofs ∧ ofs < hi
  · obtain ⟨rfl, hr2⟩ := hc
    unfold perm at h
    rw [ha, if_pos (And.intro rfl hr2)] at h
    exact perm_implies _ _ _ _ _ _
      (perm_implies _ _ _ _ _ _ (perm_cur _ _ _ _ _ (hr ofs hr2)) (perm_F_any p)) h
  · unfold perm at h ⊢
    rw [ha, if_neg hc] at h
    exact h

theorem valid_access_drop_1 :
    ∀ chunk b' ofs p',
    b' ≠ b ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs ∨ perm_order p p' →
    valid_access m chunk b' ofs p' → valid_access m' chunk b' ofs p' := by
  intro chunk b' ofs p' hc h
  refine ⟨fun o ho => ?_, h.2⟩
  by_cases hb : b' = b
  · by_cases h1 : o < lo
    · exact perm_drop_3 DROP _ _ _ _ (Or.inr (Or.inl h1)) (h.1 o ho)
    · by_cases h2 : hi ≤ o
      · exact perm_drop_3 DROP _ _ _ _ (Or.inr (Or.inr h2)) (h.1 o ho)
      · rcases hc with hc | hc | hc | hc
        · exact absurd hb hc
        · omega
        · omega
        · rw [hb]
          exact perm_implies _ _ _ _ _ _
            (perm_drop_1 DROP o Cur ⟨by omega, by omega⟩) hc
  · exact perm_drop_3 DROP _ _ _ _ (Or.inl hb) (h.1 o ho)

theorem valid_access_drop_2 :
    ∀ chunk b' ofs p',
    valid_access m' chunk b' ofs p' → valid_access m chunk b' ofs p' := by
  intro chunk b' ofs p' h
  exact ⟨fun o ho => perm_drop_4 DROP _ _ _ _ (h.1 o ho), h.2⟩

theorem load_drop :
    ∀ chunk b' ofs,
    b' ≠ b ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs ∨ perm_order p Readable →
    load chunk m' b' ofs = load chunk m b' ofs := by
  intro chunk b' ofs hc
  rw [load_def, load_def]
  by_cases h : valid_access m chunk b' ofs Readable
  · rw [if_pos (valid_access_drop_1 DROP _ _ _ _ hc h), if_pos h,
      (drop_perm_inv DROP).2.1]
  · rw [if_neg h, if_neg (fun h' => h (valid_access_drop_2 DROP _ _ _ _ h'))]

theorem loadbytes_drop :
    ∀ b' ofs n,
    b' ≠ b ∨ ofs + n ≤ lo ∨ hi ≤ ofs ∨ perm_order p Readable →
    loadbytes m' b' ofs n = loadbytes m b' ofs n := by
  intro b' ofs n hc
  rw [loadbytes_def, loadbytes_def]
  by_cases h : range_perm m b' ofs (ofs + n) Cur Readable
  · have h' : range_perm m' b' ofs (ofs + n) Cur Readable := by
      intro o ho
      by_cases hb : b' = b
      · by_cases h1 : o < lo
        · exact perm_drop_3 DROP _ _ _ _ (Or.inr (Or.inl h1)) (h o ho)
        · by_cases h2 : hi ≤ o
          · exact perm_drop_3 DROP _ _ _ _ (Or.inr (Or.inr h2)) (h o ho)
          · rcases hc with hc | hc | hc | hc
            · exact absurd hb hc
            · omega
            · omega
            · rw [hb]
              exact perm_implies _ _ _ _ _ _
                (perm_drop_1 DROP o Cur ⟨by omega, by omega⟩) hc
      · exact perm_drop_3 DROP _ _ _ _ (Or.inl hb) (h o ho)
    rw [if_pos h', if_pos h, (drop_perm_inv DROP).2.1]
  · rw [if_neg h, if_neg (fun h' => h (fun o ho => perm_drop_4 DROP _ _ _ _ (h' o ho)))]

end DROP

/-! # Generic injections -/

/-- A memory state `m1` generically injects into another memory state `m2` via the
  memory injection `f` if the following conditions hold:
- each access in `m2` that corresponds to a valid access in `m1`
  is itself valid;
- the memory value associated in `m1` to an accessible address
  must inject into `m2`'s memory value at the corersponding address. -/
structure mem_inj (f : meminj) (m1 m2 : mem) : Prop where
  mk_mem_inj ::
  mi_perm :
    ∀ b1 b2 delta ofs k p,
    f b1 = some (b2, delta) →
    perm m1 b1 ofs k p →
    perm m2 b2 (ofs + delta) k p
  mi_align :
    ∀ b1 b2 delta chunk ofs p,
    f b1 = some (b2, delta) →
    range_perm m1 b1 ofs (ofs + size_chunk chunk) perm_kind.Max p →
    (align_chunk chunk ∣ delta)
  mi_memval :
    ∀ b1 ofs b2 delta,
    f b1 = some (b2, delta) →
    perm m1 b1 ofs Cur Readable →
    memval_inject f (Maps.ZMap.get ofs (Maps.PMap.get b1 m1.mem_contents))
      (Maps.ZMap.get (ofs + delta) (Maps.PMap.get b2 m2.mem_contents))

-- Lean: Rocq uses the fields unqualified.
export mem_inj (mi_perm mi_align mi_memval)

/-- Preservation of permissions -/
theorem perm_inj :
    ∀ f m1 m2 b1 ofs k p b2 delta,
    mem_inj f m1 m2 →
    perm m1 b1 ofs k p →
    f b1 = some (b2, delta) →
    perm m2 b2 (ofs + delta) k p := by
  intro f m1 m2 b1 ofs k p b2 delta H hp hf
  exact H.mi_perm _ _ _ _ _ _ hf hp

theorem range_perm_inj :
    ∀ f m1 m2 b1 lo hi k p b2 delta,
    mem_inj f m1 m2 →
    range_perm m1 b1 lo hi k p →
    f b1 = some (b2, delta) →
    range_perm m2 b2 (lo + delta) (hi + delta) k p := by
  intro f m1 m2 b1 lo hi k p b2 delta H hr hf ofs hofs
  have := perm_inj _ _ _ _ (ofs - delta) _ _ _ _ H (hr _ ⟨by omega, by omega⟩) hf
  rwa [Int.sub_add_cancel] at this

theorem valid_access_inj :
    ∀ f m1 m2 b1 b2 delta chunk ofs p,
    mem_inj f m1 m2 →
    f b1 = some (b2, delta) →
    valid_access m1 chunk b1 ofs p →
    valid_access m2 chunk b2 (ofs + delta) p := by
  intro f m1 m2 b1 b2 delta chunk ofs p H hf hv
  obtain ⟨A, B⟩ := hv
  refine ⟨?_, ?_⟩
  · have := range_perm_inj _ _ _ _ _ _ _ _ _ _ H A hf
    rwa [show ofs + size_chunk chunk + delta = ofs + delta + size_chunk chunk by omega] at this
  · exact Int.dvd_add B (H.mi_align _ _ _ chunk ofs p hf (range_perm_max _ _ _ _ _ _ A))

/-- Preservation of loads. -/
theorem getN_inj :
    ∀ f m1 m2 b1 b2 delta,
    mem_inj f m1 m2 →
    f b1 = some (b2, delta) →
    ∀ (n : Nat) ofs,
    range_perm m1 b1 ofs (ofs + (n : Int)) Cur Readable →
    list_forall2 (memval_inject f)
                 (getN n ofs (Maps.PMap.get b1 m1.mem_contents))
                 (getN n (ofs + delta) (Maps.PMap.get b2 m2.mem_contents)) := by
  intro f m1 m2 b1 b2 delta H hf n
  induction n with
  | zero => intro ofs _; exact list_forall2_nil
  | succ n ih =>
      intro ofs hr
      simp only [getN]
      refine list_forall2_cons _ _ _ _
        (H.mi_memval _ _ _ _ hf (hr ofs ⟨Int.le_refl _, by omega⟩)) ?_
      rw [show ofs + delta + 1 = ofs + 1 + delta by omega]
      exact ih (ofs + 1) (fun x hx => hr x ⟨by omega, by omega⟩)

theorem load_inj :
    ∀ f m1 m2 chunk b1 ofs b2 delta v1,
    mem_inj f m1 m2 →
    load chunk m1 b1 ofs = some v1 →
    f b1 = some (b2, delta) →
    ∃ v2, load chunk m2 b2 (ofs + delta) = some v2 ∧ Val.inject f v1 v2 := by
  intro f m1 m2 chunk b1 ofs b2 delta v1 H hl hf
  have hv := load_valid_access _ _ _ _ _ hl
  refine ⟨decode_val chunk (getN (size_chunk_nat chunk) (ofs + delta) (Maps.PMap.get b2 m2.mem_contents)),
    ?_, ?_⟩
  · rw [load_def, if_pos (valid_access_inj _ _ _ _ _ _ _ _ _ H hf hv)]
  · rw [load_result _ _ _ _ _ hl]
    apply decode_val_inject
    apply getN_inj _ _ _ _ _ _ H hf
    rw [← size_chunk_conv]
    exact hv.1

theorem loadbytes_inj :
    ∀ f m1 m2 len b1 ofs b2 delta bytes1,
    mem_inj f m1 m2 →
    loadbytes m1 b1 ofs len = some bytes1 →
    f b1 = some (b2, delta) →
    ∃ bytes2, loadbytes m2 b2 (ofs + delta) len = some bytes2
              ∧ list_forall2 (memval_inject f) bytes1 bytes2 := by
  intro f m1 m2 len b1 ofs b2 delta bytes1 H hl hf
  rw [loadbytes_def] at hl
  split at hl
  · rename_i hr
    cases hl
    refine ⟨getN len.toNat (ofs + delta) (Maps.PMap.get b2 m2.mem_contents), ?_, ?_⟩
    · rw [loadbytes_def, if_pos]
      have := range_perm_inj _ _ _ _ _ _ _ _ _ _ H hr hf
      rwa [show ofs + delta + len = ofs + len + delta by omega]
    · apply getN_inj _ _ _ _ _ _ H hf
      by_cases hlen : 0 ≤ len
      · rw [Int.toNat_of_nonneg hlen]; exact hr
      · rw [show len.toNat = 0 by omega]
        intro x hx; omega
  · cases hl

/-- Preservation of stores. -/
theorem setN_inj :
    ∀ (access : Int → Prop) delta f vl1 vl2,
    list_forall2 (memval_inject f) vl1 vl2 →
    ∀ p c1 c2,
    (∀ q, access q → memval_inject f (Maps.ZMap.get q c1) (Maps.ZMap.get (q + delta) c2)) →
    (∀ q, access q → memval_inject f (Maps.ZMap.get q (setN vl1 p c1))
                                       (Maps.ZMap.get (q + delta) (setN vl2 (p + delta) c2))) := by
  intro access delta f vl1 vl2 h
  induction h with
  | list_forall2_nil => intro p c1 c2 hc; exact hc
  | list_forall2_cons a1 al b1 bl hab _ ih =>
      intro p c1 c2 hc q hq
      simp only [setN]
      rw [show p + delta + 1 = p + 1 + delta by omega]
      refine ih (p + 1) _ _ ?_ q hq
      intro q0 hq0
      by_cases he : q0 = p
      · subst he; rw [Maps.ZMap.gss, Maps.ZMap.gss]; exact hab
      · have hne : q0 + delta ≠ p + delta := by omega
        rw [Maps.ZMap.gso _ _ _ _ he, Maps.ZMap.gso _ _ _ _ hne]
        exact hc q0 hq0

def meminj_no_overlap (f : meminj) (m : mem) : Prop :=
  ∀ b1 b1' delta1 b2 b2' delta2 ofs1 ofs2,
  b1 ≠ b2 →
  f b1 = some (b1', delta1) →
  f b2 = some (b2', delta2) →
  perm m b1 ofs1 perm_kind.Max permission.Nonempty →
  perm m b2 ofs2 perm_kind.Max permission.Nonempty →
  b1' ≠ b2' ∨ ofs1 + delta1 ≠ ofs2 + delta2

theorem store_mapped_inj :
    ∀ f chunk m1 b1 ofs v1 n1 m2 b2 delta v2,
    mem_inj f m1 m2 →
    store chunk m1 b1 ofs v1 = some n1 →
    meminj_no_overlap f m1 →
    f b1 = some (b2, delta) →
    Val.inject f v1 v2 →
    ∃ n2,
      store chunk m2 b2 (ofs + delta) v2 = some n2
      ∧ mem_inj f n1 n2 := by
  intro f chunk m1 b1 ofs v1 n1 m2 b2 delta v2 H ST NO hf hv
  have hA := store_valid_access_3 ST
  have A : valid_access m2 chunk b2 (ofs + delta) Writable :=
    valid_access_inj _ _ _ _ _ _ _ _ _ H hf hA
  obtain ⟨n2, STORE⟩ := valid_access_store _ _ _ _ v2 A
  refine ⟨n2, STORE, ⟨?_, ?_, ?_⟩⟩
  -- perm
  · intro b0 b3 delta0 ofs0 k p hf0 hp
    exact perm_store_1 STORE _ _ _ _
      (H.mi_perm _ _ _ _ _ _ hf0 (perm_store_2 ST _ _ _ _ hp))
  -- align
  · intro b0 b3 delta0 chunk0 ofs0 p hf0 hr
    exact H.mi_align _ _ _ chunk0 ofs0 p hf0
      (fun x hx => perm_store_2 ST _ _ _ _ (hr x hx))
  -- mem_contents
  · intro b0 ofs0 b3 delta0 hf0 hp
    have hp1 := perm_store_2 ST _ _ _ _ hp
    have hp2 := H.mi_perm _ _ _ _ _ _ hf0 hp1
    rw [store_mem_contents ST, store_mem_contents STORE,
      pmap_gsspec, pmap_gsspec]
    by_cases hb : b0 = b1
    · -- block = b1, block = b2
      subst hb
      rw [hf] at hf0
      cases hf0
      rw [if_pos ⟨rfl, perm_block_pos _ _ _ _ _ hp1⟩, if_pos ⟨rfl, perm_block_pos _ _ _ _ _ hp2⟩]
      exact setN_inj (fun ofs => perm m1 b0 ofs Cur Readable) _ _ _ _
        (encode_val_inject _ _ _ _ hv) _ _ _ (fun q hq => H.mi_memval _ _ _ _ hf hq) ofs0 hp1
    · rw [if_neg (fun h => hb h.1)]
      by_cases hb3 : b3 = b2
      · -- block <> b1, block = b2
        subst hb3
        rw [if_pos ⟨rfl, perm_block_pos _ _ _ _ _ hp2⟩, setN_other]
        · exact H.mi_memval _ _ _ _ hf0 hp1
        · rw [encode_val_length, ← size_chunk_conv]
          intro r hr he
          have P2 : perm m1 _ (r - delta) perm_kind.Max permission.Nonempty :=
            perm_implies _ _ _ _ _ _ (perm_cur_max _ _ _ _ (hA.1 _ ⟨by omega, by omega⟩))
              (perm_any_N _)
          have P1 : perm m1 b0 ofs0 perm_kind.Max permission.Nonempty :=
            perm_implies _ _ _ _ _ _ (perm_cur_max _ _ _ _ hp1) (perm_any_N _)
          rcases NO _ _ _ _ _ _ ofs0 (r - delta) hb hf0 hf P1 P2 with h | h
          · exact h rfl
          · omega
      · -- block <> b1, block <> b2
        rw [if_neg (fun h => hb3 h.1)]
        exact H.mi_memval _ _ _ _ hf0 hp1

theorem store_unmapped_inj :
    ∀ f chunk m1 b1 ofs v1 n1 m2,
    mem_inj f m1 m2 →
    store chunk m1 b1 ofs v1 = some n1 →
    f b1 = none →
    mem_inj f n1 m2 := by
  intro f chunk m1 b1 ofs v1 n1 m2 H ST hf
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · intro b0 b2 delta ofs0 k p hf0 hp
    exact H.mi_perm _ _ _ _ _ _ hf0 (perm_store_2 ST _ _ _ _ hp)
  -- align
  · intro b0 b2 delta chunk0 ofs0 p hf0 hr
    exact H.mi_align _ _ _ chunk0 ofs0 p hf0
      (fun x hx => perm_store_2 ST _ _ _ _ (hr x hx))
  -- mem_contents
  · intro b0 ofs0 b2 delta hf0 hp
    have hne : b0 ≠ b1 := by
      intro e; rw [e, hf] at hf0; cases hf0
    rw [store_mem_contents ST, Maps.PMap.gso _ _ _ _ hne]
    exact H.mi_memval _ _ _ _ hf0 (perm_store_2 ST _ _ _ _ hp)

theorem store_outside_inj :
    ∀ f m1 m2 chunk b ofs v m2',
    mem_inj f m1 m2 →
    (∀ b' delta ofs',
      f b' = some (b, delta) →
      perm m1 b' ofs' Cur Readable →
      ofs ≤ ofs' + delta ∧ ofs' + delta < ofs + size_chunk chunk → False) →
    store chunk m2 b ofs v = some m2' →
    mem_inj f m1 m2' := by
  intro f m1 m2 chunk b ofs v m2' H hout ST
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · intro b1 b2 delta ofs0 k p hf hp
    exact perm_store_1 ST _ _ _ _ (H.mi_perm _ _ _ _ _ _ hf hp)
  -- access
  · intro b1 b2 delta chunk0 ofs0 p hf hr
    exact H.mi_align _ _ _ _ _ _ hf hr
  -- mem_contents
  · intro b1 ofs0 b2 delta hf hp
    rw [store_mem_contents ST, pmap_gsspec]
    split
    · rename_i hh
      obtain ⟨rfl, _⟩ := hh
      rw [setN_outside]
      · exact H.mi_memval _ _ _ _ hf hp
      · rw [encode_val_length, ← size_chunk_conv]
        by_cases h1 : ofs0 + delta < ofs
        · exact Or.inl h1
        · by_cases h2 : ofs + size_chunk chunk ≤ ofs0 + delta
          · exact Or.inr (by omega)
          · exact (hout _ _ _ hf hp ⟨by omega, by omega⟩).elim
    · exact H.mi_memval _ _ _ _ hf hp

theorem storebytes_mapped_inj :
    ∀ f m1 b1 ofs bytes1 n1 m2 b2 delta bytes2,
    mem_inj f m1 m2 →
    storebytes m1 b1 ofs bytes1 = some n1 →
    meminj_no_overlap f m1 →
    f b1 = some (b2, delta) →
    list_forall2 (memval_inject f) bytes1 bytes2 →
    ∃ n2,
      storebytes m2 b2 (ofs + delta) bytes2 = some n2
      ∧ mem_inj f n1 n2 := by
  intro f m1 b1 ofs bytes1 n1 m2 b2 delta bytes2 H ST NO hf hl
  have hlen := Coqlib.list_forall2_length _ _ _ hl
  have hR := storebytes_range_perm ST
  have A : range_perm m2 b2 (ofs + delta) (ofs + delta + (bytes2.length : Int)) Cur Writable := by
    have := range_perm_inj _ _ _ _ _ _ _ _ _ _ H hR hf
    rwa [show ofs + (bytes1.length : Int) + delta = ofs + delta + (bytes2.length : Int) by
      rw [hlen]; omega] at this
  obtain ⟨n2, STORE⟩ := range_perm_storebytes _ _ _ _ A
  refine ⟨n2, STORE, ⟨?_, ?_, ?_⟩⟩
  -- perm
  · intro b0 b3 delta0 ofs0 k p hf0 hp
    exact perm_storebytes_1 STORE _ _ _ _
      (H.mi_perm _ _ _ _ _ _ hf0 (perm_storebytes_2 ST _ _ _ _ hp))
  -- align
  · intro b0 b3 delta0 chunk ofs0 p hf0 hr
    exact H.mi_align _ _ _ chunk ofs0 p hf0
      (fun x hx => perm_storebytes_2 ST _ _ _ _ (hr x hx))
  -- mem_contents
  · intro b0 ofs0 b3 delta0 hf0 hp
    have hp1 := perm_storebytes_2 ST _ _ _ _ hp
    have hp2 := H.mi_perm _ _ _ _ _ _ hf0 hp1
    rw [storebytes_mem_contents ST, storebytes_mem_contents STORE,
      pmap_gsspec, pmap_gsspec]
    by_cases hb : b0 = b1
    · -- block = b1, block = b2
      subst hb
      rw [hf] at hf0
      cases hf0
      rw [if_pos ⟨rfl, perm_block_pos _ _ _ _ _ hp1⟩, if_pos ⟨rfl, perm_block_pos _ _ _ _ _ hp2⟩]
      exact setN_inj (fun ofs => perm m1 b0 ofs Cur Readable) _ _ _ _ hl _ _ _
        (fun q hq => H.mi_memval _ _ _ _ hf hq) ofs0 hp1
    · rw [if_neg (fun h => hb h.1)]
      by_cases hb3 : b3 = b2
      · -- block <> b1, block = b2
        subst hb3
        rw [if_pos ⟨rfl, perm_block_pos _ _ _ _ _ hp2⟩, setN_other]
        · exact H.mi_memval _ _ _ _ hf0 hp1
        · intro r hr he
          have P2 : perm m1 _ (r - delta) perm_kind.Max permission.Nonempty :=
            perm_implies _ _ _ _ _ _ (perm_cur_max _ _ _ _ (hR _ ⟨by omega, by omega⟩))
              (perm_any_N _)
          have P1 : perm m1 b0 ofs0 perm_kind.Max permission.Nonempty :=
            perm_implies _ _ _ _ _ _ (perm_cur_max _ _ _ _ hp1) (perm_any_N _)
          rcases NO _ _ _ _ _ _ ofs0 (r - delta) hb hf0 hf P1 P2 with h | h
          · exact h rfl
          · omega
      · -- block <> b1, block <> b2
        rw [if_neg (fun h => hb3 h.1)]
        exact H.mi_memval _ _ _ _ hf0 hp1

theorem storebytes_unmapped_inj :
    ∀ f m1 b1 ofs bytes1 n1 m2,
    mem_inj f m1 m2 →
    storebytes m1 b1 ofs bytes1 = some n1 →
    f b1 = none →
    mem_inj f n1 m2 := by
  intro f m1 b1 ofs bytes1 n1 m2 H ST hf
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · intro b0 b2 delta ofs0 k p hf0 hp
    exact H.mi_perm _ _ _ _ _ _ hf0 (perm_storebytes_2 ST _ _ _ _ hp)
  -- align
  · intro b0 b2 delta chunk ofs0 p hf0 hr
    exact H.mi_align _ _ _ chunk ofs0 p hf0
      (fun x hx => perm_storebytes_2 ST _ _ _ _ (hr x hx))
  -- mem_contents
  · intro b0 ofs0 b2 delta hf0 hp
    have hne : b0 ≠ b1 := by
      intro e; rw [e, hf] at hf0; cases hf0
    rw [storebytes_mem_contents ST, Maps.PMap.gso _ _ _ _ hne]
    exact H.mi_memval _ _ _ _ hf0 (perm_storebytes_2 ST _ _ _ _ hp)

theorem storebytes_outside_inj :
    ∀ f m1 m2 b ofs bytes2 m2',
    mem_inj f m1 m2 →
    (∀ b' delta ofs',
      f b' = some (b, delta) →
      perm m1 b' ofs' Cur Readable →
      ofs ≤ ofs' + delta ∧ ofs' + delta < ofs + (bytes2.length : Int) → False) →
    storebytes m2 b ofs bytes2 = some m2' →
    mem_inj f m1 m2' := by
  intro f m1 m2 b ofs bytes2 m2' H hout ST
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · intro b1 b2 delta ofs0 k p hf hp
    exact perm_storebytes_1 ST _ _ _ _ (H.mi_perm _ _ _ _ _ _ hf hp)
  -- align
  · intro b1 b2 delta chunk ofs0 p hf hr
    exact H.mi_align _ _ _ _ _ _ hf hr
  -- mem_contents
  · intro b1 ofs0 b2 delta hf hp
    rw [storebytes_mem_contents ST, pmap_gsspec]
    split
    · rename_i hh
      obtain ⟨rfl, _⟩ := hh
      rw [setN_outside]
      · exact H.mi_memval _ _ _ _ hf hp
      · by_cases h1 : ofs0 + delta < ofs
        · exact Or.inl h1
        · by_cases h2 : ofs + (bytes2.length : Int) ≤ ofs0 + delta
          · exact Or.inr (by omega)
          · exact (hout _ _ _ hf hp ⟨by omega, by omega⟩).elim
    · exact H.mi_memval _ _ _ _ hf hp

theorem storebytes_empty_inj :
    ∀ f m1 b1 ofs1 m1' m2 b2 ofs2 m2',
    mem_inj f m1 m2 →
    storebytes m1 b1 ofs1 [] = some m1' →
    storebytes m2 b2 ofs2 [] = some m2' →
    mem_inj f m1' m2' := by
  intro f m1 b1 ofs1 m1' m2 b2 ofs2 m2' H S1 S2
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · intro b0 b3 delta ofs k p hf0 hp
    exact perm_storebytes_1 S2 _ _ _ _
      (H.mi_perm _ _ _ _ _ _ hf0 (perm_storebytes_2 S1 _ _ _ _ hp))
  -- align
  · intro b0 b3 delta chunk ofs p hf0 hr
    exact H.mi_align _ _ _ chunk ofs p hf0
      (fun x hx => perm_storebytes_2 S1 _ _ _ _ (hr x hx))
  -- mem_contents
  · intro b0 ofs b3 delta hf0 hp
    have E : ∀ (c : Maps.PMap (ZMap memval)) p q,
        Maps.PMap.get p (Maps.PMap.set q (Maps.PMap.get q c) c) = Maps.PMap.get p c := by
      intro c p q
      rw [pmap_gsspec]
      split
      · rename_i h; rw [h.1]
      · rfl
    rw [storebytes_mem_contents S1, storebytes_mem_contents S2]
    simp only [setN]
    rw [E, E]
    exact H.mi_memval _ _ _ _ hf0 (perm_storebytes_2 S1 _ _ _ _ hp)

-- Lean: the contents of the memory returned by `alloc` (Rocq: `injection ALLOC`).
private theorem alloc_contents {m1 : mem} {lo hi : Int} {m2 : mem} {b : Values.block}
    (h : alloc m1 lo hi = (m2, b)) :
    m2.mem_contents = Maps.PMap.set m1.nextblock (Maps.ZMap.init Undef) m1.mem_contents := by
  rw [show m2 = (alloc m1 lo hi).1 by rw [h]]
  rfl

/-- Preservation of allocations -/
theorem alloc_right_inj :
    ∀ f m1 m2 lo hi b2 m2',
    mem_inj f m1 m2 →
    alloc m2 lo hi = (m2', b2) →
    mem_inj f m1 m2' := by
  intro f m1 m2 lo hi b2 m2' H ALLOC
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · intro b0 b3 delta ofs k p hf hp
    exact perm_alloc_1 ALLOC _ _ _ _ (H.mi_perm _ _ _ _ _ _ hf hp)
  -- align
  · intro b0 b3 delta chunk ofs p hf hr
    exact H.mi_align _ _ _ _ _ _ hf hr
  -- mem_contents
  · intro b0 ofs b3 delta hf hp
    have hv : valid_block m2 b3 := perm_valid_block _ _ _ _ _ (H.mi_perm _ _ _ _ _ _ hf hp)
    have hne : b3 ≠ m2.nextblock := fun e => by
      unfold valid_block at hv; rw [e] at hv; exact Nat.lt_irrefl _ hv
    rw [alloc_contents ALLOC, Maps.PMap.gso _ _ _ _ hne]
    exact H.mi_memval _ _ _ _ hf hp

theorem alloc_left_unmapped_inj :
    ∀ f m1 m2 lo hi m1' b1,
    mem_inj f m1 m2 →
    alloc m1 lo hi = (m1', b1) →
    f b1 = none →
    mem_inj f m1' m2 := by
  intro f m1 m2 lo hi m1' b1 H ALLOC hf
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · intro b0 b2 delta ofs k p hf0 hp
    have hne : b0 ≠ b1 := by
      intro e; rw [e, hf] at hf0; cases hf0
    exact H.mi_perm _ _ _ _ _ _ hf0 (perm_alloc_4 ALLOC _ _ _ _ hp hne)
  -- align
  · intro b0 b2 delta chunk ofs p hf0 hr
    have hne : b0 ≠ b1 := by
      intro e; rw [e, hf] at hf0; cases hf0
    exact H.mi_align _ _ _ chunk ofs p hf0
      (fun x hx => perm_alloc_4 ALLOC _ _ _ _ (hr x hx) hne)
  -- mem_contents
  · intro b0 ofs b2 delta hf0 hp
    have hne : b0 ≠ b1 := by
      intro e; rw [e, hf] at hf0; cases hf0
    have hne' : b0 ≠ m1.nextblock := by
      rw [← alloc_result ALLOC]; exact hne
    rw [alloc_contents ALLOC, Maps.PMap.gso _ _ _ _ hne']
    exact H.mi_memval _ _ _ _ hf0 (perm_alloc_4 ALLOC _ _ _ _ hp hne)

def inj_offset_aligned (delta : Int) (size : Int) : Prop :=
  ∀ chunk, size_chunk chunk ≤ size → (align_chunk chunk ∣ delta)

theorem alloc_left_mapped_inj :
    ∀ f m1 m2 lo hi m1' b1 b2 delta,
    mem_inj f m1 m2 →
    alloc m1 lo hi = (m1', b1) →
    valid_block m2 b2 →
    inj_offset_aligned delta (hi - lo) →
    (∀ ofs k p, lo ≤ ofs ∧ ofs < hi → perm m2 b2 (ofs + delta) k p) →
    f b1 = some (b2, delta) →
    mem_inj f m1' m2 := by
  intro f m1 m2 lo hi m1' b1 b2 delta H ALLOC _ hal hperm hf
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · intro b0 b3 delta0 ofs k p hf0 hp
    by_cases e : b0 = b1
    · subst e
      rw [hf] at hf0
      cases hf0
      exact hperm ofs k p (perm_alloc_3 ALLOC _ _ _ hp)
    · exact H.mi_perm _ _ _ _ _ _ hf0 (perm_alloc_4 ALLOC _ _ _ _ hp e)
  -- align
  · intro b0 b3 delta0 chunk ofs p hf0 hr
    by_cases e : b0 = b1
    · subst e
      rw [hf] at hf0
      cases hf0
      have hpos := size_chunk_pos chunk
      have h1 : lo ≤ ofs ∧ ofs < hi :=
        perm_alloc_3 ALLOC _ _ _ (hr ofs ⟨Int.le_refl _, by omega⟩)
      have h2 : lo ≤ ofs + size_chunk chunk - 1 ∧ ofs + size_chunk chunk - 1 < hi :=
        perm_alloc_3 ALLOC _ _ _ (hr _ ⟨by omega, by omega⟩)
      exact hal chunk (by omega)
    · exact H.mi_align _ _ _ chunk ofs p hf0
        (fun x hx => perm_alloc_4 ALLOC _ _ _ _ (hr x hx) e)
  -- mem_contents
  · intro b0 ofs b3 delta0 hf0 hp
    rw [alloc_contents ALLOC]
    by_cases e : b0 = b1
    · rw [e, alloc_result ALLOC, Maps.PMap.gss _ m1.nextblock_pos, Maps.ZMap.gi]
      exact memval_inject_undef _
    · have hne' : b0 ≠ m1.nextblock := by
        rw [← alloc_result ALLOC]; exact e
      rw [Maps.PMap.gso _ _ _ _ hne']
      exact H.mi_memval _ _ _ _ hf0 (perm_alloc_4 ALLOC _ _ _ _ hp e)

theorem free_left_inj :
    ∀ f m1 m2 b lo hi m1',
    mem_inj f m1 m2 →
    free m1 b lo hi = some m1' →
    mem_inj f m1' m2 := by
  intro f m1 m2 b lo hi m1' H FR
  have FREE := free_result FR
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · intro b1 b2 delta ofs k p hf hp
    exact H.mi_perm _ _ _ _ _ _ hf (perm_free_3 FR _ _ _ _ hp)
  -- align
  · intro b1 b2 delta chunk ofs p hf hr
    exact H.mi_align _ _ _ chunk ofs p hf
      (fun x hx => perm_free_3 FR _ _ _ _ (hr x hx))
  -- mem_contents
  · intro b1 ofs b2 delta hf hp
    have hp1 := perm_free_3 FR _ _ _ _ hp
    rw [FREE]
    exact H.mi_memval _ _ _ _ hf hp1

theorem free_right_inj :
    ∀ f m1 m2 b lo hi m2',
    mem_inj f m1 m2 →
    free m2 b lo hi = some m2' →
    (∀ b' delta ofs k p,
      f b' = some (b, delta) →
      perm m1 b' ofs k p → lo ≤ ofs + delta ∧ ofs + delta < hi → False) →
    mem_inj f m1 m2' := by
  intro f m1 m2 b lo hi m2' H FR hout
  have FREE := free_result FR
  have PERM : ∀ b1 b2 delta ofs k p,
      f b1 = some (b2, delta) →
      perm m1 b1 ofs k p → perm m2' b2 (ofs + delta) k p := by
    intro b1 b2 delta ofs k p hf hp
    apply perm_free_1 FR
    · by_cases e : b2 = b
      · subst e
        right
        have : ¬ (lo ≤ ofs + delta ∧ ofs + delta < hi) := fun h => hout _ _ _ _ _ hf hp h
        omega
      · exact Or.inl e
    · exact H.mi_perm _ _ _ _ _ _ hf hp
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · exact PERM
  -- align
  · intro b1 b2 delta chunk ofs p hf hr
    exact H.mi_align _ _ _ _ _ _ hf hr
  -- mem_contents
  · intro b1 ofs b2 delta hf hp
    rw [FREE]
    exact H.mi_memval _ _ _ _ hf hp

/-- Preservation of `drop_perm` operations. -/
theorem drop_unmapped_inj :
    ∀ f m1 m2 b lo hi p m1',
    mem_inj f m1 m2 →
    drop_perm m1 b lo hi p = some m1' →
    f b = none →
    mem_inj f m1' m2 := by
  intro f m1 m2 b lo hi p m1' H DR hf
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · intro b1 b2 delta ofs k p0 hf0 hp
    exact H.mi_perm _ _ _ _ _ _ hf0 (perm_drop_4 DR _ _ _ _ hp)
  -- align
  · intro b1 b2 delta chunk ofs p0 hf0 hr
    exact H.mi_align _ _ _ chunk ofs p0 hf0
      (fun x hx => perm_drop_4 DR _ _ _ _ (hr x hx))
  -- contents
  · intro b1 ofs b2 delta hf0 hp
    have E : m1'.mem_contents = m1.mem_contents := by
      unfold drop_perm at DR
      split at DR
      · cases DR; rfl
      · cases DR
    rw [E]
    exact H.mi_memval _ _ _ _ hf0 (perm_drop_4 DR _ _ _ _ hp)

theorem drop_mapped_inj :
    ∀ f m1 m2 b1 b2 delta lo hi p m1',
    mem_inj f m1 m2 →
    drop_perm m1 b1 lo hi p = some m1' →
    meminj_no_overlap f m1 →
    f b1 = some (b2, delta) →
    ∃ m2',
        drop_perm m2 b2 (lo + delta) (hi + delta) p = some m2'
     ∧ mem_inj f m1' m2' := by
  intro f m1 m2 b1 b2 delta lo hi p m1' H D1 NO hf
  have X : { m2' : mem // drop_perm m2 b2 (lo + delta) (hi + delta) p = some m2' } := by
    apply range_perm_drop_2
    intro ofs hofs
    have := perm_inj _ _ _ _ (ofs - delta) _ _ _ _ H
      (range_perm_drop_1 _ _ _ _ _ _ D1 (ofs - delta) ⟨by omega, by omega⟩) hf
    rwa [Int.sub_add_cancel] at this
  obtain ⟨m2', DROP⟩ := X
  refine ⟨m2', DROP, ⟨?_, ?_, ?_⟩⟩
  -- perm
  · intro b0 b3 delta0 ofs k p0 hf0 hp
    have hp1 := perm_drop_4 D1 _ _ _ _ hp
    have h3 : perm m2 b3 (ofs + delta0) k p0 := H.mi_perm _ _ _ _ _ _ hf0 hp1
    by_cases e : b1 = b0
    · -- b1 = b0
      subst e
      rw [hf] at hf0
      cases hf0
      by_cases h1 : ofs + delta < lo + delta
      · exact perm_drop_3 DROP _ _ _ _ (Or.inr (Or.inl h1)) h3
      · by_cases h2 : hi + delta ≤ ofs + delta
        · exact perm_drop_3 DROP _ _ _ _ (Or.inr (Or.inr h2)) h3
        · have po : perm_order p p0 :=
            perm_drop_2 D1 ofs k p0 ⟨by omega, by omega⟩ hp
          exact perm_implies _ _ _ _ _ _
            (perm_drop_1 DROP (ofs + delta) k ⟨by omega, by omega⟩) po
    · -- b1 <> b0
      apply perm_drop_3 DROP _ _ _ _ _ h3
      by_cases e3 : b3 = b2
      · by_cases h1 : ofs + delta0 < lo + delta
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : hi + delta ≤ ofs + delta0
          · exact Or.inr (Or.inr h2)
          · exfalso
            have P1 : perm m1 b1 (ofs + delta0 - delta) perm_kind.Max permission.Nonempty :=
              perm_cur_max _ _ _ _ (perm_implies _ _ _ _ _ _
                (range_perm_drop_1 _ _ _ _ _ _ D1 _ ⟨by omega, by omega⟩) (perm_any_N _))
            have P2 : perm m1 b0 ofs perm_kind.Max permission.Nonempty :=
              perm_max _ _ _ _ _ (perm_implies _ _ _ _ _ _ hp1 (perm_any_N _))
            rcases NO _ _ _ _ _ _ _ _ e hf hf0 P1 P2 with h | h
            · exact h e3.symm
            · omega
      · exact Or.inl e3
  -- align
  · intro b0 b3 delta0 chunk ofs p0 hf0 hr
    exact H.mi_align _ _ _ chunk ofs p0 hf0
      (fun x hx => perm_drop_4 D1 _ _ _ _ (hr x hx))
  -- memval
  · intro b0 ofs b3 delta0 hf0 hp
    have E1 : m1'.mem_contents = m1.mem_contents := by
      unfold drop_perm at D1
      split at D1
      · cases D1; rfl
      · cases D1
    have E2 : m2'.mem_contents = m2.mem_contents := by
      unfold drop_perm at DROP
      split at DROP
      · cases DROP; rfl
      · cases DROP
    rw [E1, E2]
    exact H.mi_memval _ _ _ _ hf0 (perm_drop_4 D1 _ _ _ _ hp)

theorem drop_outside_inj : ∀ f m1 m2 b lo hi p m2',
    mem_inj f m1 m2 →
    drop_perm m2 b lo hi p = some m2' →
    (∀ b' delta ofs' k p,
      f b' = some (b, delta) →
      perm m1 b' ofs' k p →
      lo ≤ ofs' + delta ∧ ofs' + delta < hi → False) →
    mem_inj f m1 m2' := by
  intro f m1 m2 b lo hi p m2' H D hout
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · intro b1 b2 delta ofs k p0 hf hp
    apply perm_drop_3 D _ _ _ _ _ (H.mi_perm _ _ _ _ _ _ hf hp)
    by_cases e : b2 = b
    · subst e
      right
      by_cases h1 : ofs + delta < lo
      · exact Or.inl h1
      · by_cases h2 : hi ≤ ofs + delta
        · exact Or.inr h2
        · exact (hout _ _ _ _ _ hf hp ⟨by omega, by omega⟩).elim
    · exact Or.inl e
  -- align
  · intro b1 b2 delta chunk ofs p0 hf hr
    exact H.mi_align _ _ _ _ _ _ hf hr
  -- contents
  · intro b1 ofs b2 delta hf hp
    have E : m2'.mem_contents = m2.mem_contents := by
      unfold drop_perm at D
      split at D
      · cases D; rfl
      · cases D
    rw [E]
    exact H.mi_memval _ _ _ _ hf hp

/-! # Memory extensions -/

/-- A store `m2` extends a store `m1` if `m2` can be obtained from `m1`
  by increasing the sizes of the memory blocks of `m1` (decreasing
  the low bounds, increasing the high bounds), and replacing some of
  the `Vundef` values stored in `m1` by more defined values stored
  in `m2` at the same locations. -/
structure extends' (m1 m2 : mem) : Prop where
  mk_extends ::
  mext_next : nextblock m1 = nextblock m2
  mext_inj : mem_inj Values.inject_id m1 m2
  mext_perm_inv :
    ∀ b ofs k p,
    perm m2 b ofs k p →
    perm m1 b ofs k p ∨ ¬ perm m1 b ofs perm_kind.Max permission.Nonempty

-- Lean: Rocq's record projections are unqualified (`mext_next0`, ... after `inv`).
export extends' (mext_next mext_inj mext_perm_inv)

-- Lean: `extends` is a Lean keyword; the definition keeps its Rocq name as `«extends»`.
abbrev «extends» := extends'

theorem extends_refl :
    ∀ m, «extends» m m := by
  intro m
  refine ⟨rfl, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro b1 b2 delta ofs k p hf hp
    simp only [Values.inject_id, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    rwa [_root_.Int.add_zero]
  · intro b1 b2 delta chunk ofs p hf _
    simp only [Values.inject_id, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact Int.dvd_zero _
  · intro b1 ofs b2 delta hf _
    simp only [Values.inject_id, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    rw [_root_.Int.add_zero]
    exact memval_lessdef_refl _
  · intro b ofs k p hp
    exact Or.inl hp

-- Lean: `inject_id b1 = Some (b2, delta)` inverted (Rocq: `unfold inject_id in H; inv H`).
private theorem inject_id_inv {b1 b2 : Values.block} {delta : Int}
    (h : Values.inject_id b1 = some (b2, delta)) : b2 = b1 ∧ delta = 0 := by
  simp only [Values.inject_id, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem load_extends :
    ∀ chunk m1 m2 b ofs v1,
    «extends» m1 m2 →
    load chunk m1 b ofs = some v1 →
    ∃ v2, load chunk m2 b ofs = some v2 ∧ Val.lessdef v1 v2 := by
  intro chunk m1 m2 b ofs v1 H hl
  obtain ⟨v2, A, B⟩ := load_inj _ _ _ _ _ _ b 0 _ H.mext_inj hl rfl
  rw [_root_.Int.add_zero] at A
  exact ⟨v2, A, (Values.val_inject_id _ _).1 B⟩

theorem loadv_extends :
    ∀ chunk m1 m2 addr1 addr2 v1,
    «extends» m1 m2 →
    loadv chunk m1 addr1 = some v1 →
    Val.lessdef addr1 addr2 →
    ∃ v2, loadv chunk m2 addr2 = some v2 ∧ Val.lessdef v1 v2 := by
  intro chunk m1 m2 addr1 addr2 v1 H hl hd
  cases hd with
  | lessdef_refl =>
      cases addr1 with
      | Vptr b ofs => exact load_extends _ _ _ _ _ _ H hl
      | _ => cases hl
  | lessdef_undef => cases hl

theorem loadbytes_extends :
    ∀ m1 m2 b ofs len bytes1,
    «extends» m1 m2 →
    loadbytes m1 b ofs len = some bytes1 →
    ∃ bytes2, loadbytes m2 b ofs len = some bytes2
              ∧ list_forall2 memval_lessdef bytes1 bytes2 := by
  intro m1 m2 b ofs len bytes1 H hl
  have := loadbytes_inj _ _ _ _ _ _ b 0 _ H.mext_inj hl rfl
  rw [_root_.Int.add_zero] at this
  exact this

theorem store_within_extends :
    ∀ chunk m1 m2 b ofs v1 m1' v2,
    «extends» m1 m2 →
    store chunk m1 b ofs v1 = some m1' →
    Val.lessdef v1 v2 →
    ∃ m2',
       store chunk m2 b ofs v2 = some m2'
    ∧ «extends» m1' m2' := by
  intro chunk m1 m2 b ofs v1 m1' v2 H ST hd
  obtain ⟨m2', A, B⟩ := store_mapped_inj _ _ _ _ _ _ _ _ b 0 v2 H.mext_inj ST
    (by
      intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne h1 h2 _ _
      obtain ⟨rfl, rfl⟩ := inject_id_inv h1
      obtain ⟨rfl, rfl⟩ := inject_id_inv h2
      exact Or.inl hne)
    rfl ((Values.val_inject_id _ _).2 hd)
  rw [_root_.Int.add_zero] at A
  refine ⟨m2', A, ⟨?_, B, ?_⟩⟩
  · rw [nextblock_store ST, nextblock_store A]
    exact H.mext_next
  · intro b0 ofs0 k p hp
    rcases H.mext_perm_inv _ _ _ _ (perm_store_2 A _ _ _ _ hp) with h | h
    · exact Or.inl (perm_store_1 ST _ _ _ _ h)
    · exact Or.inr (fun h' => h (perm_store_2 ST _ _ _ _ h'))

theorem store_outside_extends :
    ∀ chunk m1 m2 b ofs v m2',
    «extends» m1 m2 →
    store chunk m2 b ofs v = some m2' →
    (∀ ofs', perm m1 b ofs' Cur Readable → ofs ≤ ofs' ∧ ofs' < ofs + size_chunk chunk → False) →
    «extends» m1 m2' := by
  intro chunk m1 m2 b ofs v m2' H ST hout
  refine ⟨?_, ?_, ?_⟩
  · rw [nextblock_store ST]; exact H.mext_next
  · refine store_outside_inj _ _ _ _ _ _ _ _ H.mext_inj ?_ ST
    intro b' delta ofs' hf hp hr
    obtain ⟨rfl, rfl⟩ := inject_id_inv hf
    exact hout ofs' hp ⟨by omega, by omega⟩
  · intro b0 ofs0 k p hp
    exact H.mext_perm_inv _ _ _ _ (perm_store_2 ST _ _ _ _ hp)

theorem storev_extends :
    ∀ chunk m1 m2 addr1 v1 m1' addr2 v2,
    «extends» m1 m2 →
    storev chunk m1 addr1 v1 = some m1' →
    Val.lessdef addr1 addr2 →
    Val.lessdef v1 v2 →
    ∃ m2',
       storev chunk m2 addr2 v2 = some m2'
    ∧ «extends» m1' m2' := by
  intro chunk m1 m2 addr1 v1 m1' addr2 v2 H hs ha hv
  cases ha with
  | lessdef_refl =>
      cases addr1 with
      | Vptr b ofs => exact store_within_extends _ _ _ _ _ _ _ _ H hs hv
      | _ => cases hs
  | lessdef_undef => cases hs

theorem storebytes_within_extends :
    ∀ m1 m2 b ofs bytes1 m1' bytes2,
    «extends» m1 m2 →
    storebytes m1 b ofs bytes1 = some m1' →
    list_forall2 memval_lessdef bytes1 bytes2 →
    ∃ m2',
       storebytes m2 b ofs bytes2 = some m2'
    ∧ «extends» m1' m2' := by
  intro m1 m2 b ofs bytes1 m1' bytes2 H ST hb
  obtain ⟨m2', A, B⟩ := storebytes_mapped_inj _ _ _ _ _ _ _ b 0 bytes2 H.mext_inj ST
    (by
      intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne h1 h2 _ _
      obtain ⟨rfl, rfl⟩ := inject_id_inv h1
      obtain ⟨rfl, rfl⟩ := inject_id_inv h2
      exact Or.inl hne)
    rfl hb
  rw [_root_.Int.add_zero] at A
  refine ⟨m2', A, ⟨?_, B, ?_⟩⟩
  · rw [nextblock_storebytes ST, nextblock_storebytes A]
    exact H.mext_next
  · intro b0 ofs0 k p hp
    rcases H.mext_perm_inv _ _ _ _ (perm_storebytes_2 A _ _ _ _ hp) with h | h
    · exact Or.inl (perm_storebytes_1 ST _ _ _ _ h)
    · exact Or.inr (fun h' => h (perm_storebytes_2 ST _ _ _ _ h'))

theorem storebytes_outside_extends :
    ∀ m1 m2 b ofs bytes2 m2',
    «extends» m1 m2 →
    storebytes m2 b ofs bytes2 = some m2' →
    (∀ ofs', perm m1 b ofs' Cur Readable → ofs ≤ ofs' ∧ ofs' < ofs + (bytes2.length : Int) → False) →
    «extends» m1 m2' := by
  intro m1 m2 b ofs bytes2 m2' H ST hout
  refine ⟨?_, ?_, ?_⟩
  · rw [nextblock_storebytes ST]; exact H.mext_next
  · refine storebytes_outside_inj _ _ _ _ _ _ _ H.mext_inj ?_ ST
    intro b' delta ofs' hf hp hr
    obtain ⟨rfl, rfl⟩ := inject_id_inv hf
    exact hout ofs' hp ⟨by omega, by omega⟩
  · intro b0 ofs0 k p hp
    exact H.mext_perm_inv _ _ _ _ (perm_storebytes_2 ST _ _ _ _ hp)

theorem alloc_extends :
    ∀ m1 m2 lo1 hi1 b m1' lo2 hi2,
    «extends» m1 m2 →
    alloc m1 lo1 hi1 = (m1', b) →
    lo2 ≤ lo1 → hi1 ≤ hi2 →
    ∃ m2',
       alloc m2 lo2 hi2 = (m2', b)
    ∧ «extends» m1' m2' := by
  intro m1 m2 lo1 hi1 b m1' lo2 hi2 H AL hlo hhi
  rcases ALLOC : alloc m2 lo2 hi2 with ⟨m2', b'⟩
  have hb : b' = b := by
    rw [alloc_result AL, alloc_result ALLOC, H.mext_next]
  subst hb
  refine ⟨m2', rfl, ⟨?_, ?_, ?_⟩⟩
  · rw [nextblock_alloc AL, nextblock_alloc ALLOC, H.mext_next]
  · refine alloc_left_mapped_inj _ m1 m2' lo1 hi1 m1' b' b' 0
      (alloc_right_inj _ _ _ _ _ _ _ H.mext_inj ALLOC) AL (valid_new_block ALLOC)
      (fun _ _ => Int.dvd_zero _) ?_ rfl
    intro ofs k p hr
    rw [_root_.Int.add_zero]
    exact perm_implies _ _ _ _ _ _
      (perm_alloc_2 ALLOC _ _ ⟨by omega, by omega⟩) (perm_F_any _)
  · intro b0 ofs k p hp
    have h1 := perm_alloc_inv ALLOC _ _ _ _ hp
    have PERM := perm_alloc_inv AL b0 ofs perm_kind.Max permission.Nonempty
    by_cases hb : b0 = b'
    · subst hb
      by_cases hr : lo1 ≤ ofs ∧ ofs < hi1
      · exact Or.inl (perm_implies _ _ _ _ _ _ (perm_alloc_2 AL _ _ hr) (perm_F_any _))
      · right
        intro h
        have := PERM h
        rw [if_pos rfl] at this
        exact hr this
    · rw [if_neg hb] at h1
      rcases H.mext_perm_inv _ _ _ _ h1 with h | h
      · exact Or.inl (perm_alloc_1 AL _ _ _ _ h)
      · exact Or.inr (fun h' => h (perm_alloc_4 AL _ _ _ _ h' hb))

theorem free_left_extends :
    ∀ m1 m2 b lo hi m1',
    «extends» m1 m2 →
    free m1 b lo hi = some m1' →
    «extends» m1' m2 := by
  intro m1 m2 b lo hi m1' H FR
  refine ⟨?_, ?_, ?_⟩
  · rw [nextblock_free FR]; exact H.mext_next
  · exact free_left_inj _ _ _ _ _ _ _ H.mext_inj FR
  · intro b0 ofs k p hp
    rcases H.mext_perm_inv _ _ _ _ hp with A | A
    · rcases perm_free_inv FR _ _ _ _ A with ⟨rfl, B⟩ | A
      · exact Or.inr (perm_free_2 FR _ _ _ B)
      · exact Or.inl A
    · exact Or.inr (fun h => A (perm_free_3 FR _ _ _ _ h))

theorem free_right_extends :
    ∀ m1 m2 b lo hi m2',
    «extends» m1 m2 →
    free m2 b lo hi = some m2' →
    (∀ ofs k p, perm m1 b ofs k p → lo ≤ ofs ∧ ofs < hi → False) →
    «extends» m1 m2' := by
  intro m1 m2 b lo hi m2' H FR hout
  refine ⟨?_, ?_, ?_⟩
  · rw [nextblock_free FR]; exact H.mext_next
  · refine free_right_inj _ _ _ _ _ _ _ H.mext_inj FR ?_
    intro b' delta ofs k p hf hp hr
    obtain ⟨rfl, rfl⟩ := inject_id_inv hf
    exact hout ofs k p hp ⟨by omega, by omega⟩
  · intro b0 ofs k p hp
    exact H.mext_perm_inv _ _ _ _ (perm_free_3 FR _ _ _ _ hp)

theorem free_parallel_extends :
    ∀ m1 m2 b lo hi m1',
    «extends» m1 m2 →
    free m1 b lo hi = some m1' →
    ∃ m2',
       free m2 b lo hi = some m2'
    ∧ «extends» m1' m2' := by
  intro m1 m2 b lo hi m1' H FR
  have X : { m2' : mem // free m2 b lo hi = some m2' } := by
    apply range_perm_free
    intro ofs hofs
    have := perm_inj _ _ _ b ofs _ _ b 0 H.mext_inj (free_range_perm FR ofs hofs) rfl
    rwa [_root_.Int.add_zero] at this
  obtain ⟨m2', FREE⟩ := X
  refine ⟨m2', FREE, ⟨?_, ?_, ?_⟩⟩
  · rw [nextblock_free FR, nextblock_free FREE]; exact H.mext_next
  · refine free_right_inj _ m1' _ _ _ _ _ (free_left_inj _ _ _ _ _ _ _ H.mext_inj FR) FREE ?_
    intro b' delta ofs k p hf hp hr
    obtain ⟨rfl, rfl⟩ := inject_id_inv hf
    exact perm_free_2 FR ofs k p ⟨by omega, by omega⟩ hp
  · intro b0 ofs k p hp
    rcases H.mext_perm_inv _ _ _ _ (perm_free_3 FREE _ _ _ _ hp) with A | A
    · rcases perm_free_inv FR _ _ _ _ A with ⟨rfl, B⟩ | A
      · exact Or.inr (perm_free_2 FR _ _ _ B)
      · exact Or.inl A
    · exact Or.inr (fun h => A (perm_free_3 FR _ _ _ _ h))

theorem valid_block_extends :
    ∀ m1 m2 b,
    «extends» m1 m2 →
    (valid_block m1 b ↔ valid_block m2 b) := by
  intro m1 m2 b H
  unfold valid_block
  rw [H.mext_next]

theorem perm_extends :
    ∀ m1 m2 b ofs k p,
    «extends» m1 m2 → perm m1 b ofs k p → perm m2 b ofs k p := by
  intro m1 m2 b ofs k p H hp
  have := perm_inj _ _ _ _ _ _ _ b 0 H.mext_inj hp rfl
  rwa [_root_.Int.add_zero] at this

theorem perm_extends_inv :
    ∀ m1 m2 b ofs k p,
    «extends» m1 m2 → perm m2 b ofs k p → perm m1 b ofs k p ∨ ¬ perm m1 b ofs perm_kind.Max permission.Nonempty := by
  intro m1 m2 b ofs k p H hp
  exact H.mext_perm_inv _ _ _ _ hp

theorem valid_access_extends :
    ∀ m1 m2 chunk b ofs p,
    «extends» m1 m2 → valid_access m1 chunk b ofs p → valid_access m2 chunk b ofs p := by
  intro m1 m2 chunk b ofs p H hv
  have := valid_access_inj _ _ _ _ b 0 _ _ _ H.mext_inj rfl hv
  rwa [_root_.Int.add_zero] at this

theorem valid_pointer_extends :
    ∀ m1 m2 b ofs,
    «extends» m1 m2 → valid_pointer m1 b ofs = true → valid_pointer m2 b ofs = true := by
  intro m1 m2 b ofs H hv
  rw [valid_pointer_valid_access] at *
  exact valid_access_extends _ _ _ _ _ _ H hv

theorem weak_valid_pointer_extends :
    ∀ m1 m2 b ofs,
    «extends» m1 m2 →
    weak_valid_pointer m1 b ofs = true → weak_valid_pointer m2 b ofs = true := by
  intro m1 m2 b ofs H
  rw [weak_valid_pointer_spec, weak_valid_pointer_spec]
  intro h
  rcases h with h | h
  · exact Or.inl (valid_pointer_extends _ _ _ _ H h)
  · exact Or.inr (valid_pointer_extends _ _ _ _ H h)

/-! # Memory injections -/

/-- A memory state `m1` injects into another memory state `m2` via the
  memory injection `f` if the following conditions hold:
- each access in `m2` that corresponds to a valid access in `m1`
  is itself valid;
- the memory value associated in `m1` to an accessible address
  must inject into `m2`'s memory value at the corersponding address;
- unallocated blocks in `m1` must be mapped to `None` by `f`;
- if `f b = Some(b', delta)`, `b'` must be valid in `m2`;
- distinct blocks in `m1` are mapped to non-overlapping sub-blocks in `m2`;
- the sizes of `m2`'s blocks are representable with unsigned machine integers;
- pointers that could be represented using unsigned machine integers remain
  representable after the injection. -/
structure inject' (f : meminj) (m1 m2 : mem) : Prop where
  mk_inject ::
  mi_inj :
    mem_inj f m1 m2
  mi_freeblocks :
    ∀ b, ¬ (valid_block m1 b) → f b = none
  mi_mappedblocks :
    ∀ b b' delta, f b = some (b', delta) → valid_block m2 b'
  mi_no_overlap :
    meminj_no_overlap f m1
  mi_representable :
    ∀ b b' delta (ofs : Ptrofs),
    f b = some (b', delta) →
    perm m1 b (Ptrofs.unsigned ofs) perm_kind.Max permission.Nonempty ∨ perm m1 b (Ptrofs.unsigned ofs - 1) perm_kind.Max permission.Nonempty →
    delta ≥ 0 ∧ 0 ≤ Ptrofs.unsigned ofs + delta ∧ Ptrofs.unsigned ofs + delta ≤ Ptrofs.max_unsigned
  mi_perm_inv :
    ∀ b1 ofs b2 delta k p,
    f b1 = some (b2, delta) →
    perm m2 b2 (ofs + delta) k p →
    perm m1 b1 ofs k p ∨ ¬ perm m1 b1 ofs perm_kind.Max permission.Nonempty

-- Lean: Rocq uses the fields unqualified.
export inject' (mi_inj mi_freeblocks mi_mappedblocks mi_no_overlap mi_representable mi_perm_inv)

abbrev inject := inject'

-- Rocq: Local Hint Resolve mi_mappedblocks: mem.

/-- Preservation of access validity and pointer validity -/
theorem valid_block_inject_1 :
    ∀ f m1 m2 b1 b2 delta,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    valid_block m1 b1 := by
  intro f m1 m2 b1 b2 delta hf H
  by_cases hv : valid_block m1 b1
  · exact hv
  · rw [H.mi_freeblocks b1 hv] at hf; cases hf

theorem valid_block_inject_2 :
    ∀ f m1 m2 b1 b2 delta,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    valid_block m2 b2 := by
  intro f m1 m2 b1 b2 delta hf H
  exact H.mi_mappedblocks _ _ _ hf

-- Rocq: Local Hint Resolve valid_block_inject_1 valid_block_inject_2: mem.

theorem perm_inject :
    ∀ f m1 m2 b1 b2 delta ofs k p,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    perm m1 b1 ofs k p → perm m2 b2 (ofs + delta) k p := by
  intro f m1 m2 b1 b2 delta ofs k p hf H hp
  exact perm_inj _ _ _ _ _ _ _ _ _ H.mi_inj hp hf

theorem perm_inject_inv :
    ∀ f m1 m2 b1 ofs b2 delta k p,
    inject f m1 m2 →
    f b1 = some (b2, delta) →
    perm m2 b2 (ofs + delta) k p →
    perm m1 b1 ofs k p ∨ ¬ perm m1 b1 ofs perm_kind.Max permission.Nonempty := by
  intro f m1 m2 b1 ofs b2 delta k p H hf hp
  exact H.mi_perm_inv _ _ _ _ _ _ hf hp

theorem range_perm_inject :
    ∀ f m1 m2 b1 b2 delta lo hi k p,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    range_perm m1 b1 lo hi k p → range_perm m2 b2 (lo + delta) (hi + delta) k p := by
  intro f m1 m2 b1 b2 delta lo hi k p hf H hr
  exact range_perm_inj _ _ _ _ _ _ _ _ _ _ H.mi_inj hr hf

theorem valid_access_inject :
    ∀ f m1 m2 chunk b1 ofs b2 delta p,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    valid_access m1 chunk b1 ofs p →
    valid_access m2 chunk b2 (ofs + delta) p := by
  intro f m1 m2 chunk b1 ofs b2 delta p hf H hv
  exact valid_access_inj _ _ _ _ _ _ _ _ _ H.mi_inj hf hv

theorem valid_pointer_inject :
    ∀ f m1 m2 b1 ofs b2 delta,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    valid_pointer m1 b1 ofs = true →
    valid_pointer m2 b2 (ofs + delta) = true := by
  intro f m1 m2 b1 ofs b2 delta hf H hv
  rw [valid_pointer_valid_access] at hv ⊢
  exact valid_access_inject _ _ _ _ _ _ _ _ _ hf H hv

theorem weak_valid_pointer_inject :
    ∀ f m1 m2 b1 ofs b2 delta,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    weak_valid_pointer m1 b1 ofs = true →
    weak_valid_pointer m2 b2 (ofs + delta) = true := by
  intro f m1 m2 b1 ofs b2 delta hf H hv
  rw [weak_valid_pointer_spec] at hv ⊢
  rw [show ofs + delta - 1 = (ofs - 1) + delta by omega]
  exact hv.imp (valid_pointer_inject _ _ _ _ _ _ _ hf H) (valid_pointer_inject _ _ _ _ _ _ _ hf H)

-- Lean: Rocq's `Ptrofs.unsigned_range_2` (lib/Integers, still a placeholder).
private theorem ptrofs_unsigned_range_2 (x : Ptrofs) :
    0 ≤ Ptrofs.unsigned x ∧ Ptrofs.unsigned x ≤ Ptrofs.max_unsigned := by
  have := x.isLt
  simp only [Ptrofs.unsigned, Wrd.unsigned, Ptrofs.max_unsigned, Wrd.max_unsigned, Wrd.modulus,
    Coqlib.two_power_nat]
  omega

-- Lean: Rocq's `Ptrofs.unsigned_repr` (lib/Integers, still a placeholder).
private theorem ptrofs_unsigned_repr (z : Int) (h : 0 ≤ z ∧ z ≤ Ptrofs.max_unsigned) :
    Ptrofs.unsigned (Ptrofs.repr z) = z := by
  simp only [Ptrofs.max_unsigned, Wrd.max_unsigned, Wrd.modulus, Coqlib.two_power_nat] at h
  simp only [Ptrofs.unsigned, Wrd.unsigned, Ptrofs.repr, Wrd.repr, BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt h.1 (by omega)]
  omega

-- Lean: Rocq unfolds `Ptrofs.add` (`repr (unsigned x + unsigned y)`) and rewrites with
-- `Ptrofs.unsigned_repr`; here `Ptrofs.add` is the `BitVec` addition.
private theorem ptrofs_unsigned_add_repr (ofs : Ptrofs) (delta : Int)
    (h1 : 0 ≤ delta) (h2 : Ptrofs.unsigned ofs + delta ≤ Ptrofs.max_unsigned) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta)) = Ptrofs.unsigned ofs + delta := by
  have R := ptrofs_unsigned_range_2 ofs
  have E := ptrofs_unsigned_repr delta ⟨h1, by omega⟩
  simp only [Ptrofs.max_unsigned, Wrd.max_unsigned, Wrd.modulus, Coqlib.two_power_nat] at h2 R
  simp only [Ptrofs.unsigned, Wrd.unsigned, Ptrofs.add, Wrd.add, BitVec.toNat_add] at h2 R E ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The following lemmas establish the absence of machine integer overflow
  during address computations. -/
theorem address_inject_gen :
    ∀ f m1 m2 b1 (ofs1 : Ptrofs) b2 delta p,
    inject f m1 m2 →
    perm m1 b1 (Ptrofs.unsigned ofs1) Cur p ∨ perm m1 b1 (Ptrofs.unsigned ofs1 - 1) Cur p →
    f b1 = some (b2, delta) →
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta)) = Ptrofs.unsigned ofs1 + delta := by
  intro f m1 m2 b1 ofs1 b2 delta p H hp hf
  have hp' : perm m1 b1 (Ptrofs.unsigned ofs1) perm_kind.Max permission.Nonempty
      ∨ perm m1 b1 (Ptrofs.unsigned ofs1 - 1) perm_kind.Max permission.Nonempty :=
    hp.imp (fun h => perm_implies _ _ _ _ _ _ (perm_cur_max _ _ _ _ h) (perm_any_N _))
      (fun h => perm_implies _ _ _ _ _ _ (perm_cur_max _ _ _ _ h) (perm_any_N _))
  obtain ⟨A, B, C⟩ := H.mi_representable _ _ _ _ hf hp'
  exact ptrofs_unsigned_add_repr ofs1 delta (by omega) C

theorem address_inject :
    ∀ f m1 m2 b1 (ofs1 : Ptrofs) b2 delta p,
    inject f m1 m2 →
    perm m1 b1 (Ptrofs.unsigned ofs1) Cur p →
    f b1 = some (b2, delta) →
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta)) = Ptrofs.unsigned ofs1 + delta := by
  intro f m1 m2 b1 ofs1 b2 delta p H hp hf
  exact address_inject_gen _ _ _ _ _ _ _ _ H (Or.inl hp) hf

theorem address_inject_1 :
    ∀ f m1 m2 b1 (ofs1 : Ptrofs) b2 delta p,
    inject f m1 m2 →
    perm m1 b1 (Ptrofs.unsigned ofs1 - 1) Cur p →
    f b1 = some (b2, delta) →
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta)) = Ptrofs.unsigned ofs1 + delta := by
  intro f m1 m2 b1 ofs1 b2 delta p H hp hf
  have hp' : perm m1 b1 (Ptrofs.unsigned ofs1 - 1) perm_kind.Max permission.Nonempty :=
    perm_implies _ _ _ _ _ _ (perm_cur_max _ _ _ _ hp) (perm_any_N _)
  obtain ⟨A, B, C⟩ := H.mi_representable _ _ _ _ hf (Or.inr hp')
  exact ptrofs_unsigned_add_repr ofs1 delta (by omega) C

theorem address_inject' :
    ∀ f m1 m2 chunk b1 (ofs1 : Ptrofs) b2 delta,
    inject f m1 m2 →
    valid_access m1 chunk b1 (Ptrofs.unsigned ofs1) permission.Nonempty →
    f b1 = some (b2, delta) →
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta)) = Ptrofs.unsigned ofs1 + delta := by
  intro f m1 m2 chunk b1 ofs1 b2 delta H hv hf
  have := size_chunk_pos chunk
  exact address_inject _ _ _ _ _ _ _ _ H (hv.1 _ ⟨Int.le_refl _, by omega⟩) hf

theorem weak_valid_pointer_inject_no_overflow :
    ∀ f m1 m2 b (ofs : Ptrofs) b' delta,
    inject f m1 m2 →
    weak_valid_pointer m1 b (Ptrofs.unsigned ofs) = true →
    f b = some (b', delta) →
    0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta)
      ∧ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤ Ptrofs.max_unsigned := by
  intro f m1 m2 b ofs b' delta H hw hf
  rw [weak_valid_pointer_spec, valid_pointer_nonempty_perm, valid_pointer_nonempty_perm] at hw
  obtain ⟨A, B, C⟩ := H.mi_representable _ _ _ _ hf
    (hw.imp (perm_cur_max _ _ _ _) (perm_cur_max _ _ _ _))
  have R := ptrofs_unsigned_range_2 ofs
  rw [ptrofs_unsigned_repr delta ⟨by omega, by omega⟩]
  omega

theorem valid_pointer_inject_no_overflow :
    ∀ f m1 m2 b (ofs : Ptrofs) b' delta,
    inject f m1 m2 →
    valid_pointer m1 b (Ptrofs.unsigned ofs) = true →
    f b = some (b', delta) →
    0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta)
      ∧ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤ Ptrofs.max_unsigned := by
  intro f m1 m2 b ofs b' delta H hv hf
  exact weak_valid_pointer_inject_no_overflow _ _ _ _ _ _ _ H (valid_pointer_implies _ _ _ hv) hf

theorem valid_pointer_inject_val :
    ∀ f m1 m2 b (ofs : Ptrofs) b' ofs',
    inject f m1 m2 →
    valid_pointer m1 b (Ptrofs.unsigned ofs) = true →
    Val.inject f (.Vptr b ofs) (.Vptr b' ofs') →
    valid_pointer m2 b' (Ptrofs.unsigned ofs') = true := by
  intro f m1 m2 b ofs b' ofs' H hv hi
  cases hi with
  | inject_ptr _ _ _ _ delta hf ho =>
      subst ho
      have hv' := hv
      rw [valid_pointer_valid_access] at hv'
      rw [address_inject' _ _ _ _ _ _ _ _ H hv' hf]
      exact valid_pointer_inject _ _ _ _ _ _ _ hf H hv

theorem weak_valid_pointer_inject_val :
    ∀ f m1 m2 b (ofs : Ptrofs) b' ofs',
    inject f m1 m2 →
    weak_valid_pointer m1 b (Ptrofs.unsigned ofs) = true →
    Val.inject f (.Vptr b ofs) (.Vptr b' ofs') →
    weak_valid_pointer m2 b' (Ptrofs.unsigned ofs') = true := by
  intro f m1 m2 b ofs b' ofs' H hw hi
  cases hi with
  | inject_ptr _ _ _ _ delta hf ho =>
      subst ho
      have W := weak_valid_pointer_inject _ _ _ _ _ _ _ hf H hw
      rw [weak_valid_pointer_spec, valid_pointer_nonempty_perm, valid_pointer_nonempty_perm] at hw
      obtain ⟨A, B, C⟩ := H.mi_representable _ _ _ _ hf
        (hw.imp (perm_cur_max _ _ _ _) (perm_cur_max _ _ _ _))
      rw [ptrofs_unsigned_add_repr ofs delta (by omega) C]
      exact W

theorem inject_no_overlap :
    ∀ f m1 m2 b1 b2 b1' b2' delta1 delta2 ofs1 ofs2,
    inject f m1 m2 →
    b1 ≠ b2 →
    f b1 = some (b1', delta1) →
    f b2 = some (b2', delta2) →
    perm m1 b1 ofs1 perm_kind.Max permission.Nonempty →
    perm m1 b2 ofs2 perm_kind.Max permission.Nonempty →
    b1' ≠ b2' ∨ ofs1 + delta1 ≠ ofs2 + delta2 := by
  intro f m1 m2 b1 b2 b1' b2' delta1 delta2 ofs1 ofs2 H hne hf1 hf2 hp1 hp2
  exact H.mi_no_overlap _ _ _ _ _ _ _ _ hne hf1 hf2 hp1 hp2

theorem different_pointers_inject :
    ∀ f m m' b1 (ofs1 : Ptrofs) b2 (ofs2 : Ptrofs) b1' delta1 b2' delta2,
    inject f m m' →
    b1 ≠ b2 →
    valid_pointer m b1 (Ptrofs.unsigned ofs1) = true →
    valid_pointer m b2 (Ptrofs.unsigned ofs2) = true →
    f b1 = some (b1', delta1) →
    f b2 = some (b2', delta2) →
    b1' ≠ b2' ∨
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠
    Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2)) := by
  intro f m m' b1 ofs1 b2 ofs2 b1' delta1 b2' delta2 H hne hv1 hv2 hf1 hf2
  rw [valid_pointer_valid_access] at hv1 hv2
  rw [address_inject' _ _ _ _ _ _ _ _ H hv1 hf1, address_inject' _ _ _ _ _ _ _ _ H hv2 hf2]
  have hs : size_chunk .Mint8unsigned = 1 := rfl
  exact H.mi_no_overlap _ _ _ _ _ _ _ _ hne hf1 hf2
    (perm_cur_max _ _ _ _ (hv1.1 _ ⟨Int.le_refl _, by omega⟩))
    (perm_cur_max _ _ _ _ (hv2.1 _ ⟨Int.le_refl _, by omega⟩))

theorem disjoint_or_equal_inject :
    ∀ f m m' b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 sz,
    inject f m m' →
    f b1 = some (b1', delta1) →
    f b2 = some (b2', delta2) →
    range_perm m b1 ofs1 (ofs1 + sz) perm_kind.Max permission.Nonempty →
    range_perm m b2 ofs2 (ofs2 + sz) perm_kind.Max permission.Nonempty →
    sz > 0 →
    b1 ≠ b2 ∨ ofs1 = ofs2 ∨ ofs1 + sz ≤ ofs2 ∨ ofs2 + sz ≤ ofs1 →
    b1' ≠ b2' ∨ ofs1 + delta1 = ofs2 + delta2
               ∨ ofs1 + delta1 + sz ≤ ofs2 + delta2
               ∨ ofs2 + delta2 + sz ≤ ofs1 + delta1 := by
  intro f m m' b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 sz H hf1 hf2 hr1 hr2 hsz hc
  by_cases e : b1 = b2
  · subst e
    rw [hf1] at hf2
    cases hf2
    rcases hc with hc | hc
    · exact absurd rfl hc
    · right; omega
  · by_cases e' : b1' = b2'
    · subst e'
      right; right
      apply Intv.range_disjoint' (ofs1 + delta1, ofs1 + delta1 + sz)
        (ofs2 + delta2, ofs2 + delta2 + sz) _ (by simp only; omega) (by simp only; omega)
      intro x hx1 hx2
      simp only [Intv.In] at hx1 hx2
      rcases H.mi_no_overlap _ _ _ _ _ _ (x - delta1) (x - delta2) e hf1 hf2
          (hr1 _ ⟨by omega, by omega⟩) (hr2 _ ⟨by omega, by omega⟩) with h | h
      · exact h rfl
      · omega
    · exact Or.inl e'

theorem aligned_area_inject :
    ∀ f m m' b ofs al sz b' delta,
    inject f m m' →
    al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8 → sz > 0 →
    (al ∣ sz) →
    range_perm m b ofs (ofs + sz) Cur permission.Nonempty →
    (al ∣ ofs) →
    f b = some (b', delta) →
    (al ∣ ofs + delta) := by
  intro f m m' b ofs al sz b' delta H hal hsz hdiv hr hofs hf
  have Q : al ≤ sz := Int.le_of_dvd hsz hdiv
  obtain ⟨chunk, A, B⟩ : ∃ chunk, al = align_chunk chunk ∧ al = size_chunk chunk := by
    rcases hal with rfl | rfl | rfl | rfl
    · exact ⟨.Mint8unsigned, rfl, rfl⟩
    · exact ⟨.Mint16unsigned, rfl, rfl⟩
    · exact ⟨.Mint32, rfl, rfl⟩
    · exact ⟨.Mint64, rfl, rfl⟩
  have hv : valid_access m chunk b ofs permission.Nonempty :=
    ⟨fun x hx => hr x ⟨hx.1, by omega⟩, A ▸ hofs⟩
  have := (valid_access_inject _ _ _ _ _ _ _ _ _ hf H hv).2
  rw [A]; exact this

/-- Preservation of loads -/
theorem load_inject :
    ∀ f m1 m2 chunk b1 ofs b2 delta v1,
    inject f m1 m2 →
    load chunk m1 b1 ofs = some v1 →
    f b1 = some (b2, delta) →
    ∃ v2, load chunk m2 b2 (ofs + delta) = some v2 ∧ Val.inject f v1 v2 := by
  intro f m1 m2 chunk b1 ofs b2 delta v1 H hl hf
  exact load_inj _ _ _ _ _ _ _ _ _ H.mi_inj hl hf

theorem loadv_inject :
    ∀ f m1 m2 chunk a1 a2 v1,
    inject f m1 m2 →
    loadv chunk m1 a1 = some v1 →
    Val.inject f a1 a2 →
    ∃ v2, loadv chunk m2 a2 = some v2 ∧ Val.inject f v1 v2 := by
  intro f m1 m2 chunk a1 a2 v1 H hl ha
  cases ha with
  | inject_ptr b1 ofs1 b2 ofs2 delta hf ho =>
      subst ho
      simp only [loadv] at hl ⊢
      obtain ⟨v2, LOAD, INJ⟩ := load_inject _ _ _ _ _ _ _ _ _ H hl hf
      refine ⟨v2, ?_, INJ⟩
      rw [address_inject' _ _ _ _ _ _ _ _ H
        (valid_access_implies _ _ _ _ _ _ (load_valid_access _ _ _ _ _ hl) (perm_any_N _)) hf]
      exact LOAD
  | _ => simp [loadv] at hl

theorem loadbytes_inject :
    ∀ f m1 m2 b1 ofs len b2 delta bytes1,
    inject f m1 m2 →
    loadbytes m1 b1 ofs len = some bytes1 →
    f b1 = some (b2, delta) →
    ∃ bytes2, loadbytes m2 b2 (ofs + delta) len = some bytes2
                ∧ list_forall2 (memval_inject f) bytes1 bytes2 := by
  intro f m1 m2 b1 ofs len b2 delta bytes1 H hl hf
  exact loadbytes_inj _ _ _ _ _ _ _ _ _ H.mi_inj hl hf

/-- Preservation of stores -/
theorem store_mapped_inject :
    ∀ f chunk m1 b1 ofs v1 n1 m2 b2 delta v2,
    inject f m1 m2 →
    store chunk m1 b1 ofs v1 = some n1 →
    f b1 = some (b2, delta) →
    Val.inject f v1 v2 →
    ∃ n2,
      store chunk m2 b2 (ofs + delta) v2 = some n2
      ∧ inject f n1 n2 := by
  intro f chunk m1 b1 ofs v1 n1 m2 b2 delta v2 H ST hf hv
  obtain ⟨n2, STORE, MI⟩ :=
    store_mapped_inj _ _ _ _ _ _ _ _ _ _ _ H.mi_inj ST H.mi_no_overlap hf hv
  refine ⟨n2, STORE, ⟨MI, ?_, ?_, ?_, ?_, ?_⟩⟩
  -- freeblocks
  · intro b hb
    exact H.mi_freeblocks b (fun h => hb (store_valid_block_1 ST _ h))
  -- mappedblocks
  · intro b b' delta' h
    exact store_valid_block_1 STORE _ (H.mi_mappedblocks _ _ _ h)
  -- no overlap
  · intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne h1 h2 p1 p2
    exact H.mi_no_overlap _ _ _ _ _ _ _ _ hne h1 h2
      (perm_store_2 ST _ _ _ _ p1) (perm_store_2 ST _ _ _ _ p2)
  -- representable
  · intro b b' delta' ofs' h hp
    exact H.mi_representable _ _ _ _ h
      (hp.imp (perm_store_2 ST _ _ _ _) (perm_store_2 ST _ _ _ _))
  -- perm inv
  · intro b0 ofs0 b3 delta0 k p h hp
    exact (H.mi_perm_inv _ _ _ _ _ _ h (perm_store_2 STORE _ _ _ _ hp)).imp
      (perm_store_1 ST _ _ _ _) (fun A B => A (perm_store_2 ST _ _ _ _ B))

theorem store_unmapped_inject :
    ∀ f chunk m1 b1 ofs v1 n1 m2,
    inject f m1 m2 →
    store chunk m1 b1 ofs v1 = some n1 →
    f b1 = none →
    inject f n1 m2 := by
  intro f chunk m1 b1 ofs v1 n1 m2 H ST hf
  refine ⟨store_unmapped_inj _ _ _ _ _ _ _ _ H.mi_inj ST hf, ?_, H.mi_mappedblocks, ?_, ?_, ?_⟩
  -- freeblocks
  · intro b hb
    exact H.mi_freeblocks b (fun h => hb (store_valid_block_1 ST _ h))
  -- no overlap
  · intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne h1 h2 p1 p2
    exact H.mi_no_overlap _ _ _ _ _ _ _ _ hne h1 h2
      (perm_store_2 ST _ _ _ _ p1) (perm_store_2 ST _ _ _ _ p2)
  -- representable
  · intro b b' delta' ofs' h hp
    exact H.mi_representable _ _ _ _ h
      (hp.imp (perm_store_2 ST _ _ _ _) (perm_store_2 ST _ _ _ _))
  -- perm inv
  · intro b0 ofs0 b3 delta0 k p h hp
    exact (H.mi_perm_inv _ _ _ _ _ _ h hp).imp
      (perm_store_1 ST _ _ _ _) (fun A B => A (perm_store_2 ST _ _ _ _ B))

theorem store_outside_inject :
    ∀ f m1 m2 chunk b ofs v m2',
    inject f m1 m2 →
    (∀ b' delta ofs',
      f b' = some (b, delta) →
      perm m1 b' ofs' Cur Readable →
      ofs ≤ ofs' + delta ∧ ofs' + delta < ofs + size_chunk chunk → False) →
    store chunk m2 b ofs v = some m2' →
    inject f m1 m2' := by
  intro f m1 m2 chunk b ofs v m2' H hout ST
  refine ⟨store_outside_inj _ _ _ _ _ _ _ _ H.mi_inj hout ST, H.mi_freeblocks, ?_,
    H.mi_no_overlap, H.mi_representable, ?_⟩
  -- mappedblocks
  · intro b0 b' delta h
    exact store_valid_block_1 ST _ (H.mi_mappedblocks _ _ _ h)
  -- perm inv
  · intro b1 ofs0 b2 delta k p h hp
    exact H.mi_perm_inv _ _ _ _ _ _ h (perm_store_2 ST _ _ _ _ hp)

theorem storev_mapped_inject :
    ∀ f chunk m1 a1 v1 n1 m2 a2 v2,
    inject f m1 m2 →
    storev chunk m1 a1 v1 = some n1 →
    Val.inject f a1 a2 →
    Val.inject f v1 v2 →
    ∃ n2,
      storev chunk m2 a2 v2 = some n2 ∧ inject f n1 n2 := by
  intro f chunk m1 a1 v1 n1 m2 a2 v2 H ST ha hv
  cases ha with
  | inject_ptr b1 ofs1 b2 ofs2 delta hf ho =>
      subst ho
      simp only [storev] at ST ⊢
      rw [address_inject' _ _ _ _ _ _ _ _ H
        (valid_access_implies _ _ _ _ _ _ (store_valid_access_3 ST) (perm_any_N _)) hf]
      exact store_mapped_inject _ _ _ _ _ _ _ _ _ _ _ H ST hf hv
  | _ => simp [storev] at ST

theorem storebytes_mapped_inject :
    ∀ f m1 b1 ofs bytes1 n1 m2 b2 delta bytes2,
    inject f m1 m2 →
    storebytes m1 b1 ofs bytes1 = some n1 →
    f b1 = some (b2, delta) →
    list_forall2 (memval_inject f) bytes1 bytes2 →
    ∃ n2,
      storebytes m2 b2 (ofs + delta) bytes2 = some n2
      ∧ inject f n1 n2 := by
  intro f m1 b1 ofs bytes1 n1 m2 b2 delta bytes2 H ST hf hl
  obtain ⟨n2, STORE, MI⟩ :=
    storebytes_mapped_inj _ _ _ _ _ _ _ _ _ _ H.mi_inj ST H.mi_no_overlap hf hl
  refine ⟨n2, STORE, ⟨MI, ?_, ?_, ?_, ?_, ?_⟩⟩
  -- freeblocks
  · intro b hb
    exact H.mi_freeblocks b (fun h => hb (storebytes_valid_block_1 ST _ h))
  -- mappedblocks
  · intro b b' delta' h
    exact storebytes_valid_block_1 STORE _ (H.mi_mappedblocks _ _ _ h)
  -- no overlap
  · intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne h1 h2 p1 p2
    exact H.mi_no_overlap _ _ _ _ _ _ _ _ hne h1 h2
      (perm_storebytes_2 ST _ _ _ _ p1) (perm_storebytes_2 ST _ _ _ _ p2)
  -- representable
  · intro b b' delta' ofs' h hp
    exact H.mi_representable _ _ _ _ h
      (hp.imp (perm_storebytes_2 ST _ _ _ _) (perm_storebytes_2 ST _ _ _ _))
  -- perm inv
  · intro b0 ofs0 b3 delta0 k p h hp
    exact (H.mi_perm_inv _ _ _ _ _ _ h (perm_storebytes_2 STORE _ _ _ _ hp)).imp
      (perm_storebytes_1 ST _ _ _ _) (fun A B => A (perm_storebytes_2 ST _ _ _ _ B))

theorem storebytes_unmapped_inject :
    ∀ f m1 b1 ofs bytes1 n1 m2,
    inject f m1 m2 →
    storebytes m1 b1 ofs bytes1 = some n1 →
    f b1 = none →
    inject f n1 m2 := by
  intro f m1 b1 ofs bytes1 n1 m2 H ST hf
  refine ⟨storebytes_unmapped_inj _ _ _ _ _ _ _ H.mi_inj ST hf, ?_, H.mi_mappedblocks, ?_, ?_, ?_⟩
  -- freeblocks
  · intro b hb
    exact H.mi_freeblocks b (fun h => hb (storebytes_valid_block_1 ST _ h))
  -- no overlap
  · intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne h1 h2 p1 p2
    exact H.mi_no_overlap _ _ _ _ _ _ _ _ hne h1 h2
      (perm_storebytes_2 ST _ _ _ _ p1) (perm_storebytes_2 ST _ _ _ _ p2)
  -- representable
  · intro b b' delta' ofs' h hp
    exact H.mi_representable _ _ _ _ h
      (hp.imp (perm_storebytes_2 ST _ _ _ _) (perm_storebytes_2 ST _ _ _ _))
  -- perm inv
  · intro b0 ofs0 b3 delta0 k p h hp
    exact (H.mi_perm_inv _ _ _ _ _ _ h hp).imp
      (perm_storebytes_1 ST _ _ _ _) (fun A B => A (perm_storebytes_2 ST _ _ _ _ B))

theorem storebytes_outside_inject :
    ∀ f m1 m2 b ofs bytes2 m2',
    inject f m1 m2 →
    (∀ b' delta ofs',
      f b' = some (b, delta) →
      perm m1 b' ofs' Cur Readable →
      ofs ≤ ofs' + delta ∧ ofs' + delta < ofs + (bytes2.length : Int) → False) →
    storebytes m2 b ofs bytes2 = some m2' →
    inject f m1 m2' := by
  intro f m1 m2 b ofs bytes2 m2' H hout ST
  refine ⟨storebytes_outside_inj _ _ _ _ _ _ _ H.mi_inj hout ST, H.mi_freeblocks, ?_,
    H.mi_no_overlap, H.mi_representable, ?_⟩
  -- mappedblocks
  · intro b0 b' delta h
    exact storebytes_valid_block_1 ST _ (H.mi_mappedblocks _ _ _ h)
  -- perm inv
  · intro b1 ofs0 b2 delta k p h hp
    exact H.mi_perm_inv _ _ _ _ _ _ h (perm_storebytes_2 ST _ _ _ _ hp)

theorem storebytes_empty_inject :
    ∀ f m1 b1 ofs1 m1' m2 b2 ofs2 m2',
    inject f m1 m2 →
    storebytes m1 b1 ofs1 [] = some m1' →
    storebytes m2 b2 ofs2 [] = some m2' →
    inject f m1' m2' := by
  intro f m1 b1 ofs1 m1' m2 b2 ofs2 m2' H S1 S2
  refine ⟨storebytes_empty_inj _ _ _ _ _ _ _ _ _ H.mi_inj S1 S2, ?_, ?_, ?_, ?_, ?_⟩
  -- freeblocks
  · intro b hb
    exact H.mi_freeblocks b (fun h => hb (storebytes_valid_block_1 S1 _ h))
  -- mappedblocks
  · intro b b' delta h
    exact storebytes_valid_block_1 S2 _ (H.mi_mappedblocks _ _ _ h)
  -- no overlap
  · intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne h1 h2 p1 p2
    exact H.mi_no_overlap _ _ _ _ _ _ _ _ hne h1 h2
      (perm_storebytes_2 S1 _ _ _ _ p1) (perm_storebytes_2 S1 _ _ _ _ p2)
  -- representable
  · intro b b' delta ofs h hp
    exact H.mi_representable _ _ _ _ h
      (hp.imp (perm_storebytes_2 S1 _ _ _ _) (perm_storebytes_2 S1 _ _ _ _))
  -- perm inv
  · intro b0 ofs0 b3 delta0 k p h hp
    exact (H.mi_perm_inv _ _ _ _ _ _ h (perm_storebytes_2 S2 _ _ _ _ hp)).imp
      (perm_storebytes_1 S1 _ _ _ _) (fun A B => A (perm_storebytes_2 S1 _ _ _ _ B))

/- Preservation of allocations -/
theorem alloc_right_inject :
    ∀ f m1 m2 lo hi b2 m2',
    inject f m1 m2 →
    alloc m2 lo hi = (m2', b2) →
    inject f m1 m2' := by
  intro f m1 m2 lo hi b2 m2' H ALLOC
  refine ⟨alloc_right_inj _ _ _ _ _ _ _ H.mi_inj ALLOC, H.mi_freeblocks, ?_,
    H.mi_no_overlap, H.mi_representable, ?_⟩
  -- mappedblocks
  · intro b b' delta h
    exact valid_block_alloc ALLOC _ (H.mi_mappedblocks _ _ _ h)
  -- perm inv
  · intro b1 ofs b0 delta k p h hp
    have hp' := perm_alloc_inv ALLOC _ _ _ _ hp
    by_cases e : b0 = b2
    · subst e
      exact absurd (H.mi_mappedblocks _ _ _ h) (fresh_block_alloc ALLOC)
    · rw [if_neg e] at hp'
      exact H.mi_perm_inv _ _ _ _ _ _ h hp'

theorem alloc_left_unmapped_inject :
    ∀ f m1 m2 lo hi m1' b1,
    inject f m1 m2 →
    alloc m1 lo hi = (m1', b1) →
    ∃ f',
       inject f' m1' m2
    ∧ Values.inject_incr f f'
    ∧ f' b1 = none
    ∧ (∀ b, b ≠ b1 → f' b = f b) := by
  intro f m1 m2 lo hi m1' b1 H ALLOC
  let f' : meminj := fun b => if b = b1 then none else f b
  have hf1 : f b1 = none := H.mi_freeblocks _ (fresh_block_alloc ALLOC)
  have INCR : Values.inject_incr f f' := by
    intro b b' delta h
    show (if b = b1 then none else f b) = _
    by_cases e : b = b1
    · subst e; rw [hf1] at h; cases h
    · rw [if_neg e]; exact h
  -- Lean: `f' b = some _` forces `b ≠ b1` and `f b = some _`.
  have SOME : ∀ b b' delta, f' b = some (b', delta) → b ≠ b1 ∧ f b = some (b', delta) := by
    intro b b' delta h
    change (if b = b1 then none else f b) = _ at h
    by_cases e : b = b1
    · rw [if_pos e] at h; cases h
    · rw [if_neg e] at h; exact ⟨e, h⟩
  have MI : mem_inj f' m1 m2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro b0 b2 delta ofs k p h hp
      exact H.mi_inj.mi_perm _ _ _ _ _ _ (SOME _ _ _ h).2 hp
    · intro b0 b2 delta chunk ofs p h hr
      exact H.mi_inj.mi_align _ _ _ _ _ _ (SOME _ _ _ h).2 hr
    · intro b0 ofs b2 delta h hp
      exact memval_inject_incr _ _ _ _ (H.mi_inj.mi_memval _ _ _ _ (SOME _ _ _ h).2 hp) INCR
  refine ⟨f', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, INCR, if_pos rfl, fun b e => if_neg e⟩
  -- inj
  · exact alloc_left_unmapped_inj _ _ _ _ _ _ _ MI ALLOC (if_pos rfl)
  -- freeblocks
  · intro b hb
    show (if b = b1 then none else f b) = none
    by_cases e : b = b1
    · rw [if_pos e]
    · rw [if_neg e]
      exact H.mi_freeblocks _ (fun h => hb (valid_block_alloc ALLOC _ h))
  -- mappedblocks
  · intro b b' delta h
    exact H.mi_mappedblocks _ _ _ (SOME _ _ _ h).2
  -- no overlap
  · intro b0 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne h1 h2 p1 p2
    obtain ⟨e1, h1⟩ := SOME _ _ _ h1
    obtain ⟨e2, h2⟩ := SOME _ _ _ h2
    exact H.mi_no_overlap _ _ _ _ _ _ _ _ hne h1 h2
      (perm_alloc_4 ALLOC _ _ _ _ p1 e1) (perm_alloc_4 ALLOC _ _ _ _ p2 e2)
  -- representable
  · intro b b' delta ofs h hp
    obtain ⟨e, h⟩ := SOME _ _ _ h
    exact H.mi_representable _ _ _ _ h
      (hp.imp (fun q => perm_alloc_4 ALLOC _ _ _ _ q e) (fun q => perm_alloc_4 ALLOC _ _ _ _ q e))
  -- perm inv
  · intro b0 ofs b2 delta k p h hp
    obtain ⟨e, h⟩ := SOME _ _ _ h
    exact (H.mi_perm_inv _ _ _ _ _ _ h hp).imp
      (perm_alloc_1 ALLOC _ _ _ _) (fun A B => A (perm_alloc_4 ALLOC _ _ _ _ B e))

theorem alloc_left_mapped_inject :
    ∀ f m1 m2 lo hi m1' b1 b2 delta,
    inject f m1 m2 →
    alloc m1 lo hi = (m1', b1) →
    valid_block m2 b2 →
    0 ≤ delta ∧ delta ≤ Ptrofs.max_unsigned →
    (∀ ofs k p, perm m2 b2 ofs k p → delta = 0 ∨ 0 ≤ ofs ∧ ofs < Ptrofs.max_unsigned) →
    (∀ ofs k p, lo ≤ ofs ∧ ofs < hi → perm m2 b2 (ofs + delta) k p) →
    inj_offset_aligned delta (hi - lo) →
    (∀ b delta' ofs k p,
     f b = some (b2, delta') →
     perm m1 b ofs k p →
     lo + delta ≤ ofs + delta' ∧ ofs + delta' < hi + delta → False) →
    ∃ f',
       inject f' m1' m2
    ∧ Values.inject_incr f f'
    ∧ f' b1 = some (b2, delta)
    ∧ (∀ b, b ≠ b1 → f' b = f b) := by
  intro f m1 m2 lo hi m1' b1 b2 delta H ALLOC hv hdelta hrep hperm hal hout
  let f' : meminj := fun b => if b = b1 then some (b2, delta) else f b
  have hf1 : f b1 = none := H.mi_freeblocks _ (fresh_block_alloc ALLOC)
  have INCR : Values.inject_incr f f' := by
    intro b b' delta' h
    show (if b = b1 then some (b2, delta) else f b) = _
    by_cases e : b = b1
    · subst e; rw [hf1] at h; cases h
    · rw [if_neg e]; exact h
  -- Lean: `f' b = some _` is either the new mapping of `b1` or a mapping of `f`.
  have SOME : ∀ b b' delta', f' b = some (b', delta') →
      (b = b1 ∧ b' = b2 ∧ delta' = delta) ∨ (b ≠ b1 ∧ f b = some (b', delta')) := by
    intro b b' delta' h
    change (if b = b1 then some (b2, delta) else f b) = _ at h
    by_cases e : b = b1
    · rw [if_pos e] at h; cases h; exact Or.inl ⟨e, rfl, rfl⟩
    · rw [if_neg e] at h; exact Or.inr ⟨e, h⟩
  have MI : mem_inj f' m1 m2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro b0 b3 delta0 ofs k p h hp
      rcases SOME _ _ _ h with ⟨e, -, -⟩ | ⟨-, h⟩
      · subst e; exact absurd (perm_valid_block _ _ _ _ _ hp) (fresh_block_alloc ALLOC)
      · exact H.mi_inj.mi_perm _ _ _ _ _ _ h hp
    · intro b0 b3 delta0 chunk ofs p h hr
      rcases SOME _ _ _ h with ⟨e, -, -⟩ | ⟨-, h⟩
      · subst e
        have := size_chunk_pos chunk
        exact absurd (perm_valid_block _ _ _ _ _ (hr ofs ⟨Int.le_refl _, by omega⟩))
          (fresh_block_alloc ALLOC)
      · exact H.mi_inj.mi_align _ _ _ _ _ _ h hr
    · intro b0 ofs b3 delta0 h hp
      rcases SOME _ _ _ h with ⟨e, -, -⟩ | ⟨-, h⟩
      · subst e; exact absurd (perm_valid_block _ _ _ _ _ hp) (fresh_block_alloc ALLOC)
      · exact memval_inject_incr _ _ _ _ (H.mi_inj.mi_memval _ _ _ _ h hp) INCR
  refine ⟨f', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, INCR, if_pos rfl, fun b e => if_neg e⟩
  -- inj
  · exact alloc_left_mapped_inj _ _ _ _ _ _ _ _ _ MI ALLOC hv hal hperm (if_pos rfl)
  -- freeblocks
  · intro b hb
    show (if b = b1 then some (b2, delta) else f b) = none
    by_cases e : b = b1
    · subst e; exact absurd (valid_new_block ALLOC) hb
    · rw [if_neg e]
      exact H.mi_freeblocks _ (fun h => hb (valid_block_alloc ALLOC _ h))
  -- mappedblocks
  · intro b b' delta' h
    rcases SOME _ _ _ h with ⟨-, rfl, -⟩ | ⟨-, h⟩
    · exact hv
    · exact H.mi_mappedblocks _ _ _ h
  -- overlap
  · intro b0 b1' delta1 b3 b2' delta2 ofs1 ofs2 hne h1 h2 p1 p2
    have P1 := perm_alloc_inv ALLOC _ _ _ _ p1
    have P2 := perm_alloc_inv ALLOC _ _ _ _ p2
    rcases SOME _ _ _ h1 with ⟨e1, x1, y1⟩ | ⟨e1, g1⟩ <;>
      rcases SOME _ _ _ h2 with ⟨e2, x2, y2⟩ | ⟨e2, g2⟩
    · exact absurd (e1.trans e2.symm) hne
    · rw [if_pos e1] at P1
      rw [if_neg e2] at P2
      rw [x1, y1]
      by_cases e : b2 = b2'
      · subst e
        exact Or.inr (fun q => hout _ _ _ _ _ g2 P2 ⟨by omega, by omega⟩)
      · exact Or.inl e
    · rw [if_neg e1] at P1
      rw [if_pos e2] at P2
      rw [x2, y2]
      by_cases e : b1' = b2
      · subst e
        exact Or.inr (fun q => hout _ _ _ _ _ g1 P1 ⟨by omega, by omega⟩)
      · exact Or.inl e
    · rw [if_neg e1] at P1
      rw [if_neg e2] at P2
      exact H.mi_no_overlap _ _ _ _ _ _ _ _ hne g1 g2 P1 P2
  -- representable
  · intro b b' delta' ofs h hp
    have R := ptrofs_unsigned_range_2 ofs
    rcases SOME _ _ _ h with ⟨e, rfl, rfl⟩ | ⟨e, h⟩
    · subst e
      rcases hp with hp | hp
      · have P := perm_alloc_inv ALLOC _ _ _ _ hp
        rw [if_pos rfl] at P
        rcases hrep _ _ _ (hperm _ perm_kind.Max permission.Nonempty P) with h0 | h0 <;> omega
      · have P := perm_alloc_inv ALLOC _ _ _ _ hp
        rw [if_pos rfl] at P
        rcases hrep _ _ _ (hperm _ perm_kind.Max permission.Nonempty P) with h0 | h0 <;> omega
    · exact H.mi_representable _ _ _ _ h
        (hp.imp (fun q => perm_alloc_4 ALLOC _ _ _ _ q e) (fun q => perm_alloc_4 ALLOC _ _ _ _ q e))
  -- perm inv
  · intro b0 ofs b3 delta0 k p h hp
    rcases SOME _ _ _ h with ⟨e, rfl, rfl⟩ | ⟨e, h⟩
    · subst e
      by_cases EITHER : lo ≤ ofs ∧ ofs < hi
      · exact Or.inl (perm_implies _ _ _ _ _ _ (perm_alloc_2 ALLOC _ _ EITHER) (perm_F_any _))
      · refine Or.inr (fun A => EITHER ?_)
        have P := perm_alloc_inv ALLOC _ _ _ _ A
        rwa [if_pos rfl] at P
    · exact (H.mi_perm_inv _ _ _ _ _ _ h hp).imp
        (perm_alloc_1 ALLOC _ _ _ _) (fun A B => A (perm_alloc_4 ALLOC _ _ _ _ B e))

theorem alloc_parallel_inject :
    ∀ f m1 m2 lo1 hi1 m1' b1 lo2 hi2,
    inject f m1 m2 →
    alloc m1 lo1 hi1 = (m1', b1) →
    lo2 ≤ lo1 → hi1 ≤ hi2 →
    ∃ f', ∃ m2', ∃ b2,
    alloc m2 lo2 hi2 = (m2', b2)
    ∧ inject f' m1' m2'
    ∧ Values.inject_incr f f'
    ∧ f' b1 = some (b2, 0)
    ∧ (∀ b, b ≠ b1 → f' b = f b) := by
  intro f m1 m2 lo1 hi1 m1' b1 lo2 hi2 H ALLOC1 hlo hhi
  rcases ALLOC : alloc m2 lo2 hi2 with ⟨m2', b2⟩
  obtain ⟨f', A, B, C, D⟩ :=
    alloc_left_mapped_inject f m1 m2' lo1 hi1 m1' b1 b2 0
      (alloc_right_inject _ _ _ _ _ _ _ H ALLOC) ALLOC1 (valid_new_block ALLOC)
      ⟨Int.le_refl _, by
        simp only [Ptrofs.max_unsigned, Wrd.max_unsigned, Wrd.modulus, Coqlib.two_power_nat]; omega⟩
      (fun _ _ _ _ => Or.inl rfl)
      (fun ofs k p h => perm_implies _ _ _ _ _ _
        (perm_alloc_2 ALLOC _ _ ⟨by omega, by omega⟩) (perm_F_any _))
      (fun _ _ => Int.dvd_zero _)
      (fun b delta' ofs k p h _ _ =>
        valid_not_valid_diff m2 b2 b2 (H.mi_mappedblocks _ _ _ h) (fresh_block_alloc ALLOC) rfl)
  exact ⟨f', m2', b2, rfl, A, B, C, D⟩

/-- Preservation of `free` operations -/
theorem free_left_inject :
    ∀ f m1 m2 b lo hi m1',
    inject f m1 m2 →
    free m1 b lo hi = some m1' →
    inject f m1' m2 := by
  intro f m1 m2 b lo hi m1' H FR
  refine ⟨free_left_inj _ _ _ _ _ _ _ H.mi_inj FR, ?_, H.mi_mappedblocks, ?_, ?_, ?_⟩
  -- freeblocks
  · intro b0 hb
    exact H.mi_freeblocks _ (fun h => hb (valid_block_free_1 FR _ h))
  -- no overlap
  · intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne h1 h2 p1 p2
    exact H.mi_no_overlap _ _ _ _ _ _ _ _ hne h1 h2
      (perm_free_3 FR _ _ _ _ p1) (perm_free_3 FR _ _ _ _ p2)
  -- representable
  · intro b0 b' delta ofs h hp
    exact H.mi_representable _ _ _ _ h (hp.imp (perm_free_3 FR _ _ _ _) (perm_free_3 FR _ _ _ _))
  -- perm inv
  · intro b1 ofs b2 delta k p h hp
    rcases H.mi_perm_inv _ _ _ _ _ _ h hp with A | A
    · rcases perm_free_inv FR _ _ _ _ A with ⟨rfl, B⟩ | B
      · exact Or.inr (perm_free_2 FR _ _ _ B)
      · exact Or.inl B
    · exact Or.inr (fun B => A (perm_free_3 FR _ _ _ _ B))

theorem free_list_left_inject :
    ∀ f m2 l m1 m1',
    inject f m1 m2 →
    free_list m1 l = some m1' →
    inject f m1' m2 := by
  intro f m2 l
  induction l with
  | nil =>
      intro m1 m1' H FL
      simp only [free_list] at FL
      cases FL; exact H
  | cons a l IHl =>
      intro m1 m1' H FL
      obtain ⟨b, lo, hi⟩ := a
      simp only [free_list] at FL
      split at FL
      · cases FL
      · rename_i m11 E
        exact IHl m11 m1' (free_left_inject _ _ _ _ _ _ _ H E) FL

theorem free_right_inject :
    ∀ f m1 m2 b lo hi m2',
    inject f m1 m2 →
    free m2 b lo hi = some m2' →
    (∀ b1 delta ofs k p,
      f b1 = some (b, delta) → perm m1 b1 ofs k p →
      lo ≤ ofs + delta ∧ ofs + delta < hi → False) →
    inject f m1 m2' := by
  intro f m1 m2 b lo hi m2' H FR hout
  refine ⟨free_right_inj _ _ _ _ _ _ _ H.mi_inj FR hout, H.mi_freeblocks, ?_,
    H.mi_no_overlap, H.mi_representable, ?_⟩
  -- mappedblocks
  · intro b0 b' delta h
    exact valid_block_free_1 FR _ (H.mi_mappedblocks _ _ _ h)
  -- perm inv
  · intro b1 ofs b2 delta k p h hp
    exact H.mi_perm_inv _ _ _ _ _ _ h (perm_free_3 FR _ _ _ _ hp)

theorem perm_free_list :
    ∀ l m m' b ofs k p,
    free_list m l = some m' →
    perm m' b ofs k p →
    perm m b ofs k p ∧
    (∀ lo hi, (b, lo, hi) ∈ l → lo ≤ ofs ∧ ofs < hi → False) := by
  intro l
  induction l with
  | nil =>
      intro m m' b ofs k p FL hp
      simp only [free_list] at FL
      cases FL
      exact ⟨hp, fun _ _ h => by cases h⟩
  | cons a l IHl =>
      intro m m' b ofs k p FL hp
      obtain ⟨b1, lo1, hi1⟩ := a
      simp only [free_list] at FL
      split at FL
      · cases FL
      · rename_i m1 E
        obtain ⟨A, B⟩ := IHl _ _ _ _ _ _ FL hp
        refine ⟨perm_free_3 E _ _ _ _ A, ?_⟩
        intro lo hi hin hr
        rcases List.mem_cons.1 hin with h | h
        · cases h
          exact perm_free_2 E _ _ _ hr A
        · exact B lo hi h hr

theorem free_inject :
    ∀ f m1 l m1' m2 b lo hi m2',
    inject f m1 m2 →
    free_list m1 l = some m1' →
    free m2 b lo hi = some m2' →
    (∀ b1 delta ofs k p,
      f b1 = some (b, delta) →
      perm m1 b1 ofs k p → lo ≤ ofs + delta ∧ ofs + delta < hi →
      ∃ lo1, ∃ hi1, (b1, lo1, hi1) ∈ l ∧ lo1 ≤ ofs ∧ ofs < hi1) →
    inject f m1' m2' := by
  intro f m1 l m1' m2 b lo hi m2' H FL FR hl
  apply free_right_inject _ _ _ _ _ _ _ (free_list_left_inject _ _ _ _ _ H FL) FR
  intro b1 delta ofs k p h hp hr
  obtain ⟨A, B⟩ := perm_free_list _ _ _ _ _ _ _ FL hp
  obtain ⟨lo1, hi1, C, D⟩ := hl _ _ _ _ _ h A hr
  exact B _ _ C D

theorem free_parallel_inject :
    ∀ f m1 m2 b lo hi m1' b' delta,
    inject f m1 m2 →
    free m1 b lo hi = some m1' →
    f b = some (b', delta) →
    ∃ m2',
       free m2 b' (lo + delta) (hi + delta) = some m2'
    ∧ inject f m1' m2' := by
  intro f m1 m2 b lo hi m1' b' delta H FR hf
  obtain ⟨m2', FREE⟩ := range_perm_free m2 b' (lo + delta) (hi + delta)
    (range_perm_inject _ _ _ _ _ _ _ _ _ _ hf H (free_range_perm FR))
  refine ⟨m2', FREE, ?_⟩
  refine free_inject f m1 [(b, lo, hi)] m1' m2 b' (lo + delta) (hi + delta) m2' H
    (by simp only [free_list, FR]) FREE ?_
  intro b1 delta0 ofs k p h hp hr
  by_cases e : b1 = b
  · subst e
    rw [hf] at h
    cases h
    exact ⟨lo, hi, List.mem_singleton.2 rfl, by omega, by omega⟩
  · rcases H.mi_no_overlap _ _ _ _ _ _ ofs (ofs + delta0 - delta) e h hf
      (perm_max _ _ _ _ _ (perm_implies _ _ _ _ _ _ hp (perm_any_N _)))
      (perm_cur_max _ _ _ _ (perm_implies _ _ _ _ _ _
        (free_range_perm FR _ ⟨by omega, by omega⟩) (perm_any_N _))) with A | A
    · exact absurd rfl A
    · omega

theorem drop_outside_inject : ∀ f m1 m2 b lo hi p m2',
    inject f m1 m2 →
    drop_perm m2 b lo hi p = some m2' →
    (∀ b' delta ofs k p,
      f b' = some (b, delta) →
      perm m1 b' ofs k p → lo ≤ ofs + delta ∧ ofs + delta < hi → False) →
    inject f m1 m2' := by
  intro f m1 m2 b lo hi p m2' H D hout
  refine ⟨drop_outside_inj _ _ _ _ _ _ _ _ H.mi_inj D hout, H.mi_freeblocks, ?_,
    H.mi_no_overlap, H.mi_representable, ?_⟩
  · intro b0 b' delta h
    unfold valid_block
    rw [nextblock_drop D]
    exact H.mi_mappedblocks _ _ _ h
  · intro b1 ofs b2 delta k p0 h hp
    exact H.mi_perm_inv _ _ _ _ _ _ h (perm_drop_4 D _ _ _ _ hp)

-- Lean: Rocq destructs `f b1` and `f' b'` in each proof (`unfold compose_meminj`).
private theorem comp_some {f f' : meminj} {b b'' : Values.block} {delta : Int}
    (h : Values.compose_meminj f f' b = some (b'', delta)) :
    ∃ b' delta' delta'', f b = some (b', delta') ∧ f' b' = some (b'', delta'')
      ∧ delta = delta' + delta'' := by
  unfold Values.compose_meminj at h
  split at h
  · cases h
  · rename_i b' d' _
    split at h
    · cases h
    · rename_i b2 d2 _
      cases h
      exact ⟨b', d', d2, by assumption, by assumption, rfl⟩

/-- Composing two memory injections. -/
theorem mem_inj_compose :
    ∀ f f' m1 m2 m3,
    mem_inj f m1 m2 → mem_inj f' m2 m3 → mem_inj (Values.compose_meminj f f') m1 m3 := by
  intro f f' m1 m2 m3 H1 H2
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · intro b1 b2 delta ofs k p h hp
    obtain ⟨b', d', d'', h1, h2, rfl⟩ := comp_some h
    rw [show ofs + (d' + d'') = (ofs + d') + d'' by omega]
    exact H2.mi_perm _ _ _ _ _ _ h2 (H1.mi_perm _ _ _ _ _ _ h1 hp)
  -- align
  · intro b1 b2 delta chunk ofs p h hr
    obtain ⟨b', d', d'', h1, h2, rfl⟩ := comp_some h
    refine Int.dvd_add (H1.mi_align _ _ _ _ _ _ h1 hr) (H2.mi_align _ _ _ chunk (ofs + d') p h2 ?_)
    intro ofs0 hofs0
    have := H1.mi_perm _ _ _ (ofs0 - d') _ _ h1 (hr _ ⟨by omega, by omega⟩)
    rwa [Int.sub_add_cancel] at this
  -- memval
  · intro b1 ofs b2 delta h hp
    obtain ⟨b', d', d'', h1, h2, rfl⟩ := comp_some h
    rw [show ofs + (d' + d'') = (ofs + d') + d'' by omega]
    exact memval_inject_compose _ _ _ _ _ (H1.mi_memval _ _ _ _ h1 hp)
      (H2.mi_memval _ _ _ _ h2 (H1.mi_perm _ _ _ _ _ _ h1 hp))

theorem inject_compose :
    ∀ f f' m1 m2 m3,
    inject f m1 m2 → inject f' m2 m3 →
    inject (Values.compose_meminj f f') m1 m3 := by
  intro f f' m1 m2 m3 H1 H2
  refine ⟨mem_inj_compose _ _ _ _ _ H1.mi_inj H2.mi_inj, ?_, ?_, ?_, ?_, ?_⟩
  -- unmapped
  · intro b hb
    simp only [Values.compose_meminj, H1.mi_freeblocks b hb]
  -- mapped
  · intro b b' delta h
    obtain ⟨b1, d1, d2, h1, h2, rfl⟩ := comp_some h
    exact H2.mi_mappedblocks _ _ _ h2
  -- no overlap
  · intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne h1 h2 p1 p2
    obtain ⟨b1x, d1x, d1y, h1x, h1y, rfl⟩ := comp_some h1
    obtain ⟨b2x, d2x, d2y, h2x, h2y, rfl⟩ := comp_some h2
    have A := H1.mi_no_overlap _ _ _ _ _ _ _ _ hne h1x h2x p1 p2
    by_cases e : b1x = b2x
    · subst e
      rcases A with A | A
      · exact absurd rfl A
      · rw [h1y] at h2y
        cases h2y
        right; omega
    · rcases H2.mi_no_overlap _ _ _ _ _ _ _ _ e h1y h2y
        (perm_inj _ _ _ _ _ _ _ _ _ H1.mi_inj p1 h1x)
        (perm_inj _ _ _ _ _ _ _ _ _ H1.mi_inj p2 h2x) with B | B
      · exact Or.inl B
      · right; omega
  -- representable
  · intro b b' delta ofs h hp
    obtain ⟨b1, d1, d2, h1, h2, rfl⟩ := comp_some h
    obtain ⟨A, B, C⟩ := H1.mi_representable _ _ _ _ h1 hp
    have R := ptrofs_unsigned_range_2 ofs
    have E : Ptrofs.unsigned (Ptrofs.repr (Ptrofs.unsigned ofs + d1)) = Ptrofs.unsigned ofs + d1 :=
      ptrofs_unsigned_repr _ ⟨B, C⟩
    obtain ⟨A', B', C'⟩ := H2.mi_representable _ _ _ (Ptrofs.repr (Ptrofs.unsigned ofs + d1)) h2 (by
      rw [E, show Ptrofs.unsigned ofs + d1 - 1 = (Ptrofs.unsigned ofs - 1) + d1 by omega]
      exact hp.imp (fun q => perm_inj _ _ _ _ _ _ _ _ _ H1.mi_inj q h1)
        (fun q => perm_inj _ _ _ _ _ _ _ _ _ H1.mi_inj q h1))
    rw [E] at B' C'
    omega
  -- perm inv
  · intro b1 ofs b3 delta k p h hp
    obtain ⟨b', d', d'', h1, h2, rfl⟩ := comp_some h
    rw [show ofs + (d' + d'') = (ofs + d') + d'' by omega] at hp
    rcases H2.mi_perm_inv _ _ _ _ _ _ h2 hp with A | A
    · exact H1.mi_perm_inv _ _ _ _ _ _ h1 A
    · exact Or.inr (fun B => A (perm_inj _ _ _ _ _ _ _ _ _ H1.mi_inj B h1))

theorem val_lessdef_inject_compose :
    ∀ f v1 v2 v3,
    Val.lessdef v1 v2 → Val.inject f v2 v3 → Val.inject f v1 v3 := by
  intro f v1 v2 v3 H1 H2
  cases H1 with
  | lessdef_refl => exact H2
  | lessdef_undef => exact .val_inject_undef _

theorem val_inject_lessdef_compose :
    ∀ f v1 v2 v3,
    Val.inject f v1 v2 → Val.lessdef v2 v3 → Val.inject f v1 v3 := by
  intro f v1 v2 v3 H1 H2
  cases H2 with
  | lessdef_refl => exact H1
  | lessdef_undef => cases H1; exact .val_inject_undef _

theorem extends_inject_compose :
    ∀ f m1 m2 m3,
    «extends» m1 m2 → inject f m2 m3 → inject f m1 m3 := by
  intro f m1 m2 m3 H H0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- inj
  · have E : Values.compose_meminj Values.inject_id f = f := by
      funext x
      simp only [Values.compose_meminj, Values.inject_id]
      cases h : f x with
      | none => rfl
      | some p => obtain ⟨y, delta⟩ := p; simp
    rw [← E]
    exact mem_inj_compose _ _ _ _ _ H.mext_inj H0.mi_inj
  -- unmapped
  · intro b hb
    exact H0.mi_freeblocks _ (fun h => hb ((valid_block_extends _ _ _ H).2 h))
  -- mapped
  · intro b b' delta h
    exact H0.mi_mappedblocks _ _ _ h
  -- no overlap
  · intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne h1 h2 p1 p2
    exact H0.mi_no_overlap _ _ _ _ _ _ _ _ hne h1 h2
      (perm_extends _ _ _ _ _ _ H p1) (perm_extends _ _ _ _ _ _ H p2)
  -- representable
  · intro b b' delta ofs h hp
    exact H0.mi_representable _ _ _ _ h
      (hp.imp (perm_extends _ _ _ _ _ _ H) (perm_extends _ _ _ _ _ _ H))
  -- perm inv
  · intro b1 ofs b2 delta k p h hp
    rcases H0.mi_perm_inv _ _ _ _ _ _ h hp with A | A
    · exact H.mext_perm_inv _ _ _ _ A
    · exact Or.inr (fun B => A (perm_extends _ _ _ _ _ _ H B))

theorem inject_extends_compose :
    ∀ f m1 m2 m3,
    inject f m1 m2 → «extends» m2 m3 → inject f m1 m3 := by
  intro f m1 m2 m3 H H0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- inj
  · have E : Values.compose_meminj f Values.inject_id = f := by
      funext x
      simp only [Values.compose_meminj, Values.inject_id]
      cases h : f x with
      | none => rfl
      | some p => obtain ⟨y, delta⟩ := p; simp
    rw [← E]
    exact mem_inj_compose _ _ _ _ _ H.mi_inj H0.mext_inj
  -- unmapped
  · exact H.mi_freeblocks
  -- mapped
  · intro b b' delta h
    exact (valid_block_extends _ _ _ H0).1 (H.mi_mappedblocks _ _ _ h)
  -- no overlap
  · exact H.mi_no_overlap
  -- representable
  · exact H.mi_representable
  -- perm inv
  · intro b1 ofs b2 delta k p h hp
    rcases H0.mext_perm_inv _ _ _ _ hp with A | A
    · exact H.mi_perm_inv _ _ _ _ _ _ h A
    · exact Or.inr (fun B => A (perm_inj _ _ _ _ _ _ _ _ _ H.mi_inj B h))

theorem extends_extends_compose :
    ∀ m1 m2 m3,
    «extends» m1 m2 → «extends» m2 m3 → «extends» m1 m3 := by
  intro m1 m2 m3 H H0
  refine ⟨?_, ?_, ?_⟩
  -- nextblock
  · exact H.mext_next.trans H0.mext_next
  -- meminj
  · have E : Values.compose_meminj Values.inject_id Values.inject_id = Values.inject_id := by
      funext x
      simp [Values.compose_meminj, Values.inject_id]
    rw [← E]
    exact mem_inj_compose _ _ _ _ _ H.mext_inj H0.mext_inj
  -- perm inv
  · intro b ofs k p hp
    rcases H0.mext_perm_inv _ _ _ _ hp with A | A
    · exact H.mext_perm_inv _ _ _ _ A
    · exact Or.inr (fun B => A (perm_extends _ _ _ _ _ _ H B))

/-- Injecting a memory into itself. -/
def flat_inj (thr : Values.block) : meminj :=
  fun (b : Values.block) => if b < thr then some (b, 0) else none

def inject_neutral (thr : Values.block) (m : mem) :=
  mem_inj (flat_inj thr) m m

theorem flat_inj_no_overlap :
    ∀ thr m, meminj_no_overlap (flat_inj thr) m := by
  intro thr m b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 hne h1 h2 _ _
  unfold flat_inj at h1 h2
  split at h1 <;> cases h1
  split at h2 <;> cases h2
  exact Or.inl hne

theorem neutral_inject :
    ∀ m, inject_neutral (nextblock m) m →
    inject (flat_inj (nextblock m)) m m := by
  intro m H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- meminj
  · exact H
  -- freeblocks
  · unfold flat_inj valid_block
    intro b hb
    rw [if_neg hb]
  -- mappedblocks
  · unfold flat_inj valid_block
    intro b b' delta h
    split at h <;> cases h
    assumption
  -- no overlap
  · exact flat_inj_no_overlap _ _
  -- range
  · unfold flat_inj
    intro b b' delta ofs h _
    split at h <;> cases h
    have := ptrofs_unsigned_range_2 ofs
    omega
  -- perm inv
  · unfold flat_inj
    intro b1 ofs b2 delta k p h hp
    split at h <;> cases h
    rw [_root_.Int.add_zero] at hp
    exact Or.inl hp

theorem empty_inject_neutral :
    ∀ thr, inject_neutral thr empty := by
  intro thr
  refine ⟨?_, ?_, ?_⟩
  -- perm
  · intro b1 b2 delta ofs k p hf hp
    exact absurd hp (perm_empty _ _ _ _)
  -- align
  · intro b1 b2 delta chunk ofs p hf _
    unfold flat_inj at hf
    split at hf <;> cases hf
    exact Int.dvd_zero _
  -- mem_contents
  · intro b1 ofs b2 delta hf hp
    exact absurd hp (perm_empty _ _ _ _)

theorem alloc_inject_neutral :
    ∀ thr m lo hi b m',
    alloc m lo hi = (m', b) →
    inject_neutral thr m →
    nextblock m < thr →
    inject_neutral thr m' := by
  intro thr m lo hi b m' H H0 H1
  unfold inject_neutral
  refine alloc_left_mapped_inj (flat_inj thr) m m' lo hi m' b b 0
    (alloc_right_inj _ _ _ _ _ _ _ H0 H) H (valid_new_block H) ?_ ?_ ?_
  · intro chunk _; exact Int.dvd_zero _
  · intro ofs k p hofs
    apply perm_implies _ _ _ _ Freeable
    · exact perm_alloc_2 H _ _ ⟨by omega, by omega⟩
    · exact perm_F_any p
  · unfold flat_inj
    rw [if_pos (by rw [alloc_result H]; exact H1)]

theorem store_inject_neutral :
    ∀ chunk m b ofs v m' thr,
    store chunk m b ofs v = some m' →
    inject_neutral thr m →
    b < thr →
    Val.inject (flat_inj thr) v v →
    inject_neutral thr m' := by
  intro chunk m b ofs v m' thr H H0 H1 H2
  unfold inject_neutral at *
  obtain ⟨m'', A, B⟩ := store_mapped_inj _ _ _ _ _ _ _ _ _ _ _ H0 H (flat_inj_no_overlap _ _)
    (by unfold flat_inj; rw [if_pos H1]) H2
  rw [_root_.Int.add_zero, H] at A
  cases A
  exact B

theorem drop_inject_neutral :
    ∀ m b lo hi p m' thr,
    drop_perm m b lo hi p = some m' →
    inject_neutral thr m →
    b < thr →
    inject_neutral thr m' := by
  intro m b lo hi p m' thr H H0 H1
  unfold inject_neutral at *
  obtain ⟨m'', A, B⟩ := drop_mapped_inj _ _ _ _ _ _ _ _ _ _ H0 H (flat_inj_no_overlap _ _)
    (by unfold flat_inj; rw [if_pos H1])
  rw [_root_.Int.add_zero, _root_.Int.add_zero, H] at A
  cases A
  exact B

/-! # Invariance properties between two memory states -/

section UNCHANGED_ON

variable (P : Values.block → Int → Prop)

structure unchanged_on (m_before m_after : mem) : Prop where
  mk_unchanged_on ::
  unchanged_on_nextblock :
    nextblock m_before ≤ nextblock m_after
  unchanged_on_perm :
    ∀ b ofs k p,
    P b ofs → valid_block m_before b →
    (perm m_before b ofs k p ↔ perm m_after b ofs k p)
  unchanged_on_contents :
    ∀ b ofs,
    P b ofs → perm m_before b ofs Cur Readable →
    Maps.ZMap.get ofs (Maps.PMap.get b m_after.mem_contents) =
    Maps.ZMap.get ofs (Maps.PMap.get b m_before.mem_contents)

-- Lean: Rocq's record projections are unqualified (`unchanged_on_nextblock H`, ...).
export unchanged_on (unchanged_on_nextblock unchanged_on_perm unchanged_on_contents)

theorem unchanged_on_refl :
    ∀ m, unchanged_on P m m := by
  intro m
  exact ⟨Nat.le_refl _, fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩

theorem valid_block_unchanged_on :
    ∀ m m' b,
    unchanged_on P m m' → valid_block m b → valid_block m' b := by
  intro m m' b H h
  unfold valid_block at *
  have := H.unchanged_on_nextblock
  bomega

theorem perm_unchanged_on :
    ∀ m m' b ofs k p,
    unchanged_on P m m' → P b ofs →
    perm m b ofs k p → perm m' b ofs k p := by
  intro m m' b ofs k p H hP h
  exact (H.unchanged_on_perm b ofs k p hP (perm_valid_block _ _ _ _ _ h)).1 h

theorem perm_unchanged_on_2 :
    ∀ m m' b ofs k p,
    unchanged_on P m m' → P b ofs → valid_block m b →
    perm m' b ofs k p → perm m b ofs k p := by
  intro m m' b ofs k p H hP hv h
  exact (H.unchanged_on_perm b ofs k p hP hv).2 h

theorem unchanged_on_trans :
    ∀ m1 m2 m3, unchanged_on P m1 m2 → unchanged_on P m2 m3 → unchanged_on P m1 m3 := by
  intro m1 m2 m3 H1 H2
  refine ⟨Nat.le_trans H1.unchanged_on_nextblock H2.unchanged_on_nextblock, ?_, ?_⟩
  · intro b ofs k p hP hv
    exact (H1.unchanged_on_perm b ofs k p hP hv).trans
      (H2.unchanged_on_perm b ofs k p hP (valid_block_unchanged_on P _ _ _ H1 hv))
  · intro b ofs hP hp
    exact (H2.unchanged_on_contents b ofs hP (perm_unchanged_on P _ _ _ _ _ _ H1 hP hp)).trans
      (H1.unchanged_on_contents b ofs hP hp)

theorem loadbytes_unchanged_on_1 :
    ∀ m m' b ofs n,
    unchanged_on P m m' →
    valid_block m b →
    (∀ i, ofs ≤ i ∧ i < ofs + n → P b i) →
    loadbytes m' b ofs n = loadbytes m b ofs n := by
  intro m m' b ofs n H hv hP
  by_cases hn : n ≤ 0
  · rw [loadbytes_empty _ _ _ _ hn, loadbytes_empty _ _ _ _ hn]
  · rw [loadbytes_def, loadbytes_def]
    by_cases hr : range_perm m b ofs (ofs + n) Cur Readable
    · have hr' : range_perm m' b ofs (ofs + n) Cur Readable := fun i hi =>
        (H.unchanged_on_perm b i Cur Readable (hP i hi) hv).1 (hr i hi)
      rw [if_pos hr', if_pos hr]
      congr 1
      apply getN_exten
      intro i hi
      exact H.unchanged_on_contents b i (hP i ⟨hi.1, by omega⟩) (hr i ⟨hi.1, by omega⟩)
    · rw [if_neg hr, if_neg (fun h' => hr (fun i hi =>
        (H.unchanged_on_perm b i Cur Readable (hP i hi) hv).2 (h' i hi)))]

theorem loadbytes_unchanged_on :
    ∀ m m' b ofs n bytes,
    unchanged_on P m m' →
    (∀ i, ofs ≤ i ∧ i < ofs + n → P b i) →
    loadbytes m b ofs n = some bytes →
    loadbytes m' b ofs n = some bytes := by
  intro m m' b ofs n bytes H hP h
  by_cases hn : n ≤ 0
  · rw [loadbytes_empty _ _ _ _ hn] at h ⊢
    exact h
  · rw [← h]
    apply loadbytes_unchanged_on_1 P _ _ _ _ _ H _ hP
    exact perm_valid_block _ _ ofs Cur Readable
      (loadbytes_range_perm _ _ _ _ _ h ofs ⟨Int.le_refl _, by omega⟩)

theorem load_unchanged_on_1 :
    ∀ m m' chunk b ofs,
    unchanged_on P m m' →
    valid_block m b →
    (∀ i, ofs ≤ i ∧ i < ofs + size_chunk chunk → P b i) →
    load chunk m' b ofs = load chunk m b ofs := by
  intro m m' chunk b ofs H hv hP
  rw [load_def, load_def]
  by_cases hva : valid_access m chunk b ofs Readable
  · have hva' : valid_access m' chunk b ofs Readable :=
      ⟨fun i hi => perm_unchanged_on P _ _ _ _ _ _ H (hP i hi) (hva.1 i hi), hva.2⟩
    rw [if_pos hva', if_pos hva]
    congr 2
    apply getN_exten
    intro i hi
    rw [← size_chunk_conv] at hi
    exact H.unchanged_on_contents b i (hP i hi) (hva.1 i hi)
  · rw [if_neg hva, if_neg (fun h' => hva
      ⟨fun i hi => perm_unchanged_on_2 P _ _ _ _ _ _ H (hP i hi) hv (h'.1 i hi), h'.2⟩)]

theorem load_unchanged_on :
    ∀ m m' chunk b ofs v,
    unchanged_on P m m' →
    (∀ i, ofs ≤ i ∧ i < ofs + size_chunk chunk → P b i) →
    load chunk m b ofs = some v →
    load chunk m' b ofs = some v := by
  intro m m' chunk b ofs v H hP h
  rw [← h]
  apply load_unchanged_on_1 P _ _ _ _ _ H _ hP
  have hc := size_chunk_pos chunk
  exact perm_valid_block _ _ ofs Cur Readable
    ((load_valid_access _ _ _ _ _ h).1 ofs ⟨Int.le_refl _, by omega⟩)

theorem store_unchanged_on :
    ∀ chunk m b ofs v m',
    store chunk m b ofs v = some m' →
    (∀ i, ofs ≤ i ∧ i < ofs + size_chunk chunk → ¬ P b i) →
    unchanged_on P m m' := by
  intro chunk m b ofs v m' H hP
  refine ⟨?_, ?_, ?_⟩
  · rw [nextblock_store H]
    exact Nat.le_refl _
  · intro b' ofs' k p _ _
    exact ⟨perm_store_1 H _ _ _ _, perm_store_2 H _ _ _ _⟩
  · intro b' ofs' hP' _
    rw [store_mem_contents H, pmap_gsspec]
    split
    · rename_i h
      obtain ⟨rfl, _⟩ := h
      apply setN_outside
      rw [encode_val_length, ← size_chunk_conv]
      by_cases h1 : ofs' < ofs
      · exact Or.inl h1
      · by_cases h2 : ofs' < ofs + size_chunk chunk
        · exact absurd hP' (hP ofs' ⟨by omega, h2⟩)
        · right; omega
    · rfl

theorem storebytes_unchanged_on :
    ∀ m b ofs bytes m',
    storebytes m b ofs bytes = some m' →
    (∀ i, ofs ≤ i ∧ i < ofs + (bytes.length : Int) → ¬ P b i) →
    unchanged_on P m m' := by
  intro m b ofs bytes m' H hP
  refine ⟨?_, ?_, ?_⟩
  · rw [nextblock_storebytes H]
    exact Nat.le_refl _
  · intro b' ofs' k p _ _
    exact ⟨perm_storebytes_1 H _ _ _ _, perm_storebytes_2 H _ _ _ _⟩
  · intro b' ofs' hP' _
    rw [storebytes_mem_contents H, pmap_gsspec]
    split
    · rename_i h
      obtain ⟨rfl, _⟩ := h
      apply setN_outside
      by_cases h1 : ofs' < ofs
      · exact Or.inl h1
      · by_cases h2 : ofs' < ofs + (bytes.length : Int)
        · exact absurd hP' (hP ofs' ⟨by omega, h2⟩)
        · right; omega
    · rfl

theorem alloc_unchanged_on :
    ∀ m lo hi m' b,
    alloc m lo hi = (m', b) →
    unchanged_on P m m' := by
  intro m lo hi m' b H
  refine ⟨?_, ?_, ?_⟩
  · rw [nextblock_alloc H]
    bomega
  · intro b' ofs k p _ hv
    exact ⟨perm_alloc_1 H _ _ _ _, fun h => perm_alloc_4 H _ _ _ _ h
      (valid_not_valid_diff _ _ _ hv (fresh_block_alloc H))⟩
  · intro b' ofs _ hp
    have hv := perm_valid_block _ _ _ _ _ hp
    have e : m' = (alloc m lo hi).1 := by rw [H]
    subst e
    simp only [alloc]
    rw [Maps.PMap.gso _ _ _ _ (fun e => by subst e; exact Nat.lt_irrefl _ hv)]

theorem free_unchanged_on :
    ∀ m b lo hi m',
    free m b lo hi = some m' →
    (∀ i, lo ≤ i ∧ i < hi → ¬ P b i) →
    unchanged_on P m m' := by
  intro m b lo hi m' H hP
  refine ⟨?_, ?_, ?_⟩
  · rw [nextblock_free H]
    exact Nat.le_refl _
  · intro b' ofs k p hP' _
    constructor
    · intro h
      apply perm_free_1 H _ _ _ _ _ h
      by_cases hb : b' = b
      · subst hb
        by_cases h1 : ofs < lo
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : hi ≤ ofs
          · exact Or.inr (Or.inr h2)
          · exact absurd hP' (hP ofs ⟨by omega, by omega⟩)
      · exact Or.inl hb
    · exact perm_free_3 H _ _ _ _
  · intro b' ofs _ _
    rw [free_result H]
    rfl

theorem drop_perm_unchanged_on :
    ∀ m b lo hi p m',
    drop_perm m b lo hi p = some m' →
    (∀ i, lo ≤ i ∧ i < hi → ¬ P b i) →
    unchanged_on P m m' := by
  intro m b lo hi p m' H hP
  refine ⟨?_, ?_, ?_⟩
  · rw [nextblock_drop H]
    exact Nat.le_refl _
  · intro b' ofs k p' hP' _
    constructor
    · intro h
      apply perm_drop_3 H _ _ _ _ _ h
      by_cases hb : b' = b
      · subst hb
        by_cases h1 : ofs < lo
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : hi ≤ ofs
          · exact Or.inr (Or.inr h2)
          · exact absurd hP' (hP ofs ⟨by omega, by omega⟩)
      · exact Or.inl hb
    · exact perm_drop_4 H _ _ _ _
  · intro b' ofs _ _
    unfold drop_perm at H
    split at H
    · cases H; rfl
    · cases H

end UNCHANGED_ON

theorem unchanged_on_implies :
    ∀ (P Q : Values.block → Int → Prop) m m',
    unchanged_on P m m' →
    (∀ b ofs, Q b ofs → valid_block m b → P b ofs) →
    unchanged_on Q m m' := by
  intro P Q m m' H hQ
  exact ⟨H.unchanged_on_nextblock,
    fun b ofs k p hq hv => H.unchanged_on_perm b ofs k p (hQ b ofs hq hv) hv,
    fun b ofs hq hp => H.unchanged_on_contents b ofs (hQ b ofs hq (perm_valid_block _ _ _ _ _ hp)) hp⟩

/-- Lean: the packaged instance (Rocq `Module Mem <: MEM`). -/
def instMEM : Memtype.MEM where
  mem := mem
  empty := empty
  alloc := alloc
  free := free
  load := load
  store := store
  loadv := loadv
  loadv_def := by intros; rfl
  storev := storev
  storev_def := by intros; rfl
  loadbytes := loadbytes
  storebytes := storebytes
  free_list := free_list
  free_list_nil := by intros; rfl
  free_list_cons := by intro m b lo hi l'; cases h : free m b lo hi <;> simp [free_list, h]
  drop_perm := drop_perm
  nextblock := nextblock
  valid_block := valid_block
  valid_block_def := by intros; rfl
  valid_not_valid_diff := by intros; apply valid_not_valid_diff <;> assumption
  perm := perm
  perm_implies := by intros; apply perm_implies <;> assumption
  perm_cur_max := by intros; apply perm_cur_max <;> assumption
  perm_cur := by intros; apply perm_cur <;> assumption
  perm_max := by intros; apply perm_max <;> assumption
  perm_valid_block := by intros; apply perm_valid_block <;> assumption
  range_perm := range_perm
  range_perm_def := by intros; rfl
  range_perm_implies := by intros; apply range_perm_implies <;> assumption
  valid_access := valid_access
  valid_access_def := by intros; rfl
  valid_access_implies := by intros; apply valid_access_implies <;> assumption
  valid_access_valid_block := by intros; apply valid_access_valid_block <;> assumption
  valid_access_perm := by intros; apply valid_access_perm <;> assumption
  valid_pointer := valid_pointer
  valid_pointer_nonempty_perm := by intros; apply valid_pointer_nonempty_perm <;> assumption
  valid_pointer_valid_access := by intros; apply valid_pointer_valid_access <;> assumption
  weak_valid_pointer := weak_valid_pointer
  weak_valid_pointer_def := by intros; rfl
  weak_valid_pointer_spec := by intros; apply weak_valid_pointer_spec <;> assumption
  valid_pointer_implies := by intros; apply valid_pointer_implies <;> assumption
  nextblock_empty := by intros; apply nextblock_empty <;> assumption
  perm_empty := by intros; apply perm_empty <;> assumption
  valid_access_empty := by intros; apply valid_access_empty <;> assumption
  valid_access_load := by intros; apply valid_access_load <;> assumption
  load_valid_access := by intros; apply load_valid_access <;> assumption
  load_type := by intros; apply load_type <;> assumption
  load_xtype := by intros; apply load_xtype <;> assumption
  load_cast := by intros; apply load_cast <;> assumption
  load_bool_int8_unsigned := by intros; apply load_bool_int8_unsigned <;> assumption
  load_int8_signed_unsigned := by intros; apply load_int8_signed_unsigned <;> assumption
  load_int16_signed_unsigned := by intros; apply load_int16_signed_unsigned <;> assumption
  range_perm_loadbytes := by intros; apply range_perm_loadbytes <;> assumption
  loadbytes_range_perm := by intros; apply loadbytes_range_perm <;> assumption
  loadbytes_load := by intros; apply loadbytes_load <;> assumption
  load_loadbytes := by intros; apply load_loadbytes <;> assumption
  loadbytes_length := by intros; apply loadbytes_length <;> assumption
  loadbytes_empty := by intros; apply loadbytes_empty <;> assumption
  loadbytes_concat := by intros; apply loadbytes_concat <;> assumption
  loadbytes_split := by intros; apply loadbytes_split <;> assumption
  nextblock_store := by intros; apply nextblock_store <;> assumption
  store_valid_block_1 := by intros; apply store_valid_block_1 <;> assumption
  store_valid_block_2 := by intros; apply store_valid_block_2 <;> assumption
  perm_store_1 := by intros; apply perm_store_1 <;> assumption
  perm_store_2 := by intros; apply perm_store_2 <;> assumption
  valid_access_store := by intros; apply valid_access_store <;> assumption
  store_valid_access_1 := by intros; apply store_valid_access_1 <;> assumption
  store_valid_access_2 := by intros; apply store_valid_access_2 <;> assumption
  store_valid_access_3 := by intros; apply store_valid_access_3 <;> assumption
  load_store_similar := by intros; apply load_store_similar <;> assumption
  load_store_same := by intros; apply load_store_same <;> assumption
  load_store_other := by intros; apply load_store_other <;> assumption
  compat_pointer_chunks := compat_pointer_chunks
  compat_pointer_chunks_def := by intros; rfl
  load_store_pointer_overlap := by intros; apply load_store_pointer_overlap <;> assumption
  load_store_pointer_mismatch := by intros; apply load_store_pointer_mismatch <;> assumption
  load_pointer_store := by intros; apply load_pointer_store <;> assumption
  loadbytes_store_same := by intros; apply loadbytes_store_same <;> assumption
  loadbytes_store_other := by intros; apply loadbytes_store_other <;> assumption
  store_bool_unsigned_8 := by intros; apply store_bool_unsigned_8 <;> assumption
  store_signed_unsigned_8 := by intros; apply store_signed_unsigned_8 <;> assumption
  store_signed_unsigned_16 := by intros; apply store_signed_unsigned_16 <;> assumption
  store_int8_zero_ext := by intros; apply store_int8_zero_ext <;> assumption
  store_int8_sign_ext := by intros; apply store_int8_sign_ext <;> assumption
  store_int16_zero_ext := by intros; apply store_int16_zero_ext <;> assumption
  store_int16_sign_ext := by intros; apply store_int16_sign_ext <;> assumption
  range_perm_storebytes := by intros; apply range_perm_storebytes <;> assumption
  storebytes_range_perm := by intros; apply storebytes_range_perm <;> assumption
  perm_storebytes_1 := by intros; apply perm_storebytes_1 <;> assumption
  perm_storebytes_2 := by intros; apply perm_storebytes_2 <;> assumption
  storebytes_valid_access_1 := by intros; apply storebytes_valid_access_1 <;> assumption
  storebytes_valid_access_2 := by intros; apply storebytes_valid_access_2 <;> assumption
  nextblock_storebytes := by intros; apply nextblock_storebytes <;> assumption
  storebytes_valid_block_1 := by intros; apply storebytes_valid_block_1 <;> assumption
  storebytes_valid_block_2 := by intros; apply storebytes_valid_block_2 <;> assumption
  storebytes_store := by intros; apply storebytes_store <;> assumption
  store_storebytes := by intros; apply store_storebytes <;> assumption
  loadbytes_storebytes_same := by intros; apply loadbytes_storebytes_same <;> assumption
  loadbytes_storebytes_other := by intros; apply loadbytes_storebytes_other <;> assumption
  load_storebytes_other := by intros; apply load_storebytes_other <;> assumption
  storebytes_concat := by intros; apply storebytes_concat <;> assumption
  storebytes_split := by intros; apply storebytes_split <;> assumption
  alloc_result := by intros; apply alloc_result <;> assumption
  nextblock_alloc := by intros; apply nextblock_alloc <;> assumption
  valid_block_alloc := by intros; apply valid_block_alloc <;> assumption
  fresh_block_alloc := by intros; apply fresh_block_alloc <;> assumption
  valid_new_block := by intros; apply valid_new_block <;> assumption
  valid_block_alloc_inv := by intros; apply valid_block_alloc_inv <;> assumption
  perm_alloc_1 := by intros; apply perm_alloc_1 <;> assumption
  perm_alloc_2 := by intros; apply perm_alloc_2 <;> assumption
  perm_alloc_3 := by intros; apply perm_alloc_3 <;> assumption
  perm_alloc_4 := by intros; apply perm_alloc_4 <;> assumption
  perm_alloc_inv := by intros; apply perm_alloc_inv <;> assumption
  valid_access_alloc_other := by intros; apply valid_access_alloc_other <;> assumption
  valid_access_alloc_same := by intros; apply valid_access_alloc_same <;> assumption
  valid_access_alloc_inv := by intros; apply valid_access_alloc_inv <;> assumption
  load_alloc_unchanged := by intros; apply load_alloc_unchanged <;> assumption
  load_alloc_other := by intros; apply load_alloc_other <;> assumption
  load_alloc_same := by intros; apply load_alloc_same <;> assumption
  load_alloc_same' := by intros; apply load_alloc_same' <;> assumption
  range_perm_free := by intros; apply range_perm_free <;> assumption
  free_range_perm := by intros; apply free_range_perm <;> assumption
  nextblock_free := by intros; apply nextblock_free <;> assumption
  valid_block_free_1 := by intros; apply valid_block_free_1 <;> assumption
  valid_block_free_2 := by intros; apply valid_block_free_2 <;> assumption
  perm_free_1 := by intros; apply perm_free_1 <;> assumption
  perm_free_2 := by intros; apply perm_free_2 <;> assumption
  perm_free_3 := by intros; apply perm_free_3 <;> assumption
  valid_access_free_1 := by intros; apply valid_access_free_1 <;> assumption
  valid_access_free_2 := by intros; apply valid_access_free_2 <;> assumption
  valid_access_free_inv_1 := by intros; apply valid_access_free_inv_1 <;> assumption
  valid_access_free_inv_2 := by intros; apply valid_access_free_inv_2 <;> assumption
  load_free := by intros; apply load_free <;> assumption
  nextblock_drop := by intros; apply nextblock_drop <;> assumption
  drop_perm_valid_block_1 := by intros; apply drop_perm_valid_block_1 <;> assumption
  drop_perm_valid_block_2 := by intros; apply drop_perm_valid_block_2 <;> assumption
  range_perm_drop_1 := by intros; apply range_perm_drop_1 <;> assumption
  range_perm_drop_2 := by intros; apply range_perm_drop_2 <;> assumption
  perm_drop_1 := by intros; apply perm_drop_1 <;> assumption
  perm_drop_2 := by intros; apply perm_drop_2 <;> assumption
  perm_drop_3 := by intros; apply perm_drop_3 <;> assumption
  perm_drop_4 := by intros; apply perm_drop_4 <;> assumption
  load_drop := by intros; apply load_drop <;> assumption
  «extends» := «extends»
  extends_refl := by intros; apply extends_refl <;> assumption
  load_extends := by intros; apply load_extends <;> assumption
  loadv_extends := by intros; apply loadv_extends <;> assumption
  loadbytes_extends := by intros; apply loadbytes_extends <;> assumption
  store_within_extends := by intros; apply store_within_extends <;> assumption
  store_outside_extends := by intros; apply store_outside_extends <;> assumption
  storev_extends := by intros; apply storev_extends <;> assumption
  storebytes_within_extends := by intros; apply storebytes_within_extends <;> assumption
  storebytes_outside_extends := by intros; apply storebytes_outside_extends <;> assumption
  alloc_extends := by intros; apply alloc_extends <;> assumption
  free_left_extends := by intros; apply free_left_extends <;> assumption
  free_right_extends := by intros; apply free_right_extends <;> assumption
  free_parallel_extends := by intros; apply free_parallel_extends <;> assumption
  valid_block_extends := by intros; apply valid_block_extends <;> assumption
  perm_extends := by intros; apply perm_extends <;> assumption
  valid_access_extends := by intros; apply valid_access_extends <;> assumption
  valid_pointer_extends := by intros; apply valid_pointer_extends <;> assumption
  weak_valid_pointer_extends := by intros; apply weak_valid_pointer_extends <;> assumption
  inject := inject
  valid_block_inject_1 := by intros; apply valid_block_inject_1 <;> assumption
  valid_block_inject_2 := by intros; apply valid_block_inject_2 <;> assumption
  perm_inject := by intros; apply perm_inject <;> assumption
  valid_access_inject := by intros; apply valid_access_inject <;> assumption
  valid_pointer_inject := by intros; apply valid_pointer_inject <;> assumption
  weak_valid_pointer_inject := by intros; apply weak_valid_pointer_inject <;> assumption
  address_inject := by intros; apply address_inject <;> assumption
  valid_pointer_inject_no_overflow := by intros; apply valid_pointer_inject_no_overflow <;> assumption
  weak_valid_pointer_inject_no_overflow := by intros; apply weak_valid_pointer_inject_no_overflow <;> assumption
  valid_pointer_inject_val := by intros; apply valid_pointer_inject_val <;> assumption
  weak_valid_pointer_inject_val := by intros; apply weak_valid_pointer_inject_val <;> assumption
  inject_no_overlap := by intros; apply inject_no_overlap <;> assumption
  different_pointers_inject := by intros; apply different_pointers_inject <;> assumption
  load_inject := by intros; apply load_inject <;> assumption
  loadv_inject := by intros; apply loadv_inject <;> assumption
  loadbytes_inject := by intros; apply loadbytes_inject <;> assumption
  store_mapped_inject := by intros; apply store_mapped_inject <;> assumption
  store_unmapped_inject := by intros; apply store_unmapped_inject <;> assumption
  store_outside_inject := by intros; apply store_outside_inject <;> assumption
  storev_mapped_inject := by intros; apply storev_mapped_inject <;> assumption
  storebytes_mapped_inject := by intros; apply storebytes_mapped_inject <;> assumption
  storebytes_unmapped_inject := by intros; apply storebytes_unmapped_inject <;> assumption
  storebytes_outside_inject := by intros; apply storebytes_outside_inject <;> assumption
  alloc_right_inject := by intros; apply alloc_right_inject <;> assumption
  alloc_left_unmapped_inject := by intros; apply alloc_left_unmapped_inject <;> assumption
  inj_offset_aligned := inj_offset_aligned
  inj_offset_aligned_def := by intros; rfl
  alloc_left_mapped_inject := by intros; apply alloc_left_mapped_inject <;> assumption
  alloc_parallel_inject := by intros; apply alloc_parallel_inject <;> assumption
  free_inject := by intros; apply free_inject <;> assumption
  free_parallel_inject := by intros; apply free_parallel_inject <;> assumption
  drop_outside_inject := by intros; apply drop_outside_inject <;> assumption
  flat_inj := flat_inj
  flat_inj_def := by intros; rfl
  inject_neutral := inject_neutral
  neutral_inject := by intros; apply neutral_inject <;> assumption
  empty_inject_neutral := by intros; apply empty_inject_neutral <;> assumption
  alloc_inject_neutral := by intros; apply alloc_inject_neutral <;> assumption
  store_inject_neutral := by intros; apply store_inject_neutral <;> assumption
  drop_inject_neutral := by intros; apply drop_inject_neutral <;> assumption

end Mem
-- Rocq: End Mem.

-- Rocq: Notation mem := Mem.mem.
-- Lean: not exported yet (the name `mem` outside `Mem` is left to the track agent; importers write
-- `Mem.mem`).

-- Rocq: Global Opaque Mem.alloc Mem.free Mem.store Mem.load Mem.storebytes Mem.loadbytes.
-- Lean: no `Opaque` counterpart (Lean definitions are unfolded only on request).

-- Rocq: Global Hint Resolve
-- Rocq:   Mem.valid_not_valid_diff
-- Rocq:   Mem.perm_implies
-- Rocq:   Mem.perm_cur
-- Rocq:   Mem.perm_max
-- Rocq:   Mem.perm_valid_block
-- Rocq:   Mem.range_perm_implies
-- Rocq:   Mem.range_perm_cur
-- Rocq:   Mem.range_perm_max
-- Rocq:   Mem.valid_access_implies
-- Rocq:   Mem.valid_access_valid_block
-- Rocq:   Mem.valid_access_perm
-- Rocq:   Mem.valid_access_load
-- Rocq:   Mem.load_valid_access
-- Rocq:   Mem.loadbytes_range_perm
-- Rocq:   Mem.valid_access_store
-- Rocq:   Mem.perm_store_1
-- Rocq:   Mem.perm_store_2
-- Rocq:   Mem.nextblock_store
-- Rocq:   Mem.store_valid_block_1
-- Rocq:   Mem.store_valid_block_2
-- Rocq:   Mem.store_valid_access_1
-- Rocq:   Mem.store_valid_access_2
-- Rocq:   Mem.store_valid_access_3
-- Rocq:   Mem.storebytes_range_perm
-- Rocq:   Mem.perm_storebytes_1
-- Rocq:   Mem.perm_storebytes_2
-- Rocq:   Mem.storebytes_valid_access_1
-- Rocq:   Mem.storebytes_valid_access_2
-- Rocq:   Mem.nextblock_storebytes
-- Rocq:   Mem.storebytes_valid_block_1
-- Rocq:   Mem.storebytes_valid_block_2
-- Rocq:   Mem.nextblock_alloc
-- Rocq:   Mem.alloc_result
-- Rocq:   Mem.valid_block_alloc
-- Rocq:   Mem.fresh_block_alloc
-- Rocq:   Mem.valid_new_block
-- Rocq:   Mem.perm_alloc_1
-- Rocq:   Mem.perm_alloc_2
-- Rocq:   Mem.perm_alloc_3
-- Rocq:   Mem.perm_alloc_4
-- Rocq:   Mem.perm_alloc_inv
-- Rocq:   Mem.valid_access_alloc_other
-- Rocq:   Mem.valid_access_alloc_same
-- Rocq:   Mem.valid_access_alloc_inv
-- Rocq:   Mem.range_perm_free
-- Rocq:   Mem.free_range_perm
-- Rocq:   Mem.nextblock_free
-- Rocq:   Mem.valid_block_free_1
-- Rocq:   Mem.valid_block_free_2
-- Rocq:   Mem.perm_free_1
-- Rocq:   Mem.perm_free_2
-- Rocq:   Mem.perm_free_3
-- Rocq:   Mem.valid_access_free_1
-- Rocq:   Mem.valid_access_free_2
-- Rocq:   Mem.valid_access_free_inv_1
-- Rocq:   Mem.valid_access_free_inv_2
-- Rocq:   Mem.unchanged_on_refl
-- Rocq: : mem.
-- Lean: no hint databases in this port; the lemmas are applied by name.

end CompCert

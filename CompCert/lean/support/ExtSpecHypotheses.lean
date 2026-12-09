import CompCert.common.Events
import CompCert.common.Globalenvs

/-! Lean-only (`CompCert/lean/support/`, CONVENTIONS §1), no Rocq counterpart: the hypotheses of
`compileCorrect` on the external-call specification `S : ExtSpec` (decision M1: kept
verbatim from the pre-refactor port), with the minimal pre-mirror definitions they mention.

- `ExtSpec.Properties` (with `ExtcallNextblock`, `ExtcallPreservesWf`, `ExtcallInject`,
  `ExtcallInjectWf`, `ExtcallWellTyped`, `ExtcallMaxPerm`, `ExtcallReadonly`, `ExtcallMemExtends`,
  `Senv.SymbolsInject`), `ExtSpec.SingleEvents` and `ExtSpec.ReceptiveDeterminate` (with
  `ExtcallReceptive`, `ExtcallDeterm`), with the pre-refactor names, statements and proofs.
- The pre-mirror relations they are stated over, with their pre-refactor text: `MemInj`,
  `MemInj.Unmapped`, `Val.Lessdef`, `Val.LessdefList`, `Val.Inject`, `Val.InjectList`,
  `Val.hasXTypeCommon`, `Val.hasRettype`, `Memval.Inject`, `Mem.LocPred`, `Mem.LocUnmapped`,
  `Mem.LocOutOfReach`, `Mem.InjectSeparated`, `Mem.NoOverlap`, `Mem.InjectCore`, `Mem.Inject`,
  `Mem.UnchangedOn`, `Mem.OptionPermOrder`, `Mem.Wf`, `Mem.Extends`.
- Each relation with its bridge to Rocq's (equivalences, no hypothesis):
  `Val.Lessdef_iff_lessdef`, `Val.LessdefList_iff_lessdef_list`, `Val.Inject_iff_inject`,
  `Val.InjectList_iff_inject_list`, `Val.hasRettype_iff`, `Memval.Inject_iff_memval_inject`,
  `Mem.inject_iff_Inject`, `Mem.unchanged_on_iff_UnchangedOn` (with the two directions),
  `Mem.extends_iff_Extends` (with the two directions), `Mem.wf_of_fields` (every memory is `Wf`),
  and the new `Senv.SymbolsInject_iff_symbols_inject` (Rocq's `symbols_inject`).

The derived properties of external calls over Rocq's relations are in
`lean/support/ExtSpecProps.lean`. -/

namespace CompCert

-- Lean: the former name of Rocq's `meminj` and of its operations (`MemInj.Incr`, `MemInj.id`,
-- `MemInj.comp` are aliases of `inject_incr`, `inject_id`, `compose_meminj`).
abbrev MemInj := Values.meminj

namespace MemInj

/-- A source block has no target in the injection. -/
def Unmapped (f : MemInj) (b : Values.block) : Prop :=
  f b = none

end MemInj

namespace Val

open Values (val)

inductive Lessdef : Values.val → Values.val → Prop where
  | refl (v : Values.val) : Lessdef v v
  | undef (v : Values.val) : Lessdef .Vundef v

inductive LessdefList : List Values.val → List Values.val → Prop where
  | nil : LessdefList [] []
  | cons : Lessdef v tv → LessdefList vs tvs →
      LessdefList (v :: vs) (tv :: tvs)

/-- `Val.inject`: scalar values are preserved, pointers are translated by the
memory injection, and an undefined value can refine to any value. -/
inductive Inject (f : MemInj) : Values.val → Values.val → Prop where
  | int (i : I32) : Inject f (.Vint i) (.Vint i)
  | long (i : I64) : Inject f (.Vlong i) (.Vlong i)
  | float (x : CFloat) : Inject f (.Vfloat x) (.Vfloat x)
  | single (x : CFloat32) : Inject f (.Vsingle x) (.Vsingle x)
  | ptr (b₁ : Values.block) (ofs₁ : Ptrofs) (b₂ : Values.block) (ofs₂ : Ptrofs) (delta : Int)
      (mapped : f b₁ = some (b₂, delta))
      (offset : ofs₂ = Ptrofs.add ofs₁ (Ptrofs.repr delta)) :
      Inject f (.Vptr b₁ ofs₁) (.Vptr b₂ ofs₂)
  | undef (v : Values.val) : Inject f .Vundef v

/-- Pointwise lifting of `Inject` to lists. -/
inductive InjectList (f : MemInj) : List Values.val → List Values.val → Prop where
  | nil : InjectList f [] []
  | cons {v v' : Values.val} {vl vl' : List Values.val} :
      Inject f v v' → InjectList f vl vl' → InjectList f (v :: vl) (v' :: vl')

/-- Shared body of the former `hasArgtype` and `hasRettype`; they differ only on `Xany64`
    and on `Vundef`. -/
def hasXTypeCommon (v : val) (x : AST.xtype) : Option Bool :=
  match x, v with
  | .Xbool, .Vint n => some (n == 0 || n == 1)
  | .Xint8signed, .Vint n => some (n == Wrd.sign_ext 8 n)
  | .Xint8unsigned, .Vint n => some (n == Wrd.zero_ext 8 n)
  | .Xint16signed, .Vint n => some (n == Wrd.sign_ext 16 n)
  | .Xint16unsigned, .Vint n => some (n == Wrd.zero_ext 16 n)
  | .Xint, .Vint _ => some true
  | .Xint, .Vptr _ _ => some (!Archi.ptr64)
  | .Xlong, .Vlong _ => some true
  | .Xlong, .Vptr _ _ => some Archi.ptr64
  | .Xfloat, .Vfloat _ => some true
  | .Xsingle, .Vsingle _ => some true
  | .Xptr, .Vptr _ _ => some true
  | .Xptr, .Vint _ => some (!Archi.ptr64)
  | .Xptr, .Vlong _ => some Archi.ptr64
  | .Xany32, .Vint _ => some true
  | .Xany32, .Vsingle _ => some true
  | .Xany32, .Vptr _ _ => some (!Archi.ptr64)
  | _, _ => none

/-- The former `Val.hasRettype`, a decision of `Val.has_rettype` (`hasRettype_iff`). -/
def hasRettype (v : val) (x : AST.xtype) : Bool :=
  match hasXTypeCommon v x with
  | some b => b
  | none =>
      match x, v with
      | .Xany64, _ => true
      | _, .Vundef => true
      | _, _ => false

theorem hasRettype_iff (v : val) (x : AST.xtype) :
    hasRettype v x = true ↔ Values.Val.has_rettype v x := by
  cases x <;> cases v <;>
    simp [hasRettype, hasXTypeCommon, Values.Val.has_rettype, Archi.ptr64, Int.zero, Int.one,
      Wrd.zero, Wrd.one]

-- Lean: the former relations `Lessdef`/`Inject` (constructors `refl`/`undef`, `int`/.../`ptr`/`undef`)
-- coincide with Rocq's `lessdef`/`inject`.
theorem Lessdef_iff_lessdef {v w : Values.val} : Lessdef v w ↔ Values.Val.lessdef v w := by
  constructor
  · intro h; cases h
    · exact .lessdef_refl _
    · exact .lessdef_undef _
  · intro h; cases h
    · exact .refl _
    · exact .undef _

theorem LessdefList_iff_lessdef_list {vl wl : List Values.val} :
    LessdefList vl wl ↔ Values.Val.lessdef_list vl wl := by
  constructor
  · intro h; induction h with
    | nil => exact .lessdef_list_nil
    | cons hv _ ih => exact .lessdef_list_cons (Lessdef_iff_lessdef.mp hv) ih
  · intro h; induction h with
    | lessdef_list_nil => exact .nil
    | lessdef_list_cons hv _ ih => exact .cons (Lessdef_iff_lessdef.mpr hv) ih

theorem Inject_iff_inject {f : MemInj} {v w : Values.val} : Inject f v w ↔ Values.Val.inject f v w := by
  constructor
  · intro h; cases h
    · exact .inject_int _
    · exact .inject_long _
    · exact .inject_float _
    · exact .inject_single _
    · rename_i hm ho; exact .inject_ptr _ _ _ _ _ hm ho
    · exact .val_inject_undef _
  · intro h; cases h
    · exact .int _
    · exact .long _
    · exact .float _
    · exact .single _
    · rename_i hm ho; exact .ptr _ _ _ _ _ hm ho
    · exact .undef _

theorem InjectList_iff_inject_list {f : MemInj} {vl wl : List Values.val} :
    InjectList f vl wl ↔ Values.Val.inject_list f vl wl := by
  constructor
  · intro h; induction h with
    | nil => exact .inject_list_nil
    | cons hv _ ih => exact .inject_list_cons (Inject_iff_inject.mp hv) ih
  · intro h; induction h with
    | inject_list_nil => exact .nil
    | inject_list_cons hv _ ih => exact .cons (Inject_iff_inject.mpr hv) ih

end Val

namespace Memval

/-- Byte-level lifting of a memory injection (`memval_inject` in CompCert). -/
inductive Inject (f : MemInj) : Memdata.memval → Memdata.memval → Prop where
  | byte (b : CompCert.Byte) : Inject f (.Byte b) (.Byte b)
  | fragment {v v' : Values.val} (q : Memdata.quantity) (n : Nat) :
      Val.Inject f v v' → Inject f (.Fragment v q n) (.Fragment v' q n)
  | undef (mv : Memdata.memval) : Inject f .Undef mv

end Memval

namespace Mem

/-- A predicate on byte locations. -/
abbrev LocPred := Values.block → Int → Prop

/-- Locations in source blocks that are not mapped by `f`. -/
def LocUnmapped (f : MemInj) : LocPred := fun b _ => MemInj.Unmapped f b

/-- Target locations which cannot be reached from any readable source
location.  This is `Events.v`'s `loc_out_of_reach`. -/
def LocOutOfReach (f : MemInj) (m : mem) : LocPred := fun b ofs =>
  ∀ b₀ delta, f b₀ = some (b, delta) →
    Mem.permb m b₀ (ofs - delta) .Max .Nonempty = false

/-- Newly introduced mappings relate blocks that were fresh on both sides. -/
def InjectSeparated (f f' : MemInj) (m₁ m₂ : mem) : Prop :=
  ∀ b₁ b₂ delta,
    f b₁ = none → f' b₁ = some (b₂, delta) →
    Mem.validBlock m₁ b₁ = false ∧ Mem.validBlock m₂ b₂ = false

/-- The byte ranges of two distinct mapped source blocks do not overlap. -/
def NoOverlap (f : MemInj) (m : mem) : Prop :=
  ∀ b₁ b₁' delta₁ b₂ b₂' delta₂ ofs₁ ofs₂,
    b₁ ≠ b₂ →
    f b₁ = some (b₁', delta₁) →
    f b₂ = some (b₂', delta₂) →
    Mem.permb m b₁ ofs₁ .Max .Nonempty = true →
    Mem.permb m b₂ ofs₂ .Max .Nonempty = true →
    b₁' ≠ b₂' ∨ ofs₁ + delta₁ ≠ ofs₂ + delta₂

/-- The three local conditions called `mem_inj` in CompCert: permissions,
alignment, and related readable memory contents. -/
structure InjectCore (f : MemInj) (m₁ m₂ : mem) : Prop where
  perm : ∀ b₁ b₂ delta ofs k p,
    f b₁ = some (b₂, delta) →
    Mem.permb m₁ b₁ ofs k p = true →
    Mem.permb m₂ b₂ (ofs + delta) k p = true
  align : ∀ b₁ b₂ delta (chunk : AST.memory_chunk) ofs p,
    f b₁ = some (b₂, delta) →
    Mem.rangePerm m₁ b₁ ofs (ofs + (Memdata.size_chunk chunk)) .Max p = true →
    zdivides (Memdata.align_chunk chunk) delta = true
  memval : ∀ b₁ ofs b₂ delta,
    f b₁ = some (b₂, delta) →
    Mem.permb m₁ b₁ ofs .Cur .Readable = true →
    Memval.Inject f
      (Maps.ZMap.get ofs (Maps.PMap.get b₁ m₁.mem_contents))
      (Maps.ZMap.get (ofs + delta) (Maps.PMap.get b₂ m₂.mem_contents))

/-- Full CompCert memory injection. -/
structure Inject (f : MemInj) (m₁ m₂ : mem) : Prop where
  core : InjectCore f m₁ m₂
  freeblocks : ∀ b, Mem.validBlock m₁ b = false → f b = none
  mappedblocks : ∀ b b' delta,
    f b = some (b', delta) → Mem.validBlock m₂ b' = true
  noOverlap : NoOverlap f m₁
  representable : ∀ b b' delta ofs,
    f b = some (b', delta) →
    (Mem.permb m₁ b (Ptrofs.unsigned ofs) .Max .Nonempty = true ∨
      Mem.permb m₁ b (Ptrofs.unsigned ofs - 1) .Max .Nonempty = true) →
    0 ≤ delta ∧
      0 ≤ Ptrofs.unsigned ofs + delta ∧
      Ptrofs.unsigned ofs + delta ≤ Ptrofs.max_unsigned
  permInv : ∀ b₁ ofs b₂ delta k p,
    f b₁ = some (b₂, delta) →
    Mem.permb m₂ b₂ (ofs + delta) k p = true →
    Mem.permb m₁ b₁ ofs k p = true ∨
      Mem.permb m₁ b₁ ofs .Max .Nonempty = false

/-- Memory is unchanged at locations satisfying `P`.  The explicit
`validBlock` premise on `contents` replaces CompCert's erased `mem` invariant
that readable locations always belong to valid blocks. -/
structure UnchangedOn (P : LocPred) (mBefore mAfter : mem) : Prop where
  nextblock : mBefore.nextblock ≤ mAfter.nextblock
  perm : ∀ b ofs k p,
    P b ofs → Mem.validBlock mBefore b = true →
    Mem.permb mBefore b ofs k p = Mem.permb mAfter b ofs k p
  contents : ∀ b ofs,
    P b ofs → Mem.validBlock mBefore b = true →
    Mem.permb mBefore b ofs .Cur .Readable = true →
    Maps.ZMap.get ofs (Maps.PMap.get b mAfter.mem_contents) =
      Maps.ZMap.get ofs (Maps.PMap.get b mBefore.mem_contents)

def OptionPermOrder (maxPerm curPerm : Option Memtype.permission) : Prop :=
  match maxPerm, curPerm with
  | some pmax, some pcur => Memtype.permission.order pmax pcur = true
  | _, none => True
  | none, some _ => False

/-- Well-formed executable memories satisfy the three proof fields of
CompCert's `mkmem`.  `nextblockPos` records the positivity implicit in Coq's
`positive` block type and explicit in its Lean `Nat` representation. -/
structure Wf (m : mem) : Prop where
  /-- `PMap` admits the non-CompCert key `0`; actual memories retain the
  permissionless default installed by `Mem.empty`. -/
  accessDefault : m.mem_access.default = fun _ _ => none
  accessMax : ∀ b ofs,
    OptionPermOrder (Maps.PMap.get b m.mem_access ofs .Max)
      (Maps.PMap.get b m.mem_access ofs .Cur)
  nextblockNoAccess : ∀ b ofs k,
    Mem.validBlock m b = false → Maps.PMap.get b m.mem_access ofs k = none
  contentsDefault : ∀ b, (Maps.PMap.get b m.mem_contents).default = .Undef
  nextblockPos : 1 ≤ m.nextblock

/-- Every memory is well-formed: the structure `mem` carries Rocq's proof fields (decision M5,
`common/Memory.lean`), from which the five facts of `Wf` follow. Lean-only: downstream statements
with a `Wf` hypothesis keep compiling until the coordinated sweep removes those hypotheses. -/
theorem wf_of_fields (m : mem) : Wf m where
  accessDefault := Mem.access_default m
  accessMax := by
    intro b ofs
    have h := m.access_max b ofs
    unfold perm_order'' at h
    unfold OptionPermOrder
    split at h <;> simp_all [perm_order_iff_order]
  nextblockNoAccess := by
    intro b ofs k hb
    exact m.nextblock_noaccess b ofs k (by simpa [Mem.validBlock] using hb)
  contentsDefault := m.contents_default
  nextblockPos := m.nextblock_pos

/-- Memory extension, enriched with the erased `mkmem` invariants. -/
structure Extends (source target : mem) : Prop where
  nextblock : source.nextblock = target.nextblock
  perm : ∀ b ofs k p,
    Mem.permb source b ofs k p = true → Mem.permb target b ofs k p = true
  contents : ∀ b ofs,
    Mem.permb source b ofs .Cur .Readable = true →
    Memval.Inject Values.inject_id
      (Maps.ZMap.get ofs (Maps.PMap.get b source.mem_contents))
      (Maps.ZMap.get ofs (Maps.PMap.get b target.mem_contents))
  permInv : ∀ b ofs k p,
    Mem.permb target b ofs k p = true →
      Mem.permb source b ofs k p = true ∨
      Mem.permb source b ofs .Max .Nonempty = false
  sourceWf : Mem.Wf source
  targetWf : Mem.Wf target

end Mem

section Bridges

open CompCert.Memdata

namespace Memval

theorem Inject_iff_memval_inject {f : MemInj} {a b : memval} :
    Inject f a b ↔ memval_inject f a b := by
  constructor
  · intro h
    cases h with
    | byte n => exact .memval_inject_byte n
    | fragment q n hv => exact .memval_inject_frag _ _ q n (Val.Inject_iff_inject.1 hv)
    | undef mv => exact .memval_inject_undef _
  · intro h
    cases h with
    | memval_inject_byte n => exact .byte n
    | memval_inject_frag v1 v2 q n hv => exact .fragment q n (Val.Inject_iff_inject.2 hv)
    | memval_inject_undef mv => exact .undef _

end Memval

namespace Mem

private theorem zdivides_iff_dvd {p n : Int} (hp : 0 < p) : zdivides p n = true ↔ p ∣ n := by
  simp only [zdivides, zmod, beq_iff_eq]
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hp)]
  exact ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩

private theorem align_chunk_pos' (chunk : AST.memory_chunk) : 0 < align_chunk chunk := by
  cases chunk <;> decide

private theorem validBlock_eq_false_iff {m : mem} {b : Values.block} :
    validBlock m b = false ↔ ¬ valid_block m b := by
  simp [validBlock, valid_block]

private theorem validBlock_eq_true_iff {m : mem} {b : Values.block} :
    validBlock m b = true ↔ valid_block m b := by
  simp [validBlock, valid_block]

private theorem permb_eq_false_iff {m : mem} {b : Values.block} {ofs : Int} {k : Memtype.perm_kind}
    {p : Memtype.permission} : permb m b ofs k p = false ↔ ¬ perm m b ofs k p := by
  rw [← permb_iff]; simp

/-- Rocq's `Mem.inject` is the pre-mirror `Mem.Inject`. -/
theorem inject_iff_Inject {f : MemInj} {m1 m2 : mem} : inject f m1 m2 ↔ Inject f m1 m2 := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro b1 b2 delta ofs k p hf hp
      exact (permb_iff _ _ _ _ _).2 (h.mi_inj.mi_perm _ _ _ _ _ _ hf ((permb_iff _ _ _ _ _).1 hp))
    · intro b1 b2 delta chunk ofs p hf hr
      exact (zdivides_iff_dvd (align_chunk_pos' chunk)).2
        (h.mi_inj.mi_align _ _ _ chunk ofs p hf ((rangePerm_iff _ _ _ _ _ _).1 hr))
    · intro b1 ofs b2 delta hf hp
      exact Memval.Inject_iff_memval_inject.2
        (h.mi_inj.mi_memval _ _ _ _ hf ((permb_iff _ _ _ _ _).1 hp))
    · intro b hb
      exact h.mi_freeblocks b (validBlock_eq_false_iff.1 hb)
    · intro b b' delta hf
      exact validBlock_eq_true_iff.2 (h.mi_mappedblocks b b' delta hf)
    · intro b1 b1' d1 b2 b2' d2 o1 o2 hne hf1 hf2 hp1 hp2
      exact h.mi_no_overlap b1 b1' d1 b2 b2' d2 o1 o2 hne hf1 hf2
        ((permb_iff _ _ _ _ _).1 hp1) ((permb_iff _ _ _ _ _).1 hp2)
    · intro b b' delta ofs hf hp
      have := h.mi_representable b b' delta ofs hf
        (hp.imp (permb_iff _ _ _ _ _).1 (permb_iff _ _ _ _ _).1)
      exact ⟨this.1, this.2.1, this.2.2⟩
    · intro b1 ofs b2 delta k p hf hp
      exact (h.mi_perm_inv b1 ofs b2 delta k p hf ((permb_iff _ _ _ _ _).1 hp)).imp
        (permb_iff _ _ _ _ _).2 permb_eq_false_iff.2
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro b1 b2 delta ofs k p hf hp
      exact (permb_iff _ _ _ _ _).1 (h.core.perm _ _ _ _ _ _ hf ((permb_iff _ _ _ _ _).2 hp))
    · intro b1 b2 delta chunk ofs p hf hr
      exact (zdivides_iff_dvd (align_chunk_pos' chunk)).1
        (h.core.align _ _ _ chunk ofs p hf ((rangePerm_iff _ _ _ _ _ _).2 hr))
    · intro b1 ofs b2 delta hf hp
      exact Memval.Inject_iff_memval_inject.1
        (h.core.memval _ _ _ _ hf ((permb_iff _ _ _ _ _).2 hp))
    · intro b hb
      exact h.freeblocks b (validBlock_eq_false_iff.2 hb)
    · intro b b' delta hf
      exact validBlock_eq_true_iff.1 (h.mappedblocks b b' delta hf)
    · intro b1 b1' d1 b2 b2' d2 o1 o2 hne hf1 hf2 hp1 hp2
      exact h.noOverlap b1 b1' d1 b2 b2' d2 o1 o2 hne hf1 hf2
        ((permb_iff _ _ _ _ _).2 hp1) ((permb_iff _ _ _ _ _).2 hp2)
    · intro b b' delta ofs hf hp
      have := h.representable b b' delta ofs hf
        (hp.imp (permb_iff _ _ _ _ _).2 (permb_iff _ _ _ _ _).2)
      exact ⟨this.1, this.2.1, this.2.2⟩
    · intro b1 ofs b2 delta k p hf hp
      exact (h.permInv b1 ofs b2 delta k p hf ((permb_iff _ _ _ _ _).2 hp)).imp
        (permb_iff _ _ _ _ _).1 permb_eq_false_iff.1

/-- Rocq's `Mem.unchanged_on` implies the pre-mirror `Mem.UnchangedOn`. -/
theorem UnchangedOn_of_unchanged_on {P : LocPred} {m m' : mem}
    (h : unchanged_on P m m') : UnchangedOn P m m' := by
  refine ⟨h.unchanged_on_nextblock, ?_, ?_⟩
  · intro b ofs k p hP hb
    have := h.unchanged_on_perm b ofs k p hP (validBlock_eq_true_iff.1 hb)
    cases h1 : permb m b ofs k p <;> cases h2 : permb m' b ofs k p <;> try rfl
    · exact absurd ((permb_iff _ _ _ _ _).2 (this.2 ((permb_iff _ _ _ _ _).1 h2))) (by simp [h1])
    · exact absurd ((permb_iff _ _ _ _ _).2 (this.1 ((permb_iff _ _ _ _ _).1 h1))) (by simp [h2])
  · intro b ofs hP _ hp
    exact h.unchanged_on_contents b ofs hP ((permb_iff _ _ _ _ _).1 hp)

/-- The pre-mirror `Mem.UnchangedOn` implies Rocq's `Mem.unchanged_on`. -/
theorem unchanged_on_of_UnchangedOn {P : LocPred} {m m' : mem}
    (h : UnchangedOn P m m') : unchanged_on P m m' := by
  refine ⟨h.nextblock, ?_, ?_⟩
  · intro b ofs k p hP hb
    have := h.perm b ofs k p hP (validBlock_eq_true_iff.2 hb)
    rw [← permb_iff, ← permb_iff, this]
  · intro b ofs hP hp
    exact h.contents b ofs hP (validBlock_eq_true_iff.2 (perm_valid_block _ _ _ _ _ hp))
      ((permb_iff _ _ _ _ _).2 hp)

theorem extends_of_Extends {m1 m2 : Mem.mem} (h : Mem.Extends m1 m2) : Mem.extends m1 m2 := by
  refine ⟨h.nextblock, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro b1 b2 delta ofs k p hf hp
    simp only [Values.inject_id] at hf
    cases hf
    simpa [← permb_iff] using h.perm b1 ofs k p ((permb_iff _ _ _ _ _).2 hp)
  · intro b1 b2 delta chunk ofs p hf _
    simp only [Values.inject_id] at hf
    cases hf
    exact ⟨0, by simp⟩
  · intro b1 ofs b2 delta hf hp
    simp only [Values.inject_id] at hf
    cases hf
    simpa using Memval.Inject_iff_memval_inject.1 (h.contents b1 ofs ((permb_iff _ _ _ _ _).2 hp))
  · intro b ofs k p hp
    rcases h.permInv b ofs k p ((permb_iff _ _ _ _ _).2 hp) with h1 | h1
    · exact .inl ((permb_iff _ _ _ _ _).1 h1)
    · exact .inr (fun h2 => by simp [(permb_iff _ _ _ _ _).2 h2] at h1)
theorem Extends_of_extends {m1 m2 : Mem.mem} (h : Mem.extends m1 m2) : Mem.Extends m1 m2 where
  nextblock := h.mext_next
  perm := fun b ofs k p hp => by
    have := h.mext_inj.mi_perm b b 0 ofs k p rfl ((permb_iff _ _ _ _ _).1 hp)
    simpa [permb_iff] using this
  contents := fun b ofs hp => by
    have := h.mext_inj.mi_memval b ofs b 0 rfl ((permb_iff _ _ _ _ _).1 hp)
    rw [_root_.Int.add_zero] at this
    exact Memval.Inject_iff_memval_inject.2 this
  permInv := fun b ofs k p hp => by
    rcases h.mext_perm_inv b ofs k p ((permb_iff _ _ _ _ _).1 hp) with h1 | h1
    · exact .inl ((permb_iff _ _ _ _ _).2 h1)
    · right; cases hb : permb m1 b ofs .Max .Nonempty
      · rfl
      · exact absurd ((permb_iff _ _ _ _ _).1 hb) h1
  sourceWf := wf_of_fields _
  targetWf := wf_of_fields _
/-- `Mem.extends` (Rocq) is the pre-mirror `Mem.Extends` (its `Mem.Wf` fields hold for every memory). -/
theorem extends_iff_Extends (m1 m2 : Mem.mem) : Mem.extends m1 m2 ↔ Mem.Extends m1 m2 :=
  ⟨Extends_of_extends, extends_of_Extends⟩

end Mem

end Bridges

end CompCert

namespace CompCert.Mem
theorem unchanged_on_iff_UnchangedOn (P : Values.block → Int → Prop) (m1 m2 : Mem.mem) :
    Mem.unchanged_on P m1 m2 ↔ Mem.UnchangedOn P m1 m2 :=
  ⟨UnchangedOn_of_unchanged_on, unchanged_on_of_UnchangedOn⟩
end CompCert.Mem

namespace CompCert

namespace Senv

/-- CompCert's `symbols_inject`. -/
structure SymbolsInject (f : MemInj) (ge₁ ge₂ : Globalenvs.Senv.t) : Prop where
  publicSymbols : ∀ id, ge₂.public_symbol id = ge₁.public_symbol id
  mappedSymbols : ∀ id b₁ b₂ delta,
    f b₁ = some (b₂, delta) → ge₁.find_symbol id = some b₁ →
    delta = 0 ∧ ge₂.find_symbol id = some b₂
  publicMapped : ∀ id b₁,
    ge₁.public_symbol id = true → ge₁.find_symbol id = some b₁ →
    ∃ b₂, f b₁ = some (b₂, 0) ∧ ge₂.find_symbol id = some b₂
  volatileSymbols : ∀ b₁ b₂ delta,
    f b₁ = some (b₂, delta) →
    ge₂.block_is_volatile b₂ = ge₁.block_is_volatile b₁

end Senv

namespace Senv

/-- Lean: the port's `Senv.SymbolsInject` is Rocq's `symbols_inject` (common/Events), a conjunction
of the same four facts. -/
theorem SymbolsInject_iff_symbols_inject {f : MemInj} {ge₁ ge₂ : Globalenvs.Senv.t} :
    SymbolsInject f ge₁ ge₂ ↔ Events.symbols_inject f ge₁ ge₂ := by
  constructor
  · intro h; exact ⟨h.publicSymbols, h.mappedSymbols, h.publicMapped, h.volatileSymbols⟩
  · intro h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end Senv

namespace ExtSpec

/-- The trace-length fragment of CompCert's external-call properties. -/
def SingleEvents (S : ExtSpec) : Prop :=
  (∀ name sg ge vargs m t vres m',
    S.external_functions_sem name sg ge vargs m t vres m' → t.length ≤ 1) ∧
  (∀ text sg ge vargs m t vres m',
    S.inline_assembly_sem text sg ge vargs m t vres m' → t.length ≤ 1)

end ExtSpec

/-- The `nextblock` component of CompCert's external-call properties. -/
def ExtcallNextblock (sem : Events.extcall_sem) : Prop :=
  ∀ ge vargs m₁ t vres m₂, sem ge vargs m₁ t vres m₂ → m₁.nextblock ≤ m₂.nextblock

/-- Preservation of the proof-only invariants carried by actual CompCert
memories. -/
def ExtcallPreservesWf (sem : Events.extcall_sem) : Prop :=
  ∀ ge vargs m₁ t vres m₂, sem ge vargs m₁ t vres m₂ → Mem.Wf m₁ → Mem.Wf m₂

/-- CompCert's `ec_mem_inject` quantified over all raw `Mem` records, including
    those violating the erased `mkmem` invariants.  This is only a convenient
    sufficient condition (`extcallInjectWf_of_inject`) for semantics that do
    not modify memory; the faithful property is `ExtcallInjectWf` below. -/
def ExtcallInject (sem : Events.extcall_sem) : Prop :=
  ∀ ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂,
    Senv.SymbolsInject f ge₁ ge₂ →
    sem ge₁ vargs₁ m₁ t vres₁ m₂ →
    Mem.Inject f m₁ m₁' →
    Val.InjectList f vargs₁ vargs₂ →
    ∃ f' vres₂ m₂',
      sem ge₂ vargs₂ m₁' t vres₂ m₂' ∧
      Val.Inject f' vres₁ vres₂ ∧
      Mem.Inject f' m₂ m₂' ∧
      Mem.UnchangedOn (Mem.LocUnmapped f) m₁ m₂ ∧
      Mem.UnchangedOn (Mem.LocOutOfReach f m₁) m₁' m₂' ∧
      Values.inject_incr f f' ∧
      Mem.InjectSeparated f f' m₁ m₁'

/-- CompCert's `ec_mem_inject`.  In Rocq, `mem` carries the `mkmem` proof
fields (`access_max`, `nextblock_noaccess`, `contents_default`), so the
property only ranges over memories satisfying them.  The Lean `Mem` record
erases these fields, hence the explicit `Mem.Wf` premises on both source
memories; the conclusion records `Mem.Wf` of both result memories, which Rocq
obtains from their type.  The raw `ExtcallInject` above also ranges over
records violating `Mem.Wf`.  An external that, on some one-block memory,
replaces a readable `Byte` with a different `Byte` does not satisfy it, and
`ExtcallMemcpySem` is such an external (branch `scm/libc`, not merged,
`Testing/RawInjectNoWrite`). -/
def ExtcallInjectWf (sem : Events.extcall_sem) : Prop :=
  ∀ ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂,
    Senv.SymbolsInject f ge₁ ge₂ →
    sem ge₁ vargs₁ m₁ t vres₁ m₂ →
    Mem.Inject f m₁ m₁' →
    Val.InjectList f vargs₁ vargs₂ →
    Mem.Wf m₁ → Mem.Wf m₁' →
    ∃ f' vres₂ m₂',
      sem ge₂ vargs₂ m₁' t vres₂ m₂' ∧
      Val.Inject f' vres₁ vres₂ ∧
      Mem.Inject f' m₂ m₂' ∧
      Mem.UnchangedOn (Mem.LocUnmapped f) m₁ m₂ ∧
      Mem.UnchangedOn (Mem.LocOutOfReach f m₁) m₁' m₂' ∧
      Values.inject_incr f f' ∧
      Mem.InjectSeparated f f' m₁ m₁' ∧
      Mem.Wf m₂ ∧ Mem.Wf m₂'

/-- CompCert's exact `ec_well_typed`, retaining the refined result type. -/
def ExtcallWellTyped (sem : Events.extcall_sem) (sg : AST.signature) : Prop :=
  ∀ ge args m trace result m', sem ge args m trace result m' →
    Val.hasRettype result sg.sig_res = true

/-- CompCert's `ec_max_perm`. -/
def ExtcallMaxPerm (sem : Events.extcall_sem) : Prop :=
  ∀ ge args m trace result m', sem ge args m trace result m' →
    ∀ b ofs p, Mem.validBlock m b = true →
      Mem.permb m' b ofs .Max p = true → Mem.permb m b ofs .Max p = true

/-- CompCert's `ec_readonly`: an external call cannot change bytes at source
locations that were not maximally writable. -/
def ExtcallReadonly (sem : Events.extcall_sem) : Prop :=
  ∀ ge args m trace result m' b ofs size bytes,
    sem ge args m trace result m' →
    Mem.Wf m →
    Mem.validBlock m b = true →
    Mem.loadbytes m' b ofs size = some bytes →
    (∀ i, ofs ≤ i → i < ofs + size →
      Mem.permb m b i .Max .Writable = false) →
    Mem.loadbytes m b ofs size = some bytes

/-- CompCert's `ec_mem_extends`, with memory well-formedness bundled in
`Mem.Extends` because it is erased from the executable Lean memory record. -/
def ExtcallMemExtends (sem : Events.extcall_sem) : Prop :=
  ∀ ge args m₁ trace result m₂ m₁' targetArgs,
    sem ge args m₁ trace result m₂ →
    Mem.Extends m₁ m₁' →
    Val.LessdefList args targetArgs →
    ∃ targetResult m₂',
      sem ge targetArgs m₁' trace targetResult m₂' ∧
      Val.Lessdef result targetResult ∧ Mem.Extends m₂ m₂'

namespace ExtSpec

/-- The currently needed fragment of `external_functions_properties` and
    `inline_assembly_properties`.  Rocq's `mem` carries the `mkmem`
    invariants erased from the Lean record; properties that rely on them take
    explicit `Mem.Wf` premises (`ExtcallInjectWf`, `ExtcallReadonly`) or
    bundle them (`Mem.Extends`). -/
structure Properties (S : ExtSpec) : Prop where
  externalFunctionsNextblock :
    ∀ name sg, ExtcallNextblock (S.external_functions_sem name sg)
  inlineAssemblyNextblock :
    ∀ text sg, ExtcallNextblock (S.inline_assembly_sem text sg)
  externalFunctionsInject :
    ∀ name sg, ExtcallInjectWf (S.external_functions_sem name sg)
  inlineAssemblyInject :
    ∀ text sg, ExtcallInjectWf (S.inline_assembly_sem text sg)
  externalFunctionsPreservesWf :
    ∀ name sg, ExtcallPreservesWf (S.external_functions_sem name sg)
  inlineAssemblyPreservesWf :
    ∀ text sg, ExtcallPreservesWf (S.inline_assembly_sem text sg)
  externalFunctionsWellTyped :
    ∀ name sg, ExtcallWellTyped (S.external_functions_sem name sg) sg
  inlineAssemblyWellTyped :
    ∀ text sg, ExtcallWellTyped (S.inline_assembly_sem text sg) sg
  externalFunctionsMaxPerm :
    ∀ name sg, ExtcallMaxPerm (S.external_functions_sem name sg)
  inlineAssemblyMaxPerm :
    ∀ text sg, ExtcallMaxPerm (S.inline_assembly_sem text sg)
  externalFunctionsReadonly :
    ∀ name sg, ExtcallReadonly (S.external_functions_sem name sg)
  inlineAssemblyReadonly :
    ∀ text sg, ExtcallReadonly (S.inline_assembly_sem text sg)
  externalFunctionsMemExtends :
    ∀ name sg, ExtcallMemExtends (S.external_functions_sem name sg)
  inlineAssemblyMemExtends :
    ∀ text sg, ExtcallMemExtends (S.inline_assembly_sem text sg)

end ExtSpec

/-- CompCert's `ec_receptive`, at well-formed symbol environments. -/
def ExtcallReceptive (sem : Events.extcall_sem) : Prop :=
  ∀ ge vargs m t₁ vres₁ m₁ t₂, Globalenvs.Senv.Wf ge →
    sem ge vargs m t₁ vres₁ m₁ → Events.match_traces ge t₁ t₂ →
    ∃ vres₂ m₂, sem ge vargs m t₂ vres₂ m₂

/-- CompCert's `ec_determ`, at well-formed symbol environments. -/
def ExtcallDeterm (sem : Events.extcall_sem) : Prop :=
  ∀ ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂, Globalenvs.Senv.Wf ge →
    sem ge vargs m t₁ vres₁ m₁ → sem ge vargs m t₂ vres₂ m₂ →
    Events.match_traces ge t₁ t₂ ∧ (t₁ = t₂ → vres₁ = vres₂ ∧ m₁ = m₂)

namespace ExtSpec

/-- The `ec_receptive` and `ec_determ` fields of CompCert's
`external_functions_properties` and `inline_assembly_properties`: the two
opaque semantics of `S` are receptive and determinate up to `MatchTraces`.
Together with `S.SingleEvents` (`ec_trace_length`) this is what the
forward-to-backward simulation theorem needs from `S`. -/
structure ReceptiveDeterminate (S : ExtSpec) : Prop where
  externalFunctionsReceptive : ∀ name sg, ExtcallReceptive (S.external_functions_sem name sg)
  inlineAssemblyReceptive : ∀ text sg, ExtcallReceptive (S.inline_assembly_sem text sg)
  externalFunctionsDeterm : ∀ name sg, ExtcallDeterm (S.external_functions_sem name sg)
  inlineAssemblyDeterm : ∀ text sg, ExtcallDeterm (S.inline_assembly_sem text sg)

end ExtSpec

end CompCert

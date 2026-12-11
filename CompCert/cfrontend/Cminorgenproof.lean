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
import CompCert.lib.Intv
import CompCert.common.Errors
import CompCert.common.AST
import CompCert.common.Linking
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.common.Events
import CompCert.common.Globalenvs
import CompCert.common.Smallstep
import CompCert.cfrontend.Csharpminor
import CompCert.common.Switch
import CompCert.backend.Cminor
import CompCert.cfrontend.Cminorgen
import CompCert.lean.support.MapsPositive
import CompCert.lean.support.ExtSpecProps
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 cfrontend/Cminorgenproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Cminorgenproof

/-! Correctness proof for Cminor generation. -/

-- Rocq: From Coq Require Import Program.Equality Permutation Mergesort.
-- Rocq: From Coq Require Import Orders FSets FSetAVL.
-- Rocq: Require Import Coqlib Maps Ordered Errors Integers Floats.
-- Rocq: Require Intv.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Values Memory Events Globalenvs Smallstep.
-- Rocq: Require Import Csharpminor Switch Cminor Cminorgen.
-- (Lean: not opened: Ordered (the port's file does not import it), Errors (its `bind` would
-- replace Lean's `bind` in `simp` lists), Smallstep and Csharpminor (their `state` clashes with
-- Cminor's).)
open CompCert.Coqlib CompCert.Maps CompCert.Integers CompCert.Floats CompCert.AST CompCert.Linking
  CompCert.Values CompCert.Events CompCert.Globalenvs CompCert.Switch CompCert.Cminor
  CompCert.Cminorgen

-- Rocq: Local Open Scope error_monad_scope.

def match_prog (p : Csharpminor.program) (tp : Cminor.program) : Prop :=
  Linking.match_program (fun _cu f tf => transl_fundef f = .OK tf) Eq p tp

theorem transf_program_match :
    ∀ p tp, transl_program p = .OK tp → match_prog p tp := by
  intro p tp h
  exact Linking.match_transform_partial_program transl_fundef p tp h

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfPartialLink` (no declaration in
-- Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the instance is declared.
private instance TransfCminorgenLink : Linking.TransfLink match_prog :=
  Linking.TransfPartialLink transl_function

section TRANSLATION

variable {prog : Csharpminor.program}
variable {tprog : Cminor.program}
variable (TRANSL : match_prog prog tprog)
local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

-- Lean: the port's semantics take the external-call specification `S` and its properties `hS`
-- (CONVENTIONS P9).
variable (S : ExtSpec) (hS : S.Properties)

include TRANSL in
theorem symbols_preserved :
    ∀ (s : AST.ident), Genv.find_symbol tge s = Genv.find_symbol ge s :=
  Globalenvs.Genv.find_symbol_transf_partial TRANSL

include TRANSL in
theorem senv_preserved :
    Globalenvs.Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Globalenvs.Genv.senv_transf_partial TRANSL

-- Lean: `senv_preserved` as the equality of the port's symbol environments (used by the
-- simulation proofs below, where the external-call semantics is stated over the symbol
-- environment).
include TRANSL in
private theorem senv_preserved_eq :
    Genv.to_senv tge = Genv.to_senv ge :=
  SenvEq.senv_eq_of_equiv (senv_preserved TRANSL) (Globalenvs.Genv.globalenvs_match TRANSL).mge_next

include TRANSL in
theorem function_ptr_translated :
    ∀ (b : block) (f : Csharpminor.fundef),
    Genv.find_funct_ptr ge b = some f →
    ∃ tf,
    Genv.find_funct_ptr tge b = some tf ∧ transl_fundef f = .OK tf :=
  Globalenvs.Genv.find_funct_ptr_transf_partial TRANSL

include TRANSL in
theorem functions_translated :
    ∀ (v : val) (f : Csharpminor.fundef),
    Genv.find_funct ge v = some f →
    ∃ tf,
    Genv.find_funct tge v = some tf ∧ transl_fundef f = .OK tf :=
  Globalenvs.Genv.find_funct_transf_partial TRANSL

theorem sig_preserved_body :
    ∀ f tf cenv size,
    transl_funbody cenv size f = .OK tf →
    tf.fn_sig = Csharpminor.fn_sig f := by
  intro f tf cenv size h
  unfold transl_funbody at h
  cases hs : transl_stmt cenv [] f.fn_body with
  | Error msg =>
      simp only [hs, bind, Errors.bind] at h
      cases h
  | OK body =>
      simp only [hs, bind, Errors.bind, pure] at h
      cases h
      rfl

theorem sig_preserved :
    ∀ f tf,
    transl_fundef f = .OK tf →
    Cminor.funsig tf = Csharpminor.funsig f := by
  intro f tf h
  cases f with
  | External ef =>
      simp [transl_fundef, AST.transf_partial_fundef] at h
      cases h
      rfl
  | Internal fn =>
      simp only [transl_fundef, AST.transf_partial_fundef] at h
      cases ht : transl_function fn with
      | Error msg =>
          simp only [ht, Errors.res.map] at h
          cases h
      | OK tfn =>
          simp only [ht, Errors.res.map, Errors.res.OK.injEq] at h
          cases h
          unfold transl_function at ht
          cases hc : build_compilenv fn with
          | mk cenv size =>
              simp [hc] at ht
              split at ht
              · exact sig_preserved_body _ _ _ _ ht
              · simp at ht

/-! # Derived properties of memory operations -/

theorem load_freelist :
    ∀ fbl chunk m b ofs m',
    (∀ b' lo hi, (b', lo, hi) ∈ fbl → b' ≠ b) →
    Mem.free_list m fbl = some m' →
    Mem.load chunk m' b ofs = Mem.load chunk m b ofs := by
  intro fbl
  induction fbl with
  | nil =>
      intro chunk m b ofs m' _ h
      simp only [Mem.free_list, Option.some.injEq] at h
      subst h; rfl
  | cons a fbl IHfbl =>
      intro chunk m b ofs m' H H0
      obtain ⟨b', lo, hi⟩ := a
      simp only [Mem.free_list] at H0
      cases FR1 : Mem.free m b' lo hi with
      | none => rw [FR1] at H0; cases H0
      | some m1 =>
          rw [FR1] at H0
          rw [IHfbl chunk m1 b ofs m' (fun b'' lo' hi' h => H b'' lo' hi' (List.mem_cons_of_mem _ h)) H0]
          exact Mem.load_free FR1 chunk b ofs
            (.inl (Ne.symm (H b' lo hi (List.mem_cons_self ..))))

theorem perm_freelist :
    ∀ fbl m m' b ofs k p,
    Mem.free_list m fbl = some m' →
    Mem.perm m' b ofs k p →
    Mem.perm m b ofs k p := by
  intro fbl
  induction fbl with
  | nil =>
      intro m m' b ofs k p h hp
      simp only [Mem.free_list, Option.some.injEq] at h
      subst h; exact hp
  | cons a fbl IHfbl =>
      intro m m' b ofs k p H hp
      obtain ⟨b', lo, hi⟩ := a
      simp only [Mem.free_list] at H
      cases FR1 : Mem.free m b' lo hi with
      | none => rw [FR1] at H; cases H
      | some m1 =>
          rw [FR1] at H
          exact Mem.perm_free_3 FR1 b ofs k p (IHfbl m1 m' b ofs k p H hp)

theorem nextblock_freelist :
    ∀ fbl m m',
    Mem.free_list m fbl = some m' →
    Mem.nextblock m' = Mem.nextblock m := by
  intro fbl
  induction fbl with
  | nil =>
      intro m m' h
      simp only [Mem.free_list, Option.some.injEq] at h
      subst h; rfl
  | cons a fbl IHfbl =>
      intro m m' H
      obtain ⟨b, lo, hi⟩ := a
      simp only [Mem.free_list] at H
      cases FR1 : Mem.free m b lo hi with
      | none => rw [FR1] at H; cases H
      | some m1 =>
          rw [FR1] at H
          rw [IHfbl m1 m' H]
          exact Mem.nextblock_free FR1

theorem free_list_freeable :
    ∀ l m m',
    Mem.free_list m l = some m' →
    ∀ b lo hi,
    (b, lo, hi) ∈ l → Mem.range_perm m b lo hi .Cur .Freeable := by
  intro l
  induction l with
  | nil => intro m m' _ b lo hi h; cases h
  | cons a l IHl =>
      intro m m' H b lo hi H0
      obtain ⟨b', lo', hi'⟩ := a
      simp only [Mem.free_list] at H
      cases FREE1 : Mem.free m b' lo' hi' with
      | none => rw [FREE1] at H; cases H
      | some m1 =>
          rw [FREE1] at H
          rcases List.mem_cons.1 H0 with h | h
          · cases h
            exact Mem.free_range_perm FREE1
          · intro ofs hofs
            exact Mem.perm_free_3 FREE1 b ofs .Cur .Freeable (IHl m1 m' H b lo hi h ofs hofs)

theorem nextblock_storev :
    ∀ chunk m addr v m',
    Mem.storev chunk m addr v = some m' → Mem.nextblock m' = Mem.nextblock m := by
  intro chunk m addr v m' h
  unfold Mem.storev at h
  cases addr <;> try cases h
  exact Mem.nextblock_store h

/-! # Correspondence between C#minor's and Cminor's environments and memory states -/

/-! In C#minor, every variable is stored in a separate memory block.
  In the corresponding Cminor code, these variables become sub-blocks
  of the stack data block.  We capture these changes in memory via a
  memory injection `f`:
  `f b = Some(b', ofs)` means that C#minor block `b` corresponds
  to a sub-block of Cminor block `b` at offset `ofs`.

  A memory injection `f` defines a relation `Val.inject f` between
  values and a relation `Mem.inject f` between memory states.  These
  relations will be used intensively in our proof of simulation
  between C#minor and Cminor executions. -/

/-! ## Matching between Cshaprminor's temporaries and Cminor's variables -/
def match_temps (f : meminj) (le : Csharpminor.temp_env) (te : Cminor.env) : Prop :=
  ∀ id v, (le ! id) = some v → ∃ v', (te ! id) = some v' ∧ Val.inject f v v'

theorem match_temps_invariant :
    ∀ f f' le te,
    match_temps f le te →
    inject_incr f f' →
    match_temps f' le te := by
  intro f f' le te hmatch hincr id v hget
  obtain ⟨v', hget', hinj⟩ := hmatch id v hget
  exact ⟨v', hget', val_inject_incr _ _ _ _ hincr hinj⟩

-- Lean: the previous port's version with the positivity of `id` (`positive = Nat`), used to prove
-- Rocq's statement, which needs none (`PTree.set 0` is the identity).
private theorem match_temps_assign_pos {f : meminj} {le : Csharpminor.temp_env} {te : Cminor.env}
    {id : AST.ident} {v tv : val} (hid : 1 ≤ id)
    (hmatch : match_temps f le te) (hval : Val.inject f v tv) :
    match_temps f (le.set id v) (te.set id tv) := by
  intro id' value hget
  by_cases heq : id' = id
  · subst id'
    rw [Maps.PTree.gss _ hid _ _] at hget
    cases hget
    exact ⟨tv, Maps.PTree.gss _ hid tv te, hval⟩
  · rw [Maps.PTree.gso _ _ _ _ heq] at hget
    obtain ⟨value', hget', hinj⟩ := hmatch id' value hget
    exact ⟨value', by rwa [Maps.PTree.gso _ _ _ _ heq], hinj⟩

theorem match_temps_assign :
    ∀ f le te id v tv,
    match_temps f le te →
    Val.inject f v tv →
    match_temps f (PTree.set id v le) (PTree.set id tv te) := by
  intro f le te id v tv hmatch hval
  cases id with
  | zero => simpa [PTree.set.eq_def] using hmatch
  | succ id => exact match_temps_assign_pos (Nat.succ_le_succ (Nat.zero_le id)) hmatch hval

/-! ## Matching between C#minor's variable environment and Cminor's stack pointer -/

inductive match_var (f : meminj) (sp : block) : Option (block × Int) → Option Int → Prop where
  | match_var_local (b : block) (sz ofs : Int) :
      Val.inject f (.Vptr b Ptrofs.zero) (.Vptr sp (Ptrofs.repr ofs)) →
      match_var f sp (some (b, sz)) (some ofs)
  | match_var_global :
      match_var f sp none none

-- Lean: the previous port's `matchVarInvariant` (used by `match_env_invariant`).
private theorem match_var_invariant {f f' : meminj} {sp : block}
    {source : Option (block × Int)} {target : Option Int}
    (hincr : inject_incr f f') (hmatch : match_var f sp source target) :
    match_var f' sp source target := by
  cases hmatch with
  | match_var_local b sz ofs hval => exact .match_var_local b sz ofs (val_inject_incr _ _ _ _ hincr hval)
  | match_var_global => exact .match_var_global

/-- Matching between a C#minor environment `e` and a Cminor
  stack pointer `sp`. The `lo` and `hi` parameters delimit the range
  of addresses for the blocks referenced from `te`. -/
structure match_env (f : meminj) (cenv : compilenv) (e : Csharpminor.env) (sp lo hi : block) :
    Prop where
  mk_match_env ::
  /-- C#minor local variables match sub-blocks of the Cminor stack data block. -/
  me_vars :
    ∀ id, match_var f sp (e ! id) (cenv ! id)
  /-- `lo, hi` is a proper interval. -/
  me_low_high :
    Ple lo hi
  /-- Every block appearing in the C#minor environment `e` must be
  in the range `lo, hi`. -/
  me_bounded :
    ∀ id b sz, PTree.get id e = some (b, sz) → Ple lo b ∧ Plt b hi
  /-- All blocks mapped to sub-blocks of the Cminor stack data must be
    images of variables from the C#minor environment `e` -/
  me_inv :
    ∀ b delta,
    f b = some (sp, delta) →
    ∃ id, ∃ sz, PTree.get id e = some (b, sz)
  /-- All C#minor blocks below `lo` (i.e. allocated before the blocks
  referenced from `e`) must map to blocks that are below `sp`
  (i.e. allocated before the stack data for the current Cminor function). -/
  me_incr :
    ∀ b tb delta,
    f b = some (tb, delta) → Plt b lo → Plt tb sp

-- Rocq: Ltac geninv x := let H := fresh in (generalize x; intro H; inv H).

theorem match_env_invariant :
    ∀ f1 cenv e sp lo hi f2,
    match_env f1 cenv e sp lo hi →
    inject_incr f1 f2 →
    (∀ b delta, f2 b = some (sp, delta) → f1 b = some (sp, delta)) →
    (∀ b, Plt b lo → f2 b = f1 b) →
    match_env f2 cenv e sp lo hi := by
  intro f cenv e sp lo hi f' hmatch hincr hsp hbelow
  refine {
    me_vars := ?_
    me_low_high := hmatch.me_low_high
    me_bounded := hmatch.me_bounded
    me_inv := ?_
    me_incr := ?_ }
  · intro id
    exact match_var_invariant hincr (hmatch.me_vars id)
  · intro b delta hm
    exact hmatch.me_inv b delta (hsp b delta hm)
  · intro b tb delta hm hlt
    rw [hbelow b hlt] at hm
    exact hmatch.me_incr b tb delta hm hlt

/-- `match_env` and external calls -/
theorem inject_incr_separated_same :
    ∀ f1 f2 m1 m1',
    inject_incr f1 f2 → Events.inject_separated f1 f2 m1 m1' →
    ∀ b, Mem.valid_block m1 b → f2 b = f1 b := by
  intro f1 f2 m1 m1' hincr hsep b hb
  cases EQ : f1 b with
  | some p => obtain ⟨b', delta⟩ := p; rw [hincr _ _ _ EQ]
  | none =>
    cases EQ1 : f2 b with
    | none => rfl
    | some p =>
      obtain ⟨b'1, delta1⟩ := p
      exact absurd hb (hsep _ _ _ EQ EQ1).1

theorem inject_incr_separated_same' :
    ∀ f1 f2 m1 m1',
    inject_incr f1 f2 → Events.inject_separated f1 f2 m1 m1' →
    ∀ b b' delta,
    f2 b = some (b', delta) → Mem.valid_block m1' b' → f1 b = some (b', delta) := by
  intro f1 f2 m1 m1' hincr hsep b b' delta hm hb
  cases EQ : f1 b with
  | some p =>
    obtain ⟨b'', delta''⟩ := p
    rw [hincr _ _ _ EQ] at hm; rw [hm]
  | none => exact absurd hb (hsep _ _ _ EQ hm).2

theorem match_env_external_call :
    ∀ f1 cenv e sp lo hi f2 m1 m1',
    match_env f1 cenv e sp lo hi →
    inject_incr f1 f2 →
    Events.inject_separated f1 f2 m1 m1' →
    Ple hi (Mem.nextblock m1) → Plt sp (Mem.nextblock m1') →
    match_env f2 cenv e sp lo hi := by
  intro f cenv e sp lo hi f' m tm hmatch hincr hsep hhi hsp
  apply match_env_invariant _ _ _ _ _ _ _ hmatch hincr
  · intro b delta hm
    exact inject_incr_separated_same' _ _ _ _ hincr hsep b sp delta hm hsp
  · intro b hlt
    exact inject_incr_separated_same _ _ _ _ hincr hsep b
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt hmatch.me_low_high) hhi)

-- Lean: the components of `Mem.alloc`, by definition (Rocq's `Mem.nextblock_alloc`, `Mem.alloc_result`).
private theorem alloc_nextblock_eq (m : Mem.mem) (lo hi : Int) :
    (Mem.alloc m lo hi).1.nextblock = m.nextblock + 1 := rfl
private theorem alloc_block_eq (m : Mem.mem) (lo hi : Int) :
    (Mem.alloc m lo hi).2 = m.nextblock := rfl

-- Lean: the previous port's `match_env_alloc_gen`: Rocq's `PTree.remove id cenv` given by its effect on
-- the other keys (`hold`), and the positivity of `id`.
private theorem match_env_alloc_gen {f₁ f₂ : meminj} {id : AST.ident}
    {oldCenv cenv : compilenv} {e : Csharpminor.env}
    {sp lo : block} {m : Mem.mem} {size ofs : Int}
    (hid : 1 ≤ id)
    (hmatch : match_env f₁ oldCenv e sp lo m.nextblock)
    (hcenv : cenv.get id = some ofs)
    (hold : ∀ id', id' ≠ id → oldCenv.get id' = cenv.get id')
    (hincr : inject_incr f₁ f₂)
    (hnew : f₂ (Mem.alloc m 0 size).2 = some (sp, ofs))
    (hother : ∀ b', b' ≠ (Mem.alloc m 0 size).2 → f₂ b' = f₁ b')
    (hunbound : e.get id = none) :
    match_env f₂ cenv (e.set id ((Mem.alloc m 0 size).2, size)) sp lo
      (Mem.alloc m 0 size).1.nextblock := by
  have hblock : (Mem.alloc m 0 size).2 = m.nextblock := alloc_block_eq m 0 size
  refine {
    me_vars := ?_
    me_low_high := ?_
    me_bounded := ?_
    me_inv := ?_
    me_incr := ?_ }
  · intro id'
    by_cases heq : id' = id
    · subst id'
      rw [Maps.PTree.gss _ hid _ _, hcenv]
      apply match_var.match_var_local
      apply Val.inject.inject_ptr _ _ _ _ _ hnew
      simp [Ptrofs.zero, Ptrofs.add, Wrd.add]
    · rw [Maps.PTree.gso _ _ _ _ heq, ← hold id' heq]
      exact match_var_invariant hincr (hmatch.me_vars id')
  · simpa only [alloc_nextblock_eq] using Nat.le_succ_of_le hmatch.me_low_high
  · intro id' b bsize hget
    by_cases heq : id' = id
    · subst id'
      rw [Maps.PTree.gss _ hid _ _] at hget
      cases hget
      constructor
      · rw [hblock]
        exact hmatch.me_low_high
      · simp only [alloc_nextblock_eq]
        exact Nat.lt_succ_self _
    · rw [Maps.PTree.gso _ _ _ _ heq] at hget
      obtain ⟨hlo, hhi⟩ := hmatch.me_bounded id' b bsize hget
      exact ⟨hlo, Nat.lt.step hhi⟩
  · intro b delta hm
    by_cases heq : b = (Mem.alloc m 0 size).2
    · subst b
      rw [hnew] at hm
      cases hm
      exact ⟨id, size, Maps.PTree.gss _ hid _ _⟩
    · rw [hother b heq] at hm
      obtain ⟨id', size', hget⟩ := hmatch.me_inv b delta hm
      have hidne : id' ≠ id := by
        intro he
        subst id'
        rw [hunbound] at hget
        contradiction
      exact ⟨id', size', by rwa [Maps.PTree.gso _ _ _ _ hidne]⟩
  · intro b tb delta hm hblo
    have hbne : b ≠ (Mem.alloc m 0 size).2 := by
      intro heq
      rw [heq, hblock] at hblo
      exact (Nat.not_lt_of_ge hmatch.me_low_high hblo).elim
    rw [hother b hbne] at hm
    exact hmatch.me_incr b tb delta hm hblo

/-- `match_env` and allocations -/
theorem match_env_alloc :
    ∀ f1 id cenv e sp lo m1 sz m2 b ofs f2,
    match_env f1 (PTree.remove id cenv) e sp lo (Mem.nextblock m1) →
    Mem.alloc m1 0 sz = (m2, b) →
    (cenv ! id) = some ofs →
    inject_incr f1 f2 →
    f2 b = some (sp, ofs) →
    (∀ b', b' ≠ b → f2 b' = f1 b') →
    (e ! id) = none →
    match_env f2 cenv (PTree.set id (b, sz) e) sp lo (Mem.nextblock m2) := by
  intro f1 id cenv e sp lo m1 sz m2 b ofs f2 hmatch halloc hcenv hincr hnew hother hunbound
  have hm2 : m2 = (Mem.alloc m1 0 sz).1 := by rw [halloc]
  have hb : b = (Mem.alloc m1 0 sz).2 := by rw [halloc]
  subst hm2 hb
  exact match_env_alloc_gen (PTree.get_pos hcenv) hmatch hcenv
    (fun id' hne => PTree.gro id' id cenv hne) hincr hnew hother hunbound

/-- The sizes of blocks appearing in `e` are respected. -/
def match_bounds (e : Csharpminor.env) (m : Mem.mem) : Prop :=
  ∀ id b sz ofs p,
  PTree.get id e = some (b, sz) → Mem.perm m b ofs .Max p → 0 ≤ ofs ∧ ofs < sz

theorem match_bounds_invariant :
    ∀ e m1 m2,
    match_bounds e m1 →
    (∀ id b sz ofs p,
     PTree.get id e = some (b, sz) → Mem.perm m2 b ofs .Max p → Mem.perm m1 b ofs .Max p) →
    match_bounds e m2 := by
  intro e m₁ m₂ hmatch hperm id b sz ofs p hget hp
  exact hmatch id b sz ofs p hget (hperm id b sz ofs p hget hp)

/-! ## Permissions on the Cminor stack block -/

/-- The parts of the Cminor stack data block that are not images of
    C#minor local variable blocks remain freeable at all times. -/
inductive is_reachable_from_env (f : meminj) (e : Csharpminor.env) (sp : block) (ofs : Int) :
    Prop where
  | is_reachable_intro (id : AST.ident) (b : block) (sz delta : Int) :
      (e ! id) = some (b, sz) →
      f b = some (sp, delta) →
      delta ≤ ofs ∧ ofs < delta + sz →
      is_reachable_from_env f e sp ofs

def padding_freeable (f : meminj) (e : Csharpminor.env) (tm : Mem.mem) (sp : block) (sz : Int) :
    Prop :=
  ∀ ofs,
  0 ≤ ofs ∧ ofs < sz → Mem.perm tm sp ofs .Cur .Freeable ∨ is_reachable_from_env f e sp ofs

theorem padding_freeable_invariant :
    ∀ f1 e tm1 sp sz cenv lo hi f2 tm2,
    padding_freeable f1 e tm1 sp sz →
    match_env f1 cenv e sp lo hi →
    (∀ ofs, Mem.perm tm1 sp ofs .Cur .Freeable → Mem.perm tm2 sp ofs .Cur .Freeable) →
    (∀ b, Plt b hi → f2 b = f1 b) →
    padding_freeable f2 e tm2 sp sz := by
  intro f e tm sp sz cenv lo hi f' tm' hpad henv hperm hstable ofs hofs
  rcases hpad ofs hofs with hp | hr
  · exact Or.inl (hperm ofs hp)
  · rcases hr with ⟨id, b, bsz, delta, hget, hmap, hd⟩
    have hb := (henv.me_bounded id b bsz hget).2
    exact Or.inr (.is_reachable_intro id b bsz delta hget (by rwa [hstable b hb]) hd)

/-- Decidability of the `is_reachable_from_env` predicate. -/
theorem is_reachable_from_env_dec :
    ∀ f e sp ofs, is_reachable_from_env f e sp ofs ∨ ¬ is_reachable_from_env f e sp ofs := by
  intro f e sp ofs
  exact Classical.em _

/-! # Correspondence between global environments -/

-- Lean: Rocq's single-constructor inductive is a structure whose fields are the named constructor
-- arguments; `prog` is explicit (the closed-section signature).
variable (prog) in
/-- Global environments match if the memory injection `f` leaves unchanged
  the references to global symbols and functions. -/
structure match_globalenvs (f : meminj) (bound : block) : Prop where
  mk_match_globalenvs ::
  DOMAIN : ∀ b, Plt b bound → f b = some (b, 0)
  IMAGE : ∀ b1 b2 delta, f b1 = some (b2, delta) → Plt b2 bound → b1 = b2
  SYMBOLS : ∀ id b, Genv.find_symbol ge id = some b → Plt b bound
  FUNCTIONS : ∀ b fd, Genv.find_funct_ptr ge b = some fd → Plt b bound
  VARINFOS : ∀ b gv, Genv.find_var_info ge b = some gv → Plt b bound

-- Lean: invariance of `match_globalenvs` (the `mcs_nil` case of Rocq's `match_callstack_invariant`).
private theorem match_globalenvs_invariant {f f' : meminj}
    {bound : block} (hmatch : match_globalenvs prog f bound)
    (hsource : ∀ b, b < bound → f' b = f b)
    (htarget : ∀ b b' delta, f' b = some (b', delta) → b' < bound →
      f b = some (b', delta)) : match_globalenvs prog f' bound where
  DOMAIN b hb := by rw [hsource b hb]; exact hmatch.DOMAIN b hb
  IMAGE b₁ b₂ delta hm hb := hmatch.IMAGE b₁ b₂ delta (htarget b₁ b₂ delta hm hb) hb
  SYMBOLS := hmatch.SYMBOLS
  FUNCTIONS := hmatch.FUNCTIONS
  VARINFOS := hmatch.VARINFOS

theorem inj_preserves_globals :
    ∀ f hi,
    match_globalenvs prog f hi →
    Events.meminj_preserves_globals ge f := by
  intro f hi h
  refine ⟨fun id b hs => h.DOMAIN b (h.SYMBOLS id b hs),
    fun b gv hv => h.DOMAIN b (h.VARINFOS b gv hv), ?_⟩
  intro b1 b2 delta gv hv hm
  exact (h.IMAGE b1 b2 delta hm (h.VARINFOS b2 gv hv)).symm

-- Lean: the port's external-call laws take `Events.symbols_inject` (Rocq's `symbols_inject`), which
-- Rocq derives from `meminj_preserves_globals`; the target symbol environment may be any
-- environment observationally equivalent to the source one.
private theorem match_globalenvs_symbols_inject_of_equiv {target : Senv.t} {f : meminj} {bound : block}
    (hmatch : match_globalenvs prog f bound)
    (hpublic : ∀ id, target.public_symbol id = Genv.public_symbol ge id)
    (hsymbol : ∀ id, target.find_symbol id = Genv.find_symbol ge id)
    (hvolatile : ∀ b, target.block_is_volatile b = Genv.block_is_volatile ge b) :
    Events.symbols_inject f (Genv.to_senv ge) target := by
  refine ⟨hpublic, ?_, ?_, ?_⟩
  · intro id b₁ b₂ delta hm hs
    have hdomain := hmatch.DOMAIN b₁ (hmatch.SYMBOLS id b₁ hs)
    rw [hdomain] at hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨rfl, by rw [hsymbol]; exact hs⟩
  · intro id b hpublic hs
    exact ⟨b, hmatch.DOMAIN b (hmatch.SYMBOLS id b hs), by rw [hsymbol]; exact hs⟩
  · intro b₁ b₂ delta hm
    cases hv₁ : Genv.find_var_info ge b₁ with
    | some gv₁ =>
        have hdomain := hmatch.DOMAIN b₁ (hmatch.VARINFOS b₁ gv₁ hv₁)
        rw [hdomain] at hm
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        exact hvolatile b₁
    | none =>
        cases hv₂ : Genv.find_var_info ge b₂ with
        | none =>
            rw [hvolatile]
            simp [Genv.block_is_volatile, hv₁, hv₂]
        | some gv₂ =>
            have heq := hmatch.IMAGE b₁ b₂ delta hm
              (hmatch.VARINFOS b₂ gv₂ hv₂)
            subst b₂
            exact hvolatile b₁

-- Lean: the same, for the source global environment itself.
private theorem match_globalenvs_symbols_inject {f : meminj}
    {bound : block} (hmatch : match_globalenvs prog f bound) :
    Events.symbols_inject f (Genv.to_senv ge) (Genv.to_senv ge) :=
  match_globalenvs_symbols_inject_of_equiv hmatch (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-! # Invariant on abstract call stacks -/

/-- Call stacks represent abstractly the execution state of the current
  C#minor and Cminor functions, as well as the states of the
  calling functions.  A call stack is a list of frames, each frame
  collecting information on the current execution state of a C#minor
  function and its Cminor translation. -/
-- Lean: a one-constructor `structure` for Rocq's `Inductive frame` with the single constructor
-- `Frame` (same constructor and argument order; the structure adds the field projections).
structure frame : Type where
  Frame ::
  cenv : compilenv
  tf : Cminor.function
  e : Csharpminor.env
  le : Csharpminor.temp_env
  te : Cminor.env
  sp : block
  lo : block
  hi : block

export frame (Frame)

abbrev callstack : Type := List frame

variable (prog) in
/-- Matching of call stacks imply:
- matching of environments for each of the frames
- matching of the global environments
- separation conditions over the memory blocks allocated for C#minor local variables;
- separation conditions over the memory blocks allocated for Cminor stack data;
- freeable permissions on the parts of the Cminor stack data blocks
  that are not images of C#minor local variable blocks. -/
inductive match_callstack (f : meminj) (m : Mem.mem) (tm : Mem.mem) :
    callstack → block → block → Prop where
  | mcs_nil (hi bound tbound : block) :
      match_globalenvs prog f hi →
      Ple hi bound → Ple hi tbound →
      match_callstack f m tm [] bound tbound
  | mcs_cons (cenv : compilenv) (tf : Cminor.function)
      (e : Csharpminor.env) (le : Csharpminor.temp_env) (te : Cminor.env)
      (sp lo hi : block) (cs : callstack) (bound tbound : block)
      (BOUND : Ple hi bound)
      (TBOUND : Plt sp tbound)
      (MTMP : match_temps f le te)
      (MENV : match_env f cenv e sp lo hi)
      -- Lean: Rocq names this premise `BOUND` a second time (shadowing the first); renamed `BOUND'`.
      (BOUND' : match_bounds e m)
      (PERM : padding_freeable f e tm sp tf.fn_stackspace)
      (MCS : match_callstack f m tm cs lo sp) :
      match_callstack f m tm (Frame cenv tf e le te sp lo hi :: cs) bound tbound

/-- `match_callstack` implies `match_globalenvs`. -/
theorem match_callstack_match_globalenvs :
    ∀ f m tm cs bound tbound,
    match_callstack prog f m tm cs bound tbound →
    ∃ hi, match_globalenvs prog f hi := by
  intro f m tm cs bound tbound hmatch
  induction cs generalizing bound tbound with
  | nil =>
      cases hmatch with
      | mcs_nil hi _ _ hglobals _ _ => exact ⟨hi, hglobals⟩
  | cons _ cs ih =>
      cases hmatch with
      | mcs_cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ htail => exact ih _ _ htail

/-- Invariance properties for `match_callstack`. -/
theorem match_callstack_invariant :
    ∀ f1 m1 tm1 f2 m2 tm2 cs bound tbound,
    match_callstack prog f1 m1 tm1 cs bound tbound →
    inject_incr f1 f2 →
    (∀ b ofs p, Plt b bound → Mem.perm m2 b ofs .Max p → Mem.perm m1 b ofs .Max p) →
    (∀ sp ofs, Plt sp tbound → Mem.perm tm1 sp ofs .Cur .Freeable →
      Mem.perm tm2 sp ofs .Cur .Freeable) →
    (∀ b, Plt b bound → f2 b = f1 b) →
    (∀ b b' delta, f2 b = some (b', delta) → Plt b' tbound → f1 b = some (b', delta)) →
    match_callstack prog f2 m2 tm2 cs bound tbound := by
  intro f₁ m₁ tm₁ f₂ m₂ tm₂ cs bound tbound hmatch hincr hpermSource hpermTarget hsource htarget
  induction cs generalizing bound tbound with
  | nil =>
      cases hmatch with
      | mcs_nil hi _ _ hglobals hb htb =>
          apply match_callstack.mcs_nil hi bound tbound
          · apply match_globalenvs_invariant hglobals
            · intro b hlt
              exact hsource b (Nat.lt_of_lt_of_le hlt hb)
            · intro b b' delta hm hlt
              exact htarget b b' delta hm (Nat.lt_of_lt_of_le hlt htb)
          · exact hb
          · exact htb
  | cons _ cs ih =>
      cases hmatch with
      | mcs_cons cenv tf e le te sp lo hi _ _ _ hb htb htemps henv hbounds hpad htail =>
          apply match_callstack.mcs_cons cenv tf e le te sp lo hi cs bound tbound
          · exact hb
          · exact htb
          · exact match_temps_invariant _ _ _ _ htemps hincr
          · apply match_env_invariant _ _ _ _ _ _ _ henv hincr
            · intro b delta hm
              exact htarget b sp delta hm htb
            · intro b hlt
              exact hsource b
                (Nat.lt_of_lt_of_le
                  (Nat.lt_of_lt_of_le hlt henv.me_low_high) hb)
          · apply match_bounds_invariant _ _ _ hbounds
            intro id b sz ofs p hget hp
            exact hpermSource b ofs p
              (Nat.lt_of_lt_of_le (henv.me_bounded id b sz hget).2 hb) hp
          · apply padding_freeable_invariant _ _ _ _ _ _ _ _ _ _ hpad henv
            · intro ofs hp
              exact hpermTarget sp ofs htb hp
            · intro b hlt
              exact hsource b (Nat.lt_of_lt_of_le hlt hb)
          · apply ih _ _ htail
            · intro b ofs p hlt hp
              exact hpermSource b ofs p
                (Nat.lt_of_lt_of_le
                  (Nat.lt_of_lt_of_le hlt henv.me_low_high) hb) hp
            · intro sp' ofs hlt hp
              exact hpermTarget sp' ofs (Nat.lt_trans hlt htb) hp
            · intro b hlt
              exact hsource b
                (Nat.lt_of_lt_of_le
                  (Nat.lt_of_lt_of_le hlt henv.me_low_high) hb)
            · intro b b' delta hm hlt
              exact htarget b b' delta hm (Nat.lt_trans hlt htb)

theorem match_callstack_incr_bound :
    ∀ f m tm cs bound tbound bound' tbound',
    match_callstack prog f m tm cs bound tbound →
    Ple bound bound' → Ple tbound tbound' →
    match_callstack prog f m tm cs bound' tbound' := by
  intro f m tm cs bound tbound bound' tbound' hmatch hbound htbound
  cases hmatch with
  | mcs_nil hi _ _ hglobals hb htb =>
      exact .mcs_nil hi bound' tbound' hglobals
        (Nat.le_trans hb hbound) (Nat.le_trans htb htbound)
  | mcs_cons cenv tf e le te sp lo hi cs _ _ hb htb htemps henv hbounds hpad hcs =>
      exact .mcs_cons cenv tf e le te sp lo hi cs bound' tbound'
        (Nat.le_trans hb hbound) (Nat.lt_of_lt_of_le htb htbound)
        htemps henv hbounds hpad hcs

/-- Assigning a temporary variable. -/
theorem match_callstack_set_temp :
    ∀ f cenv e le te sp lo hi cs bound tbound m tm tf id v tv,
    Val.inject f v tv →
    match_callstack prog f m tm (Frame cenv tf e le te sp lo hi :: cs) bound tbound →
    match_callstack prog f m tm
      (Frame cenv tf e (PTree.set id v le) (PTree.set id tv te) sp lo hi :: cs) bound tbound := by
  intro f cenv e le te sp lo hi cs bound tbound m tm tf id v tv hval hmatch
  cases hmatch with
  | mcs_cons cenv tf e le te sp lo hi cs bound tbound hb htb htemps henv hbounds hpad hcs =>
      exact .mcs_cons cenv tf e (le.set id v) (te.set id tv) sp lo hi cs bound tbound
        hb htb (match_temps_assign _ _ _ _ _ _ htemps hval) henv hbounds hpad hcs

/-! Preservation of `match_callstack` by freeing all blocks allocated
  for local variables at function entry (on the C#minor side)
  and simultaneously freeing the Cminor stack data block. -/
theorem in_blocks_of_env :
    ∀ e id b sz,
    (e ! id) = some (b, sz) → (b, 0, sz) ∈ Csharpminor.blocks_of_env e := by
  intro e id b sz hget
  unfold Csharpminor.blocks_of_env
  exact List.mem_map_of_mem (f := Csharpminor.block_of_binding)
    (PTree.elements_correct e id (b, sz) hget)

theorem in_blocks_of_env_inv :
    ∀ b lo hi e,
    (b, lo, hi) ∈ Csharpminor.blocks_of_env e →
    ∃ id, (e ! id) = some (b, hi) ∧ lo = 0 := by
  intro b lo hi e hmem
  simp only [Csharpminor.blocks_of_env, List.mem_map] at hmem
  obtain ⟨⟨id, b', sz⟩, helem, heq⟩ := hmem
  simp only [Csharpminor.block_of_binding, Prod.mk.injEq] at heq
  rcases heq with ⟨hb, hlo, hhi⟩
  subst b' lo sz
  exact ⟨id, PTree.elements_complete e id (b, hi) helem, rfl⟩

theorem match_callstack_freelist :
    ∀ f cenv tf e le te sp lo hi cs m m' tm,
    Mem.inject f m tm →
    Mem.free_list m (Csharpminor.blocks_of_env e) = some m' →
    match_callstack prog f m tm (Frame cenv tf e le te sp lo hi :: cs)
      (Mem.nextblock m) (Mem.nextblock tm) →
    ∃ tm',
    Mem.free tm sp 0 tf.fn_stackspace = some tm'
    ∧ match_callstack prog f m' tm' cs (Mem.nextblock m') (Mem.nextblock tm')
    ∧ Mem.inject f m' tm' := by
  intro f cenv tf e le te sp lo hi cs m m' tm INJ FREELIST MCS
  cases MCS with
  | mcs_cons _ _ _ _ _ _ _ _ _ _ _ BOUND TBOUND MTMP MENV BOUND0 PERM MCS =>
  have X : { tm' // Mem.free tm sp 0 tf.fn_stackspace = some tm' } := by
    apply Mem.range_perm_free
    intro ofs hofs
    rcases PERM ofs hofs with A | A
    · exact A
    · rcases A with ⟨id, b, sz, delta, H1, H2, H3⟩
      have H4 : Mem.range_perm m b 0 sz .Cur .Freeable :=
        free_list_freeable _ _ _ FREELIST _ _ _ (in_blocks_of_env _ _ _ _ H1)
      have := Mem.perm_inject f m tm b sp delta (ofs - delta) .Cur .Freeable H2 INJ
        (H4 (ofs - delta) ⟨by omega, by omega⟩)
      rwa [Int.sub_add_cancel] at this
  obtain ⟨tm', FREE⟩ := X
  have NEXT := nextblock_freelist _ _ _ FREELIST
  have NEXT' := Mem.nextblock_free FREE
  refine ⟨tm', FREE, ?_, ?_⟩
  · rw [NEXT, NEXT']
    apply match_callstack_incr_bound _ _ _ _ lo sp
    · apply match_callstack_invariant _ _ _ _ _ _ _ _ _ MCS (inject_incr_refl f)
      · intro b ofs p _ hp
        exact perm_freelist _ _ _ _ _ _ _ FREELIST hp
      · intro sp' ofs hlt hp
        exact Mem.perm_free_1 FREE sp' ofs .Cur .Freeable (.inl (Nat.ne_of_lt hlt)) hp
      · intro _ _; rfl
      · intro _ _ _ hm _; exact hm
    · exact Nat.le_trans MENV.me_low_high BOUND
    · exact Nat.le_of_lt TBOUND
  · apply Mem.free_inject _ _ _ _ _ _ _ _ _ INJ FREELIST FREE
    intro b1 delta ofs k p hm hp _
    obtain ⟨id, sz, A⟩ := MENV.me_inv b1 delta hm
    exact ⟨0, sz, in_blocks_of_env _ _ _ _ A, BOUND0 id b1 sz ofs p A (Mem.perm_max _ _ _ _ _ hp)⟩

/-- Preservation of `match_callstack` by external calls. -/
theorem match_callstack_external_call :
    ∀ f1 f2 m1 m2 m1' m2',
    Mem.unchanged_on (Events.loc_unmapped f1) m1 m2 →
    Mem.unchanged_on (Events.loc_out_of_reach f1 m1) m1' m2' →
    inject_incr f1 f2 →
    Events.inject_separated f1 f2 m1 m1' →
    (∀ b ofs p, Mem.valid_block m1 b → Mem.perm m2 b ofs .Max p → Mem.perm m1 b ofs .Max p) →
    ∀ cs bound tbound,
    match_callstack prog f1 m1 m1' cs bound tbound →
    Ple bound (Mem.nextblock m1) → Ple tbound (Mem.nextblock m1') →
    match_callstack prog f2 m2 m2' cs bound tbound := by
  intro f1 f2 m1 m2 m1' m2' _UNMAPPED OUTOFREACH INCR SEPARATED MAXPERMS cs bound tbound H
  induction H with
  | mcs_nil hi bound tbound MG hb htb =>
      intro hbound htbound
      apply match_callstack.mcs_nil hi bound tbound _ hb htb
      apply match_globalenvs_invariant MG
      · intro b hlt
        exact inject_incr_separated_same _ _ _ _ INCR SEPARATED b
          (Nat.lt_of_lt_of_le hlt (Nat.le_trans hb hbound))
      · intro b b' delta hm hlt
        exact inject_incr_separated_same' _ _ _ _ INCR SEPARATED b b' delta hm
          (Nat.lt_of_lt_of_le hlt (Nat.le_trans htb htbound))
  | mcs_cons cenv tf e le te sp lo hi cs bound tbound BOUND TBOUND MTMP MENV BOUND0 PERM MCS
      IH =>
      intro hbound htbound
      apply match_callstack.mcs_cons cenv tf e le te sp lo hi cs bound tbound BOUND TBOUND
      · exact match_temps_invariant _ _ _ _ MTMP INCR
      · exact match_env_external_call _ _ _ _ _ _ _ _ _ MENV INCR SEPARATED (Nat.le_trans BOUND hbound)
          (Nat.lt_of_lt_of_le TBOUND htbound)
      · apply match_bounds_invariant _ _ _ BOUND0
        intro id b sz ofs p hget hp
        apply MAXPERMS b ofs p _ hp
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (MENV.me_bounded id b sz hget).2 BOUND)
          hbound
      · -- padding-freeable
        intro ofs hofs
        rcases is_reachable_from_env_dec f1 e sp ofs with H3 | H3
        · rcases H3 with ⟨id, b, sz, delta, A, B, C⟩
          exact .inr (.is_reachable_intro id b sz delta A (INCR _ _ _ B) C)
        · rcases PERM ofs hofs with A | A
          · left
            apply Mem.perm_unchanged_on _ _ _ _ _ _ _ OUTOFREACH _ A
            intro b0 delta hm hpmax
            obtain ⟨id, lv, B⟩ := MENV.me_inv b0 delta hm
            have C := BOUND0 id b0 lv (ofs - delta) .Nonempty B hpmax
            exact H3 (.is_reachable_intro id b0 lv delta B hm ⟨by omega, by omega⟩)
          · exact (H3 A).elim
      · exact IH (Nat.le_trans (Nat.le_trans MENV.me_low_high BOUND) hbound)
          (Nat.le_trans (Nat.le_of_lt TBOUND) htbound)

/-- `match_callstack` and allocations -/
theorem match_callstack_alloc_right :
    ∀ f m tm cs tf tm' sp le te cenv,
    match_callstack prog f m tm cs (Mem.nextblock m) (Mem.nextblock tm) →
    Mem.alloc tm 0 tf.fn_stackspace = (tm', sp) →
    Mem.inject f m tm →
    match_temps f le te →
    (∀ id, (cenv ! id) = none) →
    match_callstack prog f m tm'
        (Frame cenv tf Csharpminor.empty_env le te sp (Mem.nextblock m) (Mem.nextblock m) :: cs)
        (Mem.nextblock m) (Mem.nextblock tm') := by
  intro f m tm cs tf tm' sp le te cenv H H0 H1 H2 H3
  have NEXTBLOCK := Mem.nextblock_alloc H0
  have RES := Mem.alloc_result H0
  apply match_callstack.mcs_cons
  · exact Nat.le_refl _
  · show sp < Mem.nextblock tm'
    rw [NEXTBLOCK, RES]; exact Nat.lt_succ_self _
  · exact H2
  · constructor
    · intro id
      rw [H3 id, show (Csharpminor.empty_env ! id) = none from PTree.gempty id]
      exact .match_var_global
    · exact Nat.le_refl _
    · intro id b sz H4
      rw [show (Csharpminor.empty_env ! id) = none from PTree.gempty id] at H4; cases H4
    · intro b delta H4
      exact (Mem.fresh_block_alloc H0 (Mem.valid_block_inject_2 _ _ _ _ _ _ H4 H1)).elim
    · intro b tb delta H4 _
      rw [RES]
      exact Mem.valid_block_inject_2 _ _ _ _ _ _ H4 H1
  · intro id b sz ofs p H4
    rw [show (Csharpminor.empty_env ! id) = none from PTree.gempty id] at H4; cases H4
  · intro ofs hofs
    exact .inl (Mem.perm_alloc_2 H0 ofs .Cur hofs)
  · rw [RES]
    apply match_callstack_invariant _ _ tm _ _ _ _ _ _ H (inject_incr_refl f)
    · intro _ _ _ _ hp; exact hp
    · intro sp' ofs _ hp
      exact Mem.perm_alloc_1 H0 sp' ofs .Cur .Freeable hp
    · intro _ _; rfl
    · intro _ _ _ hm _; exact hm

theorem match_callstack_alloc_left :
    ∀ f1 m1 tm id cenv tf e le te sp lo cs sz m2 b f2 ofs,
    match_callstack prog f1 m1 tm
      (Frame (PTree.remove id cenv) tf e le te sp lo (Mem.nextblock m1) :: cs)
      (Mem.nextblock m1) (Mem.nextblock tm) →
    Mem.alloc m1 0 sz = (m2, b) →
    (cenv ! id) = some ofs →
    inject_incr f1 f2 →
    f2 b = some (sp, ofs) →
    (∀ b', b' ≠ b → f2 b' = f1 b') →
    (e ! id) = none →
    match_callstack prog f2 m2 tm
      (Frame cenv tf (PTree.set id (b, sz) e) le te sp lo (Mem.nextblock m2) :: cs)
      (Mem.nextblock m2) (Mem.nextblock tm) := by
  intro f1 m1 tm id cenv tf e le te sp lo cs sz m2 b f2 ofs H H0 H1 H2 H3 H4 H5
  cases H with
  | mcs_cons _ _ _ _ _ _ _ _ _ _ _ BOUND TBOUND MTMP MENV BOUND0 PERM MCS =>
  have NEXTBLOCK := Mem.nextblock_alloc H0
  have RES := Mem.alloc_result H0
  have LO : Ple lo (Mem.nextblock m1) := MENV.me_low_high
  have hid : 0 < id := PTree.get_pos H1
  apply match_callstack.mcs_cons
  · exact Nat.le_refl _
  · exact TBOUND
  · exact match_temps_invariant _ _ _ _ MTMP H2
  · exact match_env_alloc _ _ _ _ _ _ _ _ _ _ _ _ MENV H0 H1 H2 H3 H4 H5
  · intro id0 b0 sz0 ofs0 p H6 H7
    by_cases hid0 : id0 = id
    · subst id0
      rw [PTree.gss _ hid] at H6
      cases H6
      exact Mem.perm_alloc_3 H0 ofs0 .Max p H7
    · rw [PTree.gso _ _ _ _ hid0] at H6
      apply BOUND0 id0 b0 sz0 ofs0 p H6
      apply Mem.perm_alloc_4 H0 _ _ _ _ H7
      have := (MENV.me_bounded id0 b0 sz0 H6).2
      rw [RES]; exact Nat.ne_of_lt this
  · intro ofs0 hofs
    rcases PERM ofs0 hofs with A | A
    · exact .inl A
    · right
      rcases A with ⟨id0, b0, sz0, delta, A1, A2, A3⟩
      have hne : id0 ≠ id := by
        intro h; subst h; rw [H5] at A1; cases A1
      exact .is_reachable_intro id0 b0 sz0 delta (by rwa [PTree.gso _ _ _ _ hne]) (H2 _ _ _ A2) A3
  · apply match_callstack_invariant _ m1 _ _ _ _ _ _ _ MCS H2
    · intro b0 ofs0 p hlt hp
      apply Mem.perm_alloc_4 H0 _ _ _ _ hp
      rw [RES]; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt LO)
    · intro _ _ _ hp; exact hp
    · intro b0 hlt
      apply H4
      rw [RES]; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt LO)
    · intro b0 b' delta hm hlt
      by_cases hb : b0 = b
      · subst b0; rw [H3] at hm; cases hm; exact (Nat.lt_irrefl _ hlt).elim
      · rwa [H4 b0 hb] at hm

/-! # Correctness of stack allocation of local variables -/

/-! This section shows the correctness of the translation of Csharpminor
  local variables as sub-blocks of the Cminor stack data.  This is the most difficult part of the proof. -/

def cenv_remove (cenv : compilenv) (vars : List (AST.ident × Int)) : compilenv :=
  List.foldr (fun id_lv ce => PTree.remove (Prod.fst id_lv) ce) cenv vars

theorem cenv_remove_gso :
    ∀ id vars cenv,
    ¬ id ∈ List.map Prod.fst vars →
    PTree.get id (cenv_remove cenv vars) = PTree.get id cenv := by
  intro id vars cenv hout
  induction vars with
  | nil => rfl
  | cons entry vars ih =>
      have hne : id ≠ entry.1 := by
        intro heq
        apply hout
        simp [heq]
      have htail : id ∉ vars.map Prod.fst := by
        intro hin
        apply hout
        simp [hin]
      simp only [cenv_remove, List.foldr_cons]
      rw [PTree.gro _ _ _ hne]
      exact ih htail

theorem cenv_remove_gss :
    ∀ id vars cenv,
    id ∈ List.map Prod.fst vars →
    PTree.get id (cenv_remove cenv vars) = none := by
  intro id vars cenv hin
  induction vars with
  | nil => simp at hin
  | cons entry vars ih =>
      simp only [cenv_remove, List.foldr_cons]
      by_cases heq : id = entry.1
      · subst id; exact PTree.grs _ _
      · rw [PTree.gro _ _ _ heq]
        apply ih
        simpa [heq] using hin

def cenv_compat (cenv : compilenv) (vars : List (AST.ident × Int)) (tsz : Int) : Prop :=
  ∀ id sz,
  (id, sz) ∈ vars →
  ∃ ofs,
      PTree.get id cenv = some ofs
   ∧ Mem.inj_offset_aligned ofs sz
   ∧ 0 ≤ ofs
   ∧ ofs + max 0 sz ≤ tsz

def cenv_separated (cenv : compilenv) (vars : List (AST.ident × Int)) : Prop :=
  ∀ id1 sz1 ofs1 id2 sz2 ofs2,
  (id1, sz1) ∈ vars → (id2, sz2) ∈ vars →
  PTree.get id1 cenv = some ofs1 → PTree.get id2 cenv = some ofs2 →
  id1 ≠ id2 →
  ofs1 + sz1 ≤ ofs2 ∨ ofs2 + sz2 ≤ ofs1

def cenv_mem_separated (cenv : compilenv) (vars : List (AST.ident × Int)) (f : meminj) (sp : block)
    (m : Mem.mem) : Prop :=
  ∀ id sz ofs b delta ofs' k p,
  (id, sz) ∈ vars → PTree.get id cenv = some ofs →
  f b = some (sp, delta) →
  Mem.perm m b ofs' k p →
  ofs ≤ ofs' + delta ∧ ofs' + delta < sz + ofs → False

-- Lean: the alignment predicate over the boolean `zdivides` (the form in which `injOffsetAlignedBlock`
-- below computes it), equivalent to Rocq's `Mem.inj_offset_aligned`.
private def InjOffsetAligned (ofs size : Int) : Prop :=
  ∀ chunk : AST.memory_chunk, (Memdata.size_chunk chunk) ≤ size → zdivides (Memdata.align_chunk chunk) ofs = true

private theorem inj_offset_aligned_iff {ofs size : Int} :
    Mem.inj_offset_aligned ofs size ↔ InjOffsetAligned ofs size := by
  have hpos : ∀ chunk : AST.memory_chunk, 0 < Memdata.align_chunk chunk := by
    intro chunk; cases chunk <;> decide
  have hdiv : ∀ {p n : Int}, 0 < p → (zdivides p n = true ↔ p ∣ n) := by
    intro p n hp
    simp only [zdivides, zmod, beq_iff_eq]
    rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hp)]
    exact ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩
  constructor
  · intro h chunk hsz; exact (hdiv (hpos chunk)).2 (h chunk hsz)
  · intro h chunk hsz; exact (hdiv (hpos chunk)).1 (h chunk hsz)

-- Lean: `positive = Nat` variant of `cenv_compat`: identifier zero is ignored by `PTree.set`,
-- hence it has no stack slot even when it occurs in the source list (the function-entry proof
-- goes through it, so that Rocq's `match_callstack_function_entry` needs no positivity premise).
private def CenvCompatAny (cenv : compilenv) (vars : List (AST.ident × Int))
    (targetSize : Int) : Prop :=
  ∀ id size, (id, size) ∈ vars →
    id = 0 ∨ ∃ ofs, cenv.get id = some ofs ∧ Mem.inj_offset_aligned ofs size ∧
      0 ≤ ofs ∧ ofs + max 0 size ≤ targetSize

private theorem cenv_compat_any {cenv : compilenv} {vars : List (AST.ident × Int)} {tsz : Int}
    (h : cenv_compat cenv vars tsz) : CenvCompatAny cenv vars tsz := by
  intro id sz hin
  obtain ⟨ofs, h1, h2, h3, h4⟩ := h id sz hin
  exact .inr ⟨ofs, h1, h2, h3, h4⟩

-- Lean: `Mem.perm` after an allocation, at another block (Rocq: `Mem.perm_alloc_1`/`_4`).
private theorem perm_alloc_other' {m : Mem.mem} {lo hi : Int} {b : block} (hne : b ≠ m.nextblock)
    {ofs : Int} {k : Memtype.perm_kind} {p : Memtype.permission} :
    Mem.perm (Mem.alloc m lo hi).1 b ofs k p ↔ Mem.perm m b ofs k p := by
  have ALLOC : Mem.alloc m lo hi = ((Mem.alloc m lo hi).1, (Mem.alloc m lo hi).2) := rfl
  have hne' : b ≠ (Mem.alloc m lo hi).2 := by rw [Mem.alloc_result ALLOC]; exact hne
  exact ⟨fun h => Mem.perm_alloc_4 ALLOC _ _ _ _ h hne', fun h => Mem.perm_alloc_1 ALLOC _ _ _ _ h⟩

private theorem ptreeSetZeroEntry {A : Type} (v : A) (tree : PTree A) :
    tree.set 0 v = tree := by
  rw [PTree.set.eq_def]
  simp

private theorem ptreeRemoveZeroEntry {A : Type} (tree : PTree A) :
    tree.remove 0 = tree := by
  cases tree <;> simp [PTree.remove]

private theorem matchCallstackAllocUnmapped {f : meminj} {m tm : Mem.mem} {cenv : Cminorgen.compilenv}
    {tf : Cminor.function} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {te : Cminor.env} {sp lo : block} {cs : callstack} {size : Int}
    (hstack : match_callstack prog f m tm
      (Frame cenv tf e le te sp lo m.nextblock :: cs)
      m.nextblock tm.nextblock)
    (hinject : Mem.inject f m tm) :
    match_callstack prog f (Mem.alloc m 0 size).1 tm
      (Frame cenv tf (e.set 0 ((Mem.alloc m 0 size).2, size)) le te sp lo
        (Mem.alloc m 0 size).1.nextblock :: cs)
      (Mem.alloc m 0 size).1.nextblock tm.nextblock ∧
    Mem.inject f (Mem.alloc m 0 size).1 tm := by
  have ALLOC : Mem.alloc m 0 size = ((Mem.alloc m 0 size).1, (Mem.alloc m 0 size).2) := rfl
  obtain ⟨f', hinject', hincr, hunmapped, hother⟩ :=
    Mem.alloc_left_unmapped_inject _ _ _ _ _ _ _ hinject ALLOC
  have hf : f' = f := by
    funext b
    by_cases heq : b = (Mem.alloc m 0 size).2
    · subst b
      rw [hunmapped]
      exact (hinject.mi_freeblocks _ (Mem.fresh_block_alloc ALLOC)).symm
    · exact hother b heq
  subst f'
  cases hstack with
  | mcs_cons _ _ _ _ _ _ _ _ _ _ _ hb htb htemps henv hbounds hpad htail =>
      constructor
      · apply match_callstack.mcs_cons cenv tf (e.set 0 ((Mem.alloc m 0 size).2, size))
          le te sp lo (Mem.alloc m 0 size).1.nextblock cs
          (Mem.alloc m 0 size).1.nextblock tm.nextblock
        · exact Nat.le_refl _
        · exact htb
        · exact htemps
        · simpa only [ptreeSetZeroEntry] using
            ({ me_vars := henv.me_vars
               me_low_high := Nat.le_trans henv.me_low_high (by simp [alloc_nextblock_eq])
               me_bounded := fun id b sz hget => by
                 obtain ⟨hlo, hhi⟩ := henv.me_bounded id b sz hget
                 exact ⟨hlo, Nat.lt.step hhi⟩
               me_inv := henv.me_inv
               me_incr := henv.me_incr } :
              match_env f cenv e sp lo (Mem.alloc m 0 size).1.nextblock)
        · simpa only [ptreeSetZeroEntry] using
            (show match_bounds e (Mem.alloc m 0 size).1 from by
              intro id b sz ofs p hget hp
              have hne : b ≠ m.nextblock :=
                Nat.ne_of_lt (henv.me_bounded id b sz hget).2
              apply hbounds id b sz ofs p hget
              rwa [perm_alloc_other' hne] at hp)
        · simpa only [ptreeSetZeroEntry] using hpad
        · apply match_callstack_invariant _ _ _ _ _ _ _ _ _ htail (inject_incr_refl f)
          · intro b ofs p hlt hp
            have hne : b ≠ m.nextblock := by
              intro heq
              subst b
              exact (Nat.not_lt_of_ge henv.me_low_high hlt).elim
            rwa [perm_alloc_other' hne] at hp
          · intro _ _ _ hp
            exact hp
          · intro _ _
            rfl
          · intro _ _ _ hm _
            exact hm
      · exact hinject'

-- Lean: `match_callstack_alloc_variables_rec` over `CenvCompatAny` (`positive = Nat`: identifier
-- zero stays unmapped).
private theorem matchCallstackAllocVariablesRecAny {tm : Mem.mem} {sp : block} {tf : Cminor.function}
    {cenv : Cminorgen.compilenv} {le : Csharpminor.temp_env} {te : Cminor.env}
    {lo : block} {cs : callstack}
    (hspValid : Mem.valid_block tm sp)
    (hstackMax : tf.fn_stackspace ≤ Ptrofs.max_unsigned)
    (htargetBounds : ∀ ofs k p, Mem.perm tm sp ofs k p → 0 ≤ ofs ∧ ofs < tf.fn_stackspace)
    (htargetPerms : ∀ ofs k p, 0 ≤ ofs ∧ ofs < tf.fn_stackspace → Mem.perm tm sp ofs k p)
    {e₁ : Csharpminor.env} {m₁ : Mem.mem} {vars : List (AST.ident × Int)}
    {e₂ : Csharpminor.env} {m₂ : Mem.mem}
    (halloc : Csharpminor.alloc_variables e₁ m₁ vars e₂ m₂)
    (hnodup : (vars.map Prod.fst).Nodup)
    {f₁ : meminj}
    (hcompat : CenvCompatAny cenv vars tf.fn_stackspace)
    (hseparated : cenv_separated cenv vars)
    (hmemSeparated : cenv_mem_separated cenv vars f₁ sp m₁)
    (hunbound : ∀ id size, (id, size) ∈ vars → e₁.get id = none)
    (hstack : match_callstack prog f₁ m₁ tm
      (Frame (cenv_remove cenv vars) tf e₁ le te sp lo m₁.nextblock :: cs)
      m₁.nextblock tm.nextblock)
    (hinject : Mem.inject f₁ m₁ tm) :
    ∃ f₂,
      match_callstack prog f₂ m₂ tm
        (Frame cenv tf e₂ le te sp lo m₂.nextblock :: cs)
        m₂.nextblock tm.nextblock ∧ Mem.inject f₂ m₂ tm := by
  induction halloc generalizing f₁ with
  | alloc_variables_nil => exact ⟨f₁, hstack, hinject⟩
  | alloc_variables_cons e m id size vars mnext b m₂ e₂ hhead htail ih =>
      have hn := List.nodup_cons.mp hnodup
      have hbdef : b = m.nextblock := Mem.alloc_result hhead
      have hmdef : mnext = (Mem.alloc m 0 size).1 := by
        simpa only using (congrArg Prod.fst hhead).symm
      subst b
      subst mnext
      have htailCompat : CenvCompatAny cenv vars tf.fn_stackspace := by
        intro id' size' hin
        exact hcompat id' size' (by simp [hin])
      have htailSeparated : cenv_separated cenv vars := by
        intro id₁ size₁ ofs₁ id₂ size₂ ofs₂ hin₁ hin₂
        exact hseparated id₁ size₁ ofs₁ id₂ size₂ ofs₂
          (by simp [hin₁]) (by simp [hin₂])
      rcases hcompat id size (by simp) with hidZero | ⟨ofs, hcenv, haligned, hofs0, hofshi⟩
      · subst id
        have hstackZero : match_callstack prog f₁ (Mem.alloc m 0 size).1 tm
            (Frame (cenv_remove cenv vars) tf
              (e.set 0 ((Mem.alloc m 0 size).2, size)) le te sp lo
              (Mem.alloc m 0 size).1.nextblock :: cs)
            (Mem.alloc m 0 size).1.nextblock tm.nextblock := by
          have hz := (matchCallstackAllocUnmapped (size := size)
            (by simpa [cenv_remove, ptreeRemoveZeroEntry] using hstack) hinject).1
          exact hz
        have hinjectZero := (matchCallstackAllocUnmapped (size := size)
          (by simpa [cenv_remove, ptreeRemoveZeroEntry] using hstack) hinject).2
        have htailMemSeparated : cenv_mem_separated cenv vars f₁ sp
            (Mem.alloc m 0 size).1 := by
          intro id' size' ofs' b' delta' pos k p hin hc hm hp hinside
          have hbne : b' ≠ m.nextblock := by
            intro heq
            subst b'
            have hnone := hinject.mi_freeblocks m.nextblock
              (Mem.fresh_block_alloc (lo := 0) (hi := size) (m2 := (Mem.alloc m 0 size).1) rfl)
            rw [hm] at hnone
            contradiction
          apply hmemSeparated id' size' ofs' b' delta' pos k p
            (by simp [hin]) hc hm
          · rwa [perm_alloc_other' hbne] at hp
          · exact hinside
        apply ih hn.2 htailCompat htailSeparated
          htailMemSeparated
          (fun id' size' hin => by
            simpa [ptreeSetZeroEntry] using hunbound id' size' (by simp [hin]))
          hstackZero hinjectZero
      · have hid : 1 ≤ id := PTree.get_pos hcenv
        have ALLOC : Mem.alloc m 0 size = ((Mem.alloc m 0 size).1, m.nextblock) := rfl
        have hnewInject := Mem.alloc_left_mapped_inject f₁ m tm 0 size _ _ sp ofs
          hinject ALLOC hspValid
          ⟨hofs0, Int.le_trans
            (Int.le_trans (by omega : ofs ≤ ofs + max 0 size) hofshi) hstackMax⟩
          (fun targetOfs k p hp => Or.inr ⟨(htargetBounds targetOfs k p hp).1,
            Int.lt_of_lt_of_le (htargetBounds targetOfs k p hp).2 hstackMax⟩)
          (fun sourceOfs k p ⟨hlo', hhi'⟩ => by
            have hsizeMax : size ≤ max 0 size := Int.le_max_right 0 size
            have hsourceMax : sourceOfs < max 0 size := Int.lt_of_lt_of_le hhi' hsizeMax
            apply htargetPerms (sourceOfs + ofs) k p
            refine ⟨Int.add_nonneg hlo' hofs0, ?_⟩
            have hadd := Int.add_lt_add_right hsourceMax ofs
            exact Int.lt_of_lt_of_le (by simpa [Int.add_comm] using hadd) hofshi)
          (by simpa using haligned)
          (fun b delta' sourceOfs k p hm hp ⟨hlo', hhi'⟩ =>
            hmemSeparated id size ofs b delta' sourceOfs k p (by simp) hcenv hm hp
              ⟨by simpa using hlo', by simpa using hhi'⟩)
        obtain ⟨fnext, hinjectNext, hincr, hnew, hother⟩ := hnewInject
        have htailMemSeparated : cenv_mem_separated cenv vars fnext sp
            (Mem.alloc m 0 size).1 := by
          intro id' size' ofs' b' delta' pos k p hin hc hm hp hinside
          by_cases hb : b' = m.nextblock
          · subst b'
            rw [hnew] at hm
            simp only [Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩
            obtain ⟨hplo, hphi⟩ := Mem.perm_alloc_3 ALLOC _ _ _ hp
            have hidne : id ≠ id' := by
              intro heq; subst id'
              apply hn.1
              exact List.mem_map.mpr ⟨_, hin, rfl⟩
            rcases hseparated id size ofs id' size' ofs' (by simp) (by simp [hin])
                hcenv hc hidne with hleft | hright <;> omega
          · rw [hother b' hb] at hm
            rw [perm_alloc_other' hb] at hp
            exact hmemSeparated id' size' ofs' b' delta' pos k p
              (by simp [hin]) hc hm hp hinside
        have htailUnbound : ∀ id' size', (id', size') ∈ vars →
            (e.set id (m.nextblock, size)).get id' = none := by
          intro id' size' hin
          have hidne : id' ≠ id := by
            intro heq; subst id'
            apply hn.1
            exact List.mem_map.mpr ⟨_, hin, rfl⟩
          rw [Maps.PTree.gso _ _ _ _ hidne]
          exact hunbound id' size' (by simp [hin])
        apply ih hn.2 htailCompat htailSeparated
          htailMemSeparated htailUnbound
        · exact match_callstack_alloc_left _ _ _ _ (cenv_remove cenv vars) _ _ _ _ _ _ _ _ _ _ _ _ hstack hhead
            (by rw [cenv_remove_gso _ _ _ hn.1]; exact hcenv) hincr hnew hother
            (hunbound id size (by simp))
        · exact hinjectNext

-- Lean: the previous port's function-entry allocation for the `Nat` representation of
-- identifiers (identifier zero consumes a source block but remains unmapped), over `CenvCompatAny`.
private theorem match_callstack_alloc_variables_any {tm tm' m m' : Mem.mem} {sp : block}
    {vars : List (AST.ident × Int)}
    {e : Csharpminor.env} {cenv : compilenv} {f : meminj}
    {cs : callstack} {fn : Cminor.function} {le : Csharpminor.temp_env}
    {te : Cminor.env}
    (htalloc : Mem.alloc tm 0 fn.fn_stackspace = (tm', sp))
    (hstackMax : fn.fn_stackspace ≤ Ptrofs.max_unsigned)
    (halloc : Csharpminor.alloc_variables Csharpminor.empty_env m vars e m')
    (hnodup : (vars.map Prod.fst).Nodup)
    (hcompat : CenvCompatAny cenv vars fn.fn_stackspace)
    (hseparated : cenv_separated cenv vars)
    (hdomain : ∀ id ofs, cenv.get id = some ofs → id ∈ vars.map Prod.fst)
    (hinject : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm cs m.nextblock tm.nextblock)
    (htemps : match_temps f le te) :
    ∃ f', match_callstack prog f' m' tm'
        (Frame cenv fn e le te sp m.nextblock m'.nextblock :: cs)
        m'.nextblock tm'.nextblock ∧ Mem.inject f' m' tm' := by
  have htm' : tm' = (Mem.alloc tm 0 fn.fn_stackspace).1 :=
    (congrArg Prod.fst htalloc).symm
  have hsp : sp = (Mem.alloc tm 0 fn.fn_stackspace).2 :=
    (congrArg Prod.snd htalloc).symm
  subst tm'; subst sp
  have ALLOC : Mem.alloc tm 0 fn.fn_stackspace =
      ((Mem.alloc tm 0 fn.fn_stackspace).1, (Mem.alloc tm 0 fn.fn_stackspace).2) := rfl
  have hinjectRight := Mem.alloc_right_inject _ _ _ _ _ _ _ hinject ALLOC
  have hstackRight : match_callstack prog f m (Mem.alloc tm 0 fn.fn_stackspace).1
      (Frame (cenv_remove cenv vars) fn Csharpminor.empty_env le te
        (Mem.alloc tm 0 fn.fn_stackspace).2 m.nextblock m.nextblock :: cs)
      m.nextblock (Mem.alloc tm 0 fn.fn_stackspace).1.nextblock := by
    apply match_callstack_alloc_right _ _ _ _ _ _ _ _ _ _ hstack rfl hinject htemps
    intro id
    by_cases hmem : id ∈ vars.map Prod.fst
    · exact cenv_remove_gss _ _ _ hmem
    · rw [cenv_remove_gso _ _ _ hmem]
      cases hc : cenv.get id with
      | none => rfl
      | some ofs => exact (hmem (hdomain id ofs hc)).elim
  have hmemSeparated : cenv_mem_separated cenv vars f
      (Mem.alloc tm 0 fn.fn_stackspace).2 m := by
    intro id size ofs b delta sourceOfs k p hmem hcenv hmapped hp hinside
    exact Mem.fresh_block_alloc ALLOC (Mem.valid_block_inject_2 _ _ _ _ _ _ hmapped hinject)
  exact matchCallstackAllocVariablesRecAny
    (tm := (Mem.alloc tm 0 fn.fn_stackspace).1)
    (sp := (Mem.alloc tm 0 fn.fn_stackspace).2) (tf := fn)
    (cenv := cenv) (le := le) (te := te) (lo := m.nextblock) (cs := cs)
    (Mem.valid_new_block ALLOC) hstackMax
    (fun ofs k p hp => Mem.perm_alloc_3 ALLOC ofs k p hp)
    (fun ofs k p hr => Mem.perm_implies _ _ _ _ _ _ (Mem.perm_alloc_2 ALLOC ofs k hr)
      (Memtype.perm_F_any p))
    halloc hnodup hcompat hseparated hmemSeparated
    (fun id size hmem => by simp [Csharpminor.empty_env, PTree.empty, PTree.get])
    hstackRight hinjectRight

-- Lean: Coqlib's `list_norepet` is `List.Nodup`.
private theorem nodup_of_list_norepet {A : Type} {xs : List A}
    (h : list_norepet xs) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
      cases h with
      | list_norepet_cons _ _ hn ht =>
          exact .cons (fun y hy heq => hn (by simpa [heq] using hy)) (ih ht)

theorem match_callstack_alloc_variables_rec :
    ∀ tm sp tf cenv le te lo cs,
    Mem.valid_block tm sp →
    tf.fn_stackspace ≤ Ptrofs.max_unsigned →
    (∀ ofs k p, Mem.perm tm sp ofs k p → 0 ≤ ofs ∧ ofs < tf.fn_stackspace) →
    (∀ ofs k p, 0 ≤ ofs ∧ ofs < tf.fn_stackspace → Mem.perm tm sp ofs k p) →
    ∀ e1 m1 vars e2 m2,
    Csharpminor.alloc_variables e1 m1 vars e2 m2 →
    ∀ f1,
    list_norepet (List.map Prod.fst vars) →
    cenv_compat cenv vars tf.fn_stackspace →
    cenv_separated cenv vars →
    cenv_mem_separated cenv vars f1 sp m1 →
    (∀ id sz, (id, sz) ∈ vars → (e1 ! id) = none) →
    match_callstack prog f1 m1 tm
      (Frame (cenv_remove cenv vars) tf e1 le te sp lo (Mem.nextblock m1) :: cs)
      (Mem.nextblock m1) (Mem.nextblock tm) →
    Mem.inject f1 m1 tm →
    ∃ f2,
      match_callstack prog f2 m2 tm
        (Frame cenv tf e2 le te sp lo (Mem.nextblock m2) :: cs)
        (Mem.nextblock m2) (Mem.nextblock tm)
    ∧ Mem.inject f2 m2 tm := by
  intro tm sp tf cenv le te lo cs hvalid hmax hbounds hperms e1 m1 vars e2 m2 halloc f1
    hnorepet hcompat hsep hmemsep hunbound hstack hinj
  exact matchCallstackAllocVariablesRecAny hvalid hmax hbounds hperms
    halloc (nodup_of_list_norepet hnorepet) (cenv_compat_any hcompat)
    hsep hmemsep hunbound hstack hinj

theorem match_callstack_alloc_variables :
    ∀ tm1 sp tm2 m1 vars e m2 cenv f1 cs fn le te,
    Mem.alloc tm1 0 fn.fn_stackspace = (tm2, sp) →
    fn.fn_stackspace ≤ Ptrofs.max_unsigned →
    Csharpminor.alloc_variables Csharpminor.empty_env m1 vars e m2 →
    list_norepet (List.map Prod.fst vars) →
    cenv_compat cenv vars fn.fn_stackspace →
    cenv_separated cenv vars →
    (∀ id ofs, (cenv ! id) = some ofs → id ∈ List.map Prod.fst vars) →
    Mem.inject f1 m1 tm1 →
    match_callstack prog f1 m1 tm1 cs (Mem.nextblock m1) (Mem.nextblock tm1) →
    match_temps f1 le te →
    ∃ f2,
      match_callstack prog f2 m2 tm2
        (Frame cenv fn e le te sp (Mem.nextblock m1) (Mem.nextblock m2) :: cs)
        (Mem.nextblock m2) (Mem.nextblock tm2)
    ∧ Mem.inject f2 m2 tm2 := by
  intro tm1 sp tm2 m1 vars e m2 cenv f1 cs fn le te htalloc hmax halloc hnorepet hcompat hsep
    hdomain hinj hstack htemps
  exact match_callstack_alloc_variables_any htalloc hmax halloc
    (nodup_of_list_norepet hnorepet) (cenv_compat_any hcompat) hsep hdomain
    hinj hstack htemps

/-! Properties of the compilation environment produced by `build_compilenv` -/

theorem block_alignment_pos :
    ∀ sz, block_alignment sz > 0 := by
  intro size
  unfold block_alignment
  by_cases h2 : size < 2
  · simp [h2]
  · by_cases h4 : size < 4
    · simp [h2, h4]
    · by_cases h8 : size < 8 <;> simp [h2, h4, h8]

theorem assign_variable_incr :
    ∀ id sz cenv stksz cenv' stksz',
    assign_variable (cenv, stksz) (id, sz) = (cenv', stksz') → stksz ≤ stksz' := by
  intro id size cenv stackSize cenv' stackSize' h
  simp only [assign_variable, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl⟩
  have halign := Coqlib.align_le stackSize (block_alignment size) (block_alignment_pos size)
  omega

theorem assign_variables_incr :
    ∀ vars cenv sz cenv' sz',
    assign_variables (cenv, sz) vars = (cenv', sz') → sz ≤ sz' := by
  intro vars
  induction vars with
  | nil =>
      intro cenv sz cenv' sz' h
      simp only [assign_variables, List.foldl_nil, Prod.mk.injEq] at h
      omega
  | cons a vars IH =>
      intro cenv sz cenv' sz' h
      obtain ⟨id, size⟩ := a
      simp only [assign_variables, List.foldl_cons] at h
      rcases hnext : assign_variable (cenv, sz) (id, size) with ⟨c1, s1⟩
      rw [hnext] at h
      exact Int.le_trans (assign_variable_incr _ _ _ _ _ _ hnext) (IH _ _ _ _ h)

private theorem zdividesAlignOfZdivides {d n a : Int} (hd : 0 < d) (_ha : 0 < a)
    (hda : zdivides d a = true) : zdivides d (align n a) = true := by
  simp only [zdivides, beq_iff_eq] at hda ⊢
  unfold align zdiv zmod
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hd), Int.mul_emod]
  change Int.fmod a d = 0 at hda
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hd)] at hda
  rw [hda]
  simp

-- Lean: the previous port's proof over the boolean `zdivides`.
private theorem injOffsetAlignedBlock (stackSize size : Int) :
    InjOffsetAligned (align stackSize (block_alignment size)) size := by
  intro chunk hsize
  apply zdividesAlignOfZdivides (by cases chunk <;> simp [Memdata.align_chunk])
    (block_alignment_pos size)
  cases chunk with
  | Mbool | Mint8signed | Mint8unsigned => simp [Memdata.align_chunk, zdivides, zmod]
  | Mint16signed | Mint16unsigned =>
      have h2 : ¬ size < 2 := by simp [Memdata.size_chunk] at hsize; omega
      by_cases h4 : size < 4
      · simp [Memdata.align_chunk, block_alignment, h2, h4, zdivides, zmod]
      · by_cases h8 : size < 8 <;>
          simp [Memdata.align_chunk, block_alignment, h2, h4, h8, zdivides, zmod]
  | Mint32 | Mfloat32 | Many32 =>
      have h2 : ¬ size < 2 := by simp [Memdata.size_chunk] at hsize; omega
      have h4 : ¬ size < 4 := by simp [Memdata.size_chunk] at hsize; omega
      by_cases h8 : size < 8 <;>
        simp [Memdata.align_chunk, block_alignment, h2, h4, h8, zdivides, zmod]
  | Mint64 | Mfloat64 | Many64 =>
      have h2 : ¬ size < 2 := by simp [Memdata.size_chunk] at hsize; omega
      have h4 : ¬ size < 4 := by simp [Memdata.size_chunk] at hsize; omega
      have h8 : ¬ size < 8 := by simp [Memdata.size_chunk] at hsize; omega
      simp [Memdata.align_chunk, block_alignment, h2, h4, h8, zdivides, zmod]

theorem inj_offset_aligned_block :
    ∀ stacksize sz,
    Mem.inj_offset_aligned (align stacksize (block_alignment sz)) sz := by
  intro stacksize sz
  exact inj_offset_aligned_iff.2 (injOffsetAlignedBlock stacksize sz)

theorem inj_offset_aligned_block' :
    ∀ stacksize sz,
    Mem.inj_offset_aligned (align stacksize (block_alignment sz)) (max 0 sz) := by
  intro stacksize sz chunk hsz
  apply inj_offset_aligned_block stacksize sz chunk
  have hpos : 0 < Memdata.size_chunk chunk := by cases chunk <;> decide
  omega

-- Lean: the previous port's `assign_variable_sound`/`assign_variables_sound` over `CenvCompatAny`
-- (identifier zero gets no slot).
private theorem assignVariableSoundAny {cenv₁ cenv₂ : compilenv}
    {stackSize₁ stackSize₂ : Int} {id : AST.ident} {size : Int}
    {vars : List (AST.ident × Int)}
    (hassign : assign_variable (cenv₁, stackSize₁) (id, size) =
      (cenv₂, stackSize₂))
    (hfresh : id ∉ vars.map Prod.fst) (hstackNonneg : 0 ≤ stackSize₁)
    (hcompat : CenvCompatAny cenv₁ vars stackSize₁)
    (hseparated : cenv_separated cenv₁ vars) :
    CenvCompatAny cenv₂ (vars ++ [(id, size)]) stackSize₂ ∧
      cenv_separated cenv₂ (vars ++ [(id, size)]) := by
  simp only [assign_variable, Prod.mk.injEq] at hassign
  rcases hassign with ⟨rfl, rfl⟩
  let ofs := align stackSize₁ (block_alignment size)
  have halignPos : 0 < block_alignment size := block_alignment_pos size
  have hle : stackSize₁ ≤ ofs := Coqlib.align_le _ _ halignPos
  have hofs : 0 ≤ ofs := Int.le_trans hstackNonneg hle
  constructor
  · intro id' size' hin
    have hcases : (id', size') ∈ vars ∨ (id', size') = (id, size) := by
      simpa using (List.mem_append.mp hin)
    rcases hcases with hold | hnew
    · rcases hcompat id' size' hold with rfl | ⟨oldOfs, hget, haligned, hlo, hhi⟩
      · exact .inl rfl
      · have hne : id' ≠ id := by
          intro heq
          apply hfresh
          exact List.mem_map.mpr ⟨_, hold, heq⟩
        exact .inr ⟨oldOfs, by simpa [Maps.PTree.gso _ _ _ _ hne] using hget,
          haligned, hlo, Int.le_trans hhi (by omega)⟩
    · cases hnew
      by_cases hid : id = 0
      · exact .inl hid
      · exact .inr ⟨ofs, Maps.PTree.gss _ (Nat.pos_of_ne_zero hid) _ _,
          inj_offset_aligned_iff.2 (injOffsetAlignedBlock _ _), hofs, Int.le_refl _⟩
  · intro id₁ size₁ ofs₁ id₂ size₂ ofs₂ hin₁ hin₂ hget₁ hget₂ hne
    have hc₁ : (id₁, size₁) ∈ vars ∨ (id₁, size₁) = (id, size) := by
      simpa using (List.mem_append.mp hin₁)
    have hc₂ : (id₂, size₂) ∈ vars ∨ (id₂, size₂) = (id, size) := by
      simpa using (List.mem_append.mp hin₂)
    rcases hc₁ with hold₁ | hnew₁ <;> rcases hc₂ with hold₂ | hnew₂
    · have hid₁ : id₁ ≠ id := by
        intro heq; apply hfresh; exact List.mem_map.mpr ⟨_, hold₁, heq⟩
      have hid₂ : id₂ ≠ id := by
        intro heq; apply hfresh; exact List.mem_map.mpr ⟨_, hold₂, heq⟩
      exact hseparated _ _ _ _ _ _ hold₁ hold₂
        (by simpa [Maps.PTree.gso _ _ _ _ hid₁] using hget₁)
        (by simpa [Maps.PTree.gso _ _ _ _ hid₂] using hget₂) hne
    · cases hnew₂
      have hid₁ : id₁ ≠ id := by
        intro heq; apply hfresh; exact List.mem_map.mpr ⟨_, hold₁, heq⟩
      have hgetOld : cenv₁.get id₁ = some ofs₁ := by
        simpa [Maps.PTree.gso _ _ _ _ hid₁] using hget₁
      rcases hcompat id₁ size₁ hold₁ with hz | ⟨oldOfs, hget, _, _, hhi⟩
      · subst id₁; rw [PTree.get_zero] at hgetOld; contradiction
      · rw [hget] at hgetOld
        cases hgetOld
        have hidpos : 1 ≤ id := PTree.get_pos hget₂
        rw [Maps.PTree.gss _ hidpos ofs cenv₁] at hget₂
        cases hget₂
        exact .inl (Int.le_trans
          (Int.le_trans (by omega : ofs₁ + size₁ ≤ ofs₁ + max 0 size₁) hhi) hle)
    · cases hnew₁
      have hid₂ : id₂ ≠ id := by
        intro heq; apply hfresh; exact List.mem_map.mpr ⟨_, hold₂, heq⟩
      have hgetOld : cenv₁.get id₂ = some ofs₂ := by
        simpa [Maps.PTree.gso _ _ _ _ hid₂] using hget₂
      rcases hcompat id₂ size₂ hold₂ with hz | ⟨oldOfs, hget, _, _, hhi⟩
      · subst id₂; rw [PTree.get_zero] at hgetOld; contradiction
      · rw [hget] at hgetOld
        cases hgetOld
        have hidpos : 1 ≤ id := PTree.get_pos hget₁
        rw [Maps.PTree.gss _ hidpos ofs cenv₁] at hget₁
        cases hget₁
        exact .inr (Int.le_trans
          (Int.le_trans (by omega : ofs₂ + size₂ ≤ ofs₂ + max 0 size₂) hhi) hle)
    · cases hnew₁; cases hnew₂; exact (hne rfl).elim

private theorem assignVariablesSoundAny : ∀
    (newVars : List (AST.ident × Int)) (cenv₁ : compilenv) (stackSize₁ : Int)
    (cenv₂ : compilenv) (stackSize₂ : Int) (oldVars : List (AST.ident × Int)),
    assign_variables (cenv₁, stackSize₁) newVars = (cenv₂, stackSize₂) →
    (newVars.map Prod.fst ++ oldVars.map Prod.fst).Nodup →
    0 ≤ stackSize₁ →
    CenvCompatAny cenv₁ oldVars stackSize₁ →
    cenv_separated cenv₁ oldVars →
    CenvCompatAny cenv₂ (oldVars ++ newVars) stackSize₂ ∧
      cenv_separated cenv₂ (oldVars ++ newVars)
  | [], cenv₁, stackSize₁, cenv₂, stackSize₂, oldVars,
      hassign, _, _, hcompat, hseparated => by
      simp only [assign_variables] at hassign
      cases hassign
      simpa using And.intro hcompat hseparated
  | (id, size) :: rest, cenv₁, stackSize₁, cenv₂, stackSize₂, oldVars,
      hassign, hnodup, hnonneg, hcompat, hseparated => by
      simp only [assign_variables, List.foldl_cons] at hassign
      let next := assign_variable (cenv₁, stackSize₁) (id, size)
      rcases hnext : next with ⟨nextCenv, nextSize⟩
      have hassignOne : assign_variable (cenv₁, stackSize₁) (id, size) =
          (nextCenv, nextSize) := by simpa [next] using hnext
      have hidFresh : id ∉ oldVars.map Prod.fst := by
        intro hin
        have : id ∈ rest.map Prod.fst ++ oldVars.map Prod.fst := by simp [hin]
        exact (List.nodup_cons.mp (by simpa using hnodup)).1 this
      obtain ⟨hcompatNext, hseparatedNext⟩ := assignVariableSoundAny
        hassignOne hidFresh hnonneg hcompat hseparated
      have hnextNonneg : 0 ≤ nextSize := by
        simp only [assign_variable, Prod.mk.injEq] at hassignOne
        rcases hassignOne with ⟨rfl, rfl⟩
        have halignPos : 0 < block_alignment size := block_alignment_pos size
        exact Int.add_nonneg (Int.le_trans hnonneg (Coqlib.align_le _ _ halignPos))
          (Int.le_max_left _ _)
      have hnodupNext :
          (rest.map Prod.fst ++ (oldVars ++ [(id, size)]).map Prod.fst).Nodup := by
        exact List.Perm.nodup (by
          simp only [List.map_cons, List.map_append, List.map_singleton]
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := [id])
              (l₂ := rest.map Prod.fst ++ oldVars.map Prod.fst))) hnodup
      have hassignRest : assign_variables (nextCenv, nextSize) rest =
          (cenv₂, stackSize₂) := by
        unfold assign_variables
        simpa [next, hnext] using hassign
      have ih := assignVariablesSoundAny rest nextCenv nextSize cenv₂ stackSize₂
        (oldVars ++ [(id, size)]) hassignRest
        hnodupNext hnextNonneg hcompatNext hseparatedNext
      simpa [List.append_assoc] using ih

-- Lean: `positive = Nat`: the identifiers of `cenv_compat` have a slot, hence are positive; with the
-- positivity of the new identifiers, `CenvCompatAny` gives back `cenv_compat`.
private theorem cenv_compat_of_any {cenv : compilenv} {vars : List (AST.ident × Int)} {tsz : Int}
    (h : CenvCompatAny cenv vars tsz) (hpos : ∀ id sz, (id, sz) ∈ vars → 0 < id) :
    cenv_compat cenv vars tsz := by
  intro id sz hin
  rcases h id sz hin with h0 | ⟨ofs, h1, h2, h3, h4⟩
  · exact absurd h0 (Nat.ne_of_gt (hpos id sz hin))
  · exact ⟨ofs, h1, h2, h3, h4⟩

private theorem cenv_compat_pos {cenv : compilenv} {vars : List (AST.ident × Int)} {tsz : Int}
    (h : cenv_compat cenv vars tsz) : ∀ id sz, (id, sz) ∈ vars → 0 < id := by
  intro id sz hin
  obtain ⟨ofs, h1, _⟩ := h id sz hin
  exact PTree.get_pos h1

theorem assign_variable_sound :
    ∀ cenv1 sz1 id sz cenv2 sz2 vars,
    -- Lean: `0 < id` (`positive = Nat`, CONVENTIONS P3): identifier zero gets no slot.
    0 < id →
    assign_variable (cenv1, sz1) (id, sz) = (cenv2, sz2) →
    ¬ id ∈ List.map Prod.fst vars →
    0 ≤ sz1 →
    cenv_compat cenv1 vars sz1 →
    cenv_separated cenv1 vars →
    cenv_compat cenv2 (vars ++ (id, sz) :: []) sz2
    ∧ cenv_separated cenv2 (vars ++ (id, sz) :: []) := by
  intro cenv1 sz1 id sz cenv2 sz2 vars hid h1 h2 h3 h4 h5
  obtain ⟨A, B⟩ := assignVariableSoundAny h1 h2 h3 (cenv_compat_any h4) h5
  refine ⟨cenv_compat_of_any A ?_, B⟩
  intro id' sz' hin
  rcases List.mem_append.1 hin with h | h
  · exact cenv_compat_pos h4 id' sz' h
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    rw [h.1]; exact hid

theorem assign_variables_sound :
    ∀ vars' cenv1 sz1 cenv2 sz2 vars,
    -- Lean: positivity of the new identifiers (`positive = Nat`, CONVENTIONS P3).
    (∀ id, id ∈ List.map Prod.fst vars' → 0 < id) →
    assign_variables (cenv1, sz1) vars' = (cenv2, sz2) →
    list_norepet (List.map Prod.fst vars' ++ List.map Prod.fst vars) →
    0 ≤ sz1 →
    cenv_compat cenv1 vars sz1 →
    cenv_separated cenv1 vars →
    cenv_compat cenv2 (vars ++ vars') sz2 ∧ cenv_separated cenv2 (vars ++ vars') := by
  intro vars' cenv1 sz1 cenv2 sz2 vars hpos h1 h2 h3 h4 h5
  obtain ⟨A, B⟩ := assignVariablesSoundAny vars' cenv1 sz1 cenv2 sz2 vars h1
    (nodup_of_list_norepet h2) h3 (cenv_compat_any h4) h5
  refine ⟨cenv_compat_of_any A ?_, B⟩
  intro id' sz' hin
  rcases List.mem_append.1 hin with h | h
  · exact cenv_compat_pos h4 id' sz' h
  · exact hpos id' (List.mem_map.2 ⟨_, h, rfl⟩)

-- Lean: Coqlib's `list_norepet` from `List.Nodup`.
private theorem list_norepet_of_nodup {A : Type} {xs : List A} (h : xs.Nodup) :
    list_norepet xs := by
  induction xs with
  | nil => exact .list_norepet_nil
  | cons x xs ih =>
      rw [List.nodup_cons] at h
      exact .list_norepet_cons _ _ h.1 (ih h.2)

theorem permutation_norepet :
    ∀ (A : Type) (l l' : List A), List.Perm l l' → list_norepet l → list_norepet l' := by
  intro A l l' hp hn
  exact list_norepet_of_nodup (hp.nodup_iff.1 (nodup_of_list_norepet hn))

-- Lean: permutation facts of the specialised `VarSort` (Rocq: `Mergesort.Permuted_sort`).
section VarSortPerm
open CompCert.Cminorgen.VarSort

private theorem mergePerm : ∀ (l₁ l₂ : List (AST.ident × Int)),
    (merge l₁ l₂).Perm (l₁ ++ l₂)
  | [], l₂ => by simp [merge]
  | l₁, [] => by cases l₁ <;> simp [merge]
  | a₁ :: r₁, a₂ :: r₂ => by
      rw [merge]
      split
      · exact (mergePerm r₁ (a₂ :: r₂)).cons a₁
      · exact ((mergePerm (a₁ :: r₁) r₂).cons a₂).trans List.perm_middle.symm
termination_by l₁ l₂ => (l₁.length, l₂.length)

private def flattenStack : List (Option (List α)) → List α
  | [] => []
  | none :: rest => flattenStack rest
  | some l :: rest => l ++ flattenStack rest

private theorem mergeListToStackPerm : ∀
    (stack : List (Option (List (AST.ident × Int)))) (l : List (AST.ident × Int)),
    (flattenStack (merge_list_to_stack stack l)).Perm (l ++ flattenStack stack)
  | [], l => by simp [merge_list_to_stack, flattenStack]
  | none :: rest, l => by simp [merge_list_to_stack, flattenStack]
  | some l' :: rest, l => by
      rw [merge_list_to_stack, flattenStack]
      exact (mergeListToStackPerm rest (merge l' l)).trans <|
        ((mergePerm l' l).append (List.Perm.refl _)).trans <| by
          simpa [flattenStack, List.append_assoc] using
            (List.Perm.append_right (flattenStack rest)
              (List.perm_append_comm (l₁ := l') (l₂ := l)))
termination_by stack l => stack.length

private theorem mergeStackPerm : ∀ (stack : List (Option (List (AST.ident × Int)))),
    (merge_stack stack).Perm (flattenStack stack)
  | [] => by simp [merge_stack, flattenStack]
  | none :: rest => by
      simpa [merge_stack, flattenStack] using mergeStackPerm rest
  | some l :: rest => by
      rw [merge_stack, flattenStack]
      exact (mergePerm l (merge_stack rest)).trans
        ((List.Perm.refl l).append (mergeStackPerm rest))
termination_by stack => stack.length

private theorem iterMergePerm : ∀
    (stack : List (Option (List (AST.ident × Int)))) (vars : List (AST.ident × Int)),
    (iter_merge stack vars).Perm (vars ++ flattenStack stack)
  | stack, [] => by
      simpa [iter_merge] using mergeStackPerm stack
  | stack, a :: rest => by
      rw [iter_merge]
      exact (iterMergePerm (merge_list_to_stack stack [a]) rest).trans <|
        ((List.Perm.refl rest).append (mergeListToStackPerm stack [a])).trans <|
          (List.perm_middle (a := a) (l₁ := rest)
              (l₂ := flattenStack stack))
termination_by stack vars => vars.length

-- Lean: Rocq's `VarSort.Permuted_sort` (Mergesort), for the specialised `VarSort`.
private theorem sortPerm (vars : List (AST.ident × Int)) :
    (sort vars).Perm vars := by
  simpa [sort, flattenStack] using iterMergePerm [] vars

end VarSortPerm

-- Lean: the previous port's `build_compilenv_sound` over `CenvCompatAny` (no positivity premise).
private theorem buildCompilenvSound {fn : Csharpminor.function} {cenv : compilenv}
    {stackSize : Int} (hbuild : build_compilenv fn = (cenv, stackSize))
    (hnodup : (fn.fn_vars.map Prod.fst).Nodup) :
    CenvCompatAny cenv fn.fn_vars stackSize ∧ cenv_separated cenv fn.fn_vars := by
  have hsortNodup : ((VarSort.sort fn.fn_vars).map Prod.fst).Nodup :=
    List.Perm.nodup ((sortPerm fn.fn_vars).map Prod.fst).symm hnodup
  have hs := assignVariablesSoundAny (VarSort.sort fn.fn_vars) PTree.empty 0
    cenv stackSize [] hbuild (by simpa using hsortNodup) (by omega)
    (by intro id size h; simp at h)
    (by intro id₁ size₁ ofs₁ id₂ size₂ ofs₂ h; simp at h)
  constructor
  · intro id size hin
    apply hs.1 id size
    exact (sortPerm fn.fn_vars).mem_iff.mpr (by simpa using hin)
  · intro id₁ size₁ ofs₁ id₂ size₂ ofs₂ hin₁ hin₂
    apply hs.2 id₁ size₁ ofs₁ id₂ size₂ ofs₂
    · exact (sortPerm fn.fn_vars).mem_iff.mpr (by simpa using hin₁)
    · exact (sortPerm fn.fn_vars).mem_iff.mpr (by simpa using hin₂)

theorem build_compilenv_sound :
    ∀ f cenv sz,
    -- Lean: positivity of the variables (`positive = Nat`, CONVENTIONS P3).
    (∀ id, id ∈ List.map Prod.fst (Csharpminor.fn_vars f) → 0 < id) →
    build_compilenv f = (cenv, sz) →
    list_norepet (List.map Prod.fst (Csharpminor.fn_vars f)) →
    cenv_compat cenv (Csharpminor.fn_vars f) sz ∧ cenv_separated cenv (Csharpminor.fn_vars f) := by
  intro f cenv sz hpos h1 h2
  obtain ⟨A, B⟩ := buildCompilenvSound h1 (nodup_of_list_norepet h2)
  exact ⟨cenv_compat_of_any A (fun id sz hin => hpos id (List.mem_map.2 ⟨_, hin, rfl⟩)), B⟩

theorem assign_variables_domain (id : AST.ident) : ∀
    (vars : List (AST.ident × Int)) (cesz : compilenv × Int),
    ((Prod.fst (assign_variables cesz vars)) ! id) ≠ none →
    ((Prod.fst cesz) ! id) ≠ none ∨ id ∈ List.map Prod.fst vars
  | [], state, h => by
      exact .inl (by simpa [assign_variables] using h)
  | entry :: vars, state, h => by
      have ih := assign_variables_domain id vars (assign_variable state entry) (by
        simpa [assign_variables] using h)
      rcases entry with ⟨entryId, size⟩
      rcases state with ⟨cenv, stackSize⟩
      rcases ih with hcur | hin
      · by_cases heq : id = entryId
        · exact .inr (by simp [heq])
        · exact .inl (by
            simpa [assign_variable, Maps.PTree.gso _ _ _ _ heq] using hcur)
      · exact .inr (by simp [hin])
termination_by vars state => vars.length

theorem build_compilenv_domain :
    ∀ f cenv sz id ofs,
    build_compilenv f = (cenv, sz) →
    (cenv ! id) = some ofs → id ∈ List.map Prod.fst (Csharpminor.fn_vars f) := by
  intro fn cenv stackSize id ofs hbuild hget
  unfold build_compilenv at hbuild
  have hdomain := assign_variables_domain id (VarSort.sort fn.fn_vars)
      (PTree.empty, 0)
  rw [hbuild] at hdomain
  have hnonnull : cenv.get id ≠ none := by rw [hget]; simp
  rcases hdomain hnonnull with hempty | hin
  · simp [PTree.empty, PTree.get] at hempty
  · exact ((sortPerm fn.fn_vars).map Prod.fst).mem_iff.mp hin

-- Lean: the previous port's disjointness of identifier lists (Coqlib's `list_disjoint`, `List.Mem`).
private def IdentifiersDisjoint (left right : List AST.ident) : Prop :=
  ∀ id, id ∈ left → id ∈ right → False

/-! Initialization of C#minor temporaries and Cminor local variables. -/

-- Lean: the previous port's proof.
private theorem createUndefTempsValAny {id : AST.ident} {v : val} {temps : List AST.ident}
    (hget : (Csharpminor.create_undef_temps temps).get id = some v) :
    id ∈ temps ∧ v = .Vundef := by
  have hid : 1 ≤ id := PTree.get_pos hget
  induction temps with
  | nil => simp [Csharpminor.create_undef_temps, PTree.empty, PTree.get] at hget
  | cons head tail ih =>
      simp only [Csharpminor.create_undef_temps] at hget
      by_cases heq : id = head
      · subst id
        rw [Maps.PTree.gss _ hid _ _] at hget
        exact ⟨by simp, (Option.some.inj hget).symm⟩
      · rw [Maps.PTree.gso _ _ _ _ heq] at hget
        obtain ⟨hin, hv⟩ := ih hget
        exact ⟨by simp [hin], hv⟩

theorem create_undef_temps_val :
    ∀ id v temps, ((Csharpminor.create_undef_temps temps) ! id) = some v → id ∈ temps ∧ v = .Vundef :=
  fun _ _ _ h => createUndefTempsValAny h

def set_params' (vl : List val) (il : List AST.ident) (te : Cminor.env) : Cminor.env :=
  match il, vl with
  | i1 :: il, v1 :: vl => set_params' vl il (PTree.set i1 v1 te)
  | i1 :: il, [] => set_params' [] il (PTree.set i1 .Vundef te)
  | _, _ => te

theorem bind_parameters_agree_rec :
    ∀ f vars vals tvals le1 le2 te,
    Csharpminor.bind_parameters vars vals le1 = some le2 →
    Val.inject_list f vals tvals →
    match_temps f le1 te →
    match_temps f le2 (set_params' tvals vars te) := by
  intro f vars vals tvals le₁ le₂ te hbind hinject hmatch
  induction vars generalizing vals tvals le₁ te with
  | nil =>
      cases vals with
      | nil =>
          cases hinject
          simp only [Csharpminor.bind_parameters] at hbind
          cases hbind
          exact hmatch
      | cons value vals => simp [Csharpminor.bind_parameters] at hbind
  | cons id vars ih =>
      cases vals with
      | nil => simp [Csharpminor.bind_parameters] at hbind
      | cons value vals =>
          cases hinject with
          | inject_list_cons hvalue hvalues =>
              simp only [Csharpminor.bind_parameters] at hbind
              simp only [set_params']
              exact ih _ _ _ _ hbind hvalues (match_temps_assign _ _ _ _ _ _ hmatch hvalue)

theorem set_params'_outside :
    ∀ (id : AST.ident) (il : List AST.ident) (vl : List val) (te : Cminor.env),
    ¬ id ∈ il → ((set_params' vl il te) ! id) = (te ! id) := by
  intro id ids values te hout
  induction ids generalizing values te with
  | nil => simp [set_params']
  | cons head tail ih =>
      have hne : id ≠ head := by simpa using fun h => hout (by simp [h])
      have htail : id ∉ tail := by simpa using fun h => hout (by simp [h])
      cases values with
      | nil =>
          simp only [set_params']
          rw [ih [] (te.set head .Vundef) htail, Maps.PTree.gso _ _ _ _ hne]
      | cons value values =>
          simp only [set_params']
          rw [ih values (te.set head value) htail, Maps.PTree.gso _ _ _ _ hne]

-- Lean: with the positivity of `id` (the previous port's statement).
private theorem set_params'_inside_pos {id : AST.ident} {ids : List AST.ident} {values : List val}
    {te₁ te₂ : Cminor.env} (hpos : 1 ≤ id) (hin : id ∈ ids) :
    (set_params' values ids te₁).get id =
      (set_params' values ids te₂).get id := by
  induction ids generalizing values te₁ te₂ with
  | nil => simp at hin
  | cons head tail ih =>
      by_cases htail : id ∈ tail
      · cases values <;> simp only [set_params'] <;> exact ih htail
      · have heq : id = head := by simpa [htail] using hin
        subst head
        cases values with
        | nil =>
            simp only [set_params']
            rw [set_params'_outside id tail [] (te₁.set id .Vundef) htail,
              set_params'_outside id tail [] (te₂.set id .Vundef) htail,
              Maps.PTree.gss _ hpos _ _, Maps.PTree.gss _ hpos _ _]
        | cons value values =>
            simp only [set_params']
            rw [set_params'_outside id tail values (te₁.set id value) htail,
              set_params'_outside id tail values (te₂.set id value) htail,
              Maps.PTree.gss _ hpos _ _, Maps.PTree.gss _ hpos _ _]

theorem set_params'_inside :
    ∀ id il vl te1 te2,
    id ∈ il →
    ((set_params' vl il te1) ! id) = ((set_params' vl il te2) ! id) := by
  intro id il vl te1 te2 hin
  cases id with
  | zero => rw [PTree.get_zero, PTree.get_zero]
  | succ n => exact set_params'_inside_pos (Nat.succ_pos n) hin

-- Lean: for a positive `id` (the previous port's statement).
private theorem set_params_set_params'_pos {ids : List AST.ident} {values : List val}
    (hnodup : ids.Nodup) {id : AST.ident} (hid : 1 ≤ id) :
    (Cminor.set_params values ids).get id =
      (set_params' values ids PTree.empty).get id := by
  induction ids generalizing values with
  | nil => simp [Cminor.set_params, set_params']
  | cons head tail ih =>
      have hheadout : head ∉ tail := (List.nodup_cons.mp hnodup).1
      have htailnodup : tail.Nodup := (List.nodup_cons.mp hnodup).2
      cases values with
      | nil =>
          simp only [Cminor.set_params, set_params']
          by_cases heq : id = head
          · subst id
            rw [Maps.PTree.gss _ hid _ _,
              set_params'_outside head tail [] (PTree.empty.set head .Vundef) hheadout,
              Maps.PTree.gss _ hid _ _]
          · rw [Maps.PTree.gso _ _ _ _ heq, ih htailnodup]
            by_cases hin : id ∈ tail
            · exact set_params'_inside_pos hid hin
            · rw [set_params'_outside id tail [] PTree.empty hin,
                set_params'_outside id tail [] (PTree.empty.set head .Vundef) hin,
                Maps.PTree.gso _ _ _ _ heq]
      | cons value values =>
          simp only [Cminor.set_params, set_params']
          by_cases heq : id = head
          · subst id
            rw [Maps.PTree.gss _ hid _ _,
              set_params'_outside head tail values (PTree.empty.set head value) hheadout,
              Maps.PTree.gss _ hid _ _]
          · rw [Maps.PTree.gso _ _ _ _ heq, ih htailnodup]
            by_cases hin : id ∈ tail
            · exact set_params'_inside_pos hid hin
            · rw [set_params'_outside id tail values PTree.empty hin,
                set_params'_outside id tail values (PTree.empty.set head value) hin,
                Maps.PTree.gso _ _ _ _ heq]

theorem set_params_set_params' :
    ∀ il vl id,
    list_norepet il →
    ((Cminor.set_params vl il) ! id) = ((set_params' vl il (PTree.empty : PTree val)) ! id) := by
  intro il vl id hnorepet
  cases id with
  | zero => rw [PTree.get_zero, PTree.get_zero]
  | succ n => exact set_params_set_params'_pos (nodup_of_list_norepet hnorepet) (Nat.succ_pos n)

theorem set_locals_outside :
    ∀ (e : Cminor.env) (id : AST.ident) (il : List AST.ident),
    ¬ id ∈ il → ((Cminor.set_locals il e) ! id) = (e ! id) := by
  intro e id ids hout
  induction ids with
  | nil => rfl
  | cons head tail ih =>
      have hne : id ≠ head := by simpa using fun h => hout (by simp [h])
      have htail : id ∉ tail := by simpa using fun h => hout (by simp [h])
      simp only [Cminor.set_locals]
      rw [Maps.PTree.gso _ _ _ _ hne, ih htail]

theorem set_locals_inside :
    ∀ (e : Cminor.env) {id : AST.ident} {il : List AST.ident},
    -- Lean: `0 < id` (`positive = Nat`, CONVENTIONS P3): `PTree.set 0` is the identity.
    0 < id →
    id ∈ il → ((Cminor.set_locals il e) ! id) = some .Vundef := by
  intro e id ids hpos hin
  induction ids with
  | nil => simp at hin
  | cons head tail ih =>
      simp only [Cminor.set_locals]
      by_cases heq : id = head
      · subst head
        exact Maps.PTree.gss _ hpos Vundef _
      · rw [Maps.PTree.gso _ _ _ _ heq]
        exact ih (by simpa [heq] using hin)

-- Lean: for a positive `id` (the previous port's statement).
private theorem set_locals_set_params'_pos {vars params : List AST.ident}
    {values : List val} (hparamsNodup : params.Nodup)
    (hdisjoint : IdentifiersDisjoint params vars) {id : AST.ident} (hid : 1 ≤ id) :
    (Cminor.set_locals vars (Cminor.set_params values params)).get id =
      (set_params' values params (Cminor.set_locals vars PTree.empty)).get id := by
  by_cases hvars : id ∈ vars
  · have hparams : id ∉ params := by
      intro hin
      exact hdisjoint id hin hvars
    rw [set_locals_inside _ hid hvars,
      set_params'_outside id params values (Cminor.set_locals vars PTree.empty) hparams,
      set_locals_inside _ hid hvars]
  · rw [set_locals_outside _ id vars hvars,
      set_params_set_params'_pos hparamsNodup hid]
    by_cases hparams : id ∈ params
    · exact set_params'_inside_pos hid hparams
    · rw [set_params'_outside id params values PTree.empty hparams,
        set_params'_outside id params values (Cminor.set_locals vars PTree.empty) hparams,
        set_locals_outside _ id vars hvars]

theorem set_locals_set_params' :
    ∀ vars vals params id,
    list_norepet params →
    list_disjoint params vars →
    ((Cminor.set_locals vars (Cminor.set_params vals params)) ! id) =
    ((set_params' vals params (Cminor.set_locals vars (PTree.empty : PTree val))) ! id) := by
  intro vars vals params id hnorepet hdisjoint
  cases id with
  | zero => rw [PTree.get_zero, PTree.get_zero]
  | succ n =>
      exact set_locals_set_params'_pos (nodup_of_list_norepet hnorepet)
        (fun x h1 h2 => hdisjoint x x h1 h2 rfl) (Nat.succ_pos n)

-- Lean: the previous port's proof (key zero is ignored by both `PTree`s).
private theorem bindParametersAgreeAny {f : meminj} {params temps : List AST.ident}
    {vals tvals : List val} {le : Csharpminor.temp_env}
    (hparamsNodup : params.Nodup) (hdisjoint : IdentifiersDisjoint params temps)
    (hbind : Csharpminor.bind_parameters params vals
      (Csharpminor.create_undef_temps temps) = some le)
    (hinject : Val.inject_list f vals tvals) :
    match_temps f le (Cminor.set_locals temps (Cminor.set_params tvals params)) := by
  have hbase : match_temps f (Csharpminor.create_undef_temps temps)
      (Cminor.set_locals temps PTree.empty) := by
    intro id v hget
    have hid := PTree.get_pos hget
    obtain ⟨hin, rfl⟩ := createUndefTempsValAny hget
    exact ⟨Vundef, set_locals_inside _ hid hin, Val.inject.val_inject_undef _⟩
  have hagree := bind_parameters_agree_rec _ _ _ _ _ _ _ hbind hinject hbase
  intro id v hget
  have hid := PTree.get_pos hget
  obtain ⟨tv, htget, htinj⟩ := hagree id v hget
  refine ⟨tv, ?_, htinj⟩
  rw [set_locals_set_params'_pos hparamsNodup hdisjoint hid]
  exact htget

theorem bind_parameters_agree :
    ∀ f params temps vals tvals le,
    Csharpminor.bind_parameters params vals (Csharpminor.create_undef_temps temps) = some le →
    Val.inject_list f vals tvals →
    list_norepet params →
    list_disjoint params temps →
    match_temps f le (Cminor.set_locals temps (Cminor.set_params tvals params)) := by
  intro f params temps vals tvals le hbind hinject hnorepet hdisjoint
  exact bindParametersAgreeAny (nodup_of_list_norepet hnorepet)
    (fun x h1 h2 => hdisjoint x x h1 h2 rfl) hbind hinject

/-- The main result in this section. -/
theorem match_callstack_function_entry :
    ∀ fn cenv tf m e m' tm tm' sp f cs args targs le,
    build_compilenv fn = (cenv, tf.fn_stackspace) →
    tf.fn_stackspace ≤ Ptrofs.max_unsigned →
    list_norepet (List.map Prod.fst (Csharpminor.fn_vars fn)) →
    list_norepet (Csharpminor.fn_params fn) →
    list_disjoint (Csharpminor.fn_params fn) (Csharpminor.fn_temps fn) →
    Csharpminor.alloc_variables Csharpminor.empty_env m (Csharpminor.fn_vars fn) e m' →
    Csharpminor.bind_parameters (Csharpminor.fn_params fn) args
      (Csharpminor.create_undef_temps fn.fn_temps) = some le →
    Val.inject_list f args targs →
    Mem.alloc tm 0 tf.fn_stackspace = (tm', sp) →
    match_callstack prog f m tm cs (Mem.nextblock m) (Mem.nextblock tm) →
    Mem.inject f m tm →
    let te := Cminor.set_locals (Csharpminor.fn_temps fn)
      (Cminor.set_params targs (Csharpminor.fn_params fn))
    ∃ f',
       match_callstack prog f' m' tm'
                       (Frame cenv tf e le te sp (Mem.nextblock m) (Mem.nextblock m') :: cs)
                       (Mem.nextblock m') (Mem.nextblock tm')
    ∧ Mem.inject f' m' tm' := by
  intro fn cenv tf m e m' tm tm' sp f cs args targs le hbuild hstackMax hvarsNorepet
    hparamsNorepet hdisjoint halloc hbind hargs htalloc hstack hinject te
  obtain ⟨hcompat, hseparated⟩ := buildCompilenvSound hbuild (nodup_of_list_norepet hvarsNorepet)
  obtain ⟨f', h1, h2⟩ := match_callstack_alloc_variables_any htalloc hstackMax halloc
    (nodup_of_list_norepet hvarsNorepet) hcompat hseparated
    (fun id ofs hget => build_compilenv_domain _ _ _ _ _ hbuild hget)
    hinject hstack
    (bind_parameters_agree _ _ _ _ _ _ hbind hargs hparamsNorepet hdisjoint)
  exact ⟨f', h1, h2⟩

/-! # Compatibility of evaluation functions with respect to memory injections. -/

theorem val_inject_val_of_bool :
    ∀ f b, Val.inject f (Val.of_bool b) (Val.of_bool b) := by
  intro f b; cases b <;> exact .inject_int _

theorem val_inject_val_of_optbool :
    ∀ f ob, Val.inject f (Val.of_optbool ob) (Val.of_optbool ob) := by
  intro f ob
  cases ob with
  | none => exact .val_inject_undef _
  | some b => cases b <;> exact .inject_int _

-- Rocq: Ltac TrivialExists := ... (Lean: the local tactic `inj_triv` below closes the
-- `Val.inject` goals between equal non-pointer results or from `Vundef`).
local macro "inj_triv" : tactic =>
  `(tactic| first | exact Val.inject_int _ | exact Val.inject_long _ | exact Val.inject_float _ | exact Val.inject_single _ | exact Val.val_inject_undef _)

/-- Compatibility of `eval_unop` with respect to `Val.inject`. -/
theorem eval_unop_compat :
    ∀ f op v1 tv1 v,
    Cminor.eval_unop op v1 = some v →
    Val.inject f v1 tv1 →
    ∃ tv,
       Cminor.eval_unop op tv1 = some tv
    ∧ Val.inject f v tv := by
  intro f op v1 tv1 v h1 h2
  cases h2 <;> cases op <;>
    simp only [Cminor.eval_unop, Val.zero_ext, Val.sign_ext, Val.negint, Val.notint, Val.negf,
      Val.absf, Val.negfs, Val.absfs, Val.singleoffloat, Val.floatofsingle, Val.intoffloat,
      Val.intuoffloat, Val.floatofint, Val.floatofintu, Val.intofsingle, Val.intuofsingle,
      Val.singleofint, Val.singleofintu, Val.negl, Val.notl, Val.loword, Val.longofint,
      Val.longofintu, Val.longoffloat, Val.longuoffloat, Val.floatoflong, Val.floatoflongu,
      Val.longofsingle, Val.longuofsingle, Val.singleoflong, Val.singleoflongu,
      Coqlib.option_map, Option.some.injEq, reduceCtorEq, exists_eq_left'] at h1 ⊢ <;>
    first
    | (subst h1; inj_triv)
    | (split at h1 <;> simp only [Option.some.injEq, reduceCtorEq] at h1 <;> subst h1 <;> inj_triv)
    | (refine ⟨v, h1, ?_⟩; split at h1 <;> simp only [Option.some.injEq, reduceCtorEq] at h1 <;> subst h1 <;> inj_triv)

/-- Compatibility of `eval_binop` with respect to `Val.inject`. -/
theorem eval_binop_compat :
    ∀ f op v1 tv1 v2 tv2 v m tm,
    Cminor.eval_binop op v1 v2 m = some v →
    Val.inject f v1 tv1 →
    Val.inject f v2 tv2 →
    Mem.inject f m tm →
    ∃ tv,
       Cminor.eval_binop op tv1 tv2 tm = some tv
    ∧ Val.inject f v tv := by
  intro f op v1 tv1 v2 tv2 v m tm H H0 H1 H2
  -- Rocq: the four memory hypotheses of `Val.cmpu_bool_inject`/`Val.cmplu_bool_inject`.
  have CMPLU : ∀ c b, Val.cmplu_bool (Mem.valid_pointer m) c v1 v2 = some b →
      Val.cmplu_bool (Mem.valid_pointer tm) c tv1 tv2 = some b := fun c b E =>
    Val.cmplu_bool_inject f _ _
      (fun b1 ofs b2 delta hm hv =>
        Mem.valid_pointer_inject_val _ _ _ _ _ _ _ H2 hv (.inject_ptr _ _ _ _ _ hm rfl))
      (fun b1 ofs b2 delta hm hw => by
        have := Mem.weak_valid_pointer_inject_val _ _ _ _ _ _ _ H2
          (by simpa [Mem.weak_valid_pointer] using hw) (.inject_ptr _ _ _ _ _ hm rfl)
        simpa [Mem.weak_valid_pointer] using this)
      (fun b1 ofs b2 delta hm hw =>
        Mem.weak_valid_pointer_inject_no_overflow _ _ _ _ _ _ _ H2
          (by simpa [Mem.weak_valid_pointer] using hw) hm)
      (fun _ _ _ _ _ _ _ _ hne hp1 hp2 hm1 hm2 =>
        Mem.different_pointers_inject _ _ _ _ _ _ _ _ _ _ _ H2 hne hp1 hp2 hm1 hm2)
      c v1 v2 tv1 tv2 b H0 H1 E
  cases op <;> simp only [Cminor.eval_binop, Option.some.injEq] at H ⊢
  case Oadd => subst H; exact ⟨_, rfl, Val.add_inject f _ _ _ _ H0 H1⟩
  case Osub => subst H; exact ⟨_, rfl, Val.sub_inject f _ _ _ _ H0 H1⟩
  case Oaddl => subst H; exact ⟨_, rfl, Val.addl_inject f _ _ _ _ H0 H1⟩
  case Osubl => subst H; exact ⟨_, rfl, Val.subl_inject f _ _ _ _ H0 H1⟩
  case Ocmpu c =>
    subst H
    refine ⟨_, rfl, ?_⟩
    unfold Val.cmpu
    cases E : Val.cmpu_bool (Mem.valid_pointer m) c v1 v2 with
    | none => exact .val_inject_undef _
    | some b =>
      rw [Val.cmpu_bool_inject f _ _ c v1 v2 tv1 tv2 b H0 H1 E]
      exact val_inject_val_of_optbool f (some b)
  case Ocmplu c =>
    unfold Val.cmplu at H ⊢
    cases E : Val.cmplu_bool (Mem.valid_pointer m) c v1 v2 with
    | none => rw [E] at H; cases H
    | some b =>
      rw [E] at H; cases H
      rw [CMPLU c b E]
      exact ⟨_, rfl, val_inject_val_of_bool f b⟩
  all_goals clear CMPLU
  -- the operators returning `some (g v1 v2)`
  all_goals first
    | (subst H; refine ⟨_, rfl, ?_⟩
       cases H0 <;> cases H1 <;>
       simp only [Val.mul, Val.and, Val.or, Val.xor, Val.shl, Val.shr, Val.shru, Val.addf, Val.subf,
         Val.mulf, Val.divf, Val.addfs, Val.subfs, Val.mulfs, Val.divfs, Val.mull, Val.andl, Val.orl,
         Val.xorl, Val.shll, Val.shrl, Val.shrlu, Val.cmp, Val.cmpf, Val.cmpfs, Val.cmp_bool,
         Val.cmpf_bool, Val.cmpfs_bool] <;>
       first | inj_triv | exact val_inject_val_of_optbool _ _ | (split <;> inj_triv))
    | (cases H0 <;> cases H1 <;>
       simp only [Val.divs, Val.divu, Val.mods, Val.modu, Val.divls, Val.divlu, Val.modls, Val.modlu,
         Val.cmpl, Val.cmpl_bool, Coqlib.option_map, Option.some.injEq, reduceCtorEq] at H ⊢ <;>
       refine ⟨v, H, ?_⟩ <;>
       first
       | (subst H; exact val_inject_val_of_bool _ _)
       | (split at H <;> simp only [Option.some.injEq, reduceCtorEq] at H <;> subst H <;> inj_triv))

/-! # Correctness of Cminor construction functions -/

/-! Correctness of the variable accessor `var_addr` -/

-- Lean: `var_addr_correct` with the preservation of symbols as a premise (the previous port's).
private theorem var_addr_correct_gen (hsymbols : ∀ id, Genv.find_symbol tge id = Genv.find_symbol ge id)
    {f : meminj} {m tm : Mem.mem} {cenv : compilenv} {tf : Cminor.function}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {te : Cminor.env}
    {sp lo hi : block} {cs : callstack} {id : AST.ident} {b : block}
    (hstack : match_callstack prog f m tm
      (Frame cenv tf e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    (heval : Csharpminor.eval_var_addr ge e id b) :
    ∃ tv,
      Cminor.eval_expr tge (.Vptr sp Ptrofs.zero) te tm (var_addr cenv id) tv ∧
      Val.inject f (.Vptr b Ptrofs.zero) tv := by
  have hglobals := match_callstack_match_globalenvs _ _ _ _ _ _ hstack
  cases hstack with
  | mcs_cons cenv tf e le te sp lo hi cs bound tbound hbound hsp htemps henv
      hbounds hpad htail =>
      cases heval with
      | eval_var_addr_local sz hget =>
          have hvar := henv.me_vars id
          rw [hget] at hvar
          cases hcenv : cenv.get id with
          | none =>
              rw [hcenv] at hvar
              cases hvar
          | some ofs =>
              rw [hcenv] at hvar
              cases hvar with
              | match_var_local _ _ _ hinj =>
              refine ⟨.Vptr sp (Ptrofs.repr ofs), ?_, hinj⟩
              simp only [var_addr, hcenv]
              apply Cminor.eval_expr.eval_Econst
              simp [Cminor.eval_constant, Val.offset_ptr, Ptrofs.add,
                Ptrofs.zero, Wrd.add]
      | eval_var_addr_global hnone hfind =>
          have hvar := henv.me_vars id
          rw [hnone] at hvar
          cases hcenv : cenv.get id with
          | some ofs =>
              rw [hcenv] at hvar
              cases hvar
          | none =>
              rw [hcenv] at hvar
              cases hvar
              case match_var_global =>
              rcases hglobals with ⟨globalBound, hglobal⟩
              have hmap : f b = some (b, 0) :=
                hglobal.DOMAIN b (hglobal.SYMBOLS id b hfind)
              have hinj : Val.inject f (.Vptr b Ptrofs.zero)
                  (.Vptr b Ptrofs.zero) := by
                apply Val.inject.inject_ptr b Ptrofs.zero b Ptrofs.zero 0 hmap
                simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]
              refine ⟨.Vptr b Ptrofs.zero, ?_, hinj⟩
              simp only [var_addr, hcenv]
              apply Cminor.eval_expr.eval_Econst
              simp [Cminor.eval_constant, Genv.symbol_address,
                hsymbols id, hfind]

include TRANSL in
theorem var_addr_correct :
    ∀ cenv id f tf e le te sp lo hi m cs tm b,
    match_callstack prog f m tm (Frame cenv tf e le te sp lo hi :: cs)
      (Mem.nextblock m) (Mem.nextblock tm) →
    Csharpminor.eval_var_addr ge e id b →
    ∃ tv,
       Cminor.eval_expr tge (.Vptr sp Ptrofs.zero) te tm (var_addr cenv id) tv
    ∧ Val.inject f (.Vptr b Ptrofs.zero) tv :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 => var_addr_correct_gen (symbols_preserved TRANSL) h1 h2

/-! # Semantic preservation for the translation -/

/-! The proof of semantic preservation uses simulation diagrams of the
  following form:
<<
       e, m1, s ----------------- sp, te1, tm1, ts
          |                                |
         t|                                |t
          v                                v
       e, m2, out --------------- sp, te2, tm2, tout
>>
  where `ts` is the Cminor statement obtained by translating the
  C#minor statement `s`.  The left vertical arrow is an execution
  of a C#minor statement.  The right vertical arrow is an execution
  of a Cminor statement.  The precondition (top vertical bar)
  includes a `mem_inject` relation between the memory states `m1` and `tm1`,
  and a `match_callstack` relation for any callstack having
  `e`, `te1`, `sp` as top frame.  The postcondition (bottom vertical bar)
  is the existence of a memory injection `f2` that extends the injection
  `f1` we started with, preserves the `match_callstack` relation for
  the transformed callstack at the final state, and validates a
  `outcome_inject` relation between the outcomes `out` and `tout`. -/

/-! ## Semantic preservation for expressions -/

theorem bool_of_val_inject :
    ∀ f v tv b,
    Val.bool_of_val v b → Val.inject f v tv → Val.bool_of_val tv b :=
  fun _ _ _ _ h1 h2 => by cases h1; cases h2; exact .bool_of_val_int _

theorem transl_constant_correct :
    ∀ f sp cst v,
    Csharpminor.eval_constant cst = some v →
    ∃ tv,
       Cminor.eval_constant tge sp (transl_constant cst) = some tv
    ∧ Val.inject f v tv := by
  intro f sp constant value hsem
  cases constant <;>
    simp only [Csharpminor.eval_constant, Option.some.injEq] at hsem <;>
    subst value <;>
    simp only [transl_constant, Cminor.eval_constant] <;>
    first
    | exact ⟨_, rfl, .inject_int _⟩
    | exact ⟨_, rfl, .inject_long _⟩
    | exact ⟨_, rfl, .inject_float _⟩
    | exact ⟨_, rfl, .inject_single _⟩

-- Lean: `transl_expr_correct` with the preservation of symbols as a premise.
private theorem transl_expr_correct_gen
    (hsymbols : ∀ id, Genv.find_symbol tge id = Genv.find_symbol ge id)
    {f : meminj} {m tm : Mem.mem} {cenv : compilenv} {tf : Cminor.function}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {te : Cminor.env}
    {sp lo hi : block} {cs : callstack}
    (hmem : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm
      (Frame cenv tf e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    {a : Csharpminor.expr} {v : val}
    (heval : Csharpminor.eval_expr ge e le m a v) {ta : Cminor.expr}
    (htrans : transl_expr cenv a = .OK ta) :
    ∃ tv, Cminor.eval_expr tge (.Vptr sp Ptrofs.zero) te tm ta tv ∧
      Val.inject f v tv := by
  have htemps : match_temps f le te := by
    cases hstack with
    | mcs_cons _ _ _ _ _ _ _ _ _ _ _ _ _ htemps _ _ _ _ => exact htemps
  induction heval generalizing ta with
  | eval_Evar id v hget =>
      simp only [transl_expr, Errors.res.OK.injEq] at htrans
      subst ta
      obtain ⟨tv, htget, hinj⟩ := htemps id v hget
      exact ⟨tv, .eval_Evar id tv htget, hinj⟩
  | eval_Eaddrof id b haddr =>
      simp only [transl_expr, Errors.res.OK.injEq] at htrans
      subst ta
      exact var_addr_correct_gen hsymbols hstack haddr
  | eval_Econst c v hc =>
      simp only [transl_expr, Errors.res.OK.injEq] at htrans
      subst ta
      obtain ⟨tv, htc, hinj⟩ := transl_constant_correct f (.Vptr sp Ptrofs.zero) _ _ hc
      exact ⟨tv, .eval_Econst _ _ htc, hinj⟩
  | eval_Eunop op a v1 v heval hop ih =>
      cases hta : transl_expr cenv a with
      | Error msg =>
          simp only [transl_expr, hta, bind, Errors.bind] at htrans
          cases htrans
      | OK ta1 =>
          simp only [transl_expr, hta, bind, Errors.bind, pure, Errors.res.OK.injEq] at htrans
          subst ta
          obtain ⟨tv1, heval1, hinj1⟩ := ih hta
          obtain ⟨tv, htop, hinj⟩ := eval_unop_compat _ _ _ _ _ hop hinj1
          exact ⟨tv, .eval_Eunop op ta1 tv1 tv heval1 htop, hinj⟩
  | eval_Ebinop op a1 a2 v1 v2 v heval1 heval2 hop ih1 ih2 =>
      cases hta1 : transl_expr cenv a1 with
      | Error msg =>
          simp only [transl_expr, hta1, bind, Errors.bind] at htrans
          cases htrans
      | OK ta1 =>
          cases hta2 : transl_expr cenv a2 with
          | Error msg =>
              simp only [transl_expr, hta1, hta2, bind, Errors.bind] at htrans
              cases htrans
          | OK ta2 =>
              simp only [transl_expr, hta1, hta2, bind, Errors.bind, pure,
                Errors.res.OK.injEq] at htrans
              subst ta
              obtain ⟨tv1, heval1', hinj1⟩ := ih1 hta1
              obtain ⟨tv2, heval2', hinj2⟩ := ih2 hta2
              obtain ⟨tv, htop, hinj⟩ := eval_binop_compat _ _ _ _ _ _ _ _ _ hop hinj1 hinj2 hmem
              exact ⟨tv, .eval_Ebinop op ta1 ta2 tv1 tv2 tv
                heval1' heval2' htop, hinj⟩
  | eval_Eload chunk a vaddr v heval hload ih =>
      cases hta : transl_expr cenv a with
      | Error msg =>
          simp only [transl_expr, hta, bind, Errors.bind] at htrans
          cases htrans
      | OK ta1 =>
          simp only [transl_expr, hta, bind, Errors.bind, pure, Errors.res.OK.injEq] at htrans
          subst ta
          obtain ⟨tvaddr, heval1, hinjAddr⟩ := ih hta
          obtain ⟨tv, htload, hinj⟩ := Mem.loadv_inject _ _ _ _ _ _ _ hmem hload hinjAddr
          exact ⟨tv, .eval_Eload chunk ta1 tvaddr tv heval1 htload, hinj⟩

include TRANSL in
theorem transl_expr_correct :
    ∀ f m tm cenv tf e le te sp lo hi cs (MINJ : Mem.inject f m tm) (MATCH : match_callstack prog f m tm
               (Frame cenv tf e le te sp lo hi :: cs)
               (Mem.nextblock m) (Mem.nextblock tm)),
    ∀ a v,
    Csharpminor.eval_expr ge e le m a v →
    ∀ ta (TR : transl_expr cenv a = .OK ta),
    ∃ tv,
       Cminor.eval_expr tge (.Vptr sp Ptrofs.zero) te tm ta tv
    ∧ Val.inject f v tv :=
by
  intro f m tm cenv tf e le te sp lo hi cs MINJ MATCH a v h ta TR
  exact transl_expr_correct_gen (symbols_preserved TRANSL)
    MINJ MATCH h TR

-- Lean: `transl_exprlist_correct`, the same way.
private theorem transl_exprlist_correct_gen
    (hsymbols : ∀ id, Genv.find_symbol tge id = Genv.find_symbol ge id)
    {f : meminj} {m tm : Mem.mem} {cenv : compilenv} {tf : Cminor.function}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {te : Cminor.env}
    {sp lo hi : block} {cs : callstack}
    (hmem : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm
      (Frame cenv tf e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    {al : List Csharpminor.expr} {vl : List val}
    (heval : Csharpminor.eval_exprlist ge e le m al vl)
    {tal : List Cminor.expr} (htrans : transl_exprlist cenv al = .OK tal) :
    ∃ tvl, Cminor.eval_exprlist tge (.Vptr sp Ptrofs.zero) te tm tal tvl ∧
      Val.inject_list f vl tvl := by
  induction heval generalizing tal with
  | eval_Enil =>
      simp only [transl_exprlist, Errors.res.OK.injEq] at htrans
      subst tal
      exact ⟨[], .eval_Enil, .inject_list_nil⟩
  | eval_Econs a al v vl heval hlist ih =>
      cases hta : transl_expr cenv a with
      | Error msg =>
          simp only [transl_exprlist, hta, bind, Errors.bind] at htrans
          cases htrans
      | OK ta =>
          cases htal : transl_exprlist cenv al with
          | Error msg =>
              simp only [transl_exprlist, hta, htal, bind, Errors.bind] at htrans
              cases htrans
          | OK tal' =>
              simp only [transl_exprlist, hta, htal, bind, Errors.bind, pure,
                Errors.res.OK.injEq] at htrans
              subst tal
              obtain ⟨tv, heval', hinj⟩ := transl_expr_correct_gen
                hsymbols hmem hstack heval hta
              obtain ⟨tvl, hlist', hinjs⟩ := ih htal
              exact ⟨tv :: tvl, .eval_Econs ta tal' tv tvl heval' hlist',
                .inject_list_cons hinj hinjs⟩

include TRANSL in
theorem transl_exprlist_correct :
    ∀ f m tm cenv tf e le te sp lo hi cs (MINJ : Mem.inject f m tm) (MATCH : match_callstack prog f m tm
               (Frame cenv tf e le te sp lo hi :: cs)
               (Mem.nextblock m) (Mem.nextblock tm)),
    ∀ a v,
    Csharpminor.eval_exprlist ge e le m a v →
    ∀ ta (TR : transl_exprlist cenv a = .OK ta),
    ∃ tv,
       Cminor.eval_exprlist tge (.Vptr sp Ptrofs.zero) te tm ta tv
    ∧ Val.inject_list f v tv :=
by
  intro f m tm cenv tf e le te sp lo hi cs MINJ MATCH a v h ta TR
  exact transl_exprlist_correct_gen (symbols_preserved TRANSL)
    MINJ MATCH h TR

/-! ## Semantic preservation for statements and functions -/

inductive match_cont : Csharpminor.cont → Cminor.cont → compilenv → exit_env → callstack →
    Prop where
  | match_Kstop {cenv xenv} :
      match_cont Csharpminor.Kstop .Kstop cenv xenv []
  | match_Kseq {s k ts tk cenv xenv cs} :
      transl_stmt cenv xenv s = .OK ts →
      match_cont k tk cenv xenv cs →
      match_cont (Csharpminor.Kseq s k) (.Kseq ts tk) cenv xenv cs
  | match_Kseq2 {s1 s2 k ts1 tk cenv xenv cs} :
      transl_stmt cenv xenv s1 = .OK ts1 →
      match_cont (Csharpminor.Kseq s2 k) tk cenv xenv cs →
      match_cont (Csharpminor.Kseq (Csharpminor.Sseq s1 s2) k)
                 (.Kseq ts1 tk) cenv xenv cs
  | match_Kblock {k tk cenv xenv cs} :
      match_cont k tk cenv xenv cs →
      match_cont (Csharpminor.Kblock k) (.Kblock tk) cenv (true :: xenv) cs
  | match_Kblock2 {k tk cenv xenv cs} :
      match_cont k tk cenv xenv cs →
      match_cont k (.Kblock tk) cenv (false :: xenv) cs
  | match_Kcall {optid fn e le k tfn sp te tk cenv xenv lo hi cs sz cenv'} :
      transl_funbody cenv sz fn = .OK tfn →
      match_cont k tk cenv xenv cs →
      match_cont (Csharpminor.Kcall optid fn e le k)
                 (.Kcall optid tfn (.Vptr sp Ptrofs.zero) te tk)
                 cenv' []
                 (Frame cenv tfn e le te sp lo hi :: cs)

variable (prog) in
inductive match_states : Csharpminor.state → Cminor.state → Prop where
  | match_state {fn s k e le m tfn ts tk sp te tm cenv xenv f lo hi cs sz}
      (TRF : transl_funbody cenv sz fn = .OK tfn)
      (TR : transl_stmt cenv xenv s = .OK ts)
      (MINJ : Mem.inject f m tm)
      (MCS : match_callstack prog f m tm
               (Frame cenv tfn e le te sp lo hi :: cs)
               (Mem.nextblock m) (Mem.nextblock tm))
      (MK : match_cont k tk cenv xenv cs) :
      match_states (Csharpminor.state.State fn s k e le m)
                   (.State tfn ts tk (.Vptr sp Ptrofs.zero) te tm)
  | match_state_seq {fn s1 s2 k e le m tfn ts1 tk sp te tm cenv xenv f lo hi cs sz}
      (TRF : transl_funbody cenv sz fn = .OK tfn)
      (TR : transl_stmt cenv xenv s1 = .OK ts1)
      (MINJ : Mem.inject f m tm)
      (MCS : match_callstack prog f m tm
               (Frame cenv tfn e le te sp lo hi :: cs)
               (Mem.nextblock m) (Mem.nextblock tm))
      (MK : match_cont (Csharpminor.Kseq s2 k) tk cenv xenv cs) :
      match_states (Csharpminor.state.State fn (Csharpminor.Sseq s1 s2) k e le m)
                   (.State tfn ts1 tk (.Vptr sp Ptrofs.zero) te tm)
  | match_callstate {fd args k m tfd targs tk tm f cs cenv}
      (TR : transl_fundef fd = .OK tfd)
      (MINJ : Mem.inject f m tm)
      (MCS : match_callstack prog f m tm cs (Mem.nextblock m) (Mem.nextblock tm))
      (MK : match_cont k tk cenv [] cs)
      (ISCC : Csharpminor.is_call_cont k)
      (ARGSINJ : Val.inject_list f args targs) :
      match_states (Csharpminor.state.Callstate fd args k m)
                   (.Callstate tfd targs tk tm)
  | match_returnstate {v k m tv tk tm f cs cenv}
      (MINJ : Mem.inject f m tm)
      (MCS : match_callstack prog f m tm cs (Mem.nextblock m) (Mem.nextblock tm))
      (MK : match_cont k tk cenv [] cs)
      (RESINJ : Val.inject f v tv) :
      match_states (Csharpminor.state.Returnstate v k m)
                   (.Returnstate tv tk tm)

theorem val_inject_function_pointer :
    ∀ bound v fd f tv,
    Genv.find_funct ge v = some fd →
    match_globalenvs prog f bound →
    Val.inject f v tv →
    tv = v := by
  intro bound v fd f tv hfind hglobals hval
  cases v with
  | Vundef => simp [Genv.find_funct] at hfind
  | Vint i => simp [Genv.find_funct] at hfind
  | Vlong i => simp [Genv.find_funct] at hfind
  | Vfloat x => simp [Genv.find_funct] at hfind
  | Vsingle x => simp [Genv.find_funct] at hfind
  | Vptr b ofs =>
      cases hzero : ofs == Ptrofs.zero with
      | false => simp [Genv.find_funct, ne_of_beq_false hzero] at hfind
      | true =>
        have hfptr : Genv.find_funct_ptr ge b = some fd := by
          simpa [Genv.find_funct, beq_iff_eq.mp hzero] using hfind
        cases hval with
        | inject_ptr _ _ tb tofs delta hm hoff =>
            have hdomain := hglobals.DOMAIN b (hglobals.FUNCTIONS b fd hfptr)
            rw [hdomain] at hm
            simp only [Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            rw [hoff]
            simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]

theorem match_call_cont :
    ∀ k tk cenv xenv cs,
    match_cont k tk cenv xenv cs →
    match_cont (Csharpminor.call_cont k) (Cminor.call_cont tk) cenv [] cs := by
  intro k tk cenv xenv cs h
  induction h with
  | match_Kstop => exact .match_Kstop
  | match_Kseq _ _ ih => exact ih
  | match_Kseq2 _ _ ih => exact ih
  | match_Kblock _ ih => exact ih
  | match_Kblock2 _ ih => exact ih
  | match_Kcall hbody hcont _ => exact .match_Kcall hbody hcont

/-! ## Switch tables -/

theorem match_is_call_cont :
    ∀ tfn te sp tm k tk cenv xenv cs,
    match_cont k tk cenv xenv cs →
    Csharpminor.is_call_cont k →
    ∃ tk',
      Smallstep.star (Cminor.step S) tge (.State tfn .Sskip tk sp te tm)
                 Events.E0 (.State tfn .Sskip tk' sp te tm)
      ∧ Cminor.is_call_cont tk'
      ∧ match_cont k tk' cenv [] cs := by
  intro tfn te sp tm k tk cenv xenv cs h hcall
  induction h with
  | match_Kstop => exact ⟨.Kstop, Smallstep.star_refl _, trivial, .match_Kstop⟩
  | match_Kseq => simp [Csharpminor.is_call_cont] at hcall
  | match_Kseq2 => simp [Csharpminor.is_call_cont] at hcall
  | match_Kblock => simp [Csharpminor.is_call_cont] at hcall
  | match_Kblock2 hmatch ih =>
      obtain ⟨tk', hsteps, htarget, hmatch'⟩ := ih hcall
      refine ⟨tk', ?_, htarget, hmatch'⟩
      exact Smallstep.star_left _ _ _ _ _ _ _
        (Cminor.step.step_skip_block (S := S) («ge» := tge) tfn _ sp te tm)
        hsteps rfl
  | match_Kcall hbody hcont =>
      exact ⟨_, Smallstep.star_refl _, trivial, .match_Kcall hbody hcont⟩

/-! Properties of `switch` compilation -/

inductive lbl_stmt_tail : Csharpminor.lbl_stmt → Nat → Csharpminor.lbl_stmt → Prop where
  | lstail_O (sl) :
      lbl_stmt_tail sl 0 sl
  | lstail_S {c s sl n sl'} :
      lbl_stmt_tail sl n sl' →
      lbl_stmt_tail (Csharpminor.LScons c s sl) (Nat.succ n) sl'

theorem switch_table_default (sl : Csharpminor.lbl_stmt) (base : Nat) :
    ∃ n,
       lbl_stmt_tail sl n (Csharpminor.select_switch_default sl)
    ∧ Prod.snd (switch_table sl base) = n + base := by
  cases sl with
  | LSnil =>
      exact ⟨0, .lstail_O _, by simp [switch_table]⟩
  | LScons key s rest =>
      cases key with
      | none =>
          exact ⟨0, .lstail_O _, by simp [switch_table]⟩
      | some key =>
          obtain ⟨n, htail, hdfl⟩ := switch_table_default rest base.succ
          refine ⟨n.succ, .lstail_S htail, ?_⟩
          simp only [switch_table, Csharpminor.select_switch_default]
          simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using hdfl
termination_by sizeOf sl

theorem switch_table_case (i : Int) (sl : Csharpminor.lbl_stmt) (base dfl : Nat) :
    match Csharpminor.select_switch_case i sl with
    | none =>
        Switch.switch_target i dfl (Prod.fst (switch_table sl base)) = dfl
    | some sl' =>
        ∃ n,
           lbl_stmt_tail sl n sl'
        ∧ Switch.switch_target i dfl (Prod.fst (switch_table sl base)) = n + base := by
  cases sl with
  | LSnil => simp [Csharpminor.select_switch_case, switch_table, Switch.switch_target]
  | LScons key s rest =>
      cases htable : switch_table rest base.succ with
      | mk tbl dfl' =>
        cases key with
        | none =>
            have hr := switch_table_case i rest base.succ dfl
            rw [htable] at hr
            cases hs : Csharpminor.select_switch_case i rest with
            | none =>
                rw [hs] at hr
                simpa [Csharpminor.select_switch_case, switch_table, htable, hs] using hr
            | some sl' =>
                rw [hs] at hr
                obtain ⟨n, htail, heq⟩ := hr
                simp only [Csharpminor.select_switch_case, hs, switch_table, htable]
                refine ⟨n.succ, lbl_stmt_tail.lstail_S htail, ?_⟩
                exact heq.trans (by omega)
        | some key =>
            by_cases heq : key = i
            · subst key
              simp only [Csharpminor.select_switch_case, beq_self_eq_true, ↓reduceIte,
                switch_table, htable, Switch.switch_target]
              exact ⟨0, lbl_stmt_tail.lstail_O _, by simp⟩
            · have hieq : i ≠ key := by exact fun h => heq h.symm
              have hr := switch_table_case i rest base.succ dfl
              rw [htable] at hr
              cases hs : Csharpminor.select_switch_case i rest with
              | none =>
                  rw [hs] at hr
                  simpa [Csharpminor.select_switch_case, heq, hieq, switch_table,
                    htable, Switch.switch_target, hs] using hr
              | some sl' =>
                  rw [hs] at hr
                  obtain ⟨n, htail, htarget⟩ := hr
                  simp only [Csharpminor.select_switch_case, beq_iff_eq, heq,
                    ↓reduceIte, hs, switch_table, htable, Switch.switch_target, hieq]
                  refine ⟨n.succ, lbl_stmt_tail.lstail_S htail, ?_⟩
                  exact htarget.trans (by omega)
termination_by sizeOf sl

theorem switch_table_select :
    ∀ (i : Int) (sl : Csharpminor.lbl_stmt),
    lbl_stmt_tail sl
                  (Switch.switch_target i (Prod.snd (switch_table sl 0)) (Prod.fst (switch_table sl 0)))
                  (Csharpminor.select_switch i sl) := by
  intro i sl
  unfold Csharpminor.select_switch
  have hc := switch_table_case i sl 0 (switch_table sl 0).2
  cases hs : Csharpminor.select_switch_case i sl with
  | some sl' =>
      rw [hs] at hc
      obtain ⟨n, htail, heq⟩ := hc
      simp only [Option.getD_some]
      simpa using heq ▸ htail
  | none =>
      rw [hs] at hc
      simp only [Option.getD_none]
      obtain ⟨n, htail, heq⟩ := switch_table_default sl 0
      rw [hc, heq]
      simpa using htail

/-! ## Continuations generated while lowering a switch -/

inductive transl_lblstmt_cont (cenv : compilenv) (xenv : exit_env) :
    Csharpminor.lbl_stmt → Cminor.cont → Cminor.cont → Prop where
  | tlsc_default (k) :
      transl_lblstmt_cont cenv xenv Csharpminor.LSnil k (.Kblock (.Kseq .Sskip k))
  | tlsc_case {i s ls k ts k'} :
      transl_stmt cenv (switch_env (Csharpminor.LScons i s ls) xenv) s = .OK ts →
      transl_lblstmt_cont cenv xenv ls k k' →
      transl_lblstmt_cont cenv xenv (Csharpminor.LScons i s ls) k (.Kblock (.Kseq ts k'))

-- Lean: existence of the generated continuation (Rocq builds it inside `switch_descent`).
private theorem translLblstmtContExists (cenv : compilenv) (xenv : exit_env)
    (k : Cminor.cont) (ls : Csharpminor.lbl_stmt) (body ts : Cminor.stmt)
    (htr : transl_lblstmt cenv (switch_env ls xenv) ls body = .OK ts) :
    ∃ k', transl_lblstmt_cont cenv xenv ls k k' := by
  cases ls with
  | LSnil => exact ⟨_, .tlsc_default k⟩
  | LScons i s rest =>
      simp only [switch_env, transl_lblstmt] at htr
      cases hs : transl_stmt cenv (false :: switch_env rest xenv) s with
      | Error msg =>
          rw [hs] at htr
          change (Errors.res.Error msg : Errors.res Cminor.stmt) = .OK ts at htr
          contradiction
      | OK tstmt =>
          rw [hs] at htr
          obtain ⟨k', hk'⟩ := translLblstmtContExists cenv xenv k rest
            (.Sseq (.Sblock body) tstmt) ts htr
          exact ⟨_, .tlsc_case hs hk'⟩
termination_by sizeOf ls

-- Lean: the proof of `switch_descent`, by well-founded recursion on `ls` (`lbl_stmt` is mutually
-- inductive with `stmt`, so `induction` is not available).
private theorem switch_descent_gen {S : ExtSpec} (cenv : compilenv) (xenv : exit_env) (k : Cminor.cont)
    (ls : Csharpminor.lbl_stmt) (body ts : Cminor.stmt)
    (htr : transl_lblstmt cenv (switch_env ls xenv) ls body = .OK ts) :
    ∃ k', transl_lblstmt_cont cenv xenv ls k k' ∧
      ∀ f sp e m,
        Smallstep.plus (Cminor.step S) tge
          (.State f ts k sp e m) Events.E0 (.State f body k' sp e m) := by
  cases ls with
  | LSnil =>
      simp only [switch_env, transl_lblstmt] at htr
      cases htr
      refine ⟨.Kblock (.Kseq .Sskip k), .tlsc_default k, ?_⟩
      intro f sp e m
      exact Smallstep.plus_two _ _ _ _ _ _ _
        (Cminor.step.step_seq (S := S) («ge» := tge) f _ _ _ sp e m)
        (Cminor.step.step_block (S := S) («ge» := tge) f _ _ sp e m) rfl
  | LScons i s rest =>
      simp only [switch_env, transl_lblstmt] at htr
      cases hs : transl_stmt cenv (false :: switch_env rest xenv) s with
      | Error msg =>
          rw [hs] at htr
          change (Errors.res.Error msg : Errors.res Cminor.stmt) = .OK ts at htr
          contradiction
      | OK tsCase =>
          rw [hs] at htr
          obtain ⟨k', hk', hsteps⟩ :=
            switch_descent_gen cenv xenv k rest (.Sseq (.Sblock body) tsCase) ts htr
          refine ⟨.Kblock (.Kseq tsCase k'), ?_, ?_⟩
          · exact .tlsc_case hs hk'
          · intro f sp e m
            exact Smallstep.plus_star_trans _ _ _ _ _ _ _ (hsteps f sp e m)
              (Smallstep.star_two _ _ _ _ _ _ _
                (Cminor.step.step_seq (S := S) («ge» := tge) f _ _ _ sp e m)
                (Cminor.step.step_block (S := S) («ge» := tge) f _ _ sp e m) rfl) rfl
termination_by sizeOf ls

theorem switch_descent :
    ∀ cenv xenv k ls body s,
    transl_lblstmt cenv (switch_env ls xenv) ls body = .OK s →
    ∃ k',
    transl_lblstmt_cont cenv xenv ls k k'
    ∧ (∀ f sp e m,
        Smallstep.plus (Cminor.step S) tge (.State f s k sp e m) Events.E0 (.State f body k' sp e m)) := by
  intro cenv xenv k ls body s h
  exact switch_descent_gen cenv xenv k ls body s h

theorem switch_ascent :
    ∀ f sp e m cenv xenv ls n ls',
    lbl_stmt_tail ls n ls' →
    ∀ k k1,
    transl_lblstmt_cont cenv xenv ls k k1 →
    ∃ k2,
    Smallstep.star (Cminor.step S) tge (.State f (.Sexit n) k1 sp e m)
               Events.E0 (.State f (.Sexit 0) k2 sp e m)
    ∧ transl_lblstmt_cont cenv xenv ls' k k2 := by
  intro f sp e m cenv xenv ls n ls' htail k k1 hcont
  revert k1
  induction htail with
  | lstail_O =>
      intro k1 hcont
      exact ⟨k1, Smallstep.star_refl _, hcont⟩
  | @lstail_S c s rest n sl' htail ih =>
      intro k1 hcont
      cases hcont with
      | tlsc_case hstmt hrest =>
          obtain ⟨k2, hsteps, hk2⟩ := ih _ hrest
          refine ⟨k2, ?_, hk2⟩
          exact Smallstep.star_left _ _ _ _ _ _ _
            (Cminor.step.step_exit_block_S (S := S) («ge» := tge) f n _ sp e m)
            (Smallstep.star_left _ _ _ _ _ _ _
              (Cminor.step.step_exit_seq (S := S) («ge» := tge) f n _ _ sp e m)
              hsteps rfl) rfl

theorem switch_match_cont :
    ∀ cenv xenv k cs tk ls tk',
    match_cont k tk cenv xenv cs →
    transl_lblstmt_cont cenv xenv ls tk tk' →
    match_cont (Csharpminor.Kseq (Csharpminor.seq_of_lbl_stmt ls) k) tk' cenv
      (false :: switch_env ls xenv) cs := by
  intro cenv xenv k cs tk ls tk' hmatch hgenerated
  induction hgenerated with
  | tlsc_default =>
      exact .match_Kblock2 (.match_Kseq (by rfl) hmatch)
  | @tlsc_case i s rest k ts k' hstmt hrest ih =>
      exact .match_Kblock2 (.match_Kseq2 hstmt (ih hmatch))

theorem switch_match_states :
    ∀ fn k e le m tfn ts tk sp te tm cenv xenv f lo hi cs sz ls body tk' (TRF : transl_funbody cenv sz fn = .OK tfn) (TR : transl_lblstmt cenv (switch_env ls xenv) ls body = .OK ts) (MINJ : Mem.inject f m tm) (MCS : match_callstack prog f m tm
               (Frame cenv tfn e le te sp lo hi :: cs)
               (Mem.nextblock m) (Mem.nextblock tm)) (MK : match_cont k tk cenv xenv cs) (TK : transl_lblstmt_cont cenv xenv ls tk tk'),
    ∃ S',
    Smallstep.plus (Cminor.step S) tge (.State tfn (.Sexit 0) tk' (.Vptr sp Ptrofs.zero) te tm) Events.E0 S'
    ∧ match_states prog (Csharpminor.state.State fn (Csharpminor.seq_of_lbl_stmt ls) k e le m) S' := by
  intro fn k e le m tfn ts tk sp te tm cenv xenv f lo hi cs sz ls body tk' TRF TR MINJ MCS MK TK
  cases TK with
  | tlsc_default =>
      refine ⟨.State tfn .Sskip tk (.Vptr sp Ptrofs.zero) te tm, ?_, ?_⟩
      · exact Smallstep.plus_two _ _ _ _ _ _ _
          (Cminor.step.step_exit_block_0 (S := S) («ge» := tge) tfn _ _ te tm)
          (Cminor.step.step_skip_seq (S := S) («ge» := tge) tfn _ _ _ te tm) rfl
      · exact .match_state TRF (by rfl) MINJ MCS MK
  | @tlsc_case i s rest tk tsCase tk' hstmt hrest =>
      refine ⟨.State tfn tsCase tk' (.Vptr sp Ptrofs.zero) te tm, ?_, ?_⟩
      · exact Smallstep.plus_two _ _ _ _ _ _ _
          (Cminor.step.step_exit_block_0 (S := S) («ge» := tge) tfn _ _ te tm)
          (Cminor.step.step_skip_seq (S := S) («ge» := tge) tfn _ _ _ te tm) rfl
      · exact .match_state_seq TRF hstmt MINJ MCS (switch_match_cont _ _ _ _ _ _ _ MK hrest)

theorem transl_lblstmt_suffix :
    ∀ cenv xenv ls n ls',
    lbl_stmt_tail ls n ls' →
    ∀ body ts, transl_lblstmt cenv (switch_env ls xenv) ls body = .OK ts →
    ∃ body', ∃ ts', transl_lblstmt cenv (switch_env ls' xenv) ls' body' = .OK ts' := by
  intro cenv xenv ls n ls' htail body ts htr
  induction htail generalizing body ts with
  | lstail_O => exact ⟨body, ts, htr⟩
  | @lstail_S c s rest n sl' htail ih =>
      simp only [switch_env, transl_lblstmt] at htr
      cases hs : transl_stmt cenv (false :: switch_env rest xenv) s with
      | Error msg =>
          rw [hs] at htr
          change (Errors.res.Error msg : Errors.res Cminor.stmt) = .OK ts at htr
          contradiction
      | OK tstmt =>
          rw [hs] at htr
          exact ih _ _ htr

/-! Commutation between `find_label` and compilation -/

section FIND_LABEL

theorem transl_lblstmt_find_label_context (lbl : Cminor.label)
    {cenv : compilenv} {xenv : exit_env} {ls : Csharpminor.lbl_stmt}
    {body ts : Cminor.stmt} {tk1 tk2 : Cminor.cont}
    {ts' : Cminor.stmt} {tk' : Cminor.cont}
    (htr : transl_lblstmt cenv (switch_env ls xenv) ls body = .OK ts)
    (hcont : transl_lblstmt_cont cenv xenv ls tk1 tk2)
    (hfind : Cminor.find_label lbl body tk2 = some (ts', tk')) :
    Cminor.find_label lbl ts tk1 = some (ts', tk') := by
  induction hcont generalizing body ts with
  | tlsc_default =>
      simp only [switch_env, transl_lblstmt] at htr
      cases htr
      simpa [Cminor.find_label, hfind]
  | @tlsc_case i s rest k tstmt k' hstmt hrest ih =>
      simp only [switch_env, transl_lblstmt] at htr
      cases hs : transl_stmt cenv (false :: switch_env rest xenv) s with
      | Error msg =>
          rw [hs] at htr
          change (Errors.res.Error msg : Errors.res Cminor.stmt) = .OK ts at htr
          contradiction
      | OK tstmt' =>
          rw [hs] at htr
          have heq : tstmt' = tstmt := by
            have := hstmt.symm.trans hs
            exact (Errors.res.OK.inj this).symm
          subst tstmt'
          apply ih htr
          simpa [Cminor.find_label, hfind]

private def FindLabelResult (cenv : compilenv) (cs : callstack) (lbl : Csharpminor.label)
    (s : Csharpminor.stmt) (k : Csharpminor.cont)
    (ts : Cminor.stmt) (tk : Cminor.cont) : Prop :=
  match Csharpminor.find_label lbl s k with
  | none => Cminor.find_label lbl ts tk = none
  | some (s', k') => ∃ ts' tk' xenv',
      Cminor.find_label lbl ts tk = some (ts', tk') ∧
      transl_stmt cenv xenv' s' = .OK ts' ∧ match_cont k' tk' cenv xenv' cs

private def FindLabelLsResult (cenv : compilenv) (cs : callstack) (lbl : Csharpminor.label)
    (ls : Csharpminor.lbl_stmt) (xenv : exit_env) (body : Cminor.stmt)
    (k : Csharpminor.cont) (ts : Cminor.stmt) (tk tk1 : Cminor.cont) : Prop :=
  match Csharpminor.find_label_ls lbl ls k with
  | none => Cminor.find_label lbl ts tk = none
  | some (s', k') => ∃ ts' tk' xenv',
      Cminor.find_label lbl ts tk = some (ts', tk') ∧
      transl_stmt cenv xenv' s' = .OK ts' ∧ match_cont k' tk' cenv xenv' cs

private theorem transl_find_label_mutual (cenv : compilenv) (cs : callstack)
    (lbl : Csharpminor.label) (s : Csharpminor.stmt) :
    ∀ {k xenv ts tk}, transl_stmt cenv xenv s = .OK ts →
      match_cont k tk cenv xenv cs → FindLabelResult cenv cs lbl s k ts tk := by
  induction s using Csharpminor.stmt.rec
    (motive_2 := fun ls => ∀ {xenv body k ts tk tk1},
      transl_lblstmt cenv (switch_env ls xenv) ls body = .OK ts →
      match_cont k tk cenv xenv cs → transl_lblstmt_cont cenv xenv ls tk tk1 →
      Cminor.find_label lbl body tk1 = none →
      FindLabelLsResult cenv cs lbl ls xenv body k ts tk tk1) with
  | Sskip =>
      intro k xenv ts tk htr hmatch
      simp [transl_stmt] at htr
      subst ts
      rfl
  | Sset id a =>
      intro k xenv ts tk htr hmatch
      simp only [transl_stmt] at htr
      cases ha : transl_expr cenv a with
      | Error msg => rw [ha] at htr; contradiction
      | OK ta => rw [ha] at htr; cases htr; rfl
  | Sstore chunk a1 a2 =>
      intro k xenv ts tk htr hmatch
      simp only [transl_stmt] at htr
      cases ha1 : transl_expr cenv a1 with
      | Error msg => rw [ha1] at htr; contradiction
      | OK ta1 =>
          rw [ha1] at htr
          cases ha2 : transl_expr cenv a2 with
          | Error msg => rw [ha2] at htr; contradiction
          | OK ta2 => rw [ha2] at htr; cases htr; rfl
  | Scall optid sg fn args =>
      intro k xenv ts tk htr hmatch
      simp only [transl_stmt] at htr
      cases hfn : transl_expr cenv fn with
      | Error msg => rw [hfn] at htr; contradiction
      | OK tfn =>
          rw [hfn] at htr
          cases hargs : transl_exprlist cenv args with
          | Error msg => rw [hargs] at htr; contradiction
          | OK targs => rw [hargs] at htr; cases htr; rfl
  | Sbuiltin optid ef args =>
      intro k xenv ts tk htr hmatch
      simp only [transl_stmt] at htr
      cases hargs : transl_exprlist cenv args with
      | Error msg => rw [hargs] at htr; contradiction
      | OK targs => rw [hargs] at htr; cases htr; rfl
  | Sexit n =>
      intro k xenv ts tk htr hmatch
      simp [transl_stmt] at htr
      subst ts
      rfl
  | Sreturn arg =>
      intro k xenv ts tk htr hmatch
      cases arg with
      | none => simp [transl_stmt] at htr; subst ts; rfl
      | some a =>
          simp only [transl_stmt] at htr
          cases ha : transl_expr cenv a with
          | Error msg => rw [ha] at htr; contradiction
          | OK ta => rw [ha] at htr; cases htr; rfl
  | Sgoto label =>
      intro k xenv ts tk htr hmatch
      simp [transl_stmt] at htr
      subst ts
      rfl
  | Sseq s1 s2 ih1 ih2 =>
      intro k xenv ts tk htr hmatch
      simp only [transl_stmt] at htr
      cases h1 : transl_stmt cenv xenv s1 with
      | Error msg => rw [h1] at htr; contradiction
      | OK ts1 =>
          rw [h1] at htr
          cases h2 : transl_stmt cenv xenv s2 with
          | Error msg => rw [h2] at htr; contradiction
          | OK ts2 =>
              rw [h2] at htr
              cases htr
              unfold FindLabelResult
              simp only [Csharpminor.find_label, Cminor.find_label]
              have hx := ih1 h1 (.match_Kseq h2 hmatch)
              unfold FindLabelResult at hx
              cases hf : Csharpminor.find_label lbl s1 (.Kseq s2 k) with
              | some sk =>
                  rw [hf] at hx
                  obtain ⟨ts', tk', xenv', ht, htr', hm⟩ := hx
                  simp only [hf, ht]
                  exact ⟨ts', tk', xenv', rfl, htr', hm⟩
              | none =>
                  rw [hf] at hx
                  simp only [hf, hx]
                  exact ih2 h2 hmatch
  | Sifthenelse a s1 s2 ih1 ih2 =>
      intro k xenv ts tk htr hmatch
      simp only [transl_stmt] at htr
      cases ha : transl_expr cenv a with
      | Error msg => rw [ha] at htr; contradiction
      | OK ta =>
          rw [ha] at htr
          cases h1 : transl_stmt cenv xenv s1 with
          | Error msg => rw [h1] at htr; contradiction
          | OK ts1 =>
              rw [h1] at htr
              cases h2 : transl_stmt cenv xenv s2 with
              | Error msg => rw [h2] at htr; contradiction
              | OK ts2 =>
                  rw [h2] at htr
                  cases htr
                  unfold FindLabelResult
                  simp only [Csharpminor.find_label, Cminor.find_label]
                  have hx := ih1 h1 hmatch
                  unfold FindLabelResult at hx
                  cases hf : Csharpminor.find_label lbl s1 k with
                  | some sk =>
                      rw [hf] at hx
                      obtain ⟨ts', tk', xenv', ht, htr', hm⟩ := hx
                      simp only [hf, ht]
                      exact ⟨ts', tk', xenv', rfl, htr', hm⟩
                  | none =>
                      rw [hf] at hx
                      simp only [hf, hx]
                      exact ih2 h2 hmatch
  | Sloop body ih =>
      intro k xenv ts tk htr hmatch
      simp only [transl_stmt] at htr
      cases hb : transl_stmt cenv xenv body with
      | Error msg => rw [hb] at htr; contradiction
      | OK tbody =>
          rw [hb] at htr
          cases htr
          exact ih
            (k := .Kseq (.Sloop body) k) (xenv := xenv) (ts := tbody)
            (tk := .Kseq (.Sloop tbody) tk) hb
            (.match_Kseq (by
              simp only [transl_stmt]
              change Errors.bind (transl_stmt cenv xenv body)
                (fun t => .OK (Sloop t)) =
                  .OK (Sloop tbody)
              rw [hb]
              rfl) hmatch)
  | Sblock body ih =>
      intro k xenv ts tk htr hmatch
      simp only [transl_stmt] at htr
      cases hb : transl_stmt cenv (true :: xenv) body with
      | Error msg => rw [hb] at htr; contradiction
      | OK tbody =>
          rw [hb] at htr
          cases htr
          exact ih (k := .Kblock k) (xenv := true :: xenv) (ts := tbody)
            (tk := .Kblock tk) hb (.match_Kblock hmatch)
  | Sswitch isLong a cases ih =>
      intro k xenv ts tk htr hmatch
      simp only [transl_stmt] at htr
      cases ha : transl_expr cenv a with
      | Error msg => rw [ha] at htr; contradiction
      | OK ta =>
          rw [ha] at htr
          let tblDfl := switch_table cases 0
          obtain ⟨tk1, hgenerated⟩ := translLblstmtContExists cenv xenv tk cases
            (.Sswitch isLong ta tblDfl.1 tblDfl.2) ts htr
          exact ih htr hmatch hgenerated (by rfl)
  | Slabel label body ih =>
      intro k xenv ts tk htr hmatch
      simp only [transl_stmt] at htr
      cases hb : transl_stmt cenv xenv body with
      | Error msg => rw [hb] at htr; contradiction
      | OK tbody =>
          rw [hb] at htr
          cases htr
          unfold FindLabelResult
          simp only [Csharpminor.find_label, Cminor.find_label]
          by_cases heq : lbl = label
          · simp only [beq_iff_eq, heq, ↓reduceIte]
            exact ⟨tbody, tk, xenv, rfl, hb, hmatch⟩
          · simp only [beq_iff_eq, heq, ↓reduceIte]
            exact ih (k := k) (xenv := xenv) (ts := tbody) (tk := tk) hb hmatch
  | LSnil =>
      rename_i xenv body k ts tk tk1 htr hmatch hgenerated hfind
      cases hgenerated
      simp only [switch_env, transl_lblstmt] at htr
      cases htr
      unfold FindLabelLsResult
      simp [Csharpminor.find_label_ls, Cminor.find_label, hfind]
  | LScons key body rest ihBody ihRest =>
      rename_i xenv targetBody k ts tk tk1 htr hmatch hgenerated hfind
      cases hgenerated with
      | @tlsc_case _ _ _ _ tstmt krest hstmt hrest =>
          simp only [switch_env, transl_lblstmt] at htr
          cases ht : transl_stmt cenv (false :: switch_env rest xenv) body with
          | Error msg =>
              rw [ht] at htr
              change (Errors.res.Error msg : Errors.res Cminor.stmt) = .OK ts at htr
              contradiction
          | OK tstmt' =>
              rw [ht] at htr
              have heq : tstmt' = tstmt := by
                exact (Errors.res.OK.inj (hstmt.symm.trans ht)).symm
              subst tstmt'
              unfold FindLabelLsResult
              simp only [Csharpminor.find_label_ls]
              have hx := ihBody
                (k := .Kseq (Csharpminor.seq_of_lbl_stmt rest) k)
                (xenv := false :: switch_env rest xenv) (ts := tstmt)
                (tk := krest) ht (switch_match_cont _ _ _ _ _ _ _ hmatch hrest)
              unfold FindLabelResult at hx
              cases hf : Csharpminor.find_label lbl body
                  (.Kseq (Csharpminor.seq_of_lbl_stmt rest) k) with
              | some sk =>
                  rw [hf] at hx
                  obtain ⟨ts', tk', xenv', htfind, htr', hm⟩ := hx
                  refine ⟨ts', tk', xenv', ?_, htr', hm⟩
                  apply transl_lblstmt_find_label_context lbl htr hrest
                  simpa [Cminor.find_label, hfind, htfind]
              | none =>
                  rw [hf] at hx
                  exact ihRest htr hmatch hrest
                    (by simpa [Cminor.find_label, hfind, hx])

theorem transl_find_label (lbl : Csharpminor.label) (cenv : compilenv) (cs : callstack) :
    ∀ s k xenv ts tk,
    transl_stmt cenv xenv s = .OK ts →
    match_cont k tk cenv xenv cs →
    match Csharpminor.find_label lbl s k with
    | none => Cminor.find_label lbl ts tk = none
    | some (s', k') =>
        ∃ ts' tk' xenv',
          Cminor.find_label lbl ts tk = some (ts', tk')
        ∧ transl_stmt cenv xenv' s' = .OK ts'
        ∧ match_cont k' tk' cenv xenv' cs := by
  intro s k xenv ts tk htr hmatch
  exact transl_find_label_mutual cenv cs lbl s htr hmatch

theorem transl_lblstmt_find_label (lbl : Csharpminor.label) (cenv : compilenv) (cs : callstack) :
    ∀ ls xenv body k ts tk tk1,
    transl_lblstmt cenv (switch_env ls xenv) ls body = .OK ts →
    match_cont k tk cenv xenv cs →
    transl_lblstmt_cont cenv xenv ls tk tk1 →
    Cminor.find_label lbl body tk1 = none →
    match Csharpminor.find_label_ls lbl ls k with
    | none => Cminor.find_label lbl ts tk = none
    | some (s', k') =>
        ∃ ts' tk' xenv',
          Cminor.find_label lbl ts tk = some (ts', tk')
        ∧ transl_stmt cenv xenv' s' = .OK ts'
        ∧ match_cont k' tk' cenv xenv' cs := by
  intro ls
  show ∀ {xenv body k ts tk tk1},
      transl_lblstmt cenv (switch_env ls xenv) ls body = .OK ts →
      match_cont k tk cenv xenv cs → transl_lblstmt_cont cenv xenv ls tk tk1 →
      Cminor.find_label lbl body tk1 = none →
      FindLabelLsResult cenv cs lbl ls xenv body k ts tk tk1
  induction ls using Csharpminor.lbl_stmt.rec
    (motive_1 := fun _ => True) with
  | LSnil =>
      intro xenv body k ts tk tk1 htr hmatch hgenerated hfind
      cases hgenerated
      simp only [switch_env, transl_lblstmt] at htr
      cases htr
      unfold FindLabelLsResult
      simp [Csharpminor.find_label_ls, Cminor.find_label, hfind]
  | LScons key body rest _ ihRest =>
      intro xenv targetBody k ts tk tk1 htr hmatch hgenerated hfind
      cases hgenerated with
      | @tlsc_case _ _ _ _ tstmt krest hstmt hrest =>
          simp only [switch_env, transl_lblstmt] at htr
          cases ht : transl_stmt cenv (false :: switch_env rest xenv) body with
          | Error msg =>
              rw [ht] at htr
              change (Errors.res.Error msg : Errors.res Cminor.stmt) = .OK ts at htr
              contradiction
          | OK tstmt' =>
              rw [ht] at htr
              have heq : tstmt' = tstmt := by
                exact (Errors.res.OK.inj (hstmt.symm.trans ht)).symm
              subst tstmt'
              unfold FindLabelLsResult
              simp only [Csharpminor.find_label_ls]
              have hx := transl_find_label_mutual cenv cs lbl body
                (k := .Kseq (Csharpminor.seq_of_lbl_stmt rest) k)
                (xenv := false :: switch_env rest xenv) (ts := tstmt)
                (tk := krest) ht (switch_match_cont _ _ _ _ _ _ _ hmatch hrest)
              unfold FindLabelResult at hx
              cases hf : Csharpminor.find_label lbl body
                  (.Kseq (Csharpminor.seq_of_lbl_stmt rest) k) with
              | some sk =>
                  rw [hf] at hx
                  obtain ⟨ts', tk', xenv', htfind, htr', hm⟩ := hx
                  refine ⟨ts', tk', xenv', ?_, htr', hm⟩
                  apply transl_lblstmt_find_label_context lbl htr hrest
                  simpa [Cminor.find_label, hfind, htfind]
              | none =>
                  rw [hf] at hx
                  exact ihRest htr hmatch hrest
                    (by simpa [Cminor.find_label, hfind, hx])
  | _ => trivial

end FIND_LABEL

theorem transl_find_label_body (cenv : compilenv) (xenv : exit_env) (size : Int)
    (f : Csharpminor.function) (tf : Cminor.function)
    (k : Csharpminor.cont) (tk : Cminor.cont) (cs : callstack)
    (lbl : Csharpminor.label) (s' : Csharpminor.stmt) (k' : Csharpminor.cont)
    (hfun : transl_funbody cenv size f = .OK tf)
    (hmatch : match_cont k tk cenv xenv cs)
    (hfind : Csharpminor.find_label lbl f.fn_body (Csharpminor.call_cont k) =
      some (s', k')) :
    ∃ ts' tk' xenv',
      Cminor.find_label lbl tf.fn_body (Cminor.call_cont tk) = some (ts', tk') ∧
      transl_stmt cenv xenv' s' = .OK ts' ∧ match_cont k' tk' cenv xenv' cs := by
  simp only [transl_funbody] at hfun
  cases hb : transl_stmt cenv [] f.fn_body with
  | Error msg =>
      rw [hb] at hfun
      change (Errors.res.Error msg : Errors.res Cminor.function) = .OK tf at hfun
      contradiction
  | OK tbody =>
      rw [hb] at hfun
      cases hfun
      have hresult := transl_find_label_mutual cenv cs lbl f.fn_body hb (match_call_cont _ _ _ _ _ hmatch)
      unfold FindLabelResult at hresult
      rw [hfind] at hresult
      exact hresult

/-! The simulation diagram. -/

def seq_left_depth : Csharpminor.stmt → Nat
  | .Sseq left _ => (seq_left_depth left).succ
  | _ => 0

def measure : Csharpminor.state → Nat
  | .State _ statement _ _ _ _ => seq_left_depth statement
  | _ => 0

-- Lean: the conclusion of `transl_step_correct` (the per-rule lemmas below conclude it).
variable (prog) in
private def StepSimulationResult (S : ExtSpec)
    (stge : Cminor.genv) (source : Csharpminor.state) (trace : Events.trace)
    (source' : Csharpminor.state) (target : Cminor.state) : Prop :=
  (∃ target', Smallstep.plus (Cminor.step S) stge target trace target' ∧
      match_states prog source' target') ∨
  (measure source' < measure source ∧ trace = [] ∧ match_states prog source' target)

private theorem skipSeqCont {S : ExtSpec} {fn : Csharpminor.function} {s : Csharpminor.stmt}
    {k : Csharpminor.cont} {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem.mem}
    {tfn : Cminor.function} {tk : Cminor.cont} {sp : block} {te : Cminor.env} {tm : Mem.mem}
    {cenv : compilenv} {xenv : exit_env} {f : meminj} {lo hi : block}
    {cs : callstack} {sz : Int}
    (hfun : transl_funbody cenv sz fn = .OK tfn)
    (hinj : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm
      (Frame cenv tfn e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    (hcont : match_cont (.Kseq s k) tk cenv xenv cs) :
    ∃ target', Smallstep.plus (Cminor.step S) tge
        (.State tfn .Sskip tk (.Vptr sp Ptrofs.zero) te tm) [] target' ∧
      match_states prog (.State fn s k e le m) target' := by
  generalize hsource : Csharpminor.cont.Kseq s k = sourceCont at hcont
  induction hcont with
  | match_Kseq hstmt htail =>
      cases hsource
      exact ⟨_, Smallstep.plus_one _ _ _ _ (.step_skip_seq _ _ _ _ _ _),
        .match_state hfun hstmt hinj hstack htail⟩
  | match_Kseq2 hstmt htail =>
      cases hsource
      exact ⟨_, Smallstep.plus_one _ _ _ _ (.step_skip_seq _ _ _ _ _ _),
        .match_state_seq hfun hstmt hinj hstack htail⟩
  | match_Kblock2 hinner ih =>
      obtain ⟨target', hsteps, hmatch⟩ :=
        ih (hfun := hfun) hstack hsource
      exact ⟨target', Smallstep.plus_left (Cminor.step.step_skip_block _ _ _ _ _) (Smallstep.plus_star _ _ _ _ hsteps) rfl, hmatch⟩
  | match_Kstop => simp at hsource
  | match_Kblock => simp at hsource
  | match_Kcall => simp at hsource

private theorem translStepSkipSeq {S : ExtSpec} {fn : Csharpminor.function} {s : Csharpminor.stmt}
    {k : Csharpminor.cont} {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem.mem}
    {target : Cminor.state}
    (hmatch : match_states prog (.State fn .Sskip (.Kseq s k) e le m) target) :
    StepSimulationResult prog S tge (.State fn .Sskip (.Kseq s k) e le m) []
      (.State fn s k e le m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt, Errors.res.OK.injEq] at hstmt
      subst_vars
      exact Or.inl (skipSeqCont hfun hinj hstack hcont)

private theorem skipBlockCont {S : ExtSpec} {fn : Csharpminor.function} {k : Csharpminor.cont}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem.mem}
    {tfn : Cminor.function} {tk : Cminor.cont} {sp : block} {te : Cminor.env} {tm : Mem.mem}
    {cenv : compilenv} {xenv : exit_env} {f : meminj} {lo hi : block}
    {cs : callstack} {sz : Int}
    (hfun : transl_funbody cenv sz fn = .OK tfn)
    (hinj : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm
      (Frame cenv tfn e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    (hcont : match_cont (.Kblock k) tk cenv xenv cs) :
    ∃ target', Smallstep.plus (Cminor.step S) tge
        (.State tfn .Sskip tk (.Vptr sp Ptrofs.zero) te tm) [] target' ∧
      match_states prog (.State fn .Sskip k e le m) target' := by
  generalize hsource : Csharpminor.cont.Kblock k = sourceCont at hcont
  induction hcont with
  | match_Kblock hinner =>
      cases hsource
      exact ⟨_, Smallstep.plus_one _ _ _ _ (.step_skip_block _ _ _ _ _),
        .match_state hfun (by rfl) hinj hstack hinner⟩
  | match_Kblock2 hinner ih =>
      obtain ⟨target', hsteps, hmatch⟩ :=
        ih (hfun := hfun) hstack hsource
      exact ⟨target', Smallstep.plus_left (Cminor.step.step_skip_block _ _ _ _ _) (Smallstep.plus_star _ _ _ _ hsteps) rfl, hmatch⟩
  | match_Kstop => simp at hsource
  | match_Kseq => simp at hsource
  | match_Kseq2 => simp at hsource
  | match_Kcall => simp at hsource

private theorem translStepSkipBlock {S : ExtSpec} {fn : Csharpminor.function} {k : Csharpminor.cont}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem.mem} {target : Cminor.state}
    (hmatch : match_states prog (.State fn .Sskip (.Kblock k) e le m) target) :
    StepSimulationResult prog S tge (.State fn .Sskip (.Kblock k) e le m) []
      (.State fn .Sskip k e le m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt, Errors.res.OK.injEq] at hstmt
      subst_vars
      exact Or.inl (skipBlockCont hfun hinj hstack hcont)

private theorem translStepSkipCall {S : ExtSpec} {fn : Csharpminor.function}
    {k : Csharpminor.cont} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m m' : Mem.mem} {target : Cminor.state}
    (hcall : Csharpminor.is_call_cont k)
    (hfree : Mem.free_list m (Csharpminor.blocks_of_env e) = some m')
    (hmatch : match_states prog (.State fn .Sskip k e le m) target) :
    StepSimulationResult prog S tge (.State fn .Sskip k e le m) []
      (.Returnstate .Vundef k m') target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt, Errors.res.OK.injEq] at hstmt
      subst_vars
      obtain ⟨tk', hsteps, htcall, hcont'⟩ :=
        match_is_call_cont (tprog := tprog) S _ _ _ _ _ _ _ _ _ hcont hcall
      obtain ⟨tm', htfree, hstack', hinj'⟩ :=
        match_callstack_freelist _ _ _ _ _ _ _ _ _ _ _ _ _ hinj hfree hstack
      refine Or.inl ⟨_, Smallstep.star_plus_trans _ _ _ _ _ _ _ hsteps
        (Smallstep.plus_one _ _ _ _ (Cminor.step.step_skip_call
          (S := S) («ge» := tge) _ _ _ _ _ _ htcall htfree)) rfl, ?_⟩
      exact .match_returnstate hinj' hstack' hcont' (.val_inject_undef _)

private theorem permStorev {chunk : AST.memory_chunk} {m m' : Mem.mem}
    {addr value : val} (hstore : Mem.storev chunk m addr value = some m')
    {b : block} {ofs : Int} {kind : Memtype.perm_kind} {permission : Memtype.permission} :
    Mem.perm m' b ofs kind permission ↔ Mem.perm m b ofs kind permission := by
  cases addr with
  | Vptr source offset =>
      exact ⟨Mem.perm_store_2 hstore _ _ _ _, Mem.perm_store_1 hstore _ _ _ _⟩
  | Vundef | Vint | Vlong | Vfloat | Vsingle => simp [Mem.storev] at hstore

private theorem translStepSet {S : ExtSpec} (hsymbols : ∀ id, Genv.find_symbol tge id = Genv.find_symbol ge id)
    {fn : Csharpminor.function} {id : AST.ident} {expr : Csharpminor.expr}
    {k : Csharpminor.cont} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m : Mem.mem} {value : val} {target : Cminor.state}
    (heval : Csharpminor.eval_expr ge e le m expr value)
    (hmatch : match_states prog (.State fn (.Sset id expr) k e le m) target) :
    StepSimulationResult prog S tge (.State fn (.Sset id expr) k e le m) []
      (.State fn .Sskip k e (le.set id value) m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt] at hstmt
      cases htrans : transl_expr _ expr with
      | Error message => rw [htrans] at hstmt; contradiction
      | OK texpr =>
          rw [htrans] at hstmt
          simp only [bind, Errors.bind, pure, Errors.res.OK.injEq] at hstmt
          subst_vars
          obtain ⟨tvalue, hteval, hvalue⟩ := transl_expr_correct_gen
            hsymbols hinj hstack heval htrans
          refine Or.inl ⟨_, Smallstep.plus_one _ _ _ _ (Cminor.step.step_assign
            (S := S) («ge» := tge) _ _ _ _ _ _ _ _ hteval), ?_⟩
          exact .match_state hfun (by rfl) hinj
            (match_callstack_set_temp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hvalue hstack) hcont

private theorem translStepStore {S : ExtSpec} (hsymbols : ∀ id, Genv.find_symbol tge id = Genv.find_symbol ge id)
    {fn : Csharpminor.function} {chunk : AST.memory_chunk}
    {addr value : Csharpminor.expr} {k : Csharpminor.cont}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m m' : Mem.mem}
    {vaddr stored : val} {target : Cminor.state}
    (hevalAddr : Csharpminor.eval_expr ge e le m addr vaddr)
    (hevalValue : Csharpminor.eval_expr ge e le m value stored)
    (hstore : Mem.storev chunk m vaddr stored = some m')
    (hmatch : match_states prog (.State fn (.Sstore chunk addr value) k e le m) target) :
    StepSimulationResult prog S tge (.State fn (.Sstore chunk addr value) k e le m) []
      (.State fn .Sskip k e le m') target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt] at hstmt
      cases haddrTrans : transl_expr _ addr with
      | Error message => rw [haddrTrans] at hstmt; contradiction
      | OK taddr =>
          rw [haddrTrans] at hstmt
          cases hvalueTrans : transl_expr _ value with
          | Error message => rw [hvalueTrans] at hstmt; contradiction
          | OK tvalueExpr =>
              rw [hvalueTrans] at hstmt
              simp only [bind, Errors.bind, pure, Errors.res.OK.injEq] at hstmt
              subst_vars
              obtain ⟨tvaddr, htevalAddr, haddrInject⟩ := transl_expr_correct_gen
                hsymbols hinj hstack hevalAddr haddrTrans
              obtain ⟨tstored, htevalValue, hvalueInject⟩ := transl_expr_correct_gen
                hsymbols hinj hstack hevalValue hvalueTrans
              obtain ⟨tm', htstore, hinj'⟩ := Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _
                hinj hstore haddrInject hvalueInject
              have hstack' := match_callstack_invariant _ _ _ _ m' tm' _ _ _ hstack (inject_incr_refl _)
                (by
                  intro b ofs permission hbound hperm
                  rwa [permStorev hstore] at hperm)
                (by
                  intro b ofs hbound hperm
                  rwa [permStorev htstore])
                (by intro b hbound; rfl)
                (by intro b tb delta hmapped hbound; exact hmapped)
              rw [← nextblock_storev _ _ _ _ _ hstore, ← nextblock_storev _ _ _ _ _ htstore] at hstack'
              refine Or.inl ⟨_, Smallstep.plus_one _ _ _ _ (Cminor.step.step_store
                (S := S) («ge» := tge) _ _ _ _ _ _ _ _ _ _ _
                  htevalAddr htevalValue htstore), ?_⟩
              exact .match_state hfun (by rfl) hinj' hstack' hcont

private theorem translStepSeq {S : ExtSpec} {fn : Csharpminor.function} {first second : Csharpminor.stmt}
    {k : Csharpminor.cont} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m : Mem.mem} {target : Cminor.state}
    (hmatch : match_states prog (.State fn (.Sseq first second) k e le m) target) :
    StepSimulationResult prog S tge (.State fn (.Sseq first second) k e le m) []
      (.State fn first (.Kseq second k) e le m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt] at hstmt
      cases hfirst : transl_stmt _ _ first with
      | Error message => rw [hfirst] at hstmt; contradiction
      | OK tfirst =>
          rw [hfirst] at hstmt
          cases hsecond : transl_stmt _ _ second with
          | Error message => rw [hsecond] at hstmt; contradiction
          | OK tsecond =>
              rw [hsecond] at hstmt
              simp only [bind, Errors.bind, pure, Errors.res.OK.injEq] at hstmt
              subst_vars
              exact Or.inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_seq _ _ _ _ _ _ _),
                .match_state hfun hfirst hinj hstack (.match_Kseq hsecond hcont)⟩
  | match_state_seq hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      exact Or.inr ⟨by simp [measure, seq_left_depth], rfl,
        .match_state hfun hstmt hinj hstack hcont⟩

private theorem translStepIf {S : ExtSpec} (hsymbols : ∀ id, Genv.find_symbol tge id = Genv.find_symbol ge id)
    {fn : Csharpminor.function} {cond : Csharpminor.expr}
    {yes no : Csharpminor.stmt} {k : Csharpminor.cont}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem.mem}
    {value : val} {branch : Bool} {target : Cminor.state}
    (heval : Csharpminor.eval_expr ge e le m cond value)
    (hbool : Val.bool_of_val value branch)
    (hmatch : match_states prog (.State fn (.Sifthenelse cond yes no) k e le m) target) :
    StepSimulationResult prog S tge (.State fn (.Sifthenelse cond yes no) k e le m) []
      (.State fn (if branch then yes else no) k e le m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt] at hstmt
      cases hcond : transl_expr _ cond with
      | Error message => rw [hcond] at hstmt; contradiction
      | OK tcond =>
          rw [hcond] at hstmt
          cases hyes : transl_stmt _ _ yes with
          | Error message => rw [hyes] at hstmt; contradiction
          | OK tyes =>
              rw [hyes] at hstmt
              cases hno : transl_stmt _ _ no with
              | Error message => rw [hno] at hstmt; contradiction
              | OK tno =>
                  rw [hno] at hstmt
                  simp only [bind, Errors.bind, pure, Errors.res.OK.injEq] at hstmt
                  subst_vars
                  obtain ⟨tvalue, hteval, hvalue⟩ := transl_expr_correct_gen
                    hsymbols hinj hstack heval hcond
                  have htbool := bool_of_val_inject _ _ _ _ hbool hvalue
                  refine Or.inl ⟨_, Smallstep.plus_one _ _ _ _ (Cminor.step.step_ifthenelse
                    (S := S) («ge» := tge) _ _ _ _ _ _ _ _ _ _ hteval htbool), ?_⟩
                  cases branch
                  · exact .match_state hfun hno hinj hstack hcont
                  · exact .match_state hfun hyes hinj hstack hcont

private theorem translStepLoop {S : ExtSpec} {fn : Csharpminor.function} {body : Csharpminor.stmt}
    {k : Csharpminor.cont} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m : Mem.mem} {target : Cminor.state}
    (hmatch : match_states prog (.State fn (.Sloop body) k e le m) target) :
    StepSimulationResult prog S tge (.State fn (.Sloop body) k e le m) []
      (.State fn body (.Kseq (.Sloop body) k) e le m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt] at hstmt
      cases hbody : transl_stmt _ _ body with
      | Error message => rw [hbody] at hstmt; contradiction
      | OK tbody =>
          rw [hbody] at hstmt
          simp only [bind, Errors.bind, pure, Errors.res.OK.injEq] at hstmt
          subst_vars
          exact Or.inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_loop _ _ _ _ _ _),
            .match_state hfun hbody hinj hstack
              (.match_Kseq (by simp [transl_stmt, hbody, bind, Errors.bind, pure]) hcont)⟩

private theorem translStepBlock {S : ExtSpec} {fn : Csharpminor.function} {body : Csharpminor.stmt}
    {k : Csharpminor.cont} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m : Mem.mem} {target : Cminor.state}
    (hmatch : match_states prog (.State fn (.Sblock body) k e le m) target) :
    StepSimulationResult prog S tge (.State fn (.Sblock body) k e le m) []
      (.State fn body (.Kblock k) e le m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt] at hstmt
      cases hbody : transl_stmt _ (true :: _) body with
      | Error message => rw [hbody] at hstmt; contradiction
      | OK tbody =>
          rw [hbody] at hstmt
          simp only [bind, Errors.bind, pure, Errors.res.OK.injEq] at hstmt
          subst_vars
          exact Or.inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_block _ _ _ _ _ _),
            .match_state hfun hbody hinj hstack (.match_Kblock hcont)⟩

private theorem exitSeqCont {S : ExtSpec} {fn : Csharpminor.function} {n : Nat}
    {s : Csharpminor.stmt} {k : Csharpminor.cont} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem.mem} {tfn : Cminor.function}
    {tk : Cminor.cont} {sp : block} {te : Cminor.env} {tm : Mem.mem}
    {cenv : compilenv} {xenv : exit_env} {f : meminj} {lo hi : block}
    {cs : callstack} {sz : Int}
    (hfun : transl_funbody cenv sz fn = .OK tfn)
    (hinj : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm
      (Frame cenv tfn e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    (hcont : match_cont (.Kseq s k) tk cenv xenv cs) :
    ∃ target', Smallstep.plus (Cminor.step S) tge
        (.State tfn (.Sexit (shift_exit xenv n)) tk (.Vptr sp Ptrofs.zero) te tm)
        [] target' ∧ match_states prog (.State fn (.Sexit n) k e le m) target' := by
  generalize hsource : Csharpminor.cont.Kseq s k = sourceCont at hcont
  induction hcont with
  | match_Kseq hstmt htail =>
      cases hsource
      exact ⟨_, Smallstep.plus_one _ _ _ _ (.step_exit_seq _ _ _ _ _ _ _),
        .match_state hfun (by rfl) hinj hstack htail⟩
  | match_Kseq2 hstmt htail =>
      cases hsource
      obtain ⟨target', hsteps, hmatch⟩ :=
        exitSeqCont hfun hinj hstack htail
      exact ⟨target', Smallstep.plus_left (.step_exit_seq _ _ _ _ _ _ _) (Smallstep.plus_star _ _ _ _ hsteps) rfl, hmatch⟩
  | match_Kblock2 hinner ih =>
      obtain ⟨target', hsteps, hmatch⟩ := ih (hfun := hfun) hstack hsource
      exact ⟨target', Smallstep.plus_left (.step_exit_block_S _ _ _ _ _ _) (Smallstep.plus_star _ _ _ _ hsteps) rfl, hmatch⟩
  | match_Kstop => simp [Csharpminor.cont.noConfusion] at hsource
  | match_Kblock => simp [Csharpminor.cont.noConfusion] at hsource
  | match_Kcall => simp [Csharpminor.cont.noConfusion] at hsource

private theorem translStepExitSeq {S : ExtSpec} {fn : Csharpminor.function} {n : Nat}
    {s : Csharpminor.stmt} {k : Csharpminor.cont} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem.mem} {target : Cminor.state}
    (hmatch : match_states prog (.State fn (.Sexit n) (.Kseq s k) e le m) target) :
    StepSimulationResult prog S tge (.State fn (.Sexit n) (.Kseq s k) e le m) []
      (.State fn (.Sexit n) k e le m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt, Errors.res.OK.injEq] at hstmt
      subst_vars
      exact .inl (exitSeqCont hfun hinj hstack hcont)

private theorem exitBlockZeroCont {S : ExtSpec} {fn : Csharpminor.function} {k : Csharpminor.cont}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem.mem}
    {tfn : Cminor.function} {tk : Cminor.cont} {sp : block} {te : Cminor.env}
    {tm : Mem.mem} {cenv : compilenv} {xenv : exit_env} {f : meminj} {lo hi : block}
    {cs : callstack} {sz : Int}
    (hfun : transl_funbody cenv sz fn = .OK tfn)
    (hinj : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm
      (Frame cenv tfn e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    (hcont : match_cont (.Kblock k) tk cenv xenv cs) :
    ∃ target', Smallstep.plus (Cminor.step S) tge
        (.State tfn (.Sexit (shift_exit xenv 0)) tk (.Vptr sp Ptrofs.zero) te tm)
        [] target' ∧ match_states prog (.State fn .Sskip k e le m) target' := by
  generalize hsource : Csharpminor.cont.Kblock k = sourceCont at hcont
  induction hcont with
  | match_Kblock hinner =>
      cases hsource
      exact ⟨_, Smallstep.plus_one _ _ _ _ (.step_exit_block_0 _ _ _ _ _),
        .match_state hfun (by rfl) hinj hstack hinner⟩
  | match_Kblock2 hinner ih =>
      obtain ⟨target', hsteps, hmatch⟩ := ih (hfun := hfun) hstack hsource
      exact ⟨target', Smallstep.plus_left (.step_exit_block_S _ _ _ _ _ _) (Smallstep.plus_star _ _ _ _ hsteps) rfl, hmatch⟩
  | match_Kstop => simp [Csharpminor.cont.noConfusion] at hsource
  | match_Kseq => simp [Csharpminor.cont.noConfusion] at hsource
  | match_Kseq2 => simp [Csharpminor.cont.noConfusion] at hsource
  | match_Kcall => simp [Csharpminor.cont.noConfusion] at hsource

private theorem translStepExitBlockZero {S : ExtSpec} {fn : Csharpminor.function} {k : Csharpminor.cont}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem.mem} {target : Cminor.state}
    (hmatch : match_states prog (.State fn (.Sexit 0) (.Kblock k) e le m) target) :
    StepSimulationResult prog S tge (.State fn (.Sexit 0) (.Kblock k) e le m) []
      (.State fn .Sskip k e le m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt, Errors.res.OK.injEq] at hstmt
      subst_vars
      exact .inl (exitBlockZeroCont hfun hinj hstack hcont)

private theorem exitBlockSuccCont {S : ExtSpec} {fn : Csharpminor.function} {n : Nat}
    {k : Csharpminor.cont} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m : Mem.mem} {tfn : Cminor.function} {tk : Cminor.cont} {sp : block}
    {te : Cminor.env} {tm : Mem.mem} {cenv : compilenv} {xenv : exit_env}
    {f : meminj} {lo hi : block} {cs : callstack} {sz : Int}
    (hfun : transl_funbody cenv sz fn = .OK tfn)
    (hinj : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm
      (Frame cenv tfn e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    (hcont : match_cont (.Kblock k) tk cenv xenv cs) :
    ∃ target', Smallstep.plus (Cminor.step S) tge
        (.State tfn (.Sexit (shift_exit xenv n.succ)) tk (.Vptr sp Ptrofs.zero) te tm)
        [] target' ∧ match_states prog (.State fn (.Sexit n) k e le m) target' := by
  generalize hsource : Csharpminor.cont.Kblock k = sourceCont at hcont
  induction hcont with
  | match_Kblock hinner =>
      cases hsource
      exact ⟨_, Smallstep.plus_one _ _ _ _ (.step_exit_block_S _ _ _ _ _ _),
        .match_state hfun (by rfl) hinj hstack hinner⟩
  | match_Kblock2 hinner ih =>
      obtain ⟨target', hsteps, hmatch⟩ := ih (hfun := hfun) hstack hsource
      exact ⟨target', Smallstep.plus_left (.step_exit_block_S _ _ _ _ _ _) (Smallstep.plus_star _ _ _ _ hsteps) rfl, hmatch⟩
  | match_Kstop => simp [Csharpminor.cont.noConfusion] at hsource
  | match_Kseq => simp [Csharpminor.cont.noConfusion] at hsource
  | match_Kseq2 => simp [Csharpminor.cont.noConfusion] at hsource
  | match_Kcall => simp [Csharpminor.cont.noConfusion] at hsource

private theorem translStepExitBlockSucc {S : ExtSpec} {fn : Csharpminor.function} {n : Nat}
    {k : Csharpminor.cont} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m : Mem.mem} {target : Cminor.state}
    (hmatch : match_states prog (.State fn (.Sexit n.succ) (.Kblock k) e le m) target) :
    StepSimulationResult prog S tge (.State fn (.Sexit n.succ) (.Kblock k) e le m) []
      (.State fn (.Sexit n) k e le m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt, Errors.res.OK.injEq] at hstmt
      subst_vars
      exact .inl (exitBlockSuccCont hfun hinj hstack hcont)

include TRANSL in
private theorem translStepSwitch {S : ExtSpec} {fn : Csharpminor.function} {isLong : Bool} {a : Csharpminor.expr}
    {cases : Csharpminor.lbl_stmt} {k : Csharpminor.cont} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem.mem} {v : val} {n : Int}
    {target : Cminor.state}
    (heval : Csharpminor.eval_expr ge e le m a v)
    (harg : Switch.switch_argument isLong v n)
    (hmatch : match_states prog
      (.State fn (.Sswitch isLong a cases) k e le m) target) :
    StepSimulationResult prog S tge
      (.State fn (.Sswitch isLong a cases) k e le m) []
      (.State fn (Csharpminor.seq_of_lbl_stmt (Csharpminor.select_switch n cases))
        k e le m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt] at hstmt
      generalize htable : switch_table cases 0 = table at hstmt
      rcases table with ⟨table, default⟩
      cases hta : transl_expr _ a with
      | Error msg => rw [hta] at hstmt; contradiction
      | OK ta =>
          rw [hta] at hstmt
          obtain ⟨tv, hteval, hvinj⟩ := transl_expr_correct_gen
            (symbols_preserved TRANSL) hinj hstack heval hta
          have htarg : Switch.switch_argument isLong tv n := by
            cases harg <;> cases hvinj <;> constructor
          obtain ⟨tk1, hgenerated, hdown⟩ :=
            switch_descent (tprog := tprog) S _ _ _ _ _ _ hstmt
          have hselected := switch_table_select n cases
          rw [htable] at hselected
          obtain ⟨tk2, hup, hgenerated'⟩ :=
            switch_ascent (tprog := tprog) S _ _ _ _ _ _ _ _ _ hselected _ _ hgenerated
          obtain ⟨body', tbody', htail⟩ := transl_lblstmt_suffix _ _ _ _ _ hselected _ _ hstmt
          obtain ⟨target', hout, hmatch'⟩ :=
            switch_match_states (tprog := tprog) S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfun htail hinj hstack hcont hgenerated'
          refine .inl ⟨target', ?_, hmatch'⟩
          exact Smallstep.plus_trans _ _ _ _ _ _ _ (hdown _ _ _ _)
            (Smallstep.plus_trans _ _ _ _ _ _ _
              (Smallstep.plus_star_trans _ _ _ _ _ _ _
                (Smallstep.plus_one _ _ _ _
                  (Cminor.step.step_switch (S := S) («ge» := tge)
                    _ _ _ _ _ _ _ _ _ tv n hteval htarg)) hup rfl) hout rfl) rfl

private theorem match_cont.changeCenvOfIsCallCont
    {k : Csharpminor.cont} {tk : Cminor.cont} {cenv : compilenv}
    {cs : callstack} (h : match_cont k tk cenv [] cs)
    (hcall : Csharpminor.is_call_cont k) (cenv' : compilenv) :
    match_cont k tk cenv' [] cs := by
  generalize hx : ([] : exit_env) = xenv at h
  induction h with
  | match_Kstop => exact .match_Kstop
  | match_Kseq => simp [Csharpminor.is_call_cont] at hcall
  | match_Kseq2 => simp [Csharpminor.is_call_cont] at hcall
  | match_Kblock => simp [Csharpminor.is_call_cont] at hcall
  | match_Kblock2 => simp at hx
  | match_Kcall hbody htail => exact .match_Kcall hbody htail

private theorem translStepLabel {S : ExtSpec} {fn : Csharpminor.function} {label : Csharpminor.label}
    {body : Csharpminor.stmt} {k : Csharpminor.cont} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem.mem} {target : Cminor.state}
    (hmatch : match_states prog (.State fn (.Slabel label body) k e le m) target) :
    StepSimulationResult prog S tge (.State fn (.Slabel label body) k e le m) []
      (.State fn body k e le m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt] at hstmt
      cases hb : transl_stmt _ _ body with
      | Error msg => rw [hb] at hstmt; contradiction
      | OK tbody =>
          rw [hb] at hstmt
          cases hstmt
          exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_label _ _ _ _ _ _ _),
            .match_state hfun hb hinj hstack hcont⟩

private theorem translStepGoto {S : ExtSpec} {fn : Csharpminor.function} {label : Csharpminor.label}
    {k : Csharpminor.cont} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m : Mem.mem} {body : Csharpminor.stmt} {k' : Csharpminor.cont}
    {target : Cminor.state}
    (hfind : Csharpminor.find_label label fn.fn_body (Csharpminor.call_cont k) =
      some (body, k'))
    (hmatch : match_states prog (.State fn (.Sgoto label) k e le m) target) :
    StepSimulationResult prog S tge (.State fn (.Sgoto label) k e le m) []
      (.State fn body k' e le m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      simp only [transl_stmt, Errors.res.OK.injEq] at hstmt
      subst_vars
      obtain ⟨tbody, tk', xenv', htfind, htstmt, htcont⟩ :=
        transl_find_label_body _ _ _ _ _ _ _ _ _ _ _ hfun hcont hfind
      exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_goto _ _ _ _ _ _ _ _ htfind),
        .match_state hfun htstmt hinj hstack htcont⟩

include TRANSL in
/-- Simulation of the source `step_call` rule. -/
private theorem translStepCall {S : ExtSpec} {fn : Csharpminor.function} {optid : Option AST.ident}
    {sg : AST.signature} {a : Csharpminor.expr} {args : List Csharpminor.expr}
    {k : Csharpminor.cont} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m : Mem.mem} {vf : val} {vargs : List val} {fd : Csharpminor.fundef}
    {target : Cminor.state}
    (hevalFn : Csharpminor.eval_expr ge e le m a vf)
    (hevalArgs : Csharpminor.eval_exprlist ge e le m args vargs)
    (hfind : Genv.find_funct ge vf = some fd)
    (hsig : Csharpminor.funsig fd = sg)
    (hmatch : match_states prog
      (.State fn (.Scall optid sg a args) k e le m) target) :
    StepSimulationResult prog S tge
      (.State fn (.Scall optid sg a args) k e le m) []
      (.Callstate fd vargs (.Kcall optid fn e le k) m) target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      rename_i tfn ts tk sp te tm cenv xenv f lo hi cs sz
      simp only [transl_stmt] at hstmt
      cases hta : transl_expr _ a with
      | Error msg => rw [hta] at hstmt; contradiction
      | OK ta =>
          rw [hta] at hstmt
          cases htas : transl_exprlist _ args with
          | Error msg => rw [htas] at hstmt; contradiction
          | OK tas =>
              rw [htas] at hstmt
              cases hstmt
              obtain ⟨tvf, htevalFn, hvinj⟩ :=
                transl_expr_correct_gen
                  (symbols_preserved TRANSL) hinj hstack hevalFn hta
              obtain ⟨globalBound, hglobals⟩ := match_callstack_match_globalenvs _ _ _ _ _ _ hstack
              have htvf : tvf = vf :=
                val_inject_function_pointer _ _ _ _ _ hfind hglobals hvinj
              subst tvf
              obtain ⟨tvargs, htevalArgs, hargsInj⟩ :=
                transl_exprlist_correct_gen
                  (symbols_preserved TRANSL) hinj hstack hevalArgs htas
              obtain ⟨tfd, htfind, htfd⟩ := functions_translated TRANSL _ _ hfind
              refine .inl ⟨.Callstate tfd tvargs
                  (.Kcall optid _ (.Vptr _ Ptrofs.zero) _ _) _,
                Smallstep.plus_one _ _ _ _ (.step_call (S := S) («ge» := tge)
                  (f := tfn) (optid := optid) (sig := sg) (a := ta) (bl := tas)
                  (k := tk) (sp := .Vptr sp Ptrofs.zero) (e := te) (m := tm)
                  (vf := vf) (vargs := tvargs) (fd := tfd)
                  htevalFn htevalArgs htfind ?_), ?_⟩
              · rw [sig_preserved _ _ htfd]
                exact hsig
              · exact .match_callstate (cenv := cenv) htfd hinj hstack
                  (.match_Kcall (cenv' := cenv) hfun hcont) trivial hargsInj

/-- Simulation of return from an internal function to its caller. -/
private theorem translStepReturn {S : ExtSpec} {v : val} {optid : Option AST.ident}
    {fn : Csharpminor.function} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {k : Csharpminor.cont} {m : Mem.mem}
    {target : Cminor.state}
    (hmatch : match_states prog
      (.Returnstate v (.Kcall optid fn e le k) m) target) :
    StepSimulationResult prog S tge
      (.Returnstate v (.Kcall optid fn e le k) m) []
      (.State fn .Sskip k e (Cminor.set_optvar optid v le) m) target := by
  cases hmatch with
  | match_returnstate hinj0 hstack hcont hval =>
      have hinj := hinj0
      rename_i tv tk tm f cs cenv
      cases hcont with
      | match_Kcall hfun htail =>
          rename_i tfn sp te tk' cenv' xenv lo hi cs' sz
          have hstack' : match_callstack prog f m tm
              (Frame cenv' tfn e (Cminor.set_optvar optid v le)
                (Cminor.set_optvar optid tv te) sp lo hi :: cs')
              m.nextblock tm.nextblock := by
            cases optid with
            | none => simpa [Cminor.set_optvar] using hstack
            | some id =>
                simpa [Cminor.set_optvar] using
                  (match_callstack_set_temp _ _ _ _ _ _ _ _ _ _ _ _ _ _ id _ _ hval hstack)
          exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_return (S := S) («ge» := tge)
              (v := tv) (optid := optid) (f := tfn) (sp := .Vptr sp Ptrofs.zero)
              (e := te) (k := tk') (m := tm)),
            .match_state hfun rfl hinj hstack' htail⟩

/-- Simulation of an explicit return without a value. -/
private theorem translStepReturnNone {S : ExtSpec} {fn : Csharpminor.function}
    {k : Csharpminor.cont} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m m' : Mem.mem} {target : Cminor.state}
    (hfree : Mem.free_list m (Csharpminor.blocks_of_env e) = some m')
    (hmatch : match_states prog (.State fn (.Sreturn none) k e le m) target) :
    StepSimulationResult prog S tge (.State fn (.Sreturn none) k e le m) []
      (.Returnstate .Vundef (Csharpminor.call_cont k) m') target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      rename_i tfn ts tk sp te tm cenv xenv f lo hi cs sz
      simp only [transl_stmt, Errors.res.OK.injEq] at hstmt
      subst ts
      obtain ⟨tm', htfree, hstack', hinj'⟩ :=
        match_callstack_freelist _ _ _ _ _ _ _ _ _ _ _ _ _ hinj hfree hstack
      exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_return_0 (S := S) («ge» := tge)
          (f := tfn) (k := tk) (sp := sp) (e := te)
          (m := tm) (m' := tm') htfree),
        .match_returnstate hinj' hstack' (match_call_cont _ _ _ _ _ hcont) (.val_inject_undef _)⟩

/-- Simulation of an explicit return with a value. -/
private theorem translStepReturnSome {S : ExtSpec} {fn : Csharpminor.function}
    {a : Csharpminor.expr} {k : Csharpminor.cont} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m m' : Mem.mem} {v : val}
    {target : Cminor.state}
    (hsymbols : ∀ id, Genv.find_symbol tge id = Genv.find_symbol ge id)
    (heval : Csharpminor.eval_expr ge e le m a v)
    (hfree : Mem.free_list m (Csharpminor.blocks_of_env e) = some m')
    (hmatch : match_states prog (.State fn (.Sreturn (some a)) k e le m) target) :
    StepSimulationResult prog S tge (.State fn (.Sreturn (some a)) k e le m) []
      (.Returnstate v (Csharpminor.call_cont k) m') target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      rename_i tfn ts tk sp te tm cenv xenv f lo hi cs sz
      simp only [transl_stmt] at hstmt
      cases hta : transl_expr cenv a with
      | Error msg => rw [hta] at hstmt; contradiction
      | OK ta =>
          rw [hta] at hstmt
          cases hstmt
          obtain ⟨tv, hteval, hvinj⟩ := transl_expr_correct_gen
            hsymbols hinj hstack heval hta
          obtain ⟨tm', htfree, hstack', hinj'⟩ :=
            match_callstack_freelist _ _ _ _ _ _ _ _ _ _ _ _ _ hinj hfree hstack
          exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_return_1 (S := S) («ge» := tge)
              (f := tfn) (a := ta) (k := tk) (sp := sp)
              (e := te) (m := tm) (m' := tm') (v := tv) hteval htfree),
            .match_returnstate hinj' hstack' (match_call_cont _ _ _ _ _ hcont) hvinj⟩

include TRANSL in
/-- Simulation of a builtin invocation, including the memory-injection
extension and both explicit memory well-formedness invariants. -/
private theorem translStepBuiltin {S : ExtSpec} (hS : S.Properties)
    {fn : Csharpminor.function} {optid : Option AST.ident}
    {ef : AST.external_function} {args : List Csharpminor.expr}
    {k : Csharpminor.cont} {e : Csharpminor.env} {le : Csharpminor.temp_env}
    {m m' : Mem.mem} {vargs : List val} {trace : Events.trace} {vres : val}
    {target : Cminor.state}
    (hevalArgs : Csharpminor.eval_exprlist ge e le m args vargs)
    (hcall : Events.external_call S ef ge vargs m trace vres m')
    (hmatch : match_states prog
      (.State fn (.Sbuiltin optid ef args) k e le m) target) :
    StepSimulationResult prog S tge
      (.State fn (.Sbuiltin optid ef args) k e le m) trace
      (.State fn .Sskip k e (Cminor.set_optvar optid vres le) m') target := by
  cases hmatch with
  | match_state hfun hstmt hinj0 hstack hcont =>
      have hinj := hinj0
      rename_i tfn ts tk sp te tm cenv xenv f lo hi cs sz
      simp only [transl_stmt] at hstmt
      cases htas : transl_exprlist cenv args with
      | Error msg => rw [htas] at hstmt; contradiction
      | OK tas =>
          rw [htas] at hstmt
          cases hstmt
          obtain ⟨tvargs, htevalArgs, hargsInj⟩ :=
            transl_exprlist_correct_gen
              (symbols_preserved TRANSL) hinj hstack hevalArgs htas
          obtain ⟨globalBound, hglobals⟩ := match_callstack_match_globalenvs _ _ _ _ _ _ hstack
          have hsymbolsInject : Events.symbols_inject f
              (Genv.to_senv ge) (Genv.to_senv tge) := by
            rw [senv_preserved_eq TRANSL]
            exact match_globalenvs_symbols_inject hglobals
          obtain ⟨f', tvres, tm', htcall, hresInj, hinj', hunmapped,
              houtOfReach, hincr, hseparated⟩ :=
            Events.external_call_mem_inject_gen_props S hS ef
              (Genv.to_senv ge) (Genv.to_senv tge)
              vargs m trace vres m' f tm tvargs hsymbolsInject hcall hinj hargsInj
          have hstackBase := match_callstack_external_call _ _ _ _ _ _ hunmapped houtOfReach hincr hseparated (fun b ofs p hvalid hp =>
              Events.external_call_max_perm_props S hS ef _ _ _ _ _ _ b ofs p hcall hvalid hp)
            _ _
            _
            hstack (Nat.le_refl _) (Nat.le_refl _)
          have hsnext := Events.external_call_nextblock_props S hS _ _ _ _ _ _ _ hcall
          have htnext := Events.external_call_nextblock_props S hS _ _ _ _ _ _ _ htcall
          have hstack' := match_callstack_incr_bound _ _ _ _ _ _ _ _ hstackBase hsnext htnext
          have hstackSet : match_callstack prog f' m' tm'
              (Frame cenv tfn e (Cminor.set_optvar optid vres le)
                (Cminor.set_optvar optid tvres te) sp lo hi :: cs)
              m'.nextblock tm'.nextblock := by
            cases optid with
            | none => simpa [Cminor.set_optvar] using hstack'
            | some id =>
                simpa [Cminor.set_optvar] using
                  (match_callstack_set_temp _ _ _ _ _ _ _ _ _ _ _ _ _ _ id _ _ hresInj hstack')
          exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_builtin (S := S) («ge» := tge)
              (f := tfn) (optid := optid) (ef := ef) (bl := tas) (k := tk)
              (sp := .Vptr sp Ptrofs.zero) (e := te) (m := tm)
              (vargs := tvargs) (t := trace) (vres := tvres) (m' := tm')
              htevalArgs htcall),
            .match_state hfun rfl hinj' hstackSet hcont⟩

include TRANSL in
/-- Simulation of entry into an external function. -/
private theorem translStepExternalFunction {S : ExtSpec} (hS : S.Properties)
    {ef : AST.external_function} {vargs : List val} {k : Csharpminor.cont}
    {m m' : Mem.mem} {trace : Events.trace} {vres : val} {target : Cminor.state}
    (hcall : Events.external_call S ef ge vargs m trace vres m')
    (hmatch : match_states prog
      (.Callstate (.External ef) vargs k m) target) :
    StepSimulationResult prog S tge
      (.Callstate (.External ef) vargs k m) trace (.Returnstate vres k m') target := by
  cases hmatch with
  | match_callstate htrans hinj0 hstack hcont hcallcont hargsInj =>
      have hinj := hinj0
      rename_i tfd targs tk tm f cs cenv
      simp only [transl_fundef, AST.transf_partial_fundef, Errors.res.OK.injEq] at htrans
      subst tfd
      obtain ⟨globalBound, hglobals⟩ := match_callstack_match_globalenvs _ _ _ _ _ _ hstack
      have hsymbolsInject : Events.symbols_inject f
          (Genv.to_senv ge) (Genv.to_senv tge) := by
        rw [senv_preserved_eq TRANSL]
        exact match_globalenvs_symbols_inject hglobals
      obtain ⟨f', tvres, tm', htcall, hresInj, hinj', hunmapped,
          houtOfReach, hincr, hseparated⟩ :=
        Events.external_call_mem_inject_gen_props S hS ef
          (Genv.to_senv ge) (Genv.to_senv tge)
          vargs m trace vres m' f tm targs hsymbolsInject hcall hinj hargsInj
      have hstackBase := match_callstack_external_call _ _ _ _ _ _ hunmapped houtOfReach hincr hseparated (fun b ofs p hvalid hp =>
          Events.external_call_max_perm_props S hS ef _ _ _ _ _ _ b ofs p hcall hvalid hp)
        _ _
        _
        hstack (Nat.le_refl _) (Nat.le_refl _)
      have hsnext := Events.external_call_nextblock_props S hS _ _ _ _ _ _ _ hcall
      have htnext := Events.external_call_nextblock_props S hS _ _ _ _ _ _ _ htcall
      have hstack' := match_callstack_incr_bound _ _ _ _ _ _ _ _ hstackBase hsnext htnext
      exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_external_function (S := S)
          («ge» := tge) (ef := ef) (vargs := targs) (k := tk)
          (m := tm) (t := trace) (vres := tvres) (m' := tm') htcall),
        .match_returnstate hinj' hstack' hcont hresInj⟩

/-- Simulation of entry into a translated internal function. -/
private theorem translStepInternalFunction {S : ExtSpec} {fn : Csharpminor.function} {args : List val}
    {k : Csharpminor.cont} {m m' : Mem.mem} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {target : Cminor.state}
    (hargtypes : Val.has_argtype_list args fn.fn_sig.sig_args)
    (hvarsNodup : list_norepet (fn.fn_vars.map Prod.fst))
    (hparamsNodup : list_norepet fn.fn_params)
    (hdisjoint : list_disjoint fn.fn_params fn.fn_temps)
    (halloc : Csharpminor.alloc_variables Csharpminor.empty_env m fn.fn_vars e m')
    (hbind : Csharpminor.bind_parameters fn.fn_params args
      (Csharpminor.create_undef_temps fn.fn_temps) = some le)
    (hmatch : match_states prog (.Callstate (.Internal fn) args k m) target) :
    StepSimulationResult prog S tge (.Callstate (.Internal fn) args k m) []
      (.State fn fn.fn_body k e le m') target := by
  cases hmatch with
  | match_callstate htrans hinj0 hstack hcont hcallcont hargsInj =>
      have hinj := hinj0
      rename_i tfd targs tk tm f cs cenv0
      simp only [transl_fundef, AST.transf_partial_fundef] at htrans
      cases htfun : transl_function fn with
      | Error msg => simp [htfun, Errors.res.map, Errors.bind] at htrans
      | OK tf =>
          simp only [htfun, Errors.res.map, Errors.bind, Errors.res.OK.injEq] at htrans
          subst tfd
          unfold transl_function at htfun
          cases hbuild : build_compilenv fn with
          | mk cenv stackSize =>
              simp only [hbuild] at htfun
              by_cases hstackSize : stackSize ≤ Ptrofs.max_unsigned
              · rw [if_pos hstackSize] at htfun
                unfold transl_funbody at htfun
                cases hbody : transl_stmt cenv [] fn.fn_body with
                | Error msg =>
                    simp only [hbody, bind, Errors.bind] at htfun
                    cases htfun
                | OK tbody =>
                    simp only [hbody, bind, Errors.bind, pure, Errors.res.OK.injEq] at htfun
                    subst tf
                    let tm' := (Mem.alloc tm 0 stackSize).1
                    let sp := (Mem.alloc tm 0 stackSize).2
                    let te := Cminor.set_locals fn.fn_temps
                      (Cminor.set_params targs fn.fn_params)
                    obtain ⟨f', hstack', hinj'0⟩ :=
                      match_callstack_function_entry _ _
                        { fn_sig := fn.fn_sig, fn_params := fn.fn_params, fn_vars := fn.fn_temps,
                          fn_stackspace := stackSize, fn_body := tbody } _ _ _ _ tm' sp _ _ _ _ _
                        hbuild hstackSize hvarsNodup
                        hparamsNodup hdisjoint halloc hbind hargsInj
                        (show Mem.alloc tm 0 stackSize = (tm', sp) by rfl)
                        hstack hinj0
                    have htargs : Val.has_argtype_list targs fn.fn_sig.sig_args :=
                      Val.has_argtype_list_inject f _ _ _ hargtypes hargsInj
                    exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_internal_function (S := S) («ge» := tge)
                        (f :=
                          { fn_sig := fn.fn_sig
                            fn_params := fn.fn_params
                            fn_vars := fn.fn_temps
                            fn_stackspace := stackSize
                            fn_body := tbody })
                        (vargs := targs) (k := tk) (m := tm) (m' := tm')
                        (sp := sp) (e := te) htargs rfl rfl),
                      .match_state (cenv := cenv) (sz := stackSize)
                        (by simp [transl_funbody, hbody, bind, Errors.bind, pure])
                        hbody hinj'0 hstack'
                        (hcont.changeCenvOfIsCallCont hcallcont cenv)⟩
              · rw [if_neg hstackSize] at htfun
                cases htfun

include TRANSL in
-- Lean: the dispatcher of `transl_step_correct` over the per-rule lemmas above.
private theorem translStepCorrect (S : ExtSpec) (hS : S.Properties)
    {source : Csharpminor.state} {trace : Events.trace} {source' : Csharpminor.state}
    (hstep : Csharpminor.step ge S source trace source')
    {target : Cminor.state} (hmatch : match_states prog source target) :
    StepSimulationResult prog S tge
      source trace source' target := by
  cases hstep <;>
    first
    | exact translStepSkipSeq hmatch
    | exact translStepSkipBlock hmatch
    | exact translStepSkipCall (by assumption) (by assumption) hmatch
    | exact translStepSet (symbols_preserved TRANSL) (by assumption) hmatch
    | exact translStepStore (symbols_preserved TRANSL) (by assumption)
        (by assumption) (by assumption) hmatch
    | exact translStepCall TRANSL (by assumption) (by assumption) (by assumption)
        (by assumption) hmatch
    | exact translStepBuiltin TRANSL hS (by assumption) (by assumption) hmatch
    | exact translStepSeq hmatch
    | exact translStepIf (symbols_preserved TRANSL) (by assumption) (by assumption) hmatch
    | exact translStepLoop hmatch
    | exact translStepBlock hmatch
    | exact translStepExitSeq hmatch
    | exact translStepExitBlockZero hmatch
    | exact translStepExitBlockSucc hmatch
    | exact translStepSwitch TRANSL (by assumption) (by assumption) hmatch
    | exact translStepReturnNone (by assumption) hmatch
    | exact translStepReturnSome (symbols_preserved TRANSL) (by assumption)
        (by assumption) hmatch
    | exact translStepLabel hmatch
    | exact translStepGoto (by assumption) hmatch
    | exact translStepInternalFunction (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) hmatch
    | exact translStepExternalFunction TRANSL hS (by assumption) hmatch
    | exact translStepReturn hmatch

include TRANSL hS in
theorem transl_step_correct :
    ∀ S1 t S2, Csharpminor.step ge S S1 t S2 →
    ∀ T1, match_states prog S1 T1 →
    (∃ T2, Smallstep.plus (Cminor.step S) tge T1 t T2 ∧ match_states prog S2 T2)
    ∨ (measure S2 < measure S1 ∧ t = Events.E0 ∧ match_states prog S2 T1) := by
  intro S1 t S2 hstep T1 hmatch
  rcases translStepCorrect TRANSL S hS hstep hmatch with
    ⟨T2, hplus, hmatch'⟩ | h
  · exact .inl ⟨T2, hplus, hmatch'⟩
  · exact .inr h

theorem match_globalenvs_init :
    ∀ m,
    Genv.init_mem prog = some m →
    match_globalenvs prog (Mem.flat_inj (Mem.nextblock m)) (Mem.nextblock m) := by
  intro m hinit
  constructor
  · intro b hb
    simp only [Mem.flat_inj, if_pos hb]
  · intro b₁ b₂ delta hm _
    simp only [Mem.flat_inj] at hm
    split at hm <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    exact hm.1
  · intro id b hfind
    exact Genv.find_symbol_not_fresh prog id b m hinit hfind
  · intro b fd hfind
    exact Genv.find_funct_ptr_not_fresh prog b fd m hinit hfind
  · intro b gv hfind
    exact Genv.find_var_info_not_fresh prog b gv m hinit hfind

include TRANSL in
theorem transl_initial_states :
    ∀ st1, Csharpminor.initial_state prog st1 →
    ∃ st2, Cminor.initial_state tprog st2 ∧ match_states prog st1 st2 := by
  intro st1 hsource
  cases hsource with
  | initial_state_intro b f m hmem hsymbol hfun hsig =>
      obtain ⟨tf, htfun, htrans⟩ := function_ptr_translated TRANSL _ _ hfun
      have htmem : Genv.init_mem tprog = some m := by
        exact Globalenvs.Genv.init_mem_transf_partial TRANSL m hmem
      have htsymbol : Genv.find_symbol tge tprog.prog_main = some b := by
        rw [Linking.match_program_main TRANSL, symbols_preserved TRANSL]
        exact hsymbol
      have htsig : Cminor.funsig tf = AST.signature_main := by
        rw [sig_preserved _ _ htrans]
        exact hsig
      refine ⟨.Callstate tf [] .Kstop m,
        .initial_state_intro b tf m htmem htsymbol htfun htsig, ?_⟩
      apply match_states.match_callstate (cenv := PTree.empty)
        (f := Mem.flat_inj (Mem.nextblock m)) (cs := [])
      · exact htrans
      · exact Genv.initmem_inject prog m hmem
      · exact .mcs_nil (Mem.nextblock m) (Mem.nextblock m) (Mem.nextblock m)
          (match_globalenvs_init m hmem) (Nat.le_refl _) (Nat.le_refl _)
      · exact .match_Kstop
      · trivial
      · exact .inject_list_nil

theorem transl_final_states :
    ∀ st1 st2 r,
    match_states prog st1 st2 → Csharpminor.final_state st1 r → Cminor.final_state st2 r := by
  intro st1 st2 r hmatch hfinal
  cases hfinal with
  | final_state_intro r m =>
      cases hmatch with
      | match_returnstate hmem0 hstack hcont hinj =>
          cases hcont
          cases hinj
          exact .final_state_intro r _

include TRANSL hS in
theorem transl_program_correct :
    Smallstep.forward_simulation (Csharpminor.semantics S prog) (Cminor.semantics S tprog) := by
  refine Smallstep.forward_simulation_star _ _ ?pub (match_states prog) ?init ?final measure ?sim
  case pub =>
    intro id
    show Senv.t.public_symbol (Genv.to_senv tge) id = Senv.t.public_symbol (Genv.to_senv ge) id
    rw [senv_preserved_eq TRANSL]
  case init => exact transl_initial_states TRANSL
  case final => exact transl_final_states
  case sim => exact transl_step_correct TRANSL S hS

end TRANSLATION

end CompCert.Cminorgenproof

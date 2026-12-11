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
import CompCert.cfrontend.SimplLocals
import CompCert.cfrontend.Csem
import CompCert.cfrontend.Clight
import CompCert.common.Memdata
import CompCert.common.Memory
import CompCert.common.Globalenvs
import CompCert.common.Smallstep
import CompCert.lean.support.MapsPositive
import CompCert.lean.support.ExtSpecProps
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 cfrontend/SimplLocalsproof.v; differences: see docs/mirror/ADAPTATIONS.md

set_option autoImplicit false

namespace CompCert.SimplLocalsproof

/-! Semantic preservation for the SimplLocals pass. -/

-- Rocq: From Coq Require Import FSets.
-- Rocq: Require Import Coqlib Errors Ordered Maps Integers Floats.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Values Memory Globalenvs Events Smallstep.
-- Rocq: Require Import Ctypes Cop Clight SimplLocals.
-- Lean: AST is not opened: its `transf_fundef` clashes with SimplLocals'.
open CompCert.Coqlib CompCert.Errors CompCert.Ordered CompCert.Maps CompCert.Integers
  CompCert.Floats CompCert.Linking CompCert.Values CompCert.Globalenvs CompCert.Events
  CompCert.Smallstep CompCert.Ctypes CompCert.Cop CompCert.Clight CompCert.SimplLocals
open CompCert.Memdata

-- Rocq: Module VSF := FSetFacts.Facts(VSet).
-- Rocq: Module VSP := FSetProperties.Properties(VSet).
-- Lean: the facts of these two module applications that the proof uses are the Lean-only
-- lemmas of namespace `VSet` below, proved for the port's `VSet`.
namespace VSet
open CompCert.SimplLocals.VSet

private theorem mem_iff_get {id : AST.ident} {s : VSet} :
    s.mem id = true ↔ s.get id = some () := by
  cases h : s.get id with
  | none => simp [mem, h]
  | some u => cases u; simp [mem, h]

private theorem not_mem_empty (id : AST.ident) : (empty.mem id = false) := by
  simp [empty, mem, PTree.empty, PTree.get]

private theorem mem_add_self {id : AST.ident} (hid : 1 ≤ id) (s : VSet) :
    (s.add id).mem id = true := by
  have h := Maps.PTree.gss (A := Unit) _ hid () (show PTree Unit from s)
  simp [mem, add, h]

private theorem mem_add_of_mem {id added : AST.ident} {s : VSet}
    (h : s.mem id = true) : (s.add added).mem id = true := by
  by_cases heq : id = added
  · subst added
    have hpos : 1 ≤ id := PTree.get_pos (mem_iff_get.mp h)
    exact mem_add_self hpos s
  · simp only [mem, add]
    have hn := Maps.PTree.gso (A := Unit) _ _ () (show PTree Unit from s) heq
    rw [hn]
    simpa only [VSet.mem] using h

private theorem mem_add_domain {id added : AST.ident} {s : VSet}
    (h : (s.add added).mem id = true) : s.mem id = true ∨ added = id := by
  by_cases heq : id = added
  · exact .inr heq.symm
  · exact .inl (by
      have hn := Maps.PTree.gso (A := Unit) _ _ () (show PTree Unit from s) heq
      simpa [mem, add, hn] using h)

private theorem mem_add_iff {id added : AST.ident} (hadded : 1 ≤ added) (s : VSet) :
    (s.add added).mem id = true ↔ id = added ∨ s.mem id = true := by
  by_cases heq : id = added
  · subst id
    simp [mem_add_self hadded]
  · simp only [mem, add]
    have hn := Maps.PTree.gso (A := Unit) _ _ () (show PTree Unit from s) heq
    simp [hn, heq]

private theorem mem_foldl_add_iff (id : AST.ident) :
    ∀ (xs : List (AST.ident × Unit)) (base : VSet),
      (∀ kv ∈ xs, 1 ≤ kv.1) →
      ((xs.foldl (fun acc kv => acc.add kv.1) base).mem id = true ↔
        base.mem id = true ∨ ∃ kv ∈ xs, kv.1 = id) := by
  intro xs
  induction xs with
  | nil =>
      intro base _
      simp
  | cons kv xs ih =>
      intro base hpos
      have hhead : 1 ≤ kv.1 := hpos kv (by simp)
      have htail : ∀ x ∈ xs, 1 ≤ x.1 := by
        intro x hx
        exact hpos x (by simp [hx])
      simp only [List.foldl_cons]
      rw [ih (base.add kv.1) htail, mem_add_iff hhead]
      constructor
      · rintro ((heq | hbase) | hex)
        · exact Or.inr ⟨kv, by simp, heq.symm⟩
        · exact Or.inl hbase
        · rcases hex with ⟨x, hx, heq⟩
          exact Or.inr ⟨x, by simp [hx], heq⟩
      · rintro (hbase | ⟨x, hx, heq⟩)
        · exact Or.inl (Or.inr hbase)
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inl (Or.inl heq.symm)
          · exact Or.inr ⟨x, hx, heq⟩

/-- Extensional membership specification for `VSet.union`. -/
private theorem mem_union_iff {id : AST.ident} (s₁ s₂ : VSet) :
    (union s₁ s₂).mem id = true ↔ s₁.mem id = true ∨ s₂.mem id = true := by
  have hpos : ∀ kv ∈ s₁.elements, 1 ≤ kv.1 := by
    intro kv hkv
    exact PTree.elements_keys_pos s₁ kv.1 kv.2 hkv
  unfold union
  rw [mem_foldl_add_iff id s₁.elements s₂ hpos]
  constructor
  · rintro (h₂ | ⟨kv, hkv, hk⟩)
    · exact Or.inr h₂
    · rcases kv with ⟨k, u⟩
      cases u
      change k = id at hk
      subst k
      exact Or.inl (mem_iff_get.mpr (PTree.elements_complete s₁ id () hkv))
  · rintro (h₁ | h₂)
    · exact Or.inr ⟨(id, ()), PTree.elements_correct s₁ id () (mem_iff_get.mp h₁), rfl⟩
    · exact Or.inl h₂

private theorem mem_union_left {id : AST.ident} {s₁ s₂ : VSet}
    (h : s₁.mem id = true) : (union s₁ s₂).mem id = true :=
  (mem_union_iff s₁ s₂).2 (.inl h)

private theorem mem_union_right {id : AST.ident} {s₁ s₂ : VSet}
    (h : s₂.mem id = true) : (union s₁ s₂).mem id = true :=
  (mem_union_iff s₁ s₂).2 (.inr h)

end VSet

/-- Lean: the `do` blocks of the `res` monad are `Errors.bind` (used to unfold `simpl_stmt`). -/
private theorem res_bind_eq {A B : Type} (f : res A) (g : A → res B) :
    (f >>= g) = Errors.bind f g := rfl

def match_prog (p tp : program) : Prop :=
    Linking.match_program (fun _ctx f tf => transf_fundef f = OK tf) Eq
      (Ctypes.program_of_program p) (Ctypes.program_of_program tp)
 ∧ prog_types tp = prog_types p

theorem match_transf_program :
    ∀ p tp, transf_program p = OK tp → match_prog p tp := by
  intro p tp h
  unfold transf_program at h
  cases hp1 : AST.transform_partial_program transf_fundef (Ctypes.program_of_program p) with
  | Error msg => rw [hp1] at h; cases h
  | OK p1 =>
      rw [hp1] at h
      injection h with h
      subst tp
      exact ⟨Linking.match_transform_partial_program transf_fundef _ _ hp1, rfl⟩

/- Lean: the symbol environments of two programs related by `match_program_gen` are equal
(stronger than Rocq's `Senv.equiv`, `Globalenvs.Genv.senv_match`; used by the proofs below, where
the external-call and volatile semantics are stated over the symbol environment). -/
private theorem senv_eq_of_match {C F1 V1 F2 V2 : Type} [Linking.Linker C]
    {mf : C → F1 → F2 → Prop} {mv : V1 → V2 → Prop} {ctx : C}
    {p : AST.program F1 V1} {tp : AST.program F2 V2}
    (h : Linking.match_program_gen mf mv ctx p tp) :
    Globalenvs.Genv.to_senv (Globalenvs.Genv.globalenv tp) =
      Globalenvs.Genv.to_senv (Globalenvs.Genv.globalenv p) :=
  SenvEq.senv_eq_of_equiv (Globalenvs.Genv.senv_match h) (Globalenvs.Genv.globalenvs_match h).mge_next

section PRESERVATION

variable {prog tprog : program}
variable (TRANSF : match_prog prog tprog)
local notation "ge" => Clight.globalenv prog
local notation "tge" => Clight.globalenv tprog
-- Lean: the external-call specification (Rocq's axiomatized `external_call`), a Lean-only
-- section variable declared after Rocq's (CONVENTIONS P9).
variable (S : ExtSpec)

include TRANSF in
theorem comp_env_preserved :
    genv.genv_cenv tge = genv.genv_cenv ge := by
  -- Lean: Rocq's `congruence` on `build_composite_env`, through the M5 field `prog_comp_env_eq`.
  have h1 := tprog.prog_comp_env_eq
  have h2 := prog.prog_comp_env_eq
  rw [TRANSF.2, h2] at h1
  injection h1 with h1
  exact h1.symm

include TRANSF in
theorem symbols_preserved :
    ∀ (s : AST.ident), Globalenvs.Genv.find_symbol (genv.genv_genv tge) s = Globalenvs.Genv.find_symbol (genv.genv_genv ge) s :=
  Globalenvs.Genv.find_symbol_match TRANSF.1

include TRANSF in
theorem senv_preserved :
    Globalenvs.Senv.equiv ge tge :=
  Globalenvs.Genv.senv_match TRANSF.1

-- Lean: `senv_preserved` as the equality of the port's symbol environments (used by the proofs).
include TRANSF in
private theorem senv_preserved_eq :
    Globalenvs.Genv.to_senv (genv.genv_genv tge) = Globalenvs.Genv.to_senv (genv.genv_genv ge) :=
  senv_eq_of_match TRANSF.1

include TRANSF in
theorem functions_translated :
    ∀ (v : val) (f : fundef),
    Globalenvs.Genv.find_funct (genv.genv_genv ge) v = some f →
    ∃ tf, Globalenvs.Genv.find_funct (genv.genv_genv tge) v = some tf ∧ transf_fundef f = OK tf :=
  fun v f h => by
    obtain ⟨_, tf, h1, h2, _⟩ := Globalenvs.Genv.find_funct_match TRANSF.1 v f h
    exact ⟨tf, h1, h2⟩

include TRANSF in
theorem function_ptr_translated :
    ∀ (b : block) (f : fundef),
    Globalenvs.Genv.find_funct_ptr (genv.genv_genv ge) b = some f →
    ∃ tf, Globalenvs.Genv.find_funct_ptr (genv.genv_genv tge) b = some tf ∧ transf_fundef f = OK tf :=
  fun b f h => by
    obtain ⟨_, tf, h1, h2, _⟩ := Globalenvs.Genv.find_funct_ptr_match TRANSF.1 b f h
    exact ⟨tf, h1, h2⟩

theorem type_of_fundef_preserved :
    ∀ fd tfd,
    transf_fundef fd = OK tfd → type_of_fundef tfd = type_of_fundef fd := by
  intro fd tfd h
  cases fd with
  | Internal f =>
      simp only [transf_fundef] at h
      cases hf : transf_function f with
      | Error msg => rw [hf] at h; cases h
      | OK tf =>
          rw [hf] at h
          injection h with h
          subst tfd
          simp only [transf_function] at hf
          split at hf
          · cases hs : simpl_stmt (cenv_for f) f.fn_body with
            | Error msg => rw [hs] at hf; cases hf
            | OK body' =>
                rw [hs] at hf
                injection hf with hf
                subst tf
                rfl
          · cases hf
  | External ef args res cc =>
      simp only [transf_fundef] at h
      injection h with h
      subst tfd
      rfl

-- Lean: the Boolean `Mem.validBlock` of common/Memory and Rocq's `Mem.valid_block`.
private theorem vb_iff {m : Mem.mem} {b : block} : Mem.validBlock m b = true ↔ Mem.valid_block m b :=
  decide_eq_true_iff
-- Lean: Memory.v's facts on `Mem.alloc` (`nextblock_alloc`, `alloc_result`, `valid_block_alloc`,
-- `fresh_block_alloc`, `valid_new_block`, `alloc_parallel_inject`) written with the projections of
-- `Mem.alloc m lo hi` and the Boolean `Mem.validBlock` of common/Memory (used by the allocation
-- proofs below).
private theorem nextblock_alloc' (m : Mem.mem) (lo hi : Int) :
    (Mem.alloc m lo hi).1.nextblock = m.nextblock + 1 :=
  Mem.nextblock_alloc (lo := lo) (hi := hi) rfl

private theorem alloc_result' (m : Mem.mem) (lo hi : Int) :
    (Mem.alloc m lo hi).2 = m.nextblock :=
  Mem.alloc_result (lo := lo) (hi := hi) rfl

private theorem valid_block_alloc' (m : Mem.mem) (lo hi : Int) {b : block}
    (hb : Mem.validBlock m b = true) : Mem.validBlock (Mem.alloc m lo hi).1 b = true :=
  vb_iff.2 (Mem.valid_block_alloc (lo := lo) (hi := hi) rfl b (vb_iff.1 hb))

private theorem fresh_block_alloc' (m : Mem.mem) (lo hi : Int) :
    Mem.validBlock m (Mem.alloc m lo hi).2 = false :=
  Bool.eq_false_iff.2 (fun h => Mem.fresh_block_alloc (lo := lo) (hi := hi) rfl (vb_iff.1 h))

private theorem valid_new_block' (m : Mem.mem) (lo hi : Int) :
    Mem.validBlock (Mem.alloc m lo hi).1 (Mem.alloc m lo hi).2 = true :=
  vb_iff.2 (Mem.valid_new_block (lo := lo) (hi := hi) rfl)

private theorem alloc_parallel_inject' {f : meminj} {m1 m2 : Mem.mem} {lo1 hi1 lo2 hi2 : Int}
    (H : Mem.inject f m1 m2) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    ∃ f', Mem.inject f' (Mem.alloc m1 lo1 hi1).1 (Mem.alloc m2 lo2 hi2).1
    ∧ inject_incr f f'
    ∧ f' (Mem.alloc m1 lo1 hi1).2 = some ((Mem.alloc m2 lo2 hi2).2, 0)
    ∧ (∀ b, b ≠ (Mem.alloc m1 lo1 hi1).2 → f' b = f b) := by
  obtain ⟨f', m2', b2, h, A, B, C, D⟩ :=
    Mem.alloc_parallel_inject f m1 m2 lo1 hi1 _ _ lo2 hi2 H rfl hlo hhi
  rw [h]
  exact ⟨f', A, B, C, D⟩

-- Lean: `sem_switch_arg` does not read pointers, so it is preserved by any value injection (a
-- fact Cop.v does not state; Rocq's proof of `step_simulation` gets it by `inv` on the
-- injection).
private theorem sem_switch_arg_inject {f : meminj} {v tv : val} {ty : type} {n : Int}
    (hsem : sem_switch_arg v ty = some n) (hv : Val.inject f v tv) :
    sem_switch_arg tv ty = some n := by
  unfold sem_switch_arg at hsem ⊢
  generalize classify_switch ty = c at hsem ⊢
  cases c <;> cases hv <;> simp_all

/-! Matching between environments before and after -/

inductive match_var (f : meminj) (cenv : compilenv) (e : env) (m : Mem.mem) (te : env) (tle : temp_env)
    (id : AST.ident) : Prop where
  | match_var_lifted (b : block) (ty : type) (chunk : AST.memory_chunk) (v tv : val)
      (ENV : (e ! id) = some (b, ty))
      (TENV : (te ! id) = none)
      (LIFTED : VSet.mem id cenv = true)
      (MAPPED : f b = none)
      (MODE : access_mode ty = By_value chunk)
      (LOAD : Mem.load chunk m b 0 = some v)
      (TLENV : (tle ! id) = some tv)
      (VINJ : Val.inject f v tv) :
      match_var f cenv e m te tle id
  | match_var_not_lifted (b : block) (ty : type) (b' : block)
      (ENV : (e ! id) = some (b, ty))
      (TENV : (te ! id) = some (b', ty))
      (LIFTED : VSet.mem id cenv = false)
      (MAPPED : f b = some (b', 0)) :
      match_var f cenv e m te tle id
  | match_var_not_local
      (ENV : (e ! id) = none)
      (TENV : (te ! id) = none)
      (LIFTED : VSet.mem id cenv = false) :
      match_var f cenv e m te tle id

structure match_envs (f : meminj) (cenv : compilenv) (e : env) (le : temp_env) (m : Mem.mem) (lo hi : block) (te : env) (tle : temp_env) (tlo thi : block) : Prop where
  mk_match_envs ::
  me_vars :
      ∀ id, match_var f cenv e m te tle id
  me_temps :
      ∀ id v,
      (le ! id) = some v →
      (∃ tv, (tle ! id) = some tv ∧ Val.inject f v tv)
      ∧ (VSet.mem id cenv = true → v = Vundef)
  me_inj :
      ∀ id1 b1 ty1 id2 b2 ty2, (e ! id1) = some (b1, ty1) → (e ! id2) = some (b2, ty2) → id1 ≠ id2 →
      b1 ≠ b2
  me_range :
      ∀ id b ty, (e ! id) = some (b, ty) → Ple lo b ∧ Plt b hi
  me_trange :
      ∀ id b ty, (te ! id) = some (b, ty) → Ple tlo b ∧ Plt b thi
  me_mapped :
      ∀ id b' ty,
      (te ! id) = some (b', ty) → ∃ b, f b = some (b', 0) ∧ (e ! id) = some (b, ty)
  me_flat :
      ∀ id b' ty b delta,
      (te ! id) = some (b', ty) → f b = some (b', delta) → (e ! id) = some (b, ty) ∧ delta = 0
  me_incr :
      Ple lo hi
  me_tincr :
      Ple tlo thi

/-! Invariance by change of memory and injection -/

theorem match_envs_invariant :
    ∀ f cenv e le m lo hi te tle tlo thi f' m',
    match_envs f cenv e le m lo hi te tle tlo thi →
    (∀ b chunk v,
      f b = none → Ple lo b ∧ Plt b hi → Mem.load chunk m b 0 = some v →
      Mem.load chunk m' b 0 = some v) →
    inject_incr f f' →
    (∀ b, Ple lo b ∧ Plt b hi → f' b = f b) →
    (∀ b b' delta, f' b = some (b', delta) → Ple tlo b' ∧ Plt b' thi → f' b = f b) →
    match_envs f' cenv e le m' lo hi te tle tlo thi := by
  intro j cenv e le m lo hi te tle tlo thi j' m' h load_preserved hincr source_stable
    target_stable
  refine
    { me_vars := ?_
      me_temps := ?_
      me_inj := h.me_inj
      me_range := h.me_range
      me_trange := h.me_trange
      me_mapped := ?_
      me_flat := ?_
      me_incr := h.me_incr
      me_tincr := h.me_tincr }
  -- vars
  · intro id
    cases hv : h.me_vars id with
    | match_var_lifted b ty chunk v tv he hte hc hj hmode hload htle hvinj =>
        apply match_var.match_var_lifted b ty chunk v tv he hte hc
        · rw [source_stable b (h.me_range id b ty he)]
          exact hj
        · exact hmode
        · exact load_preserved b chunk v hj (h.me_range id b ty he) hload
        · exact htle
        · exact Values.val_inject_incr _ _ _ _ hincr hvinj
    | match_var_not_lifted b ty b' he hte hc hj =>
        exact match_var.match_var_not_lifted b ty b' he hte hc (hincr b b' 0 hj)
    | match_var_not_local he hte hc => exact match_var.match_var_not_local he hte hc
  -- temps
  · intro id v hle
    obtain ⟨⟨tv, htle, hvinj⟩, hlift⟩ := h.me_temps id v hle
    exact ⟨⟨tv, htle, Values.val_inject_incr _ _ _ _ hincr hvinj⟩, hlift⟩
  -- mapped
  · intro id b' ty hte
    obtain ⟨b, hj, he⟩ := h.me_mapped id b' ty hte
    exact ⟨b, hincr b b' 0 hj, he⟩
  -- flat
  · intro id b' ty b delta hte hj'
    have hr := h.me_trange id b' ty hte
    have heq := target_stable b b' delta hj' hr
    have hj : j b = some (b', delta) := by rw [← heq]; exact hj'
    exact h.me_flat id b' ty b delta hte hj

/-! Invariance by external call -/

theorem match_envs_extcall :
    ∀ f cenv e le m lo hi te tle tlo thi tm f' m',
    match_envs f cenv e le m lo hi te tle tlo thi →
    Mem.unchanged_on (Events.loc_unmapped f) m m' →
    inject_incr f f' →
    Events.inject_separated f f' m tm →
    Ple hi (Mem.nextblock m) → Ple thi (Mem.nextblock tm) →
    match_envs f' cenv e le m' lo hi te tle tlo thi := by
  intro j cenv e le m lo hi te tle tlo thi tm j' m' h hunchanged hincr hsep hhi hthi
  apply match_envs_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ h
  · intro b chunk v hj _ hload
    exact Mem.load_unchanged_on _ _ _ _ _ _ _ hunchanged (fun _ _ => hj) hload
  · exact hincr
  · intro b ⟨_hlo, hbhi⟩
    cases hj : j b with
    | some bd =>
        rcases bd with ⟨b', delta⟩
        exact hincr b b' delta hj
    | none =>
        cases hj' : j' b with
        | none => rfl
        | some bd =>
            rcases bd with ⟨b', delta⟩
            exact absurd (Nat.lt_of_lt_of_le hbhi hhi) (hsep b b' delta hj hj').1
  · intro b b' delta hj' ⟨_hlo, hbhi⟩
    cases hj : j b with
    | some bd =>
        rcases bd with ⟨b'', delta'⟩
        have hsame := hincr b b'' delta' hj
        rw [hj'] at hsame
        cases hsame
        exact hj'
    | none =>
        exact absurd (Nat.lt_of_lt_of_le hbhi hthi) (hsep b b' delta hj hj').2

/-! Properties of values resulting from a cast -/

theorem val_casted_load_result :
    ∀ v ty chunk,
    val_casted v ty → access_mode ty = By_value chunk →
    Val.load_result chunk v = v := by
  intro v ty chunk h hmode
  cases h with
  | @val_casted_int sz sg attr n hcast =>
      cases sz <;> cases sg <;>
        simp [access_mode] at hmode <;> subst chunk <;>
        simp [Val.load_result, cast_int_int] at hcast ⊢
      all_goals try { simpa using congrArg Vint hcast }
      all_goals
        have hn : n = 0 ∨ n = 1 := by
          split at hcast
          · rename_i hz
            exact .inl (by simpa [Int.eq, Wrd.eq, Int.zero, Wrd.zero] using hz)
          · exact .inr hcast.symm
        rcases hn with rfl | rfl <;> rfl
  | val_casted_float => simp [access_mode] at hmode; subst chunk; rfl
  | val_casted_single => simp [access_mode] at hmode; subst chunk; rfl
  | val_casted_long => simp [access_mode] at hmode; subst chunk; rfl
  | val_casted_ptr_ptr =>
      simp only [access_mode, AST.Mptr] at hmode
      cases hp : Archi.ptr64 <;> simp [hp] at hmode ⊢ <;> subst chunk <;>
        simp [Val.load_result, hp]
  | val_casted_int_ptr hp =>
      simp [access_mode, AST.Mptr, hp] at hmode
      subst chunk
      rfl
  | val_casted_ptr_int hp =>
      simp [access_mode] at hmode
      subst chunk
      simp [Val.load_result, hp]
  | val_casted_long_ptr hp =>
      simp [access_mode, AST.Mptr, hp] at hmode
      subst chunk
      rfl
  | val_casted_ptr_long hp =>
      simp [access_mode] at hmode
      subst chunk
      simp [Val.load_result, hp]
  | val_casted_struct => simp [access_mode] at hmode
  | val_casted_union => simp [access_mode] at hmode
  | val_casted_void => simp [access_mode] at hmode

theorem val_casted_inject :
    ∀ f v v' ty,
    Val.inject f v v' → val_casted v ty → val_casted v' ty := by
  intro f v v' ty hinj hcasted
  cases hinj <;> cases hcasted <;> first | assumption | constructor <;> assumption

theorem forall2_val_casted_inject :
    ∀ f vl vl', Val.inject_list f vl vl' →
    ∀ tyl, list_forall2 val_casted vl tyl → list_forall2 val_casted vl' tyl := by
  intro f vl vl' h
  induction h with
  | inject_list_nil => intro tyl F; cases F; exact .list_forall2_nil
  | inject_list_cons hv _ ih =>
      intro tyl F
      cases F with
      | list_forall2_cons _ _ _ _ h1 h2 =>
          exact .list_forall2_cons _ _ _ _ (val_casted_inject _ _ _ _ hv h1) (ih _ h2)

inductive val_casted_list : List val → List type → Prop where
  | vcl_nil :
      val_casted_list [] []
  | vcl_cons {v1 vl ty1 tyl} :
      val_casted v1 ty1 → val_casted_list vl tyl →
      val_casted_list (v1 :: vl) (ty1 :: tyl)

theorem val_casted_list_params :
    ∀ params vl,
    val_casted_list vl (type_of_params params) →
    list_forall2 val_casted vl (List.map Prod.snd params) := by
  intro params
  induction params with
  | nil => intro vl h; cases h; exact .list_forall2_nil
  | cons a params ih =>
      intro vl h
      obtain ⟨id, ty⟩ := a
      cases h with
      | vcl_cons h1 h2 => exact .list_forall2_cons _ _ _ _ h1 (ih _ h2)

/-! Correctness of `make_cast` -/

theorem make_cast_correct :
    ∀ e le m a v1 tto v2,
    eval_expr tge e le m a v1 →
    sem_cast v1 (typeof a) tto m = some v2 →
    eval_expr tge e le m (make_cast a tto) v2 := by
  intro e le m a v toTy out heval hcast
  have hfull : eval_expr tge e le m (Ecast a toTy) out :=
    .eval_Ecast a toTy v out heval hcast
  unfold make_cast
  split <;> try exact hfull
  all_goals
    unfold sem_cast at hcast
    split at hcast <;> try contradiction
    all_goals cases v <;> simp_all [Archi.ptr64, cast_int_int]

/-! Debug annotations. -/

theorem cast_typeconv :
    ∀ v ty m,
    val_casted v ty →
    sem_cast v ty (typeconv ty) m = some v := by
  intro v ty m h
  cases h with
  | @val_casted_int sz sg attr n hcast =>
      cases sz <;> cases sg <;> simp_all [sem_cast, classify_cast, typeconv, remove_attributes, change_attributes, Archi.ptr64, cast_int_int]
  | val_casted_float => simp [sem_cast, classify_cast, typeconv, remove_attributes, change_attributes]
  | val_casted_single => simp [sem_cast, classify_cast, typeconv, remove_attributes, change_attributes]
  | val_casted_long => simp [sem_cast, classify_cast, typeconv, remove_attributes, change_attributes, Archi.ptr64]
  | val_casted_ptr_ptr => simp [sem_cast, classify_cast, typeconv, remove_attributes, change_attributes]
  | val_casted_int_ptr hp => simp [sem_cast, classify_cast, typeconv, remove_attributes, change_attributes, hp]
  | val_casted_ptr_int hp => simp [sem_cast, classify_cast, typeconv, remove_attributes, change_attributes, hp]
  | val_casted_long_ptr hp => simp [sem_cast, classify_cast, typeconv, remove_attributes, change_attributes, hp]
  | val_casted_ptr_long hp => simp [sem_cast, classify_cast, typeconv, remove_attributes, change_attributes, hp]
  | val_casted_struct => simp [sem_cast, classify_cast, typeconv, remove_attributes, change_attributes]
  | val_casted_union => simp [sem_cast, classify_cast, typeconv, remove_attributes, change_attributes]
  | val_casted_void => simp [sem_cast, classify_cast, typeconv, remove_attributes, change_attributes]

theorem step_Sdebug_temp :
    ∀ f id ty k e le m v,
    (le ! id) = some v →
    val_casted v ty →
    step2 tge S (State f (Sdebug_temp id ty) k e le m)
           Events.E0 (State f Sskip k e le m) := by
  intro f id ty k e le m v hle hcast
  unfold Sdebug_temp
  apply step.step_builtin (vargs := [v]) (vres := Vundef)
  · exact .eval_Econs _ _ _ _ _ _ _ (.eval_Etempvar _ _ _ hle) (cast_typeconv _ _ _ hcast)
      .eval_Enil
  · exact .extcall_debug_sem_intro _ _

theorem step_Sdebug_var :
    ∀ f id ty k e le m b,
    (e ! id) = some (b, ty) →
    step2 tge S (State f (Sdebug_var id ty) k e le m)
           Events.E0 (State f Sskip k e le m) := by
  intro f id ty k e le m b he
  unfold Sdebug_var
  apply step.step_builtin (vargs := [Vptr b Ptrofs.zero]) (vres := Vundef)
  · refine .eval_Econs _ _ _ _ (Vptr b Ptrofs.zero) _ _ ?_ ?_ .eval_Enil
    · exact .eval_Eaddrof _ _ _ _ (.eval_Evar_local _ _ _ he)
    · simp [sem_cast, classify_cast, Clight.typeof, remove_attributes, change_attributes]
  · exact .extcall_debug_sem_intro _ _

theorem step_Sset_debug :
    ∀ f id ty a k e le m v v',
    eval_expr tge e le m a v →
    sem_cast v (typeof a) ty m = some v' →
    plus (fun g => step2 g S) tge (State f (Sset_debug id ty a) k e le m)
                Events.E0 (State f Sskip k e (PTree.set id v' le) m) := by
  intro f id ty a k e le m v v' heval hcast
  have H1 : ∀ k, step2 tge S (State f (Sset id (make_cast a ty)) k e le m)
                             Events.E0 (State f Sskip k e (PTree.set id v' le) m) := by
    intro k
    exact step.step_set _ _ _ _ _ _ _ _ (make_cast_correct _ _ _ _ _ _ _ heval hcast)
  unfold Sset_debug
  cases hd : Compopts.debug () with
  | true =>
    -- Lean: the port's `Compopts.debug` is `false` (the exporters run without `-g`).
    simp [Compopts.debug] at hd
  | false =>
      simp only [Bool.false_eq_true, if_false]
      exact plus_one _ _ _ _ (H1 _)

theorem step_add_debug_vars :
    ∀ f s e le m vars k,
    (∀ id ty, (id, ty) ∈ vars → ∃ b, (e ! id) = some (b, ty)) →
    star (fun g => step2 g S) tge (State f (add_debug_vars vars s) k e le m)
                Events.E0 (State f s k e le m) := by
  intro f s e le m vars k H
  unfold add_debug_vars
  cases hd : Compopts.debug () with
  | true =>
      simp only [if_true]
      induction vars with
      | nil => exact star_refl _
      | cons a vars ih =>
          obtain ⟨id, ty⟩ := a
          obtain ⟨b, TE⟩ := H id ty (by simp)
          simp only [List.foldr_cons, add_debug_var]
          refine star_left _ _ _ _ _ _ _ (step.step_seq _ _ _ _ _ _ _) ?_ (by rfl)
          refine star_left _ _ _ _ _ _ _ (step_Sdebug_var S _ _ _ _ _ _ _ _ TE) ?_ (by rfl)
          refine star_left _ _ _ _ _ _ _ (step.step_skip_seq _ _ _ _ _ _) ?_ (by rfl)
          exact ih (fun id ty h => H id ty (by simp [h]))
  | false =>
      exact star_refl _

theorem bind_parameter_temps_inv :
    ∀ id params args le le',
    bind_parameter_temps params args le = some le' →
    ¬ id ∈ var_names params →
    (le' ! id) = (le ! id) := by
  intro id params
  induction params with
  | nil =>
      intro args le le' hbind _
      cases args <;> simp [bind_parameter_temps] at hbind
      subst le'
      rfl
  | cons hd params ih =>
      intro args le le' hbind hnot
      rcases hd with ⟨id', ty⟩
      cases args with
      | nil => simp [bind_parameter_temps] at hbind
      | cons v args =>
          simp only [bind_parameter_temps] at hbind
          have hne : id ≠ id' := by
            intro heq
            subst id'
            exact hnot (by simp [var_names])
          have hnotTail : id ∉ var_names params := by
            intro hin
            exact hnot (by
              simp only [var_names, List.map_cons, List.mem_cons]
              exact .inr hin)
          rw [ih args _ _ hbind hnotTail, Maps.PTree.gso _ _ _ _ hne]

theorem step_add_debug_params :
    ∀ f s k e le m params vl le1,
    list_norepet (var_names params) →
    list_forall2 val_casted vl (List.map Prod.snd params) →
    bind_parameter_temps params vl le1 = some le →
    star (fun g => step2 g S) tge (State f (add_debug_params params s) k e le m)
                Events.E0 (State f s k e le m) := by
  intro f s k e le m params vl le1 NR CAST BIND
  unfold add_debug_params
  cases hd : Compopts.debug () with
  | true =>
    -- Lean: the port's `Compopts.debug` is `false` (the exporters run without `-g`).
    simp [Compopts.debug] at hd
  | false =>
      exact star_refl _

/-! Preservation by assignment to lifted variable. -/

/-- Lean: memory-facing kernel of preservation by assignment to a lifted variable.
The two load premises are exactly the consequences supplied by
`load_store_same` and `load_store_other`; keeping them explicit lets the
environment invariant remain independent of the byte-level store proof. -/
private theorem match_envs_assign_lifted_of_loads
    {j : meminj} {cenv : compilenv}
    {e te : env} {le tle : temp_env} {m m' : Mem.mem} {lo hi tlo thi : block}
    {id : AST.ident} {b : block} {ty : type} {v tv : val}
    (h : match_envs j cenv e le m lo hi te tle tlo thi)
    (henv : e.get id = some (b, ty))
    (hlifted : cenv.mem id = true)
    (hvinj : Val.inject j v tv)
    (load_same : ∀ chunk, access_mode ty = .By_value chunk →
      Mem.load chunk m' b 0 = some v)
    (load_other : ∀ id' b' ty' chunk x,
      id' ≠ id → e.get id' = some (b', ty') →
      Mem.load chunk m b' 0 = some x → Mem.load chunk m' b' 0 = some x) :
    match_envs j cenv e le m' lo hi te (tle.set id tv) tlo thi := by
  refine
    { me_vars := ?_
      me_temps := ?_
      me_inj := h.me_inj
      me_range := h.me_range
      me_trange := h.me_trange
      me_mapped := h.me_mapped
      me_flat := h.me_flat
      me_incr := h.me_incr
      me_tincr := h.me_tincr }
  · intro id'
    by_cases heq : id' = id
    · subst id'
      cases hv : h.me_vars id with
      | match_var_lifted b' ty' chunk x tx he hte hc hj hmode hload htle hx =>
          rw [henv] at he
          cases he
          have hpos : 1 ≤ id := PTree.get_pos henv
          exact .match_var_lifted b ty chunk v tv henv hte hlifted hj hmode
            (load_same chunk hmode) (Maps.PTree.gss _ hpos tv tle) (hvinj)
      | match_var_not_lifted b' ty' tb he hte hc hj =>
          simp [hlifted] at hc
      | match_var_not_local he hte hc =>
          rw [henv] at he
          contradiction
    · cases hv : h.me_vars id' with
      | match_var_lifted b' ty' chunk x tx he hte hc hj hmode hload htle hx =>
          exact .match_var_lifted b' ty' chunk x tx he hte hc hj hmode
            (load_other id' b' ty' chunk x heq he hload)
            (by rw [Maps.PTree.gso _ _ _ _ heq]; exact htle) hx
      | match_var_not_lifted b' ty' tb he hte hc hj => exact .match_var_not_lifted b' ty' tb he hte hc hj
      | match_var_not_local he hte hc => exact .match_var_not_local he hte hc
  · intro id' x hget
    obtain ⟨⟨tx, htle, hinj⟩, hx⟩ := h.me_temps id' x hget
    by_cases heq : id' = id
    · subst id'
      have hpos : 1 ≤ id := PTree.get_pos hget
      have hundef : x = .Vundef := hx hlifted
      subst x
      exact ⟨⟨tv, Maps.PTree.gss _ hpos tv tle, .val_inject_undef tv⟩, hx⟩
    · exact ⟨⟨tx, by rw [Maps.PTree.gso _ _ _ _ heq]; exact htle, hinj⟩, hx⟩

theorem match_envs_assign_lifted :
    ∀ f cenv e le m lo hi te tle tlo thi b ty v m' id tv,
    match_envs f cenv e le m lo hi te tle tlo thi →
    (e ! id) = some (b, ty) →
    val_casted v ty →
    Val.inject f v tv →
    assign_loc ge ty m b Ptrofs.zero Full v m' →
    VSet.mem id cenv = true →
    match_envs f cenv e le m' lo hi te (PTree.set id tv tle) tlo thi := by
  intro j cenv e le m lo hi te tle tlo thi b ty v m' id tv h henv hcasted hvinj hassign hlifted
  have hloadResult : ∀ chunk, access_mode ty = By_value chunk → Val.load_result chunk v = v :=
    fun chunk hmode => val_casted_load_result v ty chunk hcasted hmode
  have hbyValue : ∃ chunk, access_mode ty = .By_value chunk := by
    cases hv : h.me_vars id with
    | match_var_lifted b' ty' chunk x tx hsource htarget hc hj hmode hload htemp hinj =>
        rw [henv] at hsource
        cases hsource
        exact ⟨chunk, hmode⟩
    | match_var_not_lifted b' ty' tb hsource htarget hc hj => simp [hlifted] at hc
    | match_var_not_local hsource htarget hc => rw [henv] at hsource; contradiction
  cases hassign with
  | assign_loc_value stored chunk m' hmode hstore =>
      apply match_envs_assign_lifted_of_loads h henv hlifted hvinj
      · intro chunk' hmode'
        rw [hmode] at hmode'
        cases hmode'
        change Mem.store chunk m b 0 v = some m' at hstore
        rw [← hloadResult chunk hmode]
        exact Mem.load_store_same hstore
      · intro id' b' ty' chunk' x hne henv' hload
        change Mem.store chunk m b 0 v = some m' at hstore
        rw [Mem.load_store_other hstore _ _ _ (Or.inl (h.me_inj id' b' ty' id b ty henv' henv hne))]
        exact hload
  | assign_loc_copy src ofs bytes m' hmode halignSrc halignDst hsep hload hstore =>
      obtain ⟨chunk, hby⟩ := hbyValue
      rw [hmode] at hby
      contradiction

/-! Preservation by assignment to a temporary -/

-- Lean: helper.
private theorem check_temp_not_lifted {cenv : compilenv} {id : AST.ident} {u : Unit}
    (h : check_temp cenv id = .OK u) : cenv.mem id = false := by
  unfold check_temp at h
  cases hm : cenv.mem id with
  | false => rfl
  | true => simp [hm] at h

theorem match_envs_set_temp :
    ∀ f cenv e le m lo hi te tle tlo thi id v tv x,
    match_envs f cenv e le m lo hi te tle tlo thi →
    Val.inject f v tv →
    check_temp cenv id = OK x →
    match_envs f cenv e (PTree.set id v le) m lo hi te (PTree.set id tv tle) tlo thi := by
  intro j cenv e le m lo hi te tle tlo thi id v tv u h hvinj hcheck
  have hc : cenv.mem id = false := check_temp_not_lifted hcheck
  refine
    { me_vars := ?_
      me_temps := ?_
      me_inj := h.me_inj
      me_range := h.me_range
      me_trange := h.me_trange
      me_mapped := h.me_mapped
      me_flat := h.me_flat
      me_incr := h.me_incr
      me_tincr := h.me_tincr }
  · intro id'
    cases hv : h.me_vars id' with
    | match_var_lifted b ty chunk x tx he hte hlift hj hmode hload htle hx =>
        have hne : id' ≠ id := by
          intro heq
          subst id'
          simp [hc] at hlift
        exact .match_var_lifted b ty chunk x tx he hte hlift hj hmode hload
          (by rw [Maps.PTree.gso _ _ _ _ hne]; exact htle) hx
    | match_var_not_lifted b ty b' he hte hnot hj =>
        exact .match_var_not_lifted b ty b' he hte hnot hj
    | match_var_not_local he hte hnot => exact .match_var_not_local he hte hnot
  · intro id' x hget
    by_cases heq : id' = id
    · subst id'
      have hpos : 1 ≤ id := PTree.get_pos hget
      rw [Maps.PTree.gss _ hpos _ _] at hget
      cases hget
      refine ⟨⟨tv, Maps.PTree.gss _ hpos tv tle, (hvinj)⟩, ?_⟩
      intro hlift
      simp [hc] at hlift
    · rw [Maps.PTree.gso _ _ _ _ heq] at hget ⊢
      exact h.me_temps id' x hget

theorem match_envs_set_opttemp :
    ∀ f cenv e le m lo hi te tle tlo thi optid v tv x,
    match_envs f cenv e le m lo hi te tle tlo thi →
    Val.inject f v tv →
    check_opttemp cenv optid = OK x →
    match_envs f cenv e (set_opttemp optid v le) m lo hi te (set_opttemp optid tv tle) tlo thi := by
  intro j cenv e le m lo hi te tle tlo thi optid v tv u h hvinj hcheck
  cases optid with
  | none => exact h
  | some id => exact match_envs_set_temp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hvinj hcheck

/-! Extensionality with respect to temporaries -/

theorem match_envs_temps_exten :
    ∀ f cenv e le m lo hi te tle tlo thi tle',
    match_envs f cenv e le m lo hi te tle tlo thi →
    (∀ id, (tle' ! id) = (tle ! id)) →
    match_envs f cenv e le m lo hi te tle' tlo thi := by
  intro j cenv e le m lo hi te tle tlo thi tle' h heq
  refine
    { me_vars := ?_
      me_temps := ?_
      me_inj := h.me_inj
      me_range := h.me_range
      me_trange := h.me_trange
      me_mapped := h.me_mapped
      me_flat := h.me_flat
      me_incr := h.me_incr
      me_tincr := h.me_tincr }
  · intro id
    cases hv : h.me_vars id with
    | match_var_lifted b ty chunk v tv hs ht hc hj hmode hl htl hi =>
        exact .match_var_lifted b ty chunk v tv hs ht hc hj hmode hl (by rw [heq]; exact htl) hi
    | match_var_not_lifted b ty b' hs ht hc hj => exact .match_var_not_lifted b ty b' hs ht hc hj
    | match_var_not_local hs ht hc => exact .match_var_not_local hs ht hc
  · intro id v hle
    obtain ⟨⟨tv, htle, hvinj⟩, hlift⟩ := h.me_temps id v hle
    exact ⟨⟨tv, by rw [heq]; exact htle, hvinj⟩, hlift⟩

/-! Invariance by assignment to an irrelevant temporary -/

theorem match_envs_change_temp :
    ∀ f cenv e le m lo hi te tle tlo thi id v,
    match_envs f cenv e le m lo hi te tle tlo thi →
    (le ! id) = none → VSet.mem id cenv = false →
    match_envs f cenv e le m lo hi te (PTree.set id v tle) tlo thi := by
  intro j cenv e le m lo hi te tle tlo thi id v h habsent hnotlifted
  refine
    { me_vars := ?_
      me_temps := ?_
      me_inj := h.me_inj
      me_range := h.me_range
      me_trange := h.me_trange
      me_mapped := h.me_mapped
      me_flat := h.me_flat
      me_incr := h.me_incr
      me_tincr := h.me_tincr }
  · intro id'
    cases hv : h.me_vars id' with
    | match_var_lifted b ty chunk x tx he hte hlift hj hmode hload htle hx =>
        have hne : id' ≠ id := by
          intro heq
          subst id'
          simp [hnotlifted] at hlift
        exact .match_var_lifted b ty chunk x tx he hte hlift hj hmode hload
          (by rw [Maps.PTree.gso _ _ _ _ hne]; exact htle) hx
    | match_var_not_lifted b ty b' he hte hc hj => exact .match_var_not_lifted b ty b' he hte hc hj
    | match_var_not_local he hte hc => exact .match_var_not_local he hte hc
  · intro id' x hget
    have hne : id' ≠ id := by
      intro heq
      subst id'
      rw [habsent] at hget
      contradiction
    obtain ⟨⟨tx, htle, hinj⟩, hlift⟩ := h.me_temps id' x hget
    exact ⟨⟨tx, by rw [Maps.PTree.gso _ _ _ _ hne]; exact htle, hinj⟩, hlift⟩

/-! Properties of `cenv_for`. -/

def cenv_for_gen (atk : VSet.t) (vars : List (AST.ident × type)) : compilenv :=
  List.foldr (add_local_variable atk) VSet.empty vars

-- Lean: `0 < id` (CONVENTIONS P3): the port's `VSet.add` is a `PTree.set`, defined on positive
-- keys.
theorem add_local_variable_charact :
    ∀ id, 0 < id → ∀ ty atk cenv id1,
    VSet.In id1 (add_local_variable atk (id, ty) cenv) ↔
    VSet.In id1 cenv ∨ ∃ chunk, access_mode ty = By_value chunk ∧ id = id1 ∧ VSet.mem id atk = false := by
  intro id hid ty atk cenv id1
  simp only [VSet.In, add_local_variable]
  cases hmode : access_mode ty with
  | By_value chunk =>
      dsimp only
      cases hatk : VSet.mem id atk with
      | true => simp
      | false =>
          simp only [Bool.false_eq_true, if_false]
          rw [VSet.mem_add_iff hid]
          constructor
          · rintro (h | h)
            · exact .inr ⟨chunk, rfl, h.symm, trivial⟩
            · exact .inl h
          · rintro (h | ⟨_, _, h, _⟩)
            · exact .inr h
            · exact .inl h.symm
  | By_reference | By_copy | By_nothing => simp [hmode]

-- Lean: the converse direction of `add_local_variable_charact` (the one the proofs use), without
-- the positivity premise.
private theorem mem_add_local_variable_domain {atk cenv : VSet} {id id' : AST.ident}
    {ty : type} (h : VSet.mem id' (add_local_variable atk (id, ty) cenv) = true) :
    VSet.mem id' cenv = true ∨ id = id' := by
  cases hmode : access_mode ty with
  | By_value chunk =>
      by_cases hatk : VSet.mem id atk = true
      · left
        simpa [add_local_variable, hmode, hatk] using h
      · have hadd : VSet.mem id' (VSet.add id cenv) = true := by
          simpa [add_local_variable, hmode, hatk] using h
        exact VSet.mem_add_domain hadd
  | By_reference | By_copy | By_nothing =>
      left
      simpa [add_local_variable, hmode] using h

theorem cenv_for_gen_domain :
    ∀ atk id vars, VSet.In id (cenv_for_gen atk vars) → id ∈ var_names vars := by
  intro atk id vars h
  induction vars with
  | nil => simp [VSet.In, cenv_for_gen, VSet.not_mem_empty] at h
  | cons hd tl ih =>
      rcases hd with ⟨id', ty⟩
      simp only [VSet.In, cenv_for_gen, List.foldr_cons] at h
      rcases mem_add_local_variable_domain h with htail | rfl
      · simp only [var_names, List.map_cons, List.mem_cons]
        exact .inr (ih htail)
      · simp [var_names]

theorem cenv_for_gen_by_value :
    ∀ atk id ty vars,
    (id, ty) ∈ vars →
    list_norepet (var_names vars) →
    VSet.In id (cenv_for_gen atk vars) →
    ∃ chunk, access_mode ty = By_value chunk := by
  intro atk id ty vars hin hnodup hmem
  induction vars with
  | nil => simp at hin
  | cons hd tl ih =>
      rcases hd with ⟨id', ty'⟩
      cases hnodup with
      | list_norepet_cons _ _ hnotin hnodup =>
      simp only [List.mem_cons] at hin
      rcases hin with heq | hin
      · have hid : id = id' := congrArg Prod.fst heq
        have hty : ty = ty' := congrArg Prod.snd heq
        subst id'; subst ty'
        cases hmode : access_mode ty with
        | By_value chunk => exact ⟨chunk, rfl⟩
        | By_reference | By_copy | By_nothing =>
            have htail : VSet.In id (cenv_for_gen atk tl) := by
              simpa [VSet.In, cenv_for_gen, add_local_variable, hmode] using hmem
            exact False.elim (hnotin (cenv_for_gen_domain _ _ _ htail))
      · apply ih hin hnodup
        unfold VSet.In cenv_for_gen at hmem
        simp only [List.foldr_cons] at hmem
        rcases mem_add_local_variable_domain hmem with htail | heq
        · exact htail
        · exact False.elim (hnotin (by
            rw [heq]
            exact (show id ∈ var_names tl by
              simp only [var_names]
              exact List.mem_map_of_mem hin)))

theorem cenv_for_gen_compat :
    ∀ atk id vars,
    VSet.In id (cenv_for_gen atk vars) → VSet.mem id atk = false := by
  intro atk id vars h
  induction vars with
  | nil => simp [VSet.In, cenv_for_gen, VSet.not_mem_empty] at h
  | cons hd tl ih =>
      rcases hd with ⟨id', ty⟩
      unfold VSet.In cenv_for_gen at h
      simp only [List.foldr_cons] at h
      let tail := List.foldr (add_local_variable atk) VSet.empty tl
      change VSet.mem id (add_local_variable atk (id', ty) tail) = true at h
      cases hmode : access_mode ty with
      | By_value chunk =>
          have hadd : add_local_variable atk (id', ty) tail =
              if VSet.mem id' atk = true then tail else VSet.add id' tail := by
            simp [add_local_variable, hmode]
          rw [hadd] at h
          by_cases hatk : VSet.mem id' atk = true
          · have h' : VSet.mem id tail = true := by
              simpa only [hatk, if_pos] using h
            exact ih h'
          · have hadd : VSet.mem id (VSet.add id' tail) = true := by
              simpa [hatk] using h
            rcases VSet.mem_add_domain hadd with htail | heq
            · exact ih htail
            · have hatkFalse : VSet.mem id' atk = false := Bool.eq_false_iff.mpr hatk
              simpa [heq] using hatkFalse
      | By_reference | By_copy | By_nothing =>
          have hadd : add_local_variable atk (id', ty) tail = tail := by
            simp [add_local_variable, hmode]
          rw [hadd] at h
          exact ih h

/-! Compatibility between a compilation environment and an address-taken set. -/

def compat_cenv (atk : VSet.t) (cenv : compilenv) : Prop :=
  ∀ id, VSet.In id atk → VSet.In id cenv → False

theorem compat_cenv_for :
    ∀ f, compat_cenv (addr_taken_stmt f.fn_body) (cenv_for f) := by
  intro f id hatk hcenv
  have := cenv_for_gen_compat _ _ _ hcenv
  simp [VSet.In] at hatk
  simp [hatk] at this

theorem compat_cenv_union_l :
    ∀ atk1 atk2 cenv,
    compat_cenv (VSet.union atk1 atk2) cenv → compat_cenv atk1 cenv := by
  intro atk1 atk2 cenv h id hatk hcenv
  exact h id (VSet.mem_union_left hatk) hcenv

theorem compat_cenv_union_r :
    ∀ atk1 atk2 cenv,
    compat_cenv (VSet.union atk1 atk2) cenv → compat_cenv atk2 cenv := by
  intro atk1 atk2 cenv h id hatk hcenv
  exact h id (VSet.mem_union_right hatk) hcenv

theorem compat_cenv_empty :
    ∀ cenv, compat_cenv VSet.empty cenv := by
  intro cenv id h
  simp [VSet.In, VSet.not_mem_empty] at h

-- Rocq: Hint Resolve compat_cenv_union_l compat_cenv_union_r compat_cenv_empty: compat.

/-! Allocation and initialization of parameters -/

theorem alloc_variables_nextblock :
    ∀ (ge₀ : genv) e m vars e' m',
    alloc_variables ge₀ e m vars e' m' → Ple (Mem.nextblock m) (Mem.nextblock m') := by
  intro ge₀ e m vars e' m' h
  induction h with
  | alloc_variables_nil => exact Nat.le_refl _
  | alloc_variables_cons e m id ty vars m1 b1 m2 e2 halloc htail ih =>
      have hm1 : m1 = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).1 :=
        congrArg Prod.fst halloc.symm
      subst m1
      exact Nat.le_trans (by simp [nextblock_alloc']) ih


theorem alloc_variables_range :
    ∀ (ge₀ : genv) id b ty e m vars e' m',
    alloc_variables ge₀ e m vars e' m' →
    (e' ! id) = some (b, ty) →
    (e ! id) = some (b, ty) ∨ Ple (Mem.nextblock m) b ∧ Plt b (Mem.nextblock m') := by
  intro ge₀ id b ty e m vars e' m' h hget
  induction h with
  | alloc_variables_nil => exact Or.inl hget
  | alloc_variables_cons e m id0 ty0 vars m1 b1 m2 e2 halloc htail ih =>
      rcases ih hget with hold | hnew
      · by_cases hid : id = id0
        · subst id
          right
          have hb : b1 = m.nextblock := congrArg Prod.snd halloc.symm
          have hm1 : m1 = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty0)).1 :=
            congrArg Prod.fst halloc.symm
          subst m1
          have hidpos : 1 ≤ id0 := by
            cases id0 with
            | zero => rw [PTree.get_zero] at hold; contradiction
            | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
          rw [Maps.PTree.gss _ hidpos _ _] at hold
          have hpair := Option.some.inj hold
          have hb' : b1 = b := congrArg Prod.fst hpair
          subst b
          subst b1
          exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (by simp [nextblock_alloc'])
            (alloc_variables_nextblock _ _ _ _ _ _ htail)⟩
        · left
          rwa [Maps.PTree.gso _ _ _ _ hid] at hold
      · right
        have hm1 : m1 = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty0)).1 :=
          congrArg Prod.fst halloc.symm
        subst m1
        exact ⟨Nat.le_trans (by simp [nextblock_alloc']) hnew.1, hnew.2⟩


theorem alloc_variables_injective :
    ∀ (ge₀ : genv) id1 b1 ty1 id2 b2 ty2 e m vars e' m',
    alloc_variables ge₀ e m vars e' m' →
    ((e ! id1) = some (b1, ty1) → (e ! id2) = some (b2, ty2) → id1 ≠ id2 → b1 ≠ b2) →
    (∀ id b ty, (e ! id) = some (b, ty) → Plt b (Mem.nextblock m)) →
    ((e' ! id1) = some (b1, ty1) → (e' ! id2) = some (b2, ty2) → id1 ≠ id2 → b1 ≠ b2) := by
  intro ge₀ id₁ b₁ ty₁ id₂ b₂ ty₂ e m vars e' m' h hinj hrange
  induction h with
  | alloc_variables_nil => exact hinj
  | alloc_variables_cons e m id ty vars m1 fresh m2 e2 halloc htail ih =>
      have hm1 : m1 = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).1 :=
        congrArg Prod.fst halloc.symm
      have hfresh : fresh = m.nextblock := by
        simpa only [alloc_result'] using congrArg Prod.snd halloc.symm
      subst m1
      apply ih
      · intro hget₁ hget₂ hids
        by_cases h₁ : id₁ = id
        · subst id₁
          have hp : 1 ≤ id := PTree.get_pos hget₁
          rw [Maps.PTree.gss _ hp _ _] at hget₁
          have heq := Option.some.inj hget₁
          injection heq with hb _
          subst b₁
          by_cases h₂ : id₂ = id
          · exact False.elim (hids h₂.symm)
          · rw [Maps.PTree.gso _ _ _ _ h₂] at hget₂
            rw [hfresh]
            exact Nat.ne_of_gt (hrange id₂ b₂ ty₂ hget₂)
        · rw [Maps.PTree.gso _ _ _ _ h₁] at hget₁
          by_cases h₂ : id₂ = id
          · subst id₂
            have hp : 1 ≤ id := PTree.get_pos hget₂
            rw [Maps.PTree.gss _ hp _ _] at hget₂
            have heq := Option.some.inj hget₂
            injection heq with hb _
            subst b₂
            rw [hfresh]
            exact Nat.ne_of_lt (hrange id₁ b₁ ty₁ hget₁)
          · rw [Maps.PTree.gso _ _ _ _ h₂] at hget₂
            exact hinj hget₁ hget₂ hids
      · intro id' b ty' hget
        by_cases hid : id' = id
        · subst id'
          have hp : 1 ≤ id := PTree.get_pos hget
          rw [Maps.PTree.gss _ hp _ _] at hget
          have heq := Option.some.inj hget
          injection heq with hb _
          subst b
          simp [hfresh, nextblock_alloc']
        · rw [Maps.PTree.gso _ _ _ _ hid] at hget
          have hold := hrange id' b ty' hget
          simp only [nextblock_alloc']
          exact Nat.lt_trans hold (Nat.lt_succ_self _)
/-- Lean: the conclusion of `match_alloc_variables_gen`, as a structure. -/
private structure AllocVariablesFacts (cenv : compilenv)
    (ge₀ tge₀ : genv) (e : env) (m : Mem.mem)
    (vars : List (AST.ident × type)) (e' : env) (m' : Mem.mem)
    (j inj' : meminj) (te te' : env) (tm tm' : Mem.mem) : Prop where
  target_alloc : alloc_variables tge₀ te tm
    (remove_lifted cenv vars) te' tm'
  mem_inject : Mem.inject inj' m' tm'
  incr : inject_incr j inj'
  source_stable : ∀ b, Mem.validBlock m b = true → inj' b = j b
  target_stable : ∀ b b' delta, inj' b = some (b', delta) →
    Mem.validBlock tm b' = true → inj' b = j b
  fresh_target : ∀ id b b' ty delta, inj' b = some (b', delta) →
    Mem.validBlock tm b' = false → te'.get id = some (b', ty) →
    e'.get id = some (b, ty) ∧ delta = 0
  member : ∀ id ty, (id, ty) ∈ vars → 1 ≤ id →
    ∃ b, e'.get id = some (b, ty) ∧
      if cenv.mem id then te'.get id = te.get id ∧ inj' b = none
      else ∃ tb, te'.get id = some (tb, ty) ∧ inj' b = some (tb, 0)
  outside : ∀ id, id ∉ Clight.var_names vars →
    e'.get id = e.get id ∧ te'.get id = te.get id

private def AllocVariablesMatch (cenv : compilenv)
    (ge₀ tge₀ : genv) (e : env) (m : Mem.mem)
    (vars : List (AST.ident × type)) (e' : env) (m' : Mem.mem)
    (j : meminj) (te : env) (tm : Mem.mem) : Prop :=
  ∃ inj' te' tm', AllocVariablesFacts cenv ge₀ tge₀ e m vars e' m'
    j inj' te te' tm tm'

/- Lean: a variant of `match_alloc_variables` (generic environments, `te`'s blocks valid in `tm`,
the fresh blocks read off `te'`), used by `match_envs_alloc_variables`.
Inductive allocation coupling.  Lifted declarations allocate only on the
source side; retained declarations use `Mem.alloc_parallel_inject`. -/
private theorem match_alloc_variables_gen {ge₀ tge₀ : genv}
    (hce : tge₀.genv_cenv = ge₀.genv_cenv) {cenv : compilenv}
    {e e' te : env} {m m' tm : Mem.mem} {vars : List (AST.ident × type)}
    {j : meminj} (halloc : alloc_variables ge₀ e m vars e' m')
    (hnodup : (Clight.var_names vars).Nodup)
    (hinj : Mem.inject j m tm)
    (hteValid : ∀ id b ty, te.get id = some (b, ty) →
      Mem.validBlock tm b = true) :
    AllocVariablesMatch cenv ge₀ tge₀ e m vars e' m' j te tm := by
  induction halloc generalizing te tm j with
  | alloc_variables_nil e m =>
      refine ⟨j, te, tm, {
        target_alloc := .alloc_variables_nil te tm
        mem_inject := hinj
        incr := inject_incr_refl j
        source_stable := fun _ _ => rfl
        target_stable := fun _ _ _ _ _ => rfl
        fresh_target := by
          intro id b b' ty delta hj hb' _
          have := vb_iff.2 (hinj.mi_mappedblocks b b' delta hj)
          rw [hb'] at this
          contradiction
        member := by simp
        outside := by simp }⟩
  | alloc_variables_cons e m id ty vars m1 fresh m2 e2 hhead htail ih =>
      simp only [Clight.var_names, List.map_cons, List.nodup_cons] at hnodup
      have hm1 : m1 = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).1 :=
        congrArg Prod.fst hhead.symm
      have hfresh : fresh = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2 :=
        congrArg Prod.snd hhead.symm
      subst m1
      subst fresh
      by_cases hlift : cenv.mem id = true
      · obtain ⟨j1, hinj1, hincr1, hjnew, hjother⟩ :=
          Mem.alloc_left_unmapped_inject _ _ _ 0 (sizeof ge₀.genv_cenv ty)
            (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).1 (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2 hinj rfl
        obtain ⟨j', te', tm', r⟩ := ih hnodup.2 hinj1 hteValid (te := te)
        refine ⟨j', te', tm', {
          target_alloc := ?_
          mem_inject := r.mem_inject
          incr := inject_incr_trans _ _ _ hincr1 r.incr
          source_stable := ?_
          target_stable := ?_
          fresh_target := r.fresh_target
          member := ?_
          outside := ?_ }⟩
        · simpa [remove_lifted, hlift] using r.target_alloc
        · intro b hb
          rw [r.source_stable b (valid_block_alloc' m 0
            (sizeof ge₀.genv_cenv ty) hb)]
          apply hjother
          intro heq
          subst b
          have hf := fresh_block_alloc' m 0 (sizeof ge₀.genv_cenv ty)
          rw [hb] at hf
          contradiction
        · intro b b' delta hj hb'
          rw [r.target_stable b b' delta hj hb']
          by_cases heq : b = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2
          · subst b
            have hs := r.source_stable _ (valid_new_block' m 0
              (sizeof ge₀.genv_cenv ty))
            rw [hs, hjnew] at hj
            contradiction
          · exact hjother b heq
        · intro id' ty' hin hidpos
          simp only [List.mem_cons] at hin
          rcases hin with heq | hin
          · cases heq
            obtain ⟨he, ht⟩ := r.outside id hnodup.1
            refine ⟨(Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2, ?_, ?_⟩
            · rw [he]
              exact Maps.PTree.gss _ hidpos _ _
            · simp only [hlift, if_true]
              rw [r.outside id hnodup.1 |>.2]
              exact ⟨rfl, by
                rw [r.source_stable _ (valid_new_block' m 0
                  (sizeof ge₀.genv_cenv ty))]
                exact hjnew⟩
          · exact r.member id' ty' hin hidpos
        · intro id' hout
          have hne : id' ≠ id := by
            intro heq
            subst id'
            exact hout (by simp [Clight.var_names])
          have hout' : id' ∉ Clight.var_names vars := by
            intro hin
            exact hout (by
              simp only [Clight.var_names, List.map_cons, List.mem_cons]
              exact Or.inr hin)
          obtain ⟨he, ht⟩ := r.outside id' hout'
          exact ⟨by simpa [Maps.PTree.gso _ _ _ _ hne] using he, ht⟩
      · have hliftFalse : cenv.mem id = false := Bool.eq_false_iff.mpr hlift
        let tm1 := (Mem.alloc tm 0 (sizeof tge₀.genv_cenv ty)).1
        let tfresh := (Mem.alloc tm 0 (sizeof tge₀.genv_cenv ty)).2
        obtain ⟨j1, hinj1, hincr1, hjnew, hjother⟩ :=
          alloc_parallel_inject' hinj (lo1 := 0) (hi1 := sizeof ge₀.genv_cenv ty)
            (lo2 := 0) (hi2 := sizeof tge₀.genv_cenv ty) (Int.le_refl _)
            (by rw [hce]; exact Int.le_refl _)
        obtain ⟨j', te', tm', r⟩ := ih hnodup.2 hinj1
          (by
            intro id' b ty' hget
            by_cases hid : id' = id
            · subst id'
              have hipos : 1 ≤ id := PTree.get_pos hget
              rw [Maps.PTree.gss _ hipos _ _] at hget
              have hp := Option.some.inj hget
              have hb : tfresh = b := congrArg Prod.fst hp
              subst b
              exact valid_new_block' tm 0 (sizeof tge₀.genv_cenv ty)
            · rw [Maps.PTree.gso _ _ _ _ hid] at hget
              exact valid_block_alloc' tm 0 (sizeof tge₀.genv_cenv ty)
                (hteValid id' b ty' hget))
          (te := te.set id (tfresh, ty))
        refine ⟨j', te', tm', {
          target_alloc := ?_
          mem_inject := r.mem_inject
          incr := inject_incr_trans _ _ _ hincr1 r.incr
          source_stable := ?_
          target_stable := ?_
          fresh_target := ?_
          member := ?_
          outside := ?_ }⟩
        · simp only [remove_lifted, hliftFalse, Bool.not_false, List.filter_cons]
          exact .alloc_variables_cons te tm id ty (remove_lifted cenv vars)
            tm1 tfresh tm' te' rfl r.target_alloc
        · intro b hb
          rw [r.source_stable b (valid_block_alloc' m 0
            (sizeof ge₀.genv_cenv ty) hb)]
          apply hjother
          intro heq
          subst b
          have hf := fresh_block_alloc' m 0 (sizeof ge₀.genv_cenv ty)
          rw [hb] at hf
          contradiction
        · intro b b' delta hj hb'
          rw [r.target_stable b b' delta hj
            (valid_block_alloc' tm 0 (sizeof tge₀.genv_cenv ty) hb')]
          by_cases heq : b = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2
          · subst b
            have hp := r.target_stable _ b' delta hj
              (valid_block_alloc' tm 0 (sizeof tge₀.genv_cenv ty) hb')
            rw [hp, hjnew] at hj
            have hbEq : tfresh = b' := congrArg Prod.fst (Option.some.inj hj)
            subst b'
            have hf := fresh_block_alloc' tm 0 (sizeof tge₀.genv_cenv ty)
            rw [hb'] at hf
            contradiction
          · exact hjother b heq
        · intro qid b b' qty delta hj hb' hgetFinal
          by_cases heq : b' = tfresh
          · subst b'
            have hs := r.target_stable b tfresh delta hj
              (valid_new_block' tm 0 (sizeof tge₀.genv_cenv ty))
            rw [hs] at hj
            by_cases hb : b = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2
            · subst b
              rw [hjnew] at hj
              have hd : delta = 0 :=
                (congrArg Prod.snd (Option.some.inj hj)).symm
              have hqid : qid = id := by
                apply Classical.byContradiction
                intro hne
                rcases alloc_variables_range _ _ _ _ _ _ _ _ _ r.target_alloc hgetFinal with hold | hnew
                · rw [Maps.PTree.gso _ _ _ _ hne] at hold
                  have hv := hteValid qid tfresh qty hold
                  have hf := fresh_block_alloc' tm 0 (sizeof tge₀.genv_cenv ty)
                  rw [hv] at hf
                  contradiction
                · simp only [nextblock_alloc', tfresh,
                    alloc_result'] at hnew
                  exact (Nat.not_succ_le_self tm.nextblock hnew.1).elim
              subst qid
              have hidpos : 1 ≤ id := PTree.get_pos hgetFinal
              have ht := (r.outside id hnodup.1).2
              rw [ht, Maps.PTree.gss _ hidpos _ _] at hgetFinal
              have hqty : qty = ty :=
                (congrArg Prod.snd (Option.some.inj hgetFinal)).symm
              subst qty
              rw [(r.outside id hnodup.1).1]
              exact ⟨Maps.PTree.gss _ hidpos _ _, hd⟩
            · rw [hjother b hb] at hj
              have hvalid := vb_iff.2 (hinj.mi_mappedblocks b tfresh delta hj)
              have hf := fresh_block_alloc' tm 0 (sizeof tge₀.genv_cenv ty)
              rw [hvalid] at hf
              contradiction
          · apply r.fresh_target qid b b' qty delta hj
            unfold Mem.validBlock at hb' ⊢
            try simp only [nextblock_alloc']
            apply decide_eq_false_iff_not.mpr
            intro hlt
            have hle : b' ≤ tm.nextblock := Nat.lt_succ_iff.mp hlt
            have : b' ≠ tm.nextblock := by
              simpa only [tfresh, alloc_result'] using heq
            have hold : b' < tm.nextblock := Nat.lt_of_le_of_ne hle this
            have : decide (b' < tm.nextblock) = true := decide_eq_true hold
            rw [this] at hb'
            contradiction
            exact hgetFinal
        · intro id' ty' hin hidpos
          simp only [List.mem_cons] at hin
          rcases hin with heq | hin
          · cases heq
            obtain ⟨he, ht⟩ := r.outside id hnodup.1
            refine ⟨(Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2, ?_, ?_⟩
            · rw [he]
              exact Maps.PTree.gss _ hidpos _ _
            · simp only [hliftFalse]
              refine ⟨tfresh, ?_, ?_⟩
              · rw [ht]
                exact Maps.PTree.gss _ hidpos _ _
              · rw [r.source_stable _ (valid_new_block' m 0
                  (sizeof ge₀.genv_cenv ty))]
                exact hjnew
          · obtain ⟨b, he, hr⟩ := r.member id' ty' hin hidpos
            refine ⟨b, he, ?_⟩
            have hne : id' ≠ id := by
              intro heq
              subst id'
              exact hnodup.1 (by
                simpa only [Clight.var_names] using List.mem_map_of_mem hin)
            cases hc : cenv.mem id' with
            | true =>
                simp only [hc, if_true] at hr ⊢
                exact ⟨by simpa [Maps.PTree.gso _ _ _ _ hne] using hr.1, hr.2⟩
            | false =>
                simp only [hc] at hr ⊢
                exact hr
        · intro id' hout
          have hne : id' ≠ id := by
            intro heq
            subst id'
            exact hout (by simp [Clight.var_names])
          have hout' : id' ∉ Clight.var_names vars := by
            intro hin
            exact hout (by
              simp only [Clight.var_names, List.map_cons, List.mem_cons]
              exact Or.inr hin)
          obtain ⟨he, ht⟩ := r.outside id' hout'
          exact ⟨by simpa [Maps.PTree.gso _ _ _ _ hne] using he,
            by simpa [Maps.PTree.gso _ _ _ _ hne] using ht⟩


-- Lean: the conclusion of Rocq's `match_alloc_variables`, as a structure.
private structure AllocVariablesFactsR (cenv : compilenv)
    (ge₀ tge₀ : genv) (e : env) (m : Mem.mem)
    (vars : List (AST.ident × type)) (e' : env) (m' : Mem.mem)
    (j inj' : meminj) (te te' : env) (tm tm' : Mem.mem) : Prop where
  target_alloc : alloc_variables tge₀ te tm
    (remove_lifted cenv vars) te' tm'
  mem_inject : Mem.inject inj' m' tm'
  incr : inject_incr j inj'
  source_stable : ∀ b, Mem.validBlock m b = true → inj' b = j b
  target_stable : ∀ b b' delta, inj' b = some (b', delta) →
    Mem.validBlock tm b' = true → inj' b = j b
  fresh_target : ∀ b b' delta, inj' b = some (b', delta) →
    Mem.validBlock tm b' = false →
    ∃ id ty, e'.get id = some (b, ty) ∧ te'.get id = some (b', ty) ∧ delta = 0
  member : ∀ id ty, (id, ty) ∈ vars →
    ∃ b, e'.get id = some (b, ty) ∧
      if cenv.mem id then te'.get id = te.get id ∧ inj' b = none
      else ∃ tb, te'.get id = some (tb, ty) ∧ inj' b = some (tb, 0)
  outside : ∀ id, id ∉ Clight.var_names vars →
    e'.get id = e.get id ∧ te'.get id = te.get id

private def AllocVariablesMatchR (cenv : compilenv)
    (ge₀ tge₀ : genv) (e : env) (m : Mem.mem)
    (vars : List (AST.ident × type)) (e' : env) (m' : Mem.mem)
    (j : meminj) (te : env) (tm : Mem.mem) : Prop :=
  ∃ inj' te' tm', AllocVariablesFactsR cenv ge₀ tge₀ e m vars e' m'
    j inj' te te' tm tm'

-- Lean: `match_alloc_variables` for `List.Nodup` (the proof of `match_alloc_variables_gen`
-- with Rocq's clause on the fresh target blocks, under the positivity of the names).
private theorem match_alloc_variables_aux {ge₀ tge₀ : genv}
    (hce : tge₀.genv_cenv = ge₀.genv_cenv) {cenv : compilenv}
    {e e' te : env} {m m' tm : Mem.mem} {vars : List (AST.ident × type)}
    {j : meminj} (halloc : alloc_variables ge₀ e m vars e' m')
    (hnodup : (Clight.var_names vars).Nodup)
    (hinj : Mem.inject j m tm)
    (hpos : ∀ id, id ∈ Clight.var_names vars → 0 < id) :
    AllocVariablesMatchR cenv ge₀ tge₀ e m vars e' m' j te tm := by
  induction halloc generalizing te tm j with
  | alloc_variables_nil e m =>
      refine ⟨j, te, tm, {
        target_alloc := .alloc_variables_nil te tm
        mem_inject := hinj
        incr := inject_incr_refl j
        source_stable := fun _ _ => rfl
        target_stable := fun _ _ _ _ _ => rfl
        fresh_target := by
          intro b b' delta hj hb'
          have := vb_iff.2 (hinj.mi_mappedblocks b b' delta hj)
          rw [hb'] at this
          contradiction
        member := by simp
        outside := by simp }⟩
  | alloc_variables_cons e m id ty vars m1 fresh m2 e2 hhead htail ih =>
      simp only [Clight.var_names, List.map_cons, List.nodup_cons] at hnodup
      have hidpos : 1 ≤ id := hpos id (by simp [Clight.var_names])
      have hpos' : ∀ i, i ∈ Clight.var_names vars → 0 < i := fun i hi =>
        hpos i (by simp only [Clight.var_names, List.map_cons, List.mem_cons]; exact .inr hi)
      have hm1 : m1 = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).1 :=
        congrArg Prod.fst hhead.symm
      have hfresh : fresh = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2 :=
        congrArg Prod.snd hhead.symm
      subst m1
      subst fresh
      by_cases hlift : cenv.mem id = true
      · obtain ⟨j1, hinj1, hincr1, hjnew, hjother⟩ :=
          Mem.alloc_left_unmapped_inject _ _ _ 0 (sizeof ge₀.genv_cenv ty)
            (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).1 (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2 hinj rfl
        obtain ⟨j', te', tm', r⟩ := ih hnodup.2 hinj1 hpos' (te := te)
        refine ⟨j', te', tm', {
          target_alloc := ?_
          mem_inject := r.mem_inject
          incr := inject_incr_trans _ _ _ hincr1 r.incr
          source_stable := ?_
          target_stable := ?_
          fresh_target := r.fresh_target
          member := ?_
          outside := ?_ }⟩
        · simpa [remove_lifted, hlift] using r.target_alloc
        · intro b hb
          rw [r.source_stable b (valid_block_alloc' m 0
            (sizeof ge₀.genv_cenv ty) hb)]
          apply hjother
          intro heq
          subst b
          have hf := fresh_block_alloc' m 0 (sizeof ge₀.genv_cenv ty)
          rw [hb] at hf
          contradiction
        · intro b b' delta hj hb'
          rw [r.target_stable b b' delta hj hb']
          by_cases heq : b = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2
          · subst b
            have hs := r.source_stable _ (valid_new_block' m 0
              (sizeof ge₀.genv_cenv ty))
            rw [hs, hjnew] at hj
            contradiction
          · exact hjother b heq
        · intro id' ty' hin
          simp only [List.mem_cons] at hin
          rcases hin with heq | hin
          · cases heq
            obtain ⟨he, ht⟩ := r.outside id hnodup.1
            refine ⟨(Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2, ?_, ?_⟩
            · rw [he]
              exact Maps.PTree.gss _ hidpos _ _
            · simp only [hlift, if_true]
              rw [r.outside id hnodup.1 |>.2]
              exact ⟨rfl, by
                rw [r.source_stable _ (valid_new_block' m 0
                  (sizeof ge₀.genv_cenv ty))]
                exact hjnew⟩
          · exact r.member id' ty' hin
        · intro id' hout
          have hne : id' ≠ id := by
            intro heq
            subst id'
            exact hout (by simp [Clight.var_names])
          have hout' : id' ∉ Clight.var_names vars := by
            intro hin
            exact hout (by
              simp only [Clight.var_names, List.map_cons, List.mem_cons]
              exact Or.inr hin)
          obtain ⟨he, ht⟩ := r.outside id' hout'
          exact ⟨by simpa [Maps.PTree.gso _ _ _ _ hne] using he, ht⟩
      · have hliftFalse : cenv.mem id = false := Bool.eq_false_iff.mpr hlift
        let tm1 := (Mem.alloc tm 0 (sizeof tge₀.genv_cenv ty)).1
        let tfresh := (Mem.alloc tm 0 (sizeof tge₀.genv_cenv ty)).2
        obtain ⟨j1, hinj1, hincr1, hjnew, hjother⟩ :=
          alloc_parallel_inject' hinj (lo1 := 0) (hi1 := sizeof ge₀.genv_cenv ty)
            (lo2 := 0) (hi2 := sizeof tge₀.genv_cenv ty) (Int.le_refl _)
            (by rw [hce]; exact Int.le_refl _)
        obtain ⟨j', te', tm', r⟩ := ih hnodup.2 hinj1 hpos'
          (te := te.set id (tfresh, ty))
        refine ⟨j', te', tm', {
          target_alloc := ?_
          mem_inject := r.mem_inject
          incr := inject_incr_trans _ _ _ hincr1 r.incr
          source_stable := ?_
          target_stable := ?_
          fresh_target := ?_
          member := ?_
          outside := ?_ }⟩
        · simp only [remove_lifted, hliftFalse, Bool.not_false, List.filter_cons]
          exact .alloc_variables_cons te tm id ty (remove_lifted cenv vars)
            tm1 tfresh tm' te' rfl r.target_alloc
        · intro b hb
          rw [r.source_stable b (valid_block_alloc' m 0
            (sizeof ge₀.genv_cenv ty) hb)]
          apply hjother
          intro heq
          subst b
          have hf := fresh_block_alloc' m 0 (sizeof ge₀.genv_cenv ty)
          rw [hb] at hf
          contradiction
        · intro b b' delta hj hb'
          rw [r.target_stable b b' delta hj
            (valid_block_alloc' tm 0 (sizeof tge₀.genv_cenv ty) hb')]
          by_cases heq : b = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2
          · subst b
            have hp := r.target_stable _ b' delta hj
              (valid_block_alloc' tm 0 (sizeof tge₀.genv_cenv ty) hb')
            rw [hp, hjnew] at hj
            have hbEq : tfresh = b' := congrArg Prod.fst (Option.some.inj hj)
            subst b'
            have hf := fresh_block_alloc' tm 0 (sizeof tge₀.genv_cenv ty)
            rw [hb'] at hf
            contradiction
          · exact hjother b heq
        · intro b b' delta hj hb'
          by_cases heq : b' = tfresh
          · subst b'
            have hs := r.target_stable b tfresh delta hj
              (valid_new_block' tm 0 (sizeof tge₀.genv_cenv ty))
            rw [hs] at hj
            by_cases hb : b = (Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2
            · subst b
              rw [hjnew] at hj
              have hd : delta = 0 :=
                (congrArg Prod.snd (Option.some.inj hj)).symm
              refine ⟨id, ty, ?_, ?_, hd⟩
              · rw [(r.outside id hnodup.1).1]
                exact Maps.PTree.gss _ hidpos _ _
              · rw [(r.outside id hnodup.1).2]
                exact Maps.PTree.gss _ hidpos _ _
            · rw [hjother b hb] at hj
              have hvalid := vb_iff.2 (hinj.mi_mappedblocks b tfresh delta hj)
              have hf := fresh_block_alloc' tm 0 (sizeof tge₀.genv_cenv ty)
              rw [hvalid] at hf
              contradiction
          · apply r.fresh_target b b' delta hj
            unfold Mem.validBlock at hb' ⊢
            try simp only [nextblock_alloc']
            apply decide_eq_false_iff_not.mpr
            intro hlt
            have hle : b' ≤ tm.nextblock := Nat.lt_succ_iff.mp hlt
            have : b' ≠ tm.nextblock := by
              simpa only [tfresh, alloc_result'] using heq
            have hold : b' < tm.nextblock := Nat.lt_of_le_of_ne hle this
            have : decide (b' < tm.nextblock) = true := decide_eq_true hold
            rw [this] at hb'
            contradiction
        · intro id' ty' hin
          simp only [List.mem_cons] at hin
          rcases hin with heq | hin
          · cases heq
            obtain ⟨he, ht⟩ := r.outside id hnodup.1
            refine ⟨(Mem.alloc m 0 (sizeof ge₀.genv_cenv ty)).2, ?_, ?_⟩
            · rw [he]
              exact Maps.PTree.gss _ hidpos _ _
            · simp only [hliftFalse]
              refine ⟨tfresh, ?_, ?_⟩
              · rw [ht]
                exact Maps.PTree.gss _ hidpos _ _
              · rw [r.source_stable _ (valid_new_block' m 0
                  (sizeof ge₀.genv_cenv ty))]
                exact hjnew
          · obtain ⟨b, he, hr⟩ := r.member id' ty' hin
            refine ⟨b, he, ?_⟩
            have hne : id' ≠ id := by
              intro heq
              subst id'
              exact hnodup.1 (by
                simpa only [Clight.var_names] using List.mem_map_of_mem hin)
            cases hc : cenv.mem id' with
            | true =>
                simp only [hc, if_true] at hr ⊢
                exact ⟨by simpa [Maps.PTree.gso _ _ _ _ hne] using hr.1, hr.2⟩
            | false =>
                simp only [hc] at hr ⊢
                exact hr
        · intro id' hout
          have hne : id' ≠ id := by
            intro heq
            subst id'
            exact hout (by simp [Clight.var_names])
          have hout' : id' ∉ Clight.var_names vars := by
            intro hin
            exact hout (by
              simp only [Clight.var_names, List.map_cons, List.mem_cons]
              exact Or.inr hin)
          obtain ⟨he, ht⟩ := r.outside id' hout'
          exact ⟨by simpa [Maps.PTree.gso _ _ _ _ hne] using he,
            by simpa [Maps.PTree.gso _ _ _ _ hne] using ht⟩


-- Lean: the bridge between Coqlib's `list_norepet` and Lean core's `List.Nodup`.
private theorem list_norepet_nodup {A : Type} {xs : List A}
    (h : list_norepet xs) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
      cases h with
      | list_norepet_cons _ _ hn ht =>
          exact .cons (fun y hy heq => hn (by simpa [heq] using hy)) (ih ht)

-- Lean: positivity premise on the declared names (P3): Rocq's clauses `exists b, e'!id = ...` and
-- `exists id ty, e'!id = Some (b, ty) /\ ...` are false for a variable named `0`, which
-- `PTree.set` ignores (e.g. `vars = [(0, ty)]` not lifted, `e` empty: the fresh block of `0` is
-- in no environment).
include TRANSF in
theorem match_alloc_variables :
    ∀ cenv e m vars e' m',
    alloc_variables ge e m vars e' m' →
    ∀ j tm te,
    (∀ id, id ∈ var_names vars → 0 < id) →
    list_norepet (var_names vars) →
    Mem.inject j m tm →
    ∃ j' te' tm',
        alloc_variables tge te tm (remove_lifted cenv vars) te' tm'
    ∧ Mem.inject j' m' tm'
    ∧ inject_incr j j'
    ∧ (∀ b, Mem.valid_block m b → j' b = j b)
    ∧ (∀ b b' delta, j' b = some (b', delta) → Mem.valid_block tm b' → j' b = j b)
    ∧ (∀ b b' delta, j' b = some (b', delta) → ¬ Mem.valid_block tm b' →
         ∃ id ty, (e' ! id) = some (b, ty) ∧ (te' ! id) = some (b', ty) ∧ delta = 0)
    ∧ (∀ id ty, (id, ty) ∈ vars →
        ∃ b,
            (e' ! id) = some (b, ty)
         ∧ if VSet.mem id cenv
           then (te' ! id) = (te ! id) ∧ j' b = none
           else ∃ tb, (te' ! id) = some (tb, ty) ∧ j' b = some (tb, 0))
    ∧ (∀ id, id ∉ var_names vars → (e' ! id) = (e ! id) ∧ (te' ! id) = (te ! id)) := by
  intro cenv e m vars e' m' halloc j tm te hpos hnorepet hinj
  obtain ⟨j', te', tm', r⟩ := match_alloc_variables_aux (comp_env_preserved TRANSF)
    (cenv := cenv) (te := te) halloc (list_norepet_nodup hnorepet) hinj
    hpos
  refine ⟨j', te', tm', r.target_alloc, r.mem_inject, r.incr,
    fun b hb => r.source_stable b (decide_eq_true hb),
    fun b b' delta hj hb' => r.target_stable b b' delta hj (decide_eq_true hb'),
    fun b b' delta hj hb' => r.fresh_target b b' delta hj (decide_eq_false hb'),
    r.member, r.outside⟩

theorem alloc_variables_load :
    ∀ e m vars e' m',
    alloc_variables ge e m vars e' m' →
    ∀ chunk b ofs v,
    Mem.load chunk m b ofs = some v →
    Mem.load chunk m' b ofs = some v := by
  intro e m vars e' m' h chunk b ofs v hload
  induction h with
  | alloc_variables_nil => exact hload
  | alloc_variables_cons e m id ty vars m1 b1 m2 e2 halloc htail ih =>
      exact ih (Mem.load_alloc_other halloc _ _ _ _ hload)


theorem sizeof_by_value :
    ∀ ty chunk,
    access_mode ty = By_value chunk → size_chunk chunk ≤ sizeof ge ty := by
  intro ty chunk hmode
  cases ty with
  | Tvoid => simp [access_mode] at hmode
  | Tint sz sg attr =>
      cases sz <;> cases sg <;> simp [access_mode] at hmode <;>
        cases hmode <;> simp [sizeof, size_chunk]
  | Tlong sg attr => cases hmode; simp [sizeof, size_chunk]
  | Tfloat sz attr => cases sz <;> simp [access_mode] at hmode <;>
      cases hmode <;> simp [sizeof, size_chunk]
  | Tpointer ty attr =>
      cases hmode
      simp [sizeof, size_chunk, AST.Mptr, Archi.ptr64]
  | Tarray ty n attr => simp [access_mode] at hmode
  | Tfunction args res cc => simp [access_mode] at hmode
  | Tstruct id attr => simp [access_mode] at hmode
  | Tunion id attr => simp [access_mode] at hmode


def env_initial_value (e : env) (m : Mem.mem) :=
  ∀ id b ty chunk,
  (e ! id) = some (b, ty) → access_mode ty = By_value chunk → Mem.load chunk m b 0 = some Vundef


theorem alloc_variables_initial_value :
    ∀ e m vars e' m',
    alloc_variables ge e m vars e' m' →
    env_initial_value e m →
    env_initial_value e' m' := by
  intro e m vars e' m' h hinit
  induction h with
  | alloc_variables_nil => exact hinit
  | alloc_variables_cons e m id ty vars m1 b1 m2 e2 halloc htail ih =>
      refine ih ?_
      intro id' b ty' chunk hget hmode
      by_cases hid : id' = id
      · subst id'
        have hpos : 1 ≤ id := PTree.get_pos hget
        rw [Maps.PTree.gss _ hpos _ _] at hget
        have hp := Option.some.inj hget
        cases hp
        exact Mem.load_alloc_same' halloc _ _ (Int.le_refl _)
          (by simpa using sizeof_by_value _ _ hmode) (Int.dvd_zero _)
      · rw [Maps.PTree.gso _ _ _ _ hid] at hget
        exact Mem.load_alloc_other halloc _ _ _ _ (hinit id' b ty' chunk hget hmode)


-- Lean: `0 < id` (CONVENTIONS P3): `PTree.set` ignores the key 0.
theorem create_undef_temps_charact :
    ∀ id, 0 < id → ∀ ty vars, (id, ty) ∈ vars → ((create_undef_temps vars) ! id) = some Vundef := by
  intro id hid ty vars hin
  induction vars with
  | nil => contradiction
  | cons hd tail ih =>
      rcases hd with ⟨id', ty'⟩
      simp only [List.mem_cons] at hin
      rcases hin with heq | hin
      · cases heq
        simp [create_undef_temps, Maps.PTree.gss _ (show 1 ≤ id from hid) _ _]
      · by_cases heq : id = id'
        · subst id'
          simp [create_undef_temps, Maps.PTree.gss _ (show 1 ≤ id from hid) _ _]
        · simp [create_undef_temps, Maps.PTree.gso _ _ _ _ heq, ih hin]


theorem create_undef_temps_inv :
    ∀ vars id v, ((create_undef_temps vars) ! id) = some v → v = Vundef ∧ id ∈ var_names vars := by
  intro vars id v hget
  induction vars with
  | nil => simp [create_undef_temps, PTree.empty, PTree.get_zero,
      PTree.get] at hget
  | cons hd tail ih =>
      rcases hd with ⟨id', ty'⟩
      simp only [create_undef_temps] at hget
      by_cases hid : id = id'
      · subst id'
        have hipos : 1 ≤ id := PTree.get_pos hget
        rw [Maps.PTree.gss _ hipos _ _] at hget
        injection hget with hv
        exact ⟨hv.symm, by simp [Clight.var_names]⟩
      · rw [Maps.PTree.gso _ _ _ _ hid] at hget
        obtain ⟨hv, hin⟩ := ih hget
        refine ⟨hv, ?_⟩
        simp only [Clight.var_names, List.map_cons, List.mem_cons]
        exact Or.inr hin


theorem create_undef_temps_exten :
    ∀ id l1 l2,
    (id ∈ var_names l1 ↔ id ∈ var_names l2) →
    ((create_undef_temps l1) ! id) = ((create_undef_temps l2) ! id) := by
  intro id vars₁ vars₂ hvars
  cases h₁ : (create_undef_temps vars₁).get id with
  | none =>
      cases h₂ : (create_undef_temps vars₂).get id with
      | none => rfl
      | some v =>
          obtain ⟨rfl, hin₂⟩ := create_undef_temps_inv _ _ _ h₂
          obtain ⟨⟨id', ty⟩, hinTy, hid⟩ := List.mem_map.mp hin₂
          change id' = id at hid
          subst id'
          have hin₁ : id ∈ Clight.var_names vars₁ := hvars.mpr hin₂
          obtain ⟨⟨id', ty⟩, hinTy, hid⟩ := List.mem_map.mp hin₁
          change id' = id at hid
          subst id'
          have hpos : 1 ≤ id := PTree.get_pos h₂
          rw [create_undef_temps_charact _ hpos _ _ hinTy] at h₁
          contradiction
  | some v =>
      obtain ⟨rfl, hin₁⟩ := create_undef_temps_inv _ _ _ h₁
      obtain ⟨⟨id', ty⟩, hinTy, hid⟩ := List.mem_map.mp (hvars.mp hin₁)
      change id' = id at hid
      subst id'
      exact (create_undef_temps_charact _ (PTree.get_pos h₁) _ _ hinTy).symm


theorem var_names_app :
    ∀ vars1 vars2, var_names (vars1 ++ vars2) = var_names vars1 ++ var_names vars2 := by
  intro vars1 vars2
  exact List.map_append

theorem filter_app :
    ∀ {A : Type} (f : A → Bool) l1 l2,
    List.filter f (l1 ++ l2) = List.filter f l1 ++ List.filter f l2 := by
  intro A f l1 l2
  exact List.filter_append ..

theorem filter_charact :
    ∀ {A : Type} (f : A → Bool) x l,
    x ∈ List.filter f l ↔ x ∈ l ∧ f x = true := by
  intro A f x l
  exact List.mem_filter

theorem filter_norepet :
    ∀ {A : Type} (f : A → Bool) l,
    list_norepet l → list_norepet (List.filter f l) := by
  intro A f l h
  induction h with
  | list_norepet_nil => exact .list_norepet_nil
  | list_norepet_cons hd tl hnotin _ ih =>
      simp only [List.filter_cons]
      split
      · exact .list_norepet_cons _ _ (fun hin => hnotin ((List.mem_filter.mp hin).1)) ih
      · exact ih

theorem filter_map :
    ∀ {A B : Type} (f : A → B) (pa : A → Bool) (pb : B → Bool),
    (∀ a, pb (f a) = pa a) →
    ∀ l, List.map f (List.filter pa l) = List.filter pb (List.map f l) := by
  intro A B f pa pb H l
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filter_cons, List.map_cons, H]
      split <;> simp [ih]



-- Lean: helper.
private theorem mem_addLifted_iff {id : AST.ident} {ty : type} {cenv : compilenv}
    {vars temps : List (AST.ident × type)} :
    (id, ty) ∈ add_lifted cenv vars temps ↔
      ((id, ty) ∈ vars ∧ cenv.mem id = true) ∨ (id, ty) ∈ temps := by
  simp [add_lifted]




theorem create_undef_temps_lifted :
    ∀ id f,
    ¬ id ∈ var_names (fn_params f) →
    ((create_undef_temps (add_lifted (cenv_for f) (fn_vars f) (fn_temps f))) ! id) =
    ((create_undef_temps (add_lifted (cenv_for f) (fn_params f ++ fn_vars f) (fn_temps f))) ! id) := by
  intro id f hnot
  apply create_undef_temps_exten
  constructor
  · intro hin
    obtain ⟨⟨id', ty⟩, hdecl, hid⟩ := List.mem_map.mp hin
    change id' = id at hid
    subst id'
    rw [mem_addLifted_iff] at hdecl
    apply List.mem_map.mpr
    refine ⟨(id, ty), ?_, rfl⟩
    rw [mem_addLifted_iff]
    rcases hdecl with ⟨hinv, hmem⟩ | hint
    · exact .inl ⟨by simp [hinv], hmem⟩
    · exact .inr hint
  · intro hin
    obtain ⟨⟨id', ty⟩, hdecl, hid⟩ := List.mem_map.mp hin
    change id' = id at hid
    subst id'
    rw [mem_addLifted_iff] at hdecl
    apply List.mem_map.mpr
    refine ⟨(id, ty), ?_, rfl⟩
    rw [mem_addLifted_iff]
    rcases hdecl with ⟨hin, hmem⟩ | hint
    · simp only [List.mem_append] at hin
      rcases hin with hinp | hinv
      · exact False.elim (hnot (List.mem_map.mpr ⟨(id, ty), hinp, rfl⟩))
      · exact .inl ⟨hinv, hmem⟩
    · exact .inr hint

theorem vars_and_temps_properties :
    ∀ cenv params vars temps,
    list_norepet (var_names params ++ var_names vars) →
    list_disjoint (var_names params) (var_names temps) →
    list_norepet (var_names params)
    ∧ list_norepet (var_names (remove_lifted cenv (params ++ vars)))
    ∧ list_disjoint (var_names params) (var_names (add_lifted cenv vars temps)) := by
  intro cenv params vars temps H H0
  rw [list_norepet_app] at H
  obtain ⟨A, B, C⟩ := H
  refine ⟨A, ?_, ?_⟩
  · unfold remove_lifted var_names
    rw [filter_map Prod.fst _ (fun a => !(VSet.mem a cenv)) (fun _ => rfl)]
    apply filter_norepet
    rw [List.map_append]
    exact (list_norepet_app _ _).mpr ⟨A, B, C⟩
  · unfold add_lifted
    rw [var_names_app]
    intro x y hx hy
    rw [List.mem_append] at hy
    rcases hy with hy | hy
    · unfold var_names at hy
      obtain ⟨⟨y', ty⟩, hin, rfl⟩ := List.mem_map.mp hy
      rw [filter_charact] at hin
      exact C x y' hx (List.mem_map_of_mem (f := Prod.fst) hin.1)
    · exact H0 x y hx hy


-- Lean: Rocq's `match_envs_alloc_variables` without a positivity premise, its last clause (`te!id`
-- on the non-lifted variables) asking `0 < id` (CONVENTIONS P3: `PTree.set` ignores the key 0).
-- The function-entry simulation (`simulateInternalFunction`) uses this form: the names of a
-- Lean `Clight` function are not known to be positive, and that clause is not used there.
include TRANSF in
private theorem match_envs_alloc_variables_np :
    ∀ cenv m vars e m' temps j tm,
    alloc_variables ge empty_env m vars e m' →
    list_norepet (var_names vars) →
    Mem.inject j m tm →
    (∀ id ty, (id, ty) ∈ vars → VSet.mem id cenv = true →
                       ∃ chunk, access_mode ty = By_value chunk) →
    (∀ id, VSet.mem id cenv = true → id ∈ var_names vars) →
    ∃ j', ∃ te, ∃ tm',
       alloc_variables tge empty_env tm (remove_lifted cenv vars) te tm'
    ∧ match_envs j' cenv e (create_undef_temps temps) m' (Mem.nextblock m) (Mem.nextblock m')
                          te (create_undef_temps (add_lifted cenv vars temps))
                          (Mem.nextblock tm) (Mem.nextblock tm')
    ∧ Mem.inject j' m' tm'
    ∧ inject_incr j j'
    ∧ (∀ b, Mem.valid_block m b → j' b = j b)
    ∧ (∀ b b' delta, j' b = some (b', delta) → Mem.valid_block tm b' → j' b = j b)
    ∧ (∀ id ty, (id, ty) ∈ vars → 0 < id → VSet.mem id cenv = false →
         ∃ b, (te ! id) = some (b, ty)) := by
  intro cenv m vars e m' temps j tm halloc hnorepet hinj hbyValue hdomain
  have hce : (genv.genv_cenv tge) = (genv.genv_cenv ge) := comp_env_preserved TRANSF
  have hnodup : (var_names vars).Nodup := list_norepet_nodup hnorepet
  obtain ⟨j', te, tm', hmatch⟩ := match_alloc_variables_gen hce halloc hnodup hinj
    (by
      intro id b ty hget
      simp [empty_env, PTree.empty, PTree.get] at hget)
    (te := empty_env)
  refine ⟨j', te, tm', hmatch.target_alloc, ?_, hmatch.mem_inject,
    hmatch.incr, fun b hb => hmatch.source_stable b (vb_iff.2 hb),
    fun b b' delta hj hb => hmatch.target_stable b b' delta hj (vb_iff.2 hb), ?_⟩
  rotate_left
  · intro id ty hin hidpos hc
    obtain ⟨b, _, hm⟩ := hmatch.member id ty hin hidpos
    simp only [hc] at hm
    obtain ⟨tb, hte, _⟩ := hm
    exact ⟨tb, hte⟩
  have hinitial : env_initial_value e m' :=
    alloc_variables_initial_value _ _ _ _ _ halloc (by
      intro id b ty chunk hget
      simp [empty_env, PTree.empty, PTree.get] at hget)
  refine {
    me_vars := ?_
    me_temps := ?_
    me_inj := fun id₁ b₁ ty₁ id₂ b₂ ty₂ => alloc_variables_injective _ id₁ b₁ ty₁ id₂ b₂ ty₂ _ _ _ _ _
      halloc
      (by
        intro hget
        simp [empty_env, PTree.empty, PTree.get] at hget)
      (by
        intro id b ty hget
        simp [empty_env, PTree.empty, PTree.get] at hget)
    me_range := ?_
    me_trange := ?_
    me_mapped := ?_
    me_flat := ?_
    me_incr := alloc_variables_nextblock _ _ _ _ _ _ halloc
    me_tincr := alloc_variables_nextblock _ _ _ _ _ _ hmatch.target_alloc }
  · intro id
    by_cases hidpos : 1 ≤ id
    · by_cases hin : id ∈ Clight.var_names vars
      · unfold Clight.var_names at hin
        obtain ⟨⟨id', ty⟩, hdecl, hid⟩ := List.mem_map.mp hin
        simp only at hid
        subst id'
        obtain ⟨b, he, hm⟩ := hmatch.member id ty hdecl hidpos
        cases hc : cenv.mem id with
        | true =>
            simp only [hc, if_true] at hm
            obtain ⟨chunk, hmode⟩ := hbyValue id ty hdecl hc
            exact .match_var_lifted b ty chunk .Vundef .Vundef he
              (by simpa [empty_env, PTree.empty, PTree.get_zero,
                PTree.get] using hm.1)
              hc hm.2 hmode (hinitial id b ty chunk he hmode)
              (create_undef_temps_charact _ hidpos _ _
                (show (id, ty) ∈ add_lifted cenv vars temps by
                  rw [mem_addLifted_iff]
                  exact Or.inl ⟨hdecl, hc⟩))
              (.val_inject_undef _)
        | false =>
            simp only [hc] at hm
            obtain ⟨tb, hte, hjb⟩ := hm
            exact .match_var_not_lifted b ty tb he hte hc hjb
      · obtain ⟨he, hte⟩ := hmatch.outside id hin
        have hc : cenv.mem id = false := by
          cases hc : cenv.mem id with
          | false => rfl
          | true => exact False.elim (hin (hdomain id hc))
        exact .match_var_not_local
          (by simpa [empty_env, PTree.empty, PTree.get_zero,
            PTree.get] using he)
          (by simpa [empty_env, PTree.empty, PTree.get_zero,
            PTree.get] using hte) hc
    · have hid : id = 0 := Nat.eq_zero_of_not_pos hidpos
      subst id
      exact .match_var_not_local (by simp [PTree.get_zero]) (by simp [PTree.get_zero])
        (by
          change (PTree.get 0 (show PTree Unit from cenv)).isSome = false
          rw [PTree.get_zero]
          rfl)
  · intro id v hget
    obtain ⟨hv, hin⟩ := create_undef_temps_inv _ _ _ hget
    subst v
    unfold Clight.var_names at hin
    obtain ⟨⟨id', ty⟩, hdecl, hid⟩ := List.mem_map.mp hin
    simp only at hid
    subst id'
    have hpos := PTree.get_pos hget
    refine ⟨⟨.Vundef, create_undef_temps_charact _ hpos ty _ ?_, .val_inject_undef _⟩, ?_⟩
    · rw [mem_addLifted_iff]
      exact Or.inr hdecl
    · intro _
      rfl
  · intro id b ty hget
    rcases alloc_variables_range _ _ _ _ _ _ _ _ _ halloc hget with hold | hnew
    · simp [empty_env, PTree.empty,
        PTree.get] at hold
    · exact hnew
  · intro id b ty hget
    rcases alloc_variables_range _ _ _ _ _ _ _ _ _ hmatch.target_alloc hget with hold | hnew
    · simp [empty_env, PTree.empty,
        PTree.get] at hold
    · exact hnew
  · intro id tb ty hget
    by_cases hin : id ∈ Clight.var_names vars
    · unfold Clight.var_names at hin
      obtain ⟨⟨id', ty'⟩, hdecl, hid⟩ := List.mem_map.mp hin
      simp only at hid
      subst id'
      obtain ⟨b, he, hm⟩ := hmatch.member id ty' hdecl (PTree.get_pos hget)
      cases hc : cenv.mem id with
      | true =>
          simp only [hc, if_true] at hm
          rw [hget] at hm
          simp [empty_env, PTree.empty,
            PTree.get] at hm
      | false =>
          simp only [hc] at hm
          obtain ⟨tb', hget', hj⟩ := hm
          rw [hget] at hget'
          have hp := Option.some.inj hget'
          have hb : tb = tb' := congrArg Prod.fst hp
          have hty : ty = ty' := congrArg Prod.snd hp
          subst tb'
          subst ty'
          exact ⟨b, hj, he⟩
    · obtain ⟨_, hte⟩ := hmatch.outside id hin
      rw [hget] at hte
      simp [empty_env, PTree.empty,
        PTree.get] at hte
  · intro id tb ty b delta hget hj
    have hrange := alloc_variables_range _ _ _ _ _ _ _ _ _ hmatch.target_alloc hget
    rcases hrange with hold | hnew
    · simp [empty_env, PTree.empty,
        PTree.get] at hold
    · have hnotvalid : Mem.validBlock tm tb = false := by
        unfold Mem.validBlock
        exact decide_eq_false_iff_not.mpr (Nat.not_lt_of_ge hnew.1)
      exact hmatch.fresh_target id b tb ty delta hj hnotvalid hget

-- Lean: positivity premise on the declared names (P3), as in `match_alloc_variables`: Rocq's
-- last clause `exists b, te!id = Some(b, ty)` is false for a variable named `0`.
include TRANSF in
theorem match_envs_alloc_variables :
    ∀ cenv m vars e m' temps j tm,
    alloc_variables ge empty_env m vars e m' →
    (∀ id, id ∈ var_names vars → 0 < id) →
    list_norepet (var_names vars) →
    Mem.inject j m tm →
    (∀ id ty, (id, ty) ∈ vars → VSet.mem id cenv = true →
                       ∃ chunk, access_mode ty = By_value chunk) →
    (∀ id, VSet.mem id cenv = true → id ∈ var_names vars) →
    ∃ j', ∃ te, ∃ tm',
       alloc_variables tge empty_env tm (remove_lifted cenv vars) te tm'
    ∧ match_envs j' cenv e (create_undef_temps temps) m' (Mem.nextblock m) (Mem.nextblock m')
                          te (create_undef_temps (add_lifted cenv vars temps))
                          (Mem.nextblock tm) (Mem.nextblock tm')
    ∧ Mem.inject j' m' tm'
    ∧ inject_incr j j'
    ∧ (∀ b, Mem.valid_block m b → j' b = j b)
    ∧ (∀ b b' delta, j' b = some (b', delta) → Mem.valid_block tm b' → j' b = j b)
    ∧ (∀ id ty, (id, ty) ∈ vars → VSet.mem id cenv = false →
         ∃ b, (te ! id) = some (b, ty)) := by
  intro cenv m vars e m' temps j tm halloc hpos hnorepet hinj hbyValue hdomain
  obtain ⟨j', te, tm', A, B, C, D, E, F, G⟩ :=
    match_envs_alloc_variables_np TRANSF cenv m vars e m' temps j tm halloc hnorepet hinj
      hbyValue hdomain
  exact ⟨j', te, tm', A, B, C, D, E, F, fun id ty hin hc =>
    G id ty hin (hpos id (List.mem_map_of_mem (f := Prod.fst) hin)) hc⟩

-- Lean: loads from blocks other than the assigned one are unaffected by `assign_loc` (the last
-- conjunct of `assign_loc_inject`, also used by `store_params_correct` and `match_cont_assign_loc`).
private theorem load_assign_loc_other {ce : composite_env} {ty : type} {m m' : Mem.mem}
    {stored : block} {ofs : Ptrofs} {bf : bitfield} {v : val}
    (ha : assign_loc ce ty m stored ofs bf v m')
    {b : block} {chunk : AST.memory_chunk} {loadOfs : Int} {loaded : val}
    (hl : Mem.load chunk m b loadOfs = some loaded) (hne : b ≠ stored) :
    Mem.load chunk m' b loadOfs = some loaded := by
  rw [← hl]
  cases ha with
  | assign_loc_value v storeChunk m' hmode hs =>
      exact Mem.load_store_other hs _ _ _ (.inl hne)
  | assign_loc_copy src sofs bytes m' hmode ha₁ ha₂ hd hload hstore =>
      exact Mem.load_storebytes_other hstore _ _ _ (.inl hne)
  | assign_loc_bitfield sz sg pos width v m' out hs =>
      cases hs with
      | store_bitfield_intro sz sg₁ attr sg pos width m addr c n m' hp hwws hc hsg hload hstore =>
          exact Mem.load_store_other hstore _ _ _ (.inl hne)

include TRANSF in
theorem assign_loc_inject :
    ∀ f ty m loc ofs bf v m' tm loc' ofs' v',
    assign_loc ge ty m loc ofs bf v m' →
    Val.inject f (Vptr loc ofs) (Vptr loc' ofs') →
    Val.inject f v v' →
    Mem.inject f m tm →
    ∃ tm',
       assign_loc tge ty tm loc' ofs' bf v' tm'
    ∧ Mem.inject f m' tm'
    ∧ (∀ b chunk v,
        f b = none → Mem.load chunk m b 0 = some v → Mem.load chunk m' b 0 = some v) := by
  intro f ty m loc ofs bf v m' tm loc' ofs' v' ha haddr hv hinj
  have hce := comp_env_preserved TRANSF
  have hother : ∀ b, f b = none → b ≠ loc := by
    intro b hb heq
    subst heq
    cases haddr with
    | inject_ptr _ _ _ _ _ hmap _ => rw [hb] at hmap; cases hmap
  have H : ∀ {b chunk o v0}, Mem.load chunk m b o = some v0 → b ≠ loc →
      Mem.load chunk m' b o = some v0 := fun hl hne => load_assign_loc_other ha hl hne
  cases ha with
  | assign_loc_value v chunk m' hmode hs =>
      -- by value
      obtain ⟨tm', A, B⟩ := Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ hinj hs haddr hv
      exact ⟨tm', by rw [hce]; exact .assign_loc_value _ _ _ hmode A, B,
        fun b _ _ hb hl => H hl (hother b hb)⟩
  | assign_loc_copy bsrc osrc bytes m' hmode halSrc halDst hdisj hload hstore =>
      -- by copy
      cases haddr with
      | inject_ptr _ _ bdst' _ delta hmd hod =>
      cases hv with
      | inject_ptr _ _ bsrc' _ sdelta hms hos =>
      subst hod hos
      by_cases hsz : sizeof (genv.genv_cenv ge) ty = 0
      · -- special case size = 0
        have hbytes : bytes = [] := by
          rw [Mem.loadbytes_empty m bsrc (Ptrofs.unsigned osrc) _ (by omega)] at hload
          cases hload; rfl
        subst hbytes
        obtain ⟨tm', SB⟩ := Mem.range_perm_storebytes tm loc'
          (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) []
          (by intro x hx; simp only [List.length_nil] at hx; omega)
        refine ⟨tm', ?_, Mem.storebytes_empty_inject _ _ _ _ _ _ _ _ _ hinj hstore SB,
          fun b _ _ hb hl => H hl (hother b hb)⟩
        rw [hce]
        exact .assign_loc_copy _ _ [] tm' hmode (fun h => absurd hsz (by omega))
          (fun h => absurd hsz (by omega)) (by rw [hsz]; right; right; omega)
          (Mem.loadbytes_empty _ _ _ _ (by omega)) SB
      · -- general case size > 0
        have LEN := Mem.loadbytes_length _ _ _ _ _ hload
        have SZPOS : sizeof (genv.genv_cenv ge) ty > 0 := by
          have := sizeof_pos (genv.genv_cenv ge) ty
          omega
        have RPSRC : Mem.range_perm m bsrc (Ptrofs.unsigned osrc)
            (Ptrofs.unsigned osrc + sizeof (genv.genv_cenv ge) ty) .Cur .Nonempty :=
          Mem.range_perm_implies _ _ _ _ _ _ _ (Mem.loadbytes_range_perm _ _ _ _ _ hload)
            (.perm_any_N _)
        have RPDST : Mem.range_perm m loc (Ptrofs.unsigned ofs)
            (Ptrofs.unsigned ofs + sizeof (genv.genv_cenv ge) ty) .Cur .Nonempty := by
          have h := Mem.storebytes_range_perm hstore
          rw [LEN, Int.toNat_of_nonneg (by omega)] at h
          exact Mem.range_perm_implies _ _ _ _ _ _ _ h (.perm_any_N _)
        have PSRC : Mem.perm m bsrc (Ptrofs.unsigned osrc) .Cur .Nonempty :=
          RPSRC _ ⟨Int.le_refl _, by omega⟩
        have PDST : Mem.perm m loc (Ptrofs.unsigned ofs) .Cur .Nonempty :=
          RPDST _ ⟨Int.le_refl _, by omega⟩
        have EQ1 := Mem.address_inject _ _ _ _ _ _ _ _ hinj PSRC hms
        have EQ2 := Mem.address_inject _ _ _ _ _ _ _ _ hinj PDST hmd
        obtain ⟨bytes2, A, B⟩ := Mem.loadbytes_inject _ _ _ _ _ _ _ _ _ hinj hload hms
        obtain ⟨tm', C, D⟩ := Mem.storebytes_mapped_inject _ _ _ _ _ _ _ _ _ _ hinj hstore hmd B
        refine ⟨tm', ?_, D, fun b _ _ hb hl => H hl (hother b hb)⟩
        rw [hce]
        refine .assign_loc_copy _ _ bytes2 tm' hmode ?_ ?_ ?_ (by rw [EQ1]; exact A)
          (by rw [EQ2]; exact C)
        · intro _
          rw [EQ1]
          exact Mem.aligned_area_inject _ _ _ _ _ _ _ _ _ hinj (alignof_blockcopy_1248 _ _) SZPOS
            (sizeof_alignof_blockcopy_compat _ _) RPSRC (halSrc SZPOS) hms
        · intro _
          rw [EQ2]
          exact Mem.aligned_area_inject _ _ _ _ _ _ _ _ _ hinj (alignof_blockcopy_1248 _ _) SZPOS
            (sizeof_alignof_blockcopy_compat _ _) RPDST (halDst SZPOS) hmd
        · rw [EQ1, EQ2]
          exact Mem.disjoint_or_equal_inject _ _ _ _ _ _ _ _ _ _ _ _ hinj hms hmd
            (Mem.range_perm_max _ _ _ _ _ _ RPSRC) (Mem.range_perm_max _ _ _ _ _ _ RPDST) SZPOS hdisj
  | assign_loc_bitfield sz sg pos width v m' out hbit =>
      -- bitfield
      cases hbit with
      | store_bitfield_intro sz sg₁ attr sg pos width m addr c n m' hpos hws hcar hsg hld hst =>
          obtain ⟨vc', LD', INJ⟩ := Mem.loadv_inject _ _ _ _ _ _ _ hinj hld haddr
          cases INJ
          cases hv
          obtain ⟨tm', A, B⟩ :=
            Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ hinj hst haddr (.inject_int _)
          refine ⟨tm', ?_, B, fun b _ _ hb hl => H hl (hother b hb)⟩
          rw [hce]
          exact .assign_loc_bitfield _ _ _ _ _ _ _
            (.store_bitfield_intro _ _ _ _ _ _ _ _ _ _ _ hpos hws hcar hsg LD' A)

theorem assign_loc_nextblock :
    ∀ (ge₀ : composite_env) ty m b ofs bf v m',
    assign_loc ge₀ ty m b ofs bf v m' → Mem.nextblock m' = Mem.nextblock m := by
  intro ge₀ ty m b ofs bf v m' ha
  cases ha with
  | assign_loc_value v chunk m' hmode hs => exact Mem.nextblock_store hs
  | assign_loc_copy src sofs bytes m' hmode ha₁ ha₂ hd hl hs =>
      exact Mem.nextblock_storebytes hs
  | assign_loc_bitfield sz sg pos width v m' out hs =>
      cases hs with
      | store_bitfield_intro sz sg₁ attr sg pos width m addr c n m' hp hwws hc hsg hl hs =>
          exact Mem.nextblock_store hs


-- Lean: helper.
private theorem ptreeSetExisting {A : Type} {id : AST.ident} {v : A} {m : PTree A}
    (hget : m.get id = some v) : m.set id v = m := by
  induction id using Nat.strongRecOn generalizing m with
  | _ id ih =>
      rw [PTree.set.eq_def]
      by_cases hone : id ≤ 1
      · have hpos : 1 ≤ id := PTree.get_pos hget
        have hid : id = 1 := by omega
        subst id
        cases m <;> simp_all [PTree.get]
      · have hhalf : id / 2 < id := Nat.div_lt_self (by omega) (by omega)
        cases m with
        | Leaf => simp [PTree.get] at hget
        | Node l o r =>
            by_cases heven : id % 2 = 0
            · simp only [PTree.get, hone, if_false, heven, beq_iff_eq, if_true] at hget
              simp [hone, heven, ih (id / 2) hhalf hget]
            · have hodd : ¬id % 2 == 0 := by simpa only [beq_iff_eq]
              simp only [PTree.get, hone, if_false, hodd] at hget
              simp [hone, hodd, ih (id / 2) hhalf hget]


-- Lean: `store_params_correct` by induction on `bind_parameters`, with `List.Nodup` for
-- `list_norepet` and the statement generalized over the remaining arguments.
include TRANSF in
private theorem store_params_correct_aux
    {j : meminj} {f : Clight.function} {k : cont}
    {cenv : compilenv} {le : temp_env} {lo hi : block}
    {te : env} {tlo thi : block} {e : env} {m m' : Mem.mem}
    {params : List (AST.ident × type)} {args : List val}
    (hbind : bind_parameters ge e m params args m') :
    ∀ {s : Clight.statement} {tm : Mem.mem} {tle₁ tle₂ : temp_env}
      {targs : List val},
      (Clight.var_names params).Nodup →
      list_forall2 val_casted args (params.map Prod.snd) →
      Val.inject_list j args targs →
      match_envs j cenv e le m lo hi te tle₁ tlo thi →
      Mem.inject j m tm →
      (∀ id, id ∉ Clight.var_names params → tle₂.get id = tle₁.get id) →
      (∀ id, id ∈ Clight.var_names params → le.get id = none) →
      ∃ tle tm',
        star (fun g => step2 g S) tge
          (.State f (store_params cenv params s) k te tle tm) Events.E0
          (.State f s k te tle tm') ∧
        bind_parameter_temps params targs tle₂ = some tle ∧
        Mem.inject j m' tm' ∧
        match_envs j cenv e le m' lo hi te tle tlo thi ∧
        tm'.nextblock = tm.nextblock := by
  induction hbind with
  | bind_parameters_nil m =>
      intro s tm tle₁ tle₂ targs hn hcasted hinj henv hmem htle hle
      cases hinj
      refine ⟨tle₂, tm, star_refl _, rfl, hmem, ?_, rfl⟩
      exact match_envs_temps_exten _ _ _ _ _ _ _ _ _ _ _ _ henv (fun id => htle id (by simp [Clight.var_names]))
  | bind_parameters_cons m id ty params v args b m₁ m₂ hget hassign htail ih =>
      intro s tm tle₁ tle₂ targs hn hcasted hinj henv hmem htle hle
      cases hcasted with
      | list_forall2_cons _ _ _ _ hv hvs =>
        cases hinj with
        | inject_list_cons hinjv hinjargs =>
          rename_i tv targs
          simp only [Clight.var_names, List.map_cons, List.nodup_cons] at hn
          rcases hn with ⟨hnotin, hn⟩
          have hidmem : id ∈ Clight.var_names ((id, ty) :: params) := by
            simp [Clight.var_names]
          have hleId := hle id hidmem
          have hleTail : ∀ id', id' ∈ Clight.var_names params → le.get id' = none := by
            intro id' hin
            apply hle id'
            simp only [Clight.var_names, List.map_cons, List.mem_cons]
            exact .inr hin
          have hcastedTarget := val_casted_inject _ _ _ _ hinjv hv
          cases hlift : cenv.mem id with
          | true =>
              cases hvar : henv.me_vars id with
              | match_var_lifted sourceBlock sourceTy chunk old told hs ht hmemid hj hmode hload htemp holdinj =>
                  rw [hget] at hs
                  cases hs
                  have hmem₁ : Mem.inject j m₁ tm := by
                    cases hassign with
                    | assign_loc_value stored chunk' m₁ hmode' hstore =>
                        change Mem.store chunk' m b 0 v = some m₁ at hstore
                        exact Mem.store_unmapped_inject _ _ _ _ _ _ _ _ hmem hstore hj
                    | assign_loc_copy src ofs bytes m₁ hmode' ha hb hd hload hstore =>
                        rw [hmode] at hmode'
                        contradiction
                  have henv₁ := match_envs_assign_lifted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ henv hget hv
                    hinjv hassign hlift
                  have hpos : 1 ≤ id := PTree.get_pos hget
                  have htle' : ∀ id', id' ∉ Clight.var_names params →
                      (tle₂.set id tv).get id' = (tle₁.set id tv).get id' := by
                    intro id' hnot
                    by_cases heq : id' = id
                    · subst id'
                      simp [Maps.PTree.gss _ hpos _ _]
                    · rw [Maps.PTree.gso _ _ _ _ heq, Maps.PTree.gso _ _ _ _ heq]
                      apply htle id'
                      simp only [Clight.var_names, List.map_cons, List.mem_cons]
                      exact fun h => h.elim heq hnot
                  obtain ⟨tle, tm', hsteps, hbindTemps, hmem', henv', hnext⟩ :=
                    ih (s := s) (tm := tm) (tle₁ := tle₁.set id tv)
                      (tle₂ := tle₂.set id tv) (targs := targs)
                      hn hvs hinjargs henv₁ hmem₁ htle' hleTail
                  refine ⟨tle, tm', ?_, ?_, hmem', henv', hnext⟩
                  · simp only [store_params, hlift, if_true]
                    cases hnorm : Conventions1.parameter_needs_normalization (argtype_of_type ty) with
                    | false => simpa [hnorm] using hsteps
                    | true =>
                        have hfinal : tle.get id = some tv := by
                          rw [bind_parameter_temps_inv _ _ _ _ _ hbindTemps hnotin,
                            Maps.PTree.gss _ hpos _ _]
                        have hevalTemp : eval_expr tge te tle tm (.Etempvar id ty) tv :=
                          .eval_Etempvar id ty tv hfinal
                        have hevalCast : eval_expr tge te tle tm
                            (make_cast (.Etempvar id ty) ty) tv :=
                          make_cast_correct _ _ _ _ _ _ _ hevalTemp (cast_val_casted _ _ tm hcastedTarget)
                        have hsame : tle.set id tv = tle :=
                          ptreeSetExisting hfinal
                        refine star_trans (step := fun g => step2 g S) _ _ _ _ (star_three _ _ _ _ _ _ _ _ _
                            (step.step_seq f (.Sset id (make_cast (.Etempvar id ty) ty))
                              (store_params cenv params s) k te tle tm)
                            (step.step_set f id (make_cast (.Etempvar id ty) ty)
                              (.Kseq (store_params cenv params s) k) te tle tm tv
                              hevalCast)
                            (step.step_skip_seq f (store_params cenv params s) k te
                              (tle.set id tv) tm) rfl) _ _ _ ?_ rfl
                        rw [hsame]
                        exact hsteps
                  · simpa only [bind_parameter_temps] using hbindTemps
              | match_var_not_lifted sourceBlock sourceTy targetBlock hs ht hnot hj =>
                  simp [hlift] at hnot
              | match_var_not_local hs ht hnot =>
                  rw [hget] at hs
                  contradiction
          | false =>
              cases hvar : henv.me_vars id with
              | match_var_lifted sourceBlock sourceTy chunk old told hs ht hmemid hj hmode hload htemp holdinj =>
                  simp [hlift] at hmemid
              | match_var_not_lifted sourceBlock sourceTy targetBlock hs ht hmemid hj =>
                  rw [hget] at hs
                  cases hs
                  have hpos : 1 ≤ id := PTree.get_pos hget
                  have haddr : Val.inject j (.Vptr b Ptrofs.zero)
                      (.Vptr targetBlock Ptrofs.zero) :=
                    .inject_ptr b Ptrofs.zero targetBlock Ptrofs.zero 0 hj
                      (by simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr])
                  obtain ⟨tm₁, hassignTarget, hmem₁, _⟩ :=
                    assign_loc_inject TRANSF _ _ _ _ _ _ _ _ _ _ _ _ hassign haddr hinjv hmem
                  have hloads : ∀ source chunk loaded,
                      j source = none → lo ≤ source → source < hi →
                      Mem.load chunk m source 0 = some loaded →
                      Mem.load chunk m₁ source 0 = some loaded := by
                    intro source chunk loaded hunmapped hlo hhi hload'
                    apply load_assign_loc_other hassign hload'
                    intro heq
                    subst source
                    rw [hunmapped] at hj
                    contradiction
                  have henvMem := match_envs_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ henv
                    (fun b chunk v hb hr hl => hloads b chunk v hb hr.1 hr.2 hl) (inject_incr_refl j)
                    (by intros; rfl) (by intros; rfl)
                  have henv₁ := match_envs_change_temp _ _ _ _ _ _ _ _ _ _ _ _ tv henvMem hleId hlift
                  have htle' : ∀ id', id' ∉ Clight.var_names params →
                      (tle₂.set id tv).get id' = (tle₁.set id tv).get id' := by
                    intro id' hnot
                    by_cases heq : id' = id
                    · subst id'
                      simp [Maps.PTree.gss _ hpos _ _]
                    · rw [Maps.PTree.gso _ _ _ _ heq, Maps.PTree.gso _ _ _ _ heq]
                      apply htle id'
                      simp only [Clight.var_names, List.map_cons, List.mem_cons]
                      exact fun h => h.elim heq hnot
                  obtain ⟨tle, tm', hsteps, hbindTemps, hmem', henv', hnext⟩ :=
                    ih (s := s) (tm := tm₁) (tle₁ := tle₁.set id tv)
                      (tle₂ := tle₂.set id tv) (targs := targs)
                      hn hvs hinjargs henv₁ hmem₁ htle' hleTail
                  have hfinal : tle.get id = some tv := by
                    rw [bind_parameter_temps_inv _ _ _ _ _ hbindTemps hnotin,
                      Maps.PTree.gss _ hpos _ _]
                  have hevalLvalue : eval_lvalue tge te tle tm (.Evar id ty)
                      targetBlock Ptrofs.zero .Full :=
                    .eval_Evar_local id targetBlock ty ht
                  have hevalTemp : eval_expr tge te tle tm (.Etempvar id ty) tv :=
                    .eval_Etempvar id ty tv hfinal
                  have hcastSelf := cast_val_casted _ _ tm hcastedTarget
                  refine ⟨tle, tm', ?_, ?_, hmem', henv', ?_⟩
                  · simp only [store_params, hlift]
                    exact star_trans (step := fun g => step2 g S) _ _ _ _ (star_three _ _ _ _ _ _ _ _ _
                        (step.step_seq f (.Sassign (.Evar id ty) (.Etempvar id ty))
                          (store_params cenv params s) k te tle tm)
                        (step.step_assign f (.Evar id ty) (.Etempvar id ty)
                          (.Kseq (store_params cenv params s) k) te tle tm
                          targetBlock Ptrofs.zero .Full tv tv tm₁
                          hevalLvalue hevalTemp hcastSelf hassignTarget)
                        (step.step_skip_seq f (store_params cenv params s) k te tle tm₁) rfl)
                      _ _ _ hsteps rfl
                  · simpa only [bind_parameter_temps] using hbindTemps
                  · rw [hnext, assign_loc_nextblock _ _ _ _ _ _ _ _ hassignTarget]
              | match_var_not_local hs ht hmemid =>
                  rw [hget] at hs
                  contradiction


include TRANSF in
theorem store_params_correct :
    ∀ j f k cenv le lo hi te tlo thi e m params args m',
    bind_parameters ge e m params args m' →
    ∀ s tm tle1 tle2 targs,
    list_norepet (var_names params) →
    list_forall2 val_casted args (List.map Prod.snd params) →
    Val.inject_list j args targs →
    match_envs j cenv e le m lo hi te tle1 tlo thi →
    Mem.inject j m tm →
    (∀ id, ¬ id ∈ var_names params → (tle2 ! id) = (tle1 ! id)) →
    (∀ id, id ∈ var_names params → (le ! id) = none) →
    ∃ tle, ∃ tm',
    star (fun g => step2 g S) tge (State f (store_params cenv params s) k te tle tm)
                Events.E0 (State f s k te tle tm')
    ∧ bind_parameter_temps params targs tle2 = some tle
    ∧ Mem.inject j m' tm'
    ∧ match_envs j cenv e le m' lo hi te tle tlo thi
    ∧ Mem.nextblock tm' = Mem.nextblock tm := by
  intro j f k cenv le lo hi te tlo thi e m params args m' hbind s tm tle1 tle2 targs hn hcasted
    hinj henv hmem htle hle
  exact store_params_correct_aux TRANSF (S := S) (f := f) (k := k) hbind (s := s)
    (list_norepet_nodup hn) hcasted hinj henv hmem htle hle

theorem bind_parameters_nextblock :
    ∀ (ge₀ : genv) e m params args m',
    bind_parameters ge₀ e m params args m' → Mem.nextblock m' = Mem.nextblock m := by
  intro ge₀ e m params args m' h
  induction h with
  | bind_parameters_nil => rfl
  | bind_parameters_cons m id ty params v vl b m1 m2 hget hassign htail ih =>
      rw [ih, assign_loc_nextblock _ _ _ _ _ _ _ _ hassign]


theorem bind_parameters_load :
    ∀ (ge₀ : genv) e chunk b ofs,
    (∀ id b' ty, (e ! id) = some (b', ty) → b ≠ b') →
    ∀ m params args m',
    bind_parameters ge₀ e m params args m' →
    Mem.load chunk m' b ofs = Mem.load chunk m b ofs := by
  intro ge₀ e chunk b ofs hother m params args m' h
  induction h with
  | bind_parameters_nil => rfl
  | bind_parameters_cons m id ty params v1 vl b' m1 m2 hget hassign _ ih =>
      rw [ih]
      have hne : b ≠ b' := hother id b' ty hget
      cases hassign with
      | assign_loc_value v chunk' m1 _ hs =>
          exact Mem.load_store_other hs chunk b ofs (Or.inl hne)
      | assign_loc_copy _ _ bytes m1 _ _ _ _ _ hs =>
          exact Mem.load_storebytes_other hs chunk b ofs (Or.inl hne)
/-! Freeing of local variables -/

theorem free_blocks_of_env_perm_1 :
    ∀ ce m e m' id b ty ofs k p,
    Mem.free_list m (blocks_of_env ce e) = some m' →
    (e ! id) = some (b, ty) →
    Mem.perm m' b ofs k p →
    0 ≤ ofs ∧ ofs < sizeof ce ty →
    False := by
  intro ce m e m' id b ty ofs k p hf he hp hr
  obtain ⟨_, B⟩ := Mem.perm_free_list _ _ _ _ _ _ _ hf hp
  apply B 0 (sizeof ce ty) _ hr
  unfold blocks_of_env
  exact List.mem_map_of_mem (f := block_of_binding ce) (PTree.elements_correct e id (b, ty) he)

theorem free_list_perm' :
    ∀ b lo hi l m m',
    Mem.free_list m l = some m' →
    (b, lo, hi) ∈ l →
    Mem.range_perm m b lo hi Memtype.perm_kind.Cur Memtype.permission.Freeable := by
  intro b lo hi l
  induction l with
  | nil => intro m m' _ hin; cases hin
  | cons a l ih =>
      intro m m' hf hin
      obtain ⟨b1, lo1, hi1⟩ := a
      simp only [Mem.free_list] at hf
      cases E : Mem.free m b1 lo1 hi1 with
      | none => rw [E] at hf; cases hf
      | some m1 =>
          rw [E] at hf
          simp only [List.mem_cons] at hin
          rcases hin with heq | hin
          · cases heq
            exact Mem.free_range_perm E
          · intro ofs hofs
            exact Mem.perm_free_3 E _ _ _ _ (ih m1 m' hf hin ofs hofs)

theorem free_blocks_of_env_perm_2 :
    ∀ ce m e m' id b ty,
    Mem.free_list m (blocks_of_env ce e) = some m' →
    (e ! id) = some (b, ty) →
    Mem.range_perm m b 0 (sizeof ce ty) Memtype.perm_kind.Cur Memtype.permission.Freeable := by
  intro ce m e m' id b ty hf he
  apply free_list_perm' _ _ _ _ _ _ hf
  unfold blocks_of_env
  exact List.mem_map_of_mem (f := block_of_binding ce) (PTree.elements_correct e id (b, ty) he)

def freelist_no_overlap (l : List (block × Int × Int)) : Prop :=
  match l with
  | [] => True
  | (b, lo, hi) :: l' =>
      freelist_no_overlap l' ∧
      (∀ b' lo' hi', (b', lo', hi') ∈ l' →
       b' ≠ b ∨ hi' ≤ lo ∨ hi ≤ lo')

theorem can_free_list :
    ∀ l m,
    (∀ b lo hi, (b, lo, hi) ∈ l → Mem.range_perm m b lo hi Memtype.perm_kind.Cur Memtype.permission.Freeable) →
    freelist_no_overlap l →
    ∃ m', Mem.free_list m l = some m' := by
  intro l
  induction l with
  | nil => intro m _ _; exact ⟨m, rfl⟩
  | cons a l ih =>
      intro m H H0
      obtain ⟨b, lo, hi⟩ := a
      obtain ⟨H0, H1⟩ := H0
      obtain ⟨m1, A⟩ := Mem.range_perm_free m b lo hi (H b lo hi (by simp))
      simp only [Mem.free_list, A]
      apply ih m1 _ H0
      intro b' lo' hi' hin ofs hofs
      apply Mem.perm_free_1 A
      · rcases H1 b' lo' hi' hin with B | B
        · exact .inl B
        · right; omega
      · exact H b' lo' hi' (by simp [hin]) ofs hofs


theorem blocks_of_env_no_overlap :
    ∀ (ge₀ : genv) j cenv e le m lo hi te tle tlo thi tm,
    match_envs j cenv e le m lo hi te tle tlo thi →
    Mem.inject j m tm →
    (∀ id b ty,
     (e ! id) = some (b, ty) → Mem.range_perm m b 0 (sizeof ge₀ ty) Memtype.perm_kind.Cur Memtype.permission.Freeable) →
    ∀ l,
    list_norepet (List.map Prod.fst l) →
    (∀ id bty, (id, bty) ∈ l → (te ! id) = some bty) →
    freelist_no_overlap (List.map (block_of_binding ge₀) l) := by
  intro ge₀ j cenv e le m lo hi te tle tlo thi tm ME MINJ PERMS l
  induction l with
  | nil => intros; exact True.intro
  | cons a l IHl =>
      intro H H0
      obtain ⟨id, b, ty⟩ := a
      cases H with
      | list_norepet_cons _ _ H3 H4 =>
      refine ⟨IHl H4 (fun id bty h => H0 id bty (by simp [h])), ?_⟩
      intro b' lo' hi' hin
      simp only [List.mem_map] at hin
      obtain ⟨⟨id', b'', ty'⟩, B, A⟩ := hin
      simp only [block_of_binding, Prod.mk.injEq] at A
      rcases A with ⟨rfl, rfl, rfl⟩
      have TE : (te ! id) = some (b, ty) := H0 id (b, ty) (by simp)
      have TE' : (te ! id') = some (b'', ty') := H0 id' (b'', ty') (by simp [B])
      obtain ⟨b0, INJ, E⟩ := ME.me_mapped _ _ _ TE
      obtain ⟨b0', INJ', E'⟩ := ME.me_mapped _ _ _ TE'
      by_cases hsz : sizeof ge₀ ty ≤ 0
      · exact Or.inr (Or.inr hsz)
      by_cases hsz' : sizeof ge₀ ty' ≤ 0
      · exact Or.inr (Or.inl hsz')
      have hne : b0 ≠ b0' := by
        apply ME.me_inj _ _ _ _ _ _ E E'
        intro heq
        subst heq
        exact H3 (List.mem_map.mpr ⟨_, B, rfl⟩)
      have P1 : Mem.perm m b0 0 .Max .Nonempty :=
        Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _
          (PERMS _ _ _ E 0 ⟨Int.le_refl _, by omega⟩) (.perm_any_N _))
      have P2 : Mem.perm m b0' 0 .Max .Nonempty :=
        Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _
          (PERMS _ _ _ E' 0 ⟨Int.le_refl _, by omega⟩) (.perm_any_N _))
      rcases MINJ.mi_no_overlap _ _ _ _ _ _ _ _ hne INJ INJ' P1 P2 with A | A
      · exact Or.inl (Ne.symm A)
      · exact absurd rfl A

theorem free_list_right_inject :
    ∀ j m1 l m2 m2',
    Mem.inject j m1 m2 →
    Mem.free_list m2 l = some m2' →
    (∀ b1 b2 delta lo hi ofs k p,
       j b1 = some (b2, delta) → (b2, lo, hi) ∈ l →
       Mem.perm m1 b1 ofs k p → lo ≤ ofs + delta ∧ ofs + delta < hi → False) →
    Mem.inject j m1 m2' := by
  intro j m1 l
  induction l with
  | nil =>
      intro m2 m2' H H0 _
      simp only [Mem.free_list, Option.some.injEq] at H0
      subst H0
      exact H
  | cons a l IHl =>
      intro m2 m2' H H0 H1
      obtain ⟨b, lo, hi⟩ := a
      simp only [Mem.free_list] at H0
      cases E : Mem.free m2 b lo hi with
      | none => rw [E] at H0; cases H0
      | some m21 =>
          rw [E] at H0
          refine IHl m21 m2' ?_ H0
            (fun b1 b2 delta lo hi ofs k p h1 h2 => H1 b1 b2 delta lo hi ofs k p h1 (by simp [h2]))
          exact Mem.free_right_inject _ _ _ _ _ _ _ H E
            (fun b1 delta ofs k p h1 h2 h3 => H1 b1 b delta lo hi ofs k p h1 (by simp) h2 h3)

include TRANSF in
theorem blocks_of_env_translated :
    ∀ e, blocks_of_env tge e = blocks_of_env ge e := by
  intro e
  have hce := comp_env_preserved TRANSF
  unfold blocks_of_env
  congr 1
  funext x
  obtain ⟨id, b, ty⟩ := x
  simp only [block_of_binding, hce]


include TRANSF in
theorem match_envs_free_blocks :
    ∀ j cenv e le m lo hi te tle tlo thi m' tm,
    match_envs j cenv e le m lo hi te tle tlo thi →
    Mem.inject j m tm →
    Mem.free_list m (blocks_of_env ge e) = some m' →
    ∃ tm',
       Mem.free_list tm (blocks_of_env tge te) = some tm'
    ∧ Mem.inject j m' tm' := by
  intro j cenv e le m lo hi te tle tlo thi m' tm H H0 H1
  have hce := comp_env_preserved TRANSF
  have X : ∃ tm', Mem.free_list tm (blocks_of_env tge te) = some tm' := by
    rw [blocks_of_env_translated TRANSF]
    apply can_free_list
    · -- permissions
      intro b lo' hi' H2
      unfold blocks_of_env at H2
      simp only [List.mem_map] at H2
      obtain ⟨⟨id, b', ty⟩, IN, EQ⟩ := H2
      simp only [block_of_binding, Prod.mk.injEq] at EQ
      rcases EQ with ⟨rfl, rfl, rfl⟩
      obtain ⟨b, A, B⟩ := H.me_mapped _ _ _ (PTree.elements_complete _ _ _ IN)
      have := Mem.range_perm_inject _ _ _ _ _ _ _ _ _ _ A H0
        (free_blocks_of_env_perm_2 _ _ _ _ _ _ _ H1 B)
      simpa only [Int.zero_add, _root_.Int.add_zero] using this
    · -- no overlap
      unfold blocks_of_env
      apply blocks_of_env_no_overlap _ _ _ _ _ _ _ _ _ _ _ _ _ H H0
      · intro id b ty h
        exact free_blocks_of_env_perm_2 _ _ _ _ _ _ _ H1 h
      · exact Maps.PTree.elements_keys_norepet te
      · intro id bty h
        exact PTree.elements_complete _ _ _ h
  obtain ⟨tm', FREE⟩ := X
  refine ⟨tm', FREE, ?_⟩
  refine free_list_right_inject _ _ _ _ _ (Mem.free_list_left_inject _ _ _ _ _ H0 H1) FREE ?_
  intro b1 b2 delta lo' hi' ofs k p H2 H3 H4 H5
  unfold blocks_of_env at H3
  simp only [List.mem_map] at H3
  obtain ⟨⟨id, b', ty⟩, IN, EQ⟩ := H3
  simp only [block_of_binding, Prod.mk.injEq] at EQ
  rcases EQ with ⟨rfl, rfl, rfl⟩
  obtain ⟨P, Q⟩ := H.me_flat _ _ _ _ _ (PTree.elements_complete _ _ _ IN) H2
  subst Q
  refine free_blocks_of_env_perm_1 _ m _ _ _ _ _ _ _ _ H1 P H4 ?_
  rw [← hce]
  simpa only [_root_.Int.add_zero] using H5

/-! Matching global environments -/

-- Lean: `match_globalenvs` takes the source program explicitly (Rocq: the section variable
-- `prog`, through `ge`).
variable (prog) in
inductive match_globalenvs (f : meminj) (bound : block) : Prop where
  | mk_match_globalenvs
      (DOMAIN : ∀ b, Plt b bound → f b = some (b, 0))
      (IMAGE : ∀ b1 b2 delta, f b1 = some (b2, delta) → Plt b2 bound → b1 = b2)
      (SYMBOLS : ∀ id b, Globalenvs.Genv.find_symbol (genv.genv_genv ge) id = some b → Plt b bound)
      (FUNCTIONS : ∀ b fd, Globalenvs.Genv.find_funct_ptr (genv.genv_genv ge) b = some fd → Plt b bound)
      (VARINFOS : ∀ b gv, Globalenvs.Genv.find_var_info (genv.genv_genv ge) b = some gv → Plt b bound)

theorem match_globalenvs_preserves_globals :
    ∀ f,
    (∃ bound, match_globalenvs prog f bound) →
    Events.meminj_preserves_globals (genv.genv_genv ge) f := by
  intro f H
  obtain ⟨bound, MG⟩ := H
  cases MG with
  | mk_match_globalenvs DOMAIN IMAGE SYMBOLS FUNCTIONS VARINFOS =>
    refine ⟨fun id b h => DOMAIN b (SYMBOLS id b h), fun b gv h => DOMAIN b (VARINFOS b gv h), ?_⟩
    intro b1 b2 delta gv h hf
    exact (IMAGE b1 b2 delta hf (VARINFOS b2 gv h)).symm

/-! Evaluation of expressions -/

section EVAL_EXPR

variable {e te : env}
variable {le tle : temp_env}
variable {m tm : Mem.mem}
variable {f : meminj}
variable {cenv : compilenv}
variable {lo hi tlo thi : block}
variable (MATCH : match_envs f cenv e le m lo hi te tle tlo thi)
variable (MEMINJ : Mem.inject f m tm)
variable (GLOB : ∃ bound, match_globalenvs prog f bound)

theorem typeof_simpl_expr :
    ∀ a, typeof (simpl_expr cenv a) = typeof a := by
  intro a
  cases a <;> simp only [simpl_expr, typeof]
  case Evar id ty => cases VSet.mem id cenv <;> rfl

include MEMINJ in
theorem deref_loc_inject :
    ∀ ty loc ofs bf v loc' ofs',
    deref_loc ty m loc ofs bf v →
    Val.inject f (.Vptr loc ofs) (.Vptr loc' ofs') →
    ∃ tv, deref_loc ty tm loc' ofs' bf tv ∧ Val.inject f v tv := by
  intro ty b ofs bf v tb tofs hderef hptr
  cases hderef with
  | deref_loc_value chunk v hmode hload =>
      obtain ⟨tv, hload', hinj⟩ := Mem.loadv_inject _ _ _ _ _ _ _ MEMINJ hload hptr
      exact ⟨tv, .deref_loc_value chunk tv hmode hload', hinj⟩
  | deref_loc_reference hmode =>
      exact ⟨.Vptr tb tofs, .deref_loc_reference hmode, hptr⟩
  | deref_loc_copy hmode =>
      exact ⟨.Vptr tb tofs, .deref_loc_copy hmode, hptr⟩
  | deref_loc_bitfield sz sg pos width v hbits =>
      cases hbits with
      | load_bitfield_intro sz sg₁ attr sg pos width m addr c
          hpos hws hcarrier hsg hload =>
          obtain ⟨tv, hload', hinj⟩ := Mem.loadv_inject _ _ _ _ _ _ _ MEMINJ hload hptr
          cases hinj
          exact ⟨.Vint (bitfield_extract sz sg pos width c),
            .deref_loc_bitfield sz sg pos width _
              (.load_bitfield_intro sz sg₁ attr sg pos width tm (.Vptr tb tofs) c
                hpos hws hcarrier hsg hload'),
            .inject_int _⟩

private theorem compat_addrof_inner (a : expr) (ty : type)
    (h : compat_cenv (addr_taken_expr (Eaddrof a ty)) cenv) :
    compat_cenv (addr_taken_expr a) cenv := by
  cases a <;> first | exact h | exact compat_cenv_empty cenv

private def lvalue_not_lifted (cenv : compilenv) (a : expr) : Prop :=
  match a with | Evar id _ => VSet.mem id cenv = false | _ => True

private theorem eval_lvalue_evar_not_lifted {ge₀ : genv}
    {a : expr} {outerTy : type} {b : block} {ofs : Ptrofs} {bf : bitfield}
    (heval : eval_lvalue ge₀ e le m a b ofs bf)
    (hcompat : compat_cenv (addr_taken_expr (Eaddrof a outerTy)) cenv) :
    lvalue_not_lifted cenv a := by
  cases heval with
  | eval_Evar_local id l ty hget =>
      have hpos : 1 ≤ id := PTree.get_pos hget
      cases hm : VSet.mem id cenv
      · exact hm
      · exact False.elim (hcompat id
          (by simpa [addr_taken_expr, VSet.In, VSet.singleton] using
            (VSet.mem_add_self hpos VSet.empty)) hm)
  | eval_Evar_global id l ty hlocal hsymbol =>
      have hpos : 1 ≤ id := by
        unfold Globalenvs.Genv.find_symbol at hsymbol
        exact PTree.get_pos hsymbol
      cases hm : VSet.mem id cenv
      · exact hm
      · exact False.elim (hcompat id
          (by simpa [addr_taken_expr, VSet.In, VSet.singleton] using
            (VSet.mem_add_self hpos VSet.empty)) hm)
  | eval_Ederef => trivial
  | eval_Efield_struct => trivial
  | eval_Efield_union => trivial

private theorem ptrofs_add_zero_eq (o : Ptrofs) : o = Ptrofs.add o (Ptrofs.repr 0) := by
  simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]

include TRANSF MATCH MEMINJ GLOB in
private theorem eval_simpl_expr_aux :
    ∀ a v,
    eval_expr ge e le m a v →
    compat_cenv (addr_taken_expr a) cenv →
    ∃ tv, eval_expr tge te tle tm (simpl_expr cenv a) tv ∧ Val.inject f v tv := by
  intro a v heval hcompat
  have hcenv := comp_env_preserved TRANSF
  induction heval using eval_expr.rec
    (motive_2 := fun (a : expr) (b : block) (ofs : Ptrofs) (bf : bitfield)
        (_ : eval_lvalue ge e le m a b ofs bf) =>
      compat_cenv (addr_taken_expr a) cenv →
      lvalue_not_lifted cenv a →
      ∃ tb tofs, eval_lvalue tge te tle tm (simpl_expr cenv a) tb tofs bf ∧
        Val.inject f (.Vptr b ofs) (.Vptr tb tofs)) with
  | eval_Econst_int i ty => exact ⟨.Vint i, .eval_Econst_int i ty, .inject_int i⟩
  | eval_Econst_float f ty => exact ⟨.Vfloat f, .eval_Econst_float f ty, .inject_float f⟩
  | eval_Econst_single f ty => exact ⟨.Vsingle f, .eval_Econst_single f ty, .inject_single f⟩
  | eval_Econst_long i ty => exact ⟨.Vlong i, .eval_Econst_long i ty, .inject_long i⟩
  | eval_Etempvar id ty v hget =>
      obtain ⟨⟨tv, hget', hinj⟩, _⟩ := MATCH.me_temps id v hget
      exact ⟨tv, .eval_Etempvar id ty tv hget', (hinj)⟩
  | eval_Eaddrof a ty loc ofs hlvalue ih =>
      have hnot := eval_lvalue_evar_not_lifted hlvalue hcompat
      obtain ⟨tb, tofs, hlvalue', hinj⟩ := ih (compat_addrof_inner a ty hcompat) hnot
      exact ⟨.Vptr tb tofs, .eval_Eaddrof _ ty tb tofs hlvalue', hinj⟩
  | eval_Eunop op a ty v₁ v heval hop ih =>
      obtain ⟨tv₁, heval', hinj₁⟩ := ih hcompat
      obtain ⟨tv, hop', hinj⟩ :=
        sem_unary_operation_inject _ _ _ _ _ _ _ _ hop hinj₁ MEMINJ
      refine ⟨tv, .eval_Eunop op (simpl_expr cenv a) ty tv₁ tv heval' ?_, hinj⟩
      simpa only [typeof_simpl_expr] using hop'
  | eval_Ebinop op a₁ a₂ ty v₁ v₂ v heval₁ heval₂ hop ih₁ ih₂ =>
      obtain ⟨tv₁, heval₁', hinj₁⟩ := ih₁ (compat_cenv_union_l _ _ _ hcompat)
      obtain ⟨tv₂, heval₂', hinj₂⟩ := ih₂ (compat_cenv_union_r _ _ _ hcompat)
      obtain ⟨tv, hop', hinj⟩ :=
        sem_binary_operation_inject _ _ _ _ _ _ _ _ _ _ _ _ hop hinj₁ hinj₂ MEMINJ
      refine ⟨tv, .eval_Ebinop op (simpl_expr cenv a₁) (simpl_expr cenv a₂) ty
        tv₁ tv₂ tv heval₁' heval₂' ?_, hinj⟩
      simpa only [typeof_simpl_expr, hcenv] using hop'
  | eval_Ecast a ty v₁ v heval hcast ih =>
      obtain ⟨tv₁, heval', hinj₁⟩ := ih hcompat
      obtain ⟨tv, hcast', hinj⟩ :=
        sem_cast_inject _ _ _ _ _ _ _ _ hcast hinj₁ MEMINJ
      refine ⟨tv, .eval_Ecast (simpl_expr cenv a) ty tv₁ tv heval' ?_, hinj⟩
      simpa only [typeof_simpl_expr] using hcast'
  | eval_Esizeof ty₁ ty =>
      simp only [simpl_expr]
      refine ⟨Values.Vptrofs (Ptrofs.repr (sizeof (genv.genv_cenv tge) ty₁)),
        .eval_Esizeof ty₁ ty, ?_⟩
      rw [hcenv]
      simp [Vptrofs] <;> constructor
  | eval_Ealignof ty₁ ty =>
      simp only [simpl_expr]
      refine ⟨Values.Vptrofs (Ptrofs.repr (alignof (genv.genv_cenv tge) ty₁)),
        .eval_Ealignof ty₁ ty, ?_⟩
      rw [hcenv]
      simp [Vptrofs] <;> constructor
  | eval_Elvalue a loc ofs bf v hlvalue hderef ih =>
      have EITHER : (∃ id ty, a = Evar id ty ∧ VSet.mem id cenv = true)
          ∨ lvalue_not_lifted cenv a := by
        cases a <;> simp only [lvalue_not_lifted, true_or, or_true]
        case Evar id ty =>
          cases h : VSet.mem id cenv
          · exact .inr rfl
          · exact .inl ⟨id, ty, rfl, h⟩
      rcases EITHER with ⟨id, ty, rfl, hcmem⟩ | hnot
      · cases hlvalue with
        | eval_Evar_local _ _ _ hlocal =>
            cases hv : MATCH.me_vars id with
            | match_var_lifted b ty chunk x tx hsource htarget hc hj hmode hload htemp hinj =>
                rw [hlocal] at hsource
                cases hsource
                cases hderef with
                | deref_loc_value chunk' out hmode' hload' =>
                    simp only [typeof] at hmode'
                    rw [hmode] at hmode'
                    cases hmode'
                    change Mem.load chunk m loc (Ptrofs.unsigned Ptrofs.zero) = some v at hload'
                    rw [show Ptrofs.unsigned Ptrofs.zero = 0 from rfl, hload] at hload'
                    cases hload'
                    exact ⟨tx, by
                      simp only [simpl_expr, hcmem, if_true]
                      exact .eval_Etempvar id ty tx htemp, (hinj)⟩
                | deref_loc_reference hmode' =>
                    simp only [typeof] at hmode'
                    rw [hmode] at hmode'
                    contradiction
                | deref_loc_copy hmode' =>
                    simp only [typeof] at hmode'
                    rw [hmode] at hmode'
                    contradiction
            | match_var_not_lifted b ty tb hsource htarget hc hj => simp [hcmem] at hc
            | match_var_not_local hsource htarget hc => rw [hlocal] at hsource; contradiction
        | eval_Evar_global _ _ _ hlocal hsymbol =>
            cases hv : MATCH.me_vars id with
            | match_var_lifted b ty chunk x tx hsource htarget hc hj hmode hload htemp hinj =>
                rw [hlocal] at hsource
                contradiction
            | match_var_not_lifted b ty tb hsource htarget hc hj =>
                rw [hlocal] at hsource
                contradiction
            | match_var_not_local hsource htarget hc => simp [hcmem] at hc
      · obtain ⟨tb, tofs, hlvalue', hptr⟩ := ih hcompat hnot
        obtain ⟨tv, hderef', hinj⟩ :=
          deref_loc_inject MEMINJ _ _ _ _ _ _ _ hderef hptr
        exact ⟨tv, .eval_Elvalue (simpl_expr cenv a) tb tofs bf tv hlvalue'
          (by simpa only [typeof_simpl_expr] using hderef'), hinj⟩
  | eval_Evar_local id l ty hlocal =>
      rename_i _ hnot
      change VSet.mem id cenv = false at hnot
      cases hv : MATCH.me_vars id with
      | match_var_lifted b ty' chunk v tv hsource htarget hc hj hmode hload htemp hinj =>
          simp [hnot] at hc
      | match_var_not_lifted b ty' tb hsource htarget hc hj =>
          rw [hlocal] at hsource
          cases hsource
          refine ⟨tb, Ptrofs.zero, ?_, ?_⟩
          · simp only [simpl_expr, hnot]
            exact .eval_Evar_local id tb ty htarget
          · exact .inject_ptr l Ptrofs.zero tb Ptrofs.zero 0 hj (ptrofs_add_zero_eq _)
      | match_var_not_local hsource htarget hc => rw [hlocal] at hsource; contradiction
  | eval_Evar_global id l ty hlocal hsymbol =>
      rename_i _ hnot
      change VSet.mem id cenv = false at hnot
      cases hv : MATCH.me_vars id with
      | match_var_lifted b ty' chunk v tv hsource htarget hc hj hmode hload htemp hinj =>
          rw [hlocal] at hsource
          contradiction
      | match_var_not_lifted b ty' tb hsource htarget hc hj =>
          rw [hlocal] at hsource
          contradiction
      | match_var_not_local hsource htarget hc =>
          obtain ⟨bound, hglob⟩ := GLOB
          cases hglob with
          | mk_match_globalenvs DOMAIN IMAGE SYMBOLS FUNCTIONS VARINFOS =>
          refine ⟨l, Ptrofs.zero, ?_, ?_⟩
          · simp only [simpl_expr, hnot]
            refine .eval_Evar_global id l ty htarget ?_
            rw [symbols_preserved TRANSF]
            exact hsymbol
          · exact .inject_ptr l Ptrofs.zero l Ptrofs.zero 0 (DOMAIN l (SYMBOLS id l hsymbol))
              (ptrofs_add_zero_eq _)
  | eval_Ederef a ty l ofs heval ih =>
      rename_i hcompat _
      obtain ⟨tv, heval', hinj⟩ := ih hcompat
      cases hinj with
      | inject_ptr b₁ ofs₁ b₂ ofs₂ delta hj ho =>
          exact ⟨b₂, ofs₂, .eval_Ederef (simpl_expr cenv a) ty b₂ ofs₂ heval',
            .inject_ptr l ofs b₂ ofs₂ delta hj ho⟩
  | eval_Efield_struct a field ty l ofs id co attr delta bf heval htype hco hoff ih =>
      rename_i hcompat _
      obtain ⟨tv, heval', hinj⟩ := ih hcompat
      cases hinj with
      | inject_ptr b₁ ofs₁ b₂ ofs₂ injDelta hj ho =>
          refine ⟨b₂, Ptrofs.add ofs₂ (Ptrofs.repr delta), ?_, ?_⟩
          · apply eval_lvalue.eval_Efield_struct (simpl_expr cenv a) field ty b₂ ofs₂ id co attr
              delta bf heval'
            · simpa only [typeof_simpl_expr] using htype
            · rw [hcenv]
              exact hco
            · rw [hcenv]
              exact hoff
          · exact Values.Val.offset_ptr_inject _ _ _ _ (.inject_ptr l ofs b₂ ofs₂ injDelta hj ho)
  | eval_Efield_union a field ty l ofs id co attr delta bf heval htype hco hoff ih =>
      rename_i hcompat _
      obtain ⟨tv, heval', hinj⟩ := ih hcompat
      cases hinj with
      | inject_ptr b₁ ofs₁ b₂ ofs₂ injDelta hj ho =>
          refine ⟨b₂, Ptrofs.add ofs₂ (Ptrofs.repr delta), ?_, ?_⟩
          · apply eval_lvalue.eval_Efield_union (simpl_expr cenv a) field ty b₂ ofs₂ id co attr
              delta bf heval'
            · simpa only [typeof_simpl_expr] using htype
            · rw [hcenv]
              exact hco
            · rw [hcenv]
              exact hoff
          · exact Values.Val.offset_ptr_inject _ _ _ _ (.inject_ptr l ofs b₂ ofs₂ injDelta hj ho)

-- Lean: Rocq proves `eval_simpl_expr` and `eval_simpl_lvalue` by one mutual induction; here
-- `eval_simpl_expr` comes from the private induction above and `eval_simpl_lvalue` from a case
-- analysis that uses it.
include TRANSF MATCH MEMINJ GLOB in
theorem eval_simpl_expr :
    ∀ a v,
    eval_expr ge e le m a v →
    compat_cenv (addr_taken_expr a) cenv →
    ∃ tv, eval_expr tge te tle tm (simpl_expr cenv a) tv ∧ Val.inject f v tv := by
  exact eval_simpl_expr_aux TRANSF MATCH MEMINJ GLOB

include TRANSF MATCH MEMINJ GLOB in
theorem eval_simpl_lvalue :
    ∀ a b ofs bf,
    eval_lvalue ge e le m a b ofs bf →
    compat_cenv (addr_taken_expr a) cenv →
    (match a with | Evar id _ => VSet.mem id cenv = false | _ => True) →
    ∃ b', ∃ ofs', eval_lvalue tge te tle tm (simpl_expr cenv a) b' ofs' bf ∧
      Val.inject f (.Vptr b ofs) (.Vptr b' ofs') := by
  intro a b ofs bf hl hcompat hnot
  have hcenv := comp_env_preserved TRANSF
  cases hl with
  | eval_Evar_local id b ty hlocal =>
      change VSet.mem id cenv = false at hnot
      cases hv : MATCH.me_vars id with
      | match_var_lifted b0 ty' chunk v tv hsource htarget hc hj hmode hload htemp hinj =>
          simp [hnot] at hc
      | match_var_not_lifted b0 ty' tb hsource htarget hc hj =>
          rw [hlocal] at hsource
          cases hsource
          refine ⟨tb, Ptrofs.zero, ?_, ?_⟩
          · simp only [simpl_expr, hnot]
            exact .eval_Evar_local id tb ty htarget
          · exact .inject_ptr b Ptrofs.zero tb Ptrofs.zero 0 hj (ptrofs_add_zero_eq _)
      | match_var_not_local hsource htarget hc => rw [hlocal] at hsource; contradiction
  | eval_Evar_global id b ty hlocal hsymbol =>
      change VSet.mem id cenv = false at hnot
      cases hv : MATCH.me_vars id with
      | match_var_lifted b0 ty' chunk v tv hsource htarget hc hj hmode hload htemp hinj =>
          rw [hlocal] at hsource
          contradiction
      | match_var_not_lifted b0 ty' tb hsource htarget hc hj =>
          rw [hlocal] at hsource
          contradiction
      | match_var_not_local hsource htarget hc =>
          obtain ⟨bound, hglob⟩ := GLOB
          cases hglob with
          | mk_match_globalenvs DOMAIN IMAGE SYMBOLS FUNCTIONS VARINFOS =>
          refine ⟨b, Ptrofs.zero, ?_, ?_⟩
          · simp only [simpl_expr, hnot]
            refine .eval_Evar_global id b ty htarget ?_
            rw [symbols_preserved TRANSF]
            exact hsymbol
          · exact .inject_ptr b Ptrofs.zero b Ptrofs.zero 0 (DOMAIN b (SYMBOLS id b hsymbol))
              (ptrofs_add_zero_eq _)
  | eval_Ederef a ty b ofs heval =>
      obtain ⟨tv, heval', hinj⟩ := eval_simpl_expr TRANSF MATCH MEMINJ GLOB _ _ heval hcompat
      cases hinj with
      | inject_ptr b₁ ofs₁ b₂ ofs₂ delta hj ho =>
          exact ⟨b₂, ofs₂, .eval_Ederef (simpl_expr cenv a) ty b₂ ofs₂ heval',
            .inject_ptr b ofs b₂ ofs₂ delta hj ho⟩
  | eval_Efield_struct a field ty b ofs id co attr delta bf heval htype hco hoff =>
      obtain ⟨tv, heval', hinj⟩ := eval_simpl_expr TRANSF MATCH MEMINJ GLOB _ _ heval hcompat
      cases hinj with
      | inject_ptr b₁ ofs₁ b₂ ofs₂ injDelta hj ho =>
          refine ⟨b₂, Ptrofs.add ofs₂ (Ptrofs.repr delta), ?_, ?_⟩
          · apply eval_lvalue.eval_Efield_struct (simpl_expr cenv a) field ty b₂ ofs₂ id co attr
              delta bf heval'
            · simpa only [typeof_simpl_expr] using htype
            · rw [hcenv]
              exact hco
            · rw [hcenv]
              exact hoff
          · exact Values.Val.offset_ptr_inject _ _ _ _ (.inject_ptr b ofs b₂ ofs₂ injDelta hj ho)
  | eval_Efield_union a field ty b ofs id co attr delta bf heval htype hco hoff =>
      obtain ⟨tv, heval', hinj⟩ := eval_simpl_expr TRANSF MATCH MEMINJ GLOB _ _ heval hcompat
      cases hinj with
      | inject_ptr b₁ ofs₁ b₂ ofs₂ injDelta hj ho =>
          refine ⟨b₂, Ptrofs.add ofs₂ (Ptrofs.repr delta), ?_, ?_⟩
          · apply eval_lvalue.eval_Efield_union (simpl_expr cenv a) field ty b₂ ofs₂ id co attr
              delta bf heval'
            · simpa only [typeof_simpl_expr] using htype
            · rw [hcenv]
              exact hco
            · rw [hcenv]
              exact hoff
          · exact Values.Val.offset_ptr_inject _ _ _ _ (.inject_ptr b ofs b₂ ofs₂ injDelta hj ho)

include TRANSF MATCH MEMINJ GLOB in
theorem eval_simpl_exprlist :
    ∀ al tyl vl,
    eval_exprlist ge e le m al tyl vl →
    compat_cenv (addr_taken_exprlist al) cenv →
    val_casted_list vl tyl ∧
    ∃ tvl,
       eval_exprlist tge te tle tm (simpl_exprlist cenv al) tyl tvl
    ∧ Val.inject_list f vl tvl := by
  intro al tyl vl heval hcompat
  induction heval with
  | eval_Enil =>
      exact ⟨.vcl_nil, [], .eval_Enil, .inject_list_nil⟩
  | eval_Econs a rest ty tys v₁ v₂ vs heval hcast hrest ih =>
      obtain ⟨tv₁, heval', hinj₁⟩ :=
        eval_simpl_expr TRANSF MATCH MEMINJ GLOB _ _ heval (compat_cenv_union_l _ _ _ hcompat)
      obtain ⟨tv₂, hcast', hinj₂⟩ :=
        sem_cast_inject _ _ _ _ _ _ _ _ hcast hinj₁ MEMINJ
      obtain ⟨hcastedRest, tvs, hrest', hinjRest⟩ := ih (compat_cenv_union_r _ _ _ hcompat)
      refine ⟨.vcl_cons (cast_val_is_casted _ _ _ _ _ hcast) hcastedRest, tv₂ :: tvs,
        ?_, .inject_list_cons hinj₂ hinjRest⟩
      apply eval_exprlist.eval_Econs (simpl_expr cenv a) (simpl_exprlist cenv rest)
        ty tys tv₁ tv₂ tvs heval'
      · simpa only [typeof_simpl_expr] using hcast'
      · exact hrest'

end EVAL_EXPR

/-! Matching continuations -/

-- Lean: `match_cont` takes the source program explicitly (Rocq: the section variable `prog`,
-- through `ge` in `match_globalenvs`).
variable (prog) in
inductive match_cont (f : meminj) : compilenv → cont → cont → Mem.mem → block → block → Prop where
  | match_Kstop (cenv : compilenv) (m : Mem.mem) (bound tbound hi : block) :
      match_globalenvs prog f hi → Ple hi bound → Ple hi tbound →
      match_cont f cenv Kstop Kstop m bound tbound
  | match_Kseq (cenv : compilenv) (s : statement) (k : cont) (ts : statement) (tk : cont)
      (m : Mem.mem) (bound tbound : block) :
      simpl_stmt cenv s = OK ts →
      match_cont f cenv k tk m bound tbound →
      compat_cenv (addr_taken_stmt s) cenv →
      match_cont f cenv (Kseq s k) (Kseq ts tk) m bound tbound
  | match_Kloop1 (cenv : compilenv) (s1 s2 : statement) (k : cont) (ts1 ts2 : statement)
      (tk : cont) (m : Mem.mem) (bound tbound : block) :
      simpl_stmt cenv s1 = OK ts1 →
      simpl_stmt cenv s2 = OK ts2 →
      match_cont f cenv k tk m bound tbound →
      compat_cenv (VSet.union (addr_taken_stmt s1) (addr_taken_stmt s2)) cenv →
      match_cont f cenv (Kloop1 s1 s2 k) (Kloop1 ts1 ts2 tk) m bound tbound
  | match_Kloop2 (cenv : compilenv) (s1 s2 : statement) (k : cont) (ts1 ts2 : statement)
      (tk : cont) (m : Mem.mem) (bound tbound : block) :
      simpl_stmt cenv s1 = OK ts1 →
      simpl_stmt cenv s2 = OK ts2 →
      match_cont f cenv k tk m bound tbound →
      compat_cenv (VSet.union (addr_taken_stmt s1) (addr_taken_stmt s2)) cenv →
      match_cont f cenv (Kloop2 s1 s2 k) (Kloop2 ts1 ts2 tk) m bound tbound
  | match_Kswitch (cenv : compilenv) (k tk : cont) (m : Mem.mem) (bound tbound : block) :
      match_cont f cenv k tk m bound tbound →
      match_cont f cenv (Kswitch k) (Kswitch tk) m bound tbound
  | match_Kcall (cenv : compilenv) (optid : Option AST.ident) (fn : function) (e : env)
      (le : temp_env) (k : cont) (tfn : function) (te : env) (tle : temp_env) (tk : cont)
      (m : Mem.mem) (hi thi lo tlo bound tbound : block) (x : Unit) :
      transf_function fn = OK tfn →
      match_envs f (cenv_for fn) e le m lo hi te tle tlo thi →
      match_cont f (cenv_for fn) k tk m lo tlo →
      check_opttemp (cenv_for fn) optid = OK x →
      Ple hi bound → Ple thi tbound →
      match_cont f cenv (Kcall optid fn e le k)
                        (Kcall optid tfn te tle tk) m bound tbound

/-! Invariance property by change of memory and injection -/

theorem match_cont_invariant :
    ∀ f' m' f cenv k tk m bound tbound,
    match_cont prog f cenv k tk m bound tbound →
    (∀ b chunk v,
      f b = none → Plt b bound → Mem.load chunk m b 0 = some v →
      Mem.load chunk m' b 0 = some v) →
    inject_incr f f' →
    (∀ b, Plt b bound → f' b = f b) →
    (∀ b b' delta, f' b = some (b', delta) → Plt b' tbound → f' b = f b) →
    match_cont prog f' cenv k tk m' bound tbound := by
  intro j' m' j cenv k tk m bound tbound h loads hincr sourceStable targetStable
  induction h with
  | match_Kstop cenv m bound tbound hi hg hb htb =>
      cases hg with
      | mk_match_globalenvs DOMAIN IMAGE SYMBOLS FUNCTIONS VARINFOS =>
      refine .match_Kstop cenv m' bound tbound hi ?_ hb htb
      refine .mk_match_globalenvs ?_ ?_ SYMBOLS FUNCTIONS VARINFOS
      · intro b hbg
        rw [sourceStable b (Nat.lt_of_lt_of_le hbg hb)]
        exact DOMAIN b hbg
      · intro b b' delta hj' hbg
        have hj := targetStable b b' delta hj' (Nat.lt_of_lt_of_le hbg htb)
        have horig : j b = some (b', delta) := by
          rw [← hj]
          exact hj'
        exact IMAGE b b' delta horig hbg
  | match_Kseq cenv s k ts tk m bound tbound hs hk hc ih =>
      exact .match_Kseq cenv s k ts tk m' bound tbound hs
        (ih loads sourceStable targetStable) hc
  | match_Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hs₁ hs₂ hk hc ih =>
      exact .match_Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m' bound tbound hs₁ hs₂
        (ih loads sourceStable targetStable) hc
  | match_Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hs₁ hs₂ hk hc ih =>
      exact .match_Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m' bound tbound hs₁ hs₂
        (ih loads sourceStable targetStable) hc
  | match_Kswitch cenv k tk m bound tbound hk ih =>
      exact .match_Kswitch cenv k tk m' bound tbound
        (ih loads sourceStable targetStable)
  | match_Kcall cenv optid fn e le k tfn te tle tk m hi thi lo tlo bound tbound u
      hfn henv hk hcheck hhi hthi ih =>
      exact .match_Kcall cenv optid fn e le k tfn te tle tk m' hi thi lo tlo
        bound tbound u hfn
        (match_envs_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ henv
          (fun b chunk v hj hb hl => loads b chunk v hj
            (Nat.lt_of_lt_of_le hb.2 hhi) hl)
          hincr
          (fun b hb => sourceStable b (Nat.lt_of_lt_of_le hb.2 hhi))
          (fun b b' delta hj hb => targetStable b b' delta hj
            (Nat.lt_of_lt_of_le hb.2 hthi)))
        (ih (fun b chunk v hj hb hl => loads b chunk v hj
            (Nat.lt_of_lt_of_le hb (Nat.le_trans henv.me_incr hhi)) hl)
          (fun b hb => sourceStable b
            (Nat.lt_of_lt_of_le hb (Nat.le_trans henv.me_incr hhi)))
          (fun b b' delta hj hb => targetStable b b' delta hj
            (Nat.lt_of_lt_of_le hb (Nat.le_trans henv.me_tincr hthi))))
        hcheck hhi hthi

/-! Invariance by assignment to location "above" -/

theorem match_cont_assign_loc :
    ∀ f cenv k tk m bound tbound ty loc ofs bf v m',
    match_cont prog f cenv k tk m bound tbound →
    assign_loc ge ty m loc ofs bf v m' →
    Ple bound loc →
    match_cont prog f cenv k tk m' bound tbound := by
  intro f cenv k tk m bound tbound ty loc ofs bf v m' H H0 H1
  apply match_cont_invariant _ _ _ _ _ _ _ _ _ H
  · intro b chunk v' _ hb hl
    exact load_assign_loc_other H0 hl (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb H1))
  · exact inject_incr_refl f
  · intros; rfl
  · intros; rfl

/-! Invariance by external calls -/

theorem match_cont_extcall :
    ∀ f cenv k tk m bound tbound tm f' m',
    match_cont prog f cenv k tk m bound tbound →
    Mem.unchanged_on (Events.loc_unmapped f) m m' →
    inject_incr f f' →
    Events.inject_separated f f' m tm →
    Ple bound (Mem.nextblock m) → Ple tbound (Mem.nextblock tm) →
    match_cont prog f' cenv k tk m' bound tbound := by
  intro j cenv k tk m bound tbound tm j' m' h hunchanged hincr hsep hbound htbound
  induction h with
  | match_Kstop cenv m bound tbound gb hg hb htb =>
      cases hg with
      | mk_match_globalenvs DOMAIN IMAGE SYMBOLS FUNCTIONS VARINFOS =>
      refine .match_Kstop cenv m' bound tbound gb ?_ hb htb
      refine .mk_match_globalenvs (fun b hlt => hincr b b 0 (DOMAIN b hlt)) ?_
        SYMBOLS FUNCTIONS VARINFOS
      intro b₁ b₂ delta hj hlt
      cases hold : j b₁ with
      | some bd =>
          rcases bd with ⟨b', d⟩
          have := hincr b₁ b' d hold
          rw [hj] at this
          cases this
          exact IMAGE b₁ b₂ delta hold hlt
      | none =>
          exact absurd (Nat.lt_of_lt_of_le hlt (Nat.le_trans htb htbound))
            (hsep b₁ b₂ delta hold hj).2
  | match_Kseq cenv s k ts tk m bound tbound hs hk hc ih =>
      exact .match_Kseq cenv s k ts tk m' bound tbound hs
        (ih hunchanged hsep hbound htbound) hc
  | match_Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hs₁ hs₂ hk hc ih =>
      exact .match_Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m' bound tbound hs₁ hs₂
        (ih hunchanged hsep hbound htbound) hc
  | match_Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound hs₁ hs₂ hk hc ih =>
      exact .match_Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m' bound tbound hs₁ hs₂
        (ih hunchanged hsep hbound htbound) hc
  | match_Kswitch cenv k tk m bound tbound hk ih =>
      exact .match_Kswitch cenv k tk m' bound tbound
        (ih hunchanged hsep hbound htbound)
  | match_Kcall cenv optid fn e le k tfn te tle tk m hi thi lo tlo bound tbound u
      hfn henv hk hcheck hhi hthi ih =>
      exact .match_Kcall cenv optid fn e le k tfn te tle tk m' hi thi lo tlo bound tbound u
        hfn (match_envs_extcall _ _ _ _ _ _ _ _ _ _ _ _ _ _ henv hunchanged hincr hsep
          (Nat.le_trans hhi hbound) (Nat.le_trans hthi htbound))
        (ih hunchanged hsep
          (Nat.le_trans henv.me_incr (Nat.le_trans hhi hbound))
          (Nat.le_trans henv.me_tincr (Nat.le_trans hthi htbound)))
        hcheck hhi hthi

/-! Invariance by change of bounds -/

theorem match_cont_incr_bounds :
    ∀ f cenv k tk m bound tbound,
    match_cont prog f cenv k tk m bound tbound →
    ∀ bound' tbound',
    Ple bound bound' → Ple tbound tbound' →
    match_cont prog f cenv k tk m bound' tbound' := by
  intro f cenv k tk m bound tbound h
  induction h with
  | match_Kstop cenv m bound tbound gb hg hgb hgt =>
      intro bound' tbound' hb htb
      exact .match_Kstop cenv m bound' tbound' gb hg
        (Nat.le_trans hgb hb) (Nat.le_trans hgt htb)
  | match_Kseq cenv s k ts tk m bound tbound hs hk hc ih =>
      intro bound' tbound' hb htb
      exact .match_Kseq cenv s k ts tk m bound' tbound' hs (ih _ _ hb htb) hc
  | match_Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound h₁ h₂ hk hc ih =>
      intro bound' tbound' hb htb
      exact .match_Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound' tbound' h₁ h₂ (ih _ _ hb htb) hc
  | match_Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound h₁ h₂ hk hc ih =>
      intro bound' tbound' hb htb
      exact .match_Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound' tbound' h₁ h₂ (ih _ _ hb htb) hc
  | match_Kswitch cenv k tk m bound tbound hk ih =>
      intro bound' tbound' hb htb
      exact .match_Kswitch cenv k tk m bound' tbound' (ih _ _ hb htb)
  | match_Kcall cenv optid fn e le k tfn te tle tk m hi thi lo tlo bound tbound u
      hfn henv hk hcheck hhi hthi ih =>
      intro bound' tbound' hb htb
      exact .match_Kcall cenv optid fn e le k tfn te tle tk m hi thi lo tlo bound' tbound' u
        hfn henv hk hcheck (Nat.le_trans hhi hb) (Nat.le_trans hthi htb)

/-! `match_cont` and call continuations. -/

theorem match_cont_change_cenv :
    ∀ f cenv k tk m bound tbound cenv',
    match_cont prog f cenv k tk m bound tbound →
    is_call_cont k →
    match_cont prog f cenv' k tk m bound tbound := by
  intro f cenv k tk m bound tbound cenv' h hc
  cases h with
  | match_Kstop _ m bound tbound gb hg hb htb => exact .match_Kstop cenv' m bound tbound gb hg hb htb
  | match_Kseq => simp [is_call_cont] at hc
  | match_Kloop1 => simp [is_call_cont] at hc
  | match_Kloop2 => simp [is_call_cont] at hc
  | match_Kswitch => simp [is_call_cont] at hc
  | match_Kcall _ optid fn e le k tfn te tle tk m hi thi lo tlo bound tbound u
      hfn henv hk hcheck hb htb =>
      exact .match_Kcall cenv' optid fn e le k tfn te tle tk m hi thi lo tlo bound tbound u
        hfn henv hk hcheck hb htb

theorem match_cont_is_call_cont :
    ∀ f cenv k tk m bound tbound,
    match_cont prog f cenv k tk m bound tbound →
    is_call_cont k →
    is_call_cont tk := by
  intro f cenv k tk m bound tbound h hc
  cases h <;> simp [is_call_cont] at hc ⊢

theorem match_cont_call_cont :
    ∀ f cenv k tk m bound tbound,
    match_cont prog f cenv k tk m bound tbound →
    ∀ cenv',
    match_cont prog f cenv' (call_cont k) (call_cont tk) m bound tbound := by
  intro f cenv k tk m bound tbound h cenv'
  induction h with
  | match_Kstop cenv m bound tbound gb hg hb htb =>
      exact .match_Kstop cenv' m bound tbound gb hg hb htb
  | match_Kseq cenv s k ts tk m bound tbound hs hk hc ih => exact ih
  | match_Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound h₁ h₂ hk hc ih => exact ih
  | match_Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound h₁ h₂ hk hc ih => exact ih
  | match_Kswitch cenv k tk m bound tbound hk ih => exact ih
  | match_Kcall cenv optid fn e le k tfn te tle tk m hi thi lo tlo bound tbound u
      hfn henv hk hcheck hb htb ih =>
      exact .match_Kcall cenv' optid fn e le k tfn te tle tk m hi thi lo tlo bound tbound u
        hfn henv hk hcheck hb htb

/-! `match_cont` and freeing of environment blocks -/

theorem free_list_nextblock :
    ∀ l m m',
    Mem.free_list m l = some m' → Mem.nextblock m' = Mem.nextblock m := by
  intro l
  induction l with
  | nil =>
      intro m m' hf
      simp only [Mem.free_list, Option.some.injEq] at hf
      subst m'
      rfl
  | cons item tail ih =>
      intro m m' hf
      rcases item with ⟨b, lo, hi⟩
      simp only [Mem.free_list] at hf
      cases hstep : Mem.free m b lo hi with
      | none => simp [hstep] at hf
      | some mnext =>
          rw [hstep] at hf
          rw [ih _ _ hf, Mem.nextblock_free hstep]

theorem free_list_load :
    ∀ chunk b' l m m',
    Mem.free_list m l = some m' →
    (∀ b lo hi, (b, lo, hi) ∈ l → Plt b' b) →
    Mem.load chunk m' b' 0 = Mem.load chunk m b' 0 := by
  intro chunk b' l
  induction l with
  | nil =>
      intro m m' hf _
      simp only [Mem.free_list, Option.some.injEq] at hf
      subst m'
      rfl
  | cons item tail ih =>
      intro m m' hf hout
      rcases item with ⟨fb, lo, hi⟩
      simp only [Mem.free_list] at hf
      cases hstep : Mem.free m fb lo hi with
      | none => simp [hstep] at hf
      | some mnext =>
          rw [hstep] at hf
          have hlt : Plt b' fb := hout fb lo hi (by simp)
          rw [ih _ _ hf (fun b lo hi hmem => hout b lo hi (by simp [hmem]))]
          exact Mem.load_free hstep _ _ _ (Or.inl (Nat.ne_of_lt hlt))

theorem match_cont_free_env :
    ∀ f cenv e le m lo hi te tle tm tlo thi k tk m' tm',
    match_envs f cenv e le m lo hi te tle tlo thi →
    match_cont prog f cenv k tk m lo tlo →
    Ple hi (Mem.nextblock m) →
    Ple thi (Mem.nextblock tm) →
    Mem.free_list m (blocks_of_env ge e) = some m' →
    Mem.free_list tm (blocks_of_env tge te) = some tm' →
    match_cont prog f cenv k tk m' (Mem.nextblock m') (Mem.nextblock tm') := by
  intro f cenv e le m lo hi te tle tm tlo thi k tk m' tm' H H0 H1 H2 H3 H4
  apply match_cont_incr_bounds _ _ _ _ _ lo tlo
  · apply match_cont_invariant _ _ _ _ _ _ _ _ _ H0
    · intro b chunk v _ hb hl
      rw [free_list_load chunk b _ m m' H3]
      · exact hl
      · intro fb blo bhi hmem
        simp only [blocks_of_env, List.mem_map] at hmem
        obtain ⟨⟨id, sb, ty⟩, helem, heq⟩ := hmem
        simp only [block_of_binding, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        have he := PTree.elements_complete e id (sb, ty) helem
        exact Nat.lt_of_lt_of_le hb (H.me_range id sb ty he).1
    · exact inject_incr_refl f
    · intros; rfl
    · intros; rfl
  · rw [free_list_nextblock _ _ _ H3]
    exact Nat.le_trans H.me_incr H1
  · rw [free_list_nextblock _ _ _ H4]
    exact Nat.le_trans H.me_tincr H2

/-! Matching of global environments -/

theorem match_cont_globalenv :
    ∀ f cenv k tk m bound tbound,
    match_cont prog f cenv k tk m bound tbound →
    ∃ bound, match_globalenvs prog f bound := by
  intro f cenv k tk m bound tbound h
  induction h with
  | match_Kstop cenv m bound tbound gb hg hb htb => exact ⟨gb, hg⟩
  | match_Kseq cenv s k ts tk m bound tbound hs hk hc ih => exact ih
  | match_Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound h₁ h₂ hk hc ih => exact ih
  | match_Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound h₁ h₂ hk hc ih => exact ih
  | match_Kswitch cenv k tk m bound tbound hk ih => exact ih
  | match_Kcall cenv optid fn e le k tfn te tle tk m hi thi lo tlo bound tbound u
      hfn henv hk hcheck hb htb ih => exact ih

-- Rocq: Hint Resolve match_cont_globalenv: compat.

include TRANSF in
theorem match_cont_find_funct :
    ∀ f cenv k tk m bound tbound vf fd tvf,
    match_cont prog f cenv k tk m bound tbound →
    Globalenvs.Genv.find_funct (genv.genv_genv ge) vf = some fd →
    Val.inject f vf tvf →
    ∃ tfd, Globalenvs.Genv.find_funct (genv.genv_genv tge) tvf = some tfd ∧ transf_fundef fd = OK tfd := by
  intro f cenv k tk m bound tbound vf fd tvf H H0 H1
  obtain ⟨globalBound, hg⟩ := match_cont_globalenv _ _ _ _ _ _ _ H
  cases hg with
  | mk_match_globalenvs DOMAIN IMAGE SYMBOLS FUNCTIONS VARINFOS =>
  cases H1 with
  | inject_ptr b₁ ofs₁ b₂ ofs₂ delta hj hofs =>
      unfold Globalenvs.Genv.find_funct at H0
      by_cases hz : ofs₁ = Ptrofs.zero
      · simp only [if_pos hz] at H0
        have hident := DOMAIN b₁ (FUNCTIONS b₁ fd H0)
        rw [hj] at hident
        cases hident
        have hofsZero : ofs₂ = Ptrofs.zero := by
          rw [hofs]
          simpa [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr] using
            (show ofs₁ = Ptrofs.zero from hz)
        obtain ⟨tfd, ht, hm⟩ := function_ptr_translated TRANSF b₁ fd H0
        refine ⟨tfd, ?_, hm⟩
        simp only [Globalenvs.Genv.find_funct, hofsZero]
        simpa using ht
      · simp [hz] at H0
  | val_inject_undef v => simp [Globalenvs.Genv.find_funct] at H0
  | inject_int i => simp [Globalenvs.Genv.find_funct] at H0
  | inject_long i => simp [Globalenvs.Genv.find_funct] at H0
  | inject_float f => simp [Globalenvs.Genv.find_funct] at H0
  | inject_single f => simp [Globalenvs.Genv.find_funct] at H0

/-! Relating execution states -/

variable (prog) in
inductive match_states : state → state → Prop where
  | match_regular_states
      (f : function) (s : statement) (k : cont) (e : env) (le : temp_env) (m : Mem.mem)
      (tf : function) (ts : statement) (tk : cont) (te : env) (tle : temp_env) (tm : Mem.mem)
      (j : meminj) (lo hi tlo thi : block)
      (TRF : transf_function f = OK tf)
      (TRS : simpl_stmt (cenv_for f) s = OK ts)
      (MENV : match_envs j (cenv_for f) e le m lo hi te tle tlo thi)
      (MCONT : match_cont prog j (cenv_for f) k tk m lo tlo)
      (MINJ : Mem.inject j m tm)
      (COMPAT : compat_cenv (addr_taken_stmt s) (cenv_for f))
      (BOUND : Ple hi (Mem.nextblock m))
      (TBOUND : Ple thi (Mem.nextblock tm)) :
      match_states (State f s k e le m)
                   (State tf ts tk te tle tm)
  | match_call_state
      (fd : fundef) (vargs : List val) (k : cont) (m : Mem.mem) (tfd : fundef) (tvargs : List val)
      (tk : cont) (tm : Mem.mem) (j : meminj) (targs : List type) (tres : type)
      (cconv : AST.calling_convention)
      (TRFD : transf_fundef fd = OK tfd)
      (MCONT : ∀ cenv, match_cont prog j cenv k tk m (Mem.nextblock m) (Mem.nextblock tm))
      (MINJ : Mem.inject j m tm)
      (AINJ : Val.inject_list j vargs tvargs)
      (FUNTY : type_of_fundef fd = Tfunction targs tres cconv)
      (ANORM : val_casted_list vargs targs) :
      match_states (Callstate fd vargs k m)
                   (Callstate tfd tvargs tk tm)
  | match_return_state
      (v : val) (k : cont) (m : Mem.mem) (tv : val) (tk : cont) (tm : Mem.mem) (j : meminj)
      (MCONT : ∀ cenv, match_cont prog j cenv k tk m (Mem.nextblock m) (Mem.nextblock tm))
      (MINJ : Mem.inject j m tm)
      (RINJ : Val.inject j v tv) :
      match_states (Returnstate v k m)
                   (Returnstate tv tk tm)

/-! The simulation diagrams -/

theorem is_liftable_var_charact :
    ∀ cenv a,
    match is_liftable_var cenv a with
    | some id => ∃ ty, a = Evar id ty ∧ VSet.mem id cenv = true
    | none => match a with | Evar id _ty => VSet.mem id cenv = false | _ => True := by
  intro cenv a
  cases a <;> simp only [is_liftable_var]
  case Evar id ty =>
    cases h : VSet.mem id cenv <;> simp [h]

private theorem simpl_lblstmt_cons_inv {cenv : compilenv} {case : Option Int}
    {s : statement} {ls tls : labeled_statements}
    (h : simpl_lblstmt cenv (LScons case s ls) = OK tls) :
    ∃ ts tls', simpl_stmt cenv s = OK ts ∧ simpl_lblstmt cenv ls = OK tls' ∧
      tls = LScons case ts tls' := by
  simp only [simpl_lblstmt, res_bind_eq, Errors.bind] at h
  split at h <;> try contradiction
  next ts hs =>
    split at h <;> try contradiction
    next tls' hls =>
      injection h with heq
      exact ⟨ts, tls', hs, hls, heq.symm⟩

theorem simpl_select_switch :
    ∀ cenv n ls tls,
    simpl_lblstmt cenv ls = OK tls →
    simpl_lblstmt cenv (select_switch n ls) = OK (select_switch n tls) := by
  intro cenv n
  have DFL : ∀ ls tls,
      simpl_lblstmt cenv ls = OK tls →
      simpl_lblstmt cenv (select_switch_default ls) = OK (select_switch_default tls) := by
    apply Clight.labeled_statements.rec
      (motive_1 := fun _ => True)
      (motive_2 := fun ls => ∀ tls, simpl_lblstmt cenv ls = OK tls →
        simpl_lblstmt cenv (select_switch_default ls) = OK (select_switch_default tls))
    all_goals try (intros; exact True.intro)
    case LSnil => intro tls h; injection h with heq; subst tls; rfl
    case LScons =>
        intro case s rest _ ih tls h
        obtain ⟨ts, trest, hs, hrest, rfl⟩ := simpl_lblstmt_cons_inv h
        cases case with
        | none => exact h
        | some n => exact ih trest hrest
  have CASE : ∀ ls tls,
      simpl_lblstmt cenv ls = OK tls →
      match select_switch_case n ls with
      | none => select_switch_case n tls = none
      | some ls' =>
          ∃ tls', select_switch_case n tls = some tls' ∧ simpl_lblstmt cenv ls' = OK tls' := by
    apply Clight.labeled_statements.rec
      (motive_1 := fun _ => True)
      (motive_2 := fun ls => ∀ tls, simpl_lblstmt cenv ls = OK tls →
        match select_switch_case n ls with
        | none => select_switch_case n tls = none
        | some ls' =>
            ∃ tls', select_switch_case n tls = some tls' ∧ simpl_lblstmt cenv ls' = OK tls')
    all_goals try (intros; exact True.intro)
    case LSnil => intro tls h; injection h with heq; subst tls; rfl
    case LScons =>
        intro case s rest _ ih tls h
        obtain ⟨ts, trest, hs, hrest, rfl⟩ := simpl_lblstmt_cons_inv h
        cases case with
        | none => exact ih trest hrest
        | some c =>
            by_cases heq : c = n
            · subst heq
              simp only [select_switch_case, if_true]
              exact ⟨LScons (some c) ts trest, rfl, by simp only [simpl_lblstmt, hs, hrest]; rfl⟩
            · simpa [select_switch_case, heq] using ih trest hrest
  intro ls tls H
  unfold select_switch
  have hc := CASE ls tls H
  cases hs : select_switch_case n ls with
  | none =>
      rw [hs] at hc
      simp only [hc]
      exact DFL ls tls H
  | some ls' =>
      rw [hs] at hc
      obtain ⟨tls', ht, htrans⟩ := hc
      simp only [ht]
      exact htrans

theorem simpl_seq_of_labeled_statement :
    ∀ cenv ls tls,
    simpl_lblstmt cenv ls = OK tls →
    simpl_stmt cenv (seq_of_labeled_statement ls) = OK (seq_of_labeled_statement tls) := by
  intro cenv ls
  induction ls using Clight.labeled_statements.rec
    (motive_1 := fun _ => True)
  all_goals try trivial
  case LSnil =>
      intro tls h
      simp [simpl_lblstmt] at h
      subst tls
      rfl
  case LScons case s rest _ ih =>
      intro tls h
      obtain ⟨ts, trest, hs, hrest, rfl⟩ := simpl_lblstmt_cons_inv h
      simp only [seq_of_labeled_statement, simpl_stmt, hs, ih trest hrest]
      rfl

theorem compat_cenv_select_switch :
    ∀ cenv n ls,
    compat_cenv (addr_taken_lblstmt ls) cenv →
    compat_cenv (addr_taken_lblstmt (select_switch n ls)) cenv := by
  intro cenv n
  have DFL : ∀ ls,
      compat_cenv (addr_taken_lblstmt ls) cenv →
      compat_cenv (addr_taken_lblstmt (select_switch_default ls)) cenv := by
    apply Clight.labeled_statements.rec
      (motive_1 := fun _ => True)
      (motive_2 := fun ls => compat_cenv (addr_taken_lblstmt ls) cenv →
        compat_cenv (addr_taken_lblstmt (select_switch_default ls)) cenv)
    all_goals try (intros; exact True.intro)
    case LSnil => intro _; exact compat_cenv_empty cenv
    case LScons =>
        intro case s rest _ ih hcompat
        cases case with
        | none => exact hcompat
        | some n => exact ih (compat_cenv_union_r _ _ _ hcompat)
  have CASE : ∀ ls ls',
      compat_cenv (addr_taken_lblstmt ls) cenv →
      select_switch_case n ls = some ls' →
      compat_cenv (addr_taken_lblstmt ls') cenv := by
    apply Clight.labeled_statements.rec
      (motive_1 := fun _ => True)
      (motive_2 := fun ls => ∀ ls',
        compat_cenv (addr_taken_lblstmt ls) cenv →
        select_switch_case n ls = some ls' →
        compat_cenv (addr_taken_lblstmt ls') cenv)
    all_goals try (intros; exact True.intro)
    case LSnil => intro selected hcompat hfind; contradiction
    case LScons =>
        intro case s rest _ ih selected hcompat hfind
        cases case with
        | none => exact ih selected (compat_cenv_union_r _ _ _ hcompat) hfind
        | some c =>
            by_cases heq : c = n
            · simp [select_switch_case, heq] at hfind
              subst selected
              exact hcompat
            · exact ih selected (compat_cenv_union_r _ _ _ hcompat)
                (by simpa [select_switch_case, heq] using hfind)
  intro ls H
  unfold select_switch
  cases hc : select_switch_case n ls with
  | none => exact DFL ls H
  | some ls' => exact CASE ls ls' H hc

theorem addr_taken_seq_of_labeled_statement :
    ∀ ls, addr_taken_stmt (seq_of_labeled_statement ls) = addr_taken_lblstmt ls := by
  intro ls
  induction ls using Clight.labeled_statements.rec
    (motive_1 := fun _ => True)
  all_goals try trivial
  case LScons case s rest _ ih =>
      simp only [seq_of_labeled_statement, addr_taken_stmt, addr_taken_lblstmt]
      rw [ih]

section FIND_LABEL

-- Lean: the section variables determined by the hypotheses are implicit (CONVENTIONS P8).
variable {f : meminj}
variable {cenv : compilenv}
variable {m : Mem.mem}
variable {bound tbound : block}
variable (lbl : AST.ident)

theorem simpl_find_label :
    ∀ s k ts tk,
    simpl_stmt cenv s = OK ts →
    match_cont prog f cenv k tk m bound tbound →
    compat_cenv (addr_taken_stmt s) cenv →
    match find_label lbl s k with
    | none =>
        find_label lbl ts tk = none
    | some (s', k') =>
        ∃ ts', ∃ tk',
           find_label lbl ts tk = some (ts', tk')
        ∧ compat_cenv (addr_taken_stmt s') cenv
        ∧ simpl_stmt cenv s' = OK ts'
        ∧ match_cont prog f cenv k' tk' m bound tbound := by
  intro s k ts tk htrans hcont hcompat
  induction s using Clight.statement.rec
    (motive_2 := fun ls => ∀ tls k tk,
      simpl_lblstmt cenv ls = .OK tls →
      match_cont prog f cenv k tk m bound tbound →
      compat_cenv (addr_taken_lblstmt ls) cenv →
      match find_label_ls lbl ls k with
      | none => find_label_ls lbl tls tk = none
      | some (s', k') =>
          ∃ ts' tk', find_label_ls lbl tls tk = some (ts', tk') ∧
            compat_cenv (addr_taken_stmt s') cenv ∧ simpl_stmt cenv s' = .OK ts' ∧
            match_cont prog f cenv k' tk' m bound tbound)
    generalizing ts k tk with
  | Sskip =>
      injection htrans with hts
      subst ts
      rfl
  | Sassign lhs rhs =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans
      <;> injection htrans with hts
      <;> subst ts
      <;> simp [Sset_debug, Compopts.debug, find_label]
  | Sset id rhs =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next u hu =>
        injection htrans with hts
        subst ts
        rfl
  | Scall optid fn args =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next u hu =>
        injection htrans with hts
        subst ts
        rfl
  | Sbuiltin optid ef tyargs args =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next u hu =>
        injection htrans with hts
        subst ts
        rfl
  | Ssequence s₁ s₂ ih₁ ih₂ =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next ts₁ hs₁ =>
        split at htrans <;> try contradiction
        next ts₂ hs₂ =>
          injection htrans with hts
          subst ts
          have hc₁ : compat_cenv (addr_taken_stmt s₁) cenv := (compat_cenv_union_l _ _ _ hcompat)
          have hc₂ : compat_cenv (addr_taken_stmt s₂) cenv := (compat_cenv_union_r _ _ _ hcompat)
          have hm₁ : match_cont prog f cenv (.Kseq s₂ k) (.Kseq ts₂ tk) m bound tbound :=
            .match_Kseq cenv s₂ k ts₂ tk m bound tbound hs₂ hcont hc₂
          have h₁ := ih₁ (.Kseq s₂ k) ts₁ (.Kseq ts₂ tk) hs₁ hm₁ hc₁
          cases hf₁ : find_label lbl s₁ (.Kseq s₂ k) with
          | none =>
              rw [hf₁] at h₁
              simp only [find_label, hf₁, h₁]
              exact ih₂ k ts₂ tk hs₂ hcont hc₂
          | some sk =>
              rcases sk with ⟨s', k'⟩
              rw [hf₁] at h₁
              rcases h₁ with ⟨ts', tk', hfind, hc, ht, hk⟩
              simp only [find_label, hf₁, hfind]
              exact ⟨ts', tk', rfl, hc, ht, hk⟩
  | Sifthenelse a s₁ s₂ ih₁ ih₂ =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next ts₁ hs₁ =>
        split at htrans <;> try contradiction
        next ts₂ hs₂ =>
          injection htrans with hts
          subst ts
          have hc₁ : compat_cenv (addr_taken_stmt s₁) cenv := (compat_cenv_union_l _ _ _ (compat_cenv_union_r _ _ _ hcompat))
          have hc₂ : compat_cenv (addr_taken_stmt s₂) cenv := (compat_cenv_union_r _ _ _ (compat_cenv_union_r _ _ _ hcompat))
          have h₁ := ih₁ k ts₁ tk hs₁ hcont hc₁
          cases hf₁ : find_label lbl s₁ k with
          | none =>
              rw [hf₁] at h₁
              simp only [find_label, hf₁, h₁]
              exact ih₂ k ts₂ tk hs₂ hcont hc₂
          | some sk =>
              rcases sk with ⟨s', k'⟩
              rw [hf₁] at h₁
              rcases h₁ with ⟨ts', tk', hfind, hc, ht, hk⟩
              simp only [find_label, hf₁, hfind]
              exact ⟨ts', tk', rfl, hc, ht, hk⟩
  | Sloop s₁ s₂ ih₁ ih₂ =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next ts₁ hs₁ =>
        split at htrans <;> try contradiction
        next ts₂ hs₂ =>
          injection htrans with hts
          subst ts
          have hm₁ : match_cont prog f cenv (.Kloop1 s₁ s₂ k) (.Kloop1 ts₁ ts₂ tk)
              m bound tbound := .match_Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound
                hs₁ hs₂ hcont hcompat
          have h₁ := ih₁ (.Kloop1 s₁ s₂ k) ts₁ (.Kloop1 ts₁ ts₂ tk)
            hs₁ hm₁ (compat_cenv_union_l _ _ _ hcompat)
          cases hf₁ : find_label lbl s₁ (.Kloop1 s₁ s₂ k) with
          | none =>
              rw [hf₁] at h₁
              simp only [find_label, hf₁, h₁]
              exact ih₂ (.Kloop2 s₁ s₂ k) ts₂ (.Kloop2 ts₁ ts₂ tk) hs₂
                (.match_Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m bound tbound
                  hs₁ hs₂ hcont hcompat) (compat_cenv_union_r _ _ _ hcompat)
          | some sk =>
              rcases sk with ⟨s', k'⟩
              rw [hf₁] at h₁
              rcases h₁ with ⟨ts', tk', hfind, hc, ht, hk⟩
              simp only [find_label, hf₁, hfind]
              exact ⟨ts', tk', rfl, hc, ht, hk⟩
  | Sbreak =>
      injection htrans with hts
      subst ts
      rfl
  | Scontinue =>
      injection htrans with hts
      subst ts
      rfl
  | Sreturn r =>
      injection htrans with hts
      subst ts
      rfl
  | Sswitch a ls ih =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next tls hls =>
        injection htrans with hts
        subst ts
        simpa only [find_label] using
          ih tls (.Kswitch k) (.Kswitch tk) hls (.match_Kswitch cenv k tk m bound tbound hcont)
            (compat_cenv_union_r _ _ _ hcompat)
  | Slabel lbl' body ih =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next tbody hb =>
        injection htrans with hts
        subst ts
        by_cases heq : lbl = lbl'
        · simp only [find_label, heq, if_true]
          exact ⟨tbody, tk, rfl, hcompat, hb, hcont⟩
        · simpa [find_label, heq] using
            ih k tbody tk hb hcont hcompat
  | Sgoto target =>
      injection htrans with hts
      subst ts
      rfl
  | LSnil tls k tk htrans hcont hcompat =>
      injection htrans with htls
      subst tls
      rfl
  | LScons c s rest ihs ihrest tls k tk htrans hcont hcompat =>
      simp only [simpl_lblstmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next ts hs =>
        split at htrans <;> try contradiction
        next trest hrest =>
          injection htrans with htls
          subst tls
          have hseq : simpl_stmt cenv (seq_of_labeled_statement rest) =
              .OK (seq_of_labeled_statement trest) :=
            simpl_seq_of_labeled_statement _ _ _ hrest
          have hcRest : compat_cenv (addr_taken_lblstmt rest) cenv := (compat_cenv_union_r _ _ _ hcompat)
          have hm : match_cont prog f cenv
              (.Kseq (seq_of_labeled_statement rest) k)
              (.Kseq (seq_of_labeled_statement trest) tk) m bound tbound :=
            .match_Kseq cenv _ k _ tk m bound tbound hseq hcont
              (by simpa only [addr_taken_seq_of_labeled_statement] using hcRest)
          have hsfind := ihs
            (.Kseq (seq_of_labeled_statement rest) k) ts
            (.Kseq (seq_of_labeled_statement trest) tk)
            hs hm (compat_cenv_union_l _ _ _ hcompat)
          cases hf : find_label lbl s
              (.Kseq (seq_of_labeled_statement rest) k) with
          | none =>
              rw [hf] at hsfind
              simp only [find_label_ls, hf, hsfind]
              exact ihrest trest k tk hrest hcont hcRest
          | some sk =>
              rcases sk with ⟨s', k'⟩
              rw [hf] at hsfind
              rcases hsfind with ⟨ts', tk', hfind, hc, ht, hk⟩
              simp only [find_label_ls, hf, hfind]
              exact ⟨ts', tk', rfl, hc, ht, hk⟩

theorem simpl_find_label_ls :
    ∀ ls k tls tk,
    simpl_lblstmt cenv ls = OK tls →
    match_cont prog f cenv k tk m bound tbound →
    compat_cenv (addr_taken_lblstmt ls) cenv →
    match find_label_ls lbl ls k with
    | none =>
        find_label_ls lbl tls tk = none
    | some (s', k') =>
        ∃ ts', ∃ tk',
           find_label_ls lbl tls tk = some (ts', tk')
        ∧ compat_cenv (addr_taken_stmt s') cenv
        ∧ simpl_stmt cenv s' = OK ts'
        ∧ match_cont prog f cenv k' tk' m bound tbound := by
  intro ls k tls tk htrans hcont hcompat
  induction ls using Clight.labeled_statements.rec
    (motive_1 := fun _ => True) generalizing tls k tk
  all_goals try exact True.intro
  case LSnil =>
      injection htrans with htls
      subst tls
      rfl
  case LScons case s rest ihs ihrest =>
      simp only [simpl_lblstmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next ts hs =>
        split at htrans <;> try contradiction
        next trest hrest =>
          injection htrans with htls
          subst tls
          have hseq : simpl_stmt cenv (seq_of_labeled_statement rest) =
              .OK (seq_of_labeled_statement trest) :=
            simpl_seq_of_labeled_statement _ _ _ hrest
          have hcRest : compat_cenv (addr_taken_lblstmt rest) cenv := (compat_cenv_union_r _ _ _ hcompat)
          have hm : match_cont prog f cenv
              (.Kseq (seq_of_labeled_statement rest) k)
              (.Kseq (seq_of_labeled_statement trest) tk) m bound tbound :=
            .match_Kseq cenv _ k _ tk m bound tbound hseq hcont
              (by simpa only [addr_taken_seq_of_labeled_statement] using hcRest)
          have hsfind := simpl_find_label lbl s
            (.Kseq (seq_of_labeled_statement rest) k) ts
            (.Kseq (seq_of_labeled_statement trest) tk)
            hs hm (compat_cenv_union_l _ _ _ hcompat)
          cases hf : find_label lbl s
              (.Kseq (seq_of_labeled_statement rest) k) with
          | none =>
              rw [hf] at hsfind
              simp only [find_label_ls, hf, hsfind]
              exact ihrest k trest tk hrest hcont hcRest
          | some sk =>
              rcases sk with ⟨s', k'⟩
              rw [hf] at hsfind
              rcases hsfind with ⟨ts', tk', hfind, hc, ht, hk⟩
              simp only [find_label_ls, hf, hfind]
              exact ⟨ts', tk', rfl, hc, ht, hk⟩


theorem find_label_store_params :
    ∀ s k params, find_label lbl (store_params cenv params s) k = find_label lbl s k := by
  intro s k params
  induction params with
  | nil => rfl
  | cons hd params ih =>
      rcases hd with ⟨id, ty⟩
      simp only [store_params]
      cases hlift : VSet.mem id cenv
      · simp [find_label, ih]
      · cases hnorm : Conventions1.parameter_needs_normalization (argtype_of_type ty)
        · simp [find_label, ih]
        · simp [find_label, ih]

theorem find_label_add_debug_vars :
    ∀ s k vars, find_label lbl (add_debug_vars vars s) k = find_label lbl s k := by
  intro s k vars
  -- Lean: the port's `Compopts.debug` is `false`.
  simp [add_debug_vars, Compopts.debug]

theorem find_label_add_debug_params :
    ∀ s k vars, find_label lbl (add_debug_params vars s) k = find_label lbl s k := by
  intro s k vars
  simp [add_debug_params, Compopts.debug]

end FIND_LABEL

/-! Lean: the private lemmas below are the cases of `step_simulation` (the old port's
`simulate*` lemmas), stated with the result shape of `step_simulation`. -/

variable (prog tprog) in
private def StepSimResult (S2 S1' : state) (t : Events.trace) : Prop :=
  ∃ S2', plus (fun g => step2 g S) (Clight.globalenv tprog) S1' t S2' ∧ match_states prog S2 S2'

private theorem transf_function_find_label_body {f tf : function}
    (h : transf_function f = OK tf) (lbl : label) (k : cont) :
    ∃ tbody, simpl_stmt (cenv_for f) f.fn_body = .OK tbody ∧
      find_label lbl tf.fn_body k = find_label lbl tbody k := by
  simp only [transf_function] at h
  split at h
  · cases hbody : simpl_stmt (cenv_for f) f.fn_body with
    | Error msg => rw [hbody] at h; cases h
    | OK tbody =>
        rw [hbody] at h
        injection h with htf
        subst tf
        refine ⟨tbody, rfl, ?_⟩
        rw [find_label_add_debug_params, find_label_store_params, find_label_add_debug_vars]
  · cases h

include TRANSF in
private theorem simulateSet {f : function} {id : AST.ident} {a : expr} {k : cont}
    {e : env} {le : temp_env} {m : Mem.mem} {v : val} {target : state}
    (heval : eval_expr (ge) e le m a v)
    (hm : match_states prog
      (.State f (.Sset id a) k e le m) target) :
    StepSimResult prog tprog S (.State f .Sskip k e (le.set id v) m) target Events.E0 := by
  cases hm with
  | match_regular_states f s k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next u hcheck =>
        injection htrans with hts
        subst ts
        have hglob := match_cont_globalenv _ _ _ _ _ _ _ hcont
        obtain ⟨tv, heval', hinj⟩ :=
          eval_simpl_expr TRANSF henv hmem hglob _ _ heval hcompat
        refine ⟨.State tf .Sskip tk te (tle.set id tv) tm,
          plus_one _ _ _ _ (.step_set tf id (simpl_expr (cenv_for f) a) tk te tle tm tv heval'), ?_⟩
        exact .match_regular_states f .Sskip k e (le.set id v) m tf .Sskip tk te (tle.set id tv) tm j lo hi tlo thi hfun rfl (match_envs_set_temp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ henv hinj hcheck) hcont hmem
          (compat_cenv_empty _) hhi hthi

private theorem simulateSequence {f : function} {s₁ s₂ : statement} {k : cont}
    {e : env} {le : temp_env} {m : Mem.mem} {target : state}
    (hm : match_states prog
      (.State f (.Ssequence s₁ s₂) k e le m) target) :
    StepSimResult prog tprog S (.State f s₁ (.Kseq s₂ k) e le m) target Events.E0 := by
  cases hm with
  | match_regular_states f s k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next ts₁ hs₁ =>
        split at htrans <;> try contradiction
        next ts₂ hs₂ =>
          injection htrans with hts
          subst ts
          refine ⟨.State tf ts₁ (.Kseq ts₂ tk) te tle tm,
            plus_one _ _ _ _ (.step_seq tf ts₁ ts₂ tk te tle tm), ?_⟩
          exact .match_regular_states f s₁ (.Kseq s₂ k) e le m tf ts₁ (.Kseq ts₂ tk) te tle tm j lo hi tlo thi hfun hs₁ henv
            (.match_Kseq (cenv_for f) s₂ k ts₂ tk m lo tlo hs₂ hcont (compat_cenv_union_r _ _ _ hcompat))
            hmem (compat_cenv_union_l _ _ _ hcompat) hhi hthi

include TRANSF in
private theorem simulateIf {f : function} {a : expr} {s₁ s₂ : statement}
    {k : cont} {e : env} {le : temp_env} {m : Mem.mem} {v : val} {b : Bool}
    {target : state}
    (heval : eval_expr (ge) e le m a v)
    (hbool : bool_val v a.typeof m = some b)
    (hm : match_states prog
      (.State f (.Sifthenelse a s₁ s₂) k e le m) target) :
    StepSimResult prog tprog S (.State f (if b then s₁ else s₂) k e le m) target Events.E0 := by
  cases hm with
  | match_regular_states f s k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next ts₁ hs₁ =>
        split at htrans <;> try contradiction
        next ts₂ hs₂ =>
          injection htrans with hts
          subst ts
          have hglob := match_cont_globalenv _ _ _ _ _ _ _ hcont
          obtain ⟨tv, heval', hinj⟩ :=
            eval_simpl_expr TRANSF henv hmem hglob _ _ heval (compat_cenv_union_l _ _ _ hcompat)
          have hbool' := bool_val_inject _ _ _ _ _ _ _ hbool hinj hmem
          have hstep : step2 tge S
              (.State tf (.Sifthenelse (simpl_expr (cenv_for f) a) ts₁ ts₂) tk te tle tm)
              Events.E0 (.State tf (if b then ts₁ else ts₂) tk te tle tm) :=
            .step_ifthenelse tf (simpl_expr (cenv_for f) a) ts₁ ts₂ tk te tle tm tv b
              heval' (by simpa only [typeof_simpl_expr] using hbool')
          refine ⟨_, plus_one _ _ _ _ hstep, ?_⟩
          cases b
          · exact .match_regular_states f s₂ k e le m tf ts₂ tk te tle tm j lo hi tlo thi
              hfun hs₂ henv hcont hmem
              (compat_cenv_union_r _ _ _ (compat_cenv_union_r _ _ _ hcompat)) hhi hthi
          · exact .match_regular_states f s₁ k e le m tf ts₁ tk te tle tm j lo hi tlo thi
              hfun hs₁ henv hcont hmem
              (compat_cenv_union_l _ _ _ (compat_cenv_union_r _ _ _ hcompat)) hhi hthi

private theorem simulateLoop {f : function} {s₁ s₂ : statement} {k : cont}
    {e : env} {le : temp_env} {m : Mem.mem} {target : state}
    (hm : match_states prog
      (.State f (.Sloop s₁ s₂) k e le m) target) :
    StepSimResult prog tprog S (.State f s₁ (.Kloop1 s₁ s₂ k) e le m) target Events.E0 := by
  cases hm with
  | match_regular_states f s k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next ts₁ hs₁ =>
        split at htrans <;> try contradiction
        next ts₂ hs₂ =>
          injection htrans with hts
          subst ts
          refine ⟨.State tf ts₁ (.Kloop1 ts₁ ts₂ tk) te tle tm,
            plus_one _ _ _ _ (.step_loop tf ts₁ ts₂ tk te tle tm), ?_⟩
          exact .match_regular_states f s₁ (.Kloop1 s₁ s₂ k) e le m tf ts₁ (.Kloop1 ts₁ ts₂ tk) te tle tm j lo hi tlo thi hfun hs₁ henv
            (.match_Kloop1 (cenv_for f) s₁ s₂ k ts₁ ts₂ tk m lo tlo hs₁ hs₂ hcont hcompat)
            hmem (compat_cenv_union_l _ _ _ hcompat) hhi hthi

include TRANSF in
private theorem simulateCall {f : function} {optid : Option AST.ident} {a : expr}
    {args : List expr} {k : cont} {e : env} {le : temp_env}
    {m : Mem.mem} {tyargs : List type} {tyres : type} {cc : AST.calling_convention}
    {vf : val} {vargs : List val} {fd : fundef} {target : state}
    (hclass : classify_fun a.typeof = .fun_case_f tyargs tyres cc)
    (heval : eval_expr (ge) e le m a vf)
    (hargs : eval_exprlist (ge) e le m args tyargs vargs)
    (hfind : Globalenvs.Genv.find_funct (ge).genv_genv vf = some fd)
    (htype : type_of_fundef fd = .Tfunction tyargs tyres cc)
    (hm : match_states prog
      (.State f (.Scall optid a args) k e le m) target) :
    StepSimResult prog tprog S
      (.Callstate fd vargs (.Kcall optid f e le k) m) target Events.E0 := by
  cases hm with
  | match_regular_states f s k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next u hcheck =>
        injection htrans with hts
        subst ts
        have hglob := match_cont_globalenv _ _ _ _ _ _ _ hcont
        obtain ⟨tvf, heval', hinjf⟩ :=
          eval_simpl_expr TRANSF henv hmem hglob _ _ heval (compat_cenv_union_l _ _ _ hcompat)
        obtain ⟨hcasted, tvargs, hargs', hinjargs⟩ :=
          eval_simpl_exprlist TRANSF henv hmem hglob _ _ _ hargs (compat_cenv_union_r _ _ _ hcompat)
        obtain ⟨tfd, hfind', hfd⟩ := match_cont_find_funct TRANSF _ _ _ _ _ _ _ _ _ _ hcont hfind hinjf
        have htfd : type_of_fundef tfd = .Tfunction tyargs tyres cc := by
          rw [type_of_fundef_preserved _ _ hfd]
          exact htype
        have hstep : step2 tge S
            (.State tf (.Scall optid (simpl_expr (cenv_for f) a)
              (simpl_exprlist (cenv_for f) args)) tk te tle tm) Events.E0
            (.Callstate tfd tvargs (.Kcall optid tf te tle tk) tm) :=
          .step_call tf optid (simpl_expr (cenv_for f) a)
            (simpl_exprlist (cenv_for f) args) tk te tle tm tyargs tyres cc
            tvf tvargs tfd (by simpa only [typeof_simpl_expr] using hclass)
            heval' hargs' hfind' htfd
        refine ⟨_, plus_one _ _ _ _ hstep, ?_⟩
        apply match_states.match_call_state fd vargs (.Kcall optid f e le k) m tfd tvargs (.Kcall optid tf te tle tk) tm j tyargs tyres cc
        · exact hfd
        · intro cenv'
          exact .match_Kcall cenv' optid f e le k tf te tle tk m hi thi lo tlo
            m.nextblock tm.nextblock u hfun henv hcont hcheck hhi hthi
        · exact hmem
        · exact hinjargs
        · exact htype
        · exact hcasted

private theorem simulateSkipSequence {f : function} {s : statement} {k : cont}
    {e : env} {le : temp_env} {m : Mem.mem} {target : state}
    (hm : match_states prog
      (.State f .Sskip (.Kseq s k) e le m) target) :
    StepSimResult prog tprog S (.State f s k e le m) target Events.E0 := by
  cases hm with
  | match_regular_states f source ksource e le m tf tsource tcont te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      injection htrans with hts
      subst tsource
      cases hcont with
      | match_Kseq cenv s k ts tk m lo tlo hs hcont hc =>
          refine ⟨.State tf ts tk te tle tm,
            plus_one _ _ _ _ (.step_skip_seq tf ts tk te tle tm), ?_⟩
          exact .match_regular_states f s k e le m tf ts tk te tle tm j lo hi tlo thi
            hfun hs henv hcont hmem hc hhi hthi

private theorem simulateContinueSequence {f : function} {s : statement} {k : cont}
    {e : env} {le : temp_env} {m : Mem.mem} {target : state}
    (hm : match_states prog
      (.State f .Scontinue (.Kseq s k) e le m) target) :
    StepSimResult prog tprog S (.State f .Scontinue k e le m) target Events.E0 := by
  cases hm with
  | match_regular_states f source ksource e le m tf tsource tcont te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      injection htrans with hts
      subst tsource
      cases hcont with
      | match_Kseq cenv s k ts tk m lo tlo hs hcont hc =>
          refine ⟨.State tf .Scontinue tk te tle tm,
            plus_one _ _ _ _ (.step_continue_seq tf ts tk te tle tm), ?_⟩
          exact .match_regular_states f .Scontinue k e le m tf .Scontinue tk te tle tm j
            lo hi tlo thi hfun rfl henv hcont hmem
            (compat_cenv_empty _) hhi hthi

private theorem simulateBreakSequence {f : function} {s : statement} {k : cont}
    {e : env} {le : temp_env} {m : Mem.mem} {target : state}
    (hm : match_states prog
      (.State f .Sbreak (.Kseq s k) e le m) target) :
    StepSimResult prog tprog S (.State f .Sbreak k e le m) target Events.E0 := by
  cases hm with
  | match_regular_states f source ksource e le m tf tsource tcont te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      injection htrans with hts
      subst tsource
      cases hcont with
      | match_Kseq cenv s k ts tk m lo tlo hs hcont hc =>
          refine ⟨.State tf .Sbreak tk te tle tm,
            plus_one _ _ _ _ (.step_break_seq tf ts tk te tle tm), ?_⟩
          exact .match_regular_states f .Sbreak k e le m tf .Sbreak tk te tle tm j
            lo hi tlo thi hfun rfl henv hcont hmem
            (compat_cenv_empty _) hhi hthi

private theorem simulateLabel {f : function} {lbl : label} {body : statement}
    {k : cont} {e : env} {le : temp_env} {m : Mem.mem}
    {target : state}
    (hm : match_states prog
      (.State f (.Slabel lbl body) k e le m) target) :
    StepSimResult prog tprog S (.State f body k e le m) target Events.E0 := by
  cases hm with
  | match_regular_states f source k e le m tf tsource tk te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next tbody hbody =>
        injection htrans with hts
        subst tsource
        refine ⟨.State tf tbody tk te tle tm,
          plus_one _ _ _ _ (.step_label tf lbl tbody tk te tle tm), ?_⟩
        exact .match_regular_states f body k e le m tf tbody tk te tle tm j lo hi tlo thi
          hfun hbody henv hcont hmem hcompat hhi hthi

private theorem simulateBreakLoop1 {f : function} {s₁ s₂ : statement} {k : cont}
    {e : env} {le : temp_env} {m : Mem.mem} {target : state}
    (hm : match_states prog
      (.State f .Sbreak (.Kloop1 s₁ s₂ k) e le m) target) :
    StepSimResult prog tprog S (.State f .Sskip k e le m) target Events.E0 := by
  cases hm with
  | match_regular_states f source ksource e le m tf tsource tcont te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      injection htrans with hts
      subst tsource
      cases hcont with
      | match_Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m lo tlo hs₁ hs₂ hcont hc =>
          refine ⟨.State tf .Sskip tk te tle tm,
            plus_one _ _ _ _ (.step_break_loop1 tf ts₁ ts₂ tk te tle tm), ?_⟩
          exact .match_regular_states f .Sskip k e le m tf .Sskip tk te tle tm j lo hi tlo thi
            hfun rfl henv hcont hmem (compat_cenv_empty _) hhi hthi

private theorem simulateBreakLoop2 {f : function} {s₁ s₂ : statement} {k : cont}
    {e : env} {le : temp_env} {m : Mem.mem} {target : state}
    (hm : match_states prog
      (.State f .Sbreak (.Kloop2 s₁ s₂ k) e le m) target) :
    StepSimResult prog tprog S (.State f .Sskip k e le m) target Events.E0 := by
  cases hm with
  | match_regular_states f source ksource e le m tf tsource tcont te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      injection htrans with hts
      subst tsource
      cases hcont with
      | match_Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m lo tlo hs₁ hs₂ hcont hc =>
          refine ⟨.State tf .Sskip tk te tle tm,
            plus_one _ _ _ _ (.step_break_loop2 tf ts₁ ts₂ tk te tle tm), ?_⟩
          exact .match_regular_states f .Sskip k e le m tf .Sskip tk te tle tm j lo hi tlo thi
            hfun rfl henv hcont hmem (compat_cenv_empty _) hhi hthi

private theorem simulateSkipLoop2 {f : function} {s₁ s₂ : statement} {k : cont}
    {e : env} {le : temp_env} {m : Mem.mem} {target : state}
    (hm : match_states prog
      (.State f .Sskip (.Kloop2 s₁ s₂ k) e le m) target) :
    StepSimResult prog tprog S (.State f (.Sloop s₁ s₂) k e le m) target Events.E0 := by
  cases hm with
  | match_regular_states f source ksource e le m tf tsource tcont te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      injection htrans with hts
      subst tsource
      cases hcont with
      | match_Kloop2 cenv s₁ s₂ k ts₁ ts₂ tk m lo tlo hs₁ hs₂ hcont hc =>
          refine ⟨.State tf (.Sloop ts₁ ts₂) tk te tle tm,
            plus_one _ _ _ _ (.step_skip_loop2 tf ts₁ ts₂ tk te tle tm), ?_⟩
          exact .match_regular_states f (.Sloop s₁ s₂) k e le m tf (.Sloop ts₁ ts₂) tk te tle tm j lo hi tlo thi hfun (by simp only [simpl_stmt, hs₁, hs₂]; rfl) henv hcont
            hmem hc hhi hthi

private theorem simulateSkipOrContinueLoop1 {f : function} {s₁ s₂ x : statement} {k : cont}
    {e : env} {le : temp_env} {m : Mem.mem} {target : state}
    (hx : x = .Sskip ∨ x = .Scontinue)
    (hm : match_states prog
      (.State f x (.Kloop1 s₁ s₂ k) e le m) target) :
    StepSimResult prog tprog S (.State f s₂ (.Kloop2 s₁ s₂ k) e le m) target Events.E0 := by
  rcases hx with rfl | rfl
  · cases hm with
    | match_regular_states f source ksource e le m tf tsource tcont te tle tm j lo hi tlo thi
        hfun htrans henv hcont hmem hcompat hhi hthi =>
        injection htrans with hts
        subst tsource
        cases hcont with
        | match_Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m lo tlo hs₁ hs₂ hcont hc =>
            refine ⟨.State tf ts₂ (.Kloop2 ts₁ ts₂ tk) te tle tm,
              plus_one _ _ _ _ (.step_skip_or_continue_loop1 tf ts₁ ts₂ tk te tle tm .Sskip (.inl rfl)), ?_⟩
            exact .match_regular_states f s₂ (.Kloop2 s₁ s₂ k) e le m tf ts₂ (.Kloop2 ts₁ ts₂ tk) te tle tm j lo hi tlo thi hfun hs₂ henv
              (.match_Kloop2 (cenv_for f) s₁ s₂ k ts₁ ts₂ tk m lo tlo hs₁ hs₂ hcont hc)
              hmem (compat_cenv_union_r _ _ _ hc) hhi hthi
  · cases hm with
    | match_regular_states f source ksource e le m tf tsource tcont te tle tm j lo hi tlo thi
        hfun htrans henv hcont hmem hcompat hhi hthi =>
        injection htrans with hts
        subst tsource
        cases hcont with
        | match_Kloop1 cenv s₁ s₂ k ts₁ ts₂ tk m lo tlo hs₁ hs₂ hcont hc =>
            refine ⟨.State tf ts₂ (.Kloop2 ts₁ ts₂ tk) te tle tm,
              plus_one _ _ _ _ (.step_skip_or_continue_loop1 tf ts₁ ts₂ tk te tle tm .Scontinue (.inr rfl)), ?_⟩
            exact .match_regular_states f s₂ (.Kloop2 s₁ s₂ k) e le m tf ts₂ (.Kloop2 ts₁ ts₂ tk) te tle tm j lo hi tlo thi hfun hs₂ henv
              (.match_Kloop2 (cenv_for f) s₁ s₂ k ts₁ ts₂ tk m lo tlo hs₁ hs₂ hcont hc)
              hmem (compat_cenv_union_r _ _ _ hc) hhi hthi

private theorem simulateSkipOrBreakSwitch {f : function} {x : statement} {k : cont}
    {e : env} {le : temp_env} {m : Mem.mem} {target : state}
    (hx : x = .Sskip ∨ x = .Sbreak)
    (hm : match_states prog
      (.State f x (.Kswitch k) e le m) target) :
    StepSimResult prog tprog S (.State f .Sskip k e le m) target Events.E0 := by
  rcases hx with rfl | rfl
  · cases hm with
    | match_regular_states f source ksource e le m tf tsource tcont te tle tm j lo hi tlo thi
        hfun htrans henv hcont hmem hcompat hhi hthi =>
        injection htrans with hts
        subst tsource
        cases hcont with
        | match_Kswitch cenv k tk m lo tlo hcont =>
            refine ⟨.State tf .Sskip tk te tle tm,
              plus_one _ _ _ _ (.step_skip_break_switch tf .Sskip tk te tle tm (.inl rfl)), ?_⟩
            exact .match_regular_states f .Sskip k e le m tf .Sskip tk te tle tm j lo hi tlo thi
              hfun rfl henv hcont hmem (compat_cenv_empty _) hhi hthi
  · cases hm with
    | match_regular_states f source ksource e le m tf tsource tcont te tle tm j lo hi tlo thi
        hfun htrans henv hcont hmem hcompat hhi hthi =>
        injection htrans with hts
        subst tsource
        cases hcont with
        | match_Kswitch cenv k tk m lo tlo hcont =>
            refine ⟨.State tf .Sskip tk te tle tm,
              plus_one _ _ _ _ (.step_skip_break_switch tf .Sbreak tk te tle tm (.inr rfl)), ?_⟩
            exact .match_regular_states f .Sskip k e le m tf .Sskip tk te tle tm j lo hi tlo thi
              hfun rfl henv hcont hmem (compat_cenv_empty _) hhi hthi

private theorem simulateContinueSwitch {f : function} {k : cont} {e : env} {le : temp_env}
    {m : Mem.mem} {target : state}
    (hm : match_states prog
      (.State f .Scontinue (.Kswitch k) e le m) target) :
    StepSimResult prog tprog S (.State f .Scontinue k e le m) target Events.E0 := by
  cases hm with
  | match_regular_states f source ksource e le m tf tsource tcont te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      injection htrans with hts
      subst tsource
      cases hcont with
      | match_Kswitch cenv k tk m lo tlo hcont =>
          refine ⟨.State tf .Scontinue tk te tle tm,
            plus_one _ _ _ _ (.step_continue_switch tf tk te tle tm), ?_⟩
          exact .match_regular_states f .Scontinue k e le m tf .Scontinue tk te tle tm j
            lo hi tlo thi hfun rfl henv hcont hmem
            (compat_cenv_empty _) hhi hthi

private theorem simulateReturnstate {v : val} {optid : Option AST.ident} {f : function} {e : env}
    {le : temp_env} {k : cont} {m : Mem.mem} {target : state}
    (hm : match_states prog
      (.Returnstate v (.Kcall optid f e le k) m) target) :
    StepSimResult prog tprog S
      (.State f .Sskip k e (set_opttemp optid v le) m) target Events.E0 := by
  cases hm with
  | match_return_state v sourceK m tv targetK tm j hall hmem hinj =>
      have hcall := hall (cenv_for f)
      cases hcall with
      | match_Kcall cenv optid f e le k tf te tle tk m hi thi lo tlo bound tbound u
          hfun henv hcont hcheck hhi hthi =>
          refine ⟨.State tf .Sskip tk te (set_opttemp optid tv tle) tm,
            plus_one _ _ _ _ (.step_returnstate tv optid tf te tle tk tm), ?_⟩
          exact .match_regular_states f .Sskip k e (set_opttemp optid v le) m tf .Sskip tk te (set_opttemp optid tv tle) tm j lo hi tlo thi hfun rfl
            (match_envs_set_opttemp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ henv (hinj) hcheck) hcont hmem
            (compat_cenv_empty _) hhi hthi

include TRANSF in
private theorem simulateSwitch {f : function} {a : expr} {ls : labeled_statements}
    {k : cont} {e : env} {le : temp_env} {m : Mem.mem} {v : val} {n : Int}
    {target : state}
    (heval : eval_expr (ge) e le m a v)
    (hswitch : sem_switch_arg v a.typeof = some n)
    (hm : match_states prog
      (.State f (.Sswitch a ls) k e le m) target) :
    StepSimResult prog tprog S
      (.State f (seq_of_labeled_statement (select_switch n ls))
        (.Kswitch k) e le m) target Events.E0 := by
  cases hm with
  | match_regular_states f source k e le m tf tsource tk te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
      split at htrans <;> try contradiction
      next tls hls =>
        injection htrans with hts
        subst tsource
        have hglob := match_cont_globalenv _ _ _ _ _ _ _ hcont
        obtain ⟨tv, heval', hinj⟩ :=
          eval_simpl_expr TRANSF henv hmem hglob _ _ heval (compat_cenv_union_l _ _ _ hcompat)
        have hswitch' := sem_switch_arg_inject hswitch hinj
        let selected := select_switch n ls
        let tselected := select_switch n tls
        have hselected : simpl_lblstmt (cenv_for f) selected = .OK tselected :=
          simpl_select_switch _ n _ _ hls
        have hbody : simpl_stmt (cenv_for f) (seq_of_labeled_statement selected) =
            .OK (seq_of_labeled_statement tselected) :=
          simpl_seq_of_labeled_statement _ _ _ hselected
        have hstep : step2 tge S
            (.State tf (.Sswitch (simpl_expr (cenv_for f) a) tls) tk te tle tm) Events.E0
            (.State tf (seq_of_labeled_statement tselected) (.Kswitch tk) te tle tm) :=
          .step_switch tf (simpl_expr (cenv_for f) a) tls tk te tle tm tv n
            heval' (by simpa only [typeof_simpl_expr] using hswitch')
        refine ⟨_, plus_one _ _ _ _ hstep, ?_⟩
        exact .match_regular_states f (seq_of_labeled_statement selected) (.Kswitch k) e le m tf (seq_of_labeled_statement tselected) (.Kswitch tk) te tle tm j lo hi tlo thi hfun hbody henv (.match_Kswitch _ _ _ _ _ _ hcont)
          hmem (by
            rw [addr_taken_seq_of_labeled_statement]
            exact compat_cenv_select_switch (cenv_for f) n ls (compat_cenv_union_r _ _ _ hcompat))
          hhi hthi


private theorem simulateGoto {f : function} {lbl : label} {k k' : cont}
    {e : env} {le : temp_env} {m : Mem.mem} {body : statement}
    {target : state}
    (hfind : find_label lbl f.fn_body (call_cont k) = some (body, k'))
    (hm : match_states prog
      (.State f (.Sgoto lbl) k e le m) target) :
    StepSimResult prog tprog S (.State f body k' e le m) target Events.E0 := by
  cases hm with
  | match_regular_states f source k e le m tf tsource tk te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
      injection htrans with hts
      subst tsource
      obtain ⟨tbody, hbody, htfbody⟩ := transf_function_find_label_body hfun lbl (call_cont tk)
      have hlabels := simpl_find_label lbl f.fn_body (call_cont k) tbody
        (call_cont tk) hbody (match_cont_call_cont _ _ _ _ _ _ _ hcont (cenv_for f)) (compat_cenv_for f)
      rw [hfind] at hlabels
      obtain ⟨tbody', tk', hfind', hcompat', htrans', hcont'⟩ := hlabels
      have htargetFind : find_label lbl tf.fn_body (call_cont tk) =
          some (tbody', tk') := by
        rw [htfbody]
        exact hfind'
      refine ⟨.State tf tbody' tk' te tle tm,
        plus_one _ _ _ _ (.step_goto tf lbl tk te tle tm tbody' tk' htargetFind), ?_⟩
      exact .match_regular_states f body k' e le m tf tbody' tk' te tle tm j lo hi tlo thi
        hfun htrans' henv hcont' hmem hcompat' hhi hthi


/-! Lean: the remaining cases of `step_simulation` (assignment, builtin, return, function entry,
external function) and the lemma itself. -/

-- Lean: the external-call axioms of Rocq (`external_call_spec`), a Lean-only section variable
-- (CONVENTIONS P9).
variable (hS : S.Properties)

private theorem transf_function_inv {f tf : function} (h : transf_function f = OK tf) :
    list_disjoint (var_names f.fn_params) (var_names f.fn_temps) ∧
    ∃ body', simpl_stmt (cenv_for f) f.fn_body = OK body' ∧
      tf = { fn_return := f.fn_return,
             fn_callconv := f.fn_callconv,
             fn_params := f.fn_params,
             fn_vars := remove_lifted (cenv_for f) (f.fn_params ++ f.fn_vars),
             fn_temps := add_lifted (cenv_for f) f.fn_vars f.fn_temps,
             fn_body := add_debug_params f.fn_params
                          (store_params (cenv_for f) f.fn_params
                            (add_debug_vars (remove_lifted (cenv_for f)
                              (f.fn_params ++ f.fn_vars)) body')) } := by
  simp only [transf_function] at h
  split at h
  · rename_i hdis
    refine ⟨@of_decide_eq_true _ (list_disjoint_dec peq _ _) hdis, ?_⟩
    cases hbody : simpl_stmt (cenv_for f) f.fn_body with
    | Error msg => rw [hbody] at h; cases h
    | OK tbody =>
        rw [hbody] at h
        injection h with htf
        exact ⟨tbody, rfl, htf.symm⟩
  · cases h

include TRANSF in
private theorem symbols_inject_of_globalenvs {j : meminj}
    (GLOB : ∃ bound, match_globalenvs prog j bound) :
    Events.symbols_inject j (ge : Globalenvs.Senv.t) (tge : Globalenvs.Senv.t) := by
  obtain ⟨bound, hg⟩ := GLOB
  cases hg with
  | mk_match_globalenvs DOMAIN IMAGE SYMBOLS FUNCTIONS VARINFOS =>
  have hsenv : ((tge : Globalenvs.Senv.t)) = (ge : Globalenvs.Senv.t) := senv_preserved_eq TRANSF
  rw [hsenv]
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · intro id b₁ b₂ delta hj hs
    have hs' : Globalenvs.Genv.find_symbol (genv.genv_genv ge) id = some b₁ := hs
    have hfixed := DOMAIN b₁ (SYMBOLS id b₁ hs')
    rw [hj] at hfixed
    cases hfixed
    exact ⟨rfl, hs⟩
  · intro id b₁ _ hs
    have hs' : Globalenvs.Genv.find_symbol (genv.genv_genv ge) id = some b₁ := hs
    exact ⟨b₁, DOMAIN b₁ (SYMBOLS id b₁ hs'), hs⟩
  · intro b₁ b₂ delta hj
    show Globalenvs.Genv.block_is_volatile (genv.genv_genv ge) b₂ = Globalenvs.Genv.block_is_volatile (genv.genv_genv ge) b₁
    by_cases h₁ : b₁ < bound
    · have hfixed := DOMAIN b₁ h₁
      rw [hj] at hfixed
      cases hfixed
      rfl
    · by_cases h₂ : b₂ < bound
      · exact False.elim (h₁ (by rw [IMAGE b₁ b₂ delta hj h₂]; exact h₂))
      · have hnovol : ∀ b, ¬ b < bound →
            Globalenvs.Genv.block_is_volatile (genv.genv_genv ge) b = false := by
          intro b hn
          unfold Globalenvs.Genv.block_is_volatile
          cases hv : Globalenvs.Genv.find_var_info (genv.genv_genv ge) b with
          | none => rfl
          | some gv => exact False.elim (hn (VARINFOS b gv hv))
        rw [hnovol b₁ h₁, hnovol b₂ h₂]

include TRANSF in
private theorem simulateAssign {f : function} {a₁ a₂ : expr} {k : cont}
    {e : env} {le : temp_env} {m m' : Mem.mem} {loc : block} {ofs : Ptrofs}
    {bf : bitfield} {v₂ v : val} {target : state}
    (hlvalue : eval_lvalue ge e le m a₁ loc ofs bf)
    (heval : eval_expr ge e le m a₂ v₂)
    (hcast : sem_cast v₂ (typeof a₂) (typeof a₁) m = some v)
    (hassign : assign_loc ge (typeof a₁) m loc ofs bf v m')
    (hm : match_states prog (State f (Sassign a₁ a₂) k e le m) target) :
    StepSimResult prog tprog S (State f Sskip k e le m') target Events.E0 := by
  cases hm with
  | match_regular_states f s k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
    have hglob := match_cont_globalenv _ _ _ _ _ _ _ hcont
    have hchar := is_liftable_var_charact (cenv_for f) a₁
    simp only [simpl_stmt] at htrans
    cases hlift : is_liftable_var (cenv_for f) a₁ with
    | some id =>
        rw [hlift] at htrans hchar
        obtain ⟨ty, rfl, hidlift⟩ := hchar
        injection htrans with hts
        subst ts
        obtain ⟨tv₂, heval', hinj₂⟩ := eval_simpl_expr TRANSF henv hmem hglob _ _ heval
          (compat_cenv_union_r _ _ _ hcompat)
        obtain ⟨tv, hcast', hinjv⟩ :=
          sem_cast_inject _ _ _ _ _ _ _ _ hcast hinj₂ hmem
        cases hlvalue with
        | eval_Evar_local _ _ _ hlocal =>
            cases hvloc : henv.me_vars id with
            | match_var_lifted b ty' chunk old told hsource htarget hc hj hmode hload htemp holdinj =>
                rw [hlocal] at hsource
                cases hsource
                have hstep := step_Sset_debug S tf id ty (simpl_expr (cenv_for f) a₂)
                  tk te tle tm tv₂ tv heval'
                  (by rw [typeof_simpl_expr]; exact hcast')
                refine ⟨_, hstep, ?_⟩
                have hmemLift : Mem.inject j m' tm := by
                  cases hassign with
                  | assign_loc_value stored chunk' m' hmode' hs =>
                      exact Mem.store_unmapped_inject _ _ _ _ _ _ _ _ hmem hs hj
                  | assign_loc_copy src sofs bytes m' hmode' ha hb hd hl hs =>
                      simp only [typeof] at hmode'
                      rw [hmode] at hmode'; contradiction
                refine .match_regular_states f Sskip k e le m' tf Sskip tk te
                  (PTree.set id tv tle) tm j lo hi tlo thi hfun rfl ?_ ?_ (hmemLift)
                  (compat_cenv_empty _) ?_ hthi
                · exact match_envs_assign_lifted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ henv
                    hlocal (cast_val_is_casted _ _ _ _ _ hcast) hinjv hassign hidlift
                · exact match_cont_assign_loc _ _ _ _ _ _ _ _ _ _ _ _ _ hcont hassign
                    (henv.me_range id loc ty hlocal).1
                · rw [assign_loc_nextblock _ _ _ _ _ _ _ _ hassign]; exact hhi
            | match_var_not_lifted b ty' tb hsource htarget hc hj => simp [hidlift] at hc
            | match_var_not_local hsource htarget hc => rw [hlocal] at hsource; contradiction
        | eval_Evar_global _ _ _ hlocal hsymbol =>
            cases hvloc : henv.me_vars id with
            | match_var_lifted b ty' chunk old told hsource htarget hc hj hmode hload htemp holdinj =>
                rw [hlocal] at hsource; contradiction
            | match_var_not_lifted b ty' tb hsource htarget hc hj =>
                rw [hlocal] at hsource; contradiction
            | match_var_not_local hsource htarget hc => simp [hidlift] at hc
    | none =>
        rw [hlift] at htrans hchar
        simp only [res_bind_eq, Errors.bind] at htrans
        injection htrans with hts
        subst ts
        obtain ⟨tloc, tofs, hlvalue', haddr⟩ :=
          eval_simpl_lvalue TRANSF henv hmem hglob _ _ _ _ hlvalue
            (compat_cenv_union_l _ _ _ hcompat) hchar
        obtain ⟨tv₂, heval', hinj₂⟩ := eval_simpl_expr TRANSF henv hmem hglob _ _ heval
          (compat_cenv_union_r _ _ _ hcompat)
        obtain ⟨tv, hcast', hinjv⟩ :=
          sem_cast_inject _ _ _ _ _ _ _ _ hcast hinj₂ hmem
        obtain ⟨tm', hassign', hmem', hloads⟩ :=
          assign_loc_inject TRANSF _ _ _ _ _ _ _ _ _ _ _ _ hassign haddr hinjv (hmem)
        refine ⟨State tf Sskip tk te tle tm',
          plus_one _ _ _ _ (.step_assign tf (simpl_expr (cenv_for f) a₁)
            (simpl_expr (cenv_for f) a₂) tk te tle tm tloc tofs bf tv₂ tv tm'
            hlvalue' heval' (by simpa only [typeof_simpl_expr] using hcast')
            (by rw [typeof_simpl_expr]; exact hassign')), ?_⟩
        refine .match_regular_states f Sskip k e le m' tf Sskip tk te tle tm' j
          lo hi tlo thi hfun rfl ?_ ?_ (hmem') (compat_cenv_empty _) ?_ ?_
        · exact match_envs_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ henv
            (fun b chunk v hj _ hl => hloads b chunk v hj hl)
            (inject_incr_refl j) (by intros; rfl) (by intros; rfl)
        · exact match_cont_invariant _ _ _ _ _ _ _ _ _ hcont
            (fun b chunk v hj _ hl => hloads b chunk v hj hl)
            (inject_incr_refl j) (by intros; rfl) (by intros; rfl)
        · rw [assign_loc_nextblock _ _ _ _ _ _ _ _ hassign]; exact hhi
        · rw [assign_loc_nextblock _ _ _ _ _ _ _ _ hassign']; exact hthi

include TRANSF hS in
private theorem simulateBuiltin {f : function} {optid : Option AST.ident} {ef : AST.external_function}
    {tyargs : List type} {args : List expr} {k : cont}
    {e : env} {le : temp_env} {m m' : Mem.mem} {vargs : List val}
    {trace : Events.trace} {vres : val} {target : state}
    (hargs : eval_exprlist ge e le m args tyargs vargs)
    (hcall : Events.external_call S ef ge vargs m trace vres m')
    (hm : match_states prog (State f (Sbuiltin optid ef tyargs args) k e le m) target) :
    StepSimResult prog tprog S (State f Sskip k e (set_opttemp optid vres le) m') target trace := by
  cases hm with
  | match_regular_states f s k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun htrans henv hcont hmem hcompat hhi hthi =>
    simp only [simpl_stmt, res_bind_eq, Errors.bind] at htrans
    split at htrans <;> try contradiction
    next u hcheck =>
      injection htrans with hts
      subst ts
      have hglob := match_cont_globalenv _ _ _ _ _ _ _ hcont
      obtain ⟨hcasted, tvargs, hargs', hinjargs⟩ :=
        eval_simpl_exprlist TRANSF henv hmem hglob _ _ _ hargs hcompat
      obtain ⟨j', tvres, tm', htcall, hinjres, hmem', hunchanged,
          htunchanged, hincr, hsep⟩ :=
        Events.external_call_mem_inject_gen_props S hS ef
          ge tge vargs m trace vres m'
          j tm tvargs (symbols_inject_of_globalenvs TRANSF hglob) hcall hmem hinjargs
      have henv' := match_envs_extcall _ _ _ _ _ _ _ _ _ _ _ _ _ _ henv hunchanged hincr hsep
        hhi hthi
      have hcont' := match_cont_extcall _ _ _ _ _ _ _ _ _ _ hcont hunchanged hincr hsep
        (Nat.le_trans henv.me_incr hhi)
        (Nat.le_trans henv.me_tincr hthi)
      have hsNext := Events.external_call_nextblock_props S hS ef _ _ _ _ _ _ hcall
      have htNext := Events.external_call_nextblock_props S hS ef _ _ _ _ _ _ htcall
      refine ⟨State tf Sskip tk te (set_opttemp optid tvres tle) tm',
        plus_one _ _ _ _ (.step_builtin tf optid ef tyargs
          (simpl_exprlist (cenv_for f) args) tk te tle tm tvargs trace tvres tm'
          hargs' htcall), ?_⟩
      exact .match_regular_states f Sskip k e (set_opttemp optid vres le) m' tf Sskip tk te
        (set_opttemp optid tvres tle) tm' j' lo hi tlo thi hfun rfl
        (match_envs_set_opttemp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ henv' hinjres hcheck) hcont' (hmem')
        (compat_cenv_empty _)
        (Nat.le_trans hhi hsNext) (Nat.le_trans hthi htNext)

include TRANSF hS in
private theorem simulateExternalFunction {ef : AST.external_function} {targs : List type}
    {tres : type} {cc : AST.calling_convention} {vargs : List val} {k : cont}
    {m m' : Mem.mem} {trace : Events.trace} {vres : val} {target : state}
    (hcall : Events.external_call S ef ge vargs m trace vres m')
    (hm : match_states prog (Callstate (External ef targs tres cc) vargs k m) target) :
    StepSimResult prog tprog S (Returnstate vres k m') target trace := by
  cases hm with
  | match_call_state fd vargs k m tfd tvargs tk tm j targs' tres' cc'
      hfd hcont hmem hinjargs htype hcasted =>
    simp only [transf_fundef] at hfd
    injection hfd with htfd
    subst tfd
    have hglob := match_cont_globalenv _ _ _ _ _ _ _ (hcont VSet.empty)
    obtain ⟨j', tvres, tm', htcall, hinjres, hmem', hunchanged,
        htunchanged, hincr, hsep⟩ :=
      Events.external_call_mem_inject_gen_props S hS ef
        ge tge vargs m trace vres m'
        j tm tvargs (symbols_inject_of_globalenvs TRANSF hglob) hcall hmem hinjargs
    have hsNext := Events.external_call_nextblock_props S hS ef _ _ _ _ _ _ hcall
    have htNext := Events.external_call_nextblock_props S hS ef _ _ _ _ _ _ htcall
    refine ⟨Returnstate tvres tk tm',
      plus_one _ _ _ _ (.step_external_function ef targs tres cc tvargs tk tm
        tvres trace tm' htcall), ?_⟩
    exact .match_return_state vres k m' tvres tk tm' j'
      (fun cenv => match_cont_incr_bounds _ _ _ _ _ _ _
        (match_cont_extcall _ _ _ _ _ _ _ _ _ _ (hcont cenv) hunchanged hincr hsep
          (Nat.le_refl _) (Nat.le_refl _)) _ _ hsNext htNext)
      (hmem') (hinjres)

include TRANSF in
private theorem simulateReturn0 {f : function} {k : cont} {e : env} {le : temp_env}
    {m m' : Mem.mem} {target : state}
    (hfree : Mem.free_list m (blocks_of_env ge e) = some m')
    (hm : match_states prog (State f (Sreturn none) k e le m) target) :
    StepSimResult prog tprog S (Returnstate Vundef (call_cont k) m') target Events.E0 := by
  cases hm with
  | match_regular_states f s k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun htrans henv hcont hinj hcompat hhi hthi =>
    simp only [simpl_stmt] at htrans
    injection htrans with hts
    subst ts
    obtain ⟨tm', htfree, hinj'⟩ :=
      match_envs_free_blocks TRANSF _ _ _ _ _ _ _ _ _ _ _ _ _ henv (hinj) hfree
    refine ⟨Returnstate Vundef (call_cont tk) tm',
      plus_one _ _ _ _ (.step_return_0 tf tk te tle tm tm' htfree), ?_⟩
    exact .match_return_state Vundef (call_cont k) m' Vundef (call_cont tk) tm' j
      (fun cenv => match_cont_call_cont _ _ _ _ _ _ _
        (match_cont_free_env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ henv hcont hhi hthi
          hfree htfree) cenv)
      (hinj') (.val_inject_undef _)

include TRANSF in
private theorem simulateReturn1 {f : function} {a : expr} {k : cont}
    {e : env} {le : temp_env} {m m' : Mem.mem} {v v' : val} {target : state}
    (heval : eval_expr ge e le m a v)
    (hcast : sem_cast v (typeof a) f.fn_return m = some v')
    (hfree : Mem.free_list m (blocks_of_env ge e) = some m')
    (hm : match_states prog (State f (Sreturn (some a)) k e le m) target) :
    StepSimResult prog tprog S (Returnstate v' (call_cont k) m') target Events.E0 := by
  cases hm with
  | match_regular_states f s k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun htrans henv hcont hinj hcompat hhi hthi =>
    simp only [simpl_stmt, Option.map] at htrans
    injection htrans with hts
    subst ts
    have hglob := match_cont_globalenv _ _ _ _ _ _ _ hcont
    obtain ⟨tv, heval', hvinj⟩ := eval_simpl_expr TRANSF henv hinj hglob _ _ heval hcompat
    have hret : tf.fn_return = f.fn_return := by
      obtain ⟨_, _, _, rfl⟩ := transf_function_inv hfun
      rfl
    obtain ⟨tv', hcast', hinjv'⟩ :=
      sem_cast_inject _ _ _ _ _ _ _ _ hcast hvinj hinj
    obtain ⟨tm', htfree, hinj'⟩ :=
      match_envs_free_blocks TRANSF _ _ _ _ _ _ _ _ _ _ _ _ _ henv (hinj) hfree
    refine ⟨Returnstate tv' (call_cont tk) tm',
      plus_one _ _ _ _ (.step_return_1 tf (simpl_expr (cenv_for f) a)
        tk te tle tm tv tv' tm' heval' (by rw [typeof_simpl_expr, hret]; exact hcast') htfree), ?_⟩
    exact .match_return_state v' (call_cont k) m' tv' (call_cont tk) tm' j
      (fun cenv => match_cont_call_cont _ _ _ _ _ _ _
        (match_cont_free_env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ henv hcont hhi hthi
          hfree htfree) cenv)
      (hinj') (hinjv')

include TRANSF in
private theorem simulateSkipCall {f : function} {k : cont} {e : env} {le : temp_env}
    {m m' : Mem.mem} {target : state}
    (hcall : is_call_cont k)
    (hfree : Mem.free_list m (blocks_of_env ge e) = some m')
    (hm : match_states prog (State f Sskip k e le m) target) :
    StepSimResult prog tprog S (Returnstate Vundef k m') target Events.E0 := by
  cases hm with
  | match_regular_states f s k e le m tf ts tk te tle tm j lo hi tlo thi
      hfun htrans henv hcont hinj hcompat hhi hthi =>
    simp only [simpl_stmt] at htrans
    injection htrans with hts
    subst ts
    obtain ⟨tm', htfree, hinj'⟩ :=
      match_envs_free_blocks TRANSF _ _ _ _ _ _ _ _ _ _ _ _ _ henv (hinj) hfree
    have htcall := match_cont_is_call_cont _ _ _ _ _ _ _ hcont hcall
    refine ⟨Returnstate Vundef tk tm',
      plus_one _ _ _ _ (.step_skip_call tf tk te tle tm tm' htcall htfree), ?_⟩
    exact .match_return_state Vundef k m' Vundef tk tm' j
      (fun cenv => match_cont_change_cenv _ _ _ _ _ _ _ _
        (match_cont_free_env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ henv hcont hhi hthi
          hfree htfree) hcall)
      (hinj') (.val_inject_undef _)

include TRANSF in
private theorem simulateInternalFunction {f : function} {vargs : List val} {k : cont}
    {m : Mem.mem} {e : env} {le : temp_env} {m' : Mem.mem} {target : state}
    (hentry : function_entry1 ge f vargs m e le m')
    (hm : match_states prog (Callstate (Internal f) vargs k m) target) :
    StepSimResult prog tprog S (State f f.fn_body k e le m') target Events.E0 := by
  cases hm with
  | match_call_state fd vargs k m tfd targs tk tm j argtys resty cc
      hfd hcont hinj hinjargs htype hcasted =>
    simp only [transf_fundef] at hfd
    cases htf : transf_function f with
    | Error msg => rw [htf] at hfd; cases hfd
    | OK tf =>
    rw [htf] at hfd
    injection hfd with htfd
    subst tfd
    obtain ⟨hdisj, tbody, hbody, htfeq⟩ := transf_function_inv htf
    have htfv : tf.fn_vars = remove_lifted (cenv_for f) (f.fn_params ++ f.fn_vars) := by
      rw [htfeq]
    have htfp : tf.fn_params = f.fn_params := by rw [htfeq]
    have htft : tf.fn_temps = add_lifted (cenv_for f) f.fn_vars f.fn_temps := by rw [htfeq]
    have htfb : tf.fn_body = add_debug_params f.fn_params
        (store_params (cenv_for f) f.fn_params
          (add_debug_vars (remove_lifted (cenv_for f) (f.fn_params ++ f.fn_vars)) tbody)) := by
      rw [htfeq]
    cases hentry with
    | function_entry1_intro m0 hn halloc hbind hle =>
    subst le
    have hn' : list_norepet (var_names (f.fn_params ++ f.fn_vars)) := by
      simpa only [var_names, List.map_append] using hn
    obtain ⟨j', te, tm0, htalloc, henv0, hinj0, hincr, hsourceStable, htargetStable, _⟩ :=
      match_envs_alloc_variables_np TRANSF (cenv_for f) m (f.fn_params ++ f.fn_vars) e m0
        f.fn_temps j tm halloc hn' (hinj)
        (fun id ty hdecl hlift => cenv_for_gen_by_value _ id ty _ hdecl hn' hlift)
        (fun id hlift => cenv_for_gen_domain _ id _ hlift)
    have K : list_forall2 val_casted vargs (List.map Prod.snd f.fn_params) := by
      apply val_casted_list_params
      simp only [type_of_fundef, type_of_function] at htype
      injection htype with hargs _ _
      rw [hargs]; exact hcasted
    have hnparams : list_norepet (var_names f.fn_params) :=
      (vars_and_temps_properties (cenv_for f) f.fn_params f.fn_vars f.fn_temps hn hdisj).1
    obtain ⟨tle, tm1, hsteps, hbindTemps, hinj1, henv1, hnext1⟩ :=
      store_params_correct TRANSF S j' tf tk (cenv_for f) (create_undef_temps f.fn_temps)
        (Mem.nextblock m) (Mem.nextblock m0) te (Mem.nextblock tm) (Mem.nextblock tm0)
        e m0 f.fn_params vargs m' hbind
        (add_debug_vars (remove_lifted (cenv_for f) (f.fn_params ++ f.fn_vars)) tbody) tm0
        (create_undef_temps (add_lifted (cenv_for f) (f.fn_params ++ f.fn_vars) f.fn_temps))
        (create_undef_temps (add_lifted (cenv_for f) f.fn_vars f.fn_temps))
        targs hnparams K (val_inject_list_incr _ _ _ _ hincr hinjargs) henv0 hinj0
        (fun id hid => create_undef_temps_lifted id f hid)
        (by
          intro id hid
          cases hg : ((create_undef_temps f.fn_temps) ! id) with
          | none => rfl
          | some v =>
              obtain ⟨_, htemp⟩ := create_undef_temps_inv _ _ _ hg
              exact False.elim (hdisj id id hid htemp rfl))
    obtain ⟨X, Y, Z⟩ :=
      vars_and_temps_properties (cenv_for f) f.fn_params f.fn_vars f.fn_temps hn hdisj
    have htentry : function_entry2 tge tf targs tm te tle tm0 :=
      .function_entry2_intro (by rw [htfv]; exact Y) (by rw [htfp]; exact X)
        (by rw [htfp, htft]; exact Z) (by rw [htfv]; exact htalloc)
        (by rw [htfp, htft]; exact hbindTemps)
    -- Lean: `add_debug_vars` is the identity (the port's `Compopts.debug` is `false`); Rocq's
    -- `step_add_debug_vars` would need the variables to be positive identifiers.
    have hdv : add_debug_vars (remove_lifted (cenv_for f) (f.fn_params ++ f.fn_vars)) tbody
        = tbody := by
      simp [add_debug_vars, Compopts.debug]
    refine ⟨State tf tbody tk te tle tm1, ?_, ?_⟩
    · refine plus_left (t2 := Events.E0) (.step_internal_function _ targs tk tm te tle tm0 htentry) ?_ rfl
      rw [htfb]
      refine star_trans _ _ Events.E0 _
        (step_add_debug_params S tf _ tk te tle tm0 f.fn_params targs
          _ hnparams (forall2_val_casted_inject _ _ _
            (val_inject_list_incr _ _ _ _ hincr hinjargs) _ K) hbindTemps) Events.E0 _ Events.E0 ?_ rfl
      refine star_trans _ _ Events.E0 _ hsteps Events.E0 _ Events.E0 ?_ rfl
      rw [hdv]
      exact star_refl _
    · refine .match_regular_states f f.fn_body k e (create_undef_temps f.fn_temps) m' tf tbody tk
        te tle tm1 j' (Mem.nextblock m) (Mem.nextblock m0) (Mem.nextblock tm) (Mem.nextblock tm0)
        htf hbody henv1 ?_ (hinj1) (compat_cenv_for f) ?_ ?_
      · apply match_cont_invariant _ _ _ _ _ _ _ _ _ (hcont (cenv_for f))
        · intro b chunk v hj hb hload
          have hload0 := alloc_variables_load _ _ _ _ _ halloc chunk b 0 v hload
          rw [bind_parameters_load _ e chunk b 0 (by
              intro id b' ty hget
              rcases alloc_variables_range _ id b' ty _ _ _ _ _ halloc hget with hold | hnew
              · simp [empty_env, PTree.empty, PTree.get] at hold
              · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hnew.1))
            m0 f.fn_params vargs m' hbind]
          exact hload0
        · exact hincr
        · intro b hb
          exact hsourceStable b hb
        · intro b b' delta hj hb
          exact htargetStable b b' delta hj hb
      · rw [bind_parameters_nextblock _ _ _ _ _ _ hbind]; exact Nat.le_refl _
      · rw [hnext1]; exact Nat.le_refl _

include TRANSF hS in
theorem step_simulation :
    ∀ S1 t S2, step1 ge S S1 t S2 →
    ∀ S1' (_MS : match_states prog S1 S1'),
    ∃ S2', plus (fun g => step2 g S) tge S1' t S2' ∧ match_states prog S2 S2' := by
  intro S1 t S2 H S1' MS
  show StepSimResult prog tprog S S2 S1' t
  cases H with
  | step_assign f a1 a2 k e le m loc ofs bf v2 v m' h1 h2 h3 h4 =>
      exact simulateAssign TRANSF S h1 h2 h3 h4 MS
  | step_set f id a k e le m v heval => exact simulateSet TRANSF S heval MS
  | step_call f optid a args k e le m tyargs tyres cc vf vargs fd
      hclass heval hargs hfind htype =>
      exact simulateCall TRANSF S hclass heval hargs hfind htype MS
  | step_builtin f optid ef tyargs al k e le m vargs t vres m' hargs hcall =>
      exact simulateBuiltin TRANSF S hS hargs hcall MS
  | step_seq => exact simulateSequence S MS
  | step_skip_seq => exact simulateSkipSequence S MS
  | step_continue_seq => exact simulateContinueSequence S MS
  | step_break_seq => exact simulateBreakSequence S MS
  | step_ifthenelse f a s₁ s₂ k e le m v b heval hbool =>
      exact simulateIf TRANSF S heval hbool MS
  | step_loop => exact simulateLoop S MS
  | step_skip_or_continue_loop1 f s₁ s₂ k e le m x hx =>
      exact simulateSkipOrContinueLoop1 S hx MS
  | step_break_loop1 => exact simulateBreakLoop1 S MS
  | step_skip_loop2 => exact simulateSkipLoop2 S MS
  | step_break_loop2 => exact simulateBreakLoop2 S MS
  | step_return_0 f k e le m m' hfree => exact simulateReturn0 TRANSF S hfree MS
  | step_return_1 f a k e le m v v' m' heval hcast hfree =>
      exact simulateReturn1 TRANSF S heval hcast hfree MS
  | step_skip_call f k e le m m' hcall hfree => exact simulateSkipCall TRANSF S hcall hfree MS
  | step_switch f a ls k e le m v n heval hswitch =>
      exact simulateSwitch TRANSF S heval hswitch MS
  | step_skip_break_switch f x k e le m hx => exact simulateSkipOrBreakSwitch S hx MS
  | step_continue_switch => exact simulateContinueSwitch S MS
  | step_label => exact simulateLabel S MS
  | step_goto f lbl k e le m body k' hfind => exact simulateGoto S hfind MS
  | step_internal_function f vargs k m e le m1 hentry =>
      exact simulateInternalFunction TRANSF S hentry MS
  | step_external_function ef targs tres cconv vargs k m vres t m' hcall =>
      exact simulateExternalFunction TRANSF S hS hcall MS
  | step_returnstate => exact simulateReturnstate S MS

include TRANSF in
theorem initial_states_simulation :
    ∀ S1, initial_state prog S1 →
    ∃ R, initial_state tprog R ∧ match_states prog S1 R := by
  intro S1 H
  cases H with
  | initial_state_intro b fd m0 hmem hsymbol hfun htype =>
  obtain ⟨tf, A, B⟩ := function_ptr_translated TRANSF b fd hfun
  have htmem : Globalenvs.Genv.init_mem (program_of_program tprog) = some m0 :=
    Globalenvs.Genv.init_mem_match TRANSF.1 m0 hmem
  have htsymbol : Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv (program_of_program tprog)) tprog.prog_main = some b := by
    rw [show tprog.prog_main = prog.prog_main from Linking.match_program_main TRANSF.1]
    exact (symbols_preserved TRANSF _).trans hsymbol
  refine ⟨Callstate tf [] Kstop m0,
    .initial_state_intro b tf m0 htmem htsymbol A
      (by rw [type_of_fundef_preserved _ _ B]; exact htype), ?_⟩
  refine .match_call_state fd [] Kstop m0 tf [] Kstop m0 (Mem.flat_inj (Mem.nextblock m0)) []
    type_int32s AST.cc_default B ?_ (Globalenvs.Genv.initmem_inject _ _ hmem) .inject_list_nil htype
    .vcl_nil
  intro cenv
  refine .match_Kstop cenv m0 _ _ (Mem.nextblock m0) ?_ (Nat.le_refl _) (Nat.le_refl _)
  refine .mk_match_globalenvs ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Mem.flat_inj, if_pos hb]
  · intro b₁ b₂ delta hm _
    simp only [Mem.flat_inj] at hm
    split at hm <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    exact hm.1
  · intro id b hfind
    exact Globalenvs.Genv.find_symbol_not_fresh _ _ _ _ hmem hfind
  · intro b fd hfind
    exact Globalenvs.Genv.find_funct_ptr_not_fresh _ _ _ _ hmem hfind
  · intro b gv hfind
    exact Globalenvs.Genv.find_var_info_not_fresh _ _ _ _ hmem hfind

theorem final_states_simulation :
    ∀ S R r,
    match_states prog S R → final_state S r → final_state R r := by
  intro S1 R r H H0
  cases H0 with
  | final_state_intro r m =>
      cases H with
      | match_return_state v k m tv tk tm j hcont hmem hinj =>
          have hc := hcont VSet.empty
          cases hc with
          | match_Kstop cenv m bound tbound hi hg hb htb =>
              cases hinj
              exact .final_state_intro r tm

include TRANSF hS in
theorem transf_program_correct :
    forward_simulation (Clight.semantics1 S prog) (Clight.semantics2 S tprog) := by
  refine forward_simulation_plus _ _ ?pub (match_states prog) ?init ?final ?sim
  case pub =>
    intro id
    show Globalenvs.Senv.t.public_symbol (Globalenvs.Genv.to_senv (genv.genv_genv tge)) id =
      Globalenvs.Senv.t.public_symbol (Globalenvs.Genv.to_senv (genv.genv_genv ge)) id
    rw [senv_preserved_eq TRANSF]
  case init => exact initial_states_simulation TRANSF
  case final => exact final_states_simulation
  case sim => exact step_simulation TRANSF S hS
end PRESERVATION

/-! ## Commutation with linking -/

instance TransfSimplLocalsLink : Linking.TransfLink match_prog := by
  constructor
  intro p1 p2 tp1 tp2 p H H0 H1
  refine Ctypes.link_match_program (fun f tf => transf_fundef f = OK tf) ?_ p1 p2 tp1 tp2 p H H0 H1
  intro f1 tf1 f2 tf2 f H2 H3 H4
  -- Rocq: Local Transparent Linker_fundef.
  change Ctypes.link_fundef f1 f2 = some f at H2
  cases f1 with
  | Internal f1 =>
    cases f2 with
    | Internal f2 => cases H2
    | External ef targs tres cc =>
      simp only [transf_fundef] at H3 H4
      cases H4
      cases EQ : transf_function f1 with
      | Error _ => rw [EQ] at H3; cases H3
      | OK x =>
        rw [EQ] at H3; cases H3
        cases ef <;> simp [Ctypes.link_fundef] at H2
        subst f
        exact ⟨Internal x, rfl, by simp only [transf_fundef, EQ]; rfl⟩
  | External ef targs tres cc =>
    cases f2 with
    | Internal f2 =>
      simp only [transf_fundef] at H3 H4
      cases H3
      cases EQ : transf_function f2 with
      | Error _ => rw [EQ] at H4; cases H4
      | OK x =>
        rw [EQ] at H4; cases H4
        cases ef <;> simp [Ctypes.link_fundef] at H2
        subst f
        exact ⟨Internal x, rfl, by simp only [transf_fundef, EQ]; rfl⟩
    | External ef0 targs0 tres0 cc0 =>
      simp only [transf_fundef] at H3 H4
      cases H3; cases H4
      simp only [Ctypes.link_fundef] at H2
      split at H2
      · cases H2
        exact ⟨_, show Ctypes.link_fundef _ _ = _ by simp only [Ctypes.link_fundef]; rw [if_pos (by assumption)], rfl⟩
      · cases H2

end CompCert.SimplLocalsproof

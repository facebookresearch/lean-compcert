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

import CompCert.backend.Unusedglob
import CompCert.common.Globalenvs
import CompCert.lean.support.ExtSpecProps

-- Lean port of CompCert 3.17 backend/Unusedglobproof.v; differences: see docs/mirror/ADAPTATIONS.md

-- Lean: the external calls are those of the port's `ExtSpec` `S`; their properties come from
--   `hS : S.Properties` through `lean/support/ExtSpecProps` (ADAPTATIONS WD1).

namespace CompCert.Unusedglobproof

/-! Elimination of unreferenced static definitions -/

-- Rocq: From Coq Require Import FSets.
-- Rocq: Require Import Coqlib Maps Ordered Iteration Errors.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Integers Values Memory Globalenvs Events Smallstep.
-- Rocq: Require Import Op Registers RTL.
-- Rocq: Require Import Unusedglob.
-- (Lean: not opened: Ordered (the port's file does not import it) and AST (its `transform_program`
-- clashes with Unusedglob's).)
open CompCert.Coqlib CompCert.Maps CompCert.Iteration CompCert.Errors CompCert.Linking
  CompCert.Integers CompCert.Values CompCert.Globalenvs CompCert.Events CompCert.Smallstep
  CompCert.Op CompCert.Registers CompCert.RTL CompCert.Unusedglob

-- Rocq: Module ISF := FSetFacts.Facts(IS).
-- Rocq: Module ISP := FSetProperties.Properties(IS).
-- Lean: the port's `IS` (Unusedglob.lean) is a `PTree Unit`; FSet's `IS.In`, `IS.Subset`,
-- `IS.union` are Lean-only here. `PTree.set 0` is a no-op (`positive = Nat`), so the
-- identifier `0`, which `IS.add` cannot insert, is a member of every set (ADAPTATIONS O8).
abbrev IS.In (x : AST.ident) (s : IS.t) : Prop := x = 0 ∨ (s ! x) = some ()
abbrev IS.Subset (s1 s2 : IS.t) : Prop := ∀ x, IS.In x s1 → IS.In x s2
-- Lean: FSet's `IS.union` (used by the LINKING section), with `ISF.union_iff`/`ISF.union_b`.
def IS.union (s1 s2 : IS.t) : IS.t :=
  PTree.combine (fun (o1 o2 : Option Unit) => match o1 with | some _ => some () | none => o2) s1 s2

-- Lean: `get` of `IS.union` (Rocq: through `ISF.union_iff`).
private theorem IS.union_get (s1 s2 : IS.t) (x : AST.ident) :
    ((IS.union s1 s2) ! x) = (match (s1 ! x) with | some _ => some () | none => (s2 ! x)) :=
  PTree.gcombine (fun (o1 o2 : Option Unit) => match o1 with | some _ => some () | none => o2)
    rfl s1 s2 x

-- Lean: FSet's `ISF.union_iff`.
private theorem IS.union_iff (s1 s2 : IS.t) (x : AST.ident) :
    IS.In x (IS.union s1 s2) ↔ IS.In x s1 ∨ IS.In x s2 := by
  simp only [IS.In, IS.union_get]
  cases h1 : (s1 ! x) <;> cases h2 : (s2 ! x) <;> simp

-- Lean: FSet's `ISF.union_b`.
private theorem IS.union_b (s1 s2 : IS.t) (x : AST.ident) :
    IS.mem x (IS.union s1 s2) = (IS.mem x s1 || IS.mem x s2) := by
  simp only [IS.mem, IS.union_get]
  cases h1 : (s1 ! x) <;> cases h2 : (s2 ! x) <;> rfl

/-! # Relational specification of the transformation -/

/-- The transformed program is obtained from the original program
  by keeping only the global definitions that belong to a given
  set `u` of names. -/
structure match_prog_1 (u : IS.t) (p tp : program) : Prop where
  match_prog_main :
    tp.prog_main = p.prog_main
  match_prog_public :
    tp.prog_public = p.prog_public
  match_prog_def :
    ∀ id,
       ((AST.prog_defmap tp) ! id) = if IS.mem id u then ((AST.prog_defmap p) ! id) else none
  match_prog_unique :
    list_norepet (AST.prog_defs_names tp)
  -- Lean: the names of the transformed program are positive (P3; `PTree.set 0` is a no-op).
  match_prog_positive :
    ∀ id, id ∈ (AST.prog_defs_names tp) → 0 < id

/-- This set `u` (as "used") must be closed under references, and
  contain the entry point and the public identifiers of the program. -/
def ref_function (f : function) (id : AST.ident) : Prop :=
  ∃ pc i, (f.fn_code ! pc) = some i ∧ id ∈ ref_instruction i

def ref_fundef (fd : fundef) (id : AST.ident) : Prop :=
  match fd with | .Internal f => ref_function f id | .External _ => False

def ref_init (il : List AST.init_data) (id : AST.ident) : Prop :=
  ∃ ofs, .Init_addrof id ofs ∈ il

def ref_def (gd : AST.globdef fundef Unit) (id : AST.ident) : Prop :=
  match gd with
  | .Gfun fd => ref_fundef fd id
  | .Gvar gv => ref_init gv.gvar_init id

structure valid_used_set (p : program) (u : IS.t) : Prop where
  used_closed : ∀ id gd id',
    IS.In id u → ((AST.prog_defmap p) ! id) = some gd → ref_def gd id' →
    IS.In id' u
  used_main :
    IS.In p.prog_main u
  used_public : ∀ id,
    id ∈ p.prog_public → IS.In id u
  -- Lean: `id = 0 ∨` (the identifier `0` belongs to every set, see `IS.In`).
  used_defined : ∀ id,
    IS.In id u → id = 0 ∨ id ∈ (AST.prog_defs_names p) ∨ id = p.prog_main

def match_prog (p tp : program) : Prop :=
  ∃ u : IS.t, valid_used_set p u ∧ match_prog_1 u p tp

/-! # Properties of the static analysis -/

/-- Monotonic evolution of the workset. -/
-- Lean: Rocq's one-constructor inductive with named premises is a structure (constructor
-- `workset_incl_intro`, fields `SEEN`, `TODO`, `TRACK`).
structure workset_incl (w1 w2 : workset) : Prop where
  workset_incl_intro ::
  SEEN : IS.Subset w1.w_seen w2.w_seen
  TODO : w1.w_todo ⊆ w2.w_todo
  TRACK : ∀ id, IS.In id w2.w_seen →
             IS.In id w1.w_seen ∨ id ∈ w2.w_todo

theorem seen_workset_incl :
    ∀ w1 w2 id, workset_incl w1 w2 → IS.In id w1.w_seen → IS.In id w2.w_seen := by
  intro w1 w2 id H h
  exact H.SEEN id h

theorem workset_incl_refl : ∀ w, workset_incl w w := by
  intro w
  exact ⟨fun _ h => h, fun _ h => h, fun _ h => .inl h⟩

theorem workset_incl_trans :
    ∀ w1 w2 w3, workset_incl w1 w2 → workset_incl w2 w3 → workset_incl w1 w3 := by
  intro w1 w2 w3 H H0
  refine ⟨fun x h => H0.SEEN x (H.SEEN x h), fun x h => H0.TODO (H.TODO h), ?_⟩
  intro id h
  rcases H0.TRACK id h with h | h
  · rcases H.TRACK id h with h | h
    · exact .inl h
    · exact .inr (H0.TODO h)
  · exact .inr h

theorem add_workset_incl :
    ∀ id w, workset_incl w (add_workset id w) := by
  intro id w
  unfold add_workset IS.mem IS.add
  cases hget : w.w_seen ! id with
  | some unit => exact workset_incl_refl w
  | none =>
      refine ⟨?_, ?_, ?_⟩
      · intro key h
        rcases h with rfl | h
        · exact .inl rfl
        · by_cases heq : key = id
          · subst key
            by_cases hz : id = 0
            · exact .inl hz
            · exact .inr (PTree.gss _ (Nat.pos_of_ne_zero hz) () w.w_seen)
          · exact .inr (by simpa [PTree.gso _ _ _ _ heq] using h)
      · intro key h
        exact by simp [h]
      · intro key h
        rcases h with rfl | h
        · exact .inl (.inl rfl)
        · by_cases heq : key = id
          · exact .inr (by simp [heq])
          · exact .inl (.inr (by simpa [PTree.gso _ _ _ _ heq] using h))

theorem addlist_workset_incl :
    ∀ l w, workset_incl w (addlist_workset l w) := by
  intro l
  induction l with
  | nil => intro w; exact workset_incl_refl w
  | cons id ids ih =>
      intro w
      exact workset_incl_trans _ _ _ (add_workset_incl id w) (ih (add_workset id w))

theorem add_ref_function_incl :
    ∀ f w, workset_incl w (add_ref_function f w) := by
  intro f w
  unfold add_ref_function PTree.fold
  induction (PTree.elements f.fn_code) generalizing w with
  | nil => exact workset_incl_refl w
  | cons entry entries ih =>
      simp only [List.foldl_cons]
      exact workset_incl_trans _ _ _ (addlist_workset_incl (ref_instruction entry.2) w)
        (ih (addlist_workset (ref_instruction entry.2) w))

theorem add_ref_globvar_incl :
    ∀ gv w, workset_incl w (add_ref_globvar gv w) := by
  intro gv w
  unfold add_ref_globvar
  induction gv.gvar_init generalizing w with
  | nil => exact workset_incl_refl w
  | cons init rest ih =>
      simp only [List.foldl_cons]
      cases init <;> first
        | exact ih w
        | exact workset_incl_trans _ _ _ (add_workset_incl _ w) (ih (add_workset _ w))

theorem add_ref_definition_incl :
    ∀ pm id w, workset_incl w (add_ref_definition pm id w) := by
  intro pm id w
  unfold add_ref_definition
  cases h : pm ! id with
  | none => exact workset_incl_refl w
  | some gd => cases gd with
    | Gfun fd => cases fd with
      | Internal fn => exact add_ref_function_incl fn w
      | External ef => exact workset_incl_refl w
    | Gvar gv => exact add_ref_globvar_incl gv w

-- Lean: the `foldl` of `add_workset` in `initial_workset` is `addlist_workset`.
private theorem foldlAddWorkset (ids : List AST.ident) (w : workset) :
    List.foldl (fun w id => add_workset id w) w ids = addlist_workset ids w := by
  induction ids generalizing w with
  | nil => rfl
  | cons id ids ih => exact ih (add_workset id w)

theorem initial_workset_incl :
    ∀ p, workset_incl { w_seen := IS.empty, w_todo := [] } (initial_workset p) := by
  intro p
  unfold initial_workset
  rw [foldlAddWorkset]
  exact workset_incl_trans _ _ _ (addlist_workset_incl p.prog_public _)
    (add_workset_incl p.prog_main _)

/-- Soundness properties for functions that add identifiers to the workset -/
theorem seen_add_workset :
    ∀ id (w : workset), IS.In id (add_workset id w).w_seen := by
  intro id w
  by_cases hz : id = 0
  · exact .inl hz
  · unfold add_workset IS.mem IS.add
    cases h : w.w_seen ! id with
    | some unit => exact .inr (by simp [h])
    | none => exact .inr (by simpa using PTree.gss _ (Nat.pos_of_ne_zero hz) () w.w_seen)

theorem seen_addlist_workset :
    ∀ id l (w : workset),
    id ∈ l → IS.In id (addlist_workset l w).w_seen := by
  intro id l
  induction l with
  | nil => intro w h; contradiction
  | cons head tail ih =>
      intro w h
      simp only [List.mem_cons] at h
      rcases h with heq | h
      · subst id
        exact seen_workset_incl _ _ _ (addlist_workset_incl tail (add_workset head w))
          (seen_add_workset head w)
      · exact ih (add_workset head w) h

-- Lean: the traversal of `PTree.fold` (Rocq: `PTree_Properties.fold_rec`).
private theorem foldRefEntriesIncl
    (entries : List (AST.ident × instruction)) (w : workset) :
    workset_incl w (entries.foldl (fun result entry =>
      addlist_workset (ref_instruction entry.2) result) w) := by
  induction entries generalizing w with
  | nil => exact workset_incl_refl w
  | cons entry entries ih =>
      exact workset_incl_trans _ _ _ (addlist_workset_incl (ref_instruction entry.2) w)
        (ih (addlist_workset (ref_instruction entry.2) w))

private theorem usedFoldRefEntries {id : AST.ident}
    {target : AST.ident × instruction}
    {entries : List (AST.ident × instruction)} {w : workset}
    (hentry : target ∈ entries) (href : id ∈ ref_instruction target.2) :
    IS.In id (entries.foldl (fun result entry =>
      addlist_workset (ref_instruction entry.2) result) w).w_seen := by
  induction entries generalizing w with
  | nil => exact False.elim (by simpa using hentry)
  | cons entry entries ih =>
      rcases List.mem_cons.mp hentry with heq | hmem
      · subst target
        exact (foldRefEntriesIncl entries _).SEEN _ (seen_addlist_workset _ _ _ href)
      · exact ih (w := addlist_workset (ref_instruction entry.2) w) hmem

theorem seen_add_ref_function :
    ∀ id f w,
    ref_function f id → IS.In id (add_ref_function f w).w_seen := by
  intro id f w href
  rcases href with ⟨pc, instr, hget, href⟩
  unfold add_ref_function PTree.fold
  exact usedFoldRefEntries (PTree.elements_correct _ _ _ hget) href

-- Lean: the traversal of `add_ref_globvar` (Rocq: the local assertion).
private theorem foldInitIncl (inits : List AST.init_data) (w : workset) :
    workset_incl w (inits.foldl (fun result init =>
      match init with
      | .Init_addrof id _ => add_workset id result
      | _ => result) w) := by
  induction inits generalizing w with
  | nil => exact workset_incl_refl w
  | cons init rest ih =>
      cases init <;> first
        | exact ih w
        | exact workset_incl_trans _ _ _ (add_workset_incl _ w) (ih (add_workset _ w))

private theorem usedFoldInit {id : AST.ident} {ofs : Ptrofs}
    {inits : List AST.init_data} {w : workset}
    (hmem : AST.init_data.Init_addrof id ofs ∈ inits) :
    IS.In id (inits.foldl (fun result init =>
      match init with
      | .Init_addrof id _ => add_workset id result
      | _ => result) w).w_seen := by
  induction inits generalizing w with
  | nil => exact False.elim (by simpa using hmem)
  | cons init rest ih =>
      by_cases heq : AST.init_data.Init_addrof id ofs = init
      · subst init
        exact (foldInitIncl rest _).SEEN _ (seen_add_workset id w)
      · have htail : AST.init_data.Init_addrof id ofs ∈ rest :=
          (List.mem_cons.mp hmem).resolve_left heq
        cases init <;> first
          | exact ih (w := w) htail
          | exact ih (w := add_workset _ w) htail

theorem seen_add_ref_definition :
    ∀ pm id gd id' w,
    (pm ! id) = some gd → ref_def gd id' → IS.In id' (add_ref_definition pm id w).w_seen := by
  intro pm id gd id' w hget href
  unfold add_ref_definition
  rw [hget]
  cases gd with
  | Gfun fd =>
      cases fd with
      | Internal fn => exact seen_add_ref_function _ _ _ href
      | External ef => simp [ref_def, ref_fundef] at href
  | Gvar gv =>
      rcases href with ⟨ofs, hmem⟩
      unfold add_ref_globvar
      exact usedFoldInit hmem

theorem seen_main_initial_workset :
    ∀ p, IS.In p.prog_main (initial_workset p).w_seen := by
  intro p
  unfold initial_workset
  exact seen_add_workset _ _

theorem seen_public_initial_workset :
    ∀ p id, id ∈ p.prog_public → IS.In id (initial_workset p).w_seen := by
  intro p id h
  unfold initial_workset
  rw [foldlAddWorkset]
  apply (add_workset_incl p.prog_main _).SEEN
  exact seen_addlist_workset _ _ _ h

/-! # Correctness of the transformation with respect to the relational specification -/

/-! Correctness of the dependency graph traversal. -/

section ANALYSIS

variable (p : program)

local notation "pm" => AST.prog_defmap p

-- Lean: the definitions take the program explicitly (Rocq: section variable).
def workset_invariant (p : program) (w : workset) : Prop :=
  ∀ id gd id',
  IS.In id w.w_seen → ¬ id ∈ w.w_todo → ((AST.prog_defmap p) ! id) = some gd → ref_def gd id' →
  IS.In id' w.w_seen

def used_set_closed (p : program) (u : IS.t) : Prop :=
  ∀ id gd id',
  IS.In id u → ((AST.prog_defmap p) ! id) = some gd → ref_def gd id' → IS.In id' u

theorem iter_step_invariant :
    ∀ w,
    workset_invariant p w →
    match iter_step pm w with
    | .inl u => used_set_closed p u
    | .inr w' => workset_invariant p w' := by
  intro w hinv
  unfold iter_step
  cases htodo : w.w_todo with
  | nil =>
      intro id gd id' hu hget href
      exact hinv id gd id' hu (by simp [htodo]) hget href
  | cons current rest =>
      let base : workset := { w_seen := w.w_seen, w_todo := rest }
      let next := add_ref_definition pm current base
      have hincl : workset_incl base next := add_ref_definition_incl _ _ _
      intro id gd id' hu hnot hget href
      rcases hincl.TRACK id hu with hold | htodo'
      · by_cases heq : id = current
        · subst id
          exact seen_add_ref_definition _ _ _ _ _ hget href
        · apply hincl.SEEN
          apply hinv id gd id' hold
          · simp only [htodo, List.mem_cons, not_or]
            exact ⟨heq, by
              intro hrest
              exact hnot (hincl.TODO hrest)⟩
          · exact hget
          · exact href
      · exact absurd htodo' hnot

-- Lean: `positive = Nat`: the key `0` is bound in no `PTree` (`PTree.set 0` is a no-op,
-- ADAPTATIONS O8).
private theorem ptree_get_zero {A : Type} (m : PTree A) : PTree.get 0 m = none := by
  cases m <;> simp [PTree.get]

-- Lean: only positive keys are bound in a `PTree` (from `ptree_get_zero`).
private theorem ptree_get_pos {A : Type} {i : positive} {m : PTree A} {v : A} :
    PTree.get i m = some v → 1 ≤ i := by
  intro h
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; rw [ptree_get_zero] at h; cases h
  · exact h0

-- Lean: the initial workset satisfies the invariant (Rocq: inline in `used_globals_sound`).
private theorem initialWorksetInvariant :
    workset_invariant p (initial_workset p) := by
  have hincl := initial_workset_incl p
  intro id gd id' hu hnot hget href
  rcases hincl.TRACK id hu with hempty | htodo
  · rcases hempty with hz | hempty
    · subst id
      rw [ptree_get_zero] at hget
      contradiction
    · simp [IS.empty, PTree.empty, PTree.get] at hempty
  · exact absurd htodo hnot

theorem used_globals_sound :
    ∀ u, used_globals p pm = some u → used_set_closed p u := by
  intro u hrun
  unfold used_globals at hrun
  exact Iteration.PrimIter.iterate_prop (iter_step pm) (workset_invariant p) (used_set_closed p)
    (fun w hw => by
      have h := iter_step_invariant p w hw
      revert h; cases iter_step pm w <;> exact id) _ _ hrun (initialWorksetInvariant p)

theorem used_globals_incl :
    ∀ u, used_globals p pm = some u → IS.Subset (initial_workset p).w_seen u := by
  intro u hrun
  unfold used_globals at hrun
  refine Iteration.PrimIter.iterate_prop (iter_step pm)
    (fun w => IS.Subset (initial_workset p).w_seen w.w_seen) (IS.Subset (initial_workset p).w_seen)
    ?_ _ _ hrun (fun _ h => h)
  intro w hw
  unfold iter_step
  cases w.w_todo with
  | nil => exact hw
  | cons id rem =>
      exact fun x hx =>
        (add_ref_definition_incl pm id { w_seen := w.w_seen, w_todo := rem }).SEEN _ (hw x hx)

-- Lean: `PTree.fold` with `&&` checks every entry (Rocq: `IS.for_all_2`).
private theorem foldAndTrue {A : Type} (pred : A → Bool)
    (entries : List A) (initial : Bool)
    (h : entries.foldl (fun acc entry => acc && pred entry) initial = true) :
    initial = true ∧ ∀ entry, entry ∈ entries → pred entry = true := by
  induction entries generalizing initial with
  | nil => exact ⟨h, by simp⟩
  | cons head tail ih =>
      have htail := ih (initial := initial && pred head) h
      have hparts : initial = true ∧ pred head = true := by
        simpa only [Bool.and_eq_true] using htail.1
      refine ⟨hparts.1, ?_⟩
      intro entry hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact hparts.2
      · exact htail.2 entry hmem

private theorem foldSetGetMem {A : Type} {id : AST.ident} {value : A}
    (defs : List (AST.ident × A)) (acc : PTree A)
    (h : (defs.foldl (fun m entry => m.set entry.1 entry.2) acc).get id =
      some value) : acc.get id = some value ∨ id ∈ defs.map Prod.fst := by
  induction defs generalizing acc with
  | nil => exact .inl h
  | cons entry defs ih =>
      rcases ih (acc := acc.set entry.1 entry.2) h with hacc | hmem
      · by_cases heq : id = entry.1
        · exact .inr (by simp [heq])
        · exact .inl (by simpa [Maps.PTree.gso _ _ _ _ heq] using hacc)
      · exact .inr (by simp [hmem])

-- Lean: Rocq's `in_prog_defmap` direction used by `used_globals_valid`.
private theorem defmapGetMem {p : program} {id : AST.ident}
    {gd : AST.globdef fundef Unit} (h : ((AST.prog_defmap p) ! id) = some gd) :
    id ∈ (AST.prog_defs_names p) := by
  unfold AST.prog_defmap at h
  rcases foldSetGetMem p.prog_defs PTree.empty h with h | h
  · simp [PTree.empty, PTree.get] at h
  · exact h

theorem used_globals_valid :
    ∀ u,
    used_globals p pm = some u →
    IS.for_all (global_defined p pm) u = true →
    valid_used_set p u := by
  intro u hrun hdefined
  constructor
  · intro id gd id' hu hget href
    exact used_globals_sound p u hrun id gd id' hu hget href
  · exact used_globals_incl p u hrun _ (seen_main_initial_workset p)
  · intro id hpub
    exact used_globals_incl p u hrun _ (seen_public_initial_workset p id hpub)
  · intro id hu
    rcases hu with rfl | hu
    · exact .inl rfl
    · unfold IS.for_all PTree.fold at hdefined
      have hentry : (id, ()) ∈ PTree.elements u :=
        PTree.elements_correct _ _ _ hu
      have hglobal := (foldAndTrue
        (fun entry : AST.ident × Unit => global_defined p pm entry.1)
        (PTree.elements u) true hdefined).2 (id, ()) hentry
      cases hget : (AST.prog_defmap p) ! id with
      | some gd => exact .inr (.inl (defmapGetMem hget))
      | none =>
          simp only [global_defined, hget, decide_eq_true_eq] at hglobal
          exact .inr (.inr hglobal)

end ANALYSIS

/-! Properties of the elimination of unused global definitions. -/

section TRANSFORMATION

variable (p : program)
variable (used : IS.t)

local notation "add_def" =>
  fun (m : prog_map) (idg : AST.ident × AST.globdef fundef Unit) => PTree.set (Prod.fst idg) (Prod.snd idg) m

theorem filter_globdefs_accu :
    ∀ defs accu1 accu2 u,
    filter_globdefs u (accu1 ++ accu2) defs = filter_globdefs u accu1 defs ++ accu2 := by
  intro defs
  induction defs with
  | nil => intro accu1 accu2 u; rfl
  | cons entry defs ih =>
      intro accu1 accu2 u
      rcases entry with ⟨id, gd⟩
      simp only [filter_globdefs, IS.mem, IS.remove]
      split
      · simpa only [List.cons_append] using ih ((id, gd) :: accu1) accu2 (PTree.remove id u)
      · exact ih accu1 accu2 u

theorem filter_globdefs_nil :
    ∀ u accu defs,
    filter_globdefs u accu defs = filter_globdefs u [] defs ++ accu := by
  intro u accu defs
  simpa using filter_globdefs_accu defs [] accu u

-- Lean: `PTree.remove` (Rocq: `PTree.grspec`).
private theorem getRemove {α : Type} (m : PTree α) (p q : AST.ident) :
    (m.remove q).get p = if p = q then none else m.get p :=
  Maps.PTree.grspec _ _ m

theorem filter_globdefs_map_1 :
    ∀ id l u (m1 : prog_map),
    IS.mem id u = false →
    (m1 ! id) = none →
    ((List.foldl add_def m1 (filter_globdefs u [] l)) ! id) = none := by
  intro id l
  induction l with
  | nil => intro u m1 _ ha; exact ha
  | cons entry defs ih =>
      intro u m1 hu ha
      have hu' : u.get id = none := by
        simp only [IS.mem] at hu
        cases h : u.get id <;> simp_all
      rcases entry with ⟨key, gd⟩
      simp only [filter_globdefs, IS.mem, IS.remove]
      cases hk : u.get key with
      | none =>
          simp only [Option.isSome, Bool.false_eq_true, if_false]
          exact ih u m1 hu ha
      | some unit =>
          simp only [Option.isSome, if_true]
          rw [filter_globdefs_nil, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          have hne : id ≠ key := by
            intro h
            subst id
            rw [hk] at hu'
            contradiction
          rw [Maps.PTree.gso _ _ _ _ hne]
          apply ih (u.remove key) m1
          · simp only [IS.mem]
            rw [getRemove, if_neg hne, hu']
            rfl
          · exact ha

theorem filter_globdefs_map_2 :
    ∀ id l u (m1 m2 : prog_map),
    IS.mem id u = true →
    (m1 ! id) = (m2 ! id) →
    ((List.foldl add_def m1 (filter_globdefs u [] l)) ! id) =
      ((List.foldl add_def m2 (List.reverse l)) ! id) := by
  intro id l
  induction l with
  | nil => intro u m1 m2 _ ha; exact ha
  | cons entry defs ih =>
      intro u m1 m2 hu ha
      rcases entry with ⟨key, gd⟩
      simp only [filter_globdefs, IS.mem, IS.remove, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      cases hk : u.get key with
      | none =>
          simp only [Option.isSome, Bool.false_eq_true, if_false]
          have hne : id ≠ key := by
            intro h
            subst id
            simp [IS.mem, hk] at hu
          rw [Maps.PTree.gso _ _ _ _ hne]
          exact ih u m1 m2 hu ha
      | some unit =>
          simp only [Option.isSome, if_true]
          rw [filter_globdefs_nil, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          by_cases h : id = key
          · subst id
            have hpos : 1 ≤ key := ptree_get_pos hk
            simp [Maps.PTree.gss _ hpos _ _]
          · rw [Maps.PTree.gso _ _ _ _ h, Maps.PTree.gso _ _ _ _ h]
            apply ih (u.remove key) m1 m2
            · simp only [IS.mem] at hu ⊢
              rw [getRemove, if_neg h]
              exact hu
            · exact ha

theorem filter_globdefs_map :
    ∀ id u defs,
    ((PTree_Properties.of_list (filter_globdefs u [] (List.reverse defs))) ! id) =
    if IS.mem id u then ((PTree_Properties.of_list defs) ! id) else none := by
  intro id u defs
  show ((List.foldl add_def PTree.empty (filter_globdefs u [] (List.reverse defs))) ! id) =
    if IS.mem id u then ((List.foldl add_def PTree.empty defs) ! id) else none
  split <;> rename_i h
  · simpa only [List.reverse_reverse] using
      (filter_globdefs_map_2 id defs.reverse u PTree.empty PTree.empty h rfl)
  · exact filter_globdefs_map_1 id defs.reverse u PTree.empty (by simpa using h) rfl

theorem filter_globdefs_domain :
    ∀ id l u,
    id ∈ (filter_globdefs u [] l).map Prod.fst → IS.In id u ∧ id ∈ l.map Prod.fst := by
  intro id l
  induction l with
  | nil => intro u h; simp [filter_globdefs] at h
  | cons entry defs ih =>
      intro u h
      rcases entry with ⟨key, gd⟩
      cases hk : u.get key with
      | none =>
          simp only [filter_globdefs, IS.mem, IS.remove, hk, Option.isSome, if_false] at h
          have hi := ih u h
          exact ⟨hi.1, by simp [hi.2]⟩
      | some unit =>
          simp only [filter_globdefs, IS.mem, IS.remove, hk, Option.isSome, if_true] at h
          rw [filter_globdefs_nil, List.map_append] at h
          simp only [List.map_cons, List.map_nil, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | rfl
          · have hi := ih _ h
            have hne : id ≠ key := by
              intro heq
              subst id
              rcases hi.1 with hz | hg
              · subst key
                rw [ptree_get_zero] at hk
                contradiction
              · rw [Maps.PTree.grs] at hg
                contradiction
            have hused := hi.1
            rw [IS.In, Maps.PTree.gro _ _ _ hne] at hused
            exact ⟨hused, by simp [hi.2]⟩
          · exact ⟨.inr (by simpa using hk), by simp⟩

-- Lean: `list_norepet` is Lean core's `List.Nodup`.
private theorem list_norepet_of_nodup {A : Type} {l : List A} (h : l.Nodup) : list_norepet l := by
  induction l with
  | nil => exact .list_norepet_nil
  | cons hd tl ih =>
      rw [List.nodup_cons] at h
      exact .list_norepet_cons _ _ h.1 (ih h.2)

theorem filter_globdefs_unique_names :
    ∀ l u, list_norepet ((filter_globdefs u [] l).map Prod.fst) := by
  intro l u
  apply list_norepet_of_nodup
  induction l generalizing u with
  | nil => simp [filter_globdefs]
  | cons entry defs ih =>
      rcases entry with ⟨key, gd⟩
      cases hk : u.get key with
      | none => simpa [filter_globdefs, IS.mem, IS.remove, hk] using ih u
      | some unit =>
          simp [filter_globdefs, IS.mem, IS.remove, hk]
          rw [filter_globdefs_nil, List.map_append]
          simp only [List.map_cons, List.map_nil, List.nodup_append]
          refine ⟨ih (u.remove key), by simp, ?_⟩
          intro x hx y hy heq
          simp only [List.mem_singleton] at hy
          subst y
          subst x
          have hd := (filter_globdefs_domain _ _ _ hx).1
          rcases hd with hz | hg
          · subst key
            rw [ptree_get_zero] at hk
            contradiction
          · rw [Maps.PTree.grs] at hg
            contradiction

-- Lean: the names kept by `filter_globdefs` are positive (`match_prog_positive`).
private theorem filterGlobdefsNamesPositive (used : IS.t)
    (defs : List (AST.ident × AST.globdef fundef Unit)) :
    ∀ id, id ∈ (filter_globdefs used [] defs).map Prod.fst → 0 < id := by
  intro id hmem
  apply Nat.pos_of_ne_zero
  intro hid
  subst id
  induction defs generalizing used with
  | nil => simp [filter_globdefs] at hmem
  | cons entry defs ih =>
      rcases entry with ⟨key, gd⟩
      cases hk : used.get key with
      | none =>
          simp only [filter_globdefs, IS.mem, IS.remove, hk, Option.isSome, if_false] at hmem
          exact ih used hmem
      | some unit =>
          simp only [filter_globdefs, IS.mem, IS.remove, hk, Option.isSome, if_true] at hmem
          rw [filter_globdefs_nil, List.map_append] at hmem
          simp only [List.map_cons, List.map_nil,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with htail | hhead
          · exact ih (used.remove key) htail
          · have hkey : key = 0 := hhead.symm
            subst key
            rw [ptree_get_zero] at hk
            contradiction

end TRANSFORMATION

theorem transf_program_match :
    ∀ p tp, transform_program p = .OK tp → match_prog p tp := by
  intro p tp htrans
  unfold transform_program at htrans
  dsimp only at htrans
  cases hused : used_globals p (AST.prog_defmap p) with
  | none => simp [hused] at htrans
  | some used =>
      simp only [hused] at htrans
      cases hall : IS.for_all (global_defined p (AST.prog_defmap p)) used with
      | false => simp [hall] at htrans
      | true =>
          simp only [hall] at htrans
          cases htrans
          refine ⟨used, used_globals_valid p used hused hall, ?_⟩
          constructor
          · rfl
          · rfl
          · intro id
            exact filter_globdefs_map id used p.prog_defs
          · exact filter_globdefs_unique_names _ _
          · exact filterGlobdefsNamesPositive used p.prog_defs.reverse

-- Lean: every symbol of a program's global environment has a definition (Rocq: inline in
-- `init_meminj_invert_strong`, through `prog_defmap_dom`, `Genv.find_symbol_inversion` and
-- `Genv.find_def_symbol`).
private theorem globalenvSymbolHasDef {F V : Type} (program : AST.program F V) {id : AST.ident}
    {b : block} (h : Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv program) id = some b) :
    ∃ gd, Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv program) b = some gd := by
  have hid : 0 < id := ptree_get_pos h
  obtain ⟨gd, DM⟩ := AST.prog_defmap_dom program id hid
    (Globalenvs.Genv.find_symbol_inversion program id b h)
  obtain ⟨b', P, Q⟩ := (Globalenvs.Genv.find_def_symbol program id gd).mp DM
  rw [h] at P
  cases P
  exact ⟨gd, Q⟩


/-! # Semantic preservation -/

section SOUNDNESS

variable {p tp : program} {used : IS.t}
variable (USED_VALID : valid_used_set p used)
variable (TRANSF : match_prog_1 used p tp)

local notation "ge" => Globalenvs.Genv.globalenv p
local notation "tge" => Globalenvs.Genv.globalenv tp
local notation "pm" => AST.prog_defmap p

-- Lean: the port's semantics take the external-call specification `S`; `hS` gives the properties
-- that Rocq states as axioms of `external_call` (Events.v).
variable (S : ExtSpec) (hS : S.Properties)

-- Lean: the definitions of this section take the section variables they use explicitly.
def kept (used : IS.t) (id : AST.ident) : Prop := IS.In id used

include USED_VALID in
theorem kept_closed :
    ∀ id gd id',
    kept used id → (pm ! id) = some gd → ref_def gd id' → kept used id' := by
  intro id gd id' h1 h2 h3
  exact USED_VALID.used_closed id gd id' h1 h2 h3

include USED_VALID in
theorem kept_main :
    kept used p.prog_main :=
  USED_VALID.used_main

include USED_VALID in
theorem kept_public :
    ∀ id, id ∈ p.prog_public → kept used id :=
  USED_VALID.used_public

/-! Relating `Genv.find_symbol` operations in the original and transformed program -/

include TRANSF in
theorem transform_find_symbol_1 :
    ∀ id b,
    Globalenvs.Genv.find_symbol ge id = some b → kept used id → ∃ b', Globalenvs.Genv.find_symbol tge id = some b' := by
  intro id b hs hkept
  have hmatch := TRANSF
  obtain ⟨gd, hd⟩ := globalenvSymbolHasDef p hs
  have hdm : (AST.prog_defmap p).get id = some gd :=
    (Globalenvs.Genv.find_def_symbol p id gd).mpr ⟨b, hs, hd⟩
  have hsome : (used.get id).isSome = true := by
    rcases hkept with rfl | hk
    · rw [ptree_get_zero] at hdm
      contradiction
    · simp [hk]
  have htdm : (AST.prog_defmap tp).get id = some gd := by
    rw [hmatch.match_prog_def id, if_pos hsome]
    exact hdm
  obtain ⟨tb, hts, _⟩ := (Globalenvs.Genv.find_def_symbol tp id gd).mp htdm
  exact ⟨tb, hts⟩

include TRANSF in
theorem transform_find_symbol_2 :
    ∀ id b,
    Globalenvs.Genv.find_symbol tge id = some b → kept used id ∧ ∃ b', Globalenvs.Genv.find_symbol ge id = some b' := by
  intro id tb hts
  have hmatch := TRANSF
  obtain ⟨gd, htd⟩ := globalenvSymbolHasDef tp hts
  have htdm : (AST.prog_defmap tp).get id = some gd :=
    (Globalenvs.Genv.find_def_symbol tp id gd).mpr ⟨tb, hts, htd⟩
  rw [hmatch.match_prog_def id] at htdm
  cases hu : (used.get id).isSome with
  | false => simp [hu] at htdm
  | true =>
      have hk : kept used id := by
        cases hg : used.get id with
        | none => simp [hg] at hu
        | some unit => exact .inr hg
      have hdm : (AST.prog_defmap p).get id = some gd := by simpa [hu] using htdm
      obtain ⟨b, hs, _⟩ := (Globalenvs.Genv.find_def_symbol p id gd).mp hdm
      exact ⟨hk, b, hs⟩

/-- Injections that preserve used globals. -/
structure meminj_preserves_globals (p tp : program) (used : IS.t) (f : meminj) : Prop where
  symbols_inject_1 : ∀ id b b' delta,
    f b = some (b', delta) → Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv p) id = some b →
    delta = 0 ∧ Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv tp) id = some b'
  symbols_inject_2 : ∀ id b,
    kept used id → Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv p) id = some b →
    ∃ b', Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv tp) id = some b' ∧ f b = some (b', 0)
  symbols_inject_3 : ∀ id b',
    Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv tp) id = some b' →
    ∃ b, Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv p) id = some b ∧ f b = some (b', 0)
  defs_inject : ∀ b b' delta gd,
    f b = some (b', delta) → Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv p) b = some gd →
    Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv tp) b' = some gd ∧ delta = 0 ∧
    (∀ id, ref_def gd id → kept used id)
  defs_rev_inject : ∀ b b' delta gd,
    f b = some (b', delta) → Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv tp) b' = some gd →
    Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv p) b = some gd ∧ delta = 0

def init_meminj (p tp : program) : meminj :=
  fun b =>
    match Globalenvs.Genv.invert_symbol (Globalenvs.Genv.globalenv p) b with
    | some id =>
        match Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv tp) id with
        | some b' => some (b', 0)
        | none => none
    | none => none

theorem init_meminj_eq :
    ∀ id b b',
    Globalenvs.Genv.find_symbol ge id = some b → Globalenvs.Genv.find_symbol tge id = some b' →
    init_meminj p tp b = some (b', 0) := by
  intro id b tb hs hts
  unfold init_meminj
  simp [Globalenvs.Genv.find_invert_symbol _ id b hs, hts]

theorem init_meminj_invert :
    ∀ b b' delta,
    init_meminj p tp b = some (b', delta) →
    delta = 0 ∧ ∃ id, Globalenvs.Genv.find_symbol ge id = some b ∧ Globalenvs.Genv.find_symbol tge id = some b' := by
  intro b tb delta h
  unfold init_meminj at h
  cases hi : Globalenvs.Genv.invert_symbol (Globalenvs.Genv.globalenv p) b with
  | none => simp [hi] at h
  | some id =>
      cases ht : Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv tp) id with
      | none => simp [hi, ht] at h
      | some tb' =>
          simp only [hi, ht, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, id,
            Globalenvs.Genv.invert_find_symbol _ id b hi, ht⟩

include USED_VALID TRANSF in
theorem init_meminj_preserves_globals :
    meminj_preserves_globals p tp used (init_meminj p tp) := by
  have hvalid := USED_VALID
  have hmatch := TRANSF
  constructor
  · intro id b tb delta hm hs
    obtain ⟨rfl, witness, hws, hwt⟩ := init_meminj_invert b tb delta hm
    have hid : witness = id :=
      (Globalenvs.Genv.globalenv p).genv_vars_inj witness id b hws hs
    subst witness
    exact ⟨rfl, hwt⟩
  · intro id b hk hs
    obtain ⟨tb, ht⟩ := transform_find_symbol_1 hmatch id b hs hk
    exact ⟨tb, ht, init_meminj_eq id b tb hs ht⟩
  · intro id tb ht
    obtain ⟨_, b, hs⟩ := transform_find_symbol_2 hmatch id tb ht
    exact ⟨b, hs, init_meminj_eq id b tb hs ht⟩
  · intro b tb delta gd hm hd
    obtain ⟨rfl, id, hs, ht⟩ := init_meminj_invert b tb delta hm
    have hdm : (AST.prog_defmap p).get id = some gd :=
      (Globalenvs.Genv.find_def_symbol p id gd).mpr ⟨b, hs, hd⟩
    obtain ⟨hk, _⟩ := transform_find_symbol_2 hmatch id tb ht
    have hsome : (used.get id).isSome = true := by
      rcases hk with rfl | hget
      · rw [ptree_get_zero] at hdm
        contradiction
      · simp [hget]
    have htdm : (AST.prog_defmap tp).get id = some gd := by
      rw [hmatch.match_prog_def id, if_pos hsome]
      exact hdm
    obtain ⟨tb', ht', htd⟩ := (Globalenvs.Genv.find_def_symbol tp id gd).mp htdm
    have heq : tb' = tb := by rw [ht] at ht'; exact (Option.some.inj ht').symm
    subst tb'
    exact ⟨htd, rfl, fun id' href => hvalid.used_closed _ _ _ hk hdm href⟩
  · intro b tb delta gd hm htd
    obtain ⟨rfl, id, hs, ht⟩ := init_meminj_invert b tb delta hm
    have htdm : (AST.prog_defmap tp).get id = some gd :=
      (Globalenvs.Genv.find_def_symbol tp id gd).mpr ⟨tb, ht, htd⟩
    rw [hmatch.match_prog_def id] at htdm
    cases hu : (used.get id).isSome with
    | false => simp [hu] at htdm
    | true =>
        have hdm : (AST.prog_defmap p).get id = some gd := by simpa [hu] using htdm
        obtain ⟨b', hs', hd'⟩ := (Globalenvs.Genv.find_def_symbol p id gd).mp hdm
        have heq : b' = b := by rw [hs] at hs'; exact (Option.some.inj hs').symm
        subst b'
        exact ⟨hd', rfl⟩


private theorem globalenvPublic {F V : Type} (program : AST.program F V) :
    (Globalenvs.Genv.globalenv program).genv_public = program.prog_public := by
  have addGlobalsPublic : ∀ (defs : List (AST.ident × AST.globdef F V)) (g : Globalenvs.Genv.t F V),
      (Globalenvs.Genv.add_globals g defs).genv_public = g.genv_public := by
    intro defs
    induction defs with
    | nil => intro g; rfl
    | cons gd defs ih =>
        intro g
        exact ih (Globalenvs.Genv.add_global g gd)
  unfold Globalenvs.Genv.globalenv
  rw [addGlobalsPublic]
  rfl


include USED_VALID TRANSF in
theorem globals_symbols_inject :
    ∀ j, meminj_preserves_globals p tp used j → symbols_inject j ge tge := by
  intro j h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id
    simp only [Globalenvs.Genv.toSenv_publicSymbol]
    unfold Globalenvs.Genv.public_symbol
    rw [globalenvPublic tp, globalenvPublic p, TRANSF.match_prog_public]
    cases hs : Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv tp) id with
    | some tb =>
        obtain ⟨b, hs', _⟩ := h.symbols_inject_3 id tb hs
        simp [hs, hs']
    | none =>
        cases hs' : Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv p) id with
        | none => simp [hs, hs']
        | some b =>
            by_cases hmem : id ∈ p.prog_public
            · have hk : kept used id := by
                exact USED_VALID.used_public _ hmem
              obtain ⟨tb, ht, _⟩ := h.symbols_inject_2 id b hk hs'
              rw [ht] at hs
              contradiction
            · simp [hs, hs', hmem]
  · exact h.symbols_inject_1
  · intro id b hpub hs
    simp only [Globalenvs.Genv.toSenv_publicSymbol] at hpub
    simp only [Globalenvs.Genv.toSenv_findSymbol] at hs ⊢
    unfold Globalenvs.Genv.public_symbol at hpub
    rw [hs] at hpub
    rw [globalenvPublic p] at hpub
    have hmem : id ∈ p.prog_public := by simpa using hpub
    obtain ⟨tb, ht, hm⟩ := h.symbols_inject_2 id b (USED_VALID.used_public _ hmem) hs
    exact ⟨tb, hm, ht⟩
  · intro b tb delta hmap
    simp only [Globalenvs.Genv.toSenv_blockIsVolatile]
    unfold Globalenvs.Genv.block_is_volatile Globalenvs.Genv.find_var_info
    cases hsrc : Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv p) b with
    | none =>
        cases htgt : Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv tp) tb with
        | none => rfl
        | some gd =>
            obtain ⟨hbad, _⟩ := h.defs_rev_inject b tb delta gd hmap htgt
            rw [hsrc] at hbad
            contradiction
    | some gd =>
        obtain ⟨htgt, _, _⟩ := h.defs_inject b tb delta gd hmap hsrc
        simp [Globalenvs.Genv.find_var_info, hsrc, htgt]

theorem symbol_address_inject :
    ∀ j id ofs,
    meminj_preserves_globals p tp used j → kept used id →
    Val.inject j (Globalenvs.Genv.symbol_address ge id ofs) (Globalenvs.Genv.symbol_address tge id ofs) := by
  intro j id ofs h hk
  unfold Globalenvs.Genv.symbol_address
  cases hs : Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv p) id with
  | none => exact .val_inject_undef _
  | some b =>
      obtain ⟨tb, ht, hm⟩ := h.symbols_inject_2 id b hk hs
      rw [ht]
      exact .inject_ptr b ofs tb ofs 0 hm
        (by simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr])


/-! Semantic preservation -/

def regset_inject (f : meminj) (rs rs' : regset) : Prop :=
  ∀ r, Val.inject f rs#r rs'#r

theorem regs_inject :
    ∀ f rs rs', regset_inject f rs rs' → ∀ l, Val.inject_list f rs##l rs'##l := by
  intro f rs rs' h l
  induction l with
  | nil => exact .inject_list_nil
  | cons reg regs ih => exact .inject_list_cons (h reg) ih

theorem set_reg_inject :
    ∀ f rs rs' r v v',
    regset_inject f rs rs' → Val.inject f v v' →
    regset_inject f (rs#r <- v) (rs'#r <- v') := by
  intro f rs rs' r v v' hregs hv
  cases r with
  | zero => simpa [PMap.set, PMap.get, PTree.set.eq_def] using hregs
  | succ r =>
      intro r'
      unfold PMap.get PMap.set
      by_cases heq : r' = Nat.succ r
      · subst r'
        rw [Maps.PTree.gss _ (Nat.succ_le_succ (Nat.zero_le r)) _ _,
          Maps.PTree.gss _ (Nat.succ_le_succ (Nat.zero_le r)) _ _]
        exact hv
      · rw [Maps.PTree.gso _ _ _ _ heq, Maps.PTree.gso _ _ _ _ heq]
        exact hregs r'

theorem set_res_inject :
    ∀ f rs rs' res v v',
    regset_inject f rs rs' → Val.inject f v v' →
    regset_inject f (regmap_setres res v rs) (regmap_setres res v' rs') := by
  intro f rs rs' res v v' h hv
  cases res with
  | BR reg => exact set_reg_inject _ _ _ _ _ _ h hv
  | BR_none => exact h
  | BR_splitlong hi lo => exact h

theorem regset_inject_incr :
    ∀ f f' rs rs', regset_inject f rs rs' → inject_incr f f' → regset_inject f' rs rs' := by
  intro f f' rs rs' h hincr r
  exact val_inject_incr _ _ _ _ hincr (h r)

theorem regset_undef_inject :
    ∀ f, regset_inject f (Regmap.init .Vundef) (Regmap.init .Vundef) := by
  intro f r
  simp [Regmap.get, Regmap.init, PMap.get, PMap.init, PTree.empty]
  exact .val_inject_undef _

theorem init_regs_inject :
    ∀ f args args', Val.inject_list f args args' →
    ∀ params,
    regset_inject f (init_regs args params) (init_regs args' params) := by
  intro f args args' h params
  induction params generalizing args args' with
  | nil =>
      intro r
      simp [RTL.init_regs, PMap.get, PMap.init, PTree.empty]
      exact .val_inject_undef _
  | cons param params ih =>
      cases h with
      | inject_list_nil =>
          intro r
          simp [RTL.init_regs, PMap.get, PMap.init, PTree.empty]
          exact .val_inject_undef _
      | inject_list_cons harg htail =>
          exact set_reg_inject _ _ _ _ _ _ (ih _ _ htail) harg

-- Lean: the inductives take the section variables explicitly; the stack blocks are positive
-- (premises `SPPOS`, `TSPPOS`, P3), as in the previous port.
inductive match_stacks (p tp : program) (used : IS.t) (j : meminj) :
        List stackframe → List stackframe → block → block → Prop where
  | match_stacks_nil {bound tbound} :
      meminj_preserves_globals p tp used j →
      Ple (Globalenvs.Genv.globalenv p).genv_next bound → Ple (Globalenvs.Genv.globalenv tp).genv_next tbound →
      match_stacks p tp used j [] [] bound tbound
  | match_stacks_cons {res f sp pc rs s tsp trs ts bound tbound}
         (STACKS : match_stacks p tp used j s ts sp tsp)
         (KEPT : ∀ id, ref_function f id → kept used id)
         (SPINJ : j sp = some (tsp, 0))
         (REGINJ : regset_inject j rs trs)
         (SPPOS : 0 < sp) (TSPPOS : 0 < tsp)
         (BELOW : Plt sp bound)
         (TBELOW : Plt tsp tbound) :
      match_stacks p tp used j (.Stackframe res f (.Vptr sp Ptrofs.zero) pc rs :: s)
                     (.Stackframe res f (.Vptr tsp Ptrofs.zero) pc trs :: ts)
                     bound tbound

theorem match_stacks_preserves_globals :
    ∀ j s ts bound tbound,
    match_stacks p tp used j s ts bound tbound →
    meminj_preserves_globals p tp used j := by
  intro j s ts bound tbound h
  induction h with
  | match_stacks_nil hglob _ _ => exact hglob
  | match_stacks_cons hstack _ _ _ _ _ _ _ ih => exact ih

theorem match_stacks_incr :
    ∀ j j', inject_incr j j' →
    ∀ s ts bound tbound, match_stacks p tp used j s ts bound tbound →
    (∀ b1 b2 delta,
        j b1 = none → j' b1 = some (b2, delta) → Ple bound b1 ∧ Ple tbound b2) →
    match_stacks p tp used j' s ts bound tbound := by
  intro f f' hincr s ts bound tbound h hnew
  induction h with
  | match_stacks_nil hglob hsource htarget =>
      have sameSource : ∀ {b tb delta},
          b < (Globalenvs.Genv.globalenv p).genv_next → f' b = some (tb, delta) →
          f b = some (tb, delta) := by
        intro b tb delta hbelow hmap
        cases hold : f b with
        | some pair =>
            rcases pair with ⟨tb', delta'⟩
            exact (hincr b tb' delta' hold).symm.trans hmap
        | none =>
            obtain ⟨hb, _⟩ := hnew b tb delta hold hmap
            exact False.elim ((Nat.not_lt_of_ge hb)
              (Nat.lt_of_lt_of_le hbelow hsource))
      have sameTarget : ∀ {b tb delta},
          tb < (Globalenvs.Genv.globalenv tp).genv_next → f' b = some (tb, delta) →
          f b = some (tb, delta) := by
        intro b tb delta hbelow hmap
        cases hold : f b with
        | some pair =>
            rcases pair with ⟨tb', delta'⟩
            exact (hincr b tb' delta' hold).symm.trans hmap
        | none =>
            obtain ⟨_, hb⟩ := hnew b tb delta hold hmap
            exact False.elim ((Nat.not_lt_of_ge hb)
              (Nat.lt_of_lt_of_le hbelow htarget))
      apply match_stacks.match_stacks_nil
      · constructor
        · intro id b tb delta hmap hs
          exact hglob.symbols_inject_1 id b tb delta
            (sameSource ((Globalenvs.Genv.globalenv p).genv_symb_range id b hs) hmap) hs
        · intro id b hk hs
          obtain ⟨tb, ht, hm⟩ := hglob.symbols_inject_2 id b hk hs
          exact ⟨tb, ht, hincr b tb 0 hm⟩
        · intro id tb ht
          obtain ⟨b, hs, hm⟩ := hglob.symbols_inject_3 id tb ht
          exact ⟨b, hs, hincr b tb 0 hm⟩
        · intro b tb delta gd hmap hd
          exact hglob.defs_inject b tb delta gd
            (sameSource ((Globalenvs.Genv.globalenv p).genv_defs_range b _ hd) hmap) hd
        · intro b tb delta gd hmap hd
          exact hglob.defs_rev_inject b tb delta gd
            (sameTarget ((Globalenvs.Genv.globalenv tp).genv_defs_range tb gd hd) hmap) hd
      · exact hsource
      · exact htarget
  | match_stacks_cons hstack hkept hsp hregs hspos htspos hbelow htbelow ih =>
      apply match_stacks.match_stacks_cons
      · apply ih
        intro b tb delta hold hmap
        obtain ⟨hb, htb⟩ := hnew b tb delta hold hmap
        exact ⟨Nat.le_trans (Nat.le_of_lt hbelow) hb,
          Nat.le_trans (Nat.le_of_lt htbelow) htb⟩
      · exact hkept
      · exact hincr _ _ _ hsp
      · exact regset_inject_incr _ _ _ _ hregs hincr
      · exact hspos
      · exact htspos
      · exact hbelow
      · exact htbelow

theorem match_stacks_bound :
    ∀ j s ts bound tbound bound' tbound',
    match_stacks p tp used j s ts bound tbound →
    Ple bound bound' → Ple tbound tbound' →
    match_stacks p tp used j s ts bound' tbound' := by
  intro j s ts bound tbound bound' tbound' h hb htb
  cases h with
  | match_stacks_nil hglob hge htge =>
      exact .match_stacks_nil hglob (Nat.le_trans hge hb) (Nat.le_trans htge htb)
  | match_stacks_cons hstack hkept hsp hregs hspos htspos hbelow htbelow =>
      exact .match_stacks_cons hstack hkept hsp hregs hspos htspos
        (Nat.lt_of_lt_of_le hbelow hb) (Nat.lt_of_lt_of_le htbelow htb)

inductive match_states (p tp : program) (used : IS.t) : state → state → Prop where
  | match_states_regular {s f sp pc rs m ts tsp trs tm j}
         (STACKS : match_stacks p tp used j s ts sp tsp)
         (KEPT : ∀ id, ref_function f id → kept used id)
         (SPINJ : j sp = some (tsp, 0))
         (REGINJ : regset_inject j rs trs)
         (SPPOS : 0 < sp) (TSPPOS : 0 < tsp)
         (MEMINJ : Mem.inject j m tm) :
      match_states p tp used (.State s f (.Vptr sp Ptrofs.zero) pc rs m)
                   (.State ts f (.Vptr tsp Ptrofs.zero) pc trs tm)
  | match_states_call {s fd args m ts targs tm j}
         (STACKS : match_stacks p tp used j s ts (Mem.nextblock m) (Mem.nextblock tm))
         (KEPT : ∀ id, ref_fundef fd id → kept used id)
         (ARGINJ : Val.inject_list j args targs)
         (MEMINJ : Mem.inject j m tm) :
      match_states p tp used (.Callstate s fd args m)
                   (.Callstate ts fd targs tm)
  | match_states_return {s res m ts tres tm j}
         (STACKS : match_stacks p tp used j s ts (Mem.nextblock m) (Mem.nextblock tm))
         (RESINJ : Val.inject j res tres)
         (MEMINJ : Mem.inject j m tm) :
      match_states p tp used (.Returnstate s res m)
                   (.Returnstate ts tres tm)

include USED_VALID TRANSF hS in
theorem external_call_inject :
    ∀ ef vargs m1 t vres m2 f m1' vargs',
    meminj_preserves_globals p tp used f →
    external_call S ef ge vargs m1 t vres m2 →
    Mem.inject f m1 m1' →
    Val.inject_list f vargs vargs' →
    ∃ f', ∃ vres', ∃ m2',
      external_call S ef tge vargs' m1' t vres' m2'
      ∧ Val.inject f' vres vres'
      ∧ Mem.inject f' m2 m2'
      ∧ Mem.unchanged_on (loc_unmapped f) m1 m2
      ∧ Mem.unchanged_on (loc_out_of_reach f m1) m1' m2'
      ∧ inject_incr f f'
      ∧ inject_separated f f' m1 m1' := by
  intro ef vargs m1 t vres m2 f m1' vargs' hglob hcall hmem hargs
  exact Events.external_call_mem_inject_gen_props S hS ef ge tge vargs m1 t vres m2 f m1' vargs'
    (globals_symbols_inject USED_VALID TRANSF f hglob) hcall hmem hargs

include TRANSF in
theorem find_function_inject :
    ∀ j ros rs fd trs,
    meminj_preserves_globals p tp used j →
    find_function ge ros rs = some fd →
    (match ros with | .inl _ => regset_inject j rs trs | .inr id => kept used id) →
    find_function tge ros trs = some fd ∧ (∀ id, ref_fundef fd id → kept used id) := by
  intro j ros rs fd trs hglob hfind hros
  cases ros with
  | inl r =>
      simp only [RTL.find_function] at hfind ⊢
      have hinj : Val.inject j (rs.get r) (trs.get r) := hros r
      generalize rs.get r = v at hinj hfind
      generalize trs.get r = tv at hinj ⊢
      cases hinj with
      | inject_ptr b ofs tb tofs delta hmap hoff =>
          simp only [Globalenvs.Genv.find_funct] at hfind ⊢
          split at hfind <;> try contradiction
          rename_i hzero
          try simp only [beq_iff_eq] at hzero
          subst ofs
          rw [Globalenvs.Genv.find_funct_ptr_iff] at hfind
          obtain ⟨ht, hdelta, hkept⟩ := hglob.defs_inject b tb delta (.Gfun fd) hmap hfind
          subst delta
          have htofs : tofs = Ptrofs.zero := by
            simpa [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr] using hoff
          rw [htofs]
          simp only [if_true]
          exact ⟨(Globalenvs.Genv.find_funct_ptr_iff _ _ _).2 ht, by simpa [ref_def] using hkept⟩
      | _ => simp [Globalenvs.Genv.find_funct] at hfind
  | inr id =>
      simp only [RTL.find_function] at hfind ⊢
      cases hs : Globalenvs.Genv.find_symbol ge id with
      | none => simp [hs] at hfind
      | some b =>
          simp only [hs] at hfind
          obtain ⟨tb, ht, hm⟩ := hglob.symbols_inject_2 id b hros hs
          simp only [ht]
          rw [Globalenvs.Genv.find_funct_ptr_iff] at hfind ⊢
          obtain ⟨htd, _, hkept⟩ := hglob.defs_inject b tb 0 (.Gfun fd) hm hfind
          exact ⟨htd, by simpa [ref_def] using hkept⟩

include TRANSF in
theorem eval_builtin_arg_inject :
    ∀ rs sp m j rs' sp' m' a v,
    eval_builtin_arg (ge : Globalenvs.Senv.t) (fun r => rs#r) (.Vptr sp Ptrofs.zero) m a v →
    j sp = some (sp', 0) →
    meminj_preserves_globals p tp used j →
    regset_inject j rs rs' →
    Mem.inject j m m' →
    (∀ id, id ∈ AST.globals_of_builtin_arg a → kept used id) →
    ∃ v',
       eval_builtin_arg (tge : Globalenvs.Senv.t) (fun r => rs'#r) (.Vptr sp' Ptrofs.zero) m' a v'
    ∧ Val.inject j v v' := by
  intro rs sp m j rs' sp' m' a v H1
  induction H1 with
  | eval_BA x => intro _ _ RS _ _; exact ⟨_, .eval_BA x, RS x⟩
  | eval_BA_int n => intro _ _ _ _ _; exact ⟨_, .eval_BA_int n, .inject_int n⟩
  | eval_BA_long n => intro _ _ _ _ _; exact ⟨_, .eval_BA_long n, .inject_long n⟩
  | eval_BA_float n => intro _ _ _ _ _; exact ⟨_, .eval_BA_float n, .inject_float n⟩
  | eval_BA_single n => intro _ _ _ _ _; exact ⟨_, .eval_BA_single n, .inject_single n⟩
  | eval_BA_loadstack chunk ofs v H =>
      intro SP _ _ MI _
      obtain ⟨v', A, B⟩ := Mem.loadv_inject _ _ _ _ _ _ _ MI H
        (Val.offset_ptr_inject j _ _ ofs (.inject_ptr _ Ptrofs.zero _ Ptrofs.zero _ SP
          (by simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr])))
      exact ⟨v', .eval_BA_loadstack chunk ofs v' A, B⟩
  | eval_BA_addrstack ofs =>
      intro SP _ _ _ _
      exact ⟨_, .eval_BA_addrstack ofs,
        Val.offset_ptr_inject j _ _ ofs (.inject_ptr _ Ptrofs.zero _ Ptrofs.zero _ SP
          (by simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]))⟩
  | eval_BA_loadglobal chunk id ofs v H =>
      intro _ GL _ MI K
      have hk : kept used id := K id (by simp [AST.globals_of_builtin_arg])
      obtain ⟨v', A, B⟩ := Mem.loadv_inject _ _ _ _ _ _ _ MI H
        (symbol_address_inject j id ofs GL hk)
      exact ⟨v', .eval_BA_loadglobal chunk id ofs v' A, B⟩
  | eval_BA_addrglobal id ofs =>
      intro _ GL _ _ K
      have hk : kept used id := K id (by simp [AST.globals_of_builtin_arg])
      exact ⟨_, .eval_BA_addrglobal id ofs, symbol_address_inject j id ofs GL hk⟩
  | eval_BA_splitlong hi lo vhi vlo _ _ IH1 IH2 =>
      intro SP GL RS MI K
      obtain ⟨v1', A1, B1⟩ := IH1 SP GL RS MI (fun id hid => K id (by
        change id ∈ (AST.globals_of_builtin_arg hi) ++ (AST.globals_of_builtin_arg lo)
        exact List.mem_append_left _ hid))
      obtain ⟨v2', A2, B2⟩ := IH2 SP GL RS MI (fun id hid => K id (by
        change id ∈ (AST.globals_of_builtin_arg hi) ++ (AST.globals_of_builtin_arg lo)
        exact List.mem_append_right _ hid))
      exact ⟨_, .eval_BA_splitlong hi lo v1' v2' A1 A2, Val.longofwords_inject j _ _ _ _ B1 B2⟩
  | eval_BA_addptr a1 a2 v1 v2 _ _ IH1 IH2 =>
      intro SP GL RS MI K
      obtain ⟨v1', A1, B1⟩ := IH1 SP GL RS MI (fun id hid => K id (by
        change id ∈ (AST.globals_of_builtin_arg a1) ++ (AST.globals_of_builtin_arg a2)
        exact List.mem_append_left _ hid))
      obtain ⟨v2', A2, B2⟩ := IH2 SP GL RS MI (fun id hid => K id (by
        change id ∈ (AST.globals_of_builtin_arg a1) ++ (AST.globals_of_builtin_arg a2)
        exact List.mem_append_right _ hid))
      exact ⟨_, .eval_BA_addptr a1 a2 v1' v2' A1 A2,
        by simpa [Archi.ptr64] using Val.addl_inject j _ _ _ _ B1 B2⟩

include TRANSF in
theorem eval_builtin_args_inject :
    ∀ rs sp m j rs' sp' m' al vl,
    eval_builtin_args (ge : Globalenvs.Senv.t) (fun r => rs#r) (.Vptr sp Ptrofs.zero) m al vl →
    j sp = some (sp', 0) →
    meminj_preserves_globals p tp used j →
    regset_inject j rs rs' →
    Mem.inject j m m' →
    (∀ id, id ∈ AST.globals_of_builtin_args al → kept used id) →
    ∃ vl',
       eval_builtin_args (tge : Globalenvs.Senv.t) (fun r => rs'#r) (.Vptr sp' Ptrofs.zero) m' al vl'
    ∧ Val.inject_list j vl vl' := by
  intro rs sp m j rs' sp' m' al vl H1 H2 H3 H4 H5 H6
  unfold eval_builtin_args at H1 ⊢
  induction H1 with
  | list_forall2_nil => exact ⟨[], .list_forall2_nil, .inject_list_nil⟩
  | list_forall2_cons a al v vl H H0 IH =>
      obtain ⟨v1', A1, B1⟩ := eval_builtin_arg_inject TRANSF rs sp m j rs' sp' m' a v H H2 H3 H4 H5
        (fun id hid => H6 id (by
          change id ∈ (AST.globals_of_builtin_arg a) ++ AST.globals_of_builtin_args al
          exact List.mem_append_left _ hid))
      obtain ⟨vl', A2, B2⟩ := IH (fun id hid => H6 id (by
        change id ∈ (AST.globals_of_builtin_arg a) ++ AST.globals_of_builtin_args al
        exact List.mem_append_right _ hid))
      exact ⟨v1' :: vl', .list_forall2_cons _ _ _ _ A1 A2, .inject_list_cons B1 B2⟩

include USED_VALID TRANSF hS in
theorem step_simulation :
    ∀ S1 t S2, step S ge S1 t S2 →
    ∀ S1' (_MS : match_states p tp used S1 S1'),
    ∃ S2', step S tge S1' t S2' ∧ match_states p tp used S2 S2' := by
  intro S1 t S2 hstep S1' MS
  cases hstep with
  | exec_Inop s f sp pc rs m pc' H =>
      cases MS with
      | match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS MEMINJ =>
          exact ⟨_, .exec_Inop _ _ _ _ _ _ _ H,
            .match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS MEMINJ⟩
  | exec_Iop s f sp pc rs m op args res pc' v H H0 =>
      cases MS with
      | match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS MEMINJ =>
          rename_i ts tsp trs tm j
          obtain ⟨tv, B, C⟩ := Op.eval_operation_inj
            (fun _ _ _ _ hf hv => Mem.valid_pointer_inject_val _ _ _ _ _ _ _ MEMINJ hv
              (.inject_ptr _ _ _ _ _ hf rfl))
            (fun _ _ _ _ hf hv => Mem.weak_valid_pointer_inject_val _ _ _ _ _ _ _ MEMINJ hv
              (.inject_ptr _ _ _ _ _ hf rfl))
            (fun _ _ _ _ hf hv => Mem.weak_valid_pointer_inject_no_overflow _ _ _ _ _ _ _ MEMINJ hv hf)
            (fun _ _ _ _ _ _ _ _ hne h1 h2 hf1 hf2 =>
              Mem.different_pointers_inject _ _ _ _ _ _ _ _ _ _ _ MEMINJ hne h1 h2 hf1 hf2)
            (ge1 := ge) (ge2 := tge) op _ (rs##args) (Vptr tsp Ptrofs.zero) (trs##args) v
            (fun id ofs hid => symbol_address_inject j id ofs
              (match_stacks_preserves_globals _ _ _ _ _ STACKS)
              (KEPT id ⟨pc, .Iop op args res pc', H, by simpa [ref_instruction] using hid⟩))
            (.inject_ptr _ _ _ _ _ SPINJ (by simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]))
            (regs_inject _ _ _ REGINJ args) H0
          exact ⟨_, .exec_Iop _ _ _ _ _ _ _ _ _ _ _ H B,
            .match_states_regular STACKS KEPT SPINJ (set_reg_inject _ _ _ _ _ _ REGINJ C)
              SPPOS TSPPOS MEMINJ⟩
  | exec_Iload s f sp pc rs m chunk addr args dst pc' a v H H0 H1 =>
      cases MS with
      | match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS MEMINJ =>
          rename_i ts tsp trs tm j
          obtain ⟨ta, B, C⟩ := Op.eval_addressing_inj (ge1 := ge) (ge2 := tge) (f := j)
            addr _ (rs##args) (Vptr tsp Ptrofs.zero) (trs##args) a
            (fun id ofs hid => symbol_address_inject j id ofs
              (match_stacks_preserves_globals _ _ _ _ _ STACKS)
              (KEPT id ⟨pc, .Iload chunk addr args dst pc', H, by simpa [ref_instruction] using hid⟩))
            (.inject_ptr _ _ _ _ _ SPINJ (by simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]))
            (regs_inject _ _ _ REGINJ args) H0
          obtain ⟨tv, D, E⟩ := Mem.loadv_inject _ _ _ _ _ _ _ MEMINJ H1 C
          exact ⟨_, .exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _ H B D,
            .match_states_regular STACKS KEPT SPINJ (set_reg_inject _ _ _ _ _ _ REGINJ E)
              SPPOS TSPPOS MEMINJ⟩
  | exec_Istore s f sp pc rs m chunk addr args src pc' a m' H H0 H1 =>
      cases MS with
      | match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS MEMINJ =>
          rename_i ts tsp trs tm j
          obtain ⟨ta, B, C⟩ := Op.eval_addressing_inj (ge1 := ge) (ge2 := tge) (f := j)
            addr _ (rs##args) (Vptr tsp Ptrofs.zero) (trs##args) a
            (fun id ofs hid => symbol_address_inject j id ofs
              (match_stacks_preserves_globals _ _ _ _ _ STACKS)
              (KEPT id ⟨pc, .Istore chunk addr args src pc', H, by simpa [ref_instruction] using hid⟩))
            (.inject_ptr _ _ _ _ _ SPINJ (by simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]))
            (regs_inject _ _ _ REGINJ args) H0
          obtain ⟨tm', D, E⟩ := Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ MEMINJ H1 C (REGINJ src)
          exact ⟨_, .exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _ H B D,
            .match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS E⟩
  | exec_Icall s f sp pc rs m sig ros args res pc' fd H H0 H1 =>
      cases MS with
      | match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS MEMINJ =>
          rename_i sp0 ts tsp trs tm j
          obtain ⟨A, B⟩ := find_function_inject TRANSF j ros rs fd trs
            (match_stacks_preserves_globals _ _ _ _ _ STACKS) H0 (by
              cases ros with
              | inl r => exact REGINJ
              | inr id =>
                  exact KEPT id ⟨pc, .Icall sig (.inr id) args res pc', H, by simp [ref_instruction]⟩)
          exact ⟨_, .exec_Icall _ _ _ _ _ _ _ _ _ _ _ _ H A H1,
            .match_states_call
              (.match_stacks_cons STACKS KEPT SPINJ REGINJ SPPOS TSPPOS
                (Mem.valid_block_inject_1 _ _ _ _ _ _ SPINJ MEMINJ)
                (Mem.valid_block_inject_2 _ _ _ _ _ _ SPINJ MEMINJ))
              B (regs_inject _ _ _ REGINJ args) MEMINJ⟩
  | exec_Itailcall s f stk pc rs m sig ros args fd m' H H0 H1 H2 =>
      cases MS with
      | match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS MEMINJ =>
          rename_i ts tsp trs tm j
          obtain ⟨A, B⟩ := find_function_inject TRANSF j ros rs fd trs
            (match_stacks_preserves_globals _ _ _ _ _ STACKS) H0 (by
              cases ros with
              | inl r => exact REGINJ
              | inr id =>
                  exact KEPT id ⟨pc, .Itailcall sig (.inr id) args, H, by simp [ref_instruction]⟩)
          obtain ⟨tm', C, D⟩ := Mem.free_parallel_inject _ _ _ _ _ _ _ _ _ MEMINJ H2 SPINJ
          rw [_root_.Int.add_zero, _root_.Int.add_zero] at C
          refine ⟨_, .exec_Itailcall _ _ _ _ _ _ _ _ _ _ _ H A H1 C,
            .match_states_call ?_ B (regs_inject _ _ _ REGINJ args) D⟩
          apply match_stacks_bound _ _ _ _ _ _ _ STACKS
          · apply Plt_Ple
            rw [Mem.nextblock_free H2]
            exact Mem.valid_block_inject_1 _ _ _ _ _ _ SPINJ MEMINJ
          · apply Plt_Ple
            rw [Mem.nextblock_free C]
            exact Mem.valid_block_inject_2 _ _ _ _ _ _ SPINJ MEMINJ
  | exec_Ibuiltin s f sp pc rs m ef args res pc' vargs t vres m' H H0 H1 =>
      cases MS with
      | match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS MEMINJ =>
          rename_i sp0 ts tsp trs tm j
          obtain ⟨vargs', P, Q⟩ := eval_builtin_args_inject TRANSF rs sp0 m j trs tsp tm args vargs H0
            SPINJ (match_stacks_preserves_globals _ _ _ _ _ STACKS) REGINJ MEMINJ
            (fun id hid => KEPT id ⟨pc, .Ibuiltin ef args res pc', H, by simpa [ref_instruction] using hid⟩)
          obtain ⟨j', tv, tm', A, B, C, _, _, F, G⟩ := external_call_inject USED_VALID TRANSF S hS
            ef vargs m t vres m' j tm vargs' (match_stacks_preserves_globals _ _ _ _ _ STACKS) H1 MEMINJ Q
          refine ⟨_, .exec_Ibuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ H P A,
            .match_states_regular (j := j') ?_ KEPT (F _ _ _ SPINJ)
              (set_res_inject _ _ _ _ _ _ (regset_inject_incr _ _ _ _ REGINJ F) B) SPPOS TSPPOS C⟩
          apply match_stacks_incr _ _ F _ _ _ _ STACKS
          intro b1 b2 delta hnone hsome
          obtain ⟨U, V⟩ := G _ _ _ hnone hsome
          have h1 := Mem.valid_block_inject_1 _ _ _ _ _ _ SPINJ MEMINJ
          have h2 := Mem.valid_block_inject_2 _ _ _ _ _ _ SPINJ MEMINJ
          unfold Mem.valid_block at *
          exact ⟨Nat.le_trans (Nat.le_of_lt h1) (Nat.not_lt.mp U),
            Nat.le_trans (Nat.le_of_lt h2) (Nat.not_lt.mp V)⟩
  | exec_Icond s f sp pc rs m cond args ifso ifnot b pc' H H0 H1 =>
      cases MS with
      | match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS MEMINJ =>
          rename_i ts tsp trs tm j
          have C := Op.eval_condition_inject cond _ _ b m tm (regs_inject _ _ _ REGINJ args) MEMINJ H0
          exact ⟨_, .exec_Icond _ _ _ _ _ _ _ _ _ _ _ _ H C H1,
            .match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS MEMINJ⟩
  | exec_Ijumptable s f sp pc rs m arg tbl n pc' H H0 H1 =>
      cases MS with
      | match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS MEMINJ =>
          rename_i ts tsp trs tm j
          have INJ := REGINJ arg
          rw [H0] at INJ
          have htrs : trs.get arg = .Vint n := by
            generalize trs.get arg = tv at INJ
            cases INJ; rfl
          exact ⟨_, .exec_Ijumptable _ _ _ _ _ _ _ _ _ _ H htrs H1,
            .match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS MEMINJ⟩
  | exec_Ireturn s f stk pc rs m or m' H H0 =>
      cases MS with
      | match_states_regular STACKS KEPT SPINJ REGINJ SPPOS TSPPOS MEMINJ =>
          rename_i ts tsp trs tm j
          obtain ⟨tm', C, D⟩ := Mem.free_parallel_inject _ _ _ _ _ _ _ _ _ MEMINJ H0 SPINJ
          rw [_root_.Int.add_zero, _root_.Int.add_zero] at C
          refine ⟨_, .exec_Ireturn _ _ _ _ _ _ _ _ H C, .match_states_return ?_ ?_ D⟩
          · apply match_stacks_bound _ _ _ _ _ _ _ STACKS
            · apply Plt_Ple
              rw [Mem.nextblock_free H0]
              exact Mem.valid_block_inject_1 _ _ _ _ _ _ SPINJ MEMINJ
            · apply Plt_Ple
              rw [Mem.nextblock_free C]
              exact Mem.valid_block_inject_2 _ _ _ _ _ _ SPINJ MEMINJ
          · cases or with
            | none => exact .val_inject_undef _
            | some r => exact REGINJ r
  | exec_function_internal s f args m m' stk H H0 =>
      cases MS with
      | match_states_call STACKS KEPT ARGINJ MEMINJ =>
          rename_i ts targs tm j
          obtain ⟨j', tm', tstk, C, D, E, F, G⟩ :=
            Mem.alloc_parallel_inject _ _ _ _ _ _ _ _ _ MEMINJ H0 (Int.le_refl _) (Int.le_refl _)
          have STK : stk = Mem.nextblock m := Mem.alloc_result H0
          have TSTK : tstk = Mem.nextblock tm := Mem.alloc_result C
          have STACKS' : match_stacks p tp used j' s ts stk tstk := by
            rw [STK, TSTK]
            apply match_stacks_incr _ _ E _ _ _ _ STACKS
            intro b1 b2 delta hnone hsome
            by_cases e : b1 = stk
            · subst b1
              rw [F] at hsome
              cases hsome
              rw [STK, TSTK]
              exact ⟨Ple_refl _, Ple_refl _⟩
            · rw [G b1 e] at hsome
              rw [hsome] at hnone
              cases hnone
          refine ⟨_, .exec_function_internal _ _ _ _ _ _
              (Val.has_argtype_list_inject j _ _ _ H ARGINJ) C,
            .match_states_regular (j := j') STACKS' KEPT F
              (init_regs_inject _ _ _ (val_inject_list_incr _ _ _ _ E ARGINJ) _) ?_ ?_ D⟩
          · rw [STK]; exact m.nextblock_pos
          · rw [TSTK]; exact tm.nextblock_pos
  | exec_function_external s ef args res t m m' H =>
      cases MS with
      | match_states_call STACKS KEPT ARGINJ MEMINJ =>
          rename_i ts targs tm j
          obtain ⟨j', tres, tm', A, B, C, _, _, F, G⟩ := external_call_inject USED_VALID TRANSF S hS
            ef args m t res m' j tm targs (match_stacks_preserves_globals _ _ _ _ _ STACKS) H MEMINJ ARGINJ
          refine ⟨_, .exec_function_external _ _ _ _ _ _ _ A,
            .match_states_return (j := j') ?_ B C⟩
          apply match_stacks_bound _ _ _ (Mem.nextblock m) (Mem.nextblock tm)
          · apply match_stacks_incr _ _ F _ _ _ _ STACKS
            intro b1 b2 delta hnone hsome
            obtain ⟨P, Q⟩ := G _ _ _ hnone hsome
            unfold Mem.valid_block at P Q
            exact ⟨Nat.not_lt.mp P, Nat.not_lt.mp Q⟩
          · exact Events.external_call_nextblock_props S hS _ _ _ _ _ _ _ H
          · exact Events.external_call_nextblock_props S hS _ _ _ _ _ _ _ A
  | exec_return res f sp pc rs s vres m =>
      cases MS with
      | match_states_return STACKS RESINJ MEMINJ =>
          cases STACKS with
          | match_stacks_cons STACKS KEPT SPINJ REGINJ SPPOS TSPPOS _ _ =>
              exact ⟨_, .exec_return _ _ _ _ _ _ _ _,
                .match_states_regular STACKS KEPT SPINJ (set_reg_inject _ _ _ _ _ _ REGINJ RESINJ)
                  SPPOS TSPPOS MEMINJ⟩

include USED_VALID TRANSF in
theorem init_meminj_invert_strong :
    ∀ b b' delta,
    init_meminj p tp b = some (b', delta) →
    delta = 0 ∧
    ∃ id gd,
       Globalenvs.Genv.find_symbol ge id = some b
    ∧ Globalenvs.Genv.find_symbol tge id = some b'
    ∧ Globalenvs.Genv.find_def ge b = some gd
    ∧ Globalenvs.Genv.find_def tge b' = some gd
    ∧ (∀ i, ref_def gd i → kept used i) := by
  intro b b' delta h
  have hglob := init_meminj_preserves_globals USED_VALID TRANSF
  obtain ⟨rfl, id, hs, ht⟩ := init_meminj_invert b b' delta h
  obtain ⟨gd, htd⟩ := globalenvSymbolHasDef tp ht
  obtain ⟨hd, _⟩ := hglob.defs_rev_inject b b' 0 gd h htd
  obtain ⟨_, _, hkept⟩ := hglob.defs_inject b b' 0 gd h hd
  exact ⟨rfl, id, gd, hs, ht, hd, htd, hkept⟩

/-! Relating initial memory states -/

section INIT_MEM

variable (m tm : Mem.mem)
variable (IM : Globalenvs.Genv.init_mem p = some m)
variable (TIM : Globalenvs.Genv.init_mem tp = some tm)

include USED_VALID TRANSF in
theorem bytes_of_init_inject :
    ∀ il,
    (∀ id, ref_init il id → kept used id) →
    list_forall2 (Memdata.memval_inject (init_meminj p tp))
      (Globalenvs.Genv.bytes_of_init_data_list ge il)
      (Globalenvs.Genv.bytes_of_init_data_list tge il) := by
  intro il
  induction il with
  | nil => intro _; exact .list_forall2_nil
  | cons i1 il IHil =>
      intro H
      simp only [Globalenvs.Genv.bytes_of_init_data_list]
      apply list_forall2_app
      · cases i1 with
        | Init_space z =>
            simp only [Globalenvs.Genv.bytes_of_init_data]
            induction z.toNat with
            | zero => exact .list_forall2_nil
            | succ n ih => exact .list_forall2_cons _ _ _ _ (.memval_inject_byte _) ih
        | Init_addrof i i0 =>
            simp only [Globalenvs.Genv.bytes_of_init_data]
            cases FS : Globalenvs.Genv.find_symbol ge i with
            | some b =>
                have hk : kept used i := H i ⟨i0, by simp⟩
                obtain ⟨b', A, B⟩ :=
                  (init_meminj_preserves_globals USED_VALID TRANSF).symbols_inject_2 i b hk FS
                rw [A]
                apply Memdata.inj_value_inject
                exact .inject_ptr _ _ _ _ _ B
                  (by simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr])
            | none =>
                cases FS' : Globalenvs.Genv.find_symbol tge i with
                | some b' =>
                    obtain ⟨b, A, _⟩ :=
                      (init_meminj_preserves_globals USED_VALID TRANSF).symbols_inject_3 i b' FS'
                    rw [FS] at A; cases A
                | none => exact Memdata.repeat_Undef_inject_self _ _
        | _ => exact Memdata.inj_bytes_inject _ _
      · exact IHil (fun id ⟨ofs, hin⟩ => H id ⟨ofs, List.mem_cons_of_mem _ hin⟩)

theorem Mem_getN_forall2 :
    ∀ (P : Memdata.memval → Memdata.memval → Prop) c1 c2 i n p,
    list_forall2 P (Mem.getN n p c1) (Mem.getN n p c2) →
    p ≤ i → i < p + (n : Int) →
    P (ZMap.get i c1) (ZMap.get i c2) := by
  intro P c1 c2 i n
  induction n with
  | zero => intro p _ h1 h2; omega
  | succ n IH =>
      intro p H h1 h2
      simp only [Mem.getN] at H
      cases H with
      | list_forall2_cons _ _ _ _ hhd htl =>
          by_cases hi : i = p
          · subst i; exact hhd
          · exact IH (p + 1) htl (by omega) (by omega)

include USED_VALID TRANSF IM TIM in
theorem init_mem_inj_1 :
    Mem.mem_inj (init_meminj p tp) m tm := by
  constructor
  · intro b1 b2 delta ofs k pe H H0
    obtain ⟨A, id, gd, B, C, D, E, F⟩ := init_meminj_invert_strong USED_VALID TRANSF b1 b2 delta H
    have I1 := Globalenvs.Genv.init_mem_characterization_gen p m IM b1 gd D
    have I2 := Globalenvs.Genv.init_mem_characterization_gen tp tm TIM b2 gd E
    subst A
    rw [_root_.Int.add_zero]
    cases gd with
    | Gfun f =>
        obtain ⟨P2, _⟩ := I2
        obtain ⟨_, Q1⟩ := I1
        obtain ⟨rfl, rfl⟩ := Q1 _ _ _ H0
        exact Mem.perm_cur _ _ _ _ _ P2
    | Gvar v =>
        obtain ⟨P2, _, _, _⟩ := I2
        obtain ⟨_, Q1, _, _⟩ := I1
        obtain ⟨h1, h2⟩ := Q1 _ _ _ H0
        exact Mem.perm_cur _ _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ (P2 ofs h1) h2)
  · intro b1 b2 delta chunk ofs pe H _
    obtain ⟨A, _⟩ := init_meminj_invert b1 b2 delta H
    subst A
    exact Int.dvd_zero _
  · intro b1 ofs b2 delta H H0
    obtain ⟨A, id, gd, B, C, D, E, F⟩ := init_meminj_invert_strong USED_VALID TRANSF b1 b2 delta H
    have I1 := Globalenvs.Genv.init_mem_characterization_gen p m IM b1 gd D
    have I2 := Globalenvs.Genv.init_mem_characterization_gen tp tm TIM b2 gd E
    subst A
    cases gd with
    | Gfun f =>
        obtain ⟨_, Q1⟩ := I1
        obtain ⟨_, h⟩ := Q1 _ _ _ H0
        cases h
    | Gvar v =>
        obtain ⟨_, _, _, S2⟩ := I2
        obtain ⟨_, Q1, _, S1⟩ := I1
        obtain ⟨h1, h2⟩ := Q1 _ _ _ H0
        have NO : v.gvar_volatile = false := by
          unfold Globalenvs.Genv.perm_globvar at h2
          cases hv : v.gvar_volatile
          · rfl
          · rw [hv] at h2; cases h2
        have E1 := S1 NO
        have E2 := S2 NO
        unfold Mem.loadbytes at E1 E2
        split at E1
        case isFalse => cases E1
        split at E2
        case isFalse => cases E2
        rw [_root_.Int.add_zero]
        apply Mem_getN_forall2 _ _ _ ofs (AST.init_data_list_size v.gvar_init).toNat 0
        · rw [Option.some.inj E1, Option.some.inj E2]
          exact bytes_of_init_inject USED_VALID TRANSF _ F
        · omega
        · have := AST.init_data_list_size_pos v.gvar_init
          omega

include USED_VALID TRANSF IM TIM in
theorem init_mem_inj_2 :
    Mem.inject (init_meminj p tp) m tm := by
  constructor
  · exact init_mem_inj_1 USED_VALID TRANSF m tm IM TIM
  · intro b H
    cases INJ : init_meminj p tp b with
    | none => rfl
    | some bd =>
        obtain ⟨b', delta⟩ := bd
        exfalso; apply H
        obtain ⟨_, id, B, _⟩ := init_meminj_invert b b' delta INJ
        exact Globalenvs.Genv.find_symbol_not_fresh p id b m IM B
  · intro b b' delta H
    obtain ⟨_, id, _, C⟩ := init_meminj_invert b b' delta H
    exact Globalenvs.Genv.find_symbol_not_fresh tp id b' tm TIM C
  · intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 H H0 H1 _ _
    obtain ⟨_, id1, B1, C1⟩ := init_meminj_invert _ _ _ H0
    obtain ⟨_, id2, B2, C2⟩ := init_meminj_invert _ _ _ H1
    by_cases e : id1 = id2
    · subst e; rw [B1] at B2; cases B2; exact absurd rfl H
    · left; exact Globalenvs.Genv.global_addresses_distinct _ _ _ _ _ e C1 C2
  · intro b b' delta ofs H _
    obtain ⟨A, _⟩ := init_meminj_invert b b' delta H
    subst A
    have := Ptrofs.unsigned_range_2 ofs
    omega
  · intro b1 ofs b2 delta k pe H H0
    obtain ⟨A, id, gd, B, C, D, E, F⟩ := init_meminj_invert_strong USED_VALID TRANSF b1 b2 delta H
    have I1 := Globalenvs.Genv.init_mem_characterization_gen p m IM b1 gd D
    have I2 := Globalenvs.Genv.init_mem_characterization_gen tp tm TIM b2 gd E
    subst A
    rw [_root_.Int.add_zero] at H0
    cases gd with
    | Gfun f =>
        obtain ⟨_, Q2⟩ := I2
        obtain ⟨P1, _⟩ := I1
        obtain ⟨rfl, rfl⟩ := Q2 _ _ _ H0
        exact .inl (Mem.perm_cur _ _ _ _ _ P1)
    | Gvar v =>
        obtain ⟨_, Q2, _, _⟩ := I2
        obtain ⟨P1, _, _, _⟩ := I1
        obtain ⟨h1, h2⟩ := Q2 _ _ _ H0
        exact .inl (Mem.perm_cur _ _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ (P1 ofs h1) h2))

end INIT_MEM

include USED_VALID TRANSF in
theorem init_mem_exists :
    ∀ m, Globalenvs.Genv.init_mem p = some m →
    ∃ tm, Globalenvs.Genv.init_mem tp = some tm := by
  intro m H
  apply Globalenvs.Genv.init_mem_exists
  intro id v hin
  have P : ((AST.prog_defmap tp) ! id) = some (AST.globdef.Gvar v) :=
    AST.prog_defmap_norepet tp id _
      (TRANSF.match_prog_positive id (List.mem_map_of_mem (f := Prod.fst) hin))
      TRANSF.match_prog_unique hin
  rw [TRANSF.match_prog_def id] at P
  cases U : IS.mem id used with
  | false => rw [U] at P; cases P
  | true =>
      rw [U, if_pos rfl] at P
      obtain ⟨AL, FV⟩ := Globalenvs.Genv.init_mem_inversion p m id v H (AST.in_prog_defmap p id _ P)
      refine ⟨AL, ?_⟩
      intro i o hio
      obtain ⟨b, FS⟩ := FV i o hio
      have hk : kept used id := by
        cases hg : used ! id with
        | none => simp [IS.mem, hg] at U
        | some u => exact .inr hg
      exact transform_find_symbol_1 TRANSF i b FS
        (kept_closed USED_VALID id (.Gvar v) i hk P ⟨o, hio⟩)

include USED_VALID TRANSF in
theorem init_mem_inject :
    ∀ m,
    Globalenvs.Genv.init_mem p = some m →
    ∃ f tm, Globalenvs.Genv.init_mem tp = some tm ∧ Mem.inject f m tm ∧ meminj_preserves_globals p tp used f := by
  intro m H
  obtain ⟨tm, INIT⟩ := init_mem_exists USED_VALID TRANSF m H
  exact ⟨init_meminj p tp, tm, INIT, init_mem_inj_2 USED_VALID TRANSF m tm H INIT,
    init_meminj_preserves_globals USED_VALID TRANSF⟩

include USED_VALID TRANSF in
theorem transf_initial_states :
    ∀ S1, initial_state p S1 → ∃ S2, initial_state tp S2 ∧ match_states p tp used S1 S2 := by
  intro S1 H
  cases H with
  | initial_state_intro b f m H H1 H2 H3 =>
      obtain ⟨j, tm, A, B, C⟩ := init_mem_inject USED_VALID TRANSF m H
      obtain ⟨tb, P, Q⟩ := C.symbols_inject_2 _ _ (kept_main USED_VALID) H1
      rw [Globalenvs.Genv.find_funct_ptr_iff] at H2
      obtain ⟨R, _, T⟩ := C.defs_inject _ _ _ _ Q H2
      rw [← Globalenvs.Genv.find_funct_ptr_iff] at R
      refine ⟨.Callstate [] f [] tm, ?_, ?_⟩
      · exact .initial_state_intro tb f tm A (by rw [TRANSF.match_prog_main]; exact P) R H3
      · refine .match_states_call ?_ T .inject_list_nil B
        refine .match_stacks_nil C ?_ ?_
        · rw [← Globalenvs.Genv.init_mem_genv_next p m H]; exact Ple_refl _
        · rw [← Globalenvs.Genv.init_mem_genv_next tp tm A]; exact Ple_refl _

theorem transf_final_states :
    ∀ S1 S2 r,
    match_states p tp used S1 S2 → final_state S1 r → final_state S2 r := by
  intro S1 S2 r H H0
  cases H0 with
  | final_state_intro r m =>
      cases H with
      | match_states_return STACKS RESINJ _ =>
          cases STACKS
          cases RESINJ
          exact .final_state_intro r _

include USED_VALID TRANSF hS in
theorem transf_program_correct_1 :
    Smallstep.forward_simulation (RTL.semantics S p) (RTL.semantics S tp) := by
  apply Smallstep.forward_simulation_step _ _
    (globals_symbols_inject USED_VALID TRANSF _
      (init_meminj_preserves_globals USED_VALID TRANSF)).1
    (match_states p tp used)
  · exact transf_initial_states USED_VALID TRANSF
  · exact transf_final_states
  · exact step_simulation USED_VALID TRANSF S hS

end SOUNDNESS

-- Lean: `S`, `hS` as in section `SOUNDNESS`.
theorem transf_program_correct (S : ExtSpec) (hS : S.Properties) :
    ∀ p tp, match_prog p tp → Smallstep.forward_simulation (RTL.semantics S p) (RTL.semantics S tp) := by
  intro p tp ⟨used, A, B⟩
  exact transf_program_correct_1 A B S hS

/-! # Commutation with linking -/

theorem link_def_either :
    ∀ (gd1 gd2 gd : AST.globdef fundef Unit),
    link_def gd1 gd2 = some gd → gd = gd1 ∨ gd = gd2 := by
  intro gd1 gd2 gd H
  -- Rocq: Local Transparent Linker_def Linker_fundef Linker_varinit Linker_vardef Linker_unit.
  cases gd1 with
  | Gfun f1 =>
    cases gd2 with
    | Gvar _ => cases H
    | Gfun f2 =>
      -- Two fundefs
      simp only [link_def] at H
      cases L : link f1 f2 with
      | none => rw [L] at H; cases H
      | some f =>
        rw [L] at H; cases H
        change link_fundef f1 f2 = some f at L
        cases f1 with
        | Internal g1 =>
          cases f2 with
          | Internal _ => cases L
          | External ef2 =>
            cases ef2 <;> simp [link_fundef] at L
            exact .inl (by rw [L])
        | External ef1 =>
          cases f2 with
          | Internal g2 =>
            cases ef1 <;> simp [link_fundef] at L
            exact .inr (by rw [L])
          | External ef2 =>
            simp only [link_fundef] at L
            split at L
            · cases L; exact .inl rfl
            · cases L
  | Gvar v1 =>
    cases gd2 with
    | Gfun _ => cases H
    | Gvar v2 =>
      -- Two vardefs
      simp only [link_def] at H
      cases L : link v1 v2 with
      | none => rw [L] at H; cases H
      | some v =>
        rw [L] at H; cases H
        change link_vardef v1 v2 = some v at L
        obtain ⟨info1, init1, ro1, vo1⟩ := v1
        obtain ⟨info2, init2, ro2, vo2⟩ := v2
        simp only [link_vardef] at L
        cases LF : link info1 info2 with
        | none => rw [LF] at L; cases L
        | some info =>
          rw [LF] at L
          cases LI : link init1 init2 with
          | none => rw [LI] at L; cases L
          | some init =>
            rw [LI] at L
            simp only at L
            split at L
            · rename_i hc
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨rfl, rfl⟩ := hc
              cases L
              have EITHER : init = init1 ∨ init = init2 := by
                change link_varinit init1 init2 = some init at LI
                unfold link_varinit at LI
                split at LI
                · cases LI; exact .inr rfl
                · cases LI; exact .inl rfl
                · split at LI
                  · cases LI; exact .inr rfl
                  · cases LI
                · split at LI
                  · cases LI; exact .inl rfl
                  · cases LI
                · cases LI
              cases info; cases info1; cases info2
              rcases EITHER with rfl | rfl
              · exact .inl rfl
              · exact .inr rfl
            · cases L

-- Lean: a positive identifier of `prog_defs_names` is in `prog_defmap` (Rocq: `prog_defmap_dom`).
private theorem defmap_dom {p : program} {id : AST.ident} (hpos : 0 < id)
    (h : id ∈ (AST.prog_defs_names p)) : ∃ gd, ((AST.prog_defmap p) ! id) = some gd := by
  unfold AST.prog_defmap
  unfold AST.prog_defs_names at h
  have key : ∀ (defs : List (AST.ident × AST.globdef fundef Unit)) (acc : PTree (AST.globdef fundef Unit)),
      (id ∈ defs.map Prod.fst ∨ ∃ gd, (acc ! id) = some gd) →
      ∃ gd, ((defs.foldl (fun m (x : AST.ident × AST.globdef fundef Unit) => m.set x.1 x.2) acc) ! id)
        = some gd := by
    intro defs
    induction defs with
    | nil => intro acc h; simpa using h
    | cons entry defs ih =>
        intro acc h
        apply ih
        by_cases heq : id = entry.1
        · right
          exact ⟨entry.2, by rw [heq]; exact PTree.gss _ (heq ▸ hpos) _ _⟩
        · rcases h with h | ⟨gd, hgd⟩
          · simp only [List.map_cons, List.mem_cons] at h
            rcases h with h | h
            · exact absurd h heq
            · exact .inl h
          · exact .inr ⟨gd, by rw [PTree.gso _ _ _ _ heq]; exact hgd⟩
  exact key p.prog_defs PTree.empty (.inl h)

theorem used_not_defined :
    ∀ p used id,
    valid_used_set p used →
    ((AST.prog_defmap p) ! id) = none →
    IS.mem id used = false ∨ id = p.prog_main := by
  intro p used id H H0
  cases hm : IS.mem id used with
  | false => exact .inl rfl
  | true =>
      right
      have hin : (used ! id) = some () := by
        simp only [IS.mem] at hm
        cases h : used ! id with
        | none => simp [h] at hm
        | some u => cases u; rfl
      have hpos : 0 < id := Nat.pos_of_ne_zero (by
        intro h0; subst h0; rw [ptree_get_zero] at hin; contradiction)
      rcases H.used_defined id (.inr hin) with h | h | h
      · exact absurd h (Nat.pos_iff_ne_zero.1 hpos)
      · obtain ⟨gd, hgd⟩ := defmap_dom hpos h
        rw [H0] at hgd
        contradiction
      · exact h

-- Lean: positivity premise (P3): the identifier `0` belongs to every set (`IS.In`).
theorem used_not_defined_2 :
    ∀ p used id,
    0 < id →
    valid_used_set p used →
    id ≠ p.prog_main →
    ((AST.prog_defmap p) ! id) = none →
    ¬ IS.In id used := by
  intro p used id hpos H H0 H1 hin
  rcases H.used_defined id hin with h | h | h
  · exact absurd h (Nat.pos_iff_ne_zero.1 hpos)
  · obtain ⟨gd, hgd⟩ := defmap_dom hpos h
    rw [H1] at hgd
    contradiction
  · exact H0 h

-- Lean: an identifier with a definition is positive (`PTree.get 0` is `none`).
private theorem pos_of_get {A : Type} {m : PTree A} {id : AST.ident} {v : A}
    (h : (m ! id) = some v) : 0 < id :=
  Nat.pos_of_ne_zero (fun h0 => by subst h0; rw [ptree_get_zero] at h; cases h)

-- Lean: `IS.In` of a positive identifier is `IS.mem` (the identifier `0` is in every set).
private theorem mem_of_In {id : AST.ident} {u : IS.t} (hpos : 0 < id) (h : IS.In id u) :
    IS.mem id u = true := by
  rcases h with h | h
  · exact absurd h (Nat.pos_iff_ne_zero.1 hpos)
  · simp [IS.mem, h]

-- Lean: the keys of `PTree.elements` are positive (`match_prog_positive`).
private theorem elements_names_pos {A : Type} (m : PTree A) :
    ∀ id, id ∈ (PTree.elements m).map Prod.fst → 0 < id := by
  intro id h
  obtain ⟨⟨k, v⟩, hin, rfl⟩ := List.mem_map.1 h
  exact pos_of_get (PTree.elements_complete m k v hin)

theorem link_valid_used_set :
    ∀ p1 p2 p used1 used2,
    link p1 p2 = some p →
    valid_used_set p1 used1 →
    valid_used_set p2 used2 →
    valid_used_set p (IS.union used1 used2) := by
  intro p1 p2 p used1 used2 L V1 V2
  obtain ⟨X, Y, Z⟩ := link_prog_inv p1 p2 p L
  subst Z
  constructor
  · intro id gd id' H H0 H1
    rw [IS.union_iff] at H ⊢
    change ((AST.prog_defmap _) ! id) = some gd at H0
    rw [prog_defmap_elements, PTree.gcombine _ rfl] at H0
    cases GD1 : ((AST.prog_defmap p1) ! id) with
    | some gd1 =>
      cases GD2 : ((AST.prog_defmap p2) ! id) with
      | some gd2 =>
        -- common definition
        rw [GD1, GD2] at H0
        obtain ⟨PUB1, PUB2, _⟩ := Y id gd1 gd2 GD1 GD2
        rcases link_def_either gd1 gd2 gd H0 with rfl | rfl
        · exact .inl (V1.used_closed id gd id' (V1.used_public id PUB1) GD1 H1)
        · exact .inr (V2.used_closed id gd id' (V2.used_public id PUB2) GD2 H1)
      | none =>
        -- left definition
        rw [GD1, GD2] at H0
        simp only [link_prog_merge] at H0
        cases H0
        by_cases hin : IS.In id used1
        · exact .inl (V1.used_closed id gd id' hin GD1 H1)
        · have hin2 : IS.In id used2 := H.resolve_left hin
          rcases V2.used_defined id hin2 with A | A | A
          · exact absurd (.inl A) hin
          · obtain ⟨g, E⟩ := defmap_dom (pos_of_get GD1) A
            rw [GD2] at E; cases E
          · exact absurd (by rw [A, ← X]; exact V1.used_main) hin
    | none =>
      cases GD2 : ((AST.prog_defmap p2) ! id) with
      | some gd2 =>
        -- right definition
        rw [GD1, GD2] at H0
        simp only [link_prog_merge] at H0
        cases H0
        by_cases hin : IS.In id used2
        · exact .inr (V2.used_closed id gd id' hin GD2 H1)
        · have hin1 : IS.In id used1 := H.resolve_right hin
          rcases V1.used_defined id hin1 with A | A | A
          · exact absurd (.inl A) hin
          · obtain ⟨g, E⟩ := defmap_dom (pos_of_get GD2) A
            rw [GD1] at E; cases E
          · exact absurd (by rw [A, X]; exact V2.used_main) hin
      | none =>
        -- no definition
        rw [GD1, GD2] at H0
        cases H0
  · exact (IS.union_iff _ _ _).2 (.inl V1.used_main)
  · intro id H
    rw [IS.union_iff]
    rcases List.mem_append.1 H with A | A
    · exact .inl (V1.used_public id A)
    · exact .inr (V2.used_public id A)
  · intro id H
    rw [IS.union_iff] at H
    by_cases hmain : id = p1.prog_main
    · exact .inr (.inr hmain)
    by_cases h0 : id = 0
    · exact .inl h0
    have hpos : 0 < id := Nat.pos_of_ne_zero h0
    have E : ∃ g, link_prog_merge ((AST.prog_defmap p1) ! id) ((AST.prog_defmap p2) ! id) = some g := by
      cases GD1 : ((AST.prog_defmap p1) ! id) with
      | some gd1 =>
        cases GD2 : ((AST.prog_defmap p2) ! id) with
        | some gd2 =>
          obtain ⟨_, _, gd, hgd⟩ := Y id gd1 gd2 GD1 GD2
          exact ⟨gd, hgd⟩
        | none => exact ⟨gd1, rfl⟩
      | none =>
        cases GD2 : ((AST.prog_defmap p2) ! id) with
        | some gd2 => exact ⟨gd2, rfl⟩
        | none =>
          have A1 := used_not_defined_2 p1 used1 id hpos V1 hmain GD1
          have A2 := used_not_defined_2 p2 used2 id hpos V2 (by rw [← X]; exact hmain) GD2
          exact (H.elim A1 A2).elim
    obtain ⟨g, LD⟩ := E
    refine .inr (.inl ?_)
    unfold AST.prog_defs_names
    exact List.mem_map.2 ⟨(id, g), PTree.elements_correct _ _ _
      (by rw [PTree.gcombine _ rfl]; exact LD), rfl⟩

theorem link_match_program :
    ∀ p1 p2 tp1 tp2 p,
    link p1 p2 = some p →
    match_prog p1 tp1 → match_prog p2 tp2 →
    ∃ tp, link tp1 tp2 = some tp ∧ match_prog p tp := by
  intro p1 p2 tp1 tp2 p H H0 H1
  obtain ⟨used1, A1, B1⟩ := H0
  obtain ⟨used2, A2, B2⟩ := H1
  have VU := link_valid_used_set p1 p2 p used1 used2 H A1 A2
  obtain ⟨U, V, W⟩ := link_prog_inv p1 p2 p H
  refine ⟨_, link_prog_succeeds tp1 tp2 ?_ ?_, IS.union used1 used2, VU, ?_⟩
  · change tp1.prog_main = tp2.prog_main
    rw [B1.match_prog_main, B2.match_prog_main]; exact U
  · intro id gd1 gd2 H0 H1
    change ((AST.prog_defmap tp1) ! id) = some gd1 at H0
    change ((AST.prog_defmap tp2) ! id) = some gd2 at H1
    rw [B1.match_prog_def] at H0
    rw [B2.match_prog_def] at H1
    cases U1 : IS.mem id used1 <;> rw [U1] at H0
    · cases H0
    cases U2 : IS.mem id used2 <;> rw [U2] at H1
    · cases H1
    obtain ⟨X, Y, gd, Z⟩ := V id gd1 gd2 H0 H1
    refine ⟨?_, ?_, ?_⟩
    · change id ∈ tp1.prog_public; rw [B1.match_prog_public]; exact X
    · change id ∈ tp2.prog_public; rw [B2.match_prog_public]; exact Y
    · rw [Z]; exact Option.some_ne_none _
  · subst W
    constructor
    · exact B1.match_prog_main
    · change tp1.prog_public ++ tp2.prog_public = p1.prog_public ++ p2.prog_public
      rw [B1.match_prog_public, B2.match_prog_public]
    · intro id
      change ((AST.prog_defmap _) ! id) = if IS.mem id (IS.union used1 used2) then ((AST.prog_defmap _) ! id)
        else none
      rw [prog_defmap_elements, prog_defmap_elements, PTree.gcombine _ rfl, PTree.gcombine _ rfl]
      change link_prog_merge ((AST.prog_defmap tp1) ! id) ((AST.prog_defmap tp2) ! id) = _
      rw [B1.match_prog_def id, B2.match_prog_def id, IS.union_b]
      cases GD1 : ((AST.prog_defmap p1) ! id) with
      | some gd1 =>
        cases GD2 : ((AST.prog_defmap p2) ! id) with
        | some gd2 =>
          -- both defined
          obtain ⟨PUB1, PUB2, _⟩ := V id gd1 gd2 GD1 GD2
          have EQ1 := mem_of_In (pos_of_get GD1) (A1.used_public id PUB1)
          have EQ2 := mem_of_In (pos_of_get GD1) (A2.used_public id PUB2)
          change link_prog_merge (if IS.mem id used1 = true then some gd1 else none)
            (if IS.mem id used2 = true then some gd2 else none) = _
          simp [EQ1, EQ2]
        | none =>
          -- left defined
          change link_prog_merge (if IS.mem id used1 = true then some gd1 else none)
            (if IS.mem id used2 = true then none else none) = _
          rcases used_not_defined p2 used2 id A2 GD2 with A | A
          · rw [A]; cases IS.mem id used1 <;> simp [link_prog_merge]
          · have EQ1 : IS.mem id used1 = true :=
              mem_of_In (pos_of_get GD1) (by rw [A, ← U]; exact A1.used_main)
            rw [EQ1]; cases IS.mem id used2 <;> simp [link_prog_merge]
      | none =>
        cases GD2 : ((AST.prog_defmap p2) ! id) with
        | some gd2 =>
          -- right defined
          change link_prog_merge (if IS.mem id used1 = true then none else none)
            (if IS.mem id used2 = true then some gd2 else none) = _
          rcases used_not_defined p1 used1 id A1 GD1 with A | A
          · rw [A]; cases IS.mem id used2 <;> simp [link_prog_merge]
          · have EQ2 : IS.mem id used2 = true :=
              mem_of_In (pos_of_get GD2) (by rw [A, U]; exact A2.used_main)
            rw [EQ2]; cases IS.mem id used1 <;> simp [link_prog_merge]
        | none =>
          -- none defined
          change link_prog_merge (if IS.mem id used1 = true then none else none)
            (if IS.mem id used2 = true then none else none) = _
          cases IS.mem id used1 <;> cases IS.mem id used2 <;> simp [link_prog_merge]
    · exact PTree.elements_keys_norepet _
    · exact elements_names_pos _

instance TransfSelectionLink : TransfLink match_prog := ⟨link_match_program⟩

end CompCert.Unusedglobproof

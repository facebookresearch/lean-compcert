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

import CompCert.backend.Linearize
import CompCert.lean.support.ExtSpecHypotheses
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 backend/Linearizeproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Linearizeproof

/-! Correctness proof for code linearization -/

-- Rocq: From Coq Require Import FSets.
-- Rocq: Require Import Coqlib Maps Ordered Errors Lattice Kildall Integers.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Values Memory Events Globalenvs Smallstep.
-- Rocq: Require Import Op Locations LTL Linear.
-- Rocq: Require Import Linearize.
-- (Lean: not opened: Kildall (its `reachable` clashes with Linearize's), AST (its
-- `transf_fundef` clashes with Linearize's), LTL (its `code` clashes with Linear's).)
open CompCert.Coqlib CompCert.Maps CompCert.Ordered CompCert.Errors CompCert.Lattice
  CompCert.Integers CompCert.Linking CompCert.Values CompCert.Events CompCert.Globalenvs
  CompCert.Smallstep CompCert.Op CompCert.Locations CompCert.Linear CompCert.Linearize

-- Rocq: Module NodesetFacts := FSetFacts.Facts(Nodeset).
-- (Lean: the few facts used below are proved inline over the port's `Nodeset`, a `PTree Unit`.)

-- Lean: Rocq's `Parameter enumerate_aux` (Linearize.v, an extraction oracle written in OCaml) is
-- an explicit argument of `enumerate`, `transf_function`, `transf_fundef`, `transf_program`
-- (CONVENTIONS §4, as Allocproof's `regalloc`); every statement below holds for any oracle, the
-- compiler takes it from its oracles (`Compiler.Oracles.enumerate_aux`).
variable (enumerate_aux : LTL.function → PMap.t Bool → List LTL.node)

def match_prog (p : LTL.program) (tp : Linear.program) :=
  Linking.match_program (fun _ctx f tf => transf_fundef enumerate_aux f = .OK tf) Eq p tp

theorem transf_program_match :
    ∀ p tp, transf_program enumerate_aux p = .OK tp → match_prog enumerate_aux p tp := by
  intro p tp h
  exact Linking.match_transform_partial_program (transf_fundef enumerate_aux) p tp h

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfPartialLink` (no declaration in
-- Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the instance is declared.
private instance TransfLinearizeLink : Linking.TransfLink (match_prog enumerate_aux) :=
  Linking.TransfPartialLink (transf_function enumerate_aux)

section LINEARIZATION

variable {prog : LTL.program}
variable {tprog : Linear.program}
variable {enumerate_aux}
variable (TRANSF : match_prog enumerate_aux prog tprog)

local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

-- Lean: the port's semantics take the external-call specification `S` and its properties `hS`.
variable (S : ExtSpec) (hS : S.Properties)

include TRANSF in
theorem functions_translated :
    ∀ v f,
    Genv.find_funct ge v = some f →
    ∃ tf,
    Genv.find_funct tge v = some tf ∧ transf_fundef enumerate_aux f = .OK tf :=
  Globalenvs.Genv.find_funct_transf_partial TRANSF

include TRANSF in
theorem function_ptr_translated :
    ∀ v f,
    Genv.find_funct_ptr ge v = some f →
    ∃ tf,
    Genv.find_funct_ptr tge v = some tf ∧ transf_fundef enumerate_aux f = .OK tf :=
  Globalenvs.Genv.find_funct_ptr_transf_partial TRANSF

include TRANSF in
theorem symbols_preserved :
    ∀ id,
    Genv.find_symbol tge id = Genv.find_symbol ge id :=
  Globalenvs.Genv.find_symbol_transf_partial TRANSF

include TRANSF in
theorem senv_preserved :
    Globalenvs.Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Globalenvs.Genv.senv_transf_partial TRANSF

include TRANSF in
private theorem senv_preserved_eq :
    Genv.to_senv tge = Genv.to_senv ge :=
  SenvEq.senv_eq_of_equiv (senv_preserved TRANSF) (Genv.globalenvs_match TRANSF).mge_next

-- Lean: the shape of a successful `transf_function` (Rocq: `monadInv` in each proof).
private theorem transf_function_inv {f : LTL.function} {tf : Linear.function}
    (h : transf_function enumerate_aux f = .OK tf) :
    ∃ nodes, enumerate enumerate_aux f = .OK nodes ∧
      tf.fn_sig = f.fn_sig ∧ tf.fn_stacksize = f.fn_stacksize ∧
      tf.fn_code = add_branch f.fn_entrypoint (linearize_body f nodes) := by
  unfold transf_function at h
  cases he : enumerate enumerate_aux f with
  | Error message => rw [he] at h; contradiction
  | OK nodes =>
      rw [he] at h
      cases h
      exact ⟨nodes, rfl, rfl, rfl, rfl⟩

theorem sig_preserved :
    ∀ f tf,
    transf_fundef enumerate_aux f = .OK tf →
    Linear.funsig tf = LTL.funsig f := by
  intro fd tfd h
  cases fd with
  | External ef =>
      simp [transf_fundef, AST.transf_partial_fundef] at h
      subst tfd
      rfl
  | Internal f =>
      simp only [transf_fundef, AST.transf_partial_fundef, Errors.res.map, Errors.bind] at h
      cases ht : transf_function enumerate_aux f with
      | Error message => rw [ht] at h; contradiction
      | OK tf =>
          rw [ht] at h
          cases h
          obtain ⟨_, _, hsig, _, _⟩ := transf_function_inv ht
          simp [Linear.funsig, LTL.funsig, hsig]

theorem stacksize_preserved :
    ∀ f tf,
    transf_function enumerate_aux f = .OK tf →
    tf.fn_stacksize = f.fn_stacksize := by
  intro f tf h
  obtain ⟨nodes, henum, hsig, hstack, hcode⟩ := transf_function_inv h
  exact hstack

include TRANSF in
theorem find_function_translated :
    ∀ ros ls f,
    LTL.find_function ge ros ls = some f →
    ∃ tf,
    Linear.find_function tge ros ls = some tf ∧ transf_fundef enumerate_aux f = .OK tf := by
  intro fn locs fd hfind
  cases fn with
  | inl reg => exact functions_translated TRANSF _ _ hfind
  | inr id =>
      simp only [LTL.find_function, Linear.find_function] at hfind ⊢
      rw [symbols_preserved TRANSF id]
      cases hs : Genv.find_symbol ge id with
      | none => simp [hs] at hfind
      | some block =>
          simp only [hs, Option.bind_some] at hfind ⊢
          exact function_ptr_translated TRANSF _ _ hfind

/-! # Correctness of reachability analysis -/

/-- The entry point of the function is reachable.

  Lean: `0 < f.fn_entrypoint` (P3): the solver's start state sets the entry point in a `PTree`,
  where the key `0` is absent. -/
theorem reachable_entrypoint :
    ∀ f, 0 < LTL.fn_entrypoint f → (reachable f) !! (LTL.fn_entrypoint f) = true := by
  intro f hep
  unfold reachable
  cases A : reachable_aux f with
  | some reach =>
      have H : Lattice.LBoolean.ge (reach !! (LTL.fn_entrypoint f)) true :=
        DS.fixpoint_entry _ _ _ _ _ _ hep A
      rcases H with H | H <;> exact H
  | none => exact PMap.gi _ _

/-- The successors of a reachable instruction are reachable.

  Lean: `0 < pc'` (P3), the premise of `DS.fixpoint_solution`. -/
theorem reachable_successors :
    ∀ f pc pc' b, 0 < pc' →
    ((LTL.fn_code f) ! pc) = some b → pc' ∈ LTL.successors_block b →
    (reachable f) !! pc = true →
    (reachable f) !! pc' = true := by
  intro f pc pc' b hpos H H0 H1
  unfold reachable at H1 ⊢
  cases A : reachable_aux f with
  | some reach =>
      rw [A] at H1
      have H2 : Lattice.LBoolean.ge (reach !! pc') ((fun _pc r => r) pc (reach !! pc)) :=
        DS.fixpoint_solution _ _ _ _ _ _ _ _ _ hpos A H H0 (fun _ => rfl)
      rcases H2 with H2 | H2
      · exact H2.trans H1
      · exact H2
  | none => exact PMap.gi _ _

/-! # Properties of node enumeration -/

/-! An enumeration of CFG nodes is correct if the following conditions hold:
- All nodes for reachable basic blocks must be in the list.
- The list is without repetition (so that no code duplication occurs).

We prove that the result of the `enumerate` function satisfies both
conditions. -/

-- Lean: Coqlib's `list_norepet` is `List.Nodup` (Coqlib's own bridge is private).
private theorem list_norepet_iff_nodup {A : Type} (l : List A) : Coqlib.list_norepet l ↔ l.Nodup := by
  induction l with
  | nil => exact ⟨fun _ => List.nodup_nil, fun _ => Coqlib.list_norepet.list_norepet_nil⟩
  | cons hd tl ih =>
    rw [List.nodup_cons]
    constructor
    · intro h; cases h with | list_norepet_cons _ _ h1 h2 => exact ⟨h1, ih.mp h2⟩
    · intro ⟨h1, h2⟩; exact Coqlib.list_norepet.list_norepet_cons _ _ h1 (ih.mpr h2)

-- Lean: FSetFacts' `add_iff` for the port's `Nodeset` (Rocq: `NodesetFacts.add_iff`).
private theorem nodeset_add_iff (s : Nodeset.t) (x y : LTL.node) :
    Nodeset.In y (Nodeset.add x s) ↔ x = y ∨ Nodeset.In y s := by
  unfold Nodeset.In Nodeset.mem Nodeset.add
  rw [PTree.gsspec (y + 1) (Nat.succ_pos y) (x + 1)]
  by_cases h : y = x
  · subst h; simp
  · have h' : ¬ y + 1 = x + 1 := fun e => h (Nat.add_right_cancel e)
    simp only [h', if_false]
    constructor
    · exact Or.inr
    · rintro (e | e)
      · exact absurd e.symm h
      · exact e

-- Lean: FSet's `empty_1` for the port's `Nodeset`.
private theorem nodeset_empty_1 (x : LTL.node) : ¬ Nodeset.In x Nodeset.empty := by
  unfold Nodeset.In Nodeset.mem Nodeset.empty
  rw [PTree.gempty]; simp

theorem nodeset_of_list_correct :
    ∀ l s s',
    nodeset_of_list l s = .OK s' →
    list_norepet l
    ∧ (∀ pc, Nodeset.In pc s' ↔ Nodeset.In pc s ∨ pc ∈ l)
    ∧ (∀ pc, pc ∈ l → ¬ Nodeset.In pc s) := by
  intro l
  induction l with
  | nil =>
      intro s s' H
      simp only [nodeset_of_list, Errors.res.OK.injEq] at H
      subst H
      refine ⟨Coqlib.list_norepet.list_norepet_nil, fun pc => ?_, fun pc h => absurd h List.not_mem_nil⟩
      simp
  | cons a l IHl =>
      intro s s' H
      simp only [nodeset_of_list] at H
      cases hm : Nodeset.mem a s with
      | true => rw [hm] at H; simp at H
      | false =>
          rw [hm] at H
          simp only [Bool.false_eq_true, if_false] at H
          obtain ⟨A, B, C⟩ := IHl _ _ H
          refine ⟨Coqlib.list_norepet.list_norepet_cons _ _ ?_ A, ?_, ?_⟩
          · intro H1
            exact C a H1 ((nodeset_add_iff s a a).2 (Or.inl rfl))
          · intro pc
            rw [B, nodeset_add_iff, List.mem_cons]
            constructor
            · rintro ((e | e) | e)
              · exact Or.inr (Or.inl e.symm)
              · exact Or.inl e
              · exact Or.inr (Or.inr e)
            · rintro (e | e | e)
              · exact Or.inl (Or.inr e)
              · exact Or.inl (Or.inl e.symm)
              · exact Or.inr e
          · intro pc H1
            rcases List.mem_cons.mp H1 with e | e
            · subst e
              unfold Nodeset.In
              rw [hm]; simp
            · exact fun h => C pc e ((nodeset_add_iff s a pc).2 (Or.inr h))

theorem check_reachable_correct :
    ∀ f reach s pc i,
    check_reachable f reach s = true →
    ((LTL.fn_code f) ! pc) = some i →
    reach !! pc = true →
    Nodeset.In pc s := by
  intro f reach s
  have H : ∀ (l : List (LTL.node × LTL.bblock)) ok,
      List.foldl (fun a p => check_reachable_aux reach s a p.1 p.2) ok l = true →
      ok = true ∧
      (∀ pc i, (pc, i) ∈ l → reach !! pc = true → Nodeset.In pc s) := by
    intro l
    induction l with
    | nil => intro ok H; exact ⟨H, fun _ _ h => absurd h List.not_mem_nil⟩
    | cons a l IHl =>
        intro ok H
        obtain ⟨pc1, i1⟩ := a
        obtain ⟨A, B⟩ := IHl _ H
        unfold check_reachable_aux at A
        refine ⟨?_, ?_⟩
        · cases hr : reach !! pc1 with
          | true =>
              simp only [hr, if_true, Bool.and_eq_true] at A; exact A.1
          | false => simpa [hr] using A
        · intro pc i H0 H1
          rcases List.mem_cons.mp H0 with e | e
          · cases e
            simp only [H1, if_true, Bool.and_eq_true] at A
            exact A.2
          · exact B pc i e H1
  intro pc i H0 H1 H2
  unfold check_reachable at H0
  rw [PTree.fold_spec] at H0
  exact (H _ _ H0).2 pc i (PTree.elements_correct _ _ _ H1) H2

theorem enumerate_complete :
    ∀ f enum pc i,
    enumerate enumerate_aux f = .OK enum →
    ((LTL.fn_code f) ! pc) = some i →
    (reachable f) !! pc = true →
    pc ∈ enum := by
  intro f enum pc i H H0 H1
  unfold enumerate at H
  simp only [Errors.bind] at H
  cases hn : nodeset_of_list (enumerate_aux f (reachable f)) Nodeset.empty with
  | Error _ => rw [hn] at H; contradiction
  | OK x =>
      rw [hn] at H
      simp only at H
      cases hc : check_reachable f (reachable f) x with
      | false => rw [hc] at H; simp at H
      | true =>
          rw [hc] at H
          simp only [if_true, Errors.res.OK.injEq] at H
          subst H
          have H2 := check_reachable_correct f _ x pc i hc H0 H1
          obtain ⟨A, B, C⟩ := nodeset_of_list_correct _ _ _ hn
          rcases (B pc).1 H2 with H3 | H3
          · exact absurd H3 (nodeset_empty_1 pc)
          · exact H3

theorem enumerate_norepet :
    ∀ f enum,
    enumerate enumerate_aux f = .OK enum →
    list_norepet enum := by
  intro f enum H
  unfold enumerate at H
  simp only [Errors.bind] at H
  cases hn : nodeset_of_list (enumerate_aux f (reachable f)) Nodeset.empty with
  | Error _ => rw [hn] at H; contradiction
  | OK x =>
      rw [hn] at H
      simp only at H
      cases hc : check_reachable f (reachable f) x with
      | false => rw [hc] at H; simp at H
      | true =>
          rw [hc] at H
          simp only [if_true, Errors.res.OK.injEq] at H
          subst H
          exact (nodeset_of_list_correct _ _ _ hn).1

/-! # Properties related to labels -/

/-- If labels are globally unique and the Linear code `c` contains
  a subsequence `Llabel lbl :: c1`, then `find_label lbl c` returns `c1`. -/
def unique_labels (c : code) : Prop :=
  match c with
  | [] => True
  | .Llabel lbl :: c => ¬ (.Llabel lbl ∈ c) ∧ unique_labels c
  | _i :: c => unique_labels c

theorem find_label_unique :
    ∀ lbl c1 c2 c3,
    is_tail (.Llabel lbl :: c1) c2 →
    unique_labels c2 →
    Linear.find_label lbl c2 = some c3 →
    c1 = c3 := by
  intro lbl c1 c2
  induction c2 with
  | nil => intro c3 _ _ h; simp [Linear.find_label] at h
  | cons a c2 ih =>
      intro c3 TAIL UNIQ
      simp only [Linear.find_label]
      have ISLBL := Linear.is_label_correct lbl a
      split <;> rename_i h <;> simp only [h] at ISLBL
      · subst a; intro H
        cases TAIL with
        | is_tail_refl => cases H; rfl
        | is_tail_cons _ _ _ T =>
            exact absurd (is_tail_in _ _ _ T) UNIQ.1
      · cases TAIL with
        | is_tail_refl => exact absurd rfl ISLBL
        | is_tail_cons _ _ _ T =>
            apply ih c3 T
            cases a <;> simp only [unique_labels] at UNIQ ⊢ <;> first | exact UNIQ | exact UNIQ.2

/-- Correctness of the `starts_with` test. -/
theorem starts_with_correct :
    ∀ lbl c1 c2 c3 s f sp ls m,
    is_tail c1 c2 →
    unique_labels c2 →
    starts_with lbl c1 = true →
    Linear.find_label lbl c2 = some c3 →
    Smallstep.plus (Linear.step S) tge (.State s f sp c1 ls m)
               Events.E0 (.State s f sp c3 ls m) := by
  intro label code whole destination stack f sp locs m htail hunique hstarts hfind
  induction code with
  | nil => simp [starts_with] at hstarts
  | cons instr code ih =>
      cases instr <;> simp only [starts_with] at hstarts
      case Llabel declared =>
        by_cases heq : label = declared
        · subst declared
          have hsuffix := find_label_unique label code whole destination htail hunique hfind
          subst destination
          exact Smallstep.plus_one _ _ _ _ (.exec_Llabel stack f sp label code locs m)
        · simp only [heq, if_false] at hstarts
          have htail' : is_tail code whole := is_tail_cons_left _ _ _ htail
          exact Smallstep.plus_left (step.exec_Llabel stack f sp declared code locs m)
            (Smallstep.plus_star _ _ _ _ (ih htail' hstarts)) rfl
      all_goals simp at hstarts

/-- Connection between `find_label` and linearization. -/
theorem find_label_add_branch :
    ∀ lbl k s,
    Linear.find_label lbl (add_branch s k) = Linear.find_label lbl k := by
  intro label code branch
  unfold add_branch
  split <;> simp [Linear.find_label, Linear.is_label]

theorem find_label_lin_block :
    ∀ lbl k b,
    Linear.find_label lbl (linearize_block b k) = Linear.find_label lbl k := by
  intro label code block
  induction block with
  | nil => rfl
  | cons instr block ih =>
      cases instr <;> simp only [linearize_block, Linear.find_label, Linear.is_label]
      all_goals try exact ih
      case Lbranch => exact find_label_add_branch _ _ _
      case Lcond =>
        split <;> simp only [Linear.find_label, Linear.is_label]
        all_goals exact find_label_add_branch _ _ _
      all_goals simp

theorem linearize_body_cons :
    ∀ f pc enum,
    linearize_body f (pc :: enum) =
    match f.fn_code ! pc with
    | none => linearize_body f enum
    | some b => .Llabel pc :: linearize_block b (linearize_body f enum) := by
  intro f pc enum
  simp only [linearize_body]
  rw [Coqlib.list_fold_right_eq]
  rfl

theorem find_label_lin_rec :
    ∀ f enum pc b,
    pc ∈ enum →
    (f.fn_code ! pc) = some b →
    ∃ k, Linear.find_label pc (linearize_body f enum) = some (linearize_block b k) := by
  intro f enum pc b hmem hcode
  induction enum with
  | nil => contradiction
  | cons a enum ih =>
      rw [linearize_body_cons]
      by_cases heq : a = pc
      · subst a
        rw [hcode]
        exact ⟨linearize_body f enum, by simp [Linear.find_label, Linear.is_label]⟩
      · have hmem' : pc ∈ enum := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h.symm heq
          · exact h
        obtain ⟨k, hfind⟩ := ih hmem'
        refine ⟨k, ?_⟩
        cases ha : f.fn_code ! a with
        | none => exact hfind
        | some ab =>
            simp only
            simp only [Linear.find_label, Linear.is_label]
            have hne : pc ≠ a := fun h => heq h.symm
            simp only [hne, ↓reduceIte, Bool.false_eq_true, find_label_lin_block]
            exact hfind

theorem find_label_lin :
    ∀ f tf pc b,
    transf_function enumerate_aux f = .OK tf →
    (f.fn_code ! pc) = some b →
    (reachable f) !! pc = true →
    ∃ k,
    Linear.find_label pc tf.fn_code = some (linearize_block b k) := by
  intro f tf pc b htrans hcode hreach
  obtain ⟨nodes, henum, hsig, hstack, htarget⟩ := transf_function_inv htrans
  have hmem : pc ∈ nodes := enumerate_complete f nodes pc b henum hcode hreach
  obtain ⟨k, hfind⟩ := find_label_lin_rec f nodes pc b hmem hcode
  refine ⟨k, ?_⟩
  rw [htarget, find_label_add_branch]
  exact hfind

theorem find_label_lin_inv :
    ∀ f tf pc b k,
    transf_function enumerate_aux f = .OK tf →
    (f.fn_code ! pc) = some b →
    (reachable f) !! pc = true →
    Linear.find_label pc tf.fn_code = some k →
    ∃ k', k = linearize_block b k' := by
  intro f tf pc b k htrans hcode hreach hfind
  obtain ⟨k', hfind'⟩ := find_label_lin f tf pc b htrans hcode hreach
  rw [hfind] at hfind'
  exact ⟨k', Option.some.inj hfind'⟩

/-- Unique label property for linearized code. -/
theorem label_in_add_branch :
    ∀ lbl s k,
    .Llabel lbl ∈ add_branch s k → .Llabel lbl ∈ k := by
  intro label branch code h
  unfold add_branch at h
  split at h
  · exact h
  · simpa using h

theorem label_in_lin_block :
    ∀ lbl k b,
    .Llabel lbl ∈ linearize_block b k → .Llabel lbl ∈ k := by
  intro label code block h
  induction block with
  | nil => exact h
  | cons instr block ih =>
      cases instr <;> simp only [linearize_block] at h
      all_goals try
        (rcases List.mem_cons.mp h with impossible | hrest
         · contradiction
         · exact ih hrest)
      case Lbranch => exact label_in_add_branch _ _ _ h
      case Lcond =>
        split at h
        · rcases List.mem_cons.mp h with impossible | hrest
          · contradiction
          · exact label_in_add_branch _ _ _ hrest
        · rcases List.mem_cons.mp h with impossible | hrest
          · contradiction
          · exact label_in_add_branch _ _ _ hrest
      case Ltailcall => simpa using h
      case Ljumptable => simpa using h
      case Lreturn => simpa using h

theorem label_in_lin_rec :
    ∀ f lbl enum,
    .Llabel lbl ∈ linearize_body f enum → lbl ∈ enum := by
  intro f label nodes h
  induction nodes with
  | nil => contradiction
  | cons head nodes ih =>
      rw [linearize_body_cons] at h
      cases hcode : f.fn_code ! head with
      | none =>
          simp only [hcode] at h
          exact List.mem_cons_of_mem _ (ih h)
      | some block =>
          simp only [hcode] at h
          rcases List.mem_cons.mp h with heq | hrest
          · cases heq
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih (label_in_lin_block _ _ _ hrest))

theorem unique_labels_add_branch :
    ∀ lbl k,
    unique_labels k → unique_labels (add_branch lbl k) := by
  intro label code h
  unfold add_branch
  split <;> exact h

theorem unique_labels_lin_block :
    ∀ k b,
    unique_labels k → unique_labels (linearize_block b k) := by
  intro code block h
  induction block with
  | nil => exact h
  | cons instr block ih =>
      cases instr <;> simp only [linearize_block, unique_labels]
      all_goals try exact ih
      case Ltailcall => exact h
      case Lbranch => exact unique_labels_add_branch _ _ h
      case Lcond => split <;> exact unique_labels_add_branch _ _ h
      case Ljumptable => exact h
      case Lreturn => exact h

theorem unique_labels_lin_rec :
    ∀ f enum,
    list_norepet enum →
    unique_labels (linearize_body f enum) := by
  intro f nodes h
  rw [list_norepet_iff_nodup] at h
  induction nodes with
  | nil => trivial
  | cons pc nodes ih =>
      rw [linearize_body_cons]
      simp only [List.nodup_cons] at h
      cases f.fn_code ! pc with
      | none => exact ih h.2
      | some block =>
          exact ⟨fun hlabel => h.1 (label_in_lin_rec _ _ _
            (label_in_lin_block _ _ _ hlabel)), unique_labels_lin_block _ _ (ih h.2)⟩

theorem unique_labels_transf_function :
    ∀ f tf,
    transf_function enumerate_aux f = .OK tf →
    unique_labels tf.fn_code := by
  intro f tf h
  obtain ⟨nodes, henum, hsig, hstack, hcode⟩ := transf_function_inv h
  rw [hcode]
  apply unique_labels_add_branch
  exact unique_labels_lin_rec f nodes (enumerate_norepet f nodes henum)

/-- Correctness of `add_branch`. -/
theorem is_tail_find_label :
    ∀ lbl c2 c1,
    Linear.find_label lbl c1 = some c2 → is_tail c2 c1 := by
  intro lbl c2 c1
  induction c1 with
  | nil => intro h; simp [Linear.find_label] at h
  | cons a c1 ih =>
      intro h
      simp only [Linear.find_label] at h
      split at h
      · cases h; exact is_tail_cons _ _ _ (is_tail_refl _)
      · exact is_tail_cons _ _ _ (ih h)

theorem is_tail_add_branch :
    ∀ lbl c1 c2, is_tail (add_branch lbl c1) c2 → is_tail c1 c2 := by
  intro label code whole h
  unfold add_branch at h
  split at h
  · exact h
  · exact is_tail_cons_left _ _ _ h

theorem is_tail_lin_block :
    ∀ b c1 c2,
    is_tail (linearize_block b c1) c2 → is_tail c1 c2 := by
  intro block code whole h
  induction block with
  | nil => exact h
  | cons instr block ih =>
      cases instr with
      | Lop op args res => exact ih (is_tail_cons_left _ _ _ h)
      | Lload chunk addr args dst => exact ih (is_tail_cons_left _ _ _ h)
      | Lgetstack slot ofs ty dst => exact ih (is_tail_cons_left _ _ _ h)
      | Lsetstack src slot ofs ty => exact ih (is_tail_cons_left _ _ _ h)
      | Lstore chunk addr args src => exact ih (is_tail_cons_left _ _ _ h)
      | Lcall sig fn => exact ih (is_tail_cons_left _ _ _ h)
      | Ltailcall sig fn => exact is_tail_cons_left _ _ _ h
      | Lbuiltin ef args res => exact ih (is_tail_cons_left _ _ _ h)
      | Lbranch succ => exact is_tail_add_branch _ _ _ h
      | Lcond cond args yes no =>
          simp only [linearize_block] at h
          split at h
          · exact is_tail_add_branch _ _ _ (is_tail_cons_left _ _ _ h)
          · exact is_tail_add_branch _ _ _ (is_tail_cons_left _ _ _ h)
      | Ljumptable arg table => exact is_tail_cons_left _ _ _ h
      | Lreturn => exact is_tail_cons_left _ _ _ h

theorem add_branch_correct :
    ∀ lbl c k s f tf sp ls m,
    transf_function enumerate_aux f = .OK tf →
    is_tail k tf.fn_code →
    Linear.find_label lbl tf.fn_code = some c →
    Smallstep.plus (Linear.step S) tge (.State s tf sp (add_branch lbl k) ls m)
               Events.E0 (.State s tf sp c ls m) := by
  intro label destination code stack f tf sp locs m htrans htail hfind
  unfold add_branch
  split
  · rename_i hstarts
    exact starts_with_correct S label code tf.fn_code destination stack tf sp locs m htail
      (unique_labels_transf_function f tf htrans) hstarts hfind
  · exact Smallstep.plus_one _ _ _ _ (.exec_Lgoto stack tf sp label code locs m destination hfind)

/-! # Correctness of linearization -/

/-! The proof of semantic preservation is a simulation argument of the "star" kind:
<<
           st1 --------------- st2
            |                   |
           t|                  t| + or ( 0 \/ |st1'| < |st1| )
            |                   |
            v                   v
           st1'--------------- st2'
>>
  The invariant (horizontal lines above) is the `match_states`
  predicate defined below.  It captures the fact that the flow
  of data is the same in the source and linearized codes.
  Moreover, whenever the source state is at node `pc` in its
  control-flow graph, the transformed state is at a code
  sequence `c` that starts with the label `pc`. -/

-- Lean: P3 (`positive = Nat`). Rocq's `REACH: (reachable f)!!pc = true` becomes
-- `(reachable f) !! pc = true ∨ pc = 0` in `match_stackframes` and `match_states`: the node `0` is
-- absent from every `PTree` (no code there, an LTL state at `0` is stuck), and
-- `reachable_entrypoint`/`reachable_successors` need a positive node (P3). The three lemmas
-- below discharge the disjunct.
private theorem ptree_get_zero {A : Type} (m : PTree A) : PTree.get 0 m = none := by
  cases m <;> simp [PTree.get]

private theorem reach_of_code {f : LTL.function} {pc : LTL.node} {b : LTL.bblock}
    (hcode : (f.fn_code ! pc) = some b) (h : (reachable f) !! pc = true ∨ pc = 0) :
    (reachable f) !! pc = true := by
  rcases h with h | h
  · exact h
  · subst h; rw [ptree_get_zero] at hcode; contradiction

private theorem reach_successors {f : LTL.function} {pc : LTL.node} {b : LTL.bblock}
    (hcode : (f.fn_code ! pc) = some b) (h : (reachable f) !! pc = true ∨ pc = 0) :
    ∀ pc', pc' ∈ LTL.successors_block b → (reachable f) !! pc' = true ∨ pc' = 0 := by
  intro pc' hmem
  rcases Nat.eq_zero_or_pos pc' with h0 | h0
  · exact .inr h0
  · exact .inl (reachable_successors f pc pc' b h0 hcode hmem (reach_of_code hcode h))

private theorem reach_entrypoint (f : LTL.function) :
    (reachable f) !! (LTL.fn_entrypoint f) = true ∨ LTL.fn_entrypoint f = 0 := by
  rcases Nat.eq_zero_or_pos (LTL.fn_entrypoint f) with h0 | h0
  · exact .inr h0
  · exact .inl (reachable_entrypoint f h0)

variable (enumerate_aux) in
inductive match_stackframes : LTL.stackframe → Linear.stackframe → Prop where
  | match_stackframe_intro {f sp bb ls tf c} :
      transf_function enumerate_aux f = .OK tf →
      (∀ pc, pc ∈ LTL.successors_block bb → (reachable f) !! pc = true ∨ pc = 0) →
      is_tail c tf.fn_code →
      match_stackframes
        ⟨f, sp, ls, bb⟩
        ⟨tf, sp, ls, linearize_block bb c⟩

variable (enumerate_aux) in
inductive match_states : LTL.state → Linear.state → Prop where
  | match_states_add_branch {s f sp pc ls m tf ts c}
        (STACKS : list_forall2 (match_stackframes enumerate_aux) s ts)
        (TRF : transf_function enumerate_aux f = .OK tf)
        (REACH : (reachable f) !! pc = true ∨ pc = 0)
        (TAIL : is_tail c tf.fn_code) :
      match_states (.State s f sp pc ls m)
                   (.State ts tf sp (add_branch pc c) ls m)
  | match_states_cond_taken {s f sp pc ls m tf ts cond args c}
        (STACKS : list_forall2 (match_stackframes enumerate_aux) s ts)
        (TRF : transf_function enumerate_aux f = .OK tf)
        (REACH : (reachable f) !! pc = true ∨ pc = 0)
        (JUMP : Op.eval_condition cond (LTL.reglist ls args) m = some true) :
      match_states (.State s f sp pc (LTL.undef_regs (Machregs.destroyed_by_cond cond) ls) m)
                   (.State ts tf sp (.Lcond cond args pc :: c) ls m)
  | match_states_jumptable {s f sp pc ls m tf ts arg tbl c n}
        (STACKS : list_forall2 (match_stackframes enumerate_aux) s ts)
        (TRF : transf_function enumerate_aux f = .OK tf)
        (REACH : (reachable f) !! pc = true ∨ pc = 0)
        (ARG : ls (.R arg) = .Vint n)
        (JUMP : list_nth_z tbl (Int.unsigned n) = some pc) :
      match_states (.State s f sp pc (LTL.undef_regs Machregs.destroyed_by_jumptable ls) m)
                   (.State ts tf sp (.Ljumptable arg tbl :: c) ls m)
  | match_states_block {s f sp bb ls m tf ts c}
        (STACKS : list_forall2 (match_stackframes enumerate_aux) s ts)
        (TRF : transf_function enumerate_aux f = .OK tf)
        (REACH : ∀ pc, pc ∈ LTL.successors_block bb → (reachable f) !! pc = true ∨ pc = 0)
        (TAIL : is_tail c tf.fn_code) :
      match_states (.Block s f sp bb ls m)
                   (.State ts tf sp (linearize_block bb c) ls m)
  | match_states_call {s f ls m tf ts} :
      list_forall2 (match_stackframes enumerate_aux) s ts →
      transf_fundef enumerate_aux f = .OK tf →
      match_states (.Callstate s f ls m)
                   (.Callstate ts tf ls m)
  | match_states_return {s ls m ts} :
      list_forall2 (match_stackframes enumerate_aux) s ts →
      match_states (.Returnstate s ls m)
                   (.Returnstate ts ls m)

def measure (S : LTL.state) : Nat :=
  match S with
  | .State _s _f _sp _pc _ls _m => 0
  | .Block _s _f _sp _bb _ls _m => 1
  | _ => 0

theorem match_parent_locset :
    ∀ s ts, list_forall2 (match_stackframes enumerate_aux) s ts →
    Linear.parent_locset ts = LTL.parent_locset s := by
  intro s ts h
  cases h with
  | list_forall2_nil => rfl
  | list_forall2_cons _ _ _ _ hhead htail => cases hhead; rfl

-- Lean: the code after `add_branch` (Rocq: `eauto with coqlib` in `transf_step_correct`).
private theorem is_tail_into_add_branch (label : Linear.label) (code : Linear.code) :
    is_tail code (add_branch label code) := by
  unfold add_branch
  split
  · exact is_tail_refl _
  · exact is_tail_cons _ _ _ (is_tail_refl _)

set_option maxHeartbeats 1000000 in
include TRANSF hS in
theorem transf_step_correct :
    ∀ s1 t s2, LTL.step S ge s1 t s2 →
    ∀ s1' (_MS : match_states enumerate_aux s1 s1'),
    (∃ s2', Smallstep.plus (Linear.step S) tge s1' t s2' ∧ match_states enumerate_aux s2 s2')
    ∨ (measure s2 < measure s1 ∧ t = Events.E0 ∧ match_states enumerate_aux s2 s1') := by
  intro source t source' hstep target hmatch
  have hprog := TRANSF
  have hsymbols := symbols_preserved hprog
  have hsenv := senv_preserved_eq hprog
  cases hstep with
  | exec_start_block stack f sp pc locs m block hcode =>
      cases hmatch with
      | @match_states_add_branch stack f sp pc locs m tf targetStack code hstack htrans hcov htail =>
          obtain ⟨continuation, hfind⟩ := find_label_lin _ _ _ _ htrans hcode (reach_of_code hcode hcov)
          have htail' : is_tail continuation tf.fn_code :=
            is_tail_lin_block _ _ _ (is_tail_find_label _ _ _ hfind)
          exact .inl ⟨_, (add_branch_correct S _ _ _ _ _ _ _ _ _ htrans htail hfind),
            @match_states.match_states_block _ stack f sp block locs m tf targetStack continuation
              hstack htrans (reach_successors hcode hcov) htail'⟩
      | @match_states_cond_taken stack f sp pc locs m tf targetStack cond args code hstack htrans hcov heval =>
          obtain ⟨continuation, hfind⟩ := find_label_lin _ _ _ _ htrans hcode (reach_of_code hcode hcov)
          have htail' : is_tail continuation tf.fn_code :=
            is_tail_lin_block _ _ _ (is_tail_find_label _ _ _ hfind)
          exact .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_Lcond_true _ _ _ _ _ _ _ _ _ _ _
              heval rfl hfind)),
            @match_states.match_states_block _ stack f sp block (LTL.undef_regs (Machregs.destroyed_by_cond cond) locs) m
              tf targetStack continuation hstack htrans
              (reach_successors hcode hcov) htail'⟩
      | @match_states_jumptable stack f sp pc locs m tf targetStack arg table code n hstack htrans hcov
          harg hnth =>
          obtain ⟨continuation, hfind⟩ := find_label_lin _ _ _ _ htrans hcode (reach_of_code hcode hcov)
          have htail' : is_tail continuation tf.fn_code :=
            is_tail_lin_block _ _ _ (is_tail_find_label _ _ _ hfind)
          exact .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_Ljumptable _ _ _ _ _ _ _ _ _ _ _ _
              harg hnth hfind rfl)),
            @match_states.match_states_block _ stack f sp block (LTL.undef_regs Machregs.destroyed_by_jumptable locs) m
              tf targetStack continuation hstack htrans
              (reach_successors hcode hcov) htail'⟩
  | exec_Lop stack f sp op args res block locs m value locs' heval hlocs =>
      cases hmatch with
      | @match_states_block stack f sp sourceBlock locs m tf targetStack code hstack htrans hsucc htail =>
          refine .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_Lop targetStack tf sp op args res
              (linearize_block block code) locs m value locs' ?_ hlocs)),
            @match_states.match_states_block _ stack f sp block locs' m tf targetStack code hstack htrans hsucc htail⟩
          rw [Op.eval_operation_preserved hsymbols]
          exact heval
  | exec_Lload stack f sp chunk addr args dst block locs m address value locs'
      haddr hload hlocs =>
      cases hmatch with
      | @match_states_block stack f sp sourceBlock locs m tf targetStack code hstack htrans hsucc htail =>
          refine .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_Lload targetStack tf sp chunk addr args dst
              (linearize_block block code) locs m address value locs'
              ?_ hload hlocs)),
            @match_states.match_states_block _ stack f sp block locs' m tf targetStack code hstack htrans hsucc htail⟩
          rw [Op.eval_addressing_preserved hsymbols]
          exact haddr
  | exec_Lgetstack stack f sp slot ofs ty dst block locs m locs' hlocs =>
      cases hmatch with
      | @match_states_block stack f sp sourceBlock locs m tf targetStack code hstack htrans hsucc htail =>
          exact .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_Lgetstack targetStack tf sp slot ofs ty dst
              (linearize_block block code) locs m locs' hlocs)),
            @match_states.match_states_block _ stack f sp block locs' m tf targetStack code hstack htrans hsucc htail⟩
  | exec_Lsetstack stack f sp src slot ofs ty block locs m locs' hlocs =>
      cases hmatch with
      | @match_states_block stack f sp sourceBlock locs m tf targetStack code hstack htrans hsucc htail =>
          exact .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_Lsetstack targetStack tf sp src slot ofs ty
              (linearize_block block code) locs m locs' hlocs)),
            @match_states.match_states_block _ stack f sp block locs' m tf targetStack code hstack htrans hsucc htail⟩
  | exec_Lstore stack f sp chunk addr args src block locs m address locs' m'
      haddr hstore hlocs =>
      cases hmatch with
      | @match_states_block stack f sp sourceBlock locs m tf targetStack code hstack htrans hsucc htail =>
          refine .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_Lstore targetStack tf sp chunk addr args src
              (linearize_block block code) locs m m' address locs' ?_ hstore hlocs)),
            @match_states.match_states_block _ stack f sp block locs' m' tf targetStack code hstack htrans hsucc htail⟩
          rw [Op.eval_addressing_preserved hsymbols]
          exact haddr
  | exec_Lcall stack f sp sig fn block locs m fd hfind hsig =>
      cases hmatch with
      | @match_states_block stack f sp sourceBlock locs m tf targetStack code hstack htrans hsucc htail =>
          obtain ⟨tfd, htfind, httrans⟩ := find_function_translated hprog _ _ _ hfind
          refine .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_Lcall _ _ _ _ _ _ _ _ _ htfind ?_)),
            @match_states.match_states_call _ _ _ _ _ _ _ (list_forall2_cons _ _ _ _ (@match_stackframes.match_stackframe_intro _ f sp block locs tf code htrans hsucc htail)
              hstack) httrans⟩
          rw [sig_preserved _ _ httrans]
          exact hsig.symm
  | exec_Ltailcall stack f stk sig fn block locs m fd locs' m'
      hlocs hfind hsig hfree =>
      cases hmatch with
      | @match_states_block stack f sp sourceBlock locs m tf targetStack code hstack htrans hsucc htail =>
          obtain ⟨tfd, htfind, httrans⟩ := find_function_translated hprog _ _ _ hfind
          have hparent := match_parent_locset _ _ hstack
          refine .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_Ltailcall targetStack tf stk sig fn code
              locs m locs' tfd m' ?_ ?_ ?_ ?_)),
            @match_states.match_states_call _ _ _ _ _ _ _ hstack httrans⟩
          · rw [hparent]
            exact hlocs
          · simpa [hlocs, hparent] using htfind
          · rw [sig_preserved _ _ httrans]
            exact hsig.symm
          · rw [stacksize_preserved _ _ htrans]
            exact hfree
  | exec_Lbuiltin stack f sp ef args res block locs m values t value locs' m'
      heval hcall hlocs =>
      cases hmatch with
      | @match_states_block stack f sp sourceBlock locs m tf targetStack code hstack htrans hsucc htail =>
          have heval' := Events.eval_builtin_args_preserved (symbols_preserved TRANSF) _ _ heval
          have hcall' : Events.external_call S ef tge
              values m t value m' := by
            rw [hsenv]
            exact hcall
          exact .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_Lbuiltin targetStack tf sp locs m ef args res
              (linearize_block block code) values t value locs' m'
              heval' hcall' hlocs)),
            @match_states.match_states_block _ stack f sp block locs' m' tf targetStack code hstack htrans hsucc htail⟩
  | exec_Lbranch stack f sp pc block locs m =>
      cases hmatch with
      | @match_states_block stack f sp sourceBlock locs m tf targetStack code hstack htrans hsucc htail =>
          exact .inr ⟨by simp [measure], rfl,
            @match_states.match_states_add_branch _ stack f sp pc locs m tf targetStack code hstack htrans
              (hsucc pc (by simp [LTL.successors_block])) htail⟩
  | exec_Lcond stack f sp cond args yes no block locs result pc locs' m heval hpc hlocs =>
      cases hmatch with
      | @match_states_block stack f sp sourceBlock locs m tf targetStack code hstack htrans hsucc htail =>
          have hcovYes : (reachable f) !! yes = true ∨ yes = 0 := hsucc yes (by simp [LTL.successors_block])
          have hcovNo : (reachable f) !! no = true ∨ no = 0 := hsucc no (by simp [LTL.successors_block])
          simp only [linearize_block]
          cases hstarts : starts_with yes code with
          | false =>
              simp only [hstarts, Bool.false_eq_true, if_false]
              cases result with
              | false =>
                  subst pc; subst locs'
                  exact .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_Lcond_false targetStack tf sp cond
                      args yes (add_branch no code) locs m
                      (LTL.undef_regs (Machregs.destroyed_by_cond cond) locs) heval rfl)),
                    @match_states.match_states_add_branch _ stack f sp no (LTL.undef_regs (Machregs.destroyed_by_cond cond) locs) m
                      tf targetStack code hstack htrans hcovNo htail⟩
              | true =>
                  subst pc; subst locs'
                  exact .inr ⟨by simp [measure], by first | rfl | trivial,
                    @match_states.match_states_cond_taken _ stack f sp yes locs m tf targetStack cond args
                      (add_branch no code) hstack htrans hcovYes heval⟩
          | true =>
              simp only [hstarts, if_true]
              have hneg := Op.eval_negate_condition cond (LTL.reglist locs args) m
              cases result with
              | false =>
                  subst pc; subst locs'
                  have hnegTrue : Op.eval_condition (Op.negate_condition cond)
                      (LTL.reglist locs args) m = some true := by
                    rw [hneg, heval]
                    rfl
                  exact .inr ⟨by simp [measure], by first | rfl | trivial,
                    @match_states.match_states_cond_taken _ stack f sp no locs m tf targetStack
                      (Op.negate_condition cond) args (add_branch yes code)
                      hstack htrans hcovNo hnegTrue⟩
              | true =>
                  subst pc; subst locs'
                  have hnegFalse : Op.eval_condition (Op.negate_condition cond)
                      (LTL.reglist locs args) m = some false := by
                    rw [hneg, heval]
                    rfl
                  exact .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_Lcond_false targetStack tf sp
                      (Op.negate_condition cond) args no (add_branch yes code) locs m
                      (LTL.undef_regs (Machregs.destroyed_by_cond cond) locs) hnegFalse rfl)),
                    @match_states.match_states_add_branch _ stack f sp yes (LTL.undef_regs (Machregs.destroyed_by_cond cond) locs) m
                      tf targetStack code hstack htrans hcovYes htail⟩
  | exec_Ljumptable stack f sp arg table block locs m n pc locs' harg hnth hlocs =>
      cases hmatch with
      | @match_states_block stack f sp sourceBlock locs m tf targetStack code hstack htrans hsucc htail =>
          subst locs'
          exact .inr ⟨by simp [measure], rfl,
            @match_states.match_states_jumptable _ stack f sp pc locs m tf targetStack arg table code n
              hstack htrans (hsucc pc (by
                simpa [LTL.successors_block] using list_nth_z_in _ _ _ hnth))
              harg hnth⟩
  | exec_Lreturn stack f stk block locs m m' hfree =>
      cases hmatch with
      | @match_states_block stack f sp sourceBlock locs m tf targetStack code hstack htrans hsucc htail =>
          have hparent := match_parent_locset _ _ hstack
          refine .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_Lreturn targetStack tf stk code locs m m' ?_)),
            ?_⟩
          rw [stacksize_preserved _ _ htrans]
          exact hfree
          simpa [hparent] using
            (@match_states.match_states_return _ stack
              (LTL.return_regs (LTL.parent_locset stack) locs) m' targetStack hstack)
  | exec_function_internal stack f locs m m' stk locs' halloc hlocs =>
      cases hmatch with
      | @match_states_call sourceStack sourceFd sourceLocs sourceMem targetFd targetStack
          hstack htrans =>
          simp only [transf_fundef, AST.transf_partial_fundef, Errors.res.map, Errors.bind] at htrans
          cases ht : transf_function enumerate_aux f with
          | Error message => rw [ht] at htrans; contradiction
          | OK tf =>
              rw [ht] at htrans
              cases htrans
              obtain ⟨nodes, henum, hsig, hstacksize, hcode⟩ := transf_function_inv ht
              subst locs'
              have htalloc : Mem.alloc m 0 tf.fn_stacksize = (m', stk) := by
                rw [hstacksize]
                exact halloc
              have htailEntry : is_tail (linearize_body f nodes) tf.fn_code := by
                rw [hcode]
                exact is_tail_into_add_branch _ _
              refine .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_function_internal targetStack tf locs
                  m (LTL.undef_regs Machregs.destroyed_at_function_entry (LTL.call_regs locs)) m' stk
                  htalloc rfl)), ?_⟩
              simpa [hcode] using
                (@match_states.match_states_add_branch _ stack f (.Vptr stk Ptrofs.zero) f.fn_entrypoint
                  (LTL.undef_regs Machregs.destroyed_at_function_entry (LTL.call_regs locs)) m'
                  tf targetStack (linearize_body f nodes) hstack ht
                  (reach_entrypoint f) htailEntry)
  | exec_function_external stack ef t args result locs m locs' m'
      hargs hcall hlocs =>
      cases hmatch with
      | @match_states_call sourceStack sourceFd sourceLocs sourceMem targetFd targetStack
          hstack htrans =>
          simp only [transf_fundef, AST.transf_partial_fundef] at htrans
          cases htrans
          have hcall' : Events.external_call S ef tge
              args m t result m' := by
            rw [hsenv]
            exact hcall
          exact .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_function_external _ _ _ _ _ _ _ _ _
              hargs hcall' hlocs)), @match_states.match_states_return _ _ _ _ _ hstack⟩
  | exec_return f sp callerLocs block stack locs m =>
      cases hmatch with
      | @match_states_return sourceStack sourceLocs sourceMem targetStack hstack =>
          cases hstack with
          | list_forall2_cons _ _ _ _ hframe htail =>
              cases hframe with
              | @match_stackframe_intro f sp block locs tf code htrans hsucc hcode =>
                  exact .inl ⟨_, (Smallstep.plus_one _ _ _ _ (.exec_return _ _ _ _ _ _ _)),
                    @match_states.match_states_block _ stack f sp block locs m tf _ code htail htrans hsucc hcode⟩


include TRANSF in
theorem transf_initial_states :
    ∀ st1, LTL.initial_state prog st1 →
    ∃ st2, Linear.initial_state tprog st2 ∧ match_states enumerate_aux st1 st2 := by
  intro st1 hsource
  cases hsource with
  | initial_state_intro block fd mem hmem hsymbol hfun hsig =>
      obtain ⟨tfd, htfun, htrans⟩ := function_ptr_translated TRANSF _ _ hfun
      have htmem : Genv.init_mem tprog = some mem := Genv.init_mem_transf_partial TRANSF _ hmem
      have htsymbol : Genv.find_symbol tge tprog.prog_main = some block := by
        rw [Linking.match_program_main TRANSF, symbols_preserved TRANSF]
        exact hsymbol
      have htsig : Linear.funsig tfd = AST.signature_main := by
        rw [sig_preserved _ _ htrans, hsig]
      exact ⟨state.Callstate [] tfd (Locations.Locmap.init .Vundef) mem,
        .initial_state_intro block tfd mem htmem htsymbol htfun htsig,
        .match_states_call list_forall2_nil htrans⟩

theorem transf_final_states :
    ∀ st1 st2 r,
    match_states enumerate_aux st1 st2 →
    LTL.final_state st1 r → Linear.final_state st2 r := by
  intro st1 st2 r hmatch hfinal
  cases hfinal with
  | final_state_intro locs mem _ hresult =>
      cases hmatch with
      | match_states_return hstack =>
          cases hstack
          exact .final_state_intro _ _ _ hresult

include TRANSF hS in
theorem transf_program_correct :
    Smallstep.forward_simulation (LTL.semantics S prog) (Linear.semantics S tprog) := by
  apply Smallstep.forward_simulation_star _ _ (senv_preserved TRANSF).2.1 (match_states enumerate_aux)
    (transf_initial_states TRANSF) transf_final_states measure
  intro s1 t s1' hstep s2 hmatch
  rcases transf_step_correct TRANSF S hS s1 t s1' hstep s2 hmatch with
    ⟨s2', hplus, hmatch'⟩ | hstutter
  · exact .inl ⟨s2', hplus, hmatch'⟩
  · exact .inr hstutter

end LINEARIZATION

end CompCert.Linearizeproof

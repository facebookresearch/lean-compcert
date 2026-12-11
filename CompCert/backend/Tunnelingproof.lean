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

import CompCert.backend.Tunneling
import CompCert.lean.support.ExtSpecProps
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 backend/Tunnelingproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Tunnelingproof

/-! Correctness proof for the branch tunneling optimization. -/

-- Rocq: From Coq Require Import FunInd.
-- Rocq: Require Import Coqlib Maps UnionFind.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Values Memory Events Globalenvs Smallstep.
-- Rocq: Require Import Op Locations LTL.
-- Rocq: Require Import Tunneling.
open CompCert.Coqlib CompCert.Maps CompCert.UnionFind CompCert.AST CompCert.Linking CompCert.Values
  CompCert.Events CompCert.Globalenvs CompCert.Smallstep CompCert.Op CompCert.Locations CompCert.LTL
  CompCert.Tunneling
open CompCert.Machregs CompCert.Conventions1

-- Lean: `Val.lessdef Vundef v` as a `simp` lemma, which the proofs below rely on.
attribute [local simp] Values.Val.lessdef_undef

def match_prog (p tp : LTL.program) :=
  Linking.match_program (fun _ctx f tf => tf = tunnel_fundef f) Eq p tp

theorem transf_program_match :
    ∀ p, match_prog p (tunnel_program p) := by
  intro p; exact Linking.match_transform_program tunnel_fundef p

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfTotalLink` (no declaration in
-- Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the instance is declared.
private instance TransfTunnelingLink : Linking.TransfLink match_prog :=
  Linking.TransfTotalLink tunnel_function

/-! # Properties of the branch map computed using union-find. -/

section BRANCH_MAP_CORRECT

variable (fn : LTL.function)

def measure_branch (u : U.t) (pc s : node) (f : node → Nat) : node → Nat :=
  fun x => if U.repr u s = pc then f x
           else if U.repr u x = pc then f x + f s + 1
           else f x

def measure_cond (u : U.t) (pc s1 s2 : node) (f : node → Nat) : node → Nat :=
  fun x => if U.repr u s1 = pc then f x
           else if U.repr u x = pc then f x + max (f s1) (f s2) + 1
           else f x

def branch_map_correct_1 (c : code) (u : U.t) (f : node → Nat) : Prop :=
  ∀ pc,
  match c ! pc with
  | some (.Lbranch s :: _b) =>
      U.repr u pc = pc ∨ (U.repr u pc = U.repr u s ∧ f s < f pc)
  | _ =>
      U.repr u pc = pc

def record_branch_correct :
    ∀ c u f pc b,
    branch_map_correct_1 (PTree.remove pc c) u f →
    (c ! pc) = some b →
    { f' // branch_map_correct_1 c (record_branch u pc b) f' } := by
  intro c u f pc b BMC GET1
  have PC : U.repr u pc = pc := by
    have := BMC pc; rw [PTree.grs] at this; exact this
  have DFL : branch_map_correct_1 c u f := by
    intro p
    by_cases hp : p = pc
    · subst p; rw [GET1]
      rcases b with _ | ⟨i, b⟩
      · exact PC
      · cases i <;> first | exact PC | exact .inl PC
    · have := BMC p; rw [PTree.gro _ _ _ hp] at this; exact this
  match b, GET1 with
  | [], _ => exact ⟨f, DFL⟩
  | .Lbranch s :: b, GET1 =>
      refine ⟨measure_branch u pc s f, ?_⟩
      intro p
      simp only [record_branch]
      by_cases hp : p = pc
      · subst p; rw [GET1]; simp only
        rw [U.repr_union_2 u pc s pc rfl, U.repr_union_3]
        unfold measure_branch
        by_cases hs : U.repr u s = pc
        · left; rw [hs]
        · right; refine ⟨rfl, ?_⟩; simp only [hs, if_false, PC, if_true]; omega
      · have hb := BMC p; rw [PTree.gro _ _ _ hp] at hb
        have P : U.repr u p = p → U.repr (U.union u pc s) p = p := by
          intro h; rw [U.repr_union_1 u pc s p (by rw [h, PC]; exact hp)]; exact h
        revert hb
        rcases c ! p with _ | ⟨_ | ⟨i, bb⟩⟩ <;> try exact P
        cases i <;> try exact P
        rename_i s0
        intro hb
        rcases hb with A | ⟨A, B⟩
        · exact .inl (P A)
        · right
          refine ⟨U.sameclass_union_2 u pc s p s0 A, ?_⟩
          unfold measure_branch
          by_cases hs : U.repr u s = pc
          · simp only [hs, if_true]; exact B
          · simp only [hs, if_false]
            rw [A]
            by_cases h0 : U.repr u s0 = pc <;> simp only [h0, if_true, if_false] <;> omega
  | .Lcond .. :: _, _ | .Lgetstack .. :: _, _ | .Lsetstack .. :: _, _ | .Lop .. :: _, _
  | .Lload .. :: _, _ | .Lstore .. :: _, _ | .Lcall .. :: _, _ | .Ltailcall .. :: _, _
  | .Lbuiltin .. :: _, _ | .Ljumptable .. :: _, _ | .Lreturn :: _, _ => exact ⟨f, DFL⟩

noncomputable def record_branches_correct :
    { f // branch_map_correct_1 fn.fn_code (record_branches fn) f } := by
  unfold record_branches
  apply PTree_Properties.fold_ind (P := fun m u => { f // branch_map_correct_1 m u f })
  · intro m EMPTY
    refine ⟨fun _ => 0, ?_⟩
    intro pc
    simp only [EMPTY]
    exact U.repr_empty pc
  · intro m u pc bb GET1 _ ⟨f, BMC⟩
    exact record_branch_correct m u f pc bb BMC GET1

def branch_map_correct_2 (c : code) (u : U.t) (f : node → Nat) : Prop :=
  ∀ pc,
  match fn.fn_code ! pc with
  | some (.Lbranch s :: _b) =>
      U.repr u pc = pc ∨ (U.repr u pc = U.repr u s ∧ f s < f pc)
  | some (.Lcond _cond _args s1 s2 :: _b) =>
      U.repr u pc = pc ∨ ((c ! pc) = none ∧ U.repr u pc = U.repr u s1 ∧ U.repr u pc = U.repr u s2 ∧
        f s1 < f pc ∧ f s2 < f pc)
  | _ =>
      U.repr u pc = pc

def record_cond_correct :
    ∀ c u changed f pc b,
    branch_map_correct_2 fn c u f →
    (fn.fn_code ! pc) = some b →
    (c ! pc) ≠ none →
    match record_cond (c, u, changed) pc b with
    | (c1, u1, _) => { f' // branch_map_correct_2 fn c1 u1 f' } := by
  intro c u changed f pc b BMC GET1 GET2
  have DFL : { f' // branch_map_correct_2 fn c u f' } := ⟨f, BMC⟩
  match b, GET1 with
  | [], _ => exact DFL
  | .Lcond cond args s1 s2 :: b, GET1 =>
      simp only [record_cond]
      by_cases e : U.repr u s1 = U.repr u s2
      · simp only [e, if_true]
        refine ⟨measure_cond u pc s1 s2 f, ?_⟩
        have PC : U.repr u pc = pc := by
          have := BMC pc; rw [GET1] at this
          rcases this with h | ⟨h, _⟩
          · exact h
          · exact absurd h GET2
        intro p
        by_cases hp : p = pc
        · subst p; rw [GET1]; simp only
          rw [U.repr_union_2 u pc s1 pc rfl]
          unfold measure_cond
          by_cases hs : U.repr u s1 = pc
          · left; rw [hs]
          · right
            refine ⟨PTree.grs _ _, U.repr_union_3 u pc s1 |>.symm, ?_, ?_, ?_⟩
            · rw [U.repr_union_1 u pc s1 s2 (by rw [← e, PC]; exact hs), ← e]
            · have := Nat.le_max_left (f s1) (f s2)
              simp only [hs, if_false, PC, if_true]; omega
            · have := Nat.le_max_right (f s1) (f s2)
              have hs2 : ¬ U.repr u s2 = pc := by rw [← e]; exact hs
              simp only [hs, hs2, if_false, PC, if_true]; omega
        · have P : U.repr u p = p → U.repr (U.union u pc s1) p = p := by
            intro h; rw [U.repr_union_1 u pc s1 p (by rw [h, PC]; exact hp)]; exact h
          have hb := BMC p
          revert hb
          rcases fn.fn_code ! p with _ | ⟨_ | ⟨i, bb⟩⟩ <;> try exact P
          cases i <;> try exact P
          · rename_i s0
            intro hb
            rcases hb with A | ⟨A, B⟩
            · exact .inl (P A)
            · right
              refine ⟨U.sameclass_union_2 u pc s1 p s0 A, ?_⟩
              unfold measure_cond
              by_cases hs : U.repr u s1 = pc
              · simp only [hs, if_true]; exact B
              · simp only [hs, if_false]
                rw [A]
                by_cases h0 : U.repr u s0 = pc <;> simp only [h0, if_true, if_false] <;> omega
          · rename_i cond' args' t1 t2
            intro hb
            rcases hb with A | ⟨A, B, C, D, E⟩
            · exact .inl (P A)
            · right
              refine ⟨by rw [PTree.gro _ _ _ hp]; exact A,
                U.sameclass_union_2 u pc s1 p t1 B, U.sameclass_union_2 u pc s1 p t2 C, ?_, ?_⟩
              · unfold measure_cond
                by_cases hs : U.repr u s1 = pc
                · simp only [hs, if_true]; exact D
                · simp only [hs, if_false]
                  rw [← B]
                  by_cases h0 : U.repr u p = pc <;> simp only [h0, if_true, if_false] <;> omega
              · unfold measure_cond
                by_cases hs : U.repr u s1 = pc
                · simp only [hs, if_true]; exact E
                · simp only [hs, if_false]
                  rw [← C]
                  by_cases h0 : U.repr u p = pc <;> simp only [h0, if_true, if_false] <;> omega
      · simp only [e, if_false]; exact DFL
  | .Lbranch .. :: _, _ | .Lgetstack .. :: _, _ | .Lsetstack .. :: _, _ | .Lop .. :: _, _
  | .Lload .. :: _, _ | .Lstore .. :: _, _ | .Lcall .. :: _, _ | .Ltailcall .. :: _, _
  | .Lbuiltin .. :: _, _ | .Ljumptable .. :: _, _ | .Lreturn :: _, _ => exact DFL

def code_compat (c : code) : Prop :=
  ∀ pc b, (c ! pc) = some b → (fn.fn_code ! pc) = some b

def code_invariant (c0 c1 c2 : code) : Prop :=
  ∀ pc, (c0 ! pc) = none → (c1 ! pc) = (c2 ! pc)

noncomputable def record_conds_1_correct :
    ∀ c u f,
    branch_map_correct_2 fn c u f →
    code_compat fn c →
    match record_conds_1 (c, u) with
    | (c', u', _) => code_compat fn c' ×' { f' // branch_map_correct_2 fn c' u' f' } := by
  intro c0 u0 f0 BMC0 COMPAT0
  unfold record_conds_1
  have REC := PTree_Properties.fold_ind record_cond
    (P := fun (cd : code) (st : code × U.t × Bool) =>
      code_compat fn st.1 ×' code_invariant cd st.1 c0 ×'
        { f // branch_map_correct_2 fn st.1 st.2.1 f })
    (c0, u0, false) c0
    (fun cd EMPTY => ⟨COMPAT0, fun _ _ => rfl, ⟨f0, BMC0⟩⟩)
    (by
      intro cd ⟨c, u, changed⟩ pc b GET1 GET2 ⟨COMPAT, INV, ⟨f, BMC⟩⟩
      have GET3 : (c ! pc) = some b := by
        rw [← GET2]; exact INV pc (PTree.grs _ _)
      refine ⟨?_, ?_, ?_⟩
      · unfold record_cond
        split
        · simp only
          split
          · intro p bb h
            simp only at h
            rw [PTree.grspec] at h
            split at h
            · exact absurd h (by simp)
            · exact COMPAT p bb h
          · exact COMPAT
        · exact COMPAT
      · have DFL : code_invariant cd c c0 := by
          intro p GET
          apply INV
          rw [PTree.gro _ _ _ (by intro h; subst h; rw [GET1] at GET; contradiction)]
          exact GET
        unfold record_cond
        split
        · simp only
          split
          · intro p GET
            simp only
            have hne : p ≠ pc := by intro h; subst h; rw [GET1] at GET; contradiction
            rw [PTree.gro _ _ _ hne]
            exact DFL p GET
          · exact DFL
        · exact DFL
      · exact record_cond_correct fn c u changed f pc b BMC
          (COMPAT pc b GET3) (by rw [GET3]; simp))
  exact ⟨REC.1, REC.2.2⟩

def branch_map_correct (u : U.t) (f : node → Nat) : Prop :=
  ∀ pc,
  match fn.fn_code ! pc with
  | some (.Lbranch s :: _b) =>
      U.repr u pc = pc ∨ (U.repr u pc = U.repr u s ∧ f s < f pc)
  | some (.Lcond _cond _args s1 s2 :: _b) =>
      U.repr u pc = pc ∨ (U.repr u pc = U.repr u s1 ∧ U.repr u pc = U.repr u s2 ∧ f s1 < f pc ∧ f s2 < f pc)
  | _ =>
      U.repr u pc = pc

-- Lean: the last case of Rocq's `record_conds_correct` (no `Lcond` removed any more).
private theorem branch_map_correct_of_2 {c : code} {u : U.t} {f : node → Nat}
    (BMC : branch_map_correct_2 fn c u f) : branch_map_correct fn u f := by
  intro pc
  have h := BMC pc
  revert h
  rcases fn.fn_code ! pc with _ | ⟨_ | ⟨i, b⟩⟩ <;> try exact id
  cases i <;> try exact id
  rintro (h | ⟨_, h⟩)
  · exact .inl h
  · exact .inr h

-- Lean: the two unfolding equations of `record_conds` (Rocq's `functional induction` cases).
private theorem record_conds_changed {cu : code × U.t} {c' : code} {u' : U.t}
    (h : record_conds_1 cu = (c', u', true)) : record_conds cu = record_conds (c', u') := by
  rw [record_conds]
  split
  rename_i c'' u'' ch heq
  rw [h] at heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  rfl

private theorem record_conds_unchanged {cu : code × U.t} {c' : code} {u' : U.t} {ch : Bool}
    (h : record_conds_1 cu = (c', u', ch)) (hc : ¬ ch = true) : record_conds cu = cu.2 := by
  rw [record_conds]
  split
  rename_i c'' u'' ch' heq
  rw [h] at heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  simp [hc]

-- Lean: Rocq proves this by functional induction on `record_conds`, whose Lean principle
-- `record_conds.induct` has a `Prop` motive: the function is built under `Nonempty` and extracted
-- with `Classical.choice`.
noncomputable def record_conds_correct :
    ∀ cu,
    { f // branch_map_correct_2 fn cu.1 cu.2 f } →
    code_compat fn cu.1 →
    { f // branch_map_correct fn (record_conds cu) f } := by
  intro cu0
  refine Classical.choice (record_conds.induct (motive := fun cu =>
    _root_.Nonempty ({ f // branch_map_correct_2 fn cu.1 cu.2 f } → code_compat fn cu.1 →
      { f // branch_map_correct fn (record_conds cu) f })) ?_ ?_ cu0)
  · intro ⟨c, u⟩ c' u' h ⟨IH⟩
    refine ⟨fun ⟨f, BMC⟩ COMPAT => ?_⟩
    have R := record_conds_1_correct fn c u f BMC COMPAT
    rw [h] at R
    rw [record_conds_changed h]
    exact IH R.2 R.1
  · intro ⟨c, u⟩ c' u' changed h hc
    refine ⟨fun ⟨f, BMC⟩ _ => ?_⟩
    rw [record_conds_unchanged h hc]
    exact ⟨f, branch_map_correct_of_2 fn BMC⟩

noncomputable def record_gotos_correct_1 :
    { f // branch_map_correct fn (record_gotos fn) f } := by
  apply record_conds_correct fn (fn.fn_code, record_branches fn)
  · refine ⟨(record_branches_correct fn).1, ?_⟩
    have H := (record_branches_correct fn).2
    intro pc
    have h := H pc
    revert h
    simp only
    rcases fn.fn_code ! pc with _ | ⟨_ | ⟨i, b⟩⟩ <;> try exact id
    cases i <;> try exact id
    exact .inl
  · intro _ _ h; exact h

def branch_target (pc : node) : node :=
  U.repr (record_gotos fn) pc

noncomputable def count_gotos (pc : node) : Nat :=
  (record_gotos_correct_1 fn).1 pc

theorem record_gotos_correct :
    ∀ pc,
    match fn.fn_code ! pc with
    | some (.Lbranch s :: _b) =>
        branch_target fn pc = pc ∨
        (branch_target fn pc = branch_target fn s ∧ count_gotos fn s < count_gotos fn pc)
    | some (.Lcond _cond _args s1 s2 :: _b) =>
        branch_target fn pc = pc ∨
        (branch_target fn pc = branch_target fn s1 ∧ branch_target fn pc = branch_target fn s2
         ∧ count_gotos fn s1 < count_gotos fn pc ∧ count_gotos fn s2 < count_gotos fn pc)
    | _ =>
        branch_target fn pc = pc :=
  (record_gotos_correct_1 fn).2

end BRANCH_MAP_CORRECT

/-! # Preservation of semantics -/

section PRESERVATION

variable {prog tprog : LTL.program}
variable (TRANSL : match_prog prog tprog)

local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

-- Lean: the port's semantics take the external-call specification `S` and its properties `hS`.
variable (S : ExtSpec) (hS : S.Properties)

include TRANSL in
theorem functions_translated :
    ∀ v f,
    Genv.find_funct ge v = some f →
    Genv.find_funct tge v = some (tunnel_fundef f) :=
  Globalenvs.Genv.find_funct_transf TRANSL

include TRANSL in
theorem function_ptr_translated :
    ∀ v f,
    Genv.find_funct_ptr ge v = some f →
    Genv.find_funct_ptr tge v = some (tunnel_fundef f) :=
  Globalenvs.Genv.find_funct_ptr_transf TRANSL

include TRANSL in
theorem symbols_preserved :
    ∀ id,
    Genv.find_symbol tge id = Genv.find_symbol ge id :=
  Globalenvs.Genv.find_symbol_transf TRANSL

include TRANSL in
theorem senv_preserved :
    Globalenvs.Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Globalenvs.Genv.senv_transf TRANSL

include TRANSL in
private theorem senv_preserved_eq :
    Genv.to_senv tge = Genv.to_senv ge :=
  SenvEq.senv_eq_of_equiv (senv_preserved TRANSL) (Genv.globalenvs_match TRANSL).mge_next

@[simp] theorem sig_preserved :
    ∀ f, LTL.funsig (tunnel_fundef f) = LTL.funsig f := by
  intro f
  cases f <;> rfl

/-! The proof of semantic preservation is a simulation argument
  based on diagrams of the following form:
<<
           st1 --------------- st2
            |                   |
           t|                  ?|t
            |                   |
            v                   v
           st1'--------------- st2'
>>
  The `match_states` predicate, defined below, captures the precondition
  between states `st1` and `st2`, as well as the postcondition between
  `st1'` and `st2'`.  One transition in the source code (left) can correspond
  to zero or one transition in the transformed code (right).  The
  "zero transition" case occurs when executing a `Lgoto` instruction
  in the source code that has been removed by tunneling.

  In the definition of `match_states`, what changes between the original and
  transformed codes is mainly the control-flow
  (in particular, the current program point `pc`), but also some values
  and memory states, since some `Vundef` values can become more defined
  as a consequence of eliminating useless `Lcond` instructions. -/

def tunneled_block (f : LTL.function) (b : bblock) :=
  tunnel_block (record_gotos f) b

def tunneled_code (f : LTL.function) :=
  PTree.map1 (tunneled_block f) f.fn_code

-- Lean: the code of the tunneled function (Rocq: `PTree.gmap1` inline).
private theorem tunnel_function_code {f : LTL.function} {pc : node} {block : bblock}
    (h : (f.fn_code ! pc) = some block) :
    ((tunnel_function f).fn_code ! pc) = some (tunneled_block f block) := by
  simp only [tunnel_function, PTree.gmap1, h]
  rfl

def locmap_lessdef (ls1 ls2 : locset) : Prop :=
  ∀ l, Values.Val.lessdef (ls1 l) (ls2 l)

inductive match_stackframes : LTL.stackframe → LTL.stackframe → Prop where
  | match_stackframes_intro {f sp ls0 bb tls0} :
      locmap_lessdef ls0 tls0 →
      match_stackframes
         ⟨f, sp, ls0, bb⟩
         ⟨tunnel_function f, sp, tls0, tunneled_block f bb⟩

inductive match_states : LTL.state → LTL.state → Prop where
  | match_states_intro {s f sp pc ls m ts tls tm}
        (STK : list_forall2 match_stackframes s ts)
        (LS : locmap_lessdef ls tls)
        (MEM : Mem.«extends» m tm) :
      match_states (.State s f sp pc ls m)
                   (.State ts (tunnel_function f) sp (branch_target f pc) tls tm)
  | match_states_block {s f sp bb ls m ts tls tm}
        (STK : list_forall2 match_stackframes s ts)
        (LS : locmap_lessdef ls tls)
        (MEM : Mem.«extends» m tm) :
      match_states (.Block s f sp bb ls m)
                   (.Block ts (tunnel_function f) sp (tunneled_block f bb) tls tm)
  | match_states_interm_branch {s f sp pc bb ls m ts tls tm}
        (STK : list_forall2 match_stackframes s ts)
        (LS : locmap_lessdef ls tls)
        (MEM : Mem.«extends» m tm) :
      match_states (.Block s f sp (.Lbranch pc :: bb) ls m)
                   (.State ts (tunnel_function f) sp (branch_target f pc) tls tm)
  | match_states_interm_cond {s f sp cond args pc1 pc2 bb ls m ts tls tm}
        (STK : list_forall2 match_stackframes s ts)
        (LS : locmap_lessdef ls tls)
        (MEM : Mem.«extends» m tm)
        (SAME : branch_target f pc1 = branch_target f pc2) :
      match_states (.Block s f sp (.Lcond cond args pc1 pc2 :: bb) ls m)
                   (.State ts (tunnel_function f) sp (branch_target f pc1) tls tm)
  | match_states_call {s f ls m ts tls tm}
        (STK : list_forall2 match_stackframes s ts)
        (LS : locmap_lessdef ls tls)
        (MEM : Mem.«extends» m tm) :
      match_states (.Callstate s f ls m)
                   (.Callstate ts (tunnel_fundef f) tls tm)
  | match_states_return {s ls m ts tls tm}
        (STK : list_forall2 match_stackframes s ts)
        (LS : locmap_lessdef ls tls)
        (MEM : Mem.«extends» m tm) :
      match_states (.Returnstate s ls m)
                   (.Returnstate ts tls tm)

/-! Properties of `locmap_lessdef` -/

-- Lean: defined values are preserved by `Val.lessdef`.
private theorem lessdef_eq_of_defined {v tv : Values.val} (h : Values.Val.lessdef v tv)
    (hne : v ≠ .Vundef) : v = tv := by
  cases h with
  | lessdef_refl => rfl
  | lessdef_undef => contradiction

theorem reglist_lessdef :
    ∀ rl ls1 ls2,
    locmap_lessdef ls1 ls2 → Values.Val.lessdef_list (LTL.reglist ls1 rl) (LTL.reglist ls2 rl) := by
  intro rl ls1 ls2 h
  induction rl with
  | nil => exact .lessdef_list_nil
  | cons reg regs ih => exact .lessdef_list_cons (h (.R reg)) ih

theorem locmap_set_lessdef :
    ∀ ls1 ls2 v1 v2 l,
    locmap_lessdef ls1 ls2 → Values.Val.lessdef v1 v2 →
    locmap_lessdef (Locations.Locmap.set l v1 ls1) (Locations.Locmap.set l v2 ls2) := by
  intro source target v tv loc hm hv other
  by_cases heq : loc = other
  · subst other
    cases loc with
    | R => simpa [Locations.Locmap.gss] using hv
    | S slot ofs ty =>
        rw [Locations.Locmap.gss, Locations.Locmap.gss]
        exact Values.Val.load_result_lessdef _ _ _ hv
  · by_cases hdiff : Locations.Loc.diff loc other
    · rw [Locations.Locmap.gso _ _ _ _ hdiff, Locations.Locmap.gso _ _ _ _ hdiff]
      exact hm other
    · simp [Locations.Locmap.set, heq, hdiff]

theorem locmap_set_undef_lessdef :
    ∀ ls1 ls2 l,
    locmap_lessdef ls1 ls2 → locmap_lessdef (Locations.Locmap.set l .Vundef ls1) ls2 := by
  intro source target loc h other
  by_cases heq : loc = other
  · subst other
    cases loc with
    | R => simp [Locations.Locmap.gss]
    | S slot ofs ty =>
        rw [Locations.Locmap.gss]
        change Values.Val.lessdef (Values.Val.load_result (AST.chunk_of_type ty) .Vundef) _
        have hu : Values.Val.load_result (AST.chunk_of_type ty) .Vundef = .Vundef := by
          cases ty <;> rfl
        rw [hu]
        exact .lessdef_undef _
  · by_cases hdiff : Locations.Loc.diff loc other
    · rw [Locations.Locmap.gso _ _ _ _ hdiff]
      exact h other
    · simp [Locations.Locmap.set, heq, hdiff]

theorem locmap_undef_regs_lessdef :
    ∀ rl ls1 ls2,
    locmap_lessdef ls1 ls2 → locmap_lessdef (LTL.undef_regs rl ls1) (LTL.undef_regs rl ls2) := by
  intro rl
  induction rl with
  | nil => intro _ _ h; exact h
  | cons reg regs ih =>
      intro _ _ h; exact locmap_set_lessdef _ _ _ _ _ (ih _ _ h) (.lessdef_refl _)

theorem locmap_undef_regs_lessdef_1 :
    ∀ rl ls1 ls2,
    locmap_lessdef ls1 ls2 → locmap_lessdef (LTL.undef_regs rl ls1) ls2 := by
  intro rl
  induction rl with
  | nil => intro _ _ h; exact h
  | cons reg regs ih => intro _ _ h; exact locmap_set_undef_lessdef _ _ _ (ih _ _ h)

/-
Lemma locmap_undef_lessdef:
  forall ll ls1 ls2,
  locmap_lessdef ls1 ls2 -> locmap_lessdef (Locmap.undef ll ls1) (Locmap.undef ll ls2).
Proof.
  induction ll as [ | l ll]; intros; simpl. auto. apply IHll. apply locmap_set_lessdef; auto.
Qed.

Lemma locmap_undef_lessdef_1:
  forall ll ls1 ls2,
  locmap_lessdef ls1 ls2 -> locmap_lessdef (Locmap.undef ll ls1) ls2.
Proof.
  induction ll as [ | l ll]; intros; simpl. auto. apply IHll. apply locmap_set_undef_lessdef; auto.
Qed.
-/

theorem locmap_getpair_lessdef :
    ∀ p ls1 ls2,
    locmap_lessdef ls1 ls2 → Values.Val.lessdef (Locations.Locmap.getpair p ls1) (Locations.Locmap.getpair p ls2) := by
  intro pair source target h
  cases pair with
  | One loc => exact h loc
  | Twolong hi lo => exact Values.Val.longofwords_lessdef _ _ _ _ (h hi) (h lo)

theorem locmap_getpairs_lessdef :
    ∀ (pl : List (AST.rpair Locations.loc)) ls1 ls2,
    locmap_lessdef ls1 ls2 →
    Values.Val.lessdef_list (pl.map (fun p => Locations.Locmap.getpair p ls1)) (pl.map (fun p => Locations.Locmap.getpair p ls2)) := by
  intro pairs source target h
  induction pairs with
  | nil => exact .lessdef_list_nil
  | cons pair pairs ih => exact .lessdef_list_cons (locmap_getpair_lessdef pair _ _ h) ih

theorem locmap_setpair_lessdef :
    ∀ p ls1 ls2 v1 v2,
    locmap_lessdef ls1 ls2 → Values.Val.lessdef v1 v2 →
    locmap_lessdef (Locations.Locmap.setpair p v1 ls1) (Locations.Locmap.setpair p v2 ls2) := by
  intro pair source target v tv hm hv
  cases pair with
  | One reg => exact locmap_set_lessdef _ _ _ _ _ hm hv
  | Twolong hi lo =>
      apply locmap_set_lessdef
      · exact locmap_set_lessdef _ _ _ _ _ hm (Values.Val.hiword_lessdef _ _ hv)
      · exact Values.Val.loword_lessdef _ _ hv

theorem locmap_setres_lessdef :
    ∀ res ls1 ls2 v1 v2,
    locmap_lessdef ls1 ls2 → Values.Val.lessdef v1 v2 →
    locmap_lessdef (Locations.Locmap.setres res v1 ls1) (Locations.Locmap.setres res v2 ls2) := by
  intro res
  induction res with
  | BR reg => intro _ _ _ _ hm hv; exact locmap_set_lessdef _ _ _ _ _ hm hv
  | BR_none => intro _ _ _ _ hm _; exact hm
  | BR_splitlong hi lo ihHi ihLo =>
      intro _ _ _ _ hm hv
      exact ihLo _ _ _ _ (ihHi _ _ _ _ hm (Values.Val.hiword_lessdef _ _ hv)) (Values.Val.loword_lessdef _ _ hv)

theorem locmap_undef_caller_save_regs_lessdef :
    ∀ ls1 ls2,
    locmap_lessdef ls1 ls2 →
    locmap_lessdef (LTL.undef_caller_save_regs ls1) (LTL.undef_caller_save_regs ls2) := by
  intro source target h loc
  cases loc with
  | R reg => simp only [LTL.undef_caller_save_regs]; split <;> first | exact h _ | constructor
  | S slot ofs ty => cases slot <;> simp [LTL.undef_caller_save_regs] <;> exact h _

include TRANSL in
theorem find_function_translated :
    ∀ ros ls tls fd,
    locmap_lessdef ls tls →
    LTL.find_function ge ros ls = some fd →
    LTL.find_function tge ros tls = some (tunnel_fundef fd) := by
  intro fn locs targetLocs fd hlocs hfind
  cases fn with
  | inr id =>
      simp only [LTL.find_function] at hfind ⊢
      rw [symbols_preserved TRANSL id]
      cases hs : Genv.find_symbol ge id with
      | none => simp [hs] at hfind
      | some block =>
          rw [hs] at hfind
          exact function_ptr_translated TRANSL _ _ hfind
  | inl reg =>
      simp only [LTL.find_function] at hfind ⊢
      have hv := hlocs (.R reg)
      cases hs : locs (.R reg) with
      | Vundef => simp [Genv.find_funct, hs] at hfind
      | Vint n => simp [Genv.find_funct, hs] at hfind
      | Vlong n => simp [Genv.find_funct, hs] at hfind
      | Vfloat f => simp [Genv.find_funct, hs] at hfind
      | Vsingle f => simp [Genv.find_funct, hs] at hfind
      | Vptr block ofs =>
          rw [hs] at hfind
          have ht : targetLocs (.R reg) = .Vptr block ofs :=
            (lessdef_eq_of_defined hv (by simp [hs])).symm.trans hs
          rw [ht]
          exact functions_translated TRANSL _ _ hfind

theorem call_regs_lessdef :
    ∀ ls1 ls2, locmap_lessdef ls1 ls2 → locmap_lessdef (LTL.call_regs ls1) (LTL.call_regs ls2) := by
  intro source target h loc
  cases loc with
  | R reg => exact h (.R reg)
  | S slot ofs ty => cases slot <;> simp [LTL.call_regs] <;> exact h _

theorem return_regs_lessdef :
    ∀ caller1 callee1 caller2 callee2,
    locmap_lessdef caller1 caller2 →
    locmap_lessdef callee1 callee2 →
    locmap_lessdef (LTL.return_regs caller1 callee1) (LTL.return_regs caller2 callee2) := by
  intro caller callee tcaller tcallee hc hv loc
  cases loc with
  | R reg => simp only [LTL.return_regs]; split <;> first | exact hc _ | exact hv _
  | S slot ofs ty => cases slot <;> simp [LTL.return_regs] <;> exact hc _

/-! To preserve non-terminating behaviours, we show that the transformed
  code cannot take an infinity of "zero transition" cases.
  We use the following `measure` function over source states,
  which decreases strictly in the "zero transition" case. -/

noncomputable def measure (st : LTL.state) : Nat :=
  match st with
  | .State _s f _sp pc _ls _m => count_gotos f pc * 2
  | .Block _s f _sp (.Lbranch pc :: _) _ls _m => count_gotos f pc * 2 + 1
  | .Block _s f _sp (.Lcond _ _ pc1 pc2 :: _) _ls _m => max (count_gotos f pc1) (count_gotos f pc2) * 2 + 1
  | .Block _s _f _sp _bb _ls _m => 0
  | .Callstate _s _f _ls _m => 0
  | .Returnstate _s _ls _m => 0

theorem match_parent_locset :
    ∀ s ts,
    list_forall2 match_stackframes s ts →
    locmap_lessdef (LTL.parent_locset s) (LTL.parent_locset ts) := by
  intro s ts h
  cases h with
  | list_forall2_nil => intro loc; exact .lessdef_refl _
  | list_forall2_cons _ _ _ _ hframe _ => cases hframe; assumption

-- Lean: the conclusion of `tunnel_step_correct`, for the per-instruction lemmas below (Rocq's
-- proof is one induction; the Lean proof dispatches to one lemma per rule of `LTL.step`).
private def StepSimulationResult (S : ExtSpec) (_sourceGe targetGe : LTL.genv)
    (source : LTL.state) (trace : Events.trace) (source' target : LTL.state) : Prop :=
  (∃ target', LTL.step S targetGe target trace target' ∧ match_states source' target') ∨
  (measure source' < measure source ∧ trace = Events.E0 ∧ match_states source' target)

private theorem startBlock (S : ExtSpec) {sourceGe targetGe : LTL.genv}
    {stack f sp pc locs mem block target}
    (hcode : f.fn_code.get pc = some block)
    (hmatch : match_states (.State stack f sp pc locs mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.State stack f sp pc locs mem) [] (.Block stack f sp block locs mem) target := by
  cases hmatch with
  | @match_states_intro stack f sp pc locs mem targetStack targetLocs targetMem hstack hlocs hmem =>
      have normal (heq : branch_target f pc = pc) :
          StepSimulationResult S sourceGe targetGe
            (.State stack f sp pc locs mem) [] (.Block stack f sp block locs mem)
            (.State targetStack (tunnel_function f) sp (branch_target f pc)
              targetLocs targetMem) := by
        refine .inl ⟨_, ?_, @match_states.match_states_block _ _ _ _ _ _ _ _ _ hstack hlocs hmem⟩
        rw [heq]
        exact .exec_start_block _ _ _ _ _ _ _ (tunnel_function_code hcode)
      have hcorrect := record_gotos_correct f pc
      rw [hcode] at hcorrect
      cases block with
      | nil => exact normal hcorrect
      | cons instr tail =>
          cases instr <;> try { exact normal hcorrect }
          case Lbranch succ =>
            rcases hcorrect with hcanon | ⟨htarget, hlt⟩
            · exact normal hcanon
            · refine .inr ⟨?_, rfl, ?_⟩
              · simp [measure]
                omega
              · rw [htarget]
                exact @match_states.match_states_interm_branch _ _ _ _ _ _ _ _ _ _ hstack hlocs hmem
          case Lcond cond args yes no =>
            rcases hcorrect with hcanon | ⟨hy, hn, hly, hln⟩
            · exact normal hcanon
            · refine .inr ⟨?_, rfl, ?_⟩
              · simp [measure]
                omega
              · rw [hy]
                exact @match_states.match_states_interm_cond _ _ _ _ _ _ _ _ _ _ _ _ _
                  hstack hlocs hmem (hy.symm.trans hn)

private theorem stepOp (S : ExtSpec) {p tp : LTL.program} (hprog : match_prog p tp)
    {stack f sp op args res block locs mem value locs' target}
    (heval : Op.eval_operation (Genv.globalenv p) sp op (LTL.reglist locs args) mem = some value)
    (hlocs' : locs' = Locations.Locmap.set (.R res) value (LTL.undef_regs (destroyed_by_op op) locs))
    (hmatch : match_states (.Block stack f sp (.Lop op args res :: block) locs mem) target) :
    StepSimulationResult S (Genv.globalenv p) (Genv.globalenv tp)
      (.Block stack f sp (.Lop op args res :: block) locs mem) []
      (.Block stack f sp block locs' mem) target := by
  cases hmatch with
  | @match_states_block _ _ _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      obtain ⟨targetValue, hteval, hvalue⟩ :=
        Op.eval_operation_lessdef _ _ _ _ _ _ _ _ (reglist_lessdef args _ _ hlocs) hmem heval
      rw [← Op.eval_operation_preserved (symbols_preserved hprog) sp op _ targetMem] at hteval
      subst locs'
      have htstep := LTL.step.exec_Lop (S := S) («ge» := Genv.globalenv tp)
        targetStack (tunnel_function f) sp op args res
        (tunnel_block (record_gotos f) block) targetLocs targetMem targetValue
        (Locations.Locmap.set (.R res) targetValue
          (LTL.undef_regs (destroyed_by_op op) targetLocs)) hteval rfl
      let target' : LTL.state := .Block targetStack (tunnel_function f) sp
        (tunnel_block (record_gotos f) block)
        (Locations.Locmap.set (.R res) targetValue
          (LTL.undef_regs (destroyed_by_op op) targetLocs)) targetMem
      refine .inl ⟨target', ?_, ?_⟩
      · simpa [target', tunneled_block, tunnel_block, tunnel_instr, Events.E0] using htstep
      simpa [target', tunneled_block, tunnel_block, tunnel_instr] using
        (@match_states.match_states_block stack f sp block
          (Locations.Locmap.set (.R res) value (LTL.undef_regs (destroyed_by_op op) locs)) mem
          targetStack
          (Locations.Locmap.set (.R res) targetValue (LTL.undef_regs (destroyed_by_op op) targetLocs))
          targetMem hstack
          (locmap_set_lessdef _ _ _ _ _ (locmap_undef_regs_lessdef _ _ _ hlocs) hvalue) hmem)

private theorem stepLoad (S : ExtSpec) {p tp : LTL.program} (hprog : match_prog p tp)
    {stack f sp chunk addr args dst block locs mem address value locs' target}
    (haddr : Op.eval_addressing (Genv.globalenv p) sp addr (LTL.reglist locs args) = some address)
    (hload : Mem.loadv chunk mem address = some value)
    (hlocs' : locs' = Locations.Locmap.set (.R dst) value (LTL.undef_regs (destroyed_by_load chunk addr) locs))
    (hmatch : match_states (.Block stack f sp (.Lload chunk addr args dst :: block) locs mem) target) :
    StepSimulationResult S (Genv.globalenv p) (Genv.globalenv tp)
      (.Block stack f sp (.Lload chunk addr args dst :: block) locs mem) []
      (.Block stack f sp block locs' mem) target := by
  cases hmatch with
  | @match_states_block _ _ _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      obtain ⟨targetAddress, htaddr, haddress⟩ :=
        Op.eval_addressing_lessdef _ _ _ _ _ _ (reglist_lessdef args _ _ hlocs) haddr
      rw [← Op.eval_addressing_preserved (symbols_preserved hprog) sp addr _] at htaddr
      obtain ⟨targetValue, htload, hvalue⟩ := Mem.loadv_extends _ _ _ _ _ _ hmem hload haddress
      subst locs'
      have htstep := LTL.step.exec_Lload (S := S) («ge» := Genv.globalenv tp)
        targetStack (tunnel_function f) sp chunk addr args dst
        (tunnel_block (record_gotos f) block) targetLocs targetMem targetAddress
        targetValue
        (Locations.Locmap.set (.R dst) targetValue
          (LTL.undef_regs (destroyed_by_load chunk addr) targetLocs))
        htaddr htload rfl
      let target' : LTL.state := .Block targetStack (tunnel_function f) sp
        (tunnel_block (record_gotos f) block)
        (Locations.Locmap.set (.R dst) targetValue
          (LTL.undef_regs (destroyed_by_load chunk addr) targetLocs)) targetMem
      refine .inl ⟨target', ?_, ?_⟩
      · simpa [target', tunneled_block, tunnel_block, tunnel_instr, Events.E0] using htstep
      simpa [target', tunneled_block, tunnel_block, tunnel_instr] using
        (@match_states.match_states_block stack f sp block
          (Locations.Locmap.set (.R dst) value (LTL.undef_regs (destroyed_by_load chunk addr) locs)) mem
          targetStack
          (Locations.Locmap.set (.R dst) targetValue
            (LTL.undef_regs (destroyed_by_load chunk addr) targetLocs)) targetMem
          hstack (locmap_set_lessdef _ _ _ _ _ (locmap_undef_regs_lessdef _ _ _ hlocs) hvalue) hmem)

private theorem stepGetstack (S : ExtSpec) {sourceGe targetGe : LTL.genv}
    {stack f sp slot ofs ty dst block locs mem locs' target}
    (hlocs' : locs' = Locations.Locmap.set (.R dst) (locs (.S slot ofs ty))
      (LTL.undef_regs (LTL.destroyed_by_getstack slot) locs))
    (hmatch : match_states
      (.Block stack f sp (.Lgetstack slot ofs ty dst :: block) locs mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.Block stack f sp (.Lgetstack slot ofs ty dst :: block) locs mem) []
      (.Block stack f sp block locs' mem) target := by
  cases hmatch with
  | @match_states_block _ _ _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      subst locs'
      have htstep := LTL.step.exec_Lgetstack (S := S) («ge» := targetGe)
        targetStack (tunnel_function f) sp slot ofs ty dst
        (tunnel_block (record_gotos f) block) targetLocs targetMem
        (Locations.Locmap.set (.R dst) (targetLocs (.S slot ofs ty))
          (LTL.undef_regs (LTL.destroyed_by_getstack slot) targetLocs)) rfl
      let target' : LTL.state := .Block targetStack (tunnel_function f) sp
        (tunnel_block (record_gotos f) block)
        (Locations.Locmap.set (.R dst) (targetLocs (.S slot ofs ty))
          (LTL.undef_regs (LTL.destroyed_by_getstack slot) targetLocs)) targetMem
      refine .inl ⟨target', ?_, ?_⟩
      · simpa [target', tunneled_block, tunnel_block, tunnel_instr, Events.E0] using htstep
      simpa [target', tunneled_block, tunnel_block, tunnel_instr] using
        (@match_states.match_states_block stack f sp block _ mem targetStack _ targetMem hstack
          (locmap_set_lessdef _ _ _ _ _ (locmap_undef_regs_lessdef _ _ _ hlocs) (hlocs (.S slot ofs ty))) hmem)

private theorem stepSetstack (S : ExtSpec) {sourceGe targetGe : LTL.genv}
    {stack f sp src slot ofs ty block locs mem locs' target}
    (hlocs' : locs' = Locations.Locmap.set (.S slot ofs ty) (locs (.R src))
      (LTL.undef_regs (destroyed_by_setstack ty) locs))
    (hmatch : match_states
      (.Block stack f sp (.Lsetstack src slot ofs ty :: block) locs mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.Block stack f sp (.Lsetstack src slot ofs ty :: block) locs mem) []
      (.Block stack f sp block locs' mem) target := by
  cases hmatch with
  | @match_states_block _ _ _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      subst locs'
      have htstep := LTL.step.exec_Lsetstack (S := S) («ge» := targetGe)
        targetStack (tunnel_function f) sp src slot ofs ty
        (tunnel_block (record_gotos f) block) targetLocs targetMem
        (Locations.Locmap.set (.S slot ofs ty) (targetLocs (.R src))
          (LTL.undef_regs (destroyed_by_setstack ty) targetLocs)) rfl
      let target' : LTL.state := .Block targetStack (tunnel_function f) sp
        (tunnel_block (record_gotos f) block)
        (Locations.Locmap.set (.S slot ofs ty) (targetLocs (.R src))
          (LTL.undef_regs (destroyed_by_setstack ty) targetLocs)) targetMem
      refine .inl ⟨target', ?_, ?_⟩
      · simpa [target', tunneled_block, tunnel_block, tunnel_instr, Events.E0] using htstep
      simpa [target', tunneled_block, tunnel_block, tunnel_instr] using
        (@match_states.match_states_block stack f sp block _ mem targetStack _ targetMem hstack
          (locmap_set_lessdef _ _ _ _ _ (locmap_undef_regs_lessdef _ _ _ hlocs) (hlocs (.R src))) hmem)

private theorem stepStore (S : ExtSpec) {p tp : LTL.program} (hprog : match_prog p tp)
    {stack f sp chunk addr args src block locs mem address locs' mem' target}
    (haddr : Op.eval_addressing (Genv.globalenv p) sp addr (LTL.reglist locs args) = some address)
    (hstore : Mem.storev chunk mem address (locs (.R src)) = some mem')
    (hlocs' : locs' = LTL.undef_regs (destroyed_by_store chunk addr) locs)
    (hmatch : match_states
      (.Block stack f sp (.Lstore chunk addr args src :: block) locs mem) target) :
    StepSimulationResult S (Genv.globalenv p) (Genv.globalenv tp)
      (.Block stack f sp (.Lstore chunk addr args src :: block) locs mem) []
      (.Block stack f sp block locs' mem') target := by
  cases hmatch with
  | @match_states_block _ _ _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      obtain ⟨targetAddress, htaddr, haddress⟩ :=
        Op.eval_addressing_lessdef _ _ _ _ _ _ (reglist_lessdef args _ _ hlocs) haddr
      rw [← Op.eval_addressing_preserved (symbols_preserved hprog) sp addr _] at htaddr
      obtain ⟨targetMem', htstore, hmem'⟩ :=
        Mem.storev_extends _ _ _ _ _ _ _ _ hmem hstore haddress (hlocs (.R src))
      subst locs'
      let target' : LTL.state := .Block targetStack (tunnel_function f) sp
        (tunnel_block (record_gotos f) block)
        (LTL.undef_regs (destroyed_by_store chunk addr) targetLocs) targetMem'
      have htstep := LTL.step.exec_Lstore (S := S) («ge» := Genv.globalenv tp)
        targetStack (tunnel_function f) sp chunk addr args src
        (tunnel_block (record_gotos f) block) targetLocs targetMem targetAddress
        (LTL.undef_regs (destroyed_by_store chunk addr) targetLocs) targetMem'
        htaddr htstore rfl
      refine .inl ⟨target', ?_, ?_⟩
      · simpa [target', tunneled_block, tunnel_block, tunnel_instr, Events.E0] using htstep
      simpa [target', tunneled_block, tunnel_block, tunnel_instr] using
        (@match_states.match_states_block stack f sp block
          (LTL.undef_regs (destroyed_by_store chunk addr) locs) mem'
          targetStack (LTL.undef_regs (destroyed_by_store chunk addr) targetLocs)
          targetMem' hstack (locmap_undef_regs_lessdef _ _ _ hlocs) hmem')

private theorem stepCall (S : ExtSpec) {p tp : LTL.program} (hprog : match_prog p tp)
    {stack f sp sig fn block locs mem fd target}
    (hfind : LTL.find_function (Genv.globalenv p) fn locs = some fd)
    (hsig : LTL.funsig fd = sig)
    (hmatch : match_states (.Block stack f sp (.Lcall sig fn :: block) locs mem) target) :
    StepSimulationResult S (Genv.globalenv p) (Genv.globalenv tp)
      (.Block stack f sp (.Lcall sig fn :: block) locs mem) []
      (.Callstate (⟨f, sp, locs, block⟩ :: stack) fd locs mem) target := by
  cases hmatch with
  | @match_states_block _ _ _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      have htfind := find_function_translated hprog _ _ _ _ hlocs hfind
      let target' : LTL.state := .Callstate
        (⟨tunnel_function f, sp, targetLocs, tunnel_block (record_gotos f) block⟩ :: targetStack)
        (tunnel_fundef fd) targetLocs targetMem
      have htstep := LTL.step.exec_Lcall (S := S) («ge» := Genv.globalenv tp)
        targetStack (tunnel_function f) sp sig fn
        (tunnel_block (record_gotos f) block) targetLocs targetMem
        (tunnel_fundef fd) htfind (by simpa using hsig)
      refine .inl ⟨target', ?_, ?_⟩
      · simpa [target', tunneled_block, tunnel_block, tunnel_instr, Events.E0] using htstep
      exact @match_states.match_states_call _ _ _ _ _ _ _
        (list_forall2_cons _ _ _ _ (@match_stackframes.match_stackframes_intro f sp locs block targetLocs hlocs) hstack) hlocs hmem

private theorem stepTailcall (S : ExtSpec) {p tp : LTL.program} (hprog : match_prog p tp)
    {stack f stk sig fn block locs mem fd locs' mem' target}
    (hlocs' : locs' = LTL.return_regs (LTL.parent_locset stack) locs)
    (hfind : LTL.find_function (Genv.globalenv p) fn locs' = some fd)
    (hsig : LTL.funsig fd = sig)
    (hfree : Mem.free mem stk 0 f.fn_stacksize = some mem')
    (hmatch : match_states (.Block stack f (.Vptr stk Ptrofs.zero)
      (.Ltailcall sig fn :: block) locs mem) target) :
    StepSimulationResult S (Genv.globalenv p) (Genv.globalenv tp)
      (.Block stack f (.Vptr stk Ptrofs.zero) (.Ltailcall sig fn :: block) locs mem) []
      (.Callstate stack fd locs' mem') target := by
  cases hmatch with
  | @match_states_block _ _ _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      let targetLocs' := LTL.return_regs (LTL.parent_locset targetStack) targetLocs
      have hlocsRet : locmap_lessdef locs' targetLocs' := by
        subst locs'
        exact return_regs_lessdef _ _ _ _ (match_parent_locset _ _ hstack) hlocs
      have htfind := find_function_translated hprog _ _ _ _ hlocsRet hfind
      obtain ⟨targetMem', htfree, hmem'⟩ := Mem.free_parallel_extends _ _ _ _ _ _ hmem hfree
      let target' : LTL.state := .Callstate targetStack (tunnel_fundef fd) targetLocs' targetMem'
      have htstep := LTL.step.exec_Ltailcall (S := S) («ge» := Genv.globalenv tp)
        targetStack (tunnel_function f) stk sig fn (tunnel_block (record_gotos f) block)
        targetLocs targetMem (tunnel_fundef fd) targetLocs' targetMem'
        rfl htfind (by simpa using hsig) (by simpa [tunnel_function] using htfree)
      refine .inl ⟨target', ?_, ?_⟩
      · simpa [target', tunneled_block, tunnel_block, tunnel_instr, Events.E0] using htstep
      exact @match_states.match_states_call _ _ _ _ _ _ _ hstack hlocsRet hmem'

private theorem stepBuiltin (S : ExtSpec) (hS : S.Properties)
    {p tp : LTL.program} (hprog : match_prog p tp)
    {stack f sp ef args res block locs mem values trace value locs' mem' target}
    (hargs : Events.eval_builtin_args (Genv.globalenv p) locs sp mem args values)
    (hcall : Events.external_call S ef (Genv.globalenv p) values mem trace value mem')
    (hlocs' : locs' = Locations.Locmap.setres res value
      (LTL.undef_regs (destroyed_by_builtin ef) locs))
    (hmatch : match_states
      (.Block stack f sp (.Lbuiltin ef args res :: block) locs mem) target) :
    StepSimulationResult S (Genv.globalenv p) (Genv.globalenv tp)
      (.Block stack f sp (.Lbuiltin ef args res :: block) locs mem) trace
      (.Block stack f sp block locs' mem') target := by
  cases hmatch with
  | @match_states_block _ _ _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      obtain ⟨targetValues, htargs, hvalues⟩ :=
        Events.eval_builtin_args_lessdef hlocs hmem _ _ hargs
      obtain ⟨targetValue, targetMem', htcall, hvalue, hmem'⟩ :=
        Events.external_call_mem_extends_props S hS ef _ values mem trace value mem'
          targetMem targetValues hcall hmem hvalues
      rw [← senv_preserved_eq hprog] at htcall
      subst locs'
      let targetLocs' := Locations.Locmap.setres res targetValue
        (LTL.undef_regs (destroyed_by_builtin ef) targetLocs)
      let target' : LTL.state := .Block targetStack (tunnel_function f) sp
        (tunnel_block (record_gotos f) block) targetLocs' targetMem'
      have htstep := LTL.step.exec_Lbuiltin (S := S) («ge» := Genv.globalenv tp)
        targetStack (tunnel_function f) sp ef args res
        (tunnel_block (record_gotos f) block) targetLocs targetMem targetValues trace
        targetValue targetLocs' targetMem'
        (Events.eval_builtin_args_preserved (symbols_preserved hprog) _ _ htargs) htcall rfl
      refine .inl ⟨target', ?_, ?_⟩
      · simpa [target', tunneled_block, tunnel_block, tunnel_instr, Events.E0] using htstep
      simpa [target', targetLocs', tunneled_block, tunnel_block, tunnel_instr] using
        (@match_states.match_states_block stack f sp block
          (Locations.Locmap.setres res value (LTL.undef_regs (destroyed_by_builtin ef) locs)) mem'
          targetStack targetLocs' targetMem' hstack
          (locmap_setres_lessdef res _ _ _ _ (locmap_undef_regs_lessdef _ _ _ hlocs) hvalue) hmem')

private theorem stepCond (S : ExtSpec) {sourceGe targetGe : LTL.genv}
    {stack f sp cond args yes no block locs flag pc locs' mem target}
    (heval : Op.eval_condition cond (LTL.reglist locs args) mem = some flag)
    (hpc : pc = if flag then yes else no)
    (hlocs' : locs' = LTL.undef_regs (destroyed_by_cond cond) locs)
    (hmatch : match_states
      (.Block stack f sp (.Lcond cond args yes no :: block) locs mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.Block stack f sp (.Lcond cond args yes no :: block) locs mem) []
      (.State stack f sp pc locs' mem) target := by
  cases hmatch with
  | @match_states_block _ _ _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      by_cases hsame : branch_target f yes = branch_target f no
      · let target' : LTL.state := .State targetStack (tunnel_function f) sp
          (branch_target f yes) targetLocs targetMem
        have hsame' : U.repr (record_gotos f) yes =
            U.repr (record_gotos f) no := by
          simpa [branch_target] using hsame
        have htstep := LTL.step.exec_Lbranch (S := S) («ge» := targetGe)
          targetStack (tunnel_function f) sp (branch_target f yes)
          (tunnel_block (record_gotos f) block) targetLocs targetMem
        refine .inl ⟨target', ?_, ?_⟩
        · have htunnel :
              tunneled_block f (.Lcond cond args yes no :: block) =
                .Lbranch (branch_target f yes) ::
                  tunnel_block (record_gotos f) block := by
            simp [tunneled_block, tunnel_block, tunnel_instr, branch_target, hsame']
          rw [htunnel]
          simpa [target', Events.E0] using htstep
        · subst locs'
          subst pc
          cases flag <;> simp only [Bool.false_eq_true, if_false, if_true]
          · simpa [target', hsame] using
              (@match_states.match_states_intro stack f sp no
                (LTL.undef_regs (destroyed_by_cond cond) locs) mem
                targetStack targetLocs targetMem hstack
                (locmap_undef_regs_lessdef_1 _ _ _ hlocs) hmem)
          · simpa [target'] using
              (@match_states.match_states_intro stack f sp yes
                (LTL.undef_regs (destroyed_by_cond cond) locs) mem
                targetStack targetLocs targetMem hstack
                (locmap_undef_regs_lessdef_1 _ _ _ hlocs) hmem)
      · have hteval := Op.eval_condition_lessdef _ _ _ _ _ _
          (reglist_lessdef args _ _ hlocs) hmem heval
        have hsame' : U.repr (record_gotos f) yes ≠
            U.repr (record_gotos f) no := by
          simpa [branch_target] using hsame
        let targetPc := if flag then branch_target f yes else branch_target f no
        let targetLocs' := LTL.undef_regs (destroyed_by_cond cond) targetLocs
        let target' : LTL.state := .State targetStack (tunnel_function f) sp
          targetPc targetLocs' targetMem
        have htstep := LTL.step.exec_Lcond (S := S) («ge» := targetGe)
          targetStack (tunnel_function f) sp cond args
          (branch_target f yes) (branch_target f no)
          (tunnel_block (record_gotos f) block) targetLocs flag targetPc targetLocs'
          targetMem hteval rfl rfl
        refine .inl ⟨target', ?_, ?_⟩
        · have htunnel :
              tunneled_block f (.Lcond cond args yes no :: block) =
                .Lcond cond args (branch_target f yes) (branch_target f no) ::
                  tunnel_block (record_gotos f) block := by
            simp [tunneled_block, tunnel_block, tunnel_instr, branch_target, hsame']
          rw [htunnel]
          simpa [target', targetPc, targetLocs', Events.E0] using htstep
        · subst locs'
          subst pc
          cases flag <;> exact @match_states.match_states_intro _ _ _ _ _ _ _ _ _ hstack
            (locmap_undef_regs_lessdef _ _ _ hlocs) hmem
  | @match_states_interm_cond stack f sp cond args yes no block locs mem
      targetStack targetLocs targetMem hstack hlocs hmem hsame =>
      subst locs'
      subst pc
      refine .inr ⟨?_, rfl, ?_⟩
      · cases flag
        · have hle := Nat.le_max_right (count_gotos f yes) (count_gotos f no)
          simp [measure]
          omega
        · have hle := Nat.le_max_left (count_gotos f yes) (count_gotos f no)
          simp [measure]
          omega
      · cases flag
        · simpa [hsame] using
            (@match_states.match_states_intro stack f sp no
              (LTL.undef_regs (destroyed_by_cond cond) locs) mem
              targetStack targetLocs targetMem hstack
              (locmap_undef_regs_lessdef_1 _ _ _ hlocs) hmem)
        · exact @match_states.match_states_intro stack f sp yes
            (LTL.undef_regs (destroyed_by_cond cond) locs) mem
            targetStack targetLocs targetMem hstack
            (locmap_undef_regs_lessdef_1 _ _ _ hlocs) hmem

private theorem listNthZMap {A B : Type} (fn : A → B) (xs : List A) (n : Int) :
    list_nth_z (xs.map fn) n = (list_nth_z xs n).map fn := by
  induction xs generalizing n with
  | nil => simp [list_nth_z]
  | cons x xs ih =>
      simp only [list_nth_z, List.map_cons]
      split
      · rfl
      · exact ih (n - 1)

private theorem stepJumptable (S : ExtSpec) {sourceGe targetGe : LTL.genv}
    {stack f sp arg table block locs mem index pc locs' target}
    (hreg : locs (.R arg) = .Vint index)
    (hnth : list_nth_z table (Wrd.unsigned index) = some pc)
    (hlocs' : locs' = LTL.undef_regs destroyed_by_jumptable locs)
    (hmatch : match_states
      (.Block stack f sp (.Ljumptable arg table :: block) locs mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.Block stack f sp (.Ljumptable arg table :: block) locs mem) []
      (.State stack f sp pc locs' mem) target := by
  cases hmatch with
  | @match_states_block _ _ _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      have htreg : targetLocs (.R arg) = .Vint index := by
        exact (lessdef_eq_of_defined (hlocs (.R arg))
          (by simp [hreg])).symm.trans hreg
      let target' : LTL.state := .State targetStack (tunnel_function f) sp
        (branch_target f pc) (LTL.undef_regs destroyed_by_jumptable targetLocs) targetMem
      have htnth : list_nth_z (table.map (U.repr (record_gotos f))) (Wrd.unsigned index) =
          some (U.repr (record_gotos f) pc) := by rw [listNthZMap, hnth]; rfl
      have htstep := LTL.step.exec_Ljumptable (S := S) («ge» := targetGe)
        targetStack (tunnel_function f) sp arg (table.map (U.repr (record_gotos f)))
        (tunnel_block (record_gotos f) block) targetLocs targetMem index
        (U.repr (record_gotos f) pc) (LTL.undef_regs destroyed_by_jumptable targetLocs)
        htreg htnth rfl
      subst locs'
      refine .inl ⟨target', ?_, ?_⟩
      · simpa [target', tunneled_block, tunnel_block, tunnel_instr, branch_target, record_gotos, Events.E0] using htstep
      exact @match_states.match_states_intro _ _ _ _ _ _ _ _ _ hstack (locmap_undef_regs_lessdef _ _ _ hlocs) hmem

private theorem stepBranch (S : ExtSpec) {sourceGe targetGe : LTL.genv}
    {stack f sp pc block locs mem target}
    (hmatch : match_states (.Block stack f sp (.Lbranch pc :: block) locs mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.Block stack f sp (.Lbranch pc :: block) locs mem) []
      (.State stack f sp pc locs mem) target := by
  cases hmatch with
  | @match_states_block _ _ _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      have htstep := LTL.step.exec_Lbranch (S := S) («ge» := targetGe)
        targetStack (tunnel_function f) sp (branch_target f pc)
        (tunnel_block (record_gotos f) block) targetLocs targetMem
      let target' : LTL.state := .State targetStack (tunnel_function f) sp
        (branch_target f pc) targetLocs targetMem
      refine .inl ⟨target', ?_, ?_⟩
      · simpa [target', tunneled_block, tunnel_block, tunnel_instr, branch_target, record_gotos, Events.E0] using htstep
      simpa [target', tunneled_block, tunnel_block, tunnel_instr] using
        (@match_states.match_states_intro stack f sp pc locs mem targetStack targetLocs targetMem
          hstack hlocs hmem)
  | @match_states_interm_branch stack f sp pc block locs mem targetStack targetLocs targetMem
      hstack hlocs hmem =>
      exact .inr ⟨by simp [measure], rfl,
        @match_states.match_states_intro stack f sp pc locs mem targetStack targetLocs targetMem
          hstack hlocs hmem⟩

private theorem stepReturn (S : ExtSpec) {sourceGe targetGe : LTL.genv}
    {stack f stk block locs mem mem' target}
    (hfree : Mem.free mem stk 0 f.fn_stacksize = some mem')
    (hmatch : match_states
      (.Block stack f (.Vptr stk Ptrofs.zero) (.Lreturn :: block) locs mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.Block stack f (.Vptr stk Ptrofs.zero) (.Lreturn :: block) locs mem) []
      (.Returnstate stack (LTL.return_regs (LTL.parent_locset stack) locs) mem') target := by
  cases hmatch with
  | @match_states_block _ _ _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      obtain ⟨targetMem', htfree, hmem'⟩ := Mem.free_parallel_extends _ _ _ _ _ _ hmem hfree
      let targetLocs' := LTL.return_regs (LTL.parent_locset targetStack) targetLocs
      let target' : LTL.state := .Returnstate targetStack targetLocs' targetMem'
      have htstep := LTL.step.exec_Lreturn (S := S) («ge» := targetGe)
        targetStack (tunnel_function f) stk (tunnel_block (record_gotos f) block)
        targetLocs targetMem targetMem' (by simpa [tunnel_function] using htfree)
      refine .inl ⟨target', ?_, ?_⟩
      · simpa [target', tunneled_block, tunnel_block, tunnel_instr, Events.E0] using htstep
      exact @match_states.match_states_return stack _ mem' targetStack targetLocs' targetMem' hstack
        (return_regs_lessdef _ _ _ _ (match_parent_locset _ _ hstack) hlocs) hmem'

private theorem stepInternalFunction (S : ExtSpec) {sourceGe targetGe : LTL.genv}
    {stack f locs mem mem' stk locs' target}
    (halloc : Mem.alloc mem 0 f.fn_stacksize = (mem', stk))
    (hlocs' : locs' = LTL.undef_regs destroyed_at_function_entry (LTL.call_regs locs))
    (hmatch : match_states (.Callstate stack (.Internal f) locs mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.Callstate stack (.Internal f) locs mem) []
      (.State stack f (.Vptr stk Ptrofs.zero) f.fn_entrypoint locs' mem') target := by
  cases hmatch with
  | @match_states_call _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      obtain ⟨targetMem', htalloc, hmem'⟩ := Mem.alloc_extends _ _ _ _ _ _ 0 f.fn_stacksize hmem halloc
        (Int.le_refl 0) (Int.le_refl _)
      let targetLocs' := LTL.undef_regs destroyed_at_function_entry
        (LTL.call_regs targetLocs)
      let target' : LTL.state := .State targetStack (tunnel_function f)
        (.Vptr stk Ptrofs.zero) (branch_target f f.fn_entrypoint) targetLocs' targetMem'
      have htstep := LTL.step.exec_function_internal (S := S) («ge» := targetGe)
        targetStack (tunnel_function f) targetLocs targetMem targetMem' stk targetLocs'
        (by simpa [tunnel_function] using htalloc) rfl
      subst locs'
      refine .inl ⟨target', ?_, ?_⟩
      · simpa [target', tunnel_fundef, AST.transf_fundef, tunnel_function,
          branch_target, record_gotos, Events.E0] using htstep
      exact @match_states.match_states_intro stack f (.Vptr stk Ptrofs.zero) f.fn_entrypoint
        (LTL.undef_regs destroyed_at_function_entry (LTL.call_regs locs)) mem'
        targetStack targetLocs' targetMem' hstack
        (locmap_undef_regs_lessdef _ _ _ (call_regs_lessdef _ _ hlocs)) hmem'

private theorem stepExternalFunction (S : ExtSpec) (hS : S.Properties)
    {p tp : LTL.program} (hprog : match_prog p tp)
    {stack ef trace args result locs mem locs' mem' target}
    (hargs : args = (loc_arguments (AST.ef_sig ef)).map (fun pair => Locations.Locmap.getpair pair locs))
    (hcall : Events.external_call S ef (Genv.globalenv p) args mem trace result mem')
    (hlocs' : locs' = Locations.Locmap.setpair (loc_result (AST.ef_sig ef)) result
      (LTL.undef_caller_save_regs locs))
    (hmatch : match_states (.Callstate stack (.External ef) locs mem) target) :
    StepSimulationResult S (Genv.globalenv p) (Genv.globalenv tp)
      (.Callstate stack (.External ef) locs mem) trace
      (.Returnstate stack locs' mem') target := by
  cases hmatch with
  | @match_states_call _ _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      let targetArgs := (loc_arguments (AST.ef_sig ef)).map
        (fun pair => Locations.Locmap.getpair pair targetLocs)
      have hargsLess : Values.Val.lessdef_list args targetArgs := by
        subst args
        exact locmap_getpairs_lessdef _ _ _ hlocs
      obtain ⟨targetResult, targetMem', htcall, hresult, hmem'⟩ :=
        Events.external_call_mem_extends_props S hS ef _ args mem trace result mem'
          targetMem targetArgs hcall hmem hargsLess
      rw [← senv_preserved_eq hprog] at htcall
      let targetLocs' := Locations.Locmap.setpair (loc_result (AST.ef_sig ef)) targetResult
        (LTL.undef_caller_save_regs targetLocs)
      let target' : LTL.state := .Returnstate targetStack targetLocs' targetMem'
      have htstep := step.exec_function_external (S := S)
        («ge» := Genv.globalenv tp) targetStack ef trace targetArgs targetResult
        targetLocs targetMem targetLocs' targetMem' rfl htcall rfl
      subst locs'
      refine .inl ⟨target', ?_, ?_⟩
      · simpa [target', tunnel_fundef, AST.transf_fundef, Events.E0] using htstep
      exact @match_states.match_states_return stack
        (Locations.Locmap.setpair (loc_result (AST.ef_sig ef)) result (LTL.undef_caller_save_regs locs)) mem'
        targetStack targetLocs' targetMem' hstack
        (locmap_setpair_lessdef _ _ _ _ _ (locmap_undef_caller_save_regs_lessdef _ _ hlocs) hresult) hmem'

private theorem stepReturnstate (S : ExtSpec) {sourceGe targetGe : LTL.genv}
    {f sp callerLocs block stack locs mem target}
    (hmatch : match_states
      (.Returnstate (⟨f, sp, callerLocs, block⟩ :: stack) locs mem) target) :
    StepSimulationResult S sourceGe targetGe
      (.Returnstate (⟨f, sp, callerLocs, block⟩ :: stack) locs mem) []
      (.Block stack f sp block locs mem) target := by
  cases hmatch with
  | @match_states_return _ _ _ targetStack targetLocs targetMem hstack hlocs hmem =>
      cases targetStack with
      | nil => cases hstack
      | cons targetFrame targetTail =>
          cases hstack with
          | list_forall2_cons _ _ _ _ hframe htail =>
              cases hframe with
              | @match_stackframes_intro _ _ _ _ targetCallerLocs hcaller =>
                  let target' : LTL.state := .Block targetTail (tunnel_function f) sp
                    (tunnel_block (record_gotos f) block) targetLocs targetMem
                  have htstep := LTL.step.exec_return (S := S) («ge» := targetGe)
                    (tunnel_function f) sp targetCallerLocs
                    (tunnel_block (record_gotos f) block) targetTail targetLocs targetMem
                  refine .inl ⟨target', ?_, ?_⟩
                  · simpa [target', tunneled_block, Events.E0] using htstep
                  exact @match_states.match_states_block stack f sp block locs mem targetTail targetLocs targetMem
                    htail hlocs hmem

set_option maxHeartbeats 1000000 in
include TRANSL hS in
theorem tunnel_step_correct :
    ∀ st1 t st2, LTL.step S ge st1 t st2 →
    ∀ st1' (_MS : match_states st1 st1'),
    (∃ st2', LTL.step S tge st1' t st2' ∧ match_states st2 st2')
    ∨ (measure st2 < measure st1 ∧ t = Events.E0 ∧ match_states st2 st1') := by
  intro st1 t st2 hstep st1' hmatch
  have hprog := TRANSL
  suffices H : StepSimulationResult S ge tge st1 t st2 st1' from H
  cases hstep
  all_goals first
    | (apply startBlock S <;> assumption)
    | (apply stepOp S hprog <;> assumption)
    | (apply stepLoad S hprog <;> assumption)
    | (apply stepGetstack S <;> assumption)
    | (apply stepSetstack S <;> assumption)
    | (apply stepStore S hprog <;> assumption)
    | (apply stepCall S hprog <;> assumption)
    | (apply stepTailcall S hprog <;> assumption)
    | (apply stepBuiltin S hS hprog <;> assumption)
    | (apply stepBranch S <;> assumption)
    | (apply stepCond S <;> assumption)
    | (apply stepJumptable S <;> assumption)
    | (apply stepReturn S <;> assumption)
    | (apply stepInternalFunction S <;> assumption)
    | (apply stepExternalFunction S hS hprog <;> assumption)
    | (apply stepReturnstate S <;> assumption)

include TRANSL in
theorem transf_initial_states :
    ∀ st1, LTL.initial_state prog st1 →
    ∃ st2, LTL.initial_state tprog st2 ∧ match_states st1 st2 := by
  intro st1 hsource
  cases hsource with
  | initial_state_intro block fd mem hmem hsymbol hfun hsig =>
      have htmem : Genv.init_mem tprog = some mem := Genv.init_mem_transf TRANSL _ hmem
      have htsymbol : Genv.find_symbol tge tprog.prog_main = some block := by
        rw [Linking.match_program_main TRANSL, symbols_preserved TRANSL]
        exact hsymbol
      have htfun := function_ptr_translated TRANSL _ _ hfun
      have htsig : LTL.funsig (tunnel_fundef fd) = AST.signature_main := by
        simpa using hsig
      exact ⟨.Callstate [] (tunnel_fundef fd) (Locations.Locmap.init .Vundef) mem,
        .initial_state_intro block (tunnel_fundef fd) mem htmem htsymbol htfun htsig,
        .match_states_call list_forall2_nil (fun _ => .lessdef_refl _) (Mem.extends_refl _)⟩

theorem transf_final_states :
    ∀ st1 st2 r,
    match_states st1 st2 → LTL.final_state st1 r → LTL.final_state st2 r := by
  intro st1 st2 r hmatch hfinal
  cases hfinal with
  | final_state_intro locs mem _ hresult =>
      cases hmatch with
      | @match_states_return _ _ _ targetStack targetLocs targetMem hstack hlocs _ =>
          cases hstack
          have hpair := locmap_getpair_lessdef ((AST.map_rpair Locations.loc.R (loc_result AST.signature_main))) _ _ hlocs
          have heq : Locations.Locmap.getpair ((AST.map_rpair Locations.loc.R (loc_result AST.signature_main))) targetLocs =
              .Vint r := by
            exact (lessdef_eq_of_defined hpair (by simp [hresult])).symm.trans hresult
          exact .final_state_intro targetLocs targetMem r heq

include TRANSL hS in
theorem transf_program_correct :
    Smallstep.forward_simulation (LTL.semantics S prog) (LTL.semantics S tprog) := by
  apply Smallstep.forward_simulation_opt _ _ (senv_preserved TRANSL).2.1 match_states
  · exact transf_initial_states TRANSL
  · exact transf_final_states
  · exact tunnel_step_correct TRANSL S hS

end PRESERVATION

end CompCert.Tunnelingproof

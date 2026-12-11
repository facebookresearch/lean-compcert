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
import CompCert.backend.Allocation
import CompCert.backend.Cminortyping
import CompCert.backend.RTLtyping
import CompCert.lean.support.ExtSpecProps
import CompCert.lean.support.RTLtypingPositiveProof
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 backend/Allocproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Allocproof

/-! Correctness proof for the `Allocation` pass (validated translation from
  RTL to LTL). -/

-- Rocq: From Coq Require Import FunInd FSets.

-- Rocq: Require Import Coqlib Ordered Maps Errors Integers Floats.

-- Rocq: Require Import AST Linking Lattice Kildall.

-- Rocq: Require Import Values Memory Globalenvs Events Smallstep.

-- Rocq: Require Archi.

-- Rocq: Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

-- Rocq: Require Import Allocation.
-- (Lean: not opened: Errors (its `bind` would replace Lean's `bind` in `simp` lists), AST and RTL
-- (`AST.transf_fundef`, `RTL.transf_function` clash with Allocation's; Rocq's later `Require`
-- shadows, Lean reports an ambiguity, CONVENTIONS §2).)
open CompCert.Coqlib CompCert.Ordered CompCert.Maps CompCert.Integers CompCert.Floats
  CompCert.Linking CompCert.Lattice CompCert.Kildall CompCert.Values CompCert.Globalenvs
  CompCert.Events CompCert.Smallstep CompCert.Op CompCert.Registers CompCert.Locations
  CompCert.Conventions CompCert.RTLtyping CompCert.LTL CompCert.Allocation
open CompCert.Conventions1 LTL.instruction

/-! Lean: Rocq's `Parameter regalloc` (backend/Allocation.v) is an explicit argument `regalloc` of
the port's `Allocation.transf_function`, `transf_fundef`, `transf_program`, and of the statements
below that mention them. -/

def match_prog (regalloc : RTL.function → Errors.res LTL.function)
    (p : RTL.program) (tp : LTL.program) :=
  Linking.match_program (fun _ f tf => transf_fundef regalloc f = .OK tf) Eq p tp

theorem transf_program_match (regalloc : RTL.function → Errors.res LTL.function) :
    ∀ p tp, transf_program regalloc p = .OK tp → match_prog regalloc p tp := by
  intro p tp h
  exact Linking.match_transform_partial_program (transf_fundef regalloc) p tp h

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfPartialLink` (no declaration in
-- Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the instance is declared.
private instance TransfAllocLink (regalloc : RTL.function → Errors.res LTL.function) :
    Linking.TransfLink (match_prog regalloc) :=
  Linking.TransfPartialLink (transf_function regalloc)

-- Lean: the structural lemmas also open these namespaces (a section limits their scope).
section STRUCTURAL
open CompCert.Maps CompCert.Errors CompCert.AST CompCert.Op CompCert.Registers
open CompCert.Machregs
open LTL.instruction

/-! # Soundness of structural checks -/

def expand_move (m : move) : LTL.instruction :=
  match m with
  | MV (R src) (R dst) => Lop .Omove (src :: []) dst
  | MV (S sl ofs ty) (R dst) => Lgetstack sl ofs ty dst
  | MV (R src) (S sl ofs ty) => Lsetstack src sl ofs ty
  | MV (S _ _ _) (S _ _ _) => Lreturn    /- should never happen -/
  | MVmakelong src1 src2 dst => Lop .Omakelong (src1 :: src2 :: []) dst
  | MVlowlong src dst => Lop .Olowlong (src :: []) dst
  | MVhighlong src dst => Lop .Ohighlong (src :: []) dst

def expand_moves (mv : moves) (k : LTL.bblock) : LTL.bblock :=
  List.map expand_move mv ++ k

def wf_move (m : move) : Prop :=
  match m with
  | MV (S _ _ _) (S _ _ _) => False
  | _ => True

/-- Lean: Rocq's `List.Forall wf_move mv` (Lean core has no `List.Forall`). -/
def wf_moves (mv : moves) : Prop :=
  ∀ m ∈ mv, wf_move m

inductive expand_block_shape : block_shape → RTL.instruction → LTL.bblock → Prop where
  | ebs_nop {mv s k} :
      wf_moves mv →
      expand_block_shape (BSnop mv s)
                         (.Inop s)
                         (expand_moves mv (Lbranch s :: k))
  | ebs_move {src dst mv s k} :
      wf_moves mv →
      expand_block_shape (BSmove src dst mv s)
                         (.Iop .Omove (src :: []) dst s)
                         (expand_moves mv (Lbranch s :: k))
  | ebs_makelong {src1 src2 dst mv s k} :
      wf_moves mv →
      Archi.splitlong = true →
      expand_block_shape (BSmakelong src1 src2 dst mv s)
                         (.Iop .Omakelong (src1 :: src2 :: []) dst s)
                         (expand_moves mv (Lbranch s :: k))
  | ebs_lowlong {src dst mv s k} :
      wf_moves mv →
      Archi.splitlong = true →
      expand_block_shape (BSlowlong src dst mv s)
                         (.Iop .Olowlong (src :: []) dst s)
                         (expand_moves mv (Lbranch s :: k))
  | ebs_highlong {src dst mv s k} :
      wf_moves mv →
      Archi.splitlong = true →
      expand_block_shape (BShighlong src dst mv s)
                         (.Iop .Ohighlong (src :: []) dst s)
                         (expand_moves mv (Lbranch s :: k))
  | ebs_op {op args res mv1 args' res' mv2 s k} :
      wf_moves mv1 → wf_moves mv2 →
      expand_block_shape (BSop op args res mv1 args' res' mv2 s)
                         (.Iop op args res s)
                         (expand_moves mv1
                           (Lop op args' res' :: expand_moves mv2 (Lbranch s :: k)))
  | ebs_op_dead {op args res mv s k} :
      wf_moves mv →
      expand_block_shape (BSopdead op args res mv s)
                         (.Iop op args res s)
                         (expand_moves mv (Lbranch s :: k))
  | ebs_load {chunk addr args dst mv1 args' dst' mv2 s k} :
      wf_moves mv1 → wf_moves mv2 →
      expand_block_shape (BSload chunk addr args dst mv1 args' dst' mv2 s)
                         (.Iload chunk addr args dst s)
                         (expand_moves mv1
                           (Lload chunk addr args' dst' :: expand_moves mv2 (Lbranch s :: k)))
  | ebs_load2 {addr addr2 args dst mv1 args1' dst1' mv2 args2' dst2' mv3 s k} :
      wf_moves mv1 → wf_moves mv2 → wf_moves mv3 →
      Archi.splitlong = true →
      offset_addressing addr 4 = some addr2 →
      expand_block_shape (BSload2 addr addr2 args dst mv1 args1' dst1' mv2 args2' dst2' mv3 s)
                         (.Iload .Mint64 addr args dst s)
                         (expand_moves mv1
                           (Lload .Mint32 addr args1' dst1' ::
                           expand_moves mv2
                             (Lload .Mint32 addr2 args2' dst2' ::
                              expand_moves mv3 (Lbranch s :: k))))
  | ebs_load2_1 {addr args dst mv1 args' dst' mv2 s k} :
      wf_moves mv1 → wf_moves mv2 →
      Archi.splitlong = true →
      expand_block_shape (BSload2_1 addr args dst mv1 args' dst' mv2 s)
                         (.Iload .Mint64 addr args dst s)
                         (expand_moves mv1
                           (Lload .Mint32 addr args' dst' ::
                            expand_moves mv2 (Lbranch s :: k)))
  | ebs_load2_2 {addr addr2 args dst mv1 args' dst' mv2 s k} :
      wf_moves mv1 → wf_moves mv2 →
      Archi.splitlong = true →
      offset_addressing addr 4 = some addr2 →
      expand_block_shape (BSload2_2 addr addr2 args dst mv1 args' dst' mv2 s)
                         (.Iload .Mint64 addr args dst s)
                         (expand_moves mv1
                           (Lload .Mint32 addr2 args' dst' ::
                            expand_moves mv2 (Lbranch s :: k)))
  | ebs_load_dead {chunk addr args dst mv s k} :
      wf_moves mv →
      expand_block_shape (BSloaddead chunk addr args dst mv s)
                         (.Iload chunk addr args dst s)
                         (expand_moves mv (Lbranch s :: k))
  | ebs_store {chunk addr args src mv1 args' src' s k} :
      wf_moves mv1 →
      expand_block_shape (BSstore chunk addr args src mv1 args' src' s)
                         (.Istore chunk addr args src s)
                         (expand_moves mv1
                           (Lstore chunk addr args' src' :: Lbranch s :: k))
  | ebs_store2 {addr addr2 args src mv1 args1' src1' mv2 args2' src2' s k} :
      wf_moves mv1 → wf_moves mv2 →
      Archi.splitlong = true →
      offset_addressing addr 4 = some addr2 →
      expand_block_shape (BSstore2 addr addr2 args src mv1 args1' src1' mv2 args2' src2' s)
                         (.Istore .Mint64 addr args src s)
                         (expand_moves mv1
                           (Lstore .Mint32 addr args1' src1' ::
                            expand_moves mv2
                             (Lstore .Mint32 addr2 args2' src2' ::
                              Lbranch s :: k)))
  | ebs_call {sg ros args res mv1 ros' mv2 s k} :
      wf_moves mv1 → wf_moves mv2 →
      expand_block_shape (BScall sg ros args res mv1 ros' mv2 s)
                         (.Icall sg ros args res s)
                         (expand_moves mv1
                           (Lcall sg ros' :: expand_moves mv2 (Lbranch s :: k)))
  | ebs_tailcall {sg ros args mv ros' k} :
      wf_moves mv →
      expand_block_shape (BStailcall sg ros args mv ros')
                         (.Itailcall sg ros args)
                         (expand_moves mv (Ltailcall sg ros' :: k))
  | ebs_builtin {ef args res mv1 args' res' mv2 s k} :
      wf_moves mv1 → wf_moves mv2 →
      expand_block_shape (BSbuiltin ef args res mv1 args' res' mv2 s)
                         (.Ibuiltin ef args res s)
                         (expand_moves mv1
                           (Lbuiltin ef args' res' :: expand_moves mv2 (Lbranch s :: k)))
  | ebs_cond {cond args mv args' s1 s2 k} :
      wf_moves mv →
      expand_block_shape (BScond cond args mv args' s1 s2)
                         (.Icond cond args s1 s2)
                         (expand_moves mv (Lcond cond args' s1 s2 :: k))
  | ebs_jumptable {arg mv arg' tbl k} :
      wf_moves mv →
      expand_block_shape (BSjumptable arg mv arg' tbl)
                         (.Ijumptable arg tbl)
                         (expand_moves mv (Ljumptable arg' tbl :: k))
  | ebs_return {optarg mv k} :
      wf_moves mv →
      expand_block_shape (BSreturn optarg mv)
                         (.Ireturn optarg)
                         (expand_moves mv (Lreturn :: k))

-- Rocq: Ltac MonadInv := match goal with | [ H: match ?x with Some _ => _ | None => None end = Some _ |- _ ] => destruct x as [] eqn:? ; [MonadInv|discriminate] | [ H: match ?x with left _ => _ | right _ => None end = Some _ |- _ ] => destruct x; [MonadInv|discriminate] | [ H: match negb (proj_sumbool ?x) with true => _ | false => None end = Some _ |- _ ] => destruct x; [discriminate|simpl in H; MonadInv] | [ H: match negb ?x with true => _ | false => None end = Some _ |- _ ] => destruct x as [] eqn:? ; [discriminate|simpl in H; MonadInv] | [ H: match ?x with true => _ | false => None end = Some _ |- _ ] => destruct x as [] eqn:? ; [MonadInv|discriminate] | [ H: match ?x with (_, _) => _ end = Some _ |- _ ] => destruct x as [] eqn:? ; MonadInv | [ H: Some _ = Some _ |- _ ] => inv H; MonadInv | [ H: None = Some _ |- _ ] => discriminate | _ => idtac end.

theorem expand_moves_cons :
    ∀ m accu b,
    expand_moves (List.reverse (m :: accu)) b = expand_moves (List.reverse accu) (expand_move m :: b) := by
  intro m accu b
  simp [expand_moves, List.reverse_cons, List.map_append, List.append_assoc]

-- Lean: Rocq's local assertion `BASE` of `extract_moves_sound`/`extract_moves_ext_sound`.
private theorem wf_moves_reverse {accu : moves} (h : wf_moves accu) :
    wf_moves (List.reverse accu) := by
  intro m hm; exact h m (List.mem_reverse.mp hm)

-- Lean: the accumulator step of Rocq's local assertion `IND`.
private theorem wf_moves_cons {m : move} {accu : moves} (hm : wf_move m) (h : wf_moves accu) :
    wf_moves (m :: accu) := by
  intro m' hm'
  rcases List.mem_cons.mp hm' with rfl | htail
  · exact hm
  · exact h m' htail

-- Lean: Rocq's local assertion `IND` of `extract_moves_sound`.
private theorem extract_moves_ind :
    ∀ b accu mv b',
    extract_moves accu b = (mv, b') →
    wf_moves accu →
    wf_moves mv ∧ expand_moves (List.reverse accu) b = expand_moves mv b' := by
  intro b
  induction b with
  | nil =>
    intro accu mv b' h hwf
    simp only [extract_moves, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨wf_moves_reverse hwf, rfl⟩
  | cons i b ih =>
    intro accu mv b' h hwf
    cases i with
    | Lop op args res =>
      simp only [extract_moves] at h
      cases E : is_move_operation op args with
      | none =>
        rw [E] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨wf_moves_reverse hwf, rfl⟩
      | some arg =>
        rw [E] at h
        obtain ⟨rfl, rfl⟩ := is_move_operation_correct op args arg E
        obtain ⟨A, B⟩ := ih _ _ _ h (wf_moves_cons trivial hwf)
        exact ⟨A, (expand_moves_cons (MV (R arg) (R res)) accu b).symm.trans B⟩
    | Lgetstack sl ofs ty dst =>
      simp only [extract_moves] at h
      obtain ⟨A, B⟩ := ih _ _ _ h (wf_moves_cons trivial hwf)
      exact ⟨A, (expand_moves_cons (MV (S sl ofs ty) (R dst)) accu b).symm.trans B⟩
    | Lsetstack src sl ofs ty =>
      simp only [extract_moves] at h
      obtain ⟨A, B⟩ := ih _ _ _ h (wf_moves_cons trivial hwf)
      exact ⟨A, (expand_moves_cons (MV (R src) (S sl ofs ty)) accu b).symm.trans B⟩
    | _ =>
      simp only [extract_moves, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨wf_moves_reverse hwf, rfl⟩

theorem extract_moves_sound :
    ∀ b mv b',
    extract_moves [] b = (mv, b') →
    wf_moves mv ∧ b = expand_moves mv b' := by
  intro b mv b' h
  have := extract_moves_ind b [] mv b' h (fun _ h => nomatch h)
  simpa [expand_moves] using this

-- Lean: Rocq's local assertion `IND` of `extract_moves_ext_sound`.
private theorem extract_moves_ext_ind :
    ∀ b accu mv b',
    extract_moves_ext accu b = (mv, b') →
    wf_moves accu →
    wf_moves mv ∧ expand_moves (List.reverse accu) b = expand_moves mv b' := by
  intro b
  induction b with
  | nil =>
    intro accu mv b' h hwf
    simp only [extract_moves_ext, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨wf_moves_reverse hwf, rfl⟩
  | cons i b ih =>
    intro accu mv b' h hwf
    cases i with
    | Lop op args res =>
      simp only [extract_moves_ext] at h
      split at h
      · rename_i arg _
        obtain ⟨A, B⟩ := ih _ _ _ h (wf_moves_cons trivial hwf)
        exact ⟨A, (expand_moves_cons (MV (R arg) (R res)) accu b).symm.trans B⟩
      · rename_i arg1 arg2 _
        obtain ⟨A, B⟩ := ih _ _ _ h (wf_moves_cons trivial hwf)
        exact ⟨A, (expand_moves_cons (MVmakelong arg1 arg2 res) accu b).symm.trans B⟩
      · rename_i arg _
        obtain ⟨A, B⟩ := ih _ _ _ h (wf_moves_cons trivial hwf)
        exact ⟨A, (expand_moves_cons (MVlowlong arg res) accu b).symm.trans B⟩
      · rename_i arg _
        obtain ⟨A, B⟩ := ih _ _ _ h (wf_moves_cons trivial hwf)
        exact ⟨A, (expand_moves_cons (MVhighlong arg res) accu b).symm.trans B⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨wf_moves_reverse hwf, rfl⟩
    | Lgetstack sl ofs ty dst =>
      simp only [extract_moves_ext] at h
      obtain ⟨A, B⟩ := ih _ _ _ h (wf_moves_cons trivial hwf)
      exact ⟨A, (expand_moves_cons (MV (S sl ofs ty) (R dst)) accu b).symm.trans B⟩
    | Lsetstack src sl ofs ty =>
      simp only [extract_moves_ext] at h
      obtain ⟨A, B⟩ := ih _ _ _ h (wf_moves_cons trivial hwf)
      exact ⟨A, (expand_moves_cons (MV (R src) (S sl ofs ty)) accu b).symm.trans B⟩
    | _ =>
      simp only [extract_moves_ext, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨wf_moves_reverse hwf, rfl⟩

theorem extract_moves_ext_sound :
    ∀ b mv b',
    extract_moves_ext [] b = (mv, b') →
    wf_moves mv ∧ b = expand_moves mv b' := by
  intro b mv b' h
  have := extract_moves_ext_ind b [] mv b' h (fun _ h => nomatch h)
  simpa [expand_moves] using this

theorem check_succ_sound :
    ∀ s b, check_succ s b = true → ∃ k, b = Lbranch s :: k := by
  intro s b h
  cases b with
  | nil => simp [check_succ] at h
  | cons i k =>
    cases i <;> simp [check_succ] at h
    case Lbranch s' => subst s'; exact ⟨k, rfl⟩

-- Rocq: Ltac UseParsingLemmas := match goal with | [ H: extract_moves nil _ = (_, _) |- _ ] => destruct (extract_moves_sound _ _ _ H); clear H; subst; UseParsingLemmas | [ H: extract_moves_ext nil _ = (_, _) |- _ ] => destruct (extract_moves_ext_sound _ _ _ H); clear H; subst; UseParsingLemmas | [ H: check_succ _ _ = true |- _ ] => try (discriminate H); destruct (check_succ_sound _ _ H); clear H; subst; UseParsingLemmas | _ => idtac end.


-- Lean: `Archi.splitlong` is `false` on x86-64 (the `splitlong` branches of `pair_instr_block`
-- are dead).
private theorem splitlong_false : Archi.splitlong = false := rfl

-- Lean: Rocq's local assertion `OP` of `pair_instr_block_sound`.
private theorem pair_Iop_block_sound :
    ∀ op args res s b bsh,
    pair_Iop_block op args res s b = some bsh → expand_block_shape bsh (.Iop op args res s) b := by
  intro op args res s b bsh h
  unfold pair_Iop_block at h
  cases hx1 : extract_moves [] b with
  | mk mv1 b1 =>
    rw [hx1] at h; dsimp only at h
    obtain ⟨hwf1, rfl⟩ := extract_moves_sound _ _ _ hx1
    cases b1 with
    | nil => simp [check_succ] at h
    | cons i b2 =>
      cases i with
      | Lop op' args' res' =>
        dsimp only at h
        cases hx2 : extract_moves [] b2 with
        | mk mv2 b3 =>
          rw [hx2] at h; dsimp only at h
          obtain ⟨hwf2, rfl⟩ := extract_moves_sound _ _ _ hx2
          by_cases hop : op = op'
          · subst op'
            rw [if_pos rfl] at h
            by_cases hs : check_succ s b3 = true
            · rw [if_pos hs] at h; cases h
              obtain ⟨k, rfl⟩ := check_succ_sound _ _ hs
              exact @expand_block_shape.ebs_op op args res mv1 args' res' mv2 s k hwf1 hwf2
            · rw [if_neg hs] at h; cases h
          · rw [if_neg hop] at h; cases h
      | Lbranch s' =>
        dsimp only at h
        by_cases hs : check_succ s (Lbranch s' :: b2) = true
        · rw [if_pos hs] at h; cases h
          obtain ⟨k, hk⟩ := check_succ_sound _ _ hs
          cases hk
          exact @expand_block_shape.ebs_op_dead op args res mv1 s b2 hwf1
        · rw [if_neg hs] at h; cases h
      | _ => simp [check_succ] at h

-- Lean: the `Inop` case of `pair_instr_block_sound`.
private theorem pair_Inop_sound {s : RTL.node} {b : LTL.bblock} {bsh : block_shape}
    (h : pair_instr_block (.Inop s) b = some bsh) : expand_block_shape bsh (.Inop s) b := by
  simp only [pair_instr_block] at h
  cases hx : extract_moves [] b with
  | mk mv b1 =>
    rw [hx] at h; dsimp only at h
    obtain ⟨hwf, rfl⟩ := extract_moves_sound _ _ _ hx
    by_cases hs : check_succ s b1 = true
    · rw [if_pos hs] at h; cases h
      obtain ⟨k, rfl⟩ := check_succ_sound _ _ hs
      exact @expand_block_shape.ebs_nop mv s k hwf
    · rw [if_neg hs] at h; cases h

-- Lean: the `Iop` case of `pair_instr_block_sound`.
private theorem pair_Iop_sound {op : operation} {args : List reg} {res : reg} {s : RTL.node}
    {b : LTL.bblock} {bsh : block_shape}
    (h : pair_instr_block (.Iop op args res s) b = some bsh) :
    expand_block_shape bsh (.Iop op args res s) b := by
  simp only [pair_instr_block] at h
  split at h
  · rename_i arg _
    cases hx : extract_moves [] b with
    | mk mv b1 =>
      rw [hx] at h; dsimp only at h
      obtain ⟨hwf, rfl⟩ := extract_moves_sound _ _ _ hx
      by_cases hs : check_succ s b1 = true
      · rw [if_pos hs] at h; cases h
        obtain ⟨k, rfl⟩ := check_succ_sound _ _ hs
        exact @expand_block_shape.ebs_move arg res mv s k hwf
      · rw [if_neg hs] at h; cases h
  · rw [if_neg (by simp [splitlong_false])] at h
    exact pair_Iop_block_sound _ _ _ _ _ _ h
  · rw [if_neg (by simp [splitlong_false])] at h
    exact pair_Iop_block_sound _ _ _ _ _ _ h
  · rw [if_neg (by simp [splitlong_false])] at h
    exact pair_Iop_block_sound _ _ _ _ _ _ h
  · exact pair_Iop_block_sound _ _ _ _ _ _ h

-- Lean: the `Iload` case of `pair_instr_block_sound`.
private theorem pair_Iload_sound {chunk : memory_chunk} {addr : addressing} {args : List reg}
    {dst : reg} {s : RTL.node} {b : LTL.bblock} {bsh : block_shape}
    (h : pair_instr_block (.Iload chunk addr args dst s) b = some bsh) :
    expand_block_shape bsh (.Iload chunk addr args dst s) b := by
  simp only [pair_instr_block] at h
  cases hx1 : extract_moves [] b with
  | mk mv1 b1 =>
    rw [hx1] at h; dsimp only at h
    obtain ⟨hwf1, rfl⟩ := extract_moves_sound _ _ _ hx1
    cases b1 with
    | nil => simp [check_succ] at h
    | cons i b2 =>
      cases i with
      | Lload chunk' addr' args' dst' =>
        dsimp only at h
        rw [if_neg (by simp [splitlong_false])] at h
        cases hx2 : extract_moves [] b2 with
        | mk mv2 b3 =>
          rw [hx2] at h; dsimp only at h
          obtain ⟨hwf2, rfl⟩ := extract_moves_sound _ _ _ hx2
          by_cases hc : chunk = chunk'
          · subst chunk'
            rw [if_pos rfl] at h
            by_cases ha : addr = addr'
            · subst addr'
              rw [if_pos rfl] at h
              by_cases hs : check_succ s b3 = true
              · rw [if_pos hs] at h; cases h
                obtain ⟨k, rfl⟩ := check_succ_sound _ _ hs
                exact @expand_block_shape.ebs_load chunk addr args dst mv1 args' dst' mv2 s k hwf1 hwf2
              · rw [if_neg hs] at h; cases h
            · rw [if_neg ha] at h; cases h
          · rw [if_neg hc] at h; cases h
      | Lbranch s' =>
        dsimp only at h
        by_cases hs : check_succ s (Lbranch s' :: b2) = true
        · rw [if_pos hs] at h; cases h
          obtain ⟨k, hk⟩ := check_succ_sound _ _ hs
          cases hk
          exact @expand_block_shape.ebs_load_dead chunk addr args dst mv1 s b2 hwf1
        · rw [if_neg hs] at h; cases h
      | _ => simp [check_succ] at h

-- Lean: the `Istore` case of `pair_instr_block_sound`.
private theorem pair_Istore_sound {chunk : memory_chunk} {addr : addressing} {args : List reg}
    {src : reg} {s : RTL.node} {b : LTL.bblock} {bsh : block_shape}
    (h : pair_instr_block (.Istore chunk addr args src s) b = some bsh) :
    expand_block_shape bsh (.Istore chunk addr args src s) b := by
  simp only [pair_instr_block] at h
  cases hx1 : extract_moves [] b with
  | mk mv1 b1 =>
    rw [hx1] at h; dsimp only at h
    obtain ⟨hwf1, rfl⟩ := extract_moves_sound _ _ _ hx1
    cases b1 with
    | nil => simp at h
    | cons i b2 =>
      cases i with
      | Lstore chunk' addr' args' src' =>
        dsimp only at h
        rw [if_neg (by simp [splitlong_false])] at h
        by_cases hc : chunk = chunk'
        · subst chunk'
          rw [if_pos rfl] at h
          by_cases ha : addr = addr'
          · subst addr'
            rw [if_pos rfl] at h
            by_cases hs : check_succ s b2 = true
            · rw [if_pos hs] at h; cases h
              obtain ⟨k, rfl⟩ := check_succ_sound _ _ hs
              exact @expand_block_shape.ebs_store chunk addr args src mv1 args' src' s k hwf1
            · rw [if_neg hs] at h; cases h
          · rw [if_neg ha] at h; cases h
        · rw [if_neg hc] at h; cases h
      | _ => simp at h

-- Lean: the `Icall` case of `pair_instr_block_sound`.
private theorem pair_Icall_sound {sg : signature} {ros : reg ⊕ ident} {args : List reg}
    {res : reg} {s : RTL.node} {b : LTL.bblock} {bsh : block_shape}
    (h : pair_instr_block (.Icall sg ros args res s) b = some bsh) :
    expand_block_shape bsh (.Icall sg ros args res s) b := by
  simp only [pair_instr_block] at h
  cases hx1 : extract_moves_ext [] b with
  | mk mv1 b1 =>
    rw [hx1] at h; dsimp only at h
    obtain ⟨hwf1, rfl⟩ := extract_moves_ext_sound _ _ _ hx1
    cases b1 with
    | nil => simp at h
    | cons i b2 =>
      cases i with
      | Lcall sg' ros' =>
        dsimp only at h
        cases hx2 : extract_moves_ext [] b2 with
        | mk mv2 b3 =>
          rw [hx2] at h; dsimp only at h
          obtain ⟨hwf2, rfl⟩ := extract_moves_ext_sound _ _ _ hx2
          by_cases hsg : sg = sg'
          · subst sg'
            rw [if_pos rfl] at h
            by_cases hs : check_succ s b3 = true
            · rw [if_pos hs] at h; cases h
              obtain ⟨k, rfl⟩ := check_succ_sound _ _ hs
              exact @expand_block_shape.ebs_call sg ros args res mv1 ros' mv2 s k hwf1 hwf2
            · rw [if_neg hs] at h; cases h
          · rw [if_neg hsg] at h; cases h
      | _ => simp at h

-- Lean: the `Itailcall` case of `pair_instr_block_sound`.
private theorem pair_Itailcall_sound {sg : signature} {ros : reg ⊕ ident} {args : List reg}
    {b : LTL.bblock} {bsh : block_shape}
    (h : pair_instr_block (.Itailcall sg ros args) b = some bsh) :
    expand_block_shape bsh (.Itailcall sg ros args) b := by
  simp only [pair_instr_block] at h
  cases hx1 : extract_moves_ext [] b with
  | mk mv1 b1 =>
    rw [hx1] at h; dsimp only at h
    obtain ⟨hwf1, rfl⟩ := extract_moves_ext_sound _ _ _ hx1
    cases b1 with
    | nil => simp at h
    | cons i b2 =>
      cases i with
      | Ltailcall sg' ros' =>
        dsimp only at h
        by_cases hsg : sg = sg'
        · subst sg'
          rw [if_pos rfl] at h; cases h
          exact @expand_block_shape.ebs_tailcall sg ros args mv1 ros' b2 hwf1
        · rw [if_neg hsg] at h; cases h
      | _ => simp at h

-- Lean: the `Ibuiltin` case of `pair_instr_block_sound`.
private theorem pair_Ibuiltin_sound {ef : external_function} {args : List (builtin_arg reg)}
    {res : builtin_res reg} {s : RTL.node} {b : LTL.bblock} {bsh : block_shape}
    (h : pair_instr_block (.Ibuiltin ef args res s) b = some bsh) :
    expand_block_shape bsh (.Ibuiltin ef args res s) b := by
  simp only [pair_instr_block] at h
  cases hx1 : extract_moves [] b with
  | mk mv1 b1 =>
    rw [hx1] at h; dsimp only at h
    obtain ⟨hwf1, rfl⟩ := extract_moves_sound _ _ _ hx1
    cases b1 with
    | nil => simp at h
    | cons i b2 =>
      cases i with
      | Lbuiltin ef' args' res' =>
        dsimp only at h
        cases hx2 : extract_moves [] b2 with
        | mk mv2 b3 =>
          rw [hx2] at h; dsimp only at h
          obtain ⟨hwf2, rfl⟩ := extract_moves_sound _ _ _ hx2
          by_cases hef : ef = ef'
          · subst ef'
            rw [if_pos rfl] at h
            by_cases hs : check_succ s b3 = true
            · rw [if_pos hs] at h; cases h
              obtain ⟨k, rfl⟩ := check_succ_sound _ _ hs
              exact @expand_block_shape.ebs_builtin ef args res mv1 args' res' mv2 s k hwf1 hwf2
            · rw [if_neg hs] at h; cases h
          · rw [if_neg hef] at h; cases h
      | _ => simp at h

-- Lean: the `Icond` case of `pair_instr_block_sound`.
private theorem pair_Icond_sound {cond : condition} {args : List reg} {s1 s2 : RTL.node}
    {b : LTL.bblock} {bsh : block_shape}
    (h : pair_instr_block (.Icond cond args s1 s2) b = some bsh) :
    expand_block_shape bsh (.Icond cond args s1 s2) b := by
  simp only [pair_instr_block] at h
  cases hx1 : extract_moves [] b with
  | mk mv1 b1 =>
    rw [hx1] at h; dsimp only at h
    obtain ⟨hwf1, rfl⟩ := extract_moves_sound _ _ _ hx1
    cases b1 with
    | nil => simp at h
    | cons i b2 =>
      cases i with
      | Lcond cond' args' s1' s2' =>
        dsimp only at h
        by_cases hc : cond = cond'
        · subst cond'
          rw [if_pos rfl] at h
          by_cases h1 : s1 = s1'
          · subst s1'
            rw [if_pos rfl] at h
            by_cases h2 : s2 = s2'
            · subst s2'
              rw [if_pos rfl] at h; cases h
              exact @expand_block_shape.ebs_cond cond args mv1 args' s1 s2 b2 hwf1
            · rw [if_neg h2] at h; cases h
          · rw [if_neg h1] at h; cases h
        · rw [if_neg hc] at h; cases h
      | _ => simp at h

-- Lean: the `Ijumptable` case of `pair_instr_block_sound`.
private theorem pair_Ijumptable_sound {arg : reg} {tbl : List RTL.node}
    {b : LTL.bblock} {bsh : block_shape}
    (h : pair_instr_block (.Ijumptable arg tbl) b = some bsh) :
    expand_block_shape bsh (.Ijumptable arg tbl) b := by
  simp only [pair_instr_block] at h
  cases hx1 : extract_moves [] b with
  | mk mv1 b1 =>
    rw [hx1] at h; dsimp only at h
    obtain ⟨hwf1, rfl⟩ := extract_moves_sound _ _ _ hx1
    cases b1 with
    | nil => simp at h
    | cons i b2 =>
      cases i with
      | Ljumptable arg' tbl' =>
        dsimp only at h
        by_cases ht : tbl = tbl'
        · subst tbl'
          rw [if_pos rfl] at h; cases h
          exact @expand_block_shape.ebs_jumptable arg mv1 arg' tbl b2 hwf1
        · rw [if_neg ht] at h; cases h
      | _ => simp at h

-- Lean: the `Ireturn` case of `pair_instr_block_sound`.
private theorem pair_Ireturn_sound {arg : Option reg} {b : LTL.bblock} {bsh : block_shape}
    (h : pair_instr_block (.Ireturn arg) b = some bsh) :
    expand_block_shape bsh (.Ireturn arg) b := by
  simp only [pair_instr_block] at h
  cases hx1 : extract_moves_ext [] b with
  | mk mv1 b1 =>
    rw [hx1] at h; dsimp only at h
    obtain ⟨hwf1, rfl⟩ := extract_moves_ext_sound _ _ _ hx1
    cases b1 with
    | nil => simp at h
    | cons i b2 =>
      cases i with
      | Lreturn =>
        dsimp only at h; cases h
        exact @expand_block_shape.ebs_return arg mv1 b2 hwf1
      | _ => simp at h

theorem pair_instr_block_sound :
    ∀ i b bsh,
    pair_instr_block i b = some bsh → expand_block_shape bsh i b := by
  intro i b bsh h
  cases i with
  | Inop => exact pair_Inop_sound h
  | Iop => exact pair_Iop_sound h
  | Iload => exact pair_Iload_sound h
  | Istore => exact pair_Istore_sound h
  | Icall => exact pair_Icall_sound h
  | Itailcall => exact pair_Itailcall_sound h
  | Ibuiltin => exact pair_Ibuiltin_sound h
  | Icond => exact pair_Icond_sound h
  | Ijumptable => exact pair_Ijumptable_sound h
  | Ireturn => exact pair_Ireturn_sound h

theorem matching_instr_block :
    ∀ f1 f2 pc bsh i,
    PTree.get pc (pair_codes f1 f2) = some bsh →
    PTree.get pc (RTL.fn_code f1) = some i →
    ∃ b, PTree.get pc (LTL.fn_code f2) = some b ∧ expand_block_shape bsh i b := by
  intro f1 f2 pc bsh i H H0
  unfold pair_codes at H
  rw [PTree.gcombine _ rfl, H0] at H
  cases hb : PTree.get pc (LTL.fn_code f2) with
  | none => rw [hb] at H; cases H
  | some b =>
    rw [hb] at H
    exact ⟨b, rfl, pair_instr_block_sound _ _ _ H⟩



/-! # Properties of equations -/

end STRUCTURAL

-- Rocq: Module ESF := FSetFacts.Facts(EqSet).
-- Rocq: Module ESP := FSetProperties.Properties(EqSet).
-- Rocq: Module ESD := FSetDecide.Decide(EqSet).
-- (Lean: the facts are the Lean-only `FSetAVL.add_iff`, `remove_iff`, `In_dec`, `fold_rec`;
-- Rocq's `fsetdec` has no Lean counterpart: the proofs use the membership lemmas below.)

def sel_val : equation_kind → val → val
  | .Full, value => value
  | .Low, value => Val.loword value
  | .High, value => Val.hiword value

/-- A set of equations `e` is satisfied in a RTL pseudoreg state `rs`
  and an LTL location state `ls` if, for every equation `r = l [k]` in `e`,
  `sel_val k (rs#r)` (the `k` fragment of `r`'s value in the RTL code)
  is less defined than `ls l` (the value of `l` in the LTL code). -/
def satisf (rs : RTL.regset) (ls : LTL.locset) (e : eqs) : Prop :=
  ∀ q, EqSet.In q e → Val.lessdef (sel_val (ekind q) rs#(ereg q)) (ls (eloc q))

-- Lean: membership in `add_equation`/`remove_equation` (Rocq: `ESF.add_iff`, `ESF.remove_iff`,
-- `fsetdec`).
private theorem In_add_equation {q q' : Allocation.equation} {e : Allocation.eqs} :
    EqSet.In q' (add_equation q e) ↔ q = q' ∨ EqSet.In q' e := FSetAVL.add_iff

-- Lean: see `In_add_equation`.
private theorem In_remove_equation {q q' : Allocation.equation} {e : Allocation.eqs} :
    EqSet.In q' (remove_equation q e) ↔ EqSet.In q' e ∧ q ≠ q' := FSetAVL.remove_iff

-- Lean: see `In_add_equation`.
private theorem memRemoveEquation {wanted removed : Allocation.equation} {e : Allocation.eqs}
    (hmem : EqSet.In wanted e) (hne : wanted ≠ removed) :
    EqSet.In wanted (remove_equation removed e) :=
  In_remove_equation.mpr ⟨hmem, fun h => hne h.symm⟩

-- Lean: `empty_eqs` has no element (Rocq: `fsetdec`).
private theorem not_In_empty_eqs {q : Allocation.equation} : ¬ EqSet.In q empty_eqs :=
  FSetAVL.empty_1 (X := EqSet.X) q

theorem empty_eqs_satisf :
    ∀ rs ls, satisf rs ls empty_eqs := fun _ _ _ h => absurd h not_In_empty_eqs

theorem satisf_incr :
    ∀ rs ls (e1 e2 : eqs),
    satisf rs ls e2 → EqSet.Subset e1 e2 → satisf rs ls e1 := by
  intro regs locs left right h hsub equation hmem
  exact h equation (hsub equation hmem)

theorem satisf_undef_reg :
    ∀ rs ls e r,
    satisf rs ls e →
    satisf (rs#r <- .Vundef) ls e := by
  intro regs locs e reg hsat q hmem
  by_cases hzero : reg = 0
  · subst reg
    have hset : PTree.set 0 Vundef regs.tree = regs.tree := by
      rw [PTree.set.eq_def]
      simp
    simpa [PMap.set, PMap.get, hset] using hsat q hmem
  · by_cases heq : ereg q = reg
    · subst reg
      have hpos : 1 ≤ ereg q := Nat.one_le_iff_ne_zero.mpr hzero
      rw [show (regs.set (ereg q) .Vundef).get (ereg q) = .Vundef by
        simp [PMap.set, PMap.get, Maps.PTree.gss _ hpos _ _]]
      cases ekind q <;> exact .lessdef_undef _
    · rw [show (regs.set reg .Vundef).get (ereg q) = regs.get (ereg q) by
        simp [PMap.set, PMap.get, Maps.PTree.gso _ _ _ _ heq]]
      exact hsat q hmem

theorem add_equation_lessdef :
    ∀ rs ls q e,
    satisf rs ls (add_equation q e) → Val.lessdef (sel_val (ekind q) rs#(ereg q)) (ls (eloc q)) :=
  fun _ _ q _ h => h q (In_add_equation.mpr (Or.inl rfl))

theorem add_equation_satisf :
    ∀ rs ls q e,
    satisf rs ls (add_equation q e) → satisf rs ls e :=
  fun rs ls _ _ h => satisf_incr rs ls _ _ h (fun _ hm => In_add_equation.mpr (Or.inr hm))

theorem add_equations_satisf :
    ∀ rs ls rl ml e e',
    add_equations rl ml e = some e' →
    satisf rs ls e' → satisf rs ls e := by
  intro regs locs source
  induction source with
  | nil =>
    intro target e e' hadd hsat
    cases target <;> simp [add_equations] at hadd
    subst hadd; exact hsat
  | cons reg source ih =>
      intro target e e' hadd hsat
      cases target with
      | nil => simp [add_equations] at hadd
      | cons mreg target =>
          exact add_equation_satisf _ _ _ _ (ih _ _ _ hadd hsat)

theorem add_equations_lessdef :
    ∀ rs ls rl ml e e',
    add_equations rl ml e = some e' →
    satisf rs ls e' →
    Val.lessdef_list (rs##rl) (LTL.reglist ls ml) := by
  intro regs locs source
  induction source with
  | nil =>
      intro target e e' hadd hsat
      cases target with
      | nil => exact .lessdef_list_nil
      | cons => simp [add_equations] at hadd
  | cons reg source ih =>
      intro target e e' hadd hsat
      cases target with
      | nil => simp [add_equations] at hadd
      | cons mreg target =>
          simp only [add_equations] at hadd
          apply Val.lessdef_list.lessdef_list_cons
          · exact add_equation_lessdef _ _ (Eq Full reg (R mreg)) _
              (add_equations_satisf _ _ _ _ _ _ hadd hsat)
          · exact ih _ _ _ hadd hsat

theorem add_equations_args_satisf :
    ∀ rs ls rl tyl ll e e',
    add_equations_args rl tyl ll e = some e' →
    satisf rs ls e' → satisf rs ls e := by
  intro regs locs source
  induction source with
  | nil =>
    intro tys target e e' hadd hsat
    cases tys <;> cases target <;> simp [add_equations_args] at hadd
    subst hadd; exact hsat
  | cons reg source ih =>
      intro tys target e e' hadd hsat
      cases tys with
      | nil => simp [add_equations_args] at hadd
      | cons ty tys =>
          cases target with
          | nil => simp [add_equations_args] at hadd
          | cons pair target =>
              cases pair with
              | One loc => exact add_equation_satisf _ _ _ _ (ih _ _ _ _ hadd hsat)
              | Twolong high low =>
                  cases ty <;> simp [add_equations_args, Archi.ptr64] at hadd

theorem val_longofwords_eq_1 :
    ∀ v,
    Values.Val.has_type v .Tlong → Archi.ptr64 = false →
    Values.Val.longofwords (Values.Val.hiword v) (Values.Val.loword v) = v := by
  intro v H H0
  cases v <;> simp_all [Values.Val.has_type, Values.Val.longofwords, Values.Val.hiword,
    Values.Val.loword, Int64.ofwords_recompose]

theorem val_longofwords_eq_2 :
    ∀ v,
    Values.Val.has_type v .Tlong → Archi.splitlong = true →
    Values.Val.longofwords (Values.Val.hiword v) (Values.Val.loword v) = v := by
  intro v H H0
  exact val_longofwords_eq_1 v H (Archi.splitlong_ptr32 H0)

theorem add_equations_args_lessdef :
    ∀ rs ls rl tyl ll e e',
    add_equations_args rl tyl ll e = some e' →
    satisf rs ls e' →
    Values.Val.has_type_list (rs##rl) tyl →
    Val.lessdef_list (rs##rl) (List.map (fun p => Locmap.getpair p ls) ll) := by
  intro regs locs source
  induction source with
  | nil =>
      intro tys target e e' hadd hsat htypes
      cases tys <;> cases target <;> simp_all [add_equations_args]
      exact .lessdef_list_nil
  | cons reg source ih =>
      intro tys target e e' hadd hsat htypes
      cases tys with
      | nil => simp [Values.Val.has_type_list] at htypes
      | cons ty tys =>
          cases target with
          | nil => simp [add_equations_args] at hadd
          | cons pair target =>
              cases pair with
              | One loc =>
                  apply Val.lessdef_list.lessdef_list_cons
                  · exact add_equation_lessdef _ _ (Eq Full reg loc) _
                      (add_equations_args_satisf _ _ _ _ _ _ _ hadd hsat)
                  · exact ih _ _ _ _ hadd hsat htypes.2
              | Twolong high low =>
                  cases ty <;> simp [add_equations_args, Archi.ptr64] at hadd

theorem add_equation_ros_satisf :
    ∀ rs ls ros mos e e',
    add_equation_ros ros mos e = some e' →
    satisf rs ls e' → satisf rs ls e := by
  intro regs locs source target e e' hadd hsat
  cases source <;> cases target <;> simp only [add_equation_ros] at hadd
  · cases hadd; exact add_equation_satisf _ _ _ _ hsat
  · contradiction
  · contradiction
  · split at hadd
    · cases hadd; exact hsat
    · contradiction

theorem remove_equation_satisf :
    ∀ rs ls q e,
    satisf rs ls e → satisf rs ls (remove_equation q e) :=
  fun rs ls _ _ h => satisf_incr rs ls _ _ h (fun _ hm => (In_remove_equation.mp hm).1)

theorem remove_equation_res_satisf :
    ∀ rs ls r l e e',
    remove_equations_res r l e = some e' →
    satisf rs ls e → satisf rs ls e' := by
  intro regs locs reg pair e e' hremove hsat
  cases pair with
  | One mreg =>
      simp only [remove_equations_res] at hremove
      cases hremove
      exact remove_equation_satisf _ _ _ _ hsat
  | Twolong high low =>
      simp only [remove_equations_res] at hremove
      split at hremove
      · contradiction
      · cases hremove
        exact remove_equation_satisf _ _ _ _ (remove_equation_satisf _ _ _ _ hsat)

theorem select_reg_l_monotone :
    ∀ r q1 q2,
    OrderedEquation.eq q1 q2 ∨ OrderedEquation.lt q1 q2 →
    select_reg_l r q1 = true → select_reg_l r q2 = true := by
  unfold select_reg_l; intro r q1 q2 H H0
  simp only [decide_eq_true_eq] at H0 ⊢
  rcases H with H | H
  · unfold OrderedEquation.eq at H; subst H; exact H0
  · unfold OrderedEquation.lt at H
    rcases H with A | ⟨A, _⟩
    · exact Nat.le_trans H0 (Nat.le_of_lt A)
    · rw [← A]; exact H0

theorem select_reg_h_monotone :
    ∀ r q1 q2,
    OrderedEquation.eq q1 q2 ∨ OrderedEquation.lt q2 q1 →
    select_reg_h r q1 = true → select_reg_h r q2 = true := by
  unfold select_reg_h; intro r q1 q2 H H0
  simp only [decide_eq_true_eq] at H0 ⊢
  rcases H with H | H
  · unfold OrderedEquation.eq at H; subst H; exact H0
  · unfold OrderedEquation.lt at H
    rcases H with A | ⟨A, _⟩
    · exact Nat.le_trans (Nat.le_of_lt A) H0
    · rw [A]; exact H0

theorem select_reg_charact :
    ∀ r q, select_reg_l r q = true ∧ select_reg_h r q = true ↔ ereg q = r := by
  intro r q
  unfold select_reg_l select_reg_h
  simp only [decide_eq_true_eq]
  constructor
  · intro ⟨A, B⟩; exact Nat.le_antisymm B A
  · intro H; rw [H]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem reg_unconstrained_sound :
    ∀ r e q,
    reg_unconstrained r e = true →
    EqSet.In q e →
    ereg q ≠ r := by
  intro reg e q h hmem heq
  have H : EqSet.mem_between (select_reg_l reg) (select_reg_h reg) (eqs1 e) = true :=
    FSetAVLplus.Make.mem_between_2 _ _ (select_reg_l_monotone reg) (select_reg_h_monotone reg)
      q (eqs1 e) hmem ((select_reg_charact reg q).mpr heq).1
      ((select_reg_charact reg q).mpr heq).2
  simp [reg_unconstrained, H] at h

theorem reg_unconstrained_satisf :
    ∀ r e rs ls v,
    reg_unconstrained r e = true →
    satisf rs ls e →
    satisf (rs#r <- v) ls e := by
  intro reg e regs locs value hfree hsat q hmem
  have hne := reg_unconstrained_sound _ _ _ hfree hmem
  rw [show (regs.set reg value).get (ereg q) = regs.get (ereg q) by
    simp [PMap.set, PMap.get, Maps.PTree.gso _ _ _ _ hne]]
  exact hsat q hmem

-- Lean: `select_loc_l l q` as a proposition (Rocq unfolds the `match` on `OrderedLoc.compare`).
private theorem select_loc_l_iff (l : loc) (q : Allocation.equation) :
    select_loc_l l q = true ↔ ¬ OrderedLoc.lt (eloc q) (OrderedLoc.diff_low_bound l) := by
  unfold select_loc_l
  split
  · rename_i a _
    simp only [Bool.false_eq_true, false_iff, Classical.not_not]
    exact a
  · rename_i hx
    simp only [true_iff]
    intro hlt
    revert hx
    cases OrderedLoc.compare (eloc q) (OrderedLoc.diff_low_bound l) with
    | LT a => intro hx; exact absurd rfl (hx a)
    | EQ e => intro _; exact OrderedLoc.lt_not_eq _ _ hlt e
    | GT g => intro _; exact OrderedLoc.lt_not_eq _ _ (OrderedLoc.lt_trans _ _ _ hlt g) rfl

-- Lean: `select_loc_h l q` as a proposition (see `select_loc_l_iff`).
private theorem select_loc_h_iff (l : loc) (q : Allocation.equation) :
    select_loc_h l q = true ↔ ¬ OrderedLoc.lt (OrderedLoc.diff_high_bound l) (eloc q) := by
  unfold select_loc_h
  split
  · rename_i a _
    simp only [Bool.false_eq_true, false_iff, Classical.not_not]
    exact a
  · rename_i hx
    simp only [true_iff]
    intro hlt
    revert hx
    cases OrderedLoc.compare (eloc q) (OrderedLoc.diff_high_bound l) with
    | GT a => intro hx; exact absurd rfl (hx a)
    | EQ e => intro _; exact OrderedLoc.lt_not_eq _ _ hlt (OrderedLoc.eq_sym _ _ e)
    | LT g => intro _; exact OrderedLoc.lt_not_eq _ _ (OrderedLoc.lt_trans _ _ _ hlt g) rfl

theorem select_loc_l_monotone :
    ∀ l q1 q2,
    OrderedEquation'.eq q1 q2 ∨ OrderedEquation'.lt q1 q2 →
    select_loc_l l q1 = true → select_loc_l l q2 = true := by
  intro l q1 q2 H H0
  rw [select_loc_l_iff] at H0 ⊢
  rcases H with H | H
  · unfold OrderedEquation'.eq at H; subst H; exact H0
  · unfold OrderedEquation'.lt at H
    rcases H with H1 | ⟨H1, _⟩
    · exact fun h => H0 (OrderedLoc.lt_trans _ _ _ H1 h)
    · rw [← H1]; exact H0

theorem select_loc_h_monotone :
    ∀ l q1 q2,
    OrderedEquation'.eq q1 q2 ∨ OrderedEquation'.lt q2 q1 →
    select_loc_h l q1 = true → select_loc_h l q2 = true := by
  intro l q1 q2 H H0
  rw [select_loc_h_iff] at H0 ⊢
  rcases H with H | H
  · unfold OrderedEquation'.eq at H; subst H; exact H0
  · unfold OrderedEquation'.lt at H
    rcases H with H1 | ⟨H1, _⟩
    · exact fun h => H0 (OrderedLoc.lt_trans _ _ _ h H1)
    · rw [H1]; exact H0

theorem select_loc_charact :
    ∀ l q,
    select_loc_l l q = false ∨ select_loc_h l q = false ↔ Loc.diff l (eloc q) := by
  intro l q
  simp only [Bool.eq_false_iff, ne_eq, select_loc_l_iff, select_loc_h_iff, Classical.not_not]
  constructor
  · intro H
    exact OrderedLoc.outside_interval_diff _ _ H
  · intro H
    exact OrderedLoc.diff_outside_interval _ _ H

theorem loc_unconstrained_sound :
    ∀ l e q,
    loc_unconstrained l e = true →
    EqSet.In q e →
    Loc.diff l (eloc q) := by
  intro loc e q h hmem
  cases SL : select_loc_l loc q
  · exact (select_loc_charact loc q).mp (.inl SL)
  · cases SH : select_loc_h loc q
    · exact (select_loc_charact loc q).mp (.inr SH)
    · have H : EqSet2.mem_between (select_loc_l loc) (select_loc_h loc) (eqs2 e) = true :=
        FSetAVLplus.Make.mem_between_2 (X := EqSet2.X) _ _ (select_loc_l_monotone loc) (select_loc_h_monotone loc)
          q (eqs2 e) ((eqs_same e q).mpr hmem) SL SH
      simp [loc_unconstrained, H] at h

theorem loc_unconstrained_satisf :
    ∀ rs ls k r mr e v,
    let l := R mr
    satisf rs ls (remove_equation (Eq k r l) e) →
    loc_unconstrained (R mr) (remove_equation (Eq k r l) e) = true →
    Val.lessdef (sel_val k rs#r) v →
    satisf rs (Locmap.set l v ls) e := by
  intro regs locs k r mr e v l hsat hfree hvalue q hmem
  by_cases heq : q = Eq k r l
  · subst q
    rw [Locmap.gss_reg]
    exact hvalue
  · have hremoved := memRemoveEquation hmem heq
    rw [Locations.Locmap.gso _ _ _ _ (loc_unconstrained_sound _ _ _ hfree hremoved)]
    exact hsat q hremoved

theorem reg_loc_unconstrained_sound :
    ∀ r l e q,
    reg_loc_unconstrained r l e = true →
    EqSet.In q e →
    ereg q ≠ r ∧ Loc.diff l (eloc q) := by
  intro reg loc eqs equation h hmem
  simp only [reg_loc_unconstrained, Bool.and_eq_true] at h
  exact ⟨reg_unconstrained_sound _ _ _ h.1 hmem, loc_unconstrained_sound _ _ _ h.2 hmem⟩

theorem parallel_assignment_satisf :
    ∀ k r, 0 < r → ∀ mr e rs ls v v',
    let l := R mr
    Val.lessdef (sel_val k v) v' →
    reg_loc_unconstrained r (R mr) (remove_equation (Eq k r l) e) = true →
    satisf rs ls (remove_equation (Eq k r l) e) →
    satisf (rs#r <- v) (Locmap.set l v' ls) e := by
  intro kind reg hreg mreg eqs regs locs value targetValue l hvalue hfree hsat equation hmem
  by_cases heq : equation = ⟨kind, reg, .R mreg⟩
  · subst equation
    have hpos : 1 ≤ reg := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hreg)
    have hget : (regs.set reg value).get reg = value := by
      simp [PMap.set, PMap.get, Maps.PTree.gss _ hpos _ _]
    rw [hget, Locmap.gss_reg]
    exact hvalue
  · have hremoved := memRemoveEquation hmem heq
    obtain ⟨hregne, hloc⟩ := reg_loc_unconstrained_sound _ _ _ _ hfree hremoved
    rw [show (regs.set reg value).get equation.ereg = regs.get equation.ereg by
      simp [PMap.set, PMap.get, Maps.PTree.gso _ _ _ _ hregne]]
    rw [Locations.Locmap.gso _ _ _ _ hloc]
    exact hsat equation hremoved

theorem parallel_assignment_satisf_2 :
    ∀ rs ls res, 0 < res → ∀ res' e e' v v',
    remove_equations_res res res' e = some e' →
    satisf rs ls e' →
    reg_unconstrained res e' = true →
    List.all (List.map R (AST.regs_of_rpair res')) (fun l => loc_unconstrained l e') = true →
    Val.lessdef v v' →
    satisf (rs#res <- v) (Locmap.setpair res' v' ls) e := by
  intro rs ls res hres res' e e' v v' H H0 H1 H2 H3
  have hget : (rs.set res v).get res = v := by
    simp [PMap.set, PMap.get, Maps.PTree.gss _ hres _ _]
  cases res' with
  | One mr =>
      simp only [remove_equations_res] at H
      cases H
      simp only [AST.regs_of_rpair, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        Bool.and_true] at H2
      exact parallel_assignment_satisf .Full res hres mr _ rs ls v v' H3
        (by simp only [reg_loc_unconstrained, H1, H2, Bool.and_self]) H0
  | Twolong rhi rlo =>
      simp only [remove_equations_res] at H
      split at H
      · contradiction
      · rename_i hne
        cases H
        simp only [AST.regs_of_rpair, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true] at H2
        intro q A
        by_cases hlo : q = ⟨.Low, res, .R rlo⟩
        · subst q
          simp only [sel_val, hget, Locmap.setpair, Locations.Locmap.setpair]
          rw [Locmap.gss_reg]
          exact (Values.Val.loword_lessdef _ _ (H3))
        · by_cases hhi : q = ⟨.High, res, .R rhi⟩
          · subst q
            simp only [sel_val, hget, Locmap.setpair, Locations.Locmap.setpair]
            rw [Locations.Locmap.gso _ _ _ _ (by simpa [Loc.diff] using hne), Locmap.gss_reg]
            exact (Values.Val.hiword_lessdef _ _ (H3))
          · have B : EqSet.In q (remove_equation ⟨.Low, res, .R rlo⟩
                (remove_equation ⟨.High, res, .R rhi⟩ e)) :=
              memRemoveEquation (memRemoveEquation A hhi) hlo
            have hreg := reg_unconstrained_sound _ _ _ H1 B
            rw [show (rs.set res v).get q.ereg = rs.get q.ereg by
              simp [PMap.set, PMap.get, Maps.PTree.gso _ _ _ _ hreg]]
            simp only [Locmap.setpair, Locations.Locmap.setpair]
            rw [Locations.Locmap.gso _ _ _ _ (loc_unconstrained_sound _ _ _ H2.2 B),
              Locations.Locmap.gso _ _ _ _ (loc_unconstrained_sound _ _ _ H2.1 B)]
            exact H0 q B

theorem in_elements_between_1 :
    ∀ r1 s q,
    EqSet.In q (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) s) ↔
      EqSet.In q s ∧ ereg q = r1 := by
  intro r1 s q
  exact (FSetAVLplus.Make.elements_between_iff _ _ (select_reg_l_monotone r1)
    (select_reg_h_monotone r1) q s).trans (and_congr_right fun _ => select_reg_charact r1 q)

theorem in_subst_reg :
    ∀ r1 r2 (q : equation) (e : eqs),
    EqSet.In q e →
    (ereg q = r1 ∧ EqSet.In (Eq (ekind q) r2 (eloc q)) (subst_reg r1 r2 e))
    ∨ (ereg q ≠ r1 ∧ EqSet.In q (subst_reg r1 r2 e)) := by
  intro r1 r2 q e IN0
  unfold subst_reg
  have IN_ELT := in_elements_between_1 r1 (eqs1 e) q
  have H := FSetAVL.fold_rec (X := EqSet.X)
    (fun e1 (e2 : Allocation.eqs) => EqSet.In q e1 → EqSet.In (Eq (ekind q) r2 (eloc q)) e2)
    (fun q e => add_equation (Eq (ekind q) r2 (eloc q)) (remove_equation q e)) e
    (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) (eqs1 e))
    (fun s' hs h => absurd h (hs q))
    (by
      intro x a s' s'' _ _ H1 H2 H3
      rcases (H1 q).mp H3 with hx | hx
      · have hx : x = q := hx
        subst hx
        exact In_add_equation.mpr (Or.inl rfl)
      · by_cases hne : x = Eq (ekind q) r2 (eloc q)
        · subst hne; exact In_add_equation.mpr (Or.inl rfl)
        · exact In_add_equation.mpr (Or.inr (In_remove_equation.mpr ⟨H2 hx, hne⟩)))
  have Q := FSetAVL.fold_rec (X := EqSet.X)
    (fun e1 (e2 : Allocation.eqs) => ¬ EqSet.In q e1 → EqSet.In q e2)
    (fun q e => add_equation (Eq (ekind q) r2 (eloc q)) (remove_equation q e)) e
    (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) (eqs1 e))
    (fun _ _ _ => IN0)
    (by
      intro x a s' s'' _ _ H1 H2 H3
      exact In_add_equation.mpr (Or.inr (In_remove_equation.mpr
        ⟨H2 (fun h => H3 ((H1 q).mpr (Or.inr h))), fun h => H3 ((H1 q).mpr (Or.inl h))⟩)))
  by_cases h : EqSet.In q (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) (eqs1 e))
  · exact Or.inl ⟨(IN_ELT.mp h).2, H h⟩
  · exact Or.inr ⟨fun heq => h (IN_ELT.mpr ⟨IN0, heq⟩), Q h⟩

theorem subst_reg_satisf :
    ∀ src dst, 0 < dst → ∀ rs ls e,
    satisf rs ls (subst_reg dst src e) →
    satisf (rs#dst <- (rs#src)) ls e := by
  intro source dest hdest regs locs eqs hsat
  intro q hmem
  rcases in_subst_reg dest source _ _ hmem with ⟨A, B⟩ | ⟨A, B⟩
  · rw [show (regs.set dest (regs.get source)).get (ereg q) = regs.get source by
      rw [A]; simp [PMap.set, PMap.get, Maps.PTree.gss _ hdest _ _]]
    exact hsat _ B
  · rw [show (regs.set dest (regs.get source)).get (ereg q) = regs.get (ereg q) by
      simp [PMap.set, PMap.get, Maps.PTree.gso _ _ _ _ A]]
    exact hsat q B

theorem in_subst_reg_kind :
    ∀ r1 k1 r2 k2 (q : equation) (e : eqs),
    EqSet.In q e →
    ((ereg q, ekind q) = (r1, k1) ∧ EqSet.In (Eq k2 r2 (eloc q)) (subst_reg_kind r1 k1 r2 k2 e))
    ∨ EqSet.In q (subst_reg_kind r1 k1 r2 k2 e) := by
  intro r1 k1 r2 k2 q e IN0
  unfold subst_reg_kind
  have IN_ELT := in_elements_between_1 r1 (eqs1 e) q
  have H := FSetAVL.fold_rec (X := EqSet.X)
    (fun e1 (e2 : Allocation.eqs) =>
      EqSet.In q e1 → ekind q = k1 → EqSet.In (Eq k2 r2 (eloc q)) e2)
    (fun q e =>
      if ekind q = k1
      then add_equation (Eq k2 r2 (eloc q)) (remove_equation q e)
      else e) e
    (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) (eqs1 e))
    (fun s' hs h => absurd h (hs q))
    (by
      intro x a s' s'' _ _ H1 H2 H3 hk
      rcases (H1 q).mp H3 with hx | hx
      · have hx : x = q := hx
        subst hx
        rw [if_pos hk]
        exact In_add_equation.mpr (Or.inl rfl)
      · by_cases hkx : ekind x = k1
        · rw [if_pos hkx]
          by_cases hne : x = Eq k2 r2 (eloc q)
          · subst hne; exact In_add_equation.mpr (Or.inl rfl)
          · exact In_add_equation.mpr (Or.inr (In_remove_equation.mpr ⟨H2 hx hk, hne⟩))
        · rw [if_neg hkx]; exact H2 hx hk)
  have Q := FSetAVL.fold_rec (X := EqSet.X)
    (fun e1 (e2 : Allocation.eqs) => (¬ EqSet.In q e1 ∨ ekind q ≠ k1) → EqSet.In q e2)
    (fun q e =>
      if ekind q = k1
      then add_equation (Eq k2 r2 (eloc q)) (remove_equation q e)
      else e) e
    (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) (eqs1 e))
    (fun _ _ _ => IN0)
    (by
      intro x a s' s'' _ _ H1 H2 H3
      have H4 : ¬ EqSet.In q s' ∨ ekind q ≠ k1 := by
        rcases H3 with H3 | H3
        · exact Or.inl (fun h => H3 ((H1 q).mpr (Or.inr h)))
        · exact Or.inr H3
      by_cases hkx : ekind x = k1
      · rw [if_pos hkx]
        refine In_add_equation.mpr (Or.inr (In_remove_equation.mpr ⟨H2 H4, fun hxq => ?_⟩))
        have hxq : x = q := hxq
        subst hxq
        rcases H3 with H3 | H3
        · exact H3 ((H1 x).mpr (Or.inl rfl))
        · exact H3 hkx
      · rw [if_neg hkx]; exact H2 H4)
  by_cases h : EqSet.In q (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) (eqs1 e))
  · by_cases hk : ekind q = k1
    · exact Or.inl ⟨by rw [(IN_ELT.mp h).2, hk], H h hk⟩
    · exact Or.inr (Q (Or.inr hk))
  · exact Or.inr (Q (Or.inl h))

theorem subst_reg_kind_satisf_makelong :
    ∀ src1 src2 dst, 0 < dst → ∀ rs ls e,
    let e1 := subst_reg_kind dst High src1 Full e
    let e2 := subst_reg_kind dst Low src2 Full e1
    reg_unconstrained dst e2 = true →
    satisf rs ls e2 →
    satisf (rs#dst <- (Val.longofwords rs#src1 rs#src2)) ls e := by
  intro src1 src2 dst hdst rs ls e
  intro e1 e2 A B q IN
  have hget : (rs.set dst (Val.longofwords (rs.get src1) (rs.get src2))).get dst =
      Val.longofwords (rs.get src1) (rs.get src2) := by
    simp [PMap.set, PMap.get, Maps.PTree.gss _ hdst _ _]
  have hfree := fun q h => reg_unconstrained_sound _ _ q A h
  by_cases hreg : q.ereg = dst
  · rcases in_subst_reg_kind dst .High src1 .Full _ _ IN with
      ⟨C, D⟩ | D
    · simp only [Prod.mk.injEq] at C
      -- q = dst/high: `src1` carries the high word
      rcases in_subst_reg_kind dst .Low src2 .Full _ _ D with
        ⟨E, _⟩ | F
      · simp at E
      · have hsat := B _ F
        rw [hreg, hget, C.2]
        exact (Values.Val.lessdef_trans _ _ _
          (by cases rs.get src1 <;> cases rs.get src2 <;>
                simp [sel_val, Values.Val.hiword, Values.Val.longofwords, Int64.hi_ofwords] <;>
                first | exact .lessdef_refl _ | exact .lessdef_undef _)
          (hsat))
    · rcases in_subst_reg_kind dst .Low src2 .Full _ _ D with
        ⟨E, F⟩ | F
      · simp only [Prod.mk.injEq] at E
        have hsat := B _ F
        rw [hreg, hget, E.2]
        exact (Values.Val.lessdef_trans _ _ _
          (by cases rs.get src1 <;> cases rs.get src2 <;>
                simp [sel_val, Values.Val.loword, Values.Val.longofwords, Int64.lo_ofwords] <;>
                first | exact .lessdef_refl _ | exact .lessdef_undef _)
          (hsat))
      · exact absurd hreg (hfree q F)
  · rw [show (rs.set dst (Val.longofwords (rs.get src1) (rs.get src2))).get q.ereg =
        rs.get q.ereg by simp [PMap.set, PMap.get, Maps.PTree.gso _ _ _ _ hreg]]
    rcases in_subst_reg_kind dst .High src1 .Full _ _ IN with
      ⟨C, _⟩ | D
    · simp only [Prod.mk.injEq] at C; exact absurd C.1 hreg
    · rcases in_subst_reg_kind dst .Low src2 .Full _ _ D with
        ⟨E, _⟩ | F
      · simp only [Prod.mk.injEq] at E; exact absurd E.1 hreg
      · exact B q F

theorem subst_reg_kind_satisf_lowlong :
    ∀ src dst, 0 < dst → ∀ rs ls e,
    let e1 := subst_reg_kind dst Full src Low e
    reg_unconstrained dst e1 = true →
    satisf rs ls e1 →
    satisf (rs#dst <- (Val.loword rs#src)) ls e := by
  intro src dst hdst rs ls e
  intro e1 A B q IN
  have hfree := fun q h => reg_unconstrained_sound _ _ q A h
  by_cases hreg : q.ereg = dst
  · rcases in_subst_reg_kind dst .Full src .Low _ _ IN with
      ⟨C, D⟩ | D
    · simp only [Prod.mk.injEq] at C
      have hsat := B _ D
      rw [hreg, C.2, show (rs.set dst (Val.loword (rs.get src))).get dst = Val.loword (rs.get src) by
        simp [PMap.set, PMap.get, Maps.PTree.gss _ hdst _ _]]
      exact hsat
    · exact absurd hreg (hfree q D)
  · rw [show (rs.set dst (Val.loword (rs.get src))).get q.ereg = rs.get q.ereg by
      simp [PMap.set, PMap.get, Maps.PTree.gso _ _ _ _ hreg]]
    rcases in_subst_reg_kind dst .Full src .Low _ _ IN with
      ⟨C, _⟩ | D
    · simp only [Prod.mk.injEq] at C; exact absurd C.1 hreg
    · exact B q D

theorem subst_reg_kind_satisf_highlong :
    ∀ src dst, 0 < dst → ∀ rs ls e,
    let e1 := subst_reg_kind dst Full src High e
    reg_unconstrained dst e1 = true →
    satisf rs ls e1 →
    satisf (rs#dst <- (Val.hiword rs#src)) ls e := by
  intro src dst hdst rs ls e
  intro e1 A B q IN
  have hfree := fun q h => reg_unconstrained_sound _ _ q A h
  by_cases hreg : q.ereg = dst
  · rcases in_subst_reg_kind dst .Full src .High _ _ IN with
      ⟨C, D⟩ | D
    · simp only [Prod.mk.injEq] at C
      have hsat := B _ D
      rw [hreg, C.2, show (rs.set dst (Val.hiword (rs.get src))).get dst = Val.hiword (rs.get src) by
        simp [PMap.set, PMap.get, Maps.PTree.gss _ hdst _ _]]
      exact hsat
    · exact absurd hreg (hfree q D)
  · rw [show (rs.set dst (Val.hiword (rs.get src))).get q.ereg = rs.get q.ereg by
      simp [PMap.set, PMap.get, Maps.PTree.gso _ _ _ _ hreg]]
    rcases in_subst_reg_kind dst .Full src .High _ _ IN with
      ⟨C, _⟩ | D
    · simp only [Prod.mk.injEq] at C; exact absurd C.1 hreg
    · exact B q D

-- Rocq: Module ESF2 := FSetFacts.Facts(EqSet2).
-- Rocq: Module ESP2 := FSetProperties.Properties(EqSet2).
-- Rocq: Module ESD2 := FSetDecide.Decide(EqSet2).

theorem partial_fold_ind :
    ∀ (A : Type) (P : EqSet2.t → A → Prop) (f : EqSet2.elt → A → Option A) (init final : A)
      (s : EqSet2.t),
    EqSet2.fold
           (fun q opte =>
              match opte with
              | none => none
              | some e => f q e)
           s (some init) = some final →
    (∀ s', FSetAVL.Empty s' → P s' init) →
    (∀ x a' a'' s' s'',
        EqSet2.In x s → ¬ EqSet2.In x s' → FSetAVL.Add x s' s'' →
        f x a' = some a'' → P s' a' → P s'' a'') →
    P s final := by
  intro A P f init final s H H0 H1
  have key := FSetAVL.fold_rec (X := EqSet2.X)
    (fun s1 (opte : Option A) => ∀ e, opte = some e → P s1 e)
    (fun q opte => match opte with | none => none | some e => f q e) (some init) s
    (fun s' hs e he => by cases he; exact H0 s' hs)
    (by
      intro x a s' s'' hx hnx hadd ih e he
      cases a with
      | none => cases he
      | some a => exact H1 x a e s' s'' hx hnx hadd he (ih a rfl))
  exact key final H

theorem in_subst_loc :
    ∀ l1 l2 (q : equation) (e e' : eqs),
    EqSet.In q e →
    subst_loc l1 l2 e = some e' →
    (eloc q = l1 ∧ EqSet.In (Eq (ekind q) (ereg q) l2) e') ∨ (Loc.diff l1 (eloc q) ∧ EqSet.In q e') := by
  intro l1 l2 q e e' IN SUBST
  unfold subst_loc at SUBST
  have A := partial_fold_ind Allocation.eqs
    (fun e1 e2 => EqSet2.In q e1 → eloc q = l1 ∧ EqSet.In (Eq (ekind q) (ereg q) l2) e2)
    (fun q0 e =>
      if l1 = eloc q0 then
        some (add_equation (Eq (ekind q0) (ereg q0) l2) (remove_equation q0 e))
      else none)
    e e' (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
    (by rw [← SUBST]; congr 1; funext q opte; cases opte <;> rfl)
    (fun s' hs h => absurd h (hs q))
    (by
      intro x a' a'' s' s'' _ _ H1 H2 H3 H4
      split at H2
      · rename_i heq
        cases H2
        rcases (H1 q).mp H4 with hx | hx
        · have hx : x = q := hx
          subst hx
          exact ⟨heq.symm, In_add_equation.mpr (Or.inl rfl)⟩
        · obtain ⟨B, C⟩ := H3 hx
          refine ⟨B, ?_⟩
          by_cases hne : x = Eq (ekind q) (ereg q) l2
          · subst hne; exact In_add_equation.mpr (Or.inl rfl)
          · exact In_add_equation.mpr (Or.inr (In_remove_equation.mpr ⟨C, hne⟩))
      · contradiction)
  have B := partial_fold_ind Allocation.eqs
    (fun e1 e2 => ¬ EqSet2.In q e1 → EqSet.In q e2)
    (fun q0 e =>
      if l1 = eloc q0 then
        some (add_equation (Eq (ekind q0) (ereg q0) l2) (remove_equation q0 e))
      else none)
    e e' (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
    (by rw [← SUBST]; congr 1; funext q opte; cases opte <;> rfl)
    (fun _ _ _ => IN)
    (by
      intro x a' a'' s' s'' _ _ H1 H2 H3 H4
      split at H2
      · cases H2
        exact In_add_equation.mpr (Or.inr (In_remove_equation.mpr
          ⟨H3 (fun h => H4 ((H1 q).mpr (Or.inr h))), fun h => H4 ((H1 q).mpr (Or.inl h))⟩))
      · contradiction)
  by_cases h : EqSet2.In q
      (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
  · exact Or.inl (A h)
  · refine Or.inr ⟨?_, B h⟩
    rw [← select_loc_charact]
    cases LL : select_loc_l l1 q
    · exact Or.inl rfl
    · cases LH : select_loc_h l1 q
      · exact Or.inr rfl
      · exact absurd ((FSetAVLplus.Make.elements_between_iff (X := EqSet2.X) _ _
          (select_loc_l_monotone l1) (select_loc_h_monotone l1) q _).mpr
          ⟨(eqs_same e q).mpr IN, LL, LH⟩) h

theorem loc_type_compat_charact :
    ∀ env l e q,
    loc_type_compat env l e = true →
    EqSet.In q e →
    AST.subtype (sel_type (ekind q) (env (ereg q))) (Loc.type l) = true ∨ Loc.diff l (eloc q) := by
  intro env loc eqs equation hcompat hmem
  unfold loc_type_compat at hcompat
  rw [FSetAVLplus.Make.for_all_between_iff (X := EqSet2.X) _ _ _
    (by intro x1 x2 h; have h : x1 = x2 := h; subst h; rfl)
    (select_loc_l_monotone loc) (select_loc_h_monotone loc)] at hcompat
  cases LL : select_loc_l loc equation
  · exact Or.inr ((select_loc_charact _ _).mp (.inl LL))
  · cases LH : select_loc_h loc equation
    · exact Or.inr ((select_loc_charact _ _).mp (.inr LH))
    · exact Or.inl (hcompat equation ((eqs_same _ _).mpr hmem) LL LH)

theorem well_typed_move_charact :
    ∀ env l e k r rs,
    well_typed_move env l e = true →
    EqSet.In (Eq k r l) e →
    RTLtyping.wt_regset env rs →
    match l with
    | R _mr => True
    | S _sl _ofs ty => Values.Val.has_type (sel_val k rs#r) ty := by
  intro env l e k r rs H H0 H1
  cases l with
  | R mr => trivial
  | S sl ofs ty =>
      rcases loc_type_compat_charact _ _ _ _ H H0 with A | A
      · apply Values.Val.has_subtype _ _ _ A
        have H2 := H1 r
        cases k with
        | Full => exact H2
        | Low => simp only [sel_val, sel_type]; cases rs#r <;> trivial
        | High => simp only [sel_val, sel_type]; cases rs#r <;> trivial
      · exact absurd rfl (Loc.diff_not_eq _ _ A)

theorem val_lessdef_normalize :
    ∀ v v' ty,
    Values.Val.has_type v ty → Values.Val.lessdef v v' →
    Values.Val.lessdef v (Values.Val.load_result (AST.chunk_of_type ty) v') := by
  intro v v' ty H H0
  cases H0 with
  | lessdef_refl => rw [Values.Val.load_result_same _ _ H]; exact .lessdef_refl _
  | lessdef_undef => exact .lessdef_undef _

theorem subst_loc_satisf :
    ∀ env src dst rs ls e e',
    subst_loc dst src e = some e' →
    well_typed_move env dst e = true →
    RTLtyping.wt_regset env rs →
    satisf rs ls e' →
    satisf rs (Locmap.set dst (ls src) ls) e := by
  intro env source dest regs locs eqs eqs' hsubst hmove hregs hsat equation hmem
  rcases in_subst_loc _ _ _ _ _ hmem hsubst with ⟨hloc, hnew⟩ | ⟨hdiff, hsame⟩
  · have htyped := well_typed_move_charact env dest eqs (ekind equation) (ereg equation) regs
      hmove (by rw [← hloc]; exact hmem) hregs
    rw [hloc]
    cases dest with
    | R reg =>
        rw [Locmap.gss_reg]
        exact hsat _ hnew
    | S slot ofs ty =>
        rw [Locmap.gss]
        exact val_lessdef_normalize _ _ _ htyped (hsat _ hnew)
  · rw [Locations.Locmap.gso _ _ _ _ hdiff]
    exact hsat equation hsame

theorem in_subst_loc_part :
    ∀ l1 l2 k (q : equation) (e e' : eqs),
    EqSet.In q e →
    subst_loc_part l1 l2 k e = some e' →
    (eloc q = l1 ∧ ekind q = k ∧ EqSet.In (Eq Full (ereg q) l2) e') ∨ (Loc.diff l1 (eloc q) ∧ EqSet.In q e') := by
  intro l1 l2 k q e e' IN SUBST
  unfold subst_loc_part at SUBST
  have A := partial_fold_ind Allocation.eqs
    (fun e1 e2 => EqSet2.In q e1 →
      eloc q = l1 ∧ ekind q = k ∧ EqSet.In (Eq Full (ereg q) l2) e2)
    (fun q0 e =>
      if l1 = eloc q0 then
        if ekind q0 = k
        then some (add_equation (Eq Full (ereg q0) l2) (remove_equation q0 e))
        else none
      else none)
    e e' (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
    (by rw [← SUBST]; congr 1; funext q opte; cases opte <;> rfl)
    (fun s' hs h => absurd h (hs q))
    (by
      intro x a' a'' s' s'' _ _ H1 H2 H3 H4
      split at H2
      · rename_i heq
        split at H2
        · rename_i hk
          cases H2
          rcases (H1 q).mp H4 with hx | hx
          · have hx : x = q := hx
            subst hx
            exact ⟨heq.symm, hk, In_add_equation.mpr (Or.inl rfl)⟩
          · obtain ⟨B, C, D⟩ := H3 hx
            refine ⟨B, C, ?_⟩
            by_cases hne : x = Eq Full (ereg q) l2
            · subst hne; exact In_add_equation.mpr (Or.inl rfl)
            · exact In_add_equation.mpr (Or.inr (In_remove_equation.mpr ⟨D, hne⟩))
        · contradiction
      · contradiction)
  have B := partial_fold_ind Allocation.eqs
    (fun e1 e2 => ¬ EqSet2.In q e1 → EqSet.In q e2)
    (fun q0 e =>
      if l1 = eloc q0 then
        if ekind q0 = k
        then some (add_equation (Eq Full (ereg q0) l2) (remove_equation q0 e))
        else none
      else none)
    e e' (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
    (by rw [← SUBST]; congr 1; funext q opte; cases opte <;> rfl)
    (fun _ _ _ => IN)
    (by
      intro x a' a'' s' s'' _ _ H1 H2 H3 H4
      split at H2
      · split at H2
        · cases H2
          exact In_add_equation.mpr (Or.inr (In_remove_equation.mpr
            ⟨H3 (fun h => H4 ((H1 q).mpr (Or.inr h))), fun h => H4 ((H1 q).mpr (Or.inl h))⟩))
        · contradiction
      · contradiction)
  by_cases h : EqSet2.In q
      (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
  · exact Or.inl (A h)
  · refine Or.inr ⟨?_, B h⟩
    rw [← select_loc_charact]
    cases LL : select_loc_l l1 q
    · exact Or.inl rfl
    · cases LH : select_loc_h l1 q
      · exact Or.inr rfl
      · exact absurd ((FSetAVLplus.Make.elements_between_iff (X := EqSet2.X) _ _
          (select_loc_l_monotone l1) (select_loc_h_monotone l1) q _).mpr
          ⟨(eqs_same e q).mpr IN, LL, LH⟩) h

theorem subst_loc_part_satisf_lowlong :
    ∀ src dst rs ls e e',
    subst_loc_part (R dst) (R src) Low e = some e' →
    satisf rs ls e' →
    satisf rs (Locmap.set (R dst) (Val.loword (ls (R src))) ls) e := by
  intro src dst rs ls e e' H H0
  intro q A
  rcases in_subst_loc_part _ _ _ _ _ _ A H with ⟨B, C, D⟩ | ⟨B, C⟩
  · rw [B, Locmap.gss_reg, C]
    exact (Values.Val.loword_lessdef _ _ ((H0 _ D)))
  · rw [Locations.Locmap.gso _ _ _ _ B]
    exact H0 q C

theorem subst_loc_part_satisf_highlong :
    ∀ src dst rs ls e e',
    subst_loc_part (R dst) (R src) High e = some e' →
    satisf rs ls e' →
    satisf rs (Locmap.set (R dst) (Val.hiword (ls (R src))) ls) e := by
  intro src dst rs ls e e' H H0
  intro q A
  rcases in_subst_loc_part _ _ _ _ _ _ A H with ⟨B, C, D⟩ | ⟨B, C⟩
  · rw [B, Locmap.gss_reg, C]
    exact (Values.Val.hiword_lessdef _ _ ((H0 _ D)))
  · rw [Locations.Locmap.gso _ _ _ _ B]
    exact H0 q C

theorem in_subst_loc_pair :
    ∀ l1 l2 l2' (q : equation) (e e' : eqs),
    EqSet.In q e →
    subst_loc_pair l1 l2 l2' e = some e' →
    (eloc q = l1 ∧ ekind q = Full ∧ EqSet.In (Eq High (ereg q) l2) e' ∧ EqSet.In (Eq Low (ereg q) l2') e')
    ∨ (Loc.diff l1 (eloc q) ∧ EqSet.In q e') := by
  intro l1 l2 l2' q e e' IN SUBST
  unfold subst_loc_pair at SUBST
  have A := partial_fold_ind Allocation.eqs
    (fun e1 e2 => EqSet2.In q e1 →
      eloc q = l1 ∧ ekind q = Full ∧ EqSet.In (Eq High (ereg q) l2) e2 ∧
        EqSet.In (Eq Low (ereg q) l2') e2)
    (fun q0 e =>
      if l1 = eloc q0 then
        if ekind q0 = Full
        then some (add_equation (Eq High (ereg q0) l2)
                    (add_equation (Eq Low (ereg q0) l2') (remove_equation q0 e)))
        else none
      else none)
    e e' (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
    (by rw [← SUBST]; congr 1; funext q opte; cases opte <;> rfl)
    (fun s' hs h => absurd h (hs q))
    (by
      intro x a' a'' s' s'' _ _ H1 H2 H3 H4
      split at H2
      · rename_i heq
        split at H2
        · rename_i hk
          cases H2
          rcases (H1 q).mp H4 with hx | hx
          · have hx : x = q := hx
            subst hx
            exact ⟨heq.symm, hk, In_add_equation.mpr (Or.inl rfl),
              In_add_equation.mpr (Or.inr (In_add_equation.mpr (Or.inl rfl)))⟩
          · obtain ⟨B, C, D, E⟩ := H3 hx
            refine ⟨B, C, ?_, ?_⟩
            · by_cases hne : x = Eq High (ereg q) l2
              · subst hne; exact In_add_equation.mpr (Or.inl rfl)
              · exact In_add_equation.mpr (Or.inr (In_add_equation.mpr
                  (Or.inr (In_remove_equation.mpr ⟨D, hne⟩))))
            · by_cases hne : x = Eq Low (ereg q) l2'
              · subst hne
                exact In_add_equation.mpr (Or.inr (In_add_equation.mpr (Or.inl rfl)))
              · exact In_add_equation.mpr (Or.inr (In_add_equation.mpr
                  (Or.inr (In_remove_equation.mpr ⟨E, hne⟩))))
        · contradiction
      · contradiction)
  have B := partial_fold_ind Allocation.eqs
    (fun e1 e2 => ¬ EqSet2.In q e1 → EqSet.In q e2)
    (fun q0 e =>
      if l1 = eloc q0 then
        if ekind q0 = Full
        then some (add_equation (Eq High (ereg q0) l2)
                    (add_equation (Eq Low (ereg q0) l2') (remove_equation q0 e)))
        else none
      else none)
    e e' (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
    (by rw [← SUBST]; congr 1; funext q opte; cases opte <;> rfl)
    (fun _ _ _ => IN)
    (by
      intro x a' a'' s' s'' _ _ H1 H2 H3 H4
      split at H2
      · split at H2
        · cases H2
          exact In_add_equation.mpr (Or.inr (In_add_equation.mpr (Or.inr
            (In_remove_equation.mpr ⟨H3 (fun h => H4 ((H1 q).mpr (Or.inr h))),
              fun h => H4 ((H1 q).mpr (Or.inl h))⟩))))
        · contradiction
      · contradiction)
  by_cases h : EqSet2.In q
      (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
  · exact Or.inl (A h)
  · refine Or.inr ⟨?_, B h⟩
    rw [← select_loc_charact]
    cases LL : select_loc_l l1 q
    · exact Or.inl rfl
    · cases LH : select_loc_h l1 q
      · exact Or.inr rfl
      · exact absurd ((FSetAVLplus.Make.elements_between_iff (X := EqSet2.X) _ _
          (select_loc_l_monotone l1) (select_loc_h_monotone l1) q _).mpr
          ⟨(eqs_same e q).mpr IN, LL, LH⟩) h

theorem long_type_compat_charact :
    ∀ env l e q,
    long_type_compat env l e = true →
    EqSet.In q e →
    AST.subtype (env (ereg q)) .Tlong = true ∨ Loc.diff l (eloc q) := by
  intro env l e q H IN
  unfold long_type_compat at H
  rw [FSetAVLplus.Make.for_all_between_iff (X := EqSet2.X) _ _ _
    (by intro x1 x2 h; have h : x1 = x2 := h; subst h; rfl)
    (select_loc_l_monotone l) (select_loc_h_monotone l)] at H
  cases LL : select_loc_l l q
  · exact Or.inr ((select_loc_charact _ _).mp (.inl LL))
  · cases LH : select_loc_h l q
    · exact Or.inr ((select_loc_charact _ _).mp (.inr LH))
    · exact Or.inl (H q ((eqs_same _ _).mpr IN) LL LH)

/-- Lean: Rocq's `wt_regset env rs` is the port's `WtRegset env rs`; on x86-64 the hypothesis
`Archi.ptr64 = false` is refutable, as in Rocq for a 64-bit target. -/
theorem subst_loc_pair_satisf_makelong :
    ∀ env src1 src2 dst rs ls e e',
    subst_loc_pair (R dst) (R src1) (R src2) e = some e' →
    long_type_compat env (R dst) e = true →
    RTLtyping.wt_regset env rs →
    satisf rs ls e' →
    Archi.ptr64 = false →
    satisf rs (Locmap.set (R dst) (Val.longofwords (ls (R src1)) (ls (R src2))) ls) e := by
  intro env src1 src2 dst rs ls e e' _H _H0 _H1 _H2 H3
  simp [Archi.ptr64] at H3

theorem can_undef_sound :
    ∀ e ml q,
    can_undef ml e = true → EqSet.In q e → Loc.notin (eloc q) (List.map R ml) := by
  intro eqs regs equation hcan hmem
  induction regs with
  | nil => trivial
  | cons reg regs ih =>
      simp only [can_undef, Bool.and_eq_true] at hcan
      simp only [List.map_cons, Loc.notin]
      exact ⟨Locations.Loc.diff_sym _ _ (loc_unconstrained_sound _ _ _ hcan.1 hmem), ih hcan.2⟩

theorem undef_regs_outside :
    ∀ ml ls l,
    Loc.notin l (List.map R ml) → LTL.undef_regs ml ls l = ls l := by
  intro regs locs loc hout
  induction regs generalizing locs with
  | nil => rfl
  | cons reg regs ih =>
      simp only [List.map_cons, Loc.notin] at hout
      simp only [LTL.undef_regs]
      rw [Locations.Locmap.gso _ _ _ _ (Locations.Loc.diff_sym _ _ hout.1)]
      exact ih locs hout.2

theorem can_undef_satisf :
    ∀ ml e rs ls,
    can_undef ml e = true →
    satisf rs ls e →
    satisf rs (LTL.undef_regs ml ls) e := by
  intro regsToUndef eqs regs locs hcan hsat
  intro equation hmem
  rw [undef_regs_outside _ _ _ (can_undef_sound _ _ _ hcan hmem)]
  exact hsat equation hmem

theorem can_undef_except_sound :
    ∀ lx e ml q,
    can_undef_except lx ml e = true → EqSet.In q e → Loc.diff (eloc q) lx →
      Loc.notin (eloc q) (List.map R ml) := by
  intro except eqs regs equation hcan hmem hdiff
  induction regs with
  | nil => trivial
  | cons reg regs ih =>
      simp only [can_undef_except, Bool.and_eq_true] at hcan
      simp only [List.map_cons, Loc.notin]
      have hhead : Loc.diff (eloc equation) (.R reg) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcan
        rcases hcan.1 with heq | hfree
        · exact heq ▸ hdiff
        · exact Locations.Loc.diff_sym _ _ (loc_unconstrained_sound _ _ _ hfree hmem)
      exact ⟨hhead, ih hcan.2⟩

theorem subst_loc_undef_satisf :
    ∀ env src dst rs ls ml e e',
    subst_loc dst src e = some e' →
    well_typed_move env dst e = true →
    can_undef_except dst ml e = true →
    RTLtyping.wt_regset env rs →
    satisf rs ls e' →
    satisf rs (Locmap.set dst (ls src) (LTL.undef_regs ml ls)) e := by
  intro env source dest regs locs regsToUndef eqs eqs' hsubst hmove hcan hregs hsat equation hmem
  rcases in_subst_loc _ _ _ _ _ hmem hsubst with ⟨hloc, hnew⟩ | ⟨hdiff, hsame⟩
  · have htyped := well_typed_move_charact env dest eqs (ekind equation) (ereg equation) regs
      hmove (by rw [← hloc]; exact hmem) hregs
    rw [hloc]
    cases dest with
    | R reg =>
        rw [Locmap.gss_reg]
        exact hsat _ hnew
    | S slot ofs ty =>
        rw [Locmap.gss]
        exact val_lessdef_normalize _ _ _ htyped (hsat _ hnew)
  · rw [Locations.Locmap.gso _ _ _ _ hdiff]
    rw [undef_regs_outside _ _ _ (can_undef_except_sound _ _ _ _ hcan hmem (Locations.Loc.diff_sym _ _ hdiff))]
    exact hsat equation hsame

theorem transfer_use_def_satisf :
    ∀ args res, 0 < res → ∀ args' res' und e e' rs ls,
    transfer_use_def args res args' res' und e = some e' →
    satisf rs ls e' →
    Val.lessdef_list rs##args (LTL.reglist ls args') ∧
    (∀ v v', Val.lessdef v v' →
      satisf (rs#res <- v) (Locmap.set (R res') v' (LTL.undef_regs und ls)) e) := by
  intro args res hres args' res' undefs eqs eqs' regs locs htransfer hsat
  unfold transfer_use_def at htransfer
  dsimp only at htransfer
  split at htransfer
  · rename_i hfree
    split at htransfer
    · rename_i hcan
      refine ⟨add_equations_lessdef _ _ _ _ _ _ htransfer hsat, ?_⟩
      intro value targetValue hvalue
      have hbase := add_equations_satisf _ _ _ _ _ _ htransfer hsat
      exact parallel_assignment_satisf .Full res hres res' eqs regs _ value targetValue
        (by simpa [sel_val] using hvalue) hfree
        (can_undef_satisf _ _ _ _ hcan hbase)
    · contradiction
  · contradiction

theorem add_equations_res_lessdef :
    ∀ r ty l e e' rs ls,
    add_equations_res r ty l e = some e' →
    satisf rs ls e' →
    Values.Val.has_type rs#r ty →
    Val.lessdef rs#r (Locmap.getpair (AST.map_rpair R l) ls) := by
  intro reg ty pair eqs eqs' regs locs hadd hsat _htype
  cases pair with
  | One mreg =>
      simp only [add_equations_res] at hadd
      cases hadd
      exact add_equation_lessdef _ _ _ _ hsat
  | Twolong high low =>
      cases ty <;> simp [add_equations_res, Archi.ptr64] at hadd

theorem return_regs_agree_callee_save :
    ∀ caller callee,
    agree_callee_save caller (LTL.return_regs caller callee) := by
  intro caller callee loc hloc
  cases loc with
  | R reg =>
      simp only [callee_save_loc] at hloc
      simp [LTL.return_regs, hloc]
  | S slot ofs ty =>
      cases slot <;> simp [LTL.return_regs, callee_save_loc] at hloc ⊢

theorem no_caller_saves_sound :
    ∀ e q,
    no_caller_saves e = true →
    EqSet.In q e →
    callee_save_loc (eloc q) := by
  intro eqs equation h hmem
  have hall := FSetAVL.for_all_2 (X := EqSet.X)
    (by intro x1 x2 h; have h : x1 = x2 := h; subst h; rfl) h equation hmem
  rcases equation with ⟨kind, reg, loc⟩
  cases loc with
  | R reg => simpa [callee_save_loc] using hall
  | S slot ofs ty =>
      cases slot <;> simp [callee_save_loc] at hall ⊢

theorem val_hiword_longofwords :
    ∀ v1 v2, Values.Val.lessdef (Values.Val.hiword (Values.Val.longofwords v1 v2)) v1 := by
  intro v1 v2
  cases v1 <;> cases v2 <;>
    simp [sel_val, Values.Val.hiword, Values.Val.longofwords, Int64.hi_ofwords] <;>
    first | exact .lessdef_refl _ | exact .lessdef_undef _

theorem val_loword_longofwords :
    ∀ v1 v2, Values.Val.lessdef (Values.Val.loword (Values.Val.longofwords v1 v2)) v2 := by
  intro v1 v2
  cases v1 <;> cases v2 <;>
    simp [sel_val, Values.Val.loword, Values.Val.longofwords, Int64.lo_ofwords] <;>
    first | exact .lessdef_refl _ | exact .lessdef_undef _

theorem function_return_satisf :
    ∀ rs ls_before ls_after res, 0 < res → ∀ res' sg e e' v,
    res' = loc_result sg →
    remove_equations_res res res' e = some e' →
    satisf rs ls_before e' →
    List.all (List.map R (AST.regs_of_rpair res')) (fun l => reg_loc_unconstrained res l e') = true →
    no_caller_saves e' = true →
    Val.lessdef v (Locmap.getpair (AST.map_rpair R res') ls_after) →
    agree_callee_save ls_before ls_after →
    satisf (rs#res <- v) ls_after e := by
  intro regs before after result hresultPos resultLoc sig eqs removed value hresultLoc hremove
    hsat hfree hcaller hvalue hagree
  subst resultLoc
  cases hloc : loc_result sig with
  | Twolong high low =>
      cases hty : (AST.proj_sig_res sig) <;>
        simp [loc_result, loc_result_64, hty, Archi.ptr64] at hloc
  | One mreg =>
      simp only [hloc, remove_equations_res] at hremove
      cases hremove
      simp only [hloc, AST.regs_of_rpair, List.map_cons, List.map_nil, List.all_cons,
        List.all_nil, Bool.and_true] at hfree
      simp only [hloc, AST.map_rpair, Locmap.getpair] at hvalue
      intro equation heqmem
      by_cases heq : equation = ⟨.Full, result, .R mreg⟩
      · subst equation
        have hget : (regs.set result value).get result = value := by
          simp [PMap.set, PMap.get, Maps.PTree.gss _ hresultPos _ _]
        simpa [sel_val, hget] using hvalue
      · have hremoved := memRemoveEquation heqmem heq
        obtain ⟨hreg, hlocDiff⟩ := reg_loc_unconstrained_sound _ _ _ _ hfree hremoved
        have hregGet : (regs.set result value).get equation.ereg = regs.get equation.ereg := by
          simp [PMap.set, PMap.get, Maps.PTree.gso _ _ _ _ hreg]
        rw [hregGet]
        have hcallee := no_caller_saves_sound _ _ hcaller hremoved
        rw [← hagree equation.eloc hcallee]
        exact hsat equation hremoved

theorem compat_left_sound :
    ∀ r l e q,
    compat_left r l e = true → EqSet.In q e → ereg q = r → ekind q = Full ∧ eloc q = l := by
  intro reg loc eqs equation hcompat hmem hreg
  unfold compat_left at hcompat
  rw [FSetAVLplus.Make.for_all_between_iff (X := EqSet.X) _ _ _
    (by intro x1 x2 h; have h : x1 = x2 := h; subst h; rfl)
    (select_reg_l_monotone reg) (select_reg_h_monotone reg)] at hcompat
  obtain ⟨A, B⟩ := (select_reg_charact reg equation).mpr hreg
  have hall := hcompat equation hmem A B
  revert hall
  cases ekind equation <;> simp only [Bool.false_eq_true, decide_eq_true_eq, false_imp_iff,
    true_and, imp_self]
  exact fun h => h.symm

theorem compat_left2_sound :
    ∀ r l1 l2 e q,
    compat_left2 r l1 l2 e = true → EqSet.In q e → ereg q = r →
    (ekind q = High ∧ eloc q = l1) ∨ (ekind q = Low ∧ eloc q = l2) := by
  intro reg high low eqs equation hcompat hmem hreg
  unfold compat_left2 at hcompat
  rw [FSetAVLplus.Make.for_all_between_iff (X := EqSet.X) _ _ _
    (by intro x1 x2 h; have h : x1 = x2 := h; subst h; rfl)
    (select_reg_l_monotone reg) (select_reg_h_monotone reg)] at hcompat
  obtain ⟨A, B⟩ := (select_reg_charact reg equation).mpr hreg
  have hall := hcompat equation hmem A B
  revert hall
  cases ekind equation <;> simp
  · exact fun h => h.symm
  · exact fun h => h.symm

-- Lean: value, memory or map fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem hiwordLongofwords (high low : val) :
    Val.lessdef (Val.hiword (Val.longofwords high low)) high := by
  cases high <;> cases low <;> simp only [Val.longofwords, Val.hiword, Int64.hi_ofwords] <;>
    first | exact .lessdef_refl _ | exact .lessdef_undef _

-- Lean: value, memory or map fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem lowordLongofwords (high low : val) :
    Val.lessdef (Val.loword (Val.longofwords high low)) low := by
  cases high <;> cases low <;> simp only [Val.longofwords, Val.loword, Int64.lo_ofwords] <;>
    first | exact .lessdef_refl _ | exact .lessdef_undef _

theorem compat_entry_satisf :
    ∀ rl, (∀ r ∈ rl, 0 < r) → ∀ ll e,
    compat_entry rl ll e = true →
    ∀ vl ls,
    Val.lessdef_list vl (List.map (fun p => Locmap.getpair p ls) ll) →
    satisf (RTL.init_regs vl rl) ls e := by
  intro params hpos locations eqs hcompat values locs hvalues
  induction params generalizing locations values with
  | nil =>
      cases locations <;> simp [compat_entry] at hcompat
      cases values with
      | nil =>
          intro equation hmem
          have hget : (RTL.init_regs [] []).get equation.ereg = Vundef := by
            unfold RTL.init_regs PMap.get PMap.init PTree.get
            rfl
          rw [hget]
          cases equation.ekind <;> exact .lessdef_undef _
      | cons => cases hvalues
  | cons reg params ih =>
      cases locations with
      | nil => simp [compat_entry] at hcompat
      | cons pair locations =>
          cases values with
          | nil => cases hvalues
          | cons value values =>
              cases hvalues with
              | lessdef_list_cons hvalue htail =>
                  cases pair with
                  | One loc =>
                      simp only [compat_entry, Bool.and_eq_true] at hcompat
                      have hbase := ih (fun wanted hmem => hpos wanted (by simp [hmem]))
                        locations hcompat.2 values htail
                      intro equation hmem
                      by_cases heq : equation.ereg = reg
                      · obtain ⟨hkind, hloc⟩ := compat_left_sound _ _ _ _ hcompat.1 hmem heq
                        have hget : (RTL.init_regs (value :: values) (reg :: params)).get reg =
                            value := by
                          simp [RTL.init_regs, PMap.set, PMap.get,
                            Maps.PTree.gss _ (hpos reg (by simp)) _ _]
                        rw [heq, hget, hkind, hloc]
                        simpa [sel_val, Locmap.getpair, AST.map_rpair] using hvalue
                      · have hget :
                            (RTL.init_regs (value :: values) (reg :: params)).get equation.ereg =
                              (RTL.init_regs values params).get equation.ereg := by
                          simp [RTL.init_regs, PMap.set, PMap.get, Maps.PTree.gso _ _ _ _ heq]
                        rw [hget]
                        exact hbase equation hmem
                  | Twolong high low =>
                      simp only [compat_entry, Bool.and_eq_true] at hcompat
                      have hbase := ih (fun wanted hmem => hpos wanted (by simp [hmem]))
                        locations hcompat.2 values htail
                      intro equation hmem
                      by_cases heq : equation.ereg = reg
                      · have hget : (RTL.init_regs (value :: values) (reg :: params)).get reg =
                            value := by
                          simp [RTL.init_regs, PMap.set, PMap.get,
                            Maps.PTree.gss _ (hpos reg (by simp)) _ _]
                        obtain hhigh | hlow := compat_left2_sound _ _ _ _ _ hcompat.1 hmem heq
                        · rw [heq, hget, hhigh.1, hhigh.2]
                          exact Val.lessdef_trans _ _ _ (Val.hiword_lessdef _ _ hvalue)
                            (hiwordLongofwords (locs high) (locs low))
                        · rw [heq, hget, hlow.1, hlow.2]
                          exact Val.lessdef_trans _ _ _ (Val.loword_lessdef _ _ hvalue)
                            (lowordLongofwords (locs high) (locs low))
                      · have hget :
                            (RTL.init_regs (value :: values) (reg :: params)).get equation.ereg =
                              (RTL.init_regs values params).get equation.ereg := by
                          simp [RTL.init_regs, PMap.set, PMap.get, Maps.PTree.gso _ _ _ _ heq]
                        rw [hget]
                        exact hbase equation hmem

-- Lean: value, memory or map fact used by the proofs below (Rocq: proved inline or by `auto`).
private theorem callRegsParameterValue (locs : LTL.locset) {loc : loc}
    (hacceptable : loc_argument_acceptable loc) :
    LTL.call_regs locs (parameter_of_argument loc) = locs loc := by
  cases loc with
  | R reg => rfl
  | S slot ofs ty =>
      cases slot <;> simp [loc_argument_acceptable] at hacceptable
      rfl

theorem call_regs_param_values :
    ∀ sg ls,
    List.map (fun p => Locmap.getpair p (LTL.call_regs ls)) (loc_parameters sg)
    = List.map (fun p => Locmap.getpair p ls) (loc_arguments sg) := by
  intro sig locs
  simp only [loc_parameters, List.map_map]
  apply List.map_congr_left
  intro pair hpair
  have hacceptable := loc_arguments_acceptable sig pair hpair
  cases pair with
  | One loc =>
      simpa [AST.map_rpair, Locmap.getpair] using
        callRegsParameterValue locs hacceptable
  | Twolong high low =>
      simp only [AST.forall_rpair] at hacceptable
      simp [AST.map_rpair, Locmap.getpair,
        callRegsParameterValue locs hacceptable.1,
        callRegsParameterValue locs hacceptable.2]

theorem return_regs_arg_values :
    ∀ sg ls1 ls2,
    tailcall_is_possible sg = true →
    List.map (fun p => Locmap.getpair p (LTL.return_regs ls1 ls2)) (loc_arguments sg)
    = List.map (fun p => Locmap.getpair p ls2) (loc_arguments sg) := by
  intro sig caller callee hpossible
  have htail := Conventions.tailcall_is_possible_correct _ hpossible
  apply List.map_congr_left
  intro pair hpair
  apply Locations.Locmap.getpair_exten
  intro loc hloc
  have hflat := AST.in_regs_of_rpairs _ _ hloc _ hpair
  have hreg := htail loc hflat
  have hacceptPair := loc_arguments_acceptable sig pair hpair
  have haccept : loc_argument_acceptable loc := by
    cases pair with
    | One only =>
        simp only [AST.regs_of_rpair, List.mem_singleton] at hloc
        subst loc
        exact hacceptPair
    | Twolong high low =>
        simp [AST.regs_of_rpair] at hloc
        rcases hloc with rfl | rfl
        · exact hacceptPair.1
        · exact hacceptPair.2
  cases loc with
  | R reg =>
      simp only [loc_argument_acceptable] at haccept
      simp [LTL.return_regs, haccept]
  | S slot ofs ty => contradiction

theorem find_function_tailcall :
    ∀ tge ros ls1 ls2,
    ros_compatible_tailcall ros = true →
    LTL.find_function tge ros (LTL.return_regs ls1 ls2) = LTL.find_function tge ros ls2 := by
  intro ge fn caller callee hcompat
  cases fn with
  | inr id => rfl
  | inl reg =>
      have hcaller : is_callee_save reg = false := by
        simpa only [ros_compatible_tailcall, Bool.not_eq_true'] using hcompat
      simp [LTL.find_function, LTL.return_regs, hcaller]

theorem loadv_int64_split :
    ∀ m a v,
    Mem.loadv .Mint64 m a = some v → Archi.splitlong = true →
    ∃ v1 v2,
       Mem.loadv .Mint32 m a = some (if Archi.big_endian then v1 else v2)
    ∧ Mem.loadv .Mint32 m (Values.Val.add a (.Vint (Int.repr 4))) =
        some (if Archi.big_endian then v2 else v1)
    ∧ Values.Val.lessdef (Values.Val.hiword v) v1
    ∧ Values.Val.lessdef (Values.Val.loword v) v2 := by
  -- Lean: `Archi.splitlong` is `false` on x86-64 (Rocq's proof goes through
  -- `Archi.splitlong_ptr32` and `Mem.loadv_int64_split`).
  intro m a v _ H0
  rw [Archi.splitlong_eq] at H0
  cases H0

theorem add_equations_builtin_arg_satisf :
    ∀ env rs ls arg arg' e e',
    add_equations_builtin_arg env arg arg' e = some e' →
    satisf rs ls e' → satisf rs ls e := by
  intro env regs locs arg targetArg eqs eqs' hadd hsat
  induction arg generalizing targetArg eqs eqs' with
  | BA reg =>
      cases targetArg <;> try {
        simp [add_equations_builtin_arg, CompCert.Archi.splitlong, CompCert.Archi.ptr64] at hadd }
      case BA loc => cases hadd; exact add_equation_satisf _ _ _ _ hsat
      case BA_splitlong high low =>
        cases high <;> try contradiction
        cases low <;>
          simp [add_equations_builtin_arg, CompCert.Archi.splitlong, CompCert.Archi.ptr64] at hadd
      all_goals contradiction
  | BA_int n => cases targetArg <;> simp_all [add_equations_builtin_arg]
  | BA_long n => cases targetArg <;> simp_all [add_equations_builtin_arg]
  | BA_float n => cases targetArg <;> simp_all [add_equations_builtin_arg]
  | BA_single n => cases targetArg <;> simp_all [add_equations_builtin_arg]
  | BA_loadstack chunk ofs => cases targetArg <;> simp_all [add_equations_builtin_arg]
  | BA_addrstack ofs => cases targetArg <;> simp_all [add_equations_builtin_arg]
  | BA_loadglobal chunk id ofs => cases targetArg <;> simp_all [add_equations_builtin_arg]
  | BA_addrglobal id ofs => cases targetArg <;> simp_all [add_equations_builtin_arg]
  | BA_splitlong high low ihHigh ihLow =>
      cases targetArg <;> simp only [add_equations_builtin_arg] at hadd
      case BA_splitlong targetHigh targetLow =>
        obtain ⟨middle, hhigh, hlow⟩ := Option.bind_eq_some_iff.mp hadd
        exact ihHigh _ _ _ hhigh (ihLow _ _ _ hlow hsat)
      all_goals contradiction
  | BA_addptr left right ihLeft ihRight =>
      cases targetArg <;> simp only [add_equations_builtin_arg] at hadd
      case BA_addptr targetLeft targetRight =>
        obtain ⟨middle, hleft, hright⟩ := Option.bind_eq_some_iff.mp hadd
        exact ihLeft _ _ _ hleft (ihRight _ _ _ hright hsat)
      all_goals contradiction

-- Lean: `add_equations_builtin_arg_lessdef` over two memories related on loads (Rocq: the same
-- memory, then `eval_builtin_arg_lessdef` in `add_equations_builtin_args_lessdef`).
private theorem add_equations_builtin_arg_lessdef_gen {env : RTLtyping.regenv}
    {ge : Globalenvs.Senv.t} {sp : val} {regs : RTL.regset} {locs : LTL.locset}
    {m tm : Mem.mem} {arg : AST.builtin_arg reg} {value : val}
    (heval : Events.eval_builtin_arg ge regs.get sp m arg value)
    {targetArg : AST.builtin_arg loc} {eqs eqs' : Allocation.eqs}
    (hadd : add_equations_builtin_arg env arg targetArg eqs = some eqs')
    (hsat : satisf regs locs eqs')
    (hmem : ∀ chunk a v, Mem.loadv chunk m a = some v →
      ∃ v', Mem.loadv chunk tm a = some v' ∧ Val.lessdef v v') :
    ∃ targetValue, Events.eval_builtin_arg ge locs sp tm targetArg targetValue ∧
      Val.lessdef value targetValue := by
  induction heval generalizing targetArg eqs eqs' with
  | eval_BA reg =>
      cases targetArg <;> try {
        simp [add_equations_builtin_arg, CompCert.Archi.splitlong, CompCert.Archi.ptr64] at hadd }
      case BA loc =>
        cases hadd
        exact ⟨locs loc, .eval_BA loc, add_equation_lessdef _ _ _ _ hsat⟩
      case BA_splitlong high low =>
        cases high <;> try contradiction
        cases low <;>
          simp [add_equations_builtin_arg, CompCert.Archi.splitlong, CompCert.Archi.ptr64] at hadd
      all_goals contradiction
  | eval_BA_int n =>
      cases targetArg with
      | BA_int n' =>
          simp only [add_equations_builtin_arg] at hadd
          split at hadd <;> try contradiction
          rename_i heq
          cases hadd
          subst n'
          exact ⟨_, .eval_BA_int n, .lessdef_refl _⟩
      | _ => simp [add_equations_builtin_arg] at hadd
  | eval_BA_long n =>
      cases targetArg with
      | BA_long n' =>
          simp only [add_equations_builtin_arg] at hadd
          split at hadd <;> try contradiction
          rename_i heq
          cases hadd
          subst n'
          exact ⟨_, .eval_BA_long n, .lessdef_refl _⟩
      | _ => simp [add_equations_builtin_arg] at hadd
  | eval_BA_float n =>
      cases targetArg with
      | BA_float n' =>
          simp only [add_equations_builtin_arg] at hadd
          split at hadd <;> try contradiction
          rename_i heq
          cases hadd
          subst n'
          exact ⟨_, .eval_BA_float n, .lessdef_refl _⟩
      | _ => simp [add_equations_builtin_arg] at hadd
  | eval_BA_single n =>
      cases targetArg with
      | BA_single n' =>
          simp only [add_equations_builtin_arg] at hadd
          split at hadd <;> try contradiction
          rename_i heq
          cases hadd
          subst n'
          exact ⟨_, .eval_BA_single n, .lessdef_refl _⟩
      | _ => simp [add_equations_builtin_arg] at hadd
  | eval_BA_loadstack chunk ofs value hload =>
      cases targetArg with
      | BA_loadstack targetChunk targetOfs =>
          simp only [add_equations_builtin_arg] at hadd
          split at hadd <;> try contradiction
          split at hadd <;> try contradiction
          rename_i h1 h2
          cases hadd
          subst h1 h2
          obtain ⟨targetValue, htload, hvalue⟩ := hmem _ _ _ hload
          exact ⟨targetValue, .eval_BA_loadstack chunk ofs targetValue htload, hvalue⟩
      | _ => simp [add_equations_builtin_arg] at hadd
  | eval_BA_addrstack ofs =>
      cases targetArg with
      | BA_addrstack ofs' =>
          simp only [add_equations_builtin_arg] at hadd
          split at hadd <;> try contradiction
          rename_i heq
          cases hadd
          subst ofs'
          exact ⟨_, .eval_BA_addrstack ofs, .lessdef_refl _⟩
      | _ => simp [add_equations_builtin_arg] at hadd
  | eval_BA_loadglobal chunk id ofs value hload =>
      cases targetArg with
      | BA_loadglobal targetChunk targetId targetOfs =>
          simp only [add_equations_builtin_arg] at hadd
          split at hadd <;> try contradiction
          split at hadd <;> try contradiction
          split at hadd <;> try contradiction
          rename_i h1 h2 h3
          cases hadd
          subst h1 h2 h3
          obtain ⟨targetValue, htload, hvalue⟩ := hmem _ _ _ hload
          exact ⟨targetValue, .eval_BA_loadglobal chunk id ofs targetValue htload, hvalue⟩
      | _ => simp [add_equations_builtin_arg] at hadd
  | eval_BA_addrglobal id ofs =>
      cases targetArg with
      | BA_addrglobal id' ofs' =>
          simp only [add_equations_builtin_arg] at hadd
          split at hadd <;> try contradiction
          split at hadd <;> try contradiction
          rename_i h1 h2
          cases hadd
          subst h1 h2
          exact ⟨_, .eval_BA_addrglobal id ofs, .lessdef_refl _⟩
      | _ => simp [add_equations_builtin_arg] at hadd
  | eval_BA_splitlong high low vhigh vlow hhigh hlow ihHigh ihLow =>
      cases targetArg <;> simp only [add_equations_builtin_arg] at hadd
      case BA_splitlong targetHigh targetLow =>
        obtain ⟨middle, haddHigh, haddLow⟩ := Option.bind_eq_some_iff.mp hadd
        obtain ⟨targetHighValue, hevalHigh, hvHigh⟩ :=
          ihHigh haddHigh (add_equations_builtin_arg_satisf _ _ _ _ _ _ _ haddLow hsat)
        obtain ⟨targetLowValue, hevalLow, hvLow⟩ :=
          ihLow haddLow hsat
        exact ⟨_, .eval_BA_splitlong _ _ _ _ hevalHigh hevalLow,
          Val.longofwords_lessdef _ _ _ _ hvHigh hvLow⟩
      all_goals contradiction
  | eval_BA_addptr left right vleft vright hleft hright ihLeft ihRight =>
      cases targetArg <;> simp only [add_equations_builtin_arg] at hadd
      case BA_addptr targetLeft targetRight =>
        obtain ⟨middle, haddLeft, haddRight⟩ := Option.bind_eq_some_iff.mp hadd
        obtain ⟨targetLeftValue, hevalLeft, hvLeft⟩ :=
          ihLeft haddLeft (add_equations_builtin_arg_satisf _ _ _ _ _ _ _ haddRight hsat)
        obtain ⟨targetRightValue, hevalRight, hvRight⟩ :=
          ihRight haddRight hsat
        exact ⟨_, .eval_BA_addptr _ _ _ _ hevalLeft hevalRight,
          by simp only [Archi.ptr64, if_true]; exact Val.addl_lessdef _ _ _ _ hvLeft hvRight⟩
      all_goals contradiction

theorem add_equations_builtin_arg_lessdef :
    ∀ env (ge : RTL.genv) sp rs ls m arg v,
    Events.eval_builtin_arg (ge : Globalenvs.Senv.t) (fun r => rs#r) sp m arg v →
    ∀ e e' arg',
    add_equations_builtin_arg env arg arg' e = some e' →
    satisf rs ls e' →
    RTLtyping.wt_regset env rs →
    ∃ v', Events.eval_builtin_arg (ge : Globalenvs.Senv.t) ls sp m arg' v' ∧ Val.lessdef v v' := by
  intro env ge sp rs ls m arg v heval e e' arg' hadd hsat _hwt
  exact add_equations_builtin_arg_lessdef_gen heval hadd hsat
    (fun _ _ v h => ⟨v, h, .lessdef_refl _⟩)

theorem add_equations_builtin_args_satisf :
    ∀ env rs ls arg arg' e e',
    add_equations_builtin_args env arg arg' e = some e' →
    satisf rs ls e' → satisf rs ls e := by
  intro env regs locs args targetArgs eqs eqs' hadd hsat
  induction args generalizing targetArgs eqs eqs' with
  | nil => cases targetArgs <;> simp_all [add_equations_builtin_args]
  | cons arg args ih =>
      cases targetArgs with
      | nil => simp [add_equations_builtin_args] at hadd
      | cons targetArg targetArgs =>
          obtain ⟨middle, harg, hrest⟩ := Option.bind_eq_some_iff.mp hadd
          exact add_equations_builtin_arg_satisf _ _ _ _ _ _ _ harg (ih _ _ _ hrest hsat)

theorem add_equations_builtin_args_lessdef :
    ∀ env (ge : RTL.genv) sp rs ls m tm arg vl,
    Events.eval_builtin_args (ge : Globalenvs.Senv.t) (fun r => rs#r) sp m arg vl →
    ∀ arg' e e',
    add_equations_builtin_args env arg arg' e = some e' →
    satisf rs ls e' →
    RTLtyping.wt_regset env rs →
    Mem.«extends» m tm →
    ∃ vl', Events.eval_builtin_args (ge : Globalenvs.Senv.t) ls sp tm arg' vl' ∧ Val.lessdef_list vl vl' := by
  intro env ge sp regs locs m tm args values heval targetArgs eqs eqs' hadd hsat hregs hmem
  induction heval generalizing targetArgs eqs eqs' with
  | list_forall2_nil =>
      cases targetArgs <;> simp_all [add_equations_builtin_args]
      exact ⟨[], .list_forall2_nil, .lessdef_list_nil⟩
  | list_forall2_cons arg args value values harg hargs ih =>
      cases targetArgs with
      | nil => simp [add_equations_builtin_args] at hadd
      | cons targetArg targetArgs =>
          obtain ⟨middle, haddArg, haddRest⟩ := Option.bind_eq_some_iff.mp hadd
          obtain ⟨targetValues, hevalRest, hvalues⟩ := ih _ _ _ haddRest hsat
          obtain ⟨targetValue, hevalArg, hvalue⟩ := add_equations_builtin_arg_lessdef_gen
            harg haddArg (add_equations_builtin_args_satisf _ _ _ _ _ _ _ haddRest hsat)
            (fun _ _ _ h => Mem.loadv_extends _ _ _ _ _ _ hmem h (.lessdef_refl _))
          exact ⟨targetValue :: targetValues,
            .list_forall2_cons _ _ _ _ hevalArg hevalRest, .lessdef_list_cons hvalue hvalues⟩

theorem add_equations_debug_args_satisf :
    ∀ env rs ls arg arg' e e',
    add_equations_debug_args env arg arg' e = some e' →
    satisf rs ls e' → satisf rs ls e := by
  intro env regs locs args targetArgs eqs eqs' hadd hsat
  induction args generalizing targetArgs eqs eqs' with
  | nil => cases targetArgs <;> simp_all [add_equations_debug_args]
  | cons arg args ih =>
      cases targetArgs with
      | nil =>
          simp only [add_equations_debug_args] at hadd
          cases hadd
          exact hsat
      | cons targetArg targetArgs =>
          simp only [add_equations_debug_args] at hadd
          cases harg : add_equations_builtin_arg env arg targetArg eqs with
          | none =>
              rw [harg] at hadd
              exact ih _ _ _ hadd hsat
          | some middle =>
              rw [harg] at hadd
              exact add_equations_builtin_arg_satisf _ _ _ _ _ _ _ harg (ih _ _ _ hadd hsat)

theorem add_equations_debug_args_eval :
    ∀ env (ge : RTL.genv) sp rs ls m tm arg vl,
    Events.eval_builtin_args (ge : Globalenvs.Senv.t) (fun r => rs#r) sp m arg vl →
    ∀ arg' e e',
    add_equations_debug_args env arg arg' e = some e' →
    satisf rs ls e' →
    RTLtyping.wt_regset env rs →
    Mem.«extends» m tm →
    ∃ vl', Events.eval_builtin_args (ge : Globalenvs.Senv.t) ls sp tm arg' vl' := by
  intro env ge sp regs locs m tm args values heval targetArgs eqs eqs' hadd hsat hregs hmem
  induction heval generalizing targetArgs eqs eqs' with
  | list_forall2_nil =>
      cases targetArgs with
      | nil => exact ⟨[], .list_forall2_nil⟩
      | cons => simp [add_equations_debug_args] at hadd
  | list_forall2_cons arg args value values harg hargs ih =>
      cases targetArgs with
      | nil => exact ⟨[], .list_forall2_nil⟩
      | cons targetArg targetArgs =>
          simp only [add_equations_debug_args] at hadd
          cases haddArg : add_equations_builtin_arg env arg targetArg eqs with
          | none =>
              rw [haddArg] at hadd
              exact ih _ _ _ hadd hsat
          | some middle =>
              rw [haddArg] at hadd
              obtain ⟨targetValues, hevalRest⟩ := ih _ _ _ hadd hsat
              obtain ⟨targetValue, hevalArg, _⟩ := add_equations_builtin_arg_lessdef_gen
                harg haddArg (add_equations_debug_args_satisf _ _ _ _ _ _ _ hadd hsat)
                (fun _ _ _ h => Mem.loadv_extends _ _ _ _ _ _ hmem h (.lessdef_refl _))
              exact ⟨targetValue :: targetValues,
                .list_forall2_cons _ _ _ _ hevalArg hevalRest⟩

theorem add_equations_builtin_eval (S : ExtSpec) (hS : S.Properties) :
    ∀ ef env args args' e1 e2 m1 m1' rs ls (ge : RTL.genv) sp vargs t vres m2,
    RTLtyping.wt_regset env rs →
    (match ef with
     | .EF_debug _ _ _ => add_equations_debug_args env args args' e1
     | _ => add_equations_builtin_args env args args' e1) = some e2 →
    Mem.«extends» m1 m1' →
    satisf rs ls e2 →
    Events.eval_builtin_args (ge : Globalenvs.Senv.t) (fun r => rs#r) sp m1 args vargs →
    Events.external_call S ef ge vargs m1 t vres m2 →
    satisf rs ls e1 ∧
    ∃ vargs' vres' m2',
       Events.eval_builtin_args (ge : Globalenvs.Senv.t) ls sp m1' args' vargs'
    ∧ Events.external_call S ef ge vargs' m1' t vres' m2'
    ∧ Val.lessdef vres vres'
    ∧ Mem.«extends» m2 m2' := by
  intro ef env args targetArgs eqs eqs' m tm regs locs ge sp values trace result m' hregs hadd
    hmem hsat heval hcall
  cases ef with
  | EF_debug kind text tys =>
      refine ⟨add_equations_debug_args_satisf _ _ _ _ _ _ _ hadd hsat, ?_⟩
      obtain ⟨targetValues, hevalTarget⟩ :=
        add_equations_debug_args_eval _ _ _ _ _ _ _ _ _ heval _ _ _ hadd hsat hregs hmem
      cases hcall
      exact ⟨targetValues, .Vundef, tm, hevalTarget,
        .extcall_debug_sem_intro targetValues tm, .lessdef_refl _, hmem⟩
  | _ =>
      have hbase := add_equations_builtin_args_satisf _ _ _ _ _ _ _ hadd hsat
      obtain ⟨targetValues, hevalTarget, hvalues⟩ :=
        add_equations_builtin_args_lessdef _ _ _ _ _ _ _ _ _ heval _ _ _ hadd hsat hregs hmem
      obtain ⟨targetResult, targetMem, htargetCall, hresult, hmext⟩ :=
        Events.external_call_mem_extends_props S hS _ ge values m trace result m'
          tm targetValues hcall hmem hvalues
      exact ⟨hbase, targetValues, targetResult, targetMem,
        hevalTarget, htargetCall, hresult, hmext⟩

theorem parallel_set_builtin_res_satisf :
    ∀ env res, (∀ r, res = AST.BR r → 0 < r) → ∀ res' e0 e1 rs ls v v',
    remove_equations_builtin_res env res res' e0 = some e1 →
    List.all (AST.params_of_builtin_res res) (fun r => reg_unconstrained r e1) = true →
    List.all (AST.params_of_builtin_res res') (fun mr => loc_unconstrained (R mr) e1) = true →
    satisf rs ls e1 →
    Val.lessdef v v' →
    satisf (regmap_setres res v rs) (Locmap.setres res' v' ls) e0 := by
  intro env sourceRes hpos targetRes eqs removed regs locs value targetValue hremove hsourceFree
    htargetFree hsat hvalue
  cases sourceRes with
  | BR reg =>
      cases targetRes with
      | BR mreg =>
          simp only [remove_equations_builtin_res] at hremove
          cases hremove
          simp only [AST.params_of_builtin_res, AST.params_of_builtin_res, List.all_cons,
            List.all_nil, Bool.and_true] at hsourceFree htargetFree
          exact parallel_assignment_satisf .Full reg (hpos reg rfl) mreg eqs regs locs value
            targetValue (by simpa [sel_val] using hvalue)
            (by simpa [reg_loc_unconstrained, hsourceFree, htargetFree]) hsat
      | BR_none => simp [remove_equations_builtin_res] at hremove
      | BR_splitlong highRes lowRes =>
          cases highRes with
          | BR high =>
              cases lowRes with
              | BR low =>
                  simp only [remove_equations_builtin_res] at hremove
                  split at hremove <;> try contradiction
                  rename_i henv
                  split at hremove <;> try contradiction
                  rename_i hne
                  cases hremove
                  simp [AST.params_of_builtin_res, AST.params_of_builtin_res] at hsourceFree htargetFree
                  intro equation hmem
                  let highEq : Allocation.equation := ⟨.High, reg, .R high⟩
                  let lowEq : Allocation.equation := ⟨.Low, reg, .R low⟩
                  by_cases heqLow : equation = lowEq
                  · subst equation
                    have hreg : (regs.set reg value).get reg = value := by
                      simp [PMap.set, PMap.get, Maps.PTree.gss _
                        (hpos reg (by simp [AST.params_of_builtin_res, AST.params_of_builtin_res]))]
                    simp [regmap_setres, Locmap.setres, lowEq, sel_val, hreg,
                      Locmap.gss_reg]
                    exact Val.loword_lessdef _ _ hvalue
                  · by_cases heqHigh : equation = highEq
                    · subst equation
                      have hreg : (regs.set reg value).get reg = value := by
                        simp [PMap.set, PMap.get, Maps.PTree.gss _
                          (hpos reg (by simp [AST.params_of_builtin_res, AST.params_of_builtin_res]))]
                      simp only [regmap_setres, Locmap.setres, highEq, sel_val, hreg]
                      rw [Locations.Locmap.gso _ _ _ _ (by simpa [Loc.diff] using Ne.symm hne)]
                      rw [Locmap.gss_reg]
                      exact Val.hiword_lessdef _ _ hvalue
                    · have hmemHigh : EqSet.In equation (remove_equation highEq eqs) :=
                        memRemoveEquation hmem heqHigh
                      have hmemRemoved : EqSet.In equation
                          (remove_equation lowEq (remove_equation highEq eqs)) :=
                        memRemoveEquation hmemHigh heqLow
                      have hregNe := reg_unconstrained_sound _ _ _ hsourceFree hmemRemoved
                      have hhighDiff := loc_unconstrained_sound _ _ _ htargetFree.1 hmemRemoved
                      have hlowDiff := loc_unconstrained_sound _ _ _ htargetFree.2 hmemRemoved
                      simp only [regmap_setres, Locmap.setres]
                      rw [show (regs.set reg value).get equation.ereg = regs.get equation.ereg by
                        simp [PMap.set, PMap.get, Maps.PTree.gso _ _ _ _ hregNe]]
                      rw [Locations.Locmap.gso _ _ _ _ hlowDiff, Locations.Locmap.gso _ _ _ _ hhighDiff]
                      exact hsat equation hmemRemoved
              | _ => simp [remove_equations_builtin_res] at hremove
          | _ => simp [remove_equations_builtin_res] at hremove
  | BR_none =>
      cases targetRes <;> simp [remove_equations_builtin_res] at hremove
      case BR_none => cases hremove; exact hsat
  | BR_splitlong high low =>
      cases targetRes <;> simp [remove_equations_builtin_res] at hremove

/-! # Properties of the dataflow analysis -/

theorem analyze_successors :
    ∀ f env bsh an pc bs s, 0 < s → ∀ e,
    analyze f env bsh = some an →
    PTree.get pc bsh = some bs →
    s ∈ successors_block_shape bs →
    an !! pc = .OK e →
    ∃ e', transfer f env bsh s (an !! s) = .OK e' ∧ EqSet.Subset e' e := by
  intro f env bsh an pc bs s hs e H H0 H1 H2
  have H3 := DS.fixpoint_allnodes_solution bsh successors_block_shape (transfer f env bsh) an pc bs
    s hs H H0 H1
  rw [H2] at H3
  change LEq.ge (.OK e) (transfer f env bsh s (an !! s)) at H3
  cases H4 : transfer f env bsh s (an !! s) with
  | OK e0 => rw [H4] at H3; exact ⟨e0, rfl, H3⟩
  | Error m => rw [H4] at H3; exact H3.elim

theorem satisf_successors :
    ∀ f env bsh an pc bs s, 0 < s → ∀ e rs ls,
    analyze f env bsh = some an →
    PTree.get pc bsh = some bs →
    s ∈ successors_block_shape bs →
    an !! pc = .OK e →
    satisf rs ls e →
    ∃ e', transfer f env bsh s (an !! s) = .OK e' ∧ satisf rs ls e' := by
  intro f env bsh an pc bs s hs e rs ls H H0 H1 H2 H3
  obtain ⟨e', A, B⟩ := analyze_successors f env bsh an pc bs s hs e H H0 H1 H2
  exact ⟨e', A, satisf_incr _ _ _ _ H3 B⟩

/-! Inversion on `transf_function` -/

inductive transf_function_spec (f : RTL.function) (tf : LTL.function) : Prop where
  | transf_function_spec_intro :
      ∀ {env an mv k e1 e2},
      RTLtyping.wt_function f env →
      analyze f env (pair_codes f tf) = some an →
      PTree.get (LTL.fn_entrypoint tf) (LTL.fn_code tf) =
        some (expand_moves mv (Lbranch (RTL.fn_entrypoint f) :: k)) →
      wf_moves mv →
      transfer f env (pair_codes f tf) (RTL.fn_entrypoint f) (an !! (RTL.fn_entrypoint f)) = .OK e1 →
      track_moves env mv e1 = some e2 →
      compat_entry (RTL.fn_params f) (loc_parameters (LTL.fn_sig tf)) e2 = true →
      can_undef CompCert.Machregs.destroyed_at_function_entry e2 = true →
      RTL.fn_stacksize f = LTL.fn_stacksize tf →
      RTL.fn_sig f = LTL.fn_sig tf →
      transf_function_spec f tf

export transf_function_spec (transf_function_spec_intro)

theorem transf_function_inv (regalloc : RTL.function → Errors.res LTL.function) :
    ∀ f tf,
    transf_function regalloc f = .OK tf →
    transf_function_spec f tf := by
  intro f tf H
  unfold transf_function at H
  cases TY : RTLtyping.type_function f with
  | Error m => rw [TY] at H; cases H
  | OK env =>
    rw [TY] at H
    simp only at H
    cases RA : regalloc f with
    | Error m => rw [RA] at H; cases H
    | OK f0 =>
      rw [RA] at H
      simp only [bind, Errors.bind] at H
      cases CF : check_function f f0 env with
      | Error m => rw [CF] at H; cases H
      | OK u =>
        rw [CF] at H
        cases H
        unfold check_function at CF
        dsimp only at CF
        split at CF
        · cases CF
        · rename_i an AN
          unfold check_entrypoints at CF
          obtain ⟨e1, TR, CF⟩ := Errors.bind_inversion _ _ _ CF
          split at CF
          · cases CF
          · rename_i x AUX
            unfold check_entrypoints_aux pair_entrypoints at AUX
            cases B : PTree.get (LTL.fn_entrypoint tf) (LTL.fn_code tf) with
            | none => simp [B] at AUX
            | some b =>
              cases EX : extract_moves_ext [] b with
              | mk mv b1 =>
                simp only [B, EX, Option.bind_eq_bind, Option.bind] at AUX
                by_cases CS : check_succ (RTL.fn_entrypoint f) b1 = true
                · rw [if_pos CS] at AUX
                  dsimp only at AUX
                  cases TM : track_moves env mv e1 with
                  | none => rw [TM] at AUX; cases AUX
                  | some e2 =>
                    rw [TM] at AUX
                    dsimp only at AUX
                    split at AUX
                    · rename_i COMPAT
                      split at AUX
                      · rename_i UNDEF
                        split at AUX
                        · rename_i STK
                          split at AUX
                          · rename_i SIG
                            obtain ⟨WF, EQB⟩ := extract_moves_ext_sound b mv b1 EX
                            obtain ⟨k, EQK⟩ := check_succ_sound _ _ CS
                            refine transf_function_spec_intro (k := k)
                              (RTLtyping.type_function_correct f env TY) AN ?_ WF TR TM ?_ UNDEF
                              STK SIG
                            · rw [B, EQB, EQK]
                            · rw [← SIG]; exact COMPAT
                          · cases AUX
                        · cases AUX
                      · cases AUX
                    · cases AUX
                · rw [if_neg CS] at AUX; cases AUX
theorem invert_code :
    ∀ f env tf pc i opte e,
    RTLtyping.wt_function f env →
    PTree.get pc (RTL.fn_code f) = some i →
    transfer f env (pair_codes f tf) pc opte = .OK e →
    ∃ eafter, ∃ bsh, ∃ bb,
    opte = .OK eafter ∧
    PTree.get pc (pair_codes f tf) = some bsh ∧
    PTree.get pc (LTL.fn_code tf) = some bb ∧
    expand_block_shape bsh i bb ∧
    transfer_aux f env bsh eafter = some e ∧
    RTLtyping.wt_instr f env i := by
  intro f env tf pc i opte e H H0 H1
  cases opte with
  | Error m => simp [transfer] at H1
  | OK eafter =>
    unfold transfer at H1
    dsimp only at H1
    split at H1
    · cases H1
    · rename_i bsh BSH
      split at H1
      · cases H1
      · rename_i e' TA
        cases H1
        obtain ⟨bb, A, B⟩ := matching_instr_block f tf pc bsh i BSH H0
        exact ⟨eafter, bsh, bb, rfl, BSH, A, B, TA, RTLtyping.wt_instr_at f env pc i H H0⟩

-- Lean: positivity of the registers defined by the instructions of a function accepted by
-- `transf_function` (P3: registers are `positive = Nat`), from the success of `type_function`.
private theorem transf_function_def_positive {regalloc : RTL.function → Errors.res LTL.function}
    {f : RTL.function} {tf : LTL.function} (h : transf_function regalloc f = .OK tf)
    {pc : RTL.node} {i : RTL.instruction} (hcode : PTree.get pc (RTL.fn_code f) = some i)
    {r : reg} (hdef : RTL.instr_defs i = some r) : 0 < r := by
  unfold transf_function at h
  split at h
  · cases h
  · rename_i env TY
    exact RTLtyping.typeFunctionDefPositive TY hcode hdef

-- Lean: positivity of the parameters of a function accepted by `transf_function` (P3).
private theorem transf_function_params_positive
    {regalloc : RTL.function → Errors.res LTL.function}
    {f : RTL.function} {tf : LTL.function} (h : transf_function regalloc f = .OK tf) :
    ∀ r ∈ RTL.fn_params f, 0 < r := by
  unfold transf_function at h
  split at h
  · cases h
  · rename_i env TY
    exact RTLtyping.typeFunctionParamPositive TY

-- Lean: a valid successor is a `positive` (P3; `PTree.get 0` is always `none`).
private theorem valid_successor_positive {f : RTL.function} {s : RTL.node}
    (h : RTLtyping.valid_successor f s) : 0 < s := by
  obtain ⟨i, hi⟩ := h
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · subst h0
    cases hc : RTL.fn_code f with
    | Leaf => rw [hc] at hi; simp [PTree.get] at hi
    | Node l o r => rw [hc] at hi; simp [PTree.get] at hi
  · exact h0

/-! # Semantic preservation -/

section PRESERVATION

-- Lean: Rocq's `Parameter regalloc` (see `match_prog`).
variable {regalloc : RTL.function → Errors.res LTL.function}
variable {prog : RTL.program}
variable {tprog : LTL.program}
variable (TRANSF : match_prog regalloc prog tprog)

local notation "ge" => Globalenvs.Genv.globalenv prog
local notation "tge" => Globalenvs.Genv.globalenv tprog

-- Lean: the port's external-call specification (CONVENTIONS §10 P9).
variable (S : ExtSpec) (hS : S.Properties)

open Globalenvs in
include TRANSF in
theorem symbols_preserved :
    ∀ (s : AST.ident), Genv.find_symbol tge s = Genv.find_symbol ge s :=
  Genv.find_symbol_match TRANSF

open Globalenvs in
include TRANSF in
theorem senv_preserved :
    Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Genv.senv_match TRANSF

-- Lean: the symbol environments are equal (stronger than Rocq's `Senv.equiv`): the port's
-- external-call specification has no symbol-preservation property (Rocq's `ec_symbols_preserved`),
-- so external calls are transported along this equality (lean/support/SenvEq).
include TRANSF in
private theorem senv_preserved_eq :
    Globalenvs.Genv.to_senv tge = Globalenvs.Genv.to_senv ge :=
  SenvEq.senv_eq_of_equiv (senv_preserved TRANSF) (Globalenvs.Genv.globalenvs_match TRANSF).mge_next

open Globalenvs in
include TRANSF in
theorem functions_translated :
    ∀ (v : val) (f : RTL.fundef),
    Genv.find_funct ge v = some f →
    ∃ tf, Genv.find_funct tge v = some tf ∧ transf_fundef regalloc f = .OK tf :=
  Genv.find_funct_transf_partial TRANSF

open Globalenvs in
include TRANSF in
theorem function_ptr_translated :
    ∀ (b : block) (f : RTL.fundef),
    Genv.find_funct_ptr ge b = some f →
    ∃ tf, Genv.find_funct_ptr tge b = some tf ∧ transf_fundef regalloc f = .OK tf :=
  Genv.find_funct_ptr_transf_partial TRANSF

theorem sig_function_translated :
    ∀ f tf,
    transf_fundef regalloc f = .OK tf →
    LTL.funsig tf = RTL.funsig f := by
  intro f tf htrans
  cases f with
  | External ef =>
      simp [transf_fundef, AST.transf_partial_fundef] at htrans
      subst tf
      rfl
  | Internal f =>
      simp only [transf_fundef, AST.transf_partial_fundef] at htrans
      obtain ⟨tf', hf, htf⟩ := Errors.bind_inversion _ _ _ htrans
      cases htf
      cases transf_function_inv regalloc f tf' hf with
      | transf_function_spec_intro _ _ _ _ _ _ _ _ _ hsig =>
          simp [LTL.funsig, RTL.funsig, hsig]

-- Lean: value fact used by `find_function_translated` (Rocq: `inv` on `Val.lessdef`).
private theorem lessdefEqOfNeUndef {source target : val}
    (h : Val.lessdef source target) (hne : source ≠ .Vundef) : source = target := by
  cases h with
  | lessdef_refl => rfl
  | lessdef_undef => contradiction

include TRANSF in
theorem find_function_translated :
    ∀ ros rs fd ros' e e' ls,
    RTL.find_function ge ros rs = some fd →
    add_equation_ros ros ros' e = some e' →
    satisf rs ls e' →
    ∃ tfd, LTL.find_function tge ros' ls = some tfd ∧ transf_fundef regalloc fd = .OK tfd := by
  intro fn regs fd targetFn eqs eqs' locs hfind hadd hsat
  cases fn with
  | inl reg =>
      cases targetFn with
      | inr id => simp [add_equation_ros] at hadd
      | inl targetReg =>
          simp only [add_equation_ros] at hadd
          cases hadd
          have hvalue : Val.lessdef regs#reg (locs (R targetReg)) :=
            add_equation_lessdef _ _ (Eq Full reg (R targetReg)) _ hsat
          have hne : regs#reg ≠ .Vundef := by
            intro heq
            simp [RTL.find_function, heq, Globalenvs.Genv.find_funct] at hfind
          have heq := lessdefEqOfNeUndef hvalue hne
          obtain ⟨targetFd, htarget, htrans⟩ := functions_translated TRANSF _ _ hfind
          refine ⟨targetFd, ?_, htrans⟩
          simp only [LTL.find_function]
          rwa [← heq]
  | inr id =>
      cases targetFn with
      | inl targetReg => simp [add_equation_ros] at hadd
      | inr targetId =>
          simp only [add_equation_ros] at hadd
          split at hadd
          · rename_i hid
            cases hadd
            subst targetId
            simp only [RTL.find_function] at hfind
            simp only [LTL.find_function, symbols_preserved TRANSF id]
            cases hsymbol : Globalenvs.Genv.find_symbol ge id with
            | none => simp [hsymbol] at hfind
            | some block =>
                simp only [hsymbol] at hfind ⊢
                exact function_ptr_translated TRANSF _ _ hfind
          · contradiction

-- Lean: `exec_moves` over any target global environment
-- (used by the cases of `step_simulation` below).
private theorem exec_moves_Star (targetGe : LTL.genv)
    {moves : Allocation.moves} {env : RTLtyping.regenv} {regs : RTL.regset}
    {stack : List LTL.stackframe} {f : LTL.function} {sp : val}
    {continuation : LTL.bblock} {m : Mem.mem} {eqs eqs' : Allocation.eqs}
    {locs : LTL.locset}
    (htrack : track_moves env moves eqs = some eqs')
    (hwf : wf_moves moves)
    (hsat : satisf regs locs eqs')
    (hregs : RTLtyping.wt_regset env regs) :
    ∃ locs',
      Smallstep.star (LTL.step S) targetGe
        (.Block stack f sp (expand_moves moves continuation) locs m) Events.E0
        (.Block stack f sp continuation locs' m) ∧
      satisf regs locs' eqs := by
  induction moves generalizing eqs eqs' locs with
  | nil =>
      simp only [track_moves, List.foldr] at htrack
      cases htrack
      exact ⟨locs, Smallstep.star_refl _, hsat⟩
  | cons move moves ih =>
      have hwfHead : wf_move move := hwf move (by simp)
      have hwfTail : wf_moves moves := by
        intro wanted hmem
        exact hwf wanted (by simp [hmem])
      cases move with
      | MV source dest =>
          simp only [track_moves] at htrack
          cases htail : track_moves env moves eqs with
          | none => simp [htail] at htrack
          | some middle =>
              simp only [htail, Option.bind_eq_bind, Option.bind] at htrack
              split at htrack
              · rename_i hcan
                split at htrack
                · rename_i hmove
                  have hsatMiddle := subst_loc_undef_satisf _ _ _ _ _ _ _ _ htrack hmove hcan
                    hregs hsat
                  obtain ⟨finalLocs, hsteps, hfinal⟩ := ih htail hwfTail hsatMiddle
                  refine ⟨finalLocs, ?_, hfinal⟩
                  have hstep : LTL.step S targetGe
                      (.Block stack f sp
                        (expand_move (.MV source dest) :: expand_moves moves continuation) locs m)
                      Events.E0
                      (.Block stack f sp (expand_moves moves continuation)
                        (Locmap.set dest (locs source)
                          (LTL.undef_regs (destroyed_by_move source dest) locs)) m) := by
                    cases source with
                    | R sourceReg =>
                        cases dest with
                        | R destReg =>
                            apply LTL.step.exec_Lop (v := locs (.R sourceReg))
                            · simp [LTL.reglist, Op.eval_operation]
                            · rfl
                        | S slot ofs ty =>
                            apply LTL.step.exec_Lsetstack
                            rfl
                    | S sourceSlot sourceOfs sourceTy =>
                        cases dest with
                        | R destReg =>
                            apply LTL.step.exec_Lgetstack
                            rfl
                        | S destSlot destOfs destTy => exact absurd (hwfHead) (by simp [wf_move])
                  simpa [expand_moves, Events.E0] using Smallstep.star_step hstep hsteps rfl
                · contradiction
              · contradiction
      | MVmakelong source1 source2 dest => simp [track_moves, Archi.ptr64] at htrack
      | MVlowlong source dest => simp [track_moves, Archi.ptr64] at htrack
      | MVhighlong source dest => simp [track_moves, Archi.ptr64] at htrack

theorem exec_moves :
    ∀ mv env rs s f sp bb m e e' ls,
    track_moves env mv e = some e' →
    wf_moves mv →
    satisf rs ls e' →
    RTLtyping.wt_regset env rs →
    ∃ ls',
      Smallstep.star (LTL.step S) tge (.Block s f sp (expand_moves mv bb) ls m)
                 Events.E0 (.Block s f sp bb ls' m)
    ∧ satisf rs ls' e := by
  intro mv env rs s f sp bb m e e' ls H H0 H1 H2
  obtain ⟨ls', A, B⟩ := exec_moves_Star S tge (continuation := bb) (stack := s) (f := f) (sp := sp)
    (m := m) H H0 H1 H2
  exact ⟨ls', A, B⟩

/-! The simulation relation -/

-- Lean: Rocq's section `Let tge` is the parameter `targetGe`, `regalloc` the parameter of
-- `match_prog`, `S` the port's external-call specification.
inductive match_stackframes (targetGe : LTL.genv)
    (regalloc : RTL.function → Errors.res LTL.function) :
    List RTL.stackframe → List LTL.stackframe → AST.signature → Prop where
  | match_stackframes_nil : ∀ {sg : AST.signature},
      sg.sig_res = .Xint →
      match_stackframes targetGe regalloc [] [] sg
  | match_stackframes_cons :
      ∀ {res f sp pc rs s tf bb ls ts sg an e env}
        (STACKS : match_stackframes targetGe regalloc s ts (LTL.fn_sig tf))
        (FUN : transf_function regalloc f = .OK tf)
        (ANL : analyze f env (pair_codes f tf) = some an)
        (EQ : transfer f env (pair_codes f tf) pc (an !! pc) = .OK e)
        (WTF : RTLtyping.wt_function f env)
        (WTRS : RTLtyping.wt_regset env rs)
        (WTRES : env res = AST.proj_sig_res sg)
        (STEPS : ∀ v ls1 m,
           Val.lessdef v (Locmap.getpair (AST.map_rpair R (loc_result sg)) ls1) →
           Values.Val.has_type v (env res) →
           agree_callee_save ls ls1 →
           ∃ ls2,
           Smallstep.star (LTL.step S) targetGe (.Block ts tf sp bb ls1 m)
                          Events.E0 (.State ts tf sp pc ls2 m)
           ∧ satisf (rs#res <- v) ls2 e),
      match_stackframes targetGe regalloc
        (.Stackframe res f sp pc rs :: s)
        (.Stackframe tf sp ls bb :: ts)
        sg

export match_stackframes (match_stackframes_nil match_stackframes_cons)

inductive match_states (targetGe : LTL.genv)
    (regalloc : RTL.function → Errors.res LTL.function) : RTL.state → LTL.state → Prop where
  | match_states_intro :
      ∀ {s f sp pc rs m ts tf ls m' an e env}
        (STACKS : match_stackframes S targetGe regalloc s ts (LTL.fn_sig tf))
        (FUN : transf_function regalloc f = .OK tf)
        (ANL : analyze f env (pair_codes f tf) = some an)
        (EQ : transfer f env (pair_codes f tf) pc (an !! pc) = .OK e)
        (SAT : satisf rs ls e)
        (MEM : Mem.«extends» m m')
        (WTF : RTLtyping.wt_function f env)
        (WTRS : RTLtyping.wt_regset env rs),
      match_states targetGe regalloc (.State s f sp pc rs m)
                   (.State ts tf sp pc ls m')
  | match_states_call :
      ∀ {s f args m ts tf ls m'}
        (STACKS : match_stackframes S targetGe regalloc s ts (LTL.funsig tf))
        (FUN : transf_fundef regalloc f = .OK tf)
        (ARGS : Val.lessdef_list args
          (List.map (fun p => Locmap.getpair p ls) (loc_arguments (LTL.funsig tf))))
        (AG : agree_callee_save (LTL.parent_locset ts) ls)
        (MEM : Mem.«extends» m m')
        (WTARGS : Values.Val.has_type_list args (AST.proj_sig_args (LTL.funsig tf))),
      match_states targetGe regalloc (.Callstate s f args m)
                   (.Callstate ts tf ls m')
  | match_states_return :
      ∀ {s res m ts ls m' sg}
        (STACKS : match_stackframes S targetGe regalloc s ts sg)
        (RES : Val.lessdef res (Locmap.getpair (AST.map_rpair R (loc_result sg)) ls))
        (AG : agree_callee_save (LTL.parent_locset ts) ls)
        (MEM : Mem.«extends» m m')
        (WTRES : Values.Val.has_type res (AST.proj_sig_res sg)),
      match_states targetGe regalloc (.Returnstate s res m)
                   (.Returnstate ts ls m')

export match_states (match_states_intro match_states_call match_states_return)

theorem match_stackframes_change_sig :
    ∀ s ts sg sg',
    match_stackframes S tge regalloc s ts sg →
    sg'.sig_res = sg.sig_res →
    match_stackframes S tge regalloc s ts sg' := by
  intro s ts sg sg' H H0
  cases H with
  | match_stackframes_nil h => exact match_stackframes_nil (H0.trans h)
  | match_stackframes_cons STACKS FUN ANL EQ WTF WTRS WTRES STEPS =>
      refine match_stackframes_cons STACKS FUN ANL EQ WTF WTRS ?_ ?_
      · simpa [AST.proj_sig_res, AST.proj_sig_res, H0] using WTRES
      · intro v ls1 m hv ht hag
        apply STEPS v ls1 m _ ht hag
        have hproj : (AST.proj_sig_res sg') = (AST.proj_sig_res sg) := by
          simp [AST.proj_sig_res, H0]
        have hloc : loc_result sg' = loc_result sg := by
          simp [loc_result, loc_result_64, loc_result_32, hproj]
        simpa [hloc] using hv

-- Rocq: Ltac UseShape := match goal with | [ WT: wt_function _ _, CODE: (RTL.fn_code _)!_ = Some _, EQ: transfer _ _ _ _ _ = OK _ |- _ ] => destruct (invert_code _ _ _ _ _ _ _ WT CODE EQ) as (eafter & bsh & bb & AFTER & BSH & TCODE & EBS & TR & WTI); inv EBS; unfold transfer_aux in TR; MonadInv end.

theorem addressing_not_long :
    ∀ env f addr args dst s r,
    RTLtyping.wt_instr f env (.Iload .Mint64 addr args dst s) → Archi.splitlong = true →
    r ∈ args → r ≠ dst := by
  -- Lean: `Archi.splitlong` is `false` on x86-64.
  intro env f addr args dst s r _ H0
  rw [Archi.splitlong_eq] at H0
  cases H0

/-! The proof of semantic preservation is a simulation argument of the
    "plus" kind. -/

-- Lean: the conclusion of `step_simulation` for one source step, over any target global
-- environment (the cases of `step_simulation` are separate
-- private theorems below, as in the previous port).
private def StepSimulationResult (targetGe : LTL.genv)
    (regalloc : RTL.function → Errors.res LTL.function)
    (source : RTL.state) (trace : Events.trace) (target : LTL.state) : Prop :=
  ∃ target', Smallstep.plus (LTL.step S) targetGe target trace target' ∧
    match_states S targetGe regalloc source target'

-- Lean: one case of `step_simulation`, generic over the target global environment (the former port's split of Rocq's proof).
private theorem stepNop {targetGe : LTL.genv}
    {regalloc : RTL.function → Errors.res LTL.function}
    {stack : List RTL.stackframe} {f : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs : RTL.regset} {m : Mem.mem} {target : LTL.state}
    (hcode : PTree.get pc (RTL.fn_code f) = some (.Inop succ))
    (hmatch : match_states S targetGe regalloc (.State stack f sp pc regs m) target) :
    StepSimulationResult S targetGe regalloc (.State stack f sp succ regs m) Events.E0 target := by
  cases hmatch with
  | @match_states_intro _ _ _ _ _ _ targetStack tf locs tm analysis eqs env
      hstack htrans hanalyze htransfer hsat hmem hwtf hregs =>
      obtain ⟨after, shape, block, hcurrent, hshape, htarget, hexpand, haux, hwt⟩ :=
        invert_code f env tf pc _ _ eqs hwtf hcode htransfer
      have hs : 0 < succ := by
        cases hwt with
        | wt_Inop hv => exact valid_successor_positive hv
      cases hexpand with
      | @ebs_nop moves succ tail hwf =>
          simp only [transfer_aux] at haux
          obtain ⟨locs', hmoves, hafter⟩ :=
            exec_moves_Star S targetGe (stack := targetStack) (f := tf) (sp := sp)
              (continuation := .Lbranch succ :: tail) (m := tm) haux hwf hsat hregs
          obtain ⟨nextEqs, hnext, hsatNext⟩ := satisf_successors f env _ analysis pc _ succ hs
            after regs locs' hanalyze hshape (by simp [successors_block_shape]) hcurrent hafter
          refine ⟨LTL.state.State targetStack tf sp succ locs' tm, ?_,
            match_states_intro hstack htrans hanalyze hnext hsatNext hmem hwtf hregs⟩
          have hstart : LTL.step S targetGe
              (.State targetStack tf sp pc locs tm)
              Events.E0 (.Block targetStack tf sp
                (expand_moves moves (.Lbranch succ :: tail)) locs tm) :=
            .exec_start_block _ _ _ _ _ _ _ htarget
          have hbranch : LTL.step S targetGe
              (.Block targetStack tf sp (.Lbranch succ :: tail) locs' tm)
              Events.E0 (.State targetStack tf sp succ locs' tm) :=
            .exec_Lbranch _ _ _ _ _ _ _
          simpa [Events.E0] using Smallstep.plus_left hstart (Smallstep.star_right _ _ _ _ _ _ _ hmoves hbranch rfl) rfl

-- Lean: one case of `step_simulation`, generic over the target global environment (the former port's split of Rocq's proof).
private theorem stepOp {sourceGe : RTL.genv} {targetGe : LTL.genv}
    (hsymbols : ∀ id, Globalenvs.Genv.find_symbol targetGe id = Globalenvs.Genv.find_symbol sourceGe id)
    {regalloc : RTL.function → Errors.res LTL.function}
    {stack : List RTL.stackframe} {f : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs : RTL.regset} {m : Mem.mem} {op : Op.operation}
    {args : List reg} {result : reg} {value : val} {target : LTL.state}
    (hcode : PTree.get pc (RTL.fn_code f) = some (.Iop op args result succ))
    (heval : Op.eval_operation sourceGe sp op regs##args m = some value)
    (hmatch : match_states S targetGe regalloc (.State stack f sp pc regs m) target) :
    StepSimulationResult S targetGe regalloc
      (.State stack f sp succ (regs#result <- value) m) Events.E0 target := by
  cases hmatch with
  | @match_states_intro _ _ _ _ _ _ targetStack tf locs tm analysis eqs env
      hstack htrans hanalyze htransfer hsat hmem hwtf hregs =>
      have hresult : 0 < result := transf_function_def_positive htrans hcode rfl
      obtain ⟨after, shape, block, hcurrent, hshape, htarget, hexpand, haux, hwt⟩ :=
        invert_code f env tf pc _ _ eqs hwtf hcode htransfer
      have hregs' := RTLtyping.wt_exec_Iop sourceGe env f sp op args result succ regs m value
        hwt heval hregs
      have hs : 0 < succ := by
        cases hwt with
        | wt_Iopmove _ hv => exact valid_successor_positive hv
        | wt_Iop _ _ _ hv => exact valid_successor_positive hv
      cases hexpand with
      | @ebs_move source dest moves succ tail hwf =>
          simp only [transfer_aux] at haux
          have hvalue : value = regs#source := by
            simpa [Op.eval_operation] using heval.symm
          subst value
          obtain ⟨locs', hmoves, hafter⟩ :=
            exec_moves_Star S targetGe (stack := targetStack) (f := tf) (sp := sp)
              (continuation := .Lbranch succ :: tail) (m := tm) haux hwf hsat hregs
          have hafter' := subst_reg_satisf source result hresult regs locs' after hafter
          obtain ⟨nextEqs, hnext, hsatNext⟩ := satisf_successors f env _ analysis pc _ succ hs
            after _ locs' hanalyze hshape (by simp [successors_block_shape]) hcurrent hafter'
          refine ⟨LTL.state.State targetStack tf sp succ locs' tm, ?_,
            match_states_intro hstack htrans hanalyze hnext hsatNext hmem hwtf hregs'⟩
          have hstart : LTL.step S targetGe
              (.State targetStack tf sp pc locs tm) Events.E0
              (.Block targetStack tf sp (expand_moves moves (.Lbranch succ :: tail)) locs tm) :=
            .exec_start_block _ _ _ _ _ _ _ htarget
          have hbranch : LTL.step S targetGe
              (.Block targetStack tf sp (.Lbranch succ :: tail) locs' tm) Events.E0
              (.State targetStack tf sp succ locs' tm) := .exec_Lbranch _ _ _ _ _ _ _
          simpa [Events.E0] using Smallstep.plus_left hstart (Smallstep.star_right _ _ _ _ _ _ _ hmoves hbranch rfl) rfl
      | @ebs_makelong source1 source2 dest moves succ tail hwf hsplit =>
          simp [Archi.splitlong, Archi.ptr64] at hsplit
      | @ebs_lowlong source dest moves succ tail hwf hsplit =>
          simp [Archi.splitlong, Archi.ptr64] at hsplit
      | @ebs_highlong source dest moves succ tail hwf hsplit =>
          simp [Archi.splitlong, Archi.ptr64] at hsplit
      | @ebs_op op args result moves1 args' result' moves2 succ tail hwf1 hwf2 =>
          simp only [transfer_aux] at haux
          obtain ⟨eqs1, htrack2, hrest⟩ := Option.bind_eq_some_iff.mp haux
          obtain ⟨eqs2, huse, haux⟩ := Option.bind_eq_some_iff.mp hrest
          obtain ⟨locs1, hmoves1, hsat2⟩ :=
            exec_moves_Star S targetGe (stack := targetStack) (f := tf) (sp := sp)
              (continuation := .Lop op args' result' ::
                expand_moves moves2 (.Lbranch succ :: tail))
              (m := tm) haux hwf1 hsat hregs
          obtain ⟨hargs, hset⟩ := transfer_use_def_satisf args result hresult args' result'
            _ eqs1 eqs2 regs locs1 huse hsat2
          obtain ⟨targetValue, htargetEval, hvalue⟩ :=
            Op.eval_operation_lessdef _ _ _ _ _ _ _ _ hargs hmem heval
          rw [← Op.eval_operation_preserved hsymbols] at htargetEval
          have hsat1 := hset value targetValue hvalue
          obtain ⟨locs2, hmoves2, hafter⟩ :=
            exec_moves_Star S targetGe (stack := targetStack) (f := tf) (sp := sp)
              (continuation := .Lbranch succ :: tail) (m := tm) htrack2 hwf2
              hsat1 hregs'
          obtain ⟨nextEqs, hnext, hsatNext⟩ := satisf_successors f env _ analysis pc _ succ hs
            after _ locs2 hanalyze hshape (by simp [successors_block_shape]) hcurrent hafter
          refine ⟨LTL.state.State targetStack tf sp succ locs2 tm, ?_,
            match_states_intro hstack htrans hanalyze hnext hsatNext hmem hwtf hregs'⟩
          have hstart : LTL.step S targetGe
              (.State targetStack tf sp pc locs tm) Events.E0
              (.Block targetStack tf sp
                (expand_moves moves1 (.Lop op args' result' ::
                  expand_moves moves2 (.Lbranch succ :: tail))) locs tm) :=
            .exec_start_block _ _ _ _ _ _ _ htarget
          have hop : LTL.step S targetGe
              (.Block targetStack tf sp
                (.Lop op args' result' :: expand_moves moves2 (.Lbranch succ :: tail))
                locs1 tm) Events.E0
              (.Block targetStack tf sp (expand_moves moves2 (.Lbranch succ :: tail))
                (Locmap.set (.R result') targetValue
                  (LTL.undef_regs (Machregs.destroyed_by_op op) locs1)) tm) :=
            .exec_Lop _ _ _ _ _ _ _ _ _ _ _ htargetEval rfl
          have hbranch : LTL.step S targetGe
              (.Block targetStack tf sp (.Lbranch succ :: tail) locs2 tm) Events.E0
              (.State targetStack tf sp succ locs2 tm) := .exec_Lbranch _ _ _ _ _ _ _
          simpa [Events.E0] using Smallstep.plus_left hstart
            (Smallstep.star_trans _ _ _ _ hmoves1 _ _ _ (Smallstep.star_left _ _ _ _ _ _ _ hop
              (Smallstep.star_right _ _ _ _ _ _ _ hmoves2 hbranch rfl) rfl) rfl) rfl
      | @ebs_op_dead op args result moves succ tail hwf =>
          simp only [transfer_aux] at haux
          split at haux
          · rename_i hfree
            obtain ⟨locs', hmoves, hafter⟩ :=
              exec_moves_Star S targetGe (stack := targetStack) (f := tf) (sp := sp)
                (continuation := .Lbranch succ :: tail) (m := tm) haux hwf hsat hregs
            have hafter' := reg_unconstrained_satisf _ _ _ _ value hfree hafter
            obtain ⟨nextEqs, hnext, hsatNext⟩ := satisf_successors f env _ analysis pc _ succ hs
              after _ locs' hanalyze hshape (by simp [successors_block_shape]) hcurrent hafter'
            refine ⟨LTL.state.State targetStack tf sp succ locs' tm, ?_,
              match_states_intro hstack htrans hanalyze hnext hsatNext hmem hwtf hregs'⟩
            have hstart : LTL.step S targetGe
                (.State targetStack tf sp pc locs tm) Events.E0
                (.Block targetStack tf sp (expand_moves moves (.Lbranch succ :: tail)) locs tm) :=
              .exec_start_block _ _ _ _ _ _ _ htarget
            have hbranch : LTL.step S targetGe
                (.Block targetStack tf sp (.Lbranch succ :: tail) locs' tm) Events.E0
                (.State targetStack tf sp succ locs' tm) := .exec_Lbranch _ _ _ _ _ _ _
            simpa [Events.E0] using Smallstep.plus_left hstart (Smallstep.star_right _ _ _ _ _ _ _ hmoves hbranch rfl) rfl
          · contradiction

-- Lean: one case of `step_simulation`, generic over the target global environment (the former port's split of Rocq's proof).
private theorem stepLoad {sourceGe : RTL.genv} {targetGe : LTL.genv}
    (hsymbols : ∀ id, Globalenvs.Genv.find_symbol targetGe id = Globalenvs.Genv.find_symbol sourceGe id)
    {regalloc : RTL.function → Errors.res LTL.function}
    {stack : List RTL.stackframe} {f : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs : RTL.regset} {m : Mem.mem}
    {chunk : AST.memory_chunk} {addr : Op.addressing} {args : List reg}
    {result : reg} {address value : val} {target : LTL.state}
    (hcode : PTree.get pc (RTL.fn_code f) = some (.Iload chunk addr args result succ))
    (haddr : Op.eval_addressing sourceGe sp addr regs##args = some address)
    (hload : Mem.loadv chunk m address = some value)
    (hmatch : match_states S targetGe regalloc (.State stack f sp pc regs m) target) :
    StepSimulationResult S targetGe regalloc
      (.State stack f sp succ (regs#result <- value) m) Events.E0 target := by
  cases hmatch with
  | @match_states_intro _ _ _ _ _ _ targetStack tf locs tm analysis eqs env
      hstack htrans hanalyze htransfer hsat hmem hwtf hregs =>
      have hresult : 0 < result := transf_function_def_positive htrans hcode rfl
      obtain ⟨after, shape, block, hcurrent, hshape, htarget, hexpand, haux, hwt⟩ :=
        invert_code f env tf pc _ _ eqs hwtf hcode htransfer
      have hregs' := RTLtyping.wt_exec_Iload env f chunk addr args result succ m address value
        regs hwt hload hregs
      have hs : 0 < succ := by
        cases hwt with
        | wt_Iload _ _ hv => exact valid_successor_positive hv
      cases hexpand with
      | @ebs_load chunk addr args result moves1 args' result' moves2 succ tail hwf1 hwf2 =>
          simp only [transfer_aux] at haux
          obtain ⟨eqs1, htrack2, hrest⟩ := Option.bind_eq_some_iff.mp haux
          obtain ⟨eqs2, huse, hfinal⟩ := Option.bind_eq_some_iff.mp hrest
          obtain ⟨locs1, hmoves1, hsat2⟩ :=
            exec_moves_Star S targetGe (stack := targetStack) (f := tf) (sp := sp)
              (continuation := .Lload chunk addr args' result' ::
                expand_moves moves2 (.Lbranch succ :: tail))
              (m := tm) hfinal hwf1 hsat hregs
          obtain ⟨hargs, hset⟩ := transfer_use_def_satisf args result hresult args' result'
            _ eqs1 eqs2 regs locs1 huse hsat2
          obtain ⟨targetAddress, htargetAddr, haddress⟩ :=
            Op.eval_addressing_lessdef _ _ _ _ _ _ hargs haddr
          rw [← Op.eval_addressing_preserved hsymbols] at htargetAddr
          obtain ⟨targetValue, htargetLoad, hvalue⟩ :=
            Mem.loadv_extends _ _ _ _ _ _ hmem hload haddress
          have hsat1 := hset value targetValue hvalue
          obtain ⟨locs2, hmoves2, hafter⟩ :=
            exec_moves_Star S targetGe (stack := targetStack) (f := tf) (sp := sp)
              (continuation := .Lbranch succ :: tail) (m := tm) htrack2 hwf2
              hsat1 hregs'
          obtain ⟨nextEqs, hnext, hsatNext⟩ := satisf_successors f env _ analysis pc _ succ hs
            after _ locs2 hanalyze hshape (by simp [successors_block_shape]) hcurrent hafter
          refine ⟨LTL.state.State targetStack tf sp succ locs2 tm, ?_,
            match_states_intro hstack htrans hanalyze hnext hsatNext hmem hwtf hregs'⟩
          have hstart : LTL.step S targetGe
              (.State targetStack tf sp pc locs tm) Events.E0
              (.Block targetStack tf sp
                (expand_moves moves1 (.Lload chunk addr args' result' ::
                  expand_moves moves2 (.Lbranch succ :: tail))) locs tm) :=
            .exec_start_block _ _ _ _ _ _ _ htarget
          have hloadStep : LTL.step S targetGe
              (.Block targetStack tf sp
                (.Lload chunk addr args' result' ::
                  expand_moves moves2 (.Lbranch succ :: tail)) locs1 tm) Events.E0
              (.Block targetStack tf sp (expand_moves moves2 (.Lbranch succ :: tail))
                (Locmap.set (.R result') targetValue
                  (LTL.undef_regs (Machregs.destroyed_by_load chunk addr) locs1)) tm) :=
            .exec_Lload _ _ _ _ _ _ _ _ _ _ _ _ _ htargetAddr htargetLoad rfl
          have hbranch : LTL.step S targetGe
              (.Block targetStack tf sp (.Lbranch succ :: tail) locs2 tm) Events.E0
              (.State targetStack tf sp succ locs2 tm) :=
            .exec_Lbranch _ _ _ _ _ _ _
          simpa [Events.E0] using Smallstep.plus_left hstart
            (Smallstep.star_trans _ _ _ _ hmoves1 _ _ _ (Smallstep.star_left _ _ _ _ _ _ _ hloadStep
              (Smallstep.star_right _ _ _ _ _ _ _ hmoves2 hbranch rfl) rfl) rfl) rfl
      | @ebs_load2 addr addr2 args result moves1 args1' result1' moves2 args2' result2'
          moves3 succ tail hwf1 hwf2 hwf3 hsplit hoffset =>
          simp [Archi.splitlong, Archi.ptr64] at hsplit
      | @ebs_load2_1 addr args result moves1 args' result' moves2 succ tail hwf1 hwf2 hsplit =>
          simp [Archi.splitlong, Archi.ptr64] at hsplit
      | @ebs_load2_2 addr addr2 args result moves1 args' result' moves2 succ tail hwf1 hwf2
          hsplit hoffset =>
          simp [Archi.splitlong, Archi.ptr64] at hsplit
      | @ebs_load_dead chunk addr args result moves succ tail hwf =>
          simp only [transfer_aux] at haux
          split at haux
          · rename_i hfree
            obtain ⟨locs', hmoves, hafter⟩ :=
              exec_moves_Star S targetGe (stack := targetStack) (f := tf) (sp := sp)
                (continuation := .Lbranch succ :: tail) (m := tm) haux hwf hsat hregs
            have hafter' := reg_unconstrained_satisf _ _ _ _ value hfree hafter
            obtain ⟨nextEqs, hnext, hsatNext⟩ := satisf_successors f env _ analysis pc _ succ hs
              after _ locs' hanalyze hshape (by simp [successors_block_shape]) hcurrent hafter'
            refine ⟨LTL.state.State targetStack tf sp succ locs' tm, ?_,
              match_states_intro hstack htrans hanalyze hnext hsatNext hmem hwtf hregs'⟩
            have hstart : LTL.step S targetGe
                (.State targetStack tf sp pc locs tm) Events.E0
                (.Block targetStack tf sp (expand_moves moves (.Lbranch succ :: tail)) locs tm) :=
              .exec_start_block _ _ _ _ _ _ _ htarget
            have hbranch : LTL.step S targetGe
                (.Block targetStack tf sp (.Lbranch succ :: tail) locs' tm) Events.E0
                (.State targetStack tf sp succ locs' tm) := .exec_Lbranch _ _ _ _ _ _ _
            simpa [Events.E0] using Smallstep.plus_left hstart (Smallstep.star_right _ _ _ _ _ _ _ hmoves hbranch rfl) rfl
          · contradiction

-- Lean: one case of `step_simulation`, generic over the target global environment (the former port's split of Rocq's proof).
private theorem stepStore {sourceGe : RTL.genv} {targetGe : LTL.genv}
    (hsymbols : ∀ id, Globalenvs.Genv.find_symbol targetGe id = Globalenvs.Genv.find_symbol sourceGe id)
    {regalloc : RTL.function → Errors.res LTL.function}
    {stack : List RTL.stackframe} {f : RTL.function} {sp : val}
    {pc succ : RTL.node} {regs : RTL.regset} {m m' : Mem.mem}
    {chunk : AST.memory_chunk} {addr : Op.addressing} {args : List reg}
    {source : reg} {address : val} {target : LTL.state}
    (hcode : PTree.get pc (RTL.fn_code f) = some (.Istore chunk addr args source succ))
    (haddr : Op.eval_addressing sourceGe sp addr regs##args = some address)
    (hstore : Mem.storev chunk m address regs#source = some m')
    (hmatch : match_states S targetGe regalloc (.State stack f sp pc regs m) target) :
    StepSimulationResult S targetGe regalloc (.State stack f sp succ regs m') Events.E0 target := by
  cases hmatch with
  | @match_states_intro _ _ _ _ _ _ targetStack tf locs tm analysis eqs env
      hstack htrans hanalyze htransfer hsat hmem hwtf hregs =>
      obtain ⟨after, shape, block, hcurrent, hshape, htarget, hexpand, haux, hwt⟩ :=
        invert_code f env tf pc _ _ eqs hwtf hcode htransfer
      have hs : 0 < succ := by
        cases hwt with
        | wt_Istore _ _ hv => exact valid_successor_positive hv
      cases hexpand with
      | @ebs_store chunk addr args source moves args' source' succ tail hwf =>
          simp only [transfer_aux] at haux
          split at haux
          · rename_i hcan
            obtain ⟨added, hadd, haux⟩ := Option.bind_eq_some_iff.mp haux
            obtain ⟨locs1, hmoves, hsAdded⟩ :=
              exec_moves_Star S targetGe (stack := targetStack) (f := tf) (sp := sp)
                (continuation := .Lstore chunk addr args' source' ::
                  .Lbranch succ :: tail) (m := tm) haux hwf hsat hregs
            have hvalues : Val.lessdef_list (regs#source :: regs##args)
                (locs1 (R source') :: LTL.reglist locs1 args') :=
              add_equations_lessdef _ _ _ _ _ _ hadd hsAdded
            cases hvalues with
            | lessdef_list_cons hvalue hargs =>
                obtain ⟨targetAddress, htargetAddr, haddress⟩ :=
                  Op.eval_addressing_lessdef _ _ _ _ _ _ hargs haddr
                rw [← Op.eval_addressing_preserved hsymbols] at htargetAddr
                obtain ⟨tm', htargetStore, hmem'⟩ :=
                  Mem.storev_extends _ _ _ _ _ _ _ _ hmem hstore haddress hvalue
                have hafter := can_undef_satisf _ _ _ _ hcan
                  (add_equations_satisf _ _ _ _ _ _ hadd hsAdded)
                obtain ⟨nextEqs, hnext, hsatNext⟩ := satisf_successors f env _ analysis pc _ succ
                  hs after _ _ hanalyze hshape (by simp [successors_block_shape]) hcurrent hafter
                refine ⟨LTL.state.State targetStack tf sp succ
                  (LTL.undef_regs (Machregs.destroyed_by_store chunk addr) locs1) tm', ?_,
                  match_states_intro hstack htrans hanalyze hnext hsatNext hmem' hwtf hregs⟩
                have hstart : LTL.step S targetGe
                    (.State targetStack tf sp pc locs tm) Events.E0
                    (.Block targetStack tf sp
                      (expand_moves moves (.Lstore chunk addr args' source' ::
                        .Lbranch succ :: tail)) locs tm) :=
                  .exec_start_block _ _ _ _ _ _ _ htarget
                have hstoreStep : LTL.step S targetGe
                    (.Block targetStack tf sp
                      (.Lstore chunk addr args' source' :: .Lbranch succ :: tail) locs1 tm)
                      Events.E0
                    (.Block targetStack tf sp (.Lbranch succ :: tail)
                      (LTL.undef_regs (Machregs.destroyed_by_store chunk addr) locs1) tm') :=
                  .exec_Lstore _ _ _ _ _ _ _ _ _ _ _ _ _
                    htargetAddr htargetStore rfl
                have hbranch : LTL.step S targetGe
                    (.Block targetStack tf sp (.Lbranch succ :: tail)
                      (LTL.undef_regs (Machregs.destroyed_by_store chunk addr) locs1) tm') Events.E0
                    (.State targetStack tf sp succ
                      (LTL.undef_regs (Machregs.destroyed_by_store chunk addr) locs1) tm') :=
                  .exec_Lbranch _ _ _ _ _ _ _
                simpa [Events.E0] using Smallstep.plus_left hstart
                  (Smallstep.star_trans _ _ _ _ hmoves _ _ _
                    (Smallstep.star_two _ _ _ _ _ _ _ hstoreStep hbranch rfl) rfl) rfl
          · contradiction
      | @ebs_store2 addr addr2 args source moves1 args1' source1' moves2 args2' source2'
          succ tail hwf1 hwf2 hsplit hoffset =>
          simp [Archi.splitlong, Archi.ptr64] at hsplit

-- Lean: one case of `step_simulation`, generic over the target global environment (the former port's split of Rocq's proof).
private theorem stepCond {targetGe : LTL.genv}
    {regalloc : RTL.function → Errors.res LTL.function}
    {stack : List RTL.stackframe} {f : RTL.function} {sp : val}
    {pc yes no next : RTL.node} {regs : RTL.regset} {m : Mem.mem}
    {cond : Op.condition} {args : List reg} {result : Bool} {target : LTL.state}
    (hcode : PTree.get pc (RTL.fn_code f) = some (.Icond cond args yes no))
    (heval : Op.eval_condition cond regs##args m = some result)
    (hnext : next = if result then yes else no)
    (hmatch : match_states S targetGe regalloc (.State stack f sp pc regs m) target) :
    StepSimulationResult S targetGe regalloc (.State stack f sp next regs m) Events.E0 target := by
  cases hmatch with
  | @match_states_intro _ _ _ _ _ _ targetStack tf locs tm analysis eqs env
      hstack htrans hanalyze htransfer hsat hmem hwtf hregs =>
      obtain ⟨after, shape, block, hcurrent, hshape, htarget, hexpand, haux, hwt⟩ :=
        invert_code f env tf pc _ _ eqs hwtf hcode htransfer
      have hs : 0 < next := by
        cases hwt with
        | wt_Icond _ hv1 hv2 =>
            subst next
            cases result
            · exact valid_successor_positive hv2
            · exact valid_successor_positive hv1
      cases hexpand with
      | @ebs_cond cond args moves args' yes no tail hwf =>
          simp only [transfer_aux] at haux
          split at haux
          · rename_i hcan
            obtain ⟨added, hadd, haux⟩ := Option.bind_eq_some_iff.mp haux
            obtain ⟨locs1, hmoves, hsAdded⟩ :=
              exec_moves_Star S targetGe (stack := targetStack) (f := tf) (sp := sp)
                (continuation := .Lcond cond args' yes no :: tail) (m := tm)
                haux hwf hsat hregs
            have hargs := add_equations_lessdef _ _ _ _ _ _ hadd hsAdded
            have htargetEval := Op.eval_condition_lessdef _ _ _ _ _ _ hargs hmem heval
            have hafter := can_undef_satisf _ _ _ _ hcan
              (add_equations_satisf _ _ _ _ _ _ hadd hsAdded)
            have hsucc : next ∈ successors_block_shape
                (.BScond cond args moves args' yes no) := by
              subst next
              cases result <;> simp [successors_block_shape]
            obtain ⟨nextEqs, htransferNext, hsatNext⟩ := satisf_successors f env _ analysis pc _
              next hs after _ _ hanalyze hshape hsucc hcurrent hafter
            refine ⟨LTL.state.State targetStack tf sp next
              (LTL.undef_regs (Machregs.destroyed_by_cond cond) locs1) tm, ?_,
              match_states_intro hstack htrans hanalyze htransferNext hsatNext hmem hwtf hregs⟩
            have hstart : LTL.step S targetGe
                (.State targetStack tf sp pc locs tm) Events.E0
                (.Block targetStack tf sp
                  (expand_moves moves (.Lcond cond args' yes no :: tail)) locs tm) :=
              .exec_start_block _ _ _ _ _ _ _ htarget
            have hcondStep : LTL.step S targetGe
                (.Block targetStack tf sp (.Lcond cond args' yes no :: tail) locs1 tm) Events.E0
                (.State targetStack tf sp next
                  (LTL.undef_regs (Machregs.destroyed_by_cond cond) locs1) tm) :=
              .exec_Lcond _ _ _ _ _ _ _ _ _ _ _ _ _
                htargetEval hnext rfl
            simpa [Events.E0] using Smallstep.plus_left hstart
              (Smallstep.star_right _ _ _ _ _ _ _ hmoves hcondStep rfl) rfl
          · contradiction

-- Lean: one case of `step_simulation`, generic over the target global environment (the former port's split of Rocq's proof).
private theorem stepJumptable {targetGe : LTL.genv}
    {regalloc : RTL.function → Errors.res LTL.function}
    {stack : List RTL.stackframe} {f : RTL.function} {sp : val}
    {pc next : RTL.node} {regs : RTL.regset} {m : Mem.mem}
    {arg : reg} {table : List RTL.node} {index : I32} {target : LTL.state}
    (hcode : PTree.get pc (RTL.fn_code f) = some (.Ijumptable arg table))
    (hreg : regs#arg = .Vint index)
    (hnth : list_nth_z table (Wrd.unsigned index) = some next)
    (hmatch : match_states S targetGe regalloc (.State stack f sp pc regs m) target) :
    StepSimulationResult S targetGe regalloc (.State stack f sp next regs m) Events.E0 target := by
  cases hmatch with
  | @match_states_intro _ _ _ _ _ _ targetStack tf locs tm analysis eqs env
      hstack htrans hanalyze htransfer hsat hmem hwtf hregs =>
      obtain ⟨after, shape, block, hcurrent, hshape, htarget, hexpand, haux, hwt⟩ :=
        invert_code f env tf pc _ _ eqs hwtf hcode htransfer
      have hmem_next : next ∈ table := CompCert.Coqlib.list_nth_z_in table _ next hnth
      have hs : 0 < next := by
        cases hwt with
        | wt_Ijumptable _ hv _ => exact valid_successor_positive (hv next hmem_next)
      cases hexpand with
      | @ebs_jumptable arg moves arg' table tail hwf =>
          simp only [transfer_aux] at haux
          split at haux
          · rename_i hcan
            obtain ⟨locs1, hmoves, hsAdded⟩ :=
              exec_moves_Star S targetGe (stack := targetStack) (f := tf) (sp := sp)
                (continuation := .Ljumptable arg' table :: tail) (m := tm)
                haux hwf hsat hregs
            have hargLess : Val.lessdef regs#arg (locs1 (.R arg')) := by
              simpa [sel_val] using add_equation_lessdef _ _ _ _ hsAdded
            have hargEq : regs#arg = locs1 (.R arg') :=
              lessdefEqOfNeUndef hargLess (by simp [hreg])
            have htargetReg : locs1 (.R arg') = .Vint index := hargEq.symm.trans hreg
            have hafter := can_undef_satisf _ _ _ _ hcan (add_equation_satisf _ _ _ _ hsAdded)
            have hsucc : next ∈ successors_block_shape
                (.BSjumptable arg moves arg' table) := by
              simpa [successors_block_shape] using hmem_next
            obtain ⟨nextEqs, htransferNext, hsatNext⟩ := satisf_successors f env _ analysis pc _
              next hs after _ _ hanalyze hshape hsucc hcurrent hafter
            refine ⟨LTL.state.State targetStack tf sp next
              (LTL.undef_regs Machregs.destroyed_by_jumptable locs1) tm, ?_,
              match_states_intro hstack htrans hanalyze htransferNext hsatNext hmem hwtf hregs⟩
            have hstart : LTL.step S targetGe
                (.State targetStack tf sp pc locs tm) Events.E0
                (.Block targetStack tf sp
                  (expand_moves moves (.Ljumptable arg' table :: tail)) locs tm) :=
              .exec_start_block _ _ _ _ _ _ _ htarget
            have hjump : LTL.step S targetGe
                (.Block targetStack tf sp (.Ljumptable arg' table :: tail) locs1 tm) Events.E0
                (.State targetStack tf sp next
                  (LTL.undef_regs Machregs.destroyed_by_jumptable locs1) tm) :=
              .exec_Ljumptable _ _ _ _ _ _ _ _ _ _ _ htargetReg hnth rfl
            simpa [Events.E0] using Smallstep.plus_left hstart
              (Smallstep.star_right _ _ _ _ _ _ _ hmoves hjump rfl) rfl
          · contradiction

-- Lean: one case of `step_simulation` (the former port's split of Rocq's proof).
include TRANSF in
private theorem stepCall
    {s : List RTL.stackframe} {f : RTL.function} {sp : val}
    {pc pc' : RTL.node} {rs : RTL.regset} {m : Mem.mem}
    {sig : AST.signature} {ros : reg ⊕ AST.ident} {args : List reg} {res : reg}
    {fd : RTL.fundef} {target : LTL.state}
    (hcode : PTree.get pc (RTL.fn_code f) = some (.Icall sig ros args res pc'))
    (hfind : RTL.find_function ge ros rs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hmatch : match_states S tge regalloc (.State s f sp pc rs m) target) :
    StepSimulationResult S tge regalloc
      (.Callstate (.Stackframe res f sp pc' rs :: s) fd rs##args m) Events.E0 target := by
  cases hmatch with
  | @match_states_intro _ _ _ _ _ _ ts tf ls tm an e env STACKS FUN ANL EQ SAT MEM WTF WTRS =>
      have hresPos : 0 < res := transf_function_def_positive FUN hcode rfl
      obtain ⟨eafter, bsh, bb, AFTER, BSH, TCODE, EBS, TR, WTI⟩ :=
        invert_code f env tf pc _ _ e WTF hcode EQ
      cases WTI with
      | wt_Icall _ hargsT hresT hsucc =>
      have hsuccPos : 0 < pc' := valid_successor_positive hsucc
      cases EBS with
      | @ebs_call _ _ _ _ mv1 ros' mv2 _ k hwf1 hwf2 =>
          simp only [transfer_aux] at TR
          obtain ⟨e1, htrack2, hrest1⟩ := Option.bind_eq_some_iff.mp TR
          obtain ⟨e2, hremove, hrest2⟩ := Option.bind_eq_some_iff.mp hrest1
          split at hrest2
          · rename_i hfree
            split at hrest2
            · rename_i hcaller
              obtain ⟨e3, hros, hrest3⟩ := Option.bind_eq_some_iff.mp hrest2
              obtain ⟨e4, hargsEq, htrack1⟩ := Option.bind_eq_some_iff.mp hrest3
              obtain ⟨ls1, hmoves1, hsat4⟩ :=
                exec_moves_Star S tge (stack := ts) (f := tf) (sp := sp)
                  (continuation := Lcall sig ros' :: expand_moves mv2 (Lbranch pc' :: k))
                  (m := tm) htrack1 hwf1 SAT WTRS
              have hsat3 := add_equations_args_satisf _ _ _ _ _ _ _ hargsEq hsat4
              have hsat2 := add_equation_ros_satisf _ _ _ _ _ _ hros hsat3
              obtain ⟨tfd, htfind, htfd⟩ :=
                find_function_translated TRANSF _ _ _ _ _ _ _ hfind hros hsat3
              have htsig : LTL.funsig tfd = sig :=
                (sig_function_translated _ _ htfd).trans hsig
              obtain ⟨enext, hnext, hsubset⟩ :=
                analyze_successors f env (pair_codes f tf) an pc _ pc' hsuccPos eafter ANL BSH
                  (by simp [successors_block_shape]) AFTER
              have hargTypes : Values.Val.has_type_list (rs##args) (AST.proj_sig_args sig) := by
                have h := RTLtyping.wt_regset_list _ _ WTRS args
                rw [hargsT] at h
                exact h
              have hargsLess := add_equations_args_lessdef _ _ _ _ _ _ _ hargsEq hsat4 hargTypes
              have hframes : match_stackframes S tge regalloc
                  (.Stackframe res f sp pc' rs :: s)
                  (.Stackframe tf sp ls1 (expand_moves mv2 (Lbranch pc' :: k)) :: ts)
                  (LTL.funsig tfd) := by
                refine match_stackframes_cons STACKS FUN ANL hnext WTF WTRS ?_ ?_
                · rw [htsig]; exact hresT
                · intro v lsa ma hv hvt hag
                  rw [htsig] at hv
                  have hret := function_return_satisf rs ls1 lsa res hresPos _ sig e1 e2 v rfl
                    hremove hsat2 hfree hcaller hv hag
                  have hwt' := RTLtyping.wt_regset_assign env rs v res WTRS hvt
                  obtain ⟨ls2, hmoves2, hafter⟩ :=
                    exec_moves_Star S tge (stack := ts) (f := tf) (sp := sp)
                      (continuation := Lbranch pc' :: k) (m := ma) htrack2 hwf2 hret hwt'
                  refine ⟨ls2, ?_, satisf_incr _ _ _ _ hafter hsubset⟩
                  have hbranch : LTL.step S tge
                      (.Block ts tf sp (Lbranch pc' :: k) ls2 ma) Events.E0
                      (.State ts tf sp pc' ls2 ma) :=
                    .exec_Lbranch _ _ _ _ _ _ _
                  exact Smallstep.star_right _ _ _ _ _ _ _ hmoves2 hbranch rfl
              refine ⟨.Callstate
                  (.Stackframe tf sp ls1 (expand_moves mv2 (Lbranch pc' :: k)) :: ts) tfd ls1 tm,
                ?_, match_states_call hframes htfd ?_ (fun _ _ => rfl) MEM ?_⟩
              · have hstart : LTL.step S tge
                    (.State ts tf sp pc ls tm) Events.E0
                    (.Block ts tf sp
                      (expand_moves mv1 (Lcall sig ros' :: expand_moves mv2 (Lbranch pc' :: k)))
                      ls tm) :=
                  .exec_start_block _ _ _ _ _ _ _ TCODE
                have hcall : LTL.step S tge
                    (.Block ts tf sp (Lcall sig ros' :: expand_moves mv2 (Lbranch pc' :: k))
                      ls1 tm) Events.E0
                    (.Callstate
                      (.Stackframe tf sp ls1 (expand_moves mv2 (Lbranch pc' :: k)) :: ts)
                      tfd ls1 tm) :=
                  .exec_Lcall _ _ _ _ _ _ _ _ _ htfind htsig
                simpa [Events.E0] using Smallstep.plus_left hstart
                  (Smallstep.star_right _ _ _ _ _ _ _ hmoves1 hcall rfl) rfl
              · rw [htsig]; exact hargsLess
              · rw [htsig]; exact hargTypes
            · cases hrest2
          · cases hrest2

-- Lean: stack size and signature of a function accepted by `transf_function` (Rocq: `inv` on
-- `transf_function_spec` in the `Itailcall`/`Ireturn` cases).
private theorem transf_function_stacksize_sig
    {regalloc : RTL.function → Errors.res LTL.function}
    {f : RTL.function} {tf : LTL.function} (h : transf_function regalloc f = .OK tf) :
    RTL.fn_stacksize f = LTL.fn_stacksize tf ∧ RTL.fn_sig f = LTL.fn_sig tf := by
  cases transf_function_inv regalloc f tf h with
  | transf_function_spec_intro _ _ _ _ _ _ _ _ hstk hsig => exact ⟨hstk, hsig⟩

-- Lean: one case of `step_simulation` (the former port's split of Rocq's proof).
include TRANSF in
private theorem stepTailcall
    {s : List RTL.stackframe} {f : RTL.function} {stk : block}
    {pc : RTL.node} {rs : RTL.regset} {m m' : Mem.mem}
    {sig : AST.signature} {ros : reg ⊕ AST.ident} {args : List reg} {fd : RTL.fundef}
    {target : LTL.state}
    (hcode : PTree.get pc (RTL.fn_code f) = some (.Itailcall sig ros args))
    (hfind : RTL.find_function ge ros rs = some fd)
    (hsig : RTL.funsig fd = sig)
    (hfree : Mem.free m stk 0 (RTL.fn_stacksize f) = some m')
    (hmatch : match_states S tge regalloc (.State s f (.Vptr stk Ptrofs.zero) pc rs m) target) :
    StepSimulationResult S tge regalloc (.Callstate s fd rs##args m') Events.E0 target := by
  cases hmatch with
  | @match_states_intro _ _ _ _ _ _ ts tf ls tm an e env STACKS FUN ANL EQ SAT MEM WTF WTRS =>
      obtain ⟨eafter, bsh, bb, AFTER, BSH, TCODE, EBS, TR, WTI⟩ :=
        invert_code f env tf pc _ _ e WTF hcode EQ
      obtain ⟨hstk, hfsig⟩ := transf_function_stacksize_sig FUN
      obtain ⟨tm', htfree, MEM'⟩ := Mem.free_parallel_extends _ _ _ _ _ _ MEM hfree
      rw [hstk] at htfree
      cases WTI with
      | wt_Itailcall _ hargsT hsigres _ =>
      cases EBS with
      | @ebs_tailcall _ _ _ mv ros' k hwf =>
          simp only [transfer_aux] at TR
          split at TR
          · rename_i hpossible
            split at TR
            · rename_i hcompat
              · obtain ⟨e1, hros, hrest⟩ := Option.bind_eq_some_iff.mp TR
                obtain ⟨e2, hargsEq, htrack⟩ := Option.bind_eq_some_iff.mp hrest
                obtain ⟨ls1, hmoves, hsat2⟩ :=
                  exec_moves_Star S tge (stack := ts) (f := tf) (sp := .Vptr stk Ptrofs.zero)
                    (continuation := Ltailcall sig ros' :: k) (m := tm) htrack hwf SAT WTRS
                have hsat1 := add_equations_args_satisf _ _ _ _ _ _ _ hargsEq hsat2
                obtain ⟨tfd, htfind0, htfd⟩ :=
                  find_function_translated TRANSF _ _ _ _ _ _ _ hfind hros hsat1
                have htsig : LTL.funsig tfd = sig :=
                  (sig_function_translated _ _ htfd).trans hsig
                have htfind : LTL.find_function tge ros'
                    (LTL.return_regs (LTL.parent_locset ts) ls1) = some tfd := by
                  rw [find_function_tailcall _ _ _ _ hcompat]
                  exact htfind0
                have hargTypes : Values.Val.has_type_list (rs##args) (AST.proj_sig_args sig) := by
                  have h := RTLtyping.wt_regset_list _ _ WTRS args
                  rw [hargsT] at h
                  exact h
                have hargsLess0 := add_equations_args_lessdef _ _ _ _ _ _ _ hargsEq hsat2 hargTypes
                have hargsLess : Val.lessdef_list rs##args
                    (List.map (fun p => Locmap.getpair p
                      (LTL.return_regs (LTL.parent_locset ts) ls1)) (loc_arguments (LTL.funsig tfd))) := by
                  rw [htsig, return_regs_arg_values sig _ _ hpossible]
                  exact hargsLess0
                have hframeSig : (LTL.funsig tfd).sig_res = (LTL.fn_sig tf).sig_res := by
                  rw [htsig, ← hfsig]
                  exact hsigres
                refine ⟨.Callstate ts tfd (LTL.return_regs (LTL.parent_locset ts) ls1) tm', ?_,
                  match_states_call (match_stackframes_change_sig S _ _ _ _ STACKS hframeSig)
                    htfd hargsLess (return_regs_agree_callee_save _ _) MEM' ?_⟩
                · have hstart : LTL.step S tge
                      (.State ts tf (.Vptr stk Ptrofs.zero) pc ls tm) Events.E0
                      (.Block ts tf (.Vptr stk Ptrofs.zero)
                        (expand_moves mv (Ltailcall sig ros' :: k)) ls tm) :=
                    .exec_start_block _ _ _ _ _ _ _ TCODE
                  have htailcall : LTL.step S tge
                      (.Block ts tf (.Vptr stk Ptrofs.zero) (Ltailcall sig ros' :: k) ls1 tm) Events.E0
                      (.Callstate ts tfd (LTL.return_regs (LTL.parent_locset ts) ls1) tm') :=
                    .exec_Ltailcall _ _ _ _ _ _ _ _ _ _ _ rfl htfind htsig htfree
                  simpa [Events.E0] using Smallstep.plus_left hstart
                    (Smallstep.star_right _ _ _ _ _ _ _ hmoves htailcall rfl) rfl
                · rw [htsig]; exact hargTypes
            · cases TR
          · cases TR

-- Lean: the result locations are caller-save, hence read through `return_regs` from the
-- callee's location set (Rocq: inline in the `Ireturn` case).
private theorem getpairReturnRegs (sig : AST.signature) (caller callee : LTL.locset) :
    Locmap.getpair (AST.map_rpair R (loc_result sig)) (LTL.return_regs caller callee) =
      Locmap.getpair (AST.map_rpair R (loc_result sig)) callee := by
  have hcaller := loc_result_caller_save sig
  cases hres : loc_result sig with
  | One reg =>
      simp only [hres, AST.forall_rpair] at hcaller
      simp [Locmap.getpair, AST.map_rpair, LTL.return_regs, hcaller]
  | Twolong hi lo =>
      simp only [hres, AST.forall_rpair] at hcaller
      simp [Locmap.getpair, AST.map_rpair, LTL.return_regs, hcaller.1, hcaller.2]

-- Lean: one case of `step_simulation`, generic over the target global environment (the former
-- port's split of Rocq's proof).
private theorem stepReturn {targetGe : LTL.genv}
    {s : List RTL.stackframe} {f : RTL.function} {stk : block}
    {pc : RTL.node} {rs : RTL.regset} {m m' : Mem.mem}
    {optarg : Option reg} {target : LTL.state}
    (hcode : PTree.get pc (RTL.fn_code f) = some (.Ireturn optarg))
    (hfree : Mem.free m stk 0 (RTL.fn_stacksize f) = some m')
    (hmatch : match_states S targetGe regalloc
      (.State s f (.Vptr stk Ptrofs.zero) pc rs m) target) :
    StepSimulationResult S targetGe regalloc
      (.Returnstate s (regmap_optget optarg .Vundef rs) m') Events.E0 target := by
  cases hmatch with
  | @match_states_intro _ _ _ _ _ _ ts tf ls tm an e env STACKS FUN ANL EQ SAT MEM WTF WTRS =>
      obtain ⟨eafter, bsh, bb, AFTER, BSH, TCODE, EBS, TR, WTI⟩ :=
        invert_code f env tf pc _ _ e WTF hcode EQ
      obtain ⟨hstk, hfsig⟩ := transf_function_stacksize_sig FUN
      obtain ⟨tm', htfree, MEM'⟩ := Mem.free_parallel_extends _ _ _ _ _ _ MEM hfree
      rw [hstk] at htfree
      cases EBS with
      | @ebs_return _ mv k hwf =>
          have hstart : LTL.step S targetGe
              (.State ts tf (.Vptr stk Ptrofs.zero) pc ls tm) Events.E0
              (.Block ts tf (.Vptr stk Ptrofs.zero) (expand_moves mv (Lreturn :: k)) ls tm) :=
            .exec_start_block _ _ _ _ _ _ _ TCODE
          cases optarg with
          | none =>
              simp only [transfer_aux] at TR
              obtain ⟨ls1, hmoves, _⟩ :=
                exec_moves_Star S targetGe (stack := ts) (f := tf)
                  (sp := .Vptr stk Ptrofs.zero) (continuation := Lreturn :: k)
                  (m := tm) TR hwf SAT WTRS
              refine ⟨.Returnstate ts (LTL.return_regs (LTL.parent_locset ts) ls1) tm', ?_,
                match_states_return (sg := LTL.fn_sig tf) STACKS (.lessdef_undef _)
                  (return_regs_agree_callee_save _ _) MEM' (by simp [regmap_optget, Values.Val.has_type])⟩
              have hreturn : LTL.step S targetGe
                  (.Block ts tf (.Vptr stk Ptrofs.zero) (Lreturn :: k) ls1 tm) Events.E0
                  (.Returnstate ts (LTL.return_regs (LTL.parent_locset ts) ls1) tm') :=
                .exec_Lreturn _ _ _ _ _ _ _ htfree
              simpa [Events.E0] using Smallstep.plus_left hstart
                (Smallstep.star_right _ _ _ _ _ _ _ hmoves hreturn rfl) rfl
          | some arg =>
              simp only [transfer_aux] at TR
              obtain ⟨e1, hadd, htrack⟩ := Option.bind_eq_some_iff.mp TR
              obtain ⟨ls1, hmoves, hafter⟩ :=
                exec_moves_Star S targetGe (stack := ts) (f := tf)
                  (sp := .Vptr stk Ptrofs.zero) (continuation := Lreturn :: k)
                  (m := tm) htrack hwf SAT WTRS
              have htype : Values.Val.has_type rs#arg (AST.proj_sig_res (RTL.fn_sig f)) := by
                cases WTI with
                | wt_Ireturn_some _ harg _ =>
                    have h := WTRS arg
                    rw [harg] at h
                    exact h
              have hvalue := add_equations_res_lessdef _ _ _ _ _ _ _ hadd hafter htype
              have hvalue' : Val.lessdef rs#arg
                  (Locmap.getpair (AST.map_rpair R (loc_result (LTL.fn_sig tf)))
                    (LTL.return_regs (LTL.parent_locset ts) ls1)) := by
                rw [getpairReturnRegs, ← hfsig]
                exact hvalue
              refine ⟨.Returnstate ts (LTL.return_regs (LTL.parent_locset ts) ls1) tm', ?_,
                match_states_return (sg := LTL.fn_sig tf) STACKS hvalue'
                  (return_regs_agree_callee_save _ _) MEM' (by rw [← hfsig]; exact htype)⟩
              have hreturn : LTL.step S targetGe
                  (.Block ts tf (.Vptr stk Ptrofs.zero) (Lreturn :: k) ls1 tm) Events.E0
                  (.Returnstate ts (LTL.return_regs (LTL.parent_locset ts) ls1) tm') :=
                .exec_Lreturn _ _ _ _ _ _ _ htfree
              simpa [regmap_optget, Events.E0] using Smallstep.plus_left hstart
                (Smallstep.star_right _ _ _ _ _ _ _ hmoves hreturn rfl) rfl

include hS in
-- Lean: one case of `step_simulation`, generic over the target global environment (the former
-- port's split of Rocq's proof).
private theorem stepBuiltin
    {program : RTL.program} {targetProgram : LTL.program}
    {regalloc : RTL.function → Errors.res LTL.function}
    (hprog : match_prog regalloc program targetProgram)
    {s : List RTL.stackframe} {f : RTL.function} {sp : val}
    {pc succ : RTL.node} {rs : RTL.regset} {m m' : Mem.mem}
    {ef : AST.external_function} {args : List (AST.builtin_arg reg)}
    {res : AST.builtin_res reg} {values : List val} {trace : Events.trace}
    {value : val} {target : LTL.state}
    (hcode : PTree.get pc (RTL.fn_code f) = some (.Ibuiltin ef args res succ))
    (heval : Events.eval_builtin_args (Globalenvs.Genv.globalenv program : Globalenvs.Senv.t) (fun r => rs#r) sp m args values)
    (hcall : Events.external_call S ef (Globalenvs.Genv.globalenv program) values m trace value m')
    (hmatch : match_states S (Globalenvs.Genv.globalenv targetProgram) regalloc
      (.State s f sp pc rs m) target) :
    StepSimulationResult S (Globalenvs.Genv.globalenv targetProgram) regalloc
      (.State s f sp succ (regmap_setres res value rs) m') trace target := by
  cases hmatch with
  | match_states_intro STACKS FUN ANL EQ SAT MEM WTF WTRS =>
      rename_i ts tf ls tm an e env
      obtain ⟨eafter, bsh, bb, AFTER, BSH, TCODE, EBS, TR, WTI⟩ :=
        invert_code _ _ _ _ _ _ _ WTF hcode EQ
      cases EBS with
      | @ebs_builtin ef args res mv1 args' res' mv2 succ k hwf1 hwf2 =>
          simp only [transfer_aux] at TR
          obtain ⟨e1, htrack2, hrest1⟩ := Option.bind_eq_some_iff.mp TR
          obtain ⟨e2, hremove, hrest2⟩ := Option.bind_eq_some_iff.mp hrest1
          split at hrest2
          · rename_i hsourceFree
            split at hrest2
            · rename_i htargetFree
              split at hrest2
              · rename_i hcan
                obtain ⟨e3, hadd, htrack1⟩ : ∃ e3,
                    (match ef with
                     | .EF_debug _ _ _ => add_equations_debug_args env args args' e2
                     | _ => add_equations_builtin_args env args args' e2) = some e3 ∧
                    track_moves env mv1 e3 = some e := by
                  cases ef <;> exact Option.bind_eq_some_iff.mp hrest2
                obtain ⟨ls1, hmoves1, hsat3⟩ :=
                  exec_moves_Star S (Globalenvs.Genv.globalenv targetProgram)
                    (stack := ts) (f := tf) (sp := sp)
                    (continuation := .Lbuiltin ef args' res' ::
                      expand_moves mv2 (.Lbranch succ :: k)) (m := tm)
                    htrack1 hwf1 SAT WTRS
                obtain ⟨hsat2, targetValues, targetValue, targetMem,
                    htargetEval0, htargetCall0, hvalue, hmem'⟩ :=
                  add_equations_builtin_eval S hS ef env args args' e2 e3 m tm rs ls1
                    (Globalenvs.Genv.globalenv program) sp values trace value m' WTRS hadd MEM hsat3 heval
                    hcall
                have hsenv := senv_preserved_eq hprog
                have htargetEval : Events.eval_builtin_args
                    (Globalenvs.Genv.globalenv targetProgram : Globalenvs.Senv.t) ls1 sp tm args' targetValues :=
                  Events.eval_builtin_args_preserved (symbols_preserved hprog) _ _ htargetEval0
                have htargetCall : Events.external_call S ef
                    (Globalenvs.Genv.globalenv targetProgram) targetValues tm trace
                    targetValue targetMem := by
                  rw [hsenv]
                  exact htargetCall0
                let ls2 := Locmap.setres res' targetValue
                  (LTL.undef_regs (Machregs.destroyed_by_builtin ef) ls1)
                have hsourcePos : ∀ r, res = AST.BR r → 0 < r := by
                  intro r hres
                  exact transf_function_def_positive FUN hcode (by simp [RTL.instr_defs, hres])
                have hsat1 : satisf (regmap_setres res value rs) ls2 e1 :=
                  parallel_set_builtin_res_satisf env res hsourcePos res' e1 e2 rs _ value
                    targetValue hremove hsourceFree htargetFree
                    (can_undef_satisf _ _ _ _ hcan hsat2) hvalue
                have WTRS' := RTLtyping.wt_exec_Ibuiltin S hS env f ef (Globalenvs.Genv.globalenv program)
                  args res succ values m trace value m' rs WTI hcall WTRS
                obtain ⟨ls3, hmoves2, hsatAfter⟩ :=
                  exec_moves_Star S (Globalenvs.Genv.globalenv targetProgram)
                    (stack := ts) (f := tf) (sp := sp)
                    (continuation := .Lbranch succ :: k) (m := targetMem)
                    htrack2 hwf2 hsat1 WTRS'
                have hsucc : 0 < succ := by
                  cases WTI with
                  | wt_Ibuiltin _ _ hs => exact valid_successor_positive hs
                obtain ⟨nextEqs, hnext, hsatNext⟩ := satisf_successors f env (pair_codes f tf)
                  an pc _ succ hsucc eafter _ _ ANL BSH
                  (by simp [successors_block_shape]) AFTER hsatAfter
                refine ⟨LTL.state.State ts tf sp succ ls3 targetMem, ?_,
                  match_states_intro STACKS FUN ANL hnext hsatNext hmem' WTF WTRS'⟩
                have hstart : LTL.step S (Globalenvs.Genv.globalenv targetProgram)
                    (.State ts tf sp pc ls tm) Events.E0
                    (.Block ts tf sp
                      (expand_moves mv1 (.Lbuiltin ef args' res' ::
                        expand_moves mv2 (.Lbranch succ :: k))) ls tm) :=
                  .exec_start_block _ _ _ _ _ _ _ TCODE
                have hbuiltin : LTL.step S (Globalenvs.Genv.globalenv targetProgram)
                    (.Block ts tf sp
                      (.Lbuiltin ef args' res' ::
                        expand_moves mv2 (.Lbranch succ :: k)) ls1 tm) trace
                    (.Block ts tf sp
                      (expand_moves mv2 (.Lbranch succ :: k)) ls2 targetMem) :=
                  .exec_Lbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ htargetEval
                    htargetCall rfl
                have hbranch : LTL.step S (Globalenvs.Genv.globalenv targetProgram)
                    (.Block ts tf sp (.Lbranch succ :: k) ls3 targetMem) Events.E0
                    (.State ts tf sp succ ls3 targetMem) :=
                  .exec_Lbranch _ _ _ _ _ _ _
                simpa [Events.E0, List.append_assoc] using Smallstep.plus_left hstart
                  (Smallstep.star_trans _ _ _ _ hmoves1 _ _ _ (Smallstep.star_step hbuiltin
                    (Smallstep.star_right _ _ _ _ _ _ _ hmoves2 hbranch rfl) rfl) rfl) rfl
              · contradiction
            · contradiction
          · contradiction

-- Lean: value fact used by the external-function case (Rocq: proved inline).
private theorem getpairSetLocResult (sig : AST.signature) (value : val)
    (locs : LTL.locset) :
    Locmap.getpair (AST.map_rpair R (loc_result sig))
      (Locmap.setpair (loc_result sig) value locs) = value := by
  cases hres : loc_result sig with
  | One reg =>
      simp [hres, AST.map_rpair, Locmap.getpair, Locmap.setpair, Locmap.gss]
  | Twolong high low =>
      cases hty : (AST.proj_sig_res sig) <;>
        simp [loc_result, loc_result_64, hty, Archi.ptr64] at hres

-- Lean: map fact used by the external-function case (Rocq: proved inline).
private theorem externalResultAgree (sig : AST.signature) (value : val)
    {before locs : LTL.locset} (hagree : agree_callee_save before locs) :
    agree_callee_save before
      (Locmap.setpair (loc_result sig) value (LTL.undef_caller_save_regs locs)) := by
  intro loc hcallee
  rw [locmap_get_set_loc_result_callee_save sig value _ loc hcallee]
  cases loc with
  | R reg =>
      simp only [callee_save_loc] at hcallee
      simp [LTL.undef_caller_save_regs, hcallee, hagree (.R reg) hcallee]
  | S slot ofs ty =>
      cases slot with
      | Local =>
          exact hagree _ (by simp [callee_save_loc])
      | Incoming =>
          exact hagree _ (by simp [callee_save_loc])
      | Outgoing => simp [callee_save_loc] at hcallee

-- Lean: one case of `step_simulation`, generic over the target global environment.
private theorem stepInternalFunction {targetGe : LTL.genv}
    {regalloc : RTL.function → Errors.res LTL.function}
    {s : List RTL.stackframe} {f : RTL.function} {args : List val}
    {m m' : Mem.mem} {stk : block} {target : LTL.state}
    (halloc : Mem.alloc m 0 (RTL.fn_stacksize f) = (m', stk))
    (hmatch : match_states S targetGe regalloc
      (.Callstate s (.Internal f) args m) target) :
    StepSimulationResult S targetGe regalloc
      (.State s f (.Vptr stk Ptrofs.zero) (RTL.fn_entrypoint f)
        (RTL.init_regs args (RTL.fn_params f)) m') Events.E0 target := by
  cases hmatch with
  | match_states_call STACKS FUN ARGS AG MEM WTARGS =>
      rename_i ts tfd ls tm
      simp only [transf_fundef, AST.transf_partial_fundef] at FUN
      obtain ⟨tf, hfun, htf⟩ := Errors.bind_inversion _ _ _ FUN
      cases htf
      cases transf_function_inv regalloc f tf hfun with
      | transf_function_spec_intro WTF ANL ENTRY WF TR TM COMPAT UNDEF STK SIG =>
          rename_i env an mv k e1 e2
          have hparamPos := transf_function_params_positive hfun
          have hargTypes : Values.Val.has_type_list args ((RTL.fn_params f).map env) := by
            rw [WTF.wt_params, SIG]
            exact WTARGS
          have WTRS : RTLtyping.wt_regset env (RTL.init_regs args (RTL.fn_params f)) :=
            RTLtyping.wt_init_regs env (RTL.fn_params f) args hargTypes
          obtain ⟨tm', htalloc, hmext⟩ := Mem.alloc_extends _ _ _ _ _ _ 0 (LTL.fn_stacksize tf) MEM halloc
            (Int.le_refl 0) (by rw [STK]; exact Int.le_refl _)
          let initialLocs := LTL.undef_regs CompCert.Machregs.destroyed_at_function_entry (LTL.call_regs ls)
          have hentrySat : satisf (RTL.init_regs args (RTL.fn_params f)) initialLocs e2 := by
            apply can_undef_satisf _ _ _ _ UNDEF
            apply compat_entry_satisf _ hparamPos _ _ COMPAT
            rw [call_regs_param_values]
            exact ARGS
          obtain ⟨ls', hmoves, hsat⟩ :=
            exec_moves_Star S targetGe (stack := ts) (f := tf)
              (sp := .Vptr stk Ptrofs.zero)
              (continuation := .Lbranch (RTL.fn_entrypoint f) :: k) (m := tm')
              TM WF hentrySat WTRS
          refine ⟨LTL.state.State ts tf (.Vptr stk Ptrofs.zero)
              (RTL.fn_entrypoint f) ls' tm', ?_,
            match_states_intro STACKS hfun ANL TR hsat hmext WTF WTRS⟩
          have hinternal : LTL.step S targetGe
              (.Callstate ts (.Internal tf) ls tm) Events.E0
              (.State ts tf (.Vptr stk Ptrofs.zero) (LTL.fn_entrypoint tf)
                initialLocs tm') :=
            .exec_function_internal _ _ _ _ _ _ _ htalloc rfl
          have hstart : LTL.step S targetGe
              (.State ts tf (.Vptr stk Ptrofs.zero) (LTL.fn_entrypoint tf)
                initialLocs tm') Events.E0
              (.Block ts tf (.Vptr stk Ptrofs.zero)
                (expand_moves mv (.Lbranch (RTL.fn_entrypoint f) :: k))
                initialLocs tm') :=
            .exec_start_block _ _ _ _ _ _ _ ENTRY
          have hbranch : LTL.step S targetGe
              (.Block ts tf (.Vptr stk Ptrofs.zero)
                (.Lbranch (RTL.fn_entrypoint f) :: k) ls' tm') Events.E0
              (.State ts tf (.Vptr stk Ptrofs.zero)
                (RTL.fn_entrypoint f) ls' tm') :=
            .exec_Lbranch _ _ _ _ _ _ _
          exact Smallstep.plus_left hinternal
            (Smallstep.star_step hstart (Smallstep.star_right _ _ _ _ _ _ _ hmoves hbranch rfl) rfl) rfl

include hS in
-- Lean: one case of `step_simulation`, generic over the target global environment.
private theorem stepExternalFunction
    {sourceGe : RTL.genv} {targetGe : LTL.genv}
    {regalloc : RTL.function → Errors.res LTL.function}
    (hsenv : Globalenvs.Genv.to_senv targetGe = Globalenvs.Genv.to_senv sourceGe)
    {s : List RTL.stackframe} {ef : AST.external_function} {args : List val}
    {result : val} {trace : Events.trace} {m m' : Mem.mem} {target : LTL.state}
    (hcall : Events.external_call S ef sourceGe args m trace result m')
    (hmatch : match_states S targetGe regalloc
      (.Callstate s (.External ef) args m) target) :
    StepSimulationResult S targetGe regalloc
      (.Returnstate s result m') trace target := by
  cases hmatch with
  | match_states_call STACKS FUN ARGS AG MEM WTARGS =>
      rename_i ts tfd ls tm
      simp only [transf_fundef, AST.transf_partial_fundef] at FUN
      cases FUN
      obtain ⟨targetResult, tm', htargetCall, hresult, hmext⟩ :=
        Events.external_call_mem_extends_props S hS ef sourceGe args m trace result m'
          tm ((loc_arguments (AST.ef_sig ef)).map (fun pair => Locmap.getpair pair ls))
          hcall MEM ARGS
      rw [← hsenv] at htargetCall
      let resultLocs := Locmap.setpair (loc_result (AST.ef_sig ef)) targetResult
        (LTL.undef_caller_save_regs ls)
      refine ⟨LTL.state.Returnstate ts resultLocs tm',
        Smallstep.plus_one _ _ _ _ (.exec_function_external _ _ _ _ _ _ _ _ _ rfl htargetCall rfl),
        match_states_return (sg := (AST.ef_sig ef)) STACKS ?_
          (externalResultAgree (AST.ef_sig ef) targetResult AG) hmext ?_⟩
      · rw [getpairSetLocResult]
        exact hresult
      · exact Events.external_call_well_typed_props S hS ef _ _ _ _ _ _ hcall

-- Lean: one case of `step_simulation`, generic over the target global environment.
private theorem stepReturnstate {targetGe : LTL.genv}
    {regalloc : RTL.function → Errors.res LTL.function}
    {res : reg} {f : RTL.function} {sp : val} {pc : RTL.node}
    {rs : RTL.regset} {s : List RTL.stackframe} {vres : val} {m : Mem.mem}
    {target : LTL.state}
    (hmatch : match_states S targetGe regalloc
      (.Returnstate (.Stackframe res f sp pc rs :: s) vres m) target) :
    StepSimulationResult S targetGe regalloc
      (.State s f sp pc (rs#res <- vres) m) Events.E0 target := by
  cases hmatch with
  | match_states_return STACKS RES AG MEM WTRES =>
      rename_i ts ls tm sg
      cases STACKS with
      | match_stackframes_cons STACKS FUN ANL EQ WTF WTRS WTRES0 STEPS =>
          rename_i tf bb savedLocs ts an e env
          have hvalueType : Values.Val.has_type vres (env res) := by
            rw [WTRES0]
            exact WTRES
          obtain ⟨ls', hresume, hsat⟩ := STEPS vres ls tm RES hvalueType AG
          have WTRS' := RTLtyping.wt_regset_assign env rs vres res WTRS hvalueType
          refine ⟨LTL.state.State ts tf sp pc ls' tm, ?_,
            match_states_intro STACKS FUN ANL EQ hsat MEM WTF WTRS'⟩
          have hreturn : LTL.step S targetGe
              (.Returnstate (.Stackframe tf sp savedLocs bb :: ts) ls tm) Events.E0
              (.Block ts tf sp bb ls tm) :=
            .exec_return _ _ _ _ _ _ _
          exact Smallstep.plus_left hreturn hresume rfl

include TRANSF hS in
theorem step_simulation :
    ∀ S1 t S2, RTL.step S ge S1 t S2 → RTLtyping.wt_state S1 →
    ∀ S1', match_states S tge regalloc S1 S1' →
    ∃ S2', Smallstep.plus (LTL.step S) tge S1' t S2' ∧ match_states S tge regalloc S2 S2' := by
  intro S1 t S2 hstep _WT S1' MS
  suffices H : StepSimulationResult S tge regalloc S2 t S1' by
    obtain ⟨S2', A, B⟩ := H
    exact ⟨S2', A, B⟩
  cases hstep with
  | exec_Inop s f sp pc rs m pc' hcode =>
      exact stepNop S hcode MS
  | exec_Iop s f sp pc rs m op args res pc' v hcode heval =>
      exact stepOp S (symbols_preserved TRANSF) hcode heval MS
  | exec_Iload s f sp pc rs m chunk addr args dst pc' a v hcode haddr hload =>
      exact stepLoad S (symbols_preserved TRANSF) hcode haddr hload MS
  | exec_Istore s f sp pc rs m chunk addr args src pc' a m' hcode haddr hstore =>
      exact stepStore S (symbols_preserved TRANSF) hcode haddr hstore MS
  | exec_Icall s f sp pc rs m sig ros args res pc' fd hcode hfind hsig =>
      exact stepCall TRANSF S hcode hfind hsig MS
  | exec_Itailcall s f stk pc rs m sig ros args fd m' hcode hfind hsig hfree =>
      exact stepTailcall TRANSF S hcode hfind hsig hfree MS
  | exec_Ibuiltin s f sp pc rs m ef args res pc' vargs t vres m' hcode heval hcall =>
      exact stepBuiltin S hS TRANSF hcode heval hcall MS
  | exec_Icond s f sp pc rs m cond args ifso ifnot b pc' hcode heval hnext =>
      exact stepCond S hcode heval hnext MS
  | exec_Ijumptable s f sp pc rs m arg tbl n pc' hcode hreg hnth =>
      exact stepJumptable S hcode hreg hnth MS
  | exec_Ireturn s f stk pc rs m or m' hcode hfree =>
      exact stepReturn S hcode hfree MS
  | exec_function_internal s f args m m' stk hargs halloc =>
      exact stepInternalFunction S halloc MS
  | exec_function_external s ef args res t m m' hcall =>
      exact stepExternalFunction S hS (senv_preserved_eq TRANSF) hcall MS
  | exec_return res f sp pc rs s vres m =>
      exact stepReturnstate S MS

include TRANSF in
theorem initial_states_simulation :
    ∀ st1, RTL.initial_state prog st1 →
    ∃ st2, LTL.initial_state tprog st2 ∧ match_states S tge regalloc st1 st2 := by
  intro st1 H
  cases H with
  | initial_state_intro b fd m0 hmem hsymbol hfun hsig =>
      obtain ⟨tf, FIND, TR⟩ := function_ptr_translated TRANSF _ _ hfun
      have SIG := sig_function_translated fd tf TR
      have htargetMem : Globalenvs.Genv.init_mem tprog = some m0 :=
        Globalenvs.Genv.init_mem_transf_partial TRANSF _ hmem
      have htargetSymbol : Globalenvs.Genv.find_symbol tge tprog.prog_main = some b := by
        rw [Linking.match_program_main TRANSF, symbols_preserved TRANSF]
        exact hsymbol
      have htargetSig : LTL.funsig tf = AST.signature_main := by
        rw [SIG, hsig]
      refine ⟨.Callstate [] tf (Locmap.init .Vundef) m0,
        .initial_state_intro b tf m0 htargetMem htargetSymbol FIND htargetSig, ?_⟩
      refine match_states_call (match_stackframes_nil ?_) TR ?_ ?_
        (Mem.extends_refl _) ?_
      · rw [htargetSig]
        rfl
      · rw [htargetSig, loc_arguments_main]
        exact .lessdef_list_nil
      · intro loc _
        rfl
      · rw [htargetSig]
        simp [AST.signature_main, AST.signature.mk', AST.proj_sig_args, Values.Val.has_type_list]

theorem final_states_simulation :
    ∀ st1 st2 r,
    match_states S tge regalloc st1 st2 → RTL.final_state st1 r → LTL.final_state st2 r := by
  intro st1 st2 r H H0
  cases H0 with
  | final_state_intro r m =>
      cases H with
      | match_states_return STACKS RES AG MEM WTRES =>
          rename_i ts ls tm sg
          cases STACKS with
          | match_stackframes_nil hsig =>
              have hloc : loc_result sg = loc_result AST.signature_main := Conventions1.loc_result_exten _ _ hsig
              refine LTL.final_state.final_state_intro ls tm r ?_
              rw [← hloc]
              exact (lessdefEqOfNeUndef RES (by simp)).symm

include TRANSF in
theorem wt_prog : RTLtyping.wt_program prog := by
  intro i fd H
  obtain ⟨⟨i', gd⟩, _A, B, C⟩ := list_forall2_in_left _ _ _ _ TRANSF.1 H
  simp only at B C; subst i'
  cases C with
  | match_globdef_fun _ H2 =>
    cases fd with
    | Internal f =>
      simp only [transf_fundef, AST.transf_partial_fundef] at H2
      obtain ⟨tf, hf, _⟩ := Errors.bind_inversion _ _ _ H2
      cases transf_function_inv regalloc f tf hf with
      | transf_function_spec_intro WTF _ _ _ _ _ _ _ _ _ =>
          exact .wt_function_internal WTF
    | External ef => exact .wt_fundef_external

include TRANSF hS in
theorem transf_program_correct :
    Smallstep.forward_simulation (RTL.semantics S prog) (LTL.semantics S tprog) := by
  apply Smallstep.forward_simulation_plus (RTL.semantics S prog) (LTL.semantics S tprog)
    (senv_preserved TRANSF).2.1
    (fun s s' => RTLtyping.wt_state s ∧ match_states S tge regalloc s s')
  · intro s1 h
    obtain ⟨st2, A, B⟩ := initial_states_simulation TRANSF S s1 h
    exact ⟨st2, A, RTLtyping.wt_initial_state prog (wt_prog TRANSF) s1 h, B⟩
  · intro s1 s2 r h hf
    exact final_states_simulation S s1 s2 r h.2 hf
  · intro s1 t s1' hs s2 h
    obtain ⟨s2', A, B⟩ := step_simulation TRANSF S hS s1 t s1' hs h.1 s2 h.2
    exact ⟨s2', A, RTLtyping.subject_reduction prog (wt_prog TRANSF) S hS s1 t s1' hs h.1, B⟩

end PRESERVATION

end CompCert.Allocproof

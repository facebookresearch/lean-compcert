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
import CompCert.backend.Registers
import CompCert.backend.RTL
import CompCert.lib.Lattice
import CompCert.backend.Kildall

-- Lean port of CompCert 3.17 backend/Liveness.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Liveness

/-! Liveness analysis over RTL -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import Maps.
-- Rocq: Require Import Lattice.
-- Rocq: Require Import AST.
-- Rocq: Require Import Op.
-- Rocq: Require Import Registers.
-- Rocq: Require Import RTL.
-- Rocq: Require Import Kildall.

open CompCert.Coqlib CompCert.Maps CompCert.Lattice CompCert.AST CompCert.Op CompCert.Registers
  CompCert.RTL CompCert.Kildall

/-! A register `r` is live at a point `p` if there exists a path
  from `p` to some instruction that uses `r` as argument,
  and `r` is not redefined along this path.
  Liveness can be computed by a backward dataflow analysis.
  The analysis operates over sets of (live) pseudo-registers. -/

-- Lean: Rocq's notations `reg_live := Regset.add`, `reg_dead := Regset.remove` are abbreviations.
abbrev reg_live := Registers.Regset.add
abbrev reg_dead := Registers.Regset.remove

def reg_option_live (or: Option Registers.reg) (lv: Registers.Regset) :=
  match or with | none => lv | some r => reg_live r lv

def reg_sum_live (ros: Registers.reg ⊕ AST.ident) (lv: Registers.Regset) :=
  match ros with | .inl r => reg_live r lv | .inr _ => lv

def reg_list_live
             (rl: List Registers.reg) (lv: Registers.Regset) : Registers.Regset :=
  match rl with
  | [] => lv
  | r1 :: rs => reg_list_live rs (reg_live r1 lv)

def reg_list_dead
             (rl: List Registers.reg) (lv: Registers.Regset) : Registers.Regset :=
  match rl with
  | [] => lv
  | r1 :: rs => reg_list_dead rs (reg_dead r1 lv)

/-- Here is the transfer function for the dataflow analysis.
  Since this is a backward dataflow analysis, it takes as argument
  the abstract register set ``after'' the given instruction,
  i.e. the registers that are live after; and it returns as result
  the abstract register set ``before'' the given instruction,
  i.e. the registers that must be live before.
  The general relation between ``live before'' and ``live after''
  an instruction is that a register is live before if either
  it is one of the arguments of the instruction, or it is not the result
  of the instruction and it is live after.
  However, if the result of a side-effect-free instruction is not
  live ``after'', the whole instruction will be removed later
  (since it computes a useless result), thus its arguments need not
  be live ``before''. -/
def transfer
            (f: function) (pc: node) (after: Registers.Regset) : Registers.Regset :=
  match Maps.PTree.get pc f.fn_code with
  | none =>
      Registers.Regset.empty
  | some i =>
      match i with
      | .Inop _ =>
          after
      | .Iop _ args res _ =>
          if Registers.Regset.mem res after then
            reg_list_live args (reg_dead res after)
          else
            after
      | .Iload _ _ args dst _ =>
          if Registers.Regset.mem dst after then
            reg_list_live args (reg_dead dst after)
          else
            after
      | .Istore _ _ args src _ =>
          reg_list_live args (reg_live src after)
      | .Icall _ ros args res _ =>
          reg_list_live args
           (reg_sum_live ros (reg_dead res after))
      | .Itailcall _ ros args =>
          reg_list_live args (reg_sum_live ros Registers.Regset.empty)
      | .Ibuiltin _ args res _ =>
          reg_list_live (AST.params_of_builtin_args args)
            (reg_list_dead (AST.params_of_builtin_res res) after)
      | .Icond _ args _ _ =>
          reg_list_live args after
      | .Ijumptable arg _ =>
          reg_live arg after
      | .Ireturn optarg =>
          reg_option_live optarg Registers.Regset.empty

/-! The liveness analysis is then obtained by instantiating the
  general framework for backward dataflow analysis provided by
  module `Kildall`.  -/

-- Rocq: Module RegsetLat := LFSet(Regset).
/-! Lean: Lattice's `LFSet` takes Rocq's `FSetInterface.WS` (the Lean-only `FSetInterface_WS`), which
the port's `Regset` (a `PTree Unit`, backend/Registers) does not provide: `RegsetWS` below packages
it, with FSet's `In r s` as `Regset.mem r s = true` and FSet's `equal` as the Lean-only Boolean
`equalb` (two inclusion checks `subsetb`). `RegsetLat` is the namespace of `LFSet`'s semilattice at
`RegsetWS` (CONVENTIONS §5). -/
def subsetb (left right : Registers.Regset) : Bool :=
  left.elements.all fun reg => Registers.Regset.mem reg right

def equalb (left right : Registers.Regset) : Bool := subsetb left right && subsetb right left

-- Lean: only positive registers are bound in a `Regset` (a `PTree`, whose key `0` is absent).
private theorem regset_get_pos {r : Registers.reg} {s : Registers.Regset} {v : Unit}
    (h : Maps.PTree.get r s = some v) : 1 ≤ r := by
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0; cases s <;> simp [Maps.PTree.get] at h
  · exact h0

private theorem memAddSelf (r : Registers.reg) (s : Registers.Regset) (hr : 1 ≤ r) :
    Registers.Regset.mem r (Registers.Regset.add r s) = true := by
  unfold Registers.Regset.mem Registers.Regset.add
  rw [@Maps.PTree.gss Unit r hr () s]
  rfl

private theorem memAddOfMem {r q : Registers.reg} {s : Registers.Regset}
    (h : Registers.Regset.mem r s = true) : Registers.Regset.mem r (Registers.Regset.add q s) = true := by
  by_cases heq : r = q
  · subst r
    have hq : 1 ≤ q := by
      unfold Registers.Regset.mem at h
      cases hg : s.get q with
      | none => simp [hg] at h
      | some value => exact regset_get_pos hg
    exact memAddSelf q s hq
  · change (Maps.PTree.get r (Maps.PTree.set q () s)).isSome = true
    rw [@Maps.PTree.gso Unit r q () s heq]
    exact h

private theorem foldAddsPreserve {r : Registers.reg} (entries : List (Registers.reg × Unit))
    (s : Registers.Regset) (h : Registers.Regset.mem r s = true) :
    Registers.Regset.mem r (entries.foldl (fun acc entry => Registers.Regset.add entry.1 acc) s) = true := by
  induction entries generalizing s with
  | nil => exact h
  | cons entry entries ih =>
      exact ih (Registers.Regset.add entry.1 s) (memAddOfMem h)

private theorem memUnionLeft {r : Registers.reg} {left right : Registers.Regset}
    (h : Registers.Regset.mem r left = true) : Registers.Regset.mem r (Registers.Regset.union left right) = true := by
  unfold Registers.Regset.union
  have hrpos : 1 ≤ r := by
    unfold Registers.Regset.mem at h
    cases hg : left.get r with
    | none => simp [hg] at h
    | some value => exact regset_get_pos hg
  have hentry : ∃ value, (r, value) ∈ Maps.PTree.elements left := by
    unfold Registers.Regset.mem at h
    cases hg : left.get r with
    | none => simp [hg] at h
    | some value => exact ⟨value, Maps.PTree.elements_correct left r value hg⟩
  generalize Maps.PTree.elements left = entries at hentry ⊢
  induction entries generalizing right with
  | nil =>
      obtain ⟨value, hmem⟩ := hentry
      contradiction
  | cons entry entries ih =>
      simp only [List.foldl_cons]
      rcases hentry with ⟨value, hmem⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with hhere | htail
      · cases hhere
        apply foldAddsPreserve
        exact memAddSelf r right hrpos
      · apply ih (right := Registers.Regset.add entry.1 right) ⟨value, htail⟩

private theorem memUnionRight {r : Registers.reg} {left right : Registers.Regset}
    (h : Registers.Regset.mem r right = true) : Registers.Regset.mem r (Registers.Regset.union left right) = true := by
  exact foldAddsPreserve (Maps.PTree.elements left) right h

private theorem subsetbSound {left right : Registers.Regset} (h : subsetb left right = true) :
    ∀ {r}, Registers.Regset.mem r left = true → Registers.Regset.mem r right = true := by
  intro r hr
  have hentry : r ∈ Registers.Regset.elements left := by
    unfold Registers.Regset.mem at hr
    cases hg : left.get r with
    | none => simp [hg] at hr
    | some value =>
        unfold Registers.Regset.elements
        exact List.mem_map_of_mem (f := Prod.fst) (Maps.PTree.elements_correct left r value hg)
  exact (List.all_eq_true.mp h) r hentry

-- Lean: FSet's `equal_2` for `equalb`.
private theorem equalb_2 (s s' : Registers.Regset) (h : equalb s s' = true) :
    ∀ r, Registers.Regset.mem r s = true ↔ Registers.Regset.mem r s' = true := by
  simp only [equalb, Bool.and_eq_true] at h
  intro r
  exact ⟨subsetbSound h.1, subsetbSound h.2⟩

/-- Lean: the port's `Regset` as `FSetInterface_WS` (see above). -/
def RegsetWS : FSetInterface_WS where
  elt := Registers.reg
  t := Registers.Regset
  In := fun r s => Registers.Regset.mem r s = true
  empty := Registers.Regset.empty
  union := Registers.Regset.union
  equal := equalb
  equal_2 := equalb_2
  empty_1 := by intro r h; simp [Registers.Regset.mem, Registers.Regset.empty, Maps.PTree.empty,
    Maps.PTree.get] at h
  union_2 := fun _ _ _ h => memUnionLeft h
  union_3 := fun _ _ _ h => memUnionRight h

namespace RegsetLat
abbrev instSEMILATTICE := LFSet.instSEMILATTICE RegsetWS
end RegsetLat

-- Rocq: Module DS := Backward_Dataflow_Solver(RegsetLat)(NodeSetBackward).
/-! Lean: the namespace `DS` of `Backward_Dataflow_Solver`'s declarations at `RegsetLat` and
`NodeSetBackward` that the Rocq text uses (CONVENTIONS §5). -/
namespace DS
abbrev L := RegsetLat.instSEMILATTICE
abbrev fixpoint {A : Type} :=
  @Backward_Dataflow_Solver.fixpoint L NodeSetBackward.instNODE_SET A
abbrev fixpoint_solution {A : Type} :=
  @Backward_Dataflow_Solver.fixpoint_solution L NodeSetBackward.instNODE_SET A
end DS

def analyze (f: function): Option (Maps.PMap Registers.Regset) :=
  DS.fixpoint f.fn_code successors_instr (transfer f)

/-- Basic property of the liveness information computed by `analyze`. -/
theorem analyze_solution :
  ∀ f live n i s,
  analyze f = some live →
  Maps.PTree.get n f.fn_code = some i →
  s ∈ successors_instr i →
  Registers.Regset.Subset (transfer f s (Maps.PMap.get s live)) (Maps.PMap.get n live) := by
  intro f live n i s H H0 H1
  have H2 := DS.fixpoint_solution f.fn_code successors_instr (transfer f) live n i s H H0 H1
    (by intro n a h; unfold transfer; rw [h]; exact fun _ => Iff.rfl)
  exact fun {r} hr => H2 r hr

/-- Given an RTL function, compute (for every PC) the list of
  pseudo-registers that are used for the last time in the instruction
  at PC.  These are the registers that are used or defined by the instruction
  and dead afterwards.  -/
def last_uses_at (live: Maps.PMap Registers.Regset) (pc: node) (i: instruction) : List Registers.reg :=
  let l := Maps.PMap.get pc live
  let lu := List.filter (fun r => !(Registers.Regset.mem r l)) (instr_uses i)
  match instr_defs i with
  | none => lu
  | some r => if Registers.Regset.mem r l then lu else r :: lu

def last_uses (f: function) : Maps.PTree (List Registers.reg) :=
  match analyze f with
  | none => Maps.PTree.empty
  | some live => Maps.PTree.map (last_uses_at live) f.fn_code

end CompCert.Liveness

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

import CompCert.backend.LTL
import CompCert.lib.UnionFind

-- Lean port of CompCert 3.17 backend/Tunneling.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Tunneling

/-! Branch tunneling (optimization of branches to branches). -/

-- Rocq: From Coq Require Import FunInd.
-- Rocq: Require Import Coqlib Maps UnionFind.
-- Rocq: Require Import AST.
-- Rocq: Require Import LTL.
open CompCert.Coqlib CompCert.Maps CompCert.UnionFind CompCert.AST CompCert.LTL

/-! Branch tunneling shortens sequences of branches (with no intervening
  computations) by rewriting the branch and conditional branch instructions
  so that they jump directly to the end of the branch sequence.
  For example:
<<
     L1: branch L2;                       L1: branch L3;
     L2; branch L3;            becomes    L2: branch L3;
     L3: instr;                           L3: instr;
     L4: if (cond) goto L1;               L4: if (cond) goto L3;
>>
  This optimization can be applied to several of our intermediate
  languages.  We choose to perform it on the `LTL` language,
  after register allocation but before code linearization.
  Register allocation can delete instructions (such as dead
  computations or useless moves), therefore there are more
  opportunities for tunneling after allocation than before.
  Symmetrically, prior tunneling helps linearization to produce
  better code, e.g. by revealing that some `branch` instructions are
  dead code (as the "branch L3" in the example above). -/

/-! The naive implementation of branch tunneling would replace
  any branch to a node `pc` by a branch to the node
  `branch_target f pc`, defined as follows:
<<
  branch_target f pc = branch_target f pc'  if f(pc) = branch pc'
                     = pc                   otherwise
>>
  However, this definition can fail to terminate if
  the program can contain loops consisting only of branches, as in
<<
     L1: branch L1;
>>
  or
<<
     L1: branch L2;
     L2: branch L1;
>>
  Coq warns us of this fact by not accepting the definition
  of `branch_target` above.

  To handle this problem, we proceed in two passes:

- The first pass populates a union-find data structure, adding equalities
  between PCs of blocks that are connected by branches and no other
  computation.

- The second pass rewrites the code, replacing every branch to a node `pc`
  by a branch to the canonical representative of the equivalence class of `pc`. -/

/-! # Construction of the union-find data structure -/

-- Rocq: Module U := UnionFind.UF(PTree).
/-! Lean: the functor application is the namespace `U` with the declarations of `UnionFind.UF`
specialised to the map `U.PTreeMAP` that the Rocq text uses (CONVENTIONS §5). `U.PTreeMAP` is the
port's `PTree` as Rocq's `UnionFind.MAP`, with the node `x` stored at the key `x + 1` (P3: a `PTree`
has no key `0`, while `MAP.gsspec` has no positivity premise, and the union-find must also handle
a branch to the node `0`). -/
namespace U

/-- Lean: `PTree` as `UnionFind.MAP` (keys shifted by one, see above). -/
abbrev PTreeMAP : UnionFind.MAP where
  elt := node
  elt_eq := fun x y => instDecidableEqNat x y
  t := PTree
  empty := fun _ => PTree.empty
  get := fun x m => PTree.get (x + 1) m
  set := fun x v m => PTree.set (x + 1) v m
  gempty := fun _ x => PTree.gempty (x + 1)
  gsspec := by
    intro A x y v m
    show PTree.get (x + 1) (PTree.set (y + 1) v m) = if x = y then some v else PTree.get (x + 1) m
    rw [PTree.gsspec (x + 1) (Nat.succ_pos x) (y + 1)]
    by_cases h : x = y
    · subst h; simp
    · have h' : ¬ x + 1 = y + 1 := fun e => h (Nat.add_right_cancel e)
      simp only [h, h', if_false]

abbrev t := UnionFind.UF.t PTreeMAP
abbrev empty : t := UnionFind.UF.empty PTreeMAP
abbrev repr (u : t) (x : node) : node := UnionFind.UF.repr PTreeMAP u x
abbrev union (u : t) (a b : node) : t := UnionFind.UF.union PTreeMAP u a b
abbrev sameclass (u : t) (a b : node) : Prop := UnionFind.UF.sameclass PTreeMAP u a b
theorem repr_empty : ∀ a, repr empty a = a := UnionFind.UF.repr_empty PTreeMAP
theorem repr_union_1 :
    ∀ uf a b x, repr uf x ≠ repr uf a → repr (union uf a b) x = repr uf x :=
  UnionFind.UF.repr_union_1 PTreeMAP
theorem repr_union_2 :
    ∀ uf a b x, repr uf x = repr uf a → repr (union uf a b) x = repr uf b :=
  UnionFind.UF.repr_union_2 PTreeMAP
theorem repr_union_3 : ∀ uf a b, repr (union uf a b) b = repr uf b :=
  UnionFind.UF.repr_union_3 PTreeMAP
theorem sameclass_union_2 :
    ∀ uf a b x y, sameclass uf x y → sameclass (union uf a b) x y :=
  UnionFind.UF.sameclass_union_2 PTreeMAP

end U

/-- We start populating the union-find data structure by adding
    equalities `pc = pc'` for every block `pc: branch pc'` in the function. -/
def record_branch (uf: U.t) (pc: node) (b: bblock) : U.t :=
  match b with
  | .Lbranch s :: _ => U.union uf pc s
  | _ => uf

def record_branches (f: LTL.function) : U.t :=
  PTree.fold record_branch f.fn_code U.empty

/-! An additional optimization opportunity comes from conditional branches.
    Consider a block `pc: cond ifso ifnot`.  If the `ifso` case
    and the `ifnot` case jump to the same block `pc'`
    (modulo intermediate branches), the block can be simplified into
    `pc: branch pc'`, and the equality `pc = pc'` can be added to the
    union-find data structure. -/

/-! In rare cases, the extra equation `pc = pc'` introduced by the
    simplification of a conditional branch can trigger further simplifications
    of other conditional branches.  We therefore iterate the analysis
    until no optimizable conditional branch remains. -/

/-- The code `c` (first component of the `st` triple) starts identical
    to the code `fn.(fn_code)` of the current function, but each time
    conditional branch at `pc` is optimized, we remove the block at
    `pc` from the code `c`.  This guarantees termination of the
    iteration. -/
def record_cond (st: code × U.t × Bool) (pc: node) (b: bblock) : code × U.t × Bool :=
   match b with
  | .Lcond _cond _args s1 s2 :: _ =>
      let (c, u, _) := st
      if U.repr u s1 = U.repr u s2
      then (PTree.remove pc c, U.union u pc s1, true)
      else st
  | _ =>
      st

def record_conds_1 (cu: code × U.t) : code × U.t × Bool :=
  let (c, u) := cu; PTree.fold record_cond c (c, u, false)

def measure_state (cu: code × U.t) : Nat :=
  PTree_Properties.cardinal cu.1

-- Lean: Rocq's termination obligation of `record_conds` (its `Proof.` after the `Function`): a
-- scan that changed something removed a block from the code.
private theorem record_conds_1_decreases (c0 : code) (u0 : U.t) (c1 : code) (u1 : U.t)
    (h : record_conds_1 (c0, u0) = (c1, u1, true)) :
    measure_state (c1, u1) < measure_state (c0, u0) := by
  let P := fun (c : code) (s : code × U.t × Bool) =>
    (∀ pc, PTree.get pc c = none → PTree.get pc s.1 = PTree.get pc c0) ∧
    PTree_Properties.cardinal s.1 + (if s.2.2 then 1 else 0) ≤ PTree_Properties.cardinal c0
  have A : P c0 (PTree.fold record_cond c0 (c0, u0, false)) := by
    apply PTree_Properties.fold_rec
    · intro m m' a H ⟨H1, H2⟩
      exact ⟨fun pc hpc => H1 pc (by rw [H]; exact hpc), H2⟩
    · exact ⟨fun _ _ => rfl, by simp⟩
    · intro cd ⟨c, u, changed⟩ pc b NONE SOME ⟨HR1, HR2⟩
      have hpc : 0 < pc := PTree.get_pos SOME
      have NE : ∀ p, PTree.get p (PTree.set pc b cd) = none → p ≠ pc ∧ PTree.get p cd = none := by
        intro p hp
        by_cases h0 : p = 0
        · subst h0; exact ⟨Nat.ne_of_lt hpc, PTree.get_zero _⟩
        · rw [PTree.gsspec p (Nat.pos_of_ne_zero h0)] at hp
          by_cases e : p = pc
          · rw [if_pos e] at hp; cases hp
          · rw [if_neg e] at hp; exact ⟨e, hp⟩
      constructor
      · intro p EQ
        obtain ⟨hne, hcd⟩ := NE p EQ
        unfold record_cond
        split
        · simp only
          split
          · simp only; rw [PTree.gro _ _ _ hne]; exact HR1 p hcd
          · exact HR1 p hcd
        · exact HR1 p hcd
      · unfold record_cond
        split
        · simp only
          split
          · simp only [if_true]
            have := PTree_Properties.cardinal_remove pc c _ ((HR1 pc NONE).trans SOME)
            simp only at HR2
            split at HR2 <;> omega
          · exact HR2
        · exact HR2
  unfold record_conds_1 at h
  simp only at h
  rw [h] at A
  have := A.2
  simp only [if_true] at this
  unfold measure_state
  simp only
  omega

-- Lean: Rocq's `code * U.t * bool` is left-nested, Lean's `code × U.t × Bool` right-nested: the
-- `let (cu', changed) := record_conds_1 cu` of Rocq is the match on `(c', u', changed)`. `h` and
-- `hc` are used by the termination proof only.
set_option linter.unusedVariables false in
def record_conds (cu : code × U.t) : U.t :=
  match h : record_conds_1 cu with
  | (c', u', changed) => if hc : changed then record_conds (c', u') else cu.2
termination_by measure_state cu
decreasing_by
  subst hc
  obtain ⟨c0, u0⟩ := cu
  exact record_conds_1_decreases c0 u0 c' u' h

def record_gotos (f: LTL.function) : U.t :=
  record_conds (fn_code f, record_branches f)

/-! # Code transformation -/

/-! The code transformation rewrites all LTL instruction, replacing every
  successor `s` of every instruction by the canonical representative
  of its equivalence class in the union-find data structure.
  Additionally, `Lcond` conditional branches are turned into `Lbranch`
  unconditional branches whenever possible. -/

def tunnel_instr (u: U.t) (i: instruction) : instruction :=
  match i with
  | .Lbranch s => .Lbranch (U.repr u s)
  | .Lcond cond args s1 s2 =>
      let s1' := U.repr u s1; let s2' := U.repr u s2
      if s1' = s2'
      then .Lbranch s1'
      else .Lcond cond args s1' s2'
  | .Ljumptable arg tbl => .Ljumptable arg (List.map (U.repr u) tbl)
  | _ => i

def tunnel_block (u: U.t) (b: bblock) : bblock :=
  List.map (tunnel_instr u) b

def tunnel_function (f: LTL.function) : LTL.function :=
  let u := record_gotos f
  function.mkfunction
    (fn_sig f)
    (fn_stacksize f)
    (PTree.map1 (tunnel_block u) (fn_code f))
    (U.repr u (fn_entrypoint f))

def tunnel_fundef (f: LTL.fundef) : LTL.fundef :=
  AST.transf_fundef tunnel_function f

def tunnel_program (p: LTL.program) : LTL.program :=
  AST.transform_program tunnel_fundef p

end CompCert.Tunneling

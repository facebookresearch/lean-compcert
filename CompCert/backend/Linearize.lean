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

import CompCert.lib.Lattice
import CompCert.backend.Kildall
import CompCert.backend.Linear

-- Lean port of CompCert 3.17 backend/Linearize.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Linearize

/-! Linearization of the control-flow graph: translation from LTL to Linear -/

-- Rocq: From Coq Require Import FSets FSetAVL.
-- Rocq: Require Import Coqlib Maps Ordered Errors Lattice Kildall.
-- Rocq: Require Import AST Op Locations LTL Linear.
-- (LTL is not opened: its names clash with Linear's.)
open CompCert.Coqlib CompCert.Maps CompCert.Ordered CompCert.Errors CompCert.Lattice
  CompCert.Kildall CompCert.AST CompCert.Op CompCert.Locations CompCert.Linear

-- Rocq: Open Scope error_monad_scope.

/-! To translate from LTL to Linear, we must lay out the nodes
  of the LTL control-flow graph in some linear order, and insert
  explicit branches and conditional branches to make sure that
  each node jumps to its successors as prescribed by the
  LTL control-flow graph.  However, branches are not necessary
  if the fall-through behaviour of LTLin instructions already
  implements the desired flow of control.  For instance,
  consider the two LTL blocks
<<
    L1: Lop op args res; Lbranch L2
    L2: ...
>>
  If the instructions `L1` and `L2` are laid out consecutively in the LTLin
  code, we can generate the following Linear code:
<<
    L1: Lop op args res
    L2: ...
>>
  However, if this is not possible, an explicit `Lgoto` is needed:
<<
    L1: Lop op args res
        Lgoto L2
        ...
    L2: ...
>>
  The main challenge in code linearization is therefore to pick a
  ``good'' order for the nodes that exploits well the
  fall-through behavior.  Many clever trace picking heuristics
  have been developed for this purpose.

  In this file, we present linearization in a way that clearly
  separates the heuristic part (choosing an order for the basic blocks)
  from the actual code transformation parts.  We proceed in two passes:
- Choosing an order for the nodes.  This returns an enumeration of CFG
  nodes stating that they must be laid out in the order shown in the
  list.
- Generate Linear code where each node branches explicitly to its
  successors, except if one of these successors is the immediately
  following instruction.

  The beauty of this approach is that correct code is generated
  under surprisingly weak hypotheses on the enumeration of
  CFG nodes: it suffices that every reachable instruction occurs
  exactly once in the enumeration.  We therefore follow an approach
  based on validation a posteriori: a piece of untrusted Caml code
  implements the node enumeration heuristics, and the resulting
  enumeration is checked for correctness by Coq functions that are
  proved to be sound. -/

/-! # Determination of the order of basic blocks -/

/-! We first compute a mapping from CFG nodes to booleans,
  indicating whether a CFG instruction is reachable or not.
  This computation is a trivial forward dataflow analysis
  where the transfer function is the identity: the successors
  of a reachable instruction are reachable, by the very
  definition of reachability. -/

-- Rocq: Module DS := Dataflow_Solver(LBoolean)(NodeSetForward).
/-! Lean: the functor application is the namespace `DS` with the declarations of `Dataflow_Solver`
specialised to `LBoolean` and `NodeSetForward` that the Rocq text uses (CONVENTIONS §5). -/
namespace DS
abbrev L := LBoolean.instSEMILATTICE_WITH_TOP.toSEMILATTICE
abbrev NS := NodeSetForward.instNODE_SET
abbrev fixpoint {A : Type} (code : PTree.t A) (successors : A → List positive)
    (transf : positive → Bool → Bool) (ep : positive) (ev : Bool) : Option (PMap.t Bool) :=
  Dataflow_Solver.fixpoint L NS code successors transf ep ev
abbrev fixpoint_solution {A : Type} := @Dataflow_Solver.fixpoint_solution L NS A
abbrev fixpoint_entry {A : Type} := @Dataflow_Solver.fixpoint_entry L NS A
end DS

def reachable_aux (f: LTL.function) : Option (PMap.t Bool) :=
  DS.fixpoint
    (LTL.fn_code f) LTL.successors_block
    (fun _pc r => r)
    f.fn_entrypoint true

def reachable (f: LTL.function) : PMap.t Bool :=
  match reachable_aux f with
  | none => PMap.init true
  | some rs => rs

/-! We then enumerate the nodes of reachable blocks.
  This task is performed by external, untrusted Caml code. -/

-- Rocq: Parameter enumerate_aux: LTL.function -> PMap.t bool -> list node.
/-! Lean: the extraction `Parameter enumerate_aux` is the section variable `enumerate_aux` below,
an explicit argument of `enumerate`, `transf_function`, `transf_fundef` and `transf_program` (as
Allocation's `regalloc`, CONVENTIONS §4); the compiler (driver/Compiler.lean) reads it from its
oracles (the field `Oracles.enumerate_aux`), which the certificate (lean/exec/X86Certificate.lean)
instantiates with the Lean-only `enumerateHeuristic`, the port of `Linearizeaux.enumerate_aux`
(OCaml), defined at the end of this file. -/

section ENUMERATE

variable (enumerate_aux : LTL.function → PMap.t Bool → List LTL.node)

/-! Now comes the a posteriori validation of a node enumeration. -/

/-- Lean: Rocq's `Module Nodeset := FSetAVL.Make(OrderedPositive)`, rendered as a set of
positives over `PTree Unit` (P13); only the operations used by the pass, and FSet's `In`, are
declared. P3 (`positive = Nat`): a node `x` is stored at the key `x + 1`, since a `PTree` has no
key `0` and `nodeset_of_list` must also detect a duplicated node `0` (`nodeset_of_list_correct`). -/
abbrev Nodeset.t := PTree Unit
abbrev Nodeset.empty : Nodeset.t := PTree.empty
abbrev Nodeset.mem (x : LTL.node) (s : Nodeset.t) : Bool := (PTree.get (x + 1) s).isSome
abbrev Nodeset.add (x : LTL.node) (s : Nodeset.t) : Nodeset.t := PTree.set (x + 1) () s
abbrev Nodeset.In (x : LTL.node) (s : Nodeset.t) : Prop := Nodeset.mem x s = true

/-- Build a `Nodeset.t` from a list of nodes, checking that the list
  contains no duplicates. -/
def nodeset_of_list (l: List LTL.node) (s: Nodeset.t) : Errors.res Nodeset.t :=
  match l with
  | [] => .OK s
  | hd :: tl =>
      if Nodeset.mem hd s
      then .Error [.MSG "Linearize: duplicates in enumeration"]
      else nodeset_of_list tl (Nodeset.add hd s)

def check_reachable_aux
     (reach: PMap Bool) (s: Nodeset.t)
     (ok: Bool) (pc: LTL.node) (_bb: LTL.bblock) : Bool :=
  if PMap.get pc reach then ok && Nodeset.mem pc s else ok

def check_reachable
     (f: LTL.function) (reach: PMap Bool) (s: Nodeset.t) : Bool :=
  PTree.fold (check_reachable_aux reach s) (LTL.fn_code f) true

def enumerate (f: LTL.function) : Errors.res (List LTL.node) :=
  let reach := reachable f
  let enum := enumerate_aux f reach
  Errors.bind (nodeset_of_list enum Nodeset.empty) fun s =>
  if check_reachable f reach s
  then .OK enum
  else .Error [.MSG "Linearize: wrong enumeration"]

/-! # Translation from LTL to Linear -/

/-- We now flatten the structure of the CFG graph, laying out
  LTL blocks consecutively in the order computed by `enumerate`,
  and inserting branches to the labels of sucessors if necessary.
  Whether to insert a branch or not is determined by
  the `starts_with` function below.

  For LTL conditional branches `Lcond cond args s1 s2`,
  we have two possible translations:
<<
      Lcond cond args s1;       or     Lcond (not cond) args s2;
      Lgoto s2                         Lgoto s1
>>
  We favour the first translation if `s2` is the label of the
  next instruction, and the second if `s1` is the label of the
  next instruction, thus avoiding the insertion of a redundant `Lgoto`
  instruction. -/
def starts_with (lbl: label) (k: code) : Bool :=
  match k with
  | .Llabel lbl' :: k' => if lbl = lbl' then true else starts_with lbl k'
  | _ => false

def add_branch (s: label) (k: code) : code :=
  if starts_with s k then k else .Lgoto s :: k

def linearize_block (b: LTL.bblock) (k: code) : code :=
  match b with
  | [] => k
  | .Lop op args res :: b' =>
      .Lop op args res :: linearize_block b' k
  | .Lload chunk addr args dst :: b' =>
      .Lload chunk addr args dst :: linearize_block b' k
  | .Lgetstack sl ofs ty dst :: b' =>
      .Lgetstack sl ofs ty dst :: linearize_block b' k
  | .Lsetstack src sl ofs ty :: b' =>
      .Lsetstack src sl ofs ty :: linearize_block b' k
  | .Lstore chunk addr args src :: b' =>
      .Lstore chunk addr args src :: linearize_block b' k
  | .Lcall sig ros :: b' =>
      .Lcall sig ros :: linearize_block b' k
  | .Ltailcall sig ros :: _b' =>
      .Ltailcall sig ros :: k
  | .Lbuiltin ef args res :: b' =>
      .Lbuiltin ef args res :: linearize_block b' k
  | .Lbranch s :: _b' =>
      add_branch s k
  | .Lcond cond args s1 s2 :: _b' =>
      if starts_with s1 k then
        .Lcond (Op.negate_condition cond) args s2 :: add_branch s1 k
      else
        .Lcond cond args s1 :: add_branch s2 k
  | .Ljumptable arg tbl :: _b' =>
      .Ljumptable arg tbl :: k
  | .Lreturn :: _b' =>
      .Lreturn :: k

/-- Linearize a function body according to an enumeration of its nodes.  -/
def linearize_node (f: LTL.function) (pc: LTL.node) (k: code) : code :=
  match PTree.get pc f.fn_code with
  | none => k
  | some b => .Llabel pc :: linearize_block b k

def linearize_body (f: LTL.function) (enum: List LTL.node) : code :=
  list_fold_right (linearize_node f) enum []

/-! # Entry points for code linearization -/

def transf_function (f: LTL.function) : Errors.res Linear.function := do
  let enum ← enumerate enumerate_aux f
  .OK (function.mkfunction
       (LTL.fn_sig f)
       (LTL.fn_stacksize f)
       (add_branch (LTL.fn_entrypoint f) (linearize_body f enum)))

def transf_fundef (f: LTL.fundef) : Errors.res Linear.fundef :=
  AST.transf_partial_fundef (transf_function enumerate_aux) f

def transf_program (p: LTL.program) : Errors.res Linear.program :=
  AST.transform_partial_program (transf_fundef enumerate_aux) p

end ENUMERATE

/-! Lean: `Linearizeaux.enumerate_aux` (backend/Linearizeaux.ml, untrusted OCaml), ported as
`enumerateHeuristic`, the oracle that the certificate passes as `enumerate_aux`: join points, basic
blocks reachable from the entry point, flattened in decreasing order of their minimal node. Like the
OCaml function, it ignores its argument `reach`. -/


structure JoinState where
  visited : List LTL.node := []
  twice : List LTL.node := []

def joinTraverse (f : LTL.function) : Nat → LTL.node → JoinState → JoinState
  | 0, _, state => state
  | fuel + 1, pc, state =>
      if pc ∈ state.visited then
        if pc ∈ state.twice then state else { state with twice := pc :: state.twice }
      else
        let state := { state with visited := pc :: state.visited }
        match f.fn_code.get pc with
        | none => state
        | some block =>
            (LTL.successors_block block).foldl
              (fun current succ => joinTraverse f fuel succ current) state

def joinPoints (f : LTL.function) : List LTL.node :=
  (joinTraverse f (f.fn_code.elements.length + 1) f.fn_entrypoint {}).twice

def blockTerminator : LTL.bblock → Option LTL.instruction
  | [] => none
  | instr :: block =>
      match instr with
      | .Lbranch .. | .Ltailcall .. | .Lcond .. | .Ljumptable .. | .Lreturn => some instr
      | _ => blockTerminator block

structure BlockState where
  visited : List LTL.node := []
  blocks : List (LTL.node × List LTL.node) := []

def endBlock (nodes : List LTL.node) (minimum : LTL.node)
    (state : BlockState) : BlockState :=
  { state with blocks := (minimum, nodes.reverse) :: state.blocks }

/-- Fuelled presentation of `Linearizeaux.basic_blocks`.  Recursive calls only
follow CFG edges; the validator below rejects an incomplete result if malformed
input exhausts the conservative edge-depth bound. -/
def buildBlocks (f : LTL.function) (joins : List LTL.node) :
    Nat → Bool → List LTL.node → LTL.node → LTL.node → BlockState → BlockState
  | 0, _, _, _, _, state => state
  | fuel + 1, true, _, _, pc, state =>
      if pc ∈ state.visited then state
      else
        let state := { state with visited := pc :: state.visited }
        buildBlocks f joins fuel false [] pc pc state
  | fuel + 1, false, nodes, minimum, pc, state =>
      let nodes := pc :: nodes
      let minimum := Nat.min pc minimum
      match f.fn_code.get pc with
      | none => endBlock nodes minimum state
      | some block =>
          match blockTerminator block with
          | some (.Lbranch succ) =>
              if succ ∈ joins then
                buildBlocks f joins fuel true [] succ succ (endBlock nodes minimum state)
              else buildBlocks f joins fuel false nodes minimum succ state
          | some (.Lcond _ _ yes no) =>
              let state := endBlock nodes minimum state
              let state := buildBlocks f joins fuel true [] yes yes state
              buildBlocks f joins fuel true [] no no state
          | some (.Ljumptable _ table) =>
              let state := endBlock nodes minimum state
              table.foldl
                (fun current succ => buildBlocks f joins fuel true [] succ succ current) state
          | some (.Ltailcall ..) | some .Lreturn | _ => endBlock nodes minimum state

def enumerateHeuristic (f : LTL.function) (_reach : PMap.t Bool) : List LTL.node :=
  let joins := joinPoints f
  -- Entering a fresh basic block and visiting its first node are two distinct
  -- recursive calls in the fuelled presentation.
  let fuel := 2 * f.fn_code.elements.length + 2
  let blocks := (buildBlocks f joins fuel true [] f.fn_entrypoint f.fn_entrypoint {}).blocks
  -- Like CompCert, only the blocks reachable from the entry point are laid
  -- out: dead blocks left by Tunneling are dropped.
  (blocks.mergeSort fun left right => left.1 ≥ right.1).flatMap Prod.snd

end CompCert.Linearize

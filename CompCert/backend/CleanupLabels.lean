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
import CompCert.backend.Linear

-- Lean port of CompCert 3.17 backend/CleanupLabels.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.CleanupLabels

/-! Removal of useless labels introduced by the linearization pass.

  The linearization pass introduces one label for each node of the
  control-flow graph.  Many of these labels are never branched to,
  which can complicate further optimizations over linearized code.
  (There are no such optimizations yet.)  In preparation for these
  further optimizations, and to make the generated Linear code
  better-looking, the present pass removes labels that cannot be
  branched to. -/

-- Rocq: From Coq Require Import FSets FSetAVL.
-- Rocq: Require Import Coqlib Ordered.
-- Rocq: Require Import Linear.
open CompCert.Coqlib CompCert.Ordered CompCert.Linear

-- Rocq: Module Labelset := FSetAVL.Make(OrderedPositive).
-- Lean: the label set is a list (only membership matters to this pass; duplicates do not change
-- its result), with the FSet operations the pass uses (ADAPTATIONS.md).
namespace Labelset
  abbrev t := List label
  abbrev empty : t := []
  abbrev add (x : label) (s : t) : t := x :: s
  abbrev mem (x : label) (s : t) : Bool := decide (x ∈ s)
end Labelset

/-- Compute the set of labels that are mentioned in branch instructions. -/
def add_label_branched_to (ls: Labelset.t) (i: instruction) :=
  match i with
  | .Lgoto lbl => Labelset.add lbl ls
  | .Lcond _cond _args lbl => Labelset.add lbl ls
  | .Ljumptable _arg tbl => List.foldr Labelset.add ls tbl
  | _ => ls

def labels_branched_to (c: code) : Labelset.t :=
  List.foldl add_label_branched_to Labelset.empty c

/-- Remove label declarations for labels that are not in
    the `bto` (branched-to) set. -/
def remove_unused (bto: Labelset.t) (i: instruction) (k: code) : code :=
  match i with
  | .Llabel lbl =>
      if Labelset.mem lbl bto then i :: k else k
  | _ =>
      i :: k

def remove_unused_labels (bto: Labelset.t) (c: code) : code :=
  list_fold_right (remove_unused bto) c []

def cleanup_labels (c: code) :=
  remove_unused_labels (labels_branched_to c) c

/-! Entry points -/

def transf_function (f: function) : function :=
  function.mkfunction
     (fn_sig f)
     (fn_stacksize f)
     (cleanup_labels (fn_code f))

def transf_fundef (f: fundef) : fundef :=
  AST.transf_fundef transf_function f

def transf_program (p: program) : program :=
  AST.transform_program transf_fundef p

end CompCert.CleanupLabels

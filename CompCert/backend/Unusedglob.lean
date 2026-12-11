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
import CompCert.lib.Iteration
import CompCert.backend.Registers
import CompCert.backend.RTL

-- Lean port of CompCert 3.17 backend/Unusedglob.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Unusedglob

/-! Elimination of unreferenced static definitions -/

-- Rocq: From Coq Require Import FSets.
-- Rocq: Require Import Coqlib Maps Ordered Iteration Errors.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Op Registers RTL.

-- (Lean: Ordered is not opened: the port's file does not import it.)
open CompCert.Coqlib CompCert.Maps CompCert.Iteration CompCert.Errors CompCert.AST CompCert.Linking
  CompCert.Op CompCert.Registers CompCert.RTL

-- Rocq: Local Open Scope string_scope.

/-! # Determination of global identifiers that are referenced -/

/-! The working set -/

/-- Lean: Rocq's `Module IS := FSetAVL.Make(OrderedPositive)`, rendered as a set of positives over
`PTree Unit` (P13); only the operations used by the pass are declared. -/
abbrev IS.t := Maps.PTree Unit
abbrev IS.empty : IS.t := Maps.PTree.empty
abbrev IS.mem (x : AST.ident) (s : IS.t) : Bool := (Maps.PTree.get x s).isSome
abbrev IS.add (x : AST.ident) (s : IS.t) : IS.t := Maps.PTree.set x () s
abbrev IS.remove (x : AST.ident) (s : IS.t) : IS.t := Maps.PTree.remove x s
abbrev IS.for_all (f : AST.ident → Bool) (s : IS.t) : Bool :=
  Maps.PTree.fold (fun r x _ => r && f x) s true

structure workset where
  mk_workset ::
  w_seen : IS.t
  w_todo : List AST.ident

def add_workset (id: AST.ident) (w: workset) : workset :=
  if IS.mem id w.w_seen
  then w
  else { w_seen := IS.add id w.w_seen, w_todo := id :: w.w_todo }

def addlist_workset (l: List AST.ident) (w: workset) : workset :=
  match l with
  | [] => w
  | id :: l' => addlist_workset l' (add_workset id w)

/-! Global symbols referenced in a function or variable definition -/

def ref_instruction (i: instruction) : List AST.ident :=
  match i with
  | .Inop _ => []
  | .Iop op _ _ _ => globals_operation op
  | .Iload _ addr _ _ _ => globals_addressing addr
  | .Istore _ addr _ _ _ => globals_addressing addr
  | .Icall _ (.inl _) _ _ _ => []
  | .Icall _ (.inr id) _ _ _ => [id]
  | .Itailcall _ (.inl _) _ => []
  | .Itailcall _ (.inr id) _ => [id]
  | .Ibuiltin _ args _ _ => AST.globals_of_builtin_args args
  | .Icond _ _ _ _ => []
  | .Ijumptable _ _ => []
  | .Ireturn _ => []

def add_ref_instruction (w: workset) (_pc: node) (i: instruction) : workset :=
  addlist_workset (ref_instruction i) w

def add_ref_function (f: function) (w: workset): workset :=
  Maps.PTree.fold add_ref_instruction f.fn_code w

def add_ref_init_data (w: workset) (i: AST.init_data) : workset :=
  match i with
  | .Init_addrof id _ => add_workset id w
  | _ => w

def add_ref_globvar (gv: AST.globvar Unit) (w: workset): workset :=
  List.foldl add_ref_init_data w gv.gvar_init

abbrev prog_map : Type := Maps.PTree (AST.globdef fundef Unit)

def add_ref_definition (pm: prog_map) (id: AST.ident) (w: workset): workset :=
  match Maps.PTree.get id pm with
  | none => w
  | some (.Gfun (.Internal f)) => add_ref_function f w
  | some (.Gfun (.External _)) => w
  | some (.Gvar gv) => add_ref_globvar gv w

/-- The initial workset is composed of all public definitions of the compilation unit,
    plus the "main" entry point. -/
def initial_workset (p: program): workset :=
  add_workset p.prog_main
    (List.foldl (fun w id => add_workset id w)
                { w_seen := IS.empty, w_todo := [] }
                p.prog_public)

/-- Traversal of the dependency graph. -/
def iter_step (pm: prog_map) (w: workset) : IS.t ⊕ workset :=
  match w.w_todo with
  | [] =>
      .inl w.w_seen
  | id :: rem =>
      .inr (add_ref_definition pm id { w_seen := w.w_seen, w_todo := rem })

def used_globals (p: program) (pm: prog_map) : Option IS.t :=
  PrimIter.iterate (iter_step pm) (initial_workset p)

/-! # Elimination of unreferenced global definitions -/

/-- We also eliminate multiple definitions of the same global name, keeping only
  the last definition (in program definition order). -/
def filter_globdefs (used: IS.t) (accu defs: List (AST.ident × AST.globdef fundef Unit)) :
    List (AST.ident × AST.globdef fundef Unit) :=
  match defs with
  | [] => accu
  | (id, gd) :: defs' =>
      if IS.mem id used
      then filter_globdefs (IS.remove id used) ((id, gd) :: accu) defs'
      else filter_globdefs used accu defs'

/-- To ensure compatibility with linking, we must ensure that all the
  global names referenced are defined in the compilation unit, with
  the possible exception of the `prog_main` name. -/
def global_defined (p: program) (pm: prog_map) (id: AST.ident) : Bool :=
  match Maps.PTree.get id pm with | some _ => true | none => decide (id = p.prog_main)

def transform_program (p: program) : Errors.res program :=
  let pm := (AST.prog_defmap p)
  match used_globals p pm with
  | none => .Error [.MSG "Unusedglob: analysis failed"]
  | some used =>
      if IS.for_all (global_defined p pm) used then
        .OK { prog_defs := filter_globdefs used [] (List.reverse p.prog_defs),
              prog_public := p.prog_public,
              prog_main := p.prog_main }
      else
        .Error [.MSG "Unusedglob: reference to undefined global"]

end CompCert.Unusedglob

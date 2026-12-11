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
import CompCert.backend.Locations
import CompCert.backend.Conventions
import CompCert.backend.Linear

-- Lean port of CompCert 3.17 backend/Debugvar.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Debugvar

/-! Computation of live ranges for local variables that carry
    debugging information. -/

-- Rocq: Require Import Axioms Coqlib Maps Iteration Errors.
-- Rocq: Require Import Integers Floats AST.
-- Rocq: Require Import Machregs Locations Conventions Linear.

open CompCert.Coqlib CompCert.Maps CompCert.Iteration CompCert.Errors CompCert.Integers
  CompCert.Floats CompCert.AST CompCert.Machregs CompCert.Locations CompCert.Conventions
  CompCert.Linear

/-- A debug info is a `builtin_arg loc` expression that safely evaluates
   in any context. -/
def safe_builtin_arg {A: Type} (a: AST.builtin_arg A) : Prop :=
  match a with
  | .BA _ | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ => True
  | .BA_splitlong hi lo => safe_builtin_arg hi ∧ safe_builtin_arg lo
  | _ => False

abbrev debuginfo := { a : AST.builtin_arg loc // safe_builtin_arg a }

/-- Normalization of debug info.  Prefer an actual location to a constant.
    Make sure that the debug info is safe to evaluate in any context. -/
def normalize_debug_1 (a: AST.builtin_arg loc) : Option debuginfo :=
  match a with
  | .BA x => some ⟨.BA x, trivial⟩
  | .BA_int n => some ⟨.BA_int n, trivial⟩
  | .BA_long n => some ⟨.BA_long n, trivial⟩
  | .BA_float n => some ⟨.BA_float n, trivial⟩
  | .BA_single n => some ⟨.BA_single n, trivial⟩
  | .BA_splitlong (.BA hi) (.BA lo) => some ⟨.BA_splitlong (.BA hi) (.BA lo), ⟨trivial, trivial⟩⟩
  | _ => none

def normalize_debug (l: List (AST.builtin_arg loc)) : Option debuginfo :=
  match l with
  | [] => none
  | a :: l' =>
      match a with
      | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ =>
          match normalize_debug l' with
          | some i => some i
          | none => normalize_debug_1 a
      | _ => normalize_debug_1 a

/-! # Availability analysis -/

/-! This static analysis tracks which locations (registers and stack slots)
    contain the values of which C local variables.

    The abstraction of the program state at a program point is a list of
    pairs (variable name, location).  It is kept sorted by increasing name.
    The location is represented by a safe `builtin_arg loc` expression. -/

abbrev avail : Type := List (AST.ident × debuginfo)

/-! Operations on `avail` abstract states. -/

def set_state (v: AST.ident) (i: debuginfo) (s: avail) : avail :=
  match s with
  | [] => [(v, i)]
  | vi'@(v', _) :: s' =>
      match compare v v' with
      | .eq => (v, i) :: s'
      | .lt => (v, i) :: s
      | .gt => vi' :: set_state v i s'

def remove_state (v: AST.ident) (s: avail) : avail :=
  match s with
  | [] => []
  | vi'@(v', _) :: s' =>
      match compare v v' with
      | .eq => s'
      | .lt => s
      | .gt => vi' :: remove_state v s'

def set_debug_info (v: AST.ident) (info: List (AST.builtin_arg loc)) (s: avail) :=
  match normalize_debug info with
  | some a => set_state v a s
  | none   => remove_state v s

/-! When the program writes to a register or stack location, some
  availability information is invalidated. -/

def arg_no_overlap (a: AST.builtin_arg loc) (l: loc) : Bool :=
  match a with
  | .BA l' => decide (Loc.diff l' l)
  | .BA_splitlong hi lo => arg_no_overlap hi l && arg_no_overlap lo l
  | _ => true

def kill (l: loc) (s: avail) : avail :=
  List.filter (fun vi => arg_no_overlap vi.2.1 l) s

def kill_res (r: AST.builtin_res Machregs.mreg) (s: avail) : avail :=
  match r with
  | .BR r => kill (R r) s
  | .BR_none => s
  | .BR_splitlong hi lo => kill_res hi (kill_res lo s)

/-! Likewise when a function call takes place. -/

def arg_preserved (a: AST.builtin_arg loc) : Bool :=
  match a with
  | .BA (R r) =>
      -- Lean: `List.In_dec mreg_eq` is membership decided through `DecidableEq MReg`.
      !(@decide (r ∈ Conventions1.destroyed_at_call)
        (@List.instDecidableMemOfLawfulBEq _ instBEqOfDecidableEq _ r Conventions1.destroyed_at_call))
  | .BA (S _ _ _) => true
  | .BA_splitlong hi lo => arg_preserved hi && arg_preserved lo
  | _ => true

def kill_at_call (s: avail) : avail :=
  List.filter (fun vi => arg_preserved vi.2.1) s

/-! The join of two availability states is the intersection of the
    corresponding lists. -/

-- Lean: Rocq's `decide equality` script is the derived `DecidableEq` instance of `BuiltinArg`.
deriving instance DecidableEq for AST.builtin_arg

def eq_arg (a1 a2: AST.builtin_arg loc) : Decidable (a1 = a2) := decEq a1 a2

def eq_debuginfo (i1 i2: debuginfo) : Decidable (i1 = i2) :=
  match eq_arg i1.1 i2.1 with
  | isTrue h => isTrue (Subtype.ext h)
  | isFalse h => isFalse (fun e => h (congrArg Subtype.val e))

def join (s1: avail) (s2: avail) : avail :=
  match s1 with
  | [] => []
  | vi1@(v1, i1) :: s1' =>
      let rec join2 (s2: avail) : avail :=
        match s2 with
        | [] => []
        | (v2, i2) :: s2' =>
            match compare v1 v2 with
            | .eq => if (eq_debuginfo i1 i2).decide then vi1 :: join s1' s2' else join s1' s2'
            | .lt => join s1' s2
            | .gt => join2 s2'
      join2 s2

def eq_state (s1 s2: avail) : Decidable (s1 = s2) :=
  letI : DecidableEq debuginfo := eq_debuginfo
  decEq s1 s2

def top : avail := []

/-! Record availability information at labels. -/

abbrev labelmap := Maps.PTree avail × Bool

def get_label (lbl: label) (lm: labelmap) : Option avail :=
  Maps.PTree.get lbl lm.1

def update_label (lbl: label) (s1: avail) (lm: labelmap) :
                                  labelmap × avail :=
  match get_label lbl lm with
  | none =>
      ((Maps.PTree.set lbl s1 lm.1, true), s1)
  | some s2 =>
      let s := join s1 s2
      if (eq_state s s2).decide
      then (lm, s2)
      else ((Maps.PTree.set lbl s lm.1, true), s)

def update_labels (lbls: List label) (s: avail) (lm: labelmap) :
                                  labelmap :=
  match lbls with
  | [] => lm
  | lbl1 :: lbls =>
      update_labels lbls s (update_label lbl1 s lm).1

/-! Classification of builtins -/

def is_debug_setvar (ef: AST.external_function) :=
  match ef with
  | .EF_debug 2 txt _ => some txt
  | _ => none

def is_builtin_debug_setvar (i: instruction) :=
  match i with
  | .Lbuiltin ef _ .BR_none => is_debug_setvar ef
  | _ => none

/-! The transfer function for the forward dataflow analysis. -/

def transfer (lm: labelmap) (before: Option avail) (i: instruction):
                                      labelmap × Option avail :=
  match before with
  | none =>
      match i with
      | .Llabel lbl => (lm, get_label lbl lm)
      | _ => (lm, none)
  | some s =>
      match i with
      | .Lgetstack _ _ _ rd =>
          (lm, some (kill (R rd) s))
      | .Lsetstack _ sl ofs ty =>
          (lm, some (kill (S sl ofs ty) s))
      | .Lop _ _ dst =>
          (lm, some (kill (R dst) s))
      | .Lload _ _ _ dst =>
          (lm, some (kill (R dst) s))
      | .Lstore _ _ _ _ =>
          (lm, before)
      | .Lcall _ _ =>
          (lm, some (kill_at_call s))
      | .Ltailcall _ _ =>
          (lm, none)
      | .Lbuiltin ef args res =>
          let s' :=
            match is_debug_setvar ef with
            | some v => set_debug_info v args s
            | none   => s
          (lm, some (kill_res res s'))
      | .Llabel lbl =>
          let (lm1, s1) := update_label lbl s lm
          (lm1, some s1)
      | .Lgoto lbl =>
          let (lm1, _s1) := update_label lbl s lm
          (lm1, none)
      | .Lcond _ _ lbl =>
          let (lm1, _s1) := update_label lbl s lm
          (lm1, before)
      | .Ljumptable _ lbls =>
          (update_labels lbls s lm, none)
      | .Lreturn =>
          (lm, none)

/-- One pass of forward analysis over the code `c`.
    Return an updated label map. -/
def ana_code (lm: labelmap) (before: Option avail) (c: code) : labelmap :=
  match c with
  | [] => lm
  | i :: c =>
      let (lm1, after) := transfer lm before i
      ana_code lm1 after c

/-- Iterate `ana_code` until the label map is stable. -/
def ana_iter (c: code) (lm: labelmap) : labelmap ⊕ labelmap :=
  let lm' := ana_code (lm.1, false) (some top) c
  if lm'.2 then .inr lm' else .inl lm

def ana_function (f: function) : Option labelmap :=
  PrimIter.iterate (ana_iter f.fn_code) (Maps.PTree.empty, false)

/-! # Code transformation -/

/-! Compute the changes between two abstract states -/

def diff (s1 s2: avail) : avail :=
  match s1 with
  | [] => []
  | vi1@(v1, i1) :: s1' =>
      let rec diff2 (s2: avail) : avail :=
        match s2 with
        | [] => s1
        | (v2, i2) :: s2' =>
            match compare v1 v2 with
            | .eq => if (eq_debuginfo i1 i2).decide then diff s1' s2' else vi1 :: diff s1' s2'
            | .lt => vi1 :: diff s1' s2
            | .gt => diff2 s2'
      diff2 s2

def delta_state (before after: Option avail) : avail × avail :=
  match before, after with
  | none, none => ([], [])
  | some b, none => (b, [])
  | none, some a => ([], a)
  | some b, some a => (diff b a, diff a b)

/-! Insert debug annotations at the beginning and end of live ranges
    of locations that correspond to source local variables. -/

def add_start_range (vi: AST.ident × debuginfo) (c: code) : code :=
  let (v, i) := vi
  .Lbuiltin (.EF_debug 3 v []) [i.1] .BR_none :: c

def add_end_range (vi: AST.ident × debuginfo) (c: code) : code :=
  let (v, _i) := vi
  .Lbuiltin (.EF_debug 4 v []) [] .BR_none :: c

def add_delta_ranges (before after: Option avail) (c: code) : code :=
  let (killed, born) := delta_state before after
  List.foldr add_end_range (List.foldr add_start_range c born) killed

def skip_debug_setvar (lm: labelmap) (before: Option avail) (c: code) : Option avail :=
  match c with
  | [] => before
  | i :: c' =>
      match is_builtin_debug_setvar i with
      | some _ => skip_debug_setvar lm (transfer lm before i).2 c'
      | none => before

def transf_code (lm: labelmap) (before: Option avail) (c: code) : code :=
  match c with
  | [] => []
  | .Lgoto lbl1 :: .Llabel lbl2 :: c' =>
      -- This special case avoids some redundant start/end annotations
      let after := get_label lbl2 lm
      .Lgoto lbl1 :: .Llabel lbl2 ::
      add_delta_ranges before after (transf_code lm after c')
  | i :: c' =>
      let after := skip_debug_setvar lm (transfer lm before i).2 c'
      i :: add_delta_ranges before after (transf_code lm after c')

-- Rocq: Local Open Scope string_scope.

def transf_function (f: function) : Errors.res function :=
  match ana_function f with
  | none => .Error [.MSG "Debugvar: analysis diverges"]
  | some lm =>
      .OK (function.mkfunction f.fn_sig f.fn_stacksize
                     (transf_code lm (some top) f.fn_code))

def transf_fundef (fd: fundef) : Errors.res fundef :=
  AST.transf_partial_fundef transf_function fd

def transf_program (p: program) : Errors.res program :=
  AST.transform_partial_program transf_fundef p

end CompCert.Debugvar

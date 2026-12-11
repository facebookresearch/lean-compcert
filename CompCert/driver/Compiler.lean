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

import CompCert.common.Linking
import CompCert.common.Smallstep
import CompCert.cfrontend.Csem
import CompCert.cfrontend.Cexec
import CompCert.cfrontend.Cstrategy
import CompCert.cfrontend.Initializers
import CompCert.cfrontend.SimplExprproof
import CompCert.cfrontend.SimplLocalsproof
import CompCert.cfrontend.Cshmgenproof
import CompCert.cfrontend.Cminorgenproof
import CompCert.backend.Selectionproof
import CompCert.backend.RTLgenproof
import CompCert.backend.Tailcallproof
import CompCert.backend.Inliningproof
import CompCert.backend.Renumberproof
import CompCert.backend.Constpropproof
import CompCert.backend.CSEproof
import CompCert.backend.Deadcodeproof
import CompCert.backend.Unusedglobproof
import CompCert.backend.Allocproof
import CompCert.backend.Tunnelingproof
import CompCert.backend.Linearizeproof
import CompCert.backend.CleanupLabelsproof
import CompCert.backend.Debugvarproof
import CompCert.backend.Stackingproof
import CompCert.x86.Asmgenproof
import CompCert.lean.support.RTLProgramPositiveProof
import CompCert.lean.support.CSEProgramPositiveProof
import CompCert.lean.support.RTLgenStmtPositiveProof
import CompCert.driver.Compopts

-- Lean port of CompCert 3.17 driver/Compiler.v; differences: see docs/mirror/ADAPTATIONS.md


namespace CompCert.Compiler

/-! The whole compiler and its proof of semantic preservation -/

/-! Libraries. -/

-- Rocq: From Coq Require Import String.
-- Rocq: Require Import Coqlib Errors.
-- Rocq: Require Import AST Linking Smallstep.
open CompCert.Coqlib CompCert.Errors CompCert.AST CompCert.Linking CompCert.Smallstep

/-! Languages (syntax and semantics). -/

-- Rocq: Require Ctypes Csyntax Csem Cstrategy Cexec.
-- Rocq: Require Clight.
-- Rocq: Require Csharpminor.
-- Rocq: Require Cminor.
-- Rocq: Require CminorSel.
-- Rocq: Require RTL.
-- Rocq: Require LTL.
-- Rocq: Require Linear.
-- Rocq: Require Mach.
-- Rocq: Require Asm.

/-! Translation passes. -/

-- Rocq: Require Initializers.
-- Rocq: Require SimplExpr.
-- Rocq: Require SimplLocals.
-- Rocq: Require Cshmgen.
-- Rocq: Require Cminorgen.
-- Rocq: Require Selection.
-- Rocq: Require RTLgen.
-- Rocq: Require Tailcall.
-- Rocq: Require Inlining.
-- Rocq: Require Renumber.
-- Rocq: Require Constprop.
-- Rocq: Require CSE.
-- Rocq: Require Deadcode.
-- Rocq: Require Unusedglob.
-- Rocq: Require Allocation.
-- Rocq: Require Tunneling.
-- Rocq: Require Linearize.
-- Rocq: Require CleanupLabels.
-- Rocq: Require Debugvar.
-- Rocq: Require Stacking.
-- Rocq: Require Asmgen.

/-! Proofs of semantic preservation. -/

-- Rocq: Require SimplExprproof.
-- Rocq: Require SimplLocalsproof.
-- Rocq: Require Cshmgenproof.
-- Rocq: Require Cminorgenproof.
-- Rocq: Require Selectionproof.
-- Rocq: Require RTLgenproof.
-- Rocq: Require Tailcallproof.
-- Rocq: Require Inliningproof.
-- Rocq: Require Renumberproof.
-- Rocq: Require Constpropproof.
-- Rocq: Require CSEproof.
-- Rocq: Require Deadcodeproof.
-- Rocq: Require Unusedglobproof.
-- Rocq: Require Allocproof.
-- Rocq: Require Tunnelingproof.
-- Rocq: Require Linearizeproof.
-- Rocq: Require CleanupLabelsproof.
-- Rocq: Require Debugvarproof.
-- Rocq: Require Stackingproof.
-- Rocq: Require Asmgenproof.

/-! Command-line flags. -/

-- Rocq: Require Import Compopts.
open CompCert.Compopts

/-! Pretty-printers (defined in Caml). -/

/-! Lean: Rocq's extraction `Parameter`s `print_*` are printers with no effect (`fun _ => ()`): the
port prints its intermediate languages with its own tools (`lean/exec/*Dump`), outside the
compiler (ADAPTATIONS.md, DR3). -/

def print_Clight (_ : Clight.program) : Unit := ()

def print_Cminor (_ : Cminor.program) : Unit := ()

def print_RTL (_ : Int) (_ : RTL.program) : Unit := ()

def print_LTL (_ : LTL.program) : Unit := ()

def print_Mach (_ : Mach.program) : Unit := ()

-- Rocq: Local Open Scope string_scope.

/-! Lean: the extraction `Parameter`s that `transf_c_program` reads are the fields of `Oracles`,
with Rocq's names (CONVENTIONS §4), so that every theorem below holds for any of them, as in Rocq:
- the flags of `driver/Compopts.v` that select passes, `optim_tailcalls`, `optim_constprop`,
  `optim_CSE`, `optim_redundancy` and `debug` (Rocq writes `Compopts.optim_tailcalls`; the
  certificate of `lean/exec/X86Certificate` sets them to `Compopts`' `-O` values);
- `first_unused_ident` (cfrontend/SimplExpr.v), `compile_switch` and `if_conversion_heuristic`
  (backend/Selection.v; the certificate passes `Selection.compile_switch` and
  `Selection.if_conversion_heuristic`, the ports of CompCert's OCaml `Switchaux.compile_switch` and
  `Selectionaux.if_conversion_heuristic`), `more_likely` (backend/RTLgen.v, the branch
  prediction of `RTLgen.transl_stmt`), `inlining_analysis` (backend/Inlining.v; Rocq's
  abstract `inlining_info` is a candidate set and `should_inline` its membership test, which loses
  no generality: see ADAPTATIONS.md DR3) and `regalloc` (backend/Allocation.v, Rocq's type: a
  function of the function being allocated only, which `CompCert's_passes` needs, since the
  relation of every pass must be the same for all compilation units) and `enumerate_aux`
  (backend/Linearize.v, the block enumeration that `Linearize.enumerate` checks; the certificate
  passes `Linearize.enumerateHeuristic`, the port of CompCert's OCaml `Linearizeaux.enumerate_aux`).
  The variant whose register
  allocator also receives the RTL program it allocates (the certificate consumer locates each
  function in it) is `OraclesP` at the end of this file, with its corollaries (DR3).
The printers above have no field: a function into `Unit` is unique. -/
structure Oracles where
  optim_tailcalls : Unit → Bool
  optim_constprop : Unit → Bool
  optim_CSE : Unit → Bool
  optim_redundancy : Unit → Bool
  debug : Unit → Bool
  first_unused_ident : Unit → ident
  compile_switch : Int → Nat → Switch.table → Switch.comptree
  if_conversion_heuristic :
    ident → Cminor.expr → Cminor.expr → Cminor.expr → AST.typ → CminorSel.stmt → Bool
  more_likely : CminorSel.condexpr → CminorSel.stmt → CminorSel.stmt → Bool
  inlining_analysis : RTL.program → Inlining.inlining_info
  regalloc : RTL.function → res LTL.function
  enumerate_aux : LTL.function → Maps.PMap.t Bool → List LTL.node

/-! # Composing the translation passes -/

/-- We first define useful monadic composition operators,
    along with funny (but convenient) notations. -/
def apply_total {A B : Type} (x : res A) (f : A → B) : res B :=
  match x with | Error msg => Error msg | OK x1 => OK (f x1)

def apply_partial {A B : Type}
                  (x : res A) (f : A → res B) : res B :=
  match x with | Error msg => Error msg | OK x1 => f x1

-- Lean: Rocq's level 50 is below Rocq's `=` (70); Lean's `=` is at 50, so the operators are at 60
-- (left associative), which keeps Rocq's parse of `x @@ print f = x`.
scoped notation:60 a:60 " @@@ " b:61 => apply_partial a b

scoped notation:60 a:60 " @@ " b:61 => apply_total a b

def print {A : Type} (printer : A → Unit) (prog : A) : A :=
  let _unused := printer prog; prog

def time {A B : Type} (_name : String) (f : A → B) : A → B := f

def total_if {A : Type}
          (flag : Unit → Bool) (f : A → A) (prog : A) : A :=
  if flag () then f prog else prog

def partial_if {A : Type}
          (flag : Unit → Bool) (f : A → res A) (prog : A) : res A :=
  if flag () then f prog else OK prog

/-! We define three translation functions for whole programs: one
  starting with a C program, one with a Cminor program, one with an
  RTL program.  The three translations produce Asm programs ready for
  pretty-printing and assembling. -/

section COMPOSE

variable (O : Oracles)

def transf_rtl_program (f : RTL.program) : res Asm.program :=
   OK f
   @@ print (print_RTL 0)
   @@ total_if O.optim_tailcalls (time "Tail calls" Tailcall.transf_program)
   @@ print (print_RTL 1)
  @@@ time "Inlining" (Inlining.transf_program O.inlining_analysis)
   @@ print (print_RTL 2)
   @@ time "Renumbering" Renumber.transf_program
   @@ print (print_RTL 3)
   @@ total_if O.optim_constprop (time "Constant propagation" Constprop.transf_program)
   @@ print (print_RTL 4)
   @@ total_if O.optim_constprop (time "Renumbering" Renumber.transf_program)
   @@ print (print_RTL 5)
  @@@ partial_if O.optim_CSE (time "CSE" CSE.transf_program)
   @@ print (print_RTL 6)
  @@@ partial_if O.optim_redundancy (time "Redundancy elimination" Deadcode.transf_program)
   @@ print (print_RTL 7)
  @@@ time "Unused globals" Unusedglob.transform_program
   @@ print (print_RTL 8)
  @@@ time "Register allocation" (Allocation.transf_program O.regalloc)
   @@ print print_LTL
   @@ time "Branch tunneling" Tunneling.tunnel_program
  @@@ time "CFG linearization" (Linearize.transf_program O.enumerate_aux)
   @@ time "Label cleanup" CleanupLabels.transf_program
  @@@ partial_if O.debug (time "Debugging info for local variables" Debugvar.transf_program)
  @@@ time "Mach generation" Stacking.transf_program
   @@ print print_Mach
  @@@ time "Asm generation" Asmgen.transf_program

def transf_cminor_program (p : Cminor.program) : res Asm.program :=
   OK p
   @@ print print_Cminor
  @@@ time "Instruction selection" (Selection.sel_program O.compile_switch O.if_conversion_heuristic)
  @@@ time "RTL generation" (RTLgen.transl_program O.more_likely)
  @@@ transf_rtl_program O

def transf_clight_program (p : Clight.program) : res Asm.program :=
  OK p
   @@ print print_Clight
  @@@ time "Simplification of locals" SimplLocals.transf_program
  @@@ time "C#minor generation" Cshmgen.transl_program
  @@@ time "Cminor generation" Cminorgen.transl_program
  @@@ transf_cminor_program O

def transf_c_program (p : Csyntax.program) : res Asm.program :=
  OK p
  @@@ time "Clight generation" (SimplExpr.transl_program O.first_unused_ident)
  @@@ transf_clight_program O

end COMPOSE

/-! Force `Initializers` and `Cexec` to be extracted as well. -/

def transl_init := Initializers.transl_init

def cexec_do_step := @Cexec.do_step

/-! The following lemmas help reason over compositions of passes. -/

theorem print_identity :
    ∀ {A : Type} (printer : A → Unit) (prog : A),
    print printer prog = prog := by
  intros; rfl

theorem compose_print_identity :
    ∀ {A : Type} (x : res A) (f : A → Unit),
    x @@ print f = x := by
  intro A x f
  cases x <;> rfl

/-! # Relational specification of compilation -/

def match_if {A : Type} (flag : Unit → Bool) (R : A → A → Prop) : A → A → Prop :=
  if flag () then R else Eq

theorem total_if_match :
    ∀ {A : Type} (flag : Unit → Bool) (f : A → A) (rel : A → A → Prop) (prog : A),
    (∀ p, rel p (f p)) →
    match_if flag rel prog (total_if flag f prog) := by
  intro A flag f rel prog H
  unfold match_if total_if
  cases flag () <;> simp [H]

theorem partial_if_match :
    ∀ {A : Type} (flag : Unit → Bool) (f : A → res A) (rel : A → A → Prop) (prog tprog : A),
    (∀ p tp, f p = OK tp → rel p tp) →
    partial_if flag f prog = OK tprog →
    match_if flag rel prog tprog := by
  intro A flag f rel prog tprog H E
  unfold match_if partial_if at *
  cases h : flag () <;> simp only [h] at E ⊢
  · cases E; rfl
  · exact H _ _ E

instance TransfIfLink {A : Type} [LA : Linker A]
    (flag : Unit → Bool) (transf : A → A → Prop) [TL : TransfLink transf] :
    TransfLink (match_if flag transf) := by
  unfold match_if
  cases flag ()
  · refine ⟨?_⟩
    intro p1 p2 tp1 tp2 p H E1 E2
    simp only [Bool.false_eq_true, ↓reduceIte] at E1 E2
    subst E1 E2
    exact ⟨p, H, rfl⟩
  · simpa using TL

-- Lean: every internal or external function of a linked RTL program is a function of one of the
-- linked programs (`link_prog_inv`, and `link_fundef` returns one of its arguments).
private theorem link_prog_gfun {p1 p2 p : RTL.program} (L : link p1 p2 = some p)
    {id : ident} {fd : RTL.fundef} (H : (id, Gfun fd) ∈ p.prog_defs) :
    Maps.PTree.get id (prog_defmap p1) = some (Gfun fd) ∨
    Maps.PTree.get id (prog_defmap p2) = some (Gfun fd) := by
  obtain ⟨_, _, E⟩ := link_prog_inv p1 p2 p L
  subst E
  have G := Maps.PTree.elements_complete _ _ _ H
  rw [Maps.PTree.gcombine _ rfl] at G
  cases G1 : Maps.PTree.get id (prog_defmap p1) with
  | none => rw [G1] at G; simp only [link_prog_merge] at G; exact Or.inr G
  | some gd1 =>
    cases G2 : Maps.PTree.get id (prog_defmap p2) with
    | none => rw [G1, G2] at G; simp only [link_prog_merge] at G; exact Or.inl G
    | some gd2 =>
      rw [G1, G2] at G
      simp only [link_prog_merge] at G
      cases gd1 with
      | Gvar _ => cases gd2 <;> simp [link, link_def] at G <;> split at G <;> cases G
      | Gfun f1 =>
        cases gd2 with
        | Gvar _ => simp [link, link_def] at G
        | Gfun f2 =>
          simp only [link, link_def] at G
          split at G
          · rename_i f E
            cases G
            simp only [link_fundef] at E
            cases f1 <;> cases f2 <;> simp only at E <;> (try split at E) <;> cases E <;> simp
          · cases G

-- Lean: the positivity of RTL programs (P3 premise of `CSEproof.transf_program_correct`) is
-- preserved by linking.
private theorem link_ProgramPositive {p1 p2 p : RTL.program} (L : link p1 p2 = some p)
    (H1 : CSE.ProgramPositive p1) (H2 : CSE.ProgramPositive p2) : CSE.ProgramPositive p := by
  intro b fd F
  obtain ⟨id, IN⟩ := Globalenvs.Genv.find_funct_ptr_inversion p b fd F
  rcases link_prog_gfun L IN with G | G
  · obtain ⟨b', _, D⟩ := (Globalenvs.Genv.find_def_symbol p1 id _).1 G
    exact H1 b' fd ((Globalenvs.Genv.find_funct_ptr_iff _ _ _).2 D)
  · obtain ⟨b', _, D⟩ := (Globalenvs.Genv.find_def_symbol p2 id _).1 G
    exact H2 b' fd ((Globalenvs.Genv.find_funct_ptr_iff _ _ _).2 D)

/-- Lean: the relation of the CSE pass, `CSEproof.match_prog`, with the positivity of its input
(P3 premise of `CSEproof.transf_program_correct`, Rocq's `positive` registers). -/
def match_prog_CSE (p tp : RTL.program) : Prop :=
  CSEproof.match_prog p tp ∧ CSE.ProgramPositive p

-- Lean: it commutes with linking, as `CSEproof.match_prog` (`link_ProgramPositive`).
instance TransfCSEPositiveLink : TransfLink match_prog_CSE := by
  refine ⟨?_⟩
  intro p1 p2 tp1 tp2 p L M1 M2
  obtain ⟨tp, LT, M⟩ := transf_link (transf := CSEproof.match_prog) p1 p2 tp1 tp2 p L M1.1 M2.1
  exact ⟨tp, LT, M, link_ProgramPositive L M1.2 M2.2⟩

/-! This is the list of compilation passes of CompCert in relational style.
  Each pass is characterized by a `match_prog` relation between its
  input code and its output code.  The `mkpass` and `:::` combinators,
  defined in module `Linking`, ensure that the passes are composable
  (the output language of a pass is the input language of the next pass)
  and that they commute with linking (property `TransfLink`, inferred
  by the type class mechanism of Coq). -/

-- Rocq: Local Open Scope linking_scope.
open scoped CompCert.Linking

-- Lean: Rocq's `mkpass R` finds the source and target languages by canonical structures and the
-- `TransfLink R` instance by type classes; Lean has no canonical structures, so this notation
-- builds the languages with `Language_gen` from the `Linker` instances of the program types
-- (`mkpass_gen`).
private abbrev mkpass_gen {A B : Type} [LA : Linker A] [LB : Linker B] (R : A → B → Prop)
    [TL : TransfLink R] : Pass (Language_gen A LA) (Language_gen B LB) :=
  Pass.mkpass R TL

local macro "mkpass " R:term:max : term => `(mkpass_gen $R)

-- Lean: the flags and the extraction parameters are the fields of the oracles `O` (Rocq's
-- `Compopts.optim_tailcalls`, ..., `Selection.compile_switch`, `Selection.if_conversion_heuristic`,
-- `RTLgen.more_likely`, ..., `Allocation.regalloc`, `Linearize.enumerate_aux`); the CSE
-- relation adds the positivity of its input (P3, `match_prog_CSE`).
def CompCert's_passes (O : Oracles) :=
      mkpass SimplExprproof.match_prog
  ::: mkpass SimplLocalsproof.match_prog
  ::: mkpass Cshmgenproof.match_prog
  ::: mkpass Cminorgenproof.match_prog
  ::: mkpass (Selectionproof.match_prog O.compile_switch O.if_conversion_heuristic)
  ::: mkpass (RTLgenproof.match_prog O.more_likely)
  ::: mkpass (match_if O.optim_tailcalls Tailcallproof.match_prog)
  ::: mkpass (Inliningproof.match_prog O.inlining_analysis)
  ::: mkpass Renumberproof.match_prog
  ::: mkpass (match_if O.optim_constprop Constpropproof.match_prog)
  ::: mkpass (match_if O.optim_constprop Renumberproof.match_prog)
  ::: mkpass (match_if O.optim_CSE match_prog_CSE)
  ::: mkpass (match_if O.optim_redundancy Deadcodeproof.match_prog)
  ::: mkpass Unusedglobproof.match_prog
  ::: mkpass (Allocproof.match_prog O.regalloc)
  ::: mkpass Tunnelingproof.match_prog
  ::: mkpass (Linearizeproof.match_prog O.enumerate_aux)
  ::: mkpass CleanupLabelsproof.match_prog
  ::: mkpass (match_if O.debug Debugvarproof.match_prog)
  ::: mkpass Stackingproof.match_prog
  ::: mkpass Asmgenproof.match_prog
  ::: pass_nil _

/-- Composing the `match_prog` relations above, we obtain the relation
  between CompCert C sources and Asm code that characterize CompCert's
  compilation. -/
def match_prog (O : Oracles) : Csyntax.program → Asm.program → Prop :=
  pass_match (compose_passes (CompCert's_passes O))

-- Lean: `match_prog` unfolded: one existential per pass, the last pass followed by `pass_nil`'s
-- equality (used by the proofs below, where Rocq writes `unfold match_prog, pass_match; simpl`).
theorem match_prog_unfold (O : Oracles) (p : Csyntax.program) (tp : Asm.program) :
    match_prog O p tp ↔
  ∃ p1, SimplExprproof.match_prog p p1 ∧
  ∃ p2, SimplLocalsproof.match_prog p1 p2 ∧
  ∃ p3, Cshmgenproof.match_prog p2 p3 ∧
  ∃ p4, Cminorgenproof.match_prog p3 p4 ∧
  ∃ p5, Selectionproof.match_prog O.compile_switch O.if_conversion_heuristic p4 p5 ∧
  ∃ p6, RTLgenproof.match_prog O.more_likely p5 p6 ∧
  ∃ p7, match_if O.optim_tailcalls Tailcallproof.match_prog p6 p7 ∧
  ∃ p8, Inliningproof.match_prog O.inlining_analysis p7 p8 ∧
  ∃ p9, Renumberproof.match_prog p8 p9 ∧
  ∃ p10, match_if O.optim_constprop Constpropproof.match_prog p9 p10 ∧
  ∃ p11, match_if O.optim_constprop Renumberproof.match_prog p10 p11 ∧
  ∃ p12, match_if O.optim_CSE match_prog_CSE p11 p12 ∧
  ∃ p13, match_if O.optim_redundancy Deadcodeproof.match_prog p12 p13 ∧
  ∃ p14, Unusedglobproof.match_prog p13 p14 ∧
  ∃ p15, Allocproof.match_prog O.regalloc p14 p15 ∧
  ∃ p16, Tunnelingproof.match_prog p15 p16 ∧
  ∃ p17, Linearizeproof.match_prog O.enumerate_aux p16 p17 ∧
  ∃ p18, CleanupLabelsproof.match_prog p17 p18 ∧
  ∃ p19, match_if O.debug Debugvarproof.match_prog p18 p19 ∧
  ∃ p20, Stackingproof.match_prog p19 p20 ∧
  ∃ p21, Asmgenproof.match_prog p20 p21 ∧
  p21 = tp := Iff.rfl

-- Lean: evaluation of the composition operators (`simp` lemmas of the proofs below).
private theorem ok_partial {A B : Type} (a : A) (f : A → res B) : (OK a @@@ f) = f a := rfl

private theorem ok_total {A B : Type} (a : A) (f : A → B) : (OK a @@ f) = OK (f a) := rfl

private theorem error_partial {A B : Type} (m : errmsg) (f : A → res B) :
    (Error m @@@ f) = Error m := rfl

private theorem error_total {A B : Type} (m : errmsg) (f : A → B) :
    (Error m @@ f) = Error m := rfl

-- Lean: one step of Rocq's `destruct (pass p) as [p'|e] eqn:P; simpl in T; try discriminate`.
local macro "destruct_pass " e:term " as " x:ident ", " h:ident " in " T:ident : tactic =>
  `(tactic| (rcases $h:ident : $e with $x:ident | _
             rotate_left
             · simp only [$h:ident, error_partial, error_total] at $T:ident; cases $T:ident
             simp only [$h:ident, ok_partial, ok_total, print_identity, transf_clight_program,
               transf_cminor_program, transf_rtl_program, time] at $T:ident))

/-- The `transf_c_program` function, when successful, produces
  assembly code that is in the `match_prog` relation with the source C program. -/
-- Lean: `hfirst` is the positivity premise of `SimplExprproof.transf_program_match` (P3).
theorem transf_c_program_match (O : Oracles) (hfirst : 0 < O.first_unused_ident ()) :
    ∀ p tp,
    transf_c_program O p = OK tp →
    match_prog O p tp := by
  intro p tp T
  simp only [transf_c_program, time, ok_partial] at T
  destruct_pass SimplExpr.transl_program O.first_unused_ident p as p1, P1 in T
  destruct_pass SimplLocals.transf_program p1 as p2, P2 in T
  destruct_pass Cshmgen.transl_program p2 as p3, P3 in T
  destruct_pass Cminorgen.transl_program p3 as p4, P4 in T
  destruct_pass Selection.sel_program O.compile_switch O.if_conversion_heuristic p4 as p5, P5 in T
  destruct_pass RTLgen.transl_program O.more_likely p5 as p6, P6 in T
  generalize hp7 : total_if O.optim_tailcalls Tailcall.transf_program p6 = p7 at T
  destruct_pass Inlining.transf_program O.inlining_analysis p7 as p8, P8 in T
  generalize hp10 : total_if O.optim_constprop Constprop.transf_program (Renumber.transf_program p8)
    = p10 at T
  generalize hp11 : total_if O.optim_constprop Renumber.transf_program p10 = p11 at T
  destruct_pass partial_if O.optim_CSE CSE.transf_program p11 as p12, P12 in T
  destruct_pass partial_if O.optim_redundancy Deadcode.transf_program p12 as p13, P13 in T
  destruct_pass Unusedglob.transform_program p13 as p14, P14 in T
  destruct_pass Allocation.transf_program O.regalloc p14 as p15, P15 in T
  destruct_pass Linearize.transf_program O.enumerate_aux (Tunneling.tunnel_program p15)
    as p17, P17 in T
  destruct_pass partial_if O.debug Debugvar.transf_program (CleanupLabels.transf_program p17)
    as p19, P19 in T
  destruct_pass Stacking.transf_program p19 as p20, P20 in T
  -- Lean: `Inlining.transf_program ia p` is `transfProgramWith (ia p) p` (by definition).
  have P8' : Inlining.transfProgramWith (O.inlining_analysis p7) p7 = OK p8 := P8
  -- Lean: the positivity of the input of CSE (P3), from RTLgen on.
  have hp6 := RTLgen.translProgramPositive P6
  have hp7' : CSE.ProgramPositive p7 := by
    subst hp7; unfold total_if; split
    · exact RTLProgramPositive.tailcallProgramPositive _ hp6
    · exact hp6
  have hp8 := RTLProgramPositive.inliningProgramPositive P8' hp7'
  have hp9 := RTLProgramPositive.renumberProgramPositive p8 hp8
  have hp10' : CSE.ProgramPositive p10 := by
    subst hp10; unfold total_if; split
    · exact RTLProgramPositive.constpropProgramPositive _ hp9
    · exact hp9
  have hp11' : CSE.ProgramPositive p11 := by
    subst hp11; unfold total_if; split
    · exact RTLProgramPositive.renumberProgramPositive _ hp10'
    · exact hp10'
  refine (match_prog_unfold O p tp).2 ?_
  refine ⟨p1, SimplExprproof.transf_program_match _ p p1 hfirst P1, ?_⟩
  refine ⟨p2, SimplLocalsproof.match_transf_program p1 p2 P2, ?_⟩
  refine ⟨p3, Cshmgenproof.transf_program_match p2 p3 P3, ?_⟩
  refine ⟨p4, Cminorgenproof.transf_program_match p3 p4 P4, ?_⟩
  refine ⟨p5, Selectionproof.transf_program_match _ _ _ _ P5, ?_⟩
  refine ⟨p6, RTLgenproof.transf_program_match _ _ _ P6, ?_⟩
  refine ⟨p7, hp7 ▸ total_if_match _ _ _ _ Tailcallproof.transf_program_match, ?_⟩
  refine ⟨p8, Inliningproof.transf_program_match _ p7 p8 P8, ?_⟩
  refine ⟨_, Renumberproof.transf_program_match p8, ?_⟩
  refine ⟨p10, hp10 ▸ total_if_match _ _ _ _ Constpropproof.transf_program_match, ?_⟩
  refine ⟨p11, hp11 ▸ total_if_match _ _ _ _ Renumberproof.transf_program_match, ?_⟩
  refine ⟨p12, ?_, ?_⟩
  · unfold match_if; unfold partial_if at P12; split
    · rename_i h; simp only [h, ↓reduceIte] at P12
      exact ⟨CSEproof.transf_program_match _ _ P12, hp11'⟩
    · rename_i h; simp only [h, Bool.false_eq_true, ↓reduceIte] at P12; cases P12; rfl
  refine ⟨p13, partial_if_match _ _ _ _ _ Deadcodeproof.transf_program_match P13, ?_⟩
  refine ⟨p14, Unusedglobproof.transf_program_match p13 p14 P14, ?_⟩
  refine ⟨p15, Allocproof.transf_program_match _ _ _ P15, ?_⟩
  refine ⟨_, Tunnelingproof.transf_program_match p15, ?_⟩
  refine ⟨p17, Linearizeproof.transf_program_match _ _ _ P17, ?_⟩
  refine ⟨_, CleanupLabelsproof.transf_program_match p17, ?_⟩
  refine ⟨p19, partial_if_match _ _ _ _ _ Debugvarproof.transf_program_match P19, ?_⟩
  refine ⟨p20, Stackingproof.transf_program_match p19 p20 P20, ?_⟩
  exact ⟨tp, Asmgenproof.transf_program_match _ _ T, rfl⟩

/-! # Semantic preservation -/

/-! We now prove that the whole CompCert compiler (as characterized by the
  `match_prog` relation) preserves semantics by constructing
  the following simulations:
- Forward simulations from `Cstrategy` to `Asm`
  (composition of the forward simulations for each pass).
- Backward simulations for the same languages
  (derived from the forward simulation, using receptiveness of the source
  language and determinacy of `Asm`).
- Backward simulation from `Csem` to `Asm`
  (composition of two backward simulations).
-/

theorem forward_simulation_identity :
    ∀ sem, forward_simulation sem sem := by
  intro sem
  apply forward_simulation_step sem sem (fun _ => rfl) (fun s1 s2 => s2 = s1)
  · intro s1 h; exact ⟨s1, h, rfl⟩
  · intro s1 s2 r h hf; subst h; exact hf
  · intro s1 t s1' hs s2 h; subst h; exact ⟨s1', hs, rfl⟩

theorem match_if_simulation :
    ∀ {A : Type} (sem : A → semantics) (flag : Unit → Bool) (transf : A → A → Prop)
      (prog tprog : A),
    match_if flag transf prog tprog →
    (∀ p tp, transf p tp → forward_simulation (sem p) (sem tp)) →
    forward_simulation (sem prog) (sem tprog) := by
  intro A sem flag transf prog tprog H H0
  unfold match_if at H
  split at H
  · exact H0 _ _ H
  · subst H; exact forward_simulation_identity _

section PRESERVATION

-- Lean: the oracles and the port's external-call specification `S` with its hypotheses (Rocq: the
-- `Parameter external_functions_sem` and the axioms of Events.v), declared after Rocq's (none)
-- (CONVENTIONS P9); `hfirst` is the positivity premise of SimplExpr (P3).
variable (O : Oracles) (S : ExtSpec) (hS : S.Properties) (hSingle : S.SingleEvents)
  (hRD : S.ReceptiveDeterminate) (hfirst : 0 < O.first_unused_ident ())

include hS hSingle hRD in
theorem cstrategy_semantic_preservation :
    ∀ p tp,
    match_prog O p tp →
    forward_simulation (Cstrategy.semantics S p) (Asm.semantics S tp)
    ∧ backward_simulation (atomic (Cstrategy.semantics S p)) (Asm.semantics S tp) := by
  intro p tp M
  rw [match_prog_unfold] at M
  obtain ⟨p1, M1, p2, M2, p3, M3, p4, M4, p5, M5, p6, M6, p7, M7, p8, M8, p9, M9, p10, M10,
    p11, M11, p12, M12, p13, M13, p14, M14, p15, M15, p16, M16, p17, M17, p18, M18, p19, M19,
    p20, M20, p21, M21, rfl⟩ := M
  -- Lean: the node positivity of the inputs of Constprop, CSE and Deadcode (P3 premise of
  -- `ValueAnalysis.sound_step_base`): Renumber's outputs are node-positive, CSE preserves it.
  have POS9 := RTLProgramPositive.renumberNodesPositive M9
  have POS11 : ValueAnalysis.genv_nodes_positive (Globalenvs.Genv.globalenv p11) := by
    have M10' := M10
    have M11' := M11
    unfold match_if at M10' M11'
    split at M11'
    · exact RTLProgramPositive.renumberNodesPositive M11'
    · rename_i h
      rw [if_neg h] at M10'
      rw [← M11', ← M10']
      exact POS9
  have POS12 : ValueAnalysis.genv_nodes_positive (Globalenvs.Genv.globalenv p12) := by
    have M12' := M12
    unfold match_if at M12'
    split at M12'
    · exact RTLProgramPositive.cseNodesPositive_of_match M12'.1 POS11
    · rw [← M12']
      exact POS11
  have F : forward_simulation (Cstrategy.semantics S p) (Asm.semantics S p21) := by
    refine compose_forward_simulations _ (Clight.semantics1 S p1) _ ?_ ?_
    · exact SimplExprproof.transl_program_correct M1 S
    refine compose_forward_simulations _ (Clight.semantics2 S p2) _ ?_ ?_
    · exact SimplLocalsproof.transf_program_correct M2 S hS
    refine compose_forward_simulations _ (Csharpminor.semantics S p3) _ ?_ ?_
    · exact Cshmgenproof.transl_program_correct M3 hS
    refine compose_forward_simulations _ (Cminor.semantics S p4) _ ?_ ?_
    · exact Cminorgenproof.transl_program_correct M4 S hS
    refine compose_forward_simulations _ (CminorSel.semantics S p5) _ ?_ ?_
    · exact Selectionproof.transf_program_correct M5 S hS
    refine compose_forward_simulations _ (RTL.semantics S p6) _ ?_ ?_
    · exact RTLgenproof.transf_program_correct M6 S hS
    refine compose_forward_simulations _ (RTL.semantics S p7) _ ?_ ?_
    · exact match_if_simulation (fun p => RTL.semantics S p) _ _ _ _ M7
        (fun p tp h => Tailcallproof.transf_program_correct h S hS)
    refine compose_forward_simulations _ (RTL.semantics S p8) _ ?_ ?_
    · exact Inliningproof.transf_program_correct M8 S hS
    refine compose_forward_simulations _ (RTL.semantics S p9) _ ?_ ?_
    · exact Renumberproof.transf_program_correct M9 S
    refine compose_forward_simulations _ (RTL.semantics S p10) _ ?_ ?_
    · have M10' := M10
      unfold match_if at M10'
      split at M10'
      · exact Constpropproof.transf_program_correct M10' S hS POS9
      · subst M10'
        exact forward_simulation_identity _
    refine compose_forward_simulations _ (RTL.semantics S p11) _ ?_ ?_
    · exact match_if_simulation (fun p => RTL.semantics S p) _ _ _ _ M11
        (fun p tp h => Renumberproof.transf_program_correct h S)
    refine compose_forward_simulations _ (RTL.semantics S p12) _ ?_ ?_
    · have M12' := M12
      unfold match_if at M12'
      split at M12'
      · exact CSEproof.transf_program_correct M12'.1 S hS M12'.2 POS11
      · subst M12'
        exact forward_simulation_identity _
    refine compose_forward_simulations _ (RTL.semantics S p13) _ ?_ ?_
    · have M13' := M13
      unfold match_if at M13'
      split at M13'
      · exact Deadcodeproof.transf_program_correct M13' S hS POS12
      · subst M13'
        exact forward_simulation_identity _
    refine compose_forward_simulations _ (RTL.semantics S p14) _ ?_ ?_
    · exact Unusedglobproof.transf_program_correct S hS p13 p14 M14
    refine compose_forward_simulations _ (LTL.semantics S p15) _ ?_ ?_
    · exact Allocproof.transf_program_correct M15 S hS
    refine compose_forward_simulations _ (LTL.semantics S p16) _ ?_ ?_
    · exact Tunnelingproof.transf_program_correct M16 S hS
    refine compose_forward_simulations _ (Linear.semantics S p17) _ ?_ ?_
    · exact Linearizeproof.transf_program_correct M17 S hS
    refine compose_forward_simulations _ (Linear.semantics S p18) _ ?_ ?_
    · exact CleanupLabelsproof.transf_program_correct M18 S
    refine compose_forward_simulations _ (Linear.semantics S p19) _ ?_ ?_
    · exact match_if_simulation (fun p => Linear.semantics S p) _ _ _ _ M19
        (fun p tp h => Debugvarproof.transf_program_correct h S)
    refine compose_forward_simulations _
      (Mach.semantics S Asmgenproof0.return_address_offset p20) _ ?_ ?_
    · exact Stackingproof.transf_program_correct Asmgenproof0.return_address_offset
        (fun _ _ _ _ htail => Asmgenproof.return_address_exists _ _ _ _ htail) S hS M20
    · exact Asmgenproof.transf_program_correct M21 hS
  refine ⟨F, ?_⟩
  apply forward_to_backward_simulation
  · apply factor_forward_simulation
    · exact F
    · exact sd_traces (Asm.semantics_determinate S hRD hSingle p21)
  · apply atomic_receptive
    exact Cstrategy.semantics_strongly_receptive S hRD hSingle p
  · exact Asm.semantics_determinate S hRD hSingle p21

include hS hSingle hRD in
theorem c_semantic_preservation :
    ∀ p tp,
    match_prog O p tp →
    backward_simulation (Csem.semantics S p) (Asm.semantics S tp) := by
  intro p tp H
  apply compose_backward_simulation _ (atomic (Cstrategy.semantics S p))
  · exact sd_traces (Asm.semantics_determinate S hRD hSingle tp)
  · apply factor_backward_simulation
    · exact Cstrategy.strategy_simulation S p
    · exact Csem.semantics_single_events S hSingle p
    · exact ssr_well_behaved (Cstrategy.semantics_strongly_receptive S hRD hSingle p)
  · exact (cstrategy_semantic_preservation O S hS hSingle hRD _ _ H).2

/-! # Correctness of the CompCert compiler -/

/-! Combining the results above, we obtain semantic preservation for two
  usage scenarios of CompCert: compilation of a single monolithic program,
  and separate compilation of multiple source files followed by linking.

  In the monolithic case, we have a whole C program `p` that is
  compiled in one run of CompCert to a whole Asm program `tp`.
  Then, `tp` preserves the semantics of `p`, in the sense that there
  exists a backward simulation of the dynamic semantics of `p`
  by the dynamic semantics of `tp`. -/

include hS hSingle hRD hfirst in
theorem transf_c_program_correct :
    ∀ p tp,
    transf_c_program O p = OK tp →
    backward_simulation (Csem.semantics S p) (Asm.semantics S tp) := by
  intro p tp H
  exact c_semantic_preservation O S hS hSingle hRD _ _ (transf_c_program_match O hfirst _ _ H)

/-! Here is the separate compilation case.  Consider a nonempty list `c_units`
  of C source files (compilation units), `C1 ,,, Cn`.  Assume that every
  C compilation unit `Ci` is successfully compiled by CompCert, obtaining
  an Asm compilation unit `Ai`.  Let `asm_unit` be the nonempty list
  `A1 ... An`.  Further assume that the C units `C1 ... Cn` can be linked
  together to produce a whole C program `c_program`.  Then, the generated
  Asm units can be linked together, producing a whole Asm program
  `asm_program`.  Moreover, `asm_program` preserves the semantics of
  `c_program`, in the sense that there exists a backward simulation of
  the dynamic semantics of `asm_program` by the dynamic semantics of `c_program`.
-/

include hS hSingle hRD hfirst in
theorem separate_transf_c_program_correct :
    ∀ c_units asm_units c_program,
    nlist_forall2 (fun cu tcu => transf_c_program O cu = OK tcu) c_units asm_units →
    link_list c_units = some c_program →
    ∃ asm_program,
        link_list asm_units = some asm_program
     ∧ backward_simulation (Csem.semantics S c_program) (Asm.semantics S asm_program) := by
  intro c_units asm_units c_program H H0
  have H1 : nlist_forall2 (match_prog O) c_units asm_units :=
    nlist_forall2_imply _ _ _ H _ (fun _ _ _ _ h => transf_c_program_match O hfirst _ _ h)
  have H2 : ∃ asm_program, link_list asm_units = some asm_program ∧
      match_prog O c_program asm_program :=
    link_list_compose_passes _ _ (CompCert's_passes O) c_units asm_units H1 c_program H0
  obtain ⟨asm_program, P, Q⟩ := H2
  exact ⟨asm_program, P, c_semantic_preservation O S hS hSingle hRD _ _ Q⟩

end PRESERVATION

/-! Lean: oracles whose register allocator also receives the RTL program it allocates
(ADAPTATIONS.md DR3). The certificate consumer of `lean/exec/X86Certificate` is such an oracle: it
locates each function in that program to find its identifier in the allocation certificate. This
section is Lean-only: `OraclesP`, the pipeline `transf_c_programP` (Rocq's `transf_c_program` text,
the allocation pass called with the oracle applied to its input program) and the corollaries
`transf_c_program_matchP`, `transf_c_program_correctP` of Rocq's theorems, which hold for every
such oracle: within one compilation, `regalloc` is applied to a single program `q`, so the
pipeline computes what `transf_c_program` computes for the oracles `O.toOracles q`. -/

section ORACLES_P

structure OraclesP where
  optim_tailcalls : Unit → Bool
  optim_constprop : Unit → Bool
  optim_CSE : Unit → Bool
  optim_redundancy : Unit → Bool
  debug : Unit → Bool
  first_unused_ident : Unit → ident
  compile_switch : Int → Nat → Switch.table → Switch.comptree
  if_conversion_heuristic :
    ident → Cminor.expr → Cminor.expr → Cminor.expr → AST.typ → CminorSel.stmt → Bool
  more_likely : CminorSel.condexpr → CminorSel.stmt → CminorSel.stmt → Bool
  inlining_analysis : RTL.program → Inlining.inlining_info
  regalloc : RTL.program → RTL.function → res LTL.function
  enumerate_aux : LTL.function → Maps.PMap.t Bool → List LTL.node

/-- The oracles of `Oracles` obtained by fixing the program given to the register allocator. -/
def OraclesP.toOracles (O : OraclesP) (q : RTL.program) : Oracles where
  optim_tailcalls := O.optim_tailcalls
  optim_constprop := O.optim_constprop
  optim_CSE := O.optim_CSE
  optim_redundancy := O.optim_redundancy
  debug := O.debug
  first_unused_ident := O.first_unused_ident
  compile_switch := O.compile_switch
  if_conversion_heuristic := O.if_conversion_heuristic
  more_likely := O.more_likely
  inlining_analysis := O.inlining_analysis
  regalloc := O.regalloc q
  enumerate_aux := O.enumerate_aux

variable (O : OraclesP)

def transf_rtl_programP (f : RTL.program) : res Asm.program :=
   OK f
   @@ print (print_RTL 0)
   @@ total_if O.optim_tailcalls (time "Tail calls" Tailcall.transf_program)
   @@ print (print_RTL 1)
  @@@ time "Inlining" (Inlining.transf_program O.inlining_analysis)
   @@ print (print_RTL 2)
   @@ time "Renumbering" Renumber.transf_program
   @@ print (print_RTL 3)
   @@ total_if O.optim_constprop (time "Constant propagation" Constprop.transf_program)
   @@ print (print_RTL 4)
   @@ total_if O.optim_constprop (time "Renumbering" Renumber.transf_program)
   @@ print (print_RTL 5)
  @@@ partial_if O.optim_CSE (time "CSE" CSE.transf_program)
   @@ print (print_RTL 6)
  @@@ partial_if O.optim_redundancy (time "Redundancy elimination" Deadcode.transf_program)
   @@ print (print_RTL 7)
  @@@ time "Unused globals" Unusedglob.transform_program
   @@ print (print_RTL 8)
  @@@ time "Register allocation" (fun p => Allocation.transf_program (O.regalloc p) p)
   @@ print print_LTL
   @@ time "Branch tunneling" Tunneling.tunnel_program
  @@@ time "CFG linearization" (Linearize.transf_program O.enumerate_aux)
   @@ time "Label cleanup" CleanupLabels.transf_program
  @@@ partial_if O.debug (time "Debugging info for local variables" Debugvar.transf_program)
  @@@ time "Mach generation" Stacking.transf_program
   @@ print print_Mach
  @@@ time "Asm generation" Asmgen.transf_program

def transf_cminor_programP (p : Cminor.program) : res Asm.program :=
   OK p
   @@ print print_Cminor
  @@@ time "Instruction selection" (Selection.sel_program O.compile_switch O.if_conversion_heuristic)
  @@@ time "RTL generation" (RTLgen.transl_program O.more_likely)
  @@@ transf_rtl_programP O

def transf_clight_programP (p : Clight.program) : res Asm.program :=
  OK p
   @@ print print_Clight
  @@@ time "Simplification of locals" SimplLocals.transf_program
  @@@ time "C#minor generation" Cshmgen.transl_program
  @@@ time "Cminor generation" Cminorgen.transl_program
  @@@ transf_cminor_programP O

def transf_c_programP (p : Csyntax.program) : res Asm.program :=
  OK p
  @@@ time "Clight generation" (SimplExpr.transl_program O.first_unused_ident)
  @@@ transf_clight_programP O

-- Lean: one step of `destruct_pass` for the pipeline `transf_c_programP`.
local macro "destruct_passP " e:term " as " x:ident ", " h:ident " in " T:ident : tactic =>
  `(tactic| (rcases $h:ident : $e with $x:ident | _
             rotate_left
             · simp only [$h:ident, error_partial, error_total] at $T:ident; cases $T:ident
             simp only [$h:ident, ok_partial, ok_total, print_identity, transf_clight_programP,
               transf_cminor_programP, transf_rtl_programP, time] at $T:ident))

/-- The pipeline `transf_c_programP` computes what `transf_c_program` computes for the oracles
`O.toOracles q`, where `q` is the input program of the register allocation. -/
theorem transf_c_programP_eq :
    ∀ p tp, transf_c_programP O p = OK tp →
    ∃ q, transf_c_program (O.toOracles q) p = OK tp := by
  intro p tp T
  simp only [transf_c_programP, time, ok_partial] at T
  destruct_passP SimplExpr.transl_program O.first_unused_ident p as p1, P1 in T
  destruct_passP SimplLocals.transf_program p1 as p2, P2 in T
  destruct_passP Cshmgen.transl_program p2 as p3, P3 in T
  destruct_passP Cminorgen.transl_program p3 as p4, P4 in T
  destruct_passP Selection.sel_program O.compile_switch O.if_conversion_heuristic p4
    as p5, P5 in T
  destruct_passP RTLgen.transl_program O.more_likely p5 as p6, P6 in T
  destruct_passP Inlining.transf_program O.inlining_analysis
    (total_if O.optim_tailcalls Tailcall.transf_program p6) as p8, P8 in T
  destruct_passP partial_if O.optim_CSE CSE.transf_program
    (total_if O.optim_constprop Renumber.transf_program
      (total_if O.optim_constprop Constprop.transf_program (Renumber.transf_program p8)))
    as p12, P12 in T
  destruct_passP partial_if O.optim_redundancy Deadcode.transf_program p12 as p13, P13 in T
  destruct_passP Unusedglob.transform_program p13 as p14, P14 in T
  refine ⟨p14, ?_⟩
  simp only [transf_c_program, transf_clight_program, transf_cminor_program, transf_rtl_program,
    time, ok_partial, ok_total, print_identity, OraclesP.toOracles, P1, P2, P3, P4, P5, P6, P8,
    P12, P13, P14]
  exact T

/-- `transf_c_program_match` for the oracles `OraclesP`. -/
theorem transf_c_program_matchP (hfirst : 0 < O.first_unused_ident ()) :
    ∀ p tp, transf_c_programP O p = OK tp →
    ∃ q, match_prog (O.toOracles q) p tp := by
  intro p tp T
  obtain ⟨q, E⟩ := transf_c_programP_eq O p tp T
  exact ⟨q, transf_c_program_match (O.toOracles q) hfirst p tp E⟩

/-- `transf_c_program_correct` for the oracles `OraclesP` (whose register allocator also receives
the RTL program it allocates, as the certificate consumer of `lean/exec/X86Certificate` needs). -/
theorem transf_c_program_correctP (S : ExtSpec) (hS : S.Properties) (hSingle : S.SingleEvents)
    (hRD : S.ReceptiveDeterminate) (hfirst : 0 < O.first_unused_ident ()) :
    ∀ p tp,
    transf_c_programP O p = OK tp →
    backward_simulation (Csem.semantics S p) (Asm.semantics S tp) := by
  intro p tp T
  obtain ⟨q, E⟩ := transf_c_programP_eq O p tp T
  exact transf_c_program_correct (O.toOracles q) S hS hSingle hRD hfirst p tp E

end ORACLES_P

end CompCert.Compiler

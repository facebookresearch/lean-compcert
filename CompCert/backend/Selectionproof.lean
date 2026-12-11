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
import CompCert.common.AST
import CompCert.common.Linking
import CompCert.common.Errors
import CompCert.lib.Integers
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.common.Builtins
import CompCert.common.Events
import CompCert.common.Globalenvs
import CompCert.common.Smallstep
import CompCert.common.Switch
import CompCert.backend.Cminor
import CompCert.x86.Op
import CompCert.backend.CminorSel
import CompCert.backend.Cminortyping
import CompCert.x86.SelectOp
import CompCert.backend.SelectDiv
import CompCert.backend.SplitLong
import CompCert.x86.SelectLong
import CompCert.backend.Selection
import CompCert.x86.SelectOpproof
import CompCert.backend.SelectDivproof
import CompCert.backend.SplitLongproof
import CompCert.x86.SelectLongproof
import CompCert.lean.support.ExtSpecProps
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 backend/Selectionproof.v; differences: see docs/mirror/ADAPTATIONS.md

/-! Correctness of instruction selection -/

namespace CompCert.Selectionproof

-- Rocq: From Coq Require Import FunInd.
-- Rocq: Require Import Coqlib Maps.
-- Rocq: Require Import AST Linking Errors Integers.
-- Rocq: Require Import Values Memory Builtins Events Globalenvs Smallstep.
-- Rocq: Require Import Switch Cminor Op CminorSel Cminortyping.
-- Rocq: Require Import SelectOp SelectDiv SplitLong SelectLong Selection.
-- Rocq: Require Import SelectOpproof SelectDivproof SplitLongproof SelectLongproof.
-- Lean: Errors is not opened (its `bind` would replace Lean's `bind` in `simp` lists); Selection is
-- opened only for the names below (its `known_id` clashes with Cminortyping's).
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Linking CompCert.Integers CompCert.Values
  CompCert.Builtins CompCert.Events CompCert.Globalenvs CompCert.Smallstep CompCert.Switch
  CompCert.Cminor CompCert.Op CompCert.CminorSel CompCert.Cminortyping CompCert.SelectOp
  CompCert.SelectDiv CompCert.SplitLong CompCert.SelectLong CompCert.SelectOpproof
  CompCert.SelectDivproof CompCert.SplitLongproof CompCert.SelectLongproof
open CompCert.Selection (condexpr_of_expr condition_of_expr load store sel_unop sel_binop
  sel_select sel_expr sel_exprlist sel_select_expr expr_is_addrof_ident classify_call
  sel_builtin_arg sel_builtin_args sel_builtin_res sel_known_builtin sel_builtin_default sel_builtin
  sel_switch sel_switch_int sel_switch_long classify_stmt if_conversion_base if_conversion sel_stmt
  sel_function sel_fundef globdef_of_interest record_globdefs lookup_helper_aux lookup_helper
  get_helpers sel_program)

-- Rocq: Local Open Scope cminorsel_scope.
-- Rocq: Local Open Scope error_monad_scope.

/-! # Relational specification of instruction selection -/

-- Lean: Rocq's extraction `Parameter symbol_is_relocatable` is an explicit argument of the selection
-- functions (CONVENTIONS §4); `sel_program` instantiates it with the driver's policy for
-- the unit, `programSymbolIsRelocatable cunit` (ADAPTATIONS X9), and so does `match_fundef`.
-- Rocq's extraction `Parameter`s `compile_switch` and `if_conversion_heuristic` (Selection.v) are
-- explicit arguments of the selection functions (Selection.lean, CONVENTIONS §4), hence the two
-- section variables below, explicit parameters of `match_fundef`, `match_prog` and
-- `transf_program_match` (as RTLgenproof's `more_likely`); every theorem holds for all of them.
section MATCH_PROG

variable (compile_switch : Int → Nat → Switch.table → Switch.comptree)
variable (if_conversion_heuristic :
  ident → Cminor.expr → Cminor.expr → Cminor.expr → typ → CminorSel.stmt → Bool)

def match_fundef (cunit : Cminor.program) (f : Cminor.fundef) (tf : CminorSel.fundef) : Prop :=
  ∃ hf, helper_functions_declared cunit hf ∧
    sel_fundef compile_switch if_conversion_heuristic (Selection.programSymbolIsRelocatable cunit)
      (prog_defmap cunit) hf f = .OK tf

def match_prog (p : Cminor.program) (tp : CminorSel.program) :=
  match_program (match_fundef compile_switch if_conversion_heuristic) Eq p tp

-- Lean: `record_globdefs` folds over the elements of the tree; the invariant of Rocq's
-- `PTree_Properties.fold_rec` argument, over a list of entries of the tree.
private theorem record_globdefs_fold_sound (source : PTree.t Selection.globdef)
    (entries : List (ident × Selection.globdef)) (acc : PTree.t Selection.globdef)
    (hacc : ∀ id gd, acc.get id = some gd → source.get id = some gd)
    (hentries : ∀ id gd, (id, gd) ∈ entries → source.get id = some gd) :
    ∀ id gd,
      (entries.foldl (fun result entry =>
        if globdef_of_interest entry.2 then result.set entry.1 entry.2 else result) acc).get id =
          some gd →
      source.get id = some gd := by
  induction entries generalizing acc with
  | nil => simpa using hacc
  | cons entry entries ih =>
      rcases entry with ⟨key, value⟩
      simp only [List.foldl_cons]
      apply ih
      · intro id gd hget
        by_cases hinterest : globdef_of_interest value
        · simp only [hinterest, if_true] at hget
          by_cases heq : id = key
          · subst id
            rw [Maps.PTree.gss _ (PTree.get_pos hget)] at hget
            cases hget
            exact hentries key value (by simp)
          · rw [Maps.PTree.gso _ _ _ _ heq] at hget
            exact hacc id gd hget
        · simp only [hinterest] at hget
          exact hacc id gd hget
      · intro id gd hmem
        exact hentries id gd (by simp [hmem])

/-- Processing of helper functions -/
theorem record_globdefs_sound :
    ∀ dm id gd, ((record_globdefs dm) ! id) = some gd → (dm ! id) = some gd := by
  intro dm id gd h
  unfold record_globdefs PTree.fold at h
  apply record_globdefs_fold_sound dm dm.elements PTree.empty
  · intro key value hget
    simp [PTree.empty, PTree.get] at hget
  · intro key value hmem
    exact PTree.elements_complete dm key value hmem
  · exact h

-- Lean: the invariant of Rocq's `PTree_Properties.fold_rec` argument, over a list of entries.
private theorem lookup_helper_fold_sound (globals : PTree.t Selection.globdef) (name : String)
    (sig : signature) (entries : List (ident × Selection.globdef)) (initial : Option ident)
    (hinitial : ∀ id, initial = some id →
      globals.get id = some (.Gfun (.External (.EF_runtime name sig))))
    (hentries : ∀ id gd, (id, gd) ∈ entries → globals.get id = some gd) :
    ∀ id, entries.foldl (fun result entry =>
      lookup_helper_aux name sig result entry.1 entry.2) initial = some id →
      globals.get id = some (.Gfun (.External (.EF_runtime name sig))) := by
  induction entries generalizing initial with
  | nil => simpa using hinitial
  | cons entry entries ih =>
      rcases entry with ⟨key, value⟩
      simp only [List.foldl_cons]
      apply ih
      · intro id hresult
        cases value with
        | Gvar gv => exact hinitial id (by simpa [lookup_helper_aux] using hresult)
        | Gfun fd =>
            cases fd with
            | Internal fn => exact hinitial id (by simpa [lookup_helper_aux] using hresult)
            | External ef =>
                cases ef <;> try { exact hinitial id (by simpa [lookup_helper_aux] using hresult) }
                case EF_runtime name' sig' =>
                  by_cases hn : name = name'
                  · by_cases hs : sig = sig'
                    · simp [lookup_helper_aux, hn, hs] at hresult
                      subst id
                      subst name'
                      subst sig'
                      exact hentries key _ (by simp)
                    · exact hinitial id (by simpa [lookup_helper_aux, hn, hs] using hresult)
                  · exact hinitial id (by simpa [lookup_helper_aux, hn] using hresult)
      · intro id gd hmem
        exact hentries id gd (by simp [hmem])

theorem lookup_helper_correct_1 :
    ∀ globs name sg id,
    lookup_helper globs name sg = .OK id →
    (globs ! id) = some (.Gfun (.External (.EF_runtime name sg))) := by
  intro globs name sg id h
  unfold lookup_helper PTree.fold at h
  cases hf : globs.elements.foldl
      (fun result entry => lookup_helper_aux name sg result entry.1 entry.2) none with
  | none => simp [hf] at h
  | some found =>
      simp [hf] at h
      subst found
      apply lookup_helper_fold_sound globs name sg globs.elements none
      · intro _ hnone
        contradiction
      · intro key value hmem
        exact PTree.elements_complete globs key value hmem
      · exact hf

theorem lookup_helper_correct :
    ∀ (p : Cminor.program) name sg id,
    lookup_helper (record_globdefs (prog_defmap p)) name sg = .OK id →
    helper_declared p id name sg := by
  intro p name sg id h
  exact record_globdefs_sound _ _ _ (lookup_helper_correct_1 _ _ _ _ h)

theorem get_helpers_correct :
    ∀ (p : Cminor.program) hf,
    get_helpers (prog_defmap p) = .OK hf → helper_functions_declared p hf := by
  intro p hf h
  unfold get_helpers at h
  obtain ⟨i64_dtos, hDtos, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_dtou, hDtou, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_stod, hStod, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_utod, hUtod, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_stof, hStof, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_utof, hUtof, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_sdiv, hSdiv, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_udiv, hUdiv, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_smod, hSmod, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_umod, hUmod, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_shl, hShl, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_shr, hShr, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_sar, hSar, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_umulh, hUmulh, h⟩ := Errors.bind_inversion _ _ _ h
  obtain ⟨i64_smulh, hSmulh, h⟩ := Errors.bind_inversion _ _ _ h
  cases h
  exact ⟨lookup_helper_correct _ _ _ _ hDtos, lookup_helper_correct _ _ _ _ hDtou,
    lookup_helper_correct _ _ _ _ hStod, lookup_helper_correct _ _ _ _ hUtod,
    lookup_helper_correct _ _ _ _ hStof, lookup_helper_correct _ _ _ _ hUtof,
    lookup_helper_correct _ _ _ _ hSdiv, lookup_helper_correct _ _ _ _ hUdiv,
    lookup_helper_correct _ _ _ _ hSmod, lookup_helper_correct _ _ _ _ hUmod,
    lookup_helper_correct _ _ _ _ hShl, lookup_helper_correct _ _ _ _ hShr,
    lookup_helper_correct _ _ _ _ hSar, lookup_helper_correct _ _ _ _ hUmulh,
    lookup_helper_correct _ _ _ _ hSmulh⟩

theorem transf_program_match :
    ∀ p tp, sel_program compile_switch if_conversion_heuristic p = .OK tp →
      match_prog compile_switch if_conversion_heuristic p tp := by
  intro p tp H
  unfold sel_program at H
  obtain ⟨x, EQ, EQ0⟩ := Errors.bind_inversion _ _ _ H
  refine match_transform_partial_program_contextual _ _ _ _ EQ0 ?_
  intro f tf h
  exact ⟨x, get_helpers_correct _ _ EQ, h⟩

end MATCH_PROG

theorem helper_functions_declared_linkorder :
    ∀ (p p' : Cminor.program) hf,
    helper_functions_declared p hf → linkorder p p' → helper_functions_declared p' hf := by
  intro p p' hf H H0
  have X : ∀ id name sg, helper_declared p id name sg → helper_declared p' id name sg := by
    unfold helper_declared
    intro id name sg H1
    obtain ⟨gd, P, Q⟩ := prog_defmap_linkorder _ _ _ _ H0 H1
    cases Q with
    | linkorder_def_fun H3 => cases H3; exact P
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := H
  exact ⟨X _ _ _ h1, X _ _ _ h2, X _ _ _ h3, X _ _ _ h4, X _ _ _ h5, X _ _ _ h6, X _ _ _ h7,
    X _ _ _ h8, X _ _ _ h9, X _ _ _ h10, X _ _ _ h11, X _ _ _ h12, X _ _ _ h13, X _ _ _ h14,
    X _ _ _ h15⟩

/-! # Correctness of the instruction selection functions for expressions -/

section PRESERVATION

variable {prog : Cminor.program}

variable {tprog : CminorSel.program}

local notation "ge" => Genv.globalenv prog

local notation "tge" => Genv.globalenv tprog

-- Lean: the extraction parameters of selection, implicit here (fixed by `TRANSF`).
variable {compile_switch : Int → Nat → Switch.table → Switch.comptree}
variable {if_conversion_heuristic :
  ident → Cminor.expr → Cminor.expr → Cminor.expr → typ → CminorSel.stmt → Bool}

variable (TRANSF : match_prog compile_switch if_conversion_heuristic prog tprog)

-- Lean: the port's external-call specification, an argument of the Cminor/CminorSel semantics (Rocq:
-- the global parameter `external_functions_sem`), and its properties.
variable (S : ExtSpec) (hS : S.Properties)

include TRANSF in
theorem wt_prog : wt_program prog := by
  intro i f H
  obtain ⟨⟨i', gd'⟩, B, C, D⟩ := list_forall2_in_left _ _ _ _ TRANSF.1 H
  simp only at C D
  cases D with
  | match_globdef_fun _ H2 =>
    obtain ⟨hf, P, Q⟩ := H2
    cases f with
    | Internal f =>
      obtain ⟨x, EQ, _⟩ := Errors.bind_inversion _ _ _ Q
      unfold sel_function at EQ
      obtain ⟨env, EQ1, _⟩ := Errors.bind_inversion _ _ _ EQ
      exact .wt_fundef_internal (type_function_sound _ _ EQ1)
    | External ef => exact .wt_fundef_external

include TRANSF in
theorem symbols_preserved :
    ∀ (s : ident), Genv.find_symbol tge s = Genv.find_symbol ge s :=
  Genv.find_symbol_match TRANSF

include TRANSF in
theorem senv_preserved :
    Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Genv.senv_match TRANSF

-- Lean: the symbol environments are equal (stronger than Rocq's `Senv.equiv`): the port's
-- external-call specification `S.Properties` has no symbol-preservation property (Rocq's
-- `ec_symbols_preserved`), so external calls are transported along this equality.
include TRANSF in
private theorem senv_preserved_eq : Genv.to_senv tge = Genv.to_senv ge := by
  obtain ⟨hs, hn⟩ := SenvEq.add_globals_symb
    (R := match_ident_globdef (match_fundef compile_switch if_conversion_heuristic) Eq prog)
    (fun a b h => h.1) _ _ TRANSF.1
    (Genv.empty_genv prog.prog_public) (Genv.empty_genv tprog.prog_public) rfl rfl
  have E := senv_preserved TRANSF
  refine SenvEq.senv_ext (funext E.1) (funext E.2.1) ?_ (funext E.2.2) hn.symm
  funext b
  show Genv.invert_symbol (Genv.globalenv tprog) b = Genv.invert_symbol (Genv.globalenv prog) b
  unfold Genv.invert_symbol
  rw [show (Genv.globalenv tprog).genv_symb = (Genv.globalenv prog).genv_symb from hs.symm]

-- Lean: the extension property of the port's external calls (Rocq's `external_call_mem_extends`,
-- from the `extcall_properties` axioms), from the port's hypothesis `S.Properties`
-- (`Events.external_call_mem_extends_props`, lean/support/ExtSpecProps).
include hS in
private theorem external_call_mem_extends' {ef : external_function} {sge : Senv.t} {vl : List val}
    {m1 : Mem.mem} {t : Events.trace} {v : val} {m2 m1' : Mem.mem} {vl' : List val}
    (H : Events.external_call S ef sge vl m1 t v m2) (EXT : Mem.«extends» m1 m1')
    (LD : Val.lessdef_list vl vl') :
    ∃ v' m2', Events.external_call S ef sge vl' m1' t v' m2' ∧ Val.lessdef v v' ∧
      Mem.«extends» m2 m2' :=
  Events.external_call_mem_extends_props S hS ef _ _ _ _ _ _ _ _ H EXT LD

include TRANSF in
theorem function_ptr_translated :
    ∀ (b : block) (f : Cminor.fundef),
    Genv.find_funct_ptr ge b = some f →
    ∃ cu tf, Genv.find_funct_ptr tge b = some tf ∧ match_fundef compile_switch
        if_conversion_heuristic cu f tf ∧ linkorder cu prog :=
  Genv.find_funct_ptr_match TRANSF

include TRANSF in
theorem functions_translated :
    ∀ (v v' : val) (f : Cminor.fundef),
    Genv.find_funct ge v = some f →
    Val.lessdef v v' →
    ∃ cu tf, Genv.find_funct tge v' = some tf ∧ match_fundef compile_switch if_conversion_heuristic
        cu f tf ∧ linkorder cu prog := by
  intro v v' f H H0
  cases H0 with
  | lessdef_refl => exact Genv.find_funct_match TRANSF _ _ H
  | lessdef_undef => cases H

theorem sig_function_translated :
    ∀ cu f tf, match_fundef compile_switch if_conversion_heuristic cu f tf → CminorSel.funsig tf =
        Cminor.funsig f := by
  intro cu f tf H
  obtain ⟨hf, P, Q⟩ := H
  cases f with
  | External ef => cases Q; rfl
  | Internal f =>
    obtain ⟨x, EQ, E⟩ := Errors.bind_inversion _ _ _ Q
    cases E
    unfold sel_function at EQ
    obtain ⟨env, _, EQ1⟩ := Errors.bind_inversion _ _ _ EQ
    obtain ⟨body, _, EQ2⟩ := Errors.bind_inversion _ _ _ EQ1
    cases EQ2
    rfl

theorem stackspace_function_translated :
    ∀ relocatable dm hf f tf, sel_function compile_switch if_conversion_heuristic relocatable dm hf
        f = .OK tf →
      tf.fn_stackspace = f.fn_stackspace := by
  intro relocatable dm hf f tf H
  unfold sel_function at H
  obtain ⟨env, _, EQ1⟩ := Errors.bind_inversion _ _ _ H
  obtain ⟨body, _, EQ2⟩ := Errors.bind_inversion _ _ _ EQ1
  cases EQ2
  rfl

include TRANSF in
theorem helper_functions_preserved :
    ∀ hf, helper_functions_declared prog hf → helper_functions_declared tprog hf := by
  have X : ∀ id name sg, helper_declared prog id name sg →
      helper_declared tprog id name sg := by
    unfold helper_declared
    intro id name sg H
    have R := match_program_defmap _ _ _ _ _ TRANSF id
    rw [H] at R
    generalize (prog_defmap tprog).get id = tg at R
    cases R with
    | option_rel_some _ _ H2 =>
      cases H2 with
      | match_globdef_fun _ H4 =>
        obtain ⟨cu, A, B⟩ := H4
        cases B
        rfl
  intro hf H
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := H
  exact ⟨X _ _ _ h1, X _ _ _ h2, X _ _ _ h3, X _ _ _ h4, X _ _ _ h5, X _ _ _ h6, X _ _ _ h7,
    X _ _ _ h8, X _ _ _ h9, X _ _ _ h10, X _ _ _ h11, X _ _ _ h12, X _ _ _ h13, X _ _ _ h14,
    X _ _ _ h15⟩


section CMCONSTR

variable (cunit : Cminor.program)

variable (hf : helper_functions)

variable (LINK : linkorder cunit prog)

variable (HF : helper_functions_declared cunit hf)

-- Rocq: `Let HF' : helper_functions_declared tprog hf`, a private theorem (the Rocq statements do
-- not use it).
include TRANSF LINK HF in
private theorem HF' : helper_functions_declared tprog hf :=
  helper_functions_preserved TRANSF hf (helper_functions_declared_linkorder _ _ _ HF LINK)

variable (sp : val)

variable (e : Cminor.env)

variable (m : Mem.mem)

-- Lean: the motive of the mutual induction over CminorSel's `eval_expr` (Rocq's proof is a
-- functional induction over `condexpr_of_expr`).
private abbrev condexpr_motive (le : letenv) (a : CminorSel.expr) (v : val) : Prop :=
  ∀ b, Val.bool_of_val v b → eval_condexpr S tge sp e m le (condexpr_of_expr a) b

-- Lean: the default case of `condexpr_of_expr` and `condition_of_expr`.
private theorem eval_condition_default {le : letenv} {a : CminorSel.expr} {v : val} {b : Bool}
    (H : eval_expr S tge sp e m le a v) (H0 : Val.bool_of_val v b) :
    eval_exprlist S tge sp e m le (.Econs a .Enil) [v] ∧
    Op.eval_condition (.Ccompuimm .Cne Int.zero) [v] m = some b := by
  refine ⟨.eval_Econs le a .Enil v [] H (.eval_Enil le), ?_⟩
  cases H0 with
  | bool_of_val_int n =>
    simp [Op.eval_condition, Val.cmpu_bool, Archi.ptr64, Int.cmpu, Int.eq, Int.zero, Comparison.Cne,
      Wrd.cmpu, Wrd.cmp, Wrd.eq, beq_iff_eq]

-- Lean: an `Ocmp` operation evaluates to a boolean value `b` only if its condition evaluates to `b`.
private theorem eval_condition_of_Ocmp {cond : Op.condition} {vl : List val} {v : val} {b : Bool}
    (H : Op.eval_operation tge sp (.Ocmp cond) vl m = some v) (H0 : Val.bool_of_val v b) :
    Op.eval_condition cond vl m = some b := by
  simp only [Op.eval_operation, Option.some.injEq] at H
  subst H
  exact Val.bool_of_val_of_optbool _ _ H0

theorem eval_condexpr_of_expr :
    ∀ a le v b,
    eval_expr S tge sp e m le a v →
    Val.bool_of_val v b →
    eval_condexpr S tge sp e m le (condexpr_of_expr a) b := by
  intro a le v b H H0
  refine eval_expr.rec (motive_1 := fun le a v _ => condexpr_motive S sp e m le a v)
    (motive_2 := fun _ _ _ _ => True) (motive_3 := fun _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial) H b H0
  · intro le id v h b hb
    have D := eval_condition_default (tprog := tprog) S sp e m (.eval_Evar le id v h) hb
    exact .eval_CEcond le _ _ _ b D.1 D.2
  · intro le op al vl v hl hop _ b hb
    have he : eval_expr S tge sp e m le (.Eop op al) v := .eval_Eop le op al vl v hl hop
    cases op
    case Ocmp cond => exact .eval_CEcond le cond al vl b hl (eval_condition_of_Ocmp sp m hop hb)
    all_goals
      have D := eval_condition_default (tprog := tprog) S sp e m he hb
      exact .eval_CEcond le _ _ _ b D.1 D.2
  · intro le chunk addr al vl vaddr v hl ha hload _ b hb
    have D := eval_condition_default (tprog := tprog) S sp e m
      (.eval_Eload le chunk addr al vl vaddr v hl ha hload) hb
    exact .eval_CEcond le _ _ _ b D.1 D.2
  · intro le a1 a2 a3 va v hc hv _ ih b hb
    have := eval_condexpr.eval_CEcondition le a1 (condexpr_of_expr a2) (condexpr_of_expr a3) va b hc
    cases va <;> exact this (ih b hb)
  · intro le a1 a2 v1 v2 h1 _ _ ih b hb
    exact .eval_CElet le a1 (condexpr_of_expr a2) v1 b h1 (ih b hb)
  · intro le n v h b hb
    have D := eval_condition_default (tprog := tprog) S sp e m (.eval_Eletvar le n v h) hb
    exact .eval_CEcond le _ _ _ b D.1 D.2
  · intro le ef al vl v hl hc _ b hb
    have D := eval_condition_default (tprog := tprog) S sp e m (.eval_Ebuiltin le ef al vl v hl hc) hb
    exact .eval_CEcond le _ _ _ b D.1 D.2
  · intro le id sg al b' ef vl v h1 h2 h3 hl hc _ b hb
    have D := eval_condition_default (tprog := tprog) S sp e m
      (.eval_Eexternal le id sg al b' ef vl v h1 h2 h3 hl hc) hb
    exact .eval_CEcond le _ _ _ b D.1 D.2

theorem eval_condition_of_expr :
    ∀ a le v b,
    eval_expr S tge sp e m le a v →
    Val.bool_of_val v b →
    ∃ vl,
       eval_exprlist S tge sp e m le (condition_of_expr a).2 vl
    ∧ Op.eval_condition (condition_of_expr a).1 vl m = some b := by
  intro a le v b H H0
  have D := eval_condition_default (tprog := tprog) S sp e m H H0
  cases a with
  | Eop op al =>
    cases op
    case Ocmp cond =>
      cases H with
      | eval_Eop _ _ _ vl _ hl hop => exact ⟨vl, hl, eval_condition_of_Ocmp sp m hop H0⟩
    all_goals exact ⟨[v], D⟩
  | _ => exact ⟨[v], D⟩

theorem eval_load :
    ∀ le a v chunk v',
    eval_expr S tge sp e m le a v →
    Mem.loadv chunk m v = some v' →
    eval_expr S tge sp e m le (load chunk a) v' := by
  intro le a v chunk v' H H0
  cases v
  case Vptr b ofs =>
    have A := SelectOpproof.eval_addressing tge sp e m S le chunk a _ b ofs H rfl
    show eval_expr S tge sp e m le
      (match SelectOp.addressing chunk a with | (mode, args) => .Eload chunk mode args) v'
    rcases hA : SelectOp.addressing chunk a with ⟨mode, args⟩
    rw [hA] at A
    obtain ⟨vl, EV, EQ⟩ := A
    exact .eval_Eload le chunk mode args vl _ v' EV EQ H0
  all_goals simp [Mem.loadv] at H0

theorem eval_store :
    ∀ chunk a1 a2 v1 v2 f k m',
    eval_expr S tge sp e m [] a1 v1 →
    eval_expr S tge sp e m [] a2 v2 →
    Mem.storev chunk m v1 v2 = some m' →
    CminorSel.step S tge (.State f (store chunk a1 a2) k sp e m)
          Events.E0 (.State f .Sskip k sp e m') := by
  intro chunk a1 a2 v1 v2 f k m' H H0 H1
  cases v1
  case Vptr b ofs =>
    have A := SelectOpproof.eval_addressing tge sp e m S [] chunk a1 _ b ofs H rfl
    show CminorSel.step S tge (.State f
      (match SelectOp.addressing chunk a1 with | (mode, args) => .Sstore chunk mode args a2)
      k sp e m) Events.E0 (.State f .Sskip k sp e m')
    rcases hA : SelectOp.addressing chunk a1 with ⟨mode, args⟩
    rw [hA] at A
    obtain ⟨vl, EV, EQ⟩ := A
    exact .step_store f chunk mode args a2 k sp e m vl v2 _ m' EV H0 EQ H1
  all_goals simp [Mem.storev] at H1

include TRANSF LINK HF in
/-- Correctness of instruction selection for operators -/
theorem eval_sel_unop :
    ∀ le op a1 v1 v,
    eval_expr S tge sp e m le a1 v1 →
    Cminor.eval_unop op v1 = some v →
    ∃ v', eval_expr S tge sp e m le (sel_unop hf op a1) v' ∧ Val.lessdef v v' := by
  intro le op a1 v1 v H H0
  have HF'' := HF' TRANSF cunit hf LINK HF
  cases op <;> simp only [Cminor.eval_unop] at H0
  · cases H0; exact SelectOpproof.eval_cast8unsigned tge sp e m S _ _ _ H
  · cases H0; exact SelectOpproof.eval_cast8signed tge sp e m S _ _ _ H
  · cases H0; exact SelectOpproof.eval_cast16unsigned tge sp e m S _ _ _ H
  · cases H0; exact SelectOpproof.eval_cast16signed tge sp e m S _ _ _ H
  · cases H0; exact SelectOpproof.eval_negint tge sp e m S _ _ _ H
  · cases H0; exact SelectOpproof.eval_notint tge sp e m S _ _ _ H
  · cases H0; exact SelectOpproof.eval_negf tge sp e m S _ _ _ H
  · cases H0; exact SelectOpproof.eval_absf tge sp e m S _ _ _ H
  · cases H0; exact SelectOpproof.eval_negfs tge sp e m S _ _ _ H
  · cases H0; exact SelectOpproof.eval_absfs tge sp e m S _ _ _ H
  · cases H0; exact SelectOpproof.eval_singleoffloat tge sp e m S _ _ _ H
  · cases H0; exact SelectOpproof.eval_floatofsingle tge sp e m S _ _ _ H
  · exact SelectOpproof.eval_intoffloat tge sp e m S _ _ _ _ H H0
  · exact SelectOpproof.eval_intuoffloat tge sp e m S _ _ _ _ H H0
  · exact SelectOpproof.eval_floatofint tge sp e m S _ _ _ _ H H0
  · exact SelectOpproof.eval_floatofintu tge sp e m S _ _ _ _ H H0
  · exact SelectOpproof.eval_intofsingle tge sp e m S _ _ _ _ H H0
  · exact SelectOpproof.eval_intuofsingle tge sp e m S _ _ _ _ H H0
  · exact SelectOpproof.eval_singleofint tge sp e m S _ _ _ _ H H0
  · exact SelectOpproof.eval_singleofintu tge sp e m S _ _ _ _ H H0
  · cases H0; exact SelectLongproof.eval_negl (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ H
  · cases H0; exact SelectLongproof.eval_notl (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ H
  · cases H0; exact SelectLongproof.eval_intoflong (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ H
  · cases H0; exact SelectLongproof.eval_longofint (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ H
  · cases H0; exact SelectLongproof.eval_longofintu (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ H
  · exact SelectLongproof.eval_longoffloat (prog := tprog) (hf := hf) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ H H0
  · exact SplitLongproof.eval_longuoffloat (prog := tprog) (hf := hf) (HELPERS := HF'') (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ H H0
  · exact SelectLongproof.eval_floatoflong (prog := tprog) (hf := hf) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ H H0
  · exact SplitLongproof.eval_floatoflongu (prog := tprog) (hf := hf) (HELPERS := HF'') (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ H H0
  · exact SelectLongproof.eval_longofsingle (prog := tprog) (hf := hf) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ H H0
  · exact SplitLongproof.eval_longuofsingle (prog := tprog) (hf := hf) (HELPERS := HF'') (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ H H0
  · exact SelectLongproof.eval_singleoflong (prog := tprog) (hf := hf) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ H H0
  · exact SplitLongproof.eval_singleoflongu (prog := tprog) (hf := hf) (HELPERS := HF'') (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ H H0

theorem eval_sel_binop :
    ∀ le op a1 a2 v1 v2 v,
    eval_expr S tge sp e m le a1 v1 →
    eval_expr S tge sp e m le a2 v2 →
    Cminor.eval_binop op v1 v2 m = some v →
    ∃ v', eval_expr S tge sp e m le (sel_binop hf op a1 a2) v' ∧ Val.lessdef v v' := by
  intro le op a1 a2 v1 v2 v H H0 H1
  cases op <;> simp only [Cminor.eval_binop] at H1
  · cases H1; exact SelectOpproof.eval_add tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_sub tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_mul tge sp e m S _ _ _ _ _ H H0
  · exact SelectDivproof.eval_divs (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ _ H H0 H1
  · exact SelectDivproof.eval_divu (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ _ H H0 H1
  · exact SelectDivproof.eval_mods (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ _ H H0 H1
  · exact SelectDivproof.eval_modu (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ _ H H0 H1
  · cases H1; exact SelectOpproof.eval_and tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_or tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_xor tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_shl tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_shr tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_shru tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_addf tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_subf tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_mulf tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectDivproof.eval_divf (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_addfs tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_subfs tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_mulfs tge sp e m S _ _ _ _ _ H H0
  · cases H1; exact SelectDivproof.eval_divfs (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ H H0
  · cases H1; exact SelectLongproof.eval_addl (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ H H0
  · cases H1; exact SelectLongproof.eval_subl (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ H H0
  · cases H1; exact SelectLongproof.eval_mull (prog := tprog) (hf := hf) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ H H0
  · exact SelectDivproof.eval_divls (prog := tprog) (hf := hf) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ _ H H0 H1
  · exact SelectDivproof.eval_divlu (prog := tprog) (hf := hf) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ _ H H0 H1
  · exact SelectDivproof.eval_modls (prog := tprog) (hf := hf) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ _ H H0 H1
  · exact SelectDivproof.eval_modlu (prog := tprog) (hf := hf) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ _ H H0 H1
  · cases H1; exact SelectLongproof.eval_andl (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ H H0
  · cases H1; exact SelectLongproof.eval_orl (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ H H0
  · cases H1; exact SelectLongproof.eval_xorl (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ H H0
  · cases H1; exact SelectLongproof.eval_shll (prog := tprog) (hf := hf) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ H H0
  · cases H1; exact SelectLongproof.eval_shrl (prog := tprog) (hf := hf) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ H H0
  · cases H1; exact SelectLongproof.eval_shrlu (prog := tprog) (hf := hf) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_comp tge sp e m S _ _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_compu tge sp e m S _ _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_compf tge sp e m S _ _ _ _ _ _ H H0
  · cases H1; exact SelectOpproof.eval_compfs tge sp e m S _ _ _ _ _ _ H H0
  · exact ⟨v, SelectLongproof.eval_cmpl (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ _ _ H H0 H1,
      Val.lessdef_refl _⟩
  · exact ⟨v, SelectLongproof.eval_cmplu (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ _ _ H H0 H1,
      Val.lessdef_refl _⟩

theorem eval_sel_select :
    ∀ le a1 a2 a3 v1 v2 v3 b ty,
    eval_expr S tge sp e m le a1 v1 →
    eval_expr S tge sp e m le a2 v2 →
    eval_expr S tge sp e m le a3 v3 →
    Val.bool_of_val v1 b →
    ∃ v, eval_expr S tge sp e m le (sel_select ty a1 a2 a3) v
        ∧ Val.lessdef (Val.select (some b) v2 v3 ty) v := by
  intro le a1 a2 a3 v1 v2 v3 b ty H H0 H1 H2
  have X := eval_condition_of_expr S sp e m _ _ _ _ H H2
  show ∃ v, eval_expr S tge sp e m le
    (match condition_of_expr a1 with
     | (test, args) => if SelectOp.select_supported ty then SelectOp.select ty test args a2 a3
                       else .Econdition (condexpr_of_expr a1) a2 a3) v ∧ _
  rcases hC : condition_of_expr a1 with ⟨cond, args⟩
  rw [hC] at X
  obtain ⟨vl, A, B⟩ := X
  cases SUP : SelectOp.select_supported ty
  · refine ⟨if b then v2 else v3, ?_, Val.lessdef_normalize _ _⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine .eval_Econdition le _ a2 a3 b _ (eval_condexpr_of_expr S sp e m _ _ _ _ H H2) ?_
    cases b <;> assumption
  · simp only [↓reduceIte]
    rw [← B]
    exact SelectOpproof.eval_select tge sp e m S le ty cond args vl a2 v2 a3 v3 SUP A H0 H1

/-- Known built-in functions -/
theorem eval_sel_known_builtin :
    ∀ bf args a vl v le,
    sel_known_builtin bf args = some a →
    eval_exprlist S tge sp e m le args vl →
    Builtins.builtin_function_sem bf vl = some v →
    ∃ v', eval_expr S tge sp e m le a v' ∧ Val.lessdef v v' := by
  intro bf args a vl v le SEL ARGS SEM
  cases bf with
  | BI_standard bf =>
    cases bf
    case BI_select ty =>
      rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, al⟩⟩⟩⟩ <;>
        simp only [sel_known_builtin, Option.some.injEq, reduceCtorEq] at SEL
      subst SEL
      cases ARGS with
      | eval_Econs _ _ _ v1 vl1 H1 H2 =>
      cases H2 with
      | eval_Econs _ _ _ v2 vl2 H3 H4 =>
      cases H4 with
      | eval_Econs _ _ _ v3 vl3 H5 H6 =>
      cases H6
      cases v1 <;> simp [Builtins.builtin_function_sem, Builtins0.standard_builtin_sem] at SEM
      rename_i n
      cases SEM
      have X := eval_sel_select S sp e m le a1 a2 a3 _ v2 v3 _ ty H1 H3 H5 (.bool_of_val_int n)
      have E : Val.select (some (!Int.eq n Int.zero)) v2 v3 ty =
          Val.normalize (if Int.eq n Int.zero then v3 else v2) ty := by
        cases Int.eq n Int.zero <;> rfl
      rw [E] at X
      exact X
    case BI_fabs =>
      rcases args with _ | ⟨a1, _ | ⟨a2, al⟩⟩ <;>
        simp only [sel_known_builtin, Option.some.injEq, reduceCtorEq] at SEL
      subst SEL
      cases ARGS with
      | eval_Econs _ _ _ v1 vl1 H1 H2 =>
      cases H2
      have hv : v = Val.absf v1 := by
        cases v1 <;> simp [Builtins.builtin_function_sem, Builtins0.standard_builtin_sem, Builtins0.mkbuiltin_n1t,
          Builtins0.mkbuiltin_v1t, Builtins0.proj_num, Builtins0.inj_num, Val.absf] at SEM ⊢ <;> exact SEM.symm
      subst hv
      exact SelectOpproof.eval_absf tge sp e m S _ _ _ H1
    case BI_fabsf =>
      rcases args with _ | ⟨a1, _ | ⟨a2, al⟩⟩ <;>
        simp only [sel_known_builtin, Option.some.injEq, reduceCtorEq] at SEL
      subst SEL
      cases ARGS with
      | eval_Econs _ _ _ v1 vl1 H1 H2 =>
      cases H2
      have hv : v = Val.absfs v1 := by
        cases v1 <;> simp [Builtins.builtin_function_sem, Builtins0.standard_builtin_sem, Builtins0.mkbuiltin_n1t,
          Builtins0.mkbuiltin_v1t, Builtins0.proj_num, Builtins0.inj_num, Val.absfs] at SEM ⊢ <;> exact SEM.symm
      subst hv
      exact SelectOpproof.eval_absfs tge sp e m S _ _ _ H1
    all_goals simp [sel_known_builtin] at SEL
  | BI_platform bf =>
    exact SelectOpproof.eval_platform_builtin tge sp e m S bf args a vl v le SEL ARGS SEM

end CMCONSTR

/-- Recognition of calls to built-in functions -/
theorem expr_is_addrof_ident_correct :
    ∀ e id,
    expr_is_addrof_ident e = some id →
    e = Cminor.expr.Econst (Cminor.constant.Oaddrsymbol id Ptrofs.zero) := by
  intro e id h
  cases e with
  | Econst c =>
      cases c <;> simp [expr_is_addrof_ident, Ptrofs.eq, Wrd.eq] at h
      rename_i symbol ofs
      rcases h with ⟨hofs, hsymbol⟩
      subst ofs
      subst symbol
      rfl
  | _ => simp [expr_is_addrof_ident] at h

theorem classify_call_correct :
    ∀ unit sp e m a v fd,
    linkorder unit prog →
    Cminor.eval_expr ge sp e m a v →
    Genv.find_funct ge v = some fd →
    match classify_call (prog_defmap unit) a with
    | .Call_default => True
    | .Call_imm id => ∃ b, Genv.find_symbol ge id = some b ∧ v = Vptr b Ptrofs.zero
    | .Call_builtin ef => fd = .External ef := by
  intro unit sp e m a v fd H H0 H1
  unfold classify_call
  cases EA : expr_is_addrof_ident a with
  | none => trivial
  | some id =>
    have EQ := expr_is_addrof_ident_correct _ _ EA
    subst a
    cases H0 with
    | eval_Econst _ _ H3 =>
    simp only [Cminor.eval_constant, Option.some.injEq] at H3
    subst v
    unfold Genv.symbol_address at H1 ⊢
    cases FS : Genv.find_symbol ge id with
    | none => rw [FS] at H1; cases H1
    | some b =>
    rw [FS] at H1
    have DFL : ∃ b1, Genv.find_symbol ge id = some b1 ∧ Vptr b Ptrofs.zero = Vptr b1 Ptrofs.zero :=
      ⟨b, FS, rfl⟩
    simp only
    cases G : (prog_defmap unit).get id with
    | none => exact DFL
    | some gd =>
    cases gd with
    | Gvar gv => exact DFL
    | Gfun fd' =>
    cases fd' with
    | Internal f => exact DFL
    | External ef =>
    simp only
    cases INLINE : (ef_inline ef)
    · exact DFL
    · simp only [↓reduceIte]
      obtain ⟨gd, P, Q⟩ := prog_defmap_linkorder _ _ _ _ H G
      cases Q with
      | linkorder_def_fun H2 =>
      cases H2 with
      | linkorder_fundef_refl =>
        obtain ⟨b', X, Y⟩ := (Genv.find_def_symbol _ _ _).1 P
        rw [FS] at X
        cases X
        rw [Genv.find_funct_find_funct_ptr, Genv.find_funct_ptr_iff] at H1
        rw [Y] at H1
        cases H1
        rfl
      | linkorder_fundef_ext_int => simp [AST.ef_inline] at INLINE

/-- Translation of `switch` statements -/
inductive Rint : Int → val → Prop where
  | Rint_intro {n} : Rint (Int.unsigned n) (Vint n)
export Rint (Rint_intro)

inductive Rlong : Int → val → Prop where
  | Rlong_intro {n} : Rlong (Int64.unsigned n) (Vlong n)
export Rlong (Rlong_intro)

-- Lean: `Val.of_bool b` evaluates to the condition `b` (Rocq: `destruct b; constructor`).
private theorem bool_of_val_of_bool (b : Bool) : Val.bool_of_val (Val.of_bool b) b := by
  cases b
  · exact .bool_of_val_int _
  · exact .bool_of_val_int _

-- Lean: inversion of `Rint` (Rocq: `inv D`).
private theorem Rint_inv {i : Int} {v : val} (h : Rint i v) : ∃ n, i = Int.unsigned n ∧ v = Vint n := by
  cases h with
  | @Rint_intro n => exact ⟨n, rfl, rfl⟩

section SEL_SWITCH

variable (make_cmp_eq : CminorSel.expr → Int → CminorSel.expr)

variable (make_cmp_ltu : CminorSel.expr → Int → CminorSel.expr)

variable (make_sub : CminorSel.expr → Int → CminorSel.expr)

variable (make_to_int : CminorSel.expr → CminorSel.expr)

variable (modulus : Int)

variable (R : Int → val → Prop)

-- Lean: `tge` written out (a local notation is not expanded in `variable` binders).
variable (eval_make_cmp_eq : ∀ sp e m le a v i n,
  eval_expr S (Genv.globalenv tprog) sp e m le a v → R i v → 0 ≤ n ∧ n < modulus →
  eval_expr S (Genv.globalenv tprog) sp e m le (make_cmp_eq a n) (Val.of_bool (decide (i = n))))

variable (eval_make_cmp_ltu : ∀ sp e m le a v i n,
  eval_expr S (Genv.globalenv tprog) sp e m le a v → R i v → 0 ≤ n ∧ n < modulus →
  eval_expr S (Genv.globalenv tprog) sp e m le (make_cmp_ltu a n) (Val.of_bool (decide (i < n))))

variable (eval_make_sub : ∀ sp e m le a v i n,
  eval_expr S (Genv.globalenv tprog) sp e m le a v → R i v → 0 ≤ n ∧ n < modulus →
  ∃ v', eval_expr S (Genv.globalenv tprog) sp e m le (make_sub a n) v' ∧ R (zmod (i - n) modulus) v')

variable (eval_make_to_int : ∀ sp e m le a v i,
  eval_expr S (Genv.globalenv tprog) sp e m le a v → R i v →
  ∃ v', eval_expr S (Genv.globalenv tprog) sp e m le (make_to_int a) v' ∧ Rint (zmod i Int.modulus) v')

include eval_make_cmp_eq eval_make_cmp_ltu eval_make_sub eval_make_to_int in
theorem sel_switch_correct_rec :
    ∀ sp e m varg i x,
    R i varg →
    ∀ t arg le,
    wf_comptree modulus t →
    le[arg]? = some varg →
    comptree_match modulus i t = some x →
    eval_exitexpr S tge sp e m le (sel_switch make_cmp_eq make_cmp_ltu make_sub make_to_int arg t) x := by
  intro sp e m varg i x Ri t
  induction t generalizing varg i x with
  | CTaction act =>
    intro arg le WF ARG MATCH
    simp only [comptree_match, Option.some.injEq] at MATCH
    subst MATCH
    exact .eval_XEexit le act
  | CTifeq key act cne IHt =>
    intro arg le WF ARG MATCH
    cases WF with
    | wf_ifeq hkey WF' =>
    have H : eval_expr S tge sp e m le (make_cmp_eq (.Eletvar arg) key) (Val.of_bool (decide (i = key))) :=
      eval_make_cmp_eq _ _ _ _ _ _ _ _ (.eval_Eletvar le arg varg ARG) Ri hkey
    refine .eval_XEcondition le _ _ _ (decide (i = key)) x
      (eval_condexpr_of_expr S sp e m _ _ _ _ H (bool_of_val_of_bool _)) ?_
    by_cases heq : i = key
    · simp only [comptree_match, if_pos heq, Option.some.injEq] at MATCH
      subst MATCH
      simp only [heq, decide_true, ↓reduceIte]
      exact .eval_XEexit le act
    · simp only [comptree_match, if_neg heq] at MATCH
      simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact IHt varg i x Ri arg le WF' ARG MATCH
  | CTiflt key clt cge IHt1 IHt2 =>
    intro arg le WF ARG MATCH
    cases WF with
    | wf_iflt hkey WF1 WF2 =>
    have H : eval_expr S tge sp e m le (make_cmp_ltu (.Eletvar arg) key) (Val.of_bool (decide (i < key))) :=
      eval_make_cmp_ltu _ _ _ _ _ _ _ _ (.eval_Eletvar le arg varg ARG) Ri hkey
    refine .eval_XEcondition le _ _ _ (decide (i < key)) x
      (eval_condexpr_of_expr S sp e m _ _ _ _ H (bool_of_val_of_bool _)) ?_
    by_cases hlt : i < key
    · simp only [comptree_match, if_pos hlt] at MATCH
      simp only [hlt, decide_true, ↓reduceIte]
      exact IHt1 varg i x Ri arg le WF1 ARG MATCH
    · simp only [comptree_match, if_neg hlt] at MATCH
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact IHt2 varg i x Ri arg le WF2 ARG MATCH
  | CTjumptable ofs sz tbl t IHt =>
    intro arg le WF ARG MATCH
    cases WF with
    | wf_jumptable hofs hsz WF' =>
    obtain ⟨v', A, B⟩ := eval_make_sub _ _ _ _ _ _ _ ofs (.eval_Eletvar le arg varg ARG) Ri hofs
    have V0 : eval_expr S tge sp e m (v' :: le) (.Eletvar 0) v' := .eval_Eletvar _ _ _ rfl
    have H : eval_expr S tge sp e m (v' :: le) (make_cmp_ltu (.Eletvar 0) sz)
        (Val.of_bool (decide (zmod (i - ofs) modulus < sz))) :=
      eval_make_cmp_ltu _ _ _ _ _ _ _ _ V0 B hsz
    refine .eval_XElet le _ _ v' x A (.eval_XEcondition _ _ _ _ _ x
      (eval_condexpr_of_expr S sp e m _ _ _ _ H (bool_of_val_of_bool _)) ?_)
    by_cases hlt : zmod (i - ofs) modulus < sz
    · simp only [comptree_match, if_pos hlt] at MATCH
      simp only [hlt, decide_true, ↓reduceIte]
      obtain ⟨v'', C, D⟩ := eval_make_to_int _ _ _ _ _ _ _ V0 B
      obtain ⟨n, hn, hv⟩ := Rint_inv D
      subst hv
      rw [hn] at MATCH
      exact .eval_XEjumptable _ _ _ n x C MATCH
    · simp only [comptree_match, if_neg hlt] at MATCH
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact IHt varg i x Ri (arg + 1) (v' :: le) WF' (by simpa [List.getElem?_cons] using ARG) MATCH

include eval_make_cmp_eq eval_make_cmp_ltu eval_make_sub eval_make_to_int in
theorem sel_switch_correct :
    ∀ dfl cases arg sp e m varg i t le,
    validate_switch modulus dfl cases t = true →
    eval_expr S tge sp e m le arg varg →
    R i varg →
    0 ≤ i ∧ i < modulus →
    eval_exitexpr S tge sp e m le
       (.XElet arg (sel_switch make_cmp_eq make_cmp_ltu make_sub make_to_int 0 t))
       (switch_target i dfl cases) := by
  intro dfl cases arg sp e m varg i t le V EA Ri RANGE
  obtain ⟨A, B⟩ := validate_switch_correct modulus (by omega) dfl t cases V
  exact .eval_XElet le arg _ varg _ EA
    (sel_switch_correct_rec S make_cmp_eq make_cmp_ltu make_sub make_to_int modulus R
      eval_make_cmp_eq eval_make_cmp_ltu eval_make_sub eval_make_to_int
      sp e m varg i _ Ri t 0 (varg :: le) A rfl (B i RANGE))

end SEL_SWITCH

-- Lean: a value less defined than a defined value is that value.
private theorem lessdef_defined {v v' : val} (h : Val.lessdef v v') (hv : v ≠ Vundef) : v' = v := by
  cases h with
  | lessdef_refl => rfl
  | lessdef_undef => exact absurd rfl hv

private theorem of_bool_ne_undef (b : Bool) : Val.of_bool b ≠ Vundef := by
  cases b <;> intro h <;> cases h

-- Lean: `Int.unsigned (Int.repr n) = n` for `0 ≤ n < modulus` (Rocq: `Int.unsigned_repr`).
private theorem unsigned_repr_range {width : Nat} {z : Int}
    (hz0 : 0 ≤ z) (hzM : z < Wrd.modulus width) :
    Wrd.unsigned (Wrd.repr width z) = z := by
  have hzM' : z < ((2 : Nat) ^ width : Nat) := by
    simpa [Wrd.modulus, two_power_nat] using hzM
  simp only [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt]
  rw [_root_.Int.emod_eq_of_lt hz0 hzM']
  exact _root_.Int.toNat_of_nonneg hz0

private theorem eq_repr_iff {width : Nat} (n : Wrd width) {z : Int}
    (hz0 : 0 ≤ z) (hzM : z < Wrd.modulus width) :
    (n == Wrd.repr width z) = decide (Wrd.unsigned n = z) := by
  have hrepr := unsigned_repr_range hz0 hzM
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro hn; subst n; exact hrepr
  · intro hn
    apply BitVec.eq_of_toNat_eq
    exact _root_.Int.ofNat_inj.mp (hn.trans hrepr.symm)

private theorem unsigned_range_lt {width : Nat} (n : Wrd width) :
    0 ≤ Wrd.unsigned n ∧ Wrd.unsigned n < Wrd.modulus width := by
  refine ⟨by simp [Wrd.unsigned], ?_⟩
  simpa [Wrd.unsigned, Wrd.modulus, two_power_nat] using _root_.Int.ofNat_lt.2 n.isLt

section SEL_SWITCH_INT

variable (cunit : Cminor.program)

variable (hf : helper_functions)

variable (LINK : linkorder cunit prog)

variable (HF : helper_functions_declared cunit hf)

-- Rocq: `Let HF' : helper_functions_declared tprog hf` (as in section `CMCONSTR`: the private theorem
-- `HF'`); the switch lemmas below do not need it (no helper call), nor the variables above.

theorem sel_switch_int_correct :
    ∀ dfl cases arg sp e m i t le,
    validate_switch Int.modulus dfl cases t = true →
    eval_expr S tge sp e m le arg (Vint i) →
    eval_exitexpr S tge sp e m le (.XElet arg (sel_switch_int 0 t))
      (switch_target (Int.unsigned i) dfl cases) := by
  have INTCONST : ∀ n sp e m le,
      eval_expr S tge sp e m le (.Eop (.Ointconst n) .Enil) (Vint n) := by
    intro n sp e m le
    exact .eval_Eop le _ .Enil [] _ (.eval_Enil le) rfl
  intro dfl cases arg sp e m i t le V EA
  refine sel_switch_correct S _ _ _ _ Int.modulus Rint ?_ ?_ ?_ ?_ dfl cases arg sp e m (Vint i)
    (Int.unsigned i) t le V EA .Rint_intro (unsigned_range_lt i)
  · intro sp e m le a v i n EVAL R RANGE
    obtain ⟨vb, A, B⟩ := SelectOpproof.eval_comp tge sp e m S .Ceq le a v _ _ EVAL
      (INTCONST (Int.repr n) sp e m le)
    cases R with
    | @Rint_intro n0 =>
    have E : Val.cmp .Ceq (Vint n0) (Vint (Int.repr n)) = Val.of_bool (decide (Int.unsigned n0 = n)) := by
      simp only [Val.cmp, Val.cmp_bool, Val.of_optbool, Int.cmp, Wrd.cmp, Wrd.eq,
        Int.repr, eq_repr_iff n0 RANGE.1 RANGE.2]
      cases decide (Int.unsigned n0 = n) <;> rfl
    rw [E] at B
    rw [lessdef_defined B (of_bool_ne_undef _)] at A
    exact A
  · intro sp e m le a v i n EVAL R RANGE
    obtain ⟨vb, A, B⟩ := SelectOpproof.eval_compu tge sp e m S .Clt le a v _ _ EVAL
      (INTCONST (Int.repr n) sp e m le)
    cases R with
    | @Rint_intro n0 =>
    have E : Val.cmpu (Mem.valid_pointer m) .Clt (Vint n0) (Vint (Int.repr n)) =
        Val.of_bool (decide (Int.unsigned n0 < n)) := by
      have hrepr := unsigned_repr_range (width := 32) RANGE.1 RANGE.2
      have hlt : Wrd.ltu n0 (Wrd.repr 32 n) = decide (Wrd.unsigned n0 < n) := by
        apply Bool.eq_iff_iff.mpr
        simp [Wrd.ltu, hrepr]
      simp only [Val.cmpu, Val.cmpu_bool, Val.of_optbool, Int.cmpu, Wrd.cmpu, Int.repr, hlt]
      cases decide (Wrd.unsigned n0 < n) <;> rfl
    rw [E] at B
    rw [lessdef_defined B (of_bool_ne_undef _)] at A
    exact A
  · intro sp e m le a v i n EVAL R RANGE
    obtain ⟨vb, A, B⟩ := SelectOpproof.eval_sub tge sp e m S le a v _ _ EVAL
      (INTCONST (Int.repr n) sp e m le)
    cases R with
    | @Rint_intro n0 =>
    have B' := lessdef_defined B (by simp [Val.sub])
    simp only [Val.sub] at B'
    subst B'
    refine ⟨_, A, ?_⟩
    rw [← Wrd.unsignedSubRepr n0 n RANGE.1 RANGE.2]
    exact .Rint_intro
  · intro sp e m le a v i EVAL R
    refine ⟨v, EVAL, ?_⟩
    cases R with
    | @Rint_intro n0 =>
    have h := unsigned_range_lt n0
    rw [zmod, _root_.Int.fmod_eq_of_lt h.1 h.2]
    exact .Rint_intro

theorem sel_switch_long_correct :
    ∀ dfl cases arg sp e m i t le,
    validate_switch Int64.modulus dfl cases t = true →
    eval_expr S tge sp e m le arg (Vlong i) →
    eval_exitexpr S tge sp e m le (.XElet arg (sel_switch_long 0 t))
      (switch_target (Int64.unsigned i) dfl cases) := by
  intro dfl cases arg sp e m i t le V EA
  refine sel_switch_correct S _ _ _ _ Int64.modulus Rlong ?_ ?_ ?_ ?_ dfl cases arg sp e m (Vlong i)
    (Int64.unsigned i) t le V EA .Rlong_intro (unsigned_range_lt i)
  · intro sp e m le a v i n EVAL R RANGE
    cases R with
    | @Rlong_intro n0 =>
    refine SelectLongproof.eval_cmpl (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ _ _
      EVAL (SelectLongproof.eval_longconst (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) le
        (Int64.repr n)) ?_
    simp only [Val.cmpl, Val.cmpl_bool, Coqlib.option_map, Int64.cmp, Wrd.cmp, Wrd.eq, Int64.repr,
      eq_repr_iff n0 RANGE.1 RANGE.2]
  · intro sp e m le a v i n EVAL R RANGE
    cases R with
    | @Rlong_intro n0 =>
    refine SelectLongproof.eval_cmplu (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) _ _ _ _ _ _ _
      EVAL (SelectLongproof.eval_longconst (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) le
        (Int64.repr n)) ?_
    have hrepr := unsigned_repr_range (width := 64) RANGE.1 RANGE.2
    have hlt : Wrd.ltu n0 (Wrd.repr 64 n) = decide (Wrd.unsigned n0 < n) := by
      apply Bool.eq_iff_iff.mpr
      simp [Wrd.ltu, hrepr]
    simp only [Val.cmplu, Val.cmplu_bool, Coqlib.option_map, Int64.cmpu, Wrd.cmpu, Int64.repr, hlt]
  · intro sp e m le a v i n EVAL R RANGE
    obtain ⟨vb, A, B⟩ := SelectLongproof.eval_subl (prog := tprog) (sp := sp) (e := e) (m := m) (S := S)
      le a v _ _ EVAL (SelectLongproof.eval_longconst (prog := tprog) (sp := sp) (e := e) (m := m) (S := S) le
        (Int64.repr n))
    cases R with
    | @Rlong_intro n0 =>
    have B' := lessdef_defined B (by simp [Val.subl])
    simp only [Val.subl] at B'
    subst B'
    refine ⟨_, A, ?_⟩
    rw [← Wrd.unsignedSubRepr n0 n RANGE.1 RANGE.2]
    exact .Rlong_intro
  · intro sp e m le a v i EVAL R
    obtain ⟨vb, A, B⟩ := SplitLongproof.eval_lowlong tprog sp e m S le a v EVAL
    cases R with
    | @Rlong_intro n =>
    have B' := lessdef_defined B (by simp [Val.loword])
    simp only [Val.loword] at B'
    subst B'
    refine ⟨_, A, ?_⟩
    have hu : Wrd.unsigned (Int64.loword n) = zmod (Wrd.unsigned n) (Wrd.modulus 32) := by
      simp only [Int64.loword, Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt, zmod, Wrd.modulus, two_power_nat]
      rw [_root_.Int.fmod_eq_emod_of_nonneg _ (_root_.Int.pow_nonneg (by decide))]
      exact _root_.Int.toNat_of_nonneg (_root_.Int.emod_nonneg _ (by decide))
    rw [← hu]
    exact .Rint_intro

end SEL_SWITCH_INT

/-! Compatibility of evaluation functions with the "less defined than" relation. -/

-- Rocq: Ltac TrivialExists := match goal with | [ |- exists v, Some ?x = Some v /\ _ ] => exists x; split; auto | _ => idtac end.

theorem eval_unop_lessdef :
    ∀ op v1 v1' v,
    Cminor.eval_unop op v1 = some v → Val.lessdef v1 v1' →
    ∃ v', Cminor.eval_unop op v1' = some v' ∧ Val.lessdef v v' := by
  intro op v1 v1' v EV LD
  cases LD with
  | lessdef_refl => exact ⟨v, EV, Val.lessdef_refl _⟩
  | lessdef_undef =>
    cases op <;> simp only [Cminor.eval_unop, Option.some.injEq] at EV ⊢ <;>
      first
      | (subst EV; exact ⟨_, rfl, Val.lessdef_undef _⟩)
      | cases EV

theorem eval_binop_lessdef :
    ∀ op v1 v1' v2 v2' v m m',
    Cminor.eval_binop op v1 v2 m = some v →
    Val.lessdef v1 v1' → Val.lessdef v2 v2' → Mem.«extends» m m' →
    ∃ v', Cminor.eval_binop op v1' v2' m' = some v' ∧ Val.lessdef v v' := by
  intro op v1 v1' v2 v2' v m m' EV LD1 LD2 ME
  have X : ∃ v', Cminor.eval_binop op v1' v2' m = some v' ∧ Val.lessdef v v' := by
    cases LD1 with
    | lessdef_refl =>
      cases LD2 with
      | lessdef_refl => exact ⟨v, EV, Val.lessdef_refl _⟩
      | lessdef_undef =>
        cases op <;> cases v1 <;> simp only [Cminor.eval_binop, Option.some.injEq] at EV ⊢ <;>
          first
          | (subst EV; exact ⟨_, rfl, Val.lessdef_undef _⟩)
          | cases EV
          | (simp [Val.cmpl, Val.cmplu, Val.cmpl_bool, Val.cmplu_bool, optionMap] at EV)
    | lessdef_undef =>
      cases op <;> simp only [Cminor.eval_binop, Option.some.injEq] at EV ⊢ <;>
        first
        | (subst EV; exact ⟨_, rfl, Val.lessdef_undef _⟩)
        | cases EV
        | (simp [Val.cmpl, Val.cmplu, Val.cmpl_bool, Val.cmplu_bool, optionMap] at EV)
  have CMPU : ∀ c, Cminor.eval_binop (.Ocmpu c) v1 v2 m = some v →
      ∃ v', Cminor.eval_binop (.Ocmpu c) v1' v2' m' = some v' ∧ Val.lessdef v v' := by
    intro c A
    simp only [Cminor.eval_binop, Option.some.injEq] at A
    subst A
    refine ⟨_, rfl, Val.of_optbool_lessdef _ _ ?_⟩
    intro b h
    exact Val.cmpu_bool_lessdef (Mem.valid_pointer m) _ c v1 v1' v2 v2' b
      (fun b ofs => Mem.valid_pointer_extends _ _ _ _ ME) LD1 LD2 h
  have CMPLU : ∀ c, Cminor.eval_binop (.Ocmplu c) v1 v2 m = some v →
      ∃ v', Cminor.eval_binop (.Ocmplu c) v1' v2' m' = some v' ∧ Val.lessdef v v' := by
    intro c A
    simp only [Cminor.eval_binop, Val.cmplu] at A ⊢
    cases C : Val.cmplu_bool (Mem.valid_pointer m) c v1 v2 with
    | none => rw [C] at A; cases A
    | some b =>
      rw [C] at A
      cases A
      rw [Val.cmplu_bool_lessdef (Mem.valid_pointer m) (Mem.valid_pointer m') c v1 v1' v2 v2' b
        (fun b ofs => Mem.valid_pointer_extends _ _ _ _ ME) LD1 LD2 C]
      exact ⟨_, rfl, Val.lessdef_refl _⟩
  cases op
  case Ocmpu c => exact CMPU c EV
  case Ocmplu c => exact CMPLU c EV
  all_goals exact X

/-! # Semantic preservation for instruction selection. -/

/-- Relationship between the local environments. -/
def env_lessdef (e1 e2 : Cminor.env) : Prop :=
  ∀ id v1, (e1 ! id) = some v1 → ∃ v2, (e2 ! id) = some v2 ∧ Val.lessdef v1 v2

theorem set_var_lessdef :
    ∀ e1 e2 id v1 v2,
    env_lessdef e1 e2 → Val.lessdef v1 v2 →
    env_lessdef (PTree.set id v1 e1) (PTree.set id v2 e2) := by
  intro e1 e2 id v1 v2 H H0 id0 v hv
  by_cases hz : id0 = 0
  · subst hz; rw [PTree.get_zero] at hv; cases hv
  rw [Maps.PTree.gsspec _ (Nat.pos_of_ne_zero hz)] at hv ⊢
  by_cases he : id0 = id
  · simp only [he, if_true] at hv ⊢
    cases hv
    exact ⟨v2, rfl, H0⟩
  · simp only [he, if_false] at hv ⊢
    exact H id0 v hv

theorem set_optvar_lessdef :
    ∀ e1 e2 optid v1 v2,
    env_lessdef e1 e2 → Val.lessdef v1 v2 →
    env_lessdef (Cminor.set_optvar optid v1 e1) (Cminor.set_optvar optid v2 e2) := by
  intro e1 e2 optid v1 v2 H H0
  cases optid with
  | none => exact H
  | some id => exact set_var_lessdef _ _ _ _ _ H H0

theorem set_params_lessdef :
    ∀ il vl1 vl2,
    Val.lessdef_list vl1 vl2 →
    env_lessdef (Cminor.set_params vl1 il) (Cminor.set_params vl2 il) := by
  intro il
  induction il with
  | nil =>
    intro vl1 vl2 _ id v h
    simp only [Cminor.set_params] at h
    rw [Maps.PTree.gempty] at h
    cases h
  | cons a il IH =>
    intro vl1 vl2 H
    cases H with
    | lessdef_list_nil => exact set_var_lessdef _ _ _ _ _ (IH _ _ .lessdef_list_nil) (Val.lessdef_refl _)
    | lessdef_list_cons h1 h2 => exact set_var_lessdef _ _ _ _ _ (IH _ _ h2) h1

theorem set_locals_lessdef :
    ∀ e1 e2, env_lessdef e1 e2 →
    ∀ il, env_lessdef (Cminor.set_locals il e1) (Cminor.set_locals il e2) := by
  intro e1 e2 H il
  induction il with
  | nil => exact H
  | cons a il IH => exact set_var_lessdef _ _ _ _ _ IH (Val.lessdef_refl _)

/-! Semantic preservation for expressions. -/

section EXPRESSIONS

variable (cunit : Cminor.program)

variable (hf : helper_functions)

variable (LINK : linkorder cunit prog)

variable (HF : helper_functions_declared cunit hf)

-- Lean: Rocq's extraction `Parameter symbol_is_relocatable` (CONVENTIONS §4): the lemmas
-- hold for every predicate, in particular for the one `sel_program` uses.
variable (relocatable : ident → Bool)

include TRANSF LINK HF in
theorem sel_expr_correct :
    ∀ sp e m a v,
    Cminor.eval_expr ge sp e m a v →
    ∀ e' le m',
    env_lessdef e e' → Mem.«extends» m m' →
    ∃ v', eval_expr S tge sp e' m' le (sel_expr hf relocatable a) v' ∧ Val.lessdef v v' := by
  intro sp e m a v H
  induction H with
  | eval_Evar id v H =>
    intro e' le m' H0 H1
    obtain ⟨v', A, B⟩ := H0 _ _ H
    exact ⟨v', .eval_Evar le id v' A, B⟩
  | eval_Econst cst v H =>
    intro e' le m' H0 H1
    cases cst <;> simp only [Cminor.eval_constant, Option.some.injEq] at H <;> subst H
    · exact ⟨_, .eval_Eop le _ .Enil [] _ (.eval_Enil le) rfl, Val.lessdef_refl _⟩
    · exact ⟨_, .eval_Eop le _ .Enil [] _ (.eval_Enil le) rfl, Val.lessdef_refl _⟩
    · exact ⟨_, .eval_Eop le _ .Enil [] _ (.eval_Enil le) rfl, Val.lessdef_refl _⟩
    · exact ⟨_, SelectLongproof.eval_longconst (prog := tprog) (sp := sp) (e := e') (m := m') (S := S)
        le _, Val.lessdef_refl _⟩
    · rename_i id ofs
      have E : Genv.symbol_address ge id ofs = Genv.symbol_address tge id ofs := by
        unfold Genv.symbol_address; rw [symbols_preserved TRANSF]
      rw [E]
      exact SelectOpproof.eval_addrsymbol tge sp e' m' S relocatable le id ofs
    · exact SelectOpproof.eval_addrstack tge sp e' m' S le _
  | eval_Eunop op a1 v1 v H H0 IH =>
    intro e' le m' H1 H2
    obtain ⟨v1', A, B⟩ := IH e' le m' H1 H2
    obtain ⟨v', C, D⟩ := eval_unop_lessdef _ _ _ _ H0 B
    obtain ⟨v'', E, F⟩ := eval_sel_unop TRANSF S cunit hf LINK HF sp e' m' _ _ _ _ _ A C
    exact ⟨v'', E, Val.lessdef_trans _ _ _ D F⟩
  | eval_Ebinop op a1 a2 v1 v2 v H H0 H1 IH1 IH2 =>
    intro e' le m' H2 H3
    obtain ⟨v1', A, B⟩ := IH1 e' le m' H2 H3
    obtain ⟨v2', C, D⟩ := IH2 e' le m' H2 H3
    obtain ⟨v', E, F⟩ := eval_binop_lessdef _ _ _ _ _ _ _ _ H1 B D H3
    obtain ⟨v'', P, Q⟩ := eval_sel_binop S hf sp e' m' _ _ _ _ _ _ _ A C E
    exact ⟨v'', P, Val.lessdef_trans _ _ _ F Q⟩
  | eval_Eload chunk addr vaddr v H H0 IH =>
    intro e' le m' H1 H2
    obtain ⟨vaddr', A, B⟩ := IH e' le m' H1 H2
    obtain ⟨v', C, D⟩ := Mem.loadv_extends _ _ _ _ _ _ H2 H0 B
    exact ⟨v', eval_load S sp e' m' _ _ _ _ _ A C, D⟩

include TRANSF LINK HF in
theorem sel_exprlist_correct :
    ∀ sp e m a v,
    Cminor.eval_exprlist ge sp e m a v →
    ∀ e' le m',
    env_lessdef e e' → Mem.«extends» m m' →
    ∃ v', eval_exprlist S tge sp e' m' le (sel_exprlist hf relocatable a) v' ∧ Val.lessdef_list v v' := by
  intro sp e m a v H
  induction H with
  | eval_Enil => intro e' le m' _ _; exact ⟨[], .eval_Enil le, .lessdef_list_nil⟩
  | eval_Econs a1 al v1 vl H _ IH =>
    intro e' le m' H1 H2
    obtain ⟨v1', A, B⟩ := sel_expr_correct TRANSF S cunit hf LINK HF relocatable _ _ _ _ _ H e' le m' H1 H2
    obtain ⟨vl', C, D⟩ := IH e' le m' H1 H2
    exact ⟨v1' :: vl', .eval_Econs le _ _ _ _ A C, .lessdef_list_cons B D⟩

include TRANSF LINK HF in
theorem sel_select_expr_correct :
    ∀ ty cond a1 a2 sp e m vcond v1 v2 b e' m' le,
    SelectOp.select_supported ty = true →
    Cminor.eval_expr ge sp e m cond vcond →
    Cminor.eval_expr ge sp e m a1 v1 →
    Cminor.eval_expr ge sp e m a2 v2 →
    Val.bool_of_val vcond b →
    env_lessdef e e' → Mem.«extends» m m' →
    ∃ v', eval_expr S tge sp e' m' le (sel_select_expr hf relocatable ty cond a1 a2) v'
          ∧ Val.lessdef (Val.select (some b) v1 v2 ty) v' := by
  intro ty cond a1 a2 sp e m vcond v1 v2 b e' m' le H H0 H1 H2 H3 H4 H5
  show ∃ v', eval_expr S tge sp e' m' le
    (match condition_of_expr (sel_expr hf relocatable cond) with
     | (test, args) => SelectOp.select ty test args (sel_expr hf relocatable a1)
                         (sel_expr hf relocatable a2)) v' ∧ _
  rcases C : condition_of_expr (sel_expr hf relocatable cond) with ⟨cnd, args⟩
  obtain ⟨vcond', EVC, LDC⟩ := sel_expr_correct TRANSF S cunit hf LINK HF relocatable _ _ _ _ _ H0 e' le m' H4 H5
  obtain ⟨v1', EV1, LD1⟩ := sel_expr_correct TRANSF S cunit hf LINK HF relocatable _ _ _ _ _ H1 e' le m' H4 H5
  obtain ⟨v2', EV2, LD2⟩ := sel_expr_correct TRANSF S cunit hf LINK HF relocatable _ _ _ _ _ H2 e' le m' H4 H5
  have B : Val.bool_of_val vcond' b := by
    cases H3; cases LDC; exact .bool_of_val_int _
  obtain ⟨vargs', EVARGS, EVCOND⟩ := eval_condition_of_expr S sp e' m' _ le vcond' b EVC B
  rw [C] at EVARGS EVCOND
  obtain ⟨v', X, Y⟩ := SelectOpproof.eval_select tge sp e' m' S le ty cnd args vargs'
    (sel_expr hf relocatable a1) v1' (sel_expr hf relocatable a2) v2' H EVARGS EV1 EV2
  simp only at EVCOND
  rw [EVCOND] at Y
  exact ⟨v', X, Val.lessdef_trans _ _ _ (Val.normalize_lessdef _ _ ty (by cases b <;> assumption)) Y⟩

include TRANSF LINK HF in
theorem sel_builtin_arg_correct :
    ∀ sp e e' m m' a v c,
    env_lessdef e e' → Mem.«extends» m m' →
    Cminor.eval_expr ge sp e m a v →
    ∃ v',
       CminorSel.eval_builtin_arg S tge sp e' m' (sel_builtin_arg hf relocatable a c) v'
    ∧ Val.lessdef v v' := by
  intro sp e e' m m' a v c H H0 H1
  obtain ⟨v1, A, B⟩ := sel_expr_correct TRANSF S cunit hf LINK HF relocatable _ _ _ _ _ H1 e' [] m' H H0
  refine ⟨v1, ?_, B⟩
  dsimp only [sel_builtin_arg]
  split
  · exact SelectOpproof.eval_builtin_arg tge sp e' m' S _ _ A
  · exact .eval_BA _ _ A

include TRANSF LINK HF in
theorem sel_builtin_args_correct :
    ∀ sp e e' m m',
    env_lessdef e e' → Mem.«extends» m m' →
    ∀ al vl,
    Cminor.eval_exprlist ge sp e m al vl →
    ∀ cl,
    ∃ vl',
       list_forall2 (CminorSel.eval_builtin_arg S tge sp e' m')
                    (sel_builtin_args hf relocatable al cl)
                    vl'
    ∧ Val.lessdef_list vl vl' := by
  intro sp e e' m m' H H0 al vl H1
  induction H1 with
  | eval_Enil => intro cl; exact ⟨[], .list_forall2_nil, .lessdef_list_nil⟩
  | eval_Econs a1 al v1 vl H2 _ IH =>
    intro cl
    obtain ⟨v1', A, B⟩ := sel_builtin_arg_correct TRANSF S cunit hf LINK HF relocatable _ _ _ _ _ _ _
      (cl.head?.getD .OK_default) H H0 H2
    obtain ⟨vl', C, D⟩ := IH cl.tail
    exact ⟨v1' :: vl', .list_forall2_cons _ _ _ _ A C, .lessdef_list_cons B D⟩

theorem sel_builtin_res_correct :
    ∀ oid v e v' e',
    env_lessdef e e' → Val.lessdef v v' →
    env_lessdef (Cminor.set_optvar oid v e) (set_builtin_res (sel_builtin_res oid) v' e') := by
  intro oid v e v' e' H H0
  cases oid with
  | none => exact H
  | some id => exact set_var_lessdef _ _ _ _ _ H H0

include TRANSF LINK HF hS in
theorem sel_builtin_default_correct :
    ∀ optid ef al sp e1 m1 vl t v m2 e1' m1' f k,
    Cminor.eval_exprlist ge sp e1 m1 al vl →
    Events.external_call S ef ge vl m1 t v m2 →
    env_lessdef e1 e1' → Mem.«extends» m1 m1' →
    ∃ e2' m2',
       Smallstep.plus (CminorSel.step S) tge (.State f (sel_builtin_default hf relocatable optid ef al) k sp e1' m1')
                   t (.State f .Sskip k sp e2' m2')
    ∧ env_lessdef (Cminor.set_optvar optid v e1) e2'
    ∧ Mem.«extends» m2 m2' := by
  intro optid ef al sp e1 m1 vl t v m2 e1' m1' f k H H0 H1 H2
  obtain ⟨vl', A, B⟩ := sel_builtin_args_correct TRANSF S cunit hf LINK HF relocatable _ _ _ _ _ H1 H2 _ _ H
    (Machregs.builtin_constraints ef)
  obtain ⟨v', m2', D, E, F⟩ := external_call_mem_extends' S hS H0 H2 B
  refine ⟨_, m2', Smallstep.plus_one _ _ _ _ (.step_builtin f _ ef _ k sp e1' m1' vl' t v' m2' A ?_),
    sel_builtin_res_correct _ _ _ _ _ H1 E, F⟩
  rw [senv_preserved_eq TRANSF]
  exact D

include TRANSF LINK HF hS in
theorem sel_builtin_correct :
    ∀ optid ef al sp e1 m1 vl t v m2 e1' m1' f k,
    Cminor.eval_exprlist ge sp e1 m1 al vl →
    Events.external_call S ef ge vl m1 t v m2 →
    env_lessdef e1 e1' → Mem.«extends» m1 m1' →
    ∃ e2' m2',
       Smallstep.plus (CminorSel.step S) tge (.State f (sel_builtin hf relocatable optid ef al) k sp e1' m1')
                   t (.State f .Sskip k sp e2' m2')
    ∧ env_lessdef (Cminor.set_optvar optid v e1) e2'
    ∧ Mem.«extends» m2 m2' := by
  intro optid ef al sp e1 m1 vl t v m2 e1' m1' f k H H0 H1 H2
  have DFL := sel_builtin_default_correct TRANSF S hS cunit hf LINK HF relocatable optid ef al sp e1 m1 vl t v m2
    e1' m1' f k H H0 H1 H2
  obtain ⟨vl', A, B⟩ := sel_exprlist_correct TRANSF S cunit hf LINK HF relocatable _ _ _ _ _ H e1' [] m1' H1 H2
  obtain ⟨v', m2', D, E, F⟩ := external_call_mem_extends' S hS H0 H2 B
  unfold sel_builtin
  cases ef
  case EF_builtin name sg =>
    simp only
    cases LKUP : Builtins.lookup_builtin_function name sg with
    | none => exact DFL
    | some bf =>
      simp only
      have D' := D
      simp only [Events.external_call, Events.builtin_or_external_sem, LKUP] at D'
      cases D' with
      | known_builtin_sem_intro _ _ hsem =>
      cases optid with
      | some id =>
        simp only
        cases SKB : sel_known_builtin bf (sel_exprlist hf relocatable al) with
        | none => exact DFL
        | some a =>
          simp only
          obtain ⟨v'', U, V⟩ := eval_sel_known_builtin S sp e1' m1' _ _ _ _ _ _ SKB A hsem
          exact ⟨_, m1', Smallstep.plus_one _ _ _ _ (.step_assign f id a k sp e1' m1' v'' U),
            set_var_lessdef _ _ _ _ _ H1 (Val.lessdef_trans _ _ _ E V), F⟩
      | none =>
        exact ⟨e1', m1', Smallstep.plus_two _ _ _ _ _ _ _ (.step_seq f .Sskip .Sskip k sp e1' m1')
          (.step_skip_seq f .Sskip k sp e1' m1') (by simp), H1, F⟩
  all_goals exact DFL


variable (prog) in
/-- If-conversion -/
abbrev eventually := Smallstep.eventually (Cminor.step S) Cminor.final_state ge

theorem eventually_step : ∀ f s k sp e m n P,
    (∀ t S', Cminor.step S ge (.State f s k sp e m) t S' → t = Events.E0 ∧ eventually prog S n S' P) →
    eventually prog S (n + 1) (.State f s k sp e m) P := by
  intro f s k sp e m n P H
  exact Smallstep.eventually_later' Cminor.final_state (fun r FS => by cases FS) H

-- Lean: the sequence case of `classify_stmt_sound` (Rocq's assertion `ESEQ`).
private theorem eventually_seq {s1 s2 : Cminor.stmt} {f : Cminor.function} {sp : val}
    {e e' e'' : Cminor.env} {m : Mem.mem} {n1 n2 : Nat}
    (H : ∀ k, eventually prog S n1 (.State f s1 k sp e m) (Eq (.State f .Sskip k sp e' m)))
    (H0 : ∀ k, eventually prog S n2 (.State f s2 k sp e' m) (Eq (.State f .Sskip k sp e'' m))) :
    ∀ k, eventually prog S (n1 + (n2 + 1) + 1)
      (.State f (.Sseq s1 s2) k sp e m) (Eq (.State f .Sskip k sp e'' m)) := by
  intro k
  apply eventually_step
  intro t S' ST
  cases ST
  refine ⟨rfl, Smallstep.eventually_trans Cminor.final_state _ _ _ _ _ _ (H (.Kseq s2 k)) ?_⟩
  intro S' EQ
  subst EQ
  apply eventually_step
  intro t S' ST
  cases ST with
  | step_skip_seq => exact ⟨rfl, H0 k⟩
  | step_skip_call _ _ _ _ _ _ h => exact absurd h (by simp [Cminor.is_call_cont])

theorem classify_stmt_sound :
    ∀ s,
    match classify_stmt s with
    | .SCskip =>
        ∃ n, ∀ f k sp e m,
        eventually prog S n (.State f s k sp e m) (Eq (.State f .Sskip k sp e m))
    | .SCassign id a =>
        ∃ n, ∀ f k sp e m v,
        Cminor.eval_expr ge sp e m a v →
        eventually prog S n (.State f s k sp e m) (Eq (.State f .Sskip k sp (PTree.set id v e) m))
    | .SCother => True := by
  intro s
  induction s with
  | Sskip => exact ⟨0, fun f k sp e m => .eventually_now rfl⟩
  | Sassign i e =>
    have BASE : ∃ n, ∀ f k sp e0 m v,
        Cminor.eval_expr ge sp e0 m e v →
        eventually prog S n (.State f (.Sassign i e) k sp e0 m)
          (Eq (.State f .Sskip k sp (PTree.set i v e0) m)) := by
      refine ⟨1, ?_⟩
      intro f k sp e0 m v H
      apply eventually_step
      intro t S' H0
      cases H0 with
      | step_assign _ _ _ _ _ _ _ v0 H9 =>
        have := Cminor.eval_expr_determ _ _ _ _ _ _ H _ H9
        subst this
        exact ⟨rfl, .eventually_now rfl⟩
    cases e with
    | Evar i0 =>
      by_cases heq : i = i0
      · subst heq
        simp only [classify_stmt, ↓reduceIte]
        refine ⟨1, ?_⟩
        intro f k sp e0 m
        apply eventually_step
        intro t S' H
        cases H with
        | step_assign _ _ _ _ _ _ _ v H9 =>
          cases H9 with
          | eval_Evar _ _ H9 =>
            rw [Maps.PTree.gsident _ _ _ H9]
            exact ⟨rfl, .eventually_now rfl⟩
      · simpa [classify_stmt, heq] using BASE
    | Econst _ | Eunop _ _ | Ebinop _ _ _ | Eload _ _ => simpa [classify_stmt] using BASE
  | Sbuiltin o ef args =>
    cases o with
    | some id => simp [classify_stmt]
    | none =>
      cases ef <;> try { simp [classify_stmt] }
      case EF_debug kind txt targs =>
        simp only [classify_stmt]
        refine ⟨1, ?_⟩
        intro f k sp e m
        apply eventually_step
        intro t S' H
        cases H with
        | step_builtin _ _ _ _ _ _ _ _ vargs t vres m' _ H11 =>
          cases H11
          exact ⟨rfl, .eventually_now rfl⟩
  | Sseq s1 s2 IHs1 IHs2 =>
    cases C1 : classify_stmt s1 with
    | SCskip =>
      rw [C1] at IHs1
      obtain ⟨n1, E1⟩ := IHs1
      cases C2 : classify_stmt s2 with
      | SCskip =>
        rw [C2] at IHs2
        obtain ⟨n2, E2⟩ := IHs2
        simp only [classify_stmt, C1, C2]
        exact ⟨_, fun f k sp e m => eventually_seq S (fun k => E1 f k sp e m) (fun k => E2 f k sp e m) k⟩
      | SCassign id a =>
        rw [C2] at IHs2
        obtain ⟨n2, E2⟩ := IHs2
        simp only [classify_stmt, C1, C2]
        exact ⟨_, fun f k sp e m v H =>
          eventually_seq S (fun k => E1 f k sp e m) (fun k => E2 f k sp e m v H) k⟩
      | SCother => simp [classify_stmt, C1, C2]
    | SCassign id a =>
      rw [C1] at IHs1
      obtain ⟨n1, E1⟩ := IHs1
      cases C2 : classify_stmt s2 with
      | SCskip =>
        rw [C2] at IHs2
        obtain ⟨n2, E2⟩ := IHs2
        simp only [classify_stmt, C1, C2]
        exact ⟨_, fun f k sp e m v H =>
          eventually_seq S (fun k => E1 f k sp e m v H) (fun k => E2 f k sp _ m) k⟩
      | SCassign _ _ | SCother => simp [classify_stmt, C1, C2]
    | SCother =>
      cases C2 : classify_stmt s2 <;> simp [classify_stmt, C1, C2]
  | _ => simp [classify_stmt]

theorem classify_stmt_wt :
    ∀ env tyret id a s,
    classify_stmt s = .SCassign id a →
    wt_stmt env tyret s →
    wt_expr env a (env id) := by
  intro env tyret id a s CL WT
  induction s with
  | Sassign dst e =>
    cases e with
    | Evar i0 =>
      by_cases heq : dst = i0
      · simp [classify_stmt, heq] at CL
      · simp [classify_stmt, heq] at CL
        obtain ⟨rfl, rfl⟩ := CL
        cases WT
        assumption
    | Econst _ | Eunop _ _ | Ebinop _ _ _ | Eload _ _ =>
      simp [classify_stmt] at CL
      obtain ⟨rfl, rfl⟩ := CL
      cases WT
      assumption
  | Sbuiltin o ef args =>
    cases o <;> cases ef <;> simp [classify_stmt] at CL
  | Sseq s1 s2 IHs1 IHs2 =>
    cases WT with
    | wt_Sseq W1 W2 =>
      cases C1 : classify_stmt s1 with
      | SCskip =>
        cases C2 : classify_stmt s2 with
        | SCassign id' a' =>
          simp [classify_stmt, C1, C2] at CL
          obtain ⟨rfl, rfl⟩ := CL
          exact IHs2 C2 W2
        | SCskip | SCother => simp [classify_stmt, C1, C2] at CL
      | SCassign id' a' =>
        cases C2 : classify_stmt s2 with
        | SCskip =>
          simp [classify_stmt, C1, C2] at CL
          obtain ⟨rfl, rfl⟩ := CL
          exact IHs1 C1 W1
        | SCassign _ _ | SCother => simp [classify_stmt, C1, C2] at CL
      | SCother =>
        cases C2 : classify_stmt s2 <;> simp [classify_stmt, C1, C2] at CL
  | _ => simp [classify_stmt] at CL

include TRANSF LINK HF in
theorem if_conversion_base_correct :
    ∀ f env cond id ifso ifnot kont s e ty vb b sp m tf tk e' m',
    if_conversion_base if_conversion_heuristic hf relocatable (Cminortyping.known_id f) env cond id
        ifso ifnot kont = some s →
    def_env f e → wt_env env e →
    env id = ty →
    wt_expr env ifso ty →
    wt_expr env ifnot ty →
    Cminor.eval_expr ge sp e m cond vb → Val.bool_of_val vb b →
    env_lessdef e e' → Mem.«extends» m m' →
    ∃ v1 v2 v',
       Cminor.eval_expr ge sp e m ifso v1
    ∧ Cminor.eval_expr ge sp e m ifnot v2
    ∧ Val.lessdef (if b then v1 else v2) v'
    ∧ CminorSel.step S tge (.State tf s tk sp e' m')
             Events.E0 (.State tf .Sskip tk sp (PTree.set id v' e') m') := by
  intro f env cond id ifso ifnot kont s e ty vb b sp m tf tk e' m' H H0 H1 H2 H3 H4 H5 H6 H7 H8
  simp only [Selection.if_conversion_base] at H
  rw [H2] at H
  split at H
  · rename_i C
    cases H
    simp only [Bool.and_eq_true] at C
    obtain ⟨⟨⟨⟨SUP, _⟩, SAFE1⟩, SAFE2⟩, _⟩ := C
    obtain ⟨v1, EV1⟩ := eval_safe_expr ge f sp e m ifso H0 SAFE1
    obtain ⟨v2, EV2⟩ := eval_safe_expr ge f sp e m ifnot H0 SAFE2
    have TY1 : Val.has_type v1 ty := wt_eval_expr env sp e m ifso v1 EV1 ty H3 H1
    have TY2 : Val.has_type v2 ty := wt_eval_expr env sp e m ifnot v2 EV2 ty H4 H1
    obtain ⟨v', EV, LD⟩ := sel_select_expr_correct TRANSF S cunit hf LINK HF relocatable ty cond ifso ifnot
      sp e m vb v1 v2 b e' m' [] SUP H5 EV1 EV2 H6 H7 H8
    simp only [Val.select] at LD
    rw [Val.normalize_idem _ _ (by cases b <;> assumption)] at LD
    exact ⟨v1, v2, v', EV1, EV2, LD, .step_assign tf id _ tk sp e' m' v' EV⟩
  · cases H

include TRANSF LINK HF in
theorem if_conversion_correct :
    ∀ f env tyret cond ifso ifnot kont s vb b k f' k' sp e m e' m',
    if_conversion if_conversion_heuristic hf relocatable (Cminortyping.known_id f) env cond ifso
        ifnot kont = some s →
    def_env f e → wt_env env e →
    wt_stmt env tyret ifso →
    wt_stmt env tyret ifnot →
    Cminor.eval_expr ge sp e m cond vb → Val.bool_of_val vb b →
    env_lessdef e e' → Mem.«extends» m m' →
    let s0 := if b then ifso else ifnot
    ∃ n e1 e1',
       CminorSel.step S tge (.State f' s k' sp e' m') Events.E0 (.State f' .Sskip k' sp e1' m')
    ∧ eventually prog S n (.State f s0 k sp e m) (Eq (.State f .Sskip k sp e1 m))
    ∧ env_lessdef e1 e1' := by
  intro f env tyret cond ifso ifnot kont s vb b k f' k' sp e m e' m' IFC DE WTE WT1 WT2 EVC BOV ELD MEXT
  simp only
  have BASE := if_conversion_base_correct TRANSF S cunit hf LINK HF relocatable f env cond
  have CS1 := classify_stmt_sound (prog := prog) S ifso
  have CS2 := classify_stmt_sound (prog := prog) S ifnot
  cases IFSO : classify_stmt ifso with
  | SCskip =>
    rw [IFSO] at CS1
    obtain ⟨n1, EV1⟩ := CS1
    cases IFNOT : classify_stmt ifnot with
    | SCskip => simp [Selection.if_conversion, IFSO, IFNOT] at IFC
    | SCassign id a =>
      rw [IFNOT] at CS2
      obtain ⟨n2, EV2⟩ := CS2
      have IFC' : if_conversion_base if_conversion_heuristic hf relocatable
          (Cminortyping.known_id f) env cond id (.Evar id) a kont
          = some s := by
        simpa [Selection.if_conversion, IFSO, IFNOT] using IFC
      obtain ⟨v1, v2, v', E1, E2, VLD, STEP⟩ := BASE id (.Evar id) a kont s e (env id) vb b sp m f' k' e' m'
        IFC' DE WTE rfl .wt_Evar (classify_stmt_wt env tyret id a ifnot IFNOT WT2) EVC BOV ELD MEXT
      refine ⟨if b then n1 else n2, PTree.set id (if b then v1 else v2) e, PTree.set id v' e', STEP, ?_,
        set_var_lessdef _ _ _ _ _ ELD VLD⟩
      cases b
      · exact EV2 f k sp e m v2 E2
      · cases E1 with
        | eval_Evar _ _ H => simpa [Maps.PTree.gsident _ _ _ H] using EV1 f k sp e m
    | SCother => simp [Selection.if_conversion, IFSO, IFNOT] at IFC
  | SCassign id a =>
    rw [IFSO] at CS1
    obtain ⟨n1, EV1⟩ := CS1
    cases IFNOT : classify_stmt ifnot with
    | SCskip =>
      rw [IFNOT] at CS2
      obtain ⟨n2, EV2⟩ := CS2
      have IFC' : if_conversion_base if_conversion_heuristic hf relocatable
          (Cminortyping.known_id f) env cond id a (.Evar id) kont
          = some s := by
        simpa [Selection.if_conversion, IFSO, IFNOT] using IFC
      obtain ⟨v1, v2, v', E1, E2, VLD, STEP⟩ := BASE id a (.Evar id) kont s e (env id) vb b sp m f' k' e' m'
        IFC' DE WTE rfl (classify_stmt_wt env tyret id a ifso IFSO WT1) .wt_Evar EVC BOV ELD MEXT
      refine ⟨if b then n1 else n2, PTree.set id (if b then v1 else v2) e, PTree.set id v' e', STEP, ?_,
        set_var_lessdef _ _ _ _ _ ELD VLD⟩
      cases b
      · cases E2 with
        | eval_Evar _ _ H => simpa [Maps.PTree.gsident _ _ _ H] using EV2 f k sp e m
      · exact EV1 f k sp e m v1 E1
    | SCassign id0 a0 =>
      rw [IFNOT] at CS2
      obtain ⟨n2, EV2⟩ := CS2
      simp only [Selection.if_conversion, IFSO, IFNOT] at IFC
      split at IFC
      · rename_i hid
        subst hid
        obtain ⟨v1, v2, v', E1, E2, VLD, STEP⟩ := BASE id a a0 kont s e (env id) vb b sp m f' k' e' m'
          IFC DE WTE rfl (classify_stmt_wt env tyret id a ifso IFSO WT1)
          (classify_stmt_wt env tyret id a0 ifnot IFNOT WT2) EVC BOV ELD MEXT
        refine ⟨if b then n1 else n2, PTree.set id (if b then v1 else v2) e, PTree.set id v' e', STEP, ?_,
          set_var_lessdef _ _ _ _ _ ELD VLD⟩
        cases b
        · exact EV2 f k sp e m v2 E2
        · exact EV1 f k sp e m v1 E1
      · cases IFC
    | SCother => simp [Selection.if_conversion, IFSO, IFNOT] at IFC
  | SCother =>
    cases IFNOT : classify_stmt ifnot <;> simp [Selection.if_conversion, IFSO, IFNOT] at IFC

end EXPRESSIONS

-- Lean: the selection functions take Rocq's extraction parameter `symbol_is_relocatable` explicitly
-- (CONVENTIONS §4); `sel_stmt (prog_defmap cunit)` and `sel_function (prog_defmap cunit)`
-- are taken with the predicate `programSymbolIsRelocatable cunit` that `sel_program` passes for the
-- unit `cunit` (as `match_fundef`). The section variable `prog` is the first, explicit parameter
-- (`match_cont prog compile_switch if_conversion_heuristic cunit hf ki env k k'` reads Rocq's
-- `match_cont cunit hf ki env k k'`).
variable (prog compile_switch if_conversion_heuristic) in
mutual

/-- Semantic preservation for functions and statements. -/
inductive match_cont : Cminor.program → helper_functions → known_idents → typenv → Cminor.cont →
    CminorSel.cont → Prop where
  | match_cont_seq {cunit hf ki env s kont s' k k'} :
      sel_stmt compile_switch if_conversion_heuristic hf
          (Selection.programSymbolIsRelocatable cunit) (prog_defmap cunit) ki env s kont
        = .OK s' →
      match_cont cunit hf ki env k k' →
      match_cont cunit hf ki env (.Kseq s k) (.Kseq s' k')
  | match_cont_block {cunit hf ki env k k'} :
      match_cont cunit hf ki env k k' →
      match_cont cunit hf ki env (.Kblock k) (.Kblock k')
  | match_cont_other {cunit hf ki env k k'} :
      match_call_cont k k' →
      match_cont cunit hf ki env k k'

inductive match_call_cont : Cminor.cont → CminorSel.cont → Prop where
  | match_cont_stop :
      match_call_cont .Kstop .Kstop
  | match_cont_call {cunit hf env id f sp e k f' e' k'} :
      linkorder cunit prog →
      helper_functions_declared cunit hf →
      sel_function compile_switch if_conversion_heuristic
          (Selection.programSymbolIsRelocatable cunit) (prog_defmap cunit) hf f = .OK f' →
      type_function f = .OK env →
      match_cont cunit hf (known_id f) env k k' →
      env_lessdef e e' →
      match_call_cont (.Kcall id f sp e k) (.Kcall id f' sp e' k')

end

export match_cont (match_cont_seq match_cont_block match_cont_other)
export match_call_cont (match_cont_stop match_cont_call)

variable (prog compile_switch if_conversion_heuristic) in
inductive match_states : Cminor.state → CminorSel.state → Prop where
  | match_state {cunit hf f f' s kont k s' k' sp e m e' m' env}
        (LINK : linkorder cunit prog)
        (HF : helper_functions_declared cunit hf)
        (TF : sel_function compile_switch if_conversion_heuristic
            (Selection.programSymbolIsRelocatable cunit) (prog_defmap cunit) hf f = .OK f')
        (TYF : type_function f = .OK env)
        (TS : sel_stmt compile_switch if_conversion_heuristic hf
            (Selection.programSymbolIsRelocatable cunit) (prog_defmap cunit)
          (known_id f) env s kont = .OK s')
        (MC : match_cont prog compile_switch if_conversion_heuristic cunit hf (known_id f) env k k')
        (LD : env_lessdef e e')
        (ME : Mem.«extends» m m') :
      match_states
        (.State f s k sp e m)
        (.State f' s' k' sp e' m')
  | match_callstate {cunit f f' args args' k k' m m'}
        (LINK : linkorder cunit prog)
        (TF : match_fundef compile_switch if_conversion_heuristic cunit f f')
        (MC : match_call_cont prog compile_switch if_conversion_heuristic k k')
        (LD : Val.lessdef_list args args')
        (ME : Mem.«extends» m m') :
      match_states
        (.Callstate f args k m)
        (.Callstate f' args' k' m')
  | match_returnstate {v v' k k' m m'}
        (MC : match_call_cont prog compile_switch if_conversion_heuristic k k')
        (LD : Val.lessdef v v')
        (ME : Mem.«extends» m m') :
      match_states
        (.Returnstate v k m)
        (.Returnstate v' k' m')
  | match_builtin_1 {cunit hf ef args optid f sp e k m al f' e' k' m' env}
        (LINK : linkorder cunit prog)
        (HF : helper_functions_declared cunit hf)
        (TF : sel_function compile_switch if_conversion_heuristic
            (Selection.programSymbolIsRelocatable cunit) (prog_defmap cunit) hf f = .OK f')
        (TYF : type_function f = .OK env)
        (MC : match_cont prog compile_switch if_conversion_heuristic cunit hf (known_id f) env k k')
        (EA : Cminor.eval_exprlist ge sp e m al args)
        (LDE : env_lessdef e e')
        (ME : Mem.«extends» m m') :
      match_states
        (.Callstate (.External ef) args (.Kcall optid f sp e k) m)
        (.State f' (sel_builtin hf (Selection.programSymbolIsRelocatable cunit) optid ef al) k' sp e' m')
  | match_builtin_2 {cunit hf v v' optid f sp e k m f' e' m' k' env}
        (LINK : linkorder cunit prog)
        (HF : helper_functions_declared cunit hf)
        (TF : sel_function compile_switch if_conversion_heuristic
            (Selection.programSymbolIsRelocatable cunit) (prog_defmap cunit) hf f = .OK f')
        (TYF : type_function f = .OK env)
        (MC : match_cont prog compile_switch if_conversion_heuristic cunit hf (known_id f) env k k')
        (LDV : Val.lessdef v v')
        (LDE : env_lessdef (Cminor.set_optvar optid v e) e')
        (ME : Mem.«extends» m m') :
      match_states
        (.Returnstate v (.Kcall optid f sp e k) m)
        (.State f' .Sskip k' sp e' m')

export match_states (match_state match_callstate match_returnstate match_builtin_1 match_builtin_2)

theorem match_states_skip : ∀ cunit hf f f' k k' sp e m e' m' env
        (LINK : linkorder cunit prog)
        (HF : helper_functions_declared cunit hf)
        (TF : sel_function compile_switch if_conversion_heuristic
            (Selection.programSymbolIsRelocatable cunit) (prog_defmap cunit) hf f = .OK f')
        (TYF : type_function f = .OK env)
        (MC : match_cont prog compile_switch if_conversion_heuristic cunit hf (known_id f) env k k')
        (LD : env_lessdef e e')
        (ME : Mem.«extends» m m'),
    match_states prog compile_switch if_conversion_heuristic (.State f .Sskip k sp e m)
        (.State f' .Sskip k' sp e' m') := by
  intro cunit hf f f' k k' sp e m e' m' env LINK HF TF TYF MC LD ME
  exact .match_state (kont := .Sskip) LINK HF TF TYF rfl MC LD ME

theorem call_cont_commut :
    ∀ cunit hf ki env k k',
    match_cont prog compile_switch if_conversion_heuristic cunit hf ki env k k' →
    match_call_cont prog compile_switch if_conversion_heuristic (Cminor.call_cont k)
        (CminorSel.call_cont k') := by
  intro cunit hf ki env k k' H
  refine match_cont.rec (prog := prog)
    (motive_1 := fun _ _ _ _ k k' _ => match_call_cont prog compile_switch if_conversion_heuristic
        (Cminor.call_cont k) (CminorSel.call_cont k'))
    (motive_2 := fun k k' _ => match_call_cont prog compile_switch if_conversion_heuristic
        (Cminor.call_cont k) (CminorSel.call_cont k'))
    (fun _ _ ih => ih) (fun _ ih => ih) (fun _ ih => ih) .match_cont_stop
    (fun h1 h2 h3 h4 h5 h6 _ => .match_cont_call h1 h2 h3 h4 h5 h6) H

theorem match_is_call_cont :
    ∀ cunit hf ki env k k',
    match_cont prog compile_switch if_conversion_heuristic cunit ki env hf k k' →
        Cminor.is_call_cont k →
    match_call_cont prog compile_switch if_conversion_heuristic k k' ∧
        CminorSel.is_call_cont k' := by
  intro cunit hf ki env k k' H H0
  cases H with
  | match_cont_seq => simp [Cminor.is_call_cont] at H0
  | match_cont_block => simp [Cminor.is_call_cont] at H0
  | match_cont_other H =>
    refine ⟨H, ?_⟩
    cases H <;> trivial

def nolabel (s : Cminor.stmt) : Prop :=
  ∀ lbl k, Cminor.find_label lbl s k = none

def nolabel' (s : CminorSel.stmt) : Prop :=
  ∀ lbl k, CminorSel.find_label lbl s k = none

theorem classify_stmt_nolabel :
    ∀ s, classify_stmt s ≠ .SCother → nolabel s := by
  intro s DIFF
  induction s with
  | Sskip | Sassign | Sstore | Scall | Stailcall | Sbuiltin | Sexit | Sswitch | Sreturn | Sgoto =>
    intro lbl k
    simp [Cminor.find_label]
  | Sseq s1 s2 IHs1 IHs2 =>
    simp only [classify_stmt] at DIFF
    cases C1 : classify_stmt s1 <;> cases C2 : classify_stmt s2 <;> simp only [C1, C2] at DIFF
    all_goals
      first
      | exact (DIFF rfl).elim
      | (intro lbl k
         simp only [Cminor.find_label]
         rw [IHs1 (by simp [C1])]
         exact IHs2 (by simp [C2]) lbl k)
  | Sifthenelse | Sloop | Sblock | Slabel => exact (DIFF rfl).elim

theorem if_conversion_base_nolabel :
    ∀ (hf : helper_functions) (relocatable : ident → Bool) ki env a id a1 a2 kont s,
    if_conversion_base if_conversion_heuristic hf relocatable ki env a id a1 a2 kont = some s →
    nolabel' s := by
  intro hf relocatable ki env a id a1 a2 kont s H
  simp only [Selection.if_conversion_base] at H
  split at H
  · cases H
    intro lbl k
    rfl
  · cases H

theorem if_conversion_nolabel :
    ∀ (hf : helper_functions) (relocatable : ident → Bool) ki env a s1 s2 kont s,
    if_conversion if_conversion_heuristic hf relocatable ki env a s1 s2 kont = some s →
    nolabel s1 ∧ nolabel s2 ∧ nolabel' s := by
  intro hf relocatable ki env a s1 s2 kont s H
  have CL : classify_stmt s1 ≠ .SCother ∧ classify_stmt s2 ≠ .SCother := by
    unfold Selection.if_conversion at H
    split at H <;> simp_all
  refine ⟨classify_stmt_nolabel _ CL.1, classify_stmt_nolabel _ CL.2, ?_⟩
  unfold Selection.if_conversion at H
  split at H <;> try cases H
  · exact if_conversion_base_nolabel _ _ _ _ _ _ _ _ _ _ H
  · exact if_conversion_base_nolabel _ _ _ _ _ _ _ _ _ _ H
  · split at H
    · exact if_conversion_base_nolabel _ _ _ _ _ _ _ _ _ _ H
    · cases H

theorem sel_builtin_nolabel :
    ∀ (hf : helper_functions) (relocatable : ident → Bool) optid ef args,
    nolabel' (sel_builtin hf relocatable optid ef args) := by
  intro hf relocatable optid ef args lbl k
  unfold sel_builtin
  cases ef <;> simp [Selection.sel_builtin_default, CminorSel.find_label]
  case EF_builtin name sg =>
    cases Builtins.lookup_builtin_function name sg <;> cases optid <;>
      simp [Selection.sel_builtin_default, Selection.Sno_op, CminorSel.find_label]
    case some.some bf id =>
      cases sel_known_builtin bf (sel_exprlist hf relocatable args) <;>
        simp [Selection.sel_builtin_default, CminorSel.find_label]

-- Lean: the conclusion of `find_label_commut`, as a predicate (for the induction).
private abbrev find_label_match (cunit : Cminor.program) (hf : helper_functions) (ki : known_idents)
    (env : typenv) (lbl : Cminor.label) (s : Cminor.stmt) (k : Cminor.cont) (s' : CminorSel.stmt)
    (k' : CminorSel.cont) : Prop :=
  match Cminor.find_label lbl s k, CminorSel.find_label lbl s' k' with
  | none, none => True
  | some (s1, k1), some (s1', k1') => ∃ kont1,
      sel_stmt compile_switch if_conversion_heuristic hf
          (Selection.programSymbolIsRelocatable cunit) (prog_defmap cunit) ki env s1 kont1
        = .OK s1' ∧ match_cont prog compile_switch if_conversion_heuristic cunit hf ki env k1 k1'
  | _, _ => False

theorem find_label_commut :
    ∀ cunit hf ki env lbl s kont k s' k',
    match_cont prog compile_switch if_conversion_heuristic cunit hf ki env k k' →
    sel_stmt compile_switch if_conversion_heuristic hf (Selection.programSymbolIsRelocatable cunit)
        (prog_defmap cunit) ki env s kont = .OK s' →
    match Cminor.find_label lbl s k, CminorSel.find_label lbl s' k' with
    | none, none => True
    | some (s1, k1), some (s1', k1') => ∃ kont1,
        sel_stmt compile_switch if_conversion_heuristic hf
            (Selection.programSymbolIsRelocatable cunit) (prog_defmap cunit) ki env s1 kont1
          = .OK s1' ∧ match_cont prog compile_switch if_conversion_heuristic cunit hf ki env k1 k1'
    | _, _ => False := by
  intro cunit hf ki env lbl s
  show ∀ kont k s' k', _ → _ → find_label_match (prog := prog) cunit hf ki env lbl s k s' k'
  induction s with
  | Sseq s1 s2 IHs1 IHs2 =>
    intro kont k s' k' MC SE
    obtain ⟨x, EQ, SE⟩ := Errors.bind_inversion _ _ _ SE
    obtain ⟨x0, EQ1, SE⟩ := Errors.bind_inversion _ _ _ SE
    cases SE
    have X := IHs1 x (.Kseq s2 k) x0 (.Kseq x k') (.match_cont_seq EQ MC) EQ1
    unfold find_label_match at X ⊢
    simp only [Cminor.find_label, CminorSel.find_label]
    cases hsrc : Cminor.find_label lbl s1 (.Kseq s2 k) <;>
      cases htgt : CminorSel.find_label lbl x0 (.Kseq x k') <;>
      simp only [hsrc, htgt] at X ⊢
    all_goals
      first
      | exact IHs2 kont k x k' MC EQ
      | exact X
      | exact X.elim
  | Sifthenelse a s1 s2 IHs1 IHs2 =>
    intro kont k s' k' MC SE
    simp only [Selection.sel_stmt] at SE
    cases IFC : if_conversion if_conversion_heuristic hf
        (Selection.programSymbolIsRelocatable cunit) ki env a s1 s2 kont with
    | some s =>
      rw [IFC] at SE
      cases SE
      obtain ⟨A, B, C⟩ := if_conversion_nolabel _ _ _ _ _ _ _ _ _ IFC
      unfold find_label_match
      simp only [Cminor.find_label, A lbl k, B lbl k, C lbl k']
    | none =>
      rw [IFC] at SE
      obtain ⟨x, EQ, SE⟩ := Errors.bind_inversion _ _ _ SE
      obtain ⟨x0, EQ1, SE⟩ := Errors.bind_inversion _ _ _ SE
      cases SE
      have X := IHs1 kont k x k' MC EQ
      unfold find_label_match at X ⊢
      simp only [Cminor.find_label, CminorSel.find_label]
      cases hsrc : Cminor.find_label lbl s1 k <;>
        cases htgt : CminorSel.find_label lbl x k' <;>
        simp only [hsrc, htgt] at X ⊢
      all_goals
        first
        | exact IHs2 kont k x0 k' MC EQ1
        | exact X
        | exact X.elim
  | Sloop s IHs =>
    intro kont k s' k' MC SE
    obtain ⟨x, EQ, SE⟩ := Errors.bind_inversion _ _ _ SE
    cases SE
    have LOOP : sel_stmt compile_switch if_conversion_heuristic hf
        (Selection.programSymbolIsRelocatable cunit) (prog_defmap cunit) ki env
        (.Sloop s) .Sskip = .OK (.Sloop x) := by
      simp [Selection.sel_stmt, EQ, bind, Errors.bind, pure]
    simpa only [find_label_match, Cminor.find_label, CminorSel.find_label] using
      IHs .Sskip (.Kseq (.Sloop s) k) x (.Kseq (.Sloop x) k') (.match_cont_seq LOOP MC) EQ
  | Sblock s IHs =>
    intro kont k s' k' MC SE
    obtain ⟨x, EQ, SE⟩ := Errors.bind_inversion _ _ _ SE
    cases SE
    simpa only [find_label_match, Cminor.find_label, CminorSel.find_label] using
      IHs kont (.Kblock k) x (.Kblock k') (.match_cont_block MC) EQ
  | Slabel l s IHs =>
    intro kont k s' k' MC SE
    obtain ⟨x, EQ, SE⟩ := Errors.bind_inversion _ _ _ SE
    cases SE
    by_cases heq : lbl = l
    · subst heq
      simp only [find_label_match, Cminor.find_label, CminorSel.find_label, beq_self_eq_true, if_true,
        ↓reduceIte]
      exact ⟨kont, EQ, MC⟩
    · simpa [find_label_match, Cminor.find_label, CminorSel.find_label, heq] using IHs kont k x k' MC EQ
  | Sbuiltin optid ef args =>
    intro kont k s' k' MC SE
    simp only [Selection.sel_stmt, Errors.res.OK.injEq] at SE
    subst SE
    unfold find_label_match
    simp [Cminor.find_label, sel_builtin_nolabel hf _ optid ef args lbl k']
  | Scall optid sg a bl =>
    intro kont k s' k' MC SE
    simp only [Selection.sel_stmt, Errors.res.OK.injEq] at SE
    subst SE
    unfold find_label_match
    simp only [Cminor.find_label]
    cases classify_call (prog_defmap cunit) a <;> simp only
    · simp [CminorSel.find_label]
    · simp [CminorSel.find_label]
    · rw [sel_builtin_nolabel hf _ optid _ bl lbl k']
      trivial
  | Sstore chunk a1 a2 =>
    intro kont k s' k' MC SE
    simp only [Selection.sel_stmt, Errors.res.OK.injEq] at SE
    subst SE
    unfold find_label_match
    simp only [Cminor.find_label]
    unfold Selection.storeWith
    cases SelectOp.addressingWith (Selection.programSymbolIsRelocatable cunit) chunk
      (sel_expr hf (Selection.programSymbolIsRelocatable cunit) a1)
    trivial
  | Stailcall sg a bl =>
    intro kont k s' k' MC SE
    simp only [Selection.sel_stmt, Errors.res.OK.injEq] at SE
    subst SE
    unfold find_label_match
    simp only [Cminor.find_label]
    cases classify_call (prog_defmap cunit) a <;> simp [CminorSel.find_label]
  | Sswitch b a cases dfl =>
    intro kont k s' k' MC SE
    cases b <;> simp only [Selection.sel_stmt] at SE
    all_goals split at SE
    all_goals (cases SE <;> trivial)
  | Sreturn o =>
    intro kont k s' k' MC SE
    cases o <;> simp only [Selection.sel_stmt, Errors.res.OK.injEq] at SE
    all_goals cases SE
    all_goals trivial
  | Sskip | Sassign | Sexit | Sgoto =>
    intro kont k s' k' MC SE
    simp only [Selection.sel_stmt, Errors.res.OK.injEq] at SE
    cases SE
    trivial

/-- The simulation diagram -/
def measure (s : Cminor.state) : Nat :=
  match s with
  | .Callstate _ _ _ _ => 0
  | .State _ _ _ _ _ _ => 1
  | .Returnstate _ _ _ => 2

-- Lean: Rocq's `monadInv TF` on `sel_function`: the selected body and the fields of `f'`.
private theorem sel_function_inv {relocatable : ident → Bool} {dm : PTree.t Selection.globdef}
    {hf : helper_functions} {f : Cminor.function} {f' : CminorSel.function} {env : typenv}
    (TF : sel_function compile_switch if_conversion_heuristic relocatable dm hf f = .OK f')
        (TYF : type_function f = .OK env) :
    ∃ body, sel_stmt compile_switch if_conversion_heuristic hf relocatable dm (known_id f) env
        f.fn_body .Sskip = .OK body ∧
      f' = { fn_sig := f.fn_sig, fn_params := f.fn_params, fn_vars := f.fn_vars,
             fn_stackspace := f.fn_stackspace, fn_body := body } := by
  unfold sel_function at TF
  obtain ⟨env', EQ, TF⟩ := Errors.bind_inversion _ _ _ TF
  rw [TYF] at EQ
  cases EQ
  obtain ⟨body, EQ1, TF⟩ := Errors.bind_inversion _ _ _ TF
  cases TF
  exact ⟨body, EQ1, rfl⟩

include TRANSF hS in
theorem sel_step_correct :
    ∀ S1 t S2, Cminor.step S ge S1 t S2 →
    ∀ T1, match_states prog compile_switch if_conversion_heuristic S1 T1 → wt_state S1 →
    (∃ T2, Smallstep.plus (CminorSel.step S) tge T1 t T2 ∧ match_states prog compile_switch
        if_conversion_heuristic S2 T2)
    ∨ (measure S2 < measure S1 ∧ t = Events.E0 ∧ match_states prog compile_switch
        if_conversion_heuristic S2 T1)
    ∨ (∃ T2 n, CminorSel.step S tge T1 t T2 ∧
        eventually prog S n S2
            (fun S3 => match_states prog compile_switch if_conversion_heuristic S3 T2)) := by
  intro S1 t S2 STEP T1 ME WTS
  cases STEP with
  | step_skip_seq f s k sp e m =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    simp only [Selection.sel_stmt] at TS
    cases TS
    cases MC with
    | match_cont_seq TS' MC' =>
      exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_skip_seq _ _ _ _ _ _),
        .match_state LINK HF TF TYF TS' MC' LD ME⟩
    | match_cont_other H => cases H
  | step_skip_block f k sp e m =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    simp only [Selection.sel_stmt] at TS
    cases TS
    cases MC with
    | match_cont_block MC' =>
      exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_skip_block _ _ _ _ _),
        match_states_skip _ _ _ _ _ _ _ _ _ _ _ _ LINK HF TF TYF MC' LD ME⟩
    | match_cont_other H => cases H
  | step_skip_call f k sp e m m'' H H0 =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    simp only [Selection.sel_stmt] at TS
    cases TS
    obtain ⟨m2', A, B⟩ := Mem.free_parallel_extends _ _ _ _ _ _ ME H0
    obtain ⟨MC', ICC⟩ := match_is_call_cont _ _ _ _ _ _ MC H
    refine .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_skip_call _ _ _ _ _ m2' ICC ?_),
      .match_returnstate MC' (Val.lessdef_refl _) B⟩
    rw [stackspace_function_translated _ _ _ _ _ TF]
    exact A
  | step_assign f id a k sp e m v H =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    simp only [Selection.sel_stmt] at TS
    cases TS
    obtain ⟨v', A, B⟩ := sel_expr_correct TRANSF S _ _ LINK HF _ _ _ _ _ _ H _ [] _ LD ME
    exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_assign _ _ _ _ _ _ _ v' A),
      match_states_skip _ _ _ _ _ _ _ _ _ _ _ _ LINK HF TF TYF MC (set_var_lessdef _ _ _ _ _ LD B) ME⟩
  | step_store f chunk addr a k sp e m vaddr v m'' H H0 H1 =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    simp only [Selection.sel_stmt] at TS
    cases TS
    obtain ⟨vaddr', A, B⟩ := sel_expr_correct TRANSF S _ _ LINK HF _ _ _ _ _ _ H _ [] _ LD ME
    obtain ⟨v', C, D⟩ := sel_expr_correct TRANSF S _ _ LINK HF _ _ _ _ _ _ H0 _ [] _ LD ME
    obtain ⟨m2', P, Q⟩ := Mem.storev_extends _ _ _ _ _ _ _ _ ME H1 B
      D
    exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (eval_store S _ _ _ _ _ _ _ _ _ _ _ A C P),
      match_states_skip _ _ _ _ _ _ _ _ _ _ _ _ LINK HF TF TYF MC LD Q⟩
  | step_call f optid sig a bl k sp e m vf vargs fd H H0 H1 H2 =>
    cases ME with
    | @match_state cunit hf _ f' _ kont _ _ k' _ _ _ e' m' env LINK HF TF TYF TS MC LD ME =>
    have CC := classify_call_correct cunit sp e m a vf fd LINK H H1
    simp only [Selection.sel_stmt] at TS
    rcases hcc : classify_call (prog_defmap cunit) a with _ | id | ef <;> rw [hcc] at CC TS <;> cases TS
    · obtain ⟨vf', A, B⟩ := sel_expr_correct TRANSF S _ _ LINK HF _ _ _ _ _ _ H e' [] m' LD ME
      obtain ⟨vargs', C, D⟩ := sel_exprlist_correct TRANSF S _ _ LINK HF _ _ _ _ _ _ H0 e' [] m' LD ME
      obtain ⟨cunit', fd', U, V, W⟩ := functions_translated TRANSF _ _ _ H1 B
      refine .inl ⟨_, Smallstep.plus_one _ _ _ _
        (.step_call _ _ _ _ _ _ _ _ _ vf' vargs' fd' (.eval_eos_e _ _ _ A) C U ?_),
        .match_callstate W V (.match_cont_call LINK HF TF TYF MC LD) D ME⟩
      rw [sig_function_translated _ _ _ V]
      exact H2
    · obtain ⟨b, U, V⟩ := CC
      subst V
      obtain ⟨vargs', C, D⟩ := sel_exprlist_correct TRANSF S _ _ LINK HF _ _ _ _ _ _ H0 e' [] m' LD ME
      obtain ⟨cunit', fd', X, Y, Z⟩ := functions_translated TRANSF _ _ _ H1 (Val.lessdef_refl _)
      refine .inl ⟨_, Smallstep.plus_one _ _ _ _
        (.step_call _ _ _ _ _ _ _ _ _ _ vargs' fd' (.eval_eos_s _ id b ?_) C X ?_),
        .match_callstate Z Y (.match_cont_call LINK HF TF TYF MC LD) D ME⟩
      · rw [symbols_preserved TRANSF]; exact U
      · rw [sig_function_translated _ _ _ Y]; exact H2
    · subst CC
      exact .inr (.inl ⟨by simp [measure], rfl, .match_builtin_1 LINK HF TF TYF MC H0 LD ME⟩)
  | step_tailcall f sig a bl k sp e m vf vargs fd m'' H H0 H1 H2 H3 =>
    cases ME with
    | @match_state cunit hf _ f' _ kont _ _ k' _ _ _ e' m' env LINK HF TF TYF TS MC LD ME =>
    obtain ⟨m2', P, Q⟩ := Mem.free_parallel_extends _ _ _ _ _ _ ME H3
    rw [← stackspace_function_translated _ _ _ _ _ TF] at P
    obtain ⟨vf', A, B⟩ := sel_expr_correct TRANSF S _ _ LINK HF _ _ _ _ _ _ H e' [] m' LD ME
    obtain ⟨vargs', C, D⟩ := sel_exprlist_correct TRANSF S _ _ LINK HF _ _ _ _ _ _ H0 e' [] m' LD ME
    obtain ⟨cunit', fd', E, F, G⟩ := functions_translated TRANSF _ _ _ H1 B
    have SIG : CminorSel.funsig fd' = sig := by rw [sig_function_translated _ _ _ F]; exact H2
    have CC := classify_call_correct cunit _ e m a vf fd LINK H H1
    simp only [Selection.sel_stmt] at TS
    refine .inl ⟨_, Smallstep.plus_one _ _ _ _ ?_,
      .match_callstate G F (call_cont_commut _ _ _ _ _ _ MC) D Q⟩
    rcases hcc : classify_call (prog_defmap cunit) a with _ | id | ef <;> rw [hcc] at CC TS <;> cases TS
    · exact .step_tailcall _ _ _ _ _ _ _ _ vf' vargs' fd' _ (.eval_eos_e _ _ _ A) C E SIG P
    · obtain ⟨b, U, V⟩ := CC
      subst V
      cases B
      exact .step_tailcall _ _ _ _ _ _ _ _ _ vargs' fd' _
        (.eval_eos_s _ id b (by rw [symbols_preserved TRANSF]; exact U)) C E SIG P
    · exact .step_tailcall _ _ _ _ _ _ _ _ vf' vargs' fd' _ (.eval_eos_e _ _ _ A) C E SIG P
  | step_builtin f optid ef bl k sp e m vargs t vres m'' H H0 =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    simp only [Selection.sel_stmt] at TS
    cases TS
    obtain ⟨e2', m2', P, Q, R⟩ := sel_builtin_correct TRANSF S hS _ _ LINK HF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      H H0 LD ME
    exact .inl ⟨_, P, match_states_skip _ _ _ _ _ _ _ _ _ _ _ _ LINK HF TF TYF MC Q R⟩
  | step_seq f s1 s2 k sp e m =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    obtain ⟨x, EQ, TS⟩ := Errors.bind_inversion _ _ _ TS
    obtain ⟨x0, EQ1, TS⟩ := Errors.bind_inversion _ _ _ TS
    cases TS
    exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_seq _ _ _ _ _ _ _),
      .match_state LINK HF TF TYF EQ1 (.match_cont_seq EQ MC) LD ME⟩
  | step_ifthenelse f a s1 s2 k sp e m v b H H0 =>
    cases ME with
    | @match_state cunit hf _ f' _ kont _ _ k' _ _ _ e' m' env LINK HF TF TYF TS MC LD ME =>
    simp only [Selection.sel_stmt] at TS
    cases IFC : if_conversion if_conversion_heuristic hf
        (Selection.programSymbolIsRelocatable cunit) (known_id f) env a s1 s2 kont with
    | some s =>
      rw [IFC] at TS
      cases TS
      cases WTS with
      | @wt_normal_state _ _ _ _ _ _ env0 WT_FN WT_STMT WT_CONT WT_ENV DEF_ENV =>
      cases WT_FN with
      | wt_function_intro TYF0 _ _ =>
      rw [TYF] at TYF0
      cases TYF0
      cases WT_STMT with
      | wt_Sifthenelse _ W1 W2 =>
      obtain ⟨n, e1, e1', A, B, C⟩ := if_conversion_correct TRANSF S cunit hf LINK HF _ f env _ a s1 s2 kont _
        v b k f' k' sp e m e' m' IFC DEF_ENV WT_ENV W1 W2 H H0 LD ME
      refine .inr (.inr ⟨_, n, A, Smallstep.eventually_implies Cminor.final_state _ _ _ _ _ B ?_⟩)
      intro S3 EQ
      subst EQ
      exact match_states_skip _ _ _ _ _ _ _ _ _ _ _ _ LINK HF TF TYF MC C ME
    | none =>
      rw [IFC] at TS
      obtain ⟨x, EQ, TS⟩ := Errors.bind_inversion _ _ _ TS
      obtain ⟨x0, EQ1, TS⟩ := Errors.bind_inversion _ _ _ TS
      cases TS
      obtain ⟨v', A, B⟩ := sel_expr_correct TRANSF S _ _ LINK HF _ _ _ _ _ _ H e' [] m' LD ME
      have BV : Val.bool_of_val v' b := by cases H0; cases B; exact .bool_of_val_int _
      refine .inl ⟨.State f' (if b then x else x0) k' sp e' m', Smallstep.plus_one _ _ _ _
        (.step_ifthenelse _ _ _ _ _ _ _ _ b (eval_condexpr_of_expr S _ _ _ _ _ _ _ A BV)), ?_⟩
      cases b
      · exact .match_state LINK HF TF TYF EQ1 MC LD ME
      · exact .match_state LINK HF TF TYF EQ MC LD ME
  | step_loop f s k sp e m =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    obtain ⟨x, EQ, TS⟩ := Errors.bind_inversion _ _ _ TS
    cases TS
    refine .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_loop _ _ _ _ _ _),
      .match_state LINK HF TF TYF EQ (.match_cont_seq (kont := .Sskip) ?_ MC) LD ME⟩
    simp [Selection.sel_stmt, EQ, bind, Errors.bind, pure]
  | step_block f s k sp e m =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    obtain ⟨x, EQ, TS⟩ := Errors.bind_inversion _ _ _ TS
    cases TS
    exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_block _ _ _ _ _ _),
      .match_state LINK HF TF TYF EQ (.match_cont_block MC) LD ME⟩
  | step_exit_seq f n s k sp e m =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    simp only [Selection.sel_stmt] at TS
    cases TS
    cases MC with
    | match_cont_seq TS' MC' =>
      exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_exit_seq _ _ _ _ _ _ _),
        .match_state (kont := .Sskip) LINK HF TF TYF rfl MC' LD ME⟩
    | match_cont_other H => cases H
  | step_exit_block_0 f k sp e m =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    simp only [Selection.sel_stmt] at TS
    cases TS
    cases MC with
    | match_cont_block MC' =>
      exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_exit_block_0 _ _ _ _ _),
        match_states_skip _ _ _ _ _ _ _ _ _ _ _ _ LINK HF TF TYF MC' LD ME⟩
    | match_cont_other H => cases H
  | step_exit_block_S f n k sp e m =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    simp only [Selection.sel_stmt] at TS
    cases TS
    cases MC with
    | match_cont_block MC' =>
      exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_exit_block_S _ _ _ _ _ _),
        .match_state (kont := .Sskip) LINK HF TF TYF rfl MC' LD ME⟩
    | match_cont_other H => cases H
  | step_switch f islong a cases default k sp e m v n H H0 =>
    cases ME with
    | @match_state cunit hf _ f' _ kont _ _ k' _ _ _ e' m' env LINK HF TF TYF TS MC LD ME =>
    obtain ⟨v', A, B⟩ := sel_expr_correct TRANSF S _ _ LINK HF _ _ _ _ _ _ H e' [] m' LD ME
    cases H0 with
    | switch_argument_32 i =>
      simp only [Selection.sel_stmt] at TS
      split at TS
      · rename_i VALID
        cases TS
        cases B
        exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_switch _ _ _ _ _ _ _
          (sel_switch_int_correct S default cases _ sp e' m' i _ [] VALID A)),
          .match_state (kont := .Sskip) LINK HF TF TYF rfl MC LD ME⟩
      · cases TS
    | switch_argument_64 i =>
      simp only [Selection.sel_stmt] at TS
      split at TS
      · rename_i VALID
        cases TS
        cases B
        exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_switch _ _ _ _ _ _ _
          (sel_switch_long_correct S default cases _ sp e' m' i _ [] VALID A)),
          .match_state (kont := .Sskip) LINK HF TF TYF rfl MC LD ME⟩
      · cases TS
  | step_return_0 f k sp e m m'' H =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    simp only [Selection.sel_stmt] at TS
    cases TS
    obtain ⟨m2', P, Q⟩ := Mem.free_parallel_extends _ _ _ _ _ _ ME H
    rw [← stackspace_function_translated _ _ _ _ _ TF] at P
    exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_return_0 _ _ _ _ _ _ P),
      .match_returnstate (call_cont_commut _ _ _ _ _ _ MC) (Val.lessdef_refl _) Q⟩
  | step_return_1 f a k sp e m v m'' H H0 =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    simp only [Selection.sel_stmt] at TS
    cases TS
    obtain ⟨m2', P, Q⟩ := Mem.free_parallel_extends _ _ _ _ _ _ ME H0
    rw [← stackspace_function_translated _ _ _ _ _ TF] at P
    obtain ⟨v', A, B⟩ := sel_expr_correct TRANSF S _ _ LINK HF _ _ _ _ _ _ H _ [] _ LD ME
    exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_return_1 _ _ _ _ _ _ v' _ A P),
      .match_returnstate (call_cont_commut _ _ _ _ _ _ MC) B Q⟩
  | step_label f lbl s k sp e m =>
    cases ME with
    | match_state LINK HF TF TYF TS MC LD ME =>
    obtain ⟨x, EQ, TS⟩ := Errors.bind_inversion _ _ _ TS
    cases TS
    exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_label _ _ _ _ _ _ _),
      .match_state LINK HF TF TYF EQ MC LD ME⟩
  | step_goto f lbl k sp e m s'' k'' H =>
    cases ME with
    | @match_state cunit hf _ f' _ kont _ _ k' _ _ _ e' m' env LINK HF TF TYF TS MC LD ME =>
    simp only [Selection.sel_stmt] at TS
    cases TS
    obtain ⟨body, X, EQf⟩ := sel_function_inv TF TYF
    subst EQf
    have FL := find_label_commut cunit hf (known_id f) env lbl f.fn_body .Sskip (Cminor.call_cont k) body
      (CminorSel.call_cont k') (.match_cont_other (call_cont_commut _ _ _ _ _ _ MC)) X
    rw [H] at FL
    revert FL
    cases hfl : CminorSel.find_label lbl body (CminorSel.call_cont k') with
    | none => intro FL; exact FL.elim
    | some p =>
      obtain ⟨s''', k'''⟩ := p
      intro FL
      obtain ⟨cont1, P, Q⟩ := FL
      exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_goto _ _ _ _ _ _ s''' k''' hfl),
        .match_state LINK HF TF TYF P Q LD ME⟩
  | step_internal_function f vargs k m m'' sp e H H0 H1 =>
    cases ME with
    | match_callstate LINK TF MC LD ME =>
    obtain ⟨hf, HF, TF⟩ := TF
    obtain ⟨x, EQ, TF⟩ := Errors.bind_inversion _ _ _ TF
    cases TF
    have EQ' := EQ
    unfold sel_function at EQ'
    obtain ⟨env, TYF, EQ'⟩ := Errors.bind_inversion _ _ _ EQ'
    obtain ⟨body, X, EQf⟩ := sel_function_inv EQ TYF
    subst EQf
    subst H1
    obtain ⟨m2', A, B⟩ := Mem.alloc_extends _ _ _ _ _ _ _ _ ME H0 (_root_.Int.le_refl _)
      (_root_.Int.le_refl _)
    exact .inl ⟨_, Smallstep.plus_one _ _ _ _
      (.step_internal_function _ _ _ _ m2' sp _ (Val.has_argtype_list_lessdef _ _ _ H LD) A rfl),
      .match_state LINK HF EQ TYF X (.match_cont_other MC)
        (set_locals_lessdef _ _ (set_params_lessdef _ _ _ LD) _) B⟩
  | step_external_function ef vargs k m t vres m'' H =>
    cases ME with
    | match_callstate LINK TF MC LD ME =>
      obtain ⟨hf, HF, TF⟩ := TF
      cases TF
      obtain ⟨vres', m2, A, B, C⟩ := external_call_mem_extends' S hS H ME LD
      refine .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_external_function _ _ _ _ t vres' m2 ?_),
        .match_returnstate MC B C⟩
      rw [senv_preserved_eq TRANSF]
      exact A
    | match_builtin_1 LINK HF TF TYF MC EA LDE ME =>
      obtain ⟨e2', m2', P, Q, R⟩ := sel_builtin_correct TRANSF S hS _ _ LINK HF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        EA H LDE ME
      exact .inl ⟨_, P, .match_builtin_2 LINK HF TF TYF MC (Val.lessdef_refl _) Q R⟩
  | step_return v optid f sp e k m =>
    cases ME with
    | match_returnstate MC LD ME =>
      cases MC with
      | match_cont_call LINK HF TF TYF MC' LDE =>
        exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.step_return _ _ _ _ _ _ _),
          match_states_skip _ _ _ _ _ _ _ _ _ _ _ _ LINK HF TF TYF MC'
            (set_optvar_lessdef _ _ _ _ _ LDE LD) ME⟩
    | match_builtin_2 LINK HF TF TYF MC LDV LDE ME =>
      exact .inr (.inl ⟨by simp [measure], rfl,
        match_states_skip _ _ _ _ _ _ _ _ _ _ _ _ LINK HF TF TYF MC LDE ME⟩)

include TRANSF in
theorem sel_initial_states :
    ∀ S, Cminor.initial_state prog S →
    ∃ R, CminorSel.initial_state tprog R ∧ match_states prog compile_switch
        if_conversion_heuristic S R := by
  intro S0 H
  cases H with
  | initial_state_intro b f m0 H0 H1 H2 H3 =>
    obtain ⟨cu, f', A, B, C⟩ := function_ptr_translated TRANSF b f H2
    refine ⟨_, .initial_state_intro b f' m0 (Genv.init_mem_match TRANSF _ H0) ?_ A ?_,
      .match_callstate C B .match_cont_stop .lessdef_list_nil (Mem.extends_refl _)⟩
    · rw [match_program_main TRANSF, symbols_preserved TRANSF]; exact H1
    · rw [sig_function_translated _ _ _ B]; exact H3

theorem sel_final_states :
    ∀ S R r,
    match_states prog compile_switch if_conversion_heuristic S R → Cminor.final_state S r →
        CminorSel.final_state R r := by
  intro S0 R r H H0
  cases H0 with
  | final_state_intro r m =>
    cases H with
    | match_returnstate MC LD ME =>
      cases MC
      cases LD
      exact .final_state_intro _ _

include TRANSF hS in
theorem transf_program_correct :
    Smallstep.forward_simulation (Cminor.semantics S prog) (CminorSel.semantics S tprog) := by
  let MS := fun S T => match_states prog compile_switch if_conversion_heuristic S T ∧ wt_state S
  apply Smallstep.forward_simulation_eventually_star (Cminor.semantics S prog)
    (CminorSel.semantics S tprog) MS
  · exact (senv_preserved TRANSF).2.1
  · intro S INIT
    obtain ⟨T, P, Q⟩ := sel_initial_states TRANSF S INIT
    have W : wt_state S := wt_initial_state (wt_prog TRANSF) S INIT
    exact ⟨T, P, Q, W⟩
  · intro S T r ⟨M, W⟩ FIN
    exact sel_final_states S T r M FIN
  · intro S1 t S2 A T1 ⟨M, W1⟩
    have W2 : wt_state S2 := subject_reduction (wt_prog TRANSF) hS _ _ _ A W1
    rcases sel_step_correct TRANSF S hS S1 t S2 A T1 M W1 with
      ⟨T2, D, E⟩ | ⟨D, E, F⟩ | ⟨T2, n, D, E⟩
    · exact .inl ⟨T2, .inl D, E, W2⟩
    · subst t
      exact .inl ⟨T1, .inr ⟨Smallstep.star_refl _, D⟩, F, W2⟩
    · refine .inr ⟨n, T2, Smallstep.plus_one _ _ _ _ D, ?_⟩
      exact Smallstep.eventually_and_invariant Cminor.final_state _ wt_state n S2 _
        (fun s t s' hs hw => subject_reduction (wt_prog TRANSF) hS _ _ _ hs hw) E W2

end PRESERVATION

/-! ## Commutation with linking -/

instance TransfSelectionLink (compile_switch : Int → Nat → Switch.table → Switch.comptree)
    (if_conversion_heuristic :
      ident → Cminor.expr → Cminor.expr → Cminor.expr → typ → CminorSel.stmt → Bool) :
    TransfLink (match_prog compile_switch if_conversion_heuristic) where
  transf_link := by
    intro p1 p2 tp1 tp2 p H H0 H1
    obtain ⟨LO1, LO2⟩ := link_linkorder _ _ _ H
    refine link_match_program _ _ ?_ ?_ _ _ _ _ _ _ _ _ H H0 H1 LO1 LO2
    · intro ctx1 ctx2 f1 tf1 f2 tf2 f H2 H3 H4
      obtain ⟨hf1, A1, B1⟩ := H3
      obtain ⟨hf2, A2, B2⟩ := H4
      -- Rocq: Local Transparent Linker_fundef.
      change link_fundef _ _ = some f at H2
      cases f1 with
      | Internal f1 =>
        obtain ⟨x, EQ, E⟩ := Errors.bind_inversion _ _ _ B1
        cases E
        cases f2 with
        | Internal f2 => cases H2
        | External e =>
          cases B2
          cases e <;> simp [link_fundef] at H2
          subst H2
          exact ⟨Internal x, rfl, .inl ⟨hf1, A1, B1⟩⟩
      | External e =>
        cases B1
        cases f2 with
        | Internal f2 =>
          obtain ⟨x, EQ, E⟩ := Errors.bind_inversion _ _ _ B2
          cases E
          cases e <;> simp [link_fundef] at H2
          subst H2
          exact ⟨Internal x, rfl, .inr ⟨hf2, A2, B2⟩⟩
        | External e0 =>
          cases B2
          simp only [link_fundef] at H2
          split at H2
          · cases H2
            rename_i h
            subst h
            exact ⟨External e, by simp [Linking.link, link_fundef], .inl ⟨hf1, A1, rfl⟩⟩
          · cases H2
    · intro v1 tv1 v2 tv2 v L E1 E2
      subst E1 E2
      exact ⟨v, L, rfl⟩

end CompCert.Selectionproof

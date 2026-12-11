/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the GNU Lesser General Public License as        -/
/-  published by the Free Software Foundation, either version 2.1 of   -/
/-  the License, or  (at your option) any later version.               -/
/-  This file is also distributed under the terms of the               -/
/-  INRIA Non-Commercial License Agreement.                            -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.lib.Coqlib
import CompCert.common.Errors
import CompCert.lib.Maps
import CompCert.common.AST
import CompCert.common.Linking
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.lean.support.MapsPositive

-- Lean port of CompCert 3.17 common/Globalenvs.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Globalenvs

/-! Global environments are a component of the dynamic semantics of
  all languages involved in the compiler.  A global environment
  maps symbol names (names of functions and of global variables)
  to the corresponding memory addresses.  It also maps memory addresses
  of functions to the corresponding function descriptions.

  Global environments, along with the initial memory state at the beginning
  of program execution, are built from the program of interest, as follows:
- A distinct memory address is assigned to each function of the program.
  These function addresses use negative numbers to distinguish them from
  addresses of memory blocks.  The associations of function name to function
  address and function address to function description are recorded in
  the global environment.
- For each global variable, a memory block is allocated and associated to
  the name of the variable.

  These operations reflect (at a high level of abstraction) what takes
  place during program linking and program loading in a real operating
  system. -/

-- Rocq: From Coq Require Import Recdef Zwf.
-- Rocq: Require Import Axioms Coqlib Errors Maps AST Linking.
-- Rocq: Require Import Integers Floats Values Memory.
open CompCert.Coqlib CompCert.Errors CompCert.Maps CompCert.AST CompCert.Linking CompCert.Integers
  CompCert.Floats CompCert.Values
open CompCert.Memtype CompCert.Memdata

-- Rocq: Declare Scope pair_scope.
-- Rocq: Notation "s #1" := (fst s) (at level 9, format "s '#1'") : pair_scope.
-- Rocq: Notation "s #2" := (snd s) (at level 9, format "s '#2'") : pair_scope.
-- Lean: `s#1`, `s#2` are written `s.1`, `s.2`.
-- Rocq: Local Open Scope pair_scope.
-- Rocq: Local Open Scope error_monad_scope.

-- Rocq: Set Implicit Arguments.

-- Lean: `h` is used by the termination proof only.
set_option linter.unusedVariables false in
/-- Auxiliary function for initialization of global variables. -/
def store_zeros (m : Mem.mem) (b : Values.block) (p : Int) (n : Int) : Option Mem.mem :=
  if h : n ≤ 0 then some m else
    match Mem.store Mint8unsigned m b p Values.Vzero with
    | some m' => store_zeros m' b (p + 1) (n - 1)
    | none => none
termination_by n.toNat
decreasing_by omega

/- To avoid useless definitions of inductors in extracted code. -/
-- Rocq: Local Unset Elimination Schemes.
-- Rocq: Local Unset Case Analysis Schemes.

/-! # Symbol environments -/

/-! Symbol environments are a restricted view of global environments,
  focusing on symbol names and their associated blocks.  They do not
  contain mappings from blocks to function or variable definitions. -/

namespace Senv

structure t : Type where
  mksenv ::
  /- Operations -/
  find_symbol : ident → Option Values.block
  public_symbol : ident → Bool
  invert_symbol : Values.block → Option ident
  block_is_volatile : Values.block → Bool
  nextblock : Values.block
  /- Properties -/
  find_symbol_injective :
    ∀ id1 id2 b, find_symbol id1 = some b → find_symbol id2 = some b → id1 = id2
  invert_find_symbol :
    ∀ id b, invert_symbol b = some id → find_symbol id = some b
  find_invert_symbol :
    ∀ id b, find_symbol id = some b → invert_symbol b = some id
  public_symbol_exists :
    ∀ id, public_symbol id = true → ∃ b, find_symbol id = some b
  find_symbol_below :
    ∀ id b, find_symbol id = some b → Plt b nextblock
  block_is_volatile_below :
    ∀ b, block_is_volatile b = true → Plt b nextblock
export t (mksenv find_symbol public_symbol invert_symbol block_is_volatile nextblock
  find_symbol_injective invert_find_symbol find_invert_symbol public_symbol_exists
  find_symbol_below block_is_volatile_below)

/-- Lean: the properties of Rocq's `Senv.t` record (its proof fields), as a predicate. Since
decision M6 every symbol environment satisfies it (`Senv.wf`); kept because the external-call
hypotheses of `compileCorrect` (`lean/support/ExtSpecHypotheses`, pinned) take it as a premise. -/
structure Wf (se : t) : Prop where
  find_symbol_injective :
    ∀ id1 id2 b, find_symbol se id1 = some b → find_symbol se id2 = some b → id1 = id2
  invert_find_symbol :
    ∀ id b, invert_symbol se b = some id → find_symbol se id = some b
  find_invert_symbol :
    ∀ id b, find_symbol se id = some b → invert_symbol se b = some id
  public_symbol_exists :
    ∀ id, public_symbol se id = true → ∃ b, find_symbol se id = some b
  find_symbol_below :
    ∀ id b, find_symbol se id = some b → Plt b (nextblock se)
  block_is_volatile_below :
    ∀ b, block_is_volatile se b = true → Plt b (nextblock se)

/-- Lean: every symbol environment is well formed (its proof fields, decision M6). -/
theorem wf (se : t) : Wf se :=
  ⟨se.find_symbol_injective, se.invert_find_symbol, se.find_invert_symbol,
   se.public_symbol_exists, se.find_symbol_below, se.block_is_volatile_below⟩

def symbol_address (ge : t) (id : ident) (ofs : ptrofs) : Values.val :=
  match find_symbol ge id with
  | some b => .Vptr b ofs
  | none => .Vundef

theorem shift_symbol_address :
    ∀ ge id ofs delta,
    symbol_address ge id (Ptrofs.add ofs delta) = Values.Val.offset_ptr (symbol_address ge id ofs) delta := by
  intro ge id ofs delta
  unfold symbol_address Values.Val.offset_ptr; cases find_symbol ge id <;> rfl

theorem shift_symbol_address_32 :
    ∀ ge id ofs n,
    Archi.ptr64 = false →
    symbol_address ge id (Ptrofs.add ofs (Ptrofs.of_int n)) =
      Values.Val.add (symbol_address ge id ofs) (.Vint n) := by
  intro ge id ofs n H
  simp [Archi.ptr64] at H

theorem shift_symbol_address_64 :
    ∀ ge id ofs n,
    Archi.ptr64 = true →
    symbol_address ge id (Ptrofs.add ofs (Ptrofs.of_int64 n)) =
      Values.Val.addl (symbol_address ge id ofs) (.Vlong n) := by
  intro ge id ofs n H
  unfold symbol_address
  cases find_symbol ge id with
  | some b => simp [Values.Val.addl, H]
  | none => rfl

def equiv (se1 se2 : t) : Prop :=
     (∀ id, find_symbol se2 id = find_symbol se1 id)
  ∧ (∀ id, public_symbol se2 id = public_symbol se1 id)
  ∧ (∀ b, block_is_volatile se2 b = block_is_volatile se1 b)

end Senv

namespace Genv

/-! # Global environments -/

section GENV

variable {F : Type}  /- The type of function descriptions -/
variable {V : Type}  /- The type of information attached to variables -/

/-- The type of global environments. -/
structure t (F V : Type) : Type where
  mkgenv ::
  genv_public : List ident              /- which symbol names are public -/
  genv_symb : PTree.t Values.block             /- mapping symbol -> block -/
  genv_defs : PTree.t (globdef F V)     /- mapping block -> definition -/
  genv_next : Values.block                     /- next symbol pointer -/
  genv_symb_range : ∀ id b, PTree.get id genv_symb = some b → Plt b genv_next
  genv_defs_range : ∀ b g, PTree.get b genv_defs = some g → Plt b genv_next
  genv_vars_inj : ∀ id1 id2 b,
    PTree.get id1 genv_symb = some b → PTree.get id2 genv_symb = some b → id1 = id2
export t (mkgenv genv_public genv_symb genv_defs genv_next genv_symb_range genv_defs_range
  genv_vars_inj)

/-! ## Lookup functions -/

/-- `find_symbol ge id` returns the block associated with the given name, if any -/
@[inline] def find_symbol (ge : t F V) (id : ident) : Option Values.block :=
  PTree.get id ge.genv_symb

/-- `symbol_address ge id ofs` returns a pointer into the block associated
  with `id`, at byte offset `ofs`.  `Vundef` is returned if no block is associated
  to `id`. -/
def symbol_address (ge : t F V) (id : ident) (ofs : ptrofs) : Values.val :=
  match find_symbol ge id with
  | some b => .Vptr b ofs
  | none => .Vundef

/-- `public_symbol ge id` says whether the name `id` is public and defined. -/
def public_symbol (ge : t F V) (id : ident) : Bool :=
  match find_symbol ge id with
  | none => false
  | some _ => decide (id ∈ ge.genv_public)

/-- `find_def ge b` returns the global definition associated with the given address. -/
@[inline] def find_def (ge : t F V) (b : Values.block) : Option (globdef F V) :=
  PTree.get b ge.genv_defs

/-- `find_funct_ptr ge b` returns the function description associated with
    the given address. -/
def find_funct_ptr (ge : t F V) (b : Values.block) : Option F :=
  match find_def ge b with | some (Gfun f) => some f | _ => none

/-- `find_funct` is similar to `find_funct_ptr`, but the function address
    is given as a value, which must be a pointer with offset 0. -/
def find_funct (ge : t F V) (v : Values.val) : Option F :=
  match v with
  | .Vptr b ofs => if ofs = Ptrofs.zero then find_funct_ptr ge b else none
  | _ => none

/-- `invert_symbol ge b` returns the name associated with the given block, if any -/
def invert_symbol (ge : t F V) (b : Values.block) : Option ident :=
  PTree.fold
    (fun res id b' => if b = b' then some id else res)
    ge.genv_symb none

/-- `find_var_info ge b` returns the information attached to the variable
   at address `b`. -/
def find_var_info (ge : t F V) (b : Values.block) : Option (globvar V) :=
  match find_def ge b with | some (Gvar v) => some v | _ => none

/-- `block_is_volatile ge b` returns `true` if `b` points to a global variable
  of volatile type, `false` otherwise. -/
def block_is_volatile (ge : t F V) (b : Values.block) : Bool :=
  match find_var_info ge b with
  | none => false
  | some gv => gv.gvar_volatile

/-! ## Constructing the global environment -/

def add_global (ge : t F V) (idg : ident × globdef F V) : t F V :=
  @mkgenv F V
    ge.genv_public
    (PTree.set idg.1 ge.genv_next ge.genv_symb)
    (PTree.set ge.genv_next idg.2 ge.genv_defs)
    (ge.genv_next + 1)
    (by
      intro id b h
      by_cases hid : id = 0
      · subst hid; rw [PTree.get_zero] at h; cases h
      rw [PTree.gsspec _ (Nat.pos_of_ne_zero hid)] at h
      split at h
      · cases h; exact Plt_succ _
      · exact Plt_trans_succ _ _ (ge.genv_symb_range id b h))
    (by
      intro b g h
      by_cases hb : b = 0
      · subst hb; rw [PTree.get_zero] at h; cases h
      rw [PTree.gsspec _ (Nat.pos_of_ne_zero hb)] at h
      split at h
      · rename_i e; rw [e]; exact Plt_succ _
      · exact Plt_trans_succ _ _ (ge.genv_defs_range b g h))
    (by
      intro id1 id2 b H H0
      by_cases h1 : id1 = 0
      · subst h1; rw [PTree.get_zero] at H; cases H
      by_cases h2 : id2 = 0
      · subst h2; rw [PTree.get_zero] at H0; cases H0
      rw [PTree.gsspec _ (Nat.pos_of_ne_zero h1)] at H
      rw [PTree.gsspec _ (Nat.pos_of_ne_zero h2)] at H0
      split at H <;> split at H0
      · rename_i e1 e2; rw [e1, e2]
      · cases H; exact absurd (ge.genv_symb_range id2 _ H0) (Plt_strict _)
      · cases H0; exact absurd (ge.genv_symb_range id1 _ H) (Plt_strict _)
      · exact ge.genv_vars_inj id1 id2 b H H0)

def add_globals (ge : t F V) (gl : List (ident × globdef F V)) : t F V :=
  List.foldl add_global ge gl

theorem add_globals_app :
    ∀ gl2 gl1 (ge : t F V),
    add_globals ge (gl1 ++ gl2) = add_globals (add_globals ge gl1) gl2 := by
  intro gl2 gl1 ge; exact List.foldl_append

def empty_genv (pub : List ident) : t F V :=
  @mkgenv F V pub PTree.empty PTree.empty 1
    (by intro id b h; rw [PTree.gempty] at h; cases h)
    (by intro b g h; rw [PTree.gempty] at h; cases h)
    (by intro id1 id2 b h; rw [PTree.gempty] at h; cases h)

def globalenv (p : program F V) : t F V :=
  add_globals (empty_genv p.prog_public) p.prog_defs

/-! Proof principles -/

section GLOBALENV_PRINCIPLES

variable (P : t F V → Prop)

theorem add_globals_preserves :
    ∀ gl ge,
    (∀ ge id g, P ge → (id, g) ∈ gl → P (add_global ge (id, g))) →
    P ge → P (add_globals ge gl) := by
  intro gl
  induction gl with
  | nil => intro ge _ h; exact h
  | cons a gl ih =>
    intro ge H H0
    obtain ⟨id, g⟩ := a
    exact ih _ (fun ge id g h hin => H ge id g h (List.mem_cons_of_mem _ hin))
      (H ge id g H0 (List.mem_cons_self ..))

theorem add_globals_ensures :
    ∀ id g gl ge,
    (∀ ge id g, P ge → (id, g) ∈ gl → P (add_global ge (id, g))) →
    (∀ ge, P (add_global ge (id, g))) →
    (id, g) ∈ gl → P (add_globals ge gl) := by
  intro id g gl
  induction gl with
  | nil => intro ge _ _ h; cases h
  | cons a gl ih =>
    intro ge H H0 H1
    cases H1 with
    | head =>
      exact add_globals_preserves P gl _
        (fun ge id g h hin => H ge id g h (List.mem_cons_of_mem _ hin)) (H0 ge)
    | tail _ h =>
      exact ih _ (fun ge id g h hin => H ge id g h (List.mem_cons_of_mem _ hin)) H0 h

theorem add_globals_unique_preserves :
    ∀ id gl ge,
    (∀ ge id1 g, P ge → (id1, g) ∈ gl → id1 ≠ id → P (add_global ge (id1, g))) →
    ¬ id ∈ List.map Prod.fst gl → P ge → P (add_globals ge gl) := by
  intro id gl
  induction gl with
  | nil => intro ge _ _ h; exact h
  | cons a gl ih =>
    intro ge H H0 H1
    obtain ⟨id1, g1⟩ := a
    simp only [List.map_cons, List.mem_cons, not_or] at H0
    exact ih _ (fun ge id g h hin => H ge id g h (List.mem_cons_of_mem _ hin)) H0.2
      (H ge id1 g1 H1 (List.mem_cons_self ..) (Ne.symm H0.1))

theorem add_globals_unique_ensures :
    ∀ gl1 id g gl2 ge,
    (∀ ge id1 g1, P ge → (id1, g1) ∈ gl2 → id1 ≠ id → P (add_global ge (id1, g1))) →
    (∀ ge, P (add_global ge (id, g))) →
    ¬ id ∈ List.map Prod.fst gl2 → P (add_globals ge (gl1 ++ (id, g) :: gl2)) := by
  intro gl1 id g gl2 ge H H0 H1
  rw [add_globals_app]
  exact add_globals_unique_preserves P id gl2 _ H H1 (H0 _)

theorem in_norepet_unique :
    ∀ id g (gl : List (ident × globdef F V)),
    (id, g) ∈ gl → list_norepet (List.map Prod.fst gl) →
    ∃ gl1 gl2, gl = gl1 ++ (id, g) :: gl2 ∧ ¬ id ∈ List.map Prod.fst gl2 := by
  intro id g gl
  induction gl with
  | nil => intro h; cases h
  | cons a gl ih =>
    intro H H0
    obtain ⟨id1, g1⟩ := a
    cases H0 with
    | list_norepet_cons _ _ hnot hnr =>
    cases H with
    | head => exact ⟨[], gl, rfl, hnot⟩
    | tail _ h =>
      obtain ⟨gl1, gl2, X, Y⟩ := ih h hnr
      exact ⟨(id1, g1) :: gl1, gl2, by rw [X]; rfl, Y⟩

theorem add_globals_norepet_ensures :
    ∀ id g gl ge,
    (∀ ge id1 g1, P ge → (id1, g1) ∈ gl → id1 ≠ id → P (add_global ge (id1, g1))) →
    (∀ ge, P (add_global ge (id, g))) →
    (id, g) ∈ gl → list_norepet (List.map Prod.fst gl) → P (add_globals ge gl) := by
  intro id g gl ge H H0 H1 H2
  obtain ⟨gl1, gl2, X, Y⟩ := in_norepet_unique id g gl H1 H2
  subst X
  exact add_globals_unique_ensures P gl1 id g gl2 ge
    (fun ge id1 g1 h hin hne => H ge id1 g1 h (List.mem_append_right _ (List.mem_cons_of_mem _ hin)) hne)
    H0 Y

end GLOBALENV_PRINCIPLES

/-! ## Properties of the operations over global environments -/

theorem public_symbol_exists :
    ∀ (ge : t F V) id, public_symbol ge id = true → ∃ b, find_symbol ge id = some b := by
  intro ge id H
  unfold public_symbol at H
  cases E : find_symbol ge id with
  | some b => exact ⟨b, rfl⟩
  | none => rw [E] at H; cases H

theorem shift_symbol_address :
    ∀ (ge : t F V) id ofs delta,
    symbol_address ge id (Ptrofs.add ofs delta) = Values.Val.offset_ptr (symbol_address ge id ofs) delta := by
  intro ge id ofs delta
  unfold symbol_address Values.Val.offset_ptr; cases find_symbol ge id <;> rfl

theorem shift_symbol_address_32 :
    ∀ (ge : t F V) id ofs n,
    Archi.ptr64 = false →
    symbol_address ge id (Ptrofs.add ofs (Ptrofs.of_int n)) =
      Values.Val.add (symbol_address ge id ofs) (.Vint n) := by
  intro ge id ofs n H
  simp [Archi.ptr64] at H

theorem shift_symbol_address_64 :
    ∀ (ge : t F V) id ofs n,
    Archi.ptr64 = true →
    symbol_address ge id (Ptrofs.add ofs (Ptrofs.of_int64 n)) =
      Values.Val.addl (symbol_address ge id ofs) (.Vlong n) := by
  intro ge id ofs n H
  unfold symbol_address
  cases find_symbol ge id with
  | some b => simp [Values.Val.addl, H]
  | none => rfl

theorem find_funct_inv :
    ∀ (ge : t F V) v f,
    find_funct ge v = some f → ∃ b, v = .Vptr b Ptrofs.zero := by
  intro ge v f H
  unfold find_funct at H
  split at H
  · rename_i b ofs
    split at H
    · rename_i h; subst h; exact ⟨b, rfl⟩
    · cases H
  · cases H

theorem find_funct_find_funct_ptr :
    ∀ (ge : t F V) b,
    find_funct ge (.Vptr b Ptrofs.zero) = find_funct_ptr ge b := by
  intro ge b; simp [find_funct]

theorem find_funct_ptr_iff :
    ∀ (ge : t F V) b f, find_funct_ptr ge b = some f ↔ find_def ge b = some (Gfun f) := by
  intro ge b f
  unfold find_funct_ptr
  split <;> rename_i h <;> simp_all

theorem find_var_info_iff :
    ∀ (ge : t F V) b v, find_var_info ge b = some v ↔ find_def ge b = some (Gvar v) := by
  intro ge b v
  unfold find_var_info
  split <;> rename_i h <;> simp_all

theorem find_def_symbol :
    ∀ (p : program F V) id g,
    PTree.get id (prog_defmap p) = some g ↔
      ∃ b, find_symbol (globalenv p) id = some b ∧ find_def (globalenv p) b = some g := by
  intro p id g
  -- Lean: the key `0` is absent from every tree (ADAPTATIONS D2).
  by_cases hid : id = 0
  · subst hid
    rw [PTree.get_zero]
    constructor
    · intro h; cases h
    · rintro ⟨b, A, _⟩; unfold find_symbol at A; rw [PTree.get_zero] at A; cases A
  have hpos := Nat.pos_of_ne_zero hid
  let P := fun (m : PTree.t (globdef F V)) (ge : t F V) =>
    (PTree.get id m = some g ↔ ∃ b, find_symbol ge id = some b ∧ find_def ge b = some g)
  have REC : ∀ l m (ge : t F V), 0 < ge.genv_next →
      P m ge →
      P (List.foldl (fun m (idg : ident × globdef F V) => PTree.set idg.1 idg.2 m) m l)
        (add_globals ge l) := by
    intro l
    induction l with
    | nil => intro m ge _ h; exact h
    | cons idg l ih =>
      intro m ge hn H
      obtain ⟨id1, g1⟩ := idg
      apply ih _ _ (Nat.succ_pos _)
      show (PTree.get id (PTree.set id1 g1 m) = some g ↔
        ∃ b, PTree.get id (PTree.set id1 ge.genv_next ge.genv_symb) = some b ∧
             PTree.get b (PTree.set ge.genv_next g1 ge.genv_defs) = some g)
      rw [PTree.gsspec _ hpos, PTree.gsspec _ hpos]
      by_cases e : id = id1
      · subst e
        simp only [if_true]
        constructor
        · intro h; cases h
          exact ⟨ge.genv_next, rfl, PTree.gss _ hn _ _⟩
        · rintro ⟨b, A, B⟩; cases A
          rw [PTree.gss _ hn] at B; exact B
      · simp only [if_neg e]
        refine Iff.trans H ?_
        constructor
        · rintro ⟨b, A, B⟩
          refine ⟨b, A, ?_⟩
          rw [PTree.gso _ _ _ _ (Plt_ne _ _ (ge.genv_symb_range id b A))]; exact B
        · rintro ⟨b, A, B⟩
          rw [PTree.gso _ _ _ _ (Plt_ne _ _ (ge.genv_symb_range id b A))] at B
          exact ⟨b, A, B⟩
  apply REC _ _ _ Nat.one_pos
  show (PTree.get id PTree.empty = some g ↔
    ∃ b, PTree.get id PTree.empty = some b ∧ PTree.get b PTree.empty = some g)
  rw [PTree.gempty]
  constructor
  · intro h; cases h
  · rintro ⟨b, A, _⟩; cases A

theorem find_symbol_exists :
    ∀ (p : program F V) id g,
    (id, g) ∈ prog_defs p →
    0 < id →
    ∃ b, find_symbol (globalenv p) id = some b := by
  intro p id g H hid
  unfold globalenv
  apply add_globals_ensures (fun ge => ∃ b, find_symbol ge id = some b) id g _ _ _ _ H
  · /- preserves -/
    intro ge id0 g0 ⟨b, hb⟩ _
    unfold find_symbol add_global; simp only
    rw [PTree.gsspec _ hid]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨b, hb⟩
  · /- ensures -/
    intro ge
    unfold find_symbol add_global; simp only
    exact ⟨_, PTree.gss _ hid _ _⟩

theorem find_symbol_inversion : ∀ (p : program F V) x b,
    find_symbol (globalenv p) x = some b →
    x ∈ prog_defs_names p := by
  intro p x b
  unfold globalenv
  apply add_globals_preserves (fun ge => find_symbol ge x = some b → x ∈ prog_defs_names p)
  · /- preserves -/
    intro ge id g H H0 H1
    unfold find_symbol add_global at H1; simp only at H1
    by_cases hx : x = 0
    · subst hx; rw [PTree.get_zero] at H1; cases H1
    rw [PTree.gsspec _ (Nat.pos_of_ne_zero hx)] at H1
    split at H1
    · rename_i e; subst e
      exact List.mem_map_of_mem (f := Prod.fst) H0
    · exact H H1
  · /- base -/
    intro H; unfold find_symbol empty_genv at H; rw [PTree.gempty] at H; cases H

theorem find_def_inversion :
    ∀ (p : program F V) b g,
    find_def (globalenv p) b = some g →
    ∃ id, (id, g) ∈ prog_defs p := by
  intro p b g
  unfold globalenv
  apply add_globals_preserves (fun ge => find_def ge b = some g → ∃ id, (id, g) ∈ prog_defs p)
  · /- preserves -/
    intro ge id g0 H H0 H1
    unfold find_def add_global at H1; simp only at H1
    by_cases hb : b = 0
    · subst hb; rw [PTree.get_zero] at H1; cases H1
    rw [PTree.gsspec _ (Nat.pos_of_ne_zero hb)] at H1
    split at H1
    · cases H1; exact ⟨id, H0⟩
    · exact H H1
  · /- base -/
    intro H; unfold find_def empty_genv at H; rw [PTree.gempty] at H; cases H

theorem find_funct_ptr_inversion :
    ∀ (p : program F V) b f,
    find_funct_ptr (globalenv p) b = some f →
    ∃ id, (id, Gfun f) ∈ prog_defs p := by
  intro p b f H
  exact find_def_inversion p b _ ((find_funct_ptr_iff _ _ _).1 H)

theorem find_funct_inversion :
    ∀ (p : program F V) v f,
    find_funct (globalenv p) v = some f →
    ∃ id, (id, Gfun f) ∈ prog_defs p := by
  intro p v f H
  obtain ⟨b, EQ⟩ := find_funct_inv _ _ _ H
  subst EQ
  rw [find_funct_find_funct_ptr] at H
  exact find_funct_ptr_inversion p b f H

theorem find_funct_ptr_prop :
    ∀ (P : F → Prop) (p : program F V) b f,
    (∀ id f, (id, Gfun f) ∈ prog_defs p → P f) →
    find_funct_ptr (globalenv p) b = some f →
    P f := by
  intro P p b f H H0
  obtain ⟨id, IN⟩ := find_funct_ptr_inversion p b f H0
  exact H id f IN

theorem find_funct_prop :
    ∀ (P : F → Prop) (p : program F V) v f,
    (∀ id f, (id, Gfun f) ∈ prog_defs p → P f) →
    find_funct (globalenv p) v = some f →
    P f := by
  intro P p v f H H0
  obtain ⟨id, IN⟩ := find_funct_inversion p v f H0
  exact H id f IN

theorem global_addresses_distinct :
    ∀ (ge : t F V) id1 id2 b1 b2,
    id1 ≠ id2 →
    find_symbol ge id1 = some b1 →
    find_symbol ge id2 = some b2 →
    b1 ≠ b2 := by
  intro ge id1 id2 b1 b2 H H0 H1 E
  subst E
  exact H (ge.genv_vars_inj _ _ _ H0 H1)

/-- Lean: the fold of `invert_symbol` over `PTree.elements` (Rocq uses `PTree_Properties.fold_rec`). -/
private theorem invert_symbol_fold_inv (b : Values.block) :
    ∀ (l : List (positive × Values.block)) (init : Option ident) (id : ident),
      l.foldl (fun res kv => if b = kv.2 then some kv.1 else res) init = some id →
      (id, b) ∈ l ∨ init = some id := by
  intro l
  induction l with
  | nil => intro init id h; exact Or.inr h
  | cons kv t ih =>
    intro init id h
    obtain ⟨k, v⟩ := kv
    simp only [List.foldl_cons] at h
    split at h
    · rename_i hbv
      subst hbv
      rcases ih _ id h with hm | he
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · cases he; exact Or.inl (List.mem_cons_self ..)
    · rcases ih init id h with hm | he
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · exact Or.inr he

/-- Lean: see `invert_symbol_fold_inv`. -/
private theorem invert_symbol_fold_some (b : Values.block) :
    ∀ (l : List (positive × Values.block)) (x : ident),
      ∃ y, l.foldl (fun res kv => if b = kv.2 then some kv.1 else res) (some x) = some y := by
  intro l
  induction l with
  | nil => intro x; exact ⟨x, rfl⟩
  | cons kv t ih =>
    intro x
    simp only [List.foldl_cons]
    split
    · exact ih _
    · exact ih x

/-- Lean: see `invert_symbol_fold_inv`. -/
private theorem invert_symbol_fold_complete (b : Values.block) :
    ∀ (l : List (positive × Values.block)) (init : Option ident) (id : ident),
      (id, b) ∈ l →
      ∃ id', l.foldl (fun res kv => if b = kv.2 then some kv.1 else res) init = some id' := by
  intro l
  induction l with
  | nil => intro init id h; cases h
  | cons kv t ih =>
    intro init id h
    obtain ⟨k, v⟩ := kv
    simp only [List.foldl_cons]
    split
    · exact invert_symbol_fold_some b t _
    · rename_i hbv
      cases h with
      | head => exact absurd rfl hbv
      | tail _ hm => exact ih init id hm

theorem invert_find_symbol :
    ∀ (ge : t F V) id b,
    invert_symbol ge b = some id → find_symbol ge id = some b := by
  intro ge id b H
  unfold invert_symbol PTree.fold at H
  rcases invert_symbol_fold_inv b _ none id H with hm | he
  · exact PTree.elements_complete _ _ _ hm
  · cases he

theorem find_invert_symbol :
    ∀ (ge : t F V) id b,
    find_symbol ge id = some b → invert_symbol ge b = some id := by
  intro ge id b H
  have hmem : (id, b) ∈ PTree.elements ge.genv_symb := PTree.elements_correct _ _ _ H
  obtain ⟨id', A⟩ := invert_symbol_fold_complete b _ none id hmem
  have A' : invert_symbol ge b = some id' := A
  rw [A', ge.genv_vars_inj id' id b (invert_find_symbol ge id' b A') H]

def advance_next (gl : List (ident × globdef F V)) (x : positive) : positive :=
  List.foldl (fun n _g => n + 1) x gl

theorem genv_next_add_globals :
    ∀ gl (ge : t F V),
    genv_next (add_globals ge gl) = advance_next gl (genv_next ge) := by
  intro gl
  induction gl with
  | nil => intro ge; rfl
  | cons a gl ih => intro ge; exact ih _

theorem genv_public_add_globals :
    ∀ gl (ge : t F V),
    genv_public (add_globals ge gl) = genv_public ge := by
  intro gl
  induction gl with
  | nil => intro ge; rfl
  | cons a gl ih => intro ge; exact ih _

theorem globalenv_public :
    ∀ (p : program F V), genv_public (globalenv p) = prog_public p := by
  intro p; unfold globalenv; rw [genv_public_add_globals]; rfl

theorem block_is_volatile_below :
    ∀ (ge : t F V) b, block_is_volatile ge b = true → Plt b ge.genv_next := by
  intro ge b H
  unfold block_is_volatile at H
  cases FV : find_var_info ge b with
  | none => rw [FV] at H; cases H
  | some gv =>
    rw [find_var_info_iff] at FV
    exact ge.genv_defs_range b _ FV

/-! ## Coercing a global environment into a symbol environment -/

@[inline] def to_senv (ge : t F V) : Senv.t :=
  @Senv.mksenv
    (find_symbol ge)
    (public_symbol ge)
    (invert_symbol ge)
    (block_is_volatile ge)
    ge.genv_next
    ge.genv_vars_inj
    (invert_find_symbol ge)
    (find_invert_symbol ge)
    (public_symbol_exists ge)
    ge.genv_symb_range
    (block_is_volatile_below ge)

/-- Lean: `to_senv (globalenv p)` is well formed (bridge). -/
theorem globalenv_to_senv_wf (p : program F V) : Senv.Wf (to_senv (globalenv p)) := Senv.wf _

-- Rocq: Coercion to_senv: t >-> Senv.t.
instance : CoeTC (t F V) Senv.t := ⟨to_senv⟩

/-! # Construction of the initial memory state -/

section INITMEM

variable (ge : t F V)

def store_init_data (m : Mem.mem) (b : Values.block) (p : Int) (id : init_data) : Option Mem.mem :=
  match id with
  | Init_int8 n => Mem.store Mint8unsigned m b p (.Vint n)
  | Init_int16 n => Mem.store Mint16unsigned m b p (.Vint n)
  | Init_int32 n => Mem.store Mint32 m b p (.Vint n)
  | Init_int64 n => Mem.store Mint64 m b p (.Vlong n)
  | Init_float32 n => Mem.store Mfloat32 m b p (.Vsingle n)
  | Init_float64 n => Mem.store Mfloat64 m b p (.Vfloat n)
  | Init_addrof symb ofs =>
      match find_symbol ge symb with
      | none => none
      | some b' => Mem.store Mptr m b p (.Vptr b' ofs)
  | Init_space _n => some m

def store_init_data_list (m : Mem.mem) (b : Values.block) (p : Int) (idl : List init_data) :
    Option Mem.mem :=
  match idl with
  | [] => some m
  | id :: idl' =>
      match store_init_data ge m b p id with
      | none => none
      | some m' => store_init_data_list m' b (p + init_data_size id) idl'

omit ge in
def perm_globvar (gv : globvar V) : permission :=
  if gv.gvar_volatile then permission.Nonempty
  else if gv.gvar_readonly then Readable
  else Writable

def alloc_global (m : Mem.mem) (idg : ident × globdef F V) : Option Mem.mem :=
  match idg with
  | (_id, Gfun _f) =>
      let (m1, b) := Mem.alloc m 0 1
      Mem.drop_perm m1 b 0 1 permission.Nonempty
  | (_id, Gvar v) =>
      let init := v.gvar_init
      let sz := init_data_list_size init
      let (m1, b) := Mem.alloc m 0 sz
      match store_zeros m1 b 0 sz with
      | none => none
      | some m2 =>
          match store_init_data_list ge m2 b 0 init with
          | none => none
          | some m3 => Mem.drop_perm m3 b 0 sz (perm_globvar v)

def alloc_globals (m : Mem.mem) (gl : List (ident × globdef F V)) : Option Mem.mem :=
  match gl with
  | [] => some m
  | g :: gl' =>
      match alloc_global ge m g with
      | none => none
      | some m' => alloc_globals m' gl'

theorem alloc_globals_app : ∀ gl1 gl2 m m1,
    alloc_globals ge m gl1 = some m1 →
    alloc_globals ge m1 gl2 = alloc_globals ge m (gl1 ++ gl2) := by
  intro gl1
  induction gl1 with
  | nil => intro gl2 m m1 H; simp only [alloc_globals] at H; cases H; rfl
  | cons a gl1 ih =>
    intro gl2 m m1 H
    simp only [alloc_globals, List.cons_append] at H ⊢
    cases E : alloc_global ge m a with
    | none => rw [E] at H; cases H
    | some m' => rw [E] at H; exact ih gl2 m' m1 H

/-! Next-block properties -/

omit ge in
theorem store_zeros_nextblock :
    ∀ m b p n m', store_zeros m b p n = some m' → Mem.nextblock m' = Mem.nextblock m := by
  intro m b p n
  induction m, p, n using store_zeros.induct b with
  | case1 m p n h =>
    intro m' H; rw [store_zeros, dif_pos h] at H; cases H; rfl
  | case2 m p n h m'' E ih =>
    intro m' H; rw [store_zeros, dif_neg h, E] at H
    rw [ih m' H, Mem.nextblock_store E]
  | case3 m p n h E =>
    intro m' H; rw [store_zeros, dif_neg h, E] at H; cases H

theorem store_init_data_list_nextblock :
    ∀ idl b m p m',
    store_init_data_list ge m b p idl = some m' →
    Mem.nextblock m' = Mem.nextblock m := by
  intro idl
  induction idl with
  | nil => intro b m p m' H; simp only [store_init_data_list] at H; cases H; rfl
  | cons a idl ih =>
    intro b m p m' H
    simp only [store_init_data_list] at H
    cases E : store_init_data ge m b p a with
    | none => rw [E] at H; cases H
    | some m0 =>
      rw [E] at H
      rw [ih _ _ _ _ H]
      cases a <;> simp only [store_init_data] at E
      all_goals first
        | exact Mem.nextblock_store E
        | (cases E; rfl)
        | (split at E
           · cases E
           · exact Mem.nextblock_store E)

theorem alloc_global_nextblock :
    ∀ g m m',
    alloc_global ge m g = some m' →
    Mem.nextblock m' = Mem.nextblock m + 1 := by
  intro g m m' H
  obtain ⟨id, g⟩ := g
  cases g with
  | Gfun f =>
    simp only [alloc_global] at H
    cases A : Mem.alloc m 0 1 with
    | mk m1 b =>
      rw [A] at H
      rw [Mem.nextblock_drop H, Mem.nextblock_alloc A]
  | Gvar v =>
    simp only [alloc_global] at H
    cases A : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
    | mk m1 b =>
      rw [A] at H; simp only at H
      cases Z : store_zeros m1 b 0 (init_data_list_size v.gvar_init) with
      | none => rw [Z] at H; cases H
      | some m2 =>
        rw [Z] at H; simp only at H
        cases S : store_init_data_list ge m2 b 0 v.gvar_init with
        | none => rw [S] at H; cases H
        | some m3 =>
          rw [S] at H; simp only at H
          rw [Mem.nextblock_drop H, store_init_data_list_nextblock ge _ _ _ _ _ S,
            store_zeros_nextblock _ _ _ _ _ Z, Mem.nextblock_alloc A]

theorem alloc_globals_nextblock :
    ∀ gl m m',
    alloc_globals ge m gl = some m' →
    Mem.nextblock m' = advance_next gl (Mem.nextblock m) := by
  intro gl
  induction gl with
  | nil => intro m m' H; simp only [alloc_globals] at H; cases H; rfl
  | cons a gl ih =>
    intro m m' H
    simp only [alloc_globals] at H
    cases E : alloc_global ge m a with
    | none => rw [E] at H; cases H
    | some m1 =>
      rw [E] at H
      rw [ih _ _ H, alloc_global_nextblock ge _ _ _ E]; rfl

/-! Permissions -/

omit ge in
theorem store_zeros_perm :
    ∀ k prm b' q m b p n m',
    store_zeros m b p n = some m' →
    (Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm) := by
  intro k prm b' q m b p n
  induction m, p, n using store_zeros.induct b with
  | case1 m p n h =>
    intro m' H; rw [store_zeros, dif_pos h] at H; cases H; exact Iff.rfl
  | case2 m p n h m'' E ih =>
    intro m' H; rw [store_zeros, dif_neg h, E] at H
    refine Iff.trans ⟨Mem.perm_store_1 E _ _ _ _, Mem.perm_store_2 E _ _ _ _⟩ (ih m' H)
  | case3 m p n h E =>
    intro m' H; rw [store_zeros, dif_neg h, E] at H; cases H

theorem store_init_data_perm :
    ∀ k prm b' q i b m p m',
    store_init_data ge m b p i = some m' →
    (Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm) := by
  intro k prm b' q i b m p m' H
  have A : ∀ chunk v,
      Mem.store chunk m b p v = some m' →
      (Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm) := by
    intro chunk v S
    exact ⟨Mem.perm_store_1 S _ _ _ _, Mem.perm_store_2 S _ _ _ _⟩
  cases i <;> simp only [store_init_data] at H
  all_goals first
    | exact A _ _ H
    | (cases H; exact Iff.rfl)
    | (split at H
       · cases H
       · exact A _ _ H)

theorem store_init_data_list_perm :
    ∀ k prm b' q idl b m p m',
    store_init_data_list ge m b p idl = some m' →
    (Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm) := by
  intro k prm b' q idl
  induction idl with
  | nil => intro b m p m' H; simp only [store_init_data_list] at H; cases H; exact Iff.rfl
  | cons i1 idl ih =>
    intro b m p m' H
    simp only [store_init_data_list] at H
    cases S1 : store_init_data ge m b p i1 with
    | none => rw [S1] at H; cases H
    | some m1 =>
      rw [S1] at H
      exact Iff.trans (store_init_data_perm ge _ _ _ _ _ _ _ _ _ S1) (ih _ _ _ _ H)

theorem alloc_global_perm :
    ∀ k prm b' q idg m m',
    alloc_global ge m idg = some m' →
    Mem.valid_block m b' →
    (Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm) := by
  intro k prm b' q idg m m' H H0
  obtain ⟨id, g⟩ := idg
  cases g with
  | Gfun f =>
    simp only [alloc_global] at H
    cases A : Mem.alloc m 0 1 with
    | mk m1 b =>
      rw [A] at H
      have hne : b' ≠ b :=
        Mem.valid_not_valid_diff m b' b H0 (Mem.fresh_block_alloc A)
      constructor
      · intro h
        exact Mem.perm_drop_3 H _ _ _ _ (Or.inl hne) (Mem.perm_alloc_1 A _ _ _ _ h)
      · intro h
        exact Mem.perm_alloc_4 A _ _ _ _ (Mem.perm_drop_4 H _ _ _ _ h) hne
  | Gvar v =>
    simp only [alloc_global] at H
    cases A : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
    | mk m1 b =>
      rw [A] at H; simp only at H
      cases Z : store_zeros m1 b 0 (init_data_list_size v.gvar_init) with
      | none => rw [Z] at H; cases H
      | some m2 =>
        rw [Z] at H; simp only at H
        cases S : store_init_data_list ge m2 b 0 v.gvar_init with
        | none => rw [S] at H; cases H
        | some m3 =>
          rw [S] at H; simp only at H
          have hne : b' ≠ b :=
            Mem.valid_not_valid_diff m b' b H0 (Mem.fresh_block_alloc A)
          constructor
          · intro h
            apply Mem.perm_drop_3 H _ _ _ _ (Or.inl hne)
            rw [← store_init_data_list_perm ge _ _ _ _ _ _ _ _ _ S,
              ← store_zeros_perm _ _ _ _ _ _ _ _ _ Z]
            exact Mem.perm_alloc_1 A _ _ _ _ h
          · intro h
            apply Mem.perm_alloc_4 A _ _ _ _ _ hne
            rw [store_zeros_perm _ _ _ _ _ _ _ _ _ Z,
              store_init_data_list_perm ge _ _ _ _ _ _ _ _ _ S]
            exact Mem.perm_drop_4 H _ _ _ _ h

theorem alloc_globals_perm :
    ∀ k prm b' q gl m m',
    alloc_globals ge m gl = some m' →
    Mem.valid_block m b' →
    (Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm) := by
  intro k prm b' q gl
  induction gl with
  | nil => intro m m' H _; simp only [alloc_globals] at H; cases H; exact Iff.rfl
  | cons a gl ih =>
    intro m m' H H0
    simp only [alloc_globals] at H
    cases E : alloc_global ge m a with
    | none => rw [E] at H; cases H
    | some m1 =>
      rw [E] at H
      refine Iff.trans (alloc_global_perm ge _ _ _ _ _ _ _ E H0) (ih _ _ H ?_)
      unfold Mem.valid_block at *
      rw [alloc_global_nextblock ge _ _ _ E]
      exact Plt_trans_succ _ _ H0

/-! Data preservation properties -/

omit ge in
theorem store_zeros_unchanged :
    ∀ (P : Values.block → Int → Prop) m b p n m',
    store_zeros m b p n = some m' →
    (∀ i, p ≤ i ∧ i < p + n → ¬ P b i) →
    Mem.unchanged_on P m m' := by
  intro P m b p n
  induction m, p, n using store_zeros.induct b with
  | case1 m p n h =>
    intro m' H _; rw [store_zeros, dif_pos h] at H; cases H; exact Mem.unchanged_on_refl P _
  | case2 m p n h m'' E ih =>
    intro m' H H0; rw [store_zeros, dif_neg h, E] at H
    apply Mem.unchanged_on_trans P _ m''
    · apply Mem.store_unchanged_on P _ _ _ _ _ _ E
      intro i hi; apply H0; simp only [size_chunk] at hi; omega
    · apply ih _ H; intro i hi; apply H0; omega
  | case3 m p n h E =>
    intro m' H; rw [store_zeros, dif_neg h, E] at H; cases H

theorem store_init_data_unchanged :
    ∀ (P : Values.block → Int → Prop) b i m p m',
    store_init_data ge m b p i = some m' →
    (∀ ofs, p ≤ ofs ∧ ofs < p + init_data_size i → ¬ P b ofs) →
    Mem.unchanged_on P m m' := by
  intro P b i m p m' H H0
  cases i <;> simp only [store_init_data] at H
  case Init_space z => cases H; exact Mem.unchanged_on_refl P _
  case Init_addrof id ofs =>
    split at H
    · cases H
    · apply Mem.store_unchanged_on P _ _ _ _ _ _ H
      intro i hi; apply H0
      simp [init_data_size, size_chunk, Mptr, Archi.ptr64] at hi ⊢; omega
  all_goals
    apply Mem.store_unchanged_on P _ _ _ _ _ _ H
    intro i hi; apply H0
    simp only [init_data_size, size_chunk] at hi ⊢; omega

theorem store_init_data_list_unchanged :
    ∀ (P : Values.block → Int → Prop) b il m p m',
    store_init_data_list ge m b p il = some m' →
    (∀ ofs, p ≤ ofs → ¬ P b ofs) →
    Mem.unchanged_on P m m' := by
  intro P b il
  induction il with
  | nil =>
    intro m p m' H _; simp only [store_init_data_list] at H; cases H
    exact Mem.unchanged_on_refl P _
  | cons a il ih =>
    intro m p m' H H0
    simp only [store_init_data_list] at H
    cases E : store_init_data ge m b p a with
    | none => rw [E] at H; cases H
    | some m1 =>
      rw [E] at H
      apply Mem.unchanged_on_trans P _ m1
      · exact store_init_data_unchanged ge P b a m p m1 E (fun ofs h => H0 ofs h.1)
      · apply ih _ _ _ H
        intro ofs h; apply H0; have := init_data_size_pos a; omega

/-! Properties related to `loadbytes` -/

omit ge in
def readbytes_as_zero (m : Mem.mem) (b : Values.block) (ofs len : Int) : Prop :=
  ∀ p (n : Nat),
  ofs ≤ p → p + n ≤ ofs + len →
  Mem.loadbytes m b p n = some (List.replicate n (memval.Byte Byte.zero))

omit ge in
theorem store_zeros_loadbytes :
    ∀ m b p n m',
    store_zeros m b p n = some m' →
    readbytes_as_zero m' b p n := by
  intro m b p n
  induction m, p, n using store_zeros.induct b with
  | case1 m p n h =>
    intro m' H; rw [store_zeros, dif_pos h] at H; cases H
    intro p0 n0 H1 H2
    have : n0 = 0 := by omega
    subst this
    exact Mem.loadbytes_empty _ _ _ _ (by simp)
  | case2 m p n h m'' E ih =>
    intro m' H; rw [store_zeros, dif_neg h, E] at H
    intro p0 n0 H1 H2
    by_cases hp : p0 = p
    · subst hp
      cases n0 with
      | zero => exact Mem.loadbytes_empty _ _ _ _ (by simp)
      | succ n0 =>
        rw [show ((n0 + 1 : Nat) : Int) = 1 + (n0 : Int) by omega,
          show List.replicate (n0 + 1) (memval.Byte Byte.zero) =
            [memval.Byte Byte.zero] ++ List.replicate n0 (memval.Byte Byte.zero) from rfl]
        apply Mem.loadbytes_concat
        · apply Mem.loadbytes_unchanged_on (fun _ ofs1 => ofs1 = p0) _ _ _ _ _ _
            (store_zeros_unchanged _ _ _ _ _ _ H (fun i hi h => by omega))
            (fun i hi => by omega)
          have := Mem.loadbytes_store_same E
          exact this
        · exact ih m' H (p0 + 1) n0 (by omega) (by omega)
        · omega
        · omega
    · exact ih m' H p0 n0 (by omega) (by omega)
  | case3 m p n h E =>
    intro m' H; rw [store_zeros, dif_neg h, E] at H; cases H

def bytes_of_init_data (i : init_data) : List memval :=
  match i with
  | Init_int8 n => inj_bytes (encode_int 1 (Int.unsigned n))
  | Init_int16 n => inj_bytes (encode_int 2 (Int.unsigned n))
  | Init_int32 n => inj_bytes (encode_int 4 (Int.unsigned n))
  | Init_int64 n => inj_bytes (encode_int 8 (Int64.unsigned n))
  | Init_float32 n => inj_bytes (encode_int 4 (Int.unsigned (Float32.to_bits n)))
  | Init_float64 n => inj_bytes (encode_int 8 (Int64.unsigned (Float.to_bits n)))
  | Init_space n => List.replicate n.toNat (memval.Byte Byte.zero)
  | Init_addrof id ofs =>
      match find_symbol ge id with
      | some b => inj_value (if Archi.ptr64 then Q64 else Q32) (.Vptr b ofs)
      | none   => List.replicate (if Archi.ptr64 then 8 else 4) Undef

omit ge in
theorem init_data_size_addrof :
    ∀ id ofs, init_data_size (Init_addrof id ofs) = size_chunk Mptr := by
  intro id ofs; unfold Mptr; simp [init_data_size, Archi.ptr64, size_chunk]

theorem store_init_data_loadbytes :
    ∀ m b p i m',
    store_init_data ge m b p i = some m' →
    readbytes_as_zero m b p (init_data_size i) →
    Mem.loadbytes m' b p (init_data_size i) = some (bytes_of_init_data ge i) := by
  intro m b p i m' H H0
  cases i <;> simp only [store_init_data] at H
  case Init_space z =>
    cases H
    simp only [bytes_of_init_data]
    have EQ : ((z.toNat : Nat) : Int) = max z 0 := by omega
    rw [show init_data_size (Init_space z) = ((z.toNat : Nat) : Int) by
      simp only [init_data_size]; omega]
    exact H0 p z.toNat (Int.le_refl _) (by simp only [init_data_size]; omega)
  case Init_addrof id ofs =>
    rw [init_data_size_addrof]
    simp only [bytes_of_init_data]
    cases E : find_symbol ge id with
    | none => rw [E] at H; cases H
    | some b' =>
      rw [E] at H
      rw [Mem.loadbytes_store_same H]
      unfold encode_val Mptr; simp [Archi.ptr64]
  all_goals exact Mem.loadbytes_store_same H

def bytes_of_init_data_list (il : List init_data) : List memval :=
  match il with
  | [] => []
  | i :: il => bytes_of_init_data ge i ++ bytes_of_init_data_list il

theorem store_init_data_list_loadbytes :
    ∀ b il m p m',
    store_init_data_list ge m b p il = some m' →
    readbytes_as_zero m b p (init_data_list_size il) →
    Mem.loadbytes m' b p (init_data_list_size il) = some (bytes_of_init_data_list ge il) := by
  intro b il
  induction il with
  | nil =>
    intro m p m' _ _
    exact Mem.loadbytes_empty _ _ _ _ (by simp [init_data_list_size])
  | cons i1 il ih =>
    intro m p m' H H0
    have P1 := init_data_size_pos i1
    have PL := init_data_list_size_pos il
    simp only [store_init_data_list] at H
    cases S : store_init_data ge m b p i1 with
    | none => rw [S] at H; cases H
    | some m1 =>
      rw [S] at H
      simp only [init_data_list_size, bytes_of_init_data_list]
      apply Mem.loadbytes_concat
      · apply Mem.loadbytes_unchanged_on (fun _ ofs1 => ofs1 < p + init_data_size i1) _ _ _ _ _ _
          (store_init_data_list_unchanged ge _ _ _ _ _ _ H (fun ofs h h' => by omega))
          (fun i hi => by omega)
        apply store_init_data_loadbytes ge _ _ _ _ _ S
        intro p0 n hp hn; apply H0 p0 n hp (by simp only [init_data_list_size]; omega)
      · apply ih m1 _ m' H
        intro p0 n hp hn
        apply Mem.loadbytes_unchanged_on (fun _ ofs1 => p + init_data_size i1 ≤ ofs1) _ _ _ _ _ _
          (store_init_data_unchanged ge _ _ _ _ _ _ S (fun ofs h h' => by omega))
          (fun i hi => by omega)
        apply H0 p0 n (by omega) (by simp only [init_data_list_size]; omega)
      · omega
      · omega

/-! Properties related to `load` -/

omit ge in
def read_as_zero (m : Mem.mem) (b : Values.block) (ofs len : Int) : Prop :=
  ∀ chunk p,
  ofs ≤ p → p + size_chunk chunk ≤ ofs + len →
  (align_chunk chunk ∣ p) →
  Mem.load chunk m b p =
  some (match chunk with
        | Mbool | Mint8unsigned | Mint8signed | Mint16unsigned | Mint16signed | Mint32 =>
            .Vint Int.zero
        | Mint64 => .Vlong Int64.zero
        | Mfloat32 => .Vsingle Float32.zero
        | Mfloat64 => .Vfloat Float.zero
        | Many32 | Many64 => .Vundef)

omit ge in
theorem read_as_zero_unchanged :
    ∀ (P : Values.block → Int → Prop) m b ofs len m',
    read_as_zero m b ofs len →
    Mem.unchanged_on P m m' →
    (∀ i, ofs ≤ i ∧ i < ofs + len → P b i) →
    read_as_zero m' b ofs len := by
  intro P m b ofs len m' H H0 H1
  intro chunk p hp hp' hal
  apply Mem.load_unchanged_on P _ _ _ _ _ _ H0 (fun i hi => H1 i (by omega))
  exact H chunk p hp hp' hal

omit ge in
theorem store_zeros_read_as_zero :
    ∀ m b p n m',
    store_zeros m b p n = some m' →
    read_as_zero m' b p n := by
  intro m b p n m' H
  intro chunk p0 hp hp' hal
  have L := store_zeros_loadbytes _ _ _ _ _ H p0 (size_chunk_nat chunk) hp
    (by rw [← size_chunk_conv]; exact hp')
  rw [← size_chunk_conv] at L
  rw [Mem.loadbytes_load _ _ _ _ _ L hal]
  cases chunk <;> rfl

def load_store_init_data (m : Mem.mem) (b : Values.block) (p : Int) (il : List init_data) : Prop :=
  match il with
  | [] => True
  | Init_int8 n :: il' =>
      Mem.load Mint8unsigned m b p = some (.Vint (Int.zero_ext 8 n))
      ∧ load_store_init_data m b (p + 1) il'
  | Init_int16 n :: il' =>
      Mem.load Mint16unsigned m b p = some (.Vint (Int.zero_ext 16 n))
      ∧ load_store_init_data m b (p + 2) il'
  | Init_int32 n :: il' =>
      Mem.load Mint32 m b p = some (.Vint n)
      ∧ load_store_init_data m b (p + 4) il'
  | Init_int64 n :: il' =>
      Mem.load Mint64 m b p = some (.Vlong n)
      ∧ load_store_init_data m b (p + 8) il'
  | Init_float32 n :: il' =>
      Mem.load Mfloat32 m b p = some (.Vsingle n)
      ∧ load_store_init_data m b (p + 4) il'
  | Init_float64 n :: il' =>
      Mem.load Mfloat64 m b p = some (.Vfloat n)
      ∧ load_store_init_data m b (p + 8) il'
  | Init_addrof symb ofs :: il' =>
      (∃ b', find_symbol ge symb = some b' ∧ Mem.load Mptr m b p = some (.Vptr b' ofs))
      ∧ load_store_init_data m b (p + size_chunk Mptr) il'
  | Init_space n :: il' =>
      read_as_zero m b p n
      ∧ load_store_init_data m b (p + max n 0) il'

theorem store_init_data_list_charact :
    ∀ b il m p m',
    store_init_data_list ge m b p il = some m' →
    read_as_zero m b p (init_data_list_size il) →
    load_store_init_data ge m' b p il := by
  have A : ∀ chunk v m b p m1 il m',
      Mem.store chunk m b p v = some m1 →
      store_init_data_list ge m1 b (p + size_chunk chunk) il = some m' →
      Mem.load chunk m' b p = some (Values.Val.load_result chunk v) := by
    intro chunk v m b p m1 il m' H H0
    apply Mem.load_unchanged_on (fun _ ofs' => ofs' < p + size_chunk chunk) _ _ _ _ _ _
      (store_init_data_list_unchanged ge _ _ _ _ _ _ H0 (fun ofs h h' => by omega))
      (fun i hi => hi.2)
    exact Mem.load_store_same H
  intro b il
  induction il with
  | nil => intro m p m' _ _; trivial
  | cons a il ih =>
    intro m p m' H H0
    simp only [store_init_data_list] at H
    cases Heqo : store_init_data ge m b p a with
    | none => rw [Heqo] at H; cases H
    | some m1 =>
      rw [Heqo] at H
      have D : load_store_init_data ge m' b (p + init_data_size a) il := by
        apply ih m1 _ m' H
        apply read_as_zero_unchanged (fun _ ofs' => p + init_data_size a ≤ ofs') m
        · intro chunk p0 hp hp' hal
          apply H0 chunk p0 (by have := init_data_size_pos a; omega)
            (by simp only [init_data_list_size]; omega) hal
        · exact store_init_data_unchanged ge _ _ _ _ _ _ Heqo (fun ofs h h' => by omega)
        · intro i hi; exact hi.1
      cases a <;> simp only [store_init_data] at Heqo <;> simp only [load_store_init_data]
      case Init_int8 i => exact ⟨A Mint8unsigned (.Vint i) _ _ _ _ _ _ Heqo H, D⟩
      case Init_int16 i => exact ⟨A Mint16unsigned (.Vint i) _ _ _ _ _ _ Heqo H, D⟩
      case Init_int32 i => exact ⟨A Mint32 (.Vint i) _ _ _ _ _ _ Heqo H, D⟩
      case Init_int64 i => exact ⟨A Mint64 (.Vlong i) _ _ _ _ _ _ Heqo H, D⟩
      case Init_float32 f => exact ⟨A Mfloat32 (.Vsingle f) _ _ _ _ _ _ Heqo H, D⟩
      case Init_float64 f => exact ⟨A Mfloat64 (.Vfloat f) _ _ _ _ _ _ Heqo H, D⟩
      case Init_space z =>
        refine ⟨?_, D⟩
        cases Heqo
        apply read_as_zero_unchanged (fun _ ofs' => ofs' < p + init_data_size (Init_space z)) m
        · intro chunk p0 hp hp' hal
          apply H0 chunk p0 hp _ hal
          have := init_data_list_size_pos il
          simp only [init_data_list_size, init_data_size]; omega
        · exact store_init_data_list_unchanged ge _ _ _ _ _ _ H (fun ofs h h' => by
            simp only [init_data_size] at h h'; omega)
        · intro i hi; simp only [init_data_size]; omega
      case Init_addrof i i0 =>
        rw [init_data_size_addrof] at D H
        refine ⟨?_, D⟩
        cases E : find_symbol ge i with
        | none => rw [E] at Heqo; cases Heqo
        | some b0 =>
          rw [E] at Heqo
          refine ⟨b0, rfl, ?_⟩
          rw [A Mptr (.Vptr b0 i0) _ _ _ _ _ _ Heqo H]
          unfold Values.Val.load_result Mptr; simp [Archi.ptr64]

omit ge in
theorem alloc_global_unchanged :
    ∀ (P : Values.block → Int → Prop) (ge : t F V) m id g m',
    alloc_global ge m (id, g) = some m' →
    Mem.unchanged_on P m m' := by
  intro P ge m id g m' H
  cases g with
  | Gfun f =>
    simp only [alloc_global] at H
    cases A : Mem.alloc m 0 1 with
    | mk m1 b =>
      rw [A] at H
      apply Mem.unchanged_on_implies (fun b' _ => b' ≠ b)
      · apply Mem.unchanged_on_trans _ _ m1
        · exact Mem.alloc_unchanged_on _ _ _ _ _ _ A
        · exact Mem.drop_perm_unchanged_on _ _ _ _ _ _ _ H (fun i _ h => h rfl)
      · intro b' ofs _ hv
        exact Mem.valid_not_valid_diff m b' b hv (Mem.fresh_block_alloc A)
  | Gvar v =>
    simp only [alloc_global] at H
    cases A : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
    | mk m1 b =>
      rw [A] at H; simp only at H
      cases Z : store_zeros m1 b 0 (init_data_list_size v.gvar_init) with
      | none => rw [Z] at H; cases H
      | some m2 =>
        rw [Z] at H; simp only at H
        cases S : store_init_data_list ge m2 b 0 v.gvar_init with
        | none => rw [S] at H; cases H
        | some m3 =>
          rw [S] at H; simp only at H
          apply Mem.unchanged_on_implies (fun b' _ => b' ≠ b)
          · apply Mem.unchanged_on_trans _ _ m1
            · exact Mem.alloc_unchanged_on _ _ _ _ _ _ A
            apply Mem.unchanged_on_trans _ _ m2
            · exact store_zeros_unchanged _ _ _ _ _ _ Z (fun i _ h => h rfl)
            apply Mem.unchanged_on_trans _ _ m3
            · exact store_init_data_list_unchanged ge _ _ _ _ _ _ S (fun i _ h => h rfl)
            · exact Mem.drop_perm_unchanged_on _ _ _ _ _ _ _ H (fun i _ h => h rfl)
          · intro b' ofs _ hv
            exact Mem.valid_not_valid_diff m b' b hv (Mem.fresh_block_alloc A)

omit ge in
theorem alloc_globals_unchanged :
    ∀ (P : Values.block → Int → Prop) (ge : t F V) gl m m',
    alloc_globals ge m gl = some m' →
    Mem.unchanged_on P m m' := by
  intro P ge gl
  induction gl with
  | nil => intro m m' H; simp only [alloc_globals] at H; cases H; exact Mem.unchanged_on_refl P _
  | cons a gl ih =>
    intro m m' H
    simp only [alloc_globals] at H
    cases E : alloc_global ge m a with
    | none => rw [E] at H; cases H
    | some m'' =>
      rw [E] at H
      obtain ⟨id, g⟩ := a
      exact Mem.unchanged_on_trans _ _ m'' _ (alloc_global_unchanged P ge m id g m'' E) (ih _ _ H)

theorem load_store_init_data_invariant :
    ∀ m m' b,
    (∀ chunk ofs, Mem.load chunk m' b ofs = Mem.load chunk m b ofs) →
    ∀ il p,
    load_store_init_data ge m b p il → load_store_init_data ge m' b p il := by
  intro m m' b H il
  induction il with
  | nil => intro p _; trivial
  | cons a il ih =>
    intro p h
    cases a <;> simp only [load_store_init_data, H] at h ⊢
    case Init_space z =>
      refine ⟨?_, ih _ h.2⟩
      intro chunk p0 hp hp' hal; rw [H]; exact h.1 chunk p0 hp hp' hal
    all_goals exact ⟨h.1, ih _ h.2⟩

def globals_initialized (g : t F V) (m : Mem.mem) : Prop :=
  ∀ b gd,
  find_def g b = some gd →
  match gd with
  | Gfun _f =>
         Mem.perm m b 0 Cur permission.Nonempty
      ∧ (∀ ofs k p, Mem.perm m b ofs k p → ofs = 0 ∧ p = permission.Nonempty)
  | Gvar v =>
         Mem.range_perm m b 0 (init_data_list_size v.gvar_init) Cur (perm_globvar v)
      ∧ (∀ ofs k p, Mem.perm m b ofs k p →
            (0 ≤ ofs ∧ ofs < init_data_list_size v.gvar_init) ∧ perm_order (perm_globvar v) p)
      ∧ (v.gvar_volatile = false → load_store_init_data ge m b 0 v.gvar_init)
      ∧ (v.gvar_volatile = false →
          Mem.loadbytes m b 0 (init_data_list_size v.gvar_init) =
            some (bytes_of_init_data_list ge v.gvar_init))

theorem alloc_global_initialized :
    ∀ (g : t F V) m id gd m',
    genv_next g = Mem.nextblock m →
    alloc_global ge m (id, gd) = some m' →
    globals_initialized ge g m →
       globals_initialized ge (add_global g (id, gd)) m'
    ∧ genv_next (add_global g (id, gd)) = Mem.nextblock m' := by
  intro g m id gd m' H H0 H1
  have NB := alloc_global_nextblock ge _ _ _ H0
  refine ⟨?_, by simp only [add_global, NB, H]⟩
  intro b gd0 H2
  unfold find_def add_global at H2; simp only at H2
  by_cases hb0 : b = 0
  · subst hb0; rw [PTree.get_zero] at H2; cases H2
  rw [PTree.gsspec _ (Nat.pos_of_ne_zero hb0)] at H2
  split at H2
  · rename_i e
    cases H2
    cases gd with
    | Gfun f =>
      simp only [alloc_global] at H0
      cases ALLOC : Mem.alloc m 0 1 with
      | mk m1 b1 =>
        rw [ALLOC] at H0
        have RES := Mem.alloc_result ALLOC
        have hb : b = b1 := by rw [e, H, RES]
        subst hb
        refine ⟨Mem.perm_drop_1 H0 _ _ (by omega), ?_⟩
        intro ofs k p hp
        have R1 := Mem.perm_alloc_3 ALLOC _ _ _ (Mem.perm_drop_4 H0 _ _ _ _ hp)
        have ORD := Mem.perm_drop_2 H0 _ _ _ R1 hp
        refine ⟨by omega, ?_⟩
        cases ORD <;> rfl
    | Gvar v =>
      simp only [alloc_global] at H0
      cases ALLOC : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
      | mk m1 b1 =>
        rw [ALLOC] at H0; simp only at H0
        cases Z : store_zeros m1 b1 0 (init_data_list_size v.gvar_init) with
        | none => rw [Z] at H0; cases H0
        | some m2 =>
          rw [Z] at H0; simp only at H0
          cases S : store_init_data_list ge m2 b1 0 v.gvar_init with
          | none => rw [S] at H0; cases H0
          | some m3 =>
            rw [S] at H0; simp only at H0
            have RES := Mem.alloc_result ALLOC
            have hb : b = b1 := by rw [e, H, RES]
            subst hb
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro ofs hofs; exact Mem.perm_drop_1 H0 _ _ hofs
            · intro ofs k p hp
              have R1 : 0 ≤ ofs ∧ ofs < init_data_list_size v.gvar_init := by
                apply Mem.perm_alloc_3 ALLOC _ k p
                rw [store_zeros_perm _ _ _ _ _ _ _ _ _ Z,
                  store_init_data_list_perm ge _ _ _ _ _ _ _ _ _ S]
                exact Mem.perm_drop_4 H0 _ _ _ _ hp
              exact ⟨R1, Mem.perm_drop_2 H0 _ _ _ R1 hp⟩
            · intro NOTVOL
              apply load_store_init_data_invariant ge m3
              · intro chunk ofs
                apply Mem.load_drop H0
                right; right; right
                unfold perm_globvar; rw [NOTVOL]
                cases v.gvar_readonly
                · exact perm_W_R
                · exact perm_refl _
              · exact store_init_data_list_charact ge _ _ _ _ _ S
                  (store_zeros_read_as_zero _ _ _ _ _ Z)
            · intro NOTVOL
              rw [Mem.loadbytes_drop H0]
              · exact store_init_data_list_loadbytes ge _ _ _ _ _ S
                  (store_zeros_loadbytes _ _ _ _ _ Z)
              right; right; right
              unfold perm_globvar; rw [NOTVOL]
              cases v.gvar_readonly
              · exact perm_W_R
              · exact perm_refl _
  · rename_i hne
    have U : Mem.unchanged_on (fun _ _ => True) m m' := alloc_global_unchanged _ ge _ _ _ _ H0
    have VALID : Mem.valid_block m b := by
      unfold Mem.valid_block; rw [← H]; exact g.genv_defs_range b gd0 H2
    have := H1 b gd0 H2
    cases gd0 with
    | Gfun f =>
      obtain ⟨A, B⟩ := this
      refine ⟨Mem.perm_unchanged_on _ _ _ _ _ _ _ U trivial A, ?_⟩
      intro ofs k p hp
      exact B ofs k p (Mem.perm_unchanged_on_2 _ _ _ _ _ _ _ U trivial VALID hp)
    | Gvar v =>
      obtain ⟨A, B, C, D⟩ := this
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ofs hofs; exact Mem.perm_unchanged_on _ _ _ _ _ _ _ U trivial (A ofs hofs)
      · intro ofs k p hp
        exact B ofs k p (Mem.perm_unchanged_on_2 _ _ _ _ _ _ _ U trivial VALID hp)
      · intro hv
        apply load_store_init_data_invariant ge m _ _ _ _ _ (C hv)
        intro chunk ofs
        exact Mem.load_unchanged_on_1 _ _ _ _ _ _ U VALID (fun _ _ => trivial)
      · intro hv
        exact Mem.loadbytes_unchanged_on _ _ _ _ _ _ _ U (fun _ _ => trivial) (D hv)

theorem alloc_globals_initialized :
    ∀ gl (ge' : t F V) m m',
    alloc_globals ge m gl = some m' →
    genv_next ge' = Mem.nextblock m →
    globals_initialized ge ge' m →
    globals_initialized ge (add_globals ge' gl) m' := by
  intro gl
  induction gl with
  | nil => intro ge' m m' H _ H1; simp only [alloc_globals] at H; cases H; exact H1
  | cons a gl ih =>
    intro ge' m m' H H0 H1
    obtain ⟨id, g⟩ := a
    simp only [alloc_globals] at H
    cases E : alloc_global ge m (id, g) with
    | none => rw [E] at H; cases H
    | some m1 =>
      rw [E] at H
      obtain ⟨P, Q⟩ := alloc_global_initialized ge ge' m id g m1 H0 E H1
      exact ih _ _ _ H Q P

end INITMEM

def init_mem (p : program F V) : Option Mem.mem :=
  alloc_globals (globalenv p) Mem.empty p.prog_defs

theorem init_mem_genv_next : ∀ (p : program F V) m,
    init_mem p = some m →
    genv_next (globalenv p) = Mem.nextblock m := by
  intro p m H
  unfold init_mem at H
  rw [alloc_globals_nextblock _ _ _ _ H, Mem.nextblock_empty]
  unfold globalenv
  rw [genv_next_add_globals]; rfl

theorem find_symbol_not_fresh :
    ∀ (p : program F V) id b m,
    init_mem p = some m →
    find_symbol (globalenv p) id = some b → Mem.valid_block m b := by
  intro p id b m H H0
  unfold Mem.valid_block; rw [← init_mem_genv_next p m H]
  exact (globalenv p).genv_symb_range id b H0

theorem find_def_not_fresh :
    ∀ (p : program F V) b g m,
    init_mem p = some m →
    find_def (globalenv p) b = some g → Mem.valid_block m b := by
  intro p b g m H H0
  unfold Mem.valid_block; rw [← init_mem_genv_next p m H]
  exact (globalenv p).genv_defs_range b g H0

theorem find_funct_ptr_not_fresh :
    ∀ (p : program F V) b f m,
    init_mem p = some m →
    find_funct_ptr (globalenv p) b = some f → Mem.valid_block m b := by
  intro p b f m H H0
  rw [find_funct_ptr_iff] at H0
  exact find_def_not_fresh p b _ m H H0

theorem find_var_info_not_fresh :
    ∀ (p : program F V) b gv m,
    init_mem p = some m →
    find_var_info (globalenv p) b = some gv → Mem.valid_block m b := by
  intro p b gv m H H0
  rw [find_var_info_iff] at H0
  exact find_def_not_fresh p b _ m H H0

theorem init_mem_characterization_gen :
    ∀ (p : program F V) m,
    init_mem p = some m →
    globals_initialized (globalenv p) (globalenv p) m := by
  intro p m H
  apply alloc_globals_initialized _ _ _ Mem.empty
  · exact H
  · rw [Mem.nextblock_empty]; rfl
  · intro b gd h; unfold find_def empty_genv at h; rw [PTree.gempty] at h; cases h

theorem init_mem_characterization :
    ∀ (p : program F V) b gv m,
    find_var_info (globalenv p) b = some gv →
    init_mem p = some m →
    Mem.range_perm m b 0 (init_data_list_size gv.gvar_init) Cur (perm_globvar gv)
    ∧ (∀ ofs k p, Mem.perm m b ofs k p →
          (0 ≤ ofs ∧ ofs < init_data_list_size gv.gvar_init) ∧ perm_order (perm_globvar gv) p)
    ∧ (gv.gvar_volatile = false →
        load_store_init_data (globalenv p) m b 0 gv.gvar_init)
    ∧ (gv.gvar_volatile = false →
        Mem.loadbytes m b 0 (init_data_list_size gv.gvar_init) =
          some (bytes_of_init_data_list (globalenv p) gv.gvar_init)) := by
  intro p b gv m H H0
  rw [find_var_info_iff] at H
  exact init_mem_characterization_gen p m H0 b _ H

theorem init_mem_characterization_2 :
    ∀ (p : program F V) b fd m,
    find_funct_ptr (globalenv p) b = some fd →
    init_mem p = some m →
    Mem.perm m b 0 Cur permission.Nonempty
    ∧ (∀ ofs k p, Mem.perm m b ofs k p → ofs = 0 ∧ p = permission.Nonempty) := by
  intro p b fd m H H0
  rw [find_funct_ptr_iff] at H
  exact init_mem_characterization_gen p m H0 b _ H

/-! ## Compatibility with memory injections -/

section INITMEM_INJ

variable (ge : t F V)
variable (thr : Values.block)
variable (symb_inject : ∀ id b, find_symbol ge id = some b → Plt b thr)

omit ge in
theorem store_zeros_neutral :
    ∀ m b p n m',
    Mem.inject_neutral thr m →
    Plt b thr →
    store_zeros m b p n = some m' →
    Mem.inject_neutral thr m' := by
  intro m b p n
  induction m, p, n using store_zeros.induct b with
  | case1 m p n h =>
    intro m' H _ H1; rw [store_zeros, dif_pos h] at H1; cases H1; exact H
  | case2 m p n h m'' E ih =>
    intro m' H H0 H1; rw [store_zeros, dif_neg h, E] at H1
    exact ih m' (Mem.store_inject_neutral _ _ _ _ _ _ _ E H H0 (.inject_int _)) H0 H1
  | case3 m p n h E =>
    intro m' _ _ H1; rw [store_zeros, dif_neg h, E] at H1; cases H1

include symb_inject in
theorem store_init_data_neutral :
    ∀ m b p id m',
    Mem.inject_neutral thr m →
    Plt b thr →
    store_init_data ge m b p id = some m' →
    Mem.inject_neutral thr m' := by
  intro m b p id m' H H0 H1
  cases id <;> simp only [store_init_data] at H1
  case Init_space z => cases H1; exact H
  case Init_addrof i i0 =>
    cases E : find_symbol ge i with
    | none => rw [E] at H1; cases H1
    | some b' =>
      rw [E] at H1
      apply Mem.store_inject_neutral _ _ _ _ _ _ _ H1 H H0
      apply Values.Val.inject.inject_ptr _ _ _ _ 0
      · unfold Mem.flat_inj; rw [if_pos (symb_inject i b' E)]
      · exact (Ptrofs.add_zero i0).symm
  case Init_int8 => exact Mem.store_inject_neutral _ _ _ _ _ _ _ H1 H H0 (.inject_int _)
  case Init_int16 => exact Mem.store_inject_neutral _ _ _ _ _ _ _ H1 H H0 (.inject_int _)
  case Init_int32 => exact Mem.store_inject_neutral _ _ _ _ _ _ _ H1 H H0 (.inject_int _)
  case Init_int64 => exact Mem.store_inject_neutral _ _ _ _ _ _ _ H1 H H0 (.inject_long _)
  case Init_float32 => exact Mem.store_inject_neutral _ _ _ _ _ _ _ H1 H H0 (.inject_single _)
  case Init_float64 => exact Mem.store_inject_neutral _ _ _ _ _ _ _ H1 H H0 (.inject_float _)

include symb_inject in
theorem store_init_data_list_neutral :
    ∀ b idl m p m',
    Mem.inject_neutral thr m →
    Plt b thr →
    store_init_data_list ge m b p idl = some m' →
    Mem.inject_neutral thr m' := by
  intro b idl
  induction idl with
  | nil => intro m p m' H _ H1; simp only [store_init_data_list] at H1; cases H1; exact H
  | cons a idl ih =>
    intro m p m' H H0 H1
    simp only [store_init_data_list] at H1
    cases E : store_init_data ge m b p a with
    | none => rw [E] at H1; cases H1
    | some m1 =>
      rw [E] at H1
      exact ih m1 _ m' (store_init_data_neutral ge thr symb_inject _ _ _ _ _ H H0 E) H0 H1

include symb_inject in
theorem alloc_global_neutral :
    ∀ idg m m',
    alloc_global ge m idg = some m' →
    Mem.inject_neutral thr m →
    Plt (Mem.nextblock m) thr →
    Mem.inject_neutral thr m' := by
  intro idg m m' H H0 H1
  obtain ⟨id, g⟩ := idg
  cases g with
  | Gfun f =>
    simp only [alloc_global] at H
    cases A : Mem.alloc m 0 1 with
    | mk m1 b =>
      rw [A] at H
      have hb : Plt b thr := by rw [Mem.alloc_result A]; exact H1
      exact Mem.drop_inject_neutral _ _ _ _ _ _ _ H
        (Mem.alloc_inject_neutral _ _ _ _ _ _ A H0 H1) hb
  | Gvar v =>
    simp only [alloc_global] at H
    cases A : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
    | mk m1 b =>
      rw [A] at H; simp only at H
      cases Z : store_zeros m1 b 0 (init_data_list_size v.gvar_init) with
      | none => rw [Z] at H; cases H
      | some m2 =>
        rw [Z] at H; simp only at H
        cases S : store_init_data_list ge m2 b 0 v.gvar_init with
        | none => rw [S] at H; cases H
        | some m3 =>
          rw [S] at H; simp only at H
          have hb : Plt b thr := by rw [Mem.alloc_result A]; exact H1
          apply Mem.drop_inject_neutral _ _ _ _ _ _ _ H _ hb
          apply store_init_data_list_neutral ge thr symb_inject b _ m2 _ _ _ hb S
          apply store_zeros_neutral thr m1 b _ _ _ _ hb Z
          exact Mem.alloc_inject_neutral _ _ _ _ _ _ A H0 H1

omit ge in
theorem advance_next_le : ∀ (gl : List (ident × globdef F V)) x, Ple x (advance_next gl x) := by
  intro gl
  induction gl with
  | nil => intro x; exact Ple_refl x
  | cons a gl ih => intro x; exact Ple_trans _ _ _ (Ple_succ x) (ih _)

include symb_inject in
theorem alloc_globals_neutral :
    ∀ gl m m',
    alloc_globals ge m gl = some m' →
    Mem.inject_neutral thr m →
    Ple (Mem.nextblock m') thr →
    Mem.inject_neutral thr m' := by
  intro gl
  induction gl with
  | nil => intro m m' H H0 _; simp only [alloc_globals] at H; cases H; exact H0
  | cons a gl ih =>
    intro m m' H H0 H1
    have EQ := alloc_globals_nextblock ge _ _ _ H
    simp only [alloc_globals] at H
    cases E : alloc_global ge m a with
    | none => rw [E] at H; cases H
    | some m1 =>
      rw [E] at H
      apply ih m1 m' H _ H1
      apply alloc_global_neutral ge thr symb_inject a m m1 E H0
      have : Ple (Mem.nextblock m + 1) (Mem.nextblock m') := by
        rw [EQ]; exact advance_next_le gl _
      extlia

end INITMEM_INJ

theorem initmem_inject :
    ∀ (p : program F V) m,
    init_mem p = some m →
    Mem.inject (Mem.flat_inj (Mem.nextblock m)) m m := by
  intro p m H
  apply Mem.neutral_inject
  exact alloc_globals_neutral _ _ (fun id b h => find_symbol_not_fresh p id b m H h) _ _ _ H
    (Mem.empty_inject_neutral _) (Ple_refl _)

/-! ## Sufficient and necessary conditions for the initial memory to exist. -/

/-! Alignment properties -/

def init_data_alignment (i : init_data) : Int :=
  match i with
  | Init_int8 _n => 1
  | Init_int16 _n => 2
  | Init_int32 _n => 4
  | Init_int64 _n => 8
  | Init_float32 _n => 4
  | Init_float64 _n => 4
  | Init_addrof _symb _ofs => if Archi.ptr64 then 8 else 4
  | Init_space _n => 1

def init_data_list_aligned (p : Int) (il : List init_data) : Prop :=
  match il with
  | [] => True
  | i1 :: il => (init_data_alignment i1 ∣ p) ∧ init_data_list_aligned (p + init_data_size i1) il

section INITMEM_INVERSION

variable (ge : t F V)

theorem store_init_data_aligned :
    ∀ m b p i m',
    store_init_data ge m b p i = some m' →
    (init_data_alignment i ∣ p) := by
  intro m b p i m' H
  have DFL : ∀ chunk v,
      Mem.store chunk m b p v = some m' →
      align_chunk chunk = init_data_alignment i →
      (init_data_alignment i ∣ p) := by
    intro chunk v S E
    rw [← E]; exact (Mem.store_valid_access_3 S).2
  cases i <;> simp only [store_init_data] at H
  case Init_space z => exact Int.one_dvd _
  case Init_addrof i i0 =>
    cases E : find_symbol ge i with
    | none => rw [E] at H; cases H
    | some b' =>
      rw [E] at H
      exact DFL _ _ H (by unfold Mptr init_data_alignment; simp [Archi.ptr64, align_chunk])
  case Init_float64 f =>
    -- Lean: `align_chunk Mfloat64` is 4 on x86 (Archi.align_float64), as `init_data_alignment`.
    exact DFL _ _ H (by simp [align_chunk, init_data_alignment])
  all_goals exact DFL _ _ H (by simp [align_chunk, init_data_alignment])

theorem store_init_data_list_aligned :
    ∀ b il m p m',
    store_init_data_list ge m b p il = some m' →
    init_data_list_aligned p il := by
  intro b il
  induction il with
  | nil => intro m p m' _; trivial
  | cons i1 il ih =>
    intro m p m' H
    simp only [store_init_data_list] at H
    cases S1 : store_init_data ge m b p i1 with
    | none => rw [S1] at H; cases H
    | some m1 =>
      rw [S1] at H
      exact ⟨store_init_data_aligned ge _ _ _ _ _ S1, ih _ _ _ H⟩

theorem store_init_data_list_free_idents :
    ∀ b i o il m p m',
    store_init_data_list ge m b p il = some m' →
    Init_addrof i o ∈ il →
    ∃ b', find_symbol ge i = some b' := by
  intro b i o il
  induction il with
  | nil => intro m p m' _ h; cases h
  | cons i1 il ih =>
    intro m p m' H H0
    simp only [store_init_data_list] at H
    cases S1 : store_init_data ge m b p i1 with
    | none => rw [S1] at H; cases H
    | some m1 =>
      rw [S1] at H
      cases H0 with
      | head =>
        simp only [store_init_data] at S1
        cases E : find_symbol ge i with
        | none => rw [E] at S1; cases S1
        | some b' => exact ⟨b', rfl⟩
      | tail _ h => exact ih _ _ _ H h

end INITMEM_INVERSION

theorem init_mem_inversion :
    ∀ (p : program F V) m id v,
    init_mem p = some m →
    (id, Gvar v) ∈ p.prog_defs →
    init_data_list_aligned 0 v.gvar_init
    ∧ ∀ i o, Init_addrof i o ∈ v.gvar_init → ∃ b, find_symbol (globalenv p) i = some b := by
  intro p m id v
  unfold init_mem
  generalize globalenv p = ge
  generalize Mem.empty = m0
  generalize p.prog_defs = l
  revert m0 m
  induction l with
  | nil => intro m0 m _ h; cases h
  | cons idg1 defs ih =>
    intro mres m0 H H0
    simp only [alloc_globals] at H
    cases A : alloc_global ge m0 idg1 with
    | none => rw [A] at H; cases H
    | some m'' =>
      rw [A] at H
      cases H0 with
      | head =>
        simp only [alloc_global] at A
        cases AL : Mem.alloc m0 0 (init_data_list_size v.gvar_init) with
        | mk m1 b =>
          rw [AL] at A; simp only at A
          cases Z : store_zeros m1 b 0 (init_data_list_size v.gvar_init) with
          | none => rw [Z] at A; cases A
          | some m2 =>
            rw [Z] at A; simp only at A
            cases B : store_init_data_list ge m2 b 0 v.gvar_init with
            | none => rw [B] at A; cases A
            | some m3 =>
              exact ⟨store_init_data_list_aligned ge _ _ _ _ _ B,
                fun i o h => store_init_data_list_free_idents ge _ _ _ _ _ _ _ B h⟩
      | tail _ h => exact ih _ _ H h

section INITMEM_EXISTS

variable (ge : t F V)

omit ge in
theorem store_zeros_exists :
    ∀ m b p n,
    Mem.range_perm m b p (p + n) Cur Writable →
    ∃ m', store_zeros m b p n = some m' := by
  intro m b p n
  induction m, p, n using store_zeros.induct b with
  | case1 m p n h => intro _; exact ⟨m, by rw [store_zeros, dif_pos h]⟩
  | case2 m p n h m'' E ih =>
    intro PERM
    obtain ⟨m', hm'⟩ := ih (fun ofs hofs => Mem.perm_store_1 E _ _ _ _ (PERM ofs (by omega)))
    exact ⟨m', by rw [store_zeros, dif_neg h, E]; exact hm'⟩
  | case3 m p n h E =>
    intro PERM
    obtain ⟨m', STORE⟩ := Mem.valid_access_store m Mint8unsigned b p Values.Vzero
      ⟨fun ofs hofs => PERM ofs (by simp only [size_chunk] at hofs; omega), Int.one_dvd _⟩
    rw [E] at STORE; cases STORE

theorem store_init_data_exists :
    ∀ m b p i,
    Mem.range_perm m b p (p + init_data_size i) Cur Writable →
    (init_data_alignment i ∣ p) →
    (∀ id ofs, i = Init_addrof id ofs → ∃ b, find_symbol ge id = some b) →
    ∃ m', store_init_data ge m b p i = some m' := by
  intro m b p i H H0 H1
  have DFL : ∀ chunk v,
      init_data_size i = size_chunk chunk →
      init_data_alignment i = align_chunk chunk →
      ∃ m', Mem.store chunk m b p v = some m' := by
    intro chunk v E1 E2
    obtain ⟨m', STORE⟩ := Mem.valid_access_store m chunk b p v
      ⟨by rw [← E1]; exact H, by rw [← E2]; exact H0⟩
    exact ⟨m', STORE⟩
  cases i <;> simp only [store_init_data]
  case Init_space z => exact ⟨m, rfl⟩
  case Init_addrof i i0 =>
    obtain ⟨b1, FS⟩ := H1 i i0 rfl
    rw [FS]
    exact DFL _ _ (by unfold Mptr; simp [init_data_size, Archi.ptr64, size_chunk])
      (by unfold Mptr; simp [init_data_alignment, Archi.ptr64, align_chunk])
  all_goals exact DFL _ _ rfl (by simp [align_chunk, init_data_alignment])

theorem store_init_data_list_exists :
    ∀ b il m p,
    Mem.range_perm m b p (p + init_data_list_size il) Cur Writable →
    init_data_list_aligned p il →
    (∀ id ofs, Init_addrof id ofs ∈ il → ∃ b, find_symbol ge id = some b) →
    ∃ m', store_init_data_list ge m b p il = some m' := by
  intro b il
  induction il with
  | nil => intro m p _ _ _; exact ⟨m, rfl⟩
  | cons i1 il ih =>
    intro m p H H0 H1
    obtain ⟨A0, A1⟩ := H0
    have PL := init_data_list_size_pos il
    have P1 := init_data_size_pos i1
    obtain ⟨m1, S1⟩ := store_init_data_exists ge m b p i1
      (fun ofs hofs => H ofs (by simp only [init_data_list_size]; omega)) A0
      (fun id ofs e => H1 id ofs (by rw [e]; exact List.mem_cons_self ..))
    simp only [store_init_data_list, S1]
    apply ih m1 _ _ A1 (fun id ofs h => H1 id ofs (List.mem_cons_of_mem _ h))
    intro ofs hofs
    rw [← store_init_data_perm ge _ _ _ _ _ _ _ _ _ S1]
    exact H ofs (by simp only [init_data_list_size]; omega)

theorem alloc_global_exists :
    ∀ m idg,
    (match idg with
    | (_id, Gfun _f) => True
    | (_id, Gvar v) =>
          init_data_list_aligned 0 v.gvar_init
       ∧ ∀ i o, Init_addrof i o ∈ v.gvar_init → ∃ b, find_symbol ge i = some b) →
    ∃ m', alloc_global ge m idg = some m' := by
  intro m idg H
  obtain ⟨id, g⟩ := idg
  cases g with
  | Gfun f =>
    simp only [alloc_global]
    cases ALLOC : Mem.alloc m 0 1 with
    | mk m1 b =>
      obtain ⟨m2, DROP⟩ := Mem.range_perm_drop_2 m1 b 0 1 permission.Nonempty
        (fun ofs hofs => Mem.perm_alloc_2 ALLOC _ _ hofs)
      exact ⟨m2, DROP⟩
  | Gvar v =>
    obtain ⟨P, Q⟩ := H
    simp only [alloc_global]
    cases ALLOC : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
    | mk m1 b =>
      simp only
      have P1 : Mem.range_perm m1 b 0 (init_data_list_size v.gvar_init) Cur Freeable :=
        fun ofs hofs => Mem.perm_alloc_2 ALLOC _ _ hofs
      obtain ⟨m2, ZEROS⟩ := store_zeros_exists m1 b 0 (init_data_list_size v.gvar_init)
        (fun ofs hofs => Mem.perm_implies _ _ _ _ _ _ (P1 ofs (by omega)) (perm_F_any _))
      rw [ZEROS]; simp only
      have P2 : Mem.range_perm m2 b 0 (init_data_list_size v.gvar_init) Cur Freeable := by
        intro ofs hofs
        rw [← store_zeros_perm _ _ _ _ _ _ _ _ _ ZEROS]; exact P1 ofs hofs
      obtain ⟨m3, STORE⟩ := store_init_data_list_exists ge b v.gvar_init m2 0
        (fun ofs hofs => Mem.perm_implies _ _ _ _ _ _ (P2 ofs (by omega)) (perm_F_any _)) P Q
      rw [STORE]; simp only
      have P3 : Mem.range_perm m3 b 0 (init_data_list_size v.gvar_init) Cur Freeable := by
        intro ofs hofs
        rw [← store_init_data_list_perm ge _ _ _ _ _ _ _ _ _ STORE]; exact P2 ofs hofs
      obtain ⟨m4, DROP⟩ := Mem.range_perm_drop_2 m3 b 0 _ (perm_globvar v) P3
      exact ⟨m4, DROP⟩

end INITMEM_EXISTS

theorem init_mem_exists :
    ∀ (p : program F V),
    (∀ id v, (id, Gvar v) ∈ prog_defs p →
          init_data_list_aligned 0 v.gvar_init
       ∧ ∀ i o, Init_addrof i o ∈ v.gvar_init → ∃ b, find_symbol (globalenv p) i = some b) →
    ∃ m, init_mem p = some m := by
  intro p
  unfold init_mem
  generalize globalenv p = ge
  generalize Mem.empty = m
  generalize prog_defs p = l
  revert m
  induction l with
  | nil => intro m _; exact ⟨m, rfl⟩
  | cons idg l ih =>
    intro m H
    obtain ⟨m1, A1⟩ := alloc_global_exists ge m idg (by
      obtain ⟨id, g⟩ := idg
      cases g with
      | Gfun f => trivial
      | Gvar v => exact H id v (List.mem_cons_self ..))
    simp only [alloc_globals, A1]
    exact ih m1 (fun id v h => H id v (List.mem_cons_of_mem _ h))

end GENV

/-! # Commutation with program transformations -/

section MATCH_GENVS

variable {A B V W : Type} (R : globdef A V → globdef B W → Prop)

structure match_genvs (ge1 : t A V) (ge2 : t B W) : Prop where
  mge_next :
    genv_next ge2 = genv_next ge1
  mge_symb :
    ∀ id, PTree.get id (genv_symb ge2) = PTree.get id (genv_symb ge1)
  mge_defs :
    ∀ b, option_rel R (PTree.get b (genv_defs ge1)) (PTree.get b (genv_defs ge2))
export match_genvs (mge_next mge_symb mge_defs)

theorem add_global_match :
    ∀ ge1 ge2 id g1 g2,
    match_genvs R ge1 ge2 →
    R g1 g2 →
    match_genvs R (add_global ge1 (id, g1)) (add_global ge2 (id, g2)) := by
  intro ge1 ge2 id g1 g2 H H0
  obtain ⟨mge_next0, mge_symb0, mge_defs0⟩ := H
  constructor
  · simp only [add_global, mge_next0]
  · intro id0
    simp only [add_global, mge_next0]
    by_cases h0 : id0 = 0
    · subst h0; rw [PTree.get_zero, PTree.get_zero]
    rw [PTree.gsspec _ (Nat.pos_of_ne_zero h0), PTree.gsspec _ (Nat.pos_of_ne_zero h0)]
    split
    · rfl
    · exact mge_symb0 id0
  · intro b
    simp only [add_global, mge_next0]
    by_cases h0 : b = 0
    · subst h0; rw [PTree.get_zero, PTree.get_zero]; exact option_rel_none
    rw [PTree.gsspec _ (Nat.pos_of_ne_zero h0), PTree.gsspec _ (Nat.pos_of_ne_zero h0)]
    split
    · exact option_rel_some _ _ H0
    · exact mge_defs0 b

theorem add_globals_match :
    ∀ gl1 gl2,
    list_forall2 (fun idg1 idg2 => idg1.1 = idg2.1 ∧ R idg1.2 idg2.2) gl1 gl2 →
    ∀ ge1 ge2, match_genvs R ge1 ge2 →
    match_genvs R (add_globals ge1 gl1) (add_globals ge2 gl2) := by
  intro gl1 gl2 H
  induction H with
  | list_forall2_nil => intro ge1 ge2 h; exact h
  | list_forall2_cons a1 al b1 bl h _ ih =>
    intro ge1 ge2 H0
    obtain ⟨id1, g1⟩ := a1
    obtain ⟨id2, g2⟩ := b1
    obtain ⟨e, hR⟩ := h
    simp only at e hR
    subst e
    exact ih _ _ (add_global_match R _ _ _ _ _ H0 hR)

end MATCH_GENVS

section MATCH_PROGRAMS

-- Lean: Rocq's `Context` also binds `{LF: Linker F1} {LV: Linker V1}`, unused in this section.
variable {C F1 V1 F2 V2 : Type} [LC : Linker C]
variable {match_fundef : C → F1 → F2 → Prop}
variable {match_varinfo : V1 → V2 → Prop}
variable {ctx : C}
variable {p : program F1 V1}
variable {tp : program F2 V2}
variable (progmatch : match_program_gen match_fundef match_varinfo ctx p tp)

include progmatch in
theorem globalenvs_match :
    match_genvs (match_globdef match_fundef match_varinfo ctx) (globalenv p) (globalenv tp) := by
  apply add_globals_match _ _ _ progmatch.1
  constructor
  · rfl
  · intro id; rfl
  · intro b; simp only [empty_genv]; rw [PTree.gempty, PTree.gempty]; exact option_rel_none

include progmatch in
theorem find_def_match_2 :
    ∀ b, option_rel (match_globdef match_fundef match_varinfo ctx)
                    (find_def (globalenv p) b) (find_def (globalenv tp) b) :=
  (globalenvs_match progmatch).mge_defs

include progmatch in
theorem find_def_match :
    ∀ b g,
    find_def (globalenv p) b = some g →
    ∃ tg,
    find_def (globalenv tp) b = some tg ∧ match_globdef match_fundef match_varinfo ctx g tg := by
  intro b g H
  have R := find_def_match_2 progmatch b
  rw [H] at R
  generalize find_def (globalenv tp) b = o at R
  cases R with
  | option_rel_some _ y h => exact ⟨y, rfl, h⟩

include progmatch in
theorem find_funct_ptr_match :
    ∀ b f,
    find_funct_ptr (globalenv p) b = some f →
    ∃ cunit tf,
    find_funct_ptr (globalenv tp) b = some tf ∧ match_fundef cunit f tf ∧ linkorder cunit ctx := by
  intro b f H
  rw [find_funct_ptr_iff] at H
  obtain ⟨tg, P, Q⟩ := find_def_match progmatch b _ H
  cases Q with
  | @match_globdef_fun ctx' f1 f2 lo m =>
    exact ⟨ctx', f2, (find_funct_ptr_iff _ _ _).2 P, m, lo⟩

include progmatch in
theorem find_funct_match :
    ∀ v f,
    find_funct (globalenv p) v = some f →
    ∃ cunit tf,
    find_funct (globalenv tp) v = some tf ∧ match_fundef cunit f tf ∧ linkorder cunit ctx := by
  intro v f H
  obtain ⟨b, EQ⟩ := find_funct_inv _ _ _ H
  subst EQ
  rw [find_funct_find_funct_ptr] at H
  rw [find_funct_find_funct_ptr]
  exact find_funct_ptr_match progmatch b f H

include progmatch in
theorem find_var_info_match :
    ∀ b v,
    find_var_info (globalenv p) b = some v →
    ∃ tv,
    find_var_info (globalenv tp) b = some tv ∧ match_globvar match_varinfo v tv := by
  intro b v H
  rw [find_var_info_iff] at H
  obtain ⟨tg, P, Q⟩ := find_def_match progmatch b _ H
  cases Q with
  | @match_globdef_var v1 v2 m => exact ⟨v2, (find_var_info_iff _ _ _).2 P, m⟩

include progmatch in
theorem find_symbol_match :
    ∀ (s : ident),
    find_symbol (globalenv tp) s = find_symbol (globalenv p) s := by
  intro s; exact (globalenvs_match progmatch).mge_symb s

include progmatch in
theorem senv_match :
    Senv.equiv (to_senv (globalenv p)) (to_senv (globalenv tp)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact find_symbol_match progmatch
  · intro id
    show public_symbol (globalenv tp) id = public_symbol (globalenv p) id
    unfold public_symbol
    rw [find_symbol_match progmatch, globalenv_public, globalenv_public, progmatch.2.2]
  · intro b
    show block_is_volatile (globalenv tp) b = block_is_volatile (globalenv p) b
    unfold block_is_volatile find_var_info find_def
    have R := (globalenvs_match progmatch).mge_defs b
    generalize PTree.get b (genv_defs (globalenv p)) = o1 at R
    generalize PTree.get b (genv_defs (globalenv tp)) = o2 at R
    cases R with
    | option_rel_none => rfl
    | option_rel_some x y h =>
      cases h with
      | match_globdef_fun _ _ => rfl
      | match_globdef_var h2 =>
        cases h2 with
        | match_globvar_intro _ => rfl

include progmatch in
theorem store_init_data_list_match :
    ∀ idl m b ofs m',
    store_init_data_list (globalenv p) m b ofs idl = some m' →
    store_init_data_list (globalenv tp) m b ofs idl = some m' := by
  intro idl
  induction idl with
  | nil => intro m b ofs m' H; exact H
  | cons a idl ih =>
    intro m b ofs m' H
    simp only [store_init_data_list] at H ⊢
    cases S : store_init_data (globalenv p) m b ofs a with
    | none => rw [S] at H; cases H
    | some m1 =>
      rw [S] at H
      have X : store_init_data (globalenv tp) m b ofs a = some m1 := by
        cases a <;> simp only [store_init_data] at S ⊢ <;> try exact S
        rw [find_symbol_match progmatch]; exact S
      rw [X]; exact ih _ _ _ _ H

include progmatch in
theorem alloc_globals_match :
    ∀ gl1 gl2, list_forall2 (match_ident_globdef match_fundef match_varinfo ctx) gl1 gl2 →
    ∀ m m',
    alloc_globals (globalenv p) m gl1 = some m' →
    alloc_globals (globalenv tp) m gl2 = some m' := by
  intro gl1 gl2 H
  induction H with
  | list_forall2_nil => intro m m' H; exact H
  | list_forall2_cons a1 al b1 bl h _ ih =>
    intro m m' H
    simp only [alloc_globals] at H ⊢
    cases E : alloc_global (globalenv p) m a1 with
    | none => rw [E] at H; cases H
    | some m1 =>
      rw [E] at H
      have X : alloc_global (globalenv tp) m b1 = some m1 := by
        obtain ⟨id1, g1⟩ := a1
        obtain ⟨id2, g2⟩ := b1
        obtain ⟨e, h2⟩ := h
        simp only at e h2
        subst e
        cases h2 with
        | match_globdef_fun _ _ => exact E
        | match_globdef_var hv =>
          cases hv with
          | @match_globvar_intro i1 i2 init ro vo _ =>
            simp only [alloc_global] at E ⊢
            generalize Mem.alloc m 0 (init_data_list_size init) = r at E ⊢
            obtain ⟨m2, b⟩ := r
            · simp only at E ⊢
              cases Z : store_zeros m2 b 0 (init_data_list_size init) with
              | none => rw [Z] at E; cases E
              | some m3 =>
                rw [Z] at E; simp only at E ⊢
                cases S : store_init_data_list (globalenv p) m3 b 0 init with
                | none => rw [S] at E; cases E
                | some m4 =>
                  rw [S] at E
                  rw [store_init_data_list_match progmatch _ _ _ _ _ S]
                  exact E
      rw [X]; exact ih _ _ H

include progmatch in
theorem init_mem_match :
    ∀ m, init_mem p = some m → init_mem tp = some m := by
  intro m H
  exact alloc_globals_match progmatch _ _ progmatch.1 _ _ H

end MATCH_PROGRAMS

/-! Special case for partial transformations that do not depend on the compilation unit -/

section TRANSFORM_PARTIAL

variable {A B V : Type} [LA : Linker A] [LV : Linker V]
variable {transf : A → res B} {p : program A V} {tp : program B V}
variable (progmatch : match_program (fun _cu f tf => transf f = OK tf) Eq p tp)

include progmatch in
theorem find_funct_ptr_transf_partial :
    ∀ b f,
    find_funct_ptr (globalenv p) b = some f →
    ∃ tf,
    find_funct_ptr (globalenv tp) b = some tf ∧ transf f = OK tf := by
  intro b f H
  obtain ⟨cu, tf, P, Q, _⟩ := find_funct_ptr_match progmatch b f H
  exact ⟨tf, P, Q⟩

include progmatch in
theorem find_funct_transf_partial :
    ∀ v f,
    find_funct (globalenv p) v = some f →
    ∃ tf,
    find_funct (globalenv tp) v = some tf ∧ transf f = OK tf := by
  intro v f H
  obtain ⟨cu, tf, P, Q, _⟩ := find_funct_match progmatch v f H
  exact ⟨tf, P, Q⟩

include progmatch in
theorem find_symbol_transf_partial :
    ∀ (s : ident),
    find_symbol (globalenv tp) s = find_symbol (globalenv p) s :=
  find_symbol_match progmatch

include progmatch in
theorem senv_transf_partial :
    Senv.equiv (to_senv (globalenv p)) (to_senv (globalenv tp)) :=
  senv_match progmatch

include progmatch in
theorem init_mem_transf_partial :
    ∀ m, init_mem p = some m → init_mem tp = some m :=
  init_mem_match progmatch

end TRANSFORM_PARTIAL

/-! Special case for total transformations that do not depend on the compilation unit -/

section TRANSFORM_TOTAL

variable {A B V : Type} [LA : Linker A] [LV : Linker V]
variable {transf : A → B} {p : program A V} {tp : program B V}
variable (progmatch : match_program (fun _cu f tf => tf = transf f) Eq p tp)

include progmatch in
theorem find_funct_ptr_transf :
    ∀ b f,
    find_funct_ptr (globalenv p) b = some f →
    find_funct_ptr (globalenv tp) b = some (transf f) := by
  intro b f H
  obtain ⟨cu, tf, P, Q, _⟩ := find_funct_ptr_match progmatch b f H
  rw [P, Q]

include progmatch in
theorem find_funct_transf :
    ∀ v f,
    find_funct (globalenv p) v = some f →
    find_funct (globalenv tp) v = some (transf f) := by
  intro v f H
  obtain ⟨cu, tf, P, Q, _⟩ := find_funct_match progmatch v f H
  rw [P, Q]

include progmatch in
theorem find_symbol_transf :
    ∀ (s : ident),
    find_symbol (globalenv tp) s = find_symbol (globalenv p) s :=
  find_symbol_match progmatch

include progmatch in
theorem senv_transf :
    Senv.equiv (to_senv (globalenv p)) (to_senv (globalenv tp)) :=
  senv_match progmatch

include progmatch in
theorem init_mem_transf :
    ∀ m, init_mem p = some m → init_mem tp = some m :=
  init_mem_match progmatch

end TRANSFORM_TOTAL

end Genv

-- Rocq: Coercion Genv.to_senv: Genv.t >-> Senv.t.

end CompCert.Globalenvs

namespace CompCert.Globalenvs.Genv

variable {F V : Type}

-- Lean: Lean-only `@[simp]` projections of Rocq's coercion `Genv.to_senv` (Rocq computes them by
-- `simpl`), used by name in Deadcodeproof, Stackingproof and Unusedglobproof and by `simp`
-- everywhere `to_senv` occurs (ADAPTATIONS §8.3).
@[simp] theorem toSenv_findSymbol (ge : t F V) (id : AST.ident) :
    (to_senv ge).find_symbol id = find_symbol ge id := rfl
@[simp] theorem toSenv_publicSymbol (ge : t F V) (id : AST.ident) :
    (to_senv ge).public_symbol id = public_symbol ge id := rfl
@[simp] theorem toSenv_invertSymbol (ge : t F V) (b : Values.block) :
    (to_senv ge).invert_symbol b = invert_symbol ge b := rfl
@[simp] theorem toSenv_blockIsVolatile (ge : t F V) (b : Values.block) :
    (to_senv ge).block_is_volatile b = block_is_volatile ge b := rfl
@[simp] theorem toSenv_nextBlock (ge : t F V) :
    (to_senv ge).nextblock = ge.genv_next := rfl

end CompCert.Globalenvs.Genv

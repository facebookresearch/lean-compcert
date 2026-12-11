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
import CompCert.common.Errors
import CompCert.lib.Maps
import CompCert.common.AST
import CompCert.lib.Integers
import CompCert.common.Switch
import CompCert.x86.Op
import CompCert.backend.Registers
import CompCert.backend.CminorSel
import CompCert.backend.RTL
import CompCert.backend.RTLgen

-- Lean port of CompCert 3.17 backend/RTLgenspec.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.RTLgenspec

/-! Abstract specification of RTL generation -/

/-! In this module, we define inductive predicates that specify the
  translations from Cminor to RTL performed by the functions in module
  `RTLgen`.  We then show that these functions satisfy these relational
  specifications.  The relational specifications will then be used
  instead of the actual functions to show semantic equivalence between
  the source Cminor code and the the generated RTL code
  (see module `RTLgenproof`). -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Errors.
-- Rocq: Require Import Maps.
-- Rocq: Require Import AST.
-- Rocq: Require Import Integers.
-- Rocq: Require Import Switch.
-- Rocq: Require Import Op.
-- Rocq: Require Import Registers.
-- Rocq: Require Import CminorSel.
-- Rocq: Require Import RTL.
-- Rocq: Require Import RTLgen.
-- Lean: Rocq's `RTLgen.state` shadows `CminorSel.state` and `RTL.state` (imported earlier);
-- Lean reports the ambiguity, hence `hiding state`. Rocq's `bind` is written `RTLgen.bind` (Lean
-- core exports `Bind.bind` as `bind`).
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Integers CompCert.Switch CompCert.Op
  CompCert.Registers CompCert.RTLgen
open CompCert.CminorSel hiding state
open CompCert.RTL hiding state

/-! Lean: positivity (CONVENTIONS P3). Rocq's registers, nodes and the counters `st_nextreg`,
`st_nextnode` of the generator state are `positive`; in the port they are `Nat`, and the maps
(`PTree.gss`, `Regmap.gss`) need nonzero keys. The lemmas whose Rocq statement would be false at 0
take the premises `0 < s.st_nextreg` / `0 < s.st_nextnode` on their input state (or `0 < n` on a
node), and the relations below carry a premise `0 < r` where Rocq introduces a register that no
other premise constrains (`target_reg_other`, `return_reg_ok_some`, `reg_map_ok_novar`, `tr_Elet`,
`tr_CElet`, `tr_XElet`, `tr_builtin_res_fresh`; `tr_function_intro` has `0 < s0.st_nextreg`).
All of them hold for the translation of a function, which starts from `init_state` (counters 1):
`transl_function_charact` has Rocq's statement. -/

/-! # Reasoning about monadic computations -/

/-- The tactics below simplify hypotheses of the form `f ... = OK x s i`
  where `f` is a monadic computation.  For instance, the hypothesis
  `(do x <- a; b) s = OK y s' i` will generate the additional witnesses
  `x`, `s1`, `i1`, `i'` and the additional hypotheses
  `a s = OK x s1 i1` and `b x s1 = OK y s' i'`, reflecting the fact that
  both monadic computations `a` and `b` succeeded. -/
theorem bind_inversion :
    ∀ {A B : Type} (f : mon A) (g : A → mon B)
      (y : B) (s1 s3 : state) (i : state_incr s1 s3),
    RTLgen.bind f g s1 = .OK y s3 i →
    ∃ x, ∃ s2, ∃ i1, ∃ i2,
    f s1 = .OK x s2 i1 ∧ g x s2 = .OK y s3 i2 := by
  intro A B f g y s1 s3 i H
  unfold RTLgen.bind at H
  split at H
  · cases H
  · rename_i a s' i1 hf
    split at H
    · cases H
    · rename_i b s'' i2 hg
      cases H
      exact ⟨a, s', i1, i2, hf, hg⟩

theorem bind2_inversion :
    ∀ {A B C : Type} (f : mon (A × B)) (g : A → B → mon C)
      (z : C) (s1 s3 : state) (i : state_incr s1 s3),
    bind2 f g s1 = .OK z s3 i →
    ∃ x, ∃ y, ∃ s2, ∃ i1, ∃ i2,
    f s1 = .OK (x, y) s2 i1 ∧ g x y s2 = .OK z s3 i2 := by
  intro A B C f g z s1 s3 i H
  unfold bind2 at H
  obtain ⟨⟨x, y⟩, s2, i1, i2, P, Q⟩ := bind_inversion _ _ _ _ _ _ H
  exact ⟨x, y, s2, i1, i2, P, Q⟩

-- Rocq: Ltac monadInv1 H := ... (inversion of `OK`/`Error`/`ret`/`error`/`bind`/`bind2` equations)
-- Rocq: Ltac monadInv H := ... (`monadInv1` after unfolding the head function)
-- Lean: the proofs below use `bind_inversion`, `bind2_inversion` and the private inversion lemmas
-- `ret_inv`, `error_inv`.

-- Lean: inversion of `ret` and `error` (Rocq's `monadInv1` cases for them).
private theorem ret_inv {A : Type} {x y : A} {s s' : state} {i : state_incr s s'}
    (H : ret x s = .OK y s' i) : y = x ∧ s' = s := by
  unfold ret at H; cases H; exact ⟨rfl, rfl⟩

-- Lean: see `ret_inv`.
private theorem error_inv {A : Type} {msg : Errors.errmsg} {y : A} {s s' : state}
    {i : state_incr s s'} (H : error msg s = .OK y s' i) : False := by
  unfold error at H; cases H

/-! # Monotonicity properties of the state -/

-- Rocq: Global Hint Resolve state_incr_refl: rtlg.

theorem instr_at_incr :
    ∀ s1 s2 n i,
    state_incr s1 s2 → (s1.st_code ! n) = some i → (s2.st_code ! n) = some i := by
  intro s1 s2 n i H H0
  cases H with
  | state_incr_intro _ _ H3 =>
    rcases H3 n with h | h
    · rw [H0] at h; cases h
    · rw [h]; exact H0

-- Rocq: Global Hint Resolve instr_at_incr: rtlg.

/-! The following tactic saturates the hypotheses with
  `state_incr` properties that follow by transitivity from
  the known hypotheses. -/

-- Rocq: Ltac saturateTrans := ... (adds `state_incr_trans` consequences to the context)

/-! # Validity and freshness of registers -/

/-- An RTL pseudo-register is valid in a given state if it was created
  earlier, that is, it is less than the next fresh register of the state.
  Otherwise, the pseudo-register is said to be fresh. -/
def reg_valid (r : reg) (s : state) : Prop :=
  Plt r s.st_nextreg

def reg_fresh (r : reg) (s : state) : Prop :=
  ¬(Plt r s.st_nextreg)

theorem valid_fresh_absurd :
    ∀ r s, reg_valid r s → reg_fresh r s → False := by
  intro r s h1 h2; exact h2 h1

-- Rocq: Global Hint Resolve valid_fresh_absurd: rtlg.

theorem valid_fresh_different :
    ∀ r1 r2 s, reg_valid r1 s → reg_fresh r2 s → r1 ≠ r2 := by
  intro r1 r2 s h1 h2 heq; subst r2; exact h2 h1

-- Rocq: Global Hint Resolve valid_fresh_different: rtlg.

theorem reg_valid_incr :
    ∀ r s1 s2, state_incr s1 s2 → reg_valid r s1 → reg_valid r s2 := by
  intro r s1 s2 INCR
  cases INCR with
  | state_incr_intro _ H2 _ =>
    intro h; exact Plt_Ple_trans _ _ _ h H2

-- Rocq: Global Hint Resolve reg_valid_incr: rtlg.

theorem reg_fresh_decr :
    ∀ r s1 s2, state_incr s1 s2 → reg_fresh r s2 → reg_fresh r s1 := by
  intro r s1 s2 INCR h h1
  exact h (reg_valid_incr r s1 s2 INCR h1)

-- Rocq: Global Hint Resolve reg_fresh_decr: rtlg.

/-- Validity of a list of registers. -/
def regs_valid (rl : List reg) (s : state) : Prop :=
  ∀ r, r ∈ rl → reg_valid r s

theorem regs_valid_nil :
    ∀ s, regs_valid [] s := by
  intro s r h; cases h

-- Rocq: Global Hint Resolve regs_valid_nil: rtlg.

theorem regs_valid_cons :
    ∀ r1 rl s,
    reg_valid r1 s → regs_valid rl s → regs_valid (r1 :: rl) s := by
  intro r1 rl s H H0 r H1
  rcases List.mem_cons.mp H1 with rfl | h
  · exact H
  · exact H0 r h

theorem regs_valid_app :
    ∀ rl1 rl2 s,
    regs_valid rl1 s → regs_valid rl2 s → regs_valid (rl1 ++ rl2) s := by
  intro rl1 rl2 s H H0 r H1
  rcases List.mem_append.mp H1 with h | h
  · exact H r h
  · exact H0 r h

theorem regs_valid_incr :
    ∀ s1 s2 rl, state_incr s1 s2 → regs_valid rl s1 → regs_valid rl s2 := by
  intro s1 s2 rl H H0 r h
  exact reg_valid_incr r s1 s2 H (H0 r h)

-- Rocq: Global Hint Resolve regs_valid_incr: rtlg.

/-- A register is ``in'' a mapping if it is associated with a Cminor
  local or let-bound variable. -/
def reg_in_map (m : mapping) (r : reg) : Prop :=
  (∃ id, (m.map_vars ! id) = some r) ∨ r ∈ m.map_letvars

/-- A compilation environment (mapping) is valid in a given state if
  the registers associated with Cminor local variables and let-bound variables
  are valid in the state. -/
def map_valid (m : mapping) (s : state) : Prop :=
  ∀ r, reg_in_map m r → reg_valid r s

theorem map_valid_incr :
    ∀ s1 s2 m,
    state_incr s1 s2 → map_valid m s1 → map_valid m s2 := by
  intro s1 s2 m H H0 r h
  exact reg_valid_incr r s1 s2 H (H0 r h)

-- Rocq: Global Hint Resolve map_valid_incr: rtlg.

/-! # Properties of basic operations over the state -/

/-- Properties of `add_instr`. -/
theorem add_instr_at :
    ∀ s1 s2 incr i n,
    0 < s1.st_nextnode →
    add_instr i s1 = .OK n s2 incr → (s2.st_code ! n) = some i := by
  intro s1 s2 incr i n POS H
  unfold add_instr at H
  cases H
  exact PTree.gss _ POS _ _

-- Rocq: Global Hint Resolve add_instr_at: rtlg.

/-- Properties of `update_instr`. -/
theorem update_instr_at :
    ∀ n i s1 s2 incr u,
    0 < n →
    update_instr n i s1 = .OK u s2 incr → (s2.st_code ! n) = some i := by
  intro n i s1 s2 incr u POS H
  unfold update_instr at H
  revert H
  cases plt n s1.st_nextnode with
  | isFalse _ => intro H; cases H
  | isTrue LT =>
    cases check_empty_node s1 n with
    | inr _ => intro H; cases H
    | inl EMPTY =>
      intro H
      cases H
      exact PTree.gss _ POS _ _

-- Rocq: Global Hint Resolve update_instr_at: rtlg.

/-- Properties of `new_reg`. -/
theorem new_reg_valid :
    ∀ s1 s2 r i,
    new_reg s1 = .OK r s2 i → reg_valid r s2 := by
  intro s1 s2 r i H
  unfold new_reg at H
  cases H
  exact Plt_succ _

-- Rocq: Global Hint Resolve new_reg_valid: rtlg.

theorem new_reg_fresh :
    ∀ s1 s2 r i,
    new_reg s1 = .OK r s2 i → reg_fresh r s1 := by
  intro s1 s2 r i H
  unfold new_reg at H
  cases H
  exact Plt_strict _

-- Rocq: Global Hint Resolve new_reg_fresh: rtlg.

theorem new_reg_not_in_map :
    ∀ s1 s2 m r i,
    new_reg s1 = .OK r s2 i → map_valid m s1 → ¬(reg_in_map m r) := by
  intro s1 s2 m r i H H0 H1
  exact valid_fresh_absurd r s1 (H0 r H1) (new_reg_fresh s1 s2 r i H)

-- Rocq: Global Hint Resolve new_reg_not_in_map: rtlg.

-- Lean: the register returned by `new_reg` is the input counter (positivity, P3).
private theorem new_reg_eq {s1 s2 : state} {r : reg} {i : state_incr s1 s2}
    (H : new_reg s1 = .OK r s2 i) : r = s1.st_nextreg := by
  unfold new_reg at H; cases H; rfl

/-! # Properties of operations over compilation environments -/

theorem init_mapping_valid :
    ∀ s, map_valid init_mapping s := by
  intro s r h
  rcases h with ⟨id, A⟩ | B
  · simp only [init_mapping] at A; rw [PTree.gempty] at A; cases A
  · simp only [init_mapping] at B; cases B

/-- Properties of `find_var`. -/
theorem find_var_in_map :
    ∀ s1 s2 map name r i,
    find_var map name s1 = .OK r s2 i → reg_in_map map r := by
  intro s1 s2 map name r i H
  unfold find_var at H
  revert H
  cases h : (map.map_vars ! name) with
  | none => intro H; exact (error_inv H).elim
  | some r' =>
    intro H
    obtain ⟨rfl, rfl⟩ := ret_inv H
    exact .inl ⟨name, h⟩

-- Rocq: Global Hint Resolve find_var_in_map: rtlg.

theorem find_var_valid :
    ∀ s1 s2 map name r i,
    find_var map name s1 = .OK r s2 i → map_valid map s1 → reg_valid r s1 := by
  intro s1 s2 map name r i H H0
  exact H0 r (find_var_in_map s1 s2 map name r i H)

-- Rocq: Global Hint Resolve find_var_valid: rtlg.

/-- Properties of `find_letvar`. -/
theorem find_letvar_in_map :
    ∀ s1 s2 map idx r i,
    find_letvar map idx s1 = .OK r s2 i → reg_in_map map r := by
  intro s1 s2 map idx r i H
  unfold find_letvar at H
  revert H
  cases h : map.map_letvars[idx]? with
  | none => intro H; exact (error_inv H).elim
  | some r' =>
    intro H
    obtain ⟨rfl, rfl⟩ := ret_inv H
    exact .inr (nth_error_in idx _ _ h)

-- Rocq: Global Hint Resolve find_letvar_in_map: rtlg.

theorem find_letvar_valid :
    ∀ s1 s2 map idx r i,
    find_letvar map idx s1 = .OK r s2 i → map_valid map s1 → reg_valid r s1 := by
  intro s1 s2 map idx r i H H0
  exact H0 r (find_letvar_in_map s1 s2 map idx r i H)

-- Rocq: Global Hint Resolve find_letvar_valid: rtlg.

-- Lean: `find_var` and `find_letvar` return the bound register and leave the state unchanged
-- (Rocq's `monadInv` on their definitions).
private theorem find_var_inv {map : mapping} {name : AST.ident} {s1 s2 : state} {r : reg}
    {i : state_incr s1 s2} (H : find_var map name s1 = .OK r s2 i) :
    (map.map_vars ! name) = some r ∧ s2 = s1 := by
  unfold find_var at H
  revert H
  cases h : (map.map_vars ! name) with
  | none => intro H; exact (error_inv H).elim
  | some r' => intro H; obtain ⟨rfl, rfl⟩ := ret_inv H; exact ⟨rfl, rfl⟩

-- Lean: see `find_var_inv`.
private theorem find_letvar_inv {map : mapping} {idx : Nat} {s1 s2 : state} {r : reg}
    {i : state_incr s1 s2} (H : find_letvar map idx s1 = .OK r s2 i) :
    map.map_letvars[idx]? = some r ∧ s2 = s1 := by
  unfold find_letvar at H
  revert H
  cases h : map.map_letvars[idx]? with
  | none => intro H; exact (error_inv H).elim
  | some r' => intro H; obtain ⟨rfl, rfl⟩ := ret_inv H; exact ⟨rfl, rfl⟩

/-- Properties of `add_var`. -/
theorem add_var_valid :
    ∀ s1 s2 map1 map2 name r i,
    add_var map1 name s1 = .OK (r, map2) s2 i →
    map_valid map1 s1 →
    reg_valid r s2 ∧ map_valid map2 s2 := by
  intro s1 s2 map1 map2 name r i H H0
  unfold add_var at H
  obtain ⟨x, s, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ H
  obtain ⟨EQ2, rfl⟩ := ret_inv EQ1
  cases EQ2
  refine ⟨new_reg_valid _ _ _ _ EQ, ?_⟩
  intro r' h
  rcases h with ⟨id, A⟩ | B
  · simp only at A
    by_cases hid : id = name
    · subst hid
      have hpos : 0 < id := by
        rcases Nat.eq_zero_or_pos id with h0 | h0
        · subst h0; rw [PTree.get_zero] at A; cases A
        · exact h0
      rw [PTree.gss _ hpos] at A; cases A
      exact new_reg_valid _ _ _ _ EQ
    · rw [PTree.gso _ _ _ _ hid] at A
      exact reg_valid_incr _ _ _ INCR1 (H0 r' (.inl ⟨id, A⟩))
  · exact reg_valid_incr _ _ _ INCR1 (H0 r' (.inr B))

theorem add_var_find :
    ∀ s1 s2 map name r map' i,
    0 < name →
    add_var map name s1 = .OK (r, map') s2 i → (map'.map_vars ! name) = some r := by
  intro s1 s2 map name r map' i POS H
  unfold add_var at H
  obtain ⟨x, s, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ H
  obtain ⟨EQ2, rfl⟩ := ret_inv EQ1
  cases EQ2
  exact PTree.gss _ POS _ _

theorem add_vars_valid :
    ∀ namel s1 s2 map1 map2 rl i,
    add_vars map1 namel s1 = .OK (rl, map2) s2 i →
    map_valid map1 s1 →
    regs_valid rl s2 ∧ map_valid map2 s2 := by
  intro namel
  induction namel with
  | nil =>
    intro s1 s2 map1 map2 rl i H H0
    unfold add_vars at H
    obtain ⟨EQ, rfl⟩ := ret_inv H
    cases EQ
    exact ⟨regs_valid_nil _, H0⟩
  | cons a namel IHnamel =>
    intro s1 s2 map1 map2 rl i H H0
    unfold add_vars at H
    obtain ⟨rl1, map3, s, INCR1, INCR2, EQ, H⟩ := bind2_inversion _ _ _ _ _ _ H
    obtain ⟨r1, map4, s', INCR3, INCR4, EQ1, H⟩ := bind2_inversion _ _ _ _ _ _ H
    obtain ⟨EQ2, rfl⟩ := ret_inv H
    cases EQ2
    obtain ⟨A, B⟩ := IHnamel _ _ _ _ _ _ EQ H0
    obtain ⟨C, D⟩ := add_var_valid _ _ _ _ _ _ _ EQ1 B
    exact ⟨regs_valid_cons _ _ _ C (regs_valid_incr _ _ _ INCR3 A), D⟩

theorem add_var_letenv :
    ∀ map1 id s1 r map2 s2 i,
    add_var map1 id s1 = .OK (r, map2) s2 i →
    map2.map_letvars = map1.map_letvars := by
  intro map1 id s1 r map2 s2 i H
  unfold add_var at H
  obtain ⟨x, s, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ H
  obtain ⟨EQ2, rfl⟩ := ret_inv EQ1
  cases EQ2
  rfl

theorem add_vars_letenv :
    ∀ il map1 s1 rl map2 s2 i,
    add_vars map1 il s1 = .OK (rl, map2) s2 i →
    map2.map_letvars = map1.map_letvars := by
  intro il
  induction il with
  | nil =>
    intro map1 s1 rl map2 s2 i H
    unfold add_vars at H
    obtain ⟨EQ, rfl⟩ := ret_inv H
    cases EQ
    rfl
  | cons a il IHil =>
    intro map1 s1 rl map2 s2 i H
    unfold add_vars at H
    obtain ⟨rl1, map3, s, INCR1, INCR2, EQ, H⟩ := bind2_inversion _ _ _ _ _ _ H
    obtain ⟨r1, map4, s', INCR3, INCR4, EQ1, H⟩ := bind2_inversion _ _ _ _ _ _ H
    obtain ⟨EQ2, rfl⟩ := ret_inv H
    cases EQ2
    exact (add_var_letenv _ _ _ _ _ _ _ EQ1).trans (IHil _ _ _ _ _ _ EQ)

/-- Properties of `add_letvar`. -/
theorem add_letvar_valid :
    ∀ map s r,
    map_valid map s →
    reg_valid r s →
    map_valid (add_letvar map r) s := by
  intro map s r H H0 r' H1
  rcases H1 with ⟨id, A⟩ | B
  · exact H r' (.inl ⟨id, A⟩)
  · rcases List.mem_cons.mp B with rfl | h
    · exact H0
    · exact H r' (.inr h)

/-! # Properties of `alloc_reg` and `alloc_regs` -/

theorem alloc_reg_valid :
    ∀ a s1 s2 map r i,
    map_valid map s1 →
    alloc_reg map a s1 = .OK r s2 i → reg_valid r s2 := by
  intro a s1 s2 map r i H H0
  cases a with
  | Evar id =>
    obtain ⟨_, rfl⟩ := find_var_inv H0
    exact find_var_valid _ _ _ _ _ _ H0 H
  | Eletvar n =>
    obtain ⟨_, rfl⟩ := find_letvar_inv H0
    exact find_letvar_valid _ _ _ _ _ _ H0 H
  | _ => exact new_reg_valid _ _ _ _ H0

-- Rocq: Global Hint Resolve alloc_reg_valid: rtlg.

theorem alloc_reg_fresh_or_in_map :
    ∀ map a s r s' i,
    map_valid map s →
    alloc_reg map a s = .OK r s' i →
    reg_in_map map r ∨ reg_fresh r s := by
  intro map a s r s' i H H0
  cases a with
  | Evar id => exact .inl (find_var_in_map _ _ _ _ _ _ H0)
  | Eletvar n => exact .inl (find_letvar_in_map _ _ _ _ _ _ H0)
  | _ => exact .inr (new_reg_fresh _ _ _ _ H0)

theorem alloc_regs_valid :
    ∀ al s1 s2 map rl i,
    map_valid map s1 →
    alloc_regs map al s1 = .OK rl s2 i →
    regs_valid rl s2 := by
  intro al
  match al with
  | .Enil =>
    intro s1 s2 map rl i H H0
    unfold alloc_regs at H0
    obtain ⟨rfl, rfl⟩ := ret_inv H0
    exact regs_valid_nil _
  | .Econs a al =>
    intro s1 s2 map rl i H H0
    unfold alloc_regs at H0
    obtain ⟨r, s, INCR1, INCR2, EQ, H0⟩ := bind_inversion _ _ _ _ _ _ H0
    obtain ⟨rl1, s', INCR3, INCR4, EQ1, H0⟩ := bind_inversion _ _ _ _ _ _ H0
    obtain ⟨rfl, rfl⟩ := ret_inv H0
    exact regs_valid_cons _ _ _
      (reg_valid_incr _ _ _ INCR3 (alloc_reg_valid _ _ _ _ _ _ H EQ))
      ((alloc_regs_valid al) _ _ _ _ _ (map_valid_incr _ _ _ INCR1 H) EQ1)

-- Rocq: Global Hint Resolve alloc_regs_valid: rtlg.

theorem alloc_regs_fresh_or_in_map :
    ∀ map al s rl s' i,
    map_valid map s →
    alloc_regs map al s = .OK rl s' i →
    ∀ r, r ∈ rl → reg_in_map map r ∨ reg_fresh r s := by
  intro map al
  match al with
  | .Enil =>
    intro s rl s' i H H0 r H1
    unfold alloc_regs at H0
    obtain ⟨rfl, rfl⟩ := ret_inv H0
    cases H1
  | .Econs a al =>
    intro s rl s' i H H0 r H1
    unfold alloc_regs at H0
    obtain ⟨r1, s1, INCR1, INCR2, EQ, H0⟩ := bind_inversion _ _ _ _ _ _ H0
    obtain ⟨rl1, s2, INCR3, INCR4, EQ1, H0⟩ := bind_inversion _ _ _ _ _ _ H0
    obtain ⟨rfl, rfl⟩ := ret_inv H0
    rcases List.mem_cons.mp H1 with rfl | h
    · exact alloc_reg_fresh_or_in_map _ _ _ _ _ _ H EQ
    · rcases (alloc_regs_fresh_or_in_map map al) _ _ _ _ (map_valid_incr _ _ _ INCR1 H) EQ1 r h with A | B
      · exact .inl A
      · exact .inr (reg_fresh_decr _ _ _ INCR1 B)

theorem alloc_optreg_valid :
    ∀ dest s1 s2 map r i,
    map_valid map s1 →
    alloc_optreg map dest s1 = .OK r s2 i → reg_valid r s2 := by
  intro dest s1 s2 map r i H H0
  cases dest with
  | some id =>
    obtain ⟨_, rfl⟩ := find_var_inv H0
    exact find_var_valid _ _ _ _ _ _ H0 H
  | none => exact new_reg_valid _ _ _ _ H0

-- Rocq: Global Hint Resolve alloc_optreg_valid: rtlg.

theorem alloc_optreg_fresh_or_in_map :
    ∀ map dest s r s' i,
    map_valid map s →
    alloc_optreg map dest s = .OK r s' i →
    reg_in_map map r ∨ reg_fresh r s := by
  intro map dest s r s' i H H0
  cases dest with
  | some id => exact .inl (find_var_in_map _ _ _ _ _ _ H0)
  | none => exact .inr (new_reg_fresh _ _ _ _ H0)

/-- A register is an adequate target for holding the value of an
  expression if
- either the register is associated with a Cminor let-bound variable
  or a Cminor local variable;
- or the register is not associated with any Cminor variable
  and does not belong to the preserved set `pr`. -/
inductive target_reg_ok (map : mapping) (pr : List reg) : expr → reg → Prop where
  | target_reg_var :
      ∀ id r,
      (map.map_vars ! id) = some r →
      target_reg_ok map pr (Evar id) r
  | target_reg_letvar :
      ∀ idx r,
      map.map_letvars[idx]? = some r →
      target_reg_ok map pr (Eletvar idx) r
  | target_reg_other :
      ∀ a r,
      ¬(reg_in_map map r) → 0 < r → ¬ r ∈ pr →
      target_reg_ok map pr a r

export target_reg_ok (target_reg_var target_reg_letvar target_reg_other)

-- Lean: `pr` is an index (Rocq: a parameter), since `target_regs_cons` changes it (Lean requires
-- uniform parameters).
inductive target_regs_ok (map : mapping) : List reg → exprlist → List reg → Prop where
  | target_regs_nil :
      ∀ {pr},
      target_regs_ok map pr Enil []
  | target_regs_cons : ∀ {pr} a1 al r1 rl,
      target_reg_ok map pr a1 r1 →
      target_regs_ok map (r1 :: pr) al rl →
      target_regs_ok map pr (Econs a1 al) (r1 :: rl)

export target_regs_ok (target_regs_nil target_regs_cons)

theorem target_reg_ok_append :
    ∀ map pr a r,
    target_reg_ok map pr a r →
    ∀ pr',
    (∀ r', r' ∈ pr' → reg_in_map map r' ∨ r' ≠ r) →
    target_reg_ok map (pr' ++ pr) a r := by
  intro map pr a r H pr' H1
  cases H with
  | target_reg_var id r h => exact .target_reg_var id r h
  | target_reg_letvar idx r h => exact .target_reg_letvar idx r h
  | target_reg_other a r H H0 H2 =>
    refine .target_reg_other a r H H0 ?_
    intro H3
    rcases List.mem_append.mp H3 with h | h
    · rcases H1 r h with h' | h'
      · exact H h'
      · exact h' rfl
    · exact H2 h

theorem target_reg_ok_cons :
    ∀ map pr a r,
    target_reg_ok map pr a r →
    ∀ r',
    reg_in_map map r' ∨ r' ≠ r →
    target_reg_ok map (r' :: pr) a r := by
  intro map pr a r H r' H0
  have := target_reg_ok_append map pr a r H [r'] (by
    intro r'' h
    rcases List.mem_singleton.mp h with rfl
    exact H0)
  simpa using this

theorem new_reg_target_ok :
    ∀ map pr s1 a r s2 i,
    0 < s1.st_nextreg →
    map_valid map s1 →
    regs_valid pr s1 →
    new_reg s1 = .OK r s2 i →
    target_reg_ok map pr a r := by
  intro map pr s1 a r s2 i POS H H0 H1
  refine .target_reg_other a r ?_ ?_ ?_
  · intro h
    exact valid_fresh_absurd r s1 (H r h) (new_reg_fresh _ _ _ _ H1)
  · rw [new_reg_eq H1]; exact POS
  · intro h
    exact valid_fresh_absurd r s1 (H0 r h) (new_reg_fresh _ _ _ _ H1)

theorem alloc_reg_target_ok :
    ∀ map pr s1 a r s2 i,
    0 < s1.st_nextreg →
    map_valid map s1 →
    regs_valid pr s1 →
    alloc_reg map a s1 = .OK r s2 i →
    target_reg_ok map pr a r := by
  intro map pr s1 a r s2 i POS H H0 H1
  cases a with
  | Evar id =>
    obtain ⟨h, _⟩ := find_var_inv H1
    exact .target_reg_var id r h
  | Eletvar n =>
    obtain ⟨h, _⟩ := find_letvar_inv H1
    exact .target_reg_letvar n r h
  | _ => exact new_reg_target_ok _ _ _ _ _ _ _ POS H H0 H1

theorem alloc_regs_target_ok :
    ∀ map al pr s1 rl s2 i,
    0 < s1.st_nextreg →
    map_valid map s1 →
    regs_valid pr s1 →
    alloc_regs map al s1 = .OK rl s2 i →
    target_regs_ok map pr al rl := by
  intro map al
  match al with
  | .Enil =>
    intro pr s1 rl s2 i POS H H0 H1
    unfold alloc_regs at H1
    obtain ⟨rfl, rfl⟩ := ret_inv H1
    exact .target_regs_nil
  | .Econs a al =>
    intro pr s1 rl s2 i POS H H0 H1
    unfold alloc_regs at H1
    obtain ⟨r, s, INCR1, INCR2, EQ, H1⟩ := bind_inversion _ _ _ _ _ _ H1
    obtain ⟨rl1, s', INCR3, INCR4, EQ1, H1⟩ := bind_inversion _ _ _ _ _ _ H1
    obtain ⟨rfl, rfl⟩ := ret_inv H1
    have POS' : 0 < s.st_nextreg := by
      cases INCR1 with | state_incr_intro _ h _ => exact Nat.lt_of_lt_of_le POS h
    refine .target_regs_cons _ _ _ _ (alloc_reg_target_ok _ _ _ _ _ _ _ POS H H0 EQ) ?_
    exact (alloc_regs_target_ok map al) _ _ _ _ _ POS' (map_valid_incr _ _ _ INCR1 H)
      (regs_valid_cons _ _ _ (alloc_reg_valid _ _ _ _ _ _ H EQ) (regs_valid_incr _ _ _ INCR1 H0)) EQ1

-- Rocq: Global Hint Resolve new_reg_target_ok alloc_reg_target_ok
-- Rocq:              alloc_regs_target_ok: rtlg.

/-- The following predicate is a variant of `target_reg_ok` used
  to characterize registers that are adequate for holding the return
  value of a function. -/
inductive return_reg_ok : state → mapping → Option reg → Prop where
  | return_reg_ok_none :
      ∀ s map,
      return_reg_ok s map none
  | return_reg_ok_some :
      ∀ s map r,
      ¬(reg_in_map map r) → 0 < r → reg_valid r s →
      return_reg_ok s map (some r)

export return_reg_ok (return_reg_ok_none return_reg_ok_some)

theorem return_reg_ok_incr :
    ∀ s map rret, return_reg_ok s map rret →
    ∀ s', state_incr s s' → return_reg_ok s' map rret := by
  intro s map rret H s' H0
  cases H with
  | return_reg_ok_none => exact .return_reg_ok_none _ _
  | return_reg_ok_some r h1 h2 h3 =>
    exact .return_reg_ok_some _ _ r h1 h2 (reg_valid_incr _ _ _ H0 h3)

-- Rocq: Global Hint Resolve return_reg_ok_incr: rtlg.

theorem new_reg_return_ok :
    ∀ s1 r s2 map sig i,
    0 < s1.st_nextreg →
    new_reg s1 = .OK r s2 i →
    map_valid map s1 →
    return_reg_ok s2 map (ret_reg sig r) := by
  intro s1 r s2 map sig i POS H H0
  unfold ret_reg
  split
  · exact .return_reg_ok_none _ _
  · exact .return_reg_ok_some _ _ _ (new_reg_not_in_map _ _ _ _ _ H H0)
      (by rw [new_reg_eq H]; exact POS) (new_reg_valid _ _ _ _ H)

/-! # Relational specification of the translation -/

/-! We now define inductive predicates that characterize the fact that
  the control-flow graph produced by compilation of a Cminor function
  contains sub-graphs that correspond to the translation of each
  Cminor expression or statement in the original code. -/

/-- `tr_move c ns rs nd rd` holds if the graph `c`, between nodes `ns`
  and `nd`, contains instructions that move the value of register `rs`
  to register `rd`. -/
inductive tr_move (c : code) :
       node → reg → node → reg → Prop where
  | tr_move_0 : ∀ {n r},
      tr_move c n r n r
  | tr_move_1 : ∀ {ns rs nd rd},
      (c ! ns) = some (.Iop .Omove [rs] rd nd) →
      tr_move c ns rs nd rd

export tr_move (tr_move_0 tr_move_1)

/-- `reg_map_ok map r optid` characterizes the destination register
  for an expression: if `optid` is `None`, the destination is
  a fresh register (not associated with any variable);
  if `optid` is `Some id`, the destination is the register
  associated with local variable `id`. -/
inductive reg_map_ok : mapping → reg → Option AST.ident → Prop where
  | reg_map_ok_novar : ∀ {map rd},
      ¬reg_in_map map rd → 0 < rd →
      reg_map_ok map rd none
  | reg_map_ok_somevar : ∀ {map rd id},
      (map.map_vars ! id) = some rd →
      reg_map_ok map rd (some id)

export reg_map_ok (reg_map_ok_novar reg_map_ok_somevar)

-- Rocq: Global Hint Resolve reg_map_ok_novar: rtlg.

mutual

/-- `tr_expr c map pr expr ns nd rd optid` holds if the graph `c`,
  between nodes `ns` and `nd`, contains instructions that compute the
  value of the CminorSel expression `expr` and deposit this value in
  register `rd`.  `map` is a mapping from Cminor variables to the
  corresponding RTL registers.  `pr` is a list of RTL registers whose
  values must be preserved during this computation.  All registers
  mentioned in `map` must also be preserved during this computation.
  (Exception: if `optid = Some id`, the register associated with
  local variable `id` can be assigned, but only at the end of the
  expression evaluation.)
  To ensure this property, we demand that the result registers of the
  instructions appearing on the path from `ns` to `nd` are not in `pr`,
  and moreover that they satisfy the `reg_map_ok` predicate. -/
inductive tr_expr (c : code) :
       mapping → List reg → expr → node → node → reg → Option AST.ident → Prop where
  | tr_Evar : ∀ {map pr id ns nd r rd dst},
      (map.map_vars ! id) = some r →
      ((rd = r ∧ dst = none) ∨ (reg_map_ok map rd dst ∧ ¬ rd ∈ pr)) →
      tr_move c ns r nd rd →
      tr_expr c map pr (Evar id) ns nd rd dst
  | tr_Eop : ∀ {map pr op al ns nd rd n1 rl dst},
      tr_exprlist c map pr al ns n1 rl →
      (c ! n1) = some (.Iop op rl rd nd) →
      reg_map_ok map rd dst → ¬ rd ∈ pr →
      tr_expr c map pr (Eop op al) ns nd rd dst
  | tr_Eload : ∀ {map pr chunk addr al ns nd rd n1 rl dst},
      tr_exprlist c map pr al ns n1 rl →
      (c ! n1) = some (.Iload chunk addr rl rd nd) →
      reg_map_ok map rd dst → ¬ rd ∈ pr →
      tr_expr c map pr (Eload chunk addr al) ns nd rd dst
  | tr_Econdition : ∀ {map pr a ifso ifnot ns nd rd ntrue nfalse dst},
      tr_condition c map pr a ns ntrue nfalse →
      tr_expr c map pr ifso ntrue nd rd dst →
      tr_expr c map pr ifnot nfalse nd rd dst →
      tr_expr c map pr (Econdition a ifso ifnot) ns nd rd dst
  | tr_Elet : ∀ {map pr b1 b2 ns nd rd n1 r dst},
      ¬reg_in_map map r → 0 < r →
      tr_expr c map pr b1 ns n1 r none →
      tr_expr c (add_letvar map r) pr b2 n1 nd rd dst →
      tr_expr c map pr (Elet b1 b2) ns nd rd dst
  | tr_Eletvar : ∀ {map pr n ns nd rd r dst},
      map.map_letvars[n]? = some r →
      ((rd = r ∧ dst = none) ∨ (reg_map_ok map rd dst ∧ ¬ rd ∈ pr)) →
      tr_move c ns r nd rd →
      tr_expr c map pr (Eletvar n) ns nd rd dst
  | tr_Ebuiltin : ∀ {map pr ef al ns nd rd dst n1 rl},
      tr_exprlist c map pr al ns n1 rl →
      (c ! n1) = some (.Ibuiltin ef (List.map (@AST.builtin_arg.BA reg) rl) (.BR rd) nd) →
      reg_map_ok map rd dst → ¬ rd ∈ pr →
      tr_expr c map pr (Ebuiltin ef al) ns nd rd dst
  | tr_Eexternal : ∀ {map pr id sg al ns nd rd dst n1 rl},
      tr_exprlist c map pr al ns n1 rl →
      (c ! n1) = some (.Icall sg (.inr id) rl rd nd) →
      reg_map_ok map rd dst → ¬ rd ∈ pr →
      tr_expr c map pr (Eexternal id sg al) ns nd rd dst

/-- `tr_condition c map pr a ns ntrue nfalse` holds if the graph `c`,
  starting at node `ns`, contains instructions that compute the truth
  value of the CminorSel conditional expression `a` and terminate
  on node `ntrue` if the condition holds and on node `nfalse` otherwise. -/
inductive tr_condition (c : code) :
       mapping → List reg → condexpr → node → node → node → Prop where
  | tr_CEcond : ∀ {map pr cond bl ns ntrue nfalse n1 rl},
      tr_exprlist c map pr bl ns n1 rl →
      (c ! n1) = some (.Icond cond rl ntrue nfalse) →
      tr_condition c map pr (CEcond cond bl) ns ntrue nfalse
  | tr_CEcondition : ∀ {map pr a1 a2 a3 ns ntrue nfalse n2 n3},
      tr_condition c map pr a1 ns n2 n3 →
      tr_condition c map pr a2 n2 ntrue nfalse →
      tr_condition c map pr a3 n3 ntrue nfalse →
      tr_condition c map pr (CEcondition a1 a2 a3) ns ntrue nfalse
  | tr_CElet : ∀ {map pr a b ns ntrue nfalse r n1},
      ¬reg_in_map map r → 0 < r →
      tr_expr c map pr a ns n1 r none →
      tr_condition c (add_letvar map r) pr b n1 ntrue nfalse →
      tr_condition c map pr (CElet a b) ns ntrue nfalse

/-- `tr_exprlist c map pr exprs ns nd rds` holds if the graph `c`,
  between nodes `ns` and `nd`, contains instructions that compute the values
  of the list of CminorSel expression `exprlist` and deposit these values
  in registers `rds`. -/
inductive tr_exprlist (c : code) :
       mapping → List reg → exprlist → node → node → List reg → Prop where
  | tr_Enil : ∀ {map pr n},
      tr_exprlist c map pr Enil n n []
  | tr_Econs : ∀ {map pr a1 al ns nd r1 rl n1},
      tr_expr c map pr a1 ns n1 r1 none →
      tr_exprlist c map (r1 :: pr) al n1 nd rl →
      tr_exprlist c map pr (Econs a1 al) ns nd (r1 :: rl)

end

export tr_expr (tr_Evar tr_Eop tr_Eload tr_Econdition tr_Elet tr_Eletvar tr_Ebuiltin
  tr_Eexternal)
export tr_condition (tr_CEcond tr_CEcondition tr_CElet)
export tr_exprlist (tr_Enil tr_Econs)

/-- Auxiliary for the compilation of `switch` statements. -/
def tr_jumptable (nexits : List node) (tbl : List Nat) (ttbl : List node) : Prop :=
  ∀ v act,
  list_nth_z tbl v = some act →
  ∃ n, list_nth_z ttbl v = some n ∧ nexits[act]? = some n

/-- `tr_exitexpr c map pr a ns nexits` holds if the graph `c`,
  starting at node `ns`, contains instructions that compute the exit
  number of the CminorSel exit expression `a` and terminate
  on the node corresponding to this exit number according to the
  mapping `nexits`. -/
inductive tr_exitexpr (c : code) :
       mapping → exitexpr → node → List node → Prop where
  | tr_XEcond : ∀ {map x n nexits},
      nexits[x]? = some n →
      tr_exitexpr c map (XEexit x) n nexits
  | tr_XEjumptable : ∀ {map a tbl ns nexits n1 r tbl'},
      tr_jumptable nexits tbl tbl' →
      tr_expr c map [] a ns n1 r none →
      (c ! n1) = some (.Ijumptable r tbl') →
      tr_exitexpr c map (XEjumptable a tbl) ns nexits
  | tr_XEcondition : ∀ {map a1 a2 a3 ns nexits n2 n3},
      tr_condition c map [] a1 ns n2 n3 →
      tr_exitexpr c map a2 n2 nexits →
      tr_exitexpr c map a3 n3 nexits →
      tr_exitexpr c map (XEcondition a1 a2 a3) ns nexits
  | tr_XElet : ∀ {map a b ns nexits r n1},
      ¬reg_in_map map r → 0 < r →
      tr_expr c map [] a ns n1 r none →
      tr_exitexpr c (add_letvar map r) b n1 nexits →
      tr_exitexpr c map (XElet a b) ns nexits

export tr_exitexpr (tr_XEcond tr_XEjumptable tr_XEcondition tr_XElet)

/-- Auxiliary for the compilation of `builtin` statements. -/
inductive tr_builtin_res : mapping → AST.builtin_res AST.ident → AST.builtin_res reg → Prop where
  | tr_builtin_res_var : ∀ {map id r},
      (map.map_vars ! id) = some r →
      tr_builtin_res map (.BR id) (.BR r)
  | tr_builtin_res_none : ∀ {map},
      tr_builtin_res map .BR_none .BR_none
  | tr_builtin_res_fresh : ∀ {map r},
      ¬reg_in_map map r → 0 < r →
      tr_builtin_res map .BR_none (.BR r)

export tr_builtin_res (tr_builtin_res_var tr_builtin_res_none tr_builtin_res_fresh)

/-- `tr_stmt c map stmt ns ncont nexits nret rret` holds if the graph `c`,
  starting at node `ns`, contains instructions that perform the Cminor
  statement `stmt`.   These instructions branch to node `ncont` if
  the statement terminates normally, to the `n`-th node in `nexits`
  if the statement terminates prematurely on a `exit n` statement,
  and to `nret` if the statement terminates prematurely on a `return`
  statement.  Moreover, if the `return` statement has an argument,
  its value is deposited in register `rret`. -/
inductive tr_stmt (c : code) (map : mapping) :
     stmt → node → node → List node → labelmap → node → Option reg → Prop where
  | tr_Sskip : ∀ {ns nexits ngoto nret rret},
     tr_stmt c map Sskip ns ns nexits ngoto nret rret
  | tr_Sassign : ∀ {id a ns nd nexits ngoto nret rret r},
     (map.map_vars ! id) = some r →
     tr_expr c map [] a ns nd r (some id) →
     tr_stmt c map (Sassign id a) ns nd nexits ngoto nret rret
  | tr_Sstore : ∀ {chunk addr al b ns nd nexits ngoto nret rret rd n1 rl n2},
     tr_exprlist c map [] al ns n1 rl →
     tr_expr c map rl b n1 n2 rd none →
     (c ! n2) = some (.Istore chunk addr rl rd nd) →
     tr_stmt c map (Sstore chunk addr al b) ns nd nexits ngoto nret rret
  | tr_Scall : ∀ {optid sig b cl ns nd nexits ngoto nret rret rd n1 rf n2 rargs},
     tr_expr c map [] b ns n1 rf none →
     tr_exprlist c map [rf] cl n1 n2 rargs →
     (c ! n2) = some (.Icall sig (.inl rf) rargs rd nd) →
     reg_map_ok map rd optid →
     tr_stmt c map (Scall optid sig (.inl b) cl) ns nd nexits ngoto nret rret
  | tr_Scall_imm : ∀ {optid sig id cl ns nd nexits ngoto nret rret rd n2 rargs},
     tr_exprlist c map [] cl ns n2 rargs →
     (c ! n2) = some (.Icall sig (.inr id) rargs rd nd) →
     reg_map_ok map rd optid →
     tr_stmt c map (Scall optid sig (.inr id) cl) ns nd nexits ngoto nret rret
  | tr_Stailcall : ∀ {sig b cl ns nd nexits ngoto nret rret n1 rf n2 rargs},
     tr_expr c map [] b ns n1 rf none →
     tr_exprlist c map [rf] cl n1 n2 rargs →
     (c ! n2) = some (.Itailcall sig (.inl rf) rargs) →
     tr_stmt c map (Stailcall sig (.inl b) cl) ns nd nexits ngoto nret rret
  | tr_Stailcall_imm : ∀ {sig id cl ns nd nexits ngoto nret rret n2 rargs},
     tr_exprlist c map [] cl ns n2 rargs →
     (c ! n2) = some (.Itailcall sig (.inr id) rargs) →
     tr_stmt c map (Stailcall sig (.inr id) cl) ns nd nexits ngoto nret rret
  | tr_Sbuiltin : ∀ {res ef args ns nd nexits ngoto nret rret res' n1 rargs},
     tr_exprlist c map [] (exprlist_of_expr_list (AST.params_of_builtin_args args)) ns n1 rargs →
     (c ! n1) = some (.Ibuiltin ef (convert_builtin_args args rargs) res' nd) →
     tr_builtin_res map res res' →
     tr_stmt c map (Sbuiltin res ef args) ns nd nexits ngoto nret rret
  | tr_Sseq : ∀ {s1 s2 ns nd nexits ngoto nret rret n},
     tr_stmt c map s2 n nd nexits ngoto nret rret →
     tr_stmt c map s1 ns n nexits ngoto nret rret →
     tr_stmt c map (Sseq s1 s2) ns nd nexits ngoto nret rret
  | tr_Sifthenelse : ∀ {a strue sfalse ns nd nexits ngoto nret rret ntrue nfalse},
     tr_stmt c map strue ntrue nd nexits ngoto nret rret →
     tr_stmt c map sfalse nfalse nd nexits ngoto nret rret →
     tr_condition c map [] a ns ntrue nfalse →
     tr_stmt c map (Sifthenelse a strue sfalse) ns nd nexits ngoto nret rret
  | tr_Sloop : ∀ {sbody ns nd nexits ngoto nret rret nloop nend},
     tr_stmt c map sbody nloop nend nexits ngoto nret rret →
     (c ! ns) = some (.Inop nloop) →
     (c ! nend) = some (.Inop nloop) →
     tr_stmt c map (Sloop sbody) ns nd nexits ngoto nret rret
  | tr_Sblock : ∀ {sbody ns nd nexits ngoto nret rret},
     tr_stmt c map sbody ns nd (nd :: nexits) ngoto nret rret →
     tr_stmt c map (Sblock sbody) ns nd nexits ngoto nret rret
  | tr_Sexit : ∀ {n ns nd nexits ngoto nret rret},
     nexits[n]? = some ns →
     tr_stmt c map (Sexit n) ns nd nexits ngoto nret rret
  | tr_Sswitch : ∀ {a ns nd nexits ngoto nret rret},
     tr_exitexpr c map a ns nexits →
     tr_stmt c map (Sswitch a) ns nd nexits ngoto nret rret
  | tr_Sreturn_none : ∀ {nret nd nexits ngoto rret},
     tr_stmt c map (Sreturn none) nret nd nexits ngoto nret rret
  | tr_Sreturn_some : ∀ {a ns nd nexits ngoto nret rret},
     tr_expr c map [] a ns nret rret none →
     tr_stmt c map (Sreturn (some a)) ns nd nexits ngoto nret (some rret)
  | tr_Slabel : ∀ {lbl s ns nd nexits ngoto nret rret n},
     (ngoto ! lbl) = some n →
     (c ! n) = some (.Inop ns) →
     tr_stmt c map s ns nd nexits ngoto nret rret →
     tr_stmt c map (Slabel lbl s) ns nd nexits ngoto nret rret
  | tr_Sgoto : ∀ {lbl ns nd nexits ngoto nret rret},
     (ngoto ! lbl) = some ns →
     tr_stmt c map (Sgoto lbl) ns nd nexits ngoto nret rret

export tr_stmt (tr_Sskip tr_Sassign tr_Sstore tr_Scall tr_Scall_imm tr_Stailcall
  tr_Stailcall_imm tr_Sbuiltin tr_Sseq tr_Sifthenelse tr_Sloop tr_Sblock tr_Sexit tr_Sswitch
  tr_Sreturn_none tr_Sreturn_some tr_Slabel tr_Sgoto)

/-- `tr_function f tf` specifies the RTL function `tf` that
  `RTLgen.transl_function` returns.  -/
inductive tr_function : CminorSel.function → RTL.function → Prop where
  | tr_function_intro :
      ∀ {f code rparams map1 s0 s1 i1 rvars map2 s2 i2 nentry ngoto nret rret orret},
      0 < s0.st_nextreg →
      add_vars init_mapping f.fn_params s0 = .OK (rparams, map1) s1 i1 →
      add_vars map1 f.fn_vars s1 = .OK (rvars, map2) s2 i2 →
      orret = ret_reg f.fn_sig rret →
      tr_stmt code map2 f.fn_body nentry nret [] ngoto nret orret →
      (code ! nret) = some (.Ireturn orret) →
      tr_function f (RTL.function.mkfunction
                       f.fn_sig
                       rparams
                       f.fn_stackspace
                       code
                       nentry)

export tr_function (tr_function_intro)

/-! # Correctness proof of the translation functions -/

/-! We now show that the translation functions in module `RTLgen`
  satisfy the specifications given above as inductive predicates. -/

-- Lean: the counters only grow (positivity, P3).
private theorem incr_posr {s1 s2 : state} (h : state_incr s1 s2) (H : 0 < s1.st_nextreg) :
    0 < s2.st_nextreg := by
  cases h with | state_incr_intro _ h2 _ => exact Nat.lt_of_lt_of_le H h2

-- Lean: see `incr_posr`.
private theorem incr_posn {s1 s2 : state} (h : state_incr s1 s2) (H : 0 < s1.st_nextnode) :
    0 < s2.st_nextnode := by
  cases h with | state_incr_intro h1 _ _ => exact Nat.lt_of_lt_of_le H h1

-- Lean: `reserve_instr` returns the input node counter.
private theorem reserve_instr_eq {s1 s2 : state} {n : node} {i : state_incr s1 s2}
    (H : reserve_instr s1 = .OK n s2 i) : n = s1.st_nextnode := by
  unfold reserve_instr at H; cases H; rfl

theorem tr_move_incr :
    ∀ s1 s2, state_incr s1 s2 →
    ∀ ns rs nd rd,
    tr_move s1.st_code ns rs nd rd →
    tr_move s2.st_code ns rs nd rd := by
  intro s1 s2 H ns rs nd rd H0
  cases H0 with
  | tr_move_0 => exact .tr_move_0
  | tr_move_1 h => exact .tr_move_1 (instr_at_incr _ _ _ _ H h)

mutual

theorem tr_expr_incr :
    ∀ s1 s2, state_incr s1 s2 →
    ∀ map pr a ns nd rd dst,
    tr_expr s1.st_code map pr a ns nd rd dst →
    tr_expr s2.st_code map pr a ns nd rd dst
  | s1, s2, EXT, _, _, _, _, _, _, _, .tr_Evar h1 h2 h3 =>
      .tr_Evar h1 h2 (tr_move_incr s1 s2 EXT _ _ _ _ h3)
  | s1, s2, EXT, _, _, _, _, _, _, _, .tr_Eop h1 h2 h3 h4 =>
      .tr_Eop (tr_exprlist_incr s1 s2 EXT _ _ _ _ _ _ h1) (instr_at_incr _ _ _ _ EXT h2) h3 h4
  | s1, s2, EXT, _, _, _, _, _, _, _, .tr_Eload h1 h2 h3 h4 =>
      .tr_Eload (tr_exprlist_incr s1 s2 EXT _ _ _ _ _ _ h1) (instr_at_incr _ _ _ _ EXT h2) h3 h4
  | s1, s2, EXT, _, _, _, _, _, _, _, .tr_Econdition h1 h2 h3 =>
      .tr_Econdition (tr_condition_incr s1 s2 EXT _ _ _ _ _ _ h1)
        (tr_expr_incr s1 s2 EXT _ _ _ _ _ _ _ h2) (tr_expr_incr s1 s2 EXT _ _ _ _ _ _ _ h3)
  | s1, s2, EXT, _, _, _, _, _, _, _, .tr_Elet h1 h2 h3 h4 =>
      .tr_Elet h1 h2 (tr_expr_incr s1 s2 EXT _ _ _ _ _ _ _ h3)
        (tr_expr_incr s1 s2 EXT _ _ _ _ _ _ _ h4)
  | s1, s2, EXT, _, _, _, _, _, _, _, .tr_Eletvar h1 h2 h3 =>
      .tr_Eletvar h1 h2 (tr_move_incr s1 s2 EXT _ _ _ _ h3)
  | s1, s2, EXT, _, _, _, _, _, _, _, .tr_Ebuiltin h1 h2 h3 h4 =>
      .tr_Ebuiltin (tr_exprlist_incr s1 s2 EXT _ _ _ _ _ _ h1) (instr_at_incr _ _ _ _ EXT h2) h3 h4
  | s1, s2, EXT, _, _, _, _, _, _, _, .tr_Eexternal h1 h2 h3 h4 =>
      .tr_Eexternal (tr_exprlist_incr s1 s2 EXT _ _ _ _ _ _ h1) (instr_at_incr _ _ _ _ EXT h2) h3 h4

theorem tr_condition_incr :
    ∀ s1 s2, state_incr s1 s2 →
    ∀ map pr a ns ntrue nfalse,
    tr_condition s1.st_code map pr a ns ntrue nfalse →
    tr_condition s2.st_code map pr a ns ntrue nfalse
  | s1, s2, EXT, _, _, _, _, _, _, .tr_CEcond h1 h2 =>
      .tr_CEcond (tr_exprlist_incr s1 s2 EXT _ _ _ _ _ _ h1) (instr_at_incr _ _ _ _ EXT h2)
  | s1, s2, EXT, _, _, _, _, _, _, .tr_CEcondition h1 h2 h3 =>
      .tr_CEcondition (tr_condition_incr s1 s2 EXT _ _ _ _ _ _ h1)
        (tr_condition_incr s1 s2 EXT _ _ _ _ _ _ h2) (tr_condition_incr s1 s2 EXT _ _ _ _ _ _ h3)
  | s1, s2, EXT, _, _, _, _, _, _, .tr_CElet h1 h2 h3 h4 =>
      .tr_CElet h1 h2 (tr_expr_incr s1 s2 EXT _ _ _ _ _ _ _ h3)
        (tr_condition_incr s1 s2 EXT _ _ _ _ _ _ h4)

theorem tr_exprlist_incr :
    ∀ s1 s2, state_incr s1 s2 →
    ∀ map pr al ns nd rl,
    tr_exprlist s1.st_code map pr al ns nd rl →
    tr_exprlist s2.st_code map pr al ns nd rl
  | _, _, _, _, _, _, _, _, _, .tr_Enil => .tr_Enil
  | s1, s2, EXT, _, _, _, _, _, _, .tr_Econs h1 h2 =>
      .tr_Econs (tr_expr_incr s1 s2 EXT _ _ _ _ _ _ _ h1) (tr_exprlist_incr s1 s2 EXT _ _ _ _ _ _ h2)

end

theorem add_move_charact :
    ∀ s ns rs nd rd s' i,
    0 < s.st_nextnode →
    add_move rs rd nd s = .OK ns s' i →
    tr_move s'.st_code ns rs nd rd := by
  intro s ns rs nd rd s' i POS H
  unfold add_move at H
  split at H
  · rename_i h
    obtain ⟨rfl, rfl⟩ := ret_inv H
    subst h
    exact .tr_move_0
  · exact .tr_move_1 (add_instr_at _ _ _ _ _ POS H)

-- Lean: `rd ∉ add_letvar map r` when `rd` is not in `map` and `r` is fresh where `rd` is valid.
private theorem not_in_add_letvar {map : mapping} {rd r : reg} {s : state}
    (H : ¬ reg_in_map map rd) (H1 : reg_valid rd s) (H2 : reg_fresh r s) :
    ¬ reg_in_map (add_letvar map r) rd := by
  intro h
  rcases h with ⟨id, A⟩ | B
  · exact H (.inl ⟨id, A⟩)
  · rcases List.mem_cons.mp B with h | h
    · subst h; exact valid_fresh_absurd _ _ H1 H2
    · exact H (.inr h)

set_option linter.unusedVariables false in
mutual

theorem transl_expr_charact (a : expr) :
    ∀ map rd nd s ns s' pr INCR
     (TR : transl_expr map a rd nd s = .OK ns s' INCR)
     (POS : 0 < s.st_nextreg) (POSN : 0 < s.st_nextnode)
     (WF : map_valid map s)
     (OK : target_reg_ok map pr a rd)
     (VALID : regs_valid pr s)
     (VALID2 : reg_valid rd s),
    tr_expr s'.st_code map pr a ns nd rd none := by
  intro map rd nd s ns s' pr INCR TR POS POSN WF OK VALID VALID2
  match a with
  | .Evar id =>
    simp only [transl_expr] at TR
    obtain ⟨r, s1, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨hr, rfl⟩ := find_var_inv EQ
    refine .tr_Evar hr ?_ (add_move_charact _ _ _ _ _ _ _ POSN EQ1)
    cases OK with
    | target_reg_var _ _ h => rw [hr] at h; cases h; exact .inl ⟨rfl, rfl⟩
    | target_reg_other _ _ h1 h2 h3 => exact .inr ⟨.reg_map_ok_novar h1 h2, h3⟩
  | .Eop op al =>
    simp only [transl_expr] at TR
    obtain ⟨rl, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨no, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    cases OK with
    | target_reg_other _ _ h1 h2 h3 =>
      have POS1 := incr_posr INCR1 POS
      have POSN1 := incr_posn INCR1 POSN
      exact .tr_Eop
        (transl_exprlist_charact al _ _ _ _ _ _ _ _ EQ2 (incr_posr INCR3 POS1)
          (incr_posn INCR3 POSN1) (map_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) WF)
          (alloc_regs_target_ok _ _ _ _ _ _ _ POS WF VALID EQ)
          (regs_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) VALID)
          (regs_valid_incr _ _ _ INCR3 (alloc_regs_valid _ _ _ _ _ _ WF EQ)))
        (instr_at_incr _ _ _ _ INCR4 (add_instr_at _ _ _ _ _ POSN1 EQ1))
        (.reg_map_ok_novar h1 h2) h3
  | .Eload chunk addr al =>
    simp only [transl_expr] at TR
    obtain ⟨rl, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨no, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    cases OK with
    | target_reg_other _ _ h1 h2 h3 =>
      have POS1 := incr_posr INCR1 POS
      have POSN1 := incr_posn INCR1 POSN
      exact .tr_Eload
        (transl_exprlist_charact al _ _ _ _ _ _ _ _ EQ2 (incr_posr INCR3 POS1)
          (incr_posn INCR3 POSN1) (map_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) WF)
          (alloc_regs_target_ok _ _ _ _ _ _ _ POS WF VALID EQ)
          (regs_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) VALID)
          (regs_valid_incr _ _ _ INCR3 (alloc_regs_valid _ _ _ _ _ _ WF EQ)))
        (instr_at_incr _ _ _ _ INCR4 (add_instr_at _ _ _ _ _ POSN1 EQ1))
        (.reg_map_ok_novar h1 h2) h3
  | .Econdition c b1 b2 =>
    simp only [transl_expr] at TR
    obtain ⟨nfalse, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨ntrue, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    cases OK with
    | target_reg_other _ _ h1 h2 h3 =>
      have I13 := state_incr_trans _ _ _ INCR1 INCR3
      exact .tr_Econdition
        (transl_condexpr_charact c _ _ _ _ _ _ _ _ EQ2 (incr_posr I13 POS) (incr_posn I13 POSN)
          (map_valid_incr _ _ _ I13 WF) (regs_valid_incr _ _ _ I13 VALID))
        (tr_expr_incr _ _ INCR4 _ _ _ _ _ _ _
          (transl_expr_charact b1 _ _ _ _ _ _ _ _ EQ1 (incr_posr INCR1 POS)
            (incr_posn INCR1 POSN) (map_valid_incr _ _ _ INCR1 WF)
            (.target_reg_other _ _ h1 h2 h3) (regs_valid_incr _ _ _ INCR1 VALID)
            (reg_valid_incr _ _ _ INCR1 VALID2)))
        (tr_expr_incr _ _ (state_incr_trans _ _ _ INCR3 INCR4) _ _ _ _ _ _ _
          (transl_expr_charact b2 _ _ _ _ _ _ _ _ EQ POS POSN WF
            (.target_reg_other _ _ h1 h2 h3) VALID VALID2))
  | .Elet b1 b2 =>
    simp only [transl_expr] at TR
    obtain ⟨r, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨nc, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    cases OK with
    | target_reg_other _ _ h1 h2 h3 =>
      have I13 := state_incr_trans _ _ _ INCR1 INCR3
      have POSr : 0 < r := by rw [new_reg_eq EQ]; exact POS
      exact .tr_Elet (new_reg_not_in_map _ _ _ _ _ EQ WF) POSr
        (transl_expr_charact b1 _ _ _ _ _ _ _ _ EQ2 (incr_posr I13 POS) (incr_posn I13 POSN)
          (map_valid_incr _ _ _ I13 WF) (new_reg_target_ok _ _ _ _ _ _ _ POS WF VALID EQ)
          (regs_valid_incr _ _ _ I13 VALID)
          (reg_valid_incr _ _ _ INCR3 (new_reg_valid _ _ _ _ EQ)))
        (tr_expr_incr _ _ INCR4 _ _ _ _ _ _ _
          (transl_expr_charact b2 _ _ _ _ _ _ _ _ EQ1 (incr_posr INCR1 POS)
            (incr_posn INCR1 POSN)
            (add_letvar_valid _ _ _ (map_valid_incr _ _ _ INCR1 WF) (new_reg_valid _ _ _ _ EQ))
            (.target_reg_other _ _ (not_in_add_letvar h1 VALID2 (new_reg_fresh _ _ _ _ EQ)) h2 h3)
            (regs_valid_incr _ _ _ INCR1 VALID) (reg_valid_incr _ _ _ INCR1 VALID2)))
  | .Eletvar n =>
    simp only [transl_expr] at TR
    obtain ⟨r, s1, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨hr, rfl⟩ := find_letvar_inv EQ
    refine .tr_Eletvar hr ?_ (add_move_charact _ _ _ _ _ _ _ POSN EQ1)
    cases OK with
    | target_reg_letvar _ _ h => rw [hr] at h; cases h; exact .inl ⟨rfl, rfl⟩
    | target_reg_other _ _ h1 h2 h3 => exact .inr ⟨.reg_map_ok_novar h1 h2, h3⟩
  | .Ebuiltin ef al =>
    simp only [transl_expr] at TR
    obtain ⟨rl, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨no, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    cases OK with
    | target_reg_other _ _ h1 h2 h3 =>
      have POS1 := incr_posr INCR1 POS
      have POSN1 := incr_posn INCR1 POSN
      exact .tr_Ebuiltin
        (transl_exprlist_charact al _ _ _ _ _ _ _ _ EQ2 (incr_posr INCR3 POS1)
          (incr_posn INCR3 POSN1) (map_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) WF)
          (alloc_regs_target_ok _ _ _ _ _ _ _ POS WF VALID EQ)
          (regs_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) VALID)
          (regs_valid_incr _ _ _ INCR3 (alloc_regs_valid _ _ _ _ _ _ WF EQ)))
        (instr_at_incr _ _ _ _ INCR4 (add_instr_at _ _ _ _ _ POSN1 EQ1))
        (.reg_map_ok_novar h1 h2) h3
  | .Eexternal id sg al =>
    simp only [transl_expr] at TR
    obtain ⟨rl, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨no, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    cases OK with
    | target_reg_other _ _ h1 h2 h3 =>
      have POS1 := incr_posr INCR1 POS
      have POSN1 := incr_posn INCR1 POSN
      exact .tr_Eexternal
        (transl_exprlist_charact al _ _ _ _ _ _ _ _ EQ2 (incr_posr INCR3 POS1)
          (incr_posn INCR3 POSN1) (map_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) WF)
          (alloc_regs_target_ok _ _ _ _ _ _ _ POS WF VALID EQ)
          (regs_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) VALID)
          (regs_valid_incr _ _ _ INCR3 (alloc_regs_valid _ _ _ _ _ _ WF EQ)))
        (instr_at_incr _ _ _ _ INCR4 (add_instr_at _ _ _ _ _ POSN1 EQ1))
        (.reg_map_ok_novar h1 h2) h3

theorem transl_exprlist_charact (al : exprlist) :
    ∀ map rl nd s ns s' pr INCR
     (TR : transl_exprlist map al rl nd s = .OK ns s' INCR)
     (POS : 0 < s.st_nextreg) (POSN : 0 < s.st_nextnode)
     (WF : map_valid map s)
     (OK : target_regs_ok map pr al rl)
     (VALID1 : regs_valid pr s)
     (VALID2 : regs_valid rl s),
    tr_exprlist s'.st_code map pr al ns nd rl := by
  intro map rl nd s ns s' pr INCR TR POS POSN WF OK VALID1 VALID2
  match al, rl with
  | .Enil, [] =>
    simp only [transl_exprlist] at TR
    obtain ⟨rfl, rfl⟩ := ret_inv TR
    exact .tr_Enil
  | .Enil, _ :: _ => simp only [transl_exprlist] at TR; exact (error_inv TR).elim
  | .Econs _ _, [] => simp only [transl_exprlist] at TR; exact (error_inv TR).elim
  | .Econs b bs, r :: rs =>
    simp only [transl_exprlist] at TR
    obtain ⟨no, s1, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ TR
    cases OK with
    | target_regs_cons _ _ _ _ h1 h2 =>
      have Vr : reg_valid r s := VALID2 r (List.mem_cons_self ..)
      have Vrs : regs_valid rs s := fun r' h => VALID2 r' (List.mem_cons_of_mem _ h)
      exact .tr_Econs
        (transl_expr_charact b _ _ _ _ _ _ _ _ EQ1 (incr_posr INCR1 POS) (incr_posn INCR1 POSN)
          (map_valid_incr _ _ _ INCR1 WF) h1 (regs_valid_incr _ _ _ INCR1 VALID1)
          (reg_valid_incr _ _ _ INCR1 Vr))
        (tr_exprlist_incr _ _ INCR2 _ _ _ _ _ _
          (transl_exprlist_charact bs _ _ _ _ _ _ _ _ EQ POS POSN WF h2
            (regs_valid_cons _ _ _ Vr VALID1) Vrs))

theorem transl_condexpr_charact (a : condexpr) :
    ∀ map ntrue nfalse s ns s' pr INCR
     (TR : transl_condexpr map a ntrue nfalse s = .OK ns s' INCR)
     (POS : 0 < s.st_nextreg) (POSN : 0 < s.st_nextnode)
     (WF : map_valid map s)
     (VALID : regs_valid pr s),
    tr_condition s'.st_code map pr a ns ntrue nfalse := by
  intro map ntrue nfalse s ns s' pr INCR TR POS POSN WF VALID
  match a with
  | .CEcond c al =>
    simp only [transl_condexpr] at TR
    obtain ⟨rl, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨nt, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    have POS1 := incr_posr INCR1 POS
    have POSN1 := incr_posn INCR1 POSN
    exact .tr_CEcond
      (transl_exprlist_charact al _ _ _ _ _ _ _ _ EQ2 (incr_posr INCR3 POS1)
        (incr_posn INCR3 POSN1) (map_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) WF)
        (alloc_regs_target_ok _ _ _ _ _ _ _ POS WF VALID EQ)
        (regs_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) VALID)
        (regs_valid_incr _ _ _ INCR3 (alloc_regs_valid _ _ _ _ _ _ WF EQ)))
      (instr_at_incr _ _ _ _ INCR4 (add_instr_at _ _ _ _ _ POSN1 EQ1))
  | .CEcondition c1 c2 c3 =>
    simp only [transl_condexpr] at TR
    obtain ⟨nc, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨nb, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    have I13 := state_incr_trans _ _ _ INCR1 INCR3
    exact .tr_CEcondition
      (transl_condexpr_charact c1 _ _ _ _ _ _ _ _ EQ2 (incr_posr I13 POS) (incr_posn I13 POSN)
        (map_valid_incr _ _ _ I13 WF) (regs_valid_incr _ _ _ I13 VALID))
      (tr_condition_incr _ _ INCR4 _ _ _ _ _ _
        (transl_condexpr_charact c2 _ _ _ _ _ _ _ _ EQ1 (incr_posr INCR1 POS)
          (incr_posn INCR1 POSN) (map_valid_incr _ _ _ INCR1 WF)
          (regs_valid_incr _ _ _ INCR1 VALID)))
      (tr_condition_incr _ _ (state_incr_trans _ _ _ INCR3 INCR4) _ _ _ _ _ _
        (transl_condexpr_charact c3 _ _ _ _ _ _ _ _ EQ POS POSN WF VALID))
  | .CElet b c =>
    simp only [transl_condexpr] at TR
    obtain ⟨r, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨nc, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    have I13 := state_incr_trans _ _ _ INCR1 INCR3
    have POSr : 0 < r := by rw [new_reg_eq EQ]; exact POS
    exact .tr_CElet (new_reg_not_in_map _ _ _ _ _ EQ WF) POSr
      (transl_expr_charact b _ _ _ _ _ _ _ _ EQ2 (incr_posr I13 POS) (incr_posn I13 POSN)
        (map_valid_incr _ _ _ I13 WF) (new_reg_target_ok _ _ _ _ _ _ _ POS WF VALID EQ)
        (regs_valid_incr _ _ _ I13 VALID)
        (reg_valid_incr _ _ _ INCR3 (new_reg_valid _ _ _ _ EQ)))
      (tr_condition_incr _ _ INCR4 _ _ _ _ _ _
        (transl_condexpr_charact c _ _ _ _ _ _ _ _ EQ1 (incr_posr INCR1 POS)
          (incr_posn INCR1 POSN)
          (add_letvar_valid _ _ _ (map_valid_incr _ _ _ INCR1 WF) (new_reg_valid _ _ _ _ EQ))
          (regs_valid_incr _ _ _ INCR1 VALID)))

end

set_option linter.unusedVariables false in
/-- A variant of `transl_expr_charact`, for use when the destination
  register is the one associated with a variable. -/
theorem transl_expr_assign_charact :
    ∀ id a map rd nd s ns s' INCR
     (TR : transl_expr map a rd nd s = .OK ns s' INCR)
     (POS : 0 < s.st_nextreg) (POSN : 0 < s.st_nextnode)
     (WF : map_valid map s)
     (OK : reg_map_ok map rd (some id)),
   tr_expr s'.st_code map [] a ns nd rd (some id) := by
  intro id a
  match a with
  | .Evar v =>
    intro map rd nd s ns s' INCR TR POS POSN WF OK
    simp only [transl_expr] at TR
    obtain ⟨r, s1, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨hr, rfl⟩ := find_var_inv EQ
    exact .tr_Evar hr (.inr ⟨OK, List.not_mem_nil⟩) (add_move_charact _ _ _ _ _ _ _ POSN EQ1)
  | .Eop op al =>
    intro map rd nd s ns s' INCR TR POS POSN WF OK
    simp only [transl_expr] at TR
    obtain ⟨rl, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨no, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    have POS1 := incr_posr INCR1 POS
    have POSN1 := incr_posn INCR1 POSN
    exact .tr_Eop
      (transl_exprlist_charact al _ _ _ _ _ _ _ _ EQ2 (incr_posr INCR3 POS1)
        (incr_posn INCR3 POSN1) (map_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) WF)
        (alloc_regs_target_ok _ _ _ _ _ _ _ POS WF (regs_valid_nil _) EQ)
        (regs_valid_nil _)
        (regs_valid_incr _ _ _ INCR3 (alloc_regs_valid _ _ _ _ _ _ WF EQ)))
      (instr_at_incr _ _ _ _ INCR4 (add_instr_at _ _ _ _ _ POSN1 EQ1))
      OK List.not_mem_nil
  | .Eload chunk addr al =>
    intro map rd nd s ns s' INCR TR POS POSN WF OK
    simp only [transl_expr] at TR
    obtain ⟨rl, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨no, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    have POS1 := incr_posr INCR1 POS
    have POSN1 := incr_posn INCR1 POSN
    exact .tr_Eload
      (transl_exprlist_charact al _ _ _ _ _ _ _ _ EQ2 (incr_posr INCR3 POS1)
        (incr_posn INCR3 POSN1) (map_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) WF)
        (alloc_regs_target_ok _ _ _ _ _ _ _ POS WF (regs_valid_nil _) EQ)
        (regs_valid_nil _)
        (regs_valid_incr _ _ _ INCR3 (alloc_regs_valid _ _ _ _ _ _ WF EQ)))
      (instr_at_incr _ _ _ _ INCR4 (add_instr_at _ _ _ _ _ POSN1 EQ1))
      OK List.not_mem_nil
  | .Econdition c b1 b2 =>
    intro map rd nd s ns s' INCR TR POS POSN WF OK
    simp only [transl_expr] at TR
    obtain ⟨nfalse, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨ntrue, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    have I13 := state_incr_trans _ _ _ INCR1 INCR3
    exact .tr_Econdition
      (transl_condexpr_charact c _ _ _ _ _ _ _ _ EQ2 (incr_posr I13 POS) (incr_posn I13 POSN)
        (map_valid_incr _ _ _ I13 WF) (regs_valid_nil _))
      (tr_expr_incr _ _ INCR4 _ _ _ _ _ _ _
        (transl_expr_assign_charact id b1 _ _ _ _ _ _ _ EQ1 (incr_posr INCR1 POS)
          (incr_posn INCR1 POSN) (map_valid_incr _ _ _ INCR1 WF) OK))
      (tr_expr_incr _ _ (state_incr_trans _ _ _ INCR3 INCR4) _ _ _ _ _ _ _
        (transl_expr_assign_charact id b2 _ _ _ _ _ _ _ EQ POS POSN WF OK))
  | .Elet b1 b2 =>
    intro map rd nd s ns s' INCR TR POS POSN WF OK
    simp only [transl_expr] at TR
    obtain ⟨r, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨nc, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    have I13 := state_incr_trans _ _ _ INCR1 INCR3
    have POSr : 0 < r := by rw [new_reg_eq EQ]; exact POS
    have OK' : reg_map_ok (add_letvar map r) rd (some id) := by
      cases OK with | reg_map_ok_somevar h => exact .reg_map_ok_somevar h
    exact .tr_Elet (new_reg_not_in_map _ _ _ _ _ EQ WF) POSr
      (transl_expr_charact b1 _ _ _ _ _ _ _ _ EQ2 (incr_posr I13 POS) (incr_posn I13 POSN)
        (map_valid_incr _ _ _ I13 WF) (new_reg_target_ok _ _ _ _ _ _ _ POS WF (regs_valid_nil _) EQ)
        (regs_valid_nil _)
        (reg_valid_incr _ _ _ INCR3 (new_reg_valid _ _ _ _ EQ)))
      (tr_expr_incr _ _ INCR4 _ _ _ _ _ _ _
        (transl_expr_assign_charact id b2 _ _ _ _ _ _ _ EQ1 (incr_posr INCR1 POS)
          (incr_posn INCR1 POSN)
          (add_letvar_valid _ _ _ (map_valid_incr _ _ _ INCR1 WF) (new_reg_valid _ _ _ _ EQ)) OK'))
  | .Eletvar n =>
    intro map rd nd s ns s' INCR TR POS POSN WF OK
    simp only [transl_expr] at TR
    obtain ⟨r, s1, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨hr, rfl⟩ := find_letvar_inv EQ
    exact .tr_Eletvar hr (.inr ⟨OK, List.not_mem_nil⟩) (add_move_charact _ _ _ _ _ _ _ POSN EQ1)
  | .Ebuiltin ef al =>
    intro map rd nd s ns s' INCR TR POS POSN WF OK
    simp only [transl_expr] at TR
    obtain ⟨rl, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨no, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    have POS1 := incr_posr INCR1 POS
    have POSN1 := incr_posn INCR1 POSN
    exact .tr_Ebuiltin
      (transl_exprlist_charact al _ _ _ _ _ _ _ _ EQ2 (incr_posr INCR3 POS1)
        (incr_posn INCR3 POSN1) (map_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) WF)
        (alloc_regs_target_ok _ _ _ _ _ _ _ POS WF (regs_valid_nil _) EQ)
        (regs_valid_nil _)
        (regs_valid_incr _ _ _ INCR3 (alloc_regs_valid _ _ _ _ _ _ WF EQ)))
      (instr_at_incr _ _ _ _ INCR4 (add_instr_at _ _ _ _ _ POSN1 EQ1))
      OK List.not_mem_nil
  | .Eexternal i sg al =>
    intro map rd nd s ns s' INCR TR POS POSN WF OK
    simp only [transl_expr] at TR
    obtain ⟨rl, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨no, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    have POS1 := incr_posr INCR1 POS
    have POSN1 := incr_posn INCR1 POSN
    exact .tr_Eexternal
      (transl_exprlist_charact al _ _ _ _ _ _ _ _ EQ2 (incr_posr INCR3 POS1)
        (incr_posn INCR3 POSN1) (map_valid_incr _ _ _ (state_incr_trans _ _ _ INCR1 INCR3) WF)
        (alloc_regs_target_ok _ _ _ _ _ _ _ POS WF (regs_valid_nil _) EQ)
        (regs_valid_nil _)
        (regs_valid_incr _ _ _ INCR3 (alloc_regs_valid _ _ _ _ _ _ WF EQ)))
      (instr_at_incr _ _ _ _ INCR4 (add_instr_at _ _ _ _ _ POSN1 EQ1))
      OK List.not_mem_nil

theorem alloc_optreg_map_ok :
    ∀ map optid s1 r s2 i,
    0 < s1.st_nextreg →
    map_valid map s1 →
    alloc_optreg map optid s1 = .OK r s2 i →
    reg_map_ok map r optid := by
  intro map optid s1 r s2 i POS H H0
  cases optid with
  | some id =>
    obtain ⟨h, _⟩ := find_var_inv H0
    exact .reg_map_ok_somevar h
  | none =>
    exact .reg_map_ok_novar (new_reg_not_in_map _ _ _ _ _ H0 H) (by rw [new_reg_eq H0]; exact POS)

theorem tr_exitexpr_incr :
    ∀ s1 s2, state_incr s1 s2 →
    ∀ map a ns nexits,
    tr_exitexpr s1.st_code map a ns nexits →
    tr_exitexpr s2.st_code map a ns nexits := by
  intro s1 s2 EXT map a ns nexits H
  induction H with
  | tr_XEcond h => exact .tr_XEcond h
  | tr_XEjumptable h1 h2 h3 =>
    exact .tr_XEjumptable h1 (tr_expr_incr _ _ EXT _ _ _ _ _ _ _ h2) (instr_at_incr _ _ _ _ EXT h3)
  | tr_XEcondition h1 _ _ IH2 IH3 =>
    exact .tr_XEcondition (tr_condition_incr _ _ EXT _ _ _ _ _ _ h1) IH2 IH3
  | tr_XElet h1 h2 h3 _ IH4 =>
    exact .tr_XElet h1 h2 (tr_expr_incr _ _ EXT _ _ _ _ _ _ _ h3) IH4

theorem tr_stmt_incr :
    ∀ s1 s2, state_incr s1 s2 →
    ∀ map s ns nd nexits ngoto nret rret,
    tr_stmt s1.st_code map s ns nd nexits ngoto nret rret →
    tr_stmt s2.st_code map s ns nd nexits ngoto nret rret := by
  intro s1 s2 EXT map s ns nd nexits ngoto nret rret H
  have AT := fun pc i => instr_at_incr s1 s2 pc i EXT
  have I1 := tr_expr_incr s1 s2 EXT
  have I2 := tr_condition_incr s1 s2 EXT
  have I3 := tr_exprlist_incr s1 s2 EXT
  have I4 := tr_exitexpr_incr s1 s2 EXT
  induction H with
  | tr_Sskip => exact .tr_Sskip
  | tr_Sassign h1 h2 => exact .tr_Sassign h1 (I1 _ _ _ _ _ _ _ h2)
  | tr_Sstore h1 h2 h3 => exact .tr_Sstore (I3 _ _ _ _ _ _ h1) (I1 _ _ _ _ _ _ _ h2) (AT _ _ h3)
  | tr_Scall h1 h2 h3 h4 =>
    exact .tr_Scall (I1 _ _ _ _ _ _ _ h1) (I3 _ _ _ _ _ _ h2) (AT _ _ h3) h4
  | tr_Scall_imm h1 h2 h3 => exact .tr_Scall_imm (I3 _ _ _ _ _ _ h1) (AT _ _ h2) h3
  | tr_Stailcall h1 h2 h3 =>
    exact .tr_Stailcall (I1 _ _ _ _ _ _ _ h1) (I3 _ _ _ _ _ _ h2) (AT _ _ h3)
  | tr_Stailcall_imm h1 h2 => exact .tr_Stailcall_imm (I3 _ _ _ _ _ _ h1) (AT _ _ h2)
  | tr_Sbuiltin h1 h2 h3 => exact .tr_Sbuiltin (I3 _ _ _ _ _ _ h1) (AT _ _ h2) h3
  | tr_Sseq _ _ IH1 IH2 => exact .tr_Sseq IH1 IH2
  | tr_Sifthenelse _ _ h3 IH1 IH2 => exact .tr_Sifthenelse IH1 IH2 (I2 _ _ _ _ _ _ h3)
  | tr_Sloop _ h2 h3 IH => exact .tr_Sloop IH (AT _ _ h2) (AT _ _ h3)
  | tr_Sblock _ IH => exact .tr_Sblock IH
  | tr_Sexit h => exact .tr_Sexit h
  | tr_Sswitch h => exact .tr_Sswitch (I4 _ _ _ _ h)
  | tr_Sreturn_none => exact .tr_Sreturn_none
  | tr_Sreturn_some h => exact .tr_Sreturn_some (I1 _ _ _ _ _ _ _ h)
  | tr_Slabel h1 h2 _ IH => exact .tr_Slabel h1 (AT _ _ h2) IH
  | tr_Sgoto h => exact .tr_Sgoto h

theorem transl_exit_charact :
    ∀ nexits n s ne s' incr,
    transl_exit nexits n s = .OK ne s' incr →
    nexits[n]? = some ne ∧ s' = s := by
  intro nexits n s ne s' incr H
  unfold transl_exit at H
  revert H
  cases h : nexits[n]? with
  | none => intro H; exact (error_inv H).elim
  | some ne' => intro H; obtain ⟨rfl, rfl⟩ := ret_inv H; exact ⟨rfl, rfl⟩

theorem transl_jumptable_charact :
    ∀ nexits tbl s nl s' incr,
    transl_jumptable nexits tbl s = .OK nl s' incr →
    tr_jumptable nexits tbl nl ∧ s' = s := by
  intro nexits tbl
  induction tbl with
  | nil =>
    intro s nl s' incr H
    unfold transl_jumptable at H
    obtain ⟨rfl, rfl⟩ := ret_inv H
    refine ⟨?_, rfl⟩
    intro v act h
    simp [list_nth_z] at h
  | cons t1 tl IHtbl =>
    intro s nl s' incr H
    unfold transl_jumptable at H
    obtain ⟨n1, s1, INCR1, INCR2, EQ, H⟩ := bind_inversion _ _ _ _ _ _ H
    obtain ⟨nl1, s2, INCR3, INCR4, EQ1, H⟩ := bind_inversion _ _ _ _ _ _ H
    obtain ⟨rfl, rfl⟩ := ret_inv H
    obtain ⟨A, rfl⟩ := transl_exit_charact _ _ _ _ _ _ EQ
    obtain ⟨C, rfl⟩ := IHtbl _ _ _ _ EQ1
    refine ⟨?_, rfl⟩
    intro v act h
    simp only [list_nth_z] at h ⊢
    by_cases hv : v = 0
    · simp only [hv, if_true] at h ⊢
      cases h
      exact ⟨n1, rfl, A⟩
    · simp only [hv, if_false] at h ⊢
      exact C _ _ h

set_option linter.unusedVariables false in
theorem transl_exitexpr_charact :
    ∀ nexits a map s ns s' INCR
     (TR : transl_exitexpr map a nexits s = .OK ns s' INCR)
     (POS : 0 < s.st_nextreg) (POSN : 0 < s.st_nextnode)
     (WF : map_valid map s),
    tr_exitexpr s'.st_code map a ns nexits := by
  intro nexits a
  induction a with
  | XEexit n =>
    intro map s ns s' INCR TR POS POSN WF
    simp only [transl_exitexpr] at TR
    obtain ⟨A, rfl⟩ := transl_exit_charact _ _ _ _ _ _ TR
    exact .tr_XEcond A
  | XEjumptable a tbl =>
    intro map s ns s' INCR TR POS POSN WF
    simp only [transl_exitexpr] at TR
    obtain ⟨r, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨tbl', s2, INCR3, INCR4, EQ1, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨n1, s3, INCR5, INCR6, EQ2, EQ3⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨A, rfl⟩ := transl_jumptable_charact _ _ _ _ _ _ EQ1
    have I15 := state_incr_trans _ _ _ INCR1 INCR5
    exact .tr_XEjumptable A
      (transl_expr_charact a _ _ _ _ _ _ _ _ EQ3 (incr_posr I15 POS) (incr_posn I15 POSN)
        (map_valid_incr _ _ _ I15 WF) (alloc_reg_target_ok _ _ _ _ _ _ _ POS WF (regs_valid_nil _) EQ)
        (regs_valid_nil _) (reg_valid_incr _ _ _ INCR5 (alloc_reg_valid _ _ _ _ _ _ WF EQ)))
      (instr_at_incr _ _ _ _ INCR6 (add_instr_at _ _ _ _ _ (incr_posn INCR1 POSN) EQ2))
  | XEcondition c b1 b2 IH1 IH2 =>
    intro map s ns s' INCR TR POS POSN WF
    simp only [transl_exitexpr] at TR
    obtain ⟨nc, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨nb, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    have I13 := state_incr_trans _ _ _ INCR1 INCR3
    exact .tr_XEcondition
      (transl_condexpr_charact c _ _ _ _ _ _ _ _ EQ2 (incr_posr I13 POS) (incr_posn I13 POSN)
        (map_valid_incr _ _ _ I13 WF) (regs_valid_nil _))
      (tr_exitexpr_incr _ _ INCR4 _ _ _ _
        (IH1 _ _ _ _ _ EQ1 (incr_posr INCR1 POS) (incr_posn INCR1 POSN)
          (map_valid_incr _ _ _ INCR1 WF)))
      (tr_exitexpr_incr _ _ (state_incr_trans _ _ _ INCR3 INCR4) _ _ _ _
        (IH2 _ _ _ _ _ EQ POS POSN WF))
  | XElet a b IH =>
    intro map s ns s' INCR TR POS POSN WF
    simp only [transl_exitexpr] at TR
    obtain ⟨r, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨n1, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
    have I13 := state_incr_trans _ _ _ INCR1 INCR3
    have POSr : 0 < r := by rw [new_reg_eq EQ]; exact POS
    exact .tr_XElet (new_reg_not_in_map _ _ _ _ _ EQ WF) POSr
      (transl_expr_charact a _ _ _ _ _ _ _ _ EQ2 (incr_posr I13 POS) (incr_posn I13 POSN)
        (map_valid_incr _ _ _ I13 WF) (new_reg_target_ok _ _ _ _ _ _ _ POS WF (regs_valid_nil _) EQ)
        (regs_valid_nil _)
        (reg_valid_incr _ _ _ INCR3 (new_reg_valid _ _ _ _ EQ)))
      (tr_exitexpr_incr _ _ INCR4 _ _ _ _
        (IH _ _ _ _ _ EQ1 (incr_posr INCR1 POS) (incr_posn INCR1 POSN)
          (add_letvar_valid _ _ _ (map_valid_incr _ _ _ INCR1 WF) (new_reg_valid _ _ _ _ EQ))))

set_option linter.unusedVariables false in
theorem convert_builtin_res_charact :
    ∀ map oty res s res' s' INCR
    (TR : convert_builtin_res map oty res s = .OK res' s' INCR)
    (POS : 0 < s.st_nextreg)
    (WF : map_valid map s),
    tr_builtin_res map res res' := by
  intro map oty res s res' s' INCR TR POS WF
  cases res with
  | BR x =>
    simp only [convert_builtin_res] at TR
    obtain ⟨r, s1, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨rfl, rfl⟩ := ret_inv EQ1
    exact .tr_builtin_res_var (find_var_inv EQ).1
  | BR_none =>
    simp only [convert_builtin_res] at TR
    split at TR
    · obtain ⟨rfl, rfl⟩ := ret_inv TR
      exact .tr_builtin_res_none
    · obtain ⟨r, s1, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨rfl, rfl⟩ := ret_inv EQ1
      exact .tr_builtin_res_fresh (new_reg_not_in_map _ _ _ _ _ EQ WF)
        (by rw [new_reg_eq EQ]; exact POS)
  | BR_splitlong hi lo =>
    simp only [convert_builtin_res] at TR
    exact (error_inv TR).elim

-- Lean: inversion of `handle_error` with an `error` handler.
private theorem handle_error_inv {A : Type} {f : mon A} {msg : Errors.errmsg} {s1 s2 : state}
    {x : A} {i : state_incr s1 s2} (H : handle_error f (error msg) s1 = .OK x s2 i) :
    ∃ i', f s1 = .OK x s2 i' := by
  unfold handle_error at H
  split at H
  · rename_i a s' i' hf
    cases H
    exact ⟨i', hf⟩
  · exact (error_inv H).elim

-- Lean: Rocq's extraction `Parameter more_likely` (backend/RTLgen.v) is an explicit argument of
-- `transl_stmt` and `transl_function` (CONVENTIONS §4); the theorems below hold for every
-- such parameter, as in Rocq (implicit: determined by the hypotheses).
variable {more_likely : condexpr → stmt → stmt → Bool}

set_option linter.unusedVariables false in
theorem transl_stmt_charact :
    ∀ map stmt nd nexits ngoto nret rret s ns s' INCR
    (TR : transl_stmt more_likely map stmt nd nexits ngoto nret rret s = .OK ns s' INCR)
    (POS : 0 < s.st_nextreg) (POSN : 0 < s.st_nextnode)
    (GOTO : ∀ lbl n, (ngoto ! lbl) = some n → 0 < n)
    (WF : map_valid map s)
    (OK : return_reg_ok s map rret),
  tr_stmt s'.st_code map stmt ns nd nexits ngoto nret rret := by
  intro map stmt
  induction stmt with
  | Sskip =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    simp only [transl_stmt] at TR
    obtain ⟨rfl, rfl⟩ := ret_inv TR
    exact .tr_Sskip
  | Sassign v b =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    simp only [transl_stmt] at TR
    obtain ⟨r, s1, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨hr, rfl⟩ := find_var_inv EQ
    exact .tr_Sassign hr
      (transl_expr_assign_charact _ _ _ _ _ _ _ _ _ EQ1 POS POSN WF (.reg_map_ok_somevar hr))
  | Sstore chunk addr al b =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    simp only [transl_stmt] at TR
    obtain ⟨rl, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨r, s2, INCR3, INCR4, EQ1, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨no, s3, INCR5, INCR6, EQ2, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨n1, s4, INCR7, INCR8, EQ3, EQ4⟩ := bind_inversion _ _ _ _ _ _ TR
    have I13 := state_incr_trans _ _ _ INCR1 INCR3
    have I15 := state_incr_trans _ _ _ I13 INCR5
    have I17 := state_incr_trans _ _ _ I15 INCR7
    have VRL : regs_valid rl s1 := alloc_regs_valid _ _ _ _ _ _ WF EQ
    exact .tr_Sstore
      (transl_exprlist_charact al _ _ _ _ _ _ _ _ EQ4 (incr_posr I17 POS) (incr_posn I17 POSN)
        (map_valid_incr _ _ _ I17 WF)
        (alloc_regs_target_ok _ _ _ _ _ _ _ POS WF (regs_valid_nil _) EQ)
        (regs_valid_nil _)
        (regs_valid_incr _ _ _ (state_incr_trans _ _ _ (state_incr_trans _ _ _ INCR3 INCR5) INCR7) VRL))
      (tr_expr_incr _ _ INCR8 _ _ _ _ _ _ _
        (transl_expr_charact b _ _ _ _ _ _ _ _ EQ3 (incr_posr I15 POS) (incr_posn I15 POSN)
          (map_valid_incr _ _ _ I15 WF)
          (alloc_reg_target_ok _ _ _ _ _ _ _ (incr_posr INCR1 POS) (map_valid_incr _ _ _ INCR1 WF)
            VRL EQ1)
          (regs_valid_incr _ _ _ (state_incr_trans _ _ _ INCR3 INCR5) VRL)
          (reg_valid_incr _ _ _ INCR5
            (alloc_reg_valid _ _ _ _ _ _ (map_valid_incr _ _ _ INCR1 WF) EQ1))))
      (instr_at_incr _ _ _ _ (state_incr_trans _ _ _ INCR7 INCR8)
        (add_instr_at _ _ _ _ _ (incr_posn I13 POSN) EQ2))
  | Scall optid sig fn cl =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    cases fn with
    | inl b =>
      simp only [transl_stmt] at TR
      obtain ⟨rf, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨rargs, s2, INCR3, INCR4, EQ1, TR⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨r, s3, INCR5, INCR6, EQ2, TR⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨n1, s4, INCR7, INCR8, EQ3, TR⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨n2, s5, INCR9, INCR10, EQ4, EQ5⟩ := bind_inversion _ _ _ _ _ _ TR
      have I13 := state_incr_trans _ _ _ INCR1 INCR3
      have I15 := state_incr_trans _ _ _ I13 INCR5
      have I17 := state_incr_trans _ _ _ I15 INCR7
      have I19 := state_incr_trans _ _ _ I17 INCR9
      have VRF : reg_valid rf s1 := alloc_reg_valid _ _ _ _ _ _ WF EQ
      have RV : regs_valid [rf] s1 := regs_valid_cons _ _ _ VRF (regs_valid_nil _)
      have VRA : regs_valid rargs s2 :=
        alloc_regs_valid _ _ _ _ _ _ (map_valid_incr _ _ _ INCR1 WF) EQ1
      have I37 := state_incr_trans _ _ _ INCR5 INCR7
      exact .tr_Scall
        (transl_expr_charact b _ _ _ _ _ _ _ _ EQ5 (incr_posr I19 POS) (incr_posn I19 POSN)
          (map_valid_incr _ _ _ I19 WF)
          (alloc_reg_target_ok _ _ _ _ _ _ _ POS WF (regs_valid_nil _) EQ)
          (regs_valid_nil _)
          (reg_valid_incr _ _ _ (state_incr_trans _ _ _ (state_incr_trans _ _ _ INCR3 I37) INCR9) VRF))
        (tr_exprlist_incr _ _ INCR10 _ _ _ _ _ _
          (transl_exprlist_charact cl _ _ _ _ _ _ _ _ EQ4 (incr_posr I17 POS) (incr_posn I17 POSN)
            (map_valid_incr _ _ _ I17 WF)
            (alloc_regs_target_ok _ _ _ _ _ _ _ (incr_posr INCR1 POS)
              (map_valid_incr _ _ _ INCR1 WF) RV EQ1)
            (regs_valid_incr _ _ _ (state_incr_trans _ _ _ INCR3 I37) RV)
            (regs_valid_incr _ _ _ I37 VRA)))
        (instr_at_incr _ _ _ _ (state_incr_trans _ _ _ INCR9 INCR10)
          (add_instr_at _ _ _ _ _ (incr_posn I15 POSN) EQ3))
        (alloc_optreg_map_ok _ _ _ _ _ _ (incr_posr I13 POS) (map_valid_incr _ _ _ I13 WF) EQ2)
    | inr id =>
      simp only [transl_stmt] at TR
      obtain ⟨rargs, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨r, s2, INCR3, INCR4, EQ1, TR⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨n1, s3, INCR5, INCR6, EQ2, EQ3⟩ := bind_inversion _ _ _ _ _ _ TR
      have I13 := state_incr_trans _ _ _ INCR1 INCR3
      have I15 := state_incr_trans _ _ _ I13 INCR5
      exact .tr_Scall_imm
        (transl_exprlist_charact cl _ _ _ _ _ _ _ _ EQ3 (incr_posr I15 POS) (incr_posn I15 POSN)
          (map_valid_incr _ _ _ I15 WF)
          (alloc_regs_target_ok _ _ _ _ _ _ _ POS WF (regs_valid_nil _) EQ)
          (regs_valid_nil _)
          (regs_valid_incr _ _ _ (state_incr_trans _ _ _ INCR3 INCR5)
            (alloc_regs_valid _ _ _ _ _ _ WF EQ)))
        (instr_at_incr _ _ _ _ INCR6 (add_instr_at _ _ _ _ _ (incr_posn I13 POSN) EQ2))
        (alloc_optreg_map_ok _ _ _ _ _ _ (incr_posr INCR1 POS) (map_valid_incr _ _ _ INCR1 WF) EQ1)
  | Stailcall sig fn cl =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    cases fn with
    | inl b =>
      simp only [transl_stmt] at TR
      obtain ⟨rf, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨rargs, s2, INCR3, INCR4, EQ1, TR⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨n1, s3, INCR5, INCR6, EQ2, TR⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨n2, s4, INCR7, INCR8, EQ3, EQ4⟩ := bind_inversion _ _ _ _ _ _ TR
      have I13 := state_incr_trans _ _ _ INCR1 INCR3
      have I15 := state_incr_trans _ _ _ I13 INCR5
      have I17 := state_incr_trans _ _ _ I15 INCR7
      have VRF : reg_valid rf s1 := alloc_reg_valid _ _ _ _ _ _ WF EQ
      have RV : regs_valid [rf] s1 := regs_valid_cons _ _ _ VRF (regs_valid_nil _)
      have VRA : regs_valid rargs s2 :=
        alloc_regs_valid _ _ _ _ _ _ (map_valid_incr _ _ _ INCR1 WF) EQ1
      have I35 := state_incr_trans _ _ _ INCR3 INCR5
      exact .tr_Stailcall
        (transl_expr_charact b _ _ _ _ _ _ _ _ EQ4 (incr_posr I17 POS) (incr_posn I17 POSN)
          (map_valid_incr _ _ _ I17 WF)
          (alloc_reg_target_ok _ _ _ _ _ _ _ POS WF (regs_valid_nil _) EQ)
          (regs_valid_nil _)
          (reg_valid_incr _ _ _ (state_incr_trans _ _ _ I35 INCR7) VRF))
        (tr_exprlist_incr _ _ INCR8 _ _ _ _ _ _
          (transl_exprlist_charact cl _ _ _ _ _ _ _ _ EQ3 (incr_posr I15 POS) (incr_posn I15 POSN)
            (map_valid_incr _ _ _ I15 WF)
            (alloc_regs_target_ok _ _ _ _ _ _ _ (incr_posr INCR1 POS)
              (map_valid_incr _ _ _ INCR1 WF) RV EQ1)
            (regs_valid_incr _ _ _ I35 RV)
            (regs_valid_incr _ _ _ INCR5 VRA)))
        (instr_at_incr _ _ _ _ (state_incr_trans _ _ _ INCR7 INCR8)
          (add_instr_at _ _ _ _ _ (incr_posn I13 POSN) EQ2))
    | inr id =>
      simp only [transl_stmt] at TR
      obtain ⟨rargs, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨n1, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
      have I13 := state_incr_trans _ _ _ INCR1 INCR3
      exact .tr_Stailcall_imm
        (transl_exprlist_charact cl _ _ _ _ _ _ _ _ EQ2 (incr_posr I13 POS) (incr_posn I13 POSN)
          (map_valid_incr _ _ _ I13 WF)
          (alloc_regs_target_ok _ _ _ _ _ _ _ POS WF (regs_valid_nil _) EQ)
          (regs_valid_nil _)
          (regs_valid_incr _ _ _ INCR3 (alloc_regs_valid _ _ _ _ _ _ WF EQ)))
        (instr_at_incr _ _ _ _ INCR4 (add_instr_at _ _ _ _ _ (incr_posn INCR1 POSN) EQ1))
  | Sbuiltin res ef args =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    simp only [transl_stmt] at TR
    obtain ⟨rargs, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨res', s2, INCR3, INCR4, EQ1, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨n1, s3, INCR5, INCR6, EQ2, EQ3⟩ := bind_inversion _ _ _ _ _ _ TR
    have I13 := state_incr_trans _ _ _ INCR1 INCR3
    have I15 := state_incr_trans _ _ _ I13 INCR5
    exact .tr_Sbuiltin
      (transl_exprlist_charact _ _ _ _ _ _ _ _ _ EQ3 (incr_posr I15 POS) (incr_posn I15 POSN)
        (map_valid_incr _ _ _ I15 WF)
        (alloc_regs_target_ok _ _ _ _ _ _ _ POS WF (regs_valid_nil _) EQ)
        (regs_valid_nil _)
        (regs_valid_incr _ _ _ (state_incr_trans _ _ _ INCR3 INCR5)
          (alloc_regs_valid _ _ _ _ _ _ WF EQ)))
      (instr_at_incr _ _ _ _ INCR6 (add_instr_at _ _ _ _ _ (incr_posn I13 POSN) EQ2))
      (convert_builtin_res_charact _ _ _ _ _ _ _ EQ1 (incr_posr INCR1 POS)
        (map_valid_incr _ _ _ INCR1 WF))
  | Sseq s1 s2 IH1 IH2 =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    simp only [transl_stmt] at TR
    obtain ⟨n, s0, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ TR
    exact .tr_Sseq
      (tr_stmt_incr _ _ INCR2 _ _ _ _ _ _ _ _ (IH2 _ _ _ _ _ _ _ _ _ EQ POS POSN GOTO WF OK))
      (IH1 _ _ _ _ _ _ _ _ _ EQ1 (incr_posr INCR1 POS) (incr_posn INCR1 POSN) GOTO
        (map_valid_incr _ _ _ INCR1 WF) (return_reg_ok_incr _ _ _ OK _ INCR1))
  | Sifthenelse c strue sfalse IH1 IH2 =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    simp only [transl_stmt] at TR
    split at TR
    · obtain ⟨nfalse, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨ntrue, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
      have I13 := state_incr_trans _ _ _ INCR1 INCR3
      exact .tr_Sifthenelse
        (tr_stmt_incr _ _ INCR4 _ _ _ _ _ _ _ _
          (IH1 _ _ _ _ _ _ _ _ _ EQ1 (incr_posr INCR1 POS) (incr_posn INCR1 POSN) GOTO
            (map_valid_incr _ _ _ INCR1 WF) (return_reg_ok_incr _ _ _ OK _ INCR1)))
        (tr_stmt_incr _ _ (state_incr_trans _ _ _ INCR3 INCR4) _ _ _ _ _ _ _ _
          (IH2 _ _ _ _ _ _ _ _ _ EQ POS POSN GOTO WF OK))
        (transl_condexpr_charact c _ _ _ _ _ _ _ _ EQ2 (incr_posr I13 POS) (incr_posn I13 POSN)
          (map_valid_incr _ _ _ I13 WF) (regs_valid_nil _))
    · obtain ⟨ntrue, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨nfalse, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
      have I13 := state_incr_trans _ _ _ INCR1 INCR3
      exact .tr_Sifthenelse
        (tr_stmt_incr _ _ (state_incr_trans _ _ _ INCR3 INCR4) _ _ _ _ _ _ _ _
          (IH1 _ _ _ _ _ _ _ _ _ EQ POS POSN GOTO WF OK))
        (tr_stmt_incr _ _ INCR4 _ _ _ _ _ _ _ _
          (IH2 _ _ _ _ _ _ _ _ _ EQ1 (incr_posr INCR1 POS) (incr_posn INCR1 POSN) GOTO
            (map_valid_incr _ _ _ INCR1 WF) (return_reg_ok_incr _ _ _ OK _ INCR1)))
        (transl_condexpr_charact c _ _ _ _ _ _ _ _ EQ2 (incr_posr I13 POS) (incr_posn I13 POSN)
          (map_valid_incr _ _ _ I13 WF) (regs_valid_nil _))
  | Sloop sbody IH =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    simp only [transl_stmt] at TR
    obtain ⟨n1, s1, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨n2, s2, INCR3, INCR4, EQ1, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨u, s3, INCR5, INCR6, EQ2, EQ3⟩ := bind_inversion _ _ _ _ _ _ TR
    have I13 := state_incr_trans _ _ _ INCR1 INCR3
    have I15 := state_incr_trans _ _ _ I13 INCR5
    have POSn1 : 0 < n1 := by rw [reserve_instr_eq EQ]; exact POSN
    exact .tr_Sloop
      (tr_stmt_incr _ _ (state_incr_trans _ _ _ INCR5 INCR6) _ _ _ _ _ _ _ _
        (IH _ _ _ _ _ _ _ _ _ EQ1 (incr_posr INCR1 POS) (incr_posn INCR1 POSN) GOTO
          (map_valid_incr _ _ _ INCR1 WF) (return_reg_ok_incr _ _ _ OK _ INCR1)))
      (add_instr_at _ _ _ _ _ (incr_posn I15 POSN) EQ3)
      (instr_at_incr _ _ _ _ INCR6 (update_instr_at _ _ _ _ _ _ POSn1 EQ2))
  | Sblock sbody IH =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    simp only [transl_stmt] at TR
    exact .tr_Sblock (IH _ _ _ _ _ _ _ _ _ TR POS POSN GOTO WF OK)
  | Sexit n =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    simp only [transl_stmt] at TR
    obtain ⟨A, rfl⟩ := transl_exit_charact _ _ _ _ _ _ TR
    exact .tr_Sexit A
  | Sswitch a =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    simp only [transl_stmt] at TR
    exact .tr_Sswitch (transl_exitexpr_charact _ _ _ _ _ _ _ TR POS POSN WF)
  | Sreturn o =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    cases o with
    | none =>
      simp only [transl_stmt] at TR
      obtain ⟨rfl, rfl⟩ := ret_inv TR
      exact .tr_Sreturn_none
    | some a =>
      cases rret with
      | none => simp only [transl_stmt] at TR; exact (error_inv TR).elim
      | some r =>
        simp only [transl_stmt] at TR
        cases OK with
        | return_reg_ok_some _ h1 h2 h3 =>
          exact .tr_Sreturn_some
            (transl_expr_charact a _ _ _ _ _ _ _ _ TR POS POSN WF
              (.target_reg_other _ _ h1 h2 List.not_mem_nil) (regs_valid_nil _) h3)
  | Slabel lbl s1 IH =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    simp only [transl_stmt] at TR
    obtain ⟨n0, s0, INCR1, INCR2, EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    revert TR
    cases hl : (ngoto ! lbl) with
    | none => intro TR; exact (error_inv TR).elim
    | some n =>
      intro TR
      obtain ⟨u, s2, INCR3, INCR4, EQ1, EQ2⟩ := bind_inversion _ _ _ _ _ _ TR
      obtain ⟨rfl, rfl⟩ := ret_inv EQ2
      obtain ⟨i', EQ1'⟩ := handle_error_inv EQ1
      exact .tr_Slabel hl (update_instr_at _ _ _ _ _ _ (GOTO _ _ hl) EQ1')
        (tr_stmt_incr _ _ INCR3 _ _ _ _ _ _ _ _ (IH _ _ _ _ _ _ _ _ _ EQ POS POSN GOTO WF OK))
  | Sgoto lbl =>
    intro nd nexits ngoto nret rret s ns s' INCR TR POS POSN GOTO WF OK
    simp only [transl_stmt] at TR
    revert TR
    cases hl : (ngoto ! lbl) with
    | none => intro TR; exact (error_inv TR).elim
    | some n =>
      intro TR
      obtain ⟨rfl, rfl⟩ := ret_inv TR
      exact .tr_Sgoto hl

-- Lean: the nodes reserved for the labels are positive (they come from `st_nextnode`).
private theorem reserve_labels_pos :
    ∀ (st : stmt) lm s lm' s' i,
    reserve_labels st lm s = .OK lm' s' i →
    0 < s.st_nextnode →
    (∀ lbl n, (lm ! lbl) = some n → 0 < n) →
    ∀ lbl n, (lm' ! lbl) = some n → 0 < n := by
  intro st
  induction st with
  | Sseq s1 s2 IH1 IH2 =>
    intro lm s lm' s' i H P G
    simp only [reserve_labels] at H
    obtain ⟨lm1, s0, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ H
    exact IH1 _ _ _ _ _ EQ1 (incr_posn INCR1 P) (IH2 _ _ _ _ _ EQ P G)
  | Sifthenelse c s1 s2 IH1 IH2 =>
    intro lm s lm' s' i H P G
    simp only [reserve_labels] at H
    obtain ⟨lm1, s0, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ H
    exact IH1 _ _ _ _ _ EQ1 (incr_posn INCR1 P) (IH2 _ _ _ _ _ EQ P G)
  | Sloop s1 IH =>
    intro lm s lm' s' i H P G
    simp only [reserve_labels] at H
    exact IH _ _ _ _ _ H P G
  | Sblock s1 IH =>
    intro lm s lm' s' i H P G
    simp only [reserve_labels] at H
    exact IH _ _ _ _ _ H P G
  | Slabel l s1 IH =>
    intro lm s lm' s' i H P G
    simp only [reserve_labels] at H
    obtain ⟨lm1, s0, INCR1, INCR2, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ H
    have G1 := IH _ _ _ _ _ EQ P G
    unfold alloc_label at EQ1
    obtain ⟨n0, s2, INCR3, INCR4, EQ2, EQ3⟩ := bind_inversion _ _ _ _ _ _ EQ1
    obtain ⟨rfl, rfl⟩ := ret_inv EQ3
    intro lbl n h
    by_cases hl : lbl = l
    · subst hl
      have hpos : 0 < lbl := by
        rcases Nat.eq_zero_or_pos lbl with h0 | h0
        · subst h0; rw [PTree.get_zero] at h; cases h
        · exact h0
      rw [PTree.gss _ hpos] at h; cases h
      rw [reserve_instr_eq EQ2]; exact incr_posn INCR1 P
    · rw [PTree.gso _ _ _ _ hl] at h
      exact G1 _ _ h
  | _ =>
    intro lm s lm' s' i H P G
    simp only [reserve_labels] at H
    obtain ⟨rfl, rfl⟩ := ret_inv H
    exact G

theorem transl_function_charact :
    ∀ f tf,
    transl_function more_likely f = Errors.OK tf →
    tr_function f tf := by
  intro f tf H
  unfold transl_function at H
  split at H
  · cases H
  · rename_i nentry rparams sfinal INCR TR
    cases H
    unfold transl_fun at TR
    obtain ⟨ngoto, s0, INCR0, INCR0', EQ, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨rparams', map1, s1, INCR1, INCR1', EQ1, TR⟩ := bind2_inversion _ _ _ _ _ _ TR
    obtain ⟨rvars, map2, s2, INCR2, INCR2', EQ2, TR⟩ := bind2_inversion _ _ _ _ _ _ TR
    obtain ⟨rret, s3, INCR3, INCR3', EQ3, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨nret, s4, INCR4, INCR4', EQ4, TR⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨nentry', s5, INCR5, INCR5', EQ5, EQ6⟩ := bind_inversion _ _ _ _ _ _ TR
    obtain ⟨E, rfl⟩ := ret_inv EQ6
    cases E
    have P0 : 0 < s0.st_nextreg := incr_posr INCR0 (by decide)
    have PN0 : 0 < s0.st_nextnode := incr_posn INCR0 (by decide)
    obtain ⟨A, B⟩ := add_vars_valid _ _ _ _ _ _ _ EQ1 (init_mapping_valid _)
    obtain ⟨C, D⟩ := add_vars_valid _ _ _ _ _ _ _ EQ2 B
    have I23 := INCR3
    have I34 := INCR4
    have P2 := incr_posr INCR2 (incr_posr INCR1 P0)
    have PN2 := incr_posn INCR2 (incr_posn INCR1 PN0)
    refine .tr_function_intro (ngoto := ngoto) (nret := nret) (rret := rret) P0 EQ1 EQ2 rfl ?_ ?_
    · exact transl_stmt_charact _ _ _ _ _ _ _ _ _ _ _ EQ5 (incr_posr I34 (incr_posr I23 P2))
        (incr_posn I34 (incr_posn I23 PN2))
        (reserve_labels_pos _ _ _ _ _ _ EQ (by decide) (fun lbl n h => by
          rw [PTree.gempty] at h; cases h))
        (map_valid_incr _ _ _ (state_incr_trans _ _ _ I23 I34) D)
        (return_reg_ok_incr _ _ _ (new_reg_return_ok _ _ _ _ _ _ P2 EQ3 D) _ I34)
    · exact instr_at_incr _ _ _ _ INCR5 (add_instr_at _ _ _ _ _ (incr_posn I23 PN2) EQ4)

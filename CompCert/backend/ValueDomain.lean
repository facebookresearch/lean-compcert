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
import CompCert.lib.Zbits
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.lib.Lattice
import CompCert.driver.Compopts
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.common.Globalenvs
import CompCert.common.Events
import CompCert.backend.Registers
import CompCert.backend.RTL
import CompCert.x86.Conventions1

-- Lean port of CompCert 3.17 backend/ValueDomain.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.ValueDomain

-- Rocq: From Coq Require Import FunInd Zwf.
-- Rocq: Require Import Coqlib Maps Zbits Integers Floats Lattice.
-- Rocq: Require Import Compopts AST.
-- Rocq: Require Import Values Memory Globalenvs Builtins Events.
-- Rocq: Require Import Registers RTL.
-- Rocq: Require Conventions1.
-- (`tt` is `()`.)
open CompCert.Coqlib CompCert.Maps CompCert.Zbits CompCert.Integers CompCert.Floats CompCert.Lattice
  CompCert.Compopts CompCert.AST CompCert.Values CompCert.Globalenvs CompCert.Builtins
  CompCert.Events CompCert.Registers CompCert.RTL
open CompCert.Memdata
open CompCert.Mem (mem)
open CompCert.Memtype
open CompCert.AST.typ (Tint Tfloat Tlong Tsingle Tany32 Tany64)
open CompCert.AST.xtype (Xbool Xint8signed Xint8unsigned Xint16signed Xint16unsigned Xint Xfloat Xlong
  Xsingle Xptr Xany32 Xany64 Xvoid)
open CompCert.AST.memory_chunk (Mbool Mint8signed Mint8unsigned Mint16signed Mint16unsigned Mint32 Mint64
  Mfloat32 Mfloat64 Many32 Many64)

set_option maxRecDepth 100000

/-! The abstract domains for value analysis -/

inductive block_class : Type where
  | BCinvalid
  | BCglob (id : ident)
  | BCstack
  | BCother
  deriving DecidableEq, Inhabited

export block_class (BCinvalid BCglob BCstack BCother)

abbrev block_class_eq : ∀ (x y : block_class), Decidable (x = y) := inferInstance

structure block_classification : Type where
  BC ::
  bc_img : block → block_class
  bc_stack : ∀ b1 b2, bc_img b1 = BCstack → bc_img b2 = BCstack → b1 = b2
  bc_glob : ∀ b1 b2 id, bc_img b1 = BCglob id → bc_img b2 = BCglob id → b1 = b2

-- Lean: Rocq's coercion `bc_img :>`.
instance : CoeFun block_classification (fun _ => block → block_class) :=
  ⟨block_classification.bc_img⟩

export block_classification (bc_img bc_stack bc_glob)

def bc_below (bc : block_classification) (bound : block) : Prop :=
  ∀ b, bc b ≠ BCinvalid → Plt b bound

theorem bc_below_invalid :
    ∀ b bc bound, ¬ Plt b bound → bc_below bc bound → bc b = BCinvalid := by
  intro b bc bound H H0
  by_cases h : bc b = BCinvalid
  · exact h
  · exact absurd (H0 b h) H

-- Rocq: Global Hint Extern 2 (_ = _) => congruence : va.
-- Rocq: Global Hint Extern 2 (_ <> _) => congruence : va.
-- Rocq: Global Hint Extern 2 (_ < _) => extlia : va.
-- Rocq: Global Hint Extern 2 (_ <= _) => extlia : va.
-- Rocq: Global Hint Extern 2 (_ > _) => extlia : va.
-- Rocq: Global Hint Extern 2 (_ >= _) => extlia : va.

section MATCH

variable (bc : block_classification)

/-! # Abstracting the result of conditions (type `option bool`) -/

inductive abool where
  /-- always `None` (undefined) -/
  | Bnone
  /-- always `Some b` (defined and known to be `b`) -/
  | Just (b : Bool)
  /-- either `None` or `Some b` (known to be `b` if defined) -/
  | Maybe (b : Bool)
  /-- unknown, all results are possible -/
  | Btop
  deriving DecidableEq, Inhabited

export abool (Bnone Just Maybe Btop)

inductive cmatch : Option Bool → abool → Prop where
  | cmatch_none : cmatch none Bnone
  | cmatch_just {b} : cmatch (some b) (Just b)
  | cmatch_maybe_none {b} : cmatch none (Maybe b)
  | cmatch_maybe_some {b} : cmatch (some b) (Maybe b)
  | cmatch_top {ob} : cmatch ob Btop

export cmatch (cmatch_none cmatch_just cmatch_maybe_none cmatch_maybe_some cmatch_top)

-- Rocq: Hint Constructors cmatch : va.

def club (x y : abool) : abool :=
  match x, y with
  | Bnone, Bnone => Bnone
  | Bnone, Just b | Bnone, Maybe b => Maybe b
  | Just b, Bnone | Maybe b, Bnone => Maybe b
  | Just b1, Just b2 => if b1 == b2 then x else Btop
  | Maybe b1, Maybe b2 => if b1 == b2 then x else Btop
  | Maybe b1, Just b2 => if b1 == b2 then x else Btop
  | Just b1, Maybe b2 => if b1 == b2 then y else Btop
  | _, _ => Btop

theorem cmatch_lub_l :
    ∀ ob x y, cmatch ob x → cmatch ob (club x y) := by
  intro ob x y H
  cases H <;> cases y <;> simp only [club] <;> (try split) <;>
    first | constructor | (rename_i h; simp at h; subst h; constructor)

theorem cmatch_lub_r :
    ∀ ob x y, cmatch ob y → cmatch ob (club x y) := by
  intro ob x y H
  cases H <;> cases x <;> simp only [club] <;> (try split) <;>
    first | constructor | (rename_i h; simp at h; subst h; constructor)

def cnot (x : abool) : abool :=
  match x with
  | Just b => Just (!b)
  | Maybe b => Maybe (!b)
  | _ => x

theorem cnot_sound :
    ∀ ob x, cmatch ob x → cmatch (option_map (fun b => !b) ob) (cnot x) := by
  intro ob x H; cases H <;> constructor

/-! # Abstracting pointers -/

inductive aptr : Type where
  /-- bottom (empty set of pointers) -/
  | Pbot
  /-- pointer into the block for global variable `id` at offset `ofs` -/
  | Gl (id : ident) (ofs : ptrofs)
  /-- pointer anywhere into the block for global `id` -/
  | Glo (id : ident)
  /-- pointer into any global variable -/
  | Glob
  /-- pointer into the current stack frame at offset `ofs` -/
  | Stk (ofs : ptrofs)
  /-- pointer anywhere into the current stack frame -/
  | Stack
  /-- pointer anywhere but into the current stack frame -/
  | Nonstack
  /-- any valid pointer -/
  | Ptop
  deriving DecidableEq, Inhabited

export aptr (Pbot Gl Glo Glob Stk Stack Nonstack Ptop)

abbrev eq_aptr : ∀ (p1 p2 : aptr), Decidable (p1 = p2) := inferInstance

inductive pmatch (b : block) (ofs : ptrofs) : aptr → Prop where
  | pmatch_gl {id} :
      bc b = BCglob id →
      pmatch b ofs (Gl id ofs)
  | pmatch_glo {id} :
      bc b = BCglob id →
      pmatch b ofs (Glo id)
  | pmatch_glob {id} :
      bc b = BCglob id →
      pmatch b ofs Glob
  | pmatch_stk :
      bc b = BCstack →
      pmatch b ofs (Stk ofs)
  | pmatch_stack :
      bc b = BCstack →
      pmatch b ofs Stack
  | pmatch_nonstack :
      bc b ≠ BCstack → bc b ≠ BCinvalid →
      pmatch b ofs Nonstack
  | pmatch_top :
      bc b ≠ BCinvalid →
      pmatch b ofs Ptop

export pmatch (pmatch_gl pmatch_glo pmatch_glob pmatch_stk pmatch_stack pmatch_nonstack pmatch_top)

-- Rocq: Hint Constructors pmatch: va.

inductive pge : aptr → aptr → Prop where
  | pge_top {p} : pge Ptop p
  | pge_bot {p} : pge p Pbot
  | pge_refl {p} : pge p p
  | pge_glo_gl {id ofs} : pge (Glo id) (Gl id ofs)
  | pge_glob_gl {id ofs} : pge Glob (Gl id ofs)
  | pge_glob_glo {id} : pge Glob (Glo id)
  | pge_ns_gl {id ofs} : pge Nonstack (Gl id ofs)
  | pge_ns_glo {id} : pge Nonstack (Glo id)
  | pge_ns_glob : pge Nonstack Glob
  | pge_stack_stk {ofs} : pge Stack (Stk ofs)

export pge (pge_top pge_bot pge_refl pge_glo_gl pge_glob_gl pge_glob_glo pge_ns_gl pge_ns_glo
  pge_ns_glob pge_stack_stk)

-- Rocq: Hint Constructors pge: va.

theorem pge_trans :
    ∀ p q, pge p q → ∀ r, pge q r → pge p r := by
  intro p q H r PM
  cases H <;> cases PM <;> constructor

theorem pmatch_ge :
    ∀ b ofs p q, pge p q → pmatch bc b ofs q → pmatch bc b ofs p := by
  intro b ofs p q H PM
  cases H with
  | pge_top =>
    exact pmatch_top (by cases PM <;> simp_all)
  | pge_bot => cases PM
  | pge_refl => exact PM
  | pge_glo_gl => cases PM with | pmatch_gl h => exact pmatch_glo h
  | pge_glob_gl => cases PM with | pmatch_gl h => exact pmatch_glob h
  | pge_glob_glo => cases PM with | pmatch_glo h => exact pmatch_glob h
  | pge_ns_gl => cases PM with | pmatch_gl h => exact pmatch_nonstack (by simp [h]) (by simp [h])
  | pge_ns_glo => cases PM with | pmatch_glo h => exact pmatch_nonstack (by simp [h]) (by simp [h])
  | pge_ns_glob => cases PM with | pmatch_glob h => exact pmatch_nonstack (by simp [h]) (by simp [h])
  | pge_stack_stk => cases PM with | pmatch_stk h => exact pmatch_stack h

theorem pmatch_top' : ∀ b ofs p, pmatch bc b ofs p → pmatch bc b ofs Ptop := by
  intro b ofs p H
  exact pmatch_ge bc b ofs Ptop p pge_top H

def plub (p q : aptr) : aptr :=
  match p, q with
  | Pbot, _ => q
  | _, Pbot => p
  | Gl id1 ofs1, Gl id2 ofs2 =>
      if id1 = id2 then if ofs1 = ofs2 then p else Glo id1 else Glob
  | Gl id1 _ofs1, Glo id2 =>
      if id1 = id2 then q else Glob
  | Glo id1, Gl id2 _ofs2 =>
      if id1 = id2 then p else Glob
  | Glo id1, Glo id2 =>
      if id1 = id2 then p else Glob
  | Gl _ _, Glob | Glo _, Glob | Glob, Glob => Glob
  | Glob, Gl _ _ | Glob, Glo _ => Glob
  | Gl _ _, Nonstack | Glo _, Nonstack | Glob, Nonstack | Nonstack, Nonstack =>
      Nonstack
  | Nonstack, Gl _ _ | Nonstack, Glo _ | Nonstack, Glob =>
      Nonstack
  | Stk ofs1, Stk ofs2 =>
      if ofs1 = ofs2 then p else Stack
  | Stk _, Stack | Stack, Stack =>
      Stack
  | Stack, Stk _ =>
      Stack
  | _, _ => Ptop

theorem plub_comm :
    ∀ p q, plub p q = plub q p := by
  intro p q
  cases p <;> cases q <;> dsimp only [plub] <;>
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> subst_vars <;> simp_all

theorem pge_lub_l :
    ∀ p q, pge (plub p q) p := by
  intro p q
  cases p <;> cases q <;> dsimp only [plub] <;>
    (try split) <;> (try split) <;> subst_vars <;> constructor

theorem pge_lub_r :
    ∀ p q, pge (plub p q) q := by
  intro p q; rw [plub_comm]; apply pge_lub_l

theorem pmatch_lub_l :
    ∀ b ofs p q, pmatch bc b ofs p → pmatch bc b ofs (plub p q) := by
  intro b ofs p q H
  exact pmatch_ge bc b ofs _ _ (pge_lub_l p q) H

theorem pmatch_lub_r :
    ∀ b ofs p q, pmatch bc b ofs q → pmatch bc b ofs (plub p q) := by
  intro b ofs p q H
  exact pmatch_ge bc b ofs _ _ (pge_lub_r p q) H

theorem plub_least :
    ∀ r p q, pge r p → pge r q → pge r (plub p q) := by
  intro r p q H H0
  cases p <;> cases q <;> dsimp only [plub] <;> (try split) <;> (try split) <;> subst_vars <;>
    first | assumption | (cases H <;> cases H0 <;> first | constructor | simp_all)

def pincl (p q : aptr) : Bool :=
  match p, q with
  | Pbot, _ => true
  | Gl id1 ofs1, Gl id2 ofs2 => decide (id1 = id2) && decide (ofs1 = ofs2)
  | Gl id1 _ofs1, Glo id2 => decide (id1 = id2)
  | Glo id1, Glo id2 => decide (id1 = id2)
  | Gl _ _, Glob | Glo _, Glob | Glob, Glob => true
  | Gl _ _, Nonstack | Glo _, Nonstack | Glob, Nonstack | Nonstack, Nonstack => true
  | Stk ofs1, Stk ofs2 => decide (ofs1 = ofs2)
  | Stk _ofs1, Stack => true
  | Stack, Stack => true
  | _, Ptop => true
  | _, _ => false

theorem pincl_ge : ∀ p q, pincl p q = true → pge q p := by
  intro p q H
  cases p <;> cases q <;> dsimp only [pincl] at H <;>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at H <;>
    (try obtain ⟨rfl, rfl⟩ := H) <;> (try subst H) <;> first | constructor | cases H

theorem ge_pincl : ∀ p q, pge p q → pincl q p = true := by
  intro p q H
  cases H with
  | pge_top => cases q <;> rfl
  | pge_bot => rfl
  | pge_refl => cases p <;> dsimp only [pincl] <;> simp only [decide_true, Bool.and_self]
  | _ => dsimp only [pincl] <;> simp only [decide_true]

theorem pincl_sound :
    ∀ b ofs p q,
    pincl p q = true → pmatch bc b ofs p → pmatch bc b ofs q := by
  intro b ofs p q H H0
  exact pmatch_ge bc b ofs _ _ (pincl_ge p q H) H0

def padd (p : aptr) (n : ptrofs) : aptr :=
  match p with
  | Gl id ofs => Gl id (Ptrofs.add ofs n)
  | Stk ofs => Stk (Ptrofs.add ofs n)
  | _ => p

theorem padd_sound :
    ∀ b ofs p delta,
    pmatch bc b ofs p →
    pmatch bc b (Ptrofs.add ofs delta) (padd p delta) := by
  intro b ofs p delta H
  cases H <;> simp only [padd] <;> constructor <;> assumption

def psub (p : aptr) (n : ptrofs) : aptr :=
  match p with
  | Gl id ofs => Gl id (Ptrofs.sub ofs n)
  | Stk ofs => Stk (Ptrofs.sub ofs n)
  | _ => p

theorem psub_sound :
    ∀ b ofs p delta,
    pmatch bc b ofs p →
    pmatch bc b (Ptrofs.sub ofs delta) (psub p delta) := by
  intro b ofs p delta H
  cases H <;> simp only [psub] <;> constructor <;> assumption

def poffset (p : aptr) : aptr :=
  match p with
  | Gl id _ofs => Glo id
  | Stk _ofs => Stack
  | _ => p

theorem poffset_sound :
    ∀ b ofs1 ofs2 p,
    pmatch bc b ofs1 p →
    pmatch bc b ofs2 (poffset p) := by
  intro b ofs1 ofs2 p H
  cases H <;> simp only [poffset] <;> constructor <;> assumption

def cmp_different_blocks (c : comparison) : abool :=
  match c with
  | Ceq => Maybe false
  | Cne => Maybe true
  | _   => if va_strict () then Bnone else Btop

theorem cmp_different_blocks_none :
    ∀ c, cmatch none (cmp_different_blocks c) := by
  intro c
  cases c <;> simp only [cmp_different_blocks] <;> (try split) <;> constructor

theorem cmp_different_blocks_sound :
    ∀ c, cmatch (Val.cmp_different_blocks c) (cmp_different_blocks c) := by
  intro c
  cases c <;> simp only [cmp_different_blocks, Val.cmp_different_blocks] <;> (try split) <;>
    constructor

def pcmp (c : comparison) (p1 p2 : aptr) : abool :=
  match p1, p2 with
  | Pbot, _ | _, Pbot => Bnone
  | Gl id1 ofs1, Gl id2 ofs2 => if id1 = id2 then Maybe (Ptrofs.cmpu c ofs1 ofs2) else Btop
  | Stk ofs1, Stk ofs2 => Maybe (Ptrofs.cmpu c ofs1 ofs2)
  | Gl _ _, Stk _ | Glo _, Stk _ | Glob, Stk _ | Nonstack, Stk _
  | Gl _ _, Stack | Glo _, Stack | Glob, Stack | Nonstack, Stack => cmp_different_blocks c
  | Stk _, Gl _ _ | Stk _, Glo _ | Stk _, Glob | Stk _, Nonstack
  | Stack, Gl _ _ | Stack, Glo _ | Stack, Glob | Stack, Nonstack => cmp_different_blocks c
  | _, _ => Btop

theorem pcmp_sound :
    ∀ valid c b1 ofs1 p1 b2 ofs2 p2,
    pmatch bc b1 ofs1 p1 → pmatch bc b2 ofs2 p2 →
    cmatch (Val.cmpu_bool valid c (Vptr b1 ofs1) (Vptr b2 ofs2)) (pcmp c p1 p2) := by
  intro valid c b1 ofs1 p1 b2 ofs2 p2 _ _
  -- x86-64: `Archi.ptr64 = true`, so `Val.cmpu_bool` on two pointers is `None`.
  have h : Val.cmpu_bool valid c (Vptr b1 ofs1) (Vptr b2 ofs2) = none := by
    simp [Val.cmpu_bool, Archi.ptr64]
  rw [h]
  cases p1 <;> cases p2 <;> dsimp only [pcmp] <;> (try split) <;>
    first | constructor | apply cmp_different_blocks_none

theorem pcmp_sound_64 :
    ∀ valid c b1 ofs1 p1 b2 ofs2 p2,
    pmatch bc b1 ofs1 p1 → pmatch bc b2 ofs2 p2 →
    cmatch (Val.cmplu_bool valid c (Vptr b1 ofs1) (Vptr b2 ofs2)) (pcmp c p1 p2) := by
  intro valid c b1 ofs1 p1 b2 ofs2 p2 H H0
  have DIFF : b1 ≠ b2 →
      cmatch (Val.cmplu_bool valid c (Vptr b1 ofs1) (Vptr b2 ofs2))
             (cmp_different_blocks c) := by
    intro hne
    simp only [Val.cmplu_bool, Archi.ptr64, if_neg hne, Bool.not_true, Bool.false_eq_true,
      if_false]
    split
    · apply cmp_different_blocks_sound
    · apply cmp_different_blocks_none
  have SAME : b1 = b2 →
      cmatch (Val.cmplu_bool valid c (Vptr b1 ofs1) (Vptr b2 ofs2))
             (Maybe (Ptrofs.cmpu c ofs1 ofs2)) := by
    intro heq; subst heq
    simp only [Val.cmplu_bool, Archi.ptr64, Bool.not_true, Bool.false_eq_true, if_false,
      if_true]
    split <;> constructor
  cases H <;> cases H0 <;> dsimp only [pcmp]
  all_goals first
    | exact cmatch_top
    | (apply DIFF; intro e; subst e; simp_all)
    | skip
  · rename_i id1 h1 id2 h2
    split
    · subst_vars; exact SAME (bc.bc_glob _ _ _ h1 h2)
    · exact cmatch_top
  · exact SAME (bc.bc_stack _ _ ‹_› ‹_›)

theorem pcmp_none :
    ∀ c p1 p2, cmatch none (pcmp c p1 p2) := by
  intro c p1 p2
  cases p1 <;> cases p2 <;> dsimp only [pcmp] <;> (try split) <;>
    first | constructor | apply cmp_different_blocks_none

/-! # Abstracting values -/

inductive aval : Type where
  /-- bottom (empty set of values) -/
  | Vbot
  /-- exactly `Vint n` -/
  | I (n : int)
  /-- `Vint n` or `Vundef` -/
  | IU (n : int)
  /-- a `n`-bit unsigned integer, or `Vundef` -/
  | Uns (p : aptr) (n : Int)
  /-- a `n`-bit signed integer, or `Vundef` -/
  | Sgn (p : aptr) (n : Int)
  /-- exactly `Vlong n` -/
  | L (n : int64)
  /-- exactly `Vfloat f` -/
  | F (f : float)
  /-- exactly `Vsingle f` -/
  | FS (f : float32)
  /-- any number, or `Vundef` -/
  | Num (p : aptr)
  /-- a pointer from the set `p`, or `Vundef` -/
  | Ptr (p : aptr)
  /-- a pointer from the set `p`, or a number, or `Vundef` -/
  | Ifptr (p : aptr)
  deriving DecidableEq, Inhabited

export aval (Vbot I IU Uns Sgn L F FS Num Ptr Ifptr)

/-! The "top" of the value domain is defined as any pointer, or any
    number, or `Vundef`. -/

def Vtop := Ifptr Ptop

/-! The `p` parameter (an abstract pointer) to `Uns`, `Sgn` and `Num` helps keeping
  track of pointers that leak through arithmetic operations such as shifts.
  See the section "Tracking leakage of pointers" below. -/

abbrev eq_aval : ∀ (v1 v2 : aval), Decidable (v1 = v2) := inferInstance

def is_uns (n : Int) (i : int) : Prop :=
  ∀ m, 0 ≤ m ∧ m < Int.zwordsize → m ≥ n → Int.testbit i m = false
def is_sgn (n : Int) (i : int) : Prop :=
  ∀ m, 0 ≤ m ∧ m < Int.zwordsize → m ≥ n - 1 → Int.testbit i m = Int.testbit i (Int.zwordsize - 1)

inductive vmatch : val → aval → Prop where
  | vmatch_i {i} : vmatch (Vint i) (I i)
  | vmatch_iu {i} : vmatch (Vint i) (IU i)
  | vmatch_iu_undef {i} : vmatch Vundef (IU i)
  | vmatch_Uns {p i n} : 0 ≤ n → is_uns n i → vmatch (Vint i) (Uns p n)
  | vmatch_Uns_undef {p n} : vmatch Vundef (Uns p n)
  | vmatch_Sgn {p i n} : 0 < n → is_sgn n i → vmatch (Vint i) (Sgn p n)
  | vmatch_Sgn_undef {p n} : vmatch Vundef (Sgn p n)
  | vmatch_l {i} : vmatch (Vlong i) (L i)
  | vmatch_f {f} : vmatch (Vfloat f) (F f)
  | vmatch_s {f} : vmatch (Vsingle f) (FS f)
  | vmatch_num_undef {p} : vmatch Vundef (Num p)
  | vmatch_num_i {i p} : vmatch (Vint i) (Num p)
  | vmatch_num_l {i p} : vmatch (Vlong i) (Num p)
  | vmatch_num_f {f p} : vmatch (Vfloat f) (Num p)
  | vmatch_num_s {f p} : vmatch (Vsingle f) (Num p)
  | vmatch_ptr {b ofs p} : pmatch bc b ofs p → vmatch (Vptr b ofs) (Ptr p)
  | vmatch_ptr_undef {p} : vmatch Vundef (Ptr p)
  | vmatch_ifptr_undef {p} : vmatch Vundef (Ifptr p)
  | vmatch_ifptr_i {i p} : vmatch (Vint i) (Ifptr p)
  | vmatch_ifptr_l {i p} : vmatch (Vlong i) (Ifptr p)
  | vmatch_ifptr_f {f p} : vmatch (Vfloat f) (Ifptr p)
  | vmatch_ifptr_s {f p} : vmatch (Vsingle f) (Ifptr p)
  | vmatch_ifptr_p {b ofs p} : pmatch bc b ofs p → vmatch (Vptr b ofs) (Ifptr p)

export vmatch (vmatch_i vmatch_iu vmatch_iu_undef vmatch_Uns vmatch_Uns_undef vmatch_Sgn
  vmatch_Sgn_undef vmatch_l vmatch_f vmatch_s vmatch_num_undef vmatch_num_i vmatch_num_l
  vmatch_num_f vmatch_num_s vmatch_ptr vmatch_ptr_undef vmatch_ifptr_undef vmatch_ifptr_i
  vmatch_ifptr_l vmatch_ifptr_f vmatch_ifptr_s vmatch_ifptr_p)

-- Rocq: Hint Extern 1 (vmatch _ _) => constructor : va.

theorem vmatch_num :
    ∀ v p,
    (match v with | Vptr _ _ => False | _ => True) →
    vmatch bc v (Num p) := by
  intro v p H
  cases v <;> first | constructor | exact absurd H id

theorem vmatch_ifptr :
    ∀ v p,
    (∀ b ofs, v = Vptr b ofs → pmatch bc b ofs p) →
    vmatch bc v (Ifptr p) := by
  intro v p H
  cases v <;> first | exact vmatch_ifptr_p (H _ _ rfl) | constructor

theorem vmatch_top : ∀ v x, vmatch bc v x → vmatch bc v Vtop := by
  intro v x H
  apply vmatch_ifptr; intro b ofs e; subst e
  cases H <;> exact pmatch_top' bc _ _ _ ‹_›

/-! Some properties of `is_uns` and `is_sgn`. -/

-- Lean: `Int.zwordsize` is the literal `32` (omega does not unfold the abbreviation).
private theorem zws : Int.zwordsize = 32 := rfl

theorem is_uns_mon : ∀ n1 n2 i, is_uns n1 i → n1 ≤ n2 → is_uns n2 i := by
  intro n1 n2 i H H0 m hm hm'; exact H m hm (by omega)

theorem is_sgn_mon : ∀ n1 n2 i, is_sgn n1 i → n1 ≤ n2 → is_sgn n2 i := by
  intro n1 n2 i H H0 m hm hm'; exact H m hm (by omega)

theorem is_uns_sgn : ∀ n1 n2 i, is_uns n1 i → n1 < n2 → is_sgn n2 i := by
  intro n1 n2 i H H0 m hm hm'
  rw [H m hm (by omega), H _ (by rw [zws] at *; omega) (by rw [zws] at *; omega)]

abbrev usize := Int.size

def ssize (i : int) := Int.size (if Int.lt i Int.zero then Int.not i else i) + 1

theorem usize_pos : ∀ n, 0 ≤ usize n := by
  intro n; exact (Int.size_range n).1

theorem ssize_pos : ∀ n, 0 < ssize n := by
  intro n; unfold ssize
  have := (Int.size_range (if Int.lt n Int.zero then Int.not n else n)).1; omega

theorem is_uns_usize :
    ∀ i, is_uns (usize i) i := by
  intro i m _ hm
  exact Int.bits_size_2 i m (by omega)

theorem is_sgn_ssize :
    ∀ i, is_sgn (ssize i) i := by
  intro i m hm hm'
  unfold ssize at hm'
  have hw : 0 ≤ Int.zwordsize - 1 ∧ Int.zwordsize - 1 < Int.zwordsize := by rw [zws]; omega
  by_cases LT : Int.lt i Int.zero = true
  · rw [if_pos LT] at hm'
    have RANGE := Int.size_range (Int.not i)
    rw [← Bool.not_not (Int.testbit i m), ← Bool.not_not (Int.testbit i (Int.zwordsize - 1))]
    congr 1
    rw [← Int.bits_not _ _ hm, ← Int.bits_not _ _ hw,
      Int.bits_size_2 _ _ (by omega), Int.bits_size_2 _ _ (by rw [zws] at *; omega)]
  · rw [if_neg LT] at hm'
    have RANGE := Int.size_range i
    rw [Int.bits_size_2 _ _ (by omega), Int.bits_size_2 _ _ (by rw [zws] at *; omega)]

theorem is_uns_zero_ext :
    ∀ n i, is_uns n i ↔ Int.zero_ext n i = i := by
  intro n i
  constructor
  · intro H
    apply Int.same_bits_eq; intro i0 hi0
    rw [Int.bits_zero_ext _ _ _ hi0.1]
    split
    · rfl
    · exact (H i0 hi0 (by omega)).symm
  · intro H
    rw [← H]; intro m hm hm'
    rw [Int.bits_zero_ext _ _ _ hm.1, if_neg (by omega)]

theorem is_sgn_sign_ext :
    ∀ n i, 0 < n → (is_sgn n i ↔ Int.sign_ext n i = i) := by
  intro n i H
  constructor
  · intro H0
    apply Int.same_bits_eq; intro i0 hi0
    rw [Int.bits_sign_ext _ _ _ hi0]
    split
    · rfl
    · have hw : 0 ≤ Int.zwordsize - 1 ∧ Int.zwordsize - 1 < Int.zwordsize := by rw [zws]; omega
      by_cases hn : n - 1 < Int.zwordsize
      · rw [H0 (n - 1) ⟨by omega, hn⟩ (by omega), H0 i0 hi0 (by omega)]
      · omega
  · intro H0
    rw [← H0]; intro m hm hm'
    have hw : 0 ≤ Int.zwordsize - 1 ∧ Int.zwordsize - 1 < Int.zwordsize := by rw [zws]; omega
    rw [Int.bits_sign_ext _ _ _ hm, Int.bits_sign_ext _ _ _ hw]
    congr 1
    split <;> split <;> omega

theorem is_zero_ext_uns :
    ∀ i n m,
    is_uns m i ∨ n ≤ m → is_uns m (Int.zero_ext n i) := by
  intro i n m H m0 hm0 hm0'
  rw [Int.bits_zero_ext _ _ _ hm0.1]
  split
  · rcases H with H | H
    · exact H m0 hm0 hm0'
    · omega
  · rfl

theorem is_zero_ext_sgn :
    ∀ i n m,
    n < m →
    is_sgn m (Int.zero_ext n i) := by
  intro i n m H m0 hm0 hm0'
  rw [Int.bits_zero_ext _ _ _ hm0.1, Int.bits_zero_ext _ _ _ (by rw [zws]; omega),
    if_neg (by omega), if_neg (by rw [zws] at *; omega)]

theorem is_sign_ext_uns :
    ∀ i n m,
    0 ≤ m ∧ m < n →
    is_uns m i →
    is_uns m (Int.sign_ext n i) := by
  intro i n m H H0 m0 hm0 hm0'
  rw [Int.bits_sign_ext _ _ _ hm0]
  apply H0
  · split <;> constructor <;> (try omega) <;> rw [zws] at * <;> omega
  · split <;> omega

theorem is_sign_ext_sgn :
    ∀ i n m,
    0 < n → 0 < m →
    is_sgn m i ∨ n ≤ m → is_sgn m (Int.sign_ext n i) := by
  intro i n m H H0 H1
  apply (is_sgn_sign_ext _ _ H0).2
  by_cases hmn : m < n
  · rcases H1 with H1 | H1
    · have e := (is_sgn_sign_ext _ _ H0).1 H1
      rw [← e, Int.sign_ext_widen i m n ⟨H0, by omega⟩, Int.sign_ext_idem _ _ H0]
    · omega
  · exact Int.sign_ext_widen i n m ⟨H, by omega⟩

theorem is_uns_wordsize : ∀ i, is_uns Int.zwordsize i := by
  intro i m hm hm'; omega

theorem is_sgn_wordsize : ∀ i, is_sgn Int.zwordsize i := by
  intro i m hm hm'; congr 1; omega

-- Rocq: Hint Resolve is_uns_mon is_sgn_mon is_uns_sgn is_uns_usize is_sgn_ssize
--              is_uns_wordsize is_sgn_wordsize usize_pos ssize_pos : va.

theorem is_uns_0 :
    ∀ n, is_uns 0 n → n = Int.zero := by
  intro n H
  apply Int.same_bits_eq; intro i hi
  rw [Int.bits_zero]; exact H i hi (by omega)

theorem is_uns_1 :
    ∀ n, is_uns 1 n → n = Int.zero ∨ n = Int.one := by
  intro n H
  cases B0 : Int.testbit n 0
  · left; apply Int.same_bits_eq; intro i hi
    rw [Int.bits_zero]
    by_cases h : i = 0
    · subst h; exact B0
    · exact H i hi (by omega)
  · right; apply Int.same_bits_eq; intro i hi
    rw [Int.bits_one]
    by_cases h : i = 0
    · subst h; simpa using B0
    · rw [H i hi (by omega)]; simp [h]

theorem is_uns_range : ∀ z n,
    0 ≤ n → 0 ≤ z ∧ z < two_p n → is_uns n (Int.repr z) := by
  intro z n H H0 m hm hm'
  rw [Int.testbit_repr _ _ hm]
  exact Zbits_unsigned_range n z H H0 m hm'

-- Lean: `two_p_gt_ZERO` of Rocq's standard library (ZArith).
private theorem two_p_gt_ZERO (n : Int) (h : 0 ≤ n) : two_p n > 0 := by
  unfold two_p; rw [if_neg (by omega)]
  exact _root_.Int.pow_pos (by decide)

theorem range_is_uns : ∀ i n,
    0 ≤ n → is_uns n i → 0 ≤ Int.unsigned i ∧ Int.unsigned i < two_p n := by
  intro i n H H0
  by_cases hn : n < Int.zwordsize
  · rw [is_uns_zero_ext] at H0
    rw [← H0, Int.zero_ext_mod _ _ ⟨H, hn⟩]
    have := two_p_gt_ZERO n H
    exact ⟨Int.fmod_nonneg_of_pos _ this, Int.fmod_lt_of_pos _ this⟩
  · have : Int.modulus ≤ two_p n := by
      rw [Int.modulus_power]; apply two_p_monotone; rw [zws] at *; omega
    have := Int.unsigned_range i; omega

theorem is_sgn_range : ∀ z n,
    0 < n → -(two_p (n - 1)) ≤ z ∧ z < two_p (n - 1) → is_sgn n (Int.repr z) := by
  intro z n H H0 m hm hm'
  have hw : 0 ≤ Int.zwordsize - 1 ∧ Int.zwordsize - 1 < Int.zwordsize := by rw [zws]; omega
  rw [Int.testbit_repr _ _ hm, Int.testbit_repr _ _ hw]
  exact Zbits_signed_range (n - 1) z (by omega) H0 _ _ hm' (by rw [zws] at *; omega)

theorem range_is_sgn : ∀ i n,
    0 < n → is_sgn n i → -(two_p (n - 1)) ≤ Int.signed i ∧ Int.signed i < two_p (n - 1) := by
  intro i n H H0
  by_cases hn : n < Int.zwordsize
  · rw [is_sgn_sign_ext _ _ H] at H0
    rw [← H0]; exact Int.sign_ext_range _ _ ⟨H, hn⟩
  · have : Int.half_modulus ≤ two_p (n - 1) := by
      rw [Int.half_modulus_power]; apply two_p_monotone; rw [zws] at *; omega
    have := Int.signed_range i
    simp only [Int.min_signed, Int.max_signed, Wrd.min_signed, Wrd.max_signed] at this
    simp only [Int.half_modulus] at *
    omega

def urange (a : aval) : Int :=
  match a with
  | I n | IU n => usize n
  | Uns _p n => n
  | _ => Int.zwordsize

def srange (a : aval) : Int :=
  match a with
  | I n | IU n => ssize n
  | Uns _p n => n + 1
  | Sgn _p n => n
  | _ => Int.zwordsize

theorem urange_sound : ∀ i a,
    vmatch bc (Vint i) a → 0 ≤ urange a ∧ is_uns (urange a) i := by
  intro i a H
  cases H with
  | vmatch_i | vmatch_iu => exact ⟨usize_pos _, is_uns_usize _⟩
  | vmatch_Uns h1 h2 => exact ⟨h1, h2⟩
  | _ => exact ⟨by simp [urange, zws], is_uns_wordsize _⟩

theorem srange_sound : ∀ i a,
    vmatch bc (Vint i) a → 0 < srange a ∧ is_sgn (srange a) i := by
  intro i a H
  cases H with
  | vmatch_i | vmatch_iu => exact ⟨ssize_pos _, is_sgn_ssize _⟩
  | vmatch_Uns h1 h2 => exact ⟨show 0 < _ + 1 by omega, is_uns_sgn _ _ _ h2 (show _ < _ + 1 by omega)⟩
  | vmatch_Sgn h1 h2 => exact ⟨h1, h2⟩
  | _ => exact ⟨by simp [srange, zws], is_sgn_wordsize _⟩

/-! Tracking leakage of pointers through arithmetic operations.

In the CompCert semantics, arithmetic operations (e.g. "xor") applied
to pointer values are undefined or produce the `Vundef` result.
If we later use the result as the address of a memory access,
the memory access will fail.  Hence, in strict mode, the alias
analysis can ignore these pointers that were transformed by arithmetic
operations.

In real code, arithmetic over pointers occurs, and can produce valid
pointers.  For example, a bitwise "and" can be used to realign a pointer.
Hence, in conservative mode, the alias analysis must track these
pointers that were transformed by arithmetic operations.

This is the purpose of the "provenance" argument `p` to the abstract values
`Num p`, `Uns p n`, and `Sgn p n`.  `p` is an abstract pointer that
over-approximates all the pointer values that may have been used
as integers to produce this numerical value.  If a memory access
is performed at an address that matches `Num p`, `Uns p n`, or `Sgn p n`,
the value analysis considers that the abstract pointer `p` is accessed.
Likewise, if one of these abstract values is joined with a pointer
abstract value `Ptr q` or `Ifptr q`, the pointer abstract value
`Ifptr (plub p q)` is produced.

To define the provenance `p` of the result of an arithmetic operation,
we follow the same policy as GCC: "undefined" arithmetic operations
involving pointer arguments can produce a pointer, but not any
pointer, just a pointer to the same block but possibly with a
different offset.  Hence, if the operation has a pointer to abstract
region `p` as argument, the result value can be a pointer to abstract
region `poffset p`.

We encapsulate this reasoning in the following `ntop1` and `ntop2` functions
("numerical top"). -/

def provenance (x : aval) : aptr :=
  match x with
  | Ptr p | Ifptr p => poffset p
  | Uns p _ | Sgn p _ | Num p => p
  | _ => Pbot

def ntop : aval := Num Pbot

def ntop1 (x : aval) : aval := Num (provenance x)

def ntop2 (x y : aval) : aval := Num (plub (provenance x) (provenance y))

/-! Embedded C code often uses integer literals as absolute addresses
for loads and stores, e.g. ` int * device = (int * ) 0x1000; *device = 12; `.
In conservative mode, we analyze these loads and stores as potentially
accessing any memory location except stack blocks, i.e. as a `Nonstack`
access.

The following functions determine the provenance to use for integer
literals when they are used in a pointer context.  The null pointer
(literal 0) is treated specially: even in conservative mode, accesses
to address 0 are considered illegal. -/

def int_provenance (i : int) : aptr :=
  if va_strict () || Int.eq i Int.zero then Pbot else Nonstack

def long_provenance (i : int64) : aptr :=
  if va_strict () || Int64.eq i Int64.zero then Pbot else Nonstack

/-! Smart constructors for `Uns` and `Sgn`. -/

def uns (p : aptr) (n : Int) : aval :=
  if n ≤ 0 then IU Int.zero
  else if n ≤ 1 then Uns p 1
  else if n ≤ 7 then Uns p 7
  else if n ≤ 8 then Uns p 8
  else if n ≤ 15 then Uns p 15
  else if n ≤ 16 then Uns p 16
  else Num p

def sgn (p : aptr) (n : Int) : aval :=
  if n ≤ 8 then Sgn p 8 else if n ≤ 16 then Sgn p 16 else Num p

theorem vmatch_uns' :
    ∀ p i n, is_uns (max 0 n) i → vmatch bc (Vint i) (uns p n) := by
  intro p i n H
  have A : ∀ n', n' ≥ 0 → n' ≥ n → is_uns n' i := fun n' h1 h2 =>
    is_uns_mon _ _ _ H (by omega)
  unfold uns
  split
  · rw [show max 0 n = 0 by omega] at H
    rw [is_uns_0 _ H]; constructor
  iterate 5
    split
    · exact vmatch_Uns (by omega) (A _ (by omega) (by omega))
  constructor

theorem vmatch_uns :
    ∀ p i n, is_uns n i → vmatch bc (Vint i) (uns p n) := by
  intro p i n H
  exact vmatch_uns' bc p i n (is_uns_mon _ _ _ H (by omega))

theorem vmatch_uns_undef : ∀ p n, vmatch bc Vundef (uns p n) := by
  intro p n; unfold uns
  repeat' split
  all_goals constructor

theorem vmatch_sgn' :
    ∀ p i n, is_sgn (max 1 n) i → vmatch bc (Vint i) (sgn p n) := by
  intro p i n H
  have A : ∀ n', n' ≥ 1 → n' ≥ n → is_sgn n' i := fun n' h1 h2 =>
    is_sgn_mon _ _ _ H (by omega)
  unfold sgn
  split
  · exact vmatch_Sgn (by omega) (A _ (by omega) (by omega))
  split
  · exact vmatch_Sgn (by omega) (A _ (by omega) (by omega))
  · constructor

theorem vmatch_sgn :
    ∀ p i n, is_sgn n i → vmatch bc (Vint i) (sgn p n) := by
  intro p i n H
  exact vmatch_sgn' bc p i n (is_sgn_mon _ _ _ H (by omega))

theorem vmatch_sgn_undef : ∀ p n, vmatch bc Vundef (sgn p n) := by
  intro p n; unfold sgn
  split
  · constructor
  split <;> constructor

theorem vmatch_norm_bool_uns : ∀ v p, vmatch bc (Val.norm_bool v) (Uns p 1) := by
  intro v p
  rcases Val.norm_bool_cases v with A | A | A <;> rw [A]
  · constructor
  · exact vmatch_Uns (by omega) ((is_uns_zero_ext _ _).2 (by decide))
  · exact vmatch_Uns (by omega) ((is_uns_zero_ext _ _).2 (by decide))

-- Rocq: Hint Resolve vmatch_uns vmatch_uns_undef vmatch_sgn vmatch_sgn_undef vmatch_norm_bool_uns: va.

theorem vmatch_Uns_1 :
    ∀ p v, vmatch bc v (Uns p 1) → v = Vundef ∨ v = Vint Int.zero ∨ v = Vint Int.one := by
  intro p v H
  cases H with
  | vmatch_Uns_undef => exact Or.inl rfl
  | vmatch_Uns _ h =>
    rcases is_uns_1 _ h with e | e <;> subst e <;> simp

theorem vmatch_Uns_0 :
    ∀ p v, vmatch bc v (Uns p 0) → v = Vundef ∨ v = Vint Int.zero := by
  intro p v H
  cases H with
  | vmatch_Uns_undef => exact Or.inl rfl
  | vmatch_Uns _ h => rw [is_uns_0 _ h]; exact Or.inr rfl

/-! Ordering -/

inductive vge : aval → aval → Prop where
  | vge_bot {v} : vge v Vbot
  | vge_i {i} : vge (I i) (I i)
  | vge_l {i} : vge (L i) (L i)
  | vge_f {f} : vge (F f) (F f)
  | vge_s {f} : vge (FS f) (FS f)
  | vge_iu {i} : vge (IU i) (IU i)
  | vge_iu_i {i} : vge (IU i) (I i)
  | vge_uns_i {p n i} : 0 ≤ n → is_uns n i → vge (Uns p n) (I i)
  | vge_uns_iu {p n i} : 0 ≤ n → is_uns n i → vge (Uns p n) (IU i)
  | vge_uns_uns {p1 n1 p2 n2} : n1 ≥ n2 → pge p1 p2 → vge (Uns p1 n1) (Uns p2 n2)
  | vge_sgn_i {p n i} : 0 < n → is_sgn n i → vge (Sgn p n) (I i)
  | vge_sgn_iu {p n i} : 0 < n → is_sgn n i → vge (Sgn p n) (IU i)
  | vge_sgn_sgn {p1 n1 p2 n2} : n1 ≥ n2 → pge p1 p2 → vge (Sgn p1 n1) (Sgn p2 n2)
  | vge_sgn_uns {p1 n1 p2 n2} : n1 > n2 → pge p1 p2 → vge (Sgn p1 n1) (Uns p2 n2)
  | vge_num_i {p i} : vge (Num p) (I i)
  | vge_num_l {p i} : vge (Num p) (L i)
  | vge_num_f {p f} : vge (Num p) (F f)
  | vge_num_s {p f} : vge (Num p) (FS f)
  | vge_num_iu {p i} : vge (Num p) (IU i)
  | vge_num_uns {p q n} : pge p q → vge (Num p) (Uns q n)
  | vge_num_sgn {p q n} : pge p q → vge (Num p) (Sgn q n)
  | vge_num_num {p q} : pge p q → vge (Num p) (Num q)
  | vge_p_p {p q} : pge p q → vge (Ptr p) (Ptr q)
  | vge_ip_p {p q} : pge p q → vge (Ifptr p) (Ptr q)
  | vge_ip_ip {p q} : pge p q → vge (Ifptr p) (Ifptr q)
  | vge_ip_i {p i} : vge (Ifptr p) (I i)
  | vge_ip_l {p i} : vge (Ifptr p) (L i)
  | vge_ip_f {p f} : vge (Ifptr p) (F f)
  | vge_ip_s {p f} : vge (Ifptr p) (FS f)
  | vge_ip_iu {p i} : vge (Ifptr p) (IU i)
  | vge_ip_uns {p q n} : pge p q → vge (Ifptr p) (Uns q n)
  | vge_ip_sgn {p q n} : pge p q → vge (Ifptr p) (Sgn q n)
  | vge_ip_num {p q} : pge p q → vge (Ifptr p) (Num q)

export vge (vge_bot vge_i vge_l vge_f vge_s vge_iu vge_iu_i vge_uns_i vge_uns_iu vge_uns_uns
  vge_sgn_i vge_sgn_iu vge_sgn_sgn vge_sgn_uns vge_num_i vge_num_l vge_num_f vge_num_s vge_num_iu
  vge_num_uns vge_num_sgn vge_num_num vge_p_p vge_ip_p vge_ip_ip vge_ip_i vge_ip_l vge_ip_f
  vge_ip_s vge_ip_iu vge_ip_uns vge_ip_sgn vge_ip_num)

-- Rocq: Hint Constructors vge : va.

theorem vge_top : ∀ x, vge Vtop x := by
  intro x; unfold Vtop
  cases x <;> constructor <;> exact pge_top

theorem vge_refl : ∀ x, vge x x := by
  intro x
  cases x <;> constructor <;> first | omega | exact pge_refl

-- Rocq: Hint Resolve vge_top vge_refl : va.

theorem vge_trans : ∀ x y z, vge x y → vge y z → vge x z := by
  intro x y z XY YZ
  cases YZ <;> cases XY <;>
    first
    | assumption
    | (constructor <;> first
        | assumption
        | omega
        | exact pge_trans _ _ ‹_› _ ‹_›
        | exact is_uns_mon _ _ _ ‹_› (by omega)
        | exact is_sgn_mon _ _ _ ‹_› (by omega)
        | exact is_uns_sgn _ _ _ ‹_› (by omega))

theorem vmatch_ge :
    ∀ v x y, vge x y → vmatch bc v y → vmatch bc v x := by
  intro v x y H V
  cases H <;> cases V <;>
    first
    | assumption
    | (constructor <;> first
        | assumption
        | omega
        | exact pmatch_ge bc _ _ _ _ ‹_› ‹_›
        | exact is_uns_mon _ _ _ ‹_› (by omega)
        | exact is_sgn_mon _ _ _ ‹_› (by omega)
        | exact is_uns_sgn _ _ _ ‹_› (by omega))

/-! A variant of the `uns` smart constructor that does not produce
    `IU Int.zero`, for use in `vlub` below. -/

def uns1 (p : aptr) (n : Int) : aval :=
  if n ≤ 1 then Uns p 1
  else if n ≤ 7 then Uns p 7
  else if n ≤ 8 then Uns p 8
  else if n ≤ 15 then Uns p 15
  else if n ≤ 16 then Uns p 16
  else Num p

/-! Least upper bound -/

def vlub_int (cstr : int → aval) (i1 i2 : int) : aval :=
  if Int.eq i1 i2 then cstr i1 else
  if Int.lt i1 Int.zero || Int.lt i2 Int.zero
  then sgn Pbot (max (ssize i1) (ssize i2))
  else uns1 Pbot (max (usize i1) (usize i2))

def vlub (v w : aval) : aval :=
  match v, w with
  | Vbot, _ => w
  | _, Vbot => v
  | I i1, I i2 => vlub_int I i1 i2
  | I i1, IU i2 | IU i1, I i2 | IU i1, IU i2 => vlub_int IU i1 i2
  | I i, Uns p n | IU i, Uns p n | Uns p n, I i | Uns p n, IU i =>
      if Int.lt i Int.zero
      then sgn p (max (ssize i) (n + 1))
      else uns1 p (max (usize i) n)
  | I i, Sgn p n | IU i, Sgn p n | Sgn p n, I i | Sgn p n, IU i =>
      sgn p (max (ssize i) n)
  | I _, Num p | IU _, Num p | Num p, I _ | Num p, IU _ => Num p
  | I i, Ptr p | I i, Ifptr p | IU i, Ptr p | IU i, Ifptr p
  | Ptr p, I i | Ifptr p, I i | Ptr p, IU i | Ifptr p, IU i => Ifptr (plub p (int_provenance i))
  | I _, L _ | I _, F _ | I _, FS _ | IU _, L _ | IU _, F _ | IU _, FS _
  | L _, I _ | F _, I _ | FS _, I _ | L _, IU _ | F _, IU _ | FS _, IU _ => ntop
  | Uns p1 n1, Uns p2 n2 => Uns (plub p1 p2) (max n1 n2)
  | Uns p1 n1, Sgn p2 n2 => sgn (plub p1 p2) (max (n1 + 1) n2)
  | Sgn p1 n1, Uns p2 n2 => sgn (plub p1 p2) (max n1 (n2 + 1))
  | Sgn p1 n1, Sgn p2 n2 => sgn (plub p1 p2) (max n1 n2)
  | Uns p1 _, Num p2 | Sgn p1 _, Num p2 | Num p1, Uns p2 _ | Num p1, Sgn p2 _ => Num (plub p1 p2)
  | Uns p1 _, Ptr p2 | Uns p1 _, Ifptr p2 | Sgn p1 _, Ptr p2 | Sgn p1 _, Ifptr p2
  | Ptr p1, Uns p2 _ | Ptr p1, Sgn p2 _ | Ifptr p1, Uns p2 _ | Ifptr p1, Sgn p2 _ =>
      Ifptr (plub p1 p2)
  | Uns p _, L _ | Uns p _, F _ | Uns p _, FS _ | Sgn p _, L _ | Sgn p _, F _ | Sgn p _, FS _
  | L _, Uns p _ | L _, Sgn p _ | F _, Uns p _ | F _, Sgn p _ | FS _, Uns p _
  | FS _, Sgn p _ => Num p
  | L i1, L i2 => if Int64.eq i1 i2 then v else ntop
  | L _i, Num p | Num p, L _i => Num p
  | L i, Ptr p | L i, Ifptr p | Ptr p, L i | Ifptr p, L i => Ifptr (plub p (long_provenance i))
  | L _, F _ | L _, FS _ | F _, L _ | FS _, L _ => ntop
  | F f1, F f2 => if f1 = f2 then v else ntop
  | F _, Num p | Num p, F _ => Num p
  | F _, Ptr p | F _, Ifptr p | Ptr p, F _ | Ifptr p, F _ => Ifptr p
  | F _, FS _ | FS _, F _ => ntop
  | FS f1, FS f2 => if f1 = f2 then v else ntop
  | FS _, Num p | Num p, FS _ => Num p
  | FS _, Ptr p | FS _, Ifptr p | Ptr p, FS _ | Ifptr p, FS _ => Ifptr p
  | Num p1, Num p2 => Num (plub p1 p2)
  | Num p1, Ptr p2 | Num p1, Ifptr p2 | Ifptr p1, Num p2 | Ptr p1, Num p2 => Ifptr (plub p1 p2)
  | Ptr p1, Ptr p2 => Ptr (plub p1 p2)
  | Ptr p1, Ifptr p2 | Ifptr p1, Ptr p2 | Ifptr p1, Ifptr p2 => Ifptr (plub p1 p2)

theorem vlub_comm :
    ∀ v w, vlub v w = vlub w v := by
  have INT : ∀ cstr i j, vlub_int cstr i j = vlub_int cstr j i := by
    intro cstr i j
    by_cases h : i = j
    · subst h; rfl
    · have h1 : Int.eq i j = false := Int.eq_false _ _ h
      have h2 : Int.eq j i = false := Int.eq_false _ _ (Ne.symm h)
      simp only [vlub_int, h1, h2, Bool.false_eq_true, if_false, Bool.or_comm (Int.lt i Int.zero),
        _root_.Int.max_comm (ssize i), _root_.Int.max_comm (usize i)]
  intro v w
  cases v <;> cases w <;> dsimp only [vlub] <;> (try simp only [INT, plub_comm, _root_.Int.max_comm])
  all_goals
    rename_i a b
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h, Int64.eq, Wrd.eq]

theorem vge_uns_uns' : ∀ p n, vge (uns1 p n) (Uns p n) := by
  intro p n; unfold uns1
  iterate 5
    split
    · exact vge_uns_uns (by omega) pge_refl
  exact vge_num_uns pge_refl

theorem vge_uns_i' : ∀ p n i, 0 ≤ n → is_uns n i → vge (uns1 p n) (I i) := by
  intro p n i H H0
  exact vge_trans _ (Uns p n) _ (vge_uns_uns' p n) (vge_uns_i H H0)

theorem vge_uns_iu' : ∀ p n i, 0 ≤ n → is_uns n i → vge (uns1 p n) (IU i) := by
  intro p n i H H0
  exact vge_trans _ (Uns p n) _ (vge_uns_uns' p n) (vge_uns_iu H H0)

theorem vge_sgn_sgn' : ∀ p n, vge (sgn p n) (Sgn p n) := by
  intro p n; unfold sgn
  split
  · exact vge_sgn_sgn (by omega) pge_refl
  split
  · exact vge_sgn_sgn (by omega) pge_refl
  · exact vge_num_sgn pge_refl

theorem vge_sgn_i' : ∀ p n i, 0 < n → is_sgn n i → vge (sgn p n) (I i) := by
  intro p n i H H0
  exact vge_trans _ (Sgn p n) _ (vge_sgn_sgn' p n) (vge_sgn_i H H0)

theorem vge_sgn_iu' : ∀ p n i, 0 < n → is_sgn n i → vge (sgn p n) (IU i) := by
  intro p n i H H0
  exact vge_trans _ (Sgn p n) _ (vge_sgn_sgn' p n) (vge_sgn_iu H H0)

-- Rocq: Hint Resolve vge_uns_uns' vge_uns_i' vge_uns_iu' vge_sgn_sgn' vge_sgn_i' vge_sgn_iu': va.

theorem vge_lub_l :
    ∀ x y, vge (vlub x y) x := by
  -- Lean: the four bounds of the integer cases.
  have SI : ∀ p i m, ssize i ≤ m → vge (sgn p m) (I i) := fun p i m h =>
    vge_sgn_i' p m i (by have := ssize_pos i; omega) (is_sgn_mon _ _ _ (is_sgn_ssize i) h)
  have SIU : ∀ p i m, ssize i ≤ m → vge (sgn p m) (IU i) := fun p i m h =>
    vge_sgn_iu' p m i (by have := ssize_pos i; omega) (is_sgn_mon _ _ _ (is_sgn_ssize i) h)
  have UI : ∀ p i m, usize i ≤ m → vge (uns1 p m) (I i) := fun p i m h =>
    vge_uns_i' p m i (by have := usize_pos i; omega) (is_uns_mon _ _ _ (is_uns_usize i) h)
  have UIU : ∀ p i m, usize i ≤ m → vge (uns1 p m) (IU i) := fun p i m h =>
    vge_uns_iu' p m i (by have := usize_pos i; omega) (is_uns_mon _ _ _ (is_uns_usize i) h)
  have SS : ∀ p q m n, n ≤ m → pge p q → vge (sgn p m) (Sgn q n) := fun p q m n h hp =>
    vge_trans _ _ _ (vge_sgn_sgn' p m) (vge_sgn_sgn (by omega) hp)
  have SU : ∀ p q m n, n < m → pge p q → vge (sgn p m) (Uns q n) := fun p q m n h hp =>
    vge_trans _ _ _ (vge_sgn_sgn' p m) (vge_sgn_uns (by omega) hp)
  have UU : ∀ p q m n, n ≤ m → pge p q → vge (uns1 p m) (Uns q n) := fun p q m n h hp =>
    vge_trans _ _ _ (vge_uns_uns' p m) (vge_uns_uns (by omega) hp)
  have INT : ∀ i j, vge (vlub_int I i j) (I i) := by
    intro i j; unfold vlub_int
    split
    · exact vge_i
    split
    · exact SI _ _ _ (_root_.Int.le_max_left _ _)
    · exact UI _ _ _ (_root_.Int.le_max_left _ _)
  have INTU : ∀ i j, vge (vlub_int IU i j) (IU i) := by
    intro i j; unfold vlub_int
    split
    · exact vge_iu
    split
    · exact SIU _ _ _ (_root_.Int.le_max_left _ _)
    · exact UIU _ _ _ (_root_.Int.le_max_left _ _)
  have ML := _root_.Int.le_max_left
  have MR := _root_.Int.le_max_right
  have PL := pge_lub_l
  intro x y
  cases x with
  | Vbot => exact vge_bot
  | I i =>
    cases y <;> dsimp only [vlub, ntop] <;> (try split) <;>
      first
      | exact vge_i | exact INT _ _ | exact vge_trans _ _ _ (INTU _ _) vge_iu_i
      | exact SI _ _ _ (ML _ _) | exact UI _ _ _ (ML _ _) | exact vge_num_i | exact vge_ip_i
  | IU i =>
    cases y <;> dsimp only [vlub, ntop] <;> (try split) <;>
      first
      | exact vge_iu | exact INTU _ _
      | exact SIU _ _ _ (ML _ _) | exact UIU _ _ _ (ML _ _) | exact vge_num_iu | exact vge_ip_iu
  | Uns p n =>
    cases y <;> dsimp only [vlub, ntop] <;> (try split) <;>
      first
      | exact vge_uns_uns (Int.le_refl _) pge_refl
      | exact SU _ _ _ _ (by have := MR (ssize ‹_›) (n + 1); omega) pge_refl
      | exact UU _ _ _ _ (MR _ _) pge_refl
      | exact vge_uns_uns (ML _ _) (PL _ _)
      | exact SU _ _ _ _ (by have := ML (n + 1) ‹_›; omega) (PL _ _)
      | exact vge_num_uns pge_refl | exact vge_num_uns (PL _ _) | exact vge_ip_uns (PL _ _)
  | Sgn p n =>
    cases y <;> dsimp only [vlub, ntop] <;> (try split) <;>
      first
      | exact vge_sgn_sgn (Int.le_refl _) pge_refl
      | exact SS _ _ _ _ (MR _ _) pge_refl
      | exact SS _ _ _ _ (ML _ _) (PL _ _)
      | exact vge_num_sgn pge_refl | exact vge_num_sgn (PL _ _) | exact vge_ip_sgn (PL _ _)
  | L i =>
    cases y <;> dsimp only [vlub, ntop] <;> (try split) <;>
      first | exact vge_l | exact vge_num_l | exact vge_ip_l
  | F f =>
    cases y <;> dsimp only [vlub, ntop] <;> (try split) <;>
      first | exact vge_f | exact vge_num_f | exact vge_ip_f
  | FS f =>
    cases y <;> dsimp only [vlub, ntop] <;> (try split) <;>
      first | exact vge_s | exact vge_num_s | exact vge_ip_s
  | Num p =>
    cases y <;> dsimp only [vlub, ntop] <;>
      first | exact vge_num_num pge_refl | exact vge_num_num (PL _ _) | exact vge_ip_num (PL _ _)
  | Ptr p =>
    cases y <;> dsimp only [vlub, ntop] <;>
      first
      | exact vge_p_p pge_refl | exact vge_p_p (PL _ _) | exact vge_ip_p pge_refl
      | exact vge_ip_p (PL _ _)
  | Ifptr p =>
    cases y <;> dsimp only [vlub, ntop] <;>
      first | exact vge_ip_ip pge_refl | exact vge_ip_ip (PL _ _)

theorem vge_lub_r :
    ∀ x y, vge (vlub x y) y := by
  intro x y; rw [vlub_comm]; apply vge_lub_l

theorem vmatch_lub_l :
    ∀ v x y, vmatch bc v x → vmatch bc v (vlub x y) := by
  intro v x y H
  exact vmatch_ge bc _ _ _ (vge_lub_l x y) H

theorem vmatch_lub_r :
    ∀ v x y, vmatch bc v y → vmatch bc v (vlub x y) := by
  intro v x y H; rw [vlub_comm]; exact vmatch_lub_l bc v y x H

/-! In the CompCert semantics, a memory load or store succeeds only
  if the address is a pointer value.  Hence, in strict mode,
  `aptr_of_aval x` returns `Pbot` (no pointer value) if `x`
  denotes a number or `Vundef`.  However, in real code, memory
  addresses are sometimes synthesized from integers, e.g. an absolute
  address for a hardware device.  It is a reasonable assumption
  that these absolute addresses do not point within the stack block,
  however.  Therefore, in relaxed mode, `aptr_of_aval x` returns
  `Nonstack` (any pointer outside the stack) when `x` denotes a number. -/

def aptr_of_aval (v : aval) : aptr :=
  match v with
  | Ptr p | Ifptr p => p
  | Num p | Uns p _ | Sgn p _ => if va_strict () then Pbot else p
  | I i => int_provenance i
  | L i => long_provenance i
  | _ => Pbot

theorem match_aptr_of_aval :
    ∀ b ofs av,
    vmatch bc (Vptr b ofs) av → pmatch bc b ofs (aptr_of_aval av) := by
  intro b ofs av H
  cases H <;> assumption

def vplub (v : aval) (p : aptr) : aptr :=
  match v with
  | Ptr q => plub q p
  | Ifptr q => plub q p
  | _ => p

theorem vmatch_vplub_l :
    ∀ v x p, vmatch bc v x → vmatch bc v (Ifptr (vplub x p)) := by
  intro v x p H
  cases H <;> first
    | exact vmatch_ifptr_p (pmatch_lub_l bc _ _ _ _ ‹_›)
    | constructor

theorem pmatch_vplub :
    ∀ b ofs x p, pmatch bc b ofs p → pmatch bc b ofs (vplub x p) := by
  intro b ofs x p H
  cases x <;> first | exact H | exact pmatch_lub_r bc _ _ _ _ H

theorem vmatch_vplub_r :
    ∀ v x p, vmatch bc v (Ifptr p) → vmatch bc v (Ifptr (vplub x p)) := by
  intro v x p H
  apply vmatch_ifptr; intro b ofs e; subst e
  cases H with
  | vmatch_ifptr_p h => exact pmatch_vplub bc _ _ _ _ h

/-! Inclusion -/

def vpincl (v : aval) (p : aptr) : Bool :=
  match v with
  | Ptr q | Ifptr q | Num q | Uns q _ | Sgn q _ => pincl q p
  | _ => true

theorem vpincl_ge :
    ∀ x p, vpincl x p = true → vge (Ifptr p) x := by
  intro x p H
  cases x <;> dsimp only [vpincl] at H <;> constructor <;> exact pincl_ge _ _ H

theorem vpincl_sound :
    ∀ v x p, vpincl x p = true → vmatch bc v x → vmatch bc v (Ifptr p) := by
  intro v x p H H0
  exact vmatch_ge bc _ _ _ (vpincl_ge x p H) H0

def vincl (v w : aval) : Bool :=
  match v, w with
  | Vbot, _ => true
  | I i, I j => decide (i = j)
  | I i, IU j => decide (i = j)
  | IU i, IU j => decide (i = j)
  | I i, Uns _p n | IU i, Uns _p n => decide (Int.zero_ext n i = i) && decide (0 ≤ n)
  | I i, Sgn _p n | IU i, Sgn _p n => decide (Int.sign_ext n i = i) && decide (0 < n)
  | Uns p n, Uns q m => decide (n ≤ m) && pincl p q
  | Uns p n, Sgn q m => decide (n < m) && pincl p q
  | Sgn p n, Sgn q m => decide (n ≤ m) && pincl p q
  | L i, L j => decide (i = j)
  | F i, F j => decide (i = j)
  | FS i, FS j => decide (i = j)
  | I _, Num _ | IU _, Num _ | L _, Num _ | F _, Num _ | FS _, Num _
  | I _, Ifptr _ | IU _, Ifptr _ | L _, Ifptr _ | F _, Ifptr _ | FS _, Ifptr _ => true
  | Uns p _, Num q | Sgn p _, Num q | Num p, Num q => pincl p q
  | Ptr p, Ptr q => pincl p q
  | Ptr p, Ifptr q | Ifptr p, Ifptr q | Num p, Ifptr q | Uns p _, Ifptr q
  | Sgn p _, Ifptr q => pincl p q
  | _, _ => false

theorem vincl_ge : ∀ v w, vincl v w = true → vge w v := by
  intro v w H
  cases v <;> cases w <;> dsimp only [vincl] at H <;>
    (try simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at H) <;>
    first
    | exact vge_bot
    | (subst H; constructor)
    | exact vge_uns_i H.2 ((is_uns_zero_ext _ _).2 H.1)
    | exact vge_uns_iu H.2 ((is_uns_zero_ext _ _).2 H.1)
    | exact vge_sgn_i H.2 ((is_sgn_sign_ext _ _ H.2).2 H.1)
    | exact vge_sgn_iu H.2 ((is_sgn_sign_ext _ _ H.2).2 H.1)
    | (constructor <;> first | exact pincl_ge _ _ H | exact pincl_ge _ _ H.2 | omega)
    | constructor
    | cases H

theorem ge_vincl : ∀ v w, vge v w → vincl w v = true := by
  intro v w H
  cases H <;> dsimp only [vincl] <;>
    (try simp only [Bool.and_eq_true, decide_eq_true_eq, decide_true]) <;>
    first
    | rfl
    | (rename_i v; cases v <;> rfl)
    | exact ⟨(is_uns_zero_ext _ _).1 ‹_›, ‹_›⟩
    | exact ⟨(is_sgn_sign_ext _ _ ‹_›).1 ‹_›, ‹_›⟩
    | exact ⟨by omega, ge_pincl _ _ ‹_›⟩
    | exact ge_pincl _ _ ‹_›
    | trivial

/-! Loading constants -/


def genv_match (ge : genv) : Prop :=
  (∀ id b, Genv.find_symbol ge id = some b ↔ bc b = BCglob id)
  ∧ (∀ b, Plt b ge.genv_next → bc b ≠ BCinvalid ∧ bc b ≠ BCstack)


theorem symbol_address_sound :
    ∀ ge id ofs,
    genv_match bc ge →
    vmatch bc (Genv.symbol_address ge id ofs) (Ptr (Gl id ofs)) := by
  intro ge id ofs H
  unfold Genv.symbol_address
  cases F : Genv.find_symbol ge id with
  | some b => exact vmatch_ptr (pmatch_gl ((H.1 id b).1 F))
  | none => constructor

theorem vmatch_ptr_gl :
    ∀ ge v id ofs,
    genv_match bc ge →
    vmatch bc v (Ptr (Gl id ofs)) →
    Val.lessdef v (Genv.symbol_address ge id ofs) := by
  intro ge v id ofs H H0
  unfold Genv.symbol_address
  cases H0 with
  | vmatch_ptr h =>
    cases h with
    | pmatch_gl h => rw [(H.1 id _).2 h]; constructor
  | vmatch_ptr_undef => constructor

theorem vmatch_ptr_stk :
    ∀ v ofs sp,
    vmatch bc v (Ptr (Stk ofs)) →
    bc sp = BCstack →
    Val.lessdef v (Vptr sp ofs) := by
  intro v ofs sp H H0
  cases H with
  | vmatch_ptr h =>
    cases h with
    | pmatch_stk h => rw [bc.bc_stack _ _ h H0]; constructor
  | vmatch_ptr_undef => constructor

/-! Generic operations that just do constant propagation. -/

-- Lean: Rocq's `auto with va` on the `vmatch` goals of the case analyses below: the
-- constructors (tried with `exact`, which fails fast on a mismatch) and the smart constructors
-- on `Vundef`.
set_option hygiene false in
local macro "va_vmatch" : tactic => `(tactic| first
  | exact vmatch_i | exact vmatch_iu | exact vmatch_iu_undef
  | exact vmatch_l | exact vmatch_f | exact vmatch_s
  | exact vmatch_num_undef | exact vmatch_num_i | exact vmatch_num_l | exact vmatch_num_f
  | exact vmatch_num_s
  | exact vmatch_ptr_undef | exact vmatch_ifptr_undef | exact vmatch_ifptr_i | exact vmatch_ifptr_l
  | exact vmatch_ifptr_f | exact vmatch_ifptr_s
  | exact vmatch_Uns_undef | exact vmatch_Sgn_undef
  | exact vmatch_uns_undef bc _ _ | exact vmatch_sgn_undef bc _ _)

def unop_int (sem : int → int) (x : aval) :=
  match x with | I n => I (sem n) | IU n => IU (sem n) | _ => ntop1 x

theorem unop_int_sound :
    ∀ sem v x,
    vmatch bc v x →
    vmatch bc (match v with | Vint i => Vint (sem i) | _ => Vundef) (unop_int sem x) := by
  intro sem v x H
  cases H <;> dsimp only [unop_int, ntop1] <;> constructor

def binop_int (sem : int → int → int) (x y : aval) :=
  match x, y with
  | I n, I m => I (sem n m)
  | I n, IU m | IU n, I m | IU n, IU m => IU (sem n m)
  | _, _ => ntop2 x y

theorem binop_int_sound :
    ∀ sem v x w y,
    vmatch bc v x → vmatch bc w y →
    vmatch bc (match v, w with | Vint i, Vint j => Vint (sem i j) | _, _ => Vundef)
      (binop_int sem x y) := by
  intro sem v x w y H H0
  cases H <;> cases H0 <;> dsimp only [binop_int, ntop2] <;> constructor

def unop_long (sem : int64 → int64) (x : aval) :=
  match x with | L n => L (sem n) | _ => ntop1 x

theorem unop_long_sound :
    ∀ sem v x,
    vmatch bc v x →
    vmatch bc (match v with | Vlong i => Vlong (sem i) | _ => Vundef) (unop_long sem x) := by
  intro sem v x H
  cases H <;> dsimp only [unop_long, ntop1] <;> constructor

def binop_long (sem : int64 → int64 → int64) (x y : aval) :=
  match x, y with | L n, L m => L (sem n m) | _, _ => ntop2 x y

theorem binop_long_sound :
    ∀ sem v x w y,
    vmatch bc v x → vmatch bc w y →
    vmatch bc (match v, w with | Vlong i, Vlong j => Vlong (sem i j) | _, _ => Vundef)
      (binop_long sem x y) := by
  intro sem v x w y H H0
  cases H <;> cases H0 <;> dsimp only [binop_long, ntop2] <;> constructor

def unop_float (sem : float → float) (x : aval) :=
  match x with | F n => F (sem n) | _ => ntop1 x

theorem unop_float_sound :
    ∀ sem v x,
    vmatch bc v x →
    vmatch bc (match v with | Vfloat i => Vfloat (sem i) | _ => Vundef) (unop_float sem x) := by
  intro sem v x H
  cases H <;> dsimp only [unop_float, ntop1] <;> constructor

def binop_float (sem : float → float → float) (x y : aval) :=
  match x, y with | F n, F m => F (sem n m) | _, _ => ntop2 x y

theorem binop_float_sound :
    ∀ sem v x w y,
    vmatch bc v x → vmatch bc w y →
    vmatch bc (match v, w with | Vfloat i, Vfloat j => Vfloat (sem i j) | _, _ => Vundef)
      (binop_float sem x y) := by
  intro sem v x w y H H0
  cases H <;> cases H0 <;> dsimp only [binop_float, ntop2] <;> constructor

def unop_single (sem : float32 → float32) (x : aval) :=
  match x with | FS n => FS (sem n) | _ => ntop1 x

theorem unop_single_sound :
    ∀ sem v x,
    vmatch bc v x →
    vmatch bc (match v with | Vsingle i => Vsingle (sem i) | _ => Vundef) (unop_single sem x) := by
  intro sem v x H
  cases H <;> dsimp only [unop_single, ntop1] <;> constructor

def binop_single (sem : float32 → float32 → float32) (x y : aval) :=
  match x, y with | FS n, FS m => FS (sem n m) | _, _ => ntop2 x y

theorem binop_single_sound :
    ∀ sem v x w y,
    vmatch bc v x → vmatch bc w y →
    vmatch bc (match v, w with | Vsingle i, Vsingle j => Vsingle (sem i j) | _, _ => Vundef)
      (binop_single sem x y) := by
  intro sem v x w y H H0
  cases H <;> cases H0 <;> dsimp only [binop_single, ntop2] <;> constructor

/-! Logical operations -/

def shl (v w : aval) :=
  match w with
  | I amount =>
      if Int.ltu amount Int.iwordsize then
        match v with
        | I i => I (Int.shl i amount)
        | IU i => IU (Int.shl i amount)
        | Uns p n => uns p (n + Int.unsigned amount)
        | Sgn p n => sgn p (n + Int.unsigned amount)
        | _ => ntop1 v
      else ntop1 v
  | _ => ntop1 v

-- Lean: `Int.unsigned Int.iwordsize` is `Int.zwordsize` (Rocq: `change`).
private theorem unsigned_iwordsize : Int.unsigned Int.iwordsize = Int.zwordsize := by decide

theorem shl_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.shl v w) (shl x y) := by
  intro v w x y H H0
  have DEFAULT : vmatch bc (Val.shl v w) (ntop1 x) := by
    cases v <;> cases w <;> dsimp only [Val.shl] <;> (try split) <;> constructor
  cases y with
  | I n =>
    cases H0
    cases LTU : Int.ltu n Int.iwordsize
    · have e : shl x (I n) = ntop1 x := by
        dsimp only [shl]; rw [LTU]; simp only [Bool.false_eq_true, if_false]
      rw [e]; exact DEFAULT
    have RANGE := Int.ltu_inv _ _ LTU
    rw [unsigned_iwordsize] at RANGE
    cases H <;> dsimp only [shl, Val.shl, ntop1] <;> rw [LTU] <;> simp only [if_true]
    case vmatch_Uns h1 h2 =>
      apply vmatch_uns'; intro m hm hm'
      rw [Int.bits_shl _ _ _ hm]
      split
      · rfl
      · exact h2 _ ⟨by omega, by omega⟩ (by omega)
    case vmatch_Sgn h1 h2 =>
      apply vmatch_sgn'; intro m hm hm'
      have hw : 0 ≤ Int.zwordsize - 1 ∧ Int.zwordsize - 1 < Int.zwordsize := by rw [zws]; omega
      rw [Int.bits_shl _ _ _ hm, Int.bits_shl _ _ _ hw, if_neg (by omega), if_neg (by omega),
        h2 (m - Int.unsigned n) ⟨by omega, by omega⟩ (by omega),
        h2 (Int.zwordsize - 1 - Int.unsigned n) ⟨by omega, by omega⟩ (by omega)]
    all_goals first | (constructor <;> done) | apply vmatch_uns_undef | apply vmatch_sgn_undef
  | _ => exact DEFAULT

def shru (v w : aval) :=
  match w with
  | I amount =>
      if Int.ltu amount Int.iwordsize then
        match v with
        | I i => I (Int.shru i amount)
        | IU i => IU (Int.shru i amount)
        | Uns p n => uns p (n - Int.unsigned amount)
        | _ => uns (provenance v) (Int.zwordsize - Int.unsigned amount)
      else ntop1 v
  | _ => ntop1 v

theorem shru_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.shru v w) (shru x y) := by
  intro v w x y H H0
  have DEFAULT : vmatch bc (Val.shru v w) (ntop1 x) := by
    cases v <;> cases w <;> dsimp only [Val.shru] <;> (try split) <;> constructor
  cases y with
  | I n =>
    cases H0
    cases LTU : Int.ltu n Int.iwordsize
    · have e : shru x (I n) = ntop1 x := by
        dsimp only [shru]; rw [LTU]; simp only [Bool.false_eq_true, if_false]
      rw [e]; exact DEFAULT
    have RANGE := Int.ltu_inv _ _ LTU
    rw [unsigned_iwordsize] at RANGE
    have DEFAULT2 : ∀ i, vmatch bc (Vint (Int.shru i n))
        (uns (provenance x) (Int.zwordsize - Int.unsigned n)) := by
      intro i
      apply vmatch_uns; intro m hm hm'
      rw [Int.bits_shru _ _ _ hm, if_neg (by omega)]
    cases H <;> dsimp only [shru, Val.shru] <;> rw [LTU] <;> simp only [if_true]
    case vmatch_Uns h1 h2 =>
      apply vmatch_uns'; intro m hm hm'
      rw [Int.bits_shru _ _ _ hm]
      split
      · exact h2 _ ⟨by omega, by omega⟩ (by omega)
      · rfl
    all_goals first | (constructor <;> done) | apply vmatch_uns_undef | apply DEFAULT2
  | _ => exact DEFAULT

def shr (v w : aval) :=
  match w with
  | I amount =>
      if Int.ltu amount Int.iwordsize then
        match v with
        | I i => I (Int.shr i amount)
        | IU i => IU (Int.shr i amount)
        | Uns p n => sgn p (n + 1 - Int.unsigned amount)
        | Sgn p n => sgn p (n - Int.unsigned amount)
        | _ => sgn (provenance v) (Int.zwordsize - Int.unsigned amount)
      else ntop1 v
  | _ => ntop1 v

theorem shr_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.shr v w) (shr x y) := by
  intro v w x y H H0
  have DEFAULT : vmatch bc (Val.shr v w) (ntop1 x) := by
    cases v <;> cases w <;> dsimp only [Val.shr] <;> (try split) <;> constructor
  cases y with
  | I n =>
    cases H0
    cases LTU : Int.ltu n Int.iwordsize
    · have e : shr x (I n) = ntop1 x := by
        dsimp only [shr]; rw [LTU]; simp only [Bool.false_eq_true, if_false]
      rw [e]; exact DEFAULT
    have RANGE := Int.ltu_inv _ _ LTU
    rw [unsigned_iwordsize] at RANGE
    have hw : 0 ≤ Int.zwordsize - 1 ∧ Int.zwordsize - 1 < Int.zwordsize := by rw [zws]; omega
    have DEFAULT2 : ∀ i, vmatch bc (Vint (Int.shr i n))
        (sgn (provenance x) (Int.zwordsize - Int.unsigned n)) := by
      intro i
      apply vmatch_sgn; intro m hm hm'
      rw [Int.bits_shr _ _ _ hm, Int.bits_shr _ _ _ hw]
      congr 1
      split <;> split <;> omega
    have SGN : ∀ q i p, is_sgn p i → 0 < p →
        vmatch bc (Vint (Int.shr i n)) (sgn q (p - Int.unsigned n)) := by
      intro q i p H0 H1
      apply vmatch_sgn'; intro m hm hm'
      rw [Int.bits_shr _ _ _ hm, Int.bits_shr _ _ _ hw]
      have e1 : Int.testbit i (if m + Int.unsigned n < Int.zwordsize then m + Int.unsigned n
          else Int.zwordsize - 1) = Int.testbit i (Int.zwordsize - 1) := by
        split
        · exact H0 _ ⟨by omega, by omega⟩ (by omega)
        · rfl
      have e2 : Int.testbit i (if Int.zwordsize - 1 + Int.unsigned n < Int.zwordsize
          then Int.zwordsize - 1 + Int.unsigned n else Int.zwordsize - 1) =
          Int.testbit i (Int.zwordsize - 1) := by
        split
        · exact H0 _ ⟨by omega, by omega⟩ (by omega)
        · rfl
      rw [e1, e2]
    cases H <;> dsimp only [shr, Val.shr] <;> rw [LTU] <;> simp only [if_true]
    case vmatch_Uns h1 h2 =>
      exact SGN _ _ _ (is_uns_sgn _ _ _ h2 (Int.lt_succ _)) (by omega)
    case vmatch_Sgn h1 h2 => exact SGN _ _ _ h2 h1
    all_goals first | (constructor <;> done) | apply vmatch_sgn_undef | apply DEFAULT2
  | _ => exact DEFAULT

def and (v w : aval) :=
  match v, w with
  | I i1, I i2 => I (Int.and i1 i2)
  | I i1, IU i2 | IU i1, I i2 | IU i1, IU i2 => IU (Int.and i1 i2)
  | I i, Uns p n | IU i, Uns p n | Uns p n, I i | Uns p n, IU i => uns p (min n (usize i))
  | I i, x | IU i, x | x, I i | x, IU i => uns (provenance x) (usize i)
  | Uns p1 n1, Uns p2 n2 => uns (plub p1 p2) (min n1 n2)
  | Uns p n, _ => uns (plub p (provenance w)) n
  | _, Uns p n => uns (plub (provenance v) p) n
  | Sgn p1 n1, Sgn p2 n2 => sgn (plub p1 p2) (max n1 n2)
  | _, _ => ntop2 v w

theorem and_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.and v w) (and x y) := by
  have UNS_l : ∀ i j n, is_uns n i → is_uns n (Int.and i j) := by
    intro i j n H m hm hm'
    rw [Int.bits_and _ _ _ hm, H m hm hm', Bool.false_and]
  have UNS_r : ∀ i j n, is_uns n i → is_uns n (Int.and j i) := by
    intro i j n H; rw [Int.and_commut]; exact UNS_l _ _ _ H
  have UNS : ∀ i j n m, is_uns n i → is_uns m j → is_uns (min n m) (Int.and i j) := by
    intro i j n m H H0
    by_cases h : n ≤ m
    · rw [_root_.Int.min_eq_left h]; exact UNS_l _ _ _ H
    · rw [_root_.Int.min_eq_right (by omega)]; exact UNS_r _ _ _ H0
  have UNS' : ∀ i j n m, is_uns n i → is_uns m j → is_uns (min m n) (Int.and i j) := by
    intro i j n m H H0; rw [_root_.Int.min_comm]; exact UNS _ _ _ _ H H0
  have SGN : ∀ i j n m, is_sgn n i → is_sgn m j → is_sgn (max n m) (Int.and i j) := by
    intro i j n m H H0 k hk hk'
    have hw : 0 ≤ Int.zwordsize - 1 ∧ Int.zwordsize - 1 < Int.zwordsize := by rw [zws]; omega
    rw [Int.bits_and _ _ _ hk, Int.bits_and _ _ _ hw, H _ hk (by omega), H0 _ hk (by omega)]
  intro v w x y H H0
  cases H <;> cases H0 <;> dsimp only [and, Val.and, ntop2] <;>
    first
    | va_vmatch
    | (apply vmatch_uns; first
        | exact UNS _ _ _ _ ‹_› (is_uns_usize _)
        | exact UNS _ _ _ _ (is_uns_usize _) ‹_›
        | exact UNS' _ _ _ _ ‹_› (is_uns_usize _)
        | exact UNS' _ _ _ _ (is_uns_usize _) ‹_›
        | exact UNS_l _ _ _ (is_uns_usize _)
        | exact UNS_r _ _ _ (is_uns_usize _)
        | exact UNS _ _ _ _ ‹_› ‹_›
        | exact UNS_l _ _ _ ‹_›
        | exact UNS_r _ _ _ ‹_›)
    | (apply vmatch_sgn; exact SGN _ _ _ _ ‹_› ‹_›)

def or (v w : aval) :=
  match v, w with
  | I i1, I i2 => I (Int.or i1 i2)
  | I i1, IU i2 | IU i1, I i2 | IU i1, IU i2 => IU (Int.or i1 i2)
  | I i, Uns p n | IU i, Uns p n | Uns p n, I i | Uns p n, IU i => uns p (max n (usize i))
  | Uns p1 n1, Uns p2 n2 => uns (plub p1 p2) (max n1 n2)
  | Sgn p1 n1, Sgn p2 n2 => sgn (plub p1 p2) (max n1 n2)
  | _, _ => ntop2 v w

theorem or_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.or v w) (or x y) := by
  have UNS : ∀ i j n m, is_uns n i → is_uns m j → is_uns (max n m) (Int.or i j) := by
    intro i j n m H H0 k hk hk'
    rw [Int.bits_or _ _ _ hk, H _ hk (by omega), H0 _ hk (by omega)]; rfl
  have SGN : ∀ i j n m, is_sgn n i → is_sgn m j → is_sgn (max n m) (Int.or i j) := by
    intro i j n m H H0 k hk hk'
    have hw : 0 ≤ Int.zwordsize - 1 ∧ Int.zwordsize - 1 < Int.zwordsize := by rw [zws]; omega
    rw [Int.bits_or _ _ _ hk, Int.bits_or _ _ _ hw, H _ hk (by omega), H0 _ hk (by omega)]
  intro v w x y H H0
  cases H <;> cases H0 <;> dsimp only [or, Val.or, ntop2] <;>
    first
    | va_vmatch
    | (apply vmatch_uns; first
        | exact UNS _ _ _ _ ‹_› (is_uns_usize _)
        | (rw [Int.or_commut]; exact UNS _ _ _ _ ‹_› (is_uns_usize _))
        | exact UNS _ _ _ _ ‹_› ‹_›)
    | (apply vmatch_sgn; exact SGN _ _ _ _ ‹_› ‹_›)

def xor (v w : aval) :=
  match v, w with
  | I i1, I i2 => I (Int.xor i1 i2)
  | I i1, IU i2 | IU i1, I i2 | IU i1, IU i2 => IU (Int.xor i1 i2)
  | I i, Uns p n | IU i, Uns p n | Uns p n, I i | Uns p n, IU i => uns p (max n (usize i))
  | Uns p1 n1, Uns p2 n2 => uns (plub p1 p2) (max n1 n2)
  | Sgn p1 n1, Sgn p2 n2 => sgn (plub p1 p2) (max n1 n2)
  | _, _ => ntop2 v w

theorem xor_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.xor v w) (xor x y) := by
  have UNS : ∀ i j n m, is_uns n i → is_uns m j → is_uns (max n m) (Int.xor i j) := by
    intro i j n m H H0 k hk hk'
    rw [Int.bits_xor _ _ _ hk, H _ hk (by omega), H0 _ hk (by omega)]; rfl
  have SGN : ∀ i j n m, is_sgn n i → is_sgn m j → is_sgn (max n m) (Int.xor i j) := by
    intro i j n m H H0 k hk hk'
    have hw : 0 ≤ Int.zwordsize - 1 ∧ Int.zwordsize - 1 < Int.zwordsize := by rw [zws]; omega
    rw [Int.bits_xor _ _ _ hk, Int.bits_xor _ _ _ hw, H _ hk (by omega), H0 _ hk (by omega)]
  intro v w x y H H0
  cases H <;> cases H0 <;> dsimp only [xor, Val.xor, ntop2] <;>
    first
    | va_vmatch
    | (apply vmatch_uns; first
        | exact UNS _ _ _ _ ‹_› (is_uns_usize _)
        | (rw [Int.xor_commut]; exact UNS _ _ _ _ ‹_› (is_uns_usize _))
        | exact UNS _ _ _ _ ‹_› ‹_›)
    | (apply vmatch_sgn; exact SGN _ _ _ _ ‹_› ‹_›)

def notint (v : aval) :=
  match v with
  | I i => I (Int.not i)
  | IU i => IU (Int.not i)
  | Uns p n => sgn p (n + 1)
  | Sgn p n => Sgn p n
  | _ => ntop1 v

theorem notint_sound :
    ∀ v x, vmatch bc v x → vmatch bc (Val.notint v) (notint x) := by
  have SGN : ∀ n i, is_sgn n i → is_sgn n (Int.not i) := by
    intro n i H m hm hm'
    have hw : 0 ≤ Int.zwordsize - 1 ∧ Int.zwordsize - 1 < Int.zwordsize := by rw [zws]; omega
    rw [Int.bits_not _ _ hm, Int.bits_not _ _ hw, H _ hm hm']
  intro v x H
  cases H <;> dsimp only [Val.notint, notint] <;>
    first
    | (constructor <;> done)
    | apply vmatch_sgn_undef
    | exact vmatch_sgn bc _ _ _ (SGN _ _ (is_uns_sgn _ _ _ ‹_› (Int.lt_succ _)))
    | exact vmatch_Sgn ‹_› (SGN _ _ ‹_›)

-- Lean: `Z.mod_small` (Rocq's standard library), for `zmod`.
private theorem zmod_small' (a b : Int) (h : 0 ≤ a ∧ a < b) : zmod a b = a :=
  Int.fmod_eq_of_lt h.1 h.2

def rol (x y : aval) :=
  match y, x with
  | I j, I i => I (Int.rol i j)
  | I j, IU i => IU (Int.rol i j)
  | I j, Uns p n => uns p (n + Int.unsigned j)
  | I j, Sgn p n => if n < Int.zwordsize then sgn p (n + Int.unsigned j) else ntop1 x
  | _, _ => ntop1 x

theorem rol_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.rol v w) (rol x y) := by
  intro v w x y H H0
  have DEFAULT : ∀ p, vmatch bc (Val.rol v w) (Num p) := by
    intro p; cases v <;> cases w <;> dsimp only [Val.rol] <;> constructor
  cases y with
  | I n =>
    cases H0
    have R := Int.unsigned_range n
    simp only [Int.modulus, Wrd.modulus] at R
    cases H with
    | vmatch_Uns h1 h2 =>
      dsimp only [rol, Val.rol]
      apply vmatch_uns; intro m hm hm'
      rw [Int.bits_rol _ _ _ hm, zmod_small' _ _ ⟨by omega, by omega⟩]
      exact h2 _ ⟨by omega, by omega⟩ (by omega)
    | vmatch_Sgn h1 h2 =>
      dsimp only [rol, Val.rol]
      split
      · apply vmatch_sgn; intro m hm hm'
        have hw : 0 ≤ Int.zwordsize - 1 ∧ Int.zwordsize - 1 < Int.zwordsize := by rw [zws]; omega
        rw [Int.bits_rol _ _ _ hm, Int.bits_rol _ _ _ hw, zmod_small' _ _ ⟨by omega, by omega⟩,
          zmod_small' _ _ ⟨by rw [zws] at *; omega, by omega⟩,
          h2 (m - Int.unsigned n) ⟨by omega, by omega⟩ (by omega),
          h2 (Int.zwordsize - 1 - Int.unsigned n) ⟨by rw [zws] at *; omega, by omega⟩ (by omega)]
      · constructor
    | vmatch_Uns_undef => dsimp only [rol, Val.rol]; apply vmatch_uns_undef
    | vmatch_Sgn_undef => dsimp only [rol, Val.rol]; split <;> first | apply vmatch_sgn_undef | constructor
    | _ => dsimp only [rol, Val.rol, ntop1]; constructor
  | _ => exact DEFAULT _

def ror (x y : aval) :=
  match y, x with
  | I j, I i => I (Int.ror i j)
  | I j, IU i => IU (Int.ror i j)
  | _, _ => ntop1 x

theorem ror_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.ror v w) (ror x y) := by
  intro v w x y H H0
  have DEFAULT : ∀ p, vmatch bc (Val.ror v w) (Num p) := by
    intro p; cases v <;> cases w <;> dsimp only [Val.ror] <;> constructor
  cases y with
  | I n => cases H0; cases H <;> dsimp only [ror, Val.ror, ntop1] <;> constructor
  | _ => exact DEFAULT _

def rolm (x : aval) (amount mask : int) :=
  and (rol x (I amount)) (I mask)

theorem rolm_sound :
    ∀ v x amount mask,
    vmatch bc v x → vmatch bc (Val.rolm v amount mask) (rolm x amount mask) := by
  intro v x amount mask H
  have e : Val.rolm v amount mask = Val.and (Val.rol v (Vint amount)) (Vint mask) := by
    cases v <;> rfl
  rw [e]
  exact and_sound bc _ _ _ _ (rol_sound bc _ _ _ _ H vmatch_i) vmatch_i

/-! Integer arithmetic operations -/

def neg (x : aval) :=
  match x with
  | I i => I (Int.neg i)
  | IU i => IU (Int.neg i)
  | Sgn p n => sgn p (n + 1)
  | _ => ntop1 x

-- Lean: `two_p_is_exp` (Rocq's standard library) at `y = 1`.
private theorem two_p_S (n : Int) (h : 0 ≤ n) : two_p (n + 1) = two_p n * 2 := by
  unfold two_p; rw [if_neg (by omega), if_neg (by omega), show (n + 1).toNat = n.toNat + 1 by omega,
    _root_.Int.pow_succ]

theorem neg_sound :
    ∀ v x, vmatch bc v x → vmatch bc (Val.neg v) (neg x) := by
  intro v x H
  cases H <;> dsimp only [Val.neg, neg, ntop1]
  case vmatch_Sgn p i n h1 h2 =>
    have A : Int.neg i = Int.repr (- Int.signed i) := by
      show _ = Wrd.repr 32 _
      rw [Wrd.repr, BitVec.ofInt_neg, ← Wrd.repr, Wrd.repr_signed]; rfl
    rw [A]
    have B := range_is_sgn _ _ h1 h2
    apply vmatch_sgn; apply is_sgn_range _ _ (by omega)
    have : two_p (n + 1 - 1) = two_p (n - 1) * 2 := by
      rw [show n + 1 - 1 = (n - 1) + 1 by omega]; exact two_p_S _ (by omega)
    omega
  all_goals first | va_vmatch | apply vmatch_sgn_undef

def add (x y : aval) :=
  match x, y with
  | I i, I j => I (Int.add i j)
  | I i, IU j | IU i, I j | IU i, IU j => IU (Int.add i j)
  | I i, Uns p n | IU i, Uns p n | Uns p n, I i | Uns p n, IU i => uns p (max n (usize i) + 1)
  | I i, Sgn p n | IU i, Sgn p n | Sgn p n, I i | Sgn p n, IU i => sgn p (max n (ssize i) + 1)
  | Uns p1 n1, Uns p2 n2 => uns (plub p1 p2) (max n1 n2 + 1)
  | Sgn p1 n1, Sgn p2 n2 => sgn (plub p1 p2) (max n1 n2 + 1)
  | Uns p1 n1, Sgn p2 n2 | Sgn p2 n2, Uns p1 n1 => sgn (plub p1 p2) (max (n1 + 1) n2 + 1)
  | Ptr p, I i | Ptr p, IU i | I i, Ptr p | IU i, Ptr p =>
      Ptr (if Archi.ptr64 then poffset p else padd p (Ptrofs.of_int i))
  | Ptr p, _ | _, Ptr p => Ptr (poffset p)
  | Ifptr p, I i | Ifptr p, IU i | I i, Ifptr p | IU i, Ifptr p =>
      Ifptr (if Archi.ptr64 then poffset p else padd p (Ptrofs.of_int i))
  | Ifptr p, Ifptr q => Ifptr (plub (poffset p) (poffset q))
  | Ifptr p, _ | _, Ifptr p => Ifptr (poffset p)
  | _, _ => ntop2 x y

theorem add_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.add v w) (add x y) := by
  have UNS : ∀ n i m j,
      0 ≤ n → 0 ≤ m → is_uns n i → is_uns m j →
      is_uns (max n m + 1) (Int.add i j) := by
    intro n i m j H H0 H1 H2
    have A := range_is_uns _ _ H H1; have B := range_is_uns _ _ H0 H2
    rw [Int.add_unsigned]
    apply is_uns_range _ _ (by omega)
    have : two_p n ≤ two_p (max n m) := two_p_monotone _ _ ⟨H, _root_.Int.le_max_left _ _⟩
    have : two_p m ≤ two_p (max n m) := two_p_monotone _ _ ⟨H0, _root_.Int.le_max_right _ _⟩
    have : two_p (max n m + 1) = two_p (max n m) * 2 := two_p_S _ (by omega)
    omega
  have SGN : ∀ n i m j,
      0 < n → 0 < m → is_sgn n i → is_sgn m j →
      is_sgn (max n m + 1) (Int.add i j) := by
    intro n i m j H H0 H1 H2
    have A := range_is_sgn _ _ H H1; have B := range_is_sgn _ _ H0 H2
    rw [Int.add_signed]
    apply is_sgn_range _ _ (by omega)
    have : two_p (n - 1) ≤ two_p (max n m - 1) :=
      two_p_monotone _ _ ⟨by omega, by have := _root_.Int.le_max_left n m; omega⟩
    have : two_p (m - 1) ≤ two_p (max n m - 1) :=
      two_p_monotone _ _ ⟨by omega, by have := _root_.Int.le_max_right n m; omega⟩
    have : two_p (max n m + 1 - 1) = two_p (max n m - 1) * 2 := by
      rw [show max n m + 1 - 1 = (max n m - 1) + 1 by omega]; exact two_p_S _ (by omega)
    omega
  have SGN2 : ∀ n i m j,
      0 < n → 0 < m → is_sgn n i → is_sgn m j →
      is_sgn (max n m + 1) (Int.add j i) := by
    intro n i m j H H0 H1 H2; rw [_root_.Int.max_comm]; exact SGN _ _ _ _ H0 H H2 H1
  have UNS2 : ∀ n i m j,
      0 ≤ n → 0 ≤ m → is_uns n i → is_uns m j →
      is_uns (max n m + 1) (Int.add j i) := by
    intro n i m j H H0 H1 H2; rw [_root_.Int.max_comm]; exact UNS _ _ _ _ H0 H H2 H1
  intro v w x y H H0
  cases H <;> cases H0 <;> dsimp only [add, Val.add, ntop2, Archi.ptr64] <;>
    (try simp only [↓reduceIte]) <;>
    first
    | va_vmatch
    | (apply vmatch_uns; first
        | exact UNS _ _ _ _ ‹_› (usize_pos _) ‹_› (is_uns_usize _)
        | exact UNS2 _ _ _ _ ‹_› (usize_pos _) ‹_› (is_uns_usize _)
        | exact UNS _ _ _ _ ‹_› ‹_› ‹_› ‹_›)
    | (apply vmatch_sgn; first
        | exact SGN _ _ _ _ ‹_› (ssize_pos _) ‹_› (is_sgn_ssize _)
        | exact SGN2 _ _ _ _ ‹_› (ssize_pos _) ‹_› (is_sgn_ssize _)
        | exact SGN _ _ _ _ ‹_› ‹_› ‹_› ‹_›
        | exact SGN _ _ _ _ (by omega) ‹_› (is_uns_sgn _ _ _ ‹_› (Int.lt_succ _)) ‹_›
        | exact SGN2 _ _ _ _ (by omega) ‹_› (is_uns_sgn _ _ _ ‹_› (Int.lt_succ _)) ‹_›)

def sub (v w : aval) :=
  match v, w with
  | I i1, I i2 => I (Int.sub i1 i2)
  | I i1, IU i2 | IU i1, I i2 | IU i1, IU i2 => IU (Int.sub i1 i2)
  | I i, Uns p n | IU i, Uns p n | Uns p n, I i | Uns p n, IU i => sgn p (max (n + 1) (ssize i) + 1)
  | I i, Sgn p n | IU i, Sgn p n | Sgn p n, I i | Sgn p n, IU i => sgn p (max n (ssize i) + 1)
  | Uns p1 n1, Uns p2 n2 => sgn (plub p1 p2) (max n1 n2 + 1)
  | Sgn p1 n1, Sgn p2 n2 => sgn (plub p1 p2) (max n1 n2 + 1)
  | Uns p1 n1, Sgn p2 n2 | Sgn p2 n2, Uns p1 n1 => sgn (plub p1 p2) (max (n1 + 1) n2 + 1)
  | Ptr p, I i | Ptr p, IU i =>
      if Archi.ptr64 then Ifptr (poffset p) else Ptr (psub p (Ptrofs.of_int i))
  | Ptr p, _ => Ifptr (poffset p)
  | Ifptr p, I i | Ifptr p, IU i =>
      if Archi.ptr64 then Ifptr (plub (poffset p) (provenance w))
      else Ifptr (psub p (Ptrofs.of_int i))
  | Ifptr p, _ => Ifptr (plub (poffset p) (provenance w))
  | _, _ => ntop2 v w

-- Lean: Rocq's definition of `Int.sub` (the port's is `BitVec` subtraction).
private theorem Int_sub_unsigned (x y : int) : Int.sub x y = Int.repr (Int.unsigned x - Int.unsigned y) := by
  show _ = Wrd.repr 32 _
  rw [_root_.Int.sub_eq_add_neg, Wrd.repr, BitVec.ofInt_add, BitVec.ofInt_neg, ← Wrd.repr, ← Wrd.repr,
    Wrd.repr_unsigned, Wrd.repr_unsigned]
  exact BitVec.sub_eq_add_neg x y

theorem sub_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.sub v w) (sub x y) := by
  have UNS : ∀ n i m j,
      0 ≤ n → 0 ≤ m → is_uns n i → is_uns m j →
      is_sgn (max n m + 1) (Int.sub i j) := by
    intro n i m j H H0 H1 H2
    have A := range_is_uns _ _ H H1; have B := range_is_uns _ _ H0 H2
    rw [Int_sub_unsigned]
    apply is_sgn_range _ _ (by omega)
    have : two_p n ≤ two_p (max n m) := two_p_monotone _ _ ⟨H, _root_.Int.le_max_left _ _⟩
    have : two_p m ≤ two_p (max n m) := two_p_monotone _ _ ⟨H0, _root_.Int.le_max_right _ _⟩
    rw [show max n m + 1 - 1 = max n m by omega]
    omega
  have SGN : ∀ n i m j,
      0 < n → 0 < m → is_sgn n i → is_sgn m j →
      is_sgn (max n m + 1) (Int.sub i j) := by
    intro n i m j H H0 H1 H2
    have A := range_is_sgn _ _ H H1; have B := range_is_sgn _ _ H0 H2
    rw [Int.sub_signed]
    apply is_sgn_range _ _ (by omega)
    have : two_p (n - 1) ≤ two_p (max n m - 1) :=
      two_p_monotone _ _ ⟨by omega, by have := _root_.Int.le_max_left n m; omega⟩
    have : two_p (m - 1) ≤ two_p (max n m - 1) :=
      two_p_monotone _ _ ⟨by omega, by have := _root_.Int.le_max_right n m; omega⟩
    have : two_p (max n m + 1 - 1) = two_p (max n m - 1) * 2 := by
      rw [show max n m + 1 - 1 = (max n m - 1) + 1 by omega]; exact two_p_S _ (by omega)
    omega
  have SGN2 : ∀ n i m j,
      0 < n → 0 < m → is_sgn n i → is_sgn m j →
      is_sgn (max n m + 1) (Int.sub j i) := by
    intro n i m j H H0 H1 H2; rw [_root_.Int.max_comm]; exact SGN _ _ _ _ H0 H H2 H1
  intro v w x y H H0
  cases H <;> cases H0 <;> dsimp only [sub, Val.sub, ntop2, Archi.ptr64] <;>
    (try simp only [↓reduceIte]) <;>
    first
    | va_vmatch
    | (apply vmatch_sgn; first
        | exact SGN _ _ _ _ (by omega) (ssize_pos _) (is_uns_sgn _ _ _ ‹_› (Int.lt_succ _))
            (is_sgn_ssize _)
        | exact SGN2 _ _ _ _ (by omega) (ssize_pos _) (is_uns_sgn _ _ _ ‹_› (Int.lt_succ _))
            (is_sgn_ssize _)
        | exact SGN _ _ _ _ ‹_› (ssize_pos _) ‹_› (is_sgn_ssize _)
        | exact SGN2 _ _ _ _ ‹_› (ssize_pos _) ‹_› (is_sgn_ssize _)
        | exact UNS _ _ _ _ ‹_› ‹_› ‹_› ‹_›
        | exact SGN _ _ _ _ ‹_› ‹_› ‹_› ‹_›
        | exact SGN _ _ _ _ (by omega) ‹_› (is_uns_sgn _ _ _ ‹_› (Int.lt_succ _)) ‹_›
        | exact SGN2 _ _ _ _ (by omega) ‹_› (is_uns_sgn _ _ _ ‹_› (Int.lt_succ _)) ‹_›)

def mul_base (v w : aval) :=
  match v, w with
  | Uns p n1, I n2 | Uns p n1, IU n2 | I n2, Uns p n1 | IU n2, Uns p n1 => uns p (n1 + usize n2)
  | Uns p1 n1, Uns p2 n2 => uns (plub p1 p2) (n1 + n2)
  | Sgn p n1, I n2 | Sgn p n1, IU n2 | I n2, Sgn p n1 | IU n2, Sgn p n1 => sgn p (n1 + ssize n2)
  | Sgn p1 n1, Sgn p2 n2 => sgn (plub p1 p2) (n1 + n2)
  | Uns p1 n1, Sgn p2 n2 => sgn (plub p1 p2) ((n1 + 1) + n2)
  | Sgn p1 n1, Uns p2 n2 => sgn (plub p1 p2) (n1 + (n2 + 1))
  | _, _ => ntop2 v w

-- Lean: Rocq's definition of `Int.mul` (the port's is `BitVec` multiplication).
private theorem Int_mul_unsigned (x y : int) : Int.mul x y = Int.repr (Int.unsigned x * Int.unsigned y) := by
  show _ = Wrd.repr 32 _
  rw [Wrd.repr, BitVec.ofInt_mul, ← Wrd.repr, ← Wrd.repr, Wrd.repr_unsigned, Wrd.repr_unsigned]; rfl

theorem mul_base_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.mul v w) (mul_base x y) := by
  intro v x w y H H0
  have UNS : ∀ i1 i2 n1 n2 p,
      0 ≤ n1 → is_uns n1 i1 →
      0 ≤ n2 → is_uns n2 i2 →
      vmatch bc (Val.mul (Vint i1) (Vint i2)) (uns p (n1 + n2)) := by
    intro i1 i2 n1 n2 p H1 H2 H3 H4
    apply vmatch_uns; rw [Int_mul_unsigned]; apply is_uns_range _ _ (by omega)
    exact Zmult_unsigned_range _ _ _ _ H1 (range_is_uns _ _ H1 H2) H3 (range_is_uns _ _ H3 H4)
  have SGN : ∀ i1 i2 n1 n2 p,
      0 < n1 → is_sgn n1 i1 →
      0 < n2 → is_sgn n2 i2 →
      vmatch bc (Val.mul (Vint i1) (Vint i2)) (sgn p (n1 + n2)) := by
    intro i1 i2 n1 n2 p H1 H2 H3 H4
    apply vmatch_sgn; rw [Int.mul_signed]; apply is_sgn_range _ _ (by omega)
    rw [show n1 + n2 - 1 = (n1 - 1) + (n2 - 1) + 1 by omega]
    exact Zmult_signed_range _ _ _ _ (by omega) (range_is_sgn _ _ H1 H2) (by omega)
      (range_is_sgn _ _ H3 H4)
  have COMM : ∀ i1 i2, Val.mul (Vint i1) (Vint i2) = Val.mul (Vint i2) (Vint i1) := by
    intro i1 i2; show Vint _ = Vint _; rw [Int.mul_commut]
  cases H <;> cases H0 <;> dsimp only [mul_base, ntop2] <;>
    first
    | va_vmatch
    | exact UNS _ _ _ _ _ ‹_› ‹_› (usize_pos _) (is_uns_usize _)
    | (rw [Int.add_comm]; exact UNS _ _ _ _ _ (usize_pos _) (is_uns_usize _) ‹_› ‹_›)
    | exact UNS _ _ _ _ _ ‹_› ‹_› ‹_› ‹_›
    | exact SGN _ _ _ _ _ ‹_› ‹_› (ssize_pos _) (is_sgn_ssize _)
    | (rw [Int.add_comm]; exact SGN _ _ _ _ _ (ssize_pos _) (is_sgn_ssize _) ‹_› ‹_›)
    | exact SGN _ _ _ _ _ ‹_› ‹_› ‹_› ‹_›
    | exact SGN _ _ _ _ _ (by omega) (is_uns_sgn _ _ _ ‹_› (Int.lt_succ _)) ‹_› ‹_›
    | exact SGN _ _ _ _ _ ‹_› ‹_› (by omega) (is_uns_sgn _ _ _ ‹_› (Int.lt_succ _))
    | apply vmatch_uns_undef
    | apply vmatch_sgn_undef

def mul (v w : aval) :=
  match v, w with
  | I i1, I i2 => I (Int.mul i1 i2)
  | IU i1, I i2 | I i1, IU i2 | IU i1, IU i2 => IU (Int.mul i1 i2)
  | _, _ =>
      if vincl v (Uns Ptop 0) || vincl w (Uns Ptop 0)
      then IU Int.zero
      else mul_base v w

theorem mul_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.mul v w) (mul x y) := by
  intro v x w y H H0
  have A : vmatch bc (Val.mul v w)
      (if vincl x (Uns Ptop 0) || vincl y (Uns Ptop 0)
       then IU Int.zero
       else mul_base x y) := by
    cases INCL : (vincl x (Uns Ptop 0) || vincl y (Uns Ptop 0))
    · exact mul_base_sound bc _ _ _ _ H H0
    · simp only [Bool.or_eq_true] at INCL
      simp only [if_true]
      rcases INCL with h | h
      · rcases vmatch_Uns_0 bc _ _ (vmatch_ge bc _ _ _ (vincl_ge _ _ h) H) with E | E <;> subst E
        · exact vmatch_iu_undef
        · cases w <;> dsimp only [Val.mul] <;> first
            | exact vmatch_iu_undef
            | (rw [Int.mul_commut, Int.mul_zero]; exact vmatch_iu)
      · rcases vmatch_Uns_0 bc _ _ (vmatch_ge bc _ _ _ (vincl_ge _ _ h) H0) with E | E <;> subst E
        · cases v <;> exact vmatch_iu_undef
        · cases v <;> dsimp only [Val.mul] <;> first
            | exact vmatch_iu_undef
            | (rw [Int.mul_zero]; exact vmatch_iu)
  cases x <;> cases y <;> first
    | exact A
    | (cases H <;> cases H0 <;> dsimp only [mul, Val.mul] <;> va_vmatch)

def mulhs_base (v w : aval) :=
  sgn (plub (provenance v) (provenance w)) (srange v + srange w - Int.zwordsize)

theorem mulhs_base_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.mulhs v w) (mulhs_base x y) := by
  intro v x w y H H0
  unfold Val.mulhs mulhs_base
  cases v <;> cases w <;> (try apply vmatch_sgn_undef)
  rename_i i j
  obtain ⟨A1, B1⟩ := srange_sound bc _ _ H
  have B1 := range_is_sgn _ _ A1 B1
  obtain ⟨A2, B2⟩ := srange_sound bc _ _ H0
  have B2 := range_is_sgn _ _ A2 B2
  generalize srange x = n at *
  generalize srange y = m at *
  have P := Zmult_signed_range (n - 1) (Int.signed i) (m - 1) (Int.signed j) (by omega) B1
    (by omega) B2
  rw [show n - 1 + (m - 1) + 1 = n + m - 1 by omega] at P
  show vmatch bc (Vint (Wrd.repr 32 (zdiv (Int.signed i * Int.signed j) (Wrd.modulus 32)))) _
  rw [show Wrd.modulus 32 = two_p 32 by decide, ← Zshiftr_div_two_p _ _ (by decide)]
  apply vmatch_sgn; intro k hk hk'
  have hw : 0 ≤ Int.zwordsize - 1 ∧ Int.zwordsize - 1 < Int.zwordsize := by rw [zws]; omega
  show Wrd.testbit (Wrd.repr 32 _) k = Wrd.testbit (Wrd.repr 32 _) (Int.zwordsize - 1)
  rw [Wrd.testbit_repr _ _ hk, Wrd.testbit_repr _ _ hw, Z.shiftr_spec _ _ _ hk.1,
    Z.shiftr_spec _ _ _ hw.1]
  have hz := zws
  apply Zbits_signed_range (n + m - 1) _ (by omega) P <;> omega

def mulhs (v w : aval) :=
  match v, w with
  | I i1, I i2 => I (Int.mulhs i1 i2)
  | IU i1, I i2 | I i1, IU i2 | IU i1, IU i2 => IU (Int.mulhs i1 i2)
  | _, _ =>
      if vincl v (Uns Ptop 0) || vincl w (Uns Ptop 0) then
        IU Int.zero
      else
        mulhs_base v w

theorem mulhs_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.mulhs v w) (mulhs x y) := by
  intro v x w y H H0
  have A : vmatch bc (Val.mulhs v w)
      (if vincl x (Uns Ptop 0) || vincl y (Uns Ptop 0)
       then IU Int.zero
       else mulhs_base x y) := by
    cases INCL : (vincl x (Uns Ptop 0) || vincl y (Uns Ptop 0))
    · exact mulhs_base_sound bc _ _ _ _ H H0
    · simp only [Bool.or_eq_true] at INCL
      simp only [if_true]
      rcases INCL with h | h
      · rcases vmatch_Uns_0 bc _ _ (vmatch_ge bc _ _ _ (vincl_ge _ _ h) H) with E | E <;> subst E
        · exact vmatch_iu_undef
        · cases w <;> dsimp only [Val.mulhs] <;> first
            | exact vmatch_iu_undef
            | (rw [show Int.mulhs Int.zero _ = Int.mulhs _ Int.zero from Wrd.mulhs_commut _ _, Int.mulhs_zero]; exact vmatch_iu)
      · rcases vmatch_Uns_0 bc _ _ (vmatch_ge bc _ _ _ (vincl_ge _ _ h) H0) with E | E <;> subst E
        · cases v <;> exact vmatch_iu_undef
        · cases v <;> dsimp only [Val.mulhs] <;> first
            | exact vmatch_iu_undef
            | (rw [Int.mulhs_zero]; exact vmatch_iu)
  cases x <;> cases y <;> first
    | exact A
    | (cases H <;> cases H0 <;> dsimp only [mulhs, Val.mulhs] <;> va_vmatch)

def mulhu_base (v w : aval) :=
  uns (plub (provenance v) (provenance w)) (urange v + urange w - Int.zwordsize)

theorem mulhu_base_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.mulhu v w) (mulhu_base x y) := by
  intro v x w y H H0
  unfold Val.mulhu mulhu_base
  cases v <;> cases w <;> (try apply vmatch_uns_undef)
  rename_i i j
  obtain ⟨A1, B1⟩ := urange_sound bc _ _ H
  have B1 := range_is_uns _ _ A1 B1
  obtain ⟨A2, B2⟩ := urange_sound bc _ _ H0
  have B2 := range_is_uns _ _ A2 B2
  generalize urange x = n1 at *
  generalize urange y = n2 at *
  have P := Zmult_unsigned_range n1 (Int.unsigned i) n2 (Int.unsigned j) A1 B1 A2 B2
  show vmatch bc (Vint (Wrd.repr 32 (zdiv (Int.unsigned i * Int.unsigned j) (Wrd.modulus 32)))) _
  rw [show Wrd.modulus 32 = two_p 32 by decide, ← Zshiftr_div_two_p _ _ (by decide)]
  apply vmatch_uns; intro k hk hk'
  show Wrd.testbit (Wrd.repr 32 _) k = false
  rw [Wrd.testbit_repr _ _ hk, Z.shiftr_spec _ _ _ hk.1]
  have hz := zws
  exact Zbits_unsigned_range (n1 + n2) _ (by omega) P _ (by omega)

def mulhu (v w : aval) :=
  match v, w with
  | I i1, I i2 => I (Int.mulhu i1 i2)
  | I i1, IU i2 | IU i1, I i2 | IU i1, IU i2 => IU (Int.mulhu i1 i2)
  | _, _ =>
      if vincl v (Uns Ptop 1) || vincl w (Uns Ptop 1)
      then IU Int.zero
      else mulhu_base v w

theorem mulhu_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.mulhu v w) (mulhu x y) := by
  intro v x w y H H0
  have A : vmatch bc (Val.mulhu v w)
      (if vincl x (Uns Ptop 1) || vincl y (Uns Ptop 1)
       then IU Int.zero
       else mulhu_base x y) := by
    cases INCL : (vincl x (Uns Ptop 1) || vincl y (Uns Ptop 1))
    · exact mulhu_base_sound bc _ _ _ _ H H0
    · simp only [Bool.or_eq_true] at INCL
      simp only [if_true]
      rcases INCL with h | h
      · rcases vmatch_Uns_1 bc _ _ (vmatch_ge bc _ _ _ (vincl_ge _ _ h) H) with E | E | E <;>
          subst E
        · exact vmatch_iu_undef
        · cases w <;> dsimp only [Val.mulhu] <;> first
            | exact vmatch_iu_undef
            | (rw [Int.mulhu_commut, Int.mulhu_zero]; exact vmatch_iu)
        · cases w <;> dsimp only [Val.mulhu] <;> first
            | exact vmatch_iu_undef
            | (rw [Int.mulhu_commut, Int.mulhu_one]; exact vmatch_iu)
      · rcases vmatch_Uns_1 bc _ _ (vmatch_ge bc _ _ _ (vincl_ge _ _ h) H0) with E | E | E <;>
          subst E
        · cases v <;> exact vmatch_iu_undef
        · cases v <;> dsimp only [Val.mulhu] <;> first
            | exact vmatch_iu_undef
            | (rw [Int.mulhu_zero]; exact vmatch_iu)
        · cases v <;> dsimp only [Val.mulhu] <;> first
            | exact vmatch_iu_undef
            | (rw [Int.mulhu_one]; exact vmatch_iu)
  cases x <;> cases y <;> first
    | exact A
    | (cases H <;> cases H0 <;> dsimp only [mulhu, Val.mulhu] <;> va_vmatch)

-- Lean: Rocq's `Z.abs` is written `Int.natAbs` (cast back to `Int`).
def divs (v w : aval) :=
  match w, v with
  | I i2, I i1 | I i2, IU i1 | IU i2, I i1 | IU i2, IU i1 =>
      if Int.eq i2 Int.zero
      || Int.eq i1 (Int.repr Int.min_signed) && Int.eq i2 Int.mone
      then if va_strict () then Vbot else ntop
      else I (Int.divs i1 i2)
  | I i2, _ | IU i2, _ =>
      if Int.eq i2 Int.zero
      then if va_strict () then Vbot else ntop
      else sgn (provenance v) (srange v + 1 - Z.log2 (_root_.Int.natAbs (Int.signed i2)))
  | _, _ => ntop2 v w

-- Lean: `Int.eq j Int.zero = false` excludes `j = 0` (Rocq: `Int.eq_spec`).
private theorem ne_of_eq_false {j : int} (h : Int.eq j Int.zero = false) : j ≠ Int.zero := by
  intro e; subst e; rw [Int.eq_true] at h; cases h

private theorem signed_ne_zero {j : int} (h : j ≠ Int.zero) : Int.signed j ≠ 0 := by
  intro e; apply h; rw [← Int.repr_signed j, e]; rfl

theorem divs_sound :
    ∀ v w u x y, vmatch bc v x → vmatch bc w y → Val.divs v w = some u → vmatch bc u (divs x y) := by
  intro v w u x y H H0 H1
  cases v <;> cases w <;> simp only [Val.divs] at H1 <;> (try cases H1)
  rename_i i j
  split at H1
  · cases H1
  cases H1
  rename_i E
  simp only [Bool.or_eq_true, not_or] at E
  have E' : Int.eq j Int.zero = false := by simpa using E.1
  have H2 : Int.signed j ≠ 0 := signed_ne_zero (ne_of_eq_false E')
  have SG : vmatch bc (Vint (Int.divs i j))
      (sgn (provenance x) (srange x + 1 - Z.log2 (_root_.Int.natAbs (Int.signed j)))) := by
    obtain ⟨A, B⟩ := srange_sound bc _ _ H
    have B := range_is_sgn _ _ A B
    apply vmatch_sgn'
    apply is_sgn_range _ _ (by omega)
    have Q := Zdiv_signed_range (srange x - 1) (Int.signed i) (Int.signed j) (by omega)
      (by rw [show srange x - 1 = srange x - 1 by rfl]; exact B) H2
    rw [show max 1 (srange x + 1 - Z.log2 (_root_.Int.natAbs (Int.signed j))) - 1 =
      max 0 (srange x - 1 + 1 - Z.log2 (_root_.Int.natAbs (Int.signed j))) by omega]
    exact Q
  have E2 : (Int.eq j Int.zero || Int.eq i (Int.repr Int.min_signed) && Int.eq j Int.mone) =
      false := by simpa [Bool.or_eq_false_iff] using E
  cases H0 <;> cases H <;> dsimp only [divs, ntop2] <;> (try rw [E2]) <;> (try rw [E']) <;>
    (try simp only [Bool.false_eq_true, if_false]) <;> first | exact SG | va_vmatch

def divu (v w : aval) :=
  match w with
  | I i2 | IU i2 =>
      if Int.eq i2 Int.zero then
        if va_strict () then Vbot else ntop
      else
        match v with
        | I i1 | IU i1 => I (Int.divu i1 i2)
        | _ => uns (provenance v) (urange v - Z.log2 (Int.unsigned i2))
  | _ => ntop2 v w

theorem divu_sound :
    ∀ v w u x y, vmatch bc v x → vmatch bc w y → Val.divu v w = some u → vmatch bc u (divu x y) := by
  intro v w u x y H H0 H1
  cases v <;> cases w <;> simp only [Val.divu] at H1 <;> (try cases H1)
  rename_i i j
  split at H1
  · cases H1
  cases H1
  rename_i E
  have E' : Int.eq j Int.zero = false := by simpa using E
  have H1 : Int.unsigned j ≠ 0 := by
    intro e; apply ne_of_eq_false E'; rw [← Int.repr_unsigned j, e]; rfl
  have H2 : 0 < Int.unsigned j := by have := Int.unsigned_range j; omega
  have UN : vmatch bc (Vint (Int.divu i j))
      (uns (provenance x) (urange x - Z.log2 (Int.unsigned j))) := by
    obtain ⟨A, B⟩ := urange_sound bc _ _ H
    have B := range_is_uns _ _ A B
    apply vmatch_uns'
    apply is_uns_range _ _ (by omega)
    exact Zdiv_unsigned_range _ _ _ A B H2
  cases H0 <;> cases H <;> dsimp only [divu, ntop2] <;> (try rw [E']) <;>
    (try simp only [Bool.false_eq_true, if_false]) <;> first | exact UN | va_vmatch

def mods (v w : aval) :=
  match w, v with
  | I i2, I i1 | I i2, IU i1 | IU i2, I i1 | IU i2, IU i1 =>
      if Int.eq i2 Int.zero
      || Int.eq i1 (Int.repr Int.min_signed) && Int.eq i2 Int.mone
      then if va_strict () then Vbot else ntop
      else I (Int.mods i1 i2)
  | I i2, _ | IU i2, _ => sgn (provenance v) (ssize i2)
  | _, _ => ntop2 v w

theorem mods_sound :
    ∀ v w u x y, vmatch bc v x → vmatch bc w y → Val.mods v w = some u → vmatch bc u (mods x y) := by
  have SGN : ∀ i j, Int.eq j Int.zero = false → is_sgn (ssize j) (Int.mods i j) := by
    intro i j H
    have H0 := range_is_sgn _ _ (ssize_pos j) (is_sgn_ssize j)
    have H1 : Int.signed j ≠ 0 := signed_ne_zero (ne_of_eq_false H)
    show is_sgn _ (Wrd.repr 32 (zrem _ _))
    apply is_sgn_range _ _ (ssize_pos j)
    show -two_p _ ≤ zrem (Int.signed i) (Int.signed j) ∧ zrem (Int.signed i) (Int.signed j) < two_p _
    generalize Int.signed i = a at *
    generalize Int.signed j = b at *
    unfold zrem
    rcases _root_.Int.lt_or_gt_of_ne H1 with hb | hb
    · rw [← Int.tmod_neg a b]
      have := Int.tmod_lt_of_pos a (show 0 < -b by omega)
      have := Int.lt_tmod_of_pos a (show 0 < -b by omega)
      omega
    · have := Int.tmod_lt_of_pos a hb
      have := Int.lt_tmod_of_pos a hb
      omega
  intro v w u x y H H0 H1
  cases v <;> cases w <;> simp only [Val.mods] at H1 <;> (try cases H1)
  rename_i i j
  split at H1
  · cases H1
  cases H1
  rename_i E
  simp only [Bool.or_eq_true, not_or] at E
  have E' : Int.eq j Int.zero = false := by simpa using E.1
  have E2 : (Int.eq j Int.zero || Int.eq i (Int.repr Int.min_signed) && Int.eq j Int.mone) =
      false := by simpa [Bool.or_eq_false_iff] using E
  cases H0 <;> cases H <;> dsimp only [mods, ntop2] <;> (try rw [E2]) <;>
    (try simp only [Bool.false_eq_true, if_false]) <;>
    first | exact vmatch_sgn bc _ _ _ (SGN _ _ E') | va_vmatch

def modu (v w : aval) :=
  match w, v with
  | I i2, I i1 | I i2, IU i1 | IU i2, I i1 | IU i2, IU i1 =>
      if Int.eq i2 Int.zero
      then if va_strict () then Vbot else ntop
      else I (Int.modu i1 i2)
  | I i2, _ | IU i2, _ => uns (provenance v) (usize i2)
  | _, _ => ntop2 v w

theorem modu_sound :
    ∀ v w u x y, vmatch bc v x → vmatch bc w y → Val.modu v w = some u → vmatch bc u (modu x y) := by
  have UNS : ∀ i j, j ≠ Int.zero → is_uns (usize j) (Int.modu i j) := by
    intro i j H
    apply is_uns_mon _ _ _ (is_uns_usize (Int.modu i j))
    show Zsize (Int.unsigned (Int.modu i j)) ≤ Zsize (Int.unsigned j)
    apply Zsize_monotone
    have RANGE := Int.unsigned_range_2 j
    have H0 : Int.unsigned j ≠ 0 := by
      intro e; apply H; rw [← Int.repr_unsigned j, e]; rfl
    have MOD : zmod (Int.unsigned i) (Int.unsigned j) < Int.unsigned j :=
      Int.fmod_lt_of_pos (Int.unsigned i) (show 0 < Int.unsigned j by omega)
    have MOD0 : 0 ≤ zmod (Int.unsigned i) (Int.unsigned j) :=
      Int.fmod_nonneg_of_pos (Int.unsigned i) (show 0 < Int.unsigned j by omega)
    show 0 ≤ Int.unsigned (Int.modu i j) ∧ Int.unsigned (Int.modu i j) ≤ Int.unsigned j
    have hr : Int.unsigned (Int.modu i j) = zmod (Int.unsigned i) (Int.unsigned j) := by
      show Wrd.unsigned (Wrd.modu i j) = _
      unfold Wrd.modu
      rw [if_neg (by simpa using H0)]
      exact Wrd.unsigned_repr _ ⟨MOD0, _root_.Int.le_of_lt (_root_.Int.lt_of_lt_of_le MOD RANGE.2)⟩
    rw [hr]; omega
  intro v w u x y H H0 H1
  cases v <;> cases w <;> simp only [Val.modu] at H1 <;> (try cases H1)
  rename_i i j
  split at H1
  · cases H1
  cases H1
  rename_i E
  have E' : Int.eq j Int.zero = false := by simpa using E
  cases H0 <;> cases H <;> dsimp only [modu, ntop2] <;> (try rw [E']) <;>
    (try simp only [Bool.false_eq_true, if_false]) <;>
    first | exact vmatch_uns bc _ _ _ (UNS _ _ (ne_of_eq_false E')) | va_vmatch

def shrx (v w : aval) :=
  match v, w with
  | I i, I j => if Int.ltu j (Int.repr 31) then I (Int.shrx i j) else ntop
  | _, _ => ntop1 v

theorem shrx_sound :
    ∀ v w u x y, vmatch bc v x → vmatch bc w y → Val.shrx v w = some u → vmatch bc u (shrx x y) := by
  intro v w u x y H H0 H1
  cases v <;> cases w <;> simp only [Val.shrx] at H1 <;> (try cases H1)
  rename_i i j
  split at H1
  · rename_i LTU
    cases H1
    cases H <;> cases H0 <;> dsimp only [shrx, ntop1] <;> (try rw [LTU]) <;>
      (try simp only [if_true]) <;> va_vmatch
  · cases H1

/-! 64-bit integer operations -/

def shift_long (sem : int64 → int → int64) (v w : aval) :=
  match w with
  | I amount =>
      if Int.ltu amount Int64.iwordsize' then
        match v with
        | L i => L (sem i amount)
        | _ => ntop1 v
      else ntop1 v
  | _ => ntop1 v

theorem shift_long_sound :
    ∀ sem v w x y,
    vmatch bc v x → vmatch bc w y →
    vmatch bc (match v, w with
            | Vlong i, Vint j => if Int.ltu j Int64.iwordsize'
                                 then Vlong (sem i j) else Vundef
            | _, _ => Vundef)
           (shift_long sem x y) := by
  intro sem v w x y
  have DEFAULT :
      vmatch bc (match v, w with
              | Vlong i, Vint j => if Int.ltu j Int64.iwordsize'
                                   then Vlong (sem i j) else Vundef
              | _, _ => Vundef)
             (ntop1 x) := by
    cases v <;> cases w <;> dsimp only <;> (try split) <;> constructor
  intro H H0
  cases y with
  | I n =>
    cases LT : Int.ltu n Int64.iwordsize'
    · have e : shift_long sem x (I n) = ntop1 x := by
        dsimp only [shift_long]; rw [LT]; simp only [Bool.false_eq_true, if_false]
      rw [e]; exact DEFAULT
    · dsimp only [shift_long]; rw [LT]; simp only [if_true]
      cases x <;> first
        | (cases H; cases H0; dsimp only; rw [LT]; simp only [if_true]; exact vmatch_l)
        | exact DEFAULT
  | _ => exact DEFAULT

def shll := shift_long Int64.shl'

theorem shll_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.shll v w) (shll x y) :=
  shift_long_sound bc Int64.shl'

def shrl := shift_long Int64.shr'

theorem shrl_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.shrl v w) (shrl x y) :=
  shift_long_sound bc Int64.shr'

def shrlu := shift_long Int64.shru'

theorem shrlu_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.shrlu v w) (shrlu x y) :=
  shift_long_sound bc Int64.shru'

def andl := binop_long Int64.and

theorem andl_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.andl v w) (andl x y) :=
  binop_long_sound bc Int64.and

def orl := binop_long Int64.or

theorem orl_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.orl v w) (orl x y) :=
  binop_long_sound bc Int64.or

def xorl := binop_long Int64.xor

theorem xorl_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.xorl v w) (xorl x y) :=
  binop_long_sound bc Int64.xor

def notl := unop_long Int64.not

theorem notl_sound :
    ∀ v x, vmatch bc v x → vmatch bc (Val.notl v) (notl x) :=
  unop_long_sound bc Int64.not

def rotate_long (sem : int64 → int64 → int64) (v w : aval) :=
  match v, w with
  | L i, I amount => L (sem i (Int64.repr (Int.unsigned amount)))
  | _, _ => ntop1 v

theorem rotate_long_sound :
    ∀ sem v w x y,
    vmatch bc v x → vmatch bc w y →
    vmatch bc (match v, w with
            | Vlong i, Vint j => Vlong (sem i (Int64.repr (Int.unsigned j)))
            | _, _ => Vundef)
           (rotate_long sem x y) := by
  intro sem v w x y
  have DEFAULT :
      vmatch bc (match v, w with
              | Vlong i, Vint j => Vlong (sem i (Int64.repr (Int.unsigned j)))
              | _, _ => Vundef)
             (ntop1 x) := by
    cases v <;> cases w <;> dsimp only <;> constructor
  intro H H0
  cases x <;> first
    | (cases y <;> first
        | (cases H; cases H0; exact vmatch_l)
        | exact DEFAULT)
    | exact DEFAULT

def roll := rotate_long Int64.rol

theorem roll_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.roll v w) (roll x y) :=
  rotate_long_sound bc Int64.rol

def rorl := rotate_long Int64.ror

theorem rorl_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.rorl v w) (rorl x y) :=
  rotate_long_sound bc Int64.ror

def negl := unop_long Int64.neg

theorem negl_sound :
    ∀ v x, vmatch bc v x → vmatch bc (Val.negl v) (negl x) :=
  unop_long_sound bc Int64.neg

def addl (x y : aval) :=
  match x, y with
  | L i, L j => L (Int64.add i j)
  | Ptr p, L i | L i, Ptr p =>
      Ptr (if Archi.ptr64 then padd p (Ptrofs.of_int64 i) else poffset p)
  | Ptr p, _ | _, Ptr p => Ptr (poffset p)
  | Ifptr p, L i | L i, Ifptr p =>
      Ifptr (if Archi.ptr64 then padd p (Ptrofs.of_int64 i) else poffset p)
  | Ifptr p, Ifptr q => Ifptr (plub (poffset p) (poffset q))
  | Ifptr p, _ | _, Ifptr p => Ifptr (poffset p)
  | _, _ => ntop2 x y

theorem addl_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.addl v w) (addl x y) := by
  intro v w x y H H0
  cases H <;> cases H0 <;> dsimp only [Val.addl, addl, ntop2, Archi.ptr64] <;>
    (try simp only [↓reduceIte]) <;>
    first
    | va_vmatch
    | exact vmatch_ptr (padd_sound bc _ _ _ _ ‹_›)
    | exact vmatch_ifptr_p (padd_sound bc _ _ _ _ ‹_›)
    | exact vmatch_ptr (poffset_sound bc _ _ _ _ ‹_›)
    | exact vmatch_ifptr_p (poffset_sound bc _ _ _ _ ‹_›)
    | exact vmatch_ifptr_p (pmatch_lub_l bc _ _ _ _ (poffset_sound bc _ _ _ _ ‹_›))
    | exact vmatch_ifptr_p (pmatch_lub_r bc _ _ _ _ (poffset_sound bc _ _ _ _ ‹_›))

def subl (v w : aval) :=
  match v, w with
  | L i1, L i2 => L (Int64.sub i1 i2)
  | Ptr p, L i =>
      if Archi.ptr64 then Ptr (psub p (Ptrofs.of_int64 i)) else Ifptr (poffset p)
  | Ptr p, _ => Ifptr (poffset p)
  | Ifptr p, L i =>
      if Archi.ptr64 then Ifptr (psub p (Ptrofs.of_int64 i))
      else Ifptr (plub (poffset p) (provenance w))
  | Ifptr p, _ => Ifptr (plub (poffset p) (provenance w))
  | _, _ => ntop2 v w

theorem subl_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.subl v w) (subl x y) := by
  intro v w x y H H0
  cases H <;> cases H0 <;> dsimp only [Val.subl, subl, ntop2, Archi.ptr64] <;>
    (try simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]) <;>
    (try split) <;>
    first
    | va_vmatch
    | exact vmatch_ptr (psub_sound bc _ _ _ _ ‹_›)
    | exact vmatch_ifptr_p (psub_sound bc _ _ _ _ ‹_›)
    | exact vmatch_ptr (poffset_sound bc _ _ _ _ ‹_›)
    | exact vmatch_ifptr_p (poffset_sound bc _ _ _ _ ‹_›)
    | exact vmatch_ifptr_p (pmatch_lub_l bc _ _ _ _ (poffset_sound bc _ _ _ _ ‹_›))
    | exact vmatch_ifptr_p (pmatch_lub_r bc _ _ _ _ (poffset_sound bc _ _ _ _ ‹_›))

def mull := binop_long Int64.mul

theorem mull_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.mull v w) (mull x y) :=
  binop_long_sound bc Int64.mul

def mullhs := binop_long Int64.mulhs

theorem mullhs_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.mullhs v w) (mullhs x y) :=
  binop_long_sound bc Int64.mulhs

def mullhu := binop_long Int64.mulhu

theorem mullhu_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.mullhu v w) (mullhu x y) :=
  binop_long_sound bc Int64.mulhu

def divls (v w : aval) :=
  match w, v with
  | L i2, L i1 =>
      if Int64.eq i2 Int64.zero
      || Int64.eq i1 (Int64.repr Int64.min_signed) && Int64.eq i2 Int64.mone
      then if va_strict () then Vbot else ntop
      else L (Int64.divs i1 i2)
  | _, _ => ntop2 v w

theorem divls_sound :
    ∀ v w u x y, vmatch bc v x → vmatch bc w y → Val.divls v w = some u → vmatch bc u (divls x y) := by
  intro v w u x y H H0 H1
  cases v <;> cases w <;> simp only [Val.divls] at H1 <;> (try cases H1)
  split at H1
  · cases H1
  · rename_i E
    cases H1
    cases H <;> cases H0 <;> dsimp only [divls, ntop2] <;> (try rw [if_neg E]) <;> va_vmatch

def divlu (v w : aval) :=
  match w, v with
  | L i2, L i1 =>
      if Int64.eq i2 Int64.zero
      then if va_strict () then Vbot else ntop
      else L (Int64.divu i1 i2)
  | _, _ => ntop2 v w

theorem divlu_sound :
    ∀ v w u x y, vmatch bc v x → vmatch bc w y → Val.divlu v w = some u → vmatch bc u (divlu x y) := by
  intro v w u x y H H0 H1
  cases v <;> cases w <;> simp only [Val.divlu] at H1 <;> (try cases H1)
  split at H1
  · cases H1
  · rename_i E
    cases H1
    cases H <;> cases H0 <;> dsimp only [divlu, ntop2] <;> (try rw [if_neg E]) <;> va_vmatch

def modls (v w : aval) :=
  match w, v with
  | L i2, L i1 =>
      if Int64.eq i2 Int64.zero
      || Int64.eq i1 (Int64.repr Int64.min_signed) && Int64.eq i2 Int64.mone
      then if va_strict () then Vbot else ntop
      else L (Int64.mods i1 i2)
  | _, _ => ntop2 v w

theorem modls_sound :
    ∀ v w u x y, vmatch bc v x → vmatch bc w y → Val.modls v w = some u → vmatch bc u (modls x y) := by
  intro v w u x y H H0 H1
  cases v <;> cases w <;> simp only [Val.modls] at H1 <;> (try cases H1)
  split at H1
  · cases H1
  · rename_i E
    cases H1
    cases H <;> cases H0 <;> dsimp only [modls, ntop2] <;> (try rw [if_neg E]) <;> va_vmatch

def modlu (v w : aval) :=
  match w, v with
  | L i2, L i1 =>
      if Int64.eq i2 Int64.zero
      then if va_strict () then Vbot else ntop
      else L (Int64.modu i1 i2)
  | _, _ => ntop2 v w

theorem modlu_sound :
    ∀ v w u x y, vmatch bc v x → vmatch bc w y → Val.modlu v w = some u → vmatch bc u (modlu x y) := by
  intro v w u x y H H0 H1
  cases v <;> cases w <;> simp only [Val.modlu] at H1 <;> (try cases H1)
  split at H1
  · cases H1
  · rename_i E
    cases H1
    cases H <;> cases H0 <;> dsimp only [modlu, ntop2] <;> (try rw [if_neg E]) <;> va_vmatch

def shrxl (v w : aval) :=
  match v, w with
  | L i, I j => if Int.ltu j (Int.repr 63) then L (Int64.shrx' i j) else ntop
  | _, _ => ntop1 v

theorem shrxl_sound :
    ∀ v w u x y, vmatch bc v x → vmatch bc w y → Val.shrxl v w = some u → vmatch bc u (shrxl x y) := by
  intro v w u x y H H0 H1
  cases v <;> cases w <;> simp only [Val.shrxl] at H1 <;> (try cases H1)
  split at H1
  · rename_i LTU
    cases H1
    cases H <;> cases H0 <;> dsimp only [shrxl, ntop1] <;> (try rw [LTU]) <;>
      (try simp only [if_true]) <;> va_vmatch
  · cases H1

def rolml (x : aval) (amount : int) (mask : int64) :=
  andl (roll x (I amount)) (L mask)

theorem rolml_sound :
    ∀ v x amount mask,
    vmatch bc v x → vmatch bc (Val.rolml v amount mask) (rolml x amount mask) := by
  intro v x amount mask H
  have e : Val.rolml v amount mask = Val.andl (Val.roll v (Vint amount)) (Vlong mask) := by
    cases v <;> rfl
  rw [e]
  exact andl_sound bc _ _ _ _ (roll_sound bc _ _ _ _ H vmatch_i) vmatch_l

/-! Pointer operations -/

def offset_ptr (v : aval) (n : ptrofs) :=
  match v with
  | Ptr p => Ptr (padd p n)
  | Ifptr p => Ifptr (padd p n)
  | _ => ntop1 v

theorem offset_ptr_sound :
    ∀ v x n, vmatch bc v x → vmatch bc (Val.offset_ptr v n) (offset_ptr x n) := by
  intro v x n H
  cases H <;> dsimp only [Val.offset_ptr, offset_ptr, ntop1] <;>
    first
    | va_vmatch
    | exact vmatch_ptr (padd_sound bc _ _ _ _ ‹_›)
    | exact vmatch_ifptr_p (padd_sound bc _ _ _ _ ‹_›)

/-! Floating-point arithmetic operations -/

def negf := unop_float Float.neg

theorem negf_sound :
    ∀ v x, vmatch bc v x → vmatch bc (Val.negf v) (negf x) :=
  unop_float_sound bc Float.neg

def absf := unop_float Float.abs

theorem absf_sound :
    ∀ v x, vmatch bc v x → vmatch bc (Val.absf v) (absf x) :=
  unop_float_sound bc Float.abs

def addf := binop_float Float.add

theorem addf_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.addf v w) (addf x y) :=
  binop_float_sound bc Float.add

def subf := binop_float Float.sub

theorem subf_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.subf v w) (subf x y) :=
  binop_float_sound bc Float.sub

def mulf := binop_float Float.mul

theorem mulf_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.mulf v w) (mulf x y) :=
  binop_float_sound bc Float.mul

def divf := binop_float Float.div

theorem divf_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.divf v w) (divf x y) :=
  binop_float_sound bc Float.div

def negfs := unop_single Float32.neg

theorem negfs_sound :
    ∀ v x, vmatch bc v x → vmatch bc (Val.negfs v) (negfs x) :=
  unop_single_sound bc Float32.neg

def absfs := unop_single Float32.abs

theorem absfs_sound :
    ∀ v x, vmatch bc v x → vmatch bc (Val.absfs v) (absfs x) :=
  unop_single_sound bc Float32.abs

def addfs := binop_single Float32.add

theorem addfs_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.addfs v w) (addfs x y) :=
  binop_single_sound bc Float32.add

def subfs := binop_single Float32.sub

theorem subfs_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.subfs v w) (subfs x y) :=
  binop_single_sound bc Float32.sub

def mulfs := binop_single Float32.mul

theorem mulfs_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.mulfs v w) (mulfs x y) :=
  binop_single_sound bc Float32.mul

def divfs := binop_single Float32.div

theorem divfs_sound :
    ∀ v x w y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.divfs v w) (divfs x y) :=
  binop_single_sound bc Float32.div

/-! Conversions -/

def zero_ext (nbits : Int) (v : aval) :=
  match v with
  | I i => I (Int.zero_ext nbits i)
  | IU i => IU (Int.zero_ext nbits i)
  | Uns p n => uns p (min n nbits)
  | _ => uns (provenance v) nbits

theorem zero_ext_sound :
    ∀ nbits v x, vmatch bc v x → vmatch bc (Val.zero_ext nbits v) (zero_ext nbits x) := by
  have DFL : ∀ nbits i, is_uns nbits (Int.zero_ext nbits i) := by
    intro nbits i m hm hm'
    rw [Int.bits_zero_ext _ _ _ hm.1, if_neg (by omega)]
  intro nbits v x H
  cases H <;> dsimp only [Val.zero_ext, zero_ext]
  case vmatch_Uns p i n h1 h2 =>
    apply vmatch_uns; intro m hm hm'
    rw [Int.bits_zero_ext _ _ _ hm.1]
    split
    · exact h2 m hm (by have := _root_.Int.min_le_left n nbits; omega)
    · rfl
  all_goals first | va_vmatch | exact vmatch_uns bc _ _ _ (DFL _ _)

def sign_ext (nbits : Int) (v : aval) :=
  if nbits ≤ 0 then Uns (provenance v) 0 else
  match v with
  | I i => I (Int.sign_ext nbits i)
  | IU i => IU (Int.sign_ext nbits i)
  | Uns p n => if n < nbits then Uns p n else sgn p nbits
  | Sgn p n => sgn p (min n nbits)
  | _ => sgn (provenance v) nbits

theorem sign_ext_sound :
    ∀ nbits v x, vmatch bc v x → vmatch bc (Val.sign_ext nbits v) (sign_ext nbits x) := by
  have DFL : ∀ p nbits i, 0 < nbits → vmatch bc (Vint (Int.sign_ext nbits i)) (sgn p nbits) := by
    intro p nbits i h
    exact vmatch_sgn bc _ _ _ (is_sign_ext_sgn _ _ _ h h (Or.inr (Int.le_refl _)))
  intro nbits v x H
  unfold sign_ext
  by_cases hn : nbits ≤ 0
  · rw [if_pos hn]
    cases v <;> dsimp only [Val.sign_ext] <;> first
      | exact vmatch_Uns_undef
      | (apply vmatch_Uns (Int.le_refl _)
         rw [Int.sign_ext_below _ _ hn]; intro m _ _; exact Int.bits_zero _)
  · rw [if_neg hn]
    cases H <;> dsimp only [Val.sign_ext]
    case vmatch_Uns p i n h1 h2 =>
      split
      · exact vmatch_Uns h1 (is_sign_ext_uns _ _ _ ⟨h1, by omega⟩ h2)
      · exact DFL _ _ _ (by omega)
    case vmatch_Uns_undef p n =>
      split
      · exact vmatch_Uns_undef
      · exact vmatch_sgn_undef bc _ _
    case vmatch_Sgn p i n h1 h2 =>
      apply vmatch_sgn; apply is_sign_ext_sgn _ _ _ (by omega)
        (by have := _root_.Int.min_def n nbits; split at this <;> omega)
      by_cases h : n ≤ nbits
      · left; rw [_root_.Int.min_eq_left h]; exact h2
      · right; rw [_root_.Int.min_eq_right (by omega)]; exact Int.le_refl _
    all_goals first | va_vmatch | exact DFL _ _ _ (by omega)

def zero_ext_l (s : Int) := unop_long (Int64.zero_ext s)

theorem zero_ext_l_sound :
    ∀ s v x, vmatch bc v x → vmatch bc (Val.zero_ext_l s v) (zero_ext_l s x) := by
  intro s; exact unop_long_sound bc (Int64.zero_ext s)

def sign_ext_l (s : Int) := unop_long (Int64.sign_ext s)

theorem sign_ext_l_sound :
    ∀ s v x, vmatch bc v x → vmatch bc (Val.sign_ext_l s v) (sign_ext_l s x) := by
  intro s; exact unop_long_sound bc (Int64.sign_ext s)

def longofint (v : aval) :=
  match v with
  | I i => L (Int64.repr (Int.signed i))
  | _ => ntop1 v

theorem longofint_sound :
    ∀ v x, vmatch bc v x → vmatch bc (Val.longofint v) (longofint x) := by
  intro v x H; cases H <;> dsimp only [Val.longofint, longofint, ntop1] <;> va_vmatch

def longofintu (v : aval) :=
  match v with
  | I i => L (Int64.repr (Int.unsigned i))
  | _ => ntop1 v

theorem longofintu_sound :
    ∀ v x, vmatch bc v x → vmatch bc (Val.longofintu v) (longofintu x) := by
  intro v x H; cases H <;> dsimp only [Val.longofintu, longofintu, ntop1] <;> va_vmatch

def singleoffloat (v : aval) :=
  match v with
  | F f => FS (Float.to_single f)
  | _   => ntop1 v

theorem singleoffloat_sound :
    ∀ v x, vmatch bc v x → vmatch bc (Val.singleoffloat v) (singleoffloat x) := by
  intro v x H; cases H <;> dsimp only [Val.singleoffloat, singleoffloat, ntop1] <;> va_vmatch

def floatofsingle (v : aval) :=
  match v with
  | FS f => F (Float.of_single f)
  | _   => ntop1 v

theorem floatofsingle_sound :
    ∀ v x, vmatch bc v x → vmatch bc (Val.floatofsingle v) (floatofsingle x) := by
  intro v x H; cases H <;> dsimp only [Val.floatofsingle, floatofsingle, ntop1] <;> va_vmatch

def intoffloat (x : aval) :=
  match x with
  | F f =>
      match Float.to_int f with
      | some i => I i
      | none => if va_strict () then Vbot else ntop
  | _ => ntop1 x

theorem intoffloat_sound :
    ∀ v x w, vmatch bc v x → Val.intoffloat v = some w → vmatch bc w (intoffloat x) := by
  intro v x w H H0
  cases v <;> simp only [Val.intoffloat] at H0 <;> (try cases H0)
  rename_i f
  cases E : Float.to_int f with
  | none => rw [E] at H0; cases H0
  | some i =>
    rw [E] at H0; cases H0
    cases H <;> dsimp only [intoffloat, ntop1] <;> (try rw [E]) <;> va_vmatch

def intuoffloat (x : aval) :=
  match x with
  | F f =>
      match Float.to_intu f with
      | some i => I i
      | none => if va_strict () then Vbot else ntop
  | _ => ntop1 x

theorem intuoffloat_sound :
    ∀ v x w, vmatch bc v x → Val.intuoffloat v = some w → vmatch bc w (intuoffloat x) := by
  intro v x w H H0
  cases v <;> simp only [Val.intuoffloat] at H0 <;> (try cases H0)
  rename_i f
  cases E : Float.to_intu f with
  | none => rw [E] at H0; cases H0
  | some i =>
    rw [E] at H0; cases H0
    cases H <;> dsimp only [intuoffloat, ntop1] <;> (try rw [E]) <;> va_vmatch

def floatofint (x : aval) :=
  match x with
  | I i => F (Float.of_int i)
  | _   => ntop1 x

theorem floatofint_sound :
    ∀ v x w, vmatch bc v x → Val.floatofint v = some w → vmatch bc w (floatofint x) := by
  intro v x w H H0
  cases v <;> simp only [Val.floatofint] at H0 <;> (try cases H0)
  cases H <;> dsimp only [floatofint, ntop1] <;> va_vmatch

def floatofintu (x : aval) :=
  match x with
  | I i => F (Float.of_intu i)
  | _   => ntop1 x

theorem floatofintu_sound :
    ∀ v x w, vmatch bc v x → Val.floatofintu v = some w → vmatch bc w (floatofintu x) := by
  intro v x w H H0
  cases v <;> simp only [Val.floatofintu] at H0 <;> (try cases H0)
  cases H <;> dsimp only [floatofintu, ntop1] <;> va_vmatch

def intofsingle (x : aval) :=
  match x with
  | FS f =>
      match Float32.to_int f with
      | some i => I i
      | none => if va_strict () then Vbot else ntop
  | _ => ntop1 x

theorem intofsingle_sound :
    ∀ v x w, vmatch bc v x → Val.intofsingle v = some w → vmatch bc w (intofsingle x) := by
  intro v x w H H0
  cases v <;> simp only [Val.intofsingle] at H0 <;> (try cases H0)
  rename_i f
  cases E : Float32.to_int f with
  | none => rw [E] at H0; cases H0
  | some i =>
    rw [E] at H0; cases H0
    cases H <;> dsimp only [intofsingle, ntop1] <;> (try rw [E]) <;> va_vmatch

def intuofsingle (x : aval) :=
  match x with
  | FS f =>
      match Float32.to_intu f with
      | some i => I i
      | none => if va_strict () then Vbot else ntop
  | _ => ntop1 x

theorem intuofsingle_sound :
    ∀ v x w, vmatch bc v x → Val.intuofsingle v = some w → vmatch bc w (intuofsingle x) := by
  intro v x w H H0
  cases v <;> simp only [Val.intuofsingle] at H0 <;> (try cases H0)
  rename_i f
  cases E : Float32.to_intu f with
  | none => rw [E] at H0; cases H0
  | some i =>
    rw [E] at H0; cases H0
    cases H <;> dsimp only [intuofsingle, ntop1] <;> (try rw [E]) <;> va_vmatch

def singleofint (x : aval) :=
  match x with
  | I i => FS (Float32.of_int i)
  | _   => ntop1 x

theorem singleofint_sound :
    ∀ v x w, vmatch bc v x → Val.singleofint v = some w → vmatch bc w (singleofint x) := by
  intro v x w H H0
  cases v <;> simp only [Val.singleofint] at H0 <;> (try cases H0)
  cases H <;> dsimp only [singleofint, ntop1] <;> va_vmatch

def singleofintu (x : aval) :=
  match x with
  | I i => FS (Float32.of_intu i)
  | _   => ntop1 x

theorem singleofintu_sound :
    ∀ v x w, vmatch bc v x → Val.singleofintu v = some w → vmatch bc w (singleofintu x) := by
  intro v x w H H0
  cases v <;> simp only [Val.singleofintu] at H0 <;> (try cases H0)
  cases H <;> dsimp only [singleofintu, ntop1] <;> va_vmatch

def longoffloat (x : aval) :=
  match x with
  | F f =>
      match Float.to_long f with
      | some i => L i
      | none => if va_strict () then Vbot else ntop
  | _ => ntop1 x

theorem longoffloat_sound :
    ∀ v x w, vmatch bc v x → Val.longoffloat v = some w → vmatch bc w (longoffloat x) := by
  intro v x w H H0
  cases v <;> simp only [Val.longoffloat] at H0 <;> (try cases H0)
  rename_i f
  cases E : Float.to_long f with
  | none => rw [E] at H0; cases H0
  | some i =>
    rw [E] at H0; cases H0
    cases H <;> dsimp only [longoffloat, ntop1] <;> (try rw [E]) <;> va_vmatch

def longuoffloat (x : aval) :=
  match x with
  | F f =>
      match Float.to_longu f with
      | some i => L i
      | none => if va_strict () then Vbot else ntop
  | _ => ntop1 x

theorem longuoffloat_sound :
    ∀ v x w, vmatch bc v x → Val.longuoffloat v = some w → vmatch bc w (longuoffloat x) := by
  intro v x w H H0
  cases v <;> simp only [Val.longuoffloat] at H0 <;> (try cases H0)
  rename_i f
  cases E : Float.to_longu f with
  | none => rw [E] at H0; cases H0
  | some i =>
    rw [E] at H0; cases H0
    cases H <;> dsimp only [longuoffloat, ntop1] <;> (try rw [E]) <;> va_vmatch

def floatoflong (x : aval) :=
  match x with
  | L i => F (Float.of_long i)
  | _   => ntop1 x

theorem floatoflong_sound :
    ∀ v x w, vmatch bc v x → Val.floatoflong v = some w → vmatch bc w (floatoflong x) := by
  intro v x w H H0
  cases v <;> simp only [Val.floatoflong] at H0 <;> (try cases H0)
  cases H <;> dsimp only [floatoflong, ntop1] <;> va_vmatch

def floatoflongu (x : aval) :=
  match x with
  | L i => F (Float.of_longu i)
  | _   => ntop1 x

theorem floatoflongu_sound :
    ∀ v x w, vmatch bc v x → Val.floatoflongu v = some w → vmatch bc w (floatoflongu x) := by
  intro v x w H H0
  cases v <;> simp only [Val.floatoflongu] at H0 <;> (try cases H0)
  cases H <;> dsimp only [floatoflongu, ntop1] <;> va_vmatch

def longofsingle (x : aval) :=
  match x with
  | FS f =>
      match Float32.to_long f with
      | some i => L i
      | none => if va_strict () then Vbot else ntop
  | _ => ntop1 x

theorem longofsingle_sound :
    ∀ v x w, vmatch bc v x → Val.longofsingle v = some w → vmatch bc w (longofsingle x) := by
  intro v x w H H0
  cases v <;> simp only [Val.longofsingle] at H0 <;> (try cases H0)
  rename_i f
  cases E : Float32.to_long f with
  | none => rw [E] at H0; cases H0
  | some i =>
    rw [E] at H0; cases H0
    cases H <;> dsimp only [longofsingle, ntop1] <;> (try rw [E]) <;> va_vmatch

def longuofsingle (x : aval) :=
  match x with
  | FS f =>
      match Float32.to_longu f with
      | some i => L i
      | none => if va_strict () then Vbot else ntop
  | _ => ntop1 x

theorem longuofsingle_sound :
    ∀ v x w, vmatch bc v x → Val.longuofsingle v = some w → vmatch bc w (longuofsingle x) := by
  intro v x w H H0
  cases v <;> simp only [Val.longuofsingle] at H0 <;> (try cases H0)
  rename_i f
  cases E : Float32.to_longu f with
  | none => rw [E] at H0; cases H0
  | some i =>
    rw [E] at H0; cases H0
    cases H <;> dsimp only [longuofsingle, ntop1] <;> (try rw [E]) <;> va_vmatch

def singleoflong (x : aval) :=
  match x with
  | L i => FS (Float32.of_long i)
  | _   => ntop1 x

theorem singleoflong_sound :
    ∀ v x w, vmatch bc v x → Val.singleoflong v = some w → vmatch bc w (singleoflong x) := by
  intro v x w H H0
  cases v <;> simp only [Val.singleoflong] at H0 <;> (try cases H0)
  cases H <;> dsimp only [singleoflong, ntop1] <;> va_vmatch

def singleoflongu (x : aval) :=
  match x with
  | L i => FS (Float32.of_longu i)
  | _   => ntop1 x

theorem singleoflongu_sound :
    ∀ v x w, vmatch bc v x → Val.singleoflongu v = some w → vmatch bc w (singleoflongu x) := by
  intro v x w H H0
  cases v <;> simp only [Val.singleoflongu] at H0 <;> (try cases H0)
  cases H <;> dsimp only [singleoflongu, ntop1] <;> va_vmatch

def floatofwords (x y : aval) :=
  match x, y with
  | I i, I j => F (Float.from_words i j)
  | _, _     => ntop2 x y

theorem floatofwords_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.floatofwords v w) (floatofwords x y) := by
  intro v w x y H H0
  cases H <;> cases H0 <;> dsimp only [Val.floatofwords, floatofwords, ntop2] <;> va_vmatch

def longofwords (x y : aval) :=
  match y, x with
  | I j, I i => L (Int64.ofwords i j)
  | _, _     => ntop2 x y

theorem longofwords_sound :
    ∀ v w x y, vmatch bc v x → vmatch bc w y → vmatch bc (Val.longofwords v w) (longofwords x y) := by
  intro v w x y H H0
  cases H0 <;> cases H <;> dsimp only [Val.longofwords, longofwords, ntop2] <;> va_vmatch

def loword (x : aval) :=
  match x with
  | L i => I (Int64.loword i)
  | _   => ntop1 x

theorem loword_sound : ∀ v x, vmatch bc v x → vmatch bc (Val.loword v) (loword x) := by
  intro v x H; cases H <;> dsimp only [Val.loword, loword, ntop1] <;> va_vmatch

def hiword (x : aval) :=
  match x with
  | L i => I (Int64.hiword i)
  | _   => ntop1 x

theorem hiword_sound : ∀ v x, vmatch bc v x → vmatch bc (Val.hiword v) (hiword x) := by
  intro v x H; cases H <;> dsimp only [Val.hiword, hiword, ntop1] <;> va_vmatch

/-! Comparisons and variation intervals -/

def cmp_intv (c : comparison) (i : Int × Int) (n : Int) : abool :=
  let (lo, hi) := i
  match c with
  | Ceq => if decide (n < lo) || decide (hi < n) then Maybe false else Btop
  | Cne => if decide (n < lo) || decide (hi < n) then Maybe true else Btop
  | Clt => if hi < n then Maybe true else if n ≤ lo then Maybe false else Btop
  | Cle => if hi ≤ n then Maybe true else if n < lo then Maybe false else Btop
  | Cgt => if n < lo then Maybe true else if hi ≤ n then Maybe false else Btop
  | Cge => if n ≤ lo then Maybe true else if hi < n then Maybe false else Btop

def zcmp (c : comparison) (n1 n2 : Int) : Bool :=
  match c with
  | Ceq => decide (n1 = n2)
  | Cne => !(decide (n1 = n2))
  | Clt => decide (n1 < n2)
  | Cle => decide (n1 ≤ n2)
  | Cgt => decide (n2 < n1)
  | Cge => decide (n2 ≤ n1)

theorem zcmp_intv_sound :
    ∀ c i x n,
    i.1 ≤ x ∧ x ≤ i.2 →
    cmatch (some (zcmp c x n)) (cmp_intv c i n) := by
  intro c i x n R
  rcases i with ⟨lo, hi⟩
  simp only at R
  cases c <;> dsimp only [cmp_intv, zcmp] <;> (repeat' split) <;>
    (try simp only [Bool.or_eq_true, decide_eq_true_eq] at *) <;>
    first
    | exact cmatch_top
    | (rw [decide_eq_false (by omega)]; constructor)
    | (rw [decide_eq_true (by omega)]; constructor)

theorem cmp_intv_None :
    ∀ c i n, cmatch none (cmp_intv c i n) := by
  intro c i n
  rcases i with ⟨lo, hi⟩
  cases c <;> dsimp only [cmp_intv] <;> (repeat' split) <;> constructor

theorem cmp_intv_different_blocks :
    ∀ c i n, cmatch (Val.cmp_different_blocks c) (cmp_intv c i n) := by
  intro c i n
  rcases i with ⟨lo, hi⟩
  cases c <;> dsimp only [cmp_intv, Val.cmp_different_blocks] <;> (repeat' split) <;> constructor

theorem cmp_intv_different_blocks_2 :
    ∀ c i n, cmatch (Val.cmp_different_blocks c) (cmp_intv (swap_comparison c) i n) := by
  intro c i n
  rcases i with ⟨lo, hi⟩
  cases c <;> dsimp only [cmp_intv, Val.cmp_different_blocks, swap_comparison] <;>
    (repeat' split) <;> constructor

def uintv (v : aval) : Int × Int :=
  match v with
  | I n => (Int.unsigned n, Int.unsigned n)
  | Uns _ n => if n < Int.zwordsize then (0, two_p n - 1) else (0, Int.max_unsigned)
  | _ => (0, Int.max_unsigned)

theorem uintv_sound :
    ∀ n v, vmatch bc (Vint n) v → (uintv v).1 ≤ Int.unsigned n ∧ Int.unsigned n ≤ (uintv v).2 := by
  intro n v H
  cases H <;> dsimp only [uintv] <;> first | exact Int.unsigned_range_2 _ | skip
  · exact ⟨Int.le_refl _, Int.le_refl _⟩
  · rename_i n0 h1 h2
    split
    · rename_i hn
      rw [is_uns_zero_ext] at h2
      rw [← h2, Int.zero_ext_mod _ _ ⟨h1, hn⟩]
      have := two_p_gt_ZERO n0 h1
      have := Int.fmod_lt_of_pos (Int.unsigned n) this
      have := Int.fmod_nonneg_of_pos (Int.unsigned n) (by omega : 0 < two_p n0)
      exact ⟨this, by unfold zmod; omega⟩
    · exact Int.unsigned_range_2 _

-- Lean: `Int.cmpu` is `zcmp` on the unsigned values (Rocq: inline in `cmpu_intv_sound`).
private theorem cmpu_zcmp (c : comparison) (x y : int) :
    Int.cmpu c x y = zcmp c (Int.unsigned x) (Int.unsigned y) := by
  have hu : (Int.unsigned x = Int.unsigned y) ↔ x = y :=
    ⟨fun h => by rw [← Int.repr_unsigned x, h, Int.repr_unsigned], fun h => h ▸ rfl⟩
  cases c <;> simp only [Int.cmpu, Wrd.cmpu, zcmp, Wrd.eq, Wrd.ltu, hu,
    ← decide_not, _root_.Int.not_lt] <;> first | rfl | (by_cases h : x = y <;> simp [h])

theorem cmpu_intv_sound :
    ∀ valid c n1 v1 n2,
    vmatch bc (Vint n1) v1 →
    cmatch (Val.cmpu_bool valid c (Vint n1) (Vint n2)) (cmp_intv c (uintv v1) (Int.unsigned n2)) := by
  intro valid c n1 v1 n2 H
  show cmatch (some (Int.cmpu c n1 n2)) _
  rw [cmpu_zcmp]
  exact zcmp_intv_sound _ _ _ _ (uintv_sound bc _ _ H)

theorem cmpu_intv_sound_2 :
    ∀ valid c n1 v1 n2,
    vmatch bc (Vint n1) v1 →
    cmatch (Val.cmpu_bool valid c (Vint n2) (Vint n1))
      (cmp_intv (swap_comparison c) (uintv v1) (Int.unsigned n2)) := by
  intro valid c n1 v1 n2 H
  rw [← Val.swap_cmpu_bool]; exact cmpu_intv_sound bc _ _ _ _ _ H

def sintv (v : aval) : Int × Int :=
  match v with
  | I n => (Int.signed n, Int.signed n)
  | Uns _ n =>
      if n < Int.zwordsize then (0, two_p n - 1) else (Int.min_signed, Int.max_signed)
  | Sgn _ n =>
      if n < Int.zwordsize
      then (let x := two_p (n - 1); (-x, x - 1))
      else (Int.min_signed, Int.max_signed)
  | _ => (Int.min_signed, Int.max_signed)

theorem sintv_sound :
    ∀ n v, vmatch bc (Vint n) v → (sintv v).1 ≤ Int.signed n ∧ Int.signed n ≤ (sintv v).2 := by
  intro n v H
  cases H <;> dsimp only [sintv] <;> first | exact Int.signed_range _ | skip
  · exact ⟨Int.le_refl _, Int.le_refl _⟩
  · rename_i n0 h1 h2
    split
    · rename_i hn
      rw [is_uns_zero_ext] at h2
      rw [← h2]
      have H : Int.unsigned (Int.zero_ext n0 n) = zmod (Int.unsigned n) (two_p n0) :=
        Int.zero_ext_mod _ _ ⟨h1, hn⟩
      have hp := two_p_gt_ZERO n0 h1
      have := Int.fmod_lt_of_pos (Int.unsigned n) hp
      have := Int.fmod_nonneg_of_pos (Int.unsigned n) hp
      have hh : two_p n0 ≤ Int.half_modulus := by
        rw [Int.half_modulus_power]; apply two_p_monotone; rw [zws] at *; omega
      have e : Int.signed (Int.zero_ext n0 n) = Int.unsigned (Int.zero_ext n0 n) := by
        apply Int.signed_eq_unsigned
        simp only [Int.max_signed, Wrd.max_signed, Int.half_modulus] at hh ⊢
        rw [H]; unfold zmod; omega
      rw [e, H]; unfold zmod; omega
    · exact Int.signed_range _
  · rename_i n0 h1 h2
    split
    · rename_i hn
      rw [is_sgn_sign_ext _ _ h1] at h2
      rw [← h2]
      have := Int.sign_ext_range n0 n ⟨h1, hn⟩
      simp only; omega
    · exact Int.signed_range _

-- Lean: `Int.cmp` is `zcmp` on the signed values (Rocq: inline in `cmp_intv_sound`).
private theorem cmp_zcmp (c : comparison) (x y : int) :
    Int.cmp c x y = zcmp c (Int.signed x) (Int.signed y) := by
  have hu : (Int.signed x = Int.signed y) ↔ x = y :=
    ⟨fun h => by rw [← Int.repr_signed x, h, Int.repr_signed], fun h => h ▸ rfl⟩
  cases c <;> simp only [Int.cmp, Wrd.cmp, zcmp, Wrd.eq, Wrd.lt, hu,
    ← decide_not, _root_.Int.not_lt] <;> first | rfl | (by_cases h : x = y <;> simp [h])

theorem cmp_intv_sound :
    ∀ c n1 v1 n2,
    vmatch bc (Vint n1) v1 →
    cmatch (Val.cmp_bool c (Vint n1) (Vint n2)) (cmp_intv c (sintv v1) (Int.signed n2)) := by
  intro c n1 v1 n2 H
  show cmatch (some (Int.cmp c n1 n2)) _
  rw [cmp_zcmp]
  exact zcmp_intv_sound _ _ _ _ (sintv_sound bc _ _ H)

theorem cmp_intv_sound_2 :
    ∀ c n1 v1 n2,
    vmatch bc (Vint n1) v1 →
    cmatch (Val.cmp_bool c (Vint n2) (Vint n1)) (cmp_intv (swap_comparison c) (sintv v1) (Int.signed n2)) := by
  intro c n1 v1 n2 H
  rw [← Val.swap_cmp_bool]; exact cmp_intv_sound bc _ _ _ _ H

/-! Comparisons -/

def cmpu_bool (c : comparison) (v w : aval) : abool :=
  match v, w with
  | I i1, I i2 => Just (Int.cmpu c i1 i2)
  | I i1, IU i2 | IU i1, I i2 | IU i1, IU i2 => Maybe (Int.cmpu c i1 i2)
  | Ptr _, I i => if Int.eq i Int.zero then cmp_different_blocks c else Btop
  | I i, Ptr _ => if Int.eq i Int.zero then cmp_different_blocks c else Btop
  | Ptr p1, Ptr p2 => pcmp c p1 p2
  | _, I i | _, IU i => cmp_intv c (uintv v) (Int.unsigned i)
  | I i, _ | IU i, _ => cmp_intv (swap_comparison c) (uintv w) (Int.unsigned i)
  | _, _ => Btop

theorem cmpu_bool_sound :
    ∀ valid c v w x y, vmatch bc v x → vmatch bc w y →
    cmatch (Val.cmpu_bool valid c v w) (cmpu_bool c x y) := by
  intro valid c v w x y H H0
  -- x86-64: comparisons between a pointer and an integer, or two pointers, are `None`.
  cases H <;> cases H0 <;> dsimp only [cmpu_bool] <;>
    simp only [Val.cmpu_bool, Archi.ptr64, ↓reduceIte] <;>
    first
    | exact cmatch_top
    | exact cmatch_none
    | exact cmatch_just
    | exact cmatch_maybe_some
    | exact cmp_intv_None _ _ _
    | exact cmpu_intv_sound bc valid _ _ _ _ (by constructor <;> assumption)
    | exact cmpu_intv_sound_2 bc valid _ _ _ _ (by constructor <;> assumption)
    | (split <;> first | exact cmp_different_blocks_none _ | exact cmatch_top)
    | exact pcmp_none _ _ _
    | exact cmatch_maybe_none

def cmp_bool (c : comparison) (v w : aval) : abool :=
  match v, w with
  | I i1, I i2 => Just (Int.cmp c i1 i2)
  | I i1, IU i2 | IU i1, I i2 | IU i1, IU i2 => Maybe (Int.cmp c i1 i2)
  | _, I i | _, IU i => cmp_intv c (sintv v) (Int.signed i)
  | I i, _ | IU i, _ => cmp_intv (swap_comparison c) (sintv w) (Int.signed i)
  | _, _ => Btop

theorem cmp_bool_sound :
    ∀ c v w x y, vmatch bc v x → vmatch bc w y → cmatch (Val.cmp_bool c v w) (cmp_bool c x y) := by
  intro c v w x y H H0
  cases H <;> cases H0 <;> dsimp only [cmp_bool] <;> simp only [Val.cmp_bool] <;>
    first
    | exact cmatch_top
    | exact cmatch_none
    | exact cmatch_just
    | exact cmatch_maybe_some
    | exact cmp_intv_None _ _ _
    | exact cmp_intv_sound bc _ _ _ _ (by constructor <;> assumption)
    | exact cmp_intv_sound_2 bc _ _ _ _ (by constructor <;> assumption)
    | exact cmatch_maybe_none

def cmplu_bool (c : comparison) (v w : aval) : abool :=
  match v, w with
  | L i1, L i2 => Just (Int64.cmpu c i1 i2)
  | Ptr _, L i => if Int64.eq i Int64.zero then cmp_different_blocks c else Btop
  | L i, Ptr _ => if Int64.eq i Int64.zero then cmp_different_blocks c else Btop
  | Ptr p1, Ptr p2 => pcmp c p1 p2
  | _, _ => Btop

theorem cmplu_bool_sound :
    ∀ valid c v w x y, vmatch bc v x → vmatch bc w y →
    cmatch (Val.cmplu_bool valid c v w) (cmplu_bool c x y) := by
  intro valid c v w x y H H0
  have IP : ∀ i b ofs,
      cmatch (Val.cmplu_bool valid c (Vlong i) (Vptr b ofs)) (cmp_different_blocks c) := by
    intro i b ofs
    simp only [Val.cmplu_bool, Archi.ptr64, Bool.not_true, Bool.false_eq_true, if_false]
    split
    · exact cmp_different_blocks_sound c
    · exact cmp_different_blocks_none c
  have PI : ∀ i b ofs,
      cmatch (Val.cmplu_bool valid c (Vptr b ofs) (Vlong i)) (cmp_different_blocks c) := by
    intro i b ofs
    simp only [Val.cmplu_bool, Archi.ptr64, Bool.not_true, Bool.false_eq_true, if_false]
    split
    · exact cmp_different_blocks_sound c
    · exact cmp_different_blocks_none c
  cases H <;> cases H0 <;> dsimp only [cmplu_bool] <;>
    first
    | exact cmatch_top
    | exact pcmp_sound_64 bc _ _ _ _ _ _ _ _ ‹_› ‹_›
    | (split
       · first | exact IP _ _ _ | exact PI _ _ _
       · exact cmatch_top)
    | (simp only [Val.cmplu_bool]; first
        | exact cmatch_just
        | exact cmatch_none
        | (split <;> first | exact cmp_different_blocks_none _ | exact cmatch_top)
        | exact pcmp_none _ _ _)

def cmpl_bool (c : comparison) (v w : aval) : abool :=
  match v, w with
  | L i1, L i2 => Just (Int64.cmp c i1 i2)
  | _, _ => Btop

theorem cmpl_bool_sound :
    ∀ c v w x y, vmatch bc v x → vmatch bc w y → cmatch (Val.cmpl_bool c v w) (cmpl_bool c x y) := by
  intro c v w x y H H0
  cases H <;> cases H0 <;> dsimp only [cmpl_bool] <;>
    first | exact cmatch_top | exact cmatch_just

def cmpf_bool (c : comparison) (v w : aval) : abool :=
  match v, w with
  | F f1, F f2 => Just (Float.cmp c f1 f2)
  | _, _ => Btop

theorem cmpf_bool_sound :
    ∀ c v w x y, vmatch bc v x → vmatch bc w y → cmatch (Val.cmpf_bool c v w) (cmpf_bool c x y) := by
  intro c v w x y H H0
  cases H <;> cases H0 <;> dsimp only [cmpf_bool] <;>
    first | exact cmatch_top | exact cmatch_just

def cmpfs_bool (c : comparison) (v w : aval) : abool :=
  match v, w with
  | FS f1, FS f2 => Just (Float32.cmp c f1 f2)
  | _, _ => Btop

theorem cmpfs_bool_sound :
    ∀ c v w x y, vmatch bc v x → vmatch bc w y → cmatch (Val.cmpfs_bool c v w) (cmpfs_bool c x y) := by
  intro c v w x y H H0
  cases H <;> cases H0 <;> dsimp only [cmpfs_bool] <;>
    first | exact cmatch_top | exact cmatch_just

def maskzero (x : aval) (mask : int) : abool :=
  match x with
  | I i => Just (Int.eq (Int.and i mask) Int.zero)
  | IU i => Maybe (Int.eq (Int.and i mask) Int.zero)
  | Uns _p n => if Int.eq (Int.zero_ext n mask) Int.zero then Maybe true else Btop
  | _ => Btop

theorem maskzero_sound :
    ∀ mask v x,
    vmatch bc v x →
    cmatch (Val.maskzero_bool v mask) (maskzero x mask) := by
  intro mask v x H
  cases H <;> dsimp only [Val.maskzero_bool, maskzero]
  case vmatch_Uns p i n h1 h2 =>
    split
    · rename_i E
      have E' : Int.zero_ext n mask = Int.zero := by
        have := Int.eq_spec (Int.zero_ext n mask) Int.zero; rw [E] at this; exact this
      have : Int.and i mask = Int.zero := by
        apply Int.same_bits_eq; intro k hk
        rw [Int.bits_and _ _ _ hk, Int.bits_zero]
        by_cases hkn : k < n
        · have := congrArg (fun z => Int.testbit z k) E'
          simp only [Int.bits_zero_ext _ _ _ hk.1, if_pos hkn, Int.bits_zero] at this
          rw [this, Bool.and_false]
        · rw [h2 k hk (by omega), Bool.false_and]
      rw [this, Int.eq_true]; exact cmatch_maybe_some
    · exact cmatch_top
  case vmatch_Uns_undef p n =>
    split
    · exact cmatch_maybe_none
    · exact cmatch_top
  all_goals first
    | exact cmatch_top
    | exact cmatch_just
    | exact cmatch_maybe_some
    | exact cmatch_maybe_none

def of_optbool (ab : abool) : aval :=
  match ab with
  | Just b => I (if b then Int.one else Int.zero)
  | Maybe b => IU (if b then Int.one else Int.zero)
  | _ => Uns Pbot 1

theorem of_optbool_sound :
    ∀ ob ab, cmatch ob ab → vmatch bc (Val.of_optbool ob) (of_optbool ab) := by
  intro ob ab H
  cases H <;> dsimp only [Val.of_optbool, of_optbool]
  · exact vmatch_Uns_undef
  · rename_i b; cases b <;> exact vmatch_i
  · exact vmatch_iu_undef
  · rename_i b; cases b <;> exact vmatch_iu
  · cases ob with
    | none => exact vmatch_Uns_undef
    | some b =>
      cases b
      · apply vmatch_Uns (by omega); intro m _ _; exact Int.bits_zero _
      · apply vmatch_Uns (by omega); intro m _ hm; rw [Int.bits_one]; simp; omega

def resolve_branch (ab : abool) : Option Bool :=
  match ab with
  | Just b => some b
  | Maybe b => some b
  | _ => none

theorem resolve_branch_sound :
    ∀ b ab b',
    cmatch (some b) ab → resolve_branch ab = some b' → b' = b := by
  intro b ab b' H H0
  cases H <;> simp only [resolve_branch, Option.some.injEq] at H0 <;> first | exact H0.symm | cases H0

/-! Add the possibility that the result may be `Vundef`.
    Used for the `select` operation when the condition may be undefined. -/

def add_undef (x : aval) :=
  match x with
  | Vbot => ntop
  | I i => IU i
  | L _ | F _ | FS _ => ntop
  | _ => x

theorem add_undef_sound :
    ∀ v x, vmatch bc v x → vmatch bc v (add_undef x) := by
  intro v x H; cases H <;> dsimp only [add_undef, ntop] <;> first | va_vmatch | constructor <;> assumption

theorem add_undef_undef :
    ∀ x, vmatch bc Vundef (add_undef x) := by
  intro x; cases x <;> dsimp only [add_undef, ntop] <;> va_vmatch

/-! Normalization by the select operation. -/

def vnormalize_type (ty : typ) (x : aval) : aval :=
  match x, ty with
  | Vbot, _ => Vbot
  | I _, Tint => x
  | L _, Tlong => x
  | F _, Tfloat => x
  | FS _, Tsingle => x
  | I _, Tany32 | FS _, Tany32 => x
  | I _, Tany64 | L _, Tany64 | F _, Tany64 | FS _, Tany64 => x
  | _, _ => add_undef x

theorem vnormalize_type_sound : ∀ v x ty,
    vmatch bc v x → vmatch bc (Val.normalize v ty) (vnormalize_type ty x) := by
  intro v x ty H
  have A : (Val.has_type v ty ∧ vnormalize_type ty x = x)
      ∨ vnormalize_type ty x = add_undef x := by
    cases H <;> cases ty <;> simp [vnormalize_type, Val.has_type, Archi.ptr64]
  rcases A with ⟨A, B⟩ | A
  · rw [B, Val.normalize_idem _ _ A]; exact H
  · rw [A]
    have L := Val.lessdef_normalize v ty
    generalize Val.normalize v ty = N at L ⊢
    cases L
    · exact add_undef_sound bc _ _ H
    · exact add_undef_undef bc _

/-! Select either returns one of its arguments, or Vundef. -/

def select (ab : abool) (x y : aval) (ty : typ) :=
  match ab with
  | Bnone => ntop
  | Just b => vnormalize_type ty (if b then x else y)
  | Maybe b => add_undef (vnormalize_type ty (if b then x else y))
  | Btop => add_undef (vnormalize_type ty (vlub x y))

theorem select_sound :
    ∀ ob v w ab x y ty,
    cmatch ob ab → vmatch bc v x → vmatch bc w y →
    vmatch bc (Val.select ob v w ty) (select ab x y ty) := by
  intro ob v w ab x y ty H H0 H1
  cases H <;> dsimp only [Val.select, select]
  · exact vmatch_num_undef
  · apply vnormalize_type_sound; rename_i b; cases b <;> assumption
  · apply add_undef_undef
  · apply add_undef_sound; apply vnormalize_type_sound; rename_i b; cases b <;> assumption
  · cases ob with
    | some b =>
      apply add_undef_sound; apply vnormalize_type_sound
      cases b
      · exact vmatch_lub_r bc _ _ _ H1
      · exact vmatch_lub_l bc _ _ _ H0
    | none => apply add_undef_undef

/-! Normalization at load time -/

def vnormalize (chunk : memory_chunk) (v : aval) :=
  match chunk, v with
  | _, Vbot => Vbot
  | Mbool, I i =>
      let j := Int.zero_ext 8 i
      if Int.eq j Int.zero || Int.eq j Int.one then I j else Uns Pbot 1
  | Mbool, IU i =>
      let j := Int.zero_ext 8 i
      if Int.eq j Int.zero || Int.eq j Int.one then IU j else Uns Pbot 1
  | Mbool, _ => Uns (provenance v) 1
  | Mint8signed, I i => I (Int.sign_ext 8 i)
  | Mint8signed, IU i => IU (Int.sign_ext 8 i)
  | Mint8signed, Uns _p n => if n < 8 then Uns (provenance v) n else Sgn (provenance v) 8
  | Mint8signed, Sgn _p n => Sgn (provenance v) (min n 8)
  | Mint8signed, _ => Sgn (provenance v) 8
  | Mint8unsigned, I i => I (Int.zero_ext 8 i)
  | Mint8unsigned, IU i => IU (Int.zero_ext 8 i)
  | Mint8unsigned, Uns _p n => Uns (provenance v) (min n 8)
  | Mint8unsigned, _ => Uns (provenance v) 8
  | Mint16signed, I i => I (Int.sign_ext 16 i)
  | Mint16signed, IU i => IU (Int.sign_ext 16 i)
  | Mint16signed, Uns _p n => if n < 16 then Uns (provenance v) n else Sgn (provenance v) 16
  | Mint16signed, Sgn _p n => Sgn (provenance v) (min n 16)
  | Mint16signed, _ => Sgn (provenance v) 16
  | Mint16unsigned, I i => I (Int.zero_ext 16 i)
  | Mint16unsigned, IU i => IU (Int.zero_ext 16 i)
  | Mint16unsigned, Uns _p n => Uns (provenance v) (min n 16)
  | Mint16unsigned, _ => Uns (provenance v) 16
  | Mint32, I _ | Mint32, IU _ | Mint32, Uns _ _ | Mint32, Sgn _ _ | Mint32, Num _ => v
  | Mint32, Ptr _p | Mint32, Ifptr _p => if Archi.ptr64 then Num (provenance v) else v
  | Mint32, _ => Num (provenance v)
  | Mint64, L _ => v
  | Mint64, Ptr _p | Mint64, Ifptr _p => if Archi.ptr64 then v else Num (provenance v)
  | Mint64, _ => Num (provenance v)
  | Mfloat32, FS _f => v
  | Mfloat32, _ => Num (provenance v)
  | Mfloat64, F _f => v
  | Mfloat64, _ => Num (provenance v)
  | Many32, I _ | Many32, IU _ | Many32, Uns _ _ | Many32, Sgn _ _ | Many32, FS _ => v
  | Many32, Ptr _p | Many32, Ifptr _p => if Archi.ptr64 then Num (provenance v) else v
  | Many32, _ => Num (provenance v)
  | Many64, _ => v

-- Lean: the side conditions of `vnormalize_sound` and `vnormalize_monotone` (Rocq: `auto with va`
-- over `is_zero_ext_uns`, `is_sign_ext_sgn`, `is_sign_ext_uns`).
private theorem is_sgn_sign_ext_min (i : int) (k n : Int) (hk : 0 < k) (hn : 0 < n)
    (h : is_sgn n i) : is_sgn (min n k) (Int.sign_ext k i) := by
  apply is_sign_ext_sgn _ _ _ hk (by omega)
  by_cases hnk : n ≤ k
  · left; rw [_root_.Int.min_eq_left hnk]; exact h
  · right; omega

private theorem is_uns_zero_ext_min (i : int) (k n : Int) (h : is_uns n i) :
    is_uns (min n k) (Int.zero_ext k i) := by
  apply is_zero_ext_uns
  by_cases hnk : n ≤ k
  · left; rw [_root_.Int.min_eq_left hnk]; exact h
  · right; omega

-- Lean: the `Mbool` cases of `vnormalize_sound` (Rocq: inline).
private theorem vnormalize_bool_sound (i : int) (C : int → aval)
    (hC : ∀ j, vmatch bc (Vint j) (C j)) :
    vmatch bc (Val.norm_bool (Vint (Int.zero_ext 8 i)))
      (if Int.eq (Int.zero_ext 8 i) Int.zero || Int.eq (Int.zero_ext 8 i) Int.one
       then C (Int.zero_ext 8 i) else Uns Pbot 1) := by
  generalize Int.zero_ext 8 i = j
  by_cases h0 : j = Int.zero
  · subst h0; simp only [Int.eq_true, Bool.true_or, if_true]
    show vmatch bc (if Val.is_bool (Vint Int.zero) then _ else _) _
    rw [if_pos (by decide)]; exact hC _
  by_cases h1 : j = Int.one
  · subst h1; simp only [Int.eq_true, Bool.or_true, if_true]
    show vmatch bc (if Val.is_bool (Vint Int.one) then _ else _) _
    rw [if_pos (by decide)]; exact hC _
  rw [Int.eq_false _ _ h0, Int.eq_false _ _ h1]
  simp only [Bool.or_false, Bool.false_eq_true, if_false]
  have : Val.is_bool (Vint j) = false := by
    simp only [Val.is_bool, Vtrue, Vfalse, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      val.Vint.injEq]
    constructor <;> assumption
  show vmatch bc (if Val.is_bool (Vint j) then _ else _) _
  rw [this]; exact vmatch_Uns_undef

theorem vnormalize_sound :
    ∀ chunk v x, vmatch bc v x → vmatch bc (Val.load_result chunk v) (vnormalize chunk x) := by
  intro chunk v x H
  have SG : ∀ k i, 0 < k → vmatch bc (Vint (Int.sign_ext k i)) (Sgn (provenance x) k) :=
    fun k i hk => vmatch_Sgn hk (is_sign_ext_sgn _ _ _ hk hk (Or.inr (Int.le_refl _)))
  have UN : ∀ k i, 0 ≤ k → vmatch bc (Vint (Int.zero_ext k i)) (Uns (provenance x) k) :=
    fun k i hk => vmatch_Uns hk (is_zero_ext_uns _ _ _ (Or.inr (Int.le_refl _)))
  cases chunk
  case Mbool =>
    cases H <;> dsimp only [Val.load_result, vnormalize] <;>
      first
      | va_vmatch
      | exact vmatch_norm_bool_uns bc _ _
      | exact vnormalize_bool_sound bc _ _ (fun _ => vmatch_i)
      | exact vnormalize_bool_sound bc _ _ (fun _ => vmatch_iu)
      | (split <;> va_vmatch)
  case Mint8signed | Mint16signed =>
    cases H <;> dsimp only [Val.load_result, vnormalize] <;> (try split) <;>
      first
      | va_vmatch
      | exact vmatch_Uns ‹_› (is_sign_ext_uns _ _ _ ⟨‹_›, ‹_›⟩ ‹_›)
      | exact vmatch_Sgn (by omega) (is_sgn_sign_ext_min _ _ _ (by decide) ‹_› ‹_›)
      | exact SG _ _ (by decide)
  case Mint8unsigned | Mint16unsigned =>
    cases H <;> dsimp only [Val.load_result, vnormalize] <;>
      first
      | va_vmatch
      | exact vmatch_Uns (by omega) (is_uns_zero_ext_min _ _ _ ‹_›)
      | exact UN _ _ (by decide)
  all_goals
    cases H <;> dsimp only [Val.load_result, vnormalize, Archi.ptr64] <;>
      (try simp only [↓reduceIte]) <;> first | va_vmatch | (constructor <;> assumption)

theorem vnormalize_cast :
    ∀ chunk m b ofs v p,
    Mem.load chunk m b ofs = some v →
    vmatch bc v (Ifptr p) →
    vmatch bc v (vnormalize chunk (Ifptr p)) := by
  intro chunk m b ofs v p H H0
  have H1 := Mem.load_type _ _ _ _ _ H
  have H2 := Mem.load_cast _ _ _ _ _ H
  cases chunk <;> dsimp only [vnormalize, Archi.ptr64] at H2 ⊢ <;>
    (try simp only [↓reduceIte])
  case Mbool => rw [H2]; exact vmatch_norm_bool_uns bc _ _
  case Mint8signed | Mint16signed =>
    rw [H2]; cases v <;> dsimp only [Val.sign_ext] <;>
      first
      | exact vmatch_Sgn_undef
      | exact vmatch_Sgn (by decide) (is_sign_ext_sgn _ _ _ (by decide) (by decide)
          (Or.inr (Int.le_refl _)))
  case Mint8unsigned | Mint16unsigned =>
    rw [H2]; cases v <;> dsimp only [Val.zero_ext] <;>
      first
      | exact vmatch_Uns_undef
      | exact vmatch_Uns (by decide) (is_zero_ext_uns _ _ _ (Or.inr (Int.le_refl _)))
  all_goals first
    | exact H0
    | (cases v <;> simp [Values.Val.has_type, type_of_chunk, Archi.ptr64] at H1 <;> va_vmatch)

theorem poffset_ge : ∀ p, pge (poffset p) p := by
  intro p; cases p <;> constructor

theorem poffset_monotone :
    ∀ p q, pge p q → pge (poffset p) (poffset q) := by
  intro p q H
  cases H <;> (try dsimp only [poffset]) <;>
    first
    | exact pge_top
    | exact pge_bot
    | exact pge_refl
    | constructor

theorem provenance_monotone :
    ∀ x y, vge x y → pge (provenance x) (provenance y) := by
  intro x y H
  cases H <;> dsimp only [provenance] <;>
    first
    | exact pge_bot
    | exact pge_refl
    | assumption
    | exact poffset_monotone _ _ ‹_›
    | exact pge_trans _ _ (poffset_ge _) _ ‹_›

theorem provenance_ifptr_ge :
    ∀ p q, pge p q → pge (provenance (Ifptr p)) q := by
  intro p q H
  exact pge_trans _ p (poffset_ge p) _ H

theorem vnormalize_monotone :
    ∀ chunk x y,
    vge x y → vge (vnormalize chunk x) (vnormalize chunk y) := by
  have BOOL1 : ∀ p i,
      vge (Uns p 1) (if Int.eq i Int.zero || Int.eq i Int.one then IU i else Uns Pbot 1) := by
    intro p i
    by_cases h0 : i = Int.zero
    · subst h0; simp only [Int.eq_true, Bool.true_or, if_true]
      exact vge_uns_iu (by omega) (fun m _ _ => Int.bits_zero _)
    by_cases h1 : i = Int.one
    · subst h1; simp only [Int.eq_true, Bool.or_true, if_true]
      exact vge_uns_iu (by omega) (fun m _ hm => by rw [Int.bits_one]; simp; omega)
    rw [Int.eq_false _ _ h0, Int.eq_false _ _ h1]
    simp only [Bool.or_false, Bool.false_eq_true, if_false]
    exact vge_uns_uns (Int.le_refl _) pge_bot
  have BOOL2 : ∀ p i,
      vge (Uns p 1) (if Int.eq i Int.zero || Int.eq i Int.one then I i else Uns Pbot 1) := by
    intro p i
    apply vge_trans _ _ _ (BOOL1 p i)
    split
    · exact vge_iu_i
    · exact vge_refl _
  intro chunk x y H
  have PM := provenance_monotone x y H
  cases chunk
  case Mbool =>
    cases H <;> dsimp only [vnormalize] <;>
      first
      | exact vge_bot
      | exact vge_refl _
      | exact BOOL1 _ _
      | exact BOOL2 _ _
      | exact vge_uns_uns (Int.le_refl _) PM
      | (split
         · exact vge_iu_i
         · exact vge_refl _)
  case Mint8signed | Mint16signed =>
    cases H <;> dsimp only [vnormalize] <;> (try split) <;> (try split) <;>
      first
      | exact vge_bot
      | exact vge_refl _
      | exact vge_iu_i
      | exact vge_uns_i ‹_› (is_sign_ext_uns _ _ _ ⟨‹_›, ‹_›⟩ ‹_›)
      | exact vge_uns_iu ‹_› (is_sign_ext_uns _ _ _ ⟨‹_›, ‹_›⟩ ‹_›)
      | exact vge_sgn_i (by decide) (is_sign_ext_sgn _ _ _ (by decide) (by decide)
          (Or.inr (Int.le_refl _)))
      | exact vge_sgn_iu (by decide) (is_sign_ext_sgn _ _ _ (by decide) (by decide)
          (Or.inr (Int.le_refl _)))
      | exact vge_sgn_i (by omega) (is_sgn_sign_ext_min _ _ _ (by decide) ‹_› ‹_›)
      | exact vge_sgn_iu (by omega) (is_sgn_sign_ext_min _ _ _ (by decide) ‹_› ‹_›)
      | (constructor <;> first | omega | exact PM)
      | (exfalso; omega)
  case Mint8unsigned | Mint16unsigned =>
    cases H <;> dsimp only [vnormalize] <;>
      first
      | exact vge_bot
      | exact vge_refl _
      | exact vge_iu_i
      | exact vge_uns_i (by decide) (is_zero_ext_uns _ _ _ (Or.inr (Int.le_refl _)))
      | exact vge_uns_iu (by decide) (is_zero_ext_uns _ _ _ (Or.inr (Int.le_refl _)))
      | exact vge_uns_i (by omega) (is_uns_zero_ext_min _ _ _ ‹_›)
      | exact vge_uns_iu (by omega) (is_uns_zero_ext_min _ _ _ ‹_›)
      | (constructor <;> first | omega | exact PM)
  all_goals
    cases H <;> dsimp only [vnormalize, Archi.ptr64] <;> (try simp only [↓reduceIte]) <;>
      first
      | exact vge_bot
      | exact vge_refl _
      | (constructor <;> first
          | assumption
          | exact PM
          | exact provenance_ifptr_ge _ _ ‹_›
          | (dsimp only [provenance]; first | exact pge_bot | exact pge_refl))
      | constructor

/-! Analysis of known builtin functions.  All we have is a dynamic semantics
  as a function `list val -> option val`, but we can still perform
  some constant propagation. -/

def val_of_aval (a : aval) : val :=
  match a with
  | I n => Vint n
  | L n => Vlong n
  | F f => Vfloat f
  | FS f => Vsingle f
  | _ => Vundef

def aval_of_val (v : val) : Option aval :=
  match v with
  | Vint n => some (I n)
  | Vlong n => some (L n)
  | Vfloat f => some (F f)
  | Vsingle f => some (FS f)
  | _ => none

theorem val_of_aval_sound :
    ∀ v a, vmatch bc v a → Val.lessdef (val_of_aval a) v := by
  intro v a H; cases H <;> first | exact Val.lessdef_refl _ | exact Val.lessdef_undef _

theorem list_val_of_aval_sound :
    ∀ vl al, list_forall2 (vmatch bc) vl al → Val.lessdef_list (List.map val_of_aval al) vl := by
  intro vl al H
  induction H with
  | list_forall2_nil => constructor
  | list_forall2_cons _ _ _ _ h _ ih =>
    exact Val.lessdef_list.lessdef_list_cons (val_of_aval_sound bc _ _ h) ih

theorem aval_of_val_sound :
    ∀ v a, aval_of_val v = some a → vmatch bc v a := by
  intro v a E; cases v <;> simp only [aval_of_val, Option.some.injEq, reduceCtorEq] at E <;>
    subst E <;> constructor

/-! Lifting an extended type to a value approximation. -/

def of_xtype (x : xtype) (p : aptr) : aval :=
  match x with
  | Xbool => Uns p 1
  | Xint8signed => Sgn p 8
  | Xint8unsigned => Uns p 8
  | Xint16signed => Sgn p 16
  | Xint16unsigned => Uns p 16
  | _ => Ifptr p

theorem of_xtype_arg_sound : ∀ v x p,
    Val.has_argtype v x →
    vmatch bc v (Ifptr p) →
    vmatch bc v (of_xtype x p) := by
  intro v x p H H0
  cases x <;> cases v <;> dsimp only [Val.has_argtype, of_xtype] at H ⊢ <;>
    first
    | exact H0
    | va_vmatch
    | exact absurd H id
    | skip
  all_goals first
    | (apply vmatch_Uns (by omega); apply (is_uns_zero_ext _ _).2
       rcases H with h | h <;> subst h <;> decide)
    | (apply vmatch_Sgn (by omega); exact (is_sgn_sign_ext _ _ (by omega)).2 H.symm)
    | (apply vmatch_Uns (by omega); exact (is_uns_zero_ext _ _).2 H.symm)

/-! # Abstracting memory blocks -/

inductive acontent : Type where
  | ACval (chunk : memory_chunk) (av : aval)
  deriving DecidableEq, Inhabited

export acontent (ACval)

abbrev eq_acontent : ∀ (c1 c2 : acontent), Decidable (c1 = c2) := inferInstance

structure ablock : Type where
  ABlock ::
  ab_contents : ZTree.t acontent
  ab_summary : aptr
  deriving Inhabited

export ablock (ab_contents ab_summary)

-- Rocq: Local Notation "a ## b" := (ZTree.get b a) (at level 1).
-- (Lean: written `ZTree.get b a`.)

def ablock_init (p : aptr) : ablock :=
  { ab_contents := ZTree.empty, ab_summary := p }

def chunk_compat (chunk chunk' : memory_chunk) : Bool :=
  match chunk, chunk' with
  | Mint8signed, Mint8signed | Mint8signed, Mint8unsigned
  | Mint8unsigned, Mint8signed | Mint8unsigned, Mint8unsigned => true
  | Mint16signed, Mint16signed | Mint16signed, Mint16unsigned
  | Mint16unsigned, Mint16signed | Mint16unsigned, Mint16unsigned => true
  | Mint32, Mint32 => true
  | Mfloat32, Mfloat32 => true
  | Mint64, Mint64 => true
  | Mfloat64, Mfloat64 => true
  | Many32, Many32 => true
  | Many64, Many64 => true
  | _, _ => false

def ablock_load (chunk : memory_chunk) (ab : ablock) (i : Int) : aval :=
  match ZTree.get i ab.ab_contents with
  | none => vnormalize chunk (Ifptr ab.ab_summary)
  | some (ACval chunk' av) =>
      if chunk_compat chunk chunk'
      then vnormalize chunk av
      else vnormalize chunk (Ifptr ab.ab_summary)

def ablock_load_anywhere (chunk : memory_chunk) (ab : ablock) : aval :=
  vnormalize chunk (Ifptr ab.ab_summary)

def inval_after (lo : Int) (hi : Int) (c : ZTree.t acontent) : ZTree.t acontent :=
  if lo ≤ hi
  then inval_after lo (hi - 1) (ZTree.remove hi c)
  else c
termination_by (hi - lo + 1).toNat
decreasing_by omega

def inval_if (hi : Int) (lo : Int) (c : ZTree.t acontent) :=
  match ZTree.get lo c with
  | none => c
  | some (ACval chunk _av) => if lo + size_chunk chunk ≤ hi then c else ZTree.remove lo c

def inval_before (hi : Int) (lo : Int) (c : ZTree.t acontent) : ZTree.t acontent :=
  if lo < hi
  then inval_before hi (lo + 1) (inval_if hi lo c)
  else c
termination_by (hi - lo).toNat
decreasing_by omega

def ablock_store (chunk : memory_chunk) (ab : ablock) (i : Int) (av : aval) : ablock :=
  { ab_contents :=
       ZTree.set i (ACval chunk av)
         (inval_before i (i - 7)
            (inval_after (i + 1) (i + size_chunk chunk - 1) ab.ab_contents)),
    ab_summary :=
       vplub av ab.ab_summary }

def ablock_store_anywhere (_chunk : memory_chunk) (ab : ablock) (av : aval) : ablock :=
  ablock_init (vplub av ab.ab_summary)

def ablock_loadbytes (ab : ablock) : aptr := ab.ab_summary

def ablock_storebytes (ab : ablock) (p : aptr) (ofs : Int) (sz : Int) :=
  { ab_contents :=
       inval_before ofs (ofs - 7)
         (inval_after ofs (ofs + sz - 1) ab.ab_contents),
    ab_summary :=
       plub p ab.ab_summary : ablock }

def ablock_storebytes_anywhere (ab : ablock) (p : aptr) :=
  ablock_init (plub p ab.ab_summary)

def smatch (m : mem) (b : block) (p : aptr) : Prop :=
  (∀ chunk ofs v, Mem.load chunk m b ofs = some v → vmatch bc v (Ifptr p))
  ∧ (∀ ofs b' ofs' q i, Mem.loadbytes m b ofs 1 = some [Fragment (Vptr b' ofs') q i] →
      pmatch bc b' ofs' p)

theorem loadbytes_load_ext :
    ∀ b m m',
    (∀ ofs n bytes, Mem.loadbytes m' b ofs n = some bytes → n ≥ 0 →
      Mem.loadbytes m b ofs n = some bytes) →
    ∀ chunk ofs v, Mem.load chunk m' b ofs = some v → Mem.load chunk m b ofs = some v := by
  intro b m m' H chunk ofs v H0
  obtain ⟨bytes, A, B⟩ := Mem.load_loadbytes _ _ _ _ _ H0
  obtain ⟨_, D⟩ := Mem.load_valid_access _ _ _ _ _ H0
  subst B
  exact Mem.loadbytes_load _ _ _ _ _ (H _ _ _ A (by have := size_chunk_pos chunk; omega)) D

theorem smatch_ext :
    ∀ m b p m',
    smatch bc m b p →
    (∀ ofs n bytes, Mem.loadbytes m' b ofs n = some bytes → n ≥ 0 →
      Mem.loadbytes m b ofs n = some bytes) →
    smatch bc m' b p := by
  intro m b p m' H H0
  obtain ⟨H, H1⟩ := H
  constructor
  · intro chunk ofs v h; exact H _ _ _ (loadbytes_load_ext _ _ _ H0 _ _ _ h)
  · intro ofs b' ofs' q i h; exact H1 _ _ _ _ _ (H0 _ _ _ h (by omega))

theorem smatch_inv :
    ∀ m b p m',
    smatch bc m b p →
    (∀ ofs n, n ≥ 0 → Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n) →
    smatch bc m' b p := by
  intro m b p m' H H0
  apply smatch_ext bc _ _ _ _ H
  intro ofs n bytes h hn; rw [← H0 _ _ hn]; exact h

theorem smatch_ge :
    ∀ m b p q, smatch bc m b p → pge q p → smatch bc m b q := by
  intro m b p q H H0
  obtain ⟨A, B⟩ := H
  constructor
  · intro chunk ofs v h; exact vmatch_ge bc _ _ _ (vge_ip_ip H0) (A _ _ _ h)
  · intro ofs b' ofs' q' i h; exact pmatch_ge bc _ _ _ _ H0 (B _ _ _ _ _ h)

theorem In_loadbytes :
    ∀ m b byte n ofs bytes,
    Mem.loadbytes m b ofs n = some bytes →
    byte ∈ bytes →
    ∃ ofs', ofs ≤ ofs' ∧ ofs' < ofs + n ∧ Mem.loadbytes m b ofs' 1 = some [byte] := by
  intro m b byte n
  -- Lean: Rocq's well-founded induction on `n` (`Zwf 0`), as an induction on `n.toNat`.
  suffices H : ∀ k : Nat, ∀ n ofs bytes, n.toNat = k →
      Mem.loadbytes m b ofs n = some bytes → byte ∈ bytes →
      ∃ ofs', ofs ≤ ofs' ∧ ofs' < ofs + n ∧ Mem.loadbytes m b ofs' 1 = some [byte] from
    fun ofs bytes => H _ n ofs bytes rfl
  intro k
  induction k with
  | zero =>
    intro sz ofs bytes hk LOAD IN
    rw [Mem.loadbytes_empty m b ofs sz (by omega)] at LOAD
    cases LOAD; cases IN
  | succ k REC =>
    intro sz ofs bytes hk LOAD IN
    obtain ⟨bytes1, bytes2, LOAD1, LOAD2, CONCAT⟩ :=
      Mem.loadbytes_split m b ofs 1 (sz - 1) bytes (by rw [show 1 + (sz - 1) = sz by omega]; exact LOAD)
        (by omega) (by omega)
    subst CONCAT
    have LENGTH1 := Mem.loadbytes_length _ _ _ _ _ LOAD1
    rcases List.mem_append.1 IN with H | H
    · match bytes1, LENGTH1, H with
      | [b1], _, H =>
        simp only [List.mem_singleton] at H; subst H
        exact ⟨ofs, by omega, by omega, LOAD1⟩
    · obtain ⟨ofs', A, B, C⟩ := REC (sz - 1) (ofs + 1) bytes2 (by omega) LOAD2 H
      exact ⟨ofs', by omega, by omega, C⟩

theorem smatch_loadbytes :
    ∀ m b p b' ofs' q i n ofs bytes,
    Mem.loadbytes m b ofs n = some bytes →
    smatch bc m b p →
    Fragment (Vptr b' ofs') q i ∈ bytes →
    pmatch bc b' ofs' p := by
  intro m b p b' ofs' q i n ofs bytes H H0 H1
  obtain ⟨ofs1, _, _, B⟩ := In_loadbytes _ _ _ _ _ _ H H1
  exact H0.2 _ _ _ _ _ B

theorem loadbytes_provenance :
    ∀ m b ofs' byte n ofs bytes,
    Mem.loadbytes m b ofs n = some bytes →
    Mem.loadbytes m b ofs' 1 = some [byte] →
    ofs ≤ ofs' ∧ ofs' < ofs + n →
    byte ∈ bytes := by
  intro m b ofs' byte n
  suffices H : ∀ k : Nat, ∀ n ofs bytes, n.toNat = k →
      Mem.loadbytes m b ofs n = some bytes →
      Mem.loadbytes m b ofs' 1 = some [byte] →
      ofs ≤ ofs' ∧ ofs' < ofs + n →
      byte ∈ bytes from
    fun ofs bytes => H _ n ofs bytes rfl
  intro k
  induction k with
  | zero => intro sz ofs bytes hk _ _ IN; omega
  | succ k REC =>
    intro sz ofs bytes hk LOAD LOAD1 IN
    obtain ⟨bytes1, bytes2, LOAD3, LOAD4, CONCAT⟩ :=
      Mem.loadbytes_split m b ofs 1 (sz - 1) bytes (by rw [show 1 + (sz - 1) = sz by omega]; exact LOAD)
        (by omega) (by omega)
    subst CONCAT
    rw [List.mem_append]
    by_cases h : ofs = ofs'
    · subst h; rw [LOAD1] at LOAD3; cases LOAD3; left; simp
    · right; exact REC (sz - 1) (ofs + 1) bytes2 (by omega) LOAD4 LOAD1 ⟨by omega, by omega⟩

theorem storebytes_provenance :
    ∀ m b ofs bytes m' b' ofs' b'' ofs'' q i,
    Mem.storebytes m b ofs bytes = some m' →
    Mem.loadbytes m' b' ofs' 1 = some [Fragment (Vptr b'' ofs'') q i] →
    Fragment (Vptr b'' ofs'') q i ∈ bytes
    ∨ Mem.loadbytes m b' ofs' 1 = some [Fragment (Vptr b'' ofs'') q i] := by
  intro m b ofs bytes m' b' ofs' b'' ofs'' q i H H0
  by_cases EITHER : b' ≠ b ∨ ofs' + 1 ≤ ofs ∨ ofs + (bytes.length : Int) ≤ ofs'
  · right; rw [← H0]; exact (Mem.loadbytes_storebytes_other H _ _ _ (by omega) EITHER).symm
  · simp only [not_or, Classical.not_not] at EITHER
    obtain ⟨A, B, C⟩ := EITHER
    subst A
    left
    exact loadbytes_provenance _ _ _ _ _ _ _ (Mem.loadbytes_storebytes_same H) H0
      ⟨by omega, by omega⟩

theorem store_provenance :
    ∀ chunk m b ofs v m' b' ofs' b'' ofs'' q i,
    Mem.store chunk m b ofs v = some m' →
    Mem.loadbytes m' b' ofs' 1 = some [Fragment (Vptr b'' ofs'') q i] →
    (v = Vptr b'' ofs'' ∧ (chunk = Mint32 ∨ chunk = Many32 ∨ chunk = Mint64 ∨ chunk = Many64))
    ∨ Mem.loadbytes m b' ofs' 1 = some [Fragment (Vptr b'' ofs'') q i] := by
  intro chunk m b ofs v m' b' ofs' b'' ofs'' q i H H0
  rcases storebytes_provenance _ _ _ _ _ _ _ _ _ _ _ (Mem.store_storebytes _ _ _ _ _ _ H) H0
    with A | A
  · left
    have ENC := encode_val_shape chunk v
    generalize encode_val chunk v = l at ENC A
    cases ENC with
    | shape_encoding_f q0 i0 mvl H1 _ _ H4 =>
      rcases List.mem_cons.1 A with A | A
      · cases A; exact ⟨rfl, H1⟩
      · obtain ⟨j, P, _⟩ := H4 _ A; cases P; exact ⟨rfl, H1⟩
    | shape_encoding_b b0 mvl _ H3 =>
      rcases List.mem_cons.1 A with A | A
      · cases A
      · obtain ⟨b1, P⟩ := H3 _ A; cases P
    | shape_encoding_u mvl H2 =>
      rcases List.mem_cons.1 A with A | A
      · cases A
      · cases H2 _ A
  · right; exact A

theorem smatch_store :
    ∀ chunk m b ofs v m' b' p av,
    Mem.store chunk m b ofs v = some m' →
    smatch bc m b' p →
    vmatch bc v av →
    smatch bc m' b' (vplub av p) := by
  intro chunk m b ofs v m' b' p av H H0 H1
  obtain ⟨A, B⟩ := H0
  constructor
  · intro chunk' ofs' v' LOAD
    cases v' with
    | Vptr vb vo =>
      rcases Mem.load_pointer_store _ _ _ _ _ _ _ _ _ _ _ H LOAD with ⟨P, _, _, _⟩ | DISJ
      · subst P; exact vmatch_vplub_l bc _ _ _ H1
      · apply vmatch_vplub_r
        apply A chunk' ofs'
        rw [← LOAD]; exact (Mem.load_store_other H _ _ _ DISJ).symm
    | _ => constructor
  · intro ofs0 b'' ofs'' q i H2
    rcases store_provenance _ _ _ _ _ _ _ _ _ _ _ _ H H2 with ⟨P, _⟩ | P
    · subst P
      have V := vmatch_vplub_l bc _ _ p H1
      cases V with
      | vmatch_ifptr_p h => exact h
    · exact pmatch_vplub bc _ _ _ _ (B _ _ _ _ _ P)

theorem smatch_storebytes :
    ∀ m b ofs bytes m' b' p p',
    Mem.storebytes m b ofs bytes = some m' →
    smatch bc m b' p →
    (∀ b' ofs' q i, Fragment (Vptr b' ofs') q i ∈ bytes → pmatch bc b' ofs' p') →
    smatch bc m' b' (plub p' p) := by
  intro m b ofs bytes m' b' p p' H H0 H1
  obtain ⟨A, B⟩ := H0
  constructor
  · intro chunk ofs0 v H2
    apply vmatch_ifptr; intro bx ofsx EQ; subst EQ
    obtain ⟨bytes', P, Q⟩ := Mem.load_loadbytes _ _ _ _ _ H2
    match bytes', P, Q with
    | [], P, _ =>
      have := Mem.loadbytes_length _ _ _ _ _ P
      cases chunk <;> simp [size_chunk] at this
    | byte1' :: bytes', P, Q =>
      have DEC := decode_val_shape chunk byte1' bytes'
      generalize decode_val chunk (byte1' :: bytes') = dv at DEC Q
      cases DEC with
      | shape_decoding_f v q i mvl H5 _ _ _ =>
        have E : v = Vptr bx ofsx := by
          rcases H5 with E | E | E | E <;> subst E <;> cases v <;>
            dsimp only [Val.load_result, Archi.ptr64] at Q <;>
            (try simp only [↓reduceIte] at Q) <;> first | exact Q.symm | cases Q
        subst E
        obtain ⟨ofs', _, _, Y⟩ := In_loadbytes _ _ _ _ _ _ P (List.mem_cons_self ..)
        rcases storebytes_provenance _ _ _ _ _ _ _ _ _ _ _ H Y with Z | Z
        · exact pmatch_lub_l bc _ _ _ _ (H1 _ _ _ _ Z)
        · exact pmatch_lub_r bc _ _ _ _ (B _ _ _ _ _ Z)
      | shape_decoding_b _ _ _ h => subst Q; exact absurd h id
      | shape_decoding_u _ => cases Q
  · intro ofs0 b'' ofs'' q i H2
    rcases storebytes_provenance _ _ _ _ _ _ _ _ _ _ _ H H2 with Z | Z
    · exact pmatch_lub_l bc _ _ _ _ (H1 _ _ _ _ Z)
    · exact pmatch_lub_r bc _ _ _ _ (B _ _ _ _ _ Z)

def bmatch (m : mem) (b : block) (ab : ablock) : Prop :=
  smatch bc m b ab.ab_summary ∧
  ∀ chunk ofs v, Mem.load chunk m b ofs = some v → vmatch bc v (ablock_load chunk ab ofs)

theorem bmatch_ext :
    ∀ m b ab m',
    bmatch bc m b ab →
    (∀ ofs n bytes, Mem.loadbytes m' b ofs n = some bytes → n ≥ 0 →
      Mem.loadbytes m b ofs n = some bytes) →
    bmatch bc m' b ab := by
  intro m b ab m' H H0
  obtain ⟨A, B⟩ := H
  exact ⟨smatch_ext bc _ _ _ _ A H0, fun chunk ofs v h => B _ _ _ (loadbytes_load_ext _ _ _ H0 _ _ _ h)⟩

theorem bmatch_inv :
    ∀ m b ab m',
    bmatch bc m b ab →
    (∀ ofs n, n ≥ 0 → Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n) →
    bmatch bc m' b ab := by
  intro m b ab m' H H0
  apply bmatch_ext bc _ _ _ _ H
  intro ofs n bytes h hn; rw [← H0 _ _ hn]; exact h

theorem ablock_load_sound :
    ∀ chunk m b ofs v ab,
    Mem.load chunk m b ofs = some v →
    bmatch bc m b ab →
    vmatch bc v (ablock_load chunk ab ofs) := by
  intro chunk m b ofs v ab H H0; exact H0.2 _ _ _ H

theorem ablock_load_anywhere_sound :
    ∀ chunk m b ofs v ab,
    Mem.load chunk m b ofs = some v →
    bmatch bc m b ab →
    vmatch bc v (ablock_load_anywhere chunk ab) := by
  intro chunk m b ofs v ab H H0
  exact vnormalize_cast bc _ _ _ _ _ _ H (H0.1.1 _ _ _ H)

theorem ablock_init_sound :
    ∀ m b p, smatch bc m b p → bmatch bc m b (ablock_init p) := by
  intro m b p H
  refine ⟨H, ?_⟩
  intro chunk ofs v h
  dsimp only [ablock_load, ablock_init]
  rw [ZTree.gempty]
  exact vnormalize_cast bc _ _ _ _ _ _ h (H.1 _ _ _ h)

theorem ablock_store_anywhere_sound :
    ∀ chunk m b ofs v m' b' ab av,
    Mem.store chunk m b ofs v = some m' →
    bmatch bc m b' ab →
    vmatch bc v av →
    bmatch bc m' b' (ablock_store_anywhere chunk ab av) := by
  intro chunk m b ofs v m' b' ab av H H0 H1
  exact ablock_init_sound bc _ _ _ (smatch_store bc _ _ _ _ _ _ _ _ _ H H0.1 H1)

theorem inval_after_outside :
    ∀ (i lo hi : Int) c, i < lo ∨ i > hi → ZTree.get i (inval_after lo hi c) = ZTree.get i c := by
  intro i lo hi c
  fun_induction inval_after lo hi c with
  | case1 hi c h IH =>
    intro H; rw [IH (by omega)]; exact ZTree.gro _ _ _ (show (i : Int) ≠ hi by omega)
  | case2 => intro _; rfl

theorem inval_after_contents :
    ∀ chunk av (i lo hi : Int) c,
    ZTree.get i (inval_after lo hi c) = some (ACval chunk av) →
    ZTree.get i c = some (ACval chunk av) ∧ (i < lo ∨ i > hi) := by
  intro chunk av i lo hi c
  fun_induction inval_after lo hi c with
  | case1 hi c h IH =>
    intro H
    by_cases e : i = hi
    · subst e
      rw [inval_after_outside _ _ _ _ (by omega), ZTree.grs] at H; cases H
    · obtain ⟨A, B⟩ := IH H
      rw [ZTree.gro _ _ _ e] at A
      exact ⟨A, by omega⟩
  | case2 hi c h => intro H; exact ⟨H, by omega⟩

theorem inval_before_outside :
    ∀ (i hi lo : Int) c, i < lo ∨ i ≥ hi → ZTree.get i (inval_before hi lo c) = ZTree.get i c := by
  intro i hi lo c
  fun_induction inval_before hi lo c with
  | case1 lo c h IH =>
    intro H; rw [IH (by omega)]
    unfold inval_if
    split
    · rfl
    · split
      · rfl
      · exact ZTree.gro _ _ _ (show (i : Int) ≠ lo by omega)
  | case2 => intro _; rfl

theorem inval_before_contents_1 :
    ∀ (i : Int) chunk av (lo hi : Int) c,
    lo ≤ i ∧ i < hi → ZTree.get i (inval_before hi lo c) = some (ACval chunk av) →
    ZTree.get i c = some (ACval chunk av) ∧ i + size_chunk chunk ≤ hi := by
  intro i chunk av lo hi c
  fun_induction inval_before hi lo c with
  | case1 lo c h IH =>
    intro H H0
    by_cases e : lo = i
    · subst e
      rw [inval_before_outside _ _ _ _ (by omega)] at H0
      unfold inval_if at H0
      cases C : ZTree.get lo c with
      | none => rw [C] at H0; simp only [C] at H0; cases H0
      | some ct =>
        rcases ct with ⟨chunk0, v0⟩
        simp only [C] at H0
        split at H0
        · rw [C] at H0; cases H0; exact ⟨rfl, by omega⟩
        · rw [ZTree.grs] at H0; cases H0
    · obtain ⟨A, B⟩ := IH ⟨by omega, by omega⟩ H0
      refine ⟨?_, B⟩
      unfold inval_if at A
      cases C : ZTree.get lo c with
      | none => simp only [C] at A; exact A
      | some ct =>
        rcases ct with ⟨chunk0, v0⟩
        simp only [C] at A
        split at A
        · exact A
        · rw [ZTree.gro _ _ _ (Ne.symm e)] at A; exact A
  | case2 lo c h => intro H; omega

theorem max_size_chunk : ∀ chunk, size_chunk chunk ≤ 8 := by
  intro chunk; cases chunk <;> decide

theorem inval_before_contents :
    ∀ (i : Int) c chunk' av' (j : Int),
    ZTree.get j (inval_before i (i - 7) c) = some (ACval chunk' av') →
    ZTree.get j c = some (ACval chunk' av') ∧ (j + size_chunk chunk' ≤ i ∨ i ≤ j) := by
  intro i c chunk' av' j H
  by_cases h1 : j < i - 7
  · rw [inval_before_outside _ _ _ _ (by omega)] at H
    exact ⟨H, Or.inl (by have := max_size_chunk chunk'; omega)⟩
  by_cases h2 : j < i
  · obtain ⟨A, B⟩ := inval_before_contents_1 _ _ _ _ _ _ ⟨by omega, h2⟩ H
    exact ⟨A, Or.inl B⟩
  · rw [inval_before_outside _ _ _ _ (by omega)] at H
    exact ⟨H, Or.inr (by omega)⟩

theorem ablock_store_contents :
    ∀ chunk ab (i : Int) av (j : Int) chunk' av',
    ZTree.get j (ablock_store chunk ab i av).ab_contents = some (ACval chunk' av') →
       (i = j ∧ chunk' = chunk ∧ av' = av)
    ∨ (ZTree.get j ab.ab_contents = some (ACval chunk' av')
        ∧ (j + size_chunk chunk' ≤ i ∨ i + size_chunk chunk ≤ j)) := by
  intro chunk ab i av j chunk' av' H
  dsimp only [ablock_store] at H
  by_cases e : i = j
  · subst e; rw [ZTree.gss] at H; cases H; exact Or.inl ⟨rfl, rfl, rfl⟩
  · right
    rw [ZTree.gso _ _ _ _ (Ne.symm e)] at H
    obtain ⟨A, B⟩ := inval_before_contents _ _ _ _ _ H
    obtain ⟨C, D⟩ := inval_after_contents _ _ _ _ _ _ A
    exact ⟨C, by omega⟩

theorem chunk_compat_true :
    ∀ c c',
    chunk_compat c c' = true →
    size_chunk c = size_chunk c' ∧ align_chunk c ≤ align_chunk c' ∧
      type_of_chunk c = type_of_chunk c' := by
  intro c c' H
  cases c <;> cases c' <;> first | exact ⟨rfl, by decide, rfl⟩ | cases H

theorem ablock_store_sound :
    ∀ chunk m b ofs v m' ab av,
    Mem.store chunk m b ofs v = some m' →
    bmatch bc m b ab →
    vmatch bc v av →
    bmatch bc m' b (ablock_store chunk ab ofs av) := by
  intro chunk m b ofs v m' ab av STORE BIN VIN
  obtain ⟨BIN1, BIN2⟩ := BIN
  refine ⟨smatch_store bc _ _ _ _ _ _ _ _ _ STORE BIN1 VIN, ?_⟩
  intro chunk' ofs' v' LOAD
  have SUMMARY : vmatch bc v' (vnormalize chunk' (Ifptr (vplub av ab.ab_summary))) := by
    have A := smatch_store bc _ _ _ _ _ _ _ _ _ STORE BIN1 VIN
    exact vnormalize_cast bc _ _ _ _ _ _ LOAD (A.1 _ _ _ LOAD)
  unfold ablock_load
  cases C : ZTree.get ofs' (ablock_store chunk ab ofs av).ab_contents with
  | none => exact SUMMARY
  | some ct =>
    rcases ct with ⟨chunk1, av1⟩
    dsimp only
    cases COMPAT : chunk_compat chunk' chunk1
    · exact SUMMARY
    · simp only [if_true]
      obtain ⟨U, V, W⟩ := chunk_compat_true _ _ COMPAT
      rcases ablock_store_contents _ _ _ _ _ _ _ C with ⟨P, Q, R⟩ | ⟨P, Q⟩
      · -- same offset and compatible chunks
        subst P Q R
        have : v' = Val.load_result chunk' v := by
          have := Mem.load_store_similar_2 STORE chunk' U V W
          rw [LOAD] at this; cases this; rfl
        subst this
        exact vnormalize_sound bc _ _ _ VIN
      · -- disjoint load/store
        have H : Mem.load chunk' m b ofs' = some v' := by
          rw [← LOAD]; exact (Mem.load_store_other STORE _ _ _ (by rw [U]; omega)).symm
        have := BIN2 _ _ _ H
        unfold ablock_load at this
        simpa only [P, COMPAT, if_true] using this

theorem ablock_loadbytes_sound :
    ∀ m b ab b' ofs' q i n ofs bytes,
    Mem.loadbytes m b ofs n = some bytes →
    bmatch bc m b ab →
    Fragment (Vptr b' ofs') q i ∈ bytes →
    pmatch bc b' ofs' (ablock_loadbytes ab) := by
  intro m b ab b' ofs' q i n ofs bytes H H0 H1
  exact smatch_loadbytes bc _ _ _ _ _ _ _ _ _ _ H H0.1 H1

theorem ablock_storebytes_anywhere_sound :
    ∀ m b ofs bytes p m' b' ab,
    Mem.storebytes m b ofs bytes = some m' →
    (∀ b' ofs' q i, Fragment (Vptr b' ofs') q i ∈ bytes → pmatch bc b' ofs' p) →
    bmatch bc m b' ab →
    bmatch bc m' b' (ablock_storebytes_anywhere ab p) := by
  intro m b ofs bytes p m' b' ab H H0 H1
  exact ablock_init_sound bc _ _ _ (smatch_storebytes bc _ _ _ _ _ _ _ _ H H1.1 H0)

theorem ablock_storebytes_contents :
    ∀ ab p (i sz j : Int) chunk' av',
    ZTree.get j (ablock_storebytes ab p i sz).ab_contents = some (ACval chunk' av') →
    ZTree.get j ab.ab_contents = some (ACval chunk' av')
    ∧ (j + size_chunk chunk' ≤ i ∨ i + max sz 0 ≤ j) := by
  intro ab p i sz j chunk' av' H
  dsimp only [ablock_storebytes] at H
  obtain ⟨A, B⟩ := inval_before_contents _ _ _ _ _ H
  obtain ⟨C, D⟩ := inval_after_contents _ _ _ _ _ _ A
  exact ⟨C, by have := size_chunk_pos chunk'; omega⟩

theorem ablock_storebytes_sound :
    ∀ m b ofs bytes m' p ab sz,
    Mem.storebytes m b ofs bytes = some m' →
    bytes.length = sz.toNat →
    (∀ b' ofs' q i, Fragment (Vptr b' ofs') q i ∈ bytes → pmatch bc b' ofs' p) →
    bmatch bc m b ab →
    bmatch bc m' b (ablock_storebytes ab p ofs sz) := by
  intro m b ofs bytes m' p ab sz STORE LENGTH CONTENTS BM
  obtain ⟨BM1, BM2⟩ := BM
  refine ⟨smatch_storebytes bc _ _ _ _ _ _ _ _ STORE BM1 CONTENTS, ?_⟩
  intro chunk' ofs' v' LOAD'
  have SUMMARY : vmatch bc v' (vnormalize chunk' (Ifptr (plub p ab.ab_summary))) := by
    have A := smatch_storebytes bc _ _ _ _ _ _ _ _ STORE BM1 CONTENTS
    exact vnormalize_cast bc _ _ _ _ _ _ LOAD' (A.1 _ _ _ LOAD')
  unfold ablock_load
  cases C : ZTree.get ofs' (ablock_storebytes ab p ofs sz).ab_contents with
  | none => exact SUMMARY
  | some ct =>
    rcases ct with ⟨chunk, av⟩
    dsimp only
    cases COMPAT : chunk_compat chunk' chunk
    · exact SUMMARY
    · simp only [if_true]
      obtain ⟨U, V, W⟩ := chunk_compat_true _ _ COMPAT
      obtain ⟨A, B⟩ := ablock_storebytes_contents _ _ _ _ _ _ _ C
      have H : Mem.load chunk' m b ofs' = some v' := by
        rw [← LOAD']
        refine (Mem.load_storebytes_other STORE _ _ _ ?_).symm
        rw [U, LENGTH, Z_to_nat_max]; right; omega
      have := BM2 _ _ _ H
      unfold ablock_load at this
      simpa only [A, COMPAT, if_true] using this

/-! Boolean equality -/

def bbeq (ab1 ab2 : ablock) : Bool :=
  decide (ab1.ab_summary = ab2.ab_summary) &&
  ZTree.beq (fun c1 c2 => decide (c1 = c2)) ab1.ab_contents ab2.ab_contents

theorem bbeq_load :
    ∀ ab1 ab2,
    bbeq ab1 ab2 = true →
    ab1.ab_summary = ab2.ab_summary
    ∧ (∀ chunk i, ablock_load chunk ab1 i = ablock_load chunk ab2 i) := by
  intro ab1 ab2 H
  simp only [bbeq, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨H1, H2⟩ := H
  refine ⟨H1, ?_⟩
  have A : ∀ i, ZTree.get i ab1.ab_contents = ZTree.get i ab2.ab_contents := by
    intro i
    have := ZTree.beq_sound _ _ _ H2 i
    revert this
    cases ZTree.get i ab1.ab_contents <;> cases ZTree.get i ab2.ab_contents <;> simp
  intro chunk i
  unfold ablock_load
  rw [A, H1]

theorem bbeq_sound :
    ∀ ab1 ab2,
    bbeq ab1 ab2 = true →
    ∀ m b, bmatch bc m b ab1 ↔ bmatch bc m b ab2 := by
  intro ab1 ab2 H m b
  obtain ⟨A, B⟩ := bbeq_load _ _ H
  unfold bmatch
  rw [A]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, fun chunk ofs v h => B chunk ofs ▸ h2 _ _ _ h⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, fun chunk ofs v h => (B chunk ofs).symm ▸ h2 _ _ _ h⟩

/-! Least upper bound -/

def combine_acontents (c1 c2 : Option acontent) : Option acontent :=
  match c1, c2 with
  | some (ACval chunk1 v1), some (ACval chunk2 v2) =>
      if chunk1 = chunk2 then some (ACval chunk1 (vlub v1 v2)) else none
  | _, _ =>
      none

def blub (ab1 ab2 : ablock) : ablock :=
  { ab_contents := ZTree.combine combine_acontents ab1.ab_contents ab2.ab_contents,
    ab_summary := plub ab1.ab_summary ab2.ab_summary }

theorem smatch_lub_l :
    ∀ m b p q, smatch bc m b p → smatch bc m b (plub p q) := by
  intro m b p q H
  obtain ⟨A, B⟩ := H
  constructor
  · intro chunk ofs v h
    exact (vmatch_lub_l bc _ (Ifptr p) (Ifptr q) (A _ _ _ h) : vmatch bc v (vlub (Ifptr p) (Ifptr q)))
  · intro ofs b' ofs' q' i h; exact pmatch_lub_l bc _ _ _ _ (B _ _ _ _ _ h)

theorem smatch_lub_r :
    ∀ m b p q, smatch bc m b q → smatch bc m b (plub p q) := by
  intro m b p q H
  obtain ⟨A, B⟩ := H
  constructor
  · intro chunk ofs v h
    exact (vmatch_lub_r bc _ (Ifptr p) (Ifptr q) (A _ _ _ h) : vmatch bc v (vlub (Ifptr p) (Ifptr q)))
  · intro ofs b' ofs' q' i h; exact pmatch_lub_r bc _ _ _ _ (B _ _ _ _ _ h)

theorem bmatch_lub_l :
    ∀ m b x y, bmatch bc m b x → bmatch bc m b (blub x y) := by
  intro m b x y H
  obtain ⟨BM1, BM2⟩ := H
  refine ⟨smatch_lub_l bc _ _ _ _ BM1, ?_⟩
  intro chunk ofs v h
  have SUMMARY : vmatch bc v (vnormalize chunk (Ifptr (plub x.ab_summary y.ab_summary))) :=
    vnormalize_cast bc _ _ _ _ _ _ h ((smatch_lub_l bc _ _ _ y.ab_summary BM1).1 _ _ _ h)
  have := BM2 _ _ _ h
  unfold ablock_load at this ⊢
  dsimp only [blub]
  rw [ZTree.gcombine _ rfl]
  unfold combine_acontents
  cases Cx : ZTree.get ofs x.ab_contents with
  | none => exact SUMMARY
  | some cx =>
    rcases cx with ⟨chunkx, avx⟩
    cases Cy : ZTree.get ofs y.ab_contents with
    | none => exact SUMMARY
    | some cy =>
      rcases cy with ⟨chunky, avy⟩
      dsimp only
      by_cases e : chunkx = chunky
      · subst e
        rw [if_pos rfl]
        dsimp only
        rw [Cx] at this; dsimp only at this
        split
        · rw [if_pos ‹_›] at this
          exact vmatch_ge bc _ _ _ (vnormalize_monotone _ _ _ (vge_lub_l _ _)) this
        · exact SUMMARY
      · rw [if_neg e]; exact SUMMARY

theorem bmatch_lub_r :
    ∀ m b x y, bmatch bc m b y → bmatch bc m b (blub x y) := by
  intro m b x y H
  obtain ⟨BM1, BM2⟩ := H
  refine ⟨smatch_lub_r bc _ _ _ _ BM1, ?_⟩
  intro chunk ofs v h
  have SUMMARY : vmatch bc v (vnormalize chunk (Ifptr (plub x.ab_summary y.ab_summary))) :=
    vnormalize_cast bc _ _ _ _ _ _ h ((smatch_lub_r bc _ _ x.ab_summary _ BM1).1 _ _ _ h)
  have := BM2 _ _ _ h
  unfold ablock_load at this ⊢
  dsimp only [blub]
  rw [ZTree.gcombine _ rfl]
  unfold combine_acontents
  cases Cx : ZTree.get ofs x.ab_contents with
  | none => exact SUMMARY
  | some cx =>
    rcases cx with ⟨chunkx, avx⟩
    cases Cy : ZTree.get ofs y.ab_contents with
    | none => exact SUMMARY
    | some cy =>
      rcases cy with ⟨chunky, avy⟩
      dsimp only
      by_cases e : chunkx = chunky
      · subst e
        rw [if_pos rfl]
        dsimp only
        rw [Cy] at this; dsimp only at this
        split
        · rw [if_pos ‹_›] at this
          exact vmatch_ge bc _ _ _ (vnormalize_monotone _ _ _ (vge_lub_r _ _)) this
        · exact SUMMARY
      · rw [if_neg e]; exact SUMMARY

/-! # Abstracting read-only global variables -/

abbrev romem := PTree.t ablock

def romatch (m : mem) (rm : romem) : Prop :=
  ∀ b id ab,
  bc b = BCglob id →
  PTree.get id rm = some ab →
  pge Glob ab.ab_summary
  ∧ bmatch bc m b ab
  ∧ ∀ ofs, ¬ Mem.perm m b ofs perm_kind.Max Writable

theorem romatch_store :
    ∀ chunk m b ofs v m' rm,
    Mem.store chunk m b ofs v = some m' →
    romatch bc m rm →
    romatch bc m' rm := by
  intro chunk m b ofs v m' rm H H0 b0 id ab H1 H2
  obtain ⟨A, B, C⟩ := H0 _ _ _ H1 H2
  refine ⟨A, ?_, ?_⟩
  · obtain ⟨P, _⟩ := Mem.store_valid_access_3 H
    apply bmatch_inv bc _ _ _ _ B
    intro ofs0 n _
    apply Mem.loadbytes_store_other H
    left; intro e; subst e
    exact C ofs (Mem.perm_cur_max _ _ _ _ (P ofs ⟨Int.le_refl _, by have := size_chunk_pos chunk; omega⟩))
  · intro ofs0 h; exact C ofs0 (Mem.perm_store_2 H _ _ _ _ h)

theorem romatch_storebytes :
    ∀ m b ofs bytes m' rm,
    Mem.storebytes m b ofs bytes = some m' →
    romatch bc m rm →
    romatch bc m' rm := by
  intro m b ofs bytes m' rm H H0 b0 id ab H1 H2
  obtain ⟨A, B, C⟩ := H0 _ _ _ H1 H2
  refine ⟨A, ?_, ?_⟩
  · apply bmatch_inv bc _ _ _ _ B
    intro ofs0 n hn
    apply Mem.loadbytes_storebytes_disjoint H _ _ _ hn
    by_cases e : b0 = b
    · subst e; right; intro x _ hx'
      exact C x (Mem.perm_cur_max _ _ _ _ (Mem.storebytes_range_perm H x hx'))
    · left; exact e
  · intro ofs0 h; exact C ofs0 (Mem.perm_storebytes_2 H _ _ _ _ h)

theorem romatch_ext :
    ∀ m rm m',
    romatch bc m rm →
    (∀ b id ofs n bytes, bc b = BCglob id → Mem.loadbytes m' b ofs n = some bytes →
      Mem.loadbytes m b ofs n = some bytes) →
    (∀ b id ofs p, bc b = BCglob id → Mem.perm m' b ofs perm_kind.Max p → Mem.perm m b ofs perm_kind.Max p) →
    romatch bc m' rm := by
  intro m rm m' H H0 H1 b id ab H2 H3
  obtain ⟨A, B, C⟩ := H _ _ _ H2 H3
  refine ⟨A, bmatch_ext bc _ _ _ _ B (fun ofs n bytes h _ => H0 _ _ _ _ _ H2 h), ?_⟩
  intro ofs h; exact C ofs (H1 _ _ _ _ H2 h)

theorem romatch_free :
    ∀ m b lo hi m' rm,
    Mem.free m b lo hi = some m' →
    romatch bc m rm →
    romatch bc m' rm := by
  intro m b lo hi m' rm H H0
  apply romatch_ext bc _ _ _ H0
  · intro b0 id ofs n bytes _ h; exact Mem.loadbytes_free_2 H _ _ _ _ h
  · intro b0 id ofs p _ h; exact Mem.perm_free_3 H _ _ _ _ h

theorem romatch_alloc :
    ∀ m b lo hi m' rm,
    Mem.alloc m lo hi = (m', b) →
    bc_below bc (Mem.nextblock m) →
    romatch bc m rm →
    romatch bc m' rm := by
  intro m b lo hi m' rm H H0 H1
  apply romatch_ext bc _ _ _ H1
  · intro b0 id ofs n bytes H2 H3
    rw [← H3]; symm; exact Mem.loadbytes_alloc_unchanged H _ _ _ (H0 _ (by rw [H2]; nofun))
  · intro b0 id ofs p H2 H3
    exact Mem.perm_alloc_4 H _ _ _ _ H3
      (Mem.valid_not_valid_diff _ _ _ (H0 _ (by rw [H2]; nofun)) (Mem.fresh_block_alloc H))

/-! # Abstracting memory states -/

structure amem : Type where
  AMem ::
  am_stack : ablock
  am_glob : PTree.t ablock
  am_nonstack : aptr
  am_top : aptr
  deriving Inhabited

export amem (am_stack am_glob am_nonstack am_top)

structure mmatch (m : mem) (am : amem) : Prop where
  mk_mem_match ::
  mmatch_stack : ∀ b,
    bc b = BCstack →
    bmatch bc m b am.am_stack
  mmatch_glob : ∀ id ab b,
    bc b = BCglob id →
    PTree.get id am.am_glob = some ab →
    bmatch bc m b ab
  mmatch_nonstack : ∀ b,
    bc b ≠ BCstack → bc b ≠ BCinvalid →
    smatch bc m b am.am_nonstack
  mmatch_top : ∀ b,
    bc b ≠ BCinvalid →
    smatch bc m b am.am_top
  mmatch_below :
    bc_below bc (Mem.nextblock m)

def minit (p : aptr) : amem :=
  { am_stack := ablock_init p,
    am_glob := PTree.empty,
    am_nonstack := p,
    am_top := p }

def mbot := minit Pbot
def mtop := minit Ptop

def load (chunk : memory_chunk) (rm : romem) (m : amem) (p : aptr) : aval :=
  match p with
  | Pbot => if va_strict () then Vbot else Vtop
  | Gl id ofs =>
      match PTree.get id rm with
      | some ab => ablock_load chunk ab (Ptrofs.unsigned ofs)
      | none =>
          match PTree.get id m.am_glob with
          | some ab => ablock_load chunk ab (Ptrofs.unsigned ofs)
          | none => vnormalize chunk (Ifptr m.am_nonstack)
  | Glo id =>
      match PTree.get id rm with
      | some ab => ablock_load_anywhere chunk ab
      | none =>
          match PTree.get id m.am_glob with
          | some ab => ablock_load_anywhere chunk ab
          | none => vnormalize chunk (Ifptr m.am_nonstack)
  | Stk ofs => ablock_load chunk m.am_stack (Ptrofs.unsigned ofs)
  | Stack => ablock_load_anywhere chunk m.am_stack
  | Glob | Nonstack => vnormalize chunk (Ifptr m.am_nonstack)
  | Ptop => vnormalize chunk (Ifptr m.am_top)

def loadv (chunk : memory_chunk) (rm : romem) (m : amem) (addr : aval) : aval :=
  load chunk rm m (aptr_of_aval addr)

def store (chunk : memory_chunk) (m : amem) (p : aptr) (av : aval) : amem :=
  { am_stack :=
      match p with
      | Stk ofs      => ablock_store chunk m.am_stack (Ptrofs.unsigned ofs) av
      | Stack | Ptop => ablock_store_anywhere chunk m.am_stack av
      | _ => m.am_stack,
    am_glob :=
      match p with
      | Gl id ofs =>
          let ab := match PTree.get id m.am_glob with | some ab => ab | none => ablock_init m.am_nonstack
          PTree.set id (ablock_store chunk ab (Ptrofs.unsigned ofs) av) m.am_glob
      | Glo id =>
          let ab := match PTree.get id m.am_glob with | some ab => ab | none => ablock_init m.am_nonstack
          PTree.set id (ablock_store_anywhere chunk ab av) m.am_glob
      | Glob | Nonstack | Ptop => PTree.empty
      | _ => m.am_glob,
    am_nonstack :=
      match p with
      | Gl _ _ | Glo _ | Glob | Nonstack | Ptop => vplub av m.am_nonstack
      | _ => m.am_nonstack,
    am_top := vplub av m.am_top }

def storev (chunk : memory_chunk) (m : amem) (addr : aval) (v : aval) : amem :=
  store chunk m (aptr_of_aval addr) v

def loadbytes (m : amem) (rm : romem) (p : aptr) : aptr :=
  match p with
  | Pbot => if va_strict () then Pbot else Ptop
  | Gl id _ | Glo id =>
      match PTree.get id rm with
      | some ab => ablock_loadbytes ab
      | none =>
          match PTree.get id m.am_glob with
          | some ab => ablock_loadbytes ab
          | none => m.am_nonstack
  | Stk _ | Stack => ablock_loadbytes m.am_stack
  | Glob | Nonstack => m.am_nonstack
  | Ptop => m.am_top

def storebytes (m : amem) (dst : aptr) (sz : Int) (p : aptr) : amem :=
  { am_stack :=
      match dst with
      | Stk ofs      => ablock_storebytes m.am_stack p (Ptrofs.unsigned ofs) sz
      | Stack | Ptop => ablock_storebytes_anywhere m.am_stack p
      | _ => m.am_stack,
    am_glob :=
      match dst with
      | Gl id ofs =>
          let ab := match PTree.get id m.am_glob with | some ab => ab | none => ablock_init m.am_nonstack
          PTree.set id (ablock_storebytes ab p (Ptrofs.unsigned ofs) sz) m.am_glob
      | Glo id =>
          let ab := match PTree.get id m.am_glob with | some ab => ab | none => ablock_init m.am_nonstack
          PTree.set id (ablock_storebytes_anywhere ab p) m.am_glob
      | Glob | Nonstack | Ptop => PTree.empty
      | _ => m.am_glob,
    am_nonstack :=
      match dst with
      | Gl _ _ | Glo _ | Glob | Nonstack | Ptop => plub p m.am_nonstack
      | _ => m.am_nonstack,
    am_top := plub p m.am_top }

/-- Lean: the key `0` is not a `positive`: `PTree.get 0` is always `none`. -/
private theorem ptree_get_zero {A : Type} (t : PTree.t A) : PTree.get 0 t = none := by
  cases t <;> simp [PTree.get]

/-- Lean: Rocq uses `PTree.gsspec`; the port's `PTree.gss` needs a positive key, and the key `0` is
absent from every tree. -/
private theorem ptree_get_set_some {A : Type} {i j : positive} {x y : A} {m : PTree.t A} :
    PTree.get i (PTree.set j x m) = some y →
    (i = j ∧ y = x) ∨ (i ≠ j ∧ PTree.get i m = some y) := by
  intro H
  by_cases e : i = j
  · subst e
    by_cases hi : 0 < i
    · rw [PTree.gss i hi] at H; cases H; exact Or.inl ⟨rfl, rfl⟩
    · have : i = 0 := Nat.eq_zero_of_not_pos hi
      subst this
      rw [ptree_get_zero] at H; cases H
  · rw [PTree.gso _ _ _ _ e] at H; exact Or.inr ⟨e, H⟩

theorem load_sound :
    ∀ chunk m b ofs v rm am p,
    Mem.load chunk m b (Ptrofs.unsigned ofs) = some v →
    romatch bc m rm →
    mmatch bc m am →
    pmatch bc b ofs p →
    vmatch bc v (load chunk rm am p) := by
  intro chunk m b ofs v rm am p H H0 H1 H2
  unfold load
  cases H2 with
  | @pmatch_gl id h =>
    -- Gl id ofs
    dsimp only
    cases RM : PTree.get id rm with
    | some ab => exact ablock_load_sound bc _ _ _ _ _ _ H (H0 _ _ _ h RM).2.1
    | none =>
      cases AM : PTree.get id am.am_glob with
      | some ab => exact ablock_load_sound bc _ _ _ _ _ _ H (H1.mmatch_glob _ _ _ h AM)
      | none =>
        exact vnormalize_cast bc _ _ _ _ _ _ H
          ((H1.mmatch_nonstack _ (by rw [h]; nofun) (by rw [h]; nofun)).1 _ _ _ H)
  | @pmatch_glo id h =>
    -- Glo id
    dsimp only
    cases RM : PTree.get id rm with
    | some ab => exact ablock_load_anywhere_sound bc _ _ _ _ _ _ H (H0 _ _ _ h RM).2.1
    | none =>
      cases AM : PTree.get id am.am_glob with
      | some ab => exact ablock_load_anywhere_sound bc _ _ _ _ _ _ H (H1.mmatch_glob _ _ _ h AM)
      | none =>
        exact vnormalize_cast bc _ _ _ _ _ _ H
          ((H1.mmatch_nonstack _ (by rw [h]; nofun) (by rw [h]; nofun)).1 _ _ _ H)
  | pmatch_glob h =>
    -- Glob
    exact vnormalize_cast bc _ _ _ _ _ _ H
      ((H1.mmatch_nonstack _ (by rw [h]; nofun) (by rw [h]; nofun)).1 _ _ _ H)
  | pmatch_stk h =>
    -- Stk ofs
    exact ablock_load_sound bc _ _ _ _ _ _ H (H1.mmatch_stack _ h)
  | pmatch_stack h =>
    -- Stack
    exact ablock_load_anywhere_sound bc _ _ _ _ _ _ H (H1.mmatch_stack _ h)
  | pmatch_nonstack h1 h2 =>
    -- Nonstack
    exact vnormalize_cast bc _ _ _ _ _ _ H ((H1.mmatch_nonstack _ h1 h2).1 _ _ _ H)
  | pmatch_top h =>
    -- Top
    exact vnormalize_cast bc _ _ _ _ _ _ H ((H1.mmatch_top _ h).1 _ _ _ H)

theorem loadv_sound :
    ∀ chunk m addr v rm am aaddr,
    Mem.loadv chunk m addr = some v →
    romatch bc m rm →
    mmatch bc m am →
    vmatch bc addr aaddr →
    vmatch bc v (loadv chunk rm am aaddr) := by
  intro chunk m addr v rm am aaddr H H0 H1 H2
  cases addr with
  | Vptr b ofs => exact load_sound bc _ _ _ _ _ _ _ _ H H0 H1 (match_aptr_of_aval bc _ _ _ H2)
  | _ => cases H

theorem store_sound :
    ∀ chunk m b ofs v m' am p av,
    Mem.store chunk m b (Ptrofs.unsigned ofs) v = some m' →
    mmatch bc m am →
    pmatch bc b ofs p →
    vmatch bc v av →
    mmatch bc m' (store chunk am p av) := by
  intro chunk m b ofs v m' am p av STORE MM PM VM
  constructor
  · -- Stack
    intro b0 H
    have DFL : bc b ≠ BCstack → bmatch bc m' b0 am.am_stack := by
      intro H1
      apply bmatch_inv bc _ _ _ _ (MM.mmatch_stack _ H)
      intro ofs0 n _
      exact Mem.loadbytes_store_other STORE _ _ _ (Or.inl (fun e => H1 (e ▸ H)))
    cases PM with
    | pmatch_stk h =>
      have : b0 = b := bc.bc_stack _ _ H h
      subst this
      exact ablock_store_sound bc _ _ _ _ _ _ _ _ STORE (MM.mmatch_stack _ H) VM
    | pmatch_stack h =>
      have : b0 = b := bc.bc_stack _ _ H h
      subst this
      exact ablock_store_anywhere_sound bc _ _ _ _ _ _ _ _ _ STORE (MM.mmatch_stack _ H) VM
    | pmatch_top h =>
      exact ablock_store_anywhere_sound bc _ _ _ _ _ _ _ _ _ STORE (MM.mmatch_stack _ H) VM
    | pmatch_gl h => exact DFL (by rw [h]; nofun)
    | pmatch_glo h => exact DFL (by rw [h]; nofun)
    | pmatch_glob h => exact DFL (by rw [h]; nofun)
    | pmatch_nonstack h1 _ => exact DFL h1
  · -- Globals
    intro id ab b' H H0
    have DFL : bc b ≠ BCglob id → PTree.get id am.am_glob = some ab → bmatch bc m' b' ab := by
      intro H1 H2
      apply bmatch_inv bc _ _ _ _ (MM.mmatch_glob _ _ _ H H2)
      intro ofs0 n _
      exact Mem.loadbytes_store_other STORE _ _ _ (Or.inl (fun e => H1 (e ▸ H)))
    cases PM with
    | @pmatch_gl id0 h =>
      rcases ptree_get_set_some H0 with ⟨e, E⟩ | ⟨ne, H0'⟩
      · subst e E
        have : b' = b := bc.bc_glob _ _ _ H h
        subst this
        apply ablock_store_sound bc _ _ _ _ _ _ _ _ STORE _ VM
        cases GL : PTree.get id am.am_glob with
        | some ab0 => exact MM.mmatch_glob _ _ _ H GL
        | none =>
          exact ablock_init_sound bc _ _ _ (MM.mmatch_nonstack _ (by rw [H]; nofun) (by rw [H]; nofun))
      · exact DFL (by rw [h]; intro e; injection e with e; exact ne e.symm) H0'
    | @pmatch_glo id0 h =>
      rcases ptree_get_set_some H0 with ⟨e, E⟩ | ⟨ne, H0'⟩
      · subst e E
        have : b' = b := bc.bc_glob _ _ _ H h
        subst this
        apply ablock_store_anywhere_sound bc _ _ _ _ _ _ _ _ _ STORE _ VM
        cases GL : PTree.get id am.am_glob with
        | some ab0 => exact MM.mmatch_glob _ _ _ H GL
        | none =>
          exact ablock_init_sound bc _ _ _ (MM.mmatch_nonstack _ (by rw [H]; nofun) (by rw [H]; nofun))
      · exact DFL (by rw [h]; intro e; injection e with e; exact ne e.symm) H0'
    | pmatch_glob h => dsimp only [store] at H0; cases H0
    | pmatch_stk h => exact DFL (by rw [h]; nofun) H0
    | pmatch_stack h => exact DFL (by rw [h]; nofun) H0
    | pmatch_nonstack h1 h2 => dsimp only [store] at H0; cases H0
    | pmatch_top h => dsimp only [store] at H0; cases H0
  · -- Nonstack
    intro b0 H H1
    have DFL : smatch bc m' b0 (vplub av am.am_nonstack) :=
      smatch_store bc _ _ _ _ _ _ _ _ _ STORE (MM.mmatch_nonstack _ H H1) VM
    have STK : bc b = BCstack → smatch bc m' b0 am.am_nonstack := by
      intro H2
      apply smatch_inv bc _ _ _ _ (MM.mmatch_nonstack _ H H1)
      intro ofs0 n _
      exact Mem.loadbytes_store_other STORE _ _ _ (Or.inl (fun e => H (e ▸ H2)))
    cases PM with
    | pmatch_stk h => exact STK h
    | pmatch_stack h => exact STK h
    | pmatch_gl _ => exact DFL
    | pmatch_glo _ => exact DFL
    | pmatch_glob _ => exact DFL
    | pmatch_nonstack _ _ => exact DFL
    | pmatch_top _ => exact DFL
  · -- Top
    intro b0 H
    exact smatch_store bc _ _ _ _ _ _ _ _ _ STORE (MM.mmatch_top _ H) VM
  · -- Below
    rw [Mem.nextblock_store STORE]; exact MM.mmatch_below

theorem storev_sound :
    ∀ chunk m addr v m' am aaddr av,
    Mem.storev chunk m addr v = some m' →
    mmatch bc m am →
    vmatch bc addr aaddr →
    vmatch bc v av →
    mmatch bc m' (storev chunk am aaddr av) := by
  intro chunk m addr v m' am aaddr av H H0 H1 H2
  cases addr with
  | Vptr b ofs => exact store_sound bc _ _ _ _ _ _ _ _ _ H H0 (match_aptr_of_aval bc _ _ _ H1) H2
  | _ => cases H

theorem loadbytes_sound :
    ∀ m b ofs sz bytes am rm p,
    Mem.loadbytes m b (Ptrofs.unsigned ofs) sz = some bytes →
    romatch bc m rm →
    mmatch bc m am →
    pmatch bc b ofs p →
    ∀ b' ofs' q i, Fragment (Vptr b' ofs') q i ∈ bytes → pmatch bc b' ofs' (loadbytes am rm p) := by
  intro m b ofs sz bytes am rm p H H0 H1 H2 b' ofs' q i H3
  unfold loadbytes
  cases H2 with
  | @pmatch_gl id h =>
    -- Gl id ofs
    dsimp only
    cases RM : PTree.get id rm with
    | some ab =>
      obtain ⟨_, B, _⟩ := H0 _ _ _ h RM
      exact ablock_loadbytes_sound bc _ _ _ _ _ _ _ _ _ _ H B H3
    | none =>
      cases GL : PTree.get id am.am_glob with
      | some ab => exact ablock_loadbytes_sound bc _ _ _ _ _ _ _ _ _ _ H (H1.mmatch_glob _ _ _ h GL) H3
      | none =>
        exact smatch_loadbytes bc _ _ _ _ _ _ _ _ _ _ H
          (H1.mmatch_nonstack _ (by rw [h]; nofun) (by rw [h]; nofun)) H3
  | @pmatch_glo id h =>
    -- Glo id
    dsimp only
    cases RM : PTree.get id rm with
    | some ab =>
      obtain ⟨_, B, _⟩ := H0 _ _ _ h RM
      exact ablock_loadbytes_sound bc _ _ _ _ _ _ _ _ _ _ H B H3
    | none =>
      cases GL : PTree.get id am.am_glob with
      | some ab => exact ablock_loadbytes_sound bc _ _ _ _ _ _ _ _ _ _ H (H1.mmatch_glob _ _ _ h GL) H3
      | none =>
        exact smatch_loadbytes bc _ _ _ _ _ _ _ _ _ _ H
          (H1.mmatch_nonstack _ (by rw [h]; nofun) (by rw [h]; nofun)) H3
  | pmatch_glob h =>
    -- Glob
    exact smatch_loadbytes bc _ _ _ _ _ _ _ _ _ _ H
      (H1.mmatch_nonstack _ (by rw [h]; nofun) (by rw [h]; nofun)) H3
  | pmatch_stk h =>
    -- Stk ofs
    exact ablock_loadbytes_sound bc _ _ _ _ _ _ _ _ _ _ H (H1.mmatch_stack _ h) H3
  | pmatch_stack h =>
    -- Stack
    exact ablock_loadbytes_sound bc _ _ _ _ _ _ _ _ _ _ H (H1.mmatch_stack _ h) H3
  | pmatch_nonstack h1 h2 =>
    -- Nonstack
    exact smatch_loadbytes bc _ _ _ _ _ _ _ _ _ _ H (H1.mmatch_nonstack _ h1 h2) H3
  | pmatch_top h =>
    -- Top
    exact smatch_loadbytes bc _ _ _ _ _ _ _ _ _ _ H (H1.mmatch_top _ h) H3

theorem storebytes_sound :
    ∀ m b ofs bytes m' am p sz q,
    Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = some m' →
    mmatch bc m am →
    pmatch bc b ofs p →
    bytes.length = sz.toNat →
    (∀ b' ofs' qt i, Fragment (Vptr b' ofs') qt i ∈ bytes → pmatch bc b' ofs' q) →
    mmatch bc m' (storebytes am p sz q) := by
  intro m b ofs bytes m' am p sz q STORE MM PM LENGTH BYTES
  constructor
  · -- Stack
    intro b0 H
    have DFL : bc b ≠ BCstack → bmatch bc m' b0 am.am_stack := by
      intro H1
      apply bmatch_inv bc _ _ _ _ (MM.mmatch_stack _ H)
      intro ofs0 n hn
      exact Mem.loadbytes_storebytes_other STORE _ _ _ hn (Or.inl (fun e => H1 (e ▸ H)))
    cases PM with
    | pmatch_stk h =>
      have : b0 = b := bc.bc_stack _ _ H h
      subst this
      exact ablock_storebytes_sound bc _ _ _ _ _ _ _ _ STORE LENGTH BYTES (MM.mmatch_stack _ H)
    | pmatch_stack h =>
      have : b0 = b := bc.bc_stack _ _ H h
      subst this
      exact ablock_storebytes_anywhere_sound bc _ _ _ _ _ _ _ _ STORE BYTES (MM.mmatch_stack _ H)
    | pmatch_top h =>
      exact ablock_storebytes_anywhere_sound bc _ _ _ _ _ _ _ _ STORE BYTES (MM.mmatch_stack _ H)
    | pmatch_gl h => exact DFL (by rw [h]; nofun)
    | pmatch_glo h => exact DFL (by rw [h]; nofun)
    | pmatch_glob h => exact DFL (by rw [h]; nofun)
    | pmatch_nonstack h1 _ => exact DFL h1
  · -- Globals
    intro id ab b' H H0
    have DFL : bc b ≠ BCglob id → PTree.get id am.am_glob = some ab → bmatch bc m' b' ab := by
      intro H1 H2
      apply bmatch_inv bc _ _ _ _ (MM.mmatch_glob _ _ _ H H2)
      intro ofs0 n hn
      exact Mem.loadbytes_storebytes_other STORE _ _ _ hn (Or.inl (fun e => H1 (e ▸ H)))
    cases PM with
    | @pmatch_gl id0 h =>
      rcases ptree_get_set_some H0 with ⟨e, E⟩ | ⟨ne, H0'⟩
      · subst e E
        have : b' = b := bc.bc_glob _ _ _ H h
        subst this
        apply ablock_storebytes_sound bc _ _ _ _ _ _ _ _ STORE LENGTH BYTES
        cases GL : PTree.get id am.am_glob with
        | some ab0 => exact MM.mmatch_glob _ _ _ H GL
        | none =>
          exact ablock_init_sound bc _ _ _ (MM.mmatch_nonstack _ (by rw [H]; nofun) (by rw [H]; nofun))
      · exact DFL (by rw [h]; intro e; injection e with e; exact ne e.symm) H0'
    | @pmatch_glo id0 h =>
      rcases ptree_get_set_some H0 with ⟨e, E⟩ | ⟨ne, H0'⟩
      · subst e E
        have : b' = b := bc.bc_glob _ _ _ H h
        subst this
        apply ablock_storebytes_anywhere_sound bc _ _ _ _ _ _ _ _ STORE BYTES
        cases GL : PTree.get id am.am_glob with
        | some ab0 => exact MM.mmatch_glob _ _ _ H GL
        | none =>
          exact ablock_init_sound bc _ _ _ (MM.mmatch_nonstack _ (by rw [H]; nofun) (by rw [H]; nofun))
      · exact DFL (by rw [h]; intro e; injection e with e; exact ne e.symm) H0'
    | pmatch_glob h => dsimp only [storebytes] at H0; cases H0
    | pmatch_stk h => exact DFL (by rw [h]; nofun) H0
    | pmatch_stack h => exact DFL (by rw [h]; nofun) H0
    | pmatch_nonstack h1 h2 => dsimp only [storebytes] at H0; cases H0
    | pmatch_top h => dsimp only [storebytes] at H0; cases H0
  · -- Nonstack
    intro b0 H H1
    have DFL : smatch bc m' b0 (plub q am.am_nonstack) :=
      smatch_storebytes bc _ _ _ _ _ _ _ _ STORE (MM.mmatch_nonstack _ H H1) BYTES
    have STK : bc b = BCstack → smatch bc m' b0 am.am_nonstack := by
      intro H2
      apply smatch_inv bc _ _ _ _ (MM.mmatch_nonstack _ H H1)
      intro ofs0 n hn
      exact Mem.loadbytes_storebytes_other STORE _ _ _ hn (Or.inl (fun e => H (e ▸ H2)))
    cases PM with
    | pmatch_stk h => exact STK h
    | pmatch_stack h => exact STK h
    | pmatch_gl _ => exact DFL
    | pmatch_glo _ => exact DFL
    | pmatch_glob _ => exact DFL
    | pmatch_nonstack _ _ => exact DFL
    | pmatch_top _ => exact DFL
  · -- Top
    intro b0 H
    exact smatch_storebytes bc _ _ _ _ _ _ _ _ STORE (MM.mmatch_top _ H) BYTES
  · -- Below
    rw [Mem.nextblock_storebytes STORE]; exact MM.mmatch_below

theorem mmatch_ext :
    ∀ m am m',
    mmatch bc m am →
    (∀ b ofs n bytes, bc b ≠ BCinvalid → n ≥ 0 → Mem.loadbytes m' b ofs n = some bytes →
      Mem.loadbytes m b ofs n = some bytes) →
    Ple (Mem.nextblock m) (Mem.nextblock m') →
    mmatch bc m' am := by
  intro m am m' H H0 H1
  obtain ⟨S, G, N, T, B⟩ := H
  constructor
  · intro b h
    exact bmatch_ext bc _ _ _ _ (S _ h) (fun ofs n bytes h1 h2 => H0 _ _ _ _ (by rw [h]; nofun) h2 h1)
  · intro id ab b h1 h2
    exact bmatch_ext bc _ _ _ _ (G _ _ _ h1 h2) (fun ofs n bytes h3 h4 => H0 _ _ _ _ (by rw [h1]; nofun) h4 h3)
  · intro b h1 h2; exact smatch_ext bc _ _ _ _ (N _ h1 h2) (fun ofs n bytes h3 h4 => H0 _ _ _ _ h2 h4 h3)
  · intro b h; exact smatch_ext bc _ _ _ _ (T _ h) (fun ofs n bytes h3 h4 => H0 _ _ _ _ h h4 h3)
  · intro b h; have := B b h; extlia

theorem mmatch_free :
    ∀ m b lo hi m' am,
    Mem.free m b lo hi = some m' →
    mmatch bc m am →
    mmatch bc m' am := by
  intro m b lo hi m' am H H0
  apply mmatch_ext bc _ _ _ H0
  · intro b0 ofs n bytes _ _ h; exact Mem.loadbytes_free_2 H _ _ _ _ h
  · rw [Mem.nextblock_free H]; extlia

theorem mmatch_top' :
    ∀ m am, mmatch bc m am → mmatch bc m mtop := by
  intro m am H
  constructor
  · intro b h; exact ablock_init_sound bc _ _ _ (smatch_ge bc _ _ _ _ (H.mmatch_stack _ h).1 pge_top)
  · intro id ab b _ h; dsimp only [mtop, minit] at h; rw [PTree.gempty] at h; cases h
  · intro b h1 h2; exact smatch_ge bc _ _ _ _ (H.mmatch_nonstack _ h1 h2) pge_top
  · intro b h; exact smatch_ge bc _ _ _ _ (H.mmatch_top _ h) pge_top
  · exact H.mmatch_below

/-! Boolean equality -/

def mbeq (m1 m2 : amem) : Bool :=
  decide (m1.am_top = m2.am_top)
  && decide (m1.am_nonstack = m2.am_nonstack)
  && bbeq m1.am_stack m2.am_stack
  && PTree.beq bbeq m1.am_glob m2.am_glob

theorem mbeq_sound :
    ∀ m1 m2, mbeq m1 m2 = true → ∀ m, mmatch bc m m1 ↔ mmatch bc m m2 := by
  intro m1 m2 H m
  simp only [mbeq, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨H, H0⟩, H2⟩, H1⟩ := H
  rw [PTree.beq_correct] at H1
  constructor
  · intro M
    obtain ⟨S, G, N, T, B⟩ := M
    constructor
    · intro b h; exact (bbeq_sound bc _ _ H2 _ _).1 (S _ h)
    · intro id ab b h1 h2
      have := H1 id
      revert this; rw [h2]
      cases G1 : PTree.get id m1.am_glob with
      | none => intro this; cases this
      | some ab1 => intro this; exact (bbeq_sound bc _ _ this _ _).1 (G _ _ _ h1 G1)
    · intro b h1 h2; rw [← H0]; exact N _ h1 h2
    · intro b h; rw [← H]; exact T _ h
    · exact B
  · intro M
    obtain ⟨S, G, N, T, B⟩ := M
    constructor
    · intro b h; exact (bbeq_sound bc _ _ H2 _ _).2 (S _ h)
    · intro id ab b h1 h2
      have := H1 id
      revert this; rw [h2]
      cases G2 : PTree.get id m2.am_glob with
      | none => intro this; cases this
      | some ab2 => intro this; exact (bbeq_sound bc _ _ this _ _).2 (G _ _ _ h1 G2)
    · intro b h1 h2; rw [H0]; exact N _ h1 h2
    · intro b h; rw [H]; exact T _ h
    · exact B

/-! Least upper bound -/

def combine_ablock (ob1 ob2 : Option ablock) : Option ablock :=
  match ob1, ob2 with
  | some b1, some b2 => some (blub b1 b2)
  | _, _ => none

def mlub (m1 m2 : amem) : amem :=
  { am_stack := blub m1.am_stack m2.am_stack,
    am_glob := PTree.combine combine_ablock m1.am_glob m2.am_glob,
    am_nonstack := plub m1.am_nonstack m2.am_nonstack,
    am_top := plub m1.am_top m2.am_top }

theorem mmatch_lub_l :
    ∀ m x y, mmatch bc m x → mmatch bc m (mlub x y) := by
  intro m x y H
  obtain ⟨S, G, N, T, B⟩ := H
  constructor
  · intro b h; exact bmatch_lub_l bc _ _ _ _ (S _ h)
  · intro id ab b h1 h2
    dsimp only [mlub] at h2
    rw [PTree.gcombine _ rfl] at h2
    cases G1 : PTree.get id x.am_glob with
    | none => rw [G1] at h2; cases h2
    | some b1 =>
      cases G2 : PTree.get id y.am_glob with
      | none => rw [G1, G2] at h2; cases h2
      | some b2 =>
        rw [G1, G2] at h2; cases h2
        exact bmatch_lub_l bc _ _ _ _ (G _ _ _ h1 G1)
  · intro b h1 h2; exact smatch_lub_l bc _ _ _ _ (N _ h1 h2)
  · intro b h; exact smatch_lub_l bc _ _ _ _ (T _ h)
  · exact B

theorem mmatch_lub_r :
    ∀ m x y, mmatch bc m y → mmatch bc m (mlub x y) := by
  intro m x y H
  obtain ⟨S, G, N, T, B⟩ := H
  constructor
  · intro b h; exact bmatch_lub_r bc _ _ _ _ (S _ h)
  · intro id ab b h1 h2
    dsimp only [mlub] at h2
    rw [PTree.gcombine _ rfl] at h2
    cases G1 : PTree.get id x.am_glob with
    | none => rw [G1] at h2; cases h2
    | some b1 =>
      cases G2 : PTree.get id y.am_glob with
      | none => rw [G1, G2] at h2; cases h2
      | some b2 =>
        rw [G1, G2] at h2; cases h2
        exact bmatch_lub_r bc _ _ _ _ (G _ _ _ h1 G2)
  · intro b h1 h2; exact smatch_lub_r bc _ _ _ _ (N _ h1 h2)
  · intro b h; exact smatch_lub_r bc _ _ _ _ (T _ h)
  · exact B

end MATCH

-- Lean: `va_vmatch` again (the first one is local to section MATCH).
set_option hygiene false in
local macro "va_vmatch" : tactic => `(tactic| first
  | exact vmatch_i | exact vmatch_iu | exact vmatch_iu_undef
  | exact vmatch_l | exact vmatch_f | exact vmatch_s
  | exact vmatch_num_undef | exact vmatch_num_i | exact vmatch_num_l | exact vmatch_num_f
  | exact vmatch_num_s
  | exact vmatch_ptr_undef | exact vmatch_ifptr_undef | exact vmatch_ifptr_i | exact vmatch_ifptr_l
  | exact vmatch_ifptr_f | exact vmatch_ifptr_s
  | exact vmatch_Uns_undef | exact vmatch_Sgn_undef
  | exact vmatch_uns_undef bc _ _ | exact vmatch_sgn_undef bc _ _)

/-! # Nonaliasing tests. -/

/-- `pdisjoint p1 sz1 p2 sz2` returns `true` if there can be no overlap
    between a block of size `sz1` in the region characterized by `p1`
    and a block of size `sz2` in the region characterized by `p2`. -/
def pdisjoint (p1 : aptr) (sz1 : Int) (p2 : aptr) (sz2 : Int) : Bool :=
  match p1, p2 with
  | Pbot, _ => true
  | _, Pbot => true
  | Gl id1 ofs1, Gl id2 ofs2 =>
      if id1 = id2
      then decide (Ptrofs.unsigned ofs1 + sz1 ≤ Ptrofs.unsigned ofs2)
           || decide (Ptrofs.unsigned ofs2 + sz2 ≤ Ptrofs.unsigned ofs1)
      else true
  | Gl id1 _, Glo id2 => !(decide (id1 = id2))
  | Glo id1, Gl id2 _ => !(decide (id1 = id2))
  | Glo id1, Glo id2 => !(decide (id1 = id2))
  | Stk ofs1, Stk ofs2 =>
      decide (Ptrofs.unsigned ofs1 + sz1 ≤ Ptrofs.unsigned ofs2)
      || decide (Ptrofs.unsigned ofs2 + sz2 ≤ Ptrofs.unsigned ofs1)
  | Gl _ _, Stk _ | Gl _ _, Stack | Glo _, Stk _ | Glo _, Stack
  | Glob, Stk _ | Glob, Stack | Nonstack, Stk _ | Nonstack, Stack => true
  | Stk _, Gl _ _ | Stk _, Glo _ | Stk _, Glob | Stk _, Nonstack
  | Stack, Gl _ _ | Stack, Glo _ | Stack, Glob | Stack, Nonstack => true
  | _, _ => false

theorem pdisjoint_sound :
    ∀ (bc : block_classification) sz1 b1 ofs1 p1 sz2 b2 ofs2 p2,
    pdisjoint p1 sz1 p2 sz2 = true →
    pmatch bc b1 ofs1 p1 → pmatch bc b2 ofs2 p2 →
    b1 ≠ b2 ∨ Ptrofs.unsigned ofs1 + sz1 ≤ Ptrofs.unsigned ofs2
      ∨ Ptrofs.unsigned ofs2 + sz2 ≤ Ptrofs.unsigned ofs1 := by
  intro bc sz1 b1 ofs1 p1 sz2 b2 ofs2 p2 H H0 H1
  cases H0 <;> cases H1
  all_goals first
    | (cases H; done)
    | (left; intro e; subst e; simp_all only [reduceCtorEq, ne_eq, not_true_eq_false]; done)
    | (unfold pdisjoint at H; dsimp only at H; simp only [Bool.or_eq_true, decide_eq_true_eq] at H; right; exact H)
    | (unfold pdisjoint at H; dsimp only at H; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at H
       left; intro e; subst e; simp_all only [block_class.BCglob.injEq, not_true_eq_false]; done)
    | (unfold pdisjoint at H; dsimp only at H
       split at H
       · subst_vars; simp only [Bool.or_eq_true, decide_eq_true_eq] at H; right; exact H
       · left; intro e; subst e; simp_all only [block_class.BCglob.injEq, not_true_eq_false]; done)

/-- This is a stronger property of `pdisjoint`, guaranteeing nonaliasing
    even if the two pointers are considered in different, but compatible
    block classifications. -/
theorem pdisjoint_sound_strong :
    ∀ sz1 b1 ofs1 (bc1 : block_classification) p1 sz2 b2 ofs2 (bc2 : block_classification) p2 ge sp,
    pdisjoint p1 sz1 p2 sz2 = true →
    pmatch bc1 b1 ofs1 p1 → pmatch bc2 b2 ofs2 p2 →
    genv_match bc1 ge → bc1 sp = BCstack →
    genv_match bc2 ge → bc2 sp = BCstack →
    b1 ≠ b2 ∨ Ptrofs.unsigned ofs1 + sz1 ≤ Ptrofs.unsigned ofs2
      ∨ Ptrofs.unsigned ofs2 + sz2 ≤ Ptrofs.unsigned ofs1 := by
  -- Lean: Rocq goes through `Genv.find_invert_symbol`; here the injectivity of `find_symbol` is
  -- read off `genv_match bc1 ge` directly.
  have GLOB_GLOB : ∀ (bc1 bc2 : block_classification) ge b1 b2 id1 id2,
      genv_match bc1 ge → genv_match bc2 ge →
      bc1 b1 = BCglob id1 → bc2 b2 = BCglob id2 →
      id1 ≠ id2 → b1 ≠ b2 := by
    intro bc1 bc2 ge b1 b2 id1 id2 GE1 GE2 EQ1 EQ2 DIFF e
    subst e
    have F2 := (GE2.1 _ _).2 EQ2
    have E := (GE1.1 _ _).1 F2
    rw [EQ1] at E; injection E with E; exact DIFF E
  have GLOB_STACK : ∀ (bc1 bc2 : block_classification) (ge : genv) sp b1 b2 id,
      genv_match bc1 ge → bc1 sp = BCstack → bc2 sp = BCstack →
      bc1 b1 = BCglob id → bc2 b2 = BCstack →
      b1 ≠ b2 := by
    intro bc1 bc2 ge sp b1 b2 id _ SP1 SP2 EQ1 EQ2 e
    subst e
    have : b1 = sp := bc2.bc_stack _ _ EQ2 SP2
    subst this
    rw [SP1] at EQ1; cases EQ1
  have STACK_OTHER : ∀ (bc1 bc2 : block_classification) sp b1 b2,
      bc1 sp = BCstack → bc2 sp = BCstack →
      bc1 b1 = BCstack → bc2 b2 ≠ BCstack →
      b1 ≠ b2 := by
    intro bc1 bc2 sp b1 b2 SP1 SP2 EQ1 EQ2 e
    subst e
    have : b1 = sp := bc1.bc_stack _ _ EQ1 SP1
    subst this
    exact EQ2 SP2
  intro sz1 b1 ofs1 bc1 p1 sz2 b2 ofs2 bc2 p2 ge sp DISJ PM1 PM2 GE1 SP1 GE2 SP2
  cases PM1 <;> cases PM2
  all_goals first
    | (cases DISJ; done)
    | (left; exact GLOB_STACK _ _ _ _ _ _ _ GE1 SP1 SP2 ‹_› ‹_›)
    | (left; exact Ne.symm (GLOB_STACK _ _ _ _ _ _ _ GE2 SP2 SP1 ‹_› ‹_›))
    | (left; exact STACK_OTHER _ _ _ _ _ SP1 SP2 ‹_› ‹_›)
    | (left; exact Ne.symm (STACK_OTHER _ _ _ _ _ SP2 SP1 ‹_› ‹_›))
    | (unfold pdisjoint at DISJ; dsimp only at DISJ
       simp only [Bool.or_eq_true, decide_eq_true_eq] at DISJ; right; exact DISJ)
    | (unfold pdisjoint at DISJ; dsimp only at DISJ
       simp only [Bool.not_eq_true', decide_eq_false_iff_not] at DISJ
       left; exact GLOB_GLOB _ _ _ _ _ _ _ GE1 GE2 ‹_› ‹_› DISJ)
    | (unfold pdisjoint at DISJ; dsimp only at DISJ
       split at DISJ
       · subst_vars; simp only [Bool.or_eq_true, decide_eq_true_eq] at DISJ; right; exact DISJ
       · left; exact GLOB_GLOB _ _ _ _ _ _ _ GE1 GE2 ‹_› ‹_› ‹_›)

/-! # Monotonicity properties when the block classification changes. -/

theorem genv_match_exten :
    ∀ ge (bc1 bc2 : block_classification),
    genv_match bc1 ge →
    (∀ b id, bc1 b = BCglob id ↔ bc2 b = BCglob id) →
    (∀ b, bc1 b = BCother → bc2 b = BCother) →
    genv_match bc2 ge := by
  intro ge bc1 bc2 H H0 H1
  obtain ⟨A, B⟩ := H
  constructor
  · intro id b; rw [← H0]; exact A _ _
  · intro b h
    obtain ⟨B1, B2⟩ := B b h
    cases BC1 : bc1 b with
    | BCinvalid => exact absurd BC1 B1
    | BCglob id => rw [(H0 _ _).1 BC1]; exact ⟨nofun, nofun⟩
    | BCstack => exact absurd BC1 B2
    | BCother => rw [H1 _ BC1]; exact ⟨nofun, nofun⟩

theorem romatch_exten :
    ∀ (bc1 bc2 : block_classification) m rm,
    romatch bc1 m rm →
    (∀ b id, bc2 b = BCglob id ↔ bc1 b = BCglob id) →
    romatch bc2 m rm := by
  intro bc1 bc2 m rm H H0 b id ab H1 H2
  rw [H0] at H1
  obtain ⟨A, B, C⟩ := H _ _ _ H1 H2
  refine ⟨A, ?_, C⟩
  have PM : ∀ b ofs p, pmatch bc1 b ofs p → pmatch bc1 b ofs ab.ab_summary → pmatch bc2 b ofs p := by
    intro b0 ofs p H3 H4
    have H5 : pmatch bc1 b0 ofs Glob := pmatch_ge bc1 _ _ _ _ A H4
    cases H5 with
    | pmatch_glob h =>
      have E : ∀ i, bc1 b0 = BCglob i → bc2 b0 = BCglob i := fun i hi => (H0 _ _).2 hi
      have H6 := E _ h
      cases H3 with
      | pmatch_gl h' => exact pmatch_gl (E _ h')
      | pmatch_glo h' => exact pmatch_glo (E _ h')
      | pmatch_glob h' => exact pmatch_glob (E _ h')
      | pmatch_stk h' => rw [h] at h'; cases h'
      | pmatch_stack h' => rw [h] at h'; cases h'
      | pmatch_nonstack _ _ => exact pmatch_nonstack (by rw [H6]; nofun) (by rw [H6]; nofun)
      | pmatch_top _ => exact pmatch_top (by rw [H6]; nofun)
  have VM : ∀ v x, vmatch bc1 v x → vmatch bc1 v (Ifptr ab.ab_summary) → vmatch bc2 v x := by
    intro v x H3 H4
    cases H3 with
    | vmatch_ptr h => cases H4 with | vmatch_ifptr_p h' => exact vmatch_ptr (PM _ _ _ h h')
    | vmatch_ifptr_p h => cases H4 with | vmatch_ifptr_p h' => exact vmatch_ifptr_p (PM _ _ _ h h')
    | vmatch_Uns h1 h2 => exact vmatch_Uns h1 h2
    | vmatch_Sgn h1 h2 => exact vmatch_Sgn h1 h2
    | _ => va_vmatch
  obtain ⟨⟨B1, B2⟩, B3⟩ := B
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro chunk ofs v h; exact VM _ _ (B1 _ _ _ h) (B1 _ _ _ h)
  · intro ofs b' ofs' q i h; exact PM _ _ _ (B2 _ _ _ _ _ h) (B2 _ _ _ _ _ h)
  · intro chunk ofs v h; exact VM _ _ (B3 _ _ _ h) (B1 _ _ _ h)

def bc_incr (bc1 bc2 : block_classification) : Prop :=
  ∀ b, bc1 b ≠ BCinvalid → bc2 b = bc1 b

section MATCH_INCR

variable (bc1 bc2 : block_classification)
variable (INCR : bc_incr bc1 bc2)
include INCR

theorem pmatch_incr : ∀ b ofs p, pmatch bc1 b ofs p → pmatch bc2 b ofs p := by
  intro b ofs p H
  cases H with
  | pmatch_gl h => exact pmatch_gl (by rw [INCR _ (by rw [h]; nofun)]; exact h)
  | pmatch_glo h => exact pmatch_glo (by rw [INCR _ (by rw [h]; nofun)]; exact h)
  | pmatch_glob h => exact pmatch_glob (by rw [INCR _ (by rw [h]; nofun)]; exact h)
  | pmatch_stk h => exact pmatch_stk (by rw [INCR _ (by rw [h]; nofun)]; exact h)
  | pmatch_stack h => exact pmatch_stack (by rw [INCR _ (by rw [h]; nofun)]; exact h)
  | pmatch_nonstack h1 h2 =>
    exact pmatch_nonstack (by rw [INCR _ h2]; exact h1) (by rw [INCR _ h2]; exact h2)
  | pmatch_top h => exact pmatch_top (by rw [INCR _ h]; exact h)

theorem vmatch_incr : ∀ v x, vmatch bc1 v x → vmatch bc2 v x := by
  intro v x H
  cases H with
  | vmatch_ptr h => exact vmatch_ptr (pmatch_incr bc1 bc2 INCR _ _ _ h)
  | vmatch_ifptr_p h => exact vmatch_ifptr_p (pmatch_incr bc1 bc2 INCR _ _ _ h)
  | vmatch_Uns h1 h2 => exact vmatch_Uns h1 h2
  | vmatch_Sgn h1 h2 => exact vmatch_Sgn h1 h2
  | _ => va_vmatch

theorem smatch_incr : ∀ m b p, smatch bc1 m b p → smatch bc2 m b p := by
  intro m b p H
  obtain ⟨A, B⟩ := H
  constructor
  · intro chunk ofs v h; exact vmatch_incr bc1 bc2 INCR _ _ (A _ _ _ h)
  · intro ofs b' ofs' q i h; exact pmatch_incr bc1 bc2 INCR _ _ _ (B _ _ _ _ _ h)

theorem bmatch_incr : ∀ m b ab, bmatch bc1 m b ab → bmatch bc2 m b ab := by
  intro m b ab H
  obtain ⟨B1, B2⟩ := H
  exact ⟨smatch_incr bc1 bc2 INCR _ _ _ B1, fun chunk ofs v h => vmatch_incr bc1 bc2 INCR _ _ (B2 _ _ _ h)⟩

end MATCH_INCR

/-! # Matching and memory injections. -/

def inj_of_bc (bc : block_classification) : meminj :=
  fun b => match bc b with | BCinvalid => none | _ => some (b, 0)

theorem inj_of_bc_valid :
    ∀ (bc : block_classification) b, bc b ≠ BCinvalid → inj_of_bc bc b = some (b, 0) := by
  intro bc b H
  unfold inj_of_bc
  cases hb : bc b with
  | BCinvalid => exact absurd hb H
  | _ => rfl

theorem inj_of_bc_inv :
    ∀ (bc : block_classification) b b' delta,
    inj_of_bc bc b = some (b', delta) → bc b ≠ BCinvalid ∧ b' = b ∧ delta = 0 := by
  intro bc b b' delta H
  unfold inj_of_bc at H
  cases hb : bc b <;> rw [hb] at H <;>
    simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at H <;>
    (obtain ⟨rfl, rfl⟩ := H; exact ⟨nofun, rfl, rfl⟩)

theorem pmatch_inj :
    ∀ bc b ofs p, pmatch bc b ofs p → inj_of_bc bc b = some (b, 0) := by
  intro bc b ofs p H
  apply inj_of_bc_valid
  cases H <;> (rename_i h; first | (rw [h]; nofun) | exact h)

theorem vmatch_inj :
    ∀ bc v x, vmatch bc v x → Val.inject (inj_of_bc bc) v v := by
  intro bc v x H
  cases H with
  | vmatch_ptr h => exact .inject_ptr _ _ _ _ _ (pmatch_inj _ _ _ _ h) (Ptrofs.add_zero _).symm
  | vmatch_ifptr_p h => exact .inject_ptr _ _ _ _ _ (pmatch_inj _ _ _ _ h) (Ptrofs.add_zero _).symm
  | _ =>
    first
    | exact .inject_int _ | exact .inject_long _ | exact .inject_float _ | exact .inject_single _
    | exact .val_inject_undef _

theorem vmatch_list_inj :
    ∀ bc vl xl, list_forall2 (vmatch bc) vl xl → Val.inject_list (inj_of_bc bc) vl vl := by
  intro bc vl xl H
  induction H with
  | list_forall2_nil => exact .inject_list_nil
  | list_forall2_cons _ _ _ _ h _ ih => exact .inject_list_cons (vmatch_inj _ _ _ h) ih

theorem mmatch_inj :
    ∀ bc m am, mmatch bc m am → bc_below bc (Mem.nextblock m) → Mem.inject (inj_of_bc bc) m m := by
  intro bc m am H H0
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- perms
    intro b1 b2 delta ofs k p H1 H2
    obtain ⟨_, B, C⟩ := inj_of_bc_inv _ _ _ _ H1; subst B C
    rw [_root_.Int.add_zero]; exact H2
  · -- alignment
    intro b1 b2 delta chunk ofs p H1 _
    obtain ⟨_, B, C⟩ := inj_of_bc_inv _ _ _ _ H1; subst B C
    exact Int.dvd_zero _
  · -- contents
    intro b1 ofs b2 delta H1 H2
    obtain ⟨A, B, C⟩ := inj_of_bc_inv _ _ _ _ H1; subst B C
    rw [_root_.Int.add_zero]
    have LB : Mem.loadbytes m b2 ofs 1 = some [ZMap.get ofs (PMap.get b2 m.mem_contents)] := by
      unfold Mem.loadbytes
      rw [if_pos ((Mem.rangePerm_iff _ _ _ _ _ _).2 (fun ofs0 h => by
        have : ofs0 = ofs := by omega
        subst this; exact H2))]
      rfl
    generalize ZMap.get ofs (PMap.get b2 m.mem_contents) = mv at LB ⊢
    cases mv with
    | Undef => exact .memval_inject_undef _
    | Byte n => exact .memval_inject_byte _
    | Fragment v q n =>
      apply memval_inject.memval_inject_frag
      cases v with
      | Vptr b i =>
        have PM : pmatch bc b i Ptop :=
          pmatch_top' bc _ _ _ ((H.mmatch_top _ A).2 _ _ _ _ _ LB)
        exact vmatch_inj bc _ _ (vmatch_ifptr_p PM)
      | _ => constructor
  · -- free blocks
    intro b hb
    simp only [inj_of_bc, bc_below_invalid b bc _ hb H0]
  · -- mapped blocks
    intro b b' delta H1
    obtain ⟨A, B, C⟩ := inj_of_bc_inv _ _ _ _ H1; subst B C
    exact H0 _ A
  · -- overlap
    intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2 H1 H2 H3 _ _
    obtain ⟨_, B, C⟩ := inj_of_bc_inv _ _ _ _ H2; subst B C
    obtain ⟨_, B', C'⟩ := inj_of_bc_inv _ _ _ _ H3; subst B' C'
    exact Or.inl H1
  · -- overflow
    intro b b' delta ofs H1 _
    obtain ⟨_, B, C⟩ := inj_of_bc_inv _ _ _ _ H1; subst B C
    have := Ptrofs.unsigned_range_2 ofs
    refine ⟨by omega, by omega, by omega⟩
  · -- perm inv
    intro b1 ofs b2 delta k p H1 H2
    obtain ⟨_, B, C⟩ := inj_of_bc_inv _ _ _ _ H1; subst B C
    rw [_root_.Int.add_zero] at H2; exact Or.inl H2

theorem inj_of_bc_preserves_globals :
    ∀ bc (ge : genv), genv_match bc ge → Events.meminj_preserves_globals ge (inj_of_bc bc) := by
  intro bc ge H
  obtain ⟨A, B⟩ := H
  refine ⟨?_, ?_, ?_⟩
  · intro id b h
    apply inj_of_bc_valid
    rw [(A _ _).1 h]; nofun
  · intro b gv h
    apply inj_of_bc_valid
    rw [Genv.find_var_info_iff] at h
    exact (B _ (ge.genv_defs_range _ _ h)).1
  · intro b1 b2 delta gv _ h
    obtain ⟨_, Q, _⟩ := inj_of_bc_inv _ _ _ _ h
    exact Q

theorem pmatch_inj_top :
    ∀ bc b b' delta ofs, inj_of_bc bc b = some (b', delta) → pmatch bc b ofs Ptop := by
  intro bc b b' delta ofs H
  obtain ⟨A, _, _⟩ := inj_of_bc_inv _ _ _ _ H
  exact pmatch_top A

theorem vmatch_inj_top :
    ∀ bc v v', Val.inject (inj_of_bc bc) v v' → vmatch bc v Vtop := by
  intro bc v v' H
  cases H with
  | inject_ptr b1 ofs1 b2 ofs2 delta h _ => exact vmatch_ifptr_p (pmatch_inj_top _ _ _ _ _ h)
  | _ => va_vmatch

theorem mmatch_inj_top :
    ∀ bc m m', Mem.inject (inj_of_bc bc) m m' → mmatch bc m mtop := by
  intro bc m m' H
  have SM : ∀ b, bc b ≠ BCinvalid → smatch bc m b Ptop := by
    intro b h
    constructor
    · intro chunk ofs v H0
      obtain ⟨v', _, B⟩ := Mem.load_inject _ _ _ _ _ _ _ _ _ H H0 (inj_of_bc_valid _ _ h)
      exact vmatch_inj_top _ _ _ B
    · intro ofs b' ofs' q i H0
      obtain ⟨bytes', _, B⟩ := Mem.loadbytes_inject _ _ _ _ _ _ _ _ _ H H0 (inj_of_bc_valid _ _ h)
      cases B with
      | list_forall2_cons _ _ _ _ hm _ =>
        cases hm with
        | memval_inject_frag _ _ _ _ hv =>
          cases hv with
          | inject_ptr _ _ _ _ _ hf _ => exact pmatch_inj_top _ _ _ _ _ hf
  constructor
  · intro b h; exact ablock_init_sound bc _ _ _ (SM _ (by rw [h]; nofun))
  · intro id ab b _ h; dsimp only [mtop, minit] at h; rw [PTree.gempty] at h; cases h
  · intro b _ h; exact SM _ h
  · intro b h; exact SM _ h
  · intro b h; exact Mem.valid_block_inject_1 _ _ _ _ _ _ (inj_of_bc_valid _ _ h) H

/-! # Abstracting RTL register environments -/

/-! Lean: `Module AVal <: SEMILATTICE_WITH_TOP` (CONVENTIONS §5); packaged as `AVal.instSEMILATTICE_WITH_TOP`. -/
namespace AVal

abbrev t := aval
def eq (x y : t) := (x = y)
theorem eq_refl : ∀ x, eq x x := fun x => @Eq.refl t x
theorem eq_sym : ∀ x y, eq x y → eq y x := fun _ _ h => @Eq.symm t _ _ h
theorem eq_trans : ∀ x y z, eq x y → eq y z → eq x z := fun _ _ _ h1 h2 => @Eq.trans t _ _ _ h1 h2
def beq (x y : t) : Bool := decide (x = y)
theorem beq_correct : ∀ x y, beq x y = true → eq x y := by
  unfold beq; intro x y H; exact (of_decide_eq_true H : x = y)
def ge := vge
theorem ge_refl : ∀ x y, eq x y → ge x y := by
  unfold eq ge; intro x y H; subst H; apply vge_refl
theorem ge_trans : ∀ x y z, ge x y → ge y z → ge x z := by
  unfold ge; intro x y z H H0; exact vge_trans _ _ _ H H0
def bot : t := Vbot
theorem ge_bot : ∀ x, ge x bot := by
  intro x; exact vge_bot
def top : t := Vtop
theorem ge_top : ∀ x, ge top x := by
  intro x; apply vge_top
def lub := vlub
theorem ge_lub_left : ∀ x y, ge (lub x y) x := vge_lub_l
theorem ge_lub_right : ∀ x y, ge (lub x y) y := vge_lub_r

def instSEMILATTICE_WITH_TOP : SEMILATTICE_WITH_TOP where
  t := t
  eq := eq
  eq_refl := eq_refl
  eq_sym := eq_sym
  eq_trans := eq_trans
  beq := beq
  beq_correct := beq_correct
  ge := ge
  ge_refl := ge_refl
  ge_trans := ge_trans
  bot := bot
  ge_bot := ge_bot
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right
  top := top
  ge_top := ge_top

end AVal

/-! Lean: `Module AE := LPMap(AVal)` (CONVENTIONS §5): abbrevs specialising `LPMap` to `AVal`. -/
namespace AE
abbrev L := AVal.instSEMILATTICE_WITH_TOP
abbrev t := LPMap.t L
abbrev Bot : t := LPMap.t'.Bot
abbrev Top_except : PTree.t aval → t := @LPMap.t'.Top_except L
abbrev get (p : positive) (x : t) : aval := LPMap.get L p x
abbrev set (p : positive) (v : aval) (x : t) : t := LPMap.set L p v x
abbrev gsspec := LPMap.gsspec L
abbrev eq := LPMap.eq L
abbrev eq_refl := LPMap.eq_refl L
abbrev eq_sym := LPMap.eq_sym L
abbrev eq_trans := LPMap.eq_trans L
abbrev beq := LPMap.beq L
abbrev beq_correct := LPMap.beq_correct L
abbrev ge := LPMap.ge L
abbrev ge_refl := LPMap.ge_refl L
abbrev ge_trans := LPMap.ge_trans L
abbrev bot := LPMap.bot L
abbrev get_bot := LPMap.get_bot L
abbrev ge_bot := LPMap.ge_bot L
abbrev top := LPMap.top L
abbrev get_top := LPMap.get_top L
abbrev ge_top := LPMap.ge_top L
abbrev lub := LPMap.lub L
abbrev ge_lub_left := LPMap.ge_lub_left L
abbrev ge_lub_right := LPMap.ge_lub_right L
end AE

abbrev aenv := AE.t

/-- Lean: the key `0` is not a `positive`; `PTree` treats it as absent, so `PMap.get 0` and
`AE.get 0` ignore updates. The two lemmas below are Rocq's `gsspec` without the positivity premise. -/
private theorem pmap_gsspec0 {A : Type} (q p : positive) (v : A) (m : PMap.t A) :
    PMap.get q (PMap.set p v m) = if q = p ∧ q ≠ 0 then v else PMap.get q m := by
  by_cases hq : q = 0
  · subst hq
    simp only [if_neg (show ¬ ((0 : positive) = p ∧ (0 : positive) ≠ 0) from fun h => h.2 rfl)]
    simp only [PMap.get, PMap.set, ptree_get_zero]
  · rw [PMap.gsspec q (Nat.pos_of_ne_zero hq)]
    by_cases e : q = p
    · simp only [if_pos e, if_pos (show q = p ∧ q ≠ 0 from ⟨e, hq⟩)]
    · simp only [if_neg e, if_neg (show ¬ (q = p ∧ q ≠ 0) from fun h => e h.1)]

private theorem ae_get_zero : ∀ (x : aenv), x ≠ AE.Bot → AE.get 0 x = AVal.top := by
  intro x H
  cases x with
  | Bot => exact absurd rfl H
  | Top_except m => simp only [AE.get, LPMap.get, ptree_get_zero]; rfl

private theorem ae_set_ne_bot :
    ∀ (p : positive) v (x : aenv), x ≠ AE.Bot → ¬ AVal.eq v AVal.bot → AE.set p v x ≠ AE.Bot := by
  intro p v x H H0
  cases x with
  | Bot => exact absurd rfl H
  | Top_except m =>
    simp only [AE.set, LPMap.set]
    split
    · rename_i h; exact absurd (AE.L.beq_correct _ _ h) H0
    · nofun

private theorem ae_gsspec0 :
    ∀ (p : positive) (v : aval) (x : aenv) (q : positive), x ≠ AE.Bot → ¬ AVal.eq v AVal.bot →
    AE.get q (AE.set p v x) = if q = p ∧ q ≠ 0 then v else AE.get q x := by
  intro p v x q H H0
  by_cases hq : q = 0
  · subst hq
    simp only [if_neg (show ¬ ((0 : positive) = p ∧ (0 : positive) ≠ 0) from fun h => h.2 rfl)]
    rw [ae_get_zero _ (ae_set_ne_bot _ _ _ H H0), ae_get_zero _ H]
  · have E : AE.get q (AE.set p v x) = (if q = p then v else AE.get q x) :=
      AE.gsspec p v x q (Nat.pos_of_ne_zero hq) H H0
    rw [E]
    by_cases e : q = p
    · simp only [if_pos e, if_pos (show q = p ∧ q ≠ 0 from ⟨e, hq⟩)]
    · simp only [if_neg e, if_neg (show ¬ (q = p ∧ q ≠ 0) from fun h => e h.1)]

section MATCHENV

variable (bc : block_classification)

def ematch (e : regset) (ae : aenv) : Prop :=
  ∀ r, vmatch bc e#r (AE.get r ae)

theorem ematch_ge :
    ∀ e ae1 ae2,
    ematch bc e ae1 → AE.ge ae2 ae1 → ematch bc e ae2 := by
  intro e ae1 ae2 H H0 r
  exact vmatch_ge bc _ _ _ (H0 r) (H r)

theorem ematch_update :
    ∀ e ae v av r,
    ematch bc e ae → vmatch bc v av → ematch bc (e#r <- v) (AE.set r av ae) := by
  intro e ae v av r H H0 r0
  have NB : ae ≠ AE.Bot := by
    intro E; subst E; have := H 1; generalize e#1 = v at this; cases this
  have NV : ¬ AVal.eq av AVal.bot := by
    intro E; unfold AVal.eq at E; subst E; cases H0
  rw [pmap_gsspec0, ae_gsspec0 _ _ _ _ NB NV]
  by_cases h : r0 = r ∧ r0 ≠ 0
  · simp only [if_pos h, if_pos h]; exact H0
  · simp only [if_neg h, if_neg h]; exact H r0

def einit_regs (rl : List reg) (tl : List xtype) : aenv :=
  match rl, tl with
  | [], _ => AE.top
  | r1 :: rs, t1 :: ts =>
      let a1 :=
        if Conventions1.parameter_needs_normalization t1
        then Ifptr Nonstack
        else of_xtype t1 Nonstack
      AE.set r1 a1 (einit_regs rs ts)
  | r1 :: rs, [] => AE.set r1 (Ifptr Nonstack) (einit_regs rs [])

theorem ematch_init :
    ∀ rl vl tl,
    Val.has_argtype_list vl tl →
    (∀ v, v ∈ vl → vmatch bc v (Ifptr Nonstack)) →
    ematch bc (init_regs vl rl) (einit_regs rl tl) := by
  -- Rocq: Local Opaque Conventions1.parameter_needs_normalization.
  have A : ∀ rs ae, ematch bc rs ae → ae ≠ AE.Bot := by
    intro rs ae H EQ; subst EQ; have := H 1; generalize rs#1 = v at this; cases this
  have B : ¬ AVal.eq (Ifptr Nonstack) AVal.bot := by intro h; cases h
  have C : ∀ t, ¬ AVal.eq (of_xtype t Nonstack) AVal.bot := by
    intro t h; cases t <;> cases h
  intro rl
  induction rl with
  | nil =>
    intro vl tl T V r
    show vmatch bc (Regmap.get r (init_regs vl [])) (AE.get r AE.top)
    have : init_regs vl [] = Regmap.init Vundef := by cases vl <;> rfl
    rw [this, Regmap.gi]
    exact vmatch_ifptr_undef
  | cons a rl IHrl =>
    intro vl tl T V
    unfold Val.has_argtype_list at T
    cases T with
    | list_forall2_nil =>
      have REC : ematch bc (init_regs [] rl) (einit_regs rl []) :=
        IHrl [] [] list_forall2_nil (fun v h => by cases h)
      have E : init_regs [] rl = Regmap.init Vundef := by cases rl <;> rfl
      rw [E] at REC
      intro r
      show vmatch bc (Regmap.get r (Regmap.init Vundef))
        (AE.get r (AE.set a (Ifptr Nonstack) (einit_regs rl [])))
      rw [ae_gsspec0 _ _ _ _ (A _ _ REC) B]
      by_cases h : r = a ∧ r ≠ 0
      · simp only [if_pos h, Regmap.gi]; exact vmatch_ifptr_undef
      · simp only [if_neg h]; exact REC r
    | list_forall2_cons a1 al b1 bl hb T' =>
      have REC : ematch bc (init_regs al rl) (einit_regs rl bl) :=
        IHrl _ _ T' (fun v h => V v (List.mem_cons_of_mem _ h))
      have NB : ¬ AVal.eq (if Conventions1.parameter_needs_normalization b1 then Ifptr Nonstack
          else of_xtype b1 Nonstack) AVal.bot := by
        split
        · exact B
        · exact C _
      intro r
      show vmatch bc (Regmap.get r (Regmap.set a a1 (init_regs al rl)))
        (AE.get r (AE.set a (if Conventions1.parameter_needs_normalization b1 then Ifptr Nonstack
          else of_xtype b1 Nonstack) (einit_regs rl bl)))
      rw [pmap_gsspec0, ae_gsspec0 _ _ _ _ (A _ _ REC) NB]
      by_cases h : r = a ∧ r ≠ 0
      · simp only [if_pos h, if_pos h]
        split
        · exact V a1 List.mem_cons_self
        · exact of_xtype_arg_sound bc _ _ _ hb (V a1 List.mem_cons_self)
      · simp only [if_neg h, if_neg h]; exact REC r

def eforget (rl : List reg) (ae : aenv) : aenv :=
  match rl with
  | [] => ae
  | r1 :: rs => eforget rs (AE.set r1 Vtop ae)

theorem eforget_ge :
    ∀ rl ae, AE.ge (eforget rl ae) ae := by
  intro rl
  induction rl with
  | nil => intro ae p; exact AVal.ge_refl _ _ (AVal.eq_refl _)
  | cons a rl IHrl =>
    intro ae p
    cases ae with
    | Bot => exact AVal.ge_bot _
    | Top_except m =>
      refine AVal.ge_trans _ _ _ (IHrl _ p) ?_
      have NB : (AE.Top_except m : aenv) ≠ AE.Bot := by intro h; cases h
      have NV : ¬ AVal.eq Vtop AVal.bot := by intro h; cases h
      show AVal.ge (AE.get p (AE.set a Vtop (AE.Top_except m))) (AE.get p (AE.Top_except m))
      rw [ae_gsspec0 _ _ _ _ NB NV]
      by_cases h : p = a ∧ p ≠ 0
      · simp only [if_pos h]; exact AVal.ge_top _
      · simp only [if_neg h]; exact AVal.ge_refl _ _ (AVal.eq_refl _)

theorem ematch_forget :
    ∀ e rl ae, ematch bc e ae → ematch bc e (eforget rl ae) := by
  intro e rl ae H
  exact ematch_ge bc _ _ _ H (eforget_ge _ _)

end MATCHENV

theorem ematch_incr :
    ∀ bc bc' e ae, ematch bc e ae → bc_incr bc bc' → ematch bc' e ae := by
  intro bc bc' e ae H H0 r
  exact vmatch_incr bc bc' H0 _ _ (H r)

/-! # Lattice for dataflow analysis -/

/-! Lean: `Module VA <: SEMILATTICE` (CONVENTIONS §5); packaged as `VA.instSEMILATTICE`. -/
namespace VA

inductive t' : Type where
  | Bot
  | State (ae : aenv) (am : amem)
  deriving Inhabited

export t' (Bot State)

abbrev t := t'

def eq (x y : t) : Prop :=
  match x, y with
  | Bot, Bot => True
  | State ae1 am1, State ae2 am2 =>
      AE.eq ae1 ae2 ∧ ∀ bc m, mmatch bc m am1 ↔ mmatch bc m am2
  | _, _ => False

theorem eq_refl : ∀ x, eq x x := by
  intro x
  cases x with
  | Bot => trivial
  | State ae am => exact ⟨AE.eq_refl _, fun _ _ => Iff.rfl⟩

theorem eq_sym : ∀ x y, eq x y → eq y x := by
  intro x y H
  cases x <;> cases y <;> (try exact H)
  obtain ⟨A, B⟩ := H
  exact ⟨AE.eq_sym _ _ A, fun bc m => (B bc m).symm⟩

theorem eq_trans : ∀ x y z, eq x y → eq y z → eq x z := by
  intro x y z H1 H2
  cases x <;> cases y <;> cases z <;> simp only [eq] at H1 H2 ⊢ <;>
    first
    | trivial
    | exact ⟨AE.eq_trans _ _ _ H1.1 H2.1, fun bc m => (H1.2 bc m).trans (H2.2 bc m)⟩

def beq (x y : t) : Bool :=
  match x, y with
  | Bot, Bot => true
  | State ae1 am1, State ae2 am2 => AE.beq ae1 ae2 && mbeq am1 am2
  | _, _ => false

theorem beq_correct : ∀ x y, beq x y = true → eq x y := by
  intro x y H
  cases x <;> cases y <;> simp only [beq, Bool.and_eq_true, reduceCtorEq] at H
  · trivial
  · obtain ⟨H1, H2⟩ := H
    exact ⟨AE.beq_correct _ _ H1, fun bc m => mbeq_sound bc _ _ H2 m⟩

def ge (x y : t) : Prop :=
  match x, y with
  | _, Bot => True
  | Bot, _ => False
  | State ae1 am1, State ae2 am2 => AE.ge ae1 ae2 ∧ ∀ bc m, mmatch bc m am2 → mmatch bc m am1

theorem ge_refl : ∀ x y, eq x y → ge x y := by
  intro x y H
  cases x <;> cases y <;> simp only [eq, ge] at H ⊢
  obtain ⟨A, B⟩ := H
  exact ⟨AE.ge_refl _ _ A, fun bc m h => (B bc m).2 h⟩

theorem ge_trans : ∀ x y z, ge x y → ge y z → ge x z := by
  intro x y z H1 H2
  cases x <;> cases y <;> cases z <;> simp only [ge] at H1 H2 ⊢
  exact ⟨AE.ge_trans _ _ _ H1.1 H2.1, fun bc m h => H1.2 bc m (H2.2 bc m h)⟩

def bot : t := Bot

theorem ge_bot : ∀ x, ge x bot := by
  intro x; cases x <;> trivial

def lub (x y : t) : t :=
  match x, y with
  | Bot, _ => y
  | _, Bot => x
  | State ae1 am1, State ae2 am2 => State (AE.lub ae1 ae2) (mlub am1 am2)

theorem ge_lub_left : ∀ x y, ge (lub x y) x := by
  intro x y
  cases x with
  | Bot => cases y <;> trivial
  | State ae1 am1 =>
    cases y with
    | Bot => exact ge_refl _ _ (eq_refl _)
    | State ae2 am2 =>
      exact ⟨AE.ge_lub_left _ _, fun bc m h => mmatch_lub_l bc _ _ _ h⟩

theorem ge_lub_right : ∀ x y, ge (lub x y) y := by
  intro x y
  cases x with
  | Bot => exact ge_refl _ _ (eq_refl _)
  | State ae1 am1 =>
    cases y with
    | Bot => trivial
    | State ae2 am2 =>
      exact ⟨AE.ge_lub_right _ _, fun bc m h => mmatch_lub_r bc _ _ _ h⟩

def instSEMILATTICE : SEMILATTICE where
  t := t
  eq := eq
  eq_refl := eq_refl
  eq_sym := eq_sym
  eq_trans := eq_trans
  beq := beq
  beq_correct := beq_correct
  ge := ge
  ge_refl := ge_refl
  ge_trans := ge_trans
  bot := bot
  ge_bot := ge_bot
  lub := lub
  ge_lub_left := ge_lub_left
  ge_lub_right := ge_lub_right

end VA

-- Rocq: Global Hint Constructors cmatch : va.
-- Rocq: Global Hint Constructors pmatch: va.
-- Rocq: Global Hint Constructors vmatch: va.
-- Rocq: Global Hint Resolve cnot_sound symbol_address_sound shl_sound ... maskzero_sound : va.

end CompCert.ValueDomain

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
import CompCert.lib.FSetAVLplus
import CompCert.lib.Coqlib
import CompCert.lib.Ordered
import CompCert.lib.Maps
import CompCert.common.Errors
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.common.AST
import CompCert.lib.Lattice
import CompCert.backend.Kildall
import CompCert.common.Memdata
import CompCert.x86_64.Archi
import CompCert.x86.Op
import CompCert.backend.Registers
import CompCert.backend.RTL
import CompCert.backend.Locations
import CompCert.backend.Conventions
import CompCert.backend.RTLtyping
import CompCert.backend.LTL

-- Lean port of CompCert 3.17 backend/Allocation.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Allocation

/-! Register allocation by external oracle and a posteriori validation. -/

-- Rocq: From Coq Require Import FSets.
-- Rocq: Require Import FSetAVLplus.
-- Rocq: Require Import Coqlib Ordered Maps Errors Integers Floats.
-- Rocq: Require Import AST Lattice Kildall Memdata.
-- Rocq: Require Archi.
-- Rocq: Require Import Op Registers RTL Locations Conventions RTLtyping LTL.
-- (Lean: `Conventions` re-exports x86's `Conventions1` and `Locations` x86's `Machregs`; both are
-- opened after Rocq's list.)
open CompCert.FSetAVLplus CompCert.Coqlib CompCert.Ordered CompCert.Maps CompCert.Errors
  CompCert.Integers CompCert.Floats CompCert.AST CompCert.Lattice CompCert.Kildall CompCert.Memdata
  CompCert.Op CompCert.Registers CompCert.RTL CompCert.Locations CompCert.Conventions
  CompCert.RTLtyping CompCert.LTL
open CompCert.Machregs CompCert.Conventions1
open LTL.instruction

/-! The validation algorithm used here is described in
  "Validating register allocation and spilling",
  by Silvain Rideau and Xavier Leroy,
  in Compiler Construction (CC 2010), LNCS 6011, Springer, 2010. -/

/-! # Structural checks -/

/-! As a first pass, we check the LTL code returned by the external oracle
  against the original RTL code for structural conformance.
  Each RTL instruction was transformed into a LTL basic block whose
  shape must agree with the RTL instruction.  For example, if the RTL
  instruction is `Istore(Mint32, addr, args, src, s)`, the LTL basic block
  must be of the following shape:
- zero, one or several "move" instructions
- a store instruction `Lstore(Mint32, addr, args', src')`
- a `Lbranch s` instruction.

  The `block_shape` type below describes all possible cases of structural
  matching between an RTL instruction and an LTL basic block. -/

inductive move : Type where
  | MV (src dst : loc)
  | MVmakelong (src1 src2 dst : mreg)
  | MVlowlong (src dst : mreg)
  | MVhighlong (src dst : mreg)

-- Lean: Rocq's decidable equality (`decide equality` in the `eq_dec` uses) is a derived
-- instance, declared in the type's namespace.
namespace move deriving instance DecidableEq for move end move

export move (MV MVmakelong MVlowlong MVhighlong)

abbrev moves := List move

inductive block_shape : Type where
  | BSnop (mv : moves) (s : RTL.node)
  | BSmove (src : reg) (dst : reg) (mv : moves) (s : RTL.node)
  | BSmakelong (src1 src2 : reg) (dst : reg) (mv : moves) (s : RTL.node)
  | BSlowlong (src : reg) (dst : reg) (mv : moves) (s : RTL.node)
  | BShighlong (src : reg) (dst : reg) (mv : moves) (s : RTL.node)
  | BSop (op : operation) (args : List reg) (res : reg)
         (mv1 : moves) (args' : List mreg) (res' : mreg)
         (mv2 : moves) (s : RTL.node)
  | BSopdead (op : operation) (args : List reg) (res : reg)
         (mv : moves) (s : RTL.node)
  | BSload (chunk : memory_chunk) (addr : addressing) (args : List reg) (dst : reg)
         (mv1 : moves) (args' : List mreg) (dst' : mreg)
         (mv2 : moves) (s : RTL.node)
  | BSloaddead (chunk : memory_chunk) (addr : addressing) (args : List reg) (dst : reg)
         (mv : moves) (s : RTL.node)
  | BSload2 (addr1 addr2 : addressing) (args : List reg) (dst : reg)
         (mv1 : moves) (args1' : List mreg) (dst1' : mreg)
         (mv2 : moves) (args2' : List mreg) (dst2' : mreg)
         (mv3 : moves) (s : RTL.node)
  | BSload2_1 (addr : addressing) (args : List reg) (dst : reg)
         (mv1 : moves) (args' : List mreg) (dst' : mreg)
         (mv2 : moves) (s : RTL.node)
  | BSload2_2 (addr addr' : addressing) (args : List reg) (dst : reg)
         (mv1 : moves) (args' : List mreg) (dst' : mreg)
         (mv2 : moves) (s : RTL.node)
  | BSstore (chunk : memory_chunk) (addr : addressing) (args : List reg) (src : reg)
         (mv1 : moves) (args' : List mreg) (src' : mreg)
         (s : RTL.node)
  | BSstore2 (addr1 addr2 : addressing) (args : List reg) (src : reg)
         (mv1 : moves) (args1' : List mreg) (src1' : mreg)
         (mv2 : moves) (args2' : List mreg) (src2' : mreg)
         (s : RTL.node)
  | BScall (sg : signature) (ros : reg ⊕ ident) (args : List reg) (res : reg)
         (mv1 : moves) (ros' : mreg ⊕ ident) (mv2 : moves) (s : RTL.node)
  | BStailcall (sg : signature) (ros : reg ⊕ ident) (args : List reg)
         (mv1 : moves) (ros' : mreg ⊕ ident)
  | BSbuiltin (ef : external_function)
         (args : List (builtin_arg reg)) (res : builtin_res reg)
         (mv1 : moves) (args' : List (builtin_arg loc)) (res' : builtin_res mreg)
         (mv2 : moves) (s : RTL.node)
  | BScond (cond : condition) (args : List reg)
         (mv : moves) (args' : List mreg) (s1 s2 : RTL.node)
  | BSjumptable (arg : reg)
         (mv : moves) (arg' : mreg) (tbl : List RTL.node)
  | BSreturn (arg : Option reg)
         (mv : moves)

export block_shape (BSnop BSmove BSmakelong BSlowlong BShighlong BSop BSopdead BSload BSloaddead
  BSload2 BSload2_1 BSload2_2 BSstore BSstore2 BScall BStailcall BSbuiltin BScond BSjumptable
  BSreturn)

/-- Classify operations into moves, 64-bit split integer operations, and other
  arithmetic/logical operations. -/
inductive operation_kind {A : Type} : operation → List A → Type where
  | operation_Omove : ∀ arg, operation_kind .Omove (arg :: [])
  | operation_Omakelong : ∀ arg1 arg2, operation_kind .Omakelong (arg1 :: arg2 :: [])
  | operation_Olowlong : ∀ arg, operation_kind .Olowlong (arg :: [])
  | operation_Ohighlong : ∀ arg, operation_kind .Ohighlong (arg :: [])
  | operation_other : ∀ op args, operation_kind op args

export operation_kind (operation_Omove operation_Omakelong operation_Olowlong operation_Ohighlong
  operation_other)

def classify_operation {A : Type} (op : operation) (args : List A) : operation_kind op args :=
  match op, args with
  | .Omove, arg :: [] => operation_Omove arg
  | .Omakelong, arg1 :: arg2 :: [] => operation_Omakelong arg1 arg2
  | .Olowlong, arg :: [] => operation_Olowlong arg
  | .Ohighlong, arg :: [] => operation_Ohighlong arg
  | op, args => operation_other op args

/-- Extract the move instructions at the beginning of block `b`.
  Return the list of moves and the suffix of `b` after the moves.
  Two versions are provided: `extract_moves`, which extracts only
  "true" moves, and `extract_moves_ext`, which also extracts
  the `makelong`, `lowlong` and `highlong` operations over 64-bit integers. -/
def extract_moves (accu : moves) (b : bblock) : moves × bblock :=
  match b with
  | Lgetstack sl ofs ty dst :: b' =>
      extract_moves (MV (S sl ofs ty) (R dst) :: accu) b'
  | Lsetstack src sl ofs ty :: b' =>
      extract_moves (MV (R src) (S sl ofs ty) :: accu) b'
  | Lop op args res :: b' =>
      match is_move_operation op args with
      | some arg =>
          extract_moves (MV (R arg) (R res) :: accu) b'
      | none =>
          (List.reverse accu, b)
  | _ =>
      (List.reverse accu, b)

def extract_moves_ext (accu : moves) (b : bblock) : moves × bblock :=
  match b with
  | Lgetstack sl ofs ty dst :: b' =>
      extract_moves_ext (MV (S sl ofs ty) (R dst) :: accu) b'
  | Lsetstack src sl ofs ty :: b' =>
      extract_moves_ext (MV (R src) (S sl ofs ty) :: accu) b'
  | Lop op args res :: b' =>
      match classify_operation op args with
      | operation_Omove arg =>
          extract_moves_ext (MV (R arg) (R res) :: accu) b'
      | operation_Omakelong arg1 arg2 =>
          extract_moves_ext (MVmakelong arg1 arg2 res :: accu) b'
      | operation_Olowlong arg =>
          extract_moves_ext (MVlowlong arg res :: accu) b'
      | operation_Ohighlong arg =>
          extract_moves_ext (MVhighlong arg res :: accu) b'
      | operation_other _ _ =>
          (List.reverse accu, b)
  | _ =>
      (List.reverse accu, b)

def check_succ (s : RTL.node) (b : LTL.bblock) : Bool :=
  match b with
  | Lbranch s' :: _ => decide (s = s')
  | _ => false

-- Rocq: Declare Scope option_monad_scope.

-- Rocq: Notation "'do' X <- A ; B" := (match A with Some X => B | None => None end)
--          (at level 200, X name, A at level 100, B at level 200)
--          : option_monad_scope.
-- Rocq: Notation "'assertion' A ; B" := (if A then B else None)
--          (at level 200, A at level 100, B at level 200)
--          : option_monad_scope.
/-! Lean: Rocq's notation `do X <- A ; B` is Lean's `do` notation in the `Option` monad
(`let X ← A; B`, whose `bind` is that `match`), and `assertion A ; B` is written
`if A then B else none`. -/

-- Rocq: Local Open Scope option_monad_scope.

/-- Check RTL instruction `i` against LTL basic block `b`.
  On success, return `Some` with a `block_shape` describing the correspondence.
  On error, return `None`. -/
def pair_Iop_block (op : operation) (args : List reg) (res : reg) (s : RTL.node)
    (b : LTL.bblock) : Option block_shape :=
  let (mv1, b1) := extract_moves [] b
  match b1 with
  | Lop op' args' res' :: b2 =>
      let (mv2, b3) := extract_moves [] b2
      if op = op' then
      if check_succ s b3 then
      some (BSop op args res mv1 args' res' mv2 s)
      else none else none
  | _ =>
      if check_succ s b1 then
      some (BSopdead op args res mv1 s)
      else none

def pair_instr_block
               (i : RTL.instruction) (b : LTL.bblock) : Option block_shape :=
  match i with
  | .Inop s =>
      let (mv, b1) := extract_moves [] b
      if check_succ s b1 then some (BSnop mv s) else none
  | .Iop op args res s =>
      -- Lean: the dependent match on `classify_operation op args` refines `op` and `args` in its
      -- branches (Rocq keeps the names): there they are written with their refined values.
      match classify_operation op args with
      | operation_Omove arg =>
          let (mv, b1) := extract_moves [] b
          if check_succ s b1 then some (BSmove arg res mv s) else none
      | operation_Omakelong arg1 arg2 =>
          if Archi.splitlong then
           (let (mv, b1) := extract_moves [] b
            if check_succ s b1 then some (BSmakelong arg1 arg2 res mv s) else none)
          else
            pair_Iop_block .Omakelong (arg1 :: arg2 :: []) res s b
      | operation_Olowlong arg =>
          if Archi.splitlong then
           (let (mv, b1) := extract_moves [] b
            if check_succ s b1 then some (BSlowlong arg res mv s) else none)
          else
            pair_Iop_block .Olowlong (arg :: []) res s b
      | operation_Ohighlong arg =>
          if Archi.splitlong then
           (let (mv, b1) := extract_moves [] b
            if check_succ s b1 then some (BShighlong arg res mv s) else none)
          else
            pair_Iop_block .Ohighlong (arg :: []) res s b
      | operation_other op args =>
          pair_Iop_block op args res s b
  | .Iload chunk addr args dst s =>
      let (mv1, b1) := extract_moves [] b
      match b1 with
      | Lload chunk' addr' args' dst' :: b2 =>
          if decide (chunk = .Mint64) && Archi.splitlong then
            if chunk' = .Mint32 then
            let (mv2, b3) := extract_moves [] b2
            match b3 with
            | Lload chunk'' addr'' args'' dst'' :: b4 =>
                let (mv3, b5) := extract_moves [] b4
                if chunk'' = .Mint32 then
                if addr = addr' then
                if offset_addressing addr 4 = some addr'' then
                if check_succ s b5 then
                some (BSload2 addr addr'' args dst mv1 args' dst' mv2 args'' dst'' mv3 s)
                else none else none else none else none
            | _ =>
                if check_succ s b3 then
                if addr = addr' then
                  some (BSload2_1 addr args dst mv1 args' dst' mv2 s)
                else
                 (if offset_addressing addr 4 = some addr' then
                  some (BSload2_2 addr addr' args dst mv1 args' dst' mv2 s)
                  else none)
                else none
            else none
          else (
            let (mv2, b3) := extract_moves [] b2
            if chunk = chunk' then
            if addr = addr' then
            if check_succ s b3 then
            some (BSload chunk addr args dst mv1 args' dst' mv2 s)
            else none else none else none)
      | _ =>
          if check_succ s b1 then
          some (BSloaddead chunk addr args dst mv1 s)
          else none
  | .Istore chunk addr args src s =>
      let (mv1, b1) := extract_moves [] b
      match b1 with
      | Lstore chunk' addr' args' src' :: b2 =>
          if decide (chunk = .Mint64) && Archi.splitlong then
            let (mv2, b3) := extract_moves [] b2
            match b3 with
            | Lstore chunk'' addr'' args'' src'' :: b4 =>
                if chunk' = .Mint32 then
                if chunk'' = .Mint32 then
                if addr = addr' then
                if offset_addressing addr 4 = some addr'' then
                if check_succ s b4 then
                some (BSstore2 addr addr'' args src mv1 args' src' mv2 args'' src'' s)
                else none else none else none else none else none
            | _ => none
          else (
            if chunk = chunk' then
            if addr = addr' then
            if check_succ s b2 then
            some (BSstore chunk addr args src mv1 args' src' s)
            else none else none else none)
      | _ => none
  | .Icall sg ros args res s =>
      let (mv1, b1) := extract_moves_ext [] b
      match b1 with
      | Lcall sg' ros' :: b2 =>
          let (mv2, b3) := extract_moves_ext [] b2
          if sg = sg' then
          if check_succ s b3 then
          some (BScall sg ros args res mv1 ros' mv2 s)
          else none else none
      | _ => none
  | .Itailcall sg ros args =>
      let (mv1, b1) := extract_moves_ext [] b
      match b1 with
      | Ltailcall sg' ros' :: _b2 =>
          if sg = sg' then
          some (BStailcall sg ros args mv1 ros')
          else none
      | _ => none
  | .Ibuiltin ef args res s =>
      let (mv1, b1) := extract_moves [] b
      match b1 with
      | Lbuiltin ef' args' res' :: b2 =>
          let (mv2, b3) := extract_moves [] b2
          if ef = ef' then
          if check_succ s b3 then
          some (BSbuiltin ef args res mv1 args' res' mv2 s)
          else none else none
      | _ => none
  | .Icond cond args s1 s2 =>
      let (mv1, b1) := extract_moves [] b
      match b1 with
      | Lcond cond' args' s1' s2' :: _b2 =>
          if cond = cond' then
          if s1 = s1' then
          if s2 = s2' then
          some (BScond cond args mv1 args' s1 s2)
          else none else none else none
      | _ => none
  | .Ijumptable arg tbl =>
      let (mv1, b1) := extract_moves [] b
      match b1 with
      | Ljumptable arg' tbl' :: _b2 =>
          if tbl = tbl' then
          some (BSjumptable arg mv1 arg' tbl)
          else none
      | _ => none
  | .Ireturn arg =>
      let (mv1, b1) := extract_moves_ext [] b
      match b1 with
      | Lreturn :: _b2 => some (BSreturn arg mv1)
      | _ => none

/-- Check all instructions of the RTL function `f1` against the corresponding
  basic blocks of LTL function `f2`.  Return a map from CFG nodes to
  `block_shape` info. -/
def pair_codes (f1 : RTL.function) (f2 : LTL.function) : PTree.t block_shape :=
  PTree.combine
    (fun opti optb => do let i ← opti; let b ← optb; pair_instr_block i b)
    (RTL.fn_code f1) (LTL.fn_code f2)

/-- Check the entry point code of the LTL function `f2`.  It must be
  a sequence of moves that branches to the same node as the entry point
  of RTL function `f1`. -/
def pair_entrypoints (f1 : RTL.function) (f2 : LTL.function) : Option moves := do
  let b ← (LTL.fn_code f2) ! (LTL.fn_entrypoint f2)
  let (mv, b1) := extract_moves_ext [] b
  if check_succ (RTL.fn_entrypoint f1) b1 then
  some mv
  else none

/-! # Representing sets of equations between RTL registers and LTL locations. -/

/-! The Rideau-Leroy validation algorithm manipulates sets of equations of
  the form `pseudoreg = location [kind]`, meaning:
- if `kind = Full`, the value of `location` in the generated LTL code is
  the same as (or more defined than) the value of `pseudoreg` in the original
  RTL code;
- if `kind = Low`, the value of `location` in the generated LTL code is
  the same as (or more defined than) the low 32 bits of the 64-bit
  integer value of `pseudoreg` in the original RTL code;
- if `kind = High`, the value of `location` in the generated LTL code is
  the same as (or more defined than) the high 32 bits of the 64-bit
  integer value of `pseudoreg` in the original RTL code. -/

inductive equation_kind : Type where | Full | Low | High

namespace equation_kind deriving instance DecidableEq for equation_kind end equation_kind

export equation_kind (Full Low High)

structure equation where
  Eq ::
  ekind : equation_kind
  ereg : reg
  eloc : loc

namespace equation deriving instance DecidableEq for equation end equation

export equation (Eq ekind ereg eloc)

/-! We use AVL finite sets to represent sets of equations.  Therefore, we need
  total orders over equations and their components. -/

namespace IndexedEqKind
  abbrev t := equation_kind
  def index (x : t) : positive :=
    match x with | Full => 1 | Low => 2 | High => 3
  theorem index_inj : ∀ x y, index x = index y → x = y := by
    intro x y h; cases x <;> cases y <;> first | rfl | simp [index] at h
  abbrev eq : ∀ (x y : t), Decidable (x = y) := decEq
  -- Lean: Rocq's index is a `positive` (field of the port's `INDEXED_TYPE`).
  private theorem index_pos : ∀ (x : t), 0 < index x := by intro x; cases x <;> decide
  /-- Lean: Rocq's `Module IndexedEqKind <: INDEXED_TYPE`. -/
  def instINDEXED_TYPE : INDEXED_TYPE := ⟨t, index, index_inj, eq, index_pos⟩
end IndexedEqKind

-- Rocq: Module OrderedEqKind := OrderedIndexed(IndexedEqKind).
/-! Lean: the functor application is the namespace `OrderedEqKind` with the declarations of
`OrderedIndexed` specialised to `IndexedEqKind` that the Rocq text uses (CONVENTIONS §5). -/
namespace OrderedEqKind
  abbrev t := OrderedIndexed.t IndexedEqKind.instINDEXED_TYPE
  abbrev eq := OrderedIndexed.eq IndexedEqKind.instINDEXED_TYPE
  abbrev lt := OrderedIndexed.lt IndexedEqKind.instINDEXED_TYPE
  abbrev lt_trans := OrderedIndexed.lt_trans IndexedEqKind.instINDEXED_TYPE
  abbrev lt_not_eq := OrderedIndexed.lt_not_eq IndexedEqKind.instINDEXED_TYPE
  abbrev compare := OrderedIndexed.compare IndexedEqKind.instINDEXED_TYPE
end OrderedEqKind

/-! This is an order over equations that is lexicographic on `ereg`, then
  `eloc`, then `ekind`. -/

namespace OrderedEquation
  abbrev t := equation
  def eq (x y : t) := x = y
  def lt (x y : t) :=
    Plt (ereg x) (ereg y) ∨ (ereg x = ereg y ∧
    (OrderedLoc.lt (eloc x) (eloc y) ∨ (eloc x = eloc y ∧
    OrderedEqKind.lt (ekind x) (ekind y))))
  theorem eq_refl : ∀ x : t, eq x x := fun _ => rfl
  theorem eq_sym : ∀ x y : t, eq x y → eq y x := fun _ _ h => h.symm
  theorem eq_trans : ∀ x y z : t, eq x y → eq y z → eq x z := fun _ _ _ h1 h2 => h1.trans h2
  theorem lt_trans : ∀ x y z : t, lt x y → lt y z → lt x z := by
    unfold lt; intro x y z H H0
    rcases H with H | ⟨H, H1⟩
    · rcases H0 with H0 | ⟨H0, _⟩
      · exact .inl (Plt_trans _ _ _ H H0)
      · rw [← H0]; exact .inl H
    · rw [H]
      rcases H0 with H0 | ⟨H0, H2⟩
      · exact .inl H0
      · refine .inr ⟨H0, ?_⟩
        rcases H1 with H1 | ⟨H1, H3⟩ <;> rcases H2 with H2 | ⟨H2, H4⟩
        · exact .inl (OrderedLoc.lt_trans _ _ _ H1 H2)
        · rw [← H2]; exact .inl H1
        · rw [H1]; exact .inl H2
        · exact .inr ⟨H1.trans H2, OrderedEqKind.lt_trans _ _ _ H3 H4⟩
  theorem lt_not_eq : ∀ x y : t, lt x y → ¬ eq x y := by
    unfold lt eq; intro x y H E; subst y
    rcases H with H | ⟨_, H | ⟨_, H⟩⟩
    · exact Plt_strict _ H
    · exact OrderedLoc.lt_not_eq _ _ H rfl
    · exact OrderedEqKind.lt_not_eq _ _ H rfl
  def compare (x y : t) : Compare lt eq x y :=
    match OrderedPositive.compare (ereg x) (ereg y) with
    | .LT l => .LT (.inl l)
    | .EQ e =>
      match OrderedLoc.compare (eloc x) (eloc y) with
      | .LT l => .LT (.inr ⟨e, .inl l⟩)
      | .EQ e0 =>
        match OrderedEqKind.compare (ekind x) (ekind y) with
        | .LT l => .LT (.inr ⟨e, .inr ⟨e0, l⟩⟩)
        | .EQ e1 => .EQ (by
            unfold eq; unfold OrderedPositive.eq at e; unfold OrderedLoc.eq at e0
            unfold OrderedIndexed.eq at e1
            cases x; cases y; simp_all)
        | .GT l => .GT (.inr ⟨e.symm, .inr ⟨e0.symm, l⟩⟩)
      | .GT l => .GT (.inr ⟨e.symm, .inl l⟩)
    | .GT l => .GT (.inl l)
  abbrev eq_dec (x y : t) : Decidable (x = y) := decEq x y
  /-- Lean: Rocq's `Module OrderedEquation <: OrderedType`. -/
  def instOrderedType : OrderedType :=
    { t, eq, lt, eq_refl, eq_sym, eq_trans, lt_trans, lt_not_eq, compare, eq_dec }
end OrderedEquation

/-! This is an alternate order over equations that is lexicgraphic on
  `eloc`, then `ereg`, then `ekind`. -/

namespace OrderedEquation'
  abbrev t := equation
  def eq (x y : t) := x = y
  def lt (x y : t) :=
    OrderedLoc.lt (eloc x) (eloc y) ∨ (eloc x = eloc y ∧
    (Plt (ereg x) (ereg y) ∨ (ereg x = ereg y ∧
    OrderedEqKind.lt (ekind x) (ekind y))))
  theorem eq_refl : ∀ x : t, eq x x := fun _ => rfl
  theorem eq_sym : ∀ x y : t, eq x y → eq y x := fun _ _ h => h.symm
  theorem eq_trans : ∀ x y z : t, eq x y → eq y z → eq x z := fun _ _ _ h1 h2 => h1.trans h2
  theorem lt_trans : ∀ x y z : t, lt x y → lt y z → lt x z := by
    unfold lt; intro x y z H H0
    rcases H with H | ⟨H, H1⟩
    · rcases H0 with H0 | ⟨H0, _⟩
      · exact .inl (OrderedLoc.lt_trans _ _ _ H H0)
      · rw [← H0]; exact .inl H
    · rw [H]
      rcases H0 with H0 | ⟨H0, H2⟩
      · exact .inl H0
      · refine .inr ⟨H0, ?_⟩
        rcases H1 with H1 | ⟨H1, H3⟩ <;> rcases H2 with H2 | ⟨H2, H4⟩
        · exact .inl (Plt_trans _ _ _ H1 H2)
        · rw [← H2]; exact .inl H1
        · rw [H1]; exact .inl H2
        · exact .inr ⟨H1.trans H2, OrderedEqKind.lt_trans _ _ _ H3 H4⟩
  theorem lt_not_eq : ∀ x y : t, lt x y → ¬ eq x y := by
    unfold lt eq; intro x y H E; subst y
    rcases H with H | ⟨_, H | ⟨_, H⟩⟩
    · exact OrderedLoc.lt_not_eq _ _ H rfl
    · exact Plt_strict _ H
    · exact OrderedEqKind.lt_not_eq _ _ H rfl
  def compare (x y : t) : Compare lt eq x y :=
    match OrderedLoc.compare (eloc x) (eloc y) with
    | .LT l => .LT (.inl l)
    | .EQ e =>
      match OrderedPositive.compare (ereg x) (ereg y) with
      | .LT l => .LT (.inr ⟨e, .inl l⟩)
      | .EQ e0 =>
        match OrderedEqKind.compare (ekind x) (ekind y) with
        | .LT l => .LT (.inr ⟨e, .inr ⟨e0, l⟩⟩)
        | .EQ e1 => .EQ (by
            unfold eq; unfold OrderedLoc.eq at e; unfold OrderedPositive.eq at e0
            unfold OrderedIndexed.eq at e1
            cases x; cases y; simp_all)
        | .GT l => .GT (.inr ⟨e.symm, .inr ⟨e0.symm, l⟩⟩)
      | .GT l => .GT (.inr ⟨e.symm, .inl l⟩)
    | .GT l => .GT (.inl l)
  abbrev eq_dec : ∀ (x y : t), Decidable (x = y) := OrderedEquation.eq_dec
  /-- Lean: Rocq's `Module OrderedEquation' <: OrderedType`. -/
  def instOrderedType : OrderedType :=
    { t, eq, lt, eq_refl, eq_sym, eq_trans, lt_trans, lt_not_eq, compare, eq_dec }
end OrderedEquation'

-- Rocq: Module EqSet := FSetAVLplus.Make(OrderedEquation).
/-! Lean: the functor applications `EqSet` and `EqSet2` are namespaces with the declarations of
`FSetAVLplus.Make` (and of the `FSetAVL.Make` it includes) specialised to `OrderedEquation`,
resp. `OrderedEquation'`, that the Rocq text uses (CONVENTIONS §5). -/
namespace EqSet
  abbrev X := OrderedEquation.instOrderedType
  abbrev t := FSetAVLplus.Make.t X
  abbrev elt := FSetAVLplus.Make.elt X
  abbrev In : elt → t → Prop := FSetAVLplus.Make.In
  abbrev Equal : t → t → Prop := FSetAVLplus.Make.Equal
  abbrev Subset : t → t → Prop := FSetAVLplus.Make.Subset
  abbrev empty : t := FSetAVLplus.Make.empty
  abbrev add : elt → t → t := FSetAVLplus.Make.add
  abbrev remove : elt → t → t := FSetAVLplus.Make.remove
  abbrev union : t → t → t := FSetAVLplus.Make.union
  abbrev equal : t → t → Bool := FSetAVLplus.Make.equal
  abbrev fold {A : Type} : (elt → A → A) → t → A → A := FSetAVLplus.Make.fold
  abbrev for_all : (elt → Bool) → t → Bool := FSetAVLplus.Make.for_all
  abbrev mem_between : (elt → Bool) → (elt → Bool) → t → Bool := FSetAVLplus.Make.mem_between
  abbrev elements_between : (elt → Bool) → (elt → Bool) → t → t :=
    FSetAVLplus.Make.elements_between
  abbrev for_all_between : (elt → Bool) → (elt → Bool) → (elt → Bool) → t → Bool :=
    FSetAVLplus.Make.for_all_between
end EqSet

-- Rocq: Module EqSet2 := FSetAVLplus.Make(OrderedEquation').
namespace EqSet2
  abbrev X := OrderedEquation'.instOrderedType
  abbrev t := FSetAVLplus.Make.t X
  abbrev elt := FSetAVLplus.Make.elt X
  abbrev In : elt → t → Prop := FSetAVLplus.Make.In
  abbrev empty : t := FSetAVLplus.Make.empty
  abbrev add : elt → t → t := FSetAVLplus.Make.add
  abbrev remove : elt → t → t := FSetAVLplus.Make.remove
  abbrev union : t → t → t := FSetAVLplus.Make.union
  abbrev fold {A : Type} : (elt → A → A) → t → A → A := FSetAVLplus.Make.fold
  abbrev mem_between : (elt → Bool) → (elt → Bool) → t → Bool := FSetAVLplus.Make.mem_between
  abbrev elements_between : (elt → Bool) → (elt → Bool) → t → t :=
    FSetAVLplus.Make.elements_between
  abbrev for_all_between : (elt → Bool) → (elt → Bool) → (elt → Bool) → t → Bool :=
    FSetAVLplus.Make.for_all_between
end EqSet2

/-- We use a redundant representation for sets of equations, comprising
  two AVL finite sets, containing the same elements, but ordered along
  the two orders defined above.  Playing on properties of lexicographic
  orders, this redundant representation enables us to quickly find
  all equations involving a given RTL pseudoregister, or all equations
  involving a given LTL location or overlapping location. -/
structure eqs where
  mkeqs ::
  eqs1 : EqSet.t
  eqs2 : EqSet2.t
  eqs_same : ∀ q, EqSet2.In q eqs2 ↔ EqSet.In q eqs1

export eqs (mkeqs eqs1 eqs2 eqs_same)

/-- Lean: Rocq's coercion `eqs1 :> EqSet.t`. -/
instance : Coe eqs EqSet.t := ⟨eqs1⟩

/-! # Operations on sets of equations -/

/-- The empty set of equations. -/
def empty_eqs : eqs := mkeqs EqSet.empty EqSet2.empty (by
  intro q; constructor
  · intro h; exact absurd h (FSetAVL.empty_1 (X := EqSet2.X) q)
  · intro h; exact absurd h (FSetAVL.empty_1 (X := EqSet.X) q))

/-- Adding or removing an equation from a set. -/
def add_equation (q : equation) (e : eqs) : eqs :=
  mkeqs (EqSet.add q (eqs1 e)) (EqSet2.add q (eqs2 e)) (by
    intro q0; constructor
    · intro h
      by_cases E : q = q0
      · exact FSetAVL.add_1 E
      · exact FSetAVL.add_2 ((eqs_same e q0).mp (FSetAVL.add_3 E h))
    · intro h
      by_cases E : q = q0
      · exact FSetAVL.add_1 E
      · exact FSetAVL.add_2 ((eqs_same e q0).mpr (FSetAVL.add_3 E h)))

def remove_equation (q : equation) (e : eqs) : eqs :=
  mkeqs (EqSet.remove q (eqs1 e)) (EqSet2.remove q (eqs2 e)) (by
    intro q0; constructor
    · intro h
      by_cases E : q = q0
      · exact absurd h (FSetAVL.remove_1 E)
      · exact FSetAVL.remove_2 E ((eqs_same e q0).mp (FSetAVL.remove_3 h))
    · intro h
      by_cases E : q = q0
      · exact absurd h (FSetAVL.remove_1 E)
      · exact FSetAVL.remove_2 E ((eqs_same e q0).mpr (FSetAVL.remove_3 h)))

/-! `reg_unconstrained r e` is true if `e` contains no equations involving
  the RTL pseudoregister `r`.  In other words, all equations `r' = l [kind]`
  in `e` are such that `r' <> r`. -/

/-- Lean: Rocq's `Pos.leb r (ereg q)` (`positive` is `Nat`). -/
def select_reg_l (r : reg) (q : equation) : Bool := decide (r ≤ ereg q)
def select_reg_h (r : reg) (q : equation) : Bool := decide (ereg q ≤ r)

def reg_unconstrained (r : reg) (e : eqs) : Bool :=
  !(EqSet.mem_between (select_reg_l r) (select_reg_h r) (eqs1 e))

/-! `loc_unconstrained l e` is true if `e` contains no equations involving
  the LTL location `l` or a location that partially overlaps with `l`.
  In other words, all equations `r = l' [kind]` in `e` are such that
  `Loc.diff l' l`. -/

def select_loc_l (l : loc) :=
  let lb := OrderedLoc.diff_low_bound l
  fun (q : equation) => match OrderedLoc.compare (eloc q) lb with | .LT _ => false | _ => true
def select_loc_h (l : loc) :=
  let lh := OrderedLoc.diff_high_bound l
  fun (q : equation) => match OrderedLoc.compare (eloc q) lh with | .GT _ => false | _ => true

def loc_unconstrained (l : loc) (e : eqs) : Bool :=
  !(EqSet2.mem_between (select_loc_l l) (select_loc_h l) (eqs2 e))

def reg_loc_unconstrained (r : reg) (l : loc) (e : eqs) : Bool :=
  reg_unconstrained r e && loc_unconstrained l e

/-- `subst_reg r1 r2 e` simulates the effect of assigning `r2` to `r1` on `e`.
  All equations of the form `r1 = l [kind]` are replaced by `r2 = l [kind]`. -/
def subst_reg (r1 r2 : reg) (e : eqs) : eqs :=
  EqSet.fold
    (fun q e => add_equation (Eq (ekind q) r2 (eloc q)) (remove_equation q e))
    (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) (eqs1 e))
    e

/-- `subst_reg_kind r1 k1 r2 k2 e` simulates the effect of assigning
  the `k2` part of `r2` to the `k1` part of `r1` on `e`.
  All equations of the form `r1 = l [k1]` are replaced by `r2 = l [k2]`. -/
def subst_reg_kind (r1 : reg) (k1 : equation_kind) (r2 : reg) (k2 : equation_kind) (e : eqs) :
    eqs :=
  EqSet.fold
    (fun q e =>
      if ekind q = k1
      then add_equation (Eq k2 r2 (eloc q)) (remove_equation q e)
      else e)
    (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) (eqs1 e))
    e

/-- `subst_loc l1 l2 e` simulates the effect of assigning `l2` to `l1` on `e`.
  All equations of the form `r = l1 [kind]` are replaced by `r = l2 [kind]`.
  Return `None` if `e` contains an equation of the form `r = l` with `l`
  partially overlapping `l1`. -/
def subst_loc (l1 l2 : loc) (e : eqs) : Option eqs :=
  EqSet2.fold
    (fun q opte =>
      match opte with
      | none => none
      | some e =>
          if l1 = eloc q then
            some (add_equation (Eq (ekind q) (ereg q) l2) (remove_equation q e))
          else
            none)
     (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
     (some e)

/-- `subst_loc_part l1 l2 k e` simulates the effect of assigning
  `l2` to the `k` part of `l1` on `e`.
  All equations of the form `r = l1 [k]` are replaced by `r = l2 [Full]`.
  Return `None` if `e` contains an equation of the form `r = l` with `l`
  partially overlapping `l1`, or an equation of the form `r = l1` with
  a kind different from `k1`. -/
def subst_loc_part (l1 : loc) (l2 : loc) (k : equation_kind) (e : eqs) : Option eqs :=
  EqSet2.fold
    (fun q opte =>
      match opte with
      | none => none
      | some e =>
          if l1 = eloc q then
            if ekind q = k
            then some (add_equation (Eq Full (ereg q) l2) (remove_equation q e))
            else none
          else
            none)
     (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
     (some e)

/-- `subst_loc_pair l1 l2 l2'` simulates the effect of assigning
  `makelong l2 l2'` to `l1`.  All equations of the form `r = l1 [Full]`
  are replaced by the two equations `r = l2 [High], r = l2' [Low]`.
  Return `None` if `e` contains an equation of the form `r = l` with `l`
  partially overlapping `l1`, or an equation of the form `r = l1` with
  a kind different from `Full`. -/
def subst_loc_pair (l1 l2 l2' : loc) (e : eqs) : Option eqs :=
  EqSet2.fold
    (fun q opte =>
      match opte with
      | none => none
      | some e =>
          if l1 = eloc q then
            if ekind q = Full
            then some (add_equation (Eq High (ereg q) l2)
                        (add_equation (Eq Low (ereg q) l2')
                           (remove_equation q e)))
            else none
          else
            none)
     (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) (eqs2 e))
     (some e)

/-! `loc_type_compat env l e` checks that for all equations `r = l` in `e`,
  the type `env r` of `r` is compatible with the type of `l`. -/

def sel_type (k : equation_kind) (ty : typ) : typ :=
  match k with
  | Full => ty
  | Low | High => .Tint

def loc_type_compat (env : regenv) (l : loc) (e : eqs) : Bool :=
  EqSet2.for_all_between
    (fun q => subtype (sel_type (ekind q) (env (ereg q))) (Loc.type l))
    (select_loc_l l) (select_loc_h l) (eqs2 e)

/-- `long_type_compat env l e` checks that for all equations `r = l` in `e`.
  then type `env r` of `r` is compatible with the type `Tlong`. -/
def long_type_compat (env : regenv) (l : loc) (e : eqs) : Bool :=
  EqSet2.for_all_between
    (fun q => subtype (env (ereg q)) .Tlong)
    (select_loc_l l) (select_loc_h l) (eqs2 e)

/-- `add_equations [r1...rN] [m1...mN] e` adds to `e` the `N` equations
    `ri = R mi [Full]`.  Return `None` if the two lists have different lengths. -/
def add_equations (rl : List reg) (ml : List mreg) (e : eqs) : Option eqs :=
  match rl, ml with
  | [], [] => some e
  | r1 :: rl, m1 :: ml => add_equations rl ml (add_equation (Eq Full r1 (R m1)) e)
  | _, _ => none

/-- `add_equations_args` is similar but additionally handles the splitting
  of pseudoregisters of type `Tlong` in two locations containing the
  two 32-bit halves of the 64-bit integer. -/
def add_equations_args (rl : List reg) (tyl : List typ) (ll : List (rpair loc)) (e : eqs) :
    Option eqs :=
  match rl, tyl, ll with
  | [], [], [] => some e
  | r1 :: rl, _ty :: tyl, .One l1 :: ll =>
      add_equations_args rl tyl ll (add_equation (Eq Full r1 l1) e)
  | r1 :: rl, .Tlong :: tyl, .Twolong l1 l2 :: ll =>
      if Archi.ptr64 then none else
      add_equations_args rl tyl ll (add_equation (Eq Low r1 l2) (add_equation (Eq High r1 l1) e))
  | _, _, _ => none

/-- `add_equations_res` is similar but is specialized to the case where
  there is only one pseudo-register. -/
def add_equations_res (r : reg) (ty : typ) (p : rpair mreg) (e : eqs) : Option eqs :=
  match p, ty with
  | .One mr, _ =>
      some (add_equation (Eq Full r (R mr)) e)
  | .Twolong mr1 mr2, .Tlong =>
      if Archi.ptr64 then none else
      some (add_equation (Eq Low r (R mr2)) (add_equation (Eq High r (R mr1)) e))
  | _, _ =>
      none

/-- `remove_equations_res` is similar to `add_equations_res` but removes
  equations instead of adding them. -/
def remove_equations_res (r : reg) (p : rpair mreg) (e : eqs) : Option eqs :=
  match p with
  | .One mr =>
      some (remove_equation (Eq Full r (R mr)) e)
  | .Twolong mr1 mr2 =>
      if mr2 = mr1
      then none
      else some (remove_equation (Eq Low r (R mr2)) (remove_equation (Eq High r (R mr1)) e))

/-- `add_equations_ros` adds an equation, if needed, between an optional
  pseudoregister and an optional machine register.  It is used for the
  function argument of the `Icall` and `Itailcall` instructions. -/
def add_equation_ros (ros : reg ⊕ ident) (ros' : mreg ⊕ ident) (e : eqs) : Option eqs :=
  match ros, ros' with
  | .inl r, .inl mr => some (add_equation (Eq Full r (R mr)) e)
  | .inr id, .inr id' => if id = id' then some e else none
  | _, _ => none

/-- `add_equations_builtin_arg` adds the needed equations for arguments
    to builtin functions. -/
def add_equations_builtin_arg
     (env : regenv) (arg : builtin_arg reg) (arg' : builtin_arg loc) (e : eqs) :
     Option eqs :=
  match arg, arg' with
  | BA r, BA l =>
      some (add_equation (Eq Full r l) e)
  | BA r, BA_splitlong (BA lhi) (BA llo) =>
      if env r = .Tlong then
      if Archi.splitlong then
      some (add_equation (Eq Low r llo) (add_equation (Eq High r lhi) e))
      else none else none
  | BA_int n, BA_int n' =>
      if n = n' then some e else none
  | BA_long n, BA_long n' =>
      if n = n' then some e else none
  | BA_float f, BA_float f' =>
      if f = f' then some e else none
  | BA_single f, BA_single f' =>
      if f = f' then some e else none
  | BA_loadstack chunk ofs, BA_loadstack chunk' ofs' =>
      if chunk = chunk' then
      if ofs = ofs' then
      some e
      else none else none
  | BA_addrstack ofs, BA_addrstack ofs' =>
      if ofs = ofs' then
      some e
      else none
  | BA_loadglobal chunk id ofs, BA_loadglobal chunk' id' ofs' =>
      if chunk = chunk' then
      if id = id' then
      if ofs = ofs' then
      some e
      else none else none else none
  | BA_addrglobal id ofs, BA_addrglobal id' ofs' =>
      if id = id' then
      if ofs = ofs' then
      some e
      else none else none
  | BA_splitlong hi lo, BA_splitlong hi' lo' => do
      let e1 ← add_equations_builtin_arg env hi hi' e
      add_equations_builtin_arg env lo lo' e1
  | BA_addptr a1 a2, BA_addptr a1' a2' => do
      let e1 ← add_equations_builtin_arg env a1 a1' e
      add_equations_builtin_arg env a2 a2' e1
  | _, _ =>
      none

def add_equations_builtin_args
   (env : regenv) (args : List (builtin_arg reg))
   (args' : List (builtin_arg loc)) (e : eqs) : Option eqs :=
  match args, args' with
  | [], [] => some e
  | a1 :: al, a1' :: al' => do
      let e1 ← add_equations_builtin_arg env a1 a1' e
      add_equations_builtin_args env al al' e1
  | _, _ => none

/-- For `EF_debug` builtins, some arguments can be removed. -/
def add_equations_debug_args
   (env : regenv) (args : List (builtin_arg reg))
   (args' : List (builtin_arg loc)) (e : eqs) : Option eqs :=
  match args, args' with
  | _, [] => some e
  | a1 :: al, a1' :: al' =>
      match add_equations_builtin_arg env a1 a1' e with
      | none => add_equations_debug_args env al args' e
      | some e1 => add_equations_debug_args env al al' e1
  | _, _ => none

/-- Checking of the result of a builtin -/
def remove_equations_builtin_res
    (env : regenv) (res : builtin_res reg) (res' : builtin_res mreg) (e : eqs) :
    Option eqs :=
  match res, res' with
  | BR r, BR r' => some (remove_equation (Eq Full r (R r')) e)
  | BR r, BR_splitlong (BR rhi) (BR rlo) =>
      if env r = .Tlong then
      if rhi = rlo then none else
        some (remove_equation (Eq Low r (R rlo))
                (remove_equation (Eq High r (R rhi)) e))
      else none
  | BR_none, BR_none => some e
  | _, _ => none

/-- `can_undef ml` returns true if all machine registers in `ml` are
  unconstrained and can harmlessly be undefined. -/
def can_undef (ml : List mreg) (e : eqs) : Bool :=
  match ml with
  | [] => true
  | m1 :: ml => loc_unconstrained (R m1) e && can_undef ml e

def can_undef_except (l : loc) (ml : List mreg) (e : eqs) : Bool :=
  match ml with
  | [] => true
  | m1 :: ml =>
      (decide (l = R m1) || loc_unconstrained (R m1) e) && can_undef_except l ml e

/-- `no_caller_saves e` returns `e` if all caller-save locations are
  unconstrained in `e`.  In other words, `e` contains no equations
  involving a caller-save register or `Outgoing` stack slot. -/
def no_caller_saves (e : eqs) : Bool :=
  EqSet.for_all
   (fun eq =>
     match eloc eq with
       | R r => is_callee_save r
       | S .Outgoing _ _ => false
       | S _ _ _ => true)
    e

/-- `compat_left r l e` returns true if all equations in `e` that involve
    `r` are of the form `r = l [Full]`. -/
def compat_left (r : reg) (l : loc) (e : eqs) : Bool :=
  EqSet.for_all_between
    (fun q =>
        match ekind q with
        | Full => decide (l = eloc q)
        | _ => false)
    (select_reg_l r) (select_reg_h r)
    (eqs1 e)

/-- `compat_left2 r l1 l2 e` returns true if all equations in `e` that involve
    `r` are of the form `r = l1 [High]` or `r = l2 [Low]`. -/
def compat_left2 (r : reg) (l1 l2 : loc) (e : eqs) : Bool :=
  EqSet.for_all_between
    (fun q =>
        match ekind q with
        | High => decide (l1 = eloc q)
        | Low => decide (l2 = eloc q)
        | _ => false)
    (select_reg_l r) (select_reg_h r)
    (eqs1 e)

/-- `ros_compatible_tailcall ros` returns true if `ros` is a function
  name or a caller-save register.  This is used to check `Itailcall`
  instructions. -/
def ros_compatible_tailcall (ros : mreg ⊕ ident) : Bool :=
  match ros with
  | .inl r => !(is_callee_save r)
  | .inr _id => true

/-! # The validator -/

def destroyed_by_move (src dst : loc) :=
  match src, dst with
  | S sl _ofs _ty, _ => LTL.destroyed_by_getstack sl
  | _, S _sl _ofs ty => destroyed_by_setstack ty
  | _, _ => destroyed_by_op .Omove

def well_typed_move (env : regenv) (dst : loc) (e : eqs) : Bool :=
  match dst with
  | R _r => true
  | S _sl _ofs _ty => loc_type_compat env dst e

/-- Simulate the effect of a sequence of moves `mv` on a set of
  equations `e`.  The set `e` is the equations that must hold
  after the sequence of moves.  Return the set of equations that
  must hold before the sequence of moves.  Return `None` if the
  set of equations `e` cannot hold after the sequence of moves. -/
def track_moves (env : regenv) (mv : moves) (e : eqs) : Option eqs :=
  match mv with
  | [] => some e
  | MV src dst :: mv => do
      let e1 ← track_moves env mv e
      if can_undef_except dst (destroyed_by_move src dst) e1 then
      if well_typed_move env dst e1 then
      subst_loc dst src e1
      else none else none
  | MVmakelong src1 src2 dst :: mv =>
      if !Archi.ptr64 then do
      let e1 ← track_moves env mv e
      if long_type_compat env (R dst) e1 then
      subst_loc_pair (R dst) (R src1) (R src2) e1
      else none
      else none
  | MVlowlong src dst :: mv =>
      if !Archi.ptr64 then do
      let e1 ← track_moves env mv e
      subst_loc_part (R dst) (R src) Low e1
      else none
  | MVhighlong src dst :: mv =>
      if !Archi.ptr64 then do
      let e1 ← track_moves env mv e
      subst_loc_part (R dst) (R src) High e1
      else none

/-- `transfer_use_def args res args' res' undefs e` returns the set
  of equations that must hold "before" in order for the equations `e`
  to hold "after" the execution of RTL and LTL code of the following form:
<<
                RTL                            LTL
         use pseudoregs args            use machine registers args'
         define pseudoreg res           undefine machine registers undef
                                        define machine register res'
>>
  As usual, `None` is returned if the equations `e` cannot hold after
  this execution. -/
def transfer_use_def (args : List reg) (res : reg) (args' : List mreg) (res' : mreg)
                            (undefs : List mreg) (e : eqs) : Option eqs :=
  let e1 := remove_equation (Eq Full res (R res')) e
  if reg_loc_unconstrained res (R res') e1 then
  if can_undef undefs e1 then
  add_equations args args' e1
  else none else none

def kind_first_word := if Archi.big_endian then High else Low
def kind_second_word := if Archi.big_endian then Low else High

/-- The core transfer function.  It takes a set `e` of equations that must
  hold "after" and a block shape `shape` representing a matching pair
  of an RTL instruction and an LTL basic block.  It returns the set of
  equations that must hold "before" these instructions, or `None` if
  impossible. -/
def transfer_aux (f : RTL.function) (env : regenv)
                        (shape : block_shape) (e : eqs) : Option eqs :=
  match shape with
  | BSnop mv _s =>
      track_moves env mv e
  | BSmove src dst mv _s =>
      track_moves env mv (subst_reg dst src e)
  | BSmakelong src1 src2 dst mv _s =>
      let e1 := subst_reg_kind dst High src1 Full e
      let e2 := subst_reg_kind dst Low src2 Full e1
      if reg_unconstrained dst e2 then
      track_moves env mv e2
      else none
  | BSlowlong src dst mv _s =>
      let e1 := subst_reg_kind dst Full src Low e
      if reg_unconstrained dst e1 then
      track_moves env mv e1
      else none
  | BShighlong src dst mv _s =>
      let e1 := subst_reg_kind dst Full src High e
      if reg_unconstrained dst e1 then
      track_moves env mv e1
      else none
  | BSop op args res mv1 args' res' mv2 _s => do
      let e1 ← track_moves env mv2 e
      let e2 ← transfer_use_def args res args' res' (destroyed_by_op op) e1
      track_moves env mv1 e2
  | BSopdead _op _args res mv _s =>
      if reg_unconstrained res e then
      track_moves env mv e
      else none
  | BSload chunk addr args dst mv1 args' dst' mv2 _s => do
      let e1 ← track_moves env mv2 e
      let e2 ← transfer_use_def args dst args' dst' (destroyed_by_load chunk addr) e1
      track_moves env mv1 e2
  | BSload2 addr addr' args dst mv1 args1' dst1' mv2 args2' dst2' mv3 _s => do
      let e1 ← track_moves env mv3 e
      let e2 := remove_equation (Eq kind_second_word dst (R dst2')) e1
      if loc_unconstrained (R dst2') e2 then
      if can_undef (destroyed_by_load .Mint32 addr') e2 then do
      let e3 ← add_equations args args2' e2
      let e4 ← track_moves env mv2 e3
      let e5 := remove_equation (Eq kind_first_word dst (R dst1')) e4
      if loc_unconstrained (R dst1') e5 then
      if can_undef (destroyed_by_load .Mint32 addr) e5 then
      if reg_unconstrained dst e5 then do
      let e6 ← add_equations args args1' e5
      track_moves env mv1 e6
      else none else none else none
      else none else none
  | BSload2_1 addr args dst mv1 args' dst' mv2 _s => do
      let e1 ← track_moves env mv2 e
      let e2 := remove_equation (Eq kind_first_word dst (R dst')) e1
      if reg_loc_unconstrained dst (R dst') e2 then
      if can_undef (destroyed_by_load .Mint32 addr) e2 then do
      let e3 ← add_equations args args' e2
      track_moves env mv1 e3
      else none else none
  | BSload2_2 _addr addr' args dst mv1 args' dst' mv2 _s => do
      let e1 ← track_moves env mv2 e
      let e2 := remove_equation (Eq kind_second_word dst (R dst')) e1
      if reg_loc_unconstrained dst (R dst') e2 then
      if can_undef (destroyed_by_load .Mint32 addr') e2 then do
      let e3 ← add_equations args args' e2
      track_moves env mv1 e3
      else none else none
  | BSloaddead _chunk _addr _args dst mv _s =>
      if reg_unconstrained dst e then
      track_moves env mv e
      else none
  | BSstore chunk addr args src mv args' src' _s =>
      if can_undef (destroyed_by_store chunk addr) e then do
      let e1 ← add_equations (src :: args) (src' :: args') e
      track_moves env mv e1
      else none
  | BSstore2 addr addr' args src mv1 args1' src1' mv2 args2' src2' _s =>
      if can_undef (destroyed_by_store .Mint32 addr') e then do
      let e1 ← add_equations args args2'
                  (add_equation (Eq kind_second_word src (R src2')) e)
      let e2 ← track_moves env mv2 e1
      if can_undef (destroyed_by_store .Mint32 addr) e2 then do
      let e3 ← add_equations args args1'
                  (add_equation (Eq kind_first_word src (R src1')) e2)
      track_moves env mv1 e3
      else none
      else none
  | BScall sg ros args res mv1 ros' mv2 _s =>
      let args' := loc_arguments sg
      let res' := loc_result sg
      do
      let e1 ← track_moves env mv2 e
      let e2 ← remove_equations_res res res' e1
      if List.all (List.map R (regs_of_rpair res')) (fun l => reg_loc_unconstrained res l e2) then
      if no_caller_saves e2 then do
      let e3 ← add_equation_ros ros ros' e2
      let e4 ← add_equations_args args (proj_sig_args sg) args' e3
      track_moves env mv1 e4
      else none else none
  | BStailcall sg ros args mv1 ros' =>
      let args' := loc_arguments sg
      if tailcall_is_possible sg then
      if sg.sig_res = f.fn_sig.sig_res then
      if ros_compatible_tailcall ros' then do
      let e1 ← add_equation_ros ros ros' empty_eqs
      let e2 ← add_equations_args args (proj_sig_args sg) args' e1
      track_moves env mv1 e2
      else none else none else none
  | BSbuiltin ef args res mv1 args' res' mv2 _s => do
      let e1 ← track_moves env mv2 e
      let e2 ← remove_equations_builtin_res env res res' e1
      if List.all (params_of_builtin_res res) (fun r => reg_unconstrained r e2) then
      if List.all (params_of_builtin_res res') (fun mr => loc_unconstrained (R mr) e2) then
      if can_undef (destroyed_by_builtin ef) e2 then do
      let e3 ←
        match ef with
        | .EF_debug _ _ _ => add_equations_debug_args env args args' e2
        | _              => add_equations_builtin_args env args args' e2
      track_moves env mv1 e3
      else none else none else none
  | BScond cond args mv args' _s1 _s2 =>
      if can_undef (destroyed_by_cond cond) e then do
      let e1 ← add_equations args args' e
      track_moves env mv e1
      else none
  | BSjumptable arg mv arg' _tbl =>
      if can_undef destroyed_by_jumptable e then
      track_moves env mv (add_equation (Eq Full arg (R arg')) e)
      else none
  | BSreturn none mv =>
      track_moves env mv empty_eqs
  | BSreturn (some arg) mv =>
      let arg' := loc_result (RTL.fn_sig f)
      do
      let e1 ← add_equations_res arg (proj_sig_res (RTL.fn_sig f)) arg' empty_eqs
      track_moves env mv e1

/-- The main transfer function for the dataflow analysis.  Like `transfer_aux`,
  it infers the equations that must hold "before" as a function of the
  equations that must hold "after".  It also handles error propagation
  and reporting. -/
def transfer (f : RTL.function) (env : regenv) (shapes : PTree.t block_shape)
                    (pc : RTL.node) (after : res eqs) : res eqs :=
  match after with
  | Error _ => after
  | OK e =>
      match shapes ! pc with
      | none => Error (MSG "At PC " :: POS pc :: MSG ": unmatched block" :: [])
      | some shape =>
          match transfer_aux f env shape e with
          | none => Error (MSG "At PC " :: POS pc :: MSG ": invalid register allocation" :: [])
          | some e' => OK e'

/-! The semilattice for dataflow analysis.  Operates on analysis results
  of type `res eqs`, that is, either a set of equations or an error
  message.  Errors correspond to `Top`.  Sets of equations are ordered
  by inclusion. -/

namespace LEq

  abbrev t := res eqs

  def eq (x y : t) :=
    match x, y with
    | OK a, OK b => EqSet.Equal a b
    | Error _, Error _ => True
    | _, _ => False

  theorem eq_refl : ∀ x, eq x x := by
    intro x; cases x <;> simp [eq, EqSet.Equal, FSetAVLplus.Make.Equal, FSetAVL.Equal]

  theorem eq_sym : ∀ x y, eq x y → eq y x := by
    intro x y H
    cases x <;> cases y <;> simp only [eq] at H ⊢
    intro q; exact (H q).symm

  theorem eq_trans : ∀ x y z, eq x y → eq y z → eq x z := by
    intro x y z H H0
    cases x <;> cases y <;> cases z <;> simp only [eq] at H H0 ⊢
    intro q; exact (H q).trans (H0 q)

  def beq (x y : t) :=
    match x, y with
    | OK a, OK b => EqSet.equal a b
    | Error _, Error _ => true
    | _, _ => false

  theorem beq_correct : ∀ x y, beq x y = true → eq x y := by
    intro x y H
    cases x <;> cases y <;> simp only [beq, eq, Bool.false_eq_true] at H ⊢
    exact FSetAVL.equal_2 H

  def ge (x y : t) :=
    match x, y with
    | OK a, OK b => EqSet.Subset b a
    | Error _, _ => True
    | _, Error _ => False

  theorem ge_refl : ∀ x y, eq x y → ge x y := by
    intro x y H
    cases x <;> cases y <;> simp only [eq, ge] at H ⊢
    intro q h; exact (H q).mpr h

  theorem ge_trans : ∀ x y z, ge x y → ge y z → ge x z := by
    intro x y z H H0
    cases x <;> cases y <;> cases z <;> simp only [ge] at H H0 ⊢
    intro q h; exact H q (H0 q h)

  def bot : t := OK empty_eqs

  theorem ge_bot : ∀ x, ge x bot := by
    intro x; cases x <;> simp only [ge, bot]
    intro q h; exact absurd h (FSetAVL.empty_1 q)

  def lub (x y : t) : t :=
    match x, y with
    | OK a, OK b =>
        OK (mkeqs (EqSet.union (eqs1 a) (eqs1 b))
                  (EqSet2.union (eqs2 a) (eqs2 b)) (by
          intro q; constructor
          · intro H
            rcases FSetAVL.union_1 H with H | H
            · exact FSetAVL.union_2 ((eqs_same a q).mp H)
            · exact FSetAVL.union_3 ((eqs_same b q).mp H)
          · intro H
            rcases FSetAVL.union_1 H with H | H
            · exact FSetAVL.union_2 ((eqs_same a q).mpr H)
            · exact FSetAVL.union_3 ((eqs_same b q).mpr H)))
    | OK _, Error _ => y
    | Error _, _ => x

  theorem ge_lub_left : ∀ x y, ge (lub x y) x := by
    intro x y
    cases x <;> cases y <;> simp only [lub, ge]
    intro q h; exact FSetAVL.union_2 h

  theorem ge_lub_right : ∀ x y, ge (lub x y) y := by
    intro x y
    cases x <;> cases y <;> simp only [lub, ge]
    intro q h; exact FSetAVL.union_3 h

  /-- Lean: Rocq's `Module LEq <: SEMILATTICE`. -/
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

end LEq

/-! The backward dataflow solver is an instantiation of Kildall's algorithm. -/

-- Rocq: Module DS := Backward_Dataflow_Solver(LEq)(NodeSetBackward).
/-! Lean: the functor application is the namespace `DS` with the declarations of
`Backward_Dataflow_Solver` specialised to `LEq` and `NodeSetBackward` that the Rocq text uses
(CONVENTIONS §5). -/
namespace DS
  abbrev fixpoint_allnodes {A : Type} :=
    @Backward_Dataflow_Solver.fixpoint_allnodes LEq.instSEMILATTICE
      NodeSetBackward.instNODE_SET A
  abbrev fixpoint_allnodes_solution {A : Type} :=
    @Backward_Dataflow_Solver.fixpoint_allnodes_solution LEq.instSEMILATTICE
      NodeSetBackward.instNODE_SET A
end DS

/-- The control-flow graph that the solver operates on is the CFG of
  block shapes built by the structural check phase.  Here is its notion
  of successors. -/
def successors_block_shape (bsh : block_shape) : List RTL.node :=
  match bsh with
  | BSnop _mv s => s :: []
  | BSmove _src _dst _mv s => s :: []
  | BSmakelong _src1 _src2 _dst _mv s => s :: []
  | BSlowlong _src _dst _mv s => s :: []
  | BShighlong _src _dst _mv s => s :: []
  | BSop _op _args _res _mv1 _args' _res' _mv2 s => s :: []
  | BSopdead _op _args _res _mv s => s :: []
  | BSload _chunk _addr _args _dst _mv1 _args' _dst' _mv2 s => s :: []
  | BSload2 _addr _addr' _args _dst _mv1 _args1' _dst1' _mv2 _args2' _dst2' _mv3 s => s :: []
  | BSload2_1 _addr _args _dst _mv1 _args' _dst' _mv2 s => s :: []
  | BSload2_2 _addr _addr' _args _dst _mv1 _args' _dst' _mv2 s => s :: []
  | BSloaddead _chunk _addr _args _dst _mv s => s :: []
  | BSstore _chunk _addr _args _src _mv1 _args' _src' s => s :: []
  | BSstore2 _addr _addr' _args _src _mv1 _args1' _src1' _mv2 _args2' _src2' s => s :: []
  | BScall _sg _ros _args _res _mv1 _ros' _mv2 s => s :: []
  | BStailcall _sg _ros _args _mv1 _ros' => []
  | BSbuiltin _ef _args _res _mv1 _args' _res' _mv2 s => s :: []
  | BScond _cond _args _mv _args' s1 s2 => s1 :: s2 :: []
  | BSjumptable _arg _mv _arg' tbl => tbl
  | BSreturn _optarg _mv => []

def analyze (f : RTL.function) (env : regenv) (bsh : PTree.t block_shape) :=
  DS.fixpoint_allnodes bsh successors_block_shape (transfer f env bsh)

/-! # Validating and translating functions and programs -/

/-- Checking equations at function entry point.  The RTL function receives
  its arguments in the list `rparams` of pseudoregisters.  The LTL function
  receives them in the list `lparams` of locations dictated by the
  calling conventions, with arguments of type `Tlong` being split in
  two 32-bit halves.  We check that the equations `e` that must hold
  at the beginning of the functions are compatible with these calling
  conventions, in the sense that all equations involving a pseudoreg
  `r` from `rparams` is of the form `r = l [Full]` or `r = l [Low]`
  or `r = l [High]`, where `l` is the corresponding element of `lparams`.

  Note that `e` can contain additional equations `r' = l [kind]`
  involving pseudoregs `r'` not in `rparams`: these equations are
  automatically satisfied since the initial value of `r'` is `Vundef`. -/
def compat_entry (rparams : List reg) (lparams : List (rpair loc)) (e : eqs) : Bool :=
  match rparams, lparams with
  | [], [] => true
  | r1 :: rl,  .One l1 :: ll =>
      compat_left r1 l1 e && compat_entry rl ll e
  | r1 :: rl, .Twolong l1 l2 :: ll =>
      compat_left2 r1 l1 l2 e && compat_entry rl ll e
  | _, _ => false

/-- Checking the satisfiability of equations inferred at function entry
  point.  We also check that the RTL and LTL functions agree in signature
  and stack size. -/
def check_entrypoints_aux (rtl : RTL.function) (ltl : LTL.function)
                                 (env : regenv) (e1 : eqs) : Option Unit := do
  let mv ← pair_entrypoints rtl ltl
  let e2 ← track_moves env mv e1
  if compat_entry (RTL.fn_params rtl)
                          (loc_parameters (RTL.fn_sig rtl)) e2 then
  if can_undef destroyed_at_function_entry e2 then
  if RTL.fn_stacksize rtl = LTL.fn_stacksize ltl then
  if RTL.fn_sig rtl = LTL.fn_sig ltl then
  some ()
  else none else none else none else none

-- Rocq: Local Close Scope option_monad_scope.

-- Rocq: Local Open Scope error_monad_scope.

def check_entrypoints (rtl : RTL.function) (ltl : LTL.function)
                             (env : regenv) (bsh : PTree.t block_shape)
                             (a : PMap.t LEq.t) : res Unit := do
  let e1 ← transfer rtl env bsh (RTL.fn_entrypoint rtl) (a !! (RTL.fn_entrypoint rtl))
  match check_entrypoints_aux rtl ltl env e1 with
  | none => Error (msg "invalid register allocation at entry point")
  | some _ => OK ()

/-- Putting it all together, this is the validation function for
  a source RTL function and an LTL function generated by the external
  register allocator. -/
def check_function (rtl : RTL.function) (ltl : LTL.function) (env : regenv) :
    res Unit :=
  let bsh := pair_codes rtl ltl
  match analyze rtl env bsh with
  | none => Error (msg "allocation analysis diverges")
  | some a => check_entrypoints rtl ltl env bsh a

/-! `regalloc` is the external register allocator.  It is written in OCaml
  in file `backend/Regalloc.ml`. -/

-- Rocq: Parameter regalloc: RTL.function -> res LTL.function.
/-! Lean: the extraction `Parameter regalloc` is the section variable `regalloc` below, an
explicit argument of `transf_function`, `transf_fundef` and `transf_program` (CONVENTIONS §4):
the port's driver passes the allocation computed by CompCert (an untrusted input). -/
section
variable (regalloc : RTL.function → res LTL.function)

/-- Register allocation followed by validation. -/
def transf_function (f : RTL.function) : res LTL.function :=
  match type_function f with
  | Error m => Error m
  | OK env =>
      match regalloc f with
      | Error m => Error m
      | OK tf => do let _x ← check_function f tf env; OK tf

def transf_fundef (fd : RTL.fundef) : res LTL.fundef :=
  AST.transf_partial_fundef (transf_function regalloc) fd

def transf_program (p : RTL.program) : res LTL.program :=
  transform_partial_program (transf_fundef regalloc) p

end

end CompCert.Allocation

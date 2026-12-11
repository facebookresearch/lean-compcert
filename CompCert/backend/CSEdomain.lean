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

import CompCert.backend.ValueDomain
import CompCert.common.Globalenvs
import CompCert.common.Values
import CompCert.lean.support.MapsPositive

-- Lean port of CompCert 3.17 backend/CSEdomain.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.CSEdomain

/-! The abstract domain for value numbering, used in common
    subexpression elimination. -/

-- Rocq: Require Import Coqlib Maps.
-- Rocq: Require Import AST Integers Values Memory Builtins Globalenvs Events.
-- Rocq: Require Import Op Registers RTL.
-- Rocq: Require Import ValueDomain.
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Integers CompCert.Values CompCert.Builtins
  CompCert.Globalenvs CompCert.Events CompCert.Op CompCert.Registers CompCert.RTL
  CompCert.ValueDomain

-- Lean: the decidable equalities that Rocq's `eq_builtin_arg`/`PTree` deciders provide.
deriving instance DecidableEq for AST.builtin_arg
deriving instance DecidableEq for PTree
deriving instance DecidableEq for PMap

/-! Value numbers are represented by positive integers.  Equations are
  of the form `valnum = rhs` or `valnum >= rhs`, where the right-hand
  sides `rhs` are either arithmetic operations or memory loads, `=` is
  strict equality of values, and `>=` is the "more defined than" relation
  over values. -/

abbrev valnum := positive

inductive rhs : Type where
  | Op : operation → List valnum → rhs
  | Load : AST.memory_chunk → addressing → List valnum → aptr → rhs
  | Builtin : Builtins.builtin_function → List (AST.builtin_arg valnum) → rhs
  deriving DecidableEq, Inhabited

-- Lean: Rocq's single-constructor `Inductive equation := Eq (v) (strict) (r)` is a structure with
-- the constructor `Eq` (not exported: it would clash with Lean's `Eq`) and fields named after
-- Rocq's binders.
structure equation : Type where
  Eq ::
  v : valnum
  strict : Bool
  r : rhs
  deriving DecidableEq, Inhabited

abbrev eq_valnum : ∀ (x y : valnum), Decidable (x = y) := peq

abbrev eq_list_valnum : ∀ (x y : List valnum), Decidable (x = y) := fun x y => decEq x y

/-! Equality of `rhs` up to differences in regions attached to `Load` rhs. -/

inductive rhs_compat : rhs → rhs → Prop where
  | rhs_compat_op : ∀ op vl,
      rhs_compat (.Op op vl) (.Op op vl)
  | rhs_compat_load : ∀ chunk addr vl p1 p2,
      rhs_compat (.Load chunk addr vl p1) (.Load chunk addr vl p2)
  | rhs_compat_builtin : ∀ bf args,
      rhs_compat (.Builtin bf args) (.Builtin bf args)

theorem rhs_compat_sym : ∀ rh1 rh2,
  rhs_compat rh1 rh2 → rhs_compat rh2 rh1 := by
  intro rh1 rh2 h
  cases h <;> constructor

def compat_rhs (r1 r2 : rhs) : Bool :=
  match r1, r2 with
  | .Op op1 vl1, .Op op2 vl2 => decide (op1 = op2) && decide (vl1 = vl2)
  | .Load chunk1 addr1 vl1 _p1, .Load chunk2 addr2 vl2 _p2 =>
      decide (chunk1 = chunk2) && decide (addr1 = addr2) && decide (vl1 = vl2)
  | .Builtin bf1 args1, .Builtin bf2 args2 =>
      decide (bf1 = bf2) && decide (args1 = args2)
  | _, _ => false

theorem compat_rhs_sound : ∀ r1 r2,
  compat_rhs r1 r2 = true → rhs_compat r1 r2 := by
  intro r1 r2 h
  cases r1 <;> cases r2 <;> simp [compat_rhs, Bool.and_eq_true] at h
  · obtain ⟨rfl, rfl⟩ := h; constructor
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; constructor
  · obtain ⟨rfl, rfl⟩ := h; constructor

/-! A value numbering is a collection of equations between value numbers
  plus a partial map from registers to value numbers.  Additionally,
  we maintain the next unused value number, so as to easily generate
  fresh value numbers.  We also maintain a reverse mapping from value
  numbers to registers, redundant with the mapping from registers to
  value numbers, in order to speed up some operations. -/

structure numbering : Type where
  mknumbering ::
  num_next : valnum                  -- first unused value number
  num_eqs : List equation            -- valid equations
  num_reg : PTree valnum             -- mapping register to valnum
  num_val : PMap (List reg)          -- reverse mapping valnum to regs containing it
  deriving Inhabited, DecidableEq

def empty_numbering : numbering :=
  { num_next := 1,
    num_eqs  := [],
    num_reg  := PTree.empty,
    num_val  := PMap.init [] }

/-! A numbering is well formed if all value numbers mentioned are below
  `num_next`.  Moreover, the `num_val` reverse mapping must be consistent
  with the `num_reg` direct mapping. -/

def valnums_rhs (r : rhs) : List valnum :=
  match r with
  | .Op _op vl => vl
  | .Load _chunk _addr vl _ap => vl
  | .Builtin _bf args => AST.params_of_builtin_args args

def wf_rhs (next : valnum) (r : rhs) : Prop :=
  ∀ v, v ∈ valnums_rhs r → Plt v next

def wf_equation (next : valnum) (e : equation) : Prop :=
  match e with | .Eq l _str r => Plt l next ∧ wf_rhs next r

-- Lean: the positivity of the value numbers (Rocq: their type `positive`) is recorded by three
-- Lean-only fields (CONVENTIONS P3), placed next to the Rocq field they complete.
structure wf_numbering (n : numbering) : Prop where
  /-- Lean: `num_next` is positive. -/
  nextPositive : 0 < n.num_next
  wf_num_eqs : ∀ e,
      e ∈ n.num_eqs → wf_equation n.num_next e
  /-- Lean: the value numbers of the equations are positive. -/
  equationsPositive : ∀ e, e ∈ n.num_eqs →
    0 < e.v ∧ ∀ v, v ∈ valnums_rhs e.r → 0 < v
  wf_num_reg : ∀ r v,
      PTree.get r n.num_reg = some v → Plt v n.num_next
  /-- Lean: the value numbers of the register map are positive. -/
  regsPositive : ∀ r v, PTree.get r n.num_reg = some v → 0 < v
  wf_num_val : ∀ r v,
      r ∈ PMap.get v n.num_val → PTree.get r n.num_reg = some v

export wf_numbering (wf_num_eqs wf_num_reg wf_num_val)

-- Rocq: Global Hint Resolve wf_num_eqs wf_num_reg wf_num_val: cse.

/-! Satisfiability of numberings.  A numbering holds in a concrete
  execution state if there exists a valuation assigning values to
  value numbers that satisfies the equations and register mapping
  of the numbering. -/

abbrev valuation := valnum → val

inductive rhs_eval_to (valu : valuation) (ge : genv) (sp : val) (m : Mem.mem) :
                                                     rhs → val → Prop where
  | op_eval_to : ∀ {op vl v},
      eval_operation ge sp op (List.map valu vl) m = some v →
      rhs_eval_to valu ge sp m (.Op op vl) v
  | load_eval_to : ∀ {chunk addr vl a v p},
      eval_addressing ge sp addr (List.map valu vl) = some a →
      Mem.loadv chunk m a = some v →
      rhs_eval_to valu ge sp m (.Load chunk addr vl p) v
  | builtin_eval_to : ∀ {bf args vargs v},
      Events.eval_builtin_args ge valu sp m args vargs →
      Builtins.builtin_function_sem bf vargs = some v →
      rhs_eval_to valu ge sp m (.Builtin bf args) v

theorem rhs_eval_to_compat : ∀ valu ge sp m rh v rh',
  rhs_eval_to valu ge sp m rh v →
  rhs_compat rh rh' →
  rhs_eval_to valu ge sp m rh' v := by
  intro valu ge sp m rh v rh' h1 h2
  cases h1 <;> cases h2 <;> constructor <;> assumption

/-! A `Load` equation carries a region (abstract pointer) `p`,
    characterizing which part of memory is being read.
    The following predicate makes sure the actual address
    belongs to the given region. -/

-- Lean: Rocq's `genv_match bc ge` (ValueDomain) is the Lean-only `GenvMatch bc ge` below.
/-- Lean: the port's form of ValueDomain's `genv_match` at an RTL global environment. -/
def GenvMatch (bc : block_classification) (ge : genv) : Prop :=
  (∀ id b, (Globalenvs.Genv.find_symbol ge) id = some b ↔ bc b = .BCglob id) ∧
  (∀ b, b < ge.genv_next → bc b ≠ .BCinvalid ∧ bc b ≠ .BCstack)

inductive rhs_valid (valu : valuation) (ge : genv) : val → rhs → Prop where
  | op_valid : ∀ sp op vl,
      rhs_valid valu ge sp (.Op op vl)
  | load_valid : ∀ {sp chunk addr vl p b ofs bc},
      eval_addressing ge (.Vptr sp Ptrofs.zero) addr (List.map valu vl) = some (.Vptr b ofs) →
      pmatch bc b ofs p → GenvMatch bc ge → bc sp = .BCstack →
      rhs_valid valu ge (.Vptr sp Ptrofs.zero) (.Load chunk addr vl p)
  | builtin_valid : ∀ sp bf args,
      rhs_valid valu ge sp (.Builtin bf args)

inductive equation_holds (valu : valuation) (ge : genv) (sp : val) (m : Mem.mem) :
                                                      equation → Prop where
  | eq_holds_strict : ∀ {l r},
      rhs_eval_to valu ge sp m r (valu l) →
      rhs_valid valu ge sp r →
      equation_holds valu ge sp m (.Eq l true r)
  | eq_holds_lessdef : ∀ {l r v},
      rhs_eval_to valu ge sp m r v → Values.Val.lessdef v (valu l) →
      rhs_valid valu ge sp r →
      equation_holds valu ge sp m (.Eq l false r)

-- Lean: the header is on one line (the mirror metric reads a continuation line as a field).
structure numbering_holds (valu : valuation) (ge : genv) (sp : val) (rs : regset) (m : Mem.mem) (n : numbering) : Prop where
  num_holds_wf : wf_numbering n
  num_holds_eq : ∀ eq,
     eq ∈ n.num_eqs → equation_holds valu ge sp m eq
  num_holds_reg : ∀ r v,
     PTree.get r n.num_reg = some v → rs.get r = valu v

export numbering_holds (num_holds_wf num_holds_eq num_holds_reg)

-- Rocq: Global Hint Resolve num_holds_wf num_holds_eq num_holds_reg: cse.

/-- The initial value numbering, at function entry. -/
theorem empty_numbering_holds :
  ∀ valu ge sp rs m,
  numbering_holds valu ge sp rs m empty_numbering := by
  intro valu ge sp rs m
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp [empty_numbering] at he
    · intro e he
      simp [empty_numbering] at he
    · intro r v hget
      simp [empty_numbering, PTree.empty, PTree.get] at hget
    · intro r v hget
      simp [empty_numbering, PTree.empty, PTree.get] at hget
    · intro r v hmem
      simp [empty_numbering, PMap.get, PMap.init, PTree.empty, PTree.get] at hmem
  · intro e he
    simp [empty_numbering] at he
  · intro r v hget
    simp [empty_numbering, PTree.empty, PTree.get] at hget

/-! Simplification of comparisons when the two arguments have the same value number,
    and therefore are equal. -/

def combine_comparison (c : Comparison) (x y : valnum) : Option Bool :=
  if x = y then
    some (match c with
            | .Ceq | .Cle | .Cge => true
            | .Cne | .Clt | .Cgt => false)
  else
    none

-- Lean: `combine_comparison` succeeds only on equal value numbers.
private theorem combine_comparison_eq {c : Comparison} {x y : valnum} {res' : Bool}
    (h : combine_comparison c x y = some res') : x = y := by
  unfold combine_comparison at h
  split at h
  · assumption
  · contradiction

theorem combine_comparison_cmp_sound :
  ∀ (valu : valnum → val) c x y res res',
  combine_comparison c x y = some res' →
  Val.cmp_bool c (valu x) (valu y) = some res →
  res = res' := by
  intro valu c x y res res' hcombine hcmp
  obtain rfl := combine_comparison_eq hcombine
  have hold : Val.cmp_bool c (valu x) (valu x) = some res := hcmp
  cases c <;> simp only [combine_comparison, if_true, Option.some.injEq] at hcombine <;>
    subst hcombine <;> cases hvalue : valu x <;>
    simp [hvalue, Val.cmp_bool, Val.cmp_bool, Int.cmp, Wrd.cmp, Wrd.eq, Wrd.lt] at hold ⊢ <;>
    first | assumption | exact hold.symm

theorem combine_comparison_cmpu_sound :
  ∀ (valu : valnum → val) m c x y res res',
  combine_comparison c x y = some res' →
  Val.cmpu_bool (Mem.valid_pointer m) c (valu x) (valu y) = some res →
  res = res' := by
  intro valu m c x y res res' hcombine hcmp
  obtain rfl := combine_comparison_eq hcombine
  have hold : Val.cmpu_bool (Mem.valid_pointer m) c (valu x) (valu x) = some res := hcmp
  cases c <;> simp only [combine_comparison, if_true, Option.some.injEq] at hcombine <;>
    subst hcombine <;> cases hvalue : valu x <;>
    simp [hvalue, Val.cmpu_bool, Archi.ptr64, Wrd.cmpu, Wrd.eq, Wrd.ltu] at hold ⊢ <;>
    first | assumption | exact hold.symm | (rcases hold with ⟨_, hr⟩; exact hr) |
      (rcases hold with ⟨_, hr⟩; exact hr.symm)

theorem combine_comparison_cmpl_sound :
  ∀ (valu : valnum → val) c x y res res',
  combine_comparison c x y = some res' →
  Val.cmpl_bool c (valu x) (valu y) = some res →
  res = res' := by
  intro valu c x y res res' hcombine hcmp
  obtain rfl := combine_comparison_eq hcombine
  have hold : Val.cmpl_bool c (valu x) (valu x) = some res := hcmp
  cases c <;> simp only [combine_comparison, if_true, Option.some.injEq] at hcombine <;>
    subst hcombine <;> cases hvalue : valu x <;>
    simp [hvalue, Val.cmpl_bool, Val.cmpl_bool, Int64.cmp, Wrd.cmp, Wrd.eq, Wrd.lt] at hold ⊢ <;>
    first | assumption | exact hold.symm

theorem combine_comparison_cmplu_sound :
  ∀ (valu : valnum → val) m c x y res res',
  combine_comparison c x y = some res' →
  Val.cmplu_bool (Mem.valid_pointer m) c (valu x) (valu y) = some res →
  res = res' := by
  intro valu m c x y res res' hcombine hcmp
  obtain rfl := combine_comparison_eq hcombine
  have hold : Val.cmplu_bool (Mem.valid_pointer m) c (valu x) (valu x) = some res := hcmp
  cases c <;> simp only [combine_comparison, if_true, Option.some.injEq] at hcombine <;>
    subst hcombine <;> cases hvalue : valu x <;>
    simp [hvalue, Val.cmplu_bool, Archi.ptr64, Ptrofs.cmpu, Wrd.cmpu, Wrd.eq, Wrd.ltu] at hold ⊢ <;>
    first | assumption | exact hold.symm | (rcases hold with ⟨_, hr⟩; exact hr) |
      (rcases hold with ⟨_, hr⟩; exact hr.symm)

end CompCert.CSEdomain

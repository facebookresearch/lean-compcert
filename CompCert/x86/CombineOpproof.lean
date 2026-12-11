/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-                 Xavier Leroy, INRIA Paris                           -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.x86.CombineOp
import CompCert.backend.CSEdomain
import CompCert.common.Values

-- Lean port of CompCert 3.17 x86/CombineOpproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.CombineOpproof

/-! Recognition of combined operations, addressing modes and conditions
  during the `CSE` phase. -/

-- Rocq: From Coq Require Import FunInd.
-- Rocq: Require Import Coqlib.
-- Rocq: Require Import Integers Values Memory.
-- Rocq: Require Import Op RTL CSEdomain.
-- Rocq: Require Import CombineOp.
open CompCert.Coqlib CompCert.Integers CompCert.Values CompCert.Op CompCert.RTL CompCert.CSEdomain
  CompCert.CombineOp
-- Lean: `simp` unfolds the `Wrd` layer of lib/Integers (`Int.zero` is `0`, ...) and Coqlib's
-- `option_map` (Rocq's `eval_negate_condition`).
attribute [local simp] CompCert.Wrd.add CompCert.Wrd.sub CompCert.Wrd.zero CompCert.Wrd.one CompCert.Wrd.eq
  CompCert.Coqlib.option_map

-- Lean: the previous port's bodies of `combine_addr_32`, `combine_addr_64` and `combine_op`
-- (`Option.map` for the inner `match`es), whose `fun_cases` case analyses the proofs below
-- follow; equal to Rocq's bodies (`combine_addr_32_eq_old`, ...).
section OLD_BODIES

variable (get : CompCert.CombineOp.valnum → Option rhs)

-- Lean: previous port's proof step for `combine_cond'_sound`
-- (former names and bodies; ADAPTATIONS O4).
private def combineAddr32Old (addr : addressing) (args : List CompCert.CombineOp.valnum) : Option (addressing × List CompCert.CombineOp.valnum) :=
  match addr, args with
  | .Aindexed n, x :: [] =>
      match get x with
      | some (.Op (.Olea a) ys) =>
          (offset_addressing a n).map (fun a' => (a', ys))
      | _ => none
  | _, _ => none

-- Lean: previous port's proof step for `combine_addr_32_sound`
-- (former names and bodies; ADAPTATIONS O4).
private def combineAddr64Old (addr : addressing) (args : List CompCert.CombineOp.valnum) : Option (addressing × List CompCert.CombineOp.valnum) :=
  match addr, args with
  | .Aindexed n, x :: [] =>
      match get x with
      | some (.Op (.Oleal a) ys) =>
          (offset_addressing a n).map (fun a' => (a', ys))
      | _ => none
  | _, _ => none

-- Lean: previous port's proof step for `combine_cond'_sound`
-- (former names and bodies; ADAPTATIONS O4).
private theorem combine_addr_32_eq_old (addr : addressing) (args : List CompCert.CombineOp.valnum) :
    combine_addr_32 get addr args = combineAddr32Old get addr args := by
  unfold combine_addr_32 combineAddr32Old
  cases addr <;> try rfl
  rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> try rfl
  dsimp only
  cases get x with
  | none => rfl
  | some r =>
      cases r with
      | Op op ys => cases op <;> (try rfl); dsimp only; cases offset_addressing _ _ <;> rfl
      | _ => rfl

-- Lean: previous port's proof step for `combine_addr_32_sound`
-- (former names and bodies; ADAPTATIONS O4).
private theorem combine_addr_64_eq_old (addr : addressing) (args : List CompCert.CombineOp.valnum) :
    combine_addr_64 get addr args = combineAddr64Old get addr args := by
  unfold combine_addr_64 combineAddr64Old
  cases addr <;> try rfl
  rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> try rfl
  dsimp only
  cases get x with
  | none => rfl
  | some r =>
      cases r with
      | Op op ys => cases op <;> (try rfl); dsimp only; cases offset_addressing _ _ <;> rfl
      | _ => rfl

-- Lean: previous port's proof step for `combine_addr_sound`
-- (former names and bodies; ADAPTATIONS O4).
private def combineOpOld (op : operation) (args : List CompCert.CombineOp.valnum) : Option (operation × List CompCert.CombineOp.valnum) :=
  match op, args with
  | .Olea addr, _ => combine_addr_32 get addr args |>.map (fun (addr', args') => (.Olea addr', args'))
  | .Oleal addr, _ => combine_addr_64 get addr args |>.map (fun (addr', args') => (.Oleal addr', args'))
  | .Oandimm n, [x] =>
      match get x with | some (.Op (.Oandimm m) ys) => some (.Oandimm (Wrd.and m n), ys) | _ => none
  | .Oorimm n, [x] =>
      match get x with | some (.Op (.Oorimm m) ys) => some (.Oorimm (Wrd.or m n), ys) | _ => none
  | .Oxorimm n, [x] =>
      match get x with | some (.Op (.Oxorimm m) ys) => some (.Oxorimm (Wrd.xor m n), ys) | _ => none
  | .Oandlimm n, [x] =>
      match get x with | some (.Op (.Oandlimm m) ys) => some (.Oandlimm (Wrd.and m n), ys) | _ => none
  | .Oorlimm n, [x] =>
      match get x with | some (.Op (.Oorlimm m) ys) => some (.Oorlimm (Wrd.or m n), ys) | _ => none
  | .Oxorlimm n, [x] =>
      match get x with | some (.Op (.Oxorlimm m) ys) => some (.Oxorlimm (Wrd.xor m n), ys) | _ => none
  | .Ocmp cond, _ =>
      match combine_cond' cond args with
      | some b => some (if b then (.Ointconst 1, []) else (.Ointconst 0, []))
      | none => (combine_cond get cond args).map (fun (cond', args') => (.Ocmp cond', args'))
  | .Osel cond ty, x :: y :: rest =>
      match combine_cond' cond rest with
      | some b => some (.Omove, [if b then x else y])
      | none =>
          if x == y then some (.Omove, [x])
          else (combine_cond get cond rest).map (fun (cond', args') =>
            (.Osel cond' ty, x :: y :: args'))
  | _, _ => none

-- Lean: previous port's proof step for `combine_addr_sound`
-- (former names and bodies; ADAPTATIONS O4).
private theorem combine_op_eq_old (op : operation) (args : List CompCert.CombineOp.valnum) :
    combine_op get op args = combineOpOld get op args := by
  cases op
  all_goals first
    | rfl
    | (simp only [combine_op, combineOpOld]; cases combine_addr_32 get _ _ <;> rfl)
    | (simp only [combine_op, combineOpOld]; cases combine_addr_64 get _ _ <;> rfl)
    | skip
  all_goals simp only [combine_op, combineOpOld]
  all_goals first
    | (rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> (try rfl) <;> dsimp only <;>
        cases get x with
        | none => rfl
        | some r =>
            cases r with
            | Op op ys => cases op <;> rfl
            | _ => rfl)
    | skip
  case Ocmp cond =>
    cases combine_cond' cond args with
    | some b => cases b <;> rfl
    | none => dsimp only; cases combine_cond get cond args <;> rfl
  case Osel cond ty =>
    rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> (try rfl)
    dsimp only
    cases combine_cond' cond rest with
    | some b => rfl
    | none =>
        dsimp only
        by_cases hxy : x = y
        · simp [hxy]
        · simp only [hxy, if_false, beq_iff_eq]
          cases combine_cond get cond rest <;> rfl

end OLD_BODIES

section COMBINE

variable {ge : genv}
variable {sp : val}
variable {m : Mem.mem}
variable {get : CompCert.CombineOp.valnum → Option rhs}
variable {valu : CompCert.CombineOp.valnum → val}
variable (get_sound : ∀ v rhs, get v = some rhs → rhs_eval_to valu ge sp m rhs (valu v))

-- Lean: previous port's proof step for `get_op_sound` (former names and bodies; ADAPTATIONS O4).
private theorem getOpSound
    (getSound : ∀ v rhs, get v = some rhs → rhs_eval_to valu ge sp m rhs (valu v))
    {v : CompCert.CombineOp.valnum} {op : operation} {args : List CompCert.CombineOp.valnum}
    (hget : get v = some (.Op op args)) :
    eval_operation ge sp op (args.map valu) m = some (valu v) := by
  have h := getSound v (.Op op args) hget
  cases h with
  | op_eval_to heval => exact heval

include get_sound in
theorem get_op_sound :
    ∀ v op vl, get v = some (.Op op vl) → eval_operation ge sp op (List.map valu vl) m = some (valu v) :=
  fun _ _ _ h => getOpSound get_sound h

-- Rocq: Ltac UseGetSound := (proof automation; the Lean proofs use `get_op_sound`)

-- Lean: previous port's proof step for `combine_compimm_ne_0_sound`
-- (former names and bodies; ADAPTATIONS O4).
private theorem combineCompimmNeZeroSound
    (getSound : ∀ v rhs, get v = some rhs → rhs_eval_to valu ge sp m rhs (valu v))
    {x : CompCert.CombineOp.valnum} {cond : condition} {args : List CompCert.CombineOp.valnum}
    (hcombine : combine_compimm_ne_0 get x = some (cond, args)) :
    eval_condition cond (args.map valu) m =
        Val.cmp_bool .Cne (valu x) (.Vint 0) ∧
      eval_condition cond (args.map valu) m =
        Val.cmpu_bool (Mem.valid_pointer m) .Cne (valu x) (.Vint 0) := by
  fun_cases combine_compimm_ne_0 get x
  case case1 comparison values hget =>
    simp only [combine_compimm_ne_0, hget, Option.some.injEq, Prod.mk.injEq] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hop := getOpSound getSound hget
    change some (Val.of_optbool (eval_condition comparison (values.map valu) m)) =
      some (valu x) at hop
    cases hc : eval_condition comparison (values.map valu) m with
    | none =>
        rw [hc] at hop
        simp only [Val.of_optbool, Option.some.injEq] at hop
        rw [← hop]
        simp [Val.cmp_bool, Val.cmpu_bool, eval_condition, Archi.ptr64, CompCert.Archi.ptr64]
    | some b =>
        rw [hc] at hop
        simp only [Val.of_optbool, Option.some.injEq] at hop
        rw [← hop]
        cases b <;> simp [Val.of_bool, Vtrue, Vfalse,
          Val.cmp_bool, Val.cmpu_bool, Wrd.cmp, Wrd.cmpu, Wrd.eq]
  case case2 immediate values hget =>
    simp only [combine_compimm_ne_0, hget, Option.some.injEq, Prod.mk.injEq] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hop := getOpSound getSound hget
    cases values with
    | nil => simp [eval_operation] at hop
    | cons v rest => cases rest with
      | cons => simp [eval_operation] at hop
      | nil =>
          simp only [List.map_cons, List.map_nil, eval_operation,
            Option.some.injEq] at hop ⊢
          rw [← hop]
          cases hv : valu v <;>
            simp [eval_condition, Val.cmp_bool, Val.cmpu_bool,
              Archi.ptr64, CompCert.Archi.ptr64, hv, Wrd.cmp, Wrd.cmpu, Wrd.eq,
              Values.Val.maskzero_bool, Values.Val.and, Values.Val.xor, Values.Val.cmp_bool, Int.and,
              Int.xor, Int.eq, Int.cmp, Int.zero]
  case case3 immediate values hget =>
    simp only [combine_compimm_ne_0, hget, Option.some.injEq, Prod.mk.injEq] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hop := getOpSound getSound hget
    cases values with
    | nil => simp [eval_operation] at hop
    | cons v rest => cases rest with
      | cons => simp [eval_operation] at hop
      | nil =>
          simp only [List.map_cons, List.map_nil, eval_operation,
            Option.some.injEq] at hop ⊢
          rw [← hop]
          cases hv : valu v <;>
            simp [eval_condition, Val.cmp_bool, Val.cmpu_bool,
              Archi.ptr64, CompCert.Archi.ptr64, hv, Wrd.cmp, Wrd.cmpu, Wrd.eq,
              Values.Val.maskzero_bool, Values.Val.and, Values.Val.xor, Values.Val.cmp_bool, Int.and,
              Int.xor, Int.eq, Int.cmp, Int.zero]
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
          simpa only [Wrd.xor, BitVec.xor_eq_zero_iff]
  all_goals simp [combine_compimm_ne_0] at hcombine

include get_sound in
theorem combine_compimm_ne_0_sound :
    ∀ x cond args,
    combine_compimm_ne_0 get x = some (cond, args) →
    eval_condition cond (List.map valu args) m = Val.cmp_bool .Cne (valu x) (Vint Int.zero) ∧
    eval_condition cond (List.map valu args) m =
      Val.cmpu_bool (Mem.valid_pointer m) .Cne (valu x) (Vint Int.zero) :=
  fun _ _ _ h => combineCompimmNeZeroSound get_sound h

-- Lean: previous port's proof step for `combine_compimm_eq_0_sound`
-- (former names and bodies; ADAPTATIONS O4).
private theorem combineCompimmEqZeroSound
    (getSound : ∀ v rhs, get v = some rhs → rhs_eval_to valu ge sp m rhs (valu v))
    {x : CompCert.CombineOp.valnum} {cond : condition} {args : List CompCert.CombineOp.valnum}
    (hcombine : combine_compimm_eq_0 get x = some (cond, args)) :
    eval_condition cond (args.map valu) m =
        Val.cmp_bool .Ceq (valu x) (.Vint 0) ∧
      eval_condition cond (args.map valu) m =
        Val.cmpu_bool (Mem.valid_pointer m) .Ceq (valu x) (.Vint 0) := by
  fun_cases combine_compimm_eq_0 get x
  case case1 comparison values hget =>
    simp only [combine_compimm_eq_0, hget, Option.some.injEq, Prod.mk.injEq] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hop := getOpSound getSound hget
    change some (Val.of_optbool (eval_condition comparison (values.map valu) m)) =
      some (valu x) at hop
    rw [eval_negate_condition]
    cases hc : eval_condition comparison (values.map valu) m with
    | none =>
        rw [hc] at hop
        simp only [Val.of_optbool, Option.some.injEq] at hop
        rw [← hop]
        simp [Val.cmp_bool, Val.cmpu_bool]
    | some b =>
        rw [hc] at hop
        simp only [Val.of_optbool, Option.some.injEq] at hop
        rw [← hop]
        cases b <;> simp [Val.of_bool, Vtrue, Vfalse,
          Val.cmp_bool, Val.cmpu_bool, Wrd.cmp, Wrd.cmpu, Wrd.eq]
  case case2 immediate values hget =>
    simp only [combine_compimm_eq_0, hget, Option.some.injEq, Prod.mk.injEq] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hop := getOpSound getSound hget
    cases values with
    | nil => simp [eval_operation] at hop
    | cons v rest => cases rest with
      | cons => simp [eval_operation] at hop
      | nil =>
          simp only [List.map_cons, List.map_nil, eval_operation,
            Option.some.injEq] at hop ⊢
          rw [← hop]
          cases hv : valu v <;>
            simp [eval_condition, Val.cmp_bool, Val.cmpu_bool,
              Archi.ptr64, CompCert.Archi.ptr64, hv, Wrd.cmp, Wrd.cmpu, Wrd.eq,
              Values.Val.maskzero_bool, Values.Val.and, Values.Val.xor, Values.Val.cmp_bool, Int.and,
              Int.xor, Int.eq, Int.cmp, Int.zero]
  case case3 immediate values hget =>
    simp only [combine_compimm_eq_0, hget, Option.some.injEq, Prod.mk.injEq] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hop := getOpSound getSound hget
    cases values with
    | nil => simp [eval_operation] at hop
    | cons v rest => cases rest with
      | cons => simp [eval_operation] at hop
      | nil =>
          simp only [List.map_cons, List.map_nil, eval_operation,
            Option.some.injEq] at hop ⊢
          rw [← hop]
          cases hv : valu v <;>
            simp [eval_condition, Val.cmp_bool, Val.cmpu_bool,
              Archi.ptr64, CompCert.Archi.ptr64, hv, Wrd.cmp, Wrd.cmpu, Wrd.eq,
              Values.Val.maskzero_bool, Values.Val.and, Values.Val.xor, Values.Val.cmp_bool, Int.and,
              Int.xor, Int.eq, Int.cmp, Int.zero]
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
          simpa only [Wrd.xor, BitVec.xor_eq_zero_iff]
  all_goals simp [combine_compimm_eq_0] at hcombine

include get_sound in
theorem combine_compimm_eq_0_sound :
    ∀ x cond args,
    combine_compimm_eq_0 get x = some (cond, args) →
    eval_condition cond (List.map valu args) m = Val.cmp_bool .Ceq (valu x) (Vint Int.zero) ∧
    eval_condition cond (List.map valu args) m =
      Val.cmpu_bool (Mem.valid_pointer m) .Ceq (valu x) (Vint Int.zero) :=
  fun _ _ _ h => combineCompimmEqZeroSound get_sound h

-- Lean: previous port's proof step for `combine_compimm_eq_1_sound`
-- (former names and bodies; ADAPTATIONS O4).
private theorem combineCompimmEqOneSound
    (getSound : ∀ v rhs, get v = some rhs → rhs_eval_to valu ge sp m rhs (valu v))
    {x : CompCert.CombineOp.valnum} {cond : condition} {args : List CompCert.CombineOp.valnum}
    (hcombine : combine_compimm_eq_1 get x = some (cond, args)) :
    eval_condition cond (args.map valu) m =
        Val.cmp_bool .Ceq (valu x) (.Vint 1) ∧
      eval_condition cond (args.map valu) m =
        Val.cmpu_bool (Mem.valid_pointer m) .Ceq (valu x) (.Vint 1) := by
  fun_cases combine_compimm_eq_1 get x
  case case1 comparison values hget =>
    simp only [combine_compimm_eq_1, hget, Option.some.injEq, Prod.mk.injEq] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hop := getOpSound getSound hget
    change some (Val.of_optbool (eval_condition comparison (values.map valu) m)) =
      some (valu x) at hop
    cases hc : eval_condition comparison (values.map valu) m with
    | none =>
        rw [hc] at hop
        simp only [Val.of_optbool, Option.some.injEq] at hop
        rw [← hop]
        simp [Val.cmp_bool, Val.cmpu_bool]
    | some b =>
        rw [hc] at hop
        simp only [Val.of_optbool, Option.some.injEq] at hop
        rw [← hop]
        cases b <;> simp [Val.of_bool, Vtrue, Vfalse,
          Val.cmp_bool, Val.cmpu_bool, Wrd.cmp, Wrd.cmpu, Wrd.eq]
  all_goals simp [combine_compimm_eq_1] at hcombine

include get_sound in
theorem combine_compimm_eq_1_sound :
    ∀ x cond args,
    combine_compimm_eq_1 get x = some (cond, args) →
    eval_condition cond (List.map valu args) m = Val.cmp_bool .Ceq (valu x) (Vint Int.one) ∧
    eval_condition cond (List.map valu args) m =
      Val.cmpu_bool (Mem.valid_pointer m) .Ceq (valu x) (Vint Int.one) :=
  fun _ _ _ h => combineCompimmEqOneSound get_sound h

-- Lean: previous port's proof step for `combine_compimm_ne_1_sound`
-- (former names and bodies; ADAPTATIONS O4).
private theorem combineCompimmNeOneSound
    (getSound : ∀ v rhs, get v = some rhs → rhs_eval_to valu ge sp m rhs (valu v))
    {x : CompCert.CombineOp.valnum} {cond : condition} {args : List CompCert.CombineOp.valnum}
    (hcombine : combine_compimm_ne_1 get x = some (cond, args)) :
    eval_condition cond (args.map valu) m =
        Val.cmp_bool .Cne (valu x) (.Vint 1) ∧
      eval_condition cond (args.map valu) m =
        Val.cmpu_bool (Mem.valid_pointer m) .Cne (valu x) (.Vint 1) := by
  fun_cases combine_compimm_ne_1 get x
  case case1 comparison values hget =>
    simp only [combine_compimm_ne_1, hget, Option.some.injEq, Prod.mk.injEq] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hop := getOpSound getSound hget
    change some (Val.of_optbool (eval_condition comparison (values.map valu) m)) =
      some (valu x) at hop
    rw [eval_negate_condition]
    cases hc : eval_condition comparison (values.map valu) m with
    | none =>
        rw [hc] at hop
        simp only [Val.of_optbool, Option.some.injEq] at hop
        rw [← hop]
        simp [Val.cmp_bool, Val.cmpu_bool]
    | some b =>
        rw [hc] at hop
        simp only [Val.of_optbool, Option.some.injEq] at hop
        rw [← hop]
        cases b <;> simp [Val.of_bool, Vtrue, Vfalse,
          Val.cmp_bool, Val.cmpu_bool, Wrd.cmp, Wrd.cmpu, Wrd.eq]
  all_goals simp [combine_compimm_ne_1] at hcombine

include get_sound in
theorem combine_compimm_ne_1_sound :
    ∀ x cond args,
    combine_compimm_ne_1 get x = some (cond, args) →
    eval_condition cond (List.map valu args) m = Val.cmp_bool .Cne (valu x) (Vint Int.one) ∧
    eval_condition cond (List.map valu args) m =
      Val.cmpu_bool (Mem.valid_pointer m) .Cne (valu x) (Vint Int.one) :=
  fun _ _ _ h => combineCompimmNeOneSound get_sound h

-- Lean: previous port's proof step for `combine_cond_sound`
-- (former names and bodies; ADAPTATIONS O4).
private theorem combineCondSound
    (getSound : ∀ v rhs, get v = some rhs → rhs_eval_to valu ge sp m rhs (valu v))
    {cond cond' : condition} {args args' : List CompCert.CombineOp.valnum}
    (hcombine : combine_cond get cond args = some (cond', args')) :
    eval_condition cond' (args'.map valu) m =
      eval_condition cond (args.map valu) m := by
  fun_cases combine_cond get cond args
  all_goals try simp only [beq_iff_eq] at *
  all_goals subst_vars
  all_goals first
    | simpa [eval_condition] using (combineCompimmNeZeroSound getSound hcombine).1
    | simpa [eval_condition] using (combineCompimmNeOneSound getSound hcombine).1
    | simpa [eval_condition] using (combineCompimmEqZeroSound getSound hcombine).1
    | simpa [eval_condition] using (combineCompimmEqOneSound getSound hcombine).1
    | simpa [eval_condition] using (combineCompimmNeZeroSound getSound hcombine).2
    | simpa [eval_condition] using (combineCompimmNeOneSound getSound hcombine).2
    | simpa [eval_condition] using (combineCompimmEqZeroSound getSound hcombine).2
    | simpa [eval_condition] using (combineCompimmEqOneSound getSound hcombine).2
    | simp_all [combine_cond]

include get_sound in
theorem combine_cond_sound :
    ∀ cond args cond' args',
    combine_cond get cond args = some (cond', args') →
    eval_condition cond' (List.map valu args') m = eval_condition cond (List.map valu args) m :=
  fun _ _ _ _ h => combineCondSound get_sound h

-- Lean: previous port's proof step for `combine_cond'_sound`
-- (former names and bodies; ADAPTATIONS O4).
private theorem combineCondPrimeSound {cond : condition} {args : List CompCert.CombineOp.valnum}
    {result expected : Bool}
    (hcombine : combine_cond' cond args = some expected)
    (heval : eval_condition cond (args.map valu) m = some result) :
    result = expected := by
  fun_cases combine_cond' cond args
  case case1 comparison x y =>
    exact combine_comparison_cmp_sound valu comparison x y result expected
      hcombine (by simpa [eval_condition] using heval)
  case case2 comparison x y =>
    exact combine_comparison_cmpu_sound valu m comparison x y result expected
      hcombine (by simpa [eval_condition] using heval)
  case case3 comparison x y =>
    exact combine_comparison_cmpl_sound valu comparison x y result expected
      hcombine (by simpa [eval_condition] using heval)
  case case4 comparison x y =>
    exact combine_comparison_cmplu_sound valu m comparison x y result expected
      hcombine (by simpa [eval_condition] using heval)
  case case5 => simp [combine_cond'] at hcombine

theorem combine_cond'_sound :
    ∀ cond args res res',
    combine_cond' cond args = some res' →
    eval_condition cond (List.map valu args) m = some res →
    res = res' :=
  fun _ _ _ _ h1 h2 => combineCondPrimeSound h1 h2

-- Lean: previous port's proof step for `combine_addr_32_sound`
-- (former names and bodies; ADAPTATIONS O4).
private theorem combineAddr32Sound
    (getSound : ∀ v rhs, get v = some rhs → rhs_eval_to valu ge sp m rhs (valu v))
    {addr addr' : addressing} {args args' : List CompCert.CombineOp.valnum}
    (hcombine : combine_addr_32 get addr args = some (addr', args')) :
    eval_addressing32 ge sp addr' (args'.map valu) =
      eval_addressing32 ge sp addr (args.map valu) := by
  rw [combine_addr_32_eq_old] at hcombine
  fun_cases combineAddr32Old get addr args
  rename_i delta x inner ys hget
  have hlea := getOpSound getSound hget
  have hinner : eval_addressing32 ge sp inner (ys.map valu) = some (valu x) := hlea
  simp only [combineAddr32Old, hget] at hcombine
  simp only [offset_addressing] at hcombine
  split at hcombine <;> simp_all
  rename_i hvalid
  rcases hcombine with ⟨rfl, rfl⟩
  rw [Op.eval_offset_addressing_total_32 ge sp inner (ys.map valu) delta _ hinner]
  rfl
  all_goals simp [combineAddr32Old] at hcombine

include get_sound in
theorem combine_addr_32_sound :
    ∀ addr args addr' args',
    combine_addr_32 get addr args = some (addr', args') →
    eval_addressing32 ge sp addr' (List.map valu args') = eval_addressing32 ge sp addr (List.map valu args) :=
  fun _ _ _ _ h => combineAddr32Sound get_sound h

-- Lean: previous port's proof step for `combine_addr_64_sound`
-- (former names and bodies; ADAPTATIONS O4).
private theorem combineAddr64Sound
    (getSound : ∀ v rhs, get v = some rhs → rhs_eval_to valu ge sp m rhs (valu v))
    {addr addr' : addressing} {args args' : List CompCert.CombineOp.valnum}
    (hcombine : combine_addr_64 get addr args = some (addr', args')) :
    eval_addressing64 ge sp addr' (args'.map valu) =
      eval_addressing64 ge sp addr (args.map valu) := by
  rw [combine_addr_64_eq_old] at hcombine
  fun_cases combineAddr64Old get addr args
  rename_i delta x inner ys hget
  have hlea := getOpSound getSound hget
  have hinner : eval_addressing64 ge sp inner (ys.map valu) = some (valu x) := hlea
  simp only [combineAddr64Old, hget] at hcombine
  simp only [offset_addressing] at hcombine
  split at hcombine <;> simp_all
  rename_i hvalid
  rcases hcombine with ⟨rfl, rfl⟩
  rw [Op.eval_offset_addressing_total_64 ge sp inner (ys.map valu) delta _ hinner]
  rfl
  all_goals simp [combineAddr64Old] at hcombine

include get_sound in
theorem combine_addr_64_sound :
    ∀ addr args addr' args',
    combine_addr_64 get addr args = some (addr', args') →
    eval_addressing64 ge sp addr' (List.map valu args') = eval_addressing64 ge sp addr (List.map valu args) :=
  fun _ _ _ _ h => combineAddr64Sound get_sound h

include get_sound in
theorem combine_addr_sound :
    ∀ addr args addr' args',
    combine_addr get addr args = some (addr', args') →
    eval_addressing ge sp addr' (List.map valu args') = eval_addressing ge sp addr (List.map valu args) := by
  intro addr args addr' args' h
  simpa [combine_addr, eval_addressing, Archi.ptr64, CompCert.Archi.ptr64] using
    combine_addr_64_sound get_sound addr args addr' args' h

-- Lean: previous port's proof step used by the lemmas below (ADAPTATIONS O4).
private theorem normalizeLessdefSelf (value : val) (ty : AST.typ) :
    Val.lessdef (Val.normalize value ty) value := by
  cases value <;> cases ty <;>
    simp [Val.normalize, Archi.ptr64, CompCert.Archi.ptr64] <;> first | exact .lessdef_refl _ | exact .lessdef_undef _

-- Lean: previous port's proof step for `combine_op_sound`
-- (former names and bodies; ADAPTATIONS O4).
set_option maxHeartbeats 1000000 in
private theorem combineOpSound
    (getSound : ∀ v rhs, get v = some rhs → rhs_eval_to valu ge sp m rhs (valu v))
    {op op' : operation} {args args' : List CompCert.CombineOp.valnum} {result : val}
    (hcombine : combine_op get op args = some (op', args'))
    (heval : eval_operation ge sp op (args.map valu) m = some result) :
    ∃ result', eval_operation ge sp op' (args'.map valu) m = some result' ∧
      Val.lessdef result result' := by
  rw [combine_op_eq_old] at hcombine
  fun_cases combineOpOld get op args
  all_goals simp [combineOpOld] at hcombine
  case case1 =>
    rcases hcombine with ⟨addr', haddr, rfl⟩
    refine ⟨result, ?_, .lessdef_refl _⟩
    rw [← heval]
    simpa [eval_operation] using combineAddr32Sound getSound haddr
  case case2 =>
    rcases hcombine with ⟨addr', haddr, rfl⟩
    refine ⟨result, ?_, .lessdef_refl _⟩
    rw [← heval]
    simpa [eval_operation] using combineAddr64Sound getSound haddr
  case case3 n x inner ys hget =>
    simp [hget] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hinner := getOpSound getSound hget
    cases ys with
    | nil => simp [eval_operation] at hinner
    | cons y rest => cases rest with
      | cons => simp [eval_operation] at hinner
      | nil =>
        simp only [List.map_cons, List.map_nil, eval_operation,
          Option.some.injEq] at hinner heval ⊢
        refine ⟨result, ?_, .lessdef_refl _⟩
        rw [← heval, ← hinner]
        exact (Val.and_assoc _ (Vint inner) (Vint n)).symm
  case case5 n x inner ys hget =>
    simp [hget] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hinner := getOpSound getSound hget
    cases ys with
    | nil => simp [eval_operation] at hinner
    | cons y rest => cases rest with
      | cons => simp [eval_operation] at hinner
      | nil =>
        simp only [List.map_cons, List.map_nil, eval_operation,
          Option.some.injEq] at hinner heval ⊢
        refine ⟨result, ?_, .lessdef_refl _⟩
        rw [← heval, ← hinner]
        exact (Val.or_assoc _ (Vint inner) (Vint n)).symm
  case case7 n x inner ys hget =>
    simp [hget] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hinner := getOpSound getSound hget
    cases ys with
    | nil => simp [eval_operation] at hinner
    | cons y rest => cases rest with
      | cons => simp [eval_operation] at hinner
      | nil =>
        simp only [List.map_cons, List.map_nil, eval_operation,
          Option.some.injEq] at hinner heval ⊢
        refine ⟨result, ?_, .lessdef_refl _⟩
        rw [← heval, ← hinner]
        exact (Val.xor_assoc _ (Vint inner) (Vint n)).symm
  case case9 n x inner ys hget =>
    simp [hget] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hinner := getOpSound getSound hget
    cases ys with
    | nil => simp [eval_operation] at hinner
    | cons y rest => cases rest with
      | cons => simp [eval_operation] at hinner
      | nil =>
        simp only [List.map_cons, List.map_nil, eval_operation,
          Option.some.injEq] at hinner heval ⊢
        refine ⟨result, ?_, .lessdef_refl _⟩
        rw [← heval, ← hinner]
        exact (Val.andl_assoc _ (Vlong inner) (Vlong n)).symm
  case case11 n x inner ys hget =>
    simp [hget] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hinner := getOpSound getSound hget
    cases ys with
    | nil => simp [eval_operation] at hinner
    | cons y rest => cases rest with
      | cons => simp [eval_operation] at hinner
      | nil =>
        simp only [List.map_cons, List.map_nil, eval_operation,
          Option.some.injEq] at hinner heval ⊢
        refine ⟨result, ?_, .lessdef_refl _⟩
        rw [← heval, ← hinner]
        exact (Val.orl_assoc _ (Vlong inner) (Vlong n)).symm
  case case13 n x inner ys hget =>
    simp [hget] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    have hinner := getOpSound getSound hget
    cases ys with
    | nil => simp [eval_operation] at hinner
    | cons y rest => cases rest with
      | cons => simp [eval_operation] at hinner
      | nil =>
        simp only [List.map_cons, List.map_nil, eval_operation,
          Option.some.injEq] at hinner heval ⊢
        refine ⟨result, ?_, .lessdef_refl _⟩
        rw [← heval, ← hinner]
        exact (Val.xorl_assoc _ (Vlong inner) (Vlong n)).symm
  case case15 cond b hcond =>
    simp [hcond] at hcombine
    cases b <;> simp at hcombine
    · rcases hcombine with ⟨rfl, rfl⟩
      cases hc : eval_condition cond (args.map valu) m with
      | none =>
          simp [eval_operation, hc] at heval
          subst result
          exact ⟨.Vint 0, by simp [eval_operation], .lessdef_undef _⟩
      | some actual =>
          have hb : actual = false := combineCondPrimeSound hcond hc
          subst actual
          simp [eval_operation, hc, Val.of_optbool, Val.of_bool, Vfalse] at heval
          subst result
          exact ⟨.Vint 0, by simp [eval_operation], .lessdef_refl _⟩
    · rcases hcombine with ⟨rfl, rfl⟩
      cases hc : eval_condition cond (args.map valu) m with
      | none =>
          simp [eval_operation, hc] at heval
          subst result
          exact ⟨.Vint 1, by simp [eval_operation], .lessdef_undef _⟩
      | some actual =>
          have hb : actual = true := combineCondPrimeSound hcond hc
          subst actual
          simp [eval_operation, hc, Val.of_optbool, Val.of_bool, Vtrue] at heval
          subst result
          exact ⟨.Vint 1, by simp [eval_operation], .lessdef_refl _⟩
  case case16 cond hnone =>
    simp [hnone] at hcombine
    rcases hcombine with ⟨cond', hcond, rfl⟩
    refine ⟨result, ?_, .lessdef_refl _⟩
    rw [← heval]
    simp only [eval_operation]
    rw [combineCondSound getSound hcond]
  case case17 cond ty x y rest b hcond =>
    simp [hcond] at hcombine
    cases b <;> simp at hcombine
    · rcases hcombine with ⟨rfl, rfl⟩
      cases hc : eval_condition cond (rest.map valu) m with
      | none =>
          simp [eval_operation, hc] at heval
          subst result
          exact ⟨valu y, by simp [eval_operation], .lessdef_undef _⟩
      | some actual =>
          have hb : actual = false := combineCondPrimeSound hcond hc
          subst actual
          simp [eval_operation, hc] at heval
          subst result
          exact ⟨valu y, by simp [eval_operation],
            normalizeLessdefSelf _ ty⟩
    · rcases hcombine with ⟨rfl, rfl⟩
      cases hc : eval_condition cond (rest.map valu) m with
      | none =>
          simp [eval_operation, hc] at heval
          subst result
          exact ⟨valu x, by simp [eval_operation], .lessdef_undef _⟩
      | some actual =>
          have hb : actual = true := combineCondPrimeSound hcond hc
          subst actual
          simp [eval_operation, hc] at heval
          subst result
          exact ⟨valu x, by simp [eval_operation],
            normalizeLessdefSelf _ ty⟩
  case case18 cond ty x y rest hnone heq =>
    have hxy : x = y := beq_iff_eq.mp heq
    subst y
    simp [hnone] at hcombine
    rcases hcombine with ⟨rfl, rfl⟩
    cases hc : eval_condition cond (rest.map valu) m <;>
      simp [eval_operation, hc, Values.Val.select] at heval ⊢
    · subst result
      exact .lessdef_undef _
    · subst result
      exact normalizeLessdefSelf _ ty
  case case19 cond ty x y rest hnone hne =>
    have hxy : x ≠ y := by
      intro h
      subst y
      simp at hne
    rw [hnone, if_neg hxy] at hcombine
    cases hc : combine_cond get cond rest with
    | none => simp [hc] at hcombine
    | some pair =>
        rcases pair with ⟨cond', rest'⟩
        simp [hc] at hcombine
        rcases hcombine with ⟨rfl, rfl⟩
        refine ⟨result, ?_, .lessdef_refl _⟩
        rw [← heval]
        simp only [List.map_cons, eval_operation]
        rw [combineCondSound getSound hc]

include get_sound in
theorem combine_op_sound :
    ∀ op args op' args' r,
    combine_op get op args = some (op', args') →
    eval_operation ge sp op (List.map valu args) m = some r →
    ∃ r', eval_operation ge sp op' (List.map valu args') m = some r' ∧ Val.lessdef r r' := by
  intro op args op' args' r h1 h2
  exact combineOpSound get_sound h1 h2

end COMBINE

end CompCert.CombineOpproof

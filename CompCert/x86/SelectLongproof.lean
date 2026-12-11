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
import CompCert.lib.Coqlib
import CompCert.lib.Integers
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.x86.Op
import CompCert.x86.SelectOp
import CompCert.x86.SelectOpproof
import CompCert.backend.SplitLong
import CompCert.backend.SplitLongproof
import CompCert.x86.SelectLong
import CompCert.lean.support.IntegersPort

-- Lean: `simp` unfolds the `Wrd` layer of lib/Integers (`Int.zero` is `0`, ...).
attribute [local simp] CompCert.Wrd.add CompCert.Wrd.sub CompCert.Wrd.zero CompCert.Wrd.one CompCert.Wrd.eq
  CompCert.Coqlib.option_map

-- Lean: facts about `Val.of_optbool`, `option_map` and `Ocmp`.
private theorem of_optbool_some (b : Bool) :
    CompCert.Values.Val.of_optbool (some b) = CompCert.Values.Val.of_bool b := by
  cases b <;> rfl
private theorem option_map_eq_map {A B : Type} (f : A → B) (o : Option A) :
    CompCert.Coqlib.option_map f o = Option.map f o := by
  cases o <;> rfl
private theorem eval_operation_Ocmp_some {F V : Type} {genv : CompCert.Globalenvs.Genv.t F V}
    {sp : CompCert.Values.val} {c : CompCert.Op.condition} {vl : List CompCert.Values.val}
    {m : CompCert.Mem.mem} {b : Bool} (h : CompCert.Op.eval_condition c vl m = some b) :
    CompCert.Op.eval_operation genv sp (.Ocmp c) vl m = some (CompCert.Values.Val.of_bool b) := by
  simp only [CompCert.Op.eval_operation, h, of_optbool_some]

-- Lean port of CompCert 3.17 x86/SelectLongproof.v; differences: see docs/mirror/ADAPTATIONS.md

/-! Lean: the previous port's proofs of the 64-bit smart constructors (formerly the modules
`Target/X86_64/SelectLongProof`, `SelectLongBitwiseProof`, `SelectLongLeftShiftProof`,
`SelectLongArithmeticProof`), private in namespace `CompCert.SelectLongproof.Old`, over private
copies of the x86-64 bodies (the `Archi.splitlong = false` branches): Rocq's theorems in section
`CMCONSTR` below are derived from them through equations between the mirror functions and the copies
(ADAPTATIONS SF2). -/

-- Lean: the previous port's soundness predicates (stated against Cminor's `eval_unop`/`eval_binop`,
-- for any global environment), private like the whole block.
namespace CompCert.SelectLongproof.Old

open CompCert.CminorSel

variable {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env} {m : Mem.mem}

private def UnaryConstructorSound (cstr : expr → expr) (op : Cminor.unary_operation) : Prop :=
  ∀ {le a x y}, eval_expr S ge sp env m le a x → Cminor.eval_unop op x = some y →
    ∃ v, eval_expr S ge sp env m le (cstr a) v ∧ Values.Val.lessdef y v

private def BinaryConstructorSound (cstr : expr → expr → expr)
    (op : Cminor.binary_operation) : Prop :=
  ∀ {le a x b y z}, eval_expr S ge sp env m le a x → eval_expr S ge sp env m le b y →
    Cminor.eval_binop op x y m = some z →
    ∃ v, eval_expr S ge sp env m le (cstr a b) v ∧ Values.Val.lessdef z v

private def PartialUnaryConstructorSound (cstr : expr → expr) (op : Cminor.unary_operation) : Prop :=
  UnaryConstructorSound (S := S) (ge := ge) (sp := sp) (env := env) (m := m) cstr op

private def PartialBinaryConstructorSound (cstr : expr → expr → expr)
    (op : Cminor.binary_operation) : Prop :=
  BinaryConstructorSound (S := S) (ge := ge) (sp := sp) (env := env) (m := m) cstr op

end CompCert.SelectLongproof.Old

-- Lean: the 64-bit shift amount and the shift bodies stated with it, and two reassociations of
-- `Val.addl`, used by the proofs below.
namespace CompCert.SelectLongproof.Old

private def shiftAmount64 (n2 : I32) : Option I64 :=
  if Wrd.ltu n2 (Wrd.repr 32 64) then some (Wrd.repr 64 (Wrd.unsigned n2)) else none

private theorem shift_amount_toNat (n2 : I32) :
    (Wrd.repr 64 (Wrd.unsigned n2)).toNat = n2.toNat := by
  have h := n2.isLt
  simp only [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt]
  omega

private theorem shll_eq_amount (v1 v2 : Values.val) : Values.Val.shll v1 v2 =
    match v1, v2 with
    | .Vlong n1, .Vint n2 =>
        match shiftAmount64 n2 with | some k => .Vlong (Wrd.shl n1 k) | none => .Vundef
    | _, _ => .Vundef := by
  cases v1 <;> cases v2 <;> simp only [Values.Val.shll]
  rename_i n1 n2
  simp only [shiftAmount64]
  have hi : Int64.iwordsize' = Wrd.repr 32 64 := rfl
  rw [hi]
  split <;> simp [Int64.shl', Wrd.shl, shift_amount_toNat]

private theorem shrl_eq_amount (v1 v2 : Values.val) : Values.Val.shrl v1 v2 =
    match v1, v2 with
    | .Vlong n1, .Vint n2 =>
        match shiftAmount64 n2 with | some k => .Vlong (Wrd.shr n1 k) | none => .Vundef
    | _, _ => .Vundef := by
  cases v1 <;> cases v2 <;> simp only [Values.Val.shrl]
  rename_i n1 n2
  simp only [shiftAmount64]
  have hi : Int64.iwordsize' = Wrd.repr 32 64 := rfl
  rw [hi]
  split <;> simp [Int64.shr', Wrd.shr, shift_amount_toNat]

private theorem shrlu_eq_amount (v1 v2 : Values.val) : Values.Val.shrlu v1 v2 =
    match v1, v2 with
    | .Vlong n1, .Vint n2 =>
        match shiftAmount64 n2 with | some k => .Vlong (Wrd.shru n1 k) | none => .Vundef
    | _, _ => .Vundef := by
  cases v1 <;> cases v2 <;> simp only [Values.Val.shrlu]
  rename_i n1 n2
  simp only [shiftAmount64]
  have hi : Int64.iwordsize' = Wrd.repr 32 64 := rfl
  rw [hi]
  split <;> simp [Int64.shru', Wrd.shru, shift_amount_toNat]

private theorem addl_assoc_long_right (x y : Values.val) (n : I64) :
    Values.Val.addl (Values.Val.addl x (.Vlong n)) y =
      Values.Val.addl (Values.Val.addl x y) (.Vlong n) := by
  rw [Values.Val.addl_assoc, Values.Val.addl_commut (.Vlong n) y, ← Values.Val.addl_assoc]

private theorem addl_assoc_long_left (x y : Values.val) (n : I64) :
    Values.Val.addl x (Values.Val.addl y (.Vlong n)) =
      Values.Val.addl (Values.Val.addl x y) (.Vlong n) := by
  rw [Values.Val.addl_assoc]

end CompCert.SelectLongproof.Old

namespace CompCert.SelectLongproof.Old


open CompCert.CminorSel
open CompCert.SelectOp

-- Lean: the previous port's x86-64 bodies (the `Archi.splitlong = false` branches of Rocq's
-- SelectLong.vp, with the port's helpers), private copies read by the proofs of this block; the
-- equations `*_eq` of section `CMCONSTR` relate each mirror function of x86/SelectLong.lean to its copy
-- (definitionally, `Archi.splitlong = false`).
-- Lean: `Enil`, `e ::: Enil`, `e1 ::: e2 ::: Enil` (Rocq notations of CminorSel).
private def nil : exprlist := .Enil

private def one (e : expr) : exprlist := .Econs e .Enil

private def two (e₁ e₂ : expr) : exprlist := .Econs e₁ (.Econs e₂ .Enil)

-- Lean: `Int64.shl'`, `Int64.shru'`, `Int64.shr'` (shift of a 64-bit integer by a 32-bit amount).
private def shl64 (x : I64) (n : I32) : I64 :=
  Wrd.shl x (Wrd.repr 64 (Wrd.unsigned n))

private def shru64 (x : I64) (n : I32) : I64 :=
  Wrd.shru x (Wrd.repr 64 (Wrd.unsigned n))

private def shr64 (x : I64) (n : I32) : I64 :=
  Wrd.shr x (Wrd.repr 64 (Wrd.unsigned n))

private def longconst (n : I64) : expr := .Eop (.Olongconst n) nil

private def isLongconst : expr → Option I64
  | .Eop (.Olongconst n) .Enil => some n
  | _ => none

private def intoflong : expr → expr
  | .Eop (.Olongconst n) .Enil =>
      .Eop (.Ointconst (Wrd.repr 32 (Wrd.unsigned n))) nil
  | e => .Eop .Olowlong (one e)

private def longofint (e : expr) : expr :=
  match SplitLong.is_intconst e with
  | some n => longconst (Wrd.repr 64 (Wrd.signed n))
  | none => .Eop .Ocast32signed (one e)

private def longofintu (e : expr) : expr :=
  match SplitLong.is_intconst e with
  | some n => longconst (Wrd.repr 64 (Wrd.unsigned n))
  | none => .Eop .Ocast32unsigned (one e)

private def notl (e : expr) : expr :=
  match e with
  | .Eop (.Olongconst n) .Enil => longconst (Wrd.not n)
  | .Eop .Onotl (.Econs t .Enil) => t
  | _ => .Eop .Onotl (one e)

private def andlimm (n : I64) (e : expr) : expr :=
  if n == 0 then longconst 0
  else if n == Wrd.mone then e
  else match e with
  | .Eop (.Olongconst m) .Enil => longconst (Wrd.and n m)
  | .Eop (.Oandlimm m) (.Econs t .Enil) => .Eop (.Oandlimm (Wrd.and n m)) (one t)
  | _ => .Eop (.Oandlimm n) (one e)

private def andl (e₁ e₂ : expr) : expr :=
  match e₁, e₂ with
  | .Eop (.Olongconst n) .Enil, e => andlimm n e
  | e, .Eop (.Olongconst n) .Enil => andlimm n e
  | _, _ => .Eop .Oandl (two e₁ e₂)

private def orlimm (n : I64) (e : expr) : expr :=
  if n == 0 then e
  else if n == Wrd.mone then longconst Wrd.mone
  else match e with
  | .Eop (.Olongconst m) .Enil => longconst (Wrd.or n m)
  | .Eop (.Oorlimm m) (.Econs t .Enil) => .Eop (.Oorlimm (Wrd.or n m)) (one t)
  | _ => .Eop (.Oorlimm n) (one e)

private def orl (e₁ e₂ : expr) : expr :=
  match e₁, e₂ with
  | .Eop (.Olongconst n) .Enil, e => orlimm n e
  | e, .Eop (.Olongconst n) .Enil => orlimm n e
  | .Eop (.Oshllimm n₁) (.Econs t₁ .Enil),
      .Eop (.Oshrluimm n₂) (.Econs t₂ .Enil) =>
      if n₁ + n₂ == Wrd.repr 32 64 && same_expr_pure t₁ t₂
      then .Eop (.Ororlimm n₂) (one t₁)
      else .Eop .Oorl (two e₁ e₂)
  | .Eop (.Oshrluimm n₂) (.Econs t₂ .Enil),
      .Eop (.Oshllimm n₁) (.Econs t₁ .Enil) =>
      if n₁ + n₂ == Wrd.repr 32 64 && same_expr_pure t₁ t₂
      then .Eop (.Ororlimm n₂) (one t₁)
      else .Eop .Oorl (two e₁ e₂)
  | _, _ => .Eop .Oorl (two e₁ e₂)

private def xorlimm (n : I64) (e : expr) : expr :=
  if n == 0 then e
  else if n == Wrd.mone then notl e
  else match e with
  | .Eop (.Olongconst m) .Enil => longconst (Wrd.xor n m)
  | .Eop (.Oxorlimm m) (.Econs t .Enil) => .Eop (.Oxorlimm (Wrd.xor n m)) (one t)
  | .Eop .Onotl (.Econs t .Enil) => .Eop (.Oxorlimm (Wrd.not n)) (one t)
  | _ => .Eop (.Oxorlimm n) (one e)

private def xorl (e₁ e₂ : expr) : expr :=
  match e₁, e₂ with
  | .Eop (.Olongconst n) .Enil, e => xorlimm n e
  | e, .Eop (.Olongconst n) .Enil => xorlimm n e
  | _, _ => .Eop .Oxorl (two e₁ e₂)

private def shllimm (e : expr) (n : I32) : expr :=
  if n == 0 then e
  else if !Wrd.ltu n (Wrd.repr 32 64) then
    .Eop .Oshll (two e (.Eop (.Ointconst n) nil))
  else match e with
  | .Eop (.Olongconst m) .Enil => longconst (shl64 m n)
  | .Eop (.Oshllimm m) (.Econs t .Enil) =>
      if Wrd.ltu (n + m) (Wrd.repr 32 64)
      then .Eop (.Oshllimm (n + m)) (one t)
      else .Eop (.Oshllimm n) (one e)
  | .Eop (.Oleal (.Aindexed ofs)) (.Econs t .Enil) =>
      if shift_is_scale n then
        .Eop (.Oleal (.Ascaled (Wrd.unsigned (shl64 1 n))
          (Wrd.unsigned (shl64 (Wrd.repr 64 ofs) n)))) (one t)
      else .Eop (.Oshllimm n) (one e)
  | _ =>
      if shift_is_scale n then
        .Eop (.Oleal (.Ascaled (Wrd.unsigned (shl64 1 n)) 0)) (one e)
      else .Eop (.Oshllimm n) (one e)

private def shrluimm (e : expr) (n : I32) : expr :=
  if n == 0 then e
  else if !Wrd.ltu n (Wrd.repr 32 64) then
    .Eop .Oshrlu (two e (.Eop (.Ointconst n) nil))
  else match e with
  | .Eop (.Olongconst m) .Enil => longconst (shru64 m n)
  | .Eop (.Oshrluimm m) (.Econs t .Enil) =>
      if Wrd.ltu (n + m) (Wrd.repr 32 64)
      then .Eop (.Oshrluimm (n + m)) (one t)
      else .Eop (.Oshrluimm n) (one e)
  | _ => .Eop (.Oshrluimm n) (one e)

private def shrlimm (e : expr) (n : I32) : expr :=
  if n == 0 then e
  else if !Wrd.ltu n (Wrd.repr 32 64) then
    .Eop .Oshrl (two e (.Eop (.Ointconst n) nil))
  else match e with
  | .Eop (.Olongconst m) .Enil => longconst (shr64 m n)
  | .Eop (.Oshrlimm m) (.Econs t .Enil) =>
      if Wrd.ltu (n + m) (Wrd.repr 32 64)
      then .Eop (.Oshrlimm (n + m)) (one t)
      else .Eop (.Oshrlimm n) (one e)
  | _ => .Eop (.Oshrlimm n) (one e)

private def shll (e₁ e₂ : expr) : expr :=
  match SplitLong.is_intconst e₂ with
  | some n => shllimm e₁ n
  | none => .Eop .Oshll (two e₁ e₂)

private def shrl (e₁ e₂ : expr) : expr :=
  match SplitLong.is_intconst e₂ with
  | some n => shrlimm e₁ n
  | none => .Eop .Oshrl (two e₁ e₂)

private def shrlu (e₁ e₂ : expr) : expr :=
  match SplitLong.is_intconst e₂ with
  | some n => shrluimm e₁ n
  | none => .Eop .Oshrlu (two e₁ e₂)

private def addlimm (n : I64) (e : expr) : expr :=
  if n == 0 then e
  else match e with
  | .Eop (.Olongconst m) .Enil => longconst (n + m)
  | .Eop (.Oleal addr) args =>
      .Eop (.Oleal (Op.offset_addressing_total addr (Wrd.signed n))) args
  | _ => .Eop (.Oleal (.Aindexed (Wrd.signed n))) (one e)

private def addl (e₁ e₂ : expr) : expr :=
  match e₁, e₂ with
  | .Eop (.Olongconst n) .Enil, e => addlimm n e
  | e, .Eop (.Olongconst n) .Enil => addlimm n e
  | .Eop (.Oleal (.Aindexed n₁)) (.Econs t₁ .Enil),
      .Eop (.Oleal (.Aindexed n₂)) (.Econs t₂ .Enil) =>
      .Eop (.Oleal (.Aindexed2 (n₁ + n₂))) (two t₁ t₂)
  | .Eop (.Oleal (.Aindexed n₁)) (.Econs t₁ .Enil),
      .Eop (.Oleal (.Ascaled scale n₂)) (.Econs t₂ .Enil) =>
      .Eop (.Oleal (.Aindexed2scaled scale (n₁ + n₂))) (two t₁ t₂)
  | .Eop (.Oleal (.Ascaled scale n₁)) (.Econs t₁ .Enil),
      .Eop (.Oleal (.Aindexed n₂)) (.Econs t₂ .Enil) =>
      .Eop (.Oleal (.Aindexed2scaled scale (n₁ + n₂))) (two t₂ t₁)
  | .Eop (.Oleal (.Ascaled scale n)) (.Econs t₁ .Enil), t₂ =>
      .Eop (.Oleal (.Aindexed2scaled scale n)) (two t₂ t₁)
  | t₁, .Eop (.Oleal (.Ascaled scale n)) (.Econs t₂ .Enil) =>
      .Eop (.Oleal (.Aindexed2scaled scale n)) (two t₁ t₂)
  | .Eop (.Oleal (.Aindexed n)) (.Econs t₁ .Enil), t₂ =>
      .Eop (.Oleal (.Aindexed2 n)) (two t₁ t₂)
  | t₁, .Eop (.Oleal (.Aindexed n)) (.Econs t₂ .Enil) =>
      .Eop (.Oleal (.Aindexed2 n)) (two t₁ t₂)
  | _, _ => .Eop (.Oleal (.Aindexed2 0)) (two e₁ e₂)

private def negl (e : expr) : expr :=
  match isLongconst e with
  | some n => longconst (Wrd.neg n)
  | none => .Eop .Onegl (one e)

private def subl (e₁ e₂ : expr) : expr :=
  match e₁, e₂ with
  | t, .Eop (.Olongconst n) .Enil => addlimm (Wrd.neg n) t
  | .Eop (.Oleal (.Aindexed n₁)) (.Econs t₁ .Enil),
      .Eop (.Oleal (.Aindexed n₂)) (.Econs t₂ .Enil) =>
      addlimm (Wrd.repr 64 (n₁ - n₂)) (.Eop .Osubl (two t₁ t₂))
  | .Eop (.Oleal (.Aindexed n)) (.Econs t₁ .Enil), t₂ =>
      addlimm (Wrd.repr 64 n) (.Eop .Osubl (two t₁ t₂))
  | t₁, .Eop (.Oleal (.Aindexed n)) (.Econs t₂ .Enil) =>
      addlimm (Wrd.repr 64 (-n)) (.Eop .Osubl (two t₁ t₂))
  | _, _ => .Eop .Osubl (two e₁ e₂)

-- Lean: `Int64.one_bits'` (Integers, not in the port's layer).
private def oneBits64 (n : I64) : List I32 :=
  List.map (fun i : Nat => Wrd.repr 32 (Int.ofNat i))
    ((List.range 64).filter fun i => n.getLsbD i)

private def mullimmBase (n : I64) (e : expr) : expr :=
  match oneBits64 n with
  | [i] => shllimm e i
  | [i, j] => .Elet e (addl (shllimm (.Eletvar 0) i) (shllimm (.Eletvar 0) j))
  | _ => .Eop (.Omullimm n) (one e)

private def mullimm (n : I64) (e : expr) : expr :=
  if n == 0 then longconst 0
  else if n == 1 then e
  else match e with
  | .Eop (.Olongconst m) .Enil => longconst (n * m)
  | .Eop (.Oleal (.Aindexed ofs)) (.Econs t .Enil) =>
      addlimm (n * Wrd.repr 64 ofs) (mullimmBase n t)
  | _ => mullimmBase n e

private def mull (e₁ e₂ : expr) : expr :=
  match e₁, e₂ with
  | .Eop (.Olongconst n) .Enil, e => mullimm n e
  | e, .Eop (.Olongconst n) .Enil => mullimm n e
  | _, _ => .Eop .Omull (two e₁ e₂)

private def mullhu (e : expr) (n : I64) : expr := .Eop .Omullhu (two e (longconst n))

private def mullhs (e : expr) (n : I64) : expr := .Eop .Omullhs (two e (longconst n))

private def shrxlimm (e : expr) (n : I32) : expr :=
  if n == 0 then e else .Eop (.Oshrxlimm n) (one e)

private def divluBase (e₁ e₂ : expr) : expr := .Eop .Odivlu (two e₁ e₂)

private def modluBase (e₁ e₂ : expr) : expr := .Eop .Omodlu (two e₁ e₂)

private def divlsBase (e₁ e₂ : expr) : expr := .Eop .Odivl (two e₁ e₂)

private def modlsBase (e₁ e₂ : expr) : expr := .Eop .Omodl (two e₁ e₂)

private def cmplu (c : Comparison) (e₁ e₂ : expr) : expr :=
  match isLongconst e₁, isLongconst e₂ with
  | some n₁, some n₂ =>
      .Eop (.Ointconst (if Wrd.cmpu c n₁ n₂ then 1 else 0)) nil
  | some n, none => .Eop (.Ocmp (.Ccompluimm (Integers.swap_comparison c) n)) (one e₂)
  | none, some n => .Eop (.Ocmp (.Ccompluimm c n)) (one e₁)
  | none, none => .Eop (.Ocmp (.Ccomplu c)) (two e₁ e₂)

private def cmpl (c : Comparison) (e₁ e₂ : expr) : expr :=
  match isLongconst e₁, isLongconst e₂ with
  | some n₁, some n₂ =>
      .Eop (.Ointconst (if Wrd.cmp c n₁ n₂ then 1 else 0)) nil
  | some n, none => .Eop (.Ocmp (.Ccomplimm (Integers.swap_comparison c) n)) (one e₂)
  | none, some n => .Eop (.Ocmp (.Ccomplimm c n)) (one e₁)
  | none, none => .Eop (.Ocmp (.Ccompl c)) (two e₁ e₂)

private def longoffloat (e : expr) : expr := .Eop .Olongoffloat (one e)

private def floatoflong (e : expr) : expr := .Eop .Ofloatoflong (one e)

private def longofsingle (e : expr) : expr := .Eop .Olongofsingle (one e)

private def singleoflong (e : expr) : expr := .Eop .Osingleoflong (one e)


variable {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env} {m : Mem.mem}

private theorem evalLongconst (le : letenv) (n : I64) :
    eval_expr S ge sp env m le (longconst n) (.Vlong n) := by
  exact .eval_Eop le (.Olongconst n) .Enil [] (.Vlong n) (.eval_Enil le) rfl

private theorem evalIntconst (le : letenv) (n : I32) :
    eval_expr S ge sp env m le (.Eop (.Ointconst n) .Enil) (.Vint n) := by
  exact .eval_Eop le (.Ointconst n) .Enil [] (.Vint n) (.eval_Enil le) rfl

private theorem evalLongconstInv {le : letenv} {n : I64} {value : Values.val}
    (h : eval_expr S ge sp env m le (longconst n) value) : value = .Vlong n := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs
      exact (Option.some.inj hop).symm

private theorem shiftNatLt {n : I32}
    (h : Wrd.ltu n (Wrd.repr 32 64) = true) : n.toNat < 64 := by
  have hi : (n.toNat : Int) < 64 := by
    simpa [Wrd.ltu, Wrd.unsigned, Wrd.repr] using h
  omega

private theorem isLongconstSound {le : letenv} {a : expr} {x : Values.val} {n : I64}
    (hc : isLongconst a = some n) (ha : eval_expr S ge sp env m le a x) : x = .Vlong n := by
  cases a with
  | Eop op args =>
      cases op <;> try { simp [isLongconst] at hc }
      case Olongconst k =>
        cases args with
        | Econs => simp [isLongconst] at hc
        | Enil =>
          simp [isLongconst] at hc
          subst k
          cases ha with
          | eval_Eop _ _ _ values _ hargs hop =>
            cases hargs
            exact (Option.some.inj hop).symm
  | _ => simp [isLongconst] at hc

private theorem evalDirectUnary (source : Cminor.unary_operation) (target : Op.operation)
    (semCorrect : ∀ {x y}, Cminor.eval_unop source x = some y →
      Op.eval_operation ge sp target [x] m = some y)
    {le : letenv} {a : expr} {x y : Values.val} (ha : eval_expr S ge sp env m le a x)
    (hop : Cminor.eval_unop source x = some y) :
    ∃ v, eval_expr S ge sp env m le (.Eop target (.Econs a .Enil)) v ∧ Values.Val.lessdef y v := by
  refine ⟨y, ?_, .lessdef_refl y⟩
  exact .eval_Eop le target _ [x] y (.eval_Econs le a .Enil x [] ha (.eval_Enil le))
    (semCorrect hop)

private theorem evalOp1Inv {le : letenv} {op : Op.operation} {a : expr} {x : Values.val}
    (h : eval_expr S ge sp env m le (.Eop op (.Econs a .Enil)) x) :
    ∃ v, eval_expr S ge sp env m le a v ∧
      Op.eval_operation ge sp op [v] m = some x := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs with
      | eval_Econs _ _ _ v values ha htail =>
          cases htail
          exact ⟨v, ha, hop⟩

private theorem evalOp2 (le : letenv) (op : Op.operation) (left right : expr)
    (leftValue rightValue value : Values.val)
    (hleft : eval_expr S ge sp env m le left leftValue)
    (hright : eval_expr S ge sp env m le right rightValue)
    (hop : Op.eval_operation ge sp op [leftValue, rightValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (two left right)) value :=
  .eval_Eop le op _ [leftValue, rightValue] value
    (.eval_Econs le left _ leftValue [rightValue] hleft
      (.eval_Econs le right .Enil rightValue [] hright (.eval_Enil le))) hop

private theorem evalOp1 (le : letenv) (op : Op.operation) (arg : expr)
    (argValue value : Values.val) (harg : eval_expr S ge sp env m le arg argValue)
    (hop : Op.eval_operation ge sp op [argValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (one arg)) value :=
  .eval_Eop le op _ [argValue] value
    (.eval_Econs le arg .Enil argValue [] harg (.eval_Enil le)) hop

private theorem lowordSem {x y : Values.val} (h : Cminor.eval_unop .Ointoflong x = some y) :
    Op.eval_operation ge sp .Olowlong [x] m = some y := by
  change some (Values.Val.loword x) = some y
  change some (Values.Val.loword x) = some y at h
  exact h

private theorem evalIntoflong : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) intoflong .Ointoflong := by
  intro le a x y ha hop
  by_cases hc : ∃ n, a = .Eop (.Olongconst n) .Enil
  · obtain ⟨n, rfl⟩ := hc
    have hx := isLongconstSound (by rfl) ha
    subst x
    cases hop
    exact ⟨_, evalIntconst le _, .lessdef_refl _⟩
  · have heq : intoflong a = .Eop .Olowlong (.Econs a .Enil) := by
      cases a with
      | Eop op args =>
          cases op <;> try rfl
          case Olongconst n =>
            cases args with
            | Enil => exact (hc ⟨n, rfl⟩).elim
            | Econs => rfl
      | _ => rfl
    rw [heq]
    exact evalDirectUnary .Ointoflong .Olowlong lowordSem ha hop

private theorem longofintSem {x y : Values.val} (h : Cminor.eval_unop .Olongofint x = some y) :
    Op.eval_operation ge sp .Ocast32signed [x] m = some y := by
  change some (Values.Val.longofint x) = some y
  change some (Values.Val.longofint x) = some y at h
  exact h

private theorem longofintuSem {x y : Values.val} (h : Cminor.eval_unop .Olongofintu x = some y) :
    Op.eval_operation ge sp .Ocast32unsigned [x] m = some y := by
  change some (Values.Val.longofintu x) = some y
  change some (Values.Val.longofintu x) = some y at h
  exact h

private theorem evalIntconstInv {le : letenv} {n : I32} {x : Values.val}
    (h : eval_expr S ge sp env m le (.Eop (.Ointconst n) .Enil) x) : x = .Vint n := by
  cases h with
  | eval_Eop _ _ _ values _ hargs heval =>
      cases hargs
      exact (Option.some.inj heval).symm

private theorem isIntconstSoundLocal {le : letenv} {a : expr} {x : Values.val} {n : I32}
    (hc : SplitLong.is_intconst a = some n) (ha : eval_expr S ge sp env m le a x) : x = .Vint n := by
  cases a with
  | Eop op args =>
      cases op <;> try { simp [SplitLong.is_intconst] at hc }
      case Ointconst k =>
        cases args with
        | Econs => simp [SplitLong.is_intconst] at hc
        | Enil =>
          simp [SplitLong.is_intconst] at hc
          subst k
          exact evalIntconstInv ha
  | _ => simp [SplitLong.is_intconst] at hc

private theorem evalLongofint : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) longofint .Olongofint := by
  intro le a x y ha hop
  cases hc : SplitLong.is_intconst a with
  | some n =>
      have hx : x = .Vint n := isIntconstSoundLocal hc ha
      subst x
      cases hop
      rw [show longofint a = longconst (Wrd.repr 64 (Wrd.signed n)) by simp [longofint, hc]]
      exact ⟨_, evalLongconst le _, .lessdef_refl _⟩
  | none =>
      simp [longofint, hc]
      exact evalDirectUnary .Olongofint .Ocast32signed longofintSem ha hop

private theorem evalLongofintu : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) longofintu .Olongofintu := by
  intro le a x y ha hop
  cases hc : SplitLong.is_intconst a with
  | some n =>
      have hx : x = .Vint n := isIntconstSoundLocal hc ha
      subst x
      cases hop
      rw [show longofintu a = longconst (Wrd.repr 64 (Wrd.unsigned n)) by simp [longofintu, hc]]
      exact ⟨_, evalLongconst le _, .lessdef_refl _⟩
  | none =>
      simp [longofintu, hc]
      exact evalDirectUnary .Olongofintu .Ocast32unsigned longofintuSem ha hop

private theorem bitExt64 {a b : I64}
    (h : ∀ i, i < 64 → a.getLsbD i = b.getLsbD i) : a = b :=
  BitVec.eq_of_getLsbD_eq h

private theorem moneBit64 (i : Nat) (hi : i < 64) :
    (Wrd.mone : I64).getLsbD i = true := by
  have hm : (Wrd.mone : I64) = BitVec.allOnes 64 := by decide
  rw [hm, BitVec.getLsbD_allOnes]
  simp [hi]

private theorem notNot64 (a : I64) : Wrd.not (Wrd.not a) = a := by
  apply bitExt64
  intro i hi
  simp only [Wrd.not, Wrd.xor, BitVec.getLsbD_xor, moneBit64 i hi]
  cases a.getLsbD i <;> decide

private theorem notlInvolutive {v x y : Values.val}
    (hop : Op.eval_operation ge sp .Onotl [v] m = some x)
    (hsrc : Cminor.eval_unop .Onotl x = some y) : Values.Val.lessdef y v := by
  have hop' : some (Values.Val.notl v) = some x := hop
  have hx := Option.some.inj hop'
  subst x
  have hsrc' : some (Values.Val.notl (Values.Val.notl v)) = some y := hsrc
  cases hsrc'
  cases v <;> try exact .lessdef_undef _
  case Vlong n =>
    change Values.Val.lessdef (.Vlong (Wrd.not (Wrd.not n))) (.Vlong n)
    rw [notNot64]
    exact .lessdef_refl _

private theorem evalNotl : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) notl .Onotl := by
  intro le expr x y hexpr hsrc
  fun_cases notl expr
  case case1 n =>
    have hx := isLongconstSound (n := n) (by rfl) hexpr
    subst x
    cases hsrc
    exact ⟨_, evalLongconst le (Wrd.not n), .lessdef_refl _⟩
  case case2 t =>
    obtain ⟨v, ht, hop⟩ := evalOp1Inv hexpr
    exact ⟨v, ht, notlInvolutive hop hsrc⟩
  case case3 e =>
    refine ⟨y, ?_, .lessdef_refl _⟩
    exact .eval_Eop le .Onotl _ [x] y
      (.eval_Econs le expr .Enil x [] hexpr (.eval_Enil le)) (by
        change some (Values.Val.notl x) = some y
        exact hsrc)

private theorem evalNegl : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) negl .Onegl := by
  intro le expr x y hexpr hsrc
  fun_cases negl expr
  case case1 n hc =>
    have hx := isLongconstSound (n := n) hc hexpr
    subst x
    cases hsrc
    exact ⟨_, evalLongconst le (Wrd.neg n), .lessdef_refl _⟩
  case case2 h =>
    refine ⟨y, ?_, .lessdef_refl _⟩
    exact evalOp1 le .Onegl expr x y hexpr (by
      change some (Values.Val.negl x) = some y
      exact hsrc)

private theorem evalMullhu (n : I64) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (mullhu arg n) result ∧
      Values.Val.lessdef (Values.Val.mullhu value (.Vlong n)) result := by
  refine ⟨Values.Val.mullhu value (.Vlong n), ?_, .lessdef_refl _⟩
  exact evalOp2 le .Omullhu arg (longconst n) value (.Vlong n) _ harg
    (evalLongconst le n) rfl

private theorem evalMullhs (n : I64) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (mullhs arg n) result ∧
      Values.Val.lessdef (Values.Val.mullhs value (.Vlong n)) result := by
  refine ⟨Values.Val.mullhs value (.Vlong n), ?_, .lessdef_refl _⟩
  exact evalOp2 le .Omullhs arg (longconst n) value (.Vlong n) _ harg
    (evalLongconst le n) rfl

private theorem evalShrxlimm (n : I32) {le : letenv} {arg : expr} {value result : Values.val}
    (harg : eval_expr S ge sp env m le arg value)
    (hsem : Values.Val.shrxl value (.Vint n) = some result) :
    ∃ target, eval_expr S ge sp env m le (shrxlimm arg n) target ∧
      Values.Val.lessdef result target := by
  by_cases hn : n = 0
  · subst n
    cases value <;> simp [Values.Val.shrxl] at hsem
    case Vlong x =>
      rcases hsem with ⟨_, rfl⟩
      have hr : Wrd.shrx x (0 : I64) = x := by
        simp [Wrd.shrx, Wrd.shl, Wrd.divs, zquot, Wrd.one, Wrd.repr, Wrd.signed]
      change ∃ target, eval_expr S ge sp env m le (shrxlimm arg 0) target ∧
        Values.Val.lessdef (.Vlong (Wrd.shrx x 0)) target
      rw [hr]
      exact ⟨.Vlong x, by simpa [shrxlimm] using harg, .lessdef_refl _⟩
  · have hn0 : ¬(n == (0 : I32)) = true := by
      simpa only [beq_iff_eq] using hn
    refine ⟨result, ?_, .lessdef_refl _⟩
    rw [shrxlimm, if_neg hn0]
    exact evalOp1 le (.Oshrxlimm n) arg value result harg hsem

set_option maxHeartbeats 1000000 in
private theorem evalShrluimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (shrluimm arg n) result ∧
      Values.Val.lessdef (Values.Val.shrlu value (.Vint n)) result := by
  fun_cases shrluimm arg n
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    refine ⟨value, harg, ?_⟩
    cases value <;> try exact .lessdef_undef _
    case Vlong x =>
      have hs := Cminor.evalBinop_shrlu_of_ltu (m := m) (x := x) (y := (0 : I32))
        (by decide)
      have heq := Option.some.inj hs
      rw [heq]
      simp [Wrd.shru, Wrd.repr, Wrd.unsigned]
      exact .lessdef_refl _
  case case2 hzero hlarge =>
    refine ⟨Values.Val.shrlu value (.Vint n), ?_, .lessdef_refl _⟩
    exact evalOp2 le .Oshrlu arg (.Eop (.Ointconst n) .Enil) value (.Vint n) _
      harg (evalIntconst le n) rfl
  case case3 constant =>
    have hv := evalLongconstInv harg
    subst value
    have hn : Wrd.ltu n (Wrd.repr 32 64) = true := by
      cases hb : Wrd.ltu n (Wrd.repr 32 64) <;> simp_all
    have hs := Cminor.evalBinop_shrlu_of_ltu (m := m) (x := constant) (y := n) hn
    have heq := Option.some.inj hs
    refine ⟨.Vlong (Wrd.shru constant (Wrd.repr 64 (Wrd.unsigned n))), ?_, ?_⟩
    · exact evalLongconst le _
    · rw [heq]
      exact .lessdef_refl _
  case case4 amount term hsum =>
    obtain ⟨v, hterm, hop⟩ := evalOp1Inv harg
    have hv : value = Values.Val.shrlu v (.Vint amount) := (Option.some.inj hop).symm
    subst value
    have hn : Wrd.ltu n (Wrd.repr 32 64) = true := by
      cases hb : Wrd.ltu n (Wrd.repr 32 64) <;> simp_all
    refine ⟨Values.Val.shrlu v (.Vint (n + amount)),
      evalOp1 le (.Oshrluimm (n + amount)) term v _ hterm rfl, ?_⟩
    cases v <;> try exact .lessdef_undef _
    case Vlong x =>
      cases hm : Wrd.ltu amount (Wrd.repr 32 64)
      · change Values.Val.lessdef
          (Values.Val.shrlu (Values.Val.shrlu (.Vlong x) (.Vint amount)) (.Vint n)) _
        have hi : Values.Val.shrlu (.Vlong x) (.Vint amount) = .Vundef := by
          rw [shrlu_eq_amount]
          change (match shiftAmount64 amount with
            | some k => Values.val.Vlong (Wrd.shru x k)
            | none => Values.val.Vundef) = Values.val.Vundef
          rw [show shiftAmount64 amount = none by
            simp only [shiftAmount64, hm, Bool.false_eq_true, if_false]]
        rw [hi]
        exact .lessdef_undef _
      · have haNat := shiftNatLt hm
        have hnNat := shiftNatLt hn
        have hsNat := shiftNatLt hsum
        let a64 : I64 := Wrd.repr 64 (Wrd.unsigned amount)
        let n64 : I64 := Wrd.repr 64 (Wrd.unsigned n)
        let s64 : I64 := Wrd.repr 64 (Wrd.unsigned (n + amount))
        have ha64 : a64.toNat = amount.toNat := by
          simp [a64, Wrd.repr, Wrd.unsigned]; omega
        have hn64 : n64.toNat = n.toNat := by
          simp [n64, Wrd.repr, Wrd.unsigned]; omega
        have hs64 : s64.toNat = (n + amount).toNat := by
          simp [s64, Wrd.repr, Wrd.unsigned]; omega
        have hsumNat : (n + amount).toNat = amount.toNat + n.toNat := by
          simp only [BitVec.toNat_add]
          rw [Nat.mod_eq_of_lt (by omega)]
          exact Nat.add_comm _ _
        have hword := Wrd.shruCompose64Raw x a64 n64 s64
          (by simpa [ha64]) (by simpa [hn64]) (by simpa [hs64]) (by omega)
        have hi := Option.some.inj
          (Cminor.evalBinop_shrlu_of_ltu (m := m) (x := x) (y := amount) hm)
        have ho := Option.some.inj
          (Cminor.evalBinop_shrlu_of_ltu (m := m)
            (x := Wrd.shru x a64) (y := n) hn)
        have ht := Option.some.inj
          (Cminor.evalBinop_shrlu_of_ltu (m := m) (x := x) (y := n + amount) hsum)
        change Values.Val.lessdef
          (Values.Val.shrlu (Values.Val.shrlu (.Vlong x) (.Vint amount)) (.Vint n))
          (Values.Val.shrlu (.Vlong x) (.Vint (n + amount)))
        rw [hi, ho, ht, hword]
        exact .lessdef_refl _
  case case5 amount term hsum =>
    refine ⟨Values.Val.shrlu value (.Vint n),
      evalOp1 le (.Oshrluimm n) _ value _ harg rfl, .lessdef_refl _⟩
  case case6 =>
    refine ⟨Values.Val.shrlu value (.Vint n),
      evalOp1 le (.Oshrluimm n) arg value _ harg rfl, .lessdef_refl _⟩

set_option maxHeartbeats 1000000 in
private theorem evalShrlimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (shrlimm arg n) result ∧
      Values.Val.lessdef (Values.Val.shrl value (.Vint n)) result := by
  fun_cases shrlimm arg n
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    refine ⟨value, harg, ?_⟩
    cases value <;> try exact .lessdef_undef _
    case Vlong x =>
      have hs := Cminor.evalBinop_shrl_of_ltu (m := m) (x := x) (y := (0 : I32))
        (by decide)
      have heq := Option.some.inj hs
      rw [heq]
      simp [Wrd.shr, Wrd.repr, Wrd.unsigned]
      exact .lessdef_refl _
  case case2 hzero hlarge =>
    refine ⟨Values.Val.shrl value (.Vint n), ?_, .lessdef_refl _⟩
    exact evalOp2 le .Oshrl arg (.Eop (.Ointconst n) .Enil) value (.Vint n) _
      harg (evalIntconst le n) rfl
  case case3 constant =>
    have hv := evalLongconstInv harg
    subst value
    have hn : Wrd.ltu n (Wrd.repr 32 64) = true := by
      cases hb : Wrd.ltu n (Wrd.repr 32 64) <;> simp_all
    have hs := Cminor.evalBinop_shrl_of_ltu (m := m) (x := constant) (y := n) hn
    have heq := Option.some.inj hs
    refine ⟨.Vlong (Wrd.shr constant (Wrd.repr 64 (Wrd.unsigned n))), ?_, ?_⟩
    · exact evalLongconst le _
    · rw [heq]
      exact .lessdef_refl _
  case case4 amount term hsum =>
    obtain ⟨v, hterm, hop⟩ := evalOp1Inv harg
    have hv : value = Values.Val.shrl v (.Vint amount) := (Option.some.inj hop).symm
    subst value
    have hn : Wrd.ltu n (Wrd.repr 32 64) = true := by
      cases hb : Wrd.ltu n (Wrd.repr 32 64) <;> simp_all
    refine ⟨Values.Val.shrl v (.Vint (n + amount)),
      evalOp1 le (.Oshrlimm (n + amount)) term v _ hterm rfl, ?_⟩
    cases v <;> try exact .lessdef_undef _
    case Vlong x =>
      cases hm : Wrd.ltu amount (Wrd.repr 32 64)
      · change Values.Val.lessdef
          (Values.Val.shrl (Values.Val.shrl (.Vlong x) (.Vint amount)) (.Vint n)) _
        have hi : Values.Val.shrl (.Vlong x) (.Vint amount) = .Vundef := by
          rw [shrl_eq_amount]
          change (match shiftAmount64 amount with
            | some k => Values.val.Vlong (Wrd.shr x k)
            | none => Values.val.Vundef) = Values.val.Vundef
          rw [show shiftAmount64 amount = none by
            simp only [shiftAmount64, hm, Bool.false_eq_true, if_false]]
        rw [hi]
        exact .lessdef_undef _
      · have haNat := shiftNatLt hm
        have hnNat := shiftNatLt hn
        have hsNat := shiftNatLt hsum
        let a64 : I64 := Wrd.repr 64 (Wrd.unsigned amount)
        let n64 : I64 := Wrd.repr 64 (Wrd.unsigned n)
        let s64 : I64 := Wrd.repr 64 (Wrd.unsigned (n + amount))
        have ha64 : a64.toNat = amount.toNat := by
          simp [a64, Wrd.repr, Wrd.unsigned]; omega
        have hn64 : n64.toNat = n.toNat := by
          simp [n64, Wrd.repr, Wrd.unsigned]; omega
        have hs64 : s64.toNat = (n + amount).toNat := by
          simp [s64, Wrd.repr, Wrd.unsigned]; omega
        have hsumNat : (n + amount).toNat = amount.toNat + n.toNat := by
          simp only [BitVec.toNat_add]
          rw [Nat.mod_eq_of_lt (by omega)]
          exact Nat.add_comm _ _
        have hword := Wrd.shrCompose64Raw x a64 n64 s64
          (by simpa [ha64]) (by simpa [hn64]) (by simpa [hs64]) (by omega)
        have hi := Option.some.inj
          (Cminor.evalBinop_shrl_of_ltu (m := m) (x := x) (y := amount) hm)
        have ho := Option.some.inj
          (Cminor.evalBinop_shrl_of_ltu (m := m)
            (x := Wrd.shr x a64) (y := n) hn)
        have ht := Option.some.inj
          (Cminor.evalBinop_shrl_of_ltu (m := m) (x := x) (y := n + amount) hsum)
        change Values.Val.lessdef
          (Values.Val.shrl (Values.Val.shrl (.Vlong x) (.Vint amount)) (.Vint n))
          (Values.Val.shrl (.Vlong x) (.Vint (n + amount)))
        rw [hi, ho, ht, hword]
        exact .lessdef_refl _
  case case5 amount term hsum =>
    refine ⟨Values.Val.shrl value (.Vint n),
      evalOp1 le (.Oshrlimm n) _ value _ harg rfl, .lessdef_refl _⟩
  case case6 =>
    refine ⟨Values.Val.shrl value (.Vint n),
      evalOp1 le (.Oshrlimm n) arg value _ harg rfl, .lessdef_refl _⟩

private theorem evalDirectBinary (source : Cminor.binary_operation) (target : Op.operation)
    (semCorrect : ∀ {x y z}, Cminor.eval_binop source x y m = some z →
      Op.eval_operation ge sp target [x, y] m = some z)
    {le : letenv} {a b : expr} {x y z : Values.val}
    (ha : eval_expr S ge sp env m le a x) (hb : eval_expr S ge sp env m le b y)
    (hop : Cminor.eval_binop source x y m = some z) :
    ∃ v, eval_expr S ge sp env m le (.Eop target (two a b)) v ∧ Values.Val.lessdef z v := by
  refine ⟨z, evalOp2 le target a b x y z ha hb (semCorrect hop), .lessdef_refl z⟩

private theorem evalShrlu : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) shrlu .Oshrlu := by
  intro le a x b y z ha hb hsrc
  cases hc : SplitLong.is_intconst b with
  | some n =>
      have hy := isIntconstSoundLocal hc hb
      subst y
      simp only [Cminor.eval_binop, Option.some.injEq] at hsrc
      subst z
      rw [show shrlu a b = shrluimm a n by simp [shrlu, hc]]
      exact evalShrluimm n ha
  | none =>
      rw [show shrlu a b = .Eop .Oshrlu (two a b) by simp [shrlu, hc]]
      exact evalDirectBinary .Oshrlu .Oshrlu (fun h => h) ha hb hsrc

private theorem evalShrl : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) shrl .Oshrl := by
  intro le a x b y z ha hb hsrc
  cases hc : SplitLong.is_intconst b with
  | some n =>
      have hy := isIntconstSoundLocal hc hb
      subst y
      simp only [Cminor.eval_binop, Option.some.injEq] at hsrc
      subst z
      rw [show shrl a b = shrlimm a n by simp [shrl, hc]]
      exact evalShrlimm n ha
  | none =>
      rw [show shrl a b = .Eop .Oshrl (two a b) by simp [shrl, hc]]
      exact evalDirectBinary .Oshrl .Oshrl (fun h => h) ha hb hsrc

private theorem evalDivlsBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) divlsBase .Odivl := by
  intro le a x b y z ha hb hop
  exact evalDirectBinary .Odivl .Odivl (fun h => h) ha hb hop

private theorem evalModlsBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) modlsBase .Omodl := by
  intro le a x b y z ha hb hop
  exact evalDirectBinary .Omodl .Omodl (fun h => h) ha hb hop

private theorem evalDivluBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) divluBase .Odivlu := by
  intro le a x b y z ha hb hop
  exact evalDirectBinary .Odivlu .Odivlu (fun h => h) ha hb hop

private theorem evalModluBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) modluBase .Omodlu := by
  intro le a x b y z ha hb hop
  exact evalDirectBinary .Omodlu .Omodlu (fun h => h) ha hb hop

private theorem wrdEqComm {w : Nat} (x y : Wrd w) : (x == y) = (y == x) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)

private theorem wrdCmpSwap {w : Nat} (c : Comparison) (x y : Wrd w) :
    Wrd.cmp (Integers.swap_comparison c) x y = Wrd.cmp c y x := by
  cases c with
  | Ceq => exact wrdEqComm x y
  | Cne => exact congrArg (fun b : Bool => !b) (wrdEqComm x y)
  | Clt | Cle | Cgt | Cge => rfl

private theorem wrdCmpuSwap {w : Nat} (c : Comparison) (x y : Wrd w) :
    Wrd.cmpu (Integers.swap_comparison c) x y = Wrd.cmpu c y x := by
  cases c with
  | Ceq => exact wrdEqComm x y
  | Cne => exact congrArg (fun b : Bool => !b) (wrdEqComm x y)
  | Clt | Cle | Cgt | Cge => rfl

private theorem cmpDifferentBlocksSwap (c : Comparison) :
    Values.Val.cmp_different_blocks (Integers.swap_comparison c) = Values.Val.cmp_different_blocks c := by
  cases c <;> rfl

private theorem cmpluBoolSwap (valid : Values.block → Int → Bool)
    (c : Comparison) (x y : Values.val) :
    Values.Val.cmplu_bool valid (Integers.swap_comparison c) x y = Values.Val.cmplu_bool valid c y x := by
  cases x <;> cases y <;>
    simp [Values.Val.cmplu_bool, cmpDifferentBlocksSwap, wrdCmpuSwap, Archi.ptr64]
  case Vptr.Vptr b₁ ofs₁ b₂ ofs₂ =>
    by_cases heq : b₁ = b₂
    · subst b₂
      simp only [Values.Val.cmplu_bool, Archi.ptr64, Bool.not_true, Bool.false_eq_true,
        if_false, beq_self_eq_true, if_true]
      by_cases h₁ : valid b₁ ofs₁.unsigned = true ∨
          valid b₁ (ofs₁.unsigned - 1) = true
      · by_cases h₂ : valid b₁ ofs₂.unsigned = true ∨
            valid b₁ (ofs₂.unsigned - 1) = true
        · simp [h₁, h₂, wrdCmpuSwap]
          exact wrdCmpuSwap c ofs₁ ofs₂
        · simp [h₁, h₂]
      · simp [h₁]
    · have hne : b₂ ≠ b₁ := Ne.symm heq
      simp [Values.Val.cmplu_bool, heq, hne, cmpDifferentBlocksSwap, and_comm]

set_option maxHeartbeats 1000000 in
private theorem evalCmpl (c : Comparison) :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (cmpl c) (.Ocmpl c) := by
  intro le a x b y z ha hb hsrc
  cases x <;> cases y <;> simp [Cminor.eval_binop, Values.Val.cmpl, Values.Val.cmpl_bool] at hsrc
  case Vlong.Vlong xv yv =>
    cases hsrc
    cases haC : isLongconst a with
    | some n₁ =>
      have hx := isLongconstSound haC ha
      cases hx
      cases hbC : isLongconst b with
      | some n₂ =>
        have hy := isLongconstSound hbC hb
        cases hy
        rw [show cmpl c a b =
          .Eop (.Ointconst (if Wrd.cmp c xv yv then 1 else 0)) .Enil by
            simp [cmpl, haC, hbC, nil]]
        cases h : Wrd.cmp c xv yv <;>
          exact ⟨_, evalIntconst le _, by
            rw [show Int64.cmp c xv yv = Wrd.cmp c xv yv from rfl, h]; exact .lessdef_refl _⟩
      | none =>
        rw [show cmpl c a b = .Eop (.Ocmp (.Ccomplimm (Integers.swap_comparison c) xv)) (one b) by
          simp [cmpl, haC, hbC]]
        refine ⟨Values.Val.of_bool (Wrd.cmp c xv yv),
          evalOp1 le _ b (.Vlong yv) _ hb ?_, .lessdef_refl _⟩
        rw [eval_operation_Ocmp_some (b := Wrd.cmp (Integers.swap_comparison c) yv xv) rfl, wrdCmpSwap]
    | none =>
      cases hbC : isLongconst b with
      | some n₂ =>
        have hy := isLongconstSound hbC hb
        cases hy
        rw [show cmpl c a b = .Eop (.Ocmp (.Ccomplimm c yv)) (one a) by
          simp [cmpl, haC, hbC]]
        refine ⟨Values.Val.of_bool (Wrd.cmp c xv yv),
          evalOp1 le _ a (.Vlong xv) _ ha (eval_operation_Ocmp_some rfl), .lessdef_refl _⟩
      | none =>
        rw [show cmpl c a b = .Eop (.Ocmp (.Ccompl c)) (two a b) by
          simp [cmpl, haC, hbC]]
        refine ⟨Values.Val.of_bool (Wrd.cmp c xv yv),
          evalOp2 le _ a b (.Vlong xv) (.Vlong yv) _ ha hb (eval_operation_Ocmp_some rfl), .lessdef_refl _⟩

set_option maxHeartbeats 1000000 in
private theorem evalCmplu (c : Comparison) :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (cmplu c) (.Ocmplu c) := by
  intro le a x b y z ha hb hsrc
  simp only [Cminor.eval_binop, Values.Val.cmplu] at hsrc
  cases hc : Values.Val.cmplu_bool (Mem.valid_pointer m) c x y with
  | none => simp [hc] at hsrc
  | some q =>
    simp [hc] at hsrc
    subst z
    cases haC : isLongconst a with
    | some n₁ =>
      have hx := isLongconstSound haC ha
      subst x
      cases hbC : isLongconst b with
      | some n₂ =>
        have hy := isLongconstSound hbC hb
        subst y
        have hq : q = Wrd.cmpu c n₁ n₂ := by
          exact (by simpa [Values.Val.cmplu_bool, Archi.ptr64] using (Option.some.inj hc).symm)
        subst q
        rw [show cmplu c a b =
          .Eop (.Ointconst (if Wrd.cmpu c n₁ n₂ then 1 else 0)) .Enil by
            simp [cmplu, haC, hbC, nil]]
        cases h : Wrd.cmpu c n₁ n₂ <;>
          exact ⟨_, evalIntconst le _, .lessdef_refl _⟩
      | none =>
        rw [show cmplu c a b = .Eop (.Ocmp (.Ccompluimm (Integers.swap_comparison c) n₁)) (one b) by
          simp [cmplu, haC, hbC]]
        refine ⟨Values.Val.of_bool q, evalOp1 le _ b y _ hb ?_, .lessdef_refl _⟩
        change some (Values.Val.of_optbool
          (Values.Val.cmplu_bool (Mem.valid_pointer m) (Integers.swap_comparison c) y (.Vlong n₁))) = _
        rw [cmpluBoolSwap, hc, of_optbool_some]
    | none =>
      cases hbC : isLongconst b with
      | some n₂ =>
        have hy := isLongconstSound hbC hb
        subst y
        rw [show cmplu c a b = .Eop (.Ocmp (.Ccompluimm c n₂)) (one a) by
          simp [cmplu, haC, hbC]]
        refine ⟨Values.Val.of_bool q, evalOp1 le _ a x _ ha ?_, .lessdef_refl _⟩
        change some (Values.Val.of_optbool
          (Values.Val.cmplu_bool (Mem.valid_pointer m) c x (.Vlong n₂))) = _
        rw [hc, of_optbool_some]
      | none =>
        rw [show cmplu c a b = .Eop (.Ocmp (.Ccomplu c)) (two a b) by
          simp [cmplu, haC, hbC]]
        refine ⟨Values.Val.of_bool q, evalOp2 le _ a b x y _ ha hb ?_, .lessdef_refl _⟩
        change some (Values.Val.of_optbool
          (Values.Val.cmplu_bool (Mem.valid_pointer m) c x y)) = _
        rw [hc, of_optbool_some]

private theorem evalLongoffloat : PartialUnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) longoffloat .Olongoffloat := by
  intro le a x y ha hop
  apply evalDirectUnary .Olongoffloat .Olongoffloat _ ha hop
  intro x y h
  cases x <;> simp only [Cminor.eval_unop] at h <;> try { cases h }
  simpa [Op.eval_operation, Values.Val.longoffloat, option_map_eq_map] using h

private theorem evalFloatoflong : PartialUnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) floatoflong .Ofloatoflong := by
  intro le a x y ha hop
  apply evalDirectUnary .Ofloatoflong .Ofloatoflong _ ha hop
  intro x y h
  cases x <;> simp only [Cminor.eval_unop] at h <;> try { cases h }
  cases h
  rfl

private theorem evalLongofsingle : PartialUnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) longofsingle .Olongofsingle := by
  intro le a x y ha hop
  apply evalDirectUnary .Olongofsingle .Olongofsingle _ ha hop
  intro x y h
  cases x <;> simp only [Cminor.eval_unop] at h <;> try { cases h }
  simpa [Op.eval_operation, Values.Val.longofsingle, option_map_eq_map] using h

private theorem evalSingleoflong : PartialUnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) singleoflong .Osingleoflong := by
  intro le a x y ha hop
  apply evalDirectUnary .Osingleoflong .Osingleoflong _ ha hop
  intro x y h
  cases x <;> simp only [Cminor.eval_unop] at h <;> try { cases h }
  cases h
  rfl

end CompCert.SelectLongproof.Old

/-!
# Correctness of the x86-64 bitwise smart constructors

This file proves the `andl`, `orl`, and `xorl` part of
`x86/SelectLongproof.v`.
-/

namespace CompCert.SelectLongproof.Old


open CompCert.CminorSel
open CompCert.SelectOp

variable {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env} {m : Mem.mem}

private theorem evalOp1Bitwise (le : letenv) (op : Op.operation) (arg : expr)
    (argValue value : Values.val) (harg : eval_expr S ge sp env m le arg argValue)
    (hop : Op.eval_operation ge sp op [argValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (one arg)) value :=
  .eval_Eop le op _ [argValue] value
    (.eval_Econs le arg .Enil argValue [] harg (.eval_Enil le)) hop

private theorem evalOp2Bitwise (le : letenv) (op : Op.operation) (left right : expr)
    (leftValue rightValue value : Values.val)
    (hleft : eval_expr S ge sp env m le left leftValue)
    (hright : eval_expr S ge sp env m le right rightValue)
    (hop : Op.eval_operation ge sp op [leftValue, rightValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (two left right)) value :=
  .eval_Eop le op _ [leftValue, rightValue] value
    (.eval_Econs le left _ leftValue [rightValue] hleft
      (.eval_Econs le right .Enil rightValue [] hright (.eval_Enil le))) hop

private theorem evalLongconstInvBitwise {le : letenv} {n : I64} {value : Values.val}
    (h : eval_expr S ge sp env m le (.Eop (.Olongconst n) .Enil) value) :
    value = .Vlong n := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs
      exact (Option.some.inj hop).symm

private theorem evalOp1InvBitwise {le : letenv} {op : Op.operation} {arg : expr}
    {value : Values.val} (h : eval_expr S ge sp env m le (.Eop op (one arg)) value) :
    ∃ argValue, eval_expr S ge sp env m le arg argValue ∧
      Op.eval_operation ge sp op [argValue] m = some value := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs with
      | eval_Econs _ _ _ argValue values harg htail =>
          cases htail
          exact ⟨argValue, harg, hop⟩

private theorem sourceLongBin {op : Cminor.binary_operation}
    {g : Values.val → Values.val → Values.val}
    {left right result : Values.val}
    (hop : Cminor.eval_binop op left right m = some result)
    (hop' : Cminor.eval_binop op left right m = some (g left right)) :
    result = g left right := by
  exact Option.some.inj (hop.symm.trans hop')

private theorem andZeroLessdef (value : Values.val) :
    Values.Val.lessdef (Values.Val.andl value (.Vlong 0)) (.Vlong 0) := by
  cases value <;> try exact .lessdef_undef _
  case Vlong x =>
    change Values.Val.lessdef (.Vlong (Wrd.and x 0)) (.Vlong 0)
    rw [show Wrd.and x 0 = 0 by exact BitVec.and_zero]
    exact .lessdef_refl _

private theorem andMoneLessdef (value : Values.val) :
    Values.Val.lessdef (Values.Val.andl value (.Vlong Wrd.mone)) value := by
  cases value <;> try exact .lessdef_undef _
  case Vlong x =>
    change Values.Val.lessdef (.Vlong (Wrd.and x Wrd.mone)) (.Vlong x)
    rw [show Wrd.and x Wrd.mone = x by exact BitVec.and_allOnes]
    exact .lessdef_refl _

private theorem evalAndlimm (n : I64) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (andlimm n arg) result ∧
      Values.Val.lessdef (Values.Val.andl value (.Vlong n)) result := by
  fun_cases andlimm n arg
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    exact ⟨.Vlong 0, evalLongconst le 0, andZeroLessdef value⟩
  case case2 _ hmone =>
    have hn : n = Wrd.mone := beq_iff_eq.mp hmone
    subst n
    exact ⟨value, harg, andMoneLessdef value⟩
  case case3 constant =>
    have hv := evalLongconstInvBitwise harg
    subst value
    refine ⟨.Vlong (Wrd.and n constant), evalLongconst le _, ?_⟩
    change Values.Val.lessdef (.Vlong (Wrd.and constant n)) (.Vlong (Wrd.and n constant))
    rw [show Wrd.and constant n = Wrd.and n constant by exact BitVec.and_comm _ _]
    exact .lessdef_refl _
  case case4 immediate term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1InvBitwise harg
    have hv : value = Values.Val.andl termValue (.Vlong immediate) :=
      (Option.some.inj hop).symm
    subst value
    have hassoc : Values.Val.andl
        (Values.Val.andl termValue (.Vlong immediate)) (.Vlong n) =
        Values.Val.andl termValue (.Vlong (Wrd.and n immediate)) := by
      cases termValue <;> simp [Values.Val.andl, Wrd.and]
      ac_rfl
    rw [hassoc]
    exact ⟨_, evalOp1Bitwise le (.Oandlimm (Wrd.and n immediate)) term termValue _
      hterm rfl, .lessdef_refl _⟩
  case case5 =>
    exact ⟨_, evalOp1Bitwise le (.Oandlimm n) arg value _ harg rfl, .lessdef_refl _⟩

private theorem andComm (left right : Values.val) :
    Values.Val.andl left right = Values.Val.andl right left := by
  cases left <;> cases right <;> simp [Values.Val.andl, Wrd.and, BitVec.and_comm]

private theorem evalAndl : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) andl .Oandl := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.andl leftValue rightValue :=
    sourceLongBin hsource rfl
  subst result
  fun_cases andl left right
  · have hv := evalLongconstInvBitwise hleft
    subst leftValue
    rw [andComm]
    exact evalAndlimm _ hright
  · have hv := evalLongconstInvBitwise hright
    subst rightValue
    exact evalAndlimm _ hleft
  · exact ⟨_, evalOp2Bitwise le .Oandl left right leftValue rightValue _
      hleft hright rfl, .lessdef_refl _⟩

private theorem orZeroLessdef (value : Values.val) :
    Values.Val.lessdef (Values.Val.orl value (.Vlong 0)) value := by
  cases value <;> try exact .lessdef_undef _
  case Vlong x =>
    change Values.Val.lessdef (.Vlong (Wrd.or x 0)) (.Vlong x)
    rw [show Wrd.or x 0 = x by exact BitVec.or_zero]
    exact .lessdef_refl _

private theorem orMoneLessdef (value : Values.val) :
    Values.Val.lessdef (Values.Val.orl value (.Vlong Wrd.mone))
      (.Vlong Wrd.mone) := by
  cases value <;> try exact .lessdef_undef _
  case Vlong x =>
    change Values.Val.lessdef (.Vlong (Wrd.or x Wrd.mone)) (.Vlong Wrd.mone)
    rw [show Wrd.or x Wrd.mone = Wrd.mone by exact BitVec.or_allOnes]
    exact .lessdef_refl _

private theorem evalOrlimm (n : I64) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (orlimm n arg) result ∧
      Values.Val.lessdef (Values.Val.orl value (.Vlong n)) result := by
  fun_cases orlimm n arg
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    exact ⟨value, harg, orZeroLessdef value⟩
  case case2 _ hmone =>
    have hn : n = Wrd.mone := beq_iff_eq.mp hmone
    subst n
    exact ⟨.Vlong Wrd.mone, evalLongconst le Wrd.mone, orMoneLessdef value⟩
  case case3 constant =>
    have hv := evalLongconstInvBitwise harg
    subst value
    refine ⟨.Vlong (Wrd.or n constant), evalLongconst le _, ?_⟩
    change Values.Val.lessdef (.Vlong (Wrd.or constant n)) (.Vlong (Wrd.or n constant))
    rw [show Wrd.or constant n = Wrd.or n constant by exact BitVec.or_comm _ _]
    exact .lessdef_refl _
  case case4 immediate term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1InvBitwise harg
    have hv : value = Values.Val.orl termValue (.Vlong immediate) :=
      (Option.some.inj hop).symm
    subst value
    have hassoc : Values.Val.orl
        (Values.Val.orl termValue (.Vlong immediate)) (.Vlong n) =
        Values.Val.orl termValue (.Vlong (Wrd.or n immediate)) := by
      cases termValue <;> simp [Values.Val.orl, Wrd.or]
      ac_rfl
    rw [hassoc]
    exact ⟨_, evalOp1Bitwise le (.Oorlimm (Wrd.or n immediate)) term termValue _
      hterm rfl, .lessdef_refl _⟩
  case case5 =>
    exact ⟨_, evalOp1Bitwise le (.Oorlimm n) arg value _ harg rfl, .lessdef_refl _⟩

private theorem orComm (left right : Values.val) :
    Values.Val.orl left right = Values.Val.orl right left := by
  cases left <;> cases right <;> simp [Values.Val.orl, Wrd.or, BitVec.or_comm]

private theorem sameExprPureCorrect {le : letenv} {left right : expr} {x y : Values.val}
    (hsame : same_expr_pure left right = true)
    (hleft : eval_expr S ge sp env m le left x)
    (hright : eval_expr S ge sp env m le right y) : left = right ∧ x = y := by
  cases left <;> cases right <;> simp [same_expr_pure] at hsame
  rename_i left right
  subst right
  cases hleft
  cases hright
  simp_all

private theorem orRotate64 (left right : I32) (x : I64)
    (hleft : Wrd.ltu left (Wrd.repr 32 64) = true)
    (hright : Wrd.ltu right (Wrd.repr 32 64) = true)
    (hsum : left + right = Wrd.repr 32 64) :
    Wrd.or (Wrd.shl x (Wrd.repr 64 (Wrd.unsigned left)))
        (Wrd.shru x (Wrd.repr 64 (Wrd.unsigned right))) =
      Wrd.ror x (Wrd.repr 64 (Wrd.unsigned right)) := by
  have hi : (Wrd.repr 32 64).toNat = 64 := by decide
  have hl : left.toNat < 64 := by
    have hz : (left.toNat : Int) < 64 := by
      simpa [Wrd.ltu, Wrd.unsigned, hi] using hleft
    omega
  have hr : right.toNat < 64 := by
    have hz : (right.toNat : Int) < 64 := by
      simpa [Wrd.ltu, Wrd.unsigned, hi] using hright
    omega
  have hsumNat : left.toNat + right.toNat = 64 := by
    have h := congrArg BitVec.toNat hsum
    simp only [BitVec.toNat_add] at h
    rw [hi, Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have hrpos : right.toNat ≠ 0 := by omega
  have hleftRepr : (Wrd.repr 64 (Wrd.unsigned left)).toNat = left.toNat := by
    simp [Wrd.repr, Wrd.unsigned]
    omega
  have hrightRepr : (Wrd.repr 64 (Wrd.unsigned right)).toNat = right.toNat := by
    simp [Wrd.repr, Wrd.unsigned]
    omega
  unfold Wrd.or Wrd.shl Wrd.shru Wrd.ror
  simp only [hleftRepr, hrightRepr]
  rw [if_neg (by omega : ¬ left.toNat ≥ 64),
    if_neg (by omega : ¬ right.toNat ≥ 64),
    if_neg (by decide : ¬ (64 == 0) = true), Nat.mod_eq_of_lt hr,
    if_neg (by simpa [beq_iff_eq] using hrpos)]
  rw [show 64 - right.toNat = left.toNat by omega]
  exact BitVec.or_comm _ _

private theorem evalShiftImmInv {le : letenv} {op : I32 → Op.operation} {n : I32}
    {arg : expr} {value : Values.val}
    (h : eval_expr S ge sp env m le (.Eop (op n) (one arg)) value) :
    ∃ argValue, eval_expr S ge sp env m le arg argValue ∧
      Op.eval_operation ge sp (op n) [argValue] m = some value :=
  evalOp1InvBitwise h

private theorem evalOrlRotate {le : letenv} {leftAmount rightAmount : I32}
    {leftExpr rightExpr : expr} {leftValue rightValue : Values.val}
    (hsum : leftAmount + rightAmount = Wrd.repr 32 64)
    (hsame : same_expr_pure leftExpr rightExpr = true)
    (hleft : eval_expr S ge sp env m le
      (.Eop (.Oshllimm leftAmount) (one leftExpr)) leftValue)
    (hright : eval_expr S ge sp env m le
      (.Eop (.Oshrluimm rightAmount) (one rightExpr)) rightValue) :
    ∃ result, eval_expr S ge sp env m le
        (.Eop (.Ororlimm rightAmount) (one leftExpr)) result ∧
      Values.Val.lessdef (Values.Val.orl leftValue rightValue) result := by
  obtain ⟨leftV, hleftExpr, hx⟩ := evalShiftImmInv hleft
  obtain ⟨rightV, hrightExpr, hy⟩ := evalShiftImmInv hright
  obtain ⟨rfl, hv⟩ := sameExprPureCorrect hsame hleftExpr hrightExpr
  subst rightV
  have hx' : leftValue = Values.Val.shll leftV (.Vint leftAmount) :=
    (Option.some.inj hx).symm
  have hy' : rightValue = Values.Val.shrlu leftV (.Vint rightAmount) :=
    (Option.some.inj hy).symm
  subst leftValue
  subst rightValue
  refine ⟨Values.Val.rorl leftV (.Vint rightAmount),
    evalOp1Bitwise le (.Ororlimm rightAmount) leftExpr leftV _ hleftExpr rfl, ?_⟩
  cases leftV with
  | Vlong x =>
      by_cases hl : Wrd.ltu leftAmount (Wrd.repr 32 64) = true
      · by_cases hr : Wrd.ltu rightAmount (Wrd.repr 32 64) = true
        · have hsl : Values.Val.shll (.Vlong x) (.Vint leftAmount) =
              .Vlong (Wrd.shl x (Wrd.repr 64 (Wrd.unsigned leftAmount))) := by
            rw [shll_eq_amount]
            change (match shiftAmount64 leftAmount with
              | some k => Values.val.Vlong (Wrd.shl x k)
              | none => Values.val.Vundef) = _
            rw [shiftAmount64, if_pos hl]
          have hsr : Values.Val.shrlu (.Vlong x) (.Vint rightAmount) =
              .Vlong (Wrd.shru x (Wrd.repr 64 (Wrd.unsigned rightAmount))) := by
            rw [shrlu_eq_amount]
            change (match shiftAmount64 rightAmount with
              | some k => Values.val.Vlong (Wrd.shru x k)
              | none => Values.val.Vundef) = _
            rw [shiftAmount64, if_pos hr]
          have hror : Values.Val.rorl (.Vlong x) (.Vint rightAmount) =
              .Vlong (Wrd.ror x (Wrd.repr 64 (Wrd.unsigned rightAmount))) := by
            rfl
          rw [hsl, hsr, hror]
          change Values.Val.lessdef (.Vlong (Wrd.or _ _)) (.Vlong _)
          rw [orRotate64 leftAmount rightAmount x hl hr hsum]
          exact .lessdef_refl _
        · have hsr : Values.Val.shrlu (.Vlong x) (.Vint rightAmount) = .Vundef := by
            rw [shrlu_eq_amount]
            change (match shiftAmount64 rightAmount with
              | some k => Values.val.Vlong (Wrd.shru x k)
              | none => Values.val.Vundef) = _
            rw [shiftAmount64, if_neg hr]
          rw [hsr]; cases (Values.Val.shll (Values.Vlong x) (Values.Vint leftAmount)) <;> exact .lessdef_undef _
      · have hsl : Values.Val.shll (.Vlong x) (.Vint leftAmount) = .Vundef := by
          rw [shll_eq_amount]
          change (match shiftAmount64 leftAmount with
            | some k => Values.val.Vlong (Wrd.shl x k)
            | none => Values.val.Vundef) = _
          rw [shiftAmount64, if_neg hl]
        rw [hsl]
        exact .lessdef_undef _
  | Vundef => change Values.Val.lessdef .Vundef .Vundef; exact .lessdef_refl _
  | Vint x => change Values.Val.lessdef .Vundef .Vundef; exact .lessdef_refl _
  | Vfloat x => change Values.Val.lessdef .Vundef .Vundef; exact .lessdef_refl _
  | Vsingle x => change Values.Val.lessdef .Vundef .Vundef; exact .lessdef_refl _
  | Vptr b ofs => change Values.Val.lessdef .Vundef .Vundef; exact .lessdef_refl _

private theorem evalOrl : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) orl .Oorl := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.orl leftValue rightValue :=
    sourceLongBin hsource rfl
  subst result
  fun_cases orl left right
  · have hv := evalLongconstInvBitwise hleft
    subst leftValue
    rw [orComm]
    exact evalOrlimm _ hright
  · have hv := evalLongconstInvBitwise hright
    subst rightValue
    exact evalOrlimm _ hleft
  · rename_i n1 t1 n2 t2 hcond
    have hc : n1 + n2 = Wrd.repr 32 64 ∧ same_expr_pure t1 t2 = true := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using hcond
    exact evalOrlRotate hc.1 hc.2 hleft hright
  · exact ⟨_, evalOp2Bitwise le .Oorl _ _ leftValue rightValue _
      hleft hright rfl, .lessdef_refl _⟩
  · rename_i n2 t2 n1 t1 hcond
    have hc : n1 + n2 = Wrd.repr 32 64 ∧ same_expr_pure t1 t2 = true := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using hcond
    rw [orComm]
    exact evalOrlRotate hc.1 hc.2 hright hleft
  · exact ⟨_, evalOp2Bitwise le .Oorl _ _ leftValue rightValue _
      hleft hright rfl, .lessdef_refl _⟩
  · exact ⟨_, evalOp2Bitwise le .Oorl _ _ leftValue rightValue _
      hleft hright rfl, .lessdef_refl _⟩

private theorem xorZeroLessdef (value : Values.val) :
    Values.Val.lessdef (Values.Val.xorl value (.Vlong 0)) value := by
  cases value <;> try exact .lessdef_undef _
  case Vlong x =>
    change Values.Val.lessdef (.Vlong (Wrd.xor x 0)) (.Vlong x)
    rw [show Wrd.xor x 0 = x by exact BitVec.xor_zero]
    exact .lessdef_refl _

private theorem xorMoneEqNot (value : Values.val) :
    Values.Val.xorl value (.Vlong Wrd.mone) =
      Values.Val.notl value := by
  cases value <;> rfl

private theorem evalXorlimm (n : I64) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (xorlimm n arg) result ∧
      Values.Val.lessdef (Values.Val.xorl value (.Vlong n)) result := by
  fun_cases xorlimm n arg
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    exact ⟨value, harg, xorZeroLessdef value⟩
  case case2 _ hmone =>
    have hn : n = Wrd.mone := beq_iff_eq.mp hmone
    subst n
    have hnot : Cminor.eval_unop .Onotl value =
        some (Values.Val.notl value) := rfl
    obtain ⟨result, heval, hless⟩ := evalNotl harg hnot
    exact ⟨result, heval, by simpa [xorMoneEqNot] using hless⟩
  case case3 constant =>
    have hv := evalLongconstInvBitwise harg
    subst value
    refine ⟨.Vlong (Wrd.xor n constant), evalLongconst le _, ?_⟩
    change Values.Val.lessdef (.Vlong (Wrd.xor constant n)) (.Vlong (Wrd.xor n constant))
    rw [show Wrd.xor constant n = Wrd.xor n constant by exact BitVec.xor_comm _ _]
    exact .lessdef_refl _
  case case4 immediate term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1InvBitwise harg
    have hv : value = Values.Val.xorl termValue (.Vlong immediate) :=
      (Option.some.inj hop).symm
    subst value
    have hassoc : Values.Val.xorl
        (Values.Val.xorl termValue (.Vlong immediate)) (.Vlong n) =
        Values.Val.xorl termValue (.Vlong (Wrd.xor n immediate)) := by
      cases termValue <;> simp [Values.Val.xorl, Wrd.xor]
      ac_rfl
    rw [hassoc]
    exact ⟨_, evalOp1Bitwise le (.Oxorlimm (Wrd.xor n immediate)) term termValue _
      hterm rfl, .lessdef_refl _⟩
  case case5 term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1InvBitwise harg
    have hv : value = Values.Val.notl termValue :=
      (Option.some.inj hop).symm
    subst value
    refine ⟨_, evalOp1Bitwise le (.Oxorlimm (Wrd.not n)) term termValue _ hterm rfl, ?_⟩
    cases termValue <;> try exact .lessdef_refl _
    case Vlong x =>
      change Values.Val.lessdef (.Vlong (Wrd.xor (Wrd.not x) n))
        (.Vlong (Wrd.xor x (Wrd.not n)))
      have heq : Wrd.xor (Wrd.not x) n = Wrd.xor x (Wrd.not n) := by
        unfold Wrd.not Wrd.xor
        ac_rfl
      rw [heq]
      exact .lessdef_refl _
  case case6 =>
    exact ⟨_, evalOp1Bitwise le (.Oxorlimm n) arg value _ harg rfl, .lessdef_refl _⟩

private theorem xorComm (left right : Values.val) :
    Values.Val.xorl left right = Values.Val.xorl right left := by
  cases left <;> cases right <;> simp [Values.Val.xorl, Wrd.xor, BitVec.xor_comm]

private theorem evalXorl : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) xorl .Oxorl := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.xorl leftValue rightValue :=
    sourceLongBin hsource rfl
  subst result
  fun_cases xorl left right
  · have hv := evalLongconstInvBitwise hleft
    subst leftValue
    rw [xorComm]
    exact evalXorlimm _ hright
  · have hv := evalLongconstInvBitwise hright
    subst rightValue
    exact evalXorlimm _ hleft
  · exact ⟨_, evalOp2Bitwise le .Oxorl left right leftValue rightValue _
      hleft hright rfl, .lessdef_refl _⟩

end CompCert.SelectLongproof.Old

/-! Correctness of the x86-64 left-shift smart constructors. -/

namespace CompCert.SelectLongproof.Old


open CompCert.CminorSel
open CompCert.SelectOp

variable {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env} {m : Mem.mem}

private theorem evalOp1LeftShift (le : letenv) (op : Op.operation) (arg : expr)
    (argValue value : Values.val) (harg : eval_expr S ge sp env m le arg argValue)
    (hop : Op.eval_operation ge sp op [argValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (one arg)) value :=
  .eval_Eop le op _ [argValue] value
    (.eval_Econs le arg .Enil argValue [] harg (.eval_Enil le)) hop

private theorem evalOp2LeftShift (le : letenv) (op : Op.operation) (left right : expr)
    (leftValue rightValue value : Values.val)
    (hleft : eval_expr S ge sp env m le left leftValue)
    (hright : eval_expr S ge sp env m le right rightValue)
    (hop : Op.eval_operation ge sp op [leftValue, rightValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (two left right)) value :=
  .eval_Eop le op _ [leftValue, rightValue] value
    (.eval_Econs le left _ leftValue [rightValue] hleft
      (.eval_Econs le right .Enil rightValue [] hright (.eval_Enil le))) hop

private theorem evalIntconstLeftShift (le : letenv) (n : I32) :
    eval_expr S ge sp env m le (.Eop (.Ointconst n) .Enil) (.Vint n) := by
  exact .eval_Eop le (.Ointconst n) .Enil [] (.Vint n) (.eval_Enil le) rfl

private theorem evalLongconstInvLeftShift {le : letenv} {n : I64} {value : Values.val}
    (h : eval_expr S ge sp env m le (longconst n) value) : value = .Vlong n := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs
      exact (Option.some.inj hop).symm

private theorem evalOp1InvLeftShift {le : letenv} {op : Op.operation} {arg : expr}
    {value : Values.val} (h : eval_expr S ge sp env m le (.Eop op (one arg)) value) :
    ∃ argValue, eval_expr S ge sp env m le arg argValue ∧
      Op.eval_operation ge sp op [argValue] m = some value := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs with
      | eval_Econs _ _ _ argValue values harg htail =>
          cases htail
          exact ⟨argValue, harg, hop⟩

private theorem shiftNatLtLeft {n : I32}
    (h : Wrd.ltu n (Wrd.repr 32 64) = true) : n.toNat < 64 := by
  have hi : (n.toNat : Int) < 64 := by
    simpa [Wrd.ltu, Wrd.unsigned, Wrd.repr] using h
  omega

private theorem reprUnsigned64 (x : I64) : Wrd.repr 64 (Wrd.unsigned x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp [Wrd.repr, Wrd.unsigned]

private theorem shlCompose (x : I64) (amount n : I32)
    (ha : Wrd.ltu amount (Wrd.repr 32 64) = true)
    (hn : Wrd.ltu n (Wrd.repr 32 64) = true)
    (hs : Wrd.ltu (n + amount) (Wrd.repr 32 64) = true) :
    Wrd.shl (Wrd.shl x (Wrd.repr 64 (Wrd.unsigned amount)))
        (Wrd.repr 64 (Wrd.unsigned n)) =
      Wrd.shl x (Wrd.repr 64 (Wrd.unsigned (n + amount))) := by
  have haNat := shiftNatLtLeft ha
  have hnNat := shiftNatLtLeft hn
  have hsNat := shiftNatLtLeft hs
  have hra : (Wrd.repr 64 (Wrd.unsigned amount)).toNat = amount.toNat := by
    simp [Wrd.repr, Wrd.unsigned]; omega
  have hrn : (Wrd.repr 64 (Wrd.unsigned n)).toNat = n.toNat := by
    simp [Wrd.repr, Wrd.unsigned]; omega
  have hrs : (Wrd.repr 64 (Wrd.unsigned (n + amount))).toNat =
      (n + amount).toNat := by
    simp [Wrd.repr, Wrd.unsigned]; omega
  have hsum : (n + amount).toNat = amount.toNat + n.toNat := by
    simp only [BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.add_comm _ _
  unfold Wrd.shl
  rw [if_neg (by rw [hrn]; omega), if_neg (by rw [hra]; omega),
    if_neg (by rw [hrs]; omega)]
  rw [hra, hrn, hrs, ← BitVec.shiftLeft_add, hsum]

private theorem mulShiftOne (x : I64) (n : I32)
    (hn : Wrd.ltu n (Wrd.repr 32 64) = true) :
    Wrd.mul x (Wrd.repr 64 (Wrd.unsigned
      (Wrd.shl (1 : I64) (Wrd.repr 64 (Wrd.unsigned n))))) =
      Wrd.shl x (Wrd.repr 64 (Wrd.unsigned n)) := by
  rw [reprUnsigned64]
  have hk : (Wrd.repr 64 (Wrd.unsigned n)).toNat < 64 := by
    have hnNat := shiftNatLtLeft hn
    simp [Wrd.repr, Wrd.unsigned]
    omega
  unfold Wrd.mul Wrd.shl
  rw [if_neg (by omega), if_neg (by omega)]
  change x * ((1 : I64) <<< (Wrd.repr 64 (Wrd.unsigned n)).toNat) =
    x <<< (Wrd.repr 64 (Wrd.unsigned n)).toNat
  exact BitVec.mul_twoPow_eq_shiftLeft x _

private theorem shiftedAddress (x : I64) (ofs : Int) (n : I32)
    (hn : Wrd.ltu n (Wrd.repr 32 64) = true) :
    Values.Val.shll (Values.Val.addl (.Vlong x) (.Vlong (Wrd.repr 64 ofs))) (.Vint n) =
      Values.Val.addl
        (Values.Val.mull (.Vlong x)
          (.Vlong (Wrd.repr 64 (Wrd.unsigned
            (Wrd.shl 1 (Wrd.repr 64 (Wrd.unsigned n)))))))
        (.Vlong (Wrd.repr 64 (Wrd.unsigned
          (Wrd.shl (Wrd.repr 64 ofs) (Wrd.repr 64 (Wrd.unsigned n)))))) := by
  have hk : (Wrd.repr 64 (Wrd.unsigned n)).toNat < 64 := by
    have hnNat := shiftNatLtLeft hn
    simp [Wrd.repr, Wrd.unsigned]
    omega
  have hshift : shiftAmount64 n = some (Wrd.repr 64 (Wrd.unsigned n)) := by
    simp [shiftAmount64, hn]
  simp only [Values.Val.addl, Values.Val.mull, Int64.mul, Int64.add]
  rw [mulShiftOne x n hn, reprUnsigned64]
  rw [shll_eq_amount]
  change (match shiftAmount64 n with
    | some k => Values.val.Vlong (Wrd.shl (x + Wrd.repr 64 ofs) k)
    | none => Values.val.Vundef) =
      Values.val.Vlong (Wrd.shl x (Wrd.repr 64 (Wrd.unsigned n)) +
        Wrd.shl (Wrd.repr 64 ofs) (Wrd.repr 64 (Wrd.unsigned n)))
  rw [hshift]
  simp only
  unfold Wrd.shl
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact congrArg Values.val.Vlong BitVec.shiftLeft_add_distrib

private theorem evalLeaIndexedInv {le : letenv} {ofs : Int} {arg : expr} {value : Values.val}
    (h : eval_expr S ge sp env m le (.Eop (.Oleal (.Aindexed ofs)) (one arg)) value) :
    ∃ argValue, eval_expr S ge sp env m le arg argValue ∧
      value = Values.Val.addl argValue (.Vlong (Wrd.repr 64 ofs)) := by
  obtain ⟨argValue, harg, hop⟩ := evalOp1InvLeftShift h
  exact ⟨argValue, harg, (Option.some.inj hop).symm⟩

private theorem evalScaledShift {le : letenv} {arg : expr} {value : Values.val}
    (ofs : Int) (n : I32) (hn : Wrd.ltu n (Wrd.repr 32 64) = true)
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le
        (.Eop (.Oleal (.Ascaled
          (Wrd.unsigned (Wrd.shl 1 (Wrd.repr 64 (Wrd.unsigned n))))
          (Wrd.unsigned (Wrd.shl (Wrd.repr 64 ofs)
            (Wrd.repr 64 (Wrd.unsigned n)))))) (one arg)) result ∧
      Values.Val.lessdef
        (Values.Val.shll (Values.Val.addl value (.Vlong (Wrd.repr 64 ofs))) (.Vint n)) result := by
  cases value with
  | Vlong x =>
      let result := Values.Val.addl
        (Values.Val.mull (.Vlong x)
          (.Vlong (Wrd.repr 64 (Wrd.unsigned
            (Wrd.shl 1 (Wrd.repr 64 (Wrd.unsigned n)))))))
        (.Vlong (Wrd.repr 64 (Wrd.unsigned
          (Wrd.shl (Wrd.repr 64 ofs) (Wrd.repr 64 (Wrd.unsigned n))))))
      refine ⟨result, evalOp1LeftShift le _ arg (.Vlong x) result harg rfl, ?_⟩
      rw [shiftedAddress x ofs n hn]
      exact .lessdef_refl _
  | Vundef => exact ⟨.Vundef, evalOp1LeftShift le _ arg .Vundef .Vundef harg rfl, .lessdef_refl _⟩
  | Vint x => exact ⟨.Vundef, evalOp1LeftShift le _ arg (.Vint x) .Vundef harg rfl, .lessdef_refl _⟩
  | Vfloat x => exact ⟨.Vundef, evalOp1LeftShift le _ arg (.Vfloat x) .Vundef harg rfl, .lessdef_refl _⟩
  | Vsingle x => exact ⟨.Vundef, evalOp1LeftShift le _ arg (.Vsingle x) .Vundef harg rfl, .lessdef_refl _⟩
  | Vptr b ofs' =>
      exact ⟨.Vundef, evalOp1LeftShift le _ arg (.Vptr b ofs') .Vundef harg rfl, .lessdef_undef _⟩

private theorem evalScaledZeroShift {le : letenv} {arg : expr} {value : Values.val}
    (n : I32) (hn : Wrd.ltu n (Wrd.repr 32 64) = true)
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le
        (.Eop (.Oleal (.Ascaled
          (Wrd.unsigned (Wrd.shl 1 (Wrd.repr 64 (Wrd.unsigned n)))) 0))
          (one arg)) result ∧
      Values.Val.lessdef (Values.Val.shll value (.Vint n)) result := by
  cases value with
  | Vlong x =>
      let result := Values.Val.addl
        (Values.Val.mull (.Vlong x)
          (.Vlong (Wrd.repr 64 (Wrd.unsigned
            (Wrd.shl 1 (Wrd.repr 64 (Wrd.unsigned n)))))))
        (.Vlong 0)
      refine ⟨result, evalOp1LeftShift le _ arg (.Vlong x) result harg rfl, ?_⟩
      have hs := Option.some.inj
        (Cminor.evalBinop_shll_of_ltu (m := m) (x := x) (y := n) hn)
      rw [hs]
      change Values.Val.lessdef (.Vlong (Wrd.shl x (Wrd.repr 64 (Wrd.unsigned n))))
        (.Vlong (Wrd.mul x (Wrd.repr 64 (Wrd.unsigned
          (Wrd.shl 1 (Wrd.repr 64 (Wrd.unsigned n))))) + 0))
      rw [show Wrd.mul x (Wrd.repr 64 (Wrd.unsigned
        (Wrd.shl 1 (Wrd.repr 64 (Wrd.unsigned n))))) + 0 =
        Wrd.mul x (Wrd.repr 64 (Wrd.unsigned
          (Wrd.shl 1 (Wrd.repr 64 (Wrd.unsigned n))))) by simp,
        mulShiftOne x n hn]
      exact .lessdef_refl _
  | Vundef => exact ⟨.Vundef, evalOp1LeftShift le _ arg .Vundef .Vundef harg rfl, .lessdef_refl _⟩
  | Vint x => exact ⟨.Vundef, evalOp1LeftShift le _ arg (.Vint x) .Vundef harg rfl, .lessdef_refl _⟩
  | Vfloat x => exact ⟨.Vundef, evalOp1LeftShift le _ arg (.Vfloat x) .Vundef harg rfl, .lessdef_refl _⟩
  | Vsingle x => exact ⟨.Vundef, evalOp1LeftShift le _ arg (.Vsingle x) .Vundef harg rfl, .lessdef_refl _⟩
  | Vptr b ofs =>
      exact ⟨.Vundef, evalOp1LeftShift le _ arg (.Vptr b ofs) .Vundef harg rfl, .lessdef_undef _⟩

set_option maxHeartbeats 1000000 in
private theorem evalShllimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (shllimm arg n) result ∧
      Values.Val.lessdef (Values.Val.shll value (.Vint n)) result := by
  fun_cases shllimm arg n
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    refine ⟨value, harg, ?_⟩
    cases value <;> try exact .lessdef_undef _
    case Vlong x =>
      have hs := Cminor.evalBinop_shll_of_ltu (m := m) (x := x) (y := (0 : I32))
        (by decide)
      rw [Option.some.inj hs]
      simp [Wrd.shl, Wrd.repr, Wrd.unsigned]
      exact .lessdef_refl _
  case case2 hzero hlarge =>
    refine ⟨Values.Val.shll value (.Vint n), ?_, .lessdef_refl _⟩
    exact evalOp2LeftShift le .Oshll arg (.Eop (.Ointconst n) .Enil)
      value (.Vint n) _ harg (evalIntconstLeftShift le n) rfl
  case case3 constant =>
    have hv := evalLongconstInvLeftShift harg
    subst value
    have hn : Wrd.ltu n (Wrd.repr 32 64) = true := by
      cases hb : Wrd.ltu n (Wrd.repr 32 64) <;> simp_all
    refine ⟨.Vlong (Wrd.shl constant (Wrd.repr 64 (Wrd.unsigned n))),
      evalLongconst le _, ?_⟩
    have hs := Cminor.evalBinop_shll_of_ltu (m := m) (x := constant) (y := n) hn
    rw [Option.some.inj hs]
    exact .lessdef_refl _
  case case4 amount term hsum =>
    obtain ⟨v, hterm, hop⟩ := evalOp1InvLeftShift harg
    have hv : value = Values.Val.shll v (.Vint amount) := (Option.some.inj hop).symm
    subst value
    have hn : Wrd.ltu n (Wrd.repr 32 64) = true := by
      cases hb : Wrd.ltu n (Wrd.repr 32 64) <;> simp_all
    refine ⟨Values.Val.shll v (.Vint (n + amount)),
      evalOp1LeftShift le (.Oshllimm (n + amount)) term v _ hterm rfl, ?_⟩
    cases v <;> try exact .lessdef_undef _
    case Vlong x =>
      cases ha : Wrd.ltu amount (Wrd.repr 32 64)
      · change Values.Val.lessdef (Values.Val.shll (Values.Val.shll (.Vlong x) (.Vint amount)) (.Vint n)) _
        have hu : Values.Val.shll (.Vlong x) (.Vint amount) = .Vundef := by
          rw [shll_eq_amount]
          change (match shiftAmount64 amount with
            | some k => Values.val.Vlong (Wrd.shl x k)
            | none => Values.val.Vundef) = Values.val.Vundef
          rw [shiftAmount64, if_neg (by simpa using ha)]
        rw [hu]
        exact .lessdef_undef _
      · have hi := Option.some.inj
          (Cminor.evalBinop_shll_of_ltu (m := m) (x := x) (y := amount) ha)
        have ho := Option.some.inj
          (Cminor.evalBinop_shll_of_ltu (m := m)
            (x := Wrd.shl x (Wrd.repr 64 (Wrd.unsigned amount))) (y := n) hn)
        have ht := Option.some.inj
          (Cminor.evalBinop_shll_of_ltu (m := m) (x := x) (y := n + amount) hsum)
        change Values.Val.lessdef (Values.Val.shll (Values.Val.shll (.Vlong x) (.Vint amount)) (.Vint n))
          (Values.Val.shll (.Vlong x) (.Vint (n + amount)))
        rw [hi, ho, ht, shlCompose x amount n ha hn hsum]
        exact .lessdef_refl _
  case case5 amount term hsum =>
    exact ⟨_, evalOp1LeftShift le (.Oshllimm n) _ value _ harg rfl, .lessdef_refl _⟩
  case case6 ofs term hscale =>
    obtain ⟨v, hterm, hv⟩ := evalLeaIndexedInv harg
    subst value
    have hn : Wrd.ltu n (Wrd.repr 32 64) = true := by
      cases hb : Wrd.ltu n (Wrd.repr 32 64) <;> simp_all
    exact evalScaledShift ofs n hn hterm
  case case7 ofs term hscale =>
    exact ⟨_, evalOp1LeftShift le (.Oshllimm n) _ value _ harg rfl, .lessdef_refl _⟩
  case case8 hscale =>
    have hn : Wrd.ltu n (Wrd.repr 32 64) = true := by
      cases hb : Wrd.ltu n (Wrd.repr 32 64) <;> simp_all
    exact evalScaledZeroShift n hn harg
  case case9 hscale =>
    exact ⟨_, evalOp1LeftShift le (.Oshllimm n) arg value _ harg rfl, .lessdef_refl _⟩

private theorem isIntconstSoundLeftShift {le : letenv} {arg : expr} {value : Values.val} {n : I32}
    (hc : SplitLong.is_intconst arg = some n) (harg : eval_expr S ge sp env m le arg value) :
    value = .Vint n := by
  cases arg with
  | Eop op args =>
      cases op <;> try { simp [SplitLong.is_intconst] at hc }
      case Ointconst k =>
        cases args with
        | Econs => simp [SplitLong.is_intconst] at hc
        | Enil =>
          simp [SplitLong.is_intconst] at hc
          subst k
          cases harg with
          | eval_Eop _ _ _ values _ hargs hop =>
              cases hargs
              exact (Option.some.inj hop).symm
  | _ => simp [SplitLong.is_intconst] at hc

private theorem evalShll : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) shll .Oshll := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.shll leftValue rightValue := by
    exact (Option.some.inj hsource).symm
  subst result
  fun_cases shll left right
  · rename_i n hc
    have hv := isIntconstSoundLeftShift hc hright
    subst rightValue
    exact evalShllimm n hleft
  · exact ⟨_, evalOp2LeftShift le .Oshll left right leftValue rightValue _
      hleft hright rfl, .lessdef_refl _⟩

end CompCert.SelectLongproof.Old

/-! Correctness of the x86-64 long addition, subtraction, and multiplication
smart constructors. -/

namespace CompCert.SelectLongproof.Old


open CompCert.CminorSel
open CompCert.SelectOp

variable {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env} {m : Mem.mem}

private theorem evalOp1Arithmetic (le : letenv) (op : Op.operation) (arg : expr)
    (argValue value : Values.val) (harg : eval_expr S ge sp env m le arg argValue)
    (hop : Op.eval_operation ge sp op [argValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (one arg)) value :=
  .eval_Eop le op _ [argValue] value
    (.eval_Econs le arg .Enil argValue [] harg (.eval_Enil le)) hop

private theorem evalOp2Arithmetic (le : letenv) (op : Op.operation) (left right : expr)
    (leftValue rightValue value : Values.val)
    (hleft : eval_expr S ge sp env m le left leftValue)
    (hright : eval_expr S ge sp env m le right rightValue)
    (hop : Op.eval_operation ge sp op [leftValue, rightValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (two left right)) value :=
  .eval_Eop le op _ [leftValue, rightValue] value
    (.eval_Econs le left _ leftValue [rightValue] hleft
      (.eval_Econs le right .Enil rightValue [] hright (.eval_Enil le))) hop

private theorem evalOp1InvArithmetic {le : letenv} {op : Op.operation} {arg : expr}
    {value : Values.val} (h : eval_expr S ge sp env m le (.Eop op (one arg)) value) :
    ∃ argValue, eval_expr S ge sp env m le arg argValue ∧
      Op.eval_operation ge sp op [argValue] m = some value := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs with
      | eval_Econs _ _ _ argValue values harg htail =>
          cases htail
          exact ⟨argValue, harg, hop⟩

private theorem evalLongconstInvArithmetic {le : letenv} {n : I64} {value : Values.val}
    (h : eval_expr S ge sp env m le (longconst n) value) : value = .Vlong n := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs
      exact (Option.some.inj hop).symm

private theorem ptrofsOfInt64EqArithmetic (n : I64) : Ptrofs.of_int64 n = n := by
  simp [Ptrofs.of_int64, Wrd.repr, Wrd.unsigned]

private theorem valAddlZeroLessdefArithmetic (value : Values.val) :
    Values.Val.lessdef (Values.Val.addl value (.Vlong 0)) value := by
  cases value <;>
    simp [Values.Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64EqArithmetic,
      Ptrofs.add, Wrd.add]
  all_goals first | exact .lessdef_refl _ | exact .lessdef_undef _

private theorem valAddlCommArithmetic (left right : Values.val) :
    Values.Val.addl left right = Values.Val.addl right left := by
  cases left <;> cases right <;>
    simp [Values.Val.addl, CompCert.Archi.ptr64, BitVec.add_comm]

private theorem valAddlAssocImmArithmetic (value : Values.val) (a b : I64) :
    Values.Val.addl (Values.Val.addl value (.Vlong a)) (.Vlong b) =
      Values.Val.addl value (.Vlong (b + a)) := by
  cases value <;>
    simp [Values.Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64EqArithmetic,
      Ptrofs.add, Wrd.add]
  all_goals try ac_rfl

private theorem valAddlTwoImmArithmetic (left right : Values.val) (a b : I64) :
    Values.Val.addl (Values.Val.addl left (.Vlong a)) (Values.Val.addl right (.Vlong b)) =
      Values.Val.addl (Values.Val.addl left right) (.Vlong (a + b)) := by
  rw [addl_assoc_long_right, addl_assoc_long_left, valAddlAssocImmArithmetic]

private theorem reprSigned64Arithmetic (n : I64) : Wrd.repr 64 (Wrd.signed n) = n := by
  apply BitVec.eq_of_toNat_eq
  simp [Wrd.repr, Wrd.signed]

private theorem reprAdd64Arithmetic (a b : Int) :
    Wrd.repr 64 (a + b) = Wrd.repr 64 a + Wrd.repr 64 b := by
  exact BitVec.ofInt_add a b

private theorem valAddlOffsetIntArithmetic (value : Values.val) (ofs delta : Int) :
    Values.Val.addl value (.Vlong (Wrd.repr 64 (ofs + delta))) =
      Values.Val.addl (Values.Val.addl value (.Vlong (Wrd.repr 64 ofs)))
        (.Vlong (Wrd.repr 64 delta)) := by
  rw [reprAdd64Arithmetic, valAddlAssocImmArithmetic]
  congr 2
  exact BitVec.add_comm _ _

private theorem shiftSymbolAddress64Arithmetic (id : AST.ident) (ofs : Ptrofs) (delta : Int) :
    Globalenvs.Genv.symbol_address ge id (Ptrofs.add ofs (Ptrofs.repr delta)) =
      Values.Val.addl (Globalenvs.Genv.symbol_address ge id ofs) (.Vlong (Wrd.repr 64 delta)) := by
  unfold Globalenvs.Genv.symbol_address
  split <;>
    simp [Values.Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64EqArithmetic,
      Ptrofs.add, Wrd.add]
  ac_rfl

private theorem shiftStackAddress64Arithmetic (ofs : Ptrofs) (delta : Int) :
    Values.Val.offset_ptr sp (Ptrofs.add ofs (Ptrofs.repr delta)) =
      Values.Val.addl (Values.Val.offset_ptr sp ofs) (.Vlong (Wrd.repr 64 delta)) := by
  cases sp <;>
    simp [Values.Val.offset_ptr, Values.Val.addl, CompCert.Archi.ptr64,
      ptrofsOfInt64EqArithmetic, Ptrofs.add, Wrd.add]
  ac_rfl

private theorem evalOffsetAddressingTotal64Arithmetic {addr : Op.addressing}
    {args : List Values.val} {value : Values.val} (delta : Int)
    (h : Op.eval_addressing64 ge sp addr args = some value) :
    Op.eval_addressing64 ge sp (Op.offset_addressing_total addr delta) args =
      some (Values.Val.addl value (.Vlong (Wrd.repr 64 delta))) := by
  cases addr with
  | Aindexed ofs =>
      cases args with
      | nil => contradiction
      | cons v rest =>
          cases rest with
          | nil =>
              simp only [Op.eval_addressing64, Option.some.injEq] at h ⊢
              subst value
              exact congrArg some (valAddlOffsetIntArithmetic v ofs delta)
          | cons => contradiction
  | Aindexed2 ofs =>
      cases args with
      | nil => contradiction
      | cons v₁ rest =>
          cases rest with
          | nil => contradiction
          | cons v₂ rest =>
              cases rest with
              | nil =>
                  simp only [Op.eval_addressing64, Option.some.injEq] at h ⊢
                  subst value
                  exact congrArg some (valAddlOffsetIntArithmetic (Values.Val.addl v₁ v₂) ofs delta)
              | cons => contradiction
  | Ascaled scale ofs =>
      cases args with
      | nil => contradiction
      | cons v rest =>
          cases rest with
          | nil =>
              simp only [Op.eval_addressing64, Option.some.injEq] at h ⊢
              subst value
              exact congrArg some
                (valAddlOffsetIntArithmetic
                  (Values.Val.mull v (.Vlong (Wrd.repr 64 scale))) ofs delta)
          | cons => contradiction
  | Aindexed2scaled scale ofs =>
      cases args with
      | nil => contradiction
      | cons v₁ rest =>
          cases rest with
          | nil => contradiction
          | cons v₂ rest =>
              cases rest with
              | nil =>
                  simp only [Op.eval_addressing64, Option.some.injEq] at h ⊢
                  subst value
                  simp only [Op.offset_addressing_total, Op.eval_addressing64]
                  rw [addl_assoc_long_left, addl_assoc_long_left]
                  exact congrArg some
                    (valAddlOffsetIntArithmetic
                      (Values.Val.addl v₁
                        (Values.Val.mull v₂ (.Vlong (Wrd.repr 64 scale))))
                      ofs delta)
              | cons => contradiction
  | Aglobal id ofs =>
      cases args with
      | nil =>
          simp only [Op.eval_addressing64, Archi.ptr64, CompCert.Archi.ptr64, if_true,
            Option.some.injEq] at h ⊢
          subst value
          exact congrArg some (shiftSymbolAddress64Arithmetic id ofs delta)
      | cons => contradiction
  | Abased => cases args <;> contradiction
  | Abasedscaled => cases args <;> contradiction
  | Ainstack ofs =>
      cases args with
      | nil =>
          simp only [Op.eval_addressing64, Archi.ptr64, CompCert.Archi.ptr64, if_true,
            Option.some.injEq] at h ⊢
          subst value
          exact congrArg some (shiftStackAddress64Arithmetic ofs delta)
      | cons => contradiction

private theorem evalAddlimm (n : I64) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (addlimm n arg) result ∧
      Values.Val.lessdef (Values.Val.addl value (.Vlong n)) result := by
  fun_cases addlimm n arg
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    exact ⟨value, harg, valAddlZeroLessdefArithmetic value⟩
  case case2 k =>
    have hv := evalLongconstInvArithmetic harg
    subst value
    refine ⟨.Vlong (n + k), evalLongconst le _, ?_⟩
    simp only [Values.Val.addl]
    rw [BitVec.add_comm]
    exact .lessdef_refl _
  case case3 addr args =>
    cases harg with
    | eval_Eop _ _ _ values _ hargs hop =>
      refine ⟨Values.Val.addl value (.Vlong n), ?_, .lessdef_refl _⟩
      exact .eval_Eop le (.Oleal (Op.offset_addressing_total addr (Wrd.signed n))) args values
        (Values.Val.addl value (.Vlong n)) hargs (by
          change Op.eval_addressing64 ge sp (Op.offset_addressing_total addr (Wrd.signed n))
            values = some (Values.Val.addl value (.Vlong n))
          have hoff := evalOffsetAddressingTotal64Arithmetic (Wrd.signed n) hop
          rw [reprSigned64Arithmetic] at hoff
          exact hoff)
  case case4 =>
    exact ⟨Values.Val.addl value (.Vlong n),
      evalOp1Arithmetic le (.Oleal (.Aindexed (Wrd.signed n))) arg value _ harg (by
        simp [Op.eval_operation, Op.eval_addressing64, CompCert.Archi.ptr64,
          reprSigned64Arithmetic]), .lessdef_refl _⟩

private theorem valAddlTwoOffsetIntArithmetic (left right : Values.val) (a b : Int) :
    Values.Val.addl (Values.Val.addl left (.Vlong (Wrd.repr 64 a)))
        (Values.Val.addl right (.Vlong (Wrd.repr 64 b))) =
      Values.Val.addl (Values.Val.addl left right) (.Vlong (Wrd.repr 64 (a + b))) := by
  rw [valAddlTwoImmArithmetic, reprAdd64Arithmetic]

private theorem valAddlIndexedScaledArithmetic (left scaled : Values.val) (a b : Int) :
    Values.Val.lessdef
      (Values.Val.addl (Values.Val.addl left (.Vlong (Wrd.repr 64 a)))
        (Values.Val.addl scaled (.Vlong (Wrd.repr 64 b))))
      (Values.Val.addl left (Values.Val.addl scaled (.Vlong (Wrd.repr 64 (a + b))))) := by
  cases left <;> cases scaled <;>
    simp [Values.Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64EqArithmetic,
      Ptrofs.add, Wrd.add, reprAdd64Arithmetic]
  all_goals try ac_rfl
  all_goals try { exact .lessdef_undef _ }
  all_goals apply Values.Val.lessdef_same _ _
  all_goals congr 1 <;> ac_rfl

private theorem valAddlScaledIndexedArithmetic (scaled right : Values.val) (a b : Int) :
    Values.Val.lessdef
      (Values.Val.addl (Values.Val.addl scaled (.Vlong (Wrd.repr 64 a)))
        (Values.Val.addl right (.Vlong (Wrd.repr 64 b))))
      (Values.Val.addl right (Values.Val.addl scaled (.Vlong (Wrd.repr 64 (a + b))))) := by
  cases scaled <;> cases right <;>
    simp [Values.Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64EqArithmetic,
      Ptrofs.add, Wrd.add, reprAdd64Arithmetic]
  all_goals try ac_rfl
  all_goals try { exact .lessdef_undef _ }
  all_goals apply Values.Val.lessdef_same _ _
  all_goals congr 1 <;> ac_rfl

private theorem evalAddl : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) addl .Oaddl := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.addl leftValue rightValue :=
    (Option.some.inj hsource).symm
  subst result
  fun_cases addl left right
  case case1 n =>
    have hv := evalLongconstInvArithmetic hleft
    subst leftValue
    rw [valAddlCommArithmetic]
    exact evalAddlimm n hright
  case case2 n _ =>
    have hv := evalLongconstInvArithmetic hright
    subst rightValue
    exact evalAddlimm n hleft
  case case3 n₁ t₁ n₂ t₂ =>
    obtain ⟨v₁, ht₁, hop₁⟩ := evalOp1InvArithmetic hleft
    obtain ⟨v₂, ht₂, hop₂⟩ := evalOp1InvArithmetic hright
    change some (Values.Val.addl v₁ (.Vlong (Wrd.repr 64 n₁))) = some leftValue at hop₁
    change some (Values.Val.addl v₂ (.Vlong (Wrd.repr 64 n₂))) = some rightValue at hop₂
    have hv₁ := (Option.some.inj hop₁).symm
    have hv₂ := (Option.some.inj hop₂).symm
    subst leftValue
    subst rightValue
    refine ⟨Values.Val.addl (Values.Val.addl v₁ v₂) (.Vlong (Wrd.repr 64 (n₁ + n₂))),
      evalOp2Arithmetic le _ t₁ t₂ v₁ v₂ _ ht₁ ht₂ rfl, ?_⟩
    rw [valAddlTwoOffsetIntArithmetic]
    exact .lessdef_refl _
  case case4 n₁ t₁ scale n₂ t₂ =>
    obtain ⟨v₁, ht₁, hop₁⟩ := evalOp1InvArithmetic hleft
    obtain ⟨v₂, ht₂, hop₂⟩ := evalOp1InvArithmetic hright
    change some (Values.Val.addl v₁ (.Vlong (Wrd.repr 64 n₁))) = some leftValue at hop₁
    change some (Values.Val.addl (Values.Val.mull v₂ (.Vlong (Wrd.repr 64 scale)))
      (.Vlong (Wrd.repr 64 n₂))) = some rightValue at hop₂
    have hv₁ := (Option.some.inj hop₁).symm
    have hv₂ := (Option.some.inj hop₂).symm
    subst leftValue
    subst rightValue
    let scaled := Values.Val.mull v₂ (.Vlong (Wrd.repr 64 scale))
    refine ⟨Values.Val.addl v₁ (Values.Val.addl scaled (.Vlong (Wrd.repr 64 (n₁ + n₂)))),
      evalOp2Arithmetic le _ t₁ t₂ v₁ v₂ _ ht₁ ht₂ rfl, ?_⟩
    unfold scaled
    exact valAddlIndexedScaledArithmetic v₁
      (Values.Val.mull v₂ (.Vlong (Wrd.repr 64 scale))) n₁ n₂
  case case5 scale n₁ t₁ n₂ t₂ =>
    obtain ⟨v₁, ht₁, hop₁⟩ := evalOp1InvArithmetic hleft
    obtain ⟨v₂, ht₂, hop₂⟩ := evalOp1InvArithmetic hright
    change some (Values.Val.addl (Values.Val.mull v₁ (.Vlong (Wrd.repr 64 scale)))
      (.Vlong (Wrd.repr 64 n₁))) = some leftValue at hop₁
    change some (Values.Val.addl v₂ (.Vlong (Wrd.repr 64 n₂))) = some rightValue at hop₂
    have hv₁ := (Option.some.inj hop₁).symm
    have hv₂ := (Option.some.inj hop₂).symm
    subst leftValue
    subst rightValue
    let scaled := Values.Val.mull v₁ (.Vlong (Wrd.repr 64 scale))
    refine ⟨Values.Val.addl v₂ (Values.Val.addl scaled (.Vlong (Wrd.repr 64 (n₁ + n₂)))),
      evalOp2Arithmetic le _ t₂ t₁ v₂ v₁ _ ht₂ ht₁ rfl, ?_⟩
    unfold scaled
    exact valAddlScaledIndexedArithmetic
      (Values.Val.mull v₁ (.Vlong (Wrd.repr 64 scale))) v₂ n₁ n₂
  case case6 scale n t₁ _ _ =>
    obtain ⟨v₁, ht₁, hop₁⟩ := evalOp1InvArithmetic hleft
    change some (Values.Val.addl (Values.Val.mull v₁ (.Vlong (Wrd.repr 64 scale)))
      (.Vlong (Wrd.repr 64 n))) = some leftValue at hop₁
    have hv₁ := (Option.some.inj hop₁).symm
    subst leftValue
    let scaled := Values.Val.mull v₁ (.Vlong (Wrd.repr 64 scale))
    refine ⟨Values.Val.addl rightValue (Values.Val.addl scaled (.Vlong (Wrd.repr 64 n))),
      evalOp2Arithmetic le _ right t₁ rightValue v₁ _ hright ht₁ rfl, ?_⟩
    rw [valAddlCommArithmetic (Values.Val.addl scaled (.Vlong (Wrd.repr 64 n))) rightValue]
    exact .lessdef_refl _
  case case7 scale n t₂ _ _ _ =>
    obtain ⟨v₂, ht₂, hop₂⟩ := evalOp1InvArithmetic hright
    change some (Values.Val.addl (Values.Val.mull v₂ (.Vlong (Wrd.repr 64 scale)))
      (.Vlong (Wrd.repr 64 n))) = some rightValue at hop₂
    have hv₂ := (Option.some.inj hop₂).symm
    subst rightValue
    exact ⟨_, evalOp2Arithmetic le _ left t₂ leftValue v₂ _ hleft ht₂ rfl, .lessdef_refl _⟩
  case case8 n t₁ _ _ _ =>
    obtain ⟨v₁, ht₁, hop₁⟩ := evalOp1InvArithmetic hleft
    change some (Values.Val.addl v₁ (.Vlong (Wrd.repr 64 n))) = some leftValue at hop₁
    have hv₁ := (Option.some.inj hop₁).symm
    subst leftValue
    refine ⟨_, evalOp2Arithmetic le _ t₁ right v₁ rightValue _ ht₁ hright rfl, ?_⟩
    rw [addl_assoc_long_right]
    exact .lessdef_refl _
  case case9 n t₂ _ _ _ =>
    obtain ⟨v₂, ht₂, hop₂⟩ := evalOp1InvArithmetic hright
    change some (Values.Val.addl v₂ (.Vlong (Wrd.repr 64 n))) = some rightValue at hop₂
    have hv₂ := (Option.some.inj hop₂).symm
    subst rightValue
    refine ⟨_, evalOp2Arithmetic le _ left t₂ leftValue v₂ _ hleft ht₂ rfl, ?_⟩
    rw [addl_assoc_long_left]
    exact .lessdef_refl _
  case case10 =>
    refine ⟨Values.Val.addl (Values.Val.addl leftValue rightValue) (.Vlong 0),
      evalOp2Arithmetic le _ left right leftValue rightValue _ hleft hright rfl, ?_⟩
    cases leftValue <;> cases rightValue <;>
      simp [Values.Val.addl, CompCert.Archi.ptr64, ptrofsOfInt64EqArithmetic,
        Ptrofs.add, Wrd.add]
    all_goals first | exact .lessdef_refl _ | exact .lessdef_undef _

private theorem ptrofsToInt64EqArithmetic (n : Ptrofs) : Ptrofs.to_int64 n = n := by
  calc
    Ptrofs.to_int64 n = Ptrofs.of_int64 (Ptrofs.to_int64 n) :=
      (ptrofsOfInt64EqArithmetic _).symm
    _ = n := Ptrofs.of_int64_to_int64 n

private theorem valSublLongArithmetic (value : Values.val) (n : I64) :
    Values.Val.subl value (.Vlong n) = Values.Val.addl value (.Vlong (Wrd.neg n)) := by
  cases value with
  | Vundef | Vint _ | Vfloat _ | Vsingle _ => rfl
  | Vlong value =>
      apply congrArg Values.val.Vlong
      exact BitVec.sub_eq_add_neg value n
  | Vptr block ofs =>
      simp only [Values.Val.subl, Values.Val.addl, CompCert.Archi.ptr64, if_true,
        ptrofsOfInt64EqArithmetic]
      apply congrArg (Values.val.Vptr block)
      unfold Ptrofs.sub Ptrofs.add Wrd.sub Wrd.add Wrd.neg
      exact BitVec.sub_eq_add_neg ofs n

private theorem bitvecSubAddLeftArithmetic (x y n : I64) :
    (x + n) - y = (x - y) + n := by
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

private theorem bitvecSubAddRightArithmetic (x y n : I64) :
    x - (y + n) = (x - y) + (-n) := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add]
  simp only [BitVec.sub_eq_add_neg]
  exact (BitVec.add_assoc x (-y) (-n)).symm

private theorem valSublAddlLeftArithmetic (left right : Values.val) (n : I64) :
    Values.Val.subl (Values.Val.addl left (.Vlong n)) right =
      Values.Val.addl (Values.Val.subl left right) (.Vlong n) := by
  cases left with
  | Vundef | Vint _ | Vfloat _ | Vsingle _ => rfl
  | Vlong left =>
      cases right <;> simp only [Values.Val.addl, Values.Val.subl]
      case Vlong right => exact congrArg Values.val.Vlong (bitvecSubAddLeftArithmetic left right n)
  | Vptr leftBlock leftOfs =>
      cases right with
      | Vundef | Vint _ | Vfloat _ | Vsingle _ => rfl
      | Vlong right =>
          simp only [Values.Val.addl, Values.Val.subl, CompCert.Archi.ptr64, if_true,
            ptrofsOfInt64EqArithmetic]
          apply congrArg (Values.val.Vptr leftBlock)
          unfold Ptrofs.add Ptrofs.sub Wrd.add Wrd.sub
          exact bitvecSubAddLeftArithmetic leftOfs right n
      | Vptr rightBlock rightOfs =>
          simp only [Values.Val.addl, Values.Val.subl, CompCert.Archi.ptr64, if_true, if_false,
            ptrofsOfInt64EqArithmetic]
          by_cases hblocks : leftBlock = rightBlock
          · simp only [hblocks, beq_self_eq_true, if_true, ↓reduceIte, ptrofsOfInt64EqArithmetic]
            rw [ptrofsToInt64EqArithmetic, ptrofsToInt64EqArithmetic]
            exact congrArg Values.val.Vlong (bitvecSubAddLeftArithmetic leftOfs rightOfs n)
          · have hbeq : ¬(leftBlock == rightBlock) = true := by
              simpa only [beq_iff_eq] using hblocks
            simp [hbeq, hblocks]

private theorem valSublAddlRightArithmetic (left right : Values.val) (n : I64) :
    Values.Val.subl left (Values.Val.addl right (.Vlong n)) =
      Values.Val.addl (Values.Val.subl left right) (.Vlong (Wrd.neg n)) := by
  cases left with
  | Vundef | Vint _ | Vfloat _ | Vsingle _ => rfl
  | Vlong left =>
      cases right <;> simp only [Values.Val.addl, Values.Val.subl, CompCert.Archi.ptr64, if_true]
      case Vlong right => exact congrArg Values.val.Vlong (bitvecSubAddRightArithmetic left right n)
  | Vptr leftBlock leftOfs =>
      cases right with
      | Vundef | Vint _ | Vfloat _ | Vsingle _ => rfl
      | Vlong right =>
          simp only [Values.Val.addl, Values.Val.subl, CompCert.Archi.ptr64, if_true,
            ptrofsOfInt64EqArithmetic]
          apply congrArg (Values.val.Vptr leftBlock)
          unfold Ptrofs.add Ptrofs.sub Wrd.add Wrd.sub Wrd.neg
          exact bitvecSubAddRightArithmetic leftOfs right n
      | Vptr rightBlock rightOfs =>
          simp only [Values.Val.addl, Values.Val.subl, CompCert.Archi.ptr64, if_true, if_false,
            ptrofsOfInt64EqArithmetic]
          by_cases hblocks : leftBlock = rightBlock
          · simp only [hblocks, beq_self_eq_true, if_true, ↓reduceIte, ptrofsOfInt64EqArithmetic]
            rw [ptrofsToInt64EqArithmetic, ptrofsToInt64EqArithmetic]
            exact congrArg Values.val.Vlong (bitvecSubAddRightArithmetic leftOfs rightOfs n)
          · have hbeq : ¬(leftBlock == rightBlock) = true := by
              simpa only [beq_iff_eq] using hblocks
            simp [hbeq, hblocks]

private theorem evalSubl : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) subl .Osubl := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.subl leftValue rightValue :=
    (Option.some.inj hsource).symm
  subst result
  fun_cases subl left right
  case case1 n =>
    have hv := evalLongconstInvArithmetic hright
    subst rightValue
    rw [valSublLongArithmetic]
    exact evalAddlimm (Wrd.neg n) hleft
  case case2 n₁ t₁ n₂ t₂ =>
    obtain ⟨v₁, ht₁, hop₁⟩ := evalOp1InvArithmetic hleft
    obtain ⟨v₂, ht₂, hop₂⟩ := evalOp1InvArithmetic hright
    change some (Values.Val.addl v₁ (.Vlong (Wrd.repr 64 n₁))) = some leftValue at hop₁
    change some (Values.Val.addl v₂ (.Vlong (Wrd.repr 64 n₂))) = some rightValue at hop₂
    have hv₁ := (Option.some.inj hop₁).symm
    have hv₂ := (Option.some.inj hop₂).symm
    subst leftValue
    subst rightValue
    have hbase : eval_expr S ge sp env m le (.Eop .Osubl (two t₁ t₂))
        (Values.Val.subl v₁ v₂) := evalOp2Arithmetic le .Osubl t₁ t₂ v₁ v₂ _ ht₁ ht₂ rfl
    have hout := evalAddlimm (Wrd.repr 64 (n₁ - n₂)) hbase
    rw [valSublAddlLeftArithmetic, valSublAddlRightArithmetic]
    have hrepr : Wrd.repr 64 (n₁ - n₂) =
        Wrd.repr 64 n₁ + Wrd.neg (Wrd.repr 64 n₂) := by
      rw [show n₁ - n₂ = n₁ + -n₂ by omega, reprAdd64Arithmetic]
      rw [show Wrd.repr 64 (-n₂) = Wrd.neg (Wrd.repr 64 n₂) from BitVec.ofInt_neg]
    rw [valAddlAssocImmArithmetic, hrepr]
    rw [hrepr] at hout
    exact hout
  case case3 n t₁ _ _ =>
    obtain ⟨v₁, ht₁, hop₁⟩ := evalOp1InvArithmetic hleft
    change some (Values.Val.addl v₁ (.Vlong (Wrd.repr 64 n))) = some leftValue at hop₁
    have hv₁ := (Option.some.inj hop₁).symm
    subst leftValue
    have hbase : eval_expr S ge sp env m le (.Eop .Osubl (two t₁ right))
        (Values.Val.subl v₁ rightValue) :=
      evalOp2Arithmetic le .Osubl t₁ right v₁ rightValue _ ht₁ hright rfl
    rw [valSublAddlLeftArithmetic]
    exact evalAddlimm (Wrd.repr 64 n) hbase
  case case4 n t₂ _ =>
    obtain ⟨v₂, ht₂, hop₂⟩ := evalOp1InvArithmetic hright
    change some (Values.Val.addl v₂ (.Vlong (Wrd.repr 64 n))) = some rightValue at hop₂
    have hv₂ := (Option.some.inj hop₂).symm
    subst rightValue
    have hbase : eval_expr S ge sp env m le (.Eop .Osubl (two left t₂))
        (Values.Val.subl leftValue v₂) :=
      evalOp2Arithmetic le .Osubl left t₂ leftValue v₂ _ hleft ht₂ rfl
    rw [valSublAddlRightArithmetic]
    have hneg : Wrd.repr 64 (-n) = Wrd.neg (Wrd.repr 64 n) := BitVec.ofInt_neg
    rw [← hneg]
    exact evalAddlimm (Wrd.repr 64 (-n)) hbase
  case case5 =>
    exact ⟨_, evalOp2Arithmetic le .Osubl left right leftValue rightValue _
      hleft hright rfl, .lessdef_refl _⟩

end CompCert.SelectLongproof.Old


namespace CompCert.SelectLongproof

/-! Correctness of instruction selection for 64-bit integer operations -/

-- Rocq: From Coq Require Import String.

-- Rocq: Require Import Coqlib Maps Integers Floats Errors.
-- Rocq: Require Archi.
-- Rocq: Require Import AST Values Memory Globalenvs Events.
-- Rocq: Require Import Cminor Op CminorSel.
-- Rocq: Require Import SelectOp SelectOpproof SplitLong SplitLongproof.
-- Rocq: Require Import SelectLong.
-- Lean: SplitLong is opened only for `helper_functions` (SelectLong redefines its other names, which
-- Rocq shadows); Cminor is not opened, as in CminorSel.
open CompCert.Coqlib CompCert.Maps CompCert.Integers CompCert.Floats CompCert.Errors CompCert.AST
  CompCert.Values CompCert.Globalenvs CompCert.Events CompCert.Op CompCert.CminorSel
  CompCert.SelectOp CompCert.SelectOpproof CompCert.SplitLongproof CompCert.SelectLong
open CompCert.SplitLong (helper_functions)

-- Rocq: Local Open Scope cminorsel_scope.

-- Rocq: Local Open Scope string_scope.

/-! # Correctness of the instruction selection functions for 64-bit operators -/

section CMCONSTR

variable (prog : program)
variable (hf : helper_functions)
variable (HELPERS : helper_functions_declared prog hf)
local notation "ge" => Genv.globalenv prog
variable (sp : val)
variable (e : Cminor.env)
variable (m : Mem.mem)
-- Lean: the port's external-call specification, an argument of CminorSel's `eval_expr` (Rocq: the
-- global parameter `external_functions_sem`).
variable (S : ExtSpec)

def unary_constructor_sound (cstr : expr → expr) (sem : val → val) : Prop :=
  ∀ le a x,
  eval_expr S ge sp e m le a x →
  ∃ v, eval_expr S ge sp e m le (cstr a) v ∧ Val.lessdef (sem x) v

def binary_constructor_sound (cstr : expr → expr → expr) (sem : val → val → val) : Prop :=
  ∀ le a x b y,
  eval_expr S ge sp e m le a x →
  eval_expr S ge sp e m le b y →
  ∃ v, eval_expr S ge sp e m le (cstr a b) v ∧ Val.lessdef (sem x y) v

def partial_unary_constructor_sound (cstr : expr → expr) (sem : val → Option val) : Prop :=
  ∀ le a x y,
  eval_expr S ge sp e m le a x →
  sem x = some y →
  ∃ v, eval_expr S ge sp e m le (cstr a) v ∧ Val.lessdef y v

def partial_binary_constructor_sound (cstr : expr → expr → expr)
    (sem : val → val → Option val) : Prop :=
  ∀ le a x b y z,
  eval_expr S ge sp e m le a x →
  eval_expr S ge sp e m le b y →
  sem x y = some z →
  ∃ v, eval_expr S ge sp e m le (cstr a b) v ∧ Val.lessdef z v

-- Lean: from the previous port's proofs (block `Old` above, stated against Cminor's
-- `evalUnop`/`evalBinop` over its copies of the x86-64 bodies) to Rocq's shape. Each mirror function
-- of x86/SelectLong.lean is its `Archi.splitlong = false` branch on x86-64, which is the copy
-- (`*_eq`, by `rfl`); Rocq's proofs take the `Archi.splitlong = true` branches from SplitLongproof,
-- which this port never runs.
private theorem unary_of_port {cstr cstr' : expr → expr} {op : Cminor.unary_operation} {sem : val → val}
    (h : Old.UnaryConstructorSound (S := S) («ge» := ge) (sp := sp) (env := e) (m := m) cstr' op)
    (hsem : ∀ x, Cminor.eval_unop op x = some (sem x))
    (hc : ∀ a, cstr a = cstr' a) :
    unary_constructor_sound prog sp e m S cstr sem := by
  intro le a x ha
  obtain ⟨v, hv, hl⟩ := h ha (hsem x)
  exact ⟨v, hc a ▸ hv, hl⟩

private theorem binary_of_port {cstr cstr' : expr → expr → expr} {op : Cminor.binary_operation}
    {sem : val → val → val}
    (h : Old.BinaryConstructorSound (S := S) («ge» := ge) (sp := sp) (env := e) (m := m) cstr' op)
    (hsem : ∀ x y, Cminor.eval_binop op x y m = some (sem x y))
    (hc : ∀ a b, cstr a b = cstr' a b) :
    binary_constructor_sound prog sp e m S cstr sem := by
  intro le a x b y ha hb
  obtain ⟨v, hv, hl⟩ := h ha hb (hsem x y)
  exact ⟨v, hc a b ▸ hv, hl⟩

private theorem partial_unary_of_port {cstr cstr' : expr → expr} {op : Cminor.unary_operation}
    {sem : val → Option val}
    (h : Old.PartialUnaryConstructorSound (S := S) («ge» := ge) (sp := sp) (env := e)
      (m := m) cstr' op)
    (hsem : ∀ x y, sem x = some y → Cminor.eval_unop op x = some y)
    (hc : ∀ a, cstr a = cstr' a) :
    partial_unary_constructor_sound prog sp e m S cstr sem := by
  intro le a x y ha hy
  obtain ⟨v, hv, hl⟩ := h ha (hsem x y hy)
  exact ⟨v, hc a ▸ hv, hl⟩

private theorem partial_binary_of_port {cstr cstr' : expr → expr → expr}
    {op : Cminor.binary_operation} {sem : val → val → Option val}
    (h : Old.PartialBinaryConstructorSound (S := S) («ge» := ge) (sp := sp) (env := e)
      (m := m) cstr' op)
    (hsem : ∀ x y z, sem x y = some z → Cminor.eval_binop op x y m = some z)
    (hc : ∀ a b, cstr a b = cstr' a b) :
    partial_binary_constructor_sound prog sp e m S cstr sem := by
  intro le a x b y z ha hb hz
  obtain ⟨v, hv, hl⟩ := h ha hb (hsem x y z hz)
  exact ⟨v, hc a b ▸ hv, hl⟩

theorem eval_longconst :
    ∀ le n, eval_expr S ge sp e m le (longconst n) (Vlong n) := fun le n =>
  Old.evalLongconst le n

theorem is_longconst_sound :
    ∀ v a n le,
    is_longconst a = some n → eval_expr S ge sp e m le a v → v = Vlong n := fun _ a _ _ hc ha =>
  Old.isLongconstSound (show Old.isLongconst a = _ by unfold Old.isLongconst; exact hc) ha

-- Lean: Rocq's `intoflong` matches `is_longconst e`, the copy matches `e`.
private theorem intoflong_eq (a : expr) : intoflong a = Old.intoflong a := by
  unfold intoflong is_longconst Old.intoflong
  simp only [Archi.splitlong_eq, Bool.false_eq_true, if_false, Old.nil, Old.one]
  split <;> split <;> simp_all

theorem eval_intoflong : unary_constructor_sound prog sp e m S intoflong Val.loword :=
  unary_of_port prog sp e m S Old.evalIntoflong (fun x => by cases x <;> rfl) intoflong_eq

theorem eval_longofintu : unary_constructor_sound prog sp e m S longofintu Val.longofintu :=
  unary_of_port prog sp e m S Old.evalLongofintu (fun x => by cases x <;> rfl)
    (fun _ => rfl)

theorem eval_longofint : unary_constructor_sound prog sp e m S longofint Val.longofint :=
  unary_of_port prog sp e m S Old.evalLongofint (fun x => by cases x <;> rfl)
    (fun _ => rfl)

theorem eval_notl : unary_constructor_sound prog sp e m S notl Val.notl :=
  unary_of_port prog sp e m S Old.evalNotl (fun x => by cases x <;> rfl)
    (fun _ => rfl)

theorem eval_andlimm :
    ∀ n, unary_constructor_sound prog sp e m S (andlimm n) (fun v => Val.andl v (Vlong n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := Old.evalAndlimm n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_andl : binary_constructor_sound prog sp e m S andl Val.andl :=
  binary_of_port prog sp e m S Old.evalAndl
    (fun x y => by cases x <;> cases y <;> rfl)
    (fun _ _ => rfl)

theorem eval_orlimm :
    ∀ n, unary_constructor_sound prog sp e m S (orlimm n) (fun v => Val.orl v (Vlong n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := Old.evalOrlimm n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_orl : binary_constructor_sound prog sp e m S orl Val.orl :=
  binary_of_port prog sp e m S Old.evalOrl
    (fun x y => by cases x <;> cases y <;> rfl)
    (fun _ _ => rfl)

theorem eval_xorlimm :
    ∀ n, unary_constructor_sound prog sp e m S (xorlimm n) (fun v => Val.xorl v (Vlong n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := Old.evalXorlimm n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_xorl : binary_constructor_sound prog sp e m S xorl Val.xorl :=
  binary_of_port prog sp e m S Old.evalXorl
    (fun x y => by cases x <;> cases y <;> rfl)
    (fun _ _ => rfl)

-- Lean: `Int64.shl'`, `shru'`, `shr'` are the copies' shifts by `Int64.repr (Int.unsigned n)`.
private theorem repr_unsigned_toNat (n : int) :
    (Wrd.repr 64 (Wrd.unsigned n) : int64).toNat = n.toNat := by
  have := n.isLt
  simp only [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt]
  omega

private theorem shl'_eq (x : int64) (n : int) :
    Int64.shl' x n = Old.shl64 x n := by
  unfold Old.shl64; simp only [Int64.shl', Wrd.shl, repr_unsigned_toNat]

private theorem shru'_eq (x : int64) (n : int) :
    Int64.shru' x n = Old.shru64 x n := by
  unfold Old.shru64; simp only [Int64.shru', Wrd.shru, repr_unsigned_toNat]

private theorem shr'_eq (x : int64) (n : int) :
    Int64.shr' x n = Old.shr64 x n := by
  unfold Old.shr64; simp only [Int64.shr', Wrd.shr, repr_unsigned_toNat]

private theorem shllimm_eq (a : expr) (n : int) : shllimm (hf := hf) a n = Old.shllimm a n := by
  unfold shllimm Old.shllimm; simp only [shl'_eq]; rfl

private theorem shrluimm_eq (a : expr) (n : int) : shrluimm (hf := hf) a n = Old.shrluimm a n := by
  unfold shrluimm Old.shrluimm; simp only [shru'_eq]; rfl

private theorem shrlimm_eq (a : expr) (n : int) : shrlimm (hf := hf) a n = Old.shrlimm a n := by
  unfold shrlimm Old.shrlimm; simp only [shr'_eq]; rfl

theorem eval_shllimm :
    ∀ n, unary_constructor_sound prog sp e m S (fun e => shllimm (hf := hf) e n)
      (fun v => Val.shll v (Vint n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := Old.evalShllimm n ha
  exact ⟨v, by show eval_expr _ _ _ _ _ _ (shllimm a n) v; rw [shllimm_eq hf a n]; exact hv, by cases x <;> exact hl⟩

theorem eval_shrluimm :
    ∀ n, unary_constructor_sound prog sp e m S (fun e => shrluimm (hf := hf) e n)
      (fun v => Val.shrlu v (Vint n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := Old.evalShrluimm n ha
  exact ⟨v, by show eval_expr _ _ _ _ _ _ (shrluimm a n) v; rw [shrluimm_eq hf a n]; exact hv, by cases x <;> exact hl⟩

theorem eval_shrlimm :
    ∀ n, unary_constructor_sound prog sp e m S (fun e => shrlimm (hf := hf) e n)
      (fun v => Val.shrl v (Vint n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := Old.evalShrlimm n ha
  exact ⟨v, by show eval_expr _ _ _ _ _ _ (shrlimm a n) v; rw [shrlimm_eq hf a n]; exact hv, by cases x <;> exact hl⟩

private theorem shll_eq (a b : expr) : shll (hf := hf) a b = Old.shll a b := by
  unfold shll Old.shll; simp only [shllimm_eq]; rfl

theorem eval_shll : binary_constructor_sound prog sp e m S (shll (hf := hf)) Val.shll :=
  binary_of_port prog sp e m S Old.evalShll
    (fun x y => by cases x <;> cases y <;> rfl)
    (shll_eq hf)

private theorem shrlu_eq (a b : expr) : shrlu (hf := hf) a b = Old.shrlu a b := by
  unfold shrlu Old.shrlu
  simp only [shrluimm_eq, Archi.splitlong_eq, Bool.false_eq_true, if_false]
  cases SplitLong.is_intconst b <;> rfl

theorem eval_shrlu : binary_constructor_sound prog sp e m S (shrlu (hf := hf)) Val.shrlu :=
  binary_of_port prog sp e m S Old.evalShrlu
    (fun x y => by cases x <;> cases y <;> rfl)
    (shrlu_eq hf)

private theorem shrl_eq (a b : expr) : shrl (hf := hf) a b = Old.shrl a b := by
  unfold shrl Old.shrl; simp only [shrlimm_eq]; rfl

theorem eval_shrl : binary_constructor_sound prog sp e m S (shrl (hf := hf)) Val.shrl :=
  binary_of_port prog sp e m S Old.evalShrl
    (fun x y => by cases x <;> cases y <;> rfl)
    (shrl_eq hf)

theorem eval_negl : unary_constructor_sound prog sp e m S negl Val.negl :=
  unary_of_port prog sp e m S Old.evalNegl (fun x => by cases x <;> rfl)
    (fun _ => rfl)

theorem eval_addlimm :
    ∀ n, unary_constructor_sound prog sp e m S (addlimm n) (fun v => Val.addl v (Vlong n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := Old.evalAddlimm n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_addl : binary_constructor_sound prog sp e m S addl Val.addl :=
  binary_of_port prog sp e m S Old.evalAddl
    (fun x y => by cases x <;> cases y <;> rfl)
    (fun _ _ => rfl)

theorem eval_subl : binary_constructor_sound prog sp e m S subl Val.subl :=
  binary_of_port prog sp e m S Old.evalSubl
    (fun x y => by cases x <;> cases y <;> rfl)
    (fun _ _ => rfl)

-- Lean: Rocq's proofs of `eval_mullimm_base`, `eval_mullimm`, `eval_mull` (their copies in block
-- `Old` go through the port's `oneBits64`, which is not the mirror's `Int64.one_bits'`), stated for
-- any global environment `g` (the compatibility theorems at the end of the file need them).
private theorem ev1 {g : genv} {le : letenv} {op : operation} {a : expr} {x v : val}
    (ha : eval_expr S g sp e m le a x)
    (h : eval_operation g sp op [x] m = some v) :
    eval_expr S g sp e m le (Eop op (a ::: Enil)) v :=
  .eval_Eop le op _ [x] v (.eval_Econs _ _ _ _ _ ha (.eval_Enil le)) h

private theorem ev2 {g : genv} {le : letenv} {op : operation} {a b : expr} {x y v : val}
    (ha : eval_expr S g sp e m le a x) (hb : eval_expr S g sp e m le b y)
    (h : eval_operation g sp op [x, y] m = some v) :
    eval_expr S g sp e m le (Eop op (a ::: b ::: Enil)) v :=
  .eval_Eop le op _ [x, y] v
    (.eval_Econs _ _ _ _ _ ha (.eval_Econs _ _ _ _ _ hb (.eval_Enil le))) h

private theorem lessdef_vlong {k : int64} {v : val} (h : Val.lessdef (Vlong k) v) : v = Vlong k := by
  cases h; rfl

private theorem g_shllimm {g : genv} (n : int) {le : letenv} {a : expr} {x : val}
    (H : eval_expr S g sp e m le a x) :
    ∃ v, eval_expr S g sp e m le (shllimm (hf := hf) a n) v ∧
      Val.lessdef (Val.shll x (Vint n)) v := by
  obtain ⟨v, hv, hl⟩ := Old.evalShllimm n H
  exact ⟨v, by rw [shllimm_eq hf a n]; exact hv, hl⟩

private theorem g_addl {g : genv} {le : letenv} {a b : expr} {x y : val}
    (H : eval_expr S g sp e m le a x) (H0 : eval_expr S g sp e m le b y) :
    ∃ v, eval_expr S g sp e m le (addl a b) v ∧ Val.lessdef (Val.addl x y) v := by
  exact Old.evalAddl (z := Val.addl x y) H H0 (by cases x <;> cases y <;> rfl)

private theorem g_addlimm {g : genv} (n : int64) {le : letenv} {a : expr} {x : val}
    (H : eval_expr S g sp e m le a x) :
    ∃ v, eval_expr S g sp e m le (addlimm n a) v ∧ Val.lessdef (Val.addl x (Vlong n)) v := by
  obtain ⟨v, hv, hl⟩ := Old.evalAddlimm n H
  exact ⟨v, hv, by cases x <;> exact hl⟩

private theorem g_mullimm_base {g : genv} (n : int64) {le : letenv} {a : expr} {x : val}
    (H : eval_expr S g sp e m le a x) :
    ∃ v, eval_expr S g sp e m le (mullimm_base (hf := hf) n a) v ∧
      Val.lessdef (Val.mull x (Vlong n)) v := by
  unfold mullimm_base
  have D := Int64.one_bits'_decomp n
  have R := Int64.one_bits'_range n
  generalize Int64.one_bits' n = B at D R ⊢
  match B, D, R with
  | [], _, _ => exact ⟨_, ev1 sp e m S H rfl, .lessdef_refl _⟩
  | [i], D, R =>
    have hi := R i (List.mem_singleton_self i)
    have : Val.mull x (Vlong n) = Val.shll x (Vint i) := by
      cases x <;> try rfl
      rename_i xx
      simp only [Val.mull, Val.shll, hi, if_true]
      rw [D]
      simp only [Int64.int_of_one_bits', Int64.add_zero]
      rw [← Int64.shl'_mul]
    show ∃ v, eval_expr S g sp e m le (shllimm (hf := hf) a i) v ∧
      Val.lessdef (Val.mull x (Vlong n)) v
    rw [this]
    exact g_shllimm hf sp e m S i H
  | [i, j], D, R =>
    have hi := R i (by simp)
    have hj := R j (by simp)
    have A0 : eval_expr S g sp e m (x :: le) (Eletvar 0) x := .eval_Eletvar _ 0 x rfl
    obtain ⟨v1, A1, B1⟩ := g_shllimm hf sp e m S i A0
    obtain ⟨v2, A2, B2⟩ := g_shllimm hf sp e m S j A0
    obtain ⟨v3, A3, B3⟩ := g_addl sp e m S A1 A2
    refine ⟨v3, .eval_Elet le _ _ x v3 H A3, ?_⟩
    cases x <;> simp only [Val.mull] <;> try exact .lessdef_undef _
    rename_i xx
    simp only [Val.shll, hi, hj, if_true] at B1 B2
    rw [lessdef_vlong B1, lessdef_vlong B2] at B3
    rw [lessdef_vlong B3]
    rw [D]
    simp only [Int64.int_of_one_bits', Int64.add_zero]
    rw [Int64.shl'_mul xx i, Int64.shl'_mul xx j]
    show Val.lessdef (Vlong (Wrd.mul xx (Wrd.add _ _))) _
    rw [Wrd.mul_add_distr_r]
    exact .lessdef_refl _
  | _ :: _ :: _ :: _, _, _ => exact ⟨_, ev1 sp e m S H rfl, .lessdef_refl _⟩

private theorem g_mullimm {g : genv} (n : int64) {le : letenv} {a : expr} {x : val}
    (H : eval_expr S g sp e m le a x) :
    ∃ v, eval_expr S g sp e m le (mullimm (hf := hf) n a) v ∧
      Val.lessdef (Val.mull x (Vlong n)) v := by
  unfold mullimm
  simp only [Archi.splitlong_eq, Bool.false_eq_true, if_false]
  by_cases h0 : Int64.eq n Int64.zero = true
  · rw [if_pos h0]
    have := Int64.eq_spec n Int64.zero
    rw [h0] at this; subst this
    refine ⟨_, Old.evalLongconst le _, ?_⟩
    cases x <;> simp only [Val.mull] <;> try exact .lessdef_undef _
    rw [Int64.mul_zero]; exact .lessdef_refl _
  rw [if_neg h0]
  by_cases h1 : Int64.eq n Int64.one = true
  · rw [if_pos h1]
    have := Int64.eq_spec n Int64.one
    rw [h1] at this; subst this
    refine ⟨x, H, ?_⟩
    cases x <;> simp only [Val.mull] <;> try exact .lessdef_undef _
    rw [Int64.mul_one]; exact .lessdef_refl _
  rw [if_neg h1]
  split
  · -- Eop (Olongconst n2) Enil
    rename_i n2
    cases H with
    | eval_Eop _ _ _ vl _ hl hop =>
      cases hl
      simp only [eval_operation, Option.some.injEq] at hop
      subst hop
      refine ⟨_, Old.evalLongconst le _, ?_⟩
      simp only [Val.mull]
      rw [Int64.mul_commut]; exact .lessdef_refl _
  · -- Eop (Oleal (Aindexed n2)) (t2:::Enil)
    rename_i n2 t2
    cases H with
    | eval_Eop _ _ _ vl _ hl hop =>
      cases hl with
      | eval_Econs _ _ _ v1 _ h1' hnil =>
        cases hnil
        simp only [eval_operation, eval_addressing64, Option.some.injEq] at hop
        subst hop
        obtain ⟨v2, A2, B2⟩ := g_mullimm_base hf sp e m S n h1'
        obtain ⟨v3, A3, B3⟩ := g_addlimm sp e m S (Int64.mul n (Int64.repr n2)) A2
        refine ⟨v3, A3, ?_⟩
        cases v1 <;> simp only [Val.addl, Val.mull, Archi.ptr64, if_true] <;>
          try exact .lessdef_undef _
        rename_i i
        simp only [Val.mull] at B2
        rw [lessdef_vlong B2] at B3
        simp only [Val.addl] at B3
        rw [lessdef_vlong B3]
        show Val.lessdef (Vlong (Wrd.mul (Wrd.add _ _) _)) _
        rw [Wrd.mul_add_distr_l, Wrd.mul_commut (Int64.repr n2) n]
        exact .lessdef_refl _
  · exact g_mullimm_base hf sp e m S n H

private theorem g_mull {g : genv} {le : letenv} {a b : expr} {x y : val}
    (H : eval_expr S g sp e m le a x) (H0 : eval_expr S g sp e m le b y) :
    ∃ v, eval_expr S g sp e m le (mull (hf := hf) a b) v ∧ Val.lessdef (Val.mull x y) v := by
  unfold mull
  simp only [Archi.splitlong_eq, Bool.false_eq_true, if_false]
  split
  · rename_i n1
    cases H with
    | eval_Eop _ _ _ vl _ hl hop =>
      cases hl
      simp only [eval_operation, Option.some.injEq] at hop
      subst hop
      have : Val.mull (Vlong n1) y = Val.mull y (Vlong n1) := by
        cases y <;> simp only [Val.mull]; rw [Int64.mul_commut]
      rw [this]
      exact g_mullimm hf sp e m S n1 H0
  · rename_i n2 _
    cases H0 with
    | eval_Eop _ _ _ vl _ hl hop =>
      cases hl
      simp only [eval_operation, Option.some.injEq] at hop
      subst hop
      exact g_mullimm hf sp e m S n2 H
  · exact ⟨_, ev2 sp e m S H H0 rfl, .lessdef_refl _⟩

theorem eval_mullimm_base :
    ∀ n, unary_constructor_sound prog sp e m S (mullimm_base (hf := hf) n)
      (fun v => Val.mull v (Vlong n)) := fun n _ _ _ H =>
  g_mullimm_base hf sp e m S n H

theorem eval_mullimm :
    ∀ n, unary_constructor_sound prog sp e m S (mullimm (hf := hf) n)
      (fun v => Val.mull v (Vlong n)) := fun n _ _ _ H =>
  g_mullimm hf sp e m S n H

theorem eval_mull : binary_constructor_sound prog sp e m S (mull (hf := hf)) Val.mull :=
  fun _ _ _ _ _ H H0 => g_mull hf sp e m S H H0

theorem eval_mullhu :
    ∀ n, unary_constructor_sound prog sp e m S (fun a => mullhu (hf := hf) a n)
      (fun v => Val.mullhu v (Vlong n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := Old.evalMullhu n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_mullhs :
    ∀ n, unary_constructor_sound prog sp e m S (fun a => mullhs (hf := hf) a n)
      (fun v => Val.mullhs v (Vlong n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := Old.evalMullhs n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_shrxlimm :
    ∀ le a n x z,
    eval_expr S ge sp e m le a x →
    Val.shrxl x (Vint n) = some z →
    ∃ v, eval_expr S ge sp e m le (shrxlimm (hf := hf) a n) v ∧ Val.lessdef z v := by
  intro le a n x z ha hz
  exact Old.evalShrxlimm n ha hz

theorem eval_divls_base :
    partial_binary_constructor_sound prog sp e m S (divls_base (hf := hf)) Val.divls :=
  partial_binary_of_port prog sp e m S Old.evalDivlsBase
    (fun _ _ _ hz => by simpa only [Cminor.eval_binop] using hz)
    (fun _ _ => rfl)

theorem eval_modls_base :
    partial_binary_constructor_sound prog sp e m S (modls_base (hf := hf)) Val.modls :=
  partial_binary_of_port prog sp e m S Old.evalModlsBase
    (fun _ _ _ hz => by simpa only [Cminor.eval_binop] using hz)
    (fun _ _ => rfl)

theorem eval_divlu_base :
    partial_binary_constructor_sound prog sp e m S (divlu_base (hf := hf)) Val.divlu :=
  partial_binary_of_port prog sp e m S Old.evalDivluBase
    (fun _ _ _ hz => by simpa only [Cminor.eval_binop] using hz)
    (fun _ _ => rfl)

theorem eval_modlu_base :
    partial_binary_constructor_sound prog sp e m S (modlu_base (hf := hf)) Val.modlu :=
  partial_binary_of_port prog sp e m S Old.evalModluBase
    (fun _ _ _ hz => by simpa only [Cminor.eval_binop] using hz)
    (fun _ _ => rfl)

-- Lean: a Boolean value is defined, so `Lessdef` from it is equality.
private theorem lessdef_of_bool_eq {b : Bool} {v' : val} (h : Val.lessdef (Val.of_bool b) v') :
    v' = Val.of_bool b := by
  cases b <;> simp only [Val.of_bool, Vtrue, Vfalse] at h ⊢ <;> cases h <;> rfl

theorem eval_cmplu :
    ∀ c le a x b y v,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.cmplu (Mem.valid_pointer m) c x y = some v →
    eval_expr S ge sp e m le (cmplu c a b) v := by
  intro c le a x b y v ha hb hv
  cases hc : Val.cmplu_bool (Mem.valid_pointer m) c x y with
  | none => simp [Val.cmplu, hc, option_map] at hv
  | some r =>
    have hv0 : v = Val.of_bool r := by
      simp only [Val.cmplu, hc, option_map, Option.some.injEq] at hv; exact hv.symm
    subst hv0
    have hv' : Cminor.eval_binop (.Ocmplu c) x y m = some (Val.of_bool r) := by
      simp only [Cminor.eval_binop, Values.Val.cmplu]
      rw [hc]
      rfl
    obtain ⟨v', hv'', hl⟩ := Old.evalCmplu c ha hb hv'
    have hceq : cmplu c a b = Old.cmplu c a b := by
      unfold cmplu Old.cmplu is_longconst; simp only [Archi.splitlong_eq]; rfl
    rw [hceq]
    rwa [lessdef_of_bool_eq hl] at hv''

theorem eval_cmpl :
    ∀ c le a x b y v,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.cmpl c x y = some v →
    eval_expr S ge sp e m le (cmpl c a b) v := by
  intro c le a x b y v ha hb hv
  cases x <;> cases y <;> simp only [Val.cmpl, Val.cmpl_bool, option_map, reduceCtorEq] at hv
  rename_i x y
  simp only [Option.some.injEq] at hv
  subst hv
  have hv' : Cminor.eval_binop (.Ocmpl c) (Vlong x) (Vlong y) m = some (Val.of_bool (Int64.cmp c x y)) :=
    rfl
  obtain ⟨v', hv'', hl⟩ := Old.evalCmpl c ha hb hv'
  have hceq : cmpl c a b = Old.cmpl c a b := by
    unfold cmpl Old.cmpl is_longconst; simp only [Archi.splitlong_eq]; rfl
  rw [hceq]
  rwa [lessdef_of_bool_eq hl] at hv''

theorem eval_longoffloat :
    partial_unary_constructor_sound prog sp e m S (longoffloat (hf := hf)) Val.longoffloat :=
  partial_unary_of_port prog sp e m S Old.evalLongoffloat
    (fun _ _ hy => hy)
    (fun _ => rfl)

theorem eval_floatoflong :
    partial_unary_constructor_sound prog sp e m S (floatoflong (hf := hf)) Val.floatoflong :=
  partial_unary_of_port prog sp e m S Old.evalFloatoflong
    (fun _ _ hy => hy)
    (fun _ => rfl)

theorem eval_longofsingle :
    partial_unary_constructor_sound prog sp e m S (longofsingle (hf := hf)) Val.longofsingle :=
  partial_unary_of_port prog sp e m S Old.evalLongofsingle
    (fun _ _ hy => hy)
    (fun _ => rfl)

theorem eval_singleoflong :
    partial_unary_constructor_sound prog sp e m S (singleoflong (hf := hf)) Val.singleoflong :=
  partial_unary_of_port prog sp e m S Old.evalSingleoflong
    (fun _ _ hy => hy)
    (fun _ => rfl)

end CMCONSTR

end CompCert.SelectLongproof

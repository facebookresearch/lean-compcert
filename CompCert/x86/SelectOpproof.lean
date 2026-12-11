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
import CompCert.lib.Integers
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.x86.Op
import CompCert.x86.SelectOp
import CompCert.backend.CminorSel
import CompCert.lean.support.IntegersPort

-- Lean: `simp` unfolds the `Wrd` layer of lib/Integers (`Int.zero` is `0`, ...) and Coqlib's
-- `option_map`.
attribute [local simp] CompCert.Wrd.add CompCert.Wrd.sub CompCert.Wrd.zero CompCert.Wrd.one CompCert.Wrd.eq
  CompCert.Coqlib.option_map

-- Lean: `Val.of_optbool` on a known option.
private theorem of_optbool_some (b : Bool) : CompCert.Values.Val.of_optbool (some b) = CompCert.Values.Val.of_bool b := by
  cases b <;> rfl
private theorem of_optbool_none : CompCert.Values.Val.of_optbool none = CompCert.Values.val.Vundef := rfl
attribute [local simp] of_optbool_some of_optbool_none

-- Lean port of CompCert 3.17 x86/SelectOpproof.v; differences: see docs/mirror/ADAPTATIONS.md

/-! Lean: the previous port's proofs of the smart constructors (formerly the modules
`Target/X86_64/SelectOpProof`, `SelectOpShiftBitwiseProof`, `SelectOpIntProof`), in namespace
`CompCert.SelectOpproof.Old` (and `Old.ShiftBitwise`), with their former statements over Cminor's
`eval_unop`/`eval_binop` (and the operations of Values: `Val.shl`, `Val.cmp`, ...; the previous port's
Cminor helpers `intShift`, `cmpInt`, ... are gone): Rocq's theorems in section `CMCONSTR` below are
derived from them. They are all private (the other proof files use Rocq's theorems). -/

/-! Semantic contracts for the x86-64 smart constructors. -/

namespace CompCert.SelectOpproof.Old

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

-- Lean: the bound `Int.iwordsize` of Rocq's `Val.shl`/`Val.shr`/`Val.shru`, as the proofs below
-- write it (`Wrd.repr 32 32`).
private theorem iwordsize_eq : Int.iwordsize = Wrd.repr 32 32 := rfl

-- Lean: Rocq's `Val.cmp` on two integers, as `Val.of_bool` of the comparison.
private theorem cmp_vint (c : Comparison) (x y : I32) :
    Values.Val.cmp c (.Vint x) (.Vint y) = Values.Val.of_bool (Wrd.cmp c x y) := by
  simp only [Values.Val.cmp, Values.Val.cmp_bool, Int.cmp]
  cases Wrd.cmp c x y <;> rfl

private theorem evalOp0 (le : letenv) (op : Op.operation) (value : Values.val)
    (hop : Op.eval_operation ge sp op [] m = some value) :
    eval_expr S ge sp env m le (.Eop op .Enil) value :=
  .eval_Eop le op .Enil [] value (.eval_Enil le) hop

private theorem evalOp1 (le : letenv) (op : Op.operation) (arg : expr)
    (argValue value : Values.val) (harg : eval_expr S ge sp env m le arg argValue)
    (hop : Op.eval_operation ge sp op [argValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (SelectOp.one arg)) value :=
  .eval_Eop le op _ [argValue] value
    (.eval_Econs le arg .Enil argValue [] harg (.eval_Enil le)) hop

private theorem evalOp2 (le : letenv) (op : Op.operation) (left right : expr)
    (leftValue rightValue value : Values.val)
    (hleft : eval_expr S ge sp env m le left leftValue)
    (hright : eval_expr S ge sp env m le right rightValue)
    (hop : Op.eval_operation ge sp op [leftValue, rightValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (SelectOp.two left right)) value :=
  .eval_Eop le op _ [leftValue, rightValue] value
    (.eval_Econs le left _ leftValue [rightValue] hleft
      (.eval_Econs le right .Enil rightValue [] hright (.eval_Enil le))) hop

private theorem evalIntconst (le : letenv) (n : I32) :
    eval_expr S ge sp env m le (.Eop (.Ointconst n) .Enil) (.Vint n) :=
  .eval_Eop le (.Ointconst n) .Enil [] (.Vint n) (.eval_Enil le) rfl

private theorem evalFloatconst (le : letenv) (n : CFloat) :
    eval_expr S ge sp env m le (.Eop (.Ofloatconst n) .Enil) (.Vfloat n) :=
  .eval_Eop le (.Ofloatconst n) .Enil [] (.Vfloat n) (.eval_Enil le) rfl

private theorem evalSingleconst (le : letenv) (n : CFloat32) :
    eval_expr S ge sp env m le (.Eop (.Osingleconst n) .Enil) (.Vsingle n) :=
  .eval_Eop le (.Osingleconst n) .Enil [] (.Vsingle n) (.eval_Enil le) rfl

private theorem evalIntconstInv {le : letenv} {n : I32} {value : Values.val}
    (h : eval_expr S ge sp env m le (.Eop (.Ointconst n) .Enil) value) :
    value = .Vint n := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs
      exact (Option.some.inj hop).symm

private theorem evalDirectUnary (source : Cminor.unary_operation) (target : Op.operation)
    (semCorrect : ∀ {x y}, Cminor.eval_unop source x = some y →
      Op.eval_operation ge sp target [x] m = some y)
    {le : letenv} {arg : expr} {x y : Values.val}
    (harg : eval_expr S ge sp env m le arg x)
    (hop : Cminor.eval_unop source x = some y) :
    ∃ v, eval_expr S ge sp env m le (.Eop target (SelectOp.one arg)) v ∧ Values.Val.lessdef y v :=
  ⟨y, evalOp1 le target arg x y harg (semCorrect hop), .lessdef_refl y⟩

private theorem evalDirectBinary (source : Cminor.binary_operation) (target : Op.operation)
    (semCorrect : ∀ {x y z}, Cminor.eval_binop source x y m = some z →
      Op.eval_operation ge sp target [x, y] m = some z)
    {le : letenv} {left right : expr} {x y z : Values.val}
    (hleft : eval_expr S ge sp env m le left x)
    (hright : eval_expr S ge sp env m le right y)
    (hop : Cminor.eval_binop source x y m = some z) :
    ∃ v, eval_expr S ge sp env m le (.Eop target (SelectOp.two left right)) v ∧ Values.Val.lessdef z v :=
  ⟨z, evalOp2 le target left right x y z hleft hright (semCorrect hop), .lessdef_refl z⟩

private theorem directUnarySem (source : Cminor.unary_operation) (target : Op.operation)
    {x y : Values.val} (h : Cminor.eval_unop source x = some y)
    (heq : Op.eval_operation ge sp target [x] m = Cminor.eval_unop source x) :
    Op.eval_operation ge sp target [x] m = some y := heq.trans h

private theorem directBinarySem (source : Cminor.binary_operation) (target : Op.operation)
    {x y z : Values.val} (h : Cminor.eval_binop source x y m = some z)
    (heq : Op.eval_operation ge sp target [x, y] m = Cminor.eval_binop source x y m) :
    Op.eval_operation ge sp target [x, y] m = some z := heq.trans h

private theorem evalNegf : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.negf .Onegf := by
  intro le a x y ha h
  refine evalDirectUnary .Onegf .Onegf ?_ ha h
  intro x y h; exact directUnarySem .Onegf .Onegf h (by cases x <;> rfl)

private theorem evalAbsf : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.absf .Oabsf := by
  intro le a x y ha h
  refine evalDirectUnary .Oabsf .Oabsf ?_ ha h
  intro x y h; exact directUnarySem .Oabsf .Oabsf h (by cases x <;> rfl)

private theorem evalNegfs : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.negfs .Onegfs := by
  intro le a x y ha h
  refine evalDirectUnary .Onegfs .Onegfs ?_ ha h
  intro x y h; exact directUnarySem .Onegfs .Onegfs h (by cases x <;> rfl)

private theorem evalAbsfs : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.absfs .Oabsfs := by
  intro le a x y ha h
  refine evalDirectUnary .Oabsfs .Oabsfs ?_ ha h
  intro x y h; exact directUnarySem .Oabsfs .Oabsfs h (by cases x <;> rfl)

private theorem evalAddf : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.addf .Oaddf := by
  intro le a x b y z ha hb h
  refine evalDirectBinary .Oaddf .Oaddf ?_ ha hb h
  intro x y z h
  exact directBinarySem .Oaddf .Oaddf h rfl

private theorem evalSubf : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.subf .Osubf := by
  intro le a x b y z ha hb h
  refine evalDirectBinary .Osubf .Osubf ?_ ha hb h
  intro x y z h
  exact directBinarySem .Osubf .Osubf h rfl

private theorem evalMulf : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.mulf .Omulf := by
  intro le a x b y z ha hb h
  refine evalDirectBinary .Omulf .Omulf ?_ ha hb h
  intro x y z h
  exact directBinarySem .Omulf .Omulf h rfl

/-- Soundness of the unoptimized floating-point division node.  Division is
kept in `SelectDiv` rather than exported as a smart constructor by `SelectOp`,
so this contract uses the node constructor directly. -/
private theorem evalAddfs : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.addfs .Oaddfs := by
  intro le a x b y z ha hb h
  refine evalDirectBinary .Oaddfs .Oaddfs ?_ ha hb h
  intro x y z h
  exact directBinarySem .Oaddfs .Oaddfs h rfl

private theorem evalSubfs : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.subfs .Osubfs := by
  intro le a x b y z ha hb h
  refine evalDirectBinary .Osubfs .Osubfs ?_ ha hb h
  intro x y z h
  exact directBinarySem .Osubfs .Osubfs h rfl

private theorem evalMulfs : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.mulfs .Omulfs := by
  intro le a x b y z ha hb h
  refine evalDirectBinary .Omulfs .Omulfs ?_ ha hb h
  intro x y z h
  exact directBinarySem .Omulfs .Omulfs h rfl

/-- Soundness of the unoptimized single-precision division node. -/
private theorem evalSingleoffloat : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.singleoffloat .Osingleoffloat := by
  intro le a x y ha h
  refine evalDirectUnary .Osingleoffloat .Osingleoffloat ?_ ha h
  intro x y h; exact directUnarySem .Osingleoffloat .Osingleoffloat h (by cases x <;> rfl)

private theorem evalFloatofsingle : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.floatofsingle .Ofloatofsingle := by
  intro le a x y ha h
  refine evalDirectUnary .Ofloatofsingle .Ofloatofsingle ?_ ha h
  intro x y h; exact directUnarySem .Ofloatofsingle .Ofloatofsingle h (by cases x <;> rfl)

private theorem evalIntoffloat : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.intoffloat .Ointoffloat := by
  intro le a x y ha h
  refine evalDirectUnary .Ointoffloat .Ointoffloat ?_ ha h
  intro x y h; exact directUnarySem .Ointoffloat .Ointoffloat h rfl

private theorem evalIntofsingle : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.intofsingle .Ointofsingle := by
  intro le a x y ha h
  refine evalDirectUnary .Ointofsingle .Ointofsingle ?_ ha h
  intro x y h; exact directUnarySem .Ointofsingle .Ointofsingle h rfl

private theorem evalFloatofint : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.floatofint .Ofloatofint := by
  intro le arg value result harg hsem
  fun_cases SelectOp.floatofint arg
  case case1 n =>
    have hv := evalIntconstInv harg
    subst value
    cases hsem
    exact ⟨_, evalFloatconst le _, .lessdef_refl _⟩
  case case2 =>
    refine evalDirectUnary .Ofloatofint .Ofloatofint ?_ harg hsem
    intro x y h
    cases x <;> simp [Cminor.eval_unop] at h <;> try contradiction
    cases h
    rfl

private theorem evalSingleofint : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.singleofint .Osingleofint := by
  intro le arg value result harg hsem
  fun_cases SelectOp.singleofint arg
  case case1 n =>
    have hv := evalIntconstInv harg
    subst value
    cases hsem
    exact ⟨_, evalSingleconst le _, .lessdef_refl _⟩
  case case2 =>
    refine evalDirectUnary .Osingleofint .Osingleofint ?_ harg hsem
    intro x y h
    cases x <;> simp [Cminor.eval_unop] at h <;> try contradiction
    cases h
    rfl

private theorem evalCast8signed : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.cast8signed .Ocast8signed := by
  intro le arg value result harg hsem
  fun_cases SelectOp.cast8signed arg
  case case1 n =>
    have hv := evalIntconstInv harg
    subst value
    cases hsem
    exact ⟨_, evalIntconst le _, .lessdef_refl _⟩
  case case2 =>
    refine evalDirectUnary .Ocast8signed .Ocast8signed ?_ harg hsem
    intro x y h
    exact directUnarySem .Ocast8signed .Ocast8signed h (by
      cases x <;> rfl)

private theorem evalCast16signed : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.cast16signed .Ocast16signed := by
  intro le arg value result harg hsem
  fun_cases SelectOp.cast16signed arg
  case case1 n =>
    have hv := evalIntconstInv harg
    subst value
    cases hsem
    exact ⟨_, evalIntconst le _, .lessdef_refl _⟩
  case case2 =>
    refine evalDirectUnary .Ocast16signed .Ocast16signed ?_ harg hsem
    intro x y h
    exact directUnarySem .Ocast16signed .Ocast16signed h (by
      cases x <;> rfl)

private theorem signedZeroExtend32to64 (n : I32) :
    Wrd.signed (Wrd.zeroExtendTo 64 n) = Wrd.unsigned n := by
  change (BitVec.ofInt 64 (n.toNat : Int)).toInt = (n.toNat : Int)
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  have hn64 : (n.toNat : Int) < ((2 ^ 64 : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.lt_trans n.isLt (by decide))
  rw [Int.emod_eq_of_lt (Int.ofNat_nonneg _) hn64]
  have hn32 : (n.toNat : Int) < ((2 ^ 32 : Nat) : Int) := Int.ofNat_lt.mpr n.isLt
  have hhalf : (n.toNat : Int) < (((2 ^ 64 : Nat) : Int) + 1) / 2 := by
    have hc : ((2 ^ 32 : Nat) : Int) ≤ (((2 ^ 64 : Nat) : Int) + 1) / 2 := by decide
    omega
  rw [if_pos hhalf]

private theorem evalFloatofintu : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.floatofintu .Ofloatofintu := by
  intro le arg value result harg hsem
  fun_cases SelectOp.floatofintu arg
  case case1 n =>
    have hv := evalIntconstInv harg
    subst value
    cases hsem
    exact ⟨_, evalFloatconst le _, .lessdef_refl _⟩
  case case2 => contradiction
  case case3 =>
    cases value with
    | Vint n =>
        cases hsem
        let wide : Values.val := .Vlong (Wrd.zeroExtendTo 64 n)
        have hwide : eval_expr S ge sp env m le (.Eop .Ocast32unsigned (SelectOp.one arg)) wide :=
          evalOp1 le .Ocast32unsigned arg (.Vint n) wide harg rfl
        refine ⟨Values.val.Vfloat (Float.of_intu n), ?_, .lessdef_refl _⟩
        exact evalOp1 le .Ofloatoflong (.Eop .Ocast32unsigned (SelectOp.one arg)) wide _ hwide (by
          change some (Values.val.Vfloat (Float.of_long (Wrd.zeroExtendTo 64 n))) =
            some (Values.val.Vfloat (Float.of_intu n))
          simp [Float.of_long, Float.of_intu, signedZeroExtend32to64])
    | _ => simp [Cminor.eval_unop, Values.Val.floatofintu] at hsem

private theorem toLongOfToIntu {f : CFloat} {n : I32}
    (h : Float.to_intu f = some n) :
    Float.to_long f = some (Wrd.zeroExtendTo 64 n) := by
  unfold Float.to_intu at h
  unfold Float.to_long
  unfold Float.truncToIntRange at h ⊢
  cases ht : (Float.truncToInt f) with
  | none => simp [ht] at h
  | some z =>
      rw [ht] at h
      simp only at h ⊢
      by_cases h32 : (decide (0 ≤ z) && decide (z ≤ Wrd.max_unsigned 32)) = true
      · rw [if_pos h32] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst n
        have hz : 0 ≤ z ∧ z ≤ Wrd.max_unsigned 32 := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using h32
        have h64 :
            (decide (Wrd.min_signed 64 ≤ z) && decide (z ≤ Wrd.max_signed 64)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · exact Int.le_trans (by decide : Wrd.min_signed 64 ≤ 0) hz.1
          · exact Int.le_trans hz.2 (by decide : Wrd.max_unsigned 32 ≤ Wrd.max_signed 64)
        rw [if_pos h64]
        simp only [Option.map_some, Option.some.injEq]
        apply BitVec.eq_of_toNat_eq
        have hz32lt : z < Wrd.modulus 32 := by
          unfold Wrd.max_unsigned at hz
          omega
        have hz64lt : z < Wrd.modulus 64 :=
          Int.lt_of_le_of_lt hz.2 (by decide)
        have hz32mod := Int.emod_eq_of_lt hz.1 hz32lt
        have hz64mod := Int.emod_eq_of_lt hz.1 hz64lt
        unfold Wrd.modulus Coqlib.two_power_nat at hz32mod hz64mod
        simp only [Wrd.zeroExtendTo, Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt]
        rw [show ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 by decide,
          show ((2 ^ 32 : Nat) : Int) = (2 : Int) ^ 32 by decide]
        rw [hz64mod, hz32mod, Int.toNat_of_nonneg hz.1, hz64mod]
      · rw [if_neg h32] at h
        contradiction

private theorem lowordZeroExtend32to64 (n : I32) :
    Int64.loword (Wrd.zeroExtendTo 64 n) = n := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.loword, Wrd.zeroExtendTo, Wrd.repr, Wrd.unsigned,
    BitVec.toNat_ofInt]
  have hn : (n.toNat : Int) < ((2 ^ 32 : Nat) : Int) := Int.ofNat_lt.mpr n.isLt
  have hn64 : (n.toNat : Int) < ((2 ^ 64 : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.lt_trans n.isLt (by decide))
  rw [Int.emod_eq_of_lt (Int.ofNat_nonneg _) hn64,
    Int.toNat_of_nonneg (Int.ofNat_nonneg _),
    Int.emod_eq_of_lt (Int.ofNat_nonneg _) hn]
  exact Int.toNat_natCast n.toNat

private theorem evalIntuoffloat : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.intuoffloat .Ointuoffloat := by
  intro le arg value result harg hsem
  cases value with
  | Vfloat f =>
      cases ht : Float.to_intu f with
      | none => simp [Cminor.eval_unop, Values.Val.intuoffloat, ht] at hsem
      | some n =>
          simp [Cminor.eval_unop, Values.Val.intuoffloat, ht] at hsem
          subst result
          let wide : Values.val := .Vlong (Wrd.zeroExtendTo 64 n)
          have hlong : eval_expr S ge sp env m le (.Eop .Olongoffloat (SelectOp.one arg)) wide :=
            evalOp1 le .Olongoffloat arg (.Vfloat f) wide harg (by
              change Coqlib.option_map Values.val.Vlong (Float.to_long f) = some wide
              rw [toLongOfToIntu ht]
              rfl)
          have hlow : eval_expr S ge sp env m le
              (.Eop .Olowlong (SelectOp.one (.Eop .Olongoffloat (SelectOp.one arg)))) (.Vint n) :=
            evalOp1 le .Olowlong (.Eop .Olongoffloat (SelectOp.one arg)) wide (.Vint n) hlong (by
              change some (Values.Val.loword wide) = some (.Vint n)
              simp [wide, Values.Val.loword, lowordZeroExtend32to64])
          simpa [SelectOp.intuoffloat, CompCert.Archi.splitlong, CompCert.Archi.ptr64] using
            ⟨Values.val.Vint n, hlow, Values.Val.lessdef_refl _⟩
  | _ => simp [Cminor.eval_unop, Values.Val.intuoffloat] at hsem

private theorem evalIntuofsingle : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.intuofsingle .Ointuofsingle := by
  intro le arg value result harg hsem
  cases value with
  | Vsingle f =>
      have hfloat : eval_expr S ge sp env m le (SelectOp.floatofsingle arg)
          (.Vfloat (Float.of_single f)) :=
        evalOp1 le .Ofloatofsingle arg (.Vsingle f) _ harg rfl
      have hsem' : Cminor.eval_unop .Ointuoffloat (.Vfloat (Float.of_single f)) =
          some result := by
        exact hsem
      simpa only [SelectOp.intuofsingle] using evalIntuoffloat hfloat hsem'
  | _ => simp [Cminor.eval_unop, Values.Val.intuofsingle] at hsem

private theorem compfSem (c : Comparison) {x y z : Values.val}
    (h : Cminor.eval_binop (.Ocmpf c) x y m = some z) :
    Op.eval_operation ge sp (.Ocmp (.Ccompf c)) [x, y] m = some z := by
  exact h

private theorem compfsSem (c : Comparison) {x y z : Values.val}
    (h : Cminor.eval_binop (.Ocmpfs c) x y m = some z) :
    Op.eval_operation ge sp (.Ocmp (.Ccompfs c)) [x, y] m = some z := by
  exact h

private theorem evalCompf (c : Comparison) :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (SelectOp.compf c) (.Ocmpf c) := by
  intro le a x b y z ha hb hsrc
  exact evalDirectBinary (.Ocmpf c) (.Ocmp (.Ccompf c)) (compfSem c) ha hb hsrc

private theorem evalCompfs (c : Comparison) :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (SelectOp.compfs c) (.Ocmpfs c) := by
  intro le a x b y z ha hb hsrc
  exact evalDirectBinary (.Ocmpfs c) (.Ocmp (.Ccompfs c)) (compfsSem c) ha hb hsrc

end CompCert.SelectOpproof.Old

/-! Correctness of x86-64 32-bit shift and bitwise smart constructors. -/

namespace CompCert.SelectOpproof.Old.ShiftBitwise

open CompCert.CminorSel
open CompCert.SelectOpproof.Old

variable {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env} {m : Mem.mem}

private theorem evalOp0 (le : letenv) (op : Op.operation) (value : Values.val)
    (hop : Op.eval_operation ge sp op [] m = some value) :
    eval_expr S ge sp env m le (.Eop op .Enil) value :=
  .eval_Eop le op .Enil [] value (.eval_Enil le) hop

private theorem evalOp1 (le : letenv) (op : Op.operation) (arg : expr)
    (argValue value : Values.val) (harg : eval_expr S ge sp env m le arg argValue)
    (hop : Op.eval_operation ge sp op [argValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (SelectOp.one arg)) value :=
  .eval_Eop le op _ [argValue] value
    (.eval_Econs le arg .Enil argValue [] harg (.eval_Enil le)) hop

private theorem evalOp2 (le : letenv) (op : Op.operation) (left right : expr)
    (leftValue rightValue value : Values.val)
    (hleft : eval_expr S ge sp env m le left leftValue)
    (hright : eval_expr S ge sp env m le right rightValue)
    (hop : Op.eval_operation ge sp op [leftValue, rightValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (SelectOp.two left right)) value :=
  .eval_Eop le op _ [leftValue, rightValue] value
    (.eval_Econs le left _ leftValue [rightValue] hleft
      (.eval_Econs le right .Enil rightValue [] hright (.eval_Enil le))) hop

private theorem evalIntconst (le : letenv) (n : I32) :
    eval_expr S ge sp env m le (.Eop (.Ointconst n) .Enil) (.Vint n) :=
  evalOp0 le (.Ointconst n) (.Vint n) rfl

private theorem evalIntconstInv {le : letenv} {n : I32} {value : Values.val}
    (h : eval_expr S ge sp env m le (.Eop (.Ointconst n) .Enil) value) :
    value = .Vint n := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs
      exact (Option.some.inj hop).symm

private theorem evalOp1Inv {le : letenv} {op : Op.operation} {arg : expr} {value : Values.val}
    (h : eval_expr S ge sp env m le (.Eop op (SelectOp.one arg)) value) :
    ∃ argValue, eval_expr S ge sp env m le arg argValue ∧
      Op.eval_operation ge sp op [argValue] m = some value := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs with
      | eval_Econs _ _ _ argValue values harg htail =>
          cases htail
          exact ⟨argValue, harg, hop⟩

private theorem sourceIntBin {op : Cminor.binary_operation}
    {g : Values.val → Values.val → Values.val}
    {left right result : Values.val}
    (hop : Cminor.eval_binop op left right m = some result)
    (hop' : Cminor.eval_binop op left right m = some (g left right)) :
    result = g left right := by
  have hr : result = g left right :=
    Option.some.inj (hop.symm.trans hop')
  rw [hr]

private theorem andZeroLessdef (value : Values.val) :
    Values.Val.lessdef (Values.Val.and value (.Vint 0)) (.Vint 0) := by
  cases value <;> try exact .lessdef_undef _
  case Vint x =>
    change Values.Val.lessdef (.Vint (Wrd.and x 0)) (.Vint 0)
    rw [show Wrd.and x 0 = 0 by exact BitVec.and_zero]
    exact .lessdef_refl _

private theorem andMoneLessdef (value : Values.val) :
    Values.Val.lessdef (Values.Val.and value (.Vint Wrd.mone)) value := by
  cases value <;> try exact .lessdef_undef _
  case Vint x =>
    change Values.Val.lessdef (.Vint (Wrd.and x Wrd.mone)) (.Vint x)
    rw [show Wrd.and x Wrd.mone = x by exact BitVec.and_allOnes]
    exact .lessdef_refl _

private theorem evalAndimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.andimm n arg) result ∧
      Values.Val.lessdef (Values.Val.and value (.Vint n)) result := by
  fun_cases SelectOp.andimm n arg
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    exact ⟨.Vint 0, evalIntconst le 0, andZeroLessdef value⟩
  case case2 _ hmone =>
    have hn : n = Wrd.mone := beq_iff_eq.mp hmone
    subst n
    exact ⟨value, harg, andMoneLessdef value⟩
  case case3 constant =>
    have hv := evalIntconstInv harg
    subst value
    refine ⟨.Vint (Wrd.and n constant), evalIntconst le _, ?_⟩
    change Values.Val.lessdef (.Vint (Wrd.and constant n)) (.Vint (Wrd.and n constant))
    rw [show Wrd.and constant n = Wrd.and n constant by exact BitVec.and_comm _ _]
    exact .lessdef_refl _
  case case4 immediate term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1Inv harg
    have hv : value = Values.Val.and termValue (.Vint immediate) :=
      (Option.some.inj hop).symm
    subst value
    have hassoc : Values.Val.and
        (Values.Val.and termValue (.Vint immediate)) (.Vint n) =
        Values.Val.and termValue (.Vint (Wrd.and n immediate)) := by
      cases termValue <;> simp [Values.Val.and, Wrd.and]
      ac_rfl
    rw [hassoc]
    exact ⟨_, evalOp1 le (.Oandimm (Wrd.and n immediate)) term termValue _
      hterm rfl, .lessdef_refl _⟩
  case case5 term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1Inv harg
    have hv : value = Values.Val.zero_ext 8 termValue :=
      (Option.some.inj hop).symm
    subst value
    refine ⟨_, evalOp1 le (.Oandimm (Wrd.and n (Wrd.repr 32 255))) term termValue _
      hterm rfl, ?_⟩
    cases termValue <;> try exact .lessdef_refl _
    case Vint x =>
      change Values.Val.lessdef (.Vint (Wrd.and (Wrd.zero_ext 8 x) n))
        (.Vint (Wrd.and x (Wrd.and n (Wrd.repr 32 255))))
      rw [Wrd.andZeroExtMask32 8 (by decide) x n]
      exact .lessdef_refl _
  case case6 term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1Inv harg
    have hv : value = Values.Val.zero_ext 16 termValue :=
      (Option.some.inj hop).symm
    subst value
    refine ⟨_, evalOp1 le (.Oandimm (Wrd.and n (Wrd.repr 32 65535))) term termValue _
      hterm rfl, ?_⟩
    cases termValue <;> try exact .lessdef_refl _
    case Vint x =>
      change Values.Val.lessdef (.Vint (Wrd.and (Wrd.zero_ext 16 x) n))
        (.Vint (Wrd.and x (Wrd.and n (Wrd.repr 32 65535))))
      rw [Wrd.andZeroExtMask32 16 (by decide) x n]
      exact .lessdef_refl _
  case case7 =>
    exact ⟨_, evalOp1 le (.Oandimm n) arg value _ harg rfl, .lessdef_refl _⟩

private theorem andComm (left right : Values.val) :
    Values.Val.and left right = Values.Val.and right left := by
  cases left <;> cases right <;> simp [Values.Val.and, Wrd.and, BitVec.and_comm]

private theorem evalAnd : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.and .Oand := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.and leftValue rightValue :=
    sourceIntBin hsource rfl
  subst result
  fun_cases SelectOp.and left right
  · have hv := evalIntconstInv hleft
    subst leftValue
    rw [andComm]
    exact evalAndimm _ hright
  · have hv := evalIntconstInv hright
    subst rightValue
    exact evalAndimm _ hleft
  · exact ⟨_, evalOp2 le .Oand left right leftValue rightValue _
      hleft hright rfl, .lessdef_refl _⟩

private theorem orZeroLessdef (value : Values.val) :
    Values.Val.lessdef (Values.Val.or value (.Vint 0)) value := by
  cases value <;> try exact .lessdef_undef _
  case Vint x =>
    change Values.Val.lessdef (.Vint (Wrd.or x 0)) (.Vint x)
    rw [show Wrd.or x 0 = x by exact BitVec.or_zero]
    exact .lessdef_refl _

private theorem orMoneLessdef (value : Values.val) :
    Values.Val.lessdef (Values.Val.or value (.Vint Wrd.mone))
      (.Vint Wrd.mone) := by
  cases value <;> try exact .lessdef_undef _
  case Vint x =>
    change Values.Val.lessdef (.Vint (Wrd.or x Wrd.mone)) (.Vint Wrd.mone)
    rw [show Wrd.or x Wrd.mone = Wrd.mone by exact BitVec.or_allOnes]
    exact .lessdef_refl _

private theorem evalOrimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.orimm n arg) result ∧
      Values.Val.lessdef (Values.Val.or value (.Vint n)) result := by
  fun_cases SelectOp.orimm n arg
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    exact ⟨value, harg, orZeroLessdef value⟩
  case case2 _ hmone =>
    have hn : n = Wrd.mone := beq_iff_eq.mp hmone
    subst n
    exact ⟨.Vint Wrd.mone, evalIntconst le Wrd.mone, orMoneLessdef value⟩
  case case3 constant =>
    have hv := evalIntconstInv harg
    subst value
    refine ⟨.Vint (Wrd.or n constant), evalIntconst le _, ?_⟩
    change Values.Val.lessdef (.Vint (Wrd.or constant n)) (.Vint (Wrd.or n constant))
    rw [show Wrd.or constant n = Wrd.or n constant by exact BitVec.or_comm _ _]
    exact .lessdef_refl _
  case case4 immediate term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1Inv harg
    have hv : value = Values.Val.or termValue (.Vint immediate) :=
      (Option.some.inj hop).symm
    subst value
    have hassoc : Values.Val.or
        (Values.Val.or termValue (.Vint immediate)) (.Vint n) =
        Values.Val.or termValue (.Vint (Wrd.or n immediate)) := by
      cases termValue <;> simp [Values.Val.or, Wrd.or]
      ac_rfl
    rw [hassoc]
    exact ⟨_, evalOp1 le (.Oorimm (Wrd.or n immediate)) term termValue _
      hterm rfl, .lessdef_refl _⟩
  case case5 =>
    exact ⟨_, evalOp1 le (.Oorimm n) arg value _ harg rfl, .lessdef_refl _⟩

private theorem orComm (left right : Values.val) :
    Values.Val.or left right = Values.Val.or right left := by
  cases left <;> cases right <;> simp [Values.Val.or, Wrd.or, BitVec.or_comm]

private theorem sameExprPureCorrect {le : letenv} {left right : expr} {x y : Values.val}
    (hsame : SelectOp.same_expr_pure left right = true)
    (hleft : eval_expr S ge sp env m le left x)
    (hright : eval_expr S ge sp env m le right y) : left = right ∧ x = y := by
  cases left <;> cases right <;> simp [SelectOp.same_expr_pure] at hsame
  rename_i left right
  subst right
  cases hleft
  cases hright
  simp_all

private theorem shiftNatLt32 {n : I32}
    (h : Wrd.ltu n (Wrd.iwordsize 32) = true) : n.toNat < 32 := by
  have hs : (Wrd.iwordsize 32).toNat = 32 := by decide
  have hi : (n.toNat : Int) < 32 := by
    simpa [Wrd.ltu, Wrd.unsigned, hs] using h
  omega

private theorem orRotate32 (left right x : I32)
    (hl : Wrd.ltu left (Wrd.iwordsize 32) = true)
    (hr : Wrd.ltu right (Wrd.iwordsize 32) = true)
    (hsum : left + right = Wrd.iwordsize 32) :
    Wrd.or (Wrd.shl x left) (Wrd.shru x right) = Wrd.ror x right := by
  have hlNat := shiftNatLt32 hl
  have hrNat := shiftNatLt32 hr
  have hi : (Wrd.iwordsize 32).toNat = 32 := by decide
  have hsumNat : left.toNat + right.toNat = 32 := by
    have h := congrArg BitVec.toNat hsum
    simp only [BitVec.toNat_add] at h
    rw [hi] at h
    have hlt : left.toNat + right.toNat < 2 ^ 32 := by omega
    simpa [Nat.mod_eq_of_lt hlt] using h
  have hrpos : right.toNat ≠ 0 := by omega
  unfold Wrd.or Wrd.shl Wrd.shru Wrd.ror
  rw [if_neg (by omega : ¬ left.toNat ≥ 32),
    if_neg (by omega : ¬ right.toNat ≥ 32),
    if_neg (by decide : ¬ (32 == 0) = true), Nat.mod_eq_of_lt hrNat,
    if_neg (by simpa [beq_iff_eq] using hrpos)]
  rw [show 32 - right.toNat = left.toNat by omega]
  exact BitVec.or_comm _ _

private theorem evalOrRotate {le : letenv} {left right : I32}
    {leftExpr rightExpr : expr} {leftValue rightValue : Values.val}
    (hsum : left + right = Wrd.iwordsize 32)
    (hsame : SelectOp.same_expr_pure leftExpr rightExpr = true)
    (hleft : eval_expr S ge sp env m le
      (.Eop (.Oshlimm left) (SelectOp.one leftExpr)) leftValue)
    (hright : eval_expr S ge sp env m le
      (.Eop (.Oshruimm right) (SelectOp.one rightExpr)) rightValue) :
    ∃ result, eval_expr S ge sp env m le (.Eop (.Ororimm right) (SelectOp.one leftExpr)) result ∧
      Values.Val.lessdef (Values.Val.or leftValue rightValue) result := by
  obtain ⟨x, hxexpr, hx⟩ := evalOp1Inv hleft
  obtain ⟨y, hyexpr, hy⟩ := evalOp1Inv hright
  obtain ⟨rfl, hxy⟩ := sameExprPureCorrect hsame hxexpr hyexpr
  subst y
  have hlv : leftValue = Values.Val.shl x (.Vint left) :=
    (Option.some.inj hx).symm
  have hrv : rightValue = Values.Val.shru x (.Vint right) :=
    (Option.some.inj hy).symm
  subst leftValue
  subst rightValue
  refine ⟨Values.Val.ror x (.Vint right),
    evalOp1 le (.Ororimm right) leftExpr x _ hxexpr rfl, ?_⟩
  cases x with
  | Vint n =>
      by_cases hl : Wrd.ltu left (Wrd.iwordsize 32) = true
      · have hl' : Wrd.ltu left (Wrd.repr 32 32) = true := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using hl
        by_cases hr : Wrd.ltu right (Wrd.iwordsize 32) = true
        ·
          have hr' : Wrd.ltu right (Wrd.repr 32 32) = true := by
            simpa [Wrd.iwordsize, Wrd.zwordsize] using hr
          simp only [Values.Val.shl, Values.Val.shru, Int.ltu, iwordsize_eq, Int.shl, Int.shru, Values.Val.or, Values.Val.ror, Int.or, Int.ror, hl', hr', if_true]
          rw [orRotate32 left right n hl hr hsum]
          exact .lessdef_refl _
        · have hr' : Wrd.ltu right (Wrd.repr 32 32) ≠ true := by
            simpa [Wrd.iwordsize, Wrd.zwordsize] using hr
          simp only [Values.Val.shl, Values.Val.shru, Int.ltu, iwordsize_eq, Int.shl, Int.shru, hl', hr', if_true,
            Values.Val.or, Values.Val.ror, Int.or, Int.ror]
          exact .lessdef_undef _
      · have hl' : Wrd.ltu left (Wrd.repr 32 32) ≠ true := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using hl
        simp only [Values.Val.shl, Values.Val.shru, Int.ltu, iwordsize_eq, Int.shl, Int.shru, hl', Values.Val.or, Values.Val.ror, Int.or, Int.ror]
        exact .lessdef_undef _
  | Vundef => exact .lessdef_refl _
  | Vlong x => exact .lessdef_refl _
  | Vfloat x => exact .lessdef_refl _
  | Vsingle x => exact .lessdef_refl _
  | Vptr b ofs => exact .lessdef_refl _

private theorem addSubEq32 (left right : I32)
    (hsum : left + right = Wrd.iwordsize 32) :
    Wrd.sub (Wrd.iwordsize 32) left = right := by
  rw [← hsum]
  unfold Wrd.sub
  rw [BitVec.add_comm]
  exact BitVec.add_sub_cancel right left

private theorem evalOrShld {le : letenv} {left right : I32}
    {leftExpr rightExpr : expr} {leftValue rightValue : Values.val}
    (hsum : left + right = Wrd.iwordsize 32)
    (hleft : eval_expr S ge sp env m le
      (.Eop (.Oshlimm left) (SelectOp.one leftExpr)) leftValue)
    (hright : eval_expr S ge sp env m le
      (.Eop (.Oshruimm right) (SelectOp.one rightExpr)) rightValue) :
    ∃ result, eval_expr S ge sp env m le
        (.Eop (.Oshldimm left) (SelectOp.two leftExpr rightExpr)) result ∧
      Values.Val.lessdef (Values.Val.or leftValue rightValue) result := by
  obtain ⟨x, hxexpr, hx⟩ := evalOp1Inv hleft
  obtain ⟨y, hyexpr, hy⟩ := evalOp1Inv hright
  have hlv : leftValue = Values.Val.shl x (.Vint left) :=
    (Option.some.inj hx).symm
  have hrv : rightValue = Values.Val.shru y (.Vint right) :=
    (Option.some.inj hy).symm
  subst leftValue
  subst rightValue
  rw [← addSubEq32 left right hsum]
  exact ⟨_, evalOp2 le (.Oshldimm left) leftExpr rightExpr x y _
    hxexpr hyexpr rfl, .lessdef_refl _⟩

private theorem evalOr : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.or .Oor := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.or leftValue rightValue :=
    sourceIntBin hsource rfl
  subst result
  fun_cases SelectOp.or left right
  · have hv := evalIntconstInv hleft
    subst leftValue
    rw [orComm]
    exact evalOrimm _ hright
  · have hv := evalIntconstInv hright
    subst rightValue
    exact evalOrimm _ hleft
  · rename_i n1 t1 n2 t2 hsum hsame
    exact evalOrRotate (beq_iff_eq.mp hsum) hsame hleft hright
  · rename_i n1 t1 n2 t2 hsum hsame
    exact evalOrShld (beq_iff_eq.mp hsum) hleft hright
  · exact ⟨_, evalOp2 le .Oor _ _ leftValue rightValue _ hleft hright rfl, .lessdef_refl _⟩
  · rename_i n2 t2 n1 t1 hsum hsame
    rw [orComm]
    exact evalOrRotate (beq_iff_eq.mp hsum) hsame hright hleft
  · rename_i n2 t2 n1 t1 hsum hsame
    rw [orComm]
    exact evalOrShld (beq_iff_eq.mp hsum) hright hleft
  · exact ⟨_, evalOp2 le .Oor _ _ leftValue rightValue _ hleft hright rfl, .lessdef_refl _⟩
  · exact ⟨_, evalOp2 le .Oor left right leftValue rightValue _
      hleft hright rfl, .lessdef_refl _⟩

private theorem xorZeroLessdef (value : Values.val) :
    Values.Val.lessdef (Values.Val.xor value (.Vint 0)) value := by
  cases value <;> try exact .lessdef_undef _
  case Vint x =>
    change Values.Val.lessdef (.Vint (Wrd.xor x 0)) (.Vint x)
    rw [show Wrd.xor x 0 = x by exact BitVec.xor_zero]
    exact .lessdef_refl _

private theorem evalXorimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.xorimm n arg) result ∧
      Values.Val.lessdef (Values.Val.xor value (.Vint n)) result := by
  fun_cases SelectOp.xorimm n arg
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    exact ⟨value, harg, xorZeroLessdef value⟩
  case case2 constant =>
    have hv := evalIntconstInv harg
    subst value
    refine ⟨.Vint (Wrd.xor n constant), evalIntconst le _, ?_⟩
    change Values.Val.lessdef (.Vint (Wrd.xor constant n)) (.Vint (Wrd.xor n constant))
    rw [show Wrd.xor constant n = Wrd.xor n constant by exact BitVec.xor_comm _ _]
    exact .lessdef_refl _
  case case3 immediate term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1Inv harg
    have hv : value = Values.Val.xor termValue (.Vint immediate) :=
      (Option.some.inj hop).symm
    subst value
    have hassoc : Values.Val.xor
        (Values.Val.xor termValue (.Vint immediate)) (.Vint n) =
        Values.Val.xor termValue (.Vint (Wrd.xor n immediate)) := by
      cases termValue <;> simp [Values.Val.xor, Wrd.xor]
      ac_rfl
    rw [hassoc]
    exact ⟨_, evalOp1 le (.Oxorimm (Wrd.xor n immediate)) term termValue _
      hterm rfl, .lessdef_refl _⟩
  case case4 term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1Inv harg
    have hv : value = Values.Val.notint termValue :=
      (Option.some.inj hop).symm
    subst value
    refine ⟨_, evalOp1 le (.Oxorimm (Wrd.not n)) term termValue _ hterm rfl, ?_⟩
    cases termValue <;> try exact .lessdef_refl _
    case Vint x =>
      change Values.Val.lessdef (.Vint (Wrd.xor (Wrd.not x) n))
        (.Vint (Wrd.xor x (Wrd.not n)))
      have heq : Wrd.xor (Wrd.not x) n = Wrd.xor x (Wrd.not n) := by
        unfold Wrd.not Wrd.xor
        ac_rfl
      rw [heq]
      exact .lessdef_refl _
  case case5 =>
    exact ⟨_, evalOp1 le (.Oxorimm n) arg value _ harg rfl, .lessdef_refl _⟩

private theorem xorComm (left right : Values.val) :
    Values.Val.xor left right = Values.Val.xor right left := by
  cases left <;> cases right <;> simp [Values.Val.xor, Wrd.xor, BitVec.xor_comm]

private theorem evalXor : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.xor .Oxor := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.xor leftValue rightValue :=
    sourceIntBin hsource rfl
  subst result
  fun_cases SelectOp.xor left right
  · have hv := evalIntconstInv hleft
    subst leftValue
    rw [xorComm]
    exact evalXorimm _ hright
  · have hv := evalIntconstInv hright
    subst rightValue
    exact evalXorimm _ hleft
  · exact ⟨_, evalOp2 le .Oxor left right leftValue rightValue _
      hleft hright rfl, .lessdef_refl _⟩

private theorem shruCompose32 (x amount n : I32)
    (ha : Wrd.ltu amount (Wrd.iwordsize 32) = true)
    (hn : Wrd.ltu n (Wrd.iwordsize 32) = true)
    (hs : Wrd.ltu (n + amount) (Wrd.iwordsize 32) = true) :
    Wrd.shru (Wrd.shru x amount) n = Wrd.shru x (n + amount) := by
  have haNat := shiftNatLt32 ha
  have hnNat := shiftNatLt32 hn
  have hsNat := shiftNatLt32 hs
  have hsum : (n + amount).toNat = amount.toNat + n.toNat := by
    simp only [BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.add_comm _ _
  unfold Wrd.shru
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hsum]
  exact (BitVec.shiftRight_add _ _ _).symm

private theorem shrCompose32 (x amount n : I32)
    (ha : Wrd.ltu amount (Wrd.iwordsize 32) = true)
    (hn : Wrd.ltu n (Wrd.iwordsize 32) = true)
    (hs : Wrd.ltu (n + amount) (Wrd.iwordsize 32) = true) :
    Wrd.shr (Wrd.shr x amount) n = Wrd.shr x (n + amount) := by
  have haNat := shiftNatLt32 ha
  have hnNat := shiftNatLt32 hn
  have hsNat := shiftNatLt32 hs
  have hsum : (n + amount).toNat = amount.toNat + n.toNat := by
    simp only [BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.add_comm _ _
  unfold Wrd.shr
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hsum]
  exact BitVec.sshiftRight_add.symm

private theorem shlCompose32 (x amount n : I32)
    (ha : Wrd.ltu amount (Wrd.iwordsize 32) = true)
    (hn : Wrd.ltu n (Wrd.iwordsize 32) = true)
    (hs : Wrd.ltu (n + amount) (Wrd.iwordsize 32) = true) :
    Wrd.shl (Wrd.shl x amount) n = Wrd.shl x (n + amount) := by
  have haNat := shiftNatLt32 ha
  have hnNat := shiftNatLt32 hn
  have hsNat := shiftNatLt32 hs
  have hsum : (n + amount).toNat = amount.toNat + n.toNat := by
    simp only [BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.add_comm _ _
  unfold Wrd.shl
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hsum]
  exact (BitVec.shiftLeft_add _ _ _).symm

private theorem mulShiftOne32 (x n : I32)
    (hn : Wrd.ltu n (Wrd.iwordsize 32) = true) :
    Wrd.mul x (Wrd.repr 32 (Wrd.unsigned (Wrd.shl (1 : I32) n))) = Wrd.shl x n := by
  have hk := shiftNatLt32 hn
  have hr : Wrd.repr 32 (Wrd.unsigned (Wrd.shl 1 n)) = Wrd.shl 1 n := by
    apply BitVec.eq_of_toNat_eq
    simp [Wrd.repr, Wrd.unsigned]
  rw [hr]
  unfold Wrd.mul Wrd.shl
  rw [if_neg (by omega), if_neg (by omega)]
  exact BitVec.mul_twoPow_eq_shiftLeft x _

private theorem shiftedAddress32 (x : I32) (ofs : Int) (n : I32)
    (hn : Wrd.ltu n (Wrd.iwordsize 32) = true) :
    Values.Val.shl (Values.Val.add (.Vint x) (.Vint (Wrd.repr 32 ofs))) (.Vint n) =
      Values.Val.add
        (Values.Val.mul (.Vint x)
          (.Vint (Wrd.repr 32 (Wrd.unsigned (Wrd.shl 1 n)))))
        (.Vint (Wrd.repr 32 (Wrd.unsigned (Wrd.shl (Wrd.repr 32 ofs) n)))) := by
  have hn' : Wrd.ltu n (Wrd.repr 32 32) = true := by
    simpa [Wrd.iwordsize, Wrd.zwordsize] using hn
  simp only [Values.Val.add, Values.Val.mul, Int.mul, Values.Val.shl, Int.ltu, iwordsize_eq, Int.shl, hn', if_true]
  rw [mulShiftOne32 x n hn]
  change Values.val.Vint (Wrd.shl (x + Wrd.repr 32 ofs) n) =
    Values.val.Vint (Wrd.shl x n + Wrd.repr 32 (Wrd.unsigned (Wrd.shl (Wrd.repr 32 ofs) n)))
  have hr : Wrd.repr 32 (Wrd.unsigned (Wrd.shl (Wrd.repr 32 ofs) n)) =
      Wrd.shl (Wrd.repr 32 ofs) n := by
    apply BitVec.eq_of_toNat_eq
    simp [Wrd.repr, Wrd.unsigned]
  rw [hr]
  have hk := shiftNatLt32 hn
  unfold Wrd.shl
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact congrArg Values.val.Vint BitVec.shiftLeft_add_distrib

private theorem evalLeaIndexedInv {le : letenv} {ofs : Int} {arg : expr} {value : Values.val}
    (h : eval_expr S ge sp env m le (.Eop (.Olea (.Aindexed ofs)) (SelectOp.one arg)) value) :
    ∃ argValue, eval_expr S ge sp env m le arg argValue ∧
      value = Values.Val.add argValue (.Vint (Wrd.repr 32 ofs)) := by
  obtain ⟨argValue, harg, hop⟩ := evalOp1Inv h
  exact ⟨argValue, harg, (Option.some.inj hop).symm⟩

private theorem evalScaledShift {le : letenv} {arg : expr} {value : Values.val}
    (ofs : Int) (n : I32) (hn : Wrd.ltu n (Wrd.iwordsize 32) = true)
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le
        (.Eop (.Olea (.Ascaled (Wrd.unsigned (Wrd.shl 1 n))
          (Wrd.unsigned (Wrd.shl (Wrd.repr 32 ofs) n)))) (SelectOp.one arg)) result ∧
      Values.Val.lessdef
        (Values.Val.shl (Values.Val.add value (.Vint (Wrd.repr 32 ofs))) (.Vint n)) result := by
  cases value with
  | Vint x =>
      let result := Values.Val.add
        (Values.Val.mul (.Vint x)
          (.Vint (Wrd.repr 32 (Wrd.unsigned (Wrd.shl 1 n)))))
        (.Vint (Wrd.repr 32 (Wrd.unsigned (Wrd.shl (Wrd.repr 32 ofs) n))))
      refine ⟨result, evalOp1 le _ arg (.Vint x) result harg rfl, ?_⟩
      rw [shiftedAddress32 x ofs n hn]
      exact .lessdef_refl _
  | Vundef => exact ⟨.Vundef, evalOp1 le _ arg .Vundef .Vundef harg rfl, .lessdef_refl _⟩
  | Vlong x => exact ⟨.Vundef, evalOp1 le _ arg (.Vlong x) .Vundef harg rfl, .lessdef_refl _⟩
  | Vfloat x => exact ⟨.Vundef, evalOp1 le _ arg (.Vfloat x) .Vundef harg rfl, .lessdef_refl _⟩
  | Vsingle x => exact ⟨.Vundef, evalOp1 le _ arg (.Vsingle x) .Vundef harg rfl, .lessdef_refl _⟩
  | Vptr b ofs' => exact ⟨.Vundef, evalOp1 le _ arg (.Vptr b ofs') .Vundef harg rfl, .lessdef_undef _⟩

private theorem intShiftZeroLessdef (g : Values.val → Values.val → Values.val)
    (f : I32 → I32 → I32)
    (hg : ∀ value, g value (.Vint 0) = match value with | .Vint x => .Vint (f x 0) | _ => .Vundef)
    (hf : ∀ x, f x 0 = x) (value : Values.val) :
    Values.Val.lessdef (g value (.Vint 0)) value := by
  rw [hg]
  cases value <;> try exact .lessdef_undef _
  case Vint x =>
    change Values.Val.lessdef (.Vint (f x 0)) (.Vint x)
    rw [hf]
    exact .lessdef_refl _

private theorem evalScaledZeroShift {le : letenv} {arg : expr} {value : Values.val}
    (n : I32) (hn : Wrd.ltu n (Wrd.iwordsize 32) = true)
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le
        (.Eop (.Olea (.Ascaled (Wrd.unsigned (Wrd.shl 1 n)) 0)) (SelectOp.one arg)) result ∧
      Values.Val.lessdef (Values.Val.shl value (.Vint n)) result := by
  cases value with
  | Vint x =>
      let result := Values.Val.add
        (Values.Val.mul (.Vint x)
          (.Vint (Wrd.repr 32 (Wrd.unsigned (Wrd.shl 1 n))))) (.Vint 0)
      refine ⟨result, evalOp1 le _ arg (.Vint x) result harg rfl, ?_⟩
      have hn' : Wrd.ltu n (Wrd.repr 32 32) = true := by
        simpa [Wrd.iwordsize, Wrd.zwordsize] using hn
      dsimp [result]
      simp only [Values.Val.shl, Int.ltu, iwordsize_eq, Int.shl, hn', if_true, Values.Val.add, Values.Val.mul, Int.mul]
      change Values.Val.lessdef (.Vint (Wrd.shl x n))
        (.Vint (Wrd.mul x (Wrd.repr 32 (Wrd.unsigned (Wrd.shl (1 : I32) n))) + 0))
      have heq : Wrd.mul x
          (Wrd.repr 32 (Wrd.unsigned (Wrd.shl (1 : I32) n))) + 0 = Wrd.shl x n := by
        exact (BitVec.add_zero _).trans (mulShiftOne32 x n hn)
      rw [heq]
      exact .lessdef_refl _
  | Vundef => exact ⟨.Vundef, evalOp1 le _ arg .Vundef .Vundef harg rfl, .lessdef_refl _⟩
  | Vlong x => exact ⟨.Vundef, evalOp1 le _ arg (.Vlong x) .Vundef harg rfl, .lessdef_refl _⟩
  | Vfloat x => exact ⟨.Vundef, evalOp1 le _ arg (.Vfloat x) .Vundef harg rfl, .lessdef_refl _⟩
  | Vsingle x => exact ⟨.Vundef, evalOp1 le _ arg (.Vsingle x) .Vundef harg rfl, .lessdef_refl _⟩
  | Vptr b ofs => exact ⟨.Vundef, evalOp1 le _ arg (.Vptr b ofs) .Vundef harg rfl, .lessdef_undef _⟩

private theorem evalShlimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.shlimm arg n) result ∧
      Values.Val.lessdef (Values.Val.shl value (.Vint n)) result := by
  fun_cases SelectOp.shlimm arg n
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    exact ⟨value, harg, intShiftZeroLessdef Values.Val.shl Wrd.shl
      (fun v => by cases v <;> rfl) (by
      intro x; simp [Wrd.shl]) value⟩
  case case2 _ hlarge =>
    exact ⟨_, evalOp2 le .Oshl arg (.Eop (.Ointconst n) .Enil)
      value (.Vint n) _ harg (evalIntconst le n) rfl, .lessdef_refl _⟩
  case case3 constant =>
    have hv := evalIntconstInv harg
    subst value
    have hn : Wrd.ltu n (Wrd.iwordsize 32) = true := by
      cases hb : Wrd.ltu n (Wrd.iwordsize 32) <;> simp_all
    have hn' : Wrd.ltu n (Wrd.repr 32 32) = true := by
      simpa [Wrd.iwordsize, Wrd.zwordsize] using hn
    refine ⟨.Vint (Wrd.shl constant n), evalIntconst le _, ?_⟩
    simp only [Values.Val.shl, Int.ltu, iwordsize_eq, Int.shl, hn', if_true]
    exact .lessdef_refl _
  case case4 amount term hsum =>
    obtain ⟨v, hterm, hop⟩ := evalOp1Inv harg
    have hv : value = Values.Val.shl v (.Vint amount) :=
      (Option.some.inj hop).symm
    subst value
    have hn : Wrd.ltu n (Wrd.iwordsize 32) = true := by
      cases hb : Wrd.ltu n (Wrd.iwordsize 32) <;> simp_all
    refine ⟨Values.Val.shl v (.Vint (n + amount)),
      evalOp1 le (.Oshlimm (n + amount)) term v _ hterm rfl, ?_⟩
    cases v <;> try exact .lessdef_undef _
    case Vint x =>
      cases ha : Wrd.ltu amount (Wrd.iwordsize 32)
      · have ha' : Wrd.ltu amount (Wrd.repr 32 32) = false := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using ha
        simp only [Values.Val.shl, Int.ltu, iwordsize_eq, Int.shl, ha']
        exact .lessdef_undef _
      · have ha' : Wrd.ltu amount (Wrd.repr 32 32) = true := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using ha
        have hn' : Wrd.ltu n (Wrd.repr 32 32) = true := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using hn
        have hs' : Wrd.ltu (n + amount) (Wrd.repr 32 32) = true := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using hsum
        simp only [Values.Val.shl, Int.ltu, iwordsize_eq, Int.shl, ha', hn', hs', if_true]
        rw [shlCompose32 x amount n ha hn hsum]
        exact .lessdef_refl _
  case case5 amount term hsum =>
    exact ⟨_, evalOp1 le (.Oshlimm n) _ value _ harg rfl, .lessdef_refl _⟩
  case case6 ofs term hscale =>
    obtain ⟨v, hterm, hv⟩ := evalLeaIndexedInv harg
    subst value
    have hn : Wrd.ltu n (Wrd.iwordsize 32) = true := by
      cases hb : Wrd.ltu n (Wrd.iwordsize 32) <;> simp_all
    exact evalScaledShift ofs n hn hterm
  case case7 ofs term hscale =>
    exact ⟨_, evalOp1 le (.Oshlimm n) _ value _ harg rfl, .lessdef_refl _⟩
  case case8 hscale =>
    have hn : Wrd.ltu n (Wrd.iwordsize 32) = true := by
      cases hb : Wrd.ltu n (Wrd.iwordsize 32) <;> simp_all
    exact evalScaledZeroShift n hn harg
  case case9 hscale =>
    exact ⟨_, evalOp1 le (.Oshlimm n) arg value _ harg rfl, .lessdef_refl _⟩

private theorem evalShruimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.shruimm arg n) result ∧
      Values.Val.lessdef (Values.Val.shru value (.Vint n)) result := by
  fun_cases SelectOp.shruimm arg n
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    exact ⟨value, harg, intShiftZeroLessdef Values.Val.shru Wrd.shru
      (fun v => by cases v <;> rfl) (by
      intro x; simp [Wrd.shru]) value⟩
  case case2 _ hlarge =>
    exact ⟨_, evalOp2 le .Oshru arg (.Eop (.Ointconst n) .Enil)
      value (.Vint n) _ harg (evalIntconst le n) rfl, .lessdef_refl _⟩
  case case3 constant =>
    have hv := evalIntconstInv harg
    subst value
    have hn : Wrd.ltu n (Wrd.iwordsize 32) = true := by
      cases hb : Wrd.ltu n (Wrd.iwordsize 32) <;> simp_all
    have hn' : Wrd.ltu n (Wrd.repr 32 32) = true := by
      simpa [Wrd.iwordsize, Wrd.zwordsize] using hn
    refine ⟨.Vint (Wrd.shru constant n), evalIntconst le _, ?_⟩
    simp only [Values.Val.shru, Int.ltu, iwordsize_eq, Int.shru, hn', if_true]
    exact .lessdef_refl _
  case case4 amount term hsum =>
    obtain ⟨v, hterm, hop⟩ := evalOp1Inv harg
    have hv : value = Values.Val.shru v (.Vint amount) :=
      (Option.some.inj hop).symm
    subst value
    have hn : Wrd.ltu n (Wrd.iwordsize 32) = true := by
      cases hb : Wrd.ltu n (Wrd.iwordsize 32) <;> simp_all
    refine ⟨Values.Val.shru v (.Vint (n + amount)),
      evalOp1 le (.Oshruimm (n + amount)) term v _ hterm rfl, ?_⟩
    cases v <;> try exact .lessdef_undef _
    case Vint x =>
      cases ha : Wrd.ltu amount (Wrd.iwordsize 32)
      · have ha' : Wrd.ltu amount (Wrd.repr 32 32) = false := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using ha
        simp only [Values.Val.shru, Int.ltu, iwordsize_eq, Int.shru, ha']
        exact .lessdef_undef _
      · have ha' : Wrd.ltu amount (Wrd.repr 32 32) = true := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using ha
        have hn' : Wrd.ltu n (Wrd.repr 32 32) = true := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using hn
        have hs' : Wrd.ltu (n + amount) (Wrd.repr 32 32) = true := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using hsum
        simp only [Values.Val.shru, Int.ltu, iwordsize_eq, Int.shru, ha', hn', hs', if_true]
        rw [shruCompose32 x amount n ha hn hsum]
        exact .lessdef_refl _
  case case5 amount term hsum =>
    exact ⟨_, evalOp1 le (.Oshruimm n) _ value _ harg rfl, .lessdef_refl _⟩
  case case6 =>
    exact ⟨_, evalOp1 le (.Oshruimm n) arg value _ harg rfl, .lessdef_refl _⟩

private theorem evalShrimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.shrimm arg n) result ∧
      Values.Val.lessdef (Values.Val.shr value (.Vint n)) result := by
  fun_cases SelectOp.shrimm arg n
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    exact ⟨value, harg, intShiftZeroLessdef Values.Val.shr Wrd.shr
      (fun v => by cases v <;> rfl) (by
      intro x; simp [Wrd.shr]) value⟩
  case case2 _ hlarge =>
    exact ⟨_, evalOp2 le .Oshr arg (.Eop (.Ointconst n) .Enil)
      value (.Vint n) _ harg (evalIntconst le n) rfl, .lessdef_refl _⟩
  case case3 constant =>
    have hv := evalIntconstInv harg
    subst value
    have hn : Wrd.ltu n (Wrd.iwordsize 32) = true := by
      cases hb : Wrd.ltu n (Wrd.iwordsize 32) <;> simp_all
    have hn' : Wrd.ltu n (Wrd.repr 32 32) = true := by
      simpa [Wrd.iwordsize, Wrd.zwordsize] using hn
    refine ⟨.Vint (Wrd.shr constant n), evalIntconst le _, ?_⟩
    simp only [Values.Val.shr, Int.ltu, iwordsize_eq, Int.shr, hn', if_true]
    exact .lessdef_refl _
  case case4 amount term hsum =>
    obtain ⟨v, hterm, hop⟩ := evalOp1Inv harg
    have hv : value = Values.Val.shr v (.Vint amount) :=
      (Option.some.inj hop).symm
    subst value
    have hn : Wrd.ltu n (Wrd.iwordsize 32) = true := by
      cases hb : Wrd.ltu n (Wrd.iwordsize 32) <;> simp_all
    refine ⟨Values.Val.shr v (.Vint (n + amount)),
      evalOp1 le (.Oshrimm (n + amount)) term v _ hterm rfl, ?_⟩
    cases v <;> try exact .lessdef_undef _
    case Vint x =>
      cases ha : Wrd.ltu amount (Wrd.iwordsize 32)
      · have ha' : Wrd.ltu amount (Wrd.repr 32 32) = false := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using ha
        simp only [Values.Val.shr, Int.ltu, iwordsize_eq, Int.shr, ha']
        exact .lessdef_undef _
      · have ha' : Wrd.ltu amount (Wrd.repr 32 32) = true := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using ha
        have hn' : Wrd.ltu n (Wrd.repr 32 32) = true := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using hn
        have hs' : Wrd.ltu (n + amount) (Wrd.repr 32 32) = true := by
          simpa [Wrd.iwordsize, Wrd.zwordsize] using hsum
        simp only [Values.Val.shr, Int.ltu, iwordsize_eq, Int.shr, ha', hn', hs', if_true]
        rw [shrCompose32 x amount n ha hn hsum]
        exact .lessdef_refl _
  case case5 amount term hsum =>
    exact ⟨_, evalOp1 le (.Oshrimm n) _ value _ harg rfl, .lessdef_refl _⟩
  case case6 =>
    exact ⟨_, evalOp1 le (.Oshrimm n) arg value _ harg rfl, .lessdef_refl _⟩

private theorem evalShl : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.shl .Oshl := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.shl leftValue rightValue :=
    (Option.some.inj hsource).symm
  subst result
  fun_cases SelectOp.shl left right
  · have hv := evalIntconstInv hright
    subst rightValue
    exact evalShlimm _ hleft
  · exact ⟨_, evalOp2 le .Oshl left right leftValue rightValue _
      hleft hright rfl, .lessdef_refl _⟩

private theorem evalShr : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.shr .Oshr := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.shr leftValue rightValue :=
    (Option.some.inj hsource).symm
  subst result
  fun_cases SelectOp.shr left right
  · have hv := evalIntconstInv hright
    subst rightValue
    exact evalShrimm _ hleft
  · exact ⟨_, evalOp2 le .Oshr left right leftValue rightValue _
      hleft hright rfl, .lessdef_refl _⟩

private theorem evalShru : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.shru .Oshru := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.shru leftValue rightValue :=
    (Option.some.inj hsource).symm
  subst result
  fun_cases SelectOp.shru left right
  · have hv := evalIntconstInv hright
    subst rightValue
    exact evalShruimm _ hleft
  · exact ⟨_, evalOp2 le .Oshru left right leftValue rightValue _
      hleft hright rfl, .lessdef_refl _⟩

private theorem zeroExtAndMask32 (bits : Int) (hpos : 0 < bits)
    (hbound : bits ≤ 32) (value : Values.val) (n : I32) :
    Values.Val.zero_ext bits
        (Values.Val.and value (.Vint n)) =
      Values.Val.and value
        (.Vint (Wrd.and (Wrd.repr 32 ((2 : Int) ^ bits.toNat - 1)) n)) := by
  cases value <;> try rfl
  case Vint x =>
    change Values.val.Vint (Wrd.zero_ext bits (Wrd.and x n)) =
      Values.val.Vint (Wrd.and x (Wrd.and (Wrd.repr 32 ((2 : Int) ^ bits.toNat - 1)) n))
    have hm := Wrd.andMaskEqZeroExt (Wrd.and x n) bits hpos hbound
    rw [← hm]
    unfold Wrd.and
    ac_rfl

private theorem evalCast8unsigned : UnaryConstructorSound (S := S) (ge := ge)
    (sp := sp) (env := env) (m := m) SelectOp.cast8unsigned .Ocast8unsigned := by
  intro le arg value result harg hsem
  have hresult : result = Values.Val.zero_ext 8 value :=
    (Option.some.inj hsem).symm
  subst result
  fun_cases SelectOp.cast8unsigned arg
  case case1 constant =>
    have hv := evalIntconstInv harg
    subst value
    exact ⟨_, evalIntconst le _, .lessdef_refl _⟩
  case case2 immediate term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1Inv harg
    have hv : value = Values.Val.and termValue (.Vint immediate) :=
      (Option.some.inj hop).symm
    subst value
    have heq : Wrd.and (Wrd.repr 32 255) immediate =
        Wrd.and (Wrd.repr 32 ((2 : Int) ^ (8 : Int).toNat - 1)) immediate := by rfl
    obtain ⟨target, heval, hless⟩ := evalAndimm
      (Wrd.and (Wrd.repr 32 255) immediate) hterm
    refine ⟨target, heval, ?_⟩
    rw [zeroExtAndMask32 8 (by decide) (by decide)]
    simpa only [heq] using hless
  case case3 =>
    exact ⟨_, evalOp1 le .Ocast8unsigned arg value _ harg rfl, .lessdef_refl _⟩

private theorem evalCast16unsigned : UnaryConstructorSound (S := S) (ge := ge)
    (sp := sp) (env := env) (m := m) SelectOp.cast16unsigned .Ocast16unsigned := by
  intro le arg value result harg hsem
  have hresult : result = Values.Val.zero_ext 16 value :=
    (Option.some.inj hsem).symm
  subst result
  fun_cases SelectOp.cast16unsigned arg
  case case1 constant =>
    have hv := evalIntconstInv harg
    subst value
    exact ⟨_, evalIntconst le _, .lessdef_refl _⟩
  case case2 immediate term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1Inv harg
    have hv : value = Values.Val.and termValue (.Vint immediate) :=
      (Option.some.inj hop).symm
    subst value
    have heq : Wrd.and (Wrd.repr 32 65535) immediate =
        Wrd.and (Wrd.repr 32 ((2 : Int) ^ (16 : Int).toNat - 1)) immediate := by rfl
    obtain ⟨target, heval, hless⟩ := evalAndimm
      (Wrd.and (Wrd.repr 32 65535) immediate) hterm
    refine ⟨target, heval, ?_⟩
    rw [zeroExtAndMask32 16 (by decide) (by decide)]
    simpa only [heq] using hless
  case case3 =>
    exact ⟨_, evalOp1 le .Ocast16unsigned arg value _ harg rfl, .lessdef_refl _⟩

end CompCert.SelectOpproof.Old.ShiftBitwise

/-! Correctness of x86-64 32-bit integer smart constructors. -/

namespace CompCert.SelectOpproof.Old

open CompCert.CminorSel

variable {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env} {m : Mem.mem}

private theorem evalOp0Int (le : letenv) (op : Op.operation) (value : Values.val)
    (hop : Op.eval_operation ge sp op [] m = some value) :
    eval_expr S ge sp env m le (.Eop op .Enil) value :=
  .eval_Eop le op .Enil [] value (.eval_Enil le) hop

private theorem evalOp1Int (le : letenv) (op : Op.operation) (arg : expr)
    (argValue value : Values.val) (harg : eval_expr S ge sp env m le arg argValue)
    (hop : Op.eval_operation ge sp op [argValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (SelectOp.one arg)) value :=
  .eval_Eop le op _ [argValue] value
    (.eval_Econs le arg .Enil argValue [] harg (.eval_Enil le)) hop

private theorem evalOp2Int (le : letenv) (op : Op.operation) (left right : expr)
    (leftValue rightValue value : Values.val)
    (hleft : eval_expr S ge sp env m le left leftValue)
    (hright : eval_expr S ge sp env m le right rightValue)
    (hop : Op.eval_operation ge sp op [leftValue, rightValue] m = some value) :
    eval_expr S ge sp env m le (.Eop op (SelectOp.two left right)) value :=
  .eval_Eop le op _ [leftValue, rightValue] value
    (.eval_Econs le left _ leftValue [rightValue] hleft
      (.eval_Econs le right .Enil rightValue [] hright (.eval_Enil le))) hop

private theorem evalOp1InvInt {le : letenv} {op : Op.operation} {arg : expr}
    {value : Values.val} (h : eval_expr S ge sp env m le (.Eop op (SelectOp.one arg)) value) :
    ∃ argValue, eval_expr S ge sp env m le arg argValue ∧
      Op.eval_operation ge sp op [argValue] m = some value := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs with
      | eval_Econs _ _ _ argValue values harg htail =>
          cases htail
          exact ⟨argValue, harg, hop⟩

private theorem evalIntconstInvInt {le : letenv} {n : I32} {value : Values.val}
    (h : eval_expr S ge sp env m le (.Eop (.Ointconst n) .Enil) value) :
    value = .Vint n := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs
      exact (Option.some.inj hop).symm

private theorem notXorInt (value : Values.val) (n : I32) :
    Values.Val.notint (Values.Val.xor value (.Vint n)) =
      Values.Val.xor value (.Vint (Wrd.not n)) := by
  cases value <;> try rfl
  simp only [Values.Val.notint, Int.not, Values.Val.xor, Int.xor]
  congr 1
  unfold Wrd.not Wrd.xor
  ac_rfl

private theorem evalNotint : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.notint .Onotint := by
  intro le arg value result harg hsource
  have hresult : result = Values.Val.notint value :=
    (Option.some.inj hsource).symm.trans (by cases value <;> rfl)
  subst result
  fun_cases SelectOp.notint arg
  case case1 n =>
    have hv := evalIntconstInvInt harg
    subst value
    exact ⟨_, evalOp0Int le (.Ointconst (Wrd.not n)) _ rfl, .lessdef_refl _⟩
  case case2 n term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1InvInt harg
    have hv : value = Values.Val.xor termValue (.Vint n) :=
      (Option.some.inj hop).symm
    subst value
    rw [notXorInt]
    exact ⟨_, evalOp1Int le (.Oxorimm (Wrd.not n)) term termValue _ hterm rfl, .lessdef_refl _⟩
  case case3 =>
    exact ⟨_, evalOp1Int le .Onot arg value _ harg rfl, .lessdef_refl _⟩

private theorem evalNegint : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.negint .Onegint := by
  intro le arg value result harg hsource
  have hresult : result = Values.Val.neg value :=
    (Option.some.inj hsource).symm.trans (by cases value <;> rfl)
  subst result
  fun_cases SelectOp.negint arg
  case case1 n =>
    have hv := evalIntconstInvInt harg
    subst value
    exact ⟨_, evalOp0Int le (.Ointconst (Wrd.neg n)) _ rfl, .lessdef_refl _⟩
  case case2 =>
    exact ⟨_, evalOp1Int le .Oneg arg value _ harg rfl, .lessdef_refl _⟩

private theorem valAddZeroInt (value : Values.val) :
    Values.Val.lessdef (Values.Val.add value (.Vint 0)) value := by
  cases value <;> simp [Values.Val.add, CompCert.Archi.ptr64]
  all_goals first | exact .lessdef_refl _ | exact .lessdef_undef _

private theorem valAddCommInt (left right : Values.val) :
    Values.Val.add left right = Values.Val.add right left := by
  cases left <;> cases right <;> simp [Values.Val.add, CompCert.Archi.ptr64, BitVec.add_comm]

private theorem valAddAssocInt (value : Values.val) (a b : I32) :
    Values.Val.add (Values.Val.add value (.Vint a)) (.Vint b) =
      Values.Val.add value (.Vint (b + a)) := by
  cases value <;> simp [Values.Val.add, CompCert.Archi.ptr64]
  all_goals first | ac_rfl | rfl

private theorem reprSigned32Int (n : I32) : Wrd.repr 32 (Wrd.signed n) = n := by
  apply BitVec.eq_of_toNat_eq
  simp [Wrd.repr, Wrd.signed]

private theorem reprAdd32Int (a b : Int) :
    Wrd.repr 32 (a + b) = Wrd.repr 32 a + Wrd.repr 32 b :=
  BitVec.ofInt_add a b

private theorem valAddOffsetInt (value : Values.val) (ofs delta : Int) :
    Values.Val.add value (.Vint (Wrd.repr 32 (ofs + delta))) =
      Values.Val.add (Values.Val.add value (.Vint (Wrd.repr 32 ofs)))
        (.Vint (Wrd.repr 32 delta)) := by
  rw [reprAdd32Int, valAddAssocInt]
  congr 2
  exact BitVec.add_comm _ _

private theorem valAddNestedOffsetInt (left scaled : Values.val) (ofs delta : Int) :
    Values.Val.add left (Values.Val.add scaled (.Vint (Wrd.repr 32 (ofs + delta)))) =
      Values.Val.add (Values.Val.add left (Values.Val.add scaled (.Vint (Wrd.repr 32 ofs))))
        (.Vint (Wrd.repr 32 delta)) := by
  cases left <;> cases scaled <;>
    simp [Values.Val.add, CompCert.Archi.ptr64, reprAdd32Int]
  all_goals try ac_rfl

private theorem evalOffsetAddressingTotal32Int {addr : Op.addressing}
    {args : List Values.val} {value : Values.val} (delta : Int)
    (h : Op.eval_addressing32 ge sp addr args = some value) :
    Op.eval_addressing32 ge sp (Op.offset_addressing_total addr delta) args =
      some (Values.Val.add value (.Vint (Wrd.repr 32 delta))) := by
  cases addr with
  | Aindexed ofs =>
      cases args with
      | nil => contradiction
      | cons first rest =>
          cases rest with
          | nil =>
              simp only [Op.eval_addressing32, Option.some.injEq] at h ⊢
              subst value
              exact congrArg some (valAddOffsetInt first ofs delta)
          | cons => contradiction
  | Aindexed2 ofs =>
      cases args with
      | nil => contradiction
      | cons first rest =>
          cases rest with
          | nil => contradiction
          | cons second rest =>
              cases rest with
              | nil =>
                  simp only [Op.eval_addressing32, Option.some.injEq] at h ⊢
                  subst value
                  exact congrArg some (valAddOffsetInt (Values.Val.add first second) ofs delta)
              | cons => contradiction
  | Ascaled scale ofs =>
      cases args with
      | nil => contradiction
      | cons first rest =>
          cases rest with
          | nil =>
              simp only [Op.eval_addressing32, Option.some.injEq] at h ⊢
              subst value
              exact congrArg some
                (valAddOffsetInt (Values.Val.mul first
                  (.Vint (Wrd.repr 32 scale))) ofs delta)
          | cons => contradiction
  | Aindexed2scaled scale ofs =>
      cases args with
      | nil => contradiction
      | cons first rest =>
          cases rest with
          | nil => contradiction
          | cons second rest =>
              cases rest with
              | nil =>
                  simp only [Op.eval_addressing32, Op.offset_addressing_total,
                    Option.some.injEq] at h ⊢
                  subst value
                  exact valAddNestedOffsetInt first
                    (Values.Val.mul second (.Vint (Wrd.repr 32 scale))) ofs delta
              | cons => contradiction
  | Aglobal => cases args <;> simp [Op.eval_addressing32, Archi.ptr64, CompCert.Archi.ptr64] at h
  | Abased =>
      cases args with
      | nil => simp [Op.eval_addressing32] at h
      | cons _ tail => cases tail <;> simp [Op.eval_addressing32, Archi.ptr64, CompCert.Archi.ptr64] at h
  | Abasedscaled =>
      cases args with
      | nil => simp [Op.eval_addressing32] at h
      | cons _ tail => cases tail <;> simp [Op.eval_addressing32, Archi.ptr64, CompCert.Archi.ptr64] at h
  | Ainstack => cases args <;> simp [Op.eval_addressing32, Archi.ptr64, CompCert.Archi.ptr64] at h

private theorem evalAddimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.addimm n arg) result ∧
      Values.Val.lessdef (Values.Val.add value (.Vint n)) result := by
  fun_cases SelectOp.addimm n arg
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    exact ⟨value, harg, valAddZeroInt value⟩
  case case2 k =>
    have hv := evalIntconstInvInt harg
    subst value
    refine ⟨.Vint (n + k), evalOp0Int le (.Ointconst (n + k)) _ rfl, ?_⟩
    simp only [Values.Val.add]
    rw [BitVec.add_comm]
    exact .lessdef_refl _
  case case3 addr args =>
    cases harg with
    | eval_Eop _ _ _ values _ hargs hop =>
      refine ⟨Values.Val.add value (.Vint n), ?_, .lessdef_refl _⟩
      exact .eval_Eop le (.Olea (Op.offset_addressing_total addr (Wrd.signed n))) args values _
        hargs (by
          change Op.eval_addressing32 ge sp
            (Op.offset_addressing_total addr (Wrd.signed n)) values = _
          have hoff := evalOffsetAddressingTotal32Int (Wrd.signed n) hop
          rw [reprSigned32Int] at hoff
          exact hoff)
  case case4 =>
    refine ⟨Values.Val.add value (.Vint n),
      evalOp1Int le (.Olea (.Aindexed (Wrd.signed n))) arg value _ harg ?_, .lessdef_refl _⟩
    simp [Op.eval_operation, Op.eval_addressing32, CompCert.Archi.ptr64,
      reprSigned32Int]

private theorem valAddTwoOffsetsInt (left right : Values.val) (a b : Int) :
    Values.Val.add (Values.Val.add left (.Vint (Wrd.repr 32 a)))
        (Values.Val.add right (.Vint (Wrd.repr 32 b))) =
      Values.Val.add (Values.Val.add left right) (.Vint (Wrd.repr 32 (a + b))) := by
  cases left <;> cases right <;>
    simp [Values.Val.add, CompCert.Archi.ptr64, reprAdd32Int]
  all_goals try ac_rfl

private theorem valAddIndexedScaledInt (left scaled : Values.val) (a b : Int) :
    Values.Val.lessdef
      (Values.Val.add (Values.Val.add left (.Vint (Wrd.repr 32 a)))
        (Values.Val.add scaled (.Vint (Wrd.repr 32 b))))
      (Values.Val.add left (Values.Val.add scaled (.Vint (Wrd.repr 32 (a + b))))) := by
  cases left <;> cases scaled <;>
    simp [Values.Val.add, CompCert.Archi.ptr64, reprAdd32Int]
  all_goals try exact .lessdef_undef _
  all_goals apply Values.Val.lessdef_same _ _
  all_goals congr 1 <;> ac_rfl

private theorem impossibleGlobalLea {le : letenv} {id : AST.ident} {ofs : Ptrofs}
    {value : Values.val} (h : eval_expr S ge sp env m le
      (.Eop (.Olea (.Aglobal id ofs)) .Enil) value) : False := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs
      simp [Op.eval_operation, Op.eval_addressing32,
        Archi.ptr64, CompCert.Archi.ptr64] at hop

private theorem evalAdd : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.add .Oadd := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.add leftValue rightValue := by
    simpa [Cminor.eval_binop] using (Option.some.inj hsource).symm
  subst result
  fun_cases SelectOp.add left right
  case case1 n =>
    have hv := evalIntconstInvInt hleft
    subst leftValue
    rw [valAddCommInt]
    exact evalAddimm n hright
  case case2 =>
    rename_i n _
    have hv := evalIntconstInvInt hright
    subst rightValue
    exact evalAddimm n hleft
  case case3 n₁ t₁ n₂ t₂ =>
    obtain ⟨v₁, ht₁, hop₁⟩ := evalOp1InvInt hleft
    obtain ⟨v₂, ht₂, hop₂⟩ := evalOp1InvInt hright
    change some (Values.Val.add v₁ (.Vint (Wrd.repr 32 n₁))) = some leftValue at hop₁
    change some (Values.Val.add v₂ (.Vint (Wrd.repr 32 n₂))) = some rightValue at hop₂
    rw [← Option.some.inj hop₁, ← Option.some.inj hop₂]
    refine ⟨_, evalOp2Int le (.Olea (.Aindexed2 (n₁ + n₂))) t₁ t₂ v₁ v₂ _ ht₁ ht₂ rfl, ?_⟩
    rw [valAddTwoOffsetsInt]
    exact .lessdef_refl _
  case case4 n₁ t₁ scale n₂ t₂ =>
    obtain ⟨v₁, ht₁, hop₁⟩ := evalOp1InvInt hleft
    obtain ⟨v₂, ht₂, hop₂⟩ := evalOp1InvInt hright
    change some (Values.Val.add v₁ (.Vint (Wrd.repr 32 n₁))) = some leftValue at hop₁
    change some (Values.Val.add (Values.Val.mul v₂ (.Vint (Wrd.repr 32 scale)))
      (.Vint (Wrd.repr 32 n₂))) = some rightValue at hop₂
    rw [← Option.some.inj hop₁, ← Option.some.inj hop₂]
    exact ⟨_, evalOp2Int le _ t₁ t₂ v₁ v₂ _ ht₁ ht₂ rfl,
      valAddIndexedScaledInt v₁ _ n₁ n₂⟩
  case case5 scale n₁ t₁ n₂ t₂ =>
    obtain ⟨v₁, ht₁, hop₁⟩ := evalOp1InvInt hleft
    obtain ⟨v₂, ht₂, hop₂⟩ := evalOp1InvInt hright
    change some (Values.Val.add (Values.Val.mul v₁ (.Vint (Wrd.repr 32 scale)))
      (.Vint (Wrd.repr 32 n₁))) = some leftValue at hop₁
    change some (Values.Val.add v₂ (.Vint (Wrd.repr 32 n₂))) = some rightValue at hop₂
    rw [← Option.some.inj hop₁, ← Option.some.inj hop₂]
    rw [valAddCommInt]
    refine ⟨_, evalOp2Int le _ t₂ t₁ v₂ v₁ _ ht₂ ht₁ rfl, ?_⟩
    simpa [Int.add_comm] using valAddIndexedScaledInt v₂
      (Values.Val.mul v₁ (.Vint (Wrd.repr 32 scale))) n₂ n₁
  case case6 => exact (impossibleGlobalLea hright).elim
  case case7 => exact (impossibleGlobalLea hleft).elim
  case case8 => exact (impossibleGlobalLea hright).elim
  case case9 => exact (impossibleGlobalLea hleft).elim
  case case10 =>
    rename_i scale n term _ _ _
    obtain ⟨v, ht, hop⟩ := evalOp1InvInt hleft
    change some (Values.Val.add (Values.Val.mul v (.Vint (Wrd.repr 32 scale)))
      (.Vint (Wrd.repr 32 n))) = some leftValue at hop
    rw [← Option.some.inj hop]
    refine ⟨_, evalOp2Int le _ right term rightValue v _ hright ht rfl, ?_⟩
    rw [valAddCommInt]
    exact .lessdef_refl _
  case case11 =>
    rename_i scale n term _ _ _ _
    obtain ⟨v, ht, hop⟩ := evalOp1InvInt hright
    change some (Values.Val.add (Values.Val.mul v (.Vint (Wrd.repr 32 scale)))
      (.Vint (Wrd.repr 32 n))) = some rightValue at hop
    rw [← Option.some.inj hop]
    exact ⟨_, evalOp2Int le _ left term leftValue v _ hleft ht rfl, .lessdef_refl _⟩
  case case12 =>
    rename_i n term _ _ _ _
    obtain ⟨v, ht, hop⟩ := evalOp1InvInt hleft
    change some (Values.Val.add v (.Vint (Wrd.repr 32 n))) = some leftValue at hop
    rw [← Option.some.inj hop]
    refine ⟨_, evalOp2Int le _ term right v rightValue _ ht hright rfl, ?_⟩
    cases v <;> cases rightValue <;> simp [Values.Val.add, CompCert.Archi.ptr64]
    all_goals first | exact .lessdef_refl _ | exact .lessdef_undef _ | (apply Values.Val.lessdef_same _ _; congr 1; ac_rfl)
  case case13 =>
    rename_i n term _ _ _ _
    obtain ⟨v, ht, hop⟩ := evalOp1InvInt hright
    change some (Values.Val.add v (.Vint (Wrd.repr 32 n))) = some rightValue at hop
    rw [← Option.some.inj hop]
    refine ⟨_, evalOp2Int le _ left term leftValue v _ hleft ht rfl, ?_⟩
    cases leftValue <;> cases v <;> simp [Values.Val.add, CompCert.Archi.ptr64]
    all_goals first | exact .lessdef_refl _ | exact .lessdef_undef _ | (apply Values.Val.lessdef_same _ _; congr 1; ac_rfl)
  case case14 =>
    refine ⟨_, evalOp2Int le (.Olea (.Aindexed2 0)) left right leftValue rightValue _
      hleft hright rfl, ?_⟩
    cases leftValue <;> cases rightValue <;>
      simp [Values.Val.add, CompCert.Archi.ptr64, Wrd.repr]
    all_goals first | exact .lessdef_refl _ | exact .lessdef_undef _

private theorem valSubIntConst (value : Values.val) (n : I32) :
    Values.Val.sub value (.Vint n) = Values.Val.add value (.Vint (Wrd.neg n)) := by
  cases value <;> simp [Values.Val.sub, Values.Val.add, CompCert.Archi.ptr64,
    Wrd.sub, Wrd.neg, BitVec.sub_eq_add_neg]

private theorem valSubAddLeftInt (left right : Values.val) (n : I32) :
    Values.Val.sub (Values.Val.add left (.Vint n)) right =
      Values.Val.add (Values.Val.sub left right) (.Vint n) := by
  cases left <;> cases right <;>
    simp [Values.Val.sub, Values.Val.add, CompCert.Archi.ptr64, Wrd.sub]
  all_goals simp only [BitVec.sub_eq_add_neg]
  all_goals ac_rfl

private theorem valSubAddRightInt (left right : Values.val) (n : I32) :
    Values.Val.sub left (Values.Val.add right (.Vint n)) =
      Values.Val.add (Values.Val.sub left right) (.Vint (Wrd.neg n)) := by
  cases left <;> cases right <;>
    simp [Values.Val.sub, Values.Val.add, CompCert.Archi.ptr64, Wrd.sub, Wrd.neg]
  all_goals simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  case Vint.Vint left right =>
    exact (BitVec.add_assoc left (-right) (-n)).symm

private theorem evalSub : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.sub .Osub := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.sub leftValue rightValue :=
    (Option.some.inj hsource).symm.trans (by cases leftValue <;> cases rightValue <;> rfl)
  subst result
  fun_cases SelectOp.sub left right
  case case1 n =>
    have hv := evalIntconstInvInt hright
    subst rightValue
    rw [valSubIntConst]
    exact evalAddimm (Wrd.neg n) hleft
  case case2 n₁ t₁ n₂ t₂ =>
    obtain ⟨v₁, ht₁, hop₁⟩ := evalOp1InvInt hleft
    obtain ⟨v₂, ht₂, hop₂⟩ := evalOp1InvInt hright
    change some (Values.Val.add v₁ (.Vint (Wrd.repr 32 n₁))) = some leftValue at hop₁
    change some (Values.Val.add v₂ (.Vint (Wrd.repr 32 n₂))) = some rightValue at hop₂
    rw [← Option.some.inj hop₁, ← Option.some.inj hop₂,
      valSubAddLeftInt, valSubAddRightInt]
    have hbase : eval_expr S ge sp env m le (.Eop .Osub (SelectOp.two t₁ t₂))
        (Values.Val.sub v₁ v₂) := evalOp2Int le .Osub t₁ t₂ v₁ v₂ _ ht₁ ht₂ rfl
    have hout := evalAddimm (S := S) (ge := ge) (sp := sp) (env := env) (m := m)
      (Wrd.repr 32 (n₁ - n₂)) hbase
    have hre : Wrd.repr 32 (n₁ - n₂) =
        Wrd.repr 32 n₁ + Wrd.neg (Wrd.repr 32 n₂) := calc
      _ = Wrd.repr 32 n₁ + Wrd.repr 32 (-n₂) := by
        rw [← reprAdd32Int]
        exact congrArg (Wrd.repr 32) (by omega)
      _ = _ := congrArg (Wrd.add (Wrd.repr 32 n₁)) BitVec.ofInt_neg
    simpa [hre, valAddAssocInt] using hout
  case case3 =>
    rename_i n term _ _
    obtain ⟨v, ht, hop⟩ := evalOp1InvInt hleft
    change some (Values.Val.add v (.Vint (Wrd.repr 32 n))) = some leftValue at hop
    rw [← Option.some.inj hop, valSubAddLeftInt]
    have hbase : eval_expr S ge sp env m le (.Eop .Osub (SelectOp.two term right))
        (Values.Val.sub v rightValue) := evalOp2Int le .Osub term right v rightValue _ ht hright rfl
    exact evalAddimm (Wrd.repr 32 n) hbase
  case case4 =>
    rename_i n term _
    obtain ⟨v, ht, hop⟩ := evalOp1InvInt hright
    change some (Values.Val.add v (.Vint (Wrd.repr 32 n))) = some rightValue at hop
    rw [← Option.some.inj hop, valSubAddRightInt]
    have hbase : eval_expr S ge sp env m le (.Eop .Osub (SelectOp.two left term))
        (Values.Val.sub leftValue v) := evalOp2Int le .Osub left term leftValue v _ hleft ht rfl
    have hneg : Wrd.repr 32 (-n) = Wrd.neg (Wrd.repr 32 n) := BitVec.ofInt_neg
    rw [← hneg]
    exact evalAddimm (Wrd.repr 32 (-n)) hbase
  case case5 =>
    exact ⟨_, evalOp2Int le .Osub left right leftValue rightValue _ hleft hright rfl,
      .lessdef_refl _⟩

-- Lean: Rocq's proof of `eval_mulimm_base` reads `Int.one_bits_range` and `Int.one_bits_decomp`;
-- the three facts below are their instances for one and two bits.
private theorem oneBitsRangeInt {n : I32} {i : I32}
    (h : i ∈ Int.one_bits n) : i.toNat < 32 := by
  have := Int.one_bits_range n i h
  simp [Int.ltu, Wrd.ltu, Wrd.unsigned, Int.iwordsize, Wrd.iwordsize, Wrd.repr, Wrd.zwordsize] at this
  omega

private theorem oneBitsSingletonInt {n i : I32} (h : Int.one_bits n = [i]) :
    n = Wrd.shl 1 i := by
  have D := Int.one_bits_decomp n
  rw [h] at D
  simpa [Wrd.int_of_one_bits, Wrd.add_zero, Wrd.one] using D

private theorem oneBitsPairInt {n i j : I32} (h : Int.one_bits n = [i, j]) :
    n = Wrd.add (Wrd.shl 1 i) (Wrd.shl 1 j) := by
  have D := Int.one_bits_decomp n
  rw [h] at D
  simpa [Wrd.int_of_one_bits, Wrd.add_zero, Wrd.one] using D

private theorem intMulShiftOne (value : Values.val) (i : I32) (hi : i.toNat < 32) :
    Values.Val.mul value (.Vint (Wrd.shl 1 i)) =
      Values.Val.shl value (.Vint i) := by
  cases value <;> try rfl
  rename_i word
  simp only [Values.Val.mul, Int.mul, Values.Val.shl, Int.ltu, iwordsize_eq, Int.shl]
  have hlt : Wrd.ltu i (Wrd.repr 32 32) = true := by
    simp [Wrd.ltu, Wrd.unsigned, Wrd.repr]
    omega
  simp only [hlt, if_true]
  congr 1
  have hone : Wrd.shl (1 : I32) i = BitVec.twoPow 32 i.toNat := by
    unfold Wrd.shl
    rw [if_neg (by omega)]
    rfl
  rw [hone]
  change word * BitVec.twoPow 32 i.toNat = Wrd.shl word i
  unfold Wrd.shl
  rw [if_neg (by omega)]
  exact BitVec.mul_twoPow_eq_shiftLeft word i.toNat

private theorem intAddLessdef {x tx y ty : Values.val}
    (hx : Values.Val.lessdef x tx) (hy : Values.Val.lessdef y ty) :
    Values.Val.lessdef (Values.Val.add x y) (Values.Val.add tx ty) := by
  cases hx <;> cases hy <;> simp [Values.Val.add, CompCert.Archi.ptr64] <;>
    first | exact .lessdef_refl _ | exact .lessdef_undef _

private theorem mulPairSemInt (value : Values.val) (i j : I32)
    (hi : i.toNat < 32) (hj : j.toNat < 32) :
    Values.Val.mul value (.Vint (Wrd.add (Wrd.shl 1 i) (Wrd.shl 1 j))) =
      Values.Val.add (Values.Val.shl value (.Vint i))
        (Values.Val.shl value (.Vint j)) := by
  rw [← intMulShiftOne value i hi, ← intMulShiftOne value j hj]
  cases value <;> simp [Values.Val.mul, Int.mul, Values.Val.add]
  exact BitVec.mul_add

private theorem evalLetvarZeroInt (le : letenv) (value : Values.val) :
    eval_expr S ge sp env m (value :: le) (.Eletvar 0) value :=
  .eval_Eletvar (value :: le) 0 value (by simp)

private theorem evalMulimmBase (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.mulimm_base n arg) result ∧
      Values.Val.lessdef (Values.Val.mul value (.Vint n)) result := by
  unfold SelectOp.mulimm_base
  generalize hb : Int.one_bits n = bits
  cases bits with
  | nil =>
      exact ⟨_, evalOp1Int le (.Omulimm n) arg value _ harg rfl, .lessdef_refl _⟩
  | cons i tail =>
      cases tail with
      | nil =>
          have hi := oneBitsRangeInt (n := n) (i := i) (by rw [hb]; simp)
          obtain ⟨result, heval, hless⟩ :=
            ShiftBitwise.evalShlimm (S := S) (ge := ge) (sp := sp)
              (env := env) (m := m) i harg
          rw [oneBitsSingletonInt hb, intMulShiftOne value i hi]
          exact ⟨result, heval, hless⟩
      | cons j rest =>
          cases rest with
          | nil =>
              have hi := oneBitsRangeInt (n := n) (i := i) (by rw [hb]; simp)
              have hj := oneBitsRangeInt (n := n) (i := j) (by rw [hb]; simp)
              have hvar := evalLetvarZeroInt (S := S) (ge := ge) (sp := sp)
                (env := env) (m := m) le value
              obtain ⟨vi, hvi, hli⟩ :=
                ShiftBitwise.evalShlimm (S := S) (ge := ge) (sp := sp)
                  (env := env) (m := m) i hvar
              obtain ⟨vj, hvj, hlj⟩ :=
                ShiftBitwise.evalShlimm (S := S) (ge := ge) (sp := sp)
                  (env := env) (m := m) j hvar
              obtain ⟨result, heval, hless⟩ := evalAdd (S := S) (ge := ge)
                (sp := sp) (env := env) (m := m) hvi hvj rfl
              refine ⟨result, .eval_Elet le arg _ value result harg heval, ?_⟩
              rw [oneBitsPairInt hb, mulPairSemInt value i j hi hj]
              exact Values.Val.lessdef_trans _ _ _ (intAddLessdef hli hlj) hless
          | cons =>
              exact ⟨_, evalOp1Int le (.Omulimm n) arg value _ harg rfl, .lessdef_refl _⟩

private theorem intMulZeroLessdef (value : Values.val) :
    Values.Val.lessdef (Values.Val.mul value (.Vint 0)) (.Vint 0) := by
  cases value <;> simp [Values.Val.mul, Int.mul] <;>
    first | exact .lessdef_refl _ | exact .lessdef_undef _

private theorem intMulOneLessdef (value : Values.val) :
    Values.Val.lessdef (Values.Val.mul value (.Vint 1)) value := by
  cases value with
  | Vint n =>
      change Values.Val.lessdef (.Vint (Wrd.mul n 1)) (.Vint n)
      rw [show Wrd.mul n 1 = n by exact BitVec.mul_one n]
      exact .lessdef_refl _
  | _ => exact .lessdef_undef _

private theorem intMulAddImm (value : Values.val) (n offset : I32) :
    Values.Val.mul (Values.Val.add value (.Vint offset)) (.Vint n) =
      Values.Val.add (Values.Val.mul value (.Vint n)) (.Vint (n * offset)) := by
  cases value <;> simp [Values.Val.mul, Int.mul, Values.Val.add, CompCert.Archi.ptr64]
  rename_i word
  change (word + offset) * n = word * n + n * offset
  rw [BitVec.add_mul]
  ac_rfl

private theorem addIntConstLessdef {x target : Values.val} (n : I32)
    (h : Values.Val.lessdef x target) :
    Values.Val.lessdef (Values.Val.add x (.Vint n)) (Values.Val.add target (.Vint n)) := by
  cases h <;> simp [Values.Val.add, CompCert.Archi.ptr64] <;>
    first | exact .lessdef_refl _ | exact .lessdef_undef _

private theorem evalMulimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.mulimm n arg) result ∧
      Values.Val.lessdef (Values.Val.mul value (.Vint n)) result := by
  fun_cases SelectOp.mulimm n arg
  case case1 hzero =>
    have hn : n = 0 := beq_iff_eq.mp hzero
    subst n
    exact ⟨_, evalOp0Int le (.Ointconst 0) _ rfl, intMulZeroLessdef value⟩
  case case2 _ hone =>
    have hn : n = 1 := beq_iff_eq.mp hone
    subst n
    exact ⟨value, harg, intMulOneLessdef value⟩
  case case3 constant =>
    have hv := evalIntconstInvInt harg
    subst value
    refine ⟨_, evalOp0Int le (.Ointconst (n * constant)) _ rfl, ?_⟩
    change Values.Val.lessdef (.Vint (Wrd.mul constant n)) (.Vint (Wrd.mul n constant))
    rw [show Wrd.mul constant n = Wrd.mul n constant by exact BitVec.mul_comm _ _]
    exact .lessdef_refl _
  case case4 offset term =>
    obtain ⟨termValue, hterm, hop⟩ := evalOp1InvInt harg
    change some (Values.Val.add termValue (.Vint (Wrd.repr 32 offset))) = some value at hop
    rw [← Option.some.inj hop, intMulAddImm]
    obtain ⟨mid, hmid, hless⟩ := evalMulimmBase n hterm
    obtain ⟨result, hresult, hless'⟩ :=
      evalAddimm (n * Wrd.repr 32 offset) hmid
    exact ⟨result, by simpa [SelectOp.mulimm] using hresult,
      Values.Val.lessdef_trans _ _ _ (addIntConstLessdef _ hless) hless'⟩
  case case5 => exact evalMulimmBase n harg

private theorem intMulComm (left right : Values.val) :
    Values.Val.mul left right = Values.Val.mul right left := by
  cases left <;> cases right <;> simp [Values.Val.mul, Int.mul]
  exact BitVec.mul_comm _ _

private theorem evalMul : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.mul .Omul := by
  intro le left leftValue right rightValue result hleft hright hsource
  have hresult : result = Values.Val.mul leftValue rightValue :=
    (Option.some.inj hsource).symm.trans (by cases leftValue <;> cases rightValue <;> rfl)
  subst result
  fun_cases SelectOp.mul left right
  case case1 n =>
    have hv := evalIntconstInvInt hleft
    subst leftValue
    rw [intMulComm]
    exact evalMulimm n hright
  case case2 =>
    rename_i n _
    have hv := evalIntconstInvInt hright
    subst rightValue
    exact evalMulimm n hleft
  case case3 =>
    exact ⟨_, evalOp2Int le .Omul left right leftValue rightValue _ hleft hright rfl,
      .lessdef_refl _⟩

private theorem evalMulhs {le : letenv} {a b : expr} {x y : Values.val}
    (ha : eval_expr S ge sp env m le a x) (hb : eval_expr S ge sp env m le b y) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.mulhs a b) result ∧
      Values.Val.lessdef (Values.Val.mulhs x y) result :=
  ⟨_, evalOp2Int le .Omulhs a b x y _ ha hb rfl, .lessdef_refl _⟩

private theorem evalMulhu {le : letenv} {a b : expr} {x y : Values.val}
    (ha : eval_expr S ge sp env m le a x) (hb : eval_expr S ge sp env m le b y) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.mulhu a b) result ∧
      Values.Val.lessdef (Values.Val.mulhu x y) result :=
  ⟨_, evalOp2Int le .Omulhu a b x y _ ha hb rfl, .lessdef_refl _⟩

private theorem evalSingleofintu : UnaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.singleofintu .Osingleofintu := by
  intro le arg value result harg hsem
  fun_cases SelectOp.singleofintu arg
  case case1 n =>
    have hv := evalIntconstInvInt harg
    subst value
    cases hsem
    exact ⟨_, evalOp0Int le (.Osingleconst (Float32.of_intu n)) _ rfl, .lessdef_refl _⟩
  case case2 =>
    cases value with
    | Vint n =>
        cases hsem
        have hfloat : Cminor.eval_unop .Ofloatofintu (.Vint n) =
            some (.Vfloat (Float.of_intu n)) := by rfl
        obtain ⟨mid, hmid, hmidLess⟩ := evalFloatofintu harg hfloat
        cases hmidLess
        exact evalSingleoffloat hmid rfl
    | _ => simp [Cminor.eval_unop, Values.Val.singleofintu] at hsem

private theorem evalCmpArgsInt (le : letenv) (cond : Op.condition) (args : exprlist)
    (values : List Values.val) (hargs : eval_exprlist S ge sp env m le args values) :
    eval_expr S ge sp env m le (.Eop (.Ocmp cond) args)
      (Values.Val.of_optbool (Op.eval_condition cond values m)) :=
  .eval_Eop le _ args values _ hargs rfl

private theorem maskEqValueInt (i mask : I32) :
    Values.Val.cmp .Ceq (Values.Val.and (.Vint i) (.Vint mask)) (.Vint 0) =
      Values.Val.of_optbool (Op.eval_condition (.Cmaskzero mask) [.Vint i] m) := by
  simp only [Values.Val.and, Int.and, Values.Val.cmp, Op.eval_condition,
    Values.Val.cmp_bool, Wrd.cmp]
  rfl

private theorem maskNeValueInt (i mask : I32) :
    Values.Val.cmp .Cne (Values.Val.and (.Vint i) (.Vint mask)) (.Vint 0) =
      Values.Val.of_optbool (Op.eval_condition (.Cmasknotzero mask) [.Vint i] m) := by
  simp only [Values.Val.and, Int.and, Values.Val.cmp, Op.eval_condition,
    Values.Val.cmp_bool, Wrd.cmp]
  rfl

private theorem evalCompimmSignedDirectInt (c : Comparison) (n : I32)
    {le : letenv} {a : expr} {x : Values.val}
    (ha : eval_expr S ge sp env m le a x) :
    ∃ v, eval_expr S ge sp env m le
        (.Eop (.Ocmp (.Ccompimm c n)) (SelectOp.one a)) v ∧
      Values.Val.lessdef (Values.Val.cmp c x (.Vint n)) v := by
  refine ⟨Values.Val.of_optbool (Op.eval_condition (.Ccompimm c n) [x] m),
    evalOp1Int le _ a x _ ha rfl, ?_⟩
  cases x <;> try exact .lessdef_undef _
  exact Values.Val.lessdef_same _ _ rfl

private theorem evalCompimmSignedInt (c : Comparison) {le : letenv}
    {a : expr} (n : I32) {x : Values.val}
    (ha : eval_expr S ge sp env m le a x) :
    ∃ v, eval_expr S ge sp env m le (SelectOp.compimm Op.condition.Ccompimm Wrd.cmp c a n) v ∧
      Values.Val.lessdef (Values.Val.cmp c x (.Vint n)) v := by
  simp only [SelectOp.compimm]
  split
  case h_1 n1 =>
    have hx := evalIntconstInvInt ha
    subst x
    cases hcmp : Wrd.cmp c n1 n
    · refine ⟨.Vint 0, ?_, ?_⟩
      · simp [hcmp]; exact evalOp0Int le (.Ointconst 0) (.Vint 0) rfl
      · simpa [cmp_vint, hcmp, Values.Val.of_bool, Values.Vfalse] using
          Values.Val.lessdef_refl (.Vint 0)
    · refine ⟨.Vint 1, ?_, ?_⟩
      · simp [hcmp]; exact evalOp0Int le (.Ointconst 1) (.Vint 1) rfl
      · simpa [cmp_vint, hcmp, Values.Val.of_bool, Values.Vtrue] using
          Values.Val.lessdef_refl (.Vint 1)
  case h_2 cond args =>
    cases ha with
    | eval_Eop _ _ _ values _ hargs hop =>
      cases hq : Op.eval_condition cond values m with
      | none =>
          change some (Values.Val.of_optbool (Op.eval_condition cond values m)) = some x at hop
          rw [hq] at hop
          have hx : x = Values.val.Vundef := (Option.some.inj hop).symm
          rw [hx]
          by_cases hn0 : (n == 0) = true
          · refine ⟨Values.Val.of_optbool
                (Op.eval_condition (Op.negate_condition cond) values m), ?_, .lessdef_undef _⟩
            rw [if_pos hn0]
            exact evalCmpArgsInt le (Op.negate_condition cond) args values hargs
          · rw [if_neg hn0]
            by_cases hn1 : (n == 1) = true
            · refine ⟨Values.Val.of_optbool
                  (Op.eval_condition cond values m), ?_, .lessdef_undef _⟩
              rw [if_pos hn1]
              exact evalCmpArgsInt le cond args values hargs
            · refine ⟨.Vint 0, ?_, .lessdef_undef _⟩
              rw [if_neg hn1]
              exact evalOp0Int le (.Ointconst 0) (.Vint 0) rfl
      | some q =>
          change some (Values.Val.of_optbool (Op.eval_condition cond values m)) = some x at hop
          rw [hq] at hop
          have hx : x = Values.Val.of_optbool (some q) := (Option.some.inj hop).symm
          rw [hx]
          by_cases hn0 : (n == 0) = true
          · have hn : n = 0 := by simpa only [beq_iff_eq] using hn0
            subst n
            refine ⟨Values.Val.of_optbool (some (!q)), ?_, ?_⟩
            · rw [if_pos (by decide)]
              have hneg := Op.eval_negate_condition cond values m
              rw [hq] at hneg
              simpa [hneg] using evalCmpArgsInt le (Op.negate_condition cond) args values hargs
            · cases q <;> exact .lessdef_refl _
          · rw [if_neg hn0]
            by_cases hn1 : (n == 1) = true
            · have hn : n = 1 := by simpa only [beq_iff_eq] using hn1
              subst n
              refine ⟨Values.Val.of_optbool (some q), ?_, ?_⟩
              · rw [if_pos (by decide)]
                simpa [hq] using evalCmpArgsInt le cond args values hargs
              · cases q <;> exact .lessdef_refl _
            · have hn0' : n ≠ 0 := by simpa only [beq_iff_eq] using hn0
              have hn1' : n ≠ 1 := by simpa only [beq_iff_eq] using hn1
              refine ⟨.Vint 0, ?_, ?_⟩
              · rw [if_neg hn1]
                exact evalOp0Int le (.Ointconst 0) (.Vint 0) rfl
              · cases q with
                | false =>
                    have heq : Wrd.eq (0 : I32) n = false := by
                      change ((0 : I32) == n) = false
                      exact beq_eq_false_iff_ne.mpr (fun h => hn0' h.symm)
                    change Values.Val.lessdef (Values.Val.cmp _ (.Vint 0) (.Vint n)) (.Vint 0)
                    rw [cmp_vint]
                    change (Values.Val.lessdef (Values.Val.of_bool (Wrd.eq (0 : I32) n))) (.Vint 0)
                    rw [heq]
                    exact .lessdef_refl _
                | true =>
                    have heq : Wrd.eq (1 : I32) n = false := by
                      change ((1 : I32) == n) = false
                      exact beq_eq_false_iff_ne.mpr (fun h => hn1' h.symm)
                    change Values.Val.lessdef (Values.Val.cmp _ (.Vint 1) (.Vint n)) (.Vint 0)
                    rw [cmp_vint]
                    change (Values.Val.lessdef (Values.Val.of_bool (Wrd.eq (1 : I32) n))) (.Vint 0)
                    rw [heq]
                    exact .lessdef_refl _
  case h_3 cond args =>
    cases ha with
    | eval_Eop _ _ _ values _ hargs hop =>
      cases hq : Op.eval_condition cond values m with
      | none =>
          change some (Values.Val.of_optbool (Op.eval_condition cond values m)) = some x at hop
          rw [hq] at hop
          have hx : x = Values.val.Vundef := (Option.some.inj hop).symm
          rw [hx]
          by_cases hn0 : (n == 0) = true
          · refine ⟨Values.Val.of_optbool
                (Op.eval_condition cond values m), ?_, .lessdef_undef _⟩
            rw [if_pos hn0]; exact evalCmpArgsInt le cond args values hargs
          · rw [if_neg hn0]
            by_cases hn1 : (n == 1) = true
            · refine ⟨Values.Val.of_optbool
                  (Op.eval_condition (Op.negate_condition cond) values m), ?_, .lessdef_undef _⟩
              rw [if_pos hn1]
              exact evalCmpArgsInt le (Op.negate_condition cond) args values hargs
            · refine ⟨.Vint 1, ?_, .lessdef_undef _⟩
              rw [if_neg hn1]; exact evalOp0Int le (.Ointconst 1) (.Vint 1) rfl
      | some q =>
          change some (Values.Val.of_optbool (Op.eval_condition cond values m)) = some x at hop
          rw [hq] at hop
          have hx : x = Values.Val.of_optbool (some q) := (Option.some.inj hop).symm
          rw [hx]
          by_cases hn0 : (n == 0) = true
          · have hn : n = 0 := by simpa only [beq_iff_eq] using hn0
            subst n
            refine ⟨Values.Val.of_optbool (some q), ?_, ?_⟩
            · rw [if_pos (by decide)]
              simpa [hq] using evalCmpArgsInt le cond args values hargs
            · cases q <;> exact .lessdef_refl _
          · rw [if_neg hn0]
            by_cases hn1 : (n == 1) = true
            · have hn : n = 1 := by simpa only [beq_iff_eq] using hn1
              subst n
              refine ⟨Values.Val.of_optbool (some (!q)), ?_, ?_⟩
              · rw [if_pos (by decide)]
                have hneg := Op.eval_negate_condition cond values m
                rw [hq] at hneg
                simpa [hneg] using evalCmpArgsInt le (Op.negate_condition cond) args values hargs
              · cases q <;> exact .lessdef_refl _
            · have hn0' : n ≠ 0 := by simpa only [beq_iff_eq] using hn0
              have hn1' : n ≠ 1 := by simpa only [beq_iff_eq] using hn1
              refine ⟨.Vint 1, ?_, ?_⟩
              · rw [if_neg hn1]; exact evalOp0Int le (.Ointconst 1) (.Vint 1) rfl
              · cases q with
                | false =>
                    have heq : Wrd.eq (0 : I32) n = false := by
                      change ((0 : I32) == n) = false
                      exact beq_eq_false_iff_ne.mpr (fun h => hn0' h.symm)
                    change Values.Val.lessdef (Values.Val.cmp _ (.Vint 0) (.Vint n)) (.Vint 1)
                    rw [cmp_vint]
                    change (Values.Val.lessdef (Values.Val.of_bool (!(Wrd.eq (0 : I32) n)))) (.Vint 1)
                    rw [heq]; exact .lessdef_refl _
                | true =>
                    have heq : Wrd.eq (1 : I32) n = false := by
                      change ((1 : I32) == n) = false
                      exact beq_eq_false_iff_ne.mpr (fun h => hn1' h.symm)
                    change Values.Val.lessdef (Values.Val.cmp _ (.Vint 1) (.Vint n)) (.Vint 1)
                    rw [cmp_vint]
                    change (Values.Val.lessdef (Values.Val.of_bool (!(Wrd.eq (1 : I32) n)))) (.Vint 1)
                    rw [heq]; exact .lessdef_refl _
  case h_4 mask t =>
    by_cases hn0 : (n == 0) = true
    · have hn : n = 0 := by simpa only [beq_iff_eq] using hn0
      subst n
      obtain ⟨u, ht, hop⟩ := evalOp1InvInt ha
      have hx : x = Values.Val.and u (.Vint mask) := by
        change some (Values.Val.and u (.Vint mask)) = some x at hop
        exact (Option.some.inj hop).symm
      subst x
      refine ⟨Values.Val.of_optbool (Op.eval_condition (.Cmaskzero mask) [u] m), ?_, ?_⟩
      · rw [if_pos (by decide)]; exact evalOp1Int le _ t u _ ht rfl
      · cases u with
        | Vint i => exact Values.Val.lessdef_same _ _ (maskEqValueInt (m := m) i mask)
        | _ => exact .lessdef_undef _
    · rw [if_neg hn0]
      exact evalCompimmSignedDirectInt .Ceq n ha
  case h_5 mask t =>
    by_cases hn0 : (n == 0) = true
    · have hn : n = 0 := by simpa only [beq_iff_eq] using hn0
      subst n
      obtain ⟨u, ht, hop⟩ := evalOp1InvInt ha
      have hx : x = Values.Val.and u (.Vint mask) := by
        change some (Values.Val.and u (.Vint mask)) = some x at hop
        exact (Option.some.inj hop).symm
      subst x
      refine ⟨Values.Val.of_optbool (Op.eval_condition (.Cmasknotzero mask) [u] m), ?_, ?_⟩
      · rw [if_pos (by decide)]; exact evalOp1Int le _ t u _ ht rfl
      · cases u with
        | Vint i => exact Values.Val.lessdef_same _ _ (maskNeValueInt (m := m) i mask)
        | _ => exact .lessdef_undef _
    · rw [if_neg hn0]
      exact evalCompimmSignedDirectInt .Cne n ha
  case h_6 => exact evalCompimmSignedDirectInt c n ha

private def cmpuValInt (mem : Mem.mem) (c : Comparison) (x y : Values.val) : Values.val :=
  Values.Val.of_optbool (Values.Val.cmpu_bool (Mem.valid_pointer mem) c x y)

private theorem cmpuEqSignedInt (x : Values.val) (n : I32) :
    cmpuValInt m .Ceq x (.Vint n) = Values.Val.cmp .Ceq x (.Vint n) := by
  cases x with
  | Vint i =>
      simp only [cmpuValInt, Values.Val.cmpu_bool, Values.Val.cmp, Values.Val.cmp_bool, Int.cmp,
        Wrd.cmpu, Wrd.cmp]
  | _ => simp [cmpuValInt, Values.Val.cmpu_bool, Values.Val.cmp, Values.Val.cmp_bool, Values.Val.of_optbool,
      Values.Val.of_bool, Values.Vtrue, Values.Vfalse, Wrd.cmp, Wrd.cmpu, CompCert.Archi.ptr64]

private theorem cmpuNeSignedInt (x : Values.val) (n : I32) :
    cmpuValInt m .Cne x (.Vint n) = Values.Val.cmp .Cne x (.Vint n) := by
  cases x with
  | Vint i =>
      simp only [cmpuValInt, Values.Val.cmpu_bool, Values.Val.cmp, Values.Val.cmp_bool, Int.cmp,
        Wrd.cmpu, Wrd.cmp]
  | _ => simp [cmpuValInt, Values.Val.cmpu_bool, Values.Val.cmp, Values.Val.cmp_bool, Values.Val.of_optbool,
      Values.Val.of_bool, Values.Vtrue, Values.Vfalse, Wrd.cmp, Wrd.cmpu, CompCert.Archi.ptr64]

private theorem evalCompimmUnsignedDirectInt (c : Comparison) (n : I32)
    {le : letenv} {a : expr} {x : Values.val}
    (ha : eval_expr S ge sp env m le a x) :
    ∃ v, eval_expr S ge sp env m le
        (.Eop (.Ocmp (.Ccompuimm c n)) (SelectOp.one a)) v ∧
      Values.Val.lessdef (cmpuValInt m c x (.Vint n)) v :=
  ⟨_, evalOp1Int le _ a x _ ha rfl, .lessdef_refl _⟩

private theorem evalCompimmUnsignedInt (c : Comparison) {le : letenv}
    {a : expr} (n : I32) {x : Values.val}
    (ha : eval_expr S ge sp env m le a x) :
    ∃ v, eval_expr S ge sp env m le (SelectOp.compimm Op.condition.Ccompuimm Wrd.cmpu c a n) v ∧
      Values.Val.lessdef (cmpuValInt m c x (.Vint n)) v := by
  simp only [SelectOp.compimm]
  split
  case h_1 n1 =>
    have hx := evalIntconstInvInt ha
    subst x
    cases hcmp : Wrd.cmpu c n1 n
    · refine ⟨.Vint 0, ?_, ?_⟩
      · simp [hcmp]; exact evalOp0Int le (.Ointconst 0) (.Vint 0) rfl
      · simpa [cmpuValInt, Values.Val.cmpu_bool, hcmp, Values.Val.of_optbool,
          Values.Val.of_bool, Values.Vfalse] using Values.Val.lessdef_refl (.Vint 0)
    · refine ⟨.Vint 1, ?_, ?_⟩
      · simp [hcmp]; exact evalOp0Int le (.Ointconst 1) (.Vint 1) rfl
      · simpa [cmpuValInt, Values.Val.cmpu_bool, hcmp, Values.Val.of_optbool,
          Values.Val.of_bool, Values.Vtrue] using Values.Val.lessdef_refl (.Vint 1)
  case h_2 =>
    have hs := evalCompimmSignedInt (S := S) (ge := ge) (sp := sp) (env := env)
      (m := m) .Ceq n ha
    simpa [SelectOp.compimm, cmpuEqSignedInt (m := m) x n] using hs
  case h_3 =>
    have hs := evalCompimmSignedInt (S := S) (ge := ge) (sp := sp) (env := env)
      (m := m) .Cne n ha
    simpa [SelectOp.compimm, cmpuNeSignedInt (m := m) x n] using hs
  case h_4 =>
    by_cases hn0 : (n == 0) = true
    · have hn : n = 0 := by simpa only [beq_iff_eq] using hn0
      subst n
      have hs := evalCompimmSignedInt (S := S) (ge := ge) (sp := sp) (env := env)
        (m := m) .Ceq 0 ha
      rw [cmpuEqSignedInt (m := m) x 0]
      simpa [SelectOp.compimm] using hs
    · rw [if_neg hn0]
      exact evalCompimmUnsignedDirectInt .Ceq n ha
  case h_5 =>
    by_cases hn0 : (n == 0) = true
    · have hn : n = 0 := by simpa only [beq_iff_eq] using hn0
      subst n
      have hs := evalCompimmSignedInt (S := S) (ge := ge) (sp := sp) (env := env)
        (m := m) .Cne 0 ha
      rw [cmpuNeSignedInt (m := m) x 0]
      simpa [SelectOp.compimm] using hs
    · rw [if_neg hn0]
      exact evalCompimmUnsignedDirectInt .Cne n ha
  case h_6 => exact evalCompimmUnsignedDirectInt c n ha

private theorem wrdEqCommInt {w : Nat} (x y : Wrd w) : (x == y) = (y == x) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)

private theorem wrdCmpSwapInt {w : Nat} (c : Comparison) (x y : Wrd w) :
    Wrd.cmp (Integers.swap_comparison c) x y = Wrd.cmp c y x := by
  cases c with
  | Ceq => exact wrdEqCommInt x y
  | Cne => exact congrArg (fun b : Bool => !b) (wrdEqCommInt x y)
  | Clt | Cle | Cgt | Cge => rfl

private theorem wrdCmpuSwapInt {w : Nat} (c : Comparison) (x y : Wrd w) :
    Wrd.cmpu (Integers.swap_comparison c) x y = Wrd.cmpu c y x := by
  cases c with
  | Ceq => exact wrdEqCommInt x y
  | Cne => exact congrArg (fun b : Bool => !b) (wrdEqCommInt x y)
  | Clt | Cle | Cgt | Cge => rfl

private theorem cmpIntSwapInt (c : Comparison) (x y : Values.val) :
    Values.Val.cmp (Integers.swap_comparison c) x y = Values.Val.cmp c y x := by
  cases x <;> cases y <;> simp [Values.Val.cmp, Values.Val.cmp_bool, Int.cmp, wrdCmpSwapInt]

private theorem cmpuValSwapIntInt (c : Comparison) (n : I32) (y : Values.val) :
    cmpuValInt m c (.Vint n) y = cmpuValInt m (Integers.swap_comparison c) y (.Vint n) := by
  cases y with
  | Vint i => simp only [cmpuValInt, Values.Val.cmpu_bool, Int.cmpu]; rw [wrdCmpuSwapInt c i n]
  | _ => cases c <;> simp [cmpuValInt, Values.Val.cmpu_bool, Values.Val.of_optbool,
      Wrd.cmpu, Wrd.eq, Integers.swap_comparison, CompCert.Archi.ptr64]

private theorem cmpIntTargetValueInt (c : Comparison) (x y : Values.val) :
    Values.Val.cmp c x y =
      Values.Val.of_optbool (Op.eval_condition (.Ccomp c) [x, y] m) := by
  cases x <;> cases y <;> simp [Values.Val.cmp, Op.eval_condition,
    Values.Val.cmp_bool, Values.Val.of_bool, Int.cmp]

private theorem evalCompDirectInt (c : Comparison) {le : letenv}
    {a b : expr} {x y : Values.val}
    (ha : eval_expr S ge sp env m le a x) (hb : eval_expr S ge sp env m le b y) :
    ∃ v, eval_expr S ge sp env m le (.Eop (.Ocmp (.Ccomp c)) (SelectOp.two a b)) v ∧
      Values.Val.lessdef (Values.Val.cmp c x y) v :=
  ⟨_, evalOp2Int le _ a b x y _ ha hb rfl,
    Values.Val.lessdef_same _ _ (cmpIntTargetValueInt (m := m) c x y)⟩

private theorem evalCompuDirectInt (c : Comparison) {le : letenv}
    {a b : expr} {x y : Values.val}
    (ha : eval_expr S ge sp env m le a x) (hb : eval_expr S ge sp env m le b y) :
    ∃ v, eval_expr S ge sp env m le (.Eop (.Ocmp (.Ccompu c)) (SelectOp.two a b)) v ∧
      Values.Val.lessdef (cmpuValInt m c x y) v :=
  ⟨_, evalOp2Int le _ a b x y _ ha hb rfl, .lessdef_refl _⟩

private theorem evalComp (c : Comparison) :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp) (env := env) (m := m)
      (SelectOp.comp c) (.Ocmp c) := by
  intro le a x b y z ha hb hsrc
  have hz : z = Values.Val.cmp c x y :=
    (Option.some.inj hsrc).symm.trans (by
      cases x <;> cases y <;> simp [Values.Val.cmp, Values.Val.cmp_bool, Values.Val.cmp, Int.cmp])
  subst z
  simp only [SelectOp.comp]
  split
  case h_1 n =>
    have hx := evalIntconstInvInt ha
    subst x
    have h := evalCompimmSignedInt (S := S) (ge := ge) (sp := sp) (env := env)
      (m := m) (Integers.swap_comparison c) n hb
    simpa [cmpIntSwapInt] using h
  case h_2 =>
    rename_i n _
    have hy := evalIntconstInvInt hb
    subst y
    exact evalCompimmSignedInt c n ha
  case h_3 => exact evalCompDirectInt c ha hb

private theorem evalCompu (c : Comparison) :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp) (env := env) (m := m)
      (SelectOp.compu c) (.Ocmpu c) := by
  intro le a x b y z ha hb hsrc
  have hz : z = cmpuValInt m c x y := (Option.some.inj hsrc).symm
  subst z
  simp only [SelectOp.compu]
  split
  case h_1 n =>
    have hx := evalIntconstInvInt ha
    subst x
    have h := evalCompimmUnsignedInt (S := S) (ge := ge) (sp := sp) (env := env)
      (m := m) (Integers.swap_comparison c) n hb
    simpa [cmpuValSwapIntInt (m := m)] using h
  case h_2 =>
    rename_i n _
    have hy := evalIntconstInvInt hb
    subst y
    exact evalCompimmUnsignedInt c n ha
  case h_3 => exact evalCompuDirectInt c ha hb

private theorem evalDivsBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.divs_base .Odiv := by
  intro le a x b y z ha hb h
  exact ⟨z, evalOp2Int le .Odiv a b x y z ha hb h, .lessdef_refl z⟩

private theorem evalDivuBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.divu_base .Odivu := by
  intro le a x b y z ha hb h
  refine ⟨z, evalOp2Int le .Odivu a b x y z ha hb ?_, .lessdef_refl z⟩
  cases x <;> cases y <;>
    simp [Cminor.eval_binop, Op.eval_operation, Values.Val.divu] at h ⊢ <;> assumption

private theorem evalModsBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.mods_base .Omod := by
  intro le a x b y z ha hb h
  exact ⟨z, evalOp2Int le .Omod a b x y z ha hb h, .lessdef_refl z⟩

private theorem evalModuBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.modu_base .Omodu := by
  intro le a x b y z ha hb h
  refine ⟨z, evalOp2Int le .Omodu a b x y z ha hb ?_, .lessdef_refl z⟩
  cases x <;> cases y <;>
    simp [Cminor.eval_binop, Op.eval_operation, Values.Val.modu] at h ⊢ <;> assumption

end CompCert.SelectOpproof.Old


namespace CompCert.SelectOpproof

/-! Correctness of instruction selection for operators -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import AST Integers Floats.
-- Rocq: Require Import Values Memory Builtins Globalenvs.
-- Rocq: Require Import Cminor Op CminorSel.
-- Rocq: Require Import SelectOp.
-- Lean: Cminor is not opened (its constants clash with Op's), as in CminorSel.
-- (Rocq's `Builtins` re-exports `Builtins1`: `CompCert.Builtins1` is opened for
-- `platform_builtin_sem`.)
open CompCert.Coqlib CompCert.AST CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Builtins CompCert.Globalenvs CompCert.Op CompCert.CminorSel CompCert.SelectOp
open CompCert.Builtins1

-- Rocq: Local Open Scope cminorsel_scope.

/-! # Useful lemmas and tactics -/

/-! The following are trivial lemmas and custom tactics that help
  perform backward (inversion) and forward reasoning over the evaluation
  of operator applications. -/

-- Rocq: Ltac EvalOp := eapply eval_Eop; eauto with evalexpr.

-- Rocq: Ltac InvEval1 := match goal with | [ H: (eval_expr _ _ _ _ _ (Eop _ Enil) _) |- _ ] => inv H; InvEval1 | [ H: (eval_expr _ _ _ _ _ (Eop _ (_ ::: Enil)) _) |- _ ] => inv H; InvEval1 | [ H: (eval_expr _ _ _ _ _ (Eop _ (_ ::: _ ::: Enil)) _) |- _ ] => inv H; InvEval1 | [ H: (eval_exprlist _ _ _ _ _ Enil _) |- _ ] => inv H; InvEval1 | [ H: (eval_exprlist _ _ _ _ _ (_ ::: _) _) |- _ ] => inv H; InvEval1 | _ => idtac end.

-- Rocq: Ltac InvEval2 := match goal with | [ H: (eval_operation _ _ _ nil _ = Some _) |- _ ] => simpl in H; FuncInv | [ H: (eval_operation _ _ _ (_ :: nil) _ = Some _) |- _ ] => simpl in H; FuncInv | [ H: (eval_operation _ _ _ (_ :: _ :: nil) _ = Some _) |- _ ] => simpl in H; FuncInv | [ H: (eval_operation _ _ _ (_ :: _ :: _ :: nil) _ = Some _) |- _ ] => simpl in H; FuncInv | _ => idtac end.

-- Rocq: Ltac InvEval := InvEval1; InvEval2; InvEval2; subst.

-- Rocq: Ltac TrivialExists := match goal with | [ |- exists v, _ /\ Val.lessdef ?a v ] => exists a; split; [EvalOp | auto] end.

/-! # Correctness of the smart constructors -/

section CMCONSTR

variable (ge : genv)

variable (sp : val)

variable (e : Cminor.env)

variable (m : Mem.mem)
-- Lean: the port's external-call specification, an argument of CminorSel's `eval_expr` (Rocq: the
-- global parameter `external_functions_sem`).
variable (S : ExtSpec)

/-- We now show that the code generated by "smart constructor" functions
  such as `SelectOp.notint` behaves as expected.  Continuing the
  `notint` example, we show that if the expression `e`
  evaluates to some integer value `Vint n`, then `SelectOp.notint e`
  evaluates to a value `Vint (Int.not n)` which is indeed the integer
  negation of the value of `e`.

  All proofs follow a common pattern:
- Reasoning by case over the result of the classification functions
  (such as `add_match` for integer addition), gathering additional
  information on the shape of the argument expressions in the non-default
  cases.
- Inversion of the evaluations of the arguments, exploiting the additional
  information thus gathered.
- Equational reasoning over the arithmetic operations performed,
  using the lemmas from the `Int` and `Float` modules.
- Construction of an evaluation derivation for the expression returned
  by the smart constructor. -/

def unary_constructor_sound (cstr : expr → expr) (sem : val → val) : Prop :=
  ∀ le a x,
  eval_expr S ge sp e m le a x →
  ∃ v, eval_expr S ge sp e m le (cstr a) v ∧ Val.lessdef (sem x) v

def binary_constructor_sound (cstr : expr → expr → expr) (sem : val → val → val) : Prop :=
  ∀ le a x b y,
  eval_expr S ge sp e m le a x →
  eval_expr S ge sp e m le b y →
  ∃ v, eval_expr S ge sp e m le (cstr a b) v ∧ Val.lessdef (sem x y) v

-- Lean: from the port's proofs (stated against Cminor's `evalUnop`/`evalBinop`) to Rocq's shape.
private theorem unary_of_port {cstr : expr → expr} {op : Cminor.unary_operation} {sem : val → val}
    (h : SelectOpproof.Old.UnaryConstructorSound (S := S) (ge := ge) (sp := sp) (env := e) (m := m)
      cstr op)
    (hsem : ∀ x, Cminor.eval_unop op x = some (sem x)) :
    unary_constructor_sound ge sp e m S cstr sem := by
  intro le a x ha
  exact h ha (hsem x)

private theorem binary_of_port {cstr : expr → expr → expr} {op : Cminor.binary_operation}
    {sem : val → val → val}
    (h : SelectOpproof.Old.BinaryConstructorSound (S := S) (ge := ge) (sp := sp) (env := e) (m := m)
      cstr op)
    (hsem : ∀ x y, Cminor.eval_binop op x y m = some (sem x y)) :
    binary_constructor_sound ge sp e m S cstr sem := by
  intro le a x b y ha hb
  exact h ha hb (hsem x y)

theorem eval_Olea_ptr :
    ∀ a el m,
    eval_operation ge sp (Olea_ptr a) el m = eval_addressing ge sp a el := by
  intro a el m
  simp [Olea_ptr, Archi.ptr64, Op.eval_operation, Op.eval_addressing]

-- Lean: Rocq's `Parameter symbol_is_relocatable` is an explicit argument of `addrsymbol`
-- (CONVENTIONS §4); Rocq's proof covers both values of the parameter, so does this one.
theorem eval_addrsymbol (symbol_is_relocatable : ident → Bool) :
    ∀ le id ofs,
    ∃ v, eval_expr S ge sp e m le (addrsymbol symbol_is_relocatable id ofs) v ∧
      Val.lessdef (Genv.symbol_address ge id ofs) v := by
  intro le id ofs
  refine ⟨Genv.symbol_address ge id ofs, ?_, Val.lessdef_refl _⟩
  by_cases hreloc : symbol_is_relocatable id = true
  · by_cases hofs : ofs = Ptrofs.zero
    · subst ofs
      simp only [addrsymbol, hreloc, beq_self_eq_true, ↓reduceIte]
      apply eval_expr.eval_Eop le (.Oindirectsymbol id) .Enil []
        (Genv.symbol_address ge id Ptrofs.zero) (.eval_Enil le)
      simp [eval_operation, Genv.symbol_address, Ptrofs.zero, Wrd.zero]
    · rw [show addrsymbol symbol_is_relocatable id ofs =
          .Eop (Olea_ptr (.Aindexed (Ptrofs.unsigned ofs)))
            (.Econs (.Eop (.Oindirectsymbol id) .Enil) .Enil) by
          simp [addrsymbol, one, nil, hreloc, hofs]]
      apply eval_expr.eval_Eop le
        (Olea_ptr (.Aindexed (Ptrofs.unsigned ofs)))
        (.Econs (.Eop (.Oindirectsymbol id) .Enil) .Enil)
        [Genv.symbol_address ge id Ptrofs.zero]
        (Genv.symbol_address ge id ofs)
      · exact .eval_Econs le _ .Enil _ []
          (.eval_Eop le (.Oindirectsymbol id) .Enil [] _ (.eval_Enil le) rfl)
          (.eval_Enil le)
      · simp only [Olea_ptr, Archi.ptr64, eval_operation, eval_addressing64,
          Genv.symbol_address]
        cases hs : Genv.find_symbol ge id with
        | none => simp [Genv.symbol_address, hs, Val.addl]
        | some block =>
            simp [Genv.symbol_address, hs, Ptrofs.unsigned, Ptrofs.of_int64, Ptrofs.add, Ptrofs.zero,
              Val.addl, Wrd.repr, Wrd.unsigned, Wrd.add]
            rfl
  · simp only [addrsymbol, hreloc, Bool.false_eq_true, ↓reduceIte]
    refine .eval_Eop le _ _ [] _ (.eval_Enil le) ?_
    rw [eval_Olea_ptr]
    exact eval_addressing_Aglobal ge sp id ofs

theorem eval_addrstack :
    ∀ le ofs,
    ∃ v, eval_expr S ge sp e m le (addrstack ofs) v ∧ Val.lessdef (Val.offset_ptr sp ofs) v := by
  intro le ofs
  refine ⟨Val.offset_ptr sp ofs, ?_, Val.lessdef_refl _⟩
  refine .eval_Eop le _ _ [] _ (.eval_Enil le) ?_
  rw [eval_Olea_ptr]
  exact eval_addressing_Ainstack ge sp ofs

theorem eval_notint : unary_constructor_sound ge sp e m S notint Val.notint :=
  unary_of_port ge sp e m S SelectOpproof.Old.evalNotint (fun x => by cases x <;> rfl)

theorem eval_addimm :
    ∀ n, unary_constructor_sound ge sp e m S (addimm n) (fun x => Val.add x (Vint n)) := by
  intro n le a x ha
  exact SelectOpproof.Old.evalAddimm n ha

theorem eval_add : binary_constructor_sound ge sp e m S add Val.add :=
  binary_of_port ge sp e m S SelectOpproof.Old.evalAdd (fun _ _ => rfl)

theorem eval_sub : binary_constructor_sound ge sp e m S sub Val.sub :=
  binary_of_port ge sp e m S SelectOpproof.Old.evalSub (fun x y => by cases x <;> cases y <;> rfl)

theorem eval_negint : unary_constructor_sound ge sp e m S negint Val.neg :=
  unary_of_port ge sp e m S SelectOpproof.Old.evalNegint (fun x => by cases x <;> rfl)

theorem eval_shlimm :
    ∀ n, unary_constructor_sound ge sp e m S (fun a => shlimm a n)
                                      (fun x => Val.shl x (Vint n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := SelectOpproof.Old.ShiftBitwise.evalShlimm n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_shruimm :
    ∀ n, unary_constructor_sound ge sp e m S (fun a => shruimm a n)
                                      (fun x => Val.shru x (Vint n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := SelectOpproof.Old.ShiftBitwise.evalShruimm n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_shrimm :
    ∀ n, unary_constructor_sound ge sp e m S (fun a => shrimm a n)
                                      (fun x => Val.shr x (Vint n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := SelectOpproof.Old.ShiftBitwise.evalShrimm n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_mulimm_base :
    ∀ n, unary_constructor_sound ge sp e m S (mulimm_base n) (fun x => Val.mul x (Vint n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := SelectOpproof.Old.evalMulimmBase n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_mulimm :
    ∀ n, unary_constructor_sound ge sp e m S (mulimm n) (fun x => Val.mul x (Vint n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := SelectOpproof.Old.evalMulimm n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_mul : binary_constructor_sound ge sp e m S mul Val.mul :=
  binary_of_port ge sp e m S SelectOpproof.Old.evalMul (fun x y => by cases x <;> cases y <;> rfl)

theorem eval_mulhs : binary_constructor_sound ge sp e m S mulhs Val.mulhs := by
  intro le a x b y ha hb
  obtain ⟨v, hv, hl⟩ := SelectOpproof.Old.evalMulhs ha hb
  exact ⟨v, hv, by cases x <;> cases y <;> exact hl⟩

theorem eval_mulhu : binary_constructor_sound ge sp e m S mulhu Val.mulhu := by
  intro le a x b y ha hb
  obtain ⟨v, hv, hl⟩ := SelectOpproof.Old.evalMulhu ha hb
  exact ⟨v, hv, by cases x <;> cases y <;> exact hl⟩

theorem eval_andimm :
    ∀ n, unary_constructor_sound ge sp e m S (andimm n) (fun x => Val.and x (Vint n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := SelectOpproof.Old.ShiftBitwise.evalAndimm n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_and : binary_constructor_sound ge sp e m S and Val.and :=
  binary_of_port ge sp e m S SelectOpproof.Old.ShiftBitwise.evalAnd
    (fun x y => by cases x <;> cases y <;> rfl)

theorem eval_orimm :
    ∀ n, unary_constructor_sound ge sp e m S (orimm n) (fun x => Val.or x (Vint n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := SelectOpproof.Old.ShiftBitwise.evalOrimm n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_same_expr :
    ∀ a1 a2 le v1 v2,
    same_expr_pure a1 a2 = true →
    eval_expr S ge sp e m le a1 v1 →
    eval_expr S ge sp e m le a2 v2 →
    a1 = a2 ∧ v1 = v2 := by
  intro a1 a2 le v1 v2 hsame h1 h2
  cases a1 <;> cases a2 <;> simp [same_expr_pure] at hsame
  subst hsame
  cases h1
  cases h2
  constructor
  · rfl
  · rename_i h1 h2
    exact Option.some.inj (h1.symm.trans h2)

theorem int_add_sub_eq :
    ∀ x y z, Int.add x y = z → Int.sub z x = y := by
  intro x y z h
  subst h
  rw [Int.sub_add_l, Int.sub_idem, Int.add_zero_l]

theorem eval_or : binary_constructor_sound ge sp e m S or Val.or :=
  binary_of_port ge sp e m S SelectOpproof.Old.ShiftBitwise.evalOr
    (fun x y => by cases x <;> cases y <;> rfl)

theorem eval_xorimm :
    ∀ n, unary_constructor_sound ge sp e m S (xorimm n) (fun x => Val.xor x (Vint n)) := by
  intro n le a x ha
  obtain ⟨v, hv, hl⟩ := SelectOpproof.Old.ShiftBitwise.evalXorimm n ha
  exact ⟨v, hv, by cases x <;> exact hl⟩

theorem eval_xor : binary_constructor_sound ge sp e m S xor Val.xor :=
  binary_of_port ge sp e m S SelectOpproof.Old.ShiftBitwise.evalXor
    (fun x y => by cases x <;> cases y <;> rfl)

theorem eval_divs_base :
    ∀ le a b x y z,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.divs x y = some z →
    ∃ v, eval_expr S ge sp e m le (divs_base a b) v ∧ Val.lessdef z v := by
  intro le a b x y z ha hb hz
  have hz' : Cminor.eval_binop .Odiv x y m = some z := by
    cases x <;> cases y <;> simp only [Values.Val.divs, Cminor.eval_binop] at hz ⊢ <;>
      (try contradiction) <;> revert hz <;>
      simp [Int.eq, Int.min_signed, Int.mone, Int.zero]
  exact SelectOpproof.Old.evalDivsBase ha hb hz'

theorem eval_divu_base :
    ∀ le a b x y z,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.divu x y = some z →
    ∃ v, eval_expr S ge sp e m le (divu_base a b) v ∧ Val.lessdef z v := by
  intro le a b x y z ha hb hz
  have hz' : Cminor.eval_binop .Odivu x y m = some z := by
    cases x <;> cases y <;> simp only [Values.Val.divu, Cminor.eval_binop] at hz ⊢ <;>
      (try contradiction) <;> revert hz <;>
      simp [Int.eq, Int.zero]
  exact SelectOpproof.Old.evalDivuBase ha hb hz'

theorem eval_mods_base :
    ∀ le a b x y z,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.mods x y = some z →
    ∃ v, eval_expr S ge sp e m le (mods_base a b) v ∧ Val.lessdef z v := by
  intro le a b x y z ha hb hz
  have hz' : Cminor.eval_binop .Omod x y m = some z := by
    cases x <;> cases y <;> simp only [Values.Val.mods, Cminor.eval_binop] at hz ⊢ <;>
      (try contradiction) <;> revert hz <;>
      simp [Int.eq, Int.min_signed, Int.mone, Int.zero]
  exact SelectOpproof.Old.evalModsBase ha hb hz'

theorem eval_modu_base :
    ∀ le a b x y z,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.modu x y = some z →
    ∃ v, eval_expr S ge sp e m le (modu_base a b) v ∧ Val.lessdef z v := by
  intro le a b x y z ha hb hz
  have hz' : Cminor.eval_binop .Omodu x y m = some z := by
    cases x <;> cases y <;> simp only [Values.Val.modu, Cminor.eval_binop] at hz ⊢ <;>
      (try contradiction) <;> revert hz <;>
      simp [Int.eq, Int.zero]
  exact SelectOpproof.Old.evalModuBase ha hb hz'

theorem eval_shrximm :
    ∀ le a n x z,
    eval_expr S ge sp e m le a x →
    Val.shrx x (Vint n) = some z →
    ∃ v, eval_expr S ge sp e m le (shrximm a n) v ∧ Val.lessdef z v := by
  intro le a n x z ha hz
  by_cases hn : n = 0
  · subst n
    cases x <;> simp [Values.Val.shrx] at hz
    case Vint x =>
      rcases hz with ⟨_, hresult⟩
      subst z
      refine ⟨Vint x, by simpa [shrximm] using ha, ?_⟩
      simpa [Int.shrx, Wrd.shrx, Wrd.shl, Wrd.divs, zquot, Wrd.one, Wrd.repr,
        Wrd.signed] using (Val.lessdef_refl (Vint x))
  · have hn0 : ¬(n == (0 : I32)) = true := by
      simpa only [beq_iff_eq] using hn
    refine ⟨z, ?_, Val.lessdef_refl _⟩
    rw [shrximm, if_neg hn0]
    exact .eval_Eop le (.Oshrximm n) (.Econs a .Enil) [x] z
      (.eval_Econs le a .Enil x [] ha (.eval_Enil le)) hz

theorem eval_shl : binary_constructor_sound ge sp e m S shl Val.shl :=
  binary_of_port ge sp e m S SelectOpproof.Old.ShiftBitwise.evalShl
    (fun x y => by cases x <;> cases y <;> rfl)

theorem eval_shr : binary_constructor_sound ge sp e m S shr Val.shr :=
  binary_of_port ge sp e m S SelectOpproof.Old.ShiftBitwise.evalShr
    (fun x y => by cases x <;> cases y <;> rfl)

theorem eval_shru : binary_constructor_sound ge sp e m S shru Val.shru :=
  binary_of_port ge sp e m S SelectOpproof.Old.ShiftBitwise.evalShru
    (fun x y => by cases x <;> cases y <;> rfl)

theorem eval_negf : unary_constructor_sound ge sp e m S negf Val.negf :=
  unary_of_port ge sp e m S SelectOpproof.Old.evalNegf (fun x => by cases x <;> rfl)

theorem eval_absf : unary_constructor_sound ge sp e m S absf Val.absf :=
  unary_of_port ge sp e m S SelectOpproof.Old.evalAbsf (fun x => by cases x <;> rfl)

theorem eval_addf : binary_constructor_sound ge sp e m S addf Val.addf :=
  binary_of_port ge sp e m S SelectOpproof.Old.evalAddf (fun x y => by cases x <;> cases y <;> rfl)

theorem eval_subf : binary_constructor_sound ge sp e m S subf Val.subf :=
  binary_of_port ge sp e m S SelectOpproof.Old.evalSubf (fun x y => by cases x <;> cases y <;> rfl)

theorem eval_mulf : binary_constructor_sound ge sp e m S mulf Val.mulf :=
  binary_of_port ge sp e m S SelectOpproof.Old.evalMulf (fun x y => by cases x <;> cases y <;> rfl)

theorem eval_negfs : unary_constructor_sound ge sp e m S negfs Val.negfs :=
  unary_of_port ge sp e m S SelectOpproof.Old.evalNegfs (fun x => by cases x <;> rfl)

theorem eval_absfs : unary_constructor_sound ge sp e m S absfs Val.absfs :=
  unary_of_port ge sp e m S SelectOpproof.Old.evalAbsfs (fun x => by cases x <;> rfl)

theorem eval_addfs : binary_constructor_sound ge sp e m S addfs Val.addfs :=
  binary_of_port ge sp e m S SelectOpproof.Old.evalAddfs (fun x y => by cases x <;> cases y <;> rfl)

theorem eval_subfs : binary_constructor_sound ge sp e m S subfs Val.subfs :=
  binary_of_port ge sp e m S SelectOpproof.Old.evalSubfs (fun x y => by cases x <;> cases y <;> rfl)

theorem eval_mulfs : binary_constructor_sound ge sp e m S mulfs Val.mulfs :=
  binary_of_port ge sp e m S SelectOpproof.Old.evalMulfs (fun x y => by cases x <;> cases y <;> rfl)

section COMP_IMM

variable (default : comparison → int → condition)

variable (intsem : comparison → int → int → Bool)

variable (sem : comparison → val → val → val)

variable (sem_int : ∀ c x y, sem c (Vint x) (Vint y) = Val.of_bool (intsem c x y))

variable (sem_undef : ∀ c v, sem c Vundef v = Vundef)

variable (sem_eq : ∀ x y, sem Ceq (Vint x) (Vint y) = Val.of_bool (Int.eq x y))

variable (sem_ne : ∀ x y, sem Cne (Vint x) (Vint y) = Val.of_bool (!(Int.eq x y)))

variable (sem_default : ∀ c v n, sem c v (Vint n) =
  Val.of_optbool (eval_condition (default c n) [v] m))

-- Lean: evaluation of an operator applied to evaluated arguments (Rocq: `EvalOp`).
private theorem eval_Eop_of {le : letenv} {op : operation} {al : exprlist} {vl : List val}
    {v : val} (hal : eval_exprlist S ge sp e m le al vl)
    (hop : eval_operation ge sp op vl m = some v) :
    eval_expr S ge sp e m le (.Eop op al) v :=
  .eval_Eop le op al vl v hal hop

private theorem eval_one {le : letenv} {a : expr} {v : val} (ha : eval_expr S ge sp e m le a v) :
    eval_exprlist S ge sp e m le (one a) [v] :=
  .eval_Econs le a .Enil v [] ha (.eval_Enil le)

private theorem of_bool_lessdef_cmp (b : Bool) :
    Val.lessdef (Val.of_bool b) (Vint (if b then 1 else 0)) := by
  cases b <;> exact Val.lessdef_refl _

include sem_int sem_undef sem_eq sem_ne sem_default in

theorem eval_compimm :
    ∀ le c a n2 x,
    eval_expr S ge sp e m le a x →
    ∃ v, eval_expr S ge sp e m le (compimm default intsem c a n2) v
           ∧ Val.lessdef (sem c x (Vint n2)) v := by
  intro le c a n2 x ha
  unfold compimm
  split
  · -- constant
    rename_i n1
    cases ha with
    | eval_Eop _ _ _ vl _ hal hop =>
      cases hal
      cases hop
      refine ⟨_, eval_Eop_of ge sp e m S (.eval_Enil le) rfl, ?_⟩
      rw [sem_int]
      exact of_bool_lessdef_cmp _
  · -- eq cmp
    rename_i cond args
    cases ha with
    | eval_Eop _ _ _ vl _ hal hop =>
      cases hop
      split
      · rename_i h0
        have h0 : n2 = 0 := by simpa only [beq_iff_eq] using h0
        subst n2
        refine ⟨_, eval_Eop_of ge sp e m S hal rfl, ?_⟩
        simp only [eval_negate_condition]
        cases eval_condition cond vl m with
        | none => simp only [Val.of_optbool]; rw [sem_undef]; exact Val.lessdef_undef _
        | some b => cases b <;> (simp only [Val.of_optbool, Vtrue, Vfalse]; rw [sem_eq]; exact Val.lessdef_refl _)
      · split
        · rename_i h1
          have h1 : n2 = 1 := by simpa only [beq_iff_eq] using h1
          subst n2
          refine ⟨_, eval_Eop_of ge sp e m S hal rfl, ?_⟩
          cases eval_condition cond vl m with
          | none => simp only [Val.of_optbool]; rw [sem_undef]; exact Val.lessdef_undef _
          | some b => cases b <;> (simp only [Val.of_optbool, Vtrue, Vfalse]; rw [sem_eq]; exact Val.lessdef_refl _)
        · rename_i h0 h1
          refine ⟨_, eval_Eop_of ge sp e m S (.eval_Enil le) rfl, ?_⟩
          cases eval_condition cond vl m with
          | none => simp only [Val.of_optbool]; rw [sem_undef]; exact Val.lessdef_undef _
          | some b =>
            have h0' : Int.zero ≠ n2 := fun h => h0 (by simp [← h, Int.zero])
            have h1' : Int.one ≠ n2 := fun h => h1 (by simp [← h, Int.one])
            cases b <;> (simp only [Val.of_optbool, Vtrue, Vfalse]; rw [sem_eq]) <;>
              simp only [Int.eq_false _ _ h0', Int.eq_false _ _ h1'] <;> exact Val.lessdef_refl _
  · -- ne cmp
    rename_i cond args
    cases ha with
    | eval_Eop _ _ _ vl _ hal hop =>
      cases hop
      split
      · rename_i h0
        have h0 : n2 = 0 := by simpa only [beq_iff_eq] using h0
        subst n2
        refine ⟨_, eval_Eop_of ge sp e m S hal rfl, ?_⟩
        cases eval_condition cond vl m with
        | none => simp only [Val.of_optbool]; rw [sem_undef]; exact Val.lessdef_undef _
        | some b => cases b <;> (simp only [Val.of_optbool, Vtrue, Vfalse]; rw [sem_ne]; exact Val.lessdef_refl _)
      · split
        · rename_i h1
          have h1 : n2 = 1 := by simpa only [beq_iff_eq] using h1
          subst n2
          refine ⟨_, eval_Eop_of ge sp e m S hal rfl, ?_⟩
          simp only [eval_negate_condition]
          cases eval_condition cond vl m with
          | none => simp only [Val.of_optbool]; rw [sem_undef]; exact Val.lessdef_undef _
          | some b => cases b <;> (simp only [Val.of_optbool, Vtrue, Vfalse]; rw [sem_ne]; exact Val.lessdef_refl _)
        · rename_i h0 h1
          refine ⟨_, eval_Eop_of ge sp e m S (.eval_Enil le) rfl, ?_⟩
          cases eval_condition cond vl m with
          | none => simp only [Val.of_optbool]; rw [sem_undef]; exact Val.lessdef_undef _
          | some b =>
            have h0' : Int.zero ≠ n2 := fun h => h0 (by simp [← h, Int.zero])
            have h1' : Int.one ≠ n2 := fun h => h1 (by simp [← h, Int.one])
            cases b <;> (simp only [Val.of_optbool, Vtrue, Vfalse]; rw [sem_ne]) <;>
              simp only [Int.eq_false _ _ h0', Int.eq_false _ _ h1'] <;> exact Val.lessdef_refl _
  · -- eq andimm
    split
    · rename_i n1 t h0
      have h0 : n2 = 0 := by simpa only [beq_iff_eq] using h0
      subst n2
      cases ha with
      | eval_Eop _ _ _ vl _ hal hop =>
        cases hal with
        | eval_Econs _ _ _ v1 _ ht hnil =>
          cases hnil
          cases hop
          refine ⟨_, eval_Eop_of ge sp e m S (eval_one ge sp e m S ht) rfl, ?_⟩
          cases v1 <;> simp only [Val.and] <;> try (rw [sem_undef]; exact Val.lessdef_undef _)
          rw [sem_eq]
          change Val.lessdef (Val.of_bool (Int.eq (Int.and _ n1) Int.zero)) _
          simp only [eval_condition, Val.maskzero_bool]
          cases Int.eq (Int.and _ n1) Int.zero <;> exact Val.lessdef_refl _
    · exact ⟨_, eval_Eop_of ge sp e m S (eval_one ge sp e m S ha) rfl, by
        rw [sem_default]; exact Val.lessdef_refl _⟩
  · -- ne andimm
    split
    · rename_i n1 t h0
      have h0 : n2 = 0 := by simpa only [beq_iff_eq] using h0
      subst n2
      cases ha with
      | eval_Eop _ _ _ vl _ hal hop =>
        cases hal with
        | eval_Econs _ _ _ v1 _ ht hnil =>
          cases hnil
          cases hop
          refine ⟨_, eval_Eop_of ge sp e m S (eval_one ge sp e m S ht) rfl, ?_⟩
          cases v1 <;> simp only [Val.and] <;> try (rw [sem_undef]; exact Val.lessdef_undef _)
          rw [sem_ne]
          change Val.lessdef (Val.of_bool (!Int.eq (Int.and _ n1) Int.zero)) _
          simp only [eval_condition, Val.maskzero_bool]
          cases Int.eq (Int.and _ n1) Int.zero <;> exact Val.lessdef_refl _
    · exact ⟨_, eval_Eop_of ge sp e m S (eval_one ge sp e m S ha) rfl, by
        rw [sem_default]; exact Val.lessdef_refl _⟩
  · -- default
    exact ⟨_, eval_Eop_of ge sp e m S (eval_one ge sp e m S ha) rfl, by
      rw [sem_default]; exact Val.lessdef_refl _⟩

variable (sem_swap : ∀ c x y, sem (swap_comparison c) x y = sem c y x)

include sem_int sem_undef sem_eq sem_ne sem_default sem_swap in

theorem eval_compimm_swap :
    ∀ le c a n2 x,
    eval_expr S ge sp e m le a x →
    ∃ v, eval_expr S ge sp e m le (compimm default intsem (swap_comparison c) a n2) v
           ∧ Val.lessdef (sem c (Vint n2) x) v := by
  intro le c a n2 x ha
  rw [← sem_swap]
  exact eval_compimm ge sp e m S default intsem sem sem_int sem_undef sem_eq sem_ne sem_default
    le (swap_comparison c) a n2 x ha

end COMP_IMM

theorem eval_comp :
    ∀ c, binary_constructor_sound ge sp e m S (comp c) (Val.cmp c) := fun c =>
  binary_of_port ge sp e m S (SelectOpproof.Old.evalComp c)
    (fun _ _ => rfl)

theorem eval_compu :
    ∀ c, binary_constructor_sound ge sp e m S (compu c) (Val.cmpu (Mem.valid_pointer m) c) := fun c =>
  binary_of_port ge sp e m S (SelectOpproof.Old.evalCompu c)
    (fun _ _ => rfl)

theorem eval_compf :
    ∀ c, binary_constructor_sound ge sp e m S (compf c) (Val.cmpf c) := fun c =>
  binary_of_port ge sp e m S (SelectOpproof.Old.evalCompf c)
    (fun _ _ => rfl)

theorem eval_compfs :
    ∀ c, binary_constructor_sound ge sp e m S (compfs c) (Val.cmpfs c) := fun c =>
  binary_of_port ge sp e m S (SelectOpproof.Old.evalCompfs c)
    (fun _ _ => rfl)

theorem eval_cast8signed : unary_constructor_sound ge sp e m S cast8signed (Val.sign_ext 8) :=
  unary_of_port ge sp e m S SelectOpproof.Old.evalCast8signed (fun _ => rfl)

theorem eval_cast8unsigned : unary_constructor_sound ge sp e m S cast8unsigned (Val.zero_ext 8) :=
  unary_of_port ge sp e m S SelectOpproof.Old.ShiftBitwise.evalCast8unsigned (fun _ => rfl)

theorem eval_cast16signed : unary_constructor_sound ge sp e m S cast16signed (Val.sign_ext 16) :=
  unary_of_port ge sp e m S SelectOpproof.Old.evalCast16signed (fun _ => rfl)

theorem eval_cast16unsigned : unary_constructor_sound ge sp e m S cast16unsigned (Val.zero_ext 16) :=
  unary_of_port ge sp e m S SelectOpproof.Old.ShiftBitwise.evalCast16unsigned (fun _ => rfl)

theorem eval_select :
    ∀ le ty cond al vl a1 v1 a2 v2,
    select_supported ty = true →
    eval_exprlist S ge sp e m le al vl →
    eval_expr S ge sp e m le a1 v1 →
    eval_expr S ge sp e m le a2 v2 →
    ∃ v,
       eval_expr S ge sp e m le (select ty cond al a1 a2) v
    ∧ Val.lessdef (Val.select (eval_condition cond vl m) v1 v2 ty) v := by
  intro le ty cond al vl a1 v1 a2 v2 _ hal h1 h2
  unfold select
  cases hs : select_swap cond
  · refine ⟨_, .eval_Eop le _ _ (v1 :: v2 :: vl) _
      (.eval_Econs le _ _ _ _ h1 (.eval_Econs le _ _ _ _ h2 hal)) rfl, Val.lessdef_refl _⟩
  · refine ⟨_, .eval_Eop le _ _ (v2 :: v1 :: vl) _
      (.eval_Econs le _ _ _ _ h2 (.eval_Econs le _ _ _ _ h1 hal)) rfl, ?_⟩
    simp only [eval_negate_condition]
    cases eval_condition cond vl m with
    | none => exact Val.lessdef_refl _
    | some b => cases b <;> exact Val.lessdef_refl _

theorem eval_singleoffloat : unary_constructor_sound ge sp e m S singleoffloat Val.singleoffloat :=
  unary_of_port ge sp e m S SelectOpproof.Old.evalSingleoffloat (fun x => by cases x <;> rfl)

theorem eval_floatofsingle : unary_constructor_sound ge sp e m S floatofsingle Val.floatofsingle :=
  unary_of_port ge sp e m S SelectOpproof.Old.evalFloatofsingle (fun x => by cases x <;> rfl)

theorem eval_intoffloat :
    ∀ le a x y,
    eval_expr S ge sp e m le a x →
    Val.intoffloat x = some y →
    ∃ v, eval_expr S ge sp e m le (intoffloat a) v ∧ Val.lessdef y v := by
  intro le a x y ha hy
  have hy' : Cminor.eval_unop .Ointoffloat x = some y := hy
  exact SelectOpproof.Old.evalIntoffloat ha hy'

theorem eval_floatofint :
    ∀ le a x y,
    eval_expr S ge sp e m le a x →
    Val.floatofint x = some y →
    ∃ v, eval_expr S ge sp e m le (floatofint a) v ∧ Val.lessdef y v := by
  intro le a x y ha hy
  have hy' : Cminor.eval_unop .Ofloatofint x = some y := hy
  exact SelectOpproof.Old.evalFloatofint ha hy'

theorem eval_intuoffloat :
    ∀ le a x y,
    eval_expr S ge sp e m le a x →
    Val.intuoffloat x = some y →
    ∃ v, eval_expr S ge sp e m le (intuoffloat a) v ∧ Val.lessdef y v := by
  intro le a x y ha hy
  have hy' : Cminor.eval_unop .Ointuoffloat x = some y := hy
  exact SelectOpproof.Old.evalIntuoffloat ha hy'

theorem eval_floatofintu :
    ∀ le a x y,
    eval_expr S ge sp e m le a x →
    Val.floatofintu x = some y →
    ∃ v, eval_expr S ge sp e m le (floatofintu a) v ∧ Val.lessdef y v := by
  intro le a x y ha hy
  have hy' : Cminor.eval_unop .Ofloatofintu x = some y := hy
  exact SelectOpproof.Old.evalFloatofintu ha hy'

theorem eval_intofsingle :
    ∀ le a x y,
    eval_expr S ge sp e m le a x →
    Val.intofsingle x = some y →
    ∃ v, eval_expr S ge sp e m le (intofsingle a) v ∧ Val.lessdef y v := by
  intro le a x y ha hy
  have hy' : Cminor.eval_unop .Ointofsingle x = some y := hy
  exact SelectOpproof.Old.evalIntofsingle ha hy'

theorem eval_singleofint :
    ∀ le a x y,
    eval_expr S ge sp e m le a x →
    Val.singleofint x = some y →
    ∃ v, eval_expr S ge sp e m le (singleofint a) v ∧ Val.lessdef y v := by
  intro le a x y ha hy
  have hy' : Cminor.eval_unop .Osingleofint x = some y := hy
  exact SelectOpproof.Old.evalSingleofint ha hy'

theorem eval_intuofsingle :
    ∀ le a x y,
    eval_expr S ge sp e m le a x →
    Val.intuofsingle x = some y →
    ∃ v, eval_expr S ge sp e m le (intuofsingle a) v ∧ Val.lessdef y v := by
  intro le a x y ha hy
  have hy' : Cminor.eval_unop .Ointuofsingle x = some y := hy
  exact SelectOpproof.Old.evalIntuofsingle ha hy'

theorem eval_singleofintu :
    ∀ le a x y,
    eval_expr S ge sp e m le a x →
    Val.singleofintu x = some y →
    ∃ v, eval_expr S ge sp e m le (singleofintu a) v ∧ Val.lessdef y v := by
  intro le a x y ha hy
  have hy' : Cminor.eval_unop .Osingleofintu x = some y := hy
  exact SelectOpproof.Old.evalSingleofintu ha hy'

theorem eval_addressing :
    ∀ le chunk a v b ofs,
    eval_expr S ge sp e m le a v →
    v = Vptr b ofs →
    match addressing chunk a with
    | (mode, args) =>
      ∃ vl,
      eval_exprlist S ge sp e m le args vl ∧
      eval_addressing ge sp mode vl = some v := by
  intro le chunk a v b ofs ha hv
  subst v
  by_cases hs : ∃ addr args,
      a = .Eop (.Oleal addr) args ∧ addressing_valid addr = true
  · obtain ⟨addr, args, rfl, hvalid⟩ := hs
    cases ha with
    | eval_Eop _ _ _ values _ hargs hop =>
        simp only [SelectOp.addressing, Archi.ptr64, Bool.true_and, hvalid, if_true]
        exact ⟨values, hargs, hop⟩
  · have hselected : SelectOp.addressing chunk a = (.Aindexed 0, .Econs a .Enil) := by
      simp only [SelectOp.addressing]
      cases a with
      | Eop op args => cases op <;> simp_all [Archi.ptr64, one]
      | _ => rfl
    rw [hselected]
    refine ⟨[Vptr b ofs], .eval_Econs le a .Enil (Vptr b ofs) [] ha (.eval_Enil le), ?_⟩
    simp only [Op.eval_addressing, Op.eval_addressing64, Archi.ptr64,
      CompCert.Archi.ptr64, if_true, Val.addl, Ptrofs.of_int64, Wrd.unsigned]
    congr 3
    exact BitVec.add_zero ofs

theorem eval_builtin_arg_addr :
    ∀ addr al vl v,
    eval_exprlist S ge sp e m [] al vl →
    Op.eval_addressing ge sp addr vl = some v →
    CminorSel.eval_builtin_arg S ge sp e m (builtin_arg_addr addr al) v := by
  intro addr args values value hargs haddr
  have heval : CminorSel.eval_expr S ge sp e m []
      (.Eop (Olea_ptr addr) args) value := by
    apply CminorSel.eval_expr.eval_Eop [] _ args values value hargs
    simpa [Olea_ptr, Archi.ptr64, CompCert.Archi.ptr64,
      eval_operation, Op.eval_addressing] using haddr
  cases addr with
  | Aindexed ofs =>
      cases args with
      | Enil => exact .eval_BA _ value heval
      | Econs arg tail =>
          cases tail with
          | Econs arg₂ rest => exact .eval_BA _ value heval
          | Enil =>
              cases hargs with
              | eval_Econs _ _ _ argValue values harg htail =>
                  cases htail
                  simp [Op.eval_addressing, eval_addressing64,
                    Archi.ptr64, CompCert.Archi.ptr64] at haddr
                  subst value
                  simpa [builtin_arg_addr, Archi.ptr64,
                    CompCert.Archi.ptr64] using
                    (CminorSel.eval_builtin_arg.eval_BA_addptr
                      (.BA arg) argValue (.BA_long (Wrd.repr 64 ofs))
                      (.Vlong (Wrd.repr 64 ofs))
                      (.eval_BA arg argValue harg) (.eval_BA_long (Wrd.repr 64 ofs)))
  | Aglobal id ofs =>
      cases args with
      | Econs arg tail => exact .eval_BA _ value heval
      | Enil =>
          cases hargs
          simp [Op.eval_addressing, eval_addressing64,
            Archi.ptr64, CompCert.Archi.ptr64] at haddr
          cases haddr
          exact .eval_BA_addrglobal id ofs
  | Ainstack ofs =>
      cases args with
      | Econs arg tail => exact .eval_BA _ value heval
      | Enil =>
          cases hargs
          simp [Op.eval_addressing, eval_addressing64,
            Archi.ptr64, CompCert.Archi.ptr64] at haddr
          cases haddr
          exact .eval_BA_addrstack ofs
  | _ => exact .eval_BA _ value heval

theorem eval_builtin_arg :
    ∀ a v,
    eval_expr S ge sp e m [] a v →
    CminorSel.eval_builtin_arg S ge sp e m (builtin_arg a) v := by
  intro expr value heval
  cases expr with
  | Evar id => exact .eval_BA (.Evar id) value heval
  | Econdition cond ifso ifnot => exact .eval_BA (.Econdition cond ifso ifnot) value heval
  | Elet first body => exact .eval_BA (.Elet first body) value heval
  | Eletvar index => exact .eval_BA (.Eletvar index) value heval
  | Ebuiltin ef args => exact .eval_BA (.Ebuiltin ef args) value heval
  | Eexternal id sig args => exact .eval_BA (.Eexternal id sig args) value heval
  | Eop op args =>
      cases op <;> try { exact .eval_BA _ value heval }
      case Ointconst n =>
        cases args with
        | Enil =>
            cases heval with
            | eval_Eop _ _ _ values _ hargs hop =>
                cases hargs
                cases hop
                exact .eval_BA_int n
        | Econs head tail => exact .eval_BA _ value heval
      case Olongconst n =>
        cases args with
        | Enil =>
            cases heval with
            | eval_Eop _ _ _ values _ hargs hop =>
                cases hargs
                cases hop
                exact .eval_BA_long n
        | Econs head tail => exact .eval_BA _ value heval
      case Oleal addr =>
        cases heval with
        | eval_Eop _ _ _ values _ hargs hop =>
            simpa [SelectOp.builtin_arg, Archi.ptr64,
              CompCert.Archi.ptr64] using eval_builtin_arg_addr ge sp e m S _ _ _ _ hargs hop
      case Omakelong =>
        cases args with
        | Enil => exact .eval_BA _ value heval
        | Econs high tail =>
            cases tail with
            | Enil => simpa [SelectOp.builtin_arg] using
                (CminorSel.eval_builtin_arg.eval_BA _ value heval)
            | Econs low rest =>
              cases rest with
              | Econs extra tail => simpa [SelectOp.builtin_arg] using
                  (CminorSel.eval_builtin_arg.eval_BA _ value heval)
              | Enil =>
                cases heval with
                | eval_Eop _ _ _ values _ hargs hop =>
                    cases hargs with
                    | eval_Econs _ _ _ highValue values hhigh htail =>
                      cases htail with
                      | eval_Econs _ _ _ lowValue values hlow hnil =>
                        cases hnil
                        cases hop
                        cases high <;> try {
                          exact .eval_BA_splitlong _ _ highValue lowValue
                            hhigh hlow }
                        case Eop highOp highArgs =>
                          cases highOp <;> try {
                            exact .eval_BA_splitlong _ _ highValue lowValue
                              hhigh hlow }
                          case Ointconst hi =>
                            cases highArgs with
                            | Econs _ _ =>
                                exact .eval_BA_splitlong _ _ highValue lowValue hhigh hlow
                            | Enil =>
                              cases low <;> try {
                                exact .eval_BA_splitlong _ _ highValue lowValue hhigh hlow }
                              case Eop lowOp lowArgs =>
                                cases lowOp <;> try {
                                  exact .eval_BA_splitlong _ _ highValue lowValue hhigh hlow }
                                case Ointconst lo =>
                                  cases lowArgs with
                                  | Econs _ _ =>
                                      exact .eval_BA_splitlong _ _ highValue lowValue hhigh hlow
                                  | Enil =>
                                      have hhi : highValue = .Vint hi := by
                                        cases hhigh with
                                        | eval_Eop _ _ _ highValues _ highArgs highOp =>
                                            cases highArgs
                                            simpa [eval_operation] using highOp.symm
                                      have hlo : lowValue = .Vint lo := by
                                        cases hlow with
                                        | eval_Eop _ _ _ lowValues _ lowArgs lowOp =>
                                            cases lowArgs
                                            simpa [eval_operation] using lowOp.symm
                                      subst highValue
                                      subst lowValue
                                      change CminorSel.eval_builtin_arg S ge sp e m
                                        (.BA_long (Int64.ofwords hi lo))
                                        (.Vlong (Int64.ofwords hi lo))
                                      exact .eval_BA_long (Int64.ofwords hi lo)
  | Eload chunk addr args =>
      cases addr <;> try { exact .eval_BA _ value heval }
      case Aglobal id ofs =>
        cases args with
        | Enil =>
            cases heval with
            | eval_Eload _ _ _ _ values vaddr _ hargs haddr hread =>
                cases hargs
                simp [Op.eval_addressing, eval_addressing64,
                  Archi.ptr64, CompCert.Archi.ptr64] at haddr
                subst vaddr
                exact .eval_BA_loadglobal chunk id ofs value hread
        | Econs head tail => exact .eval_BA _ value heval
      case Ainstack ofs =>
        cases args with
        | Enil =>
            cases heval with
            | eval_Eload _ _ _ _ values vaddr _ hargs haddr hread =>
                cases hargs
                cases haddr
                exact .eval_BA_loadstack chunk ofs value hread
        | Econs head tail => exact .eval_BA _ value heval

/-- Platform-specific known builtins -/

theorem eval_platform_builtin :
    ∀ bf al a vl v le,
    platform_builtin bf al = some a →
    eval_exprlist S ge sp e m le al vl →
    platform_builtin_sem bf vl = some v →
    ∃ v', eval_expr S ge sp e m le a v' ∧ Val.lessdef v v' := by
  intro bf al a vl v le hsel hargs hsem
  cases bf <;> rcases al with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, al⟩⟩⟩ <;>
    simp only [SelectOp.platform_builtin, Option.some.injEq, reduceCtorEq] at hsel <;> subst hsel <;>
    rcases hargs with _ | ⟨_, _, _, v1, _, h1, _ | ⟨_, _, _, v2, _, h2, hnil⟩⟩ <;>
    cases hnil <;>
    refine ⟨_, .eval_Eop le _ _ [v1, v2] _
      (.eval_Econs le _ _ _ _ h1 (.eval_Econs le _ _ _ _ h2 (.eval_Enil le))) rfl, ?_⟩ <;>
    cases v1 <;> cases v2 <;>
    simp [Builtins1.platform_builtin_sem, Builtins0.mkbuiltin_n2t, Builtins0.mkbuiltin_v2t, Builtins0.proj_num, Builtins0.inj_num] at hsem <;> subst hsem <;>
    first | exact Val.lessdef_undef _ | exact Val.lessdef_refl _

end CMCONSTR

end CompCert.SelectOpproof

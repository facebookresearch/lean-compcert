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
import CompCert.lib.Zbits
import CompCert.lib.Integers
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.x86.Op
import CompCert.x86.SelectOp
import CompCert.x86.SelectOpproof
import CompCert.backend.SplitLong
import CompCert.backend.SplitLongproof
import CompCert.x86.SelectLong
import CompCert.x86.SelectLongproof
import CompCert.backend.SelectDiv
import CompCert.backend.CminorSel
import CompCert.lean.support.IntegersPort

-- Lean: `simp` unfolds the `Wrd` layer of lib/Integers (`Int.zero` is `0`, ...).
attribute [local simp] CompCert.Wrd.add CompCert.Wrd.sub CompCert.Wrd.zero CompCert.Wrd.one CompCert.Wrd.eq

-- Lean port of CompCert 3.17 backend/SelectDivproof.v; differences: see docs/mirror/ADAPTATIONS.md

/-! Lean: the previous port's proofs of the division smart constructors, private in namespace
`CompCert.SelectDivproof.Old`, with their former statements (against Cminor's `eval_binop`; private
names that clashed between the modules carry a suffix): Rocq's theorems below are derived from them.
The facts they use about the smart constructors of x86/SelectOp and x86/SelectLong are derived from
Rocq's theorems of `SelectOpproof` and `SelectLongproof` (namespace `Old.Opb`, class `Old.LongFacts`
below). -/

/-! Correctness building blocks for division strength reduction. -/

-- Lean: the 64-bit shift amount and `Val.shrlu` stated with it.
namespace CompCert.SelectDivproof.Old

open CompCert.SelectDiv

-- Lean: the bound `Int.iwordsize` of Rocq's `Val.shl`/`Val.shr`/`Val.shru`, as the proofs below
-- write it (`Wrd.repr 32 32`).
private theorem iwordsize_eq : Int.iwordsize = Wrd.repr 32 32 := rfl

private def shiftAmount64 (n2 : I32) : Option I64 :=
  if Wrd.ltu n2 (Wrd.repr 32 64) then some (Wrd.repr 64 (Wrd.unsigned n2)) else none

private theorem shrlu_eq_amount (v1 v2 : Values.val) : Values.Val.shrlu v1 v2 =
    match v1, v2 with
    | .Vlong n1, .Vint n2 =>
        match shiftAmount64 n2 with | some k => .Vlong (Wrd.shru n1 k) | none => .Vundef
    | _, _ => .Vundef := by
  cases v1 <;> cases v2 <;> simp only [Values.Val.shrlu]
  rename_i n1 n2
  have h : (Wrd.repr 64 (Wrd.unsigned n2)).toNat = n2.toNat := by
    have := n2.isLt
    simp only [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt]
    omega
  simp only [shiftAmount64]
  have hi : Int64.iwordsize' = Wrd.repr 32 64 := rfl
  rw [hi]
  split <;> simp [Int64.shru', Wrd.shru, h]

end CompCert.SelectDivproof.Old

/-! Lean: the facts about the smart constructors of x86/SelectOp and x86/SelectLong that the proofs
below use, in the previous port's shape (`BinaryConstructorSound`: the premise is Cminor's
`eval_binop`), derived from Rocq's theorems of `SelectOpproof` (any global environment) and
`SelectLongproof` (the global environment of a program, bundled in the class `LongFacts`, whose
instance at `Genv.globalenv prog` is given by `SelectLongproof.eval_*`). -/

namespace CompCert.SelectDivproof.Old

open CminorSel

-- Lean: the previous port's contract of a binary smart constructor (formerly
-- `BinaryConstructorSound`/`BinaryConstructorSound`).
private def BinaryConstructorSound {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env}
    {m : Mem.mem} (cstr : expr → expr → expr) (op : Cminor.binary_operation) : Prop :=
  ∀ {le a x b y z}, eval_expr S ge sp env m le a x → eval_expr S ge sp env m le b y →
    Cminor.eval_binop op x y m = some z →
    ∃ v, eval_expr S ge sp env m le (cstr a b) v ∧ Values.Val.lessdef z v

-- Lean: Rocq's `binary_constructor_sound cstr sem` with `eval_binop op x y m = some (sem x y)` gives
-- the previous shape.
private theorem bcs_of_total {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env}
    {m : Mem.mem} {cstr : expr → expr → expr} {op : Cminor.binary_operation}
    {sem : Values.val → Values.val → Values.val}
    (hsem : ∀ x y, Cminor.eval_binop op x y m = some (sem x y))
    (h : ∀ le a x b y, eval_expr S ge sp env m le a x → eval_expr S ge sp env m le b y →
      ∃ v, eval_expr S ge sp env m le (cstr a b) v ∧ Values.Val.lessdef (sem x y) v) :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp) (env := env) (m := m) cstr op := by
  intro le a x b y z ha hb hop
  rw [hsem] at hop
  cases hop
  exact h le a x b y ha hb

-- Lean: Rocq's `partial_binary_constructor_sound cstr sem` with `eval_binop op x y m = sem x y`.
private theorem bcs_of_partial {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env}
    {m : Mem.mem} {cstr : expr → expr → expr} {op : Cminor.binary_operation}
    {sem : Values.val → Values.val → Option Values.val}
    (hsem : ∀ x y, Cminor.eval_binop op x y m = sem x y)
    (h : ∀ le a x b y z, eval_expr S ge sp env m le a x → eval_expr S ge sp env m le b y →
      sem x y = some z → ∃ v, eval_expr S ge sp env m le (cstr a b) v ∧ Values.Val.lessdef z v) :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp) (env := env) (m := m) cstr op := by
  intro le a x b y z ha hb hop
  rw [hsem] at hop
  exact h le a x b y z ha hb hop

namespace Opb

variable {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env} {m : Mem.mem}

private theorem evalAdd : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.add .Oadd :=
  bcs_of_total (fun _ _ => rfl) (SelectOpproof.eval_add ge sp env m S)

private theorem evalMulf : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.mulf .Omulf :=
  bcs_of_total (fun _ _ => rfl) (SelectOpproof.eval_mulf ge sp env m S)

private theorem evalMulfs : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.mulfs .Omulfs :=
  bcs_of_total (fun _ _ => rfl) (SelectOpproof.eval_mulfs ge sp env m S)

private theorem evalDivfDirect : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) (fun a b => .Eop .Odivf (SelectOp.two a b)) .Odivf := by
  intro le a x b y z ha hb hop
  exact ⟨z, .eval_Eop le .Odivf _ [x, y] z
    (.eval_Econs le a _ x [y] ha (.eval_Econs le b .Enil y [] hb (.eval_Enil le))) hop,
    .lessdef_refl z⟩

private theorem evalDivfsDirect : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) (fun a b => .Eop .Odivfs (SelectOp.two a b)) .Odivfs := by
  intro le a x b y z ha hb hop
  exact ⟨z, .eval_Eop le .Odivfs _ [x, y] z
    (.eval_Econs le a _ x [y] ha (.eval_Econs le b .Enil y [] hb (.eval_Enil le))) hop,
    .lessdef_refl z⟩

private theorem evalDivsBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.divs_base .Odiv :=
  bcs_of_partial (fun _ _ => rfl)
    (fun le a x b y z => SelectOpproof.eval_divs_base ge sp env m S le a b x y z)

private theorem evalDivuBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.divu_base .Odivu :=
  bcs_of_partial (fun _ _ => rfl)
    (fun le a x b y z => SelectOpproof.eval_divu_base ge sp env m S le a b x y z)

private theorem evalModsBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.mods_base .Omod :=
  bcs_of_partial (fun _ _ => rfl)
    (fun le a x b y z => SelectOpproof.eval_mods_base ge sp env m S le a b x y z)

private theorem evalModuBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectOp.modu_base .Omodu :=
  bcs_of_partial (fun _ _ => rfl)
    (fun le a x b y z => SelectOpproof.eval_modu_base ge sp env m S le a b x y z)

private theorem evalMulhs {le : letenv} {a b : expr} {x y : Values.val}
    (ha : eval_expr S ge sp env m le a x) (hb : eval_expr S ge sp env m le b y) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.mulhs a b) result ∧
      Values.Val.lessdef (Values.Val.mulhs x y) result :=
  SelectOpproof.eval_mulhs ge sp env m S le a x b y ha hb

private theorem evalMulhu {le : letenv} {a b : expr} {x y : Values.val}
    (ha : eval_expr S ge sp env m le a x) (hb : eval_expr S ge sp env m le b y) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.mulhu a b) result ∧
      Values.Val.lessdef (Values.Val.mulhu x y) result :=
  SelectOpproof.eval_mulhu ge sp env m S le a x b y ha hb

private theorem evalMulimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.mulimm n arg) result ∧
      Values.Val.lessdef (Values.Val.mul value (.Vint n)) result :=
  SelectOpproof.eval_mulimm ge sp env m S n le arg value harg

private theorem evalShruimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.shruimm arg n) result ∧
      Values.Val.lessdef (Values.Val.shru value (.Vint n)) result :=
  SelectOpproof.eval_shruimm ge sp env m S n le arg value harg

private theorem evalShrimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.shrimm arg n) result ∧
      Values.Val.lessdef (Values.Val.shr value (.Vint n)) result :=
  SelectOpproof.eval_shrimm ge sp env m S n le arg value harg

private theorem evalAndimm (n : I32) {le : letenv} {arg : expr} {value : Values.val}
    (harg : eval_expr S ge sp env m le arg value) :
    ∃ result, eval_expr S ge sp env m le (SelectOp.andimm n arg) result ∧
      Values.Val.lessdef (Values.Val.and value (.Vint n)) result :=
  SelectOpproof.eval_andimm ge sp env m S n le arg value harg

end Opb

-- Lean: the facts about x86/SelectLong used below (Rocq's `SelectLongproof.eval_*` hold at the global
-- environment of a program: instance `longFacts_globalenv`).
private class LongFacts (S : ExtSpec) (ge : genv) (sp : Values.val) (env : Cminor.env) (m : Mem.mem)
    (hf : SplitLong.helper_functions) : Prop where
  evalLongconst : ∀ (le : letenv) (n : I64),
    eval_expr S ge sp env m le (SelectLong.longconst n) (.Vlong n)
  isLongconstSound : ∀ {le : letenv} {a : expr} {x : Values.val} {n : I64},
    SelectLong.is_longconst a = some n → eval_expr S ge sp env m le a x → x = .Vlong n
  evalMullhu : ∀ (n : I64) {le : letenv} {arg : expr} {value : Values.val},
    eval_expr S ge sp env m le arg value →
    ∃ result, eval_expr S ge sp env m le (SelectLong.mullhu (hf := hf) arg n) result ∧
      Values.Val.lessdef (Values.Val.mullhu value (.Vlong n)) result
  evalMullhs : ∀ (n : I64) {le : letenv} {arg : expr} {value : Values.val},
    eval_expr S ge sp env m le arg value →
    ∃ result, eval_expr S ge sp env m le (SelectLong.mullhs (hf := hf) arg n) result ∧
      Values.Val.lessdef (Values.Val.mullhs value (.Vlong n)) result
  evalShrxlimm : ∀ (n : I32) {le : letenv} {arg : expr} {value result : Values.val},
    eval_expr S ge sp env m le arg value →
    Values.Val.shrxl value (.Vint n) = some result →
    ∃ target, eval_expr S ge sp env m le (SelectLong.shrxlimm (hf := hf) arg n) target ∧
      Values.Val.lessdef result target
  evalShrluimm : ∀ (n : I32) {le : letenv} {arg : expr} {value : Values.val},
    eval_expr S ge sp env m le arg value →
    ∃ result, eval_expr S ge sp env m le (SelectLong.shrluimm (hf := hf) arg n) result ∧
      Values.Val.lessdef (Values.Val.shrlu value (.Vint n)) result
  evalShrlimm : ∀ (n : I32) {le : letenv} {arg : expr} {value : Values.val},
    eval_expr S ge sp env m le arg value →
    ∃ result, eval_expr S ge sp env m le (SelectLong.shrlimm (hf := hf) arg n) result ∧
      Values.Val.lessdef (Values.Val.shrl value (.Vint n)) result
  evalMullimm : ∀ (n : I64) {le : letenv} {arg : expr} {value : Values.val},
    eval_expr S ge sp env m le arg value →
    ∃ result, eval_expr S ge sp env m le (SelectLong.mullimm (hf := hf) n arg) result ∧
      Values.Val.lessdef (Values.Val.mull value (.Vlong n)) result
  evalDivlsBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) (SelectLong.divls_base (hf := hf)) .Odivl
  evalModlsBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) (SelectLong.modls_base (hf := hf)) .Omodl
  evalDivluBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) (SelectLong.divlu_base (hf := hf)) .Odivlu
  evalModluBase : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) (SelectLong.modlu_base (hf := hf)) .Omodlu
  evalAndl : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectLong.andl .Oandl
  evalAddl : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectLong.addl .Oaddl
  evalSubl : BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
    (env := env) (m := m) SelectLong.subl .Osubl

private instance longFacts_globalenv {S : ExtSpec} {prog : program} {sp : Values.val}
    {env : Cminor.env} {m : Mem.mem} {hf : SplitLong.helper_functions} :
    LongFacts S (Globalenvs.Genv.globalenv prog) sp env m hf where
  evalLongconst le n := SelectLongproof.eval_longconst prog sp env m S le n
  isLongconstSound hc ha := SelectLongproof.is_longconst_sound prog sp env m S _ _ _ _ hc ha
  evalMullhu n le arg value harg := SelectLongproof.eval_mullhu prog hf sp env m S n le arg value harg
  evalMullhs n le arg value harg := SelectLongproof.eval_mullhs prog hf sp env m S n le arg value harg
  evalShrxlimm n le arg value result harg hsem :=
    SelectLongproof.eval_shrxlimm prog hf sp env m S le arg n value result harg hsem
  evalShrluimm n le arg value harg :=
    SelectLongproof.eval_shrluimm prog hf sp env m S n le arg value harg
  evalShrlimm n le arg value harg :=
    SelectLongproof.eval_shrlimm prog hf sp env m S n le arg value harg
  evalMullimm n le arg value harg :=
    SelectLongproof.eval_mullimm prog hf sp env m S n le arg value harg
  evalDivlsBase := bcs_of_partial (fun _ _ => rfl)
    (fun le a x b y z => SelectLongproof.eval_divls_base prog hf sp env m S le a x b y z)
  evalModlsBase := bcs_of_partial (fun _ _ => rfl)
    (fun le a x b y z => SelectLongproof.eval_modls_base prog hf sp env m S le a x b y z)
  evalDivluBase := bcs_of_partial (fun _ _ => rfl)
    (fun le a x b y z => SelectLongproof.eval_divlu_base prog hf sp env m S le a x b y z)
  evalModluBase := bcs_of_partial (fun _ _ => rfl)
    (fun le a x b y z => SelectLongproof.eval_modlu_base prog hf sp env m S le a x b y z)
  evalAndl := bcs_of_total (fun _ _ => rfl) (SelectLongproof.eval_andl prog sp env m S)
  evalAddl := bcs_of_total (fun _ _ => rfl) (SelectLongproof.eval_addl prog sp env m S)
  evalSubl := bcs_of_total (fun _ _ => rfl) (SelectLongproof.eval_subl prog sp env m S)

end CompCert.SelectDivproof.Old

namespace CompCert.SelectDivproof.Old

open CompCert.SelectDiv

open CminorSel


variable {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env} {m : Mem.mem}
  {hf : SplitLong.helper_functions} [LongFacts S ge sp env m hf]

private theorem evalOp0 (le : letenv) (op : Op.operation) (v : Values.val)
    (hop : Op.eval_operation ge sp op [] m = some v) :
    eval_expr S ge sp env m le (.Eop op .Enil) v :=
  .eval_Eop le op .Enil [] v (.eval_Enil le) hop

private theorem evalDivlsBase :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (SelectLong.divls_base (hf := hf)) .Odivl := by
  exact LongFacts.evalDivlsBase (hf := hf)

private theorem evalDivluBase :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (SelectLong.divlu_base (hf := hf)) .Odivlu := by
  exact LongFacts.evalDivluBase (hf := hf)

private theorem evalDivsBase :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) SelectOp.divs_base .Odiv := by
  exact Opb.evalDivsBase

private theorem evalDivuBase :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) SelectOp.divu_base .Odivu := by
  exact Opb.evalDivuBase

private theorem evalDivfBase :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (fun a b => .Eop .Odivf (.Econs a (.Econs b .Enil)))
      .Odivf := by
  exact Opb.evalDivfDirect

private theorem evalDivfsBase :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (fun a b => .Eop .Odivfs (.Econs a (.Econs b .Enil)))
      .Odivfs := by
  exact Opb.evalDivfsDirect

private theorem evalFloatconstInv {le : letenv} {n : CFloat} {value : Values.val}
    (h : eval_expr S ge sp env m le (.Eop (.Ofloatconst n) .Enil) value) :
    value = .Vfloat n := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs
      exact (Option.some.inj hop).symm

private theorem evalSingleconstInv {le : letenv} {n : CFloat32} {value : Values.val}
    (h : eval_expr S ge sp env m le (.Eop (.Osingleconst n) .Enil) value) :
    value = .Vsingle n := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs
      exact (Option.some.inj hop).symm

private theorem evalDivfimm {le : letenv} {a : expr} {x z : Values.val} (n : CFloat)
    (ha : eval_expr S ge sp env m le a x)
    (hdiv : Cminor.eval_binop .Odivf x (.Vfloat n) m = some z) :
    ∃ v, eval_expr S ge sp env m le (divfimm a n) v ∧ Values.Val.lessdef z v := by
  unfold divfimm
  cases hi : Float.exactInverseBits n with
  | none =>
      exact evalDivfBase ha
        (evalOp0 le (.Ofloatconst n) (.Vfloat n) rfl) hdiv
  | some inv =>
      let targetResult := Values.Val.mulf x (.Vfloat inv)
      have hsem : Values.Val.divf x (.Vfloat n) = targetResult := by
        cases x <;> simp [targetResult, Values.Val.mulf, Values.Val.divf, Float.div, hi]
      have hz : z = targetResult := by
        change some (Values.Val.divf x (.Vfloat n)) = some z at hdiv
        exact (Option.some.inj hdiv).symm.trans hsem
      subst z
      simp only [hi]
      change ∃ v, eval_expr S ge sp env m le
          (SelectOp.mulf a (.Eop (.Ofloatconst inv) .Enil)) v ∧
        Values.Val.lessdef targetResult v
      obtain ⟨v, hv, hless⟩ := Opb.evalMulf
        (S := S) (ge := ge) (sp := sp) (env := env) (m := m)
        ha (evalOp0 le (.Ofloatconst inv) (.Vfloat inv) rfl) rfl
      exact ⟨v, hv, by cases x <;> exact hless⟩

private theorem evalDivf :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) divf .Odivf := by
  intro le a x b y z ha hb hdiv
  simp only [divf]
  split
  · rename_i n
    have hy := evalFloatconstInv hb
    subst y
    exact evalDivfimm n ha hdiv
  · exact evalDivfBase ha hb hdiv

private theorem evalDivfsimm {le : letenv} {a : expr} {x z : Values.val}
    (n : CFloat32) (ha : eval_expr S ge sp env m le a x)
    (hdiv : Cminor.eval_binop .Odivfs x (.Vsingle n) m = some z) :
    ∃ v, eval_expr S ge sp env m le (divfsimm a n) v ∧ Values.Val.lessdef z v := by
  unfold divfsimm
  cases hi : Float32.exactInverseBits n with
  | none =>
      exact evalDivfsBase ha
        (evalOp0 le (.Osingleconst n) (.Vsingle n) rfl) hdiv
  | some inv =>
      let targetResult := Values.Val.mulfs x (.Vsingle inv)
      have hsem : Values.Val.divfs x (.Vsingle n) = targetResult := by
        cases x <;> simp [targetResult, Values.Val.mulfs, Values.Val.divfs, Float32.div, hi]
      have hz : z = targetResult := by
        change some (Values.Val.divfs x (.Vsingle n)) = some z at hdiv
        exact (Option.some.inj hdiv).symm.trans hsem
      subst z
      simp only [hi]
      change ∃ v, eval_expr S ge sp env m le
          (SelectOp.mulfs a (.Eop (.Osingleconst inv) .Enil)) v ∧
        Values.Val.lessdef targetResult v
      obtain ⟨v, hv, hless⟩ := Opb.evalMulfs
        (S := S) (ge := ge) (sp := sp) (env := env) (m := m)
        ha (evalOp0 le (.Osingleconst inv) (.Vsingle inv) rfl) rfl
      exact ⟨v, hv, by cases x <;> exact hless⟩

private theorem evalDivfs :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) divfs .Odivfs := by
  intro le a x b y z ha hb hdiv
  simp only [divfs]
  split
  · rename_i n
    have hy := evalSingleconstInv hb
    subst y
    exact evalDivfsimm n ha hdiv
  · exact evalDivfsBase ha hb hdiv

private def pow2Checked (p : Int) : Int :=
  if p < 0 then 0 else Coqlib.two_power_nat p.toNat

private theorem divuMulParamsChecked {d p multiplier : Int}
    (h : divu_mul_params d = some (p, multiplier)) :
    0 < d ∧
    pow2Checked (32 + p) ≤ multiplier * d ∧
    multiplier * d ≤ pow2Checked (32 + p) + pow2Checked p ∧
    0 ≤ multiplier ∧ multiplier < Wrd.modulus 32 ∧
    0 ≤ p ∧ p < 32 := by
  unfold divu_mul_params at h
  split at h
  · contradiction
  · rename_i p0 mul hparams
    simp only at h
    split at h
    · rename_i hok
      have heq := Option.some.inj h
      cases heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨hd, hlo⟩, hhi⟩, hm0⟩, hmmax⟩, hp0⟩, hpmax⟩
      exact ⟨hd, hlo, hhi, hm0, hmmax, hp0, hpmax⟩
    · contradiction

private theorem divluMulParamsChecked {d p multiplier : Int}
    (h : divlu_mul_params d = some (p, multiplier)) :
    0 < d ∧
    pow2Checked (64 + p) ≤ multiplier * d ∧
    multiplier * d ≤ pow2Checked (64 + p) + pow2Checked p ∧
    0 ≤ multiplier ∧ multiplier < Wrd.modulus 64 ∧
    0 ≤ p ∧ p < 64 := by
  unfold divlu_mul_params at h
  split at h
  · contradiction
  · rename_i p0 mul hparams
    simp only at h
    split at h
    · rename_i hok
      have heq := Option.some.inj h
      cases heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨hd, hlo⟩, hhi⟩, hm0⟩, hmmax⟩, hp0⟩, hpmax⟩
      exact ⟨hd, hlo, hhi, hm0, hmmax, hp0, hpmax⟩
    · contradiction

private theorem divsMulParamsChecked {d p multiplier : Int}
    (h : divs_mul_params d = some (p, multiplier)) :
    0 < d ∧
    pow2Checked (32 + p) < multiplier * d ∧
    multiplier * d ≤ pow2Checked (32 + p) + pow2Checked (p + 1) ∧
    0 ≤ multiplier ∧ multiplier < Wrd.modulus 32 ∧
    0 ≤ p ∧ p < 32 := by
  unfold divs_mul_params at h
  split at h
  · contradiction
  · rename_i p0 mul hparams
    simp only at h
    split at h
    · rename_i hok
      have heq := Option.some.inj h
      cases heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨hd, hlo⟩, hhi⟩, hm0⟩, hmmax⟩, hp0⟩, hpmax⟩
      exact ⟨hd, hlo, hhi, hm0, hmmax, hp0, hpmax⟩
    · contradiction

private theorem divlsMulParamsChecked {d p multiplier : Int}
    (h : divls_mul_params d = some (p, multiplier)) :
    0 < d ∧
    pow2Checked (64 + p) < multiplier * d ∧
    multiplier * d ≤ pow2Checked (64 + p) + pow2Checked (p + 1) ∧
    0 ≤ multiplier ∧ multiplier < Wrd.modulus 64 ∧
    0 ≤ p ∧ p < 64 := by
  unfold divls_mul_params at h
  split at h
  · contradiction
  · rename_i p0 mul hparams
    simp only at h
    split at h
    · rename_i hok
      have heq := Option.some.inj h
      cases heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨hd, hlo⟩, hhi⟩, hm0⟩, hmmax⟩, hp0⟩, hpmax⟩
      exact ⟨hd, hlo, hhi, hm0, hmmax, hp0, hpmax⟩
    · contradiction

private theorem edivEqOfBounds {x d q : Int} (hd : 0 < d)
    (hlo : q * d ≤ x) (hhi : x < (q + 1) * d) : x / d = q := by
  let quotient := x / d
  let remainder := x % d
  have hdecomp := Int.ediv_mul_add_emod x d
  have hr0 : 0 ≤ remainder := Int.emod_nonneg x (Int.ne_of_gt hd)
  have hrlt : remainder < d := by
    have h := Int.emod_lt x (Int.ne_of_gt hd)
    simpa [remainder, Int.natAbs_of_nonneg (by omega : 0 ≤ d)] using h
  change quotient = q
  have hqlo : quotient * d ≤ x := by
    simp only [quotient, remainder] at hdecomp hr0 ⊢
    omega
  have hqhi : x < (quotient + 1) * d := by
    simp only [quotient, remainder] at hdecomp hrlt ⊢
    rw [Int.add_mul]
    omega
  apply Classical.byContradiction
  intro hne
  rcases Int.lt_or_gt_of_ne hne with hlt | hgt
  · have hsucc : quotient + 1 ≤ q := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hsucc (by omega : 0 ≤ d)
    omega
  · have hsucc : q + 1 ≤ quotient := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hsucc (by omega : 0 ≤ d)
    omega

/-- Granlund--Montgomery theorem 4.2, in the precise form consumed by
the checked unsigned multiplier parameters. -/
private theorem divMulPos (bits shift : Nat) {d multiplier n : Int}
    (hd : 0 < d)
    (hlower : Coqlib.two_power_nat (bits + shift) ≤ multiplier * d)
    (hupper : multiplier * d ≤
      Coqlib.two_power_nat (bits + shift) + Coqlib.two_power_nat shift)
    (hn0 : 0 ≤ n) (hnmax : n < Coqlib.two_power_nat bits) :
    zdiv n d = zdiv (multiplier * n) (Coqlib.two_power_nat (bits + shift)) := by
  unfold zdiv
  rw [Int.fdiv_eq_ediv_of_nonneg n (by omega)]
  rw [Int.fdiv_eq_ediv_of_nonneg (multiplier * n)
    (by exact Int.le_of_lt (Int.pow_pos (by omega : (0 : Int) < 2)))]
  let big := Coqlib.two_power_nat (bits + shift)
  let small := Coqlib.two_power_nat shift
  let modulus := Coqlib.two_power_nat bits
  let q := n / d
  let r := n % d
  let k := multiplier * d - big
  let delta := multiplier * n - big * q
  have hbig : 0 < big := by
    simp only [big, Coqlib.two_power_nat]
    exact Int.pow_pos (by omega)
  have hsmall : 0 < small := by
    simp only [small, Coqlib.two_power_nat]
    exact Int.pow_pos (by omega)
  have hmodulus : 0 < modulus := by
    simp only [modulus, Coqlib.two_power_nat]
    exact Int.pow_pos (by omega)
  have hpow : big = small * modulus := by
    simp only [big, small, modulus, Coqlib.two_power_nat, Int.pow_add]
    rw [Int.mul_comm]
  have hr0 : 0 ≤ r := Int.emod_nonneg n (Int.ne_of_gt hd)
  have hrlt : r < d := by
    have h := Int.emod_lt n (Int.ne_of_gt hd)
    simpa [r, Int.natAbs_of_nonneg (by omega : 0 ≤ d)] using h
  have hnDecomp : q * d + r = n := by
    simpa [q, r] using Int.ediv_mul_add_emod n d
  have hk0 : 0 ≤ k := by simp only [k, big]; omega
  have hkle : k ≤ small := by simp only [k, big, small]; omega
  have hnle : n ≤ modulus - 1 := by omega
  have hkn0 : 0 ≤ k * n := Int.mul_nonneg hk0 hn0
  have hkn1 : k * n ≤ small * n :=
    Int.mul_le_mul_of_nonneg_right hkle hn0
  have hkn2 : small * n ≤ small * (modulus - 1) :=
    Int.mul_le_mul_of_nonneg_left hnle (by omega : 0 ≤ small)
  have hkn : k * n ≤ big - small := by
    rw [hpow]
    rw [Int.mul_sub] at hkn2
    omega

  have hpr0 : 0 ≤ big * r := Int.mul_nonneg (by omega : 0 ≤ big) hr0
  have hpr : big * r ≤ big * d - big := by
    have hrle : r ≤ d - 1 := by omega
    have := Int.mul_le_mul_of_nonneg_left hrle (by omega : 0 ≤ big)
    rw [Int.mul_sub] at this
    omega
  have hdelta : delta * d = k * n + big * r := by
    have hmd : multiplier * d = k + big := by
      simp only [k]
      omega
    have hqd : q * d = n - r := by omega
    calc
      delta * d = (multiplier * d) * n - big * (q * d) := by
        simp only [delta, Int.sub_mul]
        ac_rfl
      _ = (k + big) * n - big * (n - r) := by rw [hmd, hqd]
      _ = k * n + big * r := by
        simp only [Int.add_mul, Int.mul_sub]
        omega
  have hdelta0 : 0 ≤ delta := by
    apply Classical.byContradiction
    intro hn
    have hneg : delta * d < 0 := Int.mul_neg_of_neg_of_pos (by omega) hd
    omega
  have hrhslt : k * n + big * r < big * d := by omega
  have hdeltalt : delta < big := by
    apply Classical.byContradiction
    intro hn
    have hmul := Int.mul_le_mul_of_nonneg_right (by omega : big ≤ delta)
      (by omega : 0 ≤ d)
    omega
  symm
  apply edivEqOfBounds hbig
  · simp only [delta] at hdelta0 ⊢
    rw [Int.mul_comm big q] at hdelta0
    simp only [q] at hdelta0 ⊢
    omega
  · simp only [delta] at hdeltalt ⊢
    rw [Int.add_mul, Int.mul_comm q big]
    simp only [q] at hdeltalt ⊢
    omega

/-- Granlund--Montgomery theorem 5.1.  Unlike `divMulPos`, the strict
lower multiplier bound also covers the most-negative signed input. -/
private theorem quotMulSigned (bits shift : Nat) {d multiplier n : Int}
    (hd : 0 < d)
    (hlower : Coqlib.two_power_nat (bits + shift) < multiplier * d)
    (hupper : multiplier * d ≤
      Coqlib.two_power_nat (bits + shift) + Coqlib.two_power_nat shift)
    (hnmin : -Coqlib.two_power_nat bits ≤ n) (hnmax : n < Coqlib.two_power_nat bits) :
    zquot n d = zdiv (multiplier * n) (Coqlib.two_power_nat (bits + shift)) +
      (if n < 0 then 1 else 0) := by
  by_cases hnneg : n < 0
  · rw [if_pos hnneg]
    let t := -n
    let big := Coqlib.two_power_nat (bits + shift)
    let small := Coqlib.two_power_nat shift
    let modulus := Coqlib.two_power_nat bits
    let q := t / d
    let r := t % d
    let k := multiplier * d - big
    let delta := multiplier * t - big * q
    have ht0 : 0 < t := by simp only [t]; omega
    have htmax : t ≤ modulus := by simp only [t, modulus]; omega
    have hbig : 0 < big := by
      simp only [big, Coqlib.two_power_nat]
      exact Int.pow_pos (by omega)
    have hsmall : 0 < small := by
      simp only [small, Coqlib.two_power_nat]
      exact Int.pow_pos (by omega)
    have hmodulus : 0 < modulus := by
      simp only [modulus, Coqlib.two_power_nat]
      exact Int.pow_pos (by omega)
    have hpow : big = small * modulus := by
      simp only [big, small, modulus, Coqlib.two_power_nat, Int.pow_add]
      rw [Int.mul_comm]
    have hr0 : 0 ≤ r := Int.emod_nonneg t (Int.ne_of_gt hd)
    have hrlt : r < d := by
      have h := Int.emod_lt t (Int.ne_of_gt hd)
      simpa [r, Int.natAbs_of_nonneg (by omega : 0 ≤ d)] using h
    have htDecomp : q * d + r = t := by
      simpa [q, r] using Int.ediv_mul_add_emod t d
    have hk0 : 0 < k := by simp only [k, big]; omega
    have hkle : k ≤ small := by simp only [k, big, small]; omega
    have hkt0 : 0 < k * t := Int.mul_pos hk0 ht0
    have hkt1 : k * t ≤ small * t :=
      Int.mul_le_mul_of_nonneg_right hkle (by omega)
    have hkt2 : small * t ≤ small * modulus :=
      Int.mul_le_mul_of_nonneg_left htmax (by omega)
    have hkt : k * t ≤ big := by rw [hpow]; omega
    have hpr0 : 0 ≤ big * r := Int.mul_nonneg (by omega) hr0
    have hpr : big * r ≤ big * d - big := by
      have hrle : r ≤ d - 1 := by omega
      have := Int.mul_le_mul_of_nonneg_left hrle (by omega : 0 ≤ big)
      rw [Int.mul_sub] at this
      omega
    have hdelta : delta * d = k * t + big * r := by
      have hmd : multiplier * d = k + big := by
        simp only [k]
        omega
      have hqd : q * d = t - r := by omega
      calc
        delta * d = (multiplier * d) * t - big * (q * d) := by
          simp only [delta, Int.sub_mul]
          ac_rfl
        _ = (k + big) * t - big * (t - r) := by rw [hmd, hqd]
        _ = k * t + big * r := by
          simp only [Int.add_mul, Int.mul_sub]
          omega
    have hdelta0 : 0 < delta := by
      apply Classical.byContradiction
      intro hn
      have hnonpos : delta * d ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    have hrhsle : k * t + big * r ≤ big * d := by omega
    have hdeltale : delta ≤ big := by
      apply Classical.byContradiction
      intro hn
      have hmul := Int.mul_le_mul_of_nonneg_right (by omega : big + 1 ≤ delta)
        (by omega : 0 ≤ d)
      rw [Int.add_mul] at hmul
      omega
    have hnprod : multiplier * n = -(multiplier * t) := by
      simp only [t, Int.mul_neg, Int.neg_neg]
    have hmtle : multiplier * t ≤ big * q + big := by
      simp only [delta] at hdeltale
      omega
    have hmtgt : big * q < multiplier * t := by
      simp only [delta] at hdelta0
      omega
    have hnegdiv : zdiv (multiplier * n) big = -q - 1 := by
      unfold zdiv
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
      apply edivEqOfBounds hbig
      · rw [hnprod]
        calc
          (-q - 1) * big = -(big * q + big) := by
            rw [Int.mul_comm big q]
            simp only [Int.sub_mul, Int.neg_mul, Int.one_mul]
            omega
          _ ≤ -(multiplier * t) := Int.neg_le_neg hmtle
      · rw [hnprod]
        calc
          -(multiplier * t) < -(big * q) := Int.neg_lt_neg hmtgt
          _ = (-q - 1 + 1) * big := by
            simp only [Int.sub_add_cancel, Int.neg_mul]
            rw [Int.mul_comm]
    have hquot : zquot n d = -q := by
      simp only [zquot, show n = -t by simp [t], Int.neg_tdiv]
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ t)]
    rw [hquot, hnegdiv]
    omega
  · rw [if_neg hnneg]
    have hn0 : 0 ≤ n := by omega
    have h := divMulPos bits shift hd (Int.le_of_lt hlower) hupper hn0 hnmax
    have hzq : zquot n d = zdiv n d := by
      unfold zquot zdiv
      rw [Int.tdiv_eq_ediv_of_nonneg hn0]
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    rw [hzq, h]
    omega

private theorem unsignedRepr {bits : Nat} {z : Int}
    (hz0 : 0 ≤ z) (hzlt : z < Coqlib.two_power_nat bits) :
    Wrd.unsigned (Wrd.repr bits z) = z := by
  have hzmod : z % (2 : Int) ^ bits = z := Int.emod_eq_of_lt hz0 hzlt
  simp [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt, hzmod,
    Int.toNat_of_nonneg hz0]

private theorem signedRange {bits : Nat} (hbits : 0 < bits) (x : Wrd bits) :
    -Coqlib.two_power_nat (bits - 1) ≤ Wrd.signed x ∧
      Wrd.signed x < Coqlib.two_power_nat (bits - 1) := by
  cases bits with
  | zero => omega
  | succ k =>
      unfold Wrd.signed
      rw [BitVec.toInt_eq_toNat_bmod]
      constructor
      · have h := Int.le_bmod (x := (x.toNat : Int)) (m := 2 ^ (k + 1))
          (Nat.two_pow_pos (k + 1))
        simpa [Coqlib.two_power_nat, Nat.pow_succ] using h
      · have h := Int.bmod_lt (x := (x.toNat : Int)) (m := 2 ^ (k + 1))
          (Nat.two_pow_pos (k + 1))
        have heq : (((2 ^ k : Nat) : Int) * 2 + 1) / 2 = ((2 ^ k : Nat) : Int) := by
          have hp : 0 < ((2 ^ k : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos k
          omega
        change (x.toNat : Int).bmod (2 ^ (k + 1)) < ((2 ^ k : Nat) : Int)
        rw [Nat.pow_succ]
        rw [Nat.pow_succ] at h
        change (x.toNat : Int).bmod (2 ^ k * 2) <
          (((2 ^ k : Nat) : Int) * 2 + 1) / 2 at h
        rw [heq] at h
        exact h

private theorem signedRepr {bits : Nat} (hbits : 0 < bits) {z : Int}
    (hzlo : -Coqlib.two_power_nat (bits - 1) ≤ z)
    (hzhi : z < Coqlib.two_power_nat (bits - 1)) :
    Wrd.signed (Wrd.repr bits z) = z := by
  simpa [Wrd.signed, Wrd.repr, Coqlib.two_power_nat] using
    BitVec.toInt_ofInt_eq_self hbits hzlo hzhi

private theorem signedReprHigh {bits : Nat} (hbits : 0 < bits) {z : Int}
    (hzlo : Coqlib.two_power_nat (bits - 1) ≤ z) (hzhi : z < Coqlib.two_power_nat bits) :
    Wrd.signed (Wrd.repr bits z) = z - Coqlib.two_power_nat bits := by
  have hpowNat : (2 : Nat) ^ bits = 2 * (2 : Nat) ^ (bits - 1) := by
    calc
      2 ^ bits = 2 ^ ((bits - 1) + 1) := by congr 1 <;> omega
      _ = 2 ^ (bits - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (bits - 1) := Nat.mul_comm _ _
  unfold Wrd.signed Wrd.repr
  rw [BitVec.toInt_ofInt]
  apply (Int.bmod_eq_iff (Nat.two_pow_pos bits)).2
  have hpowInt : (((2 : Nat) ^ bits : Nat) : Int) = Coqlib.two_power_nat bits := by
    simp [Coqlib.two_power_nat]
  have hhalfInt : (((2 : Nat) ^ bits : Nat) : Int) / 2 =
      Coqlib.two_power_nat (bits - 1) := by
    rw [hpowNat]
    simp [Coqlib.two_power_nat]
  have htwice : Coqlib.two_power_nat bits = 2 * Coqlib.two_power_nat (bits - 1) := by
    simpa [Coqlib.two_power_nat] using congrArg Int.ofNat hpowNat
  constructor
  · rw [hhalfInt]
    omega
  constructor
  · rw [hpowInt]
    have hhalf : 0 < Coqlib.two_power_nat (bits - 1) := Int.pow_pos (by omega)
    omega
  · rw [hpowInt]
    exact ⟨-1, by omega⟩

private theorem mulhsLow {bits : Nat} (hbits : 0 < bits) (x : Wrd bits)
    {multiplier : Int} (hm0 : 0 ≤ multiplier)
    (hmhalf : multiplier < Coqlib.two_power_nat (bits - 1)) :
    Wrd.mulhs x (Wrd.repr bits multiplier) =
      Wrd.repr bits
        (zdiv (Wrd.signed x * multiplier) (Coqlib.two_power_nat bits)) := by
  unfold Wrd.mulhs Wrd.modulus
  rw [signedRepr hbits (by omega) hmhalf]

private theorem mulhsHighAdd {bits : Nat} (hbits : 0 < bits) (x : Wrd bits)
    {multiplier : Int} (hmhalf : Coqlib.two_power_nat (bits - 1) ≤ multiplier)
    (hmmax : multiplier < Coqlib.two_power_nat bits) :
    Wrd.add (Wrd.mulhs x (Wrd.repr bits multiplier)) x =
      Wrd.repr bits
        (zdiv (Wrd.signed x * multiplier) (Coqlib.two_power_nat bits)) := by
  have hmod : 0 < Coqlib.two_power_nat bits := Int.pow_pos (by omega)
  have hsigned := signedReprHigh hbits hmhalf hmmax
  have hquot : zdiv (Wrd.signed x * (multiplier - Coqlib.two_power_nat bits))
        (Coqlib.two_power_nat bits) + Wrd.signed x =
      zdiv (Wrd.signed x * multiplier) (Coqlib.two_power_nat bits) := by
    unfold zdiv
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    have heq : Wrd.signed x * multiplier =
        Wrd.signed x * (multiplier - Coqlib.two_power_nat bits) +
          Wrd.signed x * Coqlib.two_power_nat bits := by
      simp only [Int.mul_sub]
      omega
    rw [heq, Int.add_mul_ediv_right _ _ (Int.ne_of_gt hmod)]
  unfold Wrd.add Wrd.mulhs Wrd.modulus
  rw [hsigned]
  change BitVec.ofInt bits
      (zdiv (Wrd.signed x * (multiplier - Coqlib.two_power_nat bits))
        (Coqlib.two_power_nat bits)) + x = _
  calc
    _ = BitVec.ofInt bits
          (zdiv (Wrd.signed x * (multiplier - Coqlib.two_power_nat bits))
            (Coqlib.two_power_nat bits)) + BitVec.ofInt bits (Wrd.signed x) :=
      congrArg _ BitVec.ofInt_toInt.symm
    _ = BitVec.ofInt bits
          ((zdiv (Wrd.signed x * (multiplier - Coqlib.two_power_nat bits))
            (Coqlib.two_power_nat bits)) + Wrd.signed x) := (BitVec.ofInt_add _ _).symm
    _ = _ := congrArg (Wrd.repr bits) hquot

private theorem shrReprDivPow {bits : Nat} (hbits : 0 < bits) (z p : Int)
    (hzlo : -Coqlib.two_power_nat (bits - 1) ≤ z)
    (hzhi : z < Coqlib.two_power_nat (bits - 1))
    (hp0 : 0 ≤ p) (hpbits : p < bits)
    (hppow : p < Coqlib.two_power_nat bits) :
    Wrd.shr (Wrd.repr bits z) (Wrd.repr bits p) =
      Wrd.repr bits (zdiv z (Coqlib.two_power_nat p.toNat)) := by
  have hpmod : p % (2 : Int) ^ bits = p := Int.emod_eq_of_lt hp0 hppow
  have hpnat : p.toNat < bits := by omega
  have hden : 0 < Coqlib.two_power_nat p.toNat := by
    exact Int.pow_pos (by omega)
  have hpowdvd : Coqlib.two_power_nat p.toNat ∣ Coqlib.two_power_nat (bits - 1) := by
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (show p.toNat ≤ bits - 1 by omega)
    refine ⟨( c : Int), ?_⟩
    simpa [Coqlib.two_power_nat] using congrArg Int.ofNat hc
  have hqlo : -Coqlib.two_power_nat (bits - 1) ≤ zdiv z (Coqlib.two_power_nat p.toNat) := by
    unfold zdiv
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    have hmono := Int.ediv_le_ediv hden hzlo
    have hself : Coqlib.two_power_nat (bits - 1) / Coqlib.two_power_nat p.toNat ≤
        Coqlib.two_power_nat (bits - 1) := Int.ediv_le_self (Coqlib.two_power_nat p.toNat)
      (by exact Int.le_of_lt (Int.pow_pos (by omega : (0 : Int) < 2)))
    have hnegdiv : (-Coqlib.two_power_nat (bits - 1)) / Coqlib.two_power_nat p.toNat =
        -(Coqlib.two_power_nat (bits - 1) / Coqlib.two_power_nat p.toNat) := by
      rw [Int.neg_ediv, if_pos hpowdvd]
      omega
    rw [hnegdiv] at hmono
    omega
  have hqhi : zdiv z (Coqlib.two_power_nat p.toNat) < Coqlib.two_power_nat (bits - 1) := by
    unfold zdiv
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    by_cases hz0 : 0 ≤ z
    · have hle := Int.ediv_le_self (Coqlib.two_power_nat p.toNat) hz0
      exact Int.lt_of_le_of_lt hle hzhi
    · have hle := Int.ediv_le_ediv hden (by omega : z ≤ 0)
      simp only [Int.zero_ediv] at hle
      have hhalfpos : 0 < Coqlib.two_power_nat (bits - 1) := Int.pow_pos (by omega)
      omega
  apply BitVec.eq_of_toInt_eq
  unfold Wrd.shr Wrd.repr
  have hpmod' : p % ((2 ^ bits : Nat) : Int) = p := by
    simpa using hpmod
  simp only [BitVec.toNat_ofInt, hpmod']
  rw [if_neg (Nat.not_le_of_lt hpnat)]
  rw [BitVec.toInt_sshiftRight]
  rw [BitVec.toInt_ofInt_eq_self hbits (by simpa [Coqlib.two_power_nat] using hzlo)
    (by simpa [Coqlib.two_power_nat] using hzhi)]
  rw [Int.shiftRight_eq_div_pow]
  rw [BitVec.toInt_ofInt_eq_self hbits (by simpa [Coqlib.two_power_nat] using hqlo)
    (by simpa [Coqlib.two_power_nat] using hqhi)]
  unfold zdiv Coqlib.two_power_nat
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by exact Int.pow_nonneg (by omega))]
  norm_cast

private theorem shruDivPow {bits : Nat} (x : Wrd bits) (p : Int)
    (hp0 : 0 ≤ p) (hpbits : p < bits)
    (hppow : p < Coqlib.two_power_nat bits) :
    Wrd.shru x (Wrd.repr bits p) =
      Wrd.repr bits (zdiv (Wrd.unsigned x) (Coqlib.two_power_nat p.toNat)) := by
  have hpmod : p % (2 : Int) ^ bits = p := Int.emod_eq_of_lt hp0 hppow
  have hpnat : p.toNat < bits := by omega
  apply BitVec.eq_of_toNat_eq
  simp [Wrd.shru, Wrd.repr, Wrd.unsigned, zdiv, Coqlib.two_power_nat,
    BitVec.toNat_ofInt]
  rw [hpmod]
  rw [if_neg (Nat.not_le_of_lt hpnat)]
  change x.toNat >>> p.toNat = _
  rw [Nat.shiftRight_eq_div_pow]
  have hpowpos : 0 < (2 : Int) ^ p.toNat := Int.pow_pos (by omega)
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  have hq0 : 0 ≤ (x.toNat : Int) / (2 : Int) ^ p.toNat :=
    Int.ediv_nonneg (Int.natCast_nonneg _) (by omega)
  have hqmax : (x.toNat : Int) / (2 : Int) ^ p.toNat < (2 : Int)^bits := by
    have hx : (x.toNat : Int) < (2 : Int)^bits := by
      simpa using Int.ofNat_lt.2 x.isLt
    have hle := Int.ediv_le_self ((2 : Int) ^ p.toNat) (Int.natCast_nonneg x.toNat)
    omega
  rw [Int.emod_eq_of_lt hq0 hqmax]
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg hq0]
  exact Int.ofNat_ediv_ofNat.symm

private theorem signedMulHighRange {bits : Nat} (hbits : 0 < bits)
    (x : Wrd bits) {multiplier : Int}
    (hm0 : 0 ≤ multiplier) (hmmax : multiplier < Coqlib.two_power_nat bits) :
    -Coqlib.two_power_nat (bits - 1) ≤
        zdiv (Wrd.signed x * multiplier) (Coqlib.two_power_nat bits) ∧
      zdiv (Wrd.signed x * multiplier) (Coqlib.two_power_nat bits) <
        Coqlib.two_power_nat (bits - 1) := by
  rcases signedRange hbits x with ⟨hxlo, hxhi⟩
  have hmod : 0 < Coqlib.two_power_nat bits := Int.pow_pos (by omega)
  have hhalf : 0 < Coqlib.two_power_nat (bits - 1) := Int.pow_pos (by omega)
  have hprodlo : -Coqlib.two_power_nat (bits - 1) * Coqlib.two_power_nat bits ≤
      Wrd.signed x * multiplier := by
    have hmul1 := Int.mul_le_mul_of_nonneg_right hxlo hm0
    have hmle : multiplier ≤ Coqlib.two_power_nat bits := by omega
    by_cases hx0 : 0 ≤ Wrd.signed x
    · have hp := Int.mul_nonneg hx0 hm0
      have hneg := Int.mul_nonpos_of_nonpos_of_nonneg
        (by omega : -Coqlib.two_power_nat (bits - 1) ≤ 0) (by omega : 0 ≤ Coqlib.two_power_nat bits)
      omega
    · exact Int.le_trans
        (Int.mul_le_mul_of_nonpos_left (by omega) hmle) hmul1
  have hprodhi : Wrd.signed x * multiplier <
      Coqlib.two_power_nat (bits - 1) * Coqlib.two_power_nat bits := by
    by_cases hx0 : 0 ≤ Wrd.signed x
    · have hmul1 := Int.mul_lt_mul_of_pos_right hxhi
          (by omega : 0 < Coqlib.two_power_nat bits)
      have hmul2 := Int.mul_le_mul_of_nonneg_left (by omega : multiplier ≤ Coqlib.two_power_nat bits) hx0
      change Wrd.signed x * multiplier ≤ Wrd.signed x * Coqlib.two_power_nat bits at hmul2
      change Wrd.signed x * Coqlib.two_power_nat bits <
        Coqlib.two_power_nat (bits - 1) * Coqlib.two_power_nat bits at hmul1
      omega
    · have hp := Int.mul_nonpos_of_nonpos_of_nonneg
        (by omega : Wrd.signed x ≤ 0) hm0
      have hrhs := Int.mul_pos hhalf hmod
      change Wrd.signed x * multiplier ≤ 0 at hp
      change 0 < Coqlib.two_power_nat (bits - 1) * Coqlib.two_power_nat bits at hrhs
      omega
  unfold zdiv
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  constructor
  · have hmono := Int.ediv_le_ediv hmod hprodlo
    rw [Int.mul_comm (-Coqlib.two_power_nat (bits - 1)) (Coqlib.two_power_nat bits),
      Int.mul_ediv_cancel_left _ (Int.ne_of_gt hmod)] at hmono
    exact hmono
  · let quotient := (Wrd.signed x * multiplier) / Coqlib.two_power_nat bits
    let remainder := (Wrd.signed x * multiplier) % Coqlib.two_power_nat bits
    have hdecomp := Int.ediv_mul_add_emod (Wrd.signed x * multiplier)
      (Coqlib.two_power_nat bits)
    have hr0 : 0 ≤ remainder :=
      Int.emod_nonneg _ (Int.ne_of_gt hmod)
    apply Classical.byContradiction
    intro hn
    have hqmul := Int.mul_le_mul_of_nonneg_right
      (by omega : Coqlib.two_power_nat (bits - 1) ≤ quotient) (by omega : 0 ≤ Coqlib.two_power_nat bits)
    simp only [quotient, remainder] at hdecomp hr0 hqmul ⊢
    omega

private theorem shruSignBit {bits : Nat} (hbits : 0 < bits) (x : Wrd bits) :
    Wrd.shru x (Wrd.repr bits (bits - 1)) =
      Wrd.repr bits (if Wrd.signed x < 0 then 1 else 0) := by
  have hpow : (2 : Nat) ^ bits = 2 * (2 : Nat) ^ (bits - 1) := by
    calc
      2 ^ bits = 2 ^ ((bits - 1) + 1) := by congr 1 <;> omega
      _ = 2 ^ (bits - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (bits - 1) := Nat.mul_comm _ _
  have hshift0 : 0 ≤ (bits : Int) - 1 := by omega
  have hshiftlt : (bits : Int) - 1 < Coqlib.two_power_nat bits := by
    have hp : bits < 2 ^ bits := Nat.lt_two_pow_self
    have hpI : (bits : Int) < ((2 ^ bits : Nat) : Int) := by exact_mod_cast hp
    simpa [Coqlib.two_power_nat] using
      (show (bits : Int) - 1 < ((2 ^ bits : Nat) : Int) by omega)
  have hshiftmod : ((bits : Int) - 1) % (2 : Int) ^ bits = bits - 1 :=
    Int.emod_eq_of_lt hshift0 hshiftlt
  have hshiftNat : (((bits : Int) - 1) % (2 : Int) ^ bits).toNat = bits - 1 := by
    rw [hshiftmod]
    omega
  apply BitVec.eq_of_toNat_eq
  unfold Wrd.shru Wrd.repr Wrd.signed
  simp only [BitVec.toNat_ofInt]
  have hmod' : ((bits : Int) - 1) % ((2 ^ bits : Nat) : Int) = bits - 1 := by
    simpa using hshiftmod
  rw [hmod']
  rw [show ((bits : Int) - 1).toNat = bits - 1 by omega]
  rw [if_neg (by omega : ¬bits ≤ bits - 1)]
  rw [BitVec.toNat_ushiftRight]
  rw [Nat.shiftRight_eq_div_pow]
  by_cases hn : x.toInt < 0
  · rw [if_pos hn]
    have hlo : 2 ^ bits ≤ 2 * x.toNat := BitVec.toInt_neg_iff.mp hn
    have hxlt := x.isLt
    have hhalfpos : 0 < 2 ^ (bits - 1) := Nat.two_pow_pos _
    have hquot : x.toNat / 2 ^ (bits - 1) = 1 := by
      apply Nat.le_antisymm
      · exact Nat.div_le_iff_le_mul hhalfpos |>.2 (by omega)
      · exact Nat.le_div_iff_mul_le hhalfpos |>.2 (by omega)
    rw [hquot]
    have hone : (1 : Int) % ((2 ^ bits : Nat) : Int) = 1 := by
      apply Int.emod_eq_of_lt <;> omega
    rw [hone]
    rfl
  · rw [if_neg hn]
    have hlo : 2 * x.toNat < 2 ^ bits := BitVec.toInt_pos_iff.mp (by omega)
    have hlt : x.toNat < 2 ^ (bits - 1) := by omega
    rw [Nat.div_eq_of_lt hlt]
    simp

private theorem zdivPowPow (x : Int) (bits shift : Nat) :
    zdiv (zdiv x (Coqlib.two_power_nat bits)) (Coqlib.two_power_nat shift) =
      zdiv x (Coqlib.two_power_nat (bits + shift)) := by
  unfold zdiv Coqlib.two_power_nat
  have hb : 0 ≤ (2 : Int) ^ bits := Int.le_of_lt (Int.pow_pos (by omega))
  have hs : 0 ≤ (2 : Int) ^ shift := Int.le_of_lt (Int.pow_pos (by omega))
  rw [Int.fdiv_eq_ediv_of_nonneg x hb]
  rw [Int.fdiv_eq_ediv_of_nonneg _ hs]
  rw [Int.fdiv_eq_ediv_of_nonneg x
    (Int.le_of_lt (Int.pow_pos (by omega : (0 : Int) < 2)))]
  rw [Int.ediv_ediv]
  rw [if_neg (by intro h; exact (Int.not_lt_of_ge hb) h.1)]
  rw [Int.sub_zero, Int.pow_add]

private theorem divsMulShiftCore {bits : Nat} (hbits : 0 < bits)
    (x y : Wrd bits) {p multiplier : Int}
    (hd : 0 < Wrd.signed y)
    (hlower : Coqlib.two_power_nat (bits + p.toNat) < multiplier * Wrd.signed y)
    (hupper : multiplier * Wrd.signed y ≤
      Coqlib.two_power_nat (bits + p.toNat) + Coqlib.two_power_nat (p.toNat + 1))
    (hm0 : 0 ≤ multiplier) (hmmax : multiplier < Coqlib.two_power_nat bits)
    (hp0 : 0 ≤ p) (hpmax : p < bits) :
    Wrd.divs x y = Wrd.add
      (Wrd.shr
        (Wrd.repr bits
          (zdiv (Wrd.signed x * multiplier) (Coqlib.two_power_nat bits)))
        (Wrd.repr bits p))
      (Wrd.shru x (Wrd.repr bits (bits - 1))) := by
  rcases signedRange hbits x with ⟨hxlo, hxhi⟩
  rcases signedMulHighRange hbits x hm0 hmmax with ⟨hqlo, hqhi⟩
  have hpNat : p.toNat < bits := by omega
  have hpPow : p < Coqlib.two_power_nat bits := by
    have hpow : (bits : Int) < Coqlib.two_power_nat bits := by
      have h := Nat.lt_two_pow_self (n := bits)
      simpa [Coqlib.two_power_nat] using (show (bits : Int) < ((2 ^ bits : Nat) : Int) by exact_mod_cast h)
    omega
  have hshr := shrReprDivPow hbits
    (zdiv (Wrd.signed x * multiplier) (Coqlib.two_power_nat bits)) p
    hqlo hqhi hp0 hpmax hpPow
  have hsign := shruSignBit hbits x
  have hexp : (bits - 1) + (p.toNat + 1) = bits + p.toNat := by omega
  have hquot := quotMulSigned (bits - 1) (p.toNat + 1) hd
    (by simpa [hexp] using hlower)
    (by simpa [hexp] using hupper) hxlo hxhi
  unfold Wrd.divs
  rw [hshr, hsign]
  unfold Wrd.add Wrd.repr
  rw [← BitVec.ofInt_add]
  congr 1
  rw [zdivPowPow]
  rw [Int.mul_comm (Wrd.signed x) multiplier]
  simpa [hexp] using hquot

private theorem divsMulShift {x y : I32} {p multiplier : Int}
    (hparams : divs_mul_params (Wrd.signed y) = some (p, multiplier)) :
    Wrd.divs x y = Wrd.add
      (Wrd.shr
        (Wrd.repr 32
          (zdiv (Wrd.signed x * multiplier) (Coqlib.two_power_nat 32)))
        (Wrd.repr 32 p))
      (Wrd.shru x (Wrd.repr 32 31)) := by
  rcases divsMulParamsChecked hparams with
    ⟨hd, hlower, hupper, hm0, hmmax, hp0, hpmax⟩
  have hpPow : pow2Checked (p + 1) = Coqlib.two_power_nat (p.toNat + 1) := by
    simp [pow2Checked, show ¬p + 1 < 0 by omega]
    congr 2
    omega
  have hsumPow : pow2Checked (32 + p) = Coqlib.two_power_nat (32 + p.toNat) := by
    simp [pow2Checked, show ¬(32 + p) < 0 by omega]
    congr 2
    omega
  apply divsMulShiftCore (bits := 32) (by omega) x y hd
  · rwa [hsumPow] at hlower
  · rwa [hsumPow, hpPow] at hupper
  · exact hm0
  · exact hmmax
  · exact hp0
  · exact hpmax

private theorem divlsMulShift {x y : I64} {p multiplier : Int}
    (hparams : divls_mul_params (Wrd.signed y) = some (p, multiplier)) :
    Wrd.divs x y = Wrd.add
      (Wrd.shr
        (Wrd.repr 64
          (zdiv (Wrd.signed x * multiplier) (Coqlib.two_power_nat 64)))
        (Wrd.repr 64 p))
      (Wrd.shru x (Wrd.repr 64 63)) := by
  rcases divlsMulParamsChecked hparams with
    ⟨hd, hlower, hupper, hm0, hmmax, hp0, hpmax⟩
  have hpPow : pow2Checked (p + 1) = Coqlib.two_power_nat (p.toNat + 1) := by
    simp [pow2Checked, show ¬p + 1 < 0 by omega]
    congr 2
    omega
  have hsumPow : pow2Checked (64 + p) = Coqlib.two_power_nat (64 + p.toNat) := by
    simp [pow2Checked, show ¬(64 + p) < 0 by omega]
    congr 2
    omega
  apply divsMulShiftCore (bits := 64) (by omega) x y hd
  · rwa [hsumPow] at hlower
  · rwa [hsumPow, hpPow] at hupper
  · exact hm0
  · exact hmmax
  · exact hp0
  · exact hpmax

private theorem divsMulShiftLow {x y : I32} {p multiplier : Int}
    (hparams : divs_mul_params (Wrd.signed y) = some (p, multiplier))
    (hm : multiplier < Wrd.half_modulus 32) :
    Wrd.divs x y = Wrd.add
      (Wrd.shr (Wrd.mulhs x (Wrd.repr 32 multiplier)) (Wrd.repr 32 p))
      (Wrd.shru x (Wrd.repr 32 31)) := by
  rcases divsMulParamsChecked hparams with
    ⟨_, _, _, hm0, _, _, _⟩
  have hm' : multiplier < Coqlib.two_power_nat (32 - 1) := by
    simpa [Wrd.half_modulus, Wrd.modulus, zdiv, Coqlib.two_power_nat] using hm
  have hmul := mulhsLow (bits := 32) (by omega) x hm0 hm'
  rw [hmul]
  exact divsMulShift hparams

private theorem divsMulShiftHigh {x y : I32} {p multiplier : Int}
    (hparams : divs_mul_params (Wrd.signed y) = some (p, multiplier))
    (hm : Wrd.half_modulus 32 ≤ multiplier) :
    Wrd.divs x y = Wrd.add
      (Wrd.shr
        (Wrd.add (Wrd.mulhs x (Wrd.repr 32 multiplier)) x)
        (Wrd.repr 32 p))
      (Wrd.shru x (Wrd.repr 32 31)) := by
  rcases divsMulParamsChecked hparams with
    ⟨_, _, _, _, hmmax, _, _⟩
  have hm' : Coqlib.two_power_nat (32 - 1) ≤ multiplier := by
    simpa [Wrd.half_modulus, Wrd.modulus, zdiv, Coqlib.two_power_nat] using hm
  have hmul := mulhsHighAdd (bits := 32) (by omega) x hm' hmmax
  rw [hmul]
  exact divsMulShift hparams

private theorem divlsMulShiftLow {x y : I64} {p multiplier : Int}
    (hparams : divls_mul_params (Wrd.signed y) = some (p, multiplier))
    (hm : multiplier < Wrd.half_modulus 64) :
    Wrd.divs x y = Wrd.add
      (Wrd.shr (Wrd.mulhs x (Wrd.repr 64 multiplier)) (Wrd.repr 64 p))
      (Wrd.shru x (Wrd.repr 64 63)) := by
  rcases divlsMulParamsChecked hparams with
    ⟨_, _, _, hm0, _, _, _⟩
  have hm' : multiplier < Coqlib.two_power_nat (64 - 1) := by
    simpa [Wrd.half_modulus, Wrd.modulus, zdiv, Coqlib.two_power_nat] using hm
  have hmul := mulhsLow (bits := 64) (by omega) x hm0 hm'
  rw [hmul]
  exact divlsMulShift hparams

private theorem divlsMulShiftHigh {x y : I64} {p multiplier : Int}
    (hparams : divls_mul_params (Wrd.signed y) = some (p, multiplier))
    (hm : Wrd.half_modulus 64 ≤ multiplier) :
    Wrd.divs x y = Wrd.add
      (Wrd.shr
        (Wrd.add (Wrd.mulhs x (Wrd.repr 64 multiplier)) x)
        (Wrd.repr 64 p))
      (Wrd.shru x (Wrd.repr 64 63)) := by
  rcases divlsMulParamsChecked hparams with
    ⟨_, _, _, _, hmmax, _, _⟩
  have hm' : Coqlib.two_power_nat (64 - 1) ≤ multiplier := by
    simpa [Wrd.half_modulus, Wrd.modulus, zdiv, Coqlib.two_power_nat] using hm
  have hmul := mulhsHighAdd (bits := 64) (by omega) x hm' hmmax
  rw [hmul]
  exact divlsMulShift hparams

private theorem divuMulShift {x y : I32} {p multiplier : Int}
    (hparams : divu_mul_params (Wrd.unsigned y) = some (p, multiplier)) :
    Wrd.divu x y = Wrd.shru (Wrd.mulhu x (Wrd.repr 32 multiplier))
      (Wrd.repr 32 p) := by
  rcases divuMulParamsChecked hparams with
    ⟨hdy, hlower, hupper, hm0, hmmax, hp0, hpmax⟩
  have hsum0 : 0 ≤ (32 : Int) + p := by omega
  have hpPow : pow2Checked p = Coqlib.two_power_nat p.toNat := by
    simp [pow2Checked, show ¬p < 0 by omega]
  have hsumPow : pow2Checked (32 + p) = Coqlib.two_power_nat (32 + p.toNat) := by
    simp [pow2Checked, show ¬(32 + p) < 0 by omega]
    congr 2
    omega
  have hlower' : Coqlib.two_power_nat (32 + p.toNat) ≤ multiplier * Wrd.unsigned y := by
    rwa [hsumPow] at hlower
  have hupper' : multiplier * Wrd.unsigned y ≤
      Coqlib.two_power_nat (32 + p.toNat) + Coqlib.two_power_nat p.toNat := by
    rwa [hsumPow, hpPow] at hupper
  have hx0 : 0 ≤ Wrd.unsigned x := Int.natCast_nonneg _
  have hxmax : Wrd.unsigned x < Coqlib.two_power_nat 32 := by
    simpa [Wrd.unsigned, Coqlib.two_power_nat] using Int.ofNat_lt.2 x.isLt
  have hquot := divMulPos 32 p.toNat hdy hlower' hupper' hx0 hxmax
  have hmodpos : 0 < Wrd.modulus 32 := by decide
  have hxle : Wrd.unsigned x ≤ Wrd.modulus 32 - 1 := by
    simpa [Wrd.modulus, Coqlib.two_power_nat] using (show Wrd.unsigned x ≤ Coqlib.two_power_nat 32 - 1 by omega)
  have hmle : multiplier ≤ Wrd.modulus 32 - 1 := by omega
  have hprod1 := Int.mul_le_mul_of_nonneg_right hxle hm0
  have hprod2 := Int.mul_le_mul_of_nonneg_left hmle
    (by simp [Wrd.modulus, Coqlib.two_power_nat] : 0 ≤ Wrd.modulus 32 - 1)
  have hsquare : (Wrd.modulus 32 - 1) * (Wrd.modulus 32 - 1) <
      Wrd.modulus 32 * Wrd.modulus 32 := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  have hprodlt : Wrd.unsigned x * multiplier <
      Wrd.modulus 32 * Wrd.modulus 32 := by
    exact Int.lt_of_le_of_lt (Int.le_trans hprod1 hprod2) hsquare
  have hhigh0 : 0 ≤ zdiv (Wrd.unsigned x * multiplier) (Wrd.modulus 32) := by
    unfold zdiv
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    exact Int.ediv_nonneg (Int.mul_nonneg hx0 hm0) (by omega)
  have hhighlt : zdiv (Wrd.unsigned x * multiplier) (Wrd.modulus 32) <
      Wrd.modulus 32 := by
    unfold zdiv
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    exact Int.ediv_lt_of_lt_mul hmodpos hprodlt
  unfold Wrd.divu Wrd.mulhu
  rw [unsignedRepr hm0 hmmax]
  rw [shruDivPow _ p hp0 hpmax (by simp [Coqlib.two_power_nat]; omega)]
  rw [unsignedRepr hhigh0 hhighlt]
  change Wrd.repr 32 (zdiv (Wrd.unsigned x) (Wrd.unsigned y)) =
    Wrd.repr 32 (zdiv (zdiv (Wrd.unsigned x * multiplier)
      (Coqlib.two_power_nat 32)) (Coqlib.two_power_nat p.toNat))
  rw [zdivPowPow _ 32 p.toNat]
  rw [Int.mul_comm]
  exact congrArg (Wrd.repr 32) hquot

private theorem divluMulShift {x y : I64} {p multiplier : Int}
    (hparams : divlu_mul_params (Wrd.unsigned y) = some (p, multiplier)) :
    Wrd.divu x y = Wrd.shru (Wrd.mulhu x (Wrd.repr 64 multiplier))
      (Wrd.repr 64 p) := by
  rcases divluMulParamsChecked hparams with
    ⟨hdy, hlower, hupper, hm0, hmmax, hp0, hpmax⟩
  have hpPow : pow2Checked p = Coqlib.two_power_nat p.toNat := by
    simp [pow2Checked, show ¬p < 0 by omega]
  have hsumPow : pow2Checked (64 + p) = Coqlib.two_power_nat (64 + p.toNat) := by
    simp [pow2Checked, show ¬(64 + p) < 0 by omega]
    congr 2
    omega
  have hlower' : Coqlib.two_power_nat (64 + p.toNat) ≤ multiplier * Wrd.unsigned y := by
    rwa [hsumPow] at hlower
  have hupper' : multiplier * Wrd.unsigned y ≤
      Coqlib.two_power_nat (64 + p.toNat) + Coqlib.two_power_nat p.toNat := by
    rwa [hsumPow, hpPow] at hupper
  have hx0 : 0 ≤ Wrd.unsigned x := Int.natCast_nonneg _
  have hxmax : Wrd.unsigned x < Coqlib.two_power_nat 64 := by
    simpa [Wrd.unsigned, Coqlib.two_power_nat] using Int.ofNat_lt.2 x.isLt
  have hquot := divMulPos 64 p.toNat hdy hlower' hupper' hx0 hxmax
  have hmodpos : 0 < Wrd.modulus 64 := by decide
  have hxle : Wrd.unsigned x ≤ Wrd.modulus 64 - 1 := by
    simpa [Wrd.modulus, Coqlib.two_power_nat] using
      (show Wrd.unsigned x ≤ Coqlib.two_power_nat 64 - 1 by omega)
  have hmle : multiplier ≤ Wrd.modulus 64 - 1 := by omega
  have hprod1 := Int.mul_le_mul_of_nonneg_right hxle hm0
  have hprod2 := Int.mul_le_mul_of_nonneg_left hmle
    (by simp [Wrd.modulus, Coqlib.two_power_nat] : 0 ≤ Wrd.modulus 64 - 1)
  have hsquare : (Wrd.modulus 64 - 1) * (Wrd.modulus 64 - 1) <
      Wrd.modulus 64 * Wrd.modulus 64 := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  have hprodlt : Wrd.unsigned x * multiplier <
      Wrd.modulus 64 * Wrd.modulus 64 := by
    exact Int.lt_of_le_of_lt (Int.le_trans hprod1 hprod2) hsquare
  have hhigh0 : 0 ≤ zdiv (Wrd.unsigned x * multiplier) (Wrd.modulus 64) := by
    unfold zdiv
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    exact Int.ediv_nonneg (Int.mul_nonneg hx0 hm0) (by omega)
  have hhighlt : zdiv (Wrd.unsigned x * multiplier) (Wrd.modulus 64) <
      Wrd.modulus 64 := by
    unfold zdiv
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    exact Int.ediv_lt_of_lt_mul hmodpos hprodlt
  unfold Wrd.divu Wrd.mulhu
  rw [unsignedRepr hm0 hmmax]
  rw [shruDivPow _ p hp0 hpmax (by simp [Coqlib.two_power_nat]; omega)]
  rw [unsignedRepr hhigh0 hhighlt]
  change Wrd.repr 64 (zdiv (Wrd.unsigned x) (Wrd.unsigned y)) =
    Wrd.repr 64 (zdiv (zdiv (Wrd.unsigned x * multiplier)
      (Coqlib.two_power_nat 64)) (Coqlib.two_power_nat p.toNat))
  rw [zdivPowPow _ 64 p.toNat]
  rw [Int.mul_comm]
  exact congrArg (Wrd.repr 64) hquot

end CompCert.SelectDivproof.Old

/-! Evaluation lemmas for the division and remainder smart constructors. -/

namespace CompCert.SelectDivproof.Old

open CompCert.SelectDiv

open CminorSel

variable {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env} {m : Mem.mem}
  {hf : SplitLong.helper_functions} [LongFacts S ge sp env m hf]

private theorem evalIntconstInv {le : letenv} {n : I32} {v : Values.val}
    (h : eval_expr S ge sp env m le (.Eop (.Ointconst n) .Enil) v) : v = .Vint n := by
  cases h with
  | eval_Eop _ _ _ values _ hargs hop =>
      cases hargs
      exact (Option.some.inj hop).symm

private theorem isLongconstSound {le : letenv} {a : expr} {v : Values.val} {n : I64}
    (hc : SplitLong.is_longconst a = some n)
    (he : eval_expr S ge sp env m le a v) : v = .Vlong n := by
  cases a with
  | Eop op args =>
      cases op <;> try { simp [SplitLong.is_longconst] at hc }
      case Omakelong =>
        cases args with
        | Enil => simp [SplitLong.is_longconst] at hc
        | Econs high tail =>
          cases high <;> try { simp [SplitLong.is_longconst] at hc }
          case Eop hop hargs =>
            cases hop <;> try { simp [SplitLong.is_longconst] at hc }
            case Ointconst hi =>
              cases hargs <;> try { simp [SplitLong.is_longconst] at hc }
              case Enil =>
                cases tail with
                | Enil => simp [SplitLong.is_longconst] at hc
                | Econs low rest =>
                  cases low <;> try { simp [SplitLong.is_longconst] at hc }
                  case Eop lop largs =>
                    cases lop <;> try { simp [SplitLong.is_longconst] at hc }
                    case Ointconst lo =>
                      cases largs <;> try { simp [SplitLong.is_longconst] at hc }
                      case Enil =>
                        cases rest <;> try { simp [SplitLong.is_longconst] at hc }
                        case Enil =>
                          simp [SplitLong.is_longconst] at hc
                          subst n
                          cases he with
                          | eval_Eop _ _ _ values _ hargs hop =>
                            cases hargs with
                            | eval_Econs _ _ _ hv hvs hhigh htail =>
                              cases htail with
                              | eval_Econs _ _ _ lv lvs hlow hend =>
                                cases hend
                                rw [evalIntconstInv hhigh, evalIntconstInv hlow] at hop
                                exact (Option.some.inj hop).symm
  | _ => simp [SplitLong.is_longconst] at hc

private theorem unsignedReprLocal {bits : Nat} {z : Int}
    (hz0 : 0 ≤ z) (hzlt : z < Coqlib.two_power_nat bits) :
    Wrd.unsigned (Wrd.repr bits z) = z := by
  have hzmod : z % (2 : Int) ^ bits = z := Int.emod_eq_of_lt hz0 hzlt
  simp [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt, hzmod,
    Int.toNat_of_nonneg hz0]

set_option maxHeartbeats 8000000 in
private theorem evalDivluMull {le : letenv} {x y : I64} {p multiplier : Int}
    (hparams : divlu_mul_params (Wrd.unsigned y) = some (p, multiplier))
    (hlookup : le[0]? = some (.Vlong x)) :
    eval_expr S ge sp env m le (divlu_mull (hf := hf) p multiplier) (.Vlong (Wrd.divu x y)) := by
  rcases divluMulParamsChecked hparams with
    ⟨_, _, _, _, _, hp0, hpmax⟩
  have harg : eval_expr S ge sp env m le (.Eletvar 0) (.Vlong x) :=
    .eval_Eletvar le 0 (.Vlong x) hlookup
  obtain ⟨mulValue, hmul, hmulLd⟩ :=
    LongFacts.evalMullhu (hf := hf) (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (Wrd.repr 64 multiplier) harg
  have hmulEq : mulValue = .Vlong (Wrd.mulhu x (Wrd.repr 64 multiplier)) := by
    cases hmulLd
    rfl
  subst mulValue
  have hpUnsigned : Wrd.unsigned (Wrd.repr 32 p) = p := by
    exact unsignedReprLocal hp0 (by
      have h64 : (64 : Int) < Coqlib.two_power_nat 32 := by decide
      omega)
  have hshiftSem : Values.Val.shrlu (.Vlong (Wrd.mulhu x (Wrd.repr 64 multiplier)))
      (.Vint (Wrd.repr 32 p)) =
      .Vlong (Wrd.shru (Wrd.mulhu x (Wrd.repr 64 multiplier)) (Wrd.repr 64 p)) := by
    simp only [shrlu_eq_amount]; unfold shiftAmount64
    have h64Unsigned : Wrd.unsigned (Wrd.repr 32 64) = 64 :=
      unsignedReprLocal (by omega) (by decide)
    have hlt : Wrd.ltu (Wrd.repr 32 p) (Wrd.repr 32 64) = true := by
      unfold Wrd.ltu
      rw [hpUnsigned, h64Unsigned]
      exact decide_eq_true hpmax
    simp only [hlt, if_true]
    congr 2
    exact congrArg (Wrd.repr 64) hpUnsigned
  have hresult := divluMulShift (x := x) hparams
  obtain ⟨shiftValue, hshift, hshiftLd⟩ :=
    LongFacts.evalShrluimm (hf := hf) (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (Wrd.repr 32 p) hmul
  have hsem : Values.Val.shrlu (.Vlong (Wrd.mulhu x (Wrd.repr 64 multiplier)))
      (.Vint (Wrd.repr 32 p)) = .Vlong (Wrd.divu x y) := by
    rw [hshiftSem, hresult]
  rw [hsem] at hshiftLd
  cases hshiftLd
  exact hshift

private theorem evalDivuMul {le : letenv} {x y : I32} {p multiplier : Int}
    (hparams : divu_mul_params (Wrd.unsigned y) = some (p, multiplier))
    (hlookup : le[0]? = some (.Vint x)) :
    eval_expr S ge sp env m le (divu_mul p multiplier) (.Vint (Wrd.divu x y)) := by
  rcases divuMulParamsChecked hparams with ⟨_, _, _, _, _, hp0, hpmax⟩
  have harg : eval_expr S ge sp env m le (.Eletvar 0) (.Vint x) :=
    .eval_Eletvar le 0 (.Vint x) hlookup
  have hconst : eval_expr S ge sp env m le
      (.Eop (.Ointconst (Wrd.repr 32 multiplier)) .Enil)
      (.Vint (Wrd.repr 32 multiplier)) :=
    .eval_Eop le (.Ointconst (Wrd.repr 32 multiplier)) .Enil []
      (.Vint (Wrd.repr 32 multiplier)) (.eval_Enil le) rfl
  obtain ⟨mulValue, hmul, hmulLd⟩ :=
    Opb.evalMulhu (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) harg hconst
  have hmulEq : mulValue = .Vint (Wrd.mulhu x (Wrd.repr 32 multiplier)) := by
    cases hmulLd
    rfl
  subst mulValue
  obtain ⟨shiftValue, hshift, hshiftLd⟩ :=
    Opb.evalShruimm (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (Wrd.repr 32 p) hmul
  have hpUnsigned : Wrd.unsigned (Wrd.repr 32 p) = p :=
    unsignedReprLocal hp0 (by
      have h32 : (32 : Int) < Coqlib.two_power_nat 32 := by decide
      omega)
  have h32Unsigned : Wrd.unsigned (Wrd.repr 32 32) = 32 :=
    unsignedReprLocal (by omega) (by decide)
  have hlt : Wrd.ltu (Wrd.repr 32 p) (Wrd.repr 32 32) = true := by
    unfold Wrd.ltu
    rw [hpUnsigned, h32Unsigned]
    exact decide_eq_true hpmax
  have hsem : Values.Val.shru
      (.Vint (Wrd.mulhu x (Wrd.repr 32 multiplier))) (.Vint (Wrd.repr 32 p)) =
      .Vint (Wrd.divu x y) := by
    simp only [Values.Val.shru, Int.ltu, iwordsize_eq, Int.shru, hlt, if_true]
    rw [divuMulShift (x := x) hparams]
  rw [hsem] at hshiftLd
  cases hshiftLd
  exact hshift

private theorem evalDivsMul {le : letenv} {x y : I32} {p multiplier : Int}
    (hparams : divs_mul_params (Wrd.signed y) = some (p, multiplier))
    (hlookup : le[0]? = some (.Vint x)) :
    eval_expr S ge sp env m le (divs_mul p multiplier) (.Vint (Wrd.divs x y)) := by
  rcases divsMulParamsChecked hparams with ⟨_, _, _, _, _, hp0, hpmax⟩
  have harg : eval_expr S ge sp env m le (.Eletvar 0) (.Vint x) :=
    .eval_Eletvar le 0 (.Vint x) hlookup
  have hconst : eval_expr S ge sp env m le
      (.Eop (.Ointconst (Wrd.repr 32 multiplier)) .Enil)
      (.Vint (Wrd.repr 32 multiplier)) :=
    .eval_Eop le (.Ointconst (Wrd.repr 32 multiplier)) .Enil []
      (.Vint (Wrd.repr 32 multiplier)) (.eval_Enil le) rfl
  obtain ⟨mulValue, hmul, hmulLd⟩ :=
    Opb.evalMulhs (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) harg hconst
  have hmulEq : mulValue = .Vint (Wrd.mulhs x (Wrd.repr 32 multiplier)) := by
    cases hmulLd
    rfl
  subst mulValue
  obtain ⟨signValue, hsign, hsignLd⟩ :=
    Opb.evalShruimm (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (Wrd.repr 32 31) harg
  have hsignSem : Values.Val.shru (.Vint x) (.Vint (Wrd.repr 32 31)) =
      .Vint (Wrd.shru x (Wrd.repr 32 31)) := by
    simp [Values.Val.shru, Int.ltu, iwordsize_eq, Int.shru, Wrd.ltu, Wrd.unsigned, Wrd.repr]
  rw [hsignSem] at hsignLd
  cases hsignLd
  have hpUnsigned : Wrd.unsigned (Wrd.repr 32 p) = p :=
    unsignedReprLocal hp0 (by
      have h32 : (32 : Int) < Coqlib.two_power_nat 32 := by decide
      omega)
  have h32Unsigned : Wrd.unsigned (Wrd.repr 32 32) = 32 :=
    unsignedReprLocal (by omega) (by decide)
  have hlt : Wrd.ltu (Wrd.repr 32 p) (Wrd.repr 32 32) = true := by
    unfold Wrd.ltu
    rw [hpUnsigned, h32Unsigned]
    exact decide_eq_true hpmax
  by_cases hm : multiplier < Wrd.half_modulus 32
  · obtain ⟨shiftValue, hshift, hshiftLd⟩ :=
      Opb.evalShrimm (S := S) (ge := ge) (sp := sp)
        (env := env) (m := m) (Wrd.repr 32 p) hmul
    have hshiftSem : Values.Val.shr
        (.Vint (Wrd.mulhs x (Wrd.repr 32 multiplier))) (.Vint (Wrd.repr 32 p)) =
        .Vint (Wrd.shr (Wrd.mulhs x (Wrd.repr 32 multiplier)) (Wrd.repr 32 p)) := by
      simp only [Values.Val.shr, Int.ltu, iwordsize_eq, Int.shr, hlt, if_true]
    rw [hshiftSem] at hshiftLd
    cases hshiftLd
    obtain ⟨sumValue, hsum, hsumLd⟩ :=
      Opb.evalAdd (S := S) (ge := ge) (sp := sp)
        (env := env) (m := m) hshift hsign rfl
    have hsumEq : sumValue = .Vint
        (Wrd.add (Wrd.shr (Wrd.mulhs x (Wrd.repr 32 multiplier)) (Wrd.repr 32 p))
          (Wrd.shru x (Wrd.repr 32 31))) := by
      cases hsumLd
      rfl
    subst sumValue
    rw [divs_mul, if_pos hm]
    rw [divsMulShiftLow (x := x) hparams hm]
    exact hsum
  · have hmge : Wrd.half_modulus 32 ≤ multiplier := by omega
    obtain ⟨addValue, hadd, haddLd⟩ :=
      Opb.evalAdd (S := S) (ge := ge) (sp := sp)
        (env := env) (m := m) hmul harg rfl
    have haddEq : addValue = .Vint
        (Wrd.add (Wrd.mulhs x (Wrd.repr 32 multiplier)) x) := by
      cases haddLd
      rfl
    subst addValue
    obtain ⟨shiftValue, hshift, hshiftLd⟩ :=
      Opb.evalShrimm (S := S) (ge := ge) (sp := sp)
        (env := env) (m := m) (Wrd.repr 32 p) hadd
    have hshiftSem : Values.Val.shr
        (.Vint (Wrd.add (Wrd.mulhs x (Wrd.repr 32 multiplier)) x))
        (.Vint (Wrd.repr 32 p)) =
        .Vint (Wrd.shr (Wrd.add (Wrd.mulhs x (Wrd.repr 32 multiplier)) x)
          (Wrd.repr 32 p)) := by
      simp only [Values.Val.shr, Int.ltu, iwordsize_eq, Int.shr, hlt, if_true]
    rw [hshiftSem] at hshiftLd
    cases hshiftLd
    obtain ⟨sumValue, hsum, hsumLd⟩ :=
      Opb.evalAdd (S := S) (ge := ge) (sp := sp)
        (env := env) (m := m) hshift hsign rfl
    have hsumEq : sumValue = .Vint
        (Wrd.add
          (Wrd.shr (Wrd.add (Wrd.mulhs x (Wrd.repr 32 multiplier)) x)
            (Wrd.repr 32 p))
          (Wrd.shru x (Wrd.repr 32 31))) := by
      cases hsumLd
      rfl
    subst sumValue
    rw [divs_mul, if_neg hm]
    rw [divsMulShiftHigh (x := x) hparams hmge]
    exact hsum

end CompCert.SelectDivproof.Old

/-!
# Correctness of signed 32-bit division strength reduction

This is the signed 32-bit fragment of `backend/SelectDivproof.v`: it assembles
the arithmetic kernels into the public correctness contracts for `divs` and
`mods`.
-/

namespace CompCert.SelectDivproof.Old

open CompCert.SelectDiv

open CminorSel


variable {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env} {m : Mem.mem}
  {hf : SplitLong.helper_functions} [LongFacts S ge sp env m hf]

private theorem evalIntconst (le : letenv) (n : I32) :
    eval_expr S ge sp env m le (.Eop (.Ointconst n) .Enil) (.Vint n) :=
  .eval_Eop le (.Ointconst n) .Enil [] (.Vint n) (.eval_Enil le) rfl

private theorem isIntconstSound {le : letenv} {arg : expr} {value : Values.val} {n : I32}
    (hc : is_intconst arg = some n)
    (he : eval_expr S ge sp env m le arg value) : value = .Vint n := by
  cases arg with
  | Eop op args =>
      cases op <;> simp [is_intconst] at hc
      case Ointconst k =>
        subst k
        cases he with
        | eval_Eop _ _ _ values _ _ hop =>
            cases values <;> simp [Op.eval_operation] at hop
            exact hop.symm
  | _ => simp [is_intconst] at hc

private theorem evalShrximm {le : letenv} {arg : expr} {value result : Values.val}
    (n : I32) (harg : eval_expr S ge sp env m le arg value)
    (hsem : Values.Val.shrx value (.Vint n) = some result) :
    ∃ target, eval_expr S ge sp env m le (SelectOp.shrximm arg n) target ∧
      Values.Val.lessdef result target := by
  by_cases hn : n = 0
  · subst n
    cases value <;> simp [Values.Val.shrx] at hsem
    case Vint x =>
      rcases hsem with ⟨_, hresult⟩
      subst result
      refine ⟨.Vint x, by simpa [SelectOp.shrximm] using harg, ?_⟩
      simpa [Wrd.shrx, Wrd.shl, Wrd.divs, zquot, Wrd.one, Wrd.repr,
        Wrd.signed] using (Values.Val.lessdef_refl (.Vint x))
  · have hn0 : ¬(n == (0 : I32)) = true := by
      simpa only [beq_iff_eq] using hn
    refine ⟨result, ?_, .lessdef_refl _⟩
    rw [SelectOp.shrximm, if_neg hn0]
    exact .eval_Eop le (.Oshrximm n) (.Econs arg .Enil) [value] result
      (.eval_Econs le arg .Enil value [] harg (.eval_Enil le)) hsem

private theorem evalModFromDiv {le : letenv} {quot : expr} {x q : I32} (n : I32)
    (hquot : eval_expr S ge sp env m le quot (.Vint q))
    (hlookup : le[0]? = some (.Vint x)) :
    eval_expr S ge sp env m le (mod_from_div quot n)
      (.Vint (Wrd.sub x (Wrd.mul q n))) := by
  obtain ⟨mulValue, hmul, hmulLd⟩ :=
    Opb.evalMulimm (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) n hquot
  have hmulEq : mulValue = .Vint (Wrd.mul q n) := by
    cases hmulLd
    rfl
  subst mulValue
  have hx : eval_expr S ge sp env m le (.Eletvar 0) (.Vint x) :=
    .eval_Eletvar le 0 (.Vint x) hlookup
  exact .eval_Eop le .Osub _ [(.Vint x), (.Vint (Wrd.mul q n))] _
    (.eval_Econs le _ _ _ _ hx (.eval_Econs le _ _ _ _ hmul (.eval_Enil le))) rfl

private theorem modsEqSubDivs (x y : I32) :
    Wrd.mods x y = Wrd.sub x (Wrd.mul (Wrd.divs x y) y) := by
  have hrem : zrem (Wrd.signed x) (Wrd.signed y) =
      Wrd.signed x - zquot (Wrd.signed x) (Wrd.signed y) * Wrd.signed y := by
    have h := Int.tdiv_mul_add_tmod (Wrd.signed x) (Wrd.signed y)
    simp only [zquot, zrem]
    omega
  rw [Wrd.mods, hrem, Wrd.sub, Wrd.mul, Wrd.divs]
  change BitVec.ofInt 32
      (Wrd.signed x - zquot (Wrd.signed x) (Wrd.signed y) * Wrd.signed y) =
    x - BitVec.ofInt 32 (zquot (Wrd.signed x) (Wrd.signed y)) * y
  simp only [Int.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
    BitVec.ofInt_mul, BitVec.ofInt_toInt, Wrd.signed]

private theorem evalModsBase {le : letenv} {a b : expr} {x y z : Values.val}
    (ha : eval_expr S ge sp env m le a x)
    (hb : eval_expr S ge sp env m le b y)
    (hmod : Cminor.eval_binop .Omod x y m = some z) :
    ∃ target, eval_expr S ge sp env m le (SelectOp.mods_base a b) target ∧
      Values.Val.lessdef z target :=
  Opb.evalModsBase ha hb hmod

private theorem evalDivsimm {le : letenv} {arg : expr} {value result : Values.val}
    (n : I32) (harg : eval_expr S ge sp env m le arg value)
    (hdiv : Cminor.eval_binop .Odiv value (.Vint n) m = some result) :
    ∃ target, eval_expr S ge sp env m le (divsimm arg n) target ∧
      Values.Val.lessdef result target := by
  cases value <;> simp [Cminor.eval_binop, Values.Val.divs, Int.eq, Int.zero, Int.mone, Int.repr, Int.min_signed] at hdiv
  case Vint x =>
    rcases hdiv with ⟨hok, hr⟩
    have hresult : result = .Vint (Wrd.divs x n) := hr.symm
    subst result
    unfold divsimm
    try simp only [Int.is_power2, Wrd.eq, Wrd.zero, Int.ltu, Int.repr, Int.sub, Int.one, Int.unsigned, Int.signed, Int64.is_power2, Int64.unsigned, Int64.signed, Int64.sub, Int64.one, Int64.repr, Int.divs, Int.divu, Int.mods, Int.modu, Int64.divs, Int64.divu, Int64.mods, Int64.modu]
    cases hp : Wrd.is_power2 n with
    | some shift =>
        by_cases hlt : Wrd.ltu shift (Wrd.repr 32 31) = true
        · simp only [hlt, if_true]
          apply evalShrximm shift harg
          simp only [Values.Val.shrx, hlt, if_true, Int.shrx]
          rw [← Wrd.divsPow2 hp]
        · simp only [hlt]
          exact evalDivsBase harg (evalIntconst le n) (by
            simp [Cminor.eval_binop, Values.Val.divs, Int.eq, Int.zero, Int.mone, Int.repr, Int.min_signed, hok.1]
            exact hok.2)
    | none =>
        simp only
        by_cases hsize : Compopts.optim_for_size () = true
        · rw [if_pos hsize]
          exact evalDivsBase harg (evalIntconst le n) (by
            simp [Cminor.eval_binop, Values.Val.divs, Int.eq, Int.zero, Int.mone, Int.repr, Int.min_signed, hok.1]
            exact hok.2)
        · rw [if_neg hsize]
          cases hparams : divs_mul_params (Wrd.signed n) with
          | none =>
              simp only
              exact evalDivsBase harg (evalIntconst le n) (by
                simp [Cminor.eval_binop, Values.Val.divs, Int.eq, Int.zero, Int.mone, Int.repr, Int.min_signed, hok.1]
                exact hok.2)
          | some params =>
              rcases params with ⟨p, multiplier⟩
              simp only
              exact ⟨.Vint (Wrd.divs x n),
                .eval_Elet le arg _ (.Vint x) _ harg (evalDivsMul hparams rfl),
                .lessdef_refl _⟩

private theorem evalDivs :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) divs .Odiv := by
  intro le a x b y z ha hb hdiv
  unfold divs
  try simp only [Int.is_power2, Int.eq, Int.zero, Wrd.eq, Wrd.zero, Int.ltu, Int.sub, Int.one, Int.unsigned, Int.signed, Int64.is_power2, Int64.unsigned, Int64.signed, Int64.sub, Int64.one, Int64.repr, Int.divs, Int.divu, Int.mods, Int.modu, Int64.divs, Int64.divu, Int64.mods, Int64.modu]
  cases hbConst : is_intconst b with
  | none =>
      simp only
      exact evalDivsBase ha hb hdiv
  | some n₂ =>
      have hy := isIntconstSound hbConst hb
      subst y
      cases haConst : is_intconst a with
      | none =>
          simp only
          exact evalDivsimm n₂ ha hdiv
      | some n₁ =>
          have hx := isIntconstSound haConst ha
          subst x
          simp only
          by_cases hz : (n₂ == (0 : I32)) = true
          · simp only [hz, ↓reduceIte]
            exact evalDivsBase ha hb hdiv
          · simp only [hz, ↓reduceIte]
            have hresult : z = .Vint (Wrd.divs n₁ n₂) := by
              simp [Cminor.eval_binop, Values.Val.divs, Int.eq, Int.zero, Int.mone, Int.repr, Int.min_signed] at hdiv
              exact hdiv.2.symm
            subst z
            exact ⟨.Vint (Wrd.divs n₁ n₂), evalIntconst le _, .lessdef_refl _⟩

private theorem evalModsimm {le : letenv} {arg : expr} {value result : Values.val}
    (n : I32) (harg : eval_expr S ge sp env m le arg value)
    (hmod : Cminor.eval_binop .Omod value (.Vint n) m = some result) :
    ∃ target, eval_expr S ge sp env m le (modsimm arg n) target ∧
      Values.Val.lessdef result target := by
  cases value <;> simp [Cminor.eval_binop, Values.Val.mods, Int.eq, Int.zero, Int.mone, Int.repr, Int.min_signed] at hmod
  case Vint x =>
    rcases hmod with ⟨hok, hr⟩
    have hresult : result = .Vint (Wrd.mods x n) := hr.symm
    subst result
    have hrem := modsEqSubDivs x n
    unfold modsimm
    try simp only [Int.is_power2, Wrd.eq, Wrd.zero, Int.ltu, Int.repr, Int.sub, Int.one, Int.unsigned, Int.signed, Int64.is_power2, Int64.unsigned, Int64.signed, Int64.sub, Int64.one, Int64.repr, Int.divs, Int.divu, Int.mods, Int.modu, Int64.divs, Int64.divu, Int64.mods, Int64.modu]
    cases hp : Wrd.is_power2 n with
    | some shift =>
        by_cases hlt : Wrd.ltu shift (Wrd.repr 32 31) = true
        · simp only [hlt, if_true]
          have hvar : eval_expr S ge sp env m (.Vint x :: le)
              (.Eletvar 0) (.Vint x) := .eval_Eletvar _ 0 _ rfl
          have hlet : eval_expr S ge sp env m (.Vint x :: le)
              (SelectOp.shrximm (.Eletvar 0) shift) (.Vint (Wrd.divs x n)) := by
            obtain ⟨target, htarget, htargetLd⟩ := evalShrximm (S := S) (ge := ge)
              (sp := sp) (env := env) (m := m) shift
              hvar (by
                simp only [Values.Val.shrx, hlt, if_true, Int.shrx]
                rw [← Wrd.divsPow2 hp])
            cases htargetLd
            exact htarget
          refine ⟨.Vint (Wrd.mods x n), ?_, .lessdef_refl _⟩
          rw [hrem]
          exact .eval_Elet le arg _ (.Vint x) _ harg
            (evalModFromDiv n hlet rfl)
        · simp only [hlt]
          exact evalModsBase harg (evalIntconst le n) (by
            simp [Cminor.eval_binop, Values.Val.mods, Int.eq, Int.zero, Int.mone, Int.repr, Int.min_signed, hok.1]
            exact hok.2)
    | none =>
        simp only
        by_cases hsize : Compopts.optim_for_size () = true
        · rw [if_pos hsize]
          exact evalModsBase harg (evalIntconst le n) (by
            simp [Cminor.eval_binop, Values.Val.mods, Int.eq, Int.zero, Int.mone, Int.repr, Int.min_signed, hok.1]
            exact hok.2)
        · rw [if_neg hsize]
          cases hparams : divs_mul_params (Wrd.signed n) with
          | none =>
              simp only
              exact evalModsBase harg (evalIntconst le n) (by
                simp [Cminor.eval_binop, Values.Val.mods, Int.eq, Int.zero, Int.mone, Int.repr, Int.min_signed, hok.1]
                exact hok.2)
          | some params =>
              rcases params with ⟨p, multiplier⟩
              simp only
              have hquot : eval_expr S ge sp env m (.Vint x :: le)
                  (divs_mul p multiplier) (.Vint (Wrd.divs x n)) :=
                evalDivsMul hparams rfl
              refine ⟨.Vint (Wrd.mods x n), ?_, .lessdef_refl _⟩
              rw [hrem]
              exact .eval_Elet le arg _ (.Vint x) _ harg
                (evalModFromDiv n hquot rfl)

private theorem evalMods :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) mods .Omod := by
  intro le a x b y z ha hb hmod
  unfold mods
  try simp only [Int.is_power2, Int.eq, Int.zero, Wrd.eq, Wrd.zero, Int.ltu, Int.sub, Int.one, Int.unsigned, Int.signed, Int64.is_power2, Int64.unsigned, Int64.signed, Int64.sub, Int64.one, Int64.repr, Int.divs, Int.divu, Int.mods, Int.modu, Int64.divs, Int64.divu, Int64.mods, Int64.modu]
  cases hbConst : is_intconst b with
  | none =>
      simp only
      exact evalModsBase ha hb hmod
  | some n₂ =>
      have hy := isIntconstSound hbConst hb
      subst y
      cases haConst : is_intconst a with
      | none =>
          simp only
          exact evalModsimm n₂ ha hmod
      | some n₁ =>
          have hx := isIntconstSound haConst ha
          subst x
          simp only
          by_cases hz : (n₂ == (0 : I32)) = true
          · simp only [hz, ↓reduceIte]
            exact evalModsBase ha hb hmod
          · simp only [hz, ↓reduceIte]
            have hresult : z = .Vint (Wrd.mods n₁ n₂) := by
              simp [Cminor.eval_binop, Values.Val.mods, Int.eq, Int.zero, Int.mone, Int.repr, Int.min_signed] at hmod
              exact hmod.2.symm
            subst z
            exact ⟨.Vint (Wrd.mods n₁ n₂), evalIntconst le _, .lessdef_refl _⟩

end CompCert.SelectDivproof.Old

/-!
Correctness of the unsigned division and remainder smart constructors.

This is the unsigned part of CompCert 3.17 `SelectDivproof.v`: the two
32-bit constructors and their 64-bit counterparts.
-/

namespace CompCert.SelectDivproof.Old

open CompCert.SelectDiv

open CminorSel


variable {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env} {m : Mem.mem}
  {hf : SplitLong.helper_functions} [LongFacts S ge sp env m hf]

private theorem evalIntconst_uns (le : letenv) (n : I32) :
    eval_expr S ge sp env m le (.Eop (.Ointconst n) .Enil) (.Vint n) :=
  .eval_Eop le (.Ointconst n) .Enil [] (.Vint n) (.eval_Enil le) rfl

private theorem isIntconstSound_uns {le : letenv} {arg : expr} {value : Values.val} {n : I32}
    (hc : is_intconst arg = some n)
    (heval : eval_expr S ge sp env m le arg value) : value = .Vint n := by
  cases arg <;> try { simp [is_intconst] at hc }
  case Eop op args =>
    cases op <;> try { simp [is_intconst] at hc }
    case Ointconst c =>
      simp [is_intconst] at hc
      subst n
      cases heval with
      | eval_Eop _ _ _ values _ hargs hop =>
          cases hargs with
          | eval_Enil => exact (Option.some.inj hop).symm
          | eval_Econs => simp [Op.eval_operation] at hop

private theorem moduDivu {w : Nat} (x y : Wrd w) (hy : y ≠ 0) :
    Wrd.modu x y = Wrd.sub x (Wrd.mul (Wrd.divu x y) y) := by
  have hyu : y.toNat ≠ 0 := by
    intro h
    apply hy
    apply BitVec.eq_of_toNat_eq
    simpa using h
  have hxrepr : Wrd.repr w (Wrd.unsigned x) = x := by
    apply BitVec.eq_of_toNat_eq
    simp [Wrd.repr, Wrd.unsigned]
  have hyrepr : Wrd.repr w (Wrd.unsigned y) = y := by
    apply BitVec.eq_of_toNat_eq
    simp [Wrd.repr, Wrd.unsigned]
  have hxrepr' : BitVec.ofInt w (Wrd.unsigned x) = x := hxrepr
  have hyrepr' : BitVec.ofInt w (Wrd.unsigned y) = y := hyrepr
  have halg : zmod (Wrd.unsigned x) (Wrd.unsigned y) =
      Wrd.unsigned x - zdiv (Wrd.unsigned x) (Wrd.unsigned y) * Wrd.unsigned y := by
    simpa [zmod, zdiv, Int.mul_comm] using
      (Int.fmod_def (Wrd.unsigned x) (Wrd.unsigned y))
  unfold Wrd.modu
  rw [if_neg]
  · rw [halg]
    unfold Wrd.sub Wrd.mul Wrd.divu Wrd.repr
    calc
      BitVec.ofInt w
          (Wrd.unsigned x - zdiv (Wrd.unsigned x) (Wrd.unsigned y) * Wrd.unsigned y) =
          BitVec.ofInt w (Wrd.unsigned x) -
            BitVec.ofInt w
              (zdiv (Wrd.unsigned x) (Wrd.unsigned y) * Wrd.unsigned y) := by
              rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
                ← BitVec.sub_eq_add_neg]
      _ = x - BitVec.ofInt w (zdiv (Wrd.unsigned x) (Wrd.unsigned y)) * y := by
              rw [BitVec.ofInt_mul, hxrepr', hyrepr']
  · exact by simpa [Wrd.unsigned] using hyu

private theorem evalModuBase :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) SelectOp.modu_base .Omodu :=
  Opb.evalModuBase

private theorem evalModluBase :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (SelectLong.modlu_base (hf := hf)) .Omodlu :=
  LongFacts.evalModluBase (hf := hf)

private theorem evalDivuimm {le : letenv} {arg : expr} {x : Values.val} {n : I32}
    {result : Values.val} (harg : eval_expr S ge sp env m le arg x)
    (hdiv : Cminor.eval_binop .Odivu x (.Vint n) m = some result) :
    ∃ value, eval_expr S ge sp env m le (divuimm arg n) value ∧
      Values.Val.lessdef result value := by
  cases x <;> simp [Cminor.eval_binop, Values.Val.divu, Int.eq, Int.zero] at hdiv
  case Vint x =>
    rcases hdiv with ⟨hn, rfl⟩
    have hsource : Cminor.eval_binop .Odivu (.Vint x) (.Vint n) m =
        some (.Vint (Wrd.divu x n)) := by
      simp [Cminor.eval_binop, Values.Val.divu, Int.eq, Int.zero, hn]
    unfold divuimm
    try simp only [Int.is_power2, Wrd.eq, Wrd.zero, Int.ltu, Int.sub, Int.one, Int.unsigned, Int.signed, Int64.is_power2, Int64.unsigned, Int64.signed, Int64.sub, Int64.one, Int64.repr, Int.divs, Int.divu, Int.mods, Int.modu, Int64.divs, Int64.divu, Int64.mods, Int64.modu]
    cases hp : Wrd.is_power2 n with
    | some logn =>
        simp only
        obtain ⟨value, heval, hless⟩ :=
          Opb.evalShruimm (S := S) (ge := ge)
            (sp := sp) (env := env) (m := m) logn harg
        have hrange : logn.toNat < 32 := Wrd.isPower2Range hp
        have hlt : Wrd.ltu logn (Wrd.repr 32 32) = true := by
          simp only [Wrd.ltu, decide_eq_true_eq]
          have hi : (Wrd.repr 32 32).toNat = 32 := by decide
          change (logn.toNat : Int) < ((Wrd.repr 32 32).toNat : Int)
          rw [hi]
          exact_mod_cast hrange
        have hsem : Values.Val.shru (.Vint x) (.Vint logn) =
            .Vint (Wrd.divu x n) := by
          simp only [Values.Val.shru, Int.ltu, iwordsize_eq, Int.shru, hlt, if_true]
          rw [Wrd.divuPow2 hp]
        rw [hsem] at hless
        exact ⟨value, heval, hless⟩
    | none =>
        simp only [Compopts.optim_for_size, Bool.false_eq_true, if_false]
        cases hparams : divu_mul_params (Wrd.unsigned n) with
        | none =>
            exact evalDivuBase harg (evalIntconst_uns le n) hsource
        | some params =>
            rcases params with ⟨p, multiplier⟩
            refine ⟨.Vint (Wrd.divu x n), ?_, .lessdef_refl _⟩
            apply eval_expr.eval_Elet le arg _ (.Vint x) _ harg
            exact evalDivuMul hparams rfl

private theorem evalDivu :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) divu .Odivu := by
  intro le a x b y result ha hb hdiv
  unfold divu
  try simp only [Int.is_power2, Int.eq, Int.zero, Wrd.eq, Wrd.zero, Int.ltu, Int.sub, Int.one, Int.unsigned, Int.signed, Int64.is_power2, Int64.unsigned, Int64.signed, Int64.sub, Int64.one, Int64.repr, Int.divs, Int.divu, Int.mods, Int.modu, Int64.divs, Int64.divu, Int64.mods, Int64.modu]
  cases hbconst : is_intconst b with
  | none =>
      simp only [hbconst]
      exact evalDivuBase ha hb hdiv
  | some n =>
      have hy := isIntconstSound_uns hbconst hb
      subst y
      cases haconst : is_intconst a with
      | none =>
          simp only [hbconst, haconst]
          exact evalDivuimm ha hdiv
      | some xconst =>
          have hx := isIntconstSound_uns haconst ha
          subst x
          simp only [hbconst, haconst]
          by_cases hn : n = 0
          · subst n
            simp [Cminor.eval_binop, Values.Val.divu, Int.eq, Int.zero] at hdiv
          · have hzero : (n == (0 : I32)) = false := by simpa [beq_iff_eq]
            simp only [hzero, Bool.false_eq_true, ↓reduceIte]
            have hresult : result = .Vint (Wrd.divu xconst n) := by
              simp [Cminor.eval_binop, Values.Val.divu, Int.eq, Int.zero] at hdiv
              exact hdiv.2.symm
            subst result
            exact ⟨.Vint (Wrd.divu xconst n), evalIntconst_uns le _, .lessdef_refl _⟩

private theorem evalModFromDiv_uns {le : letenv} {quotient : expr} {x q : I32}
    (n : I32) (hquotient : eval_expr S ge sp env m le quotient (.Vint q))
    (hlookup : le[0]? = some (.Vint x)) :
    eval_expr S ge sp env m le (mod_from_div quotient n)
      (.Vint (Wrd.sub x (Wrd.mul q n))) := by
  obtain ⟨mulValue, hmul, hmulLess⟩ :=
    Opb.evalMulimm (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) n hquotient
  have hmulValue : mulValue = .Vint (Wrd.mul q n) := by
    cases hmulLess
    rfl
  subst mulValue
  unfold mod_from_div
  apply eval_expr.eval_Eop le .Osub _ [.Vint x, .Vint (Wrd.mul q n)] _
  · exact .eval_Econs _ _ _ _ _ (.eval_Eletvar le 0 (.Vint x) hlookup)
      (.eval_Econs _ _ _ _ _ hmul (.eval_Enil _))
  · rfl

private theorem evalModuimm {le : letenv} {arg : expr} {x : Values.val} {n : I32}
    {result : Values.val} (harg : eval_expr S ge sp env m le arg x)
    (hmod : Cminor.eval_binop .Omodu x (.Vint n) m = some result) :
    ∃ value, eval_expr S ge sp env m le (moduimm arg n) value ∧
      Values.Val.lessdef result value := by
  cases x <;> simp [Cminor.eval_binop, Values.Val.modu, Int.eq, Int.zero] at hmod
  case Vint x =>
    rcases hmod with ⟨hn, rfl⟩
    have hsource : Cminor.eval_binop .Omodu (.Vint x) (.Vint n) m =
        some (.Vint (Wrd.modu x n)) := by
      simp [Cminor.eval_binop, Values.Val.modu, Int.eq, Int.zero, hn]
    unfold moduimm
    try simp only [Int.is_power2, Wrd.eq, Wrd.zero, Int.ltu, Int.sub, Int.one, Int.unsigned, Int.signed, Int64.is_power2, Int64.unsigned, Int64.signed, Int64.sub, Int64.one, Int64.repr, Int.divs, Int.divu, Int.mods, Int.modu, Int64.divs, Int64.divu, Int64.mods, Int64.modu]
    cases hp : Wrd.is_power2 n with
    | some logn =>
        simp only
        obtain ⟨value, heval, hless⟩ :=
          Opb.evalAndimm (S := S) (ge := ge)
            (sp := sp) (env := env) (m := m) (n - 1) harg
        have hsem : Values.Val.and (.Vint x) (.Vint (n - 1)) =
            .Vint (Wrd.modu x n) := by
          simp only [Values.Val.and]
          rw [Wrd.moduAndPow2 hp]
          rfl
        rw [hsem] at hless
        exact ⟨value, heval, hless⟩
    | none =>
        simp only [Compopts.optim_for_size, Bool.false_eq_true, if_false]
        cases hparams : divu_mul_params (Wrd.unsigned n) with
        | none =>
            exact evalModuBase harg (evalIntconst_uns le n) hsource
        | some params =>
            rcases params with ⟨p, multiplier⟩
            refine ⟨.Vint (Wrd.modu x n), ?_, .lessdef_refl _⟩
            apply eval_expr.eval_Elet le arg _ (.Vint x) _ harg
            rw [moduDivu x n hn]
            exact evalModFromDiv_uns n (evalDivuMul hparams rfl) rfl

private theorem evalModu :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) modu .Omodu := by
  intro le a x b y result ha hb hmod
  unfold modu
  try simp only [Int.is_power2, Int.eq, Int.zero, Wrd.eq, Wrd.zero, Int.ltu, Int.sub, Int.one, Int.unsigned, Int.signed, Int64.is_power2, Int64.unsigned, Int64.signed, Int64.sub, Int64.one, Int64.repr, Int.divs, Int.divu, Int.mods, Int.modu, Int64.divs, Int64.divu, Int64.mods, Int64.modu]
  cases hbconst : is_intconst b with
  | none =>
      simp only [hbconst]
      exact evalModuBase ha hb hmod
  | some n =>
      have hy := isIntconstSound_uns hbconst hb
      subst y
      cases haconst : is_intconst a with
      | none =>
          simp only [hbconst, haconst]
          exact evalModuimm ha hmod
      | some xconst =>
          have hx := isIntconstSound_uns haconst ha
          subst x
          simp only [hbconst, haconst]
          by_cases hn : n = 0
          · subst n
            simp [Cminor.eval_binop, Values.Val.modu, Int.eq, Int.zero] at hmod
          · have hzero : (n == (0 : I32)) = false := by simpa [beq_iff_eq]
            simp only [hzero, Bool.false_eq_true, ↓reduceIte]
            have hresult : result = .Vint (Wrd.modu xconst n) := by
              simp [Cminor.eval_binop, Values.Val.modu, Int.eq, Int.zero] at hmod
              exact hmod.2.symm
            subst result
            exact ⟨.Vint (Wrd.modu xconst n), evalIntconst_uns le _, .lessdef_refl _⟩

private theorem evalDivlu :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (divlu (hf := hf)) .Odivlu := by
  intro le a x b y result ha hb hdiv
  unfold divlu
  try simp only [Int.is_power2, Wrd.eq, Wrd.zero, Int.ltu, Int.sub, Int.one, Int.unsigned, Int.signed, Int64.is_power2, Int64.unsigned, Int64.signed, Int64.sub, Int64.one, Int64.repr, Int.divs, Int.divu, Int.mods, Int.modu, Int64.divs, Int64.divu, Int64.mods, Int64.modu]
  cases hbconst : SelectLong.is_longconst b with
  | none =>
      simp only [hbconst]
      exact evalDivluBase ha hb hdiv
  | some n =>
    cases haconst : SelectLong.is_longconst a with
    | some n₁ =>
      simp only [hbconst, haconst]
      have hx := LongFacts.isLongconstSound (hf := hf) haconst ha
      have hy := LongFacts.isLongconstSound (hf := hf) hbconst hb
      subst x
      subst y
      simp [Cminor.eval_binop, Values.Val.divlu] at hdiv
      rcases hdiv with ⟨_, rfl⟩
      exact ⟨.Vlong (Wrd.divu n₁ n),
        LongFacts.evalLongconst (hf := hf) le _, .lessdef_refl _⟩
    | none =>
      simp only [hbconst, haconst]
      have hy := LongFacts.isLongconstSound (hf := hf) hbconst hb
      subst y
      change ∃ value, eval_expr S ge sp env m le
          (match (Wrd.is_power2 n).map
              (fun logn => Wrd.repr 32 (Wrd.unsigned logn)) with
           | some shift => SelectLong.shrluimm a shift
           | none =>
             if Compopts.optim_for_size () then SelectLong.divlu_base (hf := hf) a b
             else match divlu_mul_params (Wrd.unsigned n) with
               | none => SelectLong.divlu_base (hf := hf) a b
               | some (p, multiplier) => .Elet a (divlu_mull (hf := hf) p multiplier)) value ∧
          Values.Val.lessdef result value
      cases hp : Wrd.is_power2 n with
      | some logn =>
        simp only [hp, Option.map_some]
        cases x <;> simp [Cminor.eval_binop, Values.Val.divlu] at hdiv
        case Vlong x =>
          rcases hdiv with ⟨hn, rfl⟩
          obtain ⟨value, heval, hless⟩ :=
            LongFacts.evalShrluimm (hf := hf)
              (S := S) (ge := ge) (sp := sp) (env := env) (m := m)
              (Wrd.repr 32 (Wrd.unsigned logn)) ha
          have hrange : logn.toNat < 64 := Wrd.isPower2Range hp
          have hcount : Wrd.repr 64
              (Wrd.unsigned (Wrd.repr 32 (Wrd.unsigned logn))) = logn := by
            apply BitVec.eq_of_toNat_eq
            simp [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt]
            omega
          have hlt : Wrd.ltu (Wrd.repr 32 (Wrd.unsigned logn))
              (Wrd.repr 32 64) = true := by
            simp only [Wrd.ltu, decide_eq_true_eq]
            simp [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt]
            omega
          have hsem : Values.Val.shrlu (.Vlong x)
              (.Vint (Wrd.repr 32 (Wrd.unsigned logn))) =
              .Vlong (Wrd.divu x n) := by
            simp only [shrlu_eq_amount]; unfold shiftAmount64
            simp only [hlt, if_true]
            rw [hcount, ← Wrd.divuPow2 hp]
          rw [hsem] at hless
          exact ⟨value, heval, hless⟩
      | none =>
        simp only [hp, Option.map_none, Compopts.optim_for_size,
          Bool.false_eq_true, if_false]
        cases hparams : divlu_mul_params (Wrd.unsigned n) with
        | none => exact evalDivluBase ha hb hdiv
        | some params =>
          rcases params with ⟨p, multiplier⟩
          cases x <;> simp [Cminor.eval_binop, Values.Val.divlu] at hdiv
          case Vlong x =>
            rcases hdiv with ⟨_, rfl⟩
            refine ⟨.Vlong (Wrd.divu x n), ?_, .lessdef_refl _⟩
            apply eval_expr.eval_Elet le a _ (.Vlong x) _ ha
            exact evalDivluMull hparams rfl

private theorem evalModlFromDivl {le : letenv} {quotient : expr} {x q : I64}
    (n : I64) (hquotient : eval_expr S ge sp env m le quotient (.Vlong q))
    (hlookup : le[0]? = some (.Vlong x)) :
    eval_expr S ge sp env m le (modl_from_divl (hf := hf) quotient n)
      (.Vlong (Wrd.sub x (Wrd.mul q n))) := by
  obtain ⟨mulValue, hmul, hmulLess⟩ :=
    LongFacts.evalMullimm (hf := hf) (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) n hquotient
  have hmulValue : mulValue = .Vlong (Wrd.mul q n) := by
    cases hmulLess
    rfl
  subst mulValue
  have hx : eval_expr S ge sp env m le (.Eletvar 0) (.Vlong x) :=
    .eval_Eletvar le 0 _ hlookup
  have hsource : Cminor.eval_binop .Osubl (.Vlong x)
      (.Vlong (Wrd.mul q n)) m = some (.Vlong (Wrd.sub x (Wrd.mul q n))) := rfl
  obtain ⟨value, heval, hless⟩ :=
    LongFacts.evalSubl (hf := hf) (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) hx hmul hsource
  have hvalue : value = .Vlong (Wrd.sub x (Wrd.mul q n)) := by
    cases hless
    rfl
  subst value
  exact heval

private theorem evalModlu :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (modlu (hf := hf)) .Omodlu := by
  intro le a x b y result ha hb hmod
  unfold modlu
  try simp only [Int.is_power2, Wrd.eq, Wrd.zero, Int.ltu, Int.sub, Int.one, Int.unsigned, Int.signed, Int64.is_power2, Int64.unsigned, Int64.signed, Int64.sub, Int64.one, Int64.repr, Int.divs, Int.divu, Int.mods, Int.modu, Int64.divs, Int64.divu, Int64.mods, Int64.modu]
  cases hbconst : SelectLong.is_longconst b with
  | none =>
      simp only [hbconst]
      exact evalModluBase ha hb hmod
  | some n =>
    cases haconst : SelectLong.is_longconst a with
    | some n₁ =>
      simp only [hbconst, haconst]
      have hx := LongFacts.isLongconstSound (hf := hf) haconst ha
      have hy := LongFacts.isLongconstSound (hf := hf) hbconst hb
      subst x
      subst y
      simp [Cminor.eval_binop, Values.Val.modlu] at hmod
      rcases hmod with ⟨_, rfl⟩
      exact ⟨.Vlong (Wrd.modu n₁ n),
        LongFacts.evalLongconst (hf := hf) le _, .lessdef_refl _⟩
    | none =>
      simp only [hbconst, haconst]
      have hy := LongFacts.isLongconstSound (hf := hf) hbconst hb
      subst y
      cases hpower : Wrd.is_power2 n with
      | some logn =>
        simp only [hpower]
        cases x <;> simp [Cminor.eval_binop, Values.Val.modlu] at hmod
        case Vlong x =>
          rcases hmod with ⟨_, rfl⟩
          have hsource : Cminor.eval_binop .Oandl (.Vlong x) (.Vlong (n - 1)) m =
              some (.Vlong (Wrd.modu x n)) := by
            simp only [Cminor.eval_binop, Values.Val.andl, Int64.and]
            rw [Wrd.moduAndPow2 hpower]
            rfl
          exact LongFacts.evalAndl (hf := hf)
            (S := S) (ge := ge) (sp := sp) (env := env) (m := m)
            ha (LongFacts.evalLongconst (hf := hf) le (n - 1)) hsource
      | none =>
        simp only [hpower, Compopts.optim_for_size, Bool.false_eq_true, if_false]
        cases hparams : divlu_mul_params (Wrd.unsigned n) with
        | none => exact evalModluBase ha hb hmod
        | some params =>
          rcases params with ⟨p, multiplier⟩
          cases x <;> simp [Cminor.eval_binop, Values.Val.modlu] at hmod
          case Vlong x =>
            rcases hmod with ⟨hn, rfl⟩
            refine ⟨.Vlong (Wrd.modu x n), ?_, .lessdef_refl _⟩
            apply eval_expr.eval_Elet le a _ (.Vlong x) _ ha
            rw [moduDivu x n hn]
            exact evalModlFromDivl n (evalDivluMull hparams rfl) rfl

end CompCert.SelectDivproof.Old

/-! Correctness of signed 64-bit division strength reduction. -/

namespace CompCert.SelectDivproof.Old

open CompCert.SelectDiv

-- Lean: `Int64.shrx'` with a 64-bit shift amount.
private theorem int64_shrx'_eq (x : I64) (y : I32) :
    Int64.shrx' x y = Wrd.shrx x (Wrd.repr 64 (Wrd.unsigned y)) := by
  have h : (Wrd.repr 64 (Wrd.unsigned y)).toNat = y.toNat := by
    simp only [Wrd.repr, Wrd.unsigned]
    have := y.isLt
    rw [BitVec.toNat_ofInt]; omega
  simp only [Int64.shrx', Int64.shl', Wrd.shrx, Wrd.shl, h]

open CminorSel


variable {S : ExtSpec} {ge : genv} {sp : Values.val} {env : Cminor.env} {m : Mem.mem}
  {hf : SplitLong.helper_functions} [LongFacts S ge sp env m hf]

private theorem unsignedReprLocal_ls {bits : Nat} {z : Int}
    (hz0 : 0 ≤ z) (hzlt : z < Coqlib.two_power_nat bits) :
    Wrd.unsigned (Wrd.repr bits z) = z := by
  have hzmod : z % (2 : Int) ^ bits = z := Int.emod_eq_of_lt hz0 hzlt
  simp [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt, hzmod,
    Int.toNat_of_nonneg hz0]

private theorem evalDivlsMull {le : letenv} {x y : I64} {p multiplier : Int}
    (hparams : divls_mul_params (Wrd.signed y) = some (p, multiplier))
    (hlookup : le[0]? = some (.Vlong x)) :
    eval_expr S ge sp env m le (divls_mull (hf := hf) p multiplier) (.Vlong (Wrd.divs x y)) := by
  rcases divlsMulParamsChecked hparams with
    ⟨_, _, _, hm0, hmmax, hp0, hpmax⟩
  have harg : eval_expr S ge sp env m le (.Eletvar 0) (.Vlong x) :=
    .eval_Eletvar le 0 (.Vlong x) hlookup
  obtain ⟨mulValue, hmul, hmulLd⟩ :=
    LongFacts.evalMullhs (hf := hf) (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (Wrd.repr 64 multiplier) harg
  have hmulEq : mulValue = .Vlong (Wrd.mulhs x (Wrd.repr 64 multiplier)) := by
    cases hmulLd
    rfl
  subst mulValue
  obtain ⟨addValue, hadd, haddLd⟩ :=
    LongFacts.evalAddl (hf := hf) (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) hmul harg rfl
  have haddEq : addValue =
      .Vlong (Wrd.add (Wrd.mulhs x (Wrd.repr 64 multiplier)) x) := by
    cases haddLd
    rfl
  subst addValue
  obtain ⟨signValue, hsign, hsignLd⟩ :=
    LongFacts.evalShrluimm (hf := hf)
      (S := S) (ge := ge) (sp := sp) (env := env) (m := m)
      (Wrd.repr 32 (Wrd.zwordsize 64 - 1)) harg
  have hsignEq : signValue = .Vlong (Wrd.shru x (Wrd.repr 64 63)) := by
    have hlt : Wrd.ltu (Wrd.repr 32 (Wrd.zwordsize 64 - 1))
        (Wrd.repr 32 64) = true := by decide
    have hs := Cminor.evalBinop_shrlu_of_ltu (m := m) (x := x)
      (y := Wrd.repr 32 (Wrd.zwordsize 64 - 1)) hlt
    change some (Values.Val.shrlu (.Vlong x)
      (.Vint (Wrd.repr 32 (Wrd.zwordsize 64 - 1)))) =
      some (.Vlong (Wrd.shru x (Wrd.repr 64 63))) at hs
    rw [Option.some.inj hs] at hsignLd
    cases hsignLd
    rfl
  subst signValue
  let shiftedArg : expr :=
    if multiplier < Wrd.half_modulus 64 then
      SelectLong.mullhs (hf := hf) (.Eletvar 0) (Wrd.repr 64 multiplier)
    else
      SelectLong.addl (SelectLong.mullhs (hf := hf) (.Eletvar 0) (Wrd.repr 64 multiplier)) (.Eletvar 0)
  let shiftedValue : Values.val :=
    if multiplier < Wrd.half_modulus 64 then
      .Vlong (Wrd.mulhs x (Wrd.repr 64 multiplier))
    else
      .Vlong (Wrd.add (Wrd.mulhs x (Wrd.repr 64 multiplier)) x)
  have hshifted : eval_expr S ge sp env m le shiftedArg shiftedValue := by
    simp only [shiftedArg, shiftedValue]
    split <;> assumption
  obtain ⟨quotValue, hquot, hquotLd⟩ :=
    LongFacts.evalShrlimm (hf := hf)
      (S := S) (ge := ge) (sp := sp) (env := env) (m := m)
      (Wrd.repr 32 p) hshifted
  obtain ⟨result, hresult, hresultLd⟩ :=
    LongFacts.evalAddl (hf := hf) (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) hquot hsign rfl
  have hpUnsigned : Wrd.unsigned (Wrd.repr 32 p) = p := by
    exact unsignedReprLocal_ls hp0 (by
      have h64 : (64 : Int) < Coqlib.two_power_nat 32 := by decide
      omega)
  have hpRange : Wrd.ltu (Wrd.repr 32 p) (Wrd.repr 32 64) = true := by
    unfold Wrd.ltu
    have h64 : Wrd.unsigned (Wrd.repr 32 64) = 64 := by decide
    rw [hpUnsigned, h64]
    exact decide_eq_true hpmax
  have hshiftLow : Values.Val.shrl
      (.Vlong (Wrd.mulhs x (Wrd.repr 64 multiplier))) (.Vint (Wrd.repr 32 p)) =
      .Vlong (Wrd.shr (Wrd.mulhs x (Wrd.repr 64 multiplier)) (Wrd.repr 64 p)) := by
    have hs := Cminor.evalBinop_shrl_of_ltu (m := m)
      (x := Wrd.mulhs x (Wrd.repr 64 multiplier)) (y := Wrd.repr 32 p) hpRange
    change some (Values.Val.shrl (.Vlong (Wrd.mulhs x (Wrd.repr 64 multiplier)))
      (.Vint (Wrd.repr 32 p))) = _ at hs
    simpa [hpUnsigned] using Option.some.inj hs
  have hshiftHigh : Values.Val.shrl
      (.Vlong (Wrd.add (Wrd.mulhs x (Wrd.repr 64 multiplier)) x))
      (.Vint (Wrd.repr 32 p)) =
      .Vlong (Wrd.shr (Wrd.add (Wrd.mulhs x (Wrd.repr 64 multiplier)) x)
        (Wrd.repr 64 p)) := by
    have hs := Cminor.evalBinop_shrl_of_ltu (m := m)
      (x := Wrd.add (Wrd.mulhs x (Wrd.repr 64 multiplier)) x)
      (y := Wrd.repr 32 p) hpRange
    change some (Values.Val.shrl
      (.Vlong (Wrd.add (Wrd.mulhs x (Wrd.repr 64 multiplier)) x))
      (.Vint (Wrd.repr 32 p))) = _ at hs
    simpa [hpUnsigned] using Option.some.inj hs
  have haddSem (q : I64) : Values.Val.addl (.Vlong q)
      (.Vlong (Wrd.shru x (Wrd.repr 64 63))) =
      .Vlong (Wrd.add q (Wrd.shru x (Wrd.repr 64 63))) := rfl
  by_cases hlow : multiplier < Wrd.half_modulus 64
  · have hq : quotValue =
        .Vlong (Wrd.shr (Wrd.mulhs x (Wrd.repr 64 multiplier)) (Wrd.repr 64 p)) := by
      have : shiftedValue = .Vlong (Wrd.mulhs x (Wrd.repr 64 multiplier)) := by
        simp [shiftedValue, hlow]
      rw [this, hshiftLow] at hquotLd
      cases hquotLd
      rfl
    subst quotValue
    have hr : result = .Vlong (Wrd.divs x y) := by
      rw [haddSem] at hresultLd
      have hmath := divlsMulShiftLow (x := x) hparams hlow
      rw [← hmath] at hresultLd
      cases hresultLd
      rfl
    subst result
    simpa [divls_mull, shiftedArg, hlow] using hresult
  · have hhigh : Wrd.half_modulus 64 ≤ multiplier := by omega
    have hq : quotValue = .Vlong
        (Wrd.shr (Wrd.add (Wrd.mulhs x (Wrd.repr 64 multiplier)) x)
          (Wrd.repr 64 p)) := by
      have : shiftedValue =
          .Vlong (Wrd.add (Wrd.mulhs x (Wrd.repr 64 multiplier)) x) := by
        simp [shiftedValue, hlow]
      rw [this, hshiftHigh] at hquotLd
      cases hquotLd
      rfl
    subst quotValue
    have hr : result = .Vlong (Wrd.divs x y) := by
      rw [haddSem] at hresultLd
      have hmath := divlsMulShiftHigh (x := x) hparams hhigh
      rw [← hmath] at hresultLd
      cases hresultLd
      rfl
    subst result
    simpa [divls_mull, shiftedArg, hlow] using hresult

private theorem evalModlFromDivl_ls {le : letenv} {quot : expr} {x q : I64} (n : I64)
    (hquot : eval_expr S ge sp env m le quot (.Vlong q))
    (hlookup : le[0]? = some (.Vlong x)) :
    eval_expr S ge sp env m le (modl_from_divl (hf := hf) quot n)
      (.Vlong (Wrd.sub x (Wrd.mul q n))) := by
  obtain ⟨mulValue, hmul, hmulLd⟩ :=
    LongFacts.evalMullimm (hf := hf)
      (S := S) (ge := ge) (sp := sp) (env := env) (m := m) n hquot
  have hmulEq : mulValue = .Vlong (Wrd.mul q n) := by
    cases hmulLd
    rfl
  subst mulValue
  have hx : eval_expr S ge sp env m le (.Eletvar 0) (.Vlong x) :=
    .eval_Eletvar le 0 (.Vlong x) hlookup
  obtain ⟨result, hresult, hresultLd⟩ :=
    LongFacts.evalSubl (hf := hf)
      (S := S) (ge := ge) (sp := sp) (env := env) (m := m) hx hmul rfl
  have hr : result = .Vlong (Wrd.sub x (Wrd.mul q n)) := by
    cases hresultLd
    rfl
  subst result
  exact hresult

private theorem modsEqSubDivs_ls (x y : I64) :
    Wrd.mods x y = Wrd.sub x (Wrd.mul (Wrd.divs x y) y) := by
  have hrem : zrem (Wrd.signed x) (Wrd.signed y) =
      Wrd.signed x - zquot (Wrd.signed x) (Wrd.signed y) * Wrd.signed y := by
    have h := Int.tdiv_mul_add_tmod (Wrd.signed x) (Wrd.signed y)
    simp only [zquot, zrem]
    omega
  rw [Wrd.mods, hrem, Wrd.sub, Wrd.mul, Wrd.divs]
  change BitVec.ofInt 64
      (Wrd.signed x - zquot (Wrd.signed x) (Wrd.signed y) * Wrd.signed y) =
    x - BitVec.ofInt 64 (zquot (Wrd.signed x) (Wrd.signed y)) * y
  simp only [Int.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
    BitVec.ofInt_mul, BitVec.ofInt_toInt, Wrd.signed]

private theorem evalDivls :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (divls (hf := hf)) .Odivl := by
  intro le a x b y z ha hb hsem
  fun_cases divls a b
  case case1 n₂ n₁ haConst hbConst =>
    have hx := LongFacts.isLongconstSound (hf := hf) haConst ha
    have hy := LongFacts.isLongconstSound (hf := hf) hbConst hb
    subst x
    subst y
    have hz : z = .Vlong (Wrd.divs n₁ n₂) := by
      change Values.Val.divls (.Vlong n₁) (.Vlong n₂) = some z at hsem
      unfold Values.Val.divls at hsem
      split at hsem <;> simp_all
    subst z
    exact ⟨_, LongFacts.evalLongconst (hf := hf) le _, .lessdef_refl _⟩
  case case2 n hbConst l hpow hlt _ =>
    have hy := LongFacts.isLongconstSound (hf := hf) hbConst hb
    subst y
    cases x with
    | Vlong xv =>
      have hz : z = .Vlong (Wrd.divs xv n) := by
        change Values.Val.divls (.Vlong xv) (.Vlong n) = some z at hsem
        unfold Values.Val.divls at hsem
        split at hsem <;> simp_all
      subst z
      change (Wrd.is_power2 n).map (fun k => Wrd.repr 32 (Wrd.unsigned k)) = some l at hpow
      cases hp : Wrd.is_power2 n with
      | none => simp [hp] at hpow
      | some logn =>
        simp only [hp, Option.map_some, Option.some.injEq] at hpow
        subst l
        have hamount :
            Wrd.repr 64 (Wrd.unsigned (Wrd.repr 32 (Wrd.unsigned logn))) = logn := by
          apply BitVec.eq_of_toNat_eq
          have hrange := Wrd.isPower2Range hp
          simp only [Wrd.repr, BitVec.toNat_ofInt, Wrd.unsigned]
          rw [Int.emod_eq_of_lt (by omega) (by omega)]
          rw [Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        have hdiv := Wrd.divsPow2 (x := xv) hp
        have htarget : Values.Val.shrxl (.Vlong xv)
            (.Vint (Wrd.repr 32 (Wrd.unsigned logn))) =
            some (.Vlong (Wrd.divs xv n)) := by
          simp only [Values.Val.shrxl, hlt, ↓reduceIte, int64_shrx'_eq]
          rw [hamount, hdiv]
        exact LongFacts.evalShrxlimm (hf := hf) _ ha htarget
    | _ => simp [Cminor.eval_binop, Values.Val.divls] at hsem
  case case6 n hbConst _ _ p multiplier hparams _ =>
    have hy := LongFacts.isLongconstSound (hf := hf) hbConst hb
    subst y
    cases x with
    | Vlong xv =>
      have hz : z = .Vlong (Wrd.divs xv n) := by
        change Values.Val.divls (.Vlong xv) (.Vlong n) = some z at hsem
        unfold Values.Val.divls at hsem
        split at hsem <;> simp_all
      subst z
      refine ⟨_, .eval_Elet le a _ (.Vlong xv) _ ha ?_, .lessdef_refl _⟩
      exact evalDivlsMull hparams rfl
    | _ => simp [Cminor.eval_binop, Values.Val.divls] at hsem
  all_goals exact evalDivlsBase ha hb hsem

private theorem evalModlsBase {le : letenv} {a b : expr} {x y z : Values.val}
    (ha : eval_expr S ge sp env m le a x)
    (hb : eval_expr S ge sp env m le b y)
    (hmod : Cminor.eval_binop .Omodl x y m = some z) :
    ∃ target, eval_expr S ge sp env m le (SelectLong.modls_base (hf := hf) a b) target ∧
      Values.Val.lessdef z target :=
  LongFacts.evalModlsBase (hf := hf) ha hb hmod

private theorem evalModls :
    BinaryConstructorSound (S := S) (ge := ge) (sp := sp)
      (env := env) (m := m) (modls (hf := hf)) .Omodl := by
  intro le a x b y z ha hb hsem
  fun_cases modls a b
  case case1 n₂ n₁ haConst hbConst =>
    have hx := LongFacts.isLongconstSound (hf := hf) haConst ha
    have hy := LongFacts.isLongconstSound (hf := hf) hbConst hb
    subst x
    subst y
    have hz : z = .Vlong (Wrd.mods n₁ n₂) := by
      change Values.Val.modls (.Vlong n₁) (.Vlong n₂) = some z at hsem
      unfold Values.Val.modls at hsem
      split at hsem <;> simp_all
    subst z
    exact ⟨_, LongFacts.evalLongconst (hf := hf) le _, .lessdef_refl _⟩
  case case2 n hbConst l hpow hlt _ =>
    have hy := LongFacts.isLongconstSound (hf := hf) hbConst hb
    subst y
    cases x with
    | Vlong xv =>
      have hz : z = .Vlong (Wrd.mods xv n) := by
        change Values.Val.modls (.Vlong xv) (.Vlong n) = some z at hsem
        unfold Values.Val.modls at hsem
        split at hsem <;> simp_all
      subst z
      change (Wrd.is_power2 n).map (fun k => Wrd.repr 32 (Wrd.unsigned k)) = some l at hpow
      cases hp : Wrd.is_power2 n with
      | none => simp [hp] at hpow
      | some logn =>
        simp only [hp, Option.map_some, Option.some.injEq] at hpow
        subst l
        have hamount :
            Wrd.repr 64 (Wrd.unsigned (Wrd.repr 32 (Wrd.unsigned logn))) = logn := by
          apply BitVec.eq_of_toNat_eq
          have hrange := Wrd.isPower2Range hp
          simp only [Wrd.repr, BitVec.toNat_ofInt, Wrd.unsigned]
          rw [Int.emod_eq_of_lt (by omega) (by omega)]
          rw [Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        have hdiv := Wrd.divsPow2 (x := xv) hp
        have htarget : Values.Val.shrxl (.Vlong xv)
            (.Vint (Wrd.repr 32 (Wrd.unsigned logn))) =
            some (.Vlong (Wrd.divs xv n)) := by
          simp only [Values.Val.shrxl, hlt, ↓reduceIte, int64_shrx'_eq]
          rw [hamount, hdiv]
        let le' : letenv := .Vlong xv :: le
        have harg : eval_expr S ge sp env m le' (.Eletvar 0) (.Vlong xv) :=
          .eval_Eletvar le' 0 (.Vlong xv) rfl
        obtain ⟨q, hq, hqLd⟩ :=
          LongFacts.evalShrxlimm (hf := hf)
            (S := S) (ge := ge) (sp := sp) (env := env) (m := m)
            (Wrd.repr 32 (Wrd.unsigned logn)) harg htarget
        have hqEq : q = .Vlong (Wrd.divs xv n) := by cases hqLd; rfl
        subst q
        refine ⟨_, .eval_Elet le a _ (.Vlong xv) _ ha ?_, .lessdef_refl _⟩
        rw [modsEqSubDivs_ls]
        exact evalModlFromDivl_ls n hq rfl
    | _ => simp [Cminor.eval_binop, Values.Val.modls] at hsem
  case case6 n hbConst _ _ p multiplier hparams _ =>
    have hy := LongFacts.isLongconstSound (hf := hf) hbConst hb
    subst y
    cases x with
    | Vlong xv =>
      have hz : z = .Vlong (Wrd.mods xv n) := by
        change Values.Val.modls (.Vlong xv) (.Vlong n) = some z at hsem
        unfold Values.Val.modls at hsem
        split at hsem <;> simp_all
      subst z
      refine ⟨_, .eval_Elet le a _ (.Vlong xv) _ ha ?_, .lessdef_refl _⟩
      rw [modsEqSubDivs_ls]
      exact evalModlFromDivl_ls n (evalDivlsMull hparams rfl) rfl
    | _ => simp [Cminor.eval_binop, Values.Val.modls] at hsem
  all_goals exact evalModlsBase ha hb hsem

end CompCert.SelectDivproof.Old


namespace CompCert.SelectDivproof

/-! Correctness of instruction selection for integer division -/

-- Rocq: From Coq Require Import Zquot.

-- Rocq: Require Import Coqlib Zbits.
-- Rocq: Require Import AST Integers Floats Values Memory Globalenvs Events.
-- Rocq: Require Import Cminor Op CminorSel.
-- Rocq: Require Import SelectOp SelectOpproof SplitLong SplitLongproof SelectLong SelectLongproof SelectDiv.
-- Lean: Cminor is not opened (as in CminorSel); SplitLong only for `helper_functions` (SelectLong
-- and SelectDiv redefine its other names, which Rocq shadows).
open CompCert.Coqlib CompCert.Zbits CompCert.AST CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Globalenvs CompCert.Events CompCert.Op CompCert.CminorSel CompCert.SelectOp
  CompCert.SelectOpproof CompCert.SplitLongproof CompCert.SelectLong CompCert.SelectLongproof
  CompCert.SelectDiv
open CompCert.SplitLong (helper_functions)
-- Lean: the previous port's proofs (namespace `Old` above), from which the theorems below are derived.
open CompCert.SelectDivproof.Old

-- Rocq: Local Open Scope cminorsel_scope.

/-! # Main approximation theorems -/

section Z_DIV_MUL

variable (N : Int)      -- number of relevant bits

variable (N_pos : N >= 0)

variable (d : Int)      -- divisor

variable (d_pos : d > 0)

-- Lean: `two_p` of a nonnegative integer as `Coqlib.two_power_nat` (the old port's lemmas use the latter).
private theorem two_p_toNat (x : Int) (h : 0 ≤ x) : two_p x = Coqlib.two_power_nat x.toNat := by
  rw [two_power_nat_two_p, Int.toNat_of_nonneg h]

include N_pos d_pos in

/-- This is theorem 4.2 from Granlund and Montgomery, PLDI 1994. -/

theorem Zdiv_mul_pos :
    ∀ m l,
    l >= 0 →
    two_p (N+l) <= m * d ∧ m * d <= two_p (N+l) + two_p l →
    ∀ n,
    0 <= n ∧ n < two_p N →
    zdiv n d = zdiv (m * n) (two_p (N + l)) := by
  intro m l hl ⟨h1, h2⟩ n ⟨hn0, hn1⟩
  have hNl : two_p (N + l) = Coqlib.two_power_nat (N.toNat + l.toNat) := by
    rw [two_p_toNat _ (by omega)]; congr 1; omega
  rw [hNl] at h1 h2 ⊢
  rw [two_p_toNat _ (by omega)] at h2 hn1
  exact divMulPos N.toNat l.toNat (by omega) h1 h2 hn0 hn1

theorem Zdiv_unique_2 :
    ∀ x y q, y > 0 → 0 < y * q - x ∧ y * q - x <= y → zdiv x y = q - 1 := by
  intro x y q hy ⟨h1, h2⟩
  unfold zdiv
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  apply edivEqOfBounds hy
  · rw [Int.sub_mul, Int.one_mul, Int.mul_comm]; omega
  · rw [Int.sub_add_cancel, Int.mul_comm]; omega

include N_pos d_pos in

theorem Zdiv_mul_opp :
    ∀ m l,
    l >= 0 →
    two_p (N+l) < m * d ∧ m * d <= two_p (N+l) + two_p l →
    ∀ n,
    0 < n ∧ n <= two_p N →
    zdiv n d = - zdiv (m * (-n)) (two_p (N + l)) - 1 := by
  intro multiplier l hl ⟨hlower, hupper⟩ t ⟨ht0, htmax⟩
  have hd : 0 < d := by omega
  let big := two_p (N + l)
  let small := two_p l
  let modulus := two_p N
  let q := t / d
  let r := t % d
  let k := multiplier * d - big
  let delta := multiplier * t - big * q
  have hbig : 0 < big := by
    simp only [big]; rw [two_p_toNat _ (by omega)]; exact two_power_nat_pos _
  have hsmall : 0 < small := by
    simp only [small]; rw [two_p_toNat _ (by omega)]; exact two_power_nat_pos _
  have hmodulus : 0 < modulus := by
    simp only [modulus]; rw [two_p_toNat _ (by omega)]; exact two_power_nat_pos _
  have hpow : big = small * modulus := by
    simp only [big, small, modulus]
    rw [two_p_toNat _ (by omega), two_p_toNat _ (by omega), two_p_toNat _ (by omega)]
    simp only [Coqlib.two_power_nat, ← Int.pow_add]
    congr 1; omega
  have hr0 : 0 ≤ r := Int.emod_nonneg t (Int.ne_of_gt hd)
  have hrlt : r < d := by
    have h := Int.emod_lt t (Int.ne_of_gt hd)
    simpa [r, Int.natAbs_of_nonneg (by omega : 0 ≤ d)] using h
  have htDecomp : q * d + r = t := by
    simpa [q, r] using Int.ediv_mul_add_emod t d
  have hk0 : 0 < k := by simp only [k, big]; omega
  have hkle : k ≤ small := by simp only [k, big, small]; omega
  have hkt0 : 0 < k * t := Int.mul_pos hk0 ht0
  have hkt1 : k * t ≤ small * t :=
    Int.mul_le_mul_of_nonneg_right hkle (by omega)
  have hkt2 : small * t ≤ small * modulus :=
    Int.mul_le_mul_of_nonneg_left htmax (by omega)
  have hkt : k * t ≤ big := by rw [hpow]; omega
  have hpr0 : 0 ≤ big * r := Int.mul_nonneg (by omega) hr0
  have hpr : big * r ≤ big * d - big := by
    have hrle : r ≤ d - 1 := by omega
    have := Int.mul_le_mul_of_nonneg_left hrle (by omega : 0 ≤ big)
    rw [Int.mul_sub] at this
    omega
  have hdelta : delta * d = k * t + big * r := by
    have hmd : multiplier * d = k + big := by
      simp only [k]
      omega
    have hqd : q * d = t - r := by omega
    calc
      delta * d = (multiplier * d) * t - big * (q * d) := by
        simp only [delta, Int.sub_mul]
        ac_rfl
      _ = (k + big) * t - big * (t - r) := by rw [hmd, hqd]
      _ = k * t + big * r := by
        simp only [Int.add_mul, Int.mul_sub]
        omega
  have hdelta0 : 0 < delta := by
    apply Classical.byContradiction
    intro hn
    have hnonpos : delta * d ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    omega
  have hrhsle : k * t + big * r ≤ big * d := by omega
  have hdeltale : delta ≤ big := by
    apply Classical.byContradiction
    intro hn
    have hmul := Int.mul_le_mul_of_nonneg_right (by omega : big + 1 ≤ delta)
      (by omega : 0 ≤ d)
    rw [Int.add_mul] at hmul
    omega
  have hnprod : multiplier * (-t) = -(multiplier * t) := by
    simp only [Int.mul_neg]
  have hmtle : multiplier * t ≤ big * q + big := by
    simp only [delta] at hdeltale
    omega
  have hmtgt : big * q < multiplier * t := by
    simp only [delta] at hdelta0
    omega
  have hnegdiv : zdiv (multiplier * (-t)) big = -q - 1 := by
    unfold zdiv
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    apply edivEqOfBounds hbig
    · rw [hnprod]
      calc
        (-q - 1) * big = -(big * q + big) := by
          rw [Int.mul_comm big q]
          simp only [Int.sub_mul, Int.neg_mul, Int.one_mul]
          omega
        _ ≤ -(multiplier * t) := Int.neg_le_neg hmtle
    · rw [hnprod]
      calc
        -(multiplier * t) < -(big * q) := Int.neg_lt_neg hmtgt
        _ = (-q - 1 + 1) * big := by
          simp only [Int.sub_add_cancel, Int.neg_mul]
          rw [Int.mul_comm]
  have hdiv : zdiv t d = q := by
    unfold zdiv
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  show zdiv t d = - zdiv (multiplier * (-t)) big - 1
  rw [hnegdiv, hdiv]
  omega

include N_pos d_pos in

/-- This is theorem 5.1 from Granlund and Montgomery, PLDI 1994. -/

theorem Zquot_mul :
    ∀ m l,
    l >= 0 →
    two_p (N+l) < m * d ∧ m * d <= two_p (N+l) + two_p l →
    ∀ n,
    - two_p N <= n ∧ n < two_p N →
    zquot n d = zdiv (m * n) (two_p (N + l)) + (if n < 0 then 1 else 0) := by
  intro m l hl ⟨h1, h2⟩ n ⟨hn0, hn1⟩
  have hNl : two_p (N + l) = Coqlib.two_power_nat (N.toNat + l.toNat) := by
    rw [two_p_toNat _ (by omega)]; congr 1; omega
  rw [hNl] at h1 h2 ⊢
  rw [two_p_toNat _ (by omega)] at h2 hn0 hn1
  exact quotMulSigned N.toNat l.toNat (by omega) h1 h2 hn0 hn1

end Z_DIV_MUL

/-! # Correctness of the division parameters -/

-- Lean: the old port's `pow2Checked` is `two_p`.
private theorem pow2Checked_eq (p : Int) : pow2Checked p = two_p p := by
  unfold pow2Checked two_p; split <;> simp_all [Coqlib.two_power_nat]

theorem divs_mul_params_sound :
    ∀ d m p,
    divs_mul_params d = some (p, m) →
    (0 <= m ∧ m < Int.modulus) ∧ (0 <= p ∧ p < 32) ∧
    ∀ n,
    Int.min_signed <= n ∧ n <= Int.max_signed →
    zquot n d = zdiv (m * n) (two_p (32 + p)) + (if n < 0 then 1 else 0) := by
  intro d m p h
  rcases divsMulParamsChecked h with ⟨hd, hlower, hupper, hm0, hmmax, hp0, hpmax⟩
  refine ⟨⟨hm0, hmmax⟩, ⟨hp0, hpmax⟩, ?_⟩
  intro n ⟨hn0, hn1⟩
  simp only [pow2Checked_eq] at hlower hupper
  have h31 : (32 : Int) + p = 31 + (p + 1) := by omega
  rw [h31] at hlower hupper ⊢
  exact Zquot_mul 31 (by omega) d hd m (p + 1) (by omega) ⟨hlower, hupper⟩ n
    ⟨by simpa [Int.min_signed, Wrd.min_signed, Wrd.half_modulus, Wrd.modulus, two_p, Coqlib.two_power_nat,
          zdiv] using hn0,
     by have : Int.max_signed = two_p 31 - 1 := by decide
        omega⟩

theorem divu_mul_params_sound :
    ∀ d m p,
    divu_mul_params d = some (p, m) →
    (0 <= m ∧ m < Int.modulus) ∧ (0 <= p ∧ p < 32) ∧
    ∀ n,
    0 <= n ∧ n < Int.modulus →
    zdiv n d = zdiv (m * n) (two_p (32 + p)) := by
  intro d m p h
  rcases divuMulParamsChecked h with ⟨hd, hlower, hupper, hm0, hmmax, hp0, hpmax⟩
  refine ⟨⟨hm0, hmmax⟩, ⟨hp0, hpmax⟩, ?_⟩
  intro n ⟨hn0, hn1⟩
  simp only [pow2Checked_eq] at hlower hupper
  exact Zdiv_mul_pos 32 (by omega) d hd m p (by omega) ⟨hlower, hupper⟩ n
    ⟨hn0, by have : Int.modulus = two_p 32 := by decide
             omega⟩

theorem divs_mul_shift_gen :
    ∀ x y m p,
    divs_mul_params (Int.signed y) = some (p, m) →
    (0 <= m ∧ m < Int.modulus) ∧ (0 <= p ∧ p < 32) ∧
    Int.divs x y = Int.add (Int.shr (Int.repr (zdiv (Int.signed x * m) Int.modulus)) (Int.repr p))
                           (Int.shru x (Int.repr 31)) := by
  intro x y m p h
  rcases divsMulParamsChecked h with ⟨_, _, _, hm0, hmmax, hp0, hpmax⟩
  exact ⟨⟨hm0, hmmax⟩, ⟨hp0, hpmax⟩, divsMulShift h⟩

theorem divs_mul_shift_1 :
    ∀ x y m p,
    divs_mul_params (Int.signed y) = some (p, m) →
    m < Int.half_modulus →
    (0 <= p ∧ p < 32) ∧
    Int.divs x y = Int.add (Int.shr (Int.mulhs x (Int.repr m)) (Int.repr p))
                           (Int.shru x (Int.repr 31)) := by
  intro x y m p h hm
  rcases divsMulParamsChecked h with ⟨_, _, _, _, _, hp0, hpmax⟩
  exact ⟨⟨hp0, hpmax⟩, divsMulShiftLow h hm⟩

theorem divs_mul_shift_2 :
    ∀ x y m p,
    divs_mul_params (Int.signed y) = some (p, m) →
    m >= Int.half_modulus →
    (0 <= p ∧ p < 32) ∧
    Int.divs x y = Int.add (Int.shr (Int.add (Int.mulhs x (Int.repr m)) x) (Int.repr p))
                           (Int.shru x (Int.repr 31)) := by
  intro x y m p h hm
  rcases divsMulParamsChecked h with ⟨_, _, _, _, _, hp0, hpmax⟩
  exact ⟨⟨hp0, hpmax⟩, divsMulShiftHigh h hm⟩

theorem divu_mul_shift :
    ∀ x y m p,
    divu_mul_params (Int.unsigned y) = some (p, m) →
    (0 <= p ∧ p < 32) ∧
    Int.divu x y = Int.shru (Int.mulhu x (Int.repr m)) (Int.repr p) := by
  intro x y m p h
  rcases divuMulParamsChecked h with ⟨_, _, _, _, _, hp0, hpmax⟩
  exact ⟨⟨hp0, hpmax⟩, divuMulShift h⟩

/-- Same, for 64-bit integers -/

theorem divls_mul_params_sound :
    ∀ d m p,
    divls_mul_params d = some (p, m) →
    (0 <= m ∧ m < Int64.modulus) ∧ (0 <= p ∧ p < 64) ∧
    ∀ n,
    Int64.min_signed <= n ∧ n <= Int64.max_signed →
    zquot n d = zdiv (m * n) (two_p (64 + p)) + (if n < 0 then 1 else 0) := by
  intro d m p h
  rcases divlsMulParamsChecked h with ⟨hd, hlower, hupper, hm0, hmmax, hp0, hpmax⟩
  refine ⟨⟨hm0, hmmax⟩, ⟨hp0, hpmax⟩, ?_⟩
  intro n ⟨hn0, hn1⟩
  simp only [pow2Checked_eq] at hlower hupper
  have h63 : (64 : Int) + p = 63 + (p + 1) := by omega
  rw [h63] at hlower hupper ⊢
  have hmin : Int64.min_signed = - two_p 63 := by decide
  have hmax : Int64.max_signed = two_p 63 - 1 := by decide
  exact Zquot_mul 63 (by omega) d hd m (p + 1) (by omega) ⟨hlower, hupper⟩ n
    ⟨by omega, by omega⟩

theorem divlu_mul_params_sound :
    ∀ d m p,
    divlu_mul_params d = some (p, m) →
    (0 <= m ∧ m < Int64.modulus) ∧ (0 <= p ∧ p < 64) ∧
    ∀ n,
    0 <= n ∧ n < Int64.modulus →
    zdiv n d = zdiv (m * n) (two_p (64 + p)) := by
  intro d m p h
  rcases divluMulParamsChecked h with ⟨hd, hlower, hupper, hm0, hmmax, hp0, hpmax⟩
  refine ⟨⟨hm0, hmmax⟩, ⟨hp0, hpmax⟩, ?_⟩
  intro n ⟨hn0, hn1⟩
  simp only [pow2Checked_eq] at hlower hupper
  have hmod : Int64.modulus = two_p 64 := by decide
  exact Zdiv_mul_pos 64 (by omega) d hd m p (by omega) ⟨hlower, hupper⟩ n ⟨hn0, by omega⟩

theorem int64_shr'_div_two_p :
    ∀ x y, Int64.shr' x y = Int64.repr (zdiv (Int64.signed x) (two_p (Int.unsigned y))) := by
  intro x y
  rw [Int64.shr'_rocq_body, Zbits.Zshiftr_div_two_p _ _ (Int.unsigned_range y).1]

-- Lean: a 64-bit shift by `Int.repr p` is the old port's shift by `Int64.repr p` (`0 ≤ p < 64`).
private theorem shr'_repr (a : Int64.int) (p : Int) (h0 : 0 ≤ p) (h1 : p < 64) :
    Int64.shr' a (Int.repr p) = Int64.shr a (Int64.repr p) := by
  have e1 : (Int.repr p).toNat = p.toNat := by
    simp only [Int.repr, Wrd.repr, BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt h0 (by omega)]
  have e2 : (Int64.repr p).toNat = p.toNat := by
    simp only [Int64.repr, Wrd.repr, BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt h0 (by omega)]
  unfold Int64.shr' Int64.shr Wrd.shr
  simp only [e1, e2]

private theorem shru'_repr (a : Int64.int) (p : Int) (h0 : 0 ≤ p) (h1 : p < 64) :
    Int64.shru' a (Int.repr p) = Int64.shru a (Int64.repr p) := by
  have e1 : (Int.repr p).toNat = p.toNat := by
    simp only [Int.repr, Wrd.repr, BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt h0 (by omega)]
  have e2 : (Int64.repr p).toNat = p.toNat := by
    simp only [Int64.repr, Wrd.repr, BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt h0 (by omega)]
  unfold Int64.shru' Int64.shru Wrd.shru
  simp only [e1, e2]

theorem divls_mul_shift_gen :
    ∀ x y m p,
    divls_mul_params (Int64.signed y) = some (p, m) →
    (0 <= m ∧ m < Int64.modulus) ∧ (0 <= p ∧ p < 64) ∧
    Int64.divs x y = Int64.add (Int64.shr' (Int64.repr (zdiv (Int64.signed x * m) Int64.modulus)) (Int.repr p))
                               (Int64.shru x (Int64.repr 63)) := by
  intro x y m p h
  rcases divlsMulParamsChecked h with ⟨_, _, _, hm0, hmmax, hp0, hpmax⟩
  refine ⟨⟨hm0, hmmax⟩, ⟨hp0, hpmax⟩, ?_⟩
  rw [shr'_repr _ _ hp0 hpmax]
  exact divlsMulShift h

theorem divls_mul_shift_1 :
    ∀ x y m p,
    divls_mul_params (Int64.signed y) = some (p, m) →
    m < Int64.half_modulus →
    (0 <= p ∧ p < 64) ∧
    Int64.divs x y = Int64.add (Int64.shr' (Int64.mulhs x (Int64.repr m)) (Int.repr p))
                               (Int64.shru' x (Int.repr 63)) := by
  intro x y m p h hm
  rcases divlsMulParamsChecked h with ⟨_, _, _, _, _, hp0, hpmax⟩
  refine ⟨⟨hp0, hpmax⟩, ?_⟩
  rw [shr'_repr _ _ hp0 hpmax, shru'_repr _ _ (by omega) (by omega)]
  exact divlsMulShiftLow h hm

theorem divls_mul_shift_2 :
    ∀ x y m p,
    divls_mul_params (Int64.signed y) = some (p, m) →
    m >= Int64.half_modulus →
    (0 <= p ∧ p < 64) ∧
    Int64.divs x y = Int64.add (Int64.shr' (Int64.add (Int64.mulhs x (Int64.repr m)) x) (Int.repr p))
                               (Int64.shru' x (Int.repr 63)) := by
  intro x y m p h hm
  rcases divlsMulParamsChecked h with ⟨_, _, _, _, _, hp0, hpmax⟩
  refine ⟨⟨hp0, hpmax⟩, ?_⟩
  rw [shr'_repr _ _ hp0 hpmax, shru'_repr _ _ (by omega) (by omega)]
  exact divlsMulShiftHigh h hm

theorem int64_shru'_div_two_p :
    ∀ x y, Int64.shru' x y = Int64.repr (zdiv (Int64.unsigned x) (two_p (Int.unsigned y))) := by
  intro x y
  rw [Int64.shru'_rocq_body, Zbits.Zshiftr_div_two_p _ _ (Int.unsigned_range y).1]

theorem divlu_mul_shift :
    ∀ x y m p,
    divlu_mul_params (Int64.unsigned y) = some (p, m) →
    (0 <= p ∧ p < 64) ∧
    Int64.divu x y = Int64.shru' (Int64.mulhu x (Int64.repr m)) (Int.repr p) := by
  intro x y m p h
  rcases divluMulParamsChecked h with ⟨_, _, _, _, _, hp0, hpmax⟩
  refine ⟨⟨hp0, hpmax⟩, ?_⟩
  rw [shru'_repr _ _ hp0 hpmax]
  exact divluMulShift h

/-! # Correctness of the smart constructors for division and modulus -/

section CMCONSTRS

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

theorem is_intconst_sound :
    ∀ v a n le,
    is_intconst a = some n → eval_expr S ge sp e m le a v → v = Vint n := fun _ _ _ _ hc he =>
  isIntconstSound hc he

theorem eval_divu_mul :
    ∀ le x y p M,
    divu_mul_params (Int.unsigned y) = some (p, M) →
    le[0]? = some (Vint x) →
    eval_expr S ge sp e m le (divu_mul p M) (Vint (Int.divu x y)) := fun _ _ _ _ _ hp hl =>
  evalDivuMul hp hl

theorem eval_divuimm :
    ∀ le e1 x n2 z,
    eval_expr S ge sp e m le e1 x →
    Val.divu x (Vint n2) = some z →
    ∃ v, eval_expr S ge sp e m le (divuimm e1 n2) v ∧ Val.lessdef z v := by
  intro le e1 x n2 z ha hz
  have hz' : Cminor.eval_binop .Odivu x (Vint n2) m = some z := by
    cases x <;> simp only [Val.divu, Cminor.eval_binop] at hz ⊢ <;>
      (try contradiction) <;> revert hz <;> simp [Int.eq, Int.zero]
  exact evalDivuimm ha hz'

theorem eval_divu :
    ∀ le a b x y z,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.divu x y = some z →
    ∃ v, eval_expr S ge sp e m le (divu a b) v ∧ Val.lessdef z v := by
  intro le a b x y z ha hb hz
  have hz' : Cminor.eval_binop .Odivu x y m = some z := by
    cases x <;> cases y <;> simp only [Val.divu, Cminor.eval_binop] at hz ⊢ <;>
      (try contradiction) <;> revert hz <;> simp [Int.eq, Int.zero]
  exact evalDivu ha hb hz'

theorem eval_mod_from_div :
    ∀ le a n x y,
    eval_expr S ge sp e m le a (Vint y) →
    le[0]? = some (Vint x) →
    eval_expr S ge sp e m le (mod_from_div a n) (Vint (Int.sub x (Int.mul y n))) :=
  fun _ _ n _ _ ha hl => evalModFromDiv n ha hl

theorem eval_moduimm :
    ∀ le e1 x n2 z,
    eval_expr S ge sp e m le e1 x →
    Val.modu x (Vint n2) = some z →
    ∃ v, eval_expr S ge sp e m le (moduimm e1 n2) v ∧ Val.lessdef z v := by
  intro le e1 x n2 z ha hz
  have hz' : Cminor.eval_binop .Omodu x (Vint n2) m = some z := by
    cases x <;> simp only [Val.modu, Cminor.eval_binop] at hz ⊢ <;>
      (try contradiction) <;> revert hz <;> simp [Int.eq, Int.zero]
  exact evalModuimm ha hz'

theorem eval_modu :
    ∀ le a b x y z,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.modu x y = some z →
    ∃ v, eval_expr S ge sp e m le (modu a b) v ∧ Val.lessdef z v := by
  intro le a b x y z ha hb hz
  have hz' : Cminor.eval_binop .Omodu x y m = some z := by
    cases x <;> cases y <;> simp only [Val.modu, Cminor.eval_binop] at hz ⊢ <;>
      (try contradiction) <;> revert hz <;> simp [Int.eq, Int.zero]
  exact evalModu ha hb hz'

theorem eval_divs_mul :
    ∀ le x y p M,
    divs_mul_params (Int.signed y) = some (p, M) →
    le[0]? = some (Vint x) →
    eval_expr S ge sp e m le (divs_mul p M) (Vint (Int.divs x y)) := fun _ _ _ _ _ hp hl =>
  evalDivsMul hp hl

theorem eval_divsimm :
    ∀ le e1 x n2 z,
    eval_expr S ge sp e m le e1 x →
    Val.divs x (Vint n2) = some z →
    ∃ v, eval_expr S ge sp e m le (divsimm e1 n2) v ∧ Val.lessdef z v := by
  intro le e1 x n2 z ha hz
  have hz' : Cminor.eval_binop .Odiv x (Vint n2) m = some z := by
    cases x <;> simp only [Val.divs, Cminor.eval_binop] at hz ⊢ <;>
      (try contradiction) <;> revert hz <;> simp [Int.eq, Int.min_signed, Int.mone, Int.zero]
  exact (evalDivsimm _) ha hz'

theorem eval_divs :
    ∀ le a b x y z,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.divs x y = some z →
    ∃ v, eval_expr S ge sp e m le (divs a b) v ∧ Val.lessdef z v := by
  intro le a b x y z ha hb hz
  have hz' : Cminor.eval_binop .Odiv x y m = some z := by
    cases x <;> cases y <;> simp only [Val.divs, Cminor.eval_binop] at hz ⊢ <;>
      (try contradiction) <;> revert hz <;> simp [Int.eq, Int.min_signed, Int.mone, Int.zero]
  exact evalDivs ha hb hz'

theorem eval_modsimm :
    ∀ le e1 x n2 z,
    eval_expr S ge sp e m le e1 x →
    Val.mods x (Vint n2) = some z →
    ∃ v, eval_expr S ge sp e m le (modsimm e1 n2) v ∧ Val.lessdef z v := by
  intro le e1 x n2 z ha hz
  have hz' : Cminor.eval_binop .Omod x (Vint n2) m = some z := by
    cases x <;> simp only [Val.mods, Cminor.eval_binop] at hz ⊢ <;>
      (try contradiction) <;> revert hz <;> simp [Int.eq, Int.min_signed, Int.mone, Int.zero]
  exact (evalModsimm _) ha hz'

theorem eval_mods :
    ∀ le a b x y z,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.mods x y = some z →
    ∃ v, eval_expr S ge sp e m le (mods a b) v ∧ Val.lessdef z v := by
  intro le a b x y z ha hb hz
  have hz' : Cminor.eval_binop .Omod x y m = some z := by
    cases x <;> cases y <;> simp only [Val.mods, Cminor.eval_binop] at hz ⊢ <;>
      (try contradiction) <;> revert hz <;> simp [Int.eq, Int.min_signed, Int.mone, Int.zero]
  exact evalMods ha hb hz'

theorem eval_modl_from_divl :
    ∀ le a n x y,
    eval_expr S ge sp e m le a (Vlong y) →
    le[0]? = some (Vlong x) →
    eval_expr S ge sp e m le (modl_from_divl (hf := hf) a n) (Vlong (Int64.sub x (Int64.mul y n))) :=
  fun _ _ n _ _ ha hl => evalModlFromDivl n ha hl

theorem eval_divlu_mull :
    ∀ le x y p M,
    divlu_mul_params (Int64.unsigned y) = some (p, M) →
    le[0]? = some (Vlong x) →
    eval_expr S ge sp e m le (divlu_mull (hf := hf) p M) (Vlong (Int64.divu x y)) := fun _ _ _ _ _ hp hl =>
  evalDivluMull hp hl

theorem eval_divlu :
    ∀ le a b x y z,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.divlu x y = some z →
    ∃ v, eval_expr S ge sp e m le (divlu (hf := hf) a b) v ∧ Val.lessdef z v := by
  intro le a b x y z ha hb hz
  have hz' : Cminor.eval_binop .Odivlu x y m = some z := hz
  exact evalDivlu ha hb hz'

theorem eval_modlu :
    ∀ le a b x y z,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.modlu x y = some z →
    ∃ v, eval_expr S ge sp e m le (modlu (hf := hf) a b) v ∧ Val.lessdef z v := by
  intro le a b x y z ha hb hz
  have hz' : Cminor.eval_binop .Omodlu x y m = some z := hz
  exact evalModlu ha hb hz'

theorem eval_divls_mull :
    ∀ le x y p M,
    divls_mul_params (Int64.signed y) = some (p, M) →
    le[0]? = some (Vlong x) →
    eval_expr S ge sp e m le (divls_mull (hf := hf) p M) (Vlong (Int64.divs x y)) := fun _ _ _ _ _ hp hl =>
  evalDivlsMull hp hl

theorem eval_divls :
    ∀ le a b x y z,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.divls x y = some z →
    ∃ v, eval_expr S ge sp e m le (divls (hf := hf) a b) v ∧ Val.lessdef z v := by
  intro le a b x y z ha hb hz
  have hz' : Cminor.eval_binop .Odivl x y m = some z := hz
  exact evalDivls ha hb hz'

theorem eval_modls :
    ∀ le a b x y z,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    Val.modls x y = some z →
    ∃ v, eval_expr S ge sp e m le (modls (hf := hf) a b) v ∧ Val.lessdef z v := by
  intro le a b x y z ha hb hz
  have hz' : Cminor.eval_binop .Omodl x y m = some z := hz
  exact evalModls ha hb hz'

/-! # Floating-point division -/

theorem eval_divf :
    ∀ le a b x y,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    ∃ v, eval_expr S ge sp e m le (divf a b) v ∧ Val.lessdef (Val.divf x y) v := by
  intro le a b x y ha hb
  obtain ⟨v, hv, hl⟩ := evalDivf ha hb (show Cminor.eval_binop _ x y m = some (Val.divf x y) by
    cases x <;> cases y <;> rfl)
  exact ⟨v, hv, hl⟩

theorem eval_divfs :
    ∀ le a b x y,
    eval_expr S ge sp e m le a x →
    eval_expr S ge sp e m le b y →
    ∃ v, eval_expr S ge sp e m le (divfs a b) v ∧ Val.lessdef (Val.divfs x y) v := by
  intro le a b x y ha hb
  obtain ⟨v, hv, hl⟩ := evalDivfs ha hb (show Cminor.eval_binop _ x y m = some (Val.divfs x y) by
    cases x <;> cases y <;> rfl)
  exact ⟨v, hv, hl⟩

end CMCONSTRS

end CompCert.SelectDivproof

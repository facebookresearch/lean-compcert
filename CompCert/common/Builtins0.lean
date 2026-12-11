/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, Collège de France and Inria Paris            -/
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
import CompCert.common.AST
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.common.Values
import CompCert.common.Memdata

-- Lean port of CompCert 3.17 common/Builtins0.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Builtins0

/-! Associating semantics to built-in functions -/

-- Rocq: From Coq Require Import String.

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import AST Integers Floats Values Memdata.
open CompCert.Coqlib CompCert.AST CompCert.Integers CompCert.Floats CompCert.Values CompCert.Memdata

-- Rocq: Local Open Scope asttyp_scope.

/-! This module provides definitions and mechanisms to associate semantics
  with names of built-in functions.

  This module is independent of the target architecture.  Each target
  provides a `Builtins1` module that lists the built-ins semantics
  appropriate for the target. -/

def val_opt_has_rettype (ov : Option val) (t : xtype) : Prop :=
  match ov with | some v => Val.has_rettype v t | none => True

def val_opt_inject (j : meminj) (ov ov' : Option val) : Prop :=
  match ov, ov' with
  | none, _ => True
  | some v, some v' => Val.inject j v v'
  | _, none => False

/-- The semantics of a built-in function is a partial function
  from list of values to values.
  It must agree with the return type stated in the signature,
  and be compatible with value injections. -/
structure builtin_sem (tret : xtype) : Type where
  mkbuiltin ::
  bs_sem : List val → Option val
  bs_well_typed : ∀ vl,
    val_opt_has_rettype (bs_sem vl) tret
  bs_inject : ∀ j vl vl',
    Val.inject_list j vl vl' → val_opt_inject j (bs_sem vl) (bs_sem vl')

-- Lean: Rocq's coercion `bs_sem :>` (a `builtin_sem` applies to a list of values).
instance {tret : xtype} : CoeFun (builtin_sem tret) (fun _ => List val → Option val) :=
  ⟨builtin_sem.bs_sem⟩

/-! Builtin functions can be created from functions over values, such as those
  from the `Values.Val` module.  Proofs of well-typedness and compatibility with
  injections must be provided. The constructor functions have names
- `mkbuiltin_vNt` for a `t`otal function of `N` arguments that are `v`alues, or
- `mkbuiltin_vNp` for a `p`artial function of `N` arguments that are `v`alues. -/

-- Rocq: Local Unset Program Cases.

-- Lean: Rocq's `Program Definition`s; the two `Next Obligation`s are the `by` blocks.
def mkbuiltin_v1t
    (tret : xtype) (f : val → val)
    (WT : ∀ v1, Val.has_rettype (f v1) tret)
    (INJ : ∀ j v1 v1', Val.inject j v1 v1' → Val.inject j (f v1) (f v1')) : builtin_sem tret :=
  builtin_sem.mkbuiltin (fun vl => match vl with | [v1] => some (f v1) | _ => none)
    (by
      intro vl
      rcases vl with _ | ⟨v1, _ | ⟨_, _⟩⟩
      · exact trivial
      · exact WT v1
      · exact trivial)
    (by
      intro j vl vl' H
      cases H with
      | inject_list_nil => exact trivial
      | inject_list_cons h1 H =>
        cases H with
        | inject_list_nil => exact INJ j _ _ h1
        | inject_list_cons => exact trivial)

def mkbuiltin_v2t
    (tret : xtype) (f : val → val → val)
    (WT : ∀ v1 v2, Val.has_rettype (f v1 v2) tret)
    (INJ : ∀ j v1 v1' v2 v2',
           Val.inject j v1 v1' → Val.inject j v2 v2' →
           Val.inject j (f v1 v2) (f v1' v2')) : builtin_sem tret :=
  builtin_sem.mkbuiltin (fun vl => match vl with | [v1, v2] => some (f v1 v2) | _ => none)
    (by
      intro vl
      rcases vl with _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩
      · exact trivial
      · exact trivial
      · exact WT v1 v2
      · exact trivial)
    (by
      intro j vl vl' H
      cases H with
      | inject_list_nil => exact trivial
      | inject_list_cons h1 H =>
        cases H with
        | inject_list_nil => exact trivial
        | inject_list_cons h2 H =>
          cases H with
          | inject_list_nil => exact INJ j _ _ _ _ h1 h2
          | inject_list_cons => exact trivial)

def mkbuiltin_v3t
    (tret : xtype) (f : val → val → val → val)
    (WT : ∀ v1 v2 v3, Val.has_rettype (f v1 v2 v3) tret)
    (INJ : ∀ j v1 v1' v2 v2' v3 v3',
           Val.inject j v1 v1' → Val.inject j v2 v2' → Val.inject j v3 v3' →
           Val.inject j (f v1 v2 v3) (f v1' v2' v3')) : builtin_sem tret :=
  builtin_sem.mkbuiltin
    (fun vl => match vl with | [v1, v2, v3] => some (f v1 v2 v3) | _ => none)
    (by
      intro vl
      rcases vl with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨_, _⟩⟩⟩⟩
      · exact trivial
      · exact trivial
      · exact trivial
      · exact WT v1 v2 v3
      · exact trivial)
    (by
      intro j vl vl' H
      cases H with
      | inject_list_nil => exact trivial
      | inject_list_cons h1 H =>
        cases H with
        | inject_list_nil => exact trivial
        | inject_list_cons h2 H =>
          cases H with
          | inject_list_nil => exact trivial
          | inject_list_cons h3 H =>
            cases H with
            | inject_list_nil => exact INJ j _ _ _ _ _ _ h1 h2 h3
            | inject_list_cons => exact trivial)

def mkbuiltin_v1p
    (tret : xtype) (f : val → Option val)
    (WT : ∀ v1, val_opt_has_rettype (f v1) tret)
    (INJ : ∀ j v1 v1',
        Val.inject j v1 v1' → val_opt_inject j (f v1) (f v1')) : builtin_sem tret :=
  builtin_sem.mkbuiltin (fun vl => match vl with | [v1] => f v1 | _ => none)
    (by
      intro vl
      rcases vl with _ | ⟨v1, _ | ⟨_, _⟩⟩
      · exact trivial
      · exact WT v1
      · exact trivial)
    (by
      intro j vl vl' H
      cases H with
      | inject_list_nil => exact trivial
      | inject_list_cons h1 H =>
        cases H with
        | inject_list_nil => exact INJ j _ _ h1
        | inject_list_cons => exact trivial)

def mkbuiltin_v2p
    (tret : xtype) (f : val → val → Option val)
    (WT : ∀ v1 v2, val_opt_has_rettype (f v1 v2) tret)
    (INJ : ∀ j v1 v1' v2 v2',
        Val.inject j v1 v1' → Val.inject j v2 v2' →
        val_opt_inject j (f v1 v2) (f v1' v2')) : builtin_sem tret :=
  builtin_sem.mkbuiltin (fun vl => match vl with | [v1, v2] => f v1 v2 | _ => none)
    (by
      intro vl
      rcases vl with _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩
      · exact trivial
      · exact trivial
      · exact WT v1 v2
      · exact trivial)
    (by
      intro j vl vl' H
      cases H with
      | inject_list_nil => exact trivial
      | inject_list_cons h1 H =>
        cases H with
        | inject_list_nil => exact trivial
        | inject_list_cons h2 H =>
          cases H with
          | inject_list_nil => exact INJ j _ _ _ _ h1 h2
          | inject_list_cons => exact trivial)

/-! For numerical functions, involving only integers and floating-point numbers
  but no pointer values, we can automate the proofs of well-typedness and
  of compatibility with injections. -/

/-- First we define a mapping from syntactic types (`Tint`, `Tfloat`, etc) to semantic Coq types. -/
@[reducible] def valty (t : typ) : Type :=
  match t with
  | Tint => int
  | Tlong => int64
  | Tfloat => float
  | Tsingle => float32
  | Tany32 | Tany64 => Empty /- no clear semantic meaning -/

@[reducible] def valxty (t : xtype) : Type :=
  match t with
  | Xbool => { n : int // n = Int.zero ∨ n = Int.one }
  | Xint8signed => { n : int // n = Int.sign_ext 8 n }
  | Xint8unsigned => { n : int // n = Int.zero_ext 8 n }
  | Xint16signed => { n : int // n = Int.sign_ext 16 n }
  | Xint16unsigned => { n : int // n = Int.zero_ext 16 n }
  | Xint => int
  | Xlong => int64
  | Xfloat => float
  | Xsingle => float32
  | Xptr => Empty            /- not a number -/
  | Xany32 | Xany64 => Empty /- not a number -/
  | Xvoid => Unit

/-- We can inject from the numerical type `valxty t` to the value type `val`. -/
def inj_num (t : xtype) : valxty t → val :=
  match t with
  | Xbool | Xint8signed | Xint8unsigned | Xint16signed | Xint16unsigned => fun n => Vint n.1
  | Xint => Vint
  | Xlong => Vlong
  | Xfloat => Vfloat
  | Xsingle => Vsingle
  | Xptr | Xany32 | Xany64 | Xvoid => fun _ => Vundef

/-- Conversely, we can project a value to the numerical type `valty t`. -/
def proj_num {A : Type} (t : typ) (k0 : A) (v : val) : (valty t → A) → A :=
  match t with
  | Tint => fun k1 => match v with | Vint n => k1 n | _ => k0
  | Tlong => fun k1 => match v with | Vlong n => k1 n | _ => k0
  | Tfloat => fun k1 => match v with | Vfloat n => k1 n | _ => k0
  | Tsingle => fun k1 => match v with | Vsingle n => k1 n | _ => k0
  | Tany32 | Tany64 => fun _ => k0

theorem inj_num_wt : ∀ t x, Val.has_rettype (inj_num t x) t := by
  intro t x
  cases t <;> first | exact x.2 | exact trivial

theorem inj_num_inject : ∀ j t x, Val.inject j (inj_num t x) (inj_num t x) := by
  intro j t x
  cases t <;> first
    | exact Val.inject_int _ | exact Val.inject_long _ | exact Val.inject_float _
    | exact Val.inject_single _ | exact Val.val_inject_undef _

theorem inj_num_opt_wt : ∀ t x, val_opt_has_rettype (Option.map (inj_num t) x) t := by
  intro t x
  cases x with
  | some x => exact inj_num_wt t x
  | none => exact trivial

theorem inj_num_opt_inject : ∀ j t x,
    val_opt_inject j (Option.map (inj_num t) x) (Option.map (inj_num t) x) := by
  intro j t x
  cases x with
  | some x => exact inj_num_inject j t x
  | none => exact trivial

-- Lean: `Vundef` has every return type.
private theorem has_rettype_Vundef (t : xtype) : Val.has_rettype Vundef t := by
  cases t <;> exact trivial

theorem proj_num_wt :
    ∀ tres t k1 v,
    (∀ x, Val.has_rettype (k1 x) tres) →
    Val.has_rettype (proj_num t Vundef v k1) tres := by
  intro tres t k1 v H
  have U : Val.has_rettype Vundef tres := has_rettype_Vundef tres
  cases t <;> cases v <;> first | exact U | exact H _

theorem proj_num_inject :
    ∀ j t k1 v k1' v',
    (∀ x, Val.inject j (k1 x) (k1' x)) →
    Val.inject j v v' →
    Val.inject j (proj_num t Vundef v k1) (proj_num t Vundef v' k1') := by
  intro j t k1 v k1' v' H H0
  cases t <;> cases H0 <;> first | exact H _ | exact Val.val_inject_undef _

theorem proj_num_opt_wt :
    ∀ tres t k0 k1 v,
    k0 = none ∨ k0 = some Vundef →
    (∀ x, val_opt_has_rettype (k1 x) tres) →
    val_opt_has_rettype (proj_num t k0 v k1) tres := by
  intro tres t k0 k1 v H H0
  have H1 : val_opt_has_rettype k0 tres := by
    rcases H with rfl | rfl
    · exact trivial
    · exact has_rettype_Vundef tres
  cases t <;> cases v <;> first | exact H1 | exact H0 _

theorem proj_num_opt_inject :
    ∀ j k0 t k1 v k1' v',
    (∀ ov, val_opt_inject j k0 ov) →
    (∀ x, val_opt_inject j (k1 x) (k1' x)) →
    Val.inject j v v' →
    val_opt_inject j (proj_num t k0 v k1) (proj_num t k0 v' k1') := by
  intro j k0 t k1 v k1' v' H H0 H1
  cases t <;> cases H1 <;> first | exact H0 _ | exact H _

/-- Wrapping numerical functions as built-ins.  The constructor functions
  have names
- `mkbuiltin_nNt` for a `t`otal function of `N` numbers, or
- `mkbuiltin_vNp` for a `p`artial function of `N` numbers. -/
def mkbuiltin_n1t
    (targ1 : typ) (tres : xtype)
    (f : valty targ1 → valxty tres) : builtin_sem tres :=
  mkbuiltin_v1t tres
    (fun v1 => proj_num targ1 Vundef v1 (fun x => inj_num tres (f x)))
    (by intro v1; exact proj_num_wt _ _ _ _ (fun x => inj_num_wt _ _))
    (by intro j v1 v1' H; exact proj_num_inject _ _ _ _ _ _ (fun x => inj_num_inject _ _ _) H)

def mkbuiltin_n2t
    (targ1 targ2 : typ) (tres : xtype)
    (f : valty targ1 → valty targ2 → valxty tres) : builtin_sem tres :=
  mkbuiltin_v2t tres
    (fun v1 v2 =>
       proj_num targ1 Vundef v1 (fun x1 =>
       proj_num targ2 Vundef v2 (fun x2 => inj_num tres (f x1 x2))))
    (by
      intro v1 v2
      exact proj_num_wt _ _ _ _ (fun x1 => proj_num_wt _ _ _ _ (fun x2 => inj_num_wt _ _)))
    (by
      intro j v1 v1' v2 v2' H1 H2
      exact proj_num_inject _ _ _ _ _ _
        (fun x1 => proj_num_inject _ _ _ _ _ _ (fun x2 => inj_num_inject _ _ _) H2) H1)

def mkbuiltin_n3t
    (targ1 targ2 targ3 : typ) (tres : xtype)
    (f : valty targ1 → valty targ2 → valty targ3 → valxty tres) : builtin_sem tres :=
  mkbuiltin_v3t tres
    (fun v1 v2 v3 =>
       proj_num targ1 Vundef v1 (fun x1 =>
       proj_num targ2 Vundef v2 (fun x2 =>
       proj_num targ3 Vundef v3 (fun x3 => inj_num tres (f x1 x2 x3)))))
    (by
      intro v1 v2 v3
      exact proj_num_wt _ _ _ _ (fun x1 => proj_num_wt _ _ _ _ (fun x2 =>
        proj_num_wt _ _ _ _ (fun x3 => inj_num_wt _ _))))
    (by
      intro j v1 v1' v2 v2' v3 v3' H1 H2 H3
      exact proj_num_inject _ _ _ _ _ _ (fun x1 => proj_num_inject _ _ _ _ _ _ (fun x2 =>
        proj_num_inject _ _ _ _ _ _ (fun x3 => inj_num_inject _ _ _) H3) H2) H1)

def mkbuiltin_n1p
    (targ1 : typ) (tres : xtype)
    (f : valty targ1 → Option (valxty tres)) : builtin_sem tres :=
  mkbuiltin_v1p tres
    (fun v1 => proj_num targ1 none v1 (fun x => Option.map (inj_num tres) (f x)))
    (by intro v1; exact proj_num_opt_wt _ _ _ _ _ (Or.inl rfl) (fun x => inj_num_opt_wt _ _))
    (by
      intro j v1 v1' H
      exact proj_num_opt_inject _ _ _ _ _ _ _ (fun _ => trivial)
        (fun x => inj_num_opt_inject _ _ _) H)

def mkbuiltin_n2p
    (targ1 targ2 : typ) (tres : xtype)
    (f : valty targ1 → valty targ2 → Option (valxty tres)) : builtin_sem tres :=
  mkbuiltin_v2p tres
    (fun v1 v2 =>
      proj_num targ1 none v1 (fun x1 =>
      proj_num targ2 none v2 (fun x2 => Option.map (inj_num tres) (f x1 x2))))
    (by
      intro v1 v2
      exact proj_num_opt_wt _ _ _ _ _ (Or.inl rfl) (fun x1 =>
        proj_num_opt_wt _ _ _ _ _ (Or.inl rfl) (fun x2 => inj_num_opt_wt _ _)))
    (by
      intro j v1 v1' v2 v2' H1 H2
      exact proj_num_opt_inject _ _ _ _ _ _ _ (fun _ => trivial) (fun x1 =>
        proj_num_opt_inject _ _ _ _ _ _ _ (fun _ => trivial)
          (fun x2 => inj_num_opt_inject _ _ _) H2) H1)

/-! Looking up builtins by name and signature -/

section LOOKUP

variable {A : Type} (sig_of : A → signature)

def lookup_builtin (name : String) (sg : signature) (l : List (String × A)) : Option A :=
  match l with
  | [] => none
  | (n, b) :: l =>
      if decide (name = n) && decide (sg = sig_of b)
      then some b
      else lookup_builtin name sg l

theorem lookup_builtin_sig : ∀ name sg b l,
    lookup_builtin sig_of name sg l = some b → sig_of b = sg := by
  intro name sg b l
  induction l with
  | nil => intro h; cases h
  | cons p l ih =>
    obtain ⟨n, b'⟩ := p
    intro h
    simp only [lookup_builtin] at h
    by_cases E : (decide (name = n) && decide (sg = sig_of b')) = true
    · rw [if_pos E] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at E
      cases h; exact E.2.symm
    · rw [if_neg E] at h
      exact ih h

end LOOKUP

/-- The standard, platform-independent built-ins -/
inductive standard_builtin : Type where
  | BI_select (t : typ)
  | BI_fabs
  | BI_fabsf
  | BI_fsqrt
  | BI_negl
  | BI_addl
  | BI_subl
  | BI_mull
  | BI_i16_bswap
  | BI_i32_bswap
  | BI_i64_bswap
  | BI_unreachable
  | BI_i64_umulh
  | BI_i64_smulh
  | BI_i64_sdiv
  | BI_i64_udiv
  | BI_i64_smod
  | BI_i64_umod
  | BI_i64_shl
  | BI_i64_shr
  | BI_i64_sar
  | BI_i64_dtos
  | BI_i64_dtou
  | BI_i64_stod
  | BI_i64_utod
  | BI_i64_stof
  | BI_i64_utof
  deriving Repr, DecidableEq, Inhabited
export standard_builtin (BI_select BI_fabs BI_fabsf BI_fsqrt BI_negl BI_addl BI_subl BI_mull
  BI_i16_bswap BI_i32_bswap BI_i64_bswap BI_unreachable BI_i64_umulh BI_i64_smulh BI_i64_sdiv
  BI_i64_udiv BI_i64_smod BI_i64_umod BI_i64_shl BI_i64_shr BI_i64_sar BI_i64_dtos BI_i64_dtou
  BI_i64_stod BI_i64_utod BI_i64_stof BI_i64_utof)

-- Lean: `decide equality` is the derived instance (B4).
abbrev eq_standard_builtin : ∀ (x y : standard_builtin), Decidable (x = y) :=
  inferInstance

-- Rocq: Local Open Scope string_scope.

def standard_builtin_table : List (String × standard_builtin) :=
    ("__builtin_sel", BI_select Tint)
 :: ("__builtin_sel", BI_select Tlong)
 :: ("__builtin_sel", BI_select Tfloat)
 :: ("__builtin_sel", BI_select Tsingle)
 :: ("__builtin_fabs", BI_fabs)
 :: ("__builtin_fabsf", BI_fabsf)
 :: ("__builtin_fsqrt", BI_fsqrt)
 :: ("__builtin_sqrt", BI_fsqrt)
 :: ("__builtin_negl", BI_negl)
 :: ("__builtin_addl", BI_addl)
 :: ("__builtin_subl", BI_subl)
 :: ("__builtin_mull", BI_mull)
 :: ("__builtin_bswap16", BI_i16_bswap)
 :: ("__builtin_bswap", BI_i32_bswap)
 :: ("__builtin_bswap32", BI_i32_bswap)
 :: ("__builtin_bswap64", BI_i64_bswap)
 :: ("__builtin_unreachable", BI_unreachable)
 :: ("__compcert_i64_umulh", BI_i64_umulh)
 :: ("__compcert_i64_smulh", BI_i64_smulh)
 :: ("__compcert_i64_sdiv", BI_i64_sdiv)
 :: ("__compcert_i64_udiv", BI_i64_udiv)
 :: ("__compcert_i64_smod", BI_i64_smod)
 :: ("__compcert_i64_umod", BI_i64_umod)
 :: ("__compcert_i64_shl", BI_i64_shl)
 :: ("__compcert_i64_shr", BI_i64_shr)
 :: ("__compcert_i64_sar", BI_i64_sar)
 :: ("__compcert_i64_dtos", BI_i64_dtos)
 :: ("__compcert_i64_dtou", BI_i64_dtou)
 :: ("__compcert_i64_stod", BI_i64_stod)
 :: ("__compcert_i64_utod", BI_i64_utod)
 :: ("__compcert_i64_stof", BI_i64_stof)
 :: ("__compcert_i64_utof", BI_i64_utof)
 :: []

def standard_builtin_sig (b : standard_builtin) : signature :=
  match b with
  | BI_select t =>
      let t := inj_type t; mksignature [Xint, t, t] t cc_default
  | BI_fabs | BI_fsqrt =>
      mksignature [Xfloat] Xfloat cc_default
  | BI_fabsf =>
      mksignature [Xsingle] Xsingle cc_default
  | BI_negl =>
      mksignature [Xlong] Xlong cc_default
  | BI_addl | BI_subl | BI_i64_umulh | BI_i64_smulh
  | BI_i64_sdiv | BI_i64_udiv | BI_i64_smod | BI_i64_umod =>
      mksignature [Xlong, Xlong] Xlong cc_default
  | BI_mull =>
      mksignature [Xint, Xint] Xlong cc_default
  | BI_i32_bswap =>
      mksignature [Xint] Xint cc_default
  | BI_i64_bswap =>
      mksignature [Xlong] Xlong cc_default
  | BI_i16_bswap =>
      mksignature [Xint16unsigned] Xint16unsigned cc_default
  | BI_unreachable =>
      mksignature [] Xvoid cc_default
  | BI_i64_shl  | BI_i64_shr | BI_i64_sar =>
      mksignature [Xlong, Xint] Xlong cc_default
  | BI_i64_dtos | BI_i64_dtou =>
      mksignature [Xfloat] Xlong cc_default
  | BI_i64_stod | BI_i64_utod =>
      mksignature [Xlong] Xfloat cc_default
  | BI_i64_stof | BI_i64_utof =>
      mksignature [Xlong] Xsingle cc_default

-- Lean: the obligation of `BI_i16_bswap` (Rocq: the `Next Obligation` with `encode_int_length`,
-- `int_of_bytes_range`, `Zzero_ext_mod`): the byte-swapped value fits in 16 bits.
private theorem bswap16_zero_ext (n : int) :
    Int.repr (decode_int (List.reverse (encode_int 2 (Int.unsigned n)))) =
      Int.zero_ext 16 (Int.repr (decode_int (List.reverse (encode_int 2 (Int.unsigned n))))) := by
  have hlen : (List.reverse (encode_int 2 (Int.unsigned n))).length = 2 := by
    rw [List.length_reverse, encode_int_length]
  have hr := int_of_bytes_range (rev_if_be (List.reverse (encode_int 2 (Int.unsigned n))))
  rw [rev_if_be_length, hlen] at hr
  have h16 : two_p (((2 : Nat) : _root_.Int) * 8) = 65536 := by decide
  rw [h16] at hr
  show Wrd.repr 32 (int_of_bytes (rev_if_be _)) =
    Wrd.zero_ext 16 (Wrd.repr 32 (int_of_bytes (rev_if_be _)))
  generalize int_of_bytes (rev_if_be (List.reverse (encode_int 2 (Int.unsigned n)))) = d at hr ⊢
  have hu : Wrd.unsigned (Wrd.repr 32 d) = d :=
    Wrd.unsigned_repr d ⟨hr.1, by rw [show Wrd.max_unsigned 32 = 4294967295 by decide]; omega⟩
  rw [← Wrd.repr_unsigned (Wrd.zero_ext 16 (Wrd.repr 32 d)),
    Wrd.zero_ext_mod 16 _ ⟨by decide, by decide⟩, hu,
    Coqlib.Zmod_unique d (two_p 16) 0 d (by omega) ⟨hr.1, by rw [show two_p 16 = 65536 by decide]; exact hr.2⟩]

-- Lean: helpers for the obligations of `standard_builtin_sem` (Rocq: `destruct ...; auto`).
private theorem inject_self_nonptr (j : meminj) (x : val) (h : ∀ b o, x ≠ Vptr b o) :
    Val.inject j x x := by
  cases x with
  | Vundef => exact Val.val_inject_undef _
  | Vint _ => exact Val.inject_int _
  | Vlong _ => exact Val.inject_long _
  | Vfloat _ => exact Val.inject_float _
  | Vsingle _ => exact Val.inject_single _
  | Vptr b o => exact absurd rfl (h b o)

-- Lean: an optional result that is never a pointer injects into itself.
private theorem opt_inject_self_long (j : meminj) (x : Option val)
    (h : ∀ v, x = some v → ∃ n, v = Vlong n) : val_opt_inject j x x := by
  cases x with
  | none => exact trivial
  | some v =>
    obtain ⟨n, rfl⟩ := h v rfl
    exact Val.inject_long _

-- Lean: an optional `Vlong` result has return type `Xlong`.
private theorem opt_rettype_long (x : Option val)
    (h : ∀ v, x = some v → ∃ n, v = Vlong n) : val_opt_has_rettype x Xlong := by
  cases x with
  | none => exact trivial
  | some v =>
    obtain ⟨n, rfl⟩ := h v rfl
    exact trivial

def standard_builtin_sem (b : standard_builtin) :
    builtin_sem (sig_res (standard_builtin_sig b)) :=
  match b with
  | BI_select t =>
      builtin_sem.mkbuiltin (tret := inj_type t)
       (fun vargs => match vargs with
          | [Vint n, v1, v2] => some (Val.normalize (if Int.eq n Int.zero then v2 else v1) t)
          | _ => none)
       (by
          intro vl
          rcases vl with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩
          all_goals first
            | exact trivial
            | (cases v0 <;> first
                | exact trivial
                | exact Val.has_inj_type _ _ (Val.normalize_type _ _)))
       (by
          intro j vl vl' H
          cases H with
          | inject_list_nil => exact trivial
          | inject_list_cons h0 H =>
            cases H with
            | inject_list_nil => cases h0 <;> exact trivial
            | inject_list_cons h1 H =>
              cases H with
              | inject_list_nil => cases h0 <;> exact trivial
              | inject_list_cons h2 H =>
                cases H with
                | inject_list_cons => cases h0 <;> exact trivial
                | inject_list_nil =>
                  cases h0 <;> try exact trivial
                  rename_i n
                  show Val.inject j _ _
                  apply Val.normalize_inject
                  cases Int.eq n Int.zero
                  · exact h1
                  · exact h2)
  | BI_fabs => mkbuiltin_n1t Tfloat Xfloat Float.abs
  | BI_fabsf => mkbuiltin_n1t Tsingle Xsingle Float32.abs
  | BI_fsqrt => mkbuiltin_n1t Tfloat Xfloat Float.sqrt
  | BI_negl => mkbuiltin_n1t Tlong Xlong Int64.neg
  | BI_addl => mkbuiltin_v2t Xlong Val.addl
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> first | exact trivial | exact (rfl : Archi.ptr64 = true))
      (fun j => Val.addl_inject j)
  | BI_subl => mkbuiltin_v2t Xlong Val.subl
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> simp only [Val.subl, Archi.ptr64, Bool.not_true] <;>
          (repeat' split) <;> first | exact trivial | exact (rfl : Archi.ptr64 = true))
      (fun j => Val.subl_inject j)
  | BI_mull => mkbuiltin_v2t Xlong Val.mull'
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> exact trivial)
      (by
        intro j v1 v1' v2 v2' H1 H2
        cases H1 <;> cases H2 <;> first | exact Val.inject_long _ | exact Val.val_inject_undef _)
  | BI_i16_bswap =>
    mkbuiltin_n1t Tint Xint16unsigned
                  (fun n => ⟨Int.repr (decode_int (List.reverse (encode_int 2 (Int.unsigned n)))),
                    bswap16_zero_ext n⟩)
  | BI_i32_bswap =>
    mkbuiltin_n1t Tint Xint
                  (fun n => Int.repr (decode_int (List.reverse (encode_int 4 (Int.unsigned n)))))
  | BI_i64_bswap =>
    mkbuiltin_n1t Tlong Xlong
                  (fun n => Int64.repr (decode_int (List.reverse (encode_int 8 (Int64.unsigned n)))))
  | BI_unreachable => builtin_sem.mkbuiltin (tret := Xvoid) (fun _ => none)
      (fun _ => trivial) (fun _ _ _ _ => trivial)
  | BI_i64_umulh => mkbuiltin_n2t Tlong Tlong Xlong Int64.mulhu
  | BI_i64_smulh => mkbuiltin_n2t Tlong Tlong Xlong Int64.mulhs
  | BI_i64_sdiv => mkbuiltin_v2p Xlong Val.divls
      (by
        intro v1 v2
        apply opt_rettype_long; intro v hv
        cases v1 <;> cases v2 <;> simp only [Val.divls] at hv <;> (repeat' split at hv) <;>
          cases hv <;> exact ⟨_, rfl⟩)
      (by
        intro j v1 v1' v2 v2' H1 H2
        cases H1 <;> cases H2 <;> first
          | exact trivial
          | (apply opt_inject_self_long; intro v hv; simp only [Val.divls] at hv;
             (repeat' split at hv) <;> cases hv <;> exact ⟨_, rfl⟩))
  | BI_i64_udiv => mkbuiltin_v2p Xlong Val.divlu
      (by
        intro v1 v2
        apply opt_rettype_long; intro v hv
        cases v1 <;> cases v2 <;> simp only [Val.divlu] at hv <;> (repeat' split at hv) <;>
          cases hv <;> exact ⟨_, rfl⟩)
      (by
        intro j v1 v1' v2 v2' H1 H2
        cases H1 <;> cases H2 <;> first
          | exact trivial
          | (apply opt_inject_self_long; intro v hv; simp only [Val.divlu] at hv;
             (repeat' split at hv) <;> cases hv <;> exact ⟨_, rfl⟩))
  | BI_i64_smod => mkbuiltin_v2p Xlong Val.modls
      (by
        intro v1 v2
        apply opt_rettype_long; intro v hv
        cases v1 <;> cases v2 <;> simp only [Val.modls] at hv <;> (repeat' split at hv) <;>
          cases hv <;> exact ⟨_, rfl⟩)
      (by
        intro j v1 v1' v2 v2' H1 H2
        cases H1 <;> cases H2 <;> first
          | exact trivial
          | (apply opt_inject_self_long; intro v hv; simp only [Val.modls] at hv;
             (repeat' split at hv) <;> cases hv <;> exact ⟨_, rfl⟩))
  | BI_i64_umod => mkbuiltin_v2p Xlong Val.modlu
      (by
        intro v1 v2
        apply opt_rettype_long; intro v hv
        cases v1 <;> cases v2 <;> simp only [Val.modlu] at hv <;> (repeat' split at hv) <;>
          cases hv <;> exact ⟨_, rfl⟩)
      (by
        intro j v1 v1' v2 v2' H1 H2
        cases H1 <;> cases H2 <;> first
          | exact trivial
          | (apply opt_inject_self_long; intro v hv; simp only [Val.modlu] at hv;
             (repeat' split at hv) <;> cases hv <;> exact ⟨_, rfl⟩))
  | BI_i64_shl => mkbuiltin_v2t Xlong Val.shll
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> simp only [Val.shll] <;> (repeat' split) <;> exact trivial)
      (by
        intro j v1 v1' v2 v2' H1 H2
        cases H1 <;> cases H2 <;> first
          | exact Val.val_inject_undef _
          | (apply inject_self_nonptr; intro b o; simp only [Val.shll];
             (repeat' split) <;> simp))
  | BI_i64_shr => mkbuiltin_v2t Xlong Val.shrlu
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> simp only [Val.shrlu] <;> (repeat' split) <;> exact trivial)
      (by
        intro j v1 v1' v2 v2' H1 H2
        cases H1 <;> cases H2 <;> first
          | exact Val.val_inject_undef _
          | (apply inject_self_nonptr; intro b o; simp only [Val.shrlu];
             (repeat' split) <;> simp))
  | BI_i64_sar => mkbuiltin_v2t Xlong Val.shrl
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> simp only [Val.shrl] <;> (repeat' split) <;> exact trivial)
      (by
        intro j v1 v1' v2 v2' H1 H2
        cases H1 <;> cases H2 <;> first
          | exact Val.val_inject_undef _
          | (apply inject_self_nonptr; intro b o; simp only [Val.shrl];
             (repeat' split) <;> simp))
  | BI_i64_dtos => mkbuiltin_n1p Tfloat Xlong Float.to_long
  | BI_i64_dtou => mkbuiltin_n1p Tfloat Xlong Float.to_longu
  | BI_i64_stod => mkbuiltin_n1t Tlong Xfloat Float.of_long
  | BI_i64_utod => mkbuiltin_n1t Tlong Xfloat Float.of_longu
  | BI_i64_stof => mkbuiltin_n1t Tlong Xsingle Float32.of_long
  | BI_i64_utof => mkbuiltin_n1t Tlong Xsingle Float32.of_longu

end CompCert.Builtins0

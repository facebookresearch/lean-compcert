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
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.common.Smallstep
import CompCert.common.Globalenvs
import CompCert.cfrontend.Ctypes
import CompCert.cfrontend.Ctyping
import CompCert.cfrontend.Cop
import CompCert.cfrontend.Clight
import CompCert.cfrontend.Csharpminor
import CompCert.cfrontend.Cshmgen
import CompCert.lean.support.IntegersPort
import CompCert.lean.support.ExtSpecProps
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 cfrontend/Cshmgenproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Cshmgenproof

/-! # Correctness of the translation from Clight to C#minor. -/

-- Rocq: Require Import Coqlib Errors Maps Integers Floats.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Values Events Memory Globalenvs Smallstep.
-- Rocq: Require Import Ctypes Ctyping Cop Clight Cminor Csharpminor.
-- Rocq: Require Import Cshmgen.
-- Lean: Clight, Cminor and Csharpminor share many names (`expr`, `function`, `eval_expr`,
-- `select_switch_default`, `State`, ...): Csharpminor is opened (Rocq's later `Require` shadows),
-- Clight only for `typeof` and `type_of_fundef`, Cminor not at all; their other names are written
-- `Clight.x`, `Cminor.x`, as the Rocq text mostly does.
open CompCert.Coqlib CompCert.Errors CompCert.Maps CompCert.Integers CompCert.Floats CompCert.AST
  CompCert.Linking CompCert.Values CompCert.Events CompCert.Globalenvs CompCert.Smallstep
  CompCert.Ctypes CompCert.Ctyping CompCert.Cop CompCert.Csharpminor CompCert.Cshmgen
open CompCert.Clight (typeof type_of_fundef)
open CompCert.Csharpminor.state (State Callstate Returnstate)

/-! # Relational specification of the transformation -/

inductive match_fundef (p : Clight.program) : Clight.fundef → Csharpminor.fundef → Prop where
  | match_fundef_internal {f tf} :
      transl_function p.prog_comp_env f = OK tf →
      match_fundef p (Ctypes.Internal f) (.Internal tf)
  | match_fundef_external {ef args res cc} :
      AST.ef_sig ef = signature_of_type args res cc →
      match_fundef p (Ctypes.External ef args res cc) (.External ef)

def match_varinfo (_v : type) (_tv : Unit) := True

def match_prog (p : Clight.program) (tp : Csharpminor.program) : Prop :=
  match_program_gen match_fundef match_varinfo p (program_of_program p) tp

theorem transf_program_match :
    ∀ p tp, transl_program p = OK tp → match_prog p tp := by
  intro p tp h
  unfold transl_program at h
  apply Linking.match_transform_partial_program2 match_fundef match_varinfo
      (transl_fundef p.prog_comp_env) transl_globvar p _ _ h
  · intro id f tf hf
    cases f with
    | Internal fn =>
        cases ht : transl_function p.prog_comp_env fn with
        | Error msg => rw [transl_fundef, ht] at hf; contradiction
        | OK tfn =>
            rw [transl_fundef, ht] at hf
            cases hf
            exact .match_fundef_internal ht
    | External ef args res cc =>
        simp only [transl_fundef] at hf
        split at hf
        next heq =>
          simp at hf
          cases hf
          exact .match_fundef_external heq
        next _ => contradiction
  · intro _ _ _ _
    trivial

/-! # Properties of operations over types -/

theorem transl_fundef_sig1 :
    ∀ ce f tf args res cc,
    match_fundef ce f tf →
    classify_fun (type_of_fundef f) = fun_case_f args res cc →
    funsig tf = signature_of_type args res cc := by
  intro ce f tf args res cc h hty
  cases h with
  | @match_fundef_internal f tf htr =>
      simp only [transl_function] at htr
      cases hb : transl_statement ce.prog_comp_env f.fn_return 1 0 f.fn_body with
      | Error msg => rw [hb] at htr; contradiction
      | OK tbody =>
        rw [hb] at htr
        cases hv : mmap (transl_var ce.prog_comp_env) f.fn_vars with
        | Error msg => rw [hv] at htr; contradiction
        | OK tvars =>
          rw [hv] at htr
          cases htr
          simp [Clight.type_of_fundef, Clight.type_of_function, classify_fun] at hty
          obtain ⟨hargs, hres, hcc⟩ := hty
          subst args
          subst res
          subst cc
          simp [Csharpminor.funsig, signature_of_function, signature_of_type,
            type_of_params]
  | @match_fundef_external ef args' res' cc' hsig =>
      simp [Clight.type_of_fundef, classify_fun] at hty
      obtain ⟨hargs, hres, hcc⟩ := hty
      subst args
      subst res
      subst cc
      simpa [Csharpminor.funsig] using hsig

theorem transl_fundef_sig2 :
    ∀ ce f tf args res cc,
    match_fundef ce f tf →
    type_of_fundef f = Tfunction args res cc →
    funsig tf = signature_of_type args res cc := by
  intro ce f tf args res cc h hty
  apply transl_fundef_sig1 ce f tf args res cc h
  rw [hty]; rfl

section MONO
-- Lean: the translation functions are monotone in the composite environment (a consistent
-- environment `ce` included in `ce'`): what Rocq's proofs get from `linkorder cunit prog` through
-- `transl_sizeof`, `transl_alignof`, `transl_alignof_blockcopy`, `field_offset_stable`, ...
variable {ce ce' : composite_env}
variable (EXT : ∀ id co, (ce ! id) = some co → (ce' ! id) = some co)
variable (CONS : composite_env_consistent ce)

private theorem bind_mono {A B : Type} {x x' : res A} {f f' : A → res B}
    (hx : ∀ v, x = OK v → x' = OK v) (hf : ∀ v r, f v = OK r → f' v = OK r) {r : B}
    (h : (x >>= f) = OK r) : (x' >>= f') = OK r := by
  obtain ⟨v, h1, h2⟩ := bind_inversion x f r h
  rw [hx v h1]; exact hf v r h2

include EXT in
private theorem sizeof_mono {t sz} (h : Cshmgen.sizeof ce t = OK sz) :
    Cshmgen.sizeof ce' t = OK sz := by
  unfold Cshmgen.sizeof at h ⊢
  split at h
  · rename_i C
    cases h
    rw [if_pos (complete_type_stable ce ce' EXT t C), sizeof_stable ce ce' EXT t C]
  · cases h

include EXT in
private theorem alignof_mono {t al} (h : Cshmgen.alignof ce t = OK al) :
    Cshmgen.alignof ce' t = OK al := by
  unfold Cshmgen.alignof at h ⊢
  split at h
  · rename_i C
    cases h
    rw [if_pos (complete_type_stable ce ce' EXT t C), alignof_stable ce ce' EXT t C]
  · cases h

include EXT in
private theorem alignof_blockcopy_mono :
    ∀ t, complete_type ce t = true → alignof_blockcopy ce' t = alignof_blockcopy ce t
  | .Tarray t' _ _, h => by
    simp only [complete_type] at h; simp only [alignof_blockcopy]
    exact alignof_blockcopy_mono t' h
  | .Tstruct id _, h => by
    simp only [complete_type] at h
    cases E : ce ! id with
    | none => rw [E] at h; cases h
    | some co => simp only [alignof_blockcopy, E, EXT id co E]
  | .Tunion id _, h => by
    simp only [complete_type] at h
    cases E : ce ! id with
    | none => rw [E] at h; cases h
    | some co => simp only [alignof_blockcopy, E, EXT id co E]
  | .Tvoid, _ => rfl
  | .Tint sz _ _, _ => by cases sz <;> rfl
  | .Tlong _ _, _ => rfl
  | .Tfloat sz _, _ => by cases sz <;> rfl
  | .Tpointer _ _, _ => rfl
  | .Tfunction _ _ _, _ => rfl

include EXT in
private theorem make_add_mono {a ta b tb c} (h : make_add ce a ta b tb = OK c) :
    make_add ce' a ta b tb = OK c := by
  unfold make_add make_add_ptr_int make_add_ptr_long at *
  split <;> rename_i heq <;> rw [heq] at h <;>
    first
    | exact h
    | exact bind_mono (fun _ => sizeof_mono EXT) (fun _ _ h => h) h

include EXT in
private theorem make_sub_mono {a ta b tb c} (h : make_sub ce a ta b tb = OK c) :
    make_sub ce' a ta b tb = OK c := by
  unfold make_sub at *
  split <;> rename_i heq <;> rw [heq] at h <;>
    first
    | exact h
    | exact bind_mono (fun _ => sizeof_mono EXT) (fun _ _ h => h) h

include EXT in
private theorem transl_binop_mono {op a ta b tb c} (h : transl_binop ce op a ta b tb = OK c) :
    transl_binop ce' op a ta b tb = OK c := by
  cases op <;> simp only [transl_binop] at h ⊢ <;>
    first | exact h | exact make_add_mono EXT h | exact make_sub_mono EXT h

include EXT in
private theorem make_memcpy_mono {dst src ty s} (h : make_memcpy ce dst src ty = OK s) :
    make_memcpy ce' dst src ty = OK s := by
  unfold make_memcpy at *
  obtain ⟨sz, h1, h2⟩ := bind_inversion _ _ _ h
  have C : complete_type ce ty = true := by
    unfold Cshmgen.sizeof at h1; split at h1
    · assumption
    · cases h1
  rw [sizeof_mono EXT h1]
  rw [alignof_blockcopy_mono EXT ty C]
  exact h2

include EXT in
private theorem make_store_mono {addr ty bf rhs s} (h : make_store ce addr ty bf rhs = OK s) :
    make_store ce' addr ty bf rhs = OK s := by
  unfold make_store at *
  split
  · split <;> rename_i heq <;> simp only [heq] at h <;>
      first | exact h | exact make_memcpy_mono EXT h
  · exact h

include EXT CONS in
private theorem make_field_access_mono {ty f a r} (h : make_field_access ce ty f a = OK r) :
    make_field_access ce' ty f a = OK r := by
  unfold make_field_access at *
  cases ty with
  | Tstruct id _ =>
    cases E : ce ! id with
    | none => simp only [E] at h; cases h
    | some co =>
      simp only [E] at h
      simp only [EXT id co E]
      rw [field_offset_stable ce ce' EXT _ _ (CONS id co E).co_consistent_complete]
      exact h
  | Tunion id _ =>
    cases E : ce ! id with
    | none => simp only [E] at h; cases h
    | some co =>
      simp only [E] at h
      simp only [EXT id co E]
      rw [union_field_offset_stable ce ce' EXT _ _ (CONS id co E).co_consistent_complete]
      exact h
  | _ => cases h

include EXT CONS in
private theorem transl_expr_lvalue_mono :
    ∀ a, (∀ ta, transl_expr ce a = OK ta → transl_expr ce' a = OK ta) ∧
         (∀ r, transl_lvalue ce a = OK r → transl_lvalue ce' a = OK r) := by
  intro a
  induction a with
  | Ederef b ty ih =>
    refine ⟨fun ta h => ?_, fun r h => ?_⟩
    · simp only [transl_expr] at h ⊢; exact bind_mono ih.1 (fun _ _ h => h) h
    · simp only [transl_lvalue] at h ⊢; exact bind_mono ih.1 (fun _ _ h => h) h
  | Eaddrof b ty ih =>
    refine ⟨fun ta h => ?_, fun r h => ?_⟩
    · simp only [transl_expr] at h ⊢; exact bind_mono ih.2 (fun _ _ h => h) h
    · simp only [transl_lvalue] at h ⊢; exact h
  | Eunop op b ty ih =>
    refine ⟨fun ta h => ?_, fun r h => ?_⟩
    · simp only [transl_expr] at h ⊢; exact bind_mono ih.1 (fun _ _ h => h) h
    · simp only [transl_lvalue] at h ⊢; exact h
  | Ebinop op b c ty ihb ihc =>
    refine ⟨fun ta h => ?_, fun r h => ?_⟩
    · simp only [transl_expr] at h ⊢
      exact bind_mono ihb.1 (fun _ _ h => bind_mono ihc.1 (fun _ _ h => transl_binop_mono EXT h) h) h
    · simp only [transl_lvalue] at h ⊢; exact h
  | Ecast b ty ih =>
    refine ⟨fun ta h => ?_, fun r h => ?_⟩
    · simp only [transl_expr] at h ⊢; exact bind_mono ih.1 (fun _ _ h => h) h
    · simp only [transl_lvalue] at h ⊢; exact h
  | Efield b i ty ih =>
    refine ⟨fun ta h => ?_, fun r h => ?_⟩
    · simp only [transl_expr] at h ⊢
      exact bind_mono ih.1 (fun _ _ h => bind_mono (fun _ => make_field_access_mono EXT CONS)
        (fun _ _ h => h) h) h
    · simp only [transl_lvalue] at h ⊢
      exact bind_mono ih.1 (fun _ _ h => make_field_access_mono EXT CONS h) h
  | Esizeof ty' ty =>
    refine ⟨fun ta h => ?_, fun r h => ?_⟩
    · simp only [transl_expr] at h ⊢; exact bind_mono (fun _ => sizeof_mono EXT) (fun _ _ h => h) h
    · simp only [transl_lvalue] at h ⊢; exact h
  | Ealignof ty' ty =>
    refine ⟨fun ta h => ?_, fun r h => ?_⟩
    · simp only [transl_expr] at h ⊢; exact bind_mono (fun _ => alignof_mono EXT) (fun _ _ h => h) h
    · simp only [transl_lvalue] at h ⊢; exact h
  | _ =>
    refine ⟨fun ta h => ?_, fun r h => ?_⟩
    · simp only [transl_expr] at h ⊢; exact h
    · simp only [transl_lvalue] at h ⊢; exact h


include EXT CONS in
private theorem transl_arglist_mono :
    ∀ al tyl tal, transl_arglist ce al tyl = OK tal → transl_arglist ce' al tyl = OK tal
  | [], [], _, h => h
  | a1 :: a2, ty1 :: ty2, tal, h => by
    simp only [transl_arglist] at h ⊢
    exact bind_mono ((transl_expr_lvalue_mono EXT CONS a1).1) (fun _ _ h =>
      bind_mono (fun _ h => h) (fun _ _ h =>
        bind_mono (transl_arglist_mono a2 ty2) (fun _ _ h => h) h) h) h
  | a1 :: a2, [], tal, h => by
    simp only [transl_arglist] at h ⊢
    exact bind_mono ((transl_expr_lvalue_mono EXT CONS a1).1) (fun _ _ h =>
      bind_mono (fun _ h => h) (fun _ _ h =>
        bind_mono (transl_arglist_mono a2 []) (fun _ _ h => h) h) h) h
  | [], _ :: _, _, h => by simp only [transl_arglist] at h; cases h

include EXT CONS in
mutual
private theorem transl_statement_mono :
    ∀ tyret nbrk ncnt s ts,
    transl_statement ce tyret nbrk ncnt s = OK ts → transl_statement ce' tyret nbrk ncnt s = OK ts
  | _, _, _, .Sskip, _, h => h
  | _, _, _, .Sassign b c, _, h => by
    simp only [transl_statement] at h ⊢
    exact bind_mono ((transl_expr_lvalue_mono EXT CONS b).2) (fun _ _ h =>
      bind_mono ((transl_expr_lvalue_mono EXT CONS c).1) (fun _ _ h =>
        bind_mono (fun _ h => h) (fun _ _ h => make_store_mono EXT h) h) h) h
  | _, _, _, .Sset x b, _, h => by
    simp only [transl_statement] at h ⊢
    exact bind_mono ((transl_expr_lvalue_mono EXT CONS b).1) (fun _ _ h => h) h
  | _, _, _, .Scall x b cl, _, h => by
    simp only [transl_statement] at h ⊢
    split at h
    · exact bind_mono ((transl_expr_lvalue_mono EXT CONS b).1) (fun _ _ h =>
        bind_mono (transl_arglist_mono EXT CONS cl _) (fun _ _ h => h) h) h
    · cases h
  | _, _, _, .Sbuiltin x ef tyargs bl, _, h => by
    simp only [transl_statement] at h ⊢
    exact bind_mono (transl_arglist_mono EXT CONS bl tyargs) (fun _ _ h => h) h
  | tyret, nbrk, ncnt, .Ssequence s1 s2, _, h => by
    simp only [transl_statement] at h ⊢
    exact bind_mono (transl_statement_mono tyret nbrk ncnt s1) (fun _ _ h =>
      bind_mono (transl_statement_mono tyret nbrk ncnt s2) (fun _ _ h => h) h) h
  | tyret, nbrk, ncnt, .Sifthenelse e s1 s2, _, h => by
    simp only [transl_statement] at h ⊢
    exact bind_mono ((transl_expr_lvalue_mono EXT CONS e).1) (fun _ _ h =>
      bind_mono (transl_statement_mono tyret nbrk ncnt s1) (fun _ _ h =>
        bind_mono (transl_statement_mono tyret nbrk ncnt s2) (fun _ _ h => h) h) h) h
  | tyret, _, ncnt, .Sloop s1 s2, _, h => by
    simp only [transl_statement] at h ⊢
    exact bind_mono (transl_statement_mono tyret 1 0 s1) (fun _ _ h =>
      bind_mono (transl_statement_mono tyret 0 (ncnt + 1) s2) (fun _ _ h => h) h) h
  | _, _, _, .Sbreak, _, h => h
  | _, _, _, .Scontinue, _, h => h
  | _, _, _, .Sreturn (some e), _, h => by
    simp only [transl_statement] at h ⊢
    exact bind_mono ((transl_expr_lvalue_mono EXT CONS e).1) (fun _ _ h => h) h
  | _, _, _, .Sreturn none, _, h => h
  | tyret, _, ncnt, .Sswitch a sl, _, h => by
    simp only [transl_statement] at h ⊢
    exact bind_mono ((transl_expr_lvalue_mono EXT CONS a).1) (fun _ _ h =>
      bind_mono (transl_lbl_stmt_mono tyret 0 (ncnt + 1) sl) (fun _ _ h => h) h) h
  | tyret, nbrk, ncnt, .Slabel lbl s, _, h => by
    simp only [transl_statement] at h ⊢
    exact bind_mono (transl_statement_mono tyret nbrk ncnt s) (fun _ _ h => h) h
  | _, _, _, .Sgoto lbl, _, h => h

private theorem transl_lbl_stmt_mono :
    ∀ tyret nbrk ncnt sl tsl,
    transl_lbl_stmt ce tyret nbrk ncnt sl = OK tsl → transl_lbl_stmt ce' tyret nbrk ncnt sl = OK tsl
  | _, _, _, .LSnil, _, h => h
  | tyret, nbrk, ncnt, .LScons n s sl', _, h => by
    simp only [transl_lbl_stmt] at h ⊢
    exact bind_mono (transl_statement_mono tyret nbrk ncnt s) (fun _ _ h =>
      bind_mono (transl_lbl_stmt_mono tyret nbrk ncnt sl') (fun _ _ h => h) h) h
end

include EXT in
private theorem transl_vars_mono :
    ∀ vars tvars, mmap (transl_var ce) vars = OK tvars → mmap (transl_var ce') vars = OK tvars
  | [], _, h => h
  | v :: vars, _, h => by
    simp only [mmap] at h ⊢
    exact bind_mono (fun _ h => by
        simp only [transl_var] at h ⊢
        exact bind_mono (fun _ => sizeof_mono EXT) (fun _ _ h => h) h) (fun _ _ h =>
      bind_mono (transl_vars_mono vars) (fun _ _ h => h) h) h

include EXT CONS in
private theorem transl_function_mono {f tf} (h : transl_function ce f = OK tf) :
    transl_function ce' f = OK tf := by
  simp only [transl_function] at h ⊢
  exact bind_mono (transl_statement_mono EXT CONS _ _ _ _) (fun _ _ h =>
    bind_mono (transl_vars_mono EXT _) (fun _ _ h => h) h) h

end MONO

-- Lean: the composite environment of a compilation unit is consistent, and included in the one
-- of a program it is in `linkorder` with (the two facts that the monotonicity lemmas need).
private theorem linkorder_cenv {cunit prog : Clight.program} (LINK : linkorder cunit prog) :
    (∀ id co, (cunit.prog_comp_env ! id) = some co → (prog.prog_comp_env ! id) = some co) ∧
    composite_env_consistent cunit.prog_comp_env :=
  ⟨LINK.2, build_composite_env_consistent _ _ cunit.prog_comp_env_eq⟩

-- Lean: the symbol environments of the two programs are equal (stronger than Rocq's
-- `Senv.equiv`, `senv_preserved`; the external-call and volatile semantics are stated over the
-- symbol environment).
private theorem match_prog_senv_eq {p : Clight.program} {tp : Csharpminor.program}
    (hprog : match_prog p tp) :
    Globalenvs.Genv.to_senv (Globalenvs.Genv.globalenv tp) =
      Globalenvs.Genv.to_senv (Globalenvs.Genv.globalenv (program_of_program p)) :=
  SenvEq.senv_eq_of_equiv (Globalenvs.Genv.senv_match hprog) (Globalenvs.Genv.globalenvs_match hprog).mge_next

theorem transl_sizeof :
    ∀ (cunit prog : Clight.program) t sz,
    linkorder cunit prog →
    Cshmgen.sizeof cunit.prog_comp_env t = OK sz →
    sz = Ctypes.sizeof prog.prog_comp_env t := by
  intro cunit prog t sz H H0
  have h := sizeof_mono H.2 H0
  unfold Cshmgen.sizeof at h
  split at h <;> try contradiction
  cases h; rfl

theorem transl_alignof :
    ∀ (cunit prog : Clight.program) t al,
    linkorder cunit prog →
    Cshmgen.alignof cunit.prog_comp_env t = OK al →
    al = Ctypes.alignof prog.prog_comp_env t := by
  intro cunit prog t al H H0
  have h := alignof_mono H.2 H0
  unfold Cshmgen.alignof at h
  split at h <;> try contradiction
  cases h; rfl

theorem transl_alignof_blockcopy :
    ∀ (cunit prog : Clight.program) t sz,
    linkorder cunit prog →
    Cshmgen.sizeof cunit.prog_comp_env t = OK sz →
    sz = Ctypes.sizeof prog.prog_comp_env t ∧
    alignof_blockcopy cunit.prog_comp_env t = alignof_blockcopy prog.prog_comp_env t := by
  intro cunit prog t sz H H0
  refine ⟨transl_sizeof cunit prog t sz H H0, ?_⟩
  unfold Cshmgen.sizeof at H0
  split at H0
  · rename_i C
    exact (alignof_blockcopy_mono H.2 t C).symm
  · cases H0

theorem union_field_offset_stable :
    ∀ (cunit prog : Clight.program) id co f,
    linkorder cunit prog →
    (cunit.prog_comp_env ! id) = some co →
    (prog.prog_comp_env ! id) = some co ∧
    union_field_offset prog.prog_comp_env f (co_members co) =
      union_field_offset cunit.prog_comp_env f (co_members co) := by
  intro cunit prog id co f H H0
  have C : composite_consistent cunit.prog_comp_env co :=
    build_composite_env_consistent _ _ cunit.prog_comp_env_eq id co H0
  obtain ⟨_, A⟩ := H
  exact ⟨A id co H0, Ctypes.union_field_offset_stable _ _ A f _ C.co_consistent_complete⟩

theorem field_offset_stable :
    ∀ (cunit prog : Clight.program) id co f,
    linkorder cunit prog →
    (cunit.prog_comp_env ! id) = some co →
    (prog.prog_comp_env ! id) = some co ∧
    field_offset prog.prog_comp_env f (co_members co) =
      field_offset cunit.prog_comp_env f (co_members co) := by
  intro cunit prog id co f H H0
  have C : composite_consistent cunit.prog_comp_env co :=
    build_composite_env_consistent _ _ cunit.prog_comp_env_eq id co H0
  obtain ⟨_, A⟩ := H
  exact ⟨A id co H0, Ctypes.field_offset_stable _ _ A f _ C.co_consistent_complete⟩

/-! # Properties of the translation functions -/

/-! Properties of labeled statements -/

-- Lean: the induction principle on labeled statements alone (`labeled_statements` is mutual
-- with `statement`).
private theorem lblStmtInduction (P : Clight.labeled_statements → Prop)
    (hnil : P .LSnil)
    (hcons : ∀ key body rest, P rest → P (.LScons key body rest)) :
    ∀ sl, P sl := by
  intro sl
  exact Clight.labeled_statements.rec
    (motive_1 := fun _ => True) (motive_2 := P)
    (Sskip := trivial) (Sassign := fun _ _ => trivial)
    (Sset := fun _ _ => trivial) (Scall := fun _ _ _ => trivial)
    (Sbuiltin := fun _ _ _ _ => trivial)
    (Ssequence := fun _ _ _ _ => trivial)
    (Sifthenelse := fun _ _ _ _ _ => trivial)
    (Sloop := fun _ _ _ _ => trivial)
    (Sbreak := trivial) (Scontinue := trivial)
    (Sreturn := fun _ => trivial) (Sswitch := fun _ _ _ => trivial)
    (Slabel := fun _ _ _ => trivial) (Sgoto := fun _ => trivial)
    (LSnil := hnil)
    (LScons := fun key body rest _ ih => hcons key body rest ih) sl

-- Lean: Rocq's assertion `DFL` inside the proof of `transl_lbl_stmt_1`.
private theorem transl_lbl_stmt_dfl {ce : composite_env} {tyret : type}
    {nbrk ncnt : Nat} {sl : Clight.labeled_statements} {tsl : lbl_stmt}
    (h : transl_lbl_stmt ce tyret nbrk ncnt sl = OK tsl) :
    transl_lbl_stmt ce tyret nbrk ncnt (Clight.select_switch_default sl) =
      OK (select_switch_default tsl) := by
  induction sl using lblStmtInduction generalizing tsl with
  | hnil => simp [transl_lbl_stmt] at h ⊢; cases h; rfl
  | hcons key body rest ih =>
      simp only [transl_lbl_stmt] at h
      cases hb : transl_statement ce tyret nbrk ncnt body with
      | Error msg => rw [hb] at h; contradiction
      | OK tbody =>
        rw [hb] at h
        cases hr : transl_lbl_stmt ce tyret nbrk ncnt rest with
        | Error msg => rw [hr] at h; contradiction
        | OK trest =>
          rw [hr] at h
          cases h
          cases key with
          | none =>
              simp only [Clight.select_switch_default, select_switch_default]
              simp only [transl_lbl_stmt]
              rw [hb, hr]
              rfl
          | some key =>
              simp only [Clight.select_switch_default, select_switch_default]
              exact ih hr

-- Lean: Rocq's assertion `CASE` inside the proof of `transl_lbl_stmt_1`.
private theorem transl_lbl_stmt_case {ce : composite_env} {tyret : type}
    {nbrk ncnt : Nat} {n : Int} {sl : Clight.labeled_statements}
    {tsl : lbl_stmt}
    (h : transl_lbl_stmt ce tyret nbrk ncnt sl = OK tsl) :
    match Clight.select_switch_case n sl with
    | none => select_switch_case n tsl = none
    | some sl' => ∃ tsl', select_switch_case n tsl = some tsl' ∧
        transl_lbl_stmt ce tyret nbrk ncnt sl' = OK tsl' := by
  induction sl using lblStmtInduction generalizing tsl with
  | hnil =>
      simp [transl_lbl_stmt] at h
      subst tsl
      rfl
  | hcons key body rest ih =>
      simp only [transl_lbl_stmt] at h
      cases hb : transl_statement ce tyret nbrk ncnt body with
      | Error msg => rw [hb] at h; contradiction
      | OK tbody =>
        rw [hb] at h
        cases hr : transl_lbl_stmt ce tyret nbrk ncnt rest with
        | Error msg => rw [hr] at h; contradiction
        | OK trest =>
          rw [hr] at h
          cases h
          cases key with
          | none =>
              simp only [Clight.select_switch_case, select_switch_case]
              exact ih hr
          | some key =>
              by_cases hk : key = n
              · simp only [Clight.select_switch_case, select_switch_case, if_pos hk]
                refine ⟨_, rfl, ?_⟩
                simp only [transl_lbl_stmt]
                rw [hb, hr]
                rfl
              · simp only [Clight.select_switch_case, select_switch_case, if_neg hk]
                exact ih hr

theorem transl_lbl_stmt_1 :
    ∀ ce tyret nbrk ncnt n sl tsl,
    transl_lbl_stmt ce tyret nbrk ncnt sl = OK tsl →
    transl_lbl_stmt ce tyret nbrk ncnt (Clight.select_switch n sl) =
      OK (select_switch n tsl) := by
  intro ce tyret nbrk ncnt n sl tsl h
  unfold Clight.select_switch select_switch
  have hc := transl_lbl_stmt_case (n := n) h
  cases hs : Clight.select_switch_case n sl with
  | none =>
      rw [hs] at hc
      rw [hc]
      exact transl_lbl_stmt_dfl h
  | some selected =>
      rw [hs] at hc
      obtain ⟨tselected, ht, htr⟩ := hc
      rw [ht]
      exact htr

theorem transl_lbl_stmt_2 :
    ∀ ce tyret nbrk ncnt sl tsl,
    transl_lbl_stmt ce tyret nbrk ncnt sl = OK tsl →
    transl_statement ce tyret nbrk ncnt (Clight.seq_of_labeled_statement sl) =
      OK (seq_of_lbl_stmt tsl) := by
  intro ce tyret nbrk ncnt sl
  induction sl using lblStmtInduction with
  | hnil =>
      intro tsl h
      simp [transl_lbl_stmt] at h
      subst tsl
      rfl
  | hcons key body rest ih =>
      intro tsl h
      simp only [transl_lbl_stmt] at h
      cases hb : transl_statement ce tyret nbrk ncnt body with
      | Error msg => rw [hb] at h; contradiction
      | OK tbody =>
        rw [hb] at h
        cases hr : transl_lbl_stmt ce tyret nbrk ncnt rest with
        | Error msg => rw [hr] at h; contradiction
        | OK trest =>
          rw [hr] at h
          cases h
          have hi := ih trest hr
          simp only [Clight.seq_of_labeled_statement, seq_of_lbl_stmt, transl_statement, hb, hi]
          rfl

/-! # Correctness of Csharpminor construction functions -/

section CONSTRUCTORS

variable {cunit prog : Clight.program}
variable (LINK : linkorder cunit prog)
-- Lean: Rocq's `Variable ge: genv`; `e`, `le`, `m` are implicit section variables too (Rocq
-- quantifies them in each statement), inferred from the hypotheses.
variable {ge : Csharpminor.genv} {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem.mem}

set_option maxHeartbeats 800000

/- Lean: `Cop`'s definitions are written with the Rocq integer API (`Int.eq n Int.zero`, ...); the
proofs below reason on the underlying `==`/literals. -/
attribute [local simp] Int.eq Int64.eq Wrd.eq Int.zero Int64.zero Wrd.zero Int.one Wrd.one

-- Lean: `option_map` is `Option.map` (proof helper).
private theorem option_map_eq_map {α β : Type} (f : α → β) (x : Option α) :
    Coqlib.option_map f x = Option.map f x := by
  cases x <;> rfl

attribute [local simp] option_map_eq_map

theorem make_intconst_correct (n : I32) :
    eval_expr ge e le m (make_intconst n) (.Vint n) := by
  exact .eval_Econst _ _ rfl

theorem make_floatconst_correct (n : CFloat) :
    eval_expr ge e le m (make_floatconst n) (.Vfloat n) := by
  exact .eval_Econst _ _ rfl

theorem make_singleconst_correct (n : CFloat32) :
    eval_expr ge e le m (make_singleconst n) (.Vsingle n) := by
  exact .eval_Econst _ _ rfl

theorem make_longconst_correct (n : I64) :
    eval_expr ge e le m (make_longconst n) (.Vlong n) := by
  exact .eval_Econst _ _ rfl

theorem make_ptrofsconst_correct (n : Int) :
    eval_expr ge e le m (make_ptrofsconst n) (Values.Vptrofs (Ptrofs.repr n)) := by
  have hmod : 0 ≤ n % 18446744073709551616 :=
    Int.emod_nonneg _ (by omega)
  have hto : Ptrofs.to_int64 (Ptrofs.repr n) = Wrd.repr 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp [Ptrofs.to_int64, Ptrofs.unsigned, Ptrofs.repr, Wrd.unsigned, Wrd.repr,
      Int.max_eq_left hmod, Int.emod_emod]
  change eval_expr ge e le m (make_longconst (Wrd.repr 64 n))
    (.Vlong (Ptrofs.to_int64 (Ptrofs.repr n)))
  rw [hto]
  exact make_longconst_correct (Wrd.repr 64 n)

theorem make_singleoffloat_correct {a : Csharpminor.expr} {n : CFloat}
    (ha : eval_expr ge e le m a (.Vfloat n)) :
    eval_expr ge e le m (make_singleoffloat a) (.Vsingle (Float.to_single n)) := by
  exact .eval_Eunop _ _ _ _ ha rfl

theorem make_floatofsingle_correct {a : Csharpminor.expr} {n : CFloat32}
    (ha : eval_expr ge e le m a (.Vsingle n)) :
    eval_expr ge e le m (make_floatofsingle a) (.Vfloat (Float.of_single n)) := by
  exact .eval_Eunop _ _ _ _ ha rfl

theorem make_floatofint_correct {a : Csharpminor.expr} {n : I32} (sg : signedness)
    (ha : eval_expr ge e le m a (.Vint n)) :
    eval_expr ge e le m (make_floatofint a sg) (.Vfloat (cast_int_float sg n)) := by
  cases sg <;> exact .eval_Eunop _ _ _ _ ha rfl

-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
-- Lean: the comparison operators of Cminor produce the integer encoding of a Boolean, and their
-- value on two operands of the compared type (Rocq gets both by `simpl`/`destruct` in the
-- proofs below; formerly lemmas of backend/Cminor.lean over its previous `eval_binop` body).
private theorem of_optbool_isBool {ob : Option Bool} {n : I32}
    (h : Val.of_optbool ob = .Vint n) : n = 0 ∨ n = 1 := by
  rcases ob with _ | _ | _
  · cases h
  · exact .inl (Values.val.Vint.inj h).symm
  · exact .inr (Values.val.Vint.inj h).symm

private theorem option_map_of_bool_isBool {ob : Option Bool} {n : I32}
    (h : Coqlib.option_map Val.of_bool ob = some (.Vint n)) : n = 0 ∨ n = 1 := by
  rcases ob with _ | _ | _
  · cases h
  · exact .inl (Values.val.Vint.inj (Option.some.inj h)).symm
  · exact .inr (Values.val.Vint.inj (Option.some.inj h)).symm

private theorem evalBinop_cmp_isBool {c : Comparison} {v1 v2 : val} {m : Mem.mem} {n : I32}
    (h : Cminor.eval_binop (.Ocmp c) v1 v2 m = some (.Vint n)) : n = 0 ∨ n = 1 :=
  of_optbool_isBool (Option.some.inj h)

private theorem evalBinop_cmpu_isBool {c : Comparison} {v1 v2 : val} {m : Mem.mem} {n : I32}
    (h : Cminor.eval_binop (.Ocmpu c) v1 v2 m = some (.Vint n)) : n = 0 ∨ n = 1 :=
  of_optbool_isBool (Option.some.inj h)

private theorem evalBinop_cmpf_isBool {c : Comparison} {v1 v2 : val} {m : Mem.mem} {n : I32}
    (h : Cminor.eval_binop (.Ocmpf c) v1 v2 m = some (.Vint n)) : n = 0 ∨ n = 1 :=
  of_optbool_isBool (Option.some.inj h)

private theorem evalBinop_cmpfs_isBool {c : Comparison} {v1 v2 : val} {m : Mem.mem} {n : I32}
    (h : Cminor.eval_binop (.Ocmpfs c) v1 v2 m = some (.Vint n)) : n = 0 ∨ n = 1 :=
  of_optbool_isBool (Option.some.inj h)

private theorem evalBinop_cmpl_isBool {c : Comparison} {v1 v2 : val} {m : Mem.mem} {n : I32}
    (h : Cminor.eval_binop (.Ocmpl c) v1 v2 m = some (.Vint n)) : n = 0 ∨ n = 1 :=
  option_map_of_bool_isBool h

private theorem evalBinop_cmplu_isBool {c : Comparison} {v1 v2 : val} {m : Mem.mem} {n : I32}
    (h : Cminor.eval_binop (.Ocmplu c) v1 v2 m = some (.Vint n)) : n = 0 ∨ n = 1 :=
  option_map_of_bool_isBool h

private theorem of_optbool_some (b : Bool) : Val.of_optbool (some b) = Val.of_bool b := by
  cases b <;> rfl

private theorem evalBinop_cmp_eq (c : Comparison) (x y : I32) (m : Mem.mem) :
    Cminor.eval_binop (.Ocmp c) (.Vint x) (.Vint y) m =
      some (Val.of_bool (Wrd.cmp c x y)) :=
  congrArg some (of_optbool_some _)

private theorem evalBinop_cmpf_eq (c : Comparison) (x y : CFloat) (m : Mem.mem) :
    Cminor.eval_binop (.Ocmpf c) (.Vfloat x) (.Vfloat y) m =
      some (Val.of_bool (Float.cmp c x y)) :=
  congrArg some (of_optbool_some _)

private theorem evalBinop_cmpfs_eq (c : Comparison) (x y : CFloat32) (m : Mem.mem) :
    Cminor.eval_binop (.Ocmpfs c) (.Vsingle x) (.Vsingle y) m =
      some (Val.of_bool (Float32.cmp c x y)) :=
  congrArg some (of_optbool_some _)

private theorem evalBinop_cmpl_eq (c : Comparison) (x y : I64) (m : Mem.mem) :
    Cminor.eval_binop (.Ocmpl c) (.Vlong x) (.Vlong y) m =
      some (Val.of_bool (Wrd.cmp c x y)) := rfl

private theorem make_cmpu_ne_zero_correct_aux {a : Csharpminor.expr} {n : I32}
    (ha : eval_expr ge e le m a (.Vint n)) :
    eval_expr ge e le m (make_cmpu_ne_zero a) (.Vint (if n = 0 then 0 else 1)) := by
  have defaultEval :
      eval_expr ge e le m (.Ebinop (.Ocmpu .Cne) a (make_intconst 0))
        (.Vint (if n == 0 then 0 else 1)) := by
    apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha (make_intconst_correct 0)
    by_cases hn : n = 0
    · subst n; rfl
    · simp only [Cminor.eval_binop, Val.cmpu, Val.of_optbool, Val.cmpu_bool, Wrd.cmpu, Wrd.eq]
      have hbeq : (n == 0) = false := by simpa using hn
      rw [hbeq]
      rfl
  cases a with
  | Ebinop op a b =>
      cases op <;> try { simpa [make_cmpu_ne_zero] using defaultEval }
      case Ocmp c =>
        have ha' := ha
        cases ha with
        | eval_Ebinop _ _ _ v₁ v₂ _ h₁ h₂ hev =>
            have hn := evalBinop_cmp_isBool hev
            rcases hn with rfl | rfl <;> simpa [make_cmpu_ne_zero] using ha'
      case Ocmpu c =>
        have ha' := ha
        cases ha with
        | eval_Ebinop _ _ _ v₁ v₂ _ h₁ h₂ hev =>
            have hn := evalBinop_cmpu_isBool hev
            rcases hn with rfl | rfl <;> simpa [make_cmpu_ne_zero] using ha'
      case Ocmpf c =>
        have ha' := ha
        cases ha with
        | eval_Ebinop _ _ _ v₁ v₂ _ h₁ h₂ hev =>
            have hn := evalBinop_cmpf_isBool hev
            rcases hn with rfl | rfl <;> simpa [make_cmpu_ne_zero] using ha'
      case Ocmpfs c =>
        have ha' := ha
        cases ha with
        | eval_Ebinop _ _ _ v₁ v₂ _ h₁ h₂ hev =>
            have hn := evalBinop_cmpfs_isBool hev
            rcases hn with rfl | rfl <;> simpa [make_cmpu_ne_zero] using ha'
      case Ocmpl c =>
        have ha' := ha
        cases ha with
        | eval_Ebinop _ _ _ v₁ v₂ _ h₁ h₂ hev =>
            have hn := evalBinop_cmpl_isBool hev
            rcases hn with rfl | rfl <;> simpa [make_cmpu_ne_zero] using ha'
      case Ocmplu c =>
        have ha' := ha
        cases ha with
        | eval_Ebinop _ _ _ v₁ v₂ _ h₁ h₂ hev =>
            have hn := evalBinop_cmplu_isBool hev
            rcases hn with rfl | rfl <;> simpa [make_cmpu_ne_zero] using ha'
  | _ => simpa [make_cmpu_ne_zero] using defaultEval

theorem make_cmpu_ne_zero_correct {a : expr} {n : int}
    (ha : eval_expr ge e le m a (Vint n)) :
    eval_expr ge e le m (make_cmpu_ne_zero a)
      (Vint (if Int.eq n Int.zero then Int.zero else Int.one)) := by
  have h := make_cmpu_ne_zero_correct_aux ha
  by_cases hn : n = 0
  · subst hn; simpa using h
  · simpa [hn] using h

theorem make_cmpu_ne_zero_correct_ptr {a : expr} {b : block} {i : Ptrofs}
    (ha : eval_expr ge e le m a (Vptr b i))
    (hptr64 : Archi.ptr64 = false)
    (_hvalid : Mem.weak_valid_pointer m b (Ptrofs.unsigned i) = true) :
    eval_expr ge e le m (make_cmpu_ne_zero a) Vone := by
  -- Lean: the port's target is x86-64 (`Archi.ptr64 = true`): the premise is contradictory.
  simp [Archi.ptr64] at hptr64

theorem make_cast_int_correct {a : Csharpminor.expr} {n : I32} (sz : intsize)
    (sg : signedness) (ha : eval_expr ge e le m a (.Vint n)) :
    eval_expr ge e le m (make_cast_int a sz sg) (.Vint (cast_int_int sz sg n)) := by
  cases sz <;> cases sg
  all_goals simp [make_cast_int, cast_int_int]
  all_goals first | exact .eval_Eunop _ _ _ _ ha rfl | exact ha |
    exact make_cmpu_ne_zero_correct_aux ha

theorem make_longofint_correct {a : Csharpminor.expr} {n : I32} (sg : signedness)
    (ha : eval_expr ge e le m a (.Vint n)) :
    eval_expr ge e le m (make_longofint a sg) (.Vlong (cast_int_long sg n)) := by
  cases sg <;> exact .eval_Eunop _ _ _ _ ha rfl

theorem make_cast_correct {a b : Csharpminor.expr} {v v' : val} {ty₁ ty₂ : type}
    (hmake : make_cast ty₁ ty₂ a = .OK b)
    (ha : eval_expr ge e le m a v)
    (hcast : sem_cast v ty₁ ty₂ m = some v') :
    eval_expr ge e le m b v' := by
  unfold make_cast at hmake
  unfold sem_cast at hcast
  cases hc : classify_cast ty₁ ty₂ <;> rw [hc] at hmake hcast
  all_goals simp at hmake
  all_goals try { subst b }
  all_goals cases v <;> simp_all [make_singleoffloat, make_floatofsingle,
    make_floatofint, make_singleofint, make_intoffloat, make_intofsingle,
    make_longofint, make_floatoflong, make_singleoflong, make_longoffloat,
    make_longofsingle, Archi.ptr64]
  all_goals try cases ‹signedness›
  all_goals try simp_all [cast_int_float, cast_int_single,
    cast_int_long, cast_long_float, cast_long_single, cast_float_int, cast_single_int,
    cast_float_long, cast_single_long, make_floatofint, make_singleofint,
    make_intoffloat, make_intofsingle, make_longofint, make_floatoflong,
    make_singleoflong, make_longoffloat, make_longofsingle]
  all_goals try { subst v' }
  all_goals try { assumption }
  all_goals try { simpa [beq_iff_eq] using make_cmpu_ne_zero_correct_aux ha }
  all_goals try { exact make_cast_int_correct _ _ ha }
  all_goals try { exact .eval_Eunop _ _ _ _ ha rfl }
  all_goals try {
    rw [← hmake, ← hcast]
    exact make_cast_int_correct _ _ ha }
  all_goals try {
    rw [← hmake, ← hcast]
    exact .eval_Eunop _ _ _ _ ha rfl }
  case cast_case_f2i.Vfloat.Signed =>
    split at hcast
    case h_2 => cases hcast
    rename_i n hn
    cases hcast
    rw [← hmake]
    exact make_cast_int_correct _ _ (.eval_Eunop _ _ _ _ ha (by
      simpa [Cminor.eval_unop, Val.intoffloat, Val.intuoffloat, Val.intofsingle, Val.intuofsingle, Val.longoffloat, Val.longuoffloat, Val.longofsingle, Val.longuofsingle] using congrArg (Option.map Vint) hn))
  case cast_case_f2i.Vfloat.Unsigned =>
    split at hcast
    case h_2 => cases hcast
    rename_i n hn
    cases hcast
    rw [← hmake]
    exact make_cast_int_correct _ _ (.eval_Eunop _ _ _ _ ha (by
      simpa [Cminor.eval_unop, Val.intoffloat, Val.intuoffloat, Val.intofsingle, Val.intuofsingle, Val.longoffloat, Val.longuoffloat, Val.longofsingle, Val.longuofsingle] using congrArg (Option.map Vint) hn))
  case cast_case_s2i.Vsingle.Signed =>
    split at hcast
    case h_2 => cases hcast
    rename_i n hn
    cases hcast
    rw [← hmake]
    exact make_cast_int_correct _ _ (.eval_Eunop _ _ _ _ ha (by
      simpa [Cminor.eval_unop, Val.intoffloat, Val.intuoffloat, Val.intofsingle, Val.intuofsingle, Val.longoffloat, Val.longuoffloat, Val.longofsingle, Val.longuofsingle] using congrArg (Option.map Vint) hn))
  case cast_case_s2i.Vsingle.Unsigned =>
    split at hcast
    case h_2 => cases hcast
    rename_i n hn
    cases hcast
    rw [← hmake]
    exact make_cast_int_correct _ _ (.eval_Eunop _ _ _ _ ha (by
      simpa [Cminor.eval_unop, Val.intoffloat, Val.intuoffloat, Val.intofsingle, Val.intuofsingle, Val.longoffloat, Val.longuoffloat, Val.longofsingle, Val.longuofsingle] using congrArg (Option.map Vint) hn))
  case cast_case_l2i.Vlong.Signed =>
    rw [← hmake, ← hcast]
    exact make_cast_int_correct _ _ (.eval_Eunop _ _ _ _ ha rfl)
  case cast_case_l2i.Vlong.Unsigned =>
    rw [← hmake, ← hcast]
    exact make_cast_int_correct _ _ (.eval_Eunop _ _ _ _ ha rfl)
  case cast_case_f2l.Vfloat.Signed =>
    split at hcast
    case h_2 => cases hcast
    rename_i n hn
    cases hcast
    rw [← hmake]
    exact .eval_Eunop _ _ _ _ ha (by
      simpa [Cminor.eval_unop, Val.intoffloat, Val.intuoffloat, Val.intofsingle, Val.intuofsingle, Val.longoffloat, Val.longuoffloat, Val.longofsingle, Val.longuofsingle] using congrArg (Option.map Vlong) hn)
  case cast_case_f2l.Vfloat.Unsigned =>
    split at hcast
    case h_2 => cases hcast
    rename_i n hn
    cases hcast
    rw [← hmake]
    exact .eval_Eunop _ _ _ _ ha (by
      simpa [Cminor.eval_unop, Val.intoffloat, Val.intuoffloat, Val.intofsingle, Val.intuofsingle, Val.longoffloat, Val.longuoffloat, Val.longofsingle, Val.longuofsingle] using congrArg (Option.map Vlong) hn)
  case cast_case_s2l.Vsingle.Signed =>
    split at hcast
    case h_2 => cases hcast
    rename_i n hn
    cases hcast
    rw [← hmake]
    exact .eval_Eunop _ _ _ _ ha (by
      simpa [Cminor.eval_unop, Val.intoffloat, Val.intuoffloat, Val.intofsingle, Val.intuofsingle, Val.longoffloat, Val.longuoffloat, Val.longofsingle, Val.longuofsingle] using congrArg (Option.map Vlong) hn)
  case cast_case_s2l.Vsingle.Unsigned =>
    split at hcast
    case h_2 => cases hcast
    rename_i n hn
    cases hcast
    rw [← hmake]
    exact .eval_Eunop _ _ _ _ ha (by
      simpa [Cminor.eval_unop, Val.intoffloat, Val.intuoffloat, Val.intofsingle, Val.intuofsingle, Val.longoffloat, Val.longuoffloat, Val.longofsingle, Val.longuofsingle] using congrArg (Option.map Vlong) hn)
  case cast_case_i2bool.Vint =>
    rw [← hmake, ← hcast]
    exact make_cmpu_ne_zero_correct_aux ha
  case cast_case_l2bool.Vlong =>
    rename_i n
    rw [← hmake, ← hcast]
    apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha (make_longconst_correct 0)
    by_cases hn : n = 0 <;>
      simp [Cminor.eval_binop, Val.cmpu, Val.cmplu, Val.of_optbool, Val.cmplu_bool, Wrd.cmpu, Wrd.eq, Val.of_bool,
        Vfalse, Vtrue, hn]
    all_goals split <;> rfl
  case cast_case_l2bool.Vptr =>
    rename_i ptr ofs
    rcases hcast with ⟨hvalid, rfl⟩
    rw [← hmake]
    apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha (make_longconst_correct 0)
    simp only [Cminor.eval_binop, Val.cmpu, Val.cmplu, Val.of_optbool, Val.cmplu_bool, Archi.ptr64,
      Mem.weak_valid_pointer, Bool.or_eq_true] at hvalid ⊢
    simp [hvalid, Val.cmp_different_blocks, Val.of_bool]
    rfl
  case cast_case_f2bool.Vfloat =>
    rename_i f
    rw [← hmake, ← hcast]
    apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha (make_floatconst_correct Float.zero)
    by_cases heq : Float.compare f Float.zero = some .eq <;>
      simp [evalBinop_cmpf_eq, Float.cmp, Floats.cmp_of_comparison_eq, Val.of_bool,
        Vfalse, Vtrue, heq]
  case cast_case_s2bool.Vsingle =>
    rename_i f
    rw [← hmake, ← hcast]
    apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha (make_singleconst_correct Float32.zero)
    by_cases heq : Float32.compare f Float32.zero = some .eq <;>
      simp [evalBinop_cmpfs_eq, Float32.cmp, Floats.cmp_of_comparison_eq, Val.of_bool,
        Vfalse, Vtrue, heq]

theorem make_boolean_correct {a : Csharpminor.expr} {v : val} {ty : type} {b : Bool}
    (ha : eval_expr ge e le m a v) (hb : bool_val v ty m = some b) :
    ∃ vb, eval_expr ge e le m (make_boolean a ty) vb ∧ Val.bool_of_val vb b := by
  unfold make_boolean
  unfold bool_val at hb
  cases hc : classify_bool ty <;> rw [hc] at hb
  · cases v with
    | Vint n =>
        simp only [Option.some.injEq] at hb
        subst b
        refine ⟨.Vint (if n = 0 then 0 else 1), make_cmpu_ne_zero_correct_aux ha, ?_⟩
        by_cases hn : n = 0
        · subst n; simpa using (Values.Val.bool_of_val_int (0 : I32))
        · have hbeq : (n == 0) = false := by simpa using hn
          rw [if_neg hn]
          simp only [Int.eq, Int64.eq, Wrd.eq, Int.zero, Int64.zero, Wrd.zero, hbeq]
          exact .bool_of_val_int 1
    | Vptr b ofs => simp [Archi.ptr64] at hb
    | Vundef | Vlong _ | Vfloat _ | Vsingle _ => simp at hb
  · cases v with
    | Vlong n =>
        simp only [Option.some.injEq] at hb
        subst b
        refine ⟨.Vint (if n = 0 then 0 else 1), ?_, ?_⟩
        · apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha (make_longconst_correct 0)
          by_cases hn : n = 0 <;>
            simp [Cminor.eval_binop, Val.cmpu, Val.cmplu, Val.of_optbool, Val.cmplu_bool, Wrd.cmpu, Wrd.eq, Val.of_bool,
              Vfalse, Vtrue, hn]
          all_goals split <;> rfl
        · by_cases hn : n = 0
          · subst n; simpa using (Values.Val.bool_of_val_int (0 : I32))
          · have hbeq : (n == 0) = false := by simpa using hn
            rw [if_neg hn]
            simp only [Int.eq, Int64.eq, Wrd.eq, Int.zero, Int64.zero, Wrd.zero, hbeq]
            exact .bool_of_val_int 1
    | Vptr ptr ofs =>
        simp [Archi.ptr64] at hb
        rcases hb with ⟨hvalid, rfl⟩
        refine ⟨Vone, ?_, .bool_of_val_int 1⟩
        apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha (make_longconst_correct 0)
        simp only [Mem.weak_valid_pointer, Bool.or_eq_true] at hvalid
        simp [Cminor.eval_binop, Val.cmpu, Val.cmplu, Val.of_optbool, Val.cmplu_bool, Archi.ptr64, Mem.weak_valid_pointer,
          hvalid, Val.cmp_different_blocks, Val.of_bool]
        rfl
    | Vundef | Vint _ | Vfloat _ | Vsingle _ => simp at hb
  · cases v with
    | Vfloat f =>
        simp only [Option.some.injEq] at hb
        subst b
        refine ⟨Val.of_bool (Float.cmp .Cne f Float.zero), ?_, ?_⟩
        · exact .eval_Ebinop _ _ _ _ _ _ ha (make_floatconst_correct Float.zero)
            (evalBinop_cmpf_eq _ _ _ _)
        · by_cases heq : Float.compare f Float.zero = some .eq
          · simpa [Float.cmp, Floats.cmp_of_comparison_eq, Val.of_bool, Vfalse, heq] using
              (Values.Val.bool_of_val_int (0 : I32))
          · have hbeq : (Float.compare f Float.zero == some .eq) = false := by
              simpa using heq
            simpa [Float.cmp, Floats.cmp_of_comparison_eq, Val.of_bool, Vtrue, heq, hbeq] using
              (Values.Val.bool_of_val_int (1 : I32))
    | Vundef | Vint _ | Vlong _ | Vsingle _ | Vptr _ _ => simp at hb
  · cases v with
    | Vsingle f =>
        simp only [Option.some.injEq] at hb
        subst b
        refine ⟨Val.of_bool (Float32.cmp .Cne f Float32.zero), ?_, ?_⟩
        · exact .eval_Ebinop _ _ _ _ _ _ ha (make_singleconst_correct Float32.zero)
            (evalBinop_cmpfs_eq _ _ _ _)
        · by_cases heq : Float32.compare f Float32.zero = some .eq
          · simpa [Float32.cmp, Floats.cmp_of_comparison_eq, Val.of_bool, Vfalse, heq] using
              (Values.Val.bool_of_val_int (0 : I32))
          · have hbeq : (Float32.compare f Float32.zero == some .eq) = false := by
              simpa using heq
            simpa [Float32.cmp, Floats.cmp_of_comparison_eq, Val.of_bool, Vtrue, heq, hbeq] using
              (Values.Val.bool_of_val_int (1 : I32))
    | Vundef | Vint _ | Vlong _ | Vfloat _ | Vptr _ _ => simp at hb
  · simp at hb

theorem make_neg_correct {a c : Csharpminor.expr} {ty : type} {va v : val}
    (hsem : sem_neg va ty = some v) (hmake : make_neg a ty = .OK c)
    (ha : eval_expr ge e le m a va) : eval_expr ge e le m c v := by
  unfold make_neg at hmake
  unfold sem_neg at hsem
  cases hc : classify_neg ty <;> rw [hc] at hmake hsem
  all_goals simp only at hmake
  all_goals try { cases hmake }
  all_goals cases va <;> simp at hsem
  all_goals try { rw [← hmake, ← hsem] }
  all_goals try { cases hmake; cases hsem; exact .eval_Eunop _ _ _ _ ha rfl }

theorem make_absfloat_correct {a c : Csharpminor.expr} {ty : type} {va v : val}
    (hsem : sem_absfloat va ty = some v) (hmake : make_absfloat a ty = .OK c)
    (ha : eval_expr ge e le m a va) : eval_expr ge e le m c v := by
  unfold make_absfloat at hmake
  unfold sem_absfloat at hsem
  cases hc : classify_neg ty <;> rw [hc] at hmake hsem
  all_goals simp only at hmake
  all_goals try { cases hmake }
  all_goals cases va <;> simp [make_floatofint, make_floatofsingle, make_floatoflong] at hsem ⊢
  all_goals try { rw [← hmake, ← hsem] }
  all_goals try { cases hmake; cases hsem; exact .eval_Eunop _ _ _ _ ha rfl }
  all_goals try {
    cases hmake; cases hsem
    apply eval_expr.eval_Eunop
    · exact .eval_Eunop _ _ _ _ ha rfl
    · rfl }
  case neg_case_i.Vint =>
    simp at hmake
    rw [← hmake, ← hsem]
    cases ‹signedness› <;>
      exact .eval_Eunop _ _ _ _ (.eval_Eunop _ _ _ _ ha rfl) rfl
  case neg_case_l.Vlong =>
    simp at hmake
    rw [← hmake, ← hsem]
    cases ‹signedness› <;>
      exact .eval_Eunop _ _ _ _ (.eval_Eunop _ _ _ _ ha rfl) rfl

theorem make_notbool_correct {a c : Csharpminor.expr} {ty : type} {va v : val}
    (hsem : sem_notbool va ty m = some v) (hmake : make_notbool a ty = .OK c)
    (ha : eval_expr ge e le m a va) : eval_expr ge e le m c v := by
  unfold make_notbool at hmake
  unfold sem_notbool bool_val at hsem
  cases hc : classify_bool ty <;> rw [hc] at hmake hsem
  all_goals simp only at hmake
  all_goals try { cases hmake }
  all_goals cases va <;> simp [Archi.ptr64] at hsem
  all_goals try { rw [← hmake, ← hsem] }
  all_goals try {
    cases hmake; cases hsem
    apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha
    · first | exact make_intconst_correct 0 | exact make_longconst_correct 0 |
        exact make_floatconst_correct Float.zero | exact make_singleconst_correct Float32.zero
    · first | rfl | (simp only [Csharpminor.eval_binop, Cminor.eval_binop, Val.cmpu, Val.cmplu,
          Val.of_optbool]; try rfl) }
  case bool_case_i.Vint =>
    cases hmake; cases hsem
    apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha (make_intconst_correct 0)
    simp only [Cminor.eval_binop, Val.cmpu, Val.of_optbool, Val.cmpu_bool, Int.cmpu, Wrd.cmpu,
      Val.of_bool]
    split <;> simp_all [Wrd.eq, Int.zero, Wrd.zero]
  case bool_case_f.Vfloat =>
    cases hmake; cases hsem
    exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha (make_floatconst_correct Float.zero)
      (evalBinop_cmpf_eq _ _ _ _)
  case bool_case_s.Vsingle =>
    cases hmake; cases hsem
    exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha (make_singleconst_correct Float32.zero)
      (evalBinop_cmpfs_eq _ _ _ _)
  case bool_case_l.Vptr =>
    simp at hmake
    rcases hsem with ⟨hvalid, rfl⟩
    rw [← hmake]
    apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha (make_longconst_correct 0)
    simp only [Cminor.eval_binop, Val.cmplu, Val.cmplu_bool, Archi.ptr64,
      Mem.weak_valid_pointer, Bool.or_eq_true] at hvalid ⊢
    simp [hvalid, Val.cmp_different_blocks, Val.of_bool]

theorem make_notint_correct {a c : Csharpminor.expr} {ty : type} {va v : val}
    (hsem : sem_notint va ty = some v) (hmake : make_notint a ty = .OK c)
    (ha : eval_expr ge e le m a va) : eval_expr ge e le m c v := by
  unfold make_notint at hmake
  unfold sem_notint at hsem
  cases hc : classify_notint ty <;> rw [hc] at hmake hsem
  all_goals simp only at hmake
  all_goals try { cases hmake }
  all_goals cases va <;> simp at hsem
  all_goals try { rw [← hmake, ← hsem] }
  all_goals try { cases hmake; cases hsem; exact .eval_Eunop _ _ _ _ ha rfl }

-- Lean: `binary_constructor_correct`/`shift_constructor_correct` also quantify over the global
-- environment `ge` (Rocq fixes it: the section variable `ge`), so they state Rocq's property for
-- every `ge`; the binders are implicit.
def binary_constructor_correct
    (make : Csharpminor.expr → type → Csharpminor.expr → type → res Csharpminor.expr)
    (sem : val → type → val → type → Mem.mem → Option val) : Prop :=
  ∀ {a ty₁ b ty₂ c va vb v e le m ge},
    sem va ty₁ vb ty₂ m = some v →
    make a ty₁ b ty₂ = .OK c →
    eval_expr ge e le m a va → eval_expr ge e le m b vb →
    eval_expr ge e le m c v

def shift_constructor_correct
    (make : Csharpminor.expr → type → Csharpminor.expr → type → res Csharpminor.expr)
    (sem : val → type → val → type → Option val) : Prop :=
  ∀ {a ty₁ b ty₂ c va vb v e le m ge},
    sem va ty₁ vb ty₂ = some v →
    make a ty₁ b ty₂ = .OK c →
    eval_expr ge e le m a va → eval_expr ge e le m b vb →
    eval_expr ge e le m c v

section MAKE_BIN

-- Rocq: Variable sem_int ... sop_ok (section variables and hypotheses): explicit arguments of
-- `make_binarith_correct` and `make_binarith_int_correct`, in Rocq's order.

theorem make_binarith_correct
    (semInt : signedness → I32 → I32 → Option val)
    (semLong : signedness → I64 → I64 → Option val)
    (semFloat : CFloat → CFloat → Option val)
    (semSingle : CFloat32 → CFloat32 → Option val)
    (iop iopu fop sop lop lopu : Cminor.binary_operation)
    (hi : ∀ x y m, Cminor.eval_binop iop (.Vint x) (.Vint y) m = semInt .Signed x y)
    (hiu : ∀ x y m, Cminor.eval_binop iopu (.Vint x) (.Vint y) m = semInt .Unsigned x y)
    (hl : ∀ x y m, Cminor.eval_binop lop (.Vlong x) (.Vlong y) m = semLong .Signed x y)
    (hlu : ∀ x y m, Cminor.eval_binop lopu (.Vlong x) (.Vlong y) m = semLong .Unsigned x y)
    (hf : ∀ x y m, Cminor.eval_binop fop (.Vfloat x) (.Vfloat y) m = semFloat x y)
    (hs : ∀ x y m, Cminor.eval_binop sop (.Vsingle x) (.Vsingle y) m = semSingle x y) :
    binary_constructor_correct (make_binarith iop iopu fop sop lop lopu)
      (sem_binarith semInt semLong semFloat semSingle) := by
  intro a ty₁ b ty₂ c va vb v env lenv mem targetGe hsem hmake ha hb
  unfold make_binarith at hmake
  unfold sem_binarith at hsem
  cases hc : classify_binarith ty₁ ty₂ <;> rw [hc] at hmake hsem
  all_goals dsimp at hmake hsem
  all_goals
    cases hca : make_cast ty₁ (binarith_type (classify_binarith ty₁ ty₂)) a with
    | Error msg =>
      rw [hc] at hca
      rw [hca] at hmake
      cases hmake
    | OK a' =>
      rw [hc] at hca
      simp only [hca, Errors.bind] at hmake
      cases hcb : make_cast ty₂ (binarith_type (classify_binarith ty₁ ty₂)) b with
      | Error msg =>
        rw [hc] at hcb
        rw [hcb] at hmake
        cases hmake
      | OK b' =>
        rw [hc] at hcb
        simp only [hcb, Errors.bind] at hmake
        try simp only [Bind.bind, Errors.bind, pure, res.OK.injEq] at hmake
        cases hva : sem_cast va ty₁ (binarith_type (classify_binarith ty₁ ty₂)) mem with
        | none =>
          rw [hc] at hva
          simp [hva] at hsem
        | some va' =>
          rw [hc] at hva
          rw [hva] at hsem
          cases hvb : sem_cast vb ty₂ (binarith_type (classify_binarith ty₁ ty₂)) mem with
          | none =>
            rw [hc] at hvb
            simp [hvb] at hsem
          | some vb' =>
            rw [hc] at hvb
            rw [hvb] at hsem
            have ha' := make_cast_correct hca ha hva
            have hb' := make_cast_correct hcb hb hvb
            cases va' <;> cases vb' <;> simp_all
            all_goals try cases ‹signedness›
            all_goals try simp_all
            all_goals rw [← hmake]
            all_goals apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha' hb'
            all_goals first
              | exact (hi _ _ _).trans hsem
              | exact (hiu _ _ _).trans hsem
              | exact (hl _ _ _).trans hsem
              | exact (hlu _ _ _).trans hsem
              | exact (hf _ _ _).trans hsem
              | exact (hs _ _ _).trans hsem

theorem make_binarith_int_correct
    (semInt : signedness → I32 → I32 → Option val)
    (semLong : signedness → I64 → I64 → Option val)
    (iop iopu lop lopu : Cminor.binary_operation)
    (hi : ∀ x y m, Cminor.eval_binop iop (.Vint x) (.Vint y) m = semInt .Signed x y)
    (hiu : ∀ x y m, Cminor.eval_binop iopu (.Vint x) (.Vint y) m = semInt .Unsigned x y)
    (hl : ∀ x y m, Cminor.eval_binop lop (.Vlong x) (.Vlong y) m = semLong .Signed x y)
    (hlu : ∀ x y m, Cminor.eval_binop lopu (.Vlong x) (.Vlong y) m = semLong .Unsigned x y) :
    binary_constructor_correct (make_binarith_int iop iopu lop lopu)
      (sem_binarith semInt semLong (fun _ _ => none) (fun _ _ => none)) := by
  intro a ty₁ b ty₂ c va vb v env lenv mem targetGe hsem hmake ha hb
  unfold make_binarith_int at hmake
  unfold sem_binarith at hsem
  cases hc : classify_binarith ty₁ ty₂ <;> rw [hc] at hmake hsem
  all_goals dsimp at hmake hsem
  all_goals
    cases hca : make_cast ty₁ (binarith_type (classify_binarith ty₁ ty₂)) a with
    | Error msg =>
      rw [hc] at hca
      rw [hca] at hmake
      cases hmake
    | OK a' =>
      rw [hc] at hca
      simp only [hca] at hmake
      cases hcb : make_cast ty₂ (binarith_type (classify_binarith ty₁ ty₂)) b with
      | Error msg =>
        rw [hc] at hcb
        rw [hcb] at hmake
        cases hmake
      | OK b' =>
        rw [hc] at hcb
        simp only [hcb] at hmake
        try simp only [Bind.bind, Errors.bind, res.OK.injEq] at hmake
        cases hva : sem_cast va ty₁ (binarith_type (classify_binarith ty₁ ty₂)) mem with
        | none =>
          rw [hc] at hva
          simp [hva] at hsem
        | some va' =>
          rw [hc] at hva
          rw [hva] at hsem
          cases hvb : sem_cast vb ty₂ (binarith_type (classify_binarith ty₁ ty₂)) mem with
          | none =>
            rw [hc] at hvb
            simp [hvb] at hsem
          | some vb' =>
            rw [hc] at hvb
            rw [hvb] at hsem
            have ha' := make_cast_correct hca ha hva
            have hb' := make_cast_correct hcb hb hvb
            cases va' <;> cases vb' <;> simp_all
            all_goals try cases ‹signedness›
            all_goals try simp_all
            all_goals rw [← hmake]
            all_goals apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha' hb'
            all_goals first
              | exact (hi _ _ _).trans hsem
              | exact (hiu _ _ _).trans hsem
              | exact (hl _ _ _).trans hsem
              | exact (hlu _ _ _).trans hsem

end MAKE_BIN

-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
private theorem ptrofsToInt64Eq (x : Ptrofs) : Ptrofs.to_int64 x = x := by
  simp [Ptrofs.to_int64, Ptrofs.unsigned, Wrd.unsigned, Wrd.repr]

-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
private theorem ptrofsOfInt64Eq (x : I64) : Ptrofs.of_int64 x = x := by
  simp [Ptrofs.of_int64, Wrd.unsigned, Wrd.repr]

-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
private theorem reprUnsigned64Eq (x : I64) : Wrd.repr 64 (Wrd.unsigned x) = x := by
  simp [Wrd.unsigned, Wrd.repr]

-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
private theorem make_add_ptr_int_correct (ce : composite_env) {ty si a b code va vb v env lenv mem ge}
    (hmake : make_add_ptr_int ce ty si a b = .OK code)
    (ha : eval_expr ge env lenv mem a va) (hb : eval_expr ge env lenv mem b vb)
    (hsem : sem_add_ptr_int ce ty si va vb = some v) :
    eval_expr ge env lenv mem code v := by
  unfold make_add_ptr_int Cshmgen.sizeof at hmake
  split at hmake <;> simp_all [Archi.ptr64]
  rename_i hcomplete
  simp only [Bind.bind, Errors.bind, pure, res.OK.injEq] at hmake
  subst code
  cases vb <;> simp [sem_add_ptr_int, Archi.ptr64] at hsem
  rename_i n
  have hb' := make_longofint_correct si hb
  have hn := make_longconst_correct (ge := ge) (e := env) (le := lenv) (m := mem)
    (Wrd.repr 64 (Ctypes.sizeof ce ty))
  have hmul := eval_expr.eval_Ebinop _ _ _ _ _ _ hn hb'
    (by rfl : Cminor.eval_binop .Omull (.Vlong (Wrd.repr 64 (Ctypes.sizeof ce ty)))
      (.Vlong (cast_int_long si n)) mem =
      some (.Vlong (Wrd.mul (Wrd.repr 64 (Ctypes.sizeof ce ty)) (cast_int_long si n))))
  apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha hmul
  cases va <;> simp [Cminor.eval_binop, Val.addl, sem_add_ptr_int, Archi.ptr64,
    ptrofs_of_int, cast_int_long, Ptrofs.of_ints, Ptrofs.of_intu,
    Ptrofs.of_int, Ptrofs.repr, Ptrofs.add, Ptrofs.mul, Wrd.add, Wrd.mul] at hsem ⊢
  all_goals try contradiction
  all_goals simpa only [ptrofsOfInt64Eq, reprUnsigned64Eq] using hsem

-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
private theorem make_add_ptr_long_correct (ce : composite_env) {ty a b code va vb v env lenv mem ge}
    (hmake : make_add_ptr_long ce ty a b = .OK code)
    (ha : eval_expr ge env lenv mem a va) (hb : eval_expr ge env lenv mem b vb)
    (hsem : sem_add_ptr_long ce ty va vb = some v) :
    eval_expr ge env lenv mem code v := by
  unfold make_add_ptr_long Cshmgen.sizeof at hmake
  split at hmake <;> simp_all [Archi.ptr64]
  rename_i hcomplete
  simp only [Bind.bind, Errors.bind, pure, res.OK.injEq] at hmake
  subst code
  cases vb <;> simp [sem_add_ptr_long, Archi.ptr64] at hsem
  rename_i n
  have hn := make_longconst_correct (ge := ge) (e := env) (le := lenv) (m := mem)
    (Wrd.repr 64 (Ctypes.sizeof ce ty))
  have hmul := eval_expr.eval_Ebinop _ _ _ _ _ _ hn hb
    (by rfl : Cminor.eval_binop .Omull (.Vlong (Wrd.repr 64 (Ctypes.sizeof ce ty)))
      (.Vlong n) mem = some (.Vlong (Wrd.mul (Wrd.repr 64 (Ctypes.sizeof ce ty)) n)))
  apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha hmul
  cases va <;> simp [Cminor.eval_binop, Val.addl, sem_add_ptr_long, Archi.ptr64,
    Ptrofs.repr, Ptrofs.add, Ptrofs.mul, Wrd.add, Wrd.mul] at hsem ⊢
  all_goals try contradiction
  all_goals simpa only [ptrofsOfInt64Eq, reprUnsigned64Eq] using hsem

-- Lean: `make_add_correct` with one composite environment (the previous port's proof).
private theorem make_add_correct_ce (ce : composite_env) :
    binary_constructor_correct (make_add ce) (sem_add ce) := by
  intro a ty₁ b ty₂ code va vb v env lenv mem ge hsem hmake ha hb
  unfold make_add at hmake
  unfold sem_add at hsem
  cases hc : classify_add ty₁ ty₂ <;> rw [hc] at hmake hsem
  · exact make_add_ptr_int_correct ce hmake ha hb hsem
  · exact make_add_ptr_long_correct ce hmake ha hb hsem
  · exact make_add_ptr_int_correct ce hmake hb ha hsem
  · exact make_add_ptr_long_correct ce hmake hb ha hsem
  · exact make_binarith_correct
      (fun _ x y => some (.Vint (Wrd.add x y)))
      (fun _ x y => some (.Vlong (Wrd.add x y)))
      (fun x y => some (.Vfloat (Float.add x y)))
      (fun x y => some (.Vsingle (Float32.add x y)))
      .Oadd .Oadd .Oaddf .Oaddfs .Oaddl .Oaddl
      (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) (by intros; rfl) hsem hmake ha hb

include LINK in
theorem make_add_correct :
    binary_constructor_correct (make_add cunit.prog_comp_env) (sem_add prog.prog_comp_env) := by
  intro a tya b tyb c va vb v e le m ge hsem hmake ha hb
  exact make_add_correct_ce _ hsem (make_add_mono (linkorder_cenv LINK).1 hmake) ha hb

-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
private theorem make_sub_ptr_int_correct (ce : composite_env) {ty : type} {si : signedness}
    {a b code : expr} {va vb v : val} {env lenv mem ge}
    (hmake : (do
      let sz ← Cshmgen.sizeof ce ty
      if Archi.ptr64 then
        OK (Ebinop .Osubl a (.Ebinop .Omull (make_longconst (Wrd.repr 64 sz))
          (make_longofint b si)))
      else
        OK (Ebinop .Osub a (.Ebinop .Omul (make_intconst (Wrd.repr 32 sz)) b))) = .OK code)
    (hsem : (match va, vb with
      | .Vptr b₁ ofs₁, .Vint n₂ => some (.Vptr b₁
          (Ptrofs.sub ofs₁ (Ptrofs.mul (Ptrofs.repr (Ctypes.sizeof ce ty)) (ptrofs_of_int si n₂))))
      | .Vint n₁, .Vint n₂ => if Archi.ptr64 then none else
          some (.Vint (Wrd.sub n₁ (Wrd.mul (Wrd.repr 32 (Ctypes.sizeof ce ty)) n₂)))
      | .Vlong n₁, .Vint n₂ => if Archi.ptr64 then
          some (.Vlong (Wrd.sub n₁ (Wrd.mul (Wrd.repr 64 (Ctypes.sizeof ce ty)) (cast_int_long si n₂))))
        else none
      | _, _ => none) = some v)
    (ha : eval_expr ge env lenv mem a va) (hb : eval_expr ge env lenv mem b vb) :
    eval_expr ge env lenv mem code v := by
  unfold Cshmgen.sizeof at hmake
  split at hmake <;> simp_all [Archi.ptr64]
  simp only [Bind.bind, Errors.bind, pure, res.OK.injEq] at hmake
  subst code
  cases vb <;> try { simp [Archi.ptr64] at hsem }
  rename_i n
  have hb' := make_longofint_correct si hb
  have hn := make_longconst_correct (ge := ge) (e := env) (le := lenv) (m := mem)
    (Wrd.repr 64 (Ctypes.sizeof ce ty))
  have hmul := eval_expr.eval_Ebinop _ _ _ _ _ _ hn hb'
    (by rfl : Cminor.eval_binop .Omull (.Vlong (Wrd.repr 64 (Ctypes.sizeof ce ty)))
      (.Vlong (cast_int_long si n)) mem =
      some (.Vlong (Wrd.mul (Wrd.repr 64 (Ctypes.sizeof ce ty)) (cast_int_long si n))))
  apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha hmul
  cases va <;> simp [Cminor.eval_binop, Val.subl, Archi.ptr64,
    ptrofs_of_int, cast_int_long, Ptrofs.of_ints, Ptrofs.of_intu, Ptrofs.of_int,
    Ptrofs.repr, Ptrofs.sub, Ptrofs.mul, Wrd.sub, Wrd.mul] at hsem ⊢
  all_goals try contradiction
  all_goals simpa only [ptrofsOfInt64Eq, reprUnsigned64Eq] using hsem

-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
private theorem make_sub_ptr_long_correct (ce : composite_env) {ty : type}
    {a b code : expr} {va vb v : val} {env lenv mem ge}
    (hmake : (do
      let sz ← Cshmgen.sizeof ce ty
      if Archi.ptr64 then
        OK (Ebinop .Osubl a (.Ebinop .Omull (make_longconst (Wrd.repr 64 sz)) b))
      else
        OK (Ebinop .Osub a (.Ebinop .Omul (make_intconst (Wrd.repr 32 sz))
          (.Eunop .Ointoflong b)))) = .OK code)
    (hsem : (match va, vb with
      | .Vptr b₁ ofs₁, .Vlong n₂ => some (.Vptr b₁
          (Ptrofs.sub ofs₁ (Ptrofs.mul (Ptrofs.repr (Ctypes.sizeof ce ty)) (Ptrofs.of_int64 n₂))))
      | .Vint n₁, .Vlong n₂ => if Archi.ptr64 then none else
          some (.Vint (Wrd.sub n₁ (Wrd.mul (Wrd.repr 32 (Ctypes.sizeof ce ty))
            (Wrd.repr 32 (Wrd.unsigned n₂)))))
      | .Vlong n₁, .Vlong n₂ => if Archi.ptr64 then
          some (.Vlong (Wrd.sub n₁ (Wrd.mul (Wrd.repr 64 (Ctypes.sizeof ce ty)) n₂))) else none
      | _, _ => none) = some v)
    (ha : eval_expr ge env lenv mem a va) (hb : eval_expr ge env lenv mem b vb) :
    eval_expr ge env lenv mem code v := by
  unfold Cshmgen.sizeof at hmake
  split at hmake <;> simp_all [Archi.ptr64]
  simp only [Bind.bind, Errors.bind, pure, res.OK.injEq] at hmake
  subst code
  cases vb <;> try { simp [Archi.ptr64] at hsem }
  rename_i n
  have hn := make_longconst_correct (ge := ge) (e := env) (le := lenv) (m := mem)
    (Wrd.repr 64 (Ctypes.sizeof ce ty))
  have hmul := eval_expr.eval_Ebinop _ _ _ _ _ _ hn hb
    (by rfl : Cminor.eval_binop .Omull (.Vlong (Wrd.repr 64 (Ctypes.sizeof ce ty)))
      (.Vlong n) mem = some (.Vlong (Wrd.mul (Wrd.repr 64 (Ctypes.sizeof ce ty)) n)))
  apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha hmul
  cases va <;> simp [Cminor.eval_binop, Val.subl, Archi.ptr64,
    Ptrofs.repr, Ptrofs.add, Ptrofs.sub, Ptrofs.mul, Wrd.add, Wrd.sub, Wrd.mul] at hsem ⊢
  all_goals try contradiction
  all_goals simpa only [ptrofsOfInt64Eq, reprUnsigned64Eq] using hsem

-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
private theorem repr64NeZero {z : Int} (hz : 0 < z) (hzmax : z ≤ Wrd.max_signed 64) :
    Wrd.repr 64 z ≠ (0 : I64) := by
  have hmax : Wrd.max_signed 64 = 9223372036854775807 := by
    decide
  rw [hmax] at hzmax
  have hzmod : z < 18446744073709551616 := by omega
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp [Wrd.repr, Int.emod_eq_of_lt (by omega) hzmod] at hnat
  omega

-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
private theorem repr64NeMone {z : Int} (hz : 0 < z) (hzmax : z ≤ Wrd.max_signed 64) :
    Wrd.repr 64 z ≠ (Wrd.mone : I64) := by
  have hmax : Wrd.max_signed 64 = 9223372036854775807 := by
    decide
  rw [hmax] at hzmax
  have hzmod : z < 18446744073709551616 := by omega
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp [Wrd.repr, Wrd.mone, Int.emod_eq_of_lt (by omega) hzmod,
    Int.max_eq_left (by omega)] at hnat
  omega

-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
private theorem make_sub_ptr_ptr_correct (ce : composite_env) {ty : type}
    {a b code : expr} {va vb v : val} {env lenv mem ge}
    (hmake : (do
      let sz ← Cshmgen.sizeof ce ty
      if Archi.ptr64 then
        OK (Ebinop .Odivl (.Ebinop .Osubl a b)
          (make_longconst (Wrd.repr 64 sz)))
      else
        OK (Ebinop .Odiv (.Ebinop .Osub a b)
          (make_intconst (Wrd.repr 32 sz)))) = .OK code)
    (hsem : (match va, vb with
      | .Vptr b₁ ofs₁, .Vptr b₂ ofs₂ =>
          if b₁ = b₂ then
            let sz := Ctypes.sizeof ce ty
            if decide (0 < sz) && decide (sz ≤ Ptrofs.max_signed) then
              some (Vptrofs (Wrd.divs (Ptrofs.sub ofs₁ ofs₂) (Ptrofs.repr sz)))
            else none
          else none
      | _, _ => none) = some v)
    (ha : eval_expr ge env lenv mem a va) (hb : eval_expr ge env lenv mem b vb) :
    eval_expr ge env lenv mem code v := by
  unfold Cshmgen.sizeof at hmake
  split at hmake
  · simp only [Archi.ptr64, if_true, Bind.bind, Errors.bind, pure, res.OK.injEq] at hmake
    subst code
    generalize hva : va = va' at ha hsem
    generalize hvb : vb = vb' at hb hsem
    cases va' <;> cases vb' <;> try { simp_all [Archi.ptr64] }
    rename_i b₁ ofs₁ b₂ ofs₂
    by_cases hbEq : b₁ = b₂
    · subst b₂
      simp only [if_true] at hsem
      split at hsem
      · rename_i hs
        have hsize : 0 < Ctypes.sizeof ce ty ∧ Ctypes.sizeof ce ty ≤ Ptrofs.max_signed := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using hs
        simp only [Option.some.injEq] at hsem
        have hsub : eval_expr ge env lenv mem (.Ebinop .Osubl a b)
            (.Vlong (Ptrofs.to_int64 (Ptrofs.sub ofs₁ ofs₂))) :=
          eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb (by
            simp [Cminor.eval_binop, Val.subl, Archi.ptr64])
        have hn := make_longconst_correct (ge := ge) (e := env) (le := lenv) (m := mem)
          (Wrd.repr 64 (Ctypes.sizeof ce ty))
        apply eval_expr.eval_Ebinop _ _ _ _ _ _ hsub hn
        have hn0 := repr64NeZero hsize.1 hsize.2
        have hnm := repr64NeMone hsize.1 hsize.2
        simp [Cminor.eval_binop, Val.divls, hn0, hnm, ptrofsToInt64Eq,
          Vptrofs, Ptrofs.repr, Ptrofs.sub, Wrd.sub] at hsem ⊢
        exact ⟨hn0, by simpa [Archi.ptr64, reprUnsigned64Eq] using hsem⟩
      · simp at hsem
    · simp [hbEq] at hsem
  · change (Error [.MSG "incomplete type"] >>= fun sz =>
      OK (Ebinop .Odivl (.Ebinop .Osubl a b)
        (make_longconst (Wrd.repr 64 sz)))) = .OK code at hmake
    cases hmake

-- Lean: `make_sub_correct` with one composite environment (the previous port's proof).
private theorem make_sub_correct_ce (ce : composite_env) :
    binary_constructor_correct (make_sub ce) (sem_sub ce) := by
  intro a ty₁ b ty₂ code va vb v env lenv mem ge hsem hmake ha hb
  unfold make_sub at hmake
  unfold sem_sub at hsem
  cases hc : classify_sub ty₁ ty₂ <;> rw [hc] at hmake hsem
  all_goals dsimp at hmake hsem
  · exact make_sub_ptr_int_correct ce (va := va) (vb := vb) hmake hsem ha hb
  · exact make_sub_ptr_ptr_correct ce (va := va) (vb := vb) hmake hsem ha hb
  · exact make_sub_ptr_long_correct ce (va := va) (vb := vb) hmake hsem ha hb
  · exact make_binarith_correct
      (fun _ x y => some (.Vint (Wrd.sub x y)))
      (fun _ x y => some (.Vlong (Wrd.sub x y)))
      (fun x y => some (.Vfloat (Float.sub x y)))
      (fun x y => some (.Vsingle (Float32.sub x y)))
      .Osub .Osub .Osubf .Osubfs .Osubl .Osubl
      (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) (by intros; rfl) hsem hmake ha hb

include LINK in
theorem make_sub_correct :
    binary_constructor_correct (make_sub cunit.prog_comp_env) (sem_sub prog.prog_comp_env) := by
  intro a tya b tyb c va vb v e le m ge hsem hmake ha hb
  exact make_sub_correct_ce _ hsem (make_sub_mono (linkorder_cenv LINK).1 hmake) ha hb

theorem make_mul_correct : binary_constructor_correct make_mul sem_mul := by
  unfold make_mul sem_mul
  apply make_binarith_correct
  all_goals intros <;> rfl

theorem make_div_correct : binary_constructor_correct make_div sem_div := by
  unfold make_div sem_div
  apply make_binarith_correct
  all_goals intros <;>
    simp [Cminor.eval_binop, Val.divs, Val.divu, Val.divf, Val.divfs, Val.divls, Val.divlu]

theorem make_mod_correct : binary_constructor_correct make_mod sem_mod := by
  unfold make_mod sem_mod
  apply make_binarith_int_correct
  all_goals intros <;>
    simp [Cminor.eval_binop, Val.mods, Val.modu, Val.modls, Val.modlu]

theorem make_and_correct : binary_constructor_correct make_and sem_and := by
  unfold make_and sem_and
  apply make_binarith_int_correct
  all_goals intros <;> rfl

theorem make_or_correct : binary_constructor_correct make_or sem_or := by
  unfold make_or sem_or
  apply make_binarith_int_correct
  all_goals intros <;> rfl

theorem make_xor_correct : binary_constructor_correct make_xor sem_xor := by
  unfold make_xor sem_xor
  apply make_binarith_int_correct
  all_goals intros <;> rfl

theorem small_shift_amount_1 (i : int64) :
    Int64.ltu i Int64.iwordsize = true →
    Int.ltu (Int64.loword i) Int64.iwordsize' = true
    ∧ Int64.unsigned i = Int.unsigned (Int64.loword i) := by
  intro h
  simp [Int64.ltu, Int64.iwordsize, Int64.iwordsize', Int64.zwordsize, Int64.loword, Int64.unsigned, Wrd.iwordsize,
    Int.ltu, Int.unsigned, Int.repr, Int64.repr, Wrd.ltu, Wrd.unsigned, Wrd.repr, Wrd.zwordsize,
    BitVec.toNat_ofInt] at h ⊢
  omega

theorem small_shift_amount_2 (i : int64) :
    Int64.ltu i (Int64.repr 32) = true →
    Int.ltu (Int64.loword i) Int.iwordsize = true := by
  intro h
  simp [Int64.ltu, Int64.loword, Int64.unsigned, Int.iwordsize, Int.zwordsize,
    Int.ltu, Int.unsigned, Int.repr, Int64.repr, Wrd.ltu, Wrd.unsigned, Wrd.repr, Wrd.zwordsize,
    Wrd.iwordsize, BitVec.toNat_ofInt] at h ⊢
  omega

theorem small_shift_amount_3 (i : int) :
    Int.ltu i Int64.iwordsize' = true →
    Int64.unsigned (Int64.repr (Int.unsigned i)) = Int.unsigned i := by
  intro h
  simp [Int64.iwordsize', Int64.zwordsize, Int64.unsigned,
    Int.ltu, Int.unsigned, Int.repr, Int64.repr, Wrd.ltu, Wrd.unsigned, Wrd.repr, Wrd.zwordsize,
    BitVec.toNat_ofInt] at h ⊢
  omega


-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
private theorem lowordLtu32OfLtu {n : I64}
    (h : Wrd.ltu n (Wrd.repr 64 32) = true) :
    Wrd.ltu (Int64.loword n) (Wrd.repr 32 32) = true := by
  simp [Wrd.ltu, Int64.loword, Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt] at h ⊢
  omega

-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
private theorem repr64UnsignedLowordEq {n : I64}
    (h : Wrd.ltu n (Wrd.repr 64 64) = true) :
    Wrd.repr 64 (Wrd.unsigned (Int64.loword n)) = n := by
  rw [Wrd.unsignedLowordOfLtu h, reprUnsigned64Eq]

set_option maxHeartbeats 800000 in
theorem make_shl_correct : shift_constructor_correct make_shl sem_shl := by
  intro a ty₁ b ty₂ code va vb v env lenv mem ge hsem hmake ha hb
  unfold make_shl at hmake
  unfold sem_shl sem_shift at hsem
  cases hc : classify_shift ty₁ ty₂ <;> rw [hc] at hmake hsem
  all_goals try simp only [res.OK.injEq] at hmake
  all_goals try { cases hmake }
  all_goals try { change Error _ = OK code at hmake; cases hmake }
  all_goals subst code
  · cases va <;> cases vb <;> simp_all
    rename_i sg n₁ n₂
    obtain ⟨hlt, hval⟩ := hsem
    have hlt' : Wrd.ltu n₂ (Wrd.repr 32 32) = true := by
      simpa [Wrd.iwordsize, Wrd.zwordsize] using hlt
    have hop : Cminor.eval_binop .Oshl (.Vint n₁) (.Vint n₂) mem =
        some (.Vint (Wrd.shl n₁ n₂)) := by
      simp only [Cminor.eval_binop, Val.shl, Val.shr, Val.shru, Val.shll, Val.shrl, Val.shrlu]
      split
      · rfl
      · exact absurd hlt' ‹_›
    exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb (hop.trans (congrArg some hval))
  · cases va <;> cases vb <;> simp_all
    rename_i sg n₁ n₂
    obtain ⟨hlt, hval⟩ := hsem
    have hlow := Wrd.lowordLtuWordsizeOfLtu hlt
    have heq := repr64UnsignedLowordEq hlt
    have hb' : eval_expr ge env lenv mem (.Eunop .Ointoflong b) (.Vint (Int64.loword n₂)) :=
      @eval_expr.eval_Eunop ge env lenv mem .Ointoflong b (.Vlong n₂)
        (.Vint (Int64.loword n₂)) hb (by rfl)
    have hop : Cminor.eval_binop .Oshll (.Vlong n₁) (.Vint (Int64.loword n₂)) mem =
        some (.Vlong (Wrd.shl n₁ n₂)) := by
      rw [Cminor.evalBinop_shll_of_ltu hlow, heq]
    exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb' (hop.trans (congrArg some hval))
  · cases va <;> cases vb <;> simp_all
    rename_i sg n₁ n₂
    obtain ⟨hlt, hval⟩ := hsem
    have hlow := lowordLtu32OfLtu hlt
    have hb' : eval_expr ge env lenv mem (.Eunop .Ointoflong b) (.Vint (Int64.loword n₂)) :=
      @eval_expr.eval_Eunop ge env lenv mem .Ointoflong b (.Vlong n₂)
        (.Vint (Int64.loword n₂)) hb (by rfl)
    have hop : Cminor.eval_binop .Oshl (.Vint n₁) (.Vint (Int64.loword n₂)) mem =
        some (.Vint (Wrd.shl n₁ (Int64.loword n₂))) := by
      simp only [Cminor.eval_binop, Val.shl, Val.shr, Val.shru, Val.shll, Val.shrl, Val.shrlu]
      split
      · rfl
      · exact absurd hlow ‹_›
    exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb' (hop.trans (congrArg some hval))
  · cases va <;> cases vb <;> simp_all
    rename_i sg n₁ n₂
    obtain ⟨hlt, hval⟩ := hsem
    have hop : Cminor.eval_binop .Oshll (.Vlong n₁) (.Vint n₂) mem =
        some (.Vlong (Wrd.shl n₁ (Wrd.repr 64 (Wrd.unsigned n₂)))) := by
      exact Cminor.evalBinop_shll_of_ltu hlt
    exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb (hop.trans (congrArg some hval))

theorem make_shr_correct : shift_constructor_correct make_shr sem_shr := by
  intro a ty₁ b ty₂ code va vb v env lenv mem ge hsem hmake ha hb
  unfold make_shr at hmake
  unfold sem_shr sem_shift at hsem
  cases hc : classify_shift ty₁ ty₂
  case shift_default => rw [hc] at hmake; cases hmake
  case shift_case_ii sg =>
    rw [hc] at hmake hsem
    cases sg
    · simp at hmake; subst code
      cases va <;> cases vb <;> simp_all
      rename_i n₁ n₂
      obtain ⟨hlt, hval⟩ := hsem
      have hlt' : Wrd.ltu n₂ (Wrd.repr 32 32) = true := by
        simpa [Wrd.iwordsize, Wrd.zwordsize] using hlt
      have hop : Cminor.eval_binop .Oshr (.Vint n₁) (.Vint n₂) mem =
          some (.Vint (Wrd.shr n₁ n₂)) := by
        simp only [Cminor.eval_binop, Val.shl, Val.shr, Val.shru, Val.shll, Val.shrl, Val.shrlu]
        split
        · rfl
        · exact absurd hlt' ‹_›
      exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb (hop.trans (congrArg some hval))

    · simp at hmake; subst code
      cases va <;> cases vb <;> simp_all
      rename_i n₁ n₂
      obtain ⟨hlt, hval⟩ := hsem
      have hlt' : Wrd.ltu n₂ (Wrd.repr 32 32) = true := by
        simpa [Wrd.iwordsize, Wrd.zwordsize] using hlt
      have hop : Cminor.eval_binop .Oshru (.Vint n₁) (.Vint n₂) mem =
          some (.Vint (Wrd.shru n₁ n₂)) := by
        simp only [Cminor.eval_binop, Val.shl, Val.shr, Val.shru, Val.shll, Val.shrl, Val.shrlu]
        split
        · rfl
        · exact absurd hlt' ‹_›
      exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb (hop.trans (congrArg some hval))
  case shift_case_ll sg =>
    rw [hc] at hmake hsem
    cases sg
    · simp at hmake; subst code
      cases va <;> cases vb <;> simp_all
      rename_i n₁ n₂
      obtain ⟨hlt, hval⟩ := hsem
      have hlow := Wrd.lowordLtuWordsizeOfLtu hlt
      have heq := repr64UnsignedLowordEq hlt
      have hb' : eval_expr ge env lenv mem (.Eunop .Ointoflong b) (.Vint (Int64.loword n₂)) :=
        @eval_expr.eval_Eunop ge env lenv mem .Ointoflong b (.Vlong n₂)
          (.Vint (Int64.loword n₂)) hb (by rfl)
      have hop : Cminor.eval_binop .Oshrl (.Vlong n₁) (.Vint (Int64.loword n₂)) mem =
          some (.Vlong (Wrd.shr n₁ n₂)) := by
        rw [Cminor.evalBinop_shrl_of_ltu hlow, heq]
      exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb' (hop.trans (congrArg some hval))
    · simp at hmake; subst code
      cases va <;> cases vb <;> simp_all
      rename_i n₁ n₂
      obtain ⟨hlt, hval⟩ := hsem
      have hlow := Wrd.lowordLtuWordsizeOfLtu hlt
      have heq := repr64UnsignedLowordEq hlt
      have hb' : eval_expr ge env lenv mem (.Eunop .Ointoflong b) (.Vint (Int64.loword n₂)) :=
        @eval_expr.eval_Eunop ge env lenv mem .Ointoflong b (.Vlong n₂)
          (.Vint (Int64.loword n₂)) hb (by rfl)
      have hop : Cminor.eval_binop .Oshrlu (.Vlong n₁) (.Vint (Int64.loword n₂)) mem =
          some (.Vlong (Wrd.shru n₁ n₂)) := by
        rw [Cminor.evalBinop_shrlu_of_ltu hlow, heq]
      exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb' (hop.trans (congrArg some hval))
  case shift_case_il sg =>
    rw [hc] at hmake hsem
    cases sg
    · simp at hmake; subst code
      cases va <;> cases vb <;> simp_all
      rename_i n₁ n₂
      obtain ⟨hlt, hval⟩ := hsem
      have hlow := lowordLtu32OfLtu hlt
      have hb' : eval_expr ge env lenv mem (.Eunop .Ointoflong b) (.Vint (Int64.loword n₂)) :=
        @eval_expr.eval_Eunop ge env lenv mem .Ointoflong b (.Vlong n₂)
          (.Vint (Int64.loword n₂)) hb (by rfl)
      have hop : Cminor.eval_binop .Oshr (.Vint n₁) (.Vint (Int64.loword n₂)) mem =
          some (.Vint (Wrd.shr n₁ (Int64.loword n₂))) := by
        simp only [Cminor.eval_binop, Val.shl, Val.shr, Val.shru, Val.shll, Val.shrl, Val.shrlu]
        split
        · rfl
        · exact absurd hlow ‹_›
      exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb' (hop.trans (congrArg some hval))
    · simp at hmake; subst code
      cases va <;> cases vb <;> simp_all
      rename_i n₁ n₂
      obtain ⟨hlt, hval⟩ := hsem
      have hlow := lowordLtu32OfLtu hlt
      have hb' : eval_expr ge env lenv mem (.Eunop .Ointoflong b) (.Vint (Int64.loword n₂)) :=
        @eval_expr.eval_Eunop ge env lenv mem .Ointoflong b (.Vlong n₂)
          (.Vint (Int64.loword n₂)) hb (by rfl)
      have hop : Cminor.eval_binop .Oshru (.Vint n₁) (.Vint (Int64.loword n₂)) mem =
          some (.Vint (Wrd.shru n₁ (Int64.loword n₂))) := by
        simp only [Cminor.eval_binop, Val.shl, Val.shr, Val.shru, Val.shll, Val.shrl, Val.shrlu]
        split
        · rfl
        · exact absurd hlow ‹_›
      exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb' (hop.trans (congrArg some hval))
  case shift_case_li sg =>
    rw [hc] at hmake hsem
    cases sg
    · simp at hmake; subst code
      cases va <;> cases vb <;> simp_all
      rename_i n₁ n₂
      obtain ⟨hlt, hval⟩ := hsem
      have hop : Cminor.eval_binop .Oshrl (.Vlong n₁) (.Vint n₂) mem =
          some (.Vlong (Wrd.shr n₁ (Wrd.repr 64 (Wrd.unsigned n₂)))) :=
        Cminor.evalBinop_shrl_of_ltu hlt
      exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb (hop.trans (congrArg some hval))
    · simp at hmake; subst code
      cases va <;> cases vb <;> simp_all
      rename_i n₁ n₂
      obtain ⟨hlt, hval⟩ := hsem
      have hop : Cminor.eval_binop .Oshrlu (.Vlong n₁) (.Vint n₂) mem =
          some (.Vlong (Wrd.shru n₁ (Wrd.repr 64 (Wrd.unsigned n₂)))) :=
        Cminor.evalBinop_shrlu_of_ltu hlt
      exact eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb (hop.trans (congrArg some hval))

theorem make_cmp_ptr_correct {cmp a b va vb v env lenv mem ge}
    (hsem : cmp_ptr mem cmp va vb = some v)
    (ha : eval_expr ge env lenv mem a va) (hb : eval_expr ge env lenv mem b vb) :
    eval_expr ge env lenv mem (make_cmp_ptr cmp a b) v := by
  apply eval_expr.eval_Ebinop _ _ _ _ _ _ ha hb
  simpa only [make_cmp_ptr, cmp_ptr, option_map_eq_map, Archi.ptr64, if_true, Cminor.eval_binop, Val.cmpu, Val.cmplu, Val.of_optbool] using hsem

theorem make_ptrofs_of_int_correct {a : expr} {i : I32} {si : signedness}
    {env lenv mem ge} (ha : eval_expr ge env lenv mem a (.Vint i)) :
    eval_expr ge env lenv mem (if Archi.ptr64 then make_longofint a si else a)
      (Vptrofs (ptrofs_of_int si i)) := by
  simp only [Archi.ptr64, if_true, Vptrofs]
  cases si
  · rw [ptrofsToInt64Eq]
    simpa [ptrofs_of_int, Ptrofs.of_ints, cast_int_long] using
      (make_longofint_correct .Signed ha)
  · rw [ptrofsToInt64Eq]
    simpa [ptrofs_of_int, Ptrofs.of_intu, Ptrofs.of_int, cast_int_long] using
      (make_longofint_correct .Unsigned ha)

theorem make_ptrofs_of_int64_correct {a : expr} {i : I64} {env lenv mem ge}
    (ha : eval_expr ge env lenv mem a (.Vlong i)) :
    eval_expr ge env lenv mem
      (if Archi.ptr64 then a else .Eunop .Ointoflong a)
      (Vptrofs (Ptrofs.of_int64 i)) := by
  simpa [Archi.ptr64, Vptrofs, Ptrofs.to_int64_of_int64] using ha

theorem make_cmp_correct (cmp : Comparison) :
    binary_constructor_correct (make_cmp cmp) (sem_cmp cmp) := by
  intro a ty₁ b ty₂ code va vb v env lenv mem ge hsem hmake ha hb
  unfold make_cmp at hmake
  unfold sem_cmp at hsem
  cases hc : classify_cmp ty₁ ty₂ <;> rw [hc] at hmake hsem
  · simp only [res.OK.injEq] at hmake
    subst code
    exact make_cmp_ptr_correct hsem ha hb
  · simp only [res.OK.injEq] at hmake
    subst code
    cases vb <;> simp_all [Archi.ptr64]
    exact make_cmp_ptr_correct hsem ha (make_ptrofs_of_int_correct hb)
  · simp only [res.OK.injEq] at hmake
    subst code
    cases va <;> simp_all [Archi.ptr64]
    exact make_cmp_ptr_correct hsem (make_ptrofs_of_int_correct ha) hb
  · simp only [res.OK.injEq] at hmake
    subst code
    cases vb <;> simp_all [Archi.ptr64]
    · exact make_cmp_ptr_correct hsem ha (make_ptrofs_of_int64_correct hb)
    · exact make_cmp_ptr_correct hsem ha hb
  · simp only [res.OK.injEq] at hmake
    subst code
    cases va <;> simp_all [Archi.ptr64]
    · exact make_cmp_ptr_correct hsem (make_ptrofs_of_int64_correct ha) hb
    · exact make_cmp_ptr_correct hsem ha hb
  · apply make_binarith_correct
      (fun sg x y => some (Val.of_bool (match sg with
        | .Signed => Wrd.cmp cmp x y | .Unsigned => Wrd.cmpu cmp x y)))
      (fun sg x y => some (Val.of_bool (match sg with
        | .Signed => Wrd.cmp cmp x y | .Unsigned => Wrd.cmpu cmp x y)))
      (fun x y => some (Val.of_bool (Float.cmp cmp x y)))
      (fun x y => some (Val.of_bool (Float32.cmp cmp x y)))
      (.Ocmp cmp) (.Ocmpu cmp) (.Ocmpf cmp) (.Ocmpfs cmp) (.Ocmpl cmp) (.Ocmplu cmp)
      (by intros; apply evalBinop_cmp_eq)
      (by intros; simp only [Csharpminor.eval_binop, Cminor.eval_binop, Val.cmpu, Val.of_optbool,
        Val.cmpu_bool, Int.cmpu]; cases Wrd.cmpu _ _ _ <;> rfl)
      (by intros; apply evalBinop_cmpl_eq)
      (by intros; first | rfl | (simp only [Csharpminor.eval_binop, Cminor.eval_binop]; try rfl))
      (by intros; apply evalBinop_cmpf_eq)
      (by intros; apply evalBinop_cmpfs_eq)
      hsem hmake ha hb

theorem transl_unop_correct {op : Cop.unary_operation} {a c : Csharpminor.expr}
    {ty : type} {va v : val}
    (hmake : transl_unop op a ty = .OK c)
    (hsem : sem_unary_operation op va ty m = some v)
    (ha : eval_expr ge e le m a va) : eval_expr ge e le m c v := by
  cases op with
  | Onotbool => exact make_notbool_correct hsem hmake ha
  | Onotint => exact make_notint_correct hsem hmake ha
  | Oneg => exact make_neg_correct hsem hmake ha
  | Oabsfloat => exact make_absfloat_correct hsem hmake ha

-- Lean: `transl_binop_correct` with one composite environment (the previous port's proof).
private theorem transl_binop_correct_ce (ce : composite_env) {op : Cop.binary_operation}
    {a b code : expr} {ty₁ ty₂ : type} {va vb v : val}
    (hmake : transl_binop ce op a ty₁ b ty₂ = .OK code)
    (hsem : sem_binary_operation ce op va ty₁ vb ty₂ m = some v)
    (ha : eval_expr ge e le m a va) (hb : eval_expr ge e le m b vb) :
    eval_expr ge e le m code v := by
  cases op <;> simp only [transl_binop, sem_binary_operation] at hmake hsem
  · exact make_add_correct_ce ce hsem hmake ha hb
  · exact make_sub_correct_ce ce hsem hmake ha hb
  · exact make_mul_correct hsem hmake ha hb
  · exact make_div_correct hsem hmake ha hb
  · exact make_mod_correct hsem hmake ha hb
  · exact make_and_correct hsem hmake ha hb
  · exact make_or_correct hsem hmake ha hb
  · exact make_xor_correct hsem hmake ha hb
  · exact make_shl_correct hsem hmake ha hb
  · exact make_shr_correct hsem hmake ha hb
  all_goals exact make_cmp_correct _ hsem hmake ha hb

include LINK in
theorem transl_binop_correct {op : Cop.binary_operation}
    {a b c : expr} {tya tyb : type} {va vb v : val}
    (hmake : transl_binop cunit.prog_comp_env op a tya b tyb = .OK c)
    (hsem : sem_binary_operation prog.prog_comp_env op va tya vb tyb m = some v)
    (ha : eval_expr ge e le m a va) (hb : eval_expr ge e le m b vb) :
    eval_expr ge e le m c v :=
  transl_binop_correct_ce _ (transl_binop_mono (linkorder_cenv LINK).1 hmake) hsem ha hb

theorem int_ltu_true (x : Int) (hx : 0 ≤ x ∧ x < Wrd.zwordsize 32) :
    Wrd.ltu (Wrd.repr 32 x) (Wrd.iwordsize 32) = true := by
  have hx32 : x < 32 := by simpa [Wrd.zwordsize] using hx.2
  have hxmod : x < 4294967296 := by omega
  simp [Wrd.ltu, Wrd.unsigned, Wrd.repr, Wrd.iwordsize, Wrd.zwordsize,
    BitVec.toNat_ofInt, Int.emod_eq_of_lt hx.1 hxmod, Int.max_eq_left hx.1, hx32]

theorem first_bit_range (sz : intsize) (pos width : Int)
    (hpos : 0 ≤ pos) (hwidth : 0 < width)
    (hbound : pos + width ≤ bitsize_carrier sz) :
    (0 ≤ first_bit sz pos width ∧ first_bit sz pos width < Wrd.zwordsize 32) ∧
    (0 ≤ Wrd.zwordsize 32 - first_bit sz pos width - width ∧
      Wrd.zwordsize 32 - first_bit sz pos width - width < Wrd.zwordsize 32) := by
  cases sz <;> simp [first_bit, Archi.big_endian, bitsize_carrier, Wrd.zwordsize] at * <;> omega

-- Lean: proof helper (a sub-case of the Rocq lemma that follows, previous port).
private theorem evalIntconst {ge : Csharpminor.genv}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem.mem} (n : I32) :
    eval_expr ge e le m (make_intconst n) (.Vint n) :=
  .eval_Econst _ _ rfl

theorem make_load_correct {ge : Csharpminor.genv} {addr code : expr}
    {ty : type} {bf : bitfield} {b : block} {ofs : Ptrofs} {v : val}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem.mem}
    (hmake : make_load addr ty bf = .OK code)
    (haddr : eval_expr ge e le m addr (.Vptr b ofs))
    (hderef : Clight.deref_loc ty m b ofs bf v) : eval_expr ge e le m code v := by
  cases hderef with
  | deref_loc_value chunk value hmode hload =>
      unfold make_load at hmake
      rw [hmode] at hmake
      cases hmake
      exact .eval_Eload _ _ _ _ haddr hload
  | deref_loc_reference hmode =>
      unfold make_load at hmake
      rw [hmode] at hmake
      cases hmake
      exact haddr
  | deref_loc_copy hmode =>
      unfold make_load at hmake
      rw [hmode] at hmake
      cases hmake
      exact haddr
  | deref_loc_bitfield sz sg pos width value hloadbf =>
      cases hloadbf with
      | load_bitfield_intro sz sg1 attr sg pos width mem address carrier
          hpos hwb hcarrier hsign hload =>
        obtain ⟨hwidth, hwidthBits⟩ := hwb
        unfold make_load make_extract_bitfield at hmake
        simp only [hpos, hwidth, hcarrier, decide_true, Bool.and_true, if_true,
          res.OK.injEq] at hmake
        subst code
        obtain ⟨hrange1, hrange2⟩ := first_bit_range sz pos width hpos hwidth hcarrier
        let amount1 := Wrd.repr 32 (Wrd.zwordsize 32 - first_bit sz pos width - width)
        let amount2 := Wrd.repr 32 (Wrd.zwordsize 32 - width)
        have hevalLoad : eval_expr ge e le m (.Eload (chunk_for_carrier sz) addr)
            (.Vint carrier) := .eval_Eload _ _ _ _ haddr hload
        have hevalShift : eval_expr ge e le m
            (.Ebinop .Oshl (.Eload (chunk_for_carrier sz) addr) (make_intconst amount1))
            (.Vint (Wrd.shl carrier amount1)) := by
          have hlt1 : Wrd.ltu amount1 (Wrd.repr 32 32) = true := by
            have hz : Wrd.zwordsize 32 = 32 := by decide
            have h := Wrd.intLtuTrue _ hrange2
            rw [hz] at h
            exact h
          apply eval_expr.eval_Ebinop _ _ _ _ _ _
            hevalLoad (evalIntconst amount1)
          simp [Cminor.eval_binop, Val.shl, show Int.ltu amount1 Int.iwordsize = true from hlt1]
        apply eval_expr.eval_Ebinop _ _ _ _ _ _
          hevalShift (evalIntconst amount2)
        have hamount2 : 0 ≤ Wrd.zwordsize 32 - width ∧
            Wrd.zwordsize 32 - width < Wrd.zwordsize 32 := by
          constructor <;> omega
        have hlt2 : Wrd.ltu amount2 (Wrd.repr 32 32) = true := by
          have hz : Wrd.zwordsize 32 = 32 := by decide
          have h := Wrd.intLtuTrue _ hamount2
          rw [hz] at h
          exact h
        have hcond : (decide (sz = .IBool) || decide (sg = .Unsigned)) =
            (sz == .IBool || sg == .Unsigned) := by
          cases sz <;> cases sg <;> rfl
        by_cases hu : sz == .IBool || sg == .Unsigned
        · have heq := (Wrd.unsignedBitfieldExtractByShifts
              (first_bit sz pos width) width carrier hrange1.1 hwidth (by omega)).symm
          simpa [Cminor.eval_binop, Val.shr, Val.shru, show Int.ltu amount2 Int.iwordsize = true from hlt2, bitfield_extract, hcond, hu,
            amount1, amount2] using congrArg (fun x => some (Vint x)) heq
        · have heq := (Wrd.signedBitfieldExtractByShifts
              (first_bit sz pos width) width carrier hrange1.1 hwidth (by omega)).symm
          simpa [Cminor.eval_binop, Val.shr, Val.shru, show Int.ltu amount2 Int.iwordsize = true from hlt2, bitfield_extract, hcond, hu,
            amount1, amount2] using congrArg (fun x => some (Vint x)) heq

theorem make_store_bitfield_correct {S : ExtSpec} {ge : Csharpminor.genv}
    {ce : composite_env} {f : Csharpminor.function}
    {sz : intsize} {sg : signedness} {pos width : Int}
    {dst src : expr} {ty : type} {k : Csharpminor.cont}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m m' : Mem.mem}
    {b : block} {ofs : Ptrofs} {value : val} {code : Csharpminor.stmt}
    (hdst : eval_expr ge e le m dst (.Vptr b ofs))
    (hsrc : eval_expr ge e le m src value)
    (hassign : Clight.assign_loc ce ty m b ofs (.Bits sz sg pos width) value m')
    (hmake : make_store_bitfield sz sg pos width dst src = .OK code) :
    Csharpminor.step ge S (.State f code k e le m) []
      (.State f .Sskip k e le m') := by
  cases hassign with
  | assign_loc_bitfield =>
      rename_i normalized hstoreBitfield
      cases hstoreBitfield with
      | store_bitfield_intro sz sg1 attr sg pos width mem address carrier inserted result
          hpos hwb hcarrier hsign hload hstore =>
        obtain ⟨hwidth, hwidthBits⟩ := hwb
        unfold make_store_bitfield at hmake
        simp only [hpos, hwidth, hcarrier, decide_true, Bool.and_true, if_true,
          res.OK.injEq] at hmake
        subst code
        let amount := Wrd.repr 32 (first_bit sz pos width)
        let mask := Wrd.shl (Wrd.repr 32 (Coqlib.two_p width - 1)) amount
        obtain ⟨hrange, hremaining⟩ :=
          first_bit_range sz pos width hpos hwidth hcarrier
        have hlt : Wrd.ltu amount (Wrd.repr 32 32) = true := by
          have h := Wrd.intLtuTrue _ hrange
          rw [show Wrd.repr 32 32 = Wrd.iwordsize 32 by rfl]
          exact h
        have hevalLoad : eval_expr ge e le m (.Eload (chunk_for_carrier sz) dst)
            (.Vint carrier) := .eval_Eload _ _ _ _ hdst hload
        have hevalShift : eval_expr ge e le m
            (.Ebinop .Oshl src (make_intconst amount))
            (.Vint (Wrd.shl inserted amount)) := by
          apply eval_expr.eval_Ebinop _ _ _ _ _ _ hsrc (evalIntconst amount)
          simp [Cminor.eval_binop, Val.shl, show Int.ltu _ Int.iwordsize = true from hlt]
        have hevalMask : eval_expr ge e le m (make_intconst mask) (.Vint mask) :=
          evalIntconst mask
        have hevalLeft : eval_expr ge e le m
            (.Ebinop .Oand
              (.Ebinop .Oshl src (make_intconst amount)) (make_intconst mask))
            (.Vint (Wrd.and (Wrd.shl inserted amount) mask)) :=
          .eval_Ebinop _ _ _ _ _ _ hevalShift hevalMask rfl
        have hevalNotMask : eval_expr ge e le m
            (make_intconst (Wrd.not mask)) (.Vint (Wrd.not mask)) := evalIntconst _
        have hevalRight : eval_expr ge e le m
            (.Ebinop .Oand (.Eload (chunk_for_carrier sz) dst)
              (make_intconst (Wrd.not mask)))
            (.Vint (Wrd.and carrier (Wrd.not mask))) :=
          .eval_Ebinop _ _ _ _ _ _ hevalLoad hevalNotMask rfl
        have hevalInserted : eval_expr ge e le m
            (.Ebinop .Oor
              (.Ebinop .Oand
                (.Ebinop .Oshl src (make_intconst amount)) (make_intconst mask))
              (.Ebinop .Oand (.Eload (chunk_for_carrier sz) dst)
                (make_intconst (Wrd.not mask))))
            (.Vint (Wrd.bitfield_insert (first_bit sz pos width) width carrier inserted)) := by
          apply eval_expr.eval_Ebinop _ _ _ _ _ _ hevalLeft hevalRight
          rw [Wrd.bitfieldInsertAlternative (first_bit sz pos width) width carrier inserted
            hrange.1 hwidth (by omega)]
          have h2p : Coqlib.two_p width = two_power_nat width.toNat := by
            rw [Coqlib.two_power_nat_two_p]; congr 1; omega
          simp only [mask, h2p]
          rfl
        exact step.step_store _ _ _ _ _ _ _ _ _ _ _
          hdst hevalInserted hstore

-- Lean: the Boolean `zdivides` of the alignment premises of `extcall_memcpy_sem` is Rocq's
-- divisibility.
private theorem zdivides_iff_dvd' {a b : Int} : zdivides a b = true ↔ (a ∣ b) := by
  simp only [zdivides, zmod, beq_iff_eq]
  exact ⟨Int.dvd_of_fmod_eq_zero, Int.fmod_eq_zero_of_dvd⟩

-- Lean: `make_memcpy_correct` with one composite environment (the previous port's proof).
private theorem make_memcpy_correct_ce {S : ExtSpec} {ge : Csharpminor.genv}
    {ce : composite_env} {f : Csharpminor.function}
    {dst src : expr} {ty : type} {k : Csharpminor.cont}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem.mem}
    {b : block} {ofs : Ptrofs} {v : val} {m' : Mem.mem} {s : stmt}
    (hdst : eval_expr ge e le m dst (Vptr b ofs))
    (hsrc : eval_expr ge e le m src v)
    (hassign : Clight.assign_loc ce ty m b ofs Full v m')
    (hmode : access_mode ty = By_copy)
    (hmake : make_memcpy ce dst src ty = OK s) :
    Csharpminor.step ge S (State f s k e le m) Events.E0 (State f Sskip k e le m') := by
  cases hassign with
  | assign_loc_value value chunk result hvalueMode hstore =>
      rw [hmode] at hvalueMode
      contradiction
  | assign_loc_copy bsrc osrc bytes result hcopyMode hsrcAlign hdstAlign
      hseparated hload hstore =>
      unfold make_memcpy Cshmgen.sizeof at hmake
      split at hmake
      next hsizeBound =>
        simp only [Bind.bind, Errors.bind, res.OK.injEq] at hmake
        subst s
        apply step.step_builtin (externalCallSpec := S) (ge := ge)
          f none (.EF_memcpy (Ctypes.sizeof ce ty) (alignof_blockcopy ce ty))
          [dst, src] k e le m [.Vptr b ofs, .Vptr bsrc osrc]
          [] .Vundef m'
        · exact .eval_Econs _ _ _ _ hdst (.eval_Econs _ _ _ _ hsrc .eval_Enil)
        · exact Events.extcall_memcpy_sem.extcall_memcpy_sem_intro
            b ofs bsrc osrc m bytes m'
            (alignof_blockcopy_1248 ce ty)
            (sizeof_pos ce ty)
            ((zdivides_iff_dvd').mpr
              (sizeof_alignof_blockcopy_compat ce ty))
            (fun h => (zdivides_iff_dvd').mpr (hsrcAlign h))
            (fun h => (zdivides_iff_dvd').mpr (hdstAlign h))
            hseparated hload hstore
      next htooLarge => contradiction

include LINK in
theorem make_memcpy_correct {S : ExtSpec} {ge : Csharpminor.genv} {f : Csharpminor.function}
    {dst src : expr} {ty : type} {k : Csharpminor.cont}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem.mem}
    {b : block} {ofs : Ptrofs} {v : val} {m' : Mem.mem} {s : stmt}
    (hdst : eval_expr ge e le m dst (Vptr b ofs))
    (hsrc : eval_expr ge e le m src v)
    (hassign : Clight.assign_loc prog.prog_comp_env ty m b ofs Full v m')
    (hmode : access_mode ty = By_copy)
    (hmake : make_memcpy cunit.prog_comp_env dst src ty = OK s) :
    Csharpminor.step ge S (State f s k e le m) Events.E0 (State f Sskip k e le m') :=
  make_memcpy_correct_ce hdst hsrc hassign hmode (make_memcpy_mono (linkorder_cenv LINK).1 hmake)

-- Lean: `make_store_correct` with one composite environment (the previous port's proof).
private theorem make_store_correct_ce {S : ExtSpec} {ge : Csharpminor.genv}
    {ce : composite_env} {f : Csharpminor.function}
    {addr rhs : expr} {ty : type} {bf : bitfield} {k : Csharpminor.cont}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m m' : Mem.mem}
    {b : block} {ofs : Ptrofs} {value : val} {code : Csharpminor.stmt}
    (hmake : make_store ce addr ty bf rhs = .OK code)
    (haddr : eval_expr ge e le m addr (.Vptr b ofs))
    (hrhs : eval_expr ge e le m rhs value)
    (hassign : Clight.assign_loc ce ty m b ofs bf value m') :
    Csharpminor.step ge S (.State f code k e le m) []
      (.State f .Sskip k e le m') := by
  cases hassign with
  | assign_loc_value value chunk result hmode hstore =>
      unfold make_store at hmake
      rw [hmode] at hmake
      cases hmake
      exact .step_store _ _ _ _ _ _ _ _ _ _ _ haddr hrhs hstore
  | assign_loc_copy source sourceOfs bytes result hmode hsrcAlign hdstAlign
      hseparated hload hstore =>
      unfold make_store at hmake
      rw [hmode] at hmake
      exact make_memcpy_correct_ce haddr hrhs
        (.assign_loc_copy source sourceOfs bytes m' hmode hsrcAlign hdstAlign
          hseparated hload hstore) hmode hmake
  | assign_loc_bitfield sz sg pos width stored result normalized hbitfield =>
      exact make_store_bitfield_correct (ce := ce) haddr hrhs
        (.assign_loc_bitfield (ce := ce) sz sg pos width value m' normalized hbitfield) hmake

include LINK in
theorem make_store_correct {S : ExtSpec} {ge : Csharpminor.genv} {f : Csharpminor.function}
    {addr rhs : expr} {ty : type} {bf : bitfield} {k : Csharpminor.cont}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m m' : Mem.mem}
    {b : block} {ofs : Ptrofs} {v : val} {code : Csharpminor.stmt}
    (hmake : make_store cunit.prog_comp_env addr ty bf rhs = .OK code)
    (haddr : eval_expr ge e le m addr (.Vptr b ofs))
    (hrhs : eval_expr ge e le m rhs v)
    (hassign : Clight.assign_loc prog.prog_comp_env ty m b ofs bf v m') :
    Csharpminor.step ge S (.State f code k e le m) []
      (.State f .Sskip k e le m') :=
  make_store_correct_ce (make_store_mono (linkorder_cenv LINK).1 hmake) haddr hrhs hassign

theorem make_normalization_correct {ge : Csharpminor.genv}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem.mem}
    {a : expr} {v : val} {ty : type}
    (heval : eval_expr ge e le m a v) (hwt : Ctyping.wt_val v ty) :
    eval_expr ge e le m (make_normalization ty a) v := by
  cases hwt with
  | @wt_val_int n sz sg attr hfit =>
      cases sz with
      | IBool =>
          simp only [Ctyping.wt_int] at hfit
          cases sg <;> simp only [make_normalization]
          all_goals rcases hfit with rfl | rfl <;>
            exact eval_expr.eval_Eunop _ _ _ _ heval rfl
      | I8 =>
          cases sg with
          | Signed =>
              apply eval_expr.eval_Eunop _ _ _ _ heval
              simpa [Cminor.eval_unop, Val.sign_ext, Ctyping.wt_int] using hfit
          | Unsigned =>
              apply eval_expr.eval_Eunop _ _ _ _ heval
              simpa [Cminor.eval_unop, Val.zero_ext, Ctyping.wt_int] using hfit
      | I16 =>
          cases sg with
          | Signed =>
              apply eval_expr.eval_Eunop _ _ _ _ heval
              simpa [Cminor.eval_unop, Val.sign_ext, Ctyping.wt_int] using hfit
          | Unsigned =>
              apply eval_expr.eval_Eunop _ _ _ _ heval
              simpa [Cminor.eval_unop, Val.zero_ext, Ctyping.wt_int] using hfit
      | I32 => exact heval
  | @wt_val_ptr_int b ofs sg attr hptr => exact heval
  | @wt_val_long n sg attr => exact heval
  | @wt_val_ptr_long b ofs sg attr hptr => exact heval
  | @wt_val_float n attr => exact heval
  | @wt_val_single n attr => exact heval
  | @wt_val_pointer b ofs pointee attr => exact heval
  | @wt_val_int_pointer n pointee attr hptr => exact heval
  | @wt_val_long_pointer n pointee attr hptr => exact heval
  | @wt_val_array b ofs element count attr => exact heval
  | @wt_val_function b ofs args result cc => exact heval
  | @wt_val_struct b ofs id attr => exact heval
  | @wt_val_union b ofs id attr => exact heval
  | @wt_val_undef ty =>
      cases ty <;> simp [make_normalization]
      case Tint sz sg attr =>
        cases sz <;> cases sg <;> simp [make_normalization]
        all_goals first | exact heval |
          exact eval_expr.eval_Eunop _ _ _ _ heval rfl
      all_goals exact heval
  | @wt_val_void value => exact heval

end CONSTRUCTORS

/-! # Basic preservation invariants -/

section CORRECTNESS

variable {prog : Clight.program} {tprog : Csharpminor.program}
variable (TRANSL : match_prog prog tprog)

local notation "ge" => Clight.globalenv prog
local notation "tge" => Globalenvs.Genv.globalenv tprog

include TRANSL in
theorem symbols_preserved :
    ∀ s, Globalenvs.Genv.find_symbol tge s = Globalenvs.Genv.find_symbol (ge).genv_genv s :=
  fun s => Globalenvs.Genv.find_symbol_match TRANSL s

include TRANSL in
theorem senv_preserved :
    Globalenvs.Senv.equiv (Globalenvs.Genv.to_senv (ge).genv_genv) (Globalenvs.Genv.to_senv tge) :=
  Globalenvs.Genv.senv_match TRANSL

-- Lean: `senv_preserved` as the equality of the port's symbol environments (the previous port's
-- statement, used by `transl_program_correct`).
include TRANSL in
private theorem senv_preserved_eq :
    Globalenvs.Genv.to_senv tge = Globalenvs.Genv.to_senv (ge).genv_genv :=
  match_prog_senv_eq TRANSL

include TRANSL in
theorem function_ptr_translated :
    ∀ v f,
    Globalenvs.Genv.find_funct_ptr (ge).genv_genv v = some f →
    ∃ cu tf, Globalenvs.Genv.find_funct_ptr tge v = some tf ∧ match_fundef cu f tf ∧ linkorder cu prog :=
  fun v f h => Globalenvs.Genv.find_funct_ptr_match TRANSL v f h

include TRANSL in
theorem functions_translated :
    ∀ v f,
    Globalenvs.Genv.find_funct (ge).genv_genv v = some f →
    ∃ cu tf, Globalenvs.Genv.find_funct tge v = some tf ∧ match_fundef cu f tf ∧ linkorder cu prog :=
  fun v f h => Globalenvs.Genv.find_funct_match TRANSL v f h

/-! # Matching between environments -/

/-! In this section, we define a matching relation between
  a Clight local environment and a Csharpminor local environment. -/

-- Lean: `match_env` takes the source program explicitly (Rocq: the section's `ge`).
structure match_env (prog : Clight.program) (e : Clight.env) (te : Csharpminor.env) : Prop where
  mk_match_env ::
  me_local :
    ∀ id b ty,
    (e ! id) = some (b, ty) → (te ! id) = some (b, Ctypes.sizeof (Clight.globalenv prog) ty)
  me_local_inv :
    ∀ id b sz,
    (te ! id) = some (b, sz) → ∃ ty, (e ! id) = some (b, ty)

theorem match_env_globals :
    ∀ e te id,
    match_env prog e te →
    (e ! id) = none →
    (te ! id) = none := by
  intro e te id h he
  cases ht : (te ! id) with
  | none => rfl
  | some bsz =>
      obtain ⟨b, sz⟩ := bsz
      obtain ⟨ty, hty⟩ := h.me_local_inv id b sz ht
      rw [he] at hty; cases hty

theorem match_env_same_blocks :
    ∀ e te,
    match_env prog e te →
    blocks_of_env te = Clight.blocks_of_env ge e := by
  intro e te h
  let R := fun (x : block × type) (y : block × Int) =>
    y.1 = x.1 ∧ y.2 = Ctypes.sizeof (Clight.globalenv prog) x.2
  have H0 : list_forall2
      (fun i_x i_y => i_x.1 = i_y.1 ∧ R i_x.2 i_y.2)
      (PTree.elements e) (PTree.elements te) := by
    apply PTree.elements_canonical_order
    · intro id x GET
      obtain ⟨b, ty⟩ := x
      exact ⟨(b, Ctypes.sizeof (Clight.globalenv prog) ty), h.me_local id b ty GET, rfl, rfl⟩
    · intro id y GET
      obtain ⟨b, sz⟩ := y
      obtain ⟨ty, EQ⟩ := h.me_local_inv id b sz GET
      have EQ1 := h.me_local id b ty EQ
      rw [GET] at EQ1
      cases EQ1
      exact ⟨(b, ty), EQ, rfl, rfl⟩
  unfold blocks_of_env Clight.blocks_of_env
  generalize PTree.elements e = l1 at H0 ⊢
  generalize PTree.elements te = l2 at H0 ⊢
  induction H0 with
  | list_forall2_nil => rfl
  | list_forall2_cons a1 al b1 bl hab _ ih =>
      obtain ⟨id1, blk1, ty1⟩ := a1
      obtain ⟨id2, blk2, sz2⟩ := b1
      obtain ⟨_, B, C⟩ := hab
      simp only at B C
      simp only [List.map_cons, block_of_binding, Clight.block_of_binding, ih, B, C]

theorem match_env_free_blocks :
    ∀ e te m m',
    match_env prog e te →
    Mem.free_list m (Clight.blocks_of_env ge e) = some m' →
    Mem.free_list m (blocks_of_env te) = some m' := by
  intro e te m m' h hf
  rw [match_env_same_blocks e te h]; exact hf

theorem match_env_empty :
    match_env prog Clight.empty_env Csharpminor.empty_env := by
  constructor
  · intro id b ty h; simp [Clight.empty_env, PTree.gempty] at h
  · intro id b sz h; simp [Csharpminor.empty_env, PTree.gempty] at h

-- Lean: `get` at the unused key `0` (Rocq's `positive` has no such key).
private theorem ptree_get_zero {A : Type} (m : PTree A) : (m ! 0) = none := by
  cases m <;> simp [PTree.get]


/-! The following lemmas establish the `match_env` invariant at
  the beginning of a function invocation, after allocation of
  local variables and initialization of the parameters. -/

-- Lean: `match_env_alloc_variables` for the program's own composite environment (the previous
-- port's proof).
theorem match_env_alloc_variables :
    ∀ cunit, linkorder cunit prog →
    ∀ e1 m1 vars e2 m2, Clight.alloc_variables ge e1 m1 vars e2 m2 →
    ∀ tvars te1,
    mmap (transl_var cunit.prog_comp_env) vars = OK tvars →
    match_env prog e1 te1 →
    ∃ te2,
    Csharpminor.alloc_variables te1 m1 tvars te2 m2
    ∧ match_env prog e2 te2 := by
  intro cunit LINK e1 m1 vars e2 m2 ha
  induction ha with
  | alloc_variables_nil e m =>
      intro tvars te1 hv hm
      simp only [mmap] at hv; cases hv
      exact ⟨te1, .alloc_variables_nil _ _, hm⟩
  | alloc_variables_cons e m id ty vars m1 b1 m2 e2 halloc _ ih =>
      intro tvars te1 hv hm
      simp only [mmap] at hv
      cases htv : transl_var cunit.prog_comp_env (id, ty) with
      | Error msg => rw [htv] at hv; cases hv
      | OK tv =>
        rw [htv] at hv
        cases hrest : mmap (transl_var cunit.prog_comp_env) vars with
        | Error msg => rw [hrest] at hv; cases hv
        | OK tvars' =>
          rw [hrest] at hv
          cases hv
          unfold transl_var at htv
          cases hs : Cshmgen.sizeof cunit.prog_comp_env ty with
          | Error msg => rw [hs] at htv; cases htv
          | OK sz =>
            rw [hs] at htv
            cases htv
            have SZ := transl_sizeof cunit prog ty sz LINK hs
            subst SZ
            obtain ⟨te2, ALLOC, MENV⟩ := ih tvars'
              (PTree.set id (b1, Ctypes.sizeof (Clight.globalenv prog) ty) te1) hrest
              ⟨fun id0 b ty0 h0 => by
                  by_cases hid : id0 = id
                  · subst hid
                    rcases Nat.eq_zero_or_pos id0 with hz | hpos
                    · subst hz; rw [ptree_get_zero] at h0; cases h0
                    · rw [PTree.gss id0 hpos] at h0; cases h0
                      exact PTree.gss id0 hpos _ te1
                  · rw [PTree.gso id0 id _ e hid] at h0
                    rw [PTree.gso id0 id _ te1 hid]
                    exact hm.me_local id0 b ty0 h0,
               fun id0 b sz0 h0 => by
                  by_cases hid : id0 = id
                  · subst hid
                    rcases Nat.eq_zero_or_pos id0 with hz | hpos
                    · subst hz; rw [ptree_get_zero] at h0; cases h0
                    · rw [PTree.gss id0 hpos] at h0; cases h0
                      exact ⟨ty, PTree.gss id0 hpos _ e⟩
                  · rw [PTree.gso id0 id _ te1 hid] at h0
                    rw [PTree.gso id0 id _ e hid]
                    exact hm.me_local_inv id0 b sz0 h0⟩
            exact ⟨te2, .alloc_variables_cons _ _ _ _ _ _ _ _ _ halloc ALLOC, MENV⟩

theorem create_undef_temps_match :
    ∀ temps,
    create_undef_temps (List.map Prod.fst temps) = Clight.create_undef_temps temps := by
  intro temps
  induction temps with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨id, ty⟩; simp [create_undef_temps,
      Clight.create_undef_temps, ih]

theorem bind_parameter_temps_match :
    ∀ vars vals le1 le2,
    Clight.bind_parameter_temps vars vals le1 = some le2 →
    bind_parameters (List.map Prod.fst vars) vals le1 = some le2 := by
  intro vars
  induction vars with
  | nil => intro vals le1 le2 h; cases vals <;> simpa [Clight.bind_parameter_temps,
      bind_parameters] using h
  | cons hd vars ih =>
      intro vals le1 le2 h
      rcases hd with ⟨id, ty⟩
      cases vals with
      | nil => simp [Clight.bind_parameter_temps] at h
      | cons v vals =>
          apply ih
          simpa [Clight.bind_parameter_temps, bind_parameters] using h

theorem transl_vars_names :
    ∀ ce vars tvars,
    mmap (transl_var ce) vars = OK tvars →
    List.map Prod.fst tvars = Clight.var_names vars := by
  intro ce vars
  induction vars with
  | nil => intro tvars h; simp only [mmap] at h; cases h; rfl
  | cons hd vars ih =>
      intro tvars h
      rcases hd with ⟨id, ty⟩
      simp only [mmap] at h
      cases hv : transl_var ce (id, ty) with
      | Error msg => rw [hv] at h; cases h
      | OK tv =>
        rw [hv] at h
        cases ht : mmap (transl_var ce) vars with
        | Error msg => rw [ht] at h; cases h
        | OK rest =>
          rw [ht] at h
          cases h
          unfold transl_var at hv
          cases hs : Cshmgen.sizeof ce ty with
          | Error msg => rw [hs] at hv; cases hv
          | OK sz =>
            rw [hs] at hv
            cases hv
            simp [Clight.var_names, ih rest ht]

/-! # Proof of semantic preservation -/

/-! ## Semantic preservation for expressions -/

/-! The proof of semantic preservation for the translation of expressions
  relies on simulation diagrams of the following form:
<<
         e, le, m, a ------------------- te, le, m, ta
            |                                |
            |                                |
            |                                |
            v                                v
         e, le, m, v ------------------- te, le, m, v
>>
  Left: evaluation of r-value expression `a` in Clight.
  Right: evaluation of its translation `ta` in Csharpminor.
  Top (precondition): matching between environments `e`, `te`,
    plus well-typedness of expression `a`.
  Bottom (postcondition): the result values `v`
    are identical in both evaluations.

  We state these diagrams as the following properties, parameterized
  by the Clight evaluation. -/

section EXPR

variable {cunit : Clight.program}
variable (LINK : linkorder cunit prog)
variable {e : Clight.env} {le : Clight.temp_env} {m : Mem.mem} {te : Csharpminor.env}
variable (MENV : match_env prog e te)

-- Lean: `transl_expr_lvalue` for the program's own composite environment (the proof of the
-- previous port); `transl_expr_lvalue` below follows by monotonicity.
private theorem transl_expr_lvalue_prog :
    ∀ {a loc ofs bf ta},
    Clight.eval_lvalue ge e le m a loc ofs bf →
    transl_expr prog.prog_comp_env a = OK ta →
    ∃ tb, transl_lvalue prog.prog_comp_env a = OK (tb, bf)
          ∧ make_load tb (typeof a) bf = OK ta := by
  intro a loc ofs bf ta heval htr

  cases heval with
  | eval_Evar_local id l ty hlocal =>
      exact ⟨.Eaddrof id, rfl, htr⟩
  | eval_Evar_global id l ty hlocal hsymbol =>
      exact ⟨.Eaddrof id, rfl, htr⟩
  | eval_Ederef a ty l ofs ha =>
      simp only [transl_expr] at htr
      cases hb : transl_expr prog.prog_comp_env a with
      | Error msg => rw [hb] at htr; contradiction
      | OK tb =>
          rw [hb] at htr
          change make_load tb ty Full = .OK ta at htr
          refine ⟨tb, ?_, htr⟩
          simp only [transl_lvalue]
          rw [hb]
          rfl
  | eval_Efield_struct a fld ty l ofs id co att delta bf ha hty hco hoff =>
      simp only [transl_expr] at htr
      cases hb : transl_expr prog.prog_comp_env a with
      | Error msg => rw [hb] at htr; contradiction
      | OK tb =>
          rw [hb] at htr
          change Errors.bind (make_field_access prog.prog_comp_env a.typeof fld tb)
            (fun x => make_load x.1 ty x.2) = .OK ta at htr
          cases hfa : make_field_access prog.prog_comp_env a.typeof fld tb with
          | Error msg => rw [hfa] at htr; contradiction
          | OK addrBf =>
              rw [hfa] at htr
              rcases addrBf with ⟨addr, bf'⟩
              have hfabf : bf' = bf := by
                have hco' : prog.prog_comp_env.get id = some co := hco
                have hoff' : field_offset prog.prog_comp_env fld co.co_members =
                    .OK (delta, bf) := hoff
                have hexpected : ∃ expected,
                    make_field_access prog.prog_comp_env a.typeof fld tb = .OK (expected, bf) := by
                  let expected := if Archi.ptr64 then
                    Ebinop .Oaddl tb (make_longconst (Wrd.repr 64 delta))
                  else Ebinop .Oadd tb (make_intconst (Wrd.repr 32 delta))
                  refine ⟨expected, ?_⟩
                  simp only [make_field_access]
                  rw [hty]
                  simp only
                  rw [hco']
                  change Errors.bind (field_offset prog.prog_comp_env fld co.co_members)
                    (fun x => .OK
                      (if Archi.ptr64 then
                        Ebinop .Oaddl tb (make_longconst (Wrd.repr 64 x.1))
                       else Ebinop .Oadd tb (make_intconst (Wrd.repr 32 x.1)),
                       x.2)) = .OK (expected, bf)
                  rw [hoff']
                  rfl
                obtain ⟨expected, hexpected⟩ := hexpected
                exact congrArg Prod.snd (res.OK.inj (hfa.symm.trans hexpected))
              subst bf'
              refine ⟨addr, ?_, htr⟩
              simp only [transl_lvalue, hb]
              change make_field_access prog.prog_comp_env a.typeof fld tb = .OK (addr, bf)
              exact hfa
  | eval_Efield_union a fld ty l ofs id co att delta bf ha hty hco hoff =>
      simp only [transl_expr] at htr
      cases hb : transl_expr prog.prog_comp_env a with
      | Error msg => rw [hb] at htr; contradiction
      | OK tb =>
          rw [hb] at htr
          change Errors.bind (make_field_access prog.prog_comp_env a.typeof fld tb)
            (fun x => make_load x.1 ty x.2) = .OK ta at htr
          cases hfa : make_field_access prog.prog_comp_env a.typeof fld tb with
          | Error msg => rw [hfa] at htr; contradiction
          | OK addrBf =>
              rw [hfa] at htr
              rcases addrBf with ⟨addr, bf'⟩
              have hfabf : bf' = bf := by
                have hco' : prog.prog_comp_env.get id = some co := hco
                have hoff' : union_field_offset prog.prog_comp_env fld co.co_members =
                    .OK (delta, bf) := hoff
                have hexpected : ∃ expected,
                    make_field_access prog.prog_comp_env a.typeof fld tb = .OK (expected, bf) := by
                  let expected := if Archi.ptr64 then
                    Ebinop .Oaddl tb (make_longconst (Wrd.repr 64 delta))
                  else Ebinop .Oadd tb (make_intconst (Wrd.repr 32 delta))
                  refine ⟨expected, ?_⟩
                  simp only [make_field_access]
                  rw [hty]
                  simp only
                  rw [hco']
                  change Errors.bind (union_field_offset prog.prog_comp_env fld co.co_members)
                    (fun x => .OK
                      (if Archi.ptr64 then
                        Ebinop .Oaddl tb (make_longconst (Wrd.repr 64 x.1))
                       else Ebinop .Oadd tb (make_intconst (Wrd.repr 32 x.1)),
                       x.2)) = .OK (expected, bf)
                  rw [hoff']
                  rfl
                obtain ⟨expected, hexpected⟩ := hexpected
                exact congrArg Prod.snd (res.OK.inj (hfa.symm.trans hexpected))
              subst bf'
              refine ⟨addr, ?_, htr⟩
              simp only [transl_lvalue, hb]
              change make_field_access prog.prog_comp_env a.typeof fld tb = .OK (addr, bf)
              exact hfa

-- Lean: an expression in lvalue position that translates has a translation as an lvalue.
private theorem transl_lvalue_of_expr {ce : composite_env} {a loc ofs bf ta}
    (heval : Clight.eval_lvalue ge e le m a loc ofs bf) (htr : transl_expr ce a = OK ta) :
    ∃ r, transl_lvalue ce a = OK r ∧ make_load r.1 (typeof a) r.2 = OK ta := by
  cases heval with
  | eval_Evar_local id l ty _ => exact ⟨_, rfl, htr⟩
  | eval_Evar_global id l ty _ _ => exact ⟨_, rfl, htr⟩
  | eval_Ederef a ty l ofs _ =>
    simp only [transl_expr] at htr
    obtain ⟨tb, h1, h2⟩ := bind_inversion _ _ _ htr
    exact ⟨(tb, Full), by simp only [transl_lvalue, h1]; rfl, h2⟩
  | eval_Efield_struct a i ty l ofs id co att delta bf _ _ _ _ =>
    simp only [transl_expr] at htr
    obtain ⟨tb, h1, h2⟩ := bind_inversion _ _ _ htr
    obtain ⟨r, h3, h4⟩ := bind_inversion _ _ _ h2
    obtain ⟨addr, bf'⟩ := r
    exact ⟨(addr, bf'), by simp only [transl_lvalue, h1]; exact h3, h4⟩
  | eval_Efield_union a i ty l ofs id co att delta bf _ _ _ _ =>
    simp only [transl_expr] at htr
    obtain ⟨tb, h1, h2⟩ := bind_inversion _ _ _ htr
    obtain ⟨r, h3, h4⟩ := bind_inversion _ _ _ h2
    obtain ⟨addr, bf'⟩ := r
    exact ⟨(addr, bf'), by simp only [transl_lvalue, h1]; exact h3, h4⟩

include LINK in
theorem transl_expr_lvalue :
    ∀ a loc ofs bf ta,
    Clight.eval_lvalue ge e le m a loc ofs bf →
    transl_expr cunit.prog_comp_env a = OK ta →
    ∃ tb, transl_lvalue cunit.prog_comp_env a = OK (tb, bf)
          ∧ make_load tb (typeof a) bf = OK ta := by
  intro a loc ofs bf ta heval htr
  obtain ⟨EXT, CONS⟩ := linkorder_cenv LINK
  obtain ⟨tb, h1, h2⟩ :=
    transl_expr_lvalue_prog heval ((transl_expr_lvalue_mono EXT CONS a).1 _ htr)
  obtain ⟨r, h3, _⟩ := transl_lvalue_of_expr heval htr
  have h4 := (transl_expr_lvalue_mono EXT CONS a).2 _ h3
  rw [h1] at h4
  cases h4
  exact ⟨tb, h3, h2⟩

-- Lean: the mutual induction of `transl_expr_lvalue_correct` (Rocq: `eval_expr_lvalue_ind`),
-- as two structurally recursive theorems.
mutual

private theorem transl_expr_correct_aux {p : Clight.program} {tp : Csharpminor.program}
    (hprog : match_prog p tp) {e : Clight.env} {le : Clight.temp_env}
    {m : Mem.mem} {te : Csharpminor.env} (henv : match_env p e te)
    {a : Clight.expr} {v : val}
    (heval : Clight.eval_expr (Clight.globalenv p) e le m a v)
    {ta : Csharpminor.expr} (htr : transl_expr p.prog_comp_env a = .OK ta) :
    eval_expr (Globalenvs.Genv.globalenv tp) te le m ta v := by
  cases heval with
  | eval_Econst_int n ty =>
      simp [transl_expr] at htr
      subst ta
      exact make_intconst_correct n
  | eval_Econst_float n ty =>
      simp [transl_expr] at htr
      subst ta
      exact make_floatconst_correct n
  | eval_Econst_single n ty =>
      simp [transl_expr] at htr
      subst ta
      exact make_singleconst_correct n
  | eval_Econst_long n ty =>
      simp [transl_expr] at htr
      subst ta
      exact make_longconst_correct n
  | eval_Etempvar id ty v hget =>
      simp [transl_expr] at htr
      subst ta
      exact .eval_Evar _ _ hget
  | eval_Eaddrof a ty loc ofs hlval =>
      simp only [transl_expr] at htr
      cases hl : transl_lvalue p.prog_comp_env a with
      | Error msg => rw [hl] at htr; contradiction
      | OK pair =>
          rw [hl] at htr
          rcases pair with ⟨tb, bf'⟩
          obtain ⟨hbf, hevalTarget⟩ := transl_lvalue_correct_aux hprog henv hlval hl
          have : bf' = Full := hbf.symm
          subst bf'
          change OK tb = .OK ta at htr
          cases htr
          exact hevalTarget
  | eval_Eunop op a ty v1 v ha hsem =>
      simp only [transl_expr] at htr
      cases ht : transl_expr p.prog_comp_env a with
      | Error msg => rw [ht] at htr; contradiction
      | OK tb =>
          rw [ht] at htr
          simp only [Bind.bind, Errors.bind] at htr
          exact transl_unop_correct htr hsem (transl_expr_correct_aux hprog henv ha ht)
  | eval_Ebinop op a1 a2 ty v1 v2 v ha1 ha2 hsem =>
      simp only [transl_expr] at htr
      cases ht1 : transl_expr p.prog_comp_env a1 with
      | Error msg => rw [ht1] at htr; contradiction
      | OK ta1 =>
          rw [ht1] at htr
          cases ht2 : transl_expr p.prog_comp_env a2 with
          | Error msg => rw [ht2] at htr; contradiction
          | OK ta2 =>
              rw [ht2] at htr
              simp only [Bind.bind, Errors.bind] at htr
              exact transl_binop_correct_ce p.prog_comp_env htr hsem
                (transl_expr_correct_aux hprog henv ha1 ht1)
                (transl_expr_correct_aux hprog henv ha2 ht2)
  | eval_Ecast a ty v1 v ha hsem =>
      simp only [transl_expr] at htr
      cases ht : transl_expr p.prog_comp_env a with
      | Error msg => rw [ht] at htr; contradiction
      | OK tb =>
          rw [ht] at htr
          simp only [Bind.bind, Errors.bind] at htr
          exact make_cast_correct htr (transl_expr_correct_aux hprog henv ha ht) hsem
  | eval_Esizeof ty1 ty =>
      simp only [transl_expr] at htr
      cases hs : Cshmgen.sizeof p.prog_comp_env ty1 with
      | Error msg => rw [hs] at htr; contradiction
      | OK sz =>
          rw [hs] at htr
          cases htr
          unfold Cshmgen.sizeof at hs
          split at hs <;> try contradiction
          cases hs
          exact make_ptrofsconst_correct _
  | eval_Ealignof ty1 ty =>
      simp only [transl_expr] at htr
      cases hs : Cshmgen.alignof p.prog_comp_env ty1 with
      | Error msg => rw [hs] at htr; contradiction
      | OK sz =>
          rw [hs] at htr
          cases htr
          unfold Cshmgen.alignof at hs
          split at hs <;> try contradiction
          cases hs
          exact make_ptrofsconst_correct _
  | eval_Elvalue a loc ofs bf v hlval hderef =>
      obtain ⟨tb, htl, hload⟩ := transl_expr_lvalue_prog hlval htr
      obtain ⟨hbf, hevalTarget⟩ := transl_lvalue_correct_aux hprog henv hlval htl
      exact make_load_correct hload hevalTarget hderef

private theorem transl_lvalue_correct_aux {p : Clight.program} {tp : Csharpminor.program}
    (hprog : match_prog p tp) {e : Clight.env} {le : Clight.temp_env}
    {m : Mem.mem} {te : Csharpminor.env} (henv : match_env p e te)
    {a : Clight.expr} {b : block} {ofs : Ptrofs} {bf : bitfield}
    (heval : Clight.eval_lvalue (Clight.globalenv p) e le m a b ofs bf)
    {ta : Csharpminor.expr} {bf' : bitfield}
    (htr : transl_lvalue p.prog_comp_env a = .OK (ta, bf')) :
    bf = bf' ∧ eval_expr (Globalenvs.Genv.globalenv tp) te le m ta (.Vptr b ofs) := by
  cases heval with
  | eval_Evar_local id l ty hlocal =>
      simp [transl_lvalue] at htr
      obtain ⟨rfl, rfl⟩ := htr
      refine ⟨rfl, .eval_Eaddrof _ _ ?_⟩
      exact .eval_var_addr_local _ _ _ _ (henv.me_local _ _ _ hlocal)
  | eval_Evar_global id l ty hlocal hsymbol =>
      simp [transl_lvalue] at htr
      obtain ⟨rfl, rfl⟩ := htr
      refine ⟨rfl, .eval_Eaddrof _ _ ?_⟩
      exact .eval_var_addr_global _ _ _ (match_env_globals _ _ _ henv hlocal)
        (by rw [Globalenvs.Genv.find_symbol_match hprog id]; exact hsymbol)
  | eval_Ederef a ty l ofs ha =>
      simp only [transl_lvalue] at htr
      cases ht : transl_expr p.prog_comp_env a with
      | Error msg => rw [ht] at htr; contradiction
      | OK tb =>
          rw [ht] at htr
          cases htr
          exact ⟨rfl, transl_expr_correct_aux hprog henv ha ht⟩
  | eval_Efield_struct a fld ty l ofs id co att delta bf ha hty hco hoff =>
      simp only [transl_lvalue] at htr
      cases ht : transl_expr p.prog_comp_env a with
      | Error msg => rw [ht] at htr; contradiction
      | OK tb =>
          rw [ht] at htr
          simp only [Bind.bind, Errors.bind] at htr
          have hco' : p.prog_comp_env.get id = some co := hco
          have hoff' : field_offset p.prog_comp_env fld co.co_members = .OK (delta, bf) := hoff
          simp only [make_field_access, hty, hco'] at htr
          change Errors.bind (field_offset p.prog_comp_env fld co.co_members)
            (fun x => .OK
              (if Archi.ptr64 then
                Ebinop .Oaddl tb (make_longconst (Wrd.repr 64 x.1))
               else Ebinop .Oadd tb (make_intconst (Wrd.repr 32 x.1)),
               x.2)) = .OK (ta, bf') at htr
          rw [hoff'] at htr
          simp only [Bind.bind, Errors.bind] at htr
          cases hp : Archi.ptr64 <;> simp [hp] at htr
          · simp [Archi.ptr64] at hp
          · obtain ⟨rfl, rfl⟩ := htr
            refine ⟨rfl, .eval_Ebinop _ _ _ _ _ _
              (transl_expr_correct_aux hprog henv ha ht) (make_longconst_correct _) ?_⟩
            simp only [Cminor.eval_binop, Val.addl, Archi.ptr64, if_true,
              Option.some.injEq, val.Vptr.injEq, true_and]
            apply congrArg (Ptrofs.add ofs)
            exact (Ptrofs.agree64OfInt (Wrd.repr 64 delta)).eq.trans
              (Ptrofs.agree64Repr delta).eq.symm
  | eval_Efield_union a fld ty l ofs id co att delta bf ha hty hco hoff =>
      simp only [transl_lvalue] at htr
      cases ht : transl_expr p.prog_comp_env a with
      | Error msg => rw [ht] at htr; contradiction
      | OK tb =>
          rw [ht] at htr
          simp only [Bind.bind, Errors.bind] at htr
          have hco' : p.prog_comp_env.get id = some co := hco
          have hoff' : union_field_offset p.prog_comp_env fld co.co_members = .OK (delta, bf) := hoff
          simp only [make_field_access, hty, hco'] at htr
          change Errors.bind (union_field_offset p.prog_comp_env fld co.co_members)
            (fun x => .OK
              (if Archi.ptr64 then
                Ebinop .Oaddl tb (make_longconst (Wrd.repr 64 x.1))
               else Ebinop .Oadd tb (make_intconst (Wrd.repr 32 x.1)),
               x.2)) = .OK (ta, bf') at htr
          rw [hoff'] at htr
          simp only [Bind.bind, Errors.bind] at htr
          cases hp : Archi.ptr64 <;> simp [hp] at htr
          · simp [Archi.ptr64] at hp
          · obtain ⟨rfl, rfl⟩ := htr
            refine ⟨rfl, .eval_Ebinop _ _ _ _ _ _
              (transl_expr_correct_aux hprog henv ha ht) (make_longconst_correct _) ?_⟩
            simp only [Cminor.eval_binop, Val.addl, Archi.ptr64, if_true,
              Option.some.injEq, val.Vptr.injEq, true_and]
            apply congrArg (Ptrofs.add ofs)
            exact (Ptrofs.agree64OfInt (Wrd.repr 64 delta)).eq.trans
              (Ptrofs.agree64Repr delta).eq.symm

end


include TRANSL LINK MENV in
theorem transl_expr_lvalue_correct :
    (∀ a v,
     Clight.eval_expr ge e le m a v →
     ∀ ta (_TR : transl_expr cunit.prog_comp_env a = OK ta),
     eval_expr tge te le m ta v)
    ∧ (∀ a b ofs bf,
     Clight.eval_lvalue ge e le m a b ofs bf →
     ∀ ta bf' (_TR : transl_lvalue cunit.prog_comp_env a = OK (ta, bf')),
     bf = bf' ∧ eval_expr tge te le m ta (Vptr b ofs)) :=
  ⟨fun a _ h _ htr => transl_expr_correct_aux TRANSL MENV h
      ((transl_expr_lvalue_mono (linkorder_cenv LINK).1 (linkorder_cenv LINK).2 a).1 _ htr),
   fun a _ _ _ h _ _ htr => transl_lvalue_correct_aux TRANSL MENV h
      ((transl_expr_lvalue_mono (linkorder_cenv LINK).1 (linkorder_cenv LINK).2 a).2 _ htr)⟩

include TRANSL LINK MENV in
theorem transl_expr_correct :
    ∀ a v,
    Clight.eval_expr ge e le m a v →
    ∀ ta, transl_expr cunit.prog_comp_env a = OK ta →
    eval_expr tge te le m ta v :=
  fun _ _ h _ htr => (transl_expr_lvalue_correct TRANSL LINK MENV).1 _ _ h _ htr

include TRANSL LINK MENV in
theorem transl_lvalue_correct :
    ∀ a b ofs bf,
    Clight.eval_lvalue ge e le m a b ofs bf →
    ∀ ta bf', transl_lvalue cunit.prog_comp_env a = OK (ta, bf') →
    bf = bf' ∧ eval_expr tge te le m ta (Vptr b ofs) :=
  fun _ _ _ _ h _ _ htr => (transl_expr_lvalue_correct TRANSL LINK MENV).2 _ _ _ _ h _ _ htr

-- Lean: `transl_arglist_correct` for the program's own composite environment (the proof of the
-- previous port), used by the simulation proofs below.
private theorem transl_arglist_correct_aux {p : Clight.program} {tp : Csharpminor.program}
    (hprog : match_prog p tp) {e : Clight.env} {le : Clight.temp_env} {m : Mem.mem}
    {te : Csharpminor.env} (henv : match_env p e te) :
    ∀ {al tyl vl},
    Clight.eval_exprlist (Clight.globalenv p) e le m al tyl vl →
    ∀ {tal}, transl_arglist p.prog_comp_env al tyl = OK tal →
    eval_exprlist (Globalenvs.Genv.globalenv tp) te le m tal vl := by
  intro al tyl vl heval tal htr
  induction heval generalizing tal with
  | eval_Enil =>
      simp [transl_arglist] at htr
      subst tal
      exact .eval_Enil
  | eval_Econs a al ty tyl v1 v2 vl ha hcast hrest ih =>
      simp only [transl_arglist] at htr
      cases hta : transl_expr p.prog_comp_env a with
      | Error msg => rw [hta] at htr; contradiction
      | OK ta =>
          rw [hta] at htr
          simp only [Bind.bind, Errors.bind] at htr
          cases hcastTr : make_cast a.typeof ty ta with
          | Error msg => rw [hcastTr] at htr; contradiction
          | OK ta' =>
              rw [hcastTr] at htr
              simp only [Bind.bind, Errors.bind] at htr
              cases htail : transl_arglist p.prog_comp_env al tyl with
              | Error msg => rw [htail] at htr; contradiction
              | OK tal' =>
                  rw [htail] at htr
                  simp only [Bind.bind, Errors.bind] at htr
                  cases htr
                  exact .eval_Econs _ _ _ _
                    (make_cast_correct hcastTr (transl_expr_correct_aux hprog henv ha hta) hcast)
                    (ih htail)

include TRANSL LINK MENV in
theorem transl_arglist_correct :
    ∀ al tyl vl,
    Clight.eval_exprlist ge e le m al tyl vl →
    ∀ tal, transl_arglist cunit.prog_comp_env al tyl = OK tal →
    eval_exprlist tge te le m tal vl :=
  fun _ _ _ h _ htr => transl_arglist_correct_aux TRANSL MENV h
    (transl_arglist_mono (linkorder_cenv LINK).1 (linkorder_cenv LINK).2 _ _ _ htr)


theorem transl_arglist_typed :
    ∀ al tyl vl,
    Clight.eval_exprlist ge e le m al tyl vl →
    Val.has_argtype_list vl (List.map argtype_of_type tyl) := by
  intro al tyl vl heval
  induction heval with
  | eval_Enil => exact list_forall2_nil
  | eval_Econs a al ty tyl v1 v2 vl ha hcast hrest ih =>
      exact list_forall2_cons _ _ _ _
        (val_casted_has_argtype _ _ (cast_val_is_casted _ _ _ _ _ hcast)) ih


theorem typlist_of_arglist_eq :
    ∀ al tyl vl,
    Clight.eval_exprlist ge e le m al tyl vl →
    typlist_of_arglist al tyl = List.map argtype_of_type tyl := by
  intro al tyl vl heval
  induction heval with
  | eval_Enil => rfl
  | eval_Econs a al ty tyl v1 v2 vl ha hcast hrest ih =>
      simp [typlist_of_arglist, ih]


end EXPR

/-! ## Semantic preservation for statements -/

/-! The simulation diagram for the translation of statements and functions
  is a "plus" diagram of the form
<<
           I
     S1 ------- R1
     |          |
   t |        + | t
     v          v
     S2 ------- R2
           I                         I
>>

The invariant `I` is the `match_states` predicate that we now define. -/

inductive match_transl : stmt → cont → stmt → cont → Prop where
  | match_transl_0 (ts tk) :
      match_transl ts tk ts tk
  | match_transl_1 (ts tk) :
      match_transl (Sblock ts) tk ts (Kblock tk)

-- Lean: the port's semantics take the external-call specification `S`.
theorem match_transl_step {S : ExtSpec} :
    ∀ (ts : stmt) (tk : cont) (ts' : stmt) (tk' : cont) (f : Csharpminor.function)
      (te : Csharpminor.env) (le : Csharpminor.temp_env) (m : Mem.mem),
    match_transl (Sblock ts) tk ts' tk' →
    star (fun g => Csharpminor.step g S) tge (Csharpminor.state.State f ts' tk' te le m) Events.E0
      (Csharpminor.state.State f ts (Kblock tk) te le m) := by
  intro ts tk ts' tk' f te le m h
  cases h with
  | match_transl_0 => exact star_one _ _ _ _ (.step_block _ _ _ _ _ _)
  | match_transl_1 => exact star_refl _

-- Lean: the closure lemmas of common/Smallstep.lean in the shape used by the proofs below
-- (implicit arguments, the trace computed as a concatenation), for Csharpminor's `step`.
section CLOSURE_HELPERS
variable {S : ExtSpec} {tg : Csharpminor.genv}

private theorem star_one' {s1 s2 : Csharpminor.state} {t : Events.trace}
    (h : Csharpminor.step tg S s1 t s2) : star (fun g => Csharpminor.step g S) tg s1 t s2 :=
  star_one _ _ _ _ h
private theorem plus_one' {s1 s2 : Csharpminor.state} {t : Events.trace}
    (h : Csharpminor.step tg S s1 t s2) : plus (fun g => Csharpminor.step g S) tg s1 t s2 :=
  plus_one _ _ _ _ h
private theorem plus_left_app {s1 s2 s3 : Csharpminor.state} {t1 t2 : Events.trace}
    (h1 : Csharpminor.step tg S s1 t1 s2) (h2 : star (fun g => Csharpminor.step g S) tg s2 t2 s3) :
    plus (fun g => Csharpminor.step g S) tg s1 (t1 ++ t2) s3 :=
  plus_left h1 h2 rfl
private theorem plus_two' {s1 s2 s3 : Csharpminor.state} {t1 t2 : Events.trace}
    (h1 : Csharpminor.step tg S s1 t1 s2) (h2 : Csharpminor.step tg S s2 t2 s3) :
    plus (fun g => Csharpminor.step g S) tg s1 (t1 ++ t2) s3 :=
  plus_two _ _ _ _ _ _ _ h1 h2 rfl
private theorem plus_three' {s1 s2 s3 s4 : Csharpminor.state} {t1 t2 t3 : Events.trace}
    (h1 : Csharpminor.step tg S s1 t1 s2) (h2 : Csharpminor.step tg S s2 t2 s3)
    (h3 : Csharpminor.step tg S s3 t3 s4) :
    plus (fun g => Csharpminor.step g S) tg s1 (t1 ++ t2 ++ t3) s4 :=
  plus_three _ _ _ _ _ _ _ _ _ h1 h2 h3 (by simp [List.append_assoc])
private theorem plus_four' {s1 s2 s3 s4 s5 : Csharpminor.state} {t1 t2 t3 t4 : Events.trace}
    (h1 : Csharpminor.step tg S s1 t1 s2) (h2 : Csharpminor.step tg S s2 t2 s3)
    (h3 : Csharpminor.step tg S s3 t3 s4) (h4 : Csharpminor.step tg S s4 t4 s5) :
    plus (fun g => Csharpminor.step g S) tg s1 (t1 ++ t2 ++ t3 ++ t4) s5 :=
  plus_four _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 (by simp [List.append_assoc])
-- Lean: a silent sequence followed by a positive sequence.
private theorem star_plus_trans_E0 {s1 s2 s3 : Csharpminor.state} {t : Events.trace}
    (h1 : star (fun g => Csharpminor.step g S) tg s1 Events.E0 s2)
    (h2 : plus (fun g => Csharpminor.step g S) tg s2 t s3) :
    plus (fun g => Csharpminor.step g S) tg s1 t s3 :=
  star_plus_trans _ _ _ _ _ _ _ h1 h2 rfl

end CLOSURE_HELPERS

-- Lean: `match_transl_step` for any global environment (the previous port's proofs).
private theorem match_transl_step_compat {S : ExtSpec} {tg : Csharpminor.genv}
    {ts ts' : stmt} {tk tk' : cont}
    {f : Csharpminor.function} {te : Csharpminor.env} {le : Csharpminor.temp_env}
    {m : Mem.mem} (h : match_transl (Sblock ts) tk ts' tk') :
    star (fun g => Csharpminor.step g S) tg (.State f ts' tk' te le m) Events.E0
      (.State f ts (.Kblock tk) te le m) := by
  cases h with
  | match_transl_0 => exact star_one' (.step_block _ _ _ _ _ _)
  | match_transl_1 => exact star_refl _

-- Lean: `match_cont` and `match_states` take the programs explicitly (Rocq: the section's `prog`,
-- through `match_env` and `tge`). `match_Kcall_normalize` has the extra premise `1 ≤ id` (P3: the
-- normalizing call is generated only for `id ≠ 0`, see `make_funcall`).
inductive match_cont (prog : Clight.program) (tprog : Csharpminor.program) :
    composite_env → type → Nat → Nat → Clight.cont → Csharpminor.cont → Prop where
  | match_Kstop (ce tyret nbrk ncnt) :
      match_cont prog tprog ce tyret nbrk ncnt Clight.Kstop Kstop
  | match_Kseq (ce tyret nbrk ncnt s k ts tk) :
      transl_statement ce tyret nbrk ncnt s = OK ts →
      match_cont prog tprog ce tyret nbrk ncnt k tk →
      match_cont prog tprog ce tyret nbrk ncnt
                 (Clight.Kseq s k)
                 (Kseq ts tk)
  | match_Kloop1 (ce tyret s1 s2 k ts1 ts2 nbrk ncnt tk) :
      transl_statement ce tyret 1 0 s1 = OK ts1 →
      transl_statement ce tyret 0 (ncnt + 1) s2 = OK ts2 →
      match_cont prog tprog ce tyret nbrk ncnt k tk →
      match_cont prog tprog ce tyret 1 0
                 (Clight.Kloop1 s1 s2 k)
                 (Kblock (Kseq ts2 (Kseq (Sloop (Sseq (Sblock ts1) ts2)) (Kblock tk))))
  | match_Kloop2 (ce tyret s1 s2 k ts1 ts2 nbrk ncnt tk) :
      transl_statement ce tyret 1 0 s1 = OK ts1 →
      transl_statement ce tyret 0 (ncnt + 1) s2 = OK ts2 →
      match_cont prog tprog ce tyret nbrk ncnt k tk →
      match_cont prog tprog ce tyret 0 (ncnt + 1)
                 (Clight.Kloop2 s1 s2 k)
                 (Kseq (Sloop (Sseq (Sblock ts1) ts2)) (Kblock tk))
  | match_Kswitch (ce tyret nbrk ncnt k tk) :
      match_cont prog tprog ce tyret nbrk ncnt k tk →
      match_cont prog tprog ce tyret 0 (ncnt + 1)
                 (Clight.Kswitch k)
                 (Kblock tk)
  | match_Kcall (ce tyret nbrk ncnt nbrk' ncnt' f e k id tf te le tk cu) :
      linkorder cu prog →
      transl_function cu.prog_comp_env f = OK tf →
      match_env prog e te →
      match_cont prog tprog cu.prog_comp_env (Clight.fn_return f) nbrk' ncnt' k tk →
      match_cont prog tprog ce tyret nbrk ncnt
                 (Clight.Kcall id f e le k)
                 (Kcall id tf te le tk)
  | match_Kcall_normalize (ce tyret nbrk ncnt nbrk' ncnt' f e k id a tf te le tk cu) :
      1 ≤ id →
      linkorder cu prog →
      transl_function cu.prog_comp_env f = OK tf →
      match_env prog e te →
      match_cont prog tprog cu.prog_comp_env (Clight.fn_return f) nbrk' ncnt' k tk →
      (∀ v e le m, wt_val v tyret → (le ! id) = some v →
        eval_expr (Globalenvs.Genv.globalenv tprog) e le m a v) →
      match_cont prog tprog ce tyret nbrk ncnt
                 (Clight.Kcall (some id) f e le k)
                 (Kcall (some id) tf te le (Kseq (Sset id a) tk))

inductive match_states (prog : Clight.program) (tprog : Csharpminor.program) :
    Clight.state → Csharpminor.state → Prop where
  | match_state
      (f nbrk ncnt s k e le m tf ts tk te ts' tk' cu)
      (LINK : linkorder cu prog)
      (TRF : transl_function cu.prog_comp_env f = OK tf)
      (TR : transl_statement cu.prog_comp_env (Clight.fn_return f) nbrk ncnt s = OK ts)
      (MTR : match_transl ts tk ts' tk')
      (MENV : match_env prog e te)
      (MK : match_cont prog tprog cu.prog_comp_env (Clight.fn_return f) nbrk ncnt k tk) :
      match_states prog tprog (Clight.State f s k e le m)
                   (State tf ts' tk' te le m)
  | match_callstate
      (fd args k m tfd tk targs tres cconv cu ce)
      (LINK : linkorder cu prog)
      (TR : match_fundef cu fd tfd)
      (MK : match_cont prog tprog ce tres 0 0 k tk)
      (ISCC : Clight.is_call_cont k)
      (TY : type_of_fundef fd = Tfunction targs tres cconv)
      (CASTED : Val.has_argtype_list args (List.map argtype_of_type targs)) :
      match_states prog tprog (Clight.Callstate fd args k m)
                   (Callstate tfd args tk m)
  | match_returnstate
      (res tres k m tk ce)
      (MK : match_cont prog tprog ce tres 0 0 k tk)
      (WT : wt_val res tres) :
      match_states prog tprog (Clight.Returnstate res k m)
                   (Returnstate res tk m)

theorem match_states_skip :
    ∀ f e le te nbrk ncnt k tf tk m cu,
    linkorder cu prog →
    transl_function cu.prog_comp_env f = OK tf →
    match_env prog e te →
    match_cont prog tprog cu.prog_comp_env (Clight.fn_return f) nbrk ncnt k tk →
    match_states prog tprog (Clight.State f Clight.Sskip k e le m) (State tf Sskip tk te le m) := by
  intro f e le te nbrk ncnt k tf tk m cu hl hf he hk
  exact .match_state f nbrk ncnt .Sskip k e le m tf .Sskip tk te .Sskip tk cu
    hl hf rfl (.match_transl_0 _ _) he hk

-- Lean: a store contains no label (helper of `transl_find_label`).
-- Lean: proof helper (previous port).
private theorem findLabelMakeStoreNone {ce : composite_env} {addr rhs : Csharpminor.expr}
    {ty : type} {bf : bitfield} {code : Csharpminor.stmt}
    (h : make_store ce addr ty bf rhs = .OK code) (lbl : Csharpminor.label)
    (k : Csharpminor.cont) : find_label lbl code k = none := by
  unfold make_store at h
  cases bf with
  | Full =>
      cases hm : access_mode ty <;> rw [hm] at h <;> try contradiction
      next chunk => cases h; rfl
      next =>
        unfold make_memcpy at h
        cases hs : Cshmgen.sizeof ce ty with
        | Error msg => rw [hs] at h; contradiction
        | OK sz => rw [hs] at h; cases h; rfl
  | Bits sz sg pos width =>
      change make_store_bitfield sz sg pos width addr rhs = .OK code at h
      cases hc : (decide (0 ≤ pos) && decide (0 < width) &&
          decide (pos + width ≤ bitsize_carrier sz)) with
      | false =>
          unfold make_store_bitfield at h
          rw [hc] at h
          simp only [if_neg (show ¬ (false = true) by decide)] at h
          contradiction
      | true =>
          unfold make_store_bitfield at h
          rw [hc] at h
          simp only [if_pos rfl] at h
          cases h
          rfl


/-! Commutation between label resolution and compilation -/

section FIND_LABEL
-- Rocq: Variable ce: composite_env.  Variable lbl: label.  Variable tyret: type.
-- Lean: explicit leading arguments of the two lemmas.

mutual


theorem transl_find_label {p : Clight.program} {tp : Csharpminor.program} (ce : composite_env)
    (lbl : Clight.label) (tyret : type) (s : Clight.statement)
    (nbrk ncnt : Nat) (k : Clight.cont) (ts : Csharpminor.stmt)
    (tk : Csharpminor.cont)
    (TR : transl_statement ce tyret nbrk ncnt s = .OK ts)
    (MC : match_cont p tp ce tyret nbrk ncnt k tk) :
    match Clight.find_label lbl s k with
    | none => find_label lbl ts tk = none
    | some (s', k') =>
        ∃ ts' tk' nbrk' ncnt',
          find_label lbl ts tk = some (ts', tk') ∧
          transl_statement ce tyret nbrk' ncnt' s' = .OK ts' ∧
          match_cont p tp ce tyret nbrk' ncnt' k' tk' := by
  cases s with
  | Sskip => cases TR; rfl
  | Sbreak => cases TR; rfl
  | Scontinue => cases TR; rfl
  | Sgoto => cases TR; rfl
  | Sset id a =>
      simp only [transl_statement] at TR
      cases he : transl_expr ce a with
      | Error msg => rw [he] at TR; contradiction
      | OK ta =>
        rw [he] at TR
        cases TR
        rfl
  | Sbuiltin optid ef tys args =>
      simp only [transl_statement] at TR
      cases ha : transl_arglist ce args tys with
      | Error msg => rw [ha] at TR; contradiction
      | OK targs =>
        rw [ha] at TR
        cases TR
        rfl
  | Sassign lhs rhs =>
      simp only [transl_statement] at TR
      cases hl : transl_lvalue ce lhs with
      | Error msg => rw [hl] at TR; contradiction
      | OK lb =>
        rw [hl] at TR
        rcases lb with ⟨tlhs, bf⟩
        cases hr : transl_expr ce rhs with
        | Error msg => rw [hr] at TR; contradiction
        | OK trhs =>
        rw [hr] at TR
        simp only [Bind.bind, Errors.bind] at TR
        cases hc : make_cast rhs.typeof lhs.typeof trhs with
          | Error msg => rw [hc] at TR; contradiction
          | OK cast =>
            rw [hc] at TR
            simp only [Bind.bind, Errors.bind] at TR
            cases hs : make_store ce tlhs lhs.typeof bf cast with
            | Error msg => rw [hs] at TR; contradiction
            | OK store =>
              rw [hs] at TR
              cases TR
              exact findLabelMakeStoreNone hs lbl tk
  | Scall optid fn args =>
      simp only [transl_statement] at TR
      cases hc : classify_fun fn.typeof with
      | fun_default => rw [hc] at TR; contradiction
      | fun_case_f targs tres cc =>
        simp only [hc] at TR
        cases hf : transl_expr ce fn with
        | Error msg => rw [hf] at TR; contradiction
        | OK tfn =>
          rw [hf] at TR
          simp only [Bind.bind, Errors.bind] at TR
          cases ha : transl_arglist ce args targs with
          | Error msg => rw [ha] at TR; contradiction
          | OK targs' =>
            rw [ha] at TR
            cases TR
            cases optid with
            | none => rfl
            | some id =>
                cases hn : Conventions1.return_value_needs_normalization (rettype_of_type tres) with
                | false => simp [make_funcall, hn, Clight.find_label, find_label]
                | true =>
                    by_cases hid : id = 0
                    · simp [make_funcall, hn, hid, Clight.find_label, find_label]
                    · simp [make_funcall, hn, hid, Clight.find_label, find_label]
  | Ssequence s1 s2 =>
      simp only [transl_statement] at TR
      cases h1 : transl_statement ce tyret nbrk ncnt s1 with
      | Error msg => rw [h1] at TR; contradiction
      | OK ts1 =>
        rw [h1] at TR
        cases h2 : transl_statement ce tyret nbrk ncnt s2 with
        | Error msg => rw [h2] at TR; contradiction
        | OK ts2 =>
          rw [h2] at TR
          cases TR
          have hfirst := transl_find_label _ lbl tyret s1 nbrk ncnt (.Kseq s2 k)
            ts1 (.Kseq ts2 tk) h1 (.match_Kseq _ _ _ _ _ _ _ _ h2 MC)
          cases hs : Clight.find_label lbl s1 (.Kseq s2 k) with
          | some pair =>
              rw [hs] at hfirst
              rcases pair with ⟨s', k'⟩
              obtain ⟨ts', tk', nb, nc, ht, htrs, hmc⟩ := hfirst
              simpa [Clight.find_label, find_label, hs, ht] using
                (⟨ts', tk', nb, nc, ht, htrs, hmc⟩ :
                  ∃ ts' tk' nb nc,
                    find_label lbl ts1 (.Kseq ts2 tk) = some (ts', tk') ∧
                    transl_statement ce tyret nb nc s' = .OK ts' ∧
                    match_cont p tp ce tyret nb nc k' tk')
          | none =>
              rw [hs] at hfirst
              simp only [Clight.find_label, hs, find_label, hfirst]
              exact transl_find_label _ lbl tyret s2 nbrk ncnt k ts2 tk h2 MC
  | Sifthenelse a s1 s2 =>
      simp only [transl_statement] at TR
      cases he : transl_expr ce a with
      | Error msg => rw [he] at TR; contradiction
      | OK ta =>
        rw [he] at TR
        cases h1 : transl_statement ce tyret nbrk ncnt s1 with
        | Error msg => rw [h1] at TR; contradiction
        | OK ts1 =>
          rw [h1] at TR
          cases h2 : transl_statement ce tyret nbrk ncnt s2 with
          | Error msg => rw [h2] at TR; contradiction
          | OK ts2 =>
            rw [h2] at TR
            cases TR
            have hfirst := transl_find_label _ lbl tyret s1 nbrk ncnt k ts1 tk h1 MC
            cases hs : Clight.find_label lbl s1 k with
            | some pair =>
                rw [hs] at hfirst
                rcases pair with ⟨s', k'⟩
                obtain ⟨ts', tk', nb, nc, ht, htrs, hmc⟩ := hfirst
                simpa [Clight.find_label, find_label, hs, ht] using
                  (⟨ts', tk', nb, nc, ht, htrs, hmc⟩ :
                    ∃ ts' tk' nb nc,
                      find_label lbl ts1 tk = some (ts', tk') ∧
                      transl_statement ce tyret nb nc s' = .OK ts' ∧
                      match_cont p tp ce tyret nb nc k' tk')
            | none =>
                rw [hs] at hfirst
                simp only [Clight.find_label, hs, find_label, hfirst]
                exact transl_find_label _ lbl tyret s2 nbrk ncnt k ts2 tk h2 MC
  | Sloop s1 s2 =>
      simp only [transl_statement] at TR
      cases h1 : transl_statement ce tyret 1 0 s1 with
      | Error msg => rw [h1] at TR; contradiction
      | OK ts1 =>
        rw [h1] at TR
        cases h2 : transl_statement ce tyret 0 (ncnt + 1) s2 with
        | Error msg => rw [h2] at TR; contradiction
        | OK ts2 =>
          rw [h2] at TR
          cases TR
          have hc1 : match_cont p tp ce tyret 1 0 (.Kloop1 s1 s2 k)
              (.Kblock (.Kseq ts2 (.Kseq (.Sloop (.Sseq (.Sblock ts1) ts2)) (.Kblock tk)))) :=
            .match_Kloop1 _ _ _ _ _ _ _ _ _ _ h1 h2 MC
          have hf := transl_find_label _ lbl tyret s1 1 0 (.Kloop1 s1 s2 k) ts1 _ h1 hc1
          cases hs : Clight.find_label lbl s1 (.Kloop1 s1 s2 k) with
          | some pair =>
              rw [hs] at hf
              rcases pair with ⟨s', k'⟩
              obtain ⟨ts', tk', nb, nc, ht, htrs, hmc⟩ := hf
              simp only [Clight.find_label, find_label, hs, ht]
              exact ⟨ts', tk', nb, nc, rfl, htrs, hmc⟩
          | none =>
              rw [hs] at hf
              have hc2 : match_cont p tp ce tyret 0 (ncnt + 1) (.Kloop2 s1 s2 k)
                  (.Kseq (.Sloop (.Sseq (.Sblock ts1) ts2)) (.Kblock tk)) :=
                .match_Kloop2 _ _ _ _ _ _ _ _ _ _ h1 h2 MC
              simpa [Clight.find_label, find_label, hs, hf] using
                transl_find_label _ lbl tyret s2 0 (ncnt + 1) (.Kloop2 s1 s2 k)
                  ts2 _ h2 hc2
  | Sreturn value =>
      cases value with
      | none => cases TR; rfl
      | some a =>
          simp only [transl_statement] at TR
          cases he : transl_expr ce a with
          | Error msg => rw [he] at TR; contradiction
          | OK ta =>
            rw [he] at TR
            simp only [Bind.bind, Errors.bind] at TR
            cases hc : make_cast a.typeof tyret ta with
            | Error msg => rw [hc] at TR; contradiction
            | OK tr => rw [hc] at TR; cases TR; rfl
  | Sswitch a ls =>
      simp only [transl_statement] at TR
      cases he : transl_expr ce a with
      | Error msg => rw [he] at TR; contradiction
      | OK ta =>
        rw [he] at TR
        cases hl : transl_lbl_stmt ce tyret 0 (ncnt + 1) ls with
        | Error msg => rw [hl] at TR; contradiction
        | OK tls =>
          rw [hl] at TR
          cases ht : a.typeof <;> rw [ht] at TR <;> try contradiction
          all_goals cases TR
          all_goals
            simpa [Clight.find_label, find_label] using
              transl_find_label_ls _ lbl tyret ls 0 (ncnt + 1) (.Kswitch k)
                tls (.Kblock tk) hl (.match_Kswitch _ _ _ _ _ _ MC)
  | Slabel label body =>
      simp only [transl_statement] at TR
      cases hb : transl_statement ce tyret nbrk ncnt body with
      | Error msg => rw [hb] at TR; contradiction
      | OK tbody =>
        rw [hb] at TR
        cases TR
        by_cases heq : lbl == label
        · have heq' : lbl = label := beq_iff_eq.mp heq
          simp only [Clight.find_label, find_label, heq, if_pos heq', ite_true]
          exact ⟨tbody, tk, nbrk, ncnt, rfl, hb, MC⟩
        · have heq' : ¬ lbl = label := fun e => heq (beq_iff_eq.mpr e)
          simp only [Clight.find_label, find_label, heq, if_neg heq', ite_false]
          exact transl_find_label _ lbl tyret body nbrk ncnt k tbody tk hb MC

theorem transl_find_label_ls {p : Clight.program} {tp : Csharpminor.program} (ce : composite_env)
    (lbl : Clight.label) (tyret : type) (ls : Clight.labeled_statements)
    (nbrk ncnt : Nat) (k : Clight.cont) (tls : Csharpminor.lbl_stmt)
    (tk : Csharpminor.cont)
    (TR : transl_lbl_stmt ce tyret nbrk ncnt ls = .OK tls)
    (MC : match_cont p tp ce tyret nbrk ncnt k tk) :
    match Clight.find_label_ls lbl ls k with
    | none => find_label_ls lbl tls tk = none
    | some (s', k') =>
        ∃ ts' tk' nbrk' ncnt',
          find_label_ls lbl tls tk = some (ts', tk') ∧
          transl_statement ce tyret nbrk' ncnt' s' = .OK ts' ∧
          match_cont p tp ce tyret nbrk' ncnt' k' tk' := by
  cases ls with
  | LSnil => cases TR; rfl
  | LScons key body rest =>
      simp only [transl_lbl_stmt] at TR
      cases hb : transl_statement ce tyret nbrk ncnt body with
      | Error msg => rw [hb] at TR; contradiction
      | OK tbody =>
        rw [hb] at TR
        cases hr : transl_lbl_stmt ce tyret nbrk ncnt rest with
        | Error msg => rw [hr] at TR; contradiction
        | OK trest =>
          rw [hr] at TR
          cases TR
          have hseq := transl_lbl_stmt_2 _ _ _ _ _ _ hr
          have hc : match_cont p tp ce tyret nbrk ncnt
              (.Kseq (Clight.seq_of_labeled_statement rest) k)
              (.Kseq (Csharpminor.seq_of_lbl_stmt trest) tk) :=
            .match_Kseq _ _ _ _ _ _ _ _ hseq MC
          have hf := transl_find_label _ lbl tyret body nbrk ncnt
            (.Kseq (Clight.seq_of_labeled_statement rest) k) tbody
            (.Kseq (Csharpminor.seq_of_lbl_stmt trest) tk) hb hc
          cases hs : Clight.find_label lbl body
              (.Kseq (Clight.seq_of_labeled_statement rest) k) with
          | some pair =>
              rw [hs] at hf
              rcases pair with ⟨s', k'⟩
              obtain ⟨ts', tk', nb, nc, ht, htrs, hmc⟩ := hf
              simp only [Clight.find_label_ls, find_label_ls, hs, ht]
              exact ⟨ts', tk', nb, nc, rfl, htrs, hmc⟩
          | none =>
              rw [hs] at hf
              simpa [Clight.find_label_ls, find_label_ls, hs, hf] using
                transl_find_label_ls _ lbl tyret rest nbrk ncnt k trest tk hr MC

end

end FIND_LABEL

/-! Properties of call continuations -/

theorem match_cont_call_cont :
    ∀ ce' nbrk' ncnt' ce tyret nbrk ncnt k tk,
    match_cont prog tprog ce tyret nbrk ncnt k tk →
    match_cont prog tprog ce' tyret nbrk' ncnt' (Clight.call_cont k) (call_cont tk) := by
  intro ce' nbrk' ncnt' ce tyret nbrk ncnt k tk h
  induction h with
  | match_Kstop => exact .match_Kstop _ _ _ _
  | match_Kseq _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | match_Kloop1 _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | match_Kloop2 _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | match_Kswitch _ _ _ _ _ _ _ ih => exact ih
  | match_Kcall => apply match_cont.match_Kcall <;> assumption
  | match_Kcall_normalize => apply match_cont.match_Kcall_normalize <;> assumption

theorem match_cont_is_call_cont :
    ∀ ce tyret nbrk ncnt k tk ce' nbrk' ncnt',
    match_cont prog tprog ce tyret nbrk ncnt k tk →
    Clight.is_call_cont k →
    match_cont prog tprog ce' tyret nbrk' ncnt' k tk ∧ is_call_cont tk := by
  intro ce tyret nbrk ncnt k tk ce' nbrk' ncnt' h hc
  cases h with
  | match_Kstop => exact ⟨.match_Kstop _ _ _ _, trivial⟩
  | match_Kseq => contradiction
  | match_Kloop1 => contradiction
  | match_Kloop2 => contradiction
  | match_Kswitch => contradiction
  | match_Kcall =>
      constructor
      · apply match_cont.match_Kcall <;> assumption
      · trivial
  | match_Kcall_normalize =>
      constructor
      · apply match_cont.match_Kcall_normalize <;> assumption
      · trivial

/-! The simulation proof -/

-- Lean: the cases of `transl_step` are split into the private lemmas below (the previous
-- port's per-rule proofs); `transl_step` dispatches on the Clight step.


-- Lean: proof helper (previous port).
private def StepSimulationResult (S : ExtSpec) (p : Clight.program)
    (tp : Csharpminor.program) (_source : Clight.state) (trace : Events.trace)
    (source' : Clight.state) (target : Csharpminor.state) : Prop :=
  ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp) target trace target' ∧
    match_states p tp source' target'

-- Lean: proof helper (previous port).
private theorem makeStoreNotBlock {ce : composite_env} {addr rhs : Csharpminor.expr}
    {ty : type} {bf : bitfield} {code body : Csharpminor.stmt}
    (hmake : make_store ce addr ty bf rhs = .OK code) : code ≠ .Sblock body := by
  intro heq
  subst code
  cases bf with
  | Full =>
      simp only [make_store] at hmake
      cases hm : access_mode ty <;> rw [hm] at hmake
      all_goals try contradiction
      · cases hmake
      · unfold make_memcpy at hmake
        cases hs : Cshmgen.sizeof ce ty with
        | Error msg => rw [hs] at hmake; contradiction
        | OK sz => rw [hs] at hmake; cases hmake
  | Bits sz sg pos width =>
      simp only [make_store, make_store_bitfield] at hmake
      split at hmake
      · cases hmake
      · contradiction

-- Lean: proof helper (previous port).
private theorem translStepAssign {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} (hprog : match_prog p tp)
    {f : Clight.function} {a₁ a₂ : Clight.expr} {k : Clight.cont}
    {e : Clight.env} {le : Clight.temp_env} {m m' : Mem.mem}
    {loc : block} {ofs : Ptrofs} {bf : bitfield} {v₂ v : val}
    {target : Csharpminor.state}
    (hlvalue : Clight.eval_lvalue (Clight.globalenv p) e le m a₁ loc ofs bf)
    (heval : Clight.eval_expr (Clight.globalenv p) e le m a₂ v₂)
    (hcast : sem_cast v₂ a₂.typeof a₁.typeof m = some v)
    (hassign : Clight.assign_loc p.prog_comp_env a₁.typeof m loc ofs bf v m')
    (hmatch : match_states p tp (.State f (.Sassign a₁ a₂) k e le m) target) :
    StepSimulationResult S p tp (.State f (.Sassign a₁ a₂) k e le m) []
      (.State f .Sskip k e le m') target := by
  cases hmatch with
  | match_state _ _ _ _ _ _ _ _ tf _ tk te _ _ cu hlink hfun hstmt htrans henv hcont =>
      simp only [transl_statement] at hstmt
      cases hl : transl_lvalue cu.prog_comp_env a₁ with
      | Error message => rw [hl] at hstmt; contradiction
      | OK pair =>
          rcases pair with ⟨ta₁, tbf⟩
          rw [hl] at hstmt
          cases hr : transl_expr cu.prog_comp_env a₂ with
          | Error message => rw [hr] at hstmt; contradiction
          | OK ta₂ =>
              rw [hr] at hstmt
              simp only [Bind.bind, Errors.bind] at hstmt
              cases hc : make_cast a₂.typeof a₁.typeof ta₂ with
              | Error message => rw [hc] at hstmt; contradiction
              | OK cast =>
                  rw [hc] at hstmt
                  simp only [Bind.bind, Errors.bind] at hstmt
                  cases hs : make_store cu.prog_comp_env ta₁ a₁.typeof tbf cast with
                  | Error message => rw [hs] at hstmt; contradiction
                  | OK code =>
                      rw [hs] at hstmt
                      cases hstmt
                      cases htrans with
                      | match_transl_0  =>
                          obtain ⟨rfl, haddr⟩ :=
                            transl_lvalue_correct hprog hlink henv _ _ _ _ hlvalue _ _ hl
                          have hrhs := make_cast_correct hc
                            (transl_expr_correct hprog hlink henv _ _ heval _ hr) hcast
                          refine ⟨_, plus_one' (make_store_correct hlink hs haddr hrhs hassign), ?_⟩
                          exact match_states_skip _ _ _ _ _ _ _ _ _ _ cu hlink hfun henv hcont
                      | match_transl_1  =>
                          exact False.elim (makeStoreNotBlock hs rfl)

-- Lean: proof helper (previous port).
private theorem translStepSet {S : ExtSpec} {p : Clight.program} {tp : Csharpminor.program}
    (hprog : match_prog p tp) {f : Clight.function} {id : AST.ident}
    {a : Clight.expr} {k : Clight.cont} {e : Clight.env}
    {le : Clight.temp_env} {m : Mem.mem} {v : val} {target : Csharpminor.state}
    (heval : Clight.eval_expr (Clight.globalenv p) e le m a v)
    (hmatch : match_states p tp (.State f (.Sset id a) k e le m) target) :
    StepSimulationResult S p tp (.State f (.Sset id a) k e le m) []
      (.State f .Sskip k e (le.set id v) m) target := by
  cases hmatch with
  | match_state _ nb nc _ _ _ _ _ tf _ tk te current currentK cu hlink hfun hstmt htrans henv hcont =>
      simp only [transl_statement] at hstmt
      cases ht : transl_expr cu.prog_comp_env a with
      | Error message => rw [ht] at hstmt; contradiction
      | OK ta =>
          rw [ht] at hstmt
          cases hstmt
          cases htrans with
          | match_transl_0  =>
              refine ⟨_, plus_one' (.step_set _ _ _ _ _ _ _ _
                (transl_expr_correct hprog hlink henv _ _ heval _ ht)), ?_⟩
              exact match_states_skip _ _ _ _ _ _ _ _ _ _ cu hlink hfun henv hcont

-- Lean: proof helper (previous port).
private theorem translStepCall {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} (hprog : match_prog p tp)
    {f : Clight.function} {optid : Option AST.ident} {a : Clight.expr}
    {args : List Clight.expr} {k : Clight.cont} {e : Clight.env}
    {le : Clight.temp_env} {m : Mem.mem} {tyargs : List type} {tyres : type}
    {cc : AST.calling_convention} {vf : val} {vargs : List val} {fd : Clight.fundef}
    {target : Csharpminor.state}
    (hclass : classify_fun a.typeof = .fun_case_f tyargs tyres cc)
    (heval : Clight.eval_expr (Clight.globalenv p) e le m a vf)
    (hargs : Clight.eval_exprlist (Clight.globalenv p) e le m args tyargs vargs)
    (hfind : Globalenvs.Genv.find_funct (Clight.globalenv p).genv_genv vf = some fd)
    (htype : Clight.type_of_fundef fd = .Tfunction tyargs tyres cc)
    (hmatch : match_states p tp (.State f (.Scall optid a args) k e le m) target) :
    StepSimulationResult S p tp (.State f (.Scall optid a args) k e le m) []
      (.Callstate fd vargs (.Kcall optid f e le k) m) target := by
  cases hmatch with
  | match_state _ nb nc _ _ _ _ _ tf _ tk te _ _ cu hlink hfun hstmt htrans henv hcont =>
      simp only [transl_statement, hclass] at hstmt
      cases he : transl_expr cu.prog_comp_env a with
      | Error message => rw [he] at hstmt; contradiction
      | OK ta =>
          rw [he] at hstmt
          cases ha : transl_arglist cu.prog_comp_env args tyargs with
          | Error message => rw [ha] at hstmt; contradiction
          | OK targs =>
              rw [ha] at hstmt
              simp only [Bind.bind, Errors.bind] at hstmt
              obtain ⟨cu', tfd, htfind, hmfd, hlink'⟩ := Globalenvs.Genv.find_funct_match hprog vf fd hfind
              let sg : AST.signature :=
                ⟨typlist_of_arglist args tyargs, rettype_of_type tyres, cc⟩
              have hsig : Csharpminor.funsig tfd = sg := by
                have hs := transl_fundef_sig2 _ _ _ _ _ _ hmfd htype
                simpa [sg, signature_of_type, typlist_of_arglist_eq _ _ _ hargs] using hs
              have hteval := transl_expr_correct hprog hlink henv _ _ heval _ he
              have htargs := transl_arglist_correct hprog hlink henv _ _ _ hargs _ ha
              have htyped := transl_arglist_typed _ _ _ hargs
              cases optid with
              | none =>
                  simp only [make_funcall] at hstmt
                  cases hstmt
                  cases htrans with
                  | match_transl_0  =>
                      refine ⟨_, plus_one' (.step_call _ _ _ _ _ _ _ _ _ _ _ _
                        hteval htargs htfind hsig), ?_⟩
                      exact .match_callstate _ _ _ _ _ _ _ _ _ cu' p.prog_comp_env hlink' hmfd
                        (.match_Kcall _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun henv hcont)
                        trivial htype htyped
              | some id =>
                  cases hn : Conventions1.return_value_needs_normalization sg.sig_res with
                  | false =>
                      dsimp [sg] at hn
                      simp [make_funcall, hn] at hstmt
                      cases hstmt
                      cases htrans with
                      | match_transl_0  =>
                          refine ⟨_, plus_one' (step.step_call _ _ _ _ _ _ _ _ _ _ _ _
                            hteval htargs htfind hsig), ?_⟩
                          exact .match_callstate _ _ _ _ _ _ _ _ _ cu' p.prog_comp_env hlink' hmfd
                            (.match_Kcall _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun henv hcont)
                            trivial htype htyped
                  | true =>
                      dsimp [sg] at hn
                      by_cases hid : id = 0
                      · subst id
                        simp [make_funcall, hn] at hstmt
                        cases hstmt
                        cases htrans with
                        | match_transl_0  =>
                            refine ⟨_, plus_one' (step.step_call _ _ _ _ _ _ _ _ _ _ _ _
                              hteval htargs htfind hsig), ?_⟩
                            exact .match_callstate _ _ _ _ _ _ _ _ _ cu' p.prog_comp_env hlink' hmfd
                              (.match_Kcall _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun henv hcont)
                              trivial htype htyped
                      · simp [make_funcall, hn, hid] at hstmt
                        cases hstmt
                        cases htrans with
                        | match_transl_0  =>
                            refine ⟨_, plus_two' (step.step_seq _ _ _ _ _ _ _)
                              (step.step_call _ _ _ _ _ _ _ _ _ _ _ _
                                hteval htargs htfind hsig), ?_⟩
                            have hidpos : 1 ≤ id := Nat.one_le_iff_ne_zero.mpr hid
                            exact .match_callstate _ _ _ _ _ _ _ _ _ cu' p.prog_comp_env hlink' hmfd
                              (match_cont.match_Kcall_normalize
                                (ce := p.prog_comp_env) (tyret := tyres) (nbrk := 0) (ncnt := 0)
                                (nbrk' := nb) (ncnt' := nc) (f := f) (e := e) (k := k)
                                (id := id) (a := make_normalization tyres (.Evar id))
                                (tf := tf) (te := te) (le := le) (tk := tk) (cu := cu)
                                hidpos hlink hfun henv hcont (fun value env temps mem hwt hget =>
                                  make_normalization_correct (.eval_Evar _ _ hget) hwt))
                              trivial htype htyped

-- Lean: proof helper (previous port).
private theorem translStepBuiltin {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} (hprog : match_prog p tp)
    {f : Clight.function} {optid : Option AST.ident} {ef : AST.external_function}
    {tys : List type} {args : List Clight.expr} {k : Clight.cont}
    {e : Clight.env} {le : Clight.temp_env} {m m' : Mem.mem}
    {vargs : List val} {trace : Events.trace} {vres : val} {target : Csharpminor.state}
    (hargs : Clight.eval_exprlist (Clight.globalenv p) e le m args tys vargs)
    (hcall : Events.external_call S ef (Clight.globalenv p) vargs m trace vres m')
    (hmatch : match_states p tp (.State f (.Sbuiltin optid ef tys args) k e le m) target) :
    StepSimulationResult S p tp (.State f (.Sbuiltin optid ef tys args) k e le m)
      trace (.State f .Sskip k e (Clight.set_opttemp optid vres le) m') target := by
  cases hmatch with
  | match_state _ _ _ _ _ _ _ _ tf _ tk te _ _ cu hlink hfun hstmt htrans henv hcont =>
      simp only [transl_statement] at hstmt
      cases ha : transl_arglist cu.prog_comp_env args tys with
      | Error message => rw [ha] at hstmt; contradiction
      | OK targs =>
          rw [ha] at hstmt
          cases hstmt
          cases htrans with
          | match_transl_0  =>
              have htcall : Events.external_call S ef (Globalenvs.Genv.globalenv tp) vargs m trace vres m' := by
                change Events.external_call S ef (Globalenvs.Genv.to_senv (Globalenvs.Genv.globalenv tp))
                  vargs m trace vres m'
                rw [match_prog_senv_eq hprog]
                exact hcall
              refine ⟨_, plus_one' (.step_builtin _ _ _ _ _ _ _ _ _ _ _ _
                (transl_arglist_correct hprog hlink henv _ _ _ hargs _ ha) htcall), ?_⟩
              exact match_states_skip _ _ _ _ _ _ _ _ _ _ cu hlink hfun henv hcont

-- Lean: proof helper (previous port).
private theorem translStepSeq {S : ExtSpec} {p : Clight.program} {tp : Csharpminor.program}
    {f : Clight.function} {s₁ s₂ : Clight.statement} {k : Clight.cont}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem.mem}
    {target : Csharpminor.state}
    (hmatch : match_states p tp (.State f (.Ssequence s₁ s₂) k e le m) target) :
    StepSimulationResult S p tp (.State f (.Ssequence s₁ s₂) k e le m) []
      (.State f s₁ (.Kseq s₂ k) e le m) target := by
  cases hmatch with
  | match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun hstmt htrans henv hcont =>
      simp only [transl_statement] at hstmt
      cases h₁ : transl_statement cu.prog_comp_env f.fn_return _ _ s₁ with
      | Error message => rw [h₁] at hstmt; contradiction
      | OK ts₁ =>
          rw [h₁] at hstmt
          cases h₂ : transl_statement cu.prog_comp_env f.fn_return _ _ s₂ with
          | Error message => rw [h₂] at hstmt; contradiction
          | OK ts₂ =>
              rw [h₂] at hstmt
              cases hstmt
              cases htrans with
              | match_transl_0  =>
                  refine ⟨_, plus_one' (.step_seq _ _ _ _ _ _ _), ?_⟩
                  exact .match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun h₁ (.match_transl_0  _ _)
                    henv (.match_Kseq _ _ _ _ _ _ _ _ h₂ hcont)

-- Lean: proof helper (previous port).
private theorem translStepSkipSeq {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function} {s : Clight.statement}
    {k : Clight.cont} {e : Clight.env} {le : Clight.temp_env}
    {m : Mem.mem} {target : Csharpminor.state}
    (hmatch : match_states p tp (.State f .Sskip (.Kseq s k) e le m) target) :
    StepSimulationResult S p tp (.State f .Sskip (.Kseq s k) e le m) []
      (.State f s k e le m) target := by
  cases hmatch with
  | match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun hstmt htrans henv hcont =>
      cases hstmt
      cases htrans
      cases hcont with
      | match_Kseq _ _ _ _ _ _ _ _ hs htail =>
          exact ⟨_, plus_one' (.step_skip_seq _ _ _ _ _ _),
            .match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun hs (.match_transl_0  _ _) henv htail⟩

-- Lean: proof helper (previous port).
private theorem translStepContinueSeq {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function} {s : Clight.statement}
    {k : Clight.cont} {e : Clight.env} {le : Clight.temp_env}
    {m : Mem.mem} {target : Csharpminor.state}
    (hmatch : match_states p tp (.State f .Scontinue (.Kseq s k) e le m) target) :
    StepSimulationResult S p tp (.State f .Scontinue (.Kseq s k) e le m) []
      (.State f .Scontinue k e le m) target := by
  cases hmatch with
  | match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun hstmt htrans henv hcont =>
      cases hstmt
      cases htrans
      cases hcont with
      | match_Kseq _ _ _ _ _ _ _ _ hs htail =>
          exact ⟨_, plus_one' (.step_exit_seq _ _ _ _ _ _ _),
            .match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun rfl (.match_transl_0  _ _) henv htail⟩

-- Lean: proof helper (previous port).
private theorem translStepBreakSeq {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function} {s : Clight.statement}
    {k : Clight.cont} {e : Clight.env} {le : Clight.temp_env}
    {m : Mem.mem} {target : Csharpminor.state}
    (hmatch : match_states p tp (.State f .Sbreak (.Kseq s k) e le m) target) :
    StepSimulationResult S p tp (.State f .Sbreak (.Kseq s k) e le m) []
      (.State f .Sbreak k e le m) target := by
  cases hmatch with
  | match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun hstmt htrans henv hcont =>
      cases hstmt
      cases htrans
      cases hcont with
      | match_Kseq _ _ _ _ _ _ _ _ hs htail =>
          exact ⟨_, plus_one' (.step_exit_seq _ _ _ _ _ _ _),
            .match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun rfl (.match_transl_0  _ _) henv htail⟩

-- Lean: proof helper (previous port).
private theorem translStepIf {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} (hprog : match_prog p tp)
    {f : Clight.function} {a : Clight.expr} {s₁ s₂ : Clight.statement}
    {k : Clight.cont} {e : Clight.env} {le : Clight.temp_env}
    {m : Mem.mem} {v : val} {b : Bool} {target : Csharpminor.state}
    (heval : Clight.eval_expr (Clight.globalenv p) e le m a v)
    (hbool : bool_val v a.typeof m = some b)
    (hmatch : match_states p tp (.State f (.Sifthenelse a s₁ s₂) k e le m) target) :
    StepSimulationResult S p tp (.State f (.Sifthenelse a s₁ s₂) k e le m) []
      (.State f (if b then s₁ else s₂) k e le m) target := by
  cases hmatch with
  | match_state _ nb nc _ _ _ _ _ tf _ tk te _ _ cu hlink hfun hstmt htrans henv hcont =>
      simp only [transl_statement] at hstmt
      cases he : transl_expr cu.prog_comp_env a with
      | Error message => rw [he] at hstmt; contradiction
      | OK ta =>
          rw [he] at hstmt
          cases h₁ : transl_statement cu.prog_comp_env f.fn_return nb nc s₁ with
          | Error message => rw [h₁] at hstmt; contradiction
          | OK ts₁ =>
              rw [h₁] at hstmt
              cases h₂ : transl_statement cu.prog_comp_env f.fn_return nb nc s₂ with
              | Error message => rw [h₂] at hstmt; contradiction
              | OK ts₂ =>
                  rw [h₂] at hstmt
                  cases hstmt
                  cases htrans with
                  | match_transl_0  =>
                      obtain ⟨vb, hevb, hb⟩ :=
                        make_boolean_correct (transl_expr_correct hprog hlink henv _ _ heval _ he) hbool
                      refine ⟨_, plus_one' (.step_ifthenelse _ _ _ _ _ _ _ _ _ _ hevb hb), ?_⟩
                      cases b
                      · exact .match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun h₂ (.match_transl_0  _ _)
                          henv hcont
                      · exact .match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun h₁ (.match_transl_0  _ _)
                          henv hcont

-- Lean: proof helper (previous port).
private theorem translStepLoop {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function}
    {s₁ s₂ : Clight.statement} {k : Clight.cont}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem.mem}
    {target : Csharpminor.state}
    (hmatch : match_states p tp (.State f (.Sloop s₁ s₂) k e le m) target) :
    StepSimulationResult S p tp (.State f (.Sloop s₁ s₂) k e le m) []
      (.State f s₁ (.Kloop1 s₁ s₂ k) e le m) target := by
  cases hmatch with
  | match_state _ nb nc _ _ _ _ _ tf _ tk te current currentK cu hlink hfun hstmt htrans henv hcont =>
      simp only [transl_statement] at hstmt
      cases h₁ : transl_statement cu.prog_comp_env f.fn_return 1 0 s₁ with
      | Error message => rw [h₁] at hstmt; contradiction
      | OK ts₁ =>
          rw [h₁] at hstmt
          cases h₂ : transl_statement cu.prog_comp_env f.fn_return 0 (nc + 1) s₂ with
          | Error message => rw [h₂] at hstmt; contradiction
          | OK ts₂ =>
              rw [h₂] at hstmt
              simp only [Bind.bind, Errors.bind, res.OK.injEq] at hstmt
              cases hstmt
              have hprefix : star (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp)
                  (.State tf current currentK te le m) []
                  (.State tf (.Sloop (.Sseq (.Sblock ts₁) ts₂))
                    (.Kblock tk) te le m) :=
                match_transl_step_compat (S := S) (tg := Globalenvs.Genv.globalenv tp)
                  (f := tf) (te := te) (le := le) (m := m) htrans
              have hbody : plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp)
                  (.State tf (.Sloop (.Sseq (.Sblock ts₁) ts₂))
                    (.Kblock tk) te le m)
                  []
                  (.State tf ts₁
                    (.Kblock (.Kseq ts₂
                      (.Kseq (.Sloop (.Sseq (.Sblock ts₁) ts₂)) (.Kblock tk))))
                    te le m) := by
                exact plus_three'
                  (step.step_loop tf (.Sseq (.Sblock ts₁) ts₂)
                    (.Kblock tk) te le m)
                  (step.step_seq tf (.Sblock ts₁) ts₂
                    (.Kseq (.Sloop (.Sseq (.Sblock ts₁) ts₂)) (.Kblock tk)) te le m)
                  (step.step_block tf ts₁
                    (.Kseq ts₂
                      (.Kseq (.Sloop (.Sseq (.Sblock ts₁) ts₂)) (.Kblock tk)))
                    te le m)
              refine ⟨_, star_plus_trans_E0 hprefix hbody, ?_⟩
              exact .match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun h₁ (.match_transl_0  _ _)
                henv (.match_Kloop1 _ _ _ _ _ _ _ _ _ _ h₁ h₂ hcont)

-- Lean: proof helper (previous port).
private theorem translStepSkipOrContinueLoop1 {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function}
    {s₁ s₂ x : Clight.statement} {k : Clight.cont}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem.mem}
    {target : Csharpminor.state}
    (hx : x = .Sskip ∨ x = .Scontinue)
    (hmatch : match_states p tp (.State f x (.Kloop1 s₁ s₂ k) e le m) target) :
    StepSimulationResult S p tp (.State f x (.Kloop1 s₁ s₂ k) e le m) []
      (.State f s₂ (.Kloop2 s₁ s₂ k) e le m) target := by
  rcases hx with rfl | rfl
  · cases hmatch with
    | match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun hstmt htrans henv hcont =>
        cases hstmt
        cases htrans
        cases hcont with
        | match_Kloop1 _ _ _ _ _ _ _ _ _ _ hs₁ hs₂ htail =>
            exact ⟨_, plus_two' (step.step_skip_block _ _ _ _ _)
              (step.step_skip_seq _ _ _ _ _ _),
              .match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun hs₂ (.match_transl_0  _ _)
                henv (.match_Kloop2 _ _ _ _ _ _ _ _ _ _ hs₁ hs₂ htail)⟩
  · cases hmatch with
    | match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun hstmt htrans henv hcont =>
        cases hstmt
        cases htrans
        cases hcont with
        | match_Kloop1 _ _ _ _ _ _ _ _ _ _ hs₁ hs₂ htail =>
            exact ⟨_, plus_two' (step.step_exit_block_0 _ _ _ _ _)
              (step.step_skip_seq _ _ _ _ _ _),
              .match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun hs₂ (.match_transl_0  _ _)
                henv (.match_Kloop2 _ _ _ _ _ _ _ _ _ _ hs₁ hs₂ htail)⟩

-- Lean: proof helper (previous port).
private theorem translStepBreakLoop1 {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function}
    {s₁ s₂ : Clight.statement} {k : Clight.cont}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem.mem}
    {target : Csharpminor.state}
    (hmatch : match_states p tp (.State f .Sbreak (.Kloop1 s₁ s₂ k) e le m) target) :
    StepSimulationResult S p tp (.State f .Sbreak (.Kloop1 s₁ s₂ k) e le m) []
      (.State f .Sskip k e le m) target := by
  cases hmatch with
  | match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun hstmt htrans henv hcont =>
      cases hstmt
      cases htrans
      cases hcont with
      | match_Kloop1 _ _ _ _ _ _ _ _ _ _ hs₁ hs₂ htail =>
          refine ⟨_, plus_four' (step.step_exit_block_S _ _ _ _ _ _)
            (step.step_exit_seq _ _ _ _ _ _ _)
            (step.step_exit_seq _ _ _ _ _ _ _)
            (step.step_exit_block_0 _ _ _ _ _), ?_⟩
          exact match_states_skip _ _ _ _ _ _ _ _ _ _ cu hlink hfun henv htail

-- Lean: proof helper (previous port).
private theorem translStepSkipLoop2 {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function}
    {s₁ s₂ : Clight.statement} {k : Clight.cont}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem.mem}
    {target : Csharpminor.state}
    (hmatch : match_states p tp (.State f .Sskip (.Kloop2 s₁ s₂ k) e le m) target) :
    StepSimulationResult S p tp (.State f .Sskip (.Kloop2 s₁ s₂ k) e le m) []
      (.State f (.Sloop s₁ s₂) k e le m) target := by
  cases hmatch with
  | match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun hstmt htrans henv hcont =>
      cases hstmt
      cases htrans
      cases hcont with
      | match_Kloop2 _ _ _ _ _ _ _ _ _ _ hs₁ hs₂ htail =>
          refine ⟨_, plus_one' (.step_skip_seq _ _ _ _ _ _), ?_⟩
          exact .match_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ cu hlink hfun
            (by simp [transl_statement, hs₁, hs₂, Bind.bind, Errors.bind])
            (.match_transl_1  _ _) henv htail

-- Lean: proof helper (previous port).
private theorem listNorepet_rocq {A : Type} {l : List A} (h : list_norepet l) :
    Coqlib.list_norepet l := by
  induction h <;> constructor <;> assumption

-- Lean: proof helper (previous port).
private theorem ptreeSetIdem {A : Type} (m : PTree A) (p : positive) (v : A) :
    (m.set p v).set p v = m.set p v := by
  induction p using Nat.strongRecOn generalizing m with
  | _ p ih =>
    by_cases hsmall : p ≤ 1
    · by_cases hzero : p = 0
      · subst p
        rw [PTree.set.eq_def, PTree.set.eq_def]
        simp
      · have hp : p = 1 := by omega
        subst p
        cases m <;> simp [PTree.set]
    · have hhalf : p / 2 < p := by omega
      by_cases heven : p % 2 == 0
      · cases m with
        | Leaf =>
            have hs : PTree.set p v (.Leaf : PTree A) =
                .Node (PTree.set (p / 2) v .Leaf) none .Leaf := by
              rw [PTree.set.eq_def]
              simp [hsmall, heven]
            rw [hs, PTree.set.eq_def]
            simp [hsmall, heven, ih (p / 2) hhalf]
        | Node l o r =>
            simp [PTree.set, hsmall, heven, ih (p / 2) hhalf]
      · have hodd : (p % 2 == 0) = false := by simpa using heven
        cases m with
        | Leaf =>
            have hs : PTree.set p v (.Leaf : PTree A) =
                .Node .Leaf none (PTree.set (p / 2) v .Leaf) := by
              rw [PTree.set.eq_def]
              simp [hsmall, hodd]
            rw [hs, PTree.set.eq_def]
            simp [hsmall, hodd, ih (p / 2) hhalf]
        | Node l o r =>
            simp [PTree.set, hsmall, hodd, ih (p / 2) hhalf]

-- Lean: proof helper (previous port).
private theorem simulateBreakLoop2 {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function} {s1 s2 : Clight.statement}
    {k : Clight.cont} {e : Clight.env} {le : Clight.temp_env} {m : Mem.mem}
    {target : Csharpminor.state} (hm : match_states p tp
      (.State f .Sbreak (.Kloop2 s1 s2 k) e le m) target) :
    ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp) target Events.E0 target' ∧
      match_states p tp (.State f .Sskip k e le m) target' := by
  cases hm with
  | match_state _ nbrk ncnt _ _ _ _ _ tf ts tk te ts' tk' cu hlink hf htr hmtr henv hk =>
      simp only [transl_statement] at htr
      cases htr
      cases hmtr with
      | match_transl_0  =>
          cases hk with
          | match_Kloop2 _ tyret s1 s2 k ts1 ts2 nbrk0 ncnt0 tk h1 h2 hk =>
              refine ⟨.State tf .Sskip tk te le m, ?_, match_states_skip _ _ _ _ _ _ _ _ _ _ cu hlink hf henv hk⟩
              exact plus_left_app (step.step_exit_seq _ _ _ _ _ _ _)
                (star_one' (step.step_exit_block_0 _ _ _ _ _))

-- Lean: proof helper (previous port).
private theorem simulateReturnNone {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function} {k : Clight.cont}
    {e : Clight.env} {le : Clight.temp_env} {m m' : Mem.mem}
    {target : Csharpminor.state}
    (hfree : Mem.free_list m (Clight.blocks_of_env (Clight.globalenv p) e) = some m')
    (hm : match_states p tp (.State f (.Sreturn none) k e le m) target) :
    ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp) target Events.E0 target' ∧
      match_states p tp (.Returnstate .Vundef (Clight.call_cont k) m') target' := by
  cases hm with
  | match_state _ nbrk ncnt _ _ _ _ _ tf ts tk te ts' tk' cu hlink hf htr hmtr henv hk =>
      simp only [transl_statement] at htr
      cases htr
      cases hmtr with
      | match_transl_0  =>
          have htfree : Mem.free_list m (Csharpminor.blocks_of_env te) = some m' := by
            rw [(match_env_same_blocks _ _ henv)]
            exact hfree
          refine ⟨.Returnstate .Vundef (Csharpminor.call_cont tk) m',
            plus_one' (step.step_return_0 _ _ _ _ _ _ htfree), ?_⟩
          exact .match_returnstate .Vundef f.fn_return (Clight.call_cont k) m' (Csharpminor.call_cont tk) p.prog_comp_env (match_cont_call_cont p.prog_comp_env 0 0 _ _ _ _ _ _ hk) .wt_val_undef

-- Lean: proof helper (previous port).
private theorem simulateReturnSome {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} (hprog : match_prog p tp)
    {f : Clight.function} {a : Clight.expr} {k : Clight.cont}
    {e : Clight.env} {le : Clight.temp_env} {m m' : Mem.mem} {v v' : val}
    {target : Csharpminor.state}
    (heval : Clight.eval_expr (Clight.globalenv p) e le m a v)
    (hcast : sem_cast v a.typeof f.fn_return m = some v')
    (hfree : Mem.free_list m (Clight.blocks_of_env (Clight.globalenv p) e) = some m')
    (hm : match_states p tp (.State f (.Sreturn (some a)) k e le m) target) :
    ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp) target Events.E0 target' ∧
      match_states p tp (.Returnstate v' (Clight.call_cont k) m') target' := by
  cases hm with
  | match_state _ nbrk ncnt _ _ _ _ _ tf ts tk te ts' tk' cu hlink hf htr hmtr henv hk =>
      simp only [transl_statement] at htr
      cases he : transl_expr cu.prog_comp_env a with
      | Error msg => rw [he] at htr; contradiction
      | OK ta =>
          rw [he] at htr
          simp only [Bind.bind, Errors.bind] at htr
          cases hc : make_cast a.typeof f.fn_return ta with
          | Error msg => rw [hc] at htr; contradiction
          | OK cast =>
              rw [hc] at htr
              cases htr
              cases hmtr
              have hteval := transl_expr_correct hprog hlink henv _ _ heval _ he
              have htcast := make_cast_correct hc hteval hcast
              have htfree : Mem.free_list m (Csharpminor.blocks_of_env te) = some m' := by
                rw [(match_env_same_blocks _ _ henv)]
                exact hfree
              refine ⟨.Returnstate v' (Csharpminor.call_cont tk) m',
                plus_one' (step.step_return_1 _ _ _ _ _ _ _ _ htcast htfree), ?_⟩
              exact .match_returnstate v' f.fn_return (Clight.call_cont k) m' (Csharpminor.call_cont tk) p.prog_comp_env (match_cont_call_cont p.prog_comp_env 0 0 _ _ _ _ _ _ hk)
                (Ctyping.wt_val_casted _ _ (cast_val_is_casted _ _ _ _ _ hcast))

-- Lean: proof helper (previous port).
private theorem simulateSkipCall {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function} {k : Clight.cont}
    {e : Clight.env} {le : Clight.temp_env} {m m' : Mem.mem}
    {target : Csharpminor.state}
    (hcall : Clight.is_call_cont k)
    (hfree : Mem.free_list m (Clight.blocks_of_env (Clight.globalenv p) e) = some m')
    (hm : match_states p tp (.State f .Sskip k e le m) target) :
    ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp) target Events.E0 target' ∧
      match_states p tp (.Returnstate .Vundef k m') target' := by
  cases hm with
  | match_state _ nbrk ncnt _ _ _ _ _ tf ts tk te ts' tk' cu hlink hf htr hmtr henv hk =>
      cases htr
      cases hmtr with
      | match_transl_0  =>
          obtain ⟨hk', htcall⟩ := match_cont_is_call_cont _ _ _ _ _ _ p.prog_comp_env 0 0 hk hcall
          have htfree : Mem.free_list m (Csharpminor.blocks_of_env te) = some m' := by
            rw [(match_env_same_blocks _ _ henv)]
            exact hfree
          refine ⟨.Returnstate .Vundef tk m',
            plus_one' (step.step_skip_call _ _ _ _ _ _ htcall htfree), ?_⟩
          exact .match_returnstate .Vundef f.fn_return k m' tk p.prog_comp_env hk' .wt_val_undef

-- Lean: proof helper (previous port).
private theorem simulateSkipBreakSwitch {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function} {x : Clight.statement}
    {k : Clight.cont} {e : Clight.env} {le : Clight.temp_env} {m : Mem.mem}
    {target : Csharpminor.state} (hx : x = .Sskip ∨ x = .Sbreak)
    (hm : match_states p tp (.State f x (.Kswitch k) e le m) target) :
    ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp) target Events.E0 target' ∧
      match_states p tp (.State f .Sskip k e le m) target' := by
  rcases hx with rfl | rfl
  · cases hm with
    | match_state _ nbrk ncnt _ _ _ _ _ tf ts tk te ts' tk' cu hlink hf htr hmtr henv hk =>
        cases htr
        cases hmtr
        cases hk with
        | match_Kswitch _ tyret nbrk ncnt k tk hk =>
            refine ⟨.State tf .Sskip tk te le m,
              plus_one' (step.step_skip_block _ _ _ _ _), ?_⟩
            exact match_states_skip _ _ _ _ _ _ _ _ _ _ cu hlink hf henv hk
  · cases hm with
    | match_state _ nbrk ncnt _ _ _ _ _ tf ts tk te ts' tk' cu hlink hf htr hmtr henv hk =>
        cases hk with
        | match_Kswitch _ tyret nbrk ncnt k tk hk =>
            simp only [transl_statement] at htr
            cases htr
            cases hmtr
            refine ⟨.State tf .Sskip tk te le m,
              plus_one' (step.step_exit_block_0 _ _ _ _ _), ?_⟩
            exact match_states_skip _ _ _ _ _ _ _ _ _ _ cu hlink hf henv hk

-- Lean: proof helper (previous port).
private theorem simulateContinueSwitch {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function} {k : Clight.cont}
    {e : Clight.env} {le : Clight.temp_env} {m : Mem.mem}
    {target : Csharpminor.state}
    (hm : match_states p tp (.State f .Scontinue (.Kswitch k) e le m) target) :
    ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp) target Events.E0 target' ∧
      match_states p tp (.State f .Scontinue k e le m) target' := by
  cases hm with
  | match_state _ nbrk ncnt _ _ _ _ _ tf ts tk te ts' tk' cu hlink hf htr hmtr henv hk =>
      cases hk with
      | match_Kswitch _ tyret nbrk ncnt k tk hk =>
          simp only [transl_statement] at htr
          cases htr
          cases hmtr
          refine ⟨.State tf (.Sexit ncnt) tk te le m,
            plus_one' (step.step_exit_block_S _ _ _ _ _ _), ?_⟩
          exact .match_state f nbrk ncnt .Scontinue k e le m tf (.Sexit ncnt) tk te (.Sexit ncnt) tk cu hlink hf rfl (.match_transl_0  _ _) henv hk

-- Lean: proof helper (previous port).
private theorem simulateLabel {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function} {lbl : Clight.label}
    {body : Clight.statement} {k : Clight.cont} {e : Clight.env}
    {le : Clight.temp_env} {m : Mem.mem} {target : Csharpminor.state}
    (hm : match_states p tp (.State f (.Slabel lbl body) k e le m) target) :
    ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp) target Events.E0 target' ∧
      match_states p tp (.State f body k e le m) target' := by
  cases hm with
  | match_state _ nbrk ncnt _ _ _ _ _ tf ts tk te ts' tk' cu hlink hf htr hmtr henv hk =>
      simp only [transl_statement] at htr
      cases hb : transl_statement cu.prog_comp_env f.fn_return nbrk ncnt body with
      | Error msg => rw [hb] at htr; contradiction
      | OK tbody =>
          rw [hb] at htr
          cases htr
          cases hmtr
          refine ⟨.State tf tbody tk te le m,
            plus_one' (step.step_label _ _ _ _ _ _ _), ?_⟩
          exact .match_state f nbrk ncnt body k e le m tf tbody tk te tbody tk cu hlink
            hf hb (.match_transl_0  _ _) henv hk

-- Lean: proof helper (previous port).
private theorem simulateGoto {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function} {lbl : Clight.label}
    {k k' : Clight.cont} {body : Clight.statement} {e : Clight.env}
    {le : Clight.temp_env} {m : Mem.mem} {target : Csharpminor.state}
    (hfind : Clight.find_label lbl f.fn_body (Clight.call_cont k) = some (body, k'))
    (hm : match_states p tp (.State f (.Sgoto lbl) k e le m) target) :
    ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp) target Events.E0 target' ∧
      match_states p tp (.State f body k' e le m) target' := by
  cases hm with
  | match_state _ nbrk ncnt _ _ _ _ _ tf ts tk te ts' tk' cu hlink hf htr hmtr henv hk =>
      cases htr
      cases hmtr
      simp only [transl_function] at hf
      cases hb : transl_statement cu.prog_comp_env f.fn_return 1 0 f.fn_body with
      | Error msg => rw [hb] at hf; contradiction
      | OK tbody =>
          rw [hb] at hf
          cases hv : Errors.mmap (transl_var cu.prog_comp_env) f.fn_vars with
          | Error msg => rw [hv] at hf; contradiction
          | OK tvars =>
              rw [hv] at hf
              cases hf
              have hlabels := transl_find_label _ (p := p) (tp := tp) lbl f.fn_return
                f.fn_body 1 0 (Clight.call_cont k) tbody (Csharpminor.call_cont tk)
                hb (match_cont_call_cont cu.prog_comp_env 1 0 _ _ _ _ _ _ hk)
              rw [hfind] at hlabels
              obtain ⟨tbody', tk'', nbrk', ncnt', htfind, htbody, htcont⟩ := hlabels
              refine ⟨.State {
                  fn_sig := signature_of_function f
                  fn_params := f.fn_params.map Prod.fst
                  fn_vars := tvars
                  fn_temps := f.fn_temps.map Prod.fst
                  fn_body := tbody
                } tbody' tk'' te le m,
                plus_one' (step.step_goto _ _ _ _ _ _ _ _ htfind), ?_⟩
              exact .match_state f nbrk' ncnt' body k' e le m _ tbody' tk'' te tbody' tk'' cu hlink
                (by simp [transl_function, hb, hv, Bind.bind, Errors.bind]) htbody
                (.match_transl_0  _ _) henv htcont

-- Lean: proof helper (previous port).
private theorem simulateReturnStateCall {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {v : val} {optid : Option AST.ident}
    {f : Clight.function} {e : Clight.env} {le : Clight.temp_env}
    {k : Clight.cont} {m : Mem.mem} {tf : Csharpminor.function}
    {te : Csharpminor.env} {tk : Csharpminor.cont} {nbrk ncnt : Nat}
    {cu : Clight.program} (hlink : linkorder cu p)
    (hf : transl_function cu.prog_comp_env f = .OK tf)
    (henv : match_env p e te)
    (hk : match_cont p tp cu.prog_comp_env f.fn_return nbrk ncnt k tk) :
    ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp)
        (.Returnstate v (.Kcall optid tf te le tk) m) Events.E0 target' ∧
      match_states p tp
        (.State f .Sskip k e (Clight.set_opttemp optid v le) m) target' := by
  refine ⟨.State tf .Sskip tk te (Cminor.set_optvar optid v le) m,
    plus_one' (step.step_return _ _ _ _ _ _ _), ?_⟩
  cases optid <;> exact match_states_skip _ _ _ _ _ _ _ _ _ _ cu hlink hf henv hk

-- Lean: proof helper (previous port).
private theorem simulateReturnStateNormalize {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {v : val} {id : AST.ident}
    {f : Clight.function} {e : Clight.env} {le : Clight.temp_env}
    {k : Clight.cont} {m : Mem.mem} {tf : Csharpminor.function}
    {te : Csharpminor.env} {tk : Csharpminor.cont} {a : Csharpminor.expr}
    {nbrk ncnt : Nat}
    {cu : Clight.program} (hlink : linkorder cu p)
    (hf : transl_function cu.prog_comp_env f = .OK tf)
    (henv : match_env p e te)
    (hk : match_cont p tp cu.prog_comp_env f.fn_return nbrk ncnt k tk)
    (heval : eval_expr (Globalenvs.Genv.globalenv tp) te (le.set id v) m a v) :
    ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp)
        (.Returnstate v (.Kcall (some id) tf te le (.Kseq (.Sset id a) tk)) m)
        Events.E0 target' ∧
      match_states p tp (.State f .Sskip k e (le.set id v) m) target' := by
  refine ⟨.State tf .Sskip tk te (le.set id v) m,
    plus_three'
      (step.step_return _ _ _ _ _ _ _)
      (step.step_skip_seq _ _ _ _ _ _)
      ?_, match_states_skip _ _ _ _ _ _ _ _ _ _ cu hlink hf henv hk⟩
  have hset := step.step_set (externalCallSpec := S)
    («ge» := Globalenvs.Genv.globalenv tp) tf id a tk te (le.set id v) m v heval
  simpa [Events.E0, Cminor.set_optvar, ptreeSetIdem] using hset

-- Lean: proof helper (previous port).
private theorem simulateInternalFunction {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} {f : Clight.function} {vargs : List val}
    {k : Clight.cont} {m m1 : Mem.mem} {e : Clight.env}
    {le : Clight.temp_env} {target : Csharpminor.state}
    (hentry : Clight.function_entry2 (Clight.globalenv p) f vargs m e le m1)
    (hm : match_states p tp (.Callstate (.Internal f) vargs k m) target) :
    ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp) target Events.E0 target' ∧
      match_states p tp (.State f f.fn_body k e le m1) target' := by
  cases hm with
  | match_callstate _ _ _ _ tfd tk targs tres cc cu _ hlink hmfd hk hcall hty hargs =>
      cases hmfd with
      | @match_fundef_internal _ tf hf =>
          cases hentry with
          | function_entry2_intro hnvars hnparams hdisjoint halloc hbind =>
              obtain ⟨hk', htcall⟩ := match_cont_is_call_cont _ _ _ _ _ _ cu.prog_comp_env 1 0 hk hcall
              simp only [Clight.type_of_fundef, Clight.type_of_function] at hty
              obtain ⟨rfl, rfl, rfl⟩ := hty
              simp only [transl_function] at hf
              cases hb : transl_statement cu.prog_comp_env f.fn_return 1 0 f.fn_body with
              | Error msg => rw [hb] at hf; contradiction
              | OK tbody =>
                  rw [hb] at hf
                  cases hv : Errors.mmap (transl_var cu.prog_comp_env) f.fn_vars with
                  | Error msg => rw [hv] at hf; contradiction
                  | OK tvars =>
                      rw [hv] at hf
                      cases hf
                      obtain ⟨te, htalloc, henv⟩ :=
                        match_env_alloc_variables (prog := p) cu hlink _ _ _ _ _ halloc _ _ hv
                          match_env_empty
                      have htbind : Csharpminor.bind_parameters
                          (f.fn_params.map Prod.fst) vargs
                          (Csharpminor.create_undef_temps (f.fn_temps.map Prod.fst)) = some le := by
                        rw [create_undef_temps_match]
                        exact bind_parameter_temps_match _ _ _ _ hbind
                      have hstep : Csharpminor.step (Globalenvs.Genv.globalenv tp) S
                          (.Callstate (.Internal {
                            fn_sig := signature_of_function f
                            fn_params := f.fn_params.map Prod.fst
                            fn_vars := tvars
                            fn_temps := f.fn_temps.map Prod.fst
                            fn_body := tbody
                          }) vargs tk m) Events.E0
                          (.State {
                            fn_sig := signature_of_function f
                            fn_params := f.fn_params.map Prod.fst
                            fn_vars := tvars
                            fn_temps := f.fn_temps.map Prod.fst
                            fn_body := tbody
                          } tbody tk te le m1) := by
                        apply step.step_internal_function
                        · simpa [signature_of_function, type_of_params,
                            Csyntax.function.fn_params] using hargs
                        · simpa [transl_vars_names _ _ _ hv] using listNorepet_rocq hnvars
                        · exact listNorepet_rocq hnparams
                        · exact hdisjoint
                        · exact htalloc
                        · exact htbind
                      refine ⟨_, plus_one' hstep, ?_⟩
                      exact .match_state f 1 0 f.fn_body k e le m1 _ tbody tk te tbody tk cu hlink
                        (by simp [transl_function, hb, hv, Bind.bind, Errors.bind]) hb
                        (.match_transl_0  _ _) henv hk'

-- Lean: proof helper (previous port).
private theorem simulateExternalFunction {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} (hprog : match_prog p tp)
    {ef : AST.external_function} {targs : List type} {tres : type}
    {cc : AST.calling_convention} {vargs : List val} {k : Clight.cont}
    {m m' : Mem.mem} {vres : val} {trace : Events.trace} {target : Csharpminor.state}
    (hcall : Events.external_call S ef (Clight.globalenv p) vargs m trace vres m')
    (hwell : Val.has_rettype vres (AST.ef_sig ef).sig_res)
    (hm : match_states p tp
      (.Callstate (.External ef targs tres cc) vargs k m) target) :
    ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp) target trace target' ∧
      match_states p tp (.Returnstate vres k m') target' := by
  cases hm with
  | match_callstate _ _ _ _ tfd tk sourceArgs sourceRes sourceCc cu _ hlink hmfd hk hcallcont hty hargs =>
      cases hmfd with
      | @match_fundef_external _ _ _ _ hsig =>
          simp only [Clight.type_of_fundef] at hty
          obtain ⟨rfl, rfl, rfl⟩ := hty
          obtain ⟨hk', htcallcont⟩ := match_cont_is_call_cont _ _ _ _ _ _ p.prog_comp_env 0 0 hk hcallcont
          have htcall : Events.external_call S ef (Globalenvs.Genv.globalenv tp) vargs m trace vres m' := by
            change Events.external_call S ef (Globalenvs.Genv.to_senv (Globalenvs.Genv.globalenv tp))
              vargs m trace vres m'
            rw [match_prog_senv_eq hprog]
            exact hcall
          have hwres : Ctyping.wt_val vres tres := by
            apply Ctyping.has_rettype_wt_val
            rw [hsig] at hwell
            simpa [signature_of_type] using hwell
          refine ⟨.Returnstate vres tk m',
            plus_one' (step.step_external_function _ _ _ _ _ _ _ htcall), ?_⟩
          exact .match_returnstate vres tres k m' tk p.prog_comp_env hk' hwres

-- Lean: proof helper (previous port).
private theorem simulateSwitch {S : ExtSpec} {p : Clight.program}
    {tp : Csharpminor.program} (hprog : match_prog p tp)
    {f : Clight.function} {a : Clight.expr} {sl : Clight.labeled_statements}
    {k : Clight.cont} {e : Clight.env} {le : Clight.temp_env} {m : Mem.mem}
    {v : val} {n : Int} {target : Csharpminor.state}
    (heval : Clight.eval_expr (Clight.globalenv p) e le m a v)
    (hswitch : sem_switch_arg v a.typeof = some n)
    (hm : match_states p tp (.State f (.Sswitch a sl) k e le m) target) :
    ∃ target', plus (fun g => Csharpminor.step g S) (Globalenvs.Genv.globalenv tp) target Events.E0 target' ∧
      match_states p tp
        (.State f (Clight.seq_of_labeled_statement (Clight.select_switch n sl))
          (.Kswitch k) e le m) target' := by
  cases hm with
  | match_state _ nbrk ncnt _ _ _ _ _ tf ts tk te ts' tk' cu hlink hf htr hmtr henv hk =>
      simp only [transl_statement] at htr
      cases he : transl_expr cu.prog_comp_env a with
      | Error msg => rw [he] at htr; contradiction
      | OK ta =>
          rw [he] at htr
          cases hl : transl_lbl_stmt cu.prog_comp_env f.fn_return 0 (ncnt + 1) sl with
          | Error msg => rw [hl] at htr; contradiction
          | OK tsl =>
              rw [hl] at htr
              have hteval := transl_expr_correct hprog hlink henv _ _ heval _ he
              cases hty : a.typeof <;> rw [hty] at htr <;> try contradiction
              · cases htr
                have harg : Switch.switch_argument false v n := by
                  cases v <;> simp [sem_switch_arg, Cop.classify_switch, hty] at hswitch
                  rw [← hswitch]
                  exact .switch_argument_32 _
                have hstar := match_transl_step_compat hmtr (S := S) (tg := Globalenvs.Genv.globalenv tp)
                  (f := tf) (te := te)
                  (le := le) (m := m)
                have hstep := step.step_switch (externalCallSpec := S)
                  («ge» := Globalenvs.Genv.globalenv tp) tf false ta tsl
                  (Kblock tk) te le m v n hteval harg
                refine ⟨.State tf
                    (Csharpminor.seq_of_lbl_stmt (Csharpminor.select_switch n tsl))
                    (.Kblock tk) te le m,
                  star_plus_trans_E0 hstar (plus_one' hstep), ?_⟩
                have hselected := transl_lbl_stmt_1 _ _ _ _ n _ _ hl
                have hbody := transl_lbl_stmt_2 _ _ _ _ _ _ hselected
                exact .match_state f 0 (ncnt + 1) (Clight.seq_of_labeled_statement (Clight.select_switch n sl)) (.Kswitch k) e le m tf _ (.Kblock tk) te _ (.Kblock tk) cu hlink
                  hf hbody (.match_transl_0  _ _) henv (.match_Kswitch _ _ _ _ _ _ hk)
              · cases htr
                have harg : Switch.switch_argument true v n := by
                  cases v <;> simp [sem_switch_arg, Cop.classify_switch, hty] at hswitch
                  rw [← hswitch]
                  exact .switch_argument_64 _
                have hstar := match_transl_step_compat hmtr (S := S) (tg := Globalenvs.Genv.globalenv tp)
                  (f := tf) (te := te)
                  (le := le) (m := m)
                have hstep := step.step_switch (externalCallSpec := S)
                  («ge» := Globalenvs.Genv.globalenv tp) tf true ta tsl
                  (Kblock tk) te le m v n hteval harg
                refine ⟨.State tf
                    (Csharpminor.seq_of_lbl_stmt (Csharpminor.select_switch n tsl))
                    (.Kblock tk) te le m,
                  star_plus_trans_E0 hstar (plus_one' hstep), ?_⟩
                have hselected := transl_lbl_stmt_1 _ _ _ _ n _ _ hl
                have hbody := transl_lbl_stmt_2 _ _ _ _ _ _ hselected
                exact .match_state f 0 (ncnt + 1) (Clight.seq_of_labeled_statement (Clight.select_switch n sl)) (.Kswitch k) e le m tf _ (.Kblock tk) te _ (.Kblock tk) cu hlink
                  hf hbody (.match_transl_0  _ _) henv (.match_Kswitch _ _ _ _ _ _ hk)

-- Lean: proof helper (previous port).
private theorem transl_step_aux {S : ExtSpec} (hS : S.Properties) {p : Clight.program}
    {tp : Csharpminor.program} (hprog : match_prog p tp)
    {source source' : Clight.state}
    {trace : Events.trace} {target : Csharpminor.state}
    (hstep : Clight.step2 (Clight.globalenv p) S source trace source')
    (hmatch : match_states p tp source target) :
    StepSimulationResult S p tp source trace source' target := by
  cases hstep with
  | step_assign => apply translStepAssign hprog <;> assumption
  | step_set => apply translStepSet hprog <;> assumption
  | step_call => apply translStepCall hprog <;> assumption
  | step_builtin => apply translStepBuiltin hprog <;> assumption
  | step_seq => apply translStepSeq <;> assumption
  | step_skip_seq => apply translStepSkipSeq <;> assumption
  | step_continue_seq => apply translStepContinueSeq <;> assumption
  | step_break_seq => apply translStepBreakSeq <;> assumption
  | step_ifthenelse => apply translStepIf hprog <;> assumption
  | step_loop => apply translStepLoop <;> assumption
  | step_skip_or_continue_loop1 =>
      apply translStepSkipOrContinueLoop1 <;> assumption
  | step_break_loop1 => apply translStepBreakLoop1 <;> assumption
  | step_skip_loop2 => apply translStepSkipLoop2 <;> assumption
  | step_break_loop2 => apply simulateBreakLoop2 <;> assumption
  | step_return_0 => apply simulateReturnNone <;> assumption
  | step_return_1 => apply simulateReturnSome hprog <;> assumption
  | step_skip_call => apply simulateSkipCall <;> assumption
  | step_switch => apply simulateSwitch hprog <;> assumption
  | step_skip_break_switch => apply simulateSkipBreakSwitch <;> assumption
  | step_continue_switch => apply simulateContinueSwitch <;> assumption
  | step_label => apply simulateLabel <;> assumption
  | step_goto => apply simulateGoto <;> assumption
  | step_internal_function => apply simulateInternalFunction <;> assumption
  | step_external_function ef targs tres cc vargs k m vres trace m' hcall =>
      apply simulateExternalFunction hprog hcall
      · exact Events.external_call_well_typed_gen_props S hS ef _ _ _ _ _ _ hcall
      · exact hmatch
  | step_returnstate v optid f e le k m =>
      cases hmatch with
      | match_returnstate _ tres _ _ tk _ hk hwt =>
          cases hk with
          | match_Kcall _ _ _ _ _ _ _ _ _ _ tf te _ tk cu hl hf henv hk =>
              exact simulateReturnStateCall hl hf henv hk
          | match_Kcall_normalize _ _ _ _ _ _ _ _ _ id a tf te _ tk cu hid hl hf henv hk hnorm =>
              apply simulateReturnStateNormalize hl hf henv hk
              exact hnorm v te (le.set id v) m hwt
                (Maps.PTree.gss _ hid v le)

-- Lean: the port's semantics take the external-call specification `S`; its axioms
-- (`S.Properties`, Rocq's `external_functions_properties`) give the well-typedness of external
-- call results.
include TRANSL in
theorem transl_step {S : ExtSpec} (hS : S.Properties) :
    ∀ S1 t S2, Clight.step2 ge S S1 t S2 →
    ∀ T1, match_states prog tprog S1 T1 →
    ∃ T2, plus (fun g => Csharpminor.step g S) tge T1 t T2 ∧ match_states prog tprog S2 T2 := by
  intro S1 t S2 hs T1 hm
  exact transl_step_aux hS TRANSL hs hm


include TRANSL in
theorem transl_initial_states :
    ∀ S, Clight.initial_state prog S →
    ∃ R, Csharpminor.initial_state tprog R ∧ match_states prog tprog S R := by
  intro S h
  cases h with
  | initial_state_intro b fd m0 hmem hsymbol hfun htype =>
      obtain ⟨cu, tfd, htfun, hmfd, hlink⟩ := function_ptr_translated TRANSL b fd hfun
      have htsig : Csharpminor.funsig tfd = AST.signature_main := by
        have := transl_fundef_sig2 _ _ _ _ _ _ hmfd htype
        simpa [signature_of_type, AST.signature_main, type_int32s,
          AST.signature.mk', argtype_of_type, rettype_of_type] using this
      refine ⟨Callstate tfd [] .Kstop m0, ?_, ?_⟩
      · apply initial_state.initial_state_intro b tfd m0
        · exact Globalenvs.Genv.init_mem_match TRANSL _ hmem
        · rw [show tprog.prog_main = prog.prog_main from TRANSL.2.1, symbols_preserved TRANSL]
          exact hsymbol
        · exact htfun
        · exact htsig
      · exact .match_callstate fd [] .Kstop m0 tfd .Kstop [] type_int32s AST.cc_default cu
          prog.prog_comp_env hlink hmfd (.match_Kstop _ _ _ _) trivial htype list_forall2_nil

theorem transl_final_states :
    ∀ S R r,
    match_states prog tprog S R → Clight.final_state S r → Csharpminor.final_state R r := by
  intro S R r hm hf
  cases hf with
  | final_state_intro r m =>
      cases hm with
      | match_returnstate _ _ _ _ _ _ hk _ =>
          cases hk
          exact .final_state_intro r m

include TRANSL in
theorem transl_program_correct {S : ExtSpec} (hS : S.Properties) :
    forward_simulation (Clight.semantics2 S prog) (Csharpminor.semantics S tprog) := by
  refine forward_simulation_plus _ _ ?pub (match_states prog tprog) ?init ?final ?sim
  case pub =>
    intro id
    show Globalenvs.Senv.t.public_symbol (Globalenvs.Genv.to_senv tge) id = Globalenvs.Senv.t.public_symbol (Globalenvs.Genv.to_senv (ge).genv_genv) id
    rw [senv_preserved_eq TRANSL]
  case init =>
    intro s1 h
    exact transl_initial_states TRANSL s1 h
  case final =>
    intro s1 s2 r hm hf
    exact transl_final_states s1 s2 r hm hf
  case sim => exact transl_step TRANSL hS


end CORRECTNESS

/-! ## Commutation with linking -/

-- Lean: the definitions of a linked C program are the link of the units' definitions (Rocq's
-- proof below unfolds `link_program` in place).
private theorem link_program_defs {p1 p2 p : Clight.program} (H : link p1 p2 = some p) :
    link (program_of_program p1) (program_of_program p2) = some (program_of_program p) := by
  change Ctypes.link_program p1 p2 = some p at H
  unfold Ctypes.link_program at H
  split at H
  · cases H
  rename_i pp LP
  split at H
  · cases H
  split at H
  cases H
  exact LP

instance TransfCshmgenLink : TransfLink match_prog := by
  constructor
  intro p1 p2 tp1 tp2 p H H0 H1
  obtain ⟨LO1, LO2⟩ := link_linkorder _ _ _ H
  refine Linking.link_match_program match_fundef match_varinfo ?_ ?_ p1 p2 p
    (program_of_program p1) (program_of_program p2) tp1 tp2 (program_of_program p)
    (link_program_defs H) H0 H1 LO1 LO2
  · intro ctx1 ctx2 f1 tf1 f2 tf2 f H2 H3 H4
    -- Rocq: Local Transparent Linker_fundef Linking.Linker_fundef.
    change Ctypes.link_fundef f1 f2 = some f at H2
    cases H3 with
    | match_fundef_internal h3 =>
      cases H4 with
      | match_fundef_internal h4 => cases H2
      | match_fundef_external h4 =>
        rename_i ef _ _ _
        cases ef <;> simp [Ctypes.link_fundef] at H2
        subst f
        exact ⟨_, rfl, .inl (.match_fundef_internal h3)⟩
    | match_fundef_external h3 =>
      cases H4 with
      | match_fundef_internal h4 =>
        rename_i ef _ _ _ _ _
        cases ef <;> simp [Ctypes.link_fundef] at H2
        subst f
        exact ⟨_, rfl, .inr (.match_fundef_internal h4)⟩
      | match_fundef_external h4 =>
        simp only [Ctypes.link_fundef] at H2
        split at H2
        · rename_i E
          simp only [Bool.and_eq_true, decide_eq_true_eq] at E
          obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := E
          subst e1 e2 e3 e4
          cases H2
          exact ⟨_, show Linking.link_fundef _ _ = _ by simp [Linking.link_fundef],
            .inl (.match_fundef_external h3)⟩
        · cases H2
  · intro v1 tv1 v2 tv2 v _ _ _
    exact ⟨tv1, rfl, trivial⟩

end CompCert.Cshmgenproof

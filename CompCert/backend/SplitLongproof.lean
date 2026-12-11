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
import CompCert.common.AST
import CompCert.lib.Integers
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.common.Globalenvs
import CompCert.common.Builtins
import CompCert.common.Events
import CompCert.backend.Cminor
import CompCert.x86.Op
import CompCert.backend.CminorSel
import CompCert.x86.SelectOp
import CompCert.x86.SelectOpproof
import CompCert.backend.SplitLong

-- Lean: `simp` unfolds the `Wrd` layer of lib/Integers (`Int.zero` is `0`, ...).
attribute [local simp] CompCert.Wrd.add CompCert.Wrd.sub CompCert.Wrd.zero CompCert.Wrd.one CompCert.Wrd.eq

-- Lean port of CompCert 3.17 backend/SplitLongproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.SplitLongproof

/-! Correctness of instruction selection for integer division -/

-- Rocq: From Coq Require Import String.
-- Rocq: Require Import Coqlib Maps.
-- Rocq: Require Import AST Errors Integers Floats.
-- Rocq: Require Import Values Memory Globalenvs Builtins Events Cminor Op CminorSel.
-- Rocq: Require Import SelectOp SelectOpproof SplitLong.
-- (Cminor is not opened, as in CminorSel.)
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Errors CompCert.Integers CompCert.Floats
  CompCert.Values CompCert.Globalenvs CompCert.Builtins CompCert.Events CompCert.Op
  CompCert.CminorSel CompCert.SelectOp CompCert.SelectOpproof CompCert.SplitLong
open CompCert.Builtins0

-- Rocq: Local Open Scope cminorsel_scope.
-- Rocq: Local Open Scope string_scope.

/-! # Properties of the helper functions -/

def helper_declared {F V : Type} (p : AST.program (AST.fundef F) V) (id : ident) (name : String)
    (sg : signature) : Prop :=
  PTree.get id (prog_defmap p) = some (Gfun (External (EF_runtime name sg)))

def helper_functions_declared {F V : Type} (p : AST.program (AST.fundef F) V)
    (hf : helper_functions) : Prop :=
     helper_declared p hf.i64_dtos "__compcert_i64_dtos" sig_f_l
  ∧ helper_declared p hf.i64_dtou "__compcert_i64_dtou" sig_f_l
  ∧ helper_declared p hf.i64_stod "__compcert_i64_stod" sig_l_f
  ∧ helper_declared p hf.i64_utod "__compcert_i64_utod" sig_l_f
  ∧ helper_declared p hf.i64_stof "__compcert_i64_stof" sig_l_s
  ∧ helper_declared p hf.i64_utof "__compcert_i64_utof" sig_l_s
  ∧ helper_declared p hf.i64_sdiv "__compcert_i64_sdiv" sig_ll_l
  ∧ helper_declared p hf.i64_udiv "__compcert_i64_udiv" sig_ll_l
  ∧ helper_declared p hf.i64_smod "__compcert_i64_smod" sig_ll_l
  ∧ helper_declared p hf.i64_umod "__compcert_i64_umod" sig_ll_l
  ∧ helper_declared p hf.i64_shl "__compcert_i64_shl" sig_li_l
  ∧ helper_declared p hf.i64_shr "__compcert_i64_shr" sig_li_l
  ∧ helper_declared p hf.i64_sar "__compcert_i64_sar" sig_li_l
  ∧ helper_declared p hf.i64_umulh "__compcert_i64_umulh" sig_ll_l
  ∧ helper_declared p hf.i64_smulh "__compcert_i64_smulh" sig_ll_l

/-! # Correctness of the instruction selection functions for 64-bit operators -/

-- Lean: evaluation of operator applications to zero, one and two arguments.
private theorem ev0 {S : ExtSpec} {ge : genv} {sp : val} {e : Cminor.env} {m : Mem.mem} {le : letenv} {op : operation} {v : val}
    (h : eval_operation ge sp op [] m = some v) :
    eval_expr S ge sp e m le (Eop op Enil) v :=
  .eval_Eop le op Enil [] v (.eval_Enil le) h

private theorem ev1 {S : ExtSpec} {ge : genv} {sp : val} {e : Cminor.env} {m : Mem.mem} {le : letenv} {op : operation} {a : expr} {x v : val}
    (ha : eval_expr S ge sp e m le a x)
    (h : eval_operation ge sp op [x] m = some v) :
    eval_expr S ge sp e m le (Eop op (a ::: Enil)) v :=
  .eval_Eop le op _ [x] v (.eval_Econs _ _ _ _ _ ha (.eval_Enil le)) h

private theorem ev2 {S : ExtSpec} {ge : genv} {sp : val} {e : Cminor.env} {m : Mem.mem} {le : letenv} {op : operation} {a b : expr} {x y v : val}
    (ha : eval_expr S ge sp e m le a x) (hb : eval_expr S ge sp e m le b y)
    (h : eval_operation ge sp op [x, y] m = some v) :
    eval_expr S ge sp e m le (Eop op (a ::: b ::: Enil)) v :=
  .eval_Eop le op _ [x, y] v
    (.eval_Econs _ _ _ _ _ ha (.eval_Econs _ _ _ _ _ hb (.eval_Enil le))) h

-- Lean: inversion of an evaluated two-argument operator application.
private theorem inv2 {S : ExtSpec} {ge : genv} {sp : val} {e : Cminor.env} {m : Mem.mem} {le : letenv} {op : operation} {a b : expr} {v : val}
    (h : eval_expr S ge sp e m le (Eop op (a ::: b ::: Enil)) v) :
    ∃ x y, eval_expr S ge sp e m le a x ∧ eval_expr S ge sp e m le b y ∧
      eval_operation ge sp op [x, y] m = some v := by
  cases h with
  | eval_Eop _ _ _ vl _ hl hop =>
    cases hl with
    | eval_Econs _ _ _ x _ hx hl =>
      cases hl with
      | eval_Econs _ _ _ y _ hy hl =>
        cases hl
        exact ⟨x, y, hx, hy, hop⟩

private theorem inv0 {S : ExtSpec} {ge : genv} {sp : val} {e : Cminor.env} {m : Mem.mem} {le : letenv} {op : operation} {v : val}
    (h : eval_expr S ge sp e m le (Eop op Enil) v) :
    eval_operation ge sp op [] m = some v := by
  cases h with
  | eval_Eop _ _ _ vl _ hl hop => cases hl; exact hop

private theorem evletvar0 {S : ExtSpec} {ge : genv} {sp : val} {e : Cminor.env} {m : Mem.mem} {le : letenv} {v : val} :
    eval_expr S ge sp e m (v :: le) (Eletvar 0) v :=
  .eval_Eletvar _ 0 v rfl

private theorem evletvar1 {S : ExtSpec} {ge : genv} {sp : val} {e : Cminor.env} {m : Mem.mem} {le : letenv} {v w : val} :
    eval_expr S ge sp e m (w :: v :: le) (Eletvar 1) v :=
  .eval_Eletvar _ 1 v rfl


-- Lean: the four shapes of `splitlong2`.
private theorem splitlong2_cases (a b : expr) (f : expr → expr → expr → expr → expr) :
    (∃ h1 l1 h2 l2, a = Eop Omakelong (h1 ::: l1 ::: Enil) ∧ b = Eop Omakelong (h2 ::: l2 ::: Enil) ∧
      splitlong2 a b f = f h1 l1 h2 l2) ∨
    (∃ h1 l1, a = Eop Omakelong (h1 ::: l1 ::: Enil) ∧
      splitlong2 a b f = Elet b (f (lift h1) (lift l1)
        (Eop Ohighlong (Eletvar 0 ::: Enil)) (Eop Olowlong (Eletvar 0 ::: Enil)))) ∨
    (∃ h2 l2, b = Eop Omakelong (h2 ::: l2 ::: Enil) ∧
      splitlong2 a b f = Elet a (f (Eop Ohighlong (Eletvar 0 ::: Enil))
        (Eop Olowlong (Eletvar 0 ::: Enil)) (lift h2) (lift l2))) ∨
    splitlong2 a b f = Elet a (Elet (lift b)
        (f (Eop Ohighlong (Eletvar 1 ::: Enil)) (Eop Olowlong (Eletvar 1 ::: Enil))
           (Eop Ohighlong (Eletvar 0 ::: Enil)) (Eop Olowlong (Eletvar 0 ::: Enil)))) := by
  unfold splitlong2
  split
  · exact .inl ⟨_, _, _, _, rfl, rfl, rfl⟩
  · exact .inr (.inl ⟨_, _, rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨_, _, rfl, rfl⟩))
  · exact .inr (.inr (.inr rfl))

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

-- Rocq: Ltac DeclHelper := red in HELPERS; decompose [Logic.and] HELPERS; eauto.

theorem eval_helper :
  ∀ bf le id name sg args vargs vres,
  eval_exprlist S ge sp e m le args vargs →
  helper_declared prog id name sg →
  lookup_builtin_function name sg = some bf →
  builtin_function_sem bf vargs = some vres →
  eval_expr S ge sp e m le (Eexternal id sg args) vres := by
  intro bf le id name sg args vargs vres H H0 H1 H2
  obtain ⟨b, P, Q⟩ := (Genv.find_def_symbol prog id _).mp H0
  rw [← Genv.find_funct_ptr_iff] at Q
  refine eval_expr.eval_Eexternal le id sg args b (EF_runtime name sg) vargs vres P Q rfl H ?_
  show builtin_or_external_sem S name sg _ _ _ _ _ _
  unfold builtin_or_external_sem
  rw [H1]
  exact .known_builtin_sem_intro _ _ _ H2

theorem eval_helper_1 :
  ∀ bf le id name sg arg1 varg1 vres,
  eval_expr S ge sp e m le arg1 varg1 →
  helper_declared prog id name sg →
  lookup_builtin_function name sg = some bf →
  builtin_function_sem bf [varg1] = some vres →
  eval_expr S ge sp e m le (Eexternal id sg (arg1 ::: Enil)) vres := by
  intro bf le id name sg arg1 varg1 vres H H0 H1 H2
  exact eval_helper prog sp e m S bf le id name sg _ _ vres
    (.eval_Econs _ _ _ _ _ H (.eval_Enil _)) H0 H1 H2

theorem eval_helper_2 :
  ∀ bf le id name sg arg1 arg2 varg1 varg2 vres,
  eval_expr S ge sp e m le arg1 varg1 →
  eval_expr S ge sp e m le arg2 varg2 →
  helper_declared prog id name sg →
  lookup_builtin_function name sg = some bf →
  builtin_function_sem bf [varg1, varg2] = some vres →
  eval_expr S ge sp e m le (Eexternal id sg (arg1 ::: arg2 ::: Enil)) vres := by
  intro bf le id name sg arg1 arg2 varg1 varg2 vres H H' H0 H1 H2
  exact eval_helper prog sp e m S bf le id name sg _ _ vres
    (.eval_Econs _ _ _ _ _ H (.eval_Econs _ _ _ _ _ H' (.eval_Enil _))) H0 H1 H2

theorem eval_builtin_1 :
  ∀ bf le id sg arg1 varg1 vres,
  eval_expr S ge sp e m le arg1 varg1 →
  lookup_builtin_function id sg = some bf →
  builtin_function_sem bf [varg1] = some vres →
  eval_expr S ge sp e m le (Ebuiltin (EF_builtin id sg) (arg1 ::: Enil)) vres := by
  intro bf le id sg arg1 varg1 vres H H0 H1
  refine .eval_Ebuiltin le _ _ _ vres (.eval_Econs _ _ _ _ _ H (.eval_Enil _)) ?_
  show builtin_or_external_sem S id sg _ _ _ _ _ _
  unfold builtin_or_external_sem
  rw [H0]
  exact .known_builtin_sem_intro _ _ _ H1

theorem eval_builtin_2 :
  ∀ bf le id sg arg1 arg2 varg1 varg2 vres,
  eval_expr S ge sp e m le arg1 varg1 →
  eval_expr S ge sp e m le arg2 varg2 →
  lookup_builtin_function id sg = some bf →
  builtin_function_sem bf [varg1, varg2] = some vres →
  eval_expr S ge sp e m le (Ebuiltin (EF_builtin id sg) (arg1 ::: arg2 ::: Enil)) vres := by
  intro bf le id sg arg1 arg2 varg1 varg2 vres H H' H0 H1
  refine .eval_Ebuiltin le _ _ _ vres
    (.eval_Econs _ _ _ _ _ H (.eval_Econs _ _ _ _ _ H' (.eval_Enil _))) ?_
  show builtin_or_external_sem S id sg _ _ _ _ _ _
  unfold builtin_or_external_sem
  rw [H0]
  exact .known_builtin_sem_intro _ _ _ H1

def unary_constructor_sound (cstr : expr → expr) (sem : val → val) : Prop :=
  ∀ le a x,
  eval_expr S ge sp e m le a x →
  ∃ v, eval_expr S ge sp e m le (cstr a) v ∧ Val.lessdef (sem x) v

def binary_constructor_sound (cstr : expr → expr → expr) (sem : val → val → val) : Prop :=
  ∀ le a x b y,
  eval_expr S ge sp e m le a x →
  eval_expr S ge sp e m le b y →
  ∃ v, eval_expr S ge sp e m le (cstr a b) v ∧ Val.lessdef (sem x y) v

-- Rocq: Ltac EvalOp := eauto; match goal with ... end.
-- Lean: the evaluation derivations are built with the helpers below.

-- Lean: the two shapes of `splitlong`.
private theorem splitlong_cases (a : expr) (f : expr → expr → expr) :
    (∃ h l, a = Eop Omakelong (h ::: l ::: Enil) ∧ splitlong a f = f h l) ∨
    splitlong a f =
      Elet a (f (Eop Ohighlong (Eletvar 0 ::: Enil)) (Eop Olowlong (Eletvar 0 ::: Enil))) := by
  unfold splitlong
  split
  · exact .inl ⟨_, _, rfl, rfl⟩
  · exact .inr rfl

private theorem longofwords_inv {v1 v2 : val} {n : int64} (h : Val.longofwords v1 v2 = Vlong n) :
    v1 = Vint (Int64.hiword n) ∧ v2 = Vint (Int64.loword n) := by
  cases v1 <;> cases v2 <;> simp only [Val.longofwords, reduceCtorEq] at h
  · rename_i a b
    injection h with h
    subst h
    rw [Int64.hi_ofwords, Int64.lo_ofwords]
    exact ⟨rfl, rfl⟩

theorem eval_splitlong :
  ∀ le a (f : expr → expr → expr) v (sem : val → val),
  (∀ le a b x y,
   eval_expr S ge sp e m le a x →
   eval_expr S ge sp e m le b y →
   ∃ v, eval_expr S ge sp e m le (f a b) v ∧
             (∀ p q, x = Vint p → y = Vint q → v = sem (Vlong (Int64.ofwords p q)))) →
  (match v with | Vlong _ => True | _ => sem v = Vundef) →
  eval_expr S ge sp e m le a v →
  ∃ v', eval_expr S ge sp e m le (splitlong a f) v' ∧ Val.lessdef (sem v) v' := by
  intro le a f v sem EXEC UNDEF H
  rcases splitlong_cases a f with ⟨h, l, rfl, hs⟩ | hs
  · rw [hs]
    obtain ⟨v1, v0, H2, H3, hop⟩ := inv2 H
    obtain ⟨v', A, B⟩ := EXEC le h l v1 v0 H2 H3
    refine ⟨v', A, ?_⟩
    simp only [eval_operation, Option.some.injEq] at hop
    subst hop
    cases v1 <;> cases v0 <;>
      first
      | (rename_i p q; rw [B p q rfl rfl]; exact .lessdef_refl _)
      | (simp only [Val.longofwords] at UNDEF ⊢; rw [UNDEF]; exact .lessdef_undef _)
  · rw [hs]
    obtain ⟨v', A, B⟩ := EXEC (v :: le) (Eop Ohighlong (Eletvar 0 ::: Enil))
      (Eop Olowlong (Eletvar 0 ::: Enil)) (Val.hiword v) (Val.loword v)
      (ev1 evletvar0 rfl) (ev1 evletvar0 rfl)
    refine ⟨v', .eval_Elet le _ _ v v' H A, ?_⟩
    cases v <;>
      first
      | (rw [B _ _ rfl rfl, Int64.ofwords_recompose]; exact .lessdef_refl _)
      | (simp only at UNDEF; rw [UNDEF]; exact .lessdef_undef _)

theorem eval_splitlong_strict :
  ∀ le a (f : expr → expr → expr) va v,
  eval_expr S ge sp e m le a (Vlong va) →
  (∀ le a1 a2,
     eval_expr S ge sp e m le a1 (Vint (Int64.hiword va)) →
     eval_expr S ge sp e m le a2 (Vint (Int64.loword va)) →
     eval_expr S ge sp e m le (f a1 a2) v) →
  eval_expr S ge sp e m le (splitlong a f) v := by
  intro le a f va v H H0
  rcases splitlong_cases a f with ⟨h, l, rfl, hs⟩ | hs
  · rw [hs]
    obtain ⟨v1, v0, H2, H3, hop⟩ := inv2 H
    simp only [eval_operation, Option.some.injEq] at hop
    obtain ⟨rfl, rfl⟩ := longofwords_inv hop
    exact H0 le h l H2 H3
  · rw [hs]
    exact .eval_Elet le _ _ _ v H (H0 _ _ _ (ev1 evletvar0 rfl) (ev1 evletvar0 rfl))

theorem eval_splitlong2 :
  ∀ le a b (f : expr → expr → expr → expr → expr) va vb (sem : val → val → val),
  (∀ le a1 a2 b1 b2 x1 x2 y1 y2,
   eval_expr S ge sp e m le a1 x1 →
   eval_expr S ge sp e m le a2 x2 →
   eval_expr S ge sp e m le b1 y1 →
   eval_expr S ge sp e m le b2 y2 →
   ∃ v,
     eval_expr S ge sp e m le (f a1 a2 b1 b2) v ∧
     (∀ p1 p2 q1 q2,
       x1 = Vint p1 → x2 = Vint p2 → y1 = Vint q1 → y2 = Vint q2 →
       v = sem (Vlong (Int64.ofwords p1 p2)) (Vlong (Int64.ofwords q1 q2)))) →
  (match va, vb with | Vlong _, Vlong _ => True | _, _ => sem va vb = Vundef) →
  eval_expr S ge sp e m le a va →
  eval_expr S ge sp e m le b vb →
  ∃ v, eval_expr S ge sp e m le (splitlong2 a b f) v ∧ Val.lessdef (sem va vb) v := by
  intro le a b f va vb sem EXEC UNDEF Ha Hb
  -- Lean: `sem va vb` is below every result when `va` or `vb` is not a long.
  have UND : ∀ v, (∀ p q, va = Vlong p → vb = Vlong q → v = sem va vb) →
      Val.lessdef (sem va vb) v := by
    intro v hv
    cases va <;> cases vb <;>
      first
      | (rw [← hv _ _ rfl rfl]; exact .lessdef_refl _)
      | (simp only at UNDEF; rw [UNDEF]; exact .lessdef_undef _)
  rcases splitlong2_cases a b f with ⟨h1, l1, h2, l2, rfl, rfl, hs⟩ | ⟨h1, l1, rfl, hs⟩ |
      ⟨h2, l2, rfl, hs⟩ | hs <;> rw [hs]
  · obtain ⟨v1, v0, A1, A0, hopa⟩ := inv2 Ha
    obtain ⟨v2, v3, B2, B3, hopb⟩ := inv2 Hb
    obtain ⟨v, A, B⟩ := EXEC le h1 l1 h2 l2 v1 v0 v2 v3 A1 A0 B2 B3
    refine ⟨v, A, UND v ?_⟩
    intro p q hp hq
    simp only [eval_operation, Option.some.injEq] at hopa hopb
    subst hp hq
    obtain ⟨rfl, rfl⟩ := longofwords_inv hopa
    obtain ⟨rfl, rfl⟩ := longofwords_inv hopb
    rw [B _ _ _ _ rfl rfl rfl rfl, Int64.ofwords_recompose, Int64.ofwords_recompose]
  · obtain ⟨v1, v0, A1, A0, hopa⟩ := inv2 Ha
    obtain ⟨v, A, B⟩ := EXEC (vb :: le) (lift h1) (lift l1) (Eop Ohighlong (Eletvar 0 ::: Enil))
      (Eop Olowlong (Eletvar 0 ::: Enil)) v1 v0 (Val.hiword vb) (Val.loword vb)
      (eval_lift S ge sp e m le h1 v1 vb A1) (eval_lift S ge sp e m le l1 v0 vb A0)
      (ev1 evletvar0 rfl) (ev1 evletvar0 rfl)
    refine ⟨v, .eval_Elet le _ _ _ _ Hb A, UND v ?_⟩
    intro p q hp hq
    simp only [eval_operation, Option.some.injEq] at hopa
    subst hp hq
    obtain ⟨rfl, rfl⟩ := longofwords_inv hopa
    rw [B _ _ _ _ rfl rfl rfl rfl, Int64.ofwords_recompose, Int64.ofwords_recompose]
  · obtain ⟨v2, v3, B2, B3, hopb⟩ := inv2 Hb
    obtain ⟨v, A, B⟩ := EXEC (va :: le) (Eop Ohighlong (Eletvar 0 ::: Enil))
      (Eop Olowlong (Eletvar 0 ::: Enil)) (lift h2) (lift l2) (Val.hiword va) (Val.loword va) v2 v3
      (ev1 evletvar0 rfl) (ev1 evletvar0 rfl)
      (eval_lift S ge sp e m le h2 v2 va B2) (eval_lift S ge sp e m le l2 v3 va B3)
    refine ⟨v, .eval_Elet le _ _ _ _ Ha A, UND v ?_⟩
    intro p q hp hq
    simp only [eval_operation, Option.some.injEq] at hopb
    subst hp hq
    obtain ⟨rfl, rfl⟩ := longofwords_inv hopb
    rw [B _ _ _ _ rfl rfl rfl rfl, Int64.ofwords_recompose, Int64.ofwords_recompose]
  · obtain ⟨v, A, B⟩ := EXEC (vb :: va :: le) (Eop Ohighlong (Eletvar 1 ::: Enil))
      (Eop Olowlong (Eletvar 1 ::: Enil)) (Eop Ohighlong (Eletvar 0 ::: Enil))
      (Eop Olowlong (Eletvar 0 ::: Enil)) (Val.hiword va) (Val.loword va)
      (Val.hiword vb) (Val.loword vb)
      (ev1 evletvar1 rfl) (ev1 evletvar1 rfl) (ev1 evletvar0 rfl) (ev1 evletvar0 rfl)
    refine ⟨v, .eval_Elet le _ _ _ _ Ha
      (.eval_Elet _ _ _ _ _ (eval_lift S ge sp e m le b vb va Hb) A), UND v ?_⟩
    intro p q hp hq
    subst hp hq
    rw [B _ _ _ _ rfl rfl rfl rfl, Int64.ofwords_recompose, Int64.ofwords_recompose]

theorem eval_splitlong2_strict :
  ∀ le a b (f : expr → expr → expr → expr → expr) va vb v,
  eval_expr S ge sp e m le a (Vlong va) →
  eval_expr S ge sp e m le b (Vlong vb) →
  (∀ le a1 a2 b1 b2,
     eval_expr S ge sp e m le a1 (Vint (Int64.hiword va)) →
     eval_expr S ge sp e m le a2 (Vint (Int64.loword va)) →
     eval_expr S ge sp e m le b1 (Vint (Int64.hiword vb)) →
     eval_expr S ge sp e m le b2 (Vint (Int64.loword vb)) →
     eval_expr S ge sp e m le (f a1 a2 b1 b2) v) →
  eval_expr S ge sp e m le (splitlong2 a b f) v := by
  intro le a b f va vb v Ha Hb H1
  rcases splitlong2_cases a b f with ⟨h1, l1, h2, l2, rfl, rfl, hs⟩ | ⟨h1, l1, rfl, hs⟩ |
      ⟨h2, l2, rfl, hs⟩ | hs <;> rw [hs]
  · obtain ⟨v1, v0, A1, A0, hopa⟩ := inv2 Ha
    obtain ⟨v2, v3, B2, B3, hopb⟩ := inv2 Hb
    simp only [eval_operation, Option.some.injEq] at hopa hopb
    obtain ⟨rfl, rfl⟩ := longofwords_inv hopa
    obtain ⟨rfl, rfl⟩ := longofwords_inv hopb
    exact H1 le h1 l1 h2 l2 A1 A0 B2 B3
  · obtain ⟨v1, v0, A1, A0, hopa⟩ := inv2 Ha
    simp only [eval_operation, Option.some.injEq] at hopa
    obtain ⟨rfl, rfl⟩ := longofwords_inv hopa
    exact .eval_Elet le _ _ _ _ Hb (H1 _ _ _ _ _ (eval_lift S ge sp e m le h1 _ _ A1)
      (eval_lift S ge sp e m le l1 _ _ A0) (ev1 evletvar0 rfl) (ev1 evletvar0 rfl))
  · obtain ⟨v2, v3, B2, B3, hopb⟩ := inv2 Hb
    simp only [eval_operation, Option.some.injEq] at hopb
    obtain ⟨rfl, rfl⟩ := longofwords_inv hopb
    exact .eval_Elet le _ _ _ _ Ha (H1 _ _ _ _ _ (ev1 evletvar0 rfl) (ev1 evletvar0 rfl)
      (eval_lift S ge sp e m le h2 _ _ B2) (eval_lift S ge sp e m le l2 _ _ B3))
  · exact .eval_Elet le _ _ _ _ Ha
      (.eval_Elet _ _ _ _ _ (eval_lift S ge sp e m le b _ _ Hb)
        (H1 _ _ _ _ _ (ev1 evletvar1 rfl) (ev1 evletvar1 rfl) (ev1 evletvar0 rfl)
          (ev1 evletvar0 rfl)))

theorem is_longconst_sound :
  ∀ le a x n,
  is_longconst a = some n →
  eval_expr S ge sp e m le a x →
  x = Vlong n := by
  intro le a x n LC H
  unfold is_longconst at LC
  split at LC
  · cases LC
    obtain ⟨v1, v0, A1, A0, hop⟩ := inv2 H
    have h1 := inv0 A1
    have h0 := inv0 A0
    simp only [eval_operation, Option.some.injEq] at hop h1 h0
    subst h1 h0
    exact hop.symm
  · cases LC

theorem is_longconst_zero_sound :
  ∀ le a x,
  is_longconst_zero a = true →
  eval_expr S ge sp e m le a x →
  x = Vlong Int64.zero := by
  intro le a x H H0
  unfold is_longconst_zero at H
  cases E : is_longconst a with
  | none => rw [E] at H; cases H
  | some n =>
    rw [E] at H
    have := Int64.eq_spec n Int64.zero
    simp only at H
    rw [H] at this
    subst this
    exact is_longconst_sound prog sp e m S le a x _ E H0

theorem eval_lowlong : unary_constructor_sound prog sp e m S lowlong Val.loword := by
  intro le a x H
  unfold lowlong
  split
  · obtain ⟨v1, v0, _, A0, hop⟩ := inv2 H
    refine ⟨v0, A0, ?_⟩
    simp only [eval_operation, Option.some.injEq] at hop
    subst hop
    cases v1 <;> cases v0 <;> simp only [Val.longofwords, Val.loword] <;>
      first | exact .lessdef_undef _ | (rw [Int64.lo_ofwords]; exact .lessdef_refl _)
  · exact ⟨Val.loword x, ev1 H rfl, .lessdef_refl _⟩

theorem eval_highlong : unary_constructor_sound prog sp e m S highlong Val.hiword := by
  intro le a x H
  unfold highlong
  split
  · obtain ⟨v1, v0, A1, _, hop⟩ := inv2 H
    refine ⟨v1, A1, ?_⟩
    simp only [eval_operation, Option.some.injEq] at hop
    subst hop
    cases v1 <;> cases v0 <;> simp only [Val.longofwords, Val.hiword] <;>
      first | exact .lessdef_undef _ | (rw [Int64.hi_ofwords]; exact .lessdef_refl _)
  · exact ⟨Val.hiword x, ev1 H rfl, .lessdef_refl _⟩

theorem eval_longconst :
  ∀ le n, eval_expr S ge sp e m le (longconst n) (Vlong n) := by
  intro le n
  refine ev2 (ev0 rfl) (ev0 rfl) ?_
  simp only [eval_operation, Val.longofwords, Int64.ofwords_recompose]

theorem eval_intoflong : unary_constructor_sound prog sp e m S intoflong Val.loword :=
  eval_lowlong prog sp e m S

theorem eval_longofintu : unary_constructor_sound prog sp e m S longofintu Val.longofintu := by
  intro le a x H
  refine ⟨_, ev2 (ev0 rfl) H rfl, ?_⟩
  cases x <;> simp only [Val.longofintu, Val.longofwords] <;> try exact .lessdef_undef _
  rename_i i
  rw [Int64.ofwords_add]
  have : Int.unsigned (Int.zero : Int.int) = 0 := Int.unsigned_zero
  rw [this, _root_.Int.zero_mul, _root_.Int.zero_add]
  exact .lessdef_refl _

theorem eval_longofint : unary_constructor_sound prog sp e m S longofint Val.longofint := by
  intro le a x H
  unfold longofint
  split
  · have h := inv0 H
    simp only [eval_operation, Option.some.injEq] at h
    subst h
    exact ⟨_, eval_longconst prog sp e m S le _, .lessdef_refl _⟩
  · obtain ⟨v1, A, B⟩ := eval_shrimm (Genv.globalenv prog) sp e m S (Int.repr 31) (x :: le)
      (Eletvar 0) x evletvar0
    refine ⟨_, .eval_Elet le _ _ x _ H (ev2 A evletvar0 rfl), ?_⟩
    cases x <;> simp only [Val.longofint, Val.longofwords] <;> try exact .lessdef_undef _
    rename_i i
    simp only [Val.shr, show Int.ltu (Int.repr 31) Int.iwordsize = true from rfl, if_true] at B
    cases B
    suffices Int64.ofwords (Int.shr i (Int.repr 31)) i = Int64.repr (Int.signed i) by
      show Val.lessdef _ (Vlong (Int64.ofwords _ _)); rw [this]; exact .lessdef_refl _
    apply Int64.same_bits_eq; intro i0 hi0
    have h64 : Int64.zwordsize = 64 := rfl
    have h32 : Int.zwordsize = 32 := rfl
    rw [Int64.testbit_repr _ _ hi0, Int64.bits_ofwords _ _ _ hi0, Int.bits_signed _ _ hi0.1]
    rw [h64] at hi0
    rw [h32]
    by_cases c : i0 < 32
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c, Int.bits_shr _ _ _ ⟨by omega, by rw [h32]; omega⟩, h32]
      have : Int.unsigned (Int.repr 31 : Int.int) = 31 := rfl
      rw [this]
      split <;> (try congr 1) <;> omega

theorem eval_negl : unary_constructor_sound prog sp e m S negl Val.negl := by
  intro le a x H
  unfold negl
  cases E : is_longconst a with
  | some n =>
    refine ⟨_, eval_longconst prog sp e m S le _, ?_⟩
    rw [is_longconst_sound prog sp e m S le a x n E H]
    exact .lessdef_refl _
  | none =>
    refine ⟨Val.negl x, eval_builtin_1 prog sp e m S (BI_standard .BI_negl) le _ _ _ _ _ H (by decide) ?_,
      .lessdef_refl _⟩
    cases x <;> rfl

theorem eval_notl : unary_constructor_sound prog sp e m S notl Val.notl := by
  intro le a x H
  unfold notl
  refine eval_splitlong prog sp e m S le a _ x Val.notl ?_ (by cases x <;> trivial) H
  intro le a b x y H0 H1
  obtain ⟨va, A, B⟩ := eval_notint (Genv.globalenv prog) sp e m S le a x H0
  obtain ⟨vb, C, D⟩ := eval_notint (Genv.globalenv prog) sp e m S le b y H1
  refine ⟨Val.longofwords va vb, ev2 A C rfl, ?_⟩
  intro p q hp hq
  subst hp hq
  cases B; cases D
  simp only [Val.notint, Val.longofwords, Val.notl]
  rw [show Int.not p = Int.xor p Int.mone from rfl, show Int.not q = Int.xor q Int.mone from rfl,
    ← Int64.decompose_xor]
  rfl

include HELPERS in
theorem eval_longoffloat :
  ∀ le a x y,
  eval_expr S ge sp e m le a x →
  Val.longoffloat x = some y →
  ∃ v, eval_expr S ge sp e m le (longoffloat (hf := hf) a) v ∧ Val.lessdef y v := by
  intro le a x y H H0
  refine ⟨y, eval_helper_1 prog sp e m S (BI_standard .BI_i64_dtos) le _ _ _ _ _ _ H HELPERS.1 (by decide) ?_,
    .lessdef_refl _⟩
  cases x <;> simp only [Val.longoffloat] at H0 <;> try cases H0
  show Option.map Vlong _ = _
  rw [← H0]; simp only [option_map]; split <;> simp_all

include HELPERS in
theorem eval_longuoffloat :
  ∀ le a x y,
  eval_expr S ge sp e m le a x →
  Val.longuoffloat x = some y →
  ∃ v, eval_expr S ge sp e m le (longuoffloat (hf := hf) a) v ∧ Val.lessdef y v := by
  intro le a x y H H0
  refine ⟨y, eval_helper_1 prog sp e m S (BI_standard .BI_i64_dtou) le _ _ _ _ _ _ H HELPERS.2.1 (by decide) ?_,
    .lessdef_refl _⟩
  cases x <;> simp only [Val.longuoffloat] at H0 <;> try cases H0
  show Option.map Vlong _ = _
  rw [← H0]; simp only [option_map]; split <;> simp_all

include HELPERS in
theorem eval_floatoflong :
  ∀ le a x y,
  eval_expr S ge sp e m le a x →
  Val.floatoflong x = some y →
  ∃ v, eval_expr S ge sp e m le (floatoflong (hf := hf) a) v ∧ Val.lessdef y v := by
  intro le a x y H H0
  refine ⟨y, eval_helper_1 prog sp e m S (BI_standard .BI_i64_stod) le _ _ _ _ _ _ H HELPERS.2.2.1 (by decide) ?_,
    .lessdef_refl _⟩
  cases x <;> simp only [Val.floatoflong] at H0 <;> cases H0
  rfl

include HELPERS in
theorem eval_floatoflongu :
  ∀ le a x y,
  eval_expr S ge sp e m le a x →
  Val.floatoflongu x = some y →
  ∃ v, eval_expr S ge sp e m le (floatoflongu (hf := hf) a) v ∧ Val.lessdef y v := by
  intro le a x y H H0
  refine ⟨y, eval_helper_1 prog sp e m S (BI_standard .BI_i64_utod) le _ _ _ _ _ _ H HELPERS.2.2.2.1 (by decide)
    ?_, .lessdef_refl _⟩
  cases x <;> simp only [Val.floatoflongu] at H0 <;> cases H0
  rfl

include HELPERS in
theorem eval_longofsingle :
  ∀ le a x y,
  eval_expr S ge sp e m le a x →
  Val.longofsingle x = some y →
  ∃ v, eval_expr S ge sp e m le (longofsingle (hf := hf) a) v ∧ Val.lessdef y v := by
  intro le a x y H H0
  unfold longofsingle
  cases x <;> simp only [Val.longofsingle] at H0 <;> try cases H0
  rename_i f
  obtain ⟨v, A, B⟩ := eval_floatofsingle (Genv.globalenv prog) sp e m S le a _ H
  cases B
  exact eval_longoffloat prog hf HELPERS sp e m S le _ _ y A H0

include HELPERS in
theorem eval_longuofsingle :
  ∀ le a x y,
  eval_expr S ge sp e m le a x →
  Val.longuofsingle x = some y →
  ∃ v, eval_expr S ge sp e m le (longuofsingle (hf := hf) a) v ∧ Val.lessdef y v := by
  intro le a x y H H0
  unfold longuofsingle
  cases x <;> simp only [Val.longuofsingle] at H0 <;> try cases H0
  rename_i f
  obtain ⟨v, A, B⟩ := eval_floatofsingle (Genv.globalenv prog) sp e m S le a _ H
  cases B
  exact eval_longuoffloat prog hf HELPERS sp e m S le _ _ y A H0

include HELPERS in
theorem eval_singleoflong :
  ∀ le a x y,
  eval_expr S ge sp e m le a x →
  Val.singleoflong x = some y →
  ∃ v, eval_expr S ge sp e m le (singleoflong (hf := hf) a) v ∧ Val.lessdef y v := by
  intro le a x y H H0
  refine ⟨y, eval_helper_1 prog sp e m S (BI_standard .BI_i64_stof) le _ _ _ _ _ _ H HELPERS.2.2.2.2.1 (by decide)
    ?_, .lessdef_refl _⟩
  cases x <;> simp only [Val.singleoflong] at H0 <;> cases H0
  rfl

include HELPERS in
theorem eval_singleoflongu :
  ∀ le a x y,
  eval_expr S ge sp e m le a x →
  Val.singleoflongu x = some y →
  ∃ v, eval_expr S ge sp e m le (singleoflongu (hf := hf) a) v ∧ Val.lessdef y v := by
  intro le a x y H H0
  refine ⟨y, eval_helper_1 prog sp e m S (BI_standard .BI_i64_utof) le _ _ _ _ _ _ H
    HELPERS.2.2.2.2.2.1 (by decide) ?_, .lessdef_refl _⟩
  cases x <;> simp only [Val.singleoflongu] at H0 <;> cases H0
  rfl

-- Lean: the bitwise operators, componentwise on the two halves.
private theorem eval_bitwisel {opl : expr → expr → expr} {op32 : val → val → val}
    {fop : Int.int → Int.int → Int.int} {semop : int64 → int64 → int64} {sem : val → val → val}
    (hop : SelectOpproof.binary_constructor_sound (Genv.globalenv prog) sp e m S opl op32)
    (hint : ∀ p q, op32 (Vint p) (Vint q) = Vint (fop p q))
    (hdec : ∀ p1 p2 q1 q2, Int64.ofwords (fop p1 q1) (fop p2 q2) =
      semop (Int64.ofwords p1 p2) (Int64.ofwords q1 q2))
    (hsem : ∀ x y, sem (Vlong x) (Vlong y) = Vlong (semop x y))
    (hund : ∀ x y, (match x, y with | Vlong _, Vlong _ => True | _, _ => sem x y = Vundef)) :
    binary_constructor_sound prog sp e m S
      (fun e1 e2 => splitlong2 e1 e2 (fun h1 l1 h2 l2 => makelong (opl h1 h2) (opl l1 l2))) sem := by
  intro le a x b y H H0
  refine eval_splitlong2 prog sp e m S le a b _ x y sem ?_ (hund x y) H H0
  intro le a1 a2 b1 b2 x1 x2 y1 y2 H1 H2 H3 H4
  obtain ⟨va, A, B⟩ := hop le a1 x1 b1 y1 H1 H3
  obtain ⟨vb, C, D⟩ := hop le a2 x2 b2 y2 H2 H4
  refine ⟨Val.longofwords va vb, ev2 A C rfl, ?_⟩
  intro p1 p2 q1 q2 h1 h2 h3 h4
  subst h1 h2 h3 h4
  rw [hint] at B D
  cases B; cases D
  simp only [Val.longofwords, hsem, hdec]

theorem eval_andl : binary_constructor_sound prog sp e m S andl Val.andl :=
  eval_bitwisel prog sp e m S (fop := Int.and) (semop := Int64.and)
    (eval_and (Genv.globalenv prog) sp e m S) (fun _ _ => rfl)
    (fun p1 p2 q1 q2 => (Int64.decompose_and p1 p2 q1 q2).symm) (fun _ _ => rfl)
    (fun x y => by cases x <;> cases y <;> trivial)

theorem eval_orl : binary_constructor_sound prog sp e m S orl Val.orl :=
  eval_bitwisel prog sp e m S (fop := Int.or) (semop := Int64.or)
    (eval_or (Genv.globalenv prog) sp e m S) (fun _ _ => rfl)
    (fun p1 p2 q1 q2 => (Int64.decompose_or p1 p2 q1 q2).symm) (fun _ _ => rfl)
    (fun x y => by cases x <;> cases y <;> trivial)

theorem eval_xorl : binary_constructor_sound prog sp e m S xorl Val.xorl :=
  eval_bitwisel prog sp e m S (fop := Int.xor) (semop := Int64.xor)
    (eval_xor (Genv.globalenv prog) sp e m S) (fun _ _ => rfl)
    (fun p1 p2 q1 q2 => (Int64.decompose_xor p1 p2 q1 q2).symm) (fun _ _ => rfl)
    (fun x y => by cases x <;> cases y <;> trivial)

theorem is_intconst_sound :
  ∀ le a x n,
  is_intconst a = some n →
  eval_expr S ge sp e m le a x →
  x = Vint n := by
  intro le a x n LC H
  unfold is_intconst at LC
  split at LC
  · cases LC
    have h := inv0 H
    simp only [eval_operation, Option.some.injEq] at h
    exact h.symm
  · cases LC

theorem eval_shift_imm :
  ∀ (P : expr → Prop) n a0 a1 a2 a3,
  (n = Int.zero → P a0) →
  (0 ≤ Int.unsigned n ∧ Int.unsigned n < Int.zwordsize →
   Int.ltu n Int.iwordsize = true →
   Int.ltu (Int.sub Int.iwordsize n) Int.iwordsize = true →
   Int.ltu n Int64.iwordsize' = true →
   P a1) →
  (Int.zwordsize ≤ Int.unsigned n ∧ Int.unsigned n < Int64.zwordsize →
   Int.ltu (Int.sub n Int.iwordsize) Int.iwordsize = true →
   P a2) →
  P a3 →
  P (if Int.eq n Int.zero then a0
     else if Int.ltu n Int.iwordsize then a1
     else if Int.ltu n Int64.iwordsize' then a2
     else a3) := by
  intro P n a0 a1 a2 a3 A0 A1 A2 A3
  have hlt := n.isLt
  have hu : Int.unsigned n = (n.toNat : _root_.Int) := rfl
  have hz : Int.zwordsize = 32 := rfl
  have hz64 : Int64.zwordsize = 64 := rfl
  have hltu : ∀ x y : Int.int, Int.ltu x y = decide (x.toNat < y.toNat) := by
    intro x y; simp [Wrd.ltu, Wrd.unsigned]
  have hiwn : (Int.iwordsize : Int.int).toNat = 32 := by decide
  have hiwn' : (Int64.iwordsize' : Int.int).toNat = 64 := by decide
  simp only [hltu, hu, hz, hz64, hiwn, hiwn'] at A1 A2 ⊢
  by_cases h0 : Int.eq n Int.zero = true
  · rw [if_pos h0]
    apply A0
    have := Int.eq_spec n Int.zero
    rw [h0] at this; exact this
  rw [if_neg h0]
  have hne : n.toNat ≠ 0 := by
    intro hn; apply h0
    have : n = Int.zero := BitVec.eq_of_toNat_eq (by rw [hn]; rfl)
    rw [this]; exact Int.eq_true _
  by_cases h1 : n.toNat < 32
  · rw [if_pos (by simpa using h1)]
    apply A1 ⟨by omega, by omega⟩ (by simpa using h1) (by simp; omega) (by simp; omega)
  · rw [if_neg (by simpa using h1)]
    by_cases h2 : n.toNat < 64
    · rw [if_pos (by simpa using h2)]
      apply A2 ⟨by omega, by omega⟩ (by simp; omega)
    · rw [if_neg (by simpa using h2)]
      exact A3

-- Lean: a value less defined than a defined value is that value.
private theorem lessdef_vint {k : Int.int} {v : val} (h : Val.lessdef (Vint k) v) : v = Vint k := by
  cases h; rfl

private theorem lessdef_vlong {k : int64} {v : val} (h : Val.lessdef (Vlong k) v) : v = Vlong k := by
  cases h; rfl

include HELPERS in
theorem eval_shllimm :
  ∀ n,
  unary_constructor_sound prog sp e m S (fun e => shllimm (hf := hf) e n)
    (fun v => Val.shll v (Vint n)) := by
  intro n le a x H
  unfold shllimm
  apply eval_shift_imm (P := fun c => ∃ v, eval_expr S ge sp e m le c v ∧ Val.lessdef (Val.shll x (Vint n)) v)
  · -- n = 0
    intro hn; subst hn
    refine ⟨x, H, ?_⟩
    cases x <;> try exact .lessdef_undef _
    rename_i i
    have : Int64.shl' i Int.zero = i := by simp [Int64.shl', Int.zero]
    simp only [Val.shll, show Int.ltu Int.zero Int64.iwordsize' = true from rfl, if_true, this]
    exact .lessdef_refl _
  · -- 0 < n < 32
    intro H1 H2 H3 H4
    refine eval_splitlong prog sp e m S le a _ x (fun x => Val.shll x (Vint n)) ?_
      (by cases x <;> trivial) H
    intro le a b x y H0 H5
    obtain ⟨v1, A1, B1⟩ := eval_shlimm ge sp e m S n le a x H0
    obtain ⟨v2, A2, B2⟩ := eval_shlimm ge sp e m S n le b y H5
    obtain ⟨v3, A3, B3⟩ := eval_shruimm ge sp e m S (Int.sub Int.iwordsize n) le b y H5
    obtain ⟨v4, A4, B4⟩ := eval_or ge sp e m S le _ v1 _ v3 A1 A3
    refine ⟨Val.longofwords v4 v2, ev2 A4 A2 rfl, ?_⟩
    intro p q hp hq
    subst hp hq
    simp only [Val.shl, Val.shru, H2, H3, if_true] at B1 B2 B3
    rw [lessdef_vint B1, lessdef_vint B3] at B4
    rw [lessdef_vint B2, lessdef_vint B4]
    simp only [Val.longofwords, Val.shll, H4, if_true]
    rw [Int64.decompose_shl_1 _ _ _ H1]
  · -- 32 <= n < 64
    intro H1 H2
    obtain ⟨v1, A1, B1⟩ := eval_lowlong prog sp e m S le a x H
    obtain ⟨v2, A2, B2⟩ := eval_shlimm ge sp e m S (Int.sub n Int.iwordsize) le _ v1 A1
    refine ⟨_, ev2 A2 (ev0 rfl) rfl, ?_⟩
    cases x <;> simp only [Val.shll] <;> try exact .lessdef_undef _
    rename_i i
    split
    · rename_i h64
      simp only [Val.loword] at B1
      rw [lessdef_vint B1] at B2
      simp only [Val.shl, H2, if_true] at B2
      rw [lessdef_vint B2]
      simp only [Val.longofwords]
      rw [← Int64.decompose_shl_2 (Int64.hiword i) _ _ H1, Int64.ofwords_recompose]
      exact .lessdef_refl _
    · exact .lessdef_undef _
  · -- n >= 64
    refine ⟨_, eval_helper_2 prog sp e m S (BI_standard .BI_i64_shl) le _ _ _ _ _ _ _ _ H (ev0 rfl)
      HELPERS.2.2.2.2.2.2.2.2.2.2.1 (by decide) rfl, .lessdef_refl _⟩

include HELPERS in
theorem eval_shll : binary_constructor_sound prog sp e m S (shll (hf := hf)) Val.shll := by
  intro le a x b y H H0
  unfold shll
  cases IC : is_intconst b with
  | some n =>
    rw [is_intconst_sound prog sp e m S le b y n IC H0]
    exact eval_shllimm prog hf HELPERS sp e m S n le a x H
  | none =>
    exact ⟨_, eval_helper_2 prog sp e m S (BI_standard .BI_i64_shl) le _ _ _ _ _ _ _ _ H H0
      HELPERS.2.2.2.2.2.2.2.2.2.2.1 (by decide) rfl, .lessdef_refl _⟩

include HELPERS in
theorem eval_shrluimm :
  ∀ n,
  unary_constructor_sound prog sp e m S (fun e => shrluimm (hf := hf) e n)
    (fun v => Val.shrlu v (Vint n)) := by
  intro n le a x H
  unfold shrluimm
  apply eval_shift_imm (P := fun c => ∃ v, eval_expr S ge sp e m le c v ∧ Val.lessdef (Val.shrlu x (Vint n)) v)
  · -- n = 0
    intro hn; subst hn
    refine ⟨x, H, ?_⟩
    cases x <;> try exact .lessdef_undef _
    rename_i i
    have : Int64.shru' i Int.zero = i := by simp [Int64.shru', Int.zero]
    simp only [Val.shrlu, show Int.ltu Int.zero Int64.iwordsize' = true from rfl, if_true, this]
    exact .lessdef_refl _
  · -- 0 < n < 32
    intro H1 H2 H3 H4
    refine eval_splitlong prog sp e m S le a _ x (fun x => Val.shrlu x (Vint n)) ?_
      (by cases x <;> trivial) H
    intro le a b x y H0 H5
    obtain ⟨v1, A1, B1⟩ := eval_shruimm ge sp e m S n le b y H5
    obtain ⟨v2, A2, B2⟩ := eval_shruimm ge sp e m S n le a x H0
    obtain ⟨v3, A3, B3⟩ := eval_shlimm ge sp e m S (Int.sub Int.iwordsize n) le a x H0
    obtain ⟨v4, A4, B4⟩ := eval_or ge sp e m S le _ v1 _ v3 A1 A3
    refine ⟨Val.longofwords v2 v4, ev2 A2 A4 rfl, ?_⟩
    intro p q hp hq
    subst hp hq
    simp only [Val.shl, Val.shru, H2, H3, if_true] at B1 B2 B3
    rw [lessdef_vint B1, lessdef_vint B3] at B4
    rw [lessdef_vint B2, lessdef_vint B4]
    simp only [Val.longofwords, Val.shrlu, H4, if_true]
    rw [Int64.decompose_shru_1 _ _ _ H1]
  · -- 32 <= n < 64
    intro H1 H2
    obtain ⟨v1, A1, B1⟩ := eval_highlong prog sp e m S le a x H
    obtain ⟨v2, A2, B2⟩ := eval_shruimm ge sp e m S (Int.sub n Int.iwordsize) le _ v1 A1
    refine ⟨_, ev2 (ev0 rfl) A2 rfl, ?_⟩
    cases x <;> simp only [Val.shrlu] <;> try exact .lessdef_undef _
    rename_i i
    split
    · simp only [Val.hiword] at B1
      rw [lessdef_vint B1] at B2
      simp only [Val.shru, H2, if_true] at B2
      rw [lessdef_vint B2]
      simp only [Val.longofwords]
      rw [← Int64.decompose_shru_2 _ (Int64.loword i) _ H1, Int64.ofwords_recompose]
      exact .lessdef_refl _
    · exact .lessdef_undef _
  · -- n >= 64
    refine ⟨_, eval_helper_2 prog sp e m S (BI_standard .BI_i64_shr) le _ _ _ _ _ _ _ _ H (ev0 rfl)
      HELPERS.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rfl, .lessdef_refl _⟩

include HELPERS in
theorem eval_shrlu : binary_constructor_sound prog sp e m S (shrlu (hf := hf)) Val.shrlu := by
  intro le a x b y H H0
  unfold shrlu
  cases IC : is_intconst b with
  | some n =>
    rw [is_intconst_sound prog sp e m S le b y n IC H0]
    exact eval_shrluimm prog hf HELPERS sp e m S n le a x H
  | none =>
    exact ⟨_, eval_helper_2 prog sp e m S (BI_standard .BI_i64_shr) le _ _ _ _ _ _ _ _ H H0
      HELPERS.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rfl, .lessdef_refl _⟩

include HELPERS in
theorem eval_shrlimm :
  ∀ n,
  unary_constructor_sound prog sp e m S (fun e => shrlimm (hf := hf) e n)
    (fun v => Val.shrl v (Vint n)) := by
  intro n le a x H
  unfold shrlimm
  apply eval_shift_imm (P := fun c => ∃ v, eval_expr S ge sp e m le c v ∧ Val.lessdef (Val.shrl x (Vint n)) v)
  · -- n = 0
    intro hn; subst hn
    refine ⟨x, H, ?_⟩
    cases x <;> try exact .lessdef_undef _
    rename_i i
    have : Int64.shr' i Int.zero = i := by simp [Int64.shr', Int.zero]
    simp only [Val.shrl, show Int.ltu Int.zero Int64.iwordsize' = true from rfl, if_true, this]
    exact .lessdef_refl _
  · -- 0 < n < 32
    intro H1 H2 H3 H4
    refine eval_splitlong prog sp e m S le a _ x (fun x => Val.shrl x (Vint n)) ?_
      (by cases x <;> trivial) H
    intro le a b x y H0 H5
    obtain ⟨v1, A1, B1⟩ := eval_shruimm ge sp e m S n le b y H5
    obtain ⟨v2, A2, B2⟩ := eval_shrimm ge sp e m S n le a x H0
    obtain ⟨v3, A3, B3⟩ := eval_shlimm ge sp e m S (Int.sub Int.iwordsize n) le a x H0
    obtain ⟨v4, A4, B4⟩ := eval_or ge sp e m S le _ v1 _ v3 A1 A3
    refine ⟨Val.longofwords v2 v4, ev2 A2 A4 rfl, ?_⟩
    intro p q hp hq
    subst hp hq
    simp only [Val.shl, Val.shr, Val.shru, H2, H3, if_true] at B1 B2 B3
    rw [lessdef_vint B1, lessdef_vint B3] at B4
    rw [lessdef_vint B2, lessdef_vint B4]
    simp only [Val.longofwords, Val.shrl, H4, if_true]
    rw [Int64.decompose_shr_1 _ _ _ H1]
  · -- 32 <= n < 64
    intro H1 H2
    obtain ⟨v1, A1, B1⟩ := eval_highlong prog sp e m S le a x H
    have H2' : eval_expr S ge sp e m (v1 :: le) (Eletvar 0) v1 := evletvar0
    obtain ⟨v2, A2, B2⟩ := eval_shrimm ge sp e m S (Int.sub n Int.iwordsize) _ _ v1 H2'
    obtain ⟨v3, A3, B3⟩ := eval_shrimm ge sp e m S (Int.repr 31) _ _ v1 H2'
    refine ⟨_, .eval_Elet le _ _ _ _ A1 (ev2 A3 A2 rfl), ?_⟩
    cases x <;> simp only [Val.shrl] <;> try exact .lessdef_undef _
    rename_i i
    split
    · simp only [Val.hiword] at B1
      rw [lessdef_vint B1] at B2 B3
      simp only [Val.shr, H2, if_true, show Int.ltu (Int.repr 31) Int.iwordsize = true from rfl]
        at B2 B3
      rw [lessdef_vint B2, lessdef_vint B3]
      simp only [Val.longofwords]
      rw [← show Int.sub Int.iwordsize Int.one = Int.repr 31 by decide,
        ← Int64.decompose_shr_2 _ (Int64.loword i) _ H1, Int64.ofwords_recompose]
      exact .lessdef_refl _
    · exact .lessdef_undef _
  · -- n >= 64
    refine ⟨_, eval_helper_2 prog sp e m S (BI_standard .BI_i64_sar) le _ _ _ _ _ _ _ _ H (ev0 rfl)
      HELPERS.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rfl, .lessdef_refl _⟩

include HELPERS in
theorem eval_shrl : binary_constructor_sound prog sp e m S (shrl (hf := hf)) Val.shrl := by
  intro le a x b y H H0
  unfold shrl
  cases IC : is_intconst b with
  | some n =>
    rw [is_intconst_sound prog sp e m S le b y n IC H0]
    exact eval_shrlimm prog hf HELPERS sp e m S n le a x H
  | none =>
    exact ⟨_, eval_helper_2 prog sp e m S (BI_standard .BI_i64_sar) le _ _ _ _ _ _ _ _ H H0
      HELPERS.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rfl, .lessdef_refl _⟩

-- Lean: `Archi.ptr64 = true` on x86-64, so the premise `Archi.ptr64 = false` of the following
-- statements (Rocq's, for the 32-bit targets) never holds in this port.
private theorem ptr64_ne_false (h : Archi.ptr64 = false) : False := by
  simp [Archi.ptr64] at h

theorem eval_addl : Archi.ptr64 = false →
    binary_constructor_sound prog sp e m S addl Val.addl := by
  intro H
  exact (ptr64_ne_false H).elim

theorem eval_subl : Archi.ptr64 = false →
    binary_constructor_sound prog sp e m S subl Val.subl := by
  intro H
  exact (ptr64_ne_false H).elim

theorem eval_mull_base : binary_constructor_sound prog sp e m S mull_base Val.mull := by
  intro le a x b y H H0
  unfold mull_base
  refine eval_splitlong2 prog sp e m S le a b _ x y Val.mull ?_
    (by cases x <;> cases y <;> trivial) H H0
  intro le0 a1 a2 b1 b2 x1 x2 y1 y2 H1 H2 H3 H4
  let p := Val.mull' x2 y2
  let le1 := p :: le0
  have E1 : eval_expr S ge sp e m le1 (Eop Olowlong (Eletvar 0 ::: Enil)) (Val.loword p) :=
    ev1 evletvar0 rfl
  have E2 : eval_expr S ge sp e m le1 (Eop Ohighlong (Eletvar 0 ::: Enil)) (Val.hiword p) :=
    ev1 evletvar0 rfl
  obtain ⟨v3, E3, L3⟩ := eval_mul ge sp e m S le1 _ x2 _ y1
    (eval_lift S ge sp e m le0 a2 x2 p H2) (eval_lift S ge sp e m le0 b1 y1 p H3)
  obtain ⟨v4, E4, L4⟩ := eval_mul ge sp e m S le1 _ x1 _ y2
    (eval_lift S ge sp e m le0 a1 x1 p H1) (eval_lift S ge sp e m le0 b2 y2 p H4)
  obtain ⟨v5, E5, L5⟩ := eval_add ge sp e m S le1 _ _ _ _ E2 E3
  obtain ⟨v6, E6, L6⟩ := eval_add ge sp e m S le1 _ _ _ _ E5 E4
  refine ⟨Val.longofwords v6 (Val.loword p),
    .eval_Elet le0 _ _ p _ (eval_builtin_2 prog sp e m S (BI_standard .BI_mull) le0 _ _ _ _ _ _ _ H2 H4
      (by decide) rfl) (ev2 E6 E1 rfl), ?_⟩
  intro p1 p2 q1 q2 h1 h2 h3 h4
  subst h1 h2 h3 h4
  simp only [p, Val.mull', Val.mul, Val.hiword, Val.loword] at L3 L4 L5 L6 ⊢
  rw [lessdef_vint L3] at L5
  rw [lessdef_vint L5, lessdef_vint L4] at L6
  simp only [Val.add] at L6
  rw [lessdef_vint L6]
  simp only [Val.longofwords, Val.mull]
  rw [Int64.decompose_mul]

-- Lean: SplitLong's `mullimm` computes Rocq's `Int64.is_power2' n` as
-- `(Int64.is_power2 n).map (fun l => Int.repr (Int64.unsigned l))` (ADAPTATIONS BD23).
private theorem shl'_repr_unsigned (x l : int64) (h : l.toNat < 64) :
    Int64.shl' x (Int.repr (Int64.unsigned l)) = Wrd.shl x l := by
  have : (Int.repr (Int64.unsigned l) : Int.int).toNat = l.toNat := by
    simp only [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt]
    have : (l.toNat : _root_.Int) % ((2 ^ 32 : Nat) : _root_.Int) = (l.toNat : _root_.Int) :=
      _root_.Int.emod_eq_of_lt (by omega) (by omega)
    omega
  simp only [Int64.shl', Wrd.shl, this]

include HELPERS in
theorem eval_mullimm :
  ∀ n, unary_constructor_sound prog sp e m S (mullimm (hf := hf) n) (fun v => Val.mull v (Vlong n)) := by
  intro n le a x H
  unfold mullimm
  by_cases h0 : Int64.eq n Int64.zero = true
  · rw [if_pos h0]
    have := Int64.eq_spec n Int64.zero
    rw [h0] at this; subst this
    refine ⟨_, eval_longconst prog sp e m S le _, ?_⟩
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
  cases P2 : Int64.is_power2 n with
  | some l =>
    obtain ⟨v, A, B⟩ := eval_shllimm prog hf HELPERS sp e m S (Int.repr (Int64.unsigned l)) le a x H
    refine ⟨v, A, ?_⟩
    cases x <;> simp only [Val.mull] <;> try exact .lessdef_undef _
    rename_i i
    have hl : l.toNat < 64 := by
      have := Wrd.is_power2_rng n l P2
      simp only [Wrd.unsigned, Wrd.zwordsize] at this; omega
    show Val.lessdef (Vlong (Wrd.mul i n)) v
    rw [Wrd.mul_pow2 i n l P2, ← shl'_repr_unsigned i l hl]
    simp only [Val.shll] at B
    have hlt : Int.ltu (Int.repr (Int64.unsigned l)) Int64.iwordsize' = true := by
      have hiwn' : (Int64.iwordsize' : Int.int).toNat = 64 := by decide
      simp only [Int.ltu, Wrd.ltu, Wrd.unsigned, hiwn', decide_eq_true_eq, Int64.unsigned, Int.repr,
        Wrd.repr, BitVec.toNat_ofInt]
      omega
    rw [hlt] at B
    exact B
  | none =>
    exact eval_mull_base prog sp e m S le a x _ _ H (eval_longconst prog sp e m S le n)

include HELPERS in
theorem eval_mull : binary_constructor_sound prog sp e m S (mull (hf := hf)) Val.mull := by
  intro le a x b y H H0
  unfold mull
  cases LC1 : is_longconst a with
  | some p =>
    cases LC2 : is_longconst b with
    | some q =>
      rw [is_longconst_sound prog sp e m S le a x p LC1 H,
        is_longconst_sound prog sp e m S le b y q LC2 H0]
      exact ⟨_, eval_longconst prog sp e m S le _, .lessdef_refl _⟩
    | none =>
      rw [is_longconst_sound prog sp e m S le a x p LC1 H]
      have : Val.mull (Vlong p) y = Val.mull y (Vlong p) := by
        cases y <;> simp only [Val.mull]; rw [Int64.mul_commut]
      rw [this]
      exact eval_mullimm prog hf HELPERS sp e m S p le b y H0
  | none =>
    cases LC2 : is_longconst b with
    | some q =>
      rw [is_longconst_sound prog sp e m S le b y q LC2 H0]
      exact eval_mullimm prog hf HELPERS sp e m S q le a x H
    | none =>
      exact eval_mull_base prog sp e m S le a x b y H H0

include HELPERS in
theorem eval_mullhu :
  ∀ n, unary_constructor_sound prog sp e m S (fun a => mullhu (hf := hf) a n)
    (fun v => Val.mullhu v (Vlong n)) := by
  intro n le a x H
  refine ⟨_, eval_helper_2 prog sp e m S (BI_standard .BI_i64_umulh) le _ _ _ _ _ _ _ _ H
    (eval_longconst prog sp e m S le n) HELPERS.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) ?_,
    .lessdef_refl _⟩
  cases x <;> rfl

include HELPERS in
theorem eval_mullhs :
  ∀ n, unary_constructor_sound prog sp e m S (fun a => mullhs (hf := hf) a n)
    (fun v => Val.mullhs v (Vlong n)) := by
  intro n le a x H
  refine ⟨_, eval_helper_2 prog sp e m S (BI_standard .BI_i64_smulh) le _ _ _ _ _ _ _ _ H
    (eval_longconst prog sp e m S le n) HELPERS.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) ?_,
    .lessdef_refl _⟩
  cases x <;> rfl

theorem eval_shrxlimm :
  ∀ le a n x z,
  Archi.ptr64 = false →
  eval_expr S ge sp e m le a x →
  Val.shrxl x (Vint n) = some z →
  ∃ v, eval_expr S ge sp e m le (shrxlimm (hf := hf) a n) v ∧ Val.lessdef z v := by
  intro le a n x z H
  exact (ptr64_ne_false H).elim

include HELPERS in
theorem eval_divlu_base :
  ∀ le a b x y z,
  eval_expr S ge sp e m le a x →
  eval_expr S ge sp e m le b y →
  Val.divlu x y = some z →
  ∃ v, eval_expr S ge sp e m le (divlu_base (hf := hf) a b) v ∧ Val.lessdef z v := by
  intro le a b x y z H H0 H1
  exact ⟨_, eval_helper_2 prog sp e m S (BI_standard .BI_i64_udiv) le _ _ _ _ _ _ _ _ H H0
    HELPERS.2.2.2.2.2.2.2.1 (by decide) H1, .lessdef_refl _⟩

include HELPERS in
theorem eval_modlu_base :
  ∀ le a b x y z,
  eval_expr S ge sp e m le a x →
  eval_expr S ge sp e m le b y →
  Val.modlu x y = some z →
  ∃ v, eval_expr S ge sp e m le (modlu_base (hf := hf) a b) v ∧ Val.lessdef z v := by
  intro le a b x y z H H0 H1
  exact ⟨_, eval_helper_2 prog sp e m S (BI_standard .BI_i64_umod) le _ _ _ _ _ _ _ _ H H0
    HELPERS.2.2.2.2.2.2.2.2.2.1 (by decide) H1, .lessdef_refl _⟩

include HELPERS in
theorem eval_divls_base :
  ∀ le a b x y z,
  eval_expr S ge sp e m le a x →
  eval_expr S ge sp e m le b y →
  Val.divls x y = some z →
  ∃ v, eval_expr S ge sp e m le (divls_base (hf := hf) a b) v ∧ Val.lessdef z v := by
  intro le a b x y z H H0 H1
  exact ⟨_, eval_helper_2 prog sp e m S (BI_standard .BI_i64_sdiv) le _ _ _ _ _ _ _ _ H H0
    HELPERS.2.2.2.2.2.2.1 (by decide) H1, .lessdef_refl _⟩

include HELPERS in
theorem eval_modls_base :
  ∀ le a b x y z,
  eval_expr S ge sp e m le a x →
  eval_expr S ge sp e m le b y →
  Val.modls x y = some z →
  ∃ v, eval_expr S ge sp e m le (modls_base (hf := hf) a b) v ∧ Val.lessdef z v := by
  intro le a b x y z H H0 H1
  exact ⟨_, eval_helper_2 prog sp e m S (BI_standard .BI_i64_smod) le _ _ _ _ _ _ _ _ H H0
    HELPERS.2.2.2.2.2.2.2.2.1 (by decide) H1, .lessdef_refl _⟩

theorem decompose_cmpl_eq_zero :
  ∀ h l,
  Int64.eq (Int64.ofwords h l) Int64.zero = Int.eq (Int.or h l) Int.zero := by
  intro h l
  have hu := Int64.ofwords_add' l h
  have h2p : two_p 32 = 4294967296 := by decide
  rw [h2p] at hu
  have e1 : Int64.ofwords h l = Int64.zero ↔ h = Int.zero ∧ l = Int.zero := by
    constructor
    · intro H
      rw [H] at hu
      have hz : Int64.unsigned Int64.zero = 0 := Wrd.unsigned_zero
      rw [hz] at hu
      have := (Int.unsigned_range h).1
      have := (Int.unsigned_range l).1
      have hh : Int.unsigned h = 0 := by omega
      have hl : Int.unsigned l = 0 := by omega
      exact ⟨BitVec.eq_of_toNat_eq (by simp only [Wrd.unsigned] at hh; exact_mod_cast hh),
        BitVec.eq_of_toNat_eq (by simp only [Wrd.unsigned] at hl; exact_mod_cast hl)⟩
    · rintro ⟨rfl, rfl⟩
      decide
  have e2 : Int.or h l = Int.zero ↔ h = Int.zero ∧ l = Int.zero := by
    show h ||| l = 0 ↔ h = 0 ∧ l = 0
    constructor
    · intro H
      constructor <;>
        (apply BitVec.eq_of_getLsbD_eq; intro i hi
         have := congrArg (fun x => x.getLsbD i) H; simp at this; simp [this])
    · rintro ⟨rfl, rfl⟩; simp
  simp only [Int64.eq, Int.eq, Wrd.eq]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, e1, e2]

theorem eval_cmpl_eq_zero :
  ∀ le a x,
  eval_expr S ge sp e m le a (Vlong x) →
  eval_expr S ge sp e m le (cmpl_eq_zero a) (Val.of_bool (Int64.eq x Int64.zero)) := by
  intro le a x H
  unfold cmpl_eq_zero
  refine eval_splitlong_strict prog sp e m S le a _ x _ H ?_
  intro le a1 a2 H0 H1
  obtain ⟨v1, A1, B1⟩ := eval_or ge sp e m S le _ _ _ _ H0 H1
  simp only [Val.or] at B1
  rw [lessdef_vint B1] at A1
  obtain ⟨v2, A2, B2⟩ := eval_comp ge sp e m S .Ceq le _ _ _ _ A1
    (ev0 (op := Ointconst Int.zero) rfl)
  have hd := decompose_cmpl_eq_zero (Int64.hiword x) (Int64.loword x)
  rw [Int64.ofwords_recompose] at hd
  simp only [Val.cmp, Val.cmp_bool, Int.cmp, Wrd.cmp, Int.eq, Int64.eq] at B2 hd ⊢
  rw [← hd] at B2
  cases hx : Wrd.eq x Int64.zero <;> rw [hx] at B2 <;> simp only [Val.of_optbool] at B2 <;>
    cases B2 <;> exact A2

theorem eval_cmpl_ne_zero :
  ∀ le a x,
  eval_expr S ge sp e m le a (Vlong x) →
  eval_expr S ge sp e m le (cmpl_ne_zero a) (Val.of_bool (!(Int64.eq x Int64.zero))) := by
  intro le a x H
  unfold cmpl_ne_zero
  refine eval_splitlong_strict prog sp e m S le a _ x _ H ?_
  intro le a1 a2 H0 H1
  obtain ⟨v1, A1, B1⟩ := eval_or ge sp e m S le _ _ _ _ H0 H1
  simp only [Val.or] at B1
  rw [lessdef_vint B1] at A1
  obtain ⟨v2, A2, B2⟩ := eval_comp ge sp e m S .Cne le _ _ _ _ A1
    (ev0 (op := Ointconst Int.zero) rfl)
  have hd := decompose_cmpl_eq_zero (Int64.hiword x) (Int64.loword x)
  rw [Int64.ofwords_recompose] at hd
  simp only [Val.cmp, Val.cmp_bool, Int.cmp, Wrd.cmp, Int.eq, Int64.eq] at B2 hd ⊢
  rw [← hd] at B2
  cases hx : Wrd.eq x Int64.zero <;> rw [hx] at B2 <;> simp only [Val.of_optbool, Bool.not_false,
    Bool.not_true] at B2 <;> cases B2 <;> exact A2

theorem eval_cmplu_gen :
  ∀ ch cl a b le x y,
  eval_expr S ge sp e m le a (Vlong x) →
  eval_expr S ge sp e m le b (Vlong y) →
  eval_expr S ge sp e m le (cmplu_gen ch cl a b)
    (Val.of_bool (if Int.eq (Int64.hiword x) (Int64.hiword y)
                  then Int.cmpu cl (Int64.loword x) (Int64.loword y)
                  else Int.cmpu ch (Int64.hiword x) (Int64.hiword y))) := by
  intro ch cl a b le x y H H0
  unfold cmplu_gen
  refine eval_splitlong2_strict prog sp e m S le a b _ x y _ H H0 ?_
  intro le a1 a2 b1 b2 H1 H2 H3 H4
  refine .eval_Econdition le _ _ _ (Int.eq (Int64.hiword x) (Int64.hiword y)) _
    (.eval_CEcond le _ _ _ _ (.eval_Econs _ _ _ _ _ H1 (.eval_Econs _ _ _ _ _ H3 (.eval_Enil _))) rfl) ?_
  cases Int.eq (Int64.hiword x) (Int64.hiword y)
  · refine ev2 H1 H3 ?_
    simp only [eval_operation, eval_condition, Val.cmpu_bool]
    cases Int.cmpu ch (Int64.hiword x) (Int64.hiword y) <;> rfl
  · refine ev2 H2 H4 ?_
    simp only [eval_operation, eval_condition, Val.cmpu_bool, if_true]
    cases Int.cmpu cl (Int64.loword x) (Int64.loword y) <;> rfl

theorem int64_eq_xor :
  ∀ p q, Int64.eq p q = Int64.eq (Int64.xor p q) Int64.zero := by
  intro p q
  exact (Wrd.xor_is_zero p q).symm

theorem eval_cmplu :
  ∀ c le a x b y v,
  eval_expr S ge sp e m le a x →
  eval_expr S ge sp e m le b y →
  Val.cmplu (Mem.valid_pointer m) c x y = some v →
  Archi.ptr64 = false →
  eval_expr S ge sp e m le (cmplu c a b) v := by
  intro c le a x b y v _ _ _ H2
  exact (ptr64_ne_false H2).elim

theorem eval_cmpl_gen :
  ∀ ch cl a b le x y,
  eval_expr S ge sp e m le a (Vlong x) →
  eval_expr S ge sp e m le b (Vlong y) →
  eval_expr S ge sp e m le (cmpl_gen ch cl a b)
    (Val.of_bool (if Int.eq (Int64.hiword x) (Int64.hiword y)
                  then Int.cmpu cl (Int64.loword x) (Int64.loword y)
                  else Int.cmp ch (Int64.hiword x) (Int64.hiword y))) := by
  intro ch cl a b le x y H H0
  unfold cmpl_gen
  refine eval_splitlong2_strict prog sp e m S le a b _ x y _ H H0 ?_
  intro le a1 a2 b1 b2 H1 H2 H3 H4
  refine .eval_Econdition le _ _ _ (Int.eq (Int64.hiword x) (Int64.hiword y)) _
    (.eval_CEcond le _ _ _ _ (.eval_Econs _ _ _ _ _ H1 (.eval_Econs _ _ _ _ _ H3 (.eval_Enil _))) rfl) ?_
  cases Int.eq (Int64.hiword x) (Int64.hiword y)
  · refine ev2 H1 H3 ?_
    simp only [eval_operation, eval_condition, Val.cmp_bool]
    cases Int.cmp ch (Int64.hiword x) (Int64.hiword y) <;> rfl
  · refine ev2 H2 H4 ?_
    simp only [eval_operation, eval_condition, Val.cmpu_bool, if_true]
    cases Int.cmpu cl (Int64.loword x) (Int64.loword y) <;> rfl

theorem decompose_cmpl_lt_zero :
  ∀ h l,
  Int64.lt (Int64.ofwords h l) Int64.zero = Int.lt h Int.zero := by
  intro h l
  have hs := Int64.ofwords_add'' l h
  have h2p : two_p 32 = 4294967296 := by decide
  rw [h2p] at hs
  have hu := Int.unsigned_range l
  have hm : Int.modulus = 4294967296 := by decide
  rw [hm] at hu
  simp only [Int.signed, Int.unsigned] at hs hu
  simp only [Wrd.lt, Int64.signed_zero, Int.signed_zero, hs]
  simp only [decide_eq_decide]
  omega

theorem eval_cmpl :
  ∀ c le a x b y v,
  eval_expr S ge sp e m le a x →
  eval_expr S ge sp e m le b y →
  Val.cmpl c x y = some v →
  eval_expr S ge sp e m le (cmpl c a b) v := by
  intro c le a x b y v H H0 H1
  cases x <;> simp only [Val.cmpl, Val.cmpl_bool, option_map] at H1 <;> try cases H1
  cases y <;> simp only at H1 <;> try cases H1
  rename_i x y
  -- Lean: the `Ceq`/`Cne` cases share the `xorl` evaluation.
  have XOR : eval_expr S ge sp e m le (xorl a b) (Vlong (Int64.xor x y)) := by
    obtain ⟨v1, A, B⟩ := eval_xorl prog sp e m S le a _ b _ H H0
    simp only [Val.xorl] at B
    rw [lessdef_vlong B] at A; exact A
  -- Lean: the comparison with zero of the high word.
  have HI : ∀ c', (c' = .Clt ∨ c' = .Cge) →
      eval_expr S ge sp e m le (comp c' (highlong a) (Eop (Ointconst Int.zero) Enil))
        (Val.of_bool (Int.cmp c' (Int64.hiword x) Int.zero)) := by
    intro c' _
    obtain ⟨v1, A1, B1⟩ := eval_highlong prog sp e m S le a _ H
    simp only [Val.hiword] at B1
    rw [lessdef_vint B1] at A1
    obtain ⟨v2, A2, B2⟩ := eval_comp ge sp e m S c' le _ _ _ _ A1 (ev0 (op := Ointconst Int.zero) rfl)
    simp only [Val.cmp, Val.cmp_bool] at B2
    cases hc : Int.cmp c' (Int64.hiword x) Int.zero <;> rw [hc] at B2 <;>
      simp only [Val.of_optbool] at B2 <;> cases B2 <;> exact A2
  have HLT : Int64.lt x Int64.zero = Int.lt (Int64.hiword x) Int.zero := by
    conv => lhs; rw [← Int64.ofwords_recompose x]
    exact decompose_cmpl_lt_zero _ _
  cases c
  · -- Ceq
    simp only [cmpl, Int64.cmp, Wrd.cmp]
    have := int64_eq_xor x y
    simp only [Int64.eq] at this
    rw [this]
    exact eval_cmpl_eq_zero prog sp e m S le _ _ XOR
  · -- Cne
    simp only [cmpl, Int64.cmp, Wrd.cmp]
    have := int64_eq_xor x y
    simp only [Int64.eq] at this
    rw [this]
    exact eval_cmpl_ne_zero prog sp e m S le _ _ XOR
  · -- Clt
    simp only [cmpl, Int64.cmp, Wrd.cmp]
    cases LC : is_longconst_zero b
    · simp only [Bool.false_eq_true, if_false]
      have := eval_cmpl_gen prog sp e m S .Clt .Clt a b le x y H H0
      simp only [Int.cmp] at this
      have hd := Int64.decompose_lt (Int64.hiword x) (Int64.loword x) (Int64.hiword y) (Int64.loword y)
      rw [Int64.ofwords_recompose, Int64.ofwords_recompose] at hd
      simp only [Wrd.cmp, Int.cmpu, Wrd.cmpu, Int.lt, Int64.lt, Int.eq, Int.ltu] at hd this ⊢
      rwa [hd]
    · simp only [if_true]
      have hy := is_longconst_zero_sound prog sp e m S le b _ LC H0
      cases hy
      have := HI .Clt (.inl rfl)
      simp only [Int.cmp, Wrd.cmp] at this
      simp only [Int.lt, Int64.lt] at HLT
      rwa [HLT]
  · -- Cle
    simp only [cmpl, Int64.cmp, Wrd.cmp]
    have := eval_cmpl_gen prog sp e m S .Clt .Cle a b le x y H H0
    have hd := Int64.decompose_le (Int64.hiword x) (Int64.loword x) (Int64.hiword y) (Int64.loword y)
    rw [Int64.ofwords_recompose, Int64.ofwords_recompose] at hd
    simp only [Int.cmp, Wrd.cmp, Int.cmpu, Wrd.cmpu, Int.lt, Int64.lt, Int.eq, Int.ltu] at hd this ⊢
    rwa [hd]
  · -- Cgt
    simp only [cmpl, Int64.cmp, Wrd.cmp]
    have := eval_cmpl_gen prog sp e m S .Cgt .Cgt a b le x y H H0
    have hd := Int64.decompose_lt (Int64.hiword y) (Int64.loword y) (Int64.hiword x) (Int64.loword x)
    rw [Int64.ofwords_recompose, Int64.ofwords_recompose] at hd
    simp only [Int.cmp, Wrd.cmp, Int.cmpu, Wrd.cmpu, Int.lt, Int64.lt, Int.eq, Int.ltu] at hd this ⊢
    rw [hd, Wrd.eq_sym]
    exact this
  · -- Cge
    simp only [cmpl, Int64.cmp, Wrd.cmp]
    cases LC : is_longconst_zero b
    · simp only [Bool.false_eq_true, if_false]
      have := eval_cmpl_gen prog sp e m S .Cgt .Cge a b le x y H H0
      have hd := Int64.decompose_le (Int64.hiword y) (Int64.loword y) (Int64.hiword x)
        (Int64.loword x)
      rw [Int64.ofwords_recompose, Int64.ofwords_recompose] at hd
      simp only [Int.cmp, Wrd.cmp, Int.cmpu, Wrd.cmpu, Int.lt, Int64.lt, Int.eq, Int.ltu] at hd this ⊢
      rw [hd, Wrd.eq_sym]
      exact this
    · simp only [if_true]
      have hy := is_longconst_zero_sound prog sp e m S le b _ LC H0
      cases hy
      have := HI .Cge (.inr rfl)
      simp only [Int.cmp, Wrd.cmp] at this
      simp only [Int.lt, Int64.lt] at HLT
      rwa [HLT]

theorem select_int_supported : select_supported Tint = true := rfl

theorem select_long_unsupported : select_supported Tlong = false → Archi.ptr64 = false := by
  intro h; exact h

theorem eval_select_long :
  ∀ le cond al vl a1 v1 a2 v2,
  eval_exprlist S ge sp e m le al vl →
  eval_expr S ge sp e m le a1 v1 →
  eval_expr S ge sp e m le a2 v2 →
  ∃ v,
     eval_expr S ge sp e m le (select_long cond al a1 a2) v
  ∧ Val.lessdef (Val.select (eval_condition cond vl m) v1 v2 Tlong) v := by
  intro le cond al vl a1 v1 a2 v2 H H0 H1
  unfold select_long
  cases SUP : select_supported Tlong
  · exact (ptr64_ne_false (select_long_unsupported SUP)).elim
  · simp only [if_true]
    exact eval_select ge sp e m S le Tlong cond al vl a1 v1 a2 v2 SUP H H0 H1

end CMCONSTR

end CompCert.SplitLongproof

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
import CompCert.common.Errors
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.common.Values
import CompCert.common.AST
import CompCert.common.Memory
import CompCert.common.Globalenvs
import CompCert.common.Events
import CompCert.common.Smallstep
import CompCert.cfrontend.Ctypes
import CompCert.cfrontend.Cop
import CompCert.cfrontend.Csyntax
import CompCert.cfrontend.Csem
import CompCert.cfrontend.Initializers

-- Lean port of CompCert 3.17 cfrontend/Initializersproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Initializersproof

/-! Compile-time evaluation of initializers for global C variables. -/

-- Rocq: From Coq Require Import Zwf.
-- Rocq: Require Import Coqlib Maps.
-- Rocq: Require Import Errors Integers Floats Values AST Memory Globalenvs Events Smallstep.
-- Rocq: Require Import Ctypes Cop Csyntax Csem.
-- Rocq: Require Import Initializers.
-- (Lean: AST is opened only for its initialization data and chunks: its constructors `Tint`,
-- `Tlong`, ... clash with Ctypes'. Csem's `state` and `initial_state` are hidden: Rocq's later
-- `Require Import Initializers` shadows them with Initializers' `state` and `initial_state`.)
open CompCert.Coqlib CompCert.Maps CompCert.Errors CompCert.Integers CompCert.Floats
  CompCert.Values CompCert.Globalenvs CompCert.Events CompCert.Smallstep CompCert.Ctypes
  CompCert.Cop CompCert.Csyntax
open CompCert.Csem hiding state initial_state
open CompCert.Initializers
open CompCert.AST (init_data Init_int8 Init_int16 Init_int32 Init_int64 Init_float32 Init_float64
  Init_space Init_addrof init_data_size init_data_list_size init_data_size_pos Mptr)
open CompCert.Memtype
open CompCert.Memdata (memval inj_bytes encode_int decode_int encode_val decode_val size_chunk)

-- Rocq: Open Scope error_monad_scope.

set_option autoImplicit false

section SOUNDNESS

variable (ge : genv)

-- Lean: the external-call semantics `S` (Rocq's `external_call` is a global parameter), declared
-- after Rocq's section variable `ge` (CONVENTIONS P9), as in `Csem`.
variable (S : ExtSpec)

/-! # Simple expressions and their big-step semantics -/

/-- An expression is simple if it contains no assignments and no
  function calls. -/
def simple (a : expr) : Prop :=
  match a with
  | Eloc _ _ _ _ => True
  | Evar _ _ => True
  | Ederef r _ => simple r
  | Efield l1 _ _ => simple l1
  | Eval _ _ => True
  | Evalof l _ => simple l
  | Eaddrof l _ => simple l
  | Eunop _ r1 _ => simple r1
  | Ebinop _ r1 r2 _ => simple r1 ∧ simple r2
  | Ecast r1 _ => simple r1
  | Eseqand r1 r2 _ => simple r1 ∧ simple r2
  | Eseqor r1 r2 _ => simple r1 ∧ simple r2
  | Econdition r1 r2 r3 _ => simple r1 ∧ simple r2 ∧ simple r3
  | Esizeof _ _ => True
  | Ealignof _ _ => True
  | Eassign _ _ _ => False
  | Eassignop _ _ _ _ _ => False
  | Epostincr _ _ _ => False
  | Ecomma r1 r2 _ => simple r1 ∧ simple r2
  | Ecall _ _ _ => False
  | Ebuiltin _ _ _ _ => False
  | Eparen r1 _ _ => simple r1

/-! A big-step semantics for simple expressions.  Similar to the
  big-step semantics from `Cstrategy`, with the addition of
  conditionals, comma and paren operators.  It is a pity we do not
  share definitions with `Cstrategy`, but such sharing raises
  technical difficulties. -/

section SIMPLE_EXPRS

variable (e : env)
variable (m : Mem.mem)

mutual

inductive eval_simple_lvalue : expr → Values.block → Ptrofs → bitfield → Prop where
  | esl_loc : ∀ {b ofs bf ty},
      eval_simple_lvalue (Eloc b ofs bf ty) b ofs bf
  | esl_var_local : ∀ {x ty b},
      (e ! x) = some (b, ty) →
      eval_simple_lvalue (Evar x ty) b Ptrofs.zero Full
  | esl_var_global : ∀ {x ty b},
      (e ! x) = none →
      Genv.find_symbol ge.genv_genv x = some b →
      eval_simple_lvalue (Evar x ty) b Ptrofs.zero Full
  | esl_deref : ∀ {r ty b ofs},
      eval_simple_rvalue r (Vptr b ofs) →
      eval_simple_lvalue (Ederef r ty) b ofs Full
  | esl_field_struct : ∀ {r f ty b ofs id co a delta bf},
      eval_simple_rvalue r (Vptr b ofs) →
      typeof r = Tstruct id a → (ge.genv_cenv ! id) = some co →
      field_offset ge f (co_members co) = OK (delta, bf) →
      eval_simple_lvalue (Efield r f ty) b (Ptrofs.add ofs (Ptrofs.repr delta)) bf
  | esl_field_union : ∀ {r f ty b ofs id co a delta bf},
      eval_simple_rvalue r (Vptr b ofs) →
      typeof r = Tunion id a → (ge.genv_cenv ! id) = some co →
      union_field_offset ge f (co_members co) = OK (delta, bf) →
      eval_simple_lvalue (Efield r f ty) b (Ptrofs.add ofs (Ptrofs.repr delta)) bf

inductive eval_simple_rvalue : expr → val → Prop where
  | esr_val : ∀ {v ty},
      eval_simple_rvalue (Eval v ty) v
  | esr_rvalof : ∀ {b ofs bf l ty v},
      eval_simple_lvalue l b ofs bf →
      ty = typeof l →
      deref_loc ge ty m b ofs bf E0 v →
      eval_simple_rvalue (Evalof l ty) v
  | esr_addrof : ∀ {b ofs l ty},
      eval_simple_lvalue l b ofs Full →
      eval_simple_rvalue (Eaddrof l ty) (Vptr b ofs)
  | esr_unop : ∀ {op r1 ty v1 v},
      eval_simple_rvalue r1 v1 →
      sem_unary_operation op v1 (typeof r1) m = some v →
      eval_simple_rvalue (Eunop op r1 ty) v
  | esr_binop : ∀ {op r1 r2 ty v1 v2 v},
      eval_simple_rvalue r1 v1 → eval_simple_rvalue r2 v2 →
      sem_binary_operation ge op v1 (typeof r1) v2 (typeof r2) m = some v →
      eval_simple_rvalue (Ebinop op r1 r2 ty) v
  | esr_cast : ∀ {ty r1 v1 v},
      eval_simple_rvalue r1 v1 →
      sem_cast v1 (typeof r1) ty m = some v →
      eval_simple_rvalue (Ecast r1 ty) v
  | esr_sizeof : ∀ {ty1 ty},
      eval_simple_rvalue (Esizeof ty1 ty) (Vptrofs (Ptrofs.repr (sizeof ge ty1)))
  | esr_alignof : ∀ {ty1 ty},
      eval_simple_rvalue (Ealignof ty1 ty) (Vptrofs (Ptrofs.repr (alignof ge ty1)))
  | esr_seqand_true : ∀ {r1 r2 ty v1 v2 v3},
      eval_simple_rvalue r1 v1 → bool_val v1 (typeof r1) m = some true →
      eval_simple_rvalue r2 v2 →
      sem_cast v2 (typeof r2) type_bool m = some v3 →
      eval_simple_rvalue (Eseqand r1 r2 ty) v3
  | esr_seqand_false : ∀ {r1 r2 ty v1},
      eval_simple_rvalue r1 v1 → bool_val v1 (typeof r1) m = some false →
      eval_simple_rvalue (Eseqand r1 r2 ty) (Vint Int.zero)
  | esr_seqor_false : ∀ {r1 r2 ty v1 v2 v3},
      eval_simple_rvalue r1 v1 → bool_val v1 (typeof r1) m = some false →
      eval_simple_rvalue r2 v2 →
      sem_cast v2 (typeof r2) type_bool m = some v3 →
      eval_simple_rvalue (Eseqor r1 r2 ty) v3
  | esr_seqor_true : ∀ {r1 r2 ty v1},
      eval_simple_rvalue r1 v1 → bool_val v1 (typeof r1) m = some true →
      eval_simple_rvalue (Eseqor r1 r2 ty) (Vint Int.one)
  | esr_condition : ∀ {r1 r2 r3 ty v v1 b v'},
      eval_simple_rvalue r1 v1 → bool_val v1 (typeof r1) m = some b →
      eval_simple_rvalue (if b then r2 else r3) v' →
      sem_cast v' (typeof (if b then r2 else r3)) ty m = some v →
      eval_simple_rvalue (Econdition r1 r2 r3 ty) v
  | esr_comma : ∀ {r1 r2 ty v1 v},
      eval_simple_rvalue r1 v1 → eval_simple_rvalue r2 v →
      eval_simple_rvalue (Ecomma r1 r2 ty) v
  | esr_paren : ∀ {r tycast ty v v'},
      eval_simple_rvalue r v → sem_cast v (typeof r) tycast m = some v' →
      eval_simple_rvalue (Eparen r tycast ty) v'

end

end SIMPLE_EXPRS

open eval_simple_lvalue eval_simple_rvalue

/-! # Correctness of the big-step semantics with respect to reduction sequences -/

/-! In this section, we show that if a simple expression `a` reduces to
  some value (with the transition semantics from module `Csem`),
  then it evaluates to this value (with the big-step semantics above). -/

def compat_eval (k : kind) (e : env) (a a' : expr) (m : Mem.mem) : Prop :=
  typeof a = typeof a' ∧
  match k with
  | LV => ∀ b ofs bf, eval_simple_lvalue ge e m a' b ofs bf → eval_simple_lvalue ge e m a b ofs bf
  | RV => ∀ v, eval_simple_rvalue ge e m a' v → eval_simple_rvalue ge e m a v

theorem lred_simple :
    ∀ e l m l' m', lred ge e l m l' m' → simple l → simple l' := by
  intro e l m l' m' h _
  cases h <;> trivial

theorem lred_compat :
    ∀ e l m l' m', lred ge e l m l' m' →
    m = m' ∧ compat_eval ge LV e l l' m := by
  intro e l m l' m' h
  cases h with
  | red_var_local x ty m b H =>
      refine ⟨rfl, rfl, fun bx ofsx bf' EV => ?_⟩
      cases EV; exact esl_var_local H
  | red_var_global x ty m b H H0 =>
      refine ⟨rfl, rfl, fun bx ofsx bf' EV => ?_⟩
      cases EV; exact esl_var_global H H0
  | red_deref b ofs ty1 ty m =>
      refine ⟨rfl, rfl, fun bx ofsx bf' EV => ?_⟩
      cases EV; exact esl_deref esr_val
  | red_field_struct b ofs id co a f ty m delta bf H H0 =>
      refine ⟨rfl, rfl, fun bx ofsx bf' EV => ?_⟩
      cases EV; exact esl_field_struct esr_val rfl H H0
  | red_field_union b ofs id co a f ty m delta bf H H0 =>
      refine ⟨rfl, rfl, fun bx ofsx bf' EV => ?_⟩
      cases EV; exact esl_field_union esr_val rfl H H0

theorem rred_simple :
    ∀ r m t r' m', rred ge S r m t r' m' → simple r → simple r' := by
  intro r m t r' m' h hs
  cases h <;> simp only [simple] at hs ⊢ <;> try trivial
  case red_seqand_true => exact hs.2
  case red_seqor_false => exact hs.2
  case red_condition b _ => cases b <;> simp [hs.2.1, hs.2.2]
  case red_comma => exact hs.2

theorem rred_compat :
    ∀ e r m r' m', rred ge S r m E0 r' m' →
    simple r →
    m = m' ∧ compat_eval ge RV e r r' m := by
  intro e r m r' m' RED SIMP
  cases RED with
  | red_rvalof b ofs bf ty m t v H =>
      refine ⟨rfl, rfl, fun vx EV => ?_⟩
      cases EV; exact esr_rvalof esl_loc rfl H
  | red_addrof b ofs ty1 ty m =>
      refine ⟨rfl, rfl, fun vx EV => ?_⟩
      cases EV; exact esr_addrof esl_loc
  | red_unop op v1 ty1 ty m v H =>
      refine ⟨rfl, rfl, fun vx EV => ?_⟩
      cases EV; exact esr_unop esr_val H
  | red_binop op v1 ty1 v2 ty2 ty m v H =>
      refine ⟨rfl, rfl, fun vx EV => ?_⟩
      cases EV; exact esr_binop esr_val esr_val H
  | red_cast ty v1 ty1 m v H =>
      refine ⟨rfl, rfl, fun vx EV => ?_⟩
      cases EV; exact esr_cast esr_val H
  | red_seqand_true v1 ty1 r2 ty m H =>
      refine ⟨rfl, rfl, fun vx EV => ?_⟩
      cases EV with
      | esr_paren EV1 CAST => exact esr_seqand_true esr_val H EV1 CAST
  | red_seqand_false v1 ty1 r2 ty m H =>
      refine ⟨rfl, rfl, fun vx EV => ?_⟩
      cases EV; exact esr_seqand_false esr_val H
  | red_seqor_true v1 ty1 r2 ty m H =>
      refine ⟨rfl, rfl, fun vx EV => ?_⟩
      cases EV; exact esr_seqor_true esr_val H
  | red_seqor_false v1 ty1 r2 ty m H =>
      refine ⟨rfl, rfl, fun vx EV => ?_⟩
      cases EV with
      | esr_paren EV1 CAST => exact esr_seqor_false esr_val H EV1 CAST
  | red_condition v1 ty1 r1 r2 ty b m H =>
      refine ⟨rfl, rfl, fun vx EV => ?_⟩
      cases EV with
      | esr_paren EV1 CAST => exact esr_condition esr_val H EV1 CAST
  | red_sizeof ty1 ty m =>
      refine ⟨rfl, rfl, fun vx EV => ?_⟩
      cases EV; exact esr_sizeof
  | red_alignof ty1 ty m =>
      refine ⟨rfl, rfl, fun vx EV => ?_⟩
      cases EV; exact esr_alignof
  | red_assign => exact SIMP.elim
  | red_assignop => exact SIMP.elim
  | red_postincr => exact SIMP.elim
  | red_comma v ty1 r2 ty m H =>
      refine ⟨rfl, H.symm, fun vx EV => ?_⟩
      exact esr_comma esr_val EV
  | red_paren v1 ty1 ty2 ty m v H =>
      refine ⟨rfl, rfl, fun vx EV => ?_⟩
      cases EV; exact esr_paren esr_val H
  | red_builtin => exact SIMP.elim

theorem compat_eval_context :
    ∀ e a a' m from_ to C,
    context from_ to C →
    compat_eval ge from_ e a a' m →
    compat_eval ge to e (C a) (C a') m := by
  intro e a a' m from_ to C h
  apply context.rec (motive_1 := fun to C _ =>
      compat_eval ge from_ e a a' m → compat_eval ge to e (C a) (C a') m)
    (motive_2 := fun _ _ => True) (t := h)
  case ctx_top => exact id
  case ctx_deref =>
    intro C ty _ IH CE; obtain ⟨TY, EV⟩ := IH CE
    refine ⟨rfl, fun b ofs bf H0 => ?_⟩
    cases H0 with | esl_deref H1 => exact esl_deref (EV _ H1)
  case ctx_field =>
    intro C f ty _ IH CE; obtain ⟨TY, EV⟩ := IH CE
    refine ⟨rfl, fun b ofs bf H0 => ?_⟩
    cases H0 with
    | esl_field_struct H1 H2 H3 H4 => exact esl_field_struct (EV _ H1) (TY.trans H2) H3 H4
    | esl_field_union H1 H2 H3 H4 => exact esl_field_union (EV _ H1) (TY.trans H2) H3 H4
  case ctx_rvalof =>
    intro C ty _ IH CE; obtain ⟨TY, EV⟩ := IH CE
    refine ⟨rfl, fun v H0 => ?_⟩
    cases H0 with | esr_rvalof H1 H2 H3 => exact esr_rvalof (EV _ _ _ H1) (H2.trans TY.symm) H3
  case ctx_addrof =>
    intro C ty _ IH CE; obtain ⟨TY, EV⟩ := IH CE
    refine ⟨rfl, fun v H0 => ?_⟩
    cases H0 with | esr_addrof H1 => exact esr_addrof (EV _ _ _ H1)
  case ctx_unop =>
    intro C op ty _ IH CE; obtain ⟨TY, EV⟩ := IH CE
    refine ⟨rfl, fun v H0 => ?_⟩
    cases H0 with | esr_unop H1 H2 => exact esr_unop (EV _ H1) (TY ▸ H2)
  case ctx_binop_left =>
    intro C op e2 ty _ IH CE; obtain ⟨TY, EV⟩ := IH CE
    refine ⟨rfl, fun v H0 => ?_⟩
    cases H0 with | esr_binop H1 H2 H3 => exact esr_binop (EV _ H1) H2 (TY ▸ H3)
  case ctx_binop_right =>
    intro C op e1 ty _ IH CE; obtain ⟨TY, EV⟩ := IH CE
    refine ⟨rfl, fun v H0 => ?_⟩
    cases H0 with | esr_binop H1 H2 H3 => exact esr_binop H1 (EV _ H2) (TY ▸ H3)
  case ctx_cast =>
    intro C ty _ IH CE; obtain ⟨TY, EV⟩ := IH CE
    refine ⟨rfl, fun v H0 => ?_⟩
    cases H0 with | esr_cast H1 H2 => exact esr_cast (EV _ H1) (TY ▸ H2)
  case ctx_seqand =>
    intro C r2 ty _ IH CE; obtain ⟨TY, EV⟩ := IH CE
    refine ⟨rfl, fun v H0 => ?_⟩
    cases H0 with
    | esr_seqand_true H1 H2 H3 H4 => exact esr_seqand_true (EV _ H1) (TY ▸ H2) H3 H4
    | esr_seqand_false H1 H2 => exact esr_seqand_false (EV _ H1) (TY ▸ H2)
  case ctx_seqor =>
    intro C r2 ty _ IH CE; obtain ⟨TY, EV⟩ := IH CE
    refine ⟨rfl, fun v H0 => ?_⟩
    cases H0 with
    | esr_seqor_false H1 H2 H3 H4 => exact esr_seqor_false (EV _ H1) (TY ▸ H2) H3 H4
    | esr_seqor_true H1 H2 => exact esr_seqor_true (EV _ H1) (TY ▸ H2)
  case ctx_condition =>
    intro C r2 r3 ty _ IH CE; obtain ⟨TY, EV⟩ := IH CE
    refine ⟨rfl, fun v H0 => ?_⟩
    cases H0 with | esr_condition H1 H2 H3 H4 => exact esr_condition (EV _ H1) (TY ▸ H2) H3 H4
  case ctx_assign_left =>
    intro C e2 ty _ _ _; exact ⟨rfl, fun v H0 => nomatch H0⟩
  case ctx_assign_right =>
    intro C e1 ty _ _ _; exact ⟨rfl, fun v H0 => nomatch H0⟩
  case ctx_assignop_left =>
    intro C op e2 tyres ty _ _ _; exact ⟨rfl, fun v H0 => nomatch H0⟩
  case ctx_assignop_right =>
    intro C op e1 tyres ty _ _ _; exact ⟨rfl, fun v H0 => nomatch H0⟩
  case ctx_postincr =>
    intro C id ty _ _ _; exact ⟨rfl, fun v H0 => nomatch H0⟩
  case ctx_call_left =>
    intro C el ty _ _ _; exact ⟨rfl, fun v H0 => nomatch H0⟩
  case ctx_call_right =>
    intro C e1 ty _ _ _; exact ⟨rfl, fun v H0 => nomatch H0⟩
  case ctx_builtin =>
    intro C ef tyargs ty _ _ _; exact ⟨rfl, fun v H0 => nomatch H0⟩
  case ctx_comma =>
    intro C e2 ty _ IH CE; obtain ⟨TY, EV⟩ := IH CE
    refine ⟨rfl, fun v H0 => ?_⟩
    cases H0 with | esr_comma H1 H2 => exact esr_comma (EV _ H1) H2
  case ctx_paren =>
    intro C tycast ty _ IH CE; obtain ⟨TY, EV⟩ := IH CE
    refine ⟨rfl, fun v H0 => ?_⟩
    cases H0 with | esr_paren H1 H2 => exact esr_paren (EV _ H1) (TY ▸ H2)
  all_goals intros; trivial

theorem simple_context_1 :
    ∀ a from_ to C, context from_ to C → simple (C a) → simple a := by
  intro a from_ to C h
  apply context.rec (motive_1 := fun to C _ => simple (C a) → simple a)
    (motive_2 := fun _ _ => True) (t := h)
  all_goals intros
  all_goals try simp only [simple] at *
  all_goals first
    | assumption
    | trivial
    | (rename_i IH h; first | exact IH h | exact IH h.1 | exact IH h.2)

theorem simple_context_2 :
    ∀ a a', simple a' → ∀ from_ to C, context from_ to C → simple (C a) → simple (C a') := by
  intro a a' hs from_ to C h
  apply context.rec (motive_1 := fun to C _ => simple (C a) → simple (C a'))
    (motive_2 := fun _ _ => True) (t := h)
  all_goals intros
  all_goals try simp only [simple] at *
  all_goals first
    | assumption
    | trivial
    | (rename_i IH h; first
        | exact IH h | exact ⟨IH h.1, h.2⟩ | exact ⟨h.1, IH h.2⟩ | exact ⟨IH h.1, h.2.1, h.2.2⟩)

theorem compat_eval_steps_aux (f r e m r' m' s2) :
    simple r →
    star (Csem.step · S) ge s2 [] (ExprState f r' Kstop e m') →
    estep ge S (ExprState f r Kstop e m) [] s2 →
    ∃ r1,
      s2 = ExprState f r1 Kstop e m ∧
      compat_eval ge RV e r r1 m ∧ simple r1 := by
  intro H H0 H1
  cases H1 with
  | step_lred C _ a _ _ _ a' m'0 H2 H3 =>
      have S' : simple a := simple_context_1 a _ _ _ H3 H
      obtain ⟨A, B⟩ := lred_compat ge _ _ _ _ _ H2
      subst m'0
      exact ⟨_, rfl, compat_eval_context ge _ _ _ _ _ _ _ H3 B,
        simple_context_2 _ _ (lred_simple ge _ _ _ _ _ H2 S') _ _ _ H3 H⟩
  | step_rred C _ a _ _ _ t a' m'0 H2 H3 =>
      have S' : simple a := simple_context_1 a _ _ _ H3 H
      obtain ⟨A, B⟩ := rred_compat ge S _ _ _ _ _ H2 S'
      subst m'0
      exact ⟨_, rfl, compat_eval_context ge _ _ _ _ _ _ _ H3 B,
        simple_context_2 _ _ (rred_simple ge S _ _ _ _ _ H2 S') _ _ _ H3 H⟩
  | step_call C _ a _ _ _ fd vargs ty H2 H3 =>
      have S' : simple a := simple_context_1 a _ _ _ H3 H
      cases H2; exact S'.elim
  | step_stuck C _ a _ _ _ K H2 H3 =>
      exfalso
      cases H0 with
      | star_step H4 _ _ =>
          rcases H4 with H4 | H4 <;> cases H4

theorem compat_eval_steps :
    ∀ f r e m r' m',
    star (Csem.step · S) ge (ExprState f r Kstop e m) E0 (ExprState f r' Kstop e m') →
    simple r →
    m' = m ∧ compat_eval ge RV e r r' m := by
  intro f r e m r' m' H H0
  generalize HeqS1 : ExprState f r Kstop e m = S1 at H
  generalize Heqt : (E0 : trace) = t at H
  generalize HeqS2 : ExprState f r' Kstop e m' = S2 at H
  induction H generalizing r m with
  | star_refl =>
      subst HeqS1; cases HeqS2
      exact ⟨rfl, rfl, fun v h => h⟩
  | @star_step s1 t1 s2 t2 s3 t H1 H2 H3 IHstar =>
      subst HeqS1 HeqS2
      obtain ⟨E1, E2⟩ := List.append_eq_nil_iff.mp (H3.symm.trans Heqt.symm)
      subst E1 E2
      rcases H1 with H1 | H1
      · -- expression step
        obtain ⟨r1, A, B, C⟩ := compat_eval_steps_aux ge S f r e m r' m' s2 H0 H2 H1
        subst A
        obtain ⟨D, E⟩ := IHstar r1 m C rfl rfl rfl
        exact ⟨D, B.1.trans E.1, fun v h => B.2 v (E.2 v h)⟩
      · -- statement steps
        cases H1

theorem eval_simple_steps :
    ∀ f r e m v ty m',
    star (Csem.step · S) ge (ExprState f r Kstop e m) E0 (ExprState f (Eval v ty) Kstop e m') →
    simple r →
    m' = m ∧ ty = typeof r ∧ eval_simple_rvalue ge e m r v := by
  intro f r e m v ty m' H H0
  obtain ⟨A, B, C⟩ := compat_eval_steps ge S _ _ _ _ _ _ H H0
  exact ⟨A, B.symm, C _ esr_val⟩

/-! # Soundness of the compile-time evaluator -/

/-- A global environment `ge` induces a memory injection mapping
  our symbolic pointers `Vptr id ofs` to run-time pointers
  `Vptr b ofs` where `Genv.find_symbol ge id = Some b`. -/
def inj (b : Values.block) : Option (Values.block × Int) :=
  match Genv.find_symbol ge.genv_genv b with
  | some b' => some (b', 0)
  | none => none

omit ge in
theorem mem_empty_not_valid_pointer :
    ∀ b ofs, Mem.valid_pointer Mem.empty b ofs = false := by
  intro b ofs
  cases h : Mem.valid_pointer Mem.empty b ofs with
  | false => rfl
  | true => exact absurd ((Mem.valid_pointer_nonempty_perm _ _ _).mp h) (Mem.perm_empty _ _ _ _)

omit ge in
theorem mem_empty_not_weak_valid_pointer :
    ∀ b ofs, Mem.weak_valid_pointer Mem.empty b ofs = false := by
  intro b ofs
  unfold Mem.weak_valid_pointer
  rw [mem_empty_not_valid_pointer, mem_empty_not_valid_pointer]; rfl

theorem sem_cast_match :
    ∀ v1 ty1 ty2 m v2 v1' v2',
    sem_cast v1 ty1 ty2 m = some v2 →
    do_cast v1' ty1 ty2 = OK v2' →
    Val.inject (inj ge) v1' v1 →
    Val.inject (inj ge) v2' v2 := by
  intro v1 ty1 ty2 m v2 v1' v2' H H0 H1
  unfold do_cast at H0
  cases E : sem_cast v1' ty1 ty2 Mem.empty with
  | none => rw [E] at H0; cases H0
  | some v2'' =>
      rw [E] at H0; cases H0
      obtain ⟨v', A, B⟩ := sem_cast_inj (inj ge) Mem.empty m
        (fun _ _ _ _ _ H2 => by rw [mem_empty_not_weak_valid_pointer] at H2; cases H2)
        _ _ _ _ _ E H1
      rw [H] at A; cases A; exact B

theorem bool_val_match :
    ∀ v ty b v' m,
    bool_val v ty Mem.empty = some b →
    Val.inject (inj ge) v v' →
    bool_val v' ty m = some b := by
  intro v ty b v' m H H0
  exact bool_val_inj (inj ge) Mem.empty m
    (fun _ _ _ _ _ H2 => by rw [mem_empty_not_weak_valid_pointer] at H2; cases H2) _ _ _ _ H H0

theorem add_offset_match :
    ∀ v b ofs delta,
    Val.inject (inj ge) v (Vptr b ofs) →
    Val.inject (inj ge)
      (if Archi.ptr64
       then Val.addl v (Vlong (Int64.repr delta))
       else Val.add v (Vint (Int.repr delta)))
      (Vptr b (Ptrofs.add ofs (Ptrofs.repr delta))) := by
  intro v b ofs delta H
  cases H with
  | inject_ptr b1 ofs1 _ _ delta0 H1 H2 =>
      subst H2
      simp only [Archi.ptr64, if_true, Val.addl]
      refine .inject_ptr _ _ _ _ _ H1 ?_
      simp only [Ptrofs.add, Ptrofs.of_int64, Ptrofs.repr, Int64.repr, Wrd.add]
      rw [Wrd.repr_unsigned]
      simp only [Wrd.repr]
      bv_omega
  | val_inject_undef => simp only [Archi.ptr64, if_true, Val.addl]; exact .val_inject_undef _

/-! Soundness of `constval` with respect to the big-step semantics -/

mutual

theorem constval_rvalue :
    ∀ m a v,
    eval_simple_rvalue ge empty_env m a v →
    ∀ v',
    constval ge a = OK v' →
    Val.inject (inj ge) v' v := by
  intro m a v H vres CV
  cases H with
  | @esr_val v ty =>
      cases v <;> simp only [constval] at CV <;> cases CV <;> constructor
  | @esr_rvalof b ofs bf l ty v H1 H2 H3 =>
      have A : constval ge l = OK vres := by
        simp only [constval] at CV; split at CV <;> first | exact CV | cases CV
      obtain ⟨B, C⟩ := constval_lvalue m l b ofs bf H1 vres A
      subst bf
      simp only [constval] at CV
      cases H3 with
      | deref_loc_value chunk v H4 => rw [H4] at CV; cases CV
      | deref_loc_volatile chunk t v H4 => rw [H4] at CV; cases CV
      | deref_loc_reference => exact C
      | deref_loc_copy => exact C
  | esr_addrof H1 =>
      exact (constval_lvalue m _ _ _ _ H1 vres CV).2
  | @esr_unop op r1 ty v1 v H1 H2 =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      cases E : sem_unary_operation op x (typeof r1) Mem.empty with
      | none => rw [E] at EQ0; cases EQ0
      | some v1' =>
      rw [E] at EQ0; cases EQ0
      obtain ⟨v', A, B⟩ := sem_unary_operation_inj (inj ge) Mem.empty m
        (fun _ _ _ _ _ H2 => by rw [mem_empty_not_weak_valid_pointer] at H2; cases H2)
        _ _ _ _ _ E (constval_rvalue m r1 v1 H1 x EQ)
      rw [H2] at A; cases A; exact B
  | @esr_binop op r1 r2 ty v1 v2 v H1 H2 H3 =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      obtain ⟨x0, EQ1, EQ2⟩ := bind_inversion _ _ _ EQ0
      cases E : sem_binary_operation ge.genv_cenv op x (typeof r1) x0 (typeof r2) Mem.empty with
      | none => rw [E] at EQ2; cases EQ2
      | some v1' =>
      rw [E] at EQ2; cases EQ2
      obtain ⟨v', A, B⟩ := sem_binary_operation_inj (inj ge) Mem.empty m
        (fun _ _ _ _ _ H3 => by rw [mem_empty_not_valid_pointer] at H3; cases H3)
        (fun _ _ _ _ _ H3 => by rw [mem_empty_not_weak_valid_pointer] at H3; cases H3)
        (fun _ _ _ _ _ H3 => by rw [mem_empty_not_weak_valid_pointer] at H3; cases H3)
        (fun _ _ _ _ _ _ _ _ _ H3 => by rw [mem_empty_not_valid_pointer] at H3; cases H3)
        _ _ _ _ _ _ _ _ _ E (constval_rvalue m r1 v1 H1 x EQ) (constval_rvalue m r2 v2 H2 x0 EQ1)
      rw [H3] at A; cases A; exact B
  | @esr_cast ty r1 v1 v H1 H2 =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      exact sem_cast_match ge _ _ _ _ _ _ _ H2 EQ0 (constval_rvalue m r1 v1 H1 x EQ)
  | esr_sizeof =>
      simp only [constval] at CV; cases CV
      exact val_inject_vptrofs (inj ge) _
  | esr_alignof =>
      simp only [constval] at CV; cases CV
      exact val_inject_vptrofs (inj ge) _
  | @esr_seqand_true r1 r2 ty v1 v2 v3 H1 H2 H3 H4 =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      obtain ⟨x0, EQ1, EQ2⟩ := bind_inversion _ _ _ EQ0
      cases E : bool_val x (typeof r1) Mem.empty with
      | none => rw [E] at EQ2; cases EQ2
      | some b =>
          have E' := bool_val_match ge _ _ _ _ m E (constval_rvalue m r1 v1 H1 x EQ)
          rw [H2] at E'; cases E'
          rw [E] at EQ2
          exact sem_cast_match ge _ _ _ _ _ _ _ H4 EQ2 (constval_rvalue m r2 v2 H3 x0 EQ1)
  | @esr_seqand_false r1 r2 ty v1 H1 H2 =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      obtain ⟨x0, EQ1, EQ2⟩ := bind_inversion _ _ _ EQ0
      cases E : bool_val x (typeof r1) Mem.empty with
      | none => rw [E] at EQ2; cases EQ2
      | some b =>
          have E' := bool_val_match ge _ _ _ _ m E (constval_rvalue m r1 v1 H1 x EQ)
          rw [H2] at E'; cases E'
          rw [E] at EQ2; cases EQ2; constructor
  | @esr_seqor_false r1 r2 ty v1 v2 v3 H1 H2 H3 H4 =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      obtain ⟨x0, EQ1, EQ2⟩ := bind_inversion _ _ _ EQ0
      cases E : bool_val x (typeof r1) Mem.empty with
      | none => rw [E] at EQ2; cases EQ2
      | some b =>
          have E' := bool_val_match ge _ _ _ _ m E (constval_rvalue m r1 v1 H1 x EQ)
          rw [H2] at E'; cases E'
          rw [E] at EQ2
          exact sem_cast_match ge _ _ _ _ _ _ _ H4 EQ2 (constval_rvalue m r2 v2 H3 x0 EQ1)
  | @esr_seqor_true r1 r2 ty v1 H1 H2 =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      obtain ⟨x0, EQ1, EQ2⟩ := bind_inversion _ _ _ EQ0
      cases E : bool_val x (typeof r1) Mem.empty with
      | none => rw [E] at EQ2; cases EQ2
      | some b =>
          have E' := bool_val_match ge _ _ _ _ m E (constval_rvalue m r1 v1 H1 x EQ)
          rw [H2] at E'; cases E'
          rw [E] at EQ2; cases EQ2; constructor
  | @esr_condition r1 r2 r3 ty v v1 b v' H1 H2 H3 H4 =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      obtain ⟨x0, EQ1, EQ2⟩ := bind_inversion _ _ _ EQ0
      obtain ⟨x1, EQ3, EQ4⟩ := bind_inversion _ _ _ EQ2
      cases E : bool_val x (typeof r1) Mem.empty with
      | none => rw [E] at EQ4; cases EQ4
      | some b' =>
          have E' := bool_val_match ge _ _ _ _ m E (constval_rvalue m r1 v1 H1 x EQ)
          rw [H2] at E'; cases E'
          rw [E] at EQ4
          cases b
          · exact sem_cast_match ge _ _ _ _ _ _ _ H4 EQ4 (constval_rvalue m _ v' H3 x1 EQ3)
          · exact sem_cast_match ge _ _ _ _ _ _ _ H4 EQ4 (constval_rvalue m _ v' H3 x0 EQ1)
  | @esr_comma r1 r2 ty v1 v H1 H2 =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      exact constval_rvalue m r2 v H2 vres EQ0
  | @esr_paren r tycast ty v v' H1 H2 =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      exact sem_cast_match ge _ _ _ _ _ _ _ H2 EQ0 (constval_rvalue m r v H1 x EQ)

theorem constval_lvalue :
    ∀ m a b ofs bf,
    eval_simple_lvalue ge empty_env m a b ofs bf →
    ∀ v',
    constval ge a = OK v' →
    bf = Full ∧ Val.inject (inj ge) v' (Vptr b ofs) := by
  intro m a b ofs bf H v' CV
  cases H with
  | esl_loc => simp only [constval] at CV; cases CV
  | esl_var_local H =>
      simp only [empty_env, PTree.gempty] at H; cases H
  | @esl_var_global x ty b0 H H0 =>
      simp only [constval] at CV; cases CV
      refine ⟨rfl, .inject_ptr _ _ _ _ 0 ?_ ?_⟩
      · simp only [inj, H0]
      · rfl
  | @esl_deref r ty b0 ofs0 H =>
      exact ⟨rfl, constval_rvalue m r _ H v' CV⟩
  | @esl_field_struct r f ty b0 ofs0 id co a delta bf H H0 H1 H2 =>
      rw [constval] at CV
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      rw [H0] at EQ
      obtain ⟨x0, EQ1, EQ2⟩ := bind_inversion _ _ _ EQ
      simp only [lookup_composite] at EQ1
      rw [H1] at EQ1; cases EQ1
      rw [show field_offset ge.genv_cenv f (co_members co) = OK (delta, bf) from H2] at EQ2
      cases EQ2
      obtain ⟨x1, EQ3, EQ4⟩ := bind_inversion _ _ _ EQ0
      have MV := constval_rvalue m r _ H x1 EQ3
      cases bf with
      | Full => cases EQ4; exact ⟨rfl, add_offset_match ge _ _ _ _ MV⟩
      | Bits => cases EQ4
  | @esl_field_union r f ty b0 ofs0 id co a delta bf H H0 H1 H2 =>
      rw [constval] at CV
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      rw [H0] at EQ
      obtain ⟨x0, EQ1, EQ2⟩ := bind_inversion _ _ _ EQ
      simp only [lookup_composite] at EQ1
      rw [H1] at EQ1; cases EQ1
      rw [show union_field_offset ge.genv_cenv f (co_members co) = OK (delta, bf) from H2] at EQ2
      cases EQ2
      obtain ⟨x1, EQ3, EQ4⟩ := bind_inversion _ _ _ EQ0
      have MV := constval_rvalue m r _ H x1 EQ3
      cases bf with
      | Full => cases EQ4; exact ⟨rfl, add_offset_match ge _ _ _ _ MV⟩
      | Bits => cases EQ4

end

theorem constval_simple :
    ∀ a v, constval ge a = OK v → simple a := by
  intro a vx CV
  match a, CV with
  | Eloc _ _ _ _, _ => trivial
  | Evar _ _, _ => trivial
  | Ederef r _, CV => exact constval_simple r vx CV
  | Efield l _ _, CV =>
      rw [constval] at CV
      obtain ⟨x, _, EQ0⟩ := bind_inversion _ _ _ CV
      obtain ⟨x1, EQ3, _⟩ := bind_inversion _ _ _ EQ0
      exact constval_simple l x1 EQ3
  | Eval _ _, _ => trivial
  | Evalof l ty, CV =>
      simp only [constval] at CV
      split at CV
      · exact constval_simple l vx CV
      · exact constval_simple l vx CV
      · cases CV
  | Eaddrof l _, CV => exact constval_simple l vx CV
  | Eunop _ r1 _, CV =>
      obtain ⟨x, EQ, _⟩ := bind_inversion _ _ _ CV
      exact constval_simple r1 x EQ
  | Ebinop _ r1 r2 _, CV =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      obtain ⟨x0, EQ1, _⟩ := bind_inversion _ _ _ EQ0
      exact ⟨constval_simple r1 x EQ, constval_simple r2 x0 EQ1⟩
  | Ecast r1 _, CV =>
      obtain ⟨x, EQ, _⟩ := bind_inversion _ _ _ CV
      exact constval_simple r1 x EQ
  | Eseqand r1 r2 _, CV =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      obtain ⟨x0, EQ1, _⟩ := bind_inversion _ _ _ EQ0
      exact ⟨constval_simple r1 x EQ, constval_simple r2 x0 EQ1⟩
  | Eseqor r1 r2 _, CV =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      obtain ⟨x0, EQ1, _⟩ := bind_inversion _ _ _ EQ0
      exact ⟨constval_simple r1 x EQ, constval_simple r2 x0 EQ1⟩
  | Econdition r1 r2 r3 _, CV =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      obtain ⟨x0, EQ1, EQ2⟩ := bind_inversion _ _ _ EQ0
      obtain ⟨x1, EQ3, _⟩ := bind_inversion _ _ _ EQ2
      exact ⟨constval_simple r1 x EQ, constval_simple r2 x0 EQ1, constval_simple r3 x1 EQ3⟩
  | Esizeof _ _, _ => trivial
  | Ealignof _ _, _ => trivial
  | Eassign _ _ _, CV => simp only [constval] at CV; cases CV
  | Eassignop _ _ _ _ _, CV => simp only [constval] at CV; cases CV
  | Epostincr _ _ _, CV => simp only [constval] at CV; cases CV
  | Ecomma r1 r2 _, CV =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ CV
      exact ⟨constval_simple r1 x EQ, constval_simple r2 vx EQ0⟩
  | Ecall _ _ _, CV => simp only [constval] at CV; cases CV
  | Ebuiltin _ _ _ _, CV => simp only [constval] at CV; cases CV
  | Eparen r1 _ _, CV =>
      obtain ⟨x, EQ, _⟩ := bind_inversion _ _ _ CV
      exact constval_simple r1 x EQ

/-! Soundness of `constval` with respect to the reduction semantics. -/

theorem constval_steps :
    ∀ f r m v v' ty m',
    star (Csem.step · S) ge (ExprState f r Kstop empty_env m) E0
      (ExprState f (Eval v' ty) Kstop empty_env m') →
    constval ge r = OK v →
    m' = m ∧ ty = typeof r ∧ Val.inject (inj ge) v v' := by
  intro f r m v v' ty m' H H0
  obtain ⟨A, B, C⟩ := eval_simple_steps ge S _ _ _ _ _ _ _ H (constval_simple ge _ _ H0)
  exact ⟨A, B, constval_rvalue ge _ _ _ C _ H0⟩

/-! # Correctness of operations over the initialization state -/

/-! ## Properties of the in-memory bytes denoted by initialization data -/

local notation "boid" => Genv.bytes_of_init_data (genv_genv ge)
local notation "boidl" => Genv.bytes_of_init_data_list (genv_genv ge)

theorem boidl_app : ∀ il2 il1,
    boidl (il1 ++ il2) = boidl il1 ++ boidl il2 := by
  intro il2 il1
  induction il1 with
  | nil => rfl
  | cons il il1 ih =>
      simp only [List.cons_append, Genv.bytes_of_init_data_list, ih, List.append_assoc]

theorem boidl_rev_cons : ∀ i il,
    boidl (List.reverse il ++ [i]) = boidl (List.reverse il) ++ boid i := by
  intro i il
  rw [boidl_app]; simp only [Genv.bytes_of_init_data_list, List.append_nil]

def byte_of_int (n : int) := Byte.repr (Int.unsigned n)

theorem byte_of_int_of_byte : ∀ b, byte_of_int (int_of_byte b) = b := by
  intro b
  unfold int_of_byte byte_of_int
  show Wrd.repr 8 (Wrd.unsigned (Wrd.repr 32 (Wrd.unsigned b))) = b
  rw [Wrd.unsigned_repr]
  · exact Wrd.repr_unsigned b
  · have : b.toNat < 256 := b.isLt
    simp only [Wrd.unsigned, Wrd.max_unsigned, Wrd.modulus, two_power_nat]
    omega

theorem inj_bytes_1 : ∀ n,
    inj_bytes (encode_int 1 n) = [memval.Byte (Byte.repr n)] := by
  intro n
  simp [inj_bytes, encode_int, Memdata.bytes_of_int, Memdata.rev_if_be, Archi.big_endian]

theorem inj_bytes_byte : ∀ b,
    inj_bytes (encode_int 1 (Int.unsigned (int_of_byte b))) = [memval.Byte b] := by
  intro b
  rw [inj_bytes_1]
  exact congrArg (fun x => [memval.Byte x]) (byte_of_int_of_byte b)

theorem boidl_init_ints8 : ∀ l,
    boidl (List.map Init_int8 l) = inj_bytes (List.map byte_of_int l) := by
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
      simp only [List.map_cons, Genv.bytes_of_init_data_list, Genv.bytes_of_init_data,
        inj_bytes_1, ih]
      rfl

theorem boidl_init_bytes : ∀ l,
    boidl (List.map Init_byte l) = inj_bytes l := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
      simp only [List.map_cons, Genv.bytes_of_init_data_list, Init_byte, Genv.bytes_of_init_data,
        inj_bytes_byte, ih]
      rfl

theorem boidl_ints8 : ∀ i n,
    boidl (List.replicate n (Init_int8 i)) = List.replicate n (memval.Byte (byte_of_int i)) := by
  intro i n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, Genv.bytes_of_init_data_list, Genv.bytes_of_init_data,
        inj_bytes_1, ih]
      rfl

/-! ## Properties of operations over list of initialization data -/

omit ge in
theorem add_rev_bytes_spec : ∀ l il,
    add_rev_bytes l il = List.map Init_byte (List.reverse l) ++ il := by
  intro l
  induction l with
  | nil => intro il; rfl
  | cons b l ih =>
      intro il
      simp only [add_rev_bytes, ih, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc, List.cons_append, List.nil_append]

omit ge in
theorem add_rev_bytes_spec' : ∀ l il,
    List.reverse (add_rev_bytes l il) = List.reverse il ++ List.map Init_byte l := by
  intro l il
  rw [add_rev_bytes_spec, List.reverse_append, List.map_reverse, List.reverse_reverse]

omit ge in
theorem add_zeros_spec : ∀ n il,
    0 ≤ n →
    add_zeros n il = List.replicate n.toNat (Init_int8 Int.zero) ++ il := by
  intro n il _
  unfold add_zeros Z.iter
  induction n.toNat with
  | zero => rfl
  | succ k ih => simp only [Nat.repeat, ih, List.replicate_succ, List.cons_append]

omit ge in
theorem decompose_spec : ∀ il depth bl il',
    decompose il depth = OK (bl, il') →
    ∃ nl, il = List.map Init_int8 nl ++ il'
          ∧ bl = List.map byte_of_int (List.reverse nl)
          ∧ nl.length = depth.toNat := by
  have REC : ∀ il accu depth bl il',
      decompose_rec accu il depth = OK (bl, il') →
      ∃ nl, il = List.map Init_int8 nl ++ il'
            ∧ bl = List.map byte_of_int (List.reverse nl) ++ accu
            ∧ nl.length = depth.toNat := by
    intro il
    induction il with
    | nil =>
        intro accu depth bl il' D
        unfold decompose_rec at D
        split at D
        · cases D; exact ⟨[], rfl, rfl, by simp only [List.length_nil]; omega⟩
        · cases D
    | cons i il IHil =>
        intro accu depth bl il' D
        unfold decompose_rec at D
        split at D
        · cases D; exact ⟨[], rfl, rfl, by simp only [List.length_nil]; omega⟩
        · rename_i hd
          cases i with
          | Init_int8 n =>
              obtain ⟨nl, P, Q, R⟩ := IHil _ _ _ _ D
              refine ⟨n :: nl, by rw [P]; rfl, ?_, ?_⟩
              · rw [Q]; simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
                  List.append_assoc, List.cons_append, List.nil_append]; rfl
              · simp only [List.length_cons, R]; omega
          | _ => cases D
  intro il depth bl il' H
  obtain ⟨nl, P, Q, R⟩ := REC _ _ _ _ _ H
  rw [List.append_nil] at Q
  exact ⟨nl, P, Q, R⟩

theorem list_repeat_app : ∀ {A : Type} (a : A) n2 n1,
    List.replicate n1 a ++ List.replicate n2 a = List.replicate (n1 + n2) a := by
  intro A a n2 n1
  rw [List.replicate_append_replicate]

theorem list_rev_repeat : ∀ {A : Type} (a : A) n,
    List.reverse (List.replicate n a) = List.replicate n a := by
  intro A a n
  exact List.reverse_replicate

theorem normalize_boidl : ∀ il depth il',
    normalize il depth = OK il' →
    boidl (List.reverse il') = boidl (List.reverse il) := by
  intro il
  induction il with
  | nil =>
      intro depth il' AT
      unfold normalize at AT
      split at AT
      · cases AT; rfl
      · cases AT
  | cons i il IHil =>
      intro depth il' AT
      unfold normalize at AT
      split at AT
      · cases AT; rfl
      · cases i with
        | Init_int8 n =>
            obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ AT; cases EQ0
            simp only [List.reverse_cons]
            rw [boidl_rev_cons, boidl_rev_cons, IHil _ _ EQ]
        | Init_int16 n =>
            obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ AT; cases EQ0
            simp only [List.reverse_cons]
            rw [add_rev_bytes_spec', boidl_rev_cons, boidl_app, boidl_init_bytes, IHil _ _ EQ]; rfl
        | Init_int32 n =>
            obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ AT; cases EQ0
            simp only [List.reverse_cons]
            rw [add_rev_bytes_spec', boidl_rev_cons, boidl_app, boidl_init_bytes, IHil _ _ EQ]; rfl
        | Init_int64 n =>
            obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ AT; cases EQ0
            simp only [List.reverse_cons]
            rw [add_rev_bytes_spec', boidl_rev_cons, boidl_app, boidl_init_bytes, IHil _ _ EQ]; rfl
        | Init_float32 f =>
            obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ AT; cases EQ0
            simp only [List.reverse_cons]
            rw [add_rev_bytes_spec', boidl_rev_cons, boidl_app, boidl_init_bytes, IHil _ _ EQ]; rfl
        | Init_float64 f =>
            obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ AT; cases EQ0
            simp only [List.reverse_cons]
            rw [add_rev_bytes_spec', boidl_rev_cons, boidl_app, boidl_init_bytes, IHil _ _ EQ]; rfl
        | Init_addrof _ _ => cases AT
        | Init_space z =>
            rename_i hd
            simp only at AT
            split at AT
            · rename_i hn
              obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ AT; cases EQ0
              rw [add_zeros_spec _ _ (by omega), List.reverse_append, boidl_app,
                IHil _ _ EQ, list_rev_repeat, boidl_ints8, List.reverse_cons, boidl_rev_cons]
              simp only [Genv.bytes_of_init_data]
              congr 2
              omega
            · rename_i hn
              cases AT
              rw [add_zeros_spec _ _ (by omega), List.reverse_append, boidl_app, List.reverse_cons,
                boidl_rev_cons, list_rev_repeat, boidl_ints8, List.reverse_cons, boidl_rev_cons]
              simp only [Genv.bytes_of_init_data, List.append_assoc]
              rw [show byte_of_int Int.zero = Byte.zero from rfl, list_repeat_app]
              congr 2
              omega

theorem trisection_boidl : ∀ il depth sz bytes1 bytes2 il',
    trisection il depth sz = OK (bytes1, bytes2, il') →
    boidl (List.reverse il) = boidl (List.reverse il') ++ (inj_bytes bytes2 ++ inj_bytes bytes1)
    ∧ bytes1.length = depth.toNat
    ∧ bytes2.length = sz.toNat := by
  intro il depth sz bytes1 bytes2 il' H
  unfold trisection at H
  obtain ⟨x, EQ, H1⟩ := bind_inversion _ _ _ H
  obtain ⟨⟨b1, il1⟩, EQ1, H2⟩ := bind_inversion _ _ _ H1
  obtain ⟨⟨b2, il2⟩, EQ0, H3⟩ := bind_inversion _ _ _ H2
  cases H3
  have EQ' := normalize_boidl ge _ _ _ EQ
  rw [← EQ']
  obtain ⟨nl1, A1, B1, C1⟩ := decompose_spec _ _ _ _ EQ1
  obtain ⟨nl2, A2, B2, C2⟩ := decompose_spec _ _ _ _ EQ0
  refine ⟨?_, ?_, ?_⟩
  · rw [A1, A2, List.reverse_append, List.reverse_append, boidl_app, boidl_app, List.append_assoc]
    rw [← List.map_reverse, ← List.map_reverse, boidl_init_ints8, boidl_init_ints8, ← B1, ← B2]
  · rw [B1, List.length_map, List.length_reverse, C1]
  · rw [B2, List.length_map, List.length_reverse, C2]

theorem store_init_data_loadbytes :
    ∀ m b p i m',
    Genv.store_init_data ge.genv_genv m b p i = some m' →
    (match i with | Init_space _ => False | _ => True) →
    Mem.loadbytes m' b p (init_data_size i) = some (boid i) := by
  intro m b p i m' H H0
  cases i <;> simp only [Genv.store_init_data] at H
  case Init_space => exact H0.elim
  case Init_addrof id ofs =>
    rw [Genv.init_data_size_addrof]
    simp only [Genv.bytes_of_init_data]
    cases E : Genv.find_symbol ge.genv_genv id with
    | none => rw [E] at H; cases H
    | some b' =>
      rw [E] at H
      rw [Mem.loadbytes_store_same H]
      unfold encode_val Mptr; simp [Archi.ptr64]
  all_goals exact Mem.loadbytes_store_same H

/-! ## Validity and size of initialization data -/

def idvalid (i : init_data) : Prop :=
  match i with
  | Init_addrof symb _ofs => ∃ b, Genv.find_symbol ge.genv_genv symb = some b
  | _ => True

def idlvalid (p : Int) (il : List init_data) : Prop :=
  match il with
  | [] => True
  | i1 :: il =>
        (Genv.init_data_alignment i1 ∣ p)
     ∧ idvalid ge i1
     ∧ idlvalid (p + init_data_size i1) il

theorem idlvalid_app : ∀ l2 l1 pos,
    idlvalid ge pos (l1 ++ l2) ↔ idlvalid ge pos l1 ∧ idlvalid ge (pos + init_data_list_size l1) l2 := by
  intro l2 l1
  induction l1 with
  | nil => intro pos; simp [idlvalid, init_data_list_size]
  | cons d l1 IHl1 =>
      intro pos
      simp only [List.cons_append, idlvalid, IHl1, init_data_list_size, _root_.Int.add_assoc, and_assoc]

-- Lean: a list of byte-sized data (alignment 1, no symbol) is valid at any position; shared by
-- the two proofs below (Rocq repeats the induction in each).
private theorem idlvalid_bytes (l : List init_data) (q : Int)
    (hl : ∀ d ∈ l, Genv.init_data_alignment d = 1 ∧ idvalid ge d) : idlvalid ge q l := by
  induction l generalizing q with
  | nil => trivial
  | cons d l ih =>
      obtain ⟨h1, h2⟩ := hl d (List.mem_cons_self ..)
      exact ⟨h1 ▸ Int.one_dvd _, h2, ih _ (fun d' hd' => hl d' (List.mem_cons_of_mem _ hd'))⟩

theorem add_rev_bytes_valid : ∀ il bl,
    idlvalid ge 0 (List.reverse il) → idlvalid ge 0 (List.reverse (add_rev_bytes bl il)) := by
  intro il bl H
  rw [add_rev_bytes_spec, List.reverse_append, idlvalid_app]
  refine ⟨H, idlvalid_bytes ge _ _ ?_⟩
  intro d hd
  simp only [List.mem_reverse, List.mem_map] at hd
  obtain ⟨b, _, rfl⟩ := hd
  exact ⟨rfl, trivial⟩

theorem add_zeros_valid : ∀ il n,
    0 ≤ n → idlvalid ge 0 (List.reverse il) → idlvalid ge 0 (List.reverse (add_zeros n il)) := by
  intro il n hn H
  rw [add_zeros_spec _ _ hn, List.reverse_append, idlvalid_app]
  refine ⟨H, idlvalid_bytes ge _ _ ?_⟩
  intro d hd
  simp only [List.mem_reverse, List.mem_replicate] at hd
  rw [hd.2]
  exact ⟨rfl, trivial⟩

theorem normalize_valid : ∀ il depth il',
    normalize il depth = OK il' → idlvalid ge 0 (List.reverse il) →
    idlvalid ge 0 (List.reverse il') := by
  intro il
  induction il with
  | nil =>
      intro depth il' H _
      unfold normalize at H
      split at H
      · cases H; trivial
      · cases H
  | cons i il IHil =>
      intro depth il' H H0
      unfold normalize at H
      split at H
      · cases H; exact H0
      · rw [List.reverse_cons, idlvalid_app] at H0
        obtain ⟨H0, H1⟩ := H0
        cases i with
        | Init_int8 n =>
            obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ H; cases EQ0
            rw [List.reverse_cons, idlvalid_app]
            exact ⟨IHil _ _ EQ H0, ⟨Int.one_dvd _, trivial, trivial⟩⟩
        | Init_int16 n =>
            obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ H; cases EQ0
            exact add_rev_bytes_valid ge _ _ (IHil _ _ EQ H0)
        | Init_int32 n =>
            obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ H; cases EQ0
            exact add_rev_bytes_valid ge _ _ (IHil _ _ EQ H0)
        | Init_int64 n =>
            obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ H; cases EQ0
            exact add_rev_bytes_valid ge _ _ (IHil _ _ EQ H0)
        | Init_float32 f =>
            obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ H; cases EQ0
            exact add_rev_bytes_valid ge _ _ (IHil _ _ EQ H0)
        | Init_float64 f =>
            obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ H; cases EQ0
            exact add_rev_bytes_valid ge _ _ (IHil _ _ EQ H0)
        | Init_addrof _ _ => cases H
        | Init_space z =>
            simp only at H
            split at H
            · obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ H; cases EQ0
              exact add_zeros_valid ge _ _ (by omega) (IHil _ _ EQ H0)
            · cases H
              refine add_zeros_valid ge _ _ (by omega) ?_
              rw [List.reverse_cons, idlvalid_app]
              exact ⟨H0, ⟨Int.one_dvd _, trivial, trivial⟩⟩

theorem trisection_valid : ∀ il depth sz bytes1 bytes2 il',
    trisection il depth sz = OK (bytes1, bytes2, il') →
    idlvalid ge 0 (List.reverse il) →
    idlvalid ge 0 (List.reverse il') := by
  intro il depth sz bytes1 bytes2 il' H H0
  unfold trisection at H
  obtain ⟨x, EQ, H1⟩ := bind_inversion _ _ _ H
  obtain ⟨⟨b1, il1⟩, EQ1, H2⟩ := bind_inversion _ _ _ H1
  obtain ⟨⟨b2, il2⟩, EQ0, H3⟩ := bind_inversion _ _ _ H2
  cases H3
  obtain ⟨nl1, A1, B1, C1⟩ := decompose_spec _ _ _ _ EQ1
  obtain ⟨nl2, A2, B2, C2⟩ := decompose_spec _ _ _ _ EQ0
  have := normalize_valid ge _ _ _ EQ H0
  rw [A1, A2, List.reverse_append, List.reverse_append, idlvalid_app, idlvalid_app] at this
  exact this.1.1

theorem init_data_size_boid : ∀ i,
    init_data_size i = ((boid i).length : Int) := by
  intro i
  cases i <;> simp only [init_data_size, Genv.bytes_of_init_data, Memdata.length_inj_bytes,
    Memdata.encode_int_length] <;> try rfl
  case Init_space z => rw [List.length_replicate]; omega
  case Init_addrof i _ =>
    cases Genv.find_symbol ge.genv_genv i <;> rfl

theorem init_data_list_size_boidl : ∀ il,
    init_data_list_size il = ((boidl il).length : Int) := by
  intro il
  induction il with
  | nil => rfl
  | cons i il ih =>
      simp only [init_data_list_size, Genv.bytes_of_init_data_list, List.length_append,
        init_data_size_boid ge i, ih]
      omega

theorem init_data_list_size_app : ∀ l1 l2,
    init_data_list_size (l1 ++ l2) = init_data_list_size l1 + init_data_list_size l2 := by
  intro l1
  induction l1 with
  | nil => intro l2; simp [init_data_list_size]
  | cons i l1 ih => intro l2; simp only [List.cons_append, init_data_list_size, ih]; omega

/-! ## Memory areas that are initialized to zeros -/

def reads_as_zeros (m : Mem.mem) (b : Values.block) (from_ to : Int) : Prop :=
  ∀ i, from_ ≤ i ∧ i < to → Mem.loadbytes m b i 1 = some [memval.Byte Byte.zero]

theorem reads_as_zeros_mono : ∀ m b from1 from2 to1 to2,
    reads_as_zeros m b from1 to1 → from1 ≤ from2 → to2 ≤ to1 →
    reads_as_zeros m b from2 to2 := by
  intro m b from1 from2 to1 to2 H H0 H1 i hi
  exact H i ⟨by omega, by omega⟩

theorem reads_as_zeros_unchanged :
    ∀ (P : Values.block → Int → Prop) m b from_ to m',
    reads_as_zeros m b from_ to →
    Mem.unchanged_on P m m' →
    (∀ i, from_ ≤ i ∧ i < to → P b i) →
    reads_as_zeros m' b from_ to := by
  intro P m b from_ to m' H H0 H1 i hi
  exact Mem.loadbytes_unchanged_on P _ _ _ _ _ _ H0 (fun j hj => H1 j ⟨by omega, by omega⟩) (H i hi)

theorem reads_as_zeros_loadbytes : ∀ m b from_ to,
    reads_as_zeros m b from_ to →
    ∀ len pos, from_ ≤ pos → pos + len ≤ to → 0 ≤ len →
    Mem.loadbytes m b pos len = some (List.replicate len.toNat (memval.Byte Byte.zero)) := by
  intro m b from_ to RZ len pos h1 h2 h3
  -- Lean: Rocq's well-founded induction on `len` is an induction on `len.toNat`.
  obtain ⟨k, rfl⟩ : ∃ k : Nat, len = k := ⟨len.toNat, by omega⟩
  rw [Int.toNat_natCast]
  clear h3
  induction k generalizing pos with
  | zero => exact Mem.loadbytes_empty _ _ _ _ (by omega)
  | succ k ih =>
      rw [show ((k + 1 : Nat) : Int) = 1 + (k : Int) by omega,
        List.replicate_succ, ← List.singleton_append]
      apply Mem.loadbytes_concat
      · exact RZ pos ⟨h1, by omega⟩
      · exact ih (pos + 1) (by omega) (by omega)
      · omega
      · omega

theorem reads_as_zeros_equiv : ∀ m b from_ to,
    reads_as_zeros m b from_ to ↔ Genv.readbytes_as_zero m b from_ (to - from_) := by
  intro m b from_ to
  constructor
  · intro H p n H1 H2
    have := reads_as_zeros_loadbytes m b from_ to H n p H1 (by omega) (by omega)
    rwa [Int.toNat_natCast] at this
  · intro H i hi
    exact H i 1 hi.1 (by omega)

/-! ## Semantic correctness of state operations -/

/-- Semantic interpretation of states. -/
structure match_state (s : Initializers.state) (m : Mem.mem) (b : Values.block) : Prop where
  match_range :
    0 ≤ curr s ∧ curr s ≤ total_size s
  match_contents :
    Mem.loadbytes m b 0 (curr s) = some (boidl (List.reverse (init s)))
  match_valid :
    idlvalid ge 0 (List.reverse (init s))
  match_uninitialized :
    reads_as_zeros m b (curr s) (total_size s)

theorem match_size : ∀ s m b,
    match_state ge s m b →
    init_data_list_size (List.reverse (init s)) = curr s := by
  intro s m b H
  rw [init_data_list_size_boidl, Mem.loadbytes_length _ _ _ _ _ H.match_contents]
  have := H.match_range; omega

omit ge in
theorem curr_pad_to : ∀ s pos,
    curr s ≤ curr (pad_to s pos) ∧ pos ≤ curr (pad_to s pos) := by
  intro s pos
  unfold pad_to; split <;> (try dsimp only) <;> omega

omit ge in
theorem total_size_pad_to : ∀ s pos,
    total_size (pad_to s pos) = total_size s := by
  intro s pos
  unfold pad_to; split <;> rfl

theorem pad_to_correct : ∀ pos s m b,
    match_state ge s m b → pos ≤ total_size s →
    match_state ge (pad_to s pos) m b := by
  intro pos s m b H H0
  unfold pad_to
  split
  · exact H
  · rename_i h
    obtain ⟨R, C, V, U⟩ := H
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only
    · omega
    · rw [List.reverse_cons, boidl_rev_cons]
      simp only [Genv.bytes_of_init_data]
      rw [show pos = curr s + (pos - curr s) by omega]
      apply Mem.loadbytes_concat _ _ _ _ _ _ _ C
      · rw [show (curr s + (pos - curr s) - curr s).toNat = (curr s + (pos - curr s) - curr s).toNat
          from rfl]
        have := reads_as_zeros_loadbytes _ _ _ _ U (pos - curr s) (curr s) (Int.le_refl _)
          (by omega) (by omega)
        rw [show curr s + (pos - curr s) - curr s = pos - curr s by omega, Int.zero_add]
        exact this
      · omega
      · omega
    · rw [List.reverse_cons, idlvalid_app]
      exact ⟨V, Int.one_dvd _, trivial, trivial⟩
    · exact reads_as_zeros_mono _ _ _ _ _ _ U (by omega) (Int.le_refl _)

theorem trisection_correct : ∀ s m b pos sz bytes1 bytes2 il,
    match_state ge s m b →
    trisection (init s) (curr s - (pos + sz)) sz = OK (bytes1, bytes2, il) →
    0 ≤ pos → pos + sz ≤ curr s → 0 ≤ sz →
    Mem.loadbytes m b 0 pos = some (boidl (List.reverse il))
    ∧ Mem.loadbytes m b pos sz = some (inj_bytes bytes2)
    ∧ Mem.loadbytes m b (pos + sz) (curr s - (pos + sz)) = some (inj_bytes bytes1) := by
  intro s m b pos sz bytes1 bytes2 il H H0 H1 H2 H3
  obtain ⟨A, B, C⟩ := trisection_boidl ge _ _ _ _ _ _ H0
  have D := H.match_contents
  rw [show curr s = (pos + sz) + (curr s - (pos + sz)) by omega] at D
  obtain ⟨bytes0, bytes1', LB0, LB1, E1⟩ := Mem.loadbytes_split _ _ _ _ _ _ D (by omega) (by omega)
  rw [Int.zero_add] at LB1
  obtain ⟨bytes3, bytes2', LB3, LB2, E2⟩ :=
    Mem.loadbytes_split _ _ _ _ _ _ LB0 (by omega) (by omega)
  rw [Int.zero_add] at LB2
  rw [A, ← List.append_assoc] at E1
  obtain ⟨E3, E4⟩ := list_append_injective_r _ _ _ _ E1
    (by rw [Memdata.length_inj_bytes, Mem.loadbytes_length _ _ _ _ _ LB1, B])
  rw [E2] at E3
  obtain ⟨E5, E6⟩ := list_append_injective_r _ _ _ _ E3
    (by rw [Memdata.length_inj_bytes, Mem.loadbytes_length _ _ _ _ _ LB2, C])
  refine ⟨?_, ?_, ?_⟩
  · rw [LB3, E5]
  · rw [LB2, E6]
  · rw [LB1, E4]

theorem decode_int_zero_ext : ∀ n bytes,
    0 ≤ n ∧ n ≤ 4 → n = (bytes.length : Int) →
    Int.zero_ext (n * 8) (Int.repr (decode_int bytes)) = Int.repr (decode_int bytes) := by
  intro n bytes H H0
  have A : 0 ≤ decode_int bytes ∧ decode_int bytes < two_p (n * 8) := by
    rw [H0, ← Memdata.rev_if_be_length bytes]
    exact Memdata.int_of_bytes_range _
  have B : two_p (n * 8) ≤ two_p 32 := two_p_monotone (n * 8) 32 ⟨by omega, by omega⟩
  have E : two_p (n * 8) = 2 ^ (n * 8).toNat := by unfold two_p; rw [if_neg (by omega)]
  have h32 : two_p 32 = 4294967296 := by decide
  have hmax : Wrd.max_unsigned 32 = 4294967295 := by decide
  rw [E] at A B
  rw [h32] at B
  show Wrd.zero_ext (n * 8) (Wrd.repr 32 (decode_int bytes)) = Wrd.repr 32 (decode_int bytes)
  unfold Wrd.zero_ext
  split
  · rename_i h
    have : n = 0 := by omega
    subst this
    have : decode_int bytes = 0 := by simp at A; omega
    rw [this]; rfl
  · rw [Wrd.unsigned_repr _ ⟨A.1, by rw [hmax]; omega⟩]
    show Wrd.repr 32 (zmod (decode_int bytes) ((2 : Int) ^ (n * 8).toNat)) = _
    rw [zmod, Int.fmod_eq_emod_of_nonneg _ (by omega), Int.emod_eq_of_lt A.1 A.2]

theorem load_int_correct : ∀ s m b pos isz i v,
    match_state ge s m b →
    load_int s pos isz = OK i →
    Mem.load (chunk_for_carrier isz) m b pos = some v →
    v = Vint i := by
  intro s m b pos isz i v MS RI LD
  obtain ⟨PERM, ALIGN⟩ := Mem.load_valid_access _ _ _ _ _ LD
  unfold load_int at RI
  dsimp only at RI
  generalize hchunk : chunk_for_carrier isz = chunk at *
  generalize hsz : size_chunk chunk = sz at *
  have : sz > 0 := hsz ▸ Memdata.size_chunk_pos chunk
  split at RI
  · rename_i hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hb1, hb2⟩ := hb
    generalize hs1 : pad_to s (pos + sz) = s1 at RI
    have H : pos + sz ≤ curr s1 := hs1 ▸ (curr_pad_to s (pos + sz)).2
    obtain ⟨⟨bytes1, bytes2, il⟩, EQ, EQ0⟩ := bind_inversion _ _ _ RI
    cases EQ0
    have MS' : match_state ge s1 m b := hs1 ▸ pad_to_correct ge _ _ _ _ MS hb2
    obtain ⟨L1, L2, L3⟩ := trisection_correct ge _ _ _ _ _ _ _ _ MS' EQ hb1 H (by omega)
    have LEN : (bytes2.length : Int) = sz := by
      have := Mem.loadbytes_length _ _ _ _ _ L2
      rw [Memdata.length_inj_bytes] at this; omega
    have E := Mem.loadbytes_load _ _ _ _ _ (hsz ▸ L2) ALIGN
    rw [LD] at E; cases E
    unfold decode_val; rw [Memdata.proj_inj_bytes]
    subst hchunk
    cases isz <;> simp only [chunk_for_carrier, size_chunk] at hsz ⊢ <;> subst hsz
    all_goals first
      | rfl
      | exact congrArg Vint (decode_int_zero_ext 1 bytes2 ⟨by omega, by omega⟩ (by omega))
      | exact congrArg Vint (decode_int_zero_ext 2 bytes2 ⟨by omega, by omega⟩ (by omega))
  · cases RI

theorem loadbytes_concat_3 : ∀ m b ofs1 len1 l1 ofs2 len2 l2 ofs3 len3 l3 len,
    Mem.loadbytes m b ofs1 len1 = some l1 →
    Mem.loadbytes m b ofs2 len2 = some l2 →
    Mem.loadbytes m b ofs3 len3 = some l3 →
    ofs2 = ofs1 + len1 → ofs3 = ofs2 + len2 → 0 ≤ len1 → 0 ≤ len2 → 0 ≤ len3 →
    len = len1 + len2 + len3 →
    Mem.loadbytes m b ofs1 len = some (l1 ++ (l2 ++ l3)) := by
  intro m b ofs1 len1 l1 ofs2 len2 l2 ofs3 len3 l3 len H H0 H1 H2 H3 H4 H5 H6 H7
  rw [H7, _root_.Int.add_assoc]
  apply Mem.loadbytes_concat _ _ _ _ _ _ _ H
  · apply Mem.loadbytes_concat
    · rw [← H2]; exact H0
    · rw [← H2, ← H3]; exact H1
    · omega
    · omega
  · omega
  · omega

theorem store_data_correct : ∀ s m b pos i s' m',
    match_state ge s m b →
    store_data s pos i = OK s' →
    Genv.store_init_data ge.genv_genv m b pos i = some m' →
    (match i with | Init_space _ => False | _ => True) →
    match_state ge s' m' b := by
  intro s m b pos i s' m' MS ST SI NOSPACE
  have ALIGN := Genv.store_init_data_aligned _ _ _ _ _ _ SI
  have VALID : idvalid ge i := by
    cases i <;> simp only [idvalid] <;> try trivial
    rename_i id ofs
    simp only [Genv.store_init_data] at SI
    cases E : Genv.find_symbol ge.genv_genv id with
    | none => rw [E] at SI; cases SI
    | some b0 => exact ⟨b0, rfl⟩
  unfold store_data at ST
  dsimp only at ST
  generalize hsz : init_data_size i = sz at *
  have : sz ≥ 0 := hsz ▸ init_data_size_pos i
  split at ST
  case isFalse => cases ST
  rename_i hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have U : Mem.unchanged_on (fun _ i => ¬(pos ≤ i ∧ i < pos + sz)) m m' :=
    Genv.store_init_data_unchanged _ _ _ _ _ _ _ SI (fun ofs h hP => hP (hsz ▸ h))
  have D := store_init_data_loadbytes ge _ _ _ _ _ SI NOSPACE
  rw [hsz] at D
  obtain ⟨R, C, V, Z⟩ := MS
  split at ST
  · rename_i hc
    cases ST
    generalize hil : (if curr s < pos then Init_space (pos - curr s) :: init s else init s) = il
    have IL : boidl (List.reverse il) =
        boidl (List.reverse (init s)) ++ List.replicate (pos - curr s).toNat (memval.Byte Byte.zero) := by
      subst hil
      split
      · rw [List.reverse_cons, boidl_rev_cons]; simp only [Genv.bytes_of_init_data]
        try (congr 2; omega)
      · rw [Z_to_nat_neg _ (by omega)]; simp
    have ILS : init_data_list_size (List.reverse il) = pos := by
      have MSZ := match_size ge s m b ⟨R, C, V, Z⟩
      subst hil
      split
      · rw [List.reverse_cons, init_data_list_size_app, MSZ]
        simp only [init_data_list_size, init_data_size]; omega
      · omega
    constructor <;> dsimp only
    · omega
    · rw [List.reverse_cons, boidl_rev_cons, IL, List.append_assoc]
      apply loadbytes_concat_3 _ _ _ (curr s) _ (curr s) (pos - curr s) _ pos sz
      · exact Mem.loadbytes_unchanged_on _ _ _ _ _ _ _ U (fun j hj => by omega) C
      · exact Mem.loadbytes_unchanged_on _ _ _ _ _ _ _ U (fun j hj => by omega)
          (reads_as_zeros_loadbytes _ _ _ _ Z _ _ (Int.le_refl _) (by omega) (by omega))
      · exact D
      all_goals omega
    · rw [List.reverse_cons, idlvalid_app]
      refine ⟨?_, ?_⟩
      · subst hil
        split
        · rw [List.reverse_cons, idlvalid_app]; exact ⟨V, Int.one_dvd _, trivial, trivial⟩
        · exact V
      · rw [Int.zero_add, ILS]; exact ⟨ALIGN, VALID, trivial⟩
    · refine reads_as_zeros_unchanged _ _ _ _ _ _ ?_ U (fun j hj => by omega)
      exact reads_as_zeros_mono _ _ _ _ _ _ Z (by omega) (Int.le_refl _)
  · rename_i hc
    generalize hs1 : pad_to s (pos + sz) = s1 at ST
    obtain ⟨⟨bytes1, bytes2, il⟩, EQ, EQ0⟩ := bind_inversion _ _ _ ST
    cases EQ0
    have H : pos + sz ≤ curr s1 := hs1 ▸ (curr_pad_to s (pos + sz)).2
    have MS' : match_state ge s1 m b := hs1 ▸ pad_to_correct ge _ _ _ _ ⟨R, C, V, Z⟩ hb2
    obtain ⟨L1, L2, L3⟩ := trisection_correct ge _ _ _ _ _ _ _ _ MS' EQ hb1 H (by omega)
    constructor <;> dsimp only
    · exact MS'.match_range
    · rw [add_rev_bytes_spec, List.reverse_append, List.reverse_cons, List.map_reverse,
        List.reverse_reverse, boidl_app, boidl_rev_cons, boidl_init_bytes, List.append_assoc]
      apply loadbytes_concat_3 _ _ _ pos _ pos sz _ (pos + sz) (curr s1 - (pos + sz))
      · exact Mem.loadbytes_unchanged_on _ _ _ _ _ _ _ U (fun j hj => by omega) L1
      · exact D
      · exact Mem.loadbytes_unchanged_on _ _ _ _ _ _ _ U (fun j hj => by omega) L3
      all_goals omega
    · apply add_rev_bytes_valid
      rw [List.reverse_cons, idlvalid_app]
      refine ⟨trisection_valid ge _ _ _ _ _ _ EQ MS'.match_valid, ?_⟩
      rw [init_data_list_size_boidl, Mem.loadbytes_length _ _ _ _ _ L1, Int.zero_add,
        Int.toNat_of_nonneg hb1]
      exact ⟨ALIGN, VALID, trivial⟩
    · exact reads_as_zeros_unchanged _ _ _ _ _ _ MS'.match_uninitialized U (fun j hj => by omega)

theorem store_int_correct : ∀ s m b pos isz n s' m',
    match_state ge s m b →
    store_int s pos isz n = OK s' →
    Mem.store (chunk_for_carrier isz) m b pos (Vint n) = some m' →
    match_state ge s' m' b := by
  intro s m b pos isz n s' m' H H0 H1
  apply store_data_correct ge _ _ _ _ _ _ _ H H0
  · cases isz <;> exact H1
  · cases isz <;> trivial

theorem init_data_list_of_state_correct : ∀ s m b il b' m1,
    match_state ge s m b →
    init_data_list_of_state s = OK il →
    Mem.range_perm m1 b' 0 (total_size s) Cur Writable →
    reads_as_zeros m1 b' 0 (total_size s) →
    ∃ m2,
       Genv.store_init_data_list ge.genv_genv m1 b' 0 il = some m2
    ∧ Mem.loadbytes m2 b' 0 (init_data_list_size il) = Mem.loadbytes m b 0 (total_size s) := by
  intro s m b il b' m1 H H0 H1 H2
  unfold init_data_list_of_state at H0
  split at H0
  case isFalse => cases H0
  rename_i LE
  cases H0
  generalize hs1 : pad_to s (total_size s) = s1
  have MS1 : match_state ge s1 m b := hs1 ▸ pad_to_correct ge _ _ _ _ H (Int.le_refl _)
  rw [reads_as_zeros_equiv, Int.sub_zero] at H2
  have C : curr s1 = total_size s := by
    subst hs1; unfold pad_to; split <;> (try dsimp only) <;> omega
  have A : Genv.init_data_list_aligned 0 (List.reverse (init s1)) := by
    have := MS1.match_valid
    generalize List.reverse (init s1) = l at this
    generalize (0 : Int) = q at this ⊢
    induction l generalizing q with
    | nil => trivial
    | cons i l ih => exact ⟨this.1, ih _ this.2.2⟩
  have B : ∀ id ofs, Init_addrof id ofs ∈ List.reverse (init s1) →
      ∃ b, Genv.find_symbol ge.genv_genv id = some b := by
    intro id ofs
    have := MS1.match_valid
    generalize List.reverse (init s1) = l at this
    generalize (0 : Int) = q at this
    induction l generalizing q with
    | nil => intro h; cases h
    | cons i l ih =>
        intro h
        cases h with
        | head => exact this.2.1
        | tail _ h => exact ih _ this.2.2 h
  have MSZ := match_size ge _ _ _ MS1
  obtain ⟨m2, ST⟩ := Genv.store_init_data_list_exists ge.genv_genv b' _ m1 0
    (by rw [Int.zero_add, MSZ, C]; exact H1) A B
  refine ⟨m2, ?_, ?_⟩
  · exact ST
  · rw [Genv.store_init_data_list_loadbytes ge.genv_genv _ _ _ _ _ ST
      (by rw [MSZ, C]; exact H2)]
    rw [← C]
    exact MS1.match_contents.symm

/-! ## Total size properties -/

omit ge in
theorem total_size_store_data : ∀ s pos i s',
    store_data s pos i = OK s' → total_size s' = total_size s := by
  intro s pos i s' H
  unfold store_data at H
  dsimp only at H
  split at H
  case isFalse => cases H
  split at H
  · cases H; rfl
  · obtain ⟨⟨bytes1, bytes2, il2⟩, _, EQ0⟩ := bind_inversion _ _ _ H
    cases EQ0
    exact total_size_pad_to _ _

omit ge in
theorem total_size_transl_init_bitfield : ∀ ce s ty sz p w i pos s',
    transl_init_bitfield ce s ty sz p w i pos = OK s' → total_size s' = total_size s := by
  intro ce s ty sz p w i pos s' H
  unfold transl_init_bitfield at H
  cases i with
  | Init_single a =>
      obtain ⟨x, _, EQ0⟩ := bind_inversion _ _ _ H
      cases x with
      | Vint n =>
          obtain ⟨x0, _, EQ2⟩ := bind_inversion _ _ _ EQ0
          exact total_size_store_data _ _ _ _ EQ2
      | _ => cases EQ0
  | _ => cases H

mutual

theorem total_size_transl_init_rec : ∀ ce s ty i pos s',
    transl_init_rec ce s ty i pos = OK s' → total_size s' = total_size s := by
  intro ce s ty i pos s' H
  rw [transl_init_rec.eq_def] at H
  cases i with
  | Init_single a =>
      simp only at H
      obtain ⟨x, _, EQ0⟩ := bind_inversion _ _ _ H
      exact total_size_store_data _ _ _ _ EQ0
  | Init_array il =>
      cases ty <;> (try simp only at H) <;> try cases H
      split at H
      · exact total_size_transl_init_array _ _ _ _ _ _ H
      · cases H
  | Init_struct il =>
      cases ty <;> (try simp only at H) <;> try cases H
      obtain ⟨x, _, EQ0⟩ := bind_inversion _ _ _ H
      cases hsu : co_su x <;> rw [hsu] at EQ0
      · exact total_size_transl_init_struct _ _ _ _ _ _ _ EQ0
      · cases EQ0
  | Init_union f i1 =>
      cases ty <;> (try simp only at H) <;> try cases H
      obtain ⟨x, _, EQ0⟩ := bind_inversion _ _ _ H
      cases hsu : co_su x <;> rw [hsu] at EQ0
      · cases EQ0
      · obtain ⟨x1, _, EQ2⟩ := bind_inversion _ _ _ EQ0
        obtain ⟨⟨delta, layout⟩, _, EQ4⟩ := bind_inversion _ _ _ EQ2
        cases layout with
        | Full => exact total_size_transl_init_rec _ _ _ _ _ _ EQ4
        | Bits => exact total_size_transl_init_bitfield _ _ _ _ _ _ _ _ _ EQ4

theorem total_size_transl_init_array : ∀ ce s tyelt il pos s',
    transl_init_array ce s tyelt il pos = OK s' → total_size s' = total_size s := by
  intro ce s tyelt il pos s' H
  rw [transl_init_array.eq_def] at H
  cases il with
  | Init_nil => cases H; rfl
  | Init_cons i1 il' =>
      obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ H
      exact (total_size_transl_init_array _ _ _ _ _ _ EQ0).trans
        (total_size_transl_init_rec _ _ _ _ _ _ EQ)

theorem total_size_transl_init_struct : ∀ ce s ms il base pos s',
    transl_init_struct ce s ms il base pos = OK s' → total_size s' = total_size s := by
  intro ce s ms il base pos s' H
  cases il with
  | Init_nil => rw [transl_init_struct.eq_def] at H; cases H; rfl
  | Init_cons i1 il' =>
      rw [transl_init_struct.eq_def] at H
      simp only at H
      induction ms generalizing pos with
      | nil => rw [transl_init_struct.init.eq_def] at H; cases H
      | cons a ms IHms =>
          rw [transl_init_struct.init.eq_def] at H
          simp only at H
          split at H
          · exact IHms _ H
          · obtain ⟨⟨delta, layout⟩, _, EQ0⟩ := bind_inversion _ _ _ H
            obtain ⟨x1, EQ1, EQ2⟩ := bind_inversion _ _ _ EQ0
            refine (total_size_transl_init_struct _ _ _ _ _ _ _ EQ2).trans ?_
            cases layout with
            | Full => exact total_size_transl_init_rec _ _ _ _ _ _ EQ1
            | Bits => exact total_size_transl_init_bitfield _ _ _ _ _ _ _ _ _ EQ1

end

/-! # Soundness of the translation of initializers -/

/-! Soundness for single initializers. -/

inductive exec_assign : Mem.mem → Values.block → Int → bitfield → type → val → Mem.mem → Prop where
  | exec_assign_full : ∀ {m b ofs ty v m' chunk},
      access_mode ty = By_value chunk →
      Mem.store chunk m b ofs v = some m' →
      exec_assign m b ofs Full ty v m'
  | exec_assign_bits : ∀ {m b ofs sz sg sg1 attr pos width ty n m' c},
      type_is_volatile ty = false →
      0 ≤ pos → 0 < width → pos + width ≤ bitsize_intsize sz →
      sg1 = (if width < bitsize_intsize sz then Signed else sg) →
      Mem.load (chunk_for_carrier sz) m b ofs = some (Vint c) →
      Mem.store (chunk_for_carrier sz) m b ofs
                (Vint (Int.bitfield_insert (first_bit sz pos width) width c n)) = some m' →
      exec_assign m b ofs (Bits sz sg pos width) (Tint sz sg1 attr) (Vint n) m'

open exec_assign

theorem transl_init_single_sound :
    ∀ ty a data f m v1 ty1 m' v b ofs m'',
    transl_init_single ge ty a = OK data →
    star (Csem.step · S) ge (ExprState f a Kstop empty_env m) E0
      (ExprState f (Eval v1 ty1) Kstop empty_env m') →
    sem_cast v1 ty1 ty m' = some v →
    exec_assign m' b ofs Full ty v m'' →
    Genv.store_init_data ge.genv_genv m b ofs data = some m''
    ∧ (match data with | Init_space _ => False | _ => True) := by
  intro ty a data f m v1 ty1 m' v b ofs m'' TR STEPS CAST ASG
  obtain ⟨x0, EQ, EQ0⟩ := bind_inversion _ _ _ TR
  obtain ⟨x, EQ1, EQ2⟩ := bind_inversion _ _ _ EQ
  obtain ⟨A, B, C⟩ := constval_steps ge S _ _ _ _ _ _ _ STEPS EQ1
  subst A B
  have D := sem_cast_match ge _ _ _ _ _ _ _ CAST EQ2 C
  cases ASG with
  | @exec_assign_full _ _ _ chunk A ST =>
  unfold Genv.store_init_data
  cases D with
  | inject_int i =>
      cases ty with
      | Tint sz sg att =>
          cases sz <;> simp only at EQ0 <;> cases EQ0 <;> refine ⟨?_, trivial⟩ <;> dsimp only
          · cases sg <;> simp only [access_mode, mode.By_value.injEq] at A <;> subst A
            · rw [← Mem.store_signed_unsigned_8]; exact ST
            · exact ST
          · cases sg <;> simp only [access_mode, mode.By_value.injEq] at A <;> subst A
            · rw [← Mem.store_signed_unsigned_16]; exact ST
            · exact ST
          · simp only [access_mode, mode.By_value.injEq] at A; subst A; exact ST
          · simp only [access_mode, mode.By_value.injEq] at A; subst A
            rw [← Mem.store_bool_unsigned_8]; exact ST
      | Tpointer _ _ => simp [Archi.ptr64, assertion_failed] at EQ0
      | _ => cases EQ0
  | inject_long i =>
      cases ty with
      | Tlong sg att =>
          cases EQ0
          simp only [access_mode, mode.By_value.injEq] at A; subst A; exact ⟨ST, trivial⟩
      | Tpointer _ _ =>
          simp only [Archi.ptr64, if_true] at EQ0; cases EQ0
          simp only [access_mode, mode.By_value.injEq] at A; subst A; exact ⟨ST, trivial⟩
      | _ => cases EQ0
  | inject_float f1 =>
      cases ty with
      | Tfloat fs att =>
          cases fs <;> cases EQ0
          simp only [access_mode, mode.By_value.injEq] at A; subst A; exact ⟨ST, trivial⟩
      | _ => cases EQ0
  | inject_single f1 =>
      cases ty with
      | Tfloat fs att =>
          cases fs <;> cases EQ0
          simp only [access_mode, mode.By_value.injEq] at A; subst A; exact ⟨ST, trivial⟩
      | _ => cases EQ0
  | inject_ptr b1 ofs1 b2 ofs2 delta H H0 =>
      unfold inj at H
      have X : data = Init_addrof b1 ofs1 ∧ chunk = Mptr := by
        cases ty with
        | Tint sz sg att =>
            cases sz <;> simp [Archi.ptr64, assertion_failed] at EQ0
        | Tlong sg att =>
            simp only [Archi.ptr64, if_true] at EQ0; cases EQ0
            simp only [access_mode, mode.By_value.injEq] at A
            exact ⟨rfl, A.symm⟩
        | Tpointer _ _ =>
            cases EQ0
            simp only [access_mode, mode.By_value.injEq] at A
            exact ⟨rfl, A.symm⟩
        | _ => cases EQ0
      obtain ⟨X1, X2⟩ := X
      subst X1 X2
      cases E : Genv.find_symbol ge.genv_genv b1 with
      | none => rw [E] at H; cases H
      | some b' =>
          rw [E] at H; cases H
          refine ⟨?_, trivial⟩
          simp only
          rw [H0] at ST
          have : Ptrofs.add ofs1 (Ptrofs.repr 0) = ofs1 := by
            simp only [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]; bv_omega
          rw [this] at ST; rw [E]; exact ST
  | val_inject_undef => cases EQ0

/- Hypothesis ce_consistent: composite_env_consistent ge. -/

/-! A semantics for general initializers -/

def dummy_function := Csyntax.function.mkfunction Tvoid AST.cc_default [] [] Sskip

def initialized_fields_of_struct (ms : members) (pos : Int) :
    res (List ((Int × bitfield) × type)) :=
  match ms with
  | [] =>
      OK []
  | m :: ms' =>
      let pos' := next_field ge.genv_cenv pos m
      if member_not_initialized m
      then initialized_fields_of_struct ms' pos'
      else do
        let ofs_bf ← layout_field ge.genv_cenv pos m
        let l ← initialized_fields_of_struct ms' pos'
        OK ((ofs_bf, type_member m) :: l)

mutual

inductive exec_init : Mem.mem → Values.block → Int → bitfield → type → initializer → Mem.mem → Prop where
  | exec_init_single_ : ∀ {m b ofs bf ty a v1 ty1 m' v m''},
      star (Csem.step · S) ge (ExprState dummy_function a Kstop empty_env m)
                E0 (ExprState dummy_function (Eval v1 ty1) Kstop empty_env m') →
      sem_cast v1 ty1 ty m' = some v →
      exec_assign m' b ofs bf ty v m'' →
      exec_init m b ofs bf ty (Init_single a) m''
  | exec_init_array_ : ∀ {m b ofs ty sz a il m'},
      exec_init_array m b ofs ty sz il m' →
      exec_init m b ofs Full (Tarray ty sz a) (Init_array il) m'
  | exec_init_struct_ : ∀ {m b ofs id a il co flds m'},
      (ge.genv_cenv ! id) = some co → co_su co = Struct →
      initialized_fields_of_struct ge (co_members co) 0 = OK flds →
      exec_init_struct m b ofs flds il m' →
      exec_init m b ofs Full (Tstruct id a) (Init_struct il) m'
  | exec_init_union_ : ∀ {m b ofs id a f i co ty pos bf m'},
      (ge.genv_cenv ! id) = some co → co_su co = .Union →
      field_type f (co_members co) = OK ty →
      union_field_offset ge f (co_members co) = OK (pos, bf) →
      exec_init m b (ofs + pos) bf ty i m' →
      exec_init m b ofs Full (Tunion id a) (Init_union f i) m'

inductive exec_init_array : Mem.mem → Values.block → Int → type → Int → initializer_list → Mem.mem → Prop where
  | exec_init_array_nil : ∀ {m b ofs ty sz},
      sz ≥ 0 →
      exec_init_array m b ofs ty sz Init_nil m
  | exec_init_array_cons : ∀ {m b ofs ty sz i1 il m' m''},
      exec_init m b ofs Full ty i1 m' →
      exec_init_array m' b (ofs + sizeof ge ty) ty (sz - 1) il m'' →
      exec_init_array m b ofs ty sz (Init_cons i1 il) m''

inductive exec_init_struct : Mem.mem → Values.block → Int → List ((Int × bitfield) × type) →
    initializer_list → Mem.mem → Prop where
  | exec_init_struct_nil : ∀ {m b ofs},
      exec_init_struct m b ofs [] Init_nil m
  | exec_init_struct_cons : ∀ {m b ofs pos bf ty l i1 il m' m''},
      exec_init m b (ofs + pos) bf ty i1 m' →
      exec_init_struct m' b ofs l il m'' →
      exec_init_struct m b ofs (((pos, bf), ty) :: l) (Init_cons i1 il) m''

end

open exec_init exec_init_array exec_init_struct

-- Rocq: Scheme exec_init_ind3 := Minimality for exec_init Sort Prop
-- Rocq:   with exec_init_array_ind3 := Minimality for exec_init_array Sort Prop
-- Rocq:   with exec_init_struct_ind3 := Minimality for exec_init_struct Sort Prop.
-- Rocq: Combined Scheme exec_init_scheme from exec_init_ind3, exec_init_array_ind3, exec_init_struct_ind3.
/-! Lean: the minimality schemes and their combination are not stated (EXCEPTIONS.md rows
`omitted`): Lean generates the mutual recursors `exec_init.rec`, and `transl_init_rec_sound`
is proved by mutual structural recursion on the three derivations. -/

theorem exec_init_array_length :
    ∀ m b ofs ty sz il m',
    exec_init_array ge S m b ofs ty sz il m' → sz ≥ 0 := by
  intro m b ofs ty sz il m' H
  refine exec_init_array.rec (motive_1 := fun _ _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ sz _ _ _ => sz ≥ 0) (motive_3 := fun _ _ _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ H
  all_goals intros
  all_goals first | trivial | omega

-- Lean: the conclusions of the three parts of `transl_init_rec_sound`, the motives of the mutual
-- induction (Rocq: `exec_init_scheme`).
private def sound_init (m : Mem.mem) (b : Values.block) (ofs : Int) (bf : bitfield) (ty : type)
    (i : initializer) (m' : Mem.mem) : Prop :=
  ∀ s s',
  match_state ge s m b →
  (match bf with
   | Full => transl_init_rec ge s ty i ofs
   | Bits sz _sg p w => transl_init_bitfield ge s ty sz p w i ofs) = OK s' →
  match_state ge s' m' b

private def sound_array (m : Mem.mem) (b : Values.block) (ofs : Int) (ty : type) (il : initializer_list)
    (m' : Mem.mem) : Prop :=
  ∀ s s',
  match_state ge s m b →
  transl_init_array ge s ty il ofs = OK s' →
  match_state ge s' m' b

private def sound_struct (m : Mem.mem) (b : Values.block) (ofs : Int)
    (flds : List ((Int × bitfield) × type)) (il : initializer_list) (m' : Mem.mem) : Prop :=
  ∀ s s' ms pos,
  match_state ge s m b →
  initialized_fields_of_struct ge ms pos = OK flds →
  transl_init_struct ge s ms il ofs pos = OK s' →
  match_state ge s' m' b

-- Lean: the three parts of `transl_init_rec_sound` by the mutual recursors, with the eight cases of
-- Rocq's proof by `exec_init_scheme`.
private theorem transl_init_rec_sound_aux :
    (∀ m b ofs bf ty i m', exec_init ge S m b ofs bf ty i m' → sound_init ge m b ofs bf ty i m')
  ∧ (∀ m b ofs ty sz il m', exec_init_array ge S m b ofs ty sz il m' → sound_array ge m b ofs ty il m')
  ∧ (∀ m b ofs flds il m', exec_init_struct ge S m b ofs flds il m' →
      sound_struct ge m b ofs flds il m') := by
  -- single
  have C1 : ∀ {m b ofs bf ty a v1 ty1 m' v m''},
      star (Csem.step · S) ge (ExprState dummy_function a Kstop empty_env m)
        E0 (ExprState dummy_function (Eval v1 ty1) Kstop empty_env m') →
      sem_cast v1 ty1 ty m' = some v →
      exec_assign m' b ofs bf ty v m'' →
      sound_init ge m b ofs bf ty (Init_single a) m'' := by
    intro m b ofs bf ty a v1 ty1 m1 v m'' STEP CAST ASG s s' MS TR
    cases bf with
    | Full =>
        simp only at TR
        rw [transl_init_rec.eq_def] at TR
        simp only at TR
        obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ TR
        obtain ⟨P, Q⟩ := transl_init_single_sound ge S _ _ _ _ _ _ _ _ _ _ _ _ EQ STEP CAST ASG
        exact store_data_correct ge _ _ _ _ _ _ _ MS EQ0 P Q
    | Bits sz sg pos width =>
        dsimp only at TR
        unfold transl_init_bitfield at TR
        obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ TR
        obtain ⟨x1, EQ1, EQ2⟩ := bind_inversion _ _ _ EQ
        obtain ⟨A, B, C⟩ := constval_steps ge S _ _ _ _ _ _ _ STEP EQ1
        subst A B
        have D := sem_cast_match ge _ _ _ _ _ _ _ CAST EQ2 C
        cases ASG with
        | @exec_assign_bits _ _ sg1 attr _ _ _ n _ c _ _ _ _ _ LD ST =>
            cases D with
            | inject_int _ =>
                simp only at EQ0
                obtain ⟨x2, EQ3, EQ4⟩ := bind_inversion _ _ _ EQ0
                have E : Vint c = Vint x2 := load_int_correct ge _ _ _ _ _ _ _ MS EQ3 LD
                cases E
                exact store_int_correct ge _ _ _ _ _ _ _ _ MS EQ4 ST
            | val_inject_undef => cases EQ0
  -- array
  have C2 : ∀ {m b ofs ty sz a il m'},
      exec_init_array ge S m b ofs ty sz il m' → sound_array ge m b ofs ty il m' →
      sound_init ge m b ofs Full (Tarray ty sz a) (Init_array il) m' := by
    intro m b ofs ty sz a il m' _ IH s s' MS TR
    simp only at TR
    rw [transl_init_rec.eq_def] at TR
    simp only at TR
    split at TR
    · exact IH _ _ MS TR
    · cases TR
  -- struct
  have C3 : ∀ {m b ofs id a il co flds m'},
      (ge.genv_cenv ! id) = some co → co_su co = Struct →
      initialized_fields_of_struct ge (co_members co) 0 = OK flds →
      exec_init_struct ge S m b ofs flds il m' → sound_struct ge m b ofs flds il m' →
      sound_init ge m b ofs Full (Tstruct id a) (Init_struct il) m' := by
    intro m b ofs id a il co flds m' H1 H2 H3 _ IH s s' MS TR
    simp only at TR
    rw [transl_init_rec.eq_def] at TR
    simp only at TR
    obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ TR
    simp only [lookup_composite] at EQ
    rw [H1] at EQ; cases EQ
    rw [H2] at EQ0
    exact IH _ _ _ _ MS H3 EQ0
  -- union
  have C4 : ∀ {m b ofs id a f i co ty pos bf m'},
      (ge.genv_cenv ! id) = some co → co_su co = .Union →
      field_type f (co_members co) = OK ty →
      union_field_offset ge f (co_members co) = OK (pos, bf) →
      exec_init ge S m b (ofs + pos) bf ty i m' → sound_init ge m b (ofs + pos) bf ty i m' →
      sound_init ge m b ofs Full (Tunion id a) (Init_union f i) m' := by
    intro m b ofs id a f i1 co ty1 pos bf1 m' H1 H2 H3 H4 _ IH s s' MS TR
    simp only at TR
    rw [transl_init_rec.eq_def] at TR
    simp only at TR
    obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ TR
    simp only [lookup_composite] at EQ
    rw [H1] at EQ; cases EQ
    rw [H2] at EQ0
    obtain ⟨x1, EQ1, EQ2⟩ := bind_inversion _ _ _ EQ0
    rw [H3] at EQ1; cases EQ1
    obtain ⟨x2, EQ3, EQ4⟩ := bind_inversion _ _ _ EQ2
    rw [show union_field_offset ge.genv_cenv f (co_members co) = OK (pos, bf1) from H4] at EQ3
    cases EQ3
    dsimp only at EQ4
    exact IH _ _ MS (by cases bf1 <;> exact EQ4)
  -- array nil
  have C5 : ∀ {m b ofs ty} {sz : Int}, sz ≥ 0 → sound_array ge m b ofs ty Init_nil m := by
    intro m b ofs ty sz _ s s' MS TR
    rw [transl_init_array.eq_def] at TR; simp only at TR; cases TR; exact MS
  -- array cons
  have C6 : ∀ {m b ofs ty sz i1 il m' m''},
      exec_init ge S m b ofs Full ty i1 m' →
      exec_init_array ge S m' b (ofs + sizeof ge ty) ty (sz - 1) il m'' →
      sound_init ge m b ofs Full ty i1 m' →
      sound_array ge m' b (ofs + sizeof ge ty) ty il m'' →
      sound_array ge m b ofs ty (Init_cons i1 il) m'' := by
    intro m b ofs ty sz i1 il m' m'' _ _ IH1 IH2 s s' MS TR
    rw [transl_init_array.eq_def] at TR; simp only at TR
    obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ TR
    exact IH2 _ _ (IH1 _ _ MS EQ) EQ0
  -- struct nil
  have C7 : ∀ {m b ofs}, sound_struct ge m b ofs [] Init_nil m := by
    intro m b ofs s s' ms pos MS _ TR
    rw [transl_init_struct.eq_def] at TR; simp only at TR; cases TR; exact MS
  -- struct cons
  have C8 : ∀ {m b ofs pos bf ty l i1 il m' m''},
      exec_init ge S m b (ofs + pos) bf ty i1 m' →
      exec_init_struct ge S m' b ofs l il m'' →
      sound_init ge m b (ofs + pos) bf ty i1 m' →
      sound_struct ge m' b ofs l il m'' →
      sound_struct ge m b ofs (((pos, bf), ty) :: l) (Init_cons i1 il) m'' := by
    intro m b ofs pos1 bf ty l i1 il1 m1 m'' _ _ IH1 IH2 s s' ms pos MS IF TR
    rw [transl_init_struct.eq_def] at TR; simp only at TR
    induction ms generalizing pos with
    | nil => simp only [initialized_fields_of_struct] at IF; cases IF
    | cons m2 ms IHms =>
        rw [transl_init_struct.init.eq_def] at TR
        simp only at TR
        simp only [initialized_fields_of_struct] at IF
        split at TR
        · rename_i hni
          rw [if_pos hni] at IF
          exact IHms _ IF TR
        · rename_i hni
          rw [if_neg hni] at IF
          obtain ⟨⟨delta, layout⟩, EQ, EQ0⟩ := bind_inversion _ _ _ TR
          obtain ⟨x, EQ1, EQ2⟩ := bind_inversion _ _ _ IF
          obtain ⟨x0, EQ3, EQ4⟩ := bind_inversion _ _ _ EQ2
          rw [EQ] at EQ1; cases EQ1; cases EQ4
          obtain ⟨x1, EQ5, EQ6⟩ := bind_inversion _ _ _ EQ0
          dsimp only at EQ5
          have MS1 := IH1 _ _ MS (by cases bf <;> exact EQ5)
          exact IH2 _ _ _ _ MS1 EQ3 EQ6
  refine ⟨fun m b ofs bf ty i m' H => ?_, fun m b ofs ty sz il m' H => ?_,
    fun m b ofs flds il m' H => ?_⟩
  · exact exec_init.rec (motive_1 := fun m b ofs bf ty i m' _ => sound_init ge m b ofs bf ty i m')
      (motive_2 := fun m b ofs ty _ il m' _ => sound_array ge m b ofs ty il m')
      (motive_3 := fun m b ofs flds il m' _ => sound_struct ge m b ofs flds il m')
      C1 (fun h ih => C2 h ih) (fun h1 h2 h3 h ih => C3 h1 h2 h3 h ih)
      (fun h1 h2 h3 h4 h ih => C4 h1 h2 h3 h4 h ih) C5 (fun h1 h2 ih1 ih2 => C6 h1 h2 ih1 ih2) C7
      (fun h1 h2 ih1 ih2 => C8 h1 h2 ih1 ih2) H
  · exact exec_init_array.rec (motive_1 := fun m b ofs bf ty i m' _ => sound_init ge m b ofs bf ty i m')
      (motive_2 := fun m b ofs ty _ il m' _ => sound_array ge m b ofs ty il m')
      (motive_3 := fun m b ofs flds il m' _ => sound_struct ge m b ofs flds il m')
      C1 (fun h ih => C2 h ih) (fun h1 h2 h3 h ih => C3 h1 h2 h3 h ih)
      (fun h1 h2 h3 h4 h ih => C4 h1 h2 h3 h4 h ih) C5 (fun h1 h2 ih1 ih2 => C6 h1 h2 ih1 ih2) C7
      (fun h1 h2 ih1 ih2 => C8 h1 h2 ih1 ih2) H
  · exact exec_init_struct.rec (motive_1 := fun m b ofs bf ty i m' _ => sound_init ge m b ofs bf ty i m')
      (motive_2 := fun m b ofs ty _ il m' _ => sound_array ge m b ofs ty il m')
      (motive_3 := fun m b ofs flds il m' _ => sound_struct ge m b ofs flds il m')
      C1 (fun h ih => C2 h ih) (fun h1 h2 h3 h ih => C3 h1 h2 h3 h ih)
      (fun h1 h2 h3 h4 h ih => C4 h1 h2 h3 h4 h ih) C5 (fun h1 h2 ih1 ih2 => C6 h1 h2 ih1 ih2) C7
      (fun h1 h2 ih1 ih2 => C8 h1 h2 ih1 ih2) H

theorem transl_init_rec_sound :
    (∀ m b ofs bf ty i m',
      exec_init ge S m b ofs bf ty i m' →
      ∀ s s',
      match_state ge s m b →
      (match bf with
       | Full => transl_init_rec ge s ty i ofs
       | Bits sz _sg p w => transl_init_bitfield ge s ty sz p w i ofs) = OK s' →
      match_state ge s' m' b)
  ∧ (∀ m b ofs ty sz il m',
      exec_init_array ge S m b ofs ty sz il m' →
      ∀ s s',
      match_state ge s m b →
      transl_init_array ge s ty il ofs = OK s' →
      match_state ge s' m' b)
  ∧ (∀ m b ofs flds il m',
      exec_init_struct ge S m b ofs flds il m' →
      ∀ s s' ms pos,
      match_state ge s m b →
      initialized_fields_of_struct ge ms pos = OK flds →
      transl_init_struct ge s ms il ofs pos = OK s' →
      match_state ge s' m' b) :=
  ⟨fun _ _ _ bf _ _ _ H s s' MS TR => by
      have := (transl_init_rec_sound_aux ge S).1 _ _ _ _ _ _ _ H s s' MS
      cases bf <;> exact this TR,
    fun _ _ _ _ _ _ _ H => (transl_init_rec_sound_aux ge S).2.1 _ _ _ _ _ _ _ H,
    fun _ _ _ _ _ _ H => (transl_init_rec_sound_aux ge S).2.2 _ _ _ _ _ _ H⟩

end SOUNDNESS

-- Lean: the external-call semantics `S` (see section `SOUNDNESS`).
variable (S : ExtSpec)

theorem transl_init_sound :
    ∀ p m b ty i m1 data,
    let sz := sizeof (prog_comp_env p) ty
    Mem.range_perm m b 0 sz Cur Writable →
    reads_as_zeros m b 0 sz →
    exec_init (globalenv p) S m b 0 Full ty i m1 →
    transl_init (prog_comp_env p) ty i = OK data →
    ∃ m2,
       Genv.store_init_data_list (globalenv p).genv_genv m b 0 data = some m2
    ∧ Mem.loadbytes m2 b 0 (init_data_list_size data) = Mem.loadbytes m1 b 0 sz := by
  intro p m b ty i m1 data sz H H0 H1 H2
  unfold transl_init at H2
  dsimp only at H2
  obtain ⟨x, EQ, EQ0⟩ := bind_inversion _ _ _ H2
  have MS0 : match_state (globalenv p) (Initializers.initial_state sz) m b := by
    refine ⟨?_, ?_, trivial, H0⟩ <;> dsimp only [Initializers.initial_state]
    · have := sizeof_pos (prog_comp_env p) ty; exact ⟨Int.le_refl _, this⟩
    · exact Mem.loadbytes_empty _ _ _ _ (Int.le_refl _)
  have MS1 : match_state (globalenv p) x m1 b :=
    (transl_init_rec_sound (globalenv p) S).1 _ _ _ _ _ _ _ H1 _ _ MS0 EQ
  have TS : total_size x = sz := total_size_transl_init_rec _ _ _ _ _ _ EQ
  have := init_data_list_of_state_correct (globalenv p) _ _ _ _ _ _ MS1 EQ0
    (TS ▸ H) (TS ▸ H0)
  rw [TS] at this
  exact this

end CompCert.Initializersproof

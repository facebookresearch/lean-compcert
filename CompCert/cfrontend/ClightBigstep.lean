/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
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
import CompCert.lib.Maps
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.common.Values
import CompCert.common.AST
import CompCert.common.Memory
import CompCert.common.Events
import CompCert.common.Globalenvs
import CompCert.common.Smallstep
import CompCert.cfrontend.Ctypes
import CompCert.cfrontend.Cop
import CompCert.cfrontend.Clight
import CompCert.lean.support.Coinduction

-- Lean port of CompCert 3.17 cfrontend/ClightBigstep.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.ClightBigstep

/-! A big-step semantics for the Clight language. -/

-- Rocq: Require Import Coqlib Maps Integers Floats Values AST Memory Events Globalenvs
-- Rocq: Require Import Smallstep Ctypes Cop Clight.
-- (Lean: AST is not opened, as in Clight: its constructors `Internal`, `External` clash with Ctypes'.)
open CompCert.Coqlib CompCert.Maps CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Events CompCert.Globalenvs CompCert.Smallstep CompCert.Ctypes CompCert.Cop CompCert.Clight

section CLIGHT

/-! As in the case of the small-step semantics, there are two big-step
    semantics for Clight, depending on whether function parameters are treated
    like variables (Clight1) or like temporaries (Clight2).
    We abstract over both parameter semantics using the same `function_entry`
    predicate as in the small-step semantics. -/
variable (function_entry : genv → function → List val → Mem.mem → env → temp_env → Mem.mem → Prop)

/- Lean: the external-call specification (Rocq's axiomatized `external_call`), a Lean-only
section variable declared after Rocq's (CONVENTIONS P9), as in Clight. -/
variable (externalCallSpec : ExtSpec)

section BIGSTEP

variable (ge : genv)

/-! ## Big-step semantics for terminating statements and functions -/

/-- The execution of a statement produces an ``outcome'', indicating
  how the execution terminated: either normally or prematurely
  through the execution of a `break`, `continue` or `return` statement. -/
inductive outcome : Type where
   | Out_break : outcome                 -- terminated by `break`
   | Out_continue : outcome              -- terminated by `continue`
   | Out_normal : outcome                -- terminated normally
   | Out_return : Option (val × type) → outcome -- terminated by `return`
export outcome (Out_break Out_continue Out_normal Out_return)

inductive out_normal_or_continue : outcome → Prop where
  | Out_normal_or_continue_N : out_normal_or_continue Out_normal
  | Out_normal_or_continue_C : out_normal_or_continue Out_continue
export out_normal_or_continue (Out_normal_or_continue_N Out_normal_or_continue_C)

inductive out_break_or_return : outcome → outcome → Prop where
  | Out_break_or_return_B : out_break_or_return Out_break Out_normal
  | Out_break_or_return_R : ∀ ov,
      out_break_or_return (Out_return ov) (Out_return ov)
export out_break_or_return (Out_break_or_return_B Out_break_or_return_R)

def outcome_switch (out : outcome) : outcome :=
  match out with
  | Out_break => Out_normal
  | o => o

def outcome_result_value (out : outcome) (t : type) (v : val) (m : Mem.mem) : Prop :=
  match out, t with
  | Out_normal, Tvoid => v = Vundef
  | Out_return none, Tvoid => v = Vundef
  | Out_return (some (v', t')), ty => ty ≠ Tvoid ∧ sem_cast v' t' t m = some v
  | _, _ => False

mutual

/-- `exec_stmt ge e m1 s t m2 out` describes the execution of
  the statement `s`.  `out` is the outcome for this execution.
  `m1` is the initial memory state, `m2` the final memory state.
  `t` is the trace of input/output events performed during this
  evaluation. -/
inductive exec_stmt : env → temp_env → Mem.mem → statement → trace → temp_env → Mem.mem → outcome → Prop where
  | exec_Sskip :   ∀ e le m,
      exec_stmt e le m Sskip
               E0 le m Out_normal
  | exec_Sassign :   ∀ e le m a1 a2 loc ofs bf v2 v m',
      eval_lvalue ge e le m a1 loc ofs bf →
      eval_expr ge e le m a2 v2 →
      sem_cast v2 (typeof a2) (typeof a1) m = some v →
      assign_loc ge (typeof a1) m loc ofs bf v m' →
      exec_stmt e le m (Sassign a1 a2)
               E0 le m' Out_normal
  | exec_Sset :     ∀ e le m id a v,
      eval_expr ge e le m a v →
      exec_stmt e le m (Sset id a)
               E0 (PTree.set id v le) m Out_normal
  | exec_Scall :   ∀ e le m optid a al tyargs tyres cconv vf vargs f t m' vres,
      classify_fun (typeof a) = fun_case_f tyargs tyres cconv →
      eval_expr ge e le m a vf →
      eval_exprlist ge e le m al tyargs vargs →
      Genv.find_funct ge.genv_genv vf = some f →
      type_of_fundef f = Tfunction tyargs tyres cconv →
      eval_funcall m f vargs t m' vres →
      exec_stmt e le m (Scall optid a al)
                t (set_opttemp optid vres le) m' Out_normal
  | exec_Sbuiltin :   ∀ e le m optid ef al tyargs vargs t m' vres,
      eval_exprlist ge e le m al tyargs vargs →
      external_call externalCallSpec ef ge vargs m t vres m' →
      exec_stmt e le m (Sbuiltin optid ef tyargs al)
                t (set_opttemp optid vres le) m' Out_normal
  | exec_Sseq_1 :   ∀ e le m s1 s2 t1 le1 m1 t2 le2 m2 out,
      exec_stmt e le m s1 t1 le1 m1 Out_normal →
      exec_stmt e le1 m1 s2 t2 le2 m2 out →
      exec_stmt e le m (Ssequence s1 s2)
                (t1 ** t2) le2 m2 out
  | exec_Sseq_2 :   ∀ e le m s1 s2 t1 le1 m1 out,
      exec_stmt e le m s1 t1 le1 m1 out →
      out ≠ Out_normal →
      exec_stmt e le m (Ssequence s1 s2)
                t1 le1 m1 out
  | exec_Sifthenelse : ∀ e le m a s1 s2 v1 b t le' m' out,
      eval_expr ge e le m a v1 →
      bool_val v1 (typeof a) m = some b →
      exec_stmt e le m (if b then s1 else s2) t le' m' out →
      exec_stmt e le m (Sifthenelse a s1 s2)
                t le' m' out
  | exec_Sreturn_none :   ∀ e le m,
      exec_stmt e le m (Sreturn none)
               E0 le m (Out_return none)
  | exec_Sreturn_some : ∀ e le m a v,
      eval_expr ge e le m a v →
      exec_stmt e le m (Sreturn (some a))
                E0 le m (Out_return (some (v, typeof a)))
  | exec_Sbreak :   ∀ e le m,
      exec_stmt e le m Sbreak
               E0 le m Out_break
  | exec_Scontinue :   ∀ e le m,
      exec_stmt e le m Scontinue
               E0 le m Out_continue
  | exec_Sloop_stop1 : ∀ e le m s1 s2 t le' m' out' out,
      exec_stmt e le m s1 t le' m' out' →
      out_break_or_return out' out →
      exec_stmt e le m (Sloop s1 s2)
                t le' m' out
  | exec_Sloop_stop2 : ∀ e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out,
      exec_stmt e le m s1 t1 le1 m1 out1 →
      out_normal_or_continue out1 →
      exec_stmt e le1 m1 s2 t2 le2 m2 out2 →
      out_break_or_return out2 out →
      exec_stmt e le m (Sloop s1 s2)
                (t1 ** t2) le2 m2 out
  | exec_Sloop_loop : ∀ e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out,
      exec_stmt e le m s1 t1 le1 m1 out1 →
      out_normal_or_continue out1 →
      exec_stmt e le1 m1 s2 t2 le2 m2 Out_normal →
      exec_stmt e le2 m2 (Sloop s1 s2) t3 le3 m3 out →
      exec_stmt e le m (Sloop s1 s2)
                (t1 ** t2 ** t3) le3 m3 out
  | exec_Sswitch :   ∀ e le m a t v n sl le1 m1 out,
      eval_expr ge e le m a v →
      sem_switch_arg v (typeof a) = some n →
      exec_stmt e le m (seq_of_labeled_statement (select_switch n sl)) t le1 m1 out →
      exec_stmt e le m (Sswitch a sl)
                t le1 m1 (outcome_switch out)

/-- `eval_funcall m1 fd args t m2 res` describes the invocation of
  function `fd` with arguments `args`.  `res` is the value returned
  by the call.  -/
inductive eval_funcall : Mem.mem → fundef → List val → trace → Mem.mem → val → Prop where
  | eval_funcall_internal : ∀ m f vargs t e le1 le2 m1 m2 out vres m3,
      function_entry ge f vargs m e le1 m1 →
      exec_stmt e le1 m1 f.fn_body t le2 m2 out →
      outcome_result_value out f.fn_return vres m2 →
      Mem.free_list m2 (blocks_of_env ge e) = some m3 →
      eval_funcall m (Internal f) vargs t m3 vres
  | eval_funcall_external : ∀ m ef targs tres cconv vargs t vres m',
      external_call externalCallSpec ef ge vargs m t vres m' →
      eval_funcall m (External ef targs tres cconv) vargs t m' vres

end

-- Rocq: Scheme exec_stmt_ind2 := Minimality for exec_stmt Sort Prop
--   with eval_funcall_ind2 := Minimality for eval_funcall Sort Prop.
-- Rocq: Combined Scheme exec_stmt_funcall_ind from exec_stmt_ind2, eval_funcall_ind2.
-- Lean: the mutual recursors `exec_stmt.rec`/`eval_funcall.rec` that Lean generates (and mutual
-- structural recursion) play their role (EXCEPTIONS.md).

/-! ## Big-step semantics for diverging statements and functions -/

/-! Coinductive semantics for divergence.
  `execinf_stmt ge e m s t` holds if the execution of statement `s`
  diverges, i.e. loops infinitely.  `t` is the possibly infinite
  trace of observable events performed during the execution. -/

-- Lean: Rocq's mutual `CoInductive execinf_stmt ... with evalinf_funcall ...` is the greatest fixed
-- point of one monotone predicate transformer over the sum of their argument tuples (CONVENTIONS
-- §4, ADAPTATIONS §1.7, lean/support/Coinduction.lean), with a constructor-like lemma per Rocq
-- constructor.
private inductive inf_arg : Type where
  | I_stmt : env → temp_env → Mem.mem → statement → traceinf → inf_arg
  | I_funcall : Mem.mem → fundef → List val → traceinf → inf_arg

-- Lean: generating function of `execinf_stmt`/`evalinf_funcall` (one case per Rocq constructor).
private inductive execinf_F (X : inf_arg → Prop) : inf_arg → Prop where
  | execinf_Scall :   ∀ e le m optid a al vf tyargs tyres cconv vargs f t,
      classify_fun (typeof a) = fun_case_f tyargs tyres cconv →
      eval_expr ge e le m a vf →
      eval_exprlist ge e le m al tyargs vargs →
      Genv.find_funct ge.genv_genv vf = some f →
      type_of_fundef f = Tfunction tyargs tyres cconv →
      X (.I_funcall m f vargs t) →
      execinf_F X (.I_stmt e le m (Scall optid a al) t)
  | execinf_Sseq_1 :   ∀ e le m s1 s2 t,
      X (.I_stmt e le m s1 t) →
      execinf_F X (.I_stmt e le m (Ssequence s1 s2) t)
  | execinf_Sseq_2 :   ∀ e le m s1 s2 t1 le1 m1 t2,
      exec_stmt function_entry externalCallSpec ge e le m s1 t1 le1 m1 Out_normal →
      X (.I_stmt e le1 m1 s2 t2) →
      execinf_F X (.I_stmt e le m (Ssequence s1 s2) (t1 *** t2))
  | execinf_Sifthenelse : ∀ e le m a s1 s2 v1 b t,
      eval_expr ge e le m a v1 →
      bool_val v1 (typeof a) m = some b →
      X (.I_stmt e le m (if b then s1 else s2) t) →
      execinf_F X (.I_stmt e le m (Sifthenelse a s1 s2) t)
  | execinf_Sloop_body1 : ∀ e le m s1 s2 t,
      X (.I_stmt e le m s1 t) →
      execinf_F X (.I_stmt e le m (Sloop s1 s2) t)
  | execinf_Sloop_body2 : ∀ e le m s1 s2 t1 le1 m1 out1 t2,
      exec_stmt function_entry externalCallSpec ge e le m s1 t1 le1 m1 out1 →
      out_normal_or_continue out1 →
      X (.I_stmt e le1 m1 s2 t2) →
      execinf_F X (.I_stmt e le m (Sloop s1 s2) (t1 *** t2))
  | execinf_Sloop_loop : ∀ e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3,
      exec_stmt function_entry externalCallSpec ge e le m s1 t1 le1 m1 out1 →
      out_normal_or_continue out1 →
      exec_stmt function_entry externalCallSpec ge e le1 m1 s2 t2 le2 m2 Out_normal →
      X (.I_stmt e le2 m2 (Sloop s1 s2) t3) →
      execinf_F X (.I_stmt e le m (Sloop s1 s2) (t1 *** t2 *** t3))
  | execinf_Sswitch :   ∀ e le m a t v n sl,
      eval_expr ge e le m a v →
      sem_switch_arg v (typeof a) = some n →
      X (.I_stmt e le m (seq_of_labeled_statement (select_switch n sl)) t) →
      execinf_F X (.I_stmt e le m (Sswitch a sl) t)
  | evalinf_funcall_internal : ∀ m f vargs t e m1 le1,
      function_entry ge f vargs m e le1 m1 →
      X (.I_stmt e le1 m1 f.fn_body t) →
      execinf_F X (.I_funcall m (Internal f) vargs t)

private theorem execinf_F_mono : MonotonePred (execinf_F function_entry externalCallSpec ge) := by
  intro P Q hpq x h
  cases h with
  | execinf_Scall e le m optid a al vf tyargs tyres cconv vargs f t h1 h2 h3 h4 h5 h6 =>
      exact .execinf_Scall e le m optid a al vf tyargs tyres cconv vargs f t h1 h2 h3 h4 h5 (hpq _ h6)
  | execinf_Sseq_1 e le m s1 s2 t h1 =>
      exact .execinf_Sseq_1 e le m s1 s2 t (hpq _ h1)
  | execinf_Sseq_2 e le m s1 s2 t1 le1 m1 t2 h1 h2 =>
      exact .execinf_Sseq_2 e le m s1 s2 t1 le1 m1 t2 h1 (hpq _ h2)
  | execinf_Sifthenelse e le m a s1 s2 v1 b t h1 h2 h3 =>
      exact .execinf_Sifthenelse e le m a s1 s2 v1 b t h1 h2 (hpq _ h3)
  | execinf_Sloop_body1 e le m s1 s2 t h1 =>
      exact .execinf_Sloop_body1 e le m s1 s2 t (hpq _ h1)
  | execinf_Sloop_body2 e le m s1 s2 t1 le1 m1 out1 t2 h1 h2 h3 =>
      exact .execinf_Sloop_body2 e le m s1 s2 t1 le1 m1 out1 t2 h1 h2 (hpq _ h3)
  | execinf_Sloop_loop e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 h1 h2 h3 h4 =>
      exact .execinf_Sloop_loop e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 h1 h2 h3 (hpq _ h4)
  | execinf_Sswitch e le m a t v n sl h1 h2 h3 =>
      exact .execinf_Sswitch e le m a t v n sl h1 h2 (hpq _ h3)
  | evalinf_funcall_internal m f vargs t e m1 le1 h1 h2 =>
      exact .evalinf_funcall_internal m f vargs t e m1 le1 h1 (hpq _ h2)

def execinf_stmt (e : env) (le : temp_env) (m : Mem.mem) (s : statement) (t : traceinf) : Prop :=
  GreatestFixedPoint (execinf_F function_entry externalCallSpec ge) (.I_stmt e le m s t)

theorem execinf_Scall :   ∀ e le m optid a al vf tyargs tyres cconv vargs f t,
      classify_fun (typeof a) = fun_case_f tyargs tyres cconv →
      eval_expr ge e le m a vf →
      eval_exprlist ge e le m al tyargs vargs →
      Genv.find_funct ge.genv_genv vf = some f →
      type_of_fundef f = Tfunction tyargs tyres cconv →
      -- Lean: `evalinf_funcall m f vargs t`, defined below.
      GreatestFixedPoint (execinf_F function_entry externalCallSpec ge) (.I_funcall m f vargs t) →
      execinf_stmt function_entry externalCallSpec ge e le m (Scall optid a al) t := by
  intro e le m optid a al vf tyargs tyres cconv vargs f t h1 h2 h3 h4 h5 h6
  exact GreatestFixedPoint.fold (execinf_F_mono function_entry externalCallSpec ge)
    (.execinf_Scall e le m optid a al vf tyargs tyres cconv vargs f t h1 h2 h3 h4 h5 h6)

theorem execinf_Sseq_1 :   ∀ e le m s1 s2 t,
      execinf_stmt function_entry externalCallSpec ge e le m s1 t →
      execinf_stmt function_entry externalCallSpec ge e le m (Ssequence s1 s2) t := by
  intro e le m s1 s2 t h1
  exact GreatestFixedPoint.fold (execinf_F_mono function_entry externalCallSpec ge)
    (.execinf_Sseq_1 e le m s1 s2 t h1)

theorem execinf_Sseq_2 :   ∀ e le m s1 s2 t1 le1 m1 t2,
      exec_stmt function_entry externalCallSpec ge e le m s1 t1 le1 m1 Out_normal →
      execinf_stmt function_entry externalCallSpec ge e le1 m1 s2 t2 →
      execinf_stmt function_entry externalCallSpec ge e le m (Ssequence s1 s2) (t1 *** t2) := by
  intro e le m s1 s2 t1 le1 m1 t2 h1 h2
  exact GreatestFixedPoint.fold (execinf_F_mono function_entry externalCallSpec ge)
    (.execinf_Sseq_2 e le m s1 s2 t1 le1 m1 t2 h1 h2)

theorem execinf_Sifthenelse : ∀ e le m a s1 s2 v1 b t,
      eval_expr ge e le m a v1 →
      bool_val v1 (typeof a) m = some b →
      execinf_stmt function_entry externalCallSpec ge e le m (if b then s1 else s2) t →
      execinf_stmt function_entry externalCallSpec ge e le m (Sifthenelse a s1 s2) t := by
  intro e le m a s1 s2 v1 b t h1 h2 h3
  exact GreatestFixedPoint.fold (execinf_F_mono function_entry externalCallSpec ge)
    (.execinf_Sifthenelse e le m a s1 s2 v1 b t h1 h2 h3)

theorem execinf_Sloop_body1 : ∀ e le m s1 s2 t,
      execinf_stmt function_entry externalCallSpec ge e le m s1 t →
      execinf_stmt function_entry externalCallSpec ge e le m (Sloop s1 s2) t := by
  intro e le m s1 s2 t h1
  exact GreatestFixedPoint.fold (execinf_F_mono function_entry externalCallSpec ge)
    (.execinf_Sloop_body1 e le m s1 s2 t h1)

theorem execinf_Sloop_body2 : ∀ e le m s1 s2 t1 le1 m1 out1 t2,
      exec_stmt function_entry externalCallSpec ge e le m s1 t1 le1 m1 out1 →
      out_normal_or_continue out1 →
      execinf_stmt function_entry externalCallSpec ge e le1 m1 s2 t2 →
      execinf_stmt function_entry externalCallSpec ge e le m (Sloop s1 s2) (t1 *** t2) := by
  intro e le m s1 s2 t1 le1 m1 out1 t2 h1 h2 h3
  exact GreatestFixedPoint.fold (execinf_F_mono function_entry externalCallSpec ge)
    (.execinf_Sloop_body2 e le m s1 s2 t1 le1 m1 out1 t2 h1 h2 h3)

theorem execinf_Sloop_loop : ∀ e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3,
      exec_stmt function_entry externalCallSpec ge e le m s1 t1 le1 m1 out1 →
      out_normal_or_continue out1 →
      exec_stmt function_entry externalCallSpec ge e le1 m1 s2 t2 le2 m2 Out_normal →
      execinf_stmt function_entry externalCallSpec ge e le2 m2 (Sloop s1 s2) t3 →
      execinf_stmt function_entry externalCallSpec ge e le m (Sloop s1 s2) (t1 *** t2 *** t3) := by
  intro e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 h1 h2 h3 h4
  exact GreatestFixedPoint.fold (execinf_F_mono function_entry externalCallSpec ge)
    (.execinf_Sloop_loop e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 h1 h2 h3 h4)

theorem execinf_Sswitch :   ∀ e le m a t v n sl,
      eval_expr ge e le m a v →
      sem_switch_arg v (typeof a) = some n →
      execinf_stmt function_entry externalCallSpec ge e le m
        (seq_of_labeled_statement (select_switch n sl)) t →
      execinf_stmt function_entry externalCallSpec ge e le m (Sswitch a sl) t := by
  intro e le m a t v n sl h1 h2 h3
  exact GreatestFixedPoint.fold (execinf_F_mono function_entry externalCallSpec ge)
    (.execinf_Sswitch e le m a t v n sl h1 h2 h3)

/-- `evalinf_funcall ge m fd args t` holds if the invocation of function
    `fd` on arguments `args` diverges, with observable trace `t`. -/
def evalinf_funcall (m : Mem.mem) (fd : fundef) (args : List val) (t : traceinf) : Prop :=
  GreatestFixedPoint (execinf_F function_entry externalCallSpec ge) (.I_funcall m fd args t)

theorem evalinf_funcall_internal : ∀ m f vargs t e m1 le1,
      function_entry ge f vargs m e le1 m1 →
      execinf_stmt function_entry externalCallSpec ge e le1 m1 f.fn_body t →
      evalinf_funcall function_entry externalCallSpec ge m (Internal f) vargs t := by
  intro m f vargs t e m1 le1 h1 h2
  exact GreatestFixedPoint.fold (execinf_F_mono function_entry externalCallSpec ge)
    (.evalinf_funcall_internal m f vargs t e m1 le1 h1 h2)

end BIGSTEP

/-- Big-step execution of a whole program.  -/
inductive bigstep_program_terminates (p : program) : trace → int → Prop where
  | bigstep_program_terminates_intro : ∀ b f m0 m1 t r,
      -- Rocq: let ge := globalenv p in   (Lean: unfolded)
      Genv.init_mem (program_of_program p) = some m0 →
      Genv.find_symbol (globalenv p).genv_genv p.prog_main = some b →
      Genv.find_funct_ptr (globalenv p).genv_genv b = some f →
      type_of_fundef f = Tfunction [] type_int32s AST.cc_default →
      eval_funcall function_entry externalCallSpec (globalenv p) m0 f [] t m1 (Vint r) →
      bigstep_program_terminates p t r

inductive bigstep_program_diverges (p : program) : traceinf → Prop where
  | bigstep_program_diverges_intro : ∀ b f m0 t,
      -- Rocq: let ge := globalenv p in   (Lean: unfolded)
      Genv.init_mem (program_of_program p) = some m0 →
      Genv.find_symbol (globalenv p).genv_genv p.prog_main = some b →
      Genv.find_funct_ptr (globalenv p).genv_genv b = some f →
      type_of_fundef f = Tfunction [] type_int32s AST.cc_default →
      evalinf_funcall function_entry externalCallSpec (globalenv p) m0 f [] t →
      bigstep_program_diverges p t

def bigstep_semantics (p : program) :=
  Smallstep.bigstep_semantics.Bigstep_semantics
    (bigstep_program_terminates function_entry externalCallSpec p)
    (bigstep_program_diverges function_entry externalCallSpec p)

/-! # Implication from big-step semantics to transition semantics -/

section BIGSTEP_TO_TRANSITIONS

variable (prog : program)
local notation "ge" => globalenv prog

inductive outcome_state_match
       (e : env) (le : temp_env) (m : Mem.mem) (f : function) (k : cont) : outcome → state → Prop where
  | osm_normal :
      outcome_state_match e le m f k Out_normal (State f Sskip k e le m)
  | osm_break :
      outcome_state_match e le m f k Out_break (State f Sbreak k e le m)
  | osm_continue :
      outcome_state_match e le m f k Out_continue (State f Scontinue k e le m)
  | osm_return_none : ∀ k',
      call_cont k' = call_cont k →
      outcome_state_match e le m f k
        (Out_return none) (State f (Sreturn none) k' e le m)
  | osm_return_some : ∀ a v k',
      call_cont k' = call_cont k →
      eval_expr ge e le m a v →
      outcome_state_match e le m f k
        (Out_return (some (v, typeof a))) (State f (Sreturn (some a)) k' e le m)

theorem is_call_cont_call_cont :
  ∀ k, is_call_cont k → call_cont k = k := by
  intro k h
  cases k <;> simp_all [call_cont, is_call_cont]

def step_fe («ge» : genv) := step «ge» (function_entry «ge») externalCallSpec

def semantics_fe (p : program) :=
  let «ge» := globalenv p
  Semantics_gen state genv (step_fe function_entry externalCallSpec) (initial_state p) final_state
    «ge» (Genv.to_senv «ge».genv_genv)

-- Lean: the two halves of `exec_stmt_eval_funcall_steps`, by mutual structural recursion on the
-- derivations (Rocq: `exec_stmt_funcall_ind`).
mutual

private theorem exec_stmt_steps_aux :
   ∀ {e le m s t le' m' out},
   exec_stmt function_entry externalCallSpec ge e le m s t le' m' out →
   ∀ f k, ∃ S,
   star (step_fe function_entry externalCallSpec) ge (State f s k e le m) t S
   ∧ outcome_state_match prog e le' m' f k out S
  /- skip -/
  | _, _, _, _, _, _, _, _, .exec_Sskip e le m, f, k =>
    ⟨_, star_refl _, .osm_normal⟩
  /- assign -/
  | _, _, _, _, _, _, _, _, .exec_Sassign e le m a1 a2 loc ofs bf v2 v m' h1 h2 h3 h4, f, k =>
    ⟨_, star_one (step := step_fe function_entry externalCallSpec)
        _ _ _ _ (step.step_assign f a1 a2 k e le m loc ofs bf v2 v m' h1 h2 h3 h4),
      .osm_normal⟩
  /- set -/
  | _, _, _, _, _, _, _, _, .exec_Sset e le m id a v h1, f, k =>
    ⟨_, star_one (step := step_fe function_entry externalCallSpec)
        _ _ _ _ (step.step_set f id a k e le m v h1), .osm_normal⟩
  /- call -/
  | _, _, _, _, _, _, _, _,
    .exec_Scall e le m optid a al tyargs tyres cconv vf vargs fd t m' vres h1 h2 h3 h4 h5 h6, f, k =>
    ⟨_, star_left (step := step_fe function_entry externalCallSpec) _ _ _ _ _ _ _
      (step.step_call f optid a al k e le m tyargs tyres cconv vf vargs fd h1 h2 h3 h4 h5)
      (star_right (step := step_fe function_entry externalCallSpec)
          _ _ _ _ _ _ _ (eval_funcall_steps_aux h6 _ trivial)
        (step.step_returnstate vres optid f e le k m') (by first | rfl | simp [E0]))
      (by first | rfl | simp [E0]), .osm_normal⟩
  /- builtin -/
  | _, _, _, _, _, _, _, _, .exec_Sbuiltin e le m optid ef al tyargs vargs t m' vres h1 h2, f, k =>
    ⟨_, star_one (step := step_fe function_entry externalCallSpec)
        _ _ _ _ (step.step_builtin f optid ef tyargs al k e le m vargs t vres m' h1 h2),
      .osm_normal⟩
  /- sequence 2 -/
  | _, _, _, _, _, _, _, _, .exec_Sseq_1 e le m s1 s2 t1 le1 m1 t2 le2 m2 out h1 h2, f, k => by
    obtain ⟨S1, A1, B1⟩ := exec_stmt_steps_aux h1 f (Kseq s2 k)
    obtain ⟨S2, A2, B2⟩ := exec_stmt_steps_aux h2 f k
    cases B1
    refine ⟨S2, ?_, B2⟩
    refine star_left (step := step_fe function_entry externalCallSpec)
        _ _ _ _ _ _ _ (step.step_seq f s1 s2 k e le m) ?_ (by first | rfl | simp [E0])
    exact star_trans _ _ _ _ A1 _ _ _
      (star_left (step := step_fe function_entry externalCallSpec)
          _ _ _ _ _ _ _ (step.step_skip_seq f s2 k e le1 m1) A2 (by first | rfl | simp [E0])) rfl
  /- sequence 1 -/
  | _, _, _, _, _, _, _, _, .exec_Sseq_2 e le m s1 s2 t1 le1 m1 out h1 h2, f, k => by
    obtain ⟨S1, A1, B1⟩ := exec_stmt_steps_aux h1 f (Kseq s2 k)
    have A1' := star_left (step := step_fe function_entry externalCallSpec)
        _ _ _ _ _ _ t1 (step.step_seq f s1 s2 k e le m) A1 (by first | rfl | simp [E0])
    cases B1 with
    | osm_normal => exact absurd rfl h2
    | osm_break =>
      exact ⟨_, star_right (step := step_fe function_entry externalCallSpec)
          _ _ _ _ _ _ _ A1' (step.step_break_seq f s2 k e le1 m1)
        (by first | rfl | simp [E0]), .osm_break⟩
    | osm_continue =>
      exact ⟨_, star_right (step := step_fe function_entry externalCallSpec)
          _ _ _ _ _ _ _ A1' (step.step_continue_seq f s2 k e le1 m1)
        (by first | rfl | simp [E0]), .osm_continue⟩
    | osm_return_none k' hk' =>
      exact ⟨_, A1', .osm_return_none k' (by simpa [call_cont] using hk')⟩
    | osm_return_some a v k' hk' hv =>
      exact ⟨_, A1', .osm_return_some a v k' (by simpa [call_cont] using hk') hv⟩
  /- ifthenelse -/
  | _, _, _, _, _, _, _, _, .exec_Sifthenelse e le m a s1 s2 v1 b t le' m' out h1 h2 h3, f, k => by
    obtain ⟨S1, A1, B1⟩ := exec_stmt_steps_aux h3 f k
    exact ⟨S1, star_left (step := step_fe function_entry externalCallSpec) _ _ _ _ _ _ _
      (step.step_ifthenelse f a s1 s2 k e le m v1 b h1 h2) A1 (by first | rfl | simp [E0]), B1⟩
  /- return none -/
  | _, _, _, _, _, _, _, _, .exec_Sreturn_none e le m, f, k =>
    ⟨_, star_refl _, .osm_return_none k rfl⟩
  /- return some -/
  | _, _, _, _, _, _, _, _, .exec_Sreturn_some e le m a v h1, f, k =>
    ⟨_, star_refl _, .osm_return_some a v k rfl h1⟩
  /- break -/
  | _, _, _, _, _, _, _, _, .exec_Sbreak e le m, f, k =>
    ⟨_, star_refl _, .osm_break⟩
  /- continue -/
  | _, _, _, _, _, _, _, _, .exec_Scontinue e le m, f, k =>
    ⟨_, star_refl _, .osm_continue⟩
  /- loop stop 1 -/
  | _, _, _, _, _, _, _, _, .exec_Sloop_stop1 e le m s1 s2 t le' m' out' out h1 h2, f, k => by
    obtain ⟨S1, A1, B1⟩ := exec_stmt_steps_aux h1 f (Kloop1 s1 s2 k)
    have A1' := star_left (step := step_fe function_entry externalCallSpec)
        _ _ _ _ _ _ t (step.step_loop f s1 s2 k e le m) A1 (by first | rfl | simp [E0])
    cases h2 with
    | Out_break_or_return_B =>
      cases B1
      exact ⟨_, star_right (step := step_fe function_entry externalCallSpec)
          _ _ _ _ _ _ _ A1' (step.step_break_loop1 f s1 s2 k e le' m')
        (by first | rfl | simp [E0]), .osm_normal⟩
    | Out_break_or_return_R ov =>
      cases B1 with
      | osm_return_none k' hk' =>
        exact ⟨_, A1', .osm_return_none k' (by simpa [call_cont] using hk')⟩
      | osm_return_some a v k' hk' hv =>
        exact ⟨_, A1', .osm_return_some a v k' (by simpa [call_cont] using hk') hv⟩
  /- loop stop 2 -/
  | _, _, _, _, _, _, _, _,
    .exec_Sloop_stop2 e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out h1 h2 h3 h4, f, k => by
    obtain ⟨S1, A1, B1⟩ := exec_stmt_steps_aux h1 f (Kloop1 s1 s2 k)
    obtain ⟨S2, A2, B2⟩ := exec_stmt_steps_aux h3 f (Kloop2 s1 s2 k)
    have hs2 : step_fe function_entry externalCallSpec ge S1 E0 (State f s2 (Kloop2 s1 s2 k) e le1 m1) := by
      cases h2 <;> cases B1 <;>
        exact step.step_skip_or_continue_loop1 f s1 s2 k e le1 m1 _ (by simp)
    have A12 : star (step_fe function_entry externalCallSpec) ge (State f (Sloop s1 s2) k e le m)
        (t1 ** t2) S2 :=
      star_left (step := step_fe function_entry externalCallSpec)
          _ _ _ _ _ _ _ (step.step_loop f s1 s2 k e le m)
        (star_trans _ _ _ _ A1 _ _ _
          (star_left (step := step_fe function_entry externalCallSpec)
              _ _ _ _ _ _ _ hs2 A2 (by first | rfl | simp [E0])) rfl) (by first | rfl | simp [E0])
    cases h4 with
    | Out_break_or_return_B =>
      cases B2
      exact ⟨_, star_right (step := step_fe function_entry externalCallSpec)
          _ _ _ _ _ _ _ A12 (step.step_break_loop2 f s1 s2 k e le2 m2)
        (by first | rfl | simp [E0]), .osm_normal⟩
    | Out_break_or_return_R ov =>
      cases B2 with
      | osm_return_none k' hk' =>
        exact ⟨_, A12, .osm_return_none k' (by simpa [call_cont] using hk')⟩
      | osm_return_some a v k' hk' hv =>
        exact ⟨_, A12, .osm_return_some a v k' (by simpa [call_cont] using hk') hv⟩
  /- loop loop -/
  | _, _, _, _, _, _, _, _,
    .exec_Sloop_loop e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out h1 h2 h3 h4, f, k => by
    obtain ⟨S1, A1, B1⟩ := exec_stmt_steps_aux h1 f (Kloop1 s1 s2 k)
    obtain ⟨S2, A2, B2⟩ := exec_stmt_steps_aux h3 f (Kloop2 s1 s2 k)
    obtain ⟨S3, A3, B3⟩ := exec_stmt_steps_aux h4 f k
    have hs2 : step_fe function_entry externalCallSpec ge S1 E0 (State f s2 (Kloop2 s1 s2 k) e le1 m1) := by
      cases h2 <;> cases B1 <;>
        exact step.step_skip_or_continue_loop1 f s1 s2 k e le1 m1 _ (by simp)
    cases B2
    refine ⟨S3, ?_, B3⟩
    refine star_left (step := step_fe function_entry externalCallSpec)
        _ _ _ _ _ _ _ (step.step_loop f s1 s2 k e le m) ?_ (by first | rfl | simp [E0])
    refine star_trans _ _ _ _ A1 _ _ _ ?_ rfl
    refine star_left (step := step_fe function_entry externalCallSpec)
        _ _ _ _ _ _ _ hs2 ?_ (by first | rfl | simp [E0])
    refine star_trans _ _ _ _ A2 _ _ _ ?_ rfl
    exact star_left (step := step_fe function_entry externalCallSpec)
        _ _ _ _ _ _ _ (step.step_skip_loop2 f s1 s2 k e le2 m2) A3 (by first | rfl | simp [E0])
  /- switch -/
  | _, _, _, _, _, _, _, _, .exec_Sswitch e le m a t v n sl le1 m1 out h1 h2 h3, f, k => by
    obtain ⟨S1, A1, B1⟩ := exec_stmt_steps_aux h3 f (Kswitch k)
    have A1' := star_left (step := step_fe function_entry externalCallSpec)
        _ _ _ _ _ _ t (step.step_switch f a sl k e le m v n h1 h2) A1 (by first | rfl | simp [E0])
    cases B1 with
    | osm_normal =>
      exact ⟨_, star_right (step := step_fe function_entry externalCallSpec) _ _ _ _ _ _ _ A1'
        (step.step_skip_break_switch f Sskip k e le1 m1 (.inl rfl)) (by first | rfl | simp [E0]), .osm_normal⟩
    | osm_break =>
      exact ⟨_, star_right (step := step_fe function_entry externalCallSpec) _ _ _ _ _ _ _ A1'
        (step.step_skip_break_switch f Sbreak k e le1 m1 (.inr rfl)) (by first | rfl | simp [E0]), .osm_normal⟩
    | osm_continue =>
      exact ⟨_, star_right (step := step_fe function_entry externalCallSpec) _ _ _ _ _ _ _ A1'
        (step.step_continue_switch f k e le1 m1) (by first | rfl | simp [E0]), .osm_continue⟩
    | osm_return_none k' hk' =>
      exact ⟨_, A1', .osm_return_none k' (by simpa [call_cont] using hk')⟩
    | osm_return_some a v k' hk' hv =>
      exact ⟨_, A1', .osm_return_some a v k' (by simpa [call_cont] using hk') hv⟩

private theorem eval_funcall_steps_aux :
   ∀ {m fd args t m' res},
   eval_funcall function_entry externalCallSpec ge m fd args t m' res →
   ∀ k,
   is_call_cont k →
   star (step_fe function_entry externalCallSpec) ge (Callstate fd args k m) t (Returnstate res k m')
  /- call internal -/
  | _, _, _, _, _, _, .eval_funcall_internal m f vargs t e le1 le2 m1 m2 out vres m3 h1 h2 h3 h4,
    k, hk => by
    obtain ⟨S1, A1, B1⟩ := exec_stmt_steps_aux h2 f k
    have hck : call_cont k = k := is_call_cont_call_cont k hk
    refine star_left (step := step_fe function_entry externalCallSpec)
        _ _ _ _ t _ _ (step.step_internal_function f _ k _ e le1 m1 h1) ?_ rfl
    refine star_right (step := step_fe function_entry externalCallSpec)
        _ _ _ _ E0 _ _ A1 ?_ (E0_right t).symm
    cases B1 with
    | osm_normal =>
      have hv : vres = Vundef := by
        simp only [outcome_result_value] at h3; split at h3 <;> simp_all
      subst hv
      exact step.step_skip_call f k e le2 m2 m3 hk h4
    | osm_break => simp [outcome_result_value] at h3
    | osm_continue => simp [outcome_result_value] at h3
    | osm_return_none k' hk' =>
      have hv : vres = Vundef := by
        simp only [outcome_result_value] at h3; split at h3 <;> simp_all
      subst hv
      rw [← hck, ← hk']
      exact step.step_return_0 f k' e le2 m2 m3 h4
    | osm_return_some a v k' hk' hv =>
      simp only [outcome_result_value] at h3
      rw [← hck, ← hk']
      exact step.step_return_1 f a k' e le2 m2 v vres m3 hv h3.2 h4
  /- call external -/
  | _, _, _, _, _, _, .eval_funcall_external m ef targs tres cconv vargs t vres m' h1, k, _ =>
    star_one (step := step_fe function_entry externalCallSpec)
        _ _ _ _ (step.step_external_function ef targs tres cconv vargs k m vres t m' h1)

end

theorem exec_stmt_eval_funcall_steps :
  (∀ e le m s t le' m' out,
   exec_stmt function_entry externalCallSpec ge e le m s t le' m' out →
   ∀ f k, ∃ S,
   star (step_fe function_entry externalCallSpec) ge (State f s k e le m) t S
   ∧ outcome_state_match prog e le' m' f k out S)
∧
  (∀ m fd args t m' res,
   eval_funcall function_entry externalCallSpec ge m fd args t m' res →
   ∀ k,
   is_call_cont k →
   star (step_fe function_entry externalCallSpec) ge (Callstate fd args k m) t (Returnstate res k m')) :=
  ⟨fun _ _ _ _ _ _ _ _ h => exec_stmt_steps_aux function_entry externalCallSpec prog h,
   fun _ _ _ _ _ _ h => eval_funcall_steps_aux function_entry externalCallSpec prog h⟩

theorem exec_stmt_steps :
   ∀ e le m s t le' m' out,
   exec_stmt function_entry externalCallSpec ge e le m s t le' m' out →
   ∀ f k, ∃ S,
   star (step_fe function_entry externalCallSpec) ge (State f s k e le m) t S
   ∧ outcome_state_match prog e le' m' f k out S :=
  (exec_stmt_eval_funcall_steps function_entry externalCallSpec prog).1

theorem eval_funcall_steps :
   ∀ m fd args t m' res,
   eval_funcall function_entry externalCallSpec ge m fd args t m' res →
   ∀ k,
   is_call_cont k →
   star (step_fe function_entry externalCallSpec) ge (Callstate fd args k m) t (Returnstate res k m') :=
  (exec_stmt_eval_funcall_steps function_entry externalCallSpec prog).2

def order (x y : Unit) : Prop := False

-- Lean: the coinduction principle of `forever_N` through its `forever_N_plus` case (Rocq:
-- `cofix`); Smallstep states only its constructors, the post-fixed point is given by unfolding the
-- definition.
private theorem forever_N_plus_coind (R : state → traceinf → Prop)
    (hR : ∀ s1 T1, R s1 T1 → ∃ t s2 T2,
      plus (step_fe function_entry externalCallSpec) ge s1 t s2 ∧ R s2 T2 ∧ T1 = t *** T2) :
    ∀ s T, R s T → forever_N (step_fe function_entry externalCallSpec) order ge () s T := by
  intro s T h
  refine ⟨fun p => R p.2.1 p.2.2, h, ?_⟩
  rintro ⟨_, s1, T1⟩ hr
  obtain ⟨t, s2, T2, h1, h2, h3⟩ := hR s1 T1 hr
  exact .inr ⟨t, s2, (), T2, h1, h2, h3⟩

-- Lean: inversion of the generating function (Rocq: `inv` on the coinductive hypotheses).
private theorem execinf_unfold {x : inf_arg}
    (h : GreatestFixedPoint (execinf_F function_entry externalCallSpec ge) x) :
    execinf_F function_entry externalCallSpec ge
      (GreatestFixedPoint (execinf_F function_entry externalCallSpec ge)) x :=
  GreatestFixedPoint.unfold (execinf_F_mono function_entry externalCallSpec ge) h

theorem evalinf_funcall_forever :
  ∀ m fd args T k,
  evalinf_funcall function_entry externalCallSpec ge m fd args T →
  forever_N (step_fe function_entry externalCallSpec) order ge () (Callstate fd args k m) T := by
  intro m fd args T k h
  -- the states reached by the coinduction (Rocq: `CIH_FUN`, `CIH_STMT`)
  let R : state → traceinf → Prop := fun s T =>
    (∃ m fd args k, s = Callstate fd args k m ∧
      evalinf_funcall function_entry externalCallSpec ge m fd args T) ∨
    (∃ e le m st f k, s = State f st k e le m ∧
      execinf_stmt function_entry externalCallSpec ge e le m st T)
  refine forever_N_plus_coind function_entry externalCallSpec prog R ?_ _ _
    (.inl ⟨m, fd, args, k, rfl, h⟩)
  intro s1 T1 hr
  rcases hr with ⟨m, fd, args, k, rfl, h⟩ | ⟨e, le, m, st, f, k, rfl, h⟩
  · have h' := execinf_unfold function_entry externalCallSpec prog h
    generalize hx : inf_arg.I_funcall m fd args T1 = x at h'
    cases h' with
    /- call internal -/
    | evalinf_funcall_internal m f vargs t e m1 le1 h1 h2 =>
      cases hx
      exact ⟨E0, _, T1, plus_one (step := step_fe function_entry externalCallSpec)
          _ _ _ _ (step.step_internal_function f _ k _ e le1 m1 h1),
        .inr ⟨_, _, _, _, _, _, rfl, h2⟩, by simp [E0]⟩
    | _ => cases hx
  · have h' := execinf_unfold function_entry externalCallSpec prog h
    generalize hx : inf_arg.I_stmt e le m st T1 = x at h'
    cases h' with
    /- call -/
    | execinf_Scall e le m optid a al vf tyargs tyres cconv vargs fd t h1 h2 h3 h4 h5 h6 =>
      cases hx
      exact ⟨E0, _, T1, plus_one (step := step_fe function_entry externalCallSpec) _ _ _ _
        (step.step_call f optid a al k e le m tyargs tyres cconv vf vargs fd h1 h2 h3 h4 h5),
        .inl ⟨_, _, _, _, rfl, h6⟩, by simp [E0]⟩
    /- seq 1 -/
    | execinf_Sseq_1 e le m s1 s2 t h1 =>
      cases hx
      exact ⟨E0, _, T1, plus_one (step := step_fe function_entry externalCallSpec)
          _ _ _ _ (step.step_seq f s1 s2 k e le m),
        .inr ⟨_, _, _, _, _, _, rfl, h1⟩, by simp [E0]⟩
    /- seq 2 -/
    | execinf_Sseq_2 e le m s1 s2 t1 le1 m1 t2 h1 h2 =>
      cases hx
      obtain ⟨S1, A1, B1⟩ :=
        exec_stmt_steps function_entry externalCallSpec prog _ _ _ _ _ _ _ _ h1 f (Kseq s2 k)
      cases B1
      refine ⟨t1, State f s2 k e le1 m1, t2, ?_, .inr ⟨_, _, _, _, _, _, rfl, h2⟩, rfl⟩
      refine plus_left (step := step_fe function_entry externalCallSpec)
          (step.step_seq f s1 s2 k e le m) ?_ (by first | rfl | simp [E0])
      exact star_right (step := step_fe function_entry externalCallSpec)
          _ _ _ _ _ _ _ A1 (step.step_skip_seq f s2 k e le1 m1) (by first | rfl | simp [E0])
    /- ifthenelse -/
    | execinf_Sifthenelse e le m a s1 s2 v1 b t h1 h2 h3 =>
      cases hx
      exact ⟨E0, _, T1, plus_one (step := step_fe function_entry externalCallSpec)
          _ _ _ _ (step.step_ifthenelse f a s1 s2 k e le m v1 b h1 h2),
        .inr ⟨_, _, _, _, _, _, rfl, h3⟩, by simp [E0]⟩
    /- loop body 1 -/
    | execinf_Sloop_body1 e le m s1 s2 t h1 =>
      cases hx
      exact ⟨E0, _, T1, plus_one (step := step_fe function_entry externalCallSpec)
          _ _ _ _ (step.step_loop f s1 s2 k e le m),
        .inr ⟨_, _, _, _, _, _, rfl, h1⟩, by simp [E0]⟩
    /- loop body 2 -/
    | execinf_Sloop_body2 e le m s1 s2 t1 le1 m1 out1 t2 h1 h2 h3 =>
      cases hx
      obtain ⟨S1, A1, B1⟩ :=
        exec_stmt_steps function_entry externalCallSpec prog _ _ _ _ _ _ _ _ h1 f (Kloop1 s1 s2 k)
      have hs2 : step_fe function_entry externalCallSpec ge S1 E0
          (State f s2 (Kloop2 s1 s2 k) e le1 m1) := by
        cases h2 <;> cases B1 <;>
          exact step.step_skip_or_continue_loop1 f s1 s2 k e le1 m1 _ (by simp)
      refine ⟨t1, State f s2 (Kloop2 s1 s2 k) e le1 m1, t2, ?_,
        .inr ⟨_, _, _, _, _, _, rfl, h3⟩, rfl⟩
      refine plus_left (step := step_fe function_entry externalCallSpec)
          (step.step_loop f s1 s2 k e le m) ?_ (by first | rfl | simp [E0])
      exact star_right (step := step_fe function_entry externalCallSpec)
          _ _ _ _ _ _ _ A1 hs2 (by first | rfl | simp [E0])
    /- loop loop -/
    | execinf_Sloop_loop e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 h1 h2 h3 h4 =>
      cases hx
      obtain ⟨S1, A1, B1⟩ :=
        exec_stmt_steps function_entry externalCallSpec prog _ _ _ _ _ _ _ _ h1 f (Kloop1 s1 s2 k)
      obtain ⟨S2, A2, B2⟩ :=
        exec_stmt_steps function_entry externalCallSpec prog _ _ _ _ _ _ _ _ h3 f (Kloop2 s1 s2 k)
      have hs2 : step_fe function_entry externalCallSpec ge S1 E0
          (State f s2 (Kloop2 s1 s2 k) e le1 m1) := by
        cases h2 <;> cases B1 <;>
          exact step.step_skip_or_continue_loop1 f s1 s2 k e le1 m1 _ (by simp)
      cases B2
      refine ⟨t1 ** t2, State f (Sloop s1 s2) k e le2 m2, t3, ?_,
        .inr ⟨_, _, _, _, _, _, rfl, h4⟩, (Eappinf_assoc _ _ _).symm⟩
      refine plus_left (step := step_fe function_entry externalCallSpec)
          (step.step_loop f s1 s2 k e le m) ?_ (by first | rfl | simp [E0])
      refine star_trans _ _ _ _ A1 _ _ _ ?_ rfl
      refine star_left (step := step_fe function_entry externalCallSpec)
          _ _ _ _ _ _ _ hs2 ?_ (by first | rfl | simp [E0])
      exact star_right (step := step_fe function_entry externalCallSpec)
          _ _ _ _ _ _ _ A2 (step.step_skip_loop2 f s1 s2 k e le2 m2) (by first | rfl | simp [E0])
    /- switch -/
    | execinf_Sswitch e le m a t v n sl h1 h2 h3 =>
      cases hx
      exact ⟨E0, _, T1, plus_one (step := step_fe function_entry externalCallSpec)
          _ _ _ _ (step.step_switch f a sl k e le m v n h1 h2),
        .inr ⟨_, _, _, _, _, _, rfl, h3⟩, by simp [E0]⟩
    | evalinf_funcall_internal => cases hx

theorem bigstep_semantics_sound :
  bigstep_sound (bigstep_semantics function_entry externalCallSpec prog)
    (semantics_fe function_entry externalCallSpec prog) := by
  constructor
  /- termination -/
  · intro t r h
    cases h with
    | bigstep_program_terminates_intro b f m0 m1 t r h1 h2 h3 h4 h5 =>
      exact ⟨_, _, .initial_state_intro b f m0 h1 h2 h3 h4,
        eval_funcall_steps function_entry externalCallSpec prog _ _ _ _ _ _ h5 Kstop trivial,
        .final_state_intro r m1⟩
  /- divergence -/
  · intro T h
    cases h with
    | bigstep_program_diverges_intro b f m0 t h1 h2 h3 h4 h5 =>
      exact ⟨_, .initial_state_intro b f m0 h1 h2 h3 h4,
        forever_N_forever (order := order) ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩ _ _ _ _
          (evalinf_funcall_forever function_entry externalCallSpec prog _ _ _ _ Kstop h5)⟩

end BIGSTEP_TO_TRANSITIONS

end CLIGHT

/-! ## Specialized definitions for Clight1 and Clight2 -/

/-! Clight1: function parameters are variables. -/

namespace Clight1

def exec_stmt := ClightBigstep.exec_stmt function_entry1
def eval_funcall := ClightBigstep.eval_funcall function_entry1
def bigstep_program_terminates := ClightBigstep.bigstep_program_terminates function_entry1
def execinf_stmt := ClightBigstep.execinf_stmt function_entry1
def evalinf_funcall := ClightBigstep.evalinf_funcall function_entry1
def bigstep_program_diverges := ClightBigstep.bigstep_program_diverges function_entry1
def bigstep_semantics := ClightBigstep.bigstep_semantics function_entry1
-- Lean: the external-call specification is an explicit argument (ADAPTATIONS §6).
theorem bigstep_semantics_sound (externalCallSpec : ExtSpec) : ∀ prog,
  bigstep_sound (bigstep_semantics externalCallSpec prog) (Clight.semantics1 externalCallSpec prog) :=
  ClightBigstep.bigstep_semantics_sound function_entry1 externalCallSpec

end Clight1

/-! Clight2: function parameters are temporaries. -/

namespace Clight2

def exec_stmt := ClightBigstep.exec_stmt function_entry2
def eval_funcall := ClightBigstep.eval_funcall function_entry2
def bigstep_program_terminates := ClightBigstep.bigstep_program_terminates function_entry2
def execinf_stmt := ClightBigstep.execinf_stmt function_entry2
def evalinf_funcall := ClightBigstep.evalinf_funcall function_entry2
def bigstep_program_diverges := ClightBigstep.bigstep_program_diverges function_entry2
def bigstep_semantics := ClightBigstep.bigstep_semantics function_entry2
-- Lean: the external-call specification is an explicit argument (ADAPTATIONS §6).
theorem bigstep_semantics_sound (externalCallSpec : ExtSpec) : ∀ prog,
  bigstep_sound (bigstep_semantics externalCallSpec prog) (Clight.semantics2 externalCallSpec prog) :=
  ClightBigstep.bigstep_semantics_sound function_entry2 externalCallSpec

end Clight2

end CompCert.ClightBigstep

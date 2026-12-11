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

import CompCert.backend.Inliningspec
import CompCert.lean.support.ExtSpecProps

-- Lean port of CompCert 3.17 backend/Inliningproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Inliningproof

/-! RTL function inlining: semantic preservation -/

-- Rocq: Require Import Coqlib Wfsimpl Maps Errors Integers.
-- Rocq: Require Import AST Linking Values Memory Globalenvs Events Smallstep.
-- Rocq: Require Import Op Registers RTL.
-- Rocq: Require Import Inlining Inliningspec.
open CompCert.Coqlib CompCert.Wfsimpl CompCert.Maps CompCert.Errors CompCert.Integers CompCert.AST
  CompCert.Linking CompCert.Values CompCert.Globalenvs CompCert.Events CompCert.Smallstep CompCert.Op
  CompCert.Registers CompCert.RTL CompCert.Inlining CompCert.Inliningspec

-- Lean: Rocq's oracle `inlining_analysis` is an explicit argument of `funenv_program` and
-- `transf_program` (EXCEPTIONS row), hence of `match_prog`.
def match_prog (inlining_analysis : program → inlining_info) (prog tprog : program) :=
  match_program (fun cunit f tf => transf_fundef (funenv_program inlining_analysis cunit) f = Errors.OK tf)
    Eq prog tprog

theorem transf_program_match (inlining_analysis : program → inlining_info) :
    ∀ prog tprog, transf_program inlining_analysis prog = Errors.OK tprog →
    match_prog inlining_analysis prog tprog := by
  intro prog tprog h
  exact Linking.match_transform_partial_program_contextual _ _ _ _ h (fun _ _ h => h)

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfPartialContextualLink` (no
-- declaration in Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the
-- instance is declared.
private instance TransfInliningLink (inlining_analysis : program → inlining_info) :
    Linking.TransfLink (match_prog inlining_analysis) :=
  Linking.TransfPartialContextualLink transf_function (funenv_program inlining_analysis)

end CompCert.Inliningproof


namespace CompCert.Inliningproof

open CompCert.Coqlib CompCert.Maps CompCert.Registers CompCert.RTL
open CompCert.Inlining CompCert.Inliningspec
open CompCert.Values (meminj inject_incr block)
open CompCert.Globalenvs CompCert.Events
open CompCert.Linking (linkorder)

section INLINING

variable {inlining_analysis : program → inlining_info}
variable {prog tprog : program}
variable (TRANSF : match_prog inlining_analysis prog tprog)
local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

-- Lean: the port's semantics take the external-call specification `S` (and its properties).
variable (S : ExtSpec) (hS : S.Properties)

-- Lean: `omega` over registers, nodes and `positive` (all `Nat`).
local macro "plia" : tactic =>
  `(tactic| ((try simp only [CompCert.Coqlib.positive, CompCert.Registers.reg, CompCert.RTL.node,
    CompCert.Coqlib.Plt, CompCert.Coqlib.Ple] at *) <;> omega))

include TRANSF in
theorem symbols_preserved :
    ∀ (s : AST.ident), Genv.find_symbol tge s = Genv.find_symbol ge s :=
  Genv.find_symbol_match TRANSF

include TRANSF in
theorem senv_preserved :
    Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Genv.senv_match TRANSF

include TRANSF in
theorem functions_translated :
    ∀ (v : Values.val) (f : fundef),
    Genv.find_funct ge v = some f →
    ∃ cu f', Genv.find_funct tge v = some f' ∧
      transf_fundef (funenv_program inlining_analysis cu) f = Errors.OK f' ∧ linkorder cu prog :=
  Genv.find_funct_match TRANSF

include TRANSF in
theorem function_ptr_translated :
    ∀ (b : block) (f : fundef),
    Genv.find_funct_ptr ge b = some f →
    ∃ cu f', Genv.find_funct_ptr tge b = some f' ∧
      transf_fundef (funenv_program inlining_analysis cu) f = Errors.OK f' ∧ linkorder cu prog :=
  Genv.find_funct_ptr_match TRANSF

theorem sig_function_translated :
    ∀ cu f f', transf_fundef (funenv_program inlining_analysis cu) f = Errors.OK f' →
    funsig f' = funsig f := by
  intro cu f f' H
  cases f with
  | Internal fn =>
      simp only [transf_fundef, AST.transf_partial_fundef] at H
      cases ht : transf_function (funenv_program inlining_analysis cu) fn with
      | Error msg => simp [ht, Errors.bind] at H
      | OK tf =>
          simp only [ht, Errors.bind] at H
          cases H
          cases transf_function_spec inlining_analysis cu fn tf ht with
          | tr_function_intro _ _ _ _ _ hsig _ _ _ => simp [funsig, hsig]
  | External ef =>
      simp only [transf_fundef, AST.transf_partial_fundef] at H
      cases H
      rfl

/-! ## Properties of contexts and relocations -/

-- Lean: `sreg ctx 0 = 0` (the port's `shiftPos` maps `0` to `0`): positivity premise (P3).
theorem sreg_below_diff :
    ∀ ctx r r', 0 < r → r' < ctx.dreg → sreg ctx r ≠ r' := by
  intro ctx r r' hr h heq
  have := shiftpos_above r ctx.dreg hr
  simp only [sreg] at heq
  plia

-- Lean: positivity premises (P3).
theorem context_below_diff :
    ∀ ctx1 ctx2 r1 r2, 0 < r1 → 0 < r2 →
    context_below ctx1 ctx2 → r1 ≤ ctx1.mreg → sreg ctx1 r1 ≠ sreg ctx2 r2 := by
  intro ctx1 ctx2 r1 r2 h1 h2 H h heq
  unfold context_below at H
  have e1 := shiftpos_eq r1 ctx1.dreg h1
  have e2 := shiftpos_eq r2 ctx2.dreg h2
  simp only [sreg] at heq
  rw [heq] at e1
  plia

-- Lean: positivity premise (P3).
theorem context_below_lt :
    ∀ ctx1 ctx2 r, 0 < r → context_below ctx1 ctx2 → r ≤ ctx1.mreg → sreg ctx1 r < ctx2.dreg := by
  intro ctx1 ctx2 r hr H h
  unfold context_below at H
  have e := shiftpos_eq r ctx1.dreg hr
  simp only [sreg]
  plia

/-
Remark context_below_le:
  forall ctx1 ctx2 r, context_below ctx1 ctx2 -> Ple r ctx1.(mreg) -> Ple (sreg ctx1 r) ctx2.(dreg).
Proof.
  intros. red in H. unfold Ple; zify. unfold sreg; rewrite shiftpos_eq.
  extlia.
Qed.
-/

/-! ## Agreement between register sets before and after inlining. -/

def agree_regs (F : meminj) (ctx : Inlining.context) (rs rs' : regset) :=
  (∀ r, Ple r ctx.mreg → Values.Val.inject F rs#r rs'#(sreg ctx r))
  ∧ (∀ r, Plt ctx.mreg r → rs#r = .Vundef)

def val_reg_charact (F : meminj) (ctx : Inlining.context) (rs' : regset) (v : Values.val) (r : reg) :=
  (Plt ctx.mreg r ∧ v = .Vundef) ∨ (Ple r ctx.mreg ∧ Values.Val.inject F v rs'#(sreg ctx r))

-- Lean: Rocq's `{Plt p q} + {Ple q p}` is a `PSum`.
def Plt_Ple_dec (p q : positive) : PSum (Plt p q) (Ple q p) :=
  if h : p < q then .inl h else .inr (Nat.le_of_not_lt h)

theorem agree_val_reg_gen :
    ∀ F ctx rs rs' r, agree_regs F ctx rs rs' → val_reg_charact F ctx rs' rs#r r := by
  intro F ctx rs rs' r H
  rcases Plt_Ple_dec ctx.mreg r with h | h
  · exact .inl ⟨h, H.2 r h⟩
  · exact .inr ⟨h, H.1 r h⟩

theorem agree_val_regs_gen :
    ∀ F ctx rs rs' rl,
    agree_regs F ctx rs rs' → list_forall2 (val_reg_charact F ctx rs') rs##rl rl := by
  intro F ctx rs rs' rl H
  induction rl with
  | nil => exact .list_forall2_nil
  | cons r rl ih => exact .list_forall2_cons _ _ _ _ (agree_val_reg_gen F ctx rs rs' r H) ih

theorem agree_val_reg :
    ∀ F ctx rs rs' r, agree_regs F ctx rs rs' → Values.Val.inject F rs#r rs'#(sreg ctx r) := by
  intro F ctx rs rs' r H
  rcases agree_val_reg_gen F ctx rs rs' r H with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]; exact .val_inject_undef _
  · exact h

theorem agree_val_regs :
    ∀ F ctx rs rs' rl, agree_regs F ctx rs rs' → Values.Val.inject_list F rs##rl rs'##(sregs ctx rl) := by
  intro F ctx rs rs' rl H
  induction rl with
  | nil => exact .inject_list_nil
  | cons r rl ih => exact .inject_list_cons (agree_val_reg F ctx rs rs' r H) ih

-- Lean: positivity premise (P3): with `ctx.dreg = 0`, `sreg ctx 1 = 0` and `rs'#0 <- v'` is a
-- no-op.
theorem agree_set_reg :
    ∀ F ctx rs rs' r v v',
    0 < ctx.dreg →
    agree_regs F ctx rs rs' →
    Values.Val.inject F v v' →
    Ple r ctx.mreg →
    agree_regs F ctx (rs#r <- v) (rs'#(sreg ctx r) <- v') := by
  intro F ctx rs rs' r v v' hd H hv hr
  rcases Nat.eq_zero_or_pos r with hz | hregpos
  · subst r
    simpa [Maps.PMap.set, sreg, shiftpos, Maps.PTree.set.eq_def] using H
  refine ⟨fun other hother => ?_, fun other habove => ?_⟩
  · have hspos : 0 < sreg ctx r :=
      Nat.lt_of_lt_of_le hd (shiftpos_above r ctx.dreg hregpos)
    by_cases heq : other = r
    · subst other
      rw [PMap.gss _ hregpos, PMap.gss _ hspos]
      exact hv
    · have hshift : sreg ctx other ≠ sreg ctx r := by
        by_cases hother0 : other = 0
        · subst other
          simpa [sreg, shiftpos] using (Nat.ne_of_gt hspos).symm
        · intro hsame
          exact heq (shiftpos_inj _ _ _ hd hsame)
      rw [PMap.gso _ _ _ _ heq, PMap.gso _ _ _ _ hshift]
      exact H.1 other hother
  · have hne : other ≠ r := Nat.ne_of_gt (Nat.lt_of_le_of_lt hr habove)
    rw [PMap.gso _ _ _ _ hne]
    exact H.2 other habove

-- Lean: `PMap.set 0` is a no-op (`positive = Nat`).
private theorem pmap_set_zero {A : Type} (x : A) (m : PMap.t A) : PMap.set 0 x m = m := by
  have h0 : PTree.set 0 x m.tree = m.tree := by rw [PTree.set.eq_def]; simp
  simp [PMap.set, h0]

theorem agree_set_reg_undef :
    ∀ F ctx rs rs' r v',
    agree_regs F ctx rs rs' →
    agree_regs F ctx (rs#r <- .Vundef) (rs'#(sreg ctx r) <- v') := by
  intro F ctx rs rs' r v' H
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst r
    have : sreg ctx 0 = 0 := by simp [sreg, shiftpos]
    rw [this, pmap_set_zero, pmap_set_zero]
    exact H
  refine ⟨fun r0 h0 => ?_, fun r0 h0 => ?_⟩
  · by_cases e : r0 = r
    · subst r0
      rw [PMap.gss r hr]
      exact .val_inject_undef _
    · rw [PMap.gso r0 r _ _ e]
      by_cases es : sreg ctx r = 0
      · rw [es, pmap_set_zero]; exact H.1 r0 h0
      · by_cases e' : sreg ctx r0 = sreg ctx r
        · -- Lean: `shiftPos` is injective on the keys it does not send to `0`.
          exfalso
          have hs : sreg ctx r = r + ctx.dreg - 1 := by
            simp [sreg, shiftpos, Nat.ne_of_gt hr, Nat.pred_eq_sub_one]
          rcases Nat.eq_zero_or_pos r0 with h | h
          · subst r0
            have : sreg ctx 0 = 0 := by simp [sreg, shiftpos]
            rw [this] at e'; exact es e'.symm
          · have hs0 : sreg ctx r0 = r0 + ctx.dreg - 1 := by
              simp [sreg, shiftpos, Nat.ne_of_gt h, Nat.pred_eq_sub_one]
            rw [hs0, hs] at e'; rw [hs] at es; plia
        · rw [PMap.gso _ _ _ _ e']; exact H.1 r0 h0
  · by_cases e : r0 = r
    · subst r0; rw [PMap.gss r hr]
    · rw [PMap.gso r0 r _ _ e]; exact H.2 r0 h0

theorem agree_set_reg_undef' :
    ∀ F ctx rs rs' r,
    agree_regs F ctx rs rs' →
    agree_regs F ctx (rs#r <- .Vundef) rs' := by
  intro F ctx rs rs' r H
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst r; rw [pmap_set_zero]; exact H
  refine ⟨fun r0 h0 => ?_, fun r0 h0 => ?_⟩
  · by_cases e : r0 = r
    · subst r0; rw [PMap.gss r hr]; exact .val_inject_undef _
    · rw [PMap.gso r0 r _ _ e]; exact H.1 r0 h0
  · by_cases e : r0 = r
    · subst r0; rw [PMap.gss r hr]
    · rw [PMap.gso r0 r _ _ e]; exact H.2 r0 h0

-- Lean: the key `0` is never bound in a `PTree` (`positive = Nat`); private copy of
-- `PTree.get_zero` of `lean/support/MapsPositive`.
private theorem ptree_get_zero {A : Type} (m : PTree A) : PTree.get 0 m = none := by
  cases m <;> simp [PTree.get]

-- Lean: every key large enough is absent from a tree.
private theorem ptree_get_large {A : Type} :
    ∀ (m : PTree A), ∃ N, ∀ p, N ≤ p → PTree.get p m = none
  | .Leaf => ⟨0, fun _ _ => rfl⟩
  | .Node l o r => by
      obtain ⟨Nl, hl⟩ := ptree_get_large l
      obtain ⟨Nr, hr⟩ := ptree_get_large r
      refine ⟨2 * (Nl + Nr) + 2, fun p hp => ?_⟩
      unfold PTree.get
      rw [if_neg (by plia)]
      split
      · exact hl _ (by plia)
      · exact hr _ (by plia)

-- Lean: `rs#0` is the default value of `rs` (the key `0` is absent), which `agree_regs` forces
-- to be `Vundef`.
private theorem agree_regs_zero {F : meminj} {ctx : Inlining.context} {rs rs' : regset}
    (H : agree_regs F ctx rs rs') : rs#0 = .Vundef := by
  obtain ⟨N, hN⟩ := ptree_get_large rs.tree
  have h1 := H.2 (max N (ctx.mreg + 1)) (by plia)
  have e1 : rs#(max N (ctx.mreg + 1)) = rs.default := by
    simp [PMap.get, hN _ (Nat.le_max_left _ _)]
  have e0 : rs#0 = rs.default := by simp [PMap.get, ptree_get_zero]
  rw [e0]; rw [e1] at h1; exact h1

theorem agree_regs_invariant :
    ∀ F ctx rs rs1 rs2,
    agree_regs F ctx rs rs1 →
    (∀ r, ctx.dreg ≤ r → r < ctx.dreg + ctx.mreg → rs2#r = rs1#r) →
    agree_regs F ctx rs rs2 := by
  intro F ctx rs rs1 rs2 H H0
  refine ⟨fun r hr => ?_, H.2⟩
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst r; rw [agree_regs_zero H]; exact .val_inject_undef _
  · have e := shiftpos_eq r ctx.dreg h0
    rw [H0 (sreg ctx r) (by simp only [sreg]; plia) (by simp only [sreg]; plia)]
    exact H.1 r hr

theorem agree_regs_incr :
    ∀ F ctx rs1 rs2 F',
    agree_regs F ctx rs1 rs2 →
    inject_incr F F' →
    agree_regs F' ctx rs1 rs2 := by
  intro F ctx rs1 rs2 F' H H0
  exact ⟨fun r hr => Values.val_inject_incr _ _ _ _ H0 (H.1 r hr), H.2⟩

theorem agree_regs_init :
    ∀ F ctx rs, agree_regs F ctx (Regmap.init .Vundef) rs := by
  intro F ctx rs
  constructor
  · intro r _
    simp [Regmap.init, Regmap.get, Maps.PMap.get, Maps.PMap.init, Maps.PTree.empty, Maps.PTree.get]
    exact .val_inject_undef _
  · intro r _
    simp [Regmap.init, Regmap.get, Maps.PMap.get, Maps.PMap.init, Maps.PTree.empty, Maps.PTree.get]

-- Lean: positivity premise (P3), as for `agree_set_reg`.
theorem agree_regs_init_regs :
    ∀ F ctx rl vl vl',
    0 < ctx.dreg →
    Values.Val.inject_list F vl vl' →
    (∀ r, r ∈ rl → Ple r ctx.mreg) →
    agree_regs F ctx (init_regs vl rl) (init_regs vl' (sregs ctx rl)) := by
  intro F ctx rl vl vl' hd H H0
  induction rl generalizing vl vl' with
  | nil =>
      simp only [init_regs, sregs, List.map_nil]
      exact agree_regs_init F ctx _
  | cons r rl ih =>
      cases H with
      | inject_list_nil =>
          simp only [init_regs, sregs, List.map_cons]
          exact agree_regs_init F ctx _
      | inject_list_cons hv hvl =>
          simp only [init_regs, sregs, List.map_cons]
          exact agree_set_reg F ctx _ _ r _ _ hd
            (ih _ _ hvl (fun r' hmem => H0 r' (by simp [hmem]))) hv (H0 r (by simp))

/-! ## Executing sequences of moves -/

-- Lean: positivity premise (P3) on the register shift of the callee's context `ctx2`.
theorem tr_moves_init_regs :
    ∀ F stk f sp m ctx1 ctx2, 0 < ctx2.dreg → context_below ctx1 ctx2 →
    ∀ rdsts rsrcs vl pc1 pc2 rs1,
    tr_moves f.fn_code pc1 (sregs ctx1 rsrcs) (sregs ctx2 rdsts) pc2 →
    (∀ r, r ∈ rdsts → r ≤ ctx2.mreg) →
    list_forall2 (val_reg_charact F ctx1 rs1) vl rsrcs →
    ∃ rs2,
      Smallstep.star (step S) tge (.State stk f sp pc1 rs1 m)
                 E0 (.State stk f sp pc2 rs2 m)
    ∧ agree_regs F ctx2 (init_regs vl rdsts) rs2
    ∧ ∀ r, Plt r ctx2.dreg → rs2#r = rs1#r := by
  intro F stk f sp m ctx1 ctx2 hcalleeDreg hbelow rdsts rsrcs vl pc1 pc2 rs1 hmoves hparams hvalues
  induction hvalues generalizing rdsts pc1 pc2 with
  | list_forall2_nil =>
      simp only [sregs, List.map_nil] at hmoves
      cases hmoves with
      | tr_moves_nil =>
          exact ⟨rs1, .star_refl _, (by cases rdsts <;> exact agree_regs_init F ctx2 rs1),
            fun _ _ => rfl⟩
  | list_forall2_cons value values sourceReg sourceRegs hvalue hvalues ih =>
      cases rdsts with
      | nil =>
          simp only [sregs, List.map_nil] at hmoves
          cases hmoves with
          | tr_moves_nil => exact ⟨rs1, .star_refl _, agree_regs_init F ctx2 rs1, fun _ _ => rfl⟩
      | cons target params =>
          simp only [sregs, List.map_cons] at hmoves
          cases hmoves with
          | tr_moves_nil => simp_all
          | @tr_moves_cons _ _ _ _ _ next _ htail hcode =>
              obtain ⟨middleRegs, hsteps, hagree, hpreserved⟩ :=
                ih params pc1 next htail (fun reg hmem => hparams reg (by simp [hmem]))
              let moved := middleRegs#(sreg ctx1 sourceReg)
              have hstep : step S tge (.State stk f sp next middleRegs m) E0
                  (.State stk f sp pc2 (middleRegs#(sreg ctx2 target) <- moved) m) := by
                apply step.exec_Iop _ _ _ _ _ _ _ _ _ _ _ hcode
                change some moved = some moved
                rfl
              have htargetBound : target ≤ ctx2.mreg := hparams target (by simp)
              have hagree' : agree_regs F ctx2 (init_regs (value :: values) (target :: params))
                  (middleRegs#(sreg ctx2 target) <- moved) := by
                simp only [init_regs]
                rcases hvalue with ⟨_, heq⟩ | ⟨hsourceBound, hinject⟩
                · subst value
                  exact agree_set_reg F ctx2 _ _ target _ moved hcalleeDreg hagree
                    (.val_inject_undef _) htargetBound
                · have hsrcBelow : sreg ctx1 sourceReg < ctx2.dreg := by
                    by_cases hz : sourceReg = 0
                    · subst sourceReg
                      simp only [sreg, shiftpos]
                      exact hcalleeDreg
                    · -- Lean: without positivity of `ctx1.dreg` (Rocq's `tr_moves_init_regs`).
                      have e := shiftpos_eq sourceReg ctx1.dreg (Nat.pos_of_ne_zero hz)
                      unfold context_below at hbelow
                      simp only [sreg]
                      plia
                  have hmoved : moved = rs1#(sreg ctx1 sourceReg) := hpreserved _ hsrcBelow
                  rw [hmoved]
                  exact agree_set_reg F ctx2 _ _ target _ _ hcalleeDreg hagree hinject htargetBound
              refine ⟨middleRegs#(sreg ctx2 target) <- moved,
                Smallstep.star_right _ _ _ _ _ _ _ hsteps hstep rfl, hagree', ?_⟩
              intro reg hreg
              by_cases hz : target = 0
              · subst target
                simpa [Maps.PMap.set, sreg, shiftpos, Maps.PTree.set.eq_def] using
                  hpreserved reg hreg
              · rw [PMap.gso]
                · exact hpreserved reg hreg
                · intro heq
                  have habove := shiftpos_above target ctx2.dreg (Nat.pos_of_ne_zero hz)
                  change reg = shiftpos target ctx2.dreg at heq
                  rw [heq] at hreg
                  exact (Nat.not_lt_of_ge habove) hreg

/-! ## Memory invariants -/

/-- A stack location is private if it is not the image of a valid
   location and we have full rights on it. -/
def loc_private (F : meminj) (m m' : Mem.mem) (sp : block) (ofs : Int) : Prop :=
  Mem.perm m' sp ofs Memtype.perm_kind.Cur Memtype.permission.Freeable ∧
  (∀ b delta, F b = some (sp, delta) → ¬ Mem.perm m b (ofs - delta) Memtype.perm_kind.Max Memtype.permission.Nonempty)

/-- Likewise, for a range of locations. -/
def range_private (F : meminj) (m m' : Mem.mem) (sp : block) (lo hi : Int) : Prop :=
  ∀ ofs, lo ≤ ofs ∧ ofs < hi → loc_private F m m' sp ofs

theorem range_private_invariant :
    ∀ F m m' sp lo hi F1 m1 m1',
    range_private F m m' sp lo hi →
    (∀ b delta ofs,
        F1 b = some (sp, delta) →
        Mem.perm m1 b ofs Memtype.perm_kind.Max Memtype.permission.Nonempty →
        lo ≤ ofs + delta ∧ ofs + delta < hi →
        F b = some (sp, delta) ∧ Mem.perm m b ofs Memtype.perm_kind.Max Memtype.permission.Nonempty) →
    (∀ ofs, Mem.perm m' sp ofs Memtype.perm_kind.Cur Memtype.permission.Freeable → Mem.perm m1' sp ofs Memtype.perm_kind.Cur Memtype.permission.Freeable) →
    range_private F1 m1 m1' sp lo hi := by
  intro F m m' sp lo hi F1 m1 m1' H H0 H1 ofs hofs
  obtain ⟨A, B⟩ := H ofs hofs
  refine ⟨H1 ofs A, fun b delta hb hp => ?_⟩
  obtain ⟨P, Q⟩ := H0 b delta (ofs - delta) hb hp (by omega)
  exact B b delta P Q

theorem range_private_perms :
    ∀ F m m' sp lo hi,
    range_private F m m' sp lo hi →
    Mem.range_perm m' sp lo hi Memtype.perm_kind.Cur Memtype.permission.Freeable := by
  intro F m m' sp lo hi H ofs hofs
  exact (H ofs hofs).1

theorem range_private_alloc_left :
    ∀ F m m' sp' base hi sz m1 sp F1,
    range_private F m m' sp' base hi →
    Mem.alloc m 0 sz = (m1, sp) →
    F1 sp = some (sp', base) →
    (∀ b, b ≠ sp → F1 b = F b) →
    range_private F1 m1 m' sp' (base + max sz 0) hi := by
  intro F m m' sp' base hi sz m1 sp F1 H H0 H1 H2 ofs hofs
  obtain ⟨A, B⟩ := H ofs ⟨by have := Int.le_max_right sz 0; omega, hofs.2⟩
  refine ⟨A, fun b delta H3 H4 => ?_⟩
  have H5 := Mem.perm_alloc_inv H0 _ _ _ _ H4
  by_cases e : b = sp
  · subst b
    rw [H1] at H3
    cases H3
    rw [if_pos rfl] at H5
    have := Int.le_max_left sz 0
    omega
  · rw [if_neg e] at H5
    rw [H2 b e] at H3
    exact B b delta H3 H5

theorem range_private_free_left :
    ∀ F m m' sp base sz hi b m1,
    range_private F m m' sp (base + max sz 0) hi →
    Mem.free m b 0 sz = some m1 →
    F b = some (sp, base) →
    Mem.inject F m m' →
    range_private F m1 m' sp base hi := by
  intro F m m' sp base sz hi b m1 H H0 H1 H2 ofs hofs
  by_cases z : ofs < base + max sz 0
  · have hsz : ofs - base < sz := by
      have := Int.max_def sz 0; split at this <;> omega
    refine ⟨?_, fun b0 delta H4 H5 => ?_⟩
    · have := Mem.perm_inject _ _ _ _ _ _ (ofs - base) _ _ H1 H2
        (Mem.free_range_perm H0 (ofs - base) ⟨by omega, hsz⟩)
      rwa [show ofs - base + base = ofs by omega] at this
    · by_cases e : b = b0
      · subst b0
        rw [H1] at H4
        cases H4
        exact Mem.perm_free_2 H0 (ofs - base) _ _ ⟨by omega, hsz⟩ H5
      · rcases Mem.mi_no_overlap H2 b sp base b0 sp delta (ofs - base) (ofs - delta) e H1 H4
          (Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _
            (Mem.free_range_perm H0 (ofs - base) ⟨by omega, hsz⟩) (by decide)))
          (Mem.perm_free_3 H0 _ _ _ _ H5) with A | A
        · exact A rfl
        · omega
  · obtain ⟨A, B⟩ := H ofs ⟨by omega, hofs.2⟩
    exact ⟨A, fun b0 delta H4 H5 => B b0 delta H4 (Mem.perm_free_3 H0 _ _ _ _ H5)⟩

theorem range_private_extcall :
    ∀ F F' m1 m2 m1' m2' sp base hi,
    range_private F m1 m1' sp base hi →
    (∀ b ofs p,
       Mem.valid_block m1 b → Mem.perm m2 b ofs Memtype.perm_kind.Max p → Mem.perm m1 b ofs Memtype.perm_kind.Max p) →
    Mem.unchanged_on (loc_out_of_reach F m1) m1' m2' →
    Mem.inject F m1 m1' →
    inject_incr F F' →
    inject_separated F F' m1 m1' →
    Mem.valid_block m1' sp →
    range_private F' m2 m2' sp base hi := by
  intro F F' m1 m2 m1' m2' sp base hi RP PERM UNCH INJ INCR SEP VB ofs hofs
  obtain ⟨A, B⟩ := RP ofs hofs
  refine ⟨Mem.perm_unchanged_on _ _ _ _ _ _ _ UNCH (fun b0 delta hb0 hp => ?_) A, ?_⟩
  · exact B b0 delta hb0 hp
  · intro b delta H0 H1
    cases e : F b with
    | some bd =>
        obtain ⟨sp1, delta1⟩ := bd
        have EQ := INCR _ _ _ e
        rw [H0] at EQ
        cases EQ
        refine B b delta e (PERM _ _ _ ?_ H1)
        by_cases hv : Mem.valid_block m1 b
        · exact hv
        · rw [Mem.mi_freeblocks INJ b hv] at e; cases e
    | none =>
        exact (SEP _ _ _ e H0).2 VB

/-! ## Relating global environments -/

-- Lean: Rocq's one-constructor inductive with named premises is a structure (constructor
-- `mk_match_globalenvs`); the source program is an explicit parameter (Rocq: the section's `ge`).
structure match_globalenvs (prog : program) (F : meminj) (bound : block) : Prop where
  mk_match_globalenvs ::
  DOMAIN : ∀ b, b < bound → F b = some (b, 0)
  IMAGE : ∀ b1 b2 delta, F b1 = some (b2, delta) → b2 < bound → b1 = b2
  SYMBOLS : ∀ id b, Genv.find_symbol (Genv.globalenv prog) id = some b → Plt b bound
  FUNCTIONS : ∀ b fd, Genv.find_funct_ptr (Genv.globalenv prog) b = some fd → Plt b bound
  VARINFOS : ∀ b gv, Genv.find_var_info (Genv.globalenv prog) b = some gv → Plt b bound

include TRANSF in
theorem find_function_agree :
    ∀ ros rs fd F ctx rs' bound,
    find_function ge ros rs = some fd →
    agree_regs F ctx rs rs' →
    match_globalenvs prog F bound →
    ∃ cu fd', find_function tge (sros ctx ros) rs' = some fd' ∧
      transf_fundef (funenv_program inlining_analysis cu) fd = Errors.OK fd' ∧ linkorder cu prog := by
  intro ros rs fd F ctx rs' bound H H0 H1
  cases ros with
  | inl r =>
      simp only [find_function, sros, Coqlib.sum_left_map] at H ⊢
      have EQ : rs'#(sreg ctx r) = rs#r := by
        obtain ⟨b, EQ⟩ := Genv.find_funct_inv _ _ _ H
        have A := agree_val_reg F ctx rs rs' r H0
        rw [EQ] at A H ⊢
        rw [Genv.find_funct_find_funct_ptr] at H
        generalize rs'#(sreg ctx r) = tv at A ⊢
        cases A with
        | inject_ptr _ _ tb tofs delta hm hoff =>
            rw [H1.DOMAIN b (H1.FUNCTIONS b fd H)] at hm
            cases hm
            rw [hoff, Ptrofs.add_zero_l]
            rfl
      rw [EQ]
      obtain ⟨cu, f', A, B, C⟩ := functions_translated TRANSF _ _ H
      exact ⟨cu, f', A, B, C⟩
  | inr id =>
      simp only [find_function, sros, Coqlib.sum_left_map] at H ⊢
      rw [symbols_preserved TRANSF]
      cases hs : Genv.find_symbol ge id with
      | none => rw [hs] at H; cases H
      | some b =>
          rw [hs] at H
          exact function_ptr_translated TRANSF _ _ H

theorem find_inlined_function :
    ∀ fenv id rs fd f,
    fenv_compat prog fenv →
    find_function ge (.inr id) rs = some fd →
    (fenv ! id) = some f →
    fd = .Internal f := by
  intro fenv id rs fd f H H0 H1
  have hdef := H id f H1
  simp only [find_function] at H0
  obtain ⟨b, hs, hd⟩ := (Genv.find_def_symbol prog _ _).1 hdef
  rw [hs] at H0
  symm
  simpa [Genv.find_funct_ptr, hd] using H0

-- Lean: the symbol addresses of `ge` and `tge` are related by an injection that matches the
-- global environments (Rocq: inline in `tr_builtin_arg` and in the step proofs).
include TRANSF in
private theorem symbol_address_match {F : meminj} {bound : block} (MG : match_globalenvs prog F bound)
    (id : AST.ident) (ofs : Ptrofs) :
    Values.Val.inject F (Genv.symbol_address ge id ofs) (Genv.symbol_address tge id ofs) := by
  unfold Genv.symbol_address
  rw [symbols_preserved TRANSF]
  cases hs : Genv.find_symbol ge id with
  | none => exact .val_inject_undef _
  | some b =>
      exact .inject_ptr b ofs b ofs 0 (MG.DOMAIN b (MG.SYMBOLS id b hs))
        (by rw [show Ptrofs.repr 0 = Ptrofs.zero from rfl, Ptrofs.add_zero])

-- Lean: the stack pointer of the callee frame and its image (Rocq: inline in `tr_builtin_arg`).
private theorem stack_address_inject {F : meminj} {sp sp' : block} {delta : Int}
    (hsp : F sp = some (sp', delta)) (ofs : Ptrofs) :
    Values.Val.inject F (Values.Val.offset_ptr (.Vptr sp Ptrofs.zero) ofs)
      (Values.Val.offset_ptr (.Vptr sp' Ptrofs.zero) (Ptrofs.add ofs (Ptrofs.repr delta))) := by
  simp only [Values.Val.offset_ptr, Ptrofs.add_zero_l]
  exact .inject_ptr _ _ _ _ _ hsp rfl

include TRANSF in
/-- Translation of builtin arguments. -/
theorem tr_builtin_arg :
    ∀ F bound ctx rs rs' sp sp' m m',
    match_globalenvs prog F bound →
    agree_regs F ctx rs rs' →
    F sp = some (sp', ctx.dstk) →
    Mem.inject F m m' →
    ∀ a v,
    eval_builtin_arg (Genv.to_senv ge) (fun r => rs#r) (.Vptr sp Ptrofs.zero) m a v →
    ∃ v', eval_builtin_arg (Genv.to_senv tge) (fun r => rs'#r) (.Vptr sp' Ptrofs.zero) m'
            (sbuiltinarg ctx a) v'
          ∧ Values.Val.inject F v v' := by
  intro F bound ctx rs rs' sp sp' m m' MG AG SP MI a v H
  induction H with
  | eval_BA x => exact ⟨_, .eval_BA _, agree_val_reg F ctx rs rs' x AG⟩
  | eval_BA_int n => exact ⟨_, .eval_BA_int n, .inject_int n⟩
  | eval_BA_long n => exact ⟨_, .eval_BA_long n, .inject_long n⟩
  | eval_BA_float n => exact ⟨_, .eval_BA_float n, .inject_float n⟩
  | eval_BA_single n => exact ⟨_, .eval_BA_single n, .inject_single n⟩
  | eval_BA_loadstack chunk ofs v hload =>
      obtain ⟨v', P, Q⟩ := Mem.loadv_inject _ _ _ _ _ _ _ MI hload (stack_address_inject SP ofs)
      exact ⟨v', .eval_BA_loadstack _ _ _ P, Q⟩
  | eval_BA_addrstack ofs =>
      exact ⟨_, .eval_BA_addrstack _, stack_address_inject SP ofs⟩
  | eval_BA_loadglobal chunk id ofs v hload =>
      obtain ⟨v', A, B⟩ := Mem.loadv_inject _ _ _ _ _ _ _ MI hload
        (symbol_address_match TRANSF MG id ofs)
      exact ⟨v', .eval_BA_loadglobal _ _ _ _ A, B⟩
  | eval_BA_addrglobal id ofs =>
      exact ⟨_, .eval_BA_addrglobal _ _, symbol_address_match TRANSF MG id ofs⟩
  | eval_BA_splitlong hi lo vhi vlo _ _ ihHi ihLo =>
      obtain ⟨thi, hehi, hvhi⟩ := ihHi
      obtain ⟨tlo, helo, hvlo⟩ := ihLo
      exact ⟨_, .eval_BA_splitlong _ _ _ _ hehi helo, Values.Val.longofwords_inject F _ _ _ _ hvhi hvlo⟩
  | eval_BA_addptr a1 a2 v1 v2 _ _ ih1 ih2 =>
      obtain ⟨t1, he1, hv1⟩ := ih1
      obtain ⟨t2, he2, hv2⟩ := ih2
      exact ⟨_, .eval_BA_addptr _ _ _ _ he1 he2,
        by simpa [Archi.ptr64] using Values.Val.addl_inject F _ _ _ _ hv1 hv2⟩

include TRANSF in
theorem tr_builtin_args :
    ∀ F bound ctx rs rs' sp sp' m m',
    match_globalenvs prog F bound →
    agree_regs F ctx rs rs' →
    F sp = some (sp', ctx.dstk) →
    Mem.inject F m m' →
    ∀ al vl,
    eval_builtin_args (Genv.to_senv ge) (fun r => rs#r) (.Vptr sp Ptrofs.zero) m al vl →
    ∃ vl', eval_builtin_args (Genv.to_senv tge) (fun r => rs'#r) (.Vptr sp' Ptrofs.zero) m'
             (al.map (sbuiltinarg ctx)) vl'
          ∧ Values.Val.inject_list F vl vl' := by
  intro F bound ctx rs rs' sp sp' m m' MG AG SP MI al vl H
  unfold eval_builtin_args at H ⊢
  induction H with
  | list_forall2_nil => exact ⟨[], .list_forall2_nil, .inject_list_nil⟩
  | list_forall2_cons a al v vl ha _ ih =>
      obtain ⟨v', A, B⟩ := tr_builtin_arg TRANSF F bound ctx rs rs' sp sp' m m' MG AG SP MI a v ha
      obtain ⟨vl', C, D⟩ := ih
      exact ⟨_, .list_forall2_cons _ _ _ _ A C, .inject_list_cons B D⟩

/-! ## Relating stacks -/

-- Lean: the source program is an explicit parameter (Rocq: the section's `prog`, as for
-- `match_globalenvs`); constructor binders implicit (P8); `0 <= x < y` is a conjunction. The
-- Lean-only premise `DREG` is the positivity of the register shift of the frame's context (P3:
-- the port's `shiftPos` maps `0` to `0`, ADAPTATIONS O7).
mutual

inductive match_stacks (prog : program) (F : meminj) (m m' : Mem.mem) :
    List stackframe → List stackframe → block → Prop where
  | match_stacks_nil {bound1 bound}
        (MG : match_globalenvs prog F bound1)
        (BELOW : bound1 ≤ bound) :
      match_stacks prog F m m' [] [] bound
  | match_stacks_cons {res f sp pc rs stk f' sp' rs' stk' bound fenv ctx}
        (MS : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
        (COMPAT : fenv_compat prog fenv)
        (FB : tr_funbody fenv f'.fn_stacksize ctx f f'.fn_code)
        (AG : agree_regs F ctx rs rs')
        (SP : F sp = some (sp', ctx.dstk))
        (PRIV : range_private F m m' sp' (ctx.dstk + ctx.mstk) f'.fn_stacksize)
        (SSZ1 : 0 ≤ f'.fn_stacksize ∧ f'.fn_stacksize < Ptrofs.max_unsigned)
        (SSZ2 : ∀ ofs, Mem.perm m' sp' ofs Memtype.perm_kind.Max Memtype.permission.Nonempty → 0 ≤ ofs ∧ ofs ≤ f'.fn_stacksize)
        (RES : res ≤ ctx.mreg)
        (BELOW : sp' < bound)
        (DREG : 0 < ctx.dreg) :
      match_stacks prog F m m'
                   (.Stackframe res f (.Vptr sp Ptrofs.zero) pc rs :: stk)
                   (.Stackframe (sreg ctx res) f' (.Vptr sp' Ptrofs.zero) (spc ctx pc) rs' :: stk')
                   bound
  | match_stacks_untailcall {stk res f' sp' rpc rs' stk' bound ctx}
        (MS : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
        (PRIV : range_private F m m' sp' ctx.dstk f'.fn_stacksize)
        (SSZ1 : 0 ≤ f'.fn_stacksize ∧ f'.fn_stacksize < Ptrofs.max_unsigned)
        (SSZ2 : ∀ ofs, Mem.perm m' sp' ofs Memtype.perm_kind.Max Memtype.permission.Nonempty → 0 ≤ ofs ∧ ofs ≤ f'.fn_stacksize)
        (RET : ctx.retinfo = some (rpc, res))
        (BELOW : sp' < bound) :
      match_stacks prog F m m'
                   stk
                   (.Stackframe res f' (.Vptr sp' Ptrofs.zero) rpc rs' :: stk')
                   bound

inductive match_stacks_inside (prog : program) (F : meminj) (m m' : Mem.mem) :
        List stackframe → List stackframe → function → Inlining.context → block → regset →
        Prop where
  | match_stacks_inside_base {stk stk' f' ctx sp' rs'}
        (MS : match_stacks prog F m m' stk stk' sp')
        (RET : ctx.retinfo = none)
        (DSTK : ctx.dstk = 0) :
      match_stacks_inside prog F m m' stk stk' f' ctx sp' rs'
  | match_stacks_inside_inlined {res f sp pc rs stk stk' f' fenv ctx sp' rs' ctx'}
        (MS : match_stacks_inside prog F m m' stk stk' f' ctx' sp' rs')
        (COMPAT : fenv_compat prog fenv)
        (FB : tr_funbody fenv f'.fn_stacksize ctx' f f'.fn_code)
        (AG : agree_regs F ctx' rs rs')
        (SP : F sp = some (sp', ctx'.dstk))
        (PAD : range_private F m m' sp' (ctx'.dstk + ctx'.mstk) ctx.dstk)
        (RES : res ≤ ctx'.mreg)
        (RET : ctx.retinfo = some (spc ctx' pc, sreg ctx' res))
        (BELOW : context_below ctx' ctx)
        (SBELOW : context_stack_call ctx' ctx)
        (DREG : 0 < ctx'.dreg) :
      match_stacks_inside prog F m m' (.Stackframe res f (.Vptr sp Ptrofs.zero) pc rs :: stk)
                                 stk' f' ctx sp' rs'

end

/-! Properties of match_stacks -/

section MATCH_STACKS

variable (F : meminj)
variable (m m' : Mem.mem)

theorem match_stacks_globalenvs :
    ∀ stk stk' bound,
    match_stacks prog F m m' stk stk' bound → ∃ b, match_globalenvs prog F b := by
  intro stk stk' bound H
  apply match_stacks.rec
    (motive_1 := fun _ _ _ _ => ∃ b, match_globalenvs prog F b)
    (motive_2 := fun _ _ _ _ _ _ _ => ∃ b, match_globalenvs prog F b) _ _ _ _ _ H
  · intro _ _ MG _; exact ⟨_, MG⟩
  all_goals intros; assumption

theorem match_stacks_inside_globalenvs :
    ∀ stk stk' f ctx sp rs',
    match_stacks_inside prog F m m' stk stk' f ctx sp rs' → ∃ b, match_globalenvs prog F b := by
  intro stk stk' f ctx sp rs' H
  apply match_stacks_inside.rec
    (motive_1 := fun _ _ _ _ => ∃ b, match_globalenvs prog F b)
    (motive_2 := fun _ _ _ _ _ _ _ => ∃ b, match_globalenvs prog F b) _ _ _ _ _ H
  · intro _ _ MG _; exact ⟨_, MG⟩
  all_goals intros; assumption

theorem match_globalenvs_preserves_globals :
    ∀ b, match_globalenvs prog F b → meminj_preserves_globals ge F := by
  intro b H
  refine ⟨fun id b' h => H.DOMAIN b' (H.SYMBOLS id b' h), fun b' gv h => H.DOMAIN b' (H.VARINFOS b' gv h),
    fun b1 b2 delta gv h1 h2 => (H.IMAGE b1 b2 delta h2 (H.VARINFOS b2 gv h1)).symm⟩

theorem match_stacks_inside_globals :
    ∀ stk stk' f ctx sp rs',
    match_stacks_inside prog F m m' stk stk' f ctx sp rs' → meminj_preserves_globals ge F := by
  intro stk stk' f ctx sp rs' H
  obtain ⟨b, A⟩ := match_stacks_inside_globalenvs F m m' stk stk' f ctx sp rs' H
  exact match_globalenvs_preserves_globals F b A

theorem match_stacks_bound :
    ∀ stk stk' bound bound1,
    match_stacks prog F m m' stk stk' bound →
    bound ≤ bound1 →
    match_stacks prog F m m' stk stk' bound1 := by
  intro stk stk' bound bound1 H H0
  cases H with
  | match_stacks_nil MG BELOW => exact .match_stacks_nil MG (Nat.le_trans BELOW H0)
  | match_stacks_cons MS COMPAT FB AG SP PRIV SSZ1 SSZ2 RES BELOW DREG =>
      exact .match_stacks_cons MS COMPAT FB AG SP PRIV SSZ1 SSZ2 RES
        (Nat.lt_of_lt_of_le BELOW H0) DREG
  | match_stacks_untailcall MS PRIV SSZ1 SSZ2 RET BELOW =>
      exact .match_stacks_untailcall MS PRIV SSZ1 SSZ2 RET (Nat.lt_of_lt_of_le BELOW H0)

variable (F1 : meminj)
variable (m1 m1' : Mem.mem)
variable (INCR : inject_incr F F1)

-- Lean: the cases of `match_stacks_invariant` and `match_stacks_inside_invariant`, shared by the two
-- recursors of the mutual inductive (Rocq: one `induction 1` over `match_stacks` with
-- `match_stacks_inside`).
local macro "invariant_cases" : tactic => `(tactic| (
  · intro bound1 bound MG BELOW INJ _ _ _
    refine .match_stacks_nil ⟨fun b hb => ?_, fun b1 b2 delta h hb => ?_, MG.SYMBOLS, MG.FUNCTIONS,
      MG.VARINFOS⟩ BELOW
    · exact INCR _ _ _ (MG.DOMAIN b hb)
    · exact MG.IMAGE b1 b2 delta (INJ b1 b2 delta h (Nat.lt_of_lt_of_le hb BELOW)) hb
  · intro res f sp pc rs stk f' sp' rs' stk' bound fenv ctx MS COMPAT FB AG SP PRIV SSZ1 SSZ2 RES
      BELOW DREG ih INJ PERM1 PERM2 PERM3
    refine .match_stacks_cons
      (ih rs' (fun _ _ => rfl)
        (fun b1 b2 delta h hb => INJ b1 b2 delta h (Nat.lt_of_le_of_lt hb BELOW))
        (fun b1 b2 delta ofs h hb hp => PERM1 b1 b2 delta ofs h (Nat.lt_of_le_of_lt hb BELOW) hp)
        (fun b ofs hb hp => PERM2 b ofs (Nat.lt_of_le_of_lt hb BELOW) hp)
        (fun b ofs k p hb hp => PERM3 b ofs k p (Nat.lt_of_le_of_lt hb BELOW) hp))
      COMPAT FB (agree_regs_incr _ _ _ _ _ AG INCR) (INCR _ _ _ SP) ?_ SSZ1
      (fun ofs hp => SSZ2 ofs (PERM3 sp' ofs _ _ BELOW hp)) RES BELOW DREG
    exact range_private_invariant _ _ _ _ _ _ _ _ _ PRIV
      (fun b delta ofs h hp _ => ⟨INJ b sp' delta h BELOW, PERM1 b sp' delta ofs h BELOW hp⟩)
      (fun ofs hp => PERM2 sp' ofs BELOW hp)
  · intro stk res f' sp' rpc rs' stk' bound ctx MS PRIV SSZ1 SSZ2 RET BELOW ih INJ PERM1 PERM2
      PERM3
    refine .match_stacks_untailcall
      (ih rs' (fun _ _ => rfl)
        (fun b1 b2 delta h hb => INJ b1 b2 delta h (Nat.lt_of_le_of_lt hb BELOW))
        (fun b1 b2 delta ofs h hb hp => PERM1 b1 b2 delta ofs h (Nat.lt_of_le_of_lt hb BELOW) hp)
        (fun b ofs hb hp => PERM2 b ofs (Nat.lt_of_le_of_lt hb BELOW) hp)
        (fun b ofs k p hb hp => PERM3 b ofs k p (Nat.lt_of_le_of_lt hb BELOW) hp))
      ?_ SSZ1 (fun ofs hp => SSZ2 ofs (PERM3 sp' ofs _ _ BELOW hp)) RET BELOW
    exact range_private_invariant _ _ _ _ _ _ _ _ _ PRIV
      (fun b delta ofs h hp _ => ⟨INJ b sp' delta h BELOW, PERM1 b sp' delta ofs h BELOW hp⟩)
      (fun ofs hp => PERM2 sp' ofs BELOW hp)
  · intro stk stk' f' ctx sp' rs' MS RET DSTK ih rs2 _ INJ PERM1 PERM2 PERM3
    exact .match_stacks_inside_base
      (ih (fun b1 b2 delta h hb => INJ b1 b2 delta h (Nat.le_of_lt hb))
        (fun b1 b2 delta ofs h hb hp => PERM1 b1 b2 delta ofs h (Nat.le_of_lt hb) hp)
        (fun b ofs hb hp => PERM2 b ofs (Nat.le_of_lt hb) hp)
        (fun b ofs k p hb hp => PERM3 b ofs k p (Nat.le_of_lt hb) hp))
      RET DSTK
  · intro res f sp pc rs stk stk' f' fenv ctx sp' rs' ctx' MS COMPAT FB AG SP PAD RES RET BELOW
      SBELOW DREG ih rs2 RS INJ PERM1 PERM2 PERM3
    have hinner : ctx'.dreg ≤ ctx.dreg := Nat.le_trans (Nat.le_add_right _ _) BELOW
    refine .match_stacks_inside_inlined
      (ih rs2 (fun r hr => RS r (Nat.lt_of_lt_of_le hr hinner)) INJ PERM1 PERM2 PERM3)
      COMPAT FB ?_ (INCR _ _ _ SP) ?_ RES RET BELOW SBELOW DREG
    · apply agree_regs_incr _ _ _ _ _ _ INCR
      apply agree_regs_invariant _ _ _ _ _ AG
      intro r _ hr
      exact RS r (by unfold context_below at BELOW; plia)
    · exact range_private_invariant _ _ _ _ _ _ _ _ _ PAD
        (fun b delta ofs h hp _ => ⟨INJ b sp' delta h (Nat.le_refl _),
          PERM1 b sp' delta ofs h (Nat.le_refl _) hp⟩)
        (fun ofs hp => PERM2 sp' ofs (Nat.le_refl _) hp)))

include INCR in
theorem match_stacks_invariant :
    ∀ stk stk' bound, match_stacks prog F m m' stk stk' bound →
    ∀ (INJ : ∀ b1 b2 delta,
               F1 b1 = some (b2, delta) → b2 < bound → F b1 = some (b2, delta))
      (PERM1 : ∀ b1 b2 delta ofs,
               F1 b1 = some (b2, delta) → b2 < bound →
               Mem.perm m1 b1 ofs Memtype.perm_kind.Max Memtype.permission.Nonempty → Mem.perm m b1 ofs Memtype.perm_kind.Max Memtype.permission.Nonempty)
      (PERM2 : ∀ b ofs, b < bound →
               Mem.perm m' b ofs Memtype.perm_kind.Cur Memtype.permission.Freeable → Mem.perm m1' b ofs Memtype.perm_kind.Cur Memtype.permission.Freeable)
      (PERM3 : ∀ b ofs k p, b < bound →
               Mem.perm m1' b ofs k p → Mem.perm m' b ofs k p),
    match_stacks prog F1 m1 m1' stk stk' bound := by
  intro stk stk' bound H
  refine match_stacks.rec
    (motive_1 := fun stk stk' bound _ =>
      ∀ (_ : ∀ b1 b2 delta, F1 b1 = some (b2, delta) → b2 < bound → F b1 = some (b2, delta))
        (_ : ∀ b1 b2 delta ofs, F1 b1 = some (b2, delta) → b2 < bound →
          Mem.perm m1 b1 ofs Memtype.perm_kind.Max Memtype.permission.Nonempty →
          Mem.perm m b1 ofs Memtype.perm_kind.Max Memtype.permission.Nonempty)
        (_ : ∀ b ofs, b < bound → Mem.perm m' b ofs Memtype.perm_kind.Cur Memtype.permission.Freeable →
          Mem.perm m1' b ofs Memtype.perm_kind.Cur Memtype.permission.Freeable)
        (_ : ∀ b ofs k p, b < bound → Mem.perm m1' b ofs k p → Mem.perm m' b ofs k p),
        match_stacks prog F1 m1 m1' stk stk' bound)
    (motive_2 := fun stk stk' f' ctx sp' rs1 _ =>
      ∀ rs2 (_ : ∀ r, r < ctx.dreg → rs2#r = rs1#r)
        (_ : ∀ b1 b2 delta, F1 b1 = some (b2, delta) → b2 ≤ sp' → F b1 = some (b2, delta))
        (_ : ∀ b1 b2 delta ofs, F1 b1 = some (b2, delta) → b2 ≤ sp' →
          Mem.perm m1 b1 ofs Memtype.perm_kind.Max Memtype.permission.Nonempty →
          Mem.perm m b1 ofs Memtype.perm_kind.Max Memtype.permission.Nonempty)
        (_ : ∀ b ofs, b ≤ sp' → Mem.perm m' b ofs Memtype.perm_kind.Cur Memtype.permission.Freeable →
          Mem.perm m1' b ofs Memtype.perm_kind.Cur Memtype.permission.Freeable)
        (_ : ∀ b ofs k p, b ≤ sp' → Mem.perm m1' b ofs k p → Mem.perm m' b ofs k p),
        match_stacks_inside prog F1 m1 m1' stk stk' f' ctx sp' rs2) ?_ ?_ ?_ ?_ ?_ H
  invariant_cases

include INCR in
theorem match_stacks_inside_invariant :
    ∀ stk stk' f' ctx sp' rs1,
    match_stacks_inside prog F m m' stk stk' f' ctx sp' rs1 →
    ∀ rs2
      (RS : ∀ r, r < ctx.dreg → rs2#r = rs1#r)
      (INJ : ∀ b1 b2 delta,
               F1 b1 = some (b2, delta) → b2 ≤ sp' → F b1 = some (b2, delta))
      (PERM1 : ∀ b1 b2 delta ofs,
               F1 b1 = some (b2, delta) → b2 ≤ sp' →
               Mem.perm m1 b1 ofs Memtype.perm_kind.Max Memtype.permission.Nonempty → Mem.perm m b1 ofs Memtype.perm_kind.Max Memtype.permission.Nonempty)
      (PERM2 : ∀ b ofs, b ≤ sp' →
               Mem.perm m' b ofs Memtype.perm_kind.Cur Memtype.permission.Freeable → Mem.perm m1' b ofs Memtype.perm_kind.Cur Memtype.permission.Freeable)
      (PERM3 : ∀ b ofs k p, b ≤ sp' →
               Mem.perm m1' b ofs k p → Mem.perm m' b ofs k p),
    match_stacks_inside prog F1 m1 m1' stk stk' f' ctx sp' rs2 := by
  intro stk stk' f' ctx sp' rs1 H
  refine match_stacks_inside.rec
    (motive_1 := fun stk stk' bound _ =>
      ∀ (_ : ∀ b1 b2 delta, F1 b1 = some (b2, delta) → b2 < bound → F b1 = some (b2, delta))
        (_ : ∀ b1 b2 delta ofs, F1 b1 = some (b2, delta) → b2 < bound →
          Mem.perm m1 b1 ofs Memtype.perm_kind.Max Memtype.permission.Nonempty →
          Mem.perm m b1 ofs Memtype.perm_kind.Max Memtype.permission.Nonempty)
        (_ : ∀ b ofs, b < bound → Mem.perm m' b ofs Memtype.perm_kind.Cur Memtype.permission.Freeable →
          Mem.perm m1' b ofs Memtype.perm_kind.Cur Memtype.permission.Freeable)
        (_ : ∀ b ofs k p, b < bound → Mem.perm m1' b ofs k p → Mem.perm m' b ofs k p),
        match_stacks prog F1 m1 m1' stk stk' bound)
    (motive_2 := fun stk stk' f' ctx sp' rs1 _ =>
      ∀ rs2 (_ : ∀ r, r < ctx.dreg → rs2#r = rs1#r)
        (_ : ∀ b1 b2 delta, F1 b1 = some (b2, delta) → b2 ≤ sp' → F b1 = some (b2, delta))
        (_ : ∀ b1 b2 delta ofs, F1 b1 = some (b2, delta) → b2 ≤ sp' →
          Mem.perm m1 b1 ofs Memtype.perm_kind.Max Memtype.permission.Nonempty →
          Mem.perm m b1 ofs Memtype.perm_kind.Max Memtype.permission.Nonempty)
        (_ : ∀ b ofs, b ≤ sp' → Mem.perm m' b ofs Memtype.perm_kind.Cur Memtype.permission.Freeable →
          Mem.perm m1' b ofs Memtype.perm_kind.Cur Memtype.permission.Freeable)
        (_ : ∀ b ofs k p, b ≤ sp' → Mem.perm m1' b ofs k p → Mem.perm m' b ofs k p),
        match_stacks_inside prog F1 m1 m1' stk stk' f' ctx sp' rs2) ?_ ?_ ?_ ?_ ?_ H
  invariant_cases

-- Lean: `match_stacks_empty` and `match_stacks_inside_empty` by mutual induction (Rocq: one
-- `induction 1` over the mutual inductive).
omit INCR in
private theorem match_stacks_empty_both :
    (∀ stk stk' bound, match_stacks prog F m m' stk stk' bound → stk = [] → stk' = []) ∧
    (∀ stk stk' f ctx sp rs, match_stacks_inside prog F m m' stk stk' f ctx sp rs → stk = [] →
      stk' = [] ∧ ctx.retinfo = none) := by
  have key : ∀ stk stk' f ctx sp rs, match_stacks_inside prog F m m' stk stk' f ctx sp rs →
      stk = [] → stk' = [] ∧ ctx.retinfo = none := by
    intro stk stk' f ctx sp rs H
    refine match_stacks_inside.rec
      (motive_1 := fun stk stk' _ _ => stk = [] → stk' = [])
      (motive_2 := fun stk stk' _ ctx _ _ _ => stk = [] → stk' = [] ∧ ctx.retinfo = none)
      ?_ ?_ ?_ ?_ ?_ H
    · intro _ _ _ _ _; rfl
    · intros; rename_i h; cases h
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ RET _ ih h
      rw [(ih h).2] at RET; cases RET
    · intro _ _ _ _ _ _ _ RET _ ih h; exact ⟨ih h, RET⟩
    · intros; rename_i h; cases h
  refine ⟨fun stk stk' bound H h => ?_, key⟩
  cases H with
  | match_stacks_nil => rfl
  | match_stacks_cons => cases h
  | match_stacks_untailcall MS _ _ _ RET _ =>
      rw [(key _ _ _ _ _ _ MS h).2] at RET; cases RET

omit INCR in
theorem match_stacks_empty :
    ∀ stk stk' bound,
    match_stacks prog F m m' stk stk' bound → stk = [] → stk' = [] :=
  (match_stacks_empty_both F m m').1

omit INCR in
theorem match_stacks_inside_empty :
    ∀ stk stk' f ctx sp rs,
    match_stacks_inside prog F m m' stk stk' f ctx sp rs → stk = [] →
      stk' = [] ∧ ctx.retinfo = none :=
  (match_stacks_empty_both F m m').2

end MATCH_STACKS

/-- Preservation by assignment to a register -/
theorem match_stacks_inside_set_reg :
    ∀ F m m' stk stk' f' ctx sp' rs' r v,
    match_stacks_inside prog F m m' stk stk' f' ctx sp' rs' →
    match_stacks_inside prog F m m' stk stk' f' ctx sp' (rs'#(sreg ctx r) <- v) := by
  intro F m m' stk stk' f' ctx sp' rs' r v H
  refine match_stacks_inside_invariant F m m' F m m' (fun _ _ _ h => h) _ _ _ _ _ _ H _ ?_
    (fun _ _ _ h _ => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
  intro r0 h0
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst r
    have : sreg ctx 0 = 0 := by simp [sreg, shiftpos]
    rw [this, pmap_set_zero]
  · have := shiftpos_above r ctx.dreg hr
    exact PMap.gso _ _ _ _ (by simp only [sreg]; plia)

theorem match_stacks_inside_set_res :
    ∀ F m m' stk stk' f' ctx sp' rs' res v,
    match_stacks_inside prog F m m' stk stk' f' ctx sp' rs' →
    match_stacks_inside prog F m m' stk stk' f' ctx sp' (regmap_setres (sbuiltinres ctx res) v rs') := by
  intro F m m' stk stk' f' ctx sp' rs' res v H
  cases res with
  | BR r => exact match_stacks_inside_set_reg F m m' stk stk' f' ctx sp' rs' r v H
  | BR_none => exact H
  | BR_splitlong => exact H

/-- Preservation by a memory store -/
theorem match_stacks_inside_store :
    ∀ F m m' stk stk' f' ctx sp' rs' chunk b ofs v m1 chunk' b' ofs' v' m1',
    match_stacks_inside prog F m m' stk stk' f' ctx sp' rs' →
    Mem.store chunk m b ofs v = some m1 →
    Mem.store chunk' m' b' ofs' v' = some m1' →
    match_stacks_inside prog F m1 m1' stk stk' f' ctx sp' rs' := by
  intro F m m' stk stk' f' ctx sp' rs' chunk b ofs v m1 chunk' b' ofs' v' m1' H H0 H1
  exact match_stacks_inside_invariant F m m' F m1 m1' (fun _ _ _ h => h) _ _ _ _ _ _ H _
    (fun _ _ => rfl) (fun _ _ _ h _ => h)
    (fun _ _ _ _ _ _ hp => Mem.perm_store_2 H0 _ _ _ _ hp)
    (fun _ _ _ hp => Mem.perm_store_1 H1 _ _ _ _ hp)
    (fun _ _ _ _ _ hp => Mem.perm_store_2 H1 _ _ _ _ hp)

/-- Preservation by an allocation -/
theorem match_stacks_inside_alloc_left :
    ∀ F m m' stk stk' f' ctx sp' rs',
    match_stacks_inside prog F m m' stk stk' f' ctx sp' rs' →
    ∀ sz m1 b F1 delta,
    Mem.alloc m 0 sz = (m1, b) →
    inject_incr F F1 →
    F1 b = some (sp', delta) →
    (∀ b1, b1 ≠ b → F1 b1 = F b1) →
    delta ≥ ctx.dstk →
    match_stacks_inside prog F1 m1 m' stk stk' f' ctx sp' rs' := by
  intro F m m' stk stk' f' ctx sp' rs' H
  refine match_stacks_inside.rec (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun stk stk' f' ctx sp' rs' _ => ∀ sz m1 b F1 delta,
      Mem.alloc m 0 sz = (m1, b) → inject_incr F F1 → F1 b = some (sp', delta) →
      (∀ b1, b1 ≠ b → F1 b1 = F b1) → delta ≥ ctx.dstk →
      match_stacks_inside prog F1 m1 m' stk stk' f' ctx sp' rs')
    ?_ ?_ ?_ ?_ ?_ H
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intro stk stk' f' ctx sp' rs' MS RET DSTK _ sz m1 b F1 delta H0 H1 H2 H3 H4
    refine .match_stacks_inside_base ?_ RET DSTK
    apply match_stacks_invariant F m m' F1 m1 m' H1 _ _ _ MS
    · intro b1 b2 d hm hb2
      by_cases hb : b1 = b
      · subst b1; rw [H2] at hm; cases hm; exact (Nat.lt_irrefl _ hb2).elim
      · rw [H3 b1 hb] at hm; exact hm
    · intro b1 b2 d ofs hm hb2 hp
      by_cases hb : b1 = b
      · subst b1; rw [H2] at hm; cases hm; exact (Nat.lt_irrefl _ hb2).elim
      · have := Mem.perm_alloc_inv H0 _ _ _ _ hp
        rwa [if_neg hb] at this
    · intro _ _ _ hp; exact hp
    · intro _ _ _ _ _ hp; exact hp
  · intro res f sp pc rs stk stk' f' fenv ctx sp' rs' ctx' MS COMPAT FB AG SP PAD RES RET BELOW
      SBELOW DREG IH sz m1 b F1 delta H0 H1 H2 H3 H4
    refine .match_stacks_inside_inlined
      (IH sz m1 b F1 delta H0 H1 H2 H3 (by unfold context_stack_call at SBELOW; omega))
      COMPAT FB (agree_regs_incr _ _ _ _ _ AG H1) (H1 _ _ _ SP) ?_ RES RET BELOW SBELOW DREG
    apply range_private_invariant _ _ _ _ _ _ _ _ _ PAD
    · intro b1 d ofs hm hp hr
      by_cases hb : b1 = b
      · subst b1
        rw [H2] at hm
        cases hm
        have := Mem.perm_alloc_inv H0 _ _ _ _ hp
        rw [if_pos rfl] at this
        exfalso
        unfold context_stack_call at SBELOW
        omega
      · rw [H3 b1 hb] at hm
        have := Mem.perm_alloc_inv H0 _ _ _ _ hp
        rw [if_neg hb] at this
        exact ⟨hm, this⟩
    · intro _ hp; exact hp

/-- Preservation by freeing -/
theorem match_stacks_free_left :
    ∀ F m m' stk stk' sp b lo hi m1,
    match_stacks prog F m m' stk stk' sp →
    Mem.free m b lo hi = some m1 →
    match_stacks prog F m1 m' stk stk' sp := by
  intro F m m' stk stk' sp b lo hi m1 H H0
  exact match_stacks_invariant F m m' F m1 m' (fun _ _ _ h => h) _ _ _ H
    (fun _ _ _ h _ => h) (fun _ _ _ _ _ _ hp => Mem.perm_free_3 H0 _ _ _ _ hp)
    (fun _ _ _ hp => hp) (fun _ _ _ _ _ hp => hp)

theorem match_stacks_free_right :
    ∀ F m m' stk stk' sp lo hi m1',
    match_stacks prog F m m' stk stk' sp →
    Mem.free m' sp lo hi = some m1' →
    match_stacks prog F m m1' stk stk' sp := by
  intro F m m' stk stk' sp lo hi m1' H H0
  exact match_stacks_invariant F m m' F m m1' (fun _ _ _ h => h) _ _ _ H
    (fun _ _ _ h _ => h) (fun _ _ _ _ _ _ hp => hp)
    (fun b _ hb hp => Mem.perm_free_1 H0 _ _ _ _ (.inl (Nat.ne_of_lt hb)) hp)
    (fun _ _ _ _ _ hp => Mem.perm_free_3 H0 _ _ _ _ hp)

theorem min_alignment_sound :
    ∀ sz n, (min_alignment sz ∣ n) → Mem.inj_offset_aligned n sz := by
  intro sz n H chunk hc
  have h2 (hs : 2 ≤ sz) : (2 : Int) ∣ n := by
    unfold min_alignment at H
    rw [if_neg (by omega)] at H
    split at H
    · exact H
    · split at H
      · exact Int.dvd_trans ⟨2, by decide⟩ H
      · exact Int.dvd_trans ⟨4, by decide⟩ H
  have h4 (hs : 4 ≤ sz) : (4 : Int) ∣ n := by
    unfold min_alignment at H
    rw [if_neg (by omega), if_neg (by omega)] at H
    split at H
    · exact H
    · exact Int.dvd_trans ⟨2, by decide⟩ H
  have h8 (hs : 8 ≤ sz) : (8 : Int) ∣ n := by
    unfold min_alignment at H
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at H
    exact H
  cases chunk <;> simp only [Memdata.size_chunk, Memdata.align_chunk] at hc ⊢
  all_goals first | exact Int.one_dvd _ | exact h2 (by omega) | exact h4 (by omega) |
    exact h8 (by omega)

/-! Preservation by external calls -/

section EXTCALL

variable (F1 F2 : meminj)
variable (m1 m2 m1' m2' : Mem.mem)
variable (MAXPERM : ∀ b ofs p, Mem.valid_block m1 b → Mem.perm m2 b ofs Memtype.perm_kind.Max p → Mem.perm m1 b ofs Memtype.perm_kind.Max p)
variable (MAXPERM' : ∀ b ofs p, Mem.valid_block m1' b → Mem.perm m2' b ofs Memtype.perm_kind.Max p → Mem.perm m1' b ofs Memtype.perm_kind.Max p)
variable (UNCHANGED : Mem.unchanged_on (loc_out_of_reach F1 m1) m1' m2')
variable (INJ : Mem.inject F1 m1 m1')
variable (INCR : inject_incr F1 F2)
variable (SEP : inject_separated F1 F2 m1 m1')

-- Lean: the cases of `match_stacks_extcall` and `match_stacks_inside_extcall`, shared by the two
-- recursors of the mutual inductive (Rocq: `Lemma ... with ...`, one `induction 1` each).
local macro "extcall_cases" : tactic => `(tactic| (
  · intro bound1 bound MG BELOW hb
    refine .match_stacks_nil ⟨fun b h => INCR _ _ _ (MG.DOMAIN b h), fun b1 b2 delta h h2 => ?_,
      MG.SYMBOLS, MG.FUNCTIONS, MG.VARINFOS⟩ BELOW
    cases e : F1 b1 with
    | some bd =>
        obtain ⟨b2', delta'⟩ := bd
        have EQ := INCR _ _ _ e
        rw [h] at EQ
        cases EQ
        exact MG.IMAGE _ _ _ e h2
    | none =>
        exact absurd (show Mem.valid_block m1' b2 by
          unfold Mem.valid_block; exact Nat.lt_of_lt_of_le h2 (Nat.le_trans BELOW hb))
          (SEP _ _ _ e h).2
  · intro res f sp pc rs stk f' sp' rs' stk' bound fenv ctx MS COMPAT FB AG SP PRIV SSZ1 SSZ2 RES
      BELOW DREG ih hb
    have hv : Mem.valid_block m1' sp' := Nat.lt_of_lt_of_le BELOW hb
    exact .match_stacks_cons (ih hv) COMPAT FB (agree_regs_incr _ _ _ _ _ AG INCR) (INCR _ _ _ SP)
      (range_private_extcall _ _ _ _ _ _ _ _ _ PRIV MAXPERM UNCHANGED INJ INCR SEP hv) SSZ1
      (fun ofs hp => SSZ2 ofs (MAXPERM' _ _ _ hv hp)) RES BELOW DREG
  · intro stk res f' sp' rpc rs' stk' bound ctx MS PRIV SSZ1 SSZ2 RET BELOW ih hb
    have hv : Mem.valid_block m1' sp' := Nat.lt_of_lt_of_le BELOW hb
    exact .match_stacks_untailcall (ih hv)
      (range_private_extcall _ _ _ _ _ _ _ _ _ PRIV MAXPERM UNCHANGED INJ INCR SEP hv) SSZ1
      (fun ofs hp => SSZ2 ofs (MAXPERM' _ _ _ hv hp)) RET BELOW
  · intro stk stk' f' ctx sp' rs' MS RET DSTK ih hb
    exact .match_stacks_inside_base (ih (Nat.le_of_lt hb)) RET DSTK
  · intro res f sp pc rs stk stk' f' fenv ctx sp' rs' ctx' MS COMPAT FB AG SP PAD RES RET BELOW
      SBELOW DREG ih hb
    exact .match_stacks_inside_inlined (ih hb) COMPAT FB (agree_regs_incr _ _ _ _ _ AG INCR)
      (INCR _ _ _ SP) (range_private_extcall _ _ _ _ _ _ _ _ _ PAD MAXPERM UNCHANGED INJ INCR SEP hb)
      RES RET BELOW SBELOW DREG))

include MAXPERM MAXPERM' UNCHANGED INJ INCR SEP in
theorem match_stacks_extcall :
    ∀ stk stk' bound,
    match_stacks prog F1 m1 m1' stk stk' bound →
    bound ≤ Mem.nextblock m1' →
    match_stacks prog F2 m2 m2' stk stk' bound := by
  intro stk stk' bound H
  refine match_stacks.rec
    (motive_1 := fun stk stk' bound _ =>
      bound ≤ Mem.nextblock m1' → match_stacks prog F2 m2 m2' stk stk' bound)
    (motive_2 := fun stk stk' f' ctx sp' rs' _ =>
      sp' < Mem.nextblock m1' → match_stacks_inside prog F2 m2 m2' stk stk' f' ctx sp' rs')
    ?_ ?_ ?_ ?_ ?_ H
  extcall_cases

include MAXPERM MAXPERM' UNCHANGED INJ INCR SEP in
theorem match_stacks_inside_extcall :
    ∀ stk stk' f' ctx sp' rs',
    match_stacks_inside prog F1 m1 m1' stk stk' f' ctx sp' rs' →
    sp' < Mem.nextblock m1' →
    match_stacks_inside prog F2 m2 m2' stk stk' f' ctx sp' rs' := by
  intro stk stk' f' ctx sp' rs' H
  refine match_stacks_inside.rec
    (motive_1 := fun stk stk' bound _ =>
      bound ≤ Mem.nextblock m1' → match_stacks prog F2 m2 m2' stk stk' bound)
    (motive_2 := fun stk stk' f' ctx sp' rs' _ =>
      sp' < Mem.nextblock m1' → match_stacks_inside prog F2 m2 m2' stk stk' f' ctx sp' rs')
    ?_ ?_ ?_ ?_ ?_ H
  extcall_cases

end EXTCALL

/-! Change of context corresponding to an inlined tailcall -/

theorem align_unchanged :
    ∀ n amount, amount > 0 → (amount ∣ n) → align n amount = n := by
  intro n amount hamount hdvd
  unfold align zdiv
  have heq : n + amount - 1 = n + (amount - 1) := by omega
  rw [heq, Int.add_fdiv_of_dvd_left hdvd]
  have hsmall : (amount - 1).fdiv amount = 0 := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hamount)]
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [hsmall]
  simp only [_root_.Int.add_zero]
  exact Int.fdiv_mul_cancel hdvd

theorem match_stacks_inside_inlined_tailcall :
    ∀ fenv F m m' stk stk' f' ctx sp' rs' ctx' f,
    match_stacks_inside prog F m m' stk stk' f' ctx sp' rs' →
    context_below ctx ctx' →
    context_stack_tailcall ctx f ctx' →
    ctx'.retinfo = ctx.retinfo →
    range_private F m m' sp' ctx.dstk f'.fn_stacksize →
    tr_funbody fenv f'.fn_stacksize ctx' f f'.fn_code →
    match_stacks_inside prog F m m' stk stk' f' ctx' sp' rs' := by
  intro fenv F m m' stk stk' f' ctx sp' rs' ctx' f H H0 H1 H2 H3 H4
  cases H with
  | match_stacks_inside_base MS RET DSTK =>
      refine .match_stacks_inside_base MS (by rw [H2]; exact RET) ?_
      rw [H1, DSTK]
      exact align_unchanged 0 _ (min_alignment_pos f.fn_stacksize) (Int.dvd_zero _)
  | match_stacks_inside_inlined MS COMPAT FB AG SP PAD RES RET BELOW SBELOW DREG =>
      have hdstk : ctx.dstk ≤ ctx'.dstk := by rw [H1]; exact align_le _ _ (min_alignment_pos _)
      have hnextBound : ctx'.dstk ≤ f'.fn_stacksize := by cases H4; omega
      refine .match_stacks_inside_inlined MS COMPAT FB AG SP ?_ RES (by rw [H2]; exact RET) ?_ ?_
        DREG
      · intro ofs hofs
        by_cases hlt : ofs < ctx.dstk
        · exact PAD ofs ⟨hofs.1, hlt⟩
        · exact H3 ofs ⟨by omega, by omega⟩
      · unfold context_below at *
        exact Nat.le_trans BELOW (Nat.le_trans (Nat.le_add_right ctx.dreg ctx.mreg) H0)
      · unfold context_stack_call at *
        exact ⟨SBELOW.1, Int.le_trans SBELOW.2 hdstk⟩

/-! ## Relating states -/

-- Lean: the analysis `inlining_analysis` (argument of `funenv_program`) and the source program
-- are explicit parameters (Rocq: the section's `prog`). `DREG` (Lean-only, P3): positivity of
-- the register shift of the current context (of the caller's context in
-- `match_call_regular_states`).
inductive match_states (inlining_analysis : program → inlining_info) (prog : program) :
    RTL.state → RTL.state → Prop where
  | match_regular_states {stk f sp pc rs m stk' f' sp' rs' m' F fenv ctx}
        (MS : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
        (COMPAT : fenv_compat prog fenv)
        (FB : tr_funbody fenv f'.fn_stacksize ctx f f'.fn_code)
        (AG : agree_regs F ctx rs rs')
        (SP : F sp = some (sp', ctx.dstk))
        (MINJ : Mem.inject F m m')
        (VB : Mem.valid_block m' sp')
        (PRIV : range_private F m m' sp' (ctx.dstk + ctx.mstk) f'.fn_stacksize)
        (SSZ1 : 0 ≤ f'.fn_stacksize ∧ f'.fn_stacksize < Ptrofs.max_unsigned)
        (SSZ2 : ∀ ofs, Mem.perm m' sp' ofs Memtype.perm_kind.Max Memtype.permission.Nonempty → 0 ≤ ofs ∧ ofs ≤ f'.fn_stacksize)
        (DREG : 0 < ctx.dreg) :
      match_states inlining_analysis prog (.State stk f (.Vptr sp Ptrofs.zero) pc rs m)
                   (.State stk' f' (.Vptr sp' Ptrofs.zero) (spc ctx pc) rs' m')
  | match_call_states {stk fd args m stk' fd' args' m' cunit F}
        (MS : match_stacks prog F m m' stk stk' (Mem.nextblock m'))
        (LINK : linkorder cunit prog)
        (FD : transf_fundef (funenv_program inlining_analysis cunit) fd = Errors.OK fd')
        (VINJ : Values.Val.inject_list F args args')
        (MINJ : Mem.inject F m m') :
      match_states inlining_analysis prog (.Callstate stk fd args m)
                   (.Callstate stk' fd' args' m')
  | match_call_regular_states {stk f vargs m stk' f' sp' rs' m' F fenv ctx ctx' pc' pc1' rargs}
        (MS : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
        (COMPAT : fenv_compat prog fenv)
        (FB : tr_funbody fenv f'.fn_stacksize ctx f f'.fn_code)
        (BELOW : context_below ctx' ctx)
        (NOP : (f'.fn_code ! pc') = some (.Inop pc1'))
        (MOVES : tr_moves f'.fn_code pc1' (sregs ctx' rargs) (sregs ctx f.fn_params)
                   (spc ctx f.fn_entrypoint))
        (VINJ : list_forall2 (val_reg_charact F ctx' rs') vargs rargs)
        (MINJ : Mem.inject F m m')
        (VB : Mem.valid_block m' sp')
        (PRIV : range_private F m m' sp' ctx.dstk f'.fn_stacksize)
        (SSZ1 : 0 ≤ f'.fn_stacksize ∧ f'.fn_stacksize < Ptrofs.max_unsigned)
        (SSZ2 : ∀ ofs, Mem.perm m' sp' ofs Memtype.perm_kind.Max Memtype.permission.Nonempty → 0 ≤ ofs ∧ ofs ≤ f'.fn_stacksize)
        (DREG : 0 < ctx'.dreg) :
      match_states inlining_analysis prog (.Callstate stk (.Internal f) vargs m)
                   (.State stk' f' (.Vptr sp' Ptrofs.zero) pc' rs' m')
  | match_return_states {stk v m stk' v' m' F}
        (MS : match_stacks prog F m m' stk stk' (Mem.nextblock m'))
        (VINJ : Values.Val.inject F v v')
        (MINJ : Mem.inject F m m') :
      match_states inlining_analysis prog (.Returnstate stk v m)
                   (.Returnstate stk' v' m')
  | match_return_regular_states {stk v m stk' f' sp' rs' m' F ctx pc' or rinfo}
        (MS : match_stacks_inside prog F m m' stk stk' f' ctx sp' rs')
        (RET : ctx.retinfo = some rinfo)
        (AT : (f'.fn_code ! pc') = some (inline_return ctx or rinfo))
        (VINJ : match or with | none => v = .Vundef | some r => Values.Val.inject F v rs'#(sreg ctx r))
        (MINJ : Mem.inject F m m')
        (VB : Mem.valid_block m' sp')
        (PRIV : range_private F m m' sp' ctx.dstk f'.fn_stacksize)
        (SSZ1 : 0 ≤ f'.fn_stacksize ∧ f'.fn_stacksize < Ptrofs.max_unsigned)
        (SSZ2 : ∀ ofs, Mem.perm m' sp' ofs Memtype.perm_kind.Max Memtype.permission.Nonempty → 0 ≤ ofs ∧ ofs ≤ f'.fn_stacksize) :
      match_states inlining_analysis prog (.Returnstate stk v m)
                   (.State stk' f' (.Vptr sp' Ptrofs.zero) pc' rs' m')

/-! ## Forward simulation -/

def measure (S : RTL.state) : Nat :=
  match S with
  | .State _ _ _ _ _ _ => 1
  | .Callstate _ _ _ _ => 0
  | .Returnstate _ _ _ => 0

theorem tr_funbody_inv :
    ∀ fenv sz cts f c pc i,
    tr_funbody fenv sz cts f c → (f.fn_code ! pc) = some i → tr_instr fenv sz cts pc i c := by
  intro fenv sz cts f c pc i H H0
  cases H with
  | tr_funbody_intro _ hall _ _ _ _ => exact hall pc i H0

-- Lean: the conclusion of `step_simulation` for one step (Rocq: the goal of each case of its
-- proof, which the port splits into one lemma per case below).
private def step_sim_goal (ia : program → inlining_info) (p tp : program) (S : ExtSpec)
    (S1 : RTL.state) (t : Events.trace) (S2 S1' : RTL.state) : Prop :=
  (∃ S2', Smallstep.plus (step S) (Genv.globalenv tp) S1' t S2' ∧ match_states ia p S2 S2')
  ∨ (measure S2 < measure S1 ∧ t = E0 ∧ match_states ia p S2 S1')

-- Lean: the regular-state case of `step_simulation` for `Inop` (Rocq: case `nop`).
private theorem step_sim_nop {s f sp pc rs m pc' S1'}
    (H : (f.fn_code ! pc) = some (.Inop pc'))
    (MS : match_states inlining_analysis prog (.State s f sp pc rs m) S1') :
    step_sim_goal inlining_analysis prog tprog S (.State s f sp pc rs m) E0 (.State s f sp pc' rs m) S1' := by
  cases MS with
  | match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG =>
      have TR := tr_funbody_inv _ _ _ _ _ _ _ FB H
      cases TR with
      | tr_nop hcode =>
          exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.exec_Inop _ _ _ _ _ _ _ hcode),
            .match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG⟩

-- Lean: case `op` of `step_simulation`.
include TRANSF in
private theorem step_sim_op {s f sp pc rs m op args res pc' v S1'}
    (H : (f.fn_code ! pc) = some (.Iop op args res pc'))
    (H0 : Op.eval_operation ge sp op rs##args m = some v)
    (MS : match_states inlining_analysis prog (.State s f sp pc rs m) S1') :
    step_sim_goal inlining_analysis prog tprog S (.State s f sp pc rs m) E0 (.State s f sp pc' (rs#res <- v) m) S1' := by
  cases MS with
  | match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG =>
      rename_i sp0 stk' f' sp' rs' m' F fenv ctx
      have TR := tr_funbody_inv _ _ _ _ _ _ _ FB H
      cases TR with
      | tr_op hres hcode =>
          obtain ⟨v', A, B⟩ := Op.eval_operation_inject
            (match_stacks_inside_globals _ _ _ _ _ _ _ _ _ MS) SP op _ _ v _ _
            (agree_val_regs _ _ _ _ args AG) MINJ H0
          have A' : Op.eval_operation tge (.Vptr sp' Ptrofs.zero) (sop ctx op) rs'##(sregs ctx args) m' = some v' := by
            rw [Op.eval_operation_preserved (symbols_preserved TRANSF)]; exact A
          exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.exec_Iop _ _ _ _ _ _ _ _ _ _ _ hcode A'),
            .match_regular_states (match_stacks_inside_set_reg _ _ _ _ _ _ _ _ _ _ _ MS) COMPAT FB
              (agree_set_reg _ _ _ _ _ _ _ DREG AG B hres) SP MINJ VB PRIV SSZ1 SSZ2 DREG⟩

-- Lean: case `load` of `step_simulation`.
include TRANSF in
private theorem step_sim_load {s f sp pc rs m chunk addr args dst pc' a v S1'}
    (H : (f.fn_code ! pc) = some (.Iload chunk addr args dst pc'))
    (H0 : Op.eval_addressing ge sp addr rs##args = some a)
    (H1 : Mem.loadv chunk m a = some v)
    (MS : match_states inlining_analysis prog (.State s f sp pc rs m) S1') :
    step_sim_goal inlining_analysis prog tprog S (.State s f sp pc rs m) E0 (.State s f sp pc' (rs#dst <- v) m) S1' := by
  cases MS with
  | match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG =>
      rename_i sp0 stk' f' sp' rs' m' F fenv ctx
      have TR := tr_funbody_inv _ _ _ _ _ _ _ FB H
      cases TR with
      | tr_load hres hcode =>
          obtain ⟨a', P, Q⟩ := Op.eval_addressing_inject
            (match_stacks_inside_globals _ _ _ _ _ _ _ _ _ MS) SP addr _ _ a
            (agree_val_regs _ _ _ _ args AG) H0
          obtain ⟨v', U, V⟩ := Mem.loadv_inject _ _ _ _ _ _ _ MINJ H1 Q
          have P' : Op.eval_addressing tge (.Vptr sp' Ptrofs.zero) (saddr ctx addr) rs'##(sregs ctx args) = some a' := by
            rw [Op.eval_addressing_preserved (symbols_preserved TRANSF)]; exact P
          exact .inl ⟨_, Smallstep.plus_one _ _ _ _
              (.exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _ hcode P' U),
            .match_regular_states (match_stacks_inside_set_reg _ _ _ _ _ _ _ _ _ _ _ MS) COMPAT FB
              (agree_set_reg _ _ _ _ _ _ _ DREG AG V hres) SP MINJ VB PRIV SSZ1 SSZ2 DREG⟩

-- Lean: case `store` of `step_simulation`.
include TRANSF in
private theorem step_sim_store {s f sp pc rs m chunk addr args src pc' a m1 S1'}
    (H : (f.fn_code ! pc) = some (.Istore chunk addr args src pc'))
    (H0 : Op.eval_addressing ge sp addr rs##args = some a)
    (H1 : Mem.storev chunk m a rs#src = some m1)
    (MS : match_states inlining_analysis prog (.State s f sp pc rs m) S1') :
    step_sim_goal inlining_analysis prog tprog S (.State s f sp pc rs m) E0 (.State s f sp pc' rs m1) S1' := by
  cases MS with
  | match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG =>
      rename_i sp0 stk' f' sp' rs' m' F fenv ctx
      have TR := tr_funbody_inv _ _ _ _ _ _ _ FB H
      cases TR with
      | tr_store hcode =>
          obtain ⟨a', P, Q⟩ := Op.eval_addressing_inject
            (match_stacks_inside_globals _ _ _ _ _ _ _ _ _ MS) SP addr _ _ a
            (agree_val_regs _ _ _ _ args AG) H0
          obtain ⟨m1', U, V⟩ := Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ MINJ H1 Q
            (agree_val_reg _ _ _ _ src AG)
          have P' : Op.eval_addressing tge (.Vptr sp' Ptrofs.zero) (saddr ctx addr) rs'##(sregs ctx args) = some a' := by
            rw [Op.eval_addressing_preserved (symbols_preserved TRANSF)]; exact P
          refine .inl ⟨_, Smallstep.plus_one _ _ _ _
              (.exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _ hcode P' U), ?_⟩
          cases a with
          | Vptr b ofs =>
              cases a' with
              | Vptr b' ofs' =>
                  simp only [Mem.storev] at H1 U
                  exact .match_regular_states
                    (match_stacks_inside_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MS H1 U)
                    COMPAT FB AG SP V (Mem.store_valid_block_1 U _ VB)
                    (range_private_invariant _ _ _ _ _ _ _ _ _ PRIV
                      (fun b0 delta ofs0 h hp _ => ⟨h, Mem.perm_store_2 H1 _ _ _ _ hp⟩)
                      (fun ofs0 hp => Mem.perm_store_1 U _ _ _ _ hp))
                    SSZ1 (fun ofs0 hp => SSZ2 ofs0 (Mem.perm_store_2 U _ _ _ _ hp)) DREG
              | _ => simp [Mem.storev] at U
          | _ => simp [Mem.storev] at H1

-- Lean: case `cond` of `step_simulation`.
private theorem step_sim_cond {s f sp pc rs m cond args ifso ifnot b pc' S1'}
    (H : (f.fn_code ! pc) = some (.Icond cond args ifso ifnot))
    (H0 : Op.eval_condition cond rs##args m = some b)
    (H1 : pc' = if b then ifso else ifnot)
    (MS : match_states inlining_analysis prog (.State s f sp pc rs m) S1') :
    step_sim_goal inlining_analysis prog tprog S (.State s f sp pc rs m) E0 (.State s f sp pc' rs m) S1' := by
  cases MS with
  | match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG =>
      have TR := tr_funbody_inv _ _ _ _ _ _ _ FB H
      cases TR with
      | tr_cond hcode =>
          have C := Op.eval_condition_inject cond _ _ b _ _ (agree_val_regs _ _ _ _ args AG) MINJ H0
          subst H1
          cases b
          · exact .inl ⟨_, Smallstep.plus_one _ _ _ _
              (.exec_Icond _ _ _ _ _ _ _ _ _ _ _ _ hcode C rfl),
              .match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG⟩
          · exact .inl ⟨_, Smallstep.plus_one _ _ _ _
              (.exec_Icond _ _ _ _ _ _ _ _ _ _ _ _ hcode C rfl),
              .match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG⟩

-- Lean: case `jumptable` of `step_simulation`.
private theorem step_sim_jumptable {s f sp pc rs m arg tbl n pc' S1'}
    (H : (f.fn_code ! pc) = some (.Ijumptable arg tbl))
    (H0 : rs#arg = .Vint n)
    (H1 : list_nth_z tbl (Int.unsigned n) = some pc')
    (MS : match_states inlining_analysis prog (.State s f sp pc rs m) S1') :
    step_sim_goal inlining_analysis prog tprog S (.State s f sp pc rs m) E0 (.State s f sp pc' rs m) S1' := by
  cases MS with
  | match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG =>
      rename_i sp0 stk' f' sp' rs' m' F fenv ctx
      have TR := tr_funbody_inv _ _ _ _ _ _ _ FB H
      cases TR with
      | tr_jumptable hcode =>
          have INJ := agree_val_reg _ _ _ _ arg AG
          rw [H0] at INJ
          have E : rs'#(sreg ctx arg) = .Vint n := by
            generalize rs'#(sreg ctx arg) = tv at INJ
            cases INJ; rfl
          exact .inl ⟨_, Smallstep.plus_one _ _ _ _
              (.exec_Ijumptable _ _ _ _ _ _ _ _ _ _ hcode E
                (by rw [list_nth_z_map, H1]; rfl)),
            .match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG⟩

-- Lean: case `call` of `step_simulation`.
include TRANSF in
private theorem step_sim_call {s f sp pc rs m sig ros args res pc' fd S1'}
    (H : (f.fn_code ! pc) = some (.Icall sig ros args res pc'))
    (H0 : find_function ge ros rs = some fd)
    (H1 : funsig fd = sig)
    (MS : match_states inlining_analysis prog (.State s f sp pc rs m) S1') :
    step_sim_goal inlining_analysis prog tprog S (.State s f sp pc rs m) E0
      (.Callstate (.Stackframe res f sp pc' rs :: s) fd rs##args m) S1' := by
  cases MS with
  | match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG =>
      rename_i sp0 stk' f' sp' rs' m' F fenv ctx
      obtain ⟨bound, G⟩ := match_stacks_inside_globalenvs _ _ _ _ _ _ _ _ _ MS
      obtain ⟨cu, fd', A, B, C⟩ := find_function_agree TRANSF _ _ _ _ _ _ _ H0 AG G
      have TR := tr_funbody_inv _ _ _ _ _ _ _ FB H
      cases TR with
      | tr_call hres hcode =>
          -- not inlined
          exact .inl ⟨_, Smallstep.plus_one _ _ _ _
              (.exec_Icall _ _ _ _ _ _ _ _ _ _ _ _ hcode A
                ((sig_function_translated _ _ _ B).trans H1)),
            .match_call_states
              (.match_stacks_cons MS COMPAT FB AG SP PRIV SSZ1 SSZ2 hres VB DREG) C B
              (agree_val_regs _ _ _ _ args AG) MINJ⟩
      | @tr_call_inlined _ _ _ id _ _ _ _ f0 pc1 ctx' hres hfenv hcode MOVES FB' RET BELOW SBELOW =>
          -- inlined
          have EQ := find_inlined_function _ _ _ _ _ COMPAT H0 hfenv
          subst EQ
          have hctx' : ctx'.dstk + ctx'.mstk ≤ f'.fn_stacksize ∧ ctx'.mstk ≥ 0 := by
            cases FB' with
            | tr_funbody_intro _ _ hm _ _ hle =>
                exact ⟨hle, by rw [hm]; exact Int.le_max_right _ _⟩
          obtain ⟨hc1, hc2⟩ := hctx'
          have hs := SBELOW.2
          exact .inr ⟨Nat.zero_lt_one, rfl, .match_call_regular_states
            (.match_stacks_inside_inlined MS COMPAT FB AG SP
              (fun ofs h => PRIV ofs ⟨h.1, by have := h.2; omega⟩) hres RET BELOW SBELOW DREG)
            COMPAT FB' BELOW hcode MOVES (agree_val_regs_gen _ _ _ _ args AG) MINJ VB
            (fun ofs h => PRIV ofs ⟨by have := h.1; omega, h.2⟩) SSZ1 SSZ2 DREG⟩

-- Lean: `ctx.mstk` for a function body (Rocq: `inv FB` in the cases below).
private theorem tr_funbody_mstk {fenv sz ctx f c} (FB : tr_funbody fenv sz ctx f c) :
    ctx.mstk = max f.fn_stacksize 0 := by
  cases FB with
  | tr_funbody_intro _ _ h _ _ _ => exact h

-- Lean: freeing the target stack block at a `tailcall` or a `return` that is not inlined (Rocq:
-- inline in both cases of `step_simulation`).
private theorem free_target_frame {fenv F m m' stk stk' ctx sp sp' m1} {f f' : function}
    (MS0 : match_stacks prog F m m' stk stk' sp')
    (FB : tr_funbody fenv f'.fn_stacksize ctx f f'.fn_code)
    (SP : F sp = some (sp', ctx.dstk)) (DSTK : ctx.dstk = 0)
    (MINJ : Mem.inject F m m') (VB : Mem.valid_block m' sp')
    (PRIV : range_private F m m' sp' (ctx.dstk + ctx.mstk) f'.fn_stacksize)
    (H : Mem.free m sp 0 f.fn_stacksize = some m1) :
    ∃ m1', Mem.free m' sp' 0 f'.fn_stacksize = some m1'
      ∧ match_stacks prog F m1 m1' stk stk' (Mem.nextblock m1')
      ∧ Mem.inject F m1 m1' := by
  have hmstk := tr_funbody_mstk FB
  have PRIV' := range_private_free_left _ _ _ _ _ _ _ _ _ (by rw [← hmstk]; exact PRIV) H SP MINJ
  rw [DSTK] at PRIV' SP PRIV
  obtain ⟨m1', FREE⟩ := Mem.range_perm_free m' sp' 0 f'.fn_stacksize (by
    intro ofs hofs
    by_cases z : ofs < f.fn_stacksize
    · have := Mem.perm_inject _ _ _ _ _ _ ofs _ _ SP MINJ (Mem.free_range_perm H ofs ⟨hofs.1, z⟩)
      rwa [_root_.Int.add_zero] at this
    · refine range_private_perms _ _ _ _ _ _ PRIV ofs ⟨?_, hofs.2⟩
      rw [hmstk]
      have := Int.max_def f.fn_stacksize 0
      split at this <;> omega)
  refine ⟨m1', FREE, ?_, ?_⟩
  · refine match_stacks_bound F m1 m1' _ _ sp' _ ?_
      (by rw [Mem.nextblock_free FREE]; exact Nat.le_of_lt VB)
    exact match_stacks_invariant F m m' F m1 m1' (Values.inject_incr_refl F) _ _ _ MS0
      (fun _ _ _ h _ => h)
      (fun _ _ _ _ _ _ hp => Mem.perm_free_3 H _ _ _ _ hp)
      (fun _ _ hb hp => Mem.perm_free_1 FREE _ _ _ _ (.inl (Nat.ne_of_lt hb)) hp)
      (fun _ _ _ _ _ hp => Mem.perm_free_3 FREE _ _ _ _ hp)
  · refine Mem.free_right_inject _ _ _ _ _ _ _ (Mem.free_left_inject _ _ _ _ _ _ _ MINJ H) FREE ?_
    -- show that no valid location points into the stack block being freed
    intro b1 delta ofs k p hb hp hr
    obtain ⟨_, Q⟩ := PRIV' (ofs + delta) hr
    apply Q b1 delta hb
    rw [show ofs + delta - delta = ofs by omega]
    exact Mem.perm_max _ _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ hp (.perm_any_N _))

-- Lean: case `tailcall` of `step_simulation`.
include TRANSF in
private theorem step_sim_tailcall {s f stk pc rs m sig ros args fd m' S1'}
    (H : (f.fn_code ! pc) = some (.Itailcall sig ros args))
    (H0 : find_function ge ros rs = some fd)
    (H1 : funsig fd = sig)
    (H2 : Mem.free m stk 0 f.fn_stacksize = some m')
    (MS : match_states inlining_analysis prog (.State s f (.Vptr stk Ptrofs.zero) pc rs m) S1') :
    step_sim_goal inlining_analysis prog tprog S (.State s f (.Vptr stk Ptrofs.zero) pc rs m) E0
      (.Callstate s fd rs##args m') S1' := by
  cases MS with
  | match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG =>
      obtain ⟨bound, G⟩ := match_stacks_inside_globalenvs _ _ _ _ _ _ _ _ _ MS
      obtain ⟨cu, fd', A, B, C⟩ := find_function_agree TRANSF _ _ _ _ _ _ _ H0 AG G
      have PRIV' := range_private_free_left _ _ _ _ _ _ _ _ _
        (by rw [← tr_funbody_mstk FB]; exact PRIV) H2 SP MINJ
      have MS1 := match_stacks_inside_invariant _ _ _ _ _ _ (Values.inject_incr_refl _)
        _ _ _ _ _ _ MS _ (fun _ _ => rfl) (fun _ _ _ h _ => h)
        (fun _ _ _ _ _ _ hp => Mem.perm_free_3 H2 _ _ _ _ hp)
        (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
      have TR := tr_funbody_inv _ _ _ _ _ _ _ FB H
      cases TR with
      | tr_tailcall hcode RET =>
          -- within the original function
          cases MS with
          | match_stacks_inside_inlined _ _ _ _ _ _ _ RET' => rw [RET] at RET'; cases RET'
          | match_stacks_inside_base MS0 _ DSTK =>
              obtain ⟨m1', FREE, MS2, MINJ2⟩ := free_target_frame MS0 FB SP DSTK MINJ VB PRIV H2
              exact .inl ⟨_, Smallstep.plus_one _ _ _ _
                  (.exec_Itailcall _ _ _ _ _ _ _ _ _ _ _ hcode A
                    ((sig_function_translated _ _ _ B).trans H1) FREE),
                .match_call_states MS2 C B (agree_val_regs _ _ _ _ args AG) MINJ2⟩
      | tr_tailcall_call hcode RET =>
          -- turned into a call
          exact .inl ⟨_, Smallstep.plus_one _ _ _ _
              (.exec_Icall _ _ _ _ _ _ _ _ _ _ _ _ hcode A
                ((sig_function_translated _ _ _ B).trans H1)),
            .match_call_states (.match_stacks_untailcall MS1 PRIV' SSZ1 SSZ2 RET VB) C B
              (agree_val_regs _ _ _ _ args AG) (Mem.free_left_inject _ _ _ _ _ _ _ MINJ H2)⟩
      | @tr_tailcall_inlined _ _ _ id _ _ f0 pc1 ctx' hfenv hcode MOVES FB' RET BELOW SBELOW =>
          -- inlined
          have EQ := find_inlined_function _ _ _ _ _ COMPAT H0 hfenv
          subst EQ
          have hle : ∀ c : context, context_stack_tailcall c f0 ctx' → c.dstk ≤ ctx'.dstk := by
            intro c h
            unfold context_stack_tailcall at h
            rw [h]
            exact align_le _ _ (min_alignment_pos _)
          have hle' := hle _ SBELOW
          exact .inr ⟨Nat.zero_lt_one, rfl, .match_call_regular_states
            (match_stacks_inside_inlined_tailcall _ _ _ _ _ _ _ _ _ _ _ _ MS1 BELOW SBELOW RET
              PRIV' FB')
            COMPAT FB' BELOW hcode MOVES (agree_val_regs_gen _ _ _ _ args AG)
            (Mem.free_left_inject _ _ _ _ _ _ _ MINJ H2) VB
            (fun ofs h => PRIV' ofs ⟨by have := h.1; omega, h.2⟩) SSZ1 SSZ2 DREG⟩

-- Lean: `symbols_inject` between `ge` and `tge` (Rocq: `match_globalenvs_preserves_globals`, then
-- `external_call_symbols_preserved` with `senv_preserved`, in the `builtin` and `external
-- function` cases).
include TRANSF in
private theorem match_globalenvs_symbols_inject {F : meminj} {bound : block}
    (MG : match_globalenvs prog F bound) :
    symbols_inject F (Genv.to_senv ge) (Genv.to_senv tge) := by
  obtain ⟨hfind, hpub, hvol⟩ := senv_preserved TRANSF
  refine ⟨hpub, ?_, ?_, ?_⟩
  · intro id b1 b2 delta hF hs
    have hd := MG.DOMAIN b1 (MG.SYMBOLS id b1 hs)
    rw [hF] at hd
    cases hd
    exact ⟨rfl, by rw [hfind]; exact hs⟩
  · intro id b1 _ hs
    exact ⟨b1, MG.DOMAIN b1 (MG.SYMBOLS id b1 hs), by rw [hfind]; exact hs⟩
  · intro b1 b2 delta hF
    rw [hvol]
    show Genv.block_is_volatile ge b2 = Genv.block_is_volatile ge b1
    by_cases h1 : b1 < bound
    · have hd := MG.DOMAIN b1 h1
      rw [hF] at hd
      cases hd
      rfl
    · by_cases h2 : b2 < bound
      · exact absurd (by rw [MG.IMAGE b1 b2 delta hF h2]; exact h2) h1
      · have hnovol : ∀ b, ¬ b < bound → Genv.block_is_volatile ge b = false := by
          intro b hn
          unfold Genv.block_is_volatile
          cases hv : Genv.find_var_info ge b with
          | none => rfl
          | some gv => exact absurd (MG.VARINFOS b gv hv) hn
        rw [hnovol b1 h1, hnovol b2 h2]

-- Lean: case `builtin` of `step_simulation`.
include TRANSF hS in
private theorem step_sim_builtin {s f sp pc rs m ef args res pc' vargs t vres m' S1'}
    (H : (f.fn_code ! pc) = some (.Ibuiltin ef args res pc'))
    (H0 : eval_builtin_args (Genv.to_senv ge) (fun r => rs#r) sp m args vargs)
    (H1 : external_call S ef ge vargs m t vres m')
    (MS : match_states inlining_analysis prog (.State s f sp pc rs m) S1') :
    step_sim_goal inlining_analysis prog tprog S (.State s f sp pc rs m) t
      (.State s f sp pc' (regmap_setres res vres rs) m') S1' := by
  cases MS with
  | match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG =>
      have TR := tr_funbody_inv _ _ _ _ _ _ _ FB H
      cases TR with
      | tr_builtin hres hcode =>
          obtain ⟨bound, MG⟩ := match_stacks_inside_globalenvs _ _ _ _ _ _ _ _ _ MS
          obtain ⟨vargs', P, Q⟩ := tr_builtin_args TRANSF _ _ _ _ _ _ _ _ _ MG AG SP MINJ _ _ H0
          obtain ⟨F1, v1, m1', A, B, C, _, E, J, K⟩ := external_call_mem_inject_gen_props S hS ef
            _ _ _ _ _ _ _ _ _ _ (match_globalenvs_symbols_inject TRANSF MG) H1 MINJ Q
          have MAXPERM : ∀ b ofs p, Mem.valid_block m b →
              Mem.perm m' b ofs Memtype.perm_kind.Max p → Mem.perm m b ofs Memtype.perm_kind.Max p :=
            fun b ofs p hv hp => external_call_max_perm_props S hS ef _ _ _ _ _ _ b ofs p H1 hv hp
          refine .inl ⟨_, Smallstep.plus_one _ _ _ _
              (.exec_Ibuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcode P A), ?_⟩
          refine .match_regular_states
            (match_stacks_inside_set_res _ _ _ _ _ _ _ _ _ res v1
              (match_stacks_inside_extcall _ _ _ _ _ _ MAXPERM
                (fun b ofs p hv hp => external_call_max_perm_props S hS ef _ _ _ _ _ _ b ofs p A hv hp)
                E MINJ J K _ _ _ _ _ _ MS VB))
            COMPAT FB ?_ (J _ _ _ SP) C
            (external_call_valid_block_props S hS ef _ _ _ _ _ _ _ A VB)
            (range_private_extcall _ _ _ _ _ _ _ _ _ PRIV MAXPERM E MINJ J K VB)
            SSZ1
            (fun ofs hp => SSZ2 ofs
              (external_call_max_perm_props S hS ef _ _ _ _ _ _ _ _ _ A VB hp)) DREG
          cases res with
          | BR r => exact agree_set_reg _ _ _ _ _ _ _ DREG (agree_regs_incr _ _ _ _ _ AG J) B hres
          | BR_none => exact agree_regs_incr _ _ _ _ _ AG J
          | BR_splitlong _ _ => exact agree_regs_incr _ _ _ _ _ AG J

-- Lean: case `return` of `step_simulation`.
private theorem step_sim_return {s f stk pc rs m or m' S1'}
    (H : (f.fn_code ! pc) = some (.Ireturn or))
    (H0 : Mem.free m stk 0 f.fn_stacksize = some m')
    (MS : match_states inlining_analysis prog (.State s f (.Vptr stk Ptrofs.zero) pc rs m) S1') :
    step_sim_goal inlining_analysis prog tprog S (.State s f (.Vptr stk Ptrofs.zero) pc rs m) E0
      (.Returnstate s (regmap_optget or .Vundef rs) m') S1' := by
  cases MS with
  | match_regular_states MS COMPAT FB AG SP MINJ VB PRIV SSZ1 SSZ2 DREG =>
      have TR := tr_funbody_inv _ _ _ _ _ _ _ FB H
      cases TR with
      | tr_return hcode RET =>
          -- not inlined
          cases MS with
          | match_stacks_inside_inlined _ _ _ _ _ _ _ RET' => rw [RET] at RET'; cases RET'
          | match_stacks_inside_base MS0 _ DSTK =>
              obtain ⟨m1', FREE, MS1, MINJ1⟩ := free_target_frame MS0 FB SP DSTK MINJ VB PRIV H0
              refine .inl ⟨_, Smallstep.plus_one _ _ _ _
                  (.exec_Ireturn _ _ _ _ _ _ _ _ hcode FREE), .match_return_states MS1 ?_ MINJ1⟩
              cases or with
              | none => exact .val_inject_undef _
              | some r => exact agree_val_reg _ _ _ _ r AG
      | tr_return_inlined hcode RET =>
          -- inlined
          refine .inr ⟨Nat.zero_lt_one, rfl, .match_return_regular_states
            (match_stacks_inside_invariant _ _ _ _ _ _ (Values.inject_incr_refl _)
              _ _ _ _ _ _ MS _ (fun _ _ => rfl) (fun _ _ _ h _ => h)
              (fun _ _ _ _ _ _ hp => Mem.perm_free_3 H0 _ _ _ _ hp)
              (fun _ _ _ h => h) (fun _ _ _ _ _ h => h))
            RET hcode ?_ (Mem.free_left_inject _ _ _ _ _ _ _ MINJ H0) VB
            (range_private_free_left _ _ _ _ _ _ _ _ _
              (by rw [← tr_funbody_mstk FB]; exact PRIV) H0 SP MINJ) SSZ1 SSZ2⟩
          cases or with
          | none => rfl
          | some r => exact agree_val_reg _ _ _ _ r AG

-- Lean: case `internal function` of `step_simulation` (Rocq: cases `internal function, not
-- inlined` and `internal function, inlined`).
private theorem step_sim_internal_function {s f args m m' stk S1'}
    (H : Values.Val.has_argtype_list args f.fn_sig.sig_args)
    (H0 : Mem.alloc m 0 f.fn_stacksize = (m', stk))
    (MS : match_states inlining_analysis prog (.Callstate s (.Internal f) args m) S1') :
    step_sim_goal inlining_analysis prog tprog S (.Callstate s (.Internal f) args m) E0
      (.State s f (.Vptr stk Ptrofs.zero) f.fn_entrypoint (init_regs args f.fn_params) m') S1' := by
  cases MS with
  | match_call_states MS0 LINK FD VINJ MINJ =>
      -- internal function, not inlined
      rename_i stk' fd' args' m'0 cunit F
      obtain ⟨f', TR1, EQ⟩ : ∃ f', tr_function cunit f f' ∧ fd' = .Internal f' := by
        simp only [transf_fundef, AST.transf_partial_fundef] at FD
        cases ht : transf_function (funenv_program inlining_analysis cunit) f with
        | Error msg => simp [ht, Errors.bind] at FD
        | OK tf =>
            simp only [ht, Errors.bind] at FD
            cases FD
            exact ⟨tf, transf_function_spec inlining_analysis cunit f tf ht, rfl⟩
      subst EQ
      have TR := tr_function_linkorder _ _ _ _ LINK TR1
      cases TR with
      | @tr_function_intro fenv _ _ ctx DREG COMPAT FB DSTK RET SIG PARAMS ENTRY SSZ =>
          have hmstk := tr_funbody_mstk FB
          have hfb : (∀ r, r ∈ f.fn_params → r ≤ ctx.mreg) ∧ ctx.dstk + ctx.mstk ≤ f'.fn_stacksize := by
            cases FB with
            | tr_funbody_intro hp _ _ _ _ hle => exact ⟨hp, hle⟩
          obtain ⟨hparams, hle⟩ := hfb
          have hsz : f.fn_stacksize ≤ f'.fn_stacksize := by
            have := Int.le_max_left f.fn_stacksize 0
            omega
          obtain ⟨F', m1', sp', A, B, C, D, E⟩ :=
            Mem.alloc_parallel_inject _ _ _ _ _ _ _ 0 f'.fn_stacksize MINJ H0 (Int.le_refl 0) hsz
          have SP : sp' = Mem.nextblock m'0 := Mem.alloc_result A
          refine .inl ⟨_, Smallstep.plus_one _ _ _ _
            (.exec_function_internal _ _ _ _ _ _
              (by rw [SIG]; exact Values.Val.has_argtype_list_inject _ _ _ _ H VINJ) A), ?_⟩
          rw [ENTRY, PARAMS]
          refine .match_regular_states (.match_stacks_inside_base ?_ RET DSTK) COMPAT FB
            (agree_regs_init_regs _ _ _ _ _ DREG (Values.val_inject_list_incr _ _ _ _ C VINJ) hparams)
            (by rw [DSTK]; exact D) B (Mem.valid_new_block A) ?_ SSZ ?_ DREG
          · rw [SP]
            refine match_stacks_invariant F m m'0 F' m' m1' C _ _ _ MS0 ?_ ?_ ?_ ?_
            · intro b1 b2 delta hF hlt
              by_cases e : b1 = stk
              · subst e
                rw [D] at hF
                cases hF
                exact absurd (SP ▸ hlt) (Nat.lt_irrefl _)
              · rw [E b1 e] at hF
                exact hF
            · intro b1 b2 delta ofs hF hlt hp
              have := Mem.perm_alloc_inv H0 _ _ _ _ hp
              by_cases e : b1 = stk
              · subst e
                rw [D] at hF
                cases hF
                exact absurd (SP ▸ hlt) (Nat.lt_irrefl _)
              · rw [if_neg e] at this
                exact this
            · intro b ofs _ hp
              exact Mem.perm_alloc_1 A _ _ _ _ hp
            · intro b ofs k p hb hp
              have := Mem.perm_alloc_inv A _ _ _ _ hp
              have hne : b ≠ sp' := by rw [SP]; exact Nat.ne_of_lt hb
              rw [if_neg hne] at this
              exact this
          · intro ofs hofs
            have := hofs.1
            refine ⟨Mem.perm_alloc_2 A ofs _ ⟨?_, hofs.2⟩, ?_⟩
            · have := Int.le_max_right f.fn_stacksize 0
              omega
            · intro b delta hF hp
              have := Mem.perm_alloc_inv H0 _ _ _ _ hp
              by_cases e : b = stk
              · subst e
                rw [D] at hF
                cases hF
                rw [if_pos rfl] at this
                obtain ⟨_, h2⟩ := this
                have := Int.le_max_left f.fn_stacksize 0
                omega
              · rw [E b e] at hF
                exact Mem.fresh_block_alloc A (Mem.mi_mappedblocks MINJ _ _ _ hF)
          · intro ofs hp
            have := Mem.perm_alloc_inv A _ _ _ _ hp
            rw [if_pos rfl] at this
            exact ⟨this.1, Int.le_of_lt this.2⟩
  | match_call_regular_states MS COMPAT FB BELOW NOP MOVES VINJ MINJ VB PRIV SSZ1 SSZ2 DREG =>
      -- internal function, inlined
      rename_i stk' f' sp' rs' m'0 F fenv ctx ctx' pc' pc1' rargs
      have hfb : (∀ r, r ∈ f.fn_params → r ≤ ctx.mreg) ∧ ctx.mstk = max f.fn_stacksize 0 ∧
          (min_alignment f.fn_stacksize ∣ ctx.dstk) ∧ ctx.dstk ≥ 0 ∧
          ctx.dstk + ctx.mstk ≤ f'.fn_stacksize := by
        cases FB with
        | tr_funbody_intro hp _ hm ha hd hle => exact ⟨hp, hm, ha, hd, hle⟩
      obtain ⟨hparams, hmstk, halign, hdstk, hle⟩ := hfb
      have hsz := Int.le_max_left f.fn_stacksize 0
      have hsz' := Int.le_max_right f.fn_stacksize 0
      obtain ⟨F', A, B, C, D⟩ := Mem.alloc_left_mapped_inject _ _ _ _ _ _ _ _ ctx.dstk MINJ H0
        -- sp' is valid
        VB
        -- offset is representable
        ⟨hdstk, by omega⟩
        -- size of target block is representable
        (fun ofs k p hp => .inr (by
          have := SSZ2 ofs (Mem.perm_max _ _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ hp (.perm_any_N _)))
          exact ⟨this.1, by omega⟩))
        -- we have full permissions on sp' at and above dstk ctx
        (fun ofs k p h => Mem.perm_cur _ _ _ _ _ (Mem.perm_implies _ _ _ _ _ _
          (range_private_perms _ _ _ _ _ _ PRIV (ofs + ctx.dstk) ⟨by omega, by omega⟩) (.perm_F_any _)))
        -- offset is aligned
        (by rw [_root_.Int.sub_zero]; exact min_alignment_sound _ _ halign)
        -- nobody maps to (sp, dstk ctx...)
        (fun b delta' ofs k p hb hp hr => (PRIV (ofs + delta') ⟨by omega, by omega⟩).2 b delta' hb
          (by
            rw [show ofs + delta' - delta' = ofs by omega]
            exact Mem.perm_max _ _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ hp (.perm_any_N _))))
      have DREG' : 0 < ctx.dreg := by unfold context_below at BELOW; plia
      obtain ⟨rs'', P, Q, R⟩ := tr_moves_init_regs S F _ f' _ m'0 ctx' ctx DREG' BELOW _ _ _ _ _ _
        MOVES hparams VINJ
      exact .inl ⟨_, Smallstep.plus_left (.exec_Inop _ _ _ _ _ _ _ NOP) P rfl,
        .match_regular_states
          (match_stacks_inside_alloc_left _ _ _ _ _ _ _ _ _
            (match_stacks_inside_invariant _ _ _ _ _ _ (Values.inject_incr_refl _)
              _ _ _ _ _ _ MS _ R (fun _ _ _ h _ => h) (fun _ _ _ _ _ _ hp => hp)
              (fun _ _ _ h => h) (fun _ _ _ _ _ h => h))
            _ _ _ _ _ H0 B C D (Int.le_refl _))
          COMPAT FB (agree_regs_incr _ _ _ _ _ Q B) C A VB
          (by rw [hmstk]; exact range_private_alloc_left _ _ _ _ _ _ _ _ _ _ PRIV H0 C D)
          SSZ1 SSZ2 DREG'⟩

-- Lean: case `external function` of `step_simulation`.
include TRANSF hS in
private theorem step_sim_external_function {s ef args res t m m' S1'}
    (H : external_call S ef ge args m t res m')
    (MS : match_states inlining_analysis prog (.Callstate s (.External ef) args m) S1') :
    step_sim_goal inlining_analysis prog tprog S (.Callstate s (.External ef) args m) t
      (.Returnstate s res m') S1' := by
  cases MS with
  | match_call_states MS LINK FD VINJ MINJ =>
      obtain ⟨bound, MG⟩ := match_stacks_globalenvs _ _ _ _ _ _ MS
      obtain ⟨F1, v1, m1', A, B, C, _, E, J, K⟩ := external_call_mem_inject_gen_props S hS ef
        _ _ _ _ _ _ _ _ _ _ (match_globalenvs_symbols_inject TRANSF MG) H MINJ VINJ
      simp only [transf_fundef, AST.transf_partial_fundef] at FD
      cases FD
      exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.exec_function_external _ _ _ _ _ _ _ A),
        .match_return_states
          (match_stacks_bound _ _ _ _ _ _ _
            (match_stacks_extcall _ _ _ _ _ _
              (fun b ofs p hv hp => external_call_max_perm_props S hS ef _ _ _ _ _ _ b ofs p H hv hp)
              (fun b ofs p hv hp => external_call_max_perm_props S hS ef _ _ _ _ _ _ b ofs p A hv hp)
              E MINJ J K _ _ _ MS (Nat.le_refl _))
            (external_call_nextblock_props S hS _ _ _ _ _ _ _ A))
          B C⟩

-- Lean: Rocq's `red; intros. destruct (zlt ofs (dstk ctx)). apply PAD; lia. apply PRIV; lia.`
-- (cases `return from noninlined function` and `return from inlined function`).
private theorem range_private_join {F m m' sp lo mid hi}
    (PAD : range_private F m m' sp lo mid) (PRIV : range_private F m m' sp mid hi) :
    range_private F m m' sp lo hi := by
  intro ofs h
  by_cases hz : ofs < mid
  · exact PAD ofs ⟨h.1, hz⟩
  · exact PRIV ofs ⟨by omega, h.2⟩

-- Lean: case `return from noninlined function` and `return from inlined function` of
-- `step_simulation`.
private theorem step_sim_returnstate {res f sp pc rs s vres m S1'}
    (MS : match_states inlining_analysis prog
      (.Returnstate (.Stackframe res f sp pc rs :: s) vres m) S1') :
    step_sim_goal inlining_analysis prog tprog S
      (.Returnstate (.Stackframe res f sp pc rs :: s) vres m) E0
      (.State s f sp pc (rs#res <- vres) m) S1' := by
  cases MS with
  | match_return_states MS VINJ MINJ =>
      -- return from noninlined function
      cases MS with
      | match_stacks_cons MS COMPAT FB AG SP PRIV SSZ1 SSZ2 RES BELOW DREG =>
          -- normal case
          exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.exec_return _ _ _ _ _ _ _ _),
            .match_regular_states (match_stacks_inside_set_reg _ _ _ _ _ _ _ _ _ _ _ MS) COMPAT FB
              (agree_set_reg _ _ _ _ _ _ _ DREG AG VINJ RES) SP MINJ BELOW PRIV SSZ1 SSZ2 DREG⟩
      | match_stacks_untailcall MS PRIV SSZ1 SSZ2 RET BELOW =>
          -- untailcall case
          cases MS with
          | match_stacks_inside_base _ RET' => rw [RET] at RET'; cases RET'
          | match_stacks_inside_inlined MS COMPAT FB AG SP PAD RES RET' _ _ DREG =>
              rw [RET'] at RET
              cases RET
              exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.exec_return _ _ _ _ _ _ _ _),
                .match_regular_states (match_stacks_inside_set_reg _ _ _ _ _ _ _ _ _ _ _ MS) COMPAT FB
                  (agree_set_reg _ _ _ _ _ _ _ DREG AG VINJ RES) SP MINJ BELOW
                  (range_private_join PAD PRIV) SSZ1 SSZ2 DREG⟩
  | match_return_regular_states MS RET AT VINJ MINJ VB PRIV SSZ1 SSZ2 =>
      -- return from inlined function
      rename_i or rinfo
      cases MS with
      | match_stacks_inside_base _ RET' => rw [RET] at RET'; cases RET'
      | match_stacks_inside_inlined MS COMPAT FB AG SP PAD RES RET' _ _ DREG =>
          rw [RET'] at RET
          cases RET
          have PRIV' := range_private_join PAD PRIV
          cases or with
          | some r =>
              -- with a result
              exact .inl ⟨_, Smallstep.plus_one _ _ _ _
                  (.exec_Iop _ _ _ _ _ _ _ _ _ _ _ AT rfl),
                .match_regular_states (match_stacks_inside_set_reg _ _ _ _ _ _ _ _ _ _ _ MS) COMPAT FB
                  (agree_set_reg _ _ _ _ _ _ _ DREG AG VINJ RES) SP MINJ VB PRIV' SSZ1 SSZ2 DREG⟩
          | none =>
              -- without a result
              subst VINJ
              exact .inl ⟨_, Smallstep.plus_one _ _ _ _ (.exec_Inop _ _ _ _ _ _ _ AT),
                .match_regular_states MS COMPAT FB (agree_set_reg_undef' _ _ _ _ _ AG) SP MINJ VB
                  PRIV' SSZ1 SSZ2 DREG⟩

-- Lean: Rocq's single induction on the step is a case analysis on the step, dispatched to the
-- per-case lemmas above.
include TRANSF hS in
theorem step_simulation :
    ∀ S1 t S2,
    step S ge S1 t S2 →
    ∀ S1' (MS : match_states inlining_analysis prog S1 S1'),
    (∃ S2', Smallstep.plus (step S) tge S1' t S2' ∧ match_states inlining_analysis prog S2 S2')
    ∨ (measure S2 < measure S1 ∧ t = E0 ∧ match_states inlining_analysis prog S2 S1') := by
  intro S1 t S2 H S1' MS
  cases H with
  | exec_Inop _ _ _ _ _ _ _ H => exact step_sim_nop S H MS
  | exec_Iop _ _ _ _ _ _ _ _ _ _ _ H H0 => exact step_sim_op TRANSF S H H0 MS
  | exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _ H H0 H1 => exact step_sim_load TRANSF S H H0 H1 MS
  | exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _ H H0 H1 => exact step_sim_store TRANSF S H H0 H1 MS
  | exec_Icall _ _ _ _ _ _ _ _ _ _ _ _ H H0 H1 => exact step_sim_call TRANSF S H H0 H1 MS
  | exec_Itailcall _ _ _ _ _ _ _ _ _ _ _ H H0 H1 H2 => exact step_sim_tailcall TRANSF S H H0 H1 H2 MS
  | exec_Ibuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H0 H1 => exact step_sim_builtin TRANSF S hS H H0 H1 MS
  | exec_Icond _ _ _ _ _ _ _ _ _ _ _ _ H H0 H1 => exact step_sim_cond S H H0 H1 MS
  | exec_Ijumptable _ _ _ _ _ _ _ _ _ _ H H0 H1 => exact step_sim_jumptable S H H0 H1 MS
  | exec_Ireturn _ _ _ _ _ _ _ _ H H0 => exact step_sim_return S H H0 MS
  | exec_function_internal _ _ _ _ _ _ H H0 => exact step_sim_internal_function S H H0 MS
  | exec_function_external _ _ _ _ _ _ _ H => exact step_sim_external_function TRANSF S hS H MS
  | exec_return _ _ _ _ _ _ _ _ => exact step_sim_returnstate S MS

include TRANSF in
theorem transf_initial_states :
    ∀ st1, initial_state prog st1 → ∃ st2, initial_state tprog st2 ∧ match_states inlining_analysis prog st1 st2 := by
  intro st1 H
  cases H with
  | initial_state_intro b f m0 H0 H1 H2 H3 =>
      obtain ⟨cu, tf, FIND, TR, LINK⟩ := function_ptr_translated TRANSF _ _ H2
      refine ⟨.Callstate [] tf [] m0, .initial_state_intro b tf m0 (Genv.init_mem_match TRANSF _ H0)
        (by rw [Linking.match_program_main TRANSF, symbols_preserved TRANSF]; exact H1) FIND
        (by rw [sig_function_translated _ _ _ TR]; exact H3), ?_⟩
      refine .match_call_states (F := Mem.flat_inj (Mem.nextblock m0))
        (.match_stacks_nil (bound1 := Mem.nextblock m0) ?_ (Nat.le_refl _)) LINK TR .inject_list_nil
        (Genv.initmem_inject _ _ H0)
      constructor
      · intro b hb
        unfold Mem.flat_inj
        rw [if_pos hb]
      · intro b1 b2 delta h _
        unfold Mem.flat_inj at h
        split at h
        · cases h; rfl
        · cases h
      · intro id b h
        exact Genv.find_symbol_not_fresh _ _ _ _ H0 h
      · intro b fd h
        exact Genv.find_funct_ptr_not_fresh _ _ _ _ H0 h
      · intro b gv h
        exact Genv.find_var_info_not_fresh _ _ _ _ H0 h

theorem transf_final_states :
    ∀ st1 st2 r,
    match_states inlining_analysis prog st1 st2 → final_state st1 r → final_state st2 r := by
  intro st1 st2 r H H0
  cases H0 with
  | final_state_intro r m =>
      cases H with
      | match_return_states MS VINJ MINJ =>
          have EQ := match_stacks_empty _ _ _ _ _ _ MS rfl
          subst EQ
          cases VINJ
          exact .final_state_intro _ _
      | match_return_regular_states MS RET =>
          obtain ⟨_, B⟩ := match_stacks_inside_empty _ _ _ _ _ _ _ _ _ MS rfl
          rw [B] at RET
          cases RET

include TRANSF hS in
theorem transf_program_correct :
    Smallstep.forward_simulation (RTL.semantics S prog) (RTL.semantics S tprog) := by
  apply Smallstep.forward_simulation_star (RTL.semantics S prog) (RTL.semantics S tprog)
    (fun id => (senv_preserved TRANSF).2.1 id) (match_states inlining_analysis prog)
  · exact transf_initial_states TRANSF
  · exact transf_final_states
  · exact step_simulation TRANSF S hS

end INLINING

end CompCert.Inliningproof

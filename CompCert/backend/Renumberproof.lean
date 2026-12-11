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

import CompCert.backend.Renumber
import CompCert.lean.support.SenvEq

-- Lean port of CompCert 3.17 backend/Renumberproof.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Renumberproof

/-! Postorder renumbering of RTL control-flow graphs. -/

-- Rocq: Require Import Coqlib Maps Postorder.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Values Memory Globalenvs Events Smallstep.
-- Rocq: Require Import Op Registers RTL Renumber.
-- (Lean: AST is not opened: its `transf_fundef` clashes with Renumber's.)
open CompCert.Coqlib CompCert.Maps CompCert.Postorder CompCert.Linking CompCert.Values
  CompCert.Globalenvs CompCert.Events CompCert.Smallstep CompCert.Op CompCert.Registers CompCert.RTL
  CompCert.Renumber

def match_prog (p tp : RTL.program) :=
  Linking.match_program (fun _ctx f tf => tf = transf_fundef f) Eq p tp

theorem transf_program_match :
    ∀ p, match_prog p (transf_program p) := by
  intro p; exact Linking.match_transform_program transf_fundef p

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfTotalLink` (no declaration in
-- Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the instance is declared.
private instance TransfRenumberLink : Linking.TransfLink match_prog :=
  Linking.TransfTotalLink Renumber.transf_function

section PRESERVATION

variable {prog tprog : RTL.program}
variable (TRANSL : match_prog prog tprog)

local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

-- Lean: the port's semantics take the external-call specification `S`.
variable (S : ExtSpec)

include TRANSL in
theorem functions_translated :
    ∀ v f,
    Genv.find_funct ge v = some f →
    Genv.find_funct tge v = some (transf_fundef f) :=
  Globalenvs.Genv.find_funct_transf TRANSL

include TRANSL in
theorem function_ptr_translated :
    ∀ v f,
    Genv.find_funct_ptr ge v = some f →
    Genv.find_funct_ptr tge v = some (transf_fundef f) :=
  Globalenvs.Genv.find_funct_ptr_transf TRANSL

include TRANSL in
theorem symbols_preserved :
    ∀ id,
    Genv.find_symbol tge id = Genv.find_symbol ge id :=
  Globalenvs.Genv.find_symbol_transf TRANSL

include TRANSL in
theorem senv_preserved :
    Globalenvs.Senv.equiv (Genv.to_senv ge) (Genv.to_senv tge) :=
  Globalenvs.Genv.senv_transf TRANSL

-- Lean: the symbol environments are equal (stronger than Rocq's `Senv.equiv`): the port's
-- external-call specification has no symbol-preservation property (Rocq's `ec_symbols_preserved`),
-- so external calls are transported along this equality (lean/support/SenvEq).
include TRANSL in
private theorem senv_preserved_eq :
    Genv.to_senv tge = Genv.to_senv ge :=
  SenvEq.senv_eq_of_equiv (senv_preserved TRANSL) (Genv.globalenvs_match TRANSL).mge_next

theorem sig_preserved :
    ∀ f, RTL.funsig (Renumber.transf_fundef f) = RTL.funsig f := by
  intro f
  cases f <;> rfl

include TRANSL in
theorem find_function_translated :
    ∀ ros rs fd,
    RTL.find_function ge ros rs = some fd →
    RTL.find_function tge ros rs = some (Renumber.transf_fundef fd) := by
  intro ros rs fd hfind
  cases ros with
  | inl r => exact functions_translated TRANSL _ _ hfind
  | inr id =>
      simp only [RTL.find_function] at hfind ⊢
      rw [symbols_preserved TRANSL id]
      cases hs : Genv.find_symbol ge id with
      | none => simp [hs] at hfind
      | some b =>
          simp only [hs] at hfind
          exact function_ptr_translated TRANSL _ _ hfind

/-! Effect of an injective renaming of nodes on a CFG. -/

section RENUMBER

variable (f : PTree.t positive)

variable (f_inj : ∀ x1 x2 y, (f ! x1) = some y → (f ! x2) = some y → x1 = x2)

-- Lean: the induction over the list of bindings that `PTree.fold` traverses (Rocq: `fold_rec`).
include f_inj in
private theorem renum_cfg_nodes_fold (source : RTL.code)
    (entries : List (RTL.node × RTL.instruction)) (acc : RTL.code)
    (hacc : ∀ {x y instr}, (source ! x) = some instr →
      (f ! x) = some y → 0 < y →
      x ∉ entries.map Prod.fst →
      (acc ! y) = some (renum_instr f instr))
    (hentries : ∀ {x instr}, (x, instr) ∈ entries → (source ! x) = some instr) :
    ∀ {x y instr}, (source ! x) = some instr → (f ! x) = some y → 0 < y →
      ((entries.foldl (fun code entry => renum_node f code entry.1 entry.2) acc) ! y) =
        some (renum_instr f instr) := by
  induction entries generalizing acc with
  | nil =>
      intro x y instr hx hnum hypos
      exact hacc hx hnum hypos (by simp)
  | cons entry entries ih =>
      rcases entry with ⟨key, value⟩
      simp only [List.foldl_cons]
      apply ih
      · intro x y instr hx hnum hypos hxnot
        unfold renum_node
        cases hk : f ! key with
        | none =>
            have hxne : x ≠ key := by
              intro h; subst x; rw [hk] at hnum; contradiction
            exact hacc hx hnum hypos (by simp [hxne, hxnot])
        | some key' =>
            by_cases heq : x = key
            · subst x
              have hsource := hentries (x := key) (instr := value) (by simp)
              rw [hx] at hsource
              cases hsource
              have htarget : y = key' := Option.some.inj (hnum.symm.trans hk)
              subst y
              exact PTree.gss _ hypos _ _
            · have htarget : y ≠ key' := by
                intro heqTarget
                subst key'
                exact heq (f_inj _ _ _ hnum hk)
              rw [PTree.gso _ _ _ _ htarget]
              exact hacc hx hnum hypos (by simp [heq, hxnot])
      · intro x instr hmem
        exact hentries (by simp [hmem])

include f_inj in
theorem renum_cfg_nodes :
    ∀ c x y i, 0 < y →
    (c ! x) = some i → (f ! x) = some y → ((renum_cfg f c) ! y) = some (renum_instr f i) := by
  intro c x y i hypos hcode hnum
  unfold renum_cfg PTree.fold
  apply renum_cfg_nodes_fold f f_inj c c.elements PTree.empty
  · intro q n i hsource _ _ hnot
    exact absurd (List.mem_map_of_mem (f := Prod.fst)
      (PTree.elements_correct c q i hsource)) hnot
  · intro q i hmem
    exact PTree.elements_complete c q i hmem
  · exact hcode
  · exact hnum
  · exact hypos

end RENUMBER

def pnum (f : RTL.function) := postorder (RTL.successors_map f) f.fn_entrypoint

def reach (f : RTL.function) (pc : RTL.node) := reachable (RTL.successors_map f) f.fn_entrypoint pc

-- Lean: the numbers of `postorder` are positive (`positive = Nat`, P3: `renum_cfg_nodes` takes
-- `0 < y`); by the invariant of the iteration (Rocq: automatic, `positive` has no zero).
private theorem postorder_positive {g : Postorder.graph} {root x n : Postorder.node}
    (h : PTree.get x (postorder g root) = some n) : 1 ≤ n := by
  have H : ∀ x n, PTree.get x (postorder g root) = some n → 1 ≤ n := by
    unfold postorder
    refine Iteration.WfIter.iterate_prop _ _ _ _
      (fun s => (∀ x n, PTree.get x s.map = some n → 1 ≤ n) ∧ 1 ≤ s.next)
      (fun m => ∀ x n, PTree.get x m = some n → 1 ≤ n) (fun s ⟨hs1, hs2⟩ => ?_) _ ?_
    · unfold init_state
      split
      · exact ⟨fun x n h => by simp [PTree.gempty] at h, Nat.le_refl 1⟩
      · exact ⟨fun x n h => by simp [PTree.gempty] at h, Nat.le_refl 1⟩
    · obtain ⟨gr, wrk, map, next⟩ := s
      simp only at hs1 hs2
      match wrk with
      | [] => exact hs1
      | (x', []) :: l =>
        show (∀ x n, PTree.get x (PTree.set x' next map) = some n → 1 ≤ n) ∧ 1 ≤ next + 1
        refine ⟨fun x0 n0 h0 => ?_, Nat.le_succ_of_le hs2⟩
        by_cases e : x0 = x'
        · subst e
          by_cases hx0 : x0 = 0
          · subst hx0; rw [PTree.get_zero] at h0; cases h0
          · rw [PTree.gss _ (Nat.pos_of_ne_zero hx0)] at h0; cases h0; exact hs2
        · rw [PTree.gso _ _ _ _ e] at h0; exact hs1 x0 n0 h0
      | (x', y :: sx) :: l =>
        cases hy : PTree.get y gr <;> simp only [transition, hy] <;> exact ⟨hs1, hs2⟩
  exact H x n h

theorem transf_function_at :
    ∀ f pc i,
    (f.fn_code ! pc) = some i →
    reach f pc →
    ((Renumber.transf_function f).fn_code ! (renum_pc (pnum f) pc)) = some (renum_instr (pnum f) i) := by
  intro f pc i hcode hreach
  obtain ⟨A, B⟩ := postorder_correct (RTL.successors_map f) f.fn_entrypoint
  have hmapped : ((pnum f) ! pc) ≠ none := by
    apply B _ hreach
    simp [RTL.successors_map, PTree.gmap1, option_map, hcode]
  cases hnum : (pnum f) ! pc with
  | none => exact absurd hnum hmapped
  | some newpc =>
      change ((renum_cfg (pnum f) f.fn_code) ! (renum_pc (pnum f) pc)) = _
      have hpc : renum_pc (pnum f) pc = newpc := by simp [renum_pc, hnum]
      rw [hpc]
      exact renum_cfg_nodes (pnum f) (fun _ _ _ h1 h2 => A _ _ _ h1 h2) f.fn_code pc newpc i
        (postorder_positive hnum) hcode hnum

-- Rocq: Ltac TR_AT := match goal with | [ A: (fn_code _)!_ = Some _ , B: reach _ _ |- _ ] => generalize (transf_function_at _ _ _ A B); simpl renum_instr; intros end.

theorem reach_succ :
    ∀ f pc i s,
    (f.fn_code ! pc) = some i → s ∈ RTL.successors_instr i →
    reach f pc → reach f s := by
  intro f pc i s hcode hmem hreach
  apply Postorder.reachable.reachable_succ (succs := RTL.successors_instr i) hreach
  · simp [RTL.successors_map, PTree.gmap1, option_map, hcode]
  · exact hmem

inductive match_frames : RTL.stackframe → RTL.stackframe → Prop where
  | match_frames_intro {res f sp pc rs}
        (REACH : reach f pc) :
      match_frames ⟨res, f, sp, pc, rs⟩
                   ⟨res, Renumber.transf_function f, sp, renum_pc (pnum f) pc, rs⟩

inductive match_states : RTL.state → RTL.state → Prop where
  | match_regular_states {stk f sp pc rs m stk'}
        (STACKS : list_forall2 match_frames stk stk')
        (REACH : reach f pc) :
      match_states (.State stk f sp pc rs m)
                   (.State stk' (Renumber.transf_function f) sp (renum_pc (pnum f) pc) rs m)
  | match_callstates {stk f args m stk'}
        (STACKS : list_forall2 match_frames stk stk') :
      match_states (.Callstate stk f args m)
                   (.Callstate stk' (Renumber.transf_fundef f) args m)
  | match_returnstates {stk v m stk'}
        (STACKS : list_forall2 match_frames stk stk') :
      match_states (.Returnstate stk v m)
                   (.Returnstate stk' v m)

include TRANSL in
theorem step_simulation :
    ∀ S1 t S2, RTL.step S ge S1 t S2 →
    ∀ S1', match_states S1 S1' →
    ∃ S2', RTL.step S tge S1' t S2' ∧ match_states S2 S2' := by
  intro S1 t S2 hstep S1' MS
  cases hstep with
  | exec_Inop stack f sp pc rs m pc' hcode =>
      cases MS with
      | match_regular_states STACKS REACH =>
          have htcode := transf_function_at f pc _ hcode REACH
          refine ⟨_, .exec_Inop _ _ _ _ _ _ _ (by simpa [renum_instr] using htcode), ?_⟩
          exact .match_regular_states STACKS
            (reach_succ f pc _ _ hcode (by simp [RTL.successors_instr]) REACH)
  | exec_Iop stack f sp pc rs m op args res pc' v hcode heval =>
      cases MS with
      | match_regular_states STACKS REACH =>
          have htcode := transf_function_at f pc _ hcode REACH
          have hteval : Op.eval_operation tge sp op (RTL.regs rs args) m = some v := by
            rw [Op.eval_operation_preserved (symbols_preserved TRANSL)]
            exact heval
          refine ⟨_, .exec_Iop _ _ _ _ _ _ _ _ _ _ _
            (by simpa [renum_instr] using htcode) hteval, ?_⟩
          exact .match_regular_states STACKS
            (reach_succ f pc _ _ hcode (by simp [RTL.successors_instr]) REACH)
  | exec_Iload stack f sp pc rs m chunk addr args dst pc' a v hcode haddr hload =>
      cases MS with
      | match_regular_states STACKS REACH =>
          have htcode := transf_function_at f pc _ hcode REACH
          have htaddr : Op.eval_addressing tge sp addr (RTL.regs rs args) = some a := by
            rw [Op.eval_addressing_preserved (symbols_preserved TRANSL)]
            exact haddr
          refine ⟨_, .exec_Iload _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simpa [renum_instr] using htcode) htaddr hload, ?_⟩
          exact .match_regular_states STACKS
            (reach_succ f pc _ _ hcode (by simp [RTL.successors_instr]) REACH)
  | exec_Istore stack f sp pc rs m chunk addr args src pc' a m' hcode haddr hstore =>
      cases MS with
      | match_regular_states STACKS REACH =>
          have htcode := transf_function_at f pc _ hcode REACH
          have htaddr : Op.eval_addressing tge sp addr (RTL.regs rs args) = some a := by
            rw [Op.eval_addressing_preserved (symbols_preserved TRANSL)]
            exact haddr
          refine ⟨_, .exec_Istore _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simpa [renum_instr] using htcode) htaddr hstore, ?_⟩
          exact .match_regular_states STACKS
            (reach_succ f pc _ _ hcode (by simp [RTL.successors_instr]) REACH)
  | exec_Icall stack f sp pc rs m sig fn args res pc' fd hcode hfind hsig =>
      cases MS with
      | match_regular_states STACKS REACH =>
          have htcode := transf_function_at f pc _ hcode REACH
          have htfind := find_function_translated TRANSL _ _ _ hfind
          refine ⟨_, .exec_Icall _ _ _ _ _ _ _ _ _ _ _ _
            (by simpa [renum_instr] using htcode) htfind (by simpa [sig_preserved] using hsig), ?_⟩
          apply match_states.match_callstates
          exact list_forall2_cons _ _ _ _
            (.match_frames_intro (reach_succ f pc _ _ hcode (by simp [RTL.successors_instr]) REACH))
            STACKS
  | exec_Itailcall stack f stk pc rs m sig fn args fd m' hcode hfind hsig hfree =>
      cases MS with
      | match_regular_states STACKS REACH =>
          have htcode := transf_function_at f pc _ hcode REACH
          have htfind := find_function_translated TRANSL _ _ _ hfind
          refine ⟨_, .exec_Itailcall _ _ _ _ _ _ _ _ _ _ _
            (by simpa [renum_instr] using htcode) htfind (by simpa [sig_preserved] using hsig)
              (by simpa [Renumber.transf_function] using hfree), ?_⟩
          exact .match_callstates STACKS
  | exec_Ibuiltin stack f sp pc rs m ef args res pc' vargs t vres m' hcode hargs hcall =>
      cases MS with
      | match_regular_states STACKS REACH =>
          have htcode := transf_function_at f pc _ hcode REACH
          have htcall : Events.external_call S ef tge vargs m t vres m' := by
            rw [senv_preserved_eq TRANSL]
            exact hcall
          refine ⟨_, .exec_Ibuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simpa [renum_instr] using htcode)
            (Events.eval_builtin_args_preserved (symbols_preserved TRANSL) _ _ hargs) htcall, ?_⟩
          exact .match_regular_states STACKS
            (reach_succ f pc _ _ hcode (by simp [RTL.successors_instr]) REACH)
  | exec_Icond stack f sp pc rs m cond args yes no b pc' hcode heval hpc =>
      cases MS with
      | match_regular_states STACKS REACH =>
          rename_i stack'
          have htcode := transf_function_at f pc _ hcode REACH
          have htpc : renum_pc (pnum f) pc' =
              (if b then renum_pc (pnum f) yes else renum_pc (pnum f) no) := by
            subst pc'; cases b <;> rfl
          refine ⟨state.State stack' (Renumber.transf_function f) sp
            (renum_pc (pnum f) pc') rs m, ?_, ?_⟩
          · exact .exec_Icond _ _ _ _ _ _ _ _ _ _ _ _
              (by simpa [renum_instr] using htcode) heval htpc
          · apply match_states.match_regular_states STACKS
            apply reach_succ f pc _ _ hcode _ REACH
            subst pc'; cases b <;> simp [RTL.successors_instr]
  | exec_Ijumptable stack f sp pc rs m arg table n pc' hcode hreg hnth =>
      cases MS with
      | match_regular_states STACKS REACH =>
          rename_i stack'
          have htcode := transf_function_at f pc _ hcode REACH
          refine ⟨state.State stack' (Renumber.transf_function f) sp
            (renum_pc (pnum f) pc') rs m, ?_, ?_⟩
          · apply step.exec_Ijumptable
            · simpa [renum_instr] using htcode
            · exact hreg
            · rw [list_nth_z_map, hnth]
              rfl
          · exact .match_regular_states STACKS
              (reach_succ f pc _ _ hcode (list_nth_z_in _ _ _ hnth) REACH)
  | exec_Ireturn stack f stk pc rs m arg m' hcode hfree =>
      cases MS with
      | match_regular_states STACKS REACH =>
          have htcode := transf_function_at f pc _ hcode REACH
          refine ⟨_, .exec_Ireturn _ _ _ _ _ _ _ _
            (by simpa [renum_instr] using htcode)
            (by simpa [Renumber.transf_function] using hfree), ?_⟩
          exact .match_returnstates STACKS
  | exec_function_internal stack f args m m' stk hargs halloc =>
      cases MS with
      | match_callstates STACKS =>
          refine ⟨_, .exec_function_internal _ _ _ _ _ _
            (by simpa [Renumber.transf_fundef, AST.transf_fundef, Renumber.transf_function] using hargs)
            (by simpa [Renumber.transf_function] using halloc), ?_⟩
          exact .match_regular_states STACKS .reachable_root
  | exec_function_external stack ef args res t m m' hcall =>
      cases MS with
      | match_callstates STACKS =>
          have htcall : Events.external_call S ef tge args m t res m' := by
            rw [senv_preserved_eq TRANSL]
            exact hcall
          refine ⟨_, .exec_function_external _ _ _ _ _ _ _ htcall, ?_⟩
          exact .match_returnstates STACKS
  | exec_return res f sp pc rs stack value m =>
      cases MS with
      | match_returnstates STACKS =>
          cases STACKS with
          | list_forall2_cons _ _ _ _ hframe hrest =>
              cases hframe with
              | match_frames_intro REACH =>
                  refine ⟨_, .exec_return _ _ _ _ _ _ _ _, ?_⟩
                  exact .match_regular_states hrest REACH

include TRANSL in
theorem transf_initial_states :
    ∀ S1, RTL.initial_state prog S1 →
    ∃ S2, RTL.initial_state tprog S2 ∧ match_states S1 S2 := by
  intro S1 hsource
  cases hsource with
  | initial_state_intro b fd m hmem hsymbol hfun hsig =>
      have htmem : Genv.init_mem tprog = some m := Genv.init_mem_transf TRANSL _ hmem
      have htsymbol : Genv.find_symbol tge tprog.prog_main = some b := by
        rw [Linking.match_program_main TRANSL, symbols_preserved TRANSL]
        exact hsymbol
      have htfun := function_ptr_translated TRANSL _ _ hfun
      have htsig : RTL.funsig (Renumber.transf_fundef fd) = AST.signature_main := by
        rw [sig_preserved]
        exact hsig
      exact ⟨.Callstate [] (Renumber.transf_fundef fd) [] m,
        .initial_state_intro b (Renumber.transf_fundef fd) m htmem htsymbol htfun htsig,
        .match_callstates list_forall2_nil⟩

theorem transf_final_states :
    ∀ S1 S2 r, match_states S1 S2 → RTL.final_state S1 r → RTL.final_state S2 r := by
  intro S1 S2 r hmatch hfinal
  cases hfinal with
  | final_state_intro result m =>
      cases hmatch with
      | match_returnstates STACKS =>
          cases STACKS
          exact .final_state_intro _ _

include TRANSL in
theorem transf_program_correct :
    Smallstep.forward_simulation (RTL.semantics S prog) (RTL.semantics S tprog) := by
  apply Smallstep.forward_simulation_step _ _ (senv_preserved TRANSL).2.1 match_states
  · exact transf_initial_states TRANSL
  · exact transf_final_states
  · exact step_simulation TRANSL S

end PRESERVATION

end CompCert.Renumberproof

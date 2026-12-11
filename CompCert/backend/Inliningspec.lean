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

import CompCert.backend.Inlining

-- Lean port of CompCert 3.17 backend/Inliningspec.v; differences: see docs/mirror/ADAPTATIONS.md

-- Lean: the statements and proofs are about the mirror's definitions of backend/Inlining.lean
-- (Rocq's dependent state monad `mon`/`res`/`sincr`, `expand_instr`, `expand_cfg_rec`, `expand_cfg`,
-- `funenv_program`, `transf_function`), following Rocq's proofs (ADAPTATIONS O6).

namespace CompCert.Inliningspec

/-! RTL function inlining: relational specification -/

-- Rocq: Require Import Coqlib Wfsimpl Maps Errors Integers.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Op Registers RTL.
-- Rocq: Require Import Inlining.
open CompCert.Coqlib CompCert.Wfsimpl CompCert.Maps CompCert.Errors CompCert.Integers CompCert.AST
  CompCert.Linking CompCert.Op CompCert.Registers CompCert.RTL CompCert.Inlining

-- Lean: Rocq's oracle `inlining_analysis` (Inlining.v, an extraction `Parameter`) is an explicit
-- argument of `funenv_program` in the port (EXCEPTIONS row); every statement holds for any
-- analysis.
variable (inlining_analysis : program → inlining_info)

/-! ## Soundness of function environments. -/

/-- A compile-time function environment is compatible with a whole
  program if the following condition holds. -/
def fenv_compat (p : program) (fenv : funenv) : Prop :=
  ∀ id f,
  (fenv ! id) = some f → ((prog_defmap p) ! id) = some (.Gfun (.Internal f))

-- Lean: `positive = Nat`: only positive keys are bound in a `PTree` (the port's tree admits the key
-- `0`, which `set` ignores; ADAPTATIONS O8).
private theorem ptree_get_pos {A : Type} {i : positive} {m : PTree A} {v : A} :
    PTree.get i m = some v → 1 ≤ i := by
  intro h
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; cases m <;> simp [PTree.get] at h
  · exact h0

-- Lean: the keys of `PTree.elements` are positive (from `ptree_get_pos`).
private theorem ptree_elements_keys_pos {A : Type} (m : PTree A) (i : positive) (v : A) :
    (i, v) ∈ PTree.elements m → 1 ≤ i :=
  fun h => ptree_get_pos (Maps.PTree.elements_complete m i v h)

private def MapCompat (defs : PTree (AST.globdef RTL.fundef Unit))
    (fenv : funenv) : Prop :=
  ∀ id fn, fenv.get id = some fn →
    defs.get id = some (.Gfun (.Internal fn))

private theorem addGlobdefCompat (eligible : inlining_info)
    (defs : PTree (AST.globdef RTL.fundef Unit)) (fenv : funenv)
    (entry : AST.ident × AST.globdef RTL.fundef Unit) (hcompat : MapCompat defs fenv) :
    MapCompat (defs.set entry.1 entry.2) (add_globdef eligible fenv entry) := by
  rcases entry with ⟨key, glob⟩
  intro id fn hget
  cases glob with
  | Gfun fundef =>
      cases fundef with
      | Internal body =>
          simp only [add_globdef] at hget
          split at hget
          · by_cases heq : id = key
            · subst id
              have hpos := ptree_get_pos hget
              rw [Maps.PTree.gss _ hpos _ _] at hget ⊢
              cases hget
              rfl
            · rw [Maps.PTree.gso _ _ _ _ heq] at hget
              rw [Maps.PTree.gso _ _ _ _ heq]
              exact hcompat id fn hget
          · have hne : id ≠ key := by
              intro heq
              subst id
              rw [Maps.PTree.grs] at hget
              contradiction
            rw [Maps.PTree.gro _ _ _ hne] at hget
            rw [Maps.PTree.gso _ _ _ _ hne]
            exact hcompat id fn hget
      | External ef =>
          simp only [add_globdef] at hget
          have hne : id ≠ key := by
            intro heq
            subst id
            rw [Maps.PTree.grs] at hget
            contradiction
          rw [Maps.PTree.gro _ _ _ hne] at hget
          rw [Maps.PTree.gso _ _ _ _ hne]
          exact hcompat id fn hget
  | Gvar var =>
      simp only [add_globdef] at hget
      have hne : id ≠ key := by
        intro heq
        subst id
        rw [Maps.PTree.grs] at hget
        contradiction
      rw [Maps.PTree.gro _ _ _ hne] at hget
      rw [Maps.PTree.gso _ _ _ _ hne]
      exact hcompat id fn hget

private theorem foldGlobdefsCompat (eligible : inlining_info)
    (entries : List (AST.ident × AST.globdef RTL.fundef Unit))
    (defs : PTree (AST.globdef RTL.fundef Unit)) (fenv : funenv)
    (hcompat : MapCompat defs fenv) :
    MapCompat
      (entries.foldl (fun map entry => map.set entry.1 entry.2) defs)
      (entries.foldl (add_globdef eligible) fenv) := by
  induction entries generalizing defs fenv with
  | nil => exact hcompat
  | cons entry entries ih =>
      exact ih _ _ (addGlobdefCompat eligible defs fenv entry hcompat)


theorem funenv_program_compat :
    ∀ p, fenv_compat p (funenv_program inlining_analysis p) := by
  intro p
  unfold fenv_compat funenv_program prog_defmap
  apply foldGlobdefsCompat
  intro id fn hget
  change PTree.get id (.Leaf : PTree RTL.function) = some fn at hget
  simp [PTree.get] at hget

theorem fenv_compat_linkorder :
    ∀ cunit prog fenv,
    linkorder cunit prog → fenv_compat cunit fenv → fenv_compat prog fenv := by
  intro cunit prog fenv H H0 id f H1
  obtain ⟨gd', P, Q⟩ := Linking.prog_defmap_linkorder _ _ _ _ H (H0 id f H1)
  rw [P]
  cases Q with
  | linkorder_def_fun H3 =>
    cases H3 with
    | linkorder_fundef_refl => rfl

/-! ## Properties of shifting -/

-- Lean: `shiftPos` maps `0` to `0` (not a `positive`); positivity premises (P3) where the Rocq
-- statement is false at `0`.
theorem shiftpos_eq : ∀ x y, 0 < x → ((shiftpos x y : Nat) : Int) = ((x : Nat) + (y : Nat)) - 1 := by
  intro x y hx
  have : x ≠ 0 := Nat.ne_of_gt hx
  simp only [shiftpos, this, if_false, Nat.pred_eq_sub_one]
  simp only [positive] at *
  omega

theorem shiftpos_inj :
    ∀ x y n, 0 < n → shiftpos x n = shiftpos y n → x = y := by
  intro x y n hn h
  simp only [shiftpos, Nat.pred_eq_sub_one] at h
  split at h <;> split at h <;> simp only [positive] at * <;> omega

theorem shiftpos_diff :
    ∀ x y n, 0 < n → x ≠ y → shiftpos x n ≠ shiftpos y n := by
  intro x y n hn hne h
  exact hne (shiftpos_inj x y n hn h)

theorem shiftpos_above :
    ∀ x n, 0 < x → n ≤ shiftpos x n := by
  intro x n hx
  have : x ≠ 0 := Nat.ne_of_gt hx
  simp only [shiftpos, this, if_false, Nat.pred_eq_sub_one]
  simp only [positive] at *
  omega

theorem shiftpos_not_below :
    ∀ x n, 0 < x → shiftpos x n < n → False := by
  intro x n hx h
  have := shiftpos_above x n hx
  simp only [positive] at *
  omega

theorem shiftpos_below :
    ∀ x n, 0 < n → shiftpos x n < x + n := by
  intro x n hn
  simp only [shiftpos, Nat.pred_eq_sub_one]
  split <;> simp only [positive] at * <;> omega

theorem shiftpos_le :
    ∀ x y n, x ≤ y → shiftpos x n ≤ shiftpos y n := by
  intro x y n h
  simp only [shiftpos, Nat.pred_eq_sub_one]
  split <;> split <;> simp only [positive] at * <;> omega

/-! ## Working with the state monad -/

theorem bind_inversion :
    ∀ (A B : Type) (f : mon A) (g : A → mon B)
           (y : B) (s1 s3 : Inlining.state) (i : sincr s1 s3),
    Inlining.bind f g s1 = .R y s3 i →
    ∃ x, ∃ s2, ∃ i1, ∃ i2,
    f s1 = .R x s2 i1 ∧ g x s2 = .R y s3 i2 := by
  intro A B f g y s1 s3 i h
  unfold Inlining.bind at h
  split at h
  next vx s2 I1 hf =>
    split at h
    next vy s3' I2 hg =>
      injection h with h1 h2; subst h1 h2
      exact ⟨vx, s2, I1, I2, hf, hg⟩

-- Rocq: Ltac monadInv1 H := ... (inversion of `bind ... = R ...` with `bind_inversion`)
-- Rocq: Ltac monadInv H := ...

def mlist_iter2 {A B : Type} (f : A → B → mon Unit) (l : List (A × B)) : mon Unit :=
  match l with
  | [] => ret ()
  | (x, y) :: l' => Inlining.bind (f x y) fun _z => mlist_iter2 f l'

theorem mlist_iter2_fold :
    ∀ (A B : Type) (f : A → B → mon Unit) l s,
    ∃ i,
    mlist_iter2 f l s =
    .R () (l.foldl (fun a p => match f p.1 p.2 a with | .R _ s2 _ => s2) s) i := by
  intro A B f l
  induction l with
  | nil => intro s; exact ⟨sincr_refl s, rfl⟩
  | cons p l ih =>
    intro s
    rcases p with ⟨x, y⟩
    obtain ⟨i2, EQ⟩ := ih (f x y s).2
    refine ⟨sincr_trans _ _ _ (f x y s).3 i2, ?_⟩
    simp only [mlist_iter2, Inlining.bind]
    simp only [EQ]
    rfl

theorem ptree_mfold_spec :
    ∀ (A : Type) (f : positive → A → mon Unit) t s x s' i,
    ptree_mfold f t s = .R x s' i →
    ∃ i', mlist_iter2 f (PTree.elements t) s = .R () s' i' := by
  intro A f t s x s' i H
  obtain ⟨i', EQ⟩ := mlist_iter2_fold _ _ f (PTree.elements t) s
  unfold ptree_mfold at H
  injection H with H1 H2
  subst H2
  rw [PTree.fold_spec]
  exact ⟨i', EQ⟩

-- Lean: Rocq's `extlia` after `simpl in *` (the monad's states are built with `mkstate`).
local macro "slia" : tactic =>
  `(tactic| ((try dsimp only at *) <;>
    (try simp only [CompCert.Coqlib.positive, CompCert.Registers.reg, CompCert.RTL.node,
      CompCert.Coqlib.Plt, CompCert.Coqlib.Ple] at *) <;> omega))

-- Lean: Rocq's `inversion INCR` on a `sincr` proof, one field at a time.
private theorem sincr_nextreg {s1 s2 : Inlining.state} (h : sincr s1 s2) :
    s1.st_nextreg ≤ s2.st_nextreg := by
  cases h with | Sincr r _ _ => exact r

private theorem sincr_nextnode {s1 s2 : Inlining.state} (h : sincr s1 s2) :
    s1.st_nextnode ≤ s2.st_nextnode := by
  cases h with | Sincr _ n _ => exact n

private theorem sincr_stksize {s1 s2 : Inlining.state} (h : sincr s1 s2) :
    s1.st_stksize ≤ s2.st_stksize := by
  cases h with | Sincr _ _ k => exact k

/-! ## Relational specification of the translation of moves -/

inductive tr_moves (c : RTL.code) : node → List reg → List reg → node → Prop where
  | tr_moves_cons {pc1 src srcs dst dsts pc2 pc3} :
      tr_moves c pc1 srcs dsts pc2 →
      (c ! pc2) = some (.Iop .Omove [src] dst pc3) →
      tr_moves c pc1 (src :: srcs) (dst :: dsts) pc3
  | tr_moves_nil {srcs dsts pc} :
      srcs = [] ∨ dsts = [] →
      tr_moves c pc srcs dsts pc

theorem add_moves_unchanged :
    ∀ srcs dsts pc2 s pc1 s' i pc,
    add_moves srcs dsts pc2 s = .R pc1 s' i →
    Plt pc s.st_nextnode ∨ Ple s'.st_nextnode pc →
    (s'.st_code ! pc) = (s.st_code ! pc) := by
  intro srcs
  induction srcs with
  | nil =>
    intro dsts pc2 s pc1 s' i pc H _
    simp only [add_moves, ret] at H; cases H; rfl
  | cons src srcs IHsrcs =>
    intro dsts pc2 s pc1 s' i pc H H0
    cases dsts with
    | nil => simp only [add_moves, ret] at H; cases H; rfl
    | cons dst dsts =>
      simp only [add_moves] at H
      obtain ⟨x, s0, INCR, INCR0, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ _ _ H
      simp only [add_instr] at EQ; cases EQ
      have N := sincr_nextnode INCR0
      rw [IHsrcs _ _ _ _ _ _ _ EQ1 (by slia)]
      exact PTree.gso _ _ _ _ (by slia)

-- Lean: `0 < s.st_nextnode` (P3: `add_instr` at the node `0` would be a no-op).
theorem add_moves_spec :
    ∀ srcs dsts pc2 s pc1 s' i c,
    0 < s.st_nextnode →
    add_moves srcs dsts pc2 s = .R pc1 s' i →
    (∀ pc, Ple s.st_nextnode pc → Plt pc s'.st_nextnode → (c ! pc) = (s'.st_code ! pc)) →
    tr_moves c pc1 srcs dsts pc2 := by
  intro srcs
  induction srcs with
  | nil =>
    intro dsts pc2 s pc1 s' i c _ H _
    simp only [add_moves, ret] at H; cases H; exact .tr_moves_nil (.inl rfl)
  | cons src srcs IHsrcs =>
    intro dsts pc2 s pc1 s' i c hpos H H0
    cases dsts with
    | nil => simp only [add_moves, ret] at H; cases H; exact .tr_moves_nil (.inr rfl)
    | cons dst dsts =>
      simp only [add_moves] at H
      obtain ⟨x, s0, INCR, INCR0, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ _ _ H
      simp only [add_instr] at EQ; cases EQ
      have N := sincr_nextnode INCR0
      apply tr_moves.tr_moves_cons (pc2 := s.st_nextnode)
      · exact IHsrcs _ _ _ _ _ _ _ (by slia) EQ1
          (fun pc h1 h2 => H0 pc (by slia) h2)
      · rw [H0 _ (Nat.le_refl _) (by slia),
          add_moves_unchanged _ _ _ _ _ _ _ _ EQ1 (.inl (by slia))]
        exact PTree.gss _ hpos _ _

/-! ## Relational specification of CFG expansion -/

section INLINING_SPEC

variable (fenv : funenv)

def context_below (ctx1 ctx2 : context) : Prop :=
  ctx1.dreg + ctx1.mreg ≤ ctx2.dreg

def context_stack_call (ctx1 ctx2 : context) : Prop :=
  ctx1.mstk ≥ 0 ∧ ctx1.dstk + ctx1.mstk ≤ ctx2.dstk

def context_stack_tailcall (ctx1 : context) (f : RTL.function) (ctx2 : context) : Prop :=
  ctx2.dstk = align ctx1.dstk (min_alignment f.fn_stacksize)

section INLINING_BODY_SPEC

variable (stacksize : Int)

mutual

inductive tr_instr : context → node → instruction → RTL.code → Prop where
  | tr_nop {ctx pc c s} :
      (c ! (spc ctx pc)) = some (.Inop (spc ctx s)) →
      tr_instr ctx pc (.Inop s) c
  | tr_op {ctx pc c op args res s} :
      res ≤ ctx.mreg →
      (c ! (spc ctx pc)) = some (.Iop (sop ctx op) (sregs ctx args) (sreg ctx res) (spc ctx s)) →
      tr_instr ctx pc (.Iop op args res s) c
  | tr_load {ctx pc c chunk addr args res s} :
      res ≤ ctx.mreg →
      (c ! (spc ctx pc)) = some (.Iload chunk (saddr ctx addr) (sregs ctx args) (sreg ctx res) (spc ctx s)) →
      tr_instr ctx pc (.Iload chunk addr args res s) c
  | tr_store {ctx pc c chunk addr args src s} :
      (c ! (spc ctx pc)) = some (.Istore chunk (saddr ctx addr) (sregs ctx args) (sreg ctx src) (spc ctx s)) →
      tr_instr ctx pc (.Istore chunk addr args src s) c
  | tr_call {ctx pc c sg ros args res s} :
      res ≤ ctx.mreg →
      (c ! (spc ctx pc)) = some (.Icall sg (sros ctx ros) (sregs ctx args) (sreg ctx res) (spc ctx s)) →
      tr_instr ctx pc (.Icall sg ros args res s) c
  | tr_call_inlined {ctx pc sg id args res s c f pc1 ctx'} :
      res ≤ ctx.mreg →
      (fenv ! id) = some f →
      (c ! (spc ctx pc)) = some (.Inop pc1) →
      tr_moves c pc1 (sregs ctx args) (sregs ctx' f.fn_params) (spc ctx' f.fn_entrypoint) →
      tr_funbody ctx' f c →
      ctx'.retinfo = some (spc ctx s, sreg ctx res) →
      context_below ctx ctx' →
      context_stack_call ctx ctx' →
      tr_instr ctx pc (.Icall sg (.inr id) args res s) c
  | tr_tailcall {ctx pc c sg ros args} :
      (c ! (spc ctx pc)) = some (.Itailcall sg (sros ctx ros) (sregs ctx args)) →
      ctx.retinfo = none →
      tr_instr ctx pc (.Itailcall sg ros args) c
  | tr_tailcall_call {ctx pc c sg ros args res s} :
      (c ! (spc ctx pc)) = some (.Icall sg (sros ctx ros) (sregs ctx args) res s) →
      ctx.retinfo = some (s, res) →
      tr_instr ctx pc (.Itailcall sg ros args) c
  | tr_tailcall_inlined {ctx pc sg id args c f pc1 ctx'} :
      (fenv ! id) = some f →
      (c ! (spc ctx pc)) = some (.Inop pc1) →
      tr_moves c pc1 (sregs ctx args) (sregs ctx' f.fn_params) (spc ctx' f.fn_entrypoint) →
      tr_funbody ctx' f c →
      ctx'.retinfo = ctx.retinfo →
      context_below ctx ctx' →
      context_stack_tailcall ctx f ctx' →
      tr_instr ctx pc (.Itailcall sg (.inr id) args) c
  | tr_builtin {ctx pc c ef args res s} :
      (match res with | .BR r => r ≤ ctx.mreg | _ => True) →
      (c ! (spc ctx pc)) = some (.Ibuiltin ef (args.map (sbuiltinarg ctx)) (sbuiltinres ctx res) (spc ctx s)) →
      tr_instr ctx pc (.Ibuiltin ef args res s) c
  | tr_cond {ctx pc cond args s1 s2 c} :
      (c ! (spc ctx pc)) = some (.Icond cond (sregs ctx args) (spc ctx s1) (spc ctx s2)) →
      tr_instr ctx pc (.Icond cond args s1 s2) c
  | tr_jumptable {ctx pc r tbl c} :
      (c ! (spc ctx pc)) = some (.Ijumptable (sreg ctx r) (tbl.map (spc ctx))) →
      tr_instr ctx pc (.Ijumptable r tbl) c
  | tr_return {ctx pc or c} :
      (c ! (spc ctx pc)) = some (.Ireturn (or.map (sreg ctx))) →
      ctx.retinfo = none →
      tr_instr ctx pc (.Ireturn or) c
  | tr_return_inlined {ctx pc or c rinfo} :
      (c ! (spc ctx pc)) = some (inline_return ctx or rinfo) →
      ctx.retinfo = some rinfo →
      tr_instr ctx pc (.Ireturn or) c

inductive tr_funbody : context → RTL.function → RTL.code → Prop where
  | tr_funbody_intro {ctx f c} :
      (∀ r, r ∈ f.fn_params → r ≤ ctx.mreg) →
      (∀ pc i, (f.fn_code ! pc) = some i → tr_instr ctx pc i c) →
      ctx.mstk = max f.fn_stacksize 0 →
      (min_alignment f.fn_stacksize ∣ ctx.dstk) →
      ctx.dstk ≥ 0 → ctx.dstk + ctx.mstk ≤ stacksize →
      tr_funbody ctx f c

end

def fenv_agree (fe : funenv) : Prop :=
  ∀ id f, (fe ! id) = some f → (fenv ! id) = some f

section EXPAND_INSTR

variable (fe : funenv)
variable (FE : fenv_agree fenv fe)

variable (rec : ∀ fe', size_fenv fe' < size_fenv fe → context → function → mon Unit)

variable (rec_unchanged :
  ∀ fe' (L : size_fenv fe' < size_fenv fe) ctx f s x s' i pc,
  rec fe' L ctx f s = .R x s' i →
  Ple ctx.dpc s.st_nextnode →
  Plt pc ctx.dpc →
  (s'.st_code ! pc) = (s.st_code ! pc))

theorem set_instr_other :
    ∀ pc instr s x s' i pc',
    set_instr pc instr s = .R x s' i →
    pc' ≠ pc →
    (s'.st_code ! pc') = (s.st_code ! pc') := by
  intro pc instr s x s' i pc' H H0
  simp only [set_instr] at H; cases H
  exact PTree.gso _ _ _ _ H0

-- Lean: `0 < pc` (P3: `set_instr` at the node `0` is a no-op).
theorem set_instr_same :
    ∀ pc instr s x s' i c,
    0 < pc →
    set_instr pc instr s = .R x s' i →
    (c ! pc) = (s'.st_code ! pc) →
    (c ! pc) = some instr := by
  intro pc instr s x s' i c hpos H H0
  rw [H0]
  simp only [set_instr] at H; cases H
  exact PTree.gss _ hpos _ _

-- Lean: Rocq's `monadInv` on the common part of `inline_function` and `inline_tail_function`
-- (the reservations, the recursive copy and the moves); `K` builds the callee's context from the
-- reserved node and register offsets.
private theorem inline_inv {ctx : context} {id : AST.ident} {f : function}
    {P : PTree.get id fe = some f} {args : List Registers.reg} (K : positive → positive → context)
    {s : Inlining.state} {n : node} {s' : Inlining.state} {i : sincr s s'}
    (H : Inlining.bind (reserve_nodes (max_pc_function f)) (fun dpc =>
          Inlining.bind (reserve_regs (max_reg_function f)) fun dreg =>
          Inlining.bind (rec (PTree.remove id fe) (PTree_Properties.cardinal_remove id fe f P)
            (K dpc dreg) f) fun _x =>
          add_moves (sregs ctx args) (sregs (K dpc dreg) f.fn_params)
            (spc (K dpc dreg) f.fn_entrypoint)) s = .R n s' i) :
    ∃ x s3 i3 i4,
      rec (PTree.remove id fe) (PTree_Properties.cardinal_remove id fe f P)
        (K s.st_nextnode s.st_nextreg) f
        (state.mkstate (s.st_nextreg + max_reg_function f) (s.st_nextnode + max_pc_function f)
          s.st_code s.st_stksize) = .R x s3 i3 ∧
      add_moves (sregs ctx args) (sregs (K s.st_nextnode s.st_nextreg) f.fn_params)
        (spc (K s.st_nextnode s.st_nextreg) f.fn_entrypoint) s3 = .R n s' i4 := by
  obtain ⟨dpc, s1, i1, i1', E1, H1⟩ := bind_inversion _ _ _ _ _ _ _ _ H
  simp only [reserve_nodes] at E1; cases E1
  obtain ⟨dreg, s2, i2, i2', E2, H2⟩ := bind_inversion _ _ _ _ _ _ _ _ H1
  simp only [reserve_regs] at E2; cases E2
  obtain ⟨x, s3, i3, i4, E3, E4⟩ := bind_inversion _ _ _ _ _ _ _ _ H2
  exact ⟨x, s3, i3, i4, E3, E4⟩

include rec_unchanged in
theorem expand_instr_unchanged :
    ∀ ctx pc instr s x s' i pc',
    expand_instr fe rec ctx pc instr s = .R x s' i →
    Ple ctx.dpc s.st_nextnode →
    Plt pc' s.st_nextnode →
    pc' ≠ spc ctx pc →
    (s'.st_code ! pc') = (s.st_code ! pc') := by
  have A := set_instr_other
  intro ctx pc instr s x s' i pc' H H0 H1 H2
  -- Lean: the call and tail call cases share their proof.
  have inl : ∀ (id : AST.ident) (f : function) (P : PTree.get id fe = some f) (args : List Registers.reg)
      (K : positive → positive → context) (n : node) s2 i1 i2,
      Inlining.bind (reserve_nodes (max_pc_function f)) (fun dpc =>
          Inlining.bind (reserve_regs (max_reg_function f)) fun dreg =>
          Inlining.bind (rec (PTree.remove id fe) (PTree_Properties.cardinal_remove id fe f P)
            (K dpc dreg) f) fun _x =>
          add_moves (sregs ctx args) (sregs (K dpc dreg) f.fn_params)
            (spc (K dpc dreg) f.fn_entrypoint)) s = .R n s2 i1 →
      (K s.st_nextnode s.st_nextreg).dpc = s.st_nextnode →
      set_instr (spc ctx pc) (.Inop n) s2 = .R x s' i2 →
      (s'.st_code ! pc') = (s.st_code ! pc') := by
    intro id f P args K n s2 i1 i2 EQ HK EQ1
    obtain ⟨y, s4, INCR3, INCR4, EQ2, EQ3⟩ := inline_inv fe rec (P := P) K EQ
    have N3 := sincr_nextnode INCR3
    rw [A _ _ _ _ _ _ _ EQ1 H2, add_moves_unchanged _ _ _ _ _ _ _ _ EQ3
      (.inl (by slia)),
      rec_unchanged _ (PTree_Properties.cardinal_remove id fe f P) _ _ _ _ _ _ _ EQ2 (by rw [HK]; slia)
        (by rw [HK]; exact H1)]
  cases instr with
  | Icall sg ros args res s1 =>
    dsimp only [expand_instr] at H
    generalize can_inline fe ros = d at H
    cases d with
    | Cannot_inline => exact A _ _ _ _ _ _ _ H H2
    | Can_inline id f _ Q =>
      obtain ⟨n, s2, INCR, INCR0, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ _ _ H
      exact inl id f Q args
        (fun dpc dreg => callcontext ctx dpc dreg (max_reg_function f) f.fn_stacksize s1 res)
        n s2 INCR INCR0 EQ rfl EQ1
  | Itailcall sg ros args =>
    dsimp only [expand_instr] at H
    generalize can_inline fe ros = d at H
    cases d with
    | Cannot_inline =>
      dsimp only at H
      generalize ctx.retinfo = ri at H
      rcases ri with _ | ⟨rpc, rreg⟩ <;> exact A _ _ _ _ _ _ _ H H2
    | Can_inline id f _ Q =>
      obtain ⟨n, s2, INCR, INCR0, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ _ _ H
      exact inl id f Q args
        (fun dpc dreg => tailcontext ctx dpc dreg (max_reg_function f) f.fn_stacksize)
        n s2 INCR INCR0 EQ rfl EQ1
  | Ireturn or =>
    dsimp only [expand_instr] at H
    generalize ctx.retinfo = ri at H
    rcases ri with _ | rinfo <;> exact A _ _ _ _ _ _ _ H H2
  | _ => exact A _ _ _ _ _ _ _ H H2

include rec_unchanged in
theorem iter_expand_instr_unchanged :
    ∀ ctx pc l s x s' i,
    mlist_iter2 (expand_instr fe rec ctx) l s = .R x s' i →
    Ple ctx.dpc s.st_nextnode →
    Plt pc s.st_nextnode →
    pc ∉ List.map (spc ctx) (List.map Prod.fst l) →
    list_norepet (List.map Prod.fst l) →
    (s'.st_code ! pc) = (s.st_code ! pc) := by
  intro ctx pc l
  induction l with
  -- base case
  | nil =>
    intro s x s' i H _ _ _ _
    simp only [mlist_iter2, ret] at H; cases H; rfl
  -- inductive case
  | cons a l IHl =>
    intro s x s' i H H0 H1 H2 H3
    rcases a with ⟨pc1, instr1⟩
    simp only [mlist_iter2] at H
    obtain ⟨y, s0, INCR, INCR0, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ _ _ H
    cases H3 with
    | list_norepet_cons _ _ _ H3' =>
    have N := sincr_nextnode INCR
    simp only [List.map_cons, List.mem_cons, not_or] at H2
    rw [IHl _ _ _ _ EQ1 (by slia) (by slia) H2.2 H3']
    exact expand_instr_unchanged fe rec rec_unchanged _ _ _ _ _ _ _ _ EQ H0 H1 H2.1

include rec_unchanged in
theorem expand_cfg_rec_unchanged :
    ∀ ctx f s x s' i pc,
    expand_cfg_rec fe rec ctx f s = .R x s' i →
    Ple ctx.dpc s.st_nextnode →
    Plt pc ctx.dpc →
    (s'.st_code ! pc) = (s.st_code ! pc) := by
  intro ctx f s x s' i pc H H0 H1
  unfold expand_cfg_rec at H
  obtain ⟨y, s0, INCR, INCR0, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ _ _ H
  simp only [request_stack] at EQ; cases EQ
  obtain ⟨INCR', ITER⟩ := ptree_mfold_spec _ _ _ _ _ _ _ EQ1
  exact (iter_expand_instr_unchanged fe rec rec_unchanged ctx pc _ _ () s' INCR' ITER H0
    (Nat.lt_of_lt_of_le H1 H0)
    (fun hin => by
      obtain ⟨pc1, A, B⟩ := list_in_map_inv _ _ _ hin
      obtain ⟨e, rfl, he⟩ := list_in_map_inv _ _ _ B
      subst pc
      exact shiftpos_not_below e.1 ctx.dpc (ptree_elements_keys_pos _ _ e.2 he) H1)
    (PTree.elements_keys_norepet _) :)

-- Lean: `0 < ctx.dpc` (P3, first premise: the nodes of the context are shifted positives).
variable (rec_spec :
  ∀ fe' (L : size_fenv fe' < size_fenv fe) ctx f s x s' i c,
  0 < ctx.dpc →
  rec fe' L ctx f s = .R x s' i →
  fenv_agree fenv fe' →
  Ple (ctx.dpc + max_pc_function f) s.st_nextnode →
  ctx.mreg = max_reg_function f →
  Ple (ctx.dreg + ctx.mreg) s.st_nextreg →
  ctx.mstk ≥ 0 →
  ctx.mstk = max f.fn_stacksize 0 →
  (min_alignment f.fn_stacksize ∣ ctx.dstk) →
  ctx.dstk ≥ 0 →
  s'.st_stksize ≤ stacksize →
  (∀ pc, Ple ctx.dpc pc → Plt pc s'.st_nextnode → (c ! pc) = (s'.st_code ! pc)) →
  tr_funbody fenv stacksize ctx f c)

theorem min_alignment_pos :
    ∀ sz, min_alignment sz > 0 := by
  intro sz; unfold min_alignment
  split
  · decide
  · split
    · decide
    · split <;> decide

-- Rocq: Ltac inv_incr := ...

-- Lean: `0 < ctx.dpc` and `0 < pc` (P3).
include FE rec_spec in
theorem expand_instr_spec :
    ∀ ctx pc instr s x s' i c,
    0 < ctx.dpc → 0 < pc →
    expand_instr fe rec ctx pc instr s = .R x s' i →
    (∀ r, instr_defs instr = some r → Ple r ctx.mreg) →
    Plt (spc ctx pc) s.st_nextnode →
    Ple (ctx.dreg + ctx.mreg) s.st_nextreg →
    ctx.mstk ≥ 0 → ctx.dstk ≥ 0 →
    s'.st_stksize ≤ stacksize →
    (∀ pc', Ple s.st_nextnode pc' → Plt pc' s'.st_nextnode → (c ! pc') = (s'.st_code ! pc')) →
    (c ! (spc ctx pc)) = (s'.st_code ! (spc ctx pc)) →
    tr_instr fenv stacksize ctx pc instr c := by
  intro ctx pc instr s x s' i c hdpc hpc EXP DEFS OPC OREG STK1 STK2 STK3 S1 S2
  have BASE := set_instr_same
  have hspc : 0 < spc ctx pc := Nat.lt_of_lt_of_le hdpc (shiftpos_above pc ctx.dpc hpc)
  -- Lean: the common part of the inlined call and tail call cases: the moves, the callee's body,
  -- and the instruction at `spc ctx pc`.
  have inl : ∀ (id : AST.ident) (f : function) (P : PTree.get id fe = some f) (args : List Registers.reg)
      (K : positive → positive → context) (n : node) s2 i1 i2,
      Inlining.bind (reserve_nodes (max_pc_function f)) (fun dpc =>
          Inlining.bind (reserve_regs (max_reg_function f)) fun dreg =>
          Inlining.bind (rec (PTree.remove id fe) (PTree_Properties.cardinal_remove id fe f P)
            (K dpc dreg) f) fun _x =>
          add_moves (sregs ctx args) (sregs (K dpc dreg) f.fn_params)
            (spc (K dpc dreg) f.fn_entrypoint)) s = .R n s2 i1 →
      set_instr (spc ctx pc) (.Inop n) s2 = .R x s' i2 →
      (K s.st_nextnode s.st_nextreg).dpc = s.st_nextnode →
      (K s.st_nextnode s.st_nextreg).dreg = s.st_nextreg →
      (K s.st_nextnode s.st_nextreg).mreg = max_reg_function f →
      (K s.st_nextnode s.st_nextreg).mstk = max f.fn_stacksize 0 →
      (min_alignment f.fn_stacksize ∣ (K s.st_nextnode s.st_nextreg).dstk) →
      (K s.st_nextnode s.st_nextreg).dstk ≥ 0 →
      (c ! (spc ctx pc)) = some (.Inop n) ∧
      tr_moves c n (sregs ctx args) (sregs (K s.st_nextnode s.st_nextreg) f.fn_params)
        (spc (K s.st_nextnode s.st_nextreg) f.fn_entrypoint) ∧
      tr_funbody fenv stacksize (K s.st_nextnode s.st_nextreg) f c := by
    intro id f P args K n s2 i1 i2 EQ EQ1 Kdpc Kdreg Kmreg Kmstk Kalign Kdstk
    obtain ⟨y, s3, INCR3, INCR4, EQ2, EQ3⟩ := inline_inv fe rec (P := P) K EQ
    have N3 := sincr_nextnode INCR3
    have N4 := sincr_nextnode INCR4
    have N5 := sincr_nextnode i2
    have K4 := sincr_stksize INCR4
    have K5 := sincr_stksize i2
    refine ⟨BASE _ _ _ _ _ _ _ hspc EQ1 S2, ?_, ?_⟩
    · apply add_moves_spec _ _ _ _ _ _ _ _ (by slia) EQ3
      intro pc0 h1 h2
      rw [S1 pc0 (by slia) (by slia)]
      exact set_instr_other _ _ _ _ _ _ _ EQ1 (by slia)
    · apply rec_spec _ _ _ _ _ _ _ _ c (by slia) EQ2
      · intro id' f' h
        rw [PTree.grspec] at h
        split at h
        · cases h
        · exact FE id' f' h
      · rw [Kdpc]; exact Nat.le_refl _
      · exact Kmreg
      · rw [Kdreg, Kmreg]; exact Nat.le_refl _
      · rw [Kmstk]; exact Int.le_max_right _ _
      · exact Kmstk
      · exact Kalign
      · exact Kdstk
      · slia
      · intro pc0 h1 h2
        rw [Kdpc] at h1
        rw [S1 pc0 (by slia) (by slia), set_instr_other _ _ _ _ _ _ _ EQ1 (by slia)]
        exact add_moves_unchanged _ _ _ _ _ _ _ _ EQ3 (.inl h2)
  cases instr with
  | Inop s0 => exact .tr_nop (BASE _ _ _ _ _ _ _ hspc EXP S2)
  | Iop op args res s0 => exact .tr_op (DEFS res rfl) (BASE _ _ _ _ _ _ _ hspc EXP S2)
  | Iload chunk addr args dst s0 =>
    exact .tr_load (DEFS dst rfl) (BASE _ _ _ _ _ _ _ hspc EXP S2)
  | Istore chunk addr args src s0 => exact .tr_store (BASE _ _ _ _ _ _ _ hspc EXP S2)
  -- call
  | Icall sg ros args res s1 =>
    dsimp only [expand_instr] at EXP
    generalize can_inline fe ros = d at EXP
    cases d with
    -- not inlined
    | Cannot_inline => exact .tr_call (DEFS res rfl) (BASE _ _ _ _ _ _ _ hspc EXP S2)
    -- inlined
    | Can_inline id f P Q =>
      obtain ⟨n, s2, INCR, INCR0, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ _ _ EXP
      clear EXP
      subst P
      have A := align_le (ctx.dstk + ctx.mstk) _ (min_alignment_pos f.fn_stacksize)
      obtain ⟨B1, B2, B3⟩ := inl id f Q args
        (fun dpc dreg => callcontext ctx dpc dreg (max_reg_function f) f.fn_stacksize s1 res)
        n s2 INCR INCR0 EQ EQ1 rfl rfl rfl rfl
        (align_divides _ _ (min_alignment_pos _)) (by dsimp only [callcontext]; omega)
      exact .tr_call_inlined (DEFS res rfl) (FE id f Q) B1 B2 B3 rfl OREG ⟨STK1, A⟩
  -- tailcall
  | Itailcall sg ros args =>
    dsimp only [expand_instr] at EXP
    generalize can_inline fe ros = d at EXP
    cases d with
    -- not inlined
    | Cannot_inline =>
      dsimp only at EXP
      cases h : ctx.retinfo with
      -- preserved
      | none =>
        rw [h] at EXP
        exact .tr_tailcall (BASE _ _ _ _ _ _ _ hspc EXP S2) h
      -- turned into a call
      | some p =>
        rcases p with ⟨rpc, rreg⟩
        rw [h] at EXP
        exact .tr_tailcall_call (BASE _ _ _ _ _ _ _ hspc EXP S2) h
    -- inlined
    | Can_inline id f P Q =>
      obtain ⟨n, s2, INCR, INCR0, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ _ _ EXP
      clear EXP
      subst P
      have A := align_le ctx.dstk _ (min_alignment_pos f.fn_stacksize)
      obtain ⟨B1, B2, B3⟩ := inl id f Q args
        (fun dpc dreg => tailcontext ctx dpc dreg (max_reg_function f) f.fn_stacksize)
        n s2 INCR INCR0 EQ EQ1 rfl rfl rfl rfl
        (align_divides _ _ (min_alignment_pos _)) (by dsimp only [tailcontext]; omega)
      exact .tr_tailcall_inlined (FE id f Q) B1 B2 B3 rfl OREG rfl
  -- builtin
  | Ibuiltin ef args res s0 =>
    refine .tr_builtin ?_ (BASE _ _ _ _ _ _ _ hspc EXP S2)
    cases res with
    | BR r => exact DEFS r rfl
    | _ => trivial
  | Icond cond args s1 s2 => exact .tr_cond (BASE _ _ _ _ _ _ _ hspc EXP S2)
  | Ijumptable r tbl => exact .tr_jumptable (BASE _ _ _ _ _ _ _ hspc EXP S2)
  -- return
  | Ireturn or =>
    dsimp only [expand_instr] at EXP
    cases h : ctx.retinfo with
    -- unchanged
    | none =>
      rw [h] at EXP
      refine .tr_return ?_ h
      rw [BASE _ _ _ _ _ _ _ hspc EXP S2]
      cases or <;> rfl
    -- inlined
    | some rinfo =>
      rw [h] at EXP
      exact .tr_return_inlined (BASE _ _ _ _ _ _ _ hspc EXP S2) h

-- Lean: positivity of the context's nodes and of the source nodes (P3).
include FE rec_unchanged rec_spec in
theorem iter_expand_instr_spec :
    ∀ ctx l s x s' i c,
    0 < ctx.dpc → (∀ pc instr, (pc, instr) ∈ l → 0 < pc) →
    mlist_iter2 (expand_instr fe rec ctx) l s = .R x s' i →
    list_norepet (List.map Prod.fst l) →
    (∀ pc instr r, (pc, instr) ∈ l → instr_defs instr = some r → Ple r ctx.mreg) →
    (∀ pc instr, (pc, instr) ∈ l → Plt (spc ctx pc) s.st_nextnode) →
    Ple (ctx.dreg + ctx.mreg) s.st_nextreg →
    ctx.mstk ≥ 0 → ctx.dstk ≥ 0 →
    s'.st_stksize ≤ stacksize →
    (∀ pc', Ple s.st_nextnode pc' → Plt pc' s'.st_nextnode → (c ! pc') = (s'.st_code ! pc')) →
    (∀ pc instr, (pc, instr) ∈ l → (c ! (spc ctx pc)) = (s'.st_code ! (spc ctx pc))) →
    ∀ pc instr, (pc, instr) ∈ l → tr_instr fenv stacksize ctx pc instr c := by
  intro ctx l
  induction l with
  -- base case
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pc instr H; cases H
  -- inductive case
  | cons a l IHl =>
    intro s x s' i c hdpc hpos H H0 H1 H2 H3 H4 H5 H6 H7 H8 pc instr H9
    rcases a with ⟨pc1, instr1⟩
    simp only [List.map_cons] at H0
    cases H0 with
    | list_norepet_cons _ _ H10 H11 =>
    simp only [mlist_iter2] at H
    obtain ⟨y, s0, INCR, INCR0, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ _ _ H
    have N := sincr_nextnode INCR
    have N0 := sincr_nextnode INCR0
    have R := sincr_nextreg INCR
    have K0 := sincr_stksize INCR0
    have A : Ple ctx.dpc s0.st_nextnode := by
      have B := H2 pc1 instr1 (List.mem_cons_self ..)
      have := shiftpos_above pc1 ctx.dpc (hpos pc1 instr1 (List.mem_cons_self ..))
      simp only [spc] at *; slia
    rcases List.mem_cons.mp H9 with H | H
    -- same pc
    · cases H
      apply expand_instr_spec fenv stacksize fe FE rec rec_spec _ _ _ _ _ _ _ _ hdpc
        (hpos pc instr (List.mem_cons_self ..)) EQ
        (fun r h => H1 pc instr r (List.mem_cons_self ..) h) (H2 pc instr (List.mem_cons_self ..))
        H3 H4 H5 (by slia)
      · intro pc' h1 h2
        rw [H7 pc' h1 (by slia)]
        apply iter_expand_instr_unchanged fe rec rec_unchanged _ _ _ _ _ _ _ EQ1 A h2 _ H11
        intro hin
        rw [list_map_compose] at hin
        obtain ⟨⟨pc0, instr0⟩, P, Q⟩ := list_in_map_inv _ _ _ hin
        have := H2 pc0 instr0 (List.mem_cons_of_mem _ Q)
        slia
      · rw [H8 pc instr (List.mem_cons_self ..)]
        apply iter_expand_instr_unchanged fe rec rec_unchanged _ _ _ _ _ _ _ EQ1 A
          (by have := H2 pc instr (List.mem_cons_self ..); slia) _ H11
        intro hin
        rw [list_map_compose] at hin
        obtain ⟨⟨pc0, instr0⟩, P, Q⟩ := list_in_map_inv _ _ _ hin
        have := shiftpos_inj _ _ _ hdpc P
        subst this
        exact H10 (List.mem_map.mpr ⟨(pc, instr0), Q, rfl⟩)
    -- older pc
    · exact IHl s0 x s' INCR0 c hdpc (fun pc instr h => hpos pc instr (List.mem_cons_of_mem _ h))
        EQ1 H11 (fun pc instr r h => H1 pc instr r (List.mem_cons_of_mem _ h))
        (fun pc instr h => by
          have := H2 pc instr (List.mem_cons_of_mem _ h); slia)
        (by slia) H4 H5 H6
        (fun pc' h1 h2 => H7 pc' (by slia) h2)
        (fun pc instr h => H8 pc instr (List.mem_cons_of_mem _ h)) pc instr H

-- Lean: `0 < ctx.dpc` (P3).
include FE rec_unchanged rec_spec in
theorem expand_cfg_rec_spec :
    ∀ ctx f s x s' i c,
    0 < ctx.dpc →
    expand_cfg_rec fe rec ctx f s = .R x s' i →
    Ple (ctx.dpc + max_pc_function f) s.st_nextnode →
    ctx.mreg = max_reg_function f →
    Ple (ctx.dreg + ctx.mreg) s.st_nextreg →
    ctx.mstk ≥ 0 →
    ctx.mstk = max f.fn_stacksize 0 →
    (min_alignment f.fn_stacksize ∣ ctx.dstk) →
    ctx.dstk ≥ 0 →
    s'.st_stksize ≤ stacksize →
    (∀ pc', Ple ctx.dpc pc' → Plt pc' s'.st_nextnode → (c ! pc') = (s'.st_code ! pc')) →
    tr_funbody fenv stacksize ctx f c := by
  intro ctx f s x s' i c hdpc H H0 H1 H2 H3 H4 H5 H6 H7 H8
  unfold expand_cfg_rec at H
  obtain ⟨y, s0, INCR, INCR0, EQ, EQ1⟩ := bind_inversion _ _ _ _ _ _ _ _ H
  simp only [request_stack] at EQ; cases EQ
  obtain ⟨INCR', ITER⟩ := ptree_mfold_spec _ _ _ _ _ _ _ EQ1
  have N := sincr_nextnode INCR0
  have K := sincr_stksize INCR0
  simp only at N K
  have below : ∀ pc instr, (pc, instr) ∈ PTree.elements f.fn_code →
      Plt (spc ctx pc) s.st_nextnode := by
    intro pc instr h
    have := max_pc_function_sound f pc instr (PTree.elements_complete _ _ _ h)
    have := shiftpos_below pc ctx.dpc hdpc
    simp only [spc] at *; slia
  refine .tr_funbody_intro ?_ ?_ H4 H5 H6 ?_
  · intro r hr; rw [H1]; exact max_reg_function_params f r hr
  · intro pc instr hget
    exact iter_expand_instr_spec fenv stacksize fe FE rec rec_unchanged rec_spec ctx _ _ () s'
      INCR' c hdpc (fun pc instr h => ptree_elements_keys_pos _ _ _ h) ITER
      (PTree.elements_keys_norepet _)
      (fun pc instr r h hd => by
        rw [H1]; exact max_reg_function_def f pc instr r (PTree.elements_complete _ _ _ h) hd)
      below H2 H3 H6 H7
      (fun pc' h1 h2 => H8 pc' (by slia) h2)
      (fun pc instr h => H8 _ (shiftpos_above pc ctx.dpc (ptree_elements_keys_pos _ _ _ h))
        (by have := below pc instr h; slia))
      pc instr (PTree.elements_correct _ _ _ hget)
  · have := Int.le_max_right s.st_stksize (ctx.dstk + ctx.mstk); omega

end EXPAND_INSTR

theorem expand_cfg_unchanged :
    ∀ fe ctx f s x s' i pc,
    expand_cfg fe ctx f s = .R x s' i →
    Ple ctx.dpc s.st_nextnode →
    Plt pc ctx.dpc →
    (s'.st_code ! pc) = (s.st_code ! pc) := by
  intro fe ctx f s x s' i pc H H0 H1
  rw [expand_cfg, unroll_Fixm] at H
  exact expand_cfg_rec_unchanged fe _
    (fun fe' _ ctx' f' s1 x1 s1' i1 pc1 H' H0' H1' =>
      expand_cfg_unchanged fe' ctx' f' s1 x1 s1' i1 pc1 H' H0' H1')
    ctx f s x s' i pc H H0 H1
termination_by fe => size_fenv fe
decreasing_by all_goals assumption

-- Lean: `0 < ctx.dpc` (P3).
theorem expand_cfg_spec :
    ∀ fe ctx f s x s' i c,
    0 < ctx.dpc →
    expand_cfg fe ctx f s = .R x s' i →
    fenv_agree fenv fe →
    Ple (ctx.dpc + max_pc_function f) s.st_nextnode →
    ctx.mreg = max_reg_function f →
    Ple (ctx.dreg + ctx.mreg) s.st_nextreg →
    ctx.mstk ≥ 0 →
    ctx.mstk = max f.fn_stacksize 0 →
    (min_alignment f.fn_stacksize ∣ ctx.dstk) →
    ctx.dstk ≥ 0 →
    s'.st_stksize ≤ stacksize →
    (∀ pc', Ple ctx.dpc pc' → Plt pc' s'.st_nextnode → (c ! pc') = (s'.st_code ! pc')) →
    tr_funbody fenv stacksize ctx f c := by
  intro fe ctx f s x s' i c hpos H FE H1 H2 H3 H4 H5 H6 H7 H8 H9
  rw [expand_cfg, unroll_Fixm] at H
  exact expand_cfg_rec_spec fenv stacksize fe FE _
    (fun fe' _ ctx' f' s1 x1 s1' i1 pc1 H' H0' H1' =>
      expand_cfg_unchanged fe' ctx' f' s1 x1 s1' i1 pc1 H' H0' H1')
    (fun fe' _ ctx' f' s1 x1 s1' i1 c' hp H' FE' A1 A2 A3 A4 A5 A6 A7 A8 A9 =>
      expand_cfg_spec fe' ctx' f' s1 x1 s1' i1 c' hp H' FE' A1 A2 A3 A4 A5 A6 A7 A8 A9)
    ctx f s x s' i c hpos H H1 H2 H3 H4 H5 H6 H7 H8 H9
termination_by fe => size_fenv fe
decreasing_by all_goals assumption

end INLINING_BODY_SPEC

end INLINING_SPEC

/-! ## Relational specification of the translation of a function -/

-- Lean: the extra first premise `0 < ctx.dreg` is the positivity of the context's registers
-- (P3; the previous port's `TrFunctionWith`).
inductive tr_function : program → function → function → Prop where
  | tr_function_intro {p fenv f f' ctx} :
      0 < ctx.dreg →
      fenv_compat p fenv →
      tr_funbody fenv f'.fn_stacksize ctx f f'.fn_code →
      ctx.dstk = 0 →
      ctx.retinfo = none →
      f'.fn_sig = f.fn_sig →
      f'.fn_params = sregs ctx f.fn_params →
      f'.fn_entrypoint = spc ctx f.fn_entrypoint →
      0 ≤ f'.fn_stacksize ∧ f'.fn_stacksize < Ptrofs.max_unsigned →
      tr_function p f f'

theorem tr_function_linkorder :
    ∀ cunit prog f f',
    linkorder cunit prog →
    tr_function cunit f f' →
    tr_function prog f f' := by
  intro cunit prog f f' H H0
  cases H0 with
  | tr_function_intro A B C D E F G I J =>
    exact .tr_function_intro A (fenv_compat_linkorder cunit prog _ H B) C D E F G I J

theorem transf_function_spec :
    ∀ cunit f f',
    transf_function (funenv_program inlining_analysis cunit) f = Errors.OK f' →
    tr_function cunit f f' := by
  intro cunit f f' H
  unfold Inlining.transf_function at H
  generalize Heqr : expand_function (funenv_program inlining_analysis cunit) f initstate = r at H
  rcases r with ⟨ctx, s, i⟩
  simp only at H
  split at H
  · next hbound =>
    cases H
    unfold expand_function at Heqr
    obtain ⟨dpc, s1, I1, I1', E1, H1⟩ := bind_inversion _ _ _ _ _ _ _ _ Heqr
    simp only [reserve_nodes] at E1; cases E1
    obtain ⟨dreg, s2, I2, I2', E2, H2⟩ := bind_inversion _ _ _ _ _ _ _ _ H1
    simp only [reserve_regs] at E2; cases E2
    obtain ⟨y, s3, I3, I3', E3, H3⟩ := bind_inversion _ _ _ _ _ _ _ _ H2
    simp only [ret] at H3; cases H3
    refine .tr_function_intro (fenv := funenv_program inlining_analysis cunit) Nat.one_pos
      (funenv_program_compat inlining_analysis cunit) ?_ rfl rfl rfl rfl rfl
      ⟨sincr_stksize i, hbound⟩
    exact expand_cfg_spec _ _ _ _ _ _ _ _ _ _ Nat.one_pos E3 (fun _ _ h => h) (Nat.le_refl _) rfl
      (Nat.le_refl _) (Int.le_max_right _ _) rfl (Int.dvd_zero _) (Int.le_refl 0) (Int.le_refl _)
      (fun _ _ _ => rfl)
  · cases H

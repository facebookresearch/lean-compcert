import CompCert.backend.CSEproof
import CompCert.backend.Tailcallproof
import CompCert.backend.Inliningproof
import CompCert.lean.support.InliningPositiveEnvProof
import CompCert.backend.Renumberproof
import CompCert.backend.Constpropproof
import CompCert.lib.Postorder

/-! Lean-only proof support (`CompCert/lean/support/`, CONVENTIONS §1). It has no Rocq counterpart:
positivity invariants (registers, nodes, blocks and identifiers are never `0`). `positive` is
represented by `Nat` (maintainer decision, CONVENTIONS P3), so the port must prove what Rocq's type
`positive` gives for free. -/

/-!
# Preservation of positive RTL register identifiers

The executable port represents Rocq's `positive` by `Nat`.  This module
threads the resulting well-formedness invariant through the RTL-to-RTL passes
that precede CSE.
-/

namespace CompCert.Postorder

open CompCert.Maps

-- Lean-only (moved from the deleted `lean/support/PostorderSupport`, its only user is below).
/-- The numbers of `postorder` are positive (`positive = Nat`). -/
theorem postorderPositive {g : graph} {root x n : node}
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
          · subst hx0; rw [CompCert.PTree.get_zero] at h0; cases h0
          · rw [PTree.gss _ (Nat.pos_of_ne_zero hx0)] at h0; cases h0; exact hs2
        · rw [PTree.gso _ _ _ _ e] at h0; exact hs1 x0 n0 h0
      | (x', y :: sx) :: l =>
        cases hy : PTree.get y gr <;> simp only [transition, hy] <;> exact ⟨hs1, hs2⟩
  exact H x n h

end CompCert.Postorder

namespace CompCert.RTLProgramPositive

open RTL CSE

/-- The shape of a successful CSE function transformation (Rocq's `monadInv` on
`CSE.transf_function`), used here and by lean/support/CSEProgramPositiveProof. -/
theorem cseTransfFunctionSuccess {definitions : RTL.defmap} {romem : ValueDomain.romem}
    {fn target : RTL.function} (htrans : CSE.transf_function definitions romem fn = .OK target) :
    ∃ approxs, analyze fn definitions (vanalyze romem fn) = some approxs ∧
      target = { fn_sig := fn.fn_sig
                 fn_params := fn.fn_params
                 fn_stacksize := fn.fn_stacksize
                 fn_code := CSE.transf_code definitions approxs fn.fn_code
                 fn_entrypoint := fn.fn_entrypoint } := by
  unfold CSE.transf_function at htrans
  cases hanalyze : analyze fn definitions (vanalyze romem fn) with
  | none => simp [hanalyze] at htrans
  | some approxs =>
      simp [hanalyze] at htrans
      subst target
      exact ⟨approxs, rfl, rfl⟩

/-- The transport of `ProgramPositive` along Rocq's `match_program_gen` (through
`Genv.find_def_match_2`). -/
theorem ofMatchProgram {C : Type} [Linking.Linker C] {matchFun : C → RTL.fundef → RTL.fundef → Prop}
    {matchVar : Unit → Unit → Prop} {ctx : C}
    {p tp : RTL.program} (hmatch : Linking.match_program_gen matchFun matchVar ctx p tp)
    (hfun : ∀ {cu fd tfd}, matchFun cu fd tfd →
      FundefPositive fd → FundefPositive tfd)
    (hp : ProgramPositive p) : ProgramPositive tp := by
  intro block targetFd htarget
  have hrel := Globalenvs.Genv.find_def_match_2 hmatch block
  unfold Globalenvs.Genv.find_funct_ptr at htarget
  cases htdef : Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv tp) block with
  | none => simp [htdef] at htarget
  | some targetGd =>
      rw [htdef] at htarget hrel
      cases targetGd with
      | Gvar targetVar => simp at htarget
      | Gfun targetFun =>
          simp at htarget
          subst targetFd
          cases hsd : Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv _) block with
          | none => rw [hsd] at hrel; cases hrel
          | some sourceGd =>
              rw [hsd] at hrel
              cases hrel with
              | option_rel_some _ _ hgd =>
                  cases hgd with
                  | match_globdef_fun _ hfunctions =>
                      exact hfun hfunctions (hp block _ (by
                        simp [Globalenvs.Genv.find_funct_ptr, hsd]))

private theorem tailcallInstrPositive {fn : RTL.function} {source target : RTL.instruction}
    (htrans : Tailcallproof.transf_instr_spec fn source target)
    (hp : InstrPositive source) : InstrPositive target := by
  cases htrans with
  | transf_instr_default => exact hp
  | @transf_instr_tailcall sig callee args result succ _ _ _ =>
      refine ⟨?_, by simp [RegsPositive, instrResults]⟩
      intro reg hreg
      cases callee <;>
        exact hp.1 reg (by simpa [RTL.instr_uses] using hreg)

theorem tailcallFunctionPositive {fn : RTL.function}
    (hp : FunctionPositive fn) : FunctionPositive (Tailcall.transf_function fn) := by
  unfold Tailcall.transf_function
  split
  · rename_i htest
    constructor
    · exact hp.1
    · intro pc target htarget
      simp only [RTL.transf_function] at htarget
      rw [Maps.PTree.gmap] at htarget
      cases hsource : fn.fn_code.get pc with
      | none => simp [hsource, Coqlib.option_map] at htarget
      | some source =>
          simp [hsource, Coqlib.option_map] at htarget
          subst target
          have hstack : fn.fn_stacksize = 0 := by
            simp only [Bool.and_eq_true, beq_iff_eq] at htest
            exact htest.1
          exact tailcallInstrPositive
            (Tailcallproof.transf_instr_charact fn pc source hstack)
            (hp.2 pc source hsource)
  · exact hp

theorem tailcallProgramPositive (program : RTL.program)
    (hp : ProgramPositive program) :
    ProgramPositive (Tailcall.transf_program program) := by
  apply ofMatchProgram (Tailcallproof.transf_program_match program) _ hp
  intro _ source target htrans hsource
  subst target
  cases source with
  | Internal fn => exact tailcallFunctionPositive hsource
  | External ef => trivial

private theorem renumInstrPositive (numbers : Maps.PTree positive)
    {instr : RTL.instruction} (hp : InstrPositive instr) :
    InstrPositive (Renumber.renum_instr numbers instr) := by
  cases instr with
  | Icall sig fn args dest succ =>
      cases fn <;> simpa [InstrPositive, RTL.instr_uses, instrResults,
        Renumber.renum_instr] using hp
  | Itailcall sig fn args =>
      cases fn <;> simpa [InstrPositive, RTL.instr_uses, instrResults,
        Renumber.renum_instr] using hp
  | _ => simpa [InstrPositive, RTL.instr_uses, instrResults,
      Renumber.renum_instr] using hp

private theorem foldRenumPositive (numbers : Maps.PTree positive)
    (source : RTL.code) (entries : List (RTL.node × RTL.instruction))
    (acc : RTL.code)
    (hacc : ∀ {pc instr}, acc.get pc = some instr → InstrPositive instr)
    (hentries : ∀ {pc instr}, (pc, instr) ∈ entries →
      source.get pc = some instr)
    (hsource : ∀ {pc instr}, source.get pc = some instr → InstrPositive instr) :
    ∀ {pc instr},
      (entries.foldl (fun code entry =>
        Renumber.renum_node numbers code entry.1 entry.2) acc).get pc = some instr →
      InstrPositive instr := by
  induction entries generalizing acc with
  | nil => exact hacc
  | cons entry entries ih =>
      apply ih (acc := Renumber.renum_node numbers acc entry.1 entry.2)
      · intro pc instr hget
        unfold Renumber.renum_node at hget
        cases hnum : numbers.get entry.1 with
        | none =>
            simp only [hnum] at hget
            exact hacc hget
        | some newPc =>
            simp only [hnum] at hget
            by_cases hnew : 1 ≤ newPc
            · by_cases heq : pc = newPc
              · subst pc
                rw [Maps.PTree.gss _ hnew _ _] at hget
                cases hget
                exact renumInstrPositive numbers (hsource
                  (hentries (pc := entry.1) (instr := entry.2) (by simp)))
              · rw [Maps.PTree.gso _ _ _ _ heq] at hget
                exact hacc hget
            · have hz : newPc = 0 := Nat.eq_zero_of_not_pos hnew
              subst newPc
              exact hacc (by simpa [Maps.PTree.set.eq_def] using hget)
      · intro pc instr hmem
        exact hentries (by simp [hmem])

theorem renumberFunctionPositive {fn : RTL.function}
    (hp : FunctionPositive fn) : FunctionPositive (Renumber.transf_function fn) := by
  constructor
  · exact hp.1
  · intro pc instr hget
    apply foldRenumPositive (Renumber.pnum fn) fn.fn_code fn.fn_code.elements Maps.PTree.empty
    · intro q i hnone
      simp [Maps.PTree.empty, Maps.PTree.get] at hnone
    · intro q i hmem
      exact Maps.PTree.elements_complete fn.fn_code q i hmem
    · intro q i hsource
      exact hp.2 q i hsource
    · exact hget

theorem renumberProgramPositive (program : RTL.program)
    (hp : ProgramPositive program) :
    ProgramPositive (Renumber.transf_program program) := by
  apply ofMatchProgram (Renumberproof.transf_program_match program) _ hp
  intro _ source target htrans hsource
  subst target
  cases source with
  | Internal fn => exact renumberFunctionPositive hsource
  | External ef => trivial

private theorem condStrengthReductionPositive (condition : Op.condition)
    (args : List Registers.reg) (values : List ValueDomain.aval)
    (hp : RegsPositive args) :
    RegsPositive (ConstpropOp.cond_strength_reduction condition args values).2 := by
  unfold ConstpropOp.cond_strength_reduction
  split <;> simp_all [RegsPositive]

private theorem addrStrengthReduction32GenericPositive (addr : Op.addressing)
    (args : List Registers.reg) (values : List ValueDomain.aval)
    (hp : RegsPositive args) :
    RegsPositive
      (ConstpropOp.addr_strength_reduction_32_generic addr args values).2 := by
  unfold ConstpropOp.addr_strength_reduction_32_generic
  split <;> simp_all [RegsPositive]

private theorem addrStrengthReduction64GenericPositive (addr : Op.addressing)
    (args : List Registers.reg) (values : List ValueDomain.aval)
    (hp : RegsPositive args) :
    RegsPositive
      (ConstpropOp.addr_strength_reduction_64_generic addr args values).2 := by
  unfold ConstpropOp.addr_strength_reduction_64_generic
  split <;> simp_all [RegsPositive]

private theorem addrStrengthReduction32Positive (addr : Op.addressing)
    (args : List Registers.reg) (values : List ValueDomain.aval)
    (hp : RegsPositive args) :
    RegsPositive (ConstpropOp.addr_strength_reduction_32 addr args values).2 := by
  unfold ConstpropOp.addr_strength_reduction_32
  split
  · exact addrStrengthReduction32GenericPositive addr args values hp
  · split <;> simp_all [RegsPositive]
    exact addrStrengthReduction32GenericPositive addr args values hp

private theorem addrStrengthReduction64Positive (addr : Op.addressing)
    (args : List Registers.reg) (values : List ValueDomain.aval)
    (hp : RegsPositive args) :
    RegsPositive (ConstpropOp.addr_strength_reduction_64 addr args values).2 := by
  unfold ConstpropOp.addr_strength_reduction_64
  split
  · exact addrStrengthReduction64GenericPositive addr args values hp
  · split <;> simp_all [RegsPositive]
    exact addrStrengthReduction64GenericPositive addr args values hp

private theorem addrStrengthReductionPositive (addr : Op.addressing)
    (args : List Registers.reg) (values : List ValueDomain.aval)
    (hp : RegsPositive args) :
    RegsPositive (ConstpropOp.addr_strength_reduction addr args values).2 := by
  unfold ConstpropOp.addr_strength_reduction
  let answer := if Archi.ptr64 then
    ConstpropOp.addr_strength_reduction_64 addr args values
  else ConstpropOp.addr_strength_reduction_32 addr args values
  have hanswer : RegsPositive answer.2 := by
    dsimp only [answer]
    split
    · exact addrStrengthReduction64Positive addr args values hp
    · exact addrStrengthReduction32Positive addr args values hp
  change RegsPositive (if Op.addressing_valid answer.1 = true then answer else (addr, args)).2
  by_cases hvalid : Op.addressing_valid answer.1 = true
  · rw [if_pos hvalid]
    exact hanswer
  · rw [if_neg hvalid]
    exact hp

set_option maxHeartbeats 5000000 in
private theorem opStrengthReductionPositive (op : Op.operation)
    (args : List Registers.reg) (values : List ValueDomain.aval)
    (hp : RegsPositive args) :
    RegsPositive (ConstpropOp.op_strength_reduction op args values).2 := by
  unfold ConstpropOp.op_strength_reduction
  split <;> simp_all [RegsPositive,
    ConstpropOp.make_addimm, ConstpropOp.make_shlimm,
    ConstpropOp.make_shrimm, ConstpropOp.make_shruimm,
    ConstpropOp.make_mulimm, ConstpropOp.make_andimm,
    ConstpropOp.make_orimm, ConstpropOp.make_xorimm,
    ConstpropOp.make_divimm, ConstpropOp.make_divuimm,
    ConstpropOp.make_moduimm, ConstpropOp.make_addlimm,
    ConstpropOp.make_shllimm, ConstpropOp.make_shrlimm,
    ConstpropOp.make_shrluimm, ConstpropOp.make_mullimm,
    ConstpropOp.make_andlimm, ConstpropOp.make_orlimm,
    ConstpropOp.make_xorlimm, ConstpropOp.make_divlimm,
    ConstpropOp.make_divluimm, ConstpropOp.make_modluimm,
    ConstpropOp.make_mulfimm, ConstpropOp.make_mulfsimm,
    ConstpropOp.make_cast8signed, ConstpropOp.make_cast8unsigned,
    ConstpropOp.make_cast16signed, ConstpropOp.make_cast16unsigned,
    ConstpropOp.make_cmp, ConstpropOp.make_cmp_imm_eq,
    ConstpropOp.make_cmp_imm_ne, ConstpropOp.make_cmp_base,
    ConstpropOp.make_select]
  all_goals try exact addrStrengthReduction32Positive _ _ _ hp
  all_goals try exact addrStrengthReduction64Positive _ _ _ hp
  all_goals try exact condStrengthReductionPositive _ _ _ hp
  all_goals intro reg hreg
  all_goals repeat' split at hreg
  all_goals simp_all [RegsPositive]
  all_goals try exact condStrengthReductionPositive _ _ _ (by
    simp_all [RegsPositive]) reg hreg
  all_goals try { rcases hreg with rfl | rfl <;> simp_all }
  rcases hreg with rfl | rfl | hreg
  · exact hp.1
  · exact hp.2.1
  · exact condStrengthReductionPositive _ _ _ hp.2.2 reg hreg

private theorem builtinArgReductionPositive (ae : ValueDomain.aenv)
    (arg : AST.builtin_arg Registers.reg) (hp : RegsPositive (AST.params_of_builtin_arg arg)) :
    RegsPositive (AST.params_of_builtin_arg (Constprop.builtin_arg_reduction ae arg)) := by
  induction arg with
  | BA reg =>
      unfold Constprop.builtin_arg_reduction
      split <;> simp_all [RegsPositive, AST.params_of_builtin_arg]
      all_goals split <;> simp_all [RegsPositive, AST.params_of_builtin_arg]
  | BA_splitlong hi lo ihHi ihLo =>
      have hHi : RegsPositive (AST.params_of_builtin_arg (Constprop.builtin_arg_reduction ae hi)) :=
        ihHi (fun r hr => hp r (by simp [hr, AST.params_of_builtin_arg]))
      have hLo : RegsPositive (AST.params_of_builtin_arg (Constprop.builtin_arg_reduction ae lo)) :=
        ihLo (fun r hr => hp r (by simp [hr, AST.params_of_builtin_arg]))
      unfold Constprop.builtin_arg_reduction
      split
      · simp [RegsPositive, AST.params_of_builtin_arg]
      · intro reg hreg
        simp only [AST.params_of_builtin_arg, List.mem_append] at hreg
        exact hreg.elim (hHi reg) (hLo reg)
  | BA_addptr left right ihLeft ihRight =>
      simp only [AST.params_of_builtin_arg] at hp ⊢
      simp only [Constprop.builtin_arg_reduction, AST.params_of_builtin_arg]
      exact fun reg hreg => List.mem_append.mp hreg |>.elim
        (fun h => ihLeft (fun r hr => hp r (List.mem_append_left _ hr)) reg h)
        (fun h => ihRight (fun r hr => hp r (List.mem_append_right _ hr)) reg h)
  | _ => simpa [Constprop.builtin_arg_reduction, RegsPositive, AST.params_of_builtin_arg]

private theorem builtinArgStrengthReductionPositive (ae : ValueDomain.aenv)
    (arg : AST.builtin_arg Registers.reg) (constraint : AST.builtin_arg_constraint)
    (hp : RegsPositive (AST.params_of_builtin_arg arg)) :
    RegsPositive (AST.params_of_builtin_arg (Constprop.builtin_arg_strength_reduction ae arg constraint)) := by
  unfold Constprop.builtin_arg_strength_reduction
  let reduced := Constprop.builtin_arg_reduction ae arg
  have hr : RegsPositive (AST.params_of_builtin_arg reduced) := builtinArgReductionPositive ae arg hp
  change RegsPositive
    (AST.params_of_builtin_arg (if Op.builtin_arg_ok reduced constraint = true then reduced else arg))
  by_cases hok : Op.builtin_arg_ok reduced constraint = true
  · rw [if_pos hok]
    exact hr
  · rw [if_neg hok]
    exact hp

private theorem builtinArgsStrengthReductionPositive (ae : ValueDomain.aenv)
    (args : List (AST.builtin_arg Registers.reg)) (constraints : List AST.builtin_arg_constraint)
    (hp : RegsPositive (AST.params_of_builtin_args args)) :
    RegsPositive
      (AST.params_of_builtin_args (Constprop.builtin_args_strength_reduction ae args constraints)) := by
  induction args generalizing constraints with
  | nil => simp [Constprop.builtin_args_strength_reduction, RegsPositive, AST.params_of_builtin_args]
  | cons arg args ih =>
      intro reg hreg
      simp only [Constprop.builtin_args_strength_reduction, AST.params_of_builtin_args,
        List.foldr_cons, List.mem_append] at hp hreg
      rcases hreg with hreg | hreg
      · exact builtinArgStrengthReductionPositive ae arg _
          (fun r hr => hp r (by
            change r ∈ (AST.params_of_builtin_arg arg) ++ AST.params_of_builtin_args args
            exact List.mem_append_left _ hr)) reg hreg
      · exact ih constraints.tail (fun r hr => hp r (by
            change r ∈ (AST.params_of_builtin_arg arg) ++ AST.params_of_builtin_args args
            exact List.mem_append_right _ hr)) reg hreg

private theorem regsPositiveAppend {left right : List Registers.reg}
    (hleft : RegsPositive left) (hright : RegsPositive right) :
    RegsPositive (left ++ right) := by
  intro reg hreg
  exact (List.mem_append.mp hreg).elim (hleft reg) (hright reg)

private theorem debugStrengthReductionPositive (ae : ValueDomain.aenv)
    (args : List (AST.builtin_arg Registers.reg))
    (hp : RegsPositive (AST.params_of_builtin_args args)) :
    RegsPositive (AST.params_of_builtin_args (Constprop.debug_strength_reduction ae args)) := by
  induction args with
  | nil => simp [Constprop.debug_strength_reduction, RegsPositive, AST.params_of_builtin_args]
  | cons arg args ih =>
      have harg : RegsPositive (AST.params_of_builtin_arg arg) := fun r hr => hp r (by
        simp [AST.params_of_builtin_args, hr])
      have htail : RegsPositive (AST.params_of_builtin_args args) := fun r hr => hp r (by
        change r ∈ (AST.params_of_builtin_arg arg) ++ AST.params_of_builtin_args args
        exact List.mem_append_right _ hr)
      have hreduced := builtinArgReductionPositive ae arg harg
      have hrest := ih htail
      have hrestAll := regsPositiveAppend harg hrest
      unfold Constprop.debug_strength_reduction
      generalize hred : Constprop.builtin_arg_reduction ae arg = reduced at hreduced ⊢
      simp only
      split
      all_goals first
        | simpa [AST.params_of_builtin_args] using hrestAll
        | simpa [AST.params_of_builtin_args] using regsPositiveAppend hreduced
            hrestAll

private theorem builtinStrengthReductionPositive (ae : ValueDomain.aenv)
    (ef : AST.external_function) (args : List (AST.builtin_arg Registers.reg))
    (hp : RegsPositive (AST.params_of_builtin_args args)) :
    RegsPositive (AST.params_of_builtin_args (Constprop.builtin_strength_reduction ae ef args)) := by
  unfold Constprop.builtin_strength_reduction
  cases ef <;>
    first | exact debugStrengthReductionPositive ae args hp |
      exact builtinArgsStrengthReductionPositive ae args _ hp

private theorem transfRosPositive (ae : ValueDomain.aenv)
    (ros : Registers.reg ⊕ AST.ident) (args : List Registers.reg)
    (hp : RegsPositive (match ros with | .inl reg => reg :: args | .inr _ => args)) :
    RegsPositive (match Constprop.transf_ros ae ros with
      | .inl reg => reg :: args | .inr _ => args) := by
  cases ros with
  | inr id => exact hp
  | inl reg =>
      unfold Constprop.transf_ros ValueAnalysis.areg Ptrofs.eq Wrd.eq
      cases hget : ValueDomain.AE.get reg ae with
      | Ptr ptr =>
          simp only [hget]
          cases ptr with
          | Gl id ofs =>
              by_cases hz : ofs = Ptrofs.zero
              · simp [hz, RegsPositive]
                exact fun r hr => hp r (by simp [hr])
              · simpa [hz] using hp
          | _ => exact hp
      | _ => simpa [hget] using hp

private theorem constpropInstrPositive (fn : RTL.function)
    (analysis : Maps.PMap ValueDomain.VA.t) (rm : ValueDomain.romem)
    (pc : RTL.node) {instr : RTL.instruction}
    (hp : InstrPositive instr) :
    InstrPositive (Constprop.transf_instr fn analysis rm pc instr) := by
  cases hanalysis : analysis.get pc with
  | Bot => simpa [Constprop.transf_instr, hanalysis] using hp
  | State ae am =>
      cases instr with
      | Inop succ => simpa [Constprop.transf_instr, hanalysis] using hp
      | Iop op args result succ =>
          simp only [Constprop.transf_instr, hanalysis]
          split
          · change RegsPositive [] ∧ RegsPositive [result]
            exact ⟨by simp [RegsPositive], by
              simpa only [instrResults] using hp.2⟩
          · constructor
            · exact opStrengthReductionPositive op args _ hp.1
            · exact hp.2
      | Iload chunk addr args dst succ =>
          simp only [Constprop.transf_instr, hanalysis]
          split
          · change RegsPositive [] ∧ RegsPositive [dst]
            exact ⟨by simp [RegsPositive], by
              simpa only [instrResults] using hp.2⟩
          · constructor
            · exact addrStrengthReductionPositive addr args _ hp.1
            · exact hp.2
      | Istore chunk addr args src succ =>
          simp only [Constprop.transf_instr, hanalysis]
          have huses : RegsPositive (src :: args) := by
            simpa only [RTL.instr_uses] using hp.1
          constructor
          · intro reg hreg
            simp only [RTL.instr_uses, List.mem_cons] at hreg
            exact hreg.elim (fun hr => huses reg (by simp [hr]))
              (addrStrengthReductionPositive addr args _
                (fun r hr => huses r (by simp [hr])) reg)
          · exact hp.2
      | Icall sig ros args result succ =>
          simp only [Constprop.transf_instr, hanalysis]
          cases ros with
          | inl reg =>
              have ht := transfRosPositive ae (.inl reg) args (by
                simpa only [RTL.instr_uses] using hp.1)
              cases hros : Constprop.transf_ros ae (.inl reg) with
              | inl targetReg =>
                  rw [hros] at ht
                  simpa only [RTL.instr_uses] using ⟨ht, hp.2⟩
              | inr targetId =>
                  rw [hros] at ht
                  simpa only [RTL.instr_uses] using ⟨ht, hp.2⟩
          | inr id => exact hp
      | Itailcall sig ros args =>
          simp only [Constprop.transf_instr, hanalysis]
          cases ros with
          | inl reg =>
              have ht := transfRosPositive ae (.inl reg) args (by
                simpa only [RTL.instr_uses] using hp.1)
              cases hros : Constprop.transf_ros ae (.inl reg) with
              | inl targetReg =>
                  rw [hros] at ht
                  simpa only [RTL.instr_uses] using ⟨ht, hp.2⟩
              | inr targetId =>
                  rw [hros] at ht
                  simpa only [RTL.instr_uses] using ⟨ht, hp.2⟩
          | inr id => exact hp
      | Ibuiltin ef args result succ =>
          have hargs : RegsPositive (AST.params_of_builtin_args args) := by
            simpa only [RTL.instr_uses] using hp.1
          simp only [Constprop.transf_instr, hanalysis]
          repeat' split
          all_goals
            constructor
            · first
              | simpa only [RTL.instr_uses] using
                  builtinStrengthReductionPositive ae _ args hargs
              | simp [RTL.instr_uses, RegsPositive]
            · simpa only [instrResults, AST.params_of_builtin_res,
                AST.params_of_builtin_res] using hp.2
      | Icond cond args ifso ifnot =>
          simp only [Constprop.transf_instr, hanalysis]
          repeat' split
          all_goals
            constructor
            · first
              | exact condStrengthReductionPositive cond args _ (by
                  simpa only [RTL.instr_uses] using hp.1)
              | simp [RTL.instr_uses, RegsPositive]
            · simp [instrResults, RegsPositive]
      | Ijumptable arg table =>
          simp only [Constprop.transf_instr, hanalysis]
          cases harg : ValueAnalysis.areg ae arg with
          | I n =>
              cases hnth : Coqlib.list_nth_z table (Wrd.unsigned n) with
              | none => simpa [harg, hnth] using hp
              | some target => simp [hnth, InstrPositive, RTL.instr_uses,
                  instrResults, RegsPositive]
          | _ => simpa [harg] using hp
      | Ireturn result => simpa [Constprop.transf_instr, hanalysis] using hp

theorem constpropFunctionPositive (rm : ValueDomain.romem) {fn : RTL.function}
    (hp : FunctionPositive fn) :
    FunctionPositive (Constprop.transf_function rm fn) := by
  constructor
  · exact hp.1
  · intro pc target htarget
    change (fn.fn_code.map (Constprop.transf_instr fn
      (ValueAnalysis.analyze rm fn) rm)).get pc = some target at htarget
    rw [Maps.PTree.gmap] at htarget
    cases hsource : fn.fn_code.get pc with
    | none => simp [hsource, Coqlib.option_map] at htarget
    | some source =>
        simp only [hsource, Coqlib.option_map] at htarget
        cases htarget
        exact constpropInstrPositive fn (ValueAnalysis.analyze rm fn) rm pc
          (hp.2 pc source hsource)

theorem constpropProgramPositive (program : RTL.program)
    (hp : ProgramPositive program) :
    ProgramPositive (Constprop.transf_program program) := by
  apply ofMatchProgram (Constpropproof.transf_program_match program) _ hp
  intro _ source target htrans hsource
  subst target
  cases source with
  | Internal fn => exact constpropFunctionPositive _ hsource
  | External ef => trivial

/-! ## Inlining -/

-- Over the mirror's dependent state monad of backend/Inlining.lean (`Inlining.mon`, `Inlining.res`).
private def StatePositive (state : Inlining.state) : Prop :=
  1 ≤ state.st_nextreg ∧ 1 ≤ state.st_nextnode ∧
    ∀ pc instr, state.st_code.get pc = some instr → InstrPositive instr

private def PositiveMon (action : Inlining.mon A) : Prop :=
  ∀ state value state' incr, action state = .R value state' incr →
    StatePositive state → StatePositive state'

private theorem positivePure (value : A) :
    PositiveMon (Inlining.ret value : Inlining.mon A) := by
  intro state result state' incr hrun hp
  simp only [Inlining.ret] at hrun
  cases hrun
  exact hp

private theorem positiveBind {first : Inlining.mon A}
    {next : A → Inlining.mon B} (hfirst : PositiveMon first)
    (hnext : ∀ value, PositiveMon (next value)) :
    PositiveMon (Inlining.bind first next) := by
  intro state value state' incr hrun hp
  obtain ⟨middleValue, middle, incr1, incr2, hmiddle, hrest⟩ :=
    Inliningspec.bind_inversion _ _ _ _ _ _ _ _ hrun
  exact hnext middleValue middle value state' incr2 hrest
    (hfirst state middleValue middle incr1 hmiddle hp)

private theorem setInstrPositive (pc : RTL.node) (instr : RTL.instruction)
    (hpc : 1 ≤ pc) (hinstr : InstrPositive instr) :
    PositiveMon (Inlining.set_instr pc instr) := by
  intro state value state' incr hrun hp
  simp only [Inlining.set_instr] at hrun
  cases hrun
  refine ⟨hp.1, hp.2.1, ?_⟩
  intro probe found hget
  by_cases heq : probe = pc
  · subst probe
    rw [Maps.PTree.gss _ hpc _ _] at hget
    cases hget
    exact hinstr
  · rw [Maps.PTree.gso _ _ _ _ heq] at hget
    exact hp.2.2 probe found hget

private theorem addInstrPositive (instr : RTL.instruction)
    (hinstr : InstrPositive instr) : PositiveMon (Inlining.add_instr instr) := by
  intro state value state' incr hrun hp
  simp only [Inlining.add_instr] at hrun
  cases hrun
  refine ⟨hp.1, Nat.le_trans hp.2.1 (Nat.le_add_right _ _), ?_⟩
  intro probe found hget
  by_cases heq : probe = state.st_nextnode
  · subst probe
    rw [Maps.PTree.gss _ hp.2.1 _ _] at hget
    cases hget
    exact hinstr
  · rw [Maps.PTree.gso _ _ _ _ heq] at hget
    exact hp.2.2 probe found hget

private theorem reserveNodesPositive (count : positive) :
    PositiveMon (Inlining.reserve_nodes count) := by
  intro state value state' incr hrun hp
  simp only [Inlining.reserve_nodes] at hrun
  cases hrun
  exact ⟨hp.1, Nat.le_add_right_of_le hp.2.1, hp.2.2⟩

private theorem reserveRegsPositive (count : positive) :
    PositiveMon (Inlining.reserve_regs count) := by
  intro state value state' incr hrun hp
  simp only [Inlining.reserve_regs] at hrun
  cases hrun
  exact ⟨Nat.le_add_right_of_le hp.1, hp.2.1, hp.2.2⟩

private theorem requestStackPositive (size : Int) :
    PositiveMon (Inlining.request_stack size) := by
  intro state value state' incr hrun hp
  simp only [Inlining.request_stack] at hrun
  cases hrun
  exact hp

private theorem sregPositive (ctx : Inlining.context) (hctx : 1 ≤ ctx.dreg)
    {reg : Registers.reg} (hreg : 0 < reg) : 0 < Inlining.sreg ctx reg := by
  exact Nat.lt_of_lt_of_le hctx (Inliningspec.shiftpos_above reg ctx.dreg hreg)

private theorem sregsPositive (ctx : Inlining.context) (hctx : 1 ≤ ctx.dreg)
    {regs : List Registers.reg} (hregs : RegsPositive regs) :
    RegsPositive (Inlining.sregs ctx regs) := by
  intro reg hmem
  simp only [Inlining.sregs, List.mem_map] at hmem
  obtain ⟨source, hsource, rfl⟩ := hmem
  exact sregPositive ctx hctx (hregs source hsource)

private theorem addMovesPositive {sources targets : List Registers.reg} {succ : RTL.node}
    (hsources : RegsPositive sources) (htargets : RegsPositive targets) :
    PositiveMon (Inlining.add_moves sources targets succ) := by
  induction sources generalizing targets succ with
  | nil => simp only [Inlining.add_moves]; exact positivePure succ
  | cons source sources ih =>
      cases targets with
      | nil => simp only [Inlining.add_moves]; exact positivePure succ
      | cons target targets =>
          simp only [Inlining.add_moves]
          apply positiveBind (addInstrPositive (.Iop .Omove [source] target succ) ?_)
            (fun next => ih (succ := next) (fun r hr => hsources r (by simp [hr]))
              (fun r hr => htargets r (by simp [hr])))
          exact ⟨by
            intro r hr
            simp only [RTL.instr_uses, List.mem_singleton] at hr
            subst r
            exact hsources source (by simp), by
              intro r hr
              simp only [instrResults, List.mem_singleton] at hr
              subst r
              exact htargets target (by simp)⟩

private def ContextPositive (ctx : Inlining.context) : Prop :=
  1 ≤ ctx.dpc ∧ 1 ≤ ctx.dreg ∧
    match ctx.retinfo with
    | none => True
    | some info => 0 < info.2

private theorem spcPositive (ctx : Inlining.context) (hctx : ContextPositive ctx)
    {pc : RTL.node} (hpc : 0 < pc) : 0 < Inlining.spc ctx pc := by
  exact Nat.lt_of_lt_of_le hctx.1
    (Inliningspec.shiftpos_above pc ctx.dpc hpc)

private theorem sbuiltinArgPositive (ctx : Inlining.context)
    (hctx : ContextPositive ctx) {arg : AST.builtin_arg Registers.reg}
    (hp : RegsPositive (AST.params_of_builtin_arg arg)) :
    RegsPositive (AST.params_of_builtin_arg (Inlining.sbuiltinarg ctx arg)) := by
  induction arg with
  | BA reg =>
      simpa [Inlining.sbuiltinarg, AST.params_of_builtin_arg, RegsPositive] using
        sregPositive ctx hctx.2.1 (hp reg (by simp [AST.params_of_builtin_arg]))
  | BA_splitlong hi lo ihHi ihLo =>
      apply regsPositiveAppend
      · exact ihHi (fun r hr => hp r (by
          simp only [AST.params_of_builtin_arg, List.mem_append]
          exact .inl hr))
      · exact ihLo (fun r hr => hp r (by
          simp only [AST.params_of_builtin_arg, List.mem_append]
          exact .inr hr))
  | BA_addptr left right ihLeft ihRight =>
      apply regsPositiveAppend
      · exact ihLeft (fun r hr => hp r (by
          simp only [AST.params_of_builtin_arg, List.mem_append]
          exact .inl hr))
      · exact ihRight (fun r hr => hp r (by
          simp only [AST.params_of_builtin_arg, List.mem_append]
          exact .inr hr))
  | _ => simpa [Inlining.sbuiltinarg, AST.params_of_builtin_arg, RegsPositive]

private theorem sbuiltinArgsPositive (ctx : Inlining.context)
    (hctx : ContextPositive ctx) {args : List (AST.builtin_arg Registers.reg)}
    (hp : RegsPositive (AST.params_of_builtin_args args)) :
    RegsPositive (AST.params_of_builtin_args (args.map (Inlining.sbuiltinarg ctx))) := by
  induction args with
  | nil => simp [AST.params_of_builtin_args, RegsPositive]
  | cons arg args ih =>
      simp only [List.map_cons, AST.params_of_builtin_args, List.foldr_cons]
      apply regsPositiveAppend
      · exact sbuiltinArgPositive ctx hctx (fun r hr => hp r (by
          simp only [AST.params_of_builtin_args, List.foldr_cons, List.mem_append]
          exact .inl hr))
      · exact ih (fun r hr => hp r (by
          simp only [AST.params_of_builtin_args, List.foldr_cons, List.mem_append]
          exact .inr hr))

private theorem sbuiltinResPositive (ctx : Inlining.context)
    (hctx : ContextPositive ctx) {result : AST.builtin_res Registers.reg}
    (hp : RegsPositive (AST.params_of_builtin_res result)) :
    RegsPositive (AST.params_of_builtin_res (Inlining.sbuiltinres ctx result)) := by
  cases result with
  | BR reg =>
      intro r hr
      simp only [Inlining.sbuiltinres, AST.params_of_builtin_res, AST.params_of_builtin_res,
        List.mem_singleton] at hr
      subst r
      exact sregPositive ctx hctx.2.1 (hp reg (by
        simp [AST.params_of_builtin_res, AST.params_of_builtin_res]))
  | _ => simp [Inlining.sbuiltinres, AST.params_of_builtin_res,
      AST.params_of_builtin_res, RegsPositive]

private theorem srosPositive (ctx : Inlining.context) (hctx : ContextPositive ctx)
    (ros : Registers.reg ⊕ AST.ident) (args : List Registers.reg)
    (hp : RegsPositive (match ros with
      | .inl reg => reg :: args | .inr _ => args)) :
    RegsPositive (match Inlining.sros ctx ros with
      | .inl reg => reg :: Inlining.sregs ctx args
      | .inr _ => Inlining.sregs ctx args) := by
  cases ros with
  | inl reg =>
      intro r hr
      simp only [Inlining.sros, CompCert.Coqlib.sum_left_map, List.mem_cons] at hr
      exact hr.elim
        (fun heq => heq ▸ sregPositive ctx hctx.2.1 (hp reg (by simp)))
        (sregsPositive ctx hctx.2.1 (fun q hq => hp q (by simp [hq])) r)
  | inr id =>
      exact sregsPositive ctx hctx.2.1 hp

private theorem inlineReturnPositive (ctx : Inlining.context)
    (hctx : ContextPositive ctx) (result : Option Registers.reg) (retinfo : node × Registers.reg)
    (hresult : RegsPositive result.toList) (hret : 0 < retinfo.2) :
    InstrPositive (Inlining.inline_return ctx result retinfo) := by
  rcases retinfo with ⟨retpc, retreg⟩
  cases result with
  | none => simp [Inlining.inline_return, InstrPositive, RTL.instr_uses,
      instrResults, RegsPositive]
  | some reg =>
      constructor
      · intro r hr
        simp only [Inlining.inline_return, RTL.instr_uses, List.mem_singleton] at hr
        subst r
        exact sregPositive ctx hctx.2.1 (hresult reg (by simp))
      · intro r hr
        simp only [Inlining.inline_return, instrResults, List.mem_singleton] at hr
        subst r
        exact hret

private def FenvPositive (fenv : Inlining.funenv) : Prop :=
  ∀ id fn, fenv.get id = some fn → FunctionPositive fn

private theorem fenvRemovePositive {fenv : Inlining.funenv}
    (hfenv : FenvPositive fenv) (removed : AST.ident) :
    FenvPositive (fenv.remove removed) := by
  intro id fn hget
  by_cases heq : id = removed
  · subst id
    rw [Maps.PTree.grs] at hget
    contradiction
  · rw [Maps.PTree.gro _ _ _ heq] at hget
    exact hfenv id fn hget

private theorem foldPositive
    (action : positive → A → Inlining.mon Unit)
    (entries : List (positive × A))
    (haction : ∀ key value, (key, value) ∈ entries →
      PositiveMon (action key value)) :
    ∀ state, StatePositive state →
      StatePositive
        (entries.foldl (fun current entry =>
          match action entry.1 entry.2 current with | .R _ next _ => next) state) := by
  induction entries with
  | nil => exact fun state hp => hp
  | cons entry entries ih =>
      intro state hp
      simp only [List.foldl_cons]
      apply ih
      · intro key value hmem
        exact haction key value (by simp [hmem])
      · generalize hrun : action entry.1 entry.2 state = result
        rcases result with ⟨value, next, incr⟩
        exact haction entry.1 entry.2 (by simp) state value next incr hrun hp

private theorem ptreeMfoldPositive
    (action : positive → A → Inlining.mon Unit) (tree : Maps.PTree A)
    (haction : ∀ key value, tree.get key = some value →
      PositiveMon (action key value)) :
    PositiveMon (Inlining.ptree_mfold action tree) := by
  intro state value state' incr hrun hp
  simp only [Inlining.ptree_mfold] at hrun
  cases hrun
  rw [Maps.PTree.fold_spec]
  apply foldPositive action tree.elements
  · intro key item hmem
    exact haction key item (Maps.PTree.elements_complete tree key item hmem)
  · exact hp

-- The reservations, the recursive copy and the moves shared by `inline_function` and
-- `inline_tail_function`; `calleeCtx` builds the callee's context from the reserved offsets.
private theorem inlineCommonPositive (fenv : Inlining.funenv)
    (rec : ∀ fenv', Inlining.size_fenv fenv' < Inlining.size_fenv fenv →
      Inlining.context → RTL.function → Inlining.mon Unit)
    (hrec : ∀ fenv' L ctx fn, FenvPositive fenv' → ContextPositive ctx →
      FunctionPositive fn → PositiveMon (rec fenv' L ctx fn))
    (ctx : Inlining.context) (id : AST.ident) (callee : RTL.function)
    (P : fenv.get id = some callee) (args : List Registers.reg)
    (calleeCtx : positive → positive → Inlining.context)
    (hcalleeCtx : ∀ dpc dreg, 1 ≤ dpc → 1 ≤ dreg → ContextPositive (calleeCtx dpc dreg))
    (hfenv : FenvPositive fenv) (hctx : ContextPositive ctx)
    (hcallee : FunctionPositive callee) (hargs : RegsPositive args) :
    PositiveMon
      (Inlining.bind (Inlining.reserve_nodes (RTL.max_pc_function callee)) fun dpc =>
        Inlining.bind (Inlining.reserve_regs (RTL.max_reg_function callee)) fun dreg =>
        Inlining.bind (rec (Maps.PTree.remove id fenv)
          (Maps.PTree_Properties.cardinal_remove id fenv callee P) (calleeCtx dpc dreg) callee)
          fun _x =>
        Inlining.add_moves (Inlining.sregs ctx args)
          (Inlining.sregs (calleeCtx dpc dreg) callee.fn_params)
          (Inlining.spc (calleeCtx dpc dreg) callee.fn_entrypoint)) := by
  intro state value state' incr hrun hp
  obtain ⟨dpc, afterNodes, i1, i1', hnodes, hrun⟩ :=
    Inliningspec.bind_inversion _ _ _ _ _ _ _ _ hrun
  have hpNodes := reserveNodesPositive _ _ _ _ _ hnodes hp
  simp only [Inlining.reserve_nodes] at hnodes
  cases hnodes
  obtain ⟨dreg, afterRegs, i2, i2', hregs, hrun⟩ :=
    Inliningspec.bind_inversion _ _ _ _ _ _ _ _ hrun
  have hpRegs := reserveRegsPositive _ _ _ _ _ hregs hpNodes
  simp only [Inlining.reserve_regs] at hregs
  cases hregs
  obtain ⟨_, afterRec, i3, i3', hrecursive, hrun⟩ :=
    Inliningspec.bind_inversion _ _ _ _ _ _ _ _ hrun
  have hctx' := hcalleeCtx _ _ hp.2.1 hp.1
  have hpRec := hrec _ (Maps.PTree_Properties.cardinal_remove id fenv callee P) _ callee
    (fenvRemovePositive hfenv id) hctx' hcallee _ _ _ _ hrecursive hpRegs
  exact addMovesPositive
      (sregsPositive ctx hctx.2.1 hargs)
      (sregsPositive _ hctx'.2.1 hcallee.1)
      _ _ _ _ hrun hpRec

private theorem expandInstrPositive (fenv : Inlining.funenv)
    (rec : ∀ fenv', Inlining.size_fenv fenv' < Inlining.size_fenv fenv →
      Inlining.context → RTL.function → Inlining.mon Unit)
    (hrec : ∀ fenv' L ctx fn, FenvPositive fenv' → ContextPositive ctx →
      FunctionPositive fn → PositiveMon (rec fenv' L ctx fn))
    (ctx : Inlining.context)
    (pc : RTL.node) (instr : RTL.instruction)
    (hfenv : FenvPositive fenv) (hctx : ContextPositive ctx)
    (hpc : 0 < pc) (hinstr : InstrPositive instr) :
    PositiveMon (Inlining.expand_instr fenv rec ctx pc instr) := by
  have hspc := spcPositive ctx hctx hpc
  cases instr with
  | Inop succ =>
      exact setInstrPositive _ _ hspc (by
        simp [InstrPositive, RTL.instr_uses, instrResults, RegsPositive])
  | Iop op args result succ =>
      apply setInstrPositive _ _ hspc
      constructor
      · exact sregsPositive ctx hctx.2.1 hinstr.1
      · intro reg hmem
        simp only [instrResults, List.mem_singleton] at hmem
        subst reg
        exact sregPositive ctx hctx.2.1
          (hinstr.2 result (by simp [instrResults]))
  | Iload chunk addr args result succ =>
      apply setInstrPositive _ _ hspc
      constructor
      · exact sregsPositive ctx hctx.2.1 hinstr.1
      · intro reg hmem
        simp only [instrResults, List.mem_singleton] at hmem
        subst reg
        exact sregPositive ctx hctx.2.1
          (hinstr.2 result (by simp [instrResults]))
  | Istore chunk addr args source succ =>
      apply setInstrPositive _ _ hspc
      constructor
      · intro reg hmem
        simp only [RTL.instr_uses, List.mem_cons] at hmem
        exact hmem.elim
          (fun heq => heq ▸ sregPositive ctx hctx.2.1
            (hinstr.1 source (by simp [RTL.instr_uses])))
          (sregsPositive ctx hctx.2.1
            (fun r hr => hinstr.1 r (by simp [RTL.instr_uses, hr])) reg)
      · exact hinstr.2
  | Icall sig ros args result succ =>
      have hargs : RegsPositive (match (generalizing := false) ros with
          | .inl reg => reg :: args | .inr _ => args) := by
        cases ros <;> simpa only [RTL.instr_uses] using hinstr.1
      have hresult : 0 < result := hinstr.2 result (by simp [instrResults])
      intro state value state' incr hrun hp
      dsimp only [Inlining.expand_instr] at hrun
      generalize Inlining.can_inline fenv ros = decision at hrun
      cases decision with
      | Cannot_inline =>
          refine setInstrPositive _ _ hspc ?_ state value state' incr hrun hp
          refine ⟨?_, ?_⟩
          · cases ros with
            | inl r => exact srosPositive ctx hctx (.inl r) args hargs
            | inr i => exact srosPositive ctx hctx (.inr i) args hargs
          · intro reg hmem
            simp only [instrResults, List.mem_singleton] at hmem
            subst reg
            exact sregPositive ctx hctx.2.1 hresult
      | Can_inline id callee P Q =>
          rw [P] at hargs
          refine positiveBind
            (inlineCommonPositive fenv rec hrec ctx id callee Q args
              (fun dpc dreg => Inlining.callcontext ctx dpc dreg
                (RTL.max_reg_function callee) callee.fn_stacksize succ result)
              (fun _ _ h1 h2 => ⟨h1, h2, sregPositive ctx hctx.2.1 hresult⟩)
              hfenv hctx (hfenv id callee Q) hargs)
            (fun node => setInstrPositive _ _ hspc (by
              simp [InstrPositive, RTL.instr_uses, instrResults, RegsPositive]))
            state value state' incr hrun hp
  | Itailcall sig ros args =>
      have hargs : RegsPositive (match (generalizing := false) ros with
          | .inl reg => reg :: args | .inr _ => args) := by
        cases ros <;> simpa only [RTL.instr_uses] using hinstr.1
      intro state value state' incr hrun hp
      dsimp only [Inlining.expand_instr] at hrun
      generalize Inlining.can_inline fenv ros = decision at hrun
      cases decision with
      | Cannot_inline =>
          dsimp only at hrun
          cases hret : ctx.retinfo with
          | none =>
              rw [hret] at hrun
              refine setInstrPositive _ _ hspc ?_ state value state' incr hrun hp
              refine ⟨?_, hinstr.2⟩
              cases ros with
              | inl r => exact srosPositive ctx hctx (.inl r) args hargs
              | inr i => exact srosPositive ctx hctx (.inr i) args hargs
          | some retinfo =>
              rcases retinfo with ⟨retpc, retreg⟩
              rw [hret] at hrun
              refine setInstrPositive _ _ hspc ?_ state value state' incr hrun hp
              refine ⟨?_, ?_⟩
              · cases ros with
                | inl r => exact srosPositive ctx hctx (.inl r) args hargs
                | inr i => exact srosPositive ctx hctx (.inr i) args hargs
              · intro reg hmem
                simp only [instrResults, List.mem_singleton] at hmem
                subst reg
                simpa [hret] using hctx.2.2
      | Can_inline id callee P Q =>
          rw [P] at hargs
          refine positiveBind
            (inlineCommonPositive fenv rec hrec ctx id callee Q args
              (fun dpc dreg => Inlining.tailcontext ctx dpc dreg
                (RTL.max_reg_function callee) callee.fn_stacksize)
              (fun _ _ h1 h2 => ⟨h1, h2, hctx.2.2⟩)
              hfenv hctx (hfenv id callee Q) hargs)
            (fun node => setInstrPositive _ _ hspc (by
              simp [InstrPositive, RTL.instr_uses, instrResults, RegsPositive]))
            state value state' incr hrun hp
  | Ibuiltin ef args result succ =>
      apply setInstrPositive _ _ hspc
      exact ⟨sbuiltinArgsPositive ctx hctx hinstr.1,
        sbuiltinResPositive ctx hctx hinstr.2⟩
  | Icond cond args ifso ifnot =>
      apply setInstrPositive _ _ hspc
      exact ⟨sregsPositive ctx hctx.2.1 hinstr.1, hinstr.2⟩
  | Ijumptable reg table =>
      apply setInstrPositive _ _ hspc
      exact ⟨by
        intro r hmem
        simp only [RTL.instr_uses, List.mem_singleton] at hmem
        subst r
        exact sregPositive ctx hctx.2.1
          (hinstr.1 reg (by simp [RTL.instr_uses])), hinstr.2⟩
  | Ireturn result =>
      intro state value state' incr hrun hp
      dsimp only [Inlining.expand_instr] at hrun
      cases hret : ctx.retinfo with
      | none =>
          rw [hret] at hrun
          refine setInstrPositive _ _ hspc ?_ state value state' incr hrun hp
          cases result with
          | none => exact hinstr
          | some reg =>
              constructor
              · intro r hmem
                simp only [CompCert.Coqlib.option_map, RTL.instr_uses,
                  List.mem_singleton] at hmem
                subst r
                exact sregPositive ctx hctx.2.1
                  (hinstr.1 reg (by simp [RTL.instr_uses]))
              · exact hinstr.2
      | some retinfo =>
          rw [hret] at hrun
          refine setInstrPositive _ _ hspc ?_ state value state' incr hrun hp
          exact inlineReturnPositive ctx hctx result retinfo (by
            cases result <;> simpa [RTL.instr_uses] using hinstr.1) (by
              rcases retinfo with ⟨retpc, retreg⟩
              simpa [hret] using hctx.2.2)

private theorem expandCfgPositive (fenv : Inlining.funenv) (ctx : Inlining.context)
    (fn : RTL.function) (hfenv : FenvPositive fenv) (hctx : ContextPositive ctx)
    (hfn : FunctionPositive fn) :
    PositiveMon (Inlining.expand_cfg fenv ctx fn) := by
  rw [Inlining.expand_cfg, Wfsimpl.unroll_Fixm]
  apply positiveBind (requestStackPositive (ctx.dstk + ctx.mstk))
  intro _
  apply ptreeMfoldPositive
  intro pc instr hget
  exact expandInstrPositive fenv _
    (fun fenv' _ ctx' fn' h1 h2 h3 => expandCfgPositive fenv' ctx' fn' h1 h2 h3)
    ctx pc instr hfenv hctx (PTree.get_pos hget) (hfn.2 pc instr hget)
termination_by Inlining.size_fenv fenv
decreasing_by all_goals assumption

private theorem expandFunctionPositive (fenv : Inlining.funenv)
    (fn : RTL.function) (hfenv : FenvPositive fenv)
    (hfn : FunctionPositive fn) :
    ∀ state ctx state' incr, Inlining.expand_function fenv fn state = .R ctx state' incr →
      StatePositive state → StatePositive state' ∧ ContextPositive ctx := by
  intro state ctx state' incr hrun hp
  unfold Inlining.expand_function at hrun
  obtain ⟨dpc, afterNodes, i1, i1', hnodes, hrun⟩ :=
    Inliningspec.bind_inversion _ _ _ _ _ _ _ _ hrun
  have hpNodes := reserveNodesPositive _ _ _ _ _ hnodes hp
  simp only [Inlining.reserve_nodes] at hnodes
  cases hnodes
  obtain ⟨dreg, afterRegs, i2, i2', hregs, hrun⟩ :=
    Inliningspec.bind_inversion _ _ _ _ _ _ _ _ hrun
  have hpRegs := reserveRegsPositive _ _ _ _ _ hregs hpNodes
  simp only [Inlining.reserve_regs] at hregs
  cases hregs
  obtain ⟨_, afterCfg, i3, i3', hcfg, hrun⟩ :=
    Inliningspec.bind_inversion _ _ _ _ _ _ _ _ hrun
  simp only [Inlining.ret] at hrun
  cases hrun
  have hctx : ContextPositive (Inlining.initcontext state.st_nextnode state.st_nextreg
      (RTL.max_reg_function fn) fn.fn_stacksize) := ⟨hp.2.1, hp.1, trivial⟩
  exact ⟨expandCfgPositive fenv _ fn hfenv hctx hfn _ _ _ _ hcfg hpRegs, hctx⟩

private theorem initStatePositive : StatePositive Inlining.initstate := by
  refine ⟨by decide, by decide, ?_⟩
  intro pc instr hget
  change Maps.PTree.get pc (.Leaf : RTL.code) = some instr at hget
  simp [Maps.PTree.get] at hget

theorem inliningFunctionPositive {eligible : Inlining.inlining_info}
    {program : RTL.program} {source target : RTL.function}
    (htrans : Inlining.transf_function
      (Inlining.funenv_program (fun _ => eligible) program) source = .OK target)
    (hp : ProgramPositive program) (hsource : FunctionPositive source) :
    FunctionPositive target := by
  unfold Inlining.transf_function at htrans
  generalize hrun : Inlining.expand_function
    (Inlining.funenv_program (fun _ => eligible) program) source Inlining.initstate = result
    at htrans
  rcases result with ⟨ctx, state, incr⟩
  dsimp only at htrans
  split at htrans
  · cases htrans
    have hfenvPositive : FenvPositive (Inlining.funenv_program (fun _ => eligible) program) := by
      intro id fn hget
      exact Inlining.fenvFunctionPositive hp
        (Inliningspec.funenv_program_compat (fun _ => eligible) program) hget
    obtain ⟨hstate, hctx⟩ := expandFunctionPositive _ source hfenvPositive hsource
      _ _ _ _ hrun initStatePositive
    exact ⟨sregsPositive ctx hctx.2.1 hsource.1, hstate.2.2⟩
  · cases htrans

theorem inliningFundefPositive {eligible : Inlining.inlining_info}
    {program : RTL.program} {source target : RTL.fundef}
    (htrans : Inlining.transf_fundef
      (Inlining.funenv_program (fun _ => eligible) program) source = .OK target)
    (hp : ProgramPositive program) (hsource : FundefPositive source) :
    FundefPositive target := by
  cases source with
  | External ef =>
      simp only [Inlining.transf_fundef, AST.transf_partial_fundef] at htrans
      cases htrans
      trivial
  | Internal fn =>
      simp only [Inlining.transf_fundef, AST.transf_partial_fundef] at htrans
      cases hfn : Inlining.transf_function
        (Inlining.funenv_program (fun _ => eligible) program) fn with
      | Error message => rw [hfn] at htrans; contradiction
      | OK targetFn =>
          rw [hfn] at htrans
          cases htrans
          exact inliningFunctionPositive hfn hp hsource

theorem inliningProgramPositive {eligible : Inlining.inlining_info}
    {program target : RTL.program}
    (htrans : Inlining.transfProgramWith eligible program = .OK target)
    (hp : ProgramPositive program) : ProgramPositive target := by
  unfold Inlining.transfProgramWith Inlining.transf_program at htrans
  apply ofMatchProgram (Linking.match_transform_partial_program _ _ _ htrans) _ hp
  intro _ source targetFd hfd hsource
  exact inliningFundefPositive hfd hp hsource


/-! ## Node positivity (P3 premise of `ValueAnalysis.sound_step_base`)

Every internal function of the inputs of Constprop, CSE and Deadcode has a positive entry point
and positive successors (`ValueAnalysis.genv_nodes_positive`): the inputs of Constprop and CSE are
outputs of Renumber (whose node numbers come from `Postorder.postorder`, or are the default `1`),
and CSE keeps the successors of the instructions (or a subset of them). -/

/-- The generic transport of `genv_nodes_positive` along Rocq's `match_program_gen` (through
`Genv.find_def_match_2`). -/
theorem genvNodesPositiveOfMatch {C : Type} [Linking.Linker C]
    {matchFun : C → RTL.fundef → RTL.fundef → Prop} {matchVar : Unit → Unit → Prop} {ctx : C}
    {p tp : RTL.program} (hmatch : Linking.match_program_gen matchFun matchVar ctx p tp)
    (hfun : ∀ b cu fd tf, Globalenvs.Genv.find_funct_ptr (Globalenvs.Genv.globalenv p) b = some fd →
      matchFun cu fd (.Internal tf) → ValueAnalysis.function_nodes_positive tf) :
    ValueAnalysis.genv_nodes_positive (Globalenvs.Genv.globalenv tp) := by
  intro block tf htarget
  have hrel := Globalenvs.Genv.find_def_match_2 hmatch block
  unfold Globalenvs.Genv.find_funct_ptr at htarget
  cases htdef : Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv tp) block with
  | none => simp [htdef] at htarget
  | some targetGd =>
      rw [htdef] at htarget hrel
      cases targetGd with
      | Gvar targetVar => simp at htarget
      | Gfun targetFun =>
          simp at htarget
          subst targetFun
          cases hsd : Globalenvs.Genv.find_def (Globalenvs.Genv.globalenv _) block with
          | none => rw [hsd] at hrel; cases hrel
          | some sourceGd =>
              rw [hsd] at hrel
              cases hrel with
              | option_rel_some _ _ hgd =>
                  cases hgd with
                  | match_globdef_fun _ hfunctions =>
                      exact hfun block _ _ tf (by simp [Globalenvs.Genv.find_funct_ptr, hsd])
                        hfunctions

private theorem renumPcPositive {pnum : Maps.PTree positive}
    (hp : ∀ x n, Maps.PTree.get x pnum = some n → 1 ≤ n) (pc : RTL.node) :
    0 < Renumber.renum_pc pnum pc := by
  unfold Renumber.renum_pc
  split
  · rename_i n hn; exact hp _ _ hn
  · exact Nat.one_pos

private theorem renumInstrNodesPositive {pnum : Maps.PTree positive}
    (hp : ∀ x n, Maps.PTree.get x pnum = some n → 1 ≤ n) (instr : RTL.instruction) :
    ∀ s, s ∈ successors_instr (Renumber.renum_instr pnum instr) → 0 < s := by
  intro s hs
  cases instr <;> simp [Renumber.renum_instr, successors_instr] at hs
  all_goals first
    | (subst hs; exact renumPcPositive hp _)
    | (rcases hs with rfl | rfl <;> exact renumPcPositive hp _)
    | (obtain ⟨pc, _, rfl⟩ := hs; exact renumPcPositive hp _)

private theorem foldRenumNodesPositive {pnum : Maps.PTree positive}
    (hp : ∀ x n, Maps.PTree.get x pnum = some n → 1 ≤ n)
    (entries : List (RTL.node × RTL.instruction)) (acc : RTL.code)
    (hacc : ∀ {pc instr}, acc.get pc = some instr →
      ∀ s, s ∈ successors_instr instr → 0 < s) :
    ∀ {pc instr},
      (entries.foldl (fun code entry =>
        Renumber.renum_node pnum code entry.1 entry.2) acc).get pc = some instr →
      ∀ s, s ∈ successors_instr instr → 0 < s := by
  induction entries generalizing acc with
  | nil => exact hacc
  | cons entry entries ih =>
      apply ih (acc := Renumber.renum_node pnum acc entry.1 entry.2)
      intro pc instr hget
      unfold Renumber.renum_node at hget
      cases hnum : pnum.get entry.1 with
      | none =>
          simp only [hnum] at hget
          exact hacc hget
      | some newPc =>
          simp only [hnum] at hget
          by_cases hnew : 1 ≤ newPc
          · by_cases heq : pc = newPc
            · subst pc
              rw [Maps.PTree.gss _ hnew _ _] at hget
              cases hget
              exact renumInstrNodesPositive hp _
            · rw [Maps.PTree.gso _ _ _ _ heq] at hget
              exact hacc hget
          · have hz : newPc = 0 := Nat.eq_zero_of_not_pos hnew
            subst newPc
            exact hacc (by simpa [Maps.PTree.set.eq_def] using hget)

/-- Renumber's output functions are node-positive (for any input). -/
theorem renumberFunctionNodesPositive (fn : RTL.function) :
    ValueAnalysis.function_nodes_positive (Renumber.transf_function fn) := by
  have hp : ∀ x n, Maps.PTree.get x (Renumber.pnum fn) = some n → 1 ≤ n :=
    fun _ _ h => Postorder.postorderPositive h
  constructor
  · exact renumPcPositive hp _
  · intro pc instr hget
    exact foldRenumNodesPositive hp fn.fn_code.elements Maps.PTree.empty
      (fun hnone => by simp [Maps.PTree.empty, Maps.PTree.get] at hnone) hget

/-- Renumber's output programs are node-positive (for any input). -/
theorem renumberNodesPositive {p tp : RTL.program} (hmatch : Renumberproof.match_prog p tp) :
    ValueAnalysis.genv_nodes_positive (Globalenvs.Genv.globalenv tp) := by
  apply genvNodesPositiveOfMatch hmatch
  intro b _ fd tf _ hfd
  cases fd with
  | Internal fn =>
      simp only [Renumber.transf_fundef, Renumber.transf_fundef, AST.transf_fundef] at hfd
      cases hfd
      exact renumberFunctionNodesPositive fn
  | External ef =>
      simp [Renumber.transf_fundef, Renumber.transf_fundef, AST.transf_fundef] at hfd

/-- CSE keeps the successors of an instruction, or a subset of them (`Icond` folded to `Inop`). -/
theorem cseTransfInstrSuccessors (dm : defmap) (numbering : CSEdomain.numbering)
    (instr : RTL.instruction) :
    ∀ s, s ∈ successors_instr (CSE.transf_instr dm numbering instr) →
      s ∈ successors_instr instr := by
  intro s hs
  unfold CSE.transf_instr at hs
  cases instr <;> simp only at hs <;> (repeat' split at hs) <;> simp_all [successors_instr]

/-- CSE preserves node positivity (from Rocq's `CSEproof.match_prog`, as used by
`driver/Compiler.lean`). -/
theorem cseNodesPositive_of_match {p tp : RTL.program} (hmatch : CSEproof.match_prog p tp)
    (hp : ValueAnalysis.genv_nodes_positive (Globalenvs.Genv.globalenv p)) :
    ValueAnalysis.genv_nodes_positive (Globalenvs.Genv.globalenv tp) := by
  apply genvNodesPositiveOfMatch hmatch
  intro b cu fd tf hfind hfd
  cases fd with
  | External ef =>
      simp [CSE.transf_fundef, AST.transf_partial_fundef] at hfd
  | Internal fn =>
      simp only [CSE.transf_fundef, AST.transf_partial_fundef] at hfd
      cases ht : CSE.transf_function (AST.prog_defmap cu) (ValueAnalysis.romem_for cu) fn with
      | Error message => rw [ht] at hfd; contradiction
      | OK targetFn =>
          rw [ht] at hfd
          cases hfd
          obtain ⟨approxs, _, rfl⟩ := cseTransfFunctionSuccess ht
          have hsrc := hp b fn hfind
          refine ⟨hsrc.1, ?_⟩
          intro pc instr hget s hs
          change (CSE.transf_code (AST.prog_defmap cu) approxs fn.fn_code).get pc = some instr at hget
          simp only [CSE.transf_code, CSE.transf_code, Maps.PTree.gmap, Coqlib.option_map] at hget
          cases hsource : fn.fn_code.get pc with
          | none => simp [hsource] at hget
          | some sourceInstr =>
              simp only [hsource, Option.map_some] at hget
              cases hget
              exact hsrc.2 pc sourceInstr hsource s (cseTransfInstrSuccessors _ _ _ s hs)

/-- CSE preserves node positivity. -/
theorem cseNodesPositive {p tp : RTL.program} (htrans : CSE.transf_program p = .OK tp)
    (hp : ValueAnalysis.genv_nodes_positive (Globalenvs.Genv.globalenv p)) :
    ValueAnalysis.genv_nodes_positive (Globalenvs.Genv.globalenv tp) :=
  cseNodesPositive_of_match (CSEproof.transf_program_match _ _ htrans) hp

end CompCert.RTLProgramPositive

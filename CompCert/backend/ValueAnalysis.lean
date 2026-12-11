/- *********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- *********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.lib.Coqlib
import CompCert.lib.Maps
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.lib.Lattice
import CompCert.backend.Kildall
import CompCert.driver.Compopts
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.common.Globalenvs
import CompCert.common.Linking
import CompCert.common.Builtins
import CompCert.backend.Registers
import CompCert.backend.RTL
import CompCert.backend.ValueDomain
import CompCert.x86.ValueAOp
import CompCert.backend.Liveness

-- Lean port of CompCert 3.17 backend/ValueAnalysis.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.ValueAnalysis

-- Rocq: From Coq Require Import FunInd.
-- Rocq: Require Import Coqlib Maps Integers Floats Lattice Kildall.
-- Rocq: Require Import Compopts AST Linking.
-- Rocq: Require Import Values Memory Globalenvs Builtins Events.
-- Rocq: Require Import Registers Op RTL.
-- Rocq: Require Import ValueDomain ValueAOp Liveness.
-- (`tt` is `()`.)
open CompCert.Coqlib CompCert.Maps CompCert.Integers CompCert.Floats CompCert.Lattice
  CompCert.Kildall CompCert.Compopts CompCert.AST CompCert.Linking CompCert.Values
  CompCert.Globalenvs CompCert.Builtins CompCert.Events CompCert.Registers CompCert.Op CompCert.RTL
  CompCert.ValueDomain CompCert.ValueAOp CompCert.Liveness
open CompCert.Memdata CompCert.Memtype
open CompCert.Mem (mem)
open CompCert.AST.memory_chunk (Mbool Mint8signed Mint8unsigned Mint16signed Mint16unsigned Mint32 Mint64
  Mfloat32 Mfloat64 Many32 Many64 Mptr)

/-! # The dataflow analysis -/

def areg (ae : aenv) (r : reg) : aval := AE.get r ae

def aregs (ae : aenv) (rl : List reg) : List aval := List.map (areg ae) rl

/-! Analysis of function calls.  We treat specially the case where
  neither the arguments nor the global variables point within the
  stack frame of the current function.  In this case, no pointer
  within the stack frame escapes during the call. -/

def mafter_public_call : amem := mtop

def mafter_private_call (am_before : amem) : amem :=
  { am_stack := am_before.am_stack,
    am_glob := PTree.empty,
    am_nonstack := Nonstack,
    am_top := plub (ab_summary (am_stack am_before)) Nonstack }

def analyze_call (am : amem) (aargs : List aval) :=
  if pincl am.am_nonstack Nonstack
  && List.all aargs (fun av => vpincl av Nonstack)
  then (Ifptr Nonstack, mafter_private_call am)
  else (Vtop, mafter_public_call)

def transfer_call (ae : aenv) (am : amem) (args : List reg) (res : reg) :=
  let (av, am') := analyze_call am (aregs ae args)
  VA.State (AE.set res av ae) am'

/-! Analysis of builtins. -/

def abuiltin_arg (ae : aenv) (am : amem) (rm : romem) (ba : builtin_arg reg) : aval :=
  match ba with
  | .BA r => areg ae r
  | .BA_int n => I n
  | .BA_long n => L n
  | .BA_float n => F n
  | .BA_single n => FS n
  | .BA_loadstack chunk ofs => loadv chunk rm am (Ptr (Stk ofs))
  | .BA_addrstack ofs => Ptr (Stk ofs)
  | .BA_loadglobal chunk id ofs => loadv chunk rm am (Ptr (Gl id ofs))
  | .BA_addrglobal id ofs => Ptr (Gl id ofs)
  | .BA_splitlong hi lo => longofwords (abuiltin_arg ae am rm hi) (abuiltin_arg ae am rm lo)
  | .BA_addptr ba1 ba2 =>
      let v1 := abuiltin_arg ae am rm ba1
      let v2 := abuiltin_arg ae am rm ba2
      if Archi.ptr64 then addl v1 v2 else add v1 v2

def set_builtin_res (br : builtin_res reg) (av : aval) (ae : aenv) : aenv :=
  match br with
  | .BR r => AE.set r av ae
  | _ => ae

def transfer_builtin_default
    (ae : aenv) (am : amem) (rm : romem)
    (args : List (builtin_arg reg)) (res : builtin_res reg) :=
  let (av, am') := analyze_call am (List.map (abuiltin_arg ae am rm) args)
  VA.State (set_builtin_res res av ae) am'

def eval_static_builtin_function
    (ae : aenv) (am : amem) (rm : romem)
    (bf : builtin_function) (args : List (builtin_arg reg)) :=
  match builtin_function_sem bf
          (List.map val_of_aval (List.map (abuiltin_arg ae am rm) args)) with
  | some v => aval_of_val v
  | none => none

def transfer_builtin
    (ae : aenv) (am : amem) (rm : romem) (ef : external_function)
    (args : List (builtin_arg reg)) (res : builtin_res reg) :=
  match ef, args with
  | .EF_vload chunk, [addr] =>
      let aaddr := abuiltin_arg ae am rm addr
      let a :=
        if va_strict ()
        then vlub (loadv chunk rm am aaddr) (vnormalize chunk (Ifptr Glob))
        else vnormalize chunk Vtop
      VA.State (set_builtin_res res a ae) am
  | .EF_vstore chunk, [addr, v] =>
      let aaddr := abuiltin_arg ae am rm addr
      let av := abuiltin_arg ae am rm v
      let am' := storev chunk am aaddr av
      VA.State (set_builtin_res res ntop ae) (mlub am am')
  | .EF_memcpy sz _al, [dst, src] =>
      let adst := abuiltin_arg ae am rm dst
      let asrc := abuiltin_arg ae am rm src
      let p := loadbytes am rm (aptr_of_aval asrc)
      let am' := storebytes am (aptr_of_aval adst) sz p
      VA.State (set_builtin_res res ntop ae) am'
  | .EF_annot _ _ _, _ | .EF_debug _ _ _, _ =>
      VA.State (set_builtin_res res ntop ae) am
  | .EF_annot_val _ _ _, [v] =>
      let av := abuiltin_arg ae am rm v
      VA.State (set_builtin_res res av ae) am
  | .EF_builtin name sg, _ =>
      match lookup_builtin_function name sg with
      | some bf =>
          match eval_static_builtin_function ae am rm bf args with
          | some av => VA.State (set_builtin_res res av ae) am
          | none => transfer_builtin_default ae am rm args res
      | none => transfer_builtin_default ae am rm args res
  | _, _ =>
      transfer_builtin_default ae am rm args res

/-- The transfer function for one instruction.  Given the abstract state
  "before" the instruction, computes the abstract state "after". -/
def transfer (f : function) (rm : romem) (pc : node) (ae : aenv) (am : amem) : VA.t :=
  match PTree.get pc f.fn_code with
  | none =>
      VA.Bot
  | some (.Inop _s) =>
      VA.State ae am
  | some (.Iop op args res _s) =>
      let a := eval_static_operation op (aregs ae args)
      VA.State (AE.set res a ae) am
  | some (.Iload chunk addr args dst _s) =>
      let a := loadv chunk rm am (eval_static_addressing addr (aregs ae args))
      VA.State (AE.set dst a ae) am
  | some (.Istore chunk addr args src _s) =>
      let am' := storev chunk am (eval_static_addressing addr (aregs ae args)) (areg ae src)
      VA.State ae am'
  | some (.Icall _sig _ros args res _s) =>
      transfer_call ae am args res
  | some (.Itailcall _sig _ros _args) =>
      VA.Bot
  | some (.Ibuiltin ef args res _s) =>
      transfer_builtin ae am rm ef args res
  | some (.Icond _cond _args _s1 _s2) =>
      VA.State ae am
  | some (.Ijumptable _arg _tbl) =>
      VA.State ae am
  | some (.Ireturn _arg) =>
      VA.Bot

/-- A wrapper on `transfer` that removes information associated with
  dead registers, so as to reduce the sizes of abstract states. -/
def transfer' (f : function) (lastuses : PTree.t (List reg)) (rm : romem)
    (pc : node) (before : VA.t) : VA.t :=
  match before with
  | VA.Bot => VA.Bot
  | VA.State ae am =>
      match transfer f rm pc ae am with
      | VA.Bot => VA.Bot
      | VA.State ae' am' =>
          let ae'' :=
            match PTree.get pc lastuses with
            | none => ae'
            | some regs => eforget regs ae'
          VA.State ae'' am'

/-! The forward dataflow analysis. -/

/-! Lean: `Module DS := Dataflow_Solver(VA)(NodeSetForward)` (CONVENTIONS §5). -/
namespace DS
abbrev L := VA.instSEMILATTICE
abbrev NS := NodeSetForward.instNODE_SET
abbrev fixpoint {A : Type} (code : PTree.t A) (successors : A → List positive)
    (transf : positive → VA.t → VA.t) (ep : positive) (ev : VA.t) : Option (PMap.t VA.t) :=
  Dataflow_Solver.fixpoint L NS code successors transf ep ev
abbrev fixpoint_solution {A : Type} := @Dataflow_Solver.fixpoint_solution L NS A
abbrev fixpoint_entry {A : Type} := @Dataflow_Solver.fixpoint_entry L NS A
abbrev fixpoint_invariant {A : Type} := @Dataflow_Solver.fixpoint_invariant L NS A
end DS

def mfunction_entry : amem :=
  { am_stack := ablock_init Pbot,
    am_glob := PTree.empty,
    am_nonstack := Nonstack,
    am_top := Nonstack }

def analyze (rm : romem) (f : function) : PMap.t VA.t :=
  let lu := Liveness.last_uses f
  let entry := VA.State (einit_regs f.fn_params f.fn_sig.sig_args) mfunction_entry
  match DS.fixpoint f.fn_code successors_instr (transfer' f lu rm)
                    f.fn_entrypoint entry with
  | none => PMap.init (VA.State AE.top mtop)
  | some res => res

/-! Constructing the approximation of read-only globals -/

def store_init_data (ab : ablock) (p : Int) (id : init_data) : ablock :=
  match id with
  | .Init_int8 n => ablock_store Mint8unsigned ab p (I n)
  | .Init_int16 n => ablock_store Mint16unsigned ab p (I n)
  | .Init_int32 n => ablock_store Mint32 ab p (I n)
  | .Init_int64 n => ablock_store Mint64 ab p (L n)
  | .Init_float32 n => ablock_store Mfloat32 ab p
                        (if propagate_float_constants () then FS n else ntop)
  | .Init_float64 n => ablock_store Mfloat64 ab p
                        (if propagate_float_constants () then F n else ntop)
  | .Init_addrof symb ofs => ablock_store Mptr ab p (Ptr (Gl symb ofs))
  | .Init_space _n => ab

def store_init_data_list (ab : ablock) (p : Int) (idl : List init_data) : ablock :=
  match idl with
  | [] => ab
  | id :: idl' => store_init_data_list (store_init_data ab p id) (p + init_data_size id) idl'

/-! When CompCert is used in separate compilation mode, the `gvar_init`
  initializer attached to a readonly global variable may not correspond
  to the actual initial value of this global.  This occurs in two cases:
- an `extern const` variable, which is represented by `gvar_init = nil`;
- a `const` variable without an explicit initializer, which is treated
  by the linker as a "common" symbol, and is represented by
  `gvar_init = Init_space sz :: nil`.

In both cases, the variable can be defined and initialized in another
compilation unit which is later linked with the current compilation unit. -/

def definitive_initializer (init : List init_data) : Bool :=
  match init with
  | [] => false
  | [.Init_space _] => false
  | _ => true

def alloc_global (rm : romem) (idg : ident × globdef fundef Unit) : romem :=
  match idg with
  | (id, .Gfun _f) =>
      PTree.remove id rm
  | (id, .Gvar v) =>
      if v.gvar_readonly && !v.gvar_volatile && definitive_initializer v.gvar_init
      then PTree.set id (store_init_data_list (ablock_init Pbot) 0 v.gvar_init) rm
      else PTree.remove id rm

def romem_for (p : program) : romem :=
  List.foldl alloc_global (PTree.empty) p.prog_defs

/-! # Soundness proof -/

/-! Properties of the dataflow solution. -/

theorem analyze_entrypoint :
    ∀ rm f vl m bc, 0 < f.fn_entrypoint →
    (∀ v, v ∈ vl → vmatch bc v (Ifptr Nonstack)) →
    Val.has_argtype_list vl f.fn_sig.sig_args →
    mmatch bc m mfunction_entry →
    ∃ ae am,
       (analyze rm f) !! (fn_entrypoint f) = VA.State ae am
    ∧ ematch bc (init_regs vl (fn_params f)) ae
    ∧ mmatch bc m am := by
  intro rm f vl m bc hep H H0 H1
  unfold analyze
  dsimp only
  cases FIX : DS.fixpoint f.fn_code successors_instr (transfer' f (Liveness.last_uses f) rm)
      f.fn_entrypoint (VA.State (einit_regs f.fn_params f.fn_sig.sig_args) mfunction_entry) with
  | some res =>
    dsimp only
    have A : VA.ge (res !! f.fn_entrypoint)
        (VA.State (einit_regs f.fn_params f.fn_sig.sig_args) mfunction_entry) :=
      DS.fixpoint_entry _ _ _ _ _ _ hep FIX
    generalize res !! f.fn_entrypoint = R at A ⊢
    cases R with
    | Bot => cases A
    | State ae am =>
      obtain ⟨A1, A2⟩ := A
      exact ⟨ae, am, rfl, ematch_ge bc _ _ _ (ematch_init bc _ _ _ H0 H) A1, A2 bc m H1⟩
  | none =>
    dsimp only
    refine ⟨AE.top, mtop, PMap.gi _ _, ?_, mmatch_top' bc _ _ H1⟩
    exact ematch_ge bc _ _ _ (ematch_init bc _ _ _ H0 H) (AE.ge_top _)

theorem analyze_successor :
    ∀ f n ae am instr s rm ae' am', 0 < s →
    (analyze rm f) !! n = VA.State ae am →
    PTree.get n f.fn_code = some instr →
    s ∈ successors_instr instr →
    transfer f rm n ae am = VA.State ae' am' →
    VA.ge ((analyze rm f) !! s) (transfer f rm n ae am) := by
  intro f n ae am instr s rm ae' am' hs H H0 H1 H2
  unfold analyze at H ⊢
  dsimp only at H ⊢
  revert H
  cases FIX : DS.fixpoint f.fn_code successors_instr (transfer' f (Liveness.last_uses f) rm)
      f.fn_entrypoint (VA.State (einit_regs f.fn_params f.fn_sig.sig_args) mfunction_entry) with
  | some res =>
    intro H
    dsimp only at H ⊢
    have A : VA.ge (res !! s) (transfer' f (Liveness.last_uses f) rm n (res !! n)) :=
      DS.fixpoint_solution _ _ _ _ _ _ _ _ _ hs FIX H0 H1 (fun _ => VA.eq_refl VA.Bot)
    rw [H] at A
    unfold transfer' at A
    dsimp only at A
    rw [H2] at A ⊢
    dsimp only at A
    revert A
    cases PTree.get n (Liveness.last_uses f) with
    | none => intro A; exact A
    | some regs =>
      intro A
      exact VA.ge_trans _ _ _ A ⟨eforget_ge _ _, fun _ _ h => h⟩
  | none =>
    intro _
    dsimp only
    rw [H2, PMap.gi]
    exact ⟨AE.ge_top _, fun bc m h => mmatch_top' bc _ _ h⟩

theorem analyze_succ :
    ∀ e m rm f n ae am instr s ae' am' bc, 0 < s →
    (analyze rm f) !! n = VA.State ae am →
    PTree.get n f.fn_code = some instr →
    s ∈ successors_instr instr →
    transfer f rm n ae am = VA.State ae' am' →
    ematch bc e ae' →
    mmatch bc m am' →
    ∃ ae'' am'',
       (analyze rm f) !! s = VA.State ae'' am''
    ∧ ematch bc e ae''
    ∧ mmatch bc m am'' := by
  intro e m rm f n ae am instr s ae' am' bc hs H H0 H1 H2 H3 H4
  have A := analyze_successor _ _ _ _ _ _ _ _ _ hs H H0 H1 H2
  rw [H2] at A
  generalize (analyze rm f) !! s = R at A ⊢
  cases R with
  | Bot => cases A
  | State ae'' am'' =>
    obtain ⟨A1, A2⟩ := A
    exact ⟨ae'', am'', rfl, ematch_ge bc _ _ _ H3 A1, A2 bc m H4⟩

/-! ## Analysis of registers and builtin arguments -/

theorem areg_sound :
    ∀ bc e ae r, ematch bc e ae → vmatch bc (e#r) (areg ae r) := by
  intro bc e ae r H; exact H r

theorem aregs_sound :
    ∀ bc e ae rl, ematch bc e ae → list_forall2 (vmatch bc) (e##rl) (aregs ae rl) := by
  intro bc e ae rl H
  induction rl with
  | nil => exact list_forall2_nil
  | cons r rl ih => exact list_forall2_cons _ _ _ _ (areg_sound _ _ _ _ H) ih

-- Rocq: Global Hint Resolve areg_sound aregs_sound: va.

theorem abuiltin_arg_sound :
    ∀ bc (ge : genv) rs sp m ae rm am,
    ematch bc rs ae →
    romatch bc m rm →
    mmatch bc m am →
    genv_match bc ge →
    bc sp = BCstack →
    ∀ a v,
    Events.eval_builtin_arg (ge : Senv.t) (fun r => rs#r) (Vptr sp Ptrofs.zero) m a v →
    vmatch bc v (abuiltin_arg ae am rm a) := by
  intro bc ge rs sp m ae rm am EM RM MM GM SP a v H
  induction H with
  | eval_BA x => exact EM x
  | eval_BA_int n => exact vmatch_i
  | eval_BA_long n => exact vmatch_l
  | eval_BA_float n => exact vmatch_f
  | eval_BA_single n => exact vmatch_s
  | eval_BA_loadstack chunk ofs v h =>
    refine loadv_sound bc _ _ _ _ _ _ _ h RM MM ?_
    simp only [Val.offset_ptr, Ptrofs.add_zero_l]
    exact vmatch_ptr (pmatch_stk SP)
  | eval_BA_addrstack ofs =>
    simp only [Val.offset_ptr, Ptrofs.add_zero_l]
    exact vmatch_ptr (pmatch_stk SP)
  | eval_BA_loadglobal chunk id ofs v h =>
    exact loadv_sound bc _ _ _ _ _ _ _ h RM MM (symbol_address_sound bc ge id ofs GM)
  | eval_BA_addrglobal id ofs =>
    exact symbol_address_sound bc ge id ofs GM
  | eval_BA_splitlong hi lo vhi vlo _ _ ih1 ih2 =>
    exact longofwords_sound bc _ _ _ _ ih1 ih2
  | eval_BA_addptr left right vleft vright _ _ ih1 ih2 =>
    dsimp only [abuiltin_arg]
    by_cases h : Archi.ptr64 = true
    · simp only [h, if_true]; exact addl_sound bc _ _ _ _ ih1 ih2
    · simp only [h, Bool.false_eq_true, if_false]; exact add_sound bc _ _ _ _ ih1 ih2

theorem abuiltin_args_sound :
    ∀ bc (ge : genv) rs sp m ae rm am,
    ematch bc rs ae →
    romatch bc m rm →
    mmatch bc m am →
    genv_match bc ge →
    bc sp = BCstack →
    ∀ al vl,
    Events.eval_builtin_args (ge : Senv.t) (fun r => rs#r) (Vptr sp Ptrofs.zero) m al vl →
    list_forall2 (vmatch bc) vl (List.map (abuiltin_arg ae am rm) al) := by
  intro bc ge rs sp m ae rm am EM RM MM GM SP al vl H
  induction H with
  | list_forall2_nil => exact list_forall2_nil
  | list_forall2_cons arg v args values h _ ih =>
    exact list_forall2_cons _ _ _ _ (abuiltin_arg_sound _ _ _ _ _ _ _ _ EM RM MM GM SP _ _ h) ih

theorem set_builtin_res_sound :
    ∀ bc rs ae v av res,
    ematch bc rs ae →
    vmatch bc v av →
    ematch bc (regmap_setres res v rs) (set_builtin_res res av ae) := by
  intro bc rs ae v av res H H0
  cases res with
  | BR r => exact ematch_update bc _ _ _ _ _ H H0
  | _ => exact H

theorem eval_static_builtin_function_sound :
    ∀ bc (ge : genv) rs sp m ae rm am (bf : builtin_function) al vl v va,
    ematch bc rs ae →
    romatch bc m rm →
    mmatch bc m am →
    genv_match bc ge →
    bc sp = BCstack →
    Events.eval_builtin_args (ge : Senv.t) (fun r => rs#r) (Vptr sp Ptrofs.zero) m al vl →
    eval_static_builtin_function ae am rm bf al = some va →
    builtin_function_sem bf vl = some v →
    vmatch bc v va := by
  intro bc ge rs sp m ae rm am bf al vl v va H H0 H1 H2 H3 H4 H5 H6
  unfold eval_static_builtin_function at H5
  have VMA := abuiltin_args_sound _ _ _ _ _ _ _ _ H H0 H1 H2 H3 _ _ H4
  generalize List.map (abuiltin_arg ae am rm) al = vla at VMA H5
  revert H5
  cases A : builtin_function_sem bf (List.map val_of_aval vla) with
  | none => intro H5; cases H5
  | some v0 =>
    intro H5
    have LD : Val.lessdef v0 v := by
      apply (val_inject_lessdef _ _).mpr
      have J := (builtin_function_sem bf).bs_inject _ _ _
        ((val_inject_list_lessdef _ _).mp (list_val_of_aval_sound bc _ _ VMA))
      have A' : (builtin_function_sem bf).bs_sem (List.map val_of_aval vla) = some v0 := A
      have H6' : (builtin_function_sem bf).bs_sem vl = some v := H6
      rw [A', H6'] at J
      exact J
    cases LD with
    | lessdef_refl => exact aval_of_val_sound bc _ _ H5
    | lessdef_undef => cases H5

/-! ## Constructing block classifications -/

def bc_nostack (bc : block_classification) : Prop :=
  ∀ b, bc b ≠ BCstack

section NOSTACK

variable (bc : block_classification)
variable (NOSTACK : bc_nostack bc)
include NOSTACK

theorem pmatch_no_stack : ∀ b ofs p, pmatch bc b ofs p → pmatch bc b ofs Nonstack := by
  intro b ofs p H
  cases H with
  | pmatch_gl h => exact pmatch_nonstack (by rw [h]; nofun) (by rw [h]; nofun)
  | pmatch_glo h => exact pmatch_nonstack (by rw [h]; nofun) (by rw [h]; nofun)
  | pmatch_glob h => exact pmatch_nonstack (by rw [h]; nofun) (by rw [h]; nofun)
  | pmatch_stk h => exact absurd h (NOSTACK _)
  | pmatch_stack h => exact absurd h (NOSTACK _)
  | pmatch_nonstack h1 h2 => exact pmatch_nonstack h1 h2
  | pmatch_top h => exact pmatch_nonstack (NOSTACK _) h

theorem vmatch_no_stack : ∀ v x, vmatch bc v x → vmatch bc v (Ifptr Nonstack) := by
  intro v x H
  apply vmatch_ifptr
  intro b ofs e; subst e
  cases H with
  | vmatch_ptr h => exact pmatch_no_stack bc NOSTACK _ _ _ h
  | vmatch_ifptr_p h => exact pmatch_no_stack bc NOSTACK _ _ _ h

theorem smatch_no_stack : ∀ m b p, smatch bc m b p → smatch bc m b Nonstack := by
  intro m b p H
  obtain ⟨A, B⟩ := H
  constructor
  · intro chunk ofs v h; exact vmatch_no_stack bc NOSTACK _ _ (A _ _ _ h)
  · intro ofs b' ofs' q i h; exact pmatch_no_stack bc NOSTACK _ _ _ (B _ _ _ _ _ h)

theorem mmatch_no_stack : ∀ m am astk,
    mmatch bc m am → mmatch bc m (⟨astk, PTree.empty, Nonstack, Nonstack⟩ : amem) := by
  intro m am astk H
  obtain ⟨S, G, N, T, B⟩ := H
  constructor
  · intro b h; exact absurd h (NOSTACK b)
  · intro id ab b _ h; rw [PTree.gempty] at h; cases h
  · intro b h1 h2; exact smatch_no_stack bc NOSTACK _ _ _ (N _ h1 h2)
  · intro b h; exact smatch_no_stack bc NOSTACK _ _ _ (T _ h)
  · exact B

end NOSTACK

/-! ## Construction 1: allocating the stack frame at function entry -/

-- Rocq: Ltac splitall := repeat (match goal with |- _ /\ _ => split end).

theorem allocate_stack :
    ∀ m sz m' sp bc (ge : genv) rm am,
    Mem.alloc m 0 sz = (m', sp) →
    genv_match bc ge →
    romatch bc m rm →
    mmatch bc m am →
    bc_nostack bc →
    ∃ bc' : block_classification,
       bc_incr bc bc'
    ∧ bc' sp = BCstack
    ∧ genv_match bc' ge
    ∧ romatch bc' m' rm
    ∧ mmatch bc' m' mfunction_entry
    ∧ (∀ b, Plt b sp → bc' b = bc b)
    ∧ (∀ v x, vmatch bc v x → vmatch bc' v (Ifptr Nonstack)) := by
  intro m sz m' sp bc ge rm am ALLOC GENV RO MM NOSTACK
  have NB := Mem.nextblock_alloc ALLOC
  have SP := Mem.alloc_result ALLOC
  have SPINVALID : bc sp = BCinvalid := by
    rw [SP]; exact bc_below_invalid _ _ _ (Plt_strict _) MM.mmatch_below
  /- Part 1: constructing bc' -/
  let f : block → block_class := fun b => if b = sp then BCstack else bc b
  have F_stack : ∀ b1 b2, f b1 = BCstack → f b2 = BCstack → b1 = b2 := by
    have H : ∀ b, f b = BCstack → b = sp := by
      intro b h; simp only [f] at h; split at h
      · assumption
      · exact absurd h (NOSTACK b)
    intro b1 b2 h1 h2; rw [H _ h1, H _ h2]
  have F_glob : ∀ b1 b2 id, f b1 = BCglob id → f b2 = BCglob id → b1 = b2 := by
    have H : ∀ b id, f b = BCglob id → bc b = BCglob id := by
      intro b id h; simp only [f] at h; split at h
      · cases h
      · exact h
    intro b1 b2 id h1 h2; exact bc.bc_glob _ _ _ (H _ _ h1) (H _ _ h2)
  let bc' : block_classification := ⟨f, F_stack, F_glob⟩
  have E1 : ∀ b, b ≠ sp → bc' b = bc b := by
    intro b e; show (if b = sp then BCstack else bc b) = bc b; rw [if_neg e]
  have E2 : bc' sp = BCstack := by
    show (if sp = sp then BCstack else bc sp) = BCstack; rw [if_pos rfl]
  have BC'EQ : ∀ b, bc b ≠ BCinvalid → bc' b = bc b := by
    intro b h; apply E1; intro e; subst e; exact h SPINVALID
  have INCR : bc_incr bc bc' := fun b h => BC'EQ b h
  /- Part 2: invariance properties -/
  have SM : ∀ b p, bc b ≠ BCinvalid → smatch bc m b p → smatch bc' m' b Nonstack := by
    intro b p H H0
    apply smatch_incr bc bc' INCR
    apply smatch_inv bc _ _ _ _ (smatch_no_stack bc NOSTACK _ _ _ H0)
    intro ofs n _
    exact Mem.loadbytes_alloc_unchanged ALLOC _ _ _ (MM.mmatch_below _ H)
  have SMSTACK : smatch bc' m' sp Pbot := by
    constructor
    · intro chunk ofs v h
      have := Mem.load_alloc_same ALLOC _ _ _ h; subst this; exact vmatch_ifptr_undef
    · intro ofs b' ofs' q i h
      have := Mem.loadbytes_alloc_same ALLOC _ _ _ _ h (List.mem_singleton_self _)
      cases this
  /- Conclusions -/
  refine ⟨bc', INCR, E2, ?_, ?_, ?_, ?_, ?_⟩
  · -- genv match
    apply genv_match_exten ge bc bc' GENV
    · intro b id
      by_cases e : b = sp
      · subst e; rw [E2, SPINVALID]; exact ⟨nofun, nofun⟩
      · rw [E1 _ e]
    · intro b h
      by_cases e : b = sp
      · subst e; rw [SPINVALID] at h; cases h
      · rw [E1 _ e]; exact h
  · -- romatch
    apply romatch_exten bc bc' _ _ (romatch_alloc bc _ _ _ _ _ _ ALLOC MM.mmatch_below RO)
    intro b id
    by_cases e : b = sp
    · subst e; rw [E2, SPINVALID]; exact ⟨nofun, nofun⟩
    · rw [E1 _ e]
  · -- mmatch
    constructor
    · -- stack
      intro b h
      apply ablock_init_sound
      by_cases e : b = sp
      · subst e; exact SMSTACK
      · rw [E1 _ e] at h; exact absurd h (NOSTACK b)
    · -- globals
      intro id ab b _ h; dsimp only [mfunction_entry] at h; rw [PTree.gempty] at h; cases h
    · -- nonstack
      intro b h1 h2
      by_cases e : b = sp
      · subst e; exact absurd E2 h1
      · rw [E1 _ e] at h1 h2
        exact SM _ _ h2 (MM.mmatch_nonstack _ h1 h2)
    · -- top
      intro b h
      by_cases e : b = sp
      · subst e; exact smatch_ge bc' _ _ _ _ SMSTACK pge_bot
      · rw [E1 _ e] at h
        exact SM _ _ h (MM.mmatch_top _ h)
    · -- below
      intro b h
      rw [NB]
      by_cases e : b = sp
      · subst e; rw [SP]; extlia
      · rw [E1 _ e] at h
        have := MM.mmatch_below _ h; extlia
  · -- unchanged
    intro b h; exact E1 _ (Plt_ne _ _ h)
  · -- values
    intro v x h; exact vmatch_incr bc bc' INCR _ _ (vmatch_no_stack bc NOSTACK _ _ h)

/-! Construction 2: turn the stack into an "other" block, at public calls or function returns -/

theorem anonymize_stack :
    ∀ m sp bc (ge : genv) rm am,
    genv_match bc ge →
    romatch bc m rm →
    mmatch bc m am →
    bc sp = BCstack →
    ∃ bc' : block_classification,
       bc_nostack bc'
    ∧ bc' sp = BCother
    ∧ (∀ b, b ≠ sp → bc' b = bc b)
    ∧ (∀ v x, vmatch bc v x → vmatch bc' v Vtop)
    ∧ genv_match bc' ge
    ∧ romatch bc' m rm
    ∧ mmatch bc' m mtop := by
  intro m sp bc ge rm am GENV RO MM SP
  /- Part 1: constructing bc' -/
  let f : block → block_class := fun b => if b = sp then BCother else bc b
  have F_stack : ∀ b1 b2, f b1 = BCstack → f b2 = BCstack → b1 = b2 := by
    intro b1 b2 h1 h2; simp only [f] at h1 h2
    split at h1
    · cases h1
    · split at h2
      · cases h2
      · exact bc.bc_stack _ _ h1 h2
  have F_glob : ∀ b1 b2 id, f b1 = BCglob id → f b2 = BCglob id → b1 = b2 := by
    intro b1 b2 id h1 h2; simp only [f] at h1 h2
    split at h1
    · cases h1
    · split at h2
      · cases h2
      · exact bc.bc_glob _ _ _ h1 h2
  let bc' : block_classification := ⟨f, F_stack, F_glob⟩
  have E1 : ∀ b, b ≠ sp → bc' b = bc b := by
    intro b e; show (if b = sp then BCother else bc b) = bc b; rw [if_neg e]
  have E2 : bc' sp = BCother := by
    show (if sp = sp then BCother else bc sp) = BCother; rw [if_pos rfl]
  /- Part 2: matching wrt bc' -/
  have PM : ∀ b ofs p, pmatch bc b ofs p → pmatch bc' b ofs Ptop := by
    intro b ofs p H
    have H0 : pmatch bc b ofs Ptop := pmatch_top' bc _ _ _ H
    cases H0 with
    | pmatch_top h =>
      apply pmatch_top
      by_cases e : b = sp
      · subst e; rw [E2]; nofun
      · rw [E1 _ e]; exact h
  have VM : ∀ v x, vmatch bc v x → vmatch bc' v Vtop := by
    intro v x H
    apply vmatch_ifptr
    intro b ofs e; subst e
    cases H with
    | vmatch_ptr h => exact PM _ _ _ h
    | vmatch_ifptr_p h => exact PM _ _ _ h
  have SM : ∀ b p, smatch bc m b p → smatch bc' m b Ptop := by
    intro b p H
    obtain ⟨S1, S2⟩ := H
    constructor
    · intro chunk ofs v h; exact VM _ _ (S1 _ _ _ h)
    · intro ofs b' ofs' q i h; exact PM _ _ _ (S2 _ _ _ _ _ h)
  have NS : bc_nostack bc' := by
    intro b
    by_cases e : b = sp
    · subst e; rw [E2]; nofun
    · rw [E1 _ e]; intro h; exact e (bc.bc_stack _ _ h SP)
  /- Conclusions -/
  refine ⟨bc', NS, E2, E1, VM, ?_, ?_, ?_⟩
  · -- genv
    apply genv_match_exten ge bc bc' GENV
    · intro b id
      by_cases e : b = sp
      · subst e; rw [E2, SP]; exact ⟨nofun, nofun⟩
      · rw [E1 _ e]
    · intro b h
      by_cases e : b = sp
      · subst e; exact E2
      · rw [E1 _ e]; exact h
  · -- romatch
    apply romatch_exten bc bc' _ _ RO
    intro b id
    by_cases e : b = sp
    · subst e; rw [E2, SP]; exact ⟨nofun, nofun⟩
    · rw [E1 _ e]
  · -- mmatch top
    constructor
    · intro b h; exact absurd h (NS b)
    · intro id ab b _ h; dsimp only [mtop, minit] at h; rw [PTree.gempty] at h; cases h
    · intro b h1 h2
      by_cases e : b = sp
      · subst e; exact SM _ _ (MM.mmatch_stack _ SP).1
      · rw [E1 _ e] at h1 h2; exact SM _ _ (MM.mmatch_nonstack _ h1 h2)
    · intro b h
      by_cases e : b = sp
      · subst e; exact SM _ _ (MM.mmatch_stack _ SP).1
      · rw [E1 _ e] at h; exact SM _ _ (MM.mmatch_top _ h)
    · intro b h
      by_cases e : b = sp
      · subst e; exact MM.mmatch_below _ (by rw [SP]; nofun)
      · rw [E1 _ e] at h; exact MM.mmatch_below _ h

/-! Construction 3: turn the stack into an invalid block, at private calls -/

theorem hide_stack :
    ∀ m sp bc (ge : genv) rm am,
    genv_match bc ge →
    romatch bc m rm →
    mmatch bc m am →
    bc sp = BCstack →
    pge Nonstack am.am_nonstack →
    ∃ bc' : block_classification,
       bc_nostack bc'
    ∧ bc' sp = BCinvalid
    ∧ (∀ b, b ≠ sp → bc' b = bc b)
    ∧ (∀ v x, vge (Ifptr Nonstack) x → vmatch bc v x → vmatch bc' v Vtop)
    ∧ genv_match bc' ge
    ∧ romatch bc' m rm
    ∧ mmatch bc' m mtop := by
  intro m sp bc ge rm am GENV RO MM SP NOLEAK
  /- Part 1: constructing bc' -/
  let f : block → block_class := fun b => if b = sp then BCinvalid else bc b
  have F_stack : ∀ b1 b2, f b1 = BCstack → f b2 = BCstack → b1 = b2 := by
    intro b1 b2 h1 h2; simp only [f] at h1 h2
    split at h1
    · cases h1
    · split at h2
      · cases h2
      · exact bc.bc_stack _ _ h1 h2
  have F_glob : ∀ b1 b2 id, f b1 = BCglob id → f b2 = BCglob id → b1 = b2 := by
    intro b1 b2 id h1 h2; simp only [f] at h1 h2
    split at h1
    · cases h1
    · split at h2
      · cases h2
      · exact bc.bc_glob _ _ _ h1 h2
  let bc' : block_classification := ⟨f, F_stack, F_glob⟩
  have E1 : ∀ b, b ≠ sp → bc' b = bc b := by
    intro b e; show (if b = sp then BCinvalid else bc b) = bc b; rw [if_neg e]
  have E2 : bc' sp = BCinvalid := by
    show (if sp = sp then BCinvalid else bc sp) = BCinvalid; rw [if_pos rfl]
  /- Part 2: matching wrt bc' -/
  have PM : ∀ b ofs p, pge Nonstack p → pmatch bc b ofs p → pmatch bc' b ofs Ptop := by
    intro b ofs p H H0
    have H1 : pmatch bc b ofs Nonstack := pmatch_ge bc _ _ _ _ H H0
    cases H1 with
    | pmatch_nonstack h1 h2 =>
      apply pmatch_top
      by_cases e : b = sp
      · subst e; exact absurd SP h1
      · rw [E1 _ e]; exact h2
  have VM : ∀ v x, vge (Ifptr Nonstack) x → vmatch bc v x → vmatch bc' v Vtop := by
    intro v x H H0
    apply vmatch_ifptr
    intro b ofs e; subst e
    cases H0 with
    | vmatch_ptr h => cases H with | vge_ip_p h' => exact PM _ _ _ h' h
    | vmatch_ifptr_p h => cases H with | vge_ip_ip h' => exact PM _ _ _ h' h
  have SM : ∀ b p, pge Nonstack p → smatch bc m b p → smatch bc' m b Ptop := by
    intro b p H H0
    obtain ⟨S1, S2⟩ := H0
    constructor
    · intro chunk ofs v h; exact VM _ (Ifptr p) (vge_ip_ip H) (S1 _ _ _ h)
    · intro ofs b' ofs' q i h; exact PM _ _ _ H (S2 _ _ _ _ _ h)
  have NS : bc_nostack bc' := by
    intro b
    by_cases e : b = sp
    · subst e; rw [E2]; nofun
    · rw [E1 _ e]; intro h; exact e (bc.bc_stack _ _ h SP)
  /- Conclusions -/
  refine ⟨bc', NS, E2, E1, VM, ?_, ?_, ?_⟩
  · -- genv
    apply genv_match_exten ge bc bc' GENV
    · intro b id
      by_cases e : b = sp
      · subst e; rw [E2, SP]; exact ⟨nofun, nofun⟩
      · rw [E1 _ e]
    · intro b h
      by_cases e : b = sp
      · subst e; rw [SP] at h; cases h
      · rw [E1 _ e]; exact h
  · -- romatch
    apply romatch_exten bc bc' _ _ RO
    intro b id
    by_cases e : b = sp
    · subst e; rw [E2, SP]; exact ⟨nofun, nofun⟩
    · rw [E1 _ e]
  · -- mmatch top
    constructor
    · intro b h; exact absurd h (NS b)
    · intro id ab b _ h; dsimp only [mtop, minit] at h; rw [PTree.gempty] at h; cases h
    · intro b h1 h2
      by_cases e : b = sp
      · subst e; exact absurd E2 h2
      · rw [E1 _ e] at h1 h2; exact SM _ _ NOLEAK (MM.mmatch_nonstack _ h1 h2)
    · intro b h
      by_cases e : b = sp
      · subst e; exact absurd E2 h
      · rw [E1 _ e] at h
        refine SM _ _ NOLEAK (MM.mmatch_nonstack _ ?_ h)
        intro h'; exact e (bc.bc_stack _ _ h' SP)
    · intro b h
      by_cases e : b = sp
      · subst e; exact absurd E2 h
      · rw [E1 _ e] at h; exact MM.mmatch_below _ h

/-! Construction 4: restore the stack after a public call -/

theorem return_from_public_call :
    ∀ (caller callee : block_classification) bound sp (ge : genv) e ae v m rm,
    bc_below caller bound →
    callee sp = BCother →
    caller sp = BCstack →
    (∀ b, Plt b bound → b ≠ sp → caller b = callee b) →
    genv_match caller ge →
    ematch caller e ae →
    Ple bound (Mem.nextblock m) →
    vmatch callee v Vtop →
    romatch callee m rm →
    mmatch callee m mtop →
    genv_match callee ge →
    bc_nostack callee →
    ∃ bc : block_classification,
        vmatch bc v Vtop
     ∧ ematch bc e ae
     ∧ romatch bc m rm
     ∧ mmatch bc m mafter_public_call
     ∧ genv_match bc ge
     ∧ bc sp = BCstack
     ∧ (∀ b, Plt b sp → bc b = caller b) := by
  intro caller callee bound sp ge e ae v m rm BELOW SP1 SP2 SAME GE1 EM BOUND RESM RM MM GE2 NOSTACK
  /- Constructing bc -/
  let f : block → block_class := fun b => if b = sp then BCstack else callee b
  have F_stack : ∀ b1 b2, f b1 = BCstack → f b2 = BCstack → b1 = b2 := by
    have H : ∀ b, f b = BCstack → b = sp := by
      intro b h; simp only [f] at h; split at h
      · assumption
      · exact absurd h (NOSTACK b)
    intro b1 b2 h1 h2; rw [H _ h1, H _ h2]
  have F_glob : ∀ b1 b2 id, f b1 = BCglob id → f b2 = BCglob id → b1 = b2 := by
    have H : ∀ b id, f b = BCglob id → callee b = BCglob id := by
      intro b id h; simp only [f] at h; split at h
      · cases h
      · exact h
    intro b1 b2 id h1 h2; exact callee.bc_glob _ _ _ (H _ _ h1) (H _ _ h2)
  let bc : block_classification := ⟨f, F_stack, F_glob⟩
  have E1 : ∀ b, b ≠ sp → bc b = callee b := by
    intro b e; show (if b = sp then BCstack else callee b) = callee b; rw [if_neg e]
  have E2 : bc sp = BCstack := by
    show (if sp = sp then BCstack else callee sp) = BCstack; rw [if_pos rfl]
  have INCR : bc_incr caller bc := by
    intro b h
    by_cases e : b = sp
    · subst e; rw [E2, SP2]
    · rw [E1 _ e]; exact (SAME _ (BELOW _ h) e).symm
  /- Invariance properties -/
  have PM : ∀ b ofs p, pmatch callee b ofs p → pmatch bc b ofs Ptop := by
    intro b ofs p H
    have H0 : pmatch callee b ofs Ptop := pmatch_top' callee _ _ _ H
    cases H0 with
    | pmatch_top h =>
      apply pmatch_top
      by_cases e : b = sp
      · subst e; rw [E2]; nofun
      · rw [E1 _ e]; exact h
  have VM : ∀ v x, vmatch callee v x → vmatch bc v Vtop := by
    intro v x H
    apply vmatch_ifptr
    intro b ofs e; subst e
    cases H with
    | vmatch_ptr h => exact PM _ _ _ h
    | vmatch_ifptr_p h => exact PM _ _ _ h
  have SM : ∀ b p, smatch callee m b p → smatch bc m b Ptop := by
    intro b p H
    obtain ⟨S1, S2⟩ := H
    constructor
    · intro chunk ofs v h; exact VM _ _ (S1 _ _ _ h)
    · intro ofs b' ofs' q i h; exact PM _ _ _ (S2 _ _ _ _ _ h)
  /- Conclusions -/
  refine ⟨bc, VM _ _ RESM, ematch_incr caller bc e ae EM INCR, ?_, ?_, ?_, E2, ?_⟩
  · -- romem
    apply romatch_exten callee bc _ _ RM
    intro b id
    by_cases e : b = sp
    · subst e; rw [E2, SP1]; exact ⟨nofun, nofun⟩
    · rw [E1 _ e]
  · -- mmatch
    constructor
    · -- stack
      intro b h
      apply ablock_init_sound
      by_cases e : b = sp
      · subst e; exact SM _ _ (MM.mmatch_nonstack _ (by rw [SP1]; nofun) (by rw [SP1]; nofun))
      · rw [E1 _ e] at h; exact absurd h (NOSTACK b)
    · -- globals
      intro id ab b _ h; dsimp only [mafter_public_call, mtop, minit] at h
      rw [PTree.gempty] at h; cases h
    · -- nonstack
      intro b h1 h2
      by_cases e : b = sp
      · subst e; exact absurd E2 h1
      · rw [E1 _ e] at h1 h2; exact SM _ _ (MM.mmatch_nonstack _ h1 h2)
    · -- top
      intro b h
      refine SM _ _ (MM.mmatch_top _ ?_)
      by_cases e : b = sp
      · subst e; rw [SP1]; nofun
      · rw [E1 _ e] at h; exact h
    · -- below
      intro b h
      by_cases e : b = sp
      · subst e; exact MM.mmatch_below _ (by rw [SP1]; nofun)
      · rw [E1 _ e] at h; exact MM.mmatch_below _ h
  · -- genv
    apply genv_match_exten ge caller bc GE1
    · intro b id
      by_cases e : b = sp
      · subst e; rw [E2, SP2]
      · rw [E1 _ e]
        constructor
        · intro H
          rw [SAME _ (BELOW _ (by rw [H]; nofun)) e] at H; exact H
        · intro H
          exact (GE1.1 _ _).1 ((GE2.1 _ _).2 H)
    · intro b h
      by_cases e : b = sp
      · subst e; rw [SP2] at h; cases h
      · rw [E1 _ e, ← SAME _ (BELOW _ (by rw [h]; nofun)) e]; exact h
  · -- unchanged
    intro b h
    have e : b ≠ sp := Plt_ne _ _ h
    rw [E1 _ e]
    exact (SAME _ (Plt_trans _ _ _ h (BELOW _ (by rw [SP2]; nofun))) e).symm

/-! Construction 5: restore the stack after a private call -/

theorem return_from_private_call :
    ∀ (caller callee : block_classification) bound sp (ge : genv) e ae v m rm am,
    bc_below caller bound →
    callee sp = BCinvalid →
    caller sp = BCstack →
    (∀ b, Plt b bound → b ≠ sp → caller b = callee b) →
    genv_match caller ge →
    ematch caller e ae →
    bmatch caller m sp am.am_stack →
    Ple bound (Mem.nextblock m) →
    vmatch callee v Vtop →
    romatch callee m rm →
    mmatch callee m mtop →
    genv_match callee ge →
    bc_nostack callee →
    ∃ bc : block_classification,
        vmatch bc v (Ifptr Nonstack)
     ∧ ematch bc e ae
     ∧ romatch bc m rm
     ∧ mmatch bc m (mafter_private_call am)
     ∧ genv_match bc ge
     ∧ bc sp = BCstack
     ∧ (∀ b, Plt b sp → bc b = caller b) := by
  intro caller callee bound sp ge e ae v m rm am BELOW SP1 SP2 SAME GE1 EM CONTENTS BOUND RESM RM
    MM GE2 NOSTACK
  /- Constructing bc -/
  let f : block → block_class := fun b => if b = sp then BCstack else callee b
  have F_stack : ∀ b1 b2, f b1 = BCstack → f b2 = BCstack → b1 = b2 := by
    have H : ∀ b, f b = BCstack → b = sp := by
      intro b h; simp only [f] at h; split at h
      · assumption
      · exact absurd h (NOSTACK b)
    intro b1 b2 h1 h2; rw [H _ h1, H _ h2]
  have F_glob : ∀ b1 b2 id, f b1 = BCglob id → f b2 = BCglob id → b1 = b2 := by
    have H : ∀ b id, f b = BCglob id → callee b = BCglob id := by
      intro b id h; simp only [f] at h; split at h
      · cases h
      · exact h
    intro b1 b2 id h1 h2; exact callee.bc_glob _ _ _ (H _ _ h1) (H _ _ h2)
  let bc : block_classification := ⟨f, F_stack, F_glob⟩
  have E1 : ∀ b, b ≠ sp → bc b = callee b := by
    intro b e; show (if b = sp then BCstack else callee b) = callee b; rw [if_neg e]
  have E2 : bc sp = BCstack := by
    show (if sp = sp then BCstack else callee sp) = BCstack; rw [if_pos rfl]
  have INCR1 : bc_incr caller bc := by
    intro b h
    by_cases e : b = sp
    · subst e; rw [E2, SP2]
    · rw [E1 _ e]; exact (SAME _ (BELOW _ h) e).symm
  have INCR2 : bc_incr callee bc := by
    intro b h
    by_cases e : b = sp
    · subst e; exact absurd SP1 h
    · exact E1 _ e
  /- Invariance properties -/
  have PM : ∀ b ofs p, pmatch callee b ofs p → pmatch bc b ofs Nonstack := by
    intro b ofs p H
    have H0 : pmatch callee b ofs Ptop := pmatch_top' callee _ _ _ H
    cases H0 with
    | pmatch_top h =>
      have e : b ≠ sp := by intro e; subst e; exact h SP1
      apply pmatch_nonstack
      · rw [E1 _ e]; exact NOSTACK b
      · rw [E1 _ e]; exact h
  have VM : ∀ v x, vmatch callee v x → vmatch bc v (Ifptr Nonstack) := by
    intro v x H
    apply vmatch_ifptr
    intro b ofs e; subst e
    cases H with
    | vmatch_ptr h => exact PM _ _ _ h
    | vmatch_ifptr_p h => exact PM _ _ _ h
  have SM : ∀ b p, smatch callee m b p → smatch bc m b Nonstack := by
    intro b p H
    obtain ⟨S1, S2⟩ := H
    constructor
    · intro chunk ofs v h; exact VM _ _ (S1 _ _ _ h)
    · intro ofs b' ofs' q i h; exact PM _ _ _ (S2 _ _ _ _ _ h)
  have BSTK : bmatch bc m sp (am_stack am) := bmatch_incr caller bc INCR1 _ _ _ CONTENTS
  /- Conclusions -/
  refine ⟨bc, VM _ _ RESM, ematch_incr caller bc e ae EM INCR1, ?_, ?_, ?_, E2, ?_⟩
  · -- romem
    apply romatch_exten callee bc _ _ RM
    intro b id
    by_cases e : b = sp
    · subst e; rw [E2, SP1]; exact ⟨nofun, nofun⟩
    · rw [E1 _ e]
  · -- mmatch
    constructor
    · -- stack
      intro b h
      by_cases e : b = sp
      · subst e; exact BSTK
      · rw [E1 _ e] at h; exact absurd h (NOSTACK b)
    · -- globals
      intro id ab b _ h; dsimp only [mafter_private_call] at h; rw [PTree.gempty] at h; cases h
    · -- nonstack
      intro b h1 h2
      by_cases e : b = sp
      · subst e; exact absurd E2 h1
      · rw [E1 _ e] at h1 h2; exact SM _ _ (MM.mmatch_nonstack _ h1 h2)
    · -- top
      intro b h
      by_cases e : b = sp
      · subst e; exact smatch_ge bc _ _ _ _ BSTK.1 (pge_lub_l _ _)
      · rw [E1 _ e] at h
        exact smatch_ge bc _ _ _ _ (SM _ _ (MM.mmatch_top _ h)) (pge_lub_r _ _)
    · -- below
      intro b h
      by_cases e : b = sp
      · subst e; have := BELOW _ (by rw [SP2]; nofun); extlia
      · rw [E1 _ e] at h; exact MM.mmatch_below _ h
  · -- genv
    apply genv_match_exten ge callee bc GE2
    · intro b id
      by_cases e : b = sp
      · subst e; rw [E2, SP1]; exact ⟨nofun, nofun⟩
      · rw [E1 _ e]
    · intro b h
      by_cases e : b = sp
      · subst e; rw [SP1] at h; cases h
      · rw [E1 _ e]; exact h
  · -- unchanged
    intro b h
    have e : b ≠ sp := Plt_ne _ _ h
    rw [E1 _ e]
    exact (SAME _ (Plt_trans _ _ _ h (BELOW _ (by rw [SP2]; nofun))) e).symm

/-! Construction 6: external call -/

-- Lean: Rocq's `external_call` is a global `Parameter` constrained by the `Axiom`s
-- `external_functions_properties` and `inline_assembly_properties` (common/Events, section
-- EXTERNAL_CALL); here, as in Events, the external specification `S` and the two axioms are
-- variables (CONVENTIONS §4).
variable (S : ExtSpec)
variable (external_functions_properties :
  ∀ id sg, Events.extcall_properties (S.external_functions_sem id sg) sg)
variable (inline_assembly_properties :
  ∀ id sg, Events.extcall_properties (S.inline_assembly_sem id sg) sg)

/-- Lean-only: `external_call_match` from the four properties of the call `vargs, m ↦ vres, m'`
that its proof uses (Rocq's `ec_mem_inject` at `inj_of_bc bc`, `ec_readonly`, `ec_max_perm`,
`external_call_nextblock`). Shared by `external_call_match` (Rocq's axioms) and the variant from the
port's `ExtSpec.Properties` (`lean/support/ValueAnalysisProps`). -/
theorem external_call_match_gen :
    ∀ (ge : genv) vargs m vres m' bc rm am,
    (Events.meminj_preserves_globals ge (inj_of_bc bc) →
      Mem.inject (inj_of_bc bc) m m → Val.inject_list (inj_of_bc bc) vargs vargs →
      ∃ j' vres' m'',
         Val.inject j' vres vres'
       ∧ Mem.inject j' m' m''
       ∧ Mem.unchanged_on (Events.loc_unmapped (inj_of_bc bc)) m m'
       ∧ inject_incr (inj_of_bc bc) j'
       ∧ Events.inject_separated (inj_of_bc bc) j' m m) →
    (∀ b ofs n bytes, Mem.valid_block m b → Mem.loadbytes m' b ofs n = some bytes →
      (∀ i, ofs ≤ i ∧ i < ofs + n → ¬ Mem.perm m b i perm_kind.Max Writable) →
      Mem.loadbytes m b ofs n = some bytes) →
    (∀ b ofs p, Mem.valid_block m b → Mem.perm m' b ofs perm_kind.Max p → Mem.perm m b ofs perm_kind.Max p) →
    Ple (Mem.nextblock m) (Mem.nextblock m') →
    genv_match bc ge →
    (∀ v, v ∈ vargs → vmatch bc v Vtop) →
    romatch bc m rm →
    mmatch bc m am →
    bc_nostack bc →
    ∃ bc',
       bc_incr bc bc'
    ∧ (∀ b, Plt b (Mem.nextblock m) → bc' b = bc b)
    ∧ vmatch bc' vres Vtop
    ∧ genv_match bc' ge
    ∧ romatch bc' m' rm
    ∧ mmatch bc' m' mtop
    ∧ bc_nostack bc'
    ∧ (∀ b ofs n, Mem.valid_block m b → bc b = BCinvalid →
        Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n) := by
  intro ge vargs m vres m' bc rm am INJ READONLY MAXPERM NEXT GENV ARGS RO MM NOSTACK
  -- Part 1: using ec_mem_inject
  have ARGSI : Val.inject_list (inj_of_bc bc) vargs vargs := by
    clear INJ
    induction vargs with
    | nil => exact .inject_list_nil
    | cons v vl IH =>
      exact .inject_list_cons (vmatch_inj _ _ _ (ARGS v (List.mem_cons_self ..)))
        (IH (fun w h => ARGS w (List.mem_cons_of_mem _ h)))
  obtain ⟨j', vres', m'', IRES, IMEM, UNCH1, IINCR, ISEP⟩ :=
    INJ (inj_of_bc_preserves_globals _ _ GENV) (mmatch_inj _ _ _ MM MM.mmatch_below) ARGSI
  have JBELOW : ∀ b, Plt b (Mem.nextblock m) → j' b = inj_of_bc bc b := by
    intro b h
    cases EQ : inj_of_bc bc b with
    | some p => obtain ⟨b', delta⟩ := p; exact IINCR _ _ _ EQ
    | none =>
      cases EQ' : j' b with
      | none => rfl
      | some p => obtain ⟨b'', delta'⟩ := p; exact absurd h (ISEP _ _ _ EQ EQ').1
  -- Part 2: constructing bc' from j'
  let f := fun b =>
    if Plt b (Mem.nextblock m) then bc b
    else match j' b with | none => BCinvalid | some _ => BCother
  have F_stack : ∀ b1 b2, f b1 = BCstack → f b2 = BCstack → b1 = b2 := by
    have : ∀ b, f b = BCstack → bc b = BCstack := by
      intro b h; dsimp only [f] at h
      by_cases p : Plt b (Mem.nextblock m)
      · rw [if_pos p] at h; exact h
      · rw [if_neg p] at h; split at h <;> cases h
    intro b1 b2 h1 h2
    exact bc.bc_stack _ _ (this _ h1) (this _ h2)
  have F_glob : ∀ b1 b2 id, f b1 = BCglob id → f b2 = BCglob id → b1 = b2 := by
    have : ∀ b id, f b = BCglob id → bc b = BCglob id := by
      intro b id h; dsimp only [f] at h
      by_cases p : Plt b (Mem.nextblock m)
      · rw [if_pos p] at h; exact h
      · rw [if_neg p] at h; split at h <;> cases h
    intro b1 b2 id h1 h2
    exact bc.bc_glob _ _ id (this _ _ h1) (this _ _ h2)
  let bc' := block_classification.BC f F_stack F_glob
  have hbc' : ∀ b, bc' b = f b := fun _ => rfl
  have INCR : bc_incr bc bc' := by
    intro b h; rw [hbc']; dsimp only [f]; rw [if_pos (MM.mmatch_below b h)]
  have BC'INV : ∀ b, bc' b ≠ BCinvalid → ∃ b' delta, j' b = some (b', delta) := by
    intro b h; rw [hbc'] at h; dsimp only [f] at h
    by_cases p : Plt b (Mem.nextblock m)
    · rw [if_pos p] at h; exact ⟨b, 0, by rw [JBELOW _ p]; exact inj_of_bc_valid _ _ h⟩
    · rw [if_neg p] at h
      cases E : j' b with
      | some q => obtain ⟨b', d⟩ := q; exact ⟨b', d, rfl⟩
      | none => rw [E] at h; exact absurd rfl h
  -- Part 3: injection wrt j' implies matching with top wrt bc'
  have PMTOP : ∀ b b' delta ofs, j' b = some (b', delta) → pmatch bc' b ofs Ptop := by
    intro b b' delta ofs H
    apply pmatch_top
    rw [hbc']; dsimp only [f]
    by_cases p : Plt b (Mem.nextblock m)
    · rw [if_pos p]; rw [JBELOW _ p] at H; exact (inj_of_bc_inv _ _ _ _ H).1
    · rw [if_neg p, H]; nofun
  have VMTOP : ∀ v v', Val.inject j' v v' → vmatch bc' v Vtop := by
    intro v v' H
    cases H with
    | inject_ptr b1 ofs1 b2 ofs2 delta h _ => exact vmatch_ifptr_p (PMTOP _ _ _ _ h)
    | _ => constructor
  have SMTOP : ∀ b, bc' b ≠ BCinvalid → smatch bc' m' b Ptop := by
    intro b H
    obtain ⟨b', delta, J'⟩ := BC'INV _ H
    constructor
    · intro chunk ofs v h
      obtain ⟨v', _, B⟩ := Mem.load_inject _ _ _ _ _ _ _ _ _ IMEM h J'
      exact VMTOP _ _ B
    · intro ofs b'' ofs' q i h
      obtain ⟨bytes, _, B⟩ := Mem.loadbytes_inject _ _ _ _ _ _ _ _ _ IMEM h J'
      cases B with
      | list_forall2_cons _ _ _ _ h1 _ =>
        cases h1 with
        | memval_inject_frag _ _ _ _ h2 =>
          cases h2 with
          | inject_ptr _ _ _ _ _ h3 _ => exact PMTOP _ _ _ _ h3
  -- Conclusions
  refine ⟨bc', INCR, ?_, VMTOP _ _ IRES, ?_, ?_, ?_, ?_, ?_⟩
  · -- unchanged
    intro b h; rw [hbc']; dsimp only [f]; rw [if_pos h]
  · -- genv match
    apply genv_match_exten ge bc bc' GENV
    · intro b id
      constructor
      · intro h; rw [hbc']; dsimp only [f]
        rw [if_pos (MM.mmatch_below b (by rw [h]; nofun))]; exact h
      · intro h; rw [hbc'] at h; dsimp only [f] at h
        by_cases p : Plt b (Mem.nextblock m)
        · rw [if_pos p] at h; exact h
        · rw [if_neg p] at h; split at h <;> cases h
    · intro b h; rw [hbc']; dsimp only [f]
      rw [if_pos (MM.mmatch_below b (by rw [h]; nofun))]; exact h
  · -- romatch m'
    intro b id ab h1 h2
    rw [hbc'] at h1; dsimp only [f] at h1
    by_cases p : Plt b (Mem.nextblock m)
    · rw [if_pos p] at h1
      obtain ⟨R, P, Q⟩ := RO _ _ _ h1 h2
      refine ⟨R, ?_, ?_⟩
      · apply bmatch_incr bc bc' INCR
        apply bmatch_ext bc _ _ _ _ P
        intro ofs n bytes h _
        exact READONLY _ _ _ _ p h (fun i _ => Q i)
      · intro ofs h
        exact Q ofs (MAXPERM _ _ _ p h)
    · rw [if_neg p] at h1; split at h1 <;> cases h1
  · -- mmatch top
    constructor
    · intro b h; apply ablock_init_sound; apply SMTOP; rw [h]; nofun
    · intro id ab b _ h; dsimp only [mtop, minit] at h; rw [PTree.gempty] at h; cases h
    · intro b _ h; exact SMTOP _ h
    · intro b h; exact SMTOP _ h
    · intro b h
      rw [hbc'] at h; dsimp only [f] at h
      by_cases p : Plt b (Mem.nextblock m)
      · exact Nat.lt_of_lt_of_le p NEXT
      · rw [if_neg p] at h
        cases J' : j' b with
        | some q => obtain ⟨bx, dx⟩ := q; exact Mem.valid_block_inject_1 _ _ _ _ _ _ J' IMEM
        | none => rw [J'] at h; exact absurd rfl h
  · -- nostack
    intro b; rw [hbc']; dsimp only [f]
    by_cases p : Plt b (Mem.nextblock m)
    · rw [if_pos p]; exact NOSTACK b
    · rw [if_neg p]; split <;> nofun
  · -- unmapped blocks are invariant
    intro b ofs n H H0
    apply Mem.loadbytes_unchanged_on_1 _ _ _ _ _ _ UNCH1 H
    intro i _
    show inj_of_bc bc b = none
    unfold inj_of_bc; rw [H0]


include external_functions_properties inline_assembly_properties in
theorem external_call_match :
    ∀ ef (ge : genv) vargs m t vres m' bc rm am,
    Events.external_call S ef ge vargs m t vres m' →
    genv_match bc ge →
    (∀ v, v ∈ vargs → vmatch bc v Vtop) →
    romatch bc m rm →
    mmatch bc m am →
    bc_nostack bc →
    ∃ bc',
       bc_incr bc bc'
    ∧ (∀ b, Plt b (Mem.nextblock m) → bc' b = bc b)
    ∧ vmatch bc' vres Vtop
    ∧ genv_match bc' ge
    ∧ romatch bc' m' rm
    ∧ mmatch bc' m' mtop
    ∧ bc_nostack bc'
    ∧ (∀ b ofs n, Mem.valid_block m b → bc b = BCinvalid →
        Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n) := by
  intro ef ge vargs m t vres m' bc rm am EC
  -- Lean: Rocq's proof is `external_call_match_gen`; here its four premises.
  apply external_call_match_gen ge vargs m vres m' bc rm am
  · -- Part 1: using ec_mem_inject
    intro PG IM ARGSI
    obtain ⟨j', vres', m'', _EC', IRES, IMEM, UNCH1, _UNCH2, IINCR, ISEP⟩ :=
      Events.external_call_mem_inject S external_functions_properties inline_assembly_properties
        ef _ _ ge vargs m t vres m' (inj_of_bc bc) m vargs PG EC IM ARGSI
    exact ⟨j', vres', m'', IRES, IMEM, UNCH1, IINCR, ISEP⟩
  · intro b ofs n bytes hv h hp
    exact Events.external_call_readonly S external_functions_properties
      inline_assembly_properties ef _ _ _ _ _ _ _ _ _ _ EC hv h hp
  · intro b ofs p hv h
    exact Events.external_call_max_perm S external_functions_properties
      inline_assembly_properties ef _ _ _ _ _ _ _ _ _ EC hv h
  · exact Events.external_call_nextblock S external_functions_properties
      inline_assembly_properties _ _ _ _ _ _ _ EC

/-! ## Semantic invariant -/

section SOUNDNESS

variable (prog : program)
variable (ge : genv)

local notation "rm" => romem_for prog

inductive sound_stack : block_classification → List stackframe → mem → block → Prop where
  | sound_stack_nil {bc m bound} :
      sound_stack bc [] m bound
  | sound_stack_public_call
      {bc : block_classification} {res f sp pc e stk m bound bc' bound' ae}
      (STK : sound_stack bc' stk m sp)
      (INCR : Ple bound' bound)
      (BELOW : bc_below bc' bound')
      (SP : bc sp = BCother)
      (SP' : bc' sp = BCstack)
      (SAME : ∀ b, Plt b bound' → b ≠ sp → bc b = bc' b)
      (GE : genv_match bc' ge)
      (AN : VA.ge ((analyze rm f) !! pc) (VA.State (AE.set res Vtop ae) mafter_public_call))
      (EM : ematch bc' e ae) :
      sound_stack bc (stackframe.Stackframe res f (Vptr sp Ptrofs.zero) pc e :: stk) m bound
  | sound_stack_private_call
      {bc : block_classification} {res f sp pc e stk m bound bc' bound' ae am}
      (STK : sound_stack bc' stk m sp)
      (INCR : Ple bound' bound)
      (BELOW : bc_below bc' bound')
      (SP : bc sp = BCinvalid)
      (SP' : bc' sp = BCstack)
      (SAME : ∀ b, Plt b bound' → b ≠ sp → bc b = bc' b)
      (GE : genv_match bc' ge)
      (AN : VA.ge ((analyze rm f) !! pc)
              (VA.State (AE.set res (Ifptr Nonstack) ae) (mafter_private_call am)))
      (EM : ematch bc' e ae)
      (CONTENTS : bmatch bc' m sp am.am_stack) :
      sound_stack bc (stackframe.Stackframe res f (Vptr sp Ptrofs.zero) pc e :: stk) m bound

export sound_stack (sound_stack_nil sound_stack_public_call sound_stack_private_call)

inductive sound_state_base : state → Prop where
  | sound_regular_state
      {s f sp pc e m ae am bc}
      (STK : sound_stack prog ge bc s m sp)
      (AN : (analyze rm f) !! pc = VA.State ae am)
      (EM : ematch bc e ae)
      (RO : romatch bc m rm)
      (MM : mmatch bc m am)
      (GE : genv_match bc ge)
      (SP : bc sp = BCstack) :
      sound_state_base (state.State s f (Vptr sp Ptrofs.zero) pc e m)
  | sound_call_state
      {s fd args m bc}
      (STK : sound_stack prog ge bc s m (Mem.nextblock m))
      (ARGS : ∀ v, v ∈ args → vmatch bc v Vtop)
      (RO : romatch bc m rm)
      (MM : mmatch bc m mtop)
      (GE : genv_match bc ge)
      (NOSTK : bc_nostack bc) :
      sound_state_base (state.Callstate s fd args m)
  | sound_return_state
      {s v m bc}
      (STK : sound_stack prog ge bc s m (Mem.nextblock m))
      (RES : vmatch bc v Vtop)
      (RO : romatch bc m rm)
      (MM : mmatch bc m mtop)
      (GE : genv_match bc ge)
      (NOSTK : bc_nostack bc) :
      sound_state_base (state.Returnstate s v m)

export sound_state_base (sound_regular_state sound_call_state sound_return_state)

/-! Properties of the `sound_stack` invariant on call stacks. -/

theorem sound_stack_ext :
    ∀ m' bc stk m bound,
    sound_stack prog ge bc stk m bound →
    (∀ b ofs n bytes,
         Plt b bound → bc b = BCinvalid → n ≥ 0 →
         Mem.loadbytes m' b ofs n = some bytes →
         Mem.loadbytes m b ofs n = some bytes) →
    sound_stack prog ge bc stk m' bound := by
  intro m' bc stk m bound H
  induction H with
  | sound_stack_nil => intro _; exact sound_stack_nil
  | @sound_stack_public_call bc res f sp pc e stk m bound bc' bound' ae STK INCR BELOW SP SP' SAME
      GE AN EM IH =>
    intro INV
    have H0 : Plt sp bound' := BELOW _ (by rw [SP']; nofun)
    refine sound_stack_public_call (IH ?_) INCR BELOW SP SP' SAME GE AN EM
    intro b ofs n bytes h1 h2 h3 h4
    refine INV _ _ _ _ (by extlia) ?_ h3 h4
    rw [SAME _ (by extlia) (Plt_ne _ _ h1)]
    exact h2
  | @sound_stack_private_call bc res f sp pc e stk m bound bc' bound' ae am STK INCR BELOW SP SP'
      SAME GE AN EM CONTENTS IH =>
    intro INV
    have H0 : Plt sp bound' := BELOW _ (by rw [SP']; nofun)
    refine sound_stack_private_call (IH ?_) INCR BELOW SP SP' SAME GE AN EM ?_
    · intro b ofs n bytes h1 h2 h3 h4
      refine INV _ _ _ _ (by extlia) ?_ h3 h4
      rw [SAME _ (by extlia) (Plt_ne _ _ h1)]
      exact h2
    · exact bmatch_ext bc' _ _ _ _ CONTENTS (fun ofs n bytes h1 h2 => INV _ _ _ _ (by extlia) SP h2 h1)

theorem sound_stack_inv :
    ∀ m' bc stk m bound,
    sound_stack prog ge bc stk m bound →
    (∀ b ofs n, Plt b bound → bc b = BCinvalid → n ≥ 0 →
      Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n) →
    sound_stack prog ge bc stk m' bound := by
  intro m' bc stk m bound H H0
  apply sound_stack_ext prog ge _ _ _ _ _ H
  intro b ofs n bytes h1 h2 h3 h4; rw [← H0 _ _ _ h1 h2 h3]; exact h4

theorem sound_stack_storev :
    ∀ chunk m addr v m' bc aaddr stk bound,
    Mem.storev chunk m addr v = some m' →
    vmatch bc addr aaddr →
    sound_stack prog ge bc stk m bound →
    sound_stack prog ge bc stk m' bound := by
  intro chunk m addr v m' bc aaddr stk bound H H0 H1
  apply sound_stack_inv prog ge _ _ _ _ _ H1
  cases addr with
  | Vptr b i =>
    have A : pmatch bc b i Ptop := by
      cases H0 with
      | vmatch_ptr h => exact pmatch_top' bc _ _ _ h
      | vmatch_ifptr_p h => exact pmatch_top' bc _ _ _ h
    cases A with
    | pmatch_top hA =>
      intro b0 ofs n _ h2 _
      exact Mem.loadbytes_store_other H _ _ _ (Or.inl (fun e => by subst e; exact hA h2))
  | _ => cases H

theorem sound_stack_storebytes :
    ∀ m b ofs bytes m' bc aaddr stk bound,
    Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = some m' →
    vmatch bc (Vptr b ofs) aaddr →
    sound_stack prog ge bc stk m bound →
    sound_stack prog ge bc stk m' bound := by
  intro m b ofs bytes m' bc aaddr stk bound H H0 H1
  apply sound_stack_inv prog ge _ _ _ _ _ H1
  have A : pmatch bc b ofs Ptop := by
    cases H0 with
    | vmatch_ptr h => exact pmatch_top' bc _ _ _ h
    | vmatch_ifptr_p h => exact pmatch_top' bc _ _ _ h
  cases A with
  | pmatch_top hA =>
    intro b0 ofs0 n _ h2 h3
    exact Mem.loadbytes_storebytes_other H _ _ _ h3 (Or.inl (fun e => by subst e; exact hA h2))

theorem sound_stack_free :
    ∀ m b lo hi m' bc stk bound,
    Mem.free m b lo hi = some m' →
    sound_stack prog ge bc stk m bound →
    sound_stack prog ge bc stk m' bound := by
  intro m b lo hi m' bc stk bound H H0
  apply sound_stack_ext prog ge _ _ _ _ _ H0
  intro b0 ofs n bytes _ _ _ h; exact Mem.loadbytes_free_2 H _ _ _ _ h

theorem sound_stack_new_bound :
    ∀ bc stk m bound bound',
    sound_stack prog ge bc stk m bound →
    Ple bound bound' →
    sound_stack prog ge bc stk m bound' := by
  intro bc stk m bound bound' H H0
  cases H with
  | sound_stack_nil => exact sound_stack_nil
  | sound_stack_public_call STK INCR BELOW SP SP' SAME GE AN EM =>
    exact sound_stack_public_call STK (by extlia) BELOW SP SP' SAME GE AN EM
  | sound_stack_private_call STK INCR BELOW SP SP' SAME GE AN EM CONTENTS =>
    exact sound_stack_private_call STK (by extlia) BELOW SP SP' SAME GE AN EM CONTENTS

theorem sound_stack_exten :
    ∀ bc stk m bound (bc1 : block_classification),
    sound_stack prog ge bc stk m bound →
    (∀ b, Plt b bound → bc1 b = bc b) →
    sound_stack prog ge bc1 stk m bound := by
  intro bc stk m bound bc1 H H0
  cases H with
  | sound_stack_nil => exact sound_stack_nil
  | sound_stack_public_call STK INCR BELOW SP SP' SAME GE AN EM =>
    have H1 := BELOW _ (by rw [SP']; nofun)
    refine sound_stack_public_call STK INCR BELOW ?_ SP' ?_ GE AN EM
    · rw [H0 _ (by extlia)]; exact SP
    · intro b h1 h2; rw [H0 _ (by extlia)]; exact SAME _ h1 h2
  | sound_stack_private_call STK INCR BELOW SP SP' SAME GE AN EM CONTENTS =>
    have H1 := BELOW _ (by rw [SP']; nofun)
    refine sound_stack_private_call STK INCR BELOW ?_ SP' ?_ GE AN EM CONTENTS
    · rw [H0 _ (by extlia)]; exact SP
    · intro b h1 h2; rw [H0 _ (by extlia)]; exact SAME _ h1 h2

/-! ## Preservation of the semantic invariant by one step of execution -/

theorem sound_succ_state :
    ∀ bc pc ae am instr ae' am' s f sp pc' e' m', 0 < pc' →
    (analyze rm f) !! pc = VA.State ae am →
    PTree.get pc f.fn_code = some instr →
    pc' ∈ successors_instr instr →
    transfer f rm pc ae am = VA.State ae' am' →
    ematch bc e' ae' →
    mmatch bc m' am' →
    romatch bc m' rm →
    genv_match bc ge →
    bc sp = BCstack →
    sound_stack prog ge bc s m' sp →
    sound_state_base prog ge (state.State s f (Vptr sp Ptrofs.zero) pc' e' m') := by
  intro bc pc ae am instr ae' am' s f sp pc' e' m' hpc H H0 H1 H2 H3 H4 H5 H6 H7 H8
  obtain ⟨ae'', am'', AN, EM, MM⟩ := analyze_succ _ _ _ _ _ _ _ _ _ _ _ _ hpc H H0 H1 H2 H3 H4
  exact sound_regular_state H8 AN EM H5 MM H6 H7

/-- Lean: P3 (Rocq's `node` is `positive`): the entry point of `f` and the successors of its
instructions are positive (the mirrored Kildall solver has no information at the absent key `0`:
`analyze_entrypoint`, `analyze_successor`). -/
def function_nodes_positive (f : function) : Prop :=
  0 < f.fn_entrypoint ∧
  ∀ pc i, PTree.get pc f.fn_code = some i → ∀ s, s ∈ successors_instr i → 0 < s

/-- Lean: P3 for the function executing in a state (see `function_nodes_positive`). -/
def state_nodes_positive : state → Prop
  | state.State _ f _ _ _ _ => function_nodes_positive f
  | state.Callstate _ (.Internal f) _ _ => function_nodes_positive f
  | _ => True

/-- Lean-only: `sound_step_base` from `external_call_match` and `external_call_nextblock`, the
only properties of external calls its proof uses. Shared by `sound_step_base` (Rocq's axioms) and
the variant from the port's `ExtSpec.Properties` (`lean/support/ValueAnalysisProps`). -/
theorem sound_step_base_gen :
    (∀ ef (ge' : genv) vargs m t vres m' bc rom am,
      Events.external_call S ef ge' vargs m t vres m' →
      genv_match bc ge' →
      (∀ v, v ∈ vargs → vmatch bc v Vtop) →
      romatch bc m rom →
      mmatch bc m am →
      bc_nostack bc →
      ∃ bc',
         bc_incr bc bc'
      ∧ (∀ b, Plt b (Mem.nextblock m) → bc' b = bc b)
      ∧ vmatch bc' vres Vtop
      ∧ genv_match bc' ge'
      ∧ romatch bc' m' rom
      ∧ mmatch bc' m' mtop
      ∧ bc_nostack bc'
      ∧ (∀ b ofs n, Mem.valid_block m b → bc b = BCinvalid →
          Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n)) →
    (∀ ef (ge' : Senv.t) vargs m t vres m', Events.external_call S ef ge' vargs m t vres m' →
      Ple (Mem.nextblock m) (Mem.nextblock m')) →
    ∀ st t st', state_nodes_positive st →
    RTL.step S ge st t st' → sound_state_base prog ge st → sound_state_base prog ge st' := by
  intro ECM ECN st t st' POS H SOUND
  cases H with
  | exec_Inop s f sp pc rs m pc' H =>
    -- nop
    cases SOUND with
    | sound_regular_state STK AN EM RO MM GE SP =>
      have P : function_nodes_positive f := POS
      exact sound_succ_state prog ge _ _ _ _ _ _ _ _ _ _ _ _ _
        (P.2 _ _ H _ (List.mem_singleton_self _)) AN H (List.mem_singleton_self _)
        (by unfold transfer; rw [H]) EM MM RO GE SP STK
  | exec_Iop s f sp pc rs m op args res pc' v H H0 =>
    -- op
    cases SOUND with
    | sound_regular_state STK AN EM RO MM GE SP =>
      have P : function_nodes_positive f := POS
      exact sound_succ_state prog ge _ _ _ _ _ _ _ _ _ _ _ _ _
        (P.2 _ _ H _ (List.mem_singleton_self _)) AN H (List.mem_singleton_self _)
        (by unfold transfer; rw [H]) 
        (ematch_update _ _ _ _ _ _ EM
          (eval_static_operation_sound GE SP _ _ _ _ _ H0 (aregs_sound _ _ _ _ EM)))
        MM RO GE SP STK
  | exec_Iload s f sp pc rs m chunk addr args dst pc' a v H H0 H1 =>
    -- load
    cases SOUND with
    | sound_regular_state STK AN EM RO MM GE SP =>
      have P : function_nodes_positive f := POS
      exact sound_succ_state prog ge _ _ _ _ _ _ _ _ _ _ _ _ _
        (P.2 _ _ H _ (List.mem_singleton_self _)) AN H (List.mem_singleton_self _)
        (by unfold transfer; rw [H])
        (ematch_update _ _ _ _ _ _ EM
          (loadv_sound _ _ _ _ _ _ _ _ H1 RO MM
            (eval_static_addressing_sound GE SP _ _ _ _ H0 (aregs_sound _ _ _ _ EM))))
        MM RO GE SP STK
  | exec_Istore s f sp pc rs m chunk addr args src pc' a m' H H0 H1 =>
    -- store
    cases SOUND with
    | sound_regular_state STK AN EM RO MM GE SP =>
      have P : function_nodes_positive f := POS
      have VMADDR := eval_static_addressing_sound GE SP _ _ _ _ H0 (aregs_sound _ _ _ _ EM)
      apply sound_succ_state prog ge _ _ _ _ _ _ _ _ _ _ _ _ _
        (P.2 _ _ H _ (List.mem_singleton_self _)) AN H (List.mem_singleton_self _)
        (by unfold transfer; rw [H]) EM
        (storev_sound _ _ _ _ _ _ _ _ _ H1 MM VMADDR (areg_sound _ _ _ _ EM))
      · cases a <;> try (cases H1)
        exact romatch_store _ _ _ _ _ _ _ _ H1 RO
      · exact GE
      · exact SP
      · exact sound_stack_storev prog ge _ _ _ _ _ _ _ _ _ H1 VMADDR STK
  | exec_Icall s f sp pc rs m sig ros args res pc' fd H H0 H1 =>
    -- call
    cases SOUND with
    | sound_regular_state STK AN EM RO MM GE SP =>
      rename_i sp0 ae am bc
      have P : function_nodes_positive f := POS
      have POS' := P.2 _ _ H _ (List.mem_singleton_self _)
      have TR : transfer f (romem_for prog) pc ae am = transfer_call ae am args res := by
        unfold transfer; rw [H]
      unfold transfer_call analyze_call at TR
      by_cases NOLEAK : (pincl am.am_nonstack Nonstack
          && List.all (aregs ae args) (fun av => vpincl av Nonstack)) = true
      · -- private call
        rw [if_pos NOLEAK] at TR
        simp only [Bool.and_eq_true, List.all_eq_true] at NOLEAK
        obtain ⟨H2, H3⟩ := NOLEAK
        have SUCC := analyze_successor _ _ _ _ _ _ _ _ _ POS' AN H (List.mem_singleton_self _) TR
        rw [TR] at SUCC
        obtain ⟨bc', A, B, C, D, E, F, G⟩ :=
          hide_stack _ _ _ _ _ _ GE RO MM SP (pincl_ge _ _ H2)
        apply sound_call_state (bc := bc')
        · exact sound_stack_private_call (bc' := bc) (bound' := Mem.nextblock m) STK (Nat.le_refl _)
            MM.mmatch_below B SP (fun b _ h => C b h) GE SUCC EM (MM.mmatch_stack _ SP)
        · intro v hv
          obtain ⟨r, Pr, Qr⟩ := list_in_map_inv _ _ _ hv
          subst Pr
          exact D _ (areg ae r) (vpincl_ge _ _ (H3 _ (List.mem_map_of_mem Qr)))
            (areg_sound _ _ _ _ EM)
        · exact F
        · exact G
        · exact E
        · exact A
      · -- public call
        rw [if_neg NOLEAK] at TR
        have SUCC := analyze_successor _ _ _ _ _ _ _ _ _ POS' AN H (List.mem_singleton_self _) TR
        rw [TR] at SUCC
        obtain ⟨bc', A, B, C, D, E, F, G⟩ := anonymize_stack _ _ _ _ _ _ GE RO MM SP
        apply sound_call_state (bc := bc')
        · exact sound_stack_public_call (bc' := bc) (bound' := Mem.nextblock m) STK (Nat.le_refl _)
            MM.mmatch_below B SP (fun b _ h => C b h) GE SUCC EM
        · intro v hv
          obtain ⟨r, Pr, Qr⟩ := list_in_map_inv _ _ _ hv
          subst Pr
          exact D _ (areg ae r) (areg_sound _ _ _ _ EM)
        · exact F
        · exact G
        · exact E
        · exact A
  | exec_Itailcall s f stk pc rs m sig ros args fd m' H H0 H1 H2 =>
    -- tailcall
    cases SOUND with
    | sound_regular_state STK AN EM RO MM GE SP =>
      rename_i ae am bc
      obtain ⟨bc', A, B, C, D, E, F, G⟩ := anonymize_stack _ _ _ _ _ _ GE RO MM SP
      apply sound_call_state (bc := bc')
      · rw [Mem.nextblock_free H2]
        apply sound_stack_new_bound prog ge _ _ _ stk
        · apply sound_stack_exten prog ge bc
          · exact sound_stack_free prog ge _ _ _ _ _ _ _ _ H2 STK
          · intro b h; exact C b (Nat.ne_of_lt h)
        · exact Nat.le_of_lt (MM.mmatch_below stk (by rw [SP]; nofun))
      · intro v hv
        obtain ⟨r, Pr, Qr⟩ := list_in_map_inv _ _ _ hv
        subst Pr
        exact D _ (areg ae r) (areg_sound _ _ _ _ EM)
      · exact romatch_free _ _ _ _ _ _ _ H2 F
      · exact mmatch_free _ _ _ _ _ _ _ H2 G
      · exact E
      · exact A
  | exec_Ibuiltin s f sp pc rs m ef args res pc' vargs t vres m' H H0 H1 =>
    -- builtin
    cases SOUND with
    | sound_regular_state STK AN EM RO MM GE SP =>
      rename_i sp0 ae am bc
      have P : function_nodes_positive f := POS
      have POS' := P.2 _ _ H _ (List.mem_singleton_self _)
      have SPVALID : Plt sp0 (Mem.nextblock m) := MM.mmatch_below sp0 (by rw [SP]; nofun)
      have TR : transfer f (romem_for prog) pc ae am = transfer_builtin ae am (romem_for prog) ef args res := by
        unfold transfer; rw [H]
      -- The default case
      have DEFAULT :
          transfer f (romem_for prog) pc ae am = transfer_builtin_default ae am (romem_for prog) args res →
          sound_state_base prog ge
            (state.State s f (Vptr sp0 Ptrofs.zero) pc' (regmap_setres res vres rs) m') := by
        intro TR'
        unfold transfer_builtin_default analyze_call at TR'
        have ARGS := abuiltin_args_sound _ _ _ _ _ _ _ _ EM RO MM GE SP _ _ H0
        by_cases NOLEAK : (pincl am.am_nonstack Nonstack
            && List.all (List.map (abuiltin_arg ae am (romem_for prog)) args)
                 (fun av => vpincl av Nonstack)) = true
        · -- private builtin call
          rw [if_pos NOLEAK] at TR'
          simp only [Bool.and_eq_true, List.all_eq_true] at NOLEAK
          obtain ⟨H2, H3⟩ := NOLEAK
          obtain ⟨bc1, A, B, C, D, E, F, G⟩ :=
            hide_stack _ _ _ _ _ _ GE RO MM SP (pincl_ge _ _ H2)
          obtain ⟨bc2, J, K, L, M, N, O, P, Q⟩ :=
            ECM
              _ _ _ _ _ _ _ _ _ _ H1 E
              (fun v hv => by
                obtain ⟨av, U, V⟩ := list_forall2_in_left _ _ _ _ ARGS hv
                exact D _ _ (vpincl_ge _ _ (H3 _ U)) V)
              F G A
          obtain ⟨bc3, U, V, W, X, Y, Z, AA⟩ :=
            return_from_private_call bc bc2 (Mem.nextblock m) sp0 ge rs ae vres m' (romem_for prog) am
              MM.mmatch_below (by rw [K _ SPVALID]; exact B) SP
              (fun b h1 h2 => by rw [K _ h1, C _ h2]) GE EM
              (bmatch_inv _ _ _ _ _ (MM.mmatch_stack _ SP) (fun ofs n _ => Q _ _ _ SPVALID B))
              (ECN _ _ _ _ _ _ _ H1)
              L N O M P
          exact sound_succ_state prog ge bc3 _ _ _ _ _ _ _ _ _ _ _ _ POS' AN H
            (List.mem_singleton_self _) TR' (set_builtin_res_sound _ _ _ _ _ _ V U) X W Y Z
            (sound_stack_exten prog ge bc _ _ _ _
              (sound_stack_inv prog ge _ _ _ _ _ STK (fun b ofs n h1 h2 _ =>
                Q b ofs n (Nat.lt_trans h1 SPVALID) (by rw [C b (Nat.ne_of_lt h1)]; exact h2)))
              (fun b h => AA b h))
        · -- public builtin call
          rw [if_neg NOLEAK] at TR'
          obtain ⟨bc1, A, B, C, D, E, F, G⟩ := anonymize_stack _ _ _ _ _ _ GE RO MM SP
          obtain ⟨bc2, J, K, L, M, N, O, P, Q⟩ :=
            ECM
              _ _ _ _ _ _ _ _ _ _ H1 E
              (fun v hv => by
                obtain ⟨av, U, V⟩ := list_forall2_in_left _ _ _ _ ARGS hv
                exact D _ _ V)
              F G A
          obtain ⟨bc3, U, V, W, X, Y, Z, AA⟩ :=
            return_from_public_call bc bc2 (Mem.nextblock m) sp0 ge rs ae vres m' (romem_for prog)
              MM.mmatch_below (by rw [K _ SPVALID]; exact B) SP
              (fun b h1 h2 => by rw [K _ h1, C _ h2]) GE EM
              (ECN _ _ _ _ _ _ _ H1)
              L N O M P
          exact sound_succ_state prog ge bc3 _ _ _ _ _ _ _ _ _ _ _ _ POS' AN H
            (List.mem_singleton_self _) TR' (set_builtin_res_sound _ _ _ _ _ _ V U) X W Y Z
            (sound_stack_exten prog ge bc _ _ _ _
              (sound_stack_inv prog ge _ _ _ _ _ STK (fun b ofs n h1 h2 _ =>
                Q b ofs n (Nat.lt_trans h1 SPVALID) (by rw [C b (Nat.ne_of_lt h1)]; exact h2)))
              (fun b h => AA b h))
      have SUCC : ∀ ae' am', transfer f (romem_for prog) pc ae am = VA.State ae' am' →
          ematch bc (regmap_setres res vres rs) ae' → mmatch bc m' am' →
          romatch bc m' (romem_for prog) → sound_stack prog ge bc s m' sp0 →
          sound_state_base prog ge
            (state.State s f (Vptr sp0 Ptrofs.zero) pc' (regmap_setres res vres rs) m') :=
        fun ae' am' TR' EM' MM' RO' STK' =>
          sound_succ_state prog ge bc _ _ _ _ _ _ _ _ _ _ _ _ POS' AN H
            (List.mem_singleton_self _) TR' EM' MM' RO' GE SP STK'
      cases ef with
      | EF_builtin name sg =>
        -- builtin function
        cases LK : lookup_builtin_function name sg with
        | none => exact DEFAULT (by rw [TR]; simp only [transfer_builtin, LK])
        | some bf =>
          cases ES : eval_static_builtin_function ae am (romem_for prog) bf args with
          | none => exact DEFAULT (by rw [TR]; simp only [transfer_builtin, LK, ES])
          | some av =>
            have H1' : Events.known_builtin_sem bf ge vargs m t vres m' := by
              simp only [Events.external_call, Events.builtin_or_external_sem, LK] at H1; exact H1
            cases H1' with
            | known_builtin_sem_intro _ _ h =>
              exact SUCC _ _ (by rw [TR]; simp only [transfer_builtin, LK, ES])
                (set_builtin_res_sound _ _ _ _ _ _ EM
                  (eval_static_builtin_function_sound _ _ _ _ _ _ _ _ _ _ _ _ _
                    EM RO MM GE SP H0 ES h))
                MM RO STK
      | EF_vload chunk =>
        -- volatile load
        match args, H0, TR with
        | [], _, TR => exact DEFAULT TR
        | _ :: _ :: _, _, TR => exact DEFAULT TR
        | [addr], H0, TR =>
          cases H0 with
          | list_forall2_cons _ va _ _ h0 hn =>
            cases hn
            cases H1 with
            | volatile_load_sem_intro b ofs _ _ _ hl =>
              have VM1 := abuiltin_arg_sound _ _ _ _ _ _ _ _ EM RO MM GE SP _ _ h0
              refine SUCC _ _ TR (set_builtin_res_sound _ _ _ _ _ _ EM ?_) MM RO STK
              cases hl with
              | volatile_load_vol id ev v h1 h2 h3 =>
                -- true volatile access
                have V : vmatch bc v (Ifptr Glob) := by
                  generalize type_of_chunk chunk = ty at h3
                  cases h3 with
                  | ev_match_ptr id' b' ofs' _ h4 =>
                    exact vmatch_ifptr_p (pmatch_glob ((GE.1 _ _).1 h4))
                  | _ => constructor
                show vmatch bc _ (if va_strict () then _ else _)
                split
                · exact vmatch_lub_r _ _ _ _ (vnormalize_sound _ _ _ _ V)
                · exact vnormalize_sound _ _ _ _ (vmatch_ge _ _ _ _ (vge_ip_ip pge_top) V)
              | volatile_load_nonvol v h1 h2 =>
                -- normal memory access
                have V := loadv_sound bc chunk m (Vptr b ofs) _ _ _ _ h2 RO MM VM1
                show vmatch bc _ (if va_strict () then _ else _)
                split
                · exact vmatch_lub_l _ _ _ _ V
                · exact vnormalize_cast _ _ _ _ _ _ _ h2 (vmatch_top _ _ _ V)
      | EF_vstore chunk =>
        -- volatile store
        match args, H0, TR with
        | [], _, TR => exact DEFAULT TR
        | [_], _, TR => exact DEFAULT TR
        | _ :: _ :: _ :: _, _, TR => exact DEFAULT TR
        | [addr, src], H0, TR =>
          cases H0 with
          | list_forall2_cons _ va1 _ _ h0 hn =>
            cases hn with
            | list_forall2_cons _ va2 _ _ h2 hn' =>
              cases hn'
              have VM1 := abuiltin_arg_sound _ _ _ _ _ _ _ _ EM RO MM GE SP _ _ h0
              have VM2 := abuiltin_arg_sound _ _ _ _ _ _ _ _ EM RO MM GE SP _ _ h2
              cases H1 with
              | volatile_store_sem_intro b ofs _ v _ _ hs =>
                cases hs with
                | volatile_store_vol id ev h1 h2 h3 =>
                  -- true volatile access
                  exact SUCC _ _ TR (set_builtin_res_sound _ _ _ _ _ _ EM vmatch_num_undef)
                    (mmatch_lub_l _ _ _ _ MM) RO STK
                | volatile_store_nonvol =>
                  -- normal memory access
                  rename_i hst
                  exact SUCC _ _ TR (set_builtin_res_sound _ _ _ _ _ _ EM vmatch_num_undef)
                    (mmatch_lub_r _ _ _ _ (storev_sound bc chunk m (Vptr b ofs) _ _ _ _ _ hst MM VM1 VM2))
                    (romatch_store _ _ _ _ _ _ _ _ hst RO)
                    (sound_stack_storev prog ge chunk m (Vptr b ofs) _ _ _ _ _ _ hst VM1 STK)
      | EF_memcpy sz al =>
        -- memcpy
        match args, H0, TR with
        | [], _, TR => exact DEFAULT TR
        | [_], _, TR => exact DEFAULT TR
        | _ :: _ :: _ :: _, _, TR => exact DEFAULT TR
        | [dst, src], H0, TR =>
          cases H0 with
          | list_forall2_cons _ va1 _ _ h0 hn =>
            cases hn with
            | list_forall2_cons _ va2 _ _ h2 hn' =>
              cases hn'
              have VM1 := abuiltin_arg_sound _ _ _ _ _ _ _ _ EM RO MM GE SP _ _ h0
              have VM2 := abuiltin_arg_sound _ _ _ _ _ _ _ _ EM RO MM GE SP _ _ h2
              cases H1 with
              | extcall_memcpy_sem_intro bdst odst bsrc osrc _ bytes _ _ _ _ _ _ _ h7 h8 =>
                exact SUCC _ _ TR (set_builtin_res_sound _ _ _ _ _ _ EM vmatch_num_undef)
                  (storebytes_sound _ _ _ _ _ _ _ _ _ _ h8 MM (match_aptr_of_aval _ _ _ _ VM1)
                    (Mem.loadbytes_length _ _ _ _ _ h7)
                    (fun b' ofs' qt i hin => loadbytes_sound _ _ _ _ _ _ _ _ _ h7 RO MM
                      (match_aptr_of_aval _ _ _ _ VM2) b' ofs' qt i hin))
                  (romatch_storebytes _ _ _ _ _ _ _ h8 RO)
                  (sound_stack_storebytes prog ge _ _ _ _ _ _ _ _ _ h8 VM1 STK)
      | EF_annot kind txt targs =>
        -- annot
        cases H1 with
        | extcall_annot_sem_intro _ _ =>
          exact SUCC _ _ TR (set_builtin_res_sound _ _ _ _ _ _ EM vmatch_num_undef) MM RO STK
      | EF_annot_val kind txt targ =>
        -- annot val
        match args, H0, TR with
        | [], _, TR => exact DEFAULT TR
        | _ :: _ :: _, _, TR => exact DEFAULT TR
        | [a], H0, TR =>
          cases H0 with
          | list_forall2_cons _ va _ _ h0 hn =>
            cases hn
            cases H1 with
            | extcall_annot_val_sem_intro _ _ _ _ =>
              exact SUCC _ _ TR (set_builtin_res_sound _ _ _ _ _ _ EM
                (abuiltin_arg_sound _ _ _ _ _ _ _ _ EM RO MM GE SP _ _ h0)) MM RO STK
      | EF_debug kind txt targs =>
        -- debug
        cases H1 with
        | extcall_debug_sem_intro =>
          exact SUCC _ _ TR (set_builtin_res_sound _ _ _ _ _ _ EM vmatch_num_undef) MM RO STK
      | EF_external _ _ => exact DEFAULT TR
      | EF_runtime _ _ => exact DEFAULT TR
      | EF_malloc => exact DEFAULT TR
      | EF_free => exact DEFAULT TR
      | EF_inline_asm _ _ _ => exact DEFAULT TR
  | exec_Icond s f sp pc rs m cond args ifso ifnot b pc' H H0 H1 =>
    -- cond
    cases SOUND with
    | sound_regular_state STK AN EM RO MM GE SP =>
      have P : function_nodes_positive f := POS
      have MEM : pc' ∈ successors_instr (.Icond cond args ifso ifnot) := by
        subst H1; cases b <;> simp [successors_instr]
      exact sound_succ_state prog ge _ _ _ _ _ _ _ _ _ _ _ _ _
        (P.2 _ _ H _ MEM) AN H MEM (by unfold transfer; rw [H]) EM MM RO GE SP STK
  | exec_Ijumptable s f sp pc rs m arg tbl n pc' H H0 H1 =>
    -- jumptable
    cases SOUND with
    | sound_regular_state STK AN EM RO MM GE SP =>
      have P : function_nodes_positive f := POS
      have MEM : pc' ∈ successors_instr (.Ijumptable arg tbl) := list_nth_z_in _ _ _ H1
      exact sound_succ_state prog ge _ _ _ _ _ _ _ _ _ _ _ _ _
        (P.2 _ _ H _ MEM) AN H MEM (by unfold transfer; rw [H]) EM MM RO GE SP STK
  | exec_Ireturn s f stk pc rs m or m' H H0 =>
    -- return
    cases SOUND with
    | sound_regular_state STK AN EM RO MM GE SP =>
      rename_i ae am bc
      obtain ⟨bc', A, B, C, D, E, F, G⟩ := anonymize_stack _ _ _ _ _ _ GE RO MM SP
      apply sound_return_state (bc := bc')
      · rw [Mem.nextblock_free H0]
        apply sound_stack_new_bound prog ge _ _ _ stk
        · apply sound_stack_exten prog ge bc
          · exact sound_stack_free prog ge _ _ _ _ _ _ _ _ H0 STK
          · intro b h; exact C b (Nat.ne_of_lt h)
        · exact Nat.le_of_lt (MM.mmatch_below stk (by rw [SP]; nofun))
      · cases or with
        | some r => exact D _ _ (areg_sound _ _ _ r EM)
        | none => exact vmatch_ifptr_undef
      · exact romatch_free _ _ _ _ _ _ _ H0 F
      · exact mmatch_free _ _ _ _ _ _ _ H0 G
      · exact E
      · exact A
  | exec_function_internal s f args m m' stk H H0 =>
    -- internal function
    cases SOUND with
    | sound_call_state STK ARGS RO MM GE NOSTK =>
      rename_i bc
      have P : function_nodes_positive f := POS
      obtain ⟨bc', A, B, C, D, E, F, G⟩ := allocate_stack _ _ _ _ _ _ _ _ H0 GE RO MM NOSTK
      obtain ⟨ae, am, AN, EM, MM'⟩ := analyze_entrypoint (romem_for prog) f args m' bc' P.1
        (fun v h => G v Vtop (ARGS v h)) H E
      have SPEQ : stk = Mem.nextblock m := Mem.alloc_result H0
      apply sound_regular_state (bc := bc')
      · rw [SPEQ]
        apply sound_stack_exten prog ge bc
        · apply sound_stack_inv prog ge _ _ _ _ _ STK
          intro b ofs n h _ _
          exact Mem.loadbytes_alloc_unchanged H0 _ _ _ h
        · intro b h; apply F; rw [SPEQ]; exact h
      · exact AN
      · exact EM
      · exact D
      · exact MM'
      · exact C
      · exact B
  | exec_function_external s ef args res t m m' H =>
    -- external function
    cases SOUND with
    | sound_call_state STK ARGS RO MM GE NOSTK =>
      rename_i bc
      obtain ⟨bc', A, B, C, D, E, F, G, K⟩ :=
        ECM
          _ _ _ _ _ _ _ _ _ _ H GE ARGS RO MM NOSTK
      apply sound_return_state (bc := bc')
      · apply sound_stack_new_bound prog ge _ _ _ (Mem.nextblock m)
        · apply sound_stack_exten prog ge bc
          · apply sound_stack_inv prog ge _ _ _ _ _ STK
            intro b ofs n h1 h2 _
            exact K b ofs n h1 h2
          · exact B
        · exact ECN _ _ _ _ _ _ _ H
      · exact C
      · exact E
      · exact F
      · exact D
      · exact G
  | exec_return res f sp pc rs s vres m =>
    -- return
    cases SOUND with
    | sound_return_state STK RES RO MM GE NOSTK =>
      rename_i bc
      cases STK with
      | sound_stack_public_call STK INCR BELOW SP SP' SAME GE' AN EM =>
        -- from public call
        rename_i bc' bound' ae
        obtain ⟨bc1, A, B, C, D, E, F, G⟩ :=
          return_from_public_call bc' bc bound' _ ge rs ae vres m (romem_for prog) BELOW SP SP'
            (fun b h1 h2 => (SAME b h1 h2).symm) GE' EM INCR RES RO MM GE NOSTK
        cases EQ : (analyze (romem_for prog) f) !! pc with
        | Bot => rw [EQ] at AN; exact AN.elim
        | State ae' am' =>
          rw [EQ] at AN
          obtain ⟨A1, A2⟩ := AN
          apply sound_regular_state (bc := bc1)
          · exact sound_stack_exten prog ge bc' _ _ _ _ STK (fun b h => G b h)
          · exact EQ
          · exact ematch_ge _ _ _ _ (ematch_update _ _ _ _ _ _ B A) A1
          · exact C
          · exact A2 _ _ D
          · exact E
          · exact F
      | sound_stack_private_call STK INCR BELOW SP SP' SAME GE' AN EM CONTENTS =>
        -- from private call
        rename_i bc' bound' ae am
        obtain ⟨bc1, A, B, C, D, E, F, G⟩ :=
          return_from_private_call bc' bc bound' _ ge rs ae vres m (romem_for prog) am BELOW SP SP'
            (fun b h1 h2 => (SAME b h1 h2).symm) GE' EM CONTENTS INCR RES RO MM GE NOSTK
        cases EQ : (analyze (romem_for prog) f) !! pc with
        | Bot => rw [EQ] at AN; exact AN.elim
        | State ae' am' =>
          rw [EQ] at AN
          obtain ⟨A1, A2⟩ := AN
          apply sound_regular_state (bc := bc1)
          · exact sound_stack_exten prog ge bc' _ _ _ _ STK (fun b h => G b h)
          · exact EQ
          · exact ematch_ge _ _ _ _ (ematch_update _ _ _ _ _ _ B A) A1
          · exact C
          · exact A2 _ _ D
          · exact E
          · exact F


include external_functions_properties inline_assembly_properties in
theorem sound_step_base :
    ∀ st t st', state_nodes_positive st →
    RTL.step S ge st t st' → sound_state_base prog ge st → sound_state_base prog ge st' := by
  -- Lean: Rocq's proof is `sound_step_base_gen`.
  exact sound_step_base_gen S prog ge
    (external_call_match S external_functions_properties inline_assembly_properties)
    (Events.external_call_nextblock S external_functions_properties inline_assembly_properties)

end SOUNDNESS

/-! ## Extension to separate compilation -/

section LINKING

variable (prog : program)

local notation "ge" => Genv.globalenv prog

inductive sound_state : state → Prop where
  | sound_state_intro : ∀ st,
      (∀ cunit, linkorder cunit prog → sound_state_base cunit ge st) →
      sound_state st

export sound_state (sound_state_intro)

include external_functions_properties inline_assembly_properties in
theorem sound_step :
    ∀ st t st', state_nodes_positive st →
    RTL.step S ge st t st' → sound_state prog st → sound_state prog st' := by
  intro st t st' POS H H0
  cases H0 with
  | sound_state_intro h =>
    exact sound_state_intro _ (fun cunit L =>
      sound_step_base S external_functions_properties inline_assembly_properties cunit ge
        st t st' POS H (h cunit L))

theorem sound_state_inv :
    ∀ st cunit,
    sound_state prog st → linkorder cunit prog → sound_state_base cunit ge st := by
  intro st cunit H H0
  cases H with
  | sound_state_intro h => exact h _ H0

end LINKING

/-! Lean-only (P3 support for `sound_step`, no Rocq counterpart): the premise
`state_nodes_positive` holds along every execution of a program whose internal functions satisfy
`function_nodes_positive`; `nodes_positive_inv` adds the functions of the call stack. -/

section NODES_POSITIVE

variable (ge : genv)

/-- Lean: the functions of the call stack of a state. -/
def state_stack : state → List stackframe
  | state.State s _ _ _ _ _ => s
  | state.Callstate s _ _ _ => s
  | state.Returnstate s _ _ => s

/-- Lean: `function_nodes_positive` for the current function and the functions of the stack. -/
def nodes_positive_inv (st : state) : Prop :=
  state_nodes_positive st ∧
  ∀ fr, fr ∈ state_stack st →
    match fr with
    | stackframe.Stackframe _ f _ _ _ => function_nodes_positive f

/-- Lean: every internal function of `ge` satisfies `function_nodes_positive`. -/
def genv_nodes_positive : Prop :=
  ∀ b f, Genv.find_funct_ptr ge b = some (fundef.Internal f) → function_nodes_positive f

private theorem find_function_nodes_positive :
    genv_nodes_positive ge →
    ∀ ros rs fd, find_function ge ros rs = some fd →
    ∀ s args m, state_nodes_positive (state.Callstate s fd args m) := by
  intro G ros rs fd H s args m
  have FP : ∃ b, Genv.find_funct_ptr ge b = some fd := by
    cases ros with
    | inl r =>
      obtain ⟨b, E⟩ := Genv.find_funct_inv _ _ _ H
      have H' : Genv.find_funct ge rs#r = some fd := H
      rw [E, Genv.find_funct_find_funct_ptr] at H'
      exact ⟨b, H'⟩
    | inr id =>
      have H' : (match Genv.find_symbol ge id with
          | none => none | some b => Genv.find_funct_ptr ge b) = some fd := H
      split at H'
      · cases H'
      · exact ⟨_, H'⟩
  obtain ⟨b, FB⟩ := FP
  cases fd with
  | Internal f => exact G b f FB
  | External ef => trivial

theorem nodes_positive_inv_step :
    genv_nodes_positive ge →
    ∀ S st t st', RTL.step S ge st t st' → nodes_positive_inv st → nodes_positive_inv st' := by
  intro G S st t st' H INV
  obtain ⟨P, STK⟩ := INV
  cases H with
  | exec_Icall s f sp pc rs m sig ros args res pc' fd _ H0 _ =>
    refine ⟨find_function_nodes_positive ge G _ _ _ H0 _ _ _, ?_⟩
    intro fr hfr
    cases hfr with
    | head => exact P
    | tail _ h => exact STK _ h
  | exec_Itailcall s f stk pc rs m sig ros args fd m' _ H0 _ _ =>
    exact ⟨find_function_nodes_positive ge G _ _ _ H0 _ _ _, STK⟩
  | exec_Ireturn => exact ⟨trivial, STK⟩
  | exec_function_internal s f args m m' stk _ _ => exact ⟨P, STK⟩
  | exec_function_external => exact ⟨trivial, STK⟩
  | exec_return res f sp pc rs s vres m =>
    exact ⟨STK _ (List.mem_cons_self ..), fun fr h => STK fr (List.mem_cons_of_mem _ h)⟩
  | _ => exact ⟨P, STK⟩

end NODES_POSITIVE

theorem nodes_positive_inv_initial :
    ∀ prog st, genv_nodes_positive (Genv.globalenv prog) →
    initial_state prog st → nodes_positive_inv st := by
  intro prog st G H
  cases H with
  | initial_state_intro b f m0 _ _ H2 _ =>
    refine ⟨?_, fun fr h => nomatch h⟩
    cases f with
    | Internal f => exact G b f H2
    | External ef => trivial

/-! ## Soundness of the initial memory abstraction -/

section INITIAL

variable (prog : program)

local notation "ge" => Genv.globalenv prog

theorem initial_block_classification :
    ∀ m,
    Genv.init_mem prog = some m →
    ∃ bc,
       genv_match bc ge
    ∧ bc_below bc (Mem.nextblock m)
    ∧ bc_nostack bc
    ∧ (∀ b id, bc b = BCglob id → Genv.find_symbol ge id = some b)
    ∧ (∀ b, Mem.valid_block m b → bc b ≠ BCinvalid) := by
  intro m H
  let f := fun b =>
    if Plt b (Genv.genv_next ge) then
      match Genv.invert_symbol ge b with
      | none => BCother
      | some id => BCglob id
    else
      BCinvalid
  have F_glob : ∀ b1 b2 id, f b1 = BCglob id → f b2 = BCglob id → b1 = b2 := by
    intro b1 b2 id H0 H1
    dsimp only [f] at H0 H1
    by_cases p1 : Plt b1 (Genv.genv_next ge)
    · rw [if_pos p1] at H0
      cases I1 : Genv.invert_symbol ge b1 with
      | none => rw [I1] at H0; cases H0
      | some id1 =>
        rw [I1] at H0; cases H0
        by_cases p2 : Plt b2 (Genv.genv_next ge)
        · rw [if_pos p2] at H1
          cases I2 : Genv.invert_symbol ge b2 with
          | none => rw [I2] at H1; cases H1
          | some id2 =>
            rw [I2] at H1; cases H1
            have A := Genv.invert_find_symbol _ _ _ I1
            have B := Genv.invert_find_symbol _ _ _ I2
            rw [A] at B; cases B; rfl
        · rw [if_neg p2] at H1; cases H1
    · rw [if_neg p1] at H0; cases H0
  have F_stack : ∀ b1 b2, f b1 = BCstack → f b2 = BCstack → b1 = b2 := by
    intro b1 b2 H0 _
    dsimp only [f] at H0
    by_cases p1 : Plt b1 (Genv.genv_next ge)
    · rw [if_pos p1] at H0
      cases I1 : Genv.invert_symbol ge b1 <;> rw [I1] at H0 <;> cases H0
    · rw [if_neg p1] at H0; cases H0
  let bc := block_classification.BC f F_stack F_glob
  have hbc : ∀ b, bc b = f b := fun _ => rfl
  refine ⟨bc, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro id b
    constructor
    · intro h
      rw [hbc]; dsimp only [f]
      rw [if_pos (Genv.genv_symb_range ge _ _ h), Globalenvs.Genv.find_invert_symbol _ _ _ h]
    · intro h
      rw [hbc] at h; dsimp only [f] at h
      apply Genv.invert_find_symbol
      by_cases p : Plt b (Genv.genv_next ge)
      · rw [if_pos p] at h
        cases I : Genv.invert_symbol ge b with
        | none => rw [I] at h; cases h
        | some id' => rw [I] at h; cases h; rfl
      · rw [if_neg p] at h; cases h
  · intro b p
    rw [hbc]; dsimp only [f]; rw [if_pos p]
    cases Genv.invert_symbol ge b <;> exact ⟨nofun, nofun⟩
  · intro b h
    rw [hbc] at h; dsimp only [f] at h
    by_cases p : Plt b (Genv.genv_next ge)
    · rw [← Genv.init_mem_genv_next _ _ H]; exact p
    · rw [if_neg p] at h; exact absurd rfl h
  · intro b
    rw [hbc]; dsimp only [f]
    by_cases p : Plt b (Genv.genv_next ge)
    · rw [if_pos p]
      cases Genv.invert_symbol ge b <;> nofun
    · rw [if_neg p]; nofun
  · intro b id h
    rw [hbc] at h; dsimp only [f] at h
    by_cases p : Plt b (Genv.genv_next ge)
    · rw [if_pos p] at h
      cases I : Genv.invert_symbol ge b with
      | none => rw [I] at h; cases h
      | some id' => rw [I] at h; cases h; exact Genv.invert_find_symbol _ _ _ I
    · rw [if_neg p] at h; cases h
  · intro b h
    rw [hbc]; dsimp only [f]
    have p : Plt b (Genv.genv_next ge) := by
      rw [Genv.init_mem_genv_next _ _ H]; exact h
    rw [if_pos p]
    cases Genv.invert_symbol ge b <;> nofun

section INIT

variable (bc : block_classification)
-- Lean: `Genv.globalenv prog` is written out here: with the notation `ge` in this `variable`, the
-- declarations that include `GMATCH` were elaborated with a hole and no error (Lean 4.33).
variable (GMATCH : genv_match bc (Genv.globalenv prog))

theorem store_init_data_summary :
    ∀ ab p id,
    pge Glob (ab_summary ab) →
    pge Glob (ab_summary (store_init_data ab p id)) := by
  intro ab p id H
  have DFL : ∀ chunk av,
      vge (Ifptr Glob) av →
      pge Glob (ab_summary (ablock_store chunk ab p av)) := by
    intro chunk av H0
    show pge Glob (vplub av ab.ab_summary)
    unfold vplub
    cases av with
    | Ptr q => cases H0 with | vge_ip_p h => exact plub_least _ _ _ h H
    | Ifptr q => cases H0 with | vge_ip_ip h => exact plub_least _ _ _ h H
    | _ => exact H
  cases id with
  | Init_int8 n => exact DFL _ _ vge_ip_i
  | Init_int16 n => exact DFL _ _ vge_ip_i
  | Init_int32 n => exact DFL _ _ vge_ip_i
  | Init_int64 n => exact DFL _ _ vge_ip_l
  | Init_float32 n =>
    dsimp only [store_init_data]
    split
    · exact DFL _ _ vge_ip_s
    · exact DFL _ _ (vge_ip_num pge_bot)
  | Init_float64 n =>
    dsimp only [store_init_data]
    split
    · exact DFL _ _ vge_ip_f
    · exact DFL _ _ (vge_ip_num pge_bot)
  | Init_space n => exact H
  | Init_addrof symb ofs => exact DFL _ _ (vge_ip_p pge_glob_gl)

theorem store_init_data_list_summary :
    ∀ idl ab p,
    pge Glob (ab_summary ab) →
    pge Glob (ab_summary (store_init_data_list ab p idl)) := by
  intro idl
  induction idl with
  | nil => intro ab p H; exact H
  | cons a idl IH => intro ab p H; exact IH _ _ (store_init_data_summary _ _ _ H)

include GMATCH in
theorem store_init_data_sound :
    ∀ m b p id m' ab,
    Genv.store_init_data ge m b p id = some m' →
    bmatch bc m b ab →
    bmatch bc m' b (store_init_data ab p id) := by
  intro m b p id m' ab H H0
  cases id with
  | Init_int8 n => exact ablock_store_sound bc _ _ _ _ _ _ _ _ H H0 vmatch_i
  | Init_int16 n => exact ablock_store_sound bc _ _ _ _ _ _ _ _ H H0 vmatch_i
  | Init_int32 n => exact ablock_store_sound bc _ _ _ _ _ _ _ _ H H0 vmatch_i
  | Init_int64 n => exact ablock_store_sound bc _ _ _ _ _ _ _ _ H H0 vmatch_l
  | Init_float32 n =>
    -- float32
    dsimp only [store_init_data]
    split
    · exact ablock_store_sound bc _ _ _ _ _ _ _ _ H H0 vmatch_s
    · exact ablock_store_sound bc _ _ _ _ _ _ _ _ H H0 vmatch_num_s
  | Init_float64 n =>
    -- float64
    dsimp only [store_init_data]
    split
    · exact ablock_store_sound bc _ _ _ _ _ _ _ _ H H0 vmatch_f
    · exact ablock_store_sound bc _ _ _ _ _ _ _ _ H H0 vmatch_num_f
  | Init_space n =>
    -- space
    dsimp only [Genv.store_init_data] at H; cases H; exact H0
  | Init_addrof i ofs =>
    -- addrof
    dsimp only [Genv.store_init_data] at H
    cases FS : Genv.find_symbol ge i with
    | none => rw [FS] at H; cases H
    | some b' =>
      rw [FS] at H
      exact ablock_store_sound bc _ _ _ _ _ _ _ _ H H0
        (vmatch_ptr (pmatch_gl ((GMATCH.1 _ _).1 FS)))

include GMATCH in
theorem store_init_data_list_sound :
    ∀ idl m b p m' ab,
    Genv.store_init_data_list ge m b p idl = some m' →
    bmatch bc m b ab →
    bmatch bc m' b (store_init_data_list ab p idl) := by
  intro idl
  induction idl with
  | nil => intro m b p m' ab H H0; simp only [Genv.store_init_data_list] at H; cases H; exact H0
  | cons a idl IH =>
    intro m b p m' ab H H0
    simp only [Genv.store_init_data_list] at H
    cases SI : Genv.store_init_data ge m b p a with
    | none => rw [SI] at H; cases H
    | some m1 =>
      rw [SI] at H
      exact IH _ _ _ _ _ H (store_init_data_sound prog bc GMATCH _ _ _ _ _ _ SI H0)

theorem store_init_data_other :
    ∀ m b p id m' ab b',
    Genv.store_init_data ge m b p id = some m' →
    b' ≠ b →
    bmatch bc m b' ab →
    bmatch bc m' b' ab := by
  intro m b p id m' ab b' H H0 H1
  apply bmatch_inv bc _ _ _ _ H1
  intro ofs n _
  cases id with
  | Init_space n' => dsimp only [Genv.store_init_data] at H; cases H; rfl
  | Init_addrof i o =>
    dsimp only [Genv.store_init_data] at H
    cases FS : Genv.find_symbol ge i with
    | none => rw [FS] at H; cases H
    | some b'' => rw [FS] at H; exact Mem.loadbytes_store_other H _ _ _ (Or.inl H0)
  | _ => exact Mem.loadbytes_store_other H _ _ _ (Or.inl H0)

theorem store_init_data_list_other :
    ∀ b b' ab idl m p m',
    Genv.store_init_data_list ge m b p idl = some m' →
    b' ≠ b →
    bmatch bc m b' ab →
    bmatch bc m' b' ab := by
  intro b b' ab idl
  induction idl with
  | nil => intro m p m' H _ H1; simp only [Genv.store_init_data_list] at H; cases H; exact H1
  | cons a idl IH =>
    intro m p m' H H0 H1
    simp only [Genv.store_init_data_list] at H
    cases SI : Genv.store_init_data ge m b p a with
    | none => rw [SI] at H; cases H
    | some m1 =>
      rw [SI] at H
      exact IH _ _ _ H H0 (store_init_data_other prog bc _ _ _ _ _ _ _ SI H0 H1)

theorem store_zeros_same :
    ∀ p m b pos n m',
    Globalenvs.store_zeros m b pos n = some m' →
    smatch bc m b p →
    smatch bc m' b p := by
  intro p m b pos n
  induction m, pos, n using Globalenvs.store_zeros.induct b with
  | case1 m pos n h =>
    intro m' H H0; rw [Globalenvs.store_zeros, dif_pos h] at H; cases H; exact H0
  | case2 m pos n h m1 E ih =>
    intro m' H H0; rw [Globalenvs.store_zeros, dif_neg h, E] at H
    -- Lean: Rocq's `change p with (vplub (I Int.zero) p)` is a conversion.
    exact ih m' H (smatch_store bc _ _ _ _ _ _ _ _ (I Int.zero) E H0 vmatch_i)
  | case3 m pos n h E =>
    intro m' H; rw [Globalenvs.store_zeros, dif_neg h, E] at H; cases H

theorem store_zeros_other :
    ∀ b' ab m b p n m',
    Globalenvs.store_zeros m b p n = some m' →
    b' ≠ b →
    bmatch bc m b' ab →
    bmatch bc m' b' ab := by
  intro b' ab m b p n
  induction m, p, n using Globalenvs.store_zeros.induct b with
  | case1 m p n h =>
    intro m' H _ H1; rw [Globalenvs.store_zeros, dif_pos h] at H; cases H; exact H1
  | case2 m p n h m1 E ih =>
    intro m' H H0 H1; rw [Globalenvs.store_zeros, dif_neg h, E] at H
    apply ih m' H H0
    apply bmatch_inv bc _ _ _ _ H1
    intro ofs n _
    exact Mem.loadbytes_store_other E _ _ _ (Or.inl H0)
  | case3 m p n h E =>
    intro m' H; rw [Globalenvs.store_zeros, dif_neg h, E] at H; cases H

def initial_mem_match (bc : block_classification) (m : mem) (g : genv) :=
  ∀ id b v,
  Genv.find_symbol g id = some b → Genv.find_var_info g b = some v →
  v.gvar_volatile = false → v.gvar_readonly = true →
  bmatch bc m b (store_init_data_list (ablock_init Pbot) 0 v.gvar_init)

/-- Lean: Rocq's `PTree.gsspec` without its positivity premise (`PTree.get 0` is always `none`). -/
private theorem ptree_get_set_some' {A : Type} {i j : positive} {x y : A} {m : PTree.t A} :
    PTree.get i (PTree.set j x m) = some y →
    (i = j ∧ 0 < i ∧ y = x) ∨ (i ≠ j ∧ PTree.get i m = some y) := by
  intro H
  by_cases e : i = j
  · subst e
    by_cases hi : 0 < i
    · rw [PTree.gss i hi] at H; cases H; exact Or.inl ⟨rfl, hi, rfl⟩
    · have : i = 0 := Nat.eq_zero_of_not_pos hi
      subst this
      have h0 : ∀ (t : PTree.t A), PTree.get 0 t = none := by
        intro t; cases t <;> simp [PTree.get]
      rw [h0] at H; cases H
  · rw [PTree.gso _ _ _ _ e] at H; exact Or.inr ⟨e, H⟩

include GMATCH in
theorem alloc_global_match :
    ∀ m g idg m',
    Genv.genv_next g = Mem.nextblock m →
    initial_mem_match bc m g →
    Genv.alloc_global ge m idg = some m' →
    initial_mem_match bc m' (Genv.add_global g idg) := by
  intro m g idg m' H H0 H1 id b v H2 H3 H4 H5
  obtain ⟨id1, fd | gv⟩ := idg
  · cases ALLOC : Mem.alloc m 0 1 with
    | mk m1 b1 =>
      simp only [Genv.alloc_global, ALLOC] at H1
      have H2' : PTree.get id (PTree.set id1 g.genv_next g.genv_symb) = some b := H2
      rw [Genv.find_var_info_iff] at H3
      have H3' : PTree.get b (PTree.set g.genv_next (Gfun fd) g.genv_defs) = some (Gvar v) := H3
      rcases ptree_get_set_some' H2' with ⟨_, _, e⟩ | ⟨_, H2''⟩
      · subst e
        rcases ptree_get_set_some' H3' with ⟨_, _, e'⟩ | ⟨ne, _⟩
        · cases e'
        · exact absurd rfl ne
      · have LT : Plt b g.genv_next := g.genv_symb_range _ _ H2''
        rw [PTree.gso _ _ _ _ (Nat.ne_of_lt LT)] at H3'
        have VB : Mem.valid_block m b := by unfold Mem.valid_block; rw [← H]; exact LT
        have NE : b ≠ b1 := Mem.valid_not_valid_diff m b b1 VB (Mem.fresh_block_alloc ALLOC)
        apply bmatch_inv bc m
        · exact H0 id b v H2'' ((Genv.find_var_info_iff _ _ _).2 H3') H4 H5
        · intro ofs n0 _
          rw [Mem.loadbytes_drop H1 _ _ _ (Or.inl NE)]
          exact Mem.loadbytes_alloc_unchanged ALLOC _ _ _ VB
  · cases ALLOC : Mem.alloc m 0 (init_data_list_size gv.gvar_init) with
    | mk m1 b1 =>
      simp only [Genv.alloc_global, ALLOC] at H1
      cases STZ : Globalenvs.store_zeros m1 b1 0 (init_data_list_size gv.gvar_init) with
      | none => rw [STZ] at H1; cases H1
      | some m2 =>
        rw [STZ] at H1
        cases SIDL : Genv.store_init_data_list ge m2 b1 0 gv.gvar_init with
        | none => simp only [SIDL] at H1; cases H1
        | some m3 =>
          simp only [SIDL] at H1
          have H2' : PTree.get id (PTree.set id1 g.genv_next g.genv_symb) = some b := H2
          rw [Genv.find_var_info_iff] at H3
          have H3' : PTree.get b (PTree.set g.genv_next (Gvar gv) g.genv_defs) = some (Gvar v) := H3
          rcases ptree_get_set_some' H2' with ⟨_, _, e⟩ | ⟨_, H2''⟩
          · subst e
            have EQ' : v = gv := by
              rcases ptree_get_set_some' H3' with ⟨_, _, e'⟩ | ⟨ne, _⟩
              · cases e'; rfl
              · exact absurd rfl ne
            subst EQ'
            have EB : g.genv_next = b1 := by rw [Mem.alloc_result ALLOC, H]
            rw [EB]
            apply bmatch_inv bc m3
            · apply store_init_data_list_sound prog bc GMATCH _ _ _ _ _ _ SIDL
              apply ablock_init_sound
              apply store_zeros_same bc _ _ _ _ _ _ STZ
              constructor
              · intro chunk ofs v' h
                rw [Mem.load_alloc_same ALLOC _ _ _ h]; exact vmatch_ifptr_undef
              · intro ofs b' ofs' q i h
                cases Mem.loadbytes_alloc_same ALLOC _ _ _ _ h (List.mem_singleton_self _)
            · intro ofs n0 _
              apply Mem.loadbytes_drop H1
              refine Or.inr (Or.inr (Or.inr ?_))
              unfold Genv.perm_globvar; rw [H4, H5]; exact perm_refl _
          · have LT : Plt b g.genv_next := g.genv_symb_range _ _ H2''
            rw [PTree.gso _ _ _ _ (Nat.ne_of_lt LT)] at H3'
            have VB : Mem.valid_block m b := by unfold Mem.valid_block; rw [← H]; exact LT
            have NE : b ≠ b1 := Mem.valid_not_valid_diff m b b1 VB (Mem.fresh_block_alloc ALLOC)
            apply bmatch_inv bc m3
            · apply store_init_data_list_other prog bc _ _ _ _ _ _ _ SIDL NE
              apply store_zeros_other bc _ _ _ _ _ _ _ STZ NE
              apply bmatch_inv bc m
              · exact H0 id b v H2'' ((Genv.find_var_info_iff _ _ _).2 H3') H4 H5
              · intro ofs n0 _; exact Mem.loadbytes_alloc_unchanged ALLOC _ _ _ VB
            · intro ofs n0 _; exact Mem.loadbytes_drop H1 _ _ _ (Or.inl NE)

include GMATCH in
theorem alloc_globals_match :
    ∀ gl m g m',
    Genv.genv_next g = Mem.nextblock m →
    initial_mem_match bc m g →
    Genv.alloc_globals ge m gl = some m' →
    initial_mem_match bc m' (Genv.add_globals g gl) := by
  intro gl
  induction gl with
  | nil => intro m g m' _ H0 H1; simp only [Genv.alloc_globals] at H1; cases H1; exact H0
  | cons a gl IH =>
    intro m g m' H H0 H1
    simp only [Genv.alloc_globals] at H1
    cases AG : Genv.alloc_global ge m a with
    | none => rw [AG] at H1; cases H1
    | some m1 =>
      rw [AG] at H1
      apply IH m1 (Genv.add_global g a) m' _ _ H1
      · rw [Genv.alloc_global_nextblock _ _ _ _ AG, ← H]; rfl
      · exact alloc_global_match prog bc GMATCH _ _ _ _ H H0 AG

def romem_consistent (defmap : PTree.t (globdef fundef Unit)) (rm : romem) :=
  ∀ id ab,
  PTree.get id rm = some ab →
  ∃ v,
     PTree.get id defmap = some (.Gvar v)
  ∧ v.gvar_readonly = true
  ∧ v.gvar_volatile = false
  ∧ definitive_initializer v.gvar_init = true
  ∧ ab = store_init_data_list (ablock_init Pbot) 0 v.gvar_init

theorem alloc_global_consistent :
    ∀ dm rm idg,
    romem_consistent dm rm →
    romem_consistent (PTree.set idg.1 idg.2 dm) (alloc_global rm idg) := by
  intro dm rm idg H id ab H0
  rcases idg with ⟨id1, f1 | v1⟩
  · dsimp only [alloc_global] at H0 ⊢
    rw [PTree.grspec] at H0
    by_cases e : id = id1
    · rw [if_pos e] at H0; cases H0
    · rw [if_neg e] at H0; rw [PTree.gso _ _ _ _ e]; exact H _ _ H0
  · dsimp only [alloc_global] at H0 ⊢
    cases RO : (v1.gvar_readonly && !v1.gvar_volatile && definitive_initializer v1.gvar_init)
    · simp only [RO, Bool.false_eq_true, ↓reduceIte] at H0
      rw [PTree.grspec] at H0
      by_cases e : id = id1
      · rw [if_pos e] at H0; cases H0
      · rw [if_neg e] at H0; rw [PTree.gso _ _ _ _ e]; exact H _ _ H0
    · simp only [RO, ↓reduceIte] at H0
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at RO
      obtain ⟨⟨R1, R2⟩, R3⟩ := RO
      rcases ptree_get_set_some' H0 with ⟨e, hpos, E⟩ | ⟨ne, H1⟩
      · subst e E
        exact ⟨v1, PTree.gss _ hpos _ _, R1, R2, R3, rfl⟩
      · rw [PTree.gso _ _ _ _ ne]; exact H _ _ H1

theorem romem_for_consistent :
    ∀ cunit, romem_consistent (prog_defmap cunit) (romem_for cunit) := by
  have REC : ∀ l dm rm,
      romem_consistent dm rm →
      romem_consistent (List.foldl (fun m idg => PTree.set idg.1 idg.2 m) dm l)
                       (List.foldl alloc_global rm l) := by
    intro l
    induction l with
    | nil => intro dm rm H; exact H
    | cons a l IH => intro dm rm H; exact IH _ _ (alloc_global_consistent _ _ _ H)
  intro cunit
  apply REC
  intro id ab H; rw [PTree.gempty] at H; cases H

theorem romem_for_consistent_2 :
    ∀ cunit, linkorder cunit prog → romem_consistent (prog_defmap prog) (romem_for cunit) := by
  intro cunit H id ab H0
  obtain ⟨v, DM, RO, VO, DEFN, AB⟩ := romem_for_consistent cunit id ab H0
  obtain ⟨gd, P, Q⟩ := Linking.prog_defmap_linkorder _ _ _ _ H DM
  have : gd = Gvar v := by
    cases Q with
    | linkorder_def_var H2 =>
      cases H2 with
      | @linkorder_vardef_intro info1 info2 i1 i2 ro vo _ H3 =>
        cases info1; cases info2
        dsimp only at DEFN ⊢
        cases H3 with
        | linkorder_varinit_refl => rfl
        | linkorder_varinit_extern => cases DEFN
        | linkorder_varinit_common _ _ => cases DEFN
  subst this
  exact ⟨v, P, RO, VO, DEFN, AB⟩

end INIT

theorem initial_mem_matches :
    ∀ m,
    Genv.init_mem prog = some m →
    ∃ bc,
       genv_match bc ge
    ∧ bc_below bc (Mem.nextblock m)
    ∧ bc_nostack bc
    ∧ (∀ cunit, linkorder cunit prog → romatch bc m (romem_for cunit))
    ∧ (∀ b, Mem.valid_block m b → bc b ≠ BCinvalid) := by
  intro m H
  obtain ⟨bc, GE, BELOW, NOSTACK, INV, VALID⟩ := initial_block_classification prog m H
  refine ⟨bc, GE, BELOW, NOSTACK, ?_, VALID⟩
  intro cunit H0
  have A : initial_mem_match bc m ge := by
    apply alloc_globals_match prog bc GE _ Mem.empty _ _ _ _ H
    · rw [Mem.nextblock_empty]; rfl
    · intro id b v H1
      have H1' : PTree.get id (PTree.empty : PTree.t block) = some b := H1
      rw [PTree.gempty] at H1'; cases H1'
  have B : romem_consistent (prog_defmap prog) (romem_for cunit) :=
    romem_for_consistent_2 prog cunit H0
  intro b id ab H1 H2
  obtain ⟨v, DM, RO, NVOL, DEFN, EQ⟩ := B id ab H2
  rw [Genv.find_def_symbol] at DM
  obtain ⟨b1, FS, FD⟩ := DM
  rw [← Genv.find_var_info_iff] at FD
  have : b1 = b := by
    have := INV _ _ H1
    rw [this] at FS; cases FS; rfl
  subst this
  refine ⟨?_, ?_, ?_⟩
  · subst EQ; exact store_init_data_list_summary _ _ _ pge_bot
  · subst EQ; exact A _ _ _ FS FD NVOL RO
  · obtain ⟨_, Q, _⟩ := Genv.init_mem_characterization prog b1 v m FD H
    intro ofs h
    obtain ⟨_, V⟩ := Q _ _ _ h
    unfold Genv.perm_globvar at V; rw [RO, NVOL] at V
    cases V

end INITIAL

-- Rocq: Require Import Axioms.

theorem sound_initial :
    ∀ prog st, initial_state prog st → sound_state prog st := by
  intro prog st H
  cases H with
  | initial_state_intro b f m0 H0 _ _ _ =>
    obtain ⟨bc, GE, BELOW, NOSTACK, RM, VALID⟩ := initial_mem_matches prog m0 H0
    refine sound_state_intro _ (fun cunit H1 => ?_)
    apply sound_call_state (bc := bc) sound_stack_nil
    · intro v hv; cases hv
    · exact RM cunit H1
    · apply mmatch_inj_top bc m0 m0
      have E : inj_of_bc bc = Mem.flat_inj (Mem.nextblock m0) := by
        -- Lean: Rocq's `extensionality` is `funext`.
        funext x
        unfold Mem.flat_inj
        by_cases p : x < Mem.nextblock m0
        · rw [if_pos p]; exact inj_of_bc_valid _ _ (VALID _ p)
        · rw [if_neg p]; unfold inj_of_bc; rw [bc_below_invalid _ _ _ p BELOW]
      rw [E]; exact Genv.initmem_inject prog m0 H0
    · exact GE
    · exact NOSTACK

-- Rocq: Global Hint Resolve areg_sound aregs_sound: va.

/-! # Interface with other optimizations -/

-- Rocq: Ltac InvSoundState := ...

def avalue (a : VA.t) (r : reg) : aval :=
  match a with
  | VA.Bot => Vbot
  | VA.State ae _am => AE.get r ae

theorem avalue_sound :
    ∀ cunit prog s f sp pc e m r,
    sound_state prog (state.State s f (Vptr sp Ptrofs.zero) pc e m) →
    linkorder cunit prog →
    ∃ bc,
       vmatch bc e#r (avalue ((analyze (romem_for cunit) f) !! pc) r)
    ∧ genv_match bc (Genv.globalenv prog)
    ∧ bc sp = BCstack := by
  intro cunit prog s f sp pc e m r H H0
  cases sound_state_inv _ _ _ H H0 with
  | sound_regular_state _ AN EM _ _ GE SP =>
    exact ⟨_, by unfold avalue; rw [AN]; exact EM r, GE, SP⟩

def aaddr (a : VA.t) (r : reg) : aptr :=
  match a with
  | VA.Bot => Pbot
  | VA.State ae _am => aptr_of_aval (AE.get r ae)

theorem aaddr_sound :
    ∀ cunit prog s f sp pc e m r b ofs,
    sound_state prog (state.State s f (Vptr sp Ptrofs.zero) pc e m) →
    linkorder cunit prog →
    e#r = Vptr b ofs →
    ∃ bc,
       pmatch bc b ofs (aaddr ((analyze (romem_for cunit) f) !! pc) r)
    ∧ genv_match bc (Genv.globalenv prog)
    ∧ bc sp = BCstack := by
  intro cunit prog s f sp pc e m r b ofs H H0 H1
  cases sound_state_inv _ _ _ H H0 with
  | sound_regular_state _ AN EM _ _ GE SP =>
    refine ⟨_, ?_, GE, SP⟩
    unfold aaddr; rw [AN]
    apply match_aptr_of_aval; rw [← H1]; exact EM r

def aaddressing (a : VA.t) (addr : Op.addressing) (args : List reg) : aptr :=
  match a with
  | VA.Bot => Pbot
  | VA.State ae _am => aptr_of_aval (eval_static_addressing addr (aregs ae args))

theorem aaddressing_sound :
    ∀ cunit prog s f sp pc e m addr args b ofs,
    sound_state prog (state.State s f (Vptr sp Ptrofs.zero) pc e m) →
    linkorder cunit prog →
    Op.eval_addressing (Genv.globalenv prog) (Vptr sp Ptrofs.zero) addr e##args = some (Vptr b ofs) →
    ∃ bc,
       pmatch bc b ofs (aaddressing ((analyze (romem_for cunit) f) !! pc) addr args)
    ∧ genv_match bc (Genv.globalenv prog)
    ∧ bc sp = BCstack := by
  intro cunit prog s f sp pc e m addr args b ofs H H0 H1
  cases sound_state_inv _ _ _ H H0 with
  | sound_regular_state _ AN EM _ _ GE SP =>
    refine ⟨_, ?_, GE, SP⟩
    unfold aaddressing; rw [AN]
    apply match_aptr_of_aval
    exact eval_static_addressing_sound GE SP _ _ _ _ H1 (aregs_sound _ _ _ _ EM)

/-- This is a less precise version of `abuiltin_arg`, where memory
    contents are not taken into account. -/
def aaddr_arg (a : VA.t) (ba : builtin_arg reg) : aptr :=
  match a with
  | VA.Bot => Pbot
  | VA.State ae _am =>
      match ba with
      | .BA r => aptr_of_aval (AE.get r ae)
      | .BA_addrstack ofs => Stk ofs
      | .BA_addrglobal id ofs => Gl id ofs
      | _ => Ptop

theorem aaddr_arg_sound_1 :
    ∀ bc rs ae m rm am (ge : genv) sp a b ofs,
    ematch bc rs ae →
    romatch bc m rm →
    mmatch bc m am →
    genv_match bc ge →
    bc sp = BCstack →
    Events.eval_builtin_arg (ge : Senv.t) (fun r : positive => rs # r) (Vptr sp Ptrofs.zero) m a (Vptr b ofs) →
    pmatch bc b ofs (aaddr_arg (VA.State ae am) a) := by
  intro bc rs ae m rm am ge sp a b ofs H H0 H1 H2 H3 H4
  apply pmatch_ge bc _ _ _ (aptr_of_aval (abuiltin_arg ae am rm a))
  · cases a <;> first | exact pge_top | exact pge_refl
  · exact match_aptr_of_aval bc _ _ _ (abuiltin_arg_sound _ _ _ _ _ _ _ _ H H0 H1 H2 H3 _ _ H4)

theorem aaddr_arg_sound :
    ∀ cunit prog s f sp pc e m a b ofs,
    sound_state prog (state.State s f (Vptr sp Ptrofs.zero) pc e m) →
    linkorder cunit prog →
    Events.eval_builtin_arg (Genv.globalenv prog : Senv.t) (fun r => e#r) (Vptr sp Ptrofs.zero) m a
      (Vptr b ofs) →
    ∃ bc,
       pmatch bc b ofs (aaddr_arg ((analyze (romem_for cunit) f) !! pc) a)
    ∧ genv_match bc (Genv.globalenv prog)
    ∧ bc sp = BCstack := by
  intro cunit prog s f sp pc e m a b ofs H H0 H1
  cases sound_state_inv _ _ _ H H0 with
  | sound_regular_state _ AN EM RO MM GE SP =>
    rw [AN]
    exact ⟨_, aaddr_arg_sound_1 _ _ _ _ _ _ _ _ _ _ _ EM RO MM GE SP H1, GE, SP⟩

end CompCert.ValueAnalysis

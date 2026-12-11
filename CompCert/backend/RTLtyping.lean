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
import CompCert.x86.Op
import CompCert.backend.Registers
import CompCert.common.Values
import CompCert.lib.Integers
import CompCert.common.Memory
import CompCert.backend.RTL
import CompCert.backend.Conventions
import CompCert.common.Unityping
import CompCert.backend.Cminortyping
import CompCert.lean.support.ExtSpecProps

-- Lean port of CompCert 3.17 backend/RTLtyping.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.RTLtyping

/-! Typing rules and a type inference algorithm for RTL. -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import Errors.
-- Rocq: Require Import Unityping.
-- Rocq: Require Import Maps.
-- Rocq: Require Import AST.
-- Rocq: Require Import Op.
-- Rocq: Require Import Registers.
-- Rocq: Require Import Globalenvs.
-- Rocq: Require Import Values.
-- Rocq: Require Import Integers.
-- Rocq: Require Import Memory.
-- Rocq: Require Import Events.
-- Rocq: Require Import RTL.
-- Rocq: Require Import Conventions.
-- (The constraint solver `S` is the port's `Cminortyping.S`, see below.)
-- Lean: Rocq's `external_call_well_typed` (an axiom consequence) is
-- `Events.external_call_well_typed_props S hS` under the port's hypotheses (lean/support/ExtSpecProps).
open CompCert.Coqlib CompCert.Errors CompCert.Unityping CompCert.Maps CompCert.AST CompCert.Op
  CompCert.Registers CompCert.Globalenvs CompCert.Values CompCert.Integers CompCert.Events
  CompCert.RTL CompCert.Conventions

/-! # The type system -/

/-- Like Cminor and all intermediate languages, RTL can be equipped with
  a simple type system that statically guarantees that operations
  and addressing modes are applied to the right number of arguments
  and that the arguments are of the correct types.   The type algebra
  is very simple, consisting of the four types `Tint` (for integers
  and pointers), `Tfloat` (for double-precision floats), `Tlong`
  (for 64-bit integers) and `Tsingle` (for single-precision floats).

  Additionally, we impose that each pseudo-register has the same type
  throughout the function.  This requirement helps with register allocation,
  enabling each pseudo-register to be mapped to a single hardware register
  or stack location of the correct type.

  Finally, we also check that the successors of instructions
  are valid, i.e. refer to non-empty nodes in the CFG.

  The typing judgement for instructions is of the form `wt_instr f env
  instr`, where `f` is the current function (used to type-check
  `Ireturn` instructions) and `env` is a typing environment
  associating types to pseudo-registers.  Since pseudo-registers have
  unique types throughout the function, the typing environment does
  not change during type-checking of individual instructions.  One
  point to note is that we have one polymorphic operator, `Omove`,
  which can work over both integers and floats. -/

abbrev regenv := reg → typ

section WT_INSTR

variable (funct : function)

variable (env : regenv)

def valid_successor (s : node) : Prop :=
  ∃ i, (funct.fn_code ! s) = some i

def type_of_builtin_arg (a : builtin_arg reg) : typ :=
  match a with
  | .BA r => env r
  | .BA_int _ => Tint
  | .BA_long _ => Tlong
  | .BA_float _ => Tfloat
  | .BA_single _ => Tsingle
  | .BA_loadstack chunk _ofs => (type_of_chunk chunk)
  | .BA_addrstack _ofs => Tptr
  | .BA_loadglobal chunk _id _ofs => (type_of_chunk chunk)
  | .BA_addrglobal _id _ofs => Tptr
  | .BA_splitlong _hi _lo => Tlong
  | .BA_addptr _a1 _a2 => Tptr

def type_of_builtin_res (r : builtin_res reg) : typ :=
  match r with
  | .BR r => env r
  | _    => Tint

inductive wt_instr : instruction → Prop where
  | wt_Inop :
      ∀ {s},
      valid_successor funct s →
      wt_instr (.Inop s)
  | wt_Iopmove :
      ∀ {r1 r s},
      env r = env r1 →
      valid_successor funct s →
      wt_instr (.Iop Omove [r1] r s)
  | wt_Iop :
      ∀ {op args res s},
      op ≠ Omove →
      args.map env = (type_of_operation op).1 →
      env res = (type_of_operation op).2 →
      valid_successor funct s →
      wt_instr (.Iop op args res s)
  | wt_Iload :
      ∀ {chunk addr args dst s},
      args.map env = type_of_addressing addr →
      env dst = (type_of_chunk chunk) →
      valid_successor funct s →
      wt_instr (.Iload chunk addr args dst s)
  | wt_Istore :
      ∀ {chunk addr args src s},
      args.map env = type_of_addressing addr →
      env src = (type_of_chunk chunk) →
      valid_successor funct s →
      wt_instr (.Istore chunk addr args src s)
  | wt_Icall :
      ∀ {sig ros args res s},
      (match ros with | .inl r => env r = Tptr | .inr _s => True) →
      args.map env = (proj_sig_args sig) →
      env res = (proj_sig_res sig) →
      valid_successor funct s →
      wt_instr (.Icall sig ros args res s)
  | wt_Itailcall :
      ∀ {sig ros args},
      (match ros with | .inl r => env r = Tptr | .inr _s => True) →
      args.map env = (proj_sig_args sig) →
      sig.sig_res = funct.fn_sig.sig_res →
      tailcall_possible sig →
      wt_instr (.Itailcall sig ros args)
  | wt_Ibuiltin :
      ∀ {ef args res s},
      (match ef with | .EF_annot _ _ _ | .EF_debug _ _ _ => True | _ => args.map (type_of_builtin_arg env) = (proj_sig_args (ef_sig ef))) →
      type_of_builtin_res env res = (proj_sig_res (ef_sig ef)) →
      valid_successor funct s →
      wt_instr (.Ibuiltin ef args res s)
  | wt_Icond :
      ∀ {cond args s1 s2},
      args.map env = type_of_condition cond →
      valid_successor funct s1 →
      valid_successor funct s2 →
      wt_instr (.Icond cond args s1 s2)
  | wt_Ijumptable :
      ∀ {arg tbl},
      env arg = Tint →
      (∀ s, s ∈ tbl → valid_successor funct s) →
      list_length_z tbl * 4 ≤ Int.max_unsigned →
      wt_instr (.Ijumptable arg tbl)
  | wt_Ireturn_none :
      funct.fn_sig.sig_res = .Xvoid →
      wt_instr (.Ireturn none)
  | wt_Ireturn_some :
      ∀ {arg ty},
      funct.fn_sig.sig_res ≠ .Xvoid →
      env arg = (proj_sig_res funct.fn_sig) →
      env arg = ty →
      wt_instr (.Ireturn (some arg))

export wt_instr (wt_Inop wt_Iopmove wt_Iop wt_Iload wt_Istore wt_Icall wt_Itailcall wt_Ibuiltin
  wt_Icond wt_Ijumptable wt_Ireturn_none wt_Ireturn_some)

end WT_INSTR

/-- A function `f` is well-typed w.r.t. a typing environment `env`,
   written `wt_function env f`, if all instructions are well-typed,
   parameters agree in types with the function signature, and
   parameters are pairwise distinct. -/

structure wt_function (f : function) (env : regenv) : Prop where
  mk_wt_function ::
    wt_params :
      f.fn_params.map env = (proj_sig_args f.fn_sig)
    wt_norepet :
      list_norepet f.fn_params
    wt_instrs :
      ∀ pc instr,
      (f.fn_code ! pc) = some instr → wt_instr f env instr
    wt_entrypoint :
      valid_successor f f.fn_entrypoint

export wt_function (wt_params wt_norepet wt_instrs wt_entrypoint)

inductive wt_fundef : fundef → Prop where
  | wt_fundef_external : ∀ {ef},
      wt_fundef (.External ef)
  | wt_function_internal : ∀ {f env},
      wt_function f env →
      wt_fundef (.Internal f)

export wt_fundef (wt_fundef_external wt_function_internal)

def wt_program (p : program) : Prop :=
  ∀ i f, (i, Gfun f) ∈ p.prog_defs → wt_fundef f

/-! # Type inference -/

/-! Type inference reuses the generic solver for unification constraints
  defined in module `Unityping`. -/

namespace RTLtypes

-- Lean: Rocq's `Module RTLtypes <: TYPE_ALGEBRA`, packaged as `RTLtypes.instTYPE_ALGEBRA` at
-- Rocq's `End RTLtypes` (CONVENTIONS §5); the port's solver (`S`, below) is specialised to `typ`.
abbrev t := typ

abbrev eq : ∀ (x y : t), Decidable (x = y) := AST.typ_eq

abbrev default : t := Tint

-- Lean: Rocq's `Module RTLtypes <: TYPE_ALGEBRA` as a structure instance (CONVENTIONS §5).
abbrev instTYPE_ALGEBRA : Unityping.TYPE_ALGEBRA := ⟨t, eq, default⟩

end RTLtypes

-- Rocq: Module S := UniSolver(RTLtypes).
/-! Lean: Rocq's `Module S := UniSolver(RTLtypes)`. The functor application over
common/Unityping.lean is not used (positivity, CONVENTIONS P3): `UniSolver.set`/`move` store nothing
at the absent key `0`, so over `UniSolver` `type_function` accepts the register `0` with
inconsistent uses and `type_function_correct` would need the premise "every register of `f` is
positive"; moreover `backend/Allocproof.lean` derives the positivity of the registers defined by an
instruction and of the parameters from the rejection of the key `0` by the port's solver
(`lean/support/RTLtypingPositiveProof.lean`: `typeFunctionDefPositive`,
`typeFunctionParamPositive`). The port's executable solver `Cminortyping.S` (see
`backend/Cminortyping.lean` for the same reason there), specialised to `typ`, is shared with
Cminortyping; its names are re-exported here, so that the text reads `S.typenv`, `S.set`,
`S.satisf`, ... as in Rocq. The bodies of the solver differ from Rocq's `UniSolver` (EXCEPTIONS.md,
`BODY:` rows of `backend/Cminortyping.v` and `backend/RTLtyping.v`). -/
namespace S

export Cminortyping.S (typenv initial set set_list move satisf solve set_incr set_sound
  set_list_incr set_list_sound move_incr move_sound solve_sound)

end S

section INFERENCE

-- Rocq: Local Open Scope error_monad_scope.

variable (f : function)

/-- Checking the validity of successor nodes. -/

def check_successor (s : node) : res Unit :=
  match f.fn_code ! s with
  | none => Error (MSG "bad successor " :: POS s :: [])
  | some _i => OK ()

def check_successors (sl : List node) : res Unit :=
  match sl with
  | [] => OK ()
  | s1 :: sl' => do let _x ← check_successor f s1; check_successors sl'

/-- Check structural constraints and process / record all type constraints. -/

def type_ros (e : S.typenv) (ros : reg ⊕ ident) : res S.typenv :=
  match ros with
  | .inl r => S.set e r Tptr
  | .inr _s => OK e

def is_move (op : operation) : Bool :=
  match op with | Omove => true | _ => false

def type_expect (e : S.typenv) (t1 t2 : typ) : res S.typenv :=
  if t1 = t2 then OK e else Error (msg "unexpected type")

def type_builtin_arg (e : S.typenv) (a : builtin_arg reg) (ty : typ) : res S.typenv :=
  match a with
  | .BA r => S.set e r ty
  | .BA_int _ => type_expect e ty Tint
  | .BA_long _ => type_expect e ty Tlong
  | .BA_float _ => type_expect e ty Tfloat
  | .BA_single _ => type_expect e ty Tsingle
  | .BA_loadstack chunk _ofs => type_expect e ty (type_of_chunk chunk)
  | .BA_addrstack _ofs => type_expect e ty Tptr
  | .BA_loadglobal chunk _id _ofs => type_expect e ty (type_of_chunk chunk)
  | .BA_addrglobal _id _ofs => type_expect e ty Tptr
  | .BA_splitlong _hi _lo => type_expect e ty Tlong
  | .BA_addptr _a1 _a2 => type_expect e ty Tptr

def type_builtin_args (e : S.typenv) (al : List (builtin_arg reg)) (tyl : List typ) :
    res S.typenv :=
  match al, tyl with
  | [], [] => OK e
  | a1 :: al, ty1 :: tyl =>
      do let e1 ← type_builtin_arg e a1 ty1; type_builtin_args e1 al tyl
  | _, _ =>
      Error (msg "builtin arity mismatch")

def type_builtin_res (e : S.typenv) (a : builtin_res reg) (ty : typ) : res S.typenv :=
  match a with
  | .BR r => S.set e r ty
  | _    => type_expect e ty Tint

def type_instr (e : S.typenv) (i : instruction) : res S.typenv :=
  match i with
  | .Inop s =>
      do let _x ← check_successor f s; OK e
  | .Iop op args res s =>
      do let _x ← check_successor f s
         if is_move op then
           match args with
           | [arg] => do let (_changed, e') ← S.move e res arg; OK e'
           | _ => Error (msg "ill-formed move")
         else
          (let (targs, tres) := type_of_operation op
           do let e1 ← S.set_list e args targs; S.set e1 res tres)
  | .Iload chunk addr args dst s =>
      do let _x ← check_successor f s
         let e1 ← S.set_list e args (type_of_addressing addr)
         S.set e1 dst (type_of_chunk chunk)
  | .Istore chunk addr args src s =>
      do let _x ← check_successor f s
         let e1 ← S.set_list e args (type_of_addressing addr)
         S.set e1 src (type_of_chunk chunk)
  | .Icall sig ros args res s =>
      do let _x ← check_successor f s
         let e1 ← type_ros e ros
         let e2 ← S.set_list e1 args (proj_sig_args sig)
         S.set e2 res (proj_sig_res sig)
  | .Itailcall sig ros args =>
      do let e1 ← type_ros e ros
         let e2 ← S.set_list e1 args (proj_sig_args sig)
         if sig.sig_res = f.fn_sig.sig_res then
           if tailcall_is_possible sig
           then OK e2
           else Error (msg "tailcall not possible")
         else Error (msg "bad return type in tailcall")
  | .Ibuiltin ef args res s =>
      let sig := (ef_sig ef)
      do let _x ← check_successor f s
         let e1 ←
           match ef with
           | .EF_annot _ _ _ | .EF_debug _ _ _ => OK e
           | _ => type_builtin_args e args (proj_sig_args sig)
         type_builtin_res e1 res (proj_sig_res sig)
  | .Icond cond args s1 s2 =>
      do let _x1 ← check_successor f s1
         let _x2 ← check_successor f s2
         S.set_list e args (type_of_condition cond)
  | .Ijumptable arg tbl =>
      do let _x ← check_successors f tbl
         let e1 ← S.set e arg Tint
         if list_length_z tbl * 4 ≤ Int.max_unsigned
         then OK e1
         else Error (msg "jumptable too big")
  | .Ireturn optres =>
      match optres, xtype_eq f.fn_sig.sig_res .Xvoid with
      | none, isTrue _ => OK e
      | some r, isFalse _ => S.set e r (proj_sig_res f.fn_sig)
      | _, _ => Error (msg "bad return")

def type_code (e : S.typenv) : res S.typenv :=
  PTree.fold (fun re pc i =>
    match re with
    | Error _ => re
    | OK e =>
        match type_instr f e i with
        | Error msg => Error (MSG "At PC " :: POS pc :: MSG ": " :: msg)
        | OK e' => OK e')
  f.fn_code (OK e)

/-- Solve remaining constraints -/

def check_params_norepet (params : List reg) : res Unit :=
  @ite _ (list_norepet params) (list_norepet_dec Reg.eq params)
    (OK ())
    (Error (msg "duplicate parameters"))

def type_function : res regenv :=
  do let e1 ← type_code f S.initial
     let e2 ← S.set_list e1 f.fn_params (proj_sig_args f.fn_sig)
     let te ← S.solve e2
     let _x1 ← check_params_norepet f.fn_params
     let _x2 ← check_successor f f.fn_entrypoint
     OK te

/-! ## Soundness proof -/

-- Lean: inversion of `do` in the error monad (Rocq's `monadInv`).
private theorem bindOk {A B : Type} {result : res A} {next : A → res B} {value : B}
    (h : Errors.bind result next = OK value) :
    ∃ intermediate, result = OK intermediate ∧ next intermediate = OK value := by
  cases result with
  | Error message => cases h
  | OK intermediate => exact ⟨intermediate, rfl, h⟩

theorem type_ros_incr :
    ∀ e ros e' te, type_ros e ros = OK e' → S.satisf te e' →
    S.satisf te e := by
  intro e ros e' te h hs
  cases ros with
  | inl reg => exact S.set_incr h hs
  | inr id => simp only [type_ros] at h; cases h; exact hs

-- Rocq: Hint Resolve type_ros_incr: ty.

theorem type_ros_sound :
    ∀ e ros e' te, type_ros e ros = OK e' → S.satisf te e' →
    match ros with | .inl r => te r = Tptr | .inr _s => True := by
  intro e ros e' te h hs
  cases ros with
  | inl reg => exact S.set_sound h hs
  | inr id => trivial

theorem check_successor_sound :
    ∀ s x, check_successor f s = OK x → valid_successor f s := by
  intro s x h
  unfold check_successor at h
  cases hcode : f.fn_code ! s with
  | none => simp [hcode] at h
  | some instr => exact ⟨instr, hcode⟩

-- Rocq: Hint Resolve check_successor_sound: ty.

theorem check_successors_sound :
    ∀ sl x, check_successors f sl = OK x → ∀ s, s ∈ sl → valid_successor f s := by
  intro sl x h
  induction sl with
  | nil => simp
  | cons succ rest ih =>
      simp only [check_successors] at h
      obtain ⟨_, hhead, htail⟩ := bindOk h
      intro wanted hmem
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact check_successor_sound f _ _ hhead
      · exact ih htail wanted hrest

theorem type_expect_incr :
    ∀ e ty1 ty2 e' te, type_expect e ty1 ty2 = OK e' → S.satisf te e' →
    S.satisf te e := by
  intro e ty1 ty2 e' te h hs
  unfold type_expect at h
  split at h <;> simp_all

-- Rocq: Hint Resolve type_expect_incr: ty.

theorem type_expect_sound :
    ∀ e ty1 ty2 e', type_expect e ty1 ty2 = OK e' → ty1 = ty2 := by
  intro e ty1 ty2 e' h
  unfold type_expect at h
  split at h <;> simp_all

theorem type_builtin_arg_incr :
    ∀ e a ty e' te, type_builtin_arg e a ty = OK e' → S.satisf te e' →
    S.satisf te e := by
  intro e a ty e' te h hs
  cases a <;> simp only [type_builtin_arg] at h
  all_goals first
    | exact S.set_incr h hs
    | exact type_expect_incr _ _ _ _ _ h hs

theorem type_builtin_args_incr :
    ∀ a ty e e' te, type_builtin_args e a ty = OK e' → S.satisf te e' →
    S.satisf te e := by
  intro a
  induction a with
  | nil => intro ty e e' te h hs; cases ty <;> simp_all [type_builtin_args]
  | cons arg args ih =>
      intro ty e e' te h hs
      cases ty with
      | nil => simp [type_builtin_args] at h
      | cons ty tys =>
          simp only [type_builtin_args] at h
          obtain ⟨next, harg, hrest⟩ := bindOk h
          exact type_builtin_arg_incr _ _ _ _ _ harg (ih _ _ _ _ hrest hs)

theorem type_builtin_res_incr :
    ∀ e a ty e' te, type_builtin_res e a ty = OK e' → S.satisf te e' →
    S.satisf te e := by
  intro e a ty e' te h hs
  cases a <;> simp only [type_builtin_res] at h
  all_goals first
    | exact S.set_incr h hs
    | exact type_expect_incr _ _ _ _ _ h hs

-- Rocq: Hint Resolve type_builtin_args_incr type_builtin_res_incr: ty.

theorem type_builtin_arg_sound :
    ∀ e a ty e' te,
    type_builtin_arg e a ty = OK e' → S.satisf te e' →
    type_of_builtin_arg te a = ty := by
  intro e a ty e' te h hs
  cases a <;> simp only [type_builtin_arg, type_of_builtin_arg] at h ⊢
  all_goals first
    | exact S.set_sound h hs
    | exact (type_expect_sound _ _ _ _ h).symm

theorem type_builtin_args_sound :
    ∀ al tyl e e' te,
    type_builtin_args e al tyl = OK e' → S.satisf te e' →
    List.map (type_of_builtin_arg te) al = tyl := by
  intro al
  induction al with
  | nil => intro tyl e e' te h hs; cases tyl <;> simp_all [type_builtin_args]
  | cons arg args ih =>
      intro tyl e e' te h hs
      cases tyl with
      | nil => simp [type_builtin_args] at h
      | cons ty tys =>
          simp only [type_builtin_args] at h
          obtain ⟨next, harg, hrest⟩ := bindOk h
          rw [List.map_cons, type_builtin_arg_sound _ _ _ _ _ harg
            (type_builtin_args_incr _ _ _ _ _ hrest hs), ih _ _ _ _ hrest hs]

theorem type_builtin_res_sound :
    ∀ e a ty e' te,
    type_builtin_res e a ty = OK e' → S.satisf te e' →
    type_of_builtin_res te a = ty := by
  intro e a ty e' te h hs
  cases a <;> simp only [type_builtin_res, type_of_builtin_res] at h ⊢
  all_goals first
    | exact S.set_sound h hs
    | exact (type_expect_sound _ _ _ _ h).symm

-- Lean: `is_move op = true` exactly for `Omove`.
private theorem is_move_iff (op : operation) : is_move op = true ↔ op = Omove := by
  cases op <;> simp [is_move]

theorem type_instr_incr :
    ∀ e i e' te,
    type_instr f e i = OK e' → S.satisf te e' →
    S.satisf te e := by
  intro env instr env' assignment h hs
  cases instr with
  | Inop succ =>
      obtain ⟨_, _, henv⟩ := bindOk h
      cases henv
      exact hs
  | Iop op args dest succ =>
      obtain ⟨_, _, hbody⟩ := bindOk h
      cases hmove : is_move op
      · simp only [hmove] at hbody
        obtain ⟨next, hargs, hdest⟩ := bindOk hbody
        exact S.set_list_incr hargs
          (S.set_incr hdest hs)
      · simp only [hmove, if_true] at hbody
        cases args with
        | nil => simp at hbody
        | cons source rest =>
            cases rest with
            | nil =>
                obtain ⟨pair, hp, hout⟩ := bindOk hbody
                cases pair with
                | mk changed next =>
                    cases hout
                    exact S.move_incr hp hs
            | cons => simp at hbody
  | Iload chunk addr args dest succ =>
      obtain ⟨_, _, hbody⟩ := bindOk h
      obtain ⟨next, hargs, hdest⟩ := bindOk hbody
      exact S.set_list_incr hargs (S.set_incr hdest hs)
  | Istore chunk addr args source succ =>
      obtain ⟨_, _, hbody⟩ := bindOk h
      obtain ⟨next, hargs, hsource⟩ := bindOk hbody
      exact S.set_list_incr hargs (S.set_incr hsource hs)
  | Icall sig fn args dest succ =>
      obtain ⟨_, _, hbody⟩ := bindOk h
      obtain ⟨env1, hfn, hrest⟩ := bindOk hbody
      obtain ⟨env2, hargs, hdest⟩ := bindOk hrest
      exact type_ros_incr _ _ _ _ hfn (S.set_list_incr hargs
        (S.set_incr hdest hs))
  | Itailcall sig fn args =>
      obtain ⟨env1, hfn, hrest⟩ := bindOk h
      obtain ⟨env2, hargs, hchecks⟩ := bindOk hrest
      split at hchecks <;> try contradiction
      split at hchecks <;> try contradiction
      cases hchecks
      exact type_ros_incr _ _ _ _ hfn (S.set_list_incr hargs hs)
  | Ibuiltin ef args res succ =>
      obtain ⟨_, _, hbody⟩ := bindOk h
      cases ef <;> simp only at hbody
      all_goals first
        | exact type_builtin_res_incr _ _ _ _ _ hbody hs
        | (obtain ⟨next, hargs, hres⟩ := bindOk hbody
           exact type_builtin_args_incr _ _ _ _ _ hargs (type_builtin_res_incr _ _ _ _ _ hres hs))
  | Icond cond args yes no =>
      obtain ⟨_, _, hrest⟩ := bindOk h
      obtain ⟨_, _, hargs⟩ := bindOk hrest
      exact S.set_list_incr hargs hs
  | Ijumptable arg table =>
      obtain ⟨_, _, hrest⟩ := bindOk h
      obtain ⟨next, harg, hbound⟩ := bindOk hrest
      split at hbound <;> try contradiction
      cases hbound
      exact S.set_incr harg hs
  | Ireturn result =>
      simp only [type_instr] at h
      split at h
      · cases h; exact hs
      · exact S.set_incr h hs
      · contradiction

theorem type_instr_sound :
    ∀ e i e' te,
    type_instr f e i = OK e' → S.satisf te e' → wt_instr f te i := by
  intro env instr env' assignment h hs
  cases instr with
  | Inop succ =>
      obtain ⟨_, hsucc, _⟩ := bindOk h
      exact wt_Inop (check_successor_sound f _ _ hsucc)
  | Iop op args dest succ =>
      obtain ⟨_, hsucc, hbody⟩ := bindOk h
      cases hmove : is_move op
      · have hne : op ≠ Omove := fun heq => by simp [heq, is_move] at hmove
        simp only [hmove] at hbody
        obtain ⟨next, hargs, hdest⟩ := bindOk hbody
        exact wt_Iop hne
          (S.set_list_sound hargs (S.set_incr hdest hs))
          (S.set_sound hdest hs) (check_successor_sound f _ _ hsucc)
      · have heq : op = Omove := (is_move_iff op).mp hmove
        subst op
        simp only [hmove, if_true] at hbody
        cases args with
        | nil => simp at hbody
        | cons source rest =>
            cases rest with
            | nil =>
                obtain ⟨pair, hp, hout⟩ := bindOk hbody
                cases pair with
                | mk changed next =>
                    cases hout
                    exact wt_Iopmove (S.move_sound hp hs)
                      (check_successor_sound f _ _ hsucc)
            | cons => simp at hbody
  | Iload chunk addr args dest succ =>
      obtain ⟨_, hsucc, hbody⟩ := bindOk h
      obtain ⟨next, hargs, hdest⟩ := bindOk hbody
      exact wt_Iload
        (S.set_list_sound hargs (S.set_incr hdest hs))
        (S.set_sound hdest hs) (check_successor_sound f _ _ hsucc)
  | Istore chunk addr args source succ =>
      obtain ⟨_, hsucc, hbody⟩ := bindOk h
      obtain ⟨next, hargs, hsource⟩ := bindOk hbody
      exact wt_Istore
        (S.set_list_sound hargs (S.set_incr hsource hs))
        (S.set_sound hsource hs) (check_successor_sound f _ _ hsucc)
  | Icall sig fn args dest succ =>
      obtain ⟨_, hsucc, hbody⟩ := bindOk h
      obtain ⟨env1, hfn, hrest⟩ := bindOk hbody
      obtain ⟨env2, hargs, hdest⟩ := bindOk hrest
      have hs2 := S.set_incr hdest hs
      have hs1 := S.set_list_incr hargs hs2
      exact wt_Icall (type_ros_sound _ _ _ _ hfn hs1)
        (S.set_list_sound hargs hs2)
        (S.set_sound hdest hs) (check_successor_sound f _ _ hsucc)
  | Itailcall sig fn args =>
      obtain ⟨env1, hfn, hrest⟩ := bindOk h
      obtain ⟨env2, hargs, hchecks⟩ := bindOk hrest
      split at hchecks
      · rename_i hresult
        split at hchecks
        · rename_i htail
          cases hchecks
          have hs1 := S.set_list_incr hargs hs
          exact wt_Itailcall (type_ros_sound _ _ _ _ hfn hs1)
            (S.set_list_sound hargs hs) hresult
            (tailcall_is_possible_correct _ htail)
        · contradiction
      · contradiction
  | Ibuiltin ef args res succ =>
      obtain ⟨_, hsucc, hbody⟩ := bindOk h
      cases ef with
      | EF_annot kind text tys =>
          exact wt_Ibuiltin trivial (type_builtin_res_sound _ _ _ _ _ hbody hs)
            (check_successor_sound f _ _ hsucc)
      | EF_debug kind text tys =>
          exact wt_Ibuiltin trivial (type_builtin_res_sound _ _ _ _ _ hbody hs)
            (check_successor_sound f _ _ hsucc)
      | _ =>
          simp only at hbody
          obtain ⟨next, hargs, hres⟩ := bindOk hbody
          have hsNext := type_builtin_res_incr _ _ _ _ _ hres hs
          exact wt_Ibuiltin (type_builtin_args_sound _ _ _ _ _ hargs hsNext)
            (type_builtin_res_sound _ _ _ _ _ hres hs) (check_successor_sound f _ _ hsucc)
  | Icond cond args yes no =>
      obtain ⟨_, hyes, hrest⟩ := bindOk h
      obtain ⟨_, hno, hargs⟩ := bindOk hrest
      exact wt_Icond (S.set_list_sound hargs hs)
        (check_successor_sound f _ _ hyes) (check_successor_sound f _ _ hno)
  | Ijumptable arg table =>
      obtain ⟨_, hsuccs, hrest⟩ := bindOk h
      obtain ⟨next, harg, hbound⟩ := bindOk hrest
      split at hbound
      · rename_i hlen
        cases hbound
        exact wt_Ijumptable (S.set_sound harg hs)
          (check_successors_sound f _ _ hsuccs) hlen
      · contradiction
  | Ireturn result =>
      simp only [type_instr] at h
      split at h
      · rename_i hvoid _; exact wt_Ireturn_none hvoid
      · rename_i reg hvoid _
        exact wt_Ireturn_some hvoid (S.set_sound h hs) rfl
      · contradiction

-- Lean: `type_code` is a left fold over `PTree.elements` (the port's `PTree.fold`); public for
-- `lean/support/RTLtypingPositiveProof.lean`.
def type_code_step (re : res S.typenv) (pc : node) (i : instruction) : res S.typenv :=
  match re with
  | Error _ => re
  | OK e =>
      match type_instr f e i with
      | Error msg => Error (MSG "At PC " :: POS pc :: MSG ": " :: msg)
      | OK e' => OK e'

theorem type_code_eq_foldl (e : S.typenv) :
    type_code f e =
      (PTree.elements f.fn_code).foldl (fun re x => type_code_step f re x.1 x.2) (OK e) := rfl

private theorem foldl_type_code_error (entries : List (node × instruction)) (message : errmsg) :
    entries.foldl (fun re x => type_code_step f re x.1 x.2) (Error message) = Error message := by
  induction entries generalizing message with
  | nil => rfl
  | cons entry entries ih => simp only [List.foldl_cons, type_code_step]; exact ih message

private theorem foldl_type_code_sound (te : regenv)
    (entries : List (node × instruction)) (e e' : S.typenv)
    (hfold : entries.foldl (fun re x => type_code_step f re x.1 x.2) (OK e) = OK e')
    (hs : S.satisf te e') :
    S.satisf te e ∧ ∀ x ∈ entries, wt_instr f te x.2 := by
  induction entries generalizing e e' with
  | nil =>
      simp only [List.foldl_nil] at hfold
      cases hfold
      exact ⟨hs, by simp⟩
  | cons entry entries ih =>
      simp only [List.foldl_cons] at hfold
      cases htype : type_instr f e entry.2 with
      | Error message =>
          rw [show type_code_step f (OK e) entry.1 entry.2 =
            Error (MSG "At PC " :: POS entry.1 :: MSG ": " :: message) by
              simp [type_code_step, htype]] at hfold
          rw [foldl_type_code_error] at hfold
          cases hfold
      | OK next =>
          rw [show type_code_step f (OK e) entry.1 entry.2 = OK next by
            simp [type_code_step, htype]] at hfold
          have htail := ih next e' hfold hs
          constructor
          · exact type_instr_incr f _ _ _ _ htype htail.1
          · intro wanted hmem
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact type_instr_sound f _ _ _ _ htype htail.1
            · exact htail.2 wanted hrest

theorem type_code_sound :
    ∀ pc i e e' te,
    type_code f e = OK e' →
    (f.fn_code ! pc) = some i → S.satisf te e' → wt_instr f te i := by
  intro pc i e e' te hcode hget hs
  rw [type_code_eq_foldl] at hcode
  exact (foldl_type_code_sound f te _ e e' hcode hs).2 (pc, i)
    (PTree.elements_correct f.fn_code pc i hget)

-- Lean: the satisfaction of the initial environment of `type_code` (part of Rocq's
-- `eauto with ty` in `type_function_correct`).
private theorem type_code_incr (e e' : S.typenv) (te : regenv) (hcode : type_code f e = OK e')
    (hs : S.satisf te e') : S.satisf te e := by
  rw [type_code_eq_foldl] at hcode
  exact (foldl_type_code_sound f te _ e e' hcode hs).1

theorem type_function_correct :
    ∀ env, type_function f = OK env → wt_function f env := by
  intro assignment h
  unfold type_function at h
  obtain ⟨env1, hcode, hrest⟩ := bindOk h
  obtain ⟨env2, hparams, hrest⟩ := bindOk hrest
  obtain ⟨solved, hsolve, hrest⟩ := bindOk hrest
  obtain ⟨_, hnorepet, hrest⟩ := bindOk hrest
  obtain ⟨_, hentry, hresult⟩ := bindOk hrest
  cases hresult
  have hs2 : S.satisf assignment env2 :=
    S.solve_sound hsolve
  have hs1 := S.set_list_incr hparams hs2
  refine ⟨S.set_list_sound hparams hs2, ?_,
    fun pc instr hget => type_code_sound f pc instr _ _ _ hcode hget hs1,
    check_successor_sound f _ _ hentry⟩
  unfold check_params_norepet at hnorepet
  split at hnorepet
  · assumption
  · contradiction

/-! ## Completeness proof -/

private def Dfd (m : PTree typ) (x : ident) : Bool := (PTree.get x m).isSome
private def Ext (m m' : PTree typ) : Prop := ∀ x t, PTree.get x m = some t → PTree.get x m' = some t
private def Good (te : regenv) (m : PTree typ) : Prop :=
  ∀ x t, PTree.get x m = some t → te x = t

private theorem ext_refl (m : PTree typ) : Ext m m := fun _ _ h => h
private theorem ext_trans {a b c : PTree typ} (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  fun x t h => h2 x t (h1 x t h)
private theorem dfd_mono {m m' : PTree typ} (h : Ext m m') {x : ident}
    (hx : Dfd m x = true) : Dfd m' x = true := by
  unfold Dfd at *
  cases hg : PTree.get x m with
  | none => rw [hg] at hx; cases hx
  | some t => rw [h x t hg]; rfl

private theorem get_set (k : ident) (hk : k ≠ 0) (v : typ) (m : PTree typ) (x : ident) :
    PTree.get x (PTree.set k v m) = if x = k then some v else PTree.get x m := by
  by_cases h : x = k
  · subst h; rw [if_pos rfl]; exact CompCert.Maps.PTree.gss x (Nat.pos_of_ne_zero hk) v m
  · rw [if_neg h]; exact CompCert.Maps.PTree.gso x k v m h

private theorem propagateOne_spec {te : regenv} {e' : S.typenv} {p : ident × ident}
    (hg : Good te e'.types) (hp : te p.1 = te p.2) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) :
    ∃ e'', Cminortyping.S.propagateOne e' p = .OK e'' ∧ Good te e''.types ∧ Ext e'.types e''.types ∧
      Dfd e''.types p.1 = Dfd e''.types p.2 ∧ (Dfd e'.types p.1 = Dfd e'.types p.2 → e'' = e') := by
  obtain ⟨a, b⟩ := p
  simp only at hp h1 h2 ⊢
  unfold Cminortyping.S.propagateOne
  simp only
  cases ha : PTree.get a e'.types with
  | none =>
    cases hb : PTree.get b e'.types with
    | none => exact ⟨e', rfl, hg, ext_refl _, by simp [Dfd, ha, hb], fun _ => rfl⟩
    | some tb =>
      have hab : a ≠ b := by intro h; subst h; rw [ha] at hb; cases hb
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · intro x t hx
        simp only [get_set a h1] at hx
        split at hx
        · rename_i hxa; subst hxa; cases hx; rw [hp]; exact hg b _ hb
        · exact hg x t hx
      · intro x t hx
        simp only [get_set a h1]
        split
        · rename_i hxa; subst hxa; rw [ha] at hx; cases hx
        · exact hx
      · simp only [Dfd, get_set a h1, if_neg (Ne.symm hab), hb]; rfl
      · simp [Dfd, ha, hb]
  | some ta =>
    cases hb : PTree.get b e'.types with
    | none =>
      have hab : a ≠ b := by intro h; subst h; rw [ha] at hb; cases hb
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · intro x t hx
        simp only [get_set b h2] at hx
        split at hx
        · rename_i hxb; subst hxb; cases hx; rw [← hp]; exact hg a _ ha
        · exact hg x t hx
      · intro x t hx
        simp only [get_set b h2]
        split
        · rename_i hxb; subst hxb; rw [hb] at hx; cases hx
        · exact hx
      · simp only [Dfd, get_set b h2, if_neg hab, ha]; rfl
      · simp [Dfd, ha, hb]
    | some tb =>
      have hab : ta = tb := by rw [← hg a ta ha, ← hg b tb hb]; exact hp
      subst hab
      exact ⟨e', by simp, hg, ext_refl _, by simp [Dfd, ha, hb], fun _ => rfl⟩

private def EqOk (te : regenv) (l : List (ident × ident)) : Prop :=
  ∀ p ∈ l, te p.1 = te p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0

private def Closed (m : PTree typ) (l : List (ident × ident)) : Prop :=
  ∀ p ∈ l, Dfd m p.1 = Dfd m p.2

private theorem fold_spec {te : regenv} :
    ∀ (l : List (ident × ident)) (e' : S.typenv), EqOk te l → Good te e'.types →
    ∃ e'', l.foldlM Cminortyping.S.propagateOne e' = .OK e'' ∧ Good te e''.types ∧
      Ext e'.types e''.types ∧
      (∀ p ∈ l, ∃ s : PTree typ, Ext e'.types s ∧ Ext s e''.types ∧ Dfd s p.1 = Dfd s p.2) ∧
      (Closed e'.types l → e'' = e')
  | [], e', _, hg => by
    refine ⟨e', rfl, hg, ext_refl _, ?_, fun _ => rfl⟩
    intro q hq; cases hq
  | p :: l, e', hok, hg => by
    obtain ⟨hp, h1, h2⟩ := hok p List.mem_cons_self
    obtain ⟨e1, he1, hg1, hx1, hd1, hc1⟩ := propagateOne_spec hg hp h1 h2
    obtain ⟨e2, he2, hg2, hx2, hd2, hc2⟩ :=
      fold_spec l e1 (fun q hq => hok q (List.mem_cons_of_mem _ hq)) hg1
    refine ⟨e2, ?_, hg2, ext_trans hx1 hx2, ?_, ?_⟩
    · rw [List.foldlM_cons, he1]; exact he2
    · intro q hq
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq; exact ⟨e1.types, hx1, hx2, hd1⟩
      · obtain ⟨s, hs1, hs2, hs3⟩ := hd2 q hq
        exact ⟨s, ext_trans hx1 hs1, hs2, hs3⟩
    · intro hc
      have hee : e1 = e' := hc1 (hc p List.mem_cons_self)
      subst hee
      exact hc2 (fun q hq => hc q (List.mem_cons_of_mem _ hq))

private def cnt (m : PTree typ) : List (ident × ident) → Nat
  | [] => 0
  | p :: l => (Dfd m p.1).toNat + (Dfd m p.2).toNat + cnt m l

private theorem tn_le1 (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide
private theorem tn_mono {a b : Bool} (h : a = true → b = true) : a.toNat ≤ b.toNat := by
  cases a <;> cases b <;> simp_all
private theorem tn_back {a b : Bool} (h : a = true → b = true) (h' : b.toNat ≤ a.toNat) :
    b = true → a = true := by
  cases a <;> cases b <;> simp_all

private theorem cnt_le (m : PTree typ) : ∀ l, cnt m l ≤ 2 * l.length
  | [] => Nat.le_refl _
  | p :: l => by
    have := cnt_le m l
    have := tn_le1 (Dfd m p.1)
    have := tn_le1 (Dfd m p.2)
    simp only [cnt, List.length_cons]; omega

private theorem cnt_mono {m m' : PTree typ} (h : Ext m m') : ∀ l, cnt m l ≤ cnt m' l
  | [] => Nat.le_refl _
  | p :: l => by
    have := cnt_mono h l
    have := tn_mono (dfd_mono h (x := p.1))
    have := tn_mono (dfd_mono h (x := p.2))
    simp only [cnt]; omega

private theorem cnt_eq {m m' : PTree typ} (h : Ext m m') : ∀ l, cnt m' l ≤ cnt m l →
    ∀ p ∈ l, (Dfd m' p.1 = true → Dfd m p.1 = true) ∧ (Dfd m' p.2 = true → Dfd m p.2 = true)
  | [], _, _, hp => by cases hp
  | p :: l, hc, q, hq => by
    have h0 := cnt_mono h l
    have ha := tn_mono (dfd_mono h (x := p.1))
    have hb := tn_mono (dfd_mono h (x := p.2))
    simp only [cnt] at hc
    rcases List.mem_cons.mp hq with hq | hq
    · subst hq
      exact ⟨tn_back (dfd_mono h) (by omega), tn_back (dfd_mono h) (by omega)⟩
    · exact cnt_eq h l (by omega) q hq

private theorem propagate_closed {te : regenv} {orig : List (ident × ident)}
    (hok : EqOk te orig) : ∀ (n : Nat) (e' : S.typenv), Good te e'.types → Closed e'.types orig →
    Cminortyping.S.propagate orig n e' = .OK e'
  | 0, _, _, _ => rfl
  | n + 1, e', hg, hc => by
    obtain ⟨e1, he1, -, -, -, hc1⟩ := fold_spec orig e' hok hg
    have hee : e1 = e' := hc1 hc
    subst hee
    show Errors.bind (Cminortyping.S.propagatePass orig e1) (fun e2 => Cminortyping.S.propagate orig n e2) = _
    rw [show Cminortyping.S.propagatePass orig e1 = .OK e1 from he1]
    exact propagate_closed hok n e1 hg hc

private theorem dfd_sandwich {a s b : PTree typ} {x : ident} (h1 : Ext a s) (h2 : Ext s b)
    (hback : Dfd b x = true → Dfd a x = true) : Dfd s x = Dfd b x := by
  cases hs : Dfd s x <;> cases hb : Dfd b x
  · rfl
  · have := dfd_mono h1 (hback hb); rw [hs] at this; cases this
  · have := dfd_mono h2 hs; rw [hb] at this; cases this
  · rfl

private theorem propagate_spec {te : regenv} {orig : List (ident × ident)}
    (hok : EqOk te orig) : ∀ (n : Nat) (e' : S.typenv), Good te e'.types →
    ∃ ef, Cminortyping.S.propagate orig n e' = .OK ef ∧ Good te ef.types ∧ Ext e'.types ef.types ∧
      (2 * orig.length < n + cnt e'.types orig → Closed ef.types orig)
  | 0, e', hg => by
    refine ⟨e', rfl, hg, ext_refl _, fun hlt => ?_⟩
    have := cnt_le e'.types orig
    omega
  | n + 1, e', hg => by
    obtain ⟨e1, he1, hg1, hx1, hd1, -⟩ := fold_spec orig e' hok hg
    obtain ⟨ef, hf, hgf, hxf, hcf⟩ := propagate_spec hok n e1 hg1
    have hstep : Cminortyping.S.propagate orig (n + 1) e' = Cminortyping.S.propagate orig n e1 := by
      show Errors.bind (Cminortyping.S.propagatePass orig e') (fun e2 => Cminortyping.S.propagate orig n e2) = _
      rw [show Cminortyping.S.propagatePass orig e' = .OK e1 from he1]
      rfl
    refine ⟨ef, by rw [hstep]; exact hf, hgf, ext_trans hx1 hxf, fun hlt => ?_⟩
    by_cases hgt : cnt e'.types orig < cnt e1.types orig
    · exact hcf (by omega)
    · have hback := cnt_eq hx1 orig (by omega)
      have hc1 : Closed e1.types orig := by
        intro p hp
        obtain ⟨s, hs1, hs2, hs3⟩ := hd1 p hp
        rw [← dfd_sandwich hs1 hs2 (hback p hp).1, ← dfd_sandwich hs1 hs2 (hback p hp).2]
        exact hs3
      have := propagate_closed hok n e1 hg1 hc1
      rw [hf] at this
      cases this
      exact hc1

private theorem solve_complete_aux {te : regenv} {e : S.typenv}
    (htypes : ∀ x t, PTree.get x e.types = some t → te x = t)
    (hdef : ∀ x t, (x, t) ∈ e.typings → (PTree.get x e.types).isSome)
    (h0 : ∀ x y, (x, y) ∈ e.equations → x ≠ 0 ∧ y ≠ 0)
    (hs : S.satisf te e) :
    ∃ te', S.solve e = .OK te' := by
  have hok : EqOk te e.equations := fun p hp => ⟨hs.2 p.1 p.2 hp, h0 p.1 p.2 hp⟩
  obtain ⟨ef, hf, hgf, hxf, hcf⟩ := propagate_spec hok (2 * e.equations.length + 1) e htypes
  have hcl := hcf (by omega)
  have hcheck : Cminortyping.S.checkAssignment (Cminortyping.S.makeAssignment ef) e = true := by
    simp only [Cminortyping.S.checkAssignment, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    constructor
    · intro p hp
      obtain ⟨x, t⟩ := p
      obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.mp (hdef x t hp)
      have hef := hxf x t0 ht0
      simp only [Cminortyping.S.makeAssignment, hef, Option.getD_some]
      rw [← hgf x t0 hef]
      exact hs.1 x t hp
    · intro p hp
      have hc := hcl p hp
      simp only [Cminortyping.S.makeAssignment]
      cases ha : PTree.get p.1 ef.types with
      | none =>
        cases hb : PTree.get p.2 ef.types with
        | none => rfl
        | some tb => simp [Dfd, ha, hb] at hc
      | some ta =>
        cases hb : PTree.get p.2 ef.types with
        | none => simp [Dfd, ha, hb] at hc
        | some tb =>
          simp only [Option.getD_some]
          rw [← hgf _ _ ha, ← hgf _ _ hb]
          exact hs.2 p.1 p.2 hp
  refine ⟨Cminortyping.S.makeAssignment ef, ?_⟩
  unfold S.solve
  change Errors.bind (Cminortyping.S.propagate e.equations (2 * e.equations.length + 1) e)
    (fun e' => if Cminortyping.S.checkAssignment (Cminortyping.S.makeAssignment e') e = true then
      .OK (Cminortyping.S.makeAssignment e') else .Error [.MSG "inconsistent type constraints"]) = _
  rw [hf]
  show (if Cminortyping.S.checkAssignment (Cminortyping.S.makeAssignment ef) e = true then _ else _) = _
  rw [if_pos hcheck]

-- Lean: Rocq's `Unityping` completeness lemmas (`S.satisf_initial`, `S.set_complete`,
-- `S.set_list_complete`, `S.move_complete`, `S.solve_complete`) for the port's solver
-- `S` (see the namespace `S` above). The key `0` is not a `positive` (P3), and
-- `solve` is complete on the solver states reachable from `initial` (`InferWf`), which Rocq's
-- `typenv` record carries by construction.

private theorem bind_OK' {A B : Type} (x : A) (g : A → res B) : (OK x >>= g) = g x := rfl

private theorem satisf_initial (te : regenv) : S.satisf te S.initial :=
  ⟨fun _ _ h => by simp [S.initial] at h,
   fun _ _ h => by simp [S.initial] at h⟩

private theorem set_complete {te : regenv} {e : S.typenv} {x : reg} {ty : typ} (hx : 0 < x)
    (hs : S.satisf te e) (ht : te x = ty) :
    ∃ e', S.set e x ty = OK e' ∧ S.satisf te e' := by
  refine ⟨⟨PTree.set x ty e.types, (x, ty) :: e.typings, e.equations⟩,
    by simp [S.set, Nat.pos_iff_ne_zero.mp hx], ?_, hs.2⟩
  intro id t hm
  rcases List.mem_cons.mp hm with h | h
  · cases h; exact ht
  · exact hs.1 id t h

private theorem set_list_complete {te : regenv} :
    ∀ (rl : List reg) (tl : List typ) (e : S.typenv), (∀ r ∈ rl, 0 < r) →
    S.satisf te e → rl.map te = tl →
    ∃ e', S.set_list e rl tl = OK e' ∧ S.satisf te e'
  | [], tl, e, _, hs, ht => by subst ht; exact ⟨e, rfl, hs⟩
  | r :: rl, tl, e, hpos, hs, ht => by
      subst ht
      obtain ⟨e1, A, B⟩ := set_complete (hpos r (by simp)) hs (ty := te r) rfl
      obtain ⟨e2, C, D⟩ := set_list_complete rl _ e1 (fun r' h => hpos r' (by simp [h])) B rfl
      refine ⟨e2, ?_, D⟩
      simp only [List.map_cons, S.set_list]
      rw [A, bind_OK']; exact C

private theorem move_complete {te : regenv} {e : S.typenv} {x y : reg} (hx : 0 < x) (hy : 0 < y)
    (hs : S.satisf te e) (ht : te x = te y) :
    ∃ changed e', S.move e x y = OK (changed, e') ∧
      S.satisf te e' := by
  unfold S.move
  have h0 : ¬ (x = 0 ∨ y = 0) := fun h =>
    h.elim (Nat.pos_iff_ne_zero.mp hx) (Nat.pos_iff_ne_zero.mp hy)
  rw [if_neg h0]
  by_cases hxy : x = y
  · rw [if_pos hxy]; exact ⟨false, e, rfl, hs⟩
  · rw [if_neg hxy]
    refine ⟨false, _, rfl, hs.1, ?_⟩
    intro a b hm
    rcases List.mem_cons.mp hm with h | h
    · cases h; exact ht
    · exact hs.2 a b h

-- Lean: the solver states reachable from `S.initial`.
private def InferWf (e : S.typenv) : Prop :=
  (∀ x t, PTree.get x e.types = some t → (x, t) ∈ e.typings) ∧
  (∀ x t, (x, t) ∈ e.typings → (PTree.get x e.types).isSome) ∧
  (∀ x y, (x, y) ∈ e.equations → x ≠ 0 ∧ y ≠ 0)

private theorem wf_initial : InferWf S.initial :=
  ⟨fun _ _ h => by simp [S.initial, PTree.gempty] at h,
   fun _ _ h => by simp [S.initial] at h,
   fun _ _ h => by simp [S.initial] at h⟩

private theorem set_wf {e e' : S.typenv} {x : reg} {ty : typ}
    (h : S.set e x ty = OK e') (hwf : InferWf e) : InferWf e' := by
  unfold S.set at h
  split at h
  · contradiction
  · rename_i hx
    cases h
    have hpos : 0 < x := Nat.pos_of_ne_zero hx
    refine ⟨?_, ?_, hwf.2.2⟩
    · intro y t hy
      by_cases e1 : y = x
      · subst e1; rw [PTree.gss _ hpos] at hy; cases hy; simp
      · rw [PTree.gso _ _ _ _ e1] at hy; exact List.mem_cons_of_mem _ (hwf.1 y t hy)
    · intro y t hy
      by_cases e1 : y = x
      · subst e1; rw [PTree.gss _ hpos]; rfl
      · rw [PTree.gso _ _ _ _ e1]
        rcases List.mem_cons.mp hy with h | h
        · cases h; exact absurd rfl e1
        · exact hwf.2.1 y t h

private theorem set_list_wf :
    ∀ (rl : List reg) (tl : List typ) (e e' : S.typenv),
    S.set_list e rl tl = OK e' → InferWf e → InferWf e'
  | [], [], e, e', h, hwf => by cases h; exact hwf
  | [], _ :: _, _, _, h, _ => by simp [S.set_list] at h
  | _ :: _, [], _, _, h, _ => by simp [S.set_list] at h
  | r :: rl, t :: tl, e, e', h, hwf => by
      simp only [S.set_list] at h
      obtain ⟨e1, A, B⟩ := bindOk h
      exact set_list_wf rl tl e1 e' B (set_wf A hwf)

private theorem move_wf {e e' : S.typenv} {x y : reg} {changed : Bool}
    (h : S.move e x y = OK (changed, e')) (hwf : InferWf e) : InferWf e' := by
  unfold S.move at h
  split at h
  · contradiction
  · rename_i h0
    split at h
    · cases h; exact hwf
    · cases h
      refine ⟨hwf.1, hwf.2.1, ?_⟩
      intro a b hm
      rcases List.mem_cons.mp hm with h | h
      · cases h; exact ⟨fun h => h0 (Or.inl h), fun h => h0 (Or.inr h)⟩
      · exact hwf.2.2 a b h

private theorem solve_complete {te : regenv} {e : S.typenv} (hwf : InferWf e)
    (hs : S.satisf te e) : ∃ te', S.solve e = OK te' :=
  solve_complete_aux (fun x t h => hs.1 x t (hwf.1 x t h)) hwf.2.1 hwf.2.2 hs

private theorem type_expect_wf {e e' : S.typenv} {t1 t2 : typ}
    (h : type_expect e t1 t2 = OK e') (hwf : InferWf e) : InferWf e' := by
  unfold type_expect at h
  split at h
  · cases h; exact hwf
  · contradiction

private theorem type_ros_wf {e e' : S.typenv} {ros : reg ⊕ ident}
    (h : type_ros e ros = OK e') (hwf : InferWf e) : InferWf e' := by
  cases ros with
  | inl r => exact set_wf h hwf
  | inr _ => cases h; exact hwf

private theorem type_builtin_arg_wf {e e' : S.typenv} {a : builtin_arg reg} {ty : typ}
    (h : type_builtin_arg e a ty = OK e') (hwf : InferWf e) : InferWf e' := by
  cases a <;> simp only [type_builtin_arg] at h
  all_goals first
    | exact set_wf h hwf
    | exact type_expect_wf h hwf

private theorem type_builtin_args_wf :
    ∀ (al : List (builtin_arg reg)) (tyl : List typ) (e e' : S.typenv),
    type_builtin_args e al tyl = OK e' → InferWf e → InferWf e'
  | [], [], e, e', h, hwf => by cases h; exact hwf
  | [], _ :: _, _, _, h, _ => by simp [type_builtin_args] at h
  | _ :: _, [], _, _, h, _ => by simp [type_builtin_args] at h
  | a :: al, t :: tl, e, e', h, hwf => by
      simp only [type_builtin_args] at h
      obtain ⟨e1, A, B⟩ := bindOk h
      exact type_builtin_args_wf al tl e1 e' B (type_builtin_arg_wf A hwf)

private theorem type_builtin_res_wf {e e' : S.typenv} {a : builtin_res reg} {ty : typ}
    (h : type_builtin_res e a ty = OK e') (hwf : InferWf e) : InferWf e' := by
  cases a <;> simp only [type_builtin_res] at h
  all_goals first
    | exact set_wf h hwf
    | exact type_expect_wf h hwf

private theorem type_instr_wf {e e' : S.typenv} {instr : instruction}
    (h : type_instr f e instr = OK e') (hwf : InferWf e) : InferWf e' := by
  cases instr with
  | Inop succ =>
      obtain ⟨_, _, henv⟩ := bindOk h
      cases henv
      exact hwf
  | Iop op args dest succ =>
      obtain ⟨_, _, hbody⟩ := bindOk h
      cases hmove : is_move op
      · simp only [hmove] at hbody
        obtain ⟨next, hargs, hdest⟩ := bindOk hbody
        exact set_wf hdest (set_list_wf _ _ _ _ hargs hwf)
      · simp only [hmove, if_true] at hbody
        cases args with
        | nil => simp at hbody
        | cons source rest =>
            cases rest with
            | nil =>
                obtain ⟨pair, hp, hout⟩ := bindOk hbody
                cases pair with
                | mk changed next =>
                    cases hout
                    exact move_wf hp hwf
            | cons => simp at hbody
  | Iload chunk addr args dest succ =>
      obtain ⟨_, _, hbody⟩ := bindOk h
      obtain ⟨next, hargs, hdest⟩ := bindOk hbody
      exact set_wf hdest (set_list_wf _ _ _ _ hargs hwf)
  | Istore chunk addr args source succ =>
      obtain ⟨_, _, hbody⟩ := bindOk h
      obtain ⟨next, hargs, hsource⟩ := bindOk hbody
      exact set_wf hsource (set_list_wf _ _ _ _ hargs hwf)
  | Icall sig fn args dest succ =>
      obtain ⟨_, _, hbody⟩ := bindOk h
      obtain ⟨env1, hfn, hrest⟩ := bindOk hbody
      obtain ⟨env2, hargs, hdest⟩ := bindOk hrest
      exact set_wf hdest (set_list_wf _ _ _ _ hargs (type_ros_wf hfn hwf))
  | Itailcall sig fn args =>
      obtain ⟨env1, hfn, hrest⟩ := bindOk h
      obtain ⟨env2, hargs, hchecks⟩ := bindOk hrest
      split at hchecks <;> try contradiction
      split at hchecks <;> try contradiction
      cases hchecks
      exact set_list_wf _ _ _ _ hargs (type_ros_wf hfn hwf)
  | Ibuiltin ef args res succ =>
      obtain ⟨_, _, hbody⟩ := bindOk h
      cases ef <;> simp only at hbody
      all_goals first
        | exact type_builtin_res_wf hbody hwf
        | (obtain ⟨next, hargs, hres⟩ := bindOk hbody
           exact type_builtin_res_wf hres (type_builtin_args_wf _ _ _ _ hargs hwf))
  | Icond cond args yes no =>
      obtain ⟨_, _, hrest⟩ := bindOk h
      obtain ⟨_, _, hargs⟩ := bindOk hrest
      exact set_list_wf _ _ _ _ hargs hwf
  | Ijumptable arg table =>
      obtain ⟨_, _, hrest⟩ := bindOk h
      obtain ⟨next, harg, hbound⟩ := bindOk hrest
      split at hbound <;> try contradiction
      cases hbound
      exact set_wf harg hwf
  | Ireturn result =>
      simp only [type_instr] at h
      split at h
      · cases h; exact hwf
      · exact set_wf h hwf
      · contradiction

private theorem foldl_type_code_wf :
    ∀ (entries : List (node × instruction)) (e e' : S.typenv),
    entries.foldl (fun re x => type_code_step f re x.1 x.2) (OK e) = OK e' →
    InferWf e → InferWf e'
  | [], e, e', h, hwf => by cases h; exact hwf
  | entry :: entries, e, e', h, hwf => by
      simp only [List.foldl_cons] at h
      cases htype : type_instr f e entry.2 with
      | Error message =>
          rw [show type_code_step f (OK e) entry.1 entry.2 =
            Error (MSG "At PC " :: POS entry.1 :: MSG ": " :: message) by
              simp [type_code_step, htype]] at h
          rw [foldl_type_code_error] at h
          cases h
      | OK next =>
          rw [show type_code_step f (OK e) entry.1 entry.2 = OK next by
            simp [type_code_step, htype]] at h
          exact foldl_type_code_wf entries next e' h (type_instr_wf f htype hwf)

private theorem type_code_wf {e e' : S.typenv} (h : type_code f e = OK e') (hwf : InferWf e) :
    InferWf e' := by
  rw [type_code_eq_foldl] at h
  exact foldl_type_code_wf f _ e e' h hwf

theorem type_ros_complete :
    ∀ te ros e,
    (∀ r, ros = .inl r → 0 < r) →
    S.satisf te e →
    (match ros with | .inl r => te r = Tptr | .inr _s => True) →
    ∃ e', type_ros e ros = OK e' ∧ S.satisf te e' := by
  intro te ros e hpos H H0
  cases ros with
  | inl r => exact set_complete (hpos r rfl) H H0
  | inr s => exact ⟨e, rfl, H⟩

theorem check_successor_complete :
    ∀ s, valid_successor f s → check_successor f s = OK () := by
  intro s H
  obtain ⟨i, EQ⟩ := H
  simp [check_successor, EQ]

theorem type_expect_complete :
    ∀ e ty, type_expect e ty ty = OK e := by
  intro e ty
  simp [type_expect]

theorem type_builtin_arg_complete :
    ∀ te a e,
    (∀ r, a = .BA r → 0 < r) →
    S.satisf te e →
    ∃ e', type_builtin_arg e a (type_of_builtin_arg te a) = OK e' ∧
      S.satisf te e' := by
  intro te a e hpos H
  cases a
  case BA r =>
    exact set_complete (hpos r rfl) H rfl
  all_goals exact ⟨e, type_expect_complete _ _, H⟩

theorem type_builtin_args_complete :
    ∀ te al e,
    (∀ r, .BA r ∈ al → 0 < r) →
    S.satisf te e →
    ∃ e', type_builtin_args e al (List.map (type_of_builtin_arg te) al) = OK e' ∧
      S.satisf te e' := by
  intro te al
  induction al with
  | nil => intro e _ H; exact ⟨e, rfl, H⟩
  | cons a al IHal =>
      intro e hpos H
      obtain ⟨e1, A, B⟩ := type_builtin_arg_complete te a e
        (fun r h => hpos r (by simp [h])) H
      obtain ⟨e2, C, D⟩ := IHal e1 (fun r h => hpos r (by simp [h])) B
      refine ⟨e2, ?_, D⟩
      simp only [List.map_cons, type_builtin_args]
      rw [A, bind_OK']; exact C

theorem type_builtin_res_complete :
    ∀ te a e,
    (∀ r, a = .BR r → 0 < r) →
    S.satisf te e →
    ∃ e', type_builtin_res e a (type_of_builtin_res te a) = OK e' ∧
      S.satisf te e' := by
  intro te a e hpos H
  cases a with
  | BR r => exact set_complete (hpos r rfl) H rfl
  | BR_none => exact ⟨e, type_expect_complete _ _, H⟩
  | BR_splitlong => exact ⟨e, type_expect_complete _ _, H⟩

-- Lean: the converse of `tailcall_is_possible_correct` (Rocq: inline in `type_instr_complete`).
private theorem tailcall_is_possible_complete {sig : signature} (h : tailcall_possible sig) :
    tailcall_is_possible sig = true := by
  simp only [tailcall_is_possible, List.all_eq_true]
  intro l hl
  have := h l hl
  cases l <;> simp_all

private theorem check_successors_complete :
    ∀ tbl, (∀ s, s ∈ tbl → valid_successor f s) → check_successors f tbl = OK ()
  | [], _ => rfl
  | s :: tbl, h => by
      simp only [check_successors]
      rw [check_successor_complete f s (h s (by simp)), bind_OK']
      exact check_successors_complete tbl (fun s' hs => h s' (by simp [hs]))

-- Lean: a register argument `BA r` is among the registers used by the builtin.
private theorem mem_params_of_BA {r : reg} :
    ∀ {al : List (builtin_arg reg)}, .BA r ∈ al → r ∈ params_of_builtin_args al
  | [], hr => by cases hr
  | a :: al, hr => by
      simp only [params_of_builtin_args, List.foldr_cons, List.mem_append]
      rcases List.mem_cons.mp hr with h | h
      · subst h; left; simp [params_of_builtin_arg]
      · right; exact mem_params_of_BA h

theorem type_instr_complete :
    ∀ te e i,
    (∀ r ∈ instr_uses i, 0 < r) → (∀ r, instr_defs i = some r → 0 < r) →
    S.satisf te e →
    wt_instr f te i →
    ∃ e', type_instr f e i = OK e' ∧ S.satisf te e' := by
  intro te e i Hu Hd H H0
  cases H0 with
  | wt_Inop h =>
      refine ⟨e, ?_, H⟩
      simp only [type_instr]; rw [check_successor_complete f _ h, bind_OK']
  | @wt_Iopmove r1 r s h1 h2 =>
      obtain ⟨changed, e', A, B⟩ := move_complete (Hd r rfl) (Hu r1 (by simp [instr_uses])) H h1
      refine ⟨e', ?_, B⟩
      simp only [type_instr]; rw [check_successor_complete f _ h2, bind_OK']
      simp only [is_move, if_true]; rw [A, bind_OK']
  | @wt_Iop op args res s h1 h2 h3 h4 =>
      obtain ⟨e1, A, B⟩ := set_list_complete args _ e (fun r h => Hu r h) H h2
      obtain ⟨e2, C, D⟩ := set_complete (Hd res rfl) B h3
      refine ⟨e2, ?_, D⟩
      have hm : is_move op = false := by
        cases hmv : is_move op
        · rfl
        · exact absurd ((is_move_iff op).mp hmv) h1
      simp only [type_instr]; rw [check_successor_complete f _ h4, bind_OK']
      simp only [hm]; rw [A, bind_OK']; exact C
  | @wt_Iload chunk addr args dst s h1 h2 h3 =>
      obtain ⟨e1, A, B⟩ := set_list_complete args _ e (fun r h => Hu r h) H h1
      obtain ⟨e2, C, D⟩ := set_complete (Hd dst rfl) B h2
      refine ⟨e2, ?_, D⟩
      simp only [type_instr]; rw [check_successor_complete f _ h3, bind_OK', A, bind_OK']; exact C
  | @wt_Istore chunk addr args src s h1 h2 h3 =>
      obtain ⟨e1, A, B⟩ := set_list_complete args _ e
        (fun r h => Hu r (by simp [instr_uses, h])) H h1
      obtain ⟨e2, C, D⟩ := set_complete (Hu src (by simp [instr_uses])) B h2
      refine ⟨e2, ?_, D⟩
      simp only [type_instr]; rw [check_successor_complete f _ h3, bind_OK', A, bind_OK']; exact C
  | @wt_Icall sig ros args res s h1 h2 h3 h4 =>
      have hros : ∀ r, ros = .inl r → 0 < r := by
        intro r hr; subst hr; exact Hu r (by simp [instr_uses])
      have hargs : ∀ r ∈ args, 0 < r := by
        intro r hr; cases ros <;> exact Hu r (by simp [instr_uses, hr])
      obtain ⟨e1, A, B⟩ := type_ros_complete te ros e hros H h1
      obtain ⟨e2, C, D⟩ := set_list_complete args _ e1 hargs B h2
      obtain ⟨e3, E, F⟩ := set_complete (Hd res rfl) D h3
      refine ⟨e3, ?_, F⟩
      simp only [type_instr]
      rw [check_successor_complete f _ h4, bind_OK', A, bind_OK', C, bind_OK']; exact E
  | @wt_Itailcall sig ros args h1 h2 h3 h4 =>
      have hros : ∀ r, ros = .inl r → 0 < r := by
        intro r hr; subst hr; exact Hu r (by simp [instr_uses])
      have hargs : ∀ r ∈ args, 0 < r := by
        intro r hr; cases ros <;> exact Hu r (by simp [instr_uses, hr])
      obtain ⟨e1, A, B⟩ := type_ros_complete te ros e hros H h1
      obtain ⟨e2, C, D⟩ := set_list_complete args _ e1 hargs B h2
      refine ⟨e2, ?_, D⟩
      simp only [type_instr]
      rw [A, bind_OK', C, bind_OK', if_pos h3, if_pos (tailcall_is_possible_complete h4)]
  | @wt_Ibuiltin ef args res s h1 h2 h3 =>
      have Hres : ∀ r, res = .BR r → 0 < r := by
        intro r hr; subst hr; exact Hd _ rfl
      have Hargs : ∀ r, .BA r ∈ args → 0 < r := by
        intro r hr; exact Hu r (mem_params_of_BA hr)
      cases ef <;> (try simp only at h1) <;>
      first
        | (obtain ⟨e2, C, D⟩ := type_builtin_res_complete te res e Hres H
           rw [h2] at C
           refine ⟨e2, ?_, D⟩
           simp only [type_instr]; rw [check_successor_complete f _ h3, bind_OK', bind_OK']
           exact C)
        | (obtain ⟨e1, A, B⟩ := type_builtin_args_complete te args e Hargs H
           obtain ⟨e2, C, D⟩ := type_builtin_res_complete te res e1 Hres B
           rw [h1] at A; rw [h2] at C
           refine ⟨e2, ?_, D⟩
           simp only [type_instr]; rw [check_successor_complete f _ h3, bind_OK', A, bind_OK']
           exact C)
  | @wt_Icond cond args s1 s2 h1 h2 h3 =>
      obtain ⟨e1, A, B⟩ := set_list_complete args _ e (fun r h => Hu r h) H h1
      refine ⟨e1, ?_, B⟩
      simp only [type_instr]
      rw [check_successor_complete f _ h2, bind_OK', check_successor_complete f _ h3, bind_OK']
      exact A
  | @wt_Ijumptable arg tbl h1 h2 h3 =>
      obtain ⟨e1, A, B⟩ := set_complete (Hu arg (by simp [instr_uses])) H h1
      refine ⟨e1, ?_, B⟩
      simp only [type_instr]
      rw [check_successors_complete f tbl h2, bind_OK', A, bind_OK', if_pos h3]
  | wt_Ireturn_none h =>
      refine ⟨e, ?_, H⟩
      simp only [type_instr]
      cases hd : xtype_eq f.fn_sig.sig_res Xvoid with
      | isTrue _ => rfl
      | isFalse hn => exact absurd h hn
  | @wt_Ireturn_some arg ty h1 h2 h3 =>
      obtain ⟨e1, A, B⟩ := set_complete (Hu arg (by simp [instr_uses])) H h2
      refine ⟨e1, ?_, B⟩
      simp only [type_instr]
      cases hd : xtype_eq f.fn_sig.sig_res Xvoid with
      | isTrue hv => exact absurd hv h1
      | isFalse _ => exact A

private theorem foldl_type_code_complete (te : regenv) :
    ∀ (entries : List (node × instruction)) (e : S.typenv),
    (∀ x ∈ entries, (∀ r ∈ instr_uses x.2, 0 < r) ∧ ∀ r, instr_defs x.2 = some r → 0 < r) →
    (∀ x ∈ entries, wt_instr f te x.2) →
    S.satisf te e →
    ∃ e', entries.foldl (fun re x => type_code_step f re x.1 x.2) (OK e) = OK e' ∧
      S.satisf te e'
  | [], e, _, _, hs => ⟨e, rfl, hs⟩
  | entry :: entries, e, hpos, hwt, hs => by
      obtain ⟨e1, A, B⟩ := type_instr_complete f te e entry.2
        (hpos entry (by simp)).1 (hpos entry (by simp)).2 hs (hwt entry (by simp))
      obtain ⟨e2, C, D⟩ := foldl_type_code_complete te entries e1
        (fun x hx => hpos x (by simp [hx])) (fun x hx => hwt x (by simp [hx])) B
      refine ⟨e2, ?_, D⟩
      simp only [List.foldl_cons]
      rw [show type_code_step f (OK e) entry.1 entry.2 = OK e1 by simp [type_code_step, A]]
      exact C

theorem type_code_complete :
    ∀ te e,
    (∀ pc instr, (f.fn_code ! pc) = some instr →
      (∀ r ∈ instr_uses instr, 0 < r) ∧ ∀ r, instr_defs instr = some r → 0 < r) →
    (∀ pc instr, (f.fn_code ! pc) = some instr → wt_instr f te instr) →
    S.satisf te e →
    ∃ e', type_code f e = OK e' ∧ S.satisf te e' := by
  intro te e0 POS WTC SAT0
  rw [type_code_eq_foldl]
  apply foldl_type_code_complete f te _ e0 _ _ SAT0
  · intro x hx
    exact POS x.1 x.2 (PTree.elements_complete f.fn_code x.1 x.2 hx)
  · intro x hx
    exact WTC x.1 x.2 (PTree.elements_complete f.fn_code x.1 x.2 hx)

theorem type_function_complete :
    ∀ te,
    (∀ r ∈ f.fn_params, 0 < r) →
    (∀ pc instr, (f.fn_code ! pc) = some instr →
      (∀ r ∈ instr_uses instr, 0 < r) ∧ ∀ r, instr_defs instr = some r → 0 < r) →
    wt_function f te → ∃ te, type_function f = OK te := by
  intro te PARAMS POS H
  obtain ⟨e1, A, B⟩ := type_code_complete f te S.initial POS H.wt_instrs
    (satisf_initial te)
  obtain ⟨e2, C, D⟩ := set_list_complete f.fn_params _ e1 PARAMS B H.wt_params
  have WF2 : InferWf e2 := set_list_wf _ _ _ _ C (type_code_wf f A wf_initial)
  obtain ⟨te', E⟩ := solve_complete WF2 D
  have F : check_params_norepet f.fn_params = OK () := by
    unfold check_params_norepet
    split
    · rfl
    · rename_i hn; exact absurd H.wt_norepet hn
  refine ⟨te', ?_⟩
  unfold type_function
  rw [A, bind_OK', C, bind_OK', E, bind_OK', F, bind_OK',
    check_successor_complete f _ H.wt_entrypoint, bind_OK']

end INFERENCE

/-! # Type preservation during evaluation -/

/-- The type system for RTL is not sound in that it does not guarantee
  progress: well-typed instructions such as `Icall` can fail because
  of run-time type tests (such as the equality between callee and caller's
  signatures).  However, the type system guarantees a type preservation
  property: if the execution does not fail because of a failed run-time
  test, the result values and register states match the static
  typing assumptions.  This preservation property will be useful
  later for the proof of semantic equivalence between `Linear` and `Mach`.
  Even though we do not need it for `RTL`, we show preservation for `RTL`
  here, as a warm-up exercise and because some of the lemmas will be
  useful later. -/

def wt_regset (env : regenv) (rs : regset) : Prop :=
  ∀ r, Val.has_type (rs#r) (env r)

theorem wt_regset_assign :
    ∀ env rs v r,
    wt_regset env rs →
    Val.has_type v (env r) →
    wt_regset env (rs#r <- v) := by
  intro env rs v r H H0 r0
  by_cases h0 : r0 = 0
  · -- Lean: the key `0` is not a `positive`: `Regmap.set` leaves it unchanged.
    subst h0
    have : Regmap.get 0 (Regmap.set r v rs) = Regmap.get 0 rs := by
      simp [Regmap.get, Regmap.set, PMap.get, PMap.set, PTree.get_zero]
    rw [this]; exact H 0
  · rw [PMap.gsspec r0 (Nat.pos_of_ne_zero h0)]
    by_cases e : r0 = r
    · subst e; rw [if_pos rfl]; exact H0
    · rw [if_neg e]; exact H r0

theorem wt_regset_list :
    ∀ env rs,
    wt_regset env rs →
    ∀ rl, Val.has_type_list (rs##rl) (List.map env rl) := by
  intro env rs H rl
  induction rl with
  | nil => simp [Val.has_type_list]
  | cons r rl ih => exact ⟨H r, ih⟩

theorem wt_regset_setres :
    ∀ env rs v res,
    wt_regset env rs →
    Val.has_type v (type_of_builtin_res env res) →
    wt_regset env (regmap_setres res v rs) := by
  intro env rs v res H H0
  cases res with
  | BR r => exact wt_regset_assign env rs v r H H0
  | BR_none => exact H
  | BR_splitlong => exact H

theorem wt_init_regs :
    ∀ env rl args,
    Val.has_type_list args (List.map env rl) →
    wt_regset env (init_regs args rl) := by
  intro env rl
  induction rl with
  | nil =>
      intro args _ r
      cases args <;> simp [init_regs, Regmap.get, Regmap.init, PMap.get, PMap.init, PTree.gempty,
        Val.has_type]
  | cons r1 rl ih =>
      intro args H
      cases args with
      | nil => simp [Val.has_type_list] at H
      | cons v1 vs =>
          exact wt_regset_assign env _ v1 r1 (ih vs H.2) H.1

theorem wt_exec_Iop :
    ∀ (ge : genv) env f sp op args res s rs m v,
    wt_instr f env (.Iop op args res s) →
    eval_operation ge sp op rs##args m = some v →
    wt_regset env rs →
    wt_regset env (rs#res <- v) := by
  intro ge env f sp op args res s rs m v H H0 H1
  cases H with
  | wt_Iopmove h1 _ =>
      simp only [eval_operation, List.map_cons, List.map_nil, Option.some.injEq] at H0
      subst v
      apply wt_regset_assign _ _ _ _ H1
      rw [h1]; exact H1 _
  | wt_Iop hne _ h3 _ =>
      apply wt_regset_assign _ _ _ _ H1
      rw [h3]; exact type_of_operation_sound ge _ _ _ _ _ hne H0

theorem wt_exec_Iload :
    ∀ env f chunk addr args dst s m a v rs,
    wt_instr f env (.Iload chunk addr args dst s) →
    Mem.loadv chunk m a = some v →
    wt_regset env rs →
    wt_regset env (rs#dst <- v) := by
  intro env f chunk addr args dst s m a v rs H H0 H1
  cases a <;> simp only [Mem.loadv] at H0 <;> try contradiction
  cases H with
  | wt_Iload _ h2 _ =>
      apply wt_regset_assign _ _ _ _ H1
      rw [h2]
      exact Mem.load_type _ _ _ _ _ H0

-- Lean: the external-call semantics `S` and its properties `hS` (Rocq's `external_call` axioms,
-- `external_call_well_typed`) are explicit arguments.
theorem wt_exec_Ibuiltin (S : ExtSpec) (hS : S.Properties) :
    ∀ env f ef (ge : genv) args res s vargs m t vres m' rs,
    wt_instr f env (.Ibuiltin ef args res s) →
    Events.external_call S ef ge vargs m t vres m' →
    wt_regset env rs →
    wt_regset env (regmap_setres res vres rs) := by
  intro env f ef ge args res s vargs m t vres m' rs H H0 H1
  cases H with
  | wt_Ibuiltin _ h2 _ =>
      apply wt_regset_setres _ _ _ _ H1
      rw [h2]
      exact Events.external_call_well_typed_props S hS ef _ _ _ _ _ _ H0

theorem wt_instr_at :
    ∀ f env pc i,
    wt_function f env → (f.fn_code ! pc) = some i → wt_instr f env i := by
  intro f env pc i H H0
  exact H.wt_instrs pc i H0

inductive wt_stackframes : List stackframe → signature → Prop where
  | wt_stackframes_nil : ∀ {sg},
      sg.sig_res = .Xint →
      wt_stackframes [] sg
  | wt_stackframes_cons :
      ∀ {s res f sp pc rs env sg},
      wt_function f env →
      wt_regset env rs →
      env res = (proj_sig_res sg) →
      wt_stackframes s (fn_sig f) →
      wt_stackframes (.Stackframe res f sp pc rs :: s) sg

export wt_stackframes (wt_stackframes_nil wt_stackframes_cons)

inductive wt_state : state → Prop where
  | wt_state_intro :
      ∀ {s f sp pc rs m env}
        (WT_STK : wt_stackframes s (fn_sig f))
        (WT_FN : wt_function f env)
        (WT_RS : wt_regset env rs),
      wt_state (.State s f sp pc rs m)
  | wt_state_call :
      ∀ {s f args m},
      wt_stackframes s (funsig f) →
      wt_fundef f →
      Val.has_type_list args (proj_sig_args (funsig f)) →
      wt_state (.Callstate s f args m)
  | wt_state_return :
      ∀ {s v m sg},
      wt_stackframes s sg →
      Val.has_type v (proj_sig_res sg) →
      wt_state (.Returnstate s v m)

export wt_state (wt_state_intro wt_state_call wt_state_return)

theorem wt_stackframes_change_sig :
    ∀ s sg1 sg2,
    sg1.sig_res = sg2.sig_res → wt_stackframes s sg1 → wt_stackframes s sg2 := by
  intro s sg1 sg2 H H0
  cases H0 with
  | wt_stackframes_nil h => exact wt_stackframes_nil (H ▸ h)
  | wt_stackframes_cons h1 h2 h3 h4 =>
      refine wt_stackframes_cons h1 h2 ?_ h4
      rw [h3]; simp only [proj_sig_res, H]

section SUBJECT_REDUCTION

variable (p : program)

variable (wt_p : wt_program p)

local notation "ge" => Genv.globalenv p

-- Lean: the external-call semantics and its properties (Rocq's `external_call` axioms).
variable (S : ExtSpec) (hS : S.Properties)

-- Lean: Rocq's `Genv.find_funct_ptr_prop` for `wt_fundef` (inline in Rocq's proofs).
include wt_p in
private theorem find_funct_ptr_wt {b : block} {fd : fundef}
    (h : Genv.find_funct_ptr ge b = some fd) : wt_fundef fd :=
  Genv.find_funct_ptr_prop wt_fundef p b fd wt_p h

-- Lean: Rocq's `destruct ros` with `Genv.find_funct_prop` (inline in Rocq's `subject_reduction`).
include wt_p in
private theorem find_function_wt {ros : reg ⊕ ident} {rs : regset} {fd : fundef}
    (h : find_function ge ros rs = some fd) : wt_fundef fd := by
  cases ros with
  | inl r =>
      simp only [find_function] at h
      exact Genv.find_funct_prop wt_fundef p _ fd wt_p h
  | inr id =>
      simp only [find_function] at h
      cases hs : Genv.find_symbol ge id with
      | none => simp [hs] at h
      | some b => simp [hs] at h; exact find_funct_ptr_wt p wt_p h

include wt_p hS in
theorem subject_reduction :
    ∀ st1 t st2, step S ge st1 t st2 →
    ∀ (WT : wt_state st1), wt_state st2 := by
  intro st1 t st2 H WT
  cases H with
  | exec_Inop s f sp pc rs m pc' h =>
      cases WT with
      | wt_state_intro WT_STK WT_FN WT_RS =>
          exact wt_state_intro WT_STK WT_FN WT_RS
  | exec_Iop s f sp pc rs m op args res pc' v h h1 =>
      cases WT with
      | wt_state_intro WT_STK WT_FN WT_RS =>
          exact wt_state_intro WT_STK WT_FN
            (wt_exec_Iop ge _ f sp op args res pc' rs m v (WT_FN.wt_instrs pc _ h) h1 WT_RS)
  | exec_Iload s f sp pc rs m chunk addr args dst pc' a v h h1 h2 =>
      cases WT with
      | wt_state_intro WT_STK WT_FN WT_RS =>
          exact wt_state_intro WT_STK WT_FN
            (wt_exec_Iload _ f chunk addr args dst pc' m a v rs (WT_FN.wt_instrs pc _ h) h2 WT_RS)
  | exec_Istore s f sp pc rs m chunk addr args src pc' a m' h h1 h2 =>
      cases WT with
      | wt_state_intro WT_STK WT_FN WT_RS =>
          exact wt_state_intro WT_STK WT_FN WT_RS
  | exec_Icall s f sp pc rs m sig ros args res pc' fd h h1 h2 =>
      cases WT with
      | wt_state_intro WT_STK WT_FN WT_RS =>
          have WTI := WT_FN.wt_instrs pc _ h
          have WTFD : wt_fundef fd := find_function_wt p wt_p h1
          cases WTI with
          | wt_Icall _ hargs hres _ =>
              subst h2
              refine wt_state_call (wt_stackframes_cons WT_FN WT_RS hres WT_STK) WTFD ?_
              rw [← hargs]; exact wt_regset_list _ _ WT_RS args
  | exec_Itailcall s f stk pc rs m sig ros args fd m' h h1 h2 h3 =>
      cases WT with
      | wt_state_intro WT_STK WT_FN WT_RS =>
          have WTI := WT_FN.wt_instrs pc _ h
          have WTFD : wt_fundef fd := find_function_wt p wt_p h1
          cases WTI with
          | wt_Itailcall _ hargs hres _ =>
              subst h2
              refine wt_state_call
                (wt_stackframes_change_sig _ (fn_sig f) _ hres.symm WT_STK) WTFD ?_
              rw [← hargs]; exact wt_regset_list _ _ WT_RS args
  | exec_Ibuiltin s f sp pc rs m ef args res pc' vargs t vres m' h h1 h2 =>
      cases WT with
      | wt_state_intro WT_STK WT_FN WT_RS =>
          exact wt_state_intro WT_STK WT_FN
            (wt_exec_Ibuiltin S hS _ f ef ge args res pc' vargs m t vres m' rs
              (WT_FN.wt_instrs pc _ h) h2 WT_RS)
  | exec_Icond s f sp pc rs m cond args ifso ifnot b pc' h h1 h2 =>
      cases WT with
      | wt_state_intro WT_STK WT_FN WT_RS =>
          exact wt_state_intro WT_STK WT_FN WT_RS
  | exec_Ijumptable s f sp pc rs m arg tbl n pc' h h1 h2 =>
      cases WT with
      | wt_state_intro WT_STK WT_FN WT_RS =>
          exact wt_state_intro WT_STK WT_FN WT_RS
  | exec_Ireturn s f stk pc rs m or m' h h1 =>
      cases WT with
      | wt_state_intro WT_STK WT_FN WT_RS =>
          have WTI := WT_FN.wt_instrs pc _ h
          refine wt_state_return WT_STK ?_
          cases WTI with
          | wt_Ireturn_none _ => simp [regmap_optget, Val.has_type]
          | wt_Ireturn_some _ h2 _ =>
              simp only [regmap_optget]; rw [← h2]; exact WT_RS _
  | exec_function_internal s f args m m' stk h h1 =>
      cases WT with
      | wt_state_call WT_STK WT_FD WT_ARGS =>
          cases WT_FD with
          | wt_function_internal WT_FN =>
              refine wt_state_intro WT_STK WT_FN (wt_init_regs _ _ _ ?_)
              rw [WT_FN.wt_params]; exact WT_ARGS
  | exec_function_external s ef args res t m m' h =>
      cases WT with
      | wt_state_call WT_STK WT_FD WT_ARGS =>
          exact wt_state_return WT_STK
            (Events.external_call_well_typed_props S hS ef _ _ _ _ _ _ h)
  | exec_return res f sp pc rs s vres m =>
      cases WT with
      | wt_state_return WT_STK WT_V =>
          cases WT_STK with
          | wt_stackframes_cons WT_FN WT_RS hres WT_STK' =>
              refine wt_state_intro WT_STK' WT_FN (wt_regset_assign _ _ _ _ WT_RS ?_)
              rw [hres]; exact WT_V

include wt_p in
theorem wt_initial_state :
    ∀ S, initial_state p S → wt_state S := by
  intro S H
  cases H with
  | initial_state_intro b f m0 h1 h2 h3 h4 =>
      refine wt_state_call (wt_stackframes_nil ?_) (find_funct_ptr_wt p wt_p h3) ?_
      · rw [h4]; rfl
      · rw [h4]; simp [signature_main, signature.mk', proj_sig_args, Val.has_type_list]

theorem wt_instr_inv :
    ∀ s f sp pc rs m i,
    wt_state (.State s f sp pc rs m) →
    (f.fn_code ! pc) = some i →
    ∃ env, wt_instr f env i ∧ wt_regset env rs := by
  intro s f sp pc rs m i H H0
  cases H with
  | wt_state_intro _ WT_FN WT_RS => exact ⟨_, WT_FN.wt_instrs pc i H0, WT_RS⟩

end SUBJECT_REDUCTION

end CompCert.RTLtyping

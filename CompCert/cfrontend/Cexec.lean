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
import CompCert.cfrontend.Csem
import CompCert.cfrontend.Cstrategy
import CompCert.common.Determinism
import CompCert.common.Globalenvs

-- Lean port of CompCert 3.17 cfrontend/Cexec.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Cexec

/-! Animating the CompCert C semantics -/

-- Rocq: From Coq Require Import FunInd Classical String.

-- Rocq: Require Import Axioms Coqlib Decidableplus.
-- Rocq: Require Import Errors Maps Integers Floats.
-- Rocq: Require Import AST Values Memory Events Globalenvs Builtins Determinism.
-- Rocq: Require Import Ctypes Cop Csyntax Csem.
-- Rocq: Require Cstrategy.
-- Lean: `Cstrategy` is used qualified, as Rocq's `Require Cstrategy`.
open CompCert.Coqlib CompCert.Errors CompCert.Maps CompCert.Integers CompCert.Floats CompCert.AST
  CompCert.Values CompCert.Events CompCert.Globalenvs CompCert.Builtins CompCert.Determinism
  CompCert.Ctypes CompCert.Cop CompCert.Csyntax CompCert.Csem

-- Rocq: Local Open Scope string_scope.

-- Rocq: Local Open Scope list_scope.

/-! Error monad with options or lists -/

-- Rocq: Declare Scope option_monad_scope.

-- Rocq: Notation "'do' X <- A ; B" := (match A with Some X => B | None => None end) (at level 200, X name, A at level 100, B at level 200) : option_monad_scope.

-- Rocq: Notation "'do' X , Y <- A ; B" := (match A with Some (X, Y) => B | None => None end) (at level 200, X name, Y name, A at level 100, B at level 200) : option_monad_scope.

-- Rocq: Notation "'do' X , Y , Z <- A ; B" := (match A with Some (X, Y, Z) => B | None => None end) (at level 200, X name, Y name, Z name, A at level 100, B at level 200) : option_monad_scope.

-- Rocq: Notation "'do' X , Y , Z , W <- A ; B" := (match A with Some (X, Y, Z, W) => B | None => None end) (at level 200, X name, Y name, Z name, W name, A at level 100, B at level 200) : option_monad_scope.

-- Rocq: Notation " 'check' A ; B" := (if A then B else None) (at level 200, A at level 100, B at level 200) : option_monad_scope.

-- Rocq: Declare Scope list_monad_scope.

-- Rocq: Notation "'do' X <- A ; B" := (match A with Some X => B | None => nil end) (at level 200, X name, A at level 100, B at level 200) : list_monad_scope.

-- Rocq: Notation " 'check' A ; B" := (if A then B else nil) (at level 200, A at level 100, B at level 200) : list_monad_scope.

def is_val : expr → Option (val × type)
  | .Eval v ty => some (v, ty)
  | _ => none


-- Lean: previous port's helper (no Rocq counterpart).
private theorem possibleTrace_nil_inv {w w' : Determinism.world} : Determinism.possible_trace w E0 w' → w = w' := by
  intro h; cases h; rfl


-- Lean: previous port's helper (no Rocq counterpart).
private theorem possibleTrace_one_inv {w w' : Determinism.world} {ev : event} :
    Determinism.possible_trace w [ev] w' → Determinism.possible_event w ev w' := by
  intro h; cases h; rename_i h1 h2; cases h2; exact h1


-- Lean: previous port's helper (no Rocq counterpart).
private theorem possibleEvent_vload_inv {w w' : Determinism.world} {chunk : memory_chunk} {id : ident}
    {ofs : Ptrofs} {ev : eventval} :
    Determinism.possible_event w (.Event_vload chunk id ofs ev) w' →
    Determinism.nextworld_vload w chunk id ofs = some (ev, w') := by
  intro h; cases h; assumption


-- Lean: previous port's helper (no Rocq counterpart).
private theorem possibleEvent_vstore_inv {w w' : Determinism.world} {chunk : memory_chunk} {id : ident}
    {ofs : Ptrofs} {ev : eventval} :
    Determinism.possible_event w (.Event_vstore chunk id ofs ev) w' →
    Determinism.nextworld_vstore w chunk id ofs ev = some w' := by
  intro h; cases h; assumption


-- Lean: previous port's helper (no Rocq counterpart).
private theorem possibleEvent_annot_inv {w w' : Determinism.world} {text : String} {args : List eventval} :
    Determinism.possible_event w (.Event_annot text args) w' → w = w' := by
  intro h; cases h; rfl


-- Lean: previous port's helper (no Rocq counterpart).
private theorem possibleTrace_annot {w : Determinism.world} {text : String} {args : List eventval} :
    Determinism.possible_trace w [Event_annot text args] w := by
  exact .possible_trace_cons _ _ _ _ _ (.possible_event_annot _ _ _) (.possible_trace_nil _)


theorem is_val_inv :
    ∀ (a : expr) (v : val) (ty : type),
    is_val a = some (v, ty) → a = .Eval v ty := by
  intro a v ty
  cases a <;> simp [is_val] <;> grind


def is_loc : expr → Option (block × Ptrofs × bitfield × type)
  | .Eloc b ofs bf ty => some (b, ofs, bf, ty)
  | _ => none


theorem is_loc_inv :
    ∀ (a : expr) (b : block) (ofs : Ptrofs) (bf : bitfield) (ty : type),
    is_loc a = some (b, ofs, bf, ty) → a = .Eloc b ofs bf ty := by
  intro a b ofs bf ty
  cases a <;> simp [is_loc] <;> grind


-- Rocq: Local Open Scope option_monad_scope.

def is_val_list : exprlist → Option (List (val × type))
  | .Enil => some []
  | .Econs a1 al =>
      match is_val a1 with
      | some vt1 =>
          match is_val_list al with
          | some vtl => some (vt1 :: vtl)
          | none => none
      | none => none


def is_skip (s : statement) : Decidable (s = .Sskip) := by
  cases s <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)


/-! # Events, volatile memory accesses, and external functions. -/

section EXEC

-- Rocq: Variable ge: genv.
/-- Lean: Rocq's section variables `ge`, `do_external_function` and `do_inline_assembly` of
`Section EXEC` are the fields of one record, passed as the first explicit argument `E` of every
definition and theorem of the section (the executable interpreter `lean/exec/Interp` builds it);
`E.ge` is Rocq's `ge`. -/
structure _root_.CompCert.ExecCtx where
  ge : genv
  /-- Rocq's `Variable do_external_function` (below, before `do_ef_volatile_load`). -/
  do_external_function :
    String → signature → genv → Determinism.world → List val → Mem.mem → Option (Determinism.world × trace × val × Mem.mem)
  /-- Rocq's `Variable do_inline_assembly`. -/
  do_inline_assembly :
    String → signature → genv → Determinism.world → List val → Mem.mem → Option (Determinism.world × trace × val × Mem.mem)

def eventval_of_val (E : ExecCtx) (v : val) (t : typ) : Option eventval :=
  match v with
  | .Vint i => if t == .Tint then some (.EVint i) else none
  | .Vfloat f => if t == .Tfloat then some (.EVfloat f) else none
  | .Vsingle f => if t == .Tsingle then some (.EVsingle f) else none
  | .Vlong n => if t == .Tlong then some (.EVlong n) else none
  | .Vptr b ofs =>
      match Genv.invert_symbol E.ge.genv_genv b with
      | none => none
      | some id =>
          if Genv.public_symbol E.ge.genv_genv id && t == Tptr
          then some (.EVptr_global id ofs) else none
  | _ => none


def list_eventval_of_val (E : ExecCtx) : List val → List typ → Option (List eventval)
  | [], [] => some []
  | v1 :: vl, t1 :: tl =>
      match eventval_of_val E v1 t1, list_eventval_of_val E vl tl with
      | some ev1, some evl => some (ev1 :: evl)
      | _, _ => none
  | _, _ => none


def val_of_eventval (E : ExecCtx) (ev : eventval) (t : typ) : Option val :=
  match ev with
  | .EVint i => if t == .Tint then some (.Vint i) else none
  | .EVfloat f => if t == .Tfloat then some (.Vfloat f) else none
  | .EVsingle f => if t == .Tsingle then some (.Vsingle f) else none
  | .EVlong n => if t == .Tlong then some (.Vlong n) else none
  | .EVptr_global id ofs =>
      if Genv.public_symbol E.ge.genv_genv id && t == Tptr then
        match Genv.find_symbol E.ge.genv_genv id with
        | some b => some (.Vptr b ofs)
        | none => none
      else none


-- Rocq: Ltac mydestr := match goal with | [ |- None = Some _ -> _ ] => let X := fresh "X" in intro X; discriminate | [ |- Some _ = Some _ -> _ ] => let X := fresh "X" in intro X; inv X | [ |- match ?x with Some _ => _ | None => _ end = Some _ -> _ ] => destruct x eqn:?; mydestr | [ |- match ?x with true => _ | false => _ end = Some _ -> _ ] => destruct x eqn:?; mydestr | [ |- match ?x with left _ => _ | right _ => _ end = Some _ -> _ ] => destruct x; mydestr | _ => idtac end.

theorem eventval_of_val_sound (E : ExecCtx) :
    ∀ (v : val) (t : typ) (ev : eventval),
    eventval_of_val E v t = some ev → eventval_match E.ge ev t v := by
  intro v t ev
  intro h
  cases v with
  | Vundef => simp [eventval_of_val] at h
  | Vint i =>
      simp only [eventval_of_val] at h
      split at h
      · rename_i ht; simp only [beq_iff_eq] at ht; subst ht; cases h; exact .ev_match_int _
      · simp at h
  | Vlong n =>
      simp only [eventval_of_val] at h
      split at h
      · rename_i ht; simp only [beq_iff_eq] at ht; subst ht; cases h; exact .ev_match_long _
      · simp at h
  | Vfloat f =>
      simp only [eventval_of_val] at h
      split at h
      · rename_i ht; simp only [beq_iff_eq] at ht; subst ht; cases h; exact .ev_match_float _
      · simp at h
  | Vsingle f =>
      simp only [eventval_of_val] at h
      split at h
      · rename_i ht; simp only [beq_iff_eq] at ht; subst ht; cases h; exact .ev_match_single _
      · simp at h
  | Vptr b ofs =>
      simp only [eventval_of_val] at h
      split at h
      · simp at h
      · rename_i id hinv
        split at h
        · rename_i hchk
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨hpub, ht⟩ := hchk
          subst ht; cases h
          exact .ev_match_ptr id b ofs hpub (Genv.invert_find_symbol _ _ _ hinv)
        · simp at h


theorem eventval_of_val_complete (E : ExecCtx) :
    ∀ (ev : eventval) (t : typ) (v : val),
    eventval_match E.ge ev t v → eventval_of_val E v t = some ev := by
  intro ev t v
  intro h
  cases h with
  | ev_match_int i => simp [eventval_of_val]
  | ev_match_long i => simp [eventval_of_val]
  | ev_match_float f => simp [eventval_of_val]
  | ev_match_single f => simp [eventval_of_val]
  | ev_match_ptr id b ofs hpub hfind =>
      change Genv.public_symbol E.ge.genv_genv id = true at hpub
      change Genv.find_symbol E.ge.genv_genv id = some b at hfind
      simp [eventval_of_val, hpub, Genv.find_invert_symbol _ id b hfind]


theorem list_eventval_of_val_sound (E : ExecCtx) :
    ∀ (vl : List val) (tl : List typ) (evl : List eventval),
      list_eventval_of_val E vl tl = some evl → eventval_list_match E.ge evl tl vl := by
  intro vl
  induction vl with
  | nil =>
      intro tl evl h
      cases tl with
      | nil => simp only [list_eventval_of_val] at h; cases h; exact .evl_match_nil
      | cons t1 tl => simp [list_eventval_of_val] at h
  | cons v1 vl ih =>
      intro tl evl h
      cases tl with
      | nil => simp [list_eventval_of_val] at h
      | cons t1 tl =>
          simp only [list_eventval_of_val] at h
          split at h
          · rename_i ev1 evl' h1 h2
            cases h
            exact .evl_match_cons _ _ _ _ _ _ (eventval_of_val_sound E _ _ _ h1) (ih _ _ h2)
          · simp at h


theorem list_eventval_of_val_complete (E : ExecCtx) :
    ∀ (evl : List eventval) (tl : List typ) (vl : List val),
    eventval_list_match E.ge evl tl vl → list_eventval_of_val E vl tl = some evl := by
  intro evl tl vl
  intro h
  induction h with
  | evl_match_nil => simp [list_eventval_of_val]
  | evl_match_cons ev1 evl ty1 tyl v1 vl h1 _ ih =>
      simp only [list_eventval_of_val, eventval_of_val_complete E _ _ _ h1, ih]


theorem val_of_eventval_sound (E : ExecCtx) :
    ∀ (ev : eventval) (t : typ) (v : val),
    val_of_eventval E ev t = some v → eventval_match E.ge ev t v := by
  intro ev t v
  intro h
  cases ev with
  | EVint i =>
      simp only [val_of_eventval] at h
      split at h
      · rename_i ht; simp only [beq_iff_eq] at ht; subst ht; cases h; exact .ev_match_int _
      · simp at h
  | EVlong n =>
      simp only [val_of_eventval] at h
      split at h
      · rename_i ht; simp only [beq_iff_eq] at ht; subst ht; cases h; exact .ev_match_long _
      · simp at h
  | EVfloat f =>
      simp only [val_of_eventval] at h
      split at h
      · rename_i ht; simp only [beq_iff_eq] at ht; subst ht; cases h; exact .ev_match_float _
      · simp at h
  | EVsingle f =>
      simp only [val_of_eventval] at h
      split at h
      · rename_i ht; simp only [beq_iff_eq] at ht; subst ht; cases h; exact .ev_match_single _
      · simp at h
  | EVptr_global id ofs =>
      simp only [val_of_eventval] at h
      split at h
      · rename_i hchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨hpub, ht⟩ := hchk
        subst ht
        split at h
        · rename_i b hb; cases h; exact .ev_match_ptr id b ofs hpub hb
        · simp at h
      · simp at h


theorem val_of_eventval_complete (E : ExecCtx) :
    ∀ (ev : eventval) (t : typ) (v : val),
    eventval_match E.ge ev t v → val_of_eventval E ev t = some v := by
  intro ev t v
  intro h
  cases h with
  | ev_match_int i => simp [val_of_eventval]
  | ev_match_long i => simp [val_of_eventval]
  | ev_match_float f => simp [val_of_eventval]
  | ev_match_single f => simp [val_of_eventval]
  | ev_match_ptr id b ofs hpub hfind =>
      change Genv.public_symbol E.ge.genv_genv id = true at hpub
      change Genv.find_symbol E.ge.genv_genv id = some b at hfind
      simp [val_of_eventval, hpub, hfind]


/-- Volatile memory accesses. -/

def do_volatile_load (E : ExecCtx) (w : Determinism.world) (chunk : memory_chunk) (m : Mem.mem) (b : block) (ofs : Ptrofs) :
    Option (Determinism.world × trace × val) :=
  if Genv.block_is_volatile E.ge.genv_genv b then
    match Genv.invert_symbol E.ge.genv_genv b with
    | none => none
    | some id =>
        match Determinism.nextworld_vload w chunk id ofs with
        | none => none
        | some (res, w') =>
            match val_of_eventval E res (type_of_chunk chunk) with
            | none => none
            | some vres => some (w', [.Event_vload chunk id ofs res], Val.load_result chunk vres)
  else
    match Mem.load chunk m b (Ptrofs.unsigned ofs) with
    | none => none
    | some v => some (w, E0, v)


def do_volatile_store (E : ExecCtx) (w : Determinism.world) (chunk : memory_chunk) (m : Mem.mem) (b : block) (ofs : Ptrofs)
    (v : val) : Option (Determinism.world × trace × Mem.mem × val) :=
  if Genv.block_is_volatile E.ge.genv_genv b then
    match Genv.invert_symbol E.ge.genv_genv b with
    | none => none
    | some id =>
        match eventval_of_val E (Val.load_result chunk v) (type_of_chunk chunk) with
        | none => none
        | some ev =>
            match Determinism.nextworld_vstore w chunk id ofs ev with
            | none => none
            | some w' => some (w', [.Event_vstore chunk id ofs ev], m, v)
  else
    match Mem.store chunk m b (Ptrofs.unsigned ofs) v with
    | none => none
    | some m' => some (w, E0, m', v)


theorem do_volatile_load_sound (E : ExecCtx) :
    ∀ (w : Determinism.world) (chunk : memory_chunk) (m : Mem.mem) (b : block) (ofs : Ptrofs)
      (w' : Determinism.world) (t : trace) (v : val),
    do_volatile_load E w chunk m b ofs = some (w', t, v) →
    volatile_load E.ge chunk m b ofs t v ∧ Determinism.possible_trace w t w' := by
  intro w chunk m b ofs w' t v
  intro h
  simp only [do_volatile_load] at h
  split at h
  · rename_i hvol
    split at h
    · simp at h
    · rename_i id hinv
      split at h
      · simp at h
      · rename_i res w'' hnw
        split at h
        · simp at h
        · rename_i vres hval
          cases h
          refine ⟨.volatile_load_vol _ _ _ _ id res vres hvol
                    (Genv.invert_find_symbol _ _ _ hinv) (val_of_eventval_sound E _ _ _ hval), ?_⟩
          exact .possible_trace_cons _ _ _ _ _ (.possible_event_vload _ _ _ _ _ _ hnw)
                  (.possible_trace_nil _)
  · rename_i hvol
    simp only [Bool.not_eq_true] at hvol
    split at h
    · simp at h
    · rename_i v0 hload
      cases h
      exact ⟨.volatile_load_nonvol _ _ _ _ _ hvol hload, .possible_trace_nil _⟩


theorem do_volatile_load_complete (E : ExecCtx) :
    ∀ (w : Determinism.world) (chunk : memory_chunk) (m : Mem.mem) (b : block) (ofs : Ptrofs)
      (w' : Determinism.world) (t : trace) (v : val),
    volatile_load E.ge chunk m b ofs t v → Determinism.possible_trace w t w' →
    do_volatile_load E w chunk m b ofs = some (w', t, v) := by
  intro w chunk m b ofs w' t v
  intro h hpt
  cases h with
  | volatile_load_vol id ev v hvol hfind hmatch =>
      change Genv.block_is_volatile E.ge.genv_genv b = true at hvol
      change Genv.find_symbol E.ge.genv_genv id = some b at hfind
      have hnw := possibleEvent_vload_inv (possibleTrace_one_inv hpt)
      simp [do_volatile_load, hvol, hnw,
            Genv.find_invert_symbol _ id b hfind,
            val_of_eventval_complete E _ _ _ hmatch]
  | volatile_load_nonvol v hvol hload =>
      change Genv.block_is_volatile E.ge.genv_genv b = false at hvol
      have hw := possibleTrace_nil_inv hpt
      subst hw
      simp [do_volatile_load, hvol, hload, E0]


theorem do_volatile_store_sound (E : ExecCtx) :
    ∀ (w : Determinism.world) (chunk : memory_chunk) (m : Mem.mem) (b : block) (ofs : Ptrofs)
      (v : val) (w' : Determinism.world) (t : trace) (m' : Mem.mem) (v' : val),
    do_volatile_store E w chunk m b ofs v = some (w', t, m', v') →
    volatile_store E.ge chunk m b ofs v t m' ∧ Determinism.possible_trace w t w' ∧ v' = v := by
  intro w chunk m b ofs v w' t m' v'
  intro h
  simp only [do_volatile_store] at h
  split at h
  · rename_i hvol
    split at h
    · simp at h
    · rename_i id hinv
      split at h
      · simp at h
      · rename_i ev hev
        split at h
        · simp at h
        · rename_i w'' hnw
          cases h
          refine ⟨.volatile_store_vol _ _ _ _ id ev _ hvol
                    (Genv.invert_find_symbol _ _ _ hinv) (eventval_of_val_sound E _ _ _ hev),
                  ?_, rfl⟩
          exact .possible_trace_cons _ _ _ _ _ (.possible_event_vstore _ _ _ _ _ _ hnw)
                  (.possible_trace_nil _)
  · rename_i hvol
    simp only [Bool.not_eq_true] at hvol
    split at h
    · simp at h
    · rename_i m0 hstore
      cases h
      exact ⟨.volatile_store_nonvol _ _ _ _ _ _ hvol hstore, .possible_trace_nil _, rfl⟩


theorem do_volatile_store_complete (E : ExecCtx) :
    ∀ (w : Determinism.world) (chunk : memory_chunk) (m : Mem.mem) (b : block) (ofs : Ptrofs)
      (v : val) (w' : Determinism.world) (t : trace) (m' : Mem.mem),
    volatile_store E.ge chunk m b ofs v t m' → Determinism.possible_trace w t w' →
    do_volatile_store E w chunk m b ofs v = some (w', t, m', v) := by
  intro w chunk m b ofs v w' t m'
  intro h hpt
  cases h
  case volatile_store_vol =>
      rename_i id ev hvol hfind hmatch
      change Genv.block_is_volatile E.ge.genv_genv b = true at hvol
      change Genv.find_symbol E.ge.genv_genv id = some b at hfind
      have hnw := possibleEvent_vstore_inv (possibleTrace_one_inv hpt)
      simp [do_volatile_store, hvol, hnw,
            Genv.find_invert_symbol _ id b hfind,
            eventval_of_val_complete E _ _ _ hmatch]
  case volatile_store_nonvol =>
      rename_i hvol hstore
      change Genv.block_is_volatile E.ge.genv_genv b = false at hvol
      have hw := possibleTrace_nil_inv hpt
      subst hw
      simp [do_volatile_store, hvol, hstore, E0]


/-- Accessing locations -/

def do_deref_loc (E : ExecCtx) (w : Determinism.world) (ty : type) (m : Mem.mem) (b : block) (ofs : Ptrofs) (bf : bitfield) :
    Option (Determinism.world × trace × val) :=
  match bf with
  | .Full =>
      match access_mode ty with
      | .By_value chunk =>
          if type_is_volatile ty then do_volatile_load E w chunk m b ofs
          else match Mem.loadv chunk m (.Vptr b ofs) with
               | none => none
               | some v => some (w, E0, v)
      | .By_reference => some (w, E0, .Vptr b ofs)
      | .By_copy => some (w, E0, .Vptr b ofs)
      | .By_nothing => none
  | .Bits sz sg pos width =>
      match ty with
      | .Tint sz1 sg1 _ =>
          if sz1 == sz
             && sg1 == (if width < bitsize_intsize sz then Signed else sg)
             && 0 ≤ pos && 0 < width && width ≤ bitsize_intsize sz
             && pos + width ≤ bitsize_carrier sz then
            match Mem.loadv (chunk_for_carrier sz) m (.Vptr b ofs) with
            | some (.Vint c) => some (w, E0, .Vint (bitfield_extract sz sg pos width c))
            | _ => none
          else none
      | _ => none


def assign_copy_ok (E : ExecCtx) (ty : type) (b : block) (ofs : Ptrofs) (b' : block)
    (ofs' : Ptrofs) : Prop :=
  (alignof_blockcopy E.ge.genv_cenv ty ∣ Ptrofs.unsigned ofs') ∧
  (alignof_blockcopy E.ge.genv_cenv ty ∣ Ptrofs.unsigned ofs) ∧
  (b' ≠ b ∨ Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs
          ∨ Ptrofs.unsigned ofs' + sizeof E.ge.genv_cenv ty ≤ Ptrofs.unsigned ofs
          ∨ Ptrofs.unsigned ofs + sizeof E.ge.genv_cenv ty ≤ Ptrofs.unsigned ofs')


def check_assign_copy (E : ExecCtx) (ty : type) (b : block) (ofs : Ptrofs) (b' : block)
    (ofs' : Ptrofs) : Decidable (assign_copy_ok E ty b ofs b' ofs') := by
  unfold assign_copy_ok; infer_instance


def do_assign_loc (E : ExecCtx) (w : Determinism.world) (ty : type) (m : Mem.mem) (b : block) (ofs : Ptrofs)
    (bf : bitfield) (v : val) : Option (Determinism.world × trace × Mem.mem × val) :=
  match bf with
  | .Full =>
      match access_mode ty with
      | .By_value chunk =>
          if type_is_volatile ty then do_volatile_store E w chunk m b ofs v
          else match Mem.storev chunk m (.Vptr b ofs) v with
               | none => none
               | some m' => some (w, E0, m', v)
      | .By_copy =>
          match v with
          | .Vptr b' ofs' =>
              @ite _ (assign_copy_ok E ty b ofs b' ofs') (check_assign_copy E ty b ofs b' ofs')
                (match Mem.loadbytes m b' (Ptrofs.unsigned ofs') (sizeof E.ge.genv_cenv ty) with
                 | none => none
                 | some bytes =>
                     match Mem.storebytes m b (Ptrofs.unsigned ofs) bytes with
                     | none => none
                     | some m' => some (w, E0, m', v))
                none
          | _ => none
      | _ => none
  | .Bits sz sg pos width =>
      if 0 ≤ pos && 0 < width && width ≤ bitsize_intsize sz
         && pos + width ≤ bitsize_carrier sz then
        match ty, v, Mem.loadv (chunk_for_carrier sz) m (.Vptr b ofs) with
        | .Tint sz1 sg1 _, .Vint n, some (.Vint c) =>
            if sz1 == sz
               && sg1 == (if width < bitsize_intsize sz then Signed else sg) then
              match Mem.storev (chunk_for_carrier sz) m (.Vptr b ofs)
                      (.Vint (Wrd.bitfield_insert (first_bit sz pos width) width c n)) with
              | none => none
              | some m' => some (w, E0, m', .Vint (bitfield_normalize sz sg width n))
            else none
        | _, _, _ => none
      else none


theorem do_deref_loc_sound (E : ExecCtx) :
    ∀ (w : Determinism.world) (ty : type) (m : Mem.mem) (b : block) (ofs : Ptrofs) (bf : bitfield)
      (w' : Determinism.world) (t : trace) (v : val),
    do_deref_loc E w ty m b ofs bf = some (w', t, v) →
    deref_loc E.ge ty m b ofs bf t v ∧ Determinism.possible_trace w t w' := by
  intro w ty m b ofs bf w' t v
  intro h
  cases bf with
  | Full =>
      simp only [do_deref_loc] at h
      split at h
      · rename_i chunk hacc
        split at h
        · rename_i hv
          obtain ⟨hvl, hpt⟩ := do_volatile_load_sound E w chunk m b ofs w' t v h
          exact ⟨.deref_loc_volatile chunk t v hacc hv hvl, hpt⟩
        · rename_i hv
          simp only [Bool.not_eq_true] at hv
          split at h
          · simp at h
          · rename_i v0 hload
            cases h
            exact ⟨.deref_loc_value chunk _ hacc hv hload, .possible_trace_nil _⟩
      · rename_i hacc
        cases h
        exact ⟨.deref_loc_reference hacc, .possible_trace_nil _⟩
      · rename_i hacc
        cases h
        exact ⟨.deref_loc_copy hacc, .possible_trace_nil _⟩
      · simp at h
  | Bits sz sg pos width =>
      cases ty
      case Tint sz1 sg1 a =>
        simp only [do_deref_loc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        by_cases hchk :
            ((((sz1 = sz ∧ sg1 = (if width < bitsize_intsize sz then Signed else sg)) ∧
              0 ≤ pos) ∧ 0 < width) ∧ width ≤ bitsize_intsize sz) ∧
            pos + width ≤ bitsize_carrier sz
        · rw [if_pos hchk] at h
          obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := hchk.1
          have e6 := hchk.2
          subst e1
          split at h
          case h_1 =>
            rename_i c hload
            cases h
            exact ⟨.deref_loc_bitfield _ sg pos width _
                     (.load_bitfield_intro _ sg1 a sg pos width m _ c e3 ⟨e4, e5⟩ e6 e2 hload),
                   .possible_trace_nil _⟩
          all_goals simp at h
        · rw [if_neg hchk] at h; simp at h
      all_goals simp [do_deref_loc] at h


theorem do_deref_loc_complete (E : ExecCtx) :
    ∀ (w : Determinism.world) (ty : type) (m : Mem.mem) (b : block) (ofs : Ptrofs) (bf : bitfield)
      (w' : Determinism.world) (t : trace) (v : val),
    deref_loc E.ge ty m b ofs bf t v → Determinism.possible_trace w t w' →
    do_deref_loc E w ty m b ofs bf = some (w', t, v) := by
  intro w ty m b ofs bf w' t v
  intro h hpt
  cases h
  case deref_loc_value =>
      rename_i chunk hacc hv hload
      have hw := possibleTrace_nil_inv hpt; subst hw
      simp [do_deref_loc, hacc, hv, hload, E0]
  case deref_loc_volatile =>
      rename_i chunk hacc hv hvl
      simp only [do_deref_loc, hacc, hv, if_true]
      exact do_volatile_load_complete E w chunk m b ofs w' t v hvl hpt
  case deref_loc_reference =>
      rename_i hacc
      have hw := possibleTrace_nil_inv hpt; subst hw
      simp [do_deref_loc, hacc, E0]
  case deref_loc_copy =>
      rename_i hacc
      have hw := possibleTrace_nil_inv hpt; subst hw
      simp [do_deref_loc, hacc, E0]
  case deref_loc_bitfield =>
      rename_i sz sg pos width hlb
      have hw := possibleTrace_nil_inv hpt; subst hw
      cases hlb
      rename_i sg1 attr c e3 e45 e6 e2 hload
      obtain ⟨e4, e5⟩ := e45
      subst e6
      simp [do_deref_loc, e3, e4, e5, e2, hload, E0]


theorem do_assign_loc_sound (E : ExecCtx) :
    ∀ (w : Determinism.world) (ty : type) (m : Mem.mem) (b : block) (ofs : Ptrofs) (bf : bitfield)
      (v : val) (w' : Determinism.world) (t : trace) (m' : Mem.mem) (v' : val),
    do_assign_loc E w ty m b ofs bf v = some (w', t, m', v') →
    assign_loc E.ge ty m b ofs bf v t m' v' ∧ Determinism.possible_trace w t w' := by
  intro w ty m b ofs bf v w' t m' v'
  intro h
  cases bf with
  | Full =>
      simp only [do_assign_loc] at h
      split at h
      case h_1 =>
        rename_i chunk hacc
        split at h
        · rename_i hv
          obtain ⟨hvs, hpt, hveq⟩ := do_volatile_store_sound E w chunk m b ofs v w' t m' v' h
          subst hveq
          exact ⟨.assign_loc_volatile v' chunk t m' hacc hv hvs, hpt⟩
        · rename_i hv
          simp only [Bool.not_eq_true] at hv
          split at h
          · simp at h
          · rename_i m0 hst
            cases h
            exact ⟨.assign_loc_value _ chunk _ hacc hv hst, .possible_trace_nil _⟩
      case h_2 =>
        rename_i hacc
        split at h
        case h_1 =>
          rename_i b' ofs'
          split at h
          · rename_i hck
            obtain ⟨d1, d2, d3⟩ := hck
            split at h
            · simp at h
            · rename_i bytes hlb
              split at h
              · simp at h
              · rename_i m0 hsb
                cases h
                exact ⟨.assign_loc_copy b' ofs' bytes _ hacc d1 d2 d3 hlb hsb,
                       .possible_trace_nil _⟩
          · simp at h
        all_goals simp at h
      all_goals simp at h
  | Bits sz sg pos width =>
      simp only [do_assign_loc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      by_cases hb : ((0 ≤ pos ∧ 0 < width) ∧ width ≤ bitsize_intsize sz) ∧
          pos + width ≤ bitsize_carrier sz
      · rw [if_pos hb] at h
        obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := hb
        split at h
        case h_1 =>
          rename_i sz1 sg1 a n c hload
          by_cases hck : sz1 = sz ∧
              sg1 = (if width < bitsize_intsize sz then Signed else sg)
          · rw [if_pos hck] at h
            obtain ⟨p1, p2⟩ := hck
            subst p1
            split at h
            · simp at h
            · rename_i m0 hstore
              cases h
              exact ⟨.assign_loc_bitfield _ sg pos width _ _ _
                       (.store_bitfield_intro _ sg1 a sg pos width m _ c n _
                          q1 ⟨q2, q3⟩ q4 p2 hload hstore),
                     .possible_trace_nil _⟩
          · rw [if_neg hck] at h; simp at h
        all_goals simp at h
      · rw [if_neg hb] at h; simp at h


theorem do_assign_loc_complete (E : ExecCtx) :
    ∀ (w : Determinism.world) (ty : type) (m : Mem.mem) (b : block) (ofs : Ptrofs) (bf : bitfield)
      (v : val) (w' : Determinism.world) (t : trace) (m' : Mem.mem) (v' : val),
    assign_loc E.ge ty m b ofs bf v t m' v' → Determinism.possible_trace w t w' →
    do_assign_loc E w ty m b ofs bf v = some (w', t, m', v') := by
  intro w ty m b ofs bf v w' t m' v'
  intro h hpt
  cases h
  case assign_loc_value =>
      rename_i chunk hacc hv hstore
      have hw := possibleTrace_nil_inv hpt; subst hw
      simp [do_assign_loc, hacc, hv, hstore, E0]
  case assign_loc_volatile =>
      rename_i chunk hacc hv hvs
      simp only [do_assign_loc, hacc, hv, if_true]
      exact do_volatile_store_complete E w chunk m b ofs _ w' t m' hvs hpt
  case assign_loc_copy =>
      rename_i b' ofs' bytes hacc d1 d2 d3 hlb hsb
      have hw := possibleTrace_nil_inv hpt; subst hw
      have hck : assign_copy_ok E ty b ofs b' ofs' := ⟨d1, d2, d3⟩
      simp [do_assign_loc, hacc, if_pos hck, hlb, hsb, E0]
  case assign_loc_bitfield =>
      rename_i sz sg pos width hsb
      have hw := possibleTrace_nil_inv hpt; subst hw
      cases hsb
      rename_i sg1 attr c n e1 e23 e4 e5 hload hstore
      obtain ⟨e2, e3⟩ := e23
      subst e4
      simp [do_assign_loc, e1, e2, e3, e5, hload, hstore, E0]


/-! External calls -/

-- Rocq: Variable do_external_function: string -> signature -> Senv.t -> world -> list val -> mem -> option (world * trace * val * mem).

/-- `Cexec.v`'s `Hypothesis do_external_function_sound`. -/
def DoExternalFunctionSound (E : ExecCtx) (S : ExtSpec) : Prop :=
  ∀ (id : String) (sg : signature) (ge : genv) (vargs : List val) (m : Mem.mem) (t : trace)
    (vres : val) (m' : Mem.mem) (w w' : Determinism.world),
    E.do_external_function id sg ge w vargs m = some (w', t, vres, m') →
    S.external_functions_sem id sg ge vargs m t vres m' ∧ Determinism.possible_trace w t w'


/-- `Cexec.v`'s `Hypothesis do_external_function_complete`. -/
def DoExternalFunctionComplete (E : ExecCtx) (S : ExtSpec) : Prop :=
  ∀ (id : String) (sg : signature) (ge : genv) (vargs : List val) (m : Mem.mem) (t : trace)
    (vres : val) (m' : Mem.mem) (w w' : Determinism.world),
    S.external_functions_sem id sg ge vargs m t vres m' → Determinism.possible_trace w t w' →
    E.do_external_function id sg ge w vargs m = some (w', t, vres, m')


-- Rocq: Variable do_inline_assembly: string -> signature -> Senv.t -> world -> list val -> mem -> option (world * trace * val * mem).

/-- `Cexec.v`'s `Hypothesis do_inline_assembly_sound`. -/
def DoInlineAssemblySound (E : ExecCtx) (S : ExtSpec) : Prop :=
  ∀ (txt : String) (sg : signature) (ge : genv) (vargs : List val) (m : Mem.mem) (t : trace)
    (vres : val) (m' : Mem.mem) (w w' : Determinism.world),
    E.do_inline_assembly txt sg ge w vargs m = some (w', t, vres, m') →
    S.inline_assembly_sem txt sg ge vargs m t vres m' ∧ Determinism.possible_trace w t w'


/-- `Cexec.v`'s `Hypothesis do_inline_assembly_complete`. -/
def DoInlineAssemblyComplete (E : ExecCtx) (S : ExtSpec) : Prop :=
  ∀ (txt : String) (sg : signature) (ge : genv) (vargs : List val) (m : Mem.mem) (t : trace)
    (vres : val) (m' : Mem.mem) (w w' : Determinism.world),
    S.inline_assembly_sem txt sg ge vargs m t vres m' → Determinism.possible_trace w t w' →
    E.do_inline_assembly txt sg ge w vargs m = some (w', t, vres, m')


def do_ef_volatile_load (E : ExecCtx) (chunk : memory_chunk) (w : Determinism.world) (vargs : List val) (m : Mem.mem) :
    Option (Determinism.world × trace × val × Mem.mem) :=
  match vargs with
  | [.Vptr b ofs] =>
      match do_volatile_load E w chunk m b ofs with
      | some (w', t, v) => some (w', t, v, m)
      | none => none
  | _ => none


def do_ef_volatile_store (E : ExecCtx) (chunk : memory_chunk) (w : Determinism.world) (vargs : List val) (m : Mem.mem) :
    Option (Determinism.world × trace × val × Mem.mem) :=
  match vargs with
  | [.Vptr b ofs, v] =>
      match do_volatile_store E w chunk m b ofs v with
      | some (w', t, m', _) => some (w', t, .Vundef, m')
      | none => none
  | _ => none


def do_ef_volatile_load_global (E : ExecCtx) (chunk : memory_chunk) (id : ident) (ofs : Ptrofs)
    (w : Determinism.world) (vargs : List val) (m : Mem.mem) : Option (Determinism.world × trace × val × Mem.mem) :=
  match Genv.find_symbol E.ge.genv_genv id with
  | some b => do_ef_volatile_load E chunk w (.Vptr b ofs :: vargs) m
  | none => none

def do_ef_volatile_store_global (E : ExecCtx) (chunk : memory_chunk) (id : ident) (ofs : Ptrofs)
    (w : Determinism.world) (vargs : List val) (m : Mem.mem) : Option (Determinism.world × trace × val × Mem.mem) :=
  match Genv.find_symbol E.ge.genv_genv id with
  | some b => do_ef_volatile_store E chunk w (.Vptr b ofs :: vargs) m
  | none => none

def do_alloc_size (v : val) : Option Ptrofs :=
  match v with
  | .Vint n => if Archi.ptr64 then none else some (Ptrofs.of_int n)
  | .Vlong n => if Archi.ptr64 then some (Ptrofs.of_int64 n) else none
  | _ => none


def do_ef_malloc (w : Determinism.world) (vargs : List val) (m : Mem.mem) :
    Option (Determinism.world × trace × val × Mem.mem) :=
  match vargs with
  | [v] =>
      match do_alloc_size v with
      | none => none
      | some sz =>
          let szPtr := (Memdata.size_chunk Mptr)
          let (m', b) := Mem.alloc m (-szPtr) (Ptrofs.unsigned sz)
          match Mem.store Mptr m' b (-szPtr) v with
          | none => none
          | some m'' => some (w, E0, .Vptr b Ptrofs.zero, m'')
  | _ => none


def do_ef_free (w : Determinism.world) (vargs : List val) (m : Mem.mem) :
    Option (Determinism.world × trace × val × Mem.mem) :=
  match vargs with
  | [.Vptr b lo] =>
      let szPtr := (Memdata.size_chunk Mptr)
      match Mem.load Mptr m b (Ptrofs.unsigned lo - szPtr) with
      | none => none
      | some vsz =>
          match do_alloc_size vsz with
          | none => none
          | some sz =>
              match Mem.free m b (Ptrofs.unsigned lo - szPtr)
                      (Ptrofs.unsigned lo + Ptrofs.unsigned sz) with
              | none => none
              | some m' => some (w, E0, .Vundef, m')
  | [.Vint n] => if n == 0 && !Archi.ptr64 then some (w, E0, .Vundef, m) else none
  | [.Vlong n] => if n == 0 && Archi.ptr64 then some (w, E0, .Vundef, m) else none
  | _ => none


def memcpy_args_ok
    (sz al : Int) (bdst : block) (odst : Int) (bsrc : block) (osrc : Int) : Prop :=
      (al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8)
   ∧ sz ≥ 0 ∧ (al ∣ sz)
   ∧ (sz > 0 → (al ∣ osrc))
   ∧ (sz > 0 → (al ∣ odst))
   ∧ (bsrc ≠ bdst ∨ osrc = odst ∨ osrc + sz ≤ odst ∨ odst + sz ≤ osrc)

-- Lean: the instance that Rocq's `decide (memcpy_args_ok ...)` finds through Decidableplus.
instance (sz al : Int) (bdst : block) (odst : Int) (bsrc : block) (osrc : Int) :
    Decidable (memcpy_args_ok sz al bdst odst bsrc osrc) := by
  unfold memcpy_args_ok; infer_instance

-- Lean: `zdivides` decides `Z.divide` (Events' `extcall_memcpy_sem` is stated with `zdivides`).
private theorem zdivides_iff_dvd' {a b : Int} : zdivides a b = true ↔ (a ∣ b) := by
  simp only [zdivides, zmod, beq_iff_eq]
  exact ⟨Int.dvd_of_fmod_eq_zero, Int.fmod_eq_zero_of_dvd⟩

def do_ef_memcpy (sz al : Int) (w : Determinism.world) (vargs : List val) (m : Mem.mem) :
    Option (Determinism.world × trace × val × Mem.mem) :=
  match vargs with
  | [.Vptr bdst odst, .Vptr bsrc osrc] =>
      if memcpy_args_ok sz al bdst (Ptrofs.unsigned odst) bsrc (Ptrofs.unsigned osrc) then
        match Mem.loadbytes m bsrc (Ptrofs.unsigned osrc) sz with
        | none => none
        | some bytes =>
            match Mem.storebytes m bdst (Ptrofs.unsigned odst) bytes with
            | none => none
            | some m' => some (w, E0, .Vundef, m')
      else none
  | _ => none


def do_ef_annot (E : ExecCtx) (text : String) (targs : List typ) (w : Determinism.world) (vargs : List val) (m : Mem.mem) :
    Option (Determinism.world × trace × val × Mem.mem) :=
  match list_eventval_of_val E vargs targs with
  | none => none
  | some args => some (w, [.Event_annot text args], .Vundef, m)


def do_ef_annot_val (E : ExecCtx) (text : String) (targ : typ) (w : Determinism.world) (vargs : List val) (m : Mem.mem) :
    Option (Determinism.world × trace × val × Mem.mem) :=
  match vargs with
  | [varg] =>
      match eventval_of_val E varg targ with
      | none => none
      | some arg => some (w, [.Event_annot text [arg]], varg, m)
  | _ => none


def do_ef_debug (_kind : positive) (_text : ident) (_targs : List typ)
    (w : Determinism.world) (_vargs : List val) (m : Mem.mem) : Option (Determinism.world × trace × val × Mem.mem) :=
  some (w, E0, .Vundef, m)


def do_builtin_or_external (E : ExecCtx) (name : String) (sg : signature) (w : Determinism.world) (vargs : List val)
    (m : Mem.mem) : Option (Determinism.world × trace × val × Mem.mem) :=
  match Builtins.lookup_builtin_function name sg with
  | some bf => match Builtins.builtin_function_sem bf vargs with
               | some v => some (w, E0, v, m)
               | none => none
  | none => E.do_external_function name sg E.ge w vargs m


def do_external (E : ExecCtx) (ef : external_function) (w : Determinism.world) (vargs : List val) (m : Mem.mem) :
    Option (Determinism.world × trace × val × Mem.mem) :=
  match ef with
  | .EF_external name sg => E.do_external_function name sg E.ge w vargs m
  | .EF_builtin name sg => do_builtin_or_external E name sg w vargs m
  | .EF_runtime name sg => do_builtin_or_external E name sg w vargs m
  | .EF_vload chunk => do_ef_volatile_load E chunk w vargs m
  | .EF_vstore chunk => do_ef_volatile_store E chunk w vargs m
  | .EF_malloc => do_ef_malloc w vargs m
  | .EF_free => do_ef_free w vargs m
  | .EF_memcpy sz al => do_ef_memcpy sz al w vargs m
  | .EF_annot _ text targs => do_ef_annot E text targs w vargs m
  | .EF_annot_val _ text targ => do_ef_annot_val E text targ w vargs m
  | .EF_inline_asm text sg _ => E.do_inline_assembly text sg E.ge w vargs m
  | .EF_debug kind text targs => do_ef_debug kind text targs w vargs m


/-- `do_alloc_size` recognises exactly the `Vptrofs` values; this is the `SIZE`
    assertion inside Coq's `do_ef_external_sound`. -/
private theorem doAllocSize_Vptrofs {v : val} {sz : Ptrofs} :
    do_alloc_size v = some sz → v = Vptrofs sz := by
  intro hs
  cases v <;> simp [do_alloc_size, Archi.ptr64] at hs
  rename_i n
  subst hs
  simp [Vptrofs, Archi.ptr64, Ptrofs.to_int64_of_int64]


/-- The converse, i.e. the `SIZE` assertion inside `do_ef_external_complete`. -/
private theorem Vptrofs_doAllocSize (n : Ptrofs) : do_alloc_size (Vptrofs n) = some n := by
  simp [Vptrofs, do_alloc_size, Archi.ptr64, Ptrofs.of_int64_to_int64]


theorem do_ef_external_sound (E : ExecCtx) (S : ExtSpec)
    (do_external_function_sound : DoExternalFunctionSound E S)
    (do_inline_assembly_sound : DoInlineAssemblySound E S) :
    ∀ (ef : external_function) (w : Determinism.world) (vargs : List val) (m : Mem.mem)
      (w' : Determinism.world) (t : trace) (vres : val) (m' : Mem.mem),
    do_external E ef w vargs m = some (w', t, vres, m') →
    external_call S ef E.ge vargs m t vres m' ∧ Determinism.possible_trace w t w' := by
  intro ef w vargs m w' t vres m'
  intro h
  have BF_EX : ∀ (name : String) (sg : signature),
      do_builtin_or_external E name sg w vargs m = some (w', t, vres, m') →
      Events.builtin_or_external_sem S name sg E.ge vargs m t vres m' ∧ Determinism.possible_trace w t w' := by
    intro name sg hb
    simp only [do_builtin_or_external] at hb
    simp only [Events.builtin_or_external_sem]
    split at hb
    · rename_i bf hlk
      rw [hlk]
      split at hb
      · rename_i v hbs
        cases hb
        exact ⟨.known_builtin_sem_intro _ _ _ hbs, .possible_trace_nil _⟩
      · simp at hb
    · rename_i hlk
      rw [hlk]
      exact do_external_function_sound _ _ _ _ _ _ _ _ _ _ hb
  cases ef with
  | EF_external name sg => exact do_external_function_sound _ _ _ _ _ _ _ _ _ _ h
  | EF_builtin name sg => exact BF_EX name sg h
  | EF_runtime name sg => exact BF_EX name sg h
  | EF_inline_asm txt sg clb => exact do_inline_assembly_sound _ _ _ _ _ _ _ _ _ _ h
  | EF_debug kind txt targs =>
      simp only [do_external, do_ef_debug] at h
      cases h
      exact ⟨.extcall_debug_sem_intro _ _, .possible_trace_nil _⟩
  | EF_vload chunk =>
      simp only [do_external, do_ef_volatile_load] at h
      split at h
      case h_1 =>
        rename_i b ofs
        split at h
        · rename_i w2 t2 v2 hvl
          cases h
          obtain ⟨hv, hpt⟩ := do_volatile_load_sound E w chunk m b ofs _ _ _ hvl
          exact ⟨.volatile_load_sem_intro _ _ _ _ _ hv, hpt⟩
        · simp at h
      all_goals simp at h
  | EF_vstore chunk =>
      simp only [do_external, do_ef_volatile_store] at h
      split at h
      case h_1 =>
        rename_i b ofs v0
        split at h
        · rename_i w2 t2 m2 v2 hvs
          cases h
          obtain ⟨hv, hpt, _⟩ := do_volatile_store_sound E w chunk m b ofs v0 _ _ _ _ hvs
          exact ⟨.volatile_store_sem_intro _ _ _ _ _ _ hv, hpt⟩
        · simp at h
      all_goals simp at h
  | EF_malloc =>
      simp only [do_external, do_ef_malloc] at h
      split at h
      case h_1 =>
        rename_i v0
        split at h
        · simp at h
        · rename_i sz hsz
          rcases hal : Mem.alloc m (-(Memdata.size_chunk Mptr)) (Ptrofs.unsigned sz) with ⟨m1, b1⟩
          rw [hal] at h
          split at h
          · simp at h
          · rename_i m2 hst
            cases h
            have hv := doAllocSize_Vptrofs hsz
            subst hv
            exact ⟨.extcall_malloc_sem_intro _ _ _ _ _ hal hst, .possible_trace_nil _⟩
      all_goals simp at h
  | EF_free =>
      simp only [do_external, do_ef_free] at h
      split at h
      case h_1 =>
        rename_i b lo
        split at h
        · simp at h
        · rename_i vsz hload
          split at h
          · simp at h
          · rename_i sz hsz
            split at h
            · simp at h
            · rename_i m2 hfree
              cases h
              have hv := doAllocSize_Vptrofs hsz
              subst hv
              exact ⟨.extcall_free_sem_ptr _ _ _ _ _ hload hfree, .possible_trace_nil _⟩
      case h_2 =>
        rename_i n
        split at h
        · simp [Archi.ptr64] at *
        · simp at h
      case h_3 =>
        rename_i n
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq, Archi.ptr64] at hcond
          cases h
          have hn : Vlong n = Vnullptr := by
            simp [Vnullptr, Archi.ptr64, hcond.1, Int64.zero, Wrd.zero]
          rw [hn]
          exact ⟨.extcall_free_sem_null _, .possible_trace_nil _⟩
        · simp at h
      all_goals simp at h
  | EF_memcpy sz al =>
      simp only [do_external, do_ef_memcpy] at h
      split at h
      case h_1 =>
        rename_i bdst odst bsrc osrc
        split at h
        · rename_i hok
          obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hok
          split at h
          · simp at h
          · rename_i bytes hlb
            split at h
            · simp at h
            · rename_i m2 hsb
              cases h
              exact ⟨.extcall_memcpy_sem_intro _ _ _ _ _ _ _ q1 q2 (zdivides_iff_dvd'.2 q3)
                      (fun hp => zdivides_iff_dvd'.2 (q4 hp))
                      (fun hp => zdivides_iff_dvd'.2 (q5 hp))
                      q6 hlb hsb, .possible_trace_nil _⟩
        · simp at h
      all_goals simp at h
  | EF_annot kind text targs =>
      simp only [do_external, do_ef_annot] at h
      split at h
      · simp at h
      · rename_i args hargs
        cases h
        exact ⟨.extcall_annot_sem_intro _ _ _ (list_eventval_of_val_sound E _ _ _ hargs),
               possibleTrace_annot⟩
  | EF_annot_val kind text targ =>
      simp only [do_external, do_ef_annot_val] at h
      split at h
      case h_1 =>
        rename_i varg
        split at h
        · simp at h
        · rename_i arg harg
          cases h
          exact ⟨.extcall_annot_val_sem_intro _ _ _ (eventval_of_val_sound E _ _ _ harg),
                 possibleTrace_annot⟩
      all_goals simp at h


theorem do_ef_external_complete (E : ExecCtx) (S : ExtSpec)
    (do_external_function_complete : DoExternalFunctionComplete E S)
    (do_inline_assembly_complete : DoInlineAssemblyComplete E S) :
    ∀ (ef : external_function) (w : Determinism.world) (vargs : List val) (m : Mem.mem)
      (w' : Determinism.world) (t : trace) (vres : val) (m' : Mem.mem),
    external_call S ef E.ge vargs m t vres m' → Determinism.possible_trace w t w' →
    do_external E ef w vargs m = some (w', t, vres, m') := by
  intro ef w vargs m w' t vres m'
  intro h hpt
  have BF_EX : ∀ (name : String) (sg : signature),
      Events.builtin_or_external_sem S name sg E.ge vargs m t vres m' →
      do_builtin_or_external E name sg w vargs m = some (w', t, vres, m') := by
    intro name sg hb
    simp only [Events.builtin_or_external_sem] at hb
    cases hlk : Builtins.lookup_builtin_function name sg with
    | some bf =>
        rw [hlk] at hb
        cases hb
        rename_i hbs
        have hw := possibleTrace_nil_inv hpt
        subst hw
        simp only [do_builtin_or_external, hlk, hbs, E0]
    | none =>
        rw [hlk] at hb
        simp only [do_builtin_or_external, hlk]
        exact do_external_function_complete _ _ _ _ _ _ _ _ _ _ hb hpt
  cases ef with
  | EF_external name sg =>
      simp only [external_call] at h
      exact do_external_function_complete _ _ _ _ _ _ _ _ _ _ h hpt
  | EF_builtin name sg => simp only [external_call] at h; exact BF_EX name sg h
  | EF_runtime name sg => simp only [external_call] at h; exact BF_EX name sg h
  | EF_inline_asm txt sg clb =>
      simp only [external_call] at h
      exact do_inline_assembly_complete _ _ _ _ _ _ _ _ _ _ h hpt
  | EF_debug kind txt targs =>
      simp only [external_call] at h
      cases h
      have hw := possibleTrace_nil_inv hpt; subst hw
      simp [do_external, do_ef_debug, E0]
  | EF_vload chunk =>
      simp only [external_call] at h
      cases h
      rename_i hvl
      simp only [do_external, do_ef_volatile_load,
        do_volatile_load_complete E w chunk m _ _ w' t vres hvl hpt]
  | EF_vstore chunk =>
      simp only [external_call] at h
      cases h
      rename_i hvs
      simp only [do_external, do_ef_volatile_store,
        do_volatile_store_complete E w chunk m _ _ _ w' t m' hvs hpt]
  | EF_malloc =>
      simp only [external_call] at h
      cases h
      rename_i sz m1 b1 hal hst
      have hw := possibleTrace_nil_inv hpt; subst hw
      simp only [do_external, do_ef_malloc, Vptrofs_doAllocSize, hal, hst, E0]
  | EF_free =>
      simp only [external_call] at h
      cases h
      case extcall_free_sem_ptr =>
        rename_i b lo sz hload hfree
        have hw := possibleTrace_nil_inv hpt; subst hw
        simp only [do_external, do_ef_free, hload, Vptrofs_doAllocSize, hfree, E0]
      case extcall_free_sem_null =>
        have hw := possibleTrace_nil_inv hpt; subst hw
        simp [do_external, do_ef_free, Vnullptr, Archi.ptr64, E0, Int64.zero, Wrd.zero]
  | EF_memcpy sz al =>
      simp only [external_call] at h
      cases h
      rename_i bdst odst bsrc osrc bytes q1 q2 q3 q4 q5 q6 hlb hsb
      have hw := possibleTrace_nil_inv hpt; subst hw
      have hok : memcpy_args_ok sz al bdst (Ptrofs.unsigned odst) bsrc (Ptrofs.unsigned osrc) :=
        ⟨q1, q2, zdivides_iff_dvd'.1 q3, fun hp => zdivides_iff_dvd'.1 (q4 hp),
         fun hp => zdivides_iff_dvd'.1 (q5 hp), q6⟩
      simp only [do_external, do_ef_memcpy, if_pos hok, hlb, hsb, E0]
  | EF_annot kind text targs =>
      simp only [external_call] at h
      cases h
      rename_i args hargs
      have hw := possibleEvent_annot_inv (possibleTrace_one_inv hpt); subst hw
      simp only [do_external, do_ef_annot, list_eventval_of_val_complete E _ _ _ hargs]
  | EF_annot_val kind text targ =>
      simp only [external_call] at h
      cases h
      rename_i arg harg
      have hw := possibleEvent_annot_inv (possibleTrace_one_inv hpt); subst hw
      simp only [do_external, do_ef_annot_val, eventval_of_val_complete E _ _ _ harg]


/-! # Reduction of expressions -/

inductive reduction where
  | Lred (rule : String) (l' : expr) (m' : Mem.mem)
  | Rred (rule : String) (r' : expr) (m' : Mem.mem) (t : trace)
  | Callred (rule : String) (fd : fundef) (args : List val) (tyres : type) (m' : Mem.mem)
  | Stuckred


section EXPRS

-- Rocq: Variable e: env.

-- Rocq: Variable w: world.

def sem_cast_arguments : List (val × type) → List type → Mem.mem → Option (List val)
  | [], [], _ => some []
  | (v1, t1) :: vtl, t1' :: tl, m =>
      match sem_cast v1 t1 t1' m with
      | none => none
      | some v => match sem_cast_arguments vtl tl m with
                  | none => none
                  | some vl => some (v :: vl)
  | _, _, _ => none


/-- The result of stepping an expression is a list `ll` of possible reducts.
  Each element of `ll` is a pair of a context and the result of reducing
  inside this context (see type `reduction` above).
  The list `ll` is empty if the expression is fully reduced
   (it's `Eval` for a r-value and `Eloc` for a l-value). -/

abbrev reducts (A : Type) := List ((expr → A) × reduction)


def topred (r : reduction) : reducts expr := [((fun x => x), r)]


def stuck : reducts expr := [((fun x => x), .Stuckred)]


def incontext {A B : Type} (ctx : A → B) (ll : reducts A) : reducts B :=
  ll.map (fun z => ((fun x => ctx (z.1 x)), z.2))


def incontext2 {A1 A2 B : Type} (ctx1 : A1 → B) (ll1 : reducts A1)
    (ctx2 : A2 → B) (ll2 : reducts A2) : reducts B :=
  incontext ctx1 ll1 ++ incontext ctx2 ll2


-- Rocq: Declare Scope reducts_monad_scope.

-- Rocq: Notation "'do' X <- A ; B" := (match A with Some X => B | None => stuck end) (at level 200, X name, A at level 100, B at level 200) : reducts_monad_scope.

-- Rocq: Notation "'do' X , Y <- A ; B" := (match A with Some (X, Y) => B | None => stuck end) (at level 200, X name, Y name, A at level 100, B at level 200) : reducts_monad_scope.

-- Rocq: Notation "'do' X , Y , Z <- A ; B" := (match A with Some (X, Y, Z) => B | None => stuck end) (at level 200, X name, Y name, Z name, A at level 100, B at level 200) : reducts_monad_scope.

-- Rocq: Notation "'do' X , Y , Z , W <- A ; B" := (match A with Some (X, Y, Z, W) => B | None => stuck end) (at level 200, X name, Y name, Z name, W name, A at level 100, B at level 200) : reducts_monad_scope.

-- Rocq: Notation " 'check' A ; B" := (if A then B else stuck) (at level 200, A at level 100, B at level 200) : reducts_monad_scope.

-- Rocq: Local Open Scope reducts_monad_scope.

mutual

def step_expr (E : ExecCtx) (e : env) (w : Determinism.world) (k : kind) (a : expr) (m : Mem.mem) : reducts expr :=
  match k, a with
  | .LV, .Eloc _ _ _ _ => []
  | .LV, .Evar x ty =>
      match e.get x with
      | some (b, ty') =>
          if ty == ty' then topred (.Lred "red_var_local" (.Eloc b Ptrofs.zero .Full ty) m)
          else stuck
      | none =>
          match Genv.find_symbol E.ge.genv_genv x with
          | none => stuck
          | some b => topred (.Lred "red_var_global" (.Eloc b Ptrofs.zero .Full ty) m)
  | .LV, .Ederef r ty =>
      match is_val r with
      | some (.Vptr b ofs, _) => topred (.Lred "red_deref" (.Eloc b ofs .Full ty) m)
      | some _ => stuck
      | none => incontext (fun x => .Ederef x ty) (step_expr E e w .RV r m)
  | .LV, .Efield r f ty =>
      match is_val r with
      | some (.Vptr b ofs, ty') =>
          match ty' with
          | .Tstruct id _ =>
              match E.ge.genv_cenv.get id with
              | none => stuck
              | some co =>
                  match field_offset E.ge.genv_cenv f co.co_members with
                  | .Error _ => stuck
                  | .OK (delta, bf) =>
                      topred (.Lred "red_field_struct"
                                (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty) m)
          | .Tunion id _ =>
              match E.ge.genv_cenv.get id with
              | none => stuck
              | some co =>
                  match union_field_offset E.ge.genv_cenv f co.co_members with
                  | .Error _ => stuck
                  | .OK (delta, bf) =>
                      topred (.Lred "red_field_union"
                                (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty) m)
          | _ => stuck
      | some _ => stuck
      | none => incontext (fun x => .Efield x f ty) (step_expr E e w .RV r m)
  | .RV, .Eval _ _ => []
  | .RV, .Evalof l ty =>
      match is_loc l with
      | some (b, ofs, bf, ty') =>
          if ty == ty' then
            match do_deref_loc E w ty m b ofs bf with
            | none => stuck
            | some (_, t, v) => topred (.Rred "red_rvalof" (.Eval v ty) m t)
          else stuck
      | none => incontext (fun x => .Evalof x ty) (step_expr E e w .LV l m)
  | .RV, .Eaddrof l ty =>
      match is_loc l with
      | some (b, ofs, bf, _) =>
          match bf with
          | .Full => topred (.Rred "red_addrof" (.Eval (.Vptr b ofs) ty) m E0)
          | .Bits _ _ _ _ => stuck
      | none => incontext (fun x => .Eaddrof x ty) (step_expr E e w .LV l m)
  | .RV, .Eunop op r1 ty =>
      match is_val r1 with
      | some (v1, ty1) =>
          match sem_unary_operation op v1 ty1 m with
          | none => stuck
          | some v => topred (.Rred "red_unop" (.Eval v ty) m E0)
      | none => incontext (fun x => .Eunop op x ty) (step_expr E e w .RV r1 m)
  | .RV, .Ebinop op r1 r2 ty =>
      match is_val r1, is_val r2 with
      | some (v1, ty1), some (v2, ty2) =>
          match sem_binary_operation E.ge.genv_cenv op v1 ty1 v2 ty2 m with
          | none => stuck
          | some v => topred (.Rred "red_binop" (.Eval v ty) m E0)
      | _, _ =>
          incontext2 (fun x => .Ebinop op x r2 ty) (step_expr E e w .RV r1 m)
                     (fun x => .Ebinop op r1 x ty) (step_expr E e w .RV r2 m)
  | .RV, .Ecast r1 ty =>
      match is_val r1 with
      | some (v1, ty1) =>
          match sem_cast v1 ty1 ty m with
          | none => stuck
          | some v => topred (.Rred "red_cast" (.Eval v ty) m E0)
      | none => incontext (fun x => .Ecast x ty) (step_expr E e w .RV r1 m)
  | .RV, .Eseqand r1 r2 ty =>
      match is_val r1 with
      | some (v1, ty1) =>
          match bool_val v1 ty1 m with
          | none => stuck
          | some b =>
              if b then topred (.Rred "red_seqand_true" (.Eparen r2 type_bool ty) m E0)
              else topred (.Rred "red_seqand_false" (.Eval (.Vint 0) ty) m E0)
      | none => incontext (fun x => .Eseqand x r2 ty) (step_expr E e w .RV r1 m)
  | .RV, .Eseqor r1 r2 ty =>
      match is_val r1 with
      | some (v1, ty1) =>
          match bool_val v1 ty1 m with
          | none => stuck
          | some b =>
              if b then topred (.Rred "red_seqor_true" (.Eval (.Vint 1) ty) m E0)
              else topred (.Rred "red_seqor_false" (.Eparen r2 type_bool ty) m E0)
      | none => incontext (fun x => .Eseqor x r2 ty) (step_expr E e w .RV r1 m)
  | .RV, .Econdition r1 r2 r3 ty =>
      match is_val r1 with
      | some (v1, ty1) =>
          match bool_val v1 ty1 m with
          | none => stuck
          | some b => topred (.Rred "red_condition" (.Eparen (if b then r2 else r3) ty ty) m E0)
      | none => incontext (fun x => .Econdition x r2 r3 ty) (step_expr E e w .RV r1 m)
  | .RV, .Esizeof ty' ty =>
      topred (.Rred "red_sizeof"
                (.Eval (Vptrofs (Ptrofs.repr (sizeof E.ge.genv_cenv ty'))) ty) m E0)
  | .RV, .Ealignof ty' ty =>
      topred (.Rred "red_alignof"
                (.Eval (Vptrofs (Ptrofs.repr (alignof E.ge.genv_cenv ty'))) ty) m E0)
  | .RV, .Eassign l1 r2 ty =>
      match is_loc l1, is_val r2 with
      | some (b, ofs, bf, ty1), some (v2, ty2) =>
          if ty1 == ty then
            match sem_cast v2 ty2 ty1 m with
            | none => stuck
            | some v =>
                match do_assign_loc E w ty1 m b ofs bf v with
                | none => stuck
                | some (_, t, m', v') => topred (.Rred "red_assign" (.Eval v' ty) m' t)
          else stuck
      | _, _ =>
          incontext2 (fun x => .Eassign x r2 ty) (step_expr E e w .LV l1 m)
                     (fun x => .Eassign l1 x ty) (step_expr E e w .RV r2 m)
  | .RV, .Eassignop op l1 r2 tyres ty =>
      match is_loc l1, is_val r2 with
      | some (b, ofs, bf, ty1), some (v2, ty2) =>
          if ty1 == ty then
            match do_deref_loc E w ty1 m b ofs bf with
            | none => stuck
            | some (_, t, v1) =>
                let r' := Eassign (.Eloc b ofs bf ty1)
                            (.Ebinop op (.Eval v1 ty1) (.Eval v2 ty2) tyres) ty1
                topred (.Rred "red_assignop" r' m t)
          else stuck
      | _, _ =>
          incontext2 (fun x => .Eassignop op x r2 tyres ty) (step_expr E e w .LV l1 m)
                     (fun x => .Eassignop op l1 x tyres ty) (step_expr E e w .RV r2 m)
  | .RV, .Epostincr id l ty =>
      match is_loc l with
      | some (b, ofs, bf, ty1) =>
          if ty1 == ty then
            match do_deref_loc E w ty m b ofs bf with
            | none => stuck
            | some (_, t, v1) =>
                let op := match id with | .Incr => Oadd | .Decr => .Osub
                let r' := Ecomma
                            (.Eassign (.Eloc b ofs bf ty)
                               (.Ebinop op (.Eval v1 ty) (.Eval (.Vint 1) type_int32s)
                                  (incrdecr_type ty)) ty)
                            (.Eval v1 ty) ty
                topred (.Rred "red_postincr" r' m t)
          else stuck
      | none => incontext (fun x => .Epostincr id x ty) (step_expr E e w .LV l m)
  | .RV, .Ecomma r1 r2 ty =>
      match is_val r1 with
      | some _ => if typeof r2 == ty then topred (.Rred "red_comma" r2 m E0) else stuck
      | none => incontext (fun x => .Ecomma x r2 ty) (step_expr E e w .RV r1 m)
  | .RV, .Eparen r1 tycast ty =>
      match is_val r1 with
      | some (v1, ty1) =>
          match sem_cast v1 ty1 tycast m with
          | none => stuck
          | some v => topred (.Rred "red_paren" (.Eval v ty) m E0)
      | none => incontext (fun x => .Eparen x tycast ty) (step_expr E e w .RV r1 m)
  | .RV, .Ecall r1 rargs ty =>
      match is_val r1, is_val_list rargs with
      | some (vf, tyf), some vtl =>
          match classify_fun tyf with
          | .fun_case_f tyargs tyres cconv =>
              match Genv.find_funct E.ge.genv_genv vf with
              | none => stuck
              | some fd =>
                  match sem_cast_arguments vtl tyargs m with
                  | none => stuck
                  | some vargs =>
                      if type_of_fundef fd == Tfunction tyargs tyres cconv then
                        topred (.Callred "red_call" fd vargs ty m)
                      else stuck
          | .fun_default => stuck
      | _, _ =>
          incontext2 (fun x => .Ecall x rargs ty) (step_expr E e w .RV r1 m)
                     (fun x => .Ecall r1 x ty) (step_exprlist E e w rargs m)
  | .RV, .Ebuiltin ef tyargs rargs ty =>
      match is_val_list rargs with
      | some vtl =>
          match sem_cast_arguments vtl tyargs m with
          | none => stuck
          | some vargs =>
              match do_external E ef w vargs m with
              | none => stuck
              | some (_, t, v, m') => topred (.Rred "red_builtin" (.Eval v ty) m' t)
      | none => incontext (fun x => .Ebuiltin ef tyargs x ty) (step_exprlist E e w rargs m)
  | _, _ => stuck

def step_exprlist (E : ExecCtx) (e : env) (w : Determinism.world) (rl : exprlist) (m : Mem.mem) : reducts exprlist :=
  match rl with
  | .Enil => []
  | .Econs r1 rs =>
      incontext2 (fun x => .Econs x rs) (step_expr E e w .RV r1 m)
                 (fun x => .Econs r1 x) (step_exprlist E e w rs m)

end

/-- Technical properties on safe expressions. -/

inductive imm_safe_t (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    kind → expr → Mem.mem → Prop where
  | imm_safe_t_val (v : val) (ty : type) (m : Mem.mem) : imm_safe_t S E e w .RV (.Eval v ty) m
  | imm_safe_t_loc (b : block) (ofs : Ptrofs) (ty : type) (bf : bitfield) (m : Mem.mem) :
      imm_safe_t S E e w .LV (.Eloc b ofs bf ty) m
  | imm_safe_t_lred (to : kind) (C : expr → expr) (l : expr) (m : Mem.mem) (l' : expr) (m' : Mem.mem) :
      lred E.ge e l m l' m' → context .LV to C → imm_safe_t S E e w to (C l) m
  | imm_safe_t_rred (to : kind) (C : expr → expr) (r : expr) (m : Mem.mem) (t : trace)
      (r' : expr) (m' : Mem.mem) (w' : Determinism.world) :
      rred E.ge S r m t r' m' → Determinism.possible_trace w t w' → context .RV to C →
      imm_safe_t S E e w to (C r) m
  | imm_safe_t_callred (to : kind) (C : expr → expr) (r : expr) (m : Mem.mem) (fd : fundef)
      (args : List val) (ty : type) :
      callred E.ge r m fd args ty → context .RV to C → imm_safe_t S E e w to (C r) m


theorem imm_safe_t_imm_safe (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (k : kind) (a : expr) (m : Mem.mem),
    imm_safe_t S E e w k a m → imm_safe E.ge e S k a m := by
  intro k a m
  intro h
  induction h with
  | imm_safe_t_val v ty m => exact .imm_safe_val v ty m
  | imm_safe_t_loc b ofs ty bf m => exact .imm_safe_loc b ofs bf ty m
  | imm_safe_t_lred to C l m l' m' hl hc => exact .imm_safe_lred to C l m l' m' hl hc
  | imm_safe_t_rred to C r m t r' m' w' hr _ hc => exact .imm_safe_rred to C r m t r' m' hr hc
  | imm_safe_t_callred to C r m fd args ty hcr hc =>
      exact .imm_safe_callred to C r m fd args ty hcr hc


def exprlist_all_values : exprlist → Prop
  | .Enil => True
  | .Econs (.Eval _ _) rl' => exprlist_all_values rl'
  | .Econs _ _ => False


def invert_expr_prop (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) (a : expr) (m : Mem.mem) :
    Prop :=
  match a with
  | .Eloc _ _ _ _ => False
  | .Evar x ty =>
      ∃ b, e.get x = some (b, ty) ∨ (e.get x = none ∧ Genv.find_symbol E.ge.genv_genv x = some b)
  | .Ederef (.Eval v _) _ => ∃ b ofs, v = .Vptr b ofs
  | .Eaddrof (.Eloc _ _ bf _) _ => bf = .Full
  | .Efield (.Eval v ty1) f _ =>
      ∃ b ofs, v = .Vptr b ofs ∧
        (match ty1 with
         | .Tstruct id _ => ∃ co delta bf, E.ge.genv_cenv.get id = some co ∧
             field_offset E.ge.genv_cenv f co.co_members = .OK (delta, bf)
         | .Tunion id _ => ∃ co delta bf, E.ge.genv_cenv.get id = some co ∧
             union_field_offset E.ge.genv_cenv f co.co_members = .OK (delta, bf)
         | _ => False)
  | .Eval _ _ => False
  | .Evalof (.Eloc b ofs bf ty') ty =>
      ty' = ty ∧ ∃ t v w', deref_loc E.ge ty m b ofs bf t v ∧ Determinism.possible_trace w t w'
  | .Eunop op (.Eval v1 ty1) _ => ∃ v, sem_unary_operation op v1 ty1 m = some v
  | .Ebinop op (.Eval v1 ty1) (.Eval v2 ty2) _ =>
      ∃ v, sem_binary_operation E.ge.genv_cenv op v1 ty1 v2 ty2 m = some v
  | .Ecast (.Eval v1 ty1) ty => ∃ v, sem_cast v1 ty1 ty m = some v
  | .Eseqand (.Eval v1 ty1) _ _ => ∃ b, bool_val v1 ty1 m = some b
  | .Eseqor (.Eval v1 ty1) _ _ => ∃ b, bool_val v1 ty1 m = some b
  | .Econdition (.Eval v1 ty1) _ _ _ => ∃ b, bool_val v1 ty1 m = some b
  | .Eassign (.Eloc b ofs bf ty1) (.Eval v2 ty2) ty =>
      ∃ v m' v' t w', ty = ty1 ∧ sem_cast v2 ty2 ty1 m = some v ∧
        assign_loc E.ge ty1 m b ofs bf v t m' v' ∧ Determinism.possible_trace w t w'
  | .Eassignop _ (.Eloc b ofs bf ty1) (.Eval _ _) _ ty =>
      ∃ t v1 w', ty = ty1 ∧ deref_loc E.ge ty1 m b ofs bf t v1 ∧ Determinism.possible_trace w t w'
  | .Epostincr _ (.Eloc b ofs bf ty1) ty =>
      ∃ t v1 w', ty = ty1 ∧ deref_loc E.ge ty m b ofs bf t v1 ∧ Determinism.possible_trace w t w'
  | .Ecomma (.Eval _ _) r2 ty => r2.typeof = ty
  | .Eparen (.Eval v1 ty1) tycast _ => ∃ v, sem_cast v1 ty1 tycast m = some v
  | .Ecall (.Eval vf tyf) rargs _ =>
      exprlist_all_values rargs →
      ∃ tyargs tyres cconv fd vl,
        classify_fun tyf = .fun_case_f tyargs tyres cconv ∧
        Genv.find_funct E.ge.genv_genv vf = some fd ∧
        cast_arguments m rargs tyargs vl ∧
        type_of_fundef fd = .Tfunction tyargs tyres cconv
  | .Ebuiltin ef tyargs rargs _ =>
      exprlist_all_values rargs →
      ∃ vargs t vres m' w',
        cast_arguments m rargs tyargs vargs ∧
        external_call S ef E.ge vargs m t vres m' ∧
        Determinism.possible_trace w t w'
  | _ => True


theorem lred_invert (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (l : expr) (m : Mem.mem) (l' : expr) (m' : Mem.mem),
    lred E.ge e l m l' m' → invert_expr_prop S E e w l m := by
  intro l m l' m'
  intro h
  cases h
  case red_var_local => rename_i x ty b hg; exact ⟨b, Or.inl hg⟩
  case red_var_global => rename_i x ty b h1 h2; exact ⟨b, Or.inr ⟨h1, h2⟩⟩
  case red_deref => rename_i b ofs ty1 ty; exact ⟨b, ofs, rfl⟩
  case red_field_struct =>
      rename_i b ofs id co a f ty delta bf h1 h2
      exact ⟨b, ofs, rfl, co, delta, bf, h1, h2⟩
  case red_field_union =>
      rename_i b ofs id co a f ty delta bf h1 h2
      exact ⟨b, ofs, rfl, co, delta, bf, h1, h2⟩


theorem rred_invert (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (w' : Determinism.world) (r : expr) (m : Mem.mem) (t : trace) (r' : expr) (m' : Mem.mem),
    rred E.ge S r m t r' m' → Determinism.possible_trace w t w' → invert_expr_prop S E e w r m := by
  intro w' r m t r' m'
  intro h hpt
  cases h <;>
    first
      | trivial
      | assumption
      | exact ⟨_, by assumption⟩
      | exact ⟨rfl, _, _, _, by assumption, hpt⟩
      | exact ⟨_, _, _, rfl, by assumption, hpt⟩
      | exact ⟨_, _, _, _, _, rfl, by assumption, by assumption, hpt⟩
      | exact fun _ => ⟨_, _, _, _, _, by assumption, by assumption, hpt⟩


theorem callred_invert (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (r : expr) (fd : fundef) (args : List val) (ty : type) (m : Mem.mem),
    callred E.ge r m fd args ty → invert_expr_prop S E e w r m := by
  intro r fd args ty m
  intro h
  cases h
  rename_i vf tyf tyargs tyres cconv el h1 h2 h3 h4
  exact fun _ => ⟨tyargs, tyres, cconv, fd, args, h1, h2, h4, h3⟩


-- Rocq: Scheme context_ind2 := Minimality for context Sort Prop with contextlist_ind2 := Minimality for contextlist Sort Prop.

-- Rocq: Combined Scheme context_contextlist_ind from context_ind2, contextlist_ind2.
/-! Lean: the minimality schemes are theorems derived from the recursor `context.rec`;
`context_contextlist_ind` is their conjunction. -/
section SCHEMES

open CompCert.Ctypes CompCert.Csyntax CompCert.Csem

variable (P : kind → kind → (expr → expr) → Prop) (P0 : kind → (expr → exprlist) → Prop)
variable (h_top : ∀ k, P k k (fun x => x))
variable (h_deref : ∀ k C ty, context k RV C → P k RV C → P k LV (fun x => Ederef (C x) ty))
variable (h_field : ∀ k C f ty, context k RV C → P k RV C → P k LV (fun x => Efield (C x) f ty))
variable (h_rvalof : ∀ k C ty, context k LV C → P k LV C → P k RV (fun x => Evalof (C x) ty))
variable (h_addrof : ∀ k C ty, context k LV C → P k LV C → P k RV (fun x => Eaddrof (C x) ty))
variable (h_unop : ∀ k C op ty, context k RV C → P k RV C → P k RV (fun x => Eunop op (C x) ty))
variable (h_binop_left : ∀ k C op e2 ty, context k RV C → P k RV C → P k RV (fun x => Ebinop op (C x) e2 ty))
variable (h_binop_right : ∀ k C op e1 ty, context k RV C → P k RV C → P k RV (fun x => Ebinop op e1 (C x) ty))
variable (h_cast : ∀ k C ty, context k RV C → P k RV C → P k RV (fun x => Ecast (C x) ty))
variable (h_seqand : ∀ k C r2 ty, context k RV C → P k RV C → P k RV (fun x => Eseqand (C x) r2 ty))
variable (h_seqor : ∀ k C r2 ty, context k RV C → P k RV C → P k RV (fun x => Eseqor (C x) r2 ty))
variable (h_condition : ∀ k C r2 r3 ty, context k RV C → P k RV C → P k RV (fun x => Econdition (C x) r2 r3 ty))
variable (h_assign_left : ∀ k C e2 ty, context k LV C → P k LV C → P k RV (fun x => Eassign (C x) e2 ty))
variable (h_assign_right : ∀ k C e1 ty, context k RV C → P k RV C → P k RV (fun x => Eassign e1 (C x) ty))
variable (h_assignop_left : ∀ k C op e2 tyres ty, context k LV C → P k LV C → P k RV (fun x => Eassignop op (C x) e2 tyres ty))
variable (h_assignop_right : ∀ k C op e1 tyres ty, context k RV C → P k RV C → P k RV (fun x => Eassignop op e1 (C x) tyres ty))
variable (h_postincr : ∀ k C id ty, context k LV C → P k LV C → P k RV (fun x => Epostincr id (C x) ty))
variable (h_call_left : ∀ k C el ty, context k RV C → P k RV C → P k RV (fun x => Ecall (C x) el ty))
variable (h_call_right : ∀ k C e1 ty, contextlist k C → P0 k C → P k RV (fun x => Ecall e1 (C x) ty))
variable (h_builtin : ∀ k C ef tyargs ty, contextlist k C → P0 k C → P k RV (fun x => Ebuiltin ef tyargs (C x) ty))
variable (h_comma : ∀ k C e2 ty, context k RV C → P k RV C → P k RV (fun x => Ecomma (C x) e2 ty))
variable (h_paren : ∀ k C tycast ty, context k RV C → P k RV C → P k RV (fun x => Eparen (C x) tycast ty))
variable (h_list_head : ∀ k C el, context k RV C → P k RV C → P0 k (fun x => Econs (C x) el))
variable (h_list_tail : ∀ k C e1, contextlist k C → P0 k C → P0 k (fun x => Econs e1 (C x)))

include h_top h_deref h_field h_rvalof h_addrof h_unop h_binop_left h_binop_right h_cast h_seqand
  h_seqor h_condition h_assign_left h_assign_right h_assignop_left h_assignop_right h_postincr
  h_call_left h_call_right h_builtin h_comma h_paren h_list_head h_list_tail in
theorem context_ind2 : ∀ k1 k2 C, context k1 k2 C → P k1 k2 C := by
  intro k1 k2 C h
  induction h using context.rec (motive_2 := fun C _ => P0 k1 C) with
  | ctx_top => exact h_top k1
  | ctx_deref C ty h ih => exact h_deref k1 C ty h ih
  | ctx_field C f ty h ih => exact h_field k1 C f ty h ih
  | ctx_rvalof C ty h ih => exact h_rvalof k1 C ty h ih
  | ctx_addrof C ty h ih => exact h_addrof k1 C ty h ih
  | ctx_unop C op ty h ih => exact h_unop k1 C op ty h ih
  | ctx_binop_left C op e2 ty h ih => exact h_binop_left k1 C op e2 ty h ih
  | ctx_binop_right C op e1 ty h ih => exact h_binop_right k1 C op e1 ty h ih
  | ctx_cast C ty h ih => exact h_cast k1 C ty h ih
  | ctx_seqand C r2 ty h ih => exact h_seqand k1 C r2 ty h ih
  | ctx_seqor C r2 ty h ih => exact h_seqor k1 C r2 ty h ih
  | ctx_condition C r2 r3 ty h ih => exact h_condition k1 C r2 r3 ty h ih
  | ctx_assign_left C e2 ty h ih => exact h_assign_left k1 C e2 ty h ih
  | ctx_assign_right C e1 ty h ih => exact h_assign_right k1 C e1 ty h ih
  | ctx_assignop_left C op e2 tyres ty h ih => exact h_assignop_left k1 C op e2 tyres ty h ih
  | ctx_assignop_right C op e1 tyres ty h ih => exact h_assignop_right k1 C op e1 tyres ty h ih
  | ctx_postincr C id ty h ih => exact h_postincr k1 C id ty h ih
  | ctx_call_left C el ty h ih => exact h_call_left k1 C el ty h ih
  | ctx_call_right C e1 ty h ih => exact h_call_right k1 C e1 ty h ih
  | ctx_builtin C ef tyargs ty h ih => exact h_builtin k1 C ef tyargs ty h ih
  | ctx_comma C e2 ty h ih => exact h_comma k1 C e2 ty h ih
  | ctx_paren C tycast ty h ih => exact h_paren k1 C tycast ty h ih
  | ctx_list_head C el h ih => exact h_list_head k1 C el h ih
  | ctx_list_tail C e1 h ih => exact h_list_tail k1 C e1 h ih

include h_top h_deref h_field h_rvalof h_addrof h_unop h_binop_left h_binop_right h_cast h_seqand
  h_seqor h_condition h_assign_left h_assign_right h_assignop_left h_assignop_right h_postincr
  h_call_left h_call_right h_builtin h_comma h_paren h_list_head h_list_tail in
theorem contextlist_ind2 : ∀ k C, contextlist k C → P0 k C := by
  intro k C h
  induction h using contextlist.rec (motive_1 := fun k2 C _ => P k k2 C) with
  | ctx_top => exact h_top k
  | ctx_deref C ty h ih => exact h_deref k C ty h ih
  | ctx_field C f ty h ih => exact h_field k C f ty h ih
  | ctx_rvalof C ty h ih => exact h_rvalof k C ty h ih
  | ctx_addrof C ty h ih => exact h_addrof k C ty h ih
  | ctx_unop C op ty h ih => exact h_unop k C op ty h ih
  | ctx_binop_left C op e2 ty h ih => exact h_binop_left k C op e2 ty h ih
  | ctx_binop_right C op e1 ty h ih => exact h_binop_right k C op e1 ty h ih
  | ctx_cast C ty h ih => exact h_cast k C ty h ih
  | ctx_seqand C r2 ty h ih => exact h_seqand k C r2 ty h ih
  | ctx_seqor C r2 ty h ih => exact h_seqor k C r2 ty h ih
  | ctx_condition C r2 r3 ty h ih => exact h_condition k C r2 r3 ty h ih
  | ctx_assign_left C e2 ty h ih => exact h_assign_left k C e2 ty h ih
  | ctx_assign_right C e1 ty h ih => exact h_assign_right k C e1 ty h ih
  | ctx_assignop_left C op e2 tyres ty h ih => exact h_assignop_left k C op e2 tyres ty h ih
  | ctx_assignop_right C op e1 tyres ty h ih => exact h_assignop_right k C op e1 tyres ty h ih
  | ctx_postincr C id ty h ih => exact h_postincr k C id ty h ih
  | ctx_call_left C el ty h ih => exact h_call_left k C el ty h ih
  | ctx_call_right C e1 ty h ih => exact h_call_right k C e1 ty h ih
  | ctx_builtin C ef tyargs ty h ih => exact h_builtin k C ef tyargs ty h ih
  | ctx_comma C e2 ty h ih => exact h_comma k C e2 ty h ih
  | ctx_paren C tycast ty h ih => exact h_paren k C tycast ty h ih
  | ctx_list_head C el h ih => exact h_list_head k C el h ih
  | ctx_list_tail C e1 h ih => exact h_list_tail k C e1 h ih

include h_top h_deref h_field h_rvalof h_addrof h_unop h_binop_left h_binop_right h_cast h_seqand
  h_seqor h_condition h_assign_left h_assign_right h_assignop_left h_assignop_right h_postincr
  h_call_left h_call_right h_builtin h_comma h_paren h_list_head h_list_tail in
theorem context_contextlist_ind :
    (∀ k1 k2 C, context k1 k2 C → P k1 k2 C) ∧ (∀ k C, contextlist k C → P0 k C) :=
  ⟨context_ind2 P P0 h_top h_deref h_field h_rvalof h_addrof h_unop h_binop_left h_binop_right h_cast h_seqand h_seqor h_condition h_assign_left h_assign_right h_assignop_left h_assignop_right h_postincr h_call_left h_call_right h_builtin h_comma h_paren h_list_head h_list_tail,
   contextlist_ind2 P P0 h_top h_deref h_field h_rvalof h_addrof h_unop h_binop_left h_binop_right h_cast h_seqand h_seqor h_condition h_assign_left h_assign_right h_assignop_left h_assignop_right h_postincr h_call_left h_call_right h_builtin h_comma h_paren h_list_head h_list_tail⟩

end SCHEMES

/-- The workhorse of `invert_expr_context`: `invert_expr_prop` of the hole
    transports to the whole context, because in every context the hole either
    lands in a position `invert_expr_prop` does not constrain (giving `True`) or
    is a value/location, which `invert_expr_prop` rules out outright. -/
local macro "ictx" C:ident ih:ident : tactic => `(tactic| (
  intro a m hinv
  have h2 := $ih:ident a m hinv
  simp only []
  cases hx : $C:ident a <;> rw [hx] at h2 <;> first | trivial | exact h2.elim))

/-- Same, for the contexts whose left operand must also be inspected. -/
local macro "ictxr" C:ident e1:ident ih:ident : tactic => `(tactic| (
  intro a m hinv
  have h2 := $ih:ident a m hinv
  simp only []
  cases $e1:ident <;> cases hx : $C:ident a <;> rw [hx] at h2 <;>
    first | trivial | exact h2.elim))

set_option maxHeartbeats 4000000 in
/-- The `context` half of `Cexec.v`'s `invert_expr_context`. -/
private theorem invert_expr_context_1 (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (frm to : kind) (C : expr → expr), context frm to C →
      ∀ (a : expr) (m : Mem.mem), invert_expr_prop S E e w a m → invert_expr_prop S E e w (C a) m := by
  intro frm to C h
  induction h using context.rec
    (motive_2 := fun (C : expr → exprlist) (_ : contextlist frm C) =>
      ∀ (a : expr) (m : Mem.mem), invert_expr_prop S E e w a m → ¬ exprlist_all_values (C a)) with
  | ctx_top => exact fun a m h => h
  | ctx_deref C ty hc ih => ictx C ih
  | ctx_field C f ty hc ih => ictx C ih
  | ctx_rvalof C ty hc ih => ictx C ih
  | ctx_addrof C ty hc ih => ictx C ih
  | ctx_unop C op ty hc ih => ictx C ih
  | ctx_binop_left C op e2 ty hc ih => ictx C ih
  | ctx_binop_right C op e1 ty hc ih => ictxr C e1 ih
  | ctx_cast C ty hc ih => ictx C ih
  | ctx_seqand C r2 ty hc ih => ictx C ih
  | ctx_seqor C r2 ty hc ih => ictx C ih
  | ctx_condition C r2 r3 ty hc ih => ictx C ih
  | ctx_assign_left C e2 ty hc ih => ictx C ih
  | ctx_assign_right C e1 ty hc ih => ictxr C e1 ih
  | ctx_assignop_left C op e2 tyres ty hc ih => ictx C ih
  | ctx_assignop_right C op e1 tyres ty hc ih => ictxr C e1 ih
  | ctx_postincr C id ty hc ih => ictx C ih
  | ctx_call_left C el ty hc ih => ictx C ih
  | ctx_call_right C e1 ty hc ih =>
      intro a m hinv
      have h2 := ih a m hinv
      simp only []
      cases e1 <;> first | trivial | (intro hall; exact absurd hall h2)
  | ctx_builtin C ef tyargs ty hc ih =>
      intro a m hinv
      have h2 := ih a m hinv
      intro hall; exact absurd hall h2
  | ctx_comma C e2 ty hc ih => ictx C ih
  | ctx_paren C tycast ty hc ih => ictx C ih
  | ctx_list_head C el hc ih =>
      rename_i a0 m0 hinv
      have h2 := ih a0 m0 hinv
      simp only []
      intro hall
      cases hx : C a0 <;> rw [hx] at h2 hall <;> first | exact hall | exact h2.elim
  | ctx_list_tail C e1 hc ih =>
      rename_i a0 m0 hinv
      have h2 := ih a0 m0 hinv
      simp only []
      intro hall
      cases e1 <;> first | exact hall | exact h2 hall


/-- The `contextlist` half of `Cexec.v`'s `invert_expr_context`. -/
private theorem invert_expr_context_2 (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (frm : kind) (C : expr → exprlist), contextlist frm C →
      ∀ (a : expr) (m : Mem.mem), invert_expr_prop S E e w a m → ¬ exprlist_all_values (C a) := by
  intro frm C h
  induction h using contextlist.rec
    (motive_1 := fun (_ : kind) (_ : expr → expr) (_ : context frm _ _) => True)
  case ctx_list_head C el hc ih =>
      intro a0 m0 hinv
      have h2 := invert_expr_context_1 S E e w frm .RV C hc a0 m0 hinv
      simp only []
      intro hall
      cases hx : C a0 <;> rw [hx] at h2 hall <;> first | exact hall | exact h2.elim
  case ctx_list_tail C e1 hc ih =>
      intro a0 m0 hinv
      have h2 := ih a0 m0 hinv
      simp only []
      intro hall
      cases e1 <;> first | exact hall | exact h2 hall
  all_goals trivial


theorem invert_expr_context (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    (∀ (frm to : kind) (C : expr → expr), context frm to C →
      ∀ (a : expr) (m : Mem.mem), invert_expr_prop S E e w a m → invert_expr_prop S E e w (C a) m) ∧
    (∀ (frm : kind) (C : expr → exprlist), contextlist frm C →
      ∀ (a : expr) (m : Mem.mem), invert_expr_prop S E e w a m → ¬ exprlist_all_values (C a)) := by
  exact ⟨invert_expr_context_1 S E e w, invert_expr_context_2 S E e w⟩


theorem imm_safe_t_inv (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (k : kind) (a : expr) (m : Mem.mem),
    imm_safe_t S E e w k a m →
    (match a with
     | .Eloc _ _ _ _ => True
     | .Eval _ _ => True
     | _ => invert_expr_prop S E e w a m) := by
  intro k a m
  intro h
  cases h
  case imm_safe_t_val => trivial
  case imm_safe_t_loc => trivial
  case imm_safe_t_lred =>
      rename_i C l l' m' h1 h2
      have hA := invert_expr_context_1 S E e w .LV k C (by assumption) l m
                   (lred_invert S E e w l m l' m' (by assumption))
      cases hx : C l <;> rw [hx] at hA <;> first | trivial | exact hA
  case imm_safe_t_rred =>
      rename_i C r t r' m' w2 h1 h2 h3
      have hA := invert_expr_context_1 S E e w .RV k C (by assumption) r m
                   (rred_invert S E e w w2 r m t r' m' (by assumption) (by assumption))
      cases hx : C r <;> rw [hx] at hA <;> first | trivial | exact hA
  case imm_safe_t_callred =>
      rename_i C r fd args ty h1 h2
      have hA := invert_expr_context_1 S E e w .RV k C (by assumption) r m
                   (callred_invert S E e w r fd args ty m (by assumption))
      cases hx : C r <;> rw [hx] at hA <;> first | trivial | exact hA


/-- Soundness: if `step_expr` returns `Some ll`, then every element
  of `ll` is a reduct. -/

theorem context_compose :
    ∀ (k2 k3 : kind) (C2 : expr → expr), context k2 k3 C2 →
    ∀ (k1 : kind) (C1 : expr → expr), context k1 k2 C1 →
    context k1 k3 (fun x => C2 (C1 x)) :=
  Cstrategy.context_compose

theorem contextlist_compose :
    ∀ (k2 : kind) (C2 : expr → exprlist), contextlist k2 C2 →
    ∀ (k1 : kind) (C1 : expr → expr), context k1 k2 C1 →
    contextlist k1 (fun x => C2 (C1 x)) :=
  Cstrategy.contextlist_compose

-- Rocq: Local Hint Resolve context_compose contextlist_compose : core.

def reduction_ok (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world)
    (k : kind) (a : expr) (m : Mem.mem) (rd : reduction) : Prop :=
  match k, rd with
  | .LV, .Lred _ l' m' => lred E.ge e a m l' m'
  | .RV, .Rred _ r' m' t => rred E.ge S a m t r' m' ∧ ∃ w', Determinism.possible_trace w t w'
  | .RV, .Callred _ fd args tyres m' => callred E.ge a m fd args tyres ∧ m' = m
  | .LV, .Stuckred => ¬ imm_safe_t S E e w k a m
  | .RV, .Stuckred => ¬ imm_safe_t S E e w k a m
  | _, _ => False


def reducts_ok (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world)
    (k : kind) (a : expr) (m : Mem.mem) (ll : reducts expr) : Prop :=
  (∀ (C : expr → expr) (rd : reduction), (C, rd) ∈ ll →
     ∃ a' k', context k' k C ∧ a = C a' ∧ reduction_ok S E e w k' a' m rd) ∧
  (ll = [] → match k with | .LV => is_loc a ≠ none | .RV => is_val a ≠ none)


def list_reducts_ok (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world)
    (al : exprlist) (m : Mem.mem) (ll : reducts exprlist) : Prop :=
  (∀ (C : expr → exprlist) (rd : reduction), (C, rd) ∈ ll →
     ∃ a' k', contextlist k' C ∧ al = C a' ∧ reduction_ok S E e w k' a' m rd) ∧
  (ll = [] → is_val_list al ≠ none)


-- Rocq: Ltac monadInv := match goal with | [ H: match ?x with Some _ => _ | None => None end = Some ?y |- _ ] => destruct x eqn:?; [monadInv|discriminate] | [ H: match ?x with left _ => _ | right _ => None end = Some ?y |- _ ] => destruct x; [monadInv|discriminate] | _ => idtac end.

-- Lean: `is_val_list` on a cons as one match on the pair (the previous port's body).
private theorem is_val_list_cons (a1 : expr) (al : exprlist) :
    is_val_list (.Econs a1 al) =
      match is_val a1, is_val_list al with
      | some vt1, some vtl => some (vt1 :: vtl)
      | _, _ => none := by
  simp only [is_val_list]; cases is_val a1 <;> cases is_val_list al <;> rfl

theorem sem_cast_arguments_sound :
    ∀ (m : Mem.mem) (rargs : exprlist) (vtl : List (val × type)) (tyargs : List type)
      (vargs : List val),
    is_val_list rargs = some vtl →
    sem_cast_arguments vtl tyargs m = some vargs →
    cast_arguments m rargs tyargs vargs
  | m, .Enil, vtl, tyargs, vargs, h1, h2 => by
      simp only [is_val_list] at h1
      cases h1
      cases tyargs with
      | nil => simp only [sem_cast_arguments] at h2; cases h2; exact .cast_args_nil
      | cons _ _ => simp [sem_cast_arguments] at h2
  | m, .Econs r1 rs, vtl, tyargs, vargs, h1, h2 => by
      rw [is_val_list_cons] at h1
      split at h1
      case h_1 =>
        rename_i vt1 vtl' hv1 hvl
        cases h1
        obtain ⟨v1, t1⟩ := vt1
        cases tyargs with
        | nil => simp [sem_cast_arguments] at h2
        | cons t1' tl =>
            simp only [sem_cast_arguments] at h2
            split at h2
            · simp at h2
            · rename_i vc hcast
              split at h2
              · simp at h2
              · rename_i vl hrec
                cases h2
                rw [is_val_inv _ _ _ hv1]
                exact .cast_args_cons v1 t1 rs t1' tl vc vl hcast
                        (sem_cast_arguments_sound m rs vtl' tl vl hvl hrec)
      all_goals simp at h1


theorem sem_cast_arguments_complete :
    ∀ (m : Mem.mem) (al : exprlist) (tyl : List type) (vl : List val),
    cast_arguments m al tyl vl →
    ∃ vtl, is_val_list al = some vtl ∧ sem_cast_arguments vtl tyl m = some vl := by
  intro m al tyl vl
  intro h
  induction h with
  | cast_args_nil => exact ⟨[], rfl, rfl⟩
  | cast_args_cons v ty el targ1 targs v1 vl hcast _ ih =>
      obtain ⟨vtl, hA, hB⟩ := ih
      exact ⟨(v, ty) :: vtl, by simp [is_val_list, is_val, hA],
             by simp [sem_cast_arguments, hcast, hB]⟩


theorem topred_ok (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (k : kind) (a : expr) (m : Mem.mem) (rd : reduction),
    reduction_ok S E e w k a m rd → reducts_ok S E e w k a m (topred rd) := by
  intro k a m rd
  intro h
  refine ⟨?_, ?_⟩
  · intro C rd' hm
    simp only [topred, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨e1, e2⟩ := hm
    subst e1; subst e2
    exact ⟨a, k, .ctx_top k, rfl, h⟩
  · intro he; simp [topred] at he


theorem stuck_ok (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (k : kind) (a : expr) (m : Mem.mem),
    ¬ imm_safe_t S E e w k a m → reducts_ok S E e w k a m stuck := by
  intro k a m
  intro h
  refine ⟨?_, ?_⟩
  · intro C rd' hm
    simp only [stuck, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨e1, e2⟩ := hm
    subst e1; subst e2
    refine ⟨a, k, .ctx_top k, rfl, ?_⟩
    cases k <;> exact h
  · intro he; simp [stuck] at he


theorem wrong_kind_ok (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (k : kind) (a : expr) (m : Mem.mem),
    k ≠ Cstrategy.expr_kind a → reducts_ok S E e w k a m stuck := by
  intro k a m
  intro h
  apply stuck_ok
  intro hs
  exact h (Cstrategy.imm_safe_kind E.ge S e k a m (imm_safe_t_imm_safe S E e w k a m hs)).symm


theorem not_invert_ok (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (k : kind) (a : expr) (m : Mem.mem),
    (match a with
     | .Eloc _ _ _ _ => False
     | .Eval _ _ => False
     | _ => invert_expr_prop S E e w a m → False) →
    reducts_ok S E e w k a m stuck := by
  intro k a m
  intro h
  apply stuck_ok
  intro hs
  have h1 := imm_safe_t_inv S E e w k a m hs
  cases a <;> first | exact h | exact h h1


theorem incontext_ok (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (k : kind) (a : expr) (m : Mem.mem) (C : expr → expr) (res : reducts expr) (k' : kind)
      (a' : expr),
    reducts_ok S E e w k' a' m res → a = C a' → context k' k C →
    (match k' with | .LV => is_loc a' = none | .RV => is_val a' = none) →
    reducts_ok S E e w k a m (incontext C res) := by
  intro k a m C res k' a'
  rintro ⟨h1, h2⟩ heq hctx hnv
  refine ⟨?_, ?_⟩
  · intro C0 rd hm
    obtain ⟨⟨C1, rd1⟩, hin, hEq⟩ := List.mem_map.mp hm
    cases hEq
    obtain ⟨a'', k'', hU, hV, hW⟩ := h1 C1 rd1 hin
    exact ⟨a'', k'', context_compose _ _ _ hctx _ _ hU, by rw [heq, hV], hW⟩
  · intro hnil
    have hres : res = [] := by
      cases res with
      | nil => rfl
      | cons x xs => simp [incontext] at hnil
    subst hres
    have h3 := h2 rfl
    cases k' <;> exact absurd hnv h3


theorem incontext2_ok (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (k : kind) (a : expr) (m : Mem.mem) (k1 : kind) (a1 : expr) (res1 : reducts expr) (k2 : kind)
      (a2 : expr) (res2 : reducts expr) (C1 C2 : expr → expr),
    reducts_ok S E e w k1 a1 m res1 → reducts_ok S E e w k2 a2 m res2 →
    a = C1 a1 → a = C2 a2 → context k1 k C1 → context k2 k C2 →
    ((match k1 with | .LV => is_loc a1 = none | .RV => is_val a1 = none) ∨
     (match k2 with | .LV => is_loc a2 = none | .RV => is_val a2 = none)) →
    reducts_ok S E e w k a m (incontext2 C1 res1 C2 res2) := by
  intro k a m k1 a1 res1 k2 a2 res2 C1 C2
  rintro ⟨p1, q1⟩ ⟨p2, q2⟩ e1 e2 x1 x2 hnv
  refine ⟨?_, ?_⟩
  · intro C0 rd hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨⟨Ca, rda⟩, hin, hEq⟩ := List.mem_map.mp hm
      cases hEq
      obtain ⟨a'', k'', hU, hV, hW⟩ := p1 Ca rda hin
      exact ⟨a'', k'', context_compose _ _ _ x1 _ _ hU, by rw [e1, hV], hW⟩
    · obtain ⟨⟨Ca, rda⟩, hin, hEq⟩ := List.mem_map.mp hm
      cases hEq
      obtain ⟨a'', k'', hU, hV, hW⟩ := p2 Ca rda hin
      exact ⟨a'', k'', context_compose _ _ _ x2 _ _ hU, by rw [e2, hV], hW⟩
  · intro hnil
    have hr1 : res1 = [] := by
      cases res1 with
      | nil => rfl
      | cons x xs => simp [incontext2, incontext] at hnil
    have hr2 : res2 = [] := by
      cases res2 with
      | nil => rfl
      | cons x xs => simp [incontext2, incontext] at hnil
    subst hr1; subst hr2
    rcases hnv with hnv | hnv
    · cases k1 <;> exact absurd hnv (q1 rfl)
    · cases k2 <;> exact absurd hnv (q2 rfl)


theorem incontext_list_ok (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (ef : external_function) (tyargs : List type) (al : exprlist) (ty : type) (m : Mem.mem)
      (res : reducts exprlist),
    list_reducts_ok S E e w al m res → is_val_list al = none →
    reducts_ok S E e w .RV (.Ebuiltin ef tyargs al ty) m
      (incontext (fun x => .Ebuiltin ef tyargs x ty) res) := by
  intro ef tyargs al ty m res
  rintro ⟨h1, h2⟩ hnv
  refine ⟨?_, ?_⟩
  · intro C0 rd hm
    obtain ⟨⟨C1, rd1⟩, hin, hEq⟩ := List.mem_map.mp hm
    cases hEq
    obtain ⟨a'', k'', hU, hV, hW⟩ := h1 C1 rd1 hin
    exact ⟨a'', k'', .ctx_builtin _ _ ef tyargs ty hU, by rw [hV], hW⟩
  · intro hnil
    have hres : res = [] := by
      cases res with
      | nil => rfl
      | cons x xs => simp [incontext] at hnil
    subst hres
    exact absurd hnv (h2 rfl)


theorem incontext2_list_ok (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (a1 : expr) (a2 : exprlist) (ty : type) (m : Mem.mem) (res1 : reducts expr)
      (res2 : reducts exprlist),
    reducts_ok S E e w .RV a1 m res1 → list_reducts_ok S E e w a2 m res2 →
    (is_val a1 = none ∨ is_val_list a2 = none) →
    reducts_ok S E e w .RV (.Ecall a1 a2 ty) m
      (incontext2 (fun x => .Ecall x a2 ty) res1 (fun x => .Ecall a1 x ty) res2) := by
  intro a1 a2 ty m res1 res2
  rintro ⟨p1, q1⟩ ⟨p2, q2⟩ hnv
  refine ⟨?_, ?_⟩
  · intro C0 rd hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨⟨Ca, rda⟩, hin, hEq⟩ := List.mem_map.mp hm
      cases hEq
      obtain ⟨a'', k'', hU, hV, hW⟩ := p1 Ca rda hin
      exact ⟨a'', k'', .ctx_call_left _ _ a2 ty hU, by rw [hV], hW⟩
    · obtain ⟨⟨Ca, rda⟩, hin, hEq⟩ := List.mem_map.mp hm
      cases hEq
      obtain ⟨a'', k'', hU, hV, hW⟩ := p2 Ca rda hin
      exact ⟨a'', k'', .ctx_call_right _ _ a1 ty hU, by rw [hV], hW⟩
  · intro hnil
    have hr1 : res1 = [] := by
      cases res1 with
      | nil => rfl
      | cons x xs => simp [incontext2, incontext] at hnil
    have hr2 : res2 = [] := by
      cases res2 with
      | nil => rfl
      | cons x xs => simp [incontext2, incontext] at hnil
    subst hr1; subst hr2
    rcases hnv with hnv | hnv
    · exact absurd hnv (q1 rfl)
    · exact absurd hnv (q2 rfl)


theorem incontext2_list_ok' (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world)
    (a1 : expr) (a2 : exprlist) (m : Mem.mem) (res1 : reducts expr) (res2 : reducts exprlist) :
    reducts_ok S E e w .RV a1 m res1 → list_reducts_ok S E e w a2 m res2 →
    list_reducts_ok S E e w (.Econs a1 a2) m
      (incontext2 (fun x => .Econs x a2) res1 (fun x => .Econs a1 x) res2) := by
  rintro ⟨p1, q1⟩ ⟨p2, q2⟩
  refine ⟨?_, ?_⟩
  · intro C0 rd hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨⟨Ca, rda⟩, hin, hEq⟩ := List.mem_map.mp hm
      cases hEq
      obtain ⟨a'', k'', hU, hV, hW⟩ := p1 Ca rda hin
      exact ⟨a'', k'', .ctx_list_head _ _ a2 hU, by rw [hV], hW⟩
    · obtain ⟨⟨Ca, rda⟩, hin, hEq⟩ := List.mem_map.mp hm
      cases hEq
      obtain ⟨a'', k'', hU, hV, hW⟩ := p2 Ca rda hin
      exact ⟨a'', k'', .ctx_list_tail _ _ a1 hU, by rw [hV], hW⟩
  · intro hnil
    have hr1 : res1 = [] := by
      cases res1 with
      | nil => rfl
      | cons x xs => simp [incontext2, incontext] at hnil
    have hr2 : res2 = [] := by
      cases res2 with
      | nil => rfl
      | cons x xs => simp [incontext2, incontext] at hnil
    subst hr1; subst hr2
    simp only [is_val_list]
    have h1 := q1 rfl
    have h2 := q2 rfl
    cases hx : is_val a1
    · exact absurd hx h1
    · cases hy : is_val_list a2
      · exact absurd hy h2
      · simp


theorem is_val_list_all_values : ∀ (al : exprlist) (vtl : List (val × type)),
    is_val_list al = some vtl → exprlist_all_values al
  | .Enil, _, _ => trivial
  | .Econs r1 rs, vtl, h => by
      rw [is_val_list_cons] at h
      split at h
      case h_1 =>
        rename_i vt1 vtl' hv1 hvl
        rw [is_val_inv _ _ _ hv1]
        exact is_val_list_all_values rs vtl' hvl
      all_goals simp at h


-- Rocq: Ltac myinv := match goal with | [ H: False |- _ ] => destruct H | [ H: _ /\ _ |- _ ] => destruct H; myinv | [ H: exists _, _ |- _ ] => destruct H; myinv | _ => idtac end.

local macro "stuckred" : tactic => `(tactic| (
  apply not_invert_ok
  intro hinv
  try simp only [invert_expr_prop] at hinv
  simp_all [typeof]))

set_option maxHeartbeats 4000000 in
mutual

theorem step_expr_sound (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world)
    (do_external_function_sound : DoExternalFunctionSound E S)
    (do_external_function_complete : DoExternalFunctionComplete E S)
    (do_inline_assembly_sound : DoInlineAssemblySound E S)
    (do_inline_assembly_complete : DoInlineAssemblyComplete E S) :
    ∀ (a : expr) (k : kind) (m : Mem.mem), reducts_ok S E e w k a m (step_expr E e w k a m)
  | .Eval v ty, k, m => by
      cases k
      · exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      · exact ⟨by intro C rd hm; simp [step_expr] at hm, by intro _; simp [is_val]⟩
  | .Eloc b ofs bf ty, k, m => by
      cases k
      · exact ⟨by intro C rd hm; simp [step_expr] at hm, by intro _; simp [is_loc]⟩
      · exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
  | .Evar x ty, k, m => by
      cases k
      case RV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case LV =>
        simp only [step_expr]
        split
        case h_1 =>
          rename_i b ty' hget
          split
          · rename_i hty
            have hh : ty = ty' := by simpa using hty
            subst hh
            exact topred_ok S E e w .LV _ m _ (.red_var_local x ty m b hget)
          · rename_i hty
            stuckred
        case h_2 =>
          rename_i hget
          split
          · rename_i hfs
            stuckred
          · rename_i b hfs
            exact topred_ok S E e w .LV _ m _ (.red_var_global x ty m b hget hfs)
  | .Efield l f ty, k, m => by
      cases k
      case RV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case LV =>
        simp only [step_expr]
        cases hv : is_val l with
        | none =>
            exact incontext_ok S E e w .LV _ m (fun x => .Efield x f ty) _ .RV l
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete l .RV m) rfl
              (.ctx_field .RV _ f ty (.ctx_top .RV)) hv
        | some p =>
            obtain ⟨v, ty1⟩ := p
            have hr := is_val_inv _ _ _ hv; subst hr
            try simp only []
            cases v
            case Vptr b ofs =>
              cases ty1
              case Tstruct id a =>
                try simp only []
                cases hco : PTree.get id E.ge.genv_cenv with
                | none => stuckred
                | some co =>
                    try simp only []
                    cases hfo : field_offset E.ge.genv_cenv f co.co_members with
                    | Error msg => stuckred
                    | OK q =>
                        obtain ⟨delta, bf⟩ := q
                        exact topred_ok S E e w .LV _ m _
                          (.red_field_struct b ofs id co a f ty m delta bf hco hfo)
              case Tunion id a =>
                try simp only []
                cases hco : PTree.get id E.ge.genv_cenv with
                | none => stuckred
                | some co =>
                    try simp only []
                    cases hfo : union_field_offset E.ge.genv_cenv f co.co_members with
                    | Error msg => stuckred
                    | OK q =>
                        obtain ⟨delta, bf⟩ := q
                        exact topred_ok S E e w .LV _ m _
                          (.red_field_union b ofs id co a f ty m delta bf hco hfo)
              all_goals stuckred
            all_goals stuckred
  | .Evalof l ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hl : is_loc l with
        | none =>
            exact incontext_ok S E e w .RV _ m (fun x => .Evalof x ty) _ .LV l
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete l .LV m) rfl
              (.ctx_rvalof .LV _ ty (.ctx_top .LV)) hl
        | some p =>
            obtain ⟨b, ofs, bf, ty'⟩ := p
            have hr := is_loc_inv _ _ _ _ _ hl; subst hr
            try simp only []
            by_cases hty : ty = ty'
            · subst hty
              simp only [BEq.rfl, if_true]
              cases hd : do_deref_loc E w ty m b ofs bf with
              | none =>
                  apply not_invert_ok
                  intro hinv
                  obtain ⟨-, t, v, w2, hdl, hpt⟩ := hinv
                  rw [do_deref_loc_complete E w ty m b ofs bf w2 t v hdl hpt] at hd
                  exact absurd hd (by simp)
              | some q =>
                  obtain ⟨w2, t, v⟩ := q
                  obtain ⟨hdl, hpt⟩ := do_deref_loc_sound E w ty m b ofs bf w2 t v hd
                  exact topred_ok S E e w .RV _ m _ ⟨.red_rvalof b ofs bf ty m t v hdl, w2, hpt⟩
            · have hf : (ty == ty') = false := by simp [hty]
              simp only [hf, Bool.false_eq_true, if_false]
              apply not_invert_ok
              intro hinv
              exact hty hinv.1.symm
  | .Ederef r ty, k, m => by
      cases k
      case RV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case LV =>
        simp only [step_expr]
        cases hv : is_val r with
        | none =>
            exact incontext_ok S E e w .LV _ m (fun x => .Ederef x ty) _ .RV r
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete r .RV m) rfl
              (.ctx_deref .RV _ ty (.ctx_top .RV)) hv
        | some p =>
            obtain ⟨v, ty1⟩ := p
            have hr := is_val_inv _ _ _ hv; subst hr
            cases v
            case Vptr b ofs => exact topred_ok S E e w .LV _ m _ (.red_deref b ofs ty1 ty m)
            all_goals stuckred
  | .Eaddrof l ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hl : is_loc l with
        | none =>
            exact incontext_ok S E e w .RV _ m (fun x => .Eaddrof x ty) _ .LV l
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete l .LV m) rfl
              (.ctx_addrof .LV _ ty (.ctx_top .LV)) hl
        | some p =>
            obtain ⟨b, ofs, bf, ty1⟩ := p
            have hr := is_loc_inv _ _ _ _ _ hl; subst hr
            cases bf
            case Full =>
              exact topred_ok S E e w .RV _ m _
                ⟨.red_addrof b ofs ty1 ty m, w, .possible_trace_nil _⟩
            case Bits sz sg pos width => stuckred
  | .Eunop op r ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hv : is_val r with
        | none =>
            exact incontext_ok S E e w .RV _ m (fun x => .Eunop op x ty) _ .RV r
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete r .RV m) rfl
              (.ctx_unop .RV _ op ty (.ctx_top .RV)) hv
        | some p =>
            obtain ⟨v1, ty1⟩ := p
            have hr := is_val_inv _ _ _ hv; subst hr
            try simp only []
            cases hu : sem_unary_operation op v1 ty1 m with
            | none => stuckred
            | some v =>
                exact topred_ok S E e w .RV _ m _
                  ⟨.red_unop op v1 ty1 ty m v hu, w, .possible_trace_nil _⟩
  | .Ebinop op r1 r2 ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hv1 : is_val r1 with
        | none =>
            exact incontext2_ok S E e w .RV _ m .RV r1 _ .RV r2 _ _ _
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete r1 .RV m)
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete r2 .RV m) rfl rfl
              (.ctx_binop_left .RV _ op r2 ty (.ctx_top .RV))
              (.ctx_binop_right .RV _ op r1 ty (.ctx_top .RV)) (Or.inl hv1)
        | some p1 =>
            cases hv2 : is_val r2 with
            | none =>
                exact incontext2_ok S E e w .RV _ m .RV r1 _ .RV r2 _ _ _
                  (step_expr_sound S E e w
                      do_external_function_sound do_external_function_complete
                      do_inline_assembly_sound do_inline_assembly_complete r1 .RV m)
                  (step_expr_sound S E e w
                      do_external_function_sound do_external_function_complete
                      do_inline_assembly_sound do_inline_assembly_complete r2 .RV m) rfl rfl
                  (.ctx_binop_left .RV _ op r2 ty (.ctx_top .RV))
                  (.ctx_binop_right .RV _ op r1 ty (.ctx_top .RV)) (Or.inr hv2)
            | some p2 =>
                obtain ⟨v1, ty1⟩ := p1
                obtain ⟨v2, ty2⟩ := p2
                have e1 := is_val_inv _ _ _ hv1
                have e2 := is_val_inv _ _ _ hv2
                subst e1; subst e2
                try simp only []
                cases hb : sem_binary_operation E.ge.genv_cenv op v1 ty1 v2 ty2 m with
                | none => stuckred
                | some v =>
                    exact topred_ok S E e w .RV _ m _
                      ⟨.red_binop op v1 ty1 v2 ty2 ty m v hb, w, .possible_trace_nil _⟩
  | .Ecast r ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hv : is_val r with
        | none =>
            exact incontext_ok S E e w .RV _ m (fun x => .Ecast x ty) _ .RV r
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete r .RV m) rfl
              (.ctx_cast .RV _ ty (.ctx_top .RV)) hv
        | some p =>
            obtain ⟨v1, ty1⟩ := p
            have hr := is_val_inv _ _ _ hv; subst hr
            try simp only []
            cases hu : sem_cast v1 ty1 ty m with
            | none => stuckred
            | some v =>
                exact topred_ok S E e w .RV _ m _
                  ⟨.red_cast ty v1 ty1 m v hu, w, .possible_trace_nil _⟩
  | .Eseqand r1 r2 ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hv : is_val r1 with
        | none =>
            exact incontext_ok S E e w .RV _ m (fun x => .Eseqand x r2 ty) _ .RV r1
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete r1 .RV m) rfl
              (.ctx_seqand .RV _ r2 ty (.ctx_top .RV)) hv
        | some p =>
            obtain ⟨v1, ty1⟩ := p
            have hr := is_val_inv _ _ _ hv; subst hr
            try simp only []
            cases hb : bool_val v1 ty1 m with
            | none => stuckred
            | some b =>
                cases b
                · exact topred_ok S E e w .RV _ m _
                    ⟨.red_seqand_false v1 ty1 r2 ty m hb, w, .possible_trace_nil _⟩
                · exact topred_ok S E e w .RV _ m _
                    ⟨.red_seqand_true v1 ty1 r2 ty m hb, w, .possible_trace_nil _⟩
  | .Eseqor r1 r2 ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hv : is_val r1 with
        | none =>
            exact incontext_ok S E e w .RV _ m (fun x => .Eseqor x r2 ty) _ .RV r1
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete r1 .RV m) rfl
              (.ctx_seqor .RV _ r2 ty (.ctx_top .RV)) hv
        | some p =>
            obtain ⟨v1, ty1⟩ := p
            have hr := is_val_inv _ _ _ hv; subst hr
            try simp only []
            cases hb : bool_val v1 ty1 m with
            | none => stuckred
            | some b =>
                cases b
                · exact topred_ok S E e w .RV _ m _
                    ⟨.red_seqor_false v1 ty1 r2 ty m hb, w, .possible_trace_nil _⟩
                · exact topred_ok S E e w .RV _ m _
                    ⟨.red_seqor_true v1 ty1 r2 ty m hb, w, .possible_trace_nil _⟩
  | .Econdition r1 r2 r3 ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hv : is_val r1 with
        | none =>
            exact incontext_ok S E e w .RV _ m (fun x => .Econdition x r2 r3 ty) _ .RV r1
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete r1 .RV m) rfl
              (.ctx_condition .RV _ r2 r3 ty (.ctx_top .RV)) hv
        | some p =>
            obtain ⟨v1, ty1⟩ := p
            have hr := is_val_inv _ _ _ hv; subst hr
            try simp only []
            cases hb : bool_val v1 ty1 m with
            | none => stuckred
            | some b =>
                exact topred_ok S E e w .RV _ m _
                  ⟨.red_condition v1 ty1 r2 r3 ty b m hb, w, .possible_trace_nil _⟩
  | .Esizeof ty' ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        exact topred_ok S E e w .RV _ m _ ⟨.red_sizeof ty' ty m, w, .possible_trace_nil _⟩
  | .Ealignof ty' ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        exact topred_ok S E e w .RV _ m _ ⟨.red_alignof ty' ty m, w, .possible_trace_nil _⟩
  | .Eassign l1 r2 ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hl : is_loc l1 with
        | none =>
            exact incontext2_ok S E e w .RV _ m .LV l1 _ .RV r2 _ _ _
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete l1 .LV m)
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete r2 .RV m) rfl rfl
              (.ctx_assign_left .LV _ r2 ty (.ctx_top .LV))
              (.ctx_assign_right .RV _ l1 ty (.ctx_top .RV)) (Or.inl hl)
        | some p1 =>
            cases hv : is_val r2 with
            | none =>
                exact incontext2_ok S E e w .RV _ m .LV l1 _ .RV r2 _ _ _
                  (step_expr_sound S E e w
                      do_external_function_sound do_external_function_complete
                      do_inline_assembly_sound do_inline_assembly_complete l1 .LV m)
                  (step_expr_sound S E e w
                      do_external_function_sound do_external_function_complete
                      do_inline_assembly_sound do_inline_assembly_complete r2 .RV m) rfl rfl
                  (.ctx_assign_left .LV _ r2 ty (.ctx_top .LV))
                  (.ctx_assign_right .RV _ l1 ty (.ctx_top .RV)) (Or.inr hv)
            | some p2 =>
                obtain ⟨b, ofs, bf, ty1⟩ := p1
                obtain ⟨v2, ty2⟩ := p2
                have e1 := is_loc_inv _ _ _ _ _ hl
                have e2 := is_val_inv _ _ _ hv
                subst e1; subst e2
                try simp only []
                by_cases hty : ty1 = ty
                · subst hty
                  simp only [BEq.rfl, if_true]
                  cases hc : sem_cast v2 ty2 ty1 m with
                  | none => stuckred
                  | some v =>
                      try simp only []
                      cases hd : do_assign_loc E w ty1 m b ofs bf v with
                      | none =>
                          apply not_invert_ok
                          intro hinv
                          obtain ⟨v0, m0, v0', t0, w0, -, hc0, hal, hpt⟩ := hinv
                          rw [hc] at hc0
                          cases hc0
                          rw [do_assign_loc_complete E w ty1 m b ofs bf _ w0 t0 m0 v0'
                                hal hpt] at hd
                          exact absurd hd (by simp)
                      | some q =>
                          obtain ⟨w2, t, m', v'⟩ := q
                          obtain ⟨hal, hpt⟩ :=
                            do_assign_loc_sound E w ty1 m b ofs bf v w2 t m' v' hd
                          exact topred_ok S E e w .RV _ m _
                            ⟨.red_assign b ofs ty1 bf v2 ty2 m v t m' v' hc hal, w2, hpt⟩
                · have hf : (ty1 == ty) = false := by simp [hty]
                  simp only [hf, Bool.false_eq_true, if_false]
                  apply not_invert_ok
                  intro hinv
                  obtain ⟨v0, m0, v0', t0, w0, he, -⟩ := hinv
                  exact hty he.symm
  | .Eassignop op l1 r2 tyres ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hl : is_loc l1 with
        | none =>
            exact incontext2_ok S E e w .RV _ m .LV l1 _ .RV r2 _ _ _
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete l1 .LV m)
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete r2 .RV m) rfl rfl
              (.ctx_assignop_left .LV _ op r2 tyres ty (.ctx_top .LV))
              (.ctx_assignop_right .RV _ op l1 tyres ty (.ctx_top .RV)) (Or.inl hl)
        | some p1 =>
            cases hv : is_val r2 with
            | none =>
                exact incontext2_ok S E e w .RV _ m .LV l1 _ .RV r2 _ _ _
                  (step_expr_sound S E e w
                      do_external_function_sound do_external_function_complete
                      do_inline_assembly_sound do_inline_assembly_complete l1 .LV m)
                  (step_expr_sound S E e w
                      do_external_function_sound do_external_function_complete
                      do_inline_assembly_sound do_inline_assembly_complete r2 .RV m) rfl rfl
                  (.ctx_assignop_left .LV _ op r2 tyres ty (.ctx_top .LV))
                  (.ctx_assignop_right .RV _ op l1 tyres ty (.ctx_top .RV)) (Or.inr hv)
            | some p2 =>
                obtain ⟨b, ofs, bf, ty1⟩ := p1
                obtain ⟨v2, ty2⟩ := p2
                have e1 := is_loc_inv _ _ _ _ _ hl
                have e2 := is_val_inv _ _ _ hv
                subst e1; subst e2
                try simp only []
                by_cases hty : ty1 = ty
                · subst hty
                  simp only [BEq.rfl, if_true]
                  cases hd : do_deref_loc E w ty1 m b ofs bf with
                  | none =>
                      apply not_invert_ok
                      intro hinv
                      obtain ⟨t0, v0, w0, -, hdl, hpt⟩ := hinv
                      rw [do_deref_loc_complete E w ty1 m b ofs bf w0 t0 v0 hdl hpt] at hd
                      exact absurd hd (by simp)
                  | some q =>
                      obtain ⟨w2, t, v1⟩ := q
                      obtain ⟨hdl, hpt⟩ := do_deref_loc_sound E w ty1 m b ofs bf w2 t v1 hd
                      exact topred_ok S E e w .RV _ m _
                        ⟨.red_assignop op b ofs ty1 bf v2 ty2 tyres m t v1 hdl, w2, hpt⟩
                · have hf : (ty1 == ty) = false := by simp [hty]
                  simp only [hf, Bool.false_eq_true, if_false]
                  apply not_invert_ok
                  intro hinv
                  obtain ⟨t0, v0, w0, he, -⟩ := hinv
                  exact hty he.symm
  | .Epostincr id l ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hl : is_loc l with
        | none =>
            exact incontext_ok S E e w .RV _ m (fun x => .Epostincr id x ty) _ .LV l
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete l .LV m) rfl
              (.ctx_postincr .LV _ id ty (.ctx_top .LV)) hl
        | some p =>
            obtain ⟨b, ofs, bf, ty1⟩ := p
            have hr := is_loc_inv _ _ _ _ _ hl; subst hr
            try simp only []
            by_cases hty : ty1 = ty
            · subst hty
              simp only [BEq.rfl, if_true]
              cases hd : do_deref_loc E w ty1 m b ofs bf with
              | none =>
                  apply not_invert_ok
                  intro hinv
                  obtain ⟨t0, v0, w0, -, hdl, hpt⟩ := hinv
                  rw [do_deref_loc_complete E w ty1 m b ofs bf w0 t0 v0 hdl hpt] at hd
                  exact absurd hd (by simp)
              | some q =>
                  obtain ⟨w2, t, v1⟩ := q
                  obtain ⟨hdl, hpt⟩ := do_deref_loc_sound E w ty1 m b ofs bf w2 t v1 hd
                  exact topred_ok S E e w .RV _ m _
                    ⟨.red_postincr id b ofs ty1 bf m t v1 _ hdl rfl, w2, hpt⟩
            · have hf : (ty1 == ty) = false := by simp [hty]
              simp only [hf, Bool.false_eq_true, if_false]
              apply not_invert_ok
              intro hinv
              obtain ⟨t0, v0, w0, he, -⟩ := hinv
              exact hty he.symm
  | .Ecomma r1 r2 ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hv : is_val r1 with
        | none =>
            exact incontext_ok S E e w .RV _ m (fun x => .Ecomma x r2 ty) _ .RV r1
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete r1 .RV m) rfl
              (.ctx_comma .RV _ r2 ty (.ctx_top .RV)) hv
        | some p =>
            obtain ⟨v1, ty1⟩ := p
            have hr := is_val_inv _ _ _ hv; subst hr
            try simp only []
            by_cases hty : typeof r2 = ty
            · simp only [hty, BEq.rfl, if_true]
              exact topred_ok S E e w .RV _ m _
                ⟨.red_comma v1 ty1 r2 ty m hty, w, .possible_trace_nil _⟩
            · have hf : (typeof r2 == ty) = false := by simp [hty]
              simp only [hf, Bool.false_eq_true, if_false]
              stuckred
  | .Ecall r1 rargs ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hv : is_val r1 with
        | none =>
            exact incontext2_list_ok S E e w r1 rargs ty m _ _
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete r1 .RV m)
              (step_exprlist_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete rargs m) (Or.inl hv)
        | some p =>
            cases hvl : is_val_list rargs with
            | none =>
                exact incontext2_list_ok S E e w r1 rargs ty m _ _
                  (step_expr_sound S E e w
                      do_external_function_sound do_external_function_complete
                      do_inline_assembly_sound do_inline_assembly_complete r1 .RV m)
                  (step_exprlist_sound S E e w
                      do_external_function_sound do_external_function_complete
                      do_inline_assembly_sound do_inline_assembly_complete rargs m) (Or.inr hvl)
            | some vtl =>
                obtain ⟨vf, tyf⟩ := p
                have e1 := is_val_inv _ _ _ hv; subst e1
                have hall := is_val_list_all_values rargs vtl hvl
                try simp only []
                cases hcf : classify_fun tyf with
                | fun_default =>
                    apply not_invert_ok
                    intro hinv
                    obtain ⟨tya, tyr, cc, fd, vl, hc, -⟩ := hinv hall
                    rw [hcf] at hc; exact absurd hc (by simp)
                | fun_case_f tyargs tyres cconv =>
                    try simp only []
                    cases hff : Genv.find_funct E.ge.genv_genv vf with
                    | none =>
                        apply not_invert_ok
                        intro hinv
                        obtain ⟨tya, tyr, cc, fd, vl, hc, hf2, -⟩ := hinv hall
                        rw [hff] at hf2; exact absurd hf2 (by simp)
                    | some fd =>
                        try simp only []
                        cases hsc : sem_cast_arguments vtl tyargs m with
                        | none =>
                            apply not_invert_ok
                            intro hinv
                            obtain ⟨tya, tyr, cc, fd', vl, hc, hf2, hca, ht2⟩ := hinv hall
                            rw [hcf] at hc; cases hc
                            obtain ⟨vtl', hA, hB⟩ :=
                              sem_cast_arguments_complete m rargs tyargs vl hca
                            rw [hvl] at hA; cases hA
                            rw [hsc] at hB; exact absurd hB (by simp)
                        | some vargs =>
                            try simp only []
                            by_cases htf : type_of_fundef fd = Tfunction tyargs tyres cconv
                            · simp only [htf, BEq.rfl, if_true]
                              exact topred_ok S E e w .RV _ m _
                                ⟨.red_call vf tyf m tyargs tyres cconv rargs ty fd vargs hff
                                   (sem_cast_arguments_sound m rargs vtl tyargs vargs hvl hsc)
                                   htf hcf, rfl⟩
                            · have hfb :
                                  (type_of_fundef fd == Tfunction tyargs tyres cconv)
                                    = false := by simp [htf]
                              simp only [hfb, Bool.false_eq_true, if_false]
                              apply not_invert_ok
                              intro hinv
                              obtain ⟨tya, tyr, cc, fd', vl, hc, hf2, hca, ht2⟩ := hinv hall
                              rw [hcf] at hc; cases hc
                              rw [hff] at hf2; cases hf2
                              exact htf ht2
  | .Ebuiltin ef tyargs rargs ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hvl : is_val_list rargs with
        | none =>
            exact incontext_list_ok S E e w ef tyargs rargs ty m _
              (step_exprlist_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete rargs m) hvl
        | some vtl =>
            have hall := is_val_list_all_values rargs vtl hvl
            try simp only []
            cases hsc : sem_cast_arguments vtl tyargs m with
            | none =>
                apply not_invert_ok
                intro hinv
                obtain ⟨vargs, t, vres, m2, w2, hca, hec, hpt⟩ := hinv hall
                obtain ⟨vtl', hA, hB⟩ := sem_cast_arguments_complete m rargs tyargs vargs hca
                rw [hvl] at hA; cases hA
                rw [hsc] at hB; exact absurd hB (by simp)
            | some vargs =>
                try simp only []
                cases hd : do_external E ef w vargs m with
                | none =>
                    apply not_invert_ok
                    intro hinv
                    obtain ⟨vargs', t, vres, m2, w2, hca, hec, hpt⟩ := hinv hall
                    obtain ⟨vtl', hA, hB⟩ :=
                      sem_cast_arguments_complete m rargs tyargs vargs' hca
                    rw [hvl] at hA; cases hA
                    rw [hsc] at hB; cases hB
                    rw [do_ef_external_complete E S
                        do_external_function_complete
                        do_inline_assembly_complete ef w vargs m w2 t vres m2
                          hec hpt] at hd
                    exact absurd hd (by simp)
                | some q =>
                    obtain ⟨w2, t, v, m'⟩ := q
                    obtain ⟨hec, hpt⟩ :=
                      do_ef_external_sound E S
                          do_external_function_sound
                          do_inline_assembly_sound ef w vargs m w2 t v m' hd
                    exact topred_ok S E e w .RV _ m _
                      ⟨.red_builtin ef tyargs rargs ty m vargs t v m'
                         (sem_cast_arguments_sound m rargs vtl tyargs vargs hvl hsc) hec,
                       w2, hpt⟩
  | .Eparen r tycast ty, k, m => by
      cases k
      case LV => exact wrong_kind_ok S E e w _ _ m (by simp [Cstrategy.expr_kind])
      case RV =>
        simp only [step_expr]
        cases hv : is_val r with
        | none =>
            exact incontext_ok S E e w .RV _ m (fun x => .Eparen x tycast ty) _ .RV r
              (step_expr_sound S E e w
                  do_external_function_sound do_external_function_complete
                  do_inline_assembly_sound do_inline_assembly_complete r .RV m) rfl
              (.ctx_paren .RV _ tycast ty (.ctx_top .RV)) hv
        | some p =>
            obtain ⟨v1, ty1⟩ := p
            have hr := is_val_inv _ _ _ hv; subst hr
            try simp only []
            cases hu : sem_cast v1 ty1 tycast m with
            | none => stuckred
            | some v =>
                exact topred_ok S E e w .RV _ m _
                  ⟨.red_paren v1 ty1 tycast ty m v hu, w, .possible_trace_nil _⟩

theorem step_exprlist_sound (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world)
    (do_external_function_sound : DoExternalFunctionSound E S)
    (do_external_function_complete : DoExternalFunctionComplete E S)
    (do_inline_assembly_sound : DoInlineAssemblySound E S)
    (do_inline_assembly_complete : DoInlineAssemblyComplete E S) :
    ∀ (al : exprlist) (m : Mem.mem), list_reducts_ok S E e w al m (step_exprlist E e w al m)
  | .Enil, m => ⟨by intro C rd hm; simp [step_exprlist] at hm, by intro _; simp [is_val_list]⟩
  | .Econs r1 rs, m =>
      incontext2_list_ok' S E e w r1 rs m _ _
        (step_expr_sound S E e w
            do_external_function_sound do_external_function_complete
            do_inline_assembly_sound do_inline_assembly_complete r1 .RV m)
        (step_exprlist_sound S E e w
            do_external_function_sound do_external_function_complete
            do_inline_assembly_sound do_inline_assembly_complete rs m)

end

theorem step_exprlist_val_list (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (m : Mem.mem) (al : exprlist), is_val_list al ≠ none → step_exprlist E e w al m = []
  | _, .Enil, _ => rfl
  | m, .Econs r1 rs, h => by
      rw [is_val_list_cons] at h
      split at h
      case h_1 =>
        rename_i vt1 vtl hv1 hvl
        rw [is_val_inv _ _ _ hv1]
        simp only [step_exprlist, incontext2, incontext, step_expr,
          step_exprlist_val_list E e w m rs (by rw [hvl]; simp)]
        rfl
      all_goals simp at h


/-- Completeness part 1: `step_expr` contains all possible non-error reducts. -/

theorem lred_topred (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (l1 : expr) (m1 : Mem.mem) (l2 : expr) (m2 : Mem.mem),
    lred E.ge e l1 m1 l2 m2 → ∃ rule, step_expr E e w .LV l1 m1 = topred (.Lred rule l2 m2) := by
  intro l1 m1 l2 m2
  intro h
  cases h
  case red_var_local => exact ⟨"red_var_local", by simp [step_expr, *]⟩
  case red_var_global => exact ⟨"red_var_global", by simp [step_expr, *]⟩
  case red_deref => exact ⟨"red_deref", by simp [step_expr, is_val]⟩
  case red_field_struct => exact ⟨"red_field_struct", by simp [step_expr, is_val, *]⟩
  case red_field_union => exact ⟨"red_field_union", by simp [step_expr, is_val, *]⟩


theorem rred_topred (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world)
    (do_external_function_complete : DoExternalFunctionComplete E S)
    (do_inline_assembly_complete : DoInlineAssemblyComplete E S) :
    ∀ (w' : Determinism.world) (r1 : expr) (m1 : Mem.mem) (t : trace) (r2 : expr) (m2 : Mem.mem),
    rred E.ge S r1 m1 t r2 m2 → Determinism.possible_trace w t w' →
    ∃ rule, step_expr E e w .RV r1 m1 = topred (.Rred rule r2 m2 t) := by
  intro w' r1 m1 t r2 m2
  intro h hpt
  cases h
  case red_rvalof =>
      refine ⟨"red_rvalof", ?_⟩
      have hd := do_deref_loc_complete E w _ _ _ _ _ w' t _ (by assumption) hpt
      simp [step_expr, is_loc, hd]
  case red_addrof => refine ⟨"red_addrof", ?_⟩; simp [step_expr, is_loc]
  case red_unop => refine ⟨"red_unop", ?_⟩; simp [step_expr, is_val, *]
  case red_binop => refine ⟨"red_binop", ?_⟩; simp [step_expr, is_val, *]
  case red_cast => refine ⟨"red_cast", ?_⟩; simp [step_expr, is_val, *]
  case red_seqand_true => refine ⟨"red_seqand_true", ?_⟩; simp [step_expr, is_val, *]
  case red_seqand_false =>
    refine ⟨"red_seqand_false", ?_⟩; simp [step_expr, is_val, *, Int.zero, Wrd.zero]
  case red_seqor_true =>
    refine ⟨"red_seqor_true", ?_⟩; simp [step_expr, is_val, *, Int.one, Wrd.one]
  case red_seqor_false => refine ⟨"red_seqor_false", ?_⟩; simp [step_expr, is_val, *]
  case red_condition => refine ⟨"red_condition", ?_⟩; simp [step_expr, is_val, *]
  case red_sizeof => refine ⟨"red_sizeof", ?_⟩; simp [step_expr]
  case red_alignof => refine ⟨"red_alignof", ?_⟩; simp [step_expr]
  case red_assign =>
      refine ⟨"red_assign", ?_⟩
      have hd := do_assign_loc_complete E w _ _ _ _ _ _ w' t _ _ (by assumption) hpt
      simp [step_expr, is_loc, is_val, *]
  case red_assignop =>
      refine ⟨"red_assignop", ?_⟩
      have hd := do_deref_loc_complete E w _ _ _ _ _ w' t _ (by assumption) hpt
      simp [step_expr, is_loc, is_val, hd]
  case red_postincr =>
      refine ⟨"red_postincr", ?_⟩
      have hd := do_deref_loc_complete E w _ _ _ _ _ w' t _ (by assumption) hpt
      rename_i id b ofs ty bf v1 op hop hdl
      subst hop
      simp only [step_expr, is_loc, hd, BEq.rfl, if_true]
      cases id <;> rfl
  case red_comma => refine ⟨"red_comma", ?_⟩; simp [step_expr, is_val, *]
  case red_paren => refine ⟨"red_paren", ?_⟩; simp [step_expr, is_val, *]
  case red_builtin =>
      refine ⟨"red_builtin", ?_⟩
      rename_i ef tyargs el ty vargs vres hca hec
      obtain ⟨vtl, hA, hB⟩ := sem_cast_arguments_complete m1 el tyargs vargs hca
      have hC := do_ef_external_complete E S
          do_external_function_complete
          do_inline_assembly_complete ef w vargs m1 w' t vres m2 hec hpt
      simp [step_expr, hA, hB, hC]


theorem callred_topred (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (a : expr) (fd : fundef) (args : List val) (ty : type) (m : Mem.mem),
    callred E.ge a m fd args ty →
    ∃ rule, step_expr E e w .RV a m = topred (.Callred rule fd args ty m) := by
  intro a fd args ty m
  intro h
  cases h
  rename_i vf tyf tyargs tyres cconv el h1 h2 h3 h4
  obtain ⟨vtl, hA, hB⟩ := sem_cast_arguments_complete m el tyargs args (by assumption)
  exact ⟨"red_call", by simp [step_expr, is_val, *]⟩


def reducts_incl {A B : Type} (C : A → B) (res1 : reducts A) (res2 : reducts B) : Prop :=
  ∀ (C1 : expr → A) (rd : reduction), (C1, rd) ∈ res1 → ((fun x => C (C1 x)), rd) ∈ res2


theorem reducts_incl_trans {A1 A2 : Type} :
    ∀ (C : A1 → A2) (res1 : reducts A1) (res2 : reducts A2),
    reducts_incl C res1 res2 →
    ∀ {A3 : Type} (C' : A2 → A3) (res3 : reducts A3), reducts_incl C' res2 res3 →
      reducts_incl (fun x => C' (C x)) res1 res3 := by
  intro C res1 res2
  intro h A3 C' res3 h' C1 rd hm
  exact h' _ _ (h _ _ hm)


theorem reducts_incl_nil {A B : Type} :
    ∀ (C : A → B) (res : reducts B),
    reducts_incl C [] res := by
  intro C res
  intro C1 rd h; simp at h


theorem reducts_incl_val {A : Type} (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (a : expr) (m : Mem.mem) (v : val) (ty : type) (C : expr → A) (res : reducts A),
    is_val a = some (v, ty) → reducts_incl C (step_expr E e w .RV a m) res := by
  intro a m v ty C res
  intro h
  rw [is_val_inv _ _ _ h]
  exact reducts_incl_nil C res


theorem reducts_incl_loc {A : Type} (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (a : expr) (m : Mem.mem) (b : block) (ofs : Ptrofs) (ty : type) (bf : bitfield)
      (C : expr → A) (res : reducts A),
    is_loc a = some (b, ofs, bf, ty) → reducts_incl C (step_expr E e w .LV a m) res := by
  intro a m b ofs ty bf C res
  intro h
  rw [is_loc_inv _ _ _ _ _ h]
  exact reducts_incl_nil C res


theorem reducts_incl_listval {A : Type} (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (a : exprlist) (m : Mem.mem) (vtl : List (val × type)) (C : exprlist → A) (res : reducts A),
    is_val_list a = some vtl → reducts_incl C (step_exprlist E e w a m) res := by
  intro a m vtl C res
  intro h
  rw [step_exprlist_val_list E e w m a (by rw [h]; simp)]
  exact reducts_incl_nil C res


theorem reducts_incl_incontext {A B : Type} :
    ∀ (C : A → B) (res : reducts A),
    reducts_incl C res (incontext C res) := by
  intro C res
  intro C1 rd h
  exact List.mem_map_of_mem h


theorem reducts_incl_incontext2_left {A1 A2 B : Type} :
    ∀ (C1 : A1 → B) (res1 : reducts A1) (C2 : A2 → B) (res2 : reducts A2),
    reducts_incl C1 res1 (incontext2 C1 res1 C2 res2) := by
  intro C1 res1 C2 res2
  intro C0 rd h
  exact List.mem_append_left _ (reducts_incl_incontext C1 res1 C0 rd h)


theorem reducts_incl_incontext2_right {A1 A2 B : Type} :
    ∀ (C1 : A1 → B) (res1 : reducts A1) (C2 : A2 → B) (res2 : reducts A2),
    reducts_incl C2 res2 (incontext2 C1 res1 C2 res2) := by
  intro C1 res1 C2 res2
  intro C0 rd h
  exact List.mem_append_right _ (reducts_incl_incontext C2 res2 C0 rd h)


-- Rocq: Local Hint Resolve reducts_incl_val reducts_incl_loc reducts_incl_listval reducts_incl_incontext reducts_incl_incontext2_left reducts_incl_incontext2_right : core.

local macro "ictxt" C:ident ih:ident ctor:term : tactic => `(tactic| (
  intro a m
  refine reducts_incl_trans $C:ident _ _ ($ih:ident a m) $ctor _ ?_
  cases hx : is_val ($C:ident a) with
  | some p => obtain ⟨v, ty'⟩ := p; exact reducts_incl_val _ _ _ _ m v ty' _ _ hx
  | none => simp only [step_expr, hx]; exact reducts_incl_incontext _ _))

/-- Same, hole an l-value. -/
local macro "lctxt" C:ident ih:ident ctor:term : tactic => `(tactic| (
  intro a m
  refine reducts_incl_trans $C:ident _ _ ($ih:ident a m) $ctor _ ?_
  cases hx : is_loc ($C:ident a) with
  | some p =>
      obtain ⟨b, ofs, bf, ty'⟩ := p; exact reducts_incl_loc _ _ _ _ m b ofs ty' bf _ _ hx
  | none => simp only [step_expr, hx]; exact reducts_incl_incontext _ _))

/-- Same, but the enclosing form has two reducible subexpressions. -/
local macro "ictxt2" C:ident ih:ident ctor:term : tactic => `(tactic| (
  intro a m
  refine reducts_incl_trans $C:ident _ _ ($ih:ident a m) $ctor _ ?_
  cases hx : is_val ($C:ident a) with
  | some p => obtain ⟨v, ty'⟩ := p; exact reducts_incl_val _ _ _ _ m v ty' _ _ hx
  | none => simp only [step_expr, hx]; exact reducts_incl_incontext2_left _ _ _ _))

local macro "lctxt2" C:ident ih:ident ctor:term : tactic => `(tactic| (
  intro a m
  refine reducts_incl_trans $C:ident _ _ ($ih:ident a m) $ctor _ ?_
  cases hx : is_loc ($C:ident a) with
  | some p =>
      obtain ⟨b, ofs, bf, ty'⟩ := p; exact reducts_incl_loc _ _ _ _ m b ofs ty' bf _ _ hx
  | none => simp only [step_expr, hx]; exact reducts_incl_incontext2_left _ _ _ _))

set_option maxHeartbeats 4000000 in
theorem step_expr_context (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (frm to : kind) (C : expr → expr),
    context frm to C →
    ∀ (a : expr) (m : Mem.mem), reducts_incl C (step_expr E e w frm a m) (step_expr E e w to (C a) m) := by
  intro frm to C h
  induction h using context.rec
    (motive_2 := fun (C : expr → exprlist) (_ : contextlist frm C) =>
      ∀ (a : expr) (m : Mem.mem),
        reducts_incl C (step_expr E e w frm a m) (step_exprlist E e w (C a) m)) with
  | ctx_top => intro a m C1 rd h; exact h
  | ctx_deref C ty hc ih => ictxt C ih (fun x => Ederef x ty)
  | ctx_field C f ty hc ih => ictxt C ih (fun x => Efield x f ty)
  | ctx_rvalof C ty hc ih => lctxt C ih (fun x => Evalof x ty)
  | ctx_addrof C ty hc ih => lctxt C ih (fun x => Eaddrof x ty)
  | ctx_unop C op ty hc ih => ictxt C ih (fun x => Eunop op x ty)
  | ctx_binop_left C op e2 ty hc ih => ictxt2 C ih (fun x => Ebinop op x e2 ty)
  | ctx_binop_right C op e1 ty hc ih =>
      intro a m
      refine reducts_incl_trans C _ _ (ih a m) (fun x => Ebinop op e1 x ty) _ ?_
      cases hy : is_val e1 with
      | none => simp only [step_expr, hy]; exact reducts_incl_incontext2_right _ _ _ _
      | some q =>
          obtain ⟨v1, ty1⟩ := q
          cases hx : is_val (C a) with
          | some p => obtain ⟨v, ty'⟩ := p; exact reducts_incl_val _ _ _ _ m v ty' _ _ hx
          | none => simp only [step_expr, hy, hx]; exact reducts_incl_incontext2_right _ _ _ _
  | ctx_cast C ty hc ih => ictxt C ih (fun x => Ecast x ty)
  | ctx_seqand C r2 ty hc ih => ictxt C ih (fun x => Eseqand x r2 ty)
  | ctx_seqor C r2 ty hc ih => ictxt C ih (fun x => Eseqor x r2 ty)
  | ctx_condition C r2 r3 ty hc ih => ictxt C ih (fun x => Econdition x r2 r3 ty)
  | ctx_assign_left C e2 ty hc ih => lctxt2 C ih (fun x => Eassign x e2 ty)
  | ctx_assign_right C e1 ty hc ih =>
      intro a m
      refine reducts_incl_trans C _ _ (ih a m) (fun x => Eassign e1 x ty) _ ?_
      cases hy : is_loc e1 with
      | none => simp only [step_expr, hy]; exact reducts_incl_incontext2_right _ _ _ _
      | some q =>
          obtain ⟨b1, ofs1, bf1, tyq⟩ := q
          cases hx : is_val (C a) with
          | some p => obtain ⟨v, ty'⟩ := p; exact reducts_incl_val _ _ _ _ m v ty' _ _ hx
          | none => simp only [step_expr, hy, hx]; exact reducts_incl_incontext2_right _ _ _ _
  | ctx_assignop_left C op e2 tyres ty hc ih =>
      lctxt2 C ih (fun x => Eassignop op x e2 tyres ty)
  | ctx_assignop_right C op e1 tyres ty hc ih =>
      intro a m
      refine reducts_incl_trans C _ _ (ih a m) (fun x => Eassignop op e1 x tyres ty) _ ?_
      cases hy : is_loc e1 with
      | none => simp only [step_expr, hy]; exact reducts_incl_incontext2_right _ _ _ _
      | some q =>
          obtain ⟨b1, ofs1, bf1, tyq⟩ := q
          cases hx : is_val (C a) with
          | some p => obtain ⟨v, ty'⟩ := p; exact reducts_incl_val _ _ _ _ m v ty' _ _ hx
          | none => simp only [step_expr, hy, hx]; exact reducts_incl_incontext2_right _ _ _ _
  | ctx_postincr C id ty hc ih => lctxt C ih (fun x => Epostincr id x ty)
  | ctx_call_left C el ty hc ih => ictxt2 C ih (fun x => Ecall x el ty)
  | ctx_call_right C e1 ty hc ih =>
      intro a m
      refine reducts_incl_trans C _ _ (ih a m) (fun x => Ecall e1 x ty) _ ?_
      cases hy : is_val e1 with
      | none => simp only [step_expr, hy]; exact reducts_incl_incontext2_right _ _ _ _
      | some q =>
          obtain ⟨v1, ty1⟩ := q
          cases hx : is_val_list (C a) with
          | some vl => exact reducts_incl_listval _ _ _ _ m vl _ _ hx
          | none => simp only [step_expr, hy, hx]; exact reducts_incl_incontext2_right _ _ _ _
  | ctx_builtin C ef tyargs ty hc ih =>
      intro a m
      refine reducts_incl_trans C _ _ (ih a m) (fun x => Ebuiltin ef tyargs x ty) _ ?_
      cases hx : is_val_list (C a) with
      | some vl => exact reducts_incl_listval _ _ _ _ m vl _ _ hx
      | none => simp only [step_expr, hx]; exact reducts_incl_incontext _ _
  | ctx_comma C e2 ty hc ih => ictxt C ih (fun x => Ecomma x e2 ty)
  | ctx_paren C tycast ty hc ih => ictxt C ih (fun x => Eparen x tycast ty)
  | ctx_list_head C el hc ih =>
      rename_i a m
      refine reducts_incl_trans C _ _ (ih a m) (fun x => Econs x el) _ ?_
      simp only [step_exprlist]
      exact reducts_incl_incontext2_left _ _ _ _
  | ctx_list_tail C e1 hc ih =>
      rename_i a m
      refine reducts_incl_trans C _ _ (ih a m) (fun x => Econs e1 x) _ ?_
      simp only [step_exprlist]
      exact reducts_incl_incontext2_right _ _ _ _


theorem step_exprlist_context (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (frm : kind) (C : expr → exprlist),
    contextlist frm C →
    ∀ (a : expr) (m : Mem.mem), reducts_incl C (step_expr E e w frm a m) (step_exprlist E e w (C a) m) := by
  intro frm C h
  induction h using contextlist.rec
    (motive_1 := fun (_ : kind) (_ : expr → expr) (_ : context frm _ _) => True)
  case ctx_list_head C el hc ih =>
      intro a m
      refine reducts_incl_trans C _ _ (step_expr_context E e w frm .RV C hc a m)
        (fun x => Econs x el) _ ?_
      simp only [step_exprlist]
      exact reducts_incl_incontext2_left _ _ _ _
  case ctx_list_tail C e1 hc ih =>
      intro a m
      refine reducts_incl_trans C _ _ (ih a m) (fun x => Econs e1 x) _ ?_
      simp only [step_exprlist]
      exact reducts_incl_incontext2_right _ _ _ _
  all_goals trivial


/-- Completeness part 2: if we can reduce to `Stuckstate`, `step_expr`
    contains at least one `Stuckred` reduction. -/

theorem not_stuckred_imm_safe (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world)
    (do_external_function_sound : DoExternalFunctionSound E S)
    (do_external_function_complete : DoExternalFunctionComplete E S)
    (do_inline_assembly_sound : DoInlineAssemblySound E S)
    (do_inline_assembly_complete : DoInlineAssemblyComplete E S) :
    ∀ (m : Mem.mem) (a : expr) (k : kind),
    (∀ C, (C, reduction.Stuckred) ∉ step_expr E e w k a m) → imm_safe_t S E e w k a m := by
  intro m a k
  intro h
  obtain ⟨A, B⟩ := step_expr_sound S E e w
      do_external_function_sound do_external_function_complete
      do_inline_assembly_sound do_inline_assembly_complete a k m
  cases hs : step_expr E e w k a m with
  | nil =>
      have hB := B hs
      cases k
      · cases ha : is_loc a with
        | none => exact absurd ha hB
        | some p =>
            obtain ⟨b, ofs, bf, ty⟩ := p
            have hr := is_loc_inv _ _ _ _ _ ha; subst hr
            exact .imm_safe_t_loc _ _ _ _ _
      · cases ha : is_val a with
        | none => exact absurd ha hB
        | some p =>
            obtain ⟨v, ty⟩ := p
            have hr := is_val_inv _ _ _ ha; subst hr
            exact .imm_safe_t_val _ _ _
  | cons x res =>
      obtain ⟨C, rd⟩ := x
      have hin : (C, rd) ∈ step_expr E e w k a m := by rw [hs]; exact List.mem_cons_self
      obtain ⟨a', k', hP, hQ, hR⟩ := A C rd hin
      cases rd
      case Lred rule l' m' =>
          cases k'
          · subst hQ; exact .imm_safe_t_lred _ _ _ _ _ _ hR hP
          · exact hR.elim
      case Rred rule r' m' t =>
          cases k'
          · exact hR.elim
          · obtain ⟨hr, w2, hpt⟩ := hR
            subst hQ
            exact .imm_safe_t_rred _ _ _ _ _ _ _ w2 hr hpt hP
      case Callred rule fd args tyres m' =>
          cases k'
          · exact hR.elim
          · obtain ⟨hc, hm⟩ := hR
            subst hQ
            exact .imm_safe_t_callred _ _ _ _ _ _ _ hc hP
      case Stuckred => exact absurd hin (h C)


theorem not_imm_safe_stuck_red (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world)
    (do_external_function_sound : DoExternalFunctionSound E S)
    (do_external_function_complete : DoExternalFunctionComplete E S)
    (do_inline_assembly_sound : DoInlineAssemblySound E S)
    (do_inline_assembly_complete : DoInlineAssemblyComplete E S) :
    ∀ (m : Mem.mem) (a : expr) (k : kind) (C : expr → expr),
    context k .RV C → ¬ imm_safe_t S E e w k a m →
    ∃ C', (C', reduction.Stuckred) ∈ step_expr E e w .RV (C a) m := by
  intro m a k C
  intro hctx hns
  have hex : ∃ C', (C', reduction.Stuckred) ∈ step_expr E e w k a m := by
    rcases Classical.em (∃ C', (C', reduction.Stuckred) ∈ step_expr E e w k a m) with hc | hc
    · exact hc
    · exact absurd (not_stuckred_imm_safe S E e w
        do_external_function_sound do_external_function_complete
        do_inline_assembly_sound do_inline_assembly_complete m a k
        (fun C0 hm => hc ⟨C0, hm⟩)) hns
  obtain ⟨C', hin⟩ := hex
  exact ⟨fun x => C (C' x), step_expr_context E e w k .RV C hctx a m C' reduction.Stuckred hin⟩


/-- Connections between `imm_safe_t` and `imm_safe` -/

theorem imm_safe_imm_safe_t (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (k : kind) (a : expr) (m : Mem.mem),
    imm_safe E.ge e S k a m →
    imm_safe_t S E e w k a m ∨
    ∃ C a1 t a1' m', context .RV k C ∧ a = C a1 ∧ rred E.ge S a1 m t a1' m' ∧
      ∀ w', ¬ Determinism.possible_trace w t w' := by
  intro k a m
  intro h
  cases h
  case imm_safe_val => exact Or.inl (.imm_safe_t_val _ _ _)
  case imm_safe_loc => exact Or.inl (.imm_safe_t_loc _ _ _ _ _)
  case imm_safe_lred =>
      exact Or.inl (.imm_safe_t_lred _ _ _ _ _ _ (by assumption) (by assumption))
  case imm_safe_rred =>
      rename_i C a0 t a' m' hctx hred
      by_cases hp : ∃ w2, Determinism.possible_trace w t w2
      · obtain ⟨w2, hw⟩ := hp
        exact Or.inl (.imm_safe_t_rred _ _ _ _ _ _ _ w2 (by assumption) hw (by assumption))
      · exact Or.inr ⟨C, a0, t, a', m', (by assumption), rfl, (by assumption),
                      fun w2 hw => hp ⟨w2, hw⟩⟩
  case imm_safe_callred =>
      exact Or.inl (.imm_safe_t_callred _ _ _ _ _ _ _ (by assumption) (by assumption))


/-- A state can "crash the world" if it can make an observable transition
  whose trace is not accepted by the external world. -/

def can_crash_world (S : ExtSpec) (ge : genv) (w : Determinism.world) (st : state) : Prop :=
  ∃ t st', step ge S st t st' ∧ ∀ w', ¬ Determinism.possible_trace w t w'


theorem not_imm_safe_t (S : ExtSpec) (E : ExecCtx) (e : env) (w : Determinism.world) :
    ∀ (K : kind) (C : expr → expr) (a : expr) (m : Mem.mem) (f : function) (k : cont),
    context K .RV C → ¬ imm_safe_t S E e w K a m →
    step E.ge S (.ExprState f (C a) k e m) E0 .Stuckstate ∨
    can_crash_world S E.ge w (.ExprState f (C a) k e m) := by
  intro K C a m f k
  intro hctx hns
  by_cases hsafe : imm_safe E.ge e S K a m
  · rcases imm_safe_imm_safe_t S E e w K a m hsafe with hA | ⟨C1, a1, t, a1', m', hA, hB, hD, hEE⟩
    · exact absurd hA hns
    · right
      refine ⟨t, .ExprState f (C (C1 a1')) k e m', ?_, hEE⟩
      subst hB
      exact Or.inl (.step_rred (fun x => C (C1 x)) f a1 k e m t a1' m' hD
        (context_compose _ _ _ hctx _ _ hA))
  · exact Or.inl (Or.inl (.step_stuck C f a k e m K hctx hsafe))


end EXPRS

/-! # Transitions over states. -/

def do_alloc_variables (E : ExecCtx) (e : env) (m : Mem.mem) : List (ident × type) → env × Mem.mem
  | [] => (e, m)
  | (id, ty) :: l' =>
      let (m1, b1) := Mem.alloc m 0 (sizeof E.ge.genv_cenv ty)
      do_alloc_variables E (e.set id (b1, ty)) m1 l'


theorem do_alloc_variables_sound (E : ExecCtx) :
    ∀ (l : List (ident × type)) (e : env) (m : Mem.mem),
      alloc_variables E.ge e m l (do_alloc_variables E e m l).1 (do_alloc_variables E e m l).2 := by
  intro l
  induction l with
  | nil => intro e m; exact .alloc_variables_nil e m
  | cons a l ih =>
      intro e m
      obtain ⟨id, ty⟩ := a
      rcases hal : Mem.alloc m 0 (sizeof E.ge.genv_cenv ty) with ⟨m1, b1⟩
      simp only [do_alloc_variables, hal]
      exact .alloc_variables_cons e m id ty l m1 b1 _ _ hal (ih _ _)


theorem do_alloc_variables_complete (E : ExecCtx) :
    ∀ (e1 : env) (m1 : Mem.mem) (l : List (ident × type)) (e2 : env) (m2 : Mem.mem),
    alloc_variables E.ge e1 m1 l e2 m2 → do_alloc_variables E e1 m1 l = (e2, m2) := by
  intro e1 m1 l e2 m2
  intro h
  induction h with
  | alloc_variables_nil e m => rfl
  | alloc_variables_cons e m id ty vars m1 b1 m2 e2 hal _ ih =>
      simp only [do_alloc_variables, hal]; exact ih


def sem_bind_parameters (E : ExecCtx) (w : Determinism.world) (e : env) (m : Mem.mem) :
    List (ident × type) → List val → Option Mem.mem
  | [], [] => some m
  | (id, ty) :: params, v1 :: lv =>
      match e.get id with
      | some (b, ty') =>
          if ty == ty' then
            match do_assign_loc E w ty m b Ptrofs.zero .Full v1 with
            | some (_, [], m1, _) => sem_bind_parameters E w e m1 params lv
            | _ => none
          else none
      | none => none
  | _, _ => none


theorem sem_bind_parameters_sound (E : ExecCtx) :
    ∀ (w : Determinism.world) (e : env) (m : Mem.mem) (l : List (ident × type)) (lv : List val)
      (m' : Mem.mem),
    sem_bind_parameters E w e m l lv = some m' → bind_parameters E.ge e m l lv m' := by
  intro w e m l lv m'
  induction l generalizing m lv with
  | nil =>
      intro h
      cases lv with
      | nil => simp only [sem_bind_parameters] at h; cases h; exact .bind_parameters_nil _
      | cons _ _ => simp [sem_bind_parameters] at h
  | cons a l ih =>
      intro h
      obtain ⟨id, ty⟩ := a
      cases lv with
      | nil => simp [sem_bind_parameters] at h
      | cons v1 lv =>
          simp only [sem_bind_parameters] at h
          split at h
          case h_1 =>
            rename_i b ty' hget
            split at h
            · rename_i hty
              simp only [beq_iff_eq] at hty
              subst hty
              split at h
              case h_1 =>
                rename_i w2 m1 v2 hda
                obtain ⟨has, _⟩ :=
                  do_assign_loc_sound E w ty m b Ptrofs.zero .Full v1 w2 E0 m1 v2 hda
                exact .bind_parameters_cons _ id ty l v1 lv v2 b m1 m' hget has (ih _ _ h)
              all_goals simp at h
            · simp at h
          all_goals simp at h


theorem sem_bind_parameters_complete (E : ExecCtx) :
    ∀ (w : Determinism.world) (e : env) (m : Mem.mem) (l : List (ident × type)) (lv : List val)
      (m' : Mem.mem),
    bind_parameters E.ge e m l lv m' → sem_bind_parameters E w e m l lv = some m' := by
  intro w e m l lv m'
  intro h
  induction h with
  | bind_parameters_nil m => rfl
  | bind_parameters_cons m id ty params v1 vl v1' b m1 m2 hget has _ ih =>
      have hda := do_assign_loc_complete E w ty m b Ptrofs.zero .Full v1 w E0 m1 v1'
                    has (.possible_trace_nil _)
      simp only [sem_bind_parameters, hget, BEq.rfl, if_true, hda, E0]
      exact ih


inductive transition where
  | TR (rule : String) (t : trace) (S' : state)


def expr_final_state (f : function) (k : cont) (e : env) (Crd : (expr → expr) × reduction) :
    transition :=
  match Crd.2 with
  | .Lred rule a m => .TR rule E0 (.ExprState f (Crd.1 a) k e m)
  | .Rred rule a m t => .TR rule t (.ExprState f (Crd.1 a) k e m)
  | .Callred rule fd vargs ty m => .TR rule E0 (.Callstate fd vargs (.Kcall f e Crd.1 ty k) m)
  | .Stuckred => .TR "step_stuck" E0 .Stuckstate


-- Rocq: Local Open Scope list_monad_scope.

def ret (rule : String) (S : state) : List transition := [.TR rule E0 S]


def do_step (E : ExecCtx) (w : Determinism.world) (s : state) : List transition :=
  match s with
  | .ExprState f a k e m =>
      match is_val a with
      | some (v, ty) =>
          match k with
          | .Kdo k => ret "step_do_2" (.State f .Sskip k e m)
          | .Kifthenelse s1 s2 k =>
              match bool_val v ty m with
              | none => []
              | some b => ret "step_ifthenelse_2" (.State f (if b then s1 else s2) k e m)
          | .Kwhile1 x s k =>
              match bool_val v ty m with
              | none => []
              | some b =>
                  if b then ret "step_while_true" (.State f s (.Kwhile2 x s k) e m)
                  else ret "step_while_false" (.State f .Sskip k e m)
          | .Kdowhile2 x s k =>
              match bool_val v ty m with
              | none => []
              | some b =>
                  if b then ret "step_dowhile_true" (.State f (.Sdowhile x s) k e m)
                  else ret "step_dowhile_false" (.State f .Sskip k e m)
          | .Kfor2 a2 a3 s k =>
              match bool_val v ty m with
              | none => []
              | some b =>
                  if b then ret "step_for_true" (.State f s (.Kfor3 a2 a3 s k) e m)
                  else ret "step_for_false" (.State f .Sskip k e m)
          | .Kreturn k =>
              match sem_cast v ty f.fn_return m with
              | none => []
              | some v' =>
                  match Mem.free_list m (blocks_of_env E.ge e) with
                  | none => []
                  | some m' => ret "step_return_2" (.Returnstate v' (call_cont k) m')
          | .Kswitch1 sl k =>
              match sem_switch_arg v ty with
              | none => []
              | some n =>
                  ret "step_expr_switch"
                    (.State f (seq_of_labeled_statement (select_switch n sl)) (.Kswitch2 k) e m)
          | _ => []
      | none => (step_expr E e w .RV a m).map (expr_final_state f k e)

  | .State f (.Sdo x) k e m => ret "step_do_1" (.ExprState f x (.Kdo k) e m)
  | .State f (.Ssequence s1 s2) k e m => ret "step_seq" (.State f s1 (.Kseq s2 k) e m)
  | .State f .Sskip (.Kseq s k) e m => ret "step_skip_seq" (.State f s k e m)
  | .State f .Scontinue (.Kseq _ k) e m => ret "step_continue_seq" (.State f .Scontinue k e m)
  | .State f .Sbreak (.Kseq _ k) e m => ret "step_break_seq" (.State f .Sbreak k e m)

  | .State f (.Sifthenelse a s1 s2) k e m =>
      ret "step_ifthenelse_1" (.ExprState f a (.Kifthenelse s1 s2 k) e m)

  | .State f (.Swhile x s) k e m => ret "step_while" (.ExprState f x (.Kwhile1 x s k) e m)
  | .State f .Sskip (.Kwhile2 x s k) e m =>
      ret "step_skip_or_continue_while" (.State f (.Swhile x s) k e m)
  | .State f .Scontinue (.Kwhile2 x s k) e m =>
      ret "step_skip_or_continue_while" (.State f (.Swhile x s) k e m)
  | .State f .Sbreak (.Kwhile2 _ _ k) e m => ret "step_break_while" (.State f .Sskip k e m)

  | .State f (.Sdowhile a s) k e m => ret "step_dowhile" (.State f s (.Kdowhile1 a s k) e m)
  | .State f .Sskip (.Kdowhile1 x s k) e m =>
      ret "step_skip_or_continue_dowhile" (.ExprState f x (.Kdowhile2 x s k) e m)
  | .State f .Scontinue (.Kdowhile1 x s k) e m =>
      ret "step_skip_or_continue_dowhile" (.ExprState f x (.Kdowhile2 x s k) e m)
  | .State f .Sbreak (.Kdowhile1 _ _ k) e m => ret "step_break_dowhile" (.State f .Sskip k e m)

  | .State f (.Sfor a1 a2 a3 s) k e m =>
      @ite _ (a1 = .Sskip) (is_skip a1) (ret "step_for" (.ExprState f a2 (.Kfor2 a2 a3 s k) e m))
        (ret "step_for_start" (.State f a1 (.Kseq (.Sfor .Sskip a2 a3 s) k) e m))
  | .State f .Sskip (.Kfor3 a2 a3 s k) e m =>
      ret "step_skip_or_continue_for3" (.State f a3 (.Kfor4 a2 a3 s k) e m)
  | .State f .Scontinue (.Kfor3 a2 a3 s k) e m =>
      ret "step_skip_or_continue_for3" (.State f a3 (.Kfor4 a2 a3 s k) e m)
  | .State f .Sbreak (.Kfor3 _ _ _ k) e m => ret "step_break_for3" (.State f .Sskip k e m)
  | .State f .Sskip (.Kfor4 a2 a3 s k) e m =>
      ret "step_skip_for4" (.State f (.Sfor .Sskip a2 a3 s) k e m)

  | .State _ (.Sreturn none) k e m =>
      match Mem.free_list m (blocks_of_env E.ge e) with
      | none => []
      | some m' => ret "step_return_0" (.Returnstate .Vundef (call_cont k) m')
  | .State f (.Sreturn (some x)) k e m => ret "step_return_1" (.ExprState f x (.Kreturn k) e m)
  | .State _ .Sskip k@(.Kstop) e m =>
      match Mem.free_list m (blocks_of_env E.ge e) with
      | none => []
      | some m' => ret "step_skip_call" (.Returnstate .Vundef k m')
  | .State _ .Sskip k@(.Kcall _ _ _ _ _) e m =>
      match Mem.free_list m (blocks_of_env E.ge e) with
      | none => []
      | some m' => ret "step_skip_call" (.Returnstate .Vundef k m')

  | .State f (.Sswitch x sl) k e m => ret "step_switch" (.ExprState f x (.Kswitch1 sl k) e m)
  | .State f .Sskip (.Kswitch2 k) e m => ret "step_skip_break_switch" (.State f .Sskip k e m)
  | .State f .Sbreak (.Kswitch2 k) e m => ret "step_skip_break_switch" (.State f .Sskip k e m)
  | .State f .Scontinue (.Kswitch2 k) e m =>
      ret "step_continue_switch" (.State f .Scontinue k e m)

  | .State f (.Slabel _ s) k e m => ret "step_label" (.State f s k e m)
  | .State f (.Sgoto lbl) k e m =>
      match find_label lbl f.fn_body (call_cont k) with
      | some (s', k') => ret "step_goto" (.State f s' k' e m)
      | none => []

  | .Callstate (.Internal f) vargs k m =>
      @ite _ (Coqlib.list_norepet (var_names f.fn_params ++ var_names f.fn_vars))
        (Coqlib.list_norepet_dec AST.ident_eq (var_names f.fn_params ++ var_names f.fn_vars))
        (let (e, m1) := do_alloc_variables E empty_env m (f.fn_params ++ f.fn_vars)
         match sem_bind_parameters E w e m1 f.fn_params vargs with
         | none => []
         | some m2 => ret "step_internal_function" (.State f f.fn_body k e m2))
        []
  | .Callstate (.External ef _ _ _) vargs k m =>
      match do_external E ef w vargs m with
      | none => []
      | some (_, t, v, m') => [.TR "step_external_function" t (.Returnstate v k m')]

  | .Returnstate v (.Kcall f e C ty k) m =>
      ret "step_returnstate" (.ExprState f (C (.Eval v ty)) k e m)

  | _ => []


-- Rocq: Ltac myinv := match goal with | [ |- In _ nil -> _ ] => let X := fresh "X" in intro X; elim X | [ |- In _ (ret _ _) -> _ ] => let X := fresh "X" in intro X; elim X; clear X; [let EQ := fresh "EQ" in intro EQ; unfold ret in EQ; inv EQ; myinv | myinv] | [ |- In _ (_ :: nil) -> _ ] => let X := fresh "X" in intro X; elim X; clear X; [let EQ := fresh "EQ" in intro EQ; inv EQ; myinv | myinv] | [ |- In _ (match ?x with Some _ => _ | None => _ end) -> _ ] => destruct x eqn:?; myinv | [ |- In _ (match ?x with false => _ | true => _ end) -> _ ] => destruct x eqn:?; myinv | [ |- In _ (match ?x with left _ => _ | right _ => _ end) -> _ ] => destruct x; myinv | _ => idtac end.

-- Rocq: Local Hint Extern 3 => exact I : core.

local macro "stepclose" hh:ident : tactic => `(tactic|
  first
    | (simp only [List.not_mem_nil] at $hh:ident)
    | (simp only [ret, List.mem_cons, List.not_mem_nil, or_false] at $hh:ident
       cases $hh:ident
       exact Or.inl (Or.inr (by constructor <;> first
         | assumption | (left; rfl) | (right; rfl) | (exact (isCallCont_iff _).1 ‹_›) | trivial | simp_all))))

theorem do_step_sound (S : ExtSpec) (E : ExecCtx)
    (do_external_function_sound : DoExternalFunctionSound E S)
    (do_external_function_complete : DoExternalFunctionComplete E S)
    (do_inline_assembly_sound : DoInlineAssemblySound E S)
    (do_inline_assembly_complete : DoInlineAssemblyComplete E S) :
    ∀ (w : Determinism.world) (st : state) (rule : String) (t : trace) (st' : state),
    (.TR rule t st') ∈ do_step E w st →
    step E.ge S st t st' ∨ (t = E0 ∧ st' = .Stuckstate ∧ can_crash_world S E.ge w st) := by
  intro w st rule t st'
  intro h
  simp only [do_step] at h
  split at h
  case h_1 =>
    -- `ExprState`
    split at h
    case h_1 =>
      -- the expression is already a value: these are `sstep` rules
      rename_i v ty hval
      have ha := is_val_inv _ _ _ hval
      subst ha
      split at h <;>
        first
          | stepclose h
          | (split at h <;>
              first | stepclose h | (split at h <;> stepclose h))
    case h_2 =>
      -- the expression reduces: the `estep` half
      rename_i f a k e0 m x0 hnv
      obtain ⟨⟨C, rd⟩, hin, hEq⟩ := List.mem_map.mp h
      obtain ⟨P, Q⟩ := step_expr_sound S E e0 w
          do_external_function_sound do_external_function_complete
          do_inline_assembly_sound do_inline_assembly_complete a .RV m
      obtain ⟨a', k', hCTX, hEQ, hRD⟩ := P C rd hin
      cases rd
      case Lred rule l' m' =>
          cases k'
          · simp only [expr_final_state] at hEq
            cases hEq
            subst hEQ
            exact Or.inl (Or.inl (.step_lred C f a' k e0 m l' m' hRD hCTX))
          · exact hRD.elim
      case Rred rule r' m' t0 =>
          cases k'
          · exact hRD.elim
          · obtain ⟨hr, w2, hpt⟩ := hRD
            simp only [expr_final_state] at hEq
            cases hEq
            subst hEQ
            exact Or.inl (Or.inl (.step_rred C f a' k e0 m _ r' m' hr hCTX))
      case Callred rule fd args tyres m' =>
          cases k'
          · exact hRD.elim
          · obtain ⟨hc, hm⟩ := hRD
            subst hm
            simp only [expr_final_state] at hEq
            cases hEq
            subst hEQ
            exact Or.inl (Or.inl (.step_call C f a' k e0 _ fd args tyres hc hCTX))
      case Stuckred =>
          simp only [expr_final_state] at hEq
          cases hEq
          subst hEQ
          cases k'
          · rcases not_imm_safe_t S E e0 w .LV C a' m f k hCTX hRD with hR | hR
            · exact Or.inl hR
            · exact Or.inr ⟨rfl, rfl, hR⟩
          · rcases not_imm_safe_t S E e0 w .RV C a' m f k hCTX hRD with hR | hR
            · exact Or.inl hR
            · exact Or.inr ⟨rfl, rfl, hR⟩
  case h_16 =>
    -- `Sfor`, guarded by `is_skip`
    split at h
    · rename_i hsk
      subst hsk
      stepclose h
    · rename_i hsk
      have hne := hsk
      simp only [ret, List.mem_cons, List.not_mem_nil, or_false] at h
      cases h
      exact Or.inl (Or.inr (.step_for_start _ _ _ _ _ _ _ _ hne))
  case h_31 =>
    -- `Callstate (Internal f)`
    split at h
    · rename_i hnr
      split at h
      · simp only [List.not_mem_nil] at h
      · rename_i m2 hbp
        simp only [ret, List.mem_cons, List.not_mem_nil, or_false] at h
        cases h
        exact Or.inl (Or.inr (.step_internal_function _ _ _ _ _ _ _
          hnr (do_alloc_variables_sound E _ _ _)
          (sem_bind_parameters_sound E w _ _ _ _ _ hbp)))
    · simp only [List.not_mem_nil] at h
  case h_32 =>
    -- `Callstate (External ef ...)`
    split at h
    · simp only [List.not_mem_nil] at h
    · rename_i w2 tr v2 m2 hext
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      cases h
      exact Or.inl (Or.inr (.step_external_function _ _ _ _ _ _ _ _ _ _
        (do_ef_external_sound E S
            do_external_function_sound
            do_inline_assembly_sound _ w _ _ _ _ _ _ hext).1))
  all_goals (first | stepclose h | (split at h <;> stepclose h))


/-- The auxiliary assertion inside Coq's `estep_not_val`: a context is either
    the identity or already forces its hole not to be a value. -/
private theorem context_not_val (b : expr) : ∀ {frm to : kind} {C : expr → expr}, context frm to C →
    (frm = to ∧ C = fun x => x) ∨ is_val (C b) = none
  | _, _, _, .ctx_top _ => Or.inl ⟨rfl, rfl⟩
  | _, _, _, .ctx_deref _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_field _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_rvalof _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_addrof _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_unop _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_binop_left _ _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_binop_right _ _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_cast _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_seqand _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_seqor _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_condition _ _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_assign_left _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_assign_right _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_assignop_left _ _ _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_assignop_right _ _ _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_postincr _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_call_left _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_call_right _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_builtin _ _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_comma _ _ _ _ _ => Or.inr rfl
  | _, _, _, .ctx_paren _ _ _ _ _ => Or.inr rfl


theorem estep_not_val (S : ExtSpec) (ge : genv) :
    ∀ (f : function) (a : expr) (k : cont) (e : env) (m : Mem.mem) (t : trace) (st : state),
    estep ge S (.ExprState f a k e m) t st → is_val a = none := by
  intro f a k e m t st
  intro h
  cases h
  case step_lred =>
      rename_i C a0 a' m' hctx hred
      rcases context_not_val a0 hctx with ⟨he, hC⟩ | hnv
      · subst hC; cases hred <;> rfl
      · exact hnv
  case step_rred =>
      rename_i C a0 a' m' hctx hred
      rcases context_not_val a0 hctx with ⟨he, hC⟩ | hnv
      · subst hC; cases hred <;> rfl
      · exact hnv
  case step_call =>
      rename_i C a0 fd vargs ty hctx hred
      rcases context_not_val a0 hctx with ⟨he, hC⟩ | hnv
      · subst hC; cases hred <;> rfl
      · exact hnv
  case step_stuck =>
      rename_i C a0 K hctx hns
      rcases context_not_val a0 hctx with ⟨he, hC⟩ | hnv
      · subst hC; subst he
        cases a0 <;> try rfl
        exact absurd (.imm_safe_val _ _ _) hns
      · exact hnv


theorem do_step_complete (S : ExtSpec) (E : ExecCtx)
    (do_external_function_sound : DoExternalFunctionSound E S)
    (do_external_function_complete : DoExternalFunctionComplete E S)
    (do_inline_assembly_sound : DoInlineAssemblySound E S)
    (do_inline_assembly_complete : DoInlineAssemblyComplete E S) :
    ∀ (w : Determinism.world) (st : state) (t : trace) (st' : state) (w' : Determinism.world),
    Determinism.possible_trace w t w' → step E.ge S st t st' →
    ∃ rule, (transition.TR rule t st') ∈ do_step E w st := by
  intro w st t st' w'
  intro hpt hstep
  cases hstep with
  | inl he =>
      cases he
      case step_lred =>
          rename_i C f a0 k0 e0 m0 a' m' hred hctx
          have hnv : is_val (C a0) = none :=
            estep_not_val S E.ge f (C a0) k0 e0 m0 E0 _
              (.step_lred C f a0 k0 e0 m0 a' m' hred hctx)
          obtain ⟨rule, hstep⟩ := lred_topred E e0 w a0 m0 a' m' hred
          refine ⟨rule, ?_⟩
          have hmem : (C, reduction.Lred rule a' m') ∈ step_expr E e0 w .RV (C a0) m0 :=
            step_expr_context E e0 w .LV .RV C hctx a0 m0 (fun x => x) _
              (by rw [hstep]; exact List.mem_cons_self)
          simp only [do_step, hnv]
          exact List.mem_map_of_mem hmem
      case step_rred =>
          rename_i C f a0 k0 e0 m0 a' m' hctx hred
          have hnv : is_val (C a0) = none :=
            estep_not_val S E.ge f (C a0) k0 e0 m0 t _
              (.step_rred C f a0 k0 e0 m0 t a' m' hred hctx)
          obtain ⟨rule, hstep⟩ := rred_topred S E e0 w do_external_function_complete
              do_inline_assembly_complete w' a0 m0 t a' m' hred hpt
          refine ⟨rule, ?_⟩
          have hmem : (C, reduction.Rred rule a' m' t) ∈ step_expr E e0 w .RV (C a0) m0 :=
            step_expr_context E e0 w .RV .RV C hctx a0 m0 (fun x => x) _
              (by rw [hstep]; exact List.mem_cons_self)
          simp only [do_step, hnv]
          exact List.mem_map_of_mem hmem
      case step_call =>
          rename_i C f a0 k0 e0 m0 fd vargs ty hred hctx
          have hnv : is_val (C a0) = none :=
            estep_not_val S E.ge f (C a0) k0 e0 m0 E0 _
              (.step_call C f a0 k0 e0 m0 fd vargs ty hred hctx)
          obtain ⟨rule, hstep⟩ := callred_topred E e0 w a0 fd vargs ty m0 hred
          refine ⟨rule, ?_⟩
          have hmem : (C, reduction.Callred rule fd vargs ty m0)
              ∈ step_expr E e0 w .RV (C a0) m0 :=
            step_expr_context E e0 w .RV .RV C hctx a0 m0 (fun x => x) _
              (by rw [hstep]; exact List.mem_cons_self)
          simp only [do_step, hnv]
          exact List.mem_map_of_mem hmem
      case step_stuck =>
          rename_i C f a0 k0 e0 m0 K hctx hns
          have hnv : is_val (C a0) = none :=
            estep_not_val S E.ge f (C a0) k0 e0 m0 E0 _
              (.step_stuck C f a0 k0 e0 m0 K hctx hns)
          obtain ⟨C', hin⟩ :=
            not_imm_safe_stuck_red S E e0 w
                do_external_function_sound do_external_function_complete
                do_inline_assembly_sound do_inline_assembly_complete m0 a0 K C hctx
              (fun hst => hns (imm_safe_t_imm_safe S E e0 w K a0 m0 hst))
          refine ⟨"step_stuck", ?_⟩
          simp only [do_step, hnv]
          exact List.mem_map_of_mem hin
  | inr hs =>
      cases hs
      case step_skip_or_continue_while =>
        rename_i hor; rcases hor with rfl | rfl <;>
          exact ⟨_, by simp only [do_step, ret]; exact List.Mem.head _⟩
      case step_skip_or_continue_dowhile =>
        rename_i hor; rcases hor with rfl | rfl <;>
          exact ⟨_, by simp only [do_step, ret]; exact List.Mem.head _⟩
      case step_skip_or_continue_for3 =>
        rename_i hor; rcases hor with rfl | rfl <;>
          exact ⟨_, by simp only [do_step, ret]; exact List.Mem.head _⟩
      case step_skip_break_switch =>
        rename_i hor; rcases hor with rfl | rfl <;>
          exact ⟨_, by simp only [do_step, ret]; exact List.Mem.head _⟩
      case step_for_start =>
        rename_i hne
        exact ⟨_, by
          simp only [do_step, ret, if_neg hne]
          exact List.Mem.head _⟩
      case step_skip_call =>
        rename_i f0 k0 e0 m0 m1 hk hfree
        cases k0 <;> simp only [Csem.is_call_cont] at hk <;>
          exact ⟨_, by simp only [do_step, ret, hfree]; exact List.Mem.head _⟩
      case step_internal_function =>
        rename_i hnr halloc hbind
        exact ⟨_, by
          simp only [do_step, ret, if_pos hnr,
            do_alloc_variables_complete E _ _ _ _ _ halloc,
            sem_bind_parameters_complete E w _ _ _ _ _ hbind]
          exact List.Mem.head _⟩
      case step_external_function =>
        rename_i hec
        exact ⟨_, by
          simp only [do_step,
            do_ef_external_complete E S
                do_external_function_complete
                do_inline_assembly_complete _ w _ _ w' _ _ _ hec hpt]
          exact List.Mem.head _⟩
      all_goals
        exact ⟨_, by simp only [do_step, ret, is_val, *]; exact List.Mem.head _⟩


end EXEC

-- Rocq: Local Open Scope option_monad_scope.

/-- The world after a transition, needed by the driver: `do_step` hides it
    inside the reduction, so we recompute it the way `Interp.ml` does. -/
def worldOfTransition (w : Determinism.world) (t : trace) : Determinism.world :=
  t.foldl (fun w ev =>
    match ev with
    | .Event_vload chunk id ofs _ =>
        match Determinism.nextworld_vload w chunk id ofs with
        | some (_, w') => w'
        | none => w
    | .Event_vstore chunk id ofs v =>
        match Determinism.nextworld_vstore w chunk id ofs v with
        | some w' => w'
        | none => w
    | .Event_syscall name args _ =>
        match Determinism.nextworld_io w name args with
        | some (_, w') => w'
        | none => w
    | .Event_annot _ _ => w) w


def do_initial_state (p : program) : Option (genv × state) :=
  let ge := globalenv p
  match Genv.init_mem (program_of_program p) with
  | none => none
  | some m0 =>
      match Genv.find_symbol ge.genv_genv p.prog_main with
      | none => none
      | some b =>
          match Genv.find_funct_ptr ge.genv_genv b with
          | none => none
          | some f =>
              if type_of_fundef f == Tfunction [] type_int32s cc_default then
                some (ge, .Callstate f [] .Kstop m0)
              else none


def at_final_state : state → Option I32
  | .Returnstate (.Vint r) .Kstop _ => some r
  | _ => none




end CompCert.Cexec

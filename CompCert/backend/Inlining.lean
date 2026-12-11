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
import CompCert.lib.Wfsimpl
import CompCert.lib.Maps
import CompCert.common.Errors
import CompCert.backend.RTL

-- Lean port of CompCert 3.17 backend/Inlining.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Inlining

/-! RTL function inlining -/

-- Rocq: Require Import Coqlib Wfsimpl Maps Errors Integers.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Op Registers RTL.
open CompCert.Coqlib CompCert.Wfsimpl CompCert.Maps CompCert.Errors CompCert.Integers CompCert.AST
  CompCert.Linking CompCert.Op CompCert.Registers CompCert.RTL

/-! ## Environment of inlinable functions -/

/-! We maintain a mapping from function names to their definitions.
  In this mapping, we only include internal functions that are eligible for
  inlining, as determined by the external heuristic
  `should_inline`. -/

abbrev funenv : Type := PTree.t function

def size_fenv (fenv : funenv) := PTree_Properties.cardinal fenv

/-! Lean: Rocq's `Parameter`s `inlining_info`, `inlining_analysis` and `should_inline` are
implemented in OCaml (`backend/Inliningaux.ml`). In the port, the analysis runs outside Lean (the
`Inliningaux` candidate exporter) and produces the set of identifiers eligible for inlining:
`inlining_info` is that set, `should_inline io id f` tests membership, and `inlining_analysis` is
an argument of `funenv_program` and `transf_program` (EXCEPTIONS rows). -/

abbrev inlining_info : Type := PTree.t Unit  /- abstract type, implemented on the Caml side -/

def should_inline (io : inlining_info) (id : AST.ident) (_f : function) : Bool :=
  (PTree.get id io).isSome

def add_globdef (io : inlining_info) (fenv : funenv) (idg : AST.ident × AST.globdef fundef Unit) :
    funenv :=
  match idg with
  | (id, .Gfun (.Internal f)) =>
      if should_inline io id f
      then PTree.set id f fenv
      else PTree.remove id fenv
  | (id, _) =>
      PTree.remove id fenv

def funenv_program (inlining_analysis : program → inlining_info) (p : program) : funenv :=
  let io := inlining_analysis p
  List.foldl (add_globdef io) (PTree.empty : PTree.t function) p.prog_defs

/-! # State monad -/

/-- To construct incrementally the CFG of a function after inlining,
  we use a state monad similar to that used in module `RTLgen`.
  It records the current state of the CFG, plus counters to generate
  fresh pseudo-registers and fresh CFG nodes.  It also records the
  stack size needed for the inlined function. -/
structure state : Type where
  mkstate ::
  st_nextreg : positive                 -- last used pseudo-register
  st_nextnode : positive                -- last used CFG node
  st_code : code                        -- current CFG
  st_stksize : Int                      -- current stack size

/-- Monotone evolution of the state. -/
inductive sincr (s1 s2 : state) : Prop where
  | Sincr (NEXTREG : Ple s1.st_nextreg s2.st_nextreg)
          (NEXTNODE : Ple s1.st_nextnode s2.st_nextnode)
          (STKSIZE : s1.st_stksize ≤ s2.st_stksize)

theorem sincr_refl : ∀ s, sincr s s := by
  intro s; exact .Sincr (Nat.le_refl _) (Nat.le_refl _) (Int.le_refl _)

theorem sincr_trans : ∀ s1 s2 s3, sincr s1 s2 → sincr s2 s3 → sincr s1 s3 := by
  intro s1 s2 s3 h1 h2
  cases h1 with
  | Sincr r1 n1 k1 =>
  cases h2 with
  | Sincr r2 n2 k2 =>
  exact .Sincr (Nat.le_trans r1 r2) (Nat.le_trans n1 n2) (Int.le_trans k1 k2)

/-- Dependently-typed state monad, ensuring that the final state is
  greater or equal (in the sense of predicate `sincr` above) than
  the initial state. -/
inductive res {A : Type} {s : state} : Type where
  | R (x : A) (s' : state) (I : sincr s s')

def mon (A : Type) : Type := ∀ (s : state), @res A s

/-! Operations on this monad. -/

def ret {A : Type} (x : A) : mon A :=
  fun s => .R x s (sincr_refl s)

def bind {A B : Type} (x : mon A) (f : A → mon B) : mon B :=
  fun s1 => match x s1 with
    | .R vx s2 I1 =>
              match f vx s2 with
              | .R vy s3 I2 =>
                .R vy s3 (sincr_trans s1 s2 s3 I1 I2)

-- Rocq: Notation "'do' X <- A ; B" := (bind A (fun X => B)).
-- Lean: written `bind A fun X => B` (Lean's `do` is reserved).

def initstate :=
  state.mkstate 1 1 (PTree.empty : PTree.t instruction) 0

-- Lean: Rocq's `Program Definition`s give their obligations as terms.
def set_instr (pc : node) (i : instruction) : mon Unit :=
  fun s =>
    .R ()
      (state.mkstate s.st_nextreg s.st_nextnode (PTree.set pc i s.st_code) s.st_stksize)
      (.Sincr (Nat.le_refl _) (Nat.le_refl _) (Int.le_refl _))

-- Lean: Rocq's `Pos.succ pc` is `pc + 1` (`positive` is `Nat`).
def add_instr (i : instruction) : mon node :=
  fun s =>
    let pc := s.st_nextnode
    .R pc
      (state.mkstate s.st_nextreg (pc + 1) (PTree.set pc i s.st_code) s.st_stksize)
      (.Sincr (Nat.le_refl _) (Nat.le_succ _) (Int.le_refl _))

def reserve_nodes (numnodes : positive) : mon positive :=
  fun s =>
    .R s.st_nextnode
      (state.mkstate s.st_nextreg (s.st_nextnode + numnodes) s.st_code s.st_stksize)
      (.Sincr (Nat.le_refl _) (Nat.le_add_right _ _) (Int.le_refl _))

def reserve_regs (numregs : positive) : mon positive :=
  fun s =>
    .R s.st_nextreg
      (state.mkstate (s.st_nextreg + numregs) s.st_nextnode s.st_code s.st_stksize)
      (.Sincr (Nat.le_add_right _ _) (Nat.le_refl _) (Int.le_refl _))

def request_stack (sz : Int) : mon Unit :=
  fun s =>
    .R ()
      (state.mkstate s.st_nextreg s.st_nextnode s.st_code (max s.st_stksize sz))
      (.Sincr (Nat.le_refl _) (Nat.le_refl _) (Int.le_max_left _ _))

-- Lean: the obligation of Rocq's `ptree_mfold` (proved with `PTree_Properties.fold_rec`).
private theorem ptree_mfold_incr {A : Type} (f : positive → A → mon Unit) (t : PTree.t A)
    (s : state) :
    sincr s (PTree.fold (fun s1 k v => match f k v s1 with | .R _ s2 _ => s2) t s) := by
  apply PTree_Properties.fold_rec (P := fun _ a => sincr s a)
  · intro _ _ _ _ h; exact h
  · exact sincr_refl s
  · intro _ a k v _ _ h
    match hf : f k v a with
    | .R _ s2 I => exact sincr_trans _ _ _ h I

def ptree_mfold {A : Type} (f : positive → A → mon Unit) (t : PTree.t A) : mon Unit :=
  fun s =>
    .R ()
      (PTree.fold (fun s1 k v => match f k v s1 with | .R _ s2 _ => s2) t s)
      (ptree_mfold_incr f t s)

/-! ## Inlining contexts -/

/-- A context describes how to insert the CFG for a source function into
  the CFG for the function after inlining:
- a source instruction at PC `n` is relocated to PC `n + ctx.(dpc)`;
- all pseudo-registers of this instruction are shifted by `ctx.(dreg)`;
- all stack references are shifted by `ctx.(dstk)`;
- "return" instructions are transformed into "return" or "move" instructions
  as governed by `ctx.(retinfo)`.
-/
structure context : Type where
  mkcontext ::
  dpc : positive                        -- offset for PCs
  dreg : positive                       -- offset for pseudo-regs
  dstk : Int                            -- offset for stack references
  mreg : positive                       -- max pseudo-reg number
  mstk : Int                            -- original stack block size
  retinfo : Option (node × reg)         -- where to branch on return
                                        -- and deposit return value

/-! The following functions "shift" (relocate) PCs, registers, operations, etc. -/

-- Lean: Rocq's `Pos.pred (Pos.add p amount)`, with the guard `p = 0` (P3): `0` is not a
-- `positive`; it is mapped to itself, as `PTree` ignores it (EXCEPTIONS row).
def shiftpos (p amount : positive) : positive :=
  if p = 0 then 0 else Nat.pred (p + amount)

def spc (ctx : context) (pc : node) := shiftpos pc ctx.dpc

def sreg (ctx : context) (r : reg) := shiftpos r ctx.dreg

def sregs (ctx : context) (rl : List reg) := List.map (sreg ctx) rl

def sros (ctx : context) (ros : reg ⊕ AST.ident) := sum_left_map (sreg ctx) ros

def sop (ctx : context) (op : operation) :=
  shift_stack_operation ctx.dstk op

def saddr (ctx : context) (addr : addressing) :=
  shift_stack_addressing ctx.dstk addr

def sbuiltinarg (ctx : context) (a : AST.builtin_arg reg) : AST.builtin_arg reg :=
  match a with
  | .BA x => .BA (sreg ctx x)
  | .BA_loadstack chunk ofs => .BA_loadstack chunk (Ptrofs.add ofs (Ptrofs.repr ctx.dstk))
  | .BA_addrstack ofs => .BA_addrstack (Ptrofs.add ofs (Ptrofs.repr ctx.dstk))
  | .BA_splitlong hi lo => .BA_splitlong (sbuiltinarg ctx hi) (sbuiltinarg ctx lo)
  | .BA_addptr a1 a2 => .BA_addptr (sbuiltinarg ctx a1) (sbuiltinarg ctx a2)
  | _ => a

def sbuiltinres (ctx : context) (a : AST.builtin_res reg) : AST.builtin_res reg :=
  match a with
  | .BR x => .BR (sreg ctx x)
  | _    => .BR_none

/-- The initial context, used to copy the CFG of a toplevel function. -/
def initcontext (dpc dreg nreg : positive) (sz : Int) : context :=
  { dpc := dpc,
    dreg := dreg,
    dstk := 0,
    mreg := nreg,
    mstk := max sz 0,
    retinfo := none }

/-- The context used to inline a call to another function. -/
def min_alignment (sz : Int) : Int :=
  if sz ≤ 1 then 1
  else if sz ≤ 2 then 2
  else if sz ≤ 4 then 4 else 8

def callcontext (ctx : context)
                (dpc dreg nreg : positive) (sz : Int)
                (retpc : node) (retreg : reg) : context :=
  { dpc := dpc,
    dreg := dreg,
    dstk := align (ctx.dstk + ctx.mstk) (min_alignment sz),
    mreg := nreg,
    mstk := max sz 0,
    retinfo := some (spc ctx retpc, sreg ctx retreg) }

/-- The context used to inline a tail call to another function. -/
def tailcontext (ctx : context) (dpc dreg nreg : positive) (sz : Int) : context :=
  { dpc := dpc,
    dreg := dreg,
    dstk := align ctx.dstk (min_alignment sz),
    mreg := nreg,
    mstk := max sz 0,
    retinfo := ctx.retinfo }

/-! ## Recursive expansion and copying of a CFG -/

/-- Insert "move" instructions to copy the arguments of an inlined
    function into its parameters. -/
def add_moves (srcs dsts : List reg) (succ : node) : mon node :=
  match srcs, dsts with
  | s1 :: sl, d1 :: dl =>
      bind (add_instr (.Iop .Omove [s1] d1 succ)) fun n =>
      add_moves sl dl n
  | _, _ =>
      ret succ

/-! To prevent infinite inlining of a recursive function, when we
  inline the body of a function `f`, this function is removed from the
  environment of inlinable functions and therefore becomes ineligible
  for inlining.  This decreases the size (number of entries) of the
  environment and guarantees termination.  Inlining is, therefore,
  presented as a well-founded recursion over the size of the environment. -/

section EXPAND_CFG

variable (fenv : funenv)

/-! The `rec` parameter is the recursor: `rec fenv' P ctx f` copies
  the body of function `f`, with inline expansion within, as governed
  by context `ctx`.  It can only be called for function environments
  `fenv'` strictly smaller than the current environment `fenv`. -/

variable (rec : ∀ fenv', size_fenv fenv' < size_fenv fenv → context → function → mon Unit)

/-- Given a register-or-symbol `ros`, can we inline the corresponding call? -/
inductive inline_decision (ros : reg ⊕ AST.ident) : Type where
  | Cannot_inline
  | Can_inline (id : AST.ident) (f : function) (P : ros = .inr id) (Q : PTree.get id fenv = some f)

-- Rocq: Arguments Cannot_inline {ros}.
-- Rocq: Arguments Can_inline {ros}.
-- Lean: the parameters `fenv ros` of the constructors are implicit.

def can_inline (ros : reg ⊕ AST.ident) : inline_decision fenv ros :=
  match ros with
  | .inl _r => .Cannot_inline
  | .inr id => match h : PTree.get id fenv with
    | some f => .Can_inline id f rfl h
    | none => .Cannot_inline

/-- Inlining of a call to function `f`.  An appropriate context is
  created, then the CFG of `f` is recursively copied, then moves
  are inserted to copy the arguments of the call to the parameters of `f`. -/
def inline_function (ctx : context) (id : AST.ident) (f : function)
                    (P : PTree.get id fenv = some f)
                    (args : List reg)
                    (retpc : node) (retreg : reg) : mon node :=
  let npc := max_pc_function f
  let nreg := max_reg_function f
  bind (reserve_nodes npc) fun dpc =>
  bind (reserve_regs nreg) fun dreg =>
  let ctx' := callcontext ctx dpc dreg nreg f.fn_stacksize retpc retreg
  bind (rec (PTree.remove id fenv) (PTree_Properties.cardinal_remove id fenv f P) ctx' f) fun _x =>
  add_moves (sregs ctx args) (sregs ctx' f.fn_params) (spc ctx' f.fn_entrypoint)

/-- Inlining of a tail call to function `f`.  Similar to `inline_function`,
  but the new context is different. -/
def inline_tail_function (ctx : context) (id : AST.ident) (f : function)
                         (P : PTree.get id fenv = some f)
                         (args : List reg) : mon node :=
  let npc := max_pc_function f
  let nreg := max_reg_function f
  bind (reserve_nodes npc) fun dpc =>
  bind (reserve_regs nreg) fun dreg =>
  let ctx' := tailcontext ctx dpc dreg nreg f.fn_stacksize
  bind (rec (PTree.remove id fenv) (PTree_Properties.cardinal_remove id fenv f P) ctx' f) fun _x =>
  add_moves (sregs ctx args) (sregs ctx' f.fn_params) (spc ctx' f.fn_entrypoint)

/-- The instruction generated for a `Ireturn` instruction found in an
  inlined function body. -/
def inline_return (ctx : context) (or : Option reg) (retinfo : node × reg) : instruction :=
  match retinfo, or with
  | (retpc, retreg), some r => .Iop .Omove [sreg ctx r] retreg retpc
  | (retpc, _retreg), none   => .Inop retpc

/-- Expansion and copying of an instruction.  For most instructions,
  its registers and successor PC are shifted as per the context `ctx`,
  then the instruction is inserted in the final CFG at its final position
  `spc ctx pc`.

  `Icall` instructions are either replaced by a "goto" to the expansion
  of the called function, or shifted as described above.

  `Itailcall` instructions are similar, with one additional case.  If
  the `Itailcall` occurs in the body of an inlined function, and
  cannot be inlined itself, it must be turned into an `Icall`
  instruction that branches to the return point of the inlined
  function.

  Finally, `Ireturn` instructions within an inlined function are
  turned into a "move" or "goto" that stores the result, if any,
  into the destination register, then branches back to the successor
  of the inlined call. -/
def expand_instr (ctx : context) (pc : node) (i : instruction) : mon Unit :=
  match i with
  | .Inop s =>
      set_instr (spc ctx pc) (.Inop (spc ctx s))
  | .Iop op args res s =>
      set_instr (spc ctx pc)
                (.Iop (sop ctx op) (sregs ctx args) (sreg ctx res) (spc ctx s))
  | .Iload chunk addr args dst s =>
      set_instr (spc ctx pc)
                (.Iload chunk (saddr ctx addr) (sregs ctx args) (sreg ctx dst) (spc ctx s))
  | .Istore chunk addr args src s =>
      set_instr (spc ctx pc)
                (.Istore chunk (saddr ctx addr) (sregs ctx args) (sreg ctx src) (spc ctx s))
  | .Icall sg ros args res s =>
      match can_inline fenv ros with
      | .Cannot_inline =>
          set_instr (spc ctx pc)
                    (.Icall sg (sros ctx ros) (sregs ctx args) (sreg ctx res) (spc ctx s))
      | .Can_inline id f _P Q =>
          bind (inline_function fenv rec ctx id f Q args s res) fun n =>
          set_instr (spc ctx pc) (.Inop n)
  | .Itailcall sg ros args =>
      match can_inline fenv ros with
      | .Cannot_inline =>
          match ctx.retinfo with
          | none =>
              set_instr (spc ctx pc)
                        (.Itailcall sg (sros ctx ros) (sregs ctx args))
          | some (rpc, rreg) =>
              set_instr (spc ctx pc)
                        (.Icall sg (sros ctx ros) (sregs ctx args) rreg rpc)
      | .Can_inline id f _P Q =>
          bind (inline_tail_function fenv rec ctx id f Q args) fun n =>
          set_instr (spc ctx pc) (.Inop n)
  | .Ibuiltin ef args res s =>
      set_instr (spc ctx pc)
                (.Ibuiltin ef (List.map (sbuiltinarg ctx) args) (sbuiltinres ctx res) (spc ctx s))
  | .Icond cond args s1 s2 =>
      set_instr (spc ctx pc)
                (.Icond cond (sregs ctx args) (spc ctx s1) (spc ctx s2))
  | .Ijumptable r tbl =>
      set_instr (spc ctx pc)
                (.Ijumptable (sreg ctx r) (List.map (spc ctx) tbl))
  | .Ireturn or =>
      match ctx.retinfo with
      | none =>
          set_instr (spc ctx pc) (.Ireturn (option_map (sreg ctx) or))
      | some rinfo =>
          set_instr (spc ctx pc) (inline_return ctx or rinfo)

/-- The expansion of a function `f` iteratively expands all its
  instructions, after recording how much stack it needs. -/
def expand_cfg_rec (ctx : context) (f : function) : mon Unit :=
  bind (request_stack (ctx.dstk + ctx.mstk)) fun _x =>
  ptree_mfold (expand_instr fenv rec ctx) f.fn_code

end EXPAND_CFG

/-- Here we "tie the knot" of the recursion, taking the fixpoint
  of `expand_cfg_rec`. -/
def expand_cfg := Fixm size_fenv expand_cfg_rec

-- Lean: the executable form of `expand_cfg` (Lean's compiled well-founded recursion), used by the
-- compiler instead of `Fixm` through the `@[csimp]` equation `expand_cfg_eq_expand_cfg_loop`.
private def expand_cfg_loop (fenv : funenv) (ctx : context) (f : function) : mon Unit :=
  expand_cfg_rec fenv (fun fenv' _h ctx' f' => expand_cfg_loop fenv' ctx' f') ctx f
termination_by size_fenv fenv
decreasing_by assumption

-- Lean: `expand_cfg` computes as `expand_cfg_loop` (compiler replacement, proved).
@[csimp] private theorem expand_cfg_eq_expand_cfg_loop : @expand_cfg = @expand_cfg_loop := by
  funext fenv
  induction fenv using (InvImage.wf size_fenv Nat.lt_wfRel.wf).induction with
  | h fenv ih =>
    funext ctx f
    rw [expand_cfg, unroll_Fixm, expand_cfg_loop]
    congr 1
    funext fenv' h
    exact ih fenv' h

/-- Start of the recursion: copy and inline function `f` in the
  initial context. -/
def expand_function (fenv : funenv) (f : function) : mon context :=
  let npc := max_pc_function f
  let nreg := max_reg_function f
  bind (reserve_nodes npc) fun dpc =>
  bind (reserve_regs nreg) fun dreg =>
  let ctx := initcontext dpc dreg nreg f.fn_stacksize
  bind (expand_cfg fenv ctx f) fun _x =>
  ret ctx

/-! ## Inlining in functions and whole programs. -/

-- Rocq: Local Open Scope string_scope.

/-- Inlining can increase the size of the function's stack block.  We must
  make sure that the new size does not exceed `Ptrofs.max_unsigned`, otherwise
  address computations within the stack would overflow and produce incorrect
  results. -/
def transf_function (fenv : funenv) (f : function) : Errors.res function :=
  match expand_function fenv f initstate with
  | .R ctx s _ =>
  if s.st_stksize < Ptrofs.max_unsigned then
    Errors.OK (function.mkfunction f.fn_sig
                   (sregs ctx f.fn_params)
                   s.st_stksize
                   s.st_code
                   (spc ctx f.fn_entrypoint))
  else
    Errors.Error (Errors.msg "Inlining: stack too big")

def transf_fundef (fenv : funenv) (fd : fundef) : Errors.res fundef :=
  AST.transf_partial_fundef (transf_function fenv) fd

def transf_program (inlining_analysis : program → inlining_info) (p : program) :
    Errors.res program :=
  let fenv := funenv_program inlining_analysis p
  AST.transform_partial_program (transf_fundef fenv) p

-- Lean: kept public, used outside this file: driver/Compiler (`transf_c_program_match`, the input
-- of the positivity lemma), lean/support/RTLProgramPositiveProof and tools/rtlinliningcheck.lean.
/-- Lean-only: the inlining pass with a fixed candidate set (the former entry point). -/
def transfProgramWith (eligible : inlining_info) (p : program) : Errors.res program :=
  transf_program (fun _ => eligible) p

end CompCert.Inlining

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
import CompCert.backend.Registers
import CompCert.backend.CminorSel
import CompCert.backend.RTL

-- Lean port of CompCert 3.17 backend/RTLgen.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.RTLgen

/-! Translation from CminorSel to RTL. -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Errors.
-- Rocq: Require Import Maps.
-- Rocq: Require Import AST.
-- Rocq: Require Import Integers.
-- Rocq: Require Import Switch.
-- Rocq: Require Import Op.
-- Rocq: Require Import Registers.
-- Rocq: Require Import CminorSel.
-- Rocq: Require Import RTL.
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Integers CompCert.Switch CompCert.Op
  CompCert.Registers CompCert.CminorSel CompCert.RTL

-- Rocq: Local Open Scope string_scope.

/-! # Translation environments and state -/

/-- The translation functions are parameterized by the following
  compile-time environment, which maps CminorSel local variables and
  let-bound variables to RTL registers.   The mapping for local variables
  is computed from the CminorSel variable declarations at the beginning of
  the translation of a function, and does not change afterwards.
  The mapping for let-bound variables is initially empty and updated
  during translation of expressions, when crossing a `Elet` binding. -/
structure mapping : Type where
  mkmapping ::
  map_vars : PTree.t reg
  map_letvars : List reg

/-- The translation functions modify a global state, comprising the
  current state of the control-flow graph for the function being translated,
  as well as sources of fresh RTL registers and fresh CFG nodes. -/
structure state : Type where
  mkstate ::
  st_nextreg : positive
  st_nextnode : positive
  st_code : code
  st_wf : ∀ (pc : positive), Plt pc st_nextnode ∨ PTree.get pc st_code = none

/-- Operations over the global state satisfy a crucial monotonicity property:
  nodes are only added to the CFG, but are never removed nor their
  instructions are changed; similarly, fresh nodes and fresh registers
  are only consumed, but never reused.  This property is captured by
  the following predicate over states, which we show is a partial
  order. -/
inductive state_incr : state → state → Prop where
  | state_incr_intro :
    ∀ (s1 s2 : state),
    Ple s1.st_nextnode s2.st_nextnode →
    Ple s1.st_nextreg s2.st_nextreg →
    (∀ pc,
      PTree.get pc s1.st_code = none ∨ PTree.get pc s2.st_code = PTree.get pc s1.st_code) →
    state_incr s1 s2

theorem state_incr_refl :
  ∀ (s : state), state_incr s s := by
  intro s
  exact .state_incr_intro s s (Nat.le_refl _) (Nat.le_refl _) (fun _ => .inr rfl)

theorem state_incr_trans :
  ∀ (s1 s2 s3 : state), state_incr s1 s2 → state_incr s2 s3 → state_incr s1 s3 := by
  intro s1 s2 s3 h1 h2
  cases h1 with
  | state_incr_intro hn1 hr1 hc1 =>
  cases h2 with
  | state_incr_intro hn2 hr2 hc2 =>
  refine .state_incr_intro s1 s3 (Nat.le_trans hn1 hn2) (Nat.le_trans hr1 hr2) ?_
  intro pc
  rcases hc1 pc with h | h
  · exact .inl h
  · rcases hc2 pc with h' | h'
    · exact .inl (h ▸ h')
    · exact .inr (h'.trans h)

/-! ## The state and error monad -/

/-- The translation functions can fail to produce RTL code, for instance
  if a non-declared variable is referenced.  They must also modify
  the global state, adding new nodes to the control-flow graph and
  generating fresh temporary registers.  In a language like ML or Java,
  we would use exceptions to report errors and mutable data structures
  to modify the global state.  These luxuries are not available in Coq,
  however.  Instead, we use a monadic encoding of the translation:
  translation functions take the current global state as argument,
  and return either `Error msg` to denote an error,
  or `OK r s incr` to denote success.  `s` is the modified state, `r`
  the result value of the translation function.  and `incr` a proof
  that the final state is in the `state_incr` relation with the
  initial state.  In the error case, `msg` is an error message (see
  modules `Errors`) describing the problem.

  We now define this monadic encoding -- the ``state and error'' monad --
  as well as convenient syntax to express monadic computations. -/
inductive res (A : Type) (s : state) : Type where
  | Error : Errors.errmsg → res A s
  | OK : A → ∀ (s' : state), state_incr s s' → res A s

-- Rocq: Arguments OK [A s].
-- Rocq: Arguments Error [A s].
-- Lean: the parameters `A s` of the constructors are implicit.

def mon (A : Type) : Type := ∀ (s : state), res A s

def ret {A : Type} (x : A) : mon A :=
  fun (s : state) => .OK x s (state_incr_refl s)

def error {A : Type} (msg : Errors.errmsg) : mon A := fun (_s : state) => .Error msg

def bind {A B : Type} (f : mon A) (g : A → mon B) : mon B :=
  fun (s : state) =>
    match f s with
    | .Error msg => .Error msg
    | .OK a s' i =>
        match g a s' with
        | .Error msg => .Error msg
        | .OK b s'' i' => .OK b s'' (state_incr_trans s s' s'' i i')

def bind2 {A B C : Type} (f : mon (A × B)) (g : A → B → mon C) : mon C :=
  bind f (fun xy => g xy.1 xy.2)

-- Rocq: Notation "'do' X <- A ; B" := (bind A (fun X => B)).
-- Rocq: Notation "'do' ( X , Y ) <- A ; B" := (bind2 A (fun X Y => B)).
-- Lean: `do X <- A; B` is written `bind A fun X => B` and `do (X, Y) <- A; B` is
-- `bind2 A fun X Y => B` (Lean's `do` is reserved).

def handle_error {A : Type} (f g : mon A) : mon A :=
  fun (s : state) =>
    match f s with
    | .OK a s' i => .OK a s' i
    | .Error _ => g s

/-! ## Operations on state -/

/-! The initial state (empty CFG). -/

theorem init_state_wf :
  ∀ pc, Plt pc 1 ∨ PTree.get pc (PTree.empty : PTree.t instruction) = none := by
  intro pc; exact .inr (PTree.gempty pc)

def init_state : state :=
  state.mkstate 1 1 (PTree.empty : PTree.t instruction) init_state_wf

/-! Adding a node with the given instruction to the CFG.  Return the
    label of the new node. -/

-- Lean: Rocq's `Pos.succ n` is `n + 1` (`positive` is `Nat`).
theorem add_instr_wf :
  ∀ (s : state) (i : instruction) (pc : positive),
  let n := s.st_nextnode
  Plt pc (n + 1) ∨ PTree.get pc (PTree.set n i s.st_code) = none := by
  intro s i pc
  by_cases h : pc = s.st_nextnode
  · subst h; exact .inl (Nat.lt_succ_self _)
  · simp only
    rw [PTree.gso _ _ _ _ h]
    rcases s.st_wf pc with h' | h'
    · exact .inl (Nat.lt_succ_of_lt h')
    · exact .inr h'

theorem add_instr_incr :
  ∀ (s : state) (i : instruction),
  let n := s.st_nextnode
  state_incr s (state.mkstate s.st_nextreg
                (n + 1)
                (PTree.set n i s.st_code)
                (add_instr_wf s i)) := by
  intro s i
  refine .state_incr_intro _ _ (Nat.le_succ _) (Nat.le_refl _) ?_
  intro pc
  rcases s.st_wf pc with h | h
  · exact .inr (PTree.gso _ _ _ _ (Nat.ne_of_lt h))
  · exact .inl h

def add_instr (i : instruction) : mon node :=
  fun s =>
    let n := s.st_nextnode
    .OK n
       (state.mkstate s.st_nextreg (n + 1) (PTree.set n i s.st_code)
                (add_instr_wf s i))
       (add_instr_incr s i)

/-! `add_instr` can be decomposed in two steps: reserving a fresh
  CFG node, and filling it later with an instruction.  This is needed
  to compile loops. -/

theorem reserve_instr_wf :
  ∀ (s : state) (pc : positive),
  Plt pc (s.st_nextnode + 1) ∨ PTree.get pc s.st_code = none := by
  intro s pc
  rcases s.st_wf pc with h | h
  · exact .inl (Nat.lt_succ_of_lt h)
  · exact .inr h

theorem reserve_instr_incr :
  ∀ (s : state),
  let n := s.st_nextnode
  state_incr s (state.mkstate s.st_nextreg
                (n + 1)
                s.st_code
                (reserve_instr_wf s)) := by
  intro s
  exact .state_incr_intro _ _ (Nat.le_succ _) (Nat.le_refl _) (fun _ => .inr rfl)

def reserve_instr : mon node :=
  fun (s : state) =>
  let n := s.st_nextnode
  .OK n
     (state.mkstate s.st_nextreg (n + 1) s.st_code (reserve_instr_wf s))
     (reserve_instr_incr s)

theorem update_instr_wf :
  ∀ (s : state) (n : node) (i : instruction),
  Plt n s.st_nextnode →
  ∀ pc,
  Plt pc s.st_nextnode ∨ PTree.get pc (PTree.set n i s.st_code) = none := by
  intro s n i hlt pc
  by_cases h : pc = n
  · subst h; exact .inl hlt
  · rw [PTree.gso _ _ _ _ h]; exact s.st_wf pc

theorem update_instr_incr :
  ∀ (s : state) (n : node) (i : instruction) (LT : Plt n s.st_nextnode),
  PTree.get n s.st_code = none →
  state_incr s
             (state.mkstate s.st_nextreg s.st_nextnode (PTree.set n i s.st_code)
                     (update_instr_wf s n i LT)) := by
  intro s n i LT hempty
  refine .state_incr_intro _ _ (Nat.le_refl _) (Nat.le_refl _) ?_
  intro pc
  by_cases h : pc = n
  · subst h; exact .inl hempty
  · exact .inr (PTree.gso _ _ _ _ h)

-- Lean: Rocq's `{ s.(st_code)!n = None } + { True }` is a `PSum`; Rocq's proof script
-- (`case (s.(st_code)!n)`) is the test `isNone`.
def check_empty_node :
  ∀ (s : state) (n : node), PSum (PTree.get n s.st_code = none) True :=
  fun s n =>
    if h : (PTree.get n s.st_code).isNone then .inl (Option.isNone_iff_eq_none.mp h)
    else .inr trivial

def update_instr (n : node) (i : instruction) : mon Unit :=
  fun s =>
    match plt n s.st_nextnode, check_empty_node s n with
    | isTrue LT, .inl EMPTY =>
        .OK ()
           (state.mkstate s.st_nextreg s.st_nextnode (PTree.set n i s.st_code)
                    (update_instr_wf s n i LT))
           (update_instr_incr s n i LT EMPTY)
    | _, _ =>
        .Error (Errors.msg "RTLgen.update_instr")

/-! Generate a fresh RTL register. -/

theorem new_reg_incr :
  ∀ (s : state),
  state_incr s (state.mkstate (s.st_nextreg + 1)
                        s.st_nextnode s.st_code s.st_wf) := by
  intro s
  exact .state_incr_intro _ _ (Nat.le_refl _) (Nat.le_succ _) (fun _ => .inr rfl)

def new_reg : mon reg :=
  fun s =>
    .OK s.st_nextreg
       (state.mkstate (s.st_nextreg + 1) s.st_nextnode s.st_code s.st_wf)
       (new_reg_incr s)

/-! ## Operations on mappings -/

def init_mapping : mapping :=
  mapping.mkmapping (PTree.empty : PTree.t reg) []

def add_var (map : mapping) (name : AST.ident) : mon (reg × mapping) :=
  bind new_reg fun r =>
     ret (r, mapping.mkmapping (PTree.set name r map.map_vars)
                       map.map_letvars)

def add_vars (map : mapping) (names : List AST.ident) : mon (List reg × mapping) :=
  match names with
  | [] => ret ([], map)
  | n1 :: nl =>
      bind2 (add_vars map nl) fun rl map1 =>
      bind2 (add_var map1 n1) fun r1 map2 =>
      ret (r1 :: rl, map2)

def find_var (map : mapping) (name : AST.ident) : mon reg :=
  match PTree.get name map.map_vars with
  | none => error [Errors.MSG "RTLgen: unbound variable ", Errors.CTX name]
  | some r => ret r

def add_letvar (map : mapping) (r : reg) : mapping :=
  mapping.mkmapping map.map_vars (r :: map.map_letvars)

-- Lean: Rocq's `List.nth_error l idx` is `l[idx]?`.
def find_letvar (map : mapping) (idx : Nat) : mon reg :=
  match map.map_letvars[idx]? with
  | none => error (Errors.msg "RTLgen: unbound let variable")
  | some r => ret r

/-! ## Optimized temporary generation -/

/-- `alloc_reg map a` returns the RTL register where the evaluation
  of expression `a` should leave its result -- the ``target register''
  for evaluating `a`.  In general, this is a
  fresh temporary register.  Exception: if `a` is a let-bound variable
  or a local variable, we return the RTL register associated
  with that variable instead.  Returning a fresh temporary in all cases
  would be semantically correct, but would generate less efficient
  RTL code. -/
def alloc_reg (map : mapping) (a : expr) : mon reg :=
  match a with
  | .Evar id   => find_var map id
  | .Eletvar n => find_letvar map n
  | _          => new_reg

/-- `alloc_regs` is similar, but for a list of expressions. -/
def alloc_regs (map : mapping) (al : exprlist) : mon (List reg) :=
  match al with
  | .Enil =>
      ret []
  | .Econs a bl =>
      bind (alloc_reg map a) fun r =>
      bind (alloc_regs map bl) fun rl =>
      ret (r :: rl)

/-- `alloc_optreg` is used for function calls.  If a destination is
  specified for the call, it is returned.  Otherwise, a fresh
  register is returned. -/
def alloc_optreg (map : mapping) (dest : Option AST.ident) : mon reg :=
  match dest with
  | some id => find_var map id
  | none => new_reg

/-! # RTL generation -/

/-- Insertion of a register-to-register move instruction. -/
def add_move (rs rd : reg) (nd : node) : mon node :=
  if rs = rd
  then ret nd
  else add_instr (.Iop .Omove [rs] rd nd)

/-! Translation of arguments and results of builtins. -/

def exprlist_of_expr_list (l : List expr) : exprlist :=
  List.foldr Econs Enil l

def convert_builtin_arg {A : Type} (a : AST.builtin_arg expr) (rl : List A) : AST.builtin_arg A × List A :=
  match a with
  | .BA _a =>
      match rl with
      | r :: rs => (.BA r, rs)
      | []      => (.BA_int Int.zero, [])   -- never happens
  | .BA_int n => (.BA_int n, rl)
  | .BA_long n => (.BA_long n, rl)
  | .BA_float n => (.BA_float n, rl)
  | .BA_single n => (.BA_single n, rl)
  | .BA_loadstack chunk ofs => (.BA_loadstack chunk ofs, rl)
  | .BA_addrstack ofs => (.BA_addrstack ofs, rl)
  | .BA_loadglobal chunk id ofs => (.BA_loadglobal chunk id ofs, rl)
  | .BA_addrglobal id ofs => (.BA_addrglobal id ofs, rl)
  | .BA_splitlong hi lo =>
      let (hi', rl1) := convert_builtin_arg hi rl
      let (lo', rl2) := convert_builtin_arg lo rl1
      (.BA_splitlong hi' lo', rl2)
  | .BA_addptr a1 a2 =>
      let (a1', rl1) := convert_builtin_arg a1 rl
      let (a2', rl2) := convert_builtin_arg a2 rl1
      (.BA_addptr a1' a2', rl2)

def convert_builtin_args {A : Type} (al : List (AST.builtin_arg expr)) (rl : List A) :
    List (AST.builtin_arg A) :=
  match al with
  | [] => []
  | a1 :: al =>
      let (a1', rl1) := convert_builtin_arg a1 rl
      a1' :: convert_builtin_args al rl1

def convert_builtin_res (map : mapping) (ty : AST.xtype) (r : AST.builtin_res AST.ident) :
    mon (AST.builtin_res reg) :=
  match r with
  | .BR id => bind (find_var map id) fun r => ret (.BR r)
  | .BR_none => if ty = .Xvoid then ret .BR_none else (bind new_reg fun r => ret (.BR r))
  | _ => error (Errors.msg "RTLgen: bad builtin_res")

mutual

/-- Translation of an expression.  `transl_expr map a rd nd`
  enriches the current CFG with the RTL instructions necessary
  to compute the value of CminorSel expression `a`, leave its result
  in register `rd`, and branch to node `nd`.  It returns the node
  of the first instruction in this sequence.  `map` is the compile-time
  translation environment. -/
def transl_expr (map : mapping) (a : expr) (rd : reg) (nd : node) : mon node :=
  match a with
  | .Evar v =>
      bind (find_var map v) fun r => add_move r rd nd
  | .Eop op al =>
      bind (alloc_regs map al) fun rl =>
      bind (add_instr (.Iop op rl rd nd)) fun no =>
      transl_exprlist map al rl no
  | .Eload chunk addr al =>
      bind (alloc_regs map al) fun rl =>
      bind (add_instr (.Iload chunk addr rl rd nd)) fun no =>
         transl_exprlist map al rl no
  | .Econdition a b c =>
      bind (transl_expr map c rd nd) fun nfalse =>
      bind (transl_expr map b rd nd) fun ntrue =>
         transl_condexpr map a ntrue nfalse
  | .Elet b c =>
      bind new_reg fun r =>
      bind (transl_expr (add_letvar map r) c rd nd) fun nc =>
         transl_expr map b r nc
  | .Eletvar n =>
      bind (find_letvar map n) fun r => add_move r rd nd
  | .Ebuiltin ef al =>
      bind (alloc_regs map al) fun rl =>
      bind (add_instr (.Ibuiltin ef (List.map (@AST.builtin_arg.BA reg) rl) (.BR rd) nd)) fun no =>
      transl_exprlist map al rl no
  | .Eexternal id sg al =>
      bind (alloc_regs map al) fun rl =>
      bind (add_instr (.Icall sg (.inr id) rl rd nd)) fun no =>
      transl_exprlist map al rl no

/-- Translation of a list of expressions.  The expressions are evaluated
  left-to-right, and their values stored in the given list of registers. -/
def transl_exprlist (map : mapping) (al : exprlist) (rl : List reg) (nd : node) : mon node :=
  match al, rl with
  | .Enil, [] =>
      ret nd
  | .Econs b bs, r :: rs =>
      bind (transl_exprlist map bs rs nd) fun no => transl_expr map b r no
  | _, _ =>
      error (Errors.msg "RTLgen.transl_exprlist")

/-- Translation of a conditional expression.  Branches to `ntrue` or
  to `nfalse` depending on the truth value of the expression. -/
def transl_condexpr (map : mapping) (a : condexpr) (ntrue nfalse : node) : mon node :=
  match a with
  | .CEcond c al =>
      bind (alloc_regs map al) fun rl =>
      bind (add_instr (.Icond c rl ntrue nfalse)) fun nt =>
         transl_exprlist map al rl nt
  | .CEcondition a b c =>
      bind (transl_condexpr map c ntrue nfalse) fun nc =>
      bind (transl_condexpr map b ntrue nfalse) fun nb =>
         transl_condexpr map a nb nc
  | .CElet b c =>
      bind new_reg fun r =>
      bind (transl_condexpr (add_letvar map r) c ntrue nfalse) fun nc =>
         transl_expr map b r nc

end

/-- Auxiliary for translating exit expressions. -/
def transl_exit (nexits : List node) (n : Nat) : mon node :=
  match nexits[n]? with
  | none => error (Errors.msg "RTLgen: wrong exit")
  | some ne => ret ne

def transl_jumptable (nexits : List node) (tbl : List Nat) : mon (List node) :=
  match tbl with
  | [] => ret []
  | t1 :: tl =>
      bind (transl_exit nexits t1) fun n1 =>
      bind (transl_jumptable nexits tl) fun nl =>
      ret (n1 :: nl)

/-- Translation of an exit expression.  Branches to the node corresponding
  to the exit number denoted by the expression. -/
def transl_exitexpr (map : mapping) (a : exitexpr) (nexits : List node) : mon node :=
  match a with
  | .XEexit n =>
      transl_exit nexits n
  | .XEjumptable a tbl =>
      bind (alloc_reg map a) fun r =>
      bind (transl_jumptable nexits tbl) fun tbl' =>
      bind (add_instr (.Ijumptable r tbl')) fun n1 =>
         transl_expr map a r n1
  | .XEcondition a b c =>
      bind (transl_exitexpr map c nexits) fun nc =>
      bind (transl_exitexpr map b nexits) fun nb =>
         transl_condexpr map a nb nc
  | .XElet a b =>
      bind new_reg fun r =>
      bind (transl_exitexpr (add_letvar map r) b nexits) fun n1 =>
         transl_expr map a r n1

/-! Auxiliary for branch prediction.  When compiling an if/then/else
  statement, we have a choice between translating the ``then'' branch
  first or the ``else'' branch first.  Linearization of RTL control-flow
  graph, performed later, will exploit this choice as a hint about
  which branch is most frequently executed.  However, this choice has
  no impact on program correctness.  We delegate the choice to an
  external heuristic (written in OCaml), declared below.  -/

/-! Lean: Rocq's `Parameter more_likely` is implemented in OCaml (`backend/RTLgenaux.ml`); the
port defines it with the OCaml heuristic (an estimate of the sizes of the two branches, the
recursion depth of `size_stmt` bounded w.r.t. if-then-else), so that the generated code is the
same. The helpers are Lean-only and private. -/

mutual
  -- Lean: `RTLgenaux.size_expr`.
  private def size_expr : expr → Nat
    | .Evar _ | .Eletvar _ => 0
    | .Eop _ args | .Eload _ _ args => 1 + size_exprs args
    | .Econdition cond ifso ifnot =>
        1 + size_condexpr cond + max (size_expr ifso) (size_expr ifnot)
    | .Elet value body => size_expr value + size_expr body
    | .Ebuiltin _ args => 2 + size_exprs args
    | .Eexternal _ _ args => 5 + size_exprs args

  -- Lean: `RTLgenaux.size_exprs`.
  private def size_exprs : exprlist → Nat
    | .Enil => 0
    | .Econs e args => size_expr e + size_exprs args

  -- Lean: `RTLgenaux.size_condexpr`.
  private def size_condexpr : condexpr → Nat
    | .CEcond _ args => size_exprs args
    | .CEcondition cond ifso ifnot =>
        1 + size_condexpr cond + size_condexpr ifso + size_condexpr ifnot
    | .CElet value body => size_expr value + size_condexpr body
end

-- Lean: `RTLgenaux.size_exprlist`.
private def size_exprlist (args : List expr) : Nat :=
  args.foldr (fun arg size => size_expr arg + size) 0

-- Lean: `RTLgenaux.size_builtin_args`.
private def size_builtin_args (args : List (AST.builtin_arg expr)) : Nat :=
  size_exprlist (AST.params_of_builtin_args args)

-- Lean: `RTLgenaux.size_exitexpr`.
private def size_exitexpr : exitexpr → Nat
  | .XEexit _ => 0
  | .XEjumptable arg _ => 2 + size_expr arg
  | .XEcondition cond ifso ifnot =>
      1 + size_condexpr cond + size_exitexpr ifso + size_exitexpr ifnot
  | .XElet value body => size_expr value + size_exitexpr body

-- Lean: `RTLgenaux.length_exprs`.
private def length_exprs : exprlist → Nat
  | .Enil => 0
  | .Econs _ args => 1 + length_exprs args

-- Lean: `RTLgenaux.size_eos`.
private def size_eos : expr ⊕ AST.ident → Nat
  | .inl e => size_expr e
  | .inr _ => 0

-- Lean: `RTLgenaux.size_stmt` (with the depth bound `max_size = 100`).
private def size_stmt_aux : Nat → stmt → Nat
  | _, .Sskip => 0
  | _, .Sassign _ arg => size_expr arg
  | _, .Sstore _ _ args src => 1 + size_exprs args + size_expr src
  | _, .Scall _ _ fn args => 3 + size_eos fn + size_exprs args + length_exprs args
  | _, .Stailcall _ fn args => 3 + size_eos fn + size_exprs args + length_exprs args
  | _, .Sbuiltin _ (.EF_annot _ _ _) _ => 0
  | _, .Sbuiltin _ (.EF_debug _ _ _) _ => 0
  | _, .Sbuiltin _ _ args => 1 + size_builtin_args args
  | depth, .Sseq s1 s2 => size_stmt_aux depth s1 + size_stmt_aux depth s2
  | 0, .Sifthenelse _ _ _ => 100
  | depth + 1, .Sifthenelse cond ifso ifnot =>
      size_condexpr cond + max (size_stmt_aux depth ifso) (size_stmt_aux depth ifnot)
  | depth, .Sloop body => 1 + 4 * size_stmt_aux depth body
  | depth, .Sblock body => size_stmt_aux depth body
  | _, .Sexit _ => 1
  | _, .Sswitch a => size_exitexpr a
  | _, .Sreturn none => 2
  | _, .Sreturn (some arg) => 2 + size_expr arg
  | depth, .Slabel _ body => size_stmt_aux depth body
  | _, .Sgoto _ => 1

-- Lean: `RTLgenaux.size_stmt` at depth 4, capped at `max_size`.
private def size_stmt (s : stmt) : Nat := min (size_stmt_aux 4 s) 100

def more_likely (_c : condexpr) (ifso ifnot : stmt) : Bool :=
  size_stmt ifso > size_stmt ifnot

-- Lean: Rocq's extraction `Parameter more_likely` is an explicit argument `more_likely` of
-- `transl_stmt`, `transl_fun`, `transl_function`, `transl_fundef` and `transl_program` (CONVENTIONS
-- §4): the section variable below, which shadows the definition above inside the
-- section. The definition is the OCaml heuristic; the compiler driver receives the parameter as the
-- field `more_likely` of its oracles (driver/Compiler.lean), set to this definition by
-- `lean/exec/X86Certificate.oracles`.
section MORE_LIKELY

variable (more_likely : condexpr → stmt → stmt → Bool)

/-- Translation of statements.  `transl_stmt map s nd nexits nret rret`
  enriches the current CFG with the RTL instructions necessary to
  execute the CminorSel statement `s`, and returns the node of the first
  instruction in this sequence.  The generated instructions continue
  at node `nd` if the statement terminates normally, at node `nret`
  if it terminates by early return, and at the `n`-th node in the list
  `nlist` if it terminates by an `exit n` construct.  `rret` is the
  register where the return value of the function must be stored, if any. -/
abbrev labelmap : Type := PTree.t node

def transl_stmt (map : mapping) (s : stmt) (nd : node)
                (nexits : List node) (ngoto : labelmap) (nret : node) (rret : Option reg) :
    mon node :=
  match s with
  | .Sskip =>
      ret nd
  | .Sassign v b =>
      bind (find_var map v) fun r =>
      transl_expr map b r nd
  | .Sstore chunk addr al b =>
      bind (alloc_regs map al) fun rl =>
      bind (alloc_reg map b) fun r =>
      bind (add_instr (.Istore chunk addr rl r nd)) fun no =>
      bind (transl_expr map b r no) fun ns =>
         transl_exprlist map al rl ns
  | .Scall optid sig (.inl b) cl =>
      bind (alloc_reg map b) fun rf =>
      bind (alloc_regs map cl) fun rargs =>
      bind (alloc_optreg map optid) fun r =>
      bind (add_instr (.Icall sig (.inl rf) rargs r nd)) fun n1 =>
      bind (transl_exprlist map cl rargs n1) fun n2 =>
         transl_expr map b rf n2
  | .Scall optid sig (.inr id) cl =>
      bind (alloc_regs map cl) fun rargs =>
      bind (alloc_optreg map optid) fun r =>
      bind (add_instr (.Icall sig (.inr id) rargs r nd)) fun n1 =>
      transl_exprlist map cl rargs n1
  | .Stailcall sig (.inl b) cl =>
      bind (alloc_reg map b) fun rf =>
      bind (alloc_regs map cl) fun rargs =>
      bind (add_instr (.Itailcall sig (.inl rf) rargs)) fun n1 =>
      bind (transl_exprlist map cl rargs n1) fun n2 =>
         transl_expr map b rf n2
  | .Stailcall sig (.inr id) cl =>
      bind (alloc_regs map cl) fun rargs =>
      bind (add_instr (.Itailcall sig (.inr id) rargs)) fun n1 =>
      transl_exprlist map cl rargs n1
  | .Sbuiltin res ef args =>
      let al := exprlist_of_expr_list (AST.params_of_builtin_args args)
      bind (alloc_regs map al) fun rargs =>
      let args' := convert_builtin_args args rargs
      bind (convert_builtin_res map (AST.ef_sig ef).sig_res res) fun res' =>
      bind (add_instr (.Ibuiltin ef args' res' nd)) fun n1 =>
         transl_exprlist map al rargs n1
  | .Sseq s1 s2 =>
      bind (transl_stmt map s2 nd nexits ngoto nret rret) fun ns =>
      transl_stmt map s1 ns nexits ngoto nret rret
  | .Sifthenelse c strue sfalse =>
      if more_likely c strue sfalse then
        bind (transl_stmt map sfalse nd nexits ngoto nret rret) fun nfalse =>
        bind (transl_stmt map strue  nd nexits ngoto nret rret) fun ntrue =>
           transl_condexpr map c ntrue nfalse
      else
        bind (transl_stmt map strue  nd nexits ngoto nret rret) fun ntrue =>
        bind (transl_stmt map sfalse nd nexits ngoto nret rret) fun nfalse =>
           transl_condexpr map c ntrue nfalse
  | .Sloop sbody =>
      bind reserve_instr fun n1 =>
      bind (transl_stmt map sbody n1 nexits ngoto nret rret) fun n2 =>
      bind (update_instr n1 (.Inop n2)) fun _xx =>
      add_instr (.Inop n2)
  | .Sblock sbody =>
      transl_stmt map sbody nd (nd :: nexits) ngoto nret rret
  | .Sexit n =>
      transl_exit nexits n
  | .Sswitch a =>
      transl_exitexpr map a nexits
  | .Sreturn opt_a =>
      match opt_a, rret with
      | none, _ => ret nret
      | some a, some r => transl_expr map a r nret
      | _, _ => error (Errors.msg "RTLgen: type mismatch on return")
  | .Slabel lbl s' =>
      bind (transl_stmt map s' nd nexits ngoto nret rret) fun ns =>
      match PTree.get lbl ngoto with
      | none => error (Errors.msg "RTLgen: unbound label")
      | some n =>
          bind
            (handle_error (update_instr n (.Inop ns))
                          (error [Errors.MSG "Multiply-defined label ",
                                  Errors.CTX lbl])) fun _xx =>
          ret ns
  | .Sgoto lbl =>
      match PTree.get lbl ngoto with
      | none => error [Errors.MSG "Undefined defined label ",
                       Errors.CTX lbl]
      | some n => ret n

/-- Preallocate CFG nodes for each label defined in the function body. -/
def alloc_label (lbl : Cminor.label) (map : labelmap) : mon labelmap :=
  bind reserve_instr fun n =>
  ret (PTree.set lbl n map)

def reserve_labels (s : stmt) (lm : labelmap) : mon labelmap :=
  match s with
  | .Sseq s1 s2 | .Sifthenelse _ s1 s2 =>
      bind (reserve_labels s2 lm) fun lm' => reserve_labels s1 lm'
  | .Sloop s1 | .Sblock s1 => reserve_labels s1 lm
  | .Slabel lbl s1 =>
      bind (reserve_labels s1 lm) fun lm' => alloc_label lbl lm'
  | _ => ret lm

/-! Translation of a CminorSel function. -/

def ret_reg (sig : AST.signature) (rd : reg) : Option reg :=
  if sig.sig_res = .Xvoid then none else some rd

def transl_fun (f : CminorSel.function) : mon (node × List reg) :=
  bind (reserve_labels f.fn_body (PTree.empty : PTree.t node)) fun ngoto =>
  bind2 (add_vars init_mapping f.fn_params) fun rparams map1 =>
  bind2 (add_vars map1 f.fn_vars) fun _rvars map2 =>
  bind new_reg fun rret =>
  let orret := ret_reg f.fn_sig rret
  bind (add_instr (.Ireturn orret)) fun nret =>
  bind (transl_stmt more_likely map2 f.fn_body nret [] ngoto nret orret) fun nentry =>
  ret (nentry, rparams)

def transl_function (f : CminorSel.function) : Errors.res RTL.function :=
  match transl_fun more_likely f init_state with
  | .Error msg => Errors.Error msg
  | .OK (nentry, rparams) s _i =>
      Errors.OK (RTL.function.mkfunction
                   f.fn_sig
                   rparams
                   f.fn_stackspace
                   s.st_code
                   nentry)

def transl_fundef := AST.transf_partial_fundef (transl_function more_likely)

/-! Translation of a whole program. -/

def transl_program (p : CminorSel.program) : Errors.res RTL.program :=
  AST.transform_partial_program (transl_fundef more_likely) p

end MORE_LIKELY

end CompCert.RTLgen

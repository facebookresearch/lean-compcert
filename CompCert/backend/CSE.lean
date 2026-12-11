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

import CompCert.backend.CSEdomain
import CompCert.backend.Kildall
import CompCert.backend.RTL
import CompCert.backend.ValueAnalysis
import CompCert.x86.CombineOp

-- Lean port of CompCert 3.17 backend/CSE.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.CSE

/-! Common subexpression elimination over RTL.  This optimization
  proceeds by value numbering over extended basic blocks. -/

-- Rocq: Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.
-- Rocq: Require Import AST Linking Builtins.
-- Rocq: Require Import Values Memory Events.
-- Rocq: Require Import Op Registers RTL.
-- Rocq: Require Import ValueDomain ValueAnalysis CSEdomain CombineOp.
-- (Lean: CombineOp is opened only for the names below: its `valnum` clashes with CSEdomain's.)
open CompCert.Coqlib CompCert.Maps CompCert.Errors CompCert.Integers CompCert.Floats
  CompCert.Lattice CompCert.Kildall CompCert.AST CompCert.Linking CompCert.Builtins CompCert.Values
  CompCert.Events CompCert.Op CompCert.Registers CompCert.RTL CompCert.ValueDomain
  CompCert.ValueAnalysis CompCert.CSEdomain
open CompCert.CombineOp (combine_op combine_addr combine_cond combine_cond')

/-! The idea behind value numbering algorithms is to associate
  abstract identifiers (``value numbers'') to the contents of registers
  at various program points, and record equations between these
  identifiers.  For instance, consider the instruction
  `r1 = add(r2, r3)` and assume that `r2` and `r3` are mapped
  to abstract identifiers `x` and `y` respectively at the program
  point just before this instruction.  At the program point just after,
  we can add the equation `z = add(x, y)` and associate `r1` with `z`,
  where `z` is a fresh abstract identifier.  However, if we already
  knew an equation `u = add(x, y)`, we can preferably add no equation
  and just associate `r1` with `u`.  If there exists a register `r4`
  mapped with `u` at this point, we can then replace the instruction
  `r1 = add(r2, r3)` by a move instruction `r1 = r4`, therefore eliminating
  a common subexpression and reusing the result of an earlier addition.

  The representation of value numbers and equations is described in
  module `CSEdomain`. -/

/-! # Operations on value numberings -/

/-- `valnum_reg n r` returns the value number for the contents of
  register `r`.  If none exists, a fresh value number is returned
  and associated with register `r`.  The possibly updated numbering
  is also returned.  `valnum_regs` is similar, but for a list of
  registers. -/
def valnum_reg (n : numbering) (r : reg) : numbering × valnum :=
  match PTree.get r n.num_reg with
  | some v => (n, v)
  | none   =>
      let v := n.num_next
      ( { num_next := v + 1,
          num_eqs  := n.num_eqs,
          num_reg  := PTree.set r v n.num_reg,
          num_val  := PMap.set v [r] n.num_val },
       v)

def valnum_regs (n : numbering) (rl : List reg) : numbering × List valnum :=
  match rl with
  | [] =>
      (n, [])
  | r1 :: rs =>
      let (n1, v1) := valnum_reg n r1
      let (ns, vs) := valnum_regs n1 rs
      (ns, v1 :: vs)

def valnum_builtin_arg (n : numbering) (a : AST.builtin_arg reg) : numbering × AST.builtin_arg valnum :=
  match a with
  | .BA r => let (n, v) := valnum_reg n r; (n, .BA v)
  | .BA_int i => (n, .BA_int i)
  | .BA_long i => (n, .BA_long i)
  | .BA_float f => (n, .BA_float f)
  | .BA_single f => (n, .BA_single f)
  | .BA_loadstack chunk ofs => (n, .BA_loadstack chunk ofs)
  | .BA_addrstack ofs => (n, .BA_addrstack ofs)
  | .BA_loadglobal chunk id ofs => (n, .BA_loadglobal chunk id ofs)
  | .BA_addrglobal id ofs => (n, .BA_addrglobal id ofs)
  | .BA_splitlong a1 a2 =>
      let (n, v1) := valnum_builtin_arg n a1
      let (n, v2) := valnum_builtin_arg n a2
      (n, .BA_splitlong v1 v2)
  | .BA_addptr a1 a2 =>
      let (n, v1) := valnum_builtin_arg n a1
      let (n, v2) := valnum_builtin_arg n a2
      (n, .BA_addptr v1 v2)

def valnum_builtin_args (n : numbering) (args : List (AST.builtin_arg reg)) :
    numbering × List (AST.builtin_arg valnum) :=
  match args with
  | [] =>
      (n, [])
  | arg1 :: args =>
      let (n1, v1) := valnum_builtin_arg n arg1
      let (ns, vs) := valnum_builtin_args n1 args
      (ns, v1 :: vs)

/-- `find_valnum_rhs rhs eqs` searches the list of equations `eqs`
  for an equation of the form `vn = rhs` for some value number `vn`.
  If found, `Some vn` is returned, otherwise `None` is returned. -/
def find_valnum_rhs (r : rhs) (eqs : List equation) : Option valnum :=
  match eqs with
  | [] => none
  | ⟨v, str, r'⟩ :: eqs1 =>
      if str && compat_rhs r r' then some v else find_valnum_rhs r eqs1

/-- `find_valnum_rhs' rhs eqs` is similar, but also accepts equations
  of the form `vn >= rhs`. -/
def find_valnum_rhs' (r : rhs) (eqs : List equation) : Option valnum :=
  match eqs with
  | [] => none
  | ⟨v, _str, r'⟩ :: eqs1 =>
      if compat_rhs r r' then some v else find_valnum_rhs' r eqs1

/-- `find_valnum_num vn eqs` searches the list of equations `eqs`
  for an equation of the form `vn = rhs` for some equation `rhs`.
  If found, `Some rhs` is returned, otherwise `None` is returned. -/
def find_valnum_num (v : valnum) (eqs : List equation) : Option rhs :=
  match eqs with
  | [] => none
  | ⟨v', str, r'⟩ :: eqs1 =>
      if str && decide (v = v') then some r' else find_valnum_num v eqs1

/-- `reg_valnum n vn` returns a register that is mapped to value number
    `vn`, or `None` if no such register exists. -/
def reg_valnum (n : numbering) (vn : valnum) : Option reg :=
  match PMap.get vn n.num_val with
  | [] => none
  | r :: _rs => some r

/-- `regs_valnums` is similar, for a list of value numbers. -/
def regs_valnums (n : numbering) (vl : List valnum) : Option (List reg) :=
  match vl with
  | [] => some []
  | v1 :: vs =>
      match reg_valnum n v1, regs_valnums n vs with
      | some r1, some rs => some (r1 :: rs)
      | _, _ => none

/-- `find_rhs` return a register that already holds the result of the
    given arithmetic operation or memory load, or a value more defined
    than this result, according to the given
    numbering.  `None` is returned if no such register exists. -/
def find_rhs (n : numbering) (rh : rhs) : Option reg :=
  match find_valnum_rhs' rh n.num_eqs with
  | none => none
  | some vres => reg_valnum n vres

/-- Update the `num_val` mapping prior to a redefinition of register `r`. -/
-- Lean: Rocq's `List.remove peq rd l` is `List.filter (· != rd) l`.
def forget_reg (n : numbering) (rd : reg) : PMap (List reg) :=
  match PTree.get rd n.num_reg with
  | none => n.num_val
  | some v => PMap.set v ((PMap.get v n.num_val).filter (fun r => r != rd)) n.num_val

def update_reg (n : numbering) (rd : reg) (vn : valnum) : PMap (List reg) :=
  let nv := forget_reg n rd; PMap.set vn (rd :: PMap.get vn nv) nv

/-- `add_rhs n rd rhs` updates the value numbering `n` to reflect
  the computation of the operation or load represented by `rhs`
  and the storing of the result in register `rd`.  If an equation
  `vn = rhs` is known, register `rd` is set to `vn`.  Otherwise,
  a fresh value number `vn` is generated and associated with `rd`,
  and the equation `vn = rhs` is added. -/
def add_rhs (n : numbering) (rd : reg) (rh : rhs) : numbering :=
  match find_valnum_rhs rh n.num_eqs with
  | some vres =>
      { num_next := n.num_next,
        num_eqs  := n.num_eqs,
        num_reg  := PTree.set rd vres n.num_reg,
        num_val  := update_reg n rd vres }
  | none =>
      { num_next := n.num_next + 1,
        num_eqs  := ⟨n.num_next, true, rh⟩ :: n.num_eqs,
        num_reg  := PTree.set rd n.num_next n.num_reg,
        num_val  := update_reg n rd n.num_next }

/-- `add_op n rd op rs` specializes `add_rhs` for the case of an
  arithmetic operation.  The right-hand side corresponding to `op`
  and the value numbers for the argument registers `rs` is built
  and added to `n` as described in `add_rhs`.

  If `op` is a move instruction, we simply assign the value number of
  the source register to the destination register, since we know that
  the source and destination registers have exactly the same value.
  This enables more common subexpressions to be recognized. For instance:
```
     z = add(x, y);  u = x; v = add(u, y);
```
  Since `u` and `x` have the same value number, the second `add`
  is recognized as computing the same result as the first `add`,
  and therefore `u` and `z` have the same value number. -/
def add_op (n : numbering) (rd : reg) (op : operation) (rs : List reg) : numbering :=
  match is_move_operation op rs with
  | some r =>
      let (n1, v) := valnum_reg n r
      { num_next := n1.num_next,
        num_eqs  := n1.num_eqs,
        num_reg  := PTree.set rd v n1.num_reg,
        num_val  := update_reg n1 rd v }
  | none =>
      let (n1, vs) := valnum_regs n rs
      add_rhs n1 rd (.Op op vs)

/-- `add_load n rd chunk addr rs` specializes `add_rhs` for the case of a
  memory load.  The right-hand side corresponding to `chunk`, `addr`
  and the value numbers for the argument registers `rs` is built
  and added to `n` as described in `add_rhs`. -/
def add_load (n : numbering) (rd : reg)
             (chunk : AST.memory_chunk) (addr : addressing)
             (rs : List reg) (p : aptr) : numbering :=
  let (n1, vs) := valnum_regs n rs
  add_rhs n1 rd (.Load chunk addr vs p)

/-- `add_builtin n res bf args` specializes `add_rhs` for the case of a
  built-in function.  The right-hand side corresponding to `bf`
  and the value numbers for the argument `args` `rs` is built
  and added to `n` as described in `add_rhs`. -/
def add_builtin (n : numbering) (dst : AST.builtin_res reg)
                (bf : Builtins.builtin_function) (args : List (AST.builtin_arg reg)) : numbering :=
  match dst with
  | .BR rd =>
      let (n1, args1) := valnum_builtin_args n args
      add_rhs n1 rd (.Builtin bf args1)
  | _ =>
      n

def set_unknown (n : numbering) (rd : reg) : numbering :=
  { num_next := n.num_next,
    num_eqs  := n.num_eqs,
    num_reg  := PTree.remove rd n.num_reg,
    num_val  := forget_reg n rd }

def set_res_unknown (n : numbering) (res : AST.builtin_res reg) : numbering :=
  match res with
  | .BR r => set_unknown n r
  | _     => n

/-- `kill_equations pred n` remove all equations satisfying predicate `pred`. -/
def kill_eqs (pred : rhs → Bool) (eqs : List equation) : List equation :=
  match eqs with
  | [] => []
  | eq@⟨_l, _strict, r⟩ :: rem =>
      if pred r then kill_eqs pred rem else eq :: kill_eqs pred rem

def kill_equations (pred : rhs → Bool) (n : numbering) : numbering :=
  { num_next := n.num_next,
    num_eqs  := kill_eqs pred n.num_eqs,
    num_reg  := n.num_reg,
    num_val  := n.num_val }

/-- `kill_all_loads n` removes all equations involving memory loads,
  as well as those involving memory-dependent operators.
  It is used to reflect the effect of a builtin operation, which can
  change memory in unpredictable ways and potentially invalidate all such equations. -/
def filter_loads (r : rhs) : Bool :=
  match r with
  | .Op op _ => op_depends_on_memory op
  | .Load _ _ _ _ => true
  | .Builtin _bf args => Events.builtin_args_depends_on_memory args

def kill_all_loads (n : numbering) : numbering :=
  kill_equations filter_loads n

/-- `kill_loads_after_store app n chunk addr args` removes all equations
  involving loads that could be invalidated by a store of quantity `chunk`
  at address determined by `addr` and `args`.  Loads that are disjoint
  from this store are preserved.  Equations involving memory-dependent
  operators are also removed. -/
def filter_after_store (_n : numbering) (p : aptr) (sz : Int) (r : rhs) : Bool :=
  match r with
  | .Op op _vl =>
      op_depends_on_memory op
  | .Load chunk _addr _vl q =>
      !(pdisjoint q (Memdata.size_chunk chunk) p sz)
  | .Builtin _bf args =>
      Events.builtin_args_depends_on_memory args

def kill_loads_after_store
      (app : VA.t) (n : numbering)
      (chunk : AST.memory_chunk) (addr : addressing) (args : List reg) : numbering :=
  let p := ValueAnalysis.aaddressing app addr args
  kill_equations (filter_after_store n p (Memdata.size_chunk chunk)) n

/-- `kill_cheap_computations n` removes all equations corresponding to
    ``cheap'' computations, i.e. computations that are not worth
    factoring across a call to a runtime library function.
    (Such a factoring has its own costs, since the result must be kept
    in a callee-save register or a stack location.)
    As a rough approximation of costs, we say that all `Op` and `Load`
    computations are cheap, and all `Builtin` computations are
    expensive.  More precise criteria are possible. -/
def filter_cheap (r : rhs) : Bool :=
  match r with
  | .Op _ _ => true
  | .Load _ _ _ _ => true
  | .Builtin _ _ => false

def kill_cheap_computations (n : numbering) : numbering :=
  kill_equations filter_cheap n

/-- `add_store_result n chunk addr rargs rsrc` updates the numbering `n`
  to reflect the knowledge gained after executing an instruction
  `Istore chunk addr rargs rsrc`.  An equation `vsrc >= Load chunk addr vargs`
  is added, but only if the value of `rsrc` is known to be normalized
  with respect to `chunk`. -/
def store_normalized_range (chunk : AST.memory_chunk) : aval :=
  match chunk with
  | .Mbool => .Uns .Ptop 1
  | .Mint8signed => .Sgn .Ptop 8
  | .Mint8unsigned => .Uns .Ptop 8
  | .Mint16signed => .Sgn .Ptop 16
  | .Mint16unsigned => .Uns .Ptop 16
  | _ => Vtop

def add_store_result (app : VA.t) (n : numbering) (chunk : AST.memory_chunk) (addr : addressing)
                     (rargs : List reg) (rsrc : reg) : numbering :=
  if vincl (ValueAnalysis.avalue app rsrc) (store_normalized_range chunk) then
    let (n1, vsrc) := valnum_reg n rsrc
    let (n2, vargs) := valnum_regs n1 rargs
    { num_next := n2.num_next,
      num_eqs  := ⟨vsrc, false, .Load chunk addr vargs (ValueAnalysis.aaddressing app addr rargs)⟩
                    :: n2.num_eqs,
      num_reg  := n2.num_reg,
      num_val  := n2.num_val }
  else n

/-- `kill_loads_after_storebyte n dst sz` removes all equations
  involving loads that could be invalidated by a store of `sz` bytes
  starting at address `dst`. Loads that are disjoint from this
  store-bytes are preserved.  Equations involving memory-dependent
  operators are also removed. -/
def kill_loads_after_storebytes
      (n : numbering) (dst : aptr) (sz : Int) : numbering :=
  kill_equations (filter_after_store n dst sz) n

/-- `add_memcpy app n1 n2 rsrc rdst sz` adds equations to `n2` that
  represent the effect of a `memcpy` block copy operation of `sz` bytes
  from the address denoted by `rsrc` to the address denoted by `rdst`.
  `n2` is the numbering returned by `kill_loads_after_storebytes`
  and `n1` is the original numbering before the `memcpy` operation.
  Valid equations (found in `n1`) involving loads within the source
  area of the `memcpy` are translated as equations involving loads
  within the destination area, and added to numbering `n2`.
  Currently, we only track `memcpy` operations between stack
  locations, as often occur when compiling assignments between local C
  variables of struct type. -/
def shift_memcpy_eq (src sz delta : Int) (e : equation) : Option equation :=
  match e with
  | ⟨l, strict, .Load chunk (.Ainstack i) _ _⟩ =>
      let i := Ptrofs.unsigned i
      let j := i + delta
      if decide (src ≤ i)
      && decide (i + (Memdata.size_chunk chunk) ≤ src + sz)
      && decide (delta % (Memdata.align_chunk chunk) = 0)
      && decide (0 ≤ j)
      && decide (j ≤ Ptrofs.max_unsigned)
      then some ⟨l, strict, .Load chunk (.Ainstack (Ptrofs.repr j)) [] (.Stk (Ptrofs.repr j))⟩
      else none
  | _ => none

def add_memcpy_eqs (src sz delta : Int) (eqs1 eqs2 : List equation) : List equation :=
  match eqs1 with
  | [] => eqs2
  | e :: eqs =>
      match shift_memcpy_eq src sz delta e with
      | none => add_memcpy_eqs src sz delta eqs eqs2
      | some e' => e' :: add_memcpy_eqs src sz delta eqs eqs2

def add_memcpy (n1 n2 : numbering) (asrc adst : aptr) (sz : Int) : numbering :=
  match asrc, adst with
  | .Stk src, .Stk dst =>
      { num_next := n2.num_next,
        num_eqs  := add_memcpy_eqs (Ptrofs.unsigned src) sz
                                   (Ptrofs.unsigned dst - Ptrofs.unsigned src)
                                   n1.num_eqs n2.num_eqs,
        num_reg  := n2.num_reg,
        num_val  := n2.num_val }
  | _, _ => n2

/-! Take advantage of known equations to select more efficient
  forms of operations, addressing modes, and conditions. -/

section REDUCE

variable (A : Type)
variable (f : (valnum → Option rhs) → A → List valnum → Option (A × List valnum))
variable (n : numbering)

def reduce_rec (niter : Nat) (op : A) (args : List valnum) : Option (A × List reg) :=
  match niter with
  | 0 => none
  | niter' + 1 =>
      match f (fun v => find_valnum_num v n.num_eqs) op args with
      | none => none
      | some (op', args') =>
          match reduce_rec niter' op' args' with
          | none =>
              match regs_valnums n args' with | some rl => some (op', rl) | none => none
          | res@(some _) =>
              res

def reduce (op : A) (rl : List reg) (vl : List valnum) : A × List reg :=
  match reduce_rec A f n 4 op vl with
  | none     => (op, rl)
  | some res => res

end REDUCE

/-! # The static analysis -/

/-! We now equip the type `numbering` with a partial order and a greatest
  element.  The partial order is based on entailment: `n1` is greater
  than `n2` if `n1` is satisfiable whenever `n2` is.  The greatest element
  is, of course, the empty numbering (no equations). -/

namespace Numbering
  abbrev t := numbering
  def ge (n1 n2 : numbering) : Prop :=
    ∀ valu ge sp rs m,
    numbering_holds valu ge sp rs m n2 →
    numbering_holds valu ge sp rs m n1
  abbrev top := empty_numbering
  theorem top_ge : ∀ x, ge top x := by
    intro x valu ge sp rs m _; exact empty_numbering_holds valu ge sp rs m
  theorem refl_ge : ∀ x, ge x x := by
    intro x valu ge sp rs m h; exact h
end Numbering

-- Lean: Rocq's module `Numbering` as an `ORDERED_TYPE_WITH_TOP` value (the argument of the
-- `BBlock_solver` functor).
def Numbering.LAT : ORDERED_TYPE_WITH_TOP where
  t := Numbering.t
  ge := Numbering.ge
  top := Numbering.top
  top_ge := Numbering.top_ge
  refl_ge := Numbering.refl_ge

/-! We reuse the solver for forward dataflow inequations based on
  propagation over extended basic blocks defined in library `Kildall`. -/

-- Rocq: Module Solver := BBlock_solver(Numbering).
-- Lean: the functor application is `BBlock_solver.fixpoint Numbering.LAT` (and the theorems of
-- `BBlock_solver` at `Numbering.LAT`).

/-- The transfer function for the dataflow analysis returns the numbering
  ``after'' execution of the instruction at `pc`, as a function of the
  numbering ``before''.
- For `Iop` and `Iload` instructions, we add equations or reuse
  existing value numbers as described for `add_op` and `add_load`.
- For `Istore` instructions, we forget equations involving memory
  loads at possibly overlapping locations, then add an equation for
  loads from the same location stored to.
- For `Icall` instructions, we could simply associate a fresh,
  unconstrained by equations value number to the result register.
  However, it is often undesirable to eliminate common subexpressions
  across a function call (there is a risk of increasing too much the
  register pressure across the call), so we just forget all equations
  and start afresh with an empty numbering.
- Finally, for instructions that modify neither registers nor
  the memory, we keep the numbering unchanged.

  For builtin invocations `Ibuiltin`, we have four strategies:
- Forget all equations.  This is appropriate for builtins that can be
  turned into function calls
  (`EF_external`, `EF_runtime`, `EF_malloc`, `EF_free`).
- Forget equations involving loads but keep equations over registers.
  This is appropriate for builtins that can modify memory,
  e.g. volatile stores, or `EF_builtin` for unknown builtin functions.
- Keep all equations, taking advantage of the fact that neither memory
  nor registers are modified.  This is appropriate for annotations and
  volatile loads.
- Keep all equations and add a new equation.  This is appropriate for
  builtin functions with known semantics.

  `Icall` instructions that call runtime library functions with known
  semantics can be analyzed like a builtin invocation,
  by adding a new `Builtin` equation.
-/
def transfer (f : function) (dm : defmap) (approx : PMap VA.t) (pc : node) (before : numbering) :
    numbering :=
  match PTree.get pc f.fn_code with
  | none => before
  | some i =>
      match i with
      | .Inop _s =>
          before
      | .Iop op args res _s =>
          add_op before res op args
      | .Iload chunk addr args dst _s =>
          add_load before dst chunk addr args
            (ValueAnalysis.aaddressing (PMap.get pc approx) addr args)
      | .Istore chunk addr args src _s =>
          let app := PMap.get pc approx
          let n := kill_loads_after_store app before chunk addr args
          add_store_result app n chunk addr args src
      | .Icall _sig ros args res _s =>
          match is_known_runtime_function dm ros with
          | none => empty_numbering
          | some bf =>
              let n := kill_cheap_computations before
              add_builtin n (.BR res) bf (args.map .BA)
      | .Itailcall _sig _ros _args =>
          empty_numbering
      | .Ibuiltin ef args res _s =>
          match ef with
          | .EF_external _ _ | .EF_runtime _ _ | .EF_malloc | .EF_free
          | .EF_inline_asm _ _ _ =>
              empty_numbering
          | .EF_vstore _ =>
              set_res_unknown (kill_all_loads before) res
          | .EF_builtin name sg =>
              match Builtins.lookup_builtin_function name sg with
              | some bf => add_builtin before res bf args
              | none    => set_res_unknown (kill_all_loads before) res
          | .EF_memcpy sz _al =>
              match args with
              | [dst, src] =>
                  let app := PMap.get pc approx
                  let adst := ValueAnalysis.aaddr_arg app dst
                  let asrc := ValueAnalysis.aaddr_arg app src
                  let n := kill_loads_after_storebytes before adst sz
                  set_res_unknown (add_memcpy before n asrc adst sz) res
              | _ =>
                  empty_numbering
          | .EF_vload _ | .EF_annot _ _ _ | .EF_annot_val _ _ _ | .EF_debug _ _ _ =>
              set_res_unknown before res
      | .Icond _cond _args _ifso _ifnot =>
          before
      | .Ijumptable _arg _tbl =>
          before
      | .Ireturn _optarg =>
          before

/-- The static analysis solves the dataflow inequations implied
  by the `transfer` function using the ``extended basic block'' solver,
  which produces sub-optimal solutions quickly.  The result is
  a mapping from program points to numberings. -/
def analyze (f : RTL.function) (dm : defmap) (approx : PMap VA.t) : Option (PMap numbering) :=
  BBlock_solver.fixpoint Numbering.LAT f.fn_code successors_instr (transfer f dm approx)
    f.fn_entrypoint

/-! # Code transformation -/

/-- The code transformation is performed instruction by instruction.
  `Iload` instructions, non-trivial `Iop` instructions, and `Ibuiltin`
  with known built-in functions are turned into move instructions if
  their result is already available in a register, as indicated by the
  numbering inferred at that program point.

  Some operations are so cheap to compute that it is generally not
  worth reusing their results.  These operations are detected by the
  function `is_trivial_op` in module `Op`. -/
def transf_instr (dm : defmap) (n : numbering) (instr : instruction) : instruction :=
  match instr with
  | .Iop op args res s =>
      if is_trivial_op op then instr else
        let (n1, vl) := valnum_regs n args
        match find_rhs n1 (.Op op vl) with
        | some r =>
            .Iop .Omove [r] res s
        | none =>
            let (op', args') := reduce _ combine_op n1 op args vl
            .Iop op' args' res s
  | .Iload chunk addr args dst s =>
      let (n1, vl) := valnum_regs n args
      match find_rhs n1 (.Load chunk addr vl .Ptop) with
      | some r =>
          .Iop .Omove [r] dst s
      | none =>
          let (addr', args') := reduce _ combine_addr n1 addr args vl
          .Iload chunk addr' args' dst s
  | .Istore chunk addr args src s =>
      let (n1, vl) := valnum_regs n args
      let (addr', args') := reduce _ combine_addr n1 addr args vl
      .Istore chunk addr' args' src s
  | .Icall _sg ros args res s =>
      match is_known_runtime_function dm ros with
      | none => instr
      | some bf =>
          let (n1, args') := valnum_builtin_args n (args.map .BA)
          match find_rhs n1 (.Builtin bf args') with
          | some r => .Iop .Omove [r] res s
          | none   => instr
  | .Ibuiltin (.EF_builtin name sg) args (.BR res) s =>
      match Builtins.lookup_builtin_function name sg with
      | some bf =>
          let (n1, args') := valnum_builtin_args n args
          match find_rhs n1 (.Builtin bf args') with
          | some r => .Iop .Omove [r] res s
          | none   => instr
      | none =>
          instr
  | .Icond cond args s1 s2 =>
      let (n1, vl) := valnum_regs n args
      match combine_cond' cond vl with
      | some b => .Inop (if b then s1 else s2)
      | none =>
          let (cond', args') := reduce _ combine_cond n1 cond args vl
          .Icond cond' args' s1 s2
  | _ =>
      instr

def transf_code (dm : defmap) (approxs : PMap numbering) (instrs : code) : code :=
  PTree.map (fun pc instr => transf_instr dm (PMap.get pc approxs) instr) instrs

def vanalyze := ValueAnalysis.analyze

abbrev globdefs := PTree.t (AST.globdef fundef Unit)

def transf_function (dm : defmap) (rm : romem) (f : function) : Errors.res function :=
  let approx := vanalyze rm f
  match analyze f dm approx with
  | none => .Error [.MSG "CSE failure"]
  | some approxs =>
      .OK (function.mkfunction
           f.fn_sig
           f.fn_params
           f.fn_stacksize
           (transf_code dm approxs f.fn_code)
           f.fn_entrypoint)

def transf_fundef (dm : defmap) (rm : romem) (f : fundef) : Errors.res fundef :=
  AST.transf_partial_fundef (transf_function dm rm) f

def transf_program (p : program) : Errors.res program :=
  AST.transform_partial_program (transf_fundef (AST.prog_defmap p) (ValueAnalysis.romem_for p)) p

end CompCert.CSE

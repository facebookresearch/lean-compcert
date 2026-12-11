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
import CompCert.lib.Maps
import CompCert.driver.Compopts
import CompCert.x86.Machregs
import CompCert.backend.Registers
import CompCert.backend.RTL
import CompCert.backend.Liveness
import CompCert.backend.ValueDomain
import CompCert.backend.ValueAnalysis
import CompCert.x86.ConstpropOp

-- Lean port of CompCert 3.17 backend/Constprop.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Constprop

/-! Constant propagation over RTL.  This is one of the optimizations
  performed at RTL level.  It proceeds by a standard dataflow analysis
  and the corresponding code rewriting. -/

-- Rocq: Require Import Coqlib Maps Integers Floats Lattice Kildall.
-- Rocq: Require Import AST Linking Builtins.
-- Rocq: Require Compopts Machregs.
-- Rocq: Require Import Op Registers RTL.
-- Rocq: Require Import Liveness ValueDomain ValueAOp ValueAnalysis.
-- Rocq: Require Import ConstpropOp.

open CompCert.Coqlib CompCert.Maps CompCert.Integers CompCert.Floats CompCert.Lattice
  CompCert.Kildall CompCert.AST CompCert.Linking CompCert.Builtins CompCert.Op CompCert.Registers
  CompCert.RTL CompCert.Liveness CompCert.ValueDomain CompCert.ValueAOp CompCert.ValueAnalysis
  CompCert.ConstpropOp

/-! The code transformation builds on the results of the static analysis
  of values from module `ValueAnalysis`.  It proceeds instruction by
  instruction.
- Operators whose arguments are all statically known are turned into
  ``load integer constant'', ``load float constant'' or ``load
  symbol address'' operations.  Likewise for loads whose result can
  be statically predicted.
- Operators for which some but not all arguments are known are subject
  to strength reduction (replacement by cheaper operators) and
  similarly for the addressing modes of load and store instructions.
- Cast operators that have no effect (because their arguments are
  already normalized to the destination type) are removed.
- Conditional branches and multi-way branches are statically resolved
  into `Inop` instructions when possible.
- Other instructions are unchanged.

  In addition, we try to jump over conditionals whose condition can
  be statically resolved based on the abstract state "after" the
  instruction that branches to the conditional.  A typical example is:
<<
          1: x := 0 and goto 2
          2: if (x == 0) goto 3 else goto 4
>>
    where other instructions branch into 2 with different abstract values
    for `x`.  We transform this code into:
<<
          1: x := 0 and goto 3
          2: if (x == 0) goto 3 else goto 4
>>
-/

def transf_ros (ae: aenv) (ros: Registers.reg ⊕ AST.ident) : Registers.reg ⊕ AST.ident :=
  match ros with
  | .inl r =>
      match areg ae r with
      | .Ptr (.Gl symb ofs) => if Ptrofs.eq ofs Ptrofs.zero then .inr symb else ros
      | _ => ros
  | .inr _ => ros

def successor_rec (n: Nat) (f: function) (ae: aenv) (pc: node) : node :=
  match n with
  | 0 => pc
  | n' + 1 =>
      match Maps.PTree.get pc f.fn_code with
      | some (.Inop s) =>
          successor_rec n' f ae s
      | some (.Icond cond args s1 s2) =>
          match resolve_branch (ValueAOp.eval_static_condition cond (aregs ae args)) with
          | some b => successor_rec n' f ae (if b then s1 else s2)
          | none => pc
      | _ => pc

def num_iter := 10

def successor (f: function) (ae: aenv) (pc: node) : node :=
  successor_rec num_iter f ae pc

def builtin_arg_reduction (ae: aenv) (a: AST.builtin_arg Registers.reg) : AST.builtin_arg Registers.reg :=
  match a with
  | .BA r =>
      match areg ae r with
      | .I n => .BA_int n
      | .L n => .BA_long n
      | .F n => if Compopts.generate_float_constants () then .BA_float n else a
      | .FS n => if Compopts.generate_float_constants () then .BA_single n else a
      | _ => a
  | .BA_splitlong hi lo =>
      match builtin_arg_reduction ae hi, builtin_arg_reduction ae lo with
      | .BA_int nhi, .BA_int nlo => .BA_long (Int64.ofwords nhi nlo)
      | hi', lo' => .BA_splitlong hi' lo'
  | .BA_addptr a1 a2 =>
      .BA_addptr (builtin_arg_reduction ae a1) (builtin_arg_reduction ae a2)
  | _ => a

def builtin_arg_strength_reduction
      (ae: aenv) (a: AST.builtin_arg Registers.reg) (c: AST.builtin_arg_constraint) :=
  let a' := builtin_arg_reduction ae a
  if Op.builtin_arg_ok a' c then a' else a

def builtin_args_strength_reduction
      (ae: aenv) (al: List (AST.builtin_arg Registers.reg)) (cl: List AST.builtin_arg_constraint) :
      List (AST.builtin_arg Registers.reg) :=
  match al with
  | [] => []
  | a :: al =>
      -- Lean: `List.hd OK_default cl` is `cl.head?.getD .OK_default`, `List.tl` is `List.tail`.
      builtin_arg_strength_reduction ae a (cl.head?.getD .OK_default)
      :: builtin_args_strength_reduction ae al (List.tail cl)

/-- For debug annotations, add constant values to the original info
    instead of replacing it. -/
def debug_strength_reduction (ae: aenv) (al: List (AST.builtin_arg Registers.reg)) : List (AST.builtin_arg Registers.reg) :=
  match al with
  | [] => []
  | a :: al =>
      let a' := builtin_arg_reduction ae a
      let al' := a :: debug_strength_reduction ae al
      match a, a' with
      | .BA _, .BA_int _ | .BA _, .BA_long _ | .BA _, .BA_float _ | .BA _, .BA_single _ => a' :: al'
      | _, _ => al'

def builtin_strength_reduction
             (ae: aenv) (ef: AST.external_function) (al: List (AST.builtin_arg Registers.reg)) :=
  match ef with
  | .EF_debug _ _ _ => debug_strength_reduction ae al
  | _ => builtin_args_strength_reduction ae al (Machregs.builtin_constraints ef)

-- Rocq: a commented-out `transf_builtin` (the `Ibuiltin` case of `transf_instr` below).

-- Lean: `ConstpropOp.const_for_result` takes Rocq's extraction parameter
-- `SelectOp.symbol_is_relocatable` explicitly (CONVENTIONS §4); it is passed here (ADAPTATIONS X9).
def transf_instr (f: function) (an: Maps.PMap VA.t) (rm: romem)
                        (pc: node) (instr: instruction) : instruction :=
  match Maps.PMap.get pc an with
  | .Bot =>
      instr
  | .State ae am =>
      match instr with
      | .Iop op args res s =>
          let aargs := aregs ae args
          let a := ValueAOp.eval_static_operation op aargs
          let s' := successor f (AE.set res a ae) s
          match ConstpropOp.const_for_result SelectOp.symbol_is_relocatable a with
          | some cop =>
              .Iop cop [] res s'
          | none =>
              let (op', args') := ConstpropOp.op_strength_reduction op args aargs
              .Iop op' args' res s'
      | .Iload chunk addr args dst s =>
          let aargs := aregs ae args
          let a := ValueDomain.loadv chunk rm am (ValueAOp.eval_static_addressing addr aargs)
          match ConstpropOp.const_for_result SelectOp.symbol_is_relocatable a with
          | some cop =>
              .Iop cop [] dst s
          | none =>
              let (addr', args') := ConstpropOp.addr_strength_reduction addr args aargs
              .Iload chunk addr' args' dst s
      | .Istore chunk addr args src s =>
          let aargs := aregs ae args
          let (addr', args') := ConstpropOp.addr_strength_reduction addr args aargs
          .Istore chunk addr' args' src s
      | .Icall sig ros args res s =>
          .Icall sig (transf_ros ae ros) args res s
      | .Itailcall sig ros args =>
          .Itailcall sig (transf_ros ae ros) args
      | .Ibuiltin ef args res s =>
          let dfl := instruction.Ibuiltin ef (builtin_strength_reduction ae ef args) res s
          match ef, res with
          | .EF_builtin name sg, .BR rd =>
              match Builtins.lookup_builtin_function name sg with
              | some bf =>
                  match eval_static_builtin_function ae am rm bf args with
                  | some a =>
                      match ConstpropOp.const_for_result SelectOp.symbol_is_relocatable a with
                      | some cop => .Iop cop [] rd s
                      | none => dfl
                  | none => dfl
              | none => dfl
          | _, _ => dfl
      | .Icond cond args s1 s2 =>
          let aargs := aregs ae args
          match resolve_branch (ValueAOp.eval_static_condition cond aargs) with
          | some b =>
              if b then .Inop s1 else .Inop s2
          | none =>
              let (cond', args') := ConstpropOp.cond_strength_reduction cond args aargs
              .Icond cond' args' s1 s2
      | .Ijumptable arg tbl =>
          match areg ae arg with
          | .I n =>
              match Coqlib.list_nth_z tbl (Int.unsigned n) with
              | some s => .Inop s
              | none => instr
          | _ => instr
      | _ =>
          instr

def transf_function (rm: romem) (f: function) : function :=
  let an := ValueAnalysis.analyze rm f
  function.mkfunction
    f.fn_sig
    f.fn_params
    f.fn_stacksize
    (Maps.PTree.map (transf_instr f an rm) f.fn_code)
    f.fn_entrypoint

def transf_fundef (rm: romem) (fd: fundef) : fundef :=
  AST.transf_fundef (transf_function rm) fd

def transf_program (p: program) : program :=
  let rm := romem_for p
  AST.transform_program (transf_fundef rm) p

end CompCert.Constprop

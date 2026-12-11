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
import CompCert.backend.Registers
import CompCert.backend.RTL
import CompCert.backend.Kildall
import CompCert.backend.NeedDomain
import CompCert.backend.ValueAnalysis
import CompCert.x86.NeedOp

-- Lean port of CompCert 3.17 backend/Deadcode.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Deadcode

/-! Elimination of unneeded computations over RTL. -/

-- Rocq: Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.
-- Rocq: Require Import AST Linking Builtins.
-- Rocq: Require Import Memory Registers Op RTL.
-- Rocq: Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

open CompCert.Coqlib CompCert.Maps CompCert.Errors CompCert.Integers CompCert.Floats
  CompCert.Lattice CompCert.Kildall CompCert.AST CompCert.Linking CompCert.Builtins
  CompCert.Registers CompCert.Op CompCert.RTL CompCert.ValueDomain CompCert.ValueAnalysis
  CompCert.NeedDomain CompCert.NeedOp

/-! # Part 1: the static analysis -/

def add_need_all (r: Registers.reg) (ne: nenv) : nenv :=
  NE.set r .All ne

def add_need (r: Registers.reg) (nv: nval) (ne: nenv) : nenv :=
  NE.set r (nlub nv (NE.get r ne)) ne

def add_needs_all (rl: List Registers.reg) (ne: nenv) : nenv :=
  match rl with
  | [] => ne
  | r1 :: rs => add_need_all r1 (add_needs_all rs ne)

def add_needs (rl: List Registers.reg) (nvl: List nval) (ne: nenv) : nenv :=
  match rl, nvl with
  | [], _ => ne
  | _ :: _, [] => add_needs_all rl ne
  | r1 :: rs, nv1 :: nvs => add_need r1 nv1 (add_needs rs nvs ne)

def add_ros_need_all (ros: Registers.reg ⊕ AST.ident) (ne: nenv) : nenv :=
  match ros with
  | .inl r => add_need_all r ne
  | .inr _ => ne

def add_opt_need_all (or: Option Registers.reg) (ne: nenv) : nenv :=
  match or with
  | some r => add_need_all r ne
  | none => ne

def kill (r: Registers.reg) (ne: nenv) : nenv := NE.set r .Nothing ne

def is_dead (v: nval) :=
  match v with | .Nothing => true | _ => false

def is_int_zero (v: nval) :=
  match v with | .I n => Int.eq n Int.zero | _ => false

def transfer_builtin_arg (nv: nval) (na: NA.t) (a: AST.builtin_arg Registers.reg) : NA.t :=
  let (ne, nm) := na
  match a with
  | .BA r => (add_need r nv ne, nm)
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _
  | .BA_addrstack _ | .BA_addrglobal _ _ => (ne, nm)
  | .BA_loadstack chunk ofs => (ne, nmem_add nm (.Stk ofs) (Memdata.size_chunk chunk))
  | .BA_loadglobal chunk id ofs => (ne, nmem_add nm (.Gl id ofs) (Memdata.size_chunk chunk))
  | .BA_splitlong hi lo =>
      transfer_builtin_arg .All (transfer_builtin_arg .All na hi) lo
  | .BA_addptr hi lo =>
      transfer_builtin_arg .All (transfer_builtin_arg .All na hi) lo

def transfer_builtin_args (na: NA.t) (al: List (AST.builtin_arg Registers.reg)) : NA.t :=
  List.foldl (transfer_builtin_arg .All) na al

def kill_builtin_res (res: AST.builtin_res Registers.reg) (ne: nenv) : nenv :=
  match res with
  | .BR r => kill r ne
  | _    => ne

def builtin_res_dead (res: AST.builtin_res Registers.reg) (ne: nenv) :=
  match res with
  | .BR r => is_dead (nreg ne r)
  | _ => false

def transfer_builtin (app: VA.t) (ef: AST.external_function)
                          (args: List (AST.builtin_arg Registers.reg)) (res: AST.builtin_res Registers.reg)
                          (ne: nenv) (nm: nmem) : NA.t :=
  match ef, args with
  | .EF_vload chunk, [a1] =>
      transfer_builtin_arg .All
        (kill_builtin_res res ne,
         nmem_add nm (ValueAnalysis.aaddr_arg app a1) (Memdata.size_chunk chunk))
        a1
  | .EF_vstore chunk, [a1, a2] =>
      transfer_builtin_arg .All
          (transfer_builtin_arg (store_argument chunk)
                                (kill_builtin_res res ne, nm) a2)
          a1
  | .EF_memcpy sz _, [dst, src] =>
      if nmem_contains nm (ValueAnalysis.aaddr_arg app dst) sz then
        transfer_builtin_args
           (kill_builtin_res res ne,
            nmem_add (nmem_remove nm (ValueAnalysis.aaddr_arg app dst) sz)
              (ValueAnalysis.aaddr_arg app src) sz)
           args
      else (ne, nm)
  | .EF_annot _ _ _, _ | .EF_annot_val _ _ _, _ =>
      transfer_builtin_args (kill_builtin_res res ne, nm) args
  | .EF_debug _ _ _, _ =>
      (kill_builtin_res res ne, nm)
  | .EF_builtin name sg, args =>
      match Builtins.lookup_builtin_function name sg with
      | some _ =>
           if builtin_res_dead res ne
           then (ne, nm)
           else transfer_builtin_args (kill_builtin_res res ne, nm) args
      | _ =>
           transfer_builtin_args (kill_builtin_res res ne, nmem_all) args
  | _, _ =>
      transfer_builtin_args (kill_builtin_res res ne, nmem_all) args

def transfer (f: function) (dm: defmap) (approx: Maps.PMap VA.t)
                    (pc: node) (after: NA.t) : NA.t :=
  let (ne, nm) := after
  match Maps.PTree.get pc f.fn_code with
  | none =>
      NA.bot
  | some (.Inop _) =>
      after
  | some (.Iop op args res _) =>
      let nres := nreg ne res
      if is_dead nres then after
      else if is_int_zero nres then (kill res ne, nm)
      else (add_needs args (NeedOp.needs_of_operation op nres) (kill res ne), nm)
  | some (.Iload chunk addr args dst _) =>
      let ndst := nreg ne dst
      if is_dead ndst then after
      else if is_int_zero ndst then (kill dst ne, nm)
      else (add_needs_all args (kill dst ne),
            nmem_add nm (ValueAnalysis.aaddressing (Maps.PMap.get pc approx) addr args) (Memdata.size_chunk chunk))
  | some (.Istore chunk addr args src _) =>
      let p := ValueAnalysis.aaddressing (Maps.PMap.get pc approx) addr args
      if nmem_contains nm p (Memdata.size_chunk chunk)
      then (add_needs_all args (add_need src (store_argument chunk) ne),
            nmem_remove nm p (Memdata.size_chunk chunk))
      else after
  | some (.Icall _ ros args res _) =>
      match is_known_runtime_function dm ros with
      | none =>
          (add_needs_all args (add_ros_need_all ros (kill res ne)), nmem_all)
      | some _ =>
        let nres := nreg ne res
        if is_dead nres
        then after
        else (add_needs_all args (add_ros_need_all ros (kill res ne)), nm)
  | some (.Itailcall _ ros args) =>
      (add_needs_all args (add_ros_need_all ros NE.bot),
       nmem_dead_stack f.fn_stacksize)
  | some (.Ibuiltin ef args res _) =>
      transfer_builtin (Maps.PMap.get pc approx) ef args res ne nm
  | some (.Icond cond args s1 s2) =>
      if s1 = s2 then after else
        (add_needs args (NeedOp.needs_of_condition cond) ne, nm)
  | some (.Ijumptable arg _) =>
      (add_need_all arg ne, nm)
  | some (.Ireturn optarg) =>
      (add_opt_need_all optarg ne, nmem_dead_stack f.fn_stacksize)

-- Rocq: Module DS := Backward_Dataflow_Solver(NA)(NodeSetBackward).
/-! Lean: the namespace `DS` of `Backward_Dataflow_Solver`'s declarations at `NA` and
`NodeSetBackward` that the Rocq text uses (CONVENTIONS §5). -/
namespace DS
abbrev L := NA.instSEMILATTICE
abbrev fixpoint {A : Type} :=
  @Kildall.Backward_Dataflow_Solver.fixpoint L Kildall.NodeSetBackward.instNODE_SET A
abbrev fixpoint_solution {A : Type} :=
  @Kildall.Backward_Dataflow_Solver.fixpoint_solution L Kildall.NodeSetBackward.instNODE_SET A
end DS

def analyze (f: function) (dm: defmap) (approx: Maps.PMap VA.t): Option (Maps.PMap NA.t) :=
  DS.fixpoint f.fn_code successors_instr
              (transfer f dm approx)

/-! # Part 2: the code transformation -/

def transf_instr (dm: defmap) (approx: Maps.PMap VA.t) (an: Maps.PMap NA.t)
                        (pc: node) (instr: instruction) : instruction :=
  match instr with
  | .Iop op args res s =>
      let nres := nreg (Maps.PMap.get pc an).1 res
      if is_dead nres then
        .Inop s
      else if is_int_zero nres then
        .Iop (.Ointconst Int.zero) [] res s
      else if NeedOp.operation_is_redundant op nres then
        match args with
        | arg :: _ => .Iop .Omove [arg] res s
        | [] => instr
      else
        instr
  | .Iload _ _ _ dst s =>
      let ndst := nreg (Maps.PMap.get pc an).1 dst
      if is_dead ndst then
        .Inop s
      else if is_int_zero ndst then
        .Iop (.Ointconst Int.zero) [] dst s
      else
        instr
  | .Istore chunk addr args _ s =>
      let p := ValueAnalysis.aaddressing (Maps.PMap.get pc approx) addr args
      if nmem_contains (Maps.PMap.get pc an).2 p (Memdata.size_chunk chunk)
      then instr
      else .Inop s
  | .Icall _ ros _ res s =>
      match is_known_runtime_function dm ros with
      | none =>
          instr
      | some _ =>
          let nres := nreg (Maps.PMap.get pc an).1 res
          if is_dead nres then .Inop s else instr
  | .Ibuiltin (.EF_memcpy sz _) [dst, _src] _ s =>
      if nmem_contains (Maps.PMap.get pc an).2 (ValueAnalysis.aaddr_arg (Maps.PMap.get pc approx) dst) sz
      then instr
      else .Inop s
  | .Ibuiltin (.EF_builtin name sg) _ res s =>
      match Builtins.lookup_builtin_function name sg, builtin_res_dead res (Maps.PMap.get pc an).1 with
      | some _, true => .Inop s
      | _, _ => instr
  | .Icond _ _ s1 s2 =>
      if s1 = s2 then .Inop s1 else instr
  | _ =>
      instr

def transf_function (dm: defmap) (rm: romem) (f: function) : Errors.res function :=
  let approx := ValueAnalysis.analyze rm f
  match analyze f dm approx with
  | some an =>
      .OK { fn_sig := f.fn_sig,
            fn_params := f.fn_params,
            fn_stacksize := f.fn_stacksize,
            fn_code := Maps.PTree.map (transf_instr dm approx an) f.fn_code,
            fn_entrypoint := f.fn_entrypoint }
  | none =>
      .Error [.MSG "Neededness analysis failed"]

def transf_fundef (dm: defmap) (rm: romem) (fd: fundef) : Errors.res fundef :=
  AST.transf_partial_fundef (transf_function dm rm) fd

def transf_program (p: program) : Errors.res program :=
  AST.transform_partial_program (transf_fundef (AST.prog_defmap p) (ValueAnalysis.romem_for p)) p

/-- Lean-only (old argument order): `transferBuiltinArg need arg state`. -/
abbrev transferBuiltinArg (need : nval) (arg : AST.builtin_arg Registers.reg) (state : NA.t) : NA.t :=
  transfer_builtin_arg need state arg

end CompCert.Deadcode

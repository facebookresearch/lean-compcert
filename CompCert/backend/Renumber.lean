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
import CompCert.lib.Postorder
import CompCert.backend.RTL

-- Lean port of CompCert 3.17 backend/Renumber.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Renumber

/-! Postorder renumbering of RTL control-flow graphs. -/

open RTL

/-! CompCert's dataflow analyses (module `Kildall`) are more precise
  and run faster when the sequence `1, 2, 3, ...`  is a postorder
  enumeration of the nodes of the control-flow graph.  This property
  can be guaranteed when generating the CFG (module `RTLgen`), but
  is, however, invalidated by further RTL optimization passes such as
  `Inlining`.

  In this module, we renumber the nodes of RTL control-flow graphs
  to restore the postorder property given above.  In passing,
  we also eliminate CFG nodes that are not reachable from the entry point:
  these nodes are dead code. -/

section RENUMBER

variable (pnum : Maps.PTree positive)   -- a postorder numbering

def renum_pc (pc: node) : node :=
  match Maps.PTree.get pc pnum with
  | some pc' => pc'
  | none => 1          -- impossible case, never exercised

def renum_instr (i: instruction) : instruction :=
  match i with
  | .Inop s => .Inop (renum_pc pnum s)
  | .Iop op args res s => .Iop op args res (renum_pc pnum s)
  | .Iload chunk addr args res s => .Iload chunk addr args res (renum_pc pnum s)
  | .Istore chunk addr args src s => .Istore chunk addr args src (renum_pc pnum s)
  | .Icall sg ros args res s => .Icall sg ros args res (renum_pc pnum s)
  | .Itailcall _ _ _ => i
  | .Ibuiltin ef args res s => .Ibuiltin ef args res (renum_pc pnum s)
  | .Icond cond args s1 s2 => .Icond cond args (renum_pc pnum s1) (renum_pc pnum s2)
  | .Ijumptable arg tbl => .Ijumptable arg (List.map (renum_pc pnum) tbl)
  | .Ireturn _ => i

def renum_node (c': code) (pc: node) (i: instruction) : code :=
  match Maps.PTree.get pc pnum with
  | none => c'
  | some pc' => Maps.PTree.set pc' (renum_instr pnum i) c'

def renum_cfg (c: code) : code :=
  Maps.PTree.fold (renum_node pnum) c Maps.PTree.empty

end RENUMBER

def transf_function (f: function) : function :=
  let pnum := Postorder.postorder (successors_map f) f.fn_entrypoint
  function.mkfunction
    f.fn_sig
    f.fn_params
    f.fn_stacksize
    (renum_cfg pnum f.fn_code)
    (renum_pc pnum f.fn_entrypoint)

def transf_fundef (fd: fundef) : fundef :=
  AST.transf_fundef transf_function fd

def transf_program (p: program) : program :=
  AST.transform_program transf_fundef p

/-! Lean-only: the numbering computed by `transf_function`, named for the proofs. -/

def pnum (f : function) : Maps.PTree positive :=
  Postorder.postorder (successors_map f) f.fn_entrypoint

end CompCert.Renumber

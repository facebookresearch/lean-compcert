-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.LTL
import CompCert.backend.RTLtyping

/-!
# A spill-all register allocator (test oracle)

Lean: an untrusted, total register allocator used by the tests of `Allocation.transf_function`
(`Test/Allocation.lean`): every pseudo-register lives in its own stack slot.  It was part of the
previous port's validator module (removed by track port-alloc); its output is always checked by
the validator of backend/Allocation.v.
-/

namespace CompCert.Allocation

/-! ## A self-contained spill-all oracle

Each RTL pseudo-register has a distinct abstract local slot.  Machine
registers are used only as short-lived operands/results.  This is intentionally
simple rather than clever: the validator above remains the trusted boundary.
-/

def spillLoc (env : RTLtyping.regenv) (reg : Registers.reg) : Locations.loc :=
  .S .Local (2 * (reg : Int)) (env reg)

private def emitMove (temp : Machregs.mreg) : Locations.loc → Locations.loc → LTL.bblock
  | .R source, .R dest => [.Lop .Omove [source] dest]
  | .S slot ofs ty, .R dest => [.Lgetstack slot ofs ty dest]
  | .R source, .S slot ofs ty => [.Lsetstack source slot ofs ty]
  | .S sourceSlot sourceOfs sourceTy, .S destSlot destOfs destTy =>
      [.Lgetstack sourceSlot sourceOfs sourceTy temp,
       .Lsetstack temp destSlot destOfs destTy]

private def emitMoves (temp : Machregs.mreg) : List (Locations.loc × Locations.loc) → LTL.bblock
  | [] => []
  | (source, dest) :: moves => emitMove temp source dest ++ emitMoves temp moves

private def scratchRegs : List Machregs.mreg :=
  [.AX, .CX, .DX, .SI, .DI, .R8, .R9, .R10, .R11, .R12, .R13, .R14]

private def operandMoves (env : RTLtyping.regenv) (regs : List Registers.reg) :
    Option (LTL.bblock × List Machregs.mreg) := do
  if regs.length ≤ scratchRegs.length then
    let targets := scratchRegs.take regs.length
    let moves := emitMoves .R15 (List.zip (regs.map (spillLoc env)) (targets.map Locations.loc.R))
    some (moves, targets)
  else none

private def moveRegToPair (env : RTLtyping.regenv) (reg : Registers.reg) :
    AST.rpair Locations.loc → Option LTL.bblock
  | .One target => some (emitMove .R15 (spillLoc env reg) target)
  | .Twolong _ _ => none

private def moveRegsToPairs (env : RTLtyping.regenv) :
    List Registers.reg → List (AST.rpair Locations.loc) → Option LTL.bblock
  | [], [] => some []
  | reg :: regs, pair :: pairs => do
      let first ← moveRegToPair env reg pair
      let rest ← moveRegsToPairs env regs pairs
      some (first ++ rest)
  | _, _ => none

private def movePairToReg (env : RTLtyping.regenv) :
    AST.rpair Locations.loc → Registers.reg → Option LTL.bblock
  | .One source, reg => some (emitMove .R15 source (spillLoc env reg))
  | .Twolong _ _, _ => none

private def movePairsToRegs (env : RTLtyping.regenv) :
    List (AST.rpair Locations.loc) → List Registers.reg → Option LTL.bblock
  | [], [] => some []
  | pair :: pairs, reg :: regs => do
      let first ← movePairToReg env pair reg
      let rest ← movePairsToRegs env pairs regs
      some (first ++ rest)
  | _, _ => none

private def builtinArgToLoc (env : RTLtyping.regenv) : AST.builtin_arg Registers.reg → AST.builtin_arg Locations.loc
  | .BA reg => .BA (spillLoc env reg)
  | .BA_int value => .BA_int value
  | .BA_long value => .BA_long value
  | .BA_float value => .BA_float value
  | .BA_single value => .BA_single value
  | .BA_loadstack chunk ofs => .BA_loadstack chunk ofs
  | .BA_addrstack ofs => .BA_addrstack ofs
  | .BA_loadglobal chunk id ofs => .BA_loadglobal chunk id ofs
  | .BA_addrglobal id ofs => .BA_addrglobal id ofs
  | .BA_splitlong high low => .BA_splitlong (builtinArgToLoc env high) (builtinArgToLoc env low)
  | .BA_addptr left right => .BA_addptr (builtinArgToLoc env left) (builtinArgToLoc env right)

private def spillResult (env : RTLtyping.regenv) : AST.builtin_res Registers.reg →
    AST.builtin_res Machregs.mreg × LTL.bblock
  | .BR reg => (.BR .AX, emitMove .R15 (.R .AX) (spillLoc env reg))
  | .BR_none => (.BR_none, [])
  | .BR_splitlong (.BR high) (.BR low) =>
      (.BR_splitlong (.BR .DX) (.BR .AX),
        emitMove .R15 (.R .DX) (spillLoc env high) ++
        emitMove .R15 (.R .AX) (spillLoc env low))
  | .BR_splitlong _ _ => (.BR_none, [])

private def translateInstr (f : RTL.function) (env : RTLtyping.regenv) :
    RTL.instruction → Option LTL.bblock
  | .Inop succ => some [.Lbranch succ]
  | .Iop .Omove [source] dest succ =>
      some (emitMove .R15 (spillLoc env source) (spillLoc env dest) ++ [.Lbranch succ])
  | .Iop op args dest succ => do
      let (moves, margs) ← operandMoves env args
      some (moves ++ [.Lop op margs .R15] ++
        emitMove .R14 (.R .R15) (spillLoc env dest) ++ [.Lbranch succ])
  | .Iload chunk addr args dest succ => do
      let (moves, margs) ← operandMoves env args
      some (moves ++ [.Lload chunk addr margs .R15] ++
        emitMove .R14 (.R .R15) (spillLoc env dest) ++ [.Lbranch succ])
  | .Istore chunk addr args source succ => do
      let (moves, margs) ← operandMoves env args
      some (moves ++ emitMove .R14 (spillLoc env source) (.R .R15) ++
        [.Lstore chunk addr margs .R15, .Lbranch succ])
  | .Icall sig fn args dest succ => do
      let argMoves ← moveRegsToPairs env args (Conventions1.loc_arguments sig)
      let (fnMoves, fn') ← match fn with
        | .inr id => some ([], Sum.inr id)
        | .inl reg => some (emitMove .R15 (spillLoc env reg) (.R .R11), Sum.inl .R11)
      let resultMoves ← movePairToReg env ((AST.map_rpair Locations.loc.R (Conventions1.loc_result sig))) dest
      some (fnMoves ++ argMoves ++ [.Lcall sig fn'] ++ resultMoves ++ [.Lbranch succ])
  | .Itailcall sig fn args => do
      let argMoves ← moveRegsToPairs env args (Conventions1.loc_arguments sig)
      let (fnMoves, fn') ← match fn with
        | .inr id => some ([], Sum.inr id)
        | .inl reg => some (emitMove .R15 (spillLoc env reg) (.R .R11), Sum.inl .R11)
      some (fnMoves ++ argMoves ++ [.Ltailcall sig fn'])
  | .Ibuiltin ef args res succ =>
      let (res', resultMoves) := spillResult env res
      some ([.Lbuiltin ef (args.map (builtinArgToLoc env)) res'] ++
        resultMoves ++ [.Lbranch succ])
  | .Icond cond args yes no => do
      let (moves, margs) ← operandMoves env args
      some (moves ++ [.Lcond cond margs yes no])
  | .Ijumptable arg table =>
      some (emitMove .R15 (spillLoc env arg) (.R .AX) ++ [.Ljumptable .AX table])
  | .Ireturn none => some [.Lreturn]
  | .Ireturn (some reg) => do
      let moves ← moveRegToPair env reg ((AST.map_rpair Locations.loc.R (Conventions1.loc_result f.fn_sig)))
      some (moves ++ [.Lreturn])

private def translateCode (f : RTL.function) (env : RTLtyping.regenv) : Errors.res LTL.code :=
  f.fn_code.fold (fun result pc instr => do
    let code ← result
    match translateInstr f env instr with
    | some block => .OK (code.set pc block)
    | none => .Error [.MSG "spill-all allocation failed at PC ", .POS pc]) (.OK Maps.PTree.empty)

def spillAll (env : RTLtyping.regenv) (f : RTL.function) : Errors.res LTL.function := do
  let code ← translateCode f env
  let entry := RTL.max_pc_function f + 1
  match movePairsToRegs env (Conventions.loc_parameters f.fn_sig) f.fn_params with
  | none => .Error [.MSG "spill-all parameter arity mismatch"]
  | some entryMoves =>
      pure {
        fn_sig := f.fn_sig
        fn_stacksize := f.fn_stacksize
        fn_code := code.set entry (entryMoves ++ [.Lbranch f.fn_entrypoint])
        fn_entrypoint := entry }

/-- The autonomous allocator first infers the unique register typing and then
uses the spill-all oracle.  Its output is still passed through the validator. -/
def regallocSpillAll (f : RTL.function) : Errors.res LTL.function := do
  spillAll (← RTLtyping.type_function f) f

end CompCert.Allocation

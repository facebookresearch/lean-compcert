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
import CompCert.backend.RTL
import CompCert.backend.Conventions

-- Lean port of CompCert 3.17 backend/Tailcall.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Tailcall

/-! Recognition of tail calls. -/

-- Rocq: Require Import Coqlib Maps AST Registers Op RTL Conventions.
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Registers CompCert.Op CompCert.RTL
  CompCert.Conventions

/-- An `Icall` instruction that stores its result in register `rreg`
  can be turned into a tail call if:
- its successor is a `Ireturn None` or `Ireturn (Some rreg)` instruction;
- the stack block of the current function is empty: `stacksize = 0`.

If the current function had a non-empty stack block, it could be that
the called function accesses it, for instance if a pointer into the
stack block is passed as an argument.  In this case, it would be
semantically incorrect to deallocate the stack block before the call,
as `Itailcall` does.  Therefore, the optimization can only be performed if
the stack block of the current function is empty, in which case it makes
no semantic difference to deallocate it before or after the call.

Another complication is that the `Ireturn` instruction does not, in general,
follow immediately the `Icall` instruction: the RTL code generator
can have inserted moves and no-ops between these instructions.
The general pattern we recognize is therefore:
<<
       r1 <- call(....)
       nop
       r2 <- r1
       r3 <- r2
       return r3
>>
The `is_return` function below recognizes this pattern. -/
def is_return : Nat → RTL.function → RTL.node → Registers.reg → Bool
  | 0, _, _, _ => false
  | n' + 1, f, pc, rret =>
      match f.fn_code.get pc with
      | some (.Ireturn none) => true
      | some (.Ireturn (some r)) => r == rret
      | some (.Inop s) => is_return n' f s rret
      | some (.Iop op args dst s) =>
          match is_move_operation op args with
          | none => false
          | some src =>
              -- Lean: `0 < dst` (registers are `positive = Nat`), see EXCEPTIONS.md (`BODY:`)
              if rret == src && decide (0 < dst)
              then is_return n' f s dst
              else false
      | _ => false


/-- To ensure termination, we bound arbitrarily the number of iterations
of the `is_return` function: we look ahead for a nop/move/return of length
at most `niter` instructions. -/
def niter : Nat := 5


-- Lean: `pc` is unused, as in Rocq.
set_option linter.unusedVariables false in
/-- The code transformation is straightforward: call instructions
  followed by an appropriate nop/move/return sequence become
  tail calls; other instructions are unchanged.

  To ensure that the resulting RTL code is well typed, we
  restrict the transformation to the cases where a tail call is
  allowed by the calling conventions, and where the result signatures
  match. -/
def transf_instr (f : RTL.function) (pc : RTL.node) (instr : RTL.instruction) :
    RTL.instruction :=
  match instr with
  | .Icall sig ros args res s =>
      -- Lean: `0 < res` (registers are `positive = Nat`), see EXCEPTIONS.md (`BODY:`)
      if is_return niter f s res
      && Conventions.tailcall_is_possible sig
      && (sig.sig_res == f.fn_sig.sig_res) && decide (0 < res)
      then .Itailcall sig ros args
      else instr
  | _ => instr

/-- A function is transformed only if its stack block is empty,
    as explained above. -/
def transf_function (f : RTL.function) : RTL.function :=
  if f.fn_stacksize == 0
  && f.fn_sig.sig_cc.cc_vararg == none
  then RTL.transf_function (transf_instr f) f
  else f

def transf_fundef (fd : RTL.fundef) : RTL.fundef :=
  AST.transf_fundef transf_function fd

def transf_program (p : RTL.program) : RTL.program :=
  AST.transform_program transf_fundef p

end CompCert.Tailcall

/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, Collège de France and Inria Paris            -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the GNU Lesser General Public License as        -/
/-  published by the Free Software Foundation, either version 2.1 of   -/
/-  the License, or  (at your option) any later version.               -/
/-  This file is also distributed under the terms of the               -/
/-  INRIA Non-Commercial License Agreement.                            -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.lib.Coqlib
import CompCert.common.AST
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.common.Values
import CompCert.common.Builtins0

-- Lean port of CompCert 3.17 x86/Builtins1.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Builtins1

/-! Platform-specific built-in functions -/

-- Rocq: From Coq Require Import String.
-- Rocq: Require Import Coqlib AST Integers Floats Values.
-- Rocq: Require Import Builtins0.
open CompCert.Coqlib CompCert.AST CompCert.Integers CompCert.Floats CompCert.Values
  CompCert.Builtins0

-- Rocq: Local Open Scope asttyp_scope.

inductive platform_builtin : Type where
  | BI_fmin
  | BI_fmax
  deriving Repr, DecidableEq, Inhabited

export platform_builtin (BI_fmin BI_fmax)

-- Rocq: Local Open Scope string_scope.

def platform_builtin_table : List (String × platform_builtin) :=
     ("__builtin_fmin", BI_fmin)
  :: ("__builtin_fmax", BI_fmax)
  :: []

def platform_builtin_sig (b : platform_builtin) : signature :=
  match b with
  | BI_fmin | BI_fmax => signature.mk' [.Xfloat, .Xfloat] .Xfloat

def platform_builtin_sem (b : platform_builtin) : builtin_sem (sig_res (platform_builtin_sig b)) :=
  match b with
  | BI_fmin =>
      mkbuiltin_n2t Tfloat Tfloat Xfloat
        (fun f1 f2 => match Float.compare f1 f2 with
                      | some .lt => f1
                      | some .eq | some .gt | none => f2)
  | BI_fmax =>
      mkbuiltin_n2t Tfloat Tfloat Xfloat
        (fun f1 f2 => match Float.compare f1 f2 with
                      | some .gt => f1
                      | some .eq | some .lt | none => f2)

abbrev eq_platform_builtin : (x y : platform_builtin) → Decidable (x = y) :=
  inferInstance

end CompCert.Builtins1

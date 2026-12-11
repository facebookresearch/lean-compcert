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
import CompCert.common.AST
import CompCert.common.Values

-- Lean port of CompCert 3.17 backend/Registers.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Registers

/-! Pseudo-registers and register states.

  This library defines the type of pseudo-registers (also known as
  "temporaries" in compiler literature) used in the RTL
  intermediate language.  We also define finite sets and finite maps
  over pseudo-registers. -/

-- Rocq: From Coq Require FSetAVL.
-- Rocq: Require Import Coqlib Maps Ordered.
-- Rocq: Require Import AST Values.
-- (Lean: Ordered is not opened: the port's file does not import it.)
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Values

abbrev reg : Type := positive

namespace Reg

abbrev eq := peq

abbrev typenv := PMap.t AST.typ

end Reg

/-! Mappings from registers to some type. -/

-- Lean: Rocq's `Module Regmap := PMap`: the namespace `Regmap` re-exports PMap's declarations
-- (the same constants).
namespace Regmap
export Maps.PMap (elt elt_eq t init get set gi gss gso gsspec gsident map gmap set2)
end Regmap

-- Rocq: Set Implicit Arguments.

def regmap_optget
    {A: Type} (or: Option reg) (dfl: A) (rs: Regmap.t A) : A :=
  match or with
  | none => dfl
  | some r => Regmap.get r rs

def regmap_optset
    {A: Type} (or: Option reg) (v: A) (rs: Regmap.t A) : Regmap.t A :=
  match or with
  | none => rs
  | some r => Regmap.set r v rs

def regmap_setres
    {A: Type} (res: AST.builtin_res reg) (v: A) (rs: Regmap.t A) : Regmap.t A :=
  match res with
  | .BR r => Regmap.set r v rs
  | _ => rs

-- Rocq: Declare Scope rtl.

scoped notation:max a:max " # " b:max " <- " c:max => Regmap.set b c a

scoped notation:max a:max " # " b:max => Regmap.get b a

scoped notation:max a:max " ## " b:max => List.map (fun r => Regmap.get r a) b

-- Rocq: Open Scope rtl.
-- (Lean: the notations are `scoped` in `CompCert.Registers`; `open CompCert.Registers` opens them.)

/-- Pointwise "less defined than" relation between register maps. -/
def regs_lessdef (rs1 rs2: Regmap.t Values.val) : Prop :=
  ∀ r, Values.Val.lessdef (rs1#r) (rs2#r)

theorem regs_lessdef_regs :
    ∀ rs1 rs2, regs_lessdef rs1 rs2 →
    ∀ rl, Values.Val.lessdef_list rs1##rl rs2##rl := by
  intro rs1 rs2 h rl
  induction rl with
  | nil => exact .lessdef_list_nil
  | cons r rl ih => exact .lessdef_list_cons (h r) ih

theorem set_reg_lessdef :
    ∀ r v1 v2 rs1 rs2,
    Values.Val.lessdef v1 v2 → regs_lessdef rs1 rs2 → regs_lessdef (rs1#r <- v1) (rs2#r <- v2) := by
  intro r v1 v2 rs1 rs2 hv hrs
  cases r with
  | zero => simpa [PMap.set, PMap.get, PTree.set.eq_def] using hrs
  | succ r =>
      intro r0
      by_cases heq : r0 = Nat.succ r
      · subst r0
        rw [PMap.gss _ (Nat.succ_pos r), PMap.gss _ (Nat.succ_pos r)]
        exact hv
      · rw [PMap.gso _ _ _ _ heq, PMap.gso _ _ _ _ heq]
        exact hrs r0

theorem set_res_lessdef :
    ∀ res v1 v2 rs1 rs2,
    Values.Val.lessdef v1 v2 → regs_lessdef rs1 rs2 →
    regs_lessdef (regmap_setres res v1 rs1) (regmap_setres res v2 rs2) := by
  intro res v1 v2 rs1 rs2 hv hrs
  cases res with
  | BR r => exact set_reg_lessdef _ _ _ _ _ hv hrs
  | BR_none | BR_splitlong => exact hrs

/-! Sets of registers -/

-- Lean: Rocq's `Module Regset := FSetAVL.Make(OrderedPositive)`. The port represents finite sets of
-- registers as `PTree Unit` with the FSet operations that the passes use (ADAPTATIONS.md).
def Regset := PTree Unit

namespace Regset

def empty : Regset := PTree.empty
def mem (r : reg) (s : Regset) : Bool := (PTree.get r s).isSome
def add (r : reg) (s : Regset) : Regset := PTree.set r () s
private def singleton (r : reg) : Regset := add r empty
def remove (r : reg) (s : Regset) : Regset := PTree.remove r s
def elements (s : Regset) : List reg := (PTree.elements s).map (·.1)
def union (left right : Regset) : Regset :=
  (PTree.elements left).foldl (fun acc entry => add entry.1 acc) right
/-- FSet's `Subset`, stated with `mem`. -/
def Subset (s1 s2 : Regset) : Prop := ∀ {r}, mem r s1 = true → mem r s2 = true

end Regset

end CompCert.Registers

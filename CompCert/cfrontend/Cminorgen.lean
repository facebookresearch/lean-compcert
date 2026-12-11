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
import CompCert.common.Errors
import CompCert.cfrontend.Csharpminor

-- Lean port of CompCert 3.17 cfrontend/Cminorgen.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Cminorgen

/-! Translation from Csharpminor to Cminor. -/

-- Rocq: From Coq Require Import FSets FSetAVL Orders Mergesort.
-- Rocq: Require Import Coqlib Maps Ordered Errors Integers Floats.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Csharpminor Cminor.

-- (Lean: Ordered is not opened: the port's file does not import it.)
open CompCert.Coqlib CompCert.Maps CompCert.Errors CompCert.Integers CompCert.Floats CompCert.AST
  CompCert.Linking CompCert.Csharpminor CompCert.Cminor

-- Rocq: Local Open Scope string_scope.

-- Rocq: Local Open Scope error_monad_scope.

/-! The main task in translating Csharpminor to Cminor is to explicitly
  stack-allocate local variables whose address is taken: these local
  variables become sub-blocks of the Cminor stack data block for the
  current function.  Taking the address of such a variable becomes
  a `Oaddrstack` operation with the corresponding offset.  Accessing
  or assigning such a variable becomes a load or store operation at
  that address.  Only scalar local variables whose address is never
  taken in the Csharpminor code can be mapped to Cminor local
  variable, since the latter do not reside in memory.

  Another task performed during the translation to Cminor is to
  transform the Clight-like `switch` construct of Csharpminor
  into the simpler, lower-level `switch` constructs of Cminor. -/

/-! # Handling of variables -/

/-- To every Csharpminor variable, the compiler associates its offset
  in the Cminor stack data block. -/
abbrev compilenv := PTree Int

/-- Generation of a Cminor expression for taking the address of
  a Csharpminor variable. -/
def var_addr (cenv : compilenv) (id : AST.ident) : Cminor.expr :=
  match PTree.get id cenv with
  | some ofs => .Econst (.Oaddrstack (Ptrofs.repr ofs))
  | none     => .Econst (.Oaddrsymbol id Ptrofs.zero)

/-! # Translation of expressions and statements. -/

/-- Translation of constants. -/
def transl_constant (cst : Csharpminor.constant) : Cminor.constant :=
  match cst with
  | Csharpminor.Ointconst n =>
      .Ointconst n
  | Csharpminor.Ofloatconst n =>
      .Ofloatconst n
  | Csharpminor.Osingleconst n =>
      .Osingleconst n
  | Csharpminor.Olongconst n =>
      .Olongconst n

/-- Translation of expressions. -/
def transl_expr (cenv : compilenv) (e : Csharpminor.expr) : res Cminor.expr :=
  match e with
  | Csharpminor.Evar id =>
      .OK (.Evar id)
  | Csharpminor.Eaddrof id =>
      .OK (var_addr cenv id)
  | Csharpminor.Econst cst =>
      .OK (.Econst (transl_constant cst))
  | Csharpminor.Eunop op e1 => do
      let te1 ← transl_expr cenv e1
      pure (.Eunop op te1)
  | Csharpminor.Ebinop op e1 e2 => do
      let te1 ← transl_expr cenv e1
      let te2 ← transl_expr cenv e2
      pure (.Ebinop op te1 te2)
  | Csharpminor.Eload chunk e => do
      let te ← transl_expr cenv e
      pure (.Eload chunk te)

def transl_exprlist (cenv : compilenv) (el : List Csharpminor.expr) : res (List Cminor.expr) :=
  match el with
  | [] =>
      .OK []
  | e1 :: e2 => do
      let te1 ← transl_expr cenv e1
      let te2 ← transl_exprlist cenv e2
      pure (te1 :: te2)

/-- To translate `switch` statements, we wrap the statements associated with
  the various cases in a cascade of nested Cminor blocks.
  The multi-way branch is performed by a Cminor `switch`
  statement that exits to the appropriate case.  For instance:
<<
switch (e) {        --->    block { block { block {
  case N1: s1;                switch (e) { N1: exit 0; N2: exit 1; default: exit 2; }
  case N2: s2;                } ; s1  // with exits shifted by 2
  default: s;                 } ; s2  // with exits shifted by 1
}                             } ; s   // with exits unchanged
>>
  To shift `exit` statements appropriately, we use a second
  compile-time environment, of type `exit_env`, which
  records the blocks inserted during the translation.
  A `true` element means the block was present in the original code;
  a `false` element, that it was inserted during translation. -/
abbrev exit_env := List Bool

def shift_exit (e : exit_env) (n : Nat) : Nat :=
  match e, n with
  | [], _ => n
  | false :: e', _ => Nat.succ (shift_exit e' n)
  | true :: _, 0 => 0
  | true :: e', m + 1 => Nat.succ (shift_exit e' m)

def switch_table (ls : lbl_stmt) (k : Nat) : List (Int × Nat) × Nat :=
  match ls with
  | LSnil =>
      ([], k)
  | LScons none _ rem =>
      let (tbl, _dfl) := switch_table rem (Nat.succ k); (tbl, k)
  | LScons (some ni) _ rem =>
      let (tbl, dfl) := switch_table rem (Nat.succ k); ((ni, k) :: tbl, dfl)

def switch_env (ls : lbl_stmt) (e : exit_env) : exit_env :=
  match ls with
  | LSnil => e
  | LScons _ _ ls' => false :: switch_env ls' e

mutual

/-- Translation of statements.  The nonobvious part is
  the translation of `switch` statements, outlined above. -/
def transl_stmt (cenv : compilenv) (xenv : exit_env) (s : Csharpminor.stmt) :
    res Cminor.stmt :=
  match s with
  | Csharpminor.Sskip =>
      .OK .Sskip
  | Csharpminor.Sset id e => do
      let te ← transl_expr cenv e
      pure (.Sassign id te)
  | Csharpminor.Sstore chunk e1 e2 => do
      let te1 ← transl_expr cenv e1
      let te2 ← transl_expr cenv e2
      pure (.Sstore chunk te1 te2)
  | Csharpminor.Scall optid sig e el => do
      let te ← transl_expr cenv e
      let tel ← transl_exprlist cenv el
      pure (.Scall optid sig te tel)
  | Csharpminor.Sbuiltin optid ef el => do
      let tel ← transl_exprlist cenv el
      pure (.Sbuiltin optid ef tel)
  | Csharpminor.Sseq s1 s2 => do
      let ts1 ← transl_stmt cenv xenv s1
      let ts2 ← transl_stmt cenv xenv s2
      pure (.Sseq ts1 ts2)
  | Csharpminor.Sifthenelse e s1 s2 => do
      let te ← transl_expr cenv e
      let ts1 ← transl_stmt cenv xenv s1
      let ts2 ← transl_stmt cenv xenv s2
      pure (.Sifthenelse te ts1 ts2)
  | Csharpminor.Sloop s => do
      let ts ← transl_stmt cenv xenv s
      pure (.Sloop ts)
  | Csharpminor.Sblock s => do
      let ts ← transl_stmt cenv (true :: xenv) s
      pure (.Sblock ts)
  | Csharpminor.Sexit n =>
      .OK (.Sexit (shift_exit xenv n))
  | Csharpminor.Sswitch long e ls =>
      let (tbl, dfl) := switch_table ls 0
      -- Lean: Rocq's `do te <- transl_expr cenv e; ...` with the bind unfolded (as in the
      -- previous port; the proofs case on this `match`).
      match transl_expr cenv e with
      | .Error msg => .Error msg
      | .OK te =>
          transl_lblstmt cenv (switch_env ls xenv) ls (.Sswitch long te tbl dfl)
  | Csharpminor.Sreturn none =>
      .OK (.Sreturn none)
  | Csharpminor.Sreturn (some e) => do
      let te ← transl_expr cenv e
      pure (.Sreturn (some te))
  | Csharpminor.Slabel lbl s => do
      let ts ← transl_stmt cenv xenv s; pure (.Slabel lbl ts)
  | Csharpminor.Sgoto lbl =>
      .OK (.Sgoto lbl)

def transl_lblstmt (cenv : compilenv) (xenv : exit_env) (ls : Csharpminor.lbl_stmt)
    (body : Cminor.stmt) : res Cminor.stmt :=
  match ls with
  | Csharpminor.LSnil =>
      .OK (.Sseq (.Sblock body) .Sskip)
  | Csharpminor.LScons _ s ls' => do
      let ts ← transl_stmt cenv xenv s
      transl_lblstmt cenv (List.tail xenv) ls' (.Sseq (.Sblock body) ts)

end

/-! # Stack layout -/

/-! Layout of the Cminor stack data block and construction of the
  compilation environment.  Every Csharpminor local variable is
  allocated a slot in the Cminor stack data.  Sufficient padding is
  inserted to ensure adequate alignment of addresses. -/

def block_alignment (sz : Int) : Int :=
  if sz < 2 then 1
  else if sz < 4 then 2
  else if sz < 8 then 4 else 8

def assign_variable
    (cenv_stacksize : compilenv × Int) (id_sz : AST.ident × Int) : compilenv × Int :=
  let (id, sz) := id_sz
  let (cenv, stacksize) := cenv_stacksize
  let ofs := align stacksize (block_alignment sz)
  (PTree.set id ofs cenv, ofs + max 0 sz)

def assign_variables (cenv_stacksize : compilenv × Int) (vars : List (AST.ident × Int)) :
    compilenv × Int :=
  List.foldl assign_variable cenv_stacksize vars

/-! Before allocating stack slots, we sort variables by increasing size
  so as to minimize padding. -/

namespace VarOrder
abbrev t := (AST.ident × Int)
def leb (v1 v2 : t) : Bool := proj_sumbool (zle (Prod.snd v1) (Prod.snd v2))
theorem leb_total : ∀ v1 v2, leb v1 v2 = true ∨ leb v2 v1 = true := by
  intro v1 v2
  unfold leb
  rcases Int.le_total v1.2 v2.2 with h | h
  · exact .inl (proj_sumbool_is_true _ _ h)
  · exact .inr (proj_sumbool_is_true _ _ h)
end VarOrder

/-! Lean: Rocq's `Module VarSort := Mergesort.Sort(VarOrder)`, specialised (P13): Rocq's
`Mergesort.Sort` at the executable-definition level, so that the stack-slot assignment (including
the order of equal-sized variables) is CompCert 3.17's. The comparator `VarOrder.leb` is written
`a1.2 ≤ a2.2` (`VarOrder.leb` is its `proj_sumbool`); it chooses its left argument on ties. -/
namespace VarSort

/-- `Mergesort.Sort.merge`, specialized to `VarOrder`. -/
def merge (l1 l2 : List (AST.ident × Int)) : List (AST.ident × Int) :=
  match l1, l2 with
  | [], l | l, [] => l
  | a1 :: r1, a2 :: r2 =>
      if a1.2 ≤ a2.2 then a1 :: merge r1 (a2 :: r2)
      else a2 :: merge (a1 :: r1) r2
termination_by (l1.length, l2.length)

/-- `Mergesort.Sort.merge_list_to_stack`, specialized to `VarOrder`. -/
def merge_list_to_stack
    (stack : List (Option (List (AST.ident × Int)))) (l : List (AST.ident × Int)) :
    List (Option (List (AST.ident × Int))) :=
  match stack with
  | [] => [some l]
  | none :: rest => some l :: rest
  | some l' :: rest => none :: merge_list_to_stack rest (merge l' l)

/-- `Mergesort.Sort.merge_stack`, specialized to `VarOrder`. -/
def merge_stack :
    List (Option (List (AST.ident × Int))) → List (AST.ident × Int)
  | [] => []
  | none :: rest => merge_stack rest
  | some l :: rest => merge l (merge_stack rest)

/-- `Mergesort.Sort.iter_merge`, specialized to `VarOrder`. -/
def iter_merge
    (stack : List (Option (List (AST.ident × Int)))) :
    List (AST.ident × Int) → List (AST.ident × Int)
  | [] => merge_stack stack
  | a :: rest => iter_merge (merge_list_to_stack stack [a]) rest

/-- `Mergesort.Sort.sort`, specialized to `VarOrder`. -/
def sort (vars : List (AST.ident × Int)) : List (AST.ident × Int) :=
  iter_merge [] vars

end VarSort

def build_compilenv (f : Csharpminor.function) : compilenv × Int :=
  assign_variables (PTree.empty, 0) (VarSort.sort (Csharpminor.fn_vars f))

/-! # Translation of functions -/

/-- Translation of a Csharpminor function.  We must check that the
  required Cminor stack block is no bigger than `Int.max_signed`,
  otherwise address computations within the stack block could
  overflow machine arithmetic and lead to incorrect code. -/
def transl_funbody
      (cenv : compilenv) (stacksize : Int) (f : Csharpminor.function) :
      res Cminor.function := do
   let tbody ← transl_stmt cenv [] f.fn_body
   pure
     { fn_sig := Csharpminor.fn_sig f
       fn_params := Csharpminor.fn_params f
       fn_vars := Csharpminor.fn_temps f
       fn_stackspace := stacksize
       fn_body := tbody }

def transl_function (f : Csharpminor.function) : res Cminor.function :=
  let (cenv, stacksize) := build_compilenv f
  if stacksize ≤ Ptrofs.max_unsigned
  then transl_funbody cenv stacksize f
  else Error (msg "Cminorgen: too many local variables, stack size exceeded")

def transl_fundef (f : Csharpminor.fundef) : res Cminor.fundef :=
  AST.transf_partial_fundef transl_function f

def transl_program (p : Csharpminor.program) : res Cminor.program :=
  AST.transform_partial_program transl_fundef p

end CompCert.Cminorgen

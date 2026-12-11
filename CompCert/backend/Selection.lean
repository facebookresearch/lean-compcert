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

import CompCert.backend.Cminortyping
import CompCert.backend.SelectDiv
import CompCert.lean.exec.SwitchCompile
import CompCert.driver.Compopts
import CompCert.x86.Machregs
import CompCert.x86.SelectLong
import CompCert.x86.Builtins1

-- Lean port of CompCert 3.17 backend/Selection.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Selection

/-! Instruction selection -/

/-! The instruction selection pass recognizes opportunities for using
  combined arithmetic and logical operations and addressing modes
  offered by the target processor.  For instance, the expression `x + 1`
  can take advantage of the "immediate add" instruction of the processor,
  and on the PowerPC, the expression `(x >> 6) & 0xFF` can be turned
  into a "rotate and mask" instruction.

  Instruction selection proceeds by bottom-up rewriting over expressions.
  The source language is Cminor and the target language is CminorSel. -/

-- Rocq: From Coq Require String.
-- Rocq: Require Import Coqlib Maps.
-- Rocq: Require Import AST Errors Integers Globalenvs Builtins Switch.
-- Rocq: Require Cminor.
-- Rocq: Require Import Op CminorSel Cminortyping.
-- Rocq: Require Import SelectOp SplitLong SelectLong SelectDiv.
-- Rocq: Require Machregs.

-- Lean: Rocq's extraction `Parameter SelectOp.symbol_is_relocatable` is an explicit argument
-- (CONVENTIONS §4): `sel_constant`, `sel_expr`, ..., `sel_stmt`, `sel_function`,
-- `sel_fundef` take it (named `relocatable`, after `hf` where Rocq has the section context `{hf}`,
-- itself an explicit first argument), and `sel_program` passes the driver's policy
-- `programSymbolIsRelocatable p` (ADAPTATIONS X9).
-- `load`/`store` keep Rocq's arity: their `addressing` does not read the predicate.

open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Errors CompCert.Integers
  CompCert.Globalenvs CompCert.Builtins CompCert.Switch CompCert.Op CompCert.CminorSel
  CompCert.Cminortyping CompCert.SelectOp CompCert.SelectLong CompCert.SelectDiv
-- Lean: Rocq's `Require Import SplitLong SelectLong` lets SelectLong shadow SplitLong; the shadowed
-- names are hidden.
open SplitLong hiding addl andl cmpl cmplu divls_base divlu_base floatoflong intoflong is_longconst longconst longoffloat longofint longofintu longofsingle modls_base modlu_base mull mullhs mullhu mullimm negl notl orl shll shllimm shrl shrlimm shrlu shrluimm shrxlimm singleoflong subl xorl

abbrev Expr := CminorSel.expr
abbrev ExprList := CminorSel.exprlist
abbrev CondExpr := CminorSel.condexpr
abbrev ExitExpr := CminorSel.exitexpr
abbrev Statement := CminorSel.stmt

-- Rocq: Local Open Scope cminorsel_scope.
-- Rocq: Local Open Scope error_monad_scope.

/-! Conversion of conditions -/

def condexpr_of_expr : Expr → CondExpr
  | .Eop (.Ocmp cond) args => .CEcond cond args
  | .Econdition cond ifso ifnot =>
      .CEcondition cond (condexpr_of_expr ifso) (condexpr_of_expr ifnot)
  | .Elet value body => .CElet value (condexpr_of_expr body)
  | expr => .CEcond (.Ccompuimm .Cne 0) (.Econs expr .Enil)

def condition_of_expr : Expr → Op.condition × ExprList
  | .Eop (.Ocmp cond) args => (cond, args)
  | expr => (.Ccompuimm .Cne 0, .Econs expr .Enil)

/-! Conversion of loads and stores -/

-- Lean: `loadWith`/`storeWith` are Rocq's `load`/`store` with the extraction parameter
-- `symbol_is_relocatable` as an explicit argument (ADAPTATIONS X9); `load`/`store` apply them to
-- `SelectOp.symbol_is_relocatable`.
def loadWith (relocatable : AST.ident → Bool) (chunk : AST.memory_chunk) (address : Expr) : Expr :=
  let (mode, args) := SelectOp.addressingWith relocatable chunk address
  .Eload chunk mode args

def load : AST.memory_chunk → Expr → Expr := loadWith SelectOp.symbol_is_relocatable

def storeWith (relocatable : AST.ident → Bool) (chunk : AST.memory_chunk)
    (address value : Expr) : Statement :=
  let (mode, args) := SelectOp.addressingWith relocatable chunk address
  .Sstore chunk mode args value

def store : AST.memory_chunk → Expr → Expr → Statement := storeWith SelectOp.symbol_is_relocatable

/-! Instruction selection for operator applications.  Most of the work
    is done by the processor-specific smart constructors defined
    in modules `SelectOp` and `SelectLong`. -/

-- Rocq: `Section SELECTION`, with `Variable defmap` and `Context {hf: helper_functions}`.

abbrev globdef := AST.globdef Cminor.fundef Unit

def sel_constant (relocatable : AST.ident → Bool) : Cminor.constant → Expr
  | .Ointconst n => .Eop (.Ointconst n) .Enil
  | .Ofloatconst f => .Eop (.Ofloatconst f) .Enil
  | .Osingleconst f => .Eop (.Osingleconst f) .Enil
  | .Olongconst n => SelectLong.longconst n
  | .Oaddrsymbol id ofs => SelectOp.addrsymbol relocatable id ofs
  | .Oaddrstack ofs => SelectOp.addrstack ofs

def sel_unop (hf : helper_functions) (op : Cminor.unary_operation) (arg : Expr) : Expr :=
  match op with
  | .Ocast8unsigned => SelectOp.cast8unsigned arg
  | .Ocast8signed => SelectOp.cast8signed arg
  | .Ocast16unsigned => SelectOp.cast16unsigned arg
  | .Ocast16signed => SelectOp.cast16signed arg
  | .Onegint => SelectOp.negint arg
  | .Onotint => SelectOp.notint arg
  | .Onegf => SelectOp.negf arg
  | .Oabsf => SelectOp.absf arg
  | .Onegfs => SelectOp.negfs arg
  | .Oabsfs => SelectOp.absfs arg
  | .Osingleoffloat => SelectOp.singleoffloat arg
  | .Ofloatofsingle => SelectOp.floatofsingle arg
  | .Ointoffloat => SelectOp.intoffloat arg
  | .Ointuoffloat => SelectOp.intuoffloat arg
  | .Ofloatofint => SelectOp.floatofint arg
  | .Ofloatofintu => SelectOp.floatofintu arg
  | .Ointofsingle => SelectOp.intofsingle arg
  | .Ointuofsingle => SelectOp.intuofsingle arg
  | .Osingleofint => SelectOp.singleofint arg
  | .Osingleofintu => SelectOp.singleofintu arg
  | .Onegl => SelectLong.negl arg
  | .Onotl => SelectLong.notl arg
  | .Ointoflong => SelectLong.intoflong arg
  | .Olongofint => SelectLong.longofint arg
  | .Olongofintu => SelectLong.longofintu arg
  | .Olongoffloat => SelectLong.longoffloat (hf := hf) arg
  | .Olonguoffloat => longuoffloat (hf := hf) arg
  | .Ofloatoflong => SelectLong.floatoflong (hf := hf) arg
  | .Ofloatoflongu => floatoflongu (hf := hf) arg
  | .Olongofsingle => SelectLong.longofsingle (hf := hf) arg
  | .Olonguofsingle => longuofsingle (hf := hf) arg
  | .Osingleoflong => SelectLong.singleoflong (hf := hf) arg
  | .Osingleoflongu => singleoflongu (hf := hf) arg

def sel_binop (hf : helper_functions) (op : Cminor.binary_operation) (arg₁ arg₂ : Expr) : Expr :=
  match op with
  | .Oadd => SelectOp.add arg₁ arg₂
  | .Osub => SelectOp.sub arg₁ arg₂
  | .Omul => SelectOp.mul arg₁ arg₂
  | .Odiv => divs arg₁ arg₂
  | .Odivu => divu arg₁ arg₂
  | .Omod => mods arg₁ arg₂
  | .Omodu => modu arg₁ arg₂
  | .Oand => SelectOp.and arg₁ arg₂
  | .Oor => SelectOp.or arg₁ arg₂
  | .Oxor => SelectOp.xor arg₁ arg₂
  | .Oshl => SelectOp.shl arg₁ arg₂
  | .Oshr => SelectOp.shr arg₁ arg₂
  | .Oshru => SelectOp.shru arg₁ arg₂
  | .Oaddf => SelectOp.addf arg₁ arg₂
  | .Osubf => SelectOp.subf arg₁ arg₂
  | .Omulf => SelectOp.mulf arg₁ arg₂
  | .Odivf => divf arg₁ arg₂
  | .Oaddfs => SelectOp.addfs arg₁ arg₂
  | .Osubfs => SelectOp.subfs arg₁ arg₂
  | .Omulfs => SelectOp.mulfs arg₁ arg₂
  | .Odivfs => divfs arg₁ arg₂
  | .Oaddl => SelectLong.addl arg₁ arg₂
  | .Osubl => SelectLong.subl arg₁ arg₂
  | .Omull => SelectLong.mull (hf := hf) arg₁ arg₂
  | .Odivl => divls (hf := hf) arg₁ arg₂
  | .Odivlu => divlu (hf := hf) arg₁ arg₂
  | .Omodl => modls (hf := hf) arg₁ arg₂
  | .Omodlu => modlu (hf := hf) arg₁ arg₂
  | .Oandl => SelectLong.andl arg₁ arg₂
  | .Oorl => SelectLong.orl arg₁ arg₂
  | .Oxorl => SelectLong.xorl arg₁ arg₂
  | .Oshll => SelectLong.shll (hf := hf) arg₁ arg₂
  | .Oshrl => SelectLong.shrl (hf := hf) arg₁ arg₂
  | .Oshrlu => SelectLong.shrlu (hf := hf) arg₁ arg₂
  | .Ocmp c => SelectOp.comp c arg₁ arg₂
  | .Ocmpu c => SelectOp.compu c arg₁ arg₂
  | .Ocmpf c => SelectOp.compf c arg₁ arg₂
  | .Ocmpfs c => SelectOp.compfs c arg₁ arg₂
  | .Ocmpl c => SelectLong.cmpl c arg₁ arg₂
  | .Ocmplu c => SelectLong.cmplu c arg₁ arg₂

def sel_select (ty : AST.typ) (cond ifso ifnot : Expr) : Expr :=
  let (test, args) := condition_of_expr cond
  if SelectOp.select_supported ty then SelectOp.select ty test args ifso ifnot
  else .Econdition (condexpr_of_expr cond) ifso ifnot

/-! Conversion from Cminor expression to Cminorsel expressions -/

def sel_expr (hf : helper_functions) (relocatable : AST.ident → Bool) : Cminor.expr → Expr
  | .Evar id => .Evar id
  | .Econst constant => sel_constant relocatable constant
  | .Eunop op arg => sel_unop hf op (sel_expr hf relocatable arg)
  | .Ebinop op arg₁ arg₂ =>
      sel_binop hf op (sel_expr hf relocatable arg₁) (sel_expr hf relocatable arg₂)
  | .Eload chunk address => loadWith relocatable chunk (sel_expr hf relocatable address)

def sel_exprlist (hf : helper_functions) (relocatable : AST.ident → Bool) : List Cminor.expr → ExprList
  | [] => .Enil
  | expr :: rest =>
      .Econs (sel_expr hf relocatable expr) (sel_exprlist hf relocatable rest)

def sel_select_expr (hf : helper_functions) (relocatable : AST.ident → Bool) (ty : AST.typ)
    (cond ifso ifnot : Cminor.expr) : Expr :=
  let (test, args) := condition_of_expr (sel_expr hf relocatable cond)
  SelectOp.select ty test args (sel_expr hf relocatable ifso)
    (sel_expr hf relocatable ifnot)


/-! Recognition of immediate calls and calls to built-in functions
    that should be inlined -/

inductive call_kind where
  | Call_default
  | Call_imm (id : AST.ident)
  | Call_builtin (ef : AST.external_function)

def expr_is_addrof_ident : Cminor.expr → Option AST.ident
  | .Econst (.Oaddrsymbol id ofs) => if Ptrofs.eq ofs Ptrofs.zero then some id else none
  | _ => none

def classify_call (defmap : Maps.PTree globdef) (expr : Cminor.expr) : call_kind :=
  match expr_is_addrof_ident expr with
  | none => .Call_default
  | some id =>
      match defmap.get id with
      | some (.Gfun (.External ef)) =>
          if (AST.ef_inline ef) then .Call_builtin ef else .Call_imm id
      | _ => .Call_imm id

/-! Builtin arguments and results -/

def sel_builtin_arg (hf : helper_functions) (relocatable : AST.ident → Bool) (expr : Cminor.expr)
    (constraint : AST.builtin_arg_constraint) :
    AST.builtin_arg Expr :=
  let selected := sel_expr hf relocatable expr
  let arg := SelectOp.builtin_arg selected
  if Op.builtin_arg_ok arg constraint then arg else .BA selected


def sel_builtin_args (hf : helper_functions) (relocatable : AST.ident → Bool) :
    List Cminor.expr → List AST.builtin_arg_constraint → List (AST.builtin_arg Expr)
  | [], _ => []
  | expr :: rest, constraints =>
      sel_builtin_arg hf relocatable expr (constraints.head?.getD .OK_default) ::
        sel_builtin_args hf relocatable rest constraints.tail


def sel_builtin_res : Option AST.ident → AST.builtin_res AST.ident
  | none => .BR_none
  | some id => .BR id

/-! Known builtin functions -/

def sel_known_builtin (bf : Builtins.builtin_function) (args : ExprList) : Option Expr :=
  match bf, args with
  | .BI_platform b, _ =>
      SelectOp.platform_builtin b args
  | .BI_standard (.BI_select ty), .Econs a1 (.Econs a2 (.Econs a3 .Enil)) =>
      some (sel_select ty a1 a2 a3)
  | .BI_standard .BI_fabs, .Econs a1 .Enil =>
      some (SelectOp.absf a1)
  | .BI_standard .BI_fabsf, .Econs a1 .Enil =>
      some (SelectOp.absfs a1)
  | _, _ =>
      none

/-- A CminorSel statement that does nothing, like `Sskip`, but reduces. -/
def Sno_op : Statement := .Sseq .Sskip .Sskip

/-! Builtin functions in general -/

def sel_builtin_default (hf : helper_functions) (relocatable : AST.ident → Bool) (dst : Option AST.ident)
    (ef : AST.external_function)
    (args : List Cminor.expr) : Statement :=
  .Sbuiltin (sel_builtin_res dst) ef
    (sel_builtin_args hf relocatable args (Machregs.builtin_constraints ef))


def sel_builtin (hf : helper_functions) (relocatable : AST.ident → Bool) (dst : Option AST.ident) (ef : AST.external_function)
    (args : List Cminor.expr) : Statement :=
  match ef with
  | .EF_builtin name sig =>
      match Builtins.lookup_builtin_function name sig with
      | some builtin =>
          match dst with
          | some id =>
              match sel_known_builtin builtin (sel_exprlist hf relocatable args) with
              | some expr => .Sassign id expr
              | none => sel_builtin_default hf relocatable dst ef args
          | none => Sno_op   -- builtins with semantics are pure
      | none => sel_builtin_default hf relocatable dst ef args
  | _ => sel_builtin_default hf relocatable dst ef args


/-! Conversion of Cminor `switch` statements to decision trees. -/

-- Lean: Rocq's extraction `Parameter compile_switch` is implemented in OCaml
-- (`backend/Switchaux.ml`); the Lean definition is that algorithm, `Switch.compileSwitch`
-- (lean/exec/SwitchCompile). The parameter itself is an explicit argument of `sel_stmt`,
-- `sel_function`, `sel_fundef` and `sel_program` (the section variable of section
-- `EXTRACTION_PARAMETERS` below, which shadows this definition there).
def compile_switch : Int → Nat → Switch.table → Switch.comptree := Switch.compileSwitch

-- Rocq: `Section SEL_SWITCH` with the variables `make_cmp_eq`, `make_cmp_ltu`, `make_sub`,
-- `make_to_int`.

def sel_switch
    (makeCmpEq makeCmpLtu makeSub : Expr → Int → Expr)
    (makeToInt : Expr → Expr) (arg : Nat) : Switch.comptree → ExitExpr
  | .CTaction action => .XEexit action
  | .CTifeq key action ifNe =>
      .XEcondition (condexpr_of_expr (makeCmpEq (.Eletvar arg) key))
        (.XEexit action) (sel_switch makeCmpEq makeCmpLtu makeSub makeToInt arg ifNe)
  | .CTiflt key ifLt ifGe =>
      .XEcondition (condexpr_of_expr (makeCmpLtu (.Eletvar arg) key))
        (sel_switch makeCmpEq makeCmpLtu makeSub makeToInt arg ifLt)
        (sel_switch makeCmpEq makeCmpLtu makeSub makeToInt arg ifGe)
  | .CTjumptable offset size actions otherwise =>
      .XElet (makeSub (.Eletvar arg) offset)
        (.XEcondition (condexpr_of_expr (makeCmpLtu (.Eletvar 0) size))
          (.XEjumptable (makeToInt (.Eletvar 0)) actions)
          (sel_switch makeCmpEq makeCmpLtu makeSub makeToInt (arg + 1) otherwise))

def sel_switch_int : Nat → Switch.comptree → ExitExpr :=
  sel_switch
    (fun arg n => SelectOp.comp .Ceq arg (.Eop (.Ointconst (Wrd.repr 32 n)) .Enil))
    (fun arg n => SelectOp.compu .Clt arg (.Eop (.Ointconst (Wrd.repr 32 n)) .Enil))
    (fun arg n => SelectOp.sub arg (.Eop (.Ointconst (Wrd.repr 32 n)) .Enil))
    id

def sel_switch_long : Nat → Switch.comptree → ExitExpr :=
  sel_switch
    (fun arg n => SelectLong.cmpl .Ceq arg (SelectLong.longconst (Wrd.repr 64 n)))
    (fun arg n => SelectLong.cmplu .Clt arg (SelectLong.longconst (Wrd.repr 64 n)))
    (fun arg n => SelectLong.subl arg (SelectLong.longconst (Wrd.repr 64 n)))
    SplitLong.lowlong

/-! "If conversion": conversion of certain if-then-else statements
  into branchless conditional move instructions. -/

/-! Recognition of "then" and "else" statements that support if-conversion.
  Basically we are interested in assignments to local variables `id = e`.
  However the front-end may have put `skip` statements and debug annotations
  around these assignments. -/

inductive stmt_class where
  | SCskip
  | SCassign (id : AST.ident) (expr : Cminor.expr)
  | SCother

def classify_stmt : Cminor.stmt → stmt_class
  | .Sskip => .SCskip
  | .Sassign id expr =>
      match expr with
      | .Evar id' => if id = id' then .SCskip else .SCassign id expr
      | _ => .SCassign id expr
  | .Sbuiltin none (.EF_debug _ _ _) _ => .SCskip
  | .Sseq first second =>
      match classify_stmt first, classify_stmt second with
      | .SCskip, secondClass => secondClass
      | firstClass, .SCskip => firstClass
      | _, _ => .SCother
  | _ => .SCother

private def costUnop : Cminor.unary_operation → Nat
  | .Ocast8unsigned | .Ocast8signed | .Ocast16unsigned | .Ocast16signed
  | .Onegint | .Onotint | .Onegf | .Oabsf | .Onegfs | .Oabsfs => 1
  | .Osingleoffloat | .Ofloatofsingle => 2
  | .Onegl | .Onotl => if Archi.splitlong then 2 else 1
  | .Ointoflong | .Olongofint | .Olongofintu => 1
  | _ => panic! "Selection.costUnop: unsafe operator"

private def costBinop : Cminor.binary_operation → Nat
  | .Oadd | .Osub => 1
  | .Omul => 2
  | .Oand | .Oor | .Oxor | .Oshl | .Oshr | .Oshru => 1
  | .Oaddf | .Osubf | .Omulf | .Oaddfs | .Osubfs | .Omulfs => 2
  | .Odivf | .Odivfs => 10
  | .Oaddl | .Osubl => if Archi.splitlong then 3 else 1
  | .Omull => if Archi.splitlong then 6 else 2
  | .Oandl | .Oorl | .Oxorl => if Archi.splitlong then 2 else 1
  | .Oshll | .Oshrl | .Oshrlu => if Archi.splitlong then 4 else 1
  | .Ocmp _ | .Ocmpu _ | .Ocmpf _ | .Ocmpfs _ => 2
  | _ => panic! "Selection.costBinop: unsafe operator"

private def costExpr : Cminor.expr → Nat
  | .Evar _ => 0
  | .Econst _ => 1
  | .Eunop op arg => costUnop op + costExpr arg
  | .Ebinop op arg₁ arg₂ => costBinop op + costExpr arg₁ + costExpr arg₂
  | .Eload _ _ => panic! "Selection.costExpr: unsafe load"

private def fastCmove : AST.typ → Bool
  | .Tint | .Tlong | .Tfloat | .Tsingle => true
  | _ => false

private def costCriterion (ifso ifnot : Cminor.expr) : Bool :=
  let thenCost := costExpr ifso
  let elseCost := costExpr ifnot
  let difference := if thenCost ≤ elseCost then elseCost - thenCost else thenCost - elseCost
  decide (thenCost + elseCost ≤ 24) && decide (difference ≤ 8)

private def isConst : Cminor.expr → Bool
  | .Econst (.Ointconst _) => true
  | _ => false

private def isIf : Statement → Option AST.ident
  | .Sifthenelse (.CEcond (.Ccompuimm _ _) (.Econs (.Evar id) .Enil)) _ _ => some id
  | .Sseq .Sskip second => isIf second
  | .Sseq (.Sbuiltin _ (.EF_debug _ _ _) _) second => isIf second
  | .Sseq first _ => isIf first
  | _ => none

private def optimizationCriterion (id : AST.ident) (ifso ifnot : Cminor.expr)
    (kont : Statement) : Bool :=
  match isIf kont with
  | some id' => !(id' == id && (isConst ifso || isConst ifnot))
  | none => true

/-- External heuristic to limit the amount of if-conversion performed.
    Arguments are: the condition, the "then" and the "else" expressions,
    and the type at which selection is done. -/
-- Lean: Rocq's extraction `Parameter` is implemented in OCaml (`backend/Selectionaux.ml`); the
-- Lean definition is its default x86 policy (the private helpers above). The parameter itself is an
-- explicit argument of `if_conversion_base`, `if_conversion`, `sel_stmt`, `sel_function`,
-- `sel_fundef` and `sel_program` (the section variable below, which shadows this definition there).
def if_conversion_heuristic (id : AST.ident) (_cond ifso ifnot : Cminor.expr)
    (ty : AST.typ) (kont : Statement) : Bool :=
  if !Compopts.optimIfConversion () then false
  else if Compopts.optimBranchless () then true
  else if !fastCmove ty then false
  else costCriterion ifso ifnot && optimizationCriterion id ifso ifnot kont

-- Lean: Rocq's extraction `Parameter`s `compile_switch` and `if_conversion_heuristic` are explicit
-- arguments of the functions below that read them (CONVENTIONS §4, as RTLgen's `more_likely`):
-- the section variables, which shadow the two definitions above inside the section. The compiler
-- driver receives them as the fields `compile_switch` and `if_conversion_heuristic` of its oracles
-- (driver/Compiler.lean), set to the two definitions by `lean/exec/X86Certificate.oracles`.
section EXTRACTION_PARAMETERS

variable (compile_switch : Int → Nat → Switch.table → Switch.comptree)
variable (if_conversion_heuristic :
  AST.ident → Cminor.expr → Cminor.expr → Cminor.expr → AST.typ → Statement → Bool)

def if_conversion_base (hf : helper_functions) (relocatable : AST.ident → Bool)
    (known : Cminortyping.known_idents) (env : Cminortyping.typenv)
    (cond : Cminor.expr) (id : AST.ident) (ifso ifnot : Cminor.expr)
    (kont : Statement) : Option Statement :=
  let ty := env id
  if SelectOp.select_supported ty && Cminortyping.is_known known id &&
      Cminortyping.safe_expr known ifso && Cminortyping.safe_expr known ifnot &&
      if_conversion_heuristic id cond ifso ifnot ty kont then
    some (.Sassign id (sel_select_expr hf relocatable ty cond ifso ifnot))
  else none


def if_conversion (hf : helper_functions) (relocatable : AST.ident → Bool)
    (known : Cminortyping.known_idents) (env : Cminortyping.typenv)
    (cond : Cminor.expr) (ifso ifnot : Cminor.stmt)
    (kont : Statement) : Option Statement :=
  match classify_stmt ifso, classify_stmt ifnot with
  | .SCskip, .SCassign id expr =>
      if_conversion_base if_conversion_heuristic hf relocatable known env
        cond id (.Evar id) expr kont
  | .SCassign id expr, .SCskip =>
      if_conversion_base if_conversion_heuristic hf relocatable known env
        cond id expr (.Evar id) kont
  | .SCassign id₁ expr₁, .SCassign id₂ expr₂ =>
      if id₁ = id₂ then
        if_conversion_base if_conversion_heuristic hf relocatable known env
          cond id₁ expr₁ expr₂ kont
      else none
  | _, _ => none


/-! Conversion from Cminor statements to Cminorsel statements. -/

/-! `sel_stmt ki env s k` returns the Cminorsel statement corresponding
    to the Cminor statement `s`.
    `ki` and `env` are typing information used for if-conversion.
    `k` is the "continuation" of `s`: a Cminorsel statement that comes
    next after executing the translation of `s`.  It's only approximate,
    and used only by the if-conversion heuristics. `Sskip` is used as
    the "don't know" value for `k`. -/

def sel_stmt (hf : helper_functions) (relocatable : AST.ident → Bool) (defmap : Maps.PTree globdef)
    (known : Cminortyping.known_idents)
    (env : Cminortyping.typenv) : Cminor.stmt → Statement → Errors.res Statement
  | .Sskip, _ => .OK .Sskip
  | .Sassign id expr, _ => .OK (.Sassign id (sel_expr hf relocatable expr))
  | .Sstore chunk address value, _ =>
      .OK (storeWith relocatable chunk (sel_expr hf relocatable address)
        (sel_expr hf relocatable value))
  | .Scall dst sig fn args, _ =>
      .OK <| match classify_call defmap fn with
        | .Call_default => .Scall dst sig (.inl (sel_expr hf relocatable fn))
            (sel_exprlist hf relocatable args)
        | .Call_imm id => .Scall dst sig (.inr id) (sel_exprlist hf relocatable args)
        | .Call_builtin ef => sel_builtin hf relocatable dst ef args
  | .Sbuiltin dst ef args, _ => .OK (sel_builtin hf relocatable dst ef args)
  | .Stailcall sig fn args, _ =>
      .OK <| match classify_call defmap fn with
        | .Call_imm id => .Stailcall sig (.inr id) (sel_exprlist hf relocatable args)
        | _ => .Stailcall sig (.inl (sel_expr hf relocatable fn))
            (sel_exprlist hf relocatable args)
  | .Sseq first second, kont => do
      let second' ← sel_stmt hf relocatable defmap known env second kont
      let first' ← sel_stmt hf relocatable defmap known env first second'
      pure (.Sseq first' second')
  | .Sifthenelse cond ifso ifnot, kont =>
      match if_conversion if_conversion_heuristic hf relocatable known env cond ifso ifnot kont with
      | some converted => .OK converted
      | none => do
          let ifso' ← sel_stmt hf relocatable defmap known env ifso kont
          let ifnot' ← sel_stmt hf relocatable defmap known env ifnot kont
          pure (.Sifthenelse (condexpr_of_expr (sel_expr hf relocatable cond)) ifso' ifnot')
  | .Sloop body, _ => do
      pure (.Sloop (← sel_stmt hf relocatable defmap known env body .Sskip))
  | .Sblock body, kont => do
      pure (.Sblock (← sel_stmt hf relocatable defmap known env body kont))
  | .Sexit n, _ => .OK (.Sexit n)
  | .Sswitch false expr cases default, _ =>
      let tree := compile_switch (Wrd.modulus 32) default cases
      if Switch.validate_switch (Wrd.modulus 32) default cases tree then
        .OK (.Sswitch (.XElet (sel_expr hf relocatable expr) (sel_switch_int 0 tree)))
      else .Error [.MSG "Selection: bad switch (int)"]
  | .Sswitch true expr cases default, _ =>
      let tree := compile_switch (Wrd.modulus 64) default cases
      if Switch.validate_switch (Wrd.modulus 64) default cases tree then
        .OK (.Sswitch (.XElet (sel_expr hf relocatable expr) (sel_switch_long 0 tree)))
      else .Error [.MSG "Selection: bad switch (long)"]
  | .Sreturn none, _ => .OK (.Sreturn none)
  | .Sreturn (some expr), _ => .OK (.Sreturn (some (sel_expr hf relocatable expr)))
  | .Slabel label body, kont => do
      pure (.Slabel label (← sel_stmt hf relocatable defmap known env body kont))
  | .Sgoto label, _ => .OK (.Sgoto label)


-- Rocq: `End SELECTION`.

/-! Conversion of functions. -/

def known_id (f : Cminor.function) : Cminortyping.known_idents :=
  let add (ki : Cminortyping.known_idents) (id : AST.ident) := Maps.PTree.set id () ki
  List.foldl add (List.foldl add Maps.PTree.empty f.fn_params) f.fn_vars

def sel_function (relocatable : AST.ident → Bool) (defmap : Maps.PTree globdef)
    (helpers : helper_functions)
    (f : Cminor.function) : Errors.res CminorSel.function := do
  let env ← Cminortyping.type_function f
  let body ← sel_stmt compile_switch if_conversion_heuristic helpers relocatable defmap
    (known_id f) env f.fn_body .Sskip
  pure
    { fn_sig := f.fn_sig
      fn_params := f.fn_params
      fn_vars := f.fn_vars
      fn_stackspace := f.fn_stackspace
      fn_body := body }


def sel_fundef (relocatable : AST.ident → Bool) (defmap : Maps.PTree globdef)
    (helpers : helper_functions)
    (f : Cminor.fundef) : Errors.res CminorSel.fundef :=
  AST.transf_partial_fundef
    (sel_function compile_switch if_conversion_heuristic relocatable defmap helpers) f


/-! Setting up the helper functions. -/

/-! We build a partial mapping from global identifiers to their definitions,
  restricting ourselves to the globals we are interested in, namely
  the external function declarations that are marked as runtime library
  helpers.
  This ensures that the mapping remains small and that `lookup_helper`
  below is efficient. -/

def globdef_of_interest : globdef → Bool
  | .Gfun (.External (.EF_runtime _ _)) => true
  | _ => false

def record_globdefs (defmap : Maps.PTree globdef) : Maps.PTree globdef :=
  defmap.fold (fun result id definition =>
    if globdef_of_interest definition then result.set id definition else result) Maps.PTree.empty

def lookup_helper_aux (name : String) (sig : AST.signature) (result : Option AST.ident)
    (id : AST.ident) : globdef → Option AST.ident
  | .Gfun (.External (.EF_runtime name' sig')) =>
      if name = name' && sig = sig' then some id else result
  | _ => result

def lookup_helper (globals : Maps.PTree globdef) (name : String) (sig : AST.signature) : Errors.res AST.ident :=
  match globals.fold (lookup_helper_aux name sig) none with
  | some id => .OK id
  | none => .Error [.MSG name, .MSG ": missing or incorrect declaration"]

-- Rocq: Local Open Scope string_scope.

def get_helpers (defmap : Maps.PTree globdef) : Errors.res helper_functions := do
  let globs := record_globdefs defmap
  let i64_dtos ← lookup_helper globs "__compcert_i64_dtos" sig_f_l
  let i64_dtou ← lookup_helper globs "__compcert_i64_dtou" sig_f_l
  let i64_stod ← lookup_helper globs "__compcert_i64_stod" sig_l_f
  let i64_utod ← lookup_helper globs "__compcert_i64_utod" sig_l_f
  let i64_stof ← lookup_helper globs "__compcert_i64_stof" sig_l_s
  let i64_utof ← lookup_helper globs "__compcert_i64_utof" sig_l_s
  let i64_sdiv ← lookup_helper globs "__compcert_i64_sdiv" sig_ll_l
  let i64_udiv ← lookup_helper globs "__compcert_i64_udiv" sig_ll_l
  let i64_smod ← lookup_helper globs "__compcert_i64_smod" sig_ll_l
  let i64_umod ← lookup_helper globs "__compcert_i64_umod" sig_ll_l
  let i64_shl ← lookup_helper globs "__compcert_i64_shl" sig_li_l
  let i64_shr ← lookup_helper globs "__compcert_i64_shr" sig_li_l
  let i64_sar ← lookup_helper globs "__compcert_i64_sar" sig_li_l
  let i64_umulh ← lookup_helper globs "__compcert_i64_umulh" sig_ll_l
  let i64_smulh ← lookup_helper globs "__compcert_i64_smulh" sig_ll_l
  pure (helper_functions.mk_helper_functions
     i64_dtos i64_dtou i64_stod i64_utod i64_stof i64_utof
     i64_sdiv i64_udiv i64_smod i64_umod
     i64_shl i64_shr i64_sar
     i64_umulh i64_smulh)

/-!
`SelectOp.addrsymbol` receives `C2C.atom_is_external` (macOS) or
`C2C.atom_needs_GOT_access` (Linux) as the extraction parameter `symbol_is_relocatable` in
CompCert. The compiler uses the Linux/PIE policy (ADAPTATIONS X9); for it, the latter is exactly
the former.
The information is recoverable from the Cminor program: undefined and
external-function symbols are external; a public variable with no initializer
other than its zero-filled common block is a tentative common definition.
-/
private def isTentativeInit : List AST.init_data → Bool
  | [] => true
  | [.Init_space _] => true
  | _ => false

-- Lean: the predicate that `sel_program` passes as `symbol_is_relocatable` (used by Selectionproof).
def programSymbolIsRelocatable (p : Cminor.program) (id : AST.ident) : Bool :=
  match (AST.prog_defmap p).get id with
  | none => true
  | some (.Gfun (.External _)) => true
  | some (.Gfun (.Internal _)) => false
  | some (.Gvar gv) => p.prog_public.contains id && isTentativeInit gv.gvar_init

/-! Conversion of programs. -/

def sel_program (p : Cminor.program) : Errors.res CminorSel.program := do
  let defmap := (AST.prog_defmap p)
  let helpers ← get_helpers defmap
  AST.transform_partial_program
    (sel_fundef compile_switch if_conversion_heuristic (programSymbolIsRelocatable p) defmap helpers)
    p

end EXTRACTION_PARAMETERS





end CompCert.Selection

/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-                 Xavier Leroy, INRIA Paris                           -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.
import CompCert.lib.Coqlib
import CompCert.backend.CminorSel
import CompCert.x86.Op
import CompCert.driver.Compopts
import CompCert.x86.Builtins1

-- Lean port of CompCert 3.17 x86/SelectOp.vp; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.SelectOp

/-! Instruction selection for operators -/

/-! The instruction selection pass recognizes opportunities for using
  combined arithmetic and logical operations and addressing modes
  offered by the target processor.  For instance, the expression `x + 1`
  can take advantage of the "immediate add" instruction of the processor,
  and on the PowerPC, the expression `(x >> 6) & 0xFF` can be turned
  into a "rotate and mask" instruction.

  This file defines functions for building CminorSel expressions and
  statements, especially expressions consisting of operator
  applications.  These functions examine their arguments to choose
  cheaper forms of operators whenever possible.

  For instance, `add e1 e2` will return a CminorSel expression semantically
  equivalent to `Eop Oadd (e1 ::: e2 ::: Enil)`, but will use a
  `Oaddimm` operator if one of the arguments is an integer constant,
  or suppress the addition altogether if one of the arguments is the
  null integer.  In passing, we perform operator reassociation
  (`(e + c1) * c2` becomes `(e * c2) + (c1 * c2)`) and a small amount
  of constant propagation.

  On top of the "smart constructor" functions defined below,
  module `Selection` implements the actual instruction selection pass. -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import Compopts.
-- Rocq: Require Import AST Integers Floats Builtins.
-- Rocq: Require Import Op CminorSel.
-- Rocq: Require Archi.
open CompCert.Coqlib CompCert.Compopts CompCert.AST CompCert.Integers CompCert.Floats
  CompCert.Builtins CompCert.Op CompCert.CminorSel

-- Rocq: Local Open Scope cminorsel_scope.

/-! ## Constants * -/

-- Lean: `Enil`, `e ::: Enil`, `e1 ::: e2 ::: Enil` (Rocq notations of CminorSel).
def nil : exprlist := .Enil

def one (e : expr) : exprlist := .Econs e .Enil

def two (e1 e2 : expr) : exprlist := .Econs e1 (.Econs e2 .Enil)

/-- External oracle to determine whether a symbol should be addressed
  through `Oindirectsymbol` or can be addressed via `Oleal Aglobal`.
  Indirect access is needed for data symbols imported from shared libraries
  in macOS and Cygwin, and for PIC code in ELF. -/

-- Lean: the default Linux/ELF relocation policy (no symbol needs a GOT access), used where the
-- predicate is not an argument (Constprop); Selection receives the program's policy (`addrsymbol`).
def symbol_is_relocatable (_ : AST.ident) : Bool := false

def Olea_ptr (a : addressing) : operation := if Archi.ptr64 then .Oleal a else .Olea a

-- Lean: Rocq's extraction `Parameter symbol_is_relocatable` is an explicit argument (CONVENTIONS §4):
-- Selection passes the driver's policy (`Selection.programSymbolIsRelocatable`).
def addrsymbol (symbol_is_relocatable : AST.ident → Bool) (id : AST.ident) (ofs : Ptrofs) : expr :=
  if symbol_is_relocatable id then
    if ofs == Ptrofs.zero then .Eop (.Oindirectsymbol id) nil
    else .Eop (Olea_ptr (.Aindexed (Ptrofs.unsigned ofs)))
      (one (.Eop (.Oindirectsymbol id) nil))
  else .Eop (Olea_ptr (.Aglobal id ofs)) nil

def addrstack (ofs : Ptrofs) : expr := .Eop (Olea_ptr (.Ainstack ofs)) nil

/-! ## Integer logical negation -/

def notint (e : expr) : expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (Wrd.not n)) nil
  | .Eop (.Oxorimm n) (.Econs e1 .Enil) => .Eop (.Oxorimm (Wrd.not n)) (one e1)
  | _ => .Eop .Onot (one e)

/-! ## Integer addition and pointer addition -/

def addimm (n : I32) (e : expr) : expr :=
  if n == 0 then e else
  match e with
  | .Eop (.Ointconst m) .Enil => .Eop (.Ointconst (n + m)) nil
  | .Eop (.Olea addr) args =>
      .Eop (.Olea (offset_addressing_total addr (Wrd.signed n))) args
  | _ => .Eop (.Olea (.Aindexed (Wrd.signed n))) (one e)

def add (e1 e2 : expr) : expr :=
  match e1, e2 with
  | .Eop (.Ointconst n1) .Enil, t2 => addimm n1 t2
  | t1, .Eop (.Ointconst n2) .Enil => addimm n2 t1
  | .Eop (.Olea (.Aindexed n1)) (.Econs t1 .Enil),
      .Eop (.Olea (.Aindexed n2)) (.Econs t2 .Enil) =>
      .Eop (.Olea (.Aindexed2 (n1 + n2))) (two t1 t2)
  | .Eop (.Olea (.Aindexed n1)) (.Econs t1 .Enil),
      .Eop (.Olea (.Ascaled scale n2)) (.Econs t2 .Enil) =>
      .Eop (.Olea (.Aindexed2scaled scale (n1 + n2))) (two t1 t2)
  | .Eop (.Olea (.Ascaled scale n1)) (.Econs t1 .Enil),
      .Eop (.Olea (.Aindexed n2)) (.Econs t2 .Enil) =>
      .Eop (.Olea (.Aindexed2scaled scale (n1 + n2))) (two t2 t1)
  | .Eop (.Olea (.Aindexed n1)) (.Econs t1 .Enil),
      .Eop (.Olea (.Aglobal id ofs)) .Enil =>
      .Eop (.Olea (.Abased id (Ptrofs.add ofs (Ptrofs.repr n1)))) (one t1)
  | .Eop (.Olea (.Aglobal id ofs)) .Enil,
      .Eop (.Olea (.Aindexed n2)) (.Econs t2 .Enil) =>
      .Eop (.Olea (.Abased id (Ptrofs.add ofs (Ptrofs.repr n2)))) (one t2)
  | .Eop (.Olea (.Ascaled scale n1)) (.Econs t1 .Enil),
      .Eop (.Olea (.Aglobal id ofs)) .Enil =>
      .Eop (.Olea (.Abasedscaled scale id (Ptrofs.add ofs (Ptrofs.repr n1)))) (one t1)
  | .Eop (.Olea (.Aglobal id ofs)) .Enil,
      .Eop (.Olea (.Ascaled scale n2)) (.Econs t2 .Enil) =>
      .Eop (.Olea (.Abasedscaled scale id (Ptrofs.add ofs (Ptrofs.repr n2)))) (one t2)
  | .Eop (.Olea (.Ascaled scale n)) (.Econs t1 .Enil), t2 =>
      .Eop (.Olea (.Aindexed2scaled scale n)) (two t2 t1)
  | t1, .Eop (.Olea (.Ascaled scale n)) (.Econs t2 .Enil) =>
      .Eop (.Olea (.Aindexed2scaled scale n)) (two t1 t2)
  | .Eop (.Olea (.Aindexed n)) (.Econs t1 .Enil), t2 =>
      .Eop (.Olea (.Aindexed2 n)) (two t1 t2)
  | t1, .Eop (.Olea (.Aindexed n)) (.Econs t2 .Enil) =>
      .Eop (.Olea (.Aindexed2 n)) (two t1 t2)
  | _, _ => .Eop (.Olea (.Aindexed2 0)) (two e1 e2)

/-! ## Opposite -/

def negint (e : expr) : expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (Wrd.neg n)) nil
  | _ => .Eop .Oneg (one e)

/-! ## Integer and pointer subtraction -/

def sub (e1 e2 : expr) : expr :=
  match e1, e2 with
  | t1, .Eop (.Ointconst n2) .Enil => addimm (Wrd.neg n2) t1
  | .Eop (.Olea (.Aindexed n1)) (.Econs t1 .Enil),
      .Eop (.Olea (.Aindexed n2)) (.Econs t2 .Enil) =>
      addimm (Wrd.repr 32 (n1 - n2)) (.Eop .Osub (two t1 t2))
  | .Eop (.Olea (.Aindexed n1)) (.Econs t1 .Enil), t2 =>
      addimm (Wrd.repr 32 n1) (.Eop .Osub (two t1 t2))
  | t1, .Eop (.Olea (.Aindexed n2)) (.Econs t2 .Enil) =>
      addimm (Wrd.repr 32 (-n2)) (.Eop .Osub (two t1 t2))
  | _, _ => .Eop .Osub (two e1 e2)

/-! ## Immediate shifts -/

def shift_is_scale (n : I32) : Bool := n == Wrd.repr 32 1 ||
  n == Wrd.repr 32 2 || n == Wrd.repr 32 3

def shlimm (e : expr) (n : I32) : expr :=
  if n == 0 then e
  else if !Wrd.ltu n (Wrd.iwordsize 32) then .Eop .Oshl (two e (.Eop (.Ointconst n) nil))
  else match e with
  | .Eop (.Ointconst n1) .Enil => .Eop (.Ointconst (Wrd.shl n1 n)) nil
  | .Eop (.Oshlimm n1) (.Econs t1 .Enil) =>
      if Wrd.ltu (n + n1) (Wrd.iwordsize 32)
      then .Eop (.Oshlimm (n + n1)) (one t1) else .Eop (.Oshlimm n) (one e)
  | .Eop (.Olea (.Aindexed n1)) (.Econs t1 .Enil) =>
      if shift_is_scale n then
        .Eop (.Olea (.Ascaled (Wrd.unsigned (Wrd.shl 1 n))
          (Wrd.unsigned (Wrd.shl (Wrd.repr 32 n1) n)))) (one t1)
      else .Eop (.Oshlimm n) (one e)
  | _ =>
      if shift_is_scale n then
        .Eop (.Olea (.Ascaled (Wrd.unsigned (Wrd.shl 1 n)) 0)) (one e)
      else .Eop (.Oshlimm n) (one e)

def shruimm (e : expr) (n : I32) : expr :=
  if n == 0 then e
  else if !Wrd.ltu n (Wrd.iwordsize 32) then .Eop .Oshru (two e (.Eop (.Ointconst n) nil))
  else match e with
  | .Eop (.Ointconst n1) .Enil => .Eop (.Ointconst (Wrd.shru n1 n)) nil
  | .Eop (.Oshruimm n1) (.Econs t1 .Enil) =>
      if Wrd.ltu (n + n1) (Wrd.iwordsize 32)
      then .Eop (.Oshruimm (n + n1)) (one t1) else .Eop (.Oshruimm n) (one e)
  | _ => .Eop (.Oshruimm n) (one e)

def shrimm (e : expr) (n : I32) : expr :=
  if n == 0 then e
  else if !Wrd.ltu n (Wrd.iwordsize 32) then .Eop .Oshr (two e (.Eop (.Ointconst n) nil))
  else match e with
  | .Eop (.Ointconst n1) .Enil => .Eop (.Ointconst (Wrd.shr n1 n)) nil
  | .Eop (.Oshrimm n1) (.Econs t1 .Enil) =>
      if Wrd.ltu (n + n1) (Wrd.iwordsize 32)
      then .Eop (.Oshrimm (n + n1)) (one t1) else .Eop (.Oshrimm n) (one e)
  | _ => .Eop (.Oshrimm n) (one e)

/-! ## Integer multiply -/

def mulimm_base (n : I32) (e : expr) : expr :=
  match Int.one_bits n with
  | [i] => shlimm e i
  | [i, j] => .Elet e (add (shlimm (.Eletvar 0) i) (shlimm (.Eletvar 0) j))
  | _ => .Eop (.Omulimm n) (one e)

def mulimm (n : I32) (e : expr) : expr :=
  if n == 0 then .Eop (.Ointconst 0) nil
  else if n == 1 then e
  else match e with
  | .Eop (.Ointconst n2) .Enil => .Eop (.Ointconst (n * n2)) nil
  | .Eop (.Olea (.Aindexed n2)) (.Econs t2 .Enil) =>
      addimm (n * Wrd.repr 32 n2) (mulimm_base n t2)
  | _ => mulimm_base n e

def mul (e1 e2 : expr) : expr :=
  match e1, e2 with
  | .Eop (.Ointconst n) .Enil, e => mulimm n e
  | e, .Eop (.Ointconst n) .Enil => mulimm n e
  | _, _ => .Eop .Omul (two e1 e2)

def mulhs (e1 e2 : expr) : expr := .Eop .Omulhs (two e1 e2)

def mulhu (e1 e2 : expr) : expr := .Eop .Omulhu (two e1 e2)

/-! ## Bitwise and, or, xor -/

def andimm (n : I32) (e : expr) : expr :=
  if n == 0 then .Eop (.Ointconst 0) nil
  else if n == Wrd.mone then e
  else match e with
  | .Eop (.Ointconst m) .Enil => .Eop (.Ointconst (n &&& m)) nil
  | .Eop (.Oandimm m) (.Econs t .Enil) => .Eop (.Oandimm (n &&& m)) (one t)
  | .Eop .Ocast8unsigned (.Econs t .Enil) =>
      .Eop (.Oandimm (n &&& Wrd.repr 32 255)) (one t)
  | .Eop .Ocast16unsigned (.Econs t .Enil) =>
      .Eop (.Oandimm (n &&& Wrd.repr 32 65535)) (one t)
  | _ => .Eop (.Oandimm n) (one e)

def and (e1 e2 : expr) : expr :=
  match e1, e2 with
  | .Eop (.Ointconst n) .Enil, e => andimm n e
  | e, .Eop (.Ointconst n) .Enil => andimm n e
  | _, _ => .Eop .Oand (two e1 e2)

def orimm (n : I32) (e : expr) : expr :=
  if n == 0 then e
  else if n == Wrd.mone then .Eop (.Ointconst Wrd.mone) nil
  else match e with
  | .Eop (.Ointconst m) .Enil => .Eop (.Ointconst (n ||| m)) nil
  | .Eop (.Oorimm m) (.Econs t .Enil) => .Eop (.Oorimm (n ||| m)) (one t)
  | _ => .Eop (.Oorimm n) (one e)

/-- Syntactic equality test used only where duplicating evaluation is safe. -/
def same_expr_pure : expr → expr → Bool
  | .Evar x, .Evar y => x == y
  | _, _ => false

def or (e1 e2 : expr) : expr :=
  match e1, e2 with
  | .Eop (.Ointconst n) .Enil, e => orimm n e
  | e, .Eop (.Ointconst n) .Enil => orimm n e
  | .Eop (.Oshlimm n1) (.Econs t1 .Enil),
      .Eop (.Oshruimm n2) (.Econs t2 .Enil) =>
      if n1 + n2 == Wrd.iwordsize 32 then
        if same_expr_pure t1 t2 then .Eop (.Ororimm n2) (one t1)
        else .Eop (.Oshldimm n1) (two t1 t2)
      else .Eop .Oor (two e1 e2)
  | .Eop (.Oshruimm n2) (.Econs t2 .Enil),
      .Eop (.Oshlimm n1) (.Econs t1 .Enil) =>
      if n1 + n2 == Wrd.iwordsize 32 then
        if same_expr_pure t1 t2 then .Eop (.Ororimm n2) (one t1)
        else .Eop (.Oshldimm n1) (two t1 t2)
      else .Eop .Oor (two e1 e2)
  | _, _ => .Eop .Oor (two e1 e2)

def xorimm (n : I32) (e : expr) : expr :=
  if n == 0 then e else
  match e with
  | .Eop (.Ointconst m) .Enil => .Eop (.Ointconst (n ^^^ m)) nil
  | .Eop (.Oxorimm m) (.Econs t .Enil) => .Eop (.Oxorimm (n ^^^ m)) (one t)
  | .Eop .Onot (.Econs t .Enil) => .Eop (.Oxorimm (Wrd.not n)) (one t)
  | _ => .Eop (.Oxorimm n) (one e)

def xor (e1 e2 : expr) : expr :=
  match e1, e2 with
  | .Eop (.Ointconst n) .Enil, e => xorimm n e
  | e, .Eop (.Ointconst n) .Enil => xorimm n e
  | _, _ => .Eop .Oxor (two e1 e2)

/-! ## Integer division and modulus -/

def divu_base (e1 e2 : expr) : expr := .Eop .Odivu (two e1 e2)

def modu_base (e1 e2 : expr) : expr := .Eop .Omodu (two e1 e2)

def divs_base (e1 e2 : expr) : expr := .Eop .Odiv (two e1 e2)

def mods_base (e1 e2 : expr) : expr := .Eop .Omod (two e1 e2)

def shrximm (e : expr) (n : I32) : expr :=
  if n == 0 then e else .Eop (.Oshrximm n) (one e)

/-! ## General shifts -/

def shl (e1 e2 : expr) : expr :=
  match e2 with
  | .Eop (.Ointconst n) .Enil => shlimm e1 n
  | _ => .Eop .Oshl (two e1 e2)

def shr (e1 e2 : expr) : expr :=
  match e2 with
  | .Eop (.Ointconst n) .Enil => shrimm e1 n
  | _ => .Eop .Oshr (two e1 e2)

def shru (e1 e2 : expr) : expr :=
  match e2 with
  | .Eop (.Ointconst n) .Enil => shruimm e1 n
  | _ => .Eop .Oshru (two e1 e2)

/-! ## Floating-point arithmetic -/

def negf (e : expr) : expr := .Eop .Onegf (one e)

def absf (e : expr) : expr := .Eop .Oabsf (one e)

def addf (e1 e2 : expr) : expr := .Eop .Oaddf (two e1 e2)

def subf (e1 e2 : expr) : expr := .Eop .Osubf (two e1 e2)

def mulf (e1 e2 : expr) : expr := .Eop .Omulf (two e1 e2)

def negfs (e : expr) : expr := .Eop .Onegfs (one e)

def absfs (e : expr) : expr := .Eop .Oabsfs (one e)

def addfs (e1 e2 : expr) : expr := .Eop .Oaddfs (two e1 e2)

def subfs (e1 e2 : expr) : expr := .Eop .Osubfs (two e1 e2)

def mulfs (e1 e2 : expr) : expr := .Eop .Omulfs (two e1 e2)

/-! ## Comparisons -/

def compimm (default : Comparison → I32 → condition)
    (sem : Comparison → I32 → I32 → Bool) (c : Comparison) (e : expr) (n : I32) : expr :=
  match c, e with
  | c, .Eop (.Ointconst m) .Enil =>
      .Eop (.Ointconst (if sem c m n then 1 else 0)) nil
  | .Ceq, .Eop (.Ocmp cond) args =>
      if n == 0 then .Eop (.Ocmp (negate_condition cond)) args
      else if n == 1 then .Eop (.Ocmp cond) args
      else .Eop (.Ointconst 0) nil
  | .Cne, .Eop (.Ocmp cond) args =>
      if n == 0 then .Eop (.Ocmp cond) args
      else if n == 1 then .Eop (.Ocmp (negate_condition cond)) args
      else .Eop (.Ointconst 1) nil
  | .Ceq, .Eop (.Oandimm m) (.Econs t .Enil) =>
      if n == 0 then .Eop (.Ocmp (.Cmaskzero m)) (one t)
      else .Eop (.Ocmp (default .Ceq n)) (one e)
  | .Cne, .Eop (.Oandimm m) (.Econs t .Enil) =>
      if n == 0 then .Eop (.Ocmp (.Cmasknotzero m)) (one t)
      else .Eop (.Ocmp (default .Cne n)) (one e)
  | c, e => .Eop (.Ocmp (default c n)) (one e)

def comp (c : Comparison) (e1 e2 : expr) : expr :=
  match e1, e2 with
  | .Eop (.Ointconst n) .Enil, e => compimm condition.Ccompimm Wrd.cmp (Integers.swap_comparison c) e n
  | e, .Eop (.Ointconst n) .Enil => compimm condition.Ccompimm Wrd.cmp c e n
  | _, _ => .Eop (.Ocmp (.Ccomp c)) (two e1 e2)

def compu (c : Comparison) (e1 e2 : expr) : expr :=
  match e1, e2 with
  | .Eop (.Ointconst n) .Enil, e => compimm condition.Ccompuimm Wrd.cmpu (Integers.swap_comparison c) e n
  | e, .Eop (.Ointconst n) .Enil => compimm condition.Ccompuimm Wrd.cmpu c e n
  | _, _ => .Eop (.Ocmp (.Ccompu c)) (two e1 e2)

def compf (c : Comparison) (e1 e2 : expr) : expr := .Eop (.Ocmp (.Ccompf c)) (two e1 e2)

def compfs (c : Comparison) (e1 e2 : expr) : expr := .Eop (.Ocmp (.Ccompfs c)) (two e1 e2)

/-! ## Integer conversions -/

def cast8unsigned (e : expr) : expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (Wrd.zero_ext 8 n)) nil
  | .Eop (.Oandimm n) (.Econs t .Enil) => andimm (Wrd.repr 32 255 &&& n) t
  | _ => .Eop .Ocast8unsigned (one e)

def cast8signed (e : expr) : expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (Wrd.sign_ext 8 n)) nil
  | _ => .Eop .Ocast8signed (one e)

def cast16unsigned (e : expr) : expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (Wrd.zero_ext 16 n)) nil
  | .Eop (.Oandimm n) (.Econs t .Enil) => andimm (Wrd.repr 32 65535 &&& n) t
  | _ => .Eop .Ocast16unsigned (one e)

def cast16signed (e : expr) : expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ointconst (Wrd.sign_ext 16 n)) nil
  | _ => .Eop .Ocast16signed (one e)

/-! ## Selection -/

def select_supported : AST.typ → Bool
  | .Tint => true
  | .Tlong => Archi.ptr64
  | _ => false

/-- `Asmgen.mk_sel` cannot always handle the conditions that are
    implemented as a "and" of two processor flags.  However it can
    handle the negation of those conditions, which are implemented
    as an "or".  So, for the risky conditions we just take their
    negation and swap the two arguments of the `select`. -/

def select_swap : condition → Bool
  | .Ccompf .Cne | .Ccompfs .Cne | .Cnotcompf .Ceq | .Cnotcompfs .Ceq => true
  | _ => false

def select (ty : AST.typ) (cond : condition) (args : exprlist) (e1 e2 : expr) : expr :=
  if select_swap cond then .Eop (.Osel (negate_condition cond) ty) (.Econs e2 (.Econs e1 args))
  else .Eop (.Osel cond ty) (.Econs e1 (.Econs e2 args))

/-! ## Floating-point conversions -/

def singleoffloat (e : expr) : expr := .Eop .Osingleoffloat (one e)

def floatofsingle (e : expr) : expr := .Eop .Ofloatofsingle (one e)

def intoffloat (e : expr) : expr := .Eop .Ointoffloat (one e)

def floatofint (e : expr) : expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ofloatconst (Float.of_int n)) nil
  | _ => .Eop .Ofloatofint (one e)

def intuoffloat (e : expr) : expr :=
  if Archi.splitlong then
    .Elet e (.Elet (.Eop (.Ofloatconst (Float.of_intu Float.ox8000_0000)) nil)
      (.Econdition (.CEcond (.Ccompf .Clt) (two (.Eletvar 1) (.Eletvar 0)))
        (intoffloat (.Eletvar 1))
        (addimm Float.ox8000_0000 (intoffloat (subf (.Eletvar 1) (.Eletvar 0))))))
  else .Eop .Olowlong (one (.Eop .Olongoffloat (one e)))

def floatofintu (e : expr) : expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Ofloatconst (Float.of_intu n)) nil
  | _ =>
      if Archi.splitlong then
        let f := .Eop (.Ofloatconst (Float.of_intu Float.ox8000_0000)) nil
        .Elet e (.Econdition (.CEcond (.Ccompuimm .Clt Float.ox8000_0000) (one (.Eletvar 0)))
          (floatofint (.Eletvar 0))
          (addf (floatofint (addimm (Int.neg Float.ox8000_0000) (.Eletvar 0))) f))
      else .Eop .Ofloatoflong (one (.Eop .Ocast32unsigned (one e)))

def intofsingle (e : expr) : expr := .Eop .Ointofsingle (one e)

def singleofint (e : expr) : expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Osingleconst (Float32.of_int n)) nil
  | _ => .Eop .Osingleofint (one e)

def intuofsingle (e : expr) : expr := intuoffloat (floatofsingle e)

def singleofintu (e : expr) : expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .Eop (.Osingleconst (Float32.of_intu n)) nil
  | _ => singleoffloat (floatofintu e)

/-! ## addressing modes -/

def addressing (_chunk : AST.memory_chunk) (e : expr) : Op.addressing × exprlist :=
  match e with
  | .Eop (.Olea addr) args =>
      if !Archi.ptr64 && addressing_valid addr then (addr, args) else (.Aindexed 0, one e)
  | .Eop (.Oleal addr) args =>
      if Archi.ptr64 && addressing_valid addr then (addr, args) else (.Aindexed 0, one e)
  | _ => (.Aindexed 0, one e)

/-! ## Arguments of builtins -/

-- Lean: entry point of the port's Selection (relocation policy argument, ignored on x86).
/-- Compatibility entry point for the common selection pass.  Relocation is
already reflected by `addrsymbol`, not by x86 addressing recognition. -/
def addressingWith (_relocatable : AST.ident → Bool) (chunk : AST.memory_chunk) (e : expr) : Op.addressing × exprlist :=
  addressing chunk e

def builtin_arg_addr (addr : Op.addressing) (args : exprlist) : AST.builtin_arg expr :=
  match addr, args with
  | .Aindexed n, .Econs e .Enil =>
      .BA_addptr (.BA e) (if Archi.ptr64 then .BA_long (Wrd.repr 64 n) else .BA_int (Wrd.repr 32 n))
  | .Aglobal id ofs, .Enil => .BA_addrglobal id ofs
  | .Ainstack ofs, .Enil => .BA_addrstack ofs
  | _, _ => .BA (.Eop (Olea_ptr addr) args)

def builtin_arg (e : expr) : AST.builtin_arg expr :=
  match e with
  | .Eop (.Ointconst n) .Enil => .BA_int n
  | .Eop (.Olongconst n) .Enil => .BA_long n
  | .Eop (.Olea addr) args => if Archi.ptr64 then .BA e else builtin_arg_addr addr args
  | .Eop (.Oleal addr) args => if Archi.ptr64 then builtin_arg_addr addr args else .BA e
  | .Eop .Omakelong (.Econs (.Eop (.Ointconst hi) .Enil)
      (.Econs (.Eop (.Ointconst lo) .Enil) .Enil)) => .BA_long (Int64.ofwords hi lo)
  | .Eop .Omakelong (.Econs hi (.Econs lo .Enil)) => .BA_splitlong (.BA hi) (.BA lo)
  | .Eload chunk (.Aglobal id ofs) .Enil => .BA_loadglobal chunk id ofs
  | .Eload chunk (.Ainstack ofs) .Enil => .BA_loadstack chunk ofs
  | _ => .BA e

/-- Platform-specific known builtins -/

def platform_builtin (b : Builtins1.platform_builtin) (args : exprlist) : Option expr :=
  match b, args with
  | .BI_fmax, .Econs e1 (.Econs e2 .Enil) => some (.Eop .Omaxf (two e1 e2))
  | .BI_fmin, .Econs e1 (.Econs e2 .Enil) => some (.Eop .Ominf (two e1 e2))
  | _, _ => none

end CompCert.SelectOp

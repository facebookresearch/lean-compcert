-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.ClightLoad
import CompCert.lean.exec.Dump

/-! Lean-only, no Rocq counterpart: re-encoding of Clight programs as s-expressions, the
    inverse of `ClightLoad`. Untrusted, outside the theorem. -/

/-!
# Re-encoding a Clight program as an s-expression

The mirror of `tools/ExportSexpClight.ml`. It serves the round trip `encode (decode e) = e` and
the pass comparison, which runs `SimplExpr` then `SimplLocals` and requires the result to encode
to the same tree as the oracle's Clight. The latter compares `programCore` only: the header
(`source`, `first-unused-ident`, `names`) is not produced by the passes — in particular the
oracle's name table lists `SimplExpr`'s fresh temporaries, which print as `$N`.
-/

namespace CompCert
namespace ClightDump

open Dump

/-! ## Expressions -/

partial def expr : Clight.expr → Sexp
  | .Econst_int n t => node "const_int" [zi (Wrd.unsigned n), ctype t]
  | .Econst_float n t => node "const_float" [zi (Wrd.unsigned (Float.to_bits n)), ctype t]
  | .Econst_single n t => node "const_single" [zi (Wrd.unsigned (Float32.to_bits n)), ctype t]
  | .Econst_long n t => node "const_long" [zi (Wrd.unsigned n), ctype t]
  | .Evar x t => node "var" [pos x, ctype t]
  | .Etempvar x t => node "tempvar" [pos x, ctype t]
  | .Ederef a t => node "deref" [expr a, ctype t]
  | .Eaddrof a t => node "addrof" [expr a, ctype t]
  | .Eunop o a t => node "unop" [unop o, expr a, ctype t]
  | .Ebinop o a1 a2 t => node "binop" [binop o, expr a1, expr a2, ctype t]
  | .Ecast a t => node "cast" [expr a, ctype t]
  | .Efield a f t => node "field" [expr a, pos f, ctype t]
  | .Esizeof t1 t => node "sizeof" [ctype t1, ctype t]
  | .Ealignof t1 t => node "alignof" [ctype t1, ctype t]

/-! ## Statements -/

mutual

partial def stmt : Clight.statement → Sexp
  | .Sskip => a "skip"
  | .Sassign a1 a2 => node "assign" [expr a1, expr a2]
  | .Sset id e => node "set" [pos id, expr e]
  | .Scall optid f al => node "call" [opt pos optid, expr f, lst (al.map expr)]
  | .Sbuiltin optid ef tyargs al =>
      node "builtin" [opt pos optid, extFun ef, lst (tyargs.map ctype), lst (al.map expr)]
  | .Ssequence s1 s2 => node "seq" [stmt s1, stmt s2]
  | .Sifthenelse e s1 s2 => node "if" [expr e, stmt s1, stmt s2]
  | .Sloop s1 s2 => node "loop" [stmt s1, stmt s2]
  | .Sbreak => a "break"
  | .Scontinue => a "continue"
  | .Sreturn none => a "return"
  | .Sreturn (some e) => node "return" [expr e]
  | .Sswitch e ls => node "switch" [expr e, lblStmts ls]
  | .Slabel l s => node "label" [pos l, stmt s]
  | .Sgoto l => node "goto" [pos l]

partial def lblStmts (ls : Clight.labeled_statements) : Sexp :=
  let rec elems : Clight.labeled_statements → List Sexp
    | .LSnil => []
    | .LScons none s l => node "default" [stmt s] :: elems l
    | .LScons (some c) s l => node "case" [zi c, stmt s] :: elems l
  lst (elems ls)

end

/-! ## Definitions and programs -/

def func (f : Clight.function) : Sexp :=
  node "fn" [ctype f.fn_return, callconv f.fn_callconv,
             lst (f.fn_params.map param), lst (f.fn_vars.map param),
             lst (f.fn_temps.map param), stmt f.fn_body]

def fundef : Clight.fundef → Sexp
  | .Internal f => node "internal" [func f]
  | .External ef args res cc =>
      node "external" [extFun ef, lst (args.map ctype), ctype res, callconv cc]

def globdef : AST.ident × AST.globdef Clight.fundef Ctypes.type → Sexp
  | (id, .Gfun f) => node "gfun" [pos id, fundef f]
  | (id, .Gvar v) => node "gvar" [pos id, globvar v]

/-- The encoding without the header: what the passes are responsible for. -/
def programCore (p : Clight.program) : List Sexp :=
  [ node "types" [lst (p.prog_types.map composite)]
  , node "defs" [lst (p.prog_defs.map globdef)]
  , node "public" [lst (p.prog_public.map pos)]
  , node "main" [pos p.prog_main] ]

def program (lp : ClightLoad.LoadedProgram) : Sexp :=
  node "clight"
    ([ node "source" [.str lp.source]
     , node "first-unused-ident" [pos lp.firstUnusedIdent]
     , node "names" [lst (lp.names.map (fun (i, s) => lst [pos i, .str s]))] ]
     ++ programCore lp.prog)

/-- The round-trip check for the Clight reader: parse, decode, re-encode, compare. -/
def roundTrip (text : String) : Except String Unit := do
  let e ← Sexp.parse text
  let lp ← ClightLoad.decProgram e
  let s := render e
  let s' := render (program lp)
  if s == s' then return () else .error (Dump.firstDifference s s')

end ClightDump
end CompCert

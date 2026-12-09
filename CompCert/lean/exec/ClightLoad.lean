import CompCert.lean.exec.Load
import CompCert.cfrontend.SimplLocals

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-!
# Loading Clight programs

Decodes the s-expressions produced by `tools/csyntax2sexp -clight`, which runs
`SimplExpr.transl_program` then `SimplLocals.transf_program` -- the same two
passes `clightgen` runs -- into a `Clight.Program`.  The grammar is exactly what
`tools/ExportSexpClight.ml` prints; the two files are meant to be read side by
side.

Everything below statements and expressions (types, operators, external
functions, initialisation data) is shared with `CompCert/lean/exec/Load.lean`,
because the exporters share it too.
-/

namespace CompCert
namespace ClightLoad

open Sexp
open Load

private abbrev M := Except String

/-! ## Expressions -/

partial def decExpr (e : Sexp) : M Clight.expr := do
  let a := args e
  match ← head e with
  | "const_int" => return .Econst_int (Wrd.repr 32 (← toInt (← nth a 0)))
                                      (← decCType (← nth a 1))
  | "const_float" =>
      return .Econst_float (CFloat.ofBits (Wrd.repr 64 (← toInt (← nth a 0))))
               (← decCType (← nth a 1))
  | "const_single" =>
      return .Econst_single (CFloat32.ofBits (Wrd.repr 32 (← toInt (← nth a 0))))
               (← decCType (← nth a 1))
  | "const_long" => return .Econst_long (Wrd.repr 64 (← toInt (← nth a 0)))
                                        (← decCType (← nth a 1))
  | "var" => return .Evar (← decPos (← nth a 0)) (← decCType (← nth a 1))
  | "tempvar" => return .Etempvar (← decPos (← nth a 0)) (← decCType (← nth a 1))
  | "deref" => return .Ederef (← decExpr (← nth a 0)) (← decCType (← nth a 1))
  | "addrof" => return .Eaddrof (← decExpr (← nth a 0)) (← decCType (← nth a 1))
  | "unop" => return .Eunop (← decUnop (← nth a 0)) (← decExpr (← nth a 1))
                            (← decCType (← nth a 2))
  | "binop" => return .Ebinop (← decBinop (← nth a 0)) (← decExpr (← nth a 1))
                              (← decExpr (← nth a 2)) (← decCType (← nth a 3))
  | "cast" => return .Ecast (← decExpr (← nth a 0)) (← decCType (← nth a 1))
  | "field" => return .Efield (← decExpr (← nth a 0)) (← decPos (← nth a 1))
                              (← decCType (← nth a 2))
  | "sizeof" => return .Esizeof (← decCType (← nth a 0)) (← decCType (← nth a 1))
  | "alignof" => return .Ealignof (← decCType (← nth a 0)) (← decCType (← nth a 1))
  | t => .error s!"unknown Clight expression '{t}'"

/-! ## Statements -/

mutual

partial def decStmt (e : Sexp) : M Clight.statement := do
  let a := args e
  match ← head e with
  | "skip" => return .Sskip
  | "assign" => return .Sassign (← decExpr (← nth a 0)) (← decExpr (← nth a 1))
  | "set" => return .Sset (← decPos (← nth a 0)) (← decExpr (← nth a 1))
  | "call" => return .Scall (← decOption decPos (← nth a 0)) (← decExpr (← nth a 1))
                            (← mapList decExpr (← nth a 2))
  | "builtin" =>
      return .Sbuiltin (← decOption decPos (← nth a 0)) (← decExtFun (← nth a 1))
               (← mapList decCType (← nth a 2)) (← mapList decExpr (← nth a 3))
  | "seq" => return .Ssequence (← decStmt (← nth a 0)) (← decStmt (← nth a 1))
  | "if" => return .Sifthenelse (← decExpr (← nth a 0)) (← decStmt (← nth a 1))
                                (← decStmt (← nth a 2))
  | "loop" => return .Sloop (← decStmt (← nth a 0)) (← decStmt (← nth a 1))
  | "break" => return .Sbreak
  | "continue" => return .Scontinue
  | "return" => if a.size == 0 then return .Sreturn none
                else return .Sreturn (some (← decExpr (← nth a 0)))
  | "switch" => return .Sswitch (← decExpr (← nth a 0)) (← decLblStmts (← nth a 1))
  | "label" => return .Slabel (← decPos (← nth a 0)) (← decStmt (← nth a 1))
  | "goto" => return .Sgoto (← decPos (← nth a 0))
  | t => .error s!"unknown Clight statement '{t}'"

partial def decLblStmts (e : Sexp) : M Clight.labeled_statements := do
  let l ← expectNode e
  let rec go (i : Nat) : M Clight.labeled_statements :=
    if h : i < l.size then do
      let c := l[i]
      let ca := args c
      match ← head c with
      | "default" => return .LScons none (← decStmt (← nth ca 0)) (← go (i + 1))
      | "case" => return .LScons (some (← toInt (← nth ca 0))) (← decStmt (← nth ca 1))
                                 (← go (i + 1))
      | t => .error s!"unknown Clight labeled statement '{t}'"
    else return .LSnil
  go 0

end

/-! ## Definitions and programs -/

def decFunction (e : Sexp) : M Clight.function := do
  let a ← tagged "fn" e
  return { fn_return := ← decCType (← nth a 0)
           fn_callconv := ← decCallconv (← nth a 1)
           fn_params := ← mapList decParam (← nth a 2)
           fn_vars := ← mapList decParam (← nth a 3)
           fn_temps := ← mapList decParam (← nth a 4)
           fn_body := ← decStmt (← nth a 5) }

def decFundef (e : Sexp) : M Clight.fundef := do
  let a := args e
  match ← head e with
  | "internal" => return .Internal (← decFunction (← nth a 0))
  | "external" =>
      return .External (← decExtFun (← nth a 0)) (← mapList decCType (← nth a 1))
               (← decCType (← nth a 2)) (← decCallconv (← nth a 3))
  | t => .error s!"unknown Clight fundef '{t}'"

def decGlobdef (e : Sexp) : M (AST.ident × AST.globdef Clight.fundef Ctypes.type) := do
  let a := args e
  match ← head e with
  | "gfun" => return (← decPos (← nth a 0), .Gfun (← decFundef (← nth a 1)))
  | "gvar" => return (← decPos (← nth a 0), .Gvar (← decGlobvar (← nth a 1)))
  | t => .error s!"unknown Clight global definition '{t}'"

/-- A Clight program plus the header the exporter prints around it. -/
structure LoadedProgram where
  source : String
  firstUnusedIdent : AST.ident
  names : List (AST.ident × String)
  prog : Clight.program

def decProgram (e : Sexp) : M LoadedProgram := do
  let a ← tagged "clight" e
  let source ← expectStr (← nth (← tagged "source" (← nth a 0)) 0)
  let fui ← decPos (← nth (← tagged "first-unused-ident" (← nth a 1)) 0)
  let names ← mapList (fun p => do
      let l ← expectNode p
      return (← toNat (← nth l 0), ← expectStr (← nth l 1)))
      (← nth (← tagged "names" (← nth a 2)) 0)
  let types ← mapList decComposite (← nth (← tagged "types" (← nth a 3)) 0)
  let defs ← mapList decGlobdef (← nth (← tagged "defs" (← nth a 4)) 0)
  let pub ← mapList decPos (← nth (← tagged "public" (← nth a 5)) 0)
  let main ← decPos (← nth (← tagged "main" (← nth a 6)) 0)
  match Ctypes.make_program types defs pub main with
  | .Error _ => .error "the composite environment does not build (make_program failed)"
  | .OK p => return { source := source, firstUnusedIdent := fui, names := names, prog := p }

/-- Parse and decode a whole Clight `.sexp` file. -/
def loadString (s : String) : M LoadedProgram := do
  decProgram (← Sexp.parse s)

end ClightLoad
end CompCert

import CompCert.lean.exec.Sexp

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-!
# Loading CompCert C programs

Decodes the s-expressions produced by `tools/csyntax2sexp` into a
`CsyntaxProgram`.  The grammar is exactly what `tools/ExportSexp.ml` prints;
the two files are meant to be read side by side.

The decoders are `partial` because they recurse through `Array Sexp` children,
which Lean's structural recursion does not see through.  This is the
unverified loader, so that is the right trade.
-/

namespace CompCert
namespace Load

open Sexp

private abbrev M := Except String

/-! ## Leaves -/

def decPos (e : Sexp) : M positive := do
  let n ← toNat e
  if n ≥ 1 then return n else .error s!"identifier must be positive, found {n}"

def decIntsize (e : Sexp) : M Ctypes.intsize := do
  match ← expectAtom e with
  | "I8" => return .I8 | "I16" => return .I16 | "I32" => return .I32
  | "IBool" => return .IBool
  | a => .error s!"unknown intsize '{a}'"

def decSignedness (e : Sexp) : M Ctypes.signedness := do
  match ← expectAtom e with
  | "signed" => return .Signed | "unsigned" => return .Unsigned
  | a => .error s!"unknown signedness '{a}'"

def decFloatsize (e : Sexp) : M Ctypes.floatsize := do
  match ← expectAtom e with
  | "F32" => return .F32 | "F64" => return .F64
  | a => .error s!"unknown floatsize '{a}'"

/-- `none` or `(some n)`. -/
def decOption {α : Type} (f : Sexp → M α) (e : Sexp) : M (Option α) := do
  match e with
  | .atom "none" => return none
  | _ => do let a ← tagged "some" e; return some (← f (← nth a 0))

def decAttr (e : Sexp) : M Ctypes.attr := do
  let a ← tagged "attr" e
  return { attr_volatile := ← toBool (← nth a 0)
           attr_alignas := ← decOption toNat (← nth a 1) }

def decCallconv (e : Sexp) : M AST.calling_convention := do
  let a ← tagged "cc" e
  return { cc_vararg := ← decOption toInt (← nth a 0)
           cc_unproto := ← toBool (← nth a 1)
           cc_structret := ← toBool (← nth a 2) }

def decTyp (e : Sexp) : M AST.typ := do
  match ← expectAtom e with
  | "tint" => return .Tint | "tfloat" => return .Tfloat | "tlong" => return .Tlong
  | "tsingle" => return .Tsingle | "tany32" => return .Tany32 | "tany64" => return .Tany64
  | a => .error s!"unknown typ '{a}'"

def decXType (e : Sexp) : M AST.xtype := do
  match ← expectAtom e with
  | "xbool" => return .Xbool
  | "xint8s" => return .Xint8signed | "xint8u" => return .Xint8unsigned
  | "xint16s" => return .Xint16signed | "xint16u" => return .Xint16unsigned
  | "xint" => return .Xint | "xfloat" => return .Xfloat | "xlong" => return .Xlong
  | "xsingle" => return .Xsingle | "xptr" => return .Xptr
  | "xany32" => return .Xany32 | "xany64" => return .Xany64 | "xvoid" => return .Xvoid
  | a => .error s!"unknown xtype '{a}'"

def decChunk (e : Sexp) : M AST.memory_chunk := do
  match ← expectAtom e with
  | "mbool" => return .Mbool
  | "mint8s" => return .Mint8signed | "mint8u" => return .Mint8unsigned
  | "mint16s" => return .Mint16signed | "mint16u" => return .Mint16unsigned
  | "mint32" => return .Mint32 | "mint64" => return .Mint64
  | "mfloat32" => return .Mfloat32 | "mfloat64" => return .Mfloat64
  | "many32" => return .Many32 | "many64" => return .Many64
  | a => .error s!"unknown memory chunk '{a}'"

def decSignature (e : Sexp) : M AST.signature := do
  let a ← tagged "sig" e
  return { sig_args := ← mapList decXType (← nth a 0)
           sig_res := ← decXType (← nth a 1)
           sig_cc := ← decCallconv (← nth a 2) }

/-! ## Types -/

partial def decCType (e : Sexp) : M Ctypes.type := do
  let a := args e
  match ← head e with
  | "void" => return .Tvoid
  | "int" => return .Tint (← decIntsize (← nth a 0)) (← decSignedness (← nth a 1))
                          (← decAttr (← nth a 2))
  | "long" => return .Tlong (← decSignedness (← nth a 0)) (← decAttr (← nth a 1))
  | "float" => return .Tfloat (← decFloatsize (← nth a 0)) (← decAttr (← nth a 1))
  | "ptr" => return .Tpointer (← decCType (← nth a 0)) (← decAttr (← nth a 1))
  | "array" => return .Tarray (← decCType (← nth a 0)) (← toInt (← nth a 1))
                              (← decAttr (← nth a 2))
  | "fun" => return .Tfunction (← mapList decCType (← nth a 0)) (← decCType (← nth a 1))
                               (← decCallconv (← nth a 2))
  | "struct" => return .Tstruct (← decPos (← nth a 0)) (← decAttr (← nth a 1))
  | "union" => return .Tunion (← decPos (← nth a 0)) (← decAttr (← nth a 1))
  | t => .error s!"unknown type '{t}'"

def decMember (e : Sexp) : M Ctypes.member := do
  let a := args e
  match ← head e with
  | "plain" => return .Member_plain (← decPos (← nth a 0)) (← decCType (← nth a 1))
  | "bitfield" =>
      return .Member_bitfield (← decPos (← nth a 0)) (← decIntsize (← nth a 1))
               (← decSignedness (← nth a 2)) (← decAttr (← nth a 3))
               (← toInt (← nth a 4)) (← toBool (← nth a 5))
  | t => .error s!"unknown member '{t}'"

def decComposite (e : Sexp) : M Ctypes.composite_definition := do
  let a ← tagged "composite" e
  let su ← match ← expectAtom (← nth a 1) with
           | "struct" => pure Ctypes.struct_or_union.Struct
           | "union" => pure Ctypes.struct_or_union.Union
           | s => .error s!"unknown struct_or_union '{s}'"
  return .Composite (← decPos (← nth a 0)) su (← mapList decMember (← nth a 2))
                    (← decAttr (← nth a 3))

/-! ## External functions -/

def decExtFun (e : Sexp) : M AST.external_function := do
  let a := args e
  match ← head e with
  | "ef_external" => return .EF_external (← expectStr (← nth a 0)) (← decSignature (← nth a 1))
  | "ef_builtin" => return .EF_builtin (← expectStr (← nth a 0)) (← decSignature (← nth a 1))
  | "ef_runtime" => return .EF_runtime (← expectStr (← nth a 0)) (← decSignature (← nth a 1))
  | "ef_vload" => return .EF_vload (← decChunk (← nth a 0))
  | "ef_vstore" => return .EF_vstore (← decChunk (← nth a 0))
  | "ef_malloc" => return .EF_malloc
  | "ef_free" => return .EF_free
  | "ef_memcpy" => return .EF_memcpy (← toInt (← nth a 0)) (← toInt (← nth a 1))
  | "ef_annot" =>
      return .EF_annot (← decPos (← nth a 0)) (← expectStr (← nth a 1))
               (← mapList decTyp (← nth a 2))
  | "ef_annot_val" =>
      return .EF_annot_val (← decPos (← nth a 0)) (← expectStr (← nth a 1))
               (← decTyp (← nth a 2))
  | "ef_inline_asm" =>
      return .EF_inline_asm (← expectStr (← nth a 0)) (← decSignature (← nth a 1))
               (← mapList expectStr (← nth a 2))
  | "ef_debug" =>
      return .EF_debug (← decPos (← nth a 0)) (← decPos (← nth a 1))
               (← mapList decTyp (← nth a 2))
  | t => .error s!"unknown external function '{t}'"

/-! ## Values and expressions -/

def decVal (e : Sexp) : M Values.val := do
  let a := args e
  match ← head e with
  | "vundef" => return .Vundef
  | "vint" => return .Vint (Wrd.repr 32 (← toInt (← nth a 0)))
  | "vlong" => return .Vlong (Wrd.repr 64 (← toInt (← nth a 0)))
  | "vfloat" => return .Vfloat (CFloat.ofBits (Wrd.repr 64 (← toInt (← nth a 0))))
  | "vsingle" => return .Vsingle (CFloat32.ofBits (Wrd.repr 32 (← toInt (← nth a 0))))
  | "vptr" => return .Vptr (← decPos (← nth a 0)) (Ptrofs.repr (← toInt (← nth a 1)))
  | t => .error s!"unknown value '{t}'"

def decUnop (e : Sexp) : M Cop.unary_operation := do
  match ← expectAtom e with
  | "notbool" => return .Onotbool | "notint" => return .Onotint
  | "neg" => return .Oneg | "absfloat" => return .Oabsfloat
  | a => .error s!"unknown unary operator '{a}'"

def decBinop (e : Sexp) : M Cop.binary_operation := do
  match ← expectAtom e with
  | "add" => return .Oadd | "sub" => return .Osub | "mul" => return .Omul
  | "div" => return .Odiv | "mod" => return .Omod | "and" => return .Oand
  | "or" => return .Oor | "xor" => return .Oxor | "shl" => return .Oshl
  | "shr" => return .Oshr | "eq" => return .Oeq | "ne" => return .One
  | "lt" => return .Olt | "gt" => return .Ogt | "le" => return .Ole | "ge" => return .Oge
  | a => .error s!"unknown binary operator '{a}'"

def decBitfield (e : Sexp) : M Ctypes.bitfield := do
  let a := args e
  match ← head e with
  | "full" => return .Full
  | "bits" => return .Bits (← decIntsize (← nth a 0)) (← decSignedness (← nth a 1))
                           (← toInt (← nth a 2)) (← toInt (← nth a 3))
  | t => .error s!"unknown bitfield '{t}'"

mutual

partial def decExpr (e : Sexp) : M Csyntax.expr := do
  let a := args e
  match ← head e with
  | "val" => return .Eval (← decVal (← nth a 0)) (← decCType (← nth a 1))
  | "var" => return .Evar (← decPos (← nth a 0)) (← decCType (← nth a 1))
  | "field" => return .Efield (← decExpr (← nth a 0)) (← decPos (← nth a 1))
                              (← decCType (← nth a 2))
  | "valof" => return .Evalof (← decExpr (← nth a 0)) (← decCType (← nth a 1))
  | "deref" => return .Ederef (← decExpr (← nth a 0)) (← decCType (← nth a 1))
  | "addrof" => return .Eaddrof (← decExpr (← nth a 0)) (← decCType (← nth a 1))
  | "unop" => return .Eunop (← decUnop (← nth a 0)) (← decExpr (← nth a 1))
                            (← decCType (← nth a 2))
  | "binop" => return .Ebinop (← decBinop (← nth a 0)) (← decExpr (← nth a 1))
                              (← decExpr (← nth a 2)) (← decCType (← nth a 3))
  | "cast" => return .Ecast (← decExpr (← nth a 0)) (← decCType (← nth a 1))
  | "seqand" => return .Eseqand (← decExpr (← nth a 0)) (← decExpr (← nth a 1))
                                (← decCType (← nth a 2))
  | "seqor" => return .Eseqor (← decExpr (← nth a 0)) (← decExpr (← nth a 1))
                              (← decCType (← nth a 2))
  | "cond" => return .Econdition (← decExpr (← nth a 0)) (← decExpr (← nth a 1))
                                 (← decExpr (← nth a 2)) (← decCType (← nth a 3))
  | "sizeof" => return .Esizeof (← decCType (← nth a 0)) (← decCType (← nth a 1))
  | "alignof" => return .Ealignof (← decCType (← nth a 0)) (← decCType (← nth a 1))
  | "assign" => return .Eassign (← decExpr (← nth a 0)) (← decExpr (← nth a 1))
                                (← decCType (← nth a 2))
  | "assignop" =>
      return .Eassignop (← decBinop (← nth a 0)) (← decExpr (← nth a 1))
               (← decExpr (← nth a 2)) (← decCType (← nth a 3)) (← decCType (← nth a 4))
  | "postincr" =>
      let d ← match ← expectAtom (← nth a 0) with
              | "incr" => pure Cop.incr_or_decr.Incr
              | "decr" => pure Cop.incr_or_decr.Decr
              | s => .error s!"unknown incr_or_decr '{s}'"
      return .Epostincr d (← decExpr (← nth a 1)) (← decCType (← nth a 2))
  | "comma" => return .Ecomma (← decExpr (← nth a 0)) (← decExpr (← nth a 1))
                              (← decCType (← nth a 2))
  | "call" => return .Ecall (← decExpr (← nth a 0)) (← decExprlist (← nth a 1))
                            (← decCType (← nth a 2))
  | "builtin" =>
      return .Ebuiltin (← decExtFun (← nth a 0)) (← mapList decCType (← nth a 1))
               (← decExprlist (← nth a 2)) (← decCType (← nth a 3))
  | "loc" => return .Eloc (← decPos (← nth a 0)) (Ptrofs.repr (← toInt (← nth a 1)))
                          (← decBitfield (← nth a 2)) (← decCType (← nth a 3))
  | "paren" => return .Eparen (← decExpr (← nth a 0)) (← decCType (← nth a 1))
                              (← decCType (← nth a 2))
  | t => .error s!"unknown expression '{t}'"

partial def decExprlist (e : Sexp) : M Csyntax.exprlist := do
  let l ← expectNode e
  let rec go (i : Nat) : M Csyntax.exprlist :=
    if h : i < l.size then do
      return .Econs (← decExpr l[i]) (← go (i + 1))
    else return .Enil
  go 0

end

/-! ## Statements -/

mutual

partial def decStmt (e : Sexp) : M Csyntax.statement := do
  let a := args e
  match ← head e with
  | "skip" => return .Sskip
  | "do" => return .Sdo (← decExpr (← nth a 0))
  | "seq" => return .Ssequence (← decStmt (← nth a 0)) (← decStmt (← nth a 1))
  | "if" => return .Sifthenelse (← decExpr (← nth a 0)) (← decStmt (← nth a 1))
                                (← decStmt (← nth a 2))
  | "while" => return .Swhile (← decExpr (← nth a 0)) (← decStmt (← nth a 1))
  | "dowhile" => return .Sdowhile (← decExpr (← nth a 0)) (← decStmt (← nth a 1))
  | "for" => return .Sfor (← decStmt (← nth a 0)) (← decExpr (← nth a 1))
                          (← decStmt (← nth a 2)) (← decStmt (← nth a 3))
  | "break" => return .Sbreak
  | "continue" => return .Scontinue
  | "return" => if a.size == 0 then return .Sreturn none
                else return .Sreturn (some (← decExpr (← nth a 0)))
  | "switch" => return .Sswitch (← decExpr (← nth a 0)) (← decLblStmts (← nth a 1))
  | "label" => return .Slabel (← decPos (← nth a 0)) (← decStmt (← nth a 1))
  | "goto" => return .Sgoto (← decPos (← nth a 0))
  | t => .error s!"unknown statement '{t}'"

partial def decLblStmts (e : Sexp) : M Csyntax.labeled_statements := do
  let l ← expectNode e
  let rec go (i : Nat) : M Csyntax.labeled_statements :=
    if h : i < l.size then do
      let c := l[i]
      let ca := args c
      match ← head c with
      | "default" => return .LScons none (← decStmt (← nth ca 0)) (← go (i + 1))
      | "case" => return .LScons (some (← toInt (← nth ca 0))) (← decStmt (← nth ca 1))
                                 (← go (i + 1))
      | t => .error s!"unknown labeled statement '{t}'"
    else return .LSnil
  go 0

end

/-! ## Definitions and programs -/

def decInitData (e : Sexp) : M AST.init_data := do
  let a := args e
  match ← head e with
  | "i8" => return .Init_int8 (Wrd.repr 32 (← toInt (← nth a 0)))
  | "i16" => return .Init_int16 (Wrd.repr 32 (← toInt (← nth a 0)))
  | "i32" => return .Init_int32 (Wrd.repr 32 (← toInt (← nth a 0)))
  | "i64" => return .Init_int64 (Wrd.repr 64 (← toInt (← nth a 0)))
  | "f32" => return .Init_float32 (CFloat32.ofBits (Wrd.repr 32 (← toInt (← nth a 0))))
  | "f64" => return .Init_float64 (CFloat.ofBits (Wrd.repr 64 (← toInt (← nth a 0))))
  | "space" => return .Init_space (← toInt (← nth a 0))
  | "addrof" => return .Init_addrof (← decPos (← nth a 0)) (Ptrofs.repr (← toInt (← nth a 1)))
  | t => .error s!"unknown init_data '{t}'"

def decParam (e : Sexp) : M (AST.ident × Ctypes.type) := do
  let l ← expectNode e
  return (← decPos (← nth l 0), ← decCType (← nth l 1))

def decFunction (e : Sexp) : M Csyntax.function := do
  let a ← tagged "fn" e
  return { fn_return := ← decCType (← nth a 0)
           fn_callconv := ← decCallconv (← nth a 1)
           fn_params := ← mapList decParam (← nth a 2)
           fn_vars := ← mapList decParam (← nth a 3)
           fn_body := ← decStmt (← nth a 4) }

def decFundef (e : Sexp) : M Csyntax.fundef := do
  let a := args e
  match ← head e with
  | "internal" => return .Internal (← decFunction (← nth a 0))
  | "external" =>
      return .External (← decExtFun (← nth a 0)) (← mapList decCType (← nth a 1))
               (← decCType (← nth a 2)) (← decCallconv (← nth a 3))
  | t => .error s!"unknown fundef '{t}'"

def decGlobvar (e : Sexp) : M (AST.globvar Ctypes.type) := do
  let a ← tagged "globvar" e
  return { gvar_info := ← decCType (← nth a 0)
           gvar_init := ← mapList decInitData (← nth a 1)
           gvar_readonly := ← toBool (← nth a 2)
           gvar_volatile := ← toBool (← nth a 3) }

def decGlobdef (e : Sexp) : M (AST.ident × AST.globdef Csyntax.fundef Ctypes.type) := do
  let a := args e
  match ← head e with
  | "gfun" => return (← decPos (← nth a 0), .Gfun (← decFundef (← nth a 1)))
  | "gvar" => return (← decPos (← nth a 0), .Gvar (← decGlobvar (← nth a 1)))
  | t => .error s!"unknown global definition '{t}'"

/-- A program plus the identifier-to-name table, which is not needed to run it
    but makes traces readable, and `firstUnusedIdent`.

    The last one is `Camlcoq.first_unused_ident ()`, the next free atom in the
    exporter's global atom table.  It is not computable from the AST -- it is
    what `SimplExpr.initial_generator` starts from -- so the exporter prints
    the value it would have used and `CompCert/cfrontend/SimplExpr.lean` reads
    it from here. -/
structure LoadedProgram where
  source : String
  firstUnusedIdent : AST.ident
  names : List (AST.ident × String)
  prog : Csyntax.program

def decProgram (e : Sexp) : M LoadedProgram := do
  let a ← tagged "program" e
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

/-- Parse and decode a whole `.sexp` file. -/
def loadString (s : String) : M LoadedProgram := do
  decProgram (← Sexp.parse s)

end Load
end CompCert

-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.Interp

/-!
# Hand-written CompCert C programs, as `Csyntax` ASTs

Until a `clightgen`-style exporter is in place, these are the interpreter's
test inputs.  Each one is a complete `Csyntax.program` with a `main` of type
`int(void)`, so that `doInitialState` accepts it.
-/

namespace CompCert
namespace Examples

/-! ## Building blocks -/

def tint : Ctypes.type := .Tint .I32 .Signed Ctypes.noattr
def tchar : Ctypes.type := .Tint .I8 .Signed Ctypes.noattr
def tptrchar : Ctypes.type := .Tpointer tchar Ctypes.noattr

def cint (n : Int) : Csyntax.expr := .Eval (.Vint (Wrd.repr 32 n)) tint
/-- An l-value reference to a local or global of type `ty`. -/
def lv (i : AST.ident) (ty : Ctypes.type) : Csyntax.expr := .Evar i ty
/-- Reading a variable: `Evalof` marks the l-value-to-r-value coercion. -/
def rv (i : AST.ident) (ty : Ctypes.type) : Csyntax.expr := .Evalof (lv i ty) ty

def seqs : List Csyntax.statement → Csyntax.statement
  | [] => .Sskip
  | [s] => s
  | s :: ss => .Ssequence s (seqs ss)

/-- Wrap a `main` body into a whole program. -/
def mkProg (mainId : AST.ident) (vars : List (AST.ident × Ctypes.type)) (body : Csyntax.statement)
    (types : List Ctypes.composite_definition := [])
    (extraDefs : List (AST.ident × AST.globdef Csyntax.fundef Ctypes.type) := [])
    (pub : List AST.ident := []) : Errors.res Csyntax.program :=
  let f : Csyntax.function :=
    { fn_return := tint, fn_callconv := AST.cc_default, fn_params := [], fn_vars := vars, fn_body := body }
  Ctypes.make_program types (extraDefs ++ [(mainId, .Gfun (.Internal f))]) (mainId :: pub) mainId

/-! ## 1. Arithmetic: `2 + 3 * 4` -/

def arith : Errors.res Csyntax.program :=
  let x : AST.ident := 2
  mkProg 1 [(x, tint)]
    (seqs [ .Sdo (.Eassign (lv x tint)
                    (.Ebinop .Oadd (cint 2) (.Ebinop .Omul (cint 3) (cint 4) tint) tint) tint)
          , .Sreturn (some (rv x tint)) ])

/-! ## 2. A `while` loop: `5!` -/

def fact : Errors.res Csyntax.program :=
  let n : AST.ident := 2
  let r : AST.ident := 3
  mkProg 1 [(n, tint), (r, tint)]
    (seqs [ .Sdo (.Eassign (lv n tint) (cint 5) tint)
          , .Sdo (.Eassign (lv r tint) (cint 1) tint)
          , .Swhile (.Ebinop .Ogt (rv n tint) (cint 0) tint)
              (seqs [ .Sdo (.Eassign (lv r tint)
                              (.Ebinop .Omul (rv r tint) (rv n tint) tint) tint)
                    , .Sdo (.Eassign (lv n tint)
                              (.Ebinop .Osub (rv n tint) (cint 1) tint) tint) ])
          , .Sreturn (some (rv r tint)) ])

/-! ## 3. A function call: `add(20, 42 - 20)` -/

def call : Errors.res Csyntax.program :=
  let mainId : AST.ident := 1
  let addId : AST.ident := 2
  let a : AST.ident := 3
  let b : AST.ident := 4
  let tadd : Ctypes.type := .Tfunction [tint, tint] tint AST.cc_default
  let fadd : Csyntax.function :=
    { fn_return := tint, fn_callconv := AST.cc_default, fn_params := [(a, tint), (b, tint)]
      fn_vars := []
      fn_body := .Sreturn (some (.Ebinop .Oadd (rv a tint) (rv b tint) tint)) }
  mkProg mainId []
    (.Sreturn (some (.Ecall (rv addId tadd) (.Econs (cint 20) (.Econs (cint 22) .Enil)) tint)))
    (extraDefs := [(addId, .Gfun (.Internal fadd))])

/-! ## 4. Arrays: `a[0]=1; a[1]=2; a[2]=3; return a[0]+a[1]+a[2];` -/

def array : Errors.res Csyntax.program :=
  let aId : AST.ident := 2
  let tarr : Ctypes.type := .Tarray tint 4 Ctypes.noattr
  let arr : Csyntax.expr := .Evalof (lv aId tarr) tarr
  let idx (i : Int) : Csyntax.expr := Csyntax.Eindex arr (cint i) tint
  mkProg 1 [(aId, tarr)]
    (seqs [ .Sdo (.Eassign (idx 0) (cint 1) tint)
          , .Sdo (.Eassign (idx 1) (cint 2) tint)
          , .Sdo (.Eassign (idx 2) (cint 3) tint)
          , .Sreturn (some (.Ebinop .Oadd (.Evalof (idx 0) tint)
                              (.Ebinop .Oadd (.Evalof (idx 1) tint)
                                 (.Evalof (idx 2) tint) tint) tint)) ])

/-! ## 5. A struct: `struct point { int x, y; } p; p.x=3; p.y=4; return p.x+p.y;` -/

def structf : Errors.res Csyntax.program :=
  let pId : AST.ident := 2
  let pointId : AST.ident := 10
  let xf : AST.ident := 11
  let yf : AST.ident := 12
  let tpoint : Ctypes.type := .Tstruct pointId Ctypes.noattr
  let comp : Ctypes.composite_definition :=
    .Composite pointId .Struct [.Member_plain xf tint, .Member_plain yf tint] Ctypes.noattr
  -- `Efield` reduces its subexpression in r-value position, and a struct read
  -- by `Evalof` yields its address (`access_mode` of a struct is `By_copy`).
  let fld (f : AST.ident) : Csyntax.expr := .Efield (.Evalof (lv pId tpoint) tpoint) f tint
  mkProg 1 [(pId, tpoint)]
    (seqs [ .Sdo (.Eassign (fld xf) (cint 3) tint)
          , .Sdo (.Eassign (fld yf) (cint 4) tint)
          , .Sreturn (some (.Ebinop .Oadd (.Evalof (fld xf) tint)
                              (.Evalof (fld yf) tint) tint)) ])
    (types := [comp])

/-! ## 6. `printf`

`C2C.ml` compiles a call to `printf` **in interpreter mode** to an `Ebuiltin`
with an `EF_external` and the types of the *actual* arguments, precisely
because `Ecall` would require the argument list to match the declared (here,
variadic) one.  We do the same. -/

def hello : Errors.res Csyntax.program :=
  let strId : AST.ident := 20
  let msg := "hello %d\n"
  let bytes : List AST.init_data :=
    msg.toList.map (fun c => .Init_int8 (Wrd.repr 32 (c.toNat : Int))) ++ [.Init_int8 0]
  let tarr : Ctypes.type := .Tarray tchar (bytes.length : Int) Ctypes.noattr
  let gstr : AST.globvar Ctypes.type :=
    { gvar_info := tarr, gvar_init := bytes, gvar_readonly := true, gvar_volatile := false }
  let targs := [tptrchar, tint]
  let sg := Ctypes.signature_of_type targs tint { AST.cc_default with cc_vararg := some 1 }
  let fmt : Csyntax.expr := .Evalof (lv strId tarr) tarr
  mkProg 1 []
    (seqs [ .Sdo (.Ebuiltin (.EF_external "printf" sg) targs
                    (.Econs fmt (.Econs (cint 42) .Enil)) tint)
          , .Sreturn (some (cint 0)) ])
    (extraDefs := [(strId, .Gvar gstr)])

/-! ## 7. Undefined behaviour: dereferencing the null pointer -/

def nullDeref : Errors.res Csyntax.program :=
  let tptr : Ctypes.type := .Tpointer tint Ctypes.noattr
  mkProg 1 []
    (.Sreturn (some (.Evalof (.Ederef (.Eval Values.Vnullptr tptr) tint) tint)))

/-! ## 8. Unspecified evaluation order: `(1+2) + (3+4)` has two reducts -/

def twoRedexes : Errors.res Csyntax.program :=
  mkProg 1 []
    (.Sreturn (some (.Ebinop .Oadd (.Ebinop .Oadd (cint 1) (cint 2) tint)
                       (.Ebinop .Oadd (cint 3) (cint 4) tint) tint)))

end Examples
end CompCert

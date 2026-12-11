-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.cfrontend.Initializers

/-! Executable unit test of `Initializers.transl_init` (cfrontend/Initializers.lean): the
initialization data produced for a few C initializers (arrays with padding, address constants,
casts, constant expressions, a struct with bitfields that share their carrier, a union, an
initializer that is too long). The executable pipeline does not run `transl_init` (initializers
arrive already evaluated from the loader); this test exercises the ported function directly. -/

namespace CompCert.Tests.Initializers

open CompCert.Initializers CompCert.Ctypes CompCert.Csyntax CompCert.Values
open CompCert.AST (init_data Init_int8 Init_int16 Init_int32 Init_int64 Init_float32 Init_float64
  Init_space Init_addrof)

private def tint : type := Tint .I32 .Signed noattr
private def tuint : type := Tint .I32 .Unsigned noattr
private def tchar : type := Tint .I8 .Signed noattr

private def cint (n : _root_.Int) : expr := Eval (Vint (Int.repr n)) tint
private def single (n : _root_.Int) : initializer := Init_single (cint n)

/-- `struct s { unsigned a : 3; unsigned b : 5; int c; }` (identifier 1, fields 2, 3, 4) and
`union u { int i; char c[4]; }` (identifier 5, fields 6, 7). -/
private def composites : List composite_definition :=
  [ .Composite 1 .Struct
      [.Member_bitfield 2 .I32 .Unsigned noattr 3 false,
       .Member_bitfield 3 .I32 .Unsigned noattr 5 false,
       .Member_plain 4 tint] noattr,
    .Composite 5 .Union
      [.Member_plain 6 tint, .Member_plain 7 (Tarray tchar 4 noattr)] noattr ]

private def ce : composite_env :=
  match build_composite_env composites with
  | .OK env => env
  | .Error _ => Maps.PTree.empty

private def showData : init_data → String
  | Init_int8 n => s!"int8 {Int.unsigned n}"
  | Init_int16 n => s!"int16 {Int.unsigned n}"
  | Init_int32 n => s!"int32 {Int.unsigned n}"
  | Init_int64 n => s!"int64 {Int64.unsigned n}"
  | Init_float32 _ => "float32"
  | Init_float64 _ => "float64"
  | Init_space n => s!"space {n}"
  | Init_addrof id ofs => s!"addrof {id} {Ptrofs.unsigned ofs}"

private def run (ty : type) (i : initializer) : String :=
  match transl_init ce ty i with
  | .OK l => toString (l.map showData)
  | .Error _ => "error"

private def assert (name : String) (got expected : String) : IO Unit :=
  unless got == expected do
    throw <| IO.userError s!"Initializers test failed: {name}: got {got}, expected {expected}"

/-- Executable unit test of `transl_init`. -/
def runTests : IO Unit := do
  -- `int a[4] = {1, 2};`: the missing elements are zero padding
  assert "int array" (run (Tarray tint 4 noattr) (Init_array (Init_cons (single 1)
    (Init_cons (single 2) Init_nil)))) "[int32 1, int32 2, space 8]"
  -- `int *p = &x;` (x is identifier 9)
  assert "address" (run (Tpointer tint noattr)
    (Init_single (Eaddrof (Evar 9 tint) (Tpointer tint noattr)))) "[addrof 9 0]"
  -- `int *q = &y[2];` (y is `int y[4]`, identifier 10): offset 8
  assert "address with offset" (run (Tpointer tint noattr)
    (Init_single (Eaddrof (Ederef (Ebinop .Oadd (Evar 10 (Tarray tint 4 noattr)) (cint 2)
      (Tpointer tint noattr)) tint) (Tpointer tint noattr)))) "[addrof 10 8]"
  -- `char c[3] = {300};`: the conversion to `char` wraps around
  assert "char array" (run (Tarray tchar 3 noattr) (Init_array (Init_cons (single 300) Init_nil)))
    "[int8 44, space 2]"
  -- `int x = 2 + 3 * 4;`
  assert "constant expression" (run tint (Init_single (Ebinop .Oadd (cint 2)
    (Ebinop .Omul (cint 3) (cint 4) tint) tint))) "[int32 14]"
  -- `long n = sizeof(struct s);`
  assert "sizeof" (run (Tlong .Signed noattr) (Init_single (Esizeof (Tstruct 1 noattr)
    (Tlong .Unsigned noattr)))) "[int64 8]"
  -- `struct s v = {5, 7, 9};`: the two bitfields share one 32-bit carrier, 5 + 7 * 8 = 61
  assert "bitfields" (run (Tstruct 1 noattr) (Init_struct (Init_cons (single 5)
    (Init_cons (single 7) (Init_cons (single 9) Init_nil))))) "[int32 61, int32 9]"
  -- `struct s w = {5};`: the rest of the struct is zero padding
  assert "partial struct" (run (Tstruct 1 noattr) (Init_struct (Init_cons (single 5) Init_nil)))
    "[int32 5, space 4]"
  -- `union u z = {.c = {1, 2}};`
  assert "union" (run (Tunion 5 noattr) (Init_union 7 (Init_array (Init_cons (single 1)
    (Init_cons (single 2) Init_nil))))) "[int8 1, int8 2, space 2]"
  -- `int t[1] = {1, 2};`: too many elements
  assert "too long" (run (Tarray tint 1 noattr) (Init_array (Init_cons (single 1)
    (Init_cons (single 2) Init_nil)))) "error"

#eval runTests

end CompCert.Tests.Initializers

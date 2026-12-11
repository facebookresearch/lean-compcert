-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.x86.Conventions1

namespace CompCert.Tests.Conventions1

open CompCert.Conventions1

private def allXTypes : List AST.xtype := [
  .Xvoid, .Xbool, .Xint8signed, .Xint8unsigned, .Xint16signed,
  .Xint16unsigned, .Xint, .Xlong, .Xfloat, .Xsingle, .Xptr, .Xany32, .Xany64
]

example : allXTypes.map return_value_needs_normalization =
    [false, false, true, true, true, true, false, false, false, false,
      false, false, false] := rfl

example : allXTypes.map parameter_needs_normalization =
    [false, false, false, false, false, false, false, false, false, false,
      false, false, false] := rfl

example (ty : AST.xtype) : parameter_needs_normalization ty = false := by
  rfl

end CompCert.Tests.Conventions1

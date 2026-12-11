-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.backend.CleanupLabels

open CompCert
open CompCert.Linear
open CompCert.CleanupLabels

-- An unreferenced declaration disappears.
example : cleanup_labels [.Llabel 7, .Lreturn] = [.Lreturn] := by rfl

-- A direct branch retains its target, including Lean's extension identifier 0.
example : cleanup_labels [.Llabel 0, .Lgoto 0] = [.Llabel 0, .Lgoto 0] := by rfl

-- Jump-table targets are all retained while unrelated declarations disappear.
example : cleanup_labels
    [.Llabel 3, .Llabel 4, .Ljumptable .AX [4]] =
    [.Llabel 4, .Ljumptable .AX [4]] := by rfl

def main : IO Unit := IO.println "CleanupLabels smoke checks passed"

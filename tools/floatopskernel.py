# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Kernel-checked sample of the float oracle (tools/floatopscheck.sh, second stage).

usage: python3 -I tools/floatopskernel.py ORACLE.txt STEP > sample.lean

Every STEP-th case of each operation of ORACLE.txt (tools/floatops-oracle,
CompCert's extracted Flocq) becomes one element of a list checked by
`decide +kernel`: the Lean kernel evaluates CFloat/CFloat32 through the
logical model of Lean core's Float/Float32 (`Float.Model`, a pure-Lean IEEE
implementation, and the port's bit-level code), not through the runtime's
native floats.  Every operation of the oracle is included (the single/double
conversions are bit-level Lean code since `scm/port-e2e2`; before, they called
`Float.toFloat32`/`Float32.toFloat`, opaque in the logic).

The sample imports the port modules that tools/floatopscheck.lean imports (its
`import CompCert...` lines), so a module move only updates that checker.
"""
import os
import re
import sys
path, step = sys.argv[1], int(sys.argv[2])
ops = {
 'add':('d','d','rd','CompCert.Float.add'), 'sub':('d','d','rd','CompCert.Float.sub'), 'mul':('d','d','rd','CompCert.Float.mul'), 'div':('d','d','rd','CompCert.Float.div'),
 'add32':('s','s','rs','CompCert.Float32.add'), 'sub32':('s','s','rs','CompCert.Float32.sub'), 'mul32':('s','s','rs','CompCert.Float32.mul'), 'div32':('s','s','rs','CompCert.Float32.div'),
 'sqrt':('d',None,'rd','CompCert.Float.sqrt'), 'neg':('d',None,'rd','CompCert.Float.neg'), 'abs':('d',None,'rd','CompCert.Float.abs'),
 'to_int':('d',None,'o32','CompCert.Float.to_int'), 'to_intu':('d',None,'o32','CompCert.Float.to_intu'), 'to_long':('d',None,'o64','CompCert.Float.to_long'), 'to_longu':('d',None,'o64','CompCert.Float.to_longu'),
 'neg32':('s',None,'rs','CompCert.Float32.neg'), 'abs32':('s',None,'rs','CompCert.Float32.abs'),
 'of_int':('i32',None,'rd','CompCert.Float.of_int'), 'of_intu':('i32',None,'rd','CompCert.Float.of_intu'), 'of_long':('i64',None,'rd','CompCert.Float.of_long'), 'of_longu':('i64',None,'rd','CompCert.Float.of_longu'),
 'to_single':('d',None,'rs','CompCert.Float.to_single'), 'of_single':('s',None,'rd','CompCert.Float.of_single'),
 'to_int32':('s',None,'o32','CompCert.Float32.to_int'), 'to_intu32':('s',None,'o32','CompCert.Float32.to_intu'), 'to_long32':('s',None,'o64','CompCert.Float32.to_long'), 'to_longu32':('s',None,'o64','CompCert.Float32.to_longu'),
 'of_intu32':('i32',None,'rs','CompCert.Float32.of_intu'),
 'of_int32':('i32',None,'rs','CompCert.Float32.of_int'), 'of_long32':('i64',None,'rs','CompCert.Float32.of_long'), 'of_longu32':('i64',None,'rs','CompCert.Float32.of_longu'),
}
cases = {}
seen = {}
for line in open(path):
    w = line.split()
    op = w[0]
    if op not in ops: continue
    k = seen.get(op, 0); seen[op] = k + 1
    if k % step: continue
    cases.setdefault(op, []).append(w[1:])
checker = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'floatopscheck.lean')
imports = re.findall(r'^import\s+(CompCert[A-Za-z0-9_.]*)', open(checker).read(), re.M)
if not imports:
    sys.exit(f"floatopskernel: no `import CompCert...` line in {checker}")
print("".join(f"import {m}\n" for m in imports) + "open CompCert\n")
print("private def d (n : Nat) : CFloat := CFloat.ofBits (BitVec.ofNat 64 n)")
print("private def s (n : Nat) : CFloat32 := CFloat32.ofBits (BitVec.ofNat 32 n)")
print("private def i32 (n : Nat) : I32 := BitVec.ofNat 32 n")
print("private def i64 (n : Nat) : I64 := BitVec.ofNat 64 n")
print("private def rd (x : CFloat) : Nat := x.bits.toNat")
print("private def rs (x : CFloat32) : Nat := x.bits.toNat")
print("private def o32 : Option I32 → Nat | none => 2^64 | some n => n.toNat")
print("private def o64 : Option I64 → Nat | none => 2^64 | some n => n.toNat\n")
def num(x): return str(2**64) if x == 'none' else '0x' + x
for op, cs in cases.items():
    a, b, r, f = ops[op]
    if b:
        items = ", ".join(f"({num(c[0])}, {num(c[1])}, {num(c[2])})" for c in cs)
        print(f"-- {op}: {len(cs)} cases\nexample : ([{items}] : List (Nat × Nat × Nat)).all (fun (x, y, e) => {r} ({f} ({a} x) ({b} y)) == e) = true := by decide +kernel\n")
    else:
        items = ", ".join(f"({num(c[0])}, {num(c[1])})" for c in cs)
        print(f"-- {op}: {len(cs)} cases\nexample : ([{items}] : List (Nat × Nat)).all (fun (x, e) => {r} ({f} ({a} x)) == e) = true := by decide +kernel\n")
print("-- total: " + str(sum(len(c) for c in cases.values())) + " cases in " + str(len(cases)) + " operations")

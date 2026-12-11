# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Compare two dumps of tools/declhashes.lean.

usage: python3 -I tools/declhashes-diff.py BASE.tsv NEW.tsv

Prints the constants removed and added, those whose type (statement) hash
changed, and those whose value hash changed with an unchanged type.  Exit
status 1 if the type of a theorem, definition, opaque constant, axiom or
inductive changed (except the equation lemmas that Lean generates for a
definition, `f.eq_1`, `f.eq_def`, whose statement is the definition's body
and changes with it), or if a public (non-private) theorem was removed.
"""
import re
import sys

def load(path):
    table = {}
    for line in open(path):
        module, kind, name, type_hash, value_hash = line.rstrip('\n').split('\t')
        table[name] = (module, kind, type_hash, value_hash)
    return table

base, new = load(sys.argv[1]), load(sys.argv[2])
print(f"constants: base {len(base)}, new {len(new)}")
for title, names in [("removed", sorted(set(base) - set(new))), ("added", sorted(set(new) - set(base)))]:
    print(f"{title} ({len(names)}):")
    for n in names:
        print(f"  {(base.get(n) or new.get(n))[1]} {n}")
types = sorted(n for n in base if n in new and base[n][2] != new[n][2])
values = sorted(n for n in base if n in new and base[n][2] == new[n][2] and base[n][3] != new[n][3])
print(f"type changed ({len(types)}):")
for n in types:
    print(f"  {new[n][1]} {n}")
print(f"value changed, type unchanged ({len(values)}):")
for n in values:
    print(f"  {new[n][1]} {n}")
def generated_equation(name):
    m = re.match(r'(.*)\.(eq_\d+|eq_def)$', name)
    return m is not None and m.group(1) in new and new[m.group(1)][1] == 'def'
bad = [n for n in types if new[n][1] in ('theorem', 'def', 'opaque', 'axiom', 'inductive')
       and not generated_equation(n)]
print("theorem or definition types changed (other than generated equation lemmas):", len(bad))
for n in bad:
    print(f"  {new[n][1]} {n}")
removed_public = [n for n in set(base) - set(new)
                  if base[n][1] == 'theorem' and not n.startswith('_private.')]
print("public theorems removed:", len(removed_public))
for n in sorted(removed_public):
    print(f"  {n}")
sys.exit(1 if bad or removed_public else 0)

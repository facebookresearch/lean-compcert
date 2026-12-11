#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Negative tests of the two s-expression bridges of the Lean chain
# (docs/E2E.md, "Untrusted base"): each tampered input must be refused.
#
#   Csyntax bridge (OCaml export -> Lean Load), checked by x86c:
#     a re-encoding mismatch (number spelled 059)          -> "round trip (Load, Dump) differs"
#   Asm bridge (Lean dump -> OCaml import), checked by asm2s-x86:
#     the Csyntax of another front-end invocation (-DALT)  -> "differs from"
#     a re-export mismatch (number spelled 07)             -> "round trip"
#     an identifier that is not an atom                    -> "not an atom"
#     an unknown instruction                               -> "unknown Asm instruction"
#     a wrong arity                                        -> "expects"
#     the dump of another Csyntax (digest)                 -> "compiled from another Csyntax"
#     CompCert's export instead of an x86c dump            -> "not an x86c dump"
#     -roundtrip without a file                            -> exit 2
#   The AST comparison (tools/asmcompare.lean):
#     a changed immediate                                  -> exit 1, "different"
#     an unknown constructor                               -> exit 2
#     a dump compared with another Csyntax                 -> exit 2, "another Csyntax"
#   and the untampered inputs are accepted (positive controls).
#
#   tools/e2e-bridges.sh
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
x86_ref=${COMPCERT_X86:-$root/.lake/compcert-x86}
export COMPCERT_CONFIG="$x86_ref/compcert.ini"
(cd "$root" && lake build x86c >/dev/null) || exit 2
"$here/lake-build-imports.sh" tools/asmcompare.lean || exit 2
"$here/e2e-exporters.sh" asm2s || exit 2
x86c=$root/.lake/build/bin/x86c
t=$(mktemp -d "${E2E_TMPDIR:-${TMPDIR:-/tmp}}/e2e-bridges.XXXXXX")
trap 'rm -rf "$t"' EXIT
cat > "$t/p.c" <<'C'
#include <stdio.h>
#ifdef ALT
int extra = 3;
#endif
static int helper(int x) { return x * 7 + 1; }
int g = 5;
int main(void) { printf("%d\n", helper(g)); return 0; }
C
F=(-native-calls -fall -stdlib "$x86_ref/runtime")
"$here/csyntax2sexp-x86" "${F[@]}" -o "$t/cs.sexp" "$t/p.c" &&
"$here/csyntax2sexp-x86" "${F[@]}" -DALT -o "$t/cs-alt.sexp" "$t/p.c" &&
"$here/cpass2sexp-x86" -inline-candidates "${F[@]}" -o "$t/inl.sexp" "$t/p.c" &&
"$here/cpass2sexp-x86" -ltl "${F[@]}" -o "$t/ltl.sexp" "$t/p.c" &&
"$here/cpass2sexp-x86" -inline-candidates "${F[@]}" -DALT -o "$t/inl-alt.sexp" "$t/p.c" &&
"$here/cpass2sexp-x86" -ltl "${F[@]}" -DALT -o "$t/ltl-alt.sexp" "$t/p.c" &&
"$here/cpass2sexp-x86" -asm "${F[@]}" -o "$t/ref.asm.sexp" "$t/p.c" || { echo "export failed"; exit 2; }

fails=0
expect() {  # expect NAME PATTERN COMMAND...: the command fails with PATTERN in its output
  local name=$1 pat=$2; shift 2
  if out=$("$@" 2>&1); then echo "FAIL $name: accepted"; fails=$((fails + 1))
  elif printf '%s' "$out" | grep -q -- "$pat"; then echo "ok   $name: refused ($pat)"
  else echo "FAIL $name: refused with an unexpected message: $(printf '%s' "$out" | head -c 200)"; fails=$((fails + 1))
  fi
}
expect_rc() {  # expect_rc NAME CODE PATTERN COMMAND...: exit status CODE, PATTERN in the output
  local name=$1 code=$2 pat=$3; shift 3
  out=$("$@" 2>&1); local rc=$?
  if [ "$rc" -eq "$code" ] && printf '%s' "$out" | grep -q -- "$pat"; then echo "ok   $name: exit $rc ($pat)"
  else echo "FAIL $name: exit $rc, expected $code with '$pat': $(printf '%s' "$out" | head -c 200)"; fails=$((fails + 1))
  fi
}
changed() {  # the tampering must have changed the file
  cmp -s "$1" "$2" && { echo "FAIL tampering had no effect on $2"; fails=$((fails + 1)); }
  return 0
}
accept() {
  local name=$1; shift
  if out=$("$@" 2>&1); then echo "ok   $name: accepted"
  else echo "FAIL $name: $(printf '%s' "$out" | head -c 200)"; fails=$((fails + 1)); fi
}

accept "x86c, untampered Csyntax" "$x86c" "$t/cs.sexp" "$t/inl.sexp" "$t/ltl.sexp" - --asm-out "$t/asm.sexp"
sed -E 's/\(first-unused-ident ([0-9]+)\)/(first-unused-ident 0\1)/' "$t/cs.sexp" > "$t/cs-bad.sexp"
changed "$t/cs.sexp" "$t/cs-bad.sexp"
expect "x86c, Csyntax re-encoding mismatch" "round trip (Load, Dump) differs" \
  "$x86c" "$t/cs-bad.sexp" "$t/inl.sexp" "$t/ltl.sexp" -

A=("$here/asm2s-x86" "${F[@]}")
accept "asm2s, untampered" "${A[@]}" -csyntax "$t/cs.sexp" -lean-asm "$t/asm.sexp" -o "$t/p.s" "$t/p.c"
expect "asm2s, Csyntax of another invocation (-DALT)" "differs from" \
  "${A[@]}" -csyntax "$t/cs-alt.sexp" -lean-asm "$t/asm.sexp" -o "$t/x.s" "$t/p.c"
sed -E '0,/\(imull_ri ([a-z0-9]+) ([0-9]+)\)/s//(imull_ri \1 0\2)/' "$t/asm.sexp" > "$t/a1.sexp"
changed "$t/asm.sexp" "$t/a1.sexp"
expect "asm2s, re-export mismatch (leading zero)" "round trip" \
  "${A[@]}" -csyntax "$t/cs.sexp" -lean-asm "$t/a1.sexp" -o "$t/x.s" "$t/p.c"
sed -E '0,/\(call_s ([0-9]+) /s//(call_s 999999 /' "$t/asm.sexp" > "$t/a2.sexp"
changed "$t/asm.sexp" "$t/a2.sexp"
expect "asm2s, unknown atom" "not an atom" \
  "${A[@]}" -csyntax "$t/cs.sexp" -lean-asm "$t/a2.sexp" -o "$t/x.s" "$t/p.c"
sed -E '0,/ ret([ )])/s// rett\1/' "$t/asm.sexp" > "$t/a3.sexp"
changed "$t/asm.sexp" "$t/a3.sexp"
expect "asm2s, unknown instruction" "unknown Asm instruction" \
  "${A[@]}" -csyntax "$t/cs.sexp" -lean-asm "$t/a3.sexp" -o "$t/x.s" "$t/p.c"
sed -E '0,/\(imull_ri ([a-z0-9]+) ([0-9]+)\)/s//(imull_ri \1)/' "$t/asm.sexp" > "$t/a4.sexp"
changed "$t/asm.sexp" "$t/a4.sexp"
expect "asm2s, wrong arity" "expects" \
  "${A[@]}" -csyntax "$t/cs.sexp" -lean-asm "$t/a4.sexp" -o "$t/x.s" "$t/p.c"
"$x86c" "$t/cs-alt.sexp" "$t/inl-alt.sexp" "$t/ltl-alt.sexp" - --asm-out "$t/asm-alt.sexp" ||
  { echo "FAIL x86c on the -DALT Csyntax"; fails=$((fails + 1)); }
expect "asm2s, dump of another Csyntax (digest)" "compiled from another Csyntax" \
  "${A[@]}" -csyntax "$t/cs.sexp" -lean-asm "$t/asm-alt.sexp" -o "$t/x.s" "$t/p.c"
expect "asm2s, CompCert's export instead of an x86c dump" "not an x86c dump" \
  "${A[@]}" -csyntax "$t/cs.sexp" -lean-asm "$t/ref.asm.sexp" -o "$t/x.s" "$t/p.c"
expect_rc "asm2s -roundtrip without a file" 2 "at least one file" "$here/asm2s-x86" -roundtrip
[ -e "$t/x.s" ] && { echo "FAIL a refused run left an output file"; fails=$((fails + 1)); }

C=(lake env lean --run "$here/asmcompare.lean")
cd "$root" || exit 2
expect_rc "asmcompare, untampered" 0 "identical" "${C[@]}" "$t/ref.asm.sexp" "$t/asm.sexp" "$t/cs.sexp"
sed -E '0,/\(imull_ri ([a-z0-9]+) ([0-9]+)\)/s//(imull_ri \1 9999)/' "$t/asm.sexp" > "$t/c1.sexp"
changed "$t/asm.sexp" "$t/c1.sexp"
expect_rc "asmcompare, changed immediate" 1 "different" "${C[@]}" "$t/ref.asm.sexp" "$t/c1.sexp" "$t/cs.sexp"
expect_rc "asmcompare, unknown constructor" 2 "unknown" "${C[@]}" "$t/ref.asm.sexp" "$t/a3.sexp" "$t/cs.sexp"
expect_rc "asmcompare, dump of another Csyntax" 2 "another Csyntax" "${C[@]}" "$t/ref.asm.sexp" "$t/asm-alt.sexp" "$t/cs.sexp"

if [ "$fails" -eq 0 ]; then echo "e2e-bridges: all checks passed"; else echo "e2e-bridges: $fails failure(s)"; exit 1; fi

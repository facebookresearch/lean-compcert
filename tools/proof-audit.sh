#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Kernel-level audit of the end-to-end x86 correctness theorem.
#
# Output is TSV on stdout so CI can consume it without parsing banners:
#   proof-audit-v1<TAB>check<TAB>status<TAB>detail
# Diagnostics from failed Lean invocations are written to stderr.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")

status=0

emit() {
  local check=$1 result=$2 detail=$3
  detail=${detail//$'\t'/ }
  detail=${detail//$'\n'/ }
  printf 'proof-audit-v1\t%s\t%s\t%s\n' "$check" "$result" "$detail"
}

tmpdir=$(mktemp -d "${TMPDIR:-/tmp}/compcertlean-proof-audit.XXXXXX")
trap 'rm -rf "$tmpdir"' EXIT

# Deliberately match proof-producing syntax, rather than words in comments or
# documentation (for example, prose may legitimately use the verb "admit").
# `bv_decide` and `native_decide` are rejected because they bring the axioms
# `Lean.ofReduceBool`/`Lean.trustCompiler` (the axiom check below would also
# catch them in the audited theorems; this scan covers every module).
# The scan fails closed: a missing `rg` or an `rg` error (exit status 2) is a
# failure, not an empty result.
hole_pattern='\bsorry\b|\bnative_decide\b|\bbv_decide\b|\bLean\.ofReduceBool\b|\bLean\.trustCompiler\b|^[[:space:]]*((private|protected)[[:space:]]+)*axiom\b|(^|[[:space:]·])admit[[:space:]]*(--.*)?$'
holes_rc=0
if command -v rg >/dev/null 2>&1; then
  holes=$(rg -n --glob '*.lean' "$hole_pattern" "$root/CompCert" 2>"$tmpdir/rg.err"); holes_rc=$?
else
  holes=""; holes_rc=127; echo "rg (ripgrep) not found" > "$tmpdir/rg.err"
fi
if [ "$holes_rc" -gt 1 ]; then
  emit source-holes fail "scan failed (rg exit $holes_rc): $(head -c 200 "$tmpdir/rg.err")"
  status=1
elif [ -n "$holes" ]; then
  count=$(printf '%s\n' "$holes" | wc -l | tr -d ' ')
  emit source-holes fail "$count forbidden proof construct(s)"
  printf '%s\n' "$holes" >&2
  status=1
else
  emit source-holes pass 'no sorry/admit/axiom/native_decide/bv_decide'
fi

# What is audited is data (tools/mirror/README.md): modules by key in
# tools/mirror/modules.tsv (audit.build, audit.import, audit.no-hook), the
# `#print axioms` targets and the legacy-hook regex in tools/mirror/proof-audit.tsv,
# the exact signatures in tools/mirror/proof-audit-signatures.lean.in.  A module
# lookup that fails is a failure of the audit.
data="$here/mirror/proof-audit.tsv"
signatures="$here/mirror/proof-audit-signatures.lean.in"
lookup_failed=0
build_modules=$("$here/mirror/modules.sh" module audit.build) || lookup_failed=1
import_modules=$("$here/mirror/modules.sh" module audit.import) || lookup_failed=1
hook_files=$("$here/mirror/modules.sh" path audit.no-hook) || lookup_failed=1
mapfile -t theorems < <(awk -F '\t' '$1 == "axioms" { print $2 }' "$data")
hook_regex=$(awk -F '\t' '$1 == "no-hook" { print $2 }' "$data")
if [ "$lookup_failed" -ne 0 ] || [ ${#theorems[@]} -eq 0 ] || [ -z "$hook_regex" ] || [ ! -f "$signatures" ]; then
  emit audit-data fail 'module lookup failed or audit data missing (tools/mirror/modules.tsv, proof-audit.tsv)'
  status=1
else
  emit audit-data pass "${#theorems[@]} theorems, modules: $(printf '%s ' $import_modules)"
fi

build_log="$tmpdir/build.log"
# shellcheck disable=SC2086
if [ -n "$build_modules" ] && (cd "$root" && lake build $build_modules) >"$build_log" 2>&1; then
  emit csem-to-asm-build pass "$(printf '%s ' $build_modules)"
else
  emit csem-to-asm-build fail "$(printf '%s ' $build_modules)"
  tail -80 "$build_log" >&2
  status=1
fi

# Parameters of Prop type do not appear in `#print axioms`.  Reject the former
# assembly-correctness hook at the source level as well, then elaborate exact
# hook-free signatures below.
legacy_hooks=""
hook_rc=0
for f in $hook_files; do
  out=$(rg -n -- "$hook_regex" "$root/$f" 2>&1); rc=$?
  [ $rc -eq 0 ] && legacy_hooks+="$out"$'\n'
  [ $rc -gt 1 ] && hook_rc=$rc
done
if [ -z "$hook_files" ] || [ "$hook_rc" -ne 0 ]; then
  emit hook-free-signature fail "scan failed (files: ${hook_files:-none}, rg exit $hook_rc)"
  status=1
elif [ -n "$legacy_hooks" ]; then
  emit hook-free-signature fail 'legacy Asmgen correctness parameter remains'
  printf '%s\n' "$legacy_hooks" >&2
  status=1
else
  emit hook-free-signature pass 'no Asmgen correctness parameter'
fi

audit_source="$tmpdir/ProofAudit.lean"
{
  for m in $import_modules; do printf 'import %s\n' "$m"; done
  echo
  cat "$signatures"
  for theorem in "${theorems[@]}"; do
    printf '#print axioms %s\n' "$theorem"
  done
} >"$audit_source"

# Lean wraps a long `#print axioms` result over several lines
# ("depends on axioms: [propext,\n Classical.choice,\n Quot.sound]"): the whole
# bracketed list is parsed, whatever its line breaks.
axiom_log="$tmpdir/axioms.log"
if (cd "$root" && lake env lean "$audit_source") >"$axiom_log" 2>&1; then
  rows=0
  while IFS=$'\t' read -r theorem result detail; do
    rows=$((rows + 1))
    emit "axioms:$theorem" "$result" "$detail"
    [ "$result" = pass ] || status=1
  done < <(python3 -I - "$axiom_log" "${theorems[@]}" <<'PY'
import re, sys
log = open(sys.argv[1], encoding="utf-8", errors="replace").read()
whitelist = {"propext", "Classical.choice", "Quot.sound"}
for thm in sys.argv[2:]:
    q = re.escape(thm)
    found = re.findall(r"'" + q + r"' depends on axioms: \[([^\]]*)\]", log)
    none = re.search(r"'" + q + r"' does not depend on any axioms", log)
    if len(found) == 1 and not none:
        axioms = [a.strip() for a in found[0].split(",") if a.strip()]
        bad = [a for a in axioms if a not in whitelist]
        if bad:
            print(f"{thm}\tfail\tunexpected: {' '.join(bad)}")
        else:
            print(f"{thm}\tpass\t[{', '.join(axioms)}]")
    elif none and not found:
        print(f"{thm}\tpass\tnone")
    else:
        print(f"{thm}\tfail\tmissing or ambiguous #print axioms result")
PY
  )
  if [ "$rows" -ne ${#theorems[@]} ]; then
    emit axioms-check fail "parsed $rows results for ${#theorems[@]} theorems"
    status=1
  fi
else
  emit axioms-check fail 'Lean could not elaborate the audit module'
  cat "$axiom_log" >&2
  status=1
fi

if [ "$status" -eq 0 ]; then
  emit overall pass 'proof audit passed'
else
  emit overall fail 'proof audit failed'
fi
exit "$status"

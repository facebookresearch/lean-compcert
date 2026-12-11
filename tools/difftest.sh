#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Differential test: run every C file through CompCert's own interpreter
# (`ccomp -interp`, the oracle) and through the Lean port, and compare
#   * the exit status,
#   * what the program printed,
#   * the diagnostics ccomp prints itself (observable events, "program
#     terminated", and the undefined-behaviour report), modulo whitespace,
#   * the whole sequence of reduction rules,
#   * and, when tools/ccomp-canon is built, the **whole -trace output, byte
#     for byte** -- every pretty-printed intermediate state, not just the rule
#     names.  See tools/build-oracle.sh for why that needs its own oracle.
#
#   ./tools/difftest.sh [files...]      (default: tests/c/*.c)
#
# A file whose output differs is a FAILURE unless the interpreter itself
# recognised, from the state it was in, a **registered class of divergence**
# and predicted exactly how the two outputs would differ; the prediction is
# then checked here.  See tests/divergent/README.md.  Set DIFFTEST_FRONTEND=0
# to skip the front-end acceptance check on the corpus directories.
# Set STRICT=1 to require the canonical-trace oracle even when FAST=1 skips
# actually running the expensive byte-for-byte trace comparison.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
source "$here/compcert-env.sh"
export COMPCERT_CONFIG="$COMPCERT/compcert.ini"

CCOMP="$COMPCERT/ccomp"
EXPORT="${DIFFTEST_EXPORT:-$COMPCERT_CSYNTAX_EXPORT}"
# DIFFTEST_LEAN exists so that the harness itself can be tested with a stub
LEAN="${DIFFTEST_LEAN:-$root/.lake/build/bin/interp}"
# The canonical-trace oracle is optional: without it the full-trace comparison
# is skipped (loudly), and everything else is unchanged.
CANON="${DIFFTEST_CANON:-$COMPCERT_CANON}"
[ "${STRICT:-0}" != 1 ] || [ -x "$CANON" ] || {
  echo "missing canonical-trace oracle $CANON (STRICT=1; run tools/build-oracle.sh)"
  exit 1
}
# FAST=1 drops the byte-for-byte canonical-trace comparison, which is where all
# the time goes.  Every semantic check stays: exit code, program output,
# diagnostics and the full sequence of reduction rules.
[ "${FAST:-0}" = 1 ] && CANON=/nonexistent
# Traces longer than this are not compared in full; `queens.c` alone is over
# seven million lines.  Every skip is listed in the summary.
TRACE_MAX="${DIFFTEST_TRACE_MAX:-1000000}"

for t in "$CCOMP" "$EXPORT" "$LEAN"; do
  [ -x "$t" ] || { echo "missing $t"; exit 1; }
done

# ---------------------------------------------------------------- views ----
# What the program itself printed.  In `-quiet` mode the only thing the
# interpreter adds is the undefined-behaviour report, which `do_step` prints
# unconditionally and which is compared separately; it comes last, so stop
# there.  Blank lines immediately before it are OCaml's `Format` opening a box
# past `max_indent`, not program output.
program_output() {
  awk '
    /^$/ { pending++; next }
    { if (match($0, /(Time [0-9]+: |Stuck state: |Stuck subexpression: |ERROR: )/)) {
        pre = substr($0, 1, RSTART - 1)
        if (pre != "") { while (pending-- > 0) print ""; printf "%s", pre }
        exit
      }
      while (pending-- > 0) print ""
      pending = 0
      print
    }' "$1"
}

# The interpreter's own diagnostics.  CompCert prints them through `Format`,
# which wraps them at the margin and indents the continuation lines, so glue
# those back on and squeeze whitespace before comparing (see the header of
# CompCert/lean/exec/PrintCsyntax.lean).
diagnostics() {
  awk '
    function flush() { if (indiag) { print buf; buf = ""; indiag = 0 } }
    { mark = match($0, /(Time [0-9]+: (observable event|program terminated)|Stuck state:|Stuck subexpression:|ERROR: )/)
      # a wrapped continuation line, unless it starts a diagnostic of its own
      # (the program may well have printed spaces just before the banner)
      if (indiag && !mark && $0 ~ /^[ \t]/) {
        s = $0; sub(/^[ \t]+/, "", s); buf = buf " " s; next
      }
      flush()
      if (mark) { buf = substr($0, RSTART); indiag = 1 }
    }
    END { flush() }' "$1" | tr -s ' \t' ' '
}

# Program output and diagnostics together, in order: program lines exactly as
# they are, diagnostics re-joined and whitespace-squeezed.  Used to check a
# divergence prediction, which is about where text appears relative to the
# diagnostics.
full_view() {
  awk '
    function flush() { if (indiag) { gsub(/[ \t]+/, " ", buf); print buf; buf = ""; indiag = 0 } }
    /^$/ { if (!indiag) pending++; next }
    { mark = match($0, /(Time [0-9]+: (observable event|program terminated)|Stuck state:|Stuck subexpression:|ERROR: )/)
      if (indiag && !mark && $0 ~ /^[ \t]/) {
        s = $0; sub(/^[ \t]+/, "", s); buf = buf " " s; next
      }
      flush()
      if (mark) {
        pre = substr($0, 1, RSTART - 1)
        if (pre != "") { while (pending-- > 0) print ""; pending = 0; print pre }
        pending = 0                      # a blank line before a box is Format, not output
        buf = substr($0, RSTART); indiag = 1
      } else {
        while (pending-- > 0) print ""
        pending = 0
        print
      }
    }
    END { flush() }' "$1"
}

# ------------------------------------------------------------- registry ----
# One detector per registered class.  `divergence_expected` rebuilds, from
# *our* output and the interpreter's prediction, the output the oracle must
# have produced.  Returns non-zero if the class is not registered.
divergence_expected() {   # $1=our stdout  $2=our stderr  $3=destination
  local class predicted marks raw
  class=$(sed -n 's/^DIVERGENCE-CLASS //p' "$2" | head -1)
  case "$class" in
    unrepresentable-external-arg)
      raw=$(sed -n 's/^DIVERGENCE-PREDICTED-OUTPUT //p' "$2" | head -1)
      raw=${raw#\"}; raw=${raw%\"}
      predicted=$(printf '%b|' "$raw"); predicted=${predicted%|}
      marks=$(sed -n 's/^DIVERGENCE-PREDICTED-BEFORE //p' "$2" | head -1)
      # `ccomp`'s side-effecting oracle prints the text once as `do_step`
      # enumerates the reducts, and once more when `diagnose_stuck_expr`
      # re-runs `step_expr` on the offending subexpression.
      T="$predicted" MARKS="$marks" awk '
        BEGIN {
          t = ENVIRON["T"]; n = split(ENVIRON["MARKS"], m, " ")
          for (i = 1; i <= n; i++) {
            if (m[i] == "stuck-state") re[i] = "Stuck state:"
            else if (m[i] == "stuck-subexpression") re[i] = "Stuck subexpression:"
            else re[i] = "\001unknown-marker"
          }
        }
        { for (i = 1; i <= n; i++)
            if (!used[i] && index($0, re[i]) > 0) { printf "%s", t; used[i] = 1; break }
          print }' "$1" > "$3"
      DIVG_CLASS="$class"
      return 0;;
    "") return 1;;
    *) DIVG_CLASS="$class"; return 2;;   # a class name this harness does not know
  esac
}

files=("$@")
[ ${#files[@]} -eq 0 ] && files=("$root"/tests/c/*.c)

tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
pass=0; divg=0; fail=0
canon_checked=0; canon_skipped=0; canon_skips=""
canon_masked=0; canon_masks=""

# The set of C the front end accepts is the set of C this toolchain can reason
# about, so check it first, once per corpus directory.
if [ "${DIFFTEST_FRONTEND:-1}" = 1 ]; then
  for d in $(printf '%s\n' "${files[@]}" | xargs -n1 dirname | sort -u); do
    "$here/frontend-check.sh" "$d" || fail=$((fail+1))
  done
fi

for src in "${files[@]}"; do
  name=$(basename "$src")
  corpus=$(basename "$(dirname "$src")")
  canon_ran=0

  # --- oracle -------------------------------------------------------------
  "$CCOMP" -interp -quiet "$src" >"$tmp/ref.out" 2>"$tmp/ref.err"; ref_code=$?
  "$CCOMP" -interp -trace "$src" >"$tmp/ref.trace" 2>/dev/null
  program_output "$tmp/ref.out" > "$tmp/ref.prog"
  diagnostics "$tmp/ref.trace" > "$tmp/ref.diag"
  sed -n 's/^--\[\(.*\)\]-->$/\1/p' "$tmp/ref.trace" > "$tmp/ref.rules"

  # --- port ---------------------------------------------------------------
  if ! "$EXPORT" -o "$tmp/p.sexp" "$src" 2>"$tmp/exp.err"; then
    echo "FAIL $name: export failed"; sed 's/^/      /' "$tmp/exp.err"; fail=$((fail+1)); continue
  fi
  "$LEAN" -quiet -divergence-report "$tmp/p.sexp" >"$tmp/new.out" 2>"$tmp/new.err"; new_code=$?
  "$LEAN" -trace "$tmp/p.sexp" >"$tmp/new.trace" 2>/dev/null
  program_output "$tmp/new.out" > "$tmp/new.prog"
  diagnostics "$tmp/new.trace" > "$tmp/new.diag"
  sed -n 's/^--\[\(.*\)\]-->$/\1/p' "$tmp/new.trace" > "$tmp/new.rules"

  # --- compare ------------------------------------------------------------
  why=""
  [ "$ref_code" != "$new_code" ] && why="exit $ref_code vs $new_code"
  same_stdout=1
  diff -q "$tmp/ref.prog" "$tmp/new.prog" >/dev/null || same_stdout=0
  if [ "$same_stdout" = 0 ]; then
    why="${why:+$why; }stdout differs ($(diff "$tmp/ref.prog" "$tmp/new.prog" | head -4 | tr '\n' ' '))"
  fi
  if ! diff -q "$tmp/ref.diag" "$tmp/new.diag" >/dev/null; then
    why="${why:+$why; }diagnostics differ ($(diff "$tmp/ref.diag" "$tmp/new.diag" | head -4 | tr '\n' ' '))"
  fi
  if ! diff -q "$tmp/ref.rules" "$tmp/new.rules" >/dev/null; then
    nref=$(wc -l < "$tmp/ref.rules"); nnew=$(wc -l < "$tmp/new.rules")
    first=$(diff "$tmp/ref.rules" "$tmp/new.rules" | head -4 | tr '\n' ' ')
    why="${why:+$why; }rules differ ($nref vs $nnew steps): $first"
  fi

  # --- the whole trace, byte for byte, against the canonical oracle --------
  # The stock oracle wraps at 78 columns and, past `pp_set_max_boxes 10`,
  # prints `.` instead of the box -- so its trace is lossy, and only the rule
  # names are worth comparing.  `ccomp-canon` lifts the margin and the box
  # limit, and then every pretty-printed state is comparable: this is what
  # catches a wrong intermediate value that never reaches stdout.
  if [ -x "$CANON" ]; then
    reflines=$(wc -l < "$tmp/ref.trace")
    if [ "$reflines" -le "$TRACE_MAX" ]; then
      "$CANON" -interp -canonical-trace "$src" >"$tmp/ref.canon" 2>/dev/null
      "$LEAN" -canonical-trace "$tmp/p.sexp" >"$tmp/new.canon" 2>/dev/null
      if ! diff -q "$tmp/ref.canon" "$tmp/new.canon" >/dev/null; then
        ndiff=$(diff "$tmp/ref.canon" "$tmp/new.canon" | grep -c '^[<>]')
        first=$(diff "$tmp/ref.canon" "$tmp/new.canon" | head -4 | tr '\n' ' ')
        why="${why:+$why; }canonical trace differs ($ndiff lines): $first"
      fi
      canon_checked=$((canon_checked+1)); canon_ran=1
    else
      canon_skipped=$((canon_skipped+1)); canon_skips="$canon_skips $name:${reflines}L"
    fi
  fi

  # --- a difference: is it a registered class, and is the prediction right? -
  if [ -n "$why" ]; then
    DIVG_CLASS=""
    divergence_expected "$tmp/new.out" "$tmp/new.err" "$tmp/new.rebuilt"; rc=$?
    if [ $rc -eq 0 ]; then
      full_view "$tmp/ref.out" > "$tmp/ref.full"
      full_view "$tmp/new.rebuilt" > "$tmp/new.full"
      if diff -q "$tmp/ref.full" "$tmp/new.full" >/dev/null && [ "$ref_code" = "$new_code" ]; then
        printf 'divg %-22s [%s]\n' "$name" "$DIVG_CLASS"
        # A registered divergence is accepted on the strength of the
        # reconstructed `-quiet` view, so whatever the trace comparison found
        # was absorbed: do not claim it as a byte-for-byte match.
        if [ "$canon_ran" = 1 ]; then
          canon_checked=$((canon_checked-1)); canon_masked=$((canon_masked+1))
          canon_masks="$canon_masks $name"
        fi
        divg=$((divg+1)); continue
      fi
      printf 'FAIL %-22s divergence class %s predicted the wrong output\n' "$name" "$DIVG_CLASS"
      echo "     --- oracle, reconstructed from ours + the prediction (left) vs actual (right)"
      diff "$tmp/new.full" "$tmp/ref.full" | sed 's/^/     /' | head -20
      fail=$((fail+1)); continue
    elif [ $rc -eq 2 ]; then
      printf 'FAIL %-22s unregistered divergence class "%s"\n' "$name" "$DIVG_CLASS"
      fail=$((fail+1)); continue
    fi
    printf 'FAIL %-22s %s\n' "$name" "$why"
    fail=$((fail+1)); continue
  fi

  # --- no difference: for a corpus of known divergences, that is stale ------
  if [ "$corpus" = divergent ]; then
    printf 'FAIL %-22s STALE: registered as divergent, but the two now agree exactly.\n' "$name"
    echo "     A divergence that quietly disappears means the detector broke; either the"
    echo "     port improved (move the file out of tests/divergent/ and update its README)"
    echo "     or the harness stopped looking."
    fail=$((fail+1)); continue
  fi

  n=$(wc -l < "$tmp/ref.rules")
  printf 'ok   %-22s exit %-4s %s steps\n' "$name" "$ref_code" "$n"
  pass=$((pass+1))
done

if [ -x "$CANON" ]; then
  echo "canonical trace: $canon_checked compared byte for byte, $canon_skipped skipped (> $TRACE_MAX lines), $canon_masked absorbed by a registered divergence"
  [ -n "$canon_skips" ] && echo "  skipped:$canon_skips"
  [ -n "$canon_masks" ] && echo "  absorbed:$canon_masks"
else
  echo "canonical trace: NOT COMPARED -- $CANON missing (run tools/build-oracle.sh)"
fi
echo "----"
echo "$pass passed, $divg known divergences, $fail failed"
[ "$fail" -eq 0 ]

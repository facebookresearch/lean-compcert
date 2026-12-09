#!/bin/bash
# Everything, in one command.
#
#   ./tools/testall.sh            everything, including byte-for-byte traces
#   FAST=1 ./tools/testall.sh     skip the trace comparisons (about 20x faster)
#   STRICT=1 ./tools/testall.sh   require every external corpus and oracle
#
# FAST keeps every semantic check -- exit code, program output, diagnostics and
# the full sequence of reduction rules -- and drops only the byte-for-byte
# comparison of the pretty-printed state at each step, which is what costs the
# time: about twenty million oracle lines across the corpora.
#
#   1. tests/c          the interpreter corpus            (must all pass)
#   2. tests/algo       real algorithms, long runs        (must all pass)
#   3. tests/divergent  the registered divergence classes (must all *diverge*:
#                       a file that starts passing means a detector broke)
#   4. tests/pulse      the Infer/Pulse corpus, round-tripped through the
#                       loader (only one of those files has a `main`)
#   5. CompCert's own regression suite, read in place from $COMPCERT_TESTS,
#      over the tests CompCert itself marks as interpretable
#   6. the Clight AST check: our SimplExpr + SimplLocals against the reference
#      front end's, over every C file all of the above corpora contain, plus
#      $COMPCERT_TESTS/c.  No execution, so it needs neither a `main` nor FAST.
#   7. the low-level AST check: our Cshmgen, Cminorgen, Selection and RTLgen
#      against CompCert's Csharpminor, Cminor, CminorSel and RTL, over the same
#      corpora and explicit rejection manifests.
#   8. exactInverse: exhaustive accepted binary32/binary64 divisors crossed
#      with boundary and deterministic numerator samples, bit-for-bit against
#      CompCert's Flocq implementation.
#   9. IEEE comparison on signed zeroes, subnormals, infinities, NaNs and
#      normal values, bit-for-bit against CompCert's Flocq implementation.
#  10. when installed, the native x86-64 oracle over tests/c and tests/algo:
#      the configured front end is compared through Cminor, Lean Selection is
#      compared structurally with CompCert's CminorSel, then the RTL passes,
#      validated register allocation, Linearize, CleanupLabels, Debugvar
#      (under `-g`), Stacking and Asmgen are checked.
#  11. certificate-driven native compilation: Csyntax plus CompCert's
#      inlining/allocation certificates is compiled all the way to Asm by Lean,
#      linked, executed, and compared with the CompCert-produced executable.
#  12. e2e (tools/e2e.sh, docs/E2E.md): interp and native modes, Asm ASTs
#      compared without printer (--identical-ast), the port's Asm printed by
#      the Lean printer and by CompCert's own OCaml printer (asm2s-x86), the
#      .s byte-identical to ccomp -S in native mode; negative tests of the
#      s-expression bridges (tools/e2e-bridges.sh).
#  13. floatops: every float operation of the port, including those computed
#      through Lean's native floats, bit-for-bit against CompCert's Flocq on
#      about 595,000 edge and random cases (tools/floatopscheck.sh).
#
# Each corpus is preceded by the front-end acceptance check, which fails on any
# rejection that is not in that corpus's frontend-rejected.tsv.  The exit code
# is non-zero if anything hard-failed.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
source "$here/compcert-env.sh"

hr() { printf '%s\n' "════════════════════════════════════════════════════════════════════════════"; }
banner() { hr; echo "  $*"; hr; }

status=0
declare -a summary=()

# Developer machines may intentionally run with only the in-tree corpora.  CI
# and release checks should use STRICT=1 so a missing external dependency is a
# failure rather than a smaller, superficially green test run.  FAST remains
# orthogonal: it may skip expensive trace comparisons, but strict mode still
# verifies that the canonical oracle is installed and executable.
if [ "${STRICT:-0}" = 1 ]; then
  missing=()
  [ -d "$COMPCERT_TESTS/regression" ] || missing+=("$COMPCERT_TESTS/regression")
  [ -d "$COMPCERT_TESTS/c" ] || missing+=("$COMPCERT_TESTS/c")
  [ -x "$here/ccomp-canon-x86" ] || missing+=("$here/ccomp-canon-x86")
  [ -x "$here/csyntax2sexp-x86" ] || missing+=("$here/csyntax2sexp-x86")
  [ -x "$here/cpass2sexp-x86" ] || missing+=("$here/cpass2sexp-x86")
  if [ ${#missing[@]} -gt 0 ]; then
    echo "STRICT=1 requires the complete external test setup; missing:"
    printf '  %s\n' "${missing[@]}"
    echo "Install CompCert-small-tests under \$COMPCERT/test (or set COMPCERT_TESTS)"
    echo "and run tools/build-oracle.sh to build the canonical-trace oracle."
    exit 1
  fi
fi

# CompCert's own regression suite, read in place from $COMPCERT_TESTS.  It is a
# separate repository with its own licence, so it is not vendored here; when it
# is absent the corpus is skipped, and said so.
run_ccregression() {
  local out
  out=$("$here/ccregression.sh" 2>&1); local rc=$?
  printf '%s\n' "$out"
  if [ $rc -eq 2 ]; then
    summary+=("$(printf '%-16s %s' "compcert-tests" "SKIPPED (suite not available)")")
  else
    [ $rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "compcert-tests" \
      "$(printf '%s' "$out" | sed -n 's/^  behaviour   //p') , $(printf '%s' "$out" | sed -n 's/^  front end   //p')")")
  fi
}

# Every module under CompCert/ must be reachable from CompCert.lean.
# An active module that is not reachable is never rebuilt by `lake build`, so
# its .olean can silently exercise stale code.  The root module and the
# excluded modules (`.*` = every module below a prefix) are the keys
# reach.root and reach.exclude of tools/mirror/modules.tsv (reach.exclude is
# optional; it has no row since the AArch64 removal).
check_reachable() {
  banner "Module reachability (no module left out of \`lake build\`)"
  local -A seen=()
  local reach_root excludes m f imp x skip
  excludes=""
  reach_root=$("$here/mirror/modules.sh" module reach.root) &&
    { ! grep -q $'^reach.exclude\t' "$here/mirror/modules.tsv" ||
      excludes=$("$here/mirror/modules.sh" pattern reach.exclude); } || {
    echo "  module lookup failed (tools/mirror/modules.tsv)"; status=1
    summary+=("$(printf '%-16s %s' "reachability" "module lookup failed")"); return; }
  local queue=("$reach_root")
  seen[$reach_root]=1
  while [ ${#queue[@]} -gt 0 ]; do
    m="${queue[0]}"; queue=("${queue[@]:1}")
    f="$root/${m//.//}.lean"
    [ -f "$f" ] || continue
    while read -r imp; do
      [ -n "$imp" ] || continue
      if [ -z "${seen[$imp]+x}" ]; then seen[$imp]=1; queue+=("$imp"); fi
    done < <(sed -n -E 's/^[[:space:]]*((public|private|meta)[[:space:]]+)*import[[:space:]]+(runtime[[:space:]]+)?(CompCert[A-Za-z0-9_.]*).*/\4/p' "$f")
  done
  local orphans=()
  while read -r f; do
    m=$(printf '%s' "${f#"$root/"}" | sed 's/\.lean$//; s|/|.|g')
    skip=false
    for x in $excludes; do
      case "$x" in
        *.\*) [[ "$m" == "${x%\*}"* ]] && skip=true ;;
        *) [ "$m" = "$x" ] && skip=true ;;
      esac
    done
    $skip && continue
    [ -z "${seen[$m]+x}" ] && orphans+=("$m")
  done < <(find "$root/CompCert" -name '*.lean' -not -name '_*.lean' | sort)
  if [ ${#orphans[@]} -gt 0 ]; then
    echo "  NOT REACHABLE from CompCert.lean, so never rebuilt by \`lake build\`:"
    printf '    %s\n' "${orphans[@]}"
    echo "  Add an import to CompCert.lean (see the note there)."
    status=1
    summary+=("$(printf '%-16s %s' "reachability" "${#orphans[@]} orphan module(s)")")
  else
    echo "  all $(( ${#seen[@]} )) modules under CompCert/ are imported by CompCert.lean"
    summary+=("$(printf '%-16s %s' "reachability" "all modules reachable")")
  fi
}

check_reachable
echo

# ONLY=<space-separated list> restricts the run to those corpora, for a tight
# edit-test loop: ONLY="tests/c" FAST=1 ./tools/testall.sh takes seconds.
want() { [ -z "${ONLY:-}" ] || printf '%s\n' ${ONLY} | grep -qx "$1"; }

if want proof-audit; then
  banner "Kernel proof audit  (Csem to x86-64 Asm)"
  proof_out=$("$here/proof-audit.sh" 2>&1); proof_rc=$?
  printf '%s\n' "$proof_out"
  [ $proof_rc -ne 0 ] && status=1
  proof_result=$(printf '%s\n' "$proof_out" |
    awk -F '\t' '$1 == "proof-audit-v1" && $2 == "overall" { print $3 ": " $4 }')
  [ -n "$proof_result" ] || proof_result="malformed audit output"
  summary+=("$(printf '%-16s %s' "proof-audit" "$proof_result")")
else
  summary+=("$(printf '%-16s %s' "proof-audit" "skipped (ONLY)")")
fi

echo

run_corpus() {   # $1=label  $2=dir  $3=expected outcome: pass|diverge
  want "$2" || { summary+=("$(printf '%-16s %s' "$2" "skipped (ONLY)")"); return; }
  banner "$1  ($2)"
  local out rc
  out=$("$here/difftest.sh" "$root/$2"/*.c 2>&1); rc=$?
  printf '%s\n' "$out"
  local line
  line=$(printf '%s\n' "$out" | tail -1)
  [ $rc -ne 0 ] && status=1
  summary+=("$(printf '%-16s %s' "$2" "$line")")
}

run_corpus "Interpreter corpus"  "tests/c"          pass
echo
run_corpus "Algorithms"          "tests/algo"       pass
echo
run_corpus "Known divergences"   "tests/divergent"  diverge
echo

if want tests/pulse; then
  banner "Infer/Pulse corpus (tests/pulse)"
  pulse_out=$("$here/pulsetest.sh" 2>&1); pulse_rc=$?
  printf '%s\n' "$pulse_out"
  [ $pulse_rc -ne 0 ] && status=1
  summary+=("$(printf '%-16s %s' "tests/pulse" "$(printf '%s\n' "$pulse_out" | tail -1)")")
else summary+=("$(printf '%-16s %s' "tests/pulse" "skipped (ONLY)")"); fi

echo
if want compcert-tests; then run_ccregression
else summary+=("$(printf '%-16s %s' "compcert-tests" "skipped (ONLY)")"); fi

echo
# The Clight AST check.  It is not tied to a single corpus -- it applies to
# every C file the front end accepts -- so ONLY selects which corpora it looks
# at rather than whether it runs at all.  FAST does not skip it: there is no
# execution here, only two compiler passes and a tree comparison.
cl_args=()
if [ -z "${ONLY:-}" ]; then :
else
  for c in ${ONLY}; do
    case "$c" in
      tests/c|tests/algo|tests/divergent|tests/pulse) cl_args+=("$c" tests/clight);;
      compcert-tests) cl_args+=(compcert-regression compcert-c);;
      clight) cl_args=();  break;;
    esac
  done
fi
if [ -n "${ONLY:-}" ] && [ ${#cl_args[@]} -eq 0 ] && ! printf '%s\n' ${ONLY} | grep -qx clight
then
  summary+=("$(printf '%-16s %s' "clight" "skipped (ONLY)")")
else
  banner "Clight AST check  (SimplExpr + SimplLocals vs the reference front end)"
  cl_out=$("$here/clightcheck.sh" ${cl_args[@]+"${cl_args[@]}"} 2>&1); cl_rc=$?
  printf '%s\n' "$cl_out"
  [ $cl_rc -ne 0 ] && status=1
  summary+=("$(printf '%-16s %s' "clight" \
    "$(printf '%s\n' "$cl_out" | sed -n 's/^  TOTAL //p')")")
fi

echo
# The Csharpminor/Cminor structural check follows exactly the same corpus
# selection as the Clight check.  FAST does not skip it: this is an AST
# comparison, not the expensive byte-for-byte execution trace comparison.
low_args=()
if [ -z "${ONLY:-}" ]; then :
else
  for c in ${ONLY}; do
    case "$c" in
      tests/c|tests/algo|tests/divergent|tests/pulse) low_args+=("$c");;
      compcert-tests) low_args+=(compcert-regression compcert-c);;
      lowlevel) low_args=(); break;;
    esac
  done
fi
if [ -n "${ONLY:-}" ] && [ ${#low_args[@]} -eq 0 ] && ! printf '%s\n' ${ONLY} | grep -qx lowlevel
then
  summary+=("$(printf '%-16s %s' "lowlevel" "skipped (ONLY)")")
else
  banner "Low-level AST check  (Cshmgen + Cminorgen vs the reference)"
  low_out=$("$here/lowlevelcheck.sh" ${low_args[@]+"${low_args[@]}"} 2>&1); low_rc=$?
  printf '%s\n' "$low_out"
  [ $low_rc -ne 0 ] && status=1
  summary+=("$(printf '%-16s %s' "lowlevel" \
    "$(printf '%s\n' "$low_out" | sed -n 's/^  TOTAL //p')")")
fi

echo
if want x86; then
  matrix_out=$("$here/x86-pipeline-matrix.sh" 2>&1); matrix_rc=$?
  printf '%s\n' "$matrix_out"
  [ $matrix_rc -ne 0 ] && status=1
  summary+=("$(printf '%-16s %s' "x86-matrix" \
    "$(printf '%s\n' "$matrix_out" | tail -1)")")
  banner "Native x86-64 front-end and selected-operator oracles"
  if [ -x "$here/csyntax2sexp-x86" ] && [ -x "$here/cpass2sexp-x86" ] && \
     [ -f "$root/.lake/compcert-x86/compcert.ini" ]; then
    x86_front_out=$("$here/x86frontendcheck.sh" 2>&1); x86_front_rc=$?
    printf '%s\n' "$x86_front_out"
    [ $x86_front_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-front" \
      "$(printf '%s\n' "$x86_front_out" | tail -1)")")
    x86_sel_out=$("$here/x86selectioncheck.sh" 2>&1); x86_sel_rc=$?
    printf '%s\n' "$x86_sel_out"
    [ $x86_sel_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-selection" \
      "$(printf '%s\n' "$x86_sel_out" | tail -1)")")
    x86_tail_out=$("$here/rtltailcallcheck.sh" 2>&1); x86_tail_rc=$?
    printf '%s\n' "$x86_tail_out"
    [ $x86_tail_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-tailcall" \
      "$(printf '%s\n' "$x86_tail_out" | tail -1)")")
    x86_inline_out=$("$here/rtl-inlining-oracle.sh" 2>&1); x86_inline_rc=$?
    printf '%s\n' "$x86_inline_out"
    [ $x86_inline_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-inlining" \
      "$(printf '%s\n' "$x86_inline_out" | tail -1)")")
    x86_tunnel_out=$("$here/ltl-tunneling-oracle.sh" 2>&1); x86_tunnel_rc=$?
    printf '%s\n' "$x86_tunnel_out"
    [ $x86_tunnel_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-tunneling" \
      "$(printf '%s\n' "$x86_tunnel_out" | tail -1)")")
    x86_ren_out=$("$here/rtlrenumbercheck.sh" 2>&1); x86_ren_rc=$?
    printf '%s\n' "$x86_ren_out"
    [ $x86_ren_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-renumber" \
      "$(printf '%s\n' "$x86_ren_out" | tail -1)")")
    x86_cp_out=$("$here/rtlconstpropcheck.sh" 2>&1); x86_cp_rc=$?
    printf '%s\n' "$x86_cp_out"
    [ $x86_cp_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-constprop" \
      "$(printf '%s\n' "$x86_cp_out" | tail -1)")")
    x86_ren2_out=$("$here/rtlrenumber2check.sh" 2>&1); x86_ren2_rc=$?
    printf '%s\n' "$x86_ren2_out"
    [ $x86_ren2_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-renumber2" \
      "$(printf '%s\n' "$x86_ren2_out" | tail -1)")")
    x86_cse_out=$("$here/rtlcsecheck.sh" 2>&1); x86_cse_rc=$?
    printf '%s\n' "$x86_cse_out"
    [ $x86_cse_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-cse" \
      "$(printf '%s\n' "$x86_cse_out" | tail -1)")")
    x86_dead_out=$("$here/rtldeadcodecheck.sh" 2>&1); x86_dead_rc=$?
    printf '%s\n' "$x86_dead_out"
    [ $x86_dead_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-deadcode" \
      "$(printf '%s\n' "$x86_dead_out" | tail -1)")")
    x86_ug_out=$("$here/rtlunusedglobcheck.sh" 2>&1); x86_ug_rc=$?
    printf '%s\n' "$x86_ug_out"
    [ $x86_ug_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-unusedglob" \
      "$(printf '%s\n' "$x86_ug_out" | tail -1)")")
    x86_alloc_out=$("$here/allocationcheck.sh" 2>&1); x86_alloc_rc=$?
    printf '%s\n' "$x86_alloc_out"
    [ $x86_alloc_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-allocation" \
      "$(printf '%s\n' "$x86_alloc_out" | tail -1)")")
    x86_linearize_out=$("$here/linearizecheck.sh" 2>&1); x86_linearize_rc=$?
    printf '%s\n' "$x86_linearize_out"
    [ $x86_linearize_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-linearize" \
      "$(printf '%s\n' "$x86_linearize_out" | tail -1)")")
    x86_cleanup_out=$("$here/cleanuplabelscheck.sh" 2>&1); x86_cleanup_rc=$?
    printf '%s\n' "$x86_cleanup_out"
    [ $x86_cleanup_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-cleanup" \
      "$(printf '%s\n' "$x86_cleanup_out" | tail -1)")")
    x86_debug_out=$("$here/debugvarcheck.sh" 2>&1); x86_debug_rc=$?
    printf '%s\n' "$x86_debug_out"
    [ $x86_debug_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-debugvar" \
      "$(printf '%s\n' "$x86_debug_out" | tail -1)")")
    x86_stacking_out=$("$here/stackingcheck.sh" 2>&1); x86_stacking_rc=$?
    printf '%s\n' "$x86_stacking_out"
    [ $x86_stacking_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-stacking" \
      "$(printf '%s\n' "$x86_stacking_out" | tail -1)")")
    x86_asmgen_out=$("$here/asmgencheck.sh" 2>&1); x86_asmgen_rc=$?
    printf '%s\n' "$x86_asmgen_out"
    [ $x86_asmgen_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-asmgen" \
      "$(printf '%s\n' "$x86_asmgen_out" | tail -1)")")
    x86_native_out=$("$here/x86-native-smoke.sh" 2>&1); x86_native_rc=$?
    printf '%s\n' "$x86_native_out"
    [ $x86_native_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-native" \
      "$(printf '%s\n' "$x86_native_out" | tail -1)")")
    x86_native_ext_out=$("$here/x86-native-extended-smoke.sh" 2>&1); x86_native_ext_rc=$?
    printf '%s\n' "$x86_native_ext_out"
    [ $x86_native_ext_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-native-ext" \
      "$(printf '%s\n' "$x86_native_ext_out" | tail -1)")")
    x86_native_float_out=$("$here/x86-native-float-smoke.sh" 2>&1); x86_native_float_rc=$?
    printf '%s\n' "$x86_native_float_out"
    [ $x86_native_float_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-native-float" \
      "$(printf '%s\n' "$x86_native_float_out" | tail -1)")")
    x86_out=$("$here/x86opcheck.sh" 2>&1); x86_rc=$?
    printf '%s\n' "$x86_out"
    [ $x86_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-target" "$(printf '%s\n' "$x86_out" | tail -1)")")
    rotation_out=$("$here/rotationcheck.sh" 2>&1); rotation_rc=$?
    printf '%s\n' "$rotation_out"
    [ $rotation_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-rotations" \
      "$(printf '%s\n' "$rotation_out" | tail -1)")")
  else
    echo "  skipped (run tools/build-x86-reference.sh to install the native oracle)"
    summary+=("$(printf '%-16s %s' "x86-front" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-selection" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-tailcall" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-inlining" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-tunneling" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-renumber" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-constprop" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-renumber2" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-cse" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-deadcode" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-unusedglob" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-allocation" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-linearize" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-cleanup" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-debugvar" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-stacking" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-asmgen" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-native" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-native-ext" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-native-float" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-target" "skipped (oracle not installed)")")
    summary+=("$(printf '%-16s %s' "x86-rotations" "skipped (oracle not installed)")")
  fi
else
  summary+=("$(printf '%-16s %s' "x86-matrix" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-front" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-selection" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-tailcall" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-inlining" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-tunneling" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-renumber" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-constprop" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-renumber2" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-cse" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-deadcode" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-unusedglob" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-allocation" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-linearize" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-cleanup" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-debugvar" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-stacking" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-asmgen" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-native" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-native-ext" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-native-float" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-target" "skipped (ONLY)")")
  summary+=("$(printf '%-16s %s' "x86-rotations" "skipped (ONLY)")")
fi

echo
if want x86-certified || want x86; then
  banner "Certificate-driven Csyntax-to-Asm native comparison"
  if [ -x "$here/csyntax2sexp-x86" ] && [ -x "$here/cpass2sexp-x86" ] && \
     [ -f "$root/.lake/compcert-x86/compcert.ini" ]; then
    x86_cert_out=$("$here/x86-certified-native-smoke.sh" 2>&1); x86_cert_rc=$?
    printf '%s\n' "$x86_cert_out"
    [ $x86_cert_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "x86-native-cert" \
      "$(printf '%s\n' "$x86_cert_out" | tail -1)")")
  else
    echo "  skipped (run tools/build-x86-reference.sh to install the native oracle)"
    summary+=("$(printf '%-16s %s' "x86-native-cert" \
      "skipped (oracle not installed)")")
  fi
else
  summary+=("$(printf '%-16s %s' "x86-native-cert" "skipped (ONLY)")")
fi

echo
if want e2e || want x86; then
  banner "End-to-end: executables of ccomp and x86c  (tools/e2e.sh, docs/E2E.md)"
  # e2e.sh rebuilds missing or stale exporters itself; it needs the built
  # x86 reference tree.
  if [ -x "$root/.lake/compcert-x86/ccomp" ] && [ -f "$root/.lake/compcert-x86/compcert.ini" ]; then
    e2e_out=$("$here/e2e.sh" -j "${JOBS:-8}" --identical-ast 2>&1); e2e_rc=$?
    printf '%s\n' "$e2e_out"
    [ $e2e_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "e2e-interp" "$(printf '%s\n' "$e2e_out" | tail -1)")")
    e2e_out=$("$here/e2e.sh" -j "${JOBS:-8}" -m native --identical-asm --identical-ast 2>&1); e2e_rc=$?
    printf '%s\n' "$e2e_out"
    [ $e2e_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "e2e-native" "$(printf '%s\n' "$e2e_out" | tail -1)")")
    e2e_out=$("$here/e2e.sh" -j "${JOBS:-8}" -m native --printer ocaml --identical-asm --identical-ast 2>&1); e2e_rc=$?
    printf '%s\n' "$e2e_out"
    [ $e2e_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "e2e-native-ocaml" "$(printf '%s\n' "$e2e_out" | tail -1)")")
    e2e_out=$("$here/e2e-bridges.sh" 2>&1); e2e_rc=$?
    printf '%s\n' "$e2e_out"
    [ $e2e_rc -ne 0 ] && status=1
    summary+=("$(printf '%-16s %s' "e2e-bridges" "$(printf '%s\n' "$e2e_out" | tail -1)")")
  else
    echo "  skipped (run tools/build-x86-reference.sh)"
    [ "${STRICT:-0}" = 1 ] && status=1
    summary+=("$(printf '%-16s %s' "e2e" "skipped (oracle not installed)")")
  fi
else
  summary+=("$(printf '%-16s %s' "e2e" "skipped (ONLY)")")
fi

echo
if want exactinverse; then
  banner "Float exactInverse check  (Lean vs CompCert/Flocq)"
  inv_out=$("$here/exactinversecheck.sh" 2>&1); inv_rc=$?
  printf '%s\n' "$inv_out"
  [ $inv_rc -ne 0 ] && status=1
  summary+=("$(printf '%-16s %s' "exactinverse" "$(printf '%s\n' "$inv_out" | tail -1)")")
else summary+=("$(printf '%-16s %s' "exactinverse" "skipped (ONLY)")"); fi

echo
if want floatcompare || want x86; then
  banner "Float comparison check  (Lean vs CompCert/Flocq)"
  float_cmp_out=$("$here/floatcomparecheck.sh" 2>&1); float_cmp_rc=$?
  printf '%s\n' "$float_cmp_out"
  [ $float_cmp_rc -ne 0 ] && status=1
  summary+=("$(printf '%-16s %s' "floatcompare" \
    "$(printf '%s\n' "$float_cmp_out" | tail -1)")")
else summary+=("$(printf '%-16s %s' "floatcompare" "skipped (ONLY)")"); fi

echo
if want floatops || want x86; then
  banner "Float operations check  (Lean runtime floats vs CompCert/Flocq)"
  float_ops_out=$("$here/floatopscheck.sh" 2>&1); float_ops_rc=$?
  printf '%s\n' "$float_ops_out"
  [ $float_ops_rc -ne 0 ] && status=1
  summary+=("$(printf '%-16s %s' "floatops" \
    "$(printf '%s\n' "$float_ops_out" | tail -1)")")
else summary+=("$(printf '%-16s %s' "floatops" "skipped (ONLY)")"); fi

echo
banner "Built-in examples"
if [ -x "$root/.lake/build/bin/interp" ]; then
  ex_out=$("$root/.lake/build/bin/interp" 2>&1); ex_rc=$?
  printf '%s\n' "$ex_out"
  printf '%s\n' "$ex_out" | grep -q '^all examples behave as expected$' || { ex_rc=1; }
  [ $ex_rc -ne 0 ] && status=1
  summary+=("$(printf '%-16s %s' "examples" "$(printf '%s\n' "$ex_out" | tail -1)")")
else
  echo "missing $root/.lake/build/bin/interp (run: lake build interp)"; status=1
fi

echo
hr
echo "  SUMMARY"
hr
printf '  %s\n' "${summary[@]}"
hr
if [ $status -eq 0 ]; then echo "  everything is as expected"; else echo "  SOMETHING FAILED"; fi
hr
exit $status

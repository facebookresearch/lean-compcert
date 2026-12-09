# Test tiers of the port

Three commands cover the port's tests at three costs. They run from any directory, test the
checkout that contains them (`PORT`, default: this `compcert-port/`), and write their logs to a run
directory (`-o DIR`, default `$CCPORT_RUNS/<tier>-<timestamp>`, `CCPORT_RUNS` defaulting to
`${TMPDIR:-/tmp}/lean-compcert-tiers`). Exit status 0 iff every component passed; `summary.tsv` of the
run directory lists each component with its exit status, wall time, peak RSS and last output line.

| tier | when | command | wall (warm) | content |
|---|---|---|---|---|
| T0 | after every commit of a track | `tools/tiers/t0.sh` | about 25 s | prelude; reachability, proof audit (axioms, holes), pass matrix, built-in examples; difftest (FAST) on `corpus-t0` (20 programs); the 18 x86 per-pass, front-end and codec checkers on `corpus-t0`; certificate-driven native chain (37 programs + the rejection test); e2e native `--identical-asm --identical-ast` on `corpus-t0` |
| T1 | per merge | `tools/tiers/t1.sh` | about 6 min | prelude; every check of `tools/testall.sh` with `FAST=1 STRICT=1` on the full default corpora (21 passes on 93 programs, clight/lowlevel on all 7 corpora, the 3 e2e modes on 125 programs + bridges, ccregression, pulse, floats, proof audit, reachability), the long scripts split by corpus (same coverage), + `e2e-libs.sh` (fastlz, lz4) |
| T2 | per milestone / wave | `tools/tiers/t2.sh` (`T2_SEQUENTIAL=1` adds the sequential `tools/testall.sh`, about 27 min more) | about 6 min | T1 with `FAST=0` (byte-for-byte canonical traces for difftest, stock traces for ccregression) + `e2e-libs.sh all` + e2e on CompCert's `test/regression` + allocation and RTL-export smoke tests + `declhashes` (statements unchanged up to the rename map) |

`run-tier.sh t0|t1|t2 [-o DIR]` is the common implementation (`t0.sh` etc. are wrappers).
Individual components: `tools/tiers/run-components.sh [-p N] [-o DIR] NAME...` (names in its
`CMD` table: `difftest-c`, `x86-asmgen`, `x86-asmgen-sub`, `e2e-native`, `lowlevel-ccreg`, ...;
run `prelude` first). The merge gate bundle (build, T0, T1, axioms, holes, metrics, compile
times) is `tools/mirror/check-gates.sh` (see `tools/mirror/README.md`).

## Environment

| variable | default | meaning |
|---|---|---|
| `PORT` | the checkout containing the script | port to test |
| `HEAVY` | `none` | optional throttle wrapper around the whole tier run (`$HEAVY --label LABEL -- CMD...`); `HEAVY=none` runs directly |
| `LEAN_NUM_THREADS` | Lean's default | set it explicitly to bound memory use |
| `PAR` | 24 with at least 64 cores, else 12 | components run in parallel |
| `JOBS` | 16 with at least 64 cores, else 8 | e2e parallelism |
| `CORPUS` | `tools/tiers/corpus-t0` | T0 sub-corpus (real copies: `rg --files` does not follow symlinks) |
| `E2E_LIBS_DIR` | unset | SafeC library corpus for `tools/e2e-libs.sh` (not part of this repository); T1/T2 run it with `STRICT=1`, so a missing directory fails |
| `STALE_DELETE` | 0 | 1: the prelude deletes stale `.olean` files instead of failing on them |
| `DECLHASHES_BASE`, `DECLHASHES_MAP` | see `declhashes-check.sh` | T2 statement check |

## Files

| file | role |
|---|---|
| `common.sh` | shared defaults (sourced) |
| `run-tier.sh`, `t0.sh`, `t1.sh`, `t2.sh` | one command per tier |
| `run-components.sh` | named components, timed with `/usr/bin/time -v`, optional parallelism |
| `prelude.sh` | serial prerequisites: `stale-oleans.sh`, `lake build CompCert interp x86c Test`, OCaml oracles |
| `stale-oleans.sh [--delete]` | `.olean` files under `.lake/build/lib/lean/{CompCert,Test}` whose `.lean` no longer exists (after a move or rename); fails if any |
| `declhashes-check.sh` | statement-preservation check against a reference dump, up to a rename map |
| `corpus-t0/` | 20 programs copied from `tests/c` and `tests/algo` |

## Prerequisites and hazards

- The OCaml oracle binaries in `tools/` (git-ignored) are built by the prelude when missing, from
  the built CompCert tree `.lake/compcert-x86` (never rebuilt from Coq here).
- `lake env lean --run tools/X.lean` loads the `.olean` files on disk without building. Every check
  script builds the modules its Lean checker imports first (`tools/lake-build-imports.sh`, which
  reads the checker's `import` lines), and the prelude builds the whole library; `stale-oleans.sh`
  catches an `.olean` left behind by a moved module, which a stale import would otherwise load.
- The prelude builds the whole `Test` library (`Test.lean` imports every `Test/*.lean` since
  compcert-x86-port 8ed44a3d8, which fixed `Test.X86_64` and `Test.Kildall`), so a stale test fails
  every tier. The holes scan (`sorry`, `bv_decide`, `native_decide`) stays limited to `CompCert/`:
  `Test/X86_64.lean` uses `native_decide` in plain `example`s, accepted for tests.
- e2e and e2e-libs runs write under the run directory (`-o`/`E2E_OUT`); standalone, they use a
  temporary directory under `${E2E_TMPDIR:-${TMPDIR:-/tmp}}` (see the scripts).

## Baseline (f9f9abe60, 2026-12-05)

Measured with these scripts (`LEAN_NUM_THREADS=8`, warm build,
throttled): T0 PASS, 25 components, 20 s wall; T1 PASS, 49 components, 367 s wall (critical path
`lowlevel-ccreg`, 366 s); same counts as the earlier test survey (93 programs per pass, e2e
123/124/124 ok of 125 with 30/125/125 identical assemblies and 125/125 identical Asm ASTs, difftest
58 + 35 + 3 divergences, pulse 53, floats 294,184 / 968 / 594,861 cases, proof audit pass).

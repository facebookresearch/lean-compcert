# tools/mirror: tables and metrics of the mirror

Each Rocq file `CompCert-3.17/<dir>/<F>.v` corresponds to one Lean file `CompCert/<dir>/<F>.lean`
(docs/mirror/CONVENTIONS.md; how to read a pair: docs/mirror/READING.md). This directory holds the
data that the test scripts read instead of hard-coding module paths, the fidelity metrics and their
lints, the statement fingerprints with the rename map of the refactor, and the refactoring tools that
produced the mirror (skeleton generator, alias renamer).

| file | role |
|---|---|
| `modules.tsv`, `modules.sh` | logical key → Lean module, for every script that needs a module or a source file |
| `pipeline-blocks.tsv` | where `tools/x86-pipeline-matrix.sh` finds the pipeline code |
| `proof-audit.tsv`, `proof-audit-signatures.lean.in` | what `tools/proof-audit.sh` audits |
| `renames.tsv`, `aliases.py`, `declhashes.lean` | rename map and statement fingerprints up to renames (`tools/tiers/declhashes-check.sh`) |
| `declhashes-allow.txt`, `declhashes-inspect.lean` | accepted differences of the check, and the triage helper that re-hashes a statement up to abbreviation substitutions |
| `mapping.tsv` | one row per Rocq file: mirror file, status (and an `old_modules` column, empty since the refactor ended) |
| `coverage.py` | fidelity metrics per Rocq file (names, order, Lean-only declarations, stubs, `BODY:` rows) |
| `status.py` | writes the dashboard `docs/mirror/STATUS.md` and refreshes `mapping.tsv` |
| `stale_markers.py`, `tracks.tsv` | stale `-- ccport:` markers and "not mirrored yet" comments (merged tracks, ported files) |
| `stale-reasons.py`, `standin-lint.py` | report-only lints: stale "not mirrored yet" reasons in the docs and sources; Rocq-named theorems stated over Lean-only stand-ins |
| `compile-times.sh` | per-module elaboration time of the mirror files, caps 120 s / 300 s |
| `check-gates.sh` | the merge gate bundle |
| `rocq_skel.py` | skeleton of a mirror file from its Rocq file (comments transcribed, sections, `open`s, one `/-ROCQ ... -/` placeholder per declaration) |
| `unalias.lean`, `unalias.py` | the alias renamer used to remove the transitional aliases (elaborates a file with info trees, rewrites every identifier that resolves through an alias to the constant's shortest name) |
| `alias_uses.py`, `imports.py`, `lean_only_uses.py`, `compat_matrix.py` | read-only text-level inventories: alias use sites, importers of the `CompCert/lean` modules, uses of Lean-only declarations; `compat_matrix.py` (uses of the compatibility modules) has nothing left to count |

Outside this directory: `tools/replay-kernel.sh` (kernel replay, one process per module), `tools/cold-build.sh`
(timed cold build in a throwaway copy), `tools/tiers/declhashes-check.sh` with its allow-file filter
`tools/tiers/declhashes-filter.py`; all described below.

## modules.tsv

TAB-separated, `#` comments:

    key<TAB>module<TAB>must-contain

- `key`: a logical name used by the scripts (`pipeline.rtl`, `audit.import`, `reach.exclude`, ...);
  a key may have several rows (all are used, in order).
- `module`: a Lean module name (`CompCert.driver.Compiler`); its file is the module name with
  `.` replaced by `/` plus `.lean`, under `compcert-port/`. A module ending in `.*` is a prefix
  pattern (only for keys that accept patterns: `reach.exclude`).
- `must-contain`: optional extended regular expression (grep -E) that the file must match, usually
  the declaration the script relies on (`^def transf_rtl_program[[:space:]]`). Write a
  trailing blank as `[[:space:]]` (editors strip trailing spaces).

Lookup: `tools/mirror/modules.sh module KEY` (module names), `path KEY` (files), `pattern KEY`
(with patterns). A lookup fails closed unless the file exists and matches its regex; when the
declaration moved to exactly one other file, that file is used with a warning ("update the row").
`tools/mirror/modules.sh check` accepts no fallback (gate bundle): **a track that moves a module
listed here updates its row in the same commit**, and likewise the regex when it renames the
declaration.

Keys in use:

| key | used by | meaning |
|---|---|---|
| `pipeline.front`, `pipeline.rtl` | `tools/x86-pipeline-matrix.sh` via `pipeline-blocks.tsv` | the module holding the pipeline composition (`driver/Compiler.lean`: `transf_c_program` ... `transf_rtl_program`) |
| `audit.build` | `tools/proof-audit.sh` | modules built before the audit |
| `audit.import` | `tools/proof-audit.sh` | imports of the generated audit file |
| `audit.no-hook` | `tools/proof-audit.sh` | files scanned for the legacy Asmgen hook |
| `reach.root` | `tools/testall.sh` (reachability) | the library root (`CompCert`) |
| `reach.exclude` | `tools/testall.sh` (reachability) | modules allowed to be unreachable (optional key; no row since the AArch64 removal) |

The `tools/*.lean` checkers name their modules in their own `import` lines; the shell scripts build
exactly those (`tools/lake-build-imports.sh`), so a move updates the checker's imports only.

## pipeline-blocks.tsv

`key<TAB>start<TAB>stop`: the lines of the module of `key` (modules.tsv) from the first line
matching `start` to the next line matching `stop` (awk EREs) are read, in table order, and the
pass calls extracted from them must equal column 2 of `tools/x86-pipeline-oracles.tsv`. Rows
`nested<TAB>NAME` name a pass called inside the arguments of another stage (`tailcallPass`).

## proof-audit.tsv and proof-audit-signatures.lean.in

`axioms<TAB>NAME`: `#print axioms NAME` must list only `propext`, `Classical.choice`,
`Quot.sound` (the full bracketed list is parsed, also when Lean wraps it). `no-hook<TAB>REGEX`:
must not occur in the files of key `audit.no-hook`. The signatures file is pasted after the
imports of key `audit.import`: it elaborates the exact hook-free statements of the main theorems.
A track renaming one of these declarations updates both files (a deprecation alias keeps the old
name working meanwhile).

## Rename map and declhashes

`renames.tsv` is the cumulative rename map of the refactor: `old<TAB>new` with full Lean names (or
namespace prefixes: the longest matching prefix is rewritten), from the pre-refactor port's names to
the mirror's. It was produced from the transitional aliases before they were deleted, and it is the
map a client of the pre-refactor port (the verifier) needs. The alias mechanisms that `aliases.py`
recognises:

- name-resolution aliases (CONVENTIONS P1): `mirror_alias old => new`
  (`CompCert/lean/support/MirrorAlias.lean`) and `export N (x ...)` for a move into the per-file
  namespace (the few left are the kept classes listed in docs/mirror/ADAPTATIONS.md);
- deprecated wrappers `@[deprecated new (since := "ccport")] abbrev old := @new` (none left).

Commands:

    python3 -I tools/mirror/aliases.py                 # aliases of the sources (no build)
    python3 -I tools/mirror/aliases.py --env           # the same from the built environment (exact)
    python3 -I tools/mirror/aliases.py --append tools/mirror/renames.tsv   # merge into the map

`export` is also used for conveniences that are not renames (`export T (C1 C2)` for
constructors): `--base DUMP` (default with `--append`: the canonical base dump) keeps only the rows
whose old name is a constant of the base and whose new name is not. Add hand-written rows for
renames without an alias (internal declarations).

`tools/tiers/declhashes-check.sh` (T2) dumps canonical fingerprints with `declhashes.lean`: every
name is mapped back through `renames.tsv` plus the current aliases (filtered against the base as
above), private names lose their
module, aliases are skipped, theorem values are not hashed. It compares them with the canonical
dump of the base: by default the newest `declhashes-canon-<commit>.tsv` of `$DECLHASHES_CANON_DIR` (default `~/.cache/compcertlean/declhashes`)
(rolling base: the coordinator writes one at the integration head after each integration), or
`$DECLHASHES_BASE` (for an audit against the pre-refactor port: its dump at f9f9abe60 with the
complete `renames.tsv`); regenerate with
`declhashes-check.sh --dump OUT` at a base commit after `lake build`. A pure
rename or module move passes; a changed statement or definition body fails. Compared: the
declarations written in the sources (Lean-generated auxiliaries such as `_proof_N`, `eq_N`,
`match_N`, `casesOn`, `noConfusion` follow their parent and are left out; `--all-names` keeps
them); base constants under `CompCert.AArch64` are ignored (`--ignore PREFIX` adds prefixes).
Accepted changes are listed in `tools/mirror/declhashes-allow.txt` (one full name per line, with
a comment giving the reason; the coordinator reviews additions), or by groups (for bulk deletions),
parsed by `tools/tiers/declhashes-filter.py`:

    @module M            every REMOVED constant of base module M (module column of the base dump);
                         `@module M.*`: M and the modules below it
    @removed-prefix P    every REMOVED constant named P or P.x... (name components; a private name
                         `_private.N` is matched on N)
    @prefix P            every constant named P or P.x..., any difference (removed, added, type or
                         value changed), like one NAME line per constant

Removal-only groups accept a constant only when it is absent from the new dump: a constant that moved
to another module (or kept its prefix) and changed its statement is still compared, so a bulk module
deletion cannot hide a changed statement. Each group prints its count (`allow: @module M (file:line):
k removed constants accepted`) and a group that accepts nothing is reported as `unused allow group`
(stale groups stay visible); a malformed `@` line fails. `declhashes-check.sh --self-test` (no build)
checks the parser on synthetic dumps. Name aliases are read from the
alias entries of each imported module (`getAliasState` is empty after a plain `importModules`). Checked on a
synthetic pair of modules (rename of a definition, a theorem and a structure field, with
aliases: no difference; a changed statement: `type changed`) and, with no map and
`--keep-private`, identical to `tools/declhashes.lean` on all 51,590 non-alias constants of the
base.

## mapping.tsv

`rocq<TAB>mirror<TAB>status<TAB>old_modules`, one row per Rocq file of the x86_64 configuration
(139 files: lib, common, cfrontend, backend, x86, x86_64, driver; `.v` and `.vp`), built from the
survey of the pre-refactor port. `mirror` is `CompCert/<dir>/<F>.lean`; `status` is `todo`, `stub`,
`in-progress`, `ported-body` or `ported` (refreshed by `status.py`; `-x` suffix: a declared stub);
`old_modules` listed the pre-refactor modules whose content came from this Rocq file and still had
to be absorbed; it is empty in every row (`status.py` drops the modules whose file is gone).

## Metrics (coverage.py)

    python3 -I tools/mirror/coverage.py [-v] [ROCQ_FILE...]          # e.g. lib/Coqlib.v; default: all
    python3 -I tools/mirror/coverage.py --tsv OUT.tsv                 # the per-file table
    python3 -I tools/mirror/coverage.py --compare BASE.tsv NEW.tsv    # non-regression

Rocq sources: extracted once from `v3.17.tar.gz` (CompCert's release archive, at the root) (only the `.v`/`.vp` files of
the seven directories, regular files only) into `${XDG_CACHE_HOME:-~/.cache}/ccport/CompCert-3.17`
(or `--rocq DIR` / `$CCPORT_ROCQ`); nothing from it is executed. Lean sources are parsed as text: no
build is needed, so tracks can iterate quickly.

Per Rocq file `<dir>/<F>.v`:

- **Rocq names**: every declaration (Definition, Fixpoint, Inductive, Record, Class, Instance,
  Lemma, Theorem, Remark, Corollary, Fact, Axiom, Parameter, Let, Scheme, Program/Function/
  Nondetfunction, mutual `with` names, every name of `Scheme A := ... with B := ... with C := ...`),
  inside Modules and Module Types too (qualified `M.x`), plus the constructors of each inductive
  (`T.C`), the fields of each record/class (`R.f`) and an explicit record constructor (`R.mk`).
  Constructor lists are split at the top-level `|` only: brackets and `match ... end` blocks nest, so
  a premise `match r with Eval _ _ => False | _ => True end -> ...` (Cstrategy's `estep`, RTLtyping's
  `wt_instr`, Inliningspec's `tr_instr`) neither cuts the list nor adds constructors (review3 A10;
  before, the list stopped at the first `match ... with`).
- **Mirror files**: `CompCert/<dir>/<F>.lean`, then the sub-modules `CompCert/<dir>/<F>/**.lean`
  (CONVENTIONS §1, "Big files"), then the `extra-file` exceptions.
- **Matching** (exact, no normalization): Rocq `M.x` ↔ Lean `CompCert.<F>.M.x` (the file's
  namespace, CONVENTIONS §2); constructors and fields under their type (`CompCert.<F>.M.T.C`).
  Accepted variants: modules `Int`, `Int64`, `Byte`, `Ptrofs`, `Float`, `Float32` at
  `CompCert.<Module>` (core-name clash rule); a trailing `_` for a Rocq name that is a Lean keyword;
  the `lean-name` and `namespace` exceptions.
- **matched** counts public Lean declarations only, except for Rocq section `Let`s (section-local in
  Rocq, so `private def` is the CONVENTIONS P9 form). Any other Rocq name whose Lean declaration is `private`
  cannot be used outside the file as Rocq's can: it is counted in **private_rocq** (listed by `-v` as
  `private`), not in matched, so such a file is not `ported` (review3 Z8/Z9b).
- **coverage** = matched / (Rocq names − `omitted`). The headline (printed line, STATUS.md) is
  `matched/rocq_names (omitted k)` with the coverage of the non-omitted names next to it, so
  omitted names stay visible (`driver/Compiler.v` reads `31/32 (omitted 1) 100.0%`). **order** = longest increasing subsequence of the Lean positions of the matched
  names in Rocq order / matched; **in_order** = that subsequence's length (used for non-regression:
  adding a matched name never lowers it); **lean_only** = Lean declarations (constructors, fields,
  notations included) that match no Rocq name, **lean_private** those declared `private`.
- **interleaved**: public Lean-only top-level declarations (constructors, fields and notations
  excluded) placed between the first and the last matched declaration (listed by `-v`); private
  `-- Lean:` helpers (CONVENTIONS §3) and compatibility blocks after the last Rocq declaration are not
  counted. **lead_lean_only**: Lean-only top-level declarations before the first matched declaration
  (an old block at the top of the file, review3 G5/G11). Both are reported, not folded into `order`
  (the order metric stays the LIS ratio of the matched names, review3 Z9e).
- **placeholders**: the `/-ROCQ ... -/` blocks of `rocq_skel.py` still in the mirror files (and
  sub-modules; none left); **body**: the declarations named in the EXCEPTIONS.md rows whose reason
  starts with `BODY:` (CONVENTIONS C1: definitions that keep a non-Rocq body, each with its reason).
- **Module Type fields**: the `Parameter`/`Axiom` names of a Rocq `Module Type S` count as names
  `S.x`, matched by the fields of the Lean `structure S`/`class S` (CONVENTIONS §5), like record
  fields; Lattice-like files (`SEMILATTICE`, `TREE`, `MAP`, ...) are measured on them. The Lean
  `structure S`/`class S` itself is not counted as Lean-only.
- **status**: `todo` (no mirror file), `stub` (no declaration and no placeholder in it), `ported`
  (coverage 100 % of the non-omitted names, no placeholder and no `BODY:` row left), `ported-body`
  (the same with `BODY:` rows: CONVENTIONS C1 exceptions still open, review3 Z9c), else
  `in-progress`; suffix `-x` when EXCEPTIONS.md declares the file a stub.
- **old-style coverage** (`--old`): the survey's normalized metric (lowercase, `_` removed, any
  dotted suffix of a Lean name) over the old modules of `mapping.tsv` (none left).

`-v` lists the missing Rocq names, the private Rocq-named declarations, the interleaved public
Lean-only declarations, all Lean-only declarations (file:line) and the names out of order. Lean
constructors are the `|` lines of an inductive at the indentation of its first constructor (deeper
`|` lines are `match` alternatives in a premise; `| a | b | c` on one line gives three). Lean
declarations produced by commands (`deriving`, macros, `mirror_alias`) are not seen; declarations
whose name follows on the next line are not seen either.

Columns of `--tsv`: `rocq mirror status rocq_names matched omitted coverage order in_order lean_decls
lean_only lean_private placeholders body old_modules old_cov private_rocq interleaved lead_lean_only`.
`--compare` reads `matched`, `in_order` and `status`; compare two tables made by the same version
of `coverage.py` (`check-gates.sh` measures the base sources with the HEAD script, so a change of
the metric itself never shows as a regression).

Known blind spots (not machine-checked): a Rocq-named declaration whose statement is about a
Lean-only stand-in, or that is a tautology under a specialisation, still counts as matched
(review3 E1, F13, B1); a Rocq-named declaration inside a leftover old namespace that a `namespace`
row lists is accepted (review3 Z9d).

## EXCEPTIONS.md format (docs/mirror/EXCEPTIONS.md)

`coverage.py` reads only the Markdown **table rows whose first cell is a Rocq file** (ending in `.v` or `.vp`); prose, headings and other tables are ignored.
Each such row has at least four cells:

    | rocq file | declaration | action | reason |

- `rocq file`: path relative to `CompCert-3.17` (`backend/Allocation.v`); backquotes allowed.
- `declaration`: the Rocq name as qualified inside the file (`EqSet.add`, `PTree.tree'.Node001`,
  `Mem.mem'.access_max`), a comma-separated list for `omitted`, a module path for `namespace`, or
  `*` for the whole file.
- `action`, one of:
  - `omitted`: the declaration has no Lean counterpart; excluded from the coverage denominator and
    counted in the `omitted` column;
  - `lean-name <FullLeanName>`: the counterpart has another full name (e.g. a keyword clash outside
    the automatic `name_` rule);
  - `namespace <LeanNamespace>`: the Rocq module path (e.g. the functor body `Make` of
    `Integers.v`) maps to that Lean namespace (full name; `-` = the file namespace `CompCert.<F>`);
  - `stub` (declaration `*`): the file is a stub by design (status `stub-x`);
  - `extra-file <path>`: one more Lean file measured with this Rocq file (path relative to
    `compcert-port/`);
  - `body`: a definition that keeps a non-Rocq body (CONVENTIONS C1); the reason starts with
    `BODY:` and names Rocq's body or the equation lemma. Only counted (column `body`); any row
    whose reason starts with `BODY:` is counted, whatever its action.
- `reason`: free text (required).

Example:

    | lib/Integers.v | Make | namespace CompCert.Integers | functor body as a section over the width (CONVENTIONS §5) |
    | backend/Allocation.v | EqSet, EqSet2 | omitted | equation sets kept as sorted lists (ADAPTATIONS.md) |
    | lib/BoolEqual.v | * | stub | Rocq tactics generating Boolean equalities; Lean derives them (`deriving DecidableEq`, `BEq`) |

## Stale markers (stale_markers.py, tracks.tsv)

    python3 -I tools/mirror/stale_markers.py [-v [--all]] [--tsv OUT] [--fail] [FILE.lean...]

Scans the Lean files (default: all of `CompCert/`) for marker blocks `-- ccport: switch|pending|needs|restate`
(the following `--` lines that start no other `ccport:`/`Rocq:`/`Lean:` tag belong to the block, at most
6) and for comment lines saying "not (yet) mirrored/merged/ported" (subject: the text before the
phrase, or the comment line before), and classifies each (review3 X4):

- `merged-track`: every track it names is merged: switch now, or name the real blocker;
- `available`: it names no track, and every Rocq name it references (`Events.meminj_preserves_globals`,
  or a backquoted name next to a Rocq file) is matched by coverage.py, or, without names, every Rocq
  file it references (`common/Events.v`, `Events.v`, bare stem `Events`) is `ported`/`ported-body`;
  for a "not mirrored yet" comment one available file or name suffices;
- `pending`: it names a running/unmerged track, or a reference is not available;
- `unknown`: nothing recognisable.

The first two are stale. Merged tracks: the merge commits of the checked-out history ("merge
scm/port-<track> @ ..."), plus `tools/mirror/tracks.tsv` (`track<TAB>state<TAB>note`): tracks merged
under another branch name (`common3`, merged as `scm/port-common2`) and `running` tracks (merged once
and running again, like `driver`, or not merged yet); a row overrides git. **The coordinator updates the
`running` rows when a wave starts or ends.** Track names that are English words (`int`, `mem`, `common`,
`values`, `tools`, `driver`, `floats`, `pilot`, `alloc`) are only recognised as `port-<name>` or after
`after`/`until`/`when`/`by`/`track`/`from`/`in`. `-v` lists the stale markers per file (`--all`: all),
`--tsv` writes one row per marker, `--fail` exits 1 when one is stale. `check-gates.sh` runs it as the
advisory step `markers` (`--strict-markers`: failing), and STATUS.md has a per-file column `stale`
(F13: a file can be at 100 % while its markers say a switch is owed).

## Dashboard (status.py)

`python3 -I tools/mirror/status.py` rewrites `docs/mirror/STATUS.md` (overall, per directory, per
file, with the omitted names, the private Rocq-named declarations, the interleaved and leading
Lean-only declarations, the `/-ROCQ` placeholders left, the `BODY:` declarations and the stale
markers per file) and refreshes
`mapping.tsv`; `--check` only verifies that both are up to date. The
coordinator regenerates STATUS.md after each merge; tracks report their files' numbers in their
journal but do not commit STATUS.md (a generated file edited by parallel branches conflicts at
every merge).

## Compile times (compile-times.sh)

    tools/mirror/compile-times.sh --changed BASE      # mirror files changed since BASE
    tools/mirror/compile-times.sh --all                # every file under the mirror directories
    tools/mirror/compile-times.sh FILE.lean...

Builds the imports first, then times `lake env lean FILE` per file (`LEAN_NUM_THREADS=1` by
default, `--threads N`; `-p N` files in parallel). Verdicts: `ok`, `soft` (> 120 s, the target of
CONVENTIONS §8; reported), `HARD` (> 300 s: split the file; fails), `error` (does not elaborate;
fails).

## Gate bundle (check-gates.sh)

    LEAN_NUM_THREADS=8 tools/mirror/check-gates.sh [--base COMMIT] [--quick] [--declhashes] [--status] [--strict-markers]

Steps: `build` (lake build, through HEAVY), `holes` (no `sorry`/`bv_decide`/`native_decide`
under `CompCert/`), `modules` (modules.tsv exact), `t0`, `t1` (not with `--quick`), `axioms`
(tools/proof-audit.sh), `metrics` (coverage of HEAD vs the base commit's sources: no file loses
matched names or names in order, no mirror file disappears), `markers` (stale_markers.py; advisory,
always PASS with the count on its last line, failing with `--strict-markers`), `compile` (compile-times.sh
`--changed BASE`), optionally `declhashes` and `status`. BASE defaults to the merge base with
`compcert-x86-port`. Exit 0 iff every step passes; logs and the metric tables in the run directory.

## Kernel replay (tools/replay-kernel.sh)

    tools/replay-kernel.sh [-j N] [--mem MIB] [--roots "R ..."] [--changed-since BASE] [--list] [PREFIX ...]
    tools/replay-kernel.sh --self-test

Re-adds every declaration of every built module through the kernel (`leanchecker`, one process per
module; the root `CompCert`, which has submodules, with `tools/replay/module.lean`, the same
procedure for exactly one module). **Never run `leanchecker <Prefix>` by hand** on the library: it
replays every module below the prefix in one process. The port's version of the verifier's
`tests/replay_kernel.sh`: the modules are the import closure of the roots (default `CompCert Main
X86C`: the library and the `interp` and `x86c` roots; add `Test` with `--roots`) read from the .olean
headers (`tools/replay/closure.lean`), which must equal the closure of the sources
(`tools/replay/closure.py`; a forged header fails). `-j N` modules in parallel (default 4), `--mem`
a resident-memory cap per module in MiB (default 16384, enforced by `tools/replay/memcap.py`, which
polls the module's process tree: `ulimit -v` does not work for Lean, see the script),
`--changed-since BASE` only the modules changed since BASE (committed or not) and their importers,
`PREFIX` only the modules equal to or below a prefix (each must select one). Logs:
`.lake/replay-kernel/<date-time>/` (`<module>.log`, `times.txt`, `summary.txt`); modules start longest
first (`.lake/replay_kernel_times.tsv`). Last line:
`replay-kernel: OK (273 modules replayed; -j 8, wall 35 s, module-sum 242 s, longest 8.5 s (CompCert.lib.Integers), max RSS 2.76 GiB (CompCert))`.
`--self-test`: a theorem `1 = 2` added with the kernel check disabled is rejected by leanchecker, by
module.lean and by the script; a forged header is detected; a module over the cap fails (10 s).

Measured at the end of the refactor (ddd91d400, `LEAN_NUM_THREADS=8`): full replay
of the 231 modules of `CompCert` + `interp` + `x86c`, `-j 8`: **30 s wall**, largest process 2.7 GiB
(the root `CompCert`, which imports everything); the longest module 8.5 s (lib/Integers).

## Cold build (tools/cold-build.sh)

    LEAN_NUM_THREADS=16 tools/cold-build.sh [-o OUTDIR] [--keep] [--top N] [TARGET ...]

Phase 4's timed cold build: copies `compcert-port/` without `.lake` (reflink) to a fresh directory,
runs `/usr/bin/time -v lake build CompCert interp x86c Test` (or the TARGETs) there, prints wall, CPU
(user + system), peak RSS of the largest process and the slowest 20 jobs (Lake's `Built <job> (<t>)`
lines: modules, `<module>:c.o` native objects, executables), and deletes the copy (`--keep` keeps it).
Logs in OUTDIR (`build.log`, `time.txt`, `jobs.tsv`, `summary.txt`). The real worktree is never
touched. Dry-run (`CompCert.lib.Coqlib CompCert.lib.Zbits:c.o`): 5 s wall, 4 jobs.

## Native objects (why proof modules are compiled to C)

Only the executables' import closures get native objects (`:c.o`; `lake build CompCert` stops at the
`.c` files), because `x86c` imports `driver/Compiler`, which imports every proof (as Compiler.v does).
At -O3 the proof modules' objects cost most of the native compile time, almost all in Lean-generated
match splitters (`*.match_N.splitter`) that `x86c` never runs. The library `CompCertNoOpt` of
`lakefile.toml` (declared after `CompCert`, `moreLeancArgs = ["-O0"]`, globs naming the proof modules
of the `x86c` closure and `x86/Asm`) compiles just their objects at -O0 (Lake uses the settings of the
last library whose globs match a module); the oleans do not depend on it. Measured: native compile of
the `x86c` closure 294 s → 50 s wall. A new proof module in the `x86c` closure is added to its globs
(`REPLAY_ROOTS=X86C tools/replay/closure.py --graph` lists the closure).

## Inventories

Read-only text scans (≈10 s each); the counts are approximate (suffix matching), good for sizing, not
for renaming:

    python3 -I tools/mirror/alias_uses.py [--out PREFIX]     # aliases and their use sites -> PREFIX.tsv, PREFIX-files.tsv, PREFIX-usefiles.tsv (default $TMPDIR/port-mirror/alias_uses)
    python3 -I tools/mirror/compat_matrix.py > compat_matrix.tsv   # user file x compat module: tokens, distinct names
    python3 -I tools/mirror/imports.py > imports.tsv         # importers of every module under CompCert/lean, Backend, Cfrontend
    python3 -I tools/mirror/lean_only_uses.py [COVERAGE_V] > lean_only_uses.tsv   # Lean-only declarations of the mirror files and their outside uses (runs coverage.py -v without COVERAGE_V)

All take `--root DIR` (default: the compcert-port directory containing them; `imports.py`: a
positional DIR). `compat_matrix.py`'s `COMPAT` regex lists the compatibility modules of the
pre-refactor port, all deleted: its output is empty.

## Skeleton generator and alias renamer

    python3 -I tools/mirror/rocq_skel.py <rocq-root> <dir>/<F>.v [-o out.lean]

Writes the skeleton of a mirror file (CONVENTIONS P6): the Rocq comments transcribed at their
places, `Require Import` as `import`/`open`, sections and modules, `Hint`/`Ltac`/... as `-- Rocq:`
comments, and one `/-ROCQ <sentence> -/` placeholder per declaration to be replaced by its Lean
translation (`coverage.py` counts the placeholders left).

    python3 -I tools/mirror/unalias.py run|apply|summary|prune ...     (see the script's docstring)

Elaborates files with `tools/mirror/unalias.lean` (info trees) and rewrites every identifier that
resolves through a removable alias to the shortest name of the same constant, then deletes the
aliases left unused. It removed the transitional aliases; it is kept for clients that still use the
pre-refactor names (with `renames.tsv`).

## Report-only lints

- `python3 -I tools/mirror/stale-reasons.py [--strict]`: lines of EXCEPTIONS.md, ADAPTATIONS.md and
  of the Lean sources that say "not yet mirrored / not mirrored yet / pending / until … merged /
  being mirrored" and name a Rocq file that docs/mirror/STATUS.md lists as `ported` (review2 lesson
  (e)). Heuristic; exit 1 only with `--strict`.
- `python3 -I tools/mirror/standin-lint.py [-v] [ROCQ_FILE...]`: Rocq-named theorems of the mirror
  files whose statement mentions a Lean-only stand-in, i.e. a Lean-only definition whose short name
  is another spelling of a Rocq-named definition (`Val.Inject` ~ `Val.inject`, review2 lesson (a));
  `-v` lists the stand-ins. Heuristic, always exit 0.

`check-gates.sh` runs both as steps that always pass; their logs are in the gate directory.

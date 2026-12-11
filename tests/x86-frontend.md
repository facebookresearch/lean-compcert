# x86-64 front-end differential check

This document specifies the x86 front-end snapshot harness. The project-wide
proof, trust, and differential-testing method is documented in
[`DESIGN.md`](../DESIGN.md).

`tools/x86frontendcheck.sh` compares the Lean front end with the isolated
CompCert 3.17 `x86_64-linux` reference built by
`tools/build-x86-reference.sh`. This particular harness deliberately stops at
Cminor; the separate pipeline matrix and pass-specific scripts cover Selection
through Asmgen.

For every file in `tests/c` and `tests/algo`, the check compares all three
generated ASTs:

```text
CompCert C → Clight → Csharpminor → Cminor
```

It also round-trips each reference AST through the Lean loaders. The current
complete result is **93/93 structurally identical, 0 divergences** (58 files
from `tests/c`, 35 from `tests/algo`). Oracle generation failures and AST
differences are hard failures; no case is silently skipped.

The ABI-specific unit test `Test/Conventions1.lean` exhaustively checks all 13
`XType` constructors. Under x86-64 System V, only signed/unsigned 8- and
16-bit return values need normalization, and parameters never do.

## Reference RTL snapshots

The reference oracle also exposes every stable `RTL.program` snapshot before
register allocation.  No new AST codec is needed: all these passes preserve
the same `RTL.program` / `RTL.function` / `RTL.instruction` types, so every
mode deliberately reuses `ExportSexpRTL`.

| Mode | Reference pass just executed | Result kind | Compiler guard |
|---|---|---|---|
| `-rtl` | `RTLgen.transl_program` | `res RTL.program` | always |
| `-rtl-tailcall` | `Tailcall.transf_program` | `RTL.program` | `-ftailcalls` |
| `-rtl-inlining` | `Inlining.transf_program` | `res RTL.program` | always; policy reads `-finline*` |
| `-rtl-renumber` | first `Renumber.transf_program` | `RTL.program` | always |
| `-rtl-constprop` | `Constprop.transf_program` | `RTL.program` | `-fconst-prop` |
| `-rtl-renumber2` | second `Renumber.transf_program` | `RTL.program` | `-fconst-prop` |
| `-rtl-cse` | `CSE.transf_program` | `res RTL.program` | `-fcse` |
| `-rtl-deadcode` | `Deadcode.transf_program` | `res RTL.program` | `-fredundancy` |

The ordering and guards are exactly `Compiler.transf_rtl_program`.  A request
for an early snapshot does not evaluate any later partial pass.  The smoke
test is reproducible and can be run independently after installing the x86
reference oracle:

```sh
./tools/rtl-pass-export-smoke.sh
```

It exports every mode twice and compares the bytes, decodes and canonically
round-trips all eight files through Lean's `RTLLoad`/`RTLDump`, then disables
each conditional pass and checks that its output is the preceding snapshot.

The authoritative list of all 21 end-to-end passes and their oracle is
`tools/x86-pipeline-oracles.tsv`; this page intentionally does not duplicate
that matrix.

# Known divergence classes

Programs on which the Lean port and `ccomp -interp` do **not** produce the same
output, for reasons that are understood and that are not semantic.

The general no-silent-divergence policy and its place in the assurance case
are defined in [`DESIGN.md`](../../DESIGN.md). This page is the registry and
detailed specification of the concrete classes only.

These are not "files to skip". A skipped file hides the next, real bug behind
the same symptom. What belongs here is a *class* of divergence, with

* a **detector** that the interpreter runs on its own, deciding from the state
  it is in — never from a file name;
* a **prediction** of exactly how the two outputs will differ, which the
  interpreter emits in machine-readable form and `tools/difftest.sh` then
  checks by reconstructing the oracle's output from ours.

Anything that diverges without matching a registered class, or whose prediction
turns out to be wrong, is a hard failure. So is a file in this directory that
*stops* diverging: a divergence that quietly disappears means the detector
broke.

The interpreter emits its verdict on standard error under
`-divergence-report`:

```
$ interp -quiet -divergence-report printf_localptr.sexp
DIVERGENCE-CLASS unrepresentable-external-arg
DIVERGENCE-FN printf
DIVERGENCE-PREDICTED-OUTPUT "abc\n"
DIVERGENCE-PREDICTED-BEFORE stuck-state stuck-subexpression
```

---

## Class `unrepresentable-external-arg`

**Trigger, as the detector states it.** The run is stuck, and the redex it is
stuck on is an external call — an `Ebuiltin ef _ args` inside the expression of
an `ExprState` (which is what a call to a variadic external such as `printf`
becomes), or a `Callstate (External ef …) vargs` — whose arguments
`convert_external_args` cannot turn into `eventval`s. CompCert records external
calls in the trace as `Event_syscall` carrying `eventval`s, and the only pointer
`eventval` is `EVptr_global id ofs`: it must name a **global symbol**. A pointer
into the stack or into the heap has no symbol, so the call has no observable
representation and the interpreter is stuck. Both tools agree on the verdict:
undefined behaviour, exit 126, at the same step, with the same
`Stuck state:` / `Stuck subexpression:` / `ERROR:` diagnostics.

**Why the port cannot match it.** `Cexec`'s external-function oracle is a
*pure* function; it cannot print. `Interp.ml`'s can, and does: it formats and
prints what `printf` was asked to print, and *only then* discovers that the
arguments cannot be converted. Output that exists only as the side effect of a
call that then fails is outside what a pure oracle can express. Our driver
recovers what a `printf` printed by re-deriving it from the `Event_syscall` in
the trace — and here there is no event, precisely because the call failed.

**Prediction.** Let `T` be what that call would have printed: for `printf`, the
format string and the arguments are right there in the stuck state, so the
driver runs the same formatting machinery and reports `T` exactly; for any other
external there is no side effect and `T` is empty. Then

```
oracle stdout  =  our stdout  with T inserted immediately before the
                  "Stuck state:" line, and, when the call is stuck as an
                  expression redex, once more immediately before the
                  "Stuck subexpression:" line
```

— the second copy because `diagnose_stuck_expr` re-runs `step_expr` on the
offending subexpression, which runs the oracle a second time. A `Callstate`
redex is not re-run (`diagnose_stuck_state` only looks at `ExprState`s), so
there `T` appears once. That is what `DIVERGENCE-PREDICTED-BEFORE` says, and
`tools/difftest.sh` rebuilds the oracle's whole output from ours accordingly and
requires it to match, diagnostics modulo whitespace.

**Cases.** All three are recognised by the same rule; none of them is special-cased.

| file | how the unrepresentable pointer arises | predicted `T` |
|---|---|---|
| `printf_localptr.c` | `%s` on a stack array | `"abc\n"` |
| `printf_heapptr.c` | `%s` on a `malloc`'d buffer | `"hi\n"` |
| `printf_addrof_local.c` | `%p` on `&local` — the *argument* is what fails, whatever the conversion does with it | `"addr=<59+0>\n"` |

Note that the third prediction contains the block number CompCert assigns to
the local, so the check is tighter than it looks: it only passes if the two
tools agree on the memory layout as well.

The control case is in `tests/algo/base_convert.c`, which prints from a
*global* buffer: there the pointer does have a symbol, the call is
representable, and the two tools agree exactly.

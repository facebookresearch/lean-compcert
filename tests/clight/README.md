# tests/clight

This page documents only the extra coverage supplied by this corpus. The
project-wide porting and AST-oracle method is in [`DESIGN.md`](../../DESIGN.md).

A corpus that exists only for `tools/clightcheck.sh`, the AST comparison of our
`SimplExpr` + `SimplLocals` against the reference front end's.

The other corpora were written to exercise the *interpreter*, and between them
they leave three paths of those two passes untouched.  `passes.c` reaches them:

* `SimplExpr.make_normalize` — the value of an assignment to a bit field has to
  be renormalised to the field's width and signedness, by a mask for `_Bool`
  and unsigned fields and by a shift pair for signed ones.  It only appears
  when the assignment is used *for its value*, which no other test does.
* `Conventions1.parameter_needs_normalization` — on x86-64 System V every
  parameter is already normalized, so `SimplLocals.store_params` must not add
  an entry cast. The `char`/`short`/`_Bool` parameters exercise that ABI
  decision while being lifted to temporaries.
* `chunk_for_volatile_type` returning `None` on a *volatile bit field*: the
  volatile qualifier is ignored there, so no `EF_vload`/`EF_vstore` is emitted.
  `tests/c/volatile*.c` only cover the case where one is.

It also covers `Ederef'`/`Eaddrof'` folding, `Ecomma`, and `Eseqand`/`Eseqor`
in all three destinations.

There is no `main` and nothing is executed: the check is an AST comparison.

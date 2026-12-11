/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* Oracle test for x86/Builtins1.v.  CompCert fmin/fmax return the second
   operand on equality and on unordered comparisons. */
extern int printf(const char *, ...);

union bits64 { double d; unsigned long long u; };

static void show(const char *name, double value)
{
  union bits64 x;
  x.d = value;
  printf("%s %llx\n", name, x.u);
}

int main(void)
{
  union bits64 q1, q2, pz, nz;
  q1.u = 0x7ff8000000000011ULL;
  q2.u = 0xfff8000000000022ULL;
  pz.u = 0x0000000000000000ULL;
  nz.u = 0x8000000000000000ULL;

  show("min32", __builtin_fmin(3.0, 2.0));
  show("max12", __builtin_fmax(1.0, 2.0));
  show("min+0-0", __builtin_fmin(pz.d, nz.d));
  show("max-0+0", __builtin_fmax(nz.d, pz.d));
  show("minq1x", __builtin_fmin(q1.d, 2.0));
  show("maxxq2", __builtin_fmax(1.0, q2.d));
  show("minq1q2", __builtin_fmin(q1.d, q2.d));
  return 0;
}

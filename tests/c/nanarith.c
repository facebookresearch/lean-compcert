/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* Which NaN an arithmetic operation returns.  Flocq takes it from
   `binop_nan` / `unop_nan`, never from the hardware: the payload of the first
   NaN operand, else the negative default quiet NaN -- and the result is always
   quieted.  This is CompCert x86-64's policy.  Reaching it needs punning, since
   no C expression produces a NaN with a chosen payload. */
extern int printf(const char *, ...);

union u { double d; unsigned long long b; };
union f { float f; unsigned b; };

int main(void) {
  union u a, b, r;
  union f s, t, sr;

  a.b = 0x7ff8123456789abcULL;   /* quiet NaN, distinctive payload */
  b.b = 0xfff8000000000abcULL;   /* negative quiet NaN             */

  r.d = a.d + 1.0;   printf("q+1   %llx\n", r.b);
  r.d = 1.0 + a.d;   printf("1+q   %llx\n", r.b);   /* cons_pl order */
  r.d = a.d * b.d;   printf("q*q2  %llx\n", r.b);   /* first NaN wins */
  r.d = b.d - 2.0;   printf("n-2   %llx\n", r.b);   /* sign travels */
  r.d = a.d / a.d;   printf("q/q   %llx\n", r.b);
  r.d = __builtin_fsqrt(a.d);  printf("sqrtq %llx\n", r.b);  /* unop_nan */

  a.b = 0x7ff0000000000abcULL;   /* SIGNALLING NaN: bit 51 clear */
  r.d = a.d + 1.0;   printf("s+1   %llx\n", r.b);   /* chosen, then quieted */
  r.d = b.d + a.d;   printf("q+s   %llx\n", r.b);   /* first NaN wins */

  /* NaN results of *invalid operations* on non-NaN operands: `cons_pl` is
     empty, so the answer is default_nan_64, not the hardware's NaN. */
  r.d = 1.0 / 0.0;   r.d = r.d - r.d;  printf("i-i   %llx\n", r.b);
  r.d = 1.0 / 0.0;   r.d = r.d * 0.0;  printf("i*0   %llx\n", r.b);
  r.d = 0.0 / 0.0;                     printf("0/0   %llx\n", r.b);
  r.d = __builtin_fsqrt(-1.0);         printf("sqrt- %llx\n", r.b);

  /* binary32 */
  s.b = 0x7fc01234u;  t.b = 0xff801234u;
  sr.f = s.f + 1.0f;  printf("f q+1 %x\n", sr.b);
  sr.f = t.f + s.f;   printf("f s+q %x\n", sr.b);   /* t is signalling */
  sr.f = 0.0f / 0.0f; printf("f 0/0 %x\n", sr.b);

  /* conversions carry the payload both ways (of_single_nan / to_single_nan) */
  s.b = 0x7fc01234u;  r.d = (double) s.f;  printf("widen %llx\n", r.b);
  a.b = 0x7ff8123456789abcULL; sr.f = (float) a.d; printf("narro %x\n", sr.b);
  return 0;
}

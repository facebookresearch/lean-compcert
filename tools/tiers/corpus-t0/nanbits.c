/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* Sign-bit operations on NaNs and zeros, observed through their bit pattern.
   `Float.neg` and `Float.abs` are Flocq's `Bopp`/`Babs`: they touch the sign
   bit and nothing else, NaN payload included.  Lean's native `Float.neg`
   leaves a NaN's sign alone and `x < 0.0 ? -x : x` leaves `-0.0` alone, so
   CompCert/Lib/Floats.lean must not delegate to either.
   The single <-> double conversions (`Bconv` with `of_single_nan` /
   `to_single_nan`) quiet the NaN and shift its payload by 29 bits, which is
   also what the hardware does; the last lines pin that. */
extern int printf(const char *, ...);

union u { double d; unsigned long long b; };
union f { float f; unsigned b; };

int main(void) {
  union u q; union f s;
  q.d = 0.0 / 0.0;        printf("nan  bits=%llx  %f\n", q.b, q.d);
  q.d = -(0.0 / 0.0);     printf("-nan bits=%llx\n", q.b);
  q.d = (0.0/0.0) + 1.0;  printf("nan+1 bits=%llx\n", q.b);
  q.d = (0.0/0.0) * 2.0;  printf("nan*2 bits=%llx\n", q.b);
  s.f = (float)(0.0/0.0); printf("f32 nan bits=%x\n", s.b);
  q.d = 1.0/0.0;          printf("inf  bits=%llx %f\n", q.b, q.d);
  q.d = -1.0/0.0;         printf("-inf bits=%llx %f\n", q.b, q.d);
  q.d = -0.0;             printf("-0   bits=%llx %f\n", q.b, q.d);

  /* Babs on a negative zero, on a negative NaN, on a plain negative */
  q.d = __builtin_fabs(-0.0);          printf("fabs -0   bits=%llx\n", q.b);
  q.d = __builtin_fabs(-(0.0/0.0));    printf("fabs -nan bits=%llx\n", q.b);
  q.d = __builtin_fabs(-2.5);          printf("fabs -2.5 bits=%llx %f\n", q.b, q.d);
  s.f = __builtin_fabsf(-0.0f);        printf("fabsf -0   bits=%x\n", s.b);
  s.f = __builtin_fabsf(-(0.0f/0.0f)); printf("fabsf -nan bits=%x\n", s.b);
  s.f = __builtin_fabsf(-2.5f);        printf("fabsf -2.5 bits=%x\n", s.b);

  /* Bopp on a float32 NaN and on a float32 zero */
  s.f = -(0.0f/0.0f);     printf("f32 -nan bits=%x\n", s.b);
  s.f = -0.0f;            printf("f32 -0   bits=%x\n", s.b);
  s.f = -(-0.0f);         printf("f32 +0   bits=%x\n", s.b);

  /* conversions: a punned quiet NaN with a payload, both ways */
  s.b = 0x7fc12345;  q.d = (double) s.f;  printf("widen  bits=%llx\n", q.b);
  s.b = 0xffc12345;  q.d = (double) s.f;  printf("widen- bits=%llx\n", q.b);
  q.b = 0x7ff8123456789abcULL; s.f = (float) q.d; printf("narrow bits=%x\n", s.b);
  q.b = 0xfff8123456789abcULL; s.f = (float) q.d; printf("narrow- bits=%x\n", s.b);
  return 0;
}

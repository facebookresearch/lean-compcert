/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
int main(void) {
  float f = 16777217.0f;         /* not representable in binary32 */
  double d = f;
  double e = 1e300 * 1e300;      /* +inf */
  double z = -0.0;
  int i = (int) 2.9, j = (int) -2.9;
  long long l = (long long) 1e18;
  printf("%f %d %d\n", d, i, j);
  return (d == 16777216.0) + (e > 1e308) + (z == 0.0) + (int)(l / 1000000000000000000LL)
       + (int)((double)3 / 2);
}

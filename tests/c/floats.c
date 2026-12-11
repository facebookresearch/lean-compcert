/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
int main(void) {
  double a = 1.0, b = 3.0;
  double q = a / b;
  float f = 0.1f;
  double g = f;
  printf("%f %f\n", q, g);
  if (q * 3.0 == 1.0) return 1;
  double nan = 0.0 / 0.0;
  if (nan == nan) return 2;
  if (nan != nan) return (int)(q * 300.0);   /* 99 */
  return 3;
}

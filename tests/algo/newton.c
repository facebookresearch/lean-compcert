/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static double myabs(double x) { return x < 0 ? -x : x; }
static double sqrt_newton(double a) {
  double x = a > 1.0 ? a : 1.0;
  for (int i = 0; i < 60; i++) x = 0.5 * (x + a / x);
  return x;
}
int main(void) {
  for (int i = 1; i <= 5; i++) {
    double r = sqrt_newton((double) i);
    printf("sqrt(%d) = %f\n", i, r);
  }
  double e = myabs(sqrt_newton(2.0) * sqrt_newton(2.0) - 2.0);
  return e < 1e-12 ? 0 : 1;
}

/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int gcd(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }
static int gcdr(int a, int b) { return b == 0 ? a : gcdr(b, a % b); }
int main(void) {
  int s = 0;
  for (int a = 1; a <= 20; a++)
    for (int b = 1; b <= 20; b++) {
      int g = gcd(a, b);
      if (g != gcdr(a, b)) return 1;
      s += g;
    }
  printf("sum of gcds = %d, lcm(12,18) = %d\n", s, 12 / gcd(12, 18) * 18);
  return 0;
}

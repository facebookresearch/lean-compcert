/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
/* deterministic LCG, no library randomness */
static unsigned seed = 12345u;
static unsigned next(void) { seed = seed * 1103515245u + 12345u; return (seed >> 16) & 0x7fffu; }
int main(void) {
  int inside = 0, n = 20000;
  for (int i = 0; i < n; i++) {
    double x = (double) next() / 32768.0;
    double y = (double) next() / 32768.0;
    if (x * x + y * y <= 1.0) inside++;
  }
  double pi = 4.0 * (double) inside / (double) n;
  printf("pi ~ %f (%d/%d)\n", pi, inside, n);
  return (pi > 3.0 && pi < 3.3) ? 0 : 1;
}

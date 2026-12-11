/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
int main(void) {
  int best = 0, bestn = 0;
  for (int i = 1; i <= 1000; i++) {
    long long x = i; int steps = 0;
    while (x != 1) { x = (x % 2 == 0) ? x / 2 : 3 * x + 1; steps++; }
    if (steps > best) { best = steps; bestn = i; }
  }
  printf("longest chain below 1000: n=%d, %d steps\n", bestn, best);
  return (bestn == 871 && best == 178) ? 0 : 1;
}

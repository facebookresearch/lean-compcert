/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static char comp[200];
int main(void) {
  int n = 200, count = 0, last = 0;
  for (int i = 2; i < n; i++) {
    if (!comp[i]) { count++; last = i; for (int j = i*i; j < n; j += i) comp[j] = 1; }
  }
  printf("%d primes below %d, largest %d\n", count, n, last);
  return count == 46 ? 0 : 1;
}

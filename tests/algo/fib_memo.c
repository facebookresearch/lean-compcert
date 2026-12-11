/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static long long memo[64];
static char have[64];
static long long fib(int n) {
  if (n < 2) return n;
  if (have[n]) return memo[n];
  long long r = fib(n-1) + fib(n-2);
  memo[n] = r; have[n] = 1;
  return r;
}
int main(void) {
  for (int i = 0; i <= 60; i += 10) printf("fib(%d)=%lld\n", i, fib(i));
  return fib(60) == 1548008755920LL ? 0 : 1;
}

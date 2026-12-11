/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static unsigned long long modpow(unsigned long long b, unsigned long long e, unsigned long long m) {
  unsigned long long r = 1; b %= m;
  while (e) { if (e & 1ull) r = r * b % m; b = b * b % m; e >>= 1; }
  return r;
}
static int is_prime(unsigned n) {
  if (n < 2u) return 0;
  for (unsigned i = 2u; i * i <= n; i++) if (n % i == 0u) return 0;
  return 1;
}
int main(void) {
  printf("%llu %llu\n", modpow(2, 100, 1000000007ull), modpow(3, 0, 7));
  /* Fermat check on a prime */
  int ok = 1;
  for (unsigned a = 2u; a < 10u; a++) if (modpow(a, 100, 101) != 1ull) ok = 0;
  printf("fermat101=%d prime97=%d prime91=%d\n", ok, is_prime(97u), is_prime(91u));
  return ok ? 0 : 1;
}

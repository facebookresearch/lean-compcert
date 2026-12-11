/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

int main(void) {
  double a = __builtin_fabs(-3.5);
  unsigned b = __builtin_bswap32(0x01020304u);
  unsigned long long c = __builtin_bswap64(1ULL);
  return (int) a + (b == 0x04030201u) + (c == 0x0100000000000000ULL);
}

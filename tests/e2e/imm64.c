/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* e2e regression: 64-bit constants that do not fit in a signed 32-bit
   immediate go to the literal pool (cmpq/addq/andq/... L(%rip)). */
#include <stdio.h>

long long table[4] = { 1, 1548008755920LL, -5, 0x123456789abcLL };

int main(void) {
  long long acc = 0;
  for (int i = 0; i < 4; i++) {
    long long v = table[i];
    if (v == 1548008755920LL) acc += 0x100000000LL;
    acc += v & 0xff00ff00ff00LL;
    acc ^= 0x5555555555LL;
  }
  printf("%lld\n", acc);
  return (int)(acc & 0x7f);
}

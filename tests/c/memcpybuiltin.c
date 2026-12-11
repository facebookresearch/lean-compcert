/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
struct big { long long a[4]; };
static struct big src, dst;
static char cs[16], cd[16];
int main(void) {
  for (int i = 0; i < 4; i++) src.a[i] = 1000 + i;
  __builtin_memcpy_aligned(&dst, &src, sizeof(struct big), 8);
  for (int i = 0; i < 16; i++) cs[i] = (char)('a' + i);
  __builtin_memcpy_aligned(cd, cs, 16, 1);
  printf("%lld %lld %c%c\n", dst.a[0], dst.a[3], cd[0], cd[15]);
  return 0;
}

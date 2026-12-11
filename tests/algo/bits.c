/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int popcount(unsigned x) { int n = 0; while (x) { n += x & 1u; x >>= 1; } return n; }
static unsigned reverse_bits(unsigned x) {
  unsigned r = 0;
  for (int i = 0; i < 32; i++) { r = (r << 1) | (x & 1u); x >>= 1; }
  return r;
}
int main(void) {
  unsigned x = 0xDEADBEEFu;
  printf("pop=%d rev=%x lowbit=%u\n", popcount(x), reverse_bits(x), x & (unsigned)(-(int)x));
  int s = 0;
  for (unsigned i = 0; i < 256u; i++) s += popcount(i);
  printf("sum popcount 0..255 = %d\n", s);
  return s == 1024 ? 0 : 1;
}

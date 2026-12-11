/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
/* 100! computed as an array of base-10^4 limbs */
#define L 40
static unsigned d[L];
int main(void) {
  d[0] = 1;
  for (unsigned k = 2; k <= 100u; k++) {
    unsigned carry = 0;
    for (int i = 0; i < L; i++) {
      unsigned long long v = (unsigned long long) d[i] * k + carry;
      d[i] = (unsigned)(v % 10000ull);
      carry = (unsigned)(v / 10000ull);
    }
  }
  int top = L - 1;
  while (top > 0 && d[top] == 0) top--;
  printf("%u", d[top]);
  for (int i = top - 1; i >= 0; i--) printf("%04u", d[i]);
  printf("\n");
  int digits = 0;
  for (int i = 0; i <= top; i++) { unsigned v = d[i]; while (v) { digits++; v /= 10; } }
  return 0;
}

/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static void emit(unsigned v, unsigned base, char *out) {
  static const char *digits = "0123456789abcdef";
  char tmp[40]; int n = 0;
  if (v == 0) tmp[n++] = '0';
  while (v) { tmp[n++] = digits[v % base]; v /= base; }
  int k = 0;
  while (n) out[k++] = tmp[--n];
  out[k] = 0;
}
static char b[40];   /* global: ccomp -interp cannot pass a *stack* pointer
                        to printf, since the trace can only record symbols */
int main(void) {
  unsigned vs[4] = {0u, 255u, 4096u, 3735928559u};
  for (int i = 0; i < 4; i++) {
    emit(vs[i], 2, b); printf("%s|", b);
    emit(vs[i], 8, b); printf("%s|", b);
    emit(vs[i], 16, b); printf("%s\n", b);
  }
  return 0;
}

/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static char out[64];
static int encode(const char *s, char *o) {
  int k = 0;
  while (*s) {
    char c = *s; int n = 0;
    while (*s == c) { s++; n++; }
    o[k++] = c;
    if (n >= 10) { o[k++] = (char)('0' + n / 10); }
    o[k++] = (char)('0' + n % 10);
  }
  o[k] = 0;
  return k;
}
int main(void) {
  int k = encode("aaabbbbccccccccccd", out);
  printf("%s (%d)\n", out, k);
  return 0;
}

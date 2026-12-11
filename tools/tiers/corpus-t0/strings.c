/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static unsigned len(const char *s) { unsigned n = 0; while (*s) { n++; s++; } return n; }
static int cmp(const char *a, const char *b) {
  while (*a && *a == *b) { a++; b++; }
  return (int)(unsigned char)*a - (int)(unsigned char)*b;
}
char buf[8] = "abc";
int main(void) {
  const char *s = "hello";
  printf("%s|%s|%d\n", s, buf, (int) len(s));
  buf[3] = 'd'; buf[4] = 0;
  return (int) len(buf) + (cmp("a","b") < 0) + (cmp("b","a") > 0) + (cmp("x","x") == 0);
}

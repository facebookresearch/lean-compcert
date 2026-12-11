/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static unsigned slen(const char *s) { unsigned n = 0; while (s[n]) n++; return n; }
static int palindrome(const char *s) {
  int i = 0, j = (int) slen(s) - 1;
  while (i < j) { if (s[i] != s[j]) return 0; i++; j--; }
  return 1;
}
/* naive substring search */
static int find(const char *h, const char *n) {
  int hl = (int) slen(h), nl = (int) slen(n);
  for (int i = 0; i + nl <= hl; i++) {
    int k = 0;
    while (k < nl && h[i+k] == n[k]) k++;
    if (k == nl) return i;
  }
  return -1;
}
static char buf[16] = "abcdef";   /* global, see base_convert.c */
int main(void) {
  int n = (int) slen(buf);
  for (int i = 0; i < n / 2; i++) { char t = buf[i]; buf[i] = buf[n-1-i]; buf[n-1-i] = t; }
  printf("%s %d %d %d %d\n", buf, palindrome("racecar"), palindrome("abca"),
         find("hello world", "o w"), find("abc", "z"));
  return 0;
}

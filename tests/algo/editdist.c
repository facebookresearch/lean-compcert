/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int d[16][16];
static unsigned slen(const char *s) { unsigned n = 0; while (s[n]) n++; return n; }
static int mn(int a, int b, int c) { int m = a < b ? a : b; return m < c ? m : c; }
int main(void) {
  const char *a = "kitten", *b = "sitting";
  int m = (int) slen(a), n = (int) slen(b);
  for (int i = 0; i <= m; i++) d[i][0] = i;
  for (int j = 0; j <= n; j++) d[0][j] = j;
  for (int i = 1; i <= m; i++)
    for (int j = 1; j <= n; j++)
      d[i][j] = mn(d[i-1][j] + 1, d[i][j-1] + 1, d[i-1][j-1] + (a[i-1] != b[j-1]));
  printf("edit(%s,%s)=%d\n", a, b, d[m][n]);
  return d[m][n] == 3 ? 0 : 1;
}

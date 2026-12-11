/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int dp[16][16];
static unsigned slen(const char *s) { unsigned n = 0; while (s[n]) n++; return n; }
int main(void) {
  const char *a = "AGGTAB", *b = "GXTXAYB";
  int m = (int) slen(a), n = (int) slen(b);
  for (int i = m - 1; i >= 0; i--)
    for (int j = n - 1; j >= 0; j--)
      dp[i][j] = (a[i] == b[j]) ? dp[i+1][j+1] + 1
                                : (dp[i+1][j] > dp[i][j+1] ? dp[i+1][j] : dp[i][j+1]);
  printf("lcs(%s,%s) = %d\n", a, b, dp[0][0]);
  return dp[0][0] == 4 ? 0 : 1;
}

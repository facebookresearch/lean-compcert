/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
int main(void) {
  int w[6] = {2, 3, 4, 5, 9, 7};
  int v[6] = {3, 4, 5, 8, 10, 7};
  int cap = 20, dp[21];
  for (int c = 0; c <= cap; c++) dp[c] = 0;
  for (int i = 0; i < 6; i++)
    for (int c = cap; c >= w[i]; c--) {
      int cand = dp[c - w[i]] + v[i];
      if (cand > dp[c]) dp[c] = cand;
    }
  printf("best value = %d\n", dp[cap]);
  return 0;
}

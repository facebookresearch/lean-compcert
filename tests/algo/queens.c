/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int col[8], n = 8, sols = 0;
static int ok(int r, int c) {
  for (int i = 0; i < r; i++) {
    int d = col[i] - c;
    if (d == 0 || d == r - i || d == i - r) return 0;
  }
  return 1;
}
static void solve(int r) {
  if (r == n) { sols++; return; }
  for (int c = 0; c < n; c++) if (ok(r, c)) { col[r] = c; solve(r + 1); }
}
int main(void) { solve(0); printf("%d solutions\n", sols); return sols == 92 ? 0 : 1; }

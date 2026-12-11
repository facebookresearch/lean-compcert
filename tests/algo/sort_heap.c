/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static void sift(int *a, int n, int i) {
  for (;;) {
    int l = 2*i+1, r = 2*i+2, m = i;
    if (l < n && a[l] > a[m]) m = l;
    if (r < n && a[r] > a[m]) m = r;
    if (m == i) return;
    int t = a[i]; a[i] = a[m]; a[m] = t; i = m;
  }
}
int main(void) {
  int a[11] = {4, 10, 3, 5, 1, 8, 2, 9, 7, 6, 0};
  int n = 11;
  for (int i = n/2 - 1; i >= 0; i--) sift(a, n, i);
  for (int i = n - 1; i > 0; i--) { int t = a[0]; a[0] = a[i]; a[i] = t; sift(a, i, 0); }
  for (int i = 0; i < n; i++) printf("%d", a[i]);
  printf("\n");
  return 0;
}

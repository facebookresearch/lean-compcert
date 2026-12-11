/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int a[5] = {1,2,3,4,5};
static int count = 0, checksum = 0;
static void perm(int k, int n) {
  if (k == n) {
    count++;
    int v = 0;
    for (int i = 0; i < n; i++) v = v * 10 + a[i];
    checksum ^= v;
    if (count <= 3) { for (int i = 0; i < n; i++) printf("%d", a[i]); printf(" "); }
    return;
  }
  for (int i = k; i < n; i++) {
    int t = a[k]; a[k] = a[i]; a[i] = t;
    perm(k + 1, n);
    t = a[k]; a[k] = a[i]; a[i] = t;
  }
}
int main(void) { perm(0, 5); printf("\ncount=%d checksum=%d\n", count, checksum); return count == 120 ? 0 : 1; }

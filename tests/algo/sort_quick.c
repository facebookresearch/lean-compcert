/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static void swap(int *x, int *y) { int t = *x; *x = *y; *y = t; }
static void quick(int *a, int lo, int hi) {
  if (lo >= hi) return;
  int p = a[hi], i = lo - 1;
  for (int j = lo; j < hi; j++) if (a[j] <= p) { i++; swap(&a[i], &a[j]); }
  swap(&a[i+1], &a[hi]);
  quick(a, lo, i); quick(a, i + 2, hi);
}
int main(void) {
  int a[12] = {42, 7, 19, 3, 55, 1, 88, 23, 6, 71, 12, 34};
  quick(a, 0, 11);
  for (int i = 0; i < 12; i++) printf("%d ", a[i]);
  printf("\n");
  return 0;
}

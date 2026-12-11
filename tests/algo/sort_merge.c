/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int tmp[16];
static void msort(int *a, int lo, int hi) {
  if (hi - lo < 2) return;
  int mid = (lo + hi) / 2;
  msort(a, lo, mid); msort(a, mid, hi);
  int i = lo, j = mid, k = lo;
  while (i < mid && j < hi) tmp[k++] = (a[i] <= a[j]) ? a[i++] : a[j++];
  while (i < mid) tmp[k++] = a[i++];
  while (j < hi) tmp[k++] = a[j++];
  for (k = lo; k < hi; k++) a[k] = tmp[k];
}
int main(void) {
  int a[16] = {9,8,7,6,5,4,3,2,1,0,15,14,13,12,11,10};
  msort(a, 0, 16);
  for (int i = 0; i < 16; i++) printf("%d ", a[i]);
  printf("\n");
  return 0;
}

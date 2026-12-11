/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int bsearch_(const int *a, int n, int x) {
  int lo = 0, hi = n - 1;
  while (lo <= hi) {
    int mid = lo + (hi - lo) / 2;
    if (a[mid] == x) return mid;
    if (a[mid] < x) lo = mid + 1; else hi = mid - 1;
  }
  return -1;
}
int main(void) {
  int a[9] = {1, 3, 5, 7, 9, 11, 13, 15, 17};
  for (int x = 0; x <= 18; x++) printf("%d:%d ", x, bsearch_(a, 9, x));
  printf("\n");
  return 0;
}

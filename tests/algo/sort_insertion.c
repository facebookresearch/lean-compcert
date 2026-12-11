/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static void insertion(int *a, int n) {
  for (int i = 1; i < n; i++) {
    int k = a[i], j = i - 1;
    while (j >= 0 && a[j] > k) { a[j+1] = a[j]; j--; }
    a[j+1] = k;
  }
}
int main(void) {
  int a[8] = {-3, 7, 0, 7, -1, 12, 4, -9};
  insertion(a, 8);
  for (int i = 0; i < 8; i++) printf("%d,", a[i]);
  printf("\n");
  return 0;
}

/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static void bubble(int *a, int n) {
  for (int i = 0; i < n - 1; i++)
    for (int j = 0; j < n - 1 - i; j++)
      if (a[j] > a[j+1]) { int t = a[j]; a[j] = a[j+1]; a[j+1] = t; }
}
int main(void) {
  int a[10] = {5, 3, 8, 1, 9, 2, 7, 4, 6, 0};
  bubble(a, 10);
  for (int i = 0; i < 10; i++) printf("%d ", a[i]);
  printf("\n");
  return a[0] == 0 && a[9] == 9 ? 0 : 1;
}

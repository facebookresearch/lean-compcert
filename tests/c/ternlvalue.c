/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
int main(void) {
  int a = 1, b = 2, c = 3;
  int r = (a ? b : c) + (a > 1 ? b++ : c++) + (a, b, c);
  int d = 0;
  d += (a ? 10 : 20), d += (b ? 1 : 2);
  printf("%d %d %d %d\n", r, a, b, c);
  printf("%d\n", d);
  return 0;
}

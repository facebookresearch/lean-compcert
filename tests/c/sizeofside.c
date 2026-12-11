/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int calls = 0;
static int f(void) { calls++; return 1; }
int main(void) {
  int n = (int) sizeof(f());          /* operand not evaluated */
  int m = (int) sizeof(int[3]);
  printf("%d %d %d\n", n, m, calls);
  return 0;
}

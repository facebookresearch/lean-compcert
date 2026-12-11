/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int add(int a, int b) { return a + b; }
static int sub(int a, int b) { return a - b; }
static int mul(int a, int b) { return a * b; }
static int (*ops[3])(int, int) = {add, sub, mul};
int main(void) {
  int r = 0;
  for (int i = 0; i < 3; i++) r += ops[i](7, 3);
  printf("%d %d\n", r, ops[2](ops[0](2,3), ops[1](9,4)));
  return 0;
}

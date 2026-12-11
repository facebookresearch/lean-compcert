/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
int target[8] = {0,1,2,3,4,5,6,7};
int *p1 = target;
int *p2 = &target[3];
int *p3 = target + 5;
char msg[6] = "hello";
char *m = msg + 2;
struct s { int *q; char *c; int n; };
struct s gs = { &target[1], msg, 42 };
int main(void) {
  printf("%d %d %d %s %d %s %d\n", *p1, *p2, *p3, m, *gs.q, gs.c, gs.n);
  printf("%d %d\n", (int)(p2 - p1), (int)(p3 - target));
  return 0;
}

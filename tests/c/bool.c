/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
int main(void) {
  _Bool a = 5, b = 0;
  int c = a + b, d = a && b, e = !a;
  _Bool f = 2.5, g = (_Bool)(void*)0;
  printf("%d %d %d %d %d %d\n", (int)a, c, d, e, (int)f, (int)g);
  return 0;
}

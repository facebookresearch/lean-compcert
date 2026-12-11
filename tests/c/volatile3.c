/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
volatile int v1 = 1;
volatile char v2 = 'x';
volatile double v3 = 2.5;
int main(void) {
  int s = 0;
  for (int i = 0; i < 3; i++) { s += v1; v1 = v1 + 1; }
  v2 = (char)(v2 + 1);
  v3 = v3 * 2.0;
  printf("%d %c %f\n", s, v2, v3);
  return v1;
}

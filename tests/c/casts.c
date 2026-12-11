/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

int main(void) {
  int i = 300;
  char c = (char) i;            /* 44 */
  unsigned char uc = (unsigned char) i;
  short s = (short) 70000;      /* 4464 */
  unsigned u = (unsigned) -1;
  long long l = (long long) -1;
  double d = 3.99;
  int t = (int) d;              /* 3 */
  float f = (float) 1.5;
  return c + uc + (s / 100) + (int)(u >> 28) + (int) l + t + (int) f;
}

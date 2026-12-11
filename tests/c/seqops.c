/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

int side(int *p, int v) { *p = v; return v; }
int main(void) {
  int x = 0;
  int a = (x = 1, x + 1);          /* comma */
  int b = (a > 1) && (x == 1);     /* seqand */
  int c = (a > 100) || (x == 1);   /* seqor */
  int d = a > 1 ? 10 : 20;         /* conditional */
  int e = 0; e += 5; e -= 2; e *= 3; e /= 2;
  int f = e++; int g = ++e;
  return a + b + c + d + e + f + g;
}

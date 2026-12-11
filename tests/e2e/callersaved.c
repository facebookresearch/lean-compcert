/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* e2e regression: values live in caller-saved registers across printf
   (the port compiles printf as a builtin that preserves every register;
   the printer's call bridge must save and restore them). */
#include <stdio.h>

int main(void) {
  int a = 1, b = 2, c = 3, d = 4, e = 5, f = 6, g = 7, h = 8;
  double x = 1.5, y = 2.5, z = 3.5;
  for (int i = 0; i < 3; i++) {
    printf("%d %g\n", i, x);
    a += b; b += c; c += d; d += e; e += f; f += g; g += h; h += a;
    x += y; y += z; z += x;
  }
  printf("%d %d %d %d %d %d %d %d %g %g %g\n", a, b, c, d, e, f, g, h, x, y, z);
  return (a + b + c + d + e + f + g + h) & 0x7f;
}

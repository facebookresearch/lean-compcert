/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* e2e regression (review pe2e-review2, probe p9): two jump tables in one function are
   printed in CompCert's order (most recent first). */
#include <stdio.h>
int two(int a, int b) {
  int r = 0;
  switch (a) { case 0: r = 5; break; case 1: r = 9; break; case 2: r = 13; break; case 3: r = 17; break;
    case 4: r = 21; break; case 5: r = 25; break; case 6: r = 29; break; }
  switch (b) { case 0: r += 100; break; case 1: r += 200; break; case 2: r += 300; break; case 3: r += 400; break;
    case 4: r += 500; break; case 5: r += 600; break; case 6: r += 700; break; }
  return r;
}
int main(void) { int s = 0; for (int i = 0; i < 8; i++) for (int j = 0; j < 8; j++) s += two(i, j) * (i + 1); printf("%d\n", s); return 0; }

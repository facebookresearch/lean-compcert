/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* e2e regression: dense switches compile to jump tables (Pjmptbl), printed
   with a table of relative offsets in .rodata. */
#include <stdio.h>

static int classify(int c) {
  switch (c) {
  case 0: return 10;
  case 1: return 21;
  case 2: return 32;
  case 3: return 43;
  case 4: return 54;
  case 5: return 65;
  case 6: return 76;
  case 7: return 87;
  case 8: return 98;
  default: return -1;
  }
}

int main(void) {
  int sum = 0;
  for (int i = -2; i < 12; i++) sum = sum * 3 + classify(i);
  printf("%d\n", sum);
  return sum & 0x7f;
}

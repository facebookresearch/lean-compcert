/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

int main(void) {
  int a = -8;
  unsigned b = 0x80000000u;
  long long c = -1LL;
  return (a >> 1) + (int)(b >> 31) + (int)(c >> 40) + (1 << 4) + (int)((unsigned)-1 >> 28);
}

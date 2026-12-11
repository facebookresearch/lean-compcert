/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

int g[5] = {1, 2, 3, 4, 5};
int main(void) {
  int a[4]; int i, s = 0;
  for (i = 0; i < 4; i++) a[i] = i * i;
  for (i = 0; i < 4; i++) s += a[i];
  for (i = 0; i < 5; i++) s += g[i];
  int *p = a; p += 2;
  return s + *p;   /* 14 + 15 + 4 = 33 */
}

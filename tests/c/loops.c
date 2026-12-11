/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

int main(void) {
  int i, s = 0;
  for (i = 0; i < 10; i++) s += i;
  int n = 5, f = 1;
  while (n > 0) { f *= n; n--; }
  int k = 0;
  do { k++; } while (k < 3);
  return s + f + k;   /* 45 + 120 + 3 = 168 */
}

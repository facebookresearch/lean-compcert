/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

static int bump(int x) { return x + 1; }

int main(void) {
  int a[3] = {1, 2, 3};
  int i = 0;
  int sum = 0;
  while (i < 3) {
    sum += bump(a[i]);
    i++;
  }
  return sum;
}

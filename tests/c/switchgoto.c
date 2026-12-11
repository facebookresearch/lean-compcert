/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

int main(void) {
  int i, s = 0;
  for (i = 0; i < 6; i++) {
    switch (i) {
      case 0: s += 1; break;
      case 1:
      case 2: s += 10; break;
      case 3: s += 100;   /* fallthrough */
      case 4: s += 1000; break;
      default: s += 10000;
    }
  }
  int n = 0;
again:
  n++;
  if (n < 4) goto again;
  return s + n;
}

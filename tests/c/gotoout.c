/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
int main(void) {
  int s = 0;
  for (int i = 0; i < 5; i++) { for (int j = 0; j < 5; j++) { if (i*j > 6) goto done; s += i*j; } }
done:
  printf("%d\n", s);
  { int k = 0; again: k++; if (k < 3) goto again; printf("%d\n", k); }
  return 0;
}

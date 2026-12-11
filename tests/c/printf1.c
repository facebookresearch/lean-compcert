/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
int main(void) {
  printf("hello %d %u %x %c %s\n", -5, 7u, 255, 'A', "world");
  printf("%d\n", printf("ab\n"));
  return 0;
}

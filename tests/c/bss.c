/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int big[4096];          /* Init_space: zero-initialised bss */
static char zeros[100000];
int main(void) {
  int s = 0;
  for (int i = 0; i < 4096; i++) s += big[i];
  big[4095] = 7;
  for (int i = 0; i < 100000; i += 9999) s += zeros[i];
  printf("%d %d %d\n", s, big[4095], (int)sizeof zeros);
  return 0;
}

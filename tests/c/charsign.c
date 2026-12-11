/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static char s[4] = {(char)200, (char)-1, 'a', 0};
int main(void) {
  int a = s[0], b = s[1];
  unsigned char u = (unsigned char) s[0];
  printf("%d %d %u %d\n", a, b, u, (int)(char)300);
  return 0;
}

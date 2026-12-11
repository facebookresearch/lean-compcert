/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int sum2(int m[][4], int rows) {
  int s = 0;
  for (int i = 0; i < rows; i++) for (int j = 0; j < 4; j++) s += m[i][j];
  return s;
}
int main(void) {
  int m[3][4];
  for (int i = 0; i < 3; i++) for (int j = 0; j < 4; j++) m[i][j] = i * 4 + j;
  int *flat = &m[0][0];
  printf("%d %d %d\n", sum2(m, 3), flat[7], (int)(sizeof m / sizeof m[0]));
  return 0;
}

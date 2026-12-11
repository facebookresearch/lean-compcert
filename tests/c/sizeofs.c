/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

struct s { char c; int i; double d; };
union u { char c[9]; int i; };
int main(void) {
  return (int)(sizeof(char) + sizeof(short) + sizeof(int) + sizeof(long)
             + sizeof(long long) + sizeof(float) + sizeof(double)
             + sizeof(void *) + sizeof(struct s) + sizeof(union u)
             + sizeof(int[3]) + _Alignof(struct s) + _Alignof(double));
}

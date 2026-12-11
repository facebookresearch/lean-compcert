/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

union u { int i; unsigned char b[4]; float f; };
int main(void) {
  union u v;
  v.i = 0x01020304;
  int s = v.b[0] + v.b[1] + v.b[2] + v.b[3];
  v.f = 1.0f;
  return s + (v.i == 0x3f800000);
}

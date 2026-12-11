/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
struct s { int a; char b; double d; };
int main(void) {
  struct s v;
  v.a = 1;
  return v.a + (int)v.b;   /* reads an uninitialised field: UB */
}

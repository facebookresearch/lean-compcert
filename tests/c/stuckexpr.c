/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* A stuck expression with some structure: `diagnose_stuck_expr` must find the
   out-of-bounds load inside it, and the pretty-printer must reproduce the
   cast, the parentheses, the field access and the reduced <loc ...> form. */
struct P { int x, y; };
int arr[3] = {1,2,3};
struct P p = {4,5};
int main(void) {
  int i = 5, z = 0;
  return (short)(arr[i] + p.x) * (i / z);
}

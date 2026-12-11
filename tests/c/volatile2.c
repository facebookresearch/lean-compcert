/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* Float-valued observable events: `print_eventval` prints them with OCaml's
   "%.15F", which is not Lean's default float syntax. */
volatile float vf = 1.5f;
volatile double vd = 0.1;

int main(void) {
  float a = vf;
  double b = vd;
  vf = a + 0.25f;
  vd = b * 3.0;
  return (int) (vd * 10.0);   /* 3 */
}

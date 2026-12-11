/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* e2e regression (review pe2e-review2, probe p7): an ISO C99 inline definition (inline,
   neither static nor extern) provides no external definition: CompCert prints
   no code for it (PrintAsm, atom_is_iso_inline_definition).  Here the call is
   inlined, so the unit links alone; linked with a unit that defines sq, the
   port's former output failed with "multiple definition of sq". */
#include <stdio.h>
inline int sq(int x) { return x * x; }
static inline int cube(int x) { return x * x * x; }
int main(void) {
  printf("%d %d\n", sq(7), cube(3));
  return 0;
}

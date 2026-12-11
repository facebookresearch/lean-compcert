/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* e2e regression: float negation and absolute value use the masks
   __negd_mask/__absd_mask/__negs_mask/__abss_mask. */
#include <stdio.h>
#include <math.h>

int main(void) {
  double d = 2.75; float f = -1.25f;
  volatile double vd = d; volatile float vf = f;
  double nd = -vd; float nf = -vf;
  printf("%g %g %g %g\n", nd, (double)nf, fabs(nd), (double)fabsf(nf));
  return 0;
}

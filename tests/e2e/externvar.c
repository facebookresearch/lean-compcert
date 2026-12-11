/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* e2e regression: extern variables of the C library (stdout, errno) must be
   referenced, not defined locally (printer bug fixed on scm/port-e2e). */
#include <stdio.h>
#include <errno.h>
#include <stdlib.h>

int main(void) {
  fputs("hello through stdout\n", stdout);
  errno = 0;
  strtol("99999999999999999999999", NULL, 10);
  printf("errno is ERANGE: %d\n", errno == ERANGE);
  fflush(stdout);
  return 0;
}

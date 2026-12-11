/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* e2e regression (review pe2e-review2, probe p10): wide string literals with an inner
   zero element must not go to a mergeable string section (the linker splits
   "aMS" sections at zero elements). */
#include <stdio.h>
const int *a = (const int *)L"ner";
const int *b = (const int *)L"in\0ner";
const char *c = "zzz";
const int *d = (const int *)L"xy\0ner";
int main(void) {
  printf("%d %d %d %d %d %d\n", b[3], b[4], b[5], d[3], d[4], d[5]);
  return b[3] == 'n' && d[3] == 'n' ? 0 : 1;
}

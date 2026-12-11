/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
extern void *malloc(unsigned long);
/* Same class as printf_localptr.c: the pointer designates a heap block, which
   has no global symbol either, so the call has no `eventval` representation. */
int main(void) {
  char *p = (char *) malloc(4);
  p[0] = 'h'; p[1] = 'i'; p[2] = 0;
  printf("%s\n", p);
  return 0;
}

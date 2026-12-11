/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern void *malloc(unsigned long);
extern void free(void *);
int main(void) {
  int *p = (int *) malloc(4 * sizeof(int));
  int i, s = 0;
  for (i = 0; i < 4; i++) p[i] = i + 1;
  for (i = 0; i < 4; i++) s += p[i];
  free(p);
  return s;   /* 10 */
}

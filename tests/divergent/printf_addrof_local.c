/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
/* Same class again, reached through `%p` rather than `%s`: the *argument*
   is what cannot be represented, whatever the conversion does with it. */
int main(void) {
  int x = 7;
  printf("addr=%p\n", (void *) &x);
  return 0;
}

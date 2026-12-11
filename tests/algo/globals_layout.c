/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
/* Pins the global memory layout: block numbers and offsets are observable
   through %p for pointers that do have a symbol, so this checks that the two
   interpreters allocate globals in the same order and at the same offsets. */
int ga = 1;
int gb[4] = {1,2,3,4};
struct s { char c; int i; double d; } gs = {'x', 7, 1.5};
char gstr[8] = "abc";
int main(void) {
  printf("%p %p %p %p\n", (void *) &ga, (void *) &gb[2], (void *) &gs.i, (void *) gstr);
  printf("%d %d %d\n", (int)(sizeof gb), (int)(sizeof gs), (int)(sizeof gstr));
  return 0;
}

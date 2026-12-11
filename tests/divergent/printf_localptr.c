/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
/* CompCert's reference interpreter records external calls as traces of
   `eventval`s, and a pointer eventval must name a *global* symbol.  Passing a
   pointer into the stack to printf therefore has no observable-event
   representation and the interpreter is stuck.  Both tools must agree. */
int main(void) {
  char local[8] = "abc";
  printf("%s\n", local);
  return 0;
}

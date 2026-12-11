/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* An entry point that is not `int main(void)`: `fixup_main` synthesises a
   `%main%` wrapper that calls it with zeroed arguments.  The wrapper is
   prepended to the definitions, so every global block is shifted by one. */
extern int printf(const char *, ...);

int g = 11;

int main(int argc, char **argv) {
  printf("argc=%d argv=%d g=%d\n", argc, argv == 0, g);
  return argc + g;   /* 11 */
}

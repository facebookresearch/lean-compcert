/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* `void main(void)`: `fixup_main` wraps it in `%main%` as `main(); return 0;`,
   so the program exits 0 whatever it computes. */
extern int printf(const char *, ...);

void main(void) { printf("void main\n"); }

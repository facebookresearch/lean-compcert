/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int f(int n) { return n == 0 ? 0 : 1 + f(n - 1); }
int main(void) { printf("%d\n", f(20000)); return 0; }

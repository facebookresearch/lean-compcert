/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

static int fib(int n) { return n < 2 ? n : fib(n-1) + fib(n-2); }
static int add3(int a, int b, int c) { return a + b + c; }
int main(void) { return fib(10) + add3(1, 2, 3); }   /* 55 + 6 = 61 */

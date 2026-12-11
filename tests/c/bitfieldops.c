/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
struct s { unsigned a : 3; int b : 5; unsigned c : 1; };
static struct s g;
int main(void) {
  g.a = 0; g.b = 0; g.c = 0;
  g.a += 7; g.a += 1;          /* wraps in 3 bits */
  g.b = 15; g.b += 1;          /* wraps to -16 in 5 signed bits */
  g.c = 1; g.c++;
  printf("%u %d %u\n", g.a, g.b, g.c);
  return 0;
}

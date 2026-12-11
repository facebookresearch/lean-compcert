/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

struct inner { int a; char b; };
struct outer { struct inner i[2]; int t; };
int gi = 7;
int *gp = &gi;
struct outer go = { { {1,'x'}, {2,'y'} }, 99 };
int main(void) {
  struct outer o;
  o.i[0].a = 3; o.i[0].b = 'z'; o.i[1].a = 4; o.i[1].b = 'w'; o.t = 5;
  struct outer c = o;
  return c.i[0].a + c.i[1].a + c.t + go.i[0].a + go.i[1].a + (go.t/9) + *gp
       + (int)(c.i[0].b - 'z');
}

/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

struct point { int x; int y; };
union u { int i; char c[4]; };
struct point gp = { 3, 4 };
int main(void) {
  struct point p; p.x = 10; p.y = 20;
  struct point q = p;          /* struct assignment: By_copy */
  union u v; v.i = 0x01020304;
  struct point *r = &p;
  return q.x + q.y + gp.x + gp.y + r->y + v.c[0];
}

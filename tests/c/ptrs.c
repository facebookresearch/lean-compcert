/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

struct node { int v; struct node *next; };
static int twice(int x) { return 2 * x; }
static int thrice(int x) { return 3 * x; }
int main(void) {
  int a[6] = {0,1,2,3,4,5};
  int *p = &a[1], *q = &a[4];
  long d = q - p;                    /* pointer difference: 3 */
  int cmp = (p < q) + (p != q) + (p == p);
  int (*fp)(int) = twice;
  int s = fp(5);
  fp = thrice; s += fp(5);
  struct node n2 = {20, 0};
  struct node n1 = {10, &n2};
  struct node *r = &n1;
  int t = r->v + r->next->v;
  int *arr[2]; arr[0] = p; arr[1] = q;
  return (int)d + cmp + s + t + (*arr[1] - *arr[0]);
}

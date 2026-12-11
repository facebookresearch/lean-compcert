/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
extern void *malloc(unsigned long);
struct t { int v; struct t *l, *r; };
static struct t *ins(struct t *n, int v) {
  if (!n) { struct t *m = (struct t *) malloc(sizeof(struct t)); m->v = v; m->l = m->r = 0; return m; }
  if (v < n->v) n->l = ins(n->l, v); else if (v > n->v) n->r = ins(n->r, v);
  return n;
}
static void inorder(struct t *n) { if (!n) return; inorder(n->l); printf("%d ", n->v); inorder(n->r); }
static int height(struct t *n) {
  if (!n) return 0;
  int a = height(n->l), b = height(n->r);
  return 1 + (a > b ? a : b);
}
int main(void) {
  int xs[9] = {50, 30, 70, 20, 40, 60, 80, 35, 45};
  struct t *root = 0;
  for (int i = 0; i < 9; i++) root = ins(root, xs[i]);
  inorder(root);
  printf("\nheight=%d\n", height(root));
  return 0;
}

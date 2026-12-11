/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
struct rec { int key; char tag; };
typedef int (*cmp_t)(const struct rec *, const struct rec *);
static int by_key(const struct rec *a, const struct rec *b) { return a->key - b->key; }
static int by_tag(const struct rec *a, const struct rec *b) { return (int)a->tag - (int)b->tag; }
static void gsort(struct rec *v, int n, cmp_t cmp) {
  for (int i = 1; i < n; i++) {
    struct rec k = v[i]; int j = i - 1;
    while (j >= 0 && cmp(&v[j], &k) > 0) { v[j+1] = v[j]; j--; }
    v[j+1] = k;
  }
}
int main(void) {
  struct rec v[5] = {{3,'c'},{1,'e'},{4,'a'},{1,'d'},{5,'b'}};
  gsort(v, 5, by_key);
  for (int i = 0; i < 5; i++) printf("%d%c ", v[i].key, v[i].tag);
  printf("\n");
  gsort(v, 5, by_tag);
  for (int i = 0; i < 5; i++) printf("%d%c ", v[i].key, v[i].tag);
  printf("\n");
  return 0;
}

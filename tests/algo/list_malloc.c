/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
extern void *malloc(unsigned long);
extern void free(void *);
struct node { int v; struct node *next; };
int main(void) {
  struct node *head = 0;
  for (int i = 5; i >= 1; i--) {
    struct node *n = (struct node *) malloc(sizeof(struct node));
    n->v = i; n->next = head; head = n;
  }
  int sum = 0;
  for (struct node *p = head; p; p = p->next) { printf("%d->", p->v); sum += p->v; }
  printf("nil sum=%d\n", sum);
  /* reverse in place */
  struct node *prev = 0, *cur = head;
  while (cur) { struct node *nx = cur->next; cur->next = prev; prev = cur; cur = nx; }
  head = prev;
  for (struct node *p = head; p; p = p->next) printf("%d", p->v);
  printf("\n");
  while (head) { struct node *nx = head->next; free(head); head = nx; }
  return sum == 15 ? 0 : 1;
}

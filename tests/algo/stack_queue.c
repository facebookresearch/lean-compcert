/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int st[32], sp = 0;
static void push(int v) { st[sp++] = v; }
static int pop(void) { return st[--sp]; }
/* evaluate a small RPN expression */
int main(void) {
  const char *e = "34+2*7-";     /* (3+4)*2-7 = 7 */
  for (const char *p = e; *p; p++) {
    if (*p >= '0' && *p <= '9') push(*p - '0');
    else { int b = pop(), a = pop();
           push(*p == '+' ? a + b : *p == '-' ? a - b : *p == '*' ? a * b : a / b); }
  }
  int r = pop();
  int q[8], head = 0, tail = 0;
  for (int i = 1; i <= 5; i++) q[tail++] = i * i;
  int s = 0;
  while (head < tail) s += q[head++];
  printf("rpn=%d queue-sum=%d\n", r, s);
  return (r == 7 && s == 55) ? 0 : 1;
}

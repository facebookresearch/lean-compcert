/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
struct big { int a[32]; char t[7]; double d; };
static struct big g1, g2;
int main(void) {
  for (int i = 0; i < 32; i++) g1.a[i] = i * 3;
  g1.t[0] = 'q'; g1.d = 2.5;
  g2 = g1;                      /* By_copy assignment */
  struct big l = g2;            /* into a local */
  g1 = g1;                      /* self-assignment: same block, same offset */
  int s = 0; for (int i = 0; i < 32; i++) s += l.a[i];
  printf("%d %c %f %d\n", s, l.t[0], l.d, g1.a[31]);
  return 0;
}

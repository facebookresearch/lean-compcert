/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int moves = 0;
static void hanoi(int n, int from, int to, int via) {
  if (n == 0) return;
  hanoi(n - 1, from, via, to);
  moves++;
  if (n >= 4) printf("disk %d: %d->%d\n", n, from, to);
  hanoi(n - 1, via, to, from);
}
int main(void) { hanoi(6, 1, 3, 2); printf("%d moves\n", moves); return moves == 63 ? 0 : 1; }

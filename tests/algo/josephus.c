/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static int alive[41];
int main(void) {
  int n = 41, k = 3, remaining = n, pos = 0;
  for (int i = 0; i < n; i++) alive[i] = 1;
  while (remaining > 1) {
    int cnt = 0;
    while (cnt < k) { if (alive[pos]) cnt++; if (cnt < k) pos = (pos + 1) % n; }
    alive[pos] = 0; remaining--;
    do { pos = (pos + 1) % n; } while (!alive[pos]);
  }
  int survivor = 0;
  for (int i = 0; i < n; i++) if (alive[i]) survivor = i + 1;
  /* closed form */
  int r = 0;
  for (int i = 2; i <= n; i++) r = (r + k) % i;
  printf("survivor=%d closed=%d\n", survivor, r + 1);
  return survivor == r + 1 ? 0 : 1;
}

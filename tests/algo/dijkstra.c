/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
#define N 6
#define INF 1000000
static int w[N][N] = {
  {0, 7, 9, 0, 0,14},
  {7, 0,10,15, 0, 0},
  {9,10, 0,11, 0, 2},
  {0,15,11, 0, 6, 0},
  {0, 0, 0, 6, 0, 9},
  {14,0, 2, 0, 9, 0}};
int main(void) {
  int d[N], done[N];
  for (int i = 0; i < N; i++) { d[i] = INF; done[i] = 0; }
  d[0] = 0;
  for (int it = 0; it < N; it++) {
    int best = -1;
    for (int i = 0; i < N; i++) if (!done[i] && (best < 0 || d[i] < d[best])) best = i;
    done[best] = 1;
    for (int v = 0; v < N; v++)
      if (w[best][v] && d[best] + w[best][v] < d[v]) d[v] = d[best] + w[best][v];
  }
  for (int i = 0; i < N; i++) printf("%d ", d[i]);
  printf("\n");
  return d[4] == 20 ? 0 : 1;
}

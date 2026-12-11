/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
#define N 7
static int adj[N][N] = {
  {0,1,1,0,0,0,0},
  {1,0,0,1,1,0,0},
  {1,0,0,0,1,0,0},
  {0,1,0,0,0,1,0},
  {0,1,1,0,0,1,0},
  {0,0,0,1,1,0,1},
  {0,0,0,0,0,1,0}};
int main(void) {
  int dist[N], q[N], head = 0, tail = 0;
  for (int i = 0; i < N; i++) dist[i] = -1;
  dist[0] = 0; q[tail++] = 0;
  while (head < tail) {
    int u = q[head++];
    for (int v = 0; v < N; v++)
      if (adj[u][v] && dist[v] < 0) { dist[v] = dist[u] + 1; q[tail++] = v; }
  }
  for (int i = 0; i < N; i++) printf("%d:%d ", i, dist[i]);
  printf("\n");
  return dist[6] == 4 ? 0 : 1;
}

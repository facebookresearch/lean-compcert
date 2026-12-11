/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
#define N 16
static int parent[N], rnk[N];
static int find(int x) { while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; } return x; }
static void uni(int a, int b) {
  a = find(a); b = find(b);
  if (a == b) return;
  if (rnk[a] < rnk[b]) { int t = a; a = b; b = t; }
  parent[b] = a;
  if (rnk[a] == rnk[b]) rnk[a]++;
}
int main(void) {
  for (int i = 0; i < N; i++) { parent[i] = i; rnk[i] = 0; }
  int edges[10][2] = {{0,1},{1,2},{3,4},{5,6},{6,7},{7,5},{8,9},{9,10},{11,12},{13,14}};
  for (int i = 0; i < 10; i++) uni(edges[i][0], edges[i][1]);
  int comps = 0;
  for (int i = 0; i < N; i++) if (find(i) == i) comps++;
  for (int i = 0; i < N; i++) printf("%d", find(i) == find(0));
  printf("\ncomponents=%d\n", comps);
  return comps == 7 ? 0 : 1;
}

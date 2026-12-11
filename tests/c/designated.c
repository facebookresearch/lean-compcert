/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
struct p { int x, y, z; };
static struct p a = {.z = 3, .x = 1};
static int arr[6] = {[4] = 9, [1] = 2};
static struct p tab[2] = {{.y = 5}, {.x = 6, .z = 7}};
int main(void) {
  printf("%d %d %d | %d %d %d %d %d %d | %d %d %d\n",
         a.x, a.y, a.z, arr[0], arr[1], arr[2], arr[3], arr[4], arr[5],
         tab[0].y, tab[1].x, tab[1].z);
  return 0;
}

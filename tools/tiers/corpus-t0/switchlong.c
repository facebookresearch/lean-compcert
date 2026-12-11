/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
int main(void) {
  long long v[4] = {0, 1LL<<40, -1LL, 3};
  for (int i = 0; i < 4; i++) {
    switch (v[i]) {
      case 0: printf("zero "); break;
      case 1099511627776LL: printf("big "); break;
      case -1LL: printf("neg "); break;
      default: printf("def%d ", (int)v[i]);
    }
  }
  printf("\n"); return 0;
}

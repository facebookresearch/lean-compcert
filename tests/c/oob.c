/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

int main(void) { int a[2]; a[0] = 1; a[1] = 2; return a[5]; }   /* UB */

/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

volatile int vg = 3;
int main(void) { int a = vg; vg = a + 1; return vg; }

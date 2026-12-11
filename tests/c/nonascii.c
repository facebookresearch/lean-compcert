/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static char s[6] = {(char)0xC3, (char)0xA9, (char)0x80, 'a', 0, 0};
int main(void) { int n = printf("%s|%c|\n", s, (char)0xFF); printf("n=%d\n", n); return 0; }

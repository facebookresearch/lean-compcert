/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

int main(void) {
  unsigned u = 4294967295u;
  u = u + 1;                    /* wraps to 0, well-defined */
  unsigned v = 2147483648u;
  int w = (int)(v * 3u);        /* unsigned wrap, then implementation-defined cast */
  short s = 32767; s = (short)(s + 1);
  unsigned char c = 255; c = (unsigned char)(c + 1);
  return (int)u + (w == -2147483648 ? 1 : 2) + (s == -32768 ? 10 : 20) + c;
}

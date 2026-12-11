/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

static signed char ret_sc(int x) { return (signed char)x; }
static unsigned char ret_uc(int x) { return (unsigned char)x; }
static short ret_ss(int x) { return (short)x; }
static unsigned short ret_us(int x) { return (unsigned short)x; }
static _Bool ret_bool(int x) { return (_Bool)x; }

static int small_params(signed char sc, unsigned char uc, short ss,
                        unsigned short us, _Bool b) {
  return sc + uc + ss + us + b;
}

int main(void) {
  signed char sc = -1;
  unsigned char uc = 255;
  short ss = -1;
  unsigned short us = 65535;
  int a = sc + uc;            /* -1 + 255 = 254 */
  int b = ss + us;            /* -1 + 65535 = 65534 */
  int c = (sc == uc);         /* 0 */
  char x = 'A' + 2;
  int abi = small_params(ret_sc(-1), ret_uc(255), ret_ss(-1),
                         ret_us(65535), ret_bool(2));
  return a + (b / 1000) + c + (int)x + (abi == 65789 ? 0 : 1);
}

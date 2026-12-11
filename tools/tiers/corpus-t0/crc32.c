/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

extern int printf(const char *, ...);
static unsigned table[256];
static void init(void) {
  for (unsigned i = 0; i < 256u; i++) {
    unsigned c = i;
    for (int k = 0; k < 8; k++) c = (c & 1u) ? (0xEDB88320u ^ (c >> 1)) : (c >> 1);
    table[i] = c;
  }
}
static unsigned crc32(const char *s) {
  unsigned c = 0xFFFFFFFFu;
  for (const char *p = s; *p; p++) c = table[(c ^ (unsigned char) *p) & 0xFFu] ^ (c >> 8);
  return c ^ 0xFFFFFFFFu;
}
int main(void) {
  init();
  printf("%x %x\n", crc32("123456789"), crc32(""));
  return crc32("123456789") == 0xCBF43926u ? 0 : 1;
}

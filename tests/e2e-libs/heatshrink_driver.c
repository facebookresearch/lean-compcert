/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* Deterministic driver for tools/e2e-libs.sh heatshrink: the heatshrink
   SafeC unit (heatshrink/safec/heatshrink_safec_amalg.c of $E2E_LIBS_DIR,
   dynamic allocation) compiled by ccomp or by the Lean chain, this driver by
   gcc.  For COUNT pseudo-random inputs (seed SEED; random, repetitive and
   text-like data) and every (window, lookahead) pair, with varying sink/poll
   sizes: encode, print the size and an FNV-1a hash of the encoded stream,
   decode, check the round trip; also decode a corrupted stream (hash of
   whatever comes out).  The log is compared between the two builds.
   usage: heatshrink_driver SEED COUNT */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include "heatshrink_encoder.h"
#include "heatshrink_decoder.h"

static uint64_t st;
static uint32_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return (uint32_t)(st >> 11); }
static uint32_t fnv(const uint8_t *p, size_t n) {
  uint32_t h = 2166136261u; for (size_t i = 0; i < n; i++) { h ^= p[i]; h *= 16777619u; } return h;
}
static size_t min(size_t a, size_t b) { return a < b ? a : b; }

static long enc(heatshrink_encoder *e, const uint8_t *in, size_t n, uint8_t *out, size_t cap, size_t sink, size_t poll) {
  size_t i = 0, o = 0, z;
  while (i < n) {
    if (heatshrink_encoder_sink(e, (uint8_t *)in + i, min(sink, n - i), &z) < 0) return -1;
    i += z;
    HSE_poll_res r;
    do { if (o >= cap) return -2; r = heatshrink_encoder_poll(e, out + o, min(poll, cap - o), &z); if (r < 0) return -3; o += z; } while (r == HSER_POLL_MORE);
  }
  for (;;) {
    HSE_finish_res f = heatshrink_encoder_finish(e);
    if (f < 0) return -4;
    if (f == HSER_FINISH_DONE) break;
    HSE_poll_res r;
    do { if (o >= cap) return -5; r = heatshrink_encoder_poll(e, out + o, min(poll, cap - o), &z); if (r < 0) return -6; o += z; } while (r == HSER_POLL_MORE);
  }
  return (long)o;
}
static long dec(heatshrink_decoder *d, const uint8_t *in, size_t n, uint8_t *out, size_t cap, size_t sink, size_t poll) {
  size_t i = 0, o = 0, z;
  while (i < n) {
    if (heatshrink_decoder_sink(d, (uint8_t *)in + i, min(sink, n - i), &z) < 0) return -1;
    i += z;
    HSD_poll_res r;
    do { if (o >= cap) return (long)o; r = heatshrink_decoder_poll(d, out + o, min(poll, cap - o), &z); if (r < 0) return -3; o += z; } while (r == HSDR_POLL_MORE);
  }
  for (int guard = 0; guard < 1000; guard++) {
    HSD_finish_res f = heatshrink_decoder_finish(d);
    if (f < 0) return -4;
    if (f == HSDR_FINISH_DONE) break;
    HSD_poll_res r;
    do { if (o >= cap) return (long)o; r = heatshrink_decoder_poll(d, out + o, min(poll, cap - o), &z); if (r < 0) return -6; o += z; } while (r == HSDR_POLL_MORE);
  }
  return (long)o;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: heatshrink_driver SEED COUNT\n"); return 2; }
  st = 0x9E3779B97F4A7C15ull ^ (uint64_t)strtoull(argv[1], 0, 10);
  int count = atoi(argv[2]);
  static const int wl[][2] = { {4, 3}, {5, 4}, {8, 4}, {8, 7}, {10, 5}, {11, 4}, {13, 6}, {15, 8} };
  int fails = 0;
  for (int t = 0; t < count; t++) {
    size_t n = rnd() % 3000;
    uint8_t *in = malloc(n + 1), *out = malloc(2 * n + 1024), *back = malloc(n + 1024);
    int kind = rnd() % 3;
    for (size_t i = 0; i < n; i++)
      in[i] = kind == 0 ? (uint8_t)rnd() : kind == 1 ? (uint8_t)("abcab"[rnd() % 5]) : (uint8_t)(i % 37 < 20 ? 'a' + i % 7 : rnd() % 4);
    for (size_t k = 0; k < sizeof wl / sizeof wl[0]; k++) {
      int w = wl[k][0], l = wl[k][1];
      size_t sink = 1 + rnd() % 300, poll = 1 + rnd() % 300, ib = 1 + rnd() % 200;
      heatshrink_encoder *e = heatshrink_encoder_alloc(w, l);
      heatshrink_decoder *d = heatshrink_decoder_alloc(ib, w, l);
      if (!e || !d) { printf("t%d w%d l%d alloc failed\n", t, w, l); fails++; continue; }
      long cn = enc(e, in, n, out, 2 * n + 1024, sink, poll);
      long dn = cn >= 0 ? dec(d, out, (size_t)cn, back, n + 1024, sink, poll) : -9;
      int ok = cn >= 0 && dn == (long)n && memcmp(in, back, n) == 0;
      if (!ok) fails++;
      printf("t%d n%zu w%d l%d enc %ld %08x dec %ld %s", t, n, w, l, cn, cn > 0 ? fnv(out, (size_t)cn) : 0, dn, ok ? "ok" : "FAIL");
      if (cn > 2) {  /* corrupted stream: flip one byte, decode whatever comes out */
        out[rnd() % (size_t)cn] ^= (uint8_t)(1 + rnd() % 255);
        heatshrink_decoder_reset(d);
        long xn = dec(d, out, (size_t)cn, back, n + 1024, sink, poll);
        printf(" corrupt %ld %08x", xn, xn > 0 ? fnv(back, (size_t)xn) : 0);
      }
      printf("\n");
      heatshrink_encoder_free(e); heatshrink_decoder_free(d);
    }
    free(in); free(out); free(back);
  }
  printf("done: %d tests, %d failures\n", count, fails);
  return fails != 0;
}

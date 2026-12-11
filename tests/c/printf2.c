/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* printf flags, field width, precision and float conversions.
   Every line is bracketed so that no output line starts with a space:
   the differential harness tells ccomp's wrapped "Time n:" lines from the
   program's own output by their indentation. */
extern int printf(const char *, ...);

int g = 7;

int main(void) {
  printf("[%d] [%5d] [%-5d] [%05d] [%+d] [% d]\n", 42, 42, 42, 42, 42, 42);
  printf("[%d] [%5d] [%-5d] [%05d] [%+d] [% d]\n", -42, -42, -42, -42, -42, -42);
  printf("[%.5d] [%8.5d] [%-8.5d] [%.0d] [%.0d] [%08.3d]\n", 42, 42, 42, 0, 7, 42);
  printf("[%u] [%o] [%x] [%X]\n", 4294967295u, 64u, 48879u, 48879u);
  printf("[%#o] [%#x] [%#X] [%#x] [%#010x]\n", 64u, 48879u, 48879u, 0u, 48879u);
  printf("[%c] [%5c] [%-5c] [%%]\n", 'z', 'z', 'z');
  printf("[%s] [%10s] [%-10s] [%.2s]\n", "abc", "abc", "abc", "abc");
  printf("[%lld] [%llx] [%lld] [%20lld] [%-20lld]\n",
         1234567890123LL, 1234567890123LL, -1234567890123LL,
         1234567890123LL, 1234567890123LL);
  printf("[%f] [%.2f] [%10.2f] [%-10.2f] [%010.2f] [%+.2f]\n",
         3.14159, 3.14159, 3.14159, 3.14159, 3.14159, 3.14159);
  printf("[%f] [%.0f] [%.10f] [%#.0f]\n", -2.5, 2.5, 1.0 / 3.0, 7.0);
  printf("[%e] [%E] [%.0e] [%12.3e] [%-12.3e]\n",
         1234.5678, 1234.5678, 1234.5678, 0.000012345, 0.000012345);
  printf("[%g] [%G] [%.3g] [%#g] [%g]\n",
         1234.5678, 0.000012345, 1234.5678, 1.5, 100000000.0);
  printf("[%f] [%e] [%g] [%.3f]\n", 0.0, 0.0, 0.0, -0.0);
  printf("[%f] [%g] [%e]\n", 123456789.0, 0.1, 1e300);
  printf("[%a] [%a] [%.3a] [%.0a] [%12.3a] [%A]\n",
         1.0, 3.14159, 3.14159, 3.14159, 3.14159, 1.0);
  printf("[%.0e] [%.0e] [%.0e] [%.20f] [%.17g]\n", 0.5, 1.5, 2.5, 1.0 / 3.0, 0.1);
  /* length modifiers (dropped, as OCaml's format_int32 drops them) and
     malformed conversions (copied through, as Str finds no match) */
  printf("[%hhd] [%hd] [%zu] [%td] [%jd] [%llo] [%5.3hx]\n",
         300, 70000, 42u, -3, 9LL, 64LL, 255);
  printf("[%q] [%y] [%] [%5] [end%]\n");
  /* CompCert's interpreter has no "l" length modifier for 64-bit longs,
     and ignores width/precision for %s: pinned here on purpose. */
  printf("[%ld] [%p]\n", 5L, &g);
  return 0;
}

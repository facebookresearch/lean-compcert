/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* Two calls in one expression: CompCert C leaves their order unspecified, so
   this program has genuinely several schedules.  `interp` (like `ccomp
   -interp`) follows the first reduct; `interp -all` explores them all and
   reports "329 distinct states in 52 generations, none is stuck".
   Cross-checked against the oracle with

     ccomp -interp -all -trace schedules.c | grep -c 'Transition state'   -> 440
     ... | sed -E 's/.*--> state ([0-9]+)\.([0-9]+)/\1 \2/'
         | awk '{m[$1]=($2>m[$1]?$2:m[$1])} END{n=0;for(t in m)n+=m[t];print n}'

   which gives 328 states over generations 1..51, i.e. 329 with the initial
   state and 52 generations counting generation 0. */
int a = 0, b = 0;

int f(void) { a = a + 1; return 2; }
int g(void) { b = b + 3; return 4; }

int main(void) {
  int s = f() + g();
  return s + a + b;   /* 6 + 1 + 3 = 10 */
}

/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* Paths the existing corpora do not reach: bitfield assignment used for its
   value (make_normalize), small-integer parameters (parameter_needs_
   normalization decision on the active ABI), volatile bitfields,
   address-of/deref folding. */
struct S { signed int a : 5; unsigned int b : 3; _Bool c : 1; int d; };
volatile struct V { int x : 7; } vv;
struct S s;
int sink;

char pc(char c, short h, _Bool b, unsigned char u, signed char sc, unsigned short uh)
{ return c + h + b + u + sc + uh; }

int use_bitfield_value(int n)
{
  int t = (s.a = n);            /* For_val on a signed bitfield  */
  t += (s.b = n);               /* For_val on an unsigned bitfield */
  t += (s.c = n);               /* For_val on a _Bool bitfield */
  t += (s.a += n);              /* assignop, For_val */
  t += (s.b++);                 /* postincr on a bitfield */
  vv.x = n;                     /* volatile bitfield: no event */
  t += vv.x;
  return t;
}

int deref_addrof(int *p)
{
  int **q = &p;
  sink = *&(**q);               /* &* and *& folding */
  return *(&s.d) + (s.d ? 1 : 2);
}

int seq(int a, int b) { return (a && b) || (a || b) ? (a ? b : a) : 0; }

int comma(int a) { int r; r = (a++, a += 2, a); return r; }

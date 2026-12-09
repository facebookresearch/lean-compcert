#!/usr/bin/env python3
"""Random C programs exercising global initializers (differential test of
csyntax2sexp-lgpl's CInitData against csyntax2sexp-x86).  Our own script (compcertlean).

  python3 -I fuzz_init.py SEED N OUTDIR    writes OUTDIR/fuzz_<SEED>_<k>.c, k < N

Each program declares random struct/union types (plain members of every
scalar type, bit-fields of every allowed carrier and width including unnamed
and zero-width ones, nested aggregates, arrays) and global variables with
random, often partial or designated, initializers: integer and floating
constants, constant arithmetic, casts, sizeof, conditional expressions,
addresses of globals and of their members/elements with offsets, string
literals, null pointers, addresses computed from integer-valued pointers
(offsetof idiom), operands of && / || / ?: that are not selected and not
constants.
"""

import os
import random
import sys

INT_TYPES = ["char", "signed char", "unsigned char", "short", "unsigned short",
             "int", "unsigned int", "long", "unsigned long", "long long",
             "unsigned long long", "_Bool"]
BF_TYPES = [("char", 8), ("signed char", 8), ("unsigned char", 8), ("short", 16),
            ("unsigned short", 16), ("int", 32), ("unsigned int", 32), ("_Bool", 1)]
FLOAT_TYPES = ["float", "double"]


class Gen:
    def __init__(self, rnd):
        self.r = rnd
        self.types = {}        # name -> ("struct"|"union", [(mname, kind, info)])
        self.globals = []      # (name, ctype-description)
        self.ntype = 0

    # Types: ("int", t) | ("float", t) | ("ptr",) | ("agg", tag) | ("arr", elt, n)
    def rand_type(self, depth):
        r = self.r.random()
        if r < 0.45 or depth > 2:
            return ("int", self.r.choice(INT_TYPES))
        if r < 0.55:
            return ("float", self.r.choice(FLOAT_TYPES))
        if r < 0.65:
            return ("ptr",)
        if r < 0.85:
            return ("agg", self.new_agg(depth + 1))
        return ("arr", self.rand_type(depth + 1), self.r.randint(1, 4))

    def new_agg(self, depth):
        kind = "union" if self.r.random() < 0.25 else "struct"
        tag = "T%d" % self.ntype
        self.ntype += 1
        members = []
        for k in range(self.r.randint(1, 6)):
            if kind == "struct" and self.r.random() < 0.35:
                t, maxw = self.r.choice(BF_TYPES)
                w = self.r.randint(0 if self.r.random() < 0.1 else 1, maxw)
                if w == 0 or self.r.random() < 0.1:
                    members.append((None, "bf", (t, w)))      # unnamed
                else:
                    members.append(("m%d" % k, "bf", (t, w)))
            else:
                members.append(("m%d" % k, "plain", self.rand_type(depth)))
        if all(m[0] is None for m in members):
            members.append(("mlast", "plain", ("int", "int")))
        self.types[tag] = (kind, members)
        return tag

    def decl(self, t, name):
        if t[0] in ("int", "float"):
            return "%s %s" % (t[1], name)
        if t[0] == "ptr":
            return "void *%s" % name
        if t[0] == "agg":
            return "%s %s %s" % (self.types[t[1]][0], t[1], name)
        return self.decl(t[1], "%s[%d]" % (name, t[2]))

    def int_expr(self):
        c = self.r.random()
        v = self.r.choice([0, 1, -1, 2, 7, 127, 128, 255, 256, -128, 65535, 65536,
                           0x7fffffff, -0x80000000, self.r.randint(-10**6, 10**6)])
        if c < 0.5:
            return str(v)
        if c < 0.6:
            return "%dU" % abs(v)
        if c < 0.7:
            return "(%d + %d * %d)" % (v, self.r.randint(-5, 5), self.r.randint(-5, 5))
        if c < 0.75:
            return "(int)sizeof(%s)" % self.r.choice(INT_TYPES + FLOAT_TYPES)
        if c < 0.8:
            return "(%d ? %d : %d)" % (self.r.randint(0, 1), v, -v)
        if c < 0.85:
            return "(%s)%d" % (self.r.choice(INT_TYPES), v)
        if c < 0.9:
            return "%d.75" % self.r.randint(-300, 300)
        if c < 0.93:
            return "(%d << %d)" % (self.r.randint(0, 255), self.r.randint(0, 20))
        if c < 0.95:
            # offsetof idiom: an address computed from an integer-valued pointer
            return "(int)(long)&((%s *)%d)[%d]" % (self.r.choice(INT_TYPES), self.r.choice([0, 16]),
                                                   self.r.randint(0, 9))
        if c < 0.97 and self.globals:
            # an operand that is not selected and is not a constant for CompCert
            g = self.r.choice(self.globals)[0]
            return self.r.choice(["(0 && (&%s == &%s))", "(1 || (_Bool)&%s)", "(1 ? 3 : (&%s != 0))",
                                  "(0 && &%s)"]).replace("%s", g)
        return "(%d && %d) + (%d || 0)" % (self.r.randint(0, 2), self.r.randint(0, 2), self.r.randint(0, 1))

    def ptr_expr(self):
        c = self.r.random()
        cands = [g for g in self.globals]
        if c < 0.2 or not cands:
            return self.r.choice(["0", "(void *)0", "\"str%d\"" % self.r.randint(0, 3)])
        name, t = self.r.choice(cands)
        if c < 0.5:
            return "&%s" % name
        if c < 0.7:
            return "(char *)&%s + %d" % (name, self.r.randint(0, 8))
        if t[0] == "arr":
            return "&%s[%d]" % (name, self.r.randint(0, t[2]))
        if t[0] == "agg":
            kind, members = self.types[t[1]]
            named = [m for m in members if m[0] is not None and m[1] == "plain"]
            if named:
                return "&%s.%s" % (name, self.r.choice(named)[0])
        return "&%s" % name

    def init(self, t, depth=0):
        if t[0] == "int":
            return self.int_expr()
        if t[0] == "float":
            return self.r.choice(["1.5", "-0.0", "3", "1e10", "0.1f", "(float)2.25", "1.0/3.0"])
        if t[0] == "ptr":
            return self.ptr_expr()
        if t[0] == "arr":
            n = self.r.randint(0, t[2])
            if self.r.random() < 0.2 and n > 0:
                k = self.r.randint(0, t[2] - 1)
                return "{ [%d] = %s }" % (k, self.init(t[1], depth + 1))
            return "{ %s }" % ", ".join(self.init(t[1], depth + 1) for _ in range(n)) if n else "{ 0 }"
        kind, members = self.types[t[1]]
        named = [m for m in members if m[0] is not None]
        if kind == "union":
            m = self.r.choice(named)
            return "{ .%s = %s }" % (m[0], self.minit(m))
        if self.r.random() < 0.2:
            m = self.r.choice(named)
            return "{ .%s = %s }" % (m[0], self.minit(m))
        n = self.r.randint(1, len(named))
        return "{ %s }" % ", ".join(self.minit(m) for m in named[:n])

    def minit(self, m):
        if m[1] == "bf":
            return self.int_expr()
        return self.init(m[2])

    def program(self):
        out = []
        decls = []
        for g in range(self.r.randint(2, 8)):
            t = self.rand_type(0)
            name = "g%d" % g
            init = self.init(t)
            decls.append("%s = %s;" % (self.decl(t, name), init))
            self.globals.append((name, t))
        for tag, (kind, members) in self.types.items():
            ms = []
            for (mn, mk, info) in members:
                if mk == "bf":
                    ms.append("  %s %s: %d;" % (info[0], mn or "", info[1]))
                else:
                    ms.append("  %s;" % self.decl(info, mn))
            out.append("%s %s {\n%s\n};" % (kind, tag, "\n".join(ms)))
        out.extend(decls)
        out.append("int main(void) { return 0; }")
        return "\n".join(out) + "\n"


def main():
    seed, n, outdir = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    os.makedirs(outdir, exist_ok=True)
    for k in range(n):
        g = Gen(random.Random(seed * 100003 + k))
        with open(os.path.join(outdir, "fuzz_%d_%d.c" % (seed, k)), "w") as f:
            f.write(g.program())


if __name__ == "__main__":
    main()

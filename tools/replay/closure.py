#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Modules to replay (helper of tools/replay-kernel.sh).

Prints one line per module of the import closure of the roots (default `CompCert Main X86C`: the
library and the roots of the `interp` and `x86c` executables; $REPLAY_ROOTS overrides) over the
sources of the CompCert port: `<module> <mode>`, mode `exact` for a module with submodules among
the built oleans (`leanchecker M` would replay every module below M too; tools/replay/module.lean
replays M alone), `leanchecker` otherwise.  Modules of the toolchain (Init, Std, Lean, Lake) are not
listed.  The closure is computed on the sources (the `import` lines of each module header; comments
removed; only the header of each file is read, up to the first line of its body), so the oleans of
deleted or unused sources left in the build directory (stale) are not selected.  It is a
cross-check: the authoritative closure is the one read from the .olean headers
(tools/replay/closure.lean); tools/replay-kernel.sh fails if they differ.  Optional arguments: name
prefixes (component-wise) that filter the closure.

Usage: python3 -I tools/replay/closure.py PORT_DIR [PREFIX ...]
       python3 -I tools/replay/closure.py --self-test   (header parser on tricky inputs, against
`strip_comments_whole`, the former whole-file parser; run by `tools/replay-kernel.sh --self-test`)
       python3 -I tools/replay/closure.py --graph PORT_DIR   (one line per module of the closure:
`<module> <import> ...`, its direct local imports)

Copied from the verifier's tests/replay_closure.py (header parser and self-test verbatim; the
source resolution is the port's only).
"""
import os
import re
import sys

imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(.*)$')


def strip_line(line, depth):
    """Remove (nested) block comments and line comments from one line (with its newline), the block
    comment depth being carried from line to line; keeps the line structure.  Returns the stripped
    line and the new depth.  Run over the lines of a file in order, it gives exactly what a single
    pass over the whole text would (no token spans a newline: `/-`, `-/` and `--` are two
    characters on the same line, a line comment ends at the newline)."""
    out = []
    i, n = 0, len(line)
    while i < n:
        if line.startswith('/-', i):
            depth += 1
            i += 2
        elif depth > 0 and line.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth > 0:
            out.append('\n' if line[i] == '\n' else ' ')
            i += 1
        elif line.startswith('--', i):
            j = line.find('\n', i)
            i = n if j < 0 else j
        else:
            out.append(line[i])
            i += 1
    return ''.join(out), depth


def header_imports(lines):
    """The imports of the module header, from an iterable of the lines of a source (with their
    newlines): comments removed; the header ends at the first token that is not `module`,
    `prelude`, or an `import` line (`public`/`meta` modifiers allowed).  Only the header is read:
    the lines after the first line of the body are never consumed."""
    out = []
    depth = 0
    for raw in lines:
        stripped, depth = strip_line(raw, depth)
        for line in stripped.splitlines():
            s = line.strip()
            if not s:
                continue
            mm = imp.match(line)
            if mm:
                out += mm.group(1).split()
            elif s in ('module', 'prelude') or s.startswith('module '):
                continue
            else:
                return out
    return out


def imports(path):
    with open(path, encoding='utf-8') as f:
        return header_imports(f)


def strip_comments_whole(text):
    """The former parser (whole file, before 2026-10-30), kept as the reference of the self-test:
    remove (nested) block comments and line comments, keeping line structure."""
    out = []
    i, depth, n = 0, 0, len(text)
    while i < n:
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth > 0:
            out.append('\n' if text[i] == '\n' else ' ')
            i += 1
        elif text.startswith('--', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


def imports_whole(text):
    """The former `imports` on a whole text (reference of the self-test)."""
    out = []
    for line in strip_comments_whole(text).splitlines():
        s = line.strip()
        if not s:
            continue
        mm = imp.match(line)
        if mm:
            out += mm.group(1).split()
        elif s in ('module', 'prelude') or s.startswith('module '):
            continue
        else:
            break
    return out


SELF_TESTS = [
    # (source text, expected header imports)
    ('import A\nimport B.C\n\ndef x := 1\nimport D\n', ['A', 'B.C']),
    ('module\n\npublic import A\nmeta import B\npublic meta import C\nimport all D\n', ['A', 'B', 'C', 'all', 'D']),
    ('prelude\nimport Init.Prelude\ntheorem t : True := trivial\n', ['Init.Prelude']),
    ('/- a /- nested -/ comment\nimport Fake\n-/ import A\nimport B -- import C\n', ['A', 'B']),
    ('/-! module doc\nimport Fake -/\nimport A\n/-- doc -/\ndef f := 0\n', ['A']),
    ('-- line comment /- not a block\nimport A\n', ['A']),
    ('import A /- one\n two -/ B\nimport C\n', ['A']),   # a continuation line ends the header (as before)
    ('import A/--/B\n', ['AB']),
    ('/- unterminated\nimport A\n', []),
    ('  import A  \n\timport B\n', ['A', 'B']),
    ('module Foo\nimport A\nopen A\nimport B\n', ['A']),
    ('/- -/-/ import A\n', []),
    ('/-/ x -/ -/ import A\nimport B\n', []),   # `/-/` opens one comment level; the second `-/` is code
    ('/- /- -/ -/ import A\nimport B\n', ['A', 'B']),
    ('import A\r\nimport B\rimport C\n', ['A', 'B', 'C']),
    ('import A', ['A']),
    ('', []),
    ('def x := "-- not a comment"\nimport A\n', []),
    ('import A\n/-\n-/\n-- c\nimport B\nnamespace N\n', ['A', 'B']),
]


def self_test():
    import io
    bad = 0
    for text, want in SELF_TESTS:
        # universal newlines as when the file is read (open(..., encoding='utf-8'))
        norm = text.replace('\r\n', '\n').replace('\r', '\n')
        got = header_imports(io.StringIO(norm))
        ref = imports_whole(norm)
        if got != want or ref != want:
            bad += 1
            print(f'replay/closure.py self-test FAILED on {text!r}: header {got}, whole-file {ref}, expected {want}')
    # the header parser stops at the first line of the body: it never reads further
    consumed = []

    def lines():
        for l in ['import A\n', 'def x := 0\n', 'import B\n']:
            consumed.append(l)
            yield l
    if header_imports(lines()) != ['A'] or len(consumed) != 2:
        bad += 1
        print('replay/closure.py self-test FAILED: the header parser read past the first line of the body')
    if bad:
        sys.exit(1)
    print(f'replay/closure.py self-test: {len(SELF_TESTS)} headers parsed as expected (and as the whole-file parser)')


def closure(port, roots):
    """The local modules reachable from `roots` (dict module -> its direct imports that have a
    source in the port)."""
    def source(m):
        p = os.path.join(port, m.replace('.', '/') + '.lean')
        return p if os.path.isfile(p) else None

    graph = {}
    todo = list(roots)
    while todo:
        m = todo.pop()
        if m in graph:
            continue
        p = source(m)
        if p is None:
            if m.split('.')[0] not in ('Init', 'Std', 'Lean', 'Lake'):
                sys.exit(f'replay/closure.py: no source for module {m}')
            continue
        ims = imports(p)
        graph[m] = [i for i in ims if i.split('.')[0] not in ('Init', 'Std', 'Lean', 'Lake')]
        todo += ims
    return graph


def main(argv):
    graph_mode = argv[:1] == ['--graph']
    if graph_mode:
        argv = argv[1:]
    port = os.path.abspath(argv[0])
    prefixes = argv[1:]
    lib = os.path.join(port, '.lake/build/lib/lean')
    graph = closure(port, os.environ.get('REPLAY_ROOTS', 'CompCert Main X86C').split())

    def selected(m):
        return not prefixes or any(m == p or m.startswith(p + '.') for p in prefixes)

    for m in sorted(graph):
        if not selected(m):
            continue
        if graph_mode:
            print(m, *graph[m])
            continue
        exact = os.path.isdir(os.path.join(lib, m.replace('.', '/')))
        print(m, 'exact' if exact else 'leanchecker')


if __name__ == '__main__':
    if sys.argv[1:] == ['--self-test']:
        self_test()
    else:
        main(sys.argv[1:])

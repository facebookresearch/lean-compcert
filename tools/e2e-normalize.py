#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Normalise a GNU x86-64 assembly file for the e2e comparison (tools/e2e.sh).

Removes comments and the generator header, collapses whitespace, and renames
local labels (.L...) and compiler-generated symbols in order of first
occurrence, so that two files that differ only in the spelling of labels and
symbols normalise to the same text.  Real C identifiers printed by CompCert
(main, printf, global names) are renamed too, because the Lean printer does not
know the source names of every identifier: the comparison is about the code,
not about the names.
"""
import re
import sys

LOCAL = re.compile(r"\.L[A-Za-z0-9_]+")
# Symbols that are never renamed: directives, registers and external
# library entry points keep their spelling.
SYMBOL = re.compile(r"(?<![%$.\w])([A-Za-z_][A-Za-z0-9_.$]*)")
KEEP_PREFIXES = (".",)


def main(path):
    with open(path, encoding="utf-8", errors="replace") as handle:
        lines = handle.read().splitlines()
    labels = {}
    symbols = {}
    defined = set()
    # Pass 1: symbols defined in this file (labels "name:") are renamed.
    for line in lines:
        text = line.split("#", 1)[0].strip()
        match = re.match(r"^([A-Za-z_][A-Za-z0-9_.$]*):", text)
        if match:
            defined.add(match.group(1))
    out = []
    for line in lines:
        text = line.split("#", 1)[0].strip()
        if not text:
            continue
        text = re.sub(r"\s+", " ", text)
        text = re.sub(r", ", ",", text)
        text = text.replace("%progbits", "@progbits")

        def local(match):
            name = match.group(0)
            return labels.setdefault(name, f".L{len(labels)}")

        text = LOCAL.sub(local, text)

        def symbol(match):
            name = match.group(1)
            if name not in defined:
                return name
            return symbols.setdefault(name, f"S{len(symbols)}")

        if not text.startswith(".") or text.startswith((".globl", ".type", ".size",
                                                        ".quad", ".long")):
            text = SYMBOL.sub(symbol, text)
        out.append(text)
    sys.stdout.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main(sys.argv[1])

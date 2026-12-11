#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Run one command under a resident-memory cap and report its wall time and peak RSS (helper of
tools/replay-kernel.sh).

usage: python3 -I tools/replay/memcap.py CAP_MIB TIMES_FILE LABEL -- COMMAND [ARGS...]

The command runs in its own session.  Every 0.5 s the resident set (VmRSS) of the processes of the
session is summed; above CAP_MIB MiB (0: no cap) its process group is killed (SIGKILL) and the exit
status is 137 with the message `memcap: LABEL exceeded the cap`.  An address space limit
(ulimit -v) is not usable for Lean: a Lean process reserves gigabytes of virtual memory for its
thread stacks and fails to start under a few GB (measured: `leanchecker CompCert.lib.Coqlib`, 0.7 GB
resident, aborts with "failed to create thread" under ulimit -v 4 GB).  A per-module systemd scope
is not used either: it would leave the throttle's cgroup.  The cap is per command: it bounds one module
of a parallel replay, the machine-wide cap stays the throttle's cgroup.

One line is appended to TIMES_FILE: `<wall s> <peak RSS KiB> <LABEL>` (peak: the kernel's
ru_maxrss of the command's waited-for processes, i.e. of the largest one, as GNU time reports it).  The exit status is the command's
(128 + signal when killed by a signal).
"""
import os
import resource
import signal
import subprocess
import sys
import time


def session_rss_kib(sid):
    """Sum of VmRSS over the processes of session sid (the command was started in a new session,
    so its descendants are there unless they start their own; /proc/PID/task/TID/children is not
    available on every kernel)."""
    total = 0
    for d in os.listdir('/proc'):
        if not d.isdigit():
            continue
        try:
            with open(f'/proc/{d}/stat') as f:
                st = f.read()
            # pid (comm) state ppid pgrp session ...: comm may contain blanks and parentheses
            if int(st[st.rindex(')') + 2:].split()[3]) != sid:
                continue
            with open(f'/proc/{d}/status') as f:
                for line in f:
                    if line.startswith('VmRSS:'):
                        total += int(line.split()[1])
                        break
        except (OSError, ValueError, IndexError):
            continue
    return total


def main(argv):
    if len(argv) < 5 or argv[3] != '--':
        print(__doc__, file=sys.stderr)
        return 2
    cap_kib = int(argv[0]) * 1024
    times, label, cmd = argv[1], argv[2], argv[4:]
    t0 = time.monotonic()
    p = subprocess.Popen(cmd, start_new_session=True)
    killed = False
    while True:
        try:
            p.wait(timeout=0.5)
            break
        except subprocess.TimeoutExpired:
            pass
        if cap_kib and not killed and session_rss_kib(p.pid) > cap_kib:
            killed = True
            print(f'memcap: {label} exceeded the cap of {cap_kib // 1024} MiB: killed', file=sys.stderr)
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except OSError:
                pass
    wall = time.monotonic() - t0
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    try:
        with open(times, 'a') as f:
            f.write(f'{wall:.2f} {peak} {label}\n')
    except OSError:
        pass
    if killed:
        return 137
    rc = p.returncode
    return 128 - rc if rc < 0 else rc


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))

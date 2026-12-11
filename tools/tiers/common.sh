# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Shared settings of the test-tier scripts (sourced, not executed).
#
#   PORT        the port checkout to test (default: the compcert-port/ directory that contains
#               this script, so a worktree tests itself)
#   HEAVY       optional machine-wide throttle wrapper, run as `$HEAVY --label L -- CMD...`
#               (default none).  HEAVY=none (or HEAVY=) runs the commands directly.
#   CCPORT_RUNS root of the run directories (default ${TMPDIR:-/tmp}/port-tiers); a run writes
#               its logs to $CCPORT_RUNS/<tier>-<timestamp> unless -o DIR is given
#   CORPUS      the T0 sub-corpus (default tools/tiers/corpus-t0: real copies, no symlinks)
#   PAR, JOBS   components run in parallel by a tier, e2e parallelism (default 24 and 16 when the
#               machine has at least 64 cores, else 12 and 8)
#   E2E_LIBS_DIR  SafeC libraries for tools/e2e-libs.sh (no default)
TIERS=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
PORT=${PORT:-$(cd "$TIERS/../.." && pwd)}
PORT=$(cd "$PORT" && pwd)
export PORT TIERS

HEAVY=${HEAVY:-none}
export HEAVY

if [ "$(nproc 2>/dev/null || echo 1)" -ge 64 ]; then
  export PAR=${PAR:-24} JOBS=${JOBS:-16}
else
  export PAR=${PAR:-12} JOBS=${JOBS:-8}
fi

CCPORT_RUNS=${CCPORT_RUNS:-${TMPDIR:-/tmp}/port-tiers}
export CCPORT_RUNS
export CORPUS=${CORPUS:-$TIERS/corpus-t0}

export E2E_LIBS_DIR=${E2E_LIBS_DIR:-}

# heavy LABEL CMD...: run CMD through the throttle when there is one.
heavy() {
  local label=$1; shift
  if [ "$HEAVY" = none ]; then "$@"
  else "$HEAVY" --label "$label" -- "$@"; fi
}

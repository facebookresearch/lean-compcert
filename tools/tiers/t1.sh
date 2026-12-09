#!/bin/bash
# Tier T1 of the port's tests: tools/tiers/run-tier.sh t1 [-o OUTDIR] (tools/tiers/README.md).
exec "$(cd "$(dirname "$0")" && pwd)/run-tier.sh" t1 "$@"

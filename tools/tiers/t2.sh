#!/bin/bash
# Tier T2 of the port's tests: tools/tiers/run-tier.sh t2 [-o OUTDIR] (tools/tiers/README.md).
exec "$(cd "$(dirname "$0")" && pwd)/run-tier.sh" t2 "$@"

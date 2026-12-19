#!/bin/sh
set -eu
exec systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 sh -c '
  lake build dalibench dalidig dalireadtest &&
  .lake/build/bin/dalireadtest &&
  python3 scripts/stage1.py "$@"
' sh "$@"

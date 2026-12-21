#!/bin/sh
set -eu
exec systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 sh -ec '
  lake build daliowl
  python3 -B scripts/stage4.py "$@"
' sh "$@"

#!/bin/sh
# Classify the DL'98 TBox benchmark and compare with the expected trees.
# Usage: scripts/dl98.sh [TIMEOUT_SECONDS] [JOBS]   (fetch the data first: scripts/fetch-dl98.sh)
set -eu
if [ "${DALI_MEMORY_SCOPE:-}" != 1 ]; then
  exec systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 env DALI_MEMORY_SCOPE=1 "$0" "$@"
fi
TO=${1:-300}
JOBS=${2:-4}
case "$JOBS" in 1|2|3|4|5|6) ;; *) echo "JOBS must be 1 through 6" >&2; exit 1;; esac
DIR=data/dl98/tbox
[ -d "$DIR" ] || { echo "no $DIR; run scripts/fetch-dl98.sh first" >&2; exit 1; }
lake build dalibench >/dev/null
exec python3 -B scripts/dl98.py "$DIR" "$TO" "$JOBS"

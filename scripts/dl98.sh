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
OUT=data/dl98/results
mkdir -p "$OUT"
ls "$DIR"/*.tree | xargs -n1 basename | sed 's/\.tree$//' |
  xargs -P "$JOBS" -I{} sh -c "timeout $TO .lake/build/bin/dalibench $DIR -v {} > $OUT/{}.out 2>&1 || echo '{}: no result within $TO s' >> $OUT/{}.out"
for f in "$OUT"/*.out; do head -1 "$f"; done

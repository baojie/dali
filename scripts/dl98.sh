#!/bin/sh
# Classify the DL'98 TBox benchmark and compare with the expected trees.
# Usage: scripts/dl98.sh [TIMEOUT_SECONDS] [JOBS]   (fetch the data first: scripts/fetch-dl98.sh)
set -eu
TO=${1:-300}
JOBS=${2:-4}
DIR=data/dl98/tbox
[ -d "$DIR" ] || { echo "no $DIR; run scripts/fetch-dl98.sh first" >&2; exit 1; }
lake build dalibench >/dev/null
OUT=data/dl98/results
mkdir -p "$OUT"
ls "$DIR"/*.tree | xargs -n1 basename | sed 's/\.tree$//' |
  xargs -P "$JOBS" -I{} sh -c "timeout $TO .lake/build/bin/dalibench $DIR -v {} > $OUT/{}.out 2>&1 || echo '{}: no result within $TO s' >> $OUT/{}.out"
for f in "$OUT"/*.out; do head -1 "$f"; done

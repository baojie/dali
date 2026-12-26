#!/bin/sh
# usage: run.sh TASK.json...   (daliowl classification tasks, as written by ore.task in scripts/ore.py)
# DALIOWL, if set, is compared with the saturation pair by pair.
set -e
D=$(dirname "$0")
for t in "$@"; do
  b=$(basename "$t" .json)
  python3 -I "$D/norm.py" "$t" "$b.el"
  DUMP="$b.el.dump" "$D/cpu" "$b.el"
  "$D/gpu" "$b.el"
  if [ -n "$DALIOWL" ]; then
    { tr -d '\n' < "$t"; echo; } | "$DALIOWL" > "$b.out"
    python3 -I "$D/cmp.py" "$t" "$b.el.dump" "$b.out"
  fi
done

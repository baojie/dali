#!/bin/bash
# Time `daliowl` on every task file with and without one optimization, to see what it is worth.
#
#   DALI_WORK=dir scripts/onoff-run.sh OPT [LIMIT]
#
# DALI_WORK holds `bin/daliowl` and `tasks/NAME.json` (see scripts/ore.py for how tasks are made).
# OPT is a name that `DALI_OFF` knows (`index`). Per task one line in `$DALI_WORK/onoff/NAME.res`:
#   NAME on1 on2 off1 off2 md5on md5off
# user CPU seconds (min of two when the first run takes 0.5 s or more) and a short checksum of the sorted
# output; `d41d8cd9` is the checksum of an empty output, a run that hit the wall-clock limit.
# Wall time includes waiting for other users, so compare the sums, not single tasks.
set -u
OPT=${1:-index}; LIMIT=${2:-60}
cd "${DALI_WORK:?set DALI_WORK}"
BIN=$PWD/bin/daliowl
mkdir -p onoff
run() { # task mode -> "user md5"
  local t=$1 m=$2 f=$(mktemp) tf=$(mktemp)
  if [ "$m" = off ]; then export DALI_OFF=$OPT; else unset DALI_OFF; fi
  /usr/bin/time -f %U -o "$tf" timeout "$LIMIT" "$BIN" < "tasks/$t.json" 2>/dev/null | sort | md5sum | cut -c1-8 > "$f"
  echo "$(tail -1 "$tf") $(cat "$f")"; rm -f "$f" "$tf"
}
one() {
  t=$1; [ -s "onoff/$t.res" ] && return
  read u1 h1 <<< "$(run "$t" on)"
  if awk "BEGIN{exit !($u1>=0.5)}"; then
    read v1 g1 <<< "$(run "$t" off)"; read u2 h2 <<< "$(run "$t" on)"; read v2 g2 <<< "$(run "$t" off)"
  else v1=$u1; v2=$u1; u2=$u1; g1=$h1; g2=$h1; h2=$h1; fi
  echo "$t $u1 $u2 $v1 $v2 $h1 $g1" > "onoff/$t.res"
}
export -f one run; export BIN OPT LIMIT
ls tasks | sed 's/\.json$//' | xargs -P "${JOBS:-6}" -I{} bash -c 'one {}'

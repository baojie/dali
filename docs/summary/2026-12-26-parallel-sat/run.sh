#!/bin/bash
# usage: run.sh BATCH PERSIST tasks...
# needs daliowl.par (daliowl built with experiment.patch) and phases.py in the current directory
B=$1; P=$2; shift 2
for t in "$@"; do
  /usr/bin/time -f "cpu=%U sys=%S rss=%MkB" -o time.tmp env DALI_BATCH=$B DALI_PERSIST=$P LEAN_NUM_THREADS=$B python3 phases.py ./daliowl.par 150 $t | tr '\n' '\t'
  cat time.tmp | tail -1
  env DALI_BATCH=$B DALI_PERSIST=$P LEAN_NUM_THREADS=$B timeout 150 ./daliowl.par < $t 2>/dev/null | md5sum | cut -c1-8 > md5.$B.$P.$(basename $t .json)
done

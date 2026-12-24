#!/bin/sh
# Render every OWL 2 test document in Turtle, OWL/XML, Manchester and functional syntax with the
# OWL API (ROBOT's jar, fetched here, not vendored), for scripts/stage5.py --syntax ttl|owx|omn|ofn.
set -eu
JAR=data/tools/robot.jar
mkdir -p data/tools/classes
if [ ! -f "$JAR" ]; then
  tmp=$(mktemp "$JAR.XXXXXX")
  curl -fsSL https://github.com/ontodev/robot/releases/download/v1.9.8/robot.jar -o "$tmp"
  echo "6f518b0293d8146d8a5a168c53607a952effb66bcaf3c6539996d7ec5c5f05f8  $tmp" | sha256sum -c -
  mv "$tmp" "$JAR"
fi
javac -nowarn -cp "$JAR" -d data/tools/classes scripts/Convert.java
rm -rf data/owl2/docs
python3 -B scripts/stage5.py --export data/owl2/docs
java -cp "$JAR:data/tools/classes" Convert data/owl2/docs/list.tsv 2>/dev/null
ls data/owl2/docs | sed 's/.*\.//' | sort | uniq -c

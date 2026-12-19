#!/bin/sh
# Fetch the DL'98 TBox benchmark (32 KRSS ontologies with expected classifications) from the
# Pellet repository into data/dl98/tbox. The data is not part of this repository; Pellet is
# AGPL-licensed, and only its test data is used, never its code.
set -eu
DEST=${1:-data/dl98}
REPO=https://github.com/stardog-union/pellet.git
SUB=test/src/test/resources/test/data/dl-benchmark/tbox
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
git clone -q --depth 1 --filter=blob:none --sparse "$REPO" "$TMP/pellet"
git -C "$TMP/pellet" sparse-checkout set "$SUB"
mkdir -p "$DEST/tbox"
cp "$TMP/pellet/$SUB"/*.tkb "$TMP/pellet/$SUB"/*.tree "$DEST/tbox/"
echo "fetched $(ls "$DEST/tbox"/*.tkb | wc -l) ontologies into $DEST/tbox"

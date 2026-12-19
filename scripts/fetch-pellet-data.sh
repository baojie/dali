#!/bin/sh
# Fetch data only; no Pellet implementation is copied into the project.
set -eu
DEST=${1:-data/pellet}
SUB=test/src/test/resources/test/data
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
git clone -q --depth 1 --filter=blob:none --sparse https://github.com/stardog-union/pellet.git "$TMP/pellet"
git -C "$TMP/pellet" sparse-checkout set "$SUB"
mkdir -p "$DEST"
cp -R "$TMP/pellet/$SUB/." "$DEST/"
git -C "$TMP/pellet" rev-parse HEAD > "$DEST/SOURCE_COMMIT"
echo "fetched Pellet test data into $DEST"

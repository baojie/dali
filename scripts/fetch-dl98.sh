#!/bin/sh
# Compatibility entry point; fetch-pellet-data.sh also fetches the Stage 1 suites.
set -eu
DEST=${1:-data/dl98}
scripts/fetch-pellet-data.sh
mkdir -p "$DEST/tbox"
cp data/pellet/dl-benchmark/tbox/*.tkb data/pellet/dl-benchmark/tbox/*.tree "$DEST/tbox/"
echo "fetched $(ls "$DEST/tbox"/*.tkb | wc -l) ontologies into $DEST/tbox"

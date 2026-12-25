#!/bin/sh
# Fetch the ORE 2015 reasoner competition corpus (1,920 ontologies, 725 MB zipped, 21 GB unpacked)
# from Zenodo (record 18578, CC BY-NC-ND 4.0). Data only; nothing from it goes into the repository.
# Give DEST on a disk with 22 GB free; a symlink at data/ore2015 is fine.
set -eu
DEST=${1:-data/ore2015}
mkdir -p "$DEST"
if [ ! -f "$DEST/ore2015_sample.zip" ]; then
  tmp=$(mktemp "$DEST/zip.XXXXXX")
  curl -fsSL https://zenodo.org/api/records/18578/files/ore2015_sample.zip/content -o "$tmp"
  mv "$tmp" "$DEST/ore2015_sample.zip"
fi
[ -d "$DEST/pool_sample" ] || unzip -q "$DEST/ore2015_sample.zip" -d "$DEST"
echo "ORE 2015 corpus in $DEST/pool_sample"

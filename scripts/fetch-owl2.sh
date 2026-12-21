#!/bin/sh
set -eu
mkdir -p data/owl2
cd data/owl2
tmp=$(mktemp ./all.rdf.XXXXXX)
trap 'rm -f "$tmp"' EXIT
curl -fsSL https://www.w3.org/2009/11/owl-test/all.rdf -o "$tmp"
echo "5383f1ddf4cf2f03703a2f886f41d4e5bc375633a1cfa94a03254fd89330f8bb  $tmp" | sha256sum -c -
mv "$tmp" all.rdf

#!/bin/sh
# Fetch the W3C RDF 1.1 Turtle and N-Triples test suites (data only).
set -eu
DEST=${1:-data/rdf-tests}
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
git clone -q --depth 1 --filter=blob:none --sparse https://github.com/w3c/rdf-tests.git "$TMP/rdf-tests"
git -C "$TMP/rdf-tests" sparse-checkout set rdf/rdf11/rdf-turtle rdf/rdf11/rdf-n-triples
mkdir -p "$DEST"
cp -R "$TMP/rdf-tests/rdf/rdf11/rdf-turtle" "$TMP/rdf-tests/rdf/rdf11/rdf-n-triples" "$DEST/"
git -C "$TMP/rdf-tests" rev-parse HEAD > "$DEST/SOURCE_COMMIT"
echo "fetched the RDF 1.1 Turtle and N-Triples tests into $DEST"

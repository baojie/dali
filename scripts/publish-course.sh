#!/bin/sh
# Build both editions and upload the PDFs to the GitHub release "course".
# The release is never marked "latest", so it does not displace code releases.
#   scripts/publish-course.sh          build and upload
#   scripts/publish-course.sh build    build only
set -eu
cd "$(dirname "$0")/../course"
repo=baojie/dali
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for lang in en zh; do
    tectonic --outdir "$out" "$lang/syllabus.tex"
    mv "$out/syllabus.pdf" "$out/reasoner-optimization-syllabus-$lang.pdf"
done
if [ "${1:-}" = build ]; then exit 0; fi
gh release view course -R "$repo" >/dev/null 2>&1 ||
    gh release create course -R "$repo" --latest=false \
        --title "Course: Optimization Techniques for Ontology Reasoners" \
        --notes "PDFs of the public course, updated in place. Sources are in course/. Text: CC BY 4.0."
gh release upload course -R "$repo" --clobber "$out"/*.pdf

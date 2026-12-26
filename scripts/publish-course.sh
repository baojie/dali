#!/bin/sh
# Build the course (both editions), upload the PDFs to the GitHub release "course",
# and publish site/ with the HTML version of the course to the gh-pages branch, which serves https://dali.baojie.dev.
# The release is never marked "latest", so it does not displace code releases.
#   scripts/publish-course.sh          build, upload, publish the site
#   scripts/publish-course.sh build    build only
#   scripts/publish-course.sh site     publish the site only
set -eu
top=$(cd "$(dirname "$0")/.." && pwd)
cd "$top/course"
repo=baojie/dali
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir "$out/pdf"
if [ "${1:-}" != site ]; then
for lang in en zh; do
    for src in "$lang"/syllabus.tex "$lang"/notes.tex "$lang"/slides/*.tex; do
        name=$(basename "$src" .tex)
        case $src in */slides/*) kind=slides-$name ;; *) kind=$name ;; esac
        (cd "$(dirname "$src")" && tectonic --outdir "$out" "$name.tex")
        mv "$out/$name.pdf" "$out/pdf/reasoner-optimization-$kind-$lang.pdf"
    done
done
# One PDF of notes per lecture: the full notes with only that lecture included.
for lang in en zh; do
    for src in "$lang"/lectures/[0-9]*.tex; do
        name=$(basename "$src" .tex)
        num=${name%%-*}
        sed -e '/\\input{lectures\//d' -e '/\\setcounter{section}/d' -e '/\\tableofcontents/d' "$lang/notes.tex" |
            sed "s|^\\\\bibliographystyle|\\\\setcounter{section}{$((${num#0} - 1))}\\\\input{lectures/$name.tex}\\n&|" > "$lang/one-lecture.tex"
        (cd "$lang" && tectonic --outdir "$out" one-lecture.tex)
        rm "$lang/one-lecture.tex"
        mv "$out/one-lecture.pdf" "$out/pdf/reasoner-optimization-notes-$name-$lang.pdf"
    done
done
if [ "${1:-}" = build ]; then ls "$out/pdf"; exit 0; fi
gh release view course -R "$repo" >/dev/null 2>&1 ||
    gh release create course -R "$repo" --latest=false \
        --title "Course: Optimization Techniques for Ontology Reasoners" \
        --notes "PDFs of the public course, updated in place. Home: https://dali.baojie.dev. Text: CC BY 4.0."
gh release upload course -R "$repo" --clobber "$out"/pdf/*.pdf
fi

# The site branch holds only the site, one commit per publication.
cd "$top"
mkdir "$out/www"
cp -R site/. "$out/www"
python3 scripts/course-web.py "$out/www"
export GIT_INDEX_FILE="$out/index"
git --work-tree="$out/www" add -A -f .
tree=$(git write-tree)
unset GIT_INDEX_FILE
if git fetch -q github gh-pages 2>/dev/null; then
    parent=$(git rev-parse FETCH_HEAD)
    [ "$(git rev-parse "$parent^{tree}")" = "$tree" ] && exit 0
    commit=$(git commit-tree "$tree" -p "$parent" -m "Publish the course site")
else
    commit=$(git commit-tree "$tree" -m "Publish the course site")
fi
git push github "$commit:refs/heads/gh-pages"

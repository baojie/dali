#!/usr/bin/env python3
"""Writes the browsable (HTML) version of the course from its LaTeX sources, with pandoc.

Usage: python3 scripts/course-web.py OUTDIR
Adds to OUTDIR, for English at the root and for Chinese under zh/: notes/<slug>/, slides/<slug>/,
catalogue/, references/ and syllabus/. Math is MathML, so the pages need no external library.
"""
import concurrent.futures
import importlib.util
import pathlib
import re
import subprocess
import sys
import tempfile

top = pathlib.Path(__file__).resolve().parent.parent
course = top / "course"
spec = importlib.util.spec_from_file_location("site", top / "scripts" / "course-site.py")
site = importlib.util.module_from_spec(spec)
spec.loader.exec_module(site)

LECTURES = [(n, f"{n:02d}-{slug}", en, zh) for _, _, lecs in site.PARTS for n, slug, en, zh in lecs]
assert len({l[0] for l in LECTURES}) == len(LECTURES), "a lecture is listed twice"
MACROS = [l for l in (course / "common" / "lecture.tex").read_text().splitlines() if l.startswith("\\newcommand")]


def tr(lang, en, zh):
    return en if lang == "en" else zh


def convert(lang, body, extra_macros=()):
    """LaTeX fragment to an HTML fragment."""
    body = body.replace("\\texttt{/\\char`\\\\}", "\\verb|/\\|")
    body = re.sub(r"\\input\{[./]*common/figures/([\w-]+)\.tex\}", r"\\includegraphics{/fig/\1.svg}", body)
    head = MACROS + list(extra_macros) + [
        "\\providecommand{\\bigsqcap}{\\mathop{\\sqcap}}",
        "\\newtheorem{example}{%s}" % tr(lang, "Example", "例"),
        "\\newtheorem{exercise}{%s}" % tr(lang, "Exercise", "练习"),
    ]
    tex = "\n".join(head) + "\n\\begin{document}\n" + body + "\n\\end{document}\n"
    args = ["pandoc", "-f", "latex", "-t", "html", "--mathml", "--section-divs", "--shift-heading-level-by=1",
            "--citeproc", "--bibliography", str(course / "refs.bib"), "--metadata", "link-citations=true",
            "--metadata", "reference-section-title=" + tr(lang, "References", "参考文献"),
            "--metadata", "lang=" + lang]
    out = subprocess.run(args, input=tex, capture_output=True, text=True, check=True)
    for line in out.stderr.splitlines():
        if ("citeproc" in line.lower() or "could not" in line.lower()) and "translations" not in line:
            print("warning:", line, file=sys.stderr)
    return out.stdout


CSS = """
:root{color-scheme:light dark;--bg:#fbfaf7;--fg:#1d1c1a;--mut:#6b675f;--line:#e3dfd6;--acc:#9a3b1f;--card:#fff;
--serif:"Iowan Old Style","Palatino Linotype",Palatino,"Source Han Serif SC","Noto Serif CJK SC","Songti SC",serif;
--sans:system-ui,-apple-system,"Segoe UI","PingFang SC","Noto Sans CJK SC","Microsoft YaHei",sans-serif;
--mono:ui-monospace,"SF Mono",Menlo,Consolas,monospace}
@media (prefers-color-scheme:dark){:root{--bg:#161513;--fg:#ece9e2;--mut:#a29d93;--line:#34312c;--acc:#e8875f;--card:#1e1d1a}}
*{box-sizing:border-box}
html{background:var(--bg);color:var(--fg)}
body{font:16.5px/1.75 var(--sans);max-width:46rem;margin:0 auto;padding:1.25rem 1.25rem 4rem;overflow-wrap:break-word}
a{color:var(--acc);text-underline-offset:.18em}
nav{display:flex;flex-wrap:wrap;justify-content:space-between;gap:.5rem 1rem;font-size:.88rem;border-bottom:1px solid var(--line);padding-bottom:.7rem}
nav span{display:inline-flex;gap:1rem;flex-wrap:wrap}
h1,h2,h3,h4{font-family:var(--serif);line-height:1.3}
h1{font-size:1.9rem;margin:2rem 0 1rem}
h2{font-size:1.35rem;margin:2.2rem 0 .7rem}
h3{font-size:1.15rem;margin:1.8rem 0 .5rem}
h4,h5{font-size:1rem;margin:1.4rem 0 .3rem}
table{border-collapse:collapse;margin:1rem auto;display:block;width:max-content;max-width:100%;overflow-x:auto}
th,td{border-bottom:1px solid var(--line);padding:.3rem .7rem;text-align:left;vertical-align:top}
pre{background:var(--card);border:1px solid var(--line);border-radius:.4rem;padding:.7rem .9rem;overflow-x:auto;font:.85rem/1.55 var(--mono)}
code{font-family:var(--mono);font-size:.9em}
.exercise,.example{margin:1rem 0;padding:.1rem 1rem;border-left:3px solid var(--line)}
#refs{font-size:.88rem;color:var(--mut)}
.csl-entry{display:list-item;list-style:disc;margin:.35rem 0 .35rem 1.2rem}
.pager{display:flex;justify-content:space-between;gap:1rem;margin-top:3rem;border-top:1px solid var(--line);padding-top:1rem}
body.deck{max-width:60rem}
.cat td:nth-child(-n+3):not(:first-child){white-space:nowrap}
img{display:block;margin:1.2rem auto;max-width:100%;height:auto;background:#fff;border-radius:.4rem;padding:.4rem;zoom:1.25}
.slide img{max-height:65%;zoom:1.5;margin:auto}
.slide{background:var(--card);border:1px solid var(--line);border-radius:.6rem;padding:1.2rem 2.2rem;margin:1.2rem 0;aspect-ratio:16/9;overflow:auto;display:flex;flex-direction:column;justify-content:safe center;font-size:1.15rem;scroll-margin-top:.5rem}
.slide h2{margin:0 0 1rem;color:var(--acc)}
.block{border-left:3px solid var(--acc);padding:.1rem 1rem;margin:.6rem 0}
.block>p:first-child>span:first-child{display:block;font-weight:700}
.columns{display:flex;gap:1.5rem;flex-wrap:wrap}
.column{flex:1;min-width:14rem}
.column>p:first-child>span:first-child{display:none}
.slide pre{font-size:.8rem}
.slide .num{align-self:flex-end;margin-top:auto;font:.75rem var(--mono);color:var(--mut)}
button{font:inherit;cursor:pointer;background:none;color:var(--acc);border:1px solid var(--line);border-radius:.4rem;padding:0 .7rem}
body.present{max-width:none;padding:0;overflow:hidden}
body.present nav,body.present .pager{display:none}
body.present .slide{display:none;margin:0;border:0;border-radius:0;aspect-ratio:auto;height:100vh;padding:4vh 8vw;font-size:clamp(1rem,2.6vw,2rem)}
body.present .slide.on{display:flex}
@media (max-width:40rem){.slide{aspect-ratio:auto;padding:1rem}}
@media print{nav,.pager{display:none}.slide{break-inside:avoid}}
"""

DECK_JS = """
const s=[...document.querySelectorAll('.slide')];let i=0;
const show=n=>{i=Math.max(0,Math.min(s.length-1,n));s.forEach((e,k)=>e.classList.toggle('on',k===i));
if(!document.body.classList.contains('present'))s[i].scrollIntoView()};
const present=on=>{document.body.classList.toggle('present',on);show(i);
if(on)document.documentElement.requestFullscreen?.();else if(document.fullscreenElement)document.exitFullscreen()};
document.getElementById('play').onclick=()=>present(true);
addEventListener('keydown',e=>{if(['ArrowRight','PageDown',' '].includes(e.key)){e.preventDefault();show(i+1)}
else if(['ArrowLeft','PageUp'].includes(e.key)){e.preventDefault();show(i-1)}
else if(e.key==='Escape')present(false);else if(e.key==='f')present(true)});
addEventListener('click',e=>{if(document.body.classList.contains('present')&&!e.target.closest('a'))show(i+(e.clientX<innerWidth/3?-1:1))});
document.addEventListener('fullscreenchange',()=>{if(!document.fullscreenElement&&document.body.classList.contains('present'))present(false)});
"""


def figures(out):
    """Compile every figure of the lectures to an SVG file."""
    lecture = (course / "common" / "lecture.tex").read_text()
    preamble = "\n".join(MACROS) + "\n" + lecture[lecture.index("% Figures of the lectures"):]
    (out / "fig").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        for f in sorted((course / "common" / "figures").glob("*.tex")):
            tex = ("\\documentclass[border=4pt]{standalone}\n\\usepackage{amsmath,amssymb}\n" + preamble
                   + "\\begin{document}\n" + f.read_text() + "\\end{document}\n")
            (pathlib.Path(tmp) / f.name).write_text(tex)
            subprocess.run(["tectonic", f.name], cwd=tmp, check=True, capture_output=True)
            subprocess.run(["pdftocairo", "-svg", f"{tmp}/{f.stem}.pdf", out / "fig" / f"{f.stem}.svg"], check=True)


def page(out, lang, path, title, body, links, pager="", deck=False):
    """Write one page. `path` is relative to the language root, such as notes/04-tableau/."""
    root = tr(lang, "/", "/zh/")
    other = tr(lang, "/zh/", "/")
    switch = f'<a href="{other}{path}">{tr(lang, "中文", "English")}</a>'
    nav = (f'<nav><span><a href="{root}">{tr(lang, "← Course", "← 课程主页")}</a></span>'
           f'<span>{links}{switch}<a href="https://github.com/baojie/dali">GitHub</a></span></nav>')
    html = (f'<!doctype html>\n<html lang="{lang}">\n<head>\n<meta charset="utf-8">\n'
            f'<meta name="viewport" content="width=device-width, initial-scale=1">\n<title>{title}</title>\n'
            f'<link rel="stylesheet" href="/course.css">\n</head>\n<body{" class=deck" if deck else ""}>\n'
            f'{nav}\n{body}\n{pager}\n' + (f'<script>{DECK_JS}</script>\n' if deck else "") + "</body>\n</html>\n")
    d = out / tr(lang, "", "zh") / path
    d.mkdir(parents=True, exist_ok=True)
    (d / "index.html").write_text(html)


def pager(lang, kind, k):
    root = tr(lang, "/", "/zh/")
    def link(j, arrow_before, arrow_after):
        if not 0 <= j < len(LECTURES):
            return "<span></span>"
        n, slug, en, zh = LECTURES[j]
        return f'<a href="{root}{kind}/{slug}/">{arrow_before}{n}. {tr(lang, en, zh)}{arrow_after}</a>'
    return f'<div class="pager">{link(k - 1, "← ", "")}{link(k + 1, "", " →")}</div>'


def notes(out, lang, k):
    n, slug, en, zh = LECTURES[k]
    body = convert(lang, (course / lang / "lectures" / f"{slug}.tex").read_text())
    title = tr(lang, f"Lecture {n}: {en}", f"第 {n} 讲：{zh}")
    body = re.sub(r"(<h2[^>]*>).*?(</h2>)", lambda m: f'<h1>{title}</h1>', body, count=1, flags=re.S)
    links = (f'<a href="{tr(lang, "/", "/zh/")}slides/{slug}/">{tr(lang, "Slides", "课件")}</a>'
             f'<a href="{site.pdf(f"notes-{slug}", lang)}">PDF</a>')
    page(out, lang, f"notes/{slug}/", title, body, links, pager(lang, "notes", k))


def slides(out, lang, k):
    n, slug, en, zh = LECTURES[k]
    tex = (course / lang / "slides" / f"{slug}.tex").read_text()
    frames = re.findall(r"\\begin\{frame\}(?:\[fragile\])?\{(.*?)\}\n(.*?)\n\\end\{frame\}", tex, flags=re.S)
    body = "\n".join("\\section{%s}\n%s" % (t, b.replace("\\relax\n", "")) for t, b in frames)
    html = convert(lang, body)
    parts = re.split(r'(?=<section [^>]*class="level2")', html)
    cards = [re.sub(r'^<section ([^>]*)class="level2"', r'<section \1class="slide"', p.strip())
             for p in parts if p.strip()]
    assert len(cards) == len(frames), (lang, slug, len(cards), len(frames))
    title = tr(lang, f"Lecture {n}: {en}", f"第 {n} 讲：{zh}")
    total = len(cards) + 1
    cards = [c[: c.rindex("</section>")] + f'<span class="num">{j}/{total}</span></section>'
             for j, c in enumerate(cards, 2)]
    first = (f'<section class="slide on"><h1>{title}</h1><p>{tr(lang, "Optimization Techniques for Ontology Reasoners", "本体推理机优化技术")}'
             f'<br>Jie Bao · CC BY 4.0</p><span class="num">1/{total}</span></section>')
    links = (f'<button type="button" id="play" title="f">{tr(lang, "Present", "放映")}</button>'
             f'<a href="{tr(lang, "/", "/zh/")}notes/{slug}/">{tr(lang, "Notes", "讲义")}</a>'
             f'<a href="{site.pdf(f"slides-{slug}", lang)}">PDF</a>')
    page(out, lang, f"slides/{slug}/", title, first + "\n".join(cards), links, pager(lang, "slides", k), deck=True)


def catalogue(out, lang):
    tex = (course / lang / "lectures" / "a1-catalogue.tex").read_text()
    tex = tex.replace("\\appendix\n", "").replace("\\endhead", "")
    tex = re.sub(r"\\begin\{longtable\}\{.*\}\n", r"\\begin{longtable}{lllll}\n", tex)
    body = link_tags(convert(lang, tex))
    assert body.count("<table") >= 8, (lang, "catalogue tables were not converted")
    body = re.sub(r"<h2([^>]*)>(.*?)</h2>", r"<h1>\2</h1>", body, count=1, flags=re.S)
    page(out, lang, "catalogue/", tr(lang, "Catalogue of optimization techniques", "优化技术清单"), f'<div class="cat">{body}</div>',
         f'<a href="{site.pdf("notes", lang)}">PDF</a>')


def link_tags(html):
    """Link each version tag to the commit it names; not every tag is on GitHub."""
    def link(m):
        rev = subprocess.run(["git", "-C", str(top), "rev-list", "-n1", m.group(1)], capture_output=True, text=True, check=True)
        return f'<a href="https://github.com/baojie/dali/tree/{rev.stdout.strip()}"><code>{m.group(1)}</code></a>'
    return re.sub(r"<code>(v\d+\.\d+\.\d+)</code>", link, html)


def references(out, lang):
    title = tr(lang, "References", "参考文献")
    head = "\\nocite{*}\n"
    body = convert(lang, head)
    page(out, lang, "references/", title, f"<h1>{title}</h1>\n" + re.sub(r"<h[12][^>]*>.*?</h[12]>", "", body, flags=re.S), "")


def syllabus(out, lang):
    tex = (course / lang / "syllabus.tex").read_text()
    macro = tex[tex.index("\\newcommand{\\lecture}"): tex.index("\\title{")]
    body = tex[tex.index("\\tableofcontents") + len("\\tableofcontents"): tex.index("\\bibliographystyle")]
    html = convert(lang, body, [macro])
    title = tr(lang, "Syllabus", "课程大纲")
    page(out, lang, "syllabus/", title, f"<h1>{title}</h1>\n{html}", f'<a href="{site.pdf("syllabus", lang)}">PDF</a>')


if __name__ == "__main__":
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    (out / "course.css").write_text(CSS)
    figures(out)
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        jobs = [pool.submit(f, out, lang, k) for lang in ("en", "zh") for k in range(len(LECTURES)) for f in (notes, slides)]
        jobs += [pool.submit(f, out, lang) for lang in ("en", "zh") for f in (catalogue, references, syllabus)]
        for j in jobs:
            j.result()
    print(len(jobs), "pages")

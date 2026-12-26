#!/usr/bin/env python3
"""Writes the course home pages (design by the design agent): site/index.html in English and
site/zh/index.html in Chinese.

Both come from the same table, one row per lecture, so neither can lag.
RELEASED lists the lectures whose PDFs are in the GitHub release; others show "coming soon"
instead of a dead link.

Usage: python3 scripts/course-site.py
"""
import html
import pathlib

REL = "https://github.com/baojie/dali/releases/download/course/reasoner-optimization-"

# Lectures whose notes and slides are in the release
RELEASED = set(range(0, 19))
TECHNIQUES = 71

PARTS = [
    ("Foundations", "基础", [
        (0, "lean", "A short introduction to Lean", "Lean 语言入门"),
        (1, "ontologies", "Ontologies and reasoning", "本体与推理"),
        (2, "dl", "Description logics: syntax and semantics", "描述逻辑的语法与语义"),
        (3, "owl", "OWL", "OWL"),
        (4, "tableau", "Tableau calculi", "Tableau 方法基础"),
    ]),
    ("Making one satisfiability test fast", "让一次可满足性测试变快", [
        (5, "architecture", "Architecture of a reasoner", "推理机的架构"),
        (6, "preprocessing", "Preprocessing", "预处理"),
        (7, "search", "Search", "搜索"),
        (8, "model-size", "Model size: blocking and hypertableau", "模型规模：阻塞与 hypertableau"),
        (9, "caching", "Caching and reuse", "缓存与复用"),
        (10, "counting", "Numbers, nominals and data", "数量、nominal 与数据"),
    ]),
    ("Reasoning services", "推理服务", [
        (11, "classification", "Classification and realization", "分类与实例化"),
        (12, "abox", "ABoxes and query answering", "ABox 与查询回答"),
    ]),
    ("Beyond one tableau", "超出单一 tableau", [
        (13, "saturation", "Consequence-based reasoning and saturation", "基于推论（consequence-based）的推理与饱和"),
        (14, "modules", "Modules, increments, parallelism", "模块化、增量与并行"),
        (15, "explanation", "Explanation", "解释"),
    ]),
    ("Trust and measurement", "可信与度量", [
        (16, "correctness", "Correctness: testing and certificates", "正确性：测试与证书"),
        (17, "benchmarking", "Benchmarking and ablation", "基准测试与消融"),
        (18, "strategy", "Choosing strategies", "策略选择"),
    ]),
]

e = html.escape


SITE = "https://dali.baojie.dev/"
LANG = "en"  # the page being written


def bi(en, zh):
    """The text for the language of the page being written."""
    return en if LANG == "en" else zh


def pdf(kind, lang):
    return f"{REL}{kind}-{lang}.pdf"


def lecture(n, slug, en, zh):
    num = f"{n:02d}"
    if n in RELEASED:
        root = bi("/", "/zh/")
        links = (
            f'<a class="pill" href="{root}slides/{num}-{slug}/">{bi("Slides", "课件")}</a>'
            f'<a class="pill" href="{root}notes/{num}-{slug}/">{bi("Notes", "讲义")}</a>'
            f'<span class="pdf">PDF: <a href="{pdf(f"slides-{num}-{slug}", LANG)}">{bi("slides", "课件")}</a> · '
            f'<a href="{pdf(f"notes-{num}-{slug}", LANG)}">{bi("notes", "讲义")}</a></span>'
        )
        cls = ""
    else:
        links = '<span class="soon">' + bi("coming soon", "待发布") + "</span>"
        cls = ' class="pending"'
    return (
        f'<li{cls}><span class="n">{num}</span>'
        f'<span class="t"><a href="{bi("/", "/zh/")}notes/{num}-{slug}/">{bi(e(en), e(zh))}</a></span>'
        f'<span class="l">{links}</span></li>'
    )


def page():
    total = sum(len(p[2]) for p in PARTS)
    nav, body = [], []
    for i, (en, zh, lec) in enumerate(PARTS, 1):
        first, last = lec[0][0], lec[-1][0]
        nav.append(
            f'<li><a href="#p{i}"><b>{i}</b>{bi(e(en), e(zh))}'
            f'<small>{first:02d}–{last:02d}</small></a></li>'
        )
        body.append(
            f'<section id="p{i}" class="part"><h3><span class="pn">'
            f'{bi(f"Part {i}", f"第 {i} 部分")}</span>{bi(e(en), e(zh))}</h3>'
            f'<ol>{"".join(lecture(*x) for x in lec)}</ol></section>'
        )
    return TEMPLATE.format(
        **snips(), lang=LANG, site=SITE, url=SITE + bi("", "zh/"),
        title=bi("Optimization Techniques for Ontology Reasoners", "本体推理机优化技术"),
        en_on=bi(' aria-current="page"', ""), zh_on=bi("", ' aria-current="page"'),
        nav="".join(nav), parts="".join(body), total=total,
        nparts=len(PARTS), tech=TECHNIQUES,
        syl=pdf("syllabus", LANG), notes=pdf("notes", LANG), slidesall=pdf("slides-all", LANG),
    )


TEMPLATE = """<!doctype html>
<html lang="{lang}">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<link rel="canonical" href="{url}">
<link rel="alternate" hreflang="en" href="{site}">
<link rel="alternate" hreflang="zh" href="{site}zh/">
<link rel="alternate" hreflang="x-default" href="{site}">
<meta name="description" content="{description}">
<style>
:root{{color-scheme:light dark;--bg:#fbfaf7;--fg:#1d1c1a;--mut:#6b675f;--line:#e3dfd6;--acc:#9a3b1f;--accbg:#f4e6df;--card:#fff;
--serif:"Iowan Old Style","Palatino Linotype",Palatino,"Source Han Serif SC","Noto Serif CJK SC","Songti SC",serif;
--sans:system-ui,-apple-system,"Segoe UI","PingFang SC","Noto Sans CJK SC","Microsoft YaHei",sans-serif;
--mono:ui-monospace,"SF Mono",Menlo,Consolas,monospace}}
@media (prefers-color-scheme:dark){{:root{{--bg:#161513;--fg:#ece9e2;--mut:#a29d93;--line:#34312c;--acc:#e8875f;--accbg:#3a2419;--card:#1e1d1a}}}}
*{{box-sizing:border-box}}
html{{background:var(--bg);color:var(--fg)}}
body{{font:16.5px/1.7 var(--sans);max-width:52rem;margin:0 auto;padding:1.25rem 1.25rem 3rem}}
a{{color:var(--acc);text-underline-offset:.18em}}
.top{{display:flex;justify-content:space-between;align-items:center;font-size:.85rem;color:var(--mut)}}
.right{{display:inline-flex;align-items:center;gap:.9rem}}
.gh{{font-weight:600;text-decoration:none}}
.seg{{display:inline-flex;border:1px solid var(--line);border-radius:999px;overflow:hidden}}
.seg a{{color:var(--mut);padding:.25rem .8rem;text-decoration:none}}
.seg a[aria-current]{{background:var(--fg);color:var(--bg)}}
header{{padding:2.8rem 0 2rem;border-bottom:1px solid var(--line)}}
.kicker{{font:600 .78rem/1 var(--sans);letter-spacing:.12em;text-transform:uppercase;color:var(--acc)}}
h1{{font:600 clamp(1.9rem,5vw,2.8rem)/1.2 var(--serif);margin:.7rem 0 .3rem;letter-spacing:-.01em}}
.alt{{font:italic 1.05rem/1.4 var(--serif);color:var(--mut);margin:0 0 1.3rem}}
.lede{{font-size:1.08rem;max-width:40rem;margin:0 0 1.4rem}}
.facts{{display:flex;flex-wrap:wrap;gap:.4rem 1.4rem;padding:0;margin:0 0 1.6rem;list-style:none;color:var(--mut);font-size:.9rem}}
.facts b{{font:600 1.15rem var(--mono);color:var(--fg);margin-right:.3rem}}
.cta{{display:flex;flex-wrap:wrap;gap:.6rem}}
.btn{{display:inline-flex;align-items:center;gap:.45rem;padding:.6rem 1.05rem;border-radius:.5rem;text-decoration:none;font-weight:600;border:1px solid var(--acc)}}
.btn.primary{{background:var(--acc);color:var(--bg)}}
.btn small{{font:400 .75rem var(--mono);opacity:.8}}
h2{{font:600 1.35rem/1.3 var(--serif);margin:2.6rem 0 1rem}}
.map{{list-style:none;padding:0;margin:0 0 1.5rem;display:grid;grid-template-columns:repeat(auto-fit,minmax(9.2rem,1fr));gap:.5rem}}
.map a{{display:flex;flex-direction:column;height:100%;padding:.7rem .8rem;border:1px solid var(--line);border-radius:.5rem;background:var(--card);color:var(--fg);text-decoration:none;font-size:.88rem;line-height:1.35}}
.map a:hover{{border-color:var(--acc)}}
.map b{{font:600 .8rem var(--mono);color:var(--acc);margin-bottom:.3rem}}
.map small{{margin-top:auto;padding-top:.4rem;font:.75rem var(--mono);color:var(--mut)}}
.part{{scroll-margin-top:1rem}}
.part h3{{display:flex;flex-direction:column;font:600 1.08rem/1.35 var(--serif);margin:2rem 0 .3rem}}
.pn{{font:600 .72rem/1 var(--sans);letter-spacing:.1em;text-transform:uppercase;color:var(--mut);margin-bottom:.35rem}}
.part ol{{list-style:none;padding:0;margin:0}}
.part li{{display:grid;grid-template-columns:2.6rem 1fr auto;align-items:baseline;gap:.6rem;padding:.62rem 0;border-bottom:1px solid var(--line)}}
.n{{font:500 .9rem var(--mono);color:var(--acc)}}
.pending .n,.pending .t{{color:var(--mut)}}
.l{{display:flex;gap:.35rem;white-space:nowrap}}
.pill{{font-size:.8rem;line-height:1.5;padding:0 .6rem;border-radius:999px;background:var(--accbg);text-decoration:none;font-weight:600}}
.pill.ghost{{background:none;border:1px solid var(--line);color:var(--mut);font-weight:400}}
.t a{{color:inherit;text-decoration:none}}
.t a:hover{{color:var(--acc);text-decoration:underline}}
.pdf{{font-size:.75rem;color:var(--mut);align-self:center;margin-left:.3rem}}
.pdf a{{color:var(--mut)}}
.soon{{font-size:.78rem;color:var(--mut)}}
.src{{display:grid;grid-template-columns:repeat(auto-fit,minmax(16rem,1fr));gap:.7rem}}
.src a{{display:block;padding:.9rem 1rem;border:1px solid var(--line);border-radius:.5rem;background:var(--card);color:var(--fg);text-decoration:none}}
.src a:hover{{border-color:var(--acc)}}
.src b{{display:block;font-family:var(--serif);margin-bottom:.15rem}}
.src span span{{color:var(--mut);font-size:.88rem}}
footer{{margin-top:3rem;padding-top:1rem;border-top:1px solid var(--line);font-size:.85rem;color:var(--mut);display:flex;justify-content:space-between;flex-wrap:wrap;gap:.5rem}}
footer a{{color:inherit}}
:focus-visible{{outline:2px solid var(--acc);outline-offset:2px}}
@media (max-width:34rem){{.part li{{grid-template-columns:2rem 1fr}}.l{{grid-column:2;flex-wrap:wrap}}.part li.pending{{grid-template-columns:2rem 1fr auto}}.pending .l{{grid-column:auto}}}}
@media print{{.top,.cta,.map{{display:none}}}}
</style>
</head>
<body>
<div class="top">
<span>{bi_draft}</span>
<span class="right"><a class="gh" href="https://github.com/baojie/dali">GitHub</a>
<div class="seg" role="group" aria-label="Language"><a href="/" lang="en"{en_on}>EN</a><a href="/zh/" lang="zh"{zh_on}>中文</a></div></span>
</div>
<header>
<div class="kicker">{bi_kicker}</div>
<h1>{bi_title}</h1>
<p class="alt">{bi_alt}</p>
<p class="lede">{lede}</p>
<ul class="facts">
<li><b>{total}</b>{bi_lect}</li><li><b>{nparts}</b>{bi_parts}</li><li><b>{tech}</b>{bi_tech}</li><li><b>2</b>{bi_langs}</li>
</ul>
<div class="cta">
<a class="btn primary" href="{root}notes/00-lean/">{bi_read}</a>
<a class="btn" href="{root}syllabus/">{bi_syl}</a>
<a class="btn" href="{root}catalogue/">{bi_cat}</a>
<a class="btn" href="{notes}">{bi_notes} <small>PDF · {bi_all}</small></a>
<a class="btn" href="{slidesall}">{bi_slidesall} <small>PDF · {bi_all}</small></a>
<a class="btn" href="https://github.com/baojie/dali">GitHub <small>baojie/dali</small></a>
</div>
</header>
<h2>{bi_lectures}</h2>
<ol class="map">{nav}</ol>
{parts}
<h2 id="appendices">{bi_appendices}</h2>
<div class="src">
<a href="{root}catalogue/"><b>{bi_cat}</b>{bi_cat_text}</a>
<a href="{root}references/"><b>{bi_refs}</b>{bi_refs_text}</a>
</div>
<h2>{bi_sources}</h2>
<div class="src">
<a href="https://github.com/baojie/dali/tree/main/course"><b>course/</b>{bi_src1}</a>
<a href="https://github.com/baojie/dali"><b>Dali</b>{bi_src2}</a>
</div>
<h2 id="acknowledgments">{bi_thanks}</h2>
<p class="thanks">{bi_reviewers}</p>
<footer><span>Jie Bao · Memect Ltd · Memium Labs</span><span>{bi_lic} <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a></span></footer>
</body>
</html>
"""

def snips():
    """The pieces of text of the template, in the language of the page."""
    total = sum(len(p[2]) for p in PARTS)
    return {
        "bi_draft": bi("Public course · draft", "公开课 · 草案"),
        "bi_kicker": bi("Free public course", "免费公开课"),
        "bi_title": bi("Optimization Techniques for Ontology Reasoners", "本体推理机优化技术"),
        "bi_alt": bi('From a correct calculus to a reasoner that finishes',
                     '<span lang="en">Optimization Techniques for Ontology Reasoners</span>'),
        "description": bi("A free public course on the optimization techniques of ontology reasoners.",
                          "免费公开课：本体推理机的优化技术。"),
        "lede": bi("The engineering problems between a correct calculus and a reasoner that finishes, and the "
                   "optimization techniques the literature has for them. For students and engineers who know "
                   "propositional and first-order logic and can program.",
                   "从「演算正确」到「推理机跑得完」之间，有哪些工程问题，文献里有哪些优化技术。"
                   "面向懂命题逻辑和一阶逻辑、会编程的学生与工程师。"),
        "root": bi("/", "/zh/"),
        "bi_slidesall": bi("All slides", "全部课件"),
        "bi_thanks": bi("Acknowledgments to reviewers", "审阅致谢"),
        "bi_reviewers": bi("Guilin Qi, Southeast University", "漆桂林（东南大学）"),
        "bi_appendices": bi("Appendices", "附录"),
        "bi_cat_text": bi(f"{TECHNIQUES} optimization techniques from the literature, each with the Dali version that has it",
                          f"文献中的 {TECHNIQUES} 项优化技术，逐项标出实现它的 Dali 版本"),
        "bi_refs": bi("References", "参考文献"),
        "bi_refs_text": bi("The papers, theses, books and specifications behind the course",
                           "课程依据的论文、学位论文、书和规范"),
        "bi_read": bi("Read online", "在线阅读"),
        "bi_cat": bi("Technique catalogue", "优化技术清单"),
        "bi_notes": bi("All notes", "下载全部讲义"),
        "bi_all": bi(f"all {total}", f"全 {total} 讲"),
        "bi_syl": bi("Syllabus", "课程大纲"),
        "bi_lect": bi("lectures", "讲"),
        "bi_parts": bi("parts", "个部分"),
        "bi_tech": bi("optimization techniques catalogued", "项优化技术清单"),
        "bi_langs": bi("languages, kept in step", "种语言，同步更新"),
        "bi_lectures": bi("Lectures", "课程内容"),
        "bi_sources": bi("Sources", "源文件"),
        "bi_src1": bi("LaTeX sources of the slides, notes and syllabus", "课件、讲义与大纲的 LaTeX 源文件"),
        "bi_src2": bi("The certifying reasoner in Lean used as the running example",
                      "贯穿全课的案例：用 Lean 写的带证书推理机"),
        "bi_lic": bi("Licensed", "许可"),
    }


if __name__ == "__main__":
    site = pathlib.Path(__file__).resolve().parent.parent / "site"
    (site / "zh").mkdir(parents=True, exist_ok=True)
    for LANG, path in (("en", site / "index.html"), ("zh", site / "zh" / "index.html")):
        path.write_text(page())

#!/usr/bin/env python3
"""A guided tour of Dali Reasoner in the terminal, in English or Chinese.

    scripts/tour.py                 start at lesson 1; asks for the language, default from the locale
    scripts/tour.py --lang zh       Chinese, without asking
    scripts/tour.py --lesson 6      start at lesson 6
    scripts/tour.py --list          list the lessons
    scripts/tour.py --no-pause      print everything without stopping

`--markdown` writes the same tour, with real answers, as a page (docs/tutorial*.md).
"""
import argparse
from contextlib import redirect_stdout
import io
import shlex
import sys
import textwrap
import unicodedata

import dali
from tour_lessons import LESSONS

UI = {
    "en": {
        "welcome": "Dali Reasoner: a guided tour",
        "about": "A reasoner reads facts and definitions (an ontology) and tells you what follows from them. "
                 "Dali also shows why: a proof for every YES about all models, a concrete model for every "
                 "NO. Each lesson adds one thing the language can say.",
        "keys": "Enter: continue    s: skip the lesson    q: quit",
        "lesson": "Lesson", "of": "of", "file": "The ontology", "question": "Question", "command": "Run it yourself",
        "try": "Try it", "answer": "press Enter for the answer", "next": "press Enter for the next lesson",
        "done": "That is the tour. Point scripts/dali.py at an ontology of your own.",
        "syntax": "The files use OWL Manchester syntax: `SubClassOf` means \"is a\", `EquivalentTo` defines a class, "
                  "`some` is \"at least one\", `only` is \"all, if any\".",
        "differs": "(this differs from the expected answer; please report it)",
    },
    "zh": {
        "welcome": "Dali Reasoner 上手导览",
        "about": "推理机读入一组事实和定义（本体），告诉你能从中推出什么。Dali 还告诉你为什么："
                 "说“是”时有覆盖所有模型的证明，说“否”时给一个具体的反例模型。每一课让语言多会说一件事。",
        "keys": "回车：继续    s：跳过本课    q：退出",
        "lesson": "第", "of": "课 / 共", "file": "本体", "question": "问题", "command": "自己运行",
        "try": "动手试试", "answer": "按回车看答案", "next": "按回车进入下一课",
        "done": "导览结束。现在可以用 scripts/dali.py 查询你自己的本体了。",
        "syntax": "文件用的是 OWL Manchester 语法：`SubClassOf` 是“是一种”，`EquivalentTo` 是定义一个类，"
                  "`some` 是“至少有一个”，`only` 是“如果有，就全都是”。",
        "differs": "（与预期答案不符，请反馈）",
    },
}


class Skip(Exception):
    pass


def width(c):
    return 2 if unicodedata.east_asian_width(c) in "WF" else 1


def wrap(text, limit=78, indent="  "):
    """textwrap counts a Chinese character as one column; this counts two."""
    if not any(width(c) == 2 for c in text):
        return textwrap.fill(text, limit, initial_indent=indent, subsequent_indent=indent)
    lines, line, used = [], "", 0
    for c in text:
        if used + width(c) > limit - len(indent) and c not in "，。：；！？、）”":
            cut = line.rfind(" ")
            if c.isascii() and c != " " and cut > 0 and line[-1].isascii():  # keep words whole
                lines.append(line[:cut])
                line = line[cut + 1:]
            else:
                lines.append(line)
                line = ""
            used = sum(map(width, line))
        line += c
        used += width(c)
    lines.append(line)
    return "\n".join(indent + x.strip() for x in lines)


def pause(prompt, enabled):
    if not enabled:
        return
    try:
        reply = input(dali.paint("2", f"  [{prompt}] ")).strip().lower()
    except (EOFError, KeyboardInterrupt):
        print()
        sys.exit(0)
    if reply == "q":
        sys.exit(0)
    if reply == "s":
        raise Skip


def choose_lang(default):
    """Ask which language to use; Enter takes the one inferred from the locale."""
    number = {"en": "1", "zh": "2"}[default]
    print("\n  Language / 语言:  1) English   2) 中文")
    while True:
        try:
            reply = input(dali.paint("2", f"  [Enter = {number}] ")).strip().lower()
        except (EOFError, KeyboardInterrupt):
            print()
            sys.exit(0)
        if reply == "q":
            sys.exit(0)
        choice = {"": default, "1": "en", "en": "en", "2": "zh", "zh": "zh"}.get(reply)
        if choice:
            return choice


def source(path):
    """The ontology without its header, lightly colored."""
    body = (dali.ROOT / path).read_text().split("\n\n", 1)[1].rstrip()
    out = []
    for line in body.splitlines():
        head, sep, rest = line.partition(":")
        if sep and not line.startswith(" "):
            line = dali.paint("1;34", head + ":") + rest
        out.append("  │ " + line)
    return "\n".join(out)


def command(path, question):
    return " ".join(["scripts/dali.py", question[0], path] + [shlex.quote(a) for a in question[1]])


def evaluate(onto, kind, args, lang):
    """Run one question; return (verdict, printed answer)."""
    buffer = io.StringIO()
    with redirect_stdout(buffer):
        if kind == "classify":
            result = onto.classify()
            dali.show_classification(result, lang)
            verdict = (result[1], result[2])
        else:
            answer = getattr(onto, kind)(*args)
            dali.show_answer(onto, answer, lang)
            verdict = answer[0]
    return verdict, buffer.getvalue().rstrip()


def show_lesson(number, lang, pausing):
    lesson, t = LESSONS[number - 1], UI[lang]
    path = "examples/tour/" + lesson["file"]
    head = f"{t['lesson']} {number} {t['of']} {len(LESSONS)}" + (" 课" if lang == "zh" else "")
    print()
    print(dali.paint("1;35", "━" * 72))
    print(dali.paint("1", f"  {head} · {lesson['title'][lang]}") + dali.paint("2", f"   [{lesson['logic']}]"))
    print(dali.paint("1;35", "━" * 72))
    print(wrap(lesson["intro"][lang]))
    print(f"\n  {t['file']}: {path}")
    print(source(path))
    onto = dali.Ontology(dali.ROOT / path)
    for k, question in enumerate(lesson["questions"], 1):
        kind, args, expected, ask, explain = question
        print("\n" + dali.paint("1;33", f"▶ {t['question']} {k}: ") + dali.paint("1", ask[lang]))
        print(dali.paint("2", f"  $ {command(path, question)}"))
        pause(t["answer"], pausing)
        verdict, text = evaluate(onto, kind, args, lang)
        print(text)
        if verdict != expected:
            print("  " + dali.paint("1;31", t["differs"]))
        print(wrap("💡 " + explain[lang]))
    print("\n" + dali.paint("1;32", f"  ✎ {t['try']}"))
    print(wrap(lesson["try"][lang]))


def markdown(lang):
    t = UI[lang]
    other = "[中文](tutorial.zh.md)" if lang == "en" else "[English](tutorial.md)"
    out = [f"# {t['welcome']}", "", other, "", t["about"], "", t["syntax"], ""]
    out += ["```", f"scripts/tour.py --lang {lang}", "```", ""]
    out += [("Generated by `scripts/tour.py --markdown`; edit `scripts/tour_lessons.py`, not this page."
             if lang == "en" else
             "本页由 `scripts/tour.py --markdown` 生成；请改 `scripts/tour_lessons.py`，不要改本页。"), ""]
    for number, lesson in enumerate(LESSONS, 1):
        path = "examples/tour/" + lesson["file"]
        onto = dali.Ontology(dali.ROOT / path)
        body = (dali.ROOT / path).read_text().split("\n\n", 1)[1].rstrip()
        out += [f"## {number}. {lesson['title'][lang]} ({lesson['logic']})", "", lesson["intro"][lang], "",
                f"[`{path}`](../{path})", "", "```", body, "```", ""]
        for question in lesson["questions"]:
            kind, args, expected, ask, explain = question
            verdict, text = evaluate(onto, kind, args, lang)
            if verdict != expected:
                sys.exit(f"lesson {number}: {command(path, question)} answered {verdict}, expected {expected}")
            out += [f"**{ask[lang]}**", "", "```", "$ " + command(path, question), text, "```", "",
                    explain[lang], ""]
        out += [f"*{t['try']}* — {lesson['try'][lang]}", ""]
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--lang", choices=["en", "zh"])
    parser.add_argument("--lesson", type=int, default=1, choices=range(1, len(LESSONS) + 1), metavar="N")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--no-pause", action="store_true")
    parser.add_argument("--markdown", action="store_true")
    args = parser.parse_args()
    pausing = not args.no_pause and sys.stdin.isatty()
    lang = args.lang or dali.default_lang()
    if args.list:
        for number, lesson in enumerate(LESSONS, 1):
            print(f"{number:3}. {lesson['title'][lang]}  [{lesson['logic']}]")
        return
    dali.build()
    if args.markdown:
        dali.COLOR = False
        print(markdown(lang))
        return
    if pausing and not args.lang:
        lang = choose_lang(lang)
    t = UI[lang]
    print("\n" + dali.paint("1;36", f"  ⚖  {t['welcome']}"))
    print(wrap(t["about"]))
    print(wrap(t["syntax"]))
    if pausing:
        print(dali.paint("2", "  " + t["keys"]))
    for number in range(args.lesson, len(LESSONS) + 1):
        try:
            show_lesson(number, lang, pausing)
            if number < len(LESSONS):
                pause(t["next"], pausing)
        except Skip:
            continue
    print("\n" + wrap(t["done"]))


if __name__ == "__main__":
    main()

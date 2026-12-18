"""Build the two editions from the same sources in clean, disposable directories."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def binary(name):
    value = shutil.which(name)
    if value is None:
        raise SystemExit(f"Missing program on PATH: {name}")
    return value


def build(name, language):
    engine, bib = binary("xelatex"), binary("bibtex")
    stem = f"{name}-{language}"
    buildroot = ROOT / "build"
    buildroot.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=stem + "-", dir=buildroot) as temp:
        work = Path(temp) / "paper"
        shutil.copytree(ROOT / "paper", work)
        (work / (stem + ".tex")).write_text(
            r"\newif\ifChinese\Chinese" + ("true" if language == "zh" else "false")
            + "\n" + rf"\input{{{name}/main.tex}}" + "\n", encoding="utf-8")
        args = [engine, "-no-shell-escape", "-interaction=nonstopmode",
                "-halt-on-error", "-file-line-error", stem + ".tex"]
        if "miktex" in engine.lower():
            args.insert(1, "--disable-installer")
            # A locally installed copy can be absent from the MiKTeX filename database.
            for parent in Path(engine).resolve().parents:
                local = parent / "tex/latex/amscls/amsthm.sty"
                if local.is_file():
                    shutil.copyfile(local, work / "amsthm.sty")
                    break
        # A longer contents page can shift labels on the third XeLaTeX pass.
        # Stop early when stable. Any warnings left at the limit still fail.
        for step, command in enumerate([args, [bib, stem], args, args, args, args], 1):
            p = subprocess.run(command, cwd=work, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
            log = p.stdout.decode("utf-8", errors="replace")
            (buildroot / f"{stem}-{step}.txt").write_text(log, encoding="utf-8")
            if p.returncode or (step == 2 and "Warning--" in log):
                raise SystemExit(f"{stem}, step {step}\n{log[-3200:]}")
            if step >= 4 and "Rerun to get cross-references right" not in log:
                break
        for ext in (".log", ".toc", ".aux", ".blg"):
            shutil.copyfile(work / (stem + ext), buildroot / (stem + ext))
        texlog = (work / (stem + ".log")).read_text(encoding="utf-8", errors="replace")
        failures = [line for line in texlog.splitlines() if re.search(
            r"Missing character:|Overfull \\[hv]box|LaTeX Warning:|Package hyperref Warning:|"
            r"has been multiply defined|undefined references|Rerun to get", line)]
        if failures:
            raise SystemExit("\n".join(failures[:35]))
        output = ROOT / "output/pdf" / (stem + ".pdf")
        output.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(work / output.name, output)
        print("Built", output.relative_to(ROOT))


def compare(name):
    def parse(lang):
        aux = (ROOT / f"build/{name}-{lang}.aux").read_text(encoding="utf-8")
        labels = re.findall(r"\\newlabel\{([^{}]+)\}\{\{([^{}]+)\}", aux)
        cites = re.findall(r"\\bibcite\{([^{}]+)\}\{([^{}]+)\}", aux)
        if len(labels) != len(dict(labels)) or not labels or not cites:
            raise ValueError(f"Missing or duplicate identifiers in {lang}")
        return labels, cites

    en, zh = parse("en"), parse("zh")
    paper = ROOT / "paper"
    pending = [paper / name / "main.tex"]
    parts = set()
    while pending:
        path = pending.pop()
        if path in parts:
            continue
        parts.add(path)
        for key in re.findall(r"\\input\{([a-zA-Z0-9_/-]+)(?:\.tex)?\}", path.read_text(encoding="utf-8")):
            pending.append(paper / (key + ".tex"))
    unused = set((paper / name).glob("*.tex")) - parts
    if unused:
        raise SystemExit(f"{name}: unused source files {sorted(p.name for p in unused)}")
    source = [k for p in parts
              for k in re.findall(r"\\label\{([^{}]+)\}", p.read_text(encoding="utf-8"))]
    if en != zh or sorted(source) != sorted(k for k, v in en[0]):
        raise SystemExit(f"{name}: numbering or bibliography mismatch")
    print(name, len(en[0]), "labels and", len(en[1]), "references agree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    names = sorted(p.parent.name for p in (ROOT / "paper").glob("*/main.tex"))
    parser.add_argument("article", choices=names+["all"], default="all", nargs="?")
    chosen = parser.parse_args().article
    for article in names if chosen == "all" else [chosen]:
        for edition in ("en", "zh"):
            build(article, edition)
        compare(article)

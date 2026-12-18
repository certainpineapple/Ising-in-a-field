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


def build(language):
    engine, bib = binary("xelatex"), binary("bibtex")
    stem = f"paper-{language}"
    buildroot = ROOT / "build"
    buildroot.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=stem + "-", dir=buildroot) as temp:
        work = Path(temp) / "paper"
        shutil.copytree(ROOT / "paper", work)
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("language", choices=["en", "zh", "both"], nargs="?", default="both")
    lang = parser.parse_args().language
    for k in (["en", "zh"] if lang == "both" else [lang]):
        build(k)


if __name__ == "__main__":
    main()

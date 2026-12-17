"""Compare compiled numbering in both languages, including bibliography keys."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def parse(lang):
    aux = (ROOT / f"build/paper-{lang}.aux").read_text(encoding="utf-8")
    labels = re.findall(r"\\newlabel\{([^{}]+)\}\{\{([^{}]+)\}", aux)
    cites = re.findall(r"\\bibcite\{([^{}]+)\}\{([^{}]+)\}", aux)
    if len(labels) != len(dict(labels)) or not labels or not cites:
        raise ValueError(f"Missing or duplicate identifiers in {lang}")
    return labels, cites


if __name__ == "__main__":
    en, zh = parse("en"), parse("zh")
    if en != zh:
        raise SystemExit("Edition numbering differs")
    source = [k for p in (ROOT / "paper").rglob("*.tex")
              for k in re.findall(r"\\label\{([^{}]+)\}", p.read_text(encoding="utf-8"))]
    if sorted(source) != sorted(k for k, v in en[0]):
        raise SystemExit("A label is missing from a compiled edition")
    print("Both editions", len(en[0]), "labels and", len(en[1]), "references agree.")

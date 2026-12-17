"""Render the public source concordance. Unassigned IDs stay pending."""
from pathlib import Path
import argparse
import collections
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
TOPICS = [
    (15, "Tensor geometry and local observables", "张量几何与局部观测量"),
    (30, "Directional decay and shared projections", "方向衰减与共享投影"),
    (47, "Interpolation and winding terms", "插值与绕行项"),
    (62, "Critical scaling and complex zeros", "临界标度与复零点"),
    (88, "Transfer spectra and finite tori", "转移谱与有限环面"),
    (112, "Tilted periods and coefficient recovery", "斜周期与系数恢复"),
    (133, "Open strips and inverse problems", "开放条带与反问题"),
    (165, "Corner elimination and spectral thresholds", "角点消元与谱阈值"),
    (186, "Variational matrices and corner spectra", "矩阵变分与角谱"),
    (206, "Boundary equations and transfer operators", "边界方程与转移算子"),
    (221, "Laurent inversion and zero-free regions", "反演与无零区"),
    (234, "Positive chain representations", "正权链表示"),
    (250, "Magnetic response and finite moments", "磁响应与有限矩"),
    (268, "Anisotropic expansions", "各向异性展开"),
    (285, "Resonances and differential relations", "共振与微分关系"),
    (298, "One-sided data and temperature expansions", "单侧数据与温度展开"),
    (299, "The stepped boundary", "台阶边界"),
]
STATUS = {
    "integrated": "Derivation in manuscript / 已收入推导",
    "merged": "Subsumed by another argument / 已合并",
    "partial": "Part of the argument / 部分收入",
    "open": "Unresolved step / 存在缺口",
    "corrected": "Superseded with explanation / 已修订",
    "pending": "Pending treatment / 待整理",
}


def read_json(filename):
    return json.loads((PAPER / filename).read_text(encoding="utf-8"))


def render():
    records = read_json("inventory.json")
    if [r["id"] for r in records] != list(range(1, 300)):
        raise ValueError("Each source 001 through 299 must occur exactly once.")
    treatment = read_json("coverage.json")
    valid = set(range(1, 300))
    if not set(treatment).issubset({str(i) for i in valid}):
        raise ValueError("Unknown source ID in coverage.json")
    labels = {}
    for source in sorted(PAPER.rglob("*.tex")):
        for no, line in enumerate(source.read_text(encoding="utf-8").splitlines(), 1):
            for key in re.findall(r"\\label\{([^{}]+)\}", line):
                if key in labels:
                    raise ValueError(f"Duplicate label {key}")
                labels[key] = f"{source.relative_to(ROOT).as_posix()}#L{no}"
    states = collections.Counter()
    rows = []
    topic = 0
    start = 1
    for record in records:
        i = record["id"]
        if not re.fullmatch("[a-f0-9]{64}", record["sha256"]):
            raise ValueError(f"Invalid source hash {i}")
        if not set(record["links"]) <= valid - {i}:
            raise ValueError(f"Invalid cross-reference in {i}")
        last, en, zh = TOPICS[topic]
        if i == start:
            rows.extend(["", f"## {start:03d}–{last:03d}　{en} · {zh}", "",
                         "| ID | Source heading / 原题 | Treatment | Text and scope / 正文及范围 |",
                         "| --- | --- | --- | --- |"])
        entry = treatment.get(str(i), {})
        state = entry.get("state", "pending")
        states[state] += 1
        scope = entry.get("scope", "")
        targets = entry.get("targets", [])
        if state != "pending" and (not scope or not targets):
            raise ValueError(f"Scope or target absent for {i}")
        anchors = " ".join(f"[{key}]({labels[key]})" for key in targets)
        name = record["title"].replace("|", "\\|")
        rows.append(f"| {i:03d} | {name} | {STATUS[state]} | {anchors} {scope} |")
        if i == last:
            topic += 1
            start = i + 1
    lead = [
        "# Source concordance / 研究记录对照表", "",
        "The 299 IDs identify research records of different kinds. A row can include "
        "several results, a computation, an unsuccessful approach, or a revision. "
        "Only the linked arguments are claimed in this edition. "
        "The status describes editorial coverage, with verification documented separately in [VERIFICATION.md](VERIFICATION.md).",
        "",
        "这张表保留各份记录的原题。标题只描述原稿讨论的问题，不能据此推断结论成立。"
        "正文中的命题、假设、证明及其修订决定具体范围。待整理的材料不作为证明前提。",
        "",
        "| Treatment / 处理状态 | Records / 份数 |", "| --- | ---: |",
        *[f"| {v} | {states[k]} |" for k, v in STATUS.items() if states[k]],
        "", "The [inventory](paper/inventory.json) records source file fingerprints and cross-links. "
        "A link in that inventory can be a forward reference or a comparison. Mathematical dependencies are given in the text.",
    ]
    return "\n".join(lead + rows) + "\n", states


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate RECORDS.md.")
    args = parser.parse_args()
    page, counts = render()
    dest = ROOT / "RECORDS.md"
    if args.write:
        dest.write_text(page, encoding="utf-8", newline="\n")
    if dest.read_text(encoding="utf-8") != page:
        raise SystemExit("Stale concordance. Run python scripts/coverage.py --write.")
    print("299 records", dict(counts))


if __name__ == "__main__":
    main()

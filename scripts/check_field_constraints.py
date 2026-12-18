"""Check both field tables, measure certificates and exact-moment separation.

First regenerate input tables using anchor_table.py and
fixed_field_comparison.py --rebuild. This check uses the stored copies.
"""

import json
from fractions import Fraction as F
from pathlib import Path
import sys

from measure_certificate import HERE, build, global_lower
from measure_witness import validate
from moment_witness import all_witnesses
from strip_bounds import decimal_end


def read(stem):
    return json.loads((HERE / (stem + ".json")).read_text(encoding="utf-8"))


KEYS = [(k, s) for k in ("m", "p") for s in (1, -1)]


def checked(name):
    values = read(name)
    assert [(w["objective"], w["sign"]) for w in values] == KEYS
    for w in values:
        assert F(w["target"]) == F(1, 100)
        if name != "moment_witness":
            assert F(w["epsilon"]) == F(1, 10**6)
    return values


def endpoints(box, digits):
    return [str(decimal_end(x, bool(i), digits)) for i, x in enumerate(box)]


def dual(table, name):
    result = []
    bounds = {}
    for c in checked(name):
        t, s = c["objective"], c["sign"]
        constant, groups = build(table, c)
        stats = {}
        lower = global_lower(groups, stats=stats)
        answer = s * (constant + lower)
        bounds[t, s] = answer
        result.append(
            dict(
                objective=t,
                sign=s,
                terms=len(c["terms"]),
                **stats,
                offset=str(constant),
                kernel_lower=str(lower),
                bound=str(decimal_end(answer, s < 0, 15)),
            )
        )
    return result, bounds


def typeset():
    """Return both tables for the paper. All numbers come from the JSON."""
    lines = []
    for name, tag in (("anchor_table", "A"), ("fixed_field_table", "F")):
        lines.extend(
            [
                r"\begin{center}",
                r"\resizebox{\linewidth}{!}{$\begin{array}{ccc}",
                r"h & p_{\mathrm " + tag + r"} & M_{\mathrm " + tag + r"}\\ \hline",
            ]
        )
        for row in read(name)["values"]:
            entries = ["0" + row["H"]] + [
                "[" + ",".join(row[t]) + "]" for t in ("p", "m")
            ]
            lines.append(" & ".join(entries) + r"\\")
        lines.extend([r"\end{array}$}", r"\end{center}"])
    return "\n".join(lines) + "\n"


def check():
    a, b = read("anchor_table"), read("fixed_field_table")
    assert (a["K"], a["n"], len(a["values"])) == ("0.44", 20, 15)
    assert (b["K"], b["n"], b["p0"]) == (a["K"], a["n"], a["p0"])
    ratios = []
    for r, q in zip(a["values"], b["values"], strict=True):
        assert (r["H"], r["N"]) == (q["H"], q["N"])
        line = {"h": r["H"]}
        for key in ("m", "p"):
            l, u = map(F, r[key])
            v, w = map(F, q[key])
            assert max(l, v) <= min(u, w)
            line[key] = str((u - l) / (w - v))
        ratios.append(line)
    assert len({r["h"] for r in ratios}) == 15
    for key in ("m", "p"):
        seq = [F(row[key]) for row in ratios]
        assert 0 < seq[-1] < seq[0] < 1 and all(l > r for l, r in zip(seq, seq[1:]))
    ds, curve = dual(a, "measure_multipliers")
    df, fixed = dual(b, "fixed_field_multipliers")
    for t, l, u in (
        ("m", ".698996358040988", ".836599732501586"),
        ("p", ".933746040313478", ".936670067796362"),
    ):
        assert F(l) <= curve[t, 1] < curve[t, -1] <= F(u)
    assert (
        F(".643348543811923") <= fixed["m", 1] < fixed["m", -1] <= F(".843194519914616")
    )
    assert (
        F(".31")
        < 1 - (curve["m", -1] - curve["m", 1]) / (fixed["m", -1] - fixed["m", 1])
        < F(".32")
    )
    pool = checked("fixed_field_witness")
    field_set = set(pool[0]["fields"])
    assert len(field_set) == 63
    for file in ("measure_multipliers", "fixed_field_multipliers"):
        assert {
            h for c in read(file) for t, h, d in c["terms"] if t in ("chi", "ghs")
        } <= field_set
    finite = []
    for rec in pool:
        assert set(rec["fields"]) == field_set
        m, p = validate(b, rec, field_set)
        finite.append(
            dict(support=len(rec["atoms"]), m=endpoints(m, 10), p=endpoints(p, 10))
        )
    for j, t, d in ((0, "m", ".19524567"), (2, "p", ".00400614")):
        assert F(finite[j + 1][t][0]) - F(finite[j][t][1]) > F(d)
    checked("moment_witness")
    actual = all_witnesses()
    strong = []
    for key in KEYS:
        (m, p), n, degree, count, e, r = actual[key]
        assert e < F("2.4e-13") and r < F("4.4e-14")
        if "--numpy" not in sys.argv:
            assert e < F("3e-44")
        assert degree == 3 * n - 2 and count > 0
        strong.append(
            dict(
                support=n,
                degree=degree,
                leaves=count,
                m=endpoints(m, 12),
                p=endpoints(p, 12),
            )
        )
    for j, t, d, s, fraction in (
        (0, "m", ".14898062628", ".137603375", ".076"),
        (2, "p", ".00321245563", ".002924028", ".089"),
    ):
        assert F(strong[j + 1][t][0]) - F(strong[j][t][1]) > F(d)
        assert curve[t, -1] - curve[t, 1] < F(s)
        assert 1 - F(s) / F(d) > F(fraction)
    assert F(strong[0]["m"][1]) < curve["m", 1]
    assert curve["m", 1] < F(strong[1]["m"][0]) < F(strong[1]["m"][1]) < curve["m", -1]
    assert F(strong[2]["p"][1]) < curve["p", 1] < curve["p", -1] < F(strong[3]["p"][0])
    return dict(
        K=a["K"],
        target=".01",
        ratios=ratios,
        curve=ds,
        fixed=df,
        finite=finite,
        moments=strong,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    tex = Path(__file__).resolve().parents[1] / "paper/appendices/field_rows.tex"
    if "--write" in sys.argv:
        tex.write_text(typeset(), encoding="utf-8", newline="\n")
    assert tex.read_text(encoding="utf-8") == typeset()
    report = check()
    path = Path(__file__).resolve().parents[1] / "output/checks/field_constraints.json"
    if "--write" in sys.argv:
        path.write_text(
            json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
    assert json.loads(path.read_text(encoding="utf-8")) == report
    for kind in ("curve", "fixed"):
        for r in report[kind]:
            print(
                kind,
                *(
                    r[key]
                    for key in (
                        "objective",
                        "sign",
                        "terms",
                        "blocks",
                        "leaves",
                        "bound",
                    )
                ),
            )
    print("Field intervals, finite witnesses and exact-moment separation agree.")

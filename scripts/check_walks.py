"""Recover matching moments, check the signed determinant and verify eight path bounds."""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

from intervals import decimal
from matching_moments import (
    columns,
    local_columns,
    check_data,
    rayleigh,
    moments,
    check_trig,
    table_I,
)
from walk_gap import read_cert

ROOT = Path(__file__).resolve().parents[1]
WITNESSES = ROOT / "data" / "walk_gap.json"
REPORT = ROOT / "output" / "checks" / "walks.json"
ARC = {
    F("0.90"): "0.46239287801528",
    F("0.80"): "0.75222332302992",
    F("0.70"): "0.91248074466383",
    F("0.60"): "0.98257495887699",
    F("0.50"): "0.99964106170532",
    F("0.49"): "0.99986055335681",
    F("0.47"): "0.99999788184192",
}
POINTS = (F(1, 20), F(1, 2), F(9, 10))


def report():
    m, star = columns()
    if len(m) != 47 or not check_data(m):
        raise ArithmeticError("order or dimer digest mismatch")
    if local_columns(9) != (m[:10], star[:10]):
        raise ArithmeticError("local walk mismatch")
    for q in POINTS:
        if moments(q) != check_trig(q):
            raise ArithmeticError(f"pressure and inverse moments disagree at q={q}")
    if any(not 0 <= 16 * star[i] <= m[i + 1] for i in range(1, 46)):
        raise ArithmeticError("star bound")
    a, b = F("3.3492264066863159"), F("3.3492264066863160")
    pivot = rayleigh(m, a)
    if not pivot or pivot[0] != 22 or pivot[1] >= 0 or rayleigh(m, b) is not None:
        raise ArithmeticError("principal minor signs")
    witness = json.loads(WITNESSES.read_text(encoding="utf8"))
    bounds = read_cert(witness)
    if set(bounds) != {1, *ARC} or witness["unit"] != 1 << 40:
        raise ArithmeticError("witness parameters")
    norm = bounds[1]
    if not a < norm <= F("3.35573514523225") or (1 - norm**2 / 16) / 2 <= F("0.148"):
        raise ArithmeticError("matching norm or derivative")
    profiles = {}
    for row in witness["rows"]:
        q = F(row["q"])
        if (row["memory"], len(row["w"])) != ((13, 6314) if q == 1 else (9, 248)):
            raise ArithmeticError("memory or state count")
        if q != 1 and not 0 < bounds[q] <= F(ARC[q]) < 1:
            raise ArithmeticError("support bound")
        profiles[str(q)] = dict(
            memory=row["memory"],
            states=len(row["w"]),
            quantity="norm" if q == 1 else "cos_squared",
            upper=str(bounds[q]),
            display=decimal(bounds[q], 14, True),
        )
    return dict(
        matching=m,
        star=star,
        direct_walk_order=9,
        trig_q=list(map(str, POINTS)),
        dimer_1_to_24_sha256=table_I,
        rayleigh=dict(a=str(a), positive=22, det23=str(pivot[1]), next_positive=str(b)),
        paths=profiles,
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    obj = report()
    if parser.parse_args().write:
        REPORT.write_text(
            json.dumps(obj, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    if obj != json.loads(REPORT.read_text(encoding="utf8")):
        raise ArithmeticError("walk report mismatch")
    det = obj["rayleigh"]["det23"]
    print("m46, T46", obj["matching"][-1], obj["star"][-1])
    print(
        "negative determinant",
        len(det) - 1,
        "digits, signed ASCII SHA256",
        sha256(det.encode("ascii")).hexdigest(),
    )
    print(
        "direct walks 1..9, dimer digest 1..24, trig moments 0..46 at", *obj["trig_q"]
    )
    for q, row in obj["paths"].items():
        print(q, row["states"], row["quantity"], "<=", row["display"])

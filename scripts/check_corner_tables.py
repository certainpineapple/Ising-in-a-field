"""Rebuild both stored boundary and bulk tables. No optimizer or input table is used."""

import json
from fractions import Fraction as F
from pathlib import Path

from corner_boundary import make
from corner_words import crt

DATA = Path(__file__).resolve().parents[1] / "data"


def read(name):
    return json.loads((DATA / name).read_text(encoding="utf-8"))


if __name__ == "__main__":
    q = F(1, 2)
    k = 12
    if make(q, k, True) != read("corner_boundary23.json"):
        raise ArithmeticError("run data mismatch")
    a, log = crt(q, k)
    d = dict(q=str(q), k=k, quantity="j [X^j](p-2K-h)",
             coeff=list(map(str, a)), fields=log)
    if d != read("corner_words47.json"):
        raise ArithmeticError("pressure data mismatch")
    print("Matched both complete tables, including ranks and all residues.")

"""Numerical candidate search. The interval proof is separate."""

import json
from pathlib import Path

import numpy as np
import highspy as hp

from two_temperatures import data
from four_anchors import imaginary_square
from fractions import Fraction as F

HERE = Path(__file__).resolve().parents[1] / "data" / "field_constraints"


def grid_matrix(table, nx=950, nz=200, cut=1.0e-10):
    K = float(table["K"])
    n = table["n"]
    x = np.r_[
        np.geomspace(cut, 0.05, nx, endpoint=False),
        np.sin(np.linspace(np.arcsin(np.sqrt(0.05)), np.pi / 2 - 1.0e-4, nx)) ** 2,
    ]
    Y = np.exp(-4 * K)
    moments = [
        -j * sum(float(a) * Y**d for d, a in enumerate(v))
        for j, v in data(n)[1].items()
    ]
    p0 = np.mean([float(a) for a in table["p0"]])
    imag = np.log(float(imaginary_square(F(float(Y)))[0])) / 2 - np.log(2)
    a = np.polynomial.chebyshev.chebvander(1 - 2 * x, n).T
    b = np.array([1] + moments + [p0 - 2 * K - np.log(2), imag])
    a = np.vstack([a, np.log(x) / 2, np.log1p(-x) / 2])
    z = np.geomspace(cut, 1, nz)[:, None]
    g = ((2 * x * x - 3 * x) * (1 - z) + (1 - 2 * x) * z) / (x + (1 - x) * z) ** 3
    return x, a, b, g * z**1.5


def search(table, kind="m", sign=1, target=".01", margin=0.002, **opts):
    x, a, b, g = grid_matrix(table, **opts)
    h = float(target)
    m = np.sinh(h) * np.cosh(h) / (x + np.sinh(h) ** 2)
    p = np.log(x + np.sinh(h) ** 2) / 2
    cost = sign * (m if kind == "m" else p)
    # Scale columns to keep small-field derivative constraints well conditioned.
    s = np.sqrt(x)
    A = np.vstack([a, g]) * s
    lo = np.r_[b, np.full(len(g), -np.inf)]
    hi = np.r_[b, np.full(len(g), -margin)]
    lp = hp.Highs()
    lp.silent()
    lp.setOptionValue("threads", 1)
    lp.setOptionValue("primal_feasibility_tolerance", 2.0e-9)
    lp.setOptionValue("dual_feasibility_tolerance", 1.0e-9)
    n = len(x)
    lp.addCols(n, cost * s, np.zeros(n), np.full(n, np.inf), 0, [], [], [])
    lp.addRows(
        len(lo),
        lo,
        hi,
        A.size,
        np.arange(len(lo) + 1) * n,
        np.tile(np.arange(n), len(lo)),
        A.ravel(),
    )
    lp.run()
    if lp.getModelStatus() != hp.HighsModelStatus.kOptimal:
        raise ArithmeticError(str(lp.getModelStatus()))
    w = np.maximum(np.asarray(lp.getSolution().col_value) * s, 0.0)
    take = w > 0
    mat = a[:, take] * w[take]
    cond = np.linalg.cond(mat)
    resid = a @ w - b
    print(
        kind,
        sign,
        "m",
        m @ w,
        "p",
        p @ w + 2 * float(table["K"]) + np.log(2),
        "size",
        sum(take),
        "cond",
        cond,
        "err",
        np.max(abs(resid)),
        "correction",
        np.linalg.norm(np.linalg.pinv(mat) @ resid, np.inf),
        "g",
        max(g @ w),
        flush=True,
    )
    xx, ww = x[take], w[take]
    z = np.geomspace(xx[0], 1, 6000)[:, None]
    rg = (
        ((2 * xx**2 - 3 * xx) * (1 - z) + (1 - 2 * xx) * z)
        / (xx + (1 - xx) * z) ** 3
        * z**1.5
    ) @ ww
    print("GHS max", np.max(rg), "at", z[np.argmax(rg), 0], flush=True)
    return dict(
        target=target,
        objective=kind,
        sign=sign,
        atoms=[[format(u, ".17g"), format(v, ".17g")] for u, v in zip(xx, ww)],
    )


def run(**opts):
    table = json.loads((HERE / "fixed_field_table.json").read_text(encoding="utf-8"))
    return [search(table, t, s, **opts) for t in ("m", "p") for s in (1, -1)]


if __name__ == "__main__":
    out = run()
    print(json.dumps(out, indent=1))

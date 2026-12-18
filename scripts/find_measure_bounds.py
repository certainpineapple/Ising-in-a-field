"""Optional floating LP to suggest dual certificates. It proves no bound.

Requires numpy and highspy. The saved decimal multipliers are checked on the
whole interval, independently of the LP or a mesh, by measure_certificate.py.
"""

import json
from pathlib import Path
import numpy as np
import highspy as hp


def kernel(t, h, x, eps):
    y = np.sinh(h) ** 2
    r = np.sqrt(y * (1 + y))
    if t == "mass":
        return np.ones_like(x)
    if t == "p":
        return 0.5 * np.log((x + y) / (x + np.sinh(eps) ** 2))
    if t == "m":
        return r / (x + y)
    if t == "chi":
        return h * ((1 + 2 * y) * x - y) / (x + y) ** 2
    if t == "ghs":
        return 2 * h * h * r * (2 * x * x - (3 + 2 * y) * x + y) / (x + y) ** 3
    raise ValueError(t)


def rows(inputs, eps):
    yield "mass", "0", 1, 1
    for a in inputs["values"]:
        h = a["H"]
        for key in ("p", "m"):
            yield key, h, *map(float, a[key])
    for u in np.geomspace(eps / 2, 0.40, 63):
        h = "%.10g" % u
        yield "chi", h, 0, np.inf
        yield "ghs", h, -np.inf, 0


def suggest(
    inputs,
    objective,
    sign,
    target=".01",
    small=".000001",
    points=2600,
    witness=False,
    shrink=0.06,
    margin=1.0e-6,
):
    eps, h0 = float(small), float(target)
    row = list(rows(inputs, eps))
    if witness:

        def tighten(k, l, u):
            if k == "chi":
                return margin, u
            if k == "ghs":
                return l, -margin
            return l + shrink * (u - l), u - shrink * (u - l)

        row = [(k, h, *tighten(k, l, u)) for k, h, l, u in row]
    mesh = np.r_[0, np.geomspace((eps / 50) ** 2, 1, points)]
    # The residual divided by q(x) is better conditioned near zero.
    q = 1 + kernel("m", h0, mesh, eps)
    p0, p1 = map(float, inputs["p0"])
    base = (p0 + p1 + eps) / 2
    offset = (p1 + eps - p0) / 2

    def matrix(x):
        return np.array([kernel(k, float(h), x, eps) for k, h, l, u in row])

    A = matrix(mesh) / q
    pcol = np.array([int(k == "p") for k, h, l, u in row])
    A = np.column_stack((A, pcol * offset))
    v = float(objective == "p")
    c = sign * np.r_[kernel(objective, h0, mesh, eps) / q, v * offset]
    n = len(c)
    lp = hp.Highs()
    lp.silent()
    lp.setOptionValue("threads", 1)
    lp.setOptionValue("primal_feasibility_tolerance", 2.0e-9)
    lp.setOptionValue("dual_feasibility_tolerance", 1.0e-9)
    lp.addCols(
        n,
        c,
        np.r_[np.zeros(n - 1), -1.0],
        np.r_[np.full(n - 1, np.inf), 1.0],
        0,
        [],
        [],
        [],
    )
    lp.addRows(
        len(row),
        np.array([l for t, h, l, u in row]) - pcol * base,
        np.array([u for t, h, l, u in row]) - pcol * base,
        A.size,
        np.arange(len(row) + 1) * n,
        np.tile(np.arange(n), len(row)),
        A.ravel(),
    )
    lp.run()
    if lp.getModelStatus() != hp.HighsModelStatus.kOptimal:
        raise ArithmeticError(str(lp.getModelStatus()))
    dual = lp.getSolution().row_dual
    print(objective, sign, lp.getObjectiveValue() * sign + base * v, flush=True)
    if witness:
        z = lp.getSolution().col_value
        support = [
            [format(x, ".17g"), format(w / scale, ".17g")]
            for x, w, scale in zip(mesh, z, q)
            if w > 0
        ]
        return dict(
            target=target,
            epsilon=small,
            objective=objective,
            sign=sign,
            eps_fraction=format(max(0.0, min(1.0, (1 + z[-1]) / 2)), ".17g"),
            fields=[h for k, h, *_ in row if k == "chi"],
            atoms=support,
        )
    terms = [
        (k, h, "%.15g" % d)
        for (k, h, l, u), d in zip(row, dual)
        if abs(d) > 1.0e-15
        and k != "mass"
        and not (k == "chi" and d < 0 or k == "ghs" and d > 0)
    ]
    return dict(
        objective=objective, sign=sign, target=target, epsilon=small, terms=terms
    )


if __name__ == "__main__":
    folder = Path(__file__).resolve().parents[1] / "data" / "field_constraints"
    data = json.loads((folder / "anchor_table.json").read_text(encoding="utf-8"))
    out = [suggest(data, t, s) for t in ("m", "p") for s in (1, -1)]
    print(json.dumps(out, indent=1))

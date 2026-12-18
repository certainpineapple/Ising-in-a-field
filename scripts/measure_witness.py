"""Positive measures testing the information in the fixed-temperature boxes.

Only the finite list of chi and GHS constraints in the dual search is imposed.
Such measures need not describe Ising states. All validation bounds include rounding errors. Run with --search to make candidates with the optional LP solver.
"""

import json
from fractions import Fraction as F
from functools import lru_cache
from measure_certificate import parameters, log_lower, U, HERE
from strip_bounds import decimal_end


@lru_cache(None)
def point(x, h):
    yl, yh, rl, rh = parameters(h)
    l, u = x + yl, x + yh
    return {
        "log": (
            F(log_lower(F(1, 2), l * U // 1), U),
            -F(log_lower(F(-1, 2), -((-u * U) // 1)), U),
        ),
        "m": (rl / u, rh / l),
        "chi": (
            (1 + 2 * yl) / u - 2 * rh**2 / l**2,
            (1 + 2 * yh) / l - 2 * rl**2 / u**2,
        ),
        "ghs": (
            4 * rl / u - 6 * rh * (1 + 2 * yh) / l**2 + 8 * rl**3 / u**3,
            4 * rh / l - 6 * rl * (1 + 2 * yl) / u**2 + 8 * rh**3 / l**3,
        ),
    }


def validate(table, witness, required=()):
    atoms = [(F(x), F(w)) for x, w in witness["atoms"]]
    total = sum(w for x, w in atoms)
    if not atoms or not all(0 <= x <= 1 and w > 0 for x, w in atoms):
        raise ValueError("not a positive measure on [0,1]")
    frac = F(witness["eps_fraction"])
    if not 0 <= frac <= 1:
        raise ValueError("epsilon outside its allowed interval")
    l, u = map(F, table["p0"])
    eps = witness["epsilon"]
    p_eps = l + frac * (u + F(eps) - l)
    if not set(required) <= set(witness["fields"]):
        raise ValueError("missing constraints")

    @lru_cache(None)
    def mean(k, h):
        # Round every contribution to a separate dyadic interval before adding.
        a, b = 0, 0
        for x, w in atoms:
            l, u = point(x, h)[k]
            a += (w * l * U) // 1
            b -= (-w * u * U) // 1
        return F(a, U) / total, F(b, U) / total

    def pressure(h):
        l, u = mean("log", h)
        a, b = mean("log", eps)
        return p_eps + l - b, p_eps + u - a

    for r in table["values"]:
        h = r["H"]
        for k, (l, u) in (("p", pressure(h)), ("m", mean("m", h))):
            a, b = map(F, r[k])
            if not a <= l <= u <= b:
                raise ValueError((k, h, float(l - a), float(b - u)))
    for h in witness["fields"]:
        if mean("chi", h)[0] < 0 or mean("ghs", h)[1] > 0:
            raise ValueError(
                ("sign", h, float(mean("chi", h)[0]), float(mean("ghs", h)[1]))
            )
    h = witness["target"]
    return mean("m", h), pressure(h)


def search(table):
    from find_measure_bounds import suggest

    out = []
    for kind, sign in (("m", 1), ("m", -1), ("p", 1), ("p", -1)):
        for count in (2500, 2600, 2200, 2300, 1800, 2400, 3100):
            try:
                w = suggest(table, kind, sign, points=count, witness=True)
                validate(table, w)
            except (ValueError, ArithmeticError) as e:
                print("retry", count, e, flush=True)
                continue
            out.append(w)
            break
        else:
            raise ArithmeticError((kind, sign))
    return out


def main(rebuild=False):
    table = json.loads((HERE / "fixed_field_table.json").read_text(encoding="utf-8"))
    certs = json.loads((HERE / "measure_multipliers.json").read_text(encoding="utf-8"))
    required = {h for c in certs for t, h, d in c["terms"] if t in ("chi", "ghs")}
    path = HERE / "fixed_field_witness.json"
    if rebuild:
        print(json.dumps(search(table), indent=1))
    for w in json.loads(path.read_text(encoding="utf-8")):
        answer = validate(table, w, required)
        print(
            w["objective"],
            w["sign"],
            len(w["atoms"]),
            len(w["fields"]),
            *[
                (str(decimal_end(l, False, 10)), str(decimal_end(u, True, 10)))
                for l, u in answer
            ],
        )


if __name__ == "__main__":
    import sys

    main("--search" in sys.argv)

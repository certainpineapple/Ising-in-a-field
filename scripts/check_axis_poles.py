"""Compare strip interpolation, one-dimensional particle moves and exceptional blocks."""

from argparse import ArgumentParser
from pathlib import Path
from math import gcd, isqrt, lcm
import json
import axis_poles as ap
import axis_walk as aw
import axis_exception as ax

OUT = Path(__file__).resolve().parents[1] / "output/checks/axis_poles.json"


def prime(p):
    if p <= 1 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError("prime required")


def ordinary(n):
    p, g = 65521, 17
    prime(p)
    if (p - 1) != 2**4 * 3**2 * 5 * 7 * 13 or any(
        pow(g, (p - 1) // d, p) == 1 for d in (2, 3, 5, 7, 13)
    ):
        raise ArithmeticError("primitive root")
    M = lcm(*range(1, (n + 2) // 3 + 1))
    if (p - 1) % M:
        raise ValueError("missing roots")
    X = pow(g, M, p)
    table = ap.reconstruct(n, X, p)
    rows = []
    for k in range(2, n + 1):
        for ell in range(1, min(k, (n - k + 2) // 2) + 1):
            if (k, ell) == (2, 1):
                continue
            for j in range(ell):
                if gcd(j, gcd(k, ell)) != 1:
                    continue
                Z = pow(g, j * ((p - 1) // ell) - k * (M // ell), p)
                for b, pred in aw.projections(n, k, ell, X, Z, p):
                    e = b - k - 2 * ell + 3
                    got = aw.residue(table[b], Z, ell, e, p)
                    if got != pred:
                        raise ArithmeticError((b, k, ell, j))
                    rows.append([b, k, ell, j, Z, e, got])
    return dict(
        prime=p,
        g=g,
        X=X,
        columns=["b", "k", "l", "j", "Z", "e", "multiplier"],
        values=rows,
    )


def exceptional(n):
    p, X = 1000003, 11
    prime(p)
    table = ap.reconstruct(n, X, p)
    rows = []
    for k in (1, 2):
        vals = ax.leading(n, k, X, p)
        Z = pow(X, -k, p)
        for b in range(k, n + 1):
            e = 2 * b - 1 if k == 1 else b - 1
            got = aw.residue(table[b], Z, 1, e, p)
            if got != vals[b]:
                raise ArithmeticError(("exception", k, b))
            rows.append([b, k, Z, e, got])
    return dict(prime=p, X=X, columns=["b", "k", "Z", "e", "multiplier"], values=rows)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    n = 11
    report = dict(ordinary=ordinary(n), exceptional=exceptional(n))
    data = ap.check(n, 5)
    if any(g or bad for _, g, bad in data):
        raise ArithmeticError("gcd or multiplier")
    report["strip"] = dict(
        prime=ap.P,
        X=5,
        degrees=[d for d, g, bad in data],
        gcd_degrees=[g for d, g, bad in data],
    )
    if [len(report[name]["values"]) for name in ("ordinary", "exceptional")] != [
        143,
        21,
    ]:
        raise ArithmeticError("count")
    s = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(s, encoding="utf8", newline="\n")
    if OUT.read_text(encoding="utf8") != s:
        raise ArithmeticError("changed pole report")
    print(
        "143 ordinary and 21 exceptional multipliers, degrees",
        report["strip"]["degrees"],
    )


if __name__ == "__main__":
    main()

"""A verified finite-memory self-avoiding path bound on the Lee-Yang arc.
Floating point finds witnesses, rational arithmetic checks all inequalities.
t=0 gives the spectral radius bound for the matching-polynomial limit.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import sqrt


def canonical(dirs):
    # First edge is east. Reflection changes all turn signs.
    a = tuple((d - dirs[0]) % 4 for d in dirs)
    return min(a, tuple(-d % 4 for d in a))


def simple(dirs):
    x = y = 0
    seen = {(0, 0)}
    for d in dirs:
        u, v = [(1, 0), (0, 1), (-1, 0), (0, -1)][d]
        x += u
        y += v
        if (x, y) in seen:
            return False
        seen.add((x, y))
    return True


@lru_cache(None)
def automaton(memory):
    if memory < 1:
        raise ValueError("at least one retained edge")
    S = [(0,)]
    ids = {S[0]: 0}
    rows = []
    for w in S:
        children = []
        for d in range(4):
            z = w + (d,)
            if not simple(z):
                continue
            h = canonical(z[-memory:])
            if h not in ids:
                ids[h] = len(S)
                S.append(h)
            children.append(ids[h])
        rows.append(tuple(children))
    # Exact quotient by the multiset of child-state colors.
    colors = [0] * len(rows)
    while True:
        ids = {}
        z = []
        for row in rows:
            key = tuple(sorted(colors[i] for i in row))
            z.append(ids.setdefault(key, len(ids)))
        if z == colors:
            return tuple(ids.keys())
        colors = z


def sum_tan(t, row, s):
    v = 0
    for i in row:
        den = 1 - t * v * s[i]
        if den <= 0:
            return None
        v = (v + s[i]) / den
    return v


def threshold(t, memory, witness):
    t = F(t)
    rows = automaton(memory)
    s = tuple(map(F, witness))
    if not 0 <= t < 1 or len(s) != len(rows) or min(s) <= 0:
        raise ValueError("invalid certificate")
    root = sum_tan(t, [0] * 4, s)
    if root is None:
        raise ValueError("root angle")
    y = root
    for r, row in zip(s, rows):
        z = sum_tan(t, row, s)
        if z is None or r <= t * z:
            raise ValueError("angle too large")
        y = max(y, (r * z + 1) / (r - t * z))
    return y


def coarse_search(t, rows, steps=280):
    t = float(t)
    if len(rows) >= 70:
        import numpy as np

        ix = np.array([list(row) + [len(rows)] * (3 - len(row)) for row in rows])
        ix0, ix1, ix2 = ix.T

        def vector_test(y):
            a = np.zeros(len(rows) + 1)
            best = a[:-1].copy()
            err = float("inf")
            for _ in range(steps):
                if (d := sum_tan(t, [0, 0, 0, 0], a)) is None or d >= y:
                    return False, best
                b, c, e = a[ix0], a[ix1], a[ix2]
                den = 1 - t * (b * c + b * e + c * e)
                if den.min() <= 0:
                    return False, best
                d = (b + c + e - t * b * c * e) / den
                if d.max() >= y:
                    return False, best
                v = (1 + t * d * y) / (y - d)
                diff = (v - a[:-1]).max()
                if diff < err:
                    err = diff
                    best = v
                a[:-1] = v
                if diff < 1e-13:
                    break
            return True, best

    # Search the lowest boundary deficiency with long survival.
    def test(y):
        s = [0.0] * len(rows)
        best = s
        err = float("inf")
        for _ in range(steps):
            c = []
            if (d := sum_tan(t, [0, 0, 0, 0], s)) is None or d >= y:
                return False, best
            for row in rows:
                d = sum_tan(t, row, s)
                if d is None or d >= y:
                    return False, best
                c.append((1 + t * d * y) / (y - d))
            diff = max(x - z for x, z in zip(c, s))
            if diff < err:
                err = diff
                best = c
            s = c
            if diff < 1e-13:
                break
        return True, best

    if len(rows) >= 70:
        test = vector_test
    lo, hi = 0.0, 4.0
    while hi < 1.0e6:
        ok, s = test(hi)
        if ok:
            break
        hi *= 2
    else:
        raise ValueError("no finite witness found")
    for i in range(26):
        mid = (lo + hi) / 2
        ok, u = test(mid)
        if ok:
            hi, s = mid, u
        else:
            lo = mid
    return s


@lru_cache(48)
def certificate(t, memory=5, steps=280):
    t = F(t)
    if not 0 <= t < 1:
        raise ValueError("t")
    s = coarse_search(t, automaton(memory), steps)
    unit = 1 << 40
    w = tuple(F(round(v * unit), unit) for v in s)
    return threshold(t, memory, w), w


def arc(q, memory=5, steps=280, bits=110):
    # Lower bound on sin^2(g), rounded before further propagation.
    q = F(q)
    t = (1 - q) / (1 + q)
    y, _ = certificate(t, memory, steps)
    v = 1 / (1 + t * y * y)
    return F((v * (1 << bits)) // 1, 1 << bits)


def make_cert(matching=13, real=9):
    obj = {"unit": 1 << 40, "rows": []}
    for q in map(F, ["1", "9/10", "4/5", "7/10", "3/5", "1/2", "49/100", "47/100"]):
        t = (1 - q) / (1 + q)
        m = matching if t == 0 else real
        y, w = certificate(t, m, 650 if t == 0 else 400)
        obj["rows"].append(
            {"q": str(q), "memory": m, "w": [int(z * obj["unit"]) for z in w]}
        )
    return obj


def read_cert(obj, trace=False):
    from intervals import decimal

    out = {}
    if type(obj["unit"]) != int or obj["unit"] <= 0:
        raise ValueError("positive denominator")
    for row in obj["rows"]:
        q = F(row["q"])
        if not 0 < q <= 1 or q in out:
            raise ValueError("duplicate or nonphysical q")
        if not all(type(z) == int for z in row["w"]):
            raise ValueError("integer witness")
        t = (1 - q) / (1 + q)
        m = row["memory"]
        w = [F(z, obj["unit"]) for z in row["w"]]
        y = threshold(t, m, w)
        # Store the rational upper endpoint cos^2(g) in a short dyadic.
        b = 1 - 1 / (1 + t * y * y)
        bound = F(-((-b * (1 << 124)) // 1), 1 << 124)
        out[q] = y if t == 0 else bound
        if trace:
            print(
                "q",
                q,
                "states",
                len(w),
                "lambda" if t == 0 else "cos^2(g)",
                "<=",
                decimal(out[q], 14, True),
            )
    return out


if __name__ == "__main__":
    from argparse import ArgumentParser
    from inverse_bounds import sine_gap_squared
    from intervals import decimal

    p = ArgumentParser(description=__doc__)
    p.add_argument("--memory", type=int, default=5)
    p.add_argument(
        "--q", type=F, nargs="*", default=[F(9, 10), F(4, 5), F(1, 2), F(49, 100)]
    )
    p.add_argument("--save")
    p.add_argument("--verify")
    a = p.parse_args()
    if a.save or a.verify:
        import json
        from pathlib import Path

        data = make_cert() if a.save else json.loads(Path(a.verify).read_text("utf8"))
        read_cert(data, True)
        if a.save:
            dest = Path(a.save)
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_text(
                json.dumps(data, indent=1) + "\n", encoding="utf8", newline="\n"
            )
        raise SystemExit
    y, w = certificate(0, a.memory)
    print(
        "memory", a.memory, "states", len(w), "matching norm <=", decimal(y, 12, True)
    )
    if len(w) <= 6:
        print("witness", *[str(z) for z in w])
    for q in a.q:
        t = (1 - q) / (1 + q)
        try:
            g = arc(q, a.memory)
        except ValueError as e:
            print(q, e)
            continue
        print(
            "q",
            q,
            "new sin(g) >=",
            sqrt(float(g)),
            "tree sin(g)",
            sqrt(float(sine_gap_squared(q))),
        )

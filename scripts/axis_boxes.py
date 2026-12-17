"""Independent ordinary low-temperature calculation; no poles or interpolations."""

import numpy as np
from math import comb


def rectangles(w, cap):
    d = cap * cap // 4
    v = np.zeros((1 << w, cap + 1, d + 1), dtype=object)
    v[0, 0, 0] = 1
    start = [(a & ~(a << 1)).bit_count() for a in range(1 << w)]
    for h in range(1, cap - w + 1):
        for j in range(w):
            # At a new occupied bit pay u for a vertical start iff the old bit was 0.
            blocks = v.reshape(-1, 2, 1 << j, cap + 1, d + 1)
            z = blocks[:, 0].copy()
            blocks[:, 0] += blocks[:, 1]
            blocks[:, 1, :, 1:] += z[:, :, :-1]
        for a in range(1, 1 << w):
            r, k = start[a], a.bit_count()
            # Within-row starts and the occupied area.
            v[a, r:, k:] = v[a, :-r, :-k].copy()
            v[a, :r] = 0
            v[a, :, :k] = 0
        if h >= w:
            yield h, v.sum(axis=0)


def logs(P, cap):
    # u*d(log P)/du; row j has degree at most floor(j^2/4) in X.
    g = np.zeros_like(P)
    for j in range(2, cap + 1):
        d = j * j // 4
        g[j, : d + 1] = j * P[j, : d + 1]
        for k in range(2, j - 1):
            a, b = k * k // 4, (j - k) ** 2 // 4
            g[j, : a + b + 1] -= np.convolve(g[k, : a + 1], P[j - k, : b + 1])
    return g


def plain(cap):
    A = np.zeros((cap + 1, cap * cap // 4 + 1), dtype=object)
    for w in range(1, cap // 2 + 1):
        for h, P in rectangles(w, cap):
            g = logs(P, cap)
            for m in range(w + h, min(w + h + 4, cap + 1)):
                k = m - w - h
                A[m] += (-1) ** k * comb(3, k) * (1 + (w != h)) * g[m]
    ans = []
    for m in range(cap + 1):
        row = [0]
        for k in range(1, m * m // 4 + 1):
            q, r = divmod(k * A[m, k], m)
            if r:
                raise ArithmeticError((m, k, "division"))
            row.append(q)
        ans.append(row)
    return ans


def check(cap=17):
    from axis_table import isotropic

    tab = isotropic()
    z = plain(cap)
    if tab[: cap + 1] != z:
        for m in range(2, cap + 1):
            for n, v in enumerate(z[m]):
                if v != tab[m][n]:
                    raise ArithmeticError((m, n, v, tab[m][n]))
        raise ArithmeticError("shapes")
    return sum(m * m // 4 - (m + 1) // 2 + 1 for m in range(2, cap + 1))


def narrow(b, end, X, p):
    """b*[Y^b Z^a] Phi by rectangles of height b and b-1, all a<=end."""
    if not (1 <= b <= 10 and 1 <= end <= 1000 and b < p <= 1000003):
        raise ValueError("arithmetic capacity")

    def one(m):
        if not m:
            return [0] * (end + 1)
        V = np.zeros((1 << m, b + 1, end + 1), dtype=np.int64)
        V[0, 0, 0] = 1
        cls = {}
        for a in range(1, 1 << m):
            cls.setdefault(((a & ~(a << 1)).bit_count(), a.bit_count()), []).append(a)
        result = [0]
        last = np.zeros(end + 1, dtype=np.int64)
        for width in range(1, end + 1):
            for j in range(m):
                blocks = V.reshape(-1, 2, 1 << j, b + 1, end + 1)
                z = blocks[:, 0].copy()
                blocks[:, 0] += blocks[:, 1]
                blocks[:, 1, :, 1:] += z[:, :, :-1]
            V %= p
            for (r, k), ii in cls.items():
                V[ii, :, r:] = V[ii, :, :-r] * pow(X, k, p) % p
                V[ii, :, :r] = 0
            P = V.sum(axis=0) % p
            g = np.zeros_like(P)
            for i in range(1, b + 1):
                g[i] = (
                    i * P[i]
                    - sum(np.convolve(g[j], P[i - j])[: end + 1] for j in range(1, i))
                ) % p
            result.append(int((g[b, width] - last[width]) % p))
            last = g[b]
        return result

    return [(u - v) % p for u, v in zip(one(b), one(b - 1))]


def check_recurrence(b=8, end=80, X=5, p=1000003):
    from axis_recurrence import read
    from pathlib import Path

    ref = narrow(b, end, X, p)
    _, N, D, _ = list(
        read(Path(__file__).resolve().parents[1] / "data" / "axis8.json")
    )[b - 1]
    for n in range(1, end + 1):
        lhs = sum(ref[n - j] * v * pow(X, i, p) for (i, j), v in D.items() if j <= n)
        rhs = sum(v * pow(X, i, p) for (i, j), v in N.items() if j == n)
        if (lhs - rhs) % p:
            raise ArithmeticError(("recurrence", b, n, X, p))
    return len(ref) - 1


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser()
    p.add_argument("--n", type=int, default=17)
    print("direct rectangle coefficients", check(p.parse_args().n))

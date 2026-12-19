"""Exact free-boundary checks for the site Sierpinski carpet. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb
from pathlib import Path
import json

N = 4
STEP = ((1, 0), (0, 1), (-1, 0), (0, -1))
WINDOW = [(i, j) for i in range(-N, N+1) for j in range(-N, N+1)
          if abs(i)+abs(j) <= N]

def carpet(m):
    points = {(0, 0)}
    for _ in range(m):
        points = {(3*i+a, 3*j+b) for i, j in points for a in range(3)
                  for b in range(3) if (a, b) != (1, 1)}
    return points

def add(out, p, scale):
    for k, v in p.items():
        out[k] += scale*v

def subtract_product(out, p, q):
    for i, v in p.items():
        for j, w in q.items():
            out[i+j] -= v*w

def enumerate_Q(points, active):
    """Only active sites can flip. The other sites count in the cut size."""
    ids = {v: i for i, v in enumerate(active)}
    degree, prior = [], []
    for i, (u, v) in enumerate(active):
        hood = {(u+a, v+b) for a, b in STEP} & points
        degree.append(len(hood))
        prior.append(sum(1 << ids[w] for w in hood if ids.get(w, i) < i))
    Q = [Counter() for _ in range(N+1)]
    marked = [Counter() for _ in range(N+1)]
    def extend(lo, mask, j, cut):
        Q[j][cut] += 1
        if mask & 1:
            marked[j][cut] += 1
        if j < N:
            for i in range(lo, len(active)):
                extend(i+1, mask | (1 << i), j+1,
                       cut+degree[i]-2*(mask & prior[i]).bit_count())
    extend(0, 0, 0, 0)
    return Q, marked

@cache
def local_series(pattern):
    pts = {v for v, present in zip(WINDOW, pattern) if present}
    active = [(0, 0)]+sorted(v for v in pts if 0 < abs(v[0])+abs(v[1]) < N)
    Q, root = enumerate_Q(pts, active)
    for j in range(1, N+1):
        for k in range(1, j):
            subtract_product(root[j], Q[k], root[j-k])
    return root

def finite(m):
    pts = carpet(m)
    shapes = Counter(bytes((u+i, v+j) in pts for i, j in WINDOW) for u, v in pts)
    D = [Counter() for _ in range(N+1)]
    for pattern, count in shapes.items():
        local = local_series(pattern)
        for j in range(1, N+1):
            add(D[j], local[j], count)
    if m <= 2:
        # Independent global enumeration of [z^j] z Q'/Q, without locality.
        Q, _ = enumerate_Q(pts, sorted(pts))
        direct = [Counter() for _ in range(N+1)]
        for j in range(1, N+1):
            add(direct[j], Q[j], j)
            for k in range(1, j):
                subtract_product(direct[j], Q[k], direct[j-k])
            if direct[j] != D[j]:
                raise ArithmeticError(("global vs local", m, j))
    return D

def estimate(D, m, j):
    c = Counter()
    for k, weight in enumerate((3, -4, 1)):
        add(c, D[m+k][j], weight)
    return [Fraction(c[i], 35*8**m) for i in range(4*j+1)]

def log_interval(t, steps=25):
    w = (t-1)/(t+1)
    lo = 2*sum(w**(2*i+1)/(2*i+1) for i in range(steps))
    return lo, lo+2*w**(2*steps+1)/((2*steps+1)*(1-w*w))

def pressure_example(D):
    # K=log(2)/2, h=log(10), z=1/100. |D_j| <= 1 by the circle theorem.
    z = Fraction(1, 100)
    terms = sum(sum(c/2**k for k, c in enumerate(row))*z**j/j
                for j, row in D.items())
    tail = z**(N+1)/((N+1)*(1-z))
    a, b = log_interval(Fraction(2)), log_interval(Fraction(5, 4))
    lo = Fraction(19, 5)*a[0]+b[0]+terms-tail
    hi = Fraction(19, 5)*a[1]+b[1]+terms+tail
    scale = 10**13
    return [f"{n//scale}.{n%scale:013d}" for n in (lo*scale//1, -(-hi*scale//1))]

def main():
    D = {m: finite(m) for m in range(1, 6)}
    data = {"variable": "q = exp(-2K)", "coefficient_order": "ascending",
            "D_j_infinite": {}, "a_j_infinite": {}, "a_j_at_q_half": {}}
    for j in range(1, N+1):
        row = estimate(D, 2, j)
        if estimate(D, 3, j) != row or (j <= 2 and estimate(D, 1, j) != row):
            raise ArithmeticError(("generations", j))
        if j == 1 and row != [0, 0, Fraction(1, 10), Fraction(3, 5), Fraction(3, 10)]:
            raise ArithmeticError("degree frequencies")
        data["D_j_infinite"][j] = row
        a = [Fraction(comb(2*j, j), 4**j)] + [Fraction(0)]*(4*j)
        for k in range(1, j+1):
            for i, v in enumerate(data["D_j_infinite"][k]):
                a[i] -= Fraction(2*comb(2*j, j+k), 4**j)*v
        data["a_j_infinite"][j] = a
        data["a_j_at_q_half"][j] = sum(v/2**i for i, v in enumerate(a))
        print("n =", j, " a_n(q=1/2) =", data["a_j_at_q_half"][j])
    interval = pressure_example(data["D_j_infinite"])
    data["p_interval_q_half_z_0.01"] = interval
    print("Infinite carpet p at q=1/2 and z=1/100:", interval)
    (Path(__file__).resolve().parents[1]/"data"/"carpet_coefficients.json").write_text(
        json.dumps(data, default=str, indent=2)+"\n", encoding="utf-8")
    print("All checks passed.")

if __name__ == "__main__":
    main()

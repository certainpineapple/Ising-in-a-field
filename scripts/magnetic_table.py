"""Exact conversion between the pressure and Meissner et al., Eq. (16).
Our source is a locally computed table of j [X^j] log Z per site.
The external comparison is just a digest, not an input to reconstruction.
"""

from argparse import ArgumentParser
from hashlib import sha256
from math import comb, isqrt
from pathlib import Path
import json

# https://arxiv.org/pdf/2303.12453#page=7  Appendix, k=1,...,29
# One polynomial per line, descending powers, decimal integers separated
# by commas, no plus signs, no whitespace except a final LF per line.
REFERENCE = "6add198c46eeeb2e920e116cbe064a22b5c42b0e25ca95ae68754f6090cdd0dd"


def add_product(T, p, q, shift=0, weight=1):
    for i, c in enumerate(p):
        if c:
            for j, f in enumerate(q):
                if f:
                    T[i + j + shift] += weight * c * f


def exp_series(marked):
    E = [[1]]
    for d in range(1, len(marked)):
        v = [0] * (2 * d + 1)
        for i in range(1, d + 1):
            add_product(v, marked[i], E[d - i])
        if any(c % d for c in v):
            raise ArithmeticError(("per-site exp is not integral", d))
        E.append([c // d for c in v])
    return E


def divide_one_minus(v, times):
    for _ in range(times):
        r = []
        s = 0
        for a in v:
            s += a
            r.append(s)
        if r[-1]:
            raise ArithmeticError("failed factor (1-Y)")
        v = r[:-1]
    while len(v) > 1 and v[-1] == 0:
        v.pop()
    return v


def orders(k):
    return k // 2 + 1, isqrt(4 * k + 3) + 1


def magnetic(marked):
    E = exp_series(marked)
    result = {}
    for k in range(1, len(E) - 1):
        v = [0] * (2 * k + 3)
        for d in range(2, k + 2):
            j = k + 1 - d
            add_product(v, E[d], [1], shift=2 * j, weight=comb(k - 1, d - 2))
        a, b = orders(k)
        if any(v[:b]):
            raise ArithmeticError(("isoperimetry", k))
        p = divide_one_minus(v[b:], a)
        result[k] = p[::-1]
    return result


def inverse(polys):
    """Re-expand Eq. (16) and take the marked logarithmic derivative."""
    D = max(polys) + 1
    E = [[1], [0, 0, 1]] + [[0] * (2 * i + 1) for i in range(2, D + 1)]
    for k, p in polys.items():
        a, b = orders(k)
        g = [(-1) ** j * comb(a, j) for j in range(a + 1)]
        for d in range(k + 1, D + 1):
            j = d - 1 - k
            add_product(
                E[d], p[::-1], g, shift=b + 2 * j, weight=(-1) ** j * comb(d - 2, k - 1)
            )
    B = [[0]]
    for d in range(1, D + 1):
        v = [d * c for c in E[d]]
        for i in range(1, d):
            add_product(v, E[d - i], B[i], weight=-1)
        B.append(v)
    return B


def lines(rows, lo, hi):
    return "".join(",".join(map(str, rows[i])) + "\n" for i in range(lo, hi + 1))


# These differences were determined AFTER running box_pressure.py.
# Local M_k minus Appendix M_k = Y^r (1-Y)^s * sum_i v[i] Y^i.
DIFFERENCES = {
    27: (
        13,
        9,
        [
            -4,
            -496,
            -19388,
            -387804,
            -5244190,
            -49980702,
            -351286824,
            -1733923080,
            -5608422106,
            -10907524830,
        ],
    ),
    28: (
        14,
        8,
        [
            -4,
            1676,
            251052,
            10200302,
            206649966,
            2817058638,
            26987169350,
            190553997706,
            944386462250,
            3064845414602,
            5994113398814,
        ],
    ),
    29: (
        16,
        8,
        [
            7984,
            417916,
            -32963886,
            -2038179175,
            -45854106075,
            -662929470795,
            -6576636921571,
            -47782367064713,
            -242307973336345,
            -800119767565173,
            -1606393578459639,
        ],
    ),
}


def comparison(P):
    """Check the precise discrepancy against the original Appendix digest."""
    rows = {i: list(v) for i, v in P.items() if i <= 29}
    delta = {}
    for k, (r, s, p) in DIFFERENCES.items():
        t = list(reversed(rows[k]))
        add_product(
            t, p, [(-1) ** i * comb(s, i) for i in range(s + 1)], shift=r, weight=-1
        )
        rows[k] = t[::-1]
        delta[k] = [
            i for i, (a, b) in enumerate(zip(P[k], rows[k], strict=True)) if a != b
        ]
    digest = sha256(lines(rows, 1, 29).encode("ascii")).hexdigest()
    if digest != REFERENCE or any(v != list(range(19)) for v in delta.values()):
        raise ArithmeticError(("unexpected published comparison", digest))
    return delta


def verify(marked, compare=True):
    P = magnetic(marked)
    if inverse(P) != marked:
        raise ArithmeticError("round trip failed")
    if compare and len(P) >= 29:
        comparison(P)
    return P


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("--out", type=Path, help="save computed rows starting at 27")
    args = p.parse_args()
    marked = json.loads(args.source.read_text("utf8"))["rows"]
    P = verify(marked)
    print("exact round trip", len(P), "magnetic polynomials")
    if len(P) >= 29:
        print("Appendix checked by SHA256", REFERENCE)
        print("rows 1-26 agree. Rows 27-29 each differ in 19 highest coefficients")
    if args.out is not None:
        if len(P) < 29:
            p.error("need rows 1 through 29")
        args.out.write_bytes(lines(P, 27, len(P)).encode("ascii"))
        print("local rows 27 through", len(P), "saved to", args.out)

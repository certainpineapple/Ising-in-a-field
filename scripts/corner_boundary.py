"""Exact boundary probability ratios from the local tensor algorithm.
r_j=u_(j+1)/u_j. Stored polynomials are the reciprocals, through X^(2*k-1).
"""

from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path
from corner_words import primes
from corner_renewal import Boundary, verify, multiply, order


def quotient(a, b, p=0):
    if b[0] != 1:
        raise ValueError("unit constant required")
    z = []
    for i, x in enumerate(a):
        y = x - sum(b[j] * z[i - j] for j in range(1, i + 1))
        z.append(y % p if p else y)
    return z


def flat(U, p=0):
    return [quotient(a, b, p) for a, b in zip(U, U[1:])]


def check_leading(FN, Y, p=0):
    a = Y * (1 - Y)
    c = Y * Y * a
    for j, row in enumerate(FN[2:], 2):
        n = min(2 * j - 2, j + 2)
        if order(row) < min(n, len(row)):
            raise ValueError("unexpected lower order")
        if n >= len(row):
            continue
        z = (c ** (j - 1) if j <= 4 else 0) + (Y * Y * a ** (j + 1) if j >= 4 else 0)
        # A tie can cancel in positive characteristic. Check the coefficient itself.
        if row[n] != (z % p if p else z):
            raise ValueError("wrong leading term")


def make(q, k, report=False):
    q = F(q)
    n = 2 * k
    if not (0 < q < 1 and k >= 2):
        raise ValueError("parameters")
    b = (q * q).denominator
    caps = [b ** (2 * i) for i in range(n)]
    u = [[0] * n for _ in range(n)]
    fields = []
    M = 1
    for p in primes(4 * k + 5):
        if not (q.denominator * q.numerator * (q.denominator**2 - q.numerator**2)) % p:
            continue
        try:
            alg = Boundary(q, k, p)
            U, f, h = alg.solve_boundary(n)
        except ArithmeticError:
            continue
        verify(U, f, p)
        check_leading(f, (alg.q**2) % p, p)
        rows = flat(U, p)
        fields.append(dict(prime=p, ratios=rows, ranks=list(map(len, h))))
        if M > 2 * caps[-1]:
            if report:
                print("additional field", p, flush=True)
            break
        inv = pow(M, -1, p)
        for old, new in zip(u, rows):
            for i, (x, y) in enumerate(zip(old, new)):
                r = x + M * (((y * caps[i] - x) * inv) % p)
                old[i] = r - p * M if 2 * r > p * M else r
        M *= p
        if report:
            print(p, len(h[-1]), M.bit_length(), flush=True)
    else:
        raise ArithmeticError("not enough fields")
    data = dict(
        q=str(q),
        k=k,
        quantity="coefficients of u_j/u_(j+1) from j=0",
        numerators=u,
        fields=fields,
    )
    decode(data)
    return data


def decode(data):
    q = F(data["q"])
    k = data["k"]
    n = 2 * k
    if not 0 < q < 1 or type(k) != int or k < 2:
        raise ValueError("invalid parameters")
    caps = [(q * q).denominator ** (2 * i) for i in range(n)]
    u = data["numerators"]
    if len(u) != n or any(
        len(row) != n
        or row[0] != 1
        or any(type(v) != int or abs(v) > c for v, c in zip(row, caps))
        for row in u
    ):
        raise ValueError("invalid coefficient bound")
    M = 1
    for field in data["fields"]:
        p = field["prime"]
        if len(field["ranks"]) != n or any(
            type(v) != int or v < 1 for v in field["ranks"]
        ):
            raise ValueError("rank metadata")
        if not (
            type(p) == int
            and 4 * k < p <= 10000019
            and M % p
            and q.numerator * q.denominator * (q.denominator**2 - q.numerator**2) % p
            and all(p % i for i in range(2, isqrt(p) + 1))
        ):
            raise ValueError("invalid prime")
        for a, b in zip(u, field["ratios"], strict=True):
            for x, y, c in zip(a, b, caps, strict=True):
                if type(y) != int or not 0 <= y < p or (x - y * c) % p:
                    raise ValueError("residue mismatch")
        prior = M
        M *= p
    if M == 1 or prior <= 2 * caps[-1]:
        raise ValueError("insufficient redundancy")
    R = [[F(x, y) for x, y in zip(row, caps)] for row in u]
    for j in range(1, n):
        d = 2 if j == 1 else j + 3
        if R[j][:d] != R[j - 1][:d]:
            raise ValueError("order mismatch")
    return q, R


def recover(R):
    # All operations exact over Q. Recover the finite renewal series and pressure.
    n = len(R[0])
    unit = [F(1)] + [F(0)] * (n - 1)
    U = [unit]
    for row in R:
        U.append(quotient(U[-1], row))
    f = [[F(0)] * n]
    for j, row in enumerate(U[1:], 1):
        z = list(row)
        for i in range(1, j):
            z = [v - w for v, w in zip(z, multiply(f[i], U[j - i]))]
        f.append(z)
    verify(U, f)
    A = R[-1]
    a = quotient([j * x for j, x in enumerate(A)], A)
    total = [F(0)] * n
    powA = unit
    for row in f[1:]:
        powA = multiply(powA, A)
        total = [v + w for v, w in zip(total, multiply(row, powA))]
    if total != unit:
        raise ArithmeticError("renewal root identity")
    return U, f, a


if __name__ == "__main__":
    from argparse import ArgumentParser

    pa = ArgumentParser(description=__doc__)
    pa.add_argument("--q", type=F, default=F(1, 2))
    pa.add_argument("--k", type=int, default=5)
    pa.add_argument("--file", type=Path)
    pa.add_argument("--save", type=Path)
    pa.add_argument("--check", action="store_true")
    args = pa.parse_args()
    obj = (
        json.loads(args.file.read_text(encoding="utf8"))
        if args.file
        else make(args.q, args.k, True)
    )
    q, R = decode(obj)
    U, f, a = recover(R)
    check_leading(f, q * q)
    print("q", q, "orders", len(a) - 1, "root confirmed, final coefficient", a[-1])
    if args.check:
        from corner_series import reference

        c = reference(q, len(a) - 1)
        if c != a[: len(c)]:
            raise ArithmeticError("pressure reference mismatch")
        print("reference orders matched", len(c) - 1)
    if args.save:
        args.save.write_text(
            json.dumps(obj, indent=1) + "\n", encoding="utf8", newline="\n"
        )

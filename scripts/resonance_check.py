"""Column checks with independent site fields and edge weights.
Compare the entire minimum weighted degree at a primitive root.
"""

from math import comb, prod
from itertools import combinations
from random import Random
import numpy as np
from resonance_chain import primitive, arrangements, profile, segment
from spin_cost import cost


def predicted(q, d, r, p, bonds, fields):
    """Ordinary parameters s_i=bonds[i]*t, tanh H_i=fields[i]*t^(d*d)."""
    ans = terms = 0
    limit = 1 + (d + 1) * (q - 2)
    for l in range(q % 2 or 2, q - 1, 2):
        if cost(q, l) + l * d * d != limit:
            continue
        h, z = arrangements(q, l)
        for idx in combinations(range(l), z):
            parts = [h + (i in idx) for i in range(l)]
            rows, J = profile(parts)
            assert len(J) == q - 1 and sum(J) == cost(q, l)
            term = prod(fields[i] for i in rows) * prod(
                pow(x, k, p) for x, k in zip(bonds, J)
            )
            a = 1
            for k in parts:
                b = q - a - 2 * k + 1
                term = term * segment(k, pow(r, a, p), pow(r, b, p), r, p) % p
                a += 2 * k - 1
            assert a == q - 1
            ans = (ans + term) % p
            terms += 1
    return ans, terms


def column(q, d, r, p, bonds, fields):
    """Right eigenvector of D times all gates, vacuum entry normalized to 1.
    Use truncated powers of z, with horizontal coupling r*(1+z).
    """
    size = 1 << q
    n = 1 + (d + 1) * (q - 2)
    assert (n + 2) * p * p < 2**60
    indices = np.arange(size)
    wt = [x.bit_count() for x in range(size)]
    D = np.array(
        [[pow(r, k, p) * comb(k, i) % p for k in range(q + 1)] for i in range(n + 2)],
        np.int64,
    )
    A = (-D.copy()) % p
    A[0] = (A[0] + 1) % p
    A[0, 0] = 1
    A[:-1, q] = A[1:, q].copy()
    inv = np.zeros((n + 1, q + 1), np.int64)
    inv[0] = [pow(int(x), -1, p) for x in A[0]]
    for i in range(1, n + 1):
        inv[i] = -np.sum(A[1 : i + 1] * inv[i - 1 :: -1], axis=0) % p * inv[0] % p
    D, inv = D[:, wt], inv[:, wt]

    def mul(pol, v):
        out = np.zeros_like(v)
        for i, a in enumerate(pol[: len(v)]):
            out[i:] += a * v[: len(v) - i]
        return out % p

    gates = [(1, x, indices ^ (3 << i)) for i, x in enumerate(bonds)]
    gates += [(d * d, x, indices ^ (1 << i)) for i, x in enumerate(fields) if x]
    init = np.zeros((n + 1, size), np.int64)
    init[0, 0] = 1
    history = [[init] for _ in gates]
    states = [init]
    lam = [None]
    for b in range(1, n + 1):
        # At least one gate, each term counted by its last gate.
        L = n - b + 1
        u = np.zeros((L, size), np.int64)
        fresh = []
        for i, (degree, x, index) in enumerate(gates):
            fresh.append(u)
            if b >= degree:
                u = (u + x * history[i][b - degree][:L, index]) % p
                history[i][b - degree] = None
        lam.append(u[:, 0, None].copy())
        z = mul(D, u)
        z[:, 0] = 0
        for j in range(1, b):
            z -= mul(lam[j], states[b - j][:L])
        z %= p
        if b == n:
            return int(z[0, -1])
        assert z[0, -1] == 0, (q, d, b, z[0, -1])
        v = mul(inv, z)
        v[:-1, -1] = v[1:, -1].copy()
        states.append(v)
        for i, t in enumerate(fresh):
            history[i].append((v + t) % p)
    raise ArithmeticError("empty")


def compare(q, d, j=1, seed=321, p=65521, g=17, restrict=None):
    r = primitive(q, p, g, j)
    rng = Random(seed + 100 * q + d + 10 * j)
    edges = [rng.randrange(1, p) for _ in range(q - 1)]
    fields = [
        rng.randrange(1, p) if restrict is None or i in restrict else 0
        for i in range(q)
    ]
    x, m = predicted(q, d, r, p, edges, fields)
    y = column(q, d, r, p, edges, fields)
    assert x == y, (q, d, p, j, restrict, x, y)
    return x, m


def check_segment(h, u, v, r, p, seed=38):
    """Direct zero-field form factor in an odd chain with unequal end weights."""
    n = 2 * h + 1
    size = 1 << n
    c = h * (h + 1)
    D = np.array(
        [
            prod(s for i, s in enumerate([u] + [r] * (n - 2) + [v]) if j >> i & 1) % p
            for j in range(size)
        ],
        np.int64,
    )
    rng = Random(seed)
    edges = [rng.randrange(1, p) for _ in range(n - 1)]
    idx = np.arange(size)
    shifts = [idx ^ (3 << i) for i in range(n - 1)]

    def vec(begin):
        active = np.array(
            [((begin ^ k).bit_count() % 2 == 0 and k != begin) for k in range(size)]
        )
        inv = np.array(
            [pow(int(D[begin] - x), -1, p) if z else 0 for x, z in zip(D, active)],
            np.int64,
        )
        z = np.zeros(size, np.int64)
        z[begin] = 1
        states = [z]
        prev = [z] * (n - 1)
        lam = [int(D[begin])]
        for b in range(1, c + 1):
            new = []
            carry = np.zeros_like(z)
            for i, (a, I) in enumerate(zip(edges, shifts)):
                new.append(carry)
                carry = (carry + a * prev[i][I]) % p
            rhs = D * carry % p
            lam.append(int(rhs[begin]))
            for j in range(1, b):
                rhs -= lam[j] * states[b - j]
            z = rhs % p * inv % p
            states.append(z)
            prev = [(z + t) % p for t in new]
        return np.array(states)

    A, B = vec(0), vec(size - 1)
    # D times a symmetric matrix, so at the full end use the left vector.
    B = B * np.array([int(D[-1]) * pow(int(x), -1, p) % p for x in D]) % p
    out = [int((A[: b + 1, idx ^ (1 << h)] * B[b::-1]).sum()) % p for b in range(c + 1)]
    J = profile([h])[1]
    predicted = (
        segment(h, u, v, r, p) * prod(pow(x, j, p) for x, j in zip(edges, J)) % p
    )
    assert out[:-1] == [0] * c and out[-1] == predicted, (h, u, v, r, p, out, predicted)
    return predicted


def validate(report=False):
    # Distinct couplings, both on and off the vacuum/full resonance.
    nseg = 0
    for h in range(1, 6):
        for a, b in [(3, 5), (2, 1), (1, 1)]:
            p = 65521
            u, v, r = (pow(17, i, p) for i in (a, b, 1))
            for y in (v, pow(u * pow(r, 2 * h - 1, p), -1, p)):
                check_segment(h, u, y, r, p)
                nseg += 1
    ncols = terms = zeros = 0
    for q in range(3, 11):
        for d in range(1, 1 + min(q // 2, 3)):
            for j in (1, q - 1):
                x, m = compare(q, d, j)
                ncols += 1
                terms += m
                zeros += int(not m)
    if report:
        print(
            "individual segments",
            nseg,
            "weighted columns",
            ncols,
            "terms",
            terms,
            "empty",
            zeros,
        )
    return nseg, ncols, terms, zeros


if __name__ == "__main__":
    counts = validate(True)
    assert counts == (30, 40, 92, 12)

"""Exterior grades of the site corner. Exact arithmetic and
modular pivot checks. q=e^(-2K), r^2=1-q^2, X=e^(-2H).
"""

from fractions import Fraction as F


def grade(s):
    return sum(2 * i + 1 for i in range(s.bit_length()) if s >> i & 1)


def adjacency(s):
    return sum(i + 1 for i in range(s.bit_length()) if s >> i & 1 and s >> (i + 1) & 1)


def predicted(s, Y):
    return (Y * (1 - Y)) ** grade(s) * Y ** (-2 * adjacency(s))


def raw(n, q, X):
    """Positive boundary at x=n+1,y=n+1. Two open bonds at (1,1)."""
    if not 1 <= n <= 4:
        raise ValueError("explicit enumeration for 1..4 only")
    A = [[0] * (1 << n) for _ in range(1 << n)]
    for S in range(1 << (n * n)):
        i = S & ((1 << n) - 1)
        j = sum(((S >> (k * n)) & 1) << k for k in range(n))
        b = 0
        for y in range(n):
            for x in range(n):
                a = (S >> (x + n * y)) & 1
                b += a ^ ((S >> (x + 1 + n * y)) & 1 if x < n - 1 else 0)
                b += a ^ ((S >> (x + n * (y + 1))) & 1 if y < n - 1 else 0)
        A[i][j] += X ** S.bit_count() * q**b
    return A


def make(n, q, X, mod=0):
    """Triangular recursion for the spin corner, without change of edge basis."""
    if n < 1:
        raise ValueError("size")

    def reduce(a):
        return a % mod if mod else a

    w = pow(q, -2, mod) if mod else 1 / q**2

    def site(j, ports):
        return reduce(X ** j.bit_count() * q ** (4 * j.bit_count() - ports * (j & 1)))

    H = [[1]]
    for l in range(1, n + 1):
        r = 1 << (l - 1)
        L = []
        t = [site(y, 1) for y in range(r)]
        for s in range(2 * r):
            a = [0] * (2 * r)
            for y in range(r):
                z = reduce(
                    t[y] * w ** ((s & y).bit_count() + ((s >> 1) & y).bit_count())
                )
                for j, v in enumerate(H[y]):
                    if v:
                        a[2 * j + (s & 1)] += v * z
            L.append(list(map(reduce, a)))
        H = L
    size = 1 << n
    D = [site(j, 2) for j in range(size)]
    B = [[reduce(D[i] * c) for c in row] for i, row in enumerate(H)]
    return [
        [reduce(sum(H[s][i] * B[s][j] for s in range(size))) for j in range(size)]
        for i in range(size)
    ]


def edge(A, q, r, mod=0):
    """The matrix V has columns (1,0) and (q,r). Return V^tensor n A (V^tensor n)^T."""

    def reduce(x):
        return x % mod if mod else x

    N = len(A)
    z = [list(a) for a in A]
    for _ in range(2):
        b = 1
        while b < N:
            for row in z:
                for i in range(N):
                    if i & b:
                        continue
                    j = i + b
                    row[i], row[j] = reduce(row[i] + q * row[j]), reduce(r * row[j])
            b *= 2
        z = list(map(list, zip(*z)))
    return z


def pivot_check(n, a=3, b=4, c=5, p=101):
    """Evaluate X=p modulo p^(n*n+2) and check every predicted leading residue.
    This finite check does not prove the formal valuation because of possible
    cancellations after a p-adic substitution. See the all-order argument.
    """
    if a * a + b * b != c * c or not a * b * c % p:
        raise ValueError("rational edge basis")
    mod = p ** (n * n + 2)
    q, r = a * pow(c, -1, mod) % mod, b * pow(c, -1, mod) % mod
    Y = q * q % p
    A = edge(make(n, q, p, mod), q, r, mod)
    order = sorted(range(1 << n), key=lambda s: (grade(s), s))
    for k, i in enumerate(order):
        e = grade(i)
        z = p**e
        pivot = A[i][i]
        pred = pow(Y * (1 - Y), e, p) * pow(Y, -2 * adjacency(i), p) % p
        assert pivot % z == 0 and pivot // z % p == pred, (
            n,
            p,
            i,
            e,
            pred,
            pivot // z % p,
        )
        u = pow(pivot // z, -1, mod)
        tail = order[k + 1 :]
        for j in tail:
            assert A[j][i] % (p * z) == 0, (n, p, i, j, e)
            m = A[j][i] // z * u % mod
            if m:
                for h in tail:
                    A[j][h] = (A[j][h] - m * A[i][h]) % mod
    return len(order)


def radial_paths(n):
    """Distribution on cut paths, Markov coupling of consecutive uniform marginals."""
    paths = {(0,): F(1)}
    for i in range(1, n):
        a, b = 2 * i - 1, 2 * i + 1
        new = {}
        for path, p in paths.items():
            j = path[-1]
            for k in range(b):
                overlap = min((j + 1) * b, (k + 1) * a) - max(j * b, k * a)
                if overlap > 0:
                    new[path + (k,)] = p * F(overlap, b)
        paths = new
    return paths


def spot(i, k):
    return (i, k + 1) if k < i else (2 * i - 1 - k, i)


def cuts_check(n):
    paths = radial_paths(n)
    count = {}
    for a, p in paths.items():
        prev = (0, 0)
        for i, k in enumerate(a, 1):
            here = spot(i, k)
            assert max(abs(t - w) for t, w in zip(here, prev)) == 1
            count[here] = count.get(here, F(0)) + (2 * i - 1) * p
            prev = here
    assert len(count) == n * n and set(count.values()) == {F(1)}
    path = [0] * n
    sweep = [tuple(path)]
    for j in range(1, n):
        for k in range(n - 1, j - 1, -1):
            path[k] += 1
            sweep.append(tuple(path))
    sweep += [tuple(2 * i - v for i, v in enumerate(a)) for a in sweep[-2::-1]]
    assert len(sweep) == 1 + n * (n - 1)
    assert all(a in paths for a in sweep)
    return len(paths)

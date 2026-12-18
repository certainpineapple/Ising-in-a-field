"""Bivariate inverse pressure polynomials in u=exp(4Kx)-1, v=exp(4Ky)-1."""

from math import comb, factorial


def log_coeff(z):
    out = [0]
    for j in range(1, len(z)):
        out.append(j * z[j] - sum(out[i] * z[j - i] for i in range(1, j)))
    return out


def rectangles(w, h, A, B, n):
    """Logarithmic derivatives for widths w and heights 1..h."""
    N = 1 << w
    T = [[0] * (n + 1) for i in range(N)]
    T[0][0] = 1
    fac = [A ** ((i & (i >> 1)).bit_count()) for i in range(N)]
    for r in range(h):
        for j in range(w):
            b = 1 << j
            for i in range(N):
                if i & b:
                    s, t = T[i - b], T[i]
                    T[i - b] = [a + c for a, c in zip(s, t)]
                    T[i] = [a + B * c for a, c in zip(s, t)]
        for i in range(1, N):
            d = i.bit_count()
            T[i] = [0] * d + [fac[i] * a for a in T[i][: n + 1 - d]]
        yield log_coeff(list(map(sum, zip(*T))))


def log_table(n, A, B):
    """Strong field log derivative in w=XYZ at A=1/Y, B=1/Z."""
    z = {}
    for w in range(1, (n + 1) // 2 + 1):
        for h, g in enumerate(rectangles(w, n + 1 - w, A, B, n), 1):
            if h >= w:
                z[w + h] = [a + b for a, b in zip(z.get(w + h, [0] * (n + 1)), g)]
        for h, g in enumerate(rectangles(w, n + 1 - w, B, A, n), 1):
            if h > w:
                z[w + h] = [a + b for a, b in zip(z.get(w + h, [0] * (n + 1)), g)]
    a = [0]
    for j in range(1, n + 1):
        a.append(
            sum((-1) ** k * comb(3, k) * z[j + 1 - k][j] for k in range(min(j, 4)))
        )
    return a


def direct(n, u, v):
    A, B = 1 + u, 1 + v
    a = log_table(n, A, B)
    out = [0]
    for j in range(1, n + 1):
        m = 2 * j - 1
        c = [1]
        for k in range(1, j + 1):
            r, f = divmod(m * sum(a[i] * c[k - i] for i in range(1, k + 1)), k)
            if f:
                raise ArithmeticError("integer")
            c.append(r)
        r, f = divmod(A * B * c[-2] - c[-1], m)
        if f:
            raise ArithmeticError("inverse")
        out.append(r)
    return out


def interpolate(z):
    N = len(z)
    c = [0] * N
    a = [1]
    for j in range(N):
        r, f = divmod(z[0], factorial(j))
        if f:
            raise ArithmeticError("non-integral")
        for i, v in enumerate(a):
            c[i] += r * v
        a = [v - j * w for v, w in zip([0] + a, a + [0])]
        z = [x - y for x, y in zip(z[1:], z)]
    return c


def generate(n, evaluate=direct):
    vals = {}
    for u in range(n + 1):
        for v in range(u + 1):
            vals[u, v] = vals[v, u] = evaluate(n, u, v)
    answer = [{}]
    for j in range(1, n + 1):
        rows = [
            interpolate([vals[u, v][j] for u in range(j + 1)]) for v in range(j + 1)
        ]
        p = {
            (i, k): z
            for i, col in enumerate(zip(*rows))
            for k, z in enumerate(interpolate(col))
            if z
        }
        answer.append(p)
    return answer


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=8)
    args = ap.parse_args()
    for i, row in enumerate(generate(args.n)):
        print(i, {(j, k): v for (j, k), v in row.items() if j <= k})

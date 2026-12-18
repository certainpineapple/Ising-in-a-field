"""Reconstruct loop numerator rows by inversion and two Laurent orders."""

import numpy as np
from math import comb, gcd
from axis_poles import inverse_batch
from axis_recurrence import cyclo, vandermonde
from loop_core import den, orders
from resonance_chain import primitive, weight
from resonance_gap import gap_weight
from spin_cost import frequency
from polar_filter import difference_order
from loop_core import droplet
from polar_second import poles, read_polar


def needs(b, depth=2):
    return (
        sum(
            (len(cyclo(q)) - 1) * max(e - depth, 0)
            for q, e in orders(b).items()
            if q >= 3
        )
        // 2
    )


def multiply(A, B, p):
    C = np.zeros_like(A)
    for i, x in enumerate(A):
        C[i:] += x * B[: len(A) - i]
    return C % p


def inverse(A, p):
    B = np.zeros_like(A)
    assert np.all(A[0] % p)
    B[0] = inverse_batch(A[0], p)
    for i in range(1, len(A)):
        B[i] = -np.sum(A[1 : i + 1] * B[i - 1 :: -1], axis=0) % p * B[0] % p
    return B


def logunit(A, p):
    assert np.all(A[0] == 1)
    B = inverse(A, p)
    C = A.copy()
    for i in range(len(C)):
        C[i] = A[i] * i % p
    C = multiply(C, B, p)
    for i in range(1, len(C)):
        C[i] = C[i] * pow(i, -1, p) % p
    return C


def powers(A, n, p):
    I = np.zeros_like(A)
    I[0] = 1
    w = [I]
    for _ in range(n):
        w.append(multiply(w[-1], A, p))
    return np.stack(w)


def invmap(zs, us, n, p):
    """Conjugate inverse: (1/z,s,u) -> (Z,T,U), centered at (z,0,u)."""
    z, u = np.meshgrid(
        np.asarray(zs, dtype=np.int64), np.asarray(us, dtype=np.int64), indexing="ij"
    )
    div = lambda x, y: x * inverse_batch(y % p, p) % p
    I = np.zeros((n + 1, len(zs), len(us)), np.int64)
    I[0] = 1
    s = np.roll(I, 1, axis=0)
    mul = lambda A, B: multiply(A % p, B % p, p)
    assert np.all((1 + u * z) % p) and np.all((u + z) % p)
    R = div(u + z, 1 + u * z)
    Y = div(u * (1 - z) ** 2 % p, (1 + u * z) % p * (u + z) % p)
    Xnum = mul(I + u * s, I * R * u)
    Znum = mul(I + u * s, I * u + s)
    Zden = mul(I - s, I - s) * u % p

    def eq(U, Z, T):
        c = I + mul(U, Z)
        d = I + mul(U, T)
        X = mul(mul(U + Z, U + T), I * u + s) - mul(mul(mul(U, c), d), Xnum)
        Yeq = mul(U, mul(I - Z, I - Z)) - mul(c, U + Z) * Y
        Zeq = mul(mul(U, mul(I - T, I - T)), Zden) - mul(mul(d, U + T), Znum)
        return np.array([X, Yeq, Zeq]) % p

    U, Z, T = I * u, I * z, np.zeros_like(I)
    base = eq(U, Z, T)
    assert not np.any(base[:, 0])
    J = np.stack(
        [
            (f[:, 1] - base[:, 1]) % p
            for f in (eq(U + s, Z, T), eq(U, Z + s, T), eq(U, Z, T + s))
        ],
        axis=1,
    )
    det = (J[0, 0] * J[1, 1] - J[0, 1] * J[1, 0]) % p
    assert np.all(det) and np.all(J[2, 2]) and not np.any(J[2, :2])
    di = inverse_batch(det, p)
    ei = inverse_batch(J[2, 2], p)
    for k in range(1, n + 1):
        x, y, h = eq(U, Z, T)[:, k]
        T[k] = -h * ei % p
        x = (x + J[0, 2] * T[k]) % p
        U[k] = (J[0, 1] * y - J[1, 1] * x) % p * di % p
        Z[k] = (J[1, 0] * x - J[0, 0] * y) % p * di % p
    assert not np.any(eq(U, Z, T))
    assert not np.any((T[1] + 1) % p)
    w = U + inverse(U, p) - 2 * I
    fac = mul(mul(I + mul(U, Z), I + mul(U, T)), I + u * s)
    fac = mul(fac, inverse(I + U, p))
    fac = fac * div(1 + u, 1 + u * z) % p
    return Z, T, w % p, logunit(fac, p)


def lowrows(tab, n, p):
    """Extract only the additional diagonal band as input to the inverse step."""
    diag = {}
    for b in range(2, n + 1):
        D = den(b, p)
        v = []
        N = tab[b]
        for i in range(b + needs(b)):
            t = (N[i] * pow(b, -1, p) - sum(x * y for x, y in zip(D[1:], v[::-1]))) % p
            v.append(t)
        diag[b] = np.array(v[b:], np.int64).reshape(-1, b - 1)
    return diag


def residual(b, j, q):
    if j == 0:
        return 0
    return difference_order(b - j, b, q)


def need(b, j):
    t = sum((len(cyclo(q)) - 1) * residual(b, j, q) for q in orders(b) if q >= 3)
    return max(0, t // 2 - (b - j) % 2)


def compress(t, n, p=65521):
    x = lowrows(t, n, p)
    return {
        (b, j): x[b][: need(b, j), j].tolist()
        for b in range(2, n + 1)
        for j in range(b - 1)
    }


def jet_matrix(b, q, r, p):
    """Map N_i to [t^k] (1-z^q)^e N(z)/(b D(z)), z=r(1+t)."""
    D = den(b, p)
    e = orders(b)[q]
    P = np.array(
        [[comb(i, k) * pow(r, i, p) % p for i in range(len(D))] for k in range(2 * e)],
        np.int64,
    )
    DD = P @ D % p
    assert not np.any(DD[:e]) and DD[e]
    U = [-comb(q, i + 1) % p for i in range(e)]
    J = np.array([1], np.int64)
    for _ in range(e):
        J = np.convolve(J, U)[:e] % p
    scalar = multiply(J, inverse(b * DD[e:] % p, p), p)
    M = P[:e].copy()
    for i in range(e):
        M[i] = sum(scalar[k] * P[i - k] for k in range(i + 1)) % p
    return M


def polytargets(b, cs, iw, p, g, cache, n):
    eq = {j: [] for j in range(b - 1)}
    for q, e in orders(b).items():
        if q <= 2:
            continue
        for k in range(1, q):
            if gcd(k, q) != 1:
                continue
            r = primitive(q, p, g, k)
            if (q, k) not in cache:
                cache[q, k] = [poles(q, r, c, p, n - 2 * q + 2) for c in cs]
            h = b - 2 * q + 2
            hi = iw @ np.array([P[h][0] for P in cache[q, k]], np.int64) % p
            lo = iw @ np.array([P[h][1] or 0 for P in cache[q, k]], np.int64) % p
            assert not np.any(hi[b - 1 :]) and not np.any(lo[b - 1 :])
            M = jet_matrix(b, q, r, p)
            delta = np.array([-comb(q, i) % p if i else 0 for i in range(e)], np.int64)
            polys = powers(delta, e - 1, p)
            for j in range(b - 1):
                length = e - residual(b, j, q)
                y = np.zeros(e, np.int64)
                y[0] = hi[j]
                if e > 1:
                    y[1] = lo[j]
                if length > 2 and 0 < j < q - 2 and j <= b - q:
                    first = frequency(q, j)
                    if first is not None and b >= first:
                        d = b - first
                        v = (r - 1) * pow(2 * (r + 1), -1, p) % p
                        W = weight(q, j, r, p, False)
                        k0 = first - 2 * q + 2
                        y[k0] = pow(v, 2 * j, p) * W * droplet(q, d, 0)[-1] % p
                        if k0 + 1 < length:
                            assert d % 2 and (d < q or q % 2 == 0)
                            y[k0 + 1] = (
                                pow(v, 2 * j, p) * gap_weight(q, j, d, r, p)
                                + 2
                                * j
                                * pow(v, 2 * j - 1, p)
                                * W
                                * droplet(q, d - 1, 0)[-1]
                            ) % p
                # Mandated extra zeros follow from the support/selection rules.
                targets = y @ polys % p
                eq[j].extend(zip(M[:length], targets[:length]))
    alt = np.array([(-1) ** i for i in range(len(den(b, p)))], np.int64)
    for j in range(b - 1):
        if (b - j) % 2:
            eq[j].append((alt, 0))
    return eq


def complete(b, n, p, g, diag, prefix, D, Q, cs, iw, cache):
    d = len(D) - 1
    problems = polytargets(b, cs, iw, p, g, cache, n)
    coeff = np.zeros_like(Q)
    for j in range(b - 1):
        m = b + need(b, j)
        assert len(diag[b, j]) == m - b
        f = np.zeros(m, np.int64)
        for a in range(2, b):
            f[a] = prefix[a][b, j]
        f[b:] = diag[b, j]
        col = coeff[:, j]
        col[:m] = b * np.convolve(f, D)[:m] % p
        col[::-1][:m] = (col[:m] - Q[:m, j]) % p
        if problems[j]:
            A, B = map(np.asarray, zip(*problems[j]))
            if d + 1 > 2 * m:
                col[m : d + 1 - m] = linear(
                    A[:, m : d + 1 - m], ((B - A @ col) % p)[:, None], p
                )[:, 0]
            assert not np.any((A @ col - B) % p), (b, j)
        else:
            assert d + 1 <= 2 * m
    assert not np.any((coeff - coeff[::-1] - Q) % p)
    return coeff


def linear(A, B, p):
    if A.shape[1] == 0:
        assert not np.any(B)
        return B[:0]
    n = A.shape[1]
    R = np.column_stack([A, B]) % p
    for k in range(n):
        h = k + np.nonzero(R[k:, k])[0][0]
        R[[k, h]] = R[[h, k]]
        R[k] = R[k] * pow(int(R[k, k]), -1, p) % p
        mask = R[:, k].copy()
        mask[k] = 0
        R = (R - mask[:, None] * R[k]) % p
    assert not np.any(R[n:]), "overdetermined polar conditions"
    return R[:n, n:]


def reconstruct(diag, n, p=65521, g=17, report=False):
    # The reconstruction reads only diag[b,j], the additional Taylor data.
    from axis_poles import value

    if not 2 <= n <= 12 or p != 65521:
        raise ValueError("tested for n=2..12, p=65521")
    us = [i * i for i in range(2, n + 1)]
    cs = [(i * i - 1) * pow(i, -1, p) % p for i in range(2, n + 1)]
    ws = [c * c % p for c in cs]
    zs = []
    for x in range(2, p):
        if (
            all((1 + u * x) % p and (u + x) % p for u in us)
            and value(den(n, p), x, p) != 0
        ):
            zs.append(x)
            if len(zs) == len(den(n, p)):
                break
    Z, T, W, L = invmap(zs, us, n, p)
    vz, iz = vandermonde(zs, p)
    vw, iw = vandermonde(ws, p)
    zp = powers(Z, len(zs) - 1, p)
    wp = powers(W, n - 2, p)
    tp = powers(T, n, p)
    tab = {}
    prefix = {}
    cache = {}
    for b in range(2, n + 1):
        D = den(b, p)
        d = len(D) - 1
        q = (
            iz
            @ (b * (-1) ** b * L[b] % p * ((vz[:, : d + 1] @ D) % p)[:, None] % p)
            % p
        )
        assert not np.any(q[d + 1 :])
        q = q[: d + 1]
        assert not np.any((q + q[::-1]) % p), ("inversion", b)
        coeff = complete(b, n, p, g, diag, prefix, D, q @ iw.T % p, cs, iw, cache)
        N = coeff
        assert not np.any(coeff[:, b - 1 :])
        tab[b] = coeff[:, : b - 1].copy()
        if report:
            print(
                "rebuilt",
                b,
                "additional data",
                sum(need(b, k) for k in range(b - 1)),
                flush=True,
            )
        ls = []
        for i in range(n + 1):
            t = (N[i] * pow(b, -1, p) if i <= d else 0) - sum(
                x * y for x, y in zip(D[1:], ls[::-1])
            )
            ls.append(t % p)
        prefix[b] = np.array(ls)
        # Update the transformed lower-order terms for the next row.
        if b == n:
            break
        H = np.zeros_like(L)
        for i in range(b - 1):
            H += multiply(np.tensordot(coeff[:, i], zp[: d + 1], axes=1) % p, wp[i], p)
        Q = np.tensordot(D, zp[: d + 1], axes=1) % p
        G = multiply(H % p, inverse(Q, p), p) * pow(b, -1, p) % p
        L = (L - multiply(G, tp[b], p)) % p
    return tab


def rectangles(n, p=65521, report=False):
    """Independent sources from open rectangles. No rational rows as input."""
    if not 2 <= n <= 12 or p != 65521:
        raise ValueError("rectangles tested for n=2..12, p=65521")
    ms = max(b + need(b, j) for b in range(2, n + 1) for j in range(b - 1))
    sel = {(b, j): need(b, j) for b in range(2, n + 1) for j in range(b - 1)}
    if not any(sel.values()):
        return {a: [] for a in sel}
    cs = list(range(n - 1))
    ws = [i * i for i in cs]
    _, iw = vandermonde(ws, p)

    def logrow(P):
        # [s^b] log P, using the s derivative.
        Q = np.zeros_like(P)
        for b in range(1, n + 1):
            Q[b] = (
                b * P[b] - sum(np.convolve(P[b - k], Q[k])[:ms] for k in range(1, b))
            ) % p
        for b in range(1, n + 1):
            Q[b] = Q[b] * pow(b, -1, p) % p
        return Q

    def run(m, c):
        size = 1 << m
        pole = np.array([i.bit_count() for i in range(size)])
        v = np.zeros((size, n + 1, ms), np.int64)
        v[0, 0, 0] = 1
        prev = None
        groups = [np.nonzero(pole == k)[0] for k in range(m + 1)]
        for l in range(1, ms + 1):
            # At most six gates before reduction, p*122^6 < 2^60.
            for i in range(m - 1):
                h = 1 << i
                T = v.reshape(-1, 4, h, n + 1, ms)
                # Copy only the inputs needed after updating the other bits.
                X, Y, Z, U = (T[:, k, :, :-1] for k in range(4))
                A, B, C, D = (T[:, k, :, 1:] for k in range(4))
                last = X + c * (Y + Z + c * U)
                mid = Y + c * U
                A += U
                B += Z + c * U
                C += mid
                D += last
                if i == 5 or i == m - 2:
                    v %= p
            if l >= ms - 1:
                cur = logrow(v[0])
                if prev is not None:
                    return (cur - prev) % p
                prev = cur
            if l < ms:
                for k in range(1, m + 1):
                    ix = groups[k]
                    v[ix, :, k:] = v[ix, :, : ms - k]
                    v[ix, :, :k] = 0
        raise ArithmeticError()

    vals = []
    for c in cs:
        f = (run(n, c) - run(n - 1, c)) % p
        vals.append(f)
        if report:
            print("rectangles c", c, "height", n, "width", ms, flush=True)
    raw = np.tensordot(iw, np.array(vals), axes=1) % p
    for b in range(2, n + 1):
        assert not np.any(raw[b - 1 :, b]), b
        assert np.array_equal(raw[:, b, : n + 1], raw[:, : n + 1, b])
    return {(b, j): raw[j, b, b : b + t].tolist() for (b, j), t in sel.items()}


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser()
    cli.add_argument("--n", type=int, default=12)
    cli.add_argument("--from-table", action="store_true")
    args = cli.parse_args()
    n = args.n
    if args.from_table:
        data = compress(read_polar(), n)
    else:
        data = rectangles(n, report=True)
    print("additional scalars", sum(map(len, data.values())))
    ans = reconstruct(data, n, report=True)
    ref = read_polar()
    assert data == compress(ref, n)
    for b in range(2, n + 1):
        assert np.array_equal(ans[b], ref[b]), b
    print(
        "all reconstructed numerator entries match", sum(a.size for a in ans.values())
    )

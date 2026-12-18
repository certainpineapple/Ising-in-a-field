"""Numerical tests only. n is the circumference, the other axis is infinite."""

import math
import numpy as np


def spectrum(n, K, H):
    """Normalized symmetric transfer matrix. No 2**n by 2**n matrix is stored."""
    size = 1 << n
    ones = np.array([i.bit_count() for i in range(size)])
    broken = np.array(
        [(i ^ (i >> 1 | (i & 1) << (n - 1))).bit_count() for i in range(size)]
    )
    root = np.exp(-K * broken - H * ones)
    q = math.exp(-2 * K)

    def apply(x):
        y = root * x
        for i in range(n):
            blocks = y.reshape(-1, 2, 1 << i)
            u, v = blocks[:, 0, :], blocks[:, 1, :]
            u[:], v[:] = u + q * v, v + q * u
        return root * y

    def norm(x):
        return np.sqrt(np.sum(x * x))

    v = root / norm(root)
    for _ in range(1000):
        w = apply(v)
        lam = norm(w)
        w /= lam
        if norm(w - v) < 2e-15:
            v = w
            break
        v = w
    else:
        raise ArithmeticError("Perron iteration did not converge")
    m = 1 - 2 * np.sum(ones * v * v) / n
    # Longitudinal mass seen by the translation-invariant row spin sum.
    f = (ones - n * (1 - m) / 2) * v
    f /= norm(f)
    last = 0.0
    for _ in range(1000):
        y = apply(f)
        y -= np.sum(y * v) * v
        trial = norm(y)
        if abs(trial - last) < 1e-14 * trial:
            break
        f = y / trial
        last = trial
    else:
        raise ArithmeticError("spin-mode power iteration did not converge")
    return 2 * K + H + math.log(lam) / n, m, math.log(lam / trial)


def compare(K, H, stop=13):
    vals = {n: spectrum(n, K, H) for n in range(3, stop + 1)}
    print("K,H", K, H)
    print("width   pressure      magnetization   spin mass    3-width mass   response")
    for j in range(3, stop - 1):
        p, m, t = vals[j]
        a, b, _ = vals[j + 1]
        c = vals[j + 2][0]
        ratio = -math.log((a - c) / (p - a))
        response = (b - m) / (j * (p - a))
        print(
            f"{j:3d}  {p:.11f}   {m:.10f}    {t:.8f}    {ratio:.8f}    {response:.7f}"
        )
    print("last cylinder", vals[stop])


if __name__ == "__main__":
    compare(math.log(2) / 2, math.log(2) / 2, 14)
    compare(math.asinh(1) / 2, 0.06, 17)

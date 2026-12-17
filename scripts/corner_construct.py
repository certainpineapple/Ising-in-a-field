"""Construct a local trial from the center of an odd strip.
The construction uses float64. The final lower bound is checked separately.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
import numpy as np
from corner_cb import lower
from corner_doubling import row, floats, square_core
from corner_magnetic import from_upper_pressure
from intervals import decimal


def mpo_sweep(A, rank):
    B = [a.copy() for a in A]
    for i in range(len(B) - 1, 0, -1):
        n, _, d, r = B[i].shape
        Q, R = np.linalg.qr(B[i].reshape(n, 2 * d * r).T, mode="reduced")
        B[i] = Q.T.reshape(-1, 2, d, r)
        B[i - 1] = B[i - 1] @ R.T
    for i in range(len(B) - 1):
        l, _, d, r = B[i].shape
        U, s, Vt = np.linalg.svd(B[i].reshape(l * 2 * d, r), full_matrices=False)
        k = min(rank, len(s))
        B[i] = U[:, :k].reshape(l, 2, d, k)
        nxt = B[i + 1]
        B[i + 1] = ((s[:k, None] * Vt[:k]) @ nxt.reshape(r, -1)).reshape(
            k, 2, d, nxt.shape[3]
        )
    B[-1] /= np.linalg.norm(B[-1])
    return B


def backward(L, a, t, b=None):
    # Environment on a's right contracts toward its left.
    new = np.zeros((a.shape[0], t.shape[0], a.shape[0]))
    for j in [b] if b is not None else range(a.shape[2]):
        for z in range(t.shape[3]):
            for p in range(2):
                M = a[:, p, j, :] @ L[:, z, :]
                for q in range(2):
                    V = M @ a[:, q, j, :].T
                    new += V[:, None, :] * t[None, :, p, q, z, None]
    return new


def forward(L, a, t, b):
    return backward(L, a.transpose(3, 1, 2, 0), t.transpose(3, 1, 2, 0), b)


def column(Y, T):
    identity = np.eye(2)[None, :, :, None]
    right = [(np.ones((1, 1, 1)), np.ones((1, 1, 1)))]
    for a, t in zip(reversed(Y), reversed(T)):
        u, v = right[-1]
        right.append((backward(u, a, t), backward(v, a, identity)))
    score = float(right[-1][0].item() / right[-1][1].item())
    y, w = np.ones((1, 1, 1)), np.ones((1, 1, 1))
    out = []
    for i, (a, t) in enumerate(zip(Y, T)):
        u, v = right[-2 - i]
        trials = []
        for b in range(2):
            h = forward(y, a, t, b)
            n = forward(w, a, identity, b)
            z = (v * n).sum()
            if z > 0:
                trials.append(((u * h).sum() / z, b, h, n))
        val, b, y, w = max(trials, key=lambda x: x[0])
        out.append(a[:, :, b : b + 1, :])
        # Only ratios matter.
        f = np.linalg.norm(w)
        y /= f
        w /= f
    return out, score, float(val)


def center_core(A):
    u = len(A) // 2
    B = [a[:, :, 0, :] for a in A]
    for i in range(u):
        z = B[i].reshape(-1, B[i].shape[-1])
        R = np.linalg.qr(z, mode="r")
        t = B[i + 1]
        B[i + 1] = (R @ t.reshape(t.shape[0], -1)).reshape(R.shape[0], 2, -1)
    for i in range(len(A) - 1, u, -1):
        z = B[i].reshape(B[i].shape[0], -1)
        B[i - 1] = B[i - 1] @ np.linalg.qr(z.T, mode="r").T
    return B[u] / np.linalg.norm(B[u])


def two_cut(C, D):
    l, _, r = C.shape
    U = np.linalg.svd(C.reshape(l, -1), full_matrices=False)[0][:, :D]
    Vt = np.linalg.svd(C.reshape(-1, r), full_matrices=False)[2][:D, :]
    center = U.conj().T @ C.transpose(1, 0, 2) @ Vt.conj().T
    return center.transpose(1, 0, 2) / np.linalg.norm(center)


def balanced_center(C):
    l, _, r = C.shape
    U, S, _ = np.linalg.svd(C.reshape(l, -1), full_matrices=False)
    _, T, Vt = np.linalg.svd(C.reshape(-1, r), full_matrices=False)
    L, R = S > 0, T > 0
    return (U[:, L].conj().T @ C.transpose(1, 0, 2) @ Vt[R].conj().T) / np.sqrt(
        S[L, None] * T[None, R]
    )


def construct(L, q, r, x, D, steps, mid):
    if L < 3 or L % 2 != 1 or D < 1 or steps < 0 or mid < 1:
        raise ValueError("parameters")
    T = floats(row(L, q, r, x))
    Y = T
    for _ in range(steps):
        Y = mpo_sweep([square_core(a) for a in Y], mid)
    out, before, after = column(Y, T)
    C = two_cut(center_core(out), D)
    A = balanced_center(C)
    return A, before, after


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("--width", type=int, default=47)
    ap.add_argument("--rank", type=int, default=6)
    ap.add_argument("--mid", type=int, default=8)
    ap.add_argument("--steps", type=int, default=5)
    opt = ap.parse_args()
    q, r, x = F(3, 5), F(4, 5), F(9, 10)
    A, u, v = construct(opt.width, q, r, x, opt.rank, opt.steps, opt.mid)
    if A.shape[1] != A.shape[2]:
        d = max(A.shape[1:])
        A = np.pad(A, [(0, 0), (0, d - A.shape[1]), (0, d - A.shape[2])])
    proof = {}
    p, _ = lower(A, q, r, x, witness=proof)
    import json
    from pathlib import Path

    report = Path(__file__).resolve().parents[1] / "output/checks/transfer.json"
    upper = json.loads(report.read_text(encoding="utf8"))[6]["p"]["upper"]
    lo, hi = from_upper_pressure(proof, F(upper))
    print("conditional mean before and after", u, v)
    print("p >=", decimal(p, 27, False))
    print(
        "M with case 7 strip upper bound", decimal(lo, 16, False), decimal(hi, 16, True)
    )

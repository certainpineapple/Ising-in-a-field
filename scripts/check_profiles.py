"""Compare short-strip bounds with independent two-trace computations."""

from fractions import Fraction as F
from pair_bounds import certificate
from five_tori import bounds
from square_profiles import experiment
from boundary_profiles import physical, Strips, Selection


def width(t, key):
    lo, hi = t[key]
    return hi - lo


def main():
    q = F(1, 2)
    for X, r, d, calls, cp, cm in [
        (F(1, 12), 6, 2600, 299, 7900, 226),
        (F(1, 3), 5, 650, 253, 36, F(49, 10)),
    ]:
        sx = experiment(
            8,
            2,
            1,
            q,
            X,
            9,
            F(1, 10 ** (9 if r == 6 else 5)),
            r,
            F(1, d),
            bits=140,
            tilted=True,
            seed=1,
        )
        assert sx["calls"] == calls and sx["done"] and sx["max_width"] == 5
        small = certificate(5, q, X, bits=150)
        big = certificate(8, q, X, bits=150)
        for key, minimum in [("p", cp), ("M", cm)]:
            lo, hi = sx[key]
            assert lo <= big[key][0] <= big[key][1] <= hi
            ratio = width(small, key) / width(sx, key)
            print(
                X,
                key,
                float(width(small, key)),
                float(width(sx, key)),
                float(ratio),
                flush=True,
            )
            assert ratio > minimum
    X = F(1, 12)
    sel = Selection(Strips(9, q, X), 3, 1)
    assert sel.select(F(1, 10**7), 10)
    assert sel.rows == [0, 1, 2, 4, 8, 16, 32, 64, 128, 257]
    print("Linear bound", float(width(physical(sel, bits=120), "p")), flush=True)
    ref = certificate(10, q, X, bits=175)
    t = bounds(5, q, X, bits=175)
    dp = ref["p"][0] - t["J"][1], ref["p"][1] - t["J"][0]
    dm = t["J_H"][0] - ref["M"][1], t["J_H"][1] - ref["M"][0]
    for ends, a, b in [
        (dp, "1.97331783e-25", "1.97331798e-25"),
        (dm, "6.2886456e-24", "6.2886494e-24"),
    ]:
        print(*map(float, ends))
        assert F(a) <= ends[0] <= ends[1] <= F(b)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

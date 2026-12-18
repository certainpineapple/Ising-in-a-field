"""Replay all table entries, a rejected case, and the two polynomial identities."""

from positive_pressure import F, certificate, kernel, check, christoffel, schedule


def run():
    for L in (1, 3, 10):
        for d in range(6):
            k = kernel(L, d)
            assert sum(k) == d + 1
            for R in (F(1, 3), F(13, 15)):
                f = christoffel(L, d, R)
                assert sum(f) == 1
                integrals = [
                    sum(c * R ** (L + i + j) / (L + i + j) for i, c in enumerate(f))
                    for j in range(d + 1)
                ]
                assert len(set(integrals)) == 1 and integrals[0] > 0
    q = F(1, 2)
    for l, d, n, x, pp, mm in [
        (3, 1, 18, "1/12", "2.78e-18", "3.20e-15"),
        (3, 2, 24, "1/12", "1.60e-25", "4.59e-22"),
        (3, 2, 24, "1/3", "2.76e-16", "7.99e-13"),
        (5, 1, 24, "1/2", "2.02e-12", "4.65e-9"),
        (5, 1, 24, "2/3", "1.18e-9", "2.07e-6"),
        (5, 1, 24, "9/10", "5.62e-4", "0.318"),
    ]:
        a = certificate(l, d, n, q, F(x))
        check(a, q * q, F(x))
        print(
            l,
            d,
            n,
            x,
            *[float(a[v].h - a[v].l) for v in ("p", "M")],
            float(a["r"]),
            float(a["alpha"]),
            float(a["crude"]),
            flush=True,
        )
        for v, u in [("p", pp), ("M", mm)]:
            assert 0 < a[v].h - a[v].l <= F(u)
    assert a["r"] < F("0.520") and a["alpha"] < F("0.429") and a["crude"] > 1
    try:
        certificate(5, 1, 24, q, F(99, 100))
    except ValueError as exc:
        print("Expected failure", exc)
        assert "positivity test" in str(exc) or "no bound" in str(exc)
    else:
        raise AssertionError("expected rejection")
    assert all(schedule(F(1, 3), 200, nu)[3] for nu in (1, 2))
    b = certificate(4, 1, 13, q, F(1, 12), nu=1)
    check(b, q * q, F(1, 12))
    assert (-b["M"]).l == certificate(4, 1, 13, q, F(1, 12), nu=1, negative=True)["M"].l
    print("All quadratic checks passed.")


if __name__ == "__main__":
    run()

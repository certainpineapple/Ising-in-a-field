"""Local half-plane and infinite line checks."""

from fractions import Fraction as F
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from corner_poles import evaluate, reduce_fraction
from box_strips import strip
from family_closed import direction, thermal, check
from centered_paths import centered, paths, split, shift
from pair_front import front
from second_layer import P as PRIME, labels, two_layers
from layer_engine import prepare, solve, saturation
from line_layers import line_pressure
from local_layers import P, local, local_pressure

ROOT = Path(__file__).resolve().parents[1] / "data"
ROWS = json.loads((ROOT / "pressure46.json").read_text("utf8"))["rows"]


def reference(N, Y, p=P):
    return [evaluate(row, reduce_fraction(Y, p), p) for row in ROWS[: N + 1]]


class LocalChecks(unittest.TestCase):
    def test_circle(self):
        for N, n, Y in (
            (3, 11, F(1, 4)),
            (4, 13, F(1, 2)),
            (5, 17, F(1, 4)),
            (5, 19, F(7, 11)),
            (6, 29, F(2, 3)),
        ):
            v, stats = local_pressure(N, Y, n)
            self.assertEqual(v, reference(N, Y))
            self.assertEqual(stats["max_surplus"], N - 3)

    def test_circle_thresholds(self):
        for N, n in [(5, 13), (4, 15), (6, 23)]:
            with self.assertRaises(ValueError):
                local_pressure(N, F(1, 4), n)

    def test_half_plane_truncation(self):
        y = reduce_fraction(F(3, 5), P)
        for I in [(0,), (0, 1), (0, 2), (0, 3)]:
            A = local(I, None, y, 2, 5, P)
            B = local(I, None, y, 3, 5, P)
            for j, row in enumerate(A):
                self.assertEqual({h * 2: v for h, v in row.items()}, B[j])
            # No interaction with a nonparent in either of the first two singleton terms.
            if I == (0,):
                for row in A[:2]:
                    self.assertTrue(all((x & ~((1 << 3) | (1 << 4))) == 0 for x in row))

    def test_interval_length(self):
        for N, Y in ((3, F(1, 2)), (4, F(2, 3)), (5, F(4, 7)), (6, F(1, 4))):
            v, t = line_pressure(N, Y, check=True, tight=True)
            u, s = line_pressure(N, Y, slack=1, check=True)
            self.assertEqual(v, reference(N, Y))
            self.assertEqual(v, u)
            self.assertEqual(t["traces"], s["traces"])
            self.assertEqual(t["s"], s["s"])

    def test_input_range(self):
        N = 6

        def observed_column(I, n, y, k, L, p):
            self.assertIsNone(n)
            self.assertLessEqual(k, N - 3)
            self.assertLessEqual(k + len(I), N - 1)
            return local(I, n, y, k, L, p)

        with (
            patch("line_layers.local", side_effect=observed_column),
            patch("line_layers.strip", wraps=strip) as short,
        ):
            v, t = line_pressure(N, F(1, 4), check=True)
            self.assertEqual(
                {c.args[:2] for c in short.call_args_list}, {(1, 1), (2, 0)}
            )
            self.assertEqual(v, reference(N, F(1, 4)))
            self.assertEqual(t["columns"], 163)

    def test_singleton_cancellation_against_cylinders(self):
        N, Y = 6, F(1, 2)
        _, data = line_pressure(N, Y, tight=True)
        seq = data["s"]
        K = {h: j for i, j in seq.items() for h in (-i, 1 + i)}
        x = reference(N, Y)
        for h in (0, 1):
            full = strip(2 - h, h, Y, N)
            for d in range(1, N):
                pairs = sum(
                    k[j] * K[h - i][d - j]
                    for i, k in K.items()
                    if h - i in K
                    for j in range(1, d)
                )
                z = (data["traces"][2, h][d] + pairs) % P
                self.assertEqual(
                    z, 2 * (reduce_fraction(full[d], P) - x[d] * pow(d, -1, P)) % P
                )

    def test_noninteracting_endpoint(self):
        # Column weights at Y=1 do not depend on the old configuration.
        for I in [(0,), (0, 2)]:
            A = local(I, None, 1, 2, 5, P)
            self.assertTrue(all(not set(row).difference({0}) for row in A))


def expansion(D, Y):
    if type(D) is not int or D < 1:
        raise ValueError("positive integer degree")
    m = D // 2 + 1
    plane = strip(m, m, Y, D)
    # log Phi at activity degree i, full Laurent support before cancellation
    terms = [[] for _ in range(D + 1)]
    for a in range(-D, D + 1):
        for b in range(abs(a) - D, D - abs(a) + 1):
            size = abs(a) + abs(b)
            if not size:
                continue
            s, t = sorted((abs(a), abs(b)), reverse=True)
            press = strip(s, t, Y, D)
            for i in range(1, D + 1):
                c = plane[i] - press[i]
                if c:
                    assert i >= size
                    terms[i].append((a, b, i * c))
    phi = [{(0, 0): F(1)}]
    for k in range(1, D + 1):
        out = {}
        for i in range(1, k + 1):
            for a, b, c in terms[i]:
                for (x, y), v in phi[k - i].items():
                    key = (a + x, b + y)
                    out[key] = out.get(key, 0) + c * v
        phi.append({key: t / k for key, t in out.items() if t})
    return phi


class ProjectionTests(unittest.TestCase):
    def test_labels(self):
        for n in [7, 11, 13, 41, 85]:
            a = labels(n)
            self.assertEqual(len(set(a)), len(a))
            self.assertTrue(all(t[0] == 0 and list(t) == sorted(t) for t in a))
        for n in [3, 6, 9, 12]:
            with self.assertRaises(ValueError):
                labels(n)

    def test_small_cylinders(self):
        y = F(1, 4)
        q = expansion(8, y)
        for d in range(1, 5):
            for i in range(d + 1):
                v = (i, d - i)
                self.assertEqual(front(*v, y), q[2 * d - 1].get(v, 0))
                self.assertEqual(direction(1, *v, y), q[2 * d].get(v, 0))

    def test_projection_at_other_period(self):
        y = F(2, 3)
        for n, prime in [(31, PRIME), (41, PRIME), (23, 47)]:
            data = two_layers(4, reduce_fraction(y, prime), n, prime)
            for (i, j), (a, b) in data.items():
                self.assertEqual(a, reduce_fraction(front(i, j, y), prime))
                self.assertEqual(b, reduce_fraction(direction(1, i, j, y), prime))

    def test_held_out_lengths(self):
        p = 13701097
        table = two_layers(32, 2, n=137, p=p)
        total = 0
        for (i, j), (a, b) in table.items():
            if i + j < 20:
                continue
            total += 1
            self.assertEqual(
                b,
                reduce_fraction(
                    sum(t * 2**a for a, t in enumerate(thermal(1, i + j, j - i)))
                    * 2 ** (2 * (i + j) - 3)
                    * (-1),
                    p,
                ),
            )
        self.assertEqual(total, 351)

    def test_green(self):
        for N in (1, 3, 11):
            n = 2 * N + 1
            for w, z in [(F(7, 9), F(1, 4)), (F(-1, 2), F(1, 7))]:
                at = 1 / (z + 1 / z + 3)
                delta = at * (1 / z - z)
                R = (w - z) / (z * (1 - w * z))

                def G(i, j):
                    return (
                        z ** abs(i - j)
                        + R * z ** (i + j)
                        + z ** (n - i - j)
                        + R * z ** (n - abs(i - j))
                    ) / (delta * (1 - R * z**n))

                for i in range(1, N + 1):
                    for j in range(1, N + 1):
                        L = at * (
                            (z + 1 / z - (i == 1) * w - (i == N)) * G(i, j)
                            - (i > 1) * G(i - 1, j)
                            - (i < N) * G(i + 1, j)
                        )
                        self.assertEqual(L, int(i == j))


class CenteredTests(unittest.TestCase):
    def test_separated(self):
        p = 1000000007
        col = centered(5, p)
        for I, J in [((0,), (6,)), ((0, 1), (6,)), ((0,), (5, 6))]:
            for b in range(4):
                z = {}
                for q in range(b + 1):
                    for A, v in col(I, q).items():
                        for B, w in col(J, b - q).items():
                            self.assertTrue(A and B and A[-1] < B[0])
                            z[A + B] = (z.get(A + B, 0) + v * w) % p
                self.assertEqual(col(I + J, b), {k: v for k, v in z.items() if v})
                self.assertEqual(
                    col(shift(I, -3), b),
                    {shift(k, -3): v for k, v in col(I, b).items()},
                )

    def test_contact(self):
        p = 1000000007
        R = paths(3, 5, p, extra=2)
        for u in [2, 3, 7]:
            L, V = split(R, 3, u, p)
            self.assertTrue(all(abs(b) <= q + 1 for q, l, b in L))
            for q, l, h, k in V:
                self.assertLessEqual(h + k, q + l + int(h * k != 0))

    def test_raw_pressure(self):
        y = F(1, 4)
        phi = expansion(9, y)
        for d in range(1, 5):
            for h in range(d + 1):
                self.assertEqual(
                    direction(2, d - h, h, y), phi[2 * d + 1].get((d - h, h), 0)
                )

    def test_coefficients(self):
        res = check(json.loads((ROOT / "family32.json").read_text("utf8")))
        self.assertEqual([v for k, v in res], [285, 259, 208, 133, 35])

    def test_other_prime(self):
        p = 1000000007
        Y = F(2, 3)
        y = reduce_fraction(Y, p)
        data = prepare(2, y, p)
        self.assertGreater(saturation(data[0], 2, y, p), 0)
        for u in (19, 29, 43):
            T = solve(2, 32, y, u, data, p)
            for d in (23, 26, 31, 32):
                self.assertEqual(
                    T[2][d],
                    sum(
                        reduce_fraction(direction(2, d - i, i, Y), p)
                        * pow(u, 2 * i - d, p)
                        for i in range(d + 1)
                    )
                    % p,
                )


if __name__ == "__main__":
    unittest.main()

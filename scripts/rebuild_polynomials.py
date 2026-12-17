"""Rebuild Ising polynomials by modular evaluation of product columns.

No pressure or inverse polynomial table is read until verification.
Use --cache DIR to retain intermediate jobs for long runs. Start with
an empty directory or omit --cache for an independent replay.
"""

from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as F
import hashlib
import json
from math import isqrt, prod
from pathlib import Path
from corner_words import Words, primes

ROOT = Path(__file__).resolve().parents[1]


def degree(n):
    if n < 1:
        raise ValueError("positive degree required")
    return n - (1 + isqrt(4 * n - 5) if n > 1 else 0)


def cap(n):
    return (2 * n + 1) * 2 ** (6 * n + 1)


def sample(job):
    """Compute logarithmic derivatives at a single coupling in a prime field."""
    n, p, i = job
    k = 1 + n // 4
    pair = Words(F(1, i), k, p)
    d, hist = pair.solve()
    return {
        "order": n,
        "prime": p,
        "denominator": i,
        "values": d[: n + 1],
        "dimensions": list(map(len, hist)),
    }


def to_inverse(d, i, p):
    """Given d_j = j [x^j] log J, evaluate the inverse polynomials."""
    y = pow(i * i, -1, p)
    factor = pow(y * (1 - y), -1, p)
    result = [0]
    for n in range(1, len(d)):
        m = 2 * n - 1
        power = [1]
        for j in range(1, n + 1):
            c = m * sum(d[l] * power[j - l] for l in range(1, j + 1))
            power.append(c * pow(j, -1, p) % p)
        result.append((power[-2] - power[-1]) * pow(m, -1, p) * pow(factor, n, p) % p)
    return result


def multiply_linear(poly, v, scale, mod):
    out = [0] * (len(poly) + 1)
    for j, c in enumerate(poly):
        out[j] -= v * c * scale
        out[j + 1] += c * scale
    return [z % mod for z in out] if mod else out


def interpolate(xs, ys, p=None):
    """Newton interpolation. In integer mode require integral divided differences."""
    if len(xs) != len(ys) or not xs:
        raise ValueError("node list")
    vals = list(ys)
    out = [0] * len(xs)
    basis = [1]
    for k, x in enumerate(xs):
        for j, b in enumerate(basis):
            out[j] += b * vals[0]
        if k + 1 == len(xs):
            break
        basis = multiply_linear(basis, x, 1, p)
        dif = []
        for j, (a, b) in enumerate(zip(vals, vals[1:])):
            den = xs[j + k + 1] - xs[j]
            if p:
                dif.append((b - a) * pow(den, -1, p) % p)
            else:
                r, rem = divmod(b - a, den)
                if rem:
                    raise ArithmeticError("nonintegral Newton coefficient")
                dif.append(r)
        vals = dif
    return [v % p for v in out] if p else out


def fields(n):
    M = 1
    used = []
    for p in primes(max((degree(n) + 3) ** 2, 4 * (1 + n // 4), 2 * n + 1)):
        used.append(p)
        if M > 2 * cap(n):
            return used
        M *= p
    raise ArithmeticError("no further machine primes")


def denominators(n):
    return list(range(2, 3 + max(degree(i) for i in range(1, n + 1))))


def check_job(job, r):
    n, p, i = job
    if (r["order"], r["prime"], r["denominator"]) != job:
        raise ValueError("job mismatch")
    if len(r["values"]) != n + 1 or any(
        type(a) != int or not 0 <= a < p for a in r["values"]
    ):
        raise ValueError("bad residue")
    if r["values"][0] != 0 or r["values"][1] != pow(i, -4, p):
        raise ArithmeticError("initial terms")
    if len(r["dimensions"]) != 2 * (1 + n // 4) or min(r["dimensions"]) < 1:
        raise ValueError("dimensions")


def generate_jobs(n, workers, cache=None):
    jobs = [(n, p, i) for p in fields(n) for i in denominators(n)]
    if cache:
        cache.mkdir(exist_ok=True, parents=True)

    def target(j):
        return cache / ("sample-%d-%d-%d.json" % j)

    results = {}
    todo = []
    for job in jobs:
        if cache and target(job).exists():
            obj = json.loads(target(job).read_text(encoding="utf-8"))
            check_job(job, obj)
            results[job] = obj
        else:
            todo.append(job)
    print(
        "evaluations", len(jobs), "cached", len(results), "workers", workers, flush=True
    )
    if todo:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            tasks = {pool.submit(sample, job): job for job in todo}
            for task in as_completed(tasks):
                job = tasks[task]
                r = task.result()
                check_job(job, r)
                results[job] = r
                if cache:
                    path = target(job)
                    temp = path.with_suffix(".tmp")
                    temp.write_text(
                        json.dumps(r) + "\n", encoding="utf-8", newline="\n"
                    )
                    temp.replace(path)
                if len(results) % 10 == 0 or len(results) == len(jobs):
                    print("computed", len(results), "/", len(jobs), flush=True)
    return [results[j] for j in jobs]


def reconstruct(n, results):
    ds = denominators(n)
    ps = fields(n)
    if len(results) != len(ds) * len(ps):
        raise ValueError("unexpected result count")
    rows = [[0]] + [[0] * (degree(t) + 1) for t in range(1, n + 1)]
    M = 1
    for j, p in enumerate(ps):
        samples = results[j * len(ds) : (j + 1) * len(ds)]
        vals = []
        for i, r in zip(ds, samples, strict=True):
            check_job((n, p, i), r)
            vals.append(to_inverse(r["values"], i, p))
        xs = [i * i - 1 for i in ds]
        for idx, row in enumerate(rows[1:], 1):
            coeff = interpolate(xs, [v[idx] for v in vals], p)
            if any(coeff[len(row) :]):
                raise ArithmeticError(("degree", idx, p))
            for l, a in enumerate(row):
                if j == len(ps) - 1:
                    if (a - coeff[l]) % p:
                        raise ArithmeticError(("extra prime", idx, l, p))
                    continue
                x = a + M * ((coeff[l] - a) * pow(M, -1, p) % p)
                row[l] = x - p * M if 2 * x > p * M else x
        if j < len(ps) - 1:
            M *= p
    if M <= 2 * cap(n):
        raise ArithmeticError("insufficient range")
    for i, row in enumerate(rows[1:], 1):
        if any(abs(y) > cap(i) for y in row):
            raise ArithmeticError("coefficient bound")
        while row and row[-1] == 0:
            row.pop()
    return rows


def pressure_sample(B, Y):
    """Invert the state equation using F=1/J at a fixed integer Y."""
    n = len(B) - 1
    powers = [[1] for _ in range(n + 1)]
    D = [0] + [
        sum(a * Y ** (j - i) * (1 - Y) ** (j + i) for i, a in enumerate(row))
        for j, row in enumerate(B[1:], 1)
    ]
    f = [1]
    d = [0]
    for j in range(1, n + 1):
        a = sum(D[i] * powers[i][j - i] for i in range(1, j + 1)) - f[j - 1]
        f.append(a)
        d.append(-j * a - sum(d[i] * f[j - i] for i in range(1, j)))
        for i in range(1, n - j + 1):
            v = -2 * i * sum(d[l] * powers[i][j - l] for l in range(1, j + 1))
            c, rem = divmod(v, j)
            if rem:
                raise ArithmeticError("integer power")
            powers[i].append(c)
    return d


def pressure(B):
    n = len(B) - 1
    xs = list(range(-n, n + 1))
    values = [pressure_sample(B, y) for y in xs]
    return [[0]] + [
        interpolate(xs[: 2 * j + 1], [d[j] for d in values[: 2 * j + 1]])
        for j in range(1, n + 1)
    ]


def digest(rows):
    return hashlib.sha256(
        json.dumps(rows, separators=(",", ":")).encode("ascii")
    ).hexdigest()


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--order", type=int, default=7)
    cli.add_argument("--workers", type=int, default=1)
    cli.add_argument("--cache", type=Path)
    cli.add_argument("--save", type=Path)
    cli.add_argument("--replay", type=Path)
    cli.add_argument("--check", action="store_true")
    opts = cli.parse_args()
    if not __debug__ or opts.order < 1 or opts.workers < 1:
        cli.error("use positive sizes without -O")
    n = opts.order
    if opts.replay:
        if opts.cache or opts.save:
            cli.error("--replay reads a certificate, no cache or save")
        saved = json.loads(opts.replay.read_text(encoding="utf-8"))
        n = saved["order"]
        results = saved["samples"]
    else:
        results = generate_jobs(n, opts.workers, opts.cache)
    B = reconstruct(n, results)
    d = pressure(B)
    ps = fields(n)
    obj = {
        "order": n,
        "lift_bits": prod(ps[:-1]).bit_length(),
        "extra_prime": ps[-1],
        "inverse_sha256": digest(B),
        "pressure_sha256": digest(d),
        "samples": results,
    }
    if opts.replay and obj != saved:
        raise ArithmeticError("record differs")
    print(
        "order",
        n,
        "lift bits",
        obj["lift_bits"],
        "extra prime",
        ps[-1],
        "maximum dimension",
        max(max(r["dimensions"]) for r in results),
    )
    print("inverse", digest(B), "pressure", digest(d))
    if opts.check:
        for name, key, val in [("inverse46", "B", B), ("pressure46", "rows", d)]:
            rows = json.loads(
                (ROOT / "data" / (name + ".json")).read_text(encoding="utf-8")
            )[key]
            m = min(len(rows), len(val))
            if rows[:m] != val[:m]:
                raise ArithmeticError(
                    (name, "mismatch", [i for i in range(m) if rows[i] != val[i]])
                )
            print("matched", name, "through", m - 1)
    if opts.save:
        opts.save.parent.mkdir(parents=True, exist_ok=True)
        opts.save.write_text(
            json.dumps(obj, indent=1) + "\n", encoding="utf-8", newline="\n"
        )


if __name__ == "__main__":
    main()

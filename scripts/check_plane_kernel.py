"""Fourier quadrature, orientation signs and cylinder transfer tests. Numerical only."""

import json
import math
import sys
from pathlib import Path

import numpy as np

from cylinder_check import spectrum
from plane_kernel import Kernel, TC, form_factors, local_mag, serpentine
from sign_projection import sample_all, skew_field, skew_kernel

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "plane_kernel.json"


def planes():
    rows = []
    o, x, y = (0, 0), (1, 0), (0, 1)
    for t in (1 / 3, TC, 3 / 5):
        for mesh in (48, 96, 192):
            k = Kernel(t, mesh)
            bins = form_factors(k, 1)
            rows.append(
                dict(
                    t=t,
                    mesh=mesh,
                    axial=k.corr([(o, x)]),
                    diagonal=k.corr([(x, o), (o, y)]),
                    local=local_mag(bins, math.log(2) / 2),
                )
            )
    return rows


def signs():
    rows = []
    sites = serpentine(1)
    for t in (1 / 3, TC, 3 / 5):
        kernel = Kernel(t, 96)
        a = skew_kernel(kernel, zip(sites, sites[1:]))
        u = 1 / 3
        expected = np.polynomial.polynomial.polyval(
            u, form_factors(kernel, 1).sum(axis=1)
        )
        for scaled in (False, True):
            b = skew_field(8, u, scaled)
            samples = sample_all(a, b)
            assert len(samples) == 128
            assert abs(samples.mean() - expected) < 1e-11
            rows.append(
                dict(
                    t=t,
                    scaled=scaled,
                    direct=expected,
                    mean=samples.mean(),
                    relative_second=np.mean(samples**2) / samples.mean() ** 2,
                    minimum=samples.min(),
                    maximum=samples.max(),
                )
            )
    return rows


def cylinder(k, h, n):
    rows = []
    for j in range(3, n + 1):
        p, m, gap = spectrum(j, k, h)
        rows.append(dict(width=j, pressure=p, magnetization=m, spin_gap=gap))
    for a, b, c in zip(rows, rows[1:], rows[2:]):
        base = a["pressure"] - b["pressure"]
        other = b["pressure"] - c["pressure"]
        assert base > other > 0
        a["three_width"] = -math.log(other / base)
        a["response"] = (b["magnetization"] - a["magnetization"]) / (a["width"] * base)
    return dict(K=k, H=h, rows=rows)


def compare(current, saved, tol):
    assert current.keys() == saved.keys()
    for key, x in current.items():
        if key in ("width", "scaled", "mesh"):
            assert x == saved[key]
        else:
            assert abs(x - saved[key]) < tol, (key, x, saved[key])


def main():
    k = math.log(2) / 2
    data = dict(
        planes=planes(),
        signs=signs(),
        cylinders=[cylinder(k, k, 14), cylinder(math.asinh(1) / 2, 0.06, 17)],
    )
    if "--write" in sys.argv:
        REPORT.write_text(
            json.dumps(data, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    saved = json.loads(REPORT.read_text(encoding="utf8"))
    assert data.keys() == saved.keys()
    for key in ("planes", "signs"):
        for row, archived in zip(data[key], saved[key], strict=True):
            compare(row, archived, 1e-10)
    for run, other in zip(data["cylinders"], saved["cylinders"], strict=True):
        assert run["K"] == other["K"] and run["H"] == other["H"]
        for row, archived in zip(run["rows"], other["rows"], strict=True):
            # The small pressure differences amplify machine rounding at large width.
            if "three_width" in row:
                for key in ("three_width", "response"):
                    assert abs(row.pop(key) - archived.pop(key)) < 0.002
            compare(row, archived, 1e-10)
    print(
        "9 plane rows, 6 sign averages, 27 cylinder spectra and 23 differences matched"
    )


if __name__ == "__main__":
    main()

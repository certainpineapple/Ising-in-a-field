"""Check the positive expansion against the strip table and direct finite sums."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json

import defect_evolution as evo
from local_growth import Growth
from torus_error import bounds

rows = json.loads((Path(__file__).resolve().parents[1] / 'data/pressure46.json').read_text())['rows']


def transformed(n):
    """4^n [x^n] M/t as a polynomial in q^2."""
    c = [comb(2*n, n)] + [0]*(2*n)
    for j in range(1, n+1):
        for k, a in enumerate(rows[j]):
            c[k] -= 2 * comb(2*n, n+j) * a
    return c


def bernstein():
    count, prev = 0, []
    for n in range(47):
        c = transformed(n)
        row = []
        for r in range(4*n+1):
            a = sum(x*comb(4*n-2*j, r) for j, x in enumerate(c))
            v = Q(a, comb(2*n, n)*comb(4*n, r))
            if n:
                w = sum(comb(4, k)*comb(4*n-4, r-k)*prev[r-k]
                        for k in range(5) if 0 <= r-k < len(prev)) / comb(4*n, r)
                assert 0 <= v <= w and (not r or v >= row[-1])
                assert (v == 0) == (r < n) and (v == 1) == (r > 4*n-4)
            row.append(v)
        count += len(row)
        prev = row
    assert count == 4371
    return count


def local(q, n):
    f, l = [Q(1)], [Q(0)]
    for j in range(1, n+1):
        c = transformed(j)
        f.append(sum(x*q**(2*k) for k, x in enumerate(c)) / 4**j)
        # L = 1 - (d_K p)/2. Differentiation acts on q^(2k) by -4k.
        l.append(-sum(k*x*q**(2*k) for k, x in enumerate(c)) / (j*4**j))
    g = Growth(q)
    assert tuple(f) == g.F(n) and tuple(l) == g.L(n)
    y = evo.Evolution(q)
    assert y.magnetization(n) == evo.change(f, True)
    assert y.L(n) == evo.change(l, False)


def tori():
    for q, X, endpoints in [('2/5','1/4',('1.6162047961','1.6162919466','0.9852795141','0.9874094221')),
                            ('4/5','9/10',('0.7080302970','0.7080367093','0.0873162750','0.0875329084'))]:
        intervals = bounds(5, Q(q), Q(X))
        for k, key in enumerate(('p','M')):
            a, b = intervals[key]
            assert Q(endpoints[2*k]) <= a <= b <= Q(endpoints[2*k+1])


if __name__ == '__main__':
    assert evo.examples() == 104
    local(Q(2,5), 5)
    tori()
    print(bernstein(), 'Bernstein entries, 104 finite derivatives, local order 5 and two torus bounds agree.')

"""Finite checks for pressure-states and the corner response. Python 3.10+, standard library only."""
from fractions import Fraction as Q
from itertools import product, combinations
import json
from math import prod, comb
from pathlib import Path


def grid(radices):
    pts = {(0, 0)}
    l = 1
    for b in radices:
        pts = {(i*l + x, j*l + y)
               for i, j in product(range(b), repeat=2)
               if i in (0, b-1) or j in (0, b-1)
               for x, y in pts}
        l *= b
    assert len(pts) == prod(4*(b-1) for b in radices)
    return l, pts


def adjacent(pts):
    for x, y in pts:
        for v in [(x+1, y), (x, y+1)]:
            if v in pts:
                yield ((x, y), v)


def neighbors(pts, edges):
    g = {v: [] for v in pts}
    for u, v in edges:
        g[u].append(v)
        g[v].append(u)
    return g


def flood(g, starts, banned=frozenset()):
    seen = set(starts) - banned
    todo = list(seen)
    while todo:
        for v in g[todo.pop()]:
            if v not in seen and v not in banned:
                seen.add(v)
                todo.append(v)
    return seen


def connected(pts, edges):
    g = neighbors(pts, edges)
    return len(flood(g, [min(pts)])) == len(pts)


def test_cut(bs):
    L, pts = grid(bs)
    ring = {v for v in pts if 0 in v or L-1 in v}
    assert len(ring) == 4*(L-1)
    inner = pts - ring
    assert connected(inner, adjacent(inner))
    door = ((bs[0]-1, 0), (bs[0]-1, 1))
    all_edges = set(adjacent(pts))
    contacts = {(a, b) for a, b in all_edges if (a in ring) != (b in ring)}
    assert door in contacts
    bonds = (all_edges - contacts) | {door}
    assert connected(pts, bonds)
    assert set(adjacent(ring)) <= bonds
    cols = [x for x in range(1, L-1) if x != bs[0]-1]
    assert len(cols) == L-3
    # One door. A path with endpoints on the ring can be made simple,
    # so the inner region can be removed without altering connectivity.
    # Also check this reduction directly on the three smaller examples.
    left = [(0, y) for y in range(L)]
    right = {(L-1, y) for y in range(L)}
    nr = neighbors(ring, adjacent(ring))
    nb = neighbors(pts, bonds)
    trials = full = 0
    for x, y in product(cols, repeat=2):
        ban = {(x, 0), (y, L-1)}
        assert not (right & flood(nr, left, ban))
        trials += 1
        if L <= 40 or x == y or (x*137 + y) % 431 == 0:
            assert not (right & flood(nb, left, ban))
            full += 1
    # Both a one-row and a one-column crossing survive uncut.
    assert all(((x, 0), (x+1, 0)) in bonds for x in range(L-1))
    assert all(((0, y), (0, y+1)) in bonds for y in range(L-1))
    return dict(radices=bs, width=L, vertices=len(pts), lost_seams=len(contacts)-1,
                contracted_checks=trials, uncontracted_checks=full)


def endpoint_digit(x, radices):
    for b in radices:
        x, r = divmod(x, b)
        if r not in (0, b-1):
            return False
    return x == 0


def full_lines_and_cuts():
    bs = [2**(i+2) for i in range(1, 15)]
    # Independent coordinate enumeration for the first three true frames.
    edge_counts = []
    for p in [1, 2, 3]:
        L, pts = grid(bs[:p])
        column = sum(prod(bs[:i]) for i in range(p))
        crossing = {y for x, y in pts if x == column and (x+1, y) in pts}
        allowed = {y for y in range(L) if endpoint_digit(y, bs[:p])}
        assert crossing == allowed and len(crossing) == 2**p
        assert {x for x in range(L) if all((x, y) in pts for y in range(L))} == allowed
        edge_counts.append(len(crossing))
    assert not endpoint_digit(56, bs[:2])
    for t in range(3, 14):
        L = prod(bs[:t])
        triples = ((0, 7, 120), (L-8, L-1, (bs[t]-1)*L))
        assert all(endpoint_digit(x, bs[:t+1]) for triple in triples for x in triple)
        assert triples[0][-1] < triples[1][0]
        assert (L-1) - 7 + 1 + 2 == L-5
    for k in range(3, 301):
        s = (3*k - 1).bit_length()
        columns = sorted(sum(c*(b-1)*prod(bs[:i]) for i, (c, b) in enumerate(zip(bits, bs)))
                         for bits in product((0, 1), repeat=s))
        selected = columns[:3*k]
        assert len(set(selected)) == 3*k
        assert all(endpoint_digit(x, bs[:s]) for x in selected)
        assert all(y-x > 1 for x, y in zip(selected[1::3], selected[4::3]))
    return dict(section_edges=edge_counts, path_scales=11, contact_sizes=298)


# Independent high temperature computation of F=m/tanh h at x=0 and x=1.
# q=u^2=1-x.  Each edge subset contributes its weight times q^a.
# a = |odd|/2 in the denominator and (|odd XOR {root}|-1)/2 in numerator.
def qpolys(E, v):
    num, den = [Q(0)]*5, [Q(0)]*5
    for mask in range(1 << len(E)):
        odd, coeff = 0, Q(1)
        for bit, (a, b, t) in enumerate(E):
            if mask >> bit & 1:
                odd ^= (1 << a) | (1 << b)
                coeff *= t
        den[odd.bit_count()//2] += coeff
        num[((odd ^ (1 << v)).bit_count()-1)//2] += coeff
    return num, den


def power_coeffs(poly, x0):
    return [(-1)**k * sum(comb(i, k)*p*(1-x0)**(i-k)
                          for i, p in enumerate(poly) if i >= k) for k in range(len(poly))]


def divide(a, b, degree):
    s = []
    for n in range(degree+1):
        z = a[n] if n < len(a) else Q(0)
        z -= sum(b[j]*s[n-j] for j in range(1, min(n+1, len(b))))
        s.append(z / b[0])
    return s


def series_check():
    degree = 10
    gs = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)]
    E = [(a, b, Q(j+1, j+3)) for j, (a, b) in enumerate(gs)]
    leaf_t = Q(2, 3)
    all_s = {}
    leaf_tests = n_compared = 0
    for mask in range(1 << len(E)):
        selected = [e for i, e in enumerate(E) if mask >> i & 1]
        for root in range(4):
            num, den = qpolys(selected, root)
            for x0 in (0, 1):
                c = divide(power_coeffs(num, x0), power_coeffs(den, x0), degree)
                assert min(c) >= 0
                all_s[mask, root, x0] = c
                if x0 == 0:
                    assert c[0] == 1
                else:
                    a, b = qpolys(selected + [(root, 4, leaf_t)], 4)
                    direct = divide(power_coeffs(a, 1), power_coeffs(b, 1), degree)
                    above = [leaf_t*z for z in c]
                    above[0] += 1
                    below = [Q(1)] + [-leaf_t*z for z in c]
                    assert direct == divide(above, below, degree)
                    leaf_tests += 1
    for (mask, v, x0), c in all_s.items():
        for j in range(len(E)):
            if not (mask >> j & 1):
                new_c = all_s[mask | (1 << j), v, x0]
                assert all(a <= b for a, b in zip(c, new_c))
                n_compared += len(c)
    return dict(graphs=64, roots_per_graph=4, orders=[0, degree], centers=[0, 1],
                compared_coefficients=n_compared, leaf_identities=leaf_tests,
                arithmetic="fractions.Fraction")


def configuration_polys(n, edges):
    # Low-field activity z=exp(-2h). Omit only factors common to all configurations.
    p = [Q(0)]*(n+1)
    marked = [[Q(0)]*(n+1) for _ in range(n)]
    for spins in product([-1, 1], repeat=n):
        k = spins.count(-1)
        weight = prod(1 + t*spins[i]*spins[j] for i, j, t in edges)
        p[k] += weight
        for i, spin in enumerate(spins):
            marked[i][k] += spin*weight
    for k in range(n+1):
        assert sum(q[k] for q in marked) == (n-2*k)*p[k]
    return p, marked


def coprime(a, b):
    a, b = list(a), list(b)
    while b:
        while len(a) >= len(b):
            t = a[-1] / b[-1]
            for i in range(1, len(b)+1):
                a[-i] -= t*b[-i]
            while a and a[-1] == 0:
                a.pop()
        a, b = b, a
    return len(a) == 1


def spectral_check():
    e = list(combinations(range(4), 2))
    count = 0
    for mask in range(1 << len(e)):
        bonds = [(i, j, Q(k+1, k+3)) for k, (i, j) in enumerate(e) if mask >> k & 1]
        p, ns = configuration_polys(4, bonds)
        if connected(set(range(4)), [(i, j) for i, j, t in bonds]):
            assert all(coprime(p, q) for q in ns)
            count += 1
    assert count == 38
    p, ns = configuration_polys(3, [(0, 1, Q(1, 2)), (1, 2, Q(1, 2))])
    # Multiply out the predicted polynomials: (1+z)(9-2z+9z^2)/4
    assert p == [Q(9, 4), Q(7, 4), Q(7, 4), Q(9, 4)]
    w = [Q(3, 5), Q(4, 5), Q(3, 5)]
    assert sum(w)/3 == Q(2, 3)
    # At z=r, x=4r/(1+r)^2. After clearing denominators the equality
    # has degree <=6. Check it at seven distinct rational points.
    for i in range(3):
        for k in range(1, 8):
            r = Q(k, 9)
            x = 4*r/(1+r)**2
            u = (1-r)/(1+r)
            def evaluate(poly):
                return sum(z*r**j for j, z in enumerate(poly))
            assert evaluate(ns[i])/evaluate(p) == u*(1-w[i]+w[i]/(1-5*x/9))
    return dict(average_response_identities=64, connected_graphs=count,
                uncancelled_root_numerators=count*4,
                three_chain_near_pair_masses=[str(q) for q in w],
                three_chain_mean=str(sum(w)/3))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O: tests use assert.")
    data = dict(cut=[test_cut(b) for b in [(3, 3), (4, 4), (4, 5), (3, 4, 3), (8, 16)]],
                geometry=full_lines_and_cuts(), response=series_check(), spectrum=spectral_check(),
                scope="Finite checks only. No limit theorem or novelty claim is certified.")
    s = json.dumps(data, indent=2, ensure_ascii=False)
    Path(__file__).with_name("checks.json").write_text(s + "\n", encoding="utf-8")
    print(s)

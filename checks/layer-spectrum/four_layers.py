"""E21. Exact four-layer determinant, including a direct Wick expansion.

The contraction scale kappa is divided out of every pair. For three free
rows the column scale 2*C0 leaves a factor 2*c after dividing out kappa**n.
We absorb c into the free b' row. All calculations use rational arithmetic
over sqrt(2) and a formal indeterminate z for pi.
"""
from functools import cache
from itertools import combinations

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")

z, y = sp.symbols("z y")
I = [z/2, sp.S.One]
for k in range(2, 7):
    I.append((k-1)*I[k-2]/k)
eta = [sp.expand(2*(-2)**k*(I[k]-I[k+1])) for k in range(6)]
assert [a.coeff(z) for a in eta] == [1, 1, 2, 3, 6, 10]


def moment(f):
    return sp.expand(sum(b*eta[i] for (i,), b in sp.Poly(f, y).terms()))


def moment_row(n):
    """The bordered moment determinant and the remaining mixed minor."""
    U = sp.Matrix(n+1, n+1, lambda i, j: eta[i+j] if j < n else y**i)
    u = sp.expand(U.det())
    if n:
        S = (-1)**n * sp.Matrix(n-1, n-1, lambda i, j: eta[i+j+3]).det()
    else:
        S = 0
    return [u.coeff(y, k) for k in range(3)] + [sp.expand(S)]


# Original polynomial lists at lambda = 1-y. Absorb s = sinh(K) into each
# positive-index P row, so there is no nested square root in the computation.
t = sp.sqrt(2)-1
A = [sp.S.One, y+t]
A.append(sp.expand(2*(1+y)*A[1]-t))
A.append(sp.expand(2*(1+y)*A[2]-A[1]))
B = [sp.S.One, 2*(1+y), 4*(1+y)**2-1]


@cache
def contraction(i, j):
    if i % 2 == j % 2:
        return sp.S.Zero
    if i % 2:
        return moment(A[j//2]*B[i//2])
    return -moment(A[i//2]*B[j//2])


@cache
def pair_sum(labels):
    """Signed sum of all perfect matchings of the contracted rows."""
    if not labels:
        return sp.S.One
    i, *rest = labels
    return sp.expand(sum((-1)**r * contraction(i, j)
                         * pair_sum(tuple(rest[:r]+rest[r+1:]))
                         for r, j in enumerate(rest)))


def free_row(i):
    """Taylor coefficients of powers 0, 1, 2 in gamma for a free row."""
    if i % 2:
        return [0, -B[i//2].subs(y, 0), 0]
    return [A[i//2].subs(y, 0), 0, -A[i//2].coeff(y, 1)/2]


def direct_row(n):
    labels = tuple(range(2*n+1))
    u, v = sp.S.Zero, sp.S.Zero
    for ell in (1, 3):
        for free in combinations(labels, ell):
            rest = tuple(i for i in labels if i not in free)
            inv = sum(i > j for i in rest for j in free)
            sign = (-1)**(n+inv)
            prefactor = sign*pair_sum(rest)
            if prefactor == 0:
                continue
            if ell == 1:
                assert free[0] % 2 == 0
                u += prefactor*A[free[0]//2]
            else:
                assert sum(i % 2 for i in free) == 1
                v += 2*prefactor*sp.Matrix([free_row(i) for i in free]).det()
    # The original triangular factor L_n is multiplied by s**n.
    scale = 2**(n*n-n)
    return [sp.expand(u).coeff(y, k)/scale for k in range(3)] + [sp.expand(v)/scale]


R = sp.Matrix([moment_row(n) for n in range(4)])
W = sp.Matrix([direct_row(n) for n in range(4)])
assert (W-R).applyfunc(sp.expand) == sp.zeros(4)
print("Wick expansion and moment matrix agree in all 16 entries.")
leading = sp.zeros(4)
for i in range(4):
    for j in range(4):
        deg = i - int(j == 3)
        assert sp.degree(R[i, j], z) <= deg
        if deg >= 0:
            leading[i, j] = R[i, j].coeff(z, deg)
assert leading == sp.Matrix([[1, 0, 0, 0], [-1, 1, 0, -1],
                             [-1, -1, 1, 3], [1, -2, -1, 6]])
det = sp.Poly(R.det(), z, domain=sp.QQ)
assert det.degree() == 5 and det.LC() == leading.det() == 6
print("Leading matrix:", leading)
print("det R(z) =", sp.factor(det.as_expr()))
print("Coefficient of z^5 =", det.LC())

# Independent nonvanishing test by rational intervals, without transcendence.
# Machin's identity and consecutive alternating sums bound pi.
def atan_bounds(k, m=12):
    a = sum(sp.Rational((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(2*m))
    return a, a + sp.Rational(1, (4*m+1)*k**(4*m+1))


a, b = atan_bounds(5)
d, e = atan_bounds(239)
lo, hi = 16*a-4*e, 16*b-4*d
assert 3 < lo < hi < sp.Rational(22, 7)
left = right = 0
for coefficient in det.all_coeffs():
    ends = (lo*left, lo*right, hi*left, hi*right)
    left, right = min(ends)+coefficient, max(ends)+coefficient
assert sp.Rational(563, 10**6) < left <= right < sp.Rational(564, 10**6)
print("Rational bounds: 563/10^6 < det R(pi) < 564/10^6.")

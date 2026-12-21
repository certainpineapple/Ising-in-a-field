"""Finite tests of the positive subspaces at the outer endpoint.
Run with python -B check-side.py. Requires mpmath.
Moment integrals are evaluated analytically; kernel forms by Gauss quadrature.
The results are numerical checks only.
"""
import json
import mpmath as mp

mp.mp.dps = 82
kappa = mp.mpf(3)/8
eps = mp.mpf(1)/64
R = 1/mp.quad(lambda z: (1+z**4)**(-mp.mpf('0.5')), [0,1])


def preimage(x):
    u = 1 + (x-1)*mp.sqrt(2)/R
    for _ in range(6):
        g = R*u*mp.hyp2f1(mp.mpf(1)/4, mp.mpf(1)/2, mp.mpf(5)/4, -u**4)
        u -= (g-x)*mp.sqrt(1+u**4)/R
    return u


def matrices(order):
    roots, weights = mp.gauss_quadrature(order, "legendre")
    t = [((r+1)/2)**8 for r in roots]
    w = [4*b*((r+1)/2)**7 for r,b in zip(roots,weights)]
    u = [preimage(1-eps*a) for a in t]
    rad = [R*(1-x*x)/mp.sqrt(1+x**4) for x in u]
    pl, sq = mp.matrix(order),mp.matrix(order)
    for i in range(order):
        for j in range(i+1):
            rho = (u[i]+u[j])/(1+u[i]*u[j])
            pair = eps*w[i]*w[j]
            pl[i,j] = pl[j,i] = pair/(2-eps*(t[i]+t[j]))**mp.mpf('0.25')
            sq[i,j] = sq[j,i] = pair*(rad[i]*rad[j])**(-mp.mpf('0.125'))*rho**(-mp.mpf('0.25'))*mp.sqrt(1-rho)
    return t,pl,sq


def projected(n, t, pl, sq):
    m = 2*n
    exponents = [mp.mpf(j)+s for j in range(m) for s in (0,kappa)]
    gram = mp.matrix([[1/(1+a+b) for b in exponents] for a in exponents])
    dual = gram**-1
    coeff = mp.matrix([[dual[i,2*j] for j in range(n)] for i in range(2*m)])
    tests = mp.matrix([[v**a for a in exponents] for v in t])*coeff
    norm = coeff.T*gram*coeff
    low = mp.cholesky(norm)**-1
    def restrict(kernel):
        matrix = low*(tests.T*kernel*tests)*low.T
        return (matrix+matrix.T)/2
    plane,free = restrict(pl),restrict(sq)
    minimum = mp.eigsy(plane-free,eigvals_only=True)[0]
    maximum_free = max(mp.eigsy(free,eigvals_only=True))
    assert minimum > 0 and maximum_free > 0
    return dict(minimum_difference=float(minimum), maximum_free=float(maximum_free))


out = {}
for order in (72,90):
    args = matrices(order)
    out[order] = {n: projected(n,*args) for n in range(1,4)}
for n in out[72]:
    for key in out[72][n]:
        assert abs(out[72][n][key]/out[90][n][key]-1)<1e-6
print(json.dumps(dict(epsilon=str(eps), planes_in_units_A=1, orders=out),indent=2))

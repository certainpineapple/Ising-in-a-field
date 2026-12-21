"""Numerical checks for Reflected correlations in the critical Ising model.
Run with python -B check-bulk.py. Requires mpmath and numpy.
Reports finite quadrature tests only. No spectral asymptotic is inferred.
"""
import json
import mpmath as mp
import numpy as np

mp.mp.dps = 48
p = mp.mpf(1) / 4
A = 2 ** (mp.mpf(5) / 24) * mp.exp(3 * mp.diff(mp.zeta, -1))
# Disk -> axis-aligned square of half-width one, vertices at preimages of z^4=-1.
R0 = 1 / mp.quad(lambda u: 1 / mp.sqrt(1 + u**4), [0, 1])


def inv(u):
    return R0 * u * mp.hyp2f1(mp.mpf(1) / 4, mp.mpf(1) / 2, mp.mpf(5) / 4, -(u**4))


def radius(u):
    return R0 * (1 - abs(u)**2) / abs(mp.sqrt(1 + u**4))


def kernels(u, t):
    # t lies in the right half-disk before reflection.
    v = -mp.conj(t)
    r = abs(inv(u) - inv(v))
    rho = abs((u-v) / (1-u*mp.conj(v)))
    plane = A * r**(-p)
    free = A * (radius(u) * radius(t))**(-p/2) * rho**(-p) * mp.sqrt(1-rho)
    return plane, free


def line_factor(u):
    return (mp.sqrt(1+u**4)/R0)**(p/2)*(1-u)**(3*p/2)*(1+u)**(-p/2)


def check_row():
    err = mp.mpf(0)
    for u in (mp.mpf('0.01'), mp.mpf('0.3'), mp.mpf('0.995')):
        for t in (mp.mpf('0.001'), mp.mpf('0.45'), mp.mpf('0.9')):
            _, sq = kernels(u, t)
            power = (1+u*u)*(1+t*t)*(u/(1+u*u)+t/(1+t*t))
            alt = A * line_factor(u) * line_factor(t) * power**(-p)
            err = max(err, abs(alt/sq-1))
    assert err < mp.mpf('1e-39')
    return float(err)


def check_fusion():
    out = {}
    for delta in (mp.mpf('1'), mp.mpf('0.1'), mp.mpf('0.01')):
        rel = []
        for k in (8, 13, 18):
            h = delta * 2**(-k)
            v = 1-delta
            u = mp.mpc(h, v)
            w = u + h * mp.mpc('0.25', '0.375')
            r = abs(inv(u) + mp.conj(inv(w)))
            pl, sq = kernels(u,w)
            rel.append(float(abs((pl-sq) * 2 * radius(mp.j*v) / (A*r**(1-p)) - 1)))
        assert rel[-1] < 2e-5 and rel[-1] < rel[0]/100
        out[str(float(delta))] = rel
    return out


def h(s, beta):
    nu = (1-beta)/2
    return 2*mp.sqrt(mp.pi) * (2*s)**nu * mp.besselk(nu, s) / mp.gamma(beta/2)


def check_normal(beta):
    # Independently test tangential Fourier normalization by the absolutely
    # integrable second derivative at nonzero frequency.
    def transformed(s):
        def integrand(y):
            r2 = s*s + y*y
            return 2 * beta * mp.cos(y) * r2**(-beta/2-1) * (1 - (beta+2)*y*y/r2)
        with mp.workdps(28):
            return mp.quadosc(integrand, [0, mp.inf], omega=1)
    e = abs(transformed(mp.mpf('1.2')) / h(mp.mpf('1.2'), beta) - 1)
    assert e < mp.mpf('1e-22')
    cut = 96
    dx = mp.mpf(15)/cut
    entries = np.array([float(dx*h((j+1)*dx, beta)) for j in range(2*cut-1)])
    idx = np.arange(cut)
    w = np.linalg.eigvalsh(entries[idx[:,None]+idx])
    assert sum(w < -1e-10) == int(beta<0) and sum(w>1e-10)>=2
    return dict(fourier_relative_error=float(e), eig_min=float(w[0]), eig_max=float(w[-1]),
                above=int(sum(w>1e-10)), below=int(sum(w < -1e-10)))


def check_log(beta):
    def g(t):
        z = mp.exp(-t)
        if beta>0:
            return z**(beta/2)*(1+z)**(-beta)
        return z**(-beta/2)-z**(beta/2)*mp.expm1(-beta*mp.log1p(z))
    errs = []
    for xi in (mp.mpf(0), mp.mpf('0.9')):
        actual = 2*mp.quad(lambda t: mp.cos(xi*t)*g(t), [0, 1, 10, 50, 120, 260, 600])
        exact = abs(mp.gamma(beta/2+mp.j*xi))**2/abs(mp.gamma(beta))
        errs.append(float(abs(actual/exact-1)))
    assert max(errs)<1e-24
    return errs


def check_signs(nodes):
    # Point samples on a fixed finite set, independent of the normal Hankel test.
    nodes = list(map(mp.mpc, nodes))
    info = [(u,inv(u),radius(u)) for u in nodes]
    n = len(nodes)
    sq,pl = np.zeros((n,n)),np.zeros((n,n))
    for i,(u,z,a) in enumerate(info):
        for j,(t,w,b) in enumerate(info[:i+1]):
            rho = abs((u+mp.conj(t))/(1+u*t))
            q = A*(a*b)**(-p/2)*rho**(-p)*mp.sqrt(1-rho)
            sq[i,j] = sq[j,i] = float(q)
            pl[i,j] = pl[j,i] = float(A * abs(z+mp.conj(w))**(-p))
    assert np.linalg.eigvalsh(sq)[0] > -1e-10
    assert np.linalg.eigvalsh(pl)[0] > -1e-10
    d = pl-sq
    w = np.linalg.eigvalsh(d)
    assert d.min()>0 and w[0]<-1e-8 and w[-1]>1e-8
    return dict(size=n, min_entry=float(d.min()), eig_min=float(w[0]), eig_max=float(w[-1]),
                above=int(sum(w>1e-8)), below=int(sum(w < -1e-8)))


if __name__ == '__main__':
    report = {
        'A':float(A), 'radius_center':float(R0), 'row_relative_error':check_row(),
        'fusion_relative_errors':check_fusion(),
        'normal_96_midpoints_0_15_threshold_1e-10':{str(float(b)):check_normal(b) for b in (p,p-1)},
        'log_fourier_relative_errors':{str(float(b)):check_log(b) for b in (p,p-1)},
        'difference_point_samples_threshold_1e-8':{
            'row':check_signs((np.arange(40)+0.5)/40),
            'area':check_signs(x+1j*y for x in (0.03,0.09,0.2,0.4) for y in np.linspace(-0.6,0.6,17))
        }
    }
    print(json.dumps(report, indent=2))

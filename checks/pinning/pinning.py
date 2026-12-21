"""Exhaustion on the 3 by 3 square torus. Python 3.12, standard library only."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod

getcontext().prec = 110
if not __debug__:
    raise SystemExit("Run without -O to keep the checks enabled.")

V = range(9)
edges = [(3*r+c, 3*((r+1)%3)+c) for r in range(3) for c in range(3)]
edges += [(3*r+c, 3*r+(c+1)%3) for r in range(3) for c in range(3)]
v = Q(1, 5)
# K = atanh(1/3). Equal endpoints get twice the weight.
spins = [(s, 1 << sum(s[i] == s[j] for i,j in edges), sum(s))
         for s in product((-1, 1), repeat=9)]


def dec(x):
    return D(x.numerator) / D(x.denominator)


def binary(a, b=Q(0)):
    p = (v-b)/(a-b)
    return ((a, p), (b, 1-p))


def environments(laws):
    for data in product(*laws):
        values, probs = zip(*data)
        yield values, prod(probs)


@cache
def sample(values, tilt):
    """Spin sums in integer arithmetic. tilt adds atanh(1/7) to each field."""
    factors = [(a.denominator-a.numerator, a.denominator+a.numerator)
               for a in values]
    z = 0
    m = [0]*9
    ms = [0]*9
    for s, base, total in spins:
        w = base*prod(factors[j][s[j] > 0] for j in V)
        if tilt:
            k = (9+total)//2
            w *= 4**k * 3**(9-k)
        z += w
        for i in V:
            m[i] += s[i]*w
            ms[i] += s[i]*total*w
    logz = dec(Q(z, prod(a.denominator for a in values))).ln()
    # Common factors that cancel between ensembles are omitted.
    chi = [Q(ms[i]*z-m[i]*sum(m), z*z) for i in V]
    return logz, tuple(Q(b, z) for b in m), tuple(chi)


def replace(seq, i, item):
    return seq[:i]+(item,)+seq[i+1:]


def check(laws, tilt):
    z0, m0, _ = sample((v,)*9, tilt)
    m0 = m0[0]
    for law in laws:
        assert sum(p for _,p in law) == 1
        assert sum(p*a for a,p in law) == v
    var = [sum(p*(a-v)**2 for a,p in law) for law in laws]
    lz = D(0)
    mean = [Q(0)]*9
    second = [Q(0)]*9
    chi = [Q(0)]*9
    for values, p in environments(laws):
        z, m, c = sample(values, tilt)
        lz += dec(p)*z
        for i in V:
            mean[i] += p*m[i]
            second[i] += p*m[i]**2
            chi[i] += p*c[i]
    gap = z0-lz
    response = 9*m0-sum(mean)
    assert all(m0/(1+2*m0) <= t <= m0 for t in mean)
    # Cavity susceptibility and the derivative in the thinning parameter
    # are evaluated separately for every site, without translation symmetry.
    thinning, dsum, efron = ([Q(0)]*9 for _ in range(3))
    for i,law in enumerate(laws):
        cavity = thin = Q(0)
        for vals,p in environments(replace(laws, i, ((Q(0),Q(1)),))):
            _, m, c = sample(vals, tilt)
            cavity += p*c[i]
            b = sum(q*a/(1+a*m[i]) for a,q in law)
            thin += p*c[i]*b
            # Recover the whole covariance column by an actual insertion.
            top = max(a for a,_ in law)
            _, inserted, _ = sample(replace(vals, i, top), tilt)
            column = [(t-u)*(1+top*m[i])/top for t,u in zip(inserted,m)]
            assert min(column) >= 0 and sum(column) == c[i]
            for j in V:
                dsum[j] += p*column[j]
                efron[j] += p*column[j]**2*var[i]
                thinning[j] += p*column[j]*b
        assert (1-2*v)*cavity <= chi[i] <= cavity
        assert v*(1-m0)*cavity <= thin <= v*cavity
    for i in V:
        assert (1-2*v)*dsum[i] <= chi[i] <= dsum[i]
        assert v*(1-m0)*dsum[i] <= thinning[i] <= mean[i]
        assert 0 <= second[i]-mean[i]**2 <= efron[i]
    # Telescoping the laws is independent of the interpolation in the paper.
    fp, mp = D(0), Q(0)
    n = 0
    for i,law in enumerate(laws):
        if var[i] == 0:
            continue
        env = laws[:i]+(((Q(0), Q(1)),),)+(det,)*(8-i)
        for vals,p in environments(env):
            _, m, c = sample(vals, tilt)
            mu = m[i]
            g = dec(1+v*mu).ln()-sum(dec(q)*dec(1+a*mu).ln() for a,q in law)
            slope = v/(1+v*mu)-sum(q*a/(1+a*mu) for a,q in law)
            weight = sum(q*(a-v)**2/(1+a*mu) for a,q in law)
            assert slope == mu*weight/(1+v*mu)**2
            assert Q(0) <= slope <= mu*var[i]
            fp += dec(p)*g
            mp += p*c[i]*slope
            n += 1
    assert response == mp
    assert abs(fp-gap) < D("1e-95")
    if sum(var):
        assert response > 0 and gap > 0
    else:
        assert response == 0 and gap == 0
    print(f"tilt={int(tilt)} random={sum(x>0 for x in var)} "
          f"cavities={n} variance={dec(sum(var)/9):.7E} "
          f"pressure gap={gap/9:.7E} magnetization gap={dec(response/9):.7E}")


det = ((v,Q(1)),)
hard = binary(Q(1))
triple = ((Q(0),Q(1,2)),(v,Q(1,3)),(Q(4,5),Q(1,6)))
weak = binary(v+Q(1,2**90))
for tilt in (False, True):
    check((det,)*9, tilt)
    check((det,)*8+(hard,), tilt)
    check((weak,)+(det,)*8, tilt)
    check((hard,det,triple,binary(Q(4,5),Q(1,8)),det,
           binary(Q(3,7)),det,binary(Q(1,4)),det), tilt)
check((hard,)*9, False)
print("Distinct finite spin sums", sample.cache_info().currsize)

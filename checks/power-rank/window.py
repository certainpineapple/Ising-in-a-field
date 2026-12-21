"""Finite diagnostics for the two target kernels. No fit to the asymptotic constant."""
from mpmath import mp
mp.dps = 80

def diagonal(n):
    return (2/mp.pi)**n * mp.fprod((1-1/(4*mp.mpf(k)**2))**(k-n) for k in range(1,n))

def generator(n):
    def f(t):
        return mp.expm1(-n*t)/(4*t*mp.cosh(t/4)**2) if t else -mp.mpf(n)/4
    return mp.quad(f, [0, 1/mp.mpf(n), 1, 8, mp.inf])

for n in [1,2,5,7,21,57,243]:
    assert abs(mp.log(diagonal(n))-generator(n)) < mp.mpf('1e-70')
for lo, hi, q in [(1,90,6),(17,243,6),(5,240,7)]:
    a = max(lo,q)
    idx = [int(mp.floor(a*(mp.mpf(hi)/a)**(mp.mpf(j)/q))) for j in range(q+1)]
    assert min(idx)>=lo and max(idx)<=hi and len(set(idx))==q+1
    ds = {i+j:diagonal(i+j) for i in idx for j in idx}
    for name,f in [('D',lambda n:ds[n]), ('D^1/2',lambda n:mp.sqrt(ds[n])),
                   ('power',lambda n:mp.mpf(n)**(-mp.mpf(1)/4))]:
        gram = mp.matrix([[f(i+j)/mp.sqrt(f(2*i)*f(2*j)) for j in idx] for i in idx])
        ev = mp.eigsy(gram,eigvals_only=True)
        assert ev[0] > mp.mpf('1e-35')
        # Diagonal weights remove the location factors without changing
        # the maximum entrywise relative residual of a fitted matrix.
        approx = mp.matrix([[mp.fsum(mp.exp(-(i+j)/mp.mpf(k)) for k in range(1,q+1))/q
                             for j in idx] for i in idx])
        def error(weighted):
            return max(abs(1 - (approx[b,c]*w)/(f(i+j)*w))
                       for b,i in enumerate(idx) for c,j in enumerate(idx)
                       for w in [mp.mpf(i+3)/(j+2)**2 if weighted else mp.mpf(1)])
        assert abs(error(True)-error(False)) < mp.mpf('1e-70')
        print(name,lo,hi,q,'principal minimum',mp.nstr(ev[0],9))

# Mirror the original oscillating sequence. Integer arithmetic avoids
# rounding the ceilings at indices where a term is an integer.
for eta in (2,3,4):
    s = [0]
    ratios = []
    for j in range(6):
        a = 4**j
        for i in range(a,4*a):
            s.append((-(-(2**i)//(i**eta))) if i<=2*a else s[4*a-i])
        n = 2*a
        ratios.append(mp.mpf(sum(s[:n+1])) * n**eta/2**(n+1))
    assert abs(ratios[-1]-1)<mp.mpf('0.003')
    print('eta',eta,'normalized log-length',mp.nstr(ratios[-1],10))

"""Mixed-prime pressure test with no floating point or theorem-specific counts."""
from check import F, spaces, lin, prod, density, require, Path, json
from math import ceil, factorial
def threshold(d,m,p):
    a=[]
    for s in range(1,d+1):
        j=1
        while j**s<(m*s)**s*p: j+=1
        a.append(j-s)
    return min(a)
def trial(d,m,ps,u):
    n=threshold(d,m,min(ps))
    c=[prod(F(p,p-q) for q in ps if q!=p) for p in ps]
    plane=density((n+1,)*d,u,(),ps[0],n)
    diffs=[]
    for p in ps:
        vals=[F(0)]*(n+1)
        for j in [0,1]:
            for M in spaces(d,j,p):
                v=density((m,)*d,u,M,p,n)
                for k,x in enumerate(v): vals[k]+=x*lin(d,j,p,1)
        diffs.append([v-x for v,x in zip(vals,plane)])
    errors=[sum(t*D[i] for t,D in zip(c,diffs)) for i in range(n+1)]
    require(len(ps)==d and sum(c)==1 and not any(errors))
    result=dict(d=d,m=m,primes=ps,u=u,order=n,
                one_prime_errors=[[str(x) for x in e] for e in diffs],
                combined=[str(x) for x in errors])
    print(result,flush=True)
    return result
if __name__=='__main__':
    a=[trial(3,3,[2,3,5],[1,2,1]),trial(2,3,[3,5],[1,2]),trial(2,3,[5,7],[1,2])]
    Path(__file__).with_name('interpolation.json').write_text(json.dumps(a,indent=2)+'\n',encoding='utf8')

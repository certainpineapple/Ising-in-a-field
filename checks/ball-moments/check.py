"""Independent finite checks for graph-ball Ising moments.

Python 3.10+, SymPy. Run python -B check.py without -O. No external data.
The Coxeter reference constructs each finite ball in cyclotomic integers.
These tests cannot establish any asymptotic or independence statement.
"""
from collections import Counter, deque
from math import acosh, atan, cos, exp, pi, sin
from pathlib import Path
import json

# Coxeter enumeration from the project regular-tiling notes, tilings.py, 20 December 2026.
from math import lcm
from collections import deque
import sympy as sp

def coxeter_graph(p, q, depth):
    """Ball around 0. All edges out of levels < depth.
    In the simple mirror coordinates the starting vertex is e0.
    Store the columns of its moving frame over Z[zeta_lcm(p,q)].
    """
    assert p >= 3 and q >= 3 and depth >= 1
    m = lcm(p, q)
    z = sp.Symbol('z')
    mod = sp.Poly(sp.cyclotomic_poly(m,z),z)
    d = mod.degree()

    def multiplier(k):
        # matrix of 2+zeta^(m/k)+zeta^(-m/k) = 4 cos^2(pi/k)
        c = sp.Poly(2 + z**(m//k) + z**(m-m//k),z).rem(mod)
        cols = [(c*sp.Poly(z**j,z)).rem(mod) for j in range(d)]
        rows = [[(j,int(col.nth(i))) for j,col in enumerate(cols) if col.nth(i)]
                for i in range(d)]
        return [ [(j+h,a) for j,a in row] for h in (0,d,2*d) for row in rows ]
    pm, qm = multiplier(p), multiplier(q)

    def apply(rows,v):
        return tuple(sum(a*v[j] for j,a in row) for row in rows)
    def sub(a,b):
        return tuple(x-y for x,y in zip(a,b))
    def add(a,b):
        return tuple(x+y for x,y in zip(a,b))
    base = [tuple(int(i==h) for i in range(3*d)) for h in (0,d,2*d)]
    index = {base[0]:0}
    adj = {0:[]}
    todo = deque([(0,base,0)])
    while todo:
        v,(a,b,c),r = todo.popleft()
        if r==depth:
            continue
        start = (b,c)
        for k in range(q):
            w = sub(b,a)                       # right multiplication by r0
            if w not in index:
                j = index[w] = len(index)
                adj[j] = []
                todo.append((j,(w,b,c),r+1))
            adj[v].append(index[w])
            b = add(sub(apply(pm,a),b),c)      # r1
            c = sub(apply(qm,b),c)             # r2
        assert (b,c)==start and v not in adj[v] and len(set(adj[v]))==q
    for v,row in adj.items():
        for j in row:
            assert not adj[j] or v in adj[j]
    return adj



def layered(p,q,depth):
    """Glue ordered child fans. Gaps are carried along even over horizontal edges."""
    Q,r=(q-2,2) if p==3 else (q,p//2)
    odd=p%2 and p>3
    last=2*r if odd else r
    layers=[[0],list(range(1,q+1))]
    number=q+1
    gap=[1]*q
    typ=['A']*q
    adj={v:{0} for v in layers[-1]}
    adj[0]=set(layers[-1])
    for level in range(1,depth+1):
        prev=layers[-1]
        assert len(prev)==len(gap)==len(typ)
        assert len(prev)>=q
        for i,u in enumerate(prev):
            if p==3 or (odd and gap[i]==r):
                v=prev[(i+1)%len(prev)]
                adj[u].add(v)
                adj[v].add(u)
        if level==depth: break
        edge_list=[]
        for i,u in enumerate(prev):
            d=Q-(1 if typ[i]=='A' else 2)
            assert d>=1
            if gap[i]+1==last or (odd and gap[i]+1==r):
                assert d>=2 and Q-(1 if typ[(i+1)%len(typ)]=='A' else 2)>=2
            edge_list.extend([(u,1)]*(d-1)+[(u,gap[i]+1)])
        idx=[]
        g2=[]
        for _,age in edge_list:
            idx.append(number)
            if age!=last:
                number+=1
                g2.append(age)
        if edge_list[-1][1]==last:idx[-1]=idx[0]
        row=list(range(layers[-1][-1]+1,number))
        adj.update((v,set()) for v in row)
        for (u,_),v in zip(edge_list,idx):
            adj[u].add(v)
            adj[v].add(u)
        typ=[]
        for i,v in enumerate(row):
            parents=len(adj[v])
            hor=int(odd and g2[i]==r)+int(odd and g2[i-1]==r)
            typ.append({(1,0):'A',(2,0):'B',(1,1):'C'}[parents,hor])
        assert all(len(adj[v])==q for v in prev)
        layers.append(row)
        gap=g2
    return adj,layers


def mirrors(p,q,R):
    raw=coxeter_graph(p,q,R+1)
    keep={u for u in raw if raw[u]}
    return {v:set(raw[v])&keep for v in keep}


def invariants(adj):
    """Radial distance, degrees and the first two exact occupation polynomials."""
    dist={0:0}
    todo=deque([0])
    while todo:
        u=todo.popleft()
        for v in adj[u]:
            if v not in dist:
                dist[v]=dist[u]+1
                todo.append(v)
    assert len(dist)==len(adj) and all(u in adj[v] for u in adj for v in adj[u])
    sig=Counter()
    D1,D2=Counter(),Counter()
    for u in adj:
        a=len(adj[u])
        sig[(dist[u],a,tuple(sorted((dist[v],len(adj[v])) for v in adj[u])))]+=1
        D1[a]+=1
        D2[2*a]-=1
        for v in adj[u]:
            d=a+len(adj[v])
            D2[d-2]+=1
            D2[d]-=1
    return sig,D1,D2


def exact_cuts(adj):
    """Gray code on tiny balls, no connectivity restriction. Check the D2 sum by quotient division."""
    N=len(adj)
    assert N<=20
    rows=[sum(1<<v for v in adj[u]) for u in range(N)]
    costs=[10**8]*(N+1)
    costs[0]=0
    A=m=0
    single,pairs=Counter(),Counter()
    for j in range(1,1<<N):
        bit=j&-j
        row=rows[bit.bit_length()-1]
        sign=-1 if bit&A else 1
        m+=sign*(row.bit_count()-2*(row&A).bit_count())
        A^=bit
        k=A.bit_count()
        costs[k]=min(costs[k],m)
        if k==1:single[m]+=1
        if k==2:pairs[m]+=1
    assert costs==costs[::-1] and min(costs[1:-1])>0
    d=Counter({k:2*v for k,v in pairs.items()})
    for i,u in single.items():
        for j,v in single.items(): d[i+j]-=u*v
    _,d1,d2=invariants(adj)
    assert (single,d)==(d1,d2)
    return costs[:N//2+1]


def interval_tests(adj,layers):
    """For several starting points check the ancestor intervals and the edge cost between levels."""
    q=len(adj[0])
    R=len(layers)-1
    up={}
    for i in range(1,R+1):
        prev=set(layers[i-1])
        for v in layers[i]: up[v]=adj[v]&prev
    row=layers[-1]
    trials=0
    for start in [0,len(row)//3,len(row)-1]:
        ordered=row[start:]+row[:start]
        for k in sorted({1,2,3,len(row)//2,len(row)-2,len(row)-1,len(row)}):
            A=set(ordered[:k])
            for i in range(R,0,-1):
                layer=layers[i]
                assert sum((x in A)!=(y in A) for x,y in zip(layer,layer[1:]+layer[:1]))<=2
                prev=set().union(*(up[x] for x in A))
                assert sum(len(prev&up[x]) for x in layer if x not in A)<=2*q
                trials+=1
                A=prev
    return trials


def means(p,q):
    """Numerical output for display only. Counts and polynomial checks use integers."""
    Q,r=(q-2,2) if p==3 else (q,p//2)
    odd=p%2 and p>3
    d=2*r if odd else r
    lo,hi=0.,1.
    for _ in range(80):
        t=(lo+hi)/2
        val=1+t**d-(Q-2)*sum(t**j for j in range(1,d))+(2*t**r if odd else 0.)
        if val>0:lo=t
        else:hi=t
    def degree(u):
        low=3 if p==3 else 1
        frac=(Q-2)*(1-1/(1+u**r)**(2 if odd else 1))
        return q*u+(1-u)*(low+frac)
    md=4*q/pi*atan(exp(-acosh(cos(pi/p)/sin(pi/q))))
    assert degree(t)<q<degree(1/t)
    return dict(t=t,graph=degree(t),conjugate=degree(1/t),disk=md)


def main():
    if not __debug__:raise RuntimeError('Please omit -O')
    data=[]
    for p,q,R in [(3,7,6),(4,5,6),(5,4,8),(6,4,7),(7,3,13),(8,3,12),(9,3,10),(10,3,10),(5,5,5),(11,3,10)]:
        adj,layers=layered(p,q,R)
        ref=mirrors(p,q,R)
        f=invariants(adj)
        assert f==invariants(ref)
        trials=interval_tests(adj,layers)
        tiny=1 if q>=5 else 2
        small,_=layered(p,q,tiny)
        cuts=exact_cuts(small)
        assert cuts==exact_cuts(mirrors(p,q,tiny))
        data.append(dict(p=p,q=q,R=R,size=len(adj),finite_mean=sum(map(len,adj.values()))/len(adj),
                         interval_tests=trials,small_ball_size=len(small),small_profile=cuts,
                         D1_times_volume=dict(f[1]),D2_times_volume=dict(f[2]),**means(p,q)))
        print(p,q,R,len(adj),trials,cuts,flush=True)
    Path(__file__).with_name('checks.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n',encoding='utf-8')


if __name__=='__main__': main()

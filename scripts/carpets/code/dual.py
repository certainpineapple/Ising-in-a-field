"""Non-backtracking walks in the periodic dual grid, with time separation of holes."""
from collections import Counter,deque
from fractions import Fraction as F
from pathlib import Path
import json
import gzip
from array import array
import sys

OUT=Path(__file__).resolve().parents[1]/"data"

def dual(k):
    n=3**k
    # Coordinates are the corners of pixels [i,i+1] x [j,j+1].
    # Merge all (s+1)^2 vertices in the closed square of each hole.
    rep=list(range(n*n))
    rank={}
    def cut(x,y,r):
        if not r:
            return
        b=3**(r-1)
        for a in range(3):
            for c in range(3):
                u,v=x+a*b,y+c*b
                if a==c==1:
                    w=u*n+v
                    rank[w]=r-1
                    for i in range(u,u+b+1):
                        for j in range(v,v+b+1):
                            rep[i*n+j]=w
                else:
                    cut(u,v,r-1)
    cut(0,0,k)
    nb={a:Counter() for a in sorted(set(rep))}
    for x in range(n):
        for y in range(n):
            a=rep[x*n+y]
            for b in (rep[((x+1)%n)*n+y],rep[x*n+(y+1)%n]):
                if a!=b:
                    nb[a][b]+=1
                    nb[b][a]+=1
    for v in nb:
        if sum(nb[v].values()) != (4*(3**rank[v]+1) if v in rank else 4):
            raise ArithmeticError('wrong degree')
    # Independent edge check directly on raw pixel boundaries.
    # A horizontal dual edge is present iff the pixels on both sides survive.
    def present(x,y):
        return not any(x//3**a%3==y//3**a%3==1 for a in range(k))
    valid={(x,y) for x in range(n) for y in range(n) if present(x,y)}
    raw={}
    for x in range(n):
        for y in range(n):
            for dx,dy in [(1,0),(0,1)]:
                live=(x,y) in valid and ((x-dy)%n,(y-dx)%n) in valid
                u=rep[x*n+y]
                v=rep[((x+dx)%n)*n+(y+dy)%n]
                if live!=(u!=v):
                    raise ArithmeticError("dual adjacency")
                if live:
                    if (u,v) in raw and raw[u,v]!=(dx,dy,x if dx else y):
                        raise ArithmeticError("parallel-edge direction")
                    raw[u,v]=(dx,dy,x if dx else y)
                    raw[v,u]=(-dx,-dy,x if dx else y)
    return nb,rank,{v for v in nb if v%n==0 or v<n},raw

def automaton(k,export_arcs=False):
    nb,rank,line,raw=dual(k)
    # If distance to a rank-j face is < 2^j it is unique, even in the lift.
    # Keep a single prohibition bit until leaving that open metric ball.
    masks={v:0 for v in nb}
    for j in range(1,k):
        d={v:0 for v in rank if rank[v]==j}
        q=deque(d)
        while q:
            v=q.popleft()
            masks[v]|=1<<j
            if d[v]+1<2**j:
                for w in nb[v]:
                    if w not in d:
                        q.append(w)
                        d[w]=d[v]+1
    zero=0
    def advance(timer,v):
        hit=(1<<rank[v]) if v in rank and rank[v] else 0
        if timer & hit:
            return None
        return (timer & masks[v]) | hit
    states={}
    queue=deque()
    trans=[]
    def add(u,v,w):
        s=(u,v,w)
        if s not in states:
            states[s]=len(states)
            queue.append(s)
        return states[s]
    starts=[]
    for u in sorted(line):
        for v in nb[u]:
            starts.append(add(u,v,advance(zero,v)))
    # Also cover arcs far from the coarse grid lines (circuits with no high face).
    for u in nb:
        for v in nb[u]:
            add(u,v,advance(zero,v))
    while queue:
        u,v,timer=queue.popleft()
        row=[]
        for w,m in nb[v].items():
            if w==u: continue
            a=advance(timer,w)
            if a is not None:
                row.append((add(v,w,a),m))
        trans.append(row)
    n=3**k
    cant={0}
    for _ in range(k):
        cant={3*x+a for x in cant for a in [0,2]}
    def tilt(u,v):
        # A horizontal step crossing an occupied full vertical line. On edges
        # with parallel copies the tilt is identical. The coordinate of a
        # collapsed hole is its lower left corner.
        a,b=u//n,v//n
        x=(a+(3**rank[u] if u in rank else 0))%n
        y=(b+(3**rank[v] if v in rank else 0))%n
        if x in cant and (x+1)%n==b: return 1
        if y in cant and (y+1)%n==a: return -1
        return 0
    for (u,v),(dx,dy,i) in raw.items():
        if tilt(u,v)!=(dx if i in cant else 0):
            raise ArithmeticError("tilt")
    result=(starts,trans,[int(v in line) for u,v,t in states],[tilt(u,v) for u,v,t in states])
    if export_arcs:
        return (*result,[(u,v) for u,v,t in states])
    return result

def verify(k,q,r,scale=10**10,limit=1200):
    import numpy as np
    starts,tr,ends,tilt=automaton(k)
    num=q.numerator
    den=q.denominator*r.numerator*r.denominator
    mult=[num*r.denominator**2, num*r.numerator*r.denominator, num*r.numerator**2]
    W=np.array([mult[a+1] for a in tilt],np.int64)
    # A single dummy f=0 handles empty rows.
    n=len(tr)
    rows=[row or [(n,0)] for row in tr]
    ids=np.array([j for row in rows for j,m in row],np.int64)
    mul=np.array([m for row in rows for j,m in row],np.int64)
    offset=np.array([0]+[len(row) for row in rows[:-1]],np.int64).cumsum()
    deg=max(sum(m for j,m in row) for row in tr)
    end=np.array(ends,np.int64)*scale
    def step(x,terminal):
        mx=int(x.max())
        if (scale+deg*mx)*max(mult)+den+1>=2**63:
            raise ArithmeticError("increase precision using Python integers")
        sums=np.add.reduceat(np.append(x,np.int64(0))[ids]*mul,offset)
        if terminal:
            sums+=end
        return (sums*W+den-1)//den
    f=end*0
    for count in range(1,limit+1):
        g=step(f,True)
        if (f>g).all():
            break
        f=g+max(10,scale//10**7)
    else:
        raise ArithmeticError(('no supersolution',k,q,r,float(f.max())/scale))
    # Check the supersolution with unbounded integers independently of NumPy.
    a=f.tolist()
    if k==5 and q==F(189,1000) and r==F(13,10) and scale==10**10:
        arr=array('q',a)
        if sys.byteorder!='little': arr.byteswap()
        (OUT/'dual_vector.gz').write_bytes(gzip.compress(arr.tobytes(),mtime=0))
    slack=min(den*a[i]-mult[tilt[i]+1]*(scale*ends[i]+sum(m*a[j] for j,m in row))
              for i,row in enumerate(tr))
    if slack<=0:
        raise ArithmeticError("invalid residual")
    L=2**k
    for _ in range(L-1):
        f=step(f,False)
    B=F(max(int(f[i]) for i in starts),scale)
    ratio=4*(3**k+1)*12*B/r**L
    return dict(k=k,q=str(q),r=str(r),states=n,starts=len(starts),max_row=deg,
        iterations=count,scale=scale,denominator=den,minimum_slack=slack,
        B=str(B),ratio=str(ratio),ratio_decimal=float(ratio),ok=bool(ratio<1 and r**L>3))

def check_stored():
    """Verify the witness, including 31 sparse products, with Python integers."""
    starts,tr,ends,tilt=automaton(5)
    vec=array('q')
    vec.frombytes(gzip.decompress((OUT/'dual_vector.gz').read_bytes()))
    if sys.byteorder!='little': vec.byteswap()
    if len(vec)!=len(tr) or min(vec)<=0:
        raise ArithmeticError("vector length or sign")
    v=list(vec)

    # 189/1000 times (10/13,1,13/10), denominator 130000.
    W=[int(F(189,1000)*F(13,10)**t*130000) for t in tilt]
    def apply(y,src):
        return [W[i]*(src*ends[i]+sum(y[j]*m for j,m in row)) for i,row in enumerate(tr)]
    sl=min(130000*b-c for b,c in zip(v,apply(v,10**10)))
    if sl<=0:
        raise ArithmeticError("residual")
    for _ in range(31):
        v=[(z+129999)//130000 for z in apply(v,0)]
    B=F(max(v[i] for i in starts),10**10)
    ratio=976*12*B*F(10,13)**32
    if not (ratio<1 and F(13,10)**32>3):
        raise ArithmeticError("no contraction")
    print('integer check:',len(tr),sl,B,ratio)
    known=json.loads((OUT/'dual.json').read_text(encoding='utf-8'))[-1]
    if known['B']!=str(B) or known['ratio']!=str(ratio) or known['minimum_slack']!=sl:
        raise ArithmeticError("stored data mismatch")

if __name__=='__main__':
    if '--build' in sys.argv:
        OUT.mkdir(exist_ok=True)
        results=[]
        for k,q,r in [(4,F(17,100),F(7,5)),(5,F(189,1000),F(13,10))]:
            ans=verify(k,q,r)
            print(ans,flush=True)
            if not ans["ok"]:
                raise ArithmeticError("no contraction")
            results.append(ans)
        (OUT/'dual.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf-8')
    check_stored()

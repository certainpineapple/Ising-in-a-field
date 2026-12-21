"""Exact tests of the signed shell perturbation and Gram bound. Adapted from tilings-v4/moment_test.py."""
from pathlib import Path
from collections import deque
from itertools import product
from fractions import Fraction as F
from math import comb
import json
from sympy import Matrix, Rational

def sphere(g,o):
    d={o:0}; queue=deque([o])
    while queue:
        v=queue.popleft()
        for w in g[v]:
            if w not in d:
                d[w]=1+d[v];queue.append(w)
    return d

def moments(V,E,o,k,s,signed):
    # Direct configurations. The sign is applied to each occupied site in the marked shell.
    Q=[F(0)]*(len(V)+1)
    M=Q[:]
    for A in product((0,1),repeat=len(V)):
        w=s**sum(A[i]!=A[j] for i,j in E)*(-1)**sum(A[i] for i in signed)
        Q[sum(A)]+=w; M[sum(A)]+=w*(1-2*A[o])
    assert Q[0]==1
    f=[]
    for j in range(k+1):
        f.append(M[j]-sum(Q[t]*f[j-t] for t in range(1,j+1)))
    return [sum(comb(2*n,n-j)*f[j] for j in range(n+1))/4**n for n in range(k+1)]

def test(N,E,o,s):
    g=[[] for _ in range(N)]
    for i,j in E: g[i].append(j);g[j].append(i)
    q=max(map(len,g)); V=range(N); d=sphere(g,o)
    assert len(d)==N
    diam=max(d.values()); k=diam+1
    a=moments(V,E,o,k,s,set())
    # Sum the shortest-path weights, with actual local (not maximum) degrees.
    J=[]; cost={}
    for r in range(k):
        shell=[v for v in V if d[v]==r]
        for v in shell:
            cost[v]=s**len(g[v]) if not r else s**len(g[v])*(s**(-2)-1)/4*sum(
                       cost[w] for w in g[v] if d[w]==r-1)
        J.append(sum(cost[v] for v in shell))
        a1=moments(V,E,o,r+1,s,shell)
        assert a1[:-1]==a[:r+1]
        assert a1[-1]-a[r+1]==J[r]>=s**q*(s**(q-2)*(1-s*s)/4)**r>0
    ntests=0
    for n in range(k):
        bound=F(1)
        for m in range((diam-n)//2+1):
            bound*=J[n+2*m]
            h=Matrix(m+1,m+1,lambda i,j:Rational(a[n+int(i)+int(j)]))
            h1=Matrix(m+1,m+1,lambda i,j:Rational(a[n+int(i)+int(j)+1]))
            assert h.det() >= (h-h1).det() >= Rational(bound)>0
            ntests+=1
    return k,ntests,diam//2

def main():
    if not __debug__:raise RuntimeError('Please omit -O')
    graphs={'path':(11,[(i,i+1) for i in range(10)]),
            'cycle':(10,[(i,(i+1)%10) for i in range(10)]),
            'square_3':(9,[(i,j) for i in range(9) for j in range(i+1,9)
                           if abs(i//3-j//3)+abs(i%3-j%3)==1]),
            'cubic_2':(8,[(i,i^j) for i in range(8) for j in (1,2,4) if i<(i^j)]),
            'irregular':(9,[(i,i+1) for i in range(8)]+[(0,3),(3,6),(5,8),(0,2),(1,5)])}
    out={'graphs':len(graphs),'parameters':['1/3','1/2','4/5'],'shells':0,'gram_pairs':0,
         'largest_matrix':0,'cases':0}
    for name,(N,E) in graphs.items():
        for o in (0,N//2):
            for x in out['parameters']:
                k,l,m=test(N,E,o,F(x))
                out['cases']+=1;out['shells']+=k;out['gram_pairs']+=l
                out['largest_matrix']=max(out['largest_matrix'],m+1)
    Path(__file__).with_name('moment-tests.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)

if __name__=='__main__': main()

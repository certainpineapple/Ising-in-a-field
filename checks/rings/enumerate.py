"""All spin states, independent of the transfer calculation. q_e=exp(-2J_e)=2^(-b_e)."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
def direct(n,edges,v,monitors,order=18):
    N=n*v
    # Minus spins are marked by bits. The third entry denotes log2 inverse bond fugacity.
    masks=[((1<<(v*j+a))|(1<<(v*((j+shift)%n)+b)),w)
           for j in range(n) for a,b,w,shift in edges]
    scale=sum(w for mask,w in masks)
    table={r:[0]*(N+1) for r in (-1,*monitors)}
    for state in range(1<<N):
        j=state.bit_count()
        wt=1<<(scale-sum(w for mask,w in masks if (state&mask).bit_count()==1))
        table[-1][j]+=wt
        for r in monitors:table[r][j]+=wt*(1-2*((state>>r)&1))
    # (1+t)^(N-j)(1-t)^j. Divide odd numerators by t, then substitute t^2=1-x.
    def convert(counts,odd):
        coeff=[0]*(N+1)
        for j,c in enumerate(counts):
            for l in range(j+1):
                for u in range(N-j+1):
                    coeff[u+l]+=c*comb(j,l)*(-1)**l*comb(N-j,u)
        assert not any(coeff[1-odd::2])
        return [sum((-1)**k*comb(l,k)*c for l,c in enumerate(coeff[odd::2]) if l>=k)
                for k in range(order+1)]
    den=convert(table[-1],0)
    assert den[0]==1<<(N+scale)
    ans={}
    for r in monitors:
        num=convert(table[r],1);row=[]
        for k in range(order+1):
            row.append((num[k]-sum((den[l]*row[k-l] for l in range(1,k+1)),F(0)))/den[0])
        assert row[0]==1
        ans[r]=row
    return ans
def test(edges,v,g,dist,stop):
    results=[];old=None
    for n in range(1,stop+1):
        new=direct(n,edges,v,dist)
        if old:
            for r,offset in dist.items():
                delta=[a-b for a,b in zip(new[r],old[r])]
                k=(n-2)*g+offset
                assert k<len(delta) and not any(delta[:k]) and min(delta[k:])>0
                results.append(dict(vertices=n*v,from_n=n-1,root=r,start=k,expected=k,
                                    first=str(delta[k]),last=str(delta[-1])))
        old=new
    return results
if __name__=='__main__':
    data=test([(0,1,1,0),(1,2,2,0),(2,0,1,1),(1,3,1,0),(3,4,2,0)],5,3,{0:3,1:3,2:3,3:4,4:5},4)
    data+=test([(0,1,1,0),(1,0,2,1),(2,0,3,1),(1,2,2,0)],3,2,{0:2,1:2,2:3},5)
    print(len(data),"site/increment checks, exact through degree 18. Leaf on triangle:",
          [(x['start'],x['first']) for x in data if x['root']==4])
    Path(__file__).with_name('increments.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')

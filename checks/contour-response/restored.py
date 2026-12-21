"""Independent finite checks for joining ordinary levels after a modified middle frame.
Only toy geometries are materialized. No inference of limit or priority is intended.
Run with Python 3.10+ without -O.
"""
from collections import deque
from itertools import product
from math import ceil, floor, log2, log, exp
from pathlib import Path
import json


def build(steps):
    """Build each level directly from its mixed radix occupancy test."""
    side = 1
    sites = {(0,0)}
    bonds = set()
    red = {(0,0)}
    for group_no,radices in enumerate(steps):
        b = 1
        for r in radices: b *= r
        def allowed(x,y):
            for r in radices:
                if 0 < x%r < r-1 and 0 < y%r < r-1: return False
                x//=r
                y//=r
            return True
        cells={(x,y) for x in range(b) for y in range(b) if allowed(x,y)}
        def shell(z):return min(z)==0 or max(z)==b-1
        def at(z,v):return (z[0]*side+v[0],z[1]*side+v[1])
        vn={at(z,i) for z in cells for i in sites}
        en={(at(z,i),at(z,j)) for z in cells for i,j in bonds}
        gate=((radices[0]-1,0),(radices[0]-1,1))
        for z in cells:
            for dx,dy in [(1,0),(0,1)]:
                zz=(z[0]+dx,z[1]+dy)
                if zz not in cells:continue
                if shell(z)!=shell(zz) and (z,zz)!=gate:continue
                for i in range(side):
                    pair=((side-1,i),(0,i)) if dx else ((i,side-1),(i,0))
                    assert pair[0] in sites and pair[1] in sites
                    en.add((at(z,pair[0]),at(zz,pair[1])))
        if not group_no:
            rn={x for x in vn if x[0]<=1}
        else:
            rn=set()
            bot,top=1,b-2
            for z in cells:
                x,y=z
                if y in (0,b-1):
                    w=bot if y==0 else top
                    cc=red if x==w else sites if x<w else []
                elif x==0:cc=sites
                else:cc=[]
                rn.update(at(z,i) for i in cc)
        side*=b
        sites,bonds,red=vn,en,rn
    return side,sites,bonds,red


def connected(vertices,bonds):
    start=next(iter(vertices)); unseen=set(vertices)-{start}
    nbr={a:[] for a in vertices}
    for a,b in bonds:
        if a in vertices and b in vertices:
            nbr[a].append(b);nbr[b].append(a)
    q=deque([start])
    while q:
        u=q.popleft()
        for x in nbr[u]:
            if x in unseen:
                unseen.remove(x);q.append(x)
    return not unseen


def verify(steps):
    side,pts,edges,red=build(steps)
    intact={((x,y),z) for x,y in pts for z in [(x+1,y),(x,y+1)] if z in pts}
    assert edges < intact
    assert connected(red,edges) and connected(pts-red,edges)
    assert all((0,y) in red and (side-1,y) not in red for y in range(side))
    cost=sum((a in red)!=(b in red) for a,b in edges)
    intact_cost=sum((a in red)!=(b in red) for a,b in intact)
    full=lambda es:sum(all(((x,y),(x+1,y)) in es for x in range(side-1)) for y in range(side))
    w=2**len(steps)
    assert full(edges)==cost==w
    assert intact_cost>=full(intact)==2**sum(map(len,steps))>w
    # One small hole detects a deleted internal bond, even though its surrounding graph stays connected.
    bad=None
    for a,b in sorted(intact-edges):
        if min(a)>0 and max(a)<side-1 and connected(pts-{a},edges):
            bad=(a,b);break
    assert bad
    return dict(steps=steps,sites=len(pts),width=w,intact_width=full(intact),same_division_on_intact=intact_cost,hole_witness=bad)


def asymptotics(s,m):
    u=floor(m**.5)
    p=max(1,floor(.5*log2(log(log(m+exp(exp(1)))))))
    r=1
    while p+r+ceil((2**r/r)**(1/s))<u:r+=1
    logw=(p+r+m-u)*log(2)
    logl=sum((2+ceil(i**(s-1)))*log(2) for i in range(1,m+1))
    assert p+r<=u-3
    assert logw<2*m-log(4)
    return dict(s=s,m=m,p=p,r=r,restored=m-u,logwidth=logw,
                normalized=logw/logl**(1/s),target=log(2)*(s/log(2))**(1/s))


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    data=dict(restored=[verify(q) for q in [[(3,),(3,3),(3,)],[(4,),(3,3),(4,)],[(4,),(3,3),(3,),(3,)]]],
              scales=[asymptotics(s,m) for s,m in product((1.25,1.5,1.75,2.),(10**3,10**4,10**5))])
    Path(__file__).with_name('restored-checks.json').write_text(json.dumps(data,indent=2),encoding='utf8')
    print(data['restored'])

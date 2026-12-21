"""Finite diagnostics for B26. These tests do not prove a thermodynamic limit."""
from pathlib import Path
import itertools as it
import math
import collections
import json


def groups(b):
    m = (b-1).bit_length()
    out=[]
    for j in range(1,m):
        blocks=[(0,b-1)]
        for _ in range(m-j):
            blocks=[sub for l,h in blocks for sub in [(l,(l+h)//2),((l+h)//2,h)]]
        ij={v:k for k,(l,h) in enumerate(blocks) for v in range(l,h)}
        out.append(ij)
    return out

def placements(ratios):
    # Each vertex is labelled by the child rank in cyclic order at every level.
    vertices={(0,0):()}
    side=1
    for b in ratios:
        rim=[(i,0) for i in range(b-1)]+[(b-1,i) for i in range(b-1)]
        rim += [(b-1-i,b-1) for i in range(b-1)]+[(0,b-1-i) for i in range(b-1)]
        vertices={(x+side*i,y+side*j):path+(k,) for k,(i,j) in enumerate(rim)
                  for (x,y),path in vertices.items()}
        side*=b
    points=list(vertices)
    ids={p:i for i,p in enumerate(points)}
    edges=[(i,ids[q]) for i,(x,y) in enumerate(points) for q in [(x+1,y),(x,y+1)] if q in ids]
    pars=[list(range(len(points)))]
    vols=[1]; widths=[1]; lengths=[16]
    side=volume=1
    for r,b in enumerate(ratios):
        gs=groups(b)
        for j,g in enumerate(gs):
            names={}
            par=[]
            for path in vertices.values():
                side_index,offset=divmod(path[r],b-1)
                tag=(path[r+1:],side_index,g[offset])
                par.append(names.setdefault(tag,len(names)))
            pars.append(par)
            vols.append(volume*(b-1)/2**(len(gs)-j))
            widths.append(2**r)
            lengths.append(16*side*b/2**(len(gs)-j))
        names={}
        pars.append([names.setdefault(path[r+1:],len(names)) for path in vertices.values()])
        volume*=4*(b-1); side*=b
        vols.append(volume); widths.append(2**(r+1)); lengths.append(16*side)
    return points,edges,pars,vols,widths,lengths


def network_tests():
    seen=set()
    min_rel=min_profile=min_macro=100
    nc=nr=0
    samples = [(3,),(4,),(5,),(10,),(13,),(16,),(17,),(31,),(32,),(33,),
               (3,3),(3,4),(4,3),(5,3),(3,5),(3,7),(7,3),(3,3,3),(5,4,3)]
    for ratios in samples:
        pts,edges,pars,vol,wid,length=placements(ratios)
        adj=[{tuple(sorted((p[x],p[y]))) for x,y in edges if p[x]!=p[y]} for p in pars]
        for i,p in enumerate(pars):
            assert all(vol[i]/2<=v<=2*vol[i] for v in collections.Counter(p).values())
            if i:
                assert len(set(zip(pars[i-1],p)))==len(set(pars[i-1]))
                assert 1<=length[i]/length[i-1]<=2
            for h in range(i+1):
                assert vol[i]/vol[h]>=2**(i-h-1)
                assert wid[i]/wid[h]<=2**((i-h+1)/2)*(1+1e-10)
        for t,pt in enumerate(pars):
            cells=collections.defaultdict(list)
            for x,c in enumerate(pt):
                cells[c].append(x)
            regs=[(c,) for c in cells]+list(adj[t])
            for reg in regs:
                nr+=1
                region=[x for c in reg for x in cells[c]]
                for a in (0,1):
                    coords=[pts[x][a] for x in region]
                    assert max(coords)-min(coords)<=length[t]
                for u in range(t+1):
                    representatives={pars[u][x]:x for x in region}
                    n=len(representatives)
                    if not 2<=n<=13: continue
                    keys=list(representatives)
                    units=[representatives[k] for k in keys]
                    pairs=list(it.combinations(range(n),2))
                    tree=tuple((x,y) for x,y in pairs if tuple(sorted((keys[x],keys[y]))) in adj[u])
                    local=[]
                    for i in range(u,t+1):
                        tags=[pars[i][p] for p in units]
                        local.append(tuple((x,y) for x,y in pairs if tags[x]==tags[y]
                                           or tuple(sorted((tags[x],tags[y]))) in adj[i]))
                    channel=tuple(v/wid[u] for v in wid[u:t+1])
                    size=tuple(v/vol[u] for v in vol[u:t+1])
                    sig=(tree,tuple(local),channel,size)
                    if sig in seen: continue
                    seen.add(sig)
                    def cut(m,edges):
                        return sum(((m>>x)^(m>>y))&1 for x,y in edges)
                    for mask in range(1,1<<(n-1)):
                        nc+=1
                        s=min(mask.bit_count(),n-mask.bit_count())
                        k=cut(mask,tree)
                        assert k>0
                        min_rel=min(min_rel,k*n/(channel[-1]*s))
                        for v,pairs_i in enumerate(local):
                            min_profile=min(min_profile,k/channel[v]/min(1,s/size[v]))
                            observed=cut(mask,pairs_i)/size[v]**2
                            expected=s/n*channel[-1]/channel[v]
                            min_macro=min(min_macro,observed/expected)
    assert min(min_rel,min_profile,min_macro)>0
    return dict(ratio_sequences=len(samples),regions=nr,distinct_tests=len(seen),cuts=nc,
                minimum_observed_ratios=[min_rel,min_profile,min_macro])

def oscillation_tests():
    runs=[]
    # The old construction has 2^r bins per layer. No giant exponents are stored.
    for h in range(1,9):
        total=4**h-1
        active=(4**h-1)//3
        assert 3*active == total
        # Each active layer has weighted integral 3/8 up to its last bin.
        # Ignoring the last bin per active layer changes the numerator by <= 1.
        runs.append((total, 3*active/8/(total*math.log(2)),total-2*4**(h-1)+1))
    out=[]
    for theta in (0,.03,.3,.5,1):
        m=10000
        duration=sum(max(math.sqrt(j),min(theta*(2*j+1),2*j+1-math.sqrt(j)))
                     for j in range(1,m))
        avg=(1+duration)/(m*m)
        assert abs(avg-theta)<=2/math.sqrt(m)
        out.append((theta,avg))
    return dict(complete_layers=runs, continuous_active_fraction_at_1e8=out)

if __name__=='__main__':
    data={'finite_cells':network_tests(), 'examples':oscillation_tests()}
    out=json.dumps(data,ensure_ascii=False,indent=2)
    Path(__file__).with_name('result.json').write_text(out+'\n',encoding='utf8')
    print(out)

from itertools import product
# A parent with q children along a side. Work in integer dual coordinates.
# Complete a terminal by all subholes intersecting a straight stem.
def rect(x0,x1,y0,y1): return set(product(range(x0,x1+1),range(y0,y1+1)))
def square(x,y,w): return rect(x,x+w,y,y+w)
def holes(x,y,bs):
    if not bs: return
    w=1
    for b in bs[:-1]: w*=b
    n=bs[-1]
    yield square(x+w,y+w,(n-2)*w)
    for i,j in product(range(n),repeat=2):
        if i in (0,n-1) or j in (0,n-1):yield from holes(x+i*w,y+j*w,bs[:-1])
def check(bs):
    w=1
    for b in bs:w*=b
    v=w//bs[-1]
    hs=list(holes(0,0,bs))
    def full(t):
        for h in hs:
            if h&t:t=t|h
        return t
    inner=full(hs[0]|rect(w//2,w//2,w//2,w-1))
    assert inner<=rect(v,w-v,v,w-1)
    right=full(hs[0]|rect(w//2,w-1,w//2,w//2))
    assert right<=rect(v,w-1,v,w-v)
    k=v//bs[-2]
    for j in range(1,bs[-1]-1):
        stem=full(rect(j*v+v//2,j*v+v//2,1,v//2))
        assert stem<=rect(j*v+k,(j+1)*v-k,1,v-k)
        assert not (stem & inner or stem & right)
    return len(hs)
cases=list(product((3,4),(3,5),(3,4,7,9)))
print('Single and double terminal checks with full hole closures:',len(cases),'cases,',sum(map(check,cases)),'holes')

"""Independent finite checks of the simultaneous strip obstructions. Python >= 3.10.
Each site is a retained pixel centre. Remove only the bonds in a chosen obstruction.
The test keeps every other edge open, including all edges along the seam.
"""
from itertools import combinations, product
from fractions import Fraction
from math import comb

def carpet(radices):
    cells, n = {(0,0)}, 1
    for b in radices:
        cells = {(i*n + x, j*n + y) for x,y in cells
                 for i,j in product(range(b),repeat=2)
                 if i in (0,b-1) or j in (0,b-1)}
        n *= b
    return cells,n

def stack(radices,rows):
    c,n = carpet(radices)
    return {(x,y+k*n) for x,y in c for k in range(rows)}, n

def edges(cells):
    return sorted((x,y,i,j) for x,y in cells for i,j in ((x+1,y),(x,y+1))
                  if (i,j) in cells)

def tester(radices,rows):
    cells, n = stack(radices,rows)
    e = edges(cells)
    adj = {v:[] for v in cells}
    for key in e:
        x,y,i,j = key
        adj[x,y].append(((i,j),key))
        adj[i,j].append(((x,y),key))
    left = {v for v in cells if v[0]==0}
    def blocked(removed):
        seen=set(left)
        todo=list(left)
        while todo:
            v=todo.pop()
            if v[0]==n-1:
                return False
            for w,f in adj[v]:
                if w not in seen and f not in removed:
                    seen.add(w)
                    todo.append(w)
        return True
    return e,blocked

def all_minimal_size_cuts(rows):
    e,blocked=tester([3],rows)
    for d in range(1,len(e)+1):
        cuts=[s for s in combinations(e,d) if blocked(set(s))]
        if cuts:
            print('C1 rows, bonds, minimum, number:',rows,len(e),d,len(cuts))
            assert d==2*rows
            return cuts

def embed(cut,x,y):
    return frozenset((x+i,y+j,x+a,y+b) for i,j,a,b in cut)

def check_substitution(b,rows,base):
    n=3*b
    corridors=[(1,0),(1,n-3)] if rows==1 else [(1,0),(2,n-3),(1,2*n-3)]
    e,blocked=tester([3,b],rows)
    alle=set(e)
    choices=[[embed(s,i*3,y) for s in base[r] for i in range(1,b-1)] for r,y in corridors]
    count=0
    for combo in product(*choices):
        rem=frozenset().union(*combo)
        assert rem <= alle and len(rem)==4*rows and blocked(rem)
        count+=1
    print('b2, rows, simultaneous cuts checked:',b,rows,count)
    return count

def check_corner_seams():
    # Independently check possible shortcut bonds under all 2 x 2 masks.
    # Points in different lanes can be adjacent only through a junction.
    ncases=0
    for a,b in product((3,4,5),(3,4,5,6)):
        c,n=carpet([a,b])
        def label(x,y):
            def address(t):
                u,v=divmod(t,n)
                if v<a: return (True,u)
                if v>=n-a: return (True,u+1)
                return (False,u)
            i,u=address(x)
            j,v=address(y)
            assert i or j
            return ('J' if i and j else 'H' if j else 'V',u,v)
        for m in range(1,16):
            pts={(x+n*i,y+n*j) for i,j in product(range(2), repeat=2)
                 if m & (1<<(i+2*j)) for x,y in c}
            for x,y,s,t in edges(pts):
                u,v=label(x,y),label(s,t)
                if u==v: continue
                if v[0]=='J': u,v=v,u
                assert u[0]=='J' and v[0] in ['H','V']
                _,i,j=v
                assert u[1:] in [(i,j),(i+(v[0]=='H'),j+(v[0]=='V'))]
            ncases+=1
    print('junction/strip neighbourhoods with all masks:',ncases)

def exponent(i,z):
    while True:
        h=1 << (2*((i.bit_length()-1)//2))
        if i<=2*h:
            return (2**i + i**z -1)//(i**z)
        i=4*h-i

if __name__=='__main__':
    base={r:all_minimal_size_cuts(r) for r in (1,2)}
    total=sum(check_substitution(b,r,base) for b,r in product((3,4,5),(1,2)))
    print('total checked simultaneous lane obstructions:', total)
    check_corner_seams()
    for z in (1,2):
        ids=[exponent(i,z) for i in range(1,4**5)]
        for m in range(1,6):
            prefix=ids[:4**m-1]
            assert prefix==prefix[::-1]
        print('s_i with alpha',z,'first 15:',ids[:15])
    w=sum(Fraction(i&(-i),2**(i-1)) for i in range(1,11))
    print('original weighted sum up to r=10:',w,'with tail at most',Fraction(3,128))
    assert w==Fraction(379,128) and w+Fraction(3,128)<3
    print('PASS')

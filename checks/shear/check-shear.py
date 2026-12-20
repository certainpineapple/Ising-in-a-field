"""Direct lift/orbit tests; no stored pressure tables. Python 3."""
from itertools import combinations, product
from math import comb
def class_of(P):
  return min(tuple(sorted((a-x,b-y) for a,b in P)) for x,y in P)
def classify(m,A,B,C,D):
  U=(m+A,m+B);V=(m+C,-m-D)
  W={(i,j):(i*U[0]+j*V[0],i*U[1]+j*V[1])
    for i,j in product(range(-4,5),repeat=2)}
  classes=set()
  for ((i,j),p),((k,l),q) in combinations(W.items(),2):
    if (i*l-j*k)%2==0:continue
    P=[(0,0),p,q]
    span=sum(max(R)-min(R) for R in zip(*P))
    if span<=3*m+m//4:classes.add(class_of(P))
  assert classes=={class_of([(0,0),(x*U[0],x*U[1]),(y*V[0],y*V[1])])
                   for x,y in product((1,-1),repeat=2)}
def ends(m,A,B,C,D):
  if A>C:A,B,C,D=C,D,A,B
  L=m+A;M=m+B;N=m+D;h=C-A
  # Canonical representative by adjugate residues.
  v=L*N+(L+h)*M
  def res(x,y):return ((N*x+(L+h)*y)%v,(M*x-L*y)%v)
  count=0
  for inserted in combinations(range(N+h),h):
    P=[(x,0) for x in range(L+1)]+[(L,y) for y in range(1,M+1)]
    x,y=L,0
    for k in range(N+h):
      if k in inserted:x+=1
      else:y-=1
      P.append((x,y))
    S={res(*p):p for p in P}
    # Only the three endpoints are identified.
    assert len(S)==L+h+M+N-1
    edge=[sum(res(x+dx,y+dy) in S for x,y in S.values())
          for dx,dy in ((1,0),(0,1))]
    assert edge==[L+h,M+N]
    count+=1
  assert count==comb(N+h,h)
  return count
if __name__=='__main__':
  for A,B,C,D in product(range(-2,3),repeat=4):classify(40,A,B,C,D)
  print('short period classes checked on 625 offsets')
  for m in (9,17,25):
    for h in (0,1,2,3):
      S=ends(m,0,h,h,0);R=ends(m,0,0,h,h)
      assert S==comb(m+h,h) and R==comb(m+2*h,h)
      print(m,h,S,R,round(m*(R/S-1),6))
  for A,B,C,D in product(range(-1,2),repeat=4):
    ends(13,A,B,C,D)
    ends(13,B,A,D,C)
  print('both axes checked on 81 offsets')

"""Check the direct coefficients against raw vacancy sets on a 7x7 torus.
No external packages are needed. Occupation degree at most 4 suffices for
the third order of J and D. Width 7 contains every support of diameter 3.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter

n = 7
sites = list(range(n*n))
def nb(i):
    r, c = divmod(i,n)
    return {((r+1)%n)*n+c, ((r-1)%n)*n+c, r*n+(c-1)%n, r*n+(c+1)%n}

neighbors = [nb(i) for i in sites]
def plus(i,j):
    return ((i//n+j//n)%n)*n + (i+j)%n

def ratio(p,q,m=3):
    out = []
    for k in range(m+1):
        out.append((F(p[k])-sum(q[k-i]*out[i] for i in range(k)))/q[0])
    return out

def test(y):
    f = 1/y-1
    partition, occupied = [0]*5, [0]*5
    pair = [[0]*5 for i in sites]
    for k in range(1,5):
        for others in combinations(sites[1:], k-1):
            a = set((0,)+others)
            edges = sum(len(neighbors[i]&a) for i in a)//2
            w = (1+f)**edges
            occupied[k] += w
            for j in a:
                pair[j][k] += w
        partition[k] = occupied[k]*n*n/k
    partition[0] = 1
    density = ratio(occupied,partition)
    J = [[a-b for a,b in zip(ratio(pair[j][1:],occupied[1:]), density)] for j in sites]
    D = [Counter({0:F(1)})]
    for k in range(1,4):
        D.append(Counter())
        for t in range(k):
            for i,v in D[t].items():
                for j in sites:
                    if J[j][k-t]:
                        D[k][plus(i,j)] -= v * J[j][k-t]
    assert D[1][0] == 1 and D[1][1] == -f and D[2][1] == f-2*f**2
    assert D[3][n+1] == -f**4 and D[3][2] == 0
    for k in range(1,4):
        for j, v in D[k].items():
            r,c = divmod(j,n)
            dist = min(r,n-r)+min(c,n-c)
            if 2*dist-1 > k: assert v == 0
    print(y, D[2][1], D[3][n+1], 'ok')

if __name__=='__main__':
    for value in (F(1,4),F(1,2),F(51,100),F(2,3),F(4,5)):
        test(value)

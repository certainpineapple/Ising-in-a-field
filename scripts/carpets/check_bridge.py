"""Finite diagnostics for local normalized moments and the common-prefix bounds.
Test only. The infinite-volume proof is in paper/carpets/frames.tex, not in this program.
"""
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
from fractions import Fraction as F
from math import comb,prod
import itertools
from check_lanes import carpet

spec=spec_from_file_location("frame_recurrence",Path(__file__).parent/'code'/'recurrence.py')
rec=module_from_spec(spec)
spec.loader.exec_module(rec)
def check(data,reason):
    if not data: raise ArithmeticError(reason)
def moments(radices,N):
    sites,L=carpet(radices)
    check(len(sites)==prod(4*(b-1) for b in radices),'volume')
    # Use the exact integer conditioning routine on a supplied set of sites.
    previous=rec.cells
    try:
        rec.cells=lambda m,d:sites
        D=rec.calculate(len(radices),N)
    finally:
        rec.cells=previous
    vals=[1]+[1-2*sum(comb(2*n,n+j)*D[j] for j in range(1,n+1))/comb(2*n,n)
              for n in range(1,N+1)]
    check(all(0<=v<=u for u,v in zip(vals,vals[1:])), 'tail monotonicity')
    return vals,F(L,len(sites))
def main():
    N=4
    rules=[t for j in range(1,5) for t in itertools.product([3,4],repeat=j)]
    rules += [(3,9),(3,9,3),(3,9,4),(3,9,3,3)]
    results={s:moments(s,N) for s in rules}
    count=0
    for t,(big,_) in results.items():
        for m in range(1,len(t)):
            small,delta=results[t[:m]]
            for n in range(1,N+1):
                check(0<=big[n]-small[n]<=4*n*delta,(t,m,n))
                count+=1
    pairs=0
    for a,b in itertools.combinations(rules,2):
        common=0
        for x,y in zip(a,b):
            if x!=y:break
            common+=1
        if not common:continue
        d=results[a[:common]][1]
        for n in range(1,N+1):
            check(abs(results[a][0][n]-results[b][0][n])<=4*n*d,(a,b,n))
            pairs+=1
    for rule in [(3,),(3,9),(3,9,3),(3,9,3,3)]:
        print(rule,'normalized moments',*[str(x) for x in results[rule][0][1:]])
    print(f'PASS. {len(rules)} hierarchies, {count} extension bounds, {pairs} common-prefix bounds. q=1/2.')
if __name__=='__main__':main()

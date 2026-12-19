"""Matrix presentations. Exhaust finite points n <= 3 over GF(2).
The reduced schemes over an algebraic closure, normality and the ideal
of relations require the separate proofs in the manuscript.
"""
from itertools import combinations
from math import comb,prod
from collections import Counter
from functools import cache
def indices(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def rank(rows):
    pivots={}
    for a in rows:
        while a:
            p=a.bit_length()
            if p in pivots:a^=pivots[p]
            else:
                pivots[p]=a
                break
    return len(pivots)

def pf(A,m):
    if not m:return 1
    i=next(indices(m))
    return sum(pf(A,m^(1<<i)^(1<<j)) for j in indices(A[i]&m))%2

def subrank(Z,m):
    return rank(Z[i]&m for i in indices(m))
def isotropic_count(n,r):
    return prod(2**(2*n-i)-2**i for i in range(r))//prod(2**r-2**i for i in range(r))
def alternating(r):
    edges=list(combinations(range(r),2))
    for x in range(1<<len(edges)):
        p=[0]*r
        for k in indices(x):
            i,j=edges[k]
            p[i]|=1<<j;p[j]|=1<<i
        yield p

@cache
def nonsingular(r,alt):
    return sum(rank(p+[v])==r for p in alternating(r) for v in range(1 if alt else 2**r))

def verify(n):
    width=2*n
    space=1<<width
    P=list(range(space))
    swap=[sum(1<<(i^1) for i in indices(a)) for a in P]
    parity=[x.bit_count()%2 for x in P]
    masks=list(range(1<<width))
    pblocks=[sum(3<<(2*i) for i in indices(a)) for a in range(1<<n)]
    def zero_square(Z):
        # Actual square of the matrix with entries of Z followed by J.
        for i in range(width):
            w=0
            for j in indices(swap[Z[i]]):w^=Z[j]
            if w:return False
        return True
    results=Counter()
    exhaustive=0;minors=0
    for p in alternating(width):
        pj=[swap[r] for r in p]
        pp=all(not parity[row&c] for row in pj for c in p)
        for v in P:
            Z=[row^v if v>>i&1 else row for i,row in enumerate(p)]
            valid=pp and not any(parity[r&v] for r in pj)
            assert valid==zero_square(Z)
            exhaustive+=1
            if not valid:continue
            r=rank(Z)
            assert r==rank(p+[v])<=n
            assert (v==0)==all((row>>i)&1==0 for i,row in enumerate(Z))
            assert sum(1<<i for i in range(width) if Z[i]>>i&1)==v
            assert all((p[i]>>j&1)==(subrank(Z,1<<i|1<<j)==2)
                       for i,j in combinations(range(width),2))
            R=[row|(((v>>i)&1)<<width) for i,row in enumerate(p)]+[v]
            cs=[]
            for m in masks:
                h=m.bit_count()
                c=pf(R,m+((h%2)<<width))
                assert c==(subrank(Z,m)==h)
                cs.append(c)
                minors+=1
            assert max(m.bit_count() for m in masks if cs[m])==r
            # All divided contractions on these finite points
            for i in masks:
                contractions=[0]*(n+1)
                for j,A in enumerate(pblocks):
                    if not i&A:contractions[j.bit_count()]^=cs[i|A]
                assert contractions==[cs[i]]+[0]*n
            results['full',r]+=1
            if not v:results['alt',r]+=1
    for mode in ['full','alt']:
        for r in range(n+1):
            assert results[mode,r]==isotropic_count(n,r)*nonsingular(r,mode=='alt')
    print(n,'all pairs',exhaustive,'valid',sum(results['full',r] for r in range(n+1)),'principal minors',minors)
    for mode in ['full','alt']:print(mode,[results[mode,r] for r in range(n+1)])
    return exhaustive,minors

def functional(bound):
    for s in range(1,bound+1):
        if s&(s-1):continue
        assert comb(2*s-1,s)%2
        for j in range(1,s):
            assert comb(s+j-1,j)%2==0
    print('Scalar obstruction parity passed up to s =',bound)
if __name__=='__main__':
    print('Totals',tuple(map(sum,zip(*(verify(n) for n in range(1,4))))))
    functional(1024)

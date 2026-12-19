"""Low-degree checks of section 12 by binary row reduction on defining ideals."""
from itertools import combinations, combinations_with_replacement as powers, permutations, product
from fractions import Fraction
from math import comb
from functools import lru_cache
from root_tests import xor_rank

ONE=frozenset([()])
ZERO=frozenset()
def add(iterable):
    value=set()
    for poly in iterable:value.symmetric_difference_update(poly)
    return frozenset(value)
def mul(a,b):
    return add((tuple(sorted(x+y)),) for x in a for y in b)
def prod(polys):
    p=ONE
    for q in polys:p=mul(p,q)
    return p
def variable(i):return frozenset([(i,)])
def columns(n,d,r,alternate,ordinary):
    # A shape is a multiset of column heights through r.
    counts=0
    for m in product(*(range(d//i+1) if not (alternate and i%2) else (0,) for i in range(1,r+1))):
        if sum(i*v for i,v in enumerate(m,1))!=d:continue
        parts=[sum(m[i:])*(1+ordinary) for i in range(n)]
        s=[n-i for i in range(n)]
        t=[a+b for a,b in zip(s,parts)]
        val=Fraction(prod_int(t),prod_int(s))
        for a,b in combinations(range(n),2):
            val*=Fraction(t[a]**2-t[b]**2,s[a]**2-s[b]**2)
        assert val.denominator==1
        counts+=int(val)
    return counts
def prod_int(xs):
    p=1
    for a in xs:p*=a
    return p
def quotient(degs,rels,d):
    @lru_cache(None)
    def mons(limit,start=0):
        if not limit:return [()]
        return [(i,)+tail for i in range(start,len(degs)) if degs[i]<=limit for tail in mons(limit-degs[i],i)]
    index={m:i for i,m in enumerate(mons(d))}
    def rows():
        for poly in set(rels):
            if not poly:continue
            sizes={sum(degs[i] for i in m) for m in poly}
            assert len(sizes)==1
            e=sizes.pop()
            if e>d:continue
            for m in mons(d-e):
                yield sum(1<<index[tuple(sorted(x+m))] for x in poly)
    return len(index)-xor_rank(rows())
def ring(n,r,alt,ordinary,maxd):
    S=range(2*n)
    degs=[]
    def fresh(q):degs.append(q);return variable(len(degs)-1)
    v=[ZERO if alt or ordinary else fresh(1) for i in S]
    M=[[ZERO for j in S] for i in S]
    for i in S:
        for j in range(i+1-int(ordinary),2*n):
            M[i][j]=M[j][i]=fresh(1 if ordinary else 2)
    eq=[add(mul(M[i][a],M[a^1][j]) for a in S) for i,j in combinations(S,2)]
    if ordinary:
        if r<n and r+1<=maxd:
            for I,J in powers(list(combinations(S,r+1)),2):
                eq.append(add(prod(M[i][j] for i,j in zip(I,perm)) for perm in permutations(J)))
    else:
        @lru_cache(None)
        def pf(I):
            if not I:return ONE
            i=I[0]
            return add(mul(v[i] if j==2*n else M[i][j],pf(tuple(k for k in I if k!=i and k!=j))) for j in I[1:])
        if not alt:eq.extend(add(mul(M[i][a],v[a^1]) for a in S) for i in S)
        for s in range(1,n+1):
            eq.append(add(pf(tuple(i for i in S if i//2 in A)) for A in combinations(range(n),s)))
        for h in range(r+1,min(2*n,maxd)+1):
            eq.extend(pf(I+((2*n,) if h%2 else ())) for I in combinations(S,h))
    vals=[]
    for d in range(maxd+1):
        k=quotient(tuple(degs),eq,d); val=columns(n,d,r,alt,ordinary)
        assert k==val,(n,r,alt,ordinary,d,k,val)
        vals.append(val)
    print('ordinary' if ordinary else ('alternating' if alt else 'invariant'),n,r,vals)
    return len(vals)
def binary_rule(limit):
    # Evaluate the two printed binomial tests, including transition ranks.
    for n in range(1,limit+1):
        needed=[]
        for s in range(1,n+1):
            if s&(s-1):
                assert comb(s,s&-s)%2
            elif 2*s<=n+1:
                assert comb(2*s-1,s)%2
                assert all(not comb(s+j-1,j)%2 for j in range(1,s))
                needed.append(s)
            else:assert 1<=n-s+1<s
        assert needed==[1<<j for j in range(n.bit_length()) if (2<<j)<=n+1]
    print('binomial tests through',limit)
if __name__=='__main__':
    entries=[]
    for n,maxd in [(1,8),(2,7),(3,5),(4,4)]:
        for r in range(n+1):
            entries.append(ring(n,r,False,False,maxd))
            entries.append(ring(n,r,True,False,maxd))
            if n<=3:entries.append(ring(n,r,False,True,{1:6,2:5,3:4}[n]))
    print('TOTAL',len(entries),sum(entries))
    binary_rule(256)

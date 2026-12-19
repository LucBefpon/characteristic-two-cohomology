"""Private local check of the root-string steps in Cor. 9.4.
Integer Euclidean coordinates. Every possible individual partner is tested,
whether or not some cascade realizes it. No table or imported root algorithm.
"""
from math import comb
from itertools import product, combinations

def dot(x, y):
    return sum(a*b for a,b in zip(x,y))

def add(x,y,n=1):
    return tuple(a+n*b for a,b in zip(x,y))

def minus(x):
    return tuple(-a for a in x)

def system(kind,n):
    assert kind in ('B','C','F','G')
    if kind=='G':
        return {v for v in product(range(-2,3),repeat=3)
                if sum(v)==0 and dot(v,v) in (2,6)}
    roots=set()
    for positions in combinations(range(n),2):
        for signs in product((-1,1),repeat=2):
            v=[0]*n
            for i,a in zip(positions,signs):
                v[i]=(2 if kind=='F' else 1)*a
            roots.add(tuple(v))
    for i in range(n):
        for a in (-1,1):
            v=[0]*n
            v[i]=(1 if kind=='B' else 2)*a
            roots.add(tuple(v))
    if kind=='F':
        assert n==4
        roots.update(product((-1,1),repeat=4))
    return roots

def moves(x,a):
    # Non-opposite, nonparallel roots only. Coefficients mod 2.
    assert a not in (x,minus(x))
    p=0
    while add(x,a,-p-1) in R:
        p+=1
    n=0
    while add(x,a,n+1) in R:
        n+=1
        yield n,add(x,a,n),comb(p+n,n)%2

print('system roots signedPartners singletonSteps singletonHigher middleSignTests shiftedTests nonconstant zeroMod2')
for kind,rank in [(l,n) for l in 'BC' for n in range(2,9)]+[('F',4),('G',2)]:
    R=system(kind,rank)
    assert len(R)==({'F':48,'G':12}.get(kind,2*rank*rank))
    partner=ssp=higher=sign=acted=vary=killed=0
    for b in R:
        perp={x for x in R if not dot(x,b)}
        m={x for x in perp if add(x,b) in R}
        if not m: continue
        partner+=1
        singles=perp-m
        assert all(add(x,b,-1) in R for x in m)
        # If two roots are singleton with respect to one possible partner,
        # every intermediate root remains so for this partner.
        for a in singles:
            for x in singles-{a,minus(a)}:
                for j,z,coeff in moves(x,a):
                    ssp+=1
                    higher+=int(j>=2 and coeff)
                    assert z in singles
        for x in m:
            assert dot(x,x)==dot(b,b)
            for y in m-{x,minus(x)}:
                sign+=1
                v=add(x,b)
                z=add(y,b,-1)
                assert not dot(x,y)
                assert dot(v,z)<0 and add(v,z) in R and add(v,z,-1) not in R
            for d in (-1,1):
                shifted=add(x,b,d)
                assert list(moves(shifted,tuple(-d*t for t in b)))==[(1,x,1),(2,add(x,b,-d),1)]
                for a in singles:
                    acted+=1
                    lhs=list(moves(shifted,a))
                    rhs=list(moves(x,a))
                    assert all(z not in (b,minus(b)) and add(z,b,-d) in m for j,z,c in lhs)
                    assert [(j,z) for j,z,c in lhs if c]==[(j,add(z,b,d)) for j,z,c in rhs if c]
                    vary+=int(any(c for _,_,c in lhs))
                    killed+=int(any(not c for _,_,c in rhs))
                    assert all(j==1 for j,_,c in lhs if c)
    print(kind+str(rank),len(R),partner,ssp,higher,sign,acted,vary,killed)

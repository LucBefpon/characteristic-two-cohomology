"""A second low-degree check by root weight; no full cochain matrices required.
Negative Borel in a simply connected group. For the weight 2 lambda, only
check the piece of Sym^2(U^*) of that weight. In these cases 2 lambda itself
is not a root. Thus there is no toral summand and no one-cochain of that
weight. Cartan terms in the differential cancel because 2 lambda is even.
"""
from commutator import *
from itertools import combinations_with_replacement

def test(A,t,n,j,expected):
    K,eta,L=data(A)
    assert eta[j-1]==2
    w=e(n,j-1)
    target=tuple(2*a for a in w)
    R=set(positive(A)); Rall=roots(A)
    assert all(mul(r,A)!=target for r in R)
    roots_at_weight=[r for r in R if mul(r,A)==w]
    assert len(roots_at_weight)==expected-1
    assert not set(roots_at_weight).intersection(K)
    pairs=[(a,b) for a,b in combinations_with_replacement(sorted(R),2) if mul(add(a,b),A)==target]
    # Triples from the Chevalley bracket, with multiplicity
    # cancellations done by symmetric difference. Monomials may have repeated factors.
    @lru_cache(None)
    def dv(r):
        terms=[]
        for a in R:
            b=submul(r,1,a)
            if b not in R or a>=b:continue
            p=0
            while submul(b,p+1,a) in Rall:p+=1
            if (p+1)%2:terms.append((a,b))
        return terms
    pivots={}
    for a,b in pairs:
        image=set()
        for c,r in [(a,b),(b,a)]:
            for i,l in dv(c):
                image.symmetric_difference_update([tuple(sorted((i,l,r)))])
        while image:
            pivot=max(image)
            if pivot in pivots:image.symmetric_difference_update(pivots[pivot])
            else:pivots[pivot]=image.copy();break
    dim=len(pairs)-len(pivots)
    assert dim==expected,(n,t,j,expected,dim)
    print(f'{t}{n} 2w{j} : positive roots at w{j}={expected-1}, pairs={len(pairs)}, rank in degree two={len(pivots)}, dimension={dim}')
    return dim

def run():
    tests=[]
    for t,n in [('D',4),('D',5),('E',6)]+[('A',2*m-1) for m in range(3,13)]:
        A=cartan(t,n)
        if (t,n)==('D',4):tests.extend(test(A,t,n,j,1) for j in [1,3,4])
        for name,orb in folds(t,n):
            F=fold(A,orb,name)
            d=len(orb)
            j={'B':d,'G':1,'F':4,'C':2}[name]
            tests.append(test(F,name,d,j,1 if name=='B' else 2))
    print(f'{len(tests)} weight spaces tested, all passed.')
if __name__=='__main__':run()

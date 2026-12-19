"""Low-degree comparison of the presentations in §12 with the independent Weyl dimension sum."""
from root_data import *
from itertools import permutations
from collections import Counter
from pathlib import Path
import json

def addterms(ts):
    f=set()
    for m in ts:
        if any(i is None for i in m):continue
        u=tuple(sorted(m))
        if u in f:f.remove(u)
        else:f.add(u)
    return frozenset(f)

def pf(S,P):
    if len(S)==0:return [()]
    return [(P(S[0],S[i]),)+t for i in range(1,len(S)) for t in pf(S[1:i]+S[i+1:],P)]

@lru_cache(None)
def structure(n):
    N=2*n
    I=tuple(range(N))
    pairs={x:i+N for i,x in enumerate(combinations(I,2))}
    def p(i,j):
        if i==j:return None
        if i==N or j==N:return min(i,j)
        return pairs[tuple(sorted((i,j)))]
    c={J:addterms(pf(J+((N,) if len(J)%2 else ()),p)) for size in range(1,N+1) for J in combinations(I,size)}
    mat=[addterms([(p(i,h),p(h^1,j)) for h in I]) for i,j in combinations(I,2)]
    vec=[addterms([(p(i,h),h^1) for h in I]) for i in I]
    sc=[]
    for b in range(1,n+1):
        sc.append(addterms(t for A in combinations(range(n),b) for t in c[tuple(y for a in A for y in (2*a,2*a+1))]))
    return vec,mat,sc,c

def equations(n,r,case,limit):
    N=2*n
    I=tuple(range(N))
    if case!='symmetric':
        vec,mat,sc,c=structure(n)
        if case=='alternating':
            v=0;vec=[]
        else:v=N
        gens=[(1,1,vec),(0,2,mat)]
        for i,g in enumerate(sc):gens.append((0,i+1,[g]))
        for k in range(r+1,min(N,limit)+1):
            if k%2 and not v:continue
            gens.append((k%2,k//2,[c[J] for J in combinations(I,k)]))
        return v,tuple(range(N,N+N*(N-1)//2)),gens
    idx={p:i for i,p in enumerate(combinations_with_replacement(I,2))}
    def a(i,j):return idx[min(i,j),max(i,j)]
    mat=[addterms([(a(i,h),a(h^1,j)) for h in I]) for i,j in combinations(I,2)]
    gens=[(2,0,mat)]
    if r<n and r+1<=limit:
        subs=list(combinations(I,r+1))
        gens.append((r+1,0,[addterms([tuple(a(i,j) for i,j in zip(R,t)) for t in permutations(C)]) for R,C in combinations_with_replacement(subs,2)]))
    return len(idx),(),gens

class RowBasis:
    def __init__(self):
        self.pivots={}
    def push(self,x):
        while x:
            key=max(x)
            if key not in self.pivots:
                self.pivots[key]=x
                return True
            x=x^self.pivots[key]
        return False

def hilbert(n,r,case,limit):
    v,p,gen=equations(n,r,case,limit)
    from math import comb
    def c(x,y):return comb(x+y-1,y) if y else 1
    dims=[0]*(limit+1)
    minimal=Counter()
    for q in range(limit+1):
        for b in (range(q//2+1) if p else [0]):
            a=q-2*b
            total=c(v,a)*c(len(p),b)
            if not total:continue
            space=RowBasis()
            for d,e,polys in sorted(gen,key=lambda x:x[0]+2*x[1]):
                if d>a or e>b:continue
                for m in combinations_with_replacement(range(v),a-d):
                    for t in combinations_with_replacement(p,b-e):
                        for f in polys:
                            if space.push(frozenset(tuple(sorted(m+t+x)) for x in f)) and d==a and e==b:
                                minimal[a,b]+=1
            dims[q]+=total-len(space.pivots)
    return dims,dict((str(x),y) for x,y in sorted(minimal.items()))

def pred(R,r,case,limit):
    L=[i for i in range(r) if (case!='alternating' or (i+1)%2==0)]
    dims=[0]*(limit+1)
    for v in product(*(range(1+limit//(i+1)) for i in L)):
        wt=vecsum([scale(a,R.base[i]) for a,i in zip(v,L)],R.n)
        d=dot(wt,R.eta)
        if d>limit:continue
        dim=R.dim(scale(2 if case=='symmetric' else 1,wt))
        assert dim.denominator==1
        dims[d]+=int(dim)
    return dims

def test():
    out=[]
    for n in range(1,6):
        R=Roots('C'+str(n))
        for case in ('invariants','alternating','symmetric'):
            limit=({1:8,2:7,3:5,4:4,5:3} if case=='symmetric' else {1:10,2:10,3:7,4:6,5:5})[n]
            for r in range(0,n+1):
                dims,minimal=hilbert(n,r,case,limit)
                target=pred(R,r,case,limit)
                print(n,r,case,dims,minimal,flush=True)
                assert dims==target,(n,r,case,dims,target)
                if r==n and case=='invariants' and n>=3:
                    assert minimal.get('(1, 1)')==2*n
                    assert minimal.get('(0, 1)')==1
                    assert minimal.get('(0, 2)')==n*(2*n-1)
                out.append([n,r,case,dims,minimal])
    Path('matrix-checks.json').write_text(json.dumps(out,indent=1)+'\n')
    print('TOTAL',len(out),'presentations,',sum(len(row[-2]) for row in out),'Hilbert coefficients')

if __name__=='__main__':test()


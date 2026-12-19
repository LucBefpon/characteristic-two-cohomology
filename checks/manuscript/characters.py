"""Independent weight-space check of Theorem B over F2.
Test even dominant weights. Weyl symmetry handles their orbits.
Odd torus weights are contractible by the elementary toral homotopy.
Use Chevalley brackets and sparse elimination on the cochain side.
On the prediction side use Freudenthal recursion and check the sums
against the Weyl dimension formula. Standard library only.
"""
from commutator import *
from itertools import combinations_with_replacement, product
from collections import defaultdict, Counter
from functools import cache
import sys
def invert(A):
    n=len(A)
    M=[list(map(Fraction,row+e(n,i))) for i,row in enumerate(A)]
    for i in range(n):
        row=M[i]=[x/M[i][i] for x in M[i]]
        for j in range(n):
            if i!=j:M[j]=list(submul(M[j],M[j][i],row))
    return tuple(tuple(r[n:]) for r in M)
def simple(type_n):
    t,n=type_n[0],int(type_n[1:])
    if t in 'ADE':return cartan(t,n)
    x,rank={'B':('D',n+1),'C':('A',2*n-1),'G':('D',4),'F':('E',6)}[t]
    if t=='B' and n==2:return ((2,-2),(-1,2))
    return fold(cartan(x,rank),dict(folds(x,rank))[t],t)
def lengths(A):
    D=[Fraction(1)]+[None]*(len(A)-1)
    while any(x is None for x in D):
        unknown=D.count(None)
        for i,r in enumerate(A):
            if D[i] is None:continue
            for j,x in enumerate(r):
                if x:D[j]=D[i]*A[j][i]/x
        if D.count(None)==unknown:D[D.index(None)]=Fraction(1)
    D=tuple(int(x/min(D)) for x in D)
    assert all(A[i][j]*D[j]==A[j][i]*D[i] for i in range(len(A)) for j in range(len(A)))
    return D

class Test:
    def __init__(self,t,Ain=None,lattice=None):
        self.name=t
        self.ad=t.endswith('ad')
        A=self.A=Ain or simple(t.removesuffix('ad'))
        n=self.n=len(A)
        self.zero=(0,)*n
        self.D=lengths(A)
        self.inv=invert(A)
        self.rt=roots(A)
        self.K,self.eta,_=data(A)
        self.pos=positive(A)
        # x_r is dual to E_{-r}; its weight is r.
        V=[self.zero]*n+sorted(self.rt)
        self.wfund=[mul(r,A) for r in V]
        self.wactual=V if self.ad else self.wfund
        if lattice is not None:
            # Rows of lattice are the new X*(T) basis in fundamental weights.
            assert not self.ad
            Li=invert(lattice)
            rows=[mul(w,Li) for w in self.wfund]
            assert all(z.denominator==1 for row in rows for z in row)
            self.wactual=[tuple(map(int,row)) for row in rows]
        self.mask=[bits(w) for w in self.wactual]
        self.byparity=defaultdict(list)
        for i,b in enumerate(self.mask):self.byparity[b].append(i)
        self.vmap={r:i for i,r in enumerate(V)}
        self.d=[set() for _ in V]
        for j in range(n):self.d[j].add((j,j))
        for r,c in self.rt.items():
            p=self.vmap[r]
            for i,a in enumerate(self.wactual[p]):
                if a%2:self.d[p].add((i,p))
            if r in self.pos:
                h=tuple(dot(r0,c) for r0 in A) if self.ad else c
                if lattice is not None:h=tuple(dot(row,c) for row in lattice)
                for i,a in enumerate(h):
                    if a%2:self.d[i].add(tuple(sorted((p,self.vmap[neg(r)]))))
        for a,b in combinations(sorted(self.rt),2):
            s=add(a,b)
            if s not in self.rt:continue
            p=0
            while submul(b,p+1,a) in self.rt:p+=1
            if not p%2:self.d[self.vmap[s]].add((self.vmap[a],self.vmap[b]))
        for k,terms in enumerate(self.d):
            assert all(add(self.wfund[i],self.wfund[j])==self.wfund[k] for i,j in terms)
            check=set()
            for m in terms:check^=self.diff(m)
            assert not check
        self.dfac={a:sum(x*y*d for x,y,d in zip(a,mul(a,A),self.D))//2 for a in self.pos}
        self.rho=(1,)*n

    def diff(self,m):
        row=set()
        for i,a in enumerate(m):
            if i and a==m[i-1]:continue
            if m.count(a)%2==0:continue
            rest=m[:i]+m[i+1:]
            for pair in self.d[a]:
                v=tuple(sorted(rest+pair))
                if v in row:row.remove(v)
                else:row.add(v)
        return row

    def groups(self,q):
        if not q:return {self.zero:[()]}
        spaces=defaultdict(list)
        for m in combinations_with_replacement(range(len(self.d)),q-1):
            b=0
            for i in m:b^=self.mask[i]
            possibles=self.byparity.get(b,())
            if not possibles or (m and possibles[-1]<m[-1]):continue
            partial=self.zero
            for i in m:partial=add(partial,self.wfund[i])
            for v in possibles:
                if m and v<m[-1]:continue
                wt=add(partial,self.wfund[v])
                if min(wt)<0:continue
                assert not bits(wt)
                spaces[tuple(i//2 for i in wt)].append(m+(v,))
        return spaces

    def rk(self,monos):
        pivot={}
        for m in monos:
            row=self.diff(m)
            while row:
                p=max(row)
                if p in pivot:row^=pivot[p]
                else:pivot[p]=row;break
        return len(pivot)

    @cache
    def root_coords(self,v):
        return mul(v,self.inv)
    def in_roots(self,v):return all(a.denominator==1 for a in self.root_coords(v))
    def below(self,a,b):
        s=self.root_coords(submul(b,1,a))
        return min(s)>=0 and all(i.denominator==1 for i in s)
    @cache
    def dom(self,w):
        while min(w)<0:
            i=next(i for i,x in enumerate(w) if x<0)
            w=submul(w,w[i],self.A[i])
        return w
    @cache
    def orbit(self,w):
        stack=[w];seen={w}
        for a in stack:
            for i,x in enumerate(a):
                if x:
                    b=submul(a,x,self.A[i])
                    if b not in seen:seen.add(b);stack.append(b)
        return len(seen)
    def norm(self,v):return sum(x*y*d for x,y,d in zip(self.root_coords(v),v,self.D))
    def weyl_dim(self,v):
        a=add(v,self.rho)
        return prod(Fraction(dot(a,self.rt[r]),sum(self.rt[r])) for r in self.pos)
    @cache
    def mult(self,lam,wt):
        if wt==lam:return 1
        if not self.below(wt,lam):return 0
        limit=self.norm(lam)-self.norm(wt)
        total=0
        for a in self.pos:
            da=self.dfac[a]
            h=dot(wt,self.rt[a])
            v=wt
            j=1
            while 2*da*j*(h+j)<=limit:
                v=add(v,mul(a,self.A))
                total+=2*da*(h+2*j)*self.mult(lam,self.dom(v))
                j+=1
        den=self.norm(add(lam,self.rho))-self.norm(add(wt,self.rho))
        ans=Fraction(total,den)
        assert ans.denominator==1 and ans>0,(self.name,lam,wt,total,den)
        return int(ans)
    def top(self,q):
        for w in product(*(range(q//x+1) for x in self.eta)):
            if dot(w,self.eta)!=q:continue
            if self.ad and not self.in_roots(w):continue
            star=neg(w)
            for r in self.K:
                star=submul(star,dot(star,self.rt[r]),mul(r,self.A))
            if star==w:yield w
    def verify(self,maxq):
        prev=Counter()
        total=0
        nonempty=0
        dims=[]
        for q in range(maxq+1):
            spaces=self.groups(q)
            ranks=Counter()
            for w,mons in spaces.items():ranks[w]=self.rk(mons)
            tops=list(self.top(q))
            dim=sum(self.weyl_dim(w) for w in tops)
            count=0
            for w in set(spaces)|set(prev):
                actual=len(spaces.get(w,()))-prev[w]-ranks[w]
                expect=sum(self.mult(l,w) for l in tops)
                assert actual==expect,(self.name,q,w,actual,expect,tops)
                if actual:
                    count+=self.orbit(w)*actual
                    nonempty+=1
                total+=1
            assert count==dim,(self.name,q,count,dim,tops)
            dims.append(count);prev=ranks
        print(f"{self.name} q=0..{maxq} weight tests={total} nonzero={nonempty} dims={dims}",flush=True)
        for m in [self.dom,self.mult,self.root_coords,self.orbit]:m.cache_clear()
        return total,nonempty

cases={'A1':8,'A1ad':8,'A2':8,'A2ad':7,'A3':7,'A3ad':6,'A4':5,'A5':4,'A5ad':4,'A6':4,'A7':4,'B2':6,'B3':5,'B3ad':5,'B4':4,'B5':4,'C2':7,'C2ad':6,'C3':5,'C4':4,'C5':4,'D4':5,'D4ad':4,'D5':4,'D6':4,'G2':7,'F4':4,'E6':4,'E7':3,'E8':3}
if __name__=='__main__':
    todo=dict(t.split(':') for t in sys.argv[1:]) if len(sys.argv)>1 else cases
    matches=[Test(t).verify(int(maxq)) for t,maxq in todo.items()]
    print(f"Passed in {len(matches)} root data. Total and nonempty dominant-weight tests: {tuple(map(sum,zip(*matches)))}.")

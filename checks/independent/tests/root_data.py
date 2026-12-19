"""Finite root calculations for the audit. No manuscript data or previous code used to build the systems."""
from collections import defaultdict
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
from fractions import Fraction
from math import prod

def vadd(u,v):return tuple(a+b for a,b in zip(u,v))
def vsub(u,v):return tuple(a-b for a,b in zip(u,v))
def scale(s,u):return tuple(s*a for a in u)
def opp(u):return tuple(-a for a in u)
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def vsum(us):return tuple(map(sum,zip(*us)))
def lin(v,m):return tuple(sum(x*y for x,y in zip(v,col)) for col in zip(*m))
def bits(v):return sum((a&1)<<i for i,a in enumerate(v))
def binary_rank(cols):
    echelon={}
    for y in cols:
        while y:
            i=y.bit_length()
            if i not in echelon:
                echelon[i]=y
                break
            y^=echelon[i]
    return len(echelon)
def vecsum(vs,n):
    out=[0]*n
    for v in vs:
        for i,a in enumerate(v):out[i]+=a
    return tuple(out)
def labels(maxn=8):
    return [L+str(r) for L,minn in (('A',1),('B',2),('C',2),('D',4)) for r in range(minn,maxn+1)] + ['E6','E7','E8','F4','G2']

def cartan(label):
    L,n=label[0],int(label[1:])
    a=[[2*(i==j) for j in range(n)] for i in range(n)]
    def edge(i,j,p=1,q=1):
        a[i-1][j-1]=-p
        a[j-1][i-1]=-q
    if L=='E':
        edge(1,3);edge(2,4)
        for i in range(3,n):edge(i,i+1)
    elif L=='D':
        for i in range(1,n-1):edge(i,i+1)
        edge(n-2,n)
    else:
        for i in range(1,n):edge(i,i+1)
        if L=='B' and n>1:edge(n-1,n,2,1)
        if L=='C' and n>1:edge(n-1,n,1,2)
        if L=='F':edge(2,3,2,1)
        if L=='G':edge(1,2,1,3)
    return tuple(map(tuple,a))

class Roots:
    def __init__(self,label):
        self.label=label
        self.mat=cartan(label)
        self.tr=tuple(zip(*self.mat))
        n=self.n=len(self.mat)
        self.indices=frozenset(range(n))
        self.base=tuple(tuple(int(i==j) for i in range(n)) for j in range(n))
        self.zero=(0,)*n
        co=self.co=dict(zip(self.base,self.base))
        todo=list(self.base)
        while todo:
            a=todo.pop()
            for i,e in enumerate(self.base):
                x=vsub(a,scale(dot(a,self.tr[i]),e))
                z=vsub(co[a],scale(dot(self.mat[i],co[a]),e))
                if x in co:
                    assert co[x]==z
                else:
                    co[x]=z
                    todo.append(x)
        self.pos=tuple(sorted((a for a in co if min(a)>=0),key=lambda a:(sum(a),a)))
        self.roots=tuple(sorted(co))
        self.support={a:sum(1<<i for i,x in enumerate(a) if x) for a in self.roots}
        self.wt={a:lin(a,self.mat) for a in co}
        assert len(self.roots)==2*len(self.pos)
        self.heights=vsum([co[a] for a in self.pos])
        self.G=len(self.pos)
        self.K=self.cascade(self.pos)
        self.eta=vsum([co[b] for b in self.K])
        self.longest=self.wlong(self.indices)
        assert all(self.action(self.longest,a)==self.cascade_action(self.K,a) for a in self.roots)
        self.opposition=tuple(self.base.index(opp(v)) for v in self.longest)
        self.rootcols={a:i for i,a in enumerate(self.roots)}
        self._brackets={}
        self.splits=defaultdict(list)
        for a,b in combinations(self.roots,2):
            c=vadd(a,b)
            if c in co:
                steps=0
                x=vsub(b,a)
                while x in co:
                    steps+=1
                    x=vsub(x,a)
                if steps%2==0:
                    self._brackets[a,b]=self._brackets[b,a]=c
                    self.splits[c].append((a,b))
        self.pairings={(a,b):dot(self.wt[a],co[b]) for a in co for b in co}
    def action(self,w,a):return lin(a,w)
    def product(self,w,u):return tuple(self.action(w,a) for a in u)
    def wlong(self,I):
        # Increase length using simple roots until no positive image remains in I.
        w=self.base
        lengths=0
        while True:
            for i in sorted(I):
                if min(w[i])>=0:
                    w=tuple(vsub(v,scale(self.mat[j][i],w[i])) for j,v in enumerate(w))
                    lengths+=1
                    break
            else:break
        assert lengths==sum(not any(a[j] for j in self.indices-I) for a in self.pos)
        return w
    def pair(self,a,b):return dot(self.wt[a],self.co[b])
    def cascade(self,positives):
        # A longest-height root is highest in a component. Its perpendicular subsystem may be disconnected.
        r=set(positives)
        out=[]
        while r:
            beta=max(r,key=lambda a:(sum(a),a))
            out.append(beta)
            r={a for a in r if not self.pair(a,beta)}
        for a,b in combinations(out,2):
            assert not self.pair(a,b) and vadd(a,b) not in self.co and vsub(a,b) not in self.co
        return tuple(out)
    def cascade_action(self,K,a):
        for b in K:a=vsub(a,scale(self.pair(a,b),b))
        return a
    def dim(self,wt):
        return Fraction(prod(sum(b)+dot(wt,b) for a in self.pos for b in [self.co[a]]),prod(sum(self.co[a]) for a in self.pos))
    def dual(self,wt):return tuple(wt[j] for j in self.opposition)
    def mweights(self):
        return [tuple(int(j in (i,x)) for j in range(self.n)) for i,x in enumerate(self.opposition) if i<=x]
    def isog(self,form):
        if form=='sc':
            return self.wt,self.co
        if form=='ad':
            return {a:a for a in self.roots},{a:lin(c,self.tr) for a,c in self.co.items()}
        raise ValueError(form)
    def adrank(self,K,form):
        alph,cor=self.isog(form)
        # Cartan columns and Chevalley root columns of [sum E_-beta,-].
        r=self.rootcols
        cols=[]
        for j in range(self.n):
            cols.append(sum(1<<(self.n+r[opp(b)]) for b in K if alph[b][j]%2))
        for a in self.roots:
            x=0
            for b in K:
                if b==a:x^=bits(cor[b])
                elif (a,opp(b)) in self._brackets:x^=1<<(self.n+r[self._brackets[a,opp(b)]])
            cols.append(x)
        for c in cols:
            y=0
            while c:
                low=c&-c
                y^=cols[low.bit_length()-1]
                c-=low
            assert not y
        return binary_rank(cols)
    def labels(self):
        for mask in range(1<<self.n):
            J=frozenset(j for j in self.indices if mask>>j&1)
            if any(self.opposition[j] not in J for j in J):continue
            wj=self.wlong(J)
            w=self.product(self.longest,wj)
            if any(w[j]!=self.base[j] for j in J):continue
            images={a:self.action(w,a) for a in self.roots}
            fixed={a for a,b in images.items() if a==b}
            assert fixed=={a for a in self.roots if self.support[a]&~mask==0}
            K=self.cascade([a for a in self.pos if images[a]==opp(a)])
            assert all(self.cascade_action(K,e)==w[j] for j,e in enumerate(self.base))
            omega={self._brackets[a,b] for a,b in images.items() if (a,b) in self._brackets}
            yield J,w,K,images,fixed,omega
    def eigenform(self,wt):
        # Weyl group orbit on the weight lattice via simple reflections.
        todo=[wt]
        seen={wt}
        while todo:
            u=todo.pop()
            for i,m in enumerate(u):
                if not m:continue
                v=vsub(u,scale(m,self.mat[i]))
                if v not in seen:
                    seen.add(v);todo.append(v)
        return seen

if __name__=='__main__':
    for label in labels():
        R=Roots(label)
        print(label,R.G,len(R.K),''.join(str(i+1) for i in R.opposition),R.eta)


from functools import lru_cache
from itertools import combinations
def plus(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def minus(x,y): return tuple(a-b for a,b in zip(x,y))
def integer(v):return sum((x%2)<<i for i,x in enumerate(v))
def rank(rows):
    piv={}
    for r in rows:
        while r:
            i=r.bit_length()
            if i in piv:r^=piv[i]
            else:piv[i]=r;break
    return len(piv)
class Roots:
    def __init__(self,t,n):
        self.t=t
        self.n=n
        self.d=d=([1]*n if t in "ADE" else [2]*(n-1)+[1] if t=="B" else [1]*(n-1)+[2] if t=="C" else [2,2,1,1] if t=="F" else [1,3])
        self.e=e=[tuple(int(i==j) for i in range(n)) for j in range(n)]
        br={"D":n-3,"E":2}.get(t,n-2)
        b=[[2*d[i]*int(i==j) for j in range(n)] for i in range(n)]
        for j in range(1,n):
            i=j-1 if j<n-1 else br
            b[i][j]=b[j][i]=-max(d[i],d[j])
        @lru_cache(None)
        def prod(x):return [sum(a*c for a,c in zip(row,x)) for row in b]
        def ip(x,y):return sum(a*c for a,c in zip(prod(x),y))
        self.ip=ip
        self.pair=lambda x,y:2*ip(x,y)//ip(y,y)
        self.cor=lambda x:tuple(2*a*c//ip(x,x) for a,c in zip(x,d))
        def flip(x,y):
            m=self.pair(x,y)
            return tuple(a-m*c for a,c in zip(x,y))
        self.flip=flip
        R=set(e);q=list(e)
        for x in q:
            for y in e:
                z=flip(x,y)
                if z not in R:R.add(z);q.append(z)
        self.R=R
        self.P=set(x for x in R if sum(x)>0)
        self.K=self.cascade(self.P)
        self.el={x:i for i,x in enumerate(sorted(R),n)}
        self.eta=lambda x:sum(self.pair(x,y) for y in self.K)
        assert sum(self.eta(x) for x in self.P)==len(self.P)+len(self.K)
        assert self.op(self.K,self.P)==R-self.P
        assert all(self.eta(x)==2 for x in self.P if min(self.pair(x,y) for y in e)>=0)
    def cascade(self,S):
        K=[]
        while S:
            x=max(S,key=sum);K.append(x)
            S={y for y in S if self.ip(x,y)==0}
        return K
    def act(self,K,x):
        for y in K:x=self.flip(x,y)
        return x
    def op(self,K,S):return {self.act(K,x) for x in S}
    def coef(self,x,y):
        if plus(x,y) not in self.R:return 0
        a=1
        while minus(y,x) in self.R:a+=1;y=minus(y,x)
        return a%2
    def test(self):
        n=self.n;e=self.e;R=self.R;P=self.P;ip=self.ip;pair=self.pair
        longest={x:self.act(self.K,x) for x in R}
        counts=[]
        for mask in range(2**n):
            J=[x for i,x in enumerate(e) if mask>>i&1]
            if {neg(longest[x]) for x in J}!=set(J):continue
            Pj={x for x in P if integer(tuple(int(a>0) for a in x)) & ~mask == 0}
            Kj=self.cascade(Pj)
            if any(longest[self.act(Kj,x)]!=x for x in J):continue
            W={x:longest[self.act(Kj,x)] for x in R}
            fixed={x for x in R if x==W[x]}
            K=self.cascade({x for x in P if W[x]==neg(x)})
            p=(len(R)-len(fixed))//2
            assert fixed==Pj|{neg(x) for x in Pj}
            assert all(self.act(K,x)==W[x] for x in R)
            assert len(Pj)+len(Kj)==len(P)+len(self.K)-p-len(K)
            triples={x:[b for b in K if plus(x,b) in R] for x in fixed}
            assert all(len(L)<=1 for L in triples.values())
            mid={x:bs[0] for x,bs in triples.items() if bs}
            single=fixed-mid.keys()
            assert all(plus(x,y) not in mid for x in single for y in single)
            for x,b in mid.items():
                for a in single:
                    for t in [b,neg(b)]:
                        assert self.coef(a,x)==self.coef(a,plus(x,t))
                        if self.coef(a,x):assert mid[plus(a,x)]==b
            for x,y in combinations(mid,2):
                if x==neg(y):continue
                assert not ip(x,y)
                b,c=mid[x],mid[y]
                for a in [b,neg(b)]:
                    for d in [c,neg(c)]:
                        coef=self.coef(plus(x,a),plus(y,d))
                        if a!=neg(d):assert not coef
                        else:assert coef==self.coef(plus(x,d),plus(y,a))
            for sc in [False,True]:
                C=lambda x:integer([pair(x,y) for y in e] if sc else x)
                A=lambda x:integer(self.cor(x) if sc else [pair(y,x) for y in e])
                tor=[0]*n;ad=[0]*(n+len(R))
                for b in K:
                    for i in range(n):
                        if A(b)>>i&1:tor[i]^=C(b)
                        if C(b)>>i&1:ad[i]^=1<<self.el[neg(b)]
                    for x,i in self.el.items():
                        if x==b:ad[i]^=A(b)
                        elif self.coef(neg(b),x):ad[i]^=1<<self.el[minus(x,b)]
                a=rank(tor)
                assert rank(map(C,K))+rank(map(A,K))==len(K)+a
                assert rank(ad)==p+a
                for x,b in mid.items():
                    assert A(x)==A(b)
                    assert A(plus(x,b))^A(minus(x,b))==A(b)
            counts.append(len(mid))
        print(self.t+str(n),len(R),len(self.K),len(counts),sum(counts),sum(self.eta(x)==-4 for x in R))
def fold(large,small,parts):
    big=Roots(*large)
    sm=Roots(*small)
    def restrict(x):return tuple(sum(x[i] for i in p) for p in parts)
    down={}
    for x in big.R:
        down.setdefault(restrict(x),[]).append(x)
        assert big.eta(x)==sm.eta(restrict(x))
    assert set(down)==sm.R
    assert set(big.K)=={x for b in sm.K for x in down[b]}
    for y,L in down.items():
        assert all(not big.ip(x,z) for x,z in combinations(L,2))
        co=sm.cor(y)
        for i,p in enumerate(parts):
            for j in p:assert co[i]==sum(big.cor(x)[j] for x in L)
    print('fold',large,small,'OK')
print("type roots cascade chamber-cases total-middle-lines corrections")
for t,lo,hi in [('A',1,7),('B',2,5),('C',2,5),('D',4,6),('E',6,8),('F',4,4),('G',2,2)]:
    for n in range(lo,hi+1):Roots(t,n).test()
for n in [3,4,5]:
    fold(('D',n+1),('B',n),[[i] for i in range(n-1)]+[[n-1,n]])
    fold(('A',2*n-1),('C',n),[[i,2*n-2-i] for i in range(n-1)]+[[n-1]])
fold(('E',6),('F',4),[[5],[2],[1,3],[0,4]])
fold(('D',4),('G',2),[[0,2,3],[1]])

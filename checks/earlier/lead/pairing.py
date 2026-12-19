"""Check the full cross-lattice matrix in §6.1 symbolically over F_2[t].
Run with python3 work/lead/pairing.py. The lattice bases on the two sides differ.
"""
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
from root_tests import root_data, add, sub, neg, mul, dot

class RootSystem:
    def __init__(self,label,n):
        self.name=label+str(n)
        self.n=n
        simple,self.B,self.d=root_data(label,n)
        self.Phi=set(simple)
        todo=simple.copy()
        while todo:
            r=todo.pop()
            for s,c in zip(simple,self.weight(r)):
                y=sub(r,mul(c,s))
                if y not in self.Phi:self.Phi.add(y);todo.append(y)
        self.K=[]
        for r in sorted(self.Phi,key=sum,reverse=True):
            if min(r)>=0 and all(not self.inner(r,a) for a in self.K):self.K.append(r)
        self.eta=tuple(sum(z) for z in zip(*[self.coroot(x) for x in self.K]))
        self.corr=[r for r in self.Phi if dot(self.eta,self.weight(r))==-4]
        assert all(neg(self.longest(x))==x for x in self.corr)
    def inner(self,r,s):return dot(r,self.G(s))
    @lru_cache(None)
    def G(self,r):return tuple(dot(r,b) for b in self.B)
    @lru_cache(None)
    def weight(self,r):return tuple(x//d for x,d in zip(self.G(r),self.d))
    @lru_cache(None)
    def coroot(self,r):return tuple(2*x*y//self.inner(r,r) for x,y in zip(r,self.d))
    def longest(self,x):
        for a in self.K:x=sub(x,mul(dot(self.weight(x),self.coroot(a)),a))
        return x

def test_pairing(R):
    # We treat columns separately and store polynomials as bits of their
    # exponent vectors. Each root subgroup acts by its integral string formula.
    tor=list(range(R.n))
    domain=tor+sorted(R.Phi)
    cascade=[neg(a) for a in R.K]
    def dual(x):return x if type(x)==int else neg(x)
    counts=[]
    for fix in [False,True]:
        entries={}; diagonals={}
        factors=[(a,1) for a in cascade]+([(a,2) for a in R.corr] if fix else [])
        def changes(column,adjoint_source,r,e):
            if type(column)==int:
                if (r if adjoint_source else R.weight(r))[column]%2:yield r,e
            elif column==neg(r):
                for i,z in enumerate(R.coroot(r)):
                    if z%2:yield i,e
                yield r,2*e
            elif add(column,r) in R.Phi:
                yield add(column,r),e
        for col in domain:
            value={}
            for r,e in factors:
                # c_(xy) = c_x + Ad(x)c_y, with the target on the sc lattice.
                temp=value.copy()
                for row,q in value.items():
                    for out,j in changes(row,False,r,e):
                        temp[out]=temp.get(out,0)^(q<<j)
                for out,j in changes(col,True,r,e):
                    temp[out]=temp.get(out,0)^(1<<j)
                value={a:u for a,u in temp.items() if u}
            for row,u in value.items():
                entries[dual(row),col]=u
                if dual(row)==col:diagonals[col]=u
        assert all(entries.get((b,a))==u for (a,b),u in entries.items())
        target={dual(a):1<<2 for a in cascade}
        if not fix:target.update({dual(a):1<<4 for a in R.corr})
        assert diagonals==target,(R.name,fix,diagonals,target)
        counts.append(len(diagonals))
    print('pairing',R.name,'basis',len(domain),'diagonal support raw/corrected',*counts)
    return 2*len(domain)**2

def fold(top,bottom,q):
    def project(x):return tuple(sum(x[j] for j in range(top.n) if q[j]==i) for i in range(bottom.n))
    def lift(y):return tuple(y[i] for i in q)
    assert lift(bottom.eta)==top.eta
    fibers=defaultdict(set)
    for x in top.Phi:fibers[project(x)].add(x)
    assert set(fibers)==bottom.Phi
    for y,roots in fibers.items():
        assert all(not top.inner(a,b) for a,b in combinations(roots,2))
        assert lift(bottom.coroot(y))==tuple(map(sum,zip(*(top.coroot(x) for x in roots))))
        assert all(project(top.longest(x))==neg(y) for x in roots)
    for a,b in [(top.K,bottom.K),(top.corr,bottom.corr)]:
        assert {x for y in b for x in fibers[y]}==set(a)
    print('folding',top.name,bottom.name,'roots',len(top.Phi),len(bottom.Phi),'corrections',len(top.corr),len(bottom.corr))

if __name__=='__main__':
    @lru_cache(None)
    def system(a,b):return RootSystem(a,b)
    all_cases=[system('A',n) for n in range(1,12)]+[system('D',n) for n in range(3,10)]+[system('E',n) for n in range(6,9)]
    pairs=[test_pairing(case) for case in all_cases]
    results=[]
    for i in range(2,7):
        results.append(fold(system('D',i+1),system('B',i),list(range(i))+[i-1]))
        results.append(fold(system('A',2*i-1),system('C',i),[min(j,2*i-2-j) for j in range(2*i-1)]))
    results.append(fold(system('E',6),system('F',4),[3,0,2,1,2,3]))
    results.append(fold(system('D',4),system('G',2),[0,1,0,0]))
    print('TOTAL',len(pairs),'systems',sum(pairs),'matrix positions',len(results),'foldings')

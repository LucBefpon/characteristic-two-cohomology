"""For (1.6) compare actual polynomial cochain characters with predicted Weyl characters.
The right hand side uses the ordinary longest-word character calculation over Z.
The left hand side uses binary matrices of the cochain differential, independently.
"""
from central import datum,quotient
from cochains import differential
from root_tests import add,sub,dot,mul,neg,xor_rank,binary
from itertools import combinations_with_replacement,product
from math import comb
from collections import Counter,defaultdict
from fractions import Fraction
def predictions(D,degree,condition):
    r,n,roots,P,Y=D
    z=(0,)*n
    unit=[tuple(int(i==j) for i in range(n)) for j in range(r)]
    sim=[P[x] for x in unit]
    pos=sorted((x for x in roots if min(x)>=0),key=sum,reverse=True)
    def reflect(i,t):return sub(t,mul(t[i],sim[i]))
    word=[];t=(1,)*r+(0,)*(n-r)
    while any(a>0 for a in t):
        i=next(i for i,a in enumerate(t) if a>0)
        t=reflect(i,t)
        word.append(i)
        assert len(word)<=len(pos)
    assert len(word)==len(pos)
    def opposition(u):
        for i in word:u=reflect(i,u)
        return neg(u)
    orbits=sorted(set(tuple(sorted(set((i,unit.index(opposition(u)))))) for i,u in enumerate(unit)))
    K=[]
    for b in pos:
        if all(not dot(P[b],Y[a]) for a in K):K.append(b)
    eta=tuple(map(sum,zip(*[Y[b] for b in K]))) if K else z
    assert all(eta[i]>0 for i in range(r))
    result=[Counter() for _ in range(degree+1)]
    for coeff in product(*(range(1+degree//sum(eta[i] for i in o)) for o in orbits)):
        high=[0]*n
        for o,m in zip(orbits,coeff):
            for i in o: high[i]=m
        high=tuple(high)
        q=dot(eta,high)
        if q>degree or not condition(high):continue
        char={high:1}
        for i in word:
            new=Counter()
            for wt,c in char.items():
                m=wt[i]
                ran=range(m+1) if m>=0 else range(m+1,0)
                for a in ran:
                    new[sub(wt,mul(a,sim[i]))]+=c if m>=0 else -c
            char={w:v for w,v in new.items() if v}
        value=Fraction(1)
        for b in pos:value*=Fraction(dot(high,Y[b])+sum(Y[b]),sum(Y[b]))
        assert all(v>0 for v in char.values()) and sum(char.values())==value
        result[q].update({mul(2,w):v for w,v in char.items()})
    return result
def check(label,factors,degree,quot=None,torus=0):
    orig=datum(factors,torus)
    if quot:
        m,v=quot
        D=quotient(orig,m,v)
        pred=predictions(orig,degree,lambda x:not dot(x,v)%m)
    else:
        D=orig
        pred=predictions(orig,degree,lambda x:True)
    r,n,roots,chars,co=D
    xs,weights,d,boundary=differential(n,roots,chars.get,co.get)
    nvar=len(xs)
    parity=list(map(binary,weights))
    sc=[orig[3][x] for x in xs]
    include_odd=comb(nvar+degree-1,degree)<=45000
    incoming={};counts=[];total=0;blocks=0;support=0
    for q in range(degree+1):
        groups=defaultdict(list)
        for mon in combinations_with_replacement(range(nvar),q):
            par=0
            for a in mon:par^=parity[a]
            if par and not include_odd:continue
            wt=tuple(map(sum,zip(*(sc[a] for a in mon)))) if q else (0,)*n
            groups[wt].append(mon)
        observed=Counter();out={}
        for wt,mons in groups.items():
            ids={}
            def cols():
                for a in mons:
                    yield sum(1<<ids.setdefault(b,len(ids)) for b in boundary(a))
            rank=xor_rank(cols())
            dimension=len(mons)-rank-incoming.get(wt,0)
            assert dimension>=0
            if dimension:observed[wt]=dimension
            if rank:out[wt]=rank
            total+=len(mons)
        assert all(w in groups for w in incoming)
        assert observed==pred[q],(label,q,observed-pred[q],pred[q]-observed)
        incoming=out
        counts.append(sum(observed.values()))
        blocks+=len(groups);support+=len(observed)
    print(label,'all' if include_odd else 'even','through',degree,'columns,blocks,cohomology-weights',total,blocks,support,'dims',counts,flush=True)
    return degree+1,total,blocks,support
if __name__=='__main__':
    data=[]
    for f,n,q in [('A',1,12),('A',2,8),('A',3,6),('A',4,4),('B',2,8),('C',2,8),('B',3,5),('C',3,5),('D',4,5),('G',2,7),('F',4,4),('E',6,3),('E',7,3),('E',8,3)]:
        data.append(check(f+str(n),[(f,n)],q))
    for n,q in [(2,10),(3,6),(4,5),(5,4)]:
        data.append(check('GL'+str(n),[('A',n-1)],q,(n,tuple(range(1,n))+(-1,)),1))
    for n,d,q in [(2,2,10),(4,2,6),(4,4,6),(6,2,4),(6,3,4)]:
        data.append(check(f'SL{n}/mu{d}',[('A',n-1)],q,(d,tuple(range(1,n)))))
    for fs,v,m,q in [([('A',1)]*2,(1,1),2,8),([('C',2),('A',1)],(1,0,1),2,6),([('C',2)]*2,(1,0,1,0),2,5),([('A',3)]*2,(1,2,3,1,2,3),4,4)]:
        data.append(check('x'.join(f+str(k) for f,k in fs)+f'/diag{m}',fs,q,(m,v)))
    print('TOTAL',len(data),*map(sum,zip(*data)))

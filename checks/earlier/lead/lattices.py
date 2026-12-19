"""Exact lattice tests for the orbit indices and the criteria in §§8–10.
Columns are integer vectors. Row operations also give the annihilator of a span.
All quotients here are on a simply connected semisimple group times a torus.
"""
from math import prod
from itertools import product
from functools import lru_cache
from collections import Counter
from root_tests import dot,sub,neg,add,mul,binary,xor_rank
from central import datum

def basis(n):
    return [tuple(int(i==j) for i in range(n)) for j in range(n)]
def rank2(a):return xor_rank(map(binary,a))
def lattice(cols,n):
    # Diagonalize by Euclidean division in each row and column. No need
    # to order the elementary factors by divisibility. Record the left action.
    a=[list(x) for x in zip(*cols)] if cols else [[] for _ in range(n)]
    b=list(basis(n))
    k=0;diag=[]
    while k<min(n,len(cols)):
        cand=min(((abs(x),i,j) for i,r in enumerate(a[k:],k) for j,x in enumerate(r[k:],k) if x),default=None)
        if not cand:break
        _,i,j=cand
        a[k],a[i]=a[i],a[k]
        b[k],b[i]=b[i],b[k]
        for row in a:row[k],row[j]=row[j],row[k]
        for i in range(k+1,n):
            q=a[i][k]//a[k][k]
            if q:
                a[i]=list(sub(a[i],mul(q,a[k])))
                b[i]=sub(b[i],mul(q,b[k]))
        if any(row[k] for row in a[k+1:]):continue
        for j in range(k+1,len(cols)):
            q=a[k][j]//a[k][k]
            if q:
                for row in a:row[j]-=q*row[k]
        if any(a[k][k+1:]):continue
        diag.append(abs(a[k][k]));k+=1
    assert all(dot(z,x)==0 for z in b[k:] for x in cols)
    assert rank2(cols)==sum(d%2 for d in diag)
    return diag,b[k:]
def size(cols,n):
    d,u=lattice(cols,n)
    assert not u
    return prod(d)
def type_ac(roots,wts,cor):
    # For an irreducible subsystem negated by a Weyl involution, the
    # eligible components are A1 and C. Identify via root counts and
    # number of long roots (including the B2 coincidence).
    left=set(roots)
    while left:
        comp={left.pop()}
        while True:
            more={x for x in left if any(dot(wts[x],cor[y]) for y in comp)}
            if not more:break
            comp|=more;left-=more
        r=len(lattice(list(comp),len(next(iter(comp))))[0])
        long=[x for x in comp if all(abs(dot(wts[y],cor[x]))<2 for y in comp if y!=x)]
        if len(comp)!=r*r or len(long)!=r:return False
    return True
@lru_cache(None)
def systems(factors,tor):
    r,n,roots,wts,cor=datum(factors,tor)
    S=basis(n)[:r];pos=sorted((x for x in roots if min(x)>=0),key=sum,reverse=True)
    def act(x,word):
        for i in word:x=sub(x,mul(dot(wts[x],cor[S[i]]),S[i]))
        return x
    def longest(J):
        word=[]
        while True:
            for i in J:
                if min(act(S[i],word))>=0:
                    word.insert(0,i)
                    break
            else:return word
            assert len(word)<=len(pos)
    top=longest(range(r))
    opp=[S.index(neg(act(x,top))) for x in S]
    orbs=sorted(set(tuple(sorted({i,opp[i]})) for i in range(r)))
    result=[]
    for m in range(1<<len(orbs)):
        J=sorted(i for j,o in enumerate(orbs) if (m>>j)&1 for i in o)
        word=longest(J)+top
        if any(act(S[i],word)!=S[i] for i in J):continue
        w={x:act(x,word) for x in roots}
        if any(add(x,y) in roots and sum(int(sub(x,mul(k,y)) in roots) for k in range(1,4))%2==0 for x,y in w.items()):continue
        mov=[x for x in pos if w[x]==neg(x)]
        K=[]
        for x in mov:
            if all(not dot(wts[x],cor[y]) for y in K):K.append(x)
        negcols=[cor[x] for x in mov]
        d,ann=lattice(negcols,n)
        assert prod(d)==1 and len(d)==len(K)
        # Characters killed by 1-w are the annihilator of its torus image.
        result.append((J,word,K,negcols,ann,type_ac(mov,wts,cor)))
    return (r,n,S,wts,cor,result)
def test(factors,tor,quotients):
    r,n,S,wts,cor,labels=systems(tuple(factors),tor)
    units=basis(n)
    # Echelon rows for an action by a product of groups of roots of unity.
    piv=[v.index(1) for m,v in quotients]
    assert all(len(v)==n and all(v[p]==(i==j) for j,p in enumerate(piv)) for i,(m,v) in enumerate(quotients))
    def reducechar(w):
        z=list(w)
        for p,(m,v) in zip(piv,quotients):
            assert dot(w,v)%m==0
            z[p]=dot(w,v)//m
        return tuple(z)
    def reduceco(w):
        z=w
        for p,(m,v) in zip(piv,quotients):
            z=sub(z,mul(w[p],sub(v,mul(m,units[p]))))
        return z
    # Columns of P in the original fundamental basis are the rows
    # of the matrix on cocharacters, by contravariance.
    P=list(zip(*(reduceco(x) for x in units)))
    assert size(P,n)==prod(m for m,v in quotients)
    assert list(map(reducechar,P))==units
    sch=[reducechar(wts[x]) for x in S]
    sco=[reduceco(cor[x]) for x in S]
    counts=Counter()
    for J,word,K,mov,ann,ac in labels:
        def wm(x):
            y=x
            for i in word:y=sub(y,mul(dot(y,sco[i]),sch[i]))
            return sub(x,y)
        iw=[wm(x) for x in units]
        roots=[reducechar(wts[x]) for x in K]
        coroots=[reduceco(cor[x]) for x in K]
        d,u=lattice(iw,n);e,v=lattice(roots,n)
        l=len(K); a=l-rank2(coroots); b=l-rank2(roots)
        assert len(d)==len(e)==l and set(d+e)<={1,2}
        assert prod(d)==2**(a+b) and prod(e)==2**b
        assert all(not dot(c,x) for c in u for x in roots)
        assert all(not dot(c,x) for c in v for x in iw)
        # Compute the order of C intersect (1-w)T by restricting the
        # fixed characters to C. Independently compute the Levi covering
        # index on coroots in the downstairs cocharacter lattice.
        kg=size(P+ann,n)
        dk,_=lattice(list(map(reduceco,mov)),n)
        assert kg==prod(dk) and set(dk)<={1,2}
        assert rank2([cor[x] for x in K])-rank2(coroots)==kg.bit_length()-1
        assert (a==0)==(ac and kg==1)
        if not J:
            # Eliminate the torus and then impose square one in C.
            assert kg==size(P+units[r:]+[mul(2,x) for x in units],n)
            assert (a==0)==(all(f in 'AC' or (f,k)==('B',2) for f,k in factors) and rank2(sco)==r)
            assert (a+b==0)==(all(f=='A' for f,k in factors) and rank2(sco)==r and rank2(sch)==r)
        counts['labels']+=1
        counts['central']+=int(kg>1)
        counts['additive']+=int(a>0)
        counts['both']+=int(a>0 and b>0)
    return counts

def suite(factors,tor=0):
    D=datum(factors,tor);r,n,roots,wts,cor=D
    # Enumerate all subspaces in the binary central kernel via reduced echelon bases.
    centers=[v for v in product(range(2),repeat=n) if any(v) and all(dot(v,wts[x])%2==0 for x in basis(n)[:r])]
    groups=[()]
    for v in sorted(centers,key=lambda v:v.index(1)):
        p=v.index(1)
        groups.extend([Q+((2,v),) for Q in groups if all(w.index(1)<p and not w[p] for _,w in Q)])
    if len(factors)==1 and factors[0][0]=='A':
        M=r+1
        for d in range(3,M+1):
            if M%d==0:
                for z in range(d) if tor else [0]:
                    groups.append(((d,tuple(range(1,M))+((z,) if tor else ())),))
    if factors==[('A',3),('A',3)]:
        for c in (-1,1,2):
            for z in range(4) if tor else [0]:
                groups.append(((4,(1,2,3,c,2*c,3*c)+((z,) if tor else ())),))
    c=Counter()
    for Q in groups:c.update(test(factors,tor,Q))
    c['groups']=len(groups)
    print(''.join(f+str(k) for f,k in factors) or 'empty','tori',tor,dict(c))
    return c
if __name__=='__main__':
    total=Counter()
    for f,k in [('A',1),('B',2),('C',2),('D',4),('E',6),('F',4),('G',2)]:
        for j in range(k,9 if f not in 'FG' else k+1):
            for tor in (0,1):total.update(suite([(f,j)],tor))
    for F in [[('A',1)]*3,[('A',3)]*2,[('C',2),('A',1)],[('C',2),('B',3)],[('D',4),('A',1)],[('C',3),('C',2)],[('A',1),('E',7)],[('D',4),('D',4)]]:
        for tor in (0,1):total.update(suite(F,tor))
    total.update(suite([],2))
    print('TOTAL',dict(total))

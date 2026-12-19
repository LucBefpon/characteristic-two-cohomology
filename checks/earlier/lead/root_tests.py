"""Independent finite falsification checks. No manuscript data or earlier code are read."""
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def mul(m,x): return tuple(m*a for a in x)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def xor_rank(xs):
    piv={}
    for x in xs:
        while x:
            p=x.bit_length()-1
            if p in piv: x^=piv[p]
            else: piv[p]=x; break
    return len(piv)
def binary(xs):return sum((a%2)<<i for i,a in enumerate(xs))
def root_data(f,r):
    simple=[tuple(int(i==j) for i in range(r)) for j in range(r)]
    edges=[(i,i+1) for i in range(r-1)]
    lengths=[1]*r
    if f=='B':lengths=[2]*(r-1)+[1]
    if f=='C':lengths=[1]*(r-1)+[2]
    if f=='D':edges[-1]=(r-3,r-1)
    if f=='E':edges=[(0,2),(1,3)]+[(i,i+1) for i in range(2,r-1)]
    if f=='F':lengths=[2,2,1,1]
    if f=='G':lengths=[1,3]
    B=[[int(i==j)*2*lengths[i] for j in range(r)] for i in range(r)]
    for a,b in edges:B[a][b]=B[b][a]=-max(lengths[a],lengths[b])
    return simple,tuple(tuple(x) for x in B),lengths

def check(f,r,inspect_chambers=None):
    simple,B,L=root_data(f,r)
    ids=range(r)
    zero=(0,)*r
    name=f+str(r)
    @lru_cache(None)
    def gram(x):return tuple(dot(row,x) for row in B)
    def scalar(x,y):return dot(x,gram(y))
    @lru_cache(None)
    def size(x):return scalar(x,x)//2
    @lru_cache(None)
    def coroot(x):return tuple(a*b//size(x) for a,b in zip(x,L))
    @lru_cache(None)
    def weight(x):return tuple(a//b for a,b in zip(gram(x),L))
    def pair(x,y):return scalar(x,y)//size(y)
    def s(x,y):return sub(y,mul(pair(y,x),x))
    roots=set(simple)
    queue=list(simple)
    while queue:
        x=queue.pop()
        for a in simple:
            y=s(a,x)
            if y not in roots: roots.add(y);queue.append(y)
    pos=tuple(sorted((x for x in roots if min(x)>=0),key=lambda x:(sum(x),x),reverse=True))
    N=len(pos)
    assert N==dict(A=r*(r+1)//2,B=r*r,C=r*r,D=r*(r-1),E={6:36,7:63,8:120}.get(r),F=24,G=6)[f]
    @lru_cache(None)
    def bracket(x,y):
        if add(x,y) not in roots:return False
        z=x; i=0
        while sub(z,y) in roots:i+=1;z=sub(z,y)
        return i%2==0
    def action(word,x):
        for a in word:x=s(a,x)
        return x
    def longest(I):
        word=[]
        # Left multiplication by a simple reflection that increases length.
        while True:
            for i in sorted(I):
                if min(action(reversed(word),simple[i]))>=0:
                    word.append(simple[i])
                    break
            else:break
            assert len(word)<=N
        return word
    top=longest(ids)
    w0={x:action(top,x) for x in roots}
    opp=[simple.index(neg(w0[a])) for a in simple]
    def cascade(P):
        ks=[]
        for b in P:
            if all(not scalar(b,a) for a in ks): ks.append(b)
        return ks
    K=cascade(pos)
    assert all(w0[x]==action(K,x) for x in roots)
    D=N+len(K)
    eta=tuple(map(sum,zip(*(coroot(x) for x in K))))
    ht=tuple(map(sum,zip(*(coroot(x) for x in pos))))
    assert 2*sum(eta)==D
    orbits=sorted(set(tuple(sorted({i,opp[i]})) for i in ids))
    assert all(sum(eta[i]-ht[i] for i in o)%2==0 for o in orbits)
    lift_rk=xor_rank(binary(coroot(x)) for x in K)
    assert (lift_rk==len(K))==(f in 'AC' or name=='B2')
    def alg_degree(x):return dot(weight(x),eta)
    assert all(alg_degree(x)==2 for x in pos if min(weight(x))>=0)
    corr=[x for x in roots if w0[x]==neg(x) and alg_degree(x)==-4]
    assert (not corr)==(f in 'AC' or name=='B2')
    assert all(not bracket(a,b) for a,b in combinations(corr+[neg(x) for x in K],2))
    if f in 'ADE':
        assert all(abs(alg_degree(x))<=4 for x in roots)
        for x in corr:
            assert sorted(pair(x,a) for a in K)==[-1]*4+[0]*(len(K)-4)
    # Independently generate all involutions in the chamber used at 1034–36.
    models={}
    for mask in range(1<<len(orbits)):
        J=frozenset(i for j,o in enumerate(orbits) if (mask>>j)&1 for i in o)
        Jword=longest(J)
        if not all(w0[action(Jword,simple[i])]==simple[i] for i in J):continue
        w={x:w0[action(Jword,x)] for x in roots}
        movers=[x for x in pos if w[x]==neg(x)]
        fixed={x for x in roots if w[x]==x}
        assert fixed=={x for x in roots if all(not x[i] for i in ids if i not in J)}
        K1=cascade(movers)
        assert all(w[x]==action(K1,x) for x in roots)
        assert all(add(a,b) not in roots and sub(a,b) not in roots for a,b in combinations(K1,2))
        p=N-len(fixed)//2
        l=len(K1)
        assert len(K)==l+len(cascade([x for x in pos if x in fixed]))
        assert p+l==D-len(fixed)//2-len(cascade([x for x in pos if x in fixed]))
        # Character lattice of the simply connected form. Independent Cartan
        # and root block matrices give actual differential ranks.
        A=[binary(coroot(b)) for b in K1]
        C=[binary(weight(b)) for b in K1]
        a=xor_rank(binary(tuple(sum(coroot(b)[j]*weight(b)[i] for b in K1) for i in ids)) for j in ids)
        assert xor_rank(A)+xor_rank(C)==a+l
        lines={x:1<<(r+i) for i,x in enumerate(sorted(roots))}
        d=[]
        for j in ids:
            d.append(sum(lines[neg(b)] for b in K1 if weight(b)[j]%2))
        for x in sorted(roots):
            col=0
            for b in K1:
                if x==b:col^=binary(coroot(b))
                elif bracket(x,neg(b)):col^=lines[sub(x,b)]
            d.append(col)
        assert xor_rank(d)==p+a,(name,J,p,a)
        # Classify triples, then test the stated cycle representatives.
        triples={}; reps=[]
        for x in roots:
            z=[pair(x,b) for b in K1]
            if x in K1 or neg(x) in K1 or x in fixed or any(i%2 for i in z):continue
            assert sum(abs(i) for i in z)==2
            j=next(i for i,t in enumerate(z) if t)
            b=K1[j]; y=sub(x,mul(z[j]//2,b))
            assert y in fixed and add(y,b) in roots and sub(y,b) in roots
            assert triples.setdefault(y,b)==b
        for x in fixed:
            rep=sub(x,triples[x]) if x in triples else x
            reps.append(lines[rep])
            assert not d[lines[rep].bit_length()-1]
        assert xor_rank(d+reps)==p+a+len(fixed)
        single=fixed-set(triples)
        for x in single:
            for y in single:assert add(x,y) not in triples
        for x,b in triples.items():
            for y,c in triples.items():
                if x!=y and x!=neg(y):assert not scalar(x,y)
                if b!=c:assert not scalar(add(x,b),sub(y,c))
                if x!=neg(y):assert bracket(add(x,b),sub(y,b))==bracket(add(y,b),sub(x,b))
            for y in single:
                for e in (b,neg(b)):
                    assert bracket(y,add(x,e))==bracket(y,x)
                    if bracket(y,x):assert triples[add(y,x)]==b
        omega={add(x,w[x]) for x in roots if bracket(x,w[x])}
        deleted=frozenset(i for i in ids if simple[i] in omega)
        assert 2*len(deleted)==len(omega)
        assert all(i in J and opp[i]==i and all(i==j or not B[i][j] for j in J) for i in deleted)
        for i in deleted:
            assert any(add(x,w[x])==simple[i] and size(x)==size(simple[i]) and sub(x,w[x]) not in roots for x in roots)
        models[J]=(K1,w,omega,triples,p,l,a,deleted)
    open_labels={J for J,m in models.items() if not m[2]}
    if inspect_chambers is not None:
        inspect_chambers(name,roots,pos,models,open_labels,cascade,bracket,scalar)
    intervals=0
    for J,(K1,w,omega,triples,p,l,a,deleted) in models.items():
        assert J-deleted in open_labels
        assert p+l+len(omega)==sum(models[J-deleted][4:6])
        if omega:continue
        for I in open_labels:
            if not I<=J:continue
            intervals+=1
            wprime=models[I][1]
            for xi in triples:
                assert wprime[xi] in (xi,neg(xi)),(name,I,J,xi)
        # Saturated sign lattice defect, parity and canonical degree.
        delta=tuple(sum(weight(x)[i] for x in pos if w[x]!=x) for i in ids)
        assert dot(delta,eta)%2==0
        for i in ids:
            if i in J:assert delta[i]==0
            else:assert delta[i]>0
    if name in ('C2','G2'):
        print('  (p,l,a,Omega,dim,drank) =',sorted((m[4],m[5],m[6],len(m[2]),m[4]+m[5]+len(m[2]),m[4]+m[6]) for m in models.values() if m[5]))
    if name=='C3':
        model=models[frozenset({1})]
        assert (model[4],model[5],len(model[2]))==(8,2,2)
    # Minuscule triple and series tests via Weyl products.
    if name=='E7':
        assert max(x[-1] for x in pos)==1
        pool=[x for x in pos if x[-1]==1]
        threetuples=[t for t in combinations(pool,3) if weight(tuple(map(sum,zip(*t))))==mul(2,simple[-1])]
        assert (len(pool),len(threetuples),sum(pos[0] in t for t in threetuples))==(27,45,5)
        assert len({x for x in roots if not x[0]})==60
    def dim(lambda_):
        v=Fraction(1)
        for x in pos:
            c=coroot(x)
            v*=Fraction(dot(c,lambda_)+sum(c),sum(c))
        assert v.denominator==1
        return int(v)
    if name in ('A2','A3','G2'):
        from itertools import product
        counts=Counter()
        for a in product(range(5),repeat=r):
            if dot(a,eta)<=4 and all(a[i]==a[opp[i]] for i in ids):counts[dot(a,eta)]+=dim(a)
        assert [counts[2],counts[4]]==([8,27] if name=='A2' else [21,168])
    if name=='E7':assert dim(simple[-1])==56
    if name=='F4':assert dim(simple[-1])==26
    print(name,'N,D',N,D,'eta',eta,'-4',len(corr),'chamber tests,open,intervals',len(models),len(open_labels),intervals)
    if f in 'EFG': print('  coroots:',','.join(''.join(map(str,coroot(x))) for x in K))
    return len(models),len(open_labels),intervals

if __name__=='__main__':
    stats=[]
    for f,n in [('A',1),('B',2),('C',2),('D',4),('E',6),('F',4),('G',2)]:
        for r in range(n,9 if f not in 'FG' else n+1):stats.append(check(f,r))
    print('TOTAL',len(stats),*map(sum,zip(*stats)))

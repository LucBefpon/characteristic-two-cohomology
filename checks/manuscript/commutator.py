"""Private finite checks of the commutator proof. Only the Python standard library.
Cartan rows are simple roots, columns simple coroots. Independent root
construction by elementary Weyl reflections. The commutator is computed on
the full basis, not just the root-vector diagonal entries used in the proof.
"""
from itertools import combinations
from math import prod
from fractions import Fraction
from functools import lru_cache

def e(n,i):return tuple(int(j==i) for j in range(n))
def neg(v):return tuple(-x for x in v)
def add(u,v):return tuple(x+y for x,y in zip(u,v))
def submul(u,k,v):return tuple(x-k*y for x,y in zip(u,v))
def dot(u,v):return sum(x*y for x,y in zip(u,v))
def mul(v,A):return tuple(dot(v,c) for c in zip(*A))
def cartan(t,n):
    edges=[(i,i+1) for i in range(n-1)]
    if t=='D':edges=edges[:-1]+[(n-3,n-1)]
    if t=='E':edges=[(0,2),(1,3)]+edges[2:]
    assert t in 'ADE'
    return tuple(tuple(2 if i==j else -int((min(i,j),max(i,j)) in edges) for j in range(n)) for i in range(n))

@lru_cache(None)
def roots(A):
    n=len(A)
    unit=[e(n,i) for i in range(n)]
    rt=dict(zip(unit,unit))
    q=list(rt)
    while q:
        x=q.pop()
        y=rt[x]
        for i,m in enumerate(mul(x,A)):
            u=submul(x,m,unit[i])
            v=submul(y,dot(A[i],y),unit[i])
            if u in rt:
                assert rt[u]==v
            else:
                rt[u]=v
                q.append(u)
    assert all(min(x)>=0 or max(x)<=0 for x in rt)
    return rt

def positive(A):
    return [x for x in roots(A) if min(x)>=0]
def cascade(A):
    rt=roots(A)
    rows=positive(A); selected=[]
    while rows:
        top=max(rows,key=sum)
        selected.append(top)
        rows=[r for r in rows if dot(mul(r,A),rt[top])==0]
    return tuple(selected)

def data(A):
    rts=roots(A)
    K=cascade(A)
    eta=tuple(map(sum,zip(*(rts[b] for b in K))))
    heights=tuple(map(sum,zip(*(rts[b] for b in positive(A)))))
    assert sum(eta)*2==len(positive(A))+len(K)
    L={b:dot(mul(b,A),eta) for b in rts}
    assert max(L.values())<=4
    assert set(K)<=set(r for r in L if L[r]==2)
    assert all(L[r]==2 for r in positive(A) if min(mul(r,A))>=0)
    def opposite(w):return submul(w,1,tuple(sum(dot(w,rts[b])*a for b,a in zip(K,col)) for col in zip(*(mul(b,A) for b in K))))
    n=len(A)
    for j in range(n):
        w=e(n,j); negstar=opposite(w)
        assert neg(negstar) in [e(n,k) for k in range(n)]
        v=w if negstar==neg(w) else submul(w,1,negstar)
        assert dot(v,eta)%2==dot(v,heights)%2
    return K,eta,L

def bit(i):return 1<<i
def bits(v):return sum(bit(i) for i,x in enumerate(v) if x%2)
def ones(u):
    while u:
        j=u&-u
        yield j.bit_length()-1
        u^=j
def check_c(A):
    """Columns of c_y from Lie(adjoint) to Lie(sc).
    Recursion c_{x y}(v)=c_x(v)+Ad(x)c_y(v).
    Pair via opposite root vectors and dual toral bases.
    """
    roots_all=sorted(roots(A)); n=len(A); m=n+len(roots_all)
    idx={r:n+i for i,r in enumerate(roots_all)}
    K,eta,L=data(A)
    corr=[r for r in L if L[r]==-4]
    def step(r):
        assert all(x<=0 for x in r)
        # commutator linear term on torus basis, and Ad(x)-1 on sc torus
        adj=[(v%2)<<idx[r] for v in r]
        sc=[(v%2)<<idx[r] for v in mul(r,A)]
        for a in roots_all:
            z=bits(r)^bit(idx[r]) if a==neg(r) else bit(idx[add(a,r)]) if add(a,r) in idx else 0
            adj.append(z);sc.append(z)
        return adj,sc
    for fixed in (False,True):
        columns=[0]*m
        for r in [neg(k) for k in K]+(corr if fixed else []):
            cx,delta=step(r)
            for j,w in enumerate(columns):
                u=w^cx[j]
                for i in ones(w):u^=delta[i]
                columns[j]=u
        # Pair the output with the corresponding dual basis.
        swap=list(range(n))+[idx[neg(r)] for r in roots_all]
        B=[sum(bit(swap[i]) for i in ones(w)) for w in columns]
        assert all((B[i]>>j)&1 for j,w in enumerate(B) for i in ones(w)), "polar form"
        diagonal={i for i,row in enumerate(B) if (row>>i)&1}
        wanted={idx[k] for k in K} | (set() if fixed else {idx[neg(r)] for r in corr})
        assert diagonal==wanted,(n,fixed,diagonal,wanted)
    return len(roots_all),len(K),len(corr),2*m

def fold(A,orbits,familyn):
    n=len(A); m=len(orbits)
    assert set(sum(orbits,[]))==set(range(n))
    F=tuple(tuple(sum(A[i[0]][k] for k in j) for j in orbits) for i in orbits)
    assert all(sum(A[k][l] for l in b)==F[i][j] for i,a in enumerate(orbits) for k in a for j,b in enumerate(orbits))
    up,down=roots(A),roots(F)
    K,e0,L=data(A); K1,e1,L1=data(F)
    def proj(r):return tuple(sum(r[i] for i in o) for o in orbits)
    def inj(y):return tuple(next(y[j] for j,o in enumerate(orbits) if i in o) for i in range(n))
    assert {proj(r) for r in up}==set(down)
    assert inj(e1)==e0
    assert {r for r in up if proj(r) in K1}==set(K)
    assert all(L[r]==L1[proj(r)] for r in up)
    assert all(L1[r]%2==0 for r in down)
    for r in down:
        fiber=[a for a in up if proj(a)==r]
        assert all(dot(mul(a,A),b)==0 for a,b in combinations(fiber,2))
        assert tuple(map(sum,zip(*fiber)))==inj(down[r])
    assert len(down)=={'B':2*m*m,'C':2*m*m,'F':48,'G':12}[familyn]
    return F
def folds(t,n):
    if t=='A' and n%2 and n>=3:
        yield 'C',[sorted({i,n-1-i}) for i in range((n+1)//2)]
    if t=='D':
        yield 'B',[[i] for i in range(n-2)]+[[n-2,n-1]]
        if n==4:yield 'G',[[0,2,3],[1]]
    if t=='E' and n==6:
        # Fold in Bourbaki order, long to short.
        yield 'F',[[1],[3],[2,4],[0,5]]

def run():
    counts=[0,0,0];fold_count=0
    for t,ranks in [('A',range(1,16)),('D',range(4,13)),('E',[6,7,8])]:
        for n in ranks:
            A=cartan(t,n)
            assert len(roots(A))=={'A':n*(n+1),'D':2*n*(n-1),'E':{6:72,7:126,8:240}.get(n)}[t]
            nr,r,extra,forms=check_c(A)
            counts[0]+=1;counts[1]+=forms;counts[2]+=extra
            fused=[]
            for name,orb in folds(t,n):
                F=fold(A,orb,name)
                fused.append(name+str(len(orb)))
                fold_count+=1
            print(f'{t}{n}: roots={nr} cascade={r} corrections={extra} vectors={forms}', ' '.join(fused))
    print(f'{counts[0]} ambient systems, {counts[1]} basis evaluations, {counts[2]} correction roots, {fold_count} foldings. All passed.')
if __name__=='__main__':run()

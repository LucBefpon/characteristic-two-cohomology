"""Exact finite jets for the printed claims on inversion, symbols and strictness.
Independent local matrix coordinates, without using equations for the orbit cones.
Two copies of a monomial cancel, and the high bits of its code give its degree.
"""
from itertools import combinations_with_replacement,product,permutations
from math import comb
from root_data import Roots,dot,vecsum,scale,binary_rank
import json
SHIFT=192
ONE=frozenset([0])
ZERO=frozenset()
def add(terms):
    out=set()
    for t in terms:out.symmetric_difference_update(t)
    return frozenset(out)
def multiply(a,b):
    if not a or not b:return ZERO
    if len(a)>len(b):return multiply(b,a)
    if a==ONE:return b
    if a==b:return frozenset(2*x for x in a if 2*x<limit)
    if min(a)+min(b)>=limit:return ZERO
    out=set()
    for u in a:
        L=limit-u
        out.symmetric_difference_update(v+u for v in b if v<L)
    return frozenset(out)
def part(f,q):
    return frozenset(x for x in f if x>>SHIFT==q)
def scalar_inv(a):
    assert 0 in a
    y=a^ONE;x=ONE
    while y:
        x=multiply(x,ONE^y)
        y=multiply(y,y)
    assert multiply(a,x)==ONE
    return x
def new():
    i=len(variables)
    assert i*5+5<=SHIFT and N<31
    t=(1<<SHIFT)+(1<<(5*i))
    variables.append(t)
    return frozenset([t])
def mat(n,f):
    return [[f(i,j) for j in range(n)] for i in range(n)]
def entrywise(M,f):
    return [[f(x) for x in row] for row in M]
def eye(n):return mat(n,lambda i,j:ONE if i==j else ZERO)
def plus(A,B):return [[a^b for a,b in zip(r,s)] for r,s in zip(A,B)]
def times(A,B):
    return [[add(multiply(a,b) for a,b in zip(r,s)) for s in zip(*B)] for r in A]
def mi(A):
    e=eye(len(A));X=plus(A,e);inv=e
    assert all(0 not in x for r in X for x in r)
    while any(any(r) for r in X):
        inv=plus(inv,times(X,inv))
        X=times(X,X)
    assert times(A,inv)==e==times(inv,A)
    return inv
def trans(A):return [list(t) for t in zip(*A)]
def det(A):
    out=ZERO
    for perm in permutations(range(len(A))):
        val=ONE
        for i,j in enumerate(perm):val=multiply(val,A[i][j])
        out=out^val
    return out
def flat(A):return [e for r in A for e in r]
def simple(fam,n):
    E=eye(n)
    skip={'GL':None,'SL':(n-1,n-1),'PGL':(0,0)}[fam]
    P=[(i,j) for i in range(n) for j in range(n) if (i,j)!=skip]
    M=mat(n,lambda i,j:new() if (i,j)!=skip else ZERO)
    G=plus(E,M)
    if fam=='SL':
        c=det([r[:-1] for r in G[:-1]])
        G[-1][-1]^=multiply(det(G)^ONE,scalar_inv(c))
        assert det(G)==ONE
    X=entrywise(G,lambda a:part(a,1))
    Y=times(X,X)
    H=mi(G)
    if fam=='PGL':
        z=scalar_inv(H[0][0])
        H=entrywise(H,lambda a:multiply(a,z))
        scalar=Y[0][0]
        for i in range(n):Y[i][i]^=scalar
    H=plus(H,E)
    def select(A):return [A[i][j] for i,j in P]
    return select(H),select(Y)
def classical(fam,r):
    # The orthogonal forms are u^t v and z^2+u^t v. z is the final coordinate.
    # Symplectic shears have arbitrary symmetric blocks. Odd orthogonal shears
    # have diagonal entries equal to the squares of their extra row entries.
    odd=fam=='SOodd'
    A=plus(eye(r),mat(r,lambda i,j:new()))
    pairs=[(i,j) for i in range(r) for j in range(i if fam=='Sp' else i+1,r)]
    def shear():
        B=mat(r,lambda i,j:ZERO)
        for i,j in pairs:B[i][j]=B[j][i]=new()
        z=[[new() if odd else ZERO for j in range(r)]]
        if odd:
            for j in range(r):B[j][j]=multiply(z[0][j],z[0][j])
        return B,z
    B,b=shear();C,c=shear()
    AB=times(A,B);CA=times(C,A)
    D=plus(trans(mi(A)),times(C,AB))
    G=[x+y for x,y in zip(A+CA,AB+D)]
    if odd:
        for row in G:row.append(ZERO)
        G.append(times(c,A)[0]+plus(b,times(c,AB))[0]+[ONE])
    X=entrywise(G,lambda a:part(a,1))
    Y=times(X,X)
    H=mi(G)
    def coords(K,at_tangent):
        P=[row[:r] for row in K[:r]]
        Q=[row[r:2*r] for row in K[:r]]
        R=[row[:r] for row in K[r:2*r]]
        s=[K[-1][:r]] if odd else [[]]
        t=[K[-1][r:2*r]] if odd else [[]]
        if not at_tangent:
            U=mi(P)
            Q=times(U,Q);R=times(R,U);P=plus(P,eye(r))
            if odd:t=plus(t,times(s,Q));s=times(s,U)
        assert Q==trans(Q) and R==trans(R)
        if fam!='Sp':
            for block,row in [(Q,t),(R,s)]:
                for i in range(r):
                    assert block[i][i]==(multiply(row[0][i],row[0][i]) if odd and not at_tangent else ZERO)
        def pick(M):return [M[i][j] for i,j in pairs]
        return flat(P)+pick(Q)+t[0]+pick(R)+s[0]
    assert coords(G,False)==[frozenset([v]) for v in variables]
    return coords(H,False),coords(Y,True)
def coefficients(fam,n,N):
    expected=[1]+[0]*(N-1)
    if fam=='SOeven' and n==2:
        # SO4 = (SL2 x SL2)/diagonal mu2
        return [comb(q+3,3) if q%2==0 else 0 for q in range(N)]
    if fam=='SOodd' and n==1:
        return [q+1 if q%2==0 else 0 for q in range(N)]
    if fam in ('GL','PGL','SL'):
        if n==1:return expected
        typ='A'+str(n-1)
    else:typ={'Sp':'C','SOeven':'D','SOodd':'B'}[fam]+str(n)
    R=Roots(typ)
    W=R.mweights();h=[dot(u,R.eta) for u in W]
    for mul in product(*(range(1+(N-1)//v) for v in h)):
        q=dot(mul,h)
        if not 0<q<N:continue
        wt=vecsum([scale(k,u) for k,u in zip(mul,W)],R.n)
        if fam in ('PGL','GL') and sum((i+1)*x for i,x in enumerate(wt))%n:continue
        if fam=='SOodd' and wt[-1]%2:continue
        if fam=='SOeven' and (wt[-1]+wt[-2])%2:continue
        expected[q]+=int(R.dim(wt))
    return expected
def test(fam,n,degree):
    global N,limit,variables
    N=degree;limit=(N+1)<<SHIFT;variables=[]
    sigma,syms=(simple if fam in ('GL','PGL','SL') else classical)(fam,n)
    nv=len(variables)
    assert len(sigma)==len(syms)==nv
    for v,S,d in zip(variables,sigma,syms):
        assert part(S,0)==ZERO and part(S,1)==frozenset([v])
        assert part(S,2)==d
    mons=[[] for _ in range(N+1)]
    images={0:ONE};der={0:ZERO};mons[0].append(0)
    for q in range(1,N+1):
        for I in combinations_with_replacement(range(nv),q):
            i=I[-1];v=variables[i];m=sum(variables[j] for j in I);u=m-v
            assert m not in images
            images[m]=multiply(images[u],sigma[i])
            assert part(images[m],q)==frozenset([m])
            der[m]=multiply(der[u],frozenset([v]))^multiply(frozenset([u]),syms[i])
            assert part(images[m],q+1)==der[m]
            mons[q].append(m)
        assert len(mons[q])==comb(nv+q-1,q)
    # Verify the ring maps on generators and both linear square-zero identities
    # on the whole truncated basis. The last layer contributes no columns.
    for v,S in zip(variables,sigma):assert add(images[x] for x in S)==frozenset([v])
    transfer={m:f^frozenset([m]) for m,f in images.items()}
    for m,t in transfer.items():
        assert not add(transfer[z] for z in t)
        assert not add(der[z] for z in der[m])
    # Order rows by total degree. At each degree d the number of pivots reached
    # by reducing the actual transfer is the rank increment at truncation d.
    basis={}
    def eliminate(f):
        while f:
            p=min(f)
            if p in basis:f=f^basis[p]
            else:
                basis[p]=f
                break
    for layer in reversed(mons):
        for m in layer:eliminate(transfer[m])
    inc=[sum((p>>SHIFT)==q for p in basis) for q in range(N+1)]
    lead=[0]
    for q in range(N):
        idx={m:j for j,m in enumerate(mons[q+1])}
        cols=[sum(1<<idx[x] for x in der[m]) for m in mons[q]]
        lead.append(binary_rank(cols))
    assert inc==lead,(fam,n,inc,lead)
    dims=[len(mons[q])-lead[q]-lead[q+1] for q in range(N)]
    assert dims==coefficients(fam,n,N),(fam,n,dims,coefficients(fam,n,N))
    return dict(group=fam,size=n if fam in ('GL','PGL','SL') else 2*n+int(fam=='SOodd'),
        variables=nv,truncation=N,basis=len(images),pivots_by_order=inc,cohomology_through_penultimate=dims,
        nonlinear_columns=sum(int(t!=der[m]) for m,t in transfer.items()))
if __name__=='__main__':
    tests=[]
    for fam,sizes in [('GL',[(1,24),(2,14),(3,8),(4,5),(5,4)]),('SL',[(2,18),(3,8),(4,5),(5,4)]),
        ('PGL',[(2,18),(3,8),(4,5),(5,4)]),('Sp',[(1,14),(2,7),(3,5),(4,3)]),
        ('SOodd',[(1,14),(2,7),(3,5),(4,3)]),('SOeven',[(2,10),(3,6),(4,4)])]:
        for n,q in sizes:
            t=test(fam,n,q)
            print(t,flush=True);tests.append(t)
    print('Totals',len(tests),*[sum(t[k] for t in tests) for k in ('truncation','basis','nonlinear_columns')])
    with open('inversion-checks.json','w') as f:json.dump(tests,f,indent=1)

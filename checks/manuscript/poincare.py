"""Check the Hilbert numerators on occurring faces by summing Weyl dimensions.
Faces come from the open-label test, not from computed Hilbert series.
The computation samples the series through four degrees beyond the claimed
polynomial bound. It does not use Artin reductions or duality.
"""
from characters import simple, data, roots, positive, invert, dot, mul, submul, e, add, neg, bits
from math import prod
from itertools import product
from collections import defaultdict

def rank2(vs):
    piv = {}
    for v in map(bits, vs):
        while v:
            k = v.bit_length()
            if k not in piv:
                piv[k] = v
                break
            v ^= piv[k]
    return len(piv)

def test(name, verbose=False):
    A=simple(name); B=invert(A); n=len(A)
    E=[e(n,i) for i in range(n)]
    pos=positive(A); rt=roots(A)
    K,eta,L=data(A)
    def refl(x,b): return submul(x,dot(mul(x,A),rt[b]),b)
    def longest(x,cascade):
        for b in cascade: x=refl(x,b)
        return x
    def inside(J,b):return all(not x or j in J for j,x in enumerate(b))
    opp=[E.index(neg(longest(b,K))) for b in E]
    orbs=sorted({tuple(sorted(set([i,j]))) for i,j in enumerate(opp)})
    gens=[tuple(int(i in o) for i in range(n)) for o in orbs]
    assert len(gens)==len(K)
    def face(mask):
        J={j for i,o in enumerate(orbs) if not mask>>i&1 for j in o}
        posJ=[b for b in pos if inside(J,b)]
        pool=posJ.copy(); sub=[]
        while pool:
            b=max(pool,key=sum);sub.append(b)
            pool=[r for r in pool if not dot(mul(r,A),rt[b])]
        def w(x):return longest(longest(x,sub),K)
        if any(w(E[j])!=E[j] for j in J):return
        for a in rt:
            b=w(a)
            if add(a,b) in rt:
                p=0
                while submul(b,p+1,a) in rt:p+=1
                if p%2==0:return
        r=mask.bit_count()
        m=len(pos)-len(posJ)+r
        shift=sum(L[b] for b in pos if not inside(J,b))
        def wwt(x):return mul(w(mul(x,B)),A)
        adj=[submul(b,1,w(b)) for b in E]
        sc=[submul(b,1,wwt(b)) for b in E]
        assert all(int(c)==c for b in sc for c in b)
        f=(r-rank2(sc), r-rank2(adj))
        return (mask,m,2*m-shift,f)
    F=[v for i in range(1<<len(gens)) if (v:=face(i)) is not None]
    assert F[0][1]==F[0][2]==0 and F[-1][1]==F[-1][2]==len(pos)+len(K)
    assert min(p[2] for p in F)>=0
    # Attach a bit for each nonintegral simple-root coordinate to test
    # adjoint descent. Twice a self-dual weight is in the root lattice.
    def cls(x):
        q=mul(x,B)
        assert all(v.denominator<=2 for v in q)
        return bits(tuple(int(2*v) for v in q))
    qmax=max(f[2] for f in F)+4
    den=prod(sum(rt[b]) for b in pos)
    out=defaultdict(lambda:[[0]*(qmax+1),[0]*(qmax+1)])
    gs=[(dot(x,eta),cls(x),1<<i,tuple(dot(x,rt[b]) for b in pos)) for i,x in enumerate(gens)]
    gs.sort(reverse=True)
    def visit(i,q,c,mask,v):
        nonlocal cnt
        if i==len(gs):
            cnt+=1
            d,rem=divmod(prod(v),den)
            assert not rem
            out[mask][0][q]+=d
            if not c:out[mask][1][q]+=d
            return
        step,h,bit,dv=gs[i]
        visit(i+1,q,c,mask,v)
        mask|=bit
        while q+step<=qmax:
            v=tuple(map(int.__add__,v,dv)); c^=h;q+=step
            visit(i+1,q,c,mask,v)
    cnt=0
    visit(0,0,0,0,tuple(sum(rt[b]) for b in pos))
    for mask,m,deg,fs in F:
        for form,f in enumerate(fs):
            series=[r[form] for supp,r in out.items() if not (supp&~mask)]
            H=list(map(sum,zip(*series)))
            P=H.copy()
            for _ in range(m):
                for q in range(qmax,1,-1):P[q]-=P[q-2]
            assert P[0]==P[deg]==1 and min(P)>=0 and not any(P[deg+1:]),(name,mask,deg,P)
            assert P[:deg+1]==P[deg::-1] and f>=0 and not sum(P)%(1<<f)
            if not form and mask==F[-1][0] and name in ['A3','G2']:
                assert P[:9]==[1,0,13,0,28,0,13,0,1] and H[:5]==[1,0,21,0,168]
            if not form and mask==F[-1][0] and name=='C2':
                assert P[:7]==[1,4,9,12,9,4,1]
            if not form and mask==F[-1][0] and name=='A2':
                assert P[:5]==[1,0,4,0,1]
            if verbose or name in ['A2','A3','C2','G2']:
                print(name,['sc','adj'][form],mask,m,deg,f,P[:deg+1],sum(P)>>f)
    print(name,'faces',len(F),'two lattices',len(F)*2,'max q',qmax,'Weyl dimensions',cnt,flush=True)
    return 2*len(F),cnt
if __name__=='__main__':
    cases=[t+str(i) for t,f in [('A',1),('B',2),('C',2),('D',4)] for i in range(f,8)]
    cases+=['G2','F4','E6','E7','E8']
    print('Small cases: type lattice support-mask dim socle-degree f numerator inferred-cone-multiplicity')
    records=[test(t) for t in cases]
    print('types, sc/adj faces, Weyl dimensions checked',len(cases),*map(sum,zip(*records)))

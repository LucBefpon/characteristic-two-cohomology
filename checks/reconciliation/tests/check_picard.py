"""Finite falsification checks for §§10.1–10.3, over the simply connected lattice.
All fixed binary cocharacters, including cocharacters contained in the reduced torus,
are tested.  Signed permutations act on the complete set of positive and negative roots.
"""
import sys
sys.dont_write_bytecode=True
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'independent'/'tests'))
from root_data import *
from collections import Counter
import json

def check(R):
    C=Counter(systems=1)
    n=R.n;P=R.pos
    ix={a:i for i,a in enumerate(P)}
    for a in P:ix[opp(a)]=~ix[a]
    # Signed indices use bitwise complement for negation. Index 0 stays distinct from ~0.
    ident=tuple(range(len(P)))
    refl={i:tuple(ix[vsub(b,scale(R.pair(b,a),a))] for b in P) for i,a in enumerate(P)}
    decompositions=[[(j,ix[b]) for j,a in enumerate(P[:i]) if (b:=vsub(z,a)) in ix and ix[b]>=0] for i,z in enumerate(P)]
    @lru_cache(None)
    def subsystem(v):
        S={i for i,a in enumerate(P) if (bits(R.wt[a])&v).bit_count()%2==0}
        return tuple(i for i in sorted(S) if not any(j in S and k in S for j,k in decompositions[i]))
    center={i for i in range(1<<n) if all((i&bits(wt)).bit_count()%2==0 for wt in R.mat)}
    def compose(A,B):return tuple(A[i] if i>=0 else ~A[~i] for i in B)
    def d(z,eta):return dot(lin(z,R.mat),eta)
    for J,w,K,images,fixed,om in R.labels():
        if om:continue
        C['open_labels']+=1
        N=[a for a in P if images[a]==opp(a)]
        k=len(K);p=len(P)-len(fixed)//2
        # Integral cocharacter lifts of binary vectors in the moving derived torus.
        moving={0:R.zero}
        for a in N:
            u=R.co[a];b=bits(u)
            if b not in moving:moving.update({b^v:vadd(uv,u) for v,uv in moving.items()})
        assert len(moving)==2**k
        delta=vecsum([a for a in P if a not in fixed],n)
        chi=vecsum([a for a in P if a not in fixed and a not in K],n)
        assert delta==vecsum([scale(sum(R.co[a]),a) for a in K],n)
        assert chi==vecsum([scale(sum(R.co[a])-1,a) for a in K],n)
        etaL=vecsum([R.co[a] for a in K],n)
        ddelta=d(delta,R.eta)
        assert ddelta==d(delta,etaL) and not ddelta%2
        assert all((i in J)==(x==0) and x>=0 for i,x in enumerate(lin(delta,R.mat)))
        # Both extremes. Compute ranks of 1-w by exact Weyl movement on the two
        # simple lattices and check the determinant of the squared dilation.
        for form in ['sc','ad']:
            x,y=R.isog(form)
            a=k-binary_rank([bits(y[b]) for b in K])
            b=k-binary_rank([bits(x[b]) for b in K])
            r=binary_rank([bits(vsub(u,v)) for u,v in zip(R.base,w if form=='ad' else tuple(R.co[t] for t in w))])
            assert a+b==k-r
            assert d(chi,etaL)+2*(k-a)+4*a==ddelta+2*a
            shift=ddelta//2+a
            assert (k==0)==(shift==0)
            if R.label=='A1' and not J:assert shift=={'sc':1,'ad':2}[form]
            if form=='sc' and not J and R.label in ['C2','G2']:assert (a+b,a)==(2,int(R.label=='G2'))
            C['determinants']+=1;C['with_additive_part']+=int(a>0)
        # The inclusion in 10.2 is a distinct, stronger test. On the cover an
        # original allowed weight has paired coordinates equal, fixed ones even.
        g=[vecsum([scale(R.co[b][i],R.wt[b]) for b in K],n) for i in range(n)]
        assert all(R.dual(z)==z for z in g)
        inclusion=all(z[i]%2==0 for z in g for i,j in enumerate(R.opposition) if i==j)
        C['lattice_inclusion']+=int(inclusion)
        if not J:assert inclusion
        W=tuple(ix[images[a]] for a in P)
        for v in range(1<<n):
            u=vecsum([R.co[t] for i,t in enumerate(w) if v>>i&1],n)
            if bits(u)!=v:continue
            C['fixed_vectors']+=1
            if v==0:continue
            C['nonzero_fixed']+=1
            S=subsystem(v)
            # Factor w by reflections in roots which kill v(mu_2). A residual
            # chamber symmetry or a different action on the complement would fail.
            residual=W; steps=0; word=[]
            while (i:=next((i for i in S if residual[i]<0),None)) is not None:
                assert not (bits(R.wt[P[i]])&v).bit_count()%2
                residual=compose(residual,refl[i]);steps+=1;word.append(i)
                assert steps<=len(P)
            assert residual==ident,(R.label,J,v,word,residual)
            for i in reversed(word):residual=compose(residual,refl[i])
            assert residual==W
            C['reflections']+=steps
            if v in center and v in moving:
                # z = lift(mu_2), t = lift(mu_4), with (1-w)t=z.
                # Comparing on mu_4 checks a schematic character, not k-points.
                lift=moving[v]
                assert lin(lift,tuple(R.co[t] for t in w))==opp(lift)
                assert dot(lin(delta,R.mat),lift)==2*sum(lift)
                assert (-dot(lin(delta,R.mat),lift)-2*v.bit_count())%4==0
                C['nonzero_moving_center_vectors']+=1
                C['nontrivial_canonical_values']+=v.bit_count()%2
        if not J:assert center<=set(moving)
    return C

if __name__=='__main__':
    cases={label:check(Roots(label)) for label in labels()}
    print(json.dumps({'totals':dict(sum(cases.values(),Counter())),'by_type':cases},indent=1))


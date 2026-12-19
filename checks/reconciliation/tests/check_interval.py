"""Group-level, integral-root and classical matrix tests for 9.1-9.7.
The ring tests in the first pass used Lie brackets. Here we retain all root parameters.
"""
import sys
sys.dont_write_bytecode=True
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'independent'/'tests'))
from root_data import *
from check_jets import Test,xs
from collections import Counter
from math import comb
import json

def run(R):
    # Compute Ad(x_a(t)) as polynomials in t for root and toral basis vectors.
    # The toral basis is the simple coroot basis on the simply connected cover.
    T=Counter()
    @lru_cache(None)
    def act(a,z):
        terms={(0,z)}
        if isinstance(z,int):
            if R.wt[a][z]&1:terms.add((1,a))
        elif z==opp(a):
            terms.add((2,a))
            terms.update((1,i) for i,m in enumerate(R.co[a]) if m&1)
        elif z!=a:
            p=0
            while vsub(z,scale(p+1,a)) in R.co:p+=1
            j=1
            while (y:=vadd(z,scale(j,a))) in R.co:
                if comb(p+j,j)&1:terms.add((j,y))
                j+=1
        return frozenset(terms)
    def apply(a,terms):
        r=set()
        for i,y in terms:
            for j,z in act(a,y):r^={(i+j,z)}
        return r
    def inverse_check(a,z):
        assert apply(a,act(a,z))=={(0,z)}
    def stays(a,z):return act(a,z)=={(0,z)}
    candidate=list(R.labels())
    labs=[t for t in candidate if not t[-1]]
    T['candidates']=len(candidate);T['labels']=len(labs)
    for J,w,K,images,fixed,om in candidate:
        l=len(K);p=R.G-len(fixed)//2
        middle={xi:b for b in K for xi in fixed if vadd(xi,b) in R.co}
        sing=fixed-set(middle)
        # Check the node deletion identity, both in the original open cases and the others.
        walls={j for j in J if R.base[j] in om}
        assert 2*len(walls)==len(om)
        assert all(R.opposition[j]==j for j in walls)
        assert all(not R.pair(R.base[j],R.base[k]) for j in walls for k in J-{j})
        _,reduced,Kred,_,fixedred,_=next(q for q in labs if q[0]==J-walls)
        assert len(Kred)+R.G-len(fixedred)//2==l+p+len(om)
        # Include all singleton subgroups, in both signs. Check not just first derivatives.
        for a in sing:
            for e in sing:
                A=act(a,e)
                assert all(isinstance(r,int) or r in sing for j,r in A)
                inverse_check(a,e)
                T['singleton_columns']+=1
                T['higher_singletons']+=int(any(j>=2 for j,r in A))
                T['higher_nonopposite']+=int(e!=opp(a) and any(j>=2 for j,r in A))
            for b in K:
                assert stays(a,b) and stays(a,opp(b))
                assert R.pair(a,b)==R.pair(b,a)==0
            for xi,b in middle.items():
                A=act(a,xi)
                assert all(middle.get(y)==b for j,y in A)
                inverse_check(a,xi)
                for d in (b,opp(b)):
                    B=act(a,vadd(xi,d))
                    assert B=={(i,vadd(y,d)) for i,y in A}
                    # Shift, apply the full parameter matrix, unshift via the actual Lie bracket.
                    C={(i,R._brackets[y,opp(d)]) for i,y in B}
                    assert C==A and apply(a,C)=={(0,xi)}
                    T['shifted_columns']+=1
                    T['nonconstant_columns']+=int(len(B)>1)
                    T['higher_shifts']+=int(any(i>=2 for i,y in B))
        if om:continue
        for I,wp,Kp,imp,fip,omp in labs:
            if not I<=J:continue
            T['intervals']+=1;T['strict']+=int(I!=J)
            # Compute the relative Weyl element independently in W_J.
            u=R.product(R.wlong(J),R.wlong(I))
            assert R.product(u,w)==R.product(w,u)==wp
            assert R.product(u,u)==R.base
            assert all(R.action(u,b)==b for b in K)
            assert all(R.action(u,a)==imp[a] for a in fixed)
            Ku=R.cascade([a for a in R.pos if a in fixed and R.action(u,a)==opp(a)])
            assert all(imp[a]==opp(a) for a in K+Ku)
            assert len(Ku)+len(K)==len(Kp)
            assert all(R.action(u,e)==R.cascade_action(Ku,e) for e in R.base)
            assert not any((a,R.action(u,a)) in R._brackets for a in fixed)
            assert len({a for a in fixed if R.action(u,a)==a})==len(fip)
            assert p+l+len(Ku)+(len(fixed)-len(fip))//2==R.G-len(fip)//2+len(Kp)
            for xi,b in middle.items():
                T['middle']+=1;T['strict_middle']+=int(I!=J)
                z=R.action(u,xi)
                assert middle[z]==b and z in (xi,opp(xi))
                if z==xi:
                    T['middle_fixed']+=1
                    assert all(stays(xi,opp(c)) for c in Ku)
                else:
                    T['middle_negated']+=1
                    assert all(imp[y]==opp(y) for y in [xi,vadd(xi,b),vsub(xi,b)])
    return dict(T)

def matrix(model,n):
    # Compute independently in the natural matrix Lie algebra and compare to the labels.
    M=Test(model,n);R=M.R
    rows=[]
    for J,w,K,images,fi,om in R.labels():
        if om:continue
        X,N,y,x=M.representatives(K,images)
        assert M.mul(X,X)==0
        def project(H):
            return H^M.I if M.pgl and H&1 else H
        D=binary_rank(project(M.bracket(a,X)) for a in M.g)
        Dg=binary_rank(project(a^M.multiply([N,a,N])) for a in M.g)
        p=R.G-len(fi)//2
        a=binary_rank([project(h^M.multiply([N,h,N])) for h in M.h])
        assert D==Dg==p+a
        val=binary_rank(M.cols(X))
        if M.sym:
            # J X is the symmetric form. Test alternation directly on standard basis vectors.
            alt=all(not (M.row(X,i)>>(i^1)&1) for i in range(M.m))
            assert D==val*(2*n-val)
        else:
            alt=None
            assert D==2*val*(M.m-val)-int(2*val==M.m and model in ('SL','PGL'))
        domain='ad' if M.pgl else 'sc'
        if model!='GL':assert D==R.adrank(K,domain)
        rows.append(dict(J=[i+1 for i in sorted(J)],dim=p+len(K),rank=D,p=p,a=a,
                         natural_matrix_rank=val,alternating=alt))
    return sorted(rows,key=lambda row:(row['dim'],row['rank']))
if __name__=='__main__':
    d={label:run(Roots(label)) for label in labels()}
    M={model+str(n*2 if model=='Sp' else n+1):matrix(model,n)
       for model in ['SL','GL','PGL','Sp'] for n in range(1,6)}
    print(json.dumps(dict(totals=dict(sum((Counter(x) for x in d.values()),Counter())),roots=d,matrix=M),
                     ensure_ascii=False,indent=1))


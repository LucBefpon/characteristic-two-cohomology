"""Matrix equation and scalar cutoff checks for 12.2 and the GL consequence.
The coefficient field in every ideal-membership test is F2.
"""
from root_data import *
from check_matrices import RowBasis,addterms
from itertools import permutations
from math import comb
from collections import Counter
import json

def minimal(n,s):return (s&(s-1))==0 and (2*s<=n+1)

def block(n,s):
    # Use the full truncated diagonal ring, including the extra blocks when n>2s-1.
    # A lower elementary symmetric sum times a square-free monomial has one
    # coefficient at each superset of that monomial's support of size s.
    rows=list(combinations(range(n),s))
    cols={}
    for i,R in enumerate(rows):
        for size in range(1,s):
            for C in combinations(R,size):
                cols[C]=cols.get(C,0)^(1<<i)
    v=(1<<len(rows))-1
    base={}
    for mask in cols.values():
        while mask:
            j=mask.bit_length()-1
            if j not in base:
                base[j]=mask;break
            mask^=base[j]
    while v and (j:=v.bit_length()-1) in base:v^=base[j]
    # For this particular diagonal specialization the minimal scalar has to
    # survive. All the claimed dependencies must persist as well.
    assert bool(v)==minimal(n,s),(n,s)
    return [s,len(rows),len(cols),len(base),bool(v)]

def cutoff(n):
    result=[]
    for s in range(1,n+1):
        # The coefficient of a fixed term in C_i C_(s-i).
        via_prod=any(comb(s,i)%2 for i in range(1,s))
        assert via_prod==(s&(s-1)!=0)
        if 2*s>n+1:
            f=n-s+1
            assert f<s
            # Test inclusion-exclusion for every possible intersection size
            # of a fixed s-set with the chosen f-set.
            for a in range(max(0,f+s-n),min(f,s)+1):
                assert sum(comb(a,b) for b in range(1,a+1))%2==1
        if minimal(n,s):
            assert comb(2*s-1,s)%2==1
            assert all(comb(s+j-1,j)%2==0 for j in range(1,s))
            result.append(s)
    return result

def expected(n,limit):
    # Weights of the untwisted squares on the GL_n cone. Take paired
    # fundamental weights, doubled at the central fixed node.
    if n==1:return [1]+[0]*limit
    R=Roots('A'+str(n-1))
    out=[0]*(limit+1)
    gens=[vadd(R.base[i],R.base[n-2-i]) for i in range(n//2)]
    for cnt in product(*(range(limit//(i+1)+1) for i in range(len(gens)))):
        d=sum((i+1)*x for i,x in enumerate(cnt))
        if d>limit:continue
        wt=vecsum([scale(x,g) for x,g in zip(cnt,gens)],R.n)
        assert dot(wt,R.eta)==2*d
        out[d]+=int(R.dim(wt))
    return out

def gl_matrices(n,limit):
    N=n*n
    def k(i,j):return i*n+j
    entries=[addterms([(k(i,r),k(r,j)) for r in range(n)]) for i in range(n) for j in range(n)]
    coeff=[addterms(tuple(k(i,j) for i,j in zip(S,P)) for S in combinations(range(n),s) for P in permutations(S)) for s in range(1,n+1)]
    gen=[(1,'trace',[coeff[0]]),(2,'matrix',entries)]
    gen.extend((s,'scalar',[coeff[s-1]]) for s in range(2,n+1))
    dims=[];classes={}
    for q in range(limit+1):
        mat=RowBasis()
        minimal_rel=Counter()
        for d,name,polys in gen:
            if q<d:continue
            for mon in combinations_with_replacement(range(N),q-d):
                for f in polys:
                    z=frozenset(tuple(sorted(t+mon)) for t in f)
                    if mat.push(z) and q==d:minimal_rel[name]+=1
        dims.append(comb(N-1+q,q)-len(mat.pivots))
        if minimal_rel:classes[q]=dict(minimal_rel)
        if q==1:assert minimal_rel=={'trace':1}
        if q==2:
            assert minimal_rel['matrix']==(n*n-1 if n>=3 else int(n==2))
        if q>=2:assert minimal_rel['scalar']==minimal(n,q)
    assert dims==expected(n,limit),(n,dims,expected(n,limit))
    return dict(n=n,max_degree=limit,dimensions=dims,new_relations=classes)

if __name__=='__main__':
    diagrams={n:cutoff(n) for n in range(1,129)}
    blocks={}
    for n in range(1,13):
        blocks[n]=[block(n,s) for s in range(1,n+1)]
        print('block',n,[a[0] for a in blocks[n] if a[-1]],flush=True)
    for n in range(13,17):
        blocks[n]=[block(n,8)]
        print('s=8 threshold',n,blocks[n][0],flush=True)
    gl=[]
    for n,d in enumerate((8,8,7,6,5,4,4,4),1):
        data=gl_matrices(n,d)
        gl.append(data);print(data,flush=True)
    with open('scalar-checks.json','w') as f:json.dump(dict(thresholds=diagrams,blocks=blocks,gl=gl),f,indent=1)
    print('TOTAL',sum(range(1,len(diagrams)+1)),'coefficient tests',sum(map(len,blocks.values())),'truncated-ring tests',len(gl),'GL presentations',sum(len(d['dimensions']) for d in gl),'coefficients')


"""Compare the printed parabolic claim to actual differentials over F_2. No data from earlier computations."""
from root_data import *
from operator import xor
from functools import reduce
from pathlib import Path
import json

def cycles(cols):
    piv={}
    result=[]
    for i,x in enumerate(cols):
        y=1<<i
        while x:
            p=x.bit_length()
            if p not in piv:
                piv[p]=x,y
                break
            a,b=piv[p]
            x^=a;y^=b
        if not x:result.append(y)
    return result
def inds(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def parityxor(xs):return reduce(xor,xs,0)

def check(R,form):
    ch,cc=R.isog(form)
    n=R.n
    allmask=(1<<n)-1
    weights=[R.zero]*n+list(R.roots)
    rootid={a:i+n for i,a in enumerate(R.roots)}
    need=[0]*n+[R.support[a] if max(a)<=0 else 0 for a in R.roots]
    d1=[]
    # coordinates indexed by a are dual to E_-a
    for i,w in enumerate(weights):
        terms=set()
        if i<n:
            terms.add((i,i))
            for a in R.pos:
                if cc[a][i]%2:terms.add(tuple(sorted((rootid[a],rootid[opp(a)]))))
        else:
            for j,u in enumerate(ch[w]):
                if u%2:terms.add((j,i))
            for a,b in R.splits[w]:terms.add(tuple(sorted((rootid[a],rootid[b]))))
        d1.append(terms)
    bywt=defaultdict(list)
    fullcheck=R.n<=4 and R.label!='F4'
    for i,j in combinations_with_replacement(range(len(weights)),2):
        a=vadd(weights[i],weights[j])
        if fullcheck or not bits(lin(a,R.mat) if form=='sc' else a):
            bywt[a].append((i,j))
    masks=[allmask]+list(range(allmask))
    dims=defaultdict(int)
    borel=defaultdict(int)
    nblocks=0;tests=0
    for a,pairs in bywt.items():
        # Nonzero scalar weights not even are automatically contractible; tested explicitly for small ranks.
        even=not bits(lin(a,R.mat) if form=='sc' else a)
        pw={p:i for i,p in enumerate(pairs)}
        nblocks+=1
        bdry=[sum(1<<pw[t] for t in d1[i]) for i,v in enumerate(weights) if a==v]
        triples={};req3=[];columns=[]
        for i,j in pairs:
            col=0
            for u,v in ((i,j),(j,i)):
                for b,c in d1[v]:
                    t=tuple(sorted((u,b,c)))
                    if t not in triples:
                        triples[t]=len(triples)
                        req3.append(need[u]|need[b]|need[c])
                    col^=1<<triples[t]
            columns.append(col)
        assert all(not parityxor(columns[i] for i in inds(y)) for y in bdry)
        # Equal parabolic masks on relevant cochains give the same finite computation.
        mask2=[need[i]|need[j] for i,j in pairs]
        groups=defaultdict(list)
        for mask in masks:
            m2=sum(1<<i for i,x in enumerate(mask2) if x&~mask==0)
            if not m2:continue
            if len(req3)>0:
                m3=sum(1<<i for i,x in enumerate(req3) if x&~mask==0)
            else:m3=0
            groups[m2,m3].append(mask)
        for (m2,m3),chosen in groups.items():
            jj=list(inds(m2))
            basis=[sum(1<<jj[i] for i in inds(y)) for y in cycles([columns[i]&m3 for i in jj])]
            if chosen[0]==allmask:globalcycles=basis
            bor=[v&m2 for v in bdry]
            assert all(not parityxor(columns[i]&m3 for i in inds(x)) for x in bor)
            imgs=[v&m2 for v in globalcycles]
            assert binary_rank(imgs+bor)==len(basis),(R.label,form,chosen,a,'restriction')
            assert all(not parityxor(columns[i]&m3 for i in inds(x)) for x in imgs)
            dim=len(basis)-binary_rank(bor)
            if any(a):
                squares=sum(1<<j for j in jj if pairs[j][0]==pairs[j][1])
                mixed=sum(1<<j for j in jj if n<=pairs[j][0]!=pairs[j][1])
                expect=[]
                if even and squares:expect.append(squares)
                if even and mixed and a not in R.co:expect.append(mixed)
                assert len(expect)==dim and binary_rank(expect+bor)==len(basis),(R.label,form,a,chosen,pairs,expect,basis,bor)
                assert all(not parityxor(columns[i]&m3 for i in inds(x)) for x in expect)
                if a in R.co and even:assert not d1[rootid[a]]
            if 0 in chosen and dim:
                borel[s(lin(a,R.mat))]=dim
            for mask in chosen:
                dims[mask]+=dim
            tests+=len(chosen)
    return {'parabolics':len(masks),'weight_blocks':nblocks,'mask_weight_tests':tests,'Borel_dim':dims[0],'G_dim':dims[allmask],'tested_all_weights':fullcheck,'Borel_weights':dict(borel) if form=='sc' and R.label in ('B3','B4','C3','C4','D4','F4','G2') else {}}

def s(w):return ','.join(map(str,w))
if __name__=='__main__':
    out={}
    for label in labels():
        R=Roots(label)
        for form in ('sc','ad'):
            r=check(R,form);out[label+'_'+form]=r
            print(label,form,r['parabolics'],r['mask_weight_tests'],r['Borel_dim'],r['G_dim'],flush=True)
    Path('parabolic-checks.json').write_text(json.dumps(out,indent=2)+'\n')
    print('TOTAL',sum(x['parabolics'] for x in out.values()),'system/form/mask triples and',sum(x['mask_weight_tests'] for x in out.values()),'weight tests')


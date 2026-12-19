"""Check U-highest vectors, their products, and lifting for standard Levis.
Use all coefficients of all positive Chevalley root groups on polynomial cochains.
A monomial's stored weight is that of its argument, so the cochain weight is its negative.
"""
from check_cochains import *
from math import comb
from fractions import Fraction
def toggle(terms):
    r=set()
    for m in terms:r.symmetric_difference_update([m])
    return frozenset(r)
def linear_sum(terms):
    r=set()
    for f in terms:r.symmetric_difference_update(f)
    return frozenset(r)
def times(x,y):
    return toggle(tuple(sorted(a+b)) for a in x for b in y)
def vec(rows,z):return linear_sum(rows[j] for j in bits_in(z))
def reduce_mod(x,piv):
    r=set()
    while x:
        a=max(x)
        if a in piv:x=x^piv[a]
        else:r.add(a);x=x-{a}
    return frozenset(r)
def put(x,piv):
    while x:
        a=max(x)
        if a not in piv:
            piv[a]=x
            return True
        x=x^piv[a]
    return False
def raise_action(S,a):
    # Contragredient action is pullback by x_a(-t), with -t=t here.
    # Calculate the column of Ad on each basis vector, then transpose.
    idx={v:i+S.n for i,v in enumerate(S.x)}
    rows=[[(0,i)] for i in range(len(S.d))]
    for i,n in enumerate(S.x[a]):
        if n%2:rows[idx[a]].append((1,i))
    for b in S.x:
        if b==opp(a):
            for i,n in enumerate(S.y[a]):
                if n%2:rows[i].append((1,idx[b]))
            rows[idx[a]].append((2,idx[b]))
        elif b!=a:
            v=vsub(b,a);p=0
            while v in idx:
                p+=1;v=vsub(v,a)
            v=vadd(b,a);j=1
            while v in idx:
                if comb(p+j,j)&1:rows[idx[v]].append((j,idx[b]))
                j+=1;v=vadd(v,a)
    def act(z):
        y=toggle((sum(x for x,i in legs),tuple(sorted(i for x,i in legs))) for m in z for legs in product(*(rows[j] for j in m)))
        r=defaultdict(set)
        for d,m in y:
            if d:r[d].add(m)
        return {d:frozenset(ms) for d,ms in r.items()}
    for i,row in enumerate(rows):
        if len(row)==1 and not any(len(rows[j])>1 for m in S.d[i] for j in m):continue
        t=act(S.d[i])
        for j,k in row:
            if j:
                v=frozenset(S.d[k])
                t[j]=t.get(j,frozenset())^v
                assert S.weights[k]==vsub(S.weights[i],scale(j,a))
        assert not any(t.values()),(S.names,S.steps,a,i)
    return act
def expected(S,q):
    out=set()
    for u in product(*(range(q//d+1) for v,d in S.gen)):
        if sum(i*d for i,(v,d) in zip(u,S.gen))!=q:continue
        high=vecsum([scale(k,v) for k,(v,d) in zip(u,S.gen)],S.n)
        cur=high
        for sp,cx in zip(S.steps,S.convert):
            if any(dot(cur,pick(S.n,z))%2 for z in sp):break
            cur=cx(cur)
        else:out.add(high)
    return out
class Block:
    def __init__(self,mons,images,bd):
        self.reps=[]
        piv=bd.copy()
        for z in relations(images):
            v=frozenset(mons[i] for i in bits_in(z))
            if put(v,piv):self.reps.append(v)
        self.signatures=[set() for v in self.reps]
    def high(self,levi):
        cols=[frozenset((a,j,m) for mask,a,j,m in v if not (mask&~levi)) for v in self.signatures]
        return [vec(self.reps,z) for z in relations(cols)]
def test(S,bound,levibound,retain_all):
    info=Counter()
    full=(1<<S.semi)-1
    roots=[a for a in S.pos if sum(a)==1]
    assert len(roots)==S.semi
    # Pairings on the simply connected derived cover and positive coroots.
    Y={};X={};i=0
    for R in S.types:
        for a in R.roots:X[pad(a,i,S.n)]=pad(R.wt[a],i,S.n);Y[pad(a,i,S.n)]=pad(R.co[a],i,S.n)
        i+=R.n
    @lru_cache(None)
    def high_wt(w):
        x=vecsum([scale(-w[a.index(1)],X[a]) for a in roots],S.n)
        assert all(t%2==0 for t in x)
        return tuple(t//2 for t in x)
    @lru_cache(None)
    def dim(w,L):
        h=high_wt(w)
        assert all(t>=0 for j,t in enumerate(h) if L>>j&1)
        d=prod(Fraction(dot(h,Y[a])+sum(Y[a]),sum(Y[a])) for a in S.pos if not S.mask[a]&~L)
        assert int(d)==d and d>=1
        return int(d)
    acts={a:raise_action(S,a) for a in S.pos}
    need=S.need
    def supported(m,L):return all(not need[j]&~L for j in m)
    def keep(x,L):return frozenset(m for m in x if supported(m,L))
    data=[];full_high={};boundaries={}
    theory=S.predicts(bound)
    for q in range(bound+1):
        groups=S.groups(q,retain_all)
        prev=defaultdict(list)
        if q:
            for w,ms in S.groups(q-1,True).items():prev[w]=[vanish(m,S.d) for m in ms]
        all_out={}
        full_dim=0;full_src=None
        for L in ([full]+(list(range(full)) if q<=levibound else [])):
            bds=defaultdict(dict)
            for w,ds in prev.items():
                for v in ds:
                    u=v if L==full else keep(v,L)
                    if u:put(u,bds[w])
            blocks={}
            for w,ms in groups.items():
                if any(t and not (L>>j&1) for j,t in enumerate(w)):continue
                if L==full:ms1=ms
                else:ms1=[m for m in ms if supported(m,L)]
                if not ms1:continue
                imgs=[vanish(m,S.d) for m in ms1]
                if L!=full:imgs=[keep(f,L) for f in imgs]
                block=Block(ms1,imgs,bds[w])
                if block.reps:
                    assert all(not sum(S.x[tuple(1 if j==k else 0 for j in range(S.n))][i]*w[k] for k in range(S.semi))%2 for i in range(S.n))
                    blocks[w]=block
            if L==full:
                full_src=blocks
                full_dim=sum(len(blk.reps) for blk in blocks.values())
                assert full_dim==theory[q]
                info['full_cohomology_dimension']+=full_dim
            for a,act in acts.items():
                if S.mask[a]&~L:continue
                for w,blk in blocks.items():
                    for v,signature in zip(blk.reps,blk.signatures):
                        info['root_actions']+=1
                        for j,out in act(v).items():
                            if L!=full:out=keep(out,L)
                            if not out:continue
                            ww=vsub(w,scale(j,a))
                            assert all(vecsum([S.weights[k] for k in m],S.n)==ww for m in out)
                            rep=reduce_mod(out,bds[ww])
                            info['coefficients']+=1
                            if j%2:
                                info['odd_coefficients']+=1
                                assert not rep,(S.names,L,a,w,j,rep)
                            if rep:
                                assert ww in blocks
                                assert not keep(linear_sum(vanish(m,S.d) for m in rep),L)
                                info['nonzero_higher_actions']+=1
                                signature.update((S.mask[a],a,j,m) for m in rep)
            rank_sum=0;levi_sum=0;kernel_sum=0;ng=0;nl=0
            for w,blk in full_src.items():
                hb=blk.high(L)
                if not hb:continue
                size=dim(w,L)
                ng+=len(hb);rank_sum+=size*len(hb)
                sig=[];target=[]
                if w in blocks:
                    target=blocks[w].high(L)
                    sig=[reduce_mod(keep(x,L),bds[w]) for x in hb]
                    goal=[reduce_mod(x,bds[w]) for x in target]
                    piv={}
                    for x in sig:put(x,piv)
                    assert len(piv)==len(goal)
                    assert not any(put(x,piv) for x in goal)
                info['source_highest_vectors']+=len(hb)
                info['lifted_highest_vectors']+=len(target)
                kernel_sum+=(len(hb)-len(target))*size
                if L==full:
                    assert len(hb)==1
                    wt=high_wt(w)
                    assert wt not in all_out
                    all_out[wt]=(w,hb[0])
            for w,blk in blocks.items():
                kb=blk.high(L)
                if kb:
                    assert w in full_src and full_src[w].high(L)
                    nl+=len(kb)
                    levi_sum+=len(kb)*dim(w,L)
            ldim=sum(len(blk.reps) for blk in blocks.values())
            assert rank_sum==full_dim and levi_sum==ldim and kernel_sum==full_dim-ldim
            info['levi_degree_blocks']+=1
            info['nonzero_kernels']+=int(full_dim>ldim)
            if L==full:
                assert set(all_out)==expected(S,q),(S.names,S.steps,q,all_out.keys(),expected(S,q))
                full_high[q]=all_out
                data.append([q,full_dim,len(all_out)])
                boundaries[q]=bds
        for j in range(1,q//2+1):
            for t,(u,z) in full_high[j].items():
                for r,(v,x) in full_high[q-j].items():
                    s=vadd(t,r);w=vadd(u,v)
                    ww,target=full_high[q][s];assert w==ww
                    assert not reduce_mod(times(x,z)^target,boundaries[q][w]),(S.names,q,j,t,r)
                    info['highest_products']+=1
    return dict(types=S.names,torus=S.tdim,quotient=S.steps,max_degree=bound,levi_max=levibound,all_weights=retain_all,dims=data,counts=dict(info))
if __name__=='__main__':
    cases=[]
    for names,t,r,q,d,allw in [
          ([],0,0,2,2,True),([],2,0,4,4,True),(['A1'],0,1,7,7,True),(['A1'],1,1,5,5,True),
          (['A1','A1'],0,1,5,5,True),(['A1','A1'],1,1,4,4,True),(['A2'],0,0,5,5,True),
          (['A3'],0,2,4,4,True),(['A3'],1,1,4,4,False),(['A4'],0,0,4,4,False),
          (['B2'],0,1,5,5,True),(['C2'],1,1,4,4,True),(['A1','C2'],0,1,4,4,True),
          (['B3'],0,1,4,4,False),(['C3'],0,1,4,4,False),(['G2'],0,0,5,5,True),
          (['D4'],0,1,4,4,False),(['A5'],0,1,3,3,False),(['C4'],0,1,3,3,False),
          (['F4'],0,0,4,3,False),(['E6'],0,0,3,2,False),(['E7'],0,1,3,2,False),
          (['E8'],0,0,3,2,False)]:
        for S in options(names,t,r):
            row=test(S,q,d,allw)
            cases.append(row)
            print(names,t,S.steps,row['dims'],row['counts'],flush=True)
    stats=Counter()
    for r in cases:stats.update(r['counts'])
    print('Totals',len(cases),sum(len(r['dims']) for r in cases),stats)
    with open('highest-checks.json','w') as f:json.dump(cases,f,indent=1)

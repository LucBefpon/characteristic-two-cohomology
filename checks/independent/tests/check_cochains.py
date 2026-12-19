"""Independent low-degree tests for A, B, 7.3, 11.7–8, including central quotients.
The cochain computation uses the Lie square on the actual quotient lattice and
ordinary symmetric monomials. Predictions use highest weights on the cover.
"""
from root_data import *
from check_quotients import half_change,orthogonal,subspaces,pad,basis,pick
from collections import Counter
from itertools import chain
import json
@lru_cache(None)
def root(name):return Roots(name)
def vanish(m,d):
    col=set()
    # An even exponent has zero derivative. Toggle terms instead of summing signs.
    for j in set(m):
        if m.count(j)%2:
            other=list(m);other.remove(j)
            for pair in d[j]:col.symmetric_difference_update([tuple(sorted(other+list(pair)))])
    return frozenset(col)
def relations(cols):
    piv={}
    for i,x in enumerate(cols):
        u=1<<i
        while x:
            a=max(x)
            if a not in piv:
                piv[a]=x,u
                break
            b,v=piv[a];x=x^b;u^=v
        if not x:yield u
def bits_in(m):
    while m:
        h=m&-m
        yield h.bit_length()-1
        m-=h
def kernel(mset,images,retain=lambda m:True):
    return list(relations([frozenset(x for x in images[m] if retain(x)) for m in mset]))
class System:
    def __init__(self,names,tdim,steps):
        self.names=names
        self.types=[root(s) for s in names]
        self.semi=sum(x.n for x in self.types)
        self.n=n=self.semi+tdim
        self.tdim=tdim
        self.zero=(0,)*n
        self.x={}
        self.y={}
        self.gen=[]
        self.splits=defaultdict(list)
        self.sign={}
        self.pos=[]
        self.mask={}
        self.steps=steps
        i=0
        for R in self.types:
            def extend(a):return pad(a,i,n)
            for x in R.mweights():
                self.gen.append((extend(x),dot(x,R.eta)))
            for a in R.roots:
                z=extend(a)
                self.x[z]=extend(R.wt[a])
                self.y[z]=extend(R.co[a])
                self.splits[z]=[(extend(b),extend(c)) for b,c in R.splits[a]]
                self.mask[z]=R.support[a]<<i
                if min(a)>=0:self.pos.append(z)
            i+=R.n
        self.convert=[]
        for sp in steps:
            cy,cx=half_change(n,sp)
            self.x={a:cx(x) for a,x in self.x.items()}
            self.y={a:cy(y) for a,y in self.y.items()}
            self.convert.append(cx)
        self.weights=[self.zero]*n+list(self.x)
        loc={a:i+n for i,a in enumerate(self.x)}
        self.parity=[0]*n+[bits(v) for v in self.x.values()]
        self.negneed=[0]*n+[self.mask[a] if max(a)<=0 else 0 for a in self.x]
        self.need=[0]*n+list(self.mask.values())
        d=[]
        for i in range(n):
            terms=[(i,i)]
            for a in self.pos:
                if self.y[a][i]&1:terms.append(tuple(sorted((loc[a],loc[opp(a)]))))
            d.append(terms)
        for a in self.x:
            terms=[(j,loc[a]) for j,z in enumerate(self.x[a]) if z&1]
            terms.extend(tuple(sorted([loc[b],loc[c]])) for b,c in self.splits[a])
            d.append(terms)
        self.d=d
        for j,f in enumerate(d):
            col=set()
            for pair in f:
                col.symmetric_difference_update(vanish(pair,d))
                assert vadd(self.weights[pair[0]],self.weights[pair[1]])==self.weights[j]
            assert not col
    def predicts(self,qmax):
        out=[0]*(qmax+1)
        for mults in product(*(range(qmax//h+1) for v,h in self.gen)):
            deg=sum(k*h for k,(v,h) in zip(mults,self.gen))
            if deg>qmax:continue
            wt=vecsum([scale(k,v) for k,(v,h) in zip(mults,self.gen)],self.n)
            cur=wt
            for sp,cx in zip(self.steps,self.convert):
                if any(dot(cur,pick(self.n,z))%2 for z in sp):break
                cur=cx(cur)
            else:
                pos=0;dim=1
                for R in self.types:
                    dim*=R.dim(wt[pos:pos+R.n])
                    pos+=R.n
                assert int(dim)==dim
                out[deg]+=int(dim)
        return out
    def groups(self,q,allweights):
        # Degree zero has one empty monomial, including for a rank-zero group.
        G=defaultdict(list)
        for m in combinations_with_replacement(range(len(self.weights)),q):
            parity=0
            for i in m:parity^=self.parity[i]
            if not allweights and parity:continue
            wt=vecsum([self.weights[i] for i in m],self.n)
            G[wt].append(m)
        return G
    def test(self,qmax,restr):
        dims=[];tests=Counter();mcounts=[];hist=[]
        prev={}
        allweights=len(self.d)<=12 and qmax<=8
        for q in range(qmax+1):
            G=self.groups(q,allweights)
            this={};ncyc=0
            mcounts.append(sum(map(len,G.values())))
            nw=0
            for wt,mons in G.items():
                images={m:vanish(m,self.d) for m in mons}
                local=kernel(mons,images)
                bdry=prev.get(wt,[])
                loc={m:j for j,m in enumerate(mons)}
                bv=[sum(1<<loc[m] for m in b) for b in bdry]
                assert binary_rank(local+bv)==len(local)
                dim=len(local)-binary_rank(bv)
                ncyc+=dim;nw+=int(bool(dim))
                this[wt]=[z for z in images.values() if z]
                if q<=restr:
                    for kind in ('Levi','parabolic'):
                        if kind=='parabolic' and q>2:continue
                        req=self.negneed if kind=='parabolic' else self.need
                        patterns=set()
                        for pm in range(1<<self.semi):
                            allowed=[not (m&~pm) for m in req]
                            def keep(m):return all(allowed[j] for j in m)
                            inds=[i for i,m in enumerate(mons) if keep(m)]
                            if not inds:continue
                            inc=tuple(inds)
                            # Restricted matrix may depend on omitted cubic variables,
                            # even when the quadratic monomials are identical.
                            signature=inc,tuple(frozenset(x for x in images[mons[i]] if keep(x)) for i in inds)
                            if signature in patterns:continue
                            patterns.add(signature)
                            kl=list(relations(signature[1]))
                            rep=[sum(1<<inds[i] for i in bits_in(r)) for r in kl]
                            mask=sum(1<<j for j in inds)
                            res=[x&mask for x in local]+[x&mask for x in bv]
                            assert binary_rank(rep+res)==binary_rank(res)==len(rep),(self.names,self.steps,wt,pm,q,kind)
                            tests[kind]+=1
            assert all(not v or k in G for k,v in prev.items())
            prev=this
            dims.append(ncyc);hist.append(nw)
        expected=self.predicts(qmax)
        assert dims==expected,(self.names,self.steps,dims,expected)
        return {'simple_factors':self.names,'torus_rank':self.tdim,'quotient_steps':self.steps,
                'dims':dims,'nonempty_cohomology_weights':hist,'all_weights':allweights,'monomials':mcounts,
                'nonempty_restriction_blocks':dict(tests),'levi_max':restr,'parabolic_max':min(2,restr)}
def options(names,t,depth):
    def step(st,level):
        S=System(names,t,st)
        yield S
        if level:
            cen=orthogonal([bits(v) for v in S.x.values()],S.n)
            for sp in subspaces(cen):
                if sp:yield from step(st+[sp],level-1)
    yield from step([],depth)
if __name__=='__main__':
    specs=[
        ([],0,0,4,4),([],2,1,6,6),
        (['A1'],0,1,8,8),(['A1'],1,1,7,7),(['A1','A1'],0,1,6,6),
        (['A1','A1'],1,1,4,4),(['A1','A1','A1'],0,1,4,4),
        (['A2'],0,0,6,6),(['A3'],0,2,4,4),(['A3'],1,1,3,3),
        (['B2'],0,1,5,5),(['C2'],1,1,4,4),(['A1','C2'],0,1,4,4),
        (['A1','A3'],0,1,3,3),(['C2','C2'],0,1,3,3),
        (['B3'],0,1,4,3),(['C3'],0,1,4,3),(['G2'],0,0,5,4),
        (['A4'],0,0,4,3),(['A5'],0,1,3,2),(['B4'],0,1,3,2),(['C4'],0,1,3,2),(['D4'],0,1,3,2),
        (['F4'],0,0,3,2),(['E6'],0,0,3,0),(['E7'],0,1,3,0),(['E8'],0,0,3,0)]
    results=[]
    for names,t,depth,q,d in specs:
        for S in options(names,t,depth):
            result=S.test(q,d)
            results.append(result)
            print(names,t,S.steps,result['dims'],result['nonempty_restriction_blocks'],flush=True)
    print('TOTAL',len(results),'lattices',sum(len(x['dims']) for x in results),'dimensions',
          sum(sum(x['monomials']) for x in results),'cochains',
          *[(k,sum(x['nonempty_restriction_blocks'].get(k,0) for x in results)) for k in ('Levi','parabolic')])
    with open('cochain-checks.json','w') as f:json.dump(results,f,indent=1)

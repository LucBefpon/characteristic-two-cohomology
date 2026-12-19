"""Restriction on cocycles in degrees 1 and 2, in all standard parabolics.
Independent of the proof using extremal matrix coefficients. Construct
the full Koszul differential including toral and opposite root terms.
Compute restriction by dropping variables, then compare kernels and
check the nonzero weight formula. Standard library only.
"""
from characters import *

def rank(rows):
    pivots={}
    for a in rows:
        while a:
            p=a.bit_length()
            if p in pivots:a^=pivots[p]
            else:
                pivots[p]=a
                break
    return len(pivots)

def kernel(rows):
    pivots={}
    for i,a in enumerate(rows):
        b=1<<i
        while a:
            p=a.bit_length()
            if p in pivots:
                w,z=pivots[p]
                a^=w;b^=z
            else:
                pivots[p]=a,b
                break
        if not a:yield b

def joined(t,u):
    a=simple(t);b=simple(u)
    return tuple(x+(0,)*len(b) for x in a)+tuple((0,)*len(a)+x for x in b)

def middles(t,u=None):
    # All quotients by a single mu_2, including diagonal ones.
    A=joined(t,u) if u else simple(t)
    n=len(A)
    for v in product(range(2),repeat=n):
        if sum(v)==0 or any(dot(a,v)%2 for a in A):continue
        if u:
            m=len(simple(t))
            if not(sum(v[:m]) and sum(v[m:])):continue
        i=v.index(1)
        L=tuple(add(e(n,j),e(n,i)) if v[j] else e(n,j) for j in range(n))
        name=t+('*'+u if u else '')+'/'+''.join(map(str,v))
        yield Test(name,A,L)

def check(g,q=2):
    # All non-even weights are contractible by the torus.
    n=g.n
    req=[0]*n+[sum(1<<j for j,z in enumerate(a) if z<0) for a in sorted(g.rt)]
    @cache
    def needed(m):
        x=0
        for i in m:x|=req[i]
        return x
    @cache
    def domain(supports):
        # For each distinct projection save one rank computation.
        d=Counter()
        for J in range(1<<n):
            m=0
            for i,a in enumerate(supports):
                if not a&~J:m|=1<<i
            d[m]+=1
        return d
    groups=defaultdict(list)
    origins=defaultdict(list)
    for m in combinations_with_replacement(range(len(g.d)),q-1):
        b=0
        for i in m:b^=g.mask[i]
        if not b and q>1:
            origins[tuple(map(sum,zip(*(g.wactual[k] for k in m))))].append(m)
        for j in g.byparity.get(b,()):
            if m and m[-1]>j:continue
            p=m+(j,)
            w=tuple(map(sum,zip(*(g.wactual[k] for k in p))))
            assert not bits(w)
            groups[w].append(p)
    rootset=set(g.wactual[n:])
    counts=Counter()
    for w,monos in groups.items():
        ix={m:j for j,m in enumerate(monos)}
        incoming={sum(1<<ix[m] for m in g.diff(j)) for j in origins[w]}
        squares=sum(1<<i for i,m in enumerate(monos) if m[0]==m[-1])
        mixed=sum(1<<i for i,m in enumerate(monos) if m[0]>=n and m[0]!=m[-1])
        terms={}
        ds=[sum(1<<terms.setdefault(t,len(terms)) for t in g.diff(m)) for m in monos]
        full=list(kernel(ds))
        supports=tuple(map(needed,monos))+tuple(map(needed,terms))
        size=len(monos)
        allmask=(1<<size)-1
        for mask,mult in domain(supports).items():
            cols=mask&allmask
            kept=mask>>size
            if not cols:continue
            restricted=rank(x&cols for x in full)
            ker=cols.bit_count()-rank(ds[i]&kept for i in ones(cols))
            if restricted!=ker:
                J=next(J for J in range(1<<n) if sum(1<<i for i,a in enumerate(supports) if not a&~J)==mask)
                raise ValueError(g.name,q,w,J,restricted,ker,rank(x&cols for x in incoming))
            dim=ker-rank(x&cols for x in incoming)
            assert dim>=0
            if w!=g.zero and q<=2:
                predicted=1 if q==1 else (cols&squares).bit_count()+int(bool(cols&mixed) and w not in rootset)
                assert dim==predicted,(g.name,w,cols,dim,predicted)
                if q==2:
                    # Check the actual mixed sum and square classes, not only the dimensions.
                    claimed=[1<<i for i in ones(cols&squares)]
                    if w not in rootset and cols&mixed:
                        claimed.append(cols&mixed)
                    for a in claimed:
                        image=0
                        for i in ones(a):image^=ds[i]&kept
                        assert not image,(g.name,w,cols,a)
                    assert rank([x&cols for x in incoming]+claimed)==ker
                    assert len(claimed)==dim
            elif q==1:assert dim==0
            counts['spaces']+=mult
            if dim:counts['survivors']+=mult
            if w!=g.zero and dim==2:counts['double']+=mult
    return counts

def series():
    for t,ranks in [('A',range(1,9)),('B',range(2,9)),('C',range(2,9)),('D',range(4,9)),('E',(6,7,8)),('F',(4,)),('G',(2,))]:
        for n in ranks:
            name=t+str(n)
            yield Test(name)
            if t not in 'GF' and name!='E8':yield Test(name+'ad')
    for t in ['A3','A5','A7','D4','D5','D6','D8']:yield from middles(t)
    for t,u in [('A1','A1'),('A1','C3'),('C2','C3'),('A1','D4'),('B3','C3'),('B3','B4')]:
        yield Test(t+'*'+u,joined(t,u))
        yield from middles(t,u)

if __name__=='__main__':
    total=Counter()
    for g in series():
        counts=check(g,1)+check(g,2)
        counts.update(groups=1,parabolics=2**g.n)
        total+=counts
        print(g.name,dict(counts),flush=True)
    print('Restriction and nonzero weights passed.',dict(total))

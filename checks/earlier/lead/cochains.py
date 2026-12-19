"""Falsification of low-degree formula and restriction by actual F_2 matrices."""
from root_tests import add,sub,mul,neg,root_data,xor_rank,dot
from itertools import combinations,combinations_with_replacement,product
from collections import defaultdict
from functools import lru_cache
from math import comb
from fractions import Fraction

def dependencies(cols):
    piv={};ker=[]
    for i,bit in enumerate(cols):
        z=1<<i
        while bit:
            j=bit.bit_length()-1
            if j in piv:
                a,b=piv[j];bit^=a;z^=b
            else:
                piv[j]=bit,z;break
        else:ker.append(z)
    return ker

def mask(xs):return sum(1<<i for i in xs)
def test(f,n,adj):
    simples,B,ell=root_data(f,n);zero=(0,)*n
    def gram(x):return tuple(dot(row,x) for row in B)
    def weight(x):return tuple(a//b for a,b in zip(gram(x),ell))
    def coroot(x):return tuple(2*a*b//dot(x,gram(x)) for a,b in zip(x,ell))
    queue=list(simples);roots=set(queue)
    while queue:
        a=queue.pop()
        for i,v in enumerate(weight(a)):
            b=sub(a,mul(v,simples[i]))
            if b not in roots:queue.append(b);roots.add(b)
    if adj:
        return test_datum(f+str(n)+' ad',n,n,roots,lambda a:a,lambda a:tuple(2*z//dot(a,gram(a)) for z in gram(a)))
    return test_datum(f+str(n)+' sc',n,n,roots,weight,coroot)

def differential(n,roots,weight,coroot):
    zero=(0,)*n
    xs=[zero]*n+sorted(roots)
    N=len(xs);ix={v:i for i,v in enumerate(xs) if i>=n}
    weights=list(map(weight,xs))
    d=[set() for _ in xs]
    for i in range(n):d[i].add((i,i))
    for a,i in ix.items():
        for j,z in enumerate(weights[i]):
            if z%2:d[i].add((j,i))
    for (a,i),(b,j) in combinations(ix.items(),2):
        c=add(a,b)
        if c==zero:
            v=coroot(a)
            for h,z in enumerate(v):
                if z%2:d[h].add((i,j))
        if c in roots:
            z=b;k=0
            while sub(z,a) in roots:k+=1;z=sub(z,a)
            if k%2==0:d[ix[c]].add((i,j))
    def boundary(m):
        v=set()
        for i,g in enumerate(m):
            if m.count(g)%2==0 or g in m[:i]:continue
            for pair in d[g]:
                z=tuple(sorted(m[:i]+m[i+1:]+pair))
                v.symmetric_difference_update([z])
        return v
    for g in range(N):
        z=set()
        for pair in d[g]:z.symmetric_difference_update(boundary(pair))
        assert not z
    return xs,weights,d,boundary

def test_datum(label,n,semirank,roots,weight,coroot):
    zero=(0,)*n
    xs,weights,d,boundary=differential(n,roots,weight,coroot)
    N=len(xs)
    def nonlevi(x):return mask(i for i,a in enumerate(x) if a<0)
    needs=[nonlevi(a) for a in xs]
    pairs=defaultdict(list); vecs=defaultdict(list)
    for g,w in enumerate(weights):
        if n<=3 or not any(t%2 for t in w):vecs[w].append((g,))
    for i,j in combinations_with_replacement(range(N),2):
        w=add(weights[i],weights[j])
        if n<=3 or not any(t%2 for t in w):pairs[w].append((i,j))
    # For each weight, work in the full cochain space, projecting separately
    # to each parabolic. Restriction commutes with the computed derivative.
    counts=[0,0,0,0];parabolics=range(1<<semirank)
    for deg,byweight in enumerate((vecs,pairs),1):
        for w,ms in byweight.items():
            n2=[nonlevi(zero) for _ in ms]
            for j,m in enumerate(ms):
                for i in m:n2[j]|=needs[i]
            rows={}; row_need=[]
            out=[]
            for m in ms:
                b=boundary(m)
                for t in b:
                    if t not in rows:
                        rows[t]=len(rows)
                        v=0
                        for i in t:v|=needs[i]
                        row_need.append(v)
                out.append(mask(rows[t] for t in b))
            positions={m:i for i,m in enumerate(ms)}
            incoming=[mask(positions[y] for y in d[v[0]]) for v in vecs[w]] if deg==2 else []
            global_ker=dependencies(out)
            assert all(m.bit_length()<=len(ms) for m in incoming+global_ker)
            basis=[]
            if deg==2 and w!=zero and not any(t%2 for t in w):
                sq=mask(i for i,(a,b) in enumerate(ms) if a==b)
                mix=mask(i for i,(a,b) in enumerate(ms) if a!=b and a>=n)
                if sq:basis.append(sq)
                if w not in weights and mix:basis.append(mix)
            cache={}
            for J in parabolics:
                allowed=mask(i for i,h in enumerate(n2) if (h&~J)==0)
                if not allowed:continue
                active=mask(i for i,h in enumerate(row_need) if (h&~J)==0)
                key=allowed,active
                if key not in cache:
                    cols=[(b&active) for i,b in enumerate(out) if allowed>>i&1]
                    nullity=len(cols)-xor_rank(cols)
                    im=xor_rank(x&allowed for x in incoming)
                    assert xor_rank(x&allowed for x in global_ker)==nullity,('restriction',label,w,J,deg)
                    if any(t%2 for t in w):assert nullity==im
                    if deg==2 and w!=zero and not any(t%2 for t in w):
                        assert im==0
                        assert xor_rank(x&allowed for x in basis)==nullity,('basis',label,w,J)
                        for x in basis:
                            z=0
                            for i,c in enumerate(out):
                                if (x&allowed)>>i&1:z^=c&active
                            assert z==0
                    cache[key]=nullity-im
                counts[0]+=1
                if J==(1<<semirank)-1: counts[deg]+=cache[key]
                if w!=zero and deg==2 and cache[key]>1: counts[3]+=1
    print(label,2**semirank,'parabolics, blocks,H1,H2,multiple-nonzero',*counts)
    return (1<<semirank, counts[0])

if __name__=='__main__':
    cases=[('A',1),('A',2),('A',3),('A',4),('A',5),('B',2),('B',3),('B',4),('B',5),('C',2),('C',3),('C',4),('C',5),('D',4),('D',5),('D',6),('F',4),('G',2),('E',6),('E',7),('E',8)]
    results=[test(f,n,a) for f,n in cases for a in range(2 if f+str(n) not in ('G2','F4','E8') else 1)]
    print('TOTAL',len(results),*map(sum,zip(*results)))

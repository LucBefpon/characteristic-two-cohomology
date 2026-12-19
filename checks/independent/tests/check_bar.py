"""Bar comparison for the first-kernel Hopf algebras in §§1,4,7.
The bar columns use the group law, not a Lie PBW rewriting routine.
Lie columns use the tangent matrix square. Work over F2.
"""
from itertools import product,combinations_with_replacement
from math import prod
import json
def xor(terms):
    t=set()
    for z in terms:t.symmetric_difference_update(z)
    return frozenset(t)
def parity(terms):
    t=set()
    for z in terms:t.symmetric_difference_update([z])
    return frozenset(t)
def bits(n):
    while n:
        j=n&-n
        yield j.bit_length()-1
        n-=j
one=frozenset([0]);zero=frozenset()
def mul(a,b):
    return parity(x|y for x in a for y in b if not x&y)
def many(xs):
    v=one
    for x in xs:v=mul(v,x)
    return v
def multiply(A,B):return [[xor(mul(a,b) for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def entries(name,V):
    if name=='Gm':return [[one^V[0]]]
    if name=='Ga':return [[one,V[0]],[zero,one]]
    if name=='Borel':
        h,u=V
        return [[one^h,u],[zero,one^h]]
    if name=='SL2':
        h,u,v=V
        return [[one^h,u],[v,mul(one^h,one^mul(u,v))]]
    if name=='GL2':
        h,u,v,l=V
        return [[one^h,u],[v,one^l]]
    if name=='PGL2':
        h,u,v=V
        return [[one,u],[v,one^h]]
    if name=='Heisenberg':
        u,v,w=V
        return [[one,u,w],[zero,one,v],[zero,zero,one]]
    raise ValueError(name)
def pick(name,A):
    if name=='Gm':return [A[0][0]^one]
    if name=='Ga':return [A[0][1]]
    if name=='PGL2':
        # normalized section on the infinitesimal group, a_11^2 = 1
        return [mul(A[1][1],A[0][0])^one,mul(A[0][1],A[0][0]),mul(A[1][0],A[0][0])]
    if name=='Heisenberg':return [A[0][1],A[1][2],A[0][2]]
    return [A[0][0]^one,A[0][1],A[1][0],A[1][1]^one][:{'Borel':2,'SL2':3,'GL2':4}[name]]
def lie(name,V):
    A=entries(name,V)
    X=[[frozenset(x for x in a if x.bit_count()==1) for a in r] for r in A]
    Y=[[parity(tuple(sorted((a,b))) for f,g in zip(r,c) for a in f for b in g) for c in zip(*X)] for r in X]
    if name=='PGL2':return [Y[0][0]^Y[1][1],Y[0][1],Y[1][0]]
    if name=='Gm':return [Y[0][0]]
    if name=='Ga':return [Y[0][1]]
    if name=='Heisenberg':return [Y[0][1],Y[1][2],Y[0][2]]
    return [Y[0][0],Y[0][1],Y[1][0],Y[1][1]][:len(V)]
def model(name,n):
    if name=='abelian-nil':
        # u = k[e]/(e^4) and f=e^2. Input masks index e,f,ef.
        d={i:frozenset((j,i-j) for j in range(1,i)) for i in range(1,4)}
        return d,{1:zero,2:frozenset([(1,1)])}
    def vars(off):return [frozenset([1<<(i+off)]) for i in range(n)]
    V=vars(0)
    assert pick(name,entries(name,V))==V
    D=pick(name,multiply(entries(name,V),entries(name,vars(n))))
    assert all(0 not in s for s in D)
    coproduct={}
    for i in range(1,1<<n):
        w=many(D[j] for j in bits(i))
        assert i in w and i<<n in w
        coproduct[i]=frozenset((x% (1<<n),x>>n) for x in w if x!=i and x!=i<<n)
        assert all(x and y for x,y in coproduct[i])
    return coproduct,{1<<i:d for i,d in enumerate(lie(name,V))}
def dbar(m,d):return parity(m[:i]+v+m[i+1:] for i,u in enumerate(m) for v in d[u])
def sym(m):return tuple(sorted(m)) if all(u.bit_count()==1 for u in m) else None
def dsym(m,d):return parity(tuple(sorted(m[:i]+v+m[i+1:])) for i,u in enumerate(m) for v in d[u])
def pack(words,codes):return sum(1<<codes[w] for w in words)
def im_kernel(cols):
    pivots={};kernel=[]
    for i,x in enumerate(cols):
        v=1<<i
        while x:
            j=x.bit_length()
            if j not in pivots:
                pivots[j]=(x,v);break
            y,w=pivots[j];x^=y;v^=w
        else:kernel.append(v)
    return [p[0] for p in pivots.values()],kernel
def complement(images,cycles):
    p={};out=[]
    for is_cyc,ls in enumerate((images,cycles)):
        for c in ls:
            x=c
            while x:
                k=x.bit_length()
                if k not in p:
                    p[k]=x
                    if is_cyc:out.append(c)
                    break
                x^=p[k]
    return out
def apply(v,cols):
    y=0
    for i in bits(v):y^=cols[i]
    return y
def cup(a,b,stride):return sum(b<<(stride*i) for i in bits(a))
def run(name,n,qmax):
    cd,ld=model(name,n)
    orders=[]
    for q in range(qmax+2):
        B=list(product(cd,repeat=q));Q=list(combinations_with_replacement(ld,q))
        orders.append((B,{m:i for i,m in enumerate(B)},Q,{m:i for i,m in enumerate(Q)}))
    out=[];bprev=qprev=[];data=[];products=0
    for q in range(qmax+1):
        B,bc,Q,qc=orders[q]
        _,bt,_,qt=orders[q+1]
        d1=[];d2=[];projection=[]
        for m in B:
            data1=dbar(m,cd)
            d1.append(pack(data1,bt))
            val=sym(m)
            projection.append(0 if val is None else 1<<qc[val])
            assert parity(t for v in data1 if (t:=sym(v)) is not None)==(dsym(val,ld) if val is not None else zero)
        d2=[pack(dsym(m,ld),qt) for m in Q]
        assert all(apply(x,d1)==0 for x in bprev) and all(apply(x,d2)==0 for x in qprev)
        bi,bk=im_kernel(d1);qi,qk=im_kernel(d2)
        bases=complement(bprev,bk)
        assert len(bases)==len(bk)-len(bprev)==len(qk)-len(qprev)
        image=[apply(x,projection) for x in bases]
        assert all(apply(x,d2)==0 for x in image)
        assert len(complement(qprev,image))==len(bases)
        out.append([q,len(B),len(bi),len(Q),len(qi),len(bases)])
        data.append((bases,image,projection,bprev,d1))
        bprev,qprev=bi,qi
    for q in range(qmax+1):
        for j in range(q+1):
            k=q-j
            for x,u in zip(data[j][0],data[j][1]):
                for y,v in zip(data[k][0],data[k][1]):
                    xy=cup(x,y,len(orders[k][0]))
                    assert not apply(xy,data[q][4])
                    poly=parity(tuple(sorted(orders[j][2][a]+orders[k][2][b])) for a in bits(u) for b in bits(v))
                    assert apply(xy,data[q][2])==pack(poly,orders[q][3])
                    products+=1
    dims=[x[-1] for x in out]
    if name=='SL2':assert dims==[q+1 for q in range(qmax+1)]
    if name in ('GL2','PGL2'):assert dims==[0 if q%2 else q+1 for q in range(qmax+1)]
    if name=='Gm':assert dims==[1]+[0]*qmax
    if name in ('Ga','abelian-nil'):assert dims==[1]*(qmax+1)
    if name=='abelian-nil':
        e=data[1][0][0]
        assert complement(data[2][3],[cup(e,e,len(orders[1][0]))])==[]
    return dict(group=name,ranks=out,products=products),(orders,data,cd,n)
def pullback(source,target,gens):
    # Given a group map source -> target, pull actual bar cochains backwards.
    A,I,d,n=source
    B,J,e,m=target
    col={u:many(gens[i] for i in bits(u)) for u in e}
    for u in e:
        assert 0 not in col[u]
        assert xor(d[v] for v in col[u])==parity((r,s) for b,c in e[u] for r in col[b] for s in col[c])
    ranks=[]
    for q in range(min(len(I),len(J))):
        images=[]
        for y in J[q][0]:
            supp=parity(t for j in bits(y) for t in product(*(col[u] for u in B[q][0][j])))
            x=pack(supp,A[q][1])
            assert not apply(x,I[q][4]);images.append(x)
        ranks.append(len(complement(I[q][3],images)))
    return ranks
if __name__=='__main__':
    records=[];groups={}
    for spec in [('Gm',1,10),('Ga',1,10),('abelian-nil',2,7),('Borel',2,7),
                 ('SL2',3,4),('PGL2',3,4),('GL2',4,3),('Heisenberg',3,4)]:
        r,tmp=run(*spec)
        records.append(r);groups[spec[0]]=tmp
        print(r,flush=True)
    def vv(n):return [frozenset([1<<j]) for j in range(n)]
    maps={}
    for X,Y in [('SL2','PGL2'),('SL2','GL2'),('GL2','PGL2'),('Borel','SL2'),('Ga','SL2'),('Gm','SL2')]:
        n=groups[X][-1]
        if X=='Gm':
            a=one^vv(1)[0]
            G=[[a,zero],[zero,a]]
        else:G=entries(X,vv(n))
        ranks=pullback(groups[X],groups[Y],pick(Y,G))
        if Y=='PGL2' or Y=='GL2':assert ranks==[0 if q%2 else q+1 for q in range(len(ranks))]
        if X in ('Borel','Ga'):assert ranks==[1]*len(ranks)
        if X=='Gm':assert ranks==[1]+[0]*(len(ranks)-1)
        maps[X+'->'+Y]=ranks
    print(maps)
    print('Totals',sum(len(r['ranks']) for r in records),sum(x[1] for r in records for x in r['ranks']),
          sum(r['products'] for r in records),sum(map(len,maps.values())))
    with open('bar-checks.json','w') as f:json.dump(dict(cochains=records,pullbacks=maps),f,indent=1)

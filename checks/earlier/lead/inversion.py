"""Finite tests of the inversion complex, restriction and intrinsic order.
All polynomials and jets are formal in characteristic two.
"""
from itertools import combinations_with_replacement as powers, permutations
from functools import lru_cache,reduce
from operator import xor
from collections import Counter
from math import comb
from evaluation import matrix_data

BITS=6
def unit(i):return 1<<(i*BITS)
def prod(a,b):
    z=set()
    for x in a:
        for y in b:
            u=x+y
            if u in z:z.remove(u)
            else:z.add(u)
    return frozenset(z)
def summands(gen):return reduce(xor,gen,frozenset())
def multiply(gen):return reduce(prod,gen,frozenset([0]))
def insert(table,row):
    while row:
        j=max(row)
        if j not in table:table[j]=row;return True
        row^=table[j]
    return False

def stage(group,n,l):
    # Use determinant=1 to compute actual dependence. Balanced functions on GL
    # and projective functions pull back injectively because every geometric
    # invertible matrix is a scalar times a special linear matrix.
    assert (n-1)*l<1<<BITS
    r=range(n)
    def minor(rows,cols):return frozenset(sum(unit(n*i+j) for i,j in zip(rows,p)) for p in permutations(cols))
    deleted=[tuple(j for j in r if j!=i) for i in r]
    det=minor(r,r)
    diag=sum(unit((n+1)*i) for i in r)
    rest=det^{0,diag}
    # For the single relation det+1 take a monomial order preferring diagonal degree.
    @lru_cache(40000)
    def reduce_term(a):
        if any((a>>(BITS*(n+1)*i))%64==0 for i in r):return frozenset([a])
        return summands(reduce_term(a-diag+t) for t in rest)
    def normalize(p):return summands(reduce_term(a) for a in p)
    X=[frozenset([unit(i)]) for i in range(n*n)]
    Y=[minor(deleted[j],deleted[i]) for i in r for j in r]
    @lru_cache(20000)
    def mono(word):
        a,b=word
        if a:return normalize(prod(mono((a[1:],b)),X[a[0]]))
        if b:return normalize(prod(mono(((),b[1:])),Y[b[0]]))
        return frozenset([0])
    def words():
        for k in range(l+1):
            for i in range(k+1):
                j=k-i
                if group=='GL' and i!=j:continue
                if group=='PGL' and (i-j)%n:continue
                for a in powers(range(n*n),i):
                    for b in powers(range(n*n),j):yield (a,b)
    full={};tr={};ker=[]
    for w in words():
        val=mono(w)
        if not insert(full,val):continue
        c=frozenset([w]);t=val^mono(w[::-1])
        while t:
            j=max(t)
            if j not in tr:tr[j]=(t,c);break
            v,d=tr[j];c^=d;t^=v
        else:ker.append((c,summands(mono(a) for a in c)))
    image={i:v for i,(v,c) in tr.items()}
    quotient=[c for c,h in ker if insert(image,h)]
    assert len(full)==2*len(tr)+len(quotient)
    mono.cache_clear();reduce_term.cache_clear()
    return len(full),len(tr),quotient

def test(group,n,l,expected):
    count,transfers,basis=stage(group,n,l)
    # Store total degree in a higher digit to order the monomials by vanishing.
    block=unit(n*n+1)
    assert 3*l<1<<BITS
    one=frozenset([0])
    def delta(i):return one if i%(n+1)==0 else frozenset()
    # In the homogeneous chart Y is constant for cone dilation and B has degree 1.
    _,graph=matrix_data('GL',n)
    def expand(a):
        return sum(((a>>(5*j))%32)*unit(j) for j in range(n*n))
    fixed=[delta(i)^frozenset(block+expand(u) for u in p) for i,p in enumerate(graph)]
    def ev(c):
        # All transfers restrict to zero, since each generator and its inverse coincide.
        return summands(multiply(fixed[j] for j in a+b) for a,b in c)
    pivot={}
    for c in basis:
        v=ev(c)
        while v:
            i=min(v)
            if i not in pivot:pivot[i]=v,c;break
            u,d=pivot[i];v^=u;c^=d
        else:raise AssertionError(('kernel on finite span',group,n,l))
    degrees=Counter(i//block for i in pivot)
    actual=[degrees[q] for q in range(l+1)]
    assert actual==expected[:l+1],(group,n,l,actual,expected)
    # The chart I+Z in GL is smooth over PGL, and normalizing its last
    # column gives a retraction to SL. Include the full differential leaving
    # degree l by taking jets through degree l+1.
    cap=l+2
    def times(f,g):
        return frozenset(u for u in prod(f,g) if u<block*cap)
    def mult(xs):return reduce(times,xs,one)
    def inv(f):
        assert 0 in f
        a=b=one
        for _ in range(1,cap):
            a=times(a,f^one);b=b^a
        assert times(b,f)==one
        return b
    r=range(n);indices=range(n*n)
    z=[frozenset([unit(i)+block]) for i in indices]
    mat=[delta(i)^z[i] for i in indices]
    det=summands(mult(mat[n*i+j] for i,j in enumerate(p)) for p in permutations(r))
    idet=inv(det)
    inverse=[delta(i) for i in indices]
    for h in range(cap-1):
        inverse=[delta(i*n+j)^summands(times(z[i*n+k],inverse[k*n+j]) for k in r) for i in r for j in r]
    if group=='SL':
        mat=[times(idet,x) if i%n==n-1 else x for i,x in enumerate(mat)]
        inverse=[times(det,x) if i//n==n-1 else x for i,x in enumerate(inverse)]
    for i in r:
        for j in r:
            assert summands(times(mat[n*i+k],inverse[n*k+j]) for k in r)==delta(n*i+j)
    def jet(w):
        a,b=w
        v=mult([mat[j] for j in a]+[inverse[j] for j in b])
        if group=='PGL':
            h=(len(a)-len(b))//n
            v=times(v,mult([idet if h>=0 else det]*abs(h)))
        return v
    # Local parameters for each group and their inverted images.
    if group=='PGL':
        def chart(m):
            q=inv(m[-1]);return [times(q,x)^delta(i) for i,x in enumerate(m[:-1])]
    else:
        def chart(m):
            return [x^delta(i) for i,x in enumerate(m) if group=='GL' or i<n*n-1]
    p,ip=chart(mat),chart(inverse)
    tjets={}
    def reducejet(v):
        while v:
            i=min(v)
            if i not in tjets:return v
            v^=tjets[i]
        return v
    initial=Counter()
    for q in range(1,cap-1):
        # In an input of degree q each factor has order >= 1.
        # Truncating each of them before composing reduces the computation.
        cut=block*(cap+1-q)
        ps=[[frozenset(v for v in col if v<cut) for col in row] for row in (p,ip)]
        symbols={}
        for m in powers(range(len(p)),q):
            v=summands(mult(row[i] for i in m) for row in ps)
            assert not v or min(v)//block>q
            insert(symbols,frozenset(i for i in v if i//block==q+1))
            v=reducejet(v)
            if v:tjets[min(v)]=v
        initial[q+1]=len(symbols)
    # This compares the whole image after cancelling leading parts with
    # the span of the immediate (degree q+1) images alone.
    orders=Counter(i//block for i in tjets)
    assert all(initial[k]==orders[k] for k in range(cap))
    assert [comb(len(p)+q-1,q)-initial[q]-initial[q+1] for q in range(l+1)]==actual
    corrected=0
    for i,(v,c) in pivot.items():
        order=i//block
        if not order:continue
        t=summands(jet(w) for w in c)
        if t and min(t)//block<order:corrected+=1
        rem=reducejet(t)
        assert not rem or min(rem)//block>=order,(group,n,l,order,min(rem)//block)
    print(group+str(n),'length',l,'function span',count,'transfers',transfers,'Tate',len(basis),
          'orders',actual,'jet transfer ranks',[initial[q] for q in range(2,cap)],'adjustments',corrected,flush=True)
    return count,transfers,len(basis),len(tjets),corrected
if __name__=='__main__':
    tests=[]
    for n,l,sl,gl in [(2,8,list(range(1,10)),[1,0,3,0,5,0,7,0,9]),
                      (3,5,[1,0,8,0,27,0],[1,0,8,0,27,0]),
                      (4,4,[1,0,21,0,168],[1,0,15,0,104])]:
        for g in ('SL','GL','PGL'):
            tests.append(test(g,n,l,sl if g=='SL' else gl))
    print('TOTAL',len(tests),*map(sum,zip(*tests)))

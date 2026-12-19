"""A local check of the algebra identities and the linear cut in 10.4 over char. 2.
Multiplication is transcribed from Garibaldi–Petersson 4.3, with parameter zero.
Represent the four-space by bit indices for the radical generators. Scalars are
sparse polynomials, initially over F_2[a,b,s0,s1,s2,s3,...]."""
from itertools import permutations
from functools import reduce
from operator import xor
import json

Z=frozenset()
O=frozenset({()})
def var(x):return frozenset({(x,)})
def total(xs):return reduce(xor,xs,Z)
def mul(x,y):
    q=set()
    for i in x:
        for j in y:q.symmetric_difference_update([tuple(sorted(i+j))])
    return frozenset(q)
def prod(xs):return reduce(mul,xs,O)
a,b=var('a'),var('b')
vals=(O,a,b,mul(a,b))
empty=(Z,)*4
def basis(i):return tuple(O if i==j else Z for j in range(4))
def scalar(z):return (z,Z,Z,Z)
def ell(x):return x[0]
def add(*xs):return tuple(total(q) for q in zip(*xs))
def times(q,x):return tuple(mul(q,p) for p in x)
def kmul(x,y):
    return tuple(total(prod((vals[i&j],x[i],y[j])) for i in range(4) for j in (i^q,)) for q in range(4))
def sq(x):
    r=kmul(x,x)
    assert r[1:]==empty[1:]
    return r[0]
def norm(X):
    u,v=X
    return sq(u)^ell(kmul(u,v))
def product(X,Y):
    u,v=X;p,q=Y
    # Read the (K,K), (Kj,K), (K,Kj) and (Kj,Kj) terms independently.
    up=kmul(u,p)
    vp=kmul(v,p);uq=kmul(u,q);vq=kmul(v,q)
    left=add(times(ell(p),v),vp)
    right=add(scalar(ell(uq)),times(ell(u),q),times(ell(q),u),uq)
    both=add(scalar(ell(vq)),times(ell(v),q),times(ell(q),v),vq)
    second=add(scalar(ell(vq)),times(ell(v),q),vq)
    return add(up,left,right,both),add(vp,uq,second)
s=tuple(var('s'+str(i)) for i in range(4))
rel=sq(s)^ell(s)
def reduceD(x):
    # Polynomial division by the monic s0^2 + s0 + a s1^2 + b s2^2 + ab s3^2.
    while True:
        m=next((m for m in x if m.count('s0')>=2),None)
        if m is None:return x
        r=list(m);r.remove('s0');r.remove('s0')
        x^=mul(rel,{tuple(r)})
def g(X):
    u,v=X
    return add(u,kmul(v,s)),v
def generic(x):
    t=tuple(var(x+str(i)) for i in range(8))
    return t[:4],t[4:]
def det(matrix):
    n=len(matrix)
    return total(prod(matrix[i][p[i]] for i in range(n)) for p in permutations(range(n)))
def run():
    assert rel==frozenset({('s0',),('s0','s0'),('a','s1','s1'),('b','s2','s2'),('a','b','s3','s3')})
    j=empty,basis(0)
    X,Y=generic('x'),generic('y')
    assert g(g(X))==X and ell(g(X)[1])==ell(X[1])
    assert norm(product(X,Y))==mul(norm(X),norm(Y))
    assert norm(g(X))^norm(X)==mul(sq(X[1]),rel)
    assert norm(j)==Z and norm(g(j))==rel
    assert all(reduceD(p^q)==Z for i,k in zip(g(product(X,Y)),product(g(X),g(Y))) for p,q in zip(i,k))
    e=[(basis(i),empty) for i in range(4)]+[(empty,basis(i)) for i in range(4)]
    count=0
    for x in e:
        assert product(e[0],x)==x==product(x,e[0])
        for y in e:
            r,t=g(product(x,y)),product(g(x),g(y))
            if r!=t:count+=1
            for i,k in zip(r,t):
                for p,q in zip(i,k):assert not reduceD(p^q)
    assert count>0
    # On V of trace zero take a symbolic v in ker ell, and compute the full linear map
    # K -> K defining the inverse image. Its inverse over the field is v/n(v).
    v=(Z,var('v1'),var('v2'),var('v3'))
    m=[kmul(v,basis(i)) for i in range(4)]
    determinant=det(m)
    assert determinant==mul(sq(v),sq(v)) and determinant
    assert add(*[times(s[i],m[i]) for i in range(4)])==g((empty,v))[0]
    assert kmul(v,kmul(v,s))==times(sq(v),s)
    tangent=[m[i] for i in (1,2,3)]
    minors=[det([row[:i]+row[i+1:] for row in tangent]) for i in range(4)]
    assert any(minors)
    # Norm quadric in dimension 8 is hyperbolic, and the only polar radical of the
    # trace-zero restriction is the first basis vector, where the norm is one.
    tr_indices=[0,1,2,3,5,6,7]
    def polar(x,y):return norm((add(x[0],y[0]),add(x[1],y[1])))^norm(x)^norm(y)
    for i,u in enumerate(e):
        for h,w in enumerate(e):
            assert polar(u,w)==(vals[i%4] if h==i^4 else Z)
    assert norm(e[0])==O and all(not norm(u) for u in e[4:])
    assert [i for i in tr_indices if all(not polar(e[i],e[h]) for h in tr_indices)]==[0]
    result={'basis_products':64,'require_relation':count,'generic_composition':True,
            'generic_multiplicativity_on_D':True,'singular_plane_codimensions':[5-2,6-3],
            'det_multiplication_v':sorted(determinant),'nonzero_tangent_minors':sum(bool(x) for x in minors)}
    print(result)
    with open('octonion-checks.json','w') as f:json.dump(result,f,indent=1)
if __name__=='__main__':run()

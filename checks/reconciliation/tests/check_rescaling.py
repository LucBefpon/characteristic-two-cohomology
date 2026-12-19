"""Exact rank-one checks on the gauge of 4.3 and the evaluation arrows in 9.4.
Characteristic two. The coefficient variables below are indeterminates, not binary values.
Run with python3 -B. Only reads the frozen first-pass computational helpers.
"""
import sys
sys.dont_write_bytecode=True
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'independent'/'tests'))
from check_slices import pprod as mul,pder,psum
from root_data import binary_rank
from itertools import combinations
import json

one={()}
zero=set()
def sq(x):return mul(x,x)
def prod(*fs):
    y=one
    for f in fs:y=mul(y,f)
    return y
def matmul(a,b):
    return [psum(mul(a[2*i+k],b[2*k+j]) for k in range(2)) for i in range(2) for j in range(2)]
def J(rows,n):
    return binary_rank([sum(1<<i for i in range(n) if (i,) in f) for f in rows])
def mono(i):return {(i,)}
def test(case,with_torus):
    # Variables u,q are pair coordinates with partners v,p. b is a zero-square coordinate.
    letters=list({'SL':'uvb','PGL':'uvb','GL':'uvqp'}[case])+list('z'*int(with_torus))
    n=len(letters)
    def x(l):return mono(letters.index(l)) if l in letters else zero
    u,v,b,q,p,z=(x(l) for l in 'uvbqpz')
    df=[{'u':v,'q':p,'z':sq(z)}.get(l,zero) for l in letters]
    def d(f):return pder(f,df)
    assert all(not d(f) for f in df)
    if case=='SL':
        g=[one,u,zero,one]
        s=[zero,zero,one^b,zero]
    elif case=='PGL':
        g=[one^u,zero,zero,one]
        s=[zero,b,one,zero]
    else:
        g=[one^q,u,zero,one]
        s=[zero,zero,one,zero]
    T=mul(g[0],g[3])^mul(g[1],g[2])
    adj=[g[3],g[1],g[2],g[0]]
    numerator=matmul([a^d(c) for a,c in zip(matmul(g,s),g)],adj)
    assert matmul(g,adj)==[T,zero,zero,T]
    partners={i for i,l in enumerate(letters) if l in 'vp'}
    toral={i for i,l in enumerate(letters) if l=='z'}
    paired={i for i,l in enumerate(letters) if l in 'uq'}
    # Zero scheme puts v=p=z^2=0. Cohomology puts v=p=z=0 on cycles.
    def zero_scheme(f):return {m for m in f if not partners.intersection(m) and sum(i in toral for i in m)<2}
    def reduce(f):return {m for m in f if not (partners|toral).intersection(m)}
    def project(f):
        assert not d(f)
        h=reduce(f)
        assert all(m.count(i)%2==0 for m in h for i in paired)
        return {tuple(sorted(j for j in range(n) for _ in range(m.count(j)//(1+(j in paired))))) for m in h}
    # Multiplying a denominator by a noncycle is allowed, even with v,p,z dependence.
    extra=[one]+[one^mono(i) for i in range(n)]
    extra+=[one^mul(mono(i),mono(j)) for i,j in combinations(range(n),2)]
    extra+=[one^u^b^z^mul(u,v)^mul(q,p)]
    checked=0
    noncycle=0
    killed=0
    for r in extra:
        f=mul(r,T)
        assert () in f
        f2=sq(f)
        noncycle+=bool(d(f))
        assert not d(f2)
        dprime=lambda a:mul(f2,d(a))
        assert all(not dprime(dprime(mono(i))) for i in range(n))
        # Y' = (T r)^2 (g s + d g) adj(g) / T.
        Y=[prod(T,sq(r),a) for a in numerator]
        Z=mul(f2,z)
        assert dprime(Z)==sq(Z)
        assert not zero_scheme(sq(Z)) and bool(zero_scheme(Z))==with_torus
        if case=='PGL':
            Y[0]^=Y[3]
            Y[3]=zero
        out=matmul(Y,Y)
        if case=='PGL':
            out[0]^=out[3]
            out[3]=zero
        assert [dprime(y) for y in Y]==out
        assert all(not zero_scheme(a) for a in out)
        assert J(Y+[Z],n)==n
        a,x1,x2,e=Y
        if case=='SL':assert a==e
        if checked==0:
            if case=='SL':assert Y==[mul(u,one^b),mul(sq(u),one^b)^v,one^b,mul(u,one^b)]
            if case=='PGL':assert Y==[mul(v,T),prod(T,T,T,b),T,zero]
            if case=='GL':assert Y==[mul(T,u^p),prod(T,sq(u))^prod(sq(T),v)^prod(T,u,p),T,mul(T,u)]
        # Target cycle generators, including the veronese middle product.
        cyc=[x1,x2] if case=='SL' else [sq(x1),mul(x1,x2),sq(x2)]
        vals=[project(y) for y in cyc]
        if case!='SL':assert mul(vals[0],vals[2])==sq(vals[1])
        # Reinsert the squares on paired coordinates only, compare with evaluation.
        for y,h in zip(cyc,vals):
            restored={tuple(sorted(m+tuple(i for i in m if i in paired))) for m in h}
            assert restored==reduce(y)
        if checked==0:
            if case=='SL':assert vals==[mul(u,one^b),one^b]
            if case=='PGL':
                U=one^u
                assert vals==[prod(U,U,U,sq(b)),prod(sq(U),b),U]
            if case=='GL':
                U=one^q
                assert vals==[mul(U,sq(u)),mul(U,u),U]
        assert J(vals,n)==2
        # Reduced variety tangents span exactly two directions.
        assert J([reduce(a) for a in Y],n)==2
        # On the zero scheme the independent central torus direction survives.
        assert J([zero_scheme(a) for a in Y+[Z]],n)==2+with_torus
        for vv in df:
            assert not project(mul(f2,vv))
            killed+=int(bool(vv))
        checked+=1
    return dict(cases=checked,noncycle_denominators=noncycle,rescaled_nonzero_boundaries=killed,
                squared_parameters=len(paired),unchanged_parameters=int(case!='GL'),
                ambient_rank=n,homology_rank=2,zero_scheme_rank=2+with_torus)
if __name__=='__main__':
    data={c+'2'+('+torus' if tor else ''):test(c,tor) for c in ['SL','PGL','GL'] for tor in [False,True]}
    print(json.dumps(data,sort_keys=True,indent=2))

"""Finite lattice falsification tests of the central, orbital, and parity criteria.
Build central quotients by half-lattice extensions, not by assuming the asserted index formulas.
Includes powers of two, diagonal subgroups, and factors mixed with a torus.
"""
from root_data import *
from functools import reduce
from operator import xor
import json

def unit(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
def pad(v,i,n):return (0,)*i+tuple(v)+(0,)*(n-i-len(v))
def pick(n,t):return tuple((t>>j)&1 for j in range(n))
def set_bits(mask):
    while mask:
        b=mask&-mask
        mask-=b
        yield b.bit_length()-1
def xsum(xs):return reduce(xor,xs,0)
def dependencies(cols):
    piv={}
    for i,z in enumerate(cols):
        y=1<<i
        while z:
            j=z.bit_length()-1
            if j not in piv:
                piv[j]=(z,y)
                break
            a,b=piv[j];z^=a;y^=b
        if z==0:yield y
def basis(cols):
    piv={}
    for z in cols:
        v=z
        for j,u in sorted(piv.items(),reverse=True):
            if v>>j&1:v^=u
        if v:
            j=v.bit_length()-1
            for k,u in list(piv.items()):
                if u>>j&1:piv[k]=u^v
            piv[j]=v
    return tuple(piv[j] for j in sorted(piv))
def orthogonal(cols,n):
    return tuple(dependencies([sum(((v>>j)&1)<<i for i,v in enumerate(cols)) for j in range(n)]))
def subspaces(indep):
    # Enumerate subspaces by adjoining one further direction. Deduplicate by binary RREF.
    spaces={()}
    for u in indep:
        old=set(spaces);coset={u}
        for b in indep:
            if b==u:break
            coset |= {x^b for x in coset}
        spaces.update(basis(s+(v,)) for s in old for v in coset)
    return sorted(spaces,key=lambda x:(len(x),x))
def saturate(vs):
    """Integral independent columns. Any mod-2 relation lets us pass to a larger lattice of index two."""
    vs=list(vs)
    while True:
        q=next(dependencies([bits(v) for v in vs]),None)
        if q is None:return tuple(vs)
        s=vsum(vs[i] for i in set_bits(q))
        assert all(not x%2 for x in s)
        vs[q.bit_length()-1]=tuple(z//2 for z in s)
def intersection(A,B):
    return binary_rank(A)+binary_rank(B)-binary_rank(A+B)
def half_change(n,space):
    # Lattice basis for Y enlarged by the indicated half-sums. The two functions convert
    # old integral coordinates to new coordinates on Y and X*(T).
    piv={z.bit_length()-1:pick(n,z) for z in space}
    def cy(u):
        v=list(u)
        for j,c in piv.items():
            v[j]=2*u[j]
            for i,x in enumerate(c):
                if j!=i and x:v[i]-=u[j]
        return tuple(v)
    def cx(u):
        w=list(u)
        for j,c in piv.items():
            t=dot(c,u)
            assert t%2==0
            w[j]=t//2
        return tuple(w)
    return cy,cx
@lru_cache(None)
def root_system(name):return Roots(name)
@lru_cache(None)
def testlabels(name):
    R=root_system(name)
    return [(tuple(R.pos.index(b) for b in K),p,len(J),tuple(i for i,e in enumerate(R.pos) if e in fixed)) for J,w,K,ims,fixed,omega in R.labels() if not omega for p in [(2*R.G-len(fixed))//2]]
def test_factor_list(names,tdim,powerdepth=0):
    Rs=[root_system(x) for x in names]
    simple=sum(R.n for R in Rs)
    n=simple+tdim
    sy=unit(n)
    rx=[];ry=[];sp=[];groups=[];allK=[]
    for R in Rs:
        k=len(rx)
        j=len(sp)
        rx.extend(pad(R.wt[a],j,n) for a in R.pos)
        ry.extend(pad(R.co[a],j,n) for a in R.pos)
        sp.extend(k+R.pos.index(a) for a in R.base)
        groups.append([(tuple(k+i for i in K),p,lenJ,tuple(k+i for i in fixed)) for K,p,lenJ,fixed in testlabels(R.label)])
        allK.extend(k+R.pos.index(b) for b in R.K)
    tuples=[tuple(i for Ks in choice for i in Ks[0]) for choice in product(*groups)]
    assert set(allK)==set(tuples[0]) and not tuples[-1]
    elementary=orthogonal([bits(rx[i]) for i in sp],n)
    models=0;orb=0;nonetale=0;ac_ok=all(R.label[0] in 'AC' or R.label=='B2' for R in Rs)
    statistics=defaultdict(int)
    def test(rx,ry,sy,space,depth=0):
        nonlocal models,orb,nonetale
        cy,cx=half_change(n,space)
        xx=[cx(v) for v in rx]
        yy=[cy(v) for v in ry]
        sy=[cy(v) for v in sy]
        assert all(dot(xx[i],yy[j])==dot(rx[i],ry[j]) for i in sp for j in sp)
        models+=1
        # Kernel on the whole torus and on the simply connected derived subgroup, determined
        # independently of the moving roots by the full isogeny matrix.
        ker=list(dependencies([bits(y) for y in sy]))
        kerStep=list(dependencies([bits(cy(v)) for v in unit(n)]))
        assert basis(kerStep)==basis(space)
        derived_kernel=simple-binary_rank([bits(sy[i]) for i in range(simple)])
        nonetale+=int(bool(derived_kernel))
        kfull=basis(bits(y) for y in yy)
        assert len(kfull)==simple-derived_kernel
        for K in tuples:
            orb+=1
            l=len(K)
            C=[bits(xx[i]) for i in K]
            A=[bits(yy[i]) for i in K]
            Csat=[bits(v) for v in saturate(xx[i] for i in K)]
            Asat=[bits(v) for v in saturate(yy[i] for i in K)]
            # For one reflection after the other act on each new torus basis vector,
            # separately on characters and cocharacters, over Z, and then reduce.
            wc=[];wy=[]
            for e in unit(n):
                x=y=e
                for i in K:
                    x=vsub(x,scale(dot(x,yy[i]),xx[i]))
                    y=vsub(y,scale(dot(y,xx[i]),yy[i]))
                wc.append(bits(vsub(e,x)))
                wy.append(bits(vsub(e,y)))
            a=binary_rank(wc)
            assert a==binary_rank(wy)==binary_rank(C)+binary_rank(A)-l
            fixed_plus=list(orthogonal(Csat,n))
            assert intersection(Asat,fixed_plus)==a and binary_rank(wy+Asat)==l
            assert binary_rank(fixed_plus+wy)==len(fixed_plus)
            # Integral action on the saturated character basis is -1, so its quotient by
            # (1-w)P has exponent two. Check the ranks using the two direct matrices.
            assert binary_rank(wc+Csat)==l
            assert binary_rank(A+Asat)==l
            for i in K:assert not any(dot(xx[i],pick(n,z))%2 for z in fixed_plus)
            # Tangent Lie kernel of each central step, intersected with the old moving
            # cocharacter space, must be represented by sums of the old coroot vectors.
            if kerStep:
                oldK,Z=[ry[i] for i in K],kerStep
                moved=[bits(v) for v in saturate(oldK)]
                assert intersection(Z,moved)==intersection(Z,[bits(v) for v in oldK])
                if set(K)==set(allK) and not tdim and depth==0:assert intersection(Z,moved)==len(Z)
            # Moving Levi isogeny kernel from the original simply connected factors.
            originalK=[]
            for i in K:
                offset=0;slot=0
                for R in Rs:
                    if slot<=i<slot+R.G:
                        originalK.append(pad(R.co[R.pos[i-slot]],offset,n));break
                    offset+=R.n;slot+=R.G
            origSat=saturate(originalK)
            negker=intersection(ker,[bits(y) for y in origSat])
            assert negker==l-binary_rank([bits(lin(v,sy)) for v in origSat])
            # No additive directions iff the moving system has independent coroots
            # on its simply connected lift and its covering kernel is étale.
            independent=binary_rank(A)==l
            assert independent==(binary_rank([bits(y) for y in originalK])==l and negker==0)
            if set(K)==set(allK):
                assert independent==(ac_ok and derived_kernel==0)
                assert (a==l)==(all(z.label[0]=='A' for z in Rs) and derived_kernel==0 and binary_rank([bits(xx[i]) for i in sp])==simple)
                if not tdim:assert negker==len(ker)
                statistics[str((derived_kernel,l-a,l-binary_rank(A),l-binary_rank(C)))]+=1
        if depth<powerdepth and space:
            cen=orthogonal([bits(xx[i]) for i in sp],n)
            for nextspace in subspaces(cen):
                if nextspace:test(xx,yy,sy,nextspace,depth+1)
    for space in subspaces(elementary):test(rx,ry,sy,space)
    return {'factors':names,'torus':tdim,'depth':powerdepth,'models':models,'nonetale':nonetale,'orbits':orb,'histogram':dict(statistics)}

if __name__=='__main__':
    cases=[([name],j,0) for name in labels() for j in (0,1)]
    cases += [([name],0,2) for name in ('A3','A7','D5','D7')]
    cases += [(list(names),t,0) for names in [('A1','A1'),('A1','A1','A1'),('A3','C2'),('A3','A1'),('B3','D4'),('A3','D4'),('C2','C2'),('A1','B3','C2'),('A2','E7'),('A1','E6'),('G2','C3'),('D4','D4')] for t in (0,1)]
    cases += [(['A1','A1','A1','A1'],1,0),(['A1','A1'],2,0),(['A3','A3'],0,1),(['A3','C2'],0,1),(['A1'],2,1),(['A3'],1,2)]
    records=[]
    for args in cases:
        z=test_factor_list(*args);records.append(z)
        print(z['factors'],z['torus'],z['depth'],z['models'],z['nonetale'],z['orbits'],flush=True)
    with open('quotient-checks.json','w') as fp:json.dump(records,fp,indent=1)
    print(len(records),'batches',sum(z['models'] for z in records),'isogeny chains',sum(z['nonetale'] for z in records),'with inseparable derived covering',sum(z['orbits'] for z in records),'open-label checks')

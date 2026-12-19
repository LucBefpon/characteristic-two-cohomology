"""Tests of Lemmas 5.1–5.2. Compute both sides of the slice equation over F2,
with indeterminate coefficients. Test the rational substitution over a ring with nilpotents.
"""
from root_data import *
from check_quotients import basis, dependencies, half_change, orthogonal, saturate, set_bits, subspaces, xsum
import json,random

def extend(L,W):
    L=list(L)
    for w in W:
        if binary_rank(L+[w])>len(L):L.append(w)
    return L
def section(cols):
    table={0:0}
    for j,x in enumerate(cols):
        if x not in table:
            table.update({a^x:c^(1<<j) for a,c in table.items()})
    return table
def pprod(a,b):
    # A tuple of variable numbers encodes a monomial, repetitions count.
    if not a or not b:return set()
    if a=={()}:return b.copy()
    if b=={()}:return a.copy()
    if a==b:return {tuple(sorted(m+m)) for m in a}
    z=set()
    for x in a:
        for y in b:z.symmetric_difference_update({tuple(sorted(x+y))})
    return z
def pder(f,df):
    s=set()
    for m in f:
        for i,x in enumerate(m):
            other=m[:i]+m[i+1:]
            if not other:s^=df[x]
            else:s^=pprod({other},df[x])
    return s
def psum(L):
    y=set()
    for f in L:y^=f
    return y
def slim(v):return {a:c for a,c in v.items() if c}
def put(v,mask,f):
    for j in set_bits(mask):v[j]^=f
def square(R,chi,h,vec):
    T={k:f for k,f in vec.items() if type(k)==int and f}
    E={k:f for k,f in vec.items() if type(k)==tuple and f}
    out=defaultdict(set)
    for k,c in T.items():out[k]^=pprod(c,c)
    for a,x in E.items():out[a]^=pprod(x,psum(c for k,c in T.items() if chi[a][k]&1))
    for (a,x),(b,y) in combinations(E.items(),2):
        if (a,b) in R._brackets:out[R._brackets[a,b]]^=pprod(x,y)
        elif a==opp(b):put(out,bits(h[a]),pprod(x,y))
    return slim(out)
def lift_torus(y,span,n):
    sec=section(span)
    coords=[set() for a in span]
    for m in set().union(*(y.get(j,set()) for j in range(n))):
        t=sum(1<<j for j in range(n) if m in y.get(j,set()))
        assert t in sec
        for j in set_bits(sec[t]):coords[j].add(m)
    return coords
def endvars(cols,newvar,n):
    f=[set() for j in range(n)]
    for u in cols:
        x=newvar()
        for i in set_bits(u):f[i]^=x
    return f

# Direct numerical substitution in F2[e]/e^12, using bit i for e^i.
N=12
def multiply(a,b):
    y=0
    while b:
        if b&1:y^=a
        b>>=1;a<<=1
    return y&((1<<N)-1)
def inverse(a):
    assert a&1
    b=1
    for _ in range(N-1):b=1^multiply(b,a^1)
    assert multiply(a,b)==1
    return b
def evalpoly(f,at):
    val=0
    for m in f:
        r=1
        for x in m:r=multiply(r,at[x])
        val^=r
    return val

def test(R,chi,h,J,K,fixed,case,rng):
    n=R.n
    l=len(K)
    # d=(1-w)Y. Compute Lie(T_+) by saturating the character space before mod 2.
    plus=list(orthogonal([bits(v) for v in saturate(chi[a] for a in K)],n))
    At=[bits(h[b]) for b in K]
    Ct=[sum((chi[b][j]&1)<<i for i,b in enumerate(K)) for j in range(n)]
    d=list(basis(xsum(At[i] for i in set_bits(w)) for w in Ct))
    a=len(d)
    hplus=extend(d,plus)
    assert len(hplus)==len(plus)==n-l
    end_c=extend(list(basis(Ct)),[1<<j for j in range(l)])[binary_rank(Ct):]
    end_b=list(dependencies(At))
    assert len(end_c)+len(end_b)==l-a
    middle={g:next((i for i,b in enumerate(K) if vadd(g,b) in R.co),None) for g in fixed}
    free=[]
    def new():
        free.append(set())
        return {(len(free)-1,)}
    def index(f):return next(iter(f))[0]
    vector=defaultdict(set)
    m=defaultdict(set)
    tpars=[]
    for j in hplus[a:]:
        f=new();tpars.append(index(f));put(vector,j,f);put(m,j,f)
    for g in sorted(fixed):
        f=new();vector[g]=f
        if middle[g] is None:m[g]=f
    c=endvars(end_c,new,l);b=endvars(end_b,new,l)
    for ci in c:ci.add(())
    # Form the quotient's derivative from its actual Chevalley restricted-square map.
    sq=square(R,chi,h,vector)
    assert all(type(k)==int or k in fixed for k in sq)
    tcoeffs=lift_torus(sq,hplus,n)
    for i,v in zip(tpars,tcoeffs[a:]):free[i]=v
    for g in fixed:free[index(vector[g])]=sq.get(g,set())
    assert len(free)==len(R.roots)+n-2*((len(R.roots)-len(fixed))//2+a)
    for v in free:assert not pder(v,free),(R.label,J,case,'d2')
    # Project m^[2] alone to d, then take a linear lift to the positive ends.
    msq=square(R,chi,h,m)
    error=lift_torus(msq,hplus,n)[:a]
    u=[set() for _ in K]
    sec=section(At)
    for v,f in zip(d,error):
        for i in set_bits(sec[v]):u[i]^=f
    S=defaultdict(set,{g:f.copy() for g,f in m.items()})
    correction=defaultdict(set)
    nums=[];dens=[];ts=[]
    varcount=len(free)
    for i,root in enumerate(K):
        t=new();ts.append(index(t))
        q=set()
        for g in sorted(fixed):
            if middle[g]!=i:continue
            f=vector[g]
            S[vsub(g,root)]^=f
            S[vadd(g,root)]^=pprod(t,f)
            if At[i] and min(g)>=0:q^=pprod(f,vector[opp(g)])
        S[opp(root)]^=c[i]
        S[root]^=pprod(c[i],t)
        num=b[i]^u[i]
        den=pprod(c[i],c[i])^q
        assert () not in num and () in den
        assert not pder(den,free) and not pder(num,free)
        nums.append(num);dens.append(den)
        put(correction,At[i],pprod(t,den)^num)
    lhs=square(R,chi,h,S)
    rhs=slim({g:pder(f,free) for g,f in S.items()})
    delta=defaultdict(set)
    for v in (lhs,rhs):
        for i,f in v.items():delta[i]^=f
    # Exact polynomial identity before solving the t equations, no truncation.
    assert slim(delta)==slim(correction),(R.label,J,case,'residual')
    # Substitute coefficients with arbitrary nilpotent parts in the actual denominators.
    at=[rng.randrange(1<<(N-1))*2 for _ in range(varcount)]+[0]*l
    for i,j in enumerate(ts):at[j]=multiply(evalpoly(nums[i],at),inverse(evalpoly(dens[i],at)))
    for g in set(lhs)|set(rhs):
        assert evalpoly(lhs.get(g,set()),at)==evalpoly(rhs.get(g,set()),at)
    # Differentiate S at the origin, now inserting the linear terms of b into t.
    # Compare directly with the image-kernel quotient of ad X_w.
    def row(g):return g if type(g)==int else n+R.rootcols[g]
    cols=[0]*varcount
    for g,f in S.items():
        for mon in f:
            if len(mon)!=1:continue
            x=mon[0]
            if x<varcount:cols[x]^=1<<row(g)
            else:
                for mono in nums[x-varcount]:
                    if len(mono)==1:cols[mono[0]]^=1<<row(g)
    D=[]
    for i in range(n):
        D.append(xsum(1<<row(opp(K[j])) for j in set_bits(Ct[i])))
    for g in R.roots:
        vec=0
        for i,z in enumerate(K):
            if g==z:vec^=At[i]
            elif (g,opp(z)) in R._brackets:vec^=1<<row(R._brackets[g,opp(z)])
        D.append(vec)
    assert all(not xsum(D[j] for j in set_bits(c0)) for c0 in cols+D)
    assert binary_rank(cols+D)==len(D)-binary_rank(D) and len(cols)+2*binary_rank(D)==len(D)
    return dict(variables=varcount,toral_errors=int(any(error)),nonconstant_denominators=sum(len(f)>1 for f in dens),nonzero_Q=sum(f!=pprod(ci,ci) for f,ci in zip(dens,c)),nonzero_b=int(any(b)),triple_roots=sum(i is not None for i in middle.values()),nonzero_t=int(any(at[j] for j in ts)))

def forms(R):
    yield 'sc',*R.isog('sc')
    yield 'ad',*R.isog('ad')
    cen=orthogonal([bits(v) for v in R.mat],R.n)
    for space in subspaces(cen):
        if not space:continue
        cy,cx=half_change(R.n,space)
        yield 'half-'+str(space),{a:cx(v) for a,v in R.wt.items()},{a:cy(v) for a,v in R.co.items()}

if __name__=='__main__':
    data={};rng=random.Random(826)
    for name in labels():
        R=Roots(name);systems=list(forms(R))
        rec=defaultdict(int)
        for J,w,K,im,fi,om in R.labels():
            for form,chi,h in systems:
                d=test(R,chi,h,J,K,fi,form,rng)
                for k,x in d.items():rec[k]+=x
                rec['charts']+=1
        print(name,dict(rec),flush=True)
        data[name]=dict(rec)
    with open('slice-checks.json','w') as f:json.dump(data,f,indent=1)
    print('TOTAL',{k:sum(r[k] for r in data.values()) for k in rec})


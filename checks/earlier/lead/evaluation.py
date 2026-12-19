"""Test the Lie evaluation map directly with binary matrices and formal polynomial
parametrizations. No root data, Weyl characters, assumed presentation of the reduced
cone, or sampling of finite fields enters the calculation. All coordinates have
coefficients in the prime field and the ranks persist upon field extension.
"""
from itertools import combinations_with_replacement as multisets, product
from functools import reduce
from operator import xor

EXP_BITS=5
def v(i):return 1<<(EXP_BITS*i)   # additive code for an exponent vector
def rank(cols):
    pivots={}
    for x in cols:
        while x:
            i=x.bit_length()-1
            if i not in pivots:pivots[i]=x;break
            x^=pivots[i]
    return len(pivots)
def combine(mask,cols):
    v=0
    while mask:
        bit=mask&-mask
        v^=cols[bit.bit_length()-1]
        mask^=bit
    return v
def toggle(s,k):
    if k in s:s.remove(k)
    else:s.add(k)
def polynomial(a,b):
    s=set()
    for i in a:
        for j in b:toggle(s,i+j)
    return s
def coordinates(polys):
    # Express the evaluated columns in a basis of their span.
    ids={};piv={};out=[]
    for p in polys:
        x=0
        for y in p:x|=1<<ids.setdefault(y,len(ids))
        a=0
        while x:
            i=x.bit_length()-1
            if i not in piv:
                b=1<<len(piv);piv[i]=(x,b);a^=b;break
            u,b=piv[i];x^=u;a^=b
        out.append(a)
    assert rank(out)==len(piv)
    return out,len(piv)

def matrix_product(x,y):
    z=set()
    for i,j in x:
        for k,l in y:
            if j==k:toggle(z,(i,l))
    return z
def matrix_data(f,n):
    r=n//2;s=n-r
    sym=(f=='Sp')
    quotient=f in ('PGL','psl')
    special=f in ('SL','psl')
    assert not (sym or f=='psl') or n%2==0
    ix=list(multisets(range(n),2)) if sym else [(i,j) for i,j in product(range(n),repeat=2) if i!=j or i<n-quotient-special]
    def unit(i,j):
        if sym:return {(i,(j+r)%n),(j,(i+r)%n)}
        z={(i,j)}
        if i==j and special:z.add((n-1-quotient,n-1-quotient))
        return z
    bases=[unit(i,j) for i,j in ix]
    def project(x):
        if sym:return [k for k,(i,j) in enumerate(ix) if (i,(j+r)%n) in x]
        return [k for k,t in enumerate(ix) if (t in x)^(t[0]==t[1] and quotient and (n-1,n-1) in x)]
    for i,x in enumerate(bases):assert project(x)==[i]
    d=[[] for x in ix]
    for i,j in multisets(range(len(ix)),2):
        z=matrix_product(bases[i],bases[j])
        if i!=j:z^=matrix_product(bases[j],bases[i])
        support=project(z)
        residual=reduce(xor,(bases[k] for k in support),z)
        assert not residual or (quotient and residual=={(u,u) for u in range(n)})
        for k in support:d[k].append((i,j))
    # GL, SL and their projections: X = [I;Y] B [Y I].
    # Symplectic: Z = X J = [I;Y] B [I;Y]^t with B and Y symmetric.
    def param(i,j):return v(min(i,j)*r+max(i,j) if sym else i*r+j)
    def A(i,j):return ({0} if i==j else set()) if i<r else {param(i-r,j)}
    def E(i,j):return A(j,i) if sym else ({param(i,j)} if j<r else ({0} if i==j-r else set()))
    def B(i,j):return {v(r*s+min(i,j)*r+max(i,j) if sym else r*s+i*s+j)}
    def entry(i,j):
        return reduce(xor,(polynomial(polynomial(A(i,a),B(a,b)),E(b,j)) for a,b in product(range(r),range(s))),set())
    p=[entry(i,j)^(entry(n-1,n-1) if quotient and i==j else set()) for i,j in ix]
    # Check every degree-one differential on the entire chart.
    assert all(not reduce(xor,(polynomial(p[i],p[j]) for i,j in row),set()) for row in d)
    return d,p

def test(f,n,maxq):
    # A chart coordinate has total degree at most 3. Also encode the
    # differential target, which has monomial degree at most maxq + 1.
    assert max(3*maxq,maxq+1)<1<<EXP_BITS
    d,p=matrix_data(f,n);dim=len(d)
    prev=[];rankprev=0;images={0:{0}};allr=[]
    for q in range(maxq+1):
        mons=list(multisets(range(dim),q))
        nextidx={sum(v(j) for j in m):i for i,m in enumerate(multisets(range(dim),q+1))}
        codes=[sum(v(j) for j in m) for m in mons]
        idx={t:i for i,t in enumerate(codes)}
        if q:images={c:polynomial(images[c-v(m[0])],p[m[0]]) for c,m in zip(codes,mons)}
        ev,t=coordinates([images[c] for c in codes])
        assert all(combine(b,ev)==0 for b in prev)
        dif=[];actions=[]
        for code,m in zip(codes,mons):
            z=x=0
            for j in set(m):
                if not m.count(j)%2:continue
                rem=code-v(j)
                for a,b in d[j]:
                    x^=1<<nextidx[rem+v(a)+v(b)]
                    if a!=b:
                        # Infinitesimal conjugation computed by polarizing the matrix square.
                        z^=ev[idx[rem+v(b)]]<<(a*t)
                        z^=ev[idx[rem+v(a)]]<<(b*t)
            dif.append(x);actions.append(z)
        assert all(combine(b,dif)==0 for b in prev)
        def stacked(x,y,bits):return rank(a^(b<<bits) for a,b in zip(x,y))
        rankdiff=rank(dif)
        assert stacked(ev,actions,t)==t       # the Lie maps descend to the image
        assert stacked(dif,actions,len(nextidx))==rankdiff  # every cycle evaluates to an invariant
        h=len(mons)-rankdiff-rankprev
        im=stacked(dif,ev,len(nextidx))-rankdiff
        inv=t-rank(actions)
        assert h==im==inv,(f,n,q,h,im,inv)
        allr.append((len(mons),t,h))
        prev=dif;rankprev=rankdiff
    print(f+str(n),'degrees 0..'+str(maxq),'columns,coordinate-ring,cohomology=evaluated=invariant',allr)
    return len(allr),sum(a for a,b,c in allr)
if __name__=='__main__':
    tests=[]
    for n,q in [(2,9),(3,5),(4,4),(5,3),(6,3)]:
        for f in ['SL','GL','PGL']+(['psl'] if n in (4,6) else []):tests.append(test(f,n,q))
    for n,q in [(4,6),(6,3)]:tests.append(test('Sp',n,q))
    print('TOTAL',len(tests),*map(sum,zip(*tests)))

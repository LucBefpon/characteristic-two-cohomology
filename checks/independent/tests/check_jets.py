"""Finite checks of §§5,6,8–10,12 from elementary classical matrices over F2.
Matrices are integers with row-major bits. No finite group or Lie packages.
"""
from root_data import *
from itertools import permutations
from collections import Counter
from functools import reduce
from operator import xor
import json

def indices(x):
    while x:
        i=(x&-x).bit_length()-1
        yield i
        x^=1<<i

def xs(L):return reduce(xor,L,0)
def bits_to_list(x):return list(indices(x))
def binvec(n):return [1<<i for i in range(n)]
def powerset_bits(n):return range(1<<n)

def linear(domain,f):
    ker=[];base={}
    def red(x,z):
        while z:
            i=z.bit_length()-1
            if i not in base:break
            u,w=base[i]
            x^=u;z^=w
        return x,z
    for x in domain:
        x,z=red(x,f(x))
        if z:base[z.bit_length()-1]=(x,z)
        else:ker.append(x)
    def solve(z):
        x,res=red(0,z)
        assert res==0,(hex(z),hex(res))
        return x
    return ker,[pair[1] for pair in base.values()],solve

def subspaces(n,r):
    # All r-dimensional images by their unique reduced echelon basis.
    for piv in combinations(range(n),r):
        free=[(i,j) for i,p in enumerate(piv) for j in range(p+1,n) if j not in piv]
        for mask in powerset_bits(len(free)):
            rows=[1<<i for i in piv]
            for bit in indices(mask):
                i,j=free[bit]
                rows[i]^=1<<j
            yield tuple(rows)

def dots(x,y):return (x&y).bit_count()&1
def quadratic(x,n):return sum((x>>(2*i)&3)==3 for i in range(n))&1
def reverse_pairs(v,n):
    w=sum(1<<(2*i) for i in range(n))
    return ((v&w)<<1)|((v>>1)&w)

@lru_cache(None)
def symmetric_invertible(r):
    positions=list(combinations_with_replacement(range(r),2))
    out=[]
    for mask in powerset_bits(len(positions)):
        rows=[0]*r
        for i in indices(mask):
            a,b=positions[i]
            rows[a]|=1<<b
            rows[b]|=1<<a
        if binary_rank(rows)==r:out.append((tuple(rows),sum((z&(1<<i)) for i,z in enumerate(rows))))
    return out

class Test:
    def __init__(self,model,n):
        self.model=model
        self.kind={'SL':'A','GL':'A','PGL':'A','Sp':'C','SOodd':'B','SOeven':'D'}[model]
        self.n=n
        self.pgl=model=='PGL'
        self.sym=self.kind=='C'
        self.orth=self.kind in 'BD'
        self.odd=self.kind=='B'
        self.ac=self.kind in 'AC'
        self.m=m=n+1 if self.kind=='A' else 2*n+int(self.odd)
        self.R=R=Roots(self.kind+str(n))
        self.I=I=sum(1<<(i*m+i) for i in range(m))
        self.rmask=(1<<m)-1
        self.cmask=sum(1<<(i*m) for i in range(m))
        self.name=model+str(m)
        self.units=[1<<i for i in range(int(self.pgl),m*m)]
        if self.kind=='A':
            self.nat=[vsub(binunit(i,m),binunit(i+1,m)) for i in range(n)]
        else:
            self.nat=[vsub(binunit(i,n),binunit(i+1,n)) for i in range(n-1)]
            self.nat.append((vadd(binunit(n-2,n),binunit(n-1,n)) if self.kind=='D' else scale(2 if self.kind=='C' else 1,binunit(n-1,n))))
        self.std={a:lin(a,self.nat) for a in R.roots}
        assert len(set(self.std.values()))==len(R.roots)
        self.from_std={t:a for a,t in self.std.items()}
        self.root={a:self.root_parameters(self.std[a]) for a in R.roots}
        self.x={a:p[0] for a,p in self.root.items()}
        self.e={a:p[1] for a,p in self.root.items()}
        self.nw={a:self.multiply([self.x[a],self.x[opp(a)],self.x[a]]) for a in R.roots}
        for a,X in self.x.items():
            assert self.mul(X,X)==I
            assert self.mul(self.e[a],self.e[a])==0
            assert self.form(X^I,0)==self.form(X^I,1)
            assert self.form(self.e[a],0)==0
        self.g,self.lin_eq,self.solve=linear(self.units,lambda A:self.form(A,0))
        assert len(self.g)==2*R.G+n+(model=='GL')
        self.h=[self.unit(i,i) for i in range(m) if i or not self.pgl]
        if model=='SL':self.h=[x^self.h[0] for x in self.h[1:]]
        if self.kind!='A':self.h=[self.h[2*i]^self.h[2*i+1] for i in range(n)]
        self.u=[self.e[a] for a in R.pos]
        self.b=self.h+self.u
        assert all(self.form(A,0)==0 for A in self.b)
        assert binary_rank(self.b+[self.e[opp(a)] for a in R.pos])==len(self.g)
        self.gen=[self.ops(self.x[a]) for a in list(R.base)+list(map(opp,R.base))]
        self.bgen=[self.ops(self.x[a]) for a in R.pos]
        self.add_tests=0

    def unit(self,i,j):return 1<<(i*self.m+j)
    def row(self,X,i):return (X>>(i*self.m))&self.rmask
    def cols(self,A):
        return [sum(((A>>(i*self.m+j))&1)<<i for i in range(self.m)) for j in range(self.m)]
    def outer(self,a,b):return sum(b<<(i*self.m) for i in indices(a))
    def mul(self,A,B):
        m=self.m
        return xs(self.row(B,k%m)<<(m*(k//m)) for k in indices(A))
    def multiply(self,seq):return reduce(self.mul,seq,self.I)
    def ops(self,a):
        # Root matrices at parameter 1 are involutions. Store row and column operations.
        m=self.m
        left=[];right=[]
        for u in indices(a^self.I):
            i,j=divmod(u,m)
            left.append((self.rmask<<(j*m),i*m,j*m))
            right.append((self.cmask<<i,j,i))
        return left,right
    def act(self,ops,A):
        X=A
        for mask,i,j in ops[0]:X^=(A&mask)>>j<<i
        Y=X
        for mask,i,j in ops[1]:Y^=(X&mask)>>j<<i
        return Y
    def bracket(self,A,B):return self.mul(A,B)^self.mul(B,A)

    def root_parameters(self,a):
        m=self.m;E=self.unit
        supp=[i for i,v in enumerate(a) if v]
        quad=0
        if self.kind=='A':D=E(a.index(1),a.index(-1))
        else:
            s=[2*i+int(a[i]<0) for i in supp]
            if len(s)==2:
                i,j=s
                D=E(i,j^1)^E(j,i^1)
            else:
                i,=s
                if self.odd:
                    D=E(m-1,i^1);quad=E(i,i^1)
                else:
                    assert self.sym
                    D=E(i,i^1)
        return self.I^D^quad,D

    def form(self,A,order):
        # Linear and quadratic constraints at identity. SL uses det, Sp uses the polar form,
        # SO uses q itself and also fixes the radical vector in odd dimension.
        m=self.m;n=self.n
        if self.kind=='A':
            if self.model!='SL':return 0
            if order==0:return (A&self.I).bit_count()&1
            return sum(dots(A,self.unit(i,i))*dots(A,self.unit(j,j)) + dots(A,self.unit(i,j))*dots(A,self.unit(j,i)) for i,j in combinations(range(m),2))&1
        cols=self.cols(A)
        res=cols[-1] if self.odd and order==0 else 0
        for i,u in enumerate(cols):
            if self.orth:
                if order:f=quadratic(u,n)^(((u>>(2*n))&1) if self.odd else 0)
                else:f=dots(reverse_pairs(u,n),1<<i)
                res=2*res+f
            for j in range(i):
                if order:f=dots(reverse_pairs(u,n),cols[j])
                else:f=dots(reverse_pairs(u,n),1<<j)^dots(reverse_pairs(cols[j],n),1<<i)
                res=2*res+f
        return res

    def jets(self,Y,isgroup):
        # Solve, in ambient matrix coordinates, for first jets centralizing Y.
        # Lift each tangent basis vector A to 1+sA+s^2B, then compute the residual
        # order-two centralization error modulo the first differential image.
        S=(Y if isgroup else self.I) if self.pgl else 0
        pivot=S&-S
        def proj(B):return B^S if B&pivot else B
        def deriv(A):return proj(self.bracket(A,Y))
        ker,im,_=linear(self.g,deriv)
        def obstruction(A):
            B=self.solve(self.form(A,1))
            residual=self.bracket(B,Y)
            if self.pgl:
                comm=self.bracket(A,Y)
                assert comm==0 or comm==S
                if comm:residual^=self.mul(S,A)
            return proj(residual)
        obs=[obstruction(A) for A in ker]
        if self.odd or self.orth or self.sym or self.pgl:
            for i,j in combinations(range(len(ker)),2):
                r=obstruction(ker[i]^ker[j])^obs[i]^obs[j]
                assert binary_rank(im+[r])==len(im)
                self.add_tests+=1
        d=len(im)
        return d,binary_rank(im+obs)-d,binary_rank(map(deriv,self.b)),len(self.u)-binary_rank(map(deriv,self.u))

    def representatives(self,K,im):
        R=self.R
        corr=[a for a in R.roots if im[a]==opp(a) and sum(R.pair(a,b) for b in K)==-4]
        X=xs(self.e[opp(a)] for a in K)
        N=self.multiply([self.nw[a] for a in K])
        x=self.multiply([self.x[opp(a)] for a in K])
        y=self.multiply([self.x[a] for a in corr]+[x])
        assert self.mul(y,y)==self.I and self.mul(N,N)==self.I and self.mul(X,X)==0
        if self.ac:assert y==self.I^X
        assert self.form(X,0)==0
        assert self.form(y^self.I,0)==self.form(y^self.I,1)
        return X,N,y,x

    def toral_projection(self,X):
        return X^self.I if self.pgl and X&1 else X

    def pair_test(self,K,im,fi,om):
        X,N,y,x=self.representatives(K,im)
        p=self.R.G-len(fi)//2
        a=binary_rank(self.toral_projection(h^self.multiply([N,h,N])) for h in self.h)
        l=len(K)
        expected=p+l+len(om)
        d=p+a
        F=expected-d
        gjet=self.jets(N,True)
        ljet=self.jets(X,False)
        assert gjet[:2]==ljet[:2]==(d,F),(self.name,K,gjet,ljet,d,F)
        return X,N,y,x,gjet,ljet

    def orbit(self,X,Y):
        # BFS with paired conjugation. Reverse uniqueness is tested independently.
        pairs={X:Y}
        queue=[X]
        for u in queue:
            v=pairs[u]
            for h in self.gen:
                r=self.act(h,u);s=self.act(h,v)
                if r in pairs:assert pairs[r]==s,(self.name,'stabilizer',u,r)
                else:pairs[r]=s;queue.append(r)
        assert len(set(pairs.values()))==len(pairs)
        return pairs

    def borbit(self,Y):
        orbit={Y}
        queue=[Y]
        for u in queue:
            for h in self.bgen:
                v=self.act(h,u)
                if v not in orbit:orbit.add(v);queue.append(v)
        return orbit

    def count_points(self):
        # Construct solutions independently from images and row spaces.
        # No roots, labels, dimensions of geometric orbits or centralizers enter.
        m=self.m;n=self.n
        if self.kind=='A':
            L=set()
            for r in range(m//2+1):
                for V in subspaces(m,r):
                    A=[x for x in range(1,1<<m) if not any(dots(x,u) for u in V)]
                    for U in permutations(A,r):
                        if binary_rank(U)==r:
                            L.add(xs(self.outer(a,b) for a,b in zip(V,U)))
            return L,{x^self.I for x in L}
        L=set();G=set()
        for r in range(n+1):
            for V in subspaces(2*n,r):
                W=[reverse_pairs(x,n) for x in V]
                if any(dots(x,y) for x in V for y in W):continue
                qv=bits([quadratic(x,n) for x in V])
                for D,diag in symmetric_invertible(r):
                    lie=self.sym or not diag
                    group=self.kind!='D' or r%2==0 and diag==xs(D[i] for i in indices(qv))
                    if not (lie or group):continue
                    Z=xs(self.outer(t,xs(W[j] for j in indices(row))) for t,row in zip(V,D))
                    if self.odd:
                        if lie:
                            for z in range(1<<(m-1)):
                                if not any(dots(z,t) for t in V):L.add(Z|(z<<((m-1)*m)))
                        if group:
                            P=Z^self.I
                            z=sum(quadratic(x,n)<<i for i,x in enumerate(self.cols(P)[:-1]))
                            G.add(P^(z<<((m-1)*m)))
                    else:
                        if lie:L.add(Z)
                        if group:G.add(Z^self.I)
        return L,G

    def involutions(self):
        R=self.R;n=self.n+(self.kind=='A')
        for perm in permutations(range(n)):
            if any(perm[perm[i]]!=i for i in range(n)):continue
            for sign in powerset_bits(0 if self.kind=='A' else n):
                if self.kind=='D' and sign.bit_count()%2:continue
                if any((sign>>i^sign>>perm[i])&1 for i in range(n)):continue
                def act(a):
                    return tuple((-1 if sign>>i&1 else 1)*a[perm[i]] for i in range(n))
                im={a:self.from_std[act(z)] for a,z in self.std.items()}
                K=R.cascade([a for a in R.pos if im[a]==opp(a)])
                for a in R.base:assert R.cascade_action(K,a)==im[a]
                fi={a for a,z in im.items() if a==z}
                om={R._brackets[a,z] for a,z in im.items() if (a,z) in R._brackets}
                yield K,im,fi,om

    def run(self):
        R=self.R
        Epoints={};Gpoints={}
        samples=[];extra=[];orbits={}
        for J,w,K,im,fi,om in R.labels():
            X,N,y,x=self.representatives(K,im)
            if om:
                extra.append((X,N,{i for i in J if R.base[i] not in om}))
                continue
            p=R.G-len(fi)//2
            ux=self.borbit(X);un=self.borbit(N)
            assert y in un and len(un)==len(ux)==1<<p
            pairs=self.orbit(X,y)
            assert not (Epoints.keys()&pairs.keys()) and not Gpoints.keys()&set(pairs.values())
            assert N in set(pairs.values()) and all(pairs[r] in un for r in ux)
            Epoints.update(pairs)
            Gpoints.update({u:J for u in pairs.values()})
            dim=p+len(K)
            orbits[J]=dim
            g=self.jets(N,True);l=self.jets(X,False)
            ay=len(K)-binary_rank(self.toral_projection(self.bracket(self.e[a],self.e[opp(a)])) for a in K)
            assert g[2]==g[0] and l[2]==l[0]
            assert g[3]==len(fi)//2 and l[3]==g[3]+ay,(J,g,l,ay)
            # The dense-locus corrected line's uncorrected predecessor.
            if not J:
                X4=xs(self.e[a] for a in R.roots if im[a]==opp(a) and sum(R.pair(a,b) for b in K)==-4)
                assert Epoints[X^X4]==x
            samples.append(dict(J=sorted(i+1 for i in J),dim=dim,field_points=len(pairs),borel_points=len(un),group_jet=g,lie_jet=l,additive=ay))
        assert len(Epoints)==len(Gpoints)==len(set(Epoints.values()))
        for X,N,J in extra:assert Gpoints[N]==Gpoints[Epoints[X]]==J
        L,H=self.count_points()
        assert L==Epoints.keys() and H==Gpoints.keys(),(self.name,len(L),len(H),len(Epoints),len(Gpoints))
        for z in L:
            assert self.mul(z,z)==0 and self.form(z,0)==0
        for y in H:
            assert self.mul(y,y)==self.I and self.form(self.I^y,0)==self.form(self.I^y,1)
        inv=0;extra_omega=0
        for K,im,fi,om in self.involutions():
            X,N,y,x,gjet,ljet=self.pair_test(K,im,fi,om)
            assert Epoints[X]==y
            assert Gpoints[y]==Gpoints[N]
            assert orbits[Gpoints[y]]==sum(gjet[:2])
            inv+=1
            extra_omega+=bool(om)
        return dict(name=self.name,points=len(L),labels=samples,weyl_involutions=inv,nonempty_obstructions=extra_omega,additivity_tests=self.add_tests)

def binunit(i,n):
    return tuple(int(i==j) for j in range(n))

if __name__=='__main__':
    out=[]
    for model,n in ([(name,r) for name in ('SL','GL','PGL') for r in range(1,5)]+[(name,r) for name in ('Sp','SOodd') for r in range(1,4)]+[('SOeven',3),('SOeven',4)]):
        data=Test(model,n).run()
        out.append(data)
        print(data['name'],data['points'],len(data['labels']),data['weyl_involutions'],data['nonempty_obstructions'],data['additivity_tests'],flush=True)
    with open('jet-checks.json','w') as f:json.dump(out,f,indent=1)
    print('TOTAL',len(out),'groups',sum(o['points'] for o in out),'pairs',sum(len(o['labels']) for o in out),'labels',sum(o['weyl_involutions'] for o in out),'Weyl involutions',sum(o['nonempty_obstructions'] for o in out),'with nonempty omega',sum(o['additivity_tests'] for o in out),'pairs of first jets')


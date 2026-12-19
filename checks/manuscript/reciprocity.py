"""Check character reciprocity by the Weyl alternating formula.
Substitute regular torus points over finite fields into the rational
character series. Both simply connected and adjoint lattices are used.
No canonical modules or Gorenstein input. Standard library.
"""
from characters import simple, data, roots, positive, e, dot, neg, add, mul, submul
from collections import deque
from itertools import product
from math import prod

def test(t,p):
    A=simple(t);n=len(A);I=tuple(e(n,i) for i in range(n))
    rt=roots(A)
    K,eta,_=data(A)
    D=len(positive(A))+len(K)
    assert not D%2 and D==2*sum(eta)
    def star(x):
        y=x
        for b in K:y=submul(y,dot(y,rt[b]),mul(b,A))
        return neg(y)
    gens=[]
    for g in I:
        if g<=star(g):
            l=g if g==star(g) else add(g,star(g))
            gens.append(l)
    assert len(gens)==len(K) and all(star(a)==a for a in gens)
    d=[dot(x,eta) for x in gens]
    # In a self-dual lattice the central character has order at most 2.
    from characters import invert
    B=invert(A)
    adj=[a for a in product(range(2),repeat=len(gens))
         if all(v.denominator==1 for v in mul(tuple(sum(x*y for x,y in zip(a,z)) for z in zip(*gens)),B))]
    def generate():
        stack=deque([I]);sgn={I:1}
        while stack:
            w=stack.popleft()
            yield w,sgn[w]
            for i in range(n):
                r=tuple(submul(row,row[i],A[i]) for row in w)
                if r not in sgn:
                    sgn[r]=-sgn[w];stack.append(r)
                else:assert sgn[r]==-sgn[w]
    u=tuple([2,3,5,7,11,13,17,19][:n])
    # Character evaluation at a regular torus point.
    T=31
    ts=[T,pow(T,-1,p)]
    H=[[0,0] for _ in ts];den=0;count=0
    value=lambda v: prod(pow(x,y,p) for x,y in zip(u,v))%p
    for w,sign in generate():
        count+=1
        scal=sign*value(mul((1,)*n,w))
        den=(den+scal)%p
        z=[value(mul(g,w)) for g in gens]
        for j,t0 in enumerate(ts):
            y=[v*pow(t0,k,p)%p for v,k in zip(z,d)]
            H[j][0]=(H[j][0]+scal*pow(prod(1-r for r in y),-1,p))%p
            num=sum(prod(r for r,b in zip(y,a) if b) for a in adj)
            H[j][1]=(H[j][1]+scal*num*pow(prod(1-r*r for r in y),-1,p))%p
    assert den and count=={'A1':2,'A2':6,'A3':24,'A4':120,'A5':720,'B2':8,'B3':48,'B4':384,'C3':48,'C4':384,'D4':192,'D5':1920,'E6':51840,'F4':1152,'G2':12}[t]
    assert all(H[0])
    assert all(H[1][i]==H[0][i]*pow(T,D,p)%p for i in (0,1))
    print(t,p,count,D,*(v*pow(den,-1,p)%p for v in H[0]))
if __name__=='__main__':
    print('type, auxiliary prime, |W|, D, simply connected and adjoint values at t=31')
    for t in ['A1','A2','A3','A4','A5','B2','B3','B4','C3','C4','D4','D5','G2','F4','E6']:
        test(t,1000000007)
    print('30 character-series tests passed')


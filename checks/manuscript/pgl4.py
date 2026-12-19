"""Run in Python 3. Verify the slice in the PGL_4 example coefficient by coefficient."""
from collections import defaultdict
def E(i,j):
    return 1<<(4*(i-1)+j-1)
def mul(a,b):
    c=0
    for i in range(1,5):
        for j in range(1,5):
            if a&E(i,j):
                c^=((b>>(4*(j-1)))&15)<<(4*(i-1))
    return c
I=sum(E(i,i) for i in range(1,5))
def proj(a):
    return a^I if a&E(1,1) else a
def span(S):
    partial={0}
    for v in S:
        partial|={v^w for w in partial}
    return partial
X=E(4,1)
H=E(2,2)^E(3,3)
def ad(a):
    return proj(mul(X,a)^mul(a,X))
im=span(ad(1<<i) for i in range(1,16))
assert len(im)==64
assert im==span([H,E(4,1),E(4,2),E(4,3),E(2,1),E(3,1)])
Z=span([*im,E(2,2),E(2,3),E(3,2)])
assert Z=={2*i for i in range(1<<15) if not ad(2*i)}
def poly_sq(P):
    d=defaultdict(int)
    for a,M in P.items():
        for b,N in P.items():
            d[''.join(sorted(a+b))]^=mul(M,N)
    return {key:v for key,v in d.items() if v}
def diff(P):
    # d(x)=hx, d(y)=hy, d(h)=hh
    return {'h'+key:v for key,v in P.items() if len(key)%2}
m={'h':E(2,2),'x':E(2,3),'y':E(3,2)}
s={**m,'':X,'xy':E(1,4)}
assert poly_sq(m)=={**diff(m),'xy':H}
assert poly_sq(s)=={**diff(s),'xy':I}
assert {key:proj(v) for key,v in poly_sq(s).items() if proj(v)}==diff(s)
print("PGL4. Rank 6, kernel dimension 9, complement dimension 3.")
print("m^2 = hm + xy H, s^2 = hm + xy I as matrices. Modulo scalars s^2 = ds.")


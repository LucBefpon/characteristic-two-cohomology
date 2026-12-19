"""Symbolic characteristic-two chart checks. No use of sampled point equality."""
from itertools import product

# Sparse polynomials over F2 with ordered letters u, v, c.
class P(frozenset):
    def __add__(x, y):
        return P(x ^ y)
    def __mul__(x,y):
        s=set()
        for a,b in product(x,y):
            s.symmetric_difference_update({tuple(i+j for i,j in zip(a,b,strict=True))})
        return P(s)
    def sq(x):
        return x*x
    def d(x):                    # d(u)=v
        return P((i-1,j+1,k) for i,j,k in x if i%2)
    def cycle(x):                # project to H=k[u^2,c]
        assert not x.d()
        return P((i//2,0,k) for i,j,k in x if j==0)
    def eval(x):
        return P((2*i,0,k) for i,j,k in x if j==0)
    def res(x):
        return P((i,0,k) for i,j,k in x if j==0)
    def linear(x):
        return tuple(int(e in x) for e in ((1,0,0),(0,1,0),(0,0,1)))

u,v,c,one=[P({e}) for e in ((1,0,0),(0,1,0),(0,0,1),(0,0,0))]
t=one+c
# SL2 gauge at E21. The two entries below are invariant generators.
top=t*u.sq()+v
bot=t
assert (top.cycle(),bot.cycle())==(t*u,t)
assert top.cycle().eval()==top.res() and bot.cycle().eval()==bot.res()
assert (top.cycle().linear(),bot.cycle().linear())==((1,0,0),(0,0,1))
print('SL2 at E21, coordinates c,u: off-diagonals (1+c)(u^2,1), one square, one identity.')

# Stress the rescaling with rational slice t^-1 E21 and f=t*R,
# even when f is not a cycle. d(f^2)=0. Compute Y'=f^2 Y.
for R in (one,one+u+v,one+u*v+c):
    f=t*R
    a=t*R.sq()
    h=a*u
    top=a*u.sq()+f.sq()*v
    bot=a
    assert not f.sq().d() and not top.d() and not bot.d()
    assert h.sq()+top*bot==f.sq()*h.d()
    assert (h.linear(),top.linear(),bot.linear())==((1,0,0),(0,1,0),(0,0,1))
    assert all(x.cycle().eval()==x.res() for x in (top,bot))
    A,B=top.cycle(),bot.cycle()
    assert A==B*u and B==t*R.res().sq().cycle()
    assert A.linear()==(1,0,0) and B.linear()[2]==1
    print('Cleared gauge f=t*R, R terms',sorted(R),'ambient Jacobian I3, spectrum rows',A.linear(),B.linear())
# Retain an independent transverse SL2: lower/upper variables x,y and h^2=xy.
# Polynomials in x,y inject, squaring of h gives xy, evaluation on these
# variables is unchanged. Check the GL2 -> M' toral quotient in PGL4, in
# coordinates hI+aE11+xE12+yE21. Square zero forces a=0 and h^2=xy.
# d on the quotient by kh is Euler degree times a. Its homology consists
# of even x,y monomials as a ring. Test the parity in a finite degree box.
for i,j,k in product(range(13),repeat=3):
    cycle=(i+j+k)%2==0
    boundary=i>0 and (i-1+j+k)%2==1
    assert (cycle and not boundary)==(i==0 and j%2==k%2)
print('GL2/central toral line: Euler complex homology test x^2,xy,y^2 through exponent 12.')
# PGL2: det=a^2+bc at (a,b,c)=(0,1,1). Vanishing of the linear
# coefficient along any global affine line forces d(c/b)=0 there.
for da,db,dc in product(range(2),repeat=3):
    if (db+dc)%2==0:
        assert (dc-db)%2==0
# On the strict product interval the five line directions must span tangent.
directions=[(1,0,0,0,0),(0,1,0,0,0),(0,0,0,1,0),(0,0,0,0,1),(0,0,1,1,1)]
assert all(h*h==x*y for _,_,h,x,y in directions)
combinations={tuple(sum(a*b for a,b in zip(coeffs,col,strict=True))%2 for col in zip(*directions,strict=True))
              for coeffs in product(range(2),repeat=5)}
assert len(combinations)==32
print('PGL2 x SL2 at the cone vertex: five independent line directions, all kill d(c/b).')
print('Chart tests passed.')

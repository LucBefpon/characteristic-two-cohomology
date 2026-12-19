"""Finite tests of the G2 example and the correction, pairing, obstruction and centralizer claims.
Chevalley matrices on the split Lie algebra, columns represented by binary coordinates.
"""
from root_data import *
from math import comb
import json
from pathlib import Path

R=Roots('G2')
d=R.n+len(R.roots)
unit=tuple(1<<i for i in range(d))
zero=(0,)*d
one=unit
def setbits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def vec(a,v):
    out=0
    for j in setbits(v):out^=a[j]
    return out
def mul(a,b):
    return tuple(vec(a,v) for v in b)
def plus(a,b):
    return tuple(x^y for x,y in zip(a,b))
def flat(a):
    return sum(v<<(d*j) for j,v in enumerate(a))
def comm(a,b):
    return plus(mul(a,b),mul(b,a))
def root(a):
    return 1<<(R.n+R.rootcols[a])
def toral(i):
    # The coefficient of s^2 on weight m is m(m-1)/2, also for m negative.
    weights=[0]*R.n+[R.wt[a][i] for a in R.roots]
    return tuple(tuple(v*((1,m,m*(m-1)//2,0)[j]%2) for v,m in zip(unit,weights)) for j in range(4))
def unip(a):
    z=[list(one)]+[list(zero) for _ in range(3)]
    for i,m in enumerate(R.wt[a]):z[1][i]=root(a)*(m%2)
    for i,b in enumerate(R.roots,R.n):
        if b==opp(a):
            z[1][i]=bits(R.co[a])
            z[2][i]=root(a)
        elif b!=a:
            p=0
            while vsub(b,scale(p+1,a)) in R.co:p+=1
            j=1
            while (v:=vadd(b,scale(j,a))) in R.co:
                z[j][i]=root(v)*(comb(p+j,j)%2)
                j+=1
    return tuple(map(tuple,z))
def at1(poly):
    a=zero
    for m in poly:a=plus(a,m)
    return a
def prodmat(mat):
    z=one
    for m in mat:z=mul(z,m)
    return z
def linmat(lst,v):
    z=zero
    for j in setbits(v):z=plus(z,lst[j])
    return z
gens=[toral(i) for i in range(R.n)]+[unip(a) for a in R.roots]
ad=[p[1] for p in gens]
second=[p[2] for p in gens]
A=[flat(x) for x in ad]
assert binary_rank(A)==d
def adx(x):return linmat(ad,x)
def sq(x):
    u=x&3
    i=list(setbits(x))
    for j,k in combinations(i,2):u^=ad[j][k]
    return u
def subgroup():
    U={a:at1(unip(a)) for a in R.roots}
    for a,u in U.items():
        assert mul(u,u)==one
        for j,v in enumerate(u):assert mul(u,mul(ad[j],u))==adx(v)
    # Table lookup multiplication by each root generator.
    ops=[]
    for a in R.roots:
        op=[0]*(1<<d)
        for j in range(1,1<<d):
            c=j&-j
            op[j]=op[j^c]^U[a][c.bit_length()-1]
        ops.append(op)
    group={one};left=[one]
    while left:
        x=left.pop()
        for op in ops:
            y=tuple(op[k] for k in x)
            if y not in group:group.add(y);left.append(y)
    assert len(group)==2**6*(2**6-1)*(2**2-1)
    return U,group
def curve(fs):
    # Dictionary of matrix coefficients over F2[t].
    cur={0:one}
    for a,j in fs:
        z=defaultdict(lambda:zero)
        for p,A0 in cur.items():
            for i,B0 in enumerate(unip(a)):
                k=p+j*i
                z[k]=plus(z[k],mul(A0,B0))
        cur={i:M for i,M in z.items() if M!=zero}
    for i in range(max(cur)+1):
        for j in range(max(cur)+1):
            lhs=mul(cur.get(i,zero),cur.get(j,zero))
            rhs=cur.get(i+j,zero) if comb(i+j,i)%2 else zero
            assert lhs==rhs
    x=0
    for a,j in fs:
        if j==1:x^=root(a)
    assert cur.get(1,zero)==adx(x)
    return x,at1(cur.values()),cur
def obstruction(y):
    # Differentiate the equations g y = y g at 1. Use the product of
    # root parameters and simple coroots 1+s for a lift to order 2.
    cols=[flat(comm(a,y)) for a in ad]
    rk=binary_rank(cols)
    obs=[]
    for x in range(1<<d):
        if vec(cols,x):continue
        a,b=zero,zero
        for j in setbits(x):
            b=plus(b,plus(second[j],mul(a,ad[j])))
            a=plus(a,ad[j])
        obs.append(flat(comm(b,y)))
    assert len(obs)==1<<(d-rk)
    residue=binary_rank(cols+obs)-rk
    assert sum(binary_rank(cols+[z])==rk for z in obs)==len(obs)>>residue
    return rk,residue,len(obs)

def main():
    U,G=subgroup()
    inv={m for m in G if mul(m,m)==one}
    nil=set()
    for x in range(1<<d):
        dx=adx(x)
        assert mul(dx,dx)==adx(sq(x))
        if not sq(x):nil.add(x)
    alpha,theta,extra=(-1,0),(-3,-2),(-3,-1)
    X,plain,plain_poly=curve([(theta,1),(alpha,1)])
    xc,corrected,corr_poly=curve([(theta,1),(alpha,1),(extra,2)])
    assert xc==X and mul(plain,U[extra])==corrected
    stabX={g for g in G if vec(g,X)==X}
    stabU={g for g in G if mul(g,plain)==mul(plain,g)}
    stabC={g for g in G if mul(g,corrected)==mul(corrected,g)}
    assert stabC==stabX and stabU!=stabX
    assert all(vec(g,X^root(extra))==X^root(extra) for g in stabU)
    assert any(vec(g,X)!=X for g in stabU)
    # Check the group action on every pair, including the short root
    # and the corrected open-orbit representative which must give one orbit.
    paired={};inverse={}
    result={}
    for name,fs,expected in [('zero',[],(0,0)),('long',[(theta,1)],(6,0)),('short',[(alpha,1)],(6,2)),
                            ('cascade',[(theta,1),(alpha,1),(extra,2)],(6,2))]:
        x,y,f=curve(fs)
        assert x in nil and y in inv
        rank,defect,count=obstruction(y)
        assert (rank,defect)==expected and binary_rank(adx(x))==rank and binary_rank(plus(one,y))==rank
        bad=[v for v in range(1<<d) if not vec(adx(x),v) and vec(y,v)!=v]
        assert bool(bad)==(name in ('short','cascade'))
        local={x:y};todo=[x]
        while todo:
            v=todo.pop()
            for a,g in U.items():
                w=vec(g,v)
                img=mul(g,mul(local[v],g))
                if w in local:assert local[w]==img
                else:local[w]=img;todo.append(w)
        for v,img in local.items():
            if v in paired:assert paired[v]==img
            if img in inverse:assert inverse[img]==v
            inverse[img]=v;paired[v]=img
        assert len(local)==len(set(local.values()))
        assert len([g for g in G if vec(g,x)==x])*len(local)==len(G)
        result[name]=dict(points=len(local),curve_max_degree=max(f),rank=rank,obstruction_rank=defect,tangent_vectors=count,moved_in_kernel=len(bad))
    assert set(paired)==nil and set(inverse)==inv
    assert len(paired)==1+result['long']['points']+result['short']['points']
    assert inverse[plain]==X^root(extra) and inverse[corrected]==X
    for g in U.values():
        for v,y in paired.items():assert paired[vec(g,v)]==mul(g,mul(y,g))
    out=dict(group=len(G),square_zero=len(nil),involutions=len(inv),actions=len(U)*len(nil),
             stabilizer_corrected=len(stabC),stabilizer_plain=len(stabU),
             plain_moving_X=len(stabU-stabX),checks=result)
    print(out)
    Path('g2-checks.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()


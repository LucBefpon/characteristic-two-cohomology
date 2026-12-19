"""Stress checks of the printed quadratic-form calculation and the diagram folds in §6.1.
Polynomials are over F2. Bit j records the coefficient of t^j. No Lie theory package is used.
"""
from root_data import *
from check_quotients import set_bits
import json

def study_curve(R):
    assert R.label[0] in 'ADE'
    n=R.n
    dim=n+len(R.roots)
    def loc(a):return n+R.rootcols[a]
    # Use two different lattices. First n inputs are fundamental coweights.
    # The result's first n rows are simple coroots. The remaining rows are root vectors.
    def test(factors,expected):
        def act(a,v,is_ad):
            # c_x applied to one basis vector. Each term records y coefficient exponent.
            if v<n:
                value=a[v] if is_ad else R.wt[a][v]
                if value&1:yield loc(a),1
            else:
                r=R.roots[v-n]
                if r==opp(a):
                    for i in set_bits(bits(R.co[a])):yield i,1
                    yield loc(a),2
                else:
                    c=vadd(a,r)
                    if c in R.co:
                        assert R.pair(r,a)==-1
                        yield loc(c),1
        # c_(xy) = c_x + Ad(x)c_y. Evaluate on every basis element before pairing.
        mat=[]
        for j in range(dim):
            out=defaultdict(int)
            for a,d in reversed(factors):
                old=list(out.items())
                for v,z in old:
                    if z:
                        for i,e in act(a,v,False):out[i]^=z<<(d*e)
                for i,e in act(a,j,True):out[i]^=1<<(d*e)
            col=[out[i] for i in range(n)]+[out[loc(opp(r))] for r in R.roots]
            mat.append(col)
        for j,col in enumerate(mat):
            for i,z in enumerate(col):
                assert z==mat[i][j],(R.label,i,j,'polar',z,mat[i][j])
            assert col[j]==expected.get(j,0),(R.label,j,'square',col[j],expected.get(j))
        return sum(z.bit_count() if hasattr(int,'bit_count') else bin(z).count('1') for col in mat for z in col)
    base=[(opp(b),1) for b in R.K]
    extra=[(a,2) for a in R.roots if dot(R.wt[a],R.eta)==-4 and R.action(R.longest,a)==opp(a)]
    for a,d in base+extra:
        assert dot(R.wt[a],R.eta)==-2*d
    for (a,d),(b,e) in combinations(base+extra,2):assert vadd(a,b) not in R.co
    X={loc(opp(a)):1<<(2*d) for a,d in base}
    X4={loc(opp(a)):1<<(2*d) for a,d in extra}
    assert not X.keys()&X4.keys()
    pre=test(base,{**X,**X4})
    post=test(base+extra,X)
    return dict(inputs=dim,corrections=len(extra),plain_terms=pre,corrected_terms=post)

def fold(R,U,orbits):
    # U is the ambient simply laced system. Ordered orbits specify the target numbering.
    O=[tuple(i-1 for i in o) for o in orbits]
    assert sorted(sum(O,()))==list(range(U.n))
    perm=list(range(U.n))
    for o in O:
        for i,j in zip(o,o[1:]+o[:1]):perm[i]=j
    def restrict(a):return tuple(sum(a[i] for i in o) for o in O)
    assert len(O)==R.n
    for i,o in enumerate(O):
        for j in o:
            assert tuple(sum(U.mat[j][k] for k in v) for v in O)==R.mat[i],(U.label,i,j)
    def up(c):
        h=[0]*U.n
        for x,o in zip(c,O):
            for j in o:h[j]=x
        return tuple(h)
    group=defaultdict(set)
    for a in U.roots:group[restrict(a)].add(a)
    assert set(group)==set(R.roots)
    for b,S in group.items():
        a=min(S);got={a}
        while True:
            a=tuple(a[i] for i in perm)
            if a in got:break
            got.add(a)
        assert got==S and all(U.pair(a,c)==0 for a,c in combinations(S,2))
        assert vecsum([U.co[a] for a in S],U.n)==up(R.co[b])
    assert set(U.K)==set().union(*(group[b] for b in R.K))
    assert U.eta==up(R.eta)
    extra=[a for a in R.roots if dot(R.wt[a],R.eta)==-4 and R.action(R.longest,a)==opp(a)]
    s={a for a in U.roots if dot(U.wt[a],U.eta)==-4 and U.action(U.longest,a)==opp(a)}
    assert s==set().union(*(group[b] for b in extra))
    return dict(ambient=U.label,orbits=len(group),ambient_roots=len(U.roots),corrections=len(extra),ambient_corrections=len(s))

if __name__=='__main__':
    simple=['A'+str(i) for i in range(1,16)]+['D'+str(i) for i in range(3,10)]+['E6','E7','E8']
    curves={}
    for name in simple:
        curves[name]=study_curve(Roots(name))
        print(name,curves[name],flush=True)
    folds={}
    for n in range(2,9):
        folds['B'+str(n)]=fold(Roots('B'+str(n)),Roots('D'+str(n+1)),[(i,) for i in range(1,n)]+[(n,n+1)])
        folds['C'+str(n)]=fold(Roots('C'+str(n)),Roots('A'+str(2*n-1)),[(i,2*n-i) for i in range(1,n)]+[(n,)])
    folds['F4']=fold(Roots('F4'),Roots('E6'),[(2,),(4,),(3,5),(1,6)])
    folds['G2']=fold(Roots('G2'),Roots('D4'),[(1,3,4),(2,)])
    for name,data in folds.items():print(name,data,flush=True)
    with open('curve-checks.json','w') as f:json.dump(dict(curves=curves,folds=folds),f,indent=1)
    print('TOTAL',len(curves),'simply laced systems',sum(x['inputs'] for x in curves.values()),'basis inputs, each twice',len(folds),'folds',sum(x['ambient_roots'] for x in folds.values()),'ambient roots')


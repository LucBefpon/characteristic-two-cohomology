"""Cross-check root and orbit calculations in §§2,5,6,9–12. Finite checks only."""
from root_data import *
import json

def s(a):return ''.join(map(str,a))
published={'E6':['122321','101111','001110','000100'],'E7':['2234321','0112221','0112100','0100000','0010000','0000100','0000001'],'F4':['2321','0111','0110','0100'],'G2':['12','10']}
published['E8']=['23465432']+[x+'0' for x in published['E7']]
def degrees(R):
    L=R.label[0];n=R.n
    if R.label in published:
        assert sorted(s(R.co[b]) for b in R.K)==sorted(published[R.label])
        if L=='F':assert sorted(s(b) for b in R.K)==sorted(['2342','0122','0120','0100'])
        if L=='G':assert sorted(s(b) for b in R.K)==['10','32']
    else:
        if L=='A':expected=[min(i,n+1-i) for i in range(1,n+1)]
        elif L=='B':expected=[2*((i+1)//2) for i in range(1,n)]+[(n+1)//2]
        elif L=='C':expected=list(range(1,n+1))
        else:expected=[2*((i+1)//2) for i in range(1,n-1)]+[n//2]*2
        assert list(R.eta)==expected
    assert 2*sum(R.eta)==R.G+len(R.K)
    assert all(dot(l,R.eta)%2==dot(l,R.heights)%2 for l in R.mweights())
    assert all(dot(R.wt[a],R.eta)==2 for a in R.pos if min(R.wt[a])>=0)
    for b in R.K:assert dot(R.wt[b],R.eta)==2
    neg=[a for a in R.roots if R.action(R.longest,a)==opp(a)]
    corr=[a for a in neg if dot(R.wt[a],R.eta)==-4]
    assert bool(corr)==(L not in 'AC' and R.label!='B2')
    for a in corr:
        for b in corr+[opp(c) for c in R.K]:
            if a==b:continue
            assert all(vadd(scale(i,a),scale(j,b)) not in R.co or ((i,j)==(1,1) and (a,b) not in R._brackets) for i in range(1,4) for j in range(1,4))
    for a in R.roots:
        p=[R.pair(a,b) for b in R.K]
        if L in 'ADE':
            assert sum(x*x for x in p)<=4
            assert (sum(x*x for x in p)==4)==(a in neg)
            assert (sum(p)==-4)==(len([x for x in p if x==-1])==4)
        if a in neg and R.action(R.longest,a)==opp(a):
            assert vadd(a,a)==vecsum([scale(z,b) for z,b in zip(p,R.K)],n)
    return len(corr)

def orbit_tables(R):
    result=[];incs=0;triples=0;omegas=0
    labels=list(R.labels())
    for J,w,K,images,fixed,omega in labels:
        l=len(K);p=(len(R.roots)-len(fixed))//2
        JS={R.base[j] for j in J}
        for xi in omega:
            assert xi in fixed
            assert xi in JS or opp(xi) in JS
            assert all(R.pair(xi,d)==0 for d in fixed if d not in (xi,opp(xi)))
            assert any(vadd(a,b)==xi and (a,b) in R._brackets and R.pair(a,b)==-1 and vsub(a,b) not in R.co for a,b in images.items())
        omegas+=len(omega)
        middle={}
        for a in R.roots:
            if a in K or opp(a) in K:continue
            m=[R.pair(a,b) for b in K]
            if any(x%2 for x in m):
                continue
            if a in fixed:
                assert all((a,opp(b)) not in R._brackets for b in K)
                continue
            assert sum(map(abs,m))==2
            h=next(i for i,x in enumerate(m) if x)
            b=K[h];xi=vsub(a,scale(m[h]//2,b))
            assert xi in fixed and middle.get(xi,b)==b
            assert R._brackets[vadd(xi,b),opp(b)]==xi
            assert (xi,opp(b)) not in R._brackets
            assert R._brackets[vsub(xi,b),b]==xi
            assert vadd(R.co[xi],R.co[b])==scale(2,R.co[vadd(xi,b)])
            middle[xi]=b
        triples+=len(middle)
        singles=fixed-set(middle)
        for xi,b in middle.items():
            for d in singles:
                if vadd(xi,d) in R.co:assert middle[vadd(xi,d)]==b
                for shift in (b,opp(b)):
                    v=vadd(xi,shift)
                    t=vadd(v,d)
                    while t in R.co:
                        assert middle[vsub(t,shift)]==b
                        t=vadd(t,d)
                    mid=R._brackets.get((xi,d))
                    assert R._brackets.get((v,d))==(vadd(mid,shift) if mid else None)
            for e,c in middle.items():
                if xi not in (e,opp(e)):assert R.pair(xi,e)==0
                if b!=c:
                    for g in (vadd(xi,b),vsub(xi,b),b,opp(b)):
                        for h in (vadd(e,c),vsub(e,c),c,opp(c)):
                            assert (g,h) not in R._brackets and g!=opp(h)
                elif e==opp(xi):
                    assert vadd(R.co[vadd(xi,b)],R.co[vadd(e,b)])==R.co[b]
                elif e!=xi:
                    assert R._brackets.get((vadd(xi,b),vsub(e,b)))==R._brackets.get((vadd(e,b),vsub(xi,b)))
        for a,b in combinations(singles,2):
            assert vadd(a,b) not in middle
        eta=vecsum([R.co[b] for b in K],R.n)
        for lam in R.mweights():
            if not any(lam[j] for j in J):
                assert dot(lam,eta)==dot(lam,R.eta)
        droot=vecsum([a for a in R.pos if a not in fixed],R.n)
        dwt=lin(droot,R.mat)
        assert {i for i,x in enumerate(dwt) if not x}==set(J)
        assert min(dwt)>=0 and R.dual(dwt)==dwt
        assert droot==vecsum([scale(sum(R.co[b]),b) for b in K],R.n)
        assert l==sum(not any(x[j] for j in J) for x in R.mweights())
        # toral rank from an independent product of simple reflection matrices
        word=[]
        for I in (R.indices,J):
            v=R.base
            while True:
                for i in sorted(I):
                    if min(v[i])>=0:
                        word.append(i)
                        v=tuple(vsub(z,scale(R.mat[j][i],v[i])) for j,z in enumerate(v))
                        break
                else:break
        row=[s(tuple(i+1 for i in sorted(J))) or '-',p,l,len(omega)]
        for mode in ('sc','ad'):
            alph,cor=R.isog(mode)
            cols=[]
            for e in R.base:
                v=e
                for i in reversed(word):v=vsub(v,scale(dot(v,cor[R.base[i]]),alph[R.base[i]]))
                cols.append(bits(vsub(e,v)))
            a=binary_rank(cols)
            rc=binary_rank([bits(alph[b]) for b in K])
            ra=binary_rank([bits(cor[b]) for b in K])
            assert ra+rc==l+a
            rank=R.adrank(K,mode)
            assert rank==p+a,(R.label,J,mode,rank,p,a)
            if mode=='sc':
                for z in middle:assert bits(cor[z])==bits(cor[middle[z]])
            row += [a,rc,ra,rank,p+l+len(omega)-rank]
        result.append(row)
        if not omega:
            for I,wp,Kp,imp,fip,om in labels:
                if om or not I<=J:continue
                incs+=1
                u=R.product(w,wp)
                assert all(R.action(u,b)==b for b in K)
                for xi in middle:
                    assert R.action(u,xi) in (xi,opp(xi))
                Ku=R.cascade([a for a in R.pos if a in fixed and R.action(u,a)==opp(a)])
                assert len(Ku)+l==len(Kp)
                assert len(fixed)-len(fip)==2*((len(R.roots)-len(fip))//2-p)
    return result,incs,triples,omegas

def minuscule(R):
    sizes=[]
    for i in range(R.n):
        if max(R.co[b][i] for b in R.pos)!=1:continue
        es=[b for b in R.pos if R.co[b][i]]
        q=R.eta[i]
        target=vecsum([b for b in R.K if R.co[b][i]],R.n)
        ways=0
        if q<=5:
            for S in combinations_with_replacement(es,q):
                if vsum(S)!=target:continue
                ways+=1
                assert all(R.pair(a,b)==0 and vadd(a,b) not in R.co and vsub(a,b) not in R.co for a,b in combinations(S,2))
            if R.label=='E7':assert (i+1,q,len(es),ways,len(R.eigenform(R.base[i])))==(7,3,27,45,56)
            if R.label[0] in 'BD' and i==R.n-1 and (R.label[0]=='B' or not R.n%2):
                assert ways==prod(range(1,R.n+1,2))
        sizes.append([i+1,q,len(es),ways if q<=5 else None])
    return sizes

def hilbert(R):
    if R.label not in ('A2','A3','G2','E7','B3','D4'):return None
    gens=R.mweights()
    D=R.G+len(R.K)
    maxq=10 if R.label!='E7' else 4
    dims=[0]*(maxq+1)
    for v in product(*(range(1+maxq//dot(x,R.eta)) for x in gens)):
        wt=lin(v,gens)
        q=dot(wt,R.eta)
        if q<=maxq:
            val=R.dim(wt)
            assert val.denominator==1
            dims[q]+=int(val)
    num=dims[:]
    for _ in range(D):
        num=[a-(num[i-2] if i>=2 else 0) for i,a in enumerate(num)]
    if R.label=='A2':assert num==[1,0,4,0,1,0,0,0,0,0,0]
    if R.label in ('A3','G2'):assert num==[1,0,13,0,28,0,13,0,1,0,0]
    if R.label=='E7':assert dims[3]==56
    return dims

if __name__=='__main__':
    from pathlib import Path
    out={}
    for label in labels():
        R=Roots(label)
        c=degrees(R)
        rows,inc,tri,om=orbit_tables(R)
        out[label]=dict(N=R.G,r=len(R.K),d=R.eta,k=[s(R.co[b]) for b in R.K],negative4=c,labels=rows,inclusions=inc,triples=tri,omega=om,minuscule=minuscule(R),dims=hilbert(R))
        print(label,'N,r',R.G,len(R.K),'corr',c,'labels',len(rows),'inclusions',inc,'triples',tri,'omega',om,'d',R.eta,flush=True)
    Path('root-checks.json').write_text(json.dumps(out,indent=1)+'\n')
    print('TOTAL',len(out),'types',sum(len(d['labels']) for d in out.values()),'labels',sum(d['inclusions'] for d in out.values()),'inclusions',sum(d['triples'] for d in out.values()),'triples')


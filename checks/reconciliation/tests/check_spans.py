"""Tangent spans in 9.1, 9.5 and 9.7. Start at the cascade and close under
all coefficients of the root subgroups using torus weight separation.
"""
import sys
sys.dont_write_bytecode=True
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'independent'/'tests'))
from check_quotients import *
from collections import Counter
from math import comb

def bininter(A,B):
    return basis(xsum(A[i] for i in set_bits(z) if i<len(A)) for z in dependencies(A+B))
def binary_image(w,ys):return xsum(bits(ys[j]) for j in set_bits(w))
@lru_cache(None)
def root_span(label,b0):
    R=root_system(label)
    # Assemble every reachable root line, and the toral space, by actual group action.
    done=set()
    todo={b0};tor=()
    while todo:
        b=todo.pop()
        if b in done:continue
        done.add(b)
        new=basis(tor+(bits(R.co[b]),))
        if new!=tor:
            tor=new
            todo.update(a for a in R.roots if any((bits(R.wt[a])&u).bit_count()%2 for u in tor))
        for a in R.roots:
            if a==opp(b):
                todo.add(a)
            elif a!=b:
                p=0
                while vsub(b,scale(p+1,a)) in R.co:p+=1
                j=1
                while (y:=vadd(b,scale(j,a))) in R.co:
                    if comb(p+j,j)&1:todo.add(y)
                    j+=1
        todo-=done
    return frozenset(done),tor
@lru_cache(None)
def info(label):
    R=root_system(label)
    full=2*R.G+R.n
    central=orthogonal([bits(e) for e in R.mat],R.n)
    dom=[b for b in R.pos if min(R.wt[b])>=0]
    assert len(dom)==(2 if label[0] in 'BCFG' else 1)
    fullset={}
    for b in dom:
        W,T=root_span(label,b)
        d=len(W)+len(T)
        if b==R.pos[-1] or label=='G2':assert d==full
        if b!=R.pos[-1] and label[0] in 'BF':
            assert d==R.dim(R.wt[b])==(26 if label[0]=='F' else 2*R.n+1)
            assert len(T)==(2 if label[0]=='F' else 1)
            assert all(binary_rank(T+(v,))==len(T) for v in central)
        fullset[b]=(W,T)
    data=[]
    for J,w,K,act,fixed,om in R.labels():
        if om:continue
        S=set();tor=()
        for b in K:
            W,T=root_span(label,b)
            S.update(W)
            tor=basis(tor+T)
        if S:assert any(S==W and tor==T for W,T in fullset.values())
        if not K:assert not S and not tor
        elif len(S)+len(tor)<full:
            assert label[0] in 'BCF'
            if label[0] in 'BF':
                assert len(K)==1
                if label[0]=='B':assert R.G-len(fixed)//2+1==2*R.n
        if K==R.K:assert len(S)+len(tor)==full
        data.append((tuple(sorted(j+1 for j in J)),K,tor,len(S),tuple(sorted(fixed))))
    return data

def lattices(names,power):
    # Start with simply connected derived group, possibly a product.
    groups=[root_system(q) for q in names];n=sum(R.n for R in groups)
    rx=[];ry=[];allforms=[];start=0;off=0;segments=[]
    for R in groups:
        rx.extend(pad(R.wt[a],start,n) for a in R.roots)
        ry.extend(pad(R.co[a],start,n) for a in R.roots)
        col=lambda a:off+R.rootcols[a]
        allforms.append([(tuple(map(col,K)),tuple(v<<start for v in Tor),tuple(map(col,fi)),len(fi)//2+len(R.K)-len(K))
                     for J,K,Tor,t,fi in info(R.label)])
        segments.append(((1<<R.n)-1)<<start)
        start+=R.n;off+=len(R.roots)
    spans=list(product(*allforms));c=Counter()
    def visit(xx,yy,sy,depth):
        cen=orthogonal([bits(v) for v in xx],n)
        for space in subspaces(cen):
            if depth and not space:continue
            cy,cx=half_change(n,space)
            X=[cx(v) for v in xx];Y=[cy(v) for v in yy];Z=[cy(v) for v in sy]
            C=basis(dependencies([bits(v) for v in Z]))
            c['forms']+=1
            if depth:c['higher_steps']+=1
            for f in spans:
                c['tests']+=1
                K=tuple(i for k,_,_,_ in f for i in k)
                W=tuple(v for _,t,_,_ in f for v in t)
                fi=tuple(i for _,_,q,_ in f for i in q)
                dim=sum(d for _,_,_,d in f)
                # Y^- and P_w from saturated spans of the moving coroots and roots.
                V=tuple(bits(v) for v in saturate(Y[i] for i in K))
                U=tuple(bits(v) for v in saturate(X[i] for i in K))
                assert len(V)==len(U)==len(K)
                corank=binary_rank(V+tuple(bits(Y[i]) for i in fi))-len(V)
                tangent=len(fi)+corank
                assert tangent>=dim and (corank==0)==(tangent==dim)
                even={i for i in fi if binary_rank(U+(bits(X[i]),))==len(U)}
                assert len(even)<=dim and (len(even)==len(fi))==(len(even)==dim)
                c['smooth_varieties']+=int(corank==0)
                c['smooth_spectra']+=int(len(even)==len(fi))
                c['different']+=int((corank==0)!=(len(even)==len(fi)))
                C0=bininter(W,C)
                assert len(C0)==intersection(W,C)
                if C0:
                    c['nonzero_intersections']+=1
                    if any(sum(bool(v&m) for m in segments)>1 for v in C0):c['diagonal_intersections']+=1
                for mask in segments:
                    assert binary_rank(W+tuple(v&mask for v in C0))==len(W)
                # Residual intersection is zero iff the rank on W is unchanged.
                lift,_=half_change(n,C0)
                A=[lift(v) for v in unit(n)]
                assert binary_rank(binary_image(v,A) for v in W)==len(W)-len(C0)
                assert binary_rank(binary_image(v,Z) for v in W)==len(W)-len(C0)
                # The moving central translations already contribute directions in W.
                move=tuple(bits(v) for v in saturate(ry[i] for i in K))
                H=bininter(move,C)
                assert binary_rank(C0+H)==len(C0)
                c['smaller_translation_kernel']+=int(len(H)<len(C0))
            if depth<power and space:visit(X,Y,Z,depth+1)
    visit(rx,ry,unit(n),0)
    return dict(c)
if __name__=='__main__':
    cases=[((name,),2 if name in ['A3','A7','D5','D7'] else 0) for name in labels()]
    cases.extend([(tuple(names),int(more)) for names,more in [
       (['A1','B3'],0),(['A3','B3','C3'],1),(['A1','B3','D4'],0),(['D4','D4'],0),
       (['B2','B3','B4'],0),(['C2','C3','C4'],0),(['C3','D4','E7'],0),(['C3','F4'],0)]])
    all_cases={'+'.join(ns):lattices(ns,p) for ns,p in cases}
    details={name:[dict(J=J,cascade=len(K),root_lines=s,toral=len(T),span=s+len(T))
                   for J,K,T,s,fi in info(name)] for name in labels()}
    print(json.dumps(dict(totals=dict(sum((Counter(r) for r in all_cases.values()),Counter())),counts=all_cases,labels=details),indent=1))


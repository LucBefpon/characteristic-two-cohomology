"""Check diagonal central quotients and torus factors by actual restricted cochains."""
from cochains import test_datum
from root_tests import root_data,dot,mul,sub
from itertools import product
def datum(factors,torus=0):
    rank=sum(k for _,k in factors)
    dim=rank+torus
    roots=set()
    char={(0,)*dim:(0,)*dim}
    co={}
    start=0
    for f,k in factors:
        S,B,h=root_data(f,k)
        def pad(v):return (0,)*start+tuple(v)+(0,)*(dim-k-start)
        todo=S[:]
        while todo:
            x=todo.pop()
            if pad(x) in roots:continue
            roots.add(pad(x))
            a=[dot(x,b) for b in B]
            w=[t//l for t,l in zip(a,h)]
            c=[2*z*l//dot(x,a) for z,l in zip(x,h)]
            assert dot(w,c)==2
            char[pad(x)]=pad(w)
            co[pad(x)]=pad(c)
            for i,m in enumerate(w):
                if m:todo.append(sub(x,mul(m,S[i])))
        start+=k
    return rank,dim,roots,char,co
def quotient(datum,m,v):
    rank,dim,roots,char,co=datum
    assert len(v)==dim and 1 in v
    j=v.index(1)
    def qc(x):
        assert not dot(x,v)%m
        return tuple(dot(x,v)//m if i==j else t for i,t in enumerate(x))
    def qd(y):
        return tuple(y[j]*m if i==j else z-v[i]*y[j] for i,z in enumerate(y))
    newc={x:qc(w) for x,w in char.items()}
    newd={x:qd(w) for x,w in co.items()}
    for x in roots:
        for y in roots:
            assert dot(newc[x],newd[y])==dot(char[x],co[y])
    return rank,dim,roots,newc,newd
def run(name,D):
    r,n,roots,char,co=D
    results.append(test_datum(name,n,r,roots,char.get,co.get))
if __name__=='__main__':
    results=[]
    for n in range(2,8):
        A=[('A',n-1)]
        run('GL'+str(n),quotient(datum(A,1),n,tuple(range(1,n))+(-1,)))
        for m in range(2,n):
            if n%m==0:run(f'SL{n}/mu{m}',quotient(datum(A),m,tuple(range(1,n))))
    for a in (4,5,6):
        D=datum([('D',a)])
        for v in product(range(2),repeat=a):
            if 1 in v and all(not dot(x,v)%2 for x in D[3].values()):
                run(f'D{a}/mu2({v})',quotient(D,2,v))
    for factors in [[('A',1)]*2,[('A',1)]*3,[('C',2),('A',1)],[('C',2),('C',2)],[('A',3),('A',1)],[('A',3),('A',3)],[('D',4),('A',1)],[('B',3),('C',2)]]:
        rank=sum(r for _,r in factors)
        D=datum(factors)
        for v in product(range(2),repeat=rank):
            if sum(v)<2 or any(dot(x,v)%2 for x in D[3].values()):continue
            start=0;active=0
            for _,m in factors:
                if any(v[start:start+m]):active+=1
                start+=m
            if active<2:continue
            name=''.join(f+str(n) for f,n in factors)
            run(name+f'/diag{v}',quotient(D,2,v))
            run(name+f'T/diag{v}',quotient(datum(factors,1),2,v+(1,)))
    run('A1^3/mu2^2',quotient(quotient(datum([('A',1)]*3),2,(1,1,0)),2,(0,1,1)))
    run('A3^2/diag-mu4',quotient(datum([('A',3)]*2),4,(1,2,3,1,2,3)))
    run('A3^2/anti-mu4',quotient(datum([('A',3)]*2),4,(1,2,3,-1,-2,-3)))
    run('T3',datum([],3))
    print('TOTAL',len(results),*map(sum,zip(*results)))

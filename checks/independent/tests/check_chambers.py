"""Test the ambient-chamber choice and the degree comparison at lines 1687–1696.
An exact lexicographic infinitesimal perturbation avoids numerical wall tests.
"""
from root_data import *
from collections import Counter
from pathlib import Path
import json

def apply(R,w,wt):
    # w is involutive. Evaluate the character on w of each simple coroot.
    return tuple(dot(wt,R.co[r]) for r in w)
def dominant(R,wt,rhoJ,sign):
    # wt + epsilon (2 rho_J) + epsilon^2 (sign rho).
    x,y,z=wt,rhoJ,(sign,)*R.n
    length=0
    while True:
        for i in range(R.n):
            t=(x[i],y[i],z[i])
            assert t!=(0,0,0)
            if t<(0,0,0):break
        else:break
        x,y,z=(vsub(a,scale(a[i],R.mat[i])) for a in (x,y,z))
        length+=1
        assert length<=len(R.pos)
    assert min(x)>=0
    return x,length

def test(R):
    answer=Counter()
    answer['systems']=1
    for Jbits in range(1<<R.n):
        J=tuple(j for j in range(R.n) if Jbits>>j&1)
        pos=[a for a in R.pos if not R.support[a]&~Jbits]
        w=R.wlong(frozenset(J))
        assert all(R.action(w,a)==R.cascade_action(R.cascade(pos),a) for a in R.base)
        eta=vecsum([R.co[b] for b in R.cascade(pos)],R.n)
        # The projection (1-w_J) omega_i for one i per opposition orbit
        # supplies a nonzero actual lattice weight on each self-dual extreme ray.
        rays=sorted({vsub(R.base[j],apply(R,w,R.base[j])) for j in J})
        assert len(rays)==len(R.cascade(pos))
        assert all(min(ray[i] for i in J)>=0 and any(ray) for ray in rays)
        assert all(dot(u,v)==0 for a,b in combinations(rays,2)
                   for u,v in [(tuple(a[j] for j in J),tuple(b[j] for j in J))])
        rhoJ=vecsum([R.wt[a] for a in pos],R.n)
        assert all(rhoJ[j]==2 for j in J)
        answer['Levis']+=1
        answer['rays']+=len(rays)
        weights=set()
        for mask in range(1<<len(rays)):
            active=[r for j,r in enumerate(rays) if mask>>j&1]
            # Equal and unequal coefficients. Include zero and all faces.
            for cs in {(1,)*len(active),tuple(range(1,len(active)+1)),tuple(range(len(active),0,-1))}:
                weights.add(vecsum([scale(c,r) for c,r in zip(cs,active)],R.n))
        for lam in sorted(weights):
            assert apply(R,w,lam)==opp(lam)
            assert all(lam[j]>=0 for j in J)
            if any(lam) and any(lam[j]==0 for j in J):answer['nonzero_on_Levi_wall']+=1
            if len({lam[j] for j in J if lam[j]})>1:answer['unequal_positive_labels']+=1
            if min(lam)<0:answer['outside_initial_ambient_chamber']+=1
            answer['Levi_weight_pairs']+=1
            dd=dot(lam,eta)
            both=[dominant(R,lam,rhoJ,sgn) for sgn in (1,-1)]
            assert both[0][0]==both[1][0]
            for high,length in both:
                assert R.dual(high)==high and dot(high,R.eta)==dd,(R.label,J,lam,high,dd)
                answer['chambers_tested']+=1
                answer['reflection_steps']+=length
    return answer

if __name__=='__main__':
    data={};counts=Counter()
    for label in labels():
        ans=test(Roots(label))
        print(label,ans['Levis'],ans['Levi_weight_pairs'],ans['chambers_tested'],flush=True)
        data[label]=dict(ans)
        counts.update(ans)
    print(counts)
    Path('chamber-checks.json').write_text(json.dumps(dict(totals=counts,by_type=data),indent=2)+'\n')


"""Check all coefficient parities of the root-group actions used at 2400–16."""
from math import comb
from collections import Counter
from functools import lru_cache
from contextlib import redirect_stdout
from io import StringIO
from root_tests import check,add,sub,neg,mul
stats=Counter()
def inspect(name,roots,pos,models,labels,cascade,bracket,scalar):
    stats['systems']+=1
    @lru_cache(None)
    def terms(a,x):
        # Ad(x_a(t)) E_x, with index giving the formal power of t.
        # Opposite roots, treated separately, also have a toral term.
        assert a!=neg(x)
        if a==x:return ((0,x),)
        p=0
        while sub(x,mul(p+1,a)) in roots:p+=1
        j=0
        result=[]
        while (y:=add(x,mul(j,a))) in roots:
            if comb(p+j,j)%2:result.append((j,y))
            j+=1
        assert ((1,add(x,a)) in result)==bracket(a,x)
        return tuple(result)
    for J in labels:
        K,w,omega,triples,*_=models[J]
        fixed={x for x in roots if w[x]==x}
        singles=fixed-triples.keys()
        for a in singles:
            if a not in pos:continue
            for x in singles:
                if x==neg(a):
                    # The only terms are E_{-a}, h_a, E_a. a is fixed.
                    assert w[a]==a
                else:
                    for j,y in terms(a,x):
                        assert y in singles,(name,J,a,x,j,y)
                        if j>1:stats['higher_singleton_terms']+=1
                stats['singleton_strings']+=1
            for b in K:
                for e in (b,neg(b)):assert terms(a,e)==((0,e),)
            for x,b in triples.items():
                for j,y in terms(a,x):
                    assert triples.get(y)==b
                    if j>1:stats['higher_middle_terms']+=1
                for e in (b,neg(b)):
                    lhs=terms(a,add(x,e))
                    rhs=tuple((j,add(y,e)) for j,y in terms(a,x))
                    assert lhs==rhs,(name,J,a,x,b,lhs,rhs)
                    assert bracket(neg(e),add(x,e))
                    stats['shift_strings']+=1
                    if len(lhs)>1:stats['nonconstant_shifts']+=1
        for I in labels:
            if not I<J:continue
            stats['strict']+=1
            wp=models[I][1]
            assert all(wp[b]==neg(b) for b in K)
            moving=[x for x in pos if x in fixed and wp[x]==neg(x)]
            Ku=cascade(moving)
            assert len(K)+len(Ku)==len(models[I][0])
            for x,b in triples.items():
                stats['middle_in_intervals']+=1
                if wp[x]==x:
                    for c in Ku:
                        assert terms(x,neg(c))==((0,neg(c)),)
                        stats['fixed_root_tests']+=1
                else:
                    assert wp[x]==neg(x)
                    for y in (add(x,b),sub(x,b)):
                        assert wp[y]==neg(y)
                        stats['negated_shift_tests']+=1
if __name__=='__main__':
    for f,n in [('A',1),('B',2),('C',2),('D',4),('E',6),('F',4),('G',2)]:
        for r in range(n,9 if f not in 'FG' else n+1):
            old=stats.copy()
            with redirect_stdout(StringIO()):
                check(f,r,inspect)
            print(f+str(r),dict(stats-old))
    print('TOTAL',dict(stats))

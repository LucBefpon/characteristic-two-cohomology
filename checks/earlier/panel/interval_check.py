#!/usr/bin/env python3
"""R3 scratch: brute-force test of the root-theoretic claim in Cor. 9.4 (cor:interval):
for labels I ⊂ J, w=w0 w_J, u=w_J w_I, every middle root xi (fixed by w, xi±beta roots, beta in K) has u xi = ± xi."""
import itertools
from roots_check import RS, cascade, Omega

def labels(R):
    n = R.n; w0 = R.longest(); opp = {}
    for i in range(n):
        img = R.act(w0, R.simple[i]); opp[i] = [k for k in range(n) if img[k] == -1][0]
    orbits = sorted({tuple(sorted({i, opp[i]})) for i in range(n)})
    res = []
    for mask in itertools.product([0, 1], repeat=len(orbits)):
        J = sorted(i for o, m in zip(orbits, mask) if m for i in o)
        wJ = R.longest(J) if J else R.ident(); w = R.mul(w0, wJ)
        if not all(R.act(w, R.simple[i]) == R.simple[i] for i in J): continue
        if Omega(R, w): continue
        res.append((J, w, wJ))
    return res

for typ, n in [('B',3),('B',4),('B',5),('C',3),('C',4),('C',5),('F',4),('G',2),('D',5),('A',5)]:
    R = RS(typ, n); L = labels(R); bad = 0; tested = 0; triples = 0
    for (J, w, wJ) in L:
        neg = [r for r in R.roots if R.act(w, r) == tuple(-x for x in r)]
        K = cascade(R, neg)
        fixed = [r for r in R.roots if R.act(w, r) == r]
        middle = [(xi, b) for xi in fixed for b in K
                  if tuple(x+y for x, y in zip(xi, b)) in R.rootset]
        # each middle root has a unique partner, and xi-b is a root too
        part = {}
        for xi, b in middle:
            assert tuple(x-y for x, y in zip(xi, b)) in R.rootset
            assert xi not in part, "non-unique partner"
            part[xi] = b
        for (I, w2, wI) in L:
            if not set(I) < set(J): continue
            u = R.mul(wJ, wI)
            assert R.mul(u, u) == R.ident()
            # u acts as w' = w0 w_I on fixed roots
            for xi in fixed:
                assert R.act(u, xi) == R.act(w2, xi)
            for xi in part:
                tested += 1
                ux = R.act(u, xi)
                if ux != xi and ux != tuple(-x for x in xi): bad += 1
        triples += len(part)
    print(f"{typ}{n}: labels={len(L)} middle-root incidences={triples} tests={tested} violations={bad}")

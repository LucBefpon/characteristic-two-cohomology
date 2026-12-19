#!/usr/bin/env python3
"""R3 scratch, second pass: finite checks of root-theoretic steps used in 8.7, 9.3, 9.4, 9.7.
A finite check, not a proof."""
import itertools
from fractions import Fraction
from roots_check import RS, cascade, rank_mod2, Omega

def neg(r): return tuple(-x for x in r)
def add(x, y): return tuple(a+b for a, b in zip(x, y))

def coroot_coords(R, b):
    q = R.ip(b, b)
    cv = [Fraction(b[k])*R.ip(R.simple[k], R.simple[k])/q for k in range(R.n)]
    assert all(c.denominator == 1 for c in cv)
    return [int(c) for c in cv]

def data(R):
    n = R.n; w0 = R.longest(); opp = {}
    for i in range(n):
        img = R.act(w0, R.simple[i]); opp[i] = [k for k in range(n) if img[k] == -1][0]
    orbits = sorted({tuple(sorted({i, opp[i]})) for i in range(n)})
    res = {}
    for mask in itertools.product([0, 1], repeat=len(orbits)):
        J = tuple(sorted(i for o, m in zip(orbits, mask) if m for i in o))
        wJ = R.longest(list(J)) if J else R.ident()
        w = R.mul(w0, wJ)
        if not all(R.act(w, R.simple[i]) == R.simple[i] for i in J): continue
        res[J] = w
    return opp, orbits, res

def run(typ, n):
    R = RS(typ, n); N = len(R.pos)
    opp, orbits, res = data(R)
    stats = dict(iso=0, rkCA=0, pairs=0, short=0)
    labels = {}
    for J, w in res.items():
        PhiJ = [r for r in R.roots if all(r[k] == 0 for k in range(n) if k not in J)]
        negd = [r for r in R.roots if R.act(w, r) == neg(r)]
        K = cascade(R, negd); l = len(K)
        Om = Omega(R, w)
        # --- 9.3: each positive xi in Omega is a simple root of J, isolated in Phi_J, opposition-fixed
        for xi in Om:
            if not R.is_pos(xi): continue
            assert xi in [R.simple[i] for i in J], (typ, n, J, xi)
            i = [k for k in J if R.simple[k] == xi][0]
            assert opp[i] == i
            assert all(R.ip(xi, r) == 0 for r in PhiJ if r not in (xi, neg(xi)))
            stats['iso'] += 1
        Jeff = tuple(i for i in J if R.simple[i] not in Om)
        assert Jeff in res and len(Omega(R, res[Jeff])) == 0, (typ, n, J, Jeff)
        NJ = len(PhiJ)//2; rJ = len([o for o in orbits if not set(o) <= set(J)])
        NJe = len([r for r in R.pos if all(r[k] == 0 for k in range(n) if k not in Jeff)])
        rJe = len([o for o in orbits if not set(o) <= set(Jeff)])
        assert (N-NJe) + rJe == (N-NJ) + rJ + len(Om)
        if not Om: labels[J] = w
        # --- 8.7 / Lemma 5.1 input: rk C + rk A = l + a (mod-2 ranks), sc and ad lattices
        for lat in ('sc', 'ad'):
            if lat == 'sc':   # P = weight lattice, omega-coordinates
                Cm = [[R.pair(b, R.simple[j]) for j in range(n)] for b in K]              # beta in omega coords
                Am = [coroot_coords(R, b) for b in K]                                     # <omega_i, beta^vee>
                rows = [[(1 if k == j else 0) - c for k, c in enumerate(coroot_coords(R, R.act(w, R.simple[j])))] for j in range(n)]
            else:             # P = root lattice, simple-root coordinates
                Cm = [list(b) for b in K]
                Am = [[R.pair(R.simple[i], b) for i in range(n)] for b in K]
                rows = [[R.simple[i][k] - R.act(w, R.simple[i])[k] for k in range(n)] for i in range(n)]
            Cm = [[int(x) for x in row] for row in Cm]; Am = [[int(x) for x in row] for row in Am]
            a = rank_mod2(rows) if rows else 0
            rc = rank_mod2(Cm) if Cm else 0; ra = rank_mod2(Am) if Am else 0
            assert rc + ra == l + a, (typ, n, J, lat, rc, ra, l, a)
            stats['rkCA'] += 1
        # --- 9.7: if all cascade roots are short in B_n / F_4 there is exactly one
        if typ in 'BF' and K and all(R.ip(b, b) < R.long_sq() for b in K):
            assert len(K) == 1; stats['short'] += 1
    # --- 9.4: for labels I subset J: u = w_J w_I acts on Phi_J as w' ; Omega_M(u) empty; p, r add
    for I, wI in labels.items():
        for J, wJl in labels.items():
            if not (set(I) < set(J)): continue
            u = R.mul(R.longest(list(J)), R.longest(list(I)) if I else R.ident())
            assert R.mul(wJl, u) == wI
            PhiJ = [r for r in R.roots if all(r[k] == 0 for k in range(n) if k not in J)]
            assert all(R.act(u, r) == R.act(wI, r) for r in PhiJ)
            # Omega of u inside Phi_J
            from roots_check import struct_odd
            for g in PhiJ:
                ug = R.act(u, g)
                if ug in (g, neg(g)): continue
                assert not struct_odd(R, g, ug)
            fixedI = [r for r in R.roots if R.act(wI, r) == r]; fixedJ = [r for r in R.roots if R.act(wJl, r) == r]
            pI = (len(R.roots)-len(fixedI))//2; pJ = (len(R.roots)-len(fixedJ))//2
            pu = (len(PhiJ) - len([r for r in PhiJ if R.act(u, r) == r]))//2
            rI = len([o for o in orbits if not set(o) <= set(I)]); rJ = len([o for o in orbits if not set(o) <= set(J)])
            negu = [r for r in PhiJ if R.act(u, r) == neg(r)]
            ru = len(cascade(R, negu))
            assert pI == pJ + pu and rI == rJ + ru, (typ, n, I, J)
            stats['pairs'] += 1
    print(f"{typ}{n}: conditions-1 sets={len(res)} labels={len(labels)} isolated-node checks={stats['iso']} "
          f"rkC+rkA checks={stats['rkCA']} label pairs={stats['pairs']} short-cascade cases={stats['short']}  OK")

if __name__ == '__main__':
    for typ, n in [('A',1),('A',2),('A',3),('A',4),('A',5),('A',6),('B',2),('B',3),('B',4),('B',5),('C',3),('C',4),('C',5),
                   ('D',4),('D',5),('D',6),('G',2),('F',4),('E',6),('E',7),('E',8)]:
        run(typ, n)

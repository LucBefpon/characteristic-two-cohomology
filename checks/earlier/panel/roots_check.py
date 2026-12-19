#!/usr/bin/env python3
"""R3 scratch: root-system sanity checks for Sections 8-9 (labels, Omega(w), dimensions).
Independent brute-force reconstruction; a finite check, not a proof."""
import itertools, sys
from fractions import Fraction

def cartan(typ, n):
    A = [[0]*n for _ in range(n)]
    for i in range(n):
        A[i][i] = 2
    def edge(i, j, aij=-1, aji=-1):
        A[i][j] = aij; A[j][i] = aji
    if typ == 'A':
        for i in range(n-1): edge(i, i+1)
    elif typ == 'B':   # alpha_n short ; <alpha_{n-1}, alpha_n^vee> = -2
        for i in range(n-1): edge(i, i+1)
        A[n-2][n-1] = -2; A[n-1][n-2] = -1
    elif typ == 'C':   # alpha_n long ; <alpha_n, alpha_{n-1}^vee> = -2
        for i in range(n-1): edge(i, i+1)
        A[n-2][n-1] = -1; A[n-1][n-2] = -2
    elif typ == 'D':
        for i in range(n-2): edge(i, i+1)
        edge(n-3, n-1)
    elif typ == 'E':
        # Bourbaki: 1-3-4-5-6-7-8, 2-4
        chain = [0, 2, 3, 4, 5, 6, 7][:n-1]
        for a, b in zip(chain, chain[1:]): edge(a, b)
        edge(1, 3)
    elif typ == 'F':   # 1-2=>3-4, alpha_1,alpha_2 long
        edge(0, 1); edge(2, 3)
        A[1][2] = -2; A[2][1] = -1
    elif typ == 'G':   # alpha_1 short, alpha_2 long: <alpha_2,alpha_1^vee> = -3
        A[0][1] = -1; A[1][0] = -3
    return A
# convention: A[i][j] = <alpha_i, alpha_j^vee>

class RS:
    def __init__(self, typ, n):
        self.typ, self.n = typ, n
        A = self.A = cartan(typ, n)
        # symmetrizer: d_j (alpha_i,alpha_j) = A[i][j]*d_j with d_j=(alpha_j,alpha_j)/2
        d = [None]*n; d[0] = Fraction(1)
        changed = True
        while changed:
            changed = False
            for i in range(n):
                for j in range(n):
                    if i != j and A[i][j] != 0 and d[i] is not None and d[j] is None:
                        # A[i][j]*d[j] = A[j][i]*d[i]
                        d[j] = Fraction(A[j][i], A[i][j]) * d[i]; changed = True
        m = min(d); d = [x/m for x in d]
        self.d = d
        self.B = [[A[i][j]*d[j] for j in range(n)] for i in range(n)]  # (alpha_i,alpha_j)
        # roots
        simple = [tuple(1 if k == i else 0 for k in range(n)) for i in range(n)]
        roots = set(simple); frontier = list(simple)
        while frontier:
            new = []
            for r in frontier:
                for i in range(n):
                    s = self.refl_simple(r, i)
                    if s not in roots:
                        roots.add(s); new.append(s)
            frontier = new
        self.roots = sorted(roots)
        self.rootset = roots
        self.pos = [r for r in self.roots if all(c >= 0 for c in r)]
        self.simple = simple
    def ip(self, x, y):
        return sum(x[i]*self.B[i][j]*y[j] for i in range(self.n) for j in range(self.n))
    def pair(self, x, a):  # <x, a^vee>
        return 2*self.ip(x, a)/self.ip(a, a)
    def refl_simple(self, r, i):
        c = sum(r[k]*self.A[k][i] for k in range(self.n))
        return tuple(r[k] - (c if k == i else 0) for k in range(self.n))
    def refl(self, x, a):
        c = self.pair(x, a)
        return tuple(x[k] - c*a[k] for k in range(self.n))
    # Weyl elements as matrices acting on simple-root coordinates (columns = images of simple roots)
    def ident(self):
        return [list(s) for s in self.simple]  # w[i] = image of alpha_i
    def act(self, w, x):
        return tuple(sum(x[i]*w[i][k] for i in range(self.n)) for k in range(self.n))
    def mul(self, w1, w2):  # w1 after w2
        return [list(self.act(w1, tuple(w2[i]))) for i in range(self.n)]
    def longest(self, J=None):
        J = list(range(self.n)) if J is None else list(J)
        w = self.ident()
        while True:
            for i in J:
                img = self.act(w, self.simple[i])
                if all(c >= 0 for c in img):
                    # w := w * s_i
                    si = [list(self.refl_simple(self.simple[k], i)) for k in range(self.n)]
                    w = self.mul(w, si)
                    break
            else:
                return w
    def is_pos(self, r): return all(c >= 0 for c in r)
    def long_sq(self): return max(self.ip(r, r) for r in self.roots)

def components(R, roots):
    roots = list(roots); comps = []; seen = set()
    for r in roots:
        if r in seen: continue
        comp = {r}; stack = [r]
        while stack:
            x = stack.pop()
            for y in roots:
                if y not in comp and R.ip(x, y) != 0:
                    comp.add(y); stack.append(y)
        seen |= comp; comps.append(comp)
    return comps

def cascade(R, roots):
    """Kostant cascade of a closed subsystem (given as set of roots, +/- closed) w.r.t. R's positivity."""
    K = []
    def rec(sub):
        for comp in components(R, sub):
            pos = [r for r in comp if R.is_pos(r)]
            if not pos: continue
            theta = max(pos, key=lambda r: sum(r))  # highest root: maximal height
            K.append(theta)
            rest = {r for r in comp if R.ip(r, theta) == 0}
            if rest: rec(rest)
    rec(set(roots))
    return K

def rank_mod2(rows):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][c] % 2: piv = i; break
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % 2:
                rows[i] = [(a+b) % 2 for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def struct_odd(R, g, dl):
    """[E_g,E_dl] nonzero mod 2 ?  N = ±(a+1), a = max{i: dl - i g root}."""
    s = tuple(x+y for x, y in zip(g, dl))
    if s not in R.rootset: return False
    a = 0
    while tuple(y-(a+1)*x for x, y in zip(g, dl)) in R.rootset: a += 1
    return (a+1) % 2 == 1

def Omega(R, w):
    Om = set()
    for g in R.roots:
        wg = R.act(w, g)
        if wg == g or wg == tuple(-x for x in g): continue
        if struct_odd(R, g, wg):
            Om.add(tuple(x+y for x, y in zip(g, wg)))
    return Om

def analyse(typ, n, lattice='sc', verbose=True):
    R = RS(typ, n); N = len(R.pos); A = R.A
    w0 = R.longest()
    opp = {}
    for i in range(n):
        img = R.act(w0, R.simple[i]); j = [k for k in range(n) if img[k] == -1][0]; opp[i] = j
    orbits = sorted({tuple(sorted({i, opp[i]})) for i in range(n)})
    out = []
    for mask in itertools.product([0, 1], repeat=len(orbits)):
        J = sorted(i for o, m in zip(orbits, mask) if m for i in o)
        wJ = R.longest(J) if J else R.ident()
        w = R.mul(w0, wJ)
        fixesJ = all(R.act(w, R.simple[i]) == R.simple[i] for i in J)
        if not fixesJ: continue
        # involution?
        assert R.mul(w, w) == R.ident()
        fixed = [r for r in R.roots if R.act(w, r) == r]
        neg = [r for r in R.roots if R.act(w, r) == tuple(-x for x in r)]
        p = (len(R.roots) - len(fixed))//2
        NJ = len([r for r in R.pos if all(r[k] == 0 for k in range(n) if k not in J)])
        assert len(fixed) == 2*NJ and p == N - NJ
        rJ = len([o for o, m in zip(orbits, mask) if not m])
        K = cascade(R, neg)
        assert len(K) == rJ, (K, rJ)
        # strong orthogonality
        for b1, b2 in itertools.combinations(K, 2):
            assert R.ip(b1, b2) == 0
            assert tuple(x+y for x, y in zip(b1, b2)) not in R.rootset
            assert tuple(x-y for x, y in zip(b1, b2)) not in R.rootset
        # w = product of cascade reflections
        for r in R.roots:
            x = r
            for b in K: x = R.refl(x, b)
            assert tuple(x) == R.act(w, r)
        # a(w): rank of 1-w on P/2P.  sc: P = weight lattice (basis fundamental weights);
        # ad: P = root lattice (basis simple roots).
        if lattice == 'ad':
            rows = [[(R.simple[i][k] - R.act(w, R.simple[i])[k]) for k in range(n)] for i in range(n)]
        else:
            # w on fundamental weights: coordinates of w(omega_i) in omega-basis = <w omega_i, alpha_j^vee>
            # use omega_i = sum_k Cinv[i][k] alpha_k ; avoid inverses: work with coroots:
            # (1-w) on P/2P has same rank as transpose (1-w^{-1}) on Y/2Y, Y = coroot lattice; w acts on coroots
            # alpha_j^vee by the dual root system.
            Rd = RS(typ, n).__class__.__new__(RS)
            # coroot coordinates: w(alpha_j^vee) expressed in simple coroots: use dual Cartan matrix
            rows = []
            for j in range(n):
                wa = R.act(w, R.simple[j])   # a root; its coroot in simple coroot coords:
                # (w alpha_j)^vee = 2 wa /(wa,wa) -> coefficients c_k*(alpha_k,alpha_k)/(wa,wa)
                q = R.ip(wa, wa)
                cv = [Fraction(wa[k])*R.ip(R.simple[k], R.simple[k])/q for k in range(n)]
                assert all(c.denominator == 1 for c in cv)
                rows.append([int((1 if k == j else 0) - cv[k]) for k in range(n)])
        a = rank_mod2(rows)
        Om = Omega(R, w)
        assert all(R.act(w, x) == x for x in Om)
        D_J = N - NJ + rJ
        dim = p + rJ + len(Om)
        Jeff = [i for i in J if R.simple[i] not in Om]
        out.append(dict(J=J, p=p, r=rJ, a=a, Om=len(Om), dim=dim, D_J=D_J, rk=p+a, f=dim-(p+a), Jeff=Jeff,
                        Kshort=[R.ip(b, b) < R.long_sq() for b in K]))
    if verbose:
        print(f"== {typ}{n} ({lattice})  N={N}  opposition orbits={[[i+1 for i in o] for o in orbits]}")
        for o in out:
            tag = 'LABEL' if o['Om'] == 0 else f"not a label -> face J\\Omega = {[i+1 for i in o['Jeff']]}"
            print(f"  J={[i+1 for i in o['J']]}: p={o['p']} r={o['r']} a={o['a']} |Om|={o['Om']} dim={o['dim']} "
                  f"D(J)={o['D_J']} rkD={o['rk']} f={o['f']}  {tag}")
        labs = [o for o in out if o['Om'] == 0]
        print(f"  #labels (orbits incl. trivial) = {len(labs)}; dims = {sorted(o['dim'] for o in labs)}")
    return R, out

if __name__ == '__main__':
    for typ, n in [('A',1),('A',2),('A',3),('A',4),('A',5),('C',2),('C',3),('C',4),('B',3),('B',4),
                   ('D',4),('D',5),('G',2),('F',4),('E',6),('E',7),('E',8)]:
        analyse(typ, n, 'sc')
    for typ, n in [('A',1),('A',3),('C',2),('C',3),('G',2)]:
        analyse(typ, n, 'ad')

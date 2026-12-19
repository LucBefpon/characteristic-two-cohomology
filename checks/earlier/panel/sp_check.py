#!/usr/bin/env python3
"""R3 scratch: direct F_2 matrix check of orbit-differential ranks rk(ad x) for square-zero x in sp_{2n}, sl_n, pgl_n,
to compare with p(w)+a(w) (Lemma 5.1, used in (8.x defect) and Prop 9.2). Finite check only."""
import itertools
from roots_check import rank_mod2

def mm(a, b):
    n = len(a); return [[sum(a[i][k]*b[k][j] for k in range(n)) % 2 for j in range(n)] for i in range(n)]
def add(a, b): return [[(x+y) % 2 for x, y in zip(r, s)] for r, s in zip(a, b)]
def flat(a): return [x for r in a for x in r]
def E(n, i, j):
    m = [[0]*n for _ in range(n)]; m[i][j] = 1; return m

def sp_basis(n):
    N = 2*n; B = []
    for i in range(n):
        for j in range(n):
            m = [[0]*N for _ in range(N)]; m[i][j] = 1; m[n+j][n+i] = 1; B.append(m)   # [[A,0],[0,A^T]]
    for i in range(n):
        for j in range(i, n):
            m = [[0]*N for _ in range(N)]; m[i][n+j] = 1; m[j][n+i] = 1; B.append(m)   # B symmetric
            m = [[0]*N for _ in range(N)]; m[n+i][j] = 1; m[n+j][i] = 1; B.append(m)   # C symmetric
    return B

def rk_ad(x, basis, modscalar=False):
    rows = []
    for b in basis:
        c = add(mm(x, b), mm(b, x)); rows.append(flat(c))
    r = rank_mod2(rows)
    if modscalar:
        n = len(x); I = flat([[1 if i == j else 0 for j in range(n)] for i in range(n)])
        r2 = rank_mod2(rows + [I]); r = r2 - 1   # rank of image modulo scalars
    return r

def spx(n, Bm):
    N = 2*n; x = [[0]*N for _ in range(N)]
    for i in range(n):
        for j in range(n): x[i][n+j] = Bm[i][j]
    return x

for n, cases in [(2, {'b1 (dim 4)': [[1,0],[0,0]], 'a2 (dim 4)': [[0,1],[1,0]], 'c2 (dim 6)': [[1,0],[0,1]]}),
                 (3, {'b1 (dim 6)': [[1,0,0],[0,0,0],[0,0,0]], 'a2 (dim 8)': [[0,1,0],[1,0,0],[0,0,0]],
                      'c2 (dim 10)': [[1,0,0],[0,1,0],[0,0,0]], 'b3 (dim 12)': [[1,0,0],[0,1,0],[0,0,1]]}),
                 (4, {'b1 (8)': [[1,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]], 'a2 (12)': [[0,1,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]],
                      'c2 (14)': [[1,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,0]], 'b3 (18)': [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,0]],
                      'a4 (16)': [[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]], 'c4 (20)': [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]})]:
    basis = sp_basis(n)
    assert rank_mod2([flat(b) for b in basis]) == 2*n*n+n
    for name, Bm in cases.items():
        x = spx(n, Bm); assert mm(x, x) == [[0]*(2*n)]*(2*n)
        print(f"sp_{2*n}: {name}: rk ad x = {rk_ad(x, basis)}")

# sl_n / gl_n / pgl_n : x = sum_{j<=s} E_{n+1-j, j}
for n in [2, 3, 4, 5, 6]:
    gl = [E(n, i, j) for i in range(n) for j in range(n)]
    sl = [E(n, i, j) for i in range(n) for j in range(n) if i != j] + [add(E(n, i, i), E(n, i+1, i+1)) for i in range(n-1)]
    for s in range(1, n//2+1):
        x = [[0]*n for _ in range(n)]
        for j in range(s): x[n-1-j][j] = 1
        print(f"n={n} rank s={s} (dim orbit {2*s*(n-s)}): rk ad on sl_n = {rk_ad(x, sl)}, on gl_n = {rk_ad(x, gl)}, on pgl_n = {rk_ad(x, gl, True)}")

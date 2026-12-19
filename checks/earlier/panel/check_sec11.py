#!/usr/bin/env python3
"""Independent verification of Section 11 root-system, cascade, degree,
minuscule cocycle, parabolic degree-2 cohomology, and E7 cubic claims."""

import itertools
from fractions import Fraction
import math

# Bourbaki Cartan matrices: A[i][j] = <alpha_i, alpha_j^vee> = 2(alpha_i, alpha_j)/(alpha_j, alpha_j)
def cartan_matrix(kind, r):
    C = [[0]*r for _ in range(r)]
    for i in range(r):
        C[i][i] = 2
    if kind == 'A':
        for i in range(r-1):
            C[i][i+1] = C[i+1][i] = -1
    elif kind == 'B':
        for i in range(r-2):
            C[i][i+1] = C[i+1][i] = -1
        if r >= 2:
            C[r-2][r-1] = -2  # <alpha_{r-1}, alpha_r^vee> = -2 (alpha_r short)
            C[r-1][r-2] = -1
    elif kind == 'C':
        for i in range(r-2):
            C[i][i+1] = C[i+1][i] = -1
        if r >= 2:
            C[r-2][r-1] = -1
            C[r-1][r-2] = -2  # <alpha_r, alpha_{r-1}^vee> = -2 (alpha_r long)
    elif kind == 'D':
        for i in range(r-3):
            C[i][i+1] = C[i+1][i] = -1
        if r >= 3:
            C[r-3][r-2] = C[r-2][r-3] = -1
            C[r-3][r-1] = C[r-1][r-3] = -1
    elif kind == 'E':
        # Bourbaki E_r: 1 - 3 - 4 - 5 - 6 - 7 - 8, with 2 attached to 4
        # 0-indexed: 0 - 2 - 3 - 4 - 5 - 6 - 7, with 1 attached to 3
        edges = [(0,2), (1,3), (2,3), (3,4), (4,5)]
        if r >= 7: edges.append((5,6))
        if r >= 8: edges.append((6,7))
        for u, v in edges:
            C[u][v] = C[v][u] = -1
    elif kind == 'F':
        # Bourbaki F4: 1 - 2 =>= 3 - 4 (1,2 long; 3,4 short)
        # <alpha_2, alpha_3^vee> = -2, <alpha_3, alpha_2^vee> = -1
        C[0][1] = C[1][0] = -1
        C[1][2] = -2
        C[2][1] = -1
        C[2][3] = C[3][2] = -1
    elif kind == 'G':
        # Bourbaki G2: alpha_1 short, alpha_2 long
        # <alpha_1, alpha_2^vee> = -1, <alpha_2, alpha_1^vee> = -3
        C[0][1] = -1
        C[1][0] = -3
    return C

def symmetrizer(C):
    # Find d_i = (alpha_i, alpha_i)/2 rational so d_i C[i][j] = d_j C[j][i], Wait:
    # C[i][j] = 2(alpha_i, alpha_j)/(alpha_j, alpha_j) => (alpha_i, alpha_j) = C[i][j] * L_j
    # Symmetry: C[i][j] * L_j = C[j][i] * L_i => L_j / L_i = C[j][i] / C[i][j]
    r = len(C)
    L = [None]*r
    L[0] = Fraction(1, 1)
    changed = True
    while changed:
        changed = False
        for i in range(r):
            if L[i] is not None:
                for j in range(r):
                    if C[i][j] != 0 and L[j] is None:
                        L[j] = L[i] * Fraction(C[j][i], C[i][j])
                        changed = True
    # Scale so max L_i = 1 (long roots have squared length 2, i.e., L_i = (alpha_i, alpha_i)/2 = 1 for long)
    m = max(L)
    return [x / m for x in L]

def build_root_system(kind, r):
    C = cartan_matrix(kind, r)
    L = symmetrizer(C)
    # Represent roots by tuple of simple root coords
    simples = [tuple(1 if j == i else 0 for j in range(r)) for i in range(r)]
    def reflect(alpha, i):
        # s_i(alpha) = alpha - <alpha, alpha_i^vee> alpha_i
        pair = sum(alpha[k] * C[k][i] for k in range(r))
        return tuple(alpha[j] - (pair if j == i else 0) for j in range(r))
    roots = set(simples)
    queue = list(simples)
    while queue:
        a = queue.pop()
        for i in range(r):
            b = reflect(a, i)
            if b not in roots:
                roots.add(b)
                queue.append(b)
    pos_roots = sorted([a for a in roots if all(x >= 0 for x in a)], key=lambda x: (sum(x), x))
    def inner(a, b):
        # (alpha_i, alpha_j) = C[i][j] * L[j] * 2? Wait: if L_j = (alpha_j, alpha_j)/2, then
        # C[i][j] = 2(alpha_i, alpha_j)/(2 L_j) = (alpha_i, alpha_j)/L_j => (alpha_i, alpha_j) = C[i][j] * L_j
        # Wait: then (alpha_j, alpha_j) = 2 L_j, so long roots have squared length 2!
        res = Fraction(0)
        for i in range(r):
            for j in range(r):
                if a[i] and b[j]:
                    res += a[i] * b[j] * C[i][j] * L[j]
        return res
    def coroot_coords(a):
        # a = sum a_i alpha_i => a^vee = 2 a / (a, a) = sum (a_i * 2 L_i / (a,a)) alpha_i^vee
        aa = inner(a, a)
        return tuple(int(Fraction(a[i] * 2 * L[i], aa)) for i in range(r))
    return C, L, pos_roots, inner, coroot_coords

def compute_cascade(kind, r):
    C, L, pos_roots, inner, coroot_coords = build_root_system(kind, r)
    rem = set(pos_roots)
    cascade = []
    # Decompose remaining positive roots into connected components (by non-orthogonality)
    while rem:
        # Build adjacency by inner(a, b) != 0
        rem_list = sorted(rem, key=lambda x: (sum(x), x))
        visited = set()
        comps = []
        for x in rem_list:
            if x not in visited:
                comp = []
                q = [x]
                visited.add(x)
                while q:
                    u = q.pop()
                    comp.append(u)
                    for v in rem_list:
                        if v not in visited and inner(u, v) != 0:
                            visited.add(v)
                            q.append(v)
                comps.append(comp)
        # Wait: are orthogonal subsystems' connected components given by inner != 0?
        # Wait: in D2 = A1 x A1, two roots are orthogonal, so two components!
        # In any irreducible root system, is the non-orthogonality graph on positive roots connected?
        # Wait: in A1 it has 1 vertex. In B2: e1-e2, e1+e2 are orthogonal, e1, e2 are orthogonal,
        # but (e1-e2, e1) != 0 and (e1+e2, e1) != 0 and (e1-e2, e2) != 0, so connected!
        # Even better: within any root subsystem Phi_1, simple roots of Phi_1 are those not expressible
        # as sum of two roots in Phi_1, and Dynkin diagram of simple roots gives irreducible components!
        simples_sub = [a for a in rem_list if not any(tuple(a[k]-b[k] for k in range(r)) in rem for b in rem_list)]
        # Connected components of simples_sub under inner != 0:
        s_vis = set()
        s_comps = []
        for s in simples_sub:
            if s not in s_vis:
                sc = []
                q = [s]
                s_vis.add(s)
                while q:
                    u = q.pop()
                    sc.append(u)
                    for v in simples_sub:
                        if v not in s_vis and inner(u, v) != 0:
                            s_vis.add(v)
                            q.append(v)
                s_comps.append(sc)
        # Assign each root in rem to the s_comp it belongs to:
        # Since different s_comps are mutually orthogonal, a root in rem has inner(a, s) != 0
        # for at least one s in its component (even in A1, inner(s, s) != 0)!
        for sc in s_comps:
            comp_roots = [a for a in rem_list if any(inner(a, s) != 0 for s in sc)]
            # Highest root of this component: unique root a in comp_roots such that
            # inner(a, s) >= 0 for all s in sc AND maximum height!
            dom_roots = [a for a in comp_roots if all(inner(a, s) >= 0 for s in sc)]
            theta = max(dom_roots, key=lambda a: (inner(a, a), sum(a)))
            # Verify theta - a is a nonneg integer combination of sc for all a in comp_roots:
            # Write each a in sc-basis using exact Gram matrix of sc:
            k_sc = len(sc)
            # Gram matrix G_ij = inner(sc[i], sc[j])
            G = [[inner(sc[i], sc[j]) for j in range(k_sc)] for i in range(k_sc)]
            def solve_sc(vec):
                rhs = [inner(vec, sc[i]) for i in range(k_sc)]
                M = [G[i][:] + [rhs[i]] for i in range(k_sc)]
                for col in range(k_sc):
                    piv = next(row for row in range(col, k_sc) if M[row][col] != 0)
                    M[col], M[piv] = M[piv], M[col]
                    pv = M[col][col]
                    M[col] = [x / pv for x in M[col]]
                    for row in range(k_sc):
                        if row != col and M[row][col] != 0:
                            f = M[row][col]
                            M[row] = [M[row][c] - f * M[col][c] for c in range(k_sc + 1)]
                return [M[i][k_sc] for i in range(k_sc)]
            tc = solve_sc(theta)
            for a in comp_roots:
                ac = solve_sc(a)
                assert all(tc[i] >= ac[i] for i in range(k_sc)), f"Not highest: {theta} vs {a}"
            cascade.append(theta)
        # Keep roots orthogonal to all cascade roots so far
        rem = {a for a in rem if all(inner(a, b) == 0 for b in cascade)}
    coroots = [coroot_coords(b) for b in cascade]
    d_omega = [sum(c[i] for c in coroots) for i in range(r)]
    return cascade, coroots, d_omega

print("=== EXCEPTIONAL TYPES ===")
for kind, r in [('E',6), ('E',7), ('E',8), ('F',4), ('G',2)]:
    casc, cor, d_om = compute_cascade(kind, r)
    print(f"{kind}{r}:")
    print("  cascade roots:  ", ["".join(map(str, b)) for b in casc])
    print("  cascade coroots:", ["".join(map(str, c)) for c in cor])
    print("  d(omega_i):     ", tuple(d_om))

print("\n=== CLASSICAL TYPES ===")
for kind, r in [('A',1),('A',2),('A',3),('A',4),('A',5),('A',6),
                ('B',2),('B',3),('B',4),('B',5),('B',6),
                ('C',2),('C',3),('C',4),
                ('D',4),('D',5),('D',6),('D',7),('D',8)]:
    casc, cor, d_om = compute_cascade(kind, r)
    print(f"{kind}{r}: d(omega)={tuple(d_om)}")

#!/usr/bin/env python3
"""Independent exact F2 cochain verification of Proposition 11.8,
its Borel examples in Cn, B3, B4, D4, F4, G2 (lines 3427-3450),
and Example 11.9 (E7 56 cubics and 45 triples)."""

from check_sec11 import build_root_system, compute_cascade

def check_parabolic_cohomology(kind, r, J_nodes=()):
    """Build Lie(P_J^-) over F2 for simply connected G of type (kind, r)
    and compute H^2((P_J^-)_1, F2) weight by weight, comparing with Prop 11.8."""
    C, L, pos_roots, inner, coroot_coords = build_root_system(kind, r)
    neg_roots = [tuple(-x for x in a) for a in pos_roots]
    all_roots = set(pos_roots) | set(neg_roots)
    J_set = set(J_nodes)
    # Roots in Levi Phi_J: supported on J_set
    S_L_pos = [a for a in pos_roots if all(a[i] == 0 for i in range(r) if i not in J_set)]
    # S = {a in Phi : E_{-a} in Lie P_J^-} = Phi^+ union (-Phi_J^+)
    S = list(pos_roots) + [tuple(-x for x in a) for a in S_L_pos]
    S_set = set(S)

    # Weight of root a in fundamental weight basis omega_1..omega_r:
    # a = sum a_j alpha_j => <a_wt, alpha_i^vee> = sum_j a_j C[j][i]
    def to_omega(a):
        return tuple(sum(a[j] * C[j][i] for j in range(r)) for i in range(r))

    # Map omega-coords (even) -> check if 2*lam with lam in P = Z^r
    # On simply connected cover, P = Z^r in omega-basis!
    # Also map roots by omega-coords (since G is semisimple, root -> omega-coords is injective)
    omega_to_root = {to_omega(a): a for a in all_roots}
    S_omega = {to_omega(a): a for a in S}

    # Differential d on Q^1 -> Q^2 and Q^2 -> Q^3 over F2:
    # Basis of Lie(P^-)*: h_0..h_{r-1} (dual to simple coroots alpha_i^vee, weight 0)
    # and c_a for a in S (dual to E_{-a}, weight to_omega(a)).
    # d(h_i) = h_i^2 + sum_{{a,-a} subset S, a>0} (coroot_coords(a)[i] % 2) c_a c_{-a}
    # d(c_u) = sum_i (<u, alpha_i^vee> % 2) h_i c_u
    #          + sum_{{a,b} subset S, a<b, a+b=u} ((m_{a,b} + 1) % 2) c_a c_b
    def m_ab(a, b):
        # max k >= 0 such that b - k*a in all_roots
        k = 0
        while tuple(b[i] - (k + 1) * a[i] for i in range(r)) in all_roots:
            k += 1
        return k

    vars_list = [('h', i) for i in range(r)] + [('c', a) for a in S]
    var_idx = {v: idx for idx, v in enumerate(vars_list)}

    def var_wt(v):
        if v[0] == 'h':
            return (0,) * r
        return to_omega(v[1])

    # Precompute d(v) as dict {tuple(sorted((v1, v2))): coeff_mod_2}
    d_var = {}
    for idx, v in enumerate(vars_list):
        terms = {}
        if v[0] == 'h':
            i = v[1]
            terms[(idx, idx)] = 1
            for a in S_L_pos:
                cc = coroot_coords(a)[i] % 2
                if cc:
                    ia = var_idx[('c', a)]
                    ima = var_idx[('c', tuple(-x for x in a))]
                    pair = (min(ia, ima), max(ia, ima))
                    terms[pair] = (terms.get(pair, 0) + 1) % 2
        else:
            u = v[1]
            uw = to_omega(u)
            for i in range(r):
                if uw[i] % 2:
                    ih = var_idx[('h', i)]
                    pair = (min(ih, idx), max(ih, idx))
                    terms[pair] = (terms.get(pair, 0) + 1) % 2
            # pairs {a, b} in S with a + b = u
            for j1 in range(len(S)):
                a = S[j1]
                b = tuple(u[k] - a[k] for k in range(r))
                if b in S_set:
                    ia = var_idx[('c', a)]
                    ib = var_idx[('c', b)]
                    if ia < ib:
                        coeff = (m_ab(a, b) + 1) % 2
                        if coeff:
                            terms[(ia, ib)] = (terms.get((ia, ib), 0) + 1) % 2
        d_var[idx] = {k: val for k, val in terms.items() if val}

    # Group Q^1 and Q^2 monomials by weight
    q1_by_wt = {}
    for idx, v in enumerate(vars_list):
        q1_by_wt.setdefault(var_wt(v), []).append(idx)

    q2_by_wt = {}
    n_vars = len(vars_list)
    for i in range(n_vars):
        wi = var_wt(vars_list[i])
        for j in range(i, n_vars):
            wj = var_wt(vars_list[j])
            wt = tuple(wi[k] + wj[k] for k in range(r))
            q2_by_wt.setdefault(wt, []).append((i, j))

    # Check d^2 = 0 on all Q^1 and compute H^2 at every nonzero weight
    for idx in range(n_vars):
        d2 = {}
        for (i, j), val in d_var[idx].items():
            # d(x_i x_j) = d(x_i) x_j + x_i d(x_j)
            if i == j:
                continue  # d(x^2) = 0
            for (a, b), va in d_var[i].items():
                tri = tuple(sorted((a, b, j)))
                d2[tri] = (d2.get(tri, 0) + 1) % 2
            for (a, b), vb in d_var[j].items():
                tri = tuple(sorted((i, a, b)))
                d2[tri] = (d2.get(tri, 0) + 1) % 2
        assert all(v == 0 for v in d2.values()), f"d^2 != 0 on {vars_list[idx]}!"

    # F2 rank helper
    def f2_rank(rows):
        pivots = {}
        for row in rows:
            cur = set(row)
            while cur:
                p = min(cur)
                if p in pivots:
                    cur ^= pivots[p]
                else:
                    pivots[p] = cur
                    break
        return len(pivots)

    # Check every weight wt != 0 in q2_by_wt
    all_wts = set(q1_by_wt.keys()) | set(q2_by_wt.keys())
    h2_summary = {}
    for wt in sorted(all_wts):
        if wt == (0,) * r:
            continue
        is_even = all(x % 2 == 0 for x in wt)
        q1_mons = q1_by_wt.get(wt, [])
        q2_mons = q2_by_wt.get(wt, [])
        q2_idx = {m: k for k, m in enumerate(q2_mons)}

        # Matrix of d1: Q^1_wt -> Q^2_wt
        d1_rows = []
        for idx in q1_mons:
            row = {q2_idx[m] for m in d_var[idx] if m in q2_idx}
            if row:
                d1_rows.append(row)
        rk_d1 = f2_rank(d1_rows)

        # Matrix of d2: Q^2_wt -> Q^3_wt
        q3_idx = {}
        d2_cols = []  # one row per q2_mon in transpose = kernel!
        for (i, j) in q2_mons:
            cub = {}
            if i != j:
                for (a, b) in d_var[i]:
                    tri = tuple(sorted((a, b, j)))
                    cub[tri] = (cub.get(tri, 0) + 1) % 2
                for (a, b) in d_var[j]:
                    tri = tuple(sorted((i, a, b)))
                    cub[tri] = (cub.get(tri, 0) + 1) % 2
            row = set()
            for tri, val in cub.items():
                if val:
                    if tri not in q3_idx:
                        q3_idx[tri] = len(q3_idx)
                    row.add(q3_idx[tri])
            d2_cols.append(row)
        rk_d2 = f2_rank(d2_cols)
        dim_ker_d2 = len(q2_mons) - rk_d2
        dim_h2 = dim_ker_d2 - rk_d1

        # Compare with Proposition 11.8 prediction!
        if not is_even:
            assert dim_h2 == 0, f"Non-2P weight {wt} has H^2 = {dim_h2}!"
            continue
        assert rk_d1 == 0, f"Nonzero d1 at even weight {wt}!"
        lam = tuple(x // 2 for x in wt)
        pred_gens = []
        if lam in S_omega:
            ic = var_idx[('c', S_omega[lam])]
            pred_gens.append({q2_idx[(ic, ic)]})
        if wt not in omega_to_root:
            # mixed sum
            mixed_set = set()
            for j1 in range(len(S)):
                a = S[j1]
                wa = to_omega(a)
                wb = tuple(wt[k] - wa[k] for k in range(r))
                if wb in S_omega:
                    b = S_omega[wb]
                    ia = var_idx[('c', a)]
                    ib = var_idx[('c', b)]
                    if ia < ib:
                        mixed_set.add(q2_idx[(ia, ib)])
            if mixed_set:
                pred_gens.append(mixed_set)

        assert dim_h2 == len(pred_gens), (
            f"Mismatch for {kind}{r} J={J_nodes} wt={wt}: H^2={dim_h2} vs pred={len(pred_gens)}"
        )
        # Also verify each predicted generator is actually in ker d2!
        for g in pred_gens:
            total = set()
            for m_k in g:
                total ^= d2_cols[m_k]
            assert not total, f"Predicted generator not a cycle at {wt}!"
        if dim_h2 > 0:
            h2_summary[lam] = dim_h2
    return h2_summary

print("=== TESTING PROPOSITION 11.8 ACROSS TYPES & PARABOLICS ===")
tests = [
    ('A', 2, ()), ('A', 2, (0,)),
    ('A', 3, ()), ('A', 3, (0,)), ('A', 3, (0, 2)), ('A', 3, (0, 1)),
    ('B', 2, ()), ('B', 2, (0,)), ('B', 2, (1,)),
    ('B', 3, ()), ('B', 3, (0, 1)), ('B', 3, (1, 2)),
    ('B', 4, ()),
    ('C', 3, ()), ('C', 3, (0, 1)), ('C', 3, (1, 2)),
    ('C', 4, ()),
    ('D', 4, ()), ('D', 4, (1,)), ('D', 4, (0, 2, 3)),
    ('F', 4, ()), ('F', 4, (0, 1)), ('F', 4, (2, 3)),
    ('G', 2, ()), ('G', 2, (0,)), ('G', 2, (1,)),
]
for kind, r, J in tests:
    summ = check_parabolic_cohomology(kind, r, J)
    print(f"{kind}{r} J={J}: OK ({len(summ)} nonzero 2*lam weights in H^2, mult=2 count={sum(1 for v in summ.values() if v==2)})")

print("\n=== SPECIFIC BOREL WEIGHT MULTIPLICITIES (lines 3427-3450) ===")
for kind, r in [('C', 3), ('C', 4), ('B', 3), ('B', 4), ('D', 4), ('F', 4), ('G', 2)]:
    summ = check_parabolic_cohomology(kind, r, ())
    mult2 = [lam for lam, v in summ.items() if v == 2]
    print(f"{kind}{r} (B^-): mult-2 lambdas = {mult2}")
    if (kind, r) in [('B', 3), ('B', 4), ('D', 4)]:
        for i in range(r):
            om = tuple(1 if j == i else 0 for j in range(r))
            print(f"  2*omega_{i+1}: mult = {summ.get(om, 0)}")
    if (kind, r) in [('F', 4), ('G', 2)]:
        idx = 3 if kind == 'F' else 0
        om = tuple(1 if j == idx else 0 for j in range(r))
        print(f"  2*omega_{idx+1} (highest short root): mult = {summ.get(om, 0)}")

print("\n=== CHECKING EXAMPLE 11.9 (E7 56 CUBICS & 45 TRIPLES) ===")
C, L, pos_roots_E7, inner_E7, _ = build_root_system('E', 7)
roots_c7_1 = [a for a in pos_roots_E7 if a[6] == 1]
print(f"E7 total positive roots: {len(pos_roots_E7)}, with c_7=1: {len(roots_c7_1)} (63 - 36 = {63-36})")
# In E7, w0 = -1, so omega_7 - w0(omega_7) = 2*omega_7.
# Find 2*omega_7 in simple root coords: solve C * v = (0,0,0,0,0,0,2)
# Actually <sum v_j alpha_j, alpha_i^vee> = 2 * delta_{i, 6}
# We know from cascade of E7: d(omega_7) = 3, and 2*omega_7 = sum_{b in K} <omega_7, b^vee> b!
casc_E7, cor_E7, _ = compute_cascade('E', 7)
two_om7 = tuple(sum(cor_E7[k][6] * casc_E7[k][i] for k in range(len(casc_E7))) for i in range(7))
print("2*omega_7 in alpha-coords:", two_om7)
# Check <2*omega_7, alpha_i^vee>
pairings = [sum(two_om7[j] * C[j][i] for j in range(7)) for i in range(7)]
assert pairings == [0, 0, 0, 0, 0, 0, 2]
# Count triples S subset pos_roots_E7 of size 3 summing to 2*omega_7:
import itertools
triples = [
    S for S in itertools.combinations(pos_roots_E7, 3)
    if tuple(S[0][i] + S[1][i] + S[2][i] for i in range(7)) == two_om7
]
print("Number of triples summing to 2*omega_7:", len(triples))
assert all(all(b in roots_c7_1 for b in S) for S in triples)
theta_E7 = max(pos_roots_E7, key=sum)
triples_with_theta = [S for S in triples if theta_E7 in S]
print("Triples containing highest root theta:", len(triples_with_theta))

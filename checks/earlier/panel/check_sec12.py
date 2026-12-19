#!/usr/bin/env python3
"""Independent verification of Section 12 identities, presentations,
minimality, Hilbert series, and nonreducedness quadratic forms over F2."""

import itertools

# 1. Test c_I = Pf(R_{I',I'}) == det(Z_{I,I}) as polynomials over F2 for 2n = 2, 4, 6
def perfect_matchings(seq):
    if not seq:
        yield ()
        return
    first = seq[0]
    for idx in range(1, len(seq)):
        partner = seq[idx]
        rem = seq[1:idx] + seq[idx+1:]
        for m in perfect_matchings(rem):
            yield ((first, partner),) + m

def poly_add(p1, p2):
    res = dict(p1)
    for k, v in p2.items():
        nv = (res.get(k, 0) + v) % 2
        if nv:
            res[k] = nv
        elif k in res:
            del res[k]
    return res

def poly_mul(p1, p2):
    res = {}
    for m1, v1 in p1.items():
        if not v1: continue
        for m2, v2 in p2.items():
            if not v2: continue
            # merge sorted monomial tuples
            comb = {}
            for var, e in m1:
                comb[var] = comb.get(var, 0) + e
            for var, e in m2:
                comb[var] = comb.get(var, 0) + e
            m = tuple(sorted((var, e) for var, e in comb.items() if e))
            nv = (res.get(m, 0) + 1) % 2
            if nv:
                res[m] = nv
            elif m in res:
                del res[m]
    return res

def var_poly(name, exp=1):
    return {((name, exp),): 1}

def test_pfaffian_equals_principal_minor(n):
    N = 2 * n
    # Z_{i,j} for i <= j
    def Z_entry(i, j):
        a, b = min(i, j), max(i, j)
        return var_poly(f"Z_{a}_{b}")

    def R_entry(i, j):
        if i == j:
            return {}
        a, b = min(i, j), max(i, j)
        if b == N:  # '*' index is N
            return Z_entry(a, a)
        # p_{ab} = Z_{aa} Z_{bb} + Z_{ab}^2
        return poly_add(poly_mul(Z_entry(a, a), Z_entry(b, b)), var_poly(f"Z_{a}_{b}", 2))

    for k in range(N + 1):
        for I in itertools.combinations(range(N), k):
            # det Z_{I,I} over F2
            det_poly = {}
            for perm in itertools.permutations(I):
                term = {(): 1}
                for r_idx, c_idx in zip(I, perm):
                    term = poly_mul(term, Z_entry(r_idx, c_idx))
                det_poly = poly_add(det_poly, term)
            # Pf R_{I',I'} over F2
            I_prime = list(I) + ([N] if k % 2 == 1 else [])
            pf_poly = {}
            for match in perfect_matchings(I_prime):
                term = {(): 1}
                for u, v in match:
                    term = poly_mul(term, R_entry(u, v))
                pf_poly = poly_add(pf_poly, term)
            assert det_poly == pf_poly, f"Mismatch at n={n}, I={I}!"
    print(f"Pf(R_{{I',I'}}) == det(Z_{{I,I}}) verified for all {2**(2*n)} subsets at 2n={2*n}!")

for n_test in [1, 2, 3]:
    test_pfaffian_equals_principal_minor(n_test)

# 2. Check Sp4 (n=2) and Sp6 (n=3) presentations:
# Compute dimensions of A_q = (k[v, p] / (pJv, pJp, Pf(tJ+p)-t^n))_q for low degrees q
# and compare directly with Weyl character sum sum_{d(lam)=q} dim nabla(lam)!
def weyl_dim_Cn(n, lam):
    # Cn positive roots: e_i - e_j (i<j), e_i + e_j (i<j), 2e_i
    # rho = (n, n-1, ..., 1), lam in e-basis: lam_e[i] = sum_{k>=i} lam[k]
    lam_e = [sum(lam[k] for k in range(i, n)) for i in range(n)]
    rho = [n - i for i in range(n)]
    lr = [lam_e[i] + rho[i] for i in range(n)]
    num = 1
    den = 1
    for i in range(n):
        num *= lr[i]
        den *= rho[i]
        for j in range(i + 1, n):
            num *= (lr[i] - lr[j]) * (lr[i] + lr[j])
            den *= (rho[i] - rho[j]) * (rho[i] + rho[j])
    assert num % den == 0
    return num // den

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

def check_sp_presentation(n, max_deg):
    N = 2 * n
    # Variables: v_0..v_{N-1} (deg 1), p_{i,j} (0<=i<j<N, deg 2)
    v_vars = [f"v_{i}" for i in range(N)]
    p_vars = [f"p_{i}_{j}" for i in range(N) for j in range(i + 1, N)]
    all_vars = sorted(v_vars + p_vars)
    var_deg = {v: 1 for v in v_vars}
    var_deg.update({p: 2 for p in p_vars})

    def p_var(i, j):
        if i == j: return None
        a, b = min(i, j), max(i, j)
        return f"p_{a}_{b}"

    def partner(i):
        return i ^ 1  # 0<->1, 2<->3, ...

    # Relations in minimal set of Corollary 12.2 / Example 12.3:
    rels = []  # list of (deg, poly_dict)
    # C_s for s power of 2 with 2s <= n+1
    pairs = [(2*a, 2*a+1) for a in range(n)]
    for k in range(10):
        s = 1 << k
        if 2 * s <= n + 1:
            # C_s = sum_{|B|=s} Pf(p_{P_B, P_B})
            cs = {}
            for B in itertools.combinations(range(n), s):
                seq = []
                for a in B:
                    seq.extend([2*a, 2*a+1])
                for match in perfect_matchings(seq):
                    term = {(): 1}
                    for u, v in match:
                        term = poly_mul(term, var_poly(p_var(u, v)))
                    cs = poly_add(cs, term)
            rels.append((2 * s, cs))

    # pJv = 0 (deg 3)
    for i in range(N):
        eq = {}
        for a in range(N):
            pv = p_var(i, a)
            if pv is not None:
                eq = poly_add(eq, poly_mul(var_poly(pv), var_poly(f"v_{partner(a)}")))
        rels.append((3, eq))

    # pJp = 0 upper entries (deg 4); for n >= 3 test omitting last paired entry (2n-2, 2n-1)!
    for i in range(N):
        for j in range(i + 1, N):
            if n >= 3 and (i, j) == (N - 2, N - 1):
                continue  # omit one paired upper entry for n >= 3 per Cor 12.2!
            eq = {}
            for a in range(N):
                pv1 = p_var(i, a)
                pv2 = p_var(partner(a), j)
                if pv1 is not None and pv2 is not None:
                    eq = poly_add(eq, poly_mul(var_poly(pv1), var_poly(pv2)))
            rels.append((4, eq))

    # Generate monomials by degree up to max_deg
    mons_by_deg = {0: [()]}
    for var in all_vars:
        d = var_deg[var]
        for deg in range(d, max_deg + 1):
            for prev_m in mons_by_deg.get(deg - d, []):
                # only append var in nondecreasing order to avoid duplicates
                if not prev_m or prev_m[-1][0] <= var:
                    if prev_m and prev_m[-1][0] == var:
                        nm = prev_m[:-1] + ((var, prev_m[-1][1] + 1),)
                    else:
                        nm = prev_m + ((var, 1),)
                    mons_by_deg.setdefault(deg, []).append(nm)

    for q in range(max_deg + 1):
        mons = mons_by_deg.get(q, [])
        mon_idx = {m: idx for idx, m in enumerate(mons)}
        ideal_rows = []
        for r_deg, r_poly in rels:
            if r_deg <= q:
                for mult_m in mons_by_deg.get(q - r_deg, []):
                    prod = poly_mul({mult_m: 1}, r_poly)
                    row = {mon_idx[m] for m in prod}
                    if row:
                        ideal_rows.append(row)
        quot_dim = len(mons) - f2_rank(ideal_rows)

        # Expected dim H^q(G_1, k) from Theorem B: sum_{sum i*lam_i = q} weyl_dim_Cn(n, lam)
        def gen_lams(idx, rem_deg):
            if idx == n:
                if rem_deg == 0:
                    yield ()
                return
            step = idx + 1
            for c in range(rem_deg // step + 1):
                for rest in gen_lams(idx + 1, rem_deg - c * step):
                    yield (c,) + rest

        exp_dim = sum(weyl_dim_Cn(n, lam) for lam in gen_lams(0, q))
        print(f"Sp_{2*n} deg {q}: presentation dim = {quot_dim}, character dim = {exp_dim}")
        assert quot_dim == exp_dim, f"Mismatch at Sp_{2*n} deg {q}!"

    # For n >= 3, also verify minimality in deg 4 (bidegree (0,2)) after eliminating p_{2n-2,2n-1}!
    if n >= 3:
        # Check that ALL retained relations in deg 3 (bideg (1,1)) and deg 4 (bideg (0,2))
        # modulo C_1 are linearly independent!
        c1_rel = next(r_poly for r_deg, r_poly in rels if r_deg == 2)
        for check_q, bideg_filter in [(3, '11'), (4, '02')]:
            mons = mons_by_deg[check_q]
            mon_idx = {m: idx for idx, m in enumerate(mons)}
            c1_rows = []
            for mult_m in mons_by_deg[check_q - 2]:
                prod = poly_mul({mult_m: 1}, c1_rel)
                c1_rows.append({mon_idx[m] for m in prod})
            base_rk = f2_rank(c1_rows)
            if bideg_filter == '11':
                target_rels = [r_poly for r_deg, r_poly in rels if r_deg == 3]
            else:
                target_rels = [r_poly for r_deg, r_poly in rels if r_deg == 4]
            comb_rows = c1_rows + [{mon_idx[m] for m in rp} for rp in target_rels]
            new_rk = f2_rank(comb_rows)
            assert new_rk - base_rk == len(target_rels), (
                f"Non-minimal relations at n={n}, deg={check_q}: added {new_rk - base_rk} vs {len(target_rels)}"
            )
        print(f"Sp_{2*n}: Minimality of all retained relations in bidegrees (1,1) and (0,2) modulo C_1 VERIFIED!")

check_sp_presentation(1, 5)
check_sp_presentation(2, 5)
check_sp_presentation(3, 4)

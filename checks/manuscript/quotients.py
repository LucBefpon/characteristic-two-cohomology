"""Finite Hilbert function audit of the presentations in section 12.

Direct polynomial ideal computations over F_2, in small graded pieces.
No evaluation on points. Compare with Weyl dimensions computed here from
the classical coordinate formulas, without using a root-system library.
Each polynomial is a set of sorted integer tuples (odd multiplicity).
A variable index below nv denotes a vector coordinate.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, prod


def polynomial(terms):
    result = set()
    for term in terms:
        result.symmetric_difference_update([tuple(sorted(term))])
    return result


def matchings(vertices):
    if not vertices:
        yield ()
    else:
        for i in range(1, len(vertices)):
            for matching in matchings(vertices[1:i] + vertices[i+1:]):
                yield ((vertices[0], vertices[i]),) + matching


def determinant(x, I, H):
    return polynomial(tuple(x[i, j] for i, j in zip(I, cols))
                      for cols in permutations(H))


def sp_relations(n, r):
    N = 2*n
    S = range(N)
    p = {}
    for index, (i, j) in enumerate(combinations(S, 2), N):
        p[i, j] = p[j, i] = index
    for i in S:
        p[i, N] = p[N, i] = i

    def pfaffian(U):
        vertices = U + ((N,) if len(U) % 2 else ())
        return polynomial(tuple(p[i, j] for i, j in M) for M in matchings(vertices))

    for i in S:
        yield polynomial((p[i, a], a ^ 1) for a in S if a != i)
    for i, j in combinations(S, 2):
        yield polynomial((p[i, a], p[a ^ 1, j])
                         for a in S if a != i and (a ^ 1) != j)
    for size in range(1, n+1):
        c = set()
        for blocks in combinations(range(n), size):
            c ^= pfaffian(tuple(i for b in blocks for i in (2*b, 2*b+1)))
        yield c
    if r < n:
        for size in range(r+1, N+1):
            for U in combinations(S, size):
                yield pfaffian(U)


def symmetric_relations(n, r, maxq):
    S = range(2*n)
    z = {}
    for index, (i, j) in enumerate(combinations_with_replacement(S, 2)):
        z[i, j] = z[j, i] = index
    for i, j in combinations(S, 2):
        yield polynomial((z[i, a], z[a ^ 1, j]) for a in S)
    if r < n and r+1 <= maxq:
        sets = list(combinations(S, r+1))
        for I, H in combinations_with_replacement(sets, 2):
            yield determinant(z, I, H)


def gl_relations(n):
    S = range(n)
    x = {(i, j): n*i+j for i in S for j in S}
    for i in S:
        for j in S:
            yield polynomial((x[i, a], x[a, j]) for a in S)
    for b in range(1, n+1):
        c = set()
        for I in combinations(S, b):
            c ^= determinant(x, I, I)
        yield c


def count(n, q):
    return comb(n+q-1, q) if n else int(q == 0)


class Ideal:
    def __init__(self, nv, np, relations):
        self.nv, self.np = nv, np
        self.basis = defaultdict(list)
        for relation in relations:
            if relation:
                degrees = {(sum(i < nv for i in term), sum(i >= nv for i in term))
                           for term in relation}
                assert len(degrees) == 1
                self.basis[degrees.pop()].append(relation)

    def piece(self, a, b):
        """Return dimension of quotient, then number of minimal new relations."""
        columns = count(self.nv, a)*count(self.np, b)
        pivots = {}
        new = 0
        for i, j in sorted(self.basis):
            if i > a or j > b:
                continue
            for v in combinations_with_replacement(range(self.nv), a-i):
                for p in combinations_with_replacement(range(self.nv, self.nv+self.np), b-j):
                    h = v+p
                    for relation in self.basis[i, j]:
                        row = {tuple(sorted(mon+h)) for mon in relation}
                        while row:
                            lead = max(row)
                            if lead in pivots:
                                row ^= pivots[lead]
                            else:
                                pivots[lead] = row
                                if not h:
                                    new += 1
                                break
        return columns - len(pivots), new


def partitions(q, largest):
    if not q:
        yield ()
    for part in range(1, min(q, largest)+1):
        for p in partitions(q-part, part):
            yield (part,) + p


@cache
def weyl(group, weight):
    n = len(weight)

    def denominator(w):
        shifted = [w[i]+n-i for i in range(n)]
        if group == 'GL':
            return prod(x-y for x, y in combinations(shifted, 2))
        return prod(shifted)*prod(x*x-y*y for x, y in combinations(shifted, 2))

    num, den = denominator(weight), denominator((0,)*n)
    assert num % den == 0
    return num//den


def symplectic(n, r, maxq):
    # Allowed columns have heights <= r. An odd column contains one v.
    ideal = Ideal(2*n, comb(2*n, 2), sp_relations(n, r))
    weighted, bigraded, minimal = [], {}, {}
    for q in range(maxq+1):
        expected = Counter()
        for cols in partitions(q, r):
            weight = tuple(sum(h > i for h in cols) for i in range(n))
            expected[sum(h//2 for h in cols)] += weyl('Sp', weight)
        for b in range(q//2+1):
            a = q-2*b
            value, new = ideal.piece(a, b)
            assert value == expected[b], (n, r, a, b, value, expected[b])
            bigraded[a, b] = value
            if new:
                minimal[a, b] = new
        weighted.append(sum(expected.values()))
    if n == r:
        exp = {(0, 1): 1}
        if n >= 2:
            exp.update({(1, 1): 2*n, (0, 2): 1 if n == 2 else comb(2*n, 2)})
        assert exp == minimal, (n, r, minimal)
    # Regrade v and p to degree one. Setting v=0 takes just the v-degree zero summand.
    odd = [sum(bigraded[d-b, b] for b in range(d+1)) for d in range(maxq//2+1)]
    even = [bigraded[0, d] for d in range(maxq//2+1)]
    print('Sp', 2*n, 'r', r, 'bidegrees', len(bigraded), 'dims', weighted,
          'SO odd/even', odd, even, 'minimal', sorted(minimal.items()), flush=True)
    return len(bigraded)


def ordinary(n, r, maxq):
    z = Ideal(0, comb(2*n+1, 2), symmetric_relations(n, r, maxq))
    dims = []
    for q in range(maxq+1):
        actual, _ = z.piece(0, q)
        expected = sum(weyl('Sp', tuple(2*sum(h > i for h in part) for i in range(n)))
                       for part in partitions(q, r))
        assert actual == expected, (n, r, q, actual, expected)
        dims.append(actual)
    print('Symmetric', 2*n, 'r', r, 'dims', dims, flush=True)
    return len(dims)


def general_linear(n, maxq):
    x = Ideal(0, n*n, gl_relations(n))
    dims, minimal = [], {}
    for q in range(maxq+1):
        actual, new = x.piece(0, q)
        expected = 0
        for cols in partitions(q, n//2):
            w = tuple(sum(h > i for h in cols) for i in range(n//2))
            expected += weyl('GL', w + (0,)*(n % 2) + tuple(-v for v in reversed(w)))
        assert expected == actual, (n, q, expected, actual)
        if new:
            minimal[q] = new
        dims.append(actual)
    reference = {1: 1}
    if n > 1:
        reference[2] = n*n if n >= 3 else 1
    assert minimal == reference, (n, minimal)
    print('GL', n, 'half degrees', dims, 'minimal', sorted(minimal.items()), flush=True)
    return len(dims)


if __name__ == '__main__':
    a = sum(symplectic(n, r, bound) for n, bound in [(1, 12), (2, 10), (3, 8), (4, 6)]
            for r in range(1, n+1))
    b = sum(ordinary(n, r, bound) for n, bound in [(1, 9), (2, 6), (3, 5), (4, 4)]
            for r in range(1, n+1))
    c = sum(general_linear(n, bound) for n, bound in [(1, 8), (2, 8), (3, 7), (4, 6), (5, 5), (6, 4)])
    print('Verified bidegrees, ordinary symmetric pieces, GL pieces', a, b, c)

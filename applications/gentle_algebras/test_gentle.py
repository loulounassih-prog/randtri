import itertools
import math
from collections import Counter

import numpy as np

from gentle import Gentle, from_lines, from_quadrangulation, random_gentle


def all_line_sets(pts):
    if not pts:
        yield []
        return
    a, others = pts[0], pts[1:]
    for r in range(len(others) + 1):
        for S in itertools.combinations(others, r):
            left = [x for x in others if x not in S]
            for perm in itertools.permutations((a,) + S):
                for rest in all_line_sets(left):
                    yield [perm] + rest


def test_duality_and_uniformity():
    """All sets of lines for N = 2: exact law of (Loewy length, global dimension), and the sampler."""
    law = Counter()
    for L in all_line_sets([0, 1, 2, 3]):
        A = from_lines(L)
        law[A.loewy_length, A.global_dimension] += 1
    assert sum(law.values()) == 73
    fin = {k: v for k, v in law.items() if k[1] < math.inf}
    assert all(fin.get((g + 1, l - 1), 0) == v for (l, g), v in fin.items())      # Koszul duality
    rng = np.random.default_rng(0)
    M = 20000
    sim = Counter((A.loewy_length, A.global_dimension) for A in (random_gentle(2, rng) for _ in range(M)))
    chi2 = sum((sim[k] - M * v / 73) ** 2 / (M * v / 73) for k, v in law.items())
    assert chi2 < 30


def test_small_examples():
    A = from_lines([(0,), (1,)])                      # one point, no arrow: the field
    assert (A.loewy_length, A.global_dimension, A.dimension, A.ag_invariant()) == (1, 0, 1, [(2, 0)])
    A = from_lines([(0, 1)])                          # one loop x with x^2 = 0
    assert (A.loewy_length, A.global_dimension, A.dimension) == (2, math.inf, 2)
    A = from_lines([(0, 2), (1, 3)])                  # Kronecker quiver: an annulus
    assert (A.loewy_length, A.global_dimension, A.dimension, A.surface()) == (2, 1, 4, (0, 2, 0))
    A = from_lines([(0, 2, 4), (1,), (3,), (5,)])     # linear A_3 without relation
    assert (A.global_dimension, A.surface(), A.ag_invariant()) == (1, (0, 1, 0), [(4, 2)])


def quadrangulations(vs):
    if len(vs) == 2:
        return [[]]
    out = []
    for i in range(1, len(vs) - 1, 2):
        for j in range(i + 1, len(vs) - 1, 2):
            parts = [vs[:i + 1], vs[i:j + 1], vs[j:]]
            extra = [(p[0], p[-1]) for p in parts if len(p) > 2]
            for c in itertools.product(*map(quadrangulations, parts)):
                out.append(extra + sum(c, []))
    return out


def test_tree_algebras():
    for N in range(1, 5):
        n = 2 * N + 2
        Q = quadrangulations(tuple(range(n)))
        assert len(Q) == math.comb(3 * N, N) // (2 * N + 1)
        for d in Q:
            A = from_quadrangulation(d, n)
            deg = np.bincount(np.array(d, int).ravel(), minlength=n) if d else np.zeros(n, int)
            assert A.loewy_length == 1 + deg[::2].max()
            assert A.global_dimension == deg[1::2].max()
            assert A.ag_invariant() == [(N + 1, N - 1)]            # derived equivalent to linear A_N
            assert A.n_components() == 1


def test_surface_of_random_algebras():
    rng = np.random.default_rng(1)
    for _ in range(200):
        A = random_gentle(12, rng)
        inv = A.ag_invariant()
        assert sum(n for n, _ in inv) == len(A.lines) and sum(m for _, m in inv) == len(A.arrows())
        if A.n_components() == 1:
            g, b, c = A.surface()
            assert g >= 0 and 12 + 2 - len(A.lines) - c - b == 2 * g

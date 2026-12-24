import itertools
from collections import Counter

import numpy as np

import hubs as H


def test_tmfg_is_a_triangulation():
    rng = np.random.default_rng(0)
    X = rng.normal(size=(200, 40))
    E = H.tmfg(np.corrcoef(X.T))
    d = H.degrees(E, 40)
    assert len(E) == len({frozenset(e) for e in E.tolist()}) == 3 * 40 - 6
    assert d.min() == 3 and d.sum() == 2 * len(E)


def test_uniform_sampler():
    """n = 7: three tetrahedra below the four faces of the first one, 88 equally likely histories."""
    def forests(m, faces):                            # ordered forests of ternary trees with m nodes in all
        if faces == 0:
            return [()] if m == 0 else []
        out = [(None,) + f for f in forests(m, faces - 1)]
        for i in range(1, m + 1):
            out += [(t,) + f for t in forests(i - 1, 3) for f in forests(m - i, faces - 1)]
        return out

    def degrees(f):
        deg, nxt = [3] * 7, itertools.count(4)

        def fill(trees, faces):
            for t, (a, b, c) in zip(trees, faces):
                if t is not None:
                    v = next(nxt)
                    for x in (a, b, c):
                        deg[x] += 1
                    fill(t, [(v, a, b), (v, a, c), (v, b, c)])
        fill(f, [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)])
        return tuple(sorted(deg))
    F = forests(3, 4)
    want = Counter(map(degrees, F))
    rng = np.random.default_rng(2)
    M = 13200
    got = Counter(tuple(sorted(H.uniform_stacked_degrees(7, rng).tolist())) for _ in range(M))
    assert len(F) == 88 and set(got) == set(want)
    assert sum((got[k] - M * v / 88) ** 2 / (M * v / 88) for k, v in want.items()) < 14


def test_surrogate_keeps_variances():
    rng = np.random.default_rng(3)
    X = rng.normal(size=(300, 10)) + rng.normal(size=(300, 1))
    Y = H.Surrogate(X, 1).draw(rng)
    assert np.allclose(Y.std(0), X.std(0), rtol=0.2)

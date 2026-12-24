import numpy as np

import brackets as B


def test_counts_on_an_example():
    # "the cat saw the big dog": heads cat, saw, root, dog, dog, saw
    e, s = B.counts(np.array([1, 2, -1, 5, 5, 2]))
    assert e.tolist() == [0, 1, 0, 0, 0] and s.tolist() == [0, 0, 1, 0, 0]


def test_nested_groups():
    # each word governs the next one: all groups end together, at the end of the sentence
    e, s = B.counts(np.array([-1, 0, 1, 2, 0]))
    assert e.tolist() == [0, 0, 0, 2] and s.tolist() == [1, 1, 0, 0]


def test_random_order_keeps_the_tree():
    rng = np.random.default_rng(0)
    h = np.array([1, 2, -1, 5, 5, 2, 5, 6])
    for _ in range(50):
        g = B.random_order(h, rng)
        assert sorted(np.bincount(g[g >= 0], minlength=8)) == sorted(np.bincount(h[h >= 0], minlength=8))
        lo = [min([i] + [j for j in range(8) if _below(g, j, i)]) for i in range(8)]
        size = [1 + sum(_below(g, j, i) for j in range(8)) for i in range(8)]
        hi = [max([i] + [j for j in range(8) if _below(g, j, i)]) for i in range(8)]
        assert all(b - a + 1 == s for a, b, s in zip(lo, hi, size))        # no crossing


def _below(g, j, i):
    while g[j] >= 0:
        j = g[j]
        if j == i:
            return True
    return False

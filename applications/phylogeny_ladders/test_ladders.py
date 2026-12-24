import numpy as np

import ladders as L


def shapes(n):
    if n == 1:
        return [(None, {m: 1.0 for m in ("yule", "aldous", "uniform")})]
    q = {m: L.split_law(n, m) for m in ("yule", "aldous", "uniform")}
    return [((x, y), {m: q[m][a - 1] * p[m] * s[m] for m in q}) for a in range(1, n) for x, p in shapes(a) for y, s in shapes(n - a)]


def as_dict(t):
    ch, todo, nxt = {}, [(0, t)], 1
    while todo:
        i, u = todo.pop()
        if u is not None:
            ch[i] = [nxt, nxt + 1]
            todo += [(nxt, u[0]), (nxt + 1, u[1])]
            nxt += 2
    return ch


def test_exact_law_against_enumeration():
    T = [(L.longest_ladder(as_dict(t), 0), p) for t, p in shapes(8)]
    assert len(T) == 429 and all(n == 8 for (_, n), _ in T)
    for m in ("yule", "aldous", "uniform"):
        P = L.ladder_law(8, m, 10)[8]
        for r in range(1, 9):
            assert abs(P[r] - sum(p[m] for (x, _), p in T if x < r)) < 1e-12
    assert np.ptp([p["uniform"] for _, p in T]) < 1e-15


def test_uniform_limit():
    """Notebook, chapter B: P(longest ladder < r) = exp(-n 2^-(r+1)) + o(1)."""
    P = L.ladder_law(1500, "uniform")[1500]
    r = np.arange(1, 40)
    assert abs(P[r] - np.exp(-1500 * 2.0 ** -(r + 1))).max() < 0.02

"""Hubs of a correlation network: the TMFG, and three kinds of random triangulations to compare with.

The Triangulated Maximally Filtered Graph (Massara, Di Matteo, Aste, 2016) keeps the strongest
correlations of n assets under one constraint, planarity. It starts from four assets and inserts the
others one by one inside a triangle, so it is a stacked triangulation: the objects of the paper."""
import numpy as np


def tmfg(W):
    """TMFG of a symmetric weight matrix W. Returns the edges as an (3n - 6, 2) integer array."""
    W = np.array(W, dtype=float)
    n = len(W)
    np.fill_diagonal(W, 0.0)
    seed = np.argsort(-np.where(W > W.mean(), W, 0).sum(1), kind="stable")[:4]
    edges = [(seed[i], seed[j]) for i in range(4) for j in range(i)]
    free = np.ones(n, bool)
    free[seed] = False
    F = np.zeros((2 * n - 4, 3), int)
    best = np.zeros(2 * n - 4, int)
    gain = np.full(2 * n - 4, -np.inf)

    def refresh(idx):
        g = W[F[idx, 0]] + W[F[idx, 1]] + W[F[idx, 2]]
        g[:, ~free] = -np.inf
        best[idx] = g.argmax(1)
        gain[idx] = g[np.arange(len(idx)), best[idx]]

    F[:4] = [np.delete(seed, i) for i in range(4)]
    m = 4
    if n > 4:
        refresh(np.arange(4))
    for _ in range(n - 4):
        f = int(gain[:m].argmax())
        v = best[f]
        a, b, c = F[f]
        edges += [(v, a), (v, b), (v, c)]
        free[v] = False
        F[f], F[m], F[m + 1] = (v, a, b), (v, a, c), (v, b, c)
        best[[f, m, m + 1]] = v
        m += 2
        if free.any():
            refresh(np.flatnonzero(best[:m] == v))
    return np.array(edges)


def degrees(edges, n):
    return np.bincount(np.asarray(edges).ravel(), minlength=n)


def random_insertion_degrees(n, rng):
    """Degrees when each new vertex goes into a triangle chosen uniformly (random Apollonian network)."""
    deg = np.zeros(n, int)
    deg[:4] = 3
    F = [(1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]
    for v in range(4, n):
        i = int(rng.integers(len(F)))
        a, b, c = F[i]
        F[i] = (v, a, b)
        F += [(v, a, c), (v, b, c)]
        deg[[a, b, c]] += 1
        deg[v] = 3
    return deg


def uniform_stacked_degrees(n, rng):
    """Degrees of a uniform stacked triangulation of the sphere with n vertices: a uniform tree of
    tetrahedra glued along their faces (three free faces per tetrahedron), by the cyclic lemma."""
    m = n - 4                                   # nodes hanging below the four faces of a tetrahedron
    x = np.zeros(3 * m + 4, int)                # 3m + 4 free faces met in depth-first order, m of them occupied
    x[rng.choice(3 * m + 4, m, replace=False)] = 1
    # exactly four rotations give a forest of four ternary trees
    S = np.cumsum(3 * x - 1)
    starts = [np.flatnonzero(S == S.min() + j)[0] + 1 for j in range(4)]
    x = np.roll(x, -int(starts[rng.integers(4)]))
    deg = np.zeros(n, int)
    deg[:4] = 3
    stack = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    v = 4
    for occupied in x:
        a, b, c = stack.pop()
        if occupied:
            deg[[a, b, c]] += 1
            deg[v] = 3
            stack += [(v, a, b), (v, a, c), (v, b, c)]
            v += 1
    return deg


class Surrogate:
    """Artificial returns with the k first principal components of the real ones, and for each asset its own
    residuals in a random order. All the correlation left is that of a k-factor model, constant in time."""

    def __init__(self, R, k):
        s = R.std(0)
        X = (R - R.mean(0)) / s
        if k:
            U, D, V = np.linalg.svd(X, full_matrices=False)
            self.common = (U[:, :k] * D[:k]) @ V[:k]
        else:
            self.common = np.zeros_like(X)
        self.own, self.s = X - self.common, s

    def draw(self, rng):
        perm = rng.random(self.own.shape).argsort(0)
        return (self.common + np.take_along_axis(self.own, perm, 0)) * self.s


def correlation(R):
    return np.corrcoef(R, rowvar=False)

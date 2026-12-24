"""Dissections weighted by their vertex degrees and their face sizes (Section 9 of the paper).

The weight of a dissection D of the n-gon is prod_v w[deg(v)] * prod_f u[|f|]. Here
  - w is a sequence of positive weights, indexed by the number of diagonals at a vertex;
  - u is a dict {number of sides: weight}, or the string "all" for u = 1 on every face size.
    The default {3: 1} gives triangulations.

`typical_tail_weighted` computes the limit law of the degree of a vertex, and
`exact_max_degree_law_weighted` the exact law of the maximum degree for a given n.

A piece is a dissection with a distinguished base; F[i, j] sums the weights of the pieces whose two
ends have degrees i and j (base included). Gluing two pieces at a common vertex is the product
A o B = A W B with W[k, l] = w[k + l]."""
import numpy as np


def _faces(u):
    if u is None:
        return {3: 1.0}
    if isinstance(u, str):
        if u != "all":
            raise ValueError('u must be a dict {sides: weight} or "all"')
        return "all"
    u = {int(s): float(c) for s, c in u.items() if c != 0}
    if not u or min(u) < 3 or min(u.values()) < 0:
        raise ValueError("face weights must be non-negative, on sizes >= 3, and not all zero")
    return u


def _shift(X):
    Y = np.zeros_like(X)
    Y[1:, 1:] = X[:-1, :-1]
    return Y


def _block(F, W, u):
    """G = sum_s u_s F^{o(s-2)}: the pieces of a face that contains a given vertex."""
    X = F @ W
    if u == "all":
        return np.linalg.solve(np.eye(len(F)) - X, F)
    G, P = np.zeros_like(F), F
    for s in range(3, max(u) + 1):
        if s in u:
            G = G + u[s] * P
        P = X @ P
    return G


def _block_derivative(F, H, W, u):
    """Derivative of the map F -> G in the direction H."""
    if u == "all":
        eye = np.eye(len(F))
        return np.linalg.inv(eye - F @ W) @ H @ np.linalg.inv(eye - W @ F)
    X, Y = F @ W, H @ W
    dG, P, dP = np.zeros_like(F), F, H
    for s in range(3, max(u) + 1):
        if s in u:
            dG = dG + u[s] * dP
        P, dP = X @ P, Y @ P + X @ dP
    return dG


def _solve(z, W, u, max_iter=40000):
    """Smallest solution of F = z E + S (F o G(F)) S^T, or None beyond the critical point."""
    D = len(W)
    F = np.zeros((D, D))
    F[0, 0] = z
    for _ in range(max_iter):
        try:
            Y = _shift(F @ W @ _block(F, W, u))
        except np.linalg.LinAlgError:
            return None
        Y[0, 0] += z
        if not np.isfinite(Y).all() or np.abs(Y[:6, :6]).max() > 1e3 or Y.min() < -1e-9:
            return None
        if np.abs(Y - F).max() < 1e-15 * max(1.0, Y.max()):
            return Y
        F = Y
    return F


def _perron(F, W, u):
    """Largest eigenvalue and eigenvector of the derivative of the right-hand side at F."""
    D = len(W)
    G = _block(F, W, u)
    H = 0.3 ** np.add.outer(np.arange(D, dtype=float), np.arange(D))
    H[0] = H[:, 0] = 0
    last = 0.0
    for _ in range(4000):
        Y = _shift(H @ W @ G + F @ W @ _block_derivative(F, H, W, u))
        t = Y.sum() / H.sum()
        H = Y / Y.sum()
        if abs(t - last) < 1e-14:
            break
        last = t
    return t, H


def _law(w, u, D):
    W = np.array([[w[k + l] for l in range(D)] for k in range(D)])
    Wp = np.array([[w[k + l + 1] for l in range(D)] for k in range(D)])
    a = w[:D]
    lo, hi = 0.0, 1.0
    while _solve(hi, W, u) is not None:
        hi *= 2
    for _ in range(30):  # the critical point: the derivative has spectral radius 1
        z = (lo + hi) / 2
        F = _solve(z, W, u)
        if F is not None and _perron(F, W, u)[0] < 1:
            lo = z
        else:
            hi = z
    zc = (lo + hi) / 2
    vals = []
    for eps in (1.6e-3, 4e-4, 1e-4):  # errors in sqrt(eps), removed by extrapolation
        F = _solve(zc * (1 - eps), W, u)
        C = _perron(F, W, u)[1]
        G, dG = _block(F, W, u), _block_derivative(F, C, W, u)
        N = Wp @ G
        zeta = a @ (C @ W @ G + F @ W @ dG) @ a
        x, y, p = a @ G, a @ dG, []
        for d in range(D - 1):
            p.append(w[d] * zc * (y @ a) / zeta)
            y = y @ N + (x @ Wp) @ dG
            x = x @ N
        vals.append(np.r_[p, np.abs(np.linalg.eigvals(N)).max()])
    r1, r2 = 2 * vals[1] - vals[0], 2 * vals[2] - vals[1]
    r = (4 * r2 - r1) / 3
    return zc, r[-1], r[:-1]


def typical_law_weighted(w, u=None, D=36):
    """Limit law p_0, p_1, ... of the degree of a vertex (formula (3) of the paper), as an array of
    length D - 1. The weights w must have at least 2 D entries and satisfy w[j + k] <= C w[j] w[k].
    Takes from a few seconds to half a minute. The numbers sum to 1 up to about 2e-5; a larger defect
    means that D is too small. For weights that decrease very fast, choose D such that w[2 D] does
    not underflow."""
    u = _faces(u)
    w = np.asarray(w, dtype=float)
    if len(w) < 2 * D or (w[:2 * D] <= 0).any():
        raise ValueError("w needs at least 2 D positive entries: extend w, or take a smaller D")
    # multiplying w_j by t^j multiplies the weight of D by t^(2 #diagonals) = t^(2 (#faces - 1)):
    # with u_s divided by t^2, the law is unchanged. This keeps the matrices bounded.
    if u != "all":
        _, lam, _ = _law(w, u, 14) if np.all(w[1:28] <= 2 * w[:27]) else (0, 2.0 * (w[1:6] / w[:5]).max(), 0)
        t = lam / 0.5
        w = w * t ** np.arange(len(w), dtype=float)
        u = {s: c / t ** 2 for s, c in u.items()}
    return _law(w, u, D)[2]


def typical_tail_weighted(w, u=None, D=36):
    """q_k = P(degree >= k) in the limit law, k = 0, 1, ..."""
    p = typical_law_weighted(w, u, D)
    return np.cumsum(p[::-1])[::-1]


def _partition(ns, w, u, K, scale):
    """Sum of the weights of the dissections of the n-gon with all degrees < K, for n in ns (times
    scale^(n-1))."""
    N = max(ns) - 1
    w = np.r_[np.asarray(w, dtype=float)[:K], np.zeros(K + 1)]
    W = np.array([[w[k + l] for l in range(K)] for k in range(K)])
    a = w[:K]
    m = 2 if u == "all" else max(u) - 1  # powers F^{o j}, j < m; for "all", the sum of all powers
    P = np.zeros((m, N + 1, K, K))  # P[j] = F^{o j}
    XW = np.zeros((N + 1, K, K))
    P[1, 1, 0, 0] = scale
    XW[1] = P[1, 1] @ W
    R = P[1].copy()  # sum of the powers, used when u = "all"
    out = {}
    for l in range(2, N + 1):
        left = XW[1:l]
        if u == "all":
            Phi = np.matmul(left, R[l - 1:0:-1]).sum(axis=0)
        else:
            Phi = np.zeros((K, K))
            for j in range(2, m + 1):
                Q = np.matmul(left, P[j - 1, l - 1:0:-1]).sum(axis=0)
                if j < m:
                    P[j, l] = Q
                Phi += u.get(j + 1, 0.0) * Q
        if l + 1 in ns:
            out[l + 1] = float(a @ Phi @ a)
        P[1, l] = _shift(Phi)
        XW[l] = P[1, l] @ W
        R[l] = P[1, l] + Phi
    return out


def exact_max_degree_law_weighted(ns, kmax, w, u=None, scale=0.2):
    """Exact law of the maximum degree: a dict n -> array of P(maximum degree < k), k = 0..kmax.

    ns: values of n; scale: any positive number close to the inverse growth rate of the partition
    function, to avoid under- and overflow. The unrestricted total uses matrices of size max(ns):
    meant for n up to about 100."""
    u = _faces(u)
    ns = sorted(set(int(n) for n in np.atleast_1d(ns)))
    w = np.asarray(w, dtype=float)
    full = _partition(ns, w, u, max(ns) - 1, scale)
    out = {n: np.zeros(kmax + 1) for n in ns}
    for k in range(1, kmax + 1):
        z = _partition(ns, w, u, k, scale)
        for n in ns:
            out[n][k] = z[n] / full[n] if full[n] > 0 else np.nan
    return out

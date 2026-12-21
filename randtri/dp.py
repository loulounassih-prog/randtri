"""Exact law of the maximum degree of triangulations weighted by vertex degrees.

A triangulation tau of P_n receives the weight prod_v w[deg(v)] (deg = number of diagonals).
F_l(x, y) is the total weight of triangulations of a polygon with l + 1 vertices whose base
endpoints carry x and y edges (base excluded), interior vertices weighted. The recursion splits
along the triangle on the base. Truncating w beyond K gives P(Delta <= K) = Z_n^(K) / Z_n."""
import numpy as np


def _Z(N, K, w, scale):
    D = K + 2
    w = np.asarray(w, dtype=float)
    wk = np.zeros(2 * D + 2)
    wk[: min(len(w), K + 1)] = w[: K + 1]
    F = np.zeros((N + 1, D, D))
    AW = np.zeros((N + 1, D, D))
    F[1, 0, 0] = scale
    u = np.arange(D)
    Wmat = wk[u[:, None] + u[None, :]]  # Wmat[u, v] = w[u + v] (zero beyond K)
    Wmat[(u[:, None] + u[None, :]) > K] = 0.0
    Z = np.zeros(N + 1)
    for l in range(1, N):
        if l >= 2:
            acc = np.zeros((D - 1, D - 1))
            for l1 in range(1, l):
                acc += AW[l1, : D - 1, :] @ F[l - l1, :, : D - 1]
            F[l, 1:, 1:] += acc
        AW[l] = F[l] @ Wmat
    for n in range(3, N + 1):
        l = n - 1
        wx = wk[: D - 1]
        Z[n] = wx @ F[l, 1:, 1:] @ wx
    return Z


def exact_max_degree_law(N, Kmax, w=None, scale=0.25):
    """Return P[n][K] = P(Delta_n <= K) for 3 <= n <= N and 0 <= K <= Kmax.

    w: weights indexed by the number of diagonals (default: uniform triangulations).
    scale: normalisation of the base case, to avoid under/overflow (0.25 suits uniform weights;
    use 1 / growth rate for other weights)."""
    if w is None:
        w = np.ones(Kmax + N + 2)
    w = np.asarray(w, dtype=float)
    Kfull = N
    Zall = _Z(N, Kfull, w, scale)
    out = {}
    tables = [_Z(N, K, w, scale) for K in range(Kmax + 1)]
    for n in range(3, N + 1):
        out[n] = np.array([tables[K][n] / Zall[n] for K in range(Kmax + 1)])
    return out

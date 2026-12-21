"""Typical degree laws and predictions for the maximum degree."""
import numpy as np
from math import comb


def _tail_from_pmf(pmf):
    pmf = np.asarray(pmf, dtype=float)
    t = pmf[::-1].cumsum()[::-1]
    return np.clip(t, 0.0, 1.0)


def typical_tail_triangulation(mu, kmax=400):
    """q_k = P(xi + rho >= k) for triangulations whose blue tree is BGW(mu), k = 0..kmax.
    rho = 0 w.p. 1 - mu_0, and P(rho = a) = mu_0^2 (1 - mu_0)^(a-1) for a >= 1."""
    mu = np.asarray(mu, dtype=float)
    p0 = mu[0]
    a = np.arange(1, kmax + 1)
    rho = np.concatenate([[1 - p0], p0 ** 2 * (1 - p0) ** (a - 1)])
    xi = np.zeros(kmax + 1)
    xi[: min(len(mu), kmax + 1)] = mu[: kmax + 1]
    xi[kmax] += mu[kmax + 1:].sum()
    pmf = np.convolve(xi, rho)[: kmax + 1]
    tail = _tail_from_pmf(pmf)
    tail = tail + max(0.0, 1.0 - pmf.sum())  # mass beyond kmax
    return np.clip(tail, 0, 1)


def typical_tail_dissection(mu0, kmax=400):
    """P(deg >= k) = (1 - mu0)^k (1 + k mu0) for Boltzmann dissections."""
    k = np.arange(kmax + 1)
    return (1 - mu0) ** k * (1 + k * mu0)


def typical_tail_pairs(kmax=400):
    """Summed degree of two independent uniform triangulations: negative binomial (4, 1/2)."""
    pmf = np.array([comb(j + 3, 3) * 0.5 ** (j + 4) for j in range(kmax + 1)])
    return _tail_from_pmf(pmf) + max(0.0, 1 - pmf.sum())


def typical_tail_stacked(d, kmax=2000):
    """P(deg >= k) for the vertex inserted at the root of a (d+1)-ary BGW tree: d + 1 + N."""
    K = kmax + 1
    a, b = d / (d + 1), 1 / (d + 1)
    F = np.zeros(K)
    F[0] = a
    for _ in range(K):
        Fd = np.zeros(K)
        Fd[0] = 1
        for _ in range(d):
            Fd = np.convolve(Fd, F)[:K]
        G = np.zeros(K)
        G[0] = a
        G[1:] = b * Fd[: K - 1]
        if np.allclose(G, F, atol=1e-16):
            break
        F = G
    D = np.zeros(K)
    D[0] = 1
    for _ in range(d + 1):
        D = np.convolve(D, F)[:K]
    tailN = _tail_from_pmf(D)
    out = np.ones(kmax + 1)
    for k in range(kmax + 1):
        j = k - d - 1
        out[k] = 1.0 if j <= 0 else (tailN[j] if j < K else 0.0)
    return out


def predicted_cdf_max(tail, n):
    """k -> (1 - P(Y >= k))^n: the law of the maximum of n independent typical degrees."""
    return (1 - np.asarray(tail)) ** n


def expected_max(tail, n):
    """Expected maximum of n independent typical degrees: sum over k >= 1 of P(max >= k)."""
    tail = np.asarray(tail)
    return float(np.sum(1 - predicted_cdf_max(tail, n)[1:]))


def unique_max_probability(tail, n):
    """Poisson prediction for P(the maximum is attained at a single vertex)."""
    tail = np.asarray(tail)
    pk = tail[:-1] - tail[1:]
    return float(np.sum(n * pk * np.exp(-n * tail[:-1])))

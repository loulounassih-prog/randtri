"""Exact samplers based on the cyclic lemma.

A plane tree is coded by its Lukasiewicz sequence (numbers of children in depth-first
order). A sequence whose terms satisfy sum(c - 1) = -1 has exactly one cyclic rotation that
is a Lukasiewicz sequence; for i.i.d. terms conditioned on the sum, this rotation is a
Bienayme-Galton-Watson tree conditioned on its size. Cutting the sequence after each leaf
gives the same statement for trees conditioned on their number of leaves.
"""
import numpy as np


def lukasiewicz_rotation(seq):
    """Rotate a sequence with sum(c - 1) = -1 into the Lukasiewicz sequence of a tree."""
    seq = np.asarray(seq)
    s = np.cumsum(seq - 1)
    if s[-1] != -1:
        raise ValueError("sum(c - 1) must be -1")
    pos = int(np.argmin(s))  # first position of the minimum
    return np.roll(seq, -(pos + 1))


def sample_size_conditioned(mu, M, rng=None, K0=400, batch=None):
    """Lukasiewicz sequence of a BGW(mu) tree conditioned to have M vertices.

    Counts of each value are drawn by a multinomial law (values above K0 are grouped and drawn
    afterwards), accepted if the total is M - 1, shuffled and rotated."""
    rng = np.random.default_rng(rng)
    mu = np.asarray(mu, dtype=float)
    K = len(mu) - 1
    K0 = min(K0, K)
    head = mu[:K0 + 1]
    tail_mass = mu[K0 + 1:].sum()
    pv = np.append(head, tail_mass)
    pv = pv / pv.sum()
    tailc = np.cumsum(mu[K0 + 1:] / tail_mass) if tail_mass > 0 else np.array([])
    vals = np.arange(K0 + 1)
    if batch is None:
        batch = int(30 * M ** 0.5) + 50
    while True:
        N = rng.multinomial(M, pv, size=batch)
        s = N[:, :K0 + 1] @ vals
        nt = N[:, K0 + 1]
        for i in np.nonzero(s <= M - 1)[0]:
            tv = np.array([], dtype=np.int64)
            if nt[i] > 0:
                tv = K0 + 1 + np.searchsorted(tailc, rng.random(nt[i]))
            if s[i] + tv.sum() != M - 1:
                continue
            seq = np.concatenate([np.repeat(vals, N[i, :K0 + 1]), tv]).astype(np.int64)
            rng.shuffle(seq)
            return lukasiewicz_rotation(seq)


def _composition(total, parts, rng):
    """Uniform weak composition of `total` into `parts` non-negative integers."""
    if parts == 1:
        return np.array([total])
    cuts = np.sort(rng.choice(total + parts - 1, parts - 1, replace=False))
    b = np.concatenate(([-1], cuts, [total + parts - 1]))
    return np.diff(b) - 1


def sample_leaf_conditioned(mu, L, rng=None, max_tries=10 ** 7):
    """Lukasiewicz sequence of a BGW(mu) tree conditioned to have L leaves.

    By the cyclic lemma for units, the sequence cut after each leaf is a sequence of L i.i.d.
    units conditioned on a total increment -1. The number K of internal vertices is negative
    binomial; their numbers of children are i.i.d. with law mu given xi >= 1. Fast exact paths are
    used when these numbers are constant (p-angulations) or 2 + geometric (uniform dissections)."""
    rng = np.random.default_rng(rng)
    mu = np.asarray(mu, dtype=float)
    mu0 = mu[0]
    pos = mu[1:] / mu[1:].sum()
    support = np.nonzero(pos)[0] + 1
    geometric_case = None
    if len(support) == 1:
        kind, f = "constant", int(support[0])
    else:
        # test mu_j = a c^(j-1) for j >= 2, mu_1 = 0 (uniform dissections and their tilts)
        if mu[1] == 0 and np.all(mu[2:] > 0):
            r = mu[3:] / mu[2:-1]
            if np.allclose(r, r[0], rtol=1e-9, atol=0):
                kind, geometric_case = "geometric", r[0]
            else:
                kind = "general"
        else:
            kind = "general"
    cdf = np.cumsum(pos)
    for _ in range(max_tries):
        K = rng.negative_binomial(L, mu0)
        if kind == "constant":
            if K * (f - 1) - L != -1:
                continue
            vals = np.full(K, f)
        elif kind == "geometric":
            if K == 0:
                if L != 1:
                    continue
                vals = np.array([], dtype=np.int64)
            else:
                T = rng.negative_binomial(K, 1 - geometric_case)
                if T + K - L != -1:
                    continue
                vals = 2 + _composition(T, K, rng)
        else:
            vals = np.searchsorted(cdf, rng.random(K)) + 1
            if vals.sum() - K - L != -1:
                continue
        runs = _composition(K, L, rng)
        seq = np.zeros(K + L, dtype=np.int64)
        ends = np.cumsum(runs + 1) - 1
        mask = np.ones(K + L, bool)
        mask[ends] = False
        seq[mask] = vals
        return lukasiewicz_rotation(seq)
    raise RuntimeError("rejection failed; is mu critical?")


def sample_stacked_tree(d, m, rng=None):
    """Lukasiewicz sequence of a uniform (d+1)-ary tree with m internal nodes."""
    rng = np.random.default_rng(rng)
    N = (d + 1) * m + 1
    seq = np.zeros(N, dtype=np.int64)
    seq[:m] = d + 1
    rng.shuffle(seq)
    return lukasiewicz_rotation(seq)


def sample_leaf_weighted(mu, L, size, rng=None):
    """Weighted samples of BGW(mu) trees conditioned to have L leaves, for heavy-tailed mu, critical
    or not: a list of Lukasiewicz sequences and an array of importance weights.

    `sample_leaf_conditioned` waits until the constraint is met by chance, which is hopeless when mu
    has a mean smaller than 1 (one very large face is needed). Here one internal vertex, chosen
    uniformly, receives the number of children that satisfies the constraint. The density of the
    result with respect to the target law is proportional to the harmonic mean of the mu[c] over the
    internal vertices, which is the returned weight (normalised to mean 1)."""
    rng = np.random.default_rng(rng)
    mu = np.asarray(mu, dtype=float)
    if len(mu) < 3 or mu[1] != 0:
        raise ValueError("this sampler needs mu[1] = 0")
    cdf = np.cumsum(mu[2:]) / mu[2:].sum()
    seqs, weights = [], []
    while len(seqs) < size:
        runs = rng.geometric(mu[0], size=L) - 1  # internal vertices before each leaf
        K = int(runs.sum())
        if K == 0:
            continue
        c = np.minimum(np.searchsorted(cdf, rng.random(K)), len(cdf) - 1) + 2
        i = rng.integers(K)
        c[i] = L - 1 + K - (c.sum() - c[i])  # sum(c - 1) = L - 1
        if c[i] < 2 or c[i] >= len(mu) or mu[c[i]] == 0:
            continue
        seq = np.zeros(K + L, dtype=np.int64)
        mask = np.ones(K + L, bool)
        mask[np.cumsum(runs + 1) - 1] = False
        seq[mask] = c
        seqs.append(lukasiewicz_rotation(seq))
        weights.append(K / np.sum(1.0 / mu[c]))
    weights = np.array(weights)
    return seqs, weights / weights.mean()

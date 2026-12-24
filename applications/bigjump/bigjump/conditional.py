"""Exact Monte Carlo for i.i.d. variables conditioned on their sum.

To sample (X_1, ..., X_N) i.i.d. with density f given X_1 + ... + X_N = s, draw X_1..X_{N-1}
from a proposal and set X_N = s - (X_1 + ... + X_{N-1}); the importance weight
prod_{i<N} f(X_i) f(X_N) / proposal(X_1..X_{N-1}) makes the estimate exact. The proposal is a
defensive mixture of the law shifted by c s/N, and exchangeability is used to put the largest loss on the free
coordinate. Shifts for c in [0, 1]: c = 0 suits the big-jump regime (one variable
absorbs the deficit), c = 1 the democratic regime (the deficit is shared), and intermediate values
the transition.
This is the continuous analogue of the conditioned i.i.d. sequences behind random trees."""
import numpy as np
from scipy.special import logsumexp


def _weighted_quantile(x, w, q):
    o = np.argsort(x)
    x, w = x[o], w[o]
    c = np.cumsum(w) / w.sum()
    return float(np.interp(q, c, x))


def conditional_concentration(sampler, logpdf, N, total, n_mc=20000, rng=None, threshold=0.5):
    """Conditional law of the concentration C = max_i(-X_i) / (-sum_i X_i) given sum X_i = total < 0.

    sampler(shape, rng) draws i.i.d. variables, logpdf is their log-density (vectorised).
    Returns the weighted mean of C, P(C > threshold), quartiles and the effective sample size."""
    rng = np.random.default_rng(rng)
    shifts = (total / N) * np.linspace(0.0, 1.0, 6)
    comp = rng.integers(len(shifts), size=n_mc)
    X = sampler((n_mc, N - 1), rng) + shifts[comp][:, None]
    last = total - X.sum(axis=1)
    lf = logpdf(X).sum(axis=1)
    lq = logsumexp(np.stack([logpdf(X - c).sum(axis=1) for c in shifts]), axis=0) - np.log(len(shifts))
    lw = lf + logpdf(last) - lq
    # by exchangeability, E[g] = N E[g ; X_N is the smallest]: keep only such samples, which
    # removes the high-variance configurations where the big jump falls on X_1..X_{N-1}
    lw = np.where(last <= X.min(axis=1), lw, -np.inf)
    lw -= lw.max()
    w = np.exp(lw)
    C = np.maximum((-X).max(axis=1), -last) / (-total)
    ess = w.sum() ** 2 / (w ** 2).sum()
    return {
        "mean": float((w * C).sum() / w.sum()),
        "p_big": float((w * (C > threshold)).sum() / w.sum()),
        "q25": _weighted_quantile(C, w, 0.25),
        "q50": _weighted_quantile(C, w, 0.5),
        "q75": _weighted_quantile(C, w, 0.75),
        "ess": float(ess),
    }


def big_jump_curve(sampler, logpdf, N, sizes, n_mc=20000, rng=None, threshold=0.5):
    """P(one variable carries more than `threshold` of the loss | sum = -size), for several sizes
    expressed in units of the standard deviation of one variable."""
    rng = np.random.default_rng(rng)
    out = []
    for s in sizes:
        r = conditional_concentration(sampler, logpdf, N, -s, n_mc, rng, threshold)
        out.append((r["p_big"], r["mean"], r["ess"]))
    return np.array(out)

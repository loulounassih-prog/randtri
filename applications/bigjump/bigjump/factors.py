"""Statistical factor models: principal components and bootstrap simulation.

The baseline models for crash days are all of the form
    returns = factors x loadings + idiosyncratic part,
with the idiosyncratic parts independent across stocks. With k = 0 factors this is the
'independent stocks' model; with k = 1 it is a one-factor (market) model."""
import numpy as np


def pca_factors(X, k):
    """Fit k principal-component factors to a T x N panel of returns.

    Returns a dict with the mean (N,), loadings V (N x k, orthonormal columns), factor scores
    F (T x k), residuals E (T x N) and the share of variance explained by each factor."""
    X = np.asarray(X, dtype=float)
    mean = X.mean(axis=0)
    Xc = X - mean
    if k == 0:
        return {"mean": mean, "V": np.zeros((X.shape[1], 0)), "F": np.zeros((X.shape[0], 0)),
                "E": Xc, "explained": np.array([])}
    cov = np.cov(Xc, rowvar=False)
    vals, vecs = np.linalg.eigh(cov)
    order = np.argsort(vals)[::-1]
    vals, vecs = vals[order], vecs[:, order]
    V = vecs[:, :k]
    if V[:, 0].sum() < 0:  # orient the market factor so that a market fall is a negative score
        V[:, 0] = -V[:, 0]
    F = Xc @ V
    E = Xc - F @ V.T
    return {"mean": mean, "V": V, "F": F, "E": E, "explained": vals[:k] / vals.sum()}


def stress_strata(fit, n_strata=20):
    """Label each day by the quantile bin (n_strata bins) of the absolute market-factor score."""
    m = np.abs(fit["F"][:, 0])
    edges = np.quantile(m, np.linspace(0, 1, n_strata + 1)[1:-1])
    return np.searchsorted(edges, m, side="right")


def simulate_factor_bootstrap(fit, T_sim, rng=None, strata=None):
    """Simulate T_sim days from a fitted factor model, non-parametrically.

    Factor scores are resampled jointly by day (keeping their fat tails and joint law). Each stock's
    residual is resampled from its own history, independently across stocks. By default residuals
    are also independent of the factors. With `strata` (one integer label per day, for instance
    `stress_strata(fit)`), each residual is drawn from a day with the same label as the simulated
    factor day: residuals then keep the link between market stress and idiosyncratic volatility,
    and only that link."""
    rng = np.random.default_rng(rng)
    T, N = fit["E"].shape
    days = rng.integers(T, size=T_sim)
    X = fit["F"][days] @ fit["V"].T if fit["V"].shape[1] else np.zeros((T_sim, N))
    if strata is None:
        idx = rng.integers(T, size=(T_sim, N))
    else:
        strata = np.asarray(strata)
        order = np.argsort(strata, kind="stable")
        labels, start, count = np.unique(strata[order], return_index=True, return_counts=True)
        pos = np.searchsorted(labels, strata[days])
        u = rng.random((T_sim, N))
        idx = order[start[pos][:, None] + (u * count[pos][:, None]).astype(int)]
    X = X + fit["E"][idx, np.arange(N)[None, :]] + fit["mean"][None, :]
    return X


def explained_variance_curve(X, kmax=10):
    """Cumulative share of the variance explained by the first kmax principal components."""
    X = np.asarray(X, dtype=float)
    vals = np.sort(np.linalg.eigvalsh(np.cov(X - X.mean(0), rowvar=False)))[::-1]
    return np.cumsum(vals[:kmax]) / vals.sum()

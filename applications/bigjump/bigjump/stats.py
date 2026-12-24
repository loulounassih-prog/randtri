"""Tail and extremal statistics."""
import numpy as np


def hill_estimator(x, k):
    """Hill estimator of the tail index alpha from the k largest values of |x|."""
    a = np.sort(np.abs(np.asarray(x)))[::-1]
    return 1.0 / np.mean(np.log(a[:k] / a[k]))


def extremal_index_intervals(x, u):
    """Ferro-Segers intervals estimator of the extremal index for exceedances of u."""
    idx = np.nonzero(np.asarray(x) > u)[0]
    if len(idx) < 3:
        return np.nan
    T = np.diff(idx)
    if T.max() <= 2:
        th = 2 * T.sum() ** 2 / ((len(T)) * (T ** 2).sum())
    else:
        th = 2 * (T - 1).sum() ** 2 / (len(T) * ((T - 1) * (T - 2)).sum())
    return float(min(1.0, th))


def extremal_index_runs(x, u, r=5):
    """Runs estimator: exceedances separated by fewer than r non-exceedances form a cluster."""
    idx = np.nonzero(np.asarray(x) > u)[0]
    if len(idx) == 0:
        return np.nan
    clusters = 1 + np.sum(np.diff(idx) > r)
    return clusters / len(idx)


def worst_day_var(x, horizon, level=0.99, theta=1.0):
    """Quantile of the worst daily loss over `horizon` days from the marginal empirical law:
    P(max loss <= v) ~ F(v)^(horizon * theta). Returns v."""
    losses = np.sort(-np.asarray(x))
    p = level ** (1.0 / (horizon * theta))
    return float(np.quantile(losses, p))


# ----------------------------------------------------------------------------------------------
# Extremal index: sensitivity, uncertainty and stability


def theta_threshold_curve(x, quantiles, r=10):
    """Both estimators of the extremal index for thresholds at the given quantiles of x."""
    x = np.asarray(x)
    out = []
    for q in quantiles:
        u = np.quantile(x, q)
        out.append((q, extremal_index_intervals(x, u), extremal_index_runs(x, u, r)))
    return np.array(out)


def block_bootstrap(x, block, rng):
    """One moving-block bootstrap resample of a time series (keeps clusters within blocks)."""
    x = np.asarray(x)
    n = len(x)
    starts = rng.integers(0, n - block + 1, size=int(np.ceil(n / block)))
    return np.concatenate([x[s:s + block] for s in starts])[:n]


def theta_bootstrap(x, q=0.99, B=200, block=250, rng=None):
    """Bootstrap distribution of the intervals estimator at the q-quantile threshold."""
    rng = np.random.default_rng(rng)
    out = []
    for _ in range(B):
        y = block_bootstrap(x, block, rng)
        out.append(extremal_index_intervals(y, np.quantile(y, q)))
    return np.array(out)


def rolling_theta(x, dates, window_years=15, step_years=1, q=0.98, r=10):
    """Extremal index estimated on rolling windows of calendar years."""
    import pandas as pd
    dates = pd.DatetimeIndex(dates)
    years = np.arange(dates.year.min(), dates.year.max() - window_years + 2, step_years)
    out = []
    for y0 in years:
        m = (dates.year >= y0) & (dates.year < y0 + window_years)
        xs = np.asarray(x)[m]
        if len(xs) < 250 * window_years * 0.8:
            continue
        u = np.quantile(xs, q)
        out.append((y0 + window_years / 2, extremal_index_intervals(xs, u), extremal_index_runs(xs, u, r)))
    return np.array(out)


# ----------------------------------------------------------------------------------------------
# Counts of extreme days: Poisson (no clustering) against compound Poisson (clusters)


def yearly_exceedance_counts(x, dates, u):
    """Number of days per calendar year with x > u (complete years only)."""
    import pandas as pd
    s = pd.Series(np.asarray(x) > u, index=pd.DatetimeIndex(dates))
    g = s.groupby(s.index.year)
    sizes = g.size()
    full = sizes[sizes >= 0.9 * sizes.median()].index
    return g.sum().loc[full].astype(int).values


def poisson_pmf(lam, kmax):
    """Poisson probabilities of 0, ..., kmax with mean lam."""
    from scipy import stats
    return stats.poisson.pmf(np.arange(kmax + 1), lam)


def compound_poisson_geometric_pmf(mean_count, theta, kmax):
    """Law of the number of exceedances when clusters arrive as a Poisson process and have
    geometric sizes with mean 1/theta (P(size = s) = theta (1 - theta)^(s-1)). The mean count is
    kept equal to `mean_count`, so the number of clusters has mean theta * mean_count."""
    lam = theta * mean_count
    f = np.zeros(kmax + 1)
    s = np.arange(1, kmax + 1)
    f[1:] = theta * (1 - theta) ** (s - 1)
    # Panjer recursion for a compound Poisson law
    g = np.zeros(kmax + 1)
    g[0] = np.exp(-lam)
    for k in range(1, kmax + 1):
        j = np.arange(1, k + 1)
        g[k] = lam / k * np.sum(j * f[j] * g[k - j])
    return g


def dispersion_theta(counts):
    """Extremal index implied by the dispersion of counts: for geometric clusters,
    Var / Mean = (2 - theta) / theta, hence theta = 2 / (D + 1)."""
    c = np.asarray(counts, dtype=float)
    D = c.var(ddof=1) / c.mean()
    return float(min(1.0, 2.0 / (D + 1.0))), float(D)

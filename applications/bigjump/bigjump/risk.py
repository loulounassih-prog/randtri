"""Risk measures and their backtests: value at risk (VaR), expected shortfall (ES), and the tests
used to judge forecasts out of sample.

Conventions: L = -r is the loss. VaR at level a (say 0.99) is the a-quantile of the loss; ES at level
a is the mean loss beyond the VaR. A violation is a day where the loss exceeds the VaR forecast."""
import numpy as np
from scipy import stats


# ------------------------------------------------------------------------------------------------
# VaR and ES of a location-scale loss: L = -mu + sigma * Y, with Y a standardized loss


def var_es_normal(sigma, level, mu=0.0):
    """VaR and ES of the loss when returns are N(mu, sigma^2)."""
    q = stats.norm.ppf(level)
    return -mu + sigma * q, -mu + sigma * stats.norm.pdf(q) / (1 - level)


def var_es_t(sigma, nu, level, mu=0.0):
    """VaR and ES of the loss when returns are mu + sigma * T, with T a unit-variance Student-t."""
    s = np.sqrt((nu - 2) / nu)
    q = stats.t.ppf(level, nu)
    es = stats.t.pdf(q, nu) / (1 - level) * (nu + q ** 2) / (nu - 1)
    return -mu + sigma * s * q, -mu + sigma * s * es


def gpd_tail(y, frac=0.10):
    """Generalized Pareto fit to the largest `frac` of the values y (peaks over threshold).

    Returns the threshold u, the shape xi, the scale beta, the sample size n and the number k of
    excesses. Used on standardized residual losses, as in McNeil and Frey (2000)."""
    y = np.sort(np.asarray(y, dtype=float))
    n = len(y)
    k = max(20, int(frac * n))
    u = y[n - k - 1]
    xi, _, beta = stats.genpareto.fit(y[n - k:] - u, floc=0)
    return {"u": float(u), "xi": float(xi), "beta": float(beta), "n": n, "k": k}


def gpd_var_es(tail, level):
    """VaR and ES of the standardized loss at `level` from a GPD tail (level beyond the threshold)."""
    u, xi, beta, n, k = tail["u"], tail["xi"], tail["beta"], tail["n"], tail["k"]
    p = (n / k) * (1 - level)
    if abs(xi) < 1e-6:  # exponential limit
        q = u - beta * np.log(p)
        return q, q + beta
    q = u + beta / xi * (p ** (-xi) - 1)
    return q, (q + beta - xi * u) / (1 - xi)


# ------------------------------------------------------------------------------------------------
# Backtests of VaR and ES


def kupiec(hits, level):
    """Unconditional coverage test (Kupiec, 1995): is the violation rate equal to 1 - level?
    Returns the likelihood-ratio statistic and its p-value (chi-square, 1 degree of freedom)."""
    hits = np.asarray(hits, dtype=bool)
    n, x, p = len(hits), int(hits.sum()), 1 - level
    phat = x / n
    ll0 = (n - x) * np.log(1 - p) + x * np.log(p)
    ll1 = (n - x) * np.log(1 - phat) + x * np.log(phat) if 0 < x < n else 0.0
    lr = -2 * (ll0 - ll1)
    return float(lr), float(stats.chi2.sf(lr, 1))


def christoffersen(hits, level):
    """Independence and conditional coverage tests (Christoffersen, 1998). Under a correct model,
    a violation today does not make one tomorrow more likely. Returns the p-values of the
    independence test (1 degree of freedom) and of the joint test with Kupiec's (2 degrees)."""
    h = np.asarray(hits, dtype=int)
    a, b = h[:-1], h[1:]
    n00, n01 = int(((a == 0) & (b == 0)).sum()), int(((a == 0) & (b == 1)).sum())
    n10, n11 = int(((a == 1) & (b == 0)).sum()), int(((a == 1) & (b == 1)).sum())

    def xlogy(x, y):
        return x * np.log(y) if x > 0 else 0.0

    p01 = n01 / max(n00 + n01, 1)
    p11 = n11 / max(n10 + n11, 1)
    p = (n01 + n11) / max(n00 + n01 + n10 + n11, 1)
    ll0 = xlogy(n00 + n10, 1 - p) + xlogy(n01 + n11, p)
    ll1 = xlogy(n00, 1 - p01) + xlogy(n01, p01) + xlogy(n10, 1 - p11) + xlogy(n11, p11)
    lr_ind = -2 * (ll0 - ll1)
    lr_uc, _ = kupiec(hits, level)
    return float(stats.chi2.sf(lr_ind, 1)), float(stats.chi2.sf(lr_uc + lr_ind, 2))


def es_exceedance_test(loss, var, es, scale, B=2000, rng=None):
    """Backtest of ES (McNeil and Frey, 2000). On the days where the loss exceeds the VaR, the
    exceedance residuals (loss - ES) / scale have mean zero if the ES is right. One-sided bootstrap
    test against a positive mean (ES too low). Returns the mean ratio loss / ES on those days, the
    p-value and the number of days."""
    rng = np.random.default_rng(rng)
    m = loss > var
    if m.sum() < 5:
        return np.nan, np.nan, int(m.sum())
    res = (loss[m] - es[m]) / scale[m]
    t = res.mean()
    c = res - t
    boot = rng.choice(c, size=(B, len(c))).mean(axis=1)
    return float((loss[m] / es[m]).mean()), float((boot >= t).mean()), int(m.sum())


# ------------------------------------------------------------------------------------------------
# Scoring of volatility and quantile forecasts


def qlike(y, v):
    """QLIKE loss of a variance forecast v for the outcome y, in the form log v + y^2 / v.
    Robust to the noise of y^2 as a proxy of the variance (Patton, 2011); lower is better."""
    return np.log(v) + y ** 2 / v


def newey_west_se(d, lag):
    """Standard error of the mean of a series, robust to autocorrelation up to `lag` (Bartlett)."""
    d = np.asarray(d, dtype=float) - np.mean(d)
    n = len(d)
    g = np.dot(d, d) / n
    for j in range(1, lag + 1):
        g += 2 * (1 - j / (lag + 1)) * np.dot(d[j:], d[:-j]) / n
    return float(np.sqrt(g / n))


def diebold_mariano(loss_a, loss_b, lag=10):
    """Diebold-Mariano test of equal accuracy from two series of losses: t-statistic of the mean of
    loss_a - loss_b (negative: a is better) and its two-sided p-value."""
    d = np.asarray(loss_a) - np.asarray(loss_b)
    t = float(np.mean(d) / newey_west_se(d, lag))
    return t, float(2 * stats.norm.sf(abs(t)))


def pinball(y, q, level):
    """Quantile (pinball) loss of the forecast q of the level-quantile of y: a proper scoring rule,
    lower is better. Rewards forecasts that are both well calibrated and sharp."""
    y, q = np.asarray(y), np.asarray(q)
    return np.mean(np.maximum(level * (y - q), (level - 1) * (y - q)))

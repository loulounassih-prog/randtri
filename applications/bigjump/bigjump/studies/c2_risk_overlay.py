"""Study C2: a risk overlay for market-neutral portfolios, out of sample.

Question. Study A2 found that the large losses of market-neutral portfolios come with a volatility
common to all stocks, not with single-name blow-ups. Does a risk model that tracks this common
volatility forecast the risk of such portfolios better, and does scaling the exposure with it make
their losses less extreme?

Portfolios. Each day, the stocks' returns are hedged against 3 principal components estimated on
the previous 500 days (re-estimated every 21 days): the residual e_t is what a factor-hedged book
earns. A book holds every stock with weight +1/N or -1/N (random signs); 200 books are drawn.

Forecasts of the book's variance for day t, all from data before t:
  - constant: the average of the book's squared P&L so far;
  - own EWMA: an EWMA of the book's own squared P&L (lambda = 0.94), the usual volatility target;
  - diagonal, fast: sum_i w_i^2 sigma_i^2, with sigma_i^2 an EWMA of each stock's squared residual
    (lambda = 0.94): the specific-risk part of a standard factor risk model, which treats the
    residuals as independent;
  - diagonal, slow: the same with lambda = 0.99;
  - common volatility: the slow diagonal model multiplied by a fast common factor c_t^2, an EWMA
    (lambda = 0.9) of the squared daily median of |e_t,i| / sigma_i. The median over 49 stocks
    measures the common volatility of a day precisely, and a single big jump does not move it (as
    in study A2).
The common-volatility model differs from the slow diagonal model by the common factor only: their
comparison is the test of the hypothesis.

Evaluation, from day 750 on: the QLIKE loss of the variance forecasts with Diebold-Mariano tests
against the two diagonal models; the tails of the standardized P&L; and the book scaled by
1 / forecast volatility (the overlay), compared at equal realized volatility."""
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt

from .. import risk
from ._common import BLUE, YELLOW, RED, GREY, GREEN, save

FORECASTERS = ["constant", "own EWMA", "diagonal, fast", "diagonal, slow", "common volatility"]
COLORS = dict(zip(FORECASTERS, [GREY, YELLOW, BLUE, GREEN, RED]))


def rolling_residuals(X, k=3, window=500, refit=21):
    """Out-of-sample residuals of a k-factor model: on day t, loadings and means are those estimated
    on the `window` days before the last refit. Rows before `window` are NaN."""
    T, N = X.shape
    E = np.full((T, N), np.nan)
    for t0 in range(window, T, refit):
        W = X[t0 - window:t0]
        mu = W.mean(axis=0)
        vals, vecs = np.linalg.eigh(np.cov(W - mu, rowvar=False))
        V = vecs[:, np.argsort(vals)[::-1][:k]]
        Y = X[t0:t0 + refit] - mu
        E[t0:t0 + refit] = Y - (Y @ V) @ V.T
    return E


def ewma_forecast(x2, lam, init=20):
    """Forecast of E[x_t^2] from x_s^2, s < t, column by column (rows: days)."""
    x2 = np.asarray(x2, dtype=float)
    v = np.empty_like(x2)
    v[0] = x2[:init].mean(axis=0)
    for t in range(1, len(x2)):
        v[t] = lam * v[t - 1] + (1 - lam) * x2[t - 1]
    return v


def common_factor(e, slow_var, lam_c):
    """Fast common volatility factor c_t^2 (forecast for day t from days < t), normalized to 1 on
    average: EWMA of (m_s / kappa_s)^2, where m_s is the median over stocks of |e_s,i| / sigma_s,i
    and kappa_s the running mean of m up to s."""
    m = np.median(np.abs(e) / np.sqrt(slow_var), axis=1)
    kappa = np.cumsum(m) / np.arange(1, len(m) + 1)
    return ewma_forecast((m / kappa) ** 2, lam_c)


def forecasts(e, P, N, lam=0.94, lam_slow=0.99, lam_c=0.9):
    """Variance forecasts of the books' P&L (days x books) by the five models."""
    T, B = P.shape
    own = ewma_forecast(P ** 2, lam)
    const = np.vstack([P[:1] ** 2, np.cumsum(P ** 2, axis=0)[:-1] / np.arange(1, T)[:, None]])
    diag = ewma_forecast(e ** 2, lam).sum(axis=1) / N ** 2
    slow = ewma_forecast(e ** 2, lam_slow)
    common = slow.sum(axis=1) / N ** 2 * common_factor(e, slow, lam_c)
    return {"constant": const, "own EWMA": own,
            "diagonal, fast": np.repeat(diag[:, None], B, axis=1),
            "diagonal, slow": np.repeat(slow.sum(axis=1)[:, None] / N ** 2, B, axis=1),
            "common volatility": np.repeat(common[:, None], B, axis=1)}


def study_c2(R, out, rng, k=3, window=500, refit=21, n_books=200, warmup=250, lam_c=0.9,
             sensitivity=(0.8, 0.9, 0.94, 0.97)):
    """R: returns (dates x tickers). k: factors hedged. window, refit: estimation window and refit
    interval of the factor model, in days. n_books: random-sign books. warmup: days of residuals
    before the evaluation starts (the forecasts need a history)."""
    X = R.values
    T, N = X.shape
    if T < window + warmup + 250:
        return {"skipped": "series too short"}
    E = rolling_residuals(X, k, window, refit)[window:]
    dates = R.index[window:]
    S = rng.choice([-1.0, 1.0], size=(N, n_books))
    P = E @ S / N  # daily P&L of each book (days x books)
    F = forecasts(E, P, N, lam_c=lam_c)
    ev = slice(warmup, None)
    Pe = P[ev]
    res = {"start": str(dates[warmup].date()), "end": str(dates[-1].date()), "books": n_books,
           "n_days": int(len(Pe)), "table": {}}
    ql = {f: risk.qlike(Pe, F[f][ev]) for f in FORECASTERS}
    years = np.asarray(dates[ev].year)
    for f in FORECASTERS:
        u = Pe / np.sqrt(F[f][ev])  # standardized P&L
        z = u / u.std(axis=0, keepdims=True)  # the overlay book, scaled to unit realized volatility
        n_tail = max(1, int(0.01 * len(z)))
        es99 = np.sort(-z, axis=0)[-n_tail:].mean(axis=0)
        yearly = pd.DataFrame(z).groupby(years).std()
        dm = {}
        for ref, key in (("diagonal, fast", "fast"), ("diagonal, slow", "slow")):
            t, p = risk.diebold_mariano(ql[f].mean(axis=1), ql[ref].mean(axis=1)) if f != ref else (np.nan, np.nan)
            dm[f"dm_t_vs_{key}"], dm[f"dm_p_vs_{key}"] = t, p
        res["table"][f] = {"qlike": float(ql[f].mean()), **dm,
                           "share_beyond_3sd": float((np.abs(u) > 3).mean()),
                           "share_losses_beyond_3sd": float((u < -3).mean()),
                           "es99_scaled": float(np.median(es99)),
                           "worst_day_scaled": float(np.median(-z.min(axis=0))),
                           "vol_of_yearly_vol": float(np.median(yearly.std() / yearly.mean()))}
    # sensitivity to the speed of the common factor (lambda chosen a priori: 0.9)
    sens = {}
    for lc in sensitivity:
        v = forecasts(E, P[:, :1], N, lam_c=lc)["common volatility"][:, 0]
        q = risk.qlike(Pe, v[ev][:, None])
        t, p = risk.diebold_mariano(q.mean(axis=1), ql["diagonal, slow"].mean(axis=1))
        sens[str(lc)] = {"qlike": float(q.mean()), "dm_t_vs_slow": t, "dm_p_vs_slow": p}
    res["sensitivity_lambda_common"] = sens
    res["figures"] = [_plot_forecasts(dates, P, F, warmup, out), _plot_tails(Pe, F, ev, out)]
    return res


def _plot_forecasts(dates, P, F, warmup, out):
    rms = pd.Series(np.sqrt((P ** 2).mean(axis=1)), index=dates)  # realized: average over books
    real = np.sqrt((rms ** 2).rolling(21, center=True).mean())
    fig, ax = plt.subplots(figsize=(8.4, 3.6))
    ax.plot(dates[warmup:], real[warmup:], color="black", lw=1.0, label="realized (21-day, all books)")
    for f in ("diagonal, slow", "common volatility"):
        ax.plot(dates[warmup:], np.sqrt(F[f][warmup:, 0]), color=COLORS[f], lw=0.9, label=f"forecast: {f}")
    ax.set_yscale("log")
    ax.set_ylabel("daily volatility of a book")
    ax.legend(frameon=False, fontsize=8)
    return save(fig, out, "C2_volatility_forecasts.png")


def _plot_tails(Pe, F, ev, out):
    fig, ax = plt.subplots(figsize=(6.8, 3.8))
    grid = np.linspace(2, 7, 51)
    for f in FORECASTERS:
        u = (Pe / np.sqrt(F[f][ev])).ravel()
        u = u / u.std()
        ax.plot(grid, [(-u > g).mean() for g in grid], color=COLORS[f], lw=1.4, label=f)
    from scipy import stats
    ax.plot(grid, stats.norm.sf(grid), "--", color="black", lw=1, label="Gaussian")
    ax.set_yscale("log")
    ax.set_ylim(1.0 / Pe.size, 0.05)  # below one day in the whole sample nothing can be seen
    ax.set_xlabel("loss of the book, in units of its forecast volatility")
    ax.set_ylabel("proportion of days beyond")
    ax.legend(frameon=False, fontsize=8)
    return save(fig, out, "C2_standardized_losses.png")

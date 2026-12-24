"""Study C1: forecasting the tail risk of an index, out of sample.

Question. Studies B showed, in sample, that the extremes of the S&P 500 cluster and that a GJR-GARCH
model explains most of it. Does this turn into better risk forecasts when the models only see the
past?

C1a. One-day VaR (99% and 97.5%) and ES (97.5%), forecast every day from the past only, by five
     models:
       - historical simulation: empirical quantile of the last 500 daily losses;
       - Gaussian with EWMA volatility (RiskMetrics, lambda = 0.94);
       - GARCH(1,1) with Student-t innovations;
       - GJR-GARCH(1,1) with Student-t innovations;
       - GJR-GARCH(1,1) with a generalized Pareto tail fitted to its standardized residuals (the
         GARCH + extreme value approach of McNeil and Frey, 2000).
     The GARCH-type models are refitted at the start of each calendar year on the previous 10 years
     (2,520 days); between refits their volatility is updated every day. Backtests: violation rate
     and Kupiec's test, Christoffersen's independence test, and McNeil and Frey's test of the ES.
C1b. The quantile of the worst day of the coming year, forecast at the start of each year, by:
       - naive: the past distribution of daily losses, days treated as independent (F^252);
       - extremal index: the same with theta estimated on the past (F^(252 theta));
       - GJR-GARCH, filtered historical simulation: 252-day paths started from the current
         volatility, with the model's own past residuals as innovations.
     Scored by coverage and by the pinball loss (a proper scoring rule for quantiles)."""
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt

from .. import risk
from .. import stats as st
from ..garch import fit_garch_t, garch_variance, simulate_max_loss_fhs
from ._common import BLUE, YELLOW, RED, GREY, GREEN, save

MODELS = ["historical simulation", "Gaussian EWMA", "GARCH-t", "GJR-t", "GJR-EVT"]
COLORS = dict(zip(MODELS, [GREY, YELLOW, BLUE, GREEN, RED]))


def _year_starts(dates, first_index):
    """Indices of the first trading day of each calendar year, from first_index on."""
    y = np.asarray(dates.year)
    starts = np.nonzero(np.r_[True, y[1:] != y[:-1]])[0]
    return [int(i) for i in starts if i >= first_index]


def _ewma_var(x, lam=0.94, init=60):
    """Variance forecast for each day t from days < t (zero mean, RiskMetrics)."""
    v = np.empty(len(x))
    v[0] = np.mean(x[:init] ** 2)
    for t in range(1, len(x)):
        v[t] = lam * v[t - 1] + (1 - lam) * x[t - 1] ** 2
    return v


def _historical(losses, window, levels, es_level):
    """Historical simulation: quantiles and ES of the previous `window` losses, for each day."""
    T = len(losses)
    out = {lv: np.full(T, np.nan) for lv in levels}
    es = np.full(T, np.nan)
    sd = np.full(T, np.nan)
    W = np.lib.stride_tricks.sliding_window_view(losses, window)[:-1]  # row j: days j .. j+window-1
    for lv in levels:
        out[lv][window:] = np.quantile(W, lv, axis=1)
    q = out[es_level][window:]
    es[window:] = np.nanmean(np.where(W >= q[:, None], W, np.nan), axis=1)
    sd[window:] = W.std(axis=1)
    return out, es, sd


def study_c1(index, out, rng, window=2520, hs_window=500, levels=(0.99, 0.975), es_level=0.975,
             n_paths=2000, burn_years=20, year_levels=(0.5, 0.75, 0.9, 0.95)):
    """index: daily returns of the index (Series with dates). window: days of each GARCH fit.
    hs_window: days of historical simulation. n_paths: simulated years per forecast in C1b.
    burn_years: years of data before the first worst-day forecast (the extreme quantiles need them)."""
    x = index.values.astype(float)
    dates = pd.DatetimeIndex(index.index)
    losses = -x
    T = len(x)
    starts = _year_starts(dates, window)
    if len(starts) < 3:
        return {"skipped": "series too short for out-of-sample forecasts"}
    t_first = starts[0]
    fc = {m: {"var": {lv: np.full(T, np.nan) for lv in levels}, "es": np.full(T, np.nan),
              "sd": np.full(T, np.nan)} for m in MODELS}
    # Gaussian EWMA
    sig = np.sqrt(_ewma_var(x))
    for lv in levels:
        fc["Gaussian EWMA"]["var"][lv] = risk.var_es_normal(sig, lv)[0]
    fc["Gaussian EWMA"]["es"] = risk.var_es_normal(sig, es_level)[1]
    fc["Gaussian EWMA"]["sd"] = sig
    # historical simulation
    hv, hes, hsd = _historical(losses, hs_window, levels, es_level)
    fc["historical simulation"].update({"var": hv, "es": hes, "sd": hsd})
    # GARCH-type models, refitted every year on the previous `window` days
    prev = {False: None, True: None}
    yearly = []
    params = []
    for j, t0 in enumerate(starts):
        t1 = starts[j + 1] if j + 1 < len(starts) else T
        seg = x[t0 - window:t1]
        for asym in (False, True):
            fit = fit_garch_t(x[t0 - window:t0], asymmetric=asym, p0=prev[asym])
            prev[asym] = fit["raw"]
            mu = fit["mu"]
            h = garch_variance(seg - mu, fit["omega"], fit["alpha"], fit["beta"], fit["gamma"])[window:]
            s = np.sqrt(h)
            name = "GJR-t" if asym else "GARCH-t"
            for lv in levels:
                fc[name]["var"][lv][t0:t1] = risk.var_es_t(s, fit["nu"], lv, mu)[0]
            fc[name]["es"][t0:t1] = risk.var_es_t(s, fit["nu"], es_level, mu)[1]
            fc[name]["sd"][t0:t1] = s
            if asym:
                params.append({"year": int(dates[t0].year), "alpha": fit["alpha"], "gamma": fit["gamma"],
                               "beta": fit["beta"], "nu": fit["nu"]})
                tail = risk.gpd_tail(-fit["z"], 0.10)
                for lv in levels:
                    fc["GJR-EVT"]["var"][lv][t0:t1] = -mu + s * risk.gpd_var_es(tail, lv)[0]
                fc["GJR-EVT"]["es"][t0:t1] = -mu + s * risk.gpd_var_es(tail, es_level)[1]
                fc["GJR-EVT"]["sd"][t0:t1] = s
                # C1b: worst day of the coming calendar year, if the year is complete
                n_days = t1 - t0
                if n_days >= 240 and dates[t0].year - dates[0].year >= burn_years:
                    sim = simulate_max_loss_fhs(n_paths, 252, mu, fit["omega"], fit["alpha"], fit["beta"],
                                                fit["gamma"], h[0], fit["z"], rng)
                    past = losses[:t0]
                    th = st.extremal_index_intervals(past, np.quantile(past, 0.99))
                    yearly.append({"year": int(dates[t0].year), "realized": float(losses[t0:t1].max()),
                                   "naive": [float(np.quantile(past, p ** (1 / 252))) for p in year_levels],
                                   "theta": [float(np.quantile(past, p ** (1 / (252 * th)))) for p in year_levels],
                                   "gjr_fhs": [float(np.quantile(sim, p)) for p in year_levels],
                                   "theta_hat": float(th)})
    # ---- C1a: backtests on the common evaluation period
    ev = slice(t_first, T)
    L = losses[ev]
    table = {}
    for m in MODELS:
        row = {}
        for lv in levels:
            v = fc[m]["var"][lv][ev]
            hits = L > v
            row[str(lv)] = {"violations": int(hits.sum()), "rate": float(hits.mean()),
                            "kupiec_p": risk.kupiec(hits, lv)[1],
                            "independence_p": risk.christoffersen(hits, lv)[0],
                            "conditional_coverage_p": risk.christoffersen(hits, lv)[1]}
        ratio, p_es, n_es = risk.es_exceedance_test(L, fc[m]["var"][es_level][ev], fc[m]["es"][ev],
                                                    fc[m]["sd"][ev], rng=rng)
        row["es"] = {"mean_loss_over_es": ratio, "p_value": p_es, "n_violations": n_es}
        table[m] = row
    figs = [_plot_var(dates, losses, fc, t_first, out), _plot_rates(table, levels, out)]
    res = {"start": str(dates[t_first].date()), "end": str(dates[-1].date()), "n_days": int(T - t_first),
           "levels": list(levels), "es_level": es_level, "table": table, "gjr_parameters": params}
    # ---- C1b: scoring of the worst-day forecasts
    if len(yearly) >= 5:
        Y = pd.DataFrame(yearly)
        realized = Y["realized"].values
        score = {}
        for key in ("naive", "theta", "gjr_fhs"):
            Q = np.array(Y[key].tolist())
            score[key] = {"coverage": [float((realized <= Q[:, i]).mean()) for i in range(len(year_levels))],
                          "pinball": float(np.mean([risk.pinball(realized, Q[:, i], p) for i, p in enumerate(year_levels)])),
                          "mean_q95": float(Q[:, -1].mean())}
        res["worst_day"] = {"years": int(len(Y)), "first_year": int(Y["year"].iloc[0]),
                            "last_year": int(Y["year"].iloc[-1]), "levels": list(year_levels), "score": score}
        figs.append(_plot_worst_day(Y, year_levels, score, out))
    res["figures"] = figs
    return res


def _plot_var(dates, losses, fc, t_first, out):
    fig, axes = plt.subplots(2, 1, figsize=(8.6, 6.0))
    d = dates[t_first:]
    L = losses[t_first:]
    # (a) the whole evaluation period; (b) one year around the worst day
    i0 = int(np.argmax(L))
    zoom = slice(max(0, i0 - 150), min(len(L), i0 + 250))
    for ax, sl, title in ((axes[0], slice(None), "whole evaluation period"),
                          (axes[1], zoom, f"around the worst day ({d[i0].date()})")):
        ax.plot(d[sl], np.maximum(L[sl], 0), color="#B8BEC6", lw=0.5, label="daily loss")
        for m in ("historical simulation", "GJR-EVT"):
            ax.plot(d[sl], fc[m]["var"][0.99][t_first:][sl], color=COLORS[m], lw=1.0, label=f"99% VaR, {m}")
        hits = L > fc["GJR-EVT"]["var"][0.99][t_first:]
        idx = np.nonzero(hits)[0]
        idx = idx[(idx >= (sl.start or 0)) & (idx < (sl.stop or len(L)))]
        ax.plot(d[idx], L[idx], "v", color=RED, ms=3.5, label="violation, GJR-EVT")
        ax.set_ylabel("daily loss")
        ax.set_title(title, fontsize=9.5)
    axes[0].legend(frameon=False, fontsize=8, ncol=2)
    return save(fig, out, "C1_var_forecasts.png")


def _plot_rates(table, levels, out):
    fig, axes = plt.subplots(1, len(levels), figsize=(9.6, 3.4))
    for ax, lv in zip(np.atleast_1d(axes), levels):
        rates = [table[m][str(lv)]["rate"] for m in MODELS]
        ax.bar(range(len(MODELS)), np.array(rates) * 100, color=[COLORS[m] for m in MODELS])
        ax.axhline((1 - lv) * 100, color="black", lw=1, ls="--", label="target")
        for i, m in enumerate(MODELS):
            p = table[m][str(lv)]["kupiec_p"]
            ax.text(i, rates[i] * 100 + 0.02 * (1 - lv) * 100 * 4, f"p = {p:.2f}", ha="center", va="bottom", fontsize=7)
        ax.set_xticks(range(len(MODELS)), [m.replace(" ", "\n", 1) for m in MODELS], fontsize=7.5)
        ax.set_ylabel("violations (% of days)")
        ax.set_title(f"{lv:.1%} VaR (Kupiec p-values)", fontsize=9.5)
        ax.legend(frameon=False, fontsize=8, loc="upper right")
        ax.set_ylim(0, max(rates) * 100 * 1.18)
    return save(fig, out, "C1_violation_rates.png")


def _plot_worst_day(Y, year_levels, score, out):
    fig, axes = plt.subplots(1, 2, figsize=(10.2, 3.6))
    names = {"naive": (r"naive, $F^{252}$", GREY), "theta": (r"extremal index, $F^{252\theta}$", BLUE),
             "gjr_fhs": ("GJR-GARCH simulation", RED)}
    ax = axes[0]
    ax.plot(Y["year"], Y["realized"], "o", color="black", ms=3, label="worst day of the year")
    for key, (lab, c) in names.items():
        ax.plot(Y["year"], [q[-1] for q in Y[key]], "-", color=c, lw=1.2, label=f"95% forecast, {lab}")
    ax.set_ylabel("daily loss")
    ax.set_ylim(0, max(Y["realized"].max(), max(q[-1] for q in Y["gjr_fhs"])) * 1.45)
    ax.legend(frameon=False, fontsize=7.5, loc="upper left")
    ax = axes[1]
    lv = np.array(year_levels)
    for key, (lab, c) in names.items():
        ax.plot(lv, score[key]["coverage"], "o-", color=c, ms=4, label=f"{lab} (pinball {score[key]['pinball']:.4f})")
    ax.plot(lv, lv, "--", color=GREY, lw=1, label="target")
    se = np.sqrt(lv * (1 - lv) / len(Y))
    ax.fill_between(lv, lv - 2 * se, lv + 2 * se, color=GREY, alpha=0.12)
    ax.set_xlabel("nominal level")
    ax.set_ylabel(f"coverage, out of sample ({len(Y)} years)")
    ax.legend(frameon=False, fontsize=7.5)
    return save(fig, out, "C1_worst_day_out_of_sample.png")

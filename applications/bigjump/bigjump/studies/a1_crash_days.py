"""Study A1: who carried the crash days of an equal-weighted portfolio?

Question. On the 1% worst days of the equal-weighted portfolio, what share of the loss does the
worst stock carry? Near 1/N the crash is shared ("democratic"); near 1 it is one stock's collapse
("one big jump").

Benchmarks, from the most to the least independent:
  - i.i.d. Student-t stocks, conditioned on each observed day's loss (exact Monte Carlo): what the
    big-jump theory predicts if stocks were independent with fat tails;
  - independent stocks, each resampled from its own history (no parametric tail assumption);
  - k-factor models (k = 1, 2, 3, 5 principal components), factors and residuals bootstrapped;
  - the same with residuals drawn from days of similar market stress, which keeps the link between
    market turbulence and idiosyncratic volatility.
Rally days (1% best days) are treated the same way, as a symmetry check."""
import numpy as np
import matplotlib.pyplot as plt

from .. import concentration as cc
from ..conditional import conditional_concentration
from ..factors import pca_factors, simulate_factor_bootstrap, explained_variance_curve, stress_strata
from ._common import BLUE, RED, GREY, GREEN, save, t_law, pooled_tail_index


def study_a1(R, out, rng, q=0.01, ks=(1, 2, 3, 5), T_sim=60000, n_mc=20000):
    """R: returns (dates x tickers). q: tail probability defining crash days. ks: numbers of factors.
    T_sim: days simulated per model. n_mc: Monte Carlo samples per conditioned day. Returns a dict."""
    X = R.values
    T, N = X.shape
    C, port = cc.contributions(X)
    days = cc.tail_days(port, q)
    obs = cc.concentration(C, port, days)
    gdays = cc.tail_days(port, q, "gain")
    obs_gain = cc.concentration(C, port, gdays, "gain")
    # parametric i.i.d. model: Student-t with the median tail index, conditioned on each day's loss
    nu = float(np.clip(pooled_tail_index(X), 2.2, 10))
    smp, lp = t_law(nu)
    sd = X.std()
    # port is the average return, so port * N / sd is the day's total loss in units of one stock's
    # standard deviation: the i.i.d. model is conditioned on exactly the observed loss
    iid = [conditional_concentration(smp, lp, N, port[d] * N / sd, n_mc, rng)["mean"] for d in days]
    # k = 0 is the independent bootstrap: no factor, each stock resampled from its own history
    models = {}
    for k in (0,) + tuple(ks):
        Xs = simulate_factor_bootstrap(pca_factors(X, k), T_sim, rng)
        Cs, ps = cc.contributions(Xs)
        ds = cc.tail_days(ps, q)
        gs = cc.tail_days(ps, q, "gain")
        models[k] = {"loss": cc.concentration(Cs, ps, ds), "gain": cc.concentration(Cs, ps, gs, "gain")}
    # same models, but each residual is drawn from a day of similar market stress (20 bins of the
    # absolute market factor): keeps the link between market turbulence and residual volatility
    stress = {}
    for k in (1, 3):
        fit = pca_factors(X, k)
        Xs = simulate_factor_bootstrap(fit, T_sim, rng, strata=stress_strata(fit))
        Cs, ps = cc.contributions(Xs)
        stress[k] = {"loss": cc.concentration(Cs, ps, cc.tail_days(ps, q)),
                     "gain": cc.concentration(Cs, ps, cc.tail_days(ps, q, "gain"), "gain")}
    fig, ax = plt.subplots(figsize=(7.2, 3.8))
    bins = np.linspace(0, 0.5, 41)
    ax.hist(obs, bins=bins, density=True, color=BLUE, alpha=0.75, label="observed crash days")
    ax.hist(models[1]["loss"], bins=bins, density=True, histtype="step", color=GREY, lw=1.6, label="1-factor model")
    ax.hist(models[3]["loss"], bins=bins, density=True, histtype="step", color=GREEN, lw=1.6, label="3-factor model")
    ax.axvline(1 / N, color=GREY, ls=":", lw=1.2, label="equal share 1/N")
    ax.set_xlabel("share of the worst stock in the loss (1% worst days, equal weights)")
    ax.set_ylabel("density")
    ax.text(0.98, 0.93, "independent stocks: mean share %.2f (Student-t), %.2f (bootstrap)" %
            (np.mean(iid), models[0]["loss"].mean()), transform=ax.transAxes, ha="right", fontsize=8.5, color=RED)
    ax.legend(frameon=False, fontsize=8.5, loc="center right")
    f1 = save(fig, out, "A1_crash_concentration.png")
    labels = (["observed", "independent\n(Student-t)", "independent\n(bootstrap)"] + [f"{k} factor{'s' if k > 1 else ''}" for k in ks]
              + [f"{k} factor{'s' if k > 1 else ''},\nby stress" for k in stress])
    vals = ([obs.mean(), np.mean(iid), models[0]["loss"].mean()] + [models[k]["loss"].mean() for k in ks]
            + [v["loss"].mean() for v in stress.values()])
    gvals = ([obs_gain.mean(), np.nan, models[0]["gain"].mean()] + [models[k]["gain"].mean() for k in ks]
             + [v["gain"].mean() for v in stress.values()])
    cols = [BLUE] + [RED] * 2 + [GREY] * len(ks) + [GREEN] * len(stress)
    fig, ax = plt.subplots(figsize=(8.6, 3.6))
    xx = np.arange(len(labels))
    ax.bar(xx - 0.2, vals, 0.38, color=cols, label="crash days")
    ax.bar(xx + 0.2, gvals, 0.38, color=cols, alpha=0.4, label="rally days")
    ax.axhline(obs.mean(), color=BLUE, lw=0.8, ls=":")
    ax.set_yscale("log")
    ax.set_xticks(xx, labels, fontsize=7.5)
    ax.set_ylabel("mean share of the worst stock (log scale)")
    ax.legend(frameon=False, fontsize=8.5)
    f2 = save(fig, out, "A1_models.png")
    return {"N": N, "T": T, "n_days": int(len(days)), "tail_index": nu,
            "mean_share_observed": float(obs.mean()), "mean_share_observed_rally": float(obs_gain.mean()),
            "mean_share_iid_t": float(np.mean(iid)),
            "mean_share_models": {str(k): float(v["loss"].mean()) for k, v in models.items()},
            "mean_share_models_rally": {str(k): float(v["gain"].mean()) for k, v in models.items()},
            "mean_share_stress_matched": {str(k): float(v["loss"].mean()) for k, v in stress.items()},
            "mean_share_stress_matched_rally": {str(k): float(v["gain"].mean()) for k, v in stress.items()},
            "explained_variance": explained_variance_curve(X, 5).round(4).tolist(),
            "days": days, "shares": obs, "figures": [f1, f2]}

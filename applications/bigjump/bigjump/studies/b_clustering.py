"""Study B: do the worst days of an index come in clusters, and what does it change?

The extremal index theta in (0, 1] is the inverse of the mean size of a cluster of extreme days
(theta = 1: isolated extremes, as for independent days). It enters the law of the worst day over
n days: P(max loss <= v) ~ F(v)^(n theta), where F is the law of one day.

  B1. theta for several thresholds, by two estimators (intervals of Ferro and Segers, runs), with a
      moving-block bootstrap band (blocks of 250 days keep the clusters).
  B2. theta on 15-year rolling windows: is it stable over time?
  B3. Coverage, year by year, of the quantile of the worst day of the year computed with
      F^(252 theta), for theta = 1 (naive) and the estimates.
  B4. Yearly counts of extreme days: Poisson without clustering, compound Poisson with geometric
      clusters of mean size 1/theta. Repeated on the residuals of GARCH(1,1)-t and of the
      asymmetric GJR-GARCH-t: if volatility explains the clustering, residuals give theta near 1."""
import numpy as np
import matplotlib.pyplot as plt

from .. import stats as st
from ..garch import fit_garch_t
from ._common import BLUE, YELLOW, RED, GREY, GREEN, save


def study_b(index, out, rng, horizon=252, B=200):
    """index: daily returns of the index (Series with dates). horizon: days in a year. B: bootstrap
    resamples. The threshold is the 99% quantile of daily losses."""
    x = index.values.astype(float)
    dates = index.index
    losses = -x
    q = 0.99
    u = np.quantile(losses, q)
    qs = np.array([0.95, 0.96, 0.97, 0.975, 0.98, 0.985, 0.99, 0.9925, 0.995])
    curve = st.theta_threshold_curve(losses, qs)
    boot = st.theta_bootstrap(losses, q, B, 250, rng)
    band = []
    for qq in qs:
        bb = st.theta_bootstrap(losses, qq, max(40, B // 5), 250, rng)
        band.append(np.nanpercentile(bb, [5, 95]))
    band = np.array(band)
    th_int = st.extremal_index_intervals(losses, u)
    th_runs = st.extremal_index_runs(losses, u, 10)
    counts = st.yearly_exceedance_counts(losses, dates, u)
    th_disp, D = st.dispersion_theta(counts)
    th_gain = st.extremal_index_intervals(x, np.quantile(x, q))
    # B1: threshold
    fig, ax = plt.subplots(figsize=(6.8, 3.6))
    ax.fill_between(qs, band[:, 0], band[:, 1], color=BLUE, alpha=0.15, label="90% block-bootstrap band")
    ax.plot(qs, curve[:, 1], "o-", color=BLUE, label="intervals estimator")
    ax.plot(qs, curve[:, 2], "s-", color=YELLOW, label="runs estimator (r = 10)")
    ax.set_xlabel("threshold (quantile of daily losses)")
    ax.set_ylabel(r"extremal index $\hat\theta$")
    ax.set_ylim(0, 1.05)
    ax.legend(frameon=False, fontsize=8.5)
    f1 = save(fig, out, "B1_theta_threshold.png")
    # B2: rolling windows
    roll = st.rolling_theta(losses, dates, 15, 1, 0.98)
    fig, ax = plt.subplots(figsize=(6.8, 3.4))
    if len(roll):
        ax.plot(roll[:, 0], roll[:, 1], "o-", color=BLUE, ms=3, label="intervals")
        ax.plot(roll[:, 0], roll[:, 2], "s-", color=YELLOW, ms=3, label="runs")
    ax.set_ylabel(r"$\hat\theta$ (15-year windows, 98% threshold)")
    ax.set_xlabel("centre of the window")
    ax.set_ylim(0, 1.05)
    ax.legend(frameon=False, fontsize=8.5)
    f2 = save(fig, out, "B2_theta_rolling.png")
    # B3: coverage of the worst day of the year
    years = losses[: (len(losses) // horizon) * horizon].reshape(-1, horizon).max(axis=1)
    levels = np.array([0.5, 0.75, 0.9, 0.95])
    thetas = {"naive (θ = 1)": 1.0, f"intervals (θ = {th_int:.2f})": th_int,
              f"runs (θ = {th_runs:.2f})": th_runs, f"dispersion (θ = {th_disp:.2f})": th_disp}
    cover = {name: [float((years <= st.worst_day_var(x, horizon, l, th)).mean()) for l in levels]
             for name, th in thetas.items()}
    fig, ax = plt.subplots(figsize=(6.8, 3.6))
    for (name, cv), c, mk in zip(cover.items(), [RED, BLUE, YELLOW, GREEN], "osD^"):
        ax.plot(levels, cv, mk + "-", color=c, label=name, ms=5)
    ax.plot(levels, levels, "--", color=GREY, lw=1, label="target")
    se = np.sqrt(levels * (1 - levels) / len(years))
    ax.fill_between(levels, levels - 2 * se, levels + 2 * se, color=GREY, alpha=0.12, label="±2 s.e. (finite sample)")
    ax.set_xlabel("nominal level of the worst-day-of-the-year quantile")
    ax.set_ylabel(f"observed coverage ({len(years)} years)")
    ax.legend(frameon=False, fontsize=8)
    f3 = save(fig, out, "B3_coverage.png")
    # B4 (first part): filter by GARCH and GJR-GARCH, then redo the estimates on the residuals
    g = fit_garch_t(x)
    gj = fit_garch_t(x, asymmetric=True)
    zj = -gj["z"]
    th_zj = st.extremal_index_intervals(zj, np.quantile(zj, q))
    th_zj_runs = st.extremal_index_runs(zj, np.quantile(zj, q), 10)
    z = -g["z"]
    uz = np.quantile(z, q)
    th_z = st.extremal_index_intervals(z, uz)
    th_z_runs = st.extremal_index_runs(z, uz, 10)
    counts_z = st.yearly_exceedance_counts(z, dates, uz)
    thz_disp, Dz = st.dispersion_theta(counts_z)
    # B4 (figure): yearly counts against Poisson and compound Poisson
    kmax = int(max(counts.max(), counts_z.max()) + 2)
    ks = np.arange(kmax + 1)
    fig, axes = plt.subplots(1, 2, figsize=(9.6, 3.5), sharey=True)
    for ax, cnt, name, th in ((axes[0], counts, "daily losses", th_int), (axes[1], counts_z, "GARCH residuals", th_z)):
        emp = np.bincount(cnt, minlength=kmax + 1)[: kmax + 1] / len(cnt)
        ax.bar(ks, emp, color=BLUE, alpha=0.6, label="observed years")
        ax.plot(ks, st.poisson_pmf(cnt.mean(), kmax), "o-", color=GREY, ms=3, label="Poisson (no clustering)")
        ax.plot(ks, st.compound_poisson_geometric_pmf(cnt.mean(), min(th, 0.999), kmax), "s-", color=RED, ms=3,
                label=rf"compound Poisson, $\theta$ = {th:.2f}")
        ax.set_title(f"{name}: days beyond the 99% quantile per year", fontsize=9.5)
        ax.set_xlabel("number of days in the year")
        ax.legend(frameon=False, fontsize=8)
    axes[0].set_ylabel("proportion of years")
    f4 = save(fig, out, "B4_counts.png")
    return {"n_days": int(len(x)), "n_years": int(len(years)), "theta_intervals": th_int, "theta_runs": th_runs,
            "theta_dispersion": th_disp, "dispersion_index": D, "theta_gains": th_gain,
            "theta_bootstrap_90": np.nanpercentile(boot, [5, 95]).tolist(),
            "threshold_curve": curve.round(4).tolist(), "rolling": roll.round(4).tolist() if len(roll) else [],
            "coverage": cover, "levels": levels.tolist(),
            "garch": {k: float(g[k]) for k in ("mu", "omega", "alpha", "beta", "nu")} | {
                "theta_intervals_residuals": th_z, "theta_runs_residuals": th_z_runs,
                "theta_dispersion_residuals": thz_disp, "dispersion_index_residuals": Dz},
            "gjr": {k: float(gj[k]) for k in ("alpha", "gamma", "beta", "nu")} | {
                "theta_intervals_residuals": th_zj, "theta_runs_residuals": th_zj_runs,
                "loglik_gain": float(gj["loglik"] - g["loglik"])},
            "figures": [f1, f2, f3, f4]}

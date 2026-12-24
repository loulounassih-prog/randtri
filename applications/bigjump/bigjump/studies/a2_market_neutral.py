"""Study A2: market-neutral portfolios, the setting where the big-jump theory should apply.

Question. Once the market is removed, are the large losses of a long/short portfolio single-name
blow-ups, as the theory of i.i.d. heavy-tailed variables conditioned on their sum predicts?

Method.
  1. Remove k principal components (k = 1, 3, 5) from the returns.
  2. Divide each residual by its EWMA volatility (past values only), then by its standard deviation.
  3. Give each stock a random sign (long or short): the market cancels, and the sum of residuals
     is a market-neutral portfolio. With equal signs the residuals would sum to about zero by
     construction of the principal components, so the question would be empty.
  4. For each size of loss (in standard deviations of the sum), measure P(worst stock > 50%).

Benchmarks and checks. Each check keeps every stock's own tails and removes one kind of
dependence, to find what makes the data differ from the theory:
  - i.i.d. Student-t with the fitted tail index (exact conditional Monte Carlo);
  - i.i.d. draws from the pooled empirical law of the residuals (simulated over many days);
  - each stock shuffled in time: no dependence at all, exact marginals;
  - sector-neutral residuals: sector moves removed;
  - each day divided by its median absolute residual: a common volatility removed (a single big
    jump does not move a median, so this leaves single-name jumps intact)."""
import numpy as np
import matplotlib.pyplot as plt

from .. import concentration as cc
from ..conditional import big_jump_curve
from ..factors import pca_factors
from ..models import gaussian_sample, gaussian_logpdf
from ._common import BLUE, YELLOW, RED, GREY, GREEN, save, t_law, pooled_tail_index, ewma_standardize


def standardized_residuals(X, k):
    """Residuals of a k-factor model, EWMA-standardized, then scaled to unit variance."""
    Z = ewma_standardize(pca_factors(X, k)["E"])
    return Z / Z.std(axis=0, keepdims=True)


def sign_curve(Z, edges, n_signs, rng, shuffle=False):
    """P(worst stock > 50% of the loss) by size of loss, averaged over random-sign portfolios.

    Each draw gives every stock a random sign: one market-neutral portfolio. With shuffle=True,
    each stock's residuals are first permuted in time, independently: same marginals, no
    dependence between stocks. Also returns the number of losses beyond 3 standard deviations."""
    N = Z.shape[1]
    rows, beyond = [], []
    for _ in range(n_signs):
        Zp = np.column_stack([rng.permutation(Z[:, i]) for i in range(N)]) if shuffle else Z
        Zs = Zp * rng.choice([-1.0, 1.0], size=(1, N))
        S = Zs.sum(axis=1)
        rows.append(cc.binned_big_jump(Zs, S, np.array(edges)))
        beyond.append(cc.binned_big_jump(Zs, S, np.array([3.0, np.inf]))[0])
    rows, beyond = np.array(rows), np.array(beyond)
    cnt = rows[:, :, 3].sum(axis=0)  # days per bin, summed over the sign draws
    nb = beyond[:, 3].sum()
    return {"p_big": (np.nansum(rows[:, :, 1] * rows[:, :, 3], axis=0) / np.maximum(cnt, 1)).round(4).tolist(),
            "days_per_bin": (cnt / n_signs).round(1).tolist(),
            "days_beyond_3sd": float(nb / n_signs),
            "p_big_beyond_3sd": float(np.nansum(beyond[:, 1] * beyond[:, 3]) / max(nb, 1))}


def sector_neutral(Z, labels):
    """Each residual minus the mean residual of its sector (sectors of 3 stocks or more)."""
    Zs = Z.copy()
    for g in np.unique(labels):
        m = labels == g
        if m.sum() >= 3:
            Zs[:, m] -= Z[:, m].mean(axis=1, keepdims=True)
    return Zs / Zs.std(axis=0, keepdims=True)


def divided_by_daily_median(Z):
    """Each day divided by its median absolute residual across stocks (rescaled to keep the overall
    level). Removes a volatility common to all stocks on that day, but not a single big jump."""
    med = np.median(np.abs(Z), axis=1, keepdims=True)
    Zm = Z / (med / np.median(med))
    return Zm / Zm.std(axis=0, keepdims=True), med


def iid_empirical_curve(Z, edges, n_days, rng, chunk=50000):
    """The i.i.d. benchmark with the empirical law: each simulated day, N values drawn from all the
    residuals pooled, with random signs. Simulated over n_days (in chunks, to bound memory), so the
    curve is known further out than the 20 years of data allow. Day counts are scaled to the
    length of the data, to compare with the other curves."""
    T, N = Z.shape
    pool = Z[np.isfinite(Z)]
    sd_sum = np.sqrt(N) * pool.std()
    nbins = len(edges) - 1
    hits, cnt, nb, hb = np.zeros(nbins), np.zeros(nbins), 0, 0
    n_chunks = max(1, n_days // chunk)
    for _ in range(n_chunks):
        V = rng.choice(pool, size=(chunk, N)) * rng.choice([-1.0, 1.0], size=(chunk, N))
        S = V.sum(axis=1)
        x = -S / sd_sum
        big = np.max(-V, axis=1) / np.where(S < 0, -S, np.inf) > 0.5
        b = np.digitize(x, edges) - 1
        ok = (b >= 0) & (b < nbins) & (S < 0)
        np.add.at(cnt, b[ok], 1)
        np.add.at(hits, b[ok], big[ok])
        m3 = (x >= 3) & (S < 0)
        nb += m3.sum()
        hb += big[m3].sum()
    n_sim = n_chunks * chunk
    return {"p_big": (hits / np.maximum(cnt, 1)).round(4).tolist(),
            "days_per_bin": (cnt / n_sim * T).round(1).tolist(),
            "days_beyond_3sd": float(nb / n_sim * T),
            "p_big_beyond_3sd": float(hb / max(nb, 1)), "simulated_days": n_sim}


def study_a2(R, out, rng, k=3, n_signs=40, edges=(1, 1.5, 2, 2.5, 3, 3.5, 4, 5, 7), n_mc=20000, sectors=None,
             n_iid_days=400000):
    """R: returns (dates x tickers). k: factors removed for the main analysis. n_signs: random sign
    draws (each is one market-neutral portfolio). edges: bins of the loss, in standard deviations.
    n_mc: Monte Carlo samples of the Student-t theory. sectors: ticker -> sector (for the
    sector-neutral check). n_iid_days: simulated days of the empirical i.i.d. benchmark."""
    X = R.values
    T, N = X.shape
    res, curves = {}, {}
    # 1. the observed curve after removing 1, k and 5 factors (does the number of factors matter?)
    for kk in sorted(set([1, k, 5])):
        Z = standardized_residuals(X, kk)
        rows = []
        for _ in range(n_signs):
            s = rng.choice([-1.0, 1.0], size=N)
            Zs = Z * s[None, :]
            rows.append(cc.binned_big_jump(Zs, Zs.sum(axis=1), np.array(edges)))
        rows = np.array(rows)
        counts = rows[:, :, 3].sum(axis=0)
        p = np.nansum(rows[:, :, 1] * rows[:, :, 3], axis=0) / np.maximum(counts, 1)
        m = np.nansum(rows[:, :, 2] * rows[:, :, 3], axis=0) / np.maximum(counts, 1)
        corr = np.corrcoef(Z, rowvar=False)
        res[str(kk)] = {"bin_centres": rows[0, :, 0].tolist(), "p_big": p.round(4).tolist(),
                        "mean_share": m.round(4).tolist(), "days_per_bin": (counts / n_signs).round(1).tolist(),
                        "mean_abs_residual_correlation": float(np.abs(corr[np.triu_indices(N, 1)]).mean())}
        curves[kk] = (rows[0, :, 0], p, counts / n_signs)
    # 2. the checks, on the residuals of the main model
    Z = standardized_residuals(X, k)
    nu = float(np.clip(pooled_tail_index(Z), 2.2, 10))  # clipped: the t law needs nu > 2 (finite variance)
    centres = np.array(curves[k][0])
    nulls = {"observed": sign_curve(Z, edges, n_signs, rng),
             "shuffled_in_time": sign_curve(Z, edges, n_signs, rng, shuffle=True)}
    if sectors is not None:
        labels = np.array([sectors.get(c, "?") for c in R.columns])
        nulls["sector_neutral"] = sign_curve(sector_neutral(Z, labels), edges, n_signs, rng)
    Zm, med = divided_by_daily_median(Z)
    nulls["divided_by_daily_median"] = sign_curve(Zm, edges, n_signs, rng)
    nulls["iid_empirical"] = iid_empirical_curve(Z, edges, n_iid_days, rng)
    res["nulls"] = nulls
    # two direct measures of a common volatility: correlation of the absolute values of the
    # residuals, and day-to-day variation of their median
    A = np.abs(Z) - np.abs(Z).mean(axis=0)
    res["mean_abs_value_correlation"] = float(np.corrcoef(A, rowvar=False)[np.triu_indices(N, 1)].mean())
    res["median_abs_residual_cv"] = float(med.std() / med.mean())
    # 3. the theory: i.i.d. Student-t and Gaussian, conditioned on the sum (exact Monte Carlo)
    smp, lp = t_law(nu)
    th_t = big_jump_curve(smp, lp, N, centres * np.sqrt(N), n_mc, rng)[:, 0]
    th_g = big_jump_curve(lambda sh, r: gaussian_sample(sh, r), gaussian_logpdf, N, centres * np.sqrt(N), n_mc, rng)[:, 0]
    fig, (ax, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.0), sharey=True)
    ax.plot(centres, th_t, "-", color=RED, lw=1.8, label=r"theory: i.i.d. Student-$t$, $\hat\nu$ = %.1f" % nu)
    ax.plot(centres, th_g, "-", color=GREY, lw=1.4, label="theory: i.i.d. Gaussian")
    for kk, c, mk in ((1, YELLOW, "s"), (k, BLUE, "o"), (5, GREEN, "^")):
        if kk in curves:
            x, p, n = curves[kk]
            ok = n >= 3
            ax.plot(np.array(x)[ok], np.array(p)[ok], mk, color=c, ms=5, label=f"observed, {kk} factor{'s' if kk > 1 else ''} removed")
    ax.set_xlabel("loss of the market-neutral portfolio, in standard deviations")
    ax.set_ylabel("P(worst stock > 50% of the loss)")
    ax.set_ylim(-0.02, 1.02)
    ax.legend(frameon=False, fontsize=8)
    ax.set_title("observed against the i.i.d. theory", fontsize=9.5)
    ax2.plot(centres, th_t, "-", color=RED, lw=1.8, label=r"theory: i.i.d. Student-$t$, $\hat\nu$ = %.1f" % nu)
    pe, ne = np.array(nulls["iid_empirical"]["p_big"]), np.array(nulls["iid_empirical"]["days_per_bin"])
    ax2.plot(centres[ne > 0.05], pe[ne > 0.05], "--", color=RED, lw=1.4, label="i.i.d., empirical law of the residuals (simulated)")
    variants = [("observed", BLUE, "o", f"observed ({k} factors removed)", True),
                ("sector_neutral", GREEN, "^", "sector-neutral residuals", True),
                ("shuffled_in_time", RED, "D", "each stock shuffled in time", False)]
    for key, c, mk, lab, fill in variants:
        if key in nulls:
            p, n = np.array(nulls[key]["p_big"]), np.array(nulls[key]["days_per_bin"])
            ok = n >= 3
            ax2.plot(centres[ok], p[ok], mk, color=c, ms=5, mfc=c if fill else "white", label=lab)
    ax2.set_xlabel("loss of the market-neutral portfolio, in standard deviations")
    ax2.legend(frameon=False, fontsize=8)
    ax2.set_title("removing the dependence between stocks", fontsize=9.5)
    f = save(fig, out, "A2_idiosyncratic_big_jump.png")
    res["theory"] = {"tail_index": nu, "student_t": th_t.round(4).tolist(), "gaussian": th_g.round(4).tolist()}
    res["k_main"] = k
    res["figures"] = [f]
    return res

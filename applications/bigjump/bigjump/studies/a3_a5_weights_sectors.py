"""Studies A3 to A5: capitalisation weights, sectors, and the most concentrated crash days.

A3. With capitalisation weights, do crash days follow the largest companies? The excess
    concentration (share of the worst stock / largest weight) equals about 1 if the loss simply
    follows the weights. Capitalisations are used only from the date when share counts are reported
    (see data.reliable_start); `caps` is expected to start there.
A4. For each long crash episode (crash days less than 30 days apart), the share of each sector in
    the loss of the equal-weighted portfolio, relative to its share of the stocks.
A5. The crash days where one stock carried the largest share, to check them against known events."""
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt

from .. import concentration as cc
from ..data import top_weights
from ._common import BLUE, YELLOW, RED, GREY, save


def study_a345(R, caps, sectors, out, q=0.01):
    """R: returns (dates x tickers). caps: capitalisations (dates x tickers) or None. sectors:
    ticker -> sector. q: tail probability defining crash days."""
    X = R.values
    T, N = X.shape
    tick = list(R.columns)
    dates = R.index
    C_eq, p_eq = cc.contributions(X)
    d_eq = cc.tail_days(p_eq, q)
    s_eq = cc.concentration(C_eq, p_eq, d_eq)
    worst_eq = [tick[i] for i in np.argmax(-C_eq[d_eq], axis=1)]
    res = {}
    figs = []
    if caps is not None:
        keep = dates >= caps.index[0]
        Xc, dates_c = X[keep], dates[keep]
        # weights of day t are the capitalisations at the close of day t-1 (no look-ahead)
        W = cc.weights_matrix(caps.reindex(dates_c).ffill().bfill().values)
        C_cw, p_cw = cc.contributions(Xc, W)
        d_cw = cc.tail_days(p_cw, q)
        s_cw = cc.concentration(C_cw, p_cw, d_cw)
        maxw = W[d_cw].max(axis=1)
        iw = np.argmax(-C_cw[d_cw], axis=1)
        worst_cw = [tick[i] for i in iw]
        w_worst = W[d_cw, iw]
        neff = 1 / (W ** 2).sum(axis=1)
        fig, axes = plt.subplots(2, 1, figsize=(7.4, 5.4), sharex=True)
        axes[0].plot(dates_c, neff, color=BLUE, lw=1.2)
        axes[0].set_ylabel("effective number\nof stocks, 1/Σw²")
        ax2 = axes[0].twinx()
        ax2.plot(dates_c, W.max(axis=1), color=YELLOW, lw=1.0)
        ax2.set_ylabel("largest weight", color=YELLOW)
        ax2.grid(False)
        axes[1].scatter(dates_c[d_cw], s_cw, s=14, color=RED, label="capitalisation weights", zorder=3)
        eq_in = dates[d_eq] >= dates_c[0]
        axes[1].scatter(dates[d_eq][eq_in], s_eq[eq_in], s=14, color=BLUE, marker="s", label="equal weights", zorder=3)
        axes[1].plot(dates_c, W.max(axis=1), color=YELLOW, lw=1.0, label="largest weight")
        axes[1].set_ylabel("share of the worst\nstock, crash days")
        axes[1].legend(frameon=False, fontsize=8.5, loc="upper left")
        figs.append(save(fig, out, "A3_cap_weighted.png"))
        # has concentration changed? compare the two halves of the period
        half = dates_c[len(dates_c) // 2]
        early = dates_c[d_cw] < half
        capdf = pd.DataFrame(caps.reindex(dates_c).ffill().bfill().values, index=dates_c, columns=tick)
        tw = top_weights(capdf, [dates_c[0], dates_c[len(dates_c) // 3], dates_c[2 * len(dates_c) // 3], dates_c[-1]])
        res["cap_weighted"] = {"top_weights": tw,
            "mean_share": float(s_cw.mean()), "mean_largest_weight": float(maxw.mean()),
            "mean_excess_concentration": float((s_cw / maxw).mean()),
            "mean_excess_concentration_equal": float((s_eq[eq_in] * N).mean()), "start": str(dates_c[0].date()),
            "effective_number_first_day": float(neff[0]), "effective_number_last_day": float(neff[-1]),
            "mean_share_first_half": float(s_cw[early].mean()) if early.any() else None,
            "mean_share_second_half": float(s_cw[~early].mean()) if (~early).any() else None,
            "split_date": str(half.date()),
            "most_concentrated": [{"date": str(dates_c[d_cw[i]].date()), "share": float(s_cw[i]), "stock": worst_cw[i],
                                   "weight": float(w_worst[i]), "largest_weight": float(maxw[i])} for i in np.argsort(-s_cw)[:8]]}
    # sectors, by episode (equal weights)
    sec = cc.sector_shares(C_eq, p_eq, d_eq, tick, sectors)
    weights = pd.Series({s: sum(sectors.get(t, "Other") == s for t in tick) / N for s in sec.columns})
    eps = cc.episodes(dates, list(d_eq))
    pos = {d: i for i, d in enumerate(d_eq)}
    rows = []
    for ep in eps:
        ii = [pos[d] for d in ep]
        share = sec.iloc[ii].mean()
        rows.append({"start": str(dates[ep[0]].date()), "end": str(dates[ep[-1]].date()), "days": len(ep),
                     **share.to_dict()})
    ep_df = pd.DataFrame(rows)
    big = ep_df.sort_values("days", ascending=False).head(12).sort_values("start")
    mat = big[list(sec.columns)].values / weights.values[None, :]
    fig, ax = plt.subplots(figsize=(8.2, 0.42 * len(big) + 1.8))
    im = ax.imshow(mat, cmap="RdBu_r", vmin=0, vmax=2, aspect="auto")
    ax.set_yticks(range(len(big)), [f"{a} ({d} d)" for a, d in zip(big["start"], big["days"])], fontsize=8)
    short = {"Communication Services": "Comm.", "Consumer Discretionary": "Cons. disc.", "Consumer Staples": "Cons. staples",
             "Information Technology": "Tech", "Health Care": "Health"}
    ax.set_xticks(range(len(sec.columns)), [short.get(c, c) for c in sec.columns], fontsize=8, rotation=30, ha="right")
    for i in range(mat.shape[0]):
        for j in range(mat.shape[1]):
            ax.text(j, i, f"{mat[i, j]:.1f}", ha="center", va="center", fontsize=7)
    ax.grid(False)
    fig.colorbar(im, ax=ax, label="share of the loss / share of the stocks")
    ax.set_title("Which sectors carried the crash days (equal weights, by episode)", fontsize=10)
    figs.append(save(fig, out, "A4_sectors.png"))
    res["sectors"] = {"sector_weights": weights.round(4).to_dict(),
                      "episodes": ep_df.round(4).to_dict(orient="records")}
    # timeline and the most concentrated days (equal weights)
    order = np.argsort(-s_eq)[:8]
    res["equal_weighted_most_concentrated"] = [{"date": str(dates[d_eq[i]].date()), "share": float(s_eq[i]),
                                                "stock": worst_eq[i]} for i in order]
    fig, ax = plt.subplots(figsize=(7.4, 3.2))
    ax.scatter(dates[d_eq], s_eq, s=16, color=BLUE)
    for i in order[:4]:
        ax.annotate(f"{worst_eq[i]} {dates[d_eq[i]].date()}", (dates[d_eq[i]], s_eq[i]), fontsize=7.5,
                    xytext=(4, 4), textcoords="offset points")
    ax.axhline(1 / N, color=GREY, ls=":", lw=1.2)
    ax.set_ylabel("share of the worst stock")
    ax.set_title("Crash days over time (equal weights); dotted line: 1/N", fontsize=10)
    figs.append(save(fig, out, "A5_timeline.png"))
    res["figures"] = figs
    return res

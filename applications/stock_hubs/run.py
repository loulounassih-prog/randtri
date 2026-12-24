"""Are the hubs of a stock correlation network real?  python run.py  [--csv prices.csv]  [--quick]

--csv takes your own prices: one column per asset, first column the date."""
import argparse
import pathlib
import sys
import time

import numpy as np
import pandas as pd

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import hubs as H
from common import BLUE, GREEN, GREY, ORANGE, RED, fetch, panel, plt, save

URL = "https://raw.githubusercontent.com/plotly/datasets/master/all_stocks_5yr.csv"
TOP = 20


def load(csv):
    if csv:
        P = pd.read_csv(csv, index_col=0, parse_dates=True).sort_index()
    else:
        D = pd.read_csv(fetch(URL, HERE / "data" / "all_stocks_5yr.csv"))
        P = D.pivot(index="date", columns="Name", values="close")
    P = P.loc[:, P.isna().sum() <= 3].ffill().bfill()
    R = np.log(P).diff().iloc[1:]
    jumps = int((R.abs() > 0.25).values.sum())
    return R.mask(R.abs() > 0.25, 0.0), jumps         # mostly splits and spin-offs not adjusted in the file


def network(X):
    C = H.correlation(X)
    return H.degrees(H.tmfg(C), len(C)), (C.sum(1) - 1) / (len(C) - 1)


def top(d, c):
    return set(np.lexsort((-c, -d))[:TOP])            # ties broken by the average correlation


def persistence(X, blocks):
    L = [network(X[b]) for b in blocks]
    return np.mean([len(top(*a) & top(*b)) for a, b in zip(L, L[1:])])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--csv")
    ap.add_argument("--quick", action="store_true")
    a = ap.parse_args()
    t0 = time.time()
    rng = np.random.default_rng(2026)
    R, jumps = load(a.csv)
    X = R.values
    T, n = X.shape
    B, B2, G = (20, 6, 200) if a.quick else (200, 60, 4000)
    d, c = network(X)
    order = np.lexsort((-c, -d))
    tail = lambda x: [float((x >= k).mean()) for k in range(3, 401)]
    out = {"days": T, "stocks": n, "first_day": str(R.index[0])[:10], "last_day": str(R.index[-1])[:10],
           "returns_above_25_percent_set_to_zero": jumps,
           "largest_degree": int(d.max()), "top10_degrees": int(np.sort(d)[-10:].sum()),
           "largest_hubs": [[str(R.columns[i]), int(d[i])] for i in order[:10]],
           "rank_correlation_degree_vs_average_correlation": float(pd.Series(d).corr(pd.Series(c), method="spearman")),
           "null_models": {}}
    blocks = np.array_split(np.arange(T), 5)
    out["top20_kept_from_one_fifth_to_the_next"] = float(persistence(X, blocks))
    maxima, tails, keep = {}, {"real": tail(d)}, {}

    def add(name, ds):
        m = np.array([x.max() for x in ds])
        maxima[name], tails[name] = m, tail(np.concatenate(ds))
        t = np.array([np.sort(x)[-10:].sum() for x in ds])
        out["null_models"][name] = {
            "largest_degree_mean": float(m.mean()), "largest_degree_95": np.percentile(m, [2.5, 97.5]).tolist(),
            "p_value_largest_degree": float((1 + (m >= d.max()).sum()) / (len(m) + 1)),
            "top10_mean": float(t.mean()), "top10_95": np.percentile(t, [2.5, 97.5]).tolist()}

    add("uniform triangulation", [H.uniform_stacked_degrees(n, rng) for _ in range(G)])
    add("random insertion", [H.random_insertion_degrees(n, rng) for _ in range(G)])
    for k in (0, 1, 10, 20):
        name = "pure noise" if k == 0 else f"{k} factor{'s' if k > 1 else ''}"
        S = H.Surrogate(X, k)
        add(name, [network(S.draw(rng))[0] for _ in range(B)])
        keep[name] = [persistence(S.draw(rng), blocks) for _ in range(B2)]
        out["null_models"][name]["top20_kept_mean"] = float(np.mean(keep[name]))
        out["null_models"][name]["top20_kept_95"] = np.percentile(keep[name], [2.5, 97.5]).tolist()
        print(name, round(time.time() - t0), "s")

    # does it pay to hold the periphery? 30 stocks chosen on one fifth, risk measured on the next
    vol = lambda Y, s: float(Y[:, s].mean(1).std() * 252 ** 0.5 * 100)
    P = []
    for u, v in zip(blocks, blocks[1:]):
        dd, cc = network(X[u])
        P.append([vol(X[v], np.lexsort((cc, dd))[:30]), vol(X[v], np.lexsort((-cc, -dd))[:30]), vol(X[v], np.argsort(cc)[:30]),
                  np.mean([vol(X[v], rng.choice(n, 30, replace=False)) for _ in range(500)])])
    out["next_period_volatility_percent"] = dict(zip(("periphery", "hubs", "low average correlation", "random"), np.mean(P, 0).tolist()))

    fig, ax = plt.subplots(1, 3, figsize=(9.4, 3.2), layout="constrained")
    names = ["uniform triangulation", "random insertion", "pure noise", "1 factor", "10 factors", "20 factors"]
    col = [GREY, GREY, BLUE, ORANGE, ORANGE, ORANGE]
    for i, (m, q) in enumerate(zip(names, col)):
        lo, hi = np.percentile(maxima[m], [2.5, 97.5])
        ax[0].plot([lo, hi], [-i, -i], color=q, lw=2)
        ax[0].plot(maxima[m].mean(), -i, "o", color=q, ms=5)
    ax[0].axvline(d.max(), color=RED, lw=1.3)
    ax[0].text(d.max() + 5, .32, "real network", color=RED, fontsize=8)
    ax[0].set(yticks=range(0, -6, -1), xlabel="largest degree (mean, 95% range)", xlim=(0, None), ylim=(-5.4, .75))
    ax[0].set_yticklabels(names)
    k = np.arange(3, 401)
    for m, q, s in (("real", RED, "-"), ("uniform triangulation", GREY, ":"), ("pure noise", BLUE, "-."), ("1 factor", ORANGE, "--"), ("20 factors", GREEN, "-")):
        y = np.array(tails[m])
        ax[1].plot(k[y > 0], y[y > 0], s, color=q, lw=1.4, label="real network" if m == "real" else m)
    ax[1].set(xscale="log", yscale="log", xlabel="degree $k$", ylabel="share of stocks with degree ≥ $k$", ylim=(1e-3, 1.1), xlim=(3, 900))
    ax[1].set_xticks([3, 10, 30, 100], ["3", "10", "30", "100"])
    ax[1].minorticks_off()
    ax[1].legend(loc="upper right", borderaxespad=0)
    K = ["pure noise", "1 factor", "10 factors", "20 factors"]
    for i, m in enumerate(K):
        lo, hi = np.percentile(keep[m], [2.5, 97.5])
        ax[2].plot([i, i], [lo, hi], color=BLUE if i == 0 else ORANGE, lw=2)
        ax[2].plot(i, np.mean(keep[m]), "o", color=BLUE if i == 0 else ORANGE, ms=5)
    y = out["top20_kept_from_one_fifth_to_the_next"]
    ax[2].axhline(y, color=RED, lw=1.3)
    ax[2].text(3.45, y + .35, "real", color=RED, fontsize=8, ha="right")
    ax[2].set(xticks=range(4), ylabel="top-20 hubs kept the next year", ylim=(0, 13), xlim=(-.5, 3.5))
    ax[2].set_xticklabels(["pure\nnoise", "1\nfactor", "10\nfactors", "20\nfactors"])
    for x, l in zip(ax, "abc"):
        panel(x, l)
    save(HERE / "results", fig, out)
    print("done in", round(time.time() - t0), "s")
    return fig


if __name__ == "__main__":
    main()

"""Longest ladder of published phylogenies against three models of random trees.  python run.py"""
import csv
import pathlib
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
from common import BLUE, GREEN, GREY, ORANGE, RED, panel, plt, save
from ladders import ladder_law, mean_from_law

N_MAX = 1500
MODELS = {"yule": "Yule", "aldous": "Aldous, β = −1", "uniform": "uniform"}


def main():
    D = [(int(r["leaves"]), int(r["longest_ladder"]), int(r["rooted"])) for r in csv.DictReader(open(HERE / "trees.csv"))]
    every = np.array(D)
    laws = {m: ladder_law(N_MAX, m) for m in MODELS}
    out = {"trees": len(every), "larger_than_1500_leaves_left_out": int((every[:, 0] > N_MAX).sum())}
    for label, S in (("rooted_trees", every[(every[:, 2] == 1) & (every[:, 0] <= N_MAX)]), ("all_trees", every[every[:, 0] <= N_MAX])):
        n, M = S[:, 0], S[:, 1]
        o = {"count": len(S), "median_leaves": float(np.median(n)), "mean_longest_ladder": float(M.mean())}
        r = np.arange(laws["yule"].shape[1] - 1)
        for m, P in laws.items():
            mu = mean_from_law(P)[n]
            var = np.array([((2 * r + 1) * (1 - P[k, 1:])).sum() for k in n]) - mu ** 2
            o[m] = {"predicted_mean": float(mu.mean()), "z_score": float((M - mu).sum() / np.sqrt(var.sum())),
                    "share_beyond_5_percent": float((1 - P[n, M] < .05).mean()),
                    "expected_share_beyond_5_percent": float(np.mean([max([p for p in 1 - P[k, :] if p < .05], default=0) for k in n]))}
        out[label] = o

    S = every[(every[:, 2] == 1) & (every[:, 0] <= N_MAX)]
    n, M = S[:, 0], S[:, 1]
    fig, ax = plt.subplots(1, 2, figsize=(7.2, 3.4), layout="constrained")
    sty = {"yule": (GREY, ":"), "aldous": (BLUE, "-"), "uniform": (ORANGE, "--")}
    rng = np.random.default_rng(0)
    ax[0].plot(n, M + rng.uniform(-.25, .25, len(M)), ".", color="#C9D1DA", ms=3, zorder=0)
    k = np.arange(20, N_MAX + 1)
    for m, P in laws.items():
        ax[0].plot(k, mean_from_law(P)[k], sty[m][1], color=sty[m][0], lw=1.6, label=MODELS[m])
    for lo, hi in ((20, 35), (35, 60), (60, 100), (100, 180), (180, 350), (350, 1501)):
        s = (n >= lo) & (n < hi)
        ax[0].errorbar(np.exp(np.log(n[s]).mean()), M[s].mean(), 1.96 * M[s].std(ddof=1) / s.sum() ** .5, fmt="o", color=RED, ms=4, capsize=2, lw=1.2)
    ax[0].plot([], [], "o", color=RED, ms=4, label="published trees (mean, 95%)")
    top = 15
    for a, b in zip(n[M > top], M[M > top]):             # trees above the frame: an arrow and the value
        ax[0].plot(a, top - .4, "^", color="#9AA7B4", ms=4)
        ax[0].annotate(str(b), (a, top - .4), (5, -3), textcoords="offset points", fontsize=8, color=GREY)
    ax[0].set(xscale="log", xlabel="number of leaves", ylabel="longest ladder", ylim=(0, top), xlim=(18, 1600))
    ax[0].set_xticks([20, 50, 100, 200, 500, 1000], ["20", "50", "100", "200", "500", "1000"])
    ax[0].minorticks_off()
    ax[0].legend(loc="lower center", bbox_to_anchor=(.5, 1), ncols=2)
    v = np.arange(0, 13)
    ax[1].bar(v, [(M == j).mean() for j in v], color="#E3B7B1", width=.8, label="published trees")
    for m, P in laws.items():
        ax[1].plot(v, [(P[n, j + 1] - P[n, j]).mean() for j in v], sty[m][1], color=sty[m][0], lw=1.6, marker="o", ms=3, label=MODELS[m])
    ax[1].set(xlabel="longest ladder", ylabel="share of trees")
    ax[1].legend()
    panel(ax[0], "a"), panel(ax[1], "b")
    save(HERE / "results", fig, out)
    print(out)
    return fig


if __name__ == "__main__":
    main()

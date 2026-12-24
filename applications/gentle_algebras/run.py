"""Random gentle algebras: Loewy length, global dimension, surface.  python run.py  [--quick]"""
import argparse
import math
import pathlib
import sys
import time

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent), str(HERE.parents[1])]
import randtri as rt
from common import BLUE, GREEN, GREY, ORANGE, panel, plt, save
from gentle import from_quadrangulation, random_gentle


def tree_algebra(N, rng):
    """Uniform iterated tilted algebra of type A_N, from a uniform quadrangulation of the (2N+2)-gon."""
    seq = rt.sample_leaf_conditioned(rt.p_angulation(4), 2 * N + 1, rng)
    n = 2 * N + 2
    return from_quadrangulation([(a - 1, b - 1) for a, b in rt.dissection_edges(seq)
                                 if (b - a) % n not in (1, n - 1)], n)


def tree_mean(N):
    """Predicted mean of the Loewy length: 1 + the maximum of N+1 independent degrees, tail 3^-k (1 + 2k/3)."""
    k = np.arange(1, 200)
    return 1 + (1 - (1 - 3.0 ** -k * (1 + 2 * k / 3)) ** (N + 1)).sum()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--quick", action="store_true")
    f = 10 if ap.parse_args().quick else 1
    rng = np.random.default_rng(2026)
    t0, out = time.time(), {"tree_algebras": [], "all_gentle_algebras": []}
    for N, M in ((30, 4000), (100, 3000), (300, 2000), (1000, 800), (3000, 300)):
        A = [tree_algebra(N, rng) for _ in range(M // f)]
        L, G = np.array([a.loewy_length for a in A]), np.array([a.global_dimension for a in A])
        out["tree_algebras"].append({"N": N, "samples": len(A), "loewy_mean": L.mean(), "loewy_predicted": tree_mean(N),
                                     "global_dimension_plus_1_mean": (G + 1).mean(), "correlation": np.corrcoef(L, G)[0, 1]})
    for N, M in ((30, 40000), (100, 40000), (300, 30000), (1000, 12000), (3000, 4000)):
        r, n = [], 2 * N
        for _ in range(M // f):
            a = random_gentle(N, rng)
            g, b, c = a.surface()
            r.append((a.loewy_length, a.global_dimension, len(a.lines), b, c, a.n_components() == 1, g))
        r = np.array(r, float)
        fin, con = np.isfinite(r[:, 1]), r[:, 5] == 1
        p = fin.mean()
        out["all_gentle_algebras"].append({
            "N": N, "samples": len(r), "loewy_mean": r[:, 0].mean(),
            "loewy_predicted": math.sqrt(n) * (math.log(n) / 2 + np.euler_gamma),
            "probability_finite_global_dimension": p, "standard_error": math.sqrt(p * (1 - p) / len(r)), "conjecture": 1 / math.sqrt(n),
            "loewy_mean_given_finite": r[fin, 0].mean(), "global_dimension_plus_1_mean_given_finite": (r[fin, 1] + 1).mean(),
            "connected": con.mean(), "genus_over_N": r[con, 6].mean() / N, "boundary_components": r[con, 3].mean(),
            "closed_threads": r[con, 4].mean()})
        print(N, round(time.time() - t0), "s")
    T, U = out["tree_algebras"], out["all_gentle_algebras"]
    fig, ax = plt.subplots(1, 2, figsize=(7.2, 3.1), layout="constrained")
    x = np.logspace(1.3, 3.6, 60)
    ax[0].plot(x, [tree_mean(int(v)) for v in x], color=BLUE, lw=1.4)
    ax[0].plot([t["N"] for t in T], [t["loewy_mean"] for t in T], "o", color=BLUE, ms=5)
    ax[0].plot(x, np.sqrt(2 * x) * (np.log(2 * x) / 2 + np.euler_gamma), color=GREEN, lw=1.4)
    ax[0].plot([t["N"] for t in U], [t["loewy_mean"] for t in U], "^", color=GREEN, ms=5)
    ax[0].text(300, 160, "any quiver", color=GREEN, fontsize=8.5, ha="right")
    ax[0].text(300, 4.2, "quiver a tree", color=BLUE, fontsize=8.5)
    ax[0].set(xscale="log", yscale="log", xlabel="number of points $N$", ylabel="mean Loewy length", ylim=(3, 700))
    ax[0].set_yticks([10, 100], ["10", "100"])
    ax[1].plot(x, 1 / np.sqrt(2 * x), color=GREY, lw=1.4, label="conjecture $1/\\sqrt{2N}$")
    ax[1].errorbar([t["N"] for t in U], [t["probability_finite_global_dimension"] for t in U],
                   [1.96 * t["standard_error"] for t in U], fmt="o", color=ORANGE, ms=5, capsize=2, label="simulation (95%)")
    ax[1].set(xscale="log", yscale="log", xlabel="number of points $N$", ylabel="P(finite global dimension)")
    ax[1].set_yticks([.01, .02, .05, .1, .2], ["0.01", "0.02", "0.05", "0.1", "0.2"])
    ax[1].minorticks_off()
    ax[1].legend()
    panel(ax[0], "a"), panel(ax[1], "b")
    save(HERE / "results", fig, {k: [{a: float(b) if not isinstance(b, int) else b for a, b in t.items()} for t in v] for k, v in out.items()})
    return fig


if __name__ == "__main__":
    main()

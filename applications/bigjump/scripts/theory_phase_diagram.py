"""Theory alone: the transition from a democratic loss to one big jump, for i.i.d. assets.

For N i.i.d. assets with a given law, conditioned on the portfolio loss, plot the probability that
the worst asset carries more than half of the loss. Gaussian assets never produce a big jump;
Student-t assets switch to the big-jump regime beyond a few standard deviations.

    python scripts/theory_phase_diagram.py            # writes docs/figures/A_phase_diagram.png
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # run without installing
import argparse, json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import bigjump as bj

B, J, R, G = "#286DB2", "#D49A18", "#C0392B", "#65717E"
plt.rcParams.update({"font.family": "serif", "font.size": 10, "axes.spines.top": False,
                     "axes.spines.right": False, "axes.grid": True, "grid.color": "#E3E6EA"})


def study_a_phase(out, rng):
    sizes = np.array([1, 1.5, 2, 2.5, 3, 4, 5, 6, 8, 10])
    laws = [("Gaussian", lambda sh, r: bj.gaussian_sample(sh, r), bj.gaussian_logpdf, G),
            ("Student $t_5$", lambda sh, r: bj.standardized_t_sample(5.0, sh, r), bj.standardized_t_logpdf(5.0), B),
            ("Student $t_3$", lambda sh, r: bj.standardized_t_sample(3.0, sh, r), bj.standardized_t_logpdf(3.0), J),
            ("Student $t_{2.5}$", lambda sh, r: bj.standardized_t_sample(2.5, sh, r), bj.standardized_t_logpdf(2.5), R)]
    fig, axes = plt.subplots(1, 2, figsize=(10, 3.6), sharey=True)
    res = {}
    for ax, N in zip(axes, (20, 100)):
        for name, smp, lp, c in laws:
            curve = bj.big_jump_curve(smp, lp, N, sizes * np.sqrt(N), n_mc=40000, rng=rng)
            ax.plot(sizes, curve[:, 0], "o-", color=c, ms=3.5, lw=1.4, label=name)
            res[f"{name}, N={N}"] = curve[:, 0].round(4).tolist()
        ax.set_title(f"portfolio of N = {N} i.i.d. assets", fontsize=10)
        ax.set_xlabel("portfolio loss, in standard deviations of the portfolio")
    axes[0].set_ylabel("P(worst asset > 50% of the loss | loss)")
    axes[0].legend(frameon=False, fontsize=8.5)
    plt.tight_layout()
    plt.savefig(os.path.join(out, "A_phase_diagram.png"), dpi=180)
    plt.close()
    return {"sizes": sizes.tolist(), "p_big": res}


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=os.path.join("docs", "figures"))
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    res = study_a_phase(a.out, np.random.default_rng(0))
    with open(os.path.join(a.out, "phase_diagram.json"), "w", encoding="utf-8") as fh:
        json.dump(res, fh, indent=1)

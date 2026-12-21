"""The figure of the README: simulated law of the maximum degree against the prediction
'maximum of n independent typical degrees', for three models.

    python examples/figure_max_degree.py          # writes docs/figures/max_degree.png (about 30 s)
"""
import os, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)  # run without installing

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator
import randtri as rt


def law_of_max(samples, kmax):
    return np.bincount(samples, minlength=kmax + 1)[: kmax + 1] / len(samples)


def predicted_law(tail, n, kmax):
    cdf = rt.predicted_cdf_max(tail, n)  # cdf[k] = P(max < k)
    return np.array([cdf[k + 1] - cdf[k] for k in range(kmax + 1)])


def main(n=2001, R=2000, seed=0):
    rng = np.random.default_rng(seed)
    models = []
    mu = rt.geometric()
    m = [rt.triangulation_degrees(rt.sample_size_conditioned(mu, n - 1, rng))[1:].max() for _ in range(R)]
    models.append(("uniform triangulations", m, rt.typical_tail_triangulation(mu)))
    mu = rt.dissection_uniform()
    m = [rt.dissection_degrees(rt.sample_leaf_conditioned(mu, n - 1, rng))[1:].max() for _ in range(R)]
    models.append(("uniform dissections", m, rt.typical_tail_dissection(mu[0])))
    mu = rt.power_law(4.5)
    m = [rt.triangulation_degrees(rt.sample_size_conditioned(mu, n - 1, rng))[1:].max() for _ in range(R)]
    models.append((r"triangulations, blue tree $\mu_k \propto k^{-4.5}$", m, rt.typical_tail_triangulation(mu)))
    fig, axes = plt.subplots(1, 3, figsize=(11, 3.3), sharey=True)
    for ax, (name, m, tail) in zip(axes, models):
        m = np.asarray(m)
        hi = int(np.quantile(m, 0.995)) + 3  # the heavy-tailed model has rare very large maxima
        ks = np.arange(m.min() - 2, hi + 1)
        emp = law_of_max(m, max(m.max(), ks.max()))[ks]
        pred = predicted_law(tail, n, ks.max())[ks]
        ax.bar(ks, emp, color="#286DB2", alpha=0.7, label=f"simulated ({R} samples)")
        ax.plot(ks, pred, "o-", color="#C0392B", ms=4, label="max of n i.i.d. typical degrees")
        ax.set_title(f"{name}, n = {n}", fontsize=9.5)
        ax.set_xlabel("maximum degree")
        ax.xaxis.set_major_locator(MaxNLocator(integer=True))
        ax.spines[["top", "right"]].set_visible(False)
    axes[0].set_ylabel("probability")
    axes[0].legend(frameon=False, fontsize=8)
    fig.tight_layout()
    out = os.path.join(ROOT, "docs", "figures", "max_degree.png")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    fig.savefig(out, dpi=170)
    print("written", out)


if __name__ == "__main__":
    main()

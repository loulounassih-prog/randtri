"""Shared helpers of the studies: figure style, Student-t laws, tail index, EWMA standardization."""
import os
import numpy as np
import matplotlib

matplotlib.use("Agg")  # figures are written to files; no display needed (servers, CI)
import matplotlib.pyplot as plt

from .. import stats as st
from ..models import standardized_t_sample, standardized_t_logpdf

# One palette for every figure of the project
BLUE, YELLOW, RED, GREY, GREEN = "#286DB2", "#D49A18", "#C0392B", "#65717E", "#35885D"
plt.rcParams.update({"font.family": "serif", "font.size": 10, "axes.spines.top": False,
                     "axes.spines.right": False, "axes.grid": True, "grid.color": "#E3E6EA",
                     "axes.axisbelow": True})


def save(fig, out, name):
    """Write a figure to out/name and return the file name (used in the report)."""
    path = os.path.join(out, name)
    fig.tight_layout()
    fig.savefig(path, dpi=170)
    plt.close(fig)
    return name


def t_law(nu):
    """Sampler and log-density of a unit-variance Student-t, in the form `conditional` expects."""
    return (lambda shape, rng: standardized_t_sample(nu, shape, rng)), standardized_t_logpdf(nu)


def pooled_tail_index(X, frac=0.01):
    """Median over columns of the Hill estimator on the |values|, from the frac x T largest.

    The median across stocks is robust to a few stocks with one enormous day. It describes
    moderately large values (the top 1%); study A2 shows that the far tail can be thinner."""
    X = np.asarray(X)
    k = max(30, int(frac * X.shape[0]))
    return float(np.median([st.hill_estimator(X[:, i] - X[:, i].mean(), k) for i in range(X.shape[1])]))


def ewma_standardize(X, lam=0.94, burn=60):
    """Divide each column by its EWMA volatility, computed from past values only.

    lam = 0.94 is the RiskMetrics daily value. Using day t-1 and earlier avoids looking ahead: a
    jump on day t is not shrunk by its own size. The first `burn` days, used to start the
    recursion, are dropped."""
    X = np.asarray(X, dtype=float)
    v = np.empty_like(X)
    v[0] = X[:burn].var(axis=0)
    for t in range(1, len(X)):
        v[t] = lam * v[t - 1] + (1 - lam) * X[t - 1] ** 2
    return (X / np.sqrt(v))[burn:]

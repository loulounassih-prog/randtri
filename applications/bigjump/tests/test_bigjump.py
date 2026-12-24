import numpy as np
import bigjump as bj


def test_conditional_matches_rejection():
    rng = np.random.default_rng(1)
    N, tot = 5, -2 * np.sqrt(5)
    smp = lambda sh, r: bj.standardized_t_sample(3.0, sh, r)
    a = bj.conditional_concentration(smp, bj.standardized_t_logpdf(3.0), N, tot, 60000, rng)
    X = smp((2_000_000, N), rng)
    S = X.sum(1)
    sel = np.abs(S - tot) < 0.05
    C = np.max(-X[sel], 1) / (-S[sel])
    assert abs(a["mean"] - C.mean()) < 0.02


def test_regimes():
    rng = np.random.default_rng(2)
    N = 20
    big = bj.conditional_concentration(lambda sh, r: bj.standardized_t_sample(3.0, sh, r),
                                       bj.standardized_t_logpdf(3.0), N, -10 * np.sqrt(N), 20000, rng)
    dem = bj.conditional_concentration(lambda sh, r: bj.gaussian_sample(sh, r), bj.gaussian_logpdf,
                                       N, -10 * np.sqrt(N), 20000, rng)
    assert big["p_big"] > 0.95 and dem["p_big"] < 0.01


def test_extremal_index():
    rng = np.random.default_rng(3)
    x = rng.standard_normal(200000)
    assert abs(bj.extremal_index_intervals(x, np.quantile(x, 0.99)) - 1) < 0.1
    y = np.repeat(rng.standard_normal(100000), 2)  # clusters of size 2: theta = 1/2
    assert abs(bj.extremal_index_intervals(y, np.quantile(y, 0.99)) - 0.5) < 0.1


def test_hill():
    rng = np.random.default_rng(4)
    x = rng.pareto(3.0, 200000) + 1
    assert abs(bj.hill_estimator(x, 2000) - 3.0) < 0.2

import numpy as np
import pandas as pd
import bigjump as bj
from bigjump import concentration as cc
from bigjump import stats as st
from bigjump.factors import pca_factors, simulate_factor_bootstrap
from bigjump.garch import fit_garch_t, simulate_garch_t
from bigjump.synthetic import synthetic_market


def test_pca_recovers_market_factor():
    R, f, beta = bj.one_factor_t(4000, 30, rng=0)
    fit = pca_factors(R, 1)
    assert abs(np.corrcoef(fit["F"][:, 0], f)[0, 1]) > 0.9
    assert np.allclose(fit["F"] @ fit["V"].T + fit["E"] + fit["mean"], R)


def test_factor_bootstrap_shapes_and_moments():
    R, f, beta = bj.one_factor_t(3000, 20, rng=1)
    Xs = simulate_factor_bootstrap(pca_factors(R, 1), 20000, rng=2)
    assert Xs.shape == (20000, 20)
    assert np.allclose(Xs.std(0), R.std(0), rtol=0.1)


def test_garch_fit_recovers_parameters():
    r = simulate_garch_t(15000, omega=2e-6, alpha=0.08, beta=0.9, nu=6.0, rng=3)
    g = fit_garch_t(r)
    assert abs(g["alpha"] - 0.08) < 0.03 and abs(g["beta"] - 0.9) < 0.04
    assert abs(st.extremal_index_intervals(-g["z"], np.quantile(-g["z"], 0.99)) - 1) < 0.2


def test_compound_poisson_pmf():
    pmf = st.compound_poisson_geometric_pmf(2.5, 0.5, 200)
    k = np.arange(201)
    assert abs(pmf.sum() - 1) < 1e-9 and abs((k * pmf).sum() - 2.5) < 1e-6
    var = (k ** 2 * pmf).sum() - 2.5 ** 2
    assert abs(var / 2.5 - (2 - 0.5) / 0.5) < 1e-6  # dispersion (2 - theta) / theta
    assert np.allclose(st.compound_poisson_geometric_pmf(2.5, 0.999999, 50), st.poisson_pmf(2.5, 50), atol=1e-4)


def test_concentration_helpers():
    caps = np.array([[1.0, 3.0], [2.0, 2.0], [1.0, 1.0]])
    W = cc.weights_matrix(caps)
    assert np.allclose(W.sum(1), 1) and np.allclose(W[1], [0.25, 0.75])
    R = np.array([[-0.1, 0.0], [-0.05, -0.15], [0.01, 0.02]])
    C, port = cc.contributions(R)
    s = cc.concentration(C, port, np.array([0, 1]))
    assert np.allclose(s, [1.0, 0.75])
    d = pd.bdate_range("2020-01-01", periods=100)
    eps = cc.episodes(d, [1, 3, 5, 80, 82])
    assert [len(e) for e in eps] == [3, 2]


def test_pipeline_runs(tmp_path):
    m = synthetic_market(T=1500, index_years=20, seed=4)
    res = bj.pipeline.run_all(m["returns"], m["index"], str(tmp_path), m["sectors"], caps=m["caps"], quick=True)
    assert (tmp_path / "REPORT.md").exists()
    assert res["A1"]["mean_share_models"]["1"] < 0.3 < res["A1"]["mean_share_iid_t"]
    assert 0 < res["B"]["theta_intervals"] <= 1


def test_split_adjusted_shares():
    from bigjump.data import split_adjust_shares
    d = pd.date_range("2018-01-01", periods=48, freq="MS")
    splits = pd.DataFrame({"date": [pd.Timestamp("2021-07-01")], "ratio": [0.125]})  # 1-for-8 reverse split
    raw = pd.Series(np.where(d < "2021-07-01", 8.0e9, 1.0e9), index=d)  # reported in the units of each date
    adj = split_adjust_shares(raw, splits)
    assert np.allclose(adj.values, 1.0e9)
    already = pd.Series(1.0e9, index=d)  # already in today's units: must be left alone
    assert np.allclose(split_adjust_shares(already, splits).values, 1.0e9)
    noisy = raw.copy()
    noisy.iloc[10] = 5e11  # a reporting error
    assert len(split_adjust_shares(noisy, splits)) == len(d) - 1


def test_gjr_fit():
    rng = np.random.default_rng(5)
    T, om, a, g, b, nu = 15000, 2e-6, 0.03, 0.10, 0.9, 6.0
    z = rng.standard_t(nu, T) * np.sqrt((nu - 2) / nu)
    r, h = np.empty(T), np.empty(T)
    h[0] = om / (1 - a - g / 2 - b)
    for t in range(T):
        if t:
            h[t] = om + (a + g * (r[t - 1] < 0)) * r[t - 1] ** 2 + b * h[t - 1]
        r[t] = np.sqrt(h[t]) * z[t]
    fit = fit_garch_t(r, asymmetric=True)
    assert abs(fit["gamma"] - g) < 0.05 and fit["loglik"] > fit_garch_t(r)["loglik"]


def test_reliable_start():
    from bigjump.data import reliable_start
    d = pd.bdate_range("2010-01-01", periods=300)
    caps = pd.DataFrame({"A": 10.0, "B": 10.0, "C": 0.1}, index=d)
    first = pd.Series({"A": d[0], "B": d[100], "C": d[200]})
    # B weighs about half until its first report; C weighs under 1% and is tolerated
    assert reliable_start(caps, first) == d[100]
    first["B"] = d[-1] + pd.Timedelta(days=1)  # B never reported
    assert reliable_start(caps, first) is None


def test_checks_detect_common_volatility():
    """The A2 checks on a panel whose only dependence is a common volatility: more large losses than
    independent stocks, and the excess disappears once each day is divided by its median."""
    from bigjump.studies.a2_market_neutral import sign_curve, divided_by_daily_median
    rng = np.random.default_rng(6)
    T, N = 4000, 30
    sig = np.exp(0.55 * rng.standard_normal(T))  # common volatility, i.i.d. in time
    Z = sig[:, None] * rng.standard_t(4, (T, N))
    Z = Z / Z.std(axis=0, keepdims=True)
    edges = (1, 2, 3, 4)
    obs = sign_curve(Z, edges, 5, rng)["days_beyond_3sd"]
    ind = sign_curve(Z, edges, 5, rng, shuffle=True)["days_beyond_3sd"]
    med = sign_curve(divided_by_daily_median(Z)[0], edges, 5, rng)["days_beyond_3sd"]
    assert obs > 1.5 * ind and med < 1.3 * ind

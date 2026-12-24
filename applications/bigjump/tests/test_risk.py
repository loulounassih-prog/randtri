import numpy as np
import pandas as pd
from bigjump import risk
from bigjump.garch import simulate_garch_t


def test_var_es_normal_and_t():
    var, es = risk.var_es_normal(1.0, 0.99)
    assert abs(var - 2.3263) < 1e-3 and abs(es - 2.6652) < 1e-3
    rng = np.random.default_rng(0)
    nu = 5.0
    y = -rng.standard_t(nu, 4_000_000) * np.sqrt((nu - 2) / nu)  # losses of a unit-variance t
    var, es = risk.var_es_t(1.0, nu, 0.99)
    q = np.quantile(y, 0.99)
    assert abs(var / q - 1) < 0.01 and abs(es / y[y > q].mean() - 1) < 0.02


def test_gpd_tail_on_pareto():
    rng = np.random.default_rng(1)
    y = rng.pareto(3.0, 200_000) + 1  # P(Y > y) = y^-3
    tail = risk.gpd_tail(y, 0.05)
    var, es = risk.gpd_var_es(tail, 0.999)
    assert abs(var / 10.0 - 1) < 0.08          # true quantile: 0.001^(-1/3) = 10
    assert abs(es / 15.0 - 1) < 0.12           # true ES: 10 * 3 / 2 = 15
    assert abs(tail["xi"] - 1 / 3) < 0.05


def test_coverage_tests():
    rng = np.random.default_rng(2)
    hits = rng.random(20000) < 0.01
    assert risk.kupiec(hits, 0.99)[1] > 0.01 and risk.christoffersen(hits, 0.99)[0] > 0.01
    assert risk.kupiec(rng.random(20000) < 0.02, 0.99)[1] < 1e-6  # twice too many violations
    clustered = np.repeat(rng.random(10000) < 0.005, 2)  # violations come in pairs
    assert risk.christoffersen(clustered, 0.99)[0] < 1e-6


def test_diebold_mariano_and_qlike():
    rng = np.random.default_rng(3)
    y = rng.standard_normal(5000)
    good, bad = risk.qlike(y, np.ones(5000)), risk.qlike(y, np.full(5000, 3.0))
    t, p = risk.diebold_mariano(good, bad)
    assert t < -5 and p < 1e-6
    assert abs(risk.diebold_mariano(good, good + 1e-9 * rng.standard_normal(5000))[0]) < 5


def test_c1_on_a_garch_series(tmp_path):
    from bigjump.studies.c1_tail_forecasts import study_c1
    r = simulate_garch_t(252 * 22, omega=2e-6, alpha=0.08, beta=0.9, nu=6.0, rng=4)
    idx = pd.Series(r, index=pd.bdate_range("1990-01-01", periods=len(r)))
    res = study_c1(idx, str(tmp_path), np.random.default_rng(5), n_paths=200, burn_years=12)
    for m in ("GARCH-t", "GJR-EVT"):
        assert 0.004 < res["table"][m]["0.99"]["rate"] < 0.02  # correct models: about 1%
    assert "worst_day" in res


def test_c2_detects_common_volatility(tmp_path):
    """A persistent volatility common to all residuals: the common-volatility model must beat the
    slow diagonal model; without it, it must not."""
    from bigjump.studies.c2_risk_overlay import study_c2
    rng = np.random.default_rng(6)
    T, N = 2500, 30
    lc = np.zeros(T)
    for t in range(1, T):
        lc[t] = 0.97 * lc[t - 1] + 0.12 * rng.standard_normal()
    mkt = rng.standard_t(4, (T, 1)) * 0.7
    with_cv = pd.DataFrame(0.01 * (mkt + np.exp(lc)[:, None] * rng.standard_t(4, (T, N)) * 0.8))
    without = pd.DataFrame(0.01 * (mkt + rng.standard_t(4, (T, N)) * 0.8))
    for R in (with_cv, without):
        R.index = pd.bdate_range("2005-01-03", periods=T)
    t_with = study_c2(with_cv, str(tmp_path), np.random.default_rng(7), n_books=40)["table"]["common volatility"]["dm_t_vs_slow"]
    t_without = study_c2(without, str(tmp_path), np.random.default_rng(7), n_books=40)["table"]["common volatility"]["dm_t_vs_slow"]
    assert t_with < -3 and t_without > -2

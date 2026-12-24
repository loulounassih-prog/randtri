"""A synthetic market that has the main features of real equity data, to test the pipeline offline:
a market factor with GARCH volatility, sector factors, Student-t idiosyncratic returns, rare
single-stock collapses, market capitalisations, and a long index series."""
import numpy as np
import pandas as pd
from .data import SECTORS
from .garch import simulate_garch_t


def synthetic_market(T=5500, start="2005-01-03", seed=0, jump_rate=1 / 2500, tickers=None, index_years=76):
    """T days of returns for the tickers of data.SECTORS (except META, which has a shorter real
    history), their capitalisations, and an index of `index_years` years.

    Returns = beta x GARCH market factor + sector factor (t5) + idiosyncratic part (t3), plus single-
    stock collapses of 10% to 40% at rate `jump_rate` per stock and day. The idiosyncratic parts are
    independent across stocks: there is no common volatility, which is what the real data show in
    study A2. Returns a dict: returns, caps, index, sectors."""
    rng = np.random.default_rng(seed)
    tickers = tickers or [t for t in SECTORS if t != "META"]
    N = len(tickers)
    dates = pd.bdate_range(start, periods=T)
    secs = sorted(set(SECTORS[t] for t in tickers))
    sec_idx = np.array([secs.index(SECTORS[t]) for t in tickers])
    mkt = simulate_garch_t(T, omega=2e-6, alpha=0.09, beta=0.89, nu=5.0, mu=3e-4, rng=rng)
    sec_f = 0.006 * rng.standard_t(5, size=(T, len(secs))) * np.sqrt(3 / 5)
    beta = np.clip(1 + 0.25 * rng.standard_normal(N), 0.4, 1.8)
    vol = rng.uniform(0.010, 0.022, N)
    idio = vol[None, :] * rng.standard_t(3, size=(T, N)) / np.sqrt(3)
    jumps = (rng.random((T, N)) < jump_rate) * -rng.uniform(0.10, 0.40, (T, N))
    R = mkt[:, None] * beta[None, :] + sec_f[:, sec_idx] + idio + jumps
    R = np.maximum(R, -0.95)
    shares = np.exp(rng.normal(21, 0.6, N))
    # capitalisations follow the systematic part of returns and a damped idiosyncratic part, so that
    # weights stay realistic over 20 years (largest weight of a few percent)
    sysret = mkt[:, None] * beta[None, :] + sec_f[:, sec_idx]
    price = 50 * np.exp(np.cumsum(np.log1p(np.maximum(sysret + 0.25 * (idio + jumps), -0.9)), axis=0))
    caps = price * shares[None, :]
    Rdf = pd.DataFrame(R, index=dates, columns=tickers)
    capdf = pd.DataFrame(caps, index=dates, columns=tickers)
    T_idx = 252 * index_years
    idx_dates = pd.bdate_range("1950-01-03", periods=T_idx)
    index = pd.Series(simulate_garch_t(T_idx, omega=1.5e-6, alpha=0.08, beta=0.905, nu=5.5, mu=3e-4, rng=rng),
                      index=idx_dates, name="index")
    return {"returns": Rdf, "caps": capdf, "index": index, "sectors": {t: SECTORS[t] for t in tickers}}

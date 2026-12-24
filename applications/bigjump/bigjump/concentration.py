"""How concentrated is a portfolio loss on its worst asset?

For a day t with portfolio return P_t = sum_i w_{t,i} r_{t,i} < 0, the concentration is
    C_t = max_i (-w_{t,i} r_{t,i}) / (-P_t),
the share of the loss carried by the worst contributor. Under a pure one-factor model with equal
betas, C_t is close to the largest weight; the excess concentration C_t / max_i w_{t,i} measures how
much more concentrated the day was than the weights alone imply."""
import numpy as np
import pandas as pd


def weights_matrix(caps):
    """Capitalisation weights known at the start of each day: w_t proportional to caps_{t-1}."""
    c = np.asarray(caps, dtype=float)
    w = np.vstack([c[:1], c[:-1]])
    return w / w.sum(axis=1, keepdims=True)


def contributions(R, W=None):
    """Contributions w_{t,i} r_{t,i} and portfolio returns. W: None (equal), (N,) or (T, N)."""
    R = np.asarray(R, dtype=float)
    T, N = R.shape
    if W is None:
        W = np.full(N, 1.0 / N)
    W = np.asarray(W, dtype=float)
    C = R * (W[None, :] if W.ndim == 1 else W)
    return C, C.sum(axis=1)


def tail_days(port, q=0.01, side="loss"):
    """Indices of the days in the lower (loss) or upper (gain) q-tail of the portfolio return."""
    port = np.asarray(port)
    if side == "loss":
        return np.nonzero(port <= np.quantile(port, q))[0]
    return np.nonzero(port >= np.quantile(port, 1 - q))[0]


def concentration(C, port, days, side="loss"):
    """Share of the worst contributor (largest loss, or largest gain for side='gain')."""
    s = -1.0 if side == "loss" else 1.0
    return np.max(s * C[days], axis=1) / (s * port[days])


def episodes(dates, days, gap_days=30):
    """Group tail days into episodes: consecutive tail days less than `gap_days` calendar days apart."""
    dates = pd.DatetimeIndex(dates)
    out, cur = [], [days[0]] if len(days) else []
    for a, b in zip(days[:-1], days[1:]):
        if (dates[b] - dates[a]).days <= gap_days:
            cur.append(b)
        else:
            out.append(cur)
            cur = [b]
    if cur:
        out.append(cur)
    return out


def sector_shares(C, port, days, tickers, sectors):
    """Share of each sector in the loss of each tail day (rows: days, columns: sectors)."""
    secs = sorted(set(sectors.get(t, "Other") for t in tickers))
    col = {s: [i for i, t in enumerate(tickers) if sectors.get(t, "Other") == s] for s in secs}
    out = np.column_stack([C[days][:, col[s]].sum(axis=1) for s in secs]) / port[days][:, None]
    return pd.DataFrame(out, columns=secs)


def binned_big_jump(Z, S, edges, threshold=0.5):
    """Empirical P(worst asset > threshold of the loss | loss in bin), with loss measured in
    standard deviations of the sum: x = -S / sd(S). Returns bin centres, probability, mean share, counts."""
    x = -S / S.std()
    C = np.max(-Z, axis=1) / (-S)
    out = []
    for lo, hi in zip(edges[:-1], edges[1:]):
        m = (x >= lo) & (x < hi) & (S < 0)
        n = int(m.sum())
        out.append(((lo + hi) / 2, (C[m] > threshold).mean() if n else np.nan, C[m].mean() if n else np.nan, n))
    return np.array(out)

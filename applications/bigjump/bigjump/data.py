"""Market data: the universe, downloads with a local cache, and return panels.

Downloads use yfinance (optional dependency) and are cached as CSV files, so that a second run
works offline. Every analysis also accepts plain CSV files (dates x tickers)."""
import os
import numpy as np
import pandas as pd

# 50 large US stocks and their GICS sector (as of 2026). This is today's list: the universe has a
# survivorship bias, which matters for levels but much less for the concentration of crash days.
SECTORS = {
    "AAPL": "Information Technology", "MSFT": "Information Technology", "NVDA": "Information Technology",
    "INTC": "Information Technology", "CSCO": "Information Technology", "ORCL": "Information Technology",
    "IBM": "Information Technology",
    "GOOGL": "Communication Services", "META": "Communication Services", "DIS": "Communication Services",
    "T": "Communication Services", "VZ": "Communication Services",
    "AMZN": "Consumer Discretionary", "HD": "Consumer Discretionary", "MCD": "Consumer Discretionary",
    "NKE": "Consumer Discretionary", "LOW": "Consumer Discretionary",
    "PG": "Consumer Staples", "KO": "Consumer Staples", "PEP": "Consumer Staples", "WMT": "Consumer Staples",
    "COST": "Consumer Staples", "TGT": "Consumer Staples",
    "JPM": "Financials", "BAC": "Financials", "WFC": "Financials", "C": "Financials", "GS": "Financials",
    "MS": "Financials", "AXP": "Financials", "BLK": "Financials", "SPGI": "Financials",
    "XOM": "Energy", "CVX": "Energy",
    "JNJ": "Health Care", "PFE": "Health Care", "MRK": "Health Care", "UNH": "Health Care",
    "AMGN": "Health Care", "GILD": "Health Care", "BMY": "Health Care", "ABT": "Health Care", "MDT": "Health Care",
    "BA": "Industrials", "CAT": "Industrials", "GE": "Industrials", "MMM": "Industrials", "HON": "Industrials",
    "UPS": "Industrials", "LMT": "Industrials",
}
TICKERS = list(SECTORS)


def _cache(path, fetch):
    if path and os.path.exists(path):
        return pd.read_csv(path, index_col=0, parse_dates=True)
    df = fetch()
    if path:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        df.to_csv(path)
    return df


def download_prices(tickers=TICKERS, start="2005-01-01", end=None, cache=None):
    """Adjusted closing prices (dates x tickers)."""
    def fetch():
        import yfinance as yf
        px = yf.download(list(tickers), start=start, end=end, auto_adjust=True, progress=False)["Close"]
        return px if isinstance(px, pd.DataFrame) else px.to_frame()
    return _cache(cache, fetch)


def download_index(symbol="^GSPC", start="1950-01-01", end=None, cache=None):
    """Adjusted closing level of an index, as a one-column DataFrame."""
    def fetch():
        import yfinance as yf
        px = yf.download(symbol, start=start, end=end, auto_adjust=True, progress=False)["Close"]
        return px if isinstance(px, pd.DataFrame) else px.to_frame(symbol)
    return _cache(cache, fetch)


def download_close(tickers=TICKERS, start="2005-01-01", end=None, cache=None):
    """Closing prices adjusted for splits only (not for dividends): the right prices for
    market capitalisations, unlike the fully adjusted prices used for returns."""
    def fetch():
        import yfinance as yf
        px = yf.download(list(tickers), start=start, end=end, auto_adjust=False, progress=False)["Close"]
        return px if isinstance(px, pd.DataFrame) else px.to_frame()
    return _cache(cache, fetch)


def download_splits(tickers, cache=None):
    """Stock splits as a long table (ticker, date, ratio); ratio 2 for a 2-for-1 split, 0.125 for a
    1-for-8 reverse split."""
    if cache and os.path.exists(cache):
        df = pd.read_csv(cache, parse_dates=["date"])
        return df
    import yfinance as yf
    rows = []
    for t in tickers:
        try:
            sp = yf.Ticker(t).splits
        except Exception:
            continue
        for d, r in sp.items():
            rows.append({"ticker": t, "date": pd.Timestamp(d).tz_localize(None).normalize(), "ratio": float(r)})
    df = pd.DataFrame(rows, columns=["ticker", "date", "ratio"])
    if cache:
        os.makedirs(os.path.dirname(cache), exist_ok=True)
        df.to_csv(cache, index=False)
    return df


def download_shares_raw(tickers, start, cache=None):
    """History of shares outstanding as reported by Yahoo (Ticker.get_shares_full), one column per
    ticker, irregular dates, in the units of each date (before later splits). Tickers without a
    history get their current number of shares at a single date."""
    def fetch():
        import yfinance as yf
        cols = {}
        for t in tickers:
            s = None
            try:
                h = yf.Ticker(t).get_shares_full(start=start)
                if h is not None and len(h) > 0:
                    h.index = pd.to_datetime(h.index).tz_localize(None).normalize()
                    s = h.groupby(level=0).last()
            except Exception:
                s = None
            if s is None:
                try:
                    s = pd.Series(float(yf.Ticker(t).fast_info["shares"]), index=[pd.Timestamp.today().normalize()])
                except Exception:
                    continue
            cols[t] = s
        return pd.DataFrame(cols)
    df = _cache(cache, fetch)
    df.index = pd.to_datetime(df.index)
    return df


def split_adjust_shares(shares, splits, window_days=120, tol=1.5):
    """Express a history of shares outstanding in today's units, consistently with split-adjusted
    prices: multiply the counts before each split by its ratio.

    Yahoo sometimes reports counts already adjusted. For each split, the counts just before and just
    after it are compared: the adjustment is applied only if they jump by about the split ratio (or
    if there is no data to tell). Isolated points that deviate by more than `tol` from their
    neighbours (reporting errors) are then dropped."""
    s = shares.dropna().astype(float).sort_index()
    if len(s) == 0:
        return s
    factor = pd.Series(1.0, index=s.index)
    for d, r in sorted(zip(splits["date"], splits["ratio"])):
        if r <= 0 or r == 1:
            continue
        before = s[(s.index < d) & (s.index >= d - pd.Timedelta(days=window_days))]
        after = s[(s.index >= d) & (s.index <= d + pd.Timedelta(days=window_days))]
        raw = True
        if len(before) and len(after):
            jump = after.median() / before.median()
            raw = abs(np.log(jump) - np.log(r)) < np.log(tol)
        if raw:
            factor[s.index < d] *= r
    s = s * factor
    if len(s) >= 5:
        med = s.rolling(9, center=True, min_periods=3).median()
        s = s[np.abs(np.log(s / med)) < np.log(tol)]
    return s


def market_caps(close, shares_raw, splits, index):
    """Market capitalisations (dates x tickers) on `index`: split-adjusted close x split-adjusted
    shares outstanding, the shares being filled forward and backward between reported dates.

    Returns (caps, first_reported): first_reported gives, for each ticker, the first date with a
    reported share count. Before it, the count is carried back from that date, which is wrong for
    companies whose share count changed a lot (banks diluted in 2008-2009, for instance); see
    `reliable_start`."""
    caps, first = {}, {}
    for t in close.columns:
        if t not in shares_raw.columns:
            continue
        sp = splits[splits["ticker"] == t] if len(splits) else splits
        s = split_adjust_shares(shares_raw[t], sp)
        if len(s) == 0:
            continue
        s = s.groupby(level=0).last()
        first[t] = s.index.min()
        s = s.reindex(s.index.union(index)).sort_index().ffill().bfill().reindex(index)
        caps[t] = close[t].reindex(index).ffill() * s
    return pd.DataFrame(caps), pd.Series(first, dtype="datetime64[ns]")


def reliable_start(caps, first_reported, max_unreported=0.05):
    """First date from which, on every later day, the stocks whose share count is not yet reported
    weigh at most `max_unreported` of the total (with the carried-back counts, which tend to
    overstate them). None if there is no such date."""
    w = caps.div(caps.sum(axis=1), axis=0)
    fr = first_reported.reindex(caps.columns).fillna(caps.index[-1] + pd.Timedelta(days=1))
    unreported = pd.DataFrame({t: caps.index < fr[t] for t in caps.columns}, index=caps.index)
    frac = (w * unreported).sum(axis=1).values
    bad = np.where(frac > max_unreported)[0]
    if len(bad) == 0:
        return caps.index[0]
    if bad[-1] + 1 >= len(caps.index):
        return None
    return caps.index[bad[-1] + 1]


def load_market_caps(tickers, index, start, end=None, cache_dir="data", log=print):
    """Market capitalisations from Yahoo for `tickers` on the dates of `index`, restricted to the
    period where they are reliable; None (with a message) if they cannot be built.

    Steps: closing prices adjusted for splits only, history of share counts, history of splits;
    share counts put in today's units (split_adjust_shares); capitalisation = price x shares;
    start at reliable_start. The largest weights at four dates are logged as a sanity check."""
    c = lambda name: os.path.join(cache_dir, name)
    close = download_close(tickers, start, end, cache=c("close_split_adjusted.csv"))
    shares = download_shares_raw(tickers, start, cache=c("shares_history.csv"))
    splits = download_splits(tickers, cache=c("splits.csv"))
    caps, first = market_caps(close, shares, splits, index)
    caps = caps.reindex(columns=list(tickers))
    missing = [t for t in caps.columns if caps[t].isna().all()]
    if missing:
        log(f"no capitalisation for {missing}: capitalisation weights skipped")
        return None
    start_ok = reliable_start(caps, first)
    if start_ok is None:
        log("share counts are not reported early enough: capitalisation weights skipped")
        return None
    late = first.reindex(caps.columns).sort_values(ascending=False).head(5)
    log("share counts reported from (latest five): " + ", ".join(f"{t} {d.date()}" for t, d in late.items()))
    log(f"capitalisation weights used from {start_ok.date()}")
    caps = caps.loc[start_ok:]
    ix = caps.index
    log("largest capitalisation weights (sanity check):")
    for d, w in top_weights(caps, [ix[0], ix[len(ix) // 3], ix[2 * len(ix) // 3], ix[-1]]).items():
        log(f"   {d} " + ", ".join(f"{k} {v:.3f}" for k, v in w.items()))
    return caps


def top_weights(caps, dates, n=5):
    """The n largest weights at the trading days closest to the given dates, for a sanity check."""
    out = {}
    idx = caps.index
    for d in dates:
        i = idx.get_indexer([pd.Timestamp(d)], method="nearest")[0]
        w = caps.iloc[i] / caps.iloc[i].sum()
        out[str(idx[i].date())] = w.sort_values(ascending=False).head(n).round(4).to_dict()
    return out


def returns_from_prices(px, min_coverage=0.95):
    """Simple daily returns; drops tickers observed on less than `min_coverage` of the days, then
    the days where any remaining ticker is missing."""
    R = px.sort_index().pct_change(fill_method=None).iloc[1:]
    R = R.dropna(axis=1, thresh=int(min_coverage * len(R))).dropna()
    return R


def load_csv(path):
    """A CSV file with dates in the first column (dates x tickers), as written by the cache."""
    return pd.read_csv(path, index_col=0, parse_dates=True)

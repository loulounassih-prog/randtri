"""The full pipeline on real data.

    pip install -e .[real]
    python scripts/run_real.py                       # downloads once, then uses data/ as a cache
    python scripts/run_real.py --csv returns.csv --index-csv index.csv [--caps-csv caps.csv]

Downloads (yfinance): adjusted prices of 50 large US stocks since 2005, prices adjusted for splits
only, share counts and splits (for capitalisation weights), and the S&P 500 since 1950. Everything
is cached in data/, so later runs work offline. Outputs: figures, results.json and REPORT.md.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # run without installing
import argparse
from bigjump import data
from bigjump.pipeline import run_all


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default="results_real")
    ap.add_argument("--cache", default="data")
    ap.add_argument("--start", default="2005-01-01")
    ap.add_argument("--end", default=None)
    ap.add_argument("--csv", default=None, help="daily returns, dates x tickers")
    ap.add_argument("--index-csv", default=None, help="daily index returns, one column")
    ap.add_argument("--caps-csv", default=None, help="market capitalisations, dates x tickers")
    ap.add_argument("--no-caps", action="store_true", help="skip capitalisation weights")
    ap.add_argument("--quick", action="store_true")
    a = ap.parse_args()
    c = lambda name: os.path.join(a.cache, name)
    if a.csv:
        R = data.load_csv(a.csv)
        R = R.dropna(axis=1, thresh=int(0.95 * len(R))).dropna()
        caps = data.load_csv(a.caps_csv)[R.columns] if a.caps_csv else None
    else:
        px = data.download_prices(data.TICKERS, a.start, a.end, cache=c("prices.csv"))
        R = data.returns_from_prices(px)
        caps = None
        if not a.no_caps:
            try:
                caps = data.load_market_caps(list(R.columns), R.index, a.start, a.end, cache_dir=a.cache)
            except Exception as e:  # network or Yahoo format problems: the rest still runs
                print("capitalisation weights skipped:", e)
    if a.index_csv:
        idx = data.load_csv(a.index_csv).iloc[:, 0].dropna()
    elif a.csv:
        idx = R.mean(axis=1)
        print("no index given: study B uses the equal-weighted portfolio of the CSV")
    else:
        lvl = data.download_index("^GSPC", "1950-01-01", a.end, cache=c("spx.csv")).iloc[:, 0]
        idx = lvl.pct_change().dropna()
    run_all(R, idx, a.out, data.SECTORS, caps=caps, quick=a.quick, title="Real data: results")
    print("report written to", os.path.join(a.out, "REPORT.md"))


if __name__ == "__main__":
    main()

# Changelog

Since 0.5.0, this project lives in the repository of `randtri`, in `applications/bigjump`.

## 0.5.0

- Study C, out of sample. C1: one-day VaR and ES of the index by five models (historical simulation, Gaussian EWMA, GARCH-t, GJR-t, GJR-GARCH with a GPD tail), with Kupiec, Christoffersen and McNeil–Frey backtests; forecasts of the worst day of the coming year (naive, extremal index, GJR simulation), scored by coverage and pinball loss. C2: volatility forecasts and a risk overlay for factor-hedged market-neutral books, with a model of the common idiosyncratic volatility, QLIKE and Diebold–Mariano tests.
- New module `risk.py`; `fit_garch_t` can start from earlier parameters (fast rolling refits).

## 0.4.0

- Code reorganised: one module per study in `bigjump/studies`, the report in `report.py`, `pipeline.py` only chains the studies. Results unchanged.
- Documentation split into `docs/`: methods and hypotheses, results, design notes (choices, problems and fixes), architecture.
- Tests run on Linux and Windows at every push (GitHub Actions).
- Unused functions removed; capitalisation loading moved from the script to `data.load_market_caps`.

## 0.3.0

- Market capitalisations made consistent with splits. The first real run multiplied split-adjusted prices by share counts that were not, which inflated the weights of GE (1-for-8 reverse split in 2021) and Citigroup (1-for-10 in 2011) by these factors before their splits: its capitalisation-weighted results are void.
- The capitalisation-weighted study starts when share counts are reported (25 November 2015 on the real data).
- New: factor model with stress-matched residuals; dependence checks for market-neutral portfolios; i.i.d. benchmark with the empirical law; GJR-GARCH filter; `publish_figures.py`.
- Explicit UTF-8 for every file written (crash on Windows).

## 0.2.0

- Factor models, market-neutral portfolios, capitalisation weights, sectors, GARCH filtering, compound Poisson counts, synthetic market.

## First version

- Crash concentration against independent Student-$t$ stocks; extremal index of the S&P 500.

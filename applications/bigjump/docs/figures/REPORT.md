# Real data: results

## A. One big jump or a democratic move?

Universe: 49 stocks, 5525 days. Crash days: the 56 worst days (1%) of the equal-weighted portfolio.

### A1. Who carried the crash days?

| model | mean share of the worst stock, crash days | rally days |
|---|---|---|
| observed | 0.065 | 0.071 |
| independent stocks, Student-t (ν̂ = 3.1), conditioned on each day's loss | 0.985 | – |
| independent stocks, bootstrap | 0.381 | 0.413 |
| 1-factor model (PCA + bootstrap) | 0.048 | 0.049 |
| 2-factor model (PCA + bootstrap) | 0.052 | 0.059 |
| 3-factor model (PCA + bootstrap) | 0.050 | 0.055 |
| 5-factor model (PCA + bootstrap) | 0.052 | 0.060 |
| 1-factor model, residuals drawn from days of similar market stress | 0.062 | 0.066 |
| 3-factor model, residuals drawn from days of similar market stress | 0.062 | 0.068 |

Equal share 1/N = 0.020. Cumulative variance explained by the first factors: [0.4355, 0.5035, 0.5523, 0.5801, 0.6055].

![A1](A1_crash_concentration.png)

![A1 models](A1_models.png)

### A2. The idiosyncratic part: market-neutral portfolios

Residuals after removing 3 principal components, divided by their EWMA volatility; portfolios with random long/short signs (so that the market cancels). Theory: i.i.d. variables conditioned on their sum (Student-t with ν̂ = 3.0, and Gaussian).

| loss (sd) | 1.25 | 1.75 | 2.25 | 2.75 | 3.25 | 3.75 | 4.5 | 6 |
|---|---|---|---|---|---|---|---|---|
| observed P(worst > 50%) | 0.24 | 0.20 | 0.18 | 0.18 | 0.19 | 0.10 | 0.13 | 0.07 |
| theory, Student-t | 0.25 | 0.19 | 0.21 | 0.31 | 0.44 | 0.59 | 0.78 | 0.97 |
| theory, Gaussian | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 |
| days per bin (per sign draw) | 437.4 | 196.4 | 83.9 | 33.4 | 12.5 | 5.8 | 3.5 | 0.8 |

Large market-neutral losses (beyond 3 sd), per portfolio, and the share of them carried by one stock:

| residuals | days beyond 3 sd | P(worst > 50%) on those days |
|---|---|---|
| observed | 23.4 | 0.14 |
| sector-neutral | 23.6 | 0.09 |
| each day divided by its median absolute residual | 14.4 | 0.14 |
| each stock shuffled in time (independent) | 13.4 | 0.18 |
| i.i.d. from the pooled residuals (simulated, scaled to the same number of days) | 12.7 | 0.20 |

| loss (sd) | 1.25 | 1.75 | 2.25 | 2.75 | 3.25 | 3.75 | 4.5 | 6 |
|---|---|---|---|---|---|---|---|---|
| i.i.d. from the pooled residuals: P(worst > 50%) | 0.26 | 0.20 | 0.19 | 0.21 | 0.20 | 0.20 | 0.19 | 0.00 |
| each stock shuffled in time: P(worst > 50%) | 0.26 | 0.20 | 0.18 | 0.18 | 0.17 | 0.19 | 0.21 | 0.00 |
| each stock shuffled in time: days per bin | 476.1 | 224.2 | 86.8 | 29.3 | 9.8 | 2.6 | 1 | 0 |

Mean absolute correlation of the standardized residuals: 0.052. Mean correlation of their absolute values (common volatility): 0.047. Day-to-day coefficient of variation of the median absolute residual: 0.28.

![A2](A2_idiosyncratic_big_jump.png)

### A3. Capitalisation weights

From 2015-11-25, when share counts are reported for nearly all stocks (before, they are carried back and overstate the companies that issued many shares, such as banks in 2008-2009). Mean share of the worst stock on crash days: 0.174, for a mean largest weight of 0.125 (excess concentration 1.37; equal weights: 2.70). Effective number of stocks: 31.9 at the start, 12.8 at the end. Mean share before 2021-06-08: 0.147; after: 0.222.

| date | worst stock | its weight | largest weight that day | share of the loss |
|---|---|---|---|---|
| 2026-11-05 | NVDA | 0.145 | 0.152 | 0.378 |
| 2020-09-03 | AAPL | 0.150 | 0.150 | 0.285 |
| 2020-09-08 | AAPL | 0.146 | 0.146 | 0.284 |
| 2022-04-29 | AMZN | 0.084 | 0.153 | 0.277 |
| 2025-04-03 | AAPL | 0.144 | 0.144 | 0.254 |
| 2022-05-05 | AAPL | 0.155 | 0.155 | 0.222 |
| 2024-08-05 | NVDA | 0.117 | 0.149 | 0.205 |
| 2022-09-13 | AAPL | 0.160 | 0.160 | 0.196 |

Largest weights (sanity check of the capitalisations):

- 2015-11-25: AAPL 0.080, GOOGL 0.064, MSFT 0.052, XOM 0.041, AMZN 0.038
- 2019-08-05: MSFT 0.092, AAPL 0.080, AMZN 0.079, GOOGL 0.074, JPM 0.032
- 2023-04-11: AAPL 0.154, MSFT 0.127, GOOGL 0.082, AMZN 0.062, NVDA 0.041
- 2026-12-18: AAPL 0.162, GOOGL 0.115, NVDA 0.112, MSFT 0.111, AMZN 0.095

![A3](A3_cap_weighted.png)

### A4. Sectors

Share of each sector in the loss, divided by its share of the stocks, for the longest crash episodes.

![A4](A4_sectors.png)

### A5. The most concentrated crash days (equal weights)

| date | worst stock | share of the loss |
|---|---|---|
| 2009-02-27 | C | 0.232 |
| 2009-01-14 | C | 0.128 |
| 2022-05-18 | TGT | 0.123 |
| 2009-04-20 | BAC | 0.105 |
| 2008-09-15 | BAC | 0.101 |
| 2008-11-20 | C | 0.097 |
| 2009-03-30 | BAC | 0.097 |
| 2020-03-18 | CVX | 0.095 |

![A5](A5_timeline.png)

## B. Do the worst days come in clusters?

19363 daily returns, 76 complete years. Threshold: 99% quantile of the daily loss.

| estimator | daily losses | GARCH-t residuals |
|---|---|---|
| intervals (Ferro–Segers) | 0.31 (90% bootstrap 0.24–0.48) | 0.87 |
| runs (r = 10) | 0.51 | 0.84 |
| dispersion of yearly counts | 0.20 (Var/Mean = 9.09) | 0.91 (Var/Mean = 1.19) |
| intervals, asymmetric GJR-GARCH-t residuals | | 0.94 (runs 0.90) |

Daily gains: intervals estimator 0.32. GARCH(1,1)-t fit: α = 0.090, β = 0.905, ν = 6.5. GJR fit: α = 0.025, γ = 0.120, β = 0.904, log-likelihood gain 165.3.

Coverage of the worst-day-of-the-year quantile:

| level | 0.5 | 0.75 | 0.9 | 0.95 |
|---|---|---|---|---|
| naive (θ = 1) | 0.76 | 0.86 | 0.96 | 0.96 |
| intervals (θ = 0.31) | 0.46 | 0.67 | 0.84 | 0.93 |
| runs (θ = 0.51) | 0.61 | 0.80 | 0.88 | 0.96 |
| dispersion (θ = 0.20) | 0.36 | 0.61 | 0.80 | 0.87 |

![B1](B1_theta_threshold.png)

![B2](B2_theta_rolling.png)

![B3](B3_coverage.png)

![B4](B4_counts.png)

## C. Out-of-sample risk forecasts

### C1a. One-day VaR and ES of the index

Forecasts for 16601 days, 1961-01-03 to 2026-12-18, each from the past only. GARCH-type models refitted every year on the previous 10 years.

| model | 99.0% VaR: violations (rate), Kupiec p, independence p | 97.5% VaR: violations (rate), Kupiec p, independence p | 97.5% ES: mean loss / ES on violation days, p-value |
|---|---|---|---|
| historical simulation | 265 (1.60%), 0.000, 0.000 | 532 (3.20%), 0.000, 0.000 | 1.06, 0.001 |
| Gaussian EWMA | 306 (1.84%), 0.000, 0.000 | 571 (3.44%), 0.000, 0.000 | 1.15, 0.000 |
| GARCH-t | 214 (1.29%), 0.000, 0.030 | 515 (3.10%), 0.000, 0.017 | 1.02, 0.083 |
| GJR-t | 191 (1.15%), 0.057, 0.269 | 485 (2.92%), 0.001, 0.046 | 1.04, 0.025 |
| GJR-EVT | 163 (0.98%), 0.814, 0.107 | 429 (2.58%), 0.490, 0.090 | 1.02, 0.205 |

Targets: violation rates of 1.0%, 2.5%; a p-value below 0.05 rejects the model (Kupiec: wrong rate; independence: clustered violations; ES: the ES is too low).

![C1](C1_var_forecasts.png)

![C1 rates](C1_violation_rates.png)

### C1b. The worst day of the coming year

Forecast at the start of each year, 1970 to 2026 (57 years).

| method | coverage 0.5 | coverage 0.75 | coverage 0.9 | coverage 0.95 | pinball loss | mean 95% quantile |
|---|---|---|---|---|---|---|
| naive (independent days) | 0.46 | 0.75 | 0.86 | 0.91 | 0.00745 | 0.0718 |
| extremal index | 0.35 | 0.46 | 0.74 | 0.82 | 0.00861 | 0.0564 |
| GJR-GARCH simulation | 0.51 | 0.74 | 0.86 | 0.96 | 0.00797 | 0.1038 |

![C1b](C1_worst_day_out_of_sample.png)

### C2. Risk overlay for market-neutral books

200 factor-hedged books with random long/short signs, 4775 days, 2007-12-27 to 2026-12-18. QLIKE: lower is better. Diebold-Mariano t-statistics: negative means better than the reference. Scaled book: P&L divided by the forecast volatility, rescaled to unit realized volatility.

| forecast | QLIKE | DM t vs diagonal fast | DM t vs diagonal slow | days beyond 3 forecast sd | scaled book: ES 99% | worst day | variation of yearly volatility |
|---|---|---|---|---|---|---|---|
| constant | -11.5933 | 7.30 | 9.16 | 0.99% | 3.49 | 7.42 | 0.308 |
| own EWMA | -11.7420 | 14.86 | -1.18 | 1.16% | 3.18 | 5.44 | 0.109 |
| diagonal, fast | -11.7692 | – | -3.30 | 0.92% | 3.11 | 5.12 | 0.125 |
| diagonal, slow | -11.7273 | 3.30 | – | 1.00% | 3.22 | 5.96 | 0.166 |
| common volatility | -11.7748 | -1.38 | -3.03 | 0.82% | 3.09 | 5.21 | 0.121 |

Speed of the common factor (lambda fixed at 0.9 before looking at the data): QLIKE and DM t against the slow diagonal model, lambda = 0.8: -11.7834 (t = -3.48); lambda = 0.9: -11.7748 (t = -3.03); lambda = 0.94: -11.7660 (t = -2.57); lambda = 0.97: -11.7542 (t = -1.98).

![C2](C2_volatility_forecasts.png)

![C2 tails](C2_standardized_losses.png)

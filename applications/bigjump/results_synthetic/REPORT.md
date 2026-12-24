# Synthetic market: results

## A. One big jump or a democratic move?

Universe: 49 stocks, 5500 days. Crash days: the 55 worst days (1%) of the equal-weighted portfolio.

### A1. Who carried the crash days?

| model | mean share of the worst stock, crash days | rally days |
|---|---|---|
| observed | 0.056 | 0.061 |
| independent stocks, Student-t (ν̂ = 2.8), conditioned on each day's loss | 0.958 | – |
| independent stocks, bootstrap | 0.570 | 0.375 |
| 1-factor model (PCA + bootstrap) | 0.070 | 0.058 |
| 2-factor model (PCA + bootstrap) | 0.067 | 0.057 |
| 3-factor model (PCA + bootstrap) | 0.066 | 0.057 |
| 5-factor model (PCA + bootstrap) | 0.066 | 0.056 |
| 1-factor model, residuals drawn from days of similar market stress | 0.064 | 0.060 |
| 3-factor model, residuals drawn from days of similar market stress | 0.065 | 0.059 |

Equal share 1/N = 0.020. Cumulative variance explained by the first factors: [0.2051, 0.2407, 0.2739, 0.3037, 0.3336].

![A1](A1_crash_concentration.png)

![A1 models](A1_models.png)

### A2. The idiosyncratic part: market-neutral portfolios

Residuals after removing 3 principal components, divided by their EWMA volatility; portfolios with random long/short signs (so that the market cancels). Theory: i.i.d. variables conditioned on their sum (Student-t with ν̂ = 2.7, and Gaussian).

| loss (sd) | 1.25 | 1.75 | 2.25 | 2.75 | 3.25 | 3.75 | 4.5 | 6 |
|---|---|---|---|---|---|---|---|---|
| observed P(worst > 50%) | 0.24 | 0.19 | 0.26 | 0.39 | 0.56 | 0.66 | 0.68 | 0.65 |
| theory, Student-t | 0.29 | 0.25 | 0.30 | 0.42 | 0.56 | 0.66 | 0.85 | 0.97 |
| theory, Gaussian | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 |
| days per bin (per sign draw) | 449.3 | 195.9 | 76.2 | 28.3 | 12.5 | 5.2 | 3.8 | 1.5 |

Large market-neutral losses (beyond 3 sd), per portfolio, and the share of them carried by one stock:

| residuals | days beyond 3 sd | P(worst > 50%) on those days |
|---|---|---|
| observed | 23.7 | 0.61 |
| sector-neutral | 26.4 | 0.55 |
| each day divided by its median absolute residual | 15.8 | 0.47 |
| each stock shuffled in time (independent) | 20.8 | 0.64 |
| i.i.d. from the pooled residuals (simulated, scaled to the same number of days) | 20.4 | 0.66 |

| loss (sd) | 1.25 | 1.75 | 2.25 | 2.75 | 3.25 | 3.75 | 4.5 | 6 |
|---|---|---|---|---|---|---|---|---|
| i.i.d. from the pooled residuals: P(worst > 50%) | 0.24 | 0.20 | 0.26 | 0.41 | 0.59 | 0.70 | 0.76 | 0.87 |
| each stock shuffled in time: P(worst > 50%) | 0.24 | 0.20 | 0.26 | 0.38 | 0.55 | 0.72 | 0.76 | 0.88 |
| each stock shuffled in time: days per bin | 461.6 | 205.4 | 76.9 | 29.4 | 11.8 | 5 | 3.2 | 0.8 |

Mean absolute correlation of the standardized residuals: 0.035. Mean correlation of their absolute values (common volatility): 0.013. Day-to-day coefficient of variation of the median absolute residual: 0.22.

![A2](A2_idiosyncratic_big_jump.png)

### A3. Capitalisation weights

From 2005-01-03, when share counts are reported for nearly all stocks (before, they are carried back and overstate the companies that issued many shares, such as banks in 2008-2009). Mean share of the worst stock on crash days: 0.155, for a mean largest weight of 0.089 (excess concentration 1.67; equal weights: 2.73). Effective number of stocks: 34.8 at the start, 17.6 at the end. Mean share before 2015-07-20: 0.127; after: 0.187.

| date | worst stock | its weight | largest weight that day | share of the loss |
|---|---|---|---|---|
| 2024-10-21 | JNJ | 0.149 | 0.149 | 1.242 |
| 2012-09-07 | MRK | 0.049 | 0.086 | 0.532 |
| 2014-10-21 | HD | 0.058 | 0.082 | 0.498 |
| 2019-04-24 | JNJ | 0.112 | 0.112 | 0.269 |
| 2018-08-24 | PEP | 0.048 | 0.121 | 0.264 |
| 2023-06-23 | JNJ | 0.117 | 0.117 | 0.199 |
| 2015-11-05 | JNJ | 0.088 | 0.088 | 0.199 |
| 2017-01-30 | JNJ | 0.092 | 0.092 | 0.197 |

Largest weights (sanity check of the capitalisations):

- 2005-01-03: HD 0.069, JNJ 0.055, CSCO 0.042, GS 0.037, MMM 0.036
- 2012-01-12: JNJ 0.070, HD 0.055, WMT 0.054, PEP 0.050, CSCO 0.046
- 2019-01-22: JNJ 0.115, ABT 0.067, WMT 0.050, PEP 0.048, HD 0.048
- 2026-01-30: JNJ 0.164, ABT 0.114, MRK 0.051, GE 0.043, MMM 0.041

![A3](A3_cap_weighted.png)

### A4. Sectors

Share of each sector in the loss, divided by its share of the stocks, for the longest crash episodes.

![A4](A4_sectors.png)

### A5. The most concentrated crash days (equal weights)

| date | worst stock | share of the loss |
|---|---|---|
| 2014-05-05 | MDT | 0.129 |
| 2013-04-10 | GOOGL | 0.107 |
| 2007-07-20 | NKE | 0.106 |
| 2021-03-17 | GOOGL | 0.092 |
| 2021-02-05 | MDT | 0.080 |
| 2010-10-15 | MDT | 0.077 |
| 2021-10-07 | LMT | 0.073 |
| 2018-02-28 | COST | 0.068 |

![A5](A5_timeline.png)

## B. Do the worst days come in clusters?

19152 daily returns, 76 complete years. Threshold: 99% quantile of the daily loss.

| estimator | daily losses | GARCH-t residuals |
|---|---|---|
| intervals (Ferro–Segers) | 0.53 (90% bootstrap 0.40–0.70) | 1.00 |
| runs (r = 10) | 0.61 | 0.92 |
| dispersion of yearly counts | 0.25 (Var/Mean = 7.15) | 1.00 (Var/Mean = 0.91) |
| intervals, asymmetric GJR-GARCH-t residuals | | 1.00 (runs 0.92) |

Daily gains: intervals estimator 0.50. GARCH(1,1)-t fit: α = 0.074, β = 0.912, ν = 5.9. GJR fit: α = 0.074, γ = 0.000, β = 0.912, log-likelihood gain -0.0.

Coverage of the worst-day-of-the-year quantile:

| level | 0.5 | 0.75 | 0.9 | 0.95 |
|---|---|---|---|---|
| naive (θ = 1) | 0.75 | 0.89 | 0.97 | 0.99 |
| intervals (θ = 0.53) | 0.55 | 0.82 | 0.95 | 0.97 |
| runs (θ = 0.61) | 0.59 | 0.84 | 0.96 | 0.97 |
| dispersion (θ = 0.25) | 0.28 | 0.58 | 0.86 | 0.95 |

![B1](B1_theta_threshold.png)

![B2](B2_theta_rolling.png)

![B3](B3_coverage.png)

![B4](B4_counts.png)

## C. Out-of-sample risk forecasts

### C1a. One-day VaR and ES of the index

Forecasts for 16544 days, 1960-01-01 to 2023-05-31, each from the past only. GARCH-type models refitted every year on the previous 10 years.

| model | 99.0% VaR: violations (rate), Kupiec p, independence p | 97.5% VaR: violations (rate), Kupiec p, independence p | 97.5% ES: mean loss / ES on violation days, p-value |
|---|---|---|---|
| historical simulation | 217 (1.31%), 0.000, 0.000 | 475 (2.87%), 0.003, 0.000 | 1.05, 0.004 |
| Gaussian EWMA | 276 (1.67%), 0.000, 0.165 | 472 (2.85%), 0.004, 0.895 | 1.13, 0.000 |
| GARCH-t | 161 (0.97%), 0.727, 0.075 | 402 (2.43%), 0.562, 0.340 | 0.99, 0.681 |
| GJR-t | 162 (0.98%), 0.787, 0.073 | 388 (2.35%), 0.198, 0.263 | 1.00, 0.554 |
| GJR-EVT | 165 (1.00%), 0.973, 0.068 | 399 (2.41%), 0.465, 0.200 | 1.01, 0.197 |

Targets: violation rates of 1.0%, 2.5%; a p-value below 0.05 rejects the model (Kupiec: wrong rate; independence: clustered violations; ES: the ES is too low).

![C1](C1_var_forecasts.png)

![C1 rates](C1_violation_rates.png)

### C1b. The worst day of the coming year

Forecast at the start of each year, 1970 to 2022 (53 years).

| method | coverage 0.5 | coverage 0.75 | coverage 0.9 | coverage 0.95 | pinball loss | mean 95% quantile |
|---|---|---|---|---|---|---|
| naive (independent days) | 0.64 | 0.87 | 0.91 | 0.91 | 0.00391 | 0.0597 |
| extremal index | 0.45 | 0.74 | 0.89 | 0.91 | 0.00363 | 0.0543 |
| GJR-GARCH simulation | 0.49 | 0.75 | 0.87 | 0.92 | 0.00386 | 0.0566 |

![C1b](C1_worst_day_out_of_sample.png)

### C2. Risk overlay for market-neutral books

200 factor-hedged books with random long/short signs, 4750 days, 2007-11-19 to 2026-01-30. QLIKE: lower is better. Diebold-Mariano t-statistics: negative means better than the reference. Scaled book: P&L divided by the forecast volatility, rescaled to unit realized volatility.

| forecast | QLIKE | DM t vs diagonal fast | DM t vs diagonal slow | days beyond 3 forecast sd | scaled book: ES 99% | worst day | variation of yearly volatility |
|---|---|---|---|---|---|---|---|
| constant | -10.9986 | -2.78 | -1.86 | 0.88% | 3.13 | 5.86 | 0.097 |
| own EWMA | -10.9561 | 24.71 | 12.97 | 1.20% | 3.21 | 5.46 | 0.040 |
| diagonal, fast | -10.9877 | – | 2.78 | 0.97% | 3.15 | 5.28 | 0.065 |
| diagonal, slow | -10.9960 | -2.78 | – | 0.89% | 3.14 | 5.65 | 0.082 |
| common volatility | -10.9938 | -2.21 | 0.89 | 0.92% | 3.14 | 5.44 | 0.093 |

Speed of the common factor (lambda fixed at 0.9 before looking at the data): QLIKE and DM t against the slow diagonal model, lambda = 0.8: -10.9907 (t = 1.44); lambda = 0.9: -10.9938 (t = 0.89); lambda = 0.94: -10.9944 (t = 0.85); lambda = 0.97: -10.9947 (t = 0.96).

![C2](C2_volatility_forecasts.png)

![C2 tails](C2_standardized_losses.png)

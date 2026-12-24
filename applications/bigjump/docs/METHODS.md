# Methods

What each study asks, which hypothesis it tests, and how. Results: [RESULTS.md](RESULTS.md). Why things are done this way, and what went wrong on the way: [DESIGN.md](DESIGN.md).

## The probabilistic idea

Let $X_1, \dots, X_N$ be i.i.d. with mean 0 and variance 1, and condition on their sum being $S = -s\sqrt N$ (a loss of $s$ standard deviations). Look at the concentration

$$C = \frac{\max_i(-X_i)}{-S},$$

the share of the loss carried by the worst variable.
- For light tails (Gaussian), the conditioned variables share the deficit: each moves by about $S/N$, and $C$ stays small. This is the **democratic** regime.
- For heavy tails (regularly varying, as for a Student-$t$) and large $s$, one variable absorbs the deficit and the others behave as if nothing happened: $C \to 1$. This is the **one big jump** regime, also called condensation (Armendáriz and Loulakis, 2011).

The same dichotomy governs the maximum degree of a random triangulation (the library [`randtri`](../../../README.md) of this repository), where the degrees are i.i.d. variables conditioned on their sum. Here the variables are stock returns and the sum is a portfolio.

## Exact Monte Carlo for conditioned sums (`conditional.py`)

The theory curves need $E[g(X) \mid \sum X_i = S]$ for a continuous law with density $f$. Rejection is hopeless for large $s$. Instead:
1. draw $X_1, \dots, X_{N-1}$ from a proposal $q$ and set $X_N = S - \sum_{i<N} X_i$;
2. weight by $w = \prod_{i<N} f(X_i)\, f(X_N) / q(X_1, \dots, X_{N-1})$, which makes the weighted average exact (it estimates the conditional expectation, not an approximation of it).

Two refinements keep the variance low across both regimes:
- **mixture of shifts**: $q$ is an equal mixture of the law shifted by $c\,S/N$ for $c \in \{0, 0.2, \dots, 1\}$. The shift $c = 1$ suits the democratic regime (every variable moves a little), $c = 0$ the big-jump regime (the others do not move), and intermediate values the transition;
- **exchangeability**: $E[g] = N\,E[g;\ X_N \text{ is the smallest}]$ for a symmetric $g$, so only the samples where the free coordinate carries the largest loss are kept. This removes the configurations where the jump falls on a proposed coordinate, which have huge weights.

The estimator is checked against brute-force rejection in `tests/test_bigjump.py`.

## Study A: who carries a crash?

**Data.** Daily returns of 49 large US stocks, 2005–2026 (`data.py`). Crash days: the 1% worst days of the equal-weighted portfolio (56 days). Rally days: the 1% best, as a symmetry check.

**Measure.** On a crash day, the concentration is the share of the portfolio's loss carried by its worst contributor, $C_t = \max_i(-w_i r_{t,i}) / (-P_t)$ (`concentration.py`). A "big jump" means $C_t > 0.5$.

### A1. Crash days of the equal-weighted portfolio (`studies/a1_crash_days.py`)

- **H1.** Crash days are single-stock events, as for independent heavy-tailed stocks.
- **H2.** A factor model with independent residuals reproduces the observed concentration.

The observed concentration is compared with models ordered from most to least independent:

| model | what it keeps | what it removes |
|---|---|---|
| i.i.d. Student-$t$, conditioned on each day's loss | heavy tails ($\hat\nu$ from a pooled Hill estimate) | all dependence |
| independent bootstrap | each stock's exact law | all dependence |
| $k$-factor model, $k = 1, 2, 3, 5$ | factors (resampled by day) and each stock's residual law | links between residuals, and between residuals and factors |
| $k$-factor model, residuals by stress | the above, plus the link between market stress and residual volatility | links between residuals |

Factors are principal components (`factors.py`). In the stress-matched version, days are grouped in 20 bins of the absolute market factor, and each residual is drawn from a day of the same bin as the simulated factor day.

### A2. Market-neutral portfolios (`studies/a2_market_neutral.py`)

- **H3.** Without the market, large losses are single-name blow-ups, as the i.i.d. theory predicts.
- **H4.** Where the data depart from H3, the cause is the dependence between stocks.

Steps:
1. remove $k$ principal components ($k = 3$; also 1 and 5, to check that the number does not matter);
2. divide each residual by its EWMA volatility ($\lambda = 0.94$, past days only), then by its standard deviation;
3. give each stock a random sign and sum: one market-neutral portfolio (40 sign draws);
4. bin the days by the size of the portfolio's loss, in standard deviations, and measure $P(C > 0.5)$ in each bin.

Benchmarks and checks. Each check keeps every stock's own tails and removes one kind of dependence:

| curve | removes | if it matches the observed curve |
|---|---|---|
| i.i.d. Student-$t$ (exact Monte Carlo) | all dependence; imposes a parametric tail | the theory holds |
| i.i.d. from the pooled empirical law (400,000 simulated days) | all dependence; keeps the real tail | the real tail is what matters |
| each stock shuffled in time | all dependence; keeps each stock's tail | dependence plays no role |
| sector-neutral residuals | sector moves | sectors are not the cause |
| each day divided by its median absolute residual | a volatility common to all stocks that day | common volatility is not the cause |

The daily median is used because a single big jump does not move it: this check removes common volatility without removing single-name jumps. Two direct measures complete it: the mean correlation of the absolute residuals, and the day-to-day variation of their median.

### A3. Capitalisation weights (`studies/a3_a5_weights_sectors.py`)

- **H5.** With capitalisation weights, crash days have become more concentrated, following the largest companies.

Weights are known at the start of each day (previous close). The *excess concentration* $C_t / \max_i w_{t,i}$ equals about 1 if the loss simply follows the weights. Capitalisations are built from Yahoo data in `data.load_market_caps`, and used only from the date when share counts are reported for nearly all stocks (see [DESIGN.md](DESIGN.md)).

### A4 and A5. Sectors and named events

- **H6.** Some sectors carry the crashes systematically.

Crash days less than 30 calendar days apart form an episode. For the 12 longest episodes, the share of each sector in the loss is divided by its share of the stocks (1 = its fair share). A5 lists the most concentrated crash days, to check them against what happened.

## Study B: do the worst days come in clusters? (`studies/b_clustering.py`)

**Data.** Daily returns of the S&P 500 since 1950 (76 complete years). Extreme days: losses beyond the 99% quantile.

- **H7.** Extreme days come in clusters.
- **H8.** Volatility clustering explains the clustering of extremes.
- **H9.** Ignoring clustering misstates the risk of the worst day of the year.

**The extremal index.** For a stationary series, $\theta \in (0, 1]$ is the inverse of the mean cluster size of extremes, and the worst day over $n$ days satisfies

$$P(\max \text{loss} \le v) \approx F(v)^{n\theta},$$

where $F$ is the law of one day. Independent days have $\theta = 1$. Three estimators (`stats.py`):
- **intervals** (Ferro and Segers, 2003), from the times between exceedances; no tuning parameter;
- **runs**: exceedances less than $r = 10$ days apart form a cluster;
- **dispersion**: with geometric cluster sizes, the yearly counts are compound Poisson with variance/mean $= (2 - \theta)/\theta$, hence $\theta = 2/(D + 1)$. It also picks up slow changes of volatility across years, so it is expected to be the lowest.

Uncertainty: moving-block bootstrap with blocks of 250 days (long enough to keep clusters). Stability: 15-year rolling windows.

**Filtering (H8).** Fit GARCH(1,1) with Student-$t$ innovations by maximum likelihood (`garch.py`), then recompute everything on the standardized residuals. If volatility explains the clustering, the residuals give $\theta \approx 1$ and Poisson counts. The asymmetric GJR version (Glosten, Jagannathan and Runkle, 1993) adds a term $\gamma\, r_{t-1}^2 \mathbf 1\{r_{t-1} < 0\}$: falls raise volatility more than rises.

**Coverage (H9).** For each level $p$, the quantile of the worst day of a year is $v$ with $F(v)^{252\theta} = p$. Its coverage is the fraction of the 76 years whose worst day stayed below $v$, compared with $p$ within $\pm 2$ binomial standard errors. This is an in-sample check.

## Study C: do the findings give better risk forecasts, out of sample?

Studies A and B describe the past with models fitted on the whole sample. Study C asks whether they help to forecast risk when only the past is known. Every forecast for day $t$ uses data up to day $t-1$; models are re-estimated on rolling windows.

### C1. Tail risk of the index (`studies/c1_tail_forecasts.py`)

- **H10.** GARCH-type models with fat-tailed innovations give one-day VaR forecasts with the right violation rate and no clustering of violations; historical simulation and a Gaussian model do not.
- **H11.** The expected shortfall needs a tail model (EVT): with Student-$t$ or Gaussian innovations, the ES is too low.
- **H12.** Correcting for clustering keeps the coverage of the worst-day-of-the-year forecast out of sample; a conditional forecast (GJR-GARCH) does as well with sharper quantiles.

**C1a, one-day VaR and ES.** Five models, from the simplest to the McNeil–Frey method:

| model | volatility | distribution of the standardized loss |
|---|---|---|
| historical simulation | none | empirical, last 500 days |
| Gaussian EWMA | EWMA, $\lambda = 0.94$ | Gaussian |
| GARCH-$t$ | GARCH(1,1) | Student-$t$ (fitted $\nu$) |
| GJR-$t$ | GJR-GARCH(1,1) | Student-$t$ |
| GJR-EVT | GJR-GARCH(1,1) | generalized Pareto above the 90% quantile of the residual losses, fitted by maximum likelihood |

The GARCH-type models are re-estimated on the first trading day of each year, on the previous 2,520 days (10 years), and their volatility is updated every day with fixed parameters until the next re-estimation. Forecasts start 10 years after the beginning of the data (January 1961 for the S&P 500) and are evaluated on about 16,600 days.

Backtests, at 99% and 97.5%:
- **violation rate** and Kupiec's test of unconditional coverage: is the rate $1 - a$?
- **Christoffersen's independence test**: does a violation today make one tomorrow more likely? A model that reacts too slowly to volatility produces clustered violations;
- **ES test** of McNeil and Frey: on violation days, the residuals (loss − ES) / volatility should have mean zero; one-sided bootstrap test against a positive mean (ES too low). Also reported: the mean ratio loss / ES on those days (1 if the ES is right).

For a GPD tail with threshold $u$, shape $\xi$, scale $\beta$, $n$ observations and $k$ excesses, the standardized VaR and ES at level $a$ are

$$q_a = u + \frac{\beta}{\xi}\left(\left(\frac{n}{k}(1-a)\right)^{-\xi} - 1\right), \qquad ES_a = \frac{q_a + \beta - \xi u}{1 - \xi}.$$

**C1b, the worst day of the coming year.** At the start of each year from 1970 (20 years of history), the quantiles (50%, 75%, 90%, 95%) of the year's worst daily loss are forecast by:
- **naive**: the past distribution of daily losses, days independent: $F^{252}$;
- **extremal index**: $F^{252\theta}$ with $\theta$ estimated on the past (intervals estimator);
- **GJR-GARCH simulation**: 2,000 paths of 252 days started from the current volatility, innovations drawn from the model's own past residuals (filtered historical simulation).

They are scored by coverage (is the year's worst day below the forecast quantile as often as the level says?) and by the pinball loss, a proper scoring rule: lower is better, and it rewards sharp quantiles as well as calibrated ones. A forecast that is always very high has perfect coverage at 95% but a poor pinball loss.

### C2. A risk overlay for market-neutral books (`studies/c2_risk_overlay.py`)

- **H13.** For market-neutral books, adding the common volatility of the residuals to a specific-risk model gives better volatility forecasts, and scaling the exposure with it makes the book's large losses less frequent.

**Books.** Every day, the returns are hedged against 3 principal components estimated on the previous 500 days and re-estimated every 21 days, so that the hedge only uses the past. A book holds each of the 49 stocks with weight $\pm 1/N$ (random signs, 200 books). Its daily P&L is the hedged return.

**Variance forecasts for day $t$**, all from data before $t$:

| forecast | definition |
|---|---|
| constant | average of the book's past squared P&L |
| own EWMA | EWMA of the book's squared P&L, $\lambda = 0.94$ (the usual volatility target) |
| diagonal, fast | $\sum_i w_i^2 \hat\sigma_{i,t}^2$, with $\hat\sigma_{i,t}^2$ an EWMA of stock $i$'s squared residual, $\lambda = 0.94$: the specific-risk part of a standard factor risk model, residuals independent |
| diagonal, slow | the same with $\lambda = 0.99$ |
| common volatility | diagonal slow $\times\ \hat c_t^2$, where $\hat c_t^2$ is an EWMA ($\lambda = 0.9$) of $(m_s/\kappa_s)^2$, $m_s$ the median over stocks of $\lvert e_{s,i}\rvert / \hat\sigma_{i,s}$ and $\kappa_s$ its running mean |

The common-volatility model differs from the slow diagonal model by the common factor only, so their comparison is the test of H13. The median over 49 stocks measures the common volatility of a day precisely, and is not moved by a single big jump (as in study A2). The speeds $\lambda$ were fixed before looking at the data; the report also gives the results for $\lambda_c \in \{0.8, 0.9, 0.94, 0.97\}$.

**Evaluation**, from 250 days after the start of the residuals:
- **QLIKE** loss $\log \hat v_t + y_t^2 / \hat v_t$, averaged over days and books; it ranks variance forecasts correctly even though the squared P&L is a noisy proxy of the variance (Patton, 2011). Differences are tested with the Diebold–Mariano test on the daily average over books, with Newey–West standard errors (10 lags);
- the **proportion of days beyond 3 forecast standard deviations** (a good forecast makes large surprises rare);
- the **overlay**: each book scaled by $1/\hat\sigma_t$, then normalized to the same realized volatility, so that the overlays are compared at equal risk. Reported: its 99% expected shortfall and worst day in units of its volatility, and the variation of its volatility from year to year.

Both the test and its absence of false positives are checked on simulated panels (`tests/test_risk.py`): the common-volatility model wins clearly when residuals share a persistent volatility, and not when they do not.

## Validation on a synthetic market (`synthetic.py`)

A market built to have the main features of the real one: a GARCH market factor, sector factors, Student-$t$ residuals independent across stocks, rare single-stock collapses, capitalisations, and a GARCH index. The whole pipeline runs on it (`scripts/run_synthetic.py`) and must recover what was built in. A shortened version runs in the tests.

## References

- I. Armendáriz and M. Loulakis (2011). Conditional distribution of heavy tailed random variables on large deviations of their sum. *Stochastic Processes and their Applications* 121(5), 1138–1147.
- C. A. T. Ferro and J. Segers (2003). Inference for clusters of extreme values. *Journal of the Royal Statistical Society, Series B* 65(2), 545–556.
- L. R. Glosten, R. Jagannathan and D. E. Runkle (1993). On the relation between the expected value and the volatility of the nominal excess return on stocks. *Journal of Finance* 48(5), 1779–1801.
- P. F. Christoffersen (1998). Evaluating interval forecasts. *International Economic Review* 39(4), 841–862.
- F. X. Diebold and R. S. Mariano (1995). Comparing predictive accuracy. *Journal of Business & Economic Statistics* 13(3), 253–263.
- B. Herskovic, B. Kelly, H. Lustig and S. Van Nieuwerburgh (2016). The common factor in idiosyncratic volatility: quantitative asset pricing implications. *Journal of Financial Economics* 119(2), 249–283.
- P. H. Kupiec (1995). Techniques for verifying the accuracy of risk measurement models. Finance and Economics Discussion Series 95-24, Board of Governors of the Federal Reserve System.
- A. J. McNeil and R. Frey (2000). Estimation of tail-related risk measures for heteroscedastic financial time series: an extreme value approach. *Journal of Empirical Finance* 7(3–4), 271–300.
- A. J. Patton (2011). Volatility forecast comparison using imperfect volatility proxies. *Journal of Econometrics* 160(1), 246–256.

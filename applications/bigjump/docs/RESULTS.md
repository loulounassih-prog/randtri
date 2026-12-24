# Results

The verdict on each hypothesis first, then the details. Hypotheses and methods: [METHODS.md](METHODS.md).

| | hypothesis | verdict |
|---|---|---|
| H1 | Crash days of a diversified portfolio are single-stock events, as they would be for independent heavy-tailed stocks. | **Rejected.** The worst stock carries 6.5% of the loss on average, against 98.5% for independent stocks. |
| H2 | A factor model with independent residuals reproduces the concentration of crash days. | **Almost.** 4.8–5.2% against 6.5%; 6.2% once residual volatility depends on market stress. |
| H3 | Without the market, the large losses of market-neutral portfolios are single-name blow-ups (i.i.d. heavy-tail theory). | **Rejected.** The probability that one stock carries half of the loss stays near 0.2 at every size of loss; the theory predicts 0.78 at 4.5 standard deviations. |
| H4 | The gap to H3 comes from the dependence between stocks. | **Partly.** A common volatility adds 75% to 85% more large losses, all shared; sectors do not. But even independent residuals never reach the big-jump regime: their far tail is thinner than the Student-$t$ fit. |
| H5 | With capitalisation weights, crash days have become more concentrated, following the largest companies. | **Supported** (2015–2026). The worst stock's share rose from 14.7% to 22.2%, along with the largest weight. |
| H6 | Some sectors carry the crashes systematically. | **Supported.** Financials carry more than their share in all 12 longest episodes; consumer staples less in 10 of 12. |
| H7 | The worst days of the S&P 500 come in clusters. | **Supported.** Extremal index 0.31–0.51: clusters of 2 to 3 days. |
| H8 | Volatility clustering explains the clustering of extremes. | **Mostly.** GARCH residuals give 0.84–0.91 and nearly Poisson yearly counts; the asymmetric GJR model gives 0.90–0.94. |
| H9 | Ignoring clustering misstates the risk of the worst day of the year. | **In sample only.** The naive median is exceeded in 24% of years instead of 50%, and the correction brings the coverage within two standard errors; out of sample this does not hold (H12). |
| H10 | Out of sample, GARCH-type models with fat-tailed innovations give correct one-day VaR forecasts; historical simulation and a Gaussian model do not. | **Only with asymmetry and a tail model.** Historical simulation, the Gaussian model and GARCH-$t$ all have too many violations (1.29–1.84% instead of 1% at 99%). GJR-$t$ is close at 99% but fails at 97.5%. GJR-EVT passes every test (0.98% and 2.58%). |
| H11 | The expected shortfall needs a tail model (EVT). | **Supported.** The ES of GJR-$t$ is too low (p = 0.025); with a generalized Pareto tail it passes (p = 0.21). |
| H12 | Out of sample, the extremal-index correction keeps the coverage of the worst-day-of-the-year forecast; a conditional GJR forecast does as well, with sharper quantiles. | **Rejected.** The corrected forecast under-covers (its median is exceeded in 65% of years) and has the worst score. The GJR simulation is well calibrated but far too wide. The naive forecast has the best score. |
| H13 | For market-neutral books, adding the common volatility to a specific-risk model gives better forecasts and fewer large surprises. | **Partly.** The common factor improves the slow specific-risk model significantly (Diebold–Mariano t = −3.0, robust to its speed), and the resulting model is the best of five, with 11% fewer 3-sigma surprises than the standard model. But its edge over the fast standard model is not significant (t = −1.4). |

## Data

49 large US stocks, daily, 2005–2026 (5,525 days; one of the 50 tickers is dropped by the coverage filter), and the S&P 500 index since 1950 (76 complete years). Everything below comes from `scripts/run_real.py`. The full machine-written report of that run is [`figures/REPORT.md`](figures/REPORT.md); the methods are in [METHODS.md](METHODS.md).

## A1. Crash days are democratic

On the 56 worst days (1%) of the equal-weighted portfolio, the stock that loses most carries on average 6.5% of the loss: about three times its equal share (1/49 = 2.0%), never most of it.

| model | mean share of the worst stock, crash days | rally days |
|---|---|---|
| observed | **0.065** | 0.071 |
| independent stocks, Student-$t$ ($\hat\nu = 3.1$), conditioned on each day's loss | **0.985** | – |
| independent stocks, each resampled from its own history | 0.381 | 0.413 |
| 1-factor model (principal components + bootstrap) | 0.048 | 0.049 |
| 3-factor model | 0.050 | 0.055 |
| 5-factor model | 0.052 | 0.060 |
| 1-factor model, residuals drawn from days of similar market stress | 0.062 | 0.066 |
| 3-factor model, same | 0.062 | 0.068 |

![A1](figures/A1_models.png)

If stocks were independent with their observed tails, almost every crash would be a single-stock collapse. One market factor, which explains 44% of the variance, brings the prediction down to the observed level. The plain factor models fall slightly short (0.048–0.052 against 0.065), on rally days too: in them, the residual of a stock on a crash day is drawn from any day of its history, mostly calm ones. Drawing it from days of similar market stress instead closes most of the gap (0.062). The idiosyncratic part of each stock is more volatile when the market is under stress, and this accounts for most of the extra concentration.

## A2. Market-neutral portfolios: the big-jump regime is never reached

Removing the market gives the setting where the big-jump theory should apply: idiosyncratic returns, with tails of index about 3. The pipeline removes 3 principal components, divides each residual by its EWMA volatility, forms portfolios with random long/short signs (so that the market cancels), and measures, for each size of loss, the probability that one stock carries more than half of it.

| loss of the portfolio (sd) | 1.25 | 1.75 | 2.25 | 2.75 | 3.25 | 3.75 | 4.5 |
|---|---|---|---|---|---|---|---|
| observed P(worst stock > 50%) | 0.24 | 0.20 | 0.18 | 0.18 | 0.19 | 0.10 | 0.13 |
| theory, i.i.d. Student-$t$ ($\hat\nu = 3.0$) | 0.25 | 0.19 | 0.21 | 0.31 | 0.44 | 0.59 | 0.78 |
| i.i.d. from the pooled residuals (simulated, 400,000 days) | 0.26 | 0.20 | 0.19 | 0.21 | 0.20 | 0.20 | 0.19 |
| theory, i.i.d. Gaussian | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 |
| days in the bin, per portfolio | 437 | 196 | 84 | 33 | 12.5 | 5.8 | 3.5 |

![A2](figures/A2_idiosyncratic_big_jump.png)

The Student-$t$ theory predicts that large market-neutral losses become single-name blow-ups. They do not: the probability stays near 0.2 or below at every size of loss. The second benchmark draws the 49 residuals independently from their own empirical law (all residuals pooled), over 400,000 simulated days. Each check below keeps every stock's own tails and removes one kind of dependence:

| residuals | days beyond 3 sd, per portfolio | P(worst > 50%) on those days |
|---|---|---|
| observed | 23.4 | 0.14 |
| sector-neutral (each residual minus its sector's mean) | 23.6 | 0.09 |
| each day divided by its median absolute residual | 14.4 | 0.14 |
| each stock shuffled in time (no dependence at all) | 13.4 | 0.18 |
| i.i.d. from the pooled residuals (simulated, scaled to the same number of days) | 12.7 | 0.20 |

Two separate effects come out:
- **The far tail is too thin for a big jump.** With no dependence at all, the probability stays flat near 0.2 beyond 2 standard deviations: 0.17–0.21 for stocks shuffled in time, 0.19–0.21 for i.i.d. draws from the empirical law up to 4.5 standard deviations, where the Student-$t$ fit predicts 0.78 (at 6 standard deviations the simulated curve drops to 0: no residual in the data is large enough to carry half of such a loss). For one stock to carry half of a 4.5 standard deviation loss of 49 stocks, its residual must exceed about 16 of its own standard deviations, and the data have too few such residuals. The fit $\hat\nu = 3$ describes moderately large residuals; the far tail, which a big jump needs, is thinner than a Student-$t$ with 3 degrees of freedom.
- **A common volatility adds large losses, and they are shared.** The real portfolios have 75% to 85% more losses beyond 3 standard deviations than independent stocks would give (23.4 against 12.7 to 13.4 per portfolio), and on those days a single stock is even less often responsible. Dividing each day by its median absolute residual removes the excess (14.4 days); removing sector moves does not (23.6). The absolute values of the residuals are correlated (0.047, against 0.013 on the synthetic market, whose residuals are independent).

This is consistent with the common factor in idiosyncratic volatility documented by Herskovic, Kelly, Lustig and Van Nieuwerburgh (2016): the residual volatilities of all firms rise and fall together. In the language of the theory, the extra large losses can be read as a single big jump, but of a hidden variable, the common volatility, and not of a stock.

## A3. Capitalisation weights: crashes follow the megacaps

Weights are price × shares outstanding, known at the start of each day. Prices are adjusted for splits only (not for dividends), and the share counts reported by Yahoo are put in today's units with the split history, so that the two match. Yahoo's share counts start between 2009 and 2016 depending on the stock; carrying them back would overstate the companies that issued many shares since, such as Citigroup and Bank of America in 2008–2009. The capitalisation-weighted study therefore starts on the first date from which the stocks without a reported count weigh less than 5% of the total: 25 November 2015.

![A3](figures/A3_cap_weighted.png)

Over 2015–2026, the effective number of stocks $1/\sum w^2$ fell from 32 to 13, and the largest weight doubled, from 0.08 to 0.16. Crash days of the capitalisation-weighted portfolio became more concentrated with it: the worst stock carried on average 14.7% of the loss before June 2021, and 22.2% after. In the figure, the shares on crash days (red) move with the largest weight (yellow). On average the worst stock carries 1.37 times the largest weight: crashes follow the megacaps, a little more than in proportion.

| date | worst stock | its weight | share of the portfolio's loss |
|---|---|---|---|
| 2026-11-05 | Nvidia | 0.145 | 0.378 |
| 2020-09-03 | Apple | 0.150 | 0.285 |
| 2020-09-08 | Apple | 0.146 | 0.284 |
| 2022-04-29 | Amazon | 0.084 | 0.277 |
| 2025-04-03 | Apple | 0.144 | 0.254 |

On 5 November 2026, Nvidia fell 9.3% in a sell-off of AI chip stocks, while the S&P 500 lost 4.4% ([Trefis](https://www.trefis.com/stock/nvda/articles/623357/what-sent-nvidia-stock-lower/2026-11-06)). On 29 April 2022, Amazon fell 14%, its biggest one-day drop since 2006, after its quarterly results ([Bloomberg](https://www.bloomberg.com/news/articles/2022-04-29/amazon-s-biggest-drop-since-2014-caps-miserable-month-for-tech)): with 8% of the weights, it carried 28% of the loss.

## A4. Financials carry the crashes, consumer staples cushion them

For each of the 12 longest crash episodes, the share of each sector in the loss of the equal-weighted portfolio, relative to its share of the stocks.

![A4](figures/A4_sectors.png)

Financials carry more than their share in all 12 episodes (1.1 to 2.3 times), including those that were not banking crises: 24 June 2016, the day after the Brexit referendum (1.9), February–March 2020 (1.4), April 2025 (1.7). Consumer staples carry less than their share in 10 of the 12.

## A5. The most concentrated crash days are named events

| date | worst stock | its share of the portfolio's loss |
|---|---|---|
| 2009-02-27 | Citigroup | 0.232 |
| 2009-01-14 | Citigroup | 0.128 |
| 2022-05-18 | Target | 0.123 |
| 2009-04-20 | Bank of America | 0.105 |
| 2008-09-15 | Bank of America | 0.101 |
| 2008-11-20 | Citigroup | 0.097 |
| 2009-03-30 | Bank of America | 0.097 |
| 2020-03-18 | Chevron | 0.095 |

On 27 February 2009, Citigroup fell 39% after the Treasury agreed to convert up to $25 billion of preferred shares into common stock ([Bloomberg](https://www.bloomberg.com/news/articles/2009-02-28/-s-p-12-39)). On 18 May 2022, Target fell 25%, its worst day since 1987, after cutting its profit forecast ([Bloomberg, via Transport Topics](https://ttnews.com/articles/target-plummets-most-1987-inflation-saps-margins)). Even on these days, one stock carries at most a quarter of the portfolio's loss.

![A5](figures/A5_timeline.png)

## B. The worst days come in clusters, and volatility explains most of it

S&P 500 daily losses, 1950–2026 (19,363 days), threshold at the 99% quantile. The extremal index $\theta$ is the inverse of the mean size of a cluster of extreme days.

| estimator of $\theta$ | daily losses | GARCH(1,1)-$t$ residuals |
|---|---|---|
| intervals (Ferro–Segers) | 0.31 (90% block bootstrap: 0.24–0.48) | 0.87 |
| runs ($r = 10$) | 0.51 | 0.84 |
| dispersion of yearly counts | 0.20 (variance/mean = 9.1) | 0.91 (variance/mean = 1.2) |

![B1](figures/B1_theta_threshold.png)
![B4](figures/B4_counts.png)

Extreme days come in clusters of two to three. Large gains cluster just as much ($\theta = 0.32$). After filtering by a GARCH(1,1)-$t$ model ($\alpha = 0.090$, $\beta = 0.905$, $\nu = 6.5$), $\theta$ is close to 1 and the yearly counts are close to Poisson (variance/mean 1.2 instead of 9.1): volatility clustering explains most of the clustering of extremes, which is the premise of the GARCH + extreme value approach of McNeil and Frey (2000).

The asymmetric GJR version (Glosten, Jagannathan and Runkle, 1993) takes most of the rest. Its fit, $\alpha = 0.025$, $\gamma = 0.120$, $\beta = 0.904$, says that a fall raises next day's variance about six times as much as a rise of the same size, and it improves the log-likelihood by 165 for one extra parameter. Its residuals give $\theta = 0.94$ (intervals) and 0.90 (runs), against 0.87 and 0.84 for the symmetric GARCH. The dispersion estimator is the lowest because it also counts the slow changes of volatility across years: 2008 has many extreme days, calm years none.

![B2](figures/B2_theta_rolling.png)

## B3. The worst day of the year

Quantiles of the worst daily loss of a year, $F^{n\theta}$, and how often they held over 76 years:

| level | 0.50 | 0.75 | 0.90 | 0.95 |
|---|---|---|---|---|
| naive, independent days ($\theta = 1$) | 0.76 | 0.86 | 0.96 | 0.96 |
| intervals ($\theta = 0.31$) | 0.46 | 0.67 | 0.84 | 0.93 |
| runs ($\theta = 0.51$) | 0.61 | 0.80 | 0.88 | 0.96 |
| dispersion ($\theta = 0.20$) | 0.36 | 0.61 | 0.80 | 0.87 |

![B3](figures/B3_coverage.png)

With 76 years, one standard error of a coverage is about 0.06 at the 50% level and 0.03 at 90%. Treating days as independent is too conservative: the naive median of the worst day is exceeded in 24% of years instead of 50%, because clustered extremes give fewer independent chances. Both $\theta = 0.31$ and $\theta = 0.51$ bring the coverage within two standard errors at all four levels; the dispersion estimate overcorrects. These coverages are in-sample: $\theta$ and the daily distribution are estimated on the same 76 years.

## C1a. One-day VaR and ES, out of sample

16,601 daily forecasts of the S&P 500, 1961–2026, each from the past only; GARCH-type models re-estimated every year on the previous 10 years.

| model | 99% VaR: violations | Kupiec p | independence p | 97.5% VaR: violations | Kupiec p | independence p | 97.5% ES: loss / ES, p-value |
|---|---|---|---|---|---|---|---|
| historical simulation (500 days) | 1.60% | 0.000 | 0.000 | 3.20% | 0.000 | 0.000 | 1.06, 0.001 |
| Gaussian EWMA | 1.84% | 0.000 | 0.000 | 3.44% | 0.000 | 0.000 | 1.15, 0.000 |
| GARCH-$t$ | 1.29% | 0.000 | 0.030 | 3.10% | 0.000 | 0.017 | 1.02, 0.083 |
| GJR-$t$ | 1.15% | 0.057 | 0.269 | 2.92% | 0.001 | 0.046 | 1.04, 0.025 |
| **GJR-EVT** (McNeil–Frey) | **0.98%** | 0.814 | 0.107 | **2.58%** | 0.490 | 0.090 | 1.02, 0.205 |

Targets: 1% and 2.5%. A p-value below 0.05 rejects the model.

![C1](figures/C1_var_forecasts.png)
![C1 rates](figures/C1_violation_rates.png)

Each ingredient of the McNeil–Frey method matters, and each can be seen on its own:
- **dynamics**: historical simulation reacts too slowly. Around 19 October 1987 (lower panel), its VaR stays flat during the crash and then stays high for two years; its violations come in clusters (independence p = 0.000);
- **asymmetry**: from GARCH-$t$ to GJR-$t$, the 99% violation rate falls from 1.29% to 1.15%, and the violations cluster less (independence p from 0.03 to 0.27). This is the out-of-sample counterpart of study B, where the GJR model took most of the clustering left by GARCH;
- **the tail**: from GJR-$t$ to GJR-EVT, the violation rates reach their targets and the ES test passes. A Student-$t$ fitted to all the residuals describes their body; the generalized Pareto fit describes their tail.

## C1b. The worst day of the coming year, out of sample

Forecast at the start of each year, 1970–2026 (57 years), from the past only.

| method | coverage 50% | 75% | 90% | 95% | pinball loss (lower is better) | mean 95% quantile |
|---|---|---|---|---|---|---|
| naive, independent days | 0.46 | 0.75 | 0.86 | 0.91 | **0.0075** | 7.2% |
| extremal index | 0.35 | 0.46 | 0.74 | 0.82 | 0.0086 | 5.6% |
| GJR-GARCH simulation | 0.51 | 0.74 | 0.86 | 0.96 | 0.0080 | 10.4% |

![C1b](figures/C1_worst_day_out_of_sample.png)

This reverses the in-sample conclusion of study B (H9):
- **The extremal-index correction fails out of sample.** It lowers the quantiles, and the year's worst day exceeds its median in 65% of years. The extremal index is not stable enough to be carried forward: on 15-year windows it moves between 0.15 and 0.8 (figure B2).
- **The naive forecast is the best.** In sample it was too conservative, because it ignores clustering. Out of sample it is calibrated, so a second error must offset the first: the distribution of daily losses estimated from earlier decades understates the years that follow.
- **The GJR simulation is calibrated but too wide.** Its coverage is the closest to the targets, but its 95% quantile reaches 18–25% in 2016–2026, a daily loss that happened once in 76 years (19 October 1987). Over a whole year, the simulated paths compound the model's reaction to its most extreme past residuals: the variance jumps after each and decays slowly (persistence 0.99 in the full-sample fit of study B). The model is right one day ahead (C1a) and wrong a year ahead.

## C2. A risk overlay for market-neutral books

200 factor-hedged books with random long/short signs, 4,775 days (December 2007 to December 2026), hedges and forecasts from the past only.

| forecast of the book's variance | QLIKE | DM t vs fast diagonal | DM t vs slow diagonal | days beyond 3 forecast sd | overlay: ES 99% | overlay: worst day | variation of yearly volatility |
|---|---|---|---|---|---|---|---|
| constant | −11.593 | 7.30 | 9.16 | 0.99% | 3.49 | 7.42 | 0.31 |
| own EWMA | −11.742 | 14.86 | −1.18 | 1.16% | 3.18 | 5.44 | 0.11 |
| diagonal, fast (standard) | −11.769 | – | −3.30 | 0.92% | 3.11 | 5.12 | 0.13 |
| diagonal, slow | −11.727 | 3.30 | – | 1.00% | 3.22 | 5.96 | 0.17 |
| **common volatility** | **−11.775** | −1.38 | **−3.03** | **0.82%** | **3.09** | 5.21 | 0.12 |

QLIKE: lower is better. DM t: negative means better than the reference; $|t| > 2$ is significant at about 5%. Overlay: the book scaled by its forecast volatility, at equal realized volatility; ES and worst day in units of that volatility.

![C2](figures/C2_volatility_forecasts.png)
![C2 tails](figures/C2_standardized_losses.png)

- **The common factor carries real information.** Against the slow specific-risk model, which it extends by this factor only, it is significantly better (t = −3.0). The result holds for every speed of the factor tried, and is stronger for faster ones ($\lambda_c$ = 0.8: t = −3.5; 0.97: t = −2.0). In the figure, it follows the volatility spikes of 2008 and March 2020 that the slow model misses.
- **It is the best of the five forecasts** on every tail measure but the worst day: fewest 3-sigma surprises (0.82%, against 0.92% for the standard model and 1.16% for the book's own EWMA), and the thinnest tail of the overlay book.
- **But its edge over the standard fast model is small** and not significant (t = −1.4). A fast per-stock EWMA already follows most of the common volatility, one stock at a time. The common factor gets the same information more precisely from the cross-section, and adds a little on top.
- **The book's own volatility has the most 3-sigma surprises** (1.16%), although it is the usual volatility target: a single P&L series is a much noisier measure of risk than the 49 residuals behind it.

## What this means in practice

The first four points are consequences of studies A and B; the last three are tested out of sample in study C.
- **Diversified long-only portfolios.** Crash losses are factor losses: limits on single names do little against them, and stress scenarios should move factors, not single stocks.
- **Market-neutral portfolios.** Their large losses do not come from one name blowing up, but from days when the idiosyncratic volatility of all stocks rises together. A per-name limit does not see this risk; a measure of common residual volatility (such as the daily median absolute residual) does (study C2).
- **Capitalisation-weighted indices.** On crash days the largest companies carry more than their weight, and their weight has doubled since 2015.
- **One-day risk of an index.** Dynamics, asymmetry and a tail model are all needed: a GJR-GARCH with a generalized Pareto tail on its residuals is the only model tested that gets both the VaR and the ES right out of sample.
- **Risk over a year.** In-sample corrections for clustering do not carry forward, and simulating a one-day model over a year exaggerates the tail. A plain historical forecast was the most reliable here.
- **Market-neutral risk models.** A common volatility factor measured across the stocks is worth adding to a specific-risk model, but a fast per-stock volatility already captures most of it.

## Theory alone

`scripts/theory_phase_diagram.py`: for $N = 20$ and $100$ i.i.d. assets, the probability that the worst asset carries more than half of a given loss (Gaussian, $t_5$, $t_3$, $t_{2.5}$).

![phase diagram](figures/A_phase_diagram.png)

## Validation on a synthetic market

`scripts/run_synthetic.py` runs the same pipeline, offline, on a market where the truth is known: a GARCH market factor, sector factors, Student-$t$ residuals independent across stocks, and occasional single-stock collapses. Its output is in `results_synthetic/`. The pipeline recovers what was built in:
- one factor reproduces the crash concentration (0.070 against 0.056 observed), and independence is off by an order of magnitude (0.57 to 0.96);
- the market-neutral curve rises with the loss as the i.i.d. theory says, close to it up to about 3.5 standard deviations (beyond, days are rare), and the dependence checks change nothing; this is what the real data do not do;
- the GARCH residuals give $\theta = 1.00$ and Poisson counts (variance/mean 0.91).
- out of sample, the GARCH-type models pass the VaR backtests and historical simulation and the Gaussian model fail them, as expected for a GARCH index; the common-volatility risk model does not beat the slow diagonal model ($t = 0.9$), as expected since the synthetic residuals share no volatility. On real data the same test gives $t = -3.0$.

![A2 synthetic](../results_synthetic/A2_idiosyncratic_big_jump.png)

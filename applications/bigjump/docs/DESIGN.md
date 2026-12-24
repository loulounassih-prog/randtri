# Design: choices, problems met, and how they were solved

This page explains why the project is built the way it is. The first part lists the choices and their reasons; the second, the problems found along the way, how they showed up, and what was changed. Several of them changed the results, so they are part of the work, not a footnote.

## Choices

### What to measure

- **The share of the worst contributor in the loss.** It is the quantity of the theory (the largest of the conditioned variables, relative to their sum), it is bounded in $[0, 1]$, and it reads directly: near $1/N$ the crash is shared, near 1 it is one stock's. A "big jump" is a share above one half.
- **Crash days as the 1% worst days.** About 56 days in 21 years: enough to average over, few enough to be genuinely extreme. Rally days (1% best) are run through the same code as a symmetry check.
- **Equal weights first.** With capitalisation weights, a concentrated loss can just reflect a concentrated portfolio. Equal weights isolate the behaviour of the stocks; capitalisation weights are studied separately (A3), with a measure that corrects for the weights.

### Models and benchmarks

- **Benchmarks ordered by how much dependence they remove** (A1): independence with a parametric tail, independence with each stock's exact law, factor models, factor models with stress-dependent residuals. Where the observed value falls along this ladder says what matters.
- **Statistical factors (principal components)** rather than Fama–French factors: no external data, and the first component is the market (44% of the variance here).
- **Bootstrap rather than parametric simulation** for the factor models: factors are resampled by whole days (their joint law and fat tails are kept), residuals from each stock's own history.
- **Random-sign portfolios** for the market-neutral study (A2). The sum of principal-component residuals with equal signs is close to zero by construction, so the question would be empty; random long/short signs cancel the market and give a genuine sum of residuals. Forty sign draws average out the choice.
- **EWMA standardization with past values only** ($\lambda = 0.94$, the RiskMetrics daily value). Dividing by a volatility that includes day $t$ would shrink a jump by its own size and hide exactly what is being measured.
- **Checks that keep the tails and remove one dependence at a time** (A2), rather than a single global test: each check answers one question (is it dependence at all? sectors? a common volatility?).
- **Two i.i.d. benchmarks**: the Student-$t$ fit, which is the textbook model and gives an exact conditional curve, and the pooled empirical law, which makes no tail assumption. The gap between them turned out to be a result (H4).
- **Three estimators of the extremal index** (B), because they react differently to non-stationarity; with a bootstrap band and rolling windows rather than a single number.
- **GARCH(1,1)-$t$, then GJR**: the simplest model that produces volatility clustering, then its standard asymmetric extension, both by maximum likelihood with the volatility recursion vectorised (`scipy.signal.lfilter`).

### Out-of-sample forecasts (study C)

- **No look-ahead anywhere.** Each forecast for day $t$ uses days before $t$: rolling GARCH estimates, rolling factor hedges, lagged EWMAs, past quantiles. In-sample fits would flatter every model.
- **Yearly re-estimation on 10 years** for the GARCH-type models, with daily volatility updates in between: long enough for stable parameters, short enough to follow changes of regime. Each fit starts from the previous year's parameters, which makes the 134 fits take seconds.
- **The McNeil–Frey method as the reference**, with its two ablations (GJR-$t$: no tail model; GARCH-$t$: no asymmetry), so that each ingredient is judged separately.
- **A GPD threshold at the 90% quantile** of the residual losses (about 250 excesses per fit): the usual compromise between bias (threshold too low) and variance (too few excesses).
- **Scores that reward the right thing.** Coverage alone rewards a forecast that is always very high, so C1b also uses the pinball loss. Squared returns are a noisy proxy of the variance, so C2 uses QLIKE, which ranks forecasts correctly despite the noise.
- **A nested comparison for H13.** The common-volatility model is the slow diagonal model times one factor, so their difference isolates the effect of the common volatility.
- **Parameters fixed before seeing the data** ($\lambda = 0.94$, $0.99$, $\lambda_c = 0.9$, 500-day windows, 21-day refits), with a sensitivity table for the one new parameter, $\lambda_c$.
- **Overlays compared at equal realized volatility.** Otherwise a forecaster that simply takes less risk would look safer.

### Engineering

- **One module per study**, each a function of plain data that writes its figures and returns a dict. `pipeline.run_all` chains them with a single random generator, so a run is reproducible from its seed.
- **Two outputs per run**: `results.json` (every number) and `REPORT.md` (written from the JSON). Numbers in the documentation are copied from a report, never typed by hand.
- **A synthetic market** with known features, so that the whole pipeline is tested offline and every analysis has something to find.
- **A local CSV cache** of all downloads: the real-data run is reproducible offline, and Yahoo is queried once.
- **Plain CSV input** (`--csv`, `--index-csv`, `--caps-csv`), so that the analyses run on other data (CRSP, another market) without touching the code.

## Problems met and how they were solved

| # | problem | how it showed up | fix |
|---|---|---|---|
| 1 | Plain importance sampling for conditioned sums had a tiny effective sample size in the big-jump regime. | The effective sample size collapsed for large losses. | Mixture of shifted proposals and the exchangeability trick (see [METHODS.md](METHODS.md)); validated against brute-force rejection in the tests. |
| 2 | With equal signs, market-neutral residuals sum to about zero. | Degenerate A2 curves. | Random long/short signs. |
| 3 | In the synthetic market, one capitalisation weight reached 0.65 after 20 years. | Absurd synthetic A3 figure. | Synthetic prices follow the systematic part of returns and a damped idiosyncratic part. |
| 4 | `ModuleNotFoundError: No module named 'bigjump'` when running the scripts without installing. | First run on Windows. | `pyproject.toml` (`pip install -e .`), and the scripts add the project root to the path, so both ways work. |
| 5 | `UnicodeEncodeError` (cp1252, the symbol θ) when writing `results.json` on Windows. | Crash at the very end of the first real run. | Explicit UTF-8 for every file written; checked by running the pipeline with a cp1252 default. The CI now runs on Windows too. |
| 6 | Capitalisation weights inflated eightfold for GE and tenfold for Citigroup before their reverse splits (2021, 2011). | Sanity check: GE at 27% of the weights in April 2008, when it was worth a few percent of the universe. | Yahoo adjusts prices for splits but reports share counts as they were. Prices adjusted for splits only (not dividends), share counts put in today's units with the split history; each split is checked against the jump in the reported counts, in case Yahoo already adjusted them. |
| 7 | Even after (6), Citigroup weighed 22% in 2007. | Same sanity check. | Yahoo's share counts start between 2009 and 2016; carrying the first count back overstates companies that issued many shares since (banks in 2008–2009). The capitalisation study now starts when the stocks without a reported count weigh less than 5% (25 November 2015). |
| 8 | The table of A3 showed the largest weight of the day as the worst stock's weight. | Amazon listed at 15% on 29 April 2022. | Report both the stock's own weight and the largest weight. |
| 9 | The Student-$t$ benchmark predicted a big-jump regime that independent residuals do not show. | The shuffled-in-time check stayed near 0.2 where the theory said 0.4. | Added the i.i.d. benchmark from the pooled empirical law: it confirmed that the far tail is thinner than the fit. This became finding H4. |
| 10 | A first common-volatility check (variance of the market-neutral sum) said nothing. | It equals 1 on average over random signs, whatever the correlations. | Replaced by the number of large losses and by the correlation of absolute residuals. |
| 11 | Redrawing the signs every day did not separate sector moves from common volatility. | On simulated panels, both mechanisms survive random signs (a common factor times a random coefficient is still common). | Replaced by two targeted checks, sector-neutral residuals and division by the daily median, each validated on a simulated panel with only one of the two mechanisms. |
| 12 | Plain factor models slightly underestimated the concentration (0.050 against 0.065). | A1 table. | Hypothesis: residual volatility rises with market stress. Test: draw residuals from days of similar stress. Result: 0.062, most of the gap. |

| 13 | The first version of C2 found that the common-volatility model beat the diagonal model even on the synthetic market, which has no common volatility. | Validation on the synthetic market. | The two models differed in two ways: the common factor, and slower per-stock variances, which help when volatility is constant. Added a slow diagonal model, so that the comparison isolates the common factor. On the synthetic market the gain then disappears ($t = 0.9$), and on a panel with a common volatility it is large ($t = -9.5$). Both cases are now tests. |
| 14 | `results.json` silently lost the number of days of study C. | `KeyError` when writing the report. | The JSON export drops the per-day arrays of study A1, stored under the key `days`; study C used the same key for a count. Renamed to `n_days`. |

## What is deliberately not done

- **No trading strategy.** The project measures and explains; it does not claim a tradable edge. Study C tests risk forecasts and a risk overlay, which change how much risk a book takes, not which bets it makes.
- **No out-of-sample claims in B3.** The coverage check uses the same 76 years to estimate the daily law, $\theta$ and the coverage. Study C1b repeats it out of sample, and the conclusion does not hold there: the in-sample result is kept in the documentation, with its reversal, rather than removed.
- **No point-in-time universe.** The 50 stocks are today's large companies (survivorship bias). This matters for return levels much more than for the concentration of crash days.
